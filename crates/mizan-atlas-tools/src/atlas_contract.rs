//! Atlas contract + checker-kernel slice (2026-12-26, developed from the
//! isolated bytes/contracts design in `mizan-atlas-bytes-20261226`).
//!
//! A segment record binds seven fields — code, contract, IR, bytes,
//! proof, explanation, target/flags — by SHA-256 over a canonical
//! length-prefixed encoding. Any field change breaks the binding.
//! Binding is integrity only: a perfectly bound record can carry a
//! false contract, so acceptance always runs the checker kernel below
//! in full. There is no attestation fast-path: an attestation field is
//! provenance only and never skips a check.
//!
//! Contract (per segment): `requires` / `ensures` clause lists from a
//! fixed clause grammar (never free text, so hashing is stable),
//! `effects`, `panics`, `overflow`, and a declared finite domain. The
//! domain is part of the claim: acceptance is exact on the declared
//! domain and silent outside it. A vacuous contract (no domain input
//! satisfies `requires`, empty `ensures`, or `ensures` that never
//! constrains the result) is rejected, not passed.
//!
//! Bytes in this slice are the canonical Atlas bytecode encoding of
//! the IR (fixed-width operands, effect/overflow/panic opcodes, final
//! `0xC3` terminator), decoded strictly by the kernel: unknown or
//! truncated or trailing bytes refuse, and decoded bytes must
//! re-encode to themselves, so non-canonical encodings refuse rather
//! than drift. This is **not** x86-64 machine code and does not prove
//! rustc/LLVM correct; the x86 decoder tier and Rust-source extraction
//! remain declared open work (see the round report). What is claimed:
//! for every declared-domain input satisfying `requires`, executing
//! the bound bytes yields the IR result and satisfies `ensures`,
//! checked exhaustively by this kernel, with effects/panic/overflow
//! declarations matching the bytes.
//!
//! v1 subset, fail-closed outside it: pure effects only, never-panic
//! only, integer IR ops (add/sub/mul/and/or/xor/min/max), domain
//! product at most [`MAX_DOMAIN_INPUTS`]. Anything else is a declared
//! exclusion counted by the caller, never a silent pass.
//!
//! Proof obligations on change are directional: strengthening
//! `requires` or weakening `ensures` (clause-set inclusion) reuses
//! ensures evidence; every direction that could break the claim
//! demands re-proof. See [`obligations_on_change`].
//!
//! **Unbound links are declared, never laundered (red measure
//! 2026-12-26, H3).** The `code`, `proof`, and `target_flags`
//! strings are bound by hash (integrity) but nothing in v1 proves
//! code means the IR, the proof proves the contract, or the
//! target/flags produced the bytes. Every record therefore
//! carries an explicit [`LinkStatus`] per link, `build_record`
//! sets all three to [`LinkStatus::Unbound`], the statuses are
//! part of the binding and of the required explanation facts,
//! [`CheckReport`] repeats them, and a record *claiming*
//! [`LinkStatus::Verified`] is refused outright -- v1 has no
//! extractor/proof-verifier/target checker that could honour the
//! claim. Acceptance therefore never reads as "segment proven";
//! it reads as "IR/bytes/contract checked on the declared
//! domain, code/proof/target links unbound".

use crate::hash::sha256_hex;

/// Record format version pinned by the kernel; any other refuses.
pub const RECORD_VERSION: u32 = 1;
/// Hash algorithm pinned by the kernel; downgrades refuse.
pub const HASH_ALGO: &str = "sha256";
/// Exhaustive-checking bound: larger declared domains refuse
/// (fail-closed) instead of being sampled silently.
pub const MAX_DOMAIN_INPUTS: i128 = 1_000_000;
/// Instruction-count bound: the bytecode count field is u16, and
/// the producer refuses above this bound instead of truncating
/// the count (red measure 2026-12-26, M8: 65,536 instructions
/// silently encoded count 0). Declared exclusion, fail-closed.
pub const MAX_INSTRS: usize = 4096;
/// Checker-work bound: declared-domain inputs x instructions.
/// Above it the kernel refuses instead of running an unbounded
/// exhaustive check (checker-DoS surface, M8).
pub const MAX_CHECK_WORK: i128 = 4_000_000;

/// Whether a bound string field is actually linked to what it
/// names. `Unbound` = hash-bound text only; `Verified` = a
/// checker proved the link. v1 has no such checker for any of
/// the three links, so `Verified` claims refuse in [`verify`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinkStatus {
    /// Hash-bound text; the link itself is unproven.
    Unbound,
    /// Claimed proven by an extractor/verifier (refused in v1).
    Verified,
}

impl LinkStatus {
    fn text(self) -> &'static str {
        match self {
            LinkStatus::Unbound => "unbound",
            LinkStatus::Verified => "verified",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CmpOp {
    Lt,
    Le,
    Eq,
    Ne,
    Ge,
    Gt,
}

impl CmpOp {
    fn text(self) -> &'static str {
        match self {
            CmpOp::Lt => "<",
            CmpOp::Le => "<=",
            CmpOp::Eq => "==",
            CmpOp::Ne => "!=",
            CmpOp::Ge => ">=",
            CmpOp::Gt => ">",
        }
    }
    fn apply(self, a: i128, b: i128) -> bool {
        match self {
            CmpOp::Lt => a < b,
            CmpOp::Le => a <= b,
            CmpOp::Eq => a == b,
            CmpOp::Ne => a != b,
            CmpOp::Ge => a >= b,
            CmpOp::Gt => a > b,
        }
    }
}

/// One side of a contract clause. Fixed grammar, canonical text.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Term {
    Input(u8),
    Result,
    Const(i64),
}

impl Term {
    fn text(self) -> String {
        match self {
            Term::Input(i) => format!("x{i}"),
            Term::Result => "result".to_string(),
            Term::Const(c) => c.to_string(),
        }
    }
    fn value(self, inputs: &[i64], result: Option<i64>) -> Option<i128> {
        match self {
            Term::Input(i) => inputs.get(i as usize).map(|v| *v as i128),
            Term::Result => result.map(|v| v as i128),
            Term::Const(c) => Some(c as i128),
        }
    }
}

/// One contract clause: `lhs op rhs`, evaluated in exact i128 math.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Clause {
    pub lhs: Term,
    pub op: CmpOp,
    pub rhs: Term,
}

impl Clause {
    pub fn new(lhs: Term, op: CmpOp, rhs: Term) -> Self {
        Clause { lhs, op, rhs }
    }
    pub fn text(&self) -> String {
        format!("{} {} {}", self.lhs.text(), self.op.text(), self.rhs.text())
    }
    fn holds(&self, inputs: &[i64], result: Option<i64>) -> Option<bool> {
        Some(self.op.apply(
            self.lhs.value(inputs, result)?,
            self.rhs.value(inputs, result)?,
        ))
    }
    fn mentions_result(&self) -> bool {
        self.lhs == Term::Result || self.rhs == Term::Result
    }
    fn is_tautology(&self) -> bool {
        self.lhs == self.rhs && matches!(self.op, CmpOp::Eq | CmpOp::Le | CmpOp::Ge)
    }
    /// Semantic tautology over the declared domain and the full
    /// i64 result range: the clause holds for *every* input in
    /// the domain and *every* possible result, so it constrains
    /// nothing (red measure 2026-12-26, H3: `result <= i64::MAX`
    /// and `result >= i64::MIN` passed the syntactic check).
    /// Decided by interval worst case: each term ranges over an
    /// interval (input: its domain bound; result: all of i64;
    /// const: a point), and distinct terms are independent, so
    /// the clause is a tautology iff it holds at the worst-case
    /// endpoints. Same-term clauses are decided directly.
    fn is_semantic_tautology(&self, domain: &[(i64, i64)]) -> bool {
        if self.lhs == self.rhs {
            return matches!(self.op, CmpOp::Eq | CmpOp::Le | CmpOp::Ge);
        }
        let interval = |term: Term| -> Option<(i128, i128)> {
            Some(match term {
                Term::Input(i) => {
                    let (lo, hi) = domain.get(i as usize)?;
                    (*lo as i128, *hi as i128)
                }
                Term::Result => (i64::MIN as i128, i64::MAX as i128),
                Term::Const(c) => (c as i128, c as i128),
            })
        };
        let (Some((llo, lhi)), Some((rlo, rhi))) = (interval(self.lhs), interval(self.rhs)) else {
            return false; // out-of-arity input: refused elsewhere
        };
        match self.op {
            CmpOp::Lt => lhi < rlo,
            CmpOp::Le => lhi <= rlo,
            CmpOp::Eq => llo == lhi && rlo == rhi && llo == rlo,
            CmpOp::Ne => lhi < rlo || rhi < llo,
            CmpOp::Ge => llo >= rhi,
            CmpOp::Gt => llo > rhi,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effects {
    Pure,
    Reads,
    Writes,
    Io,
}

impl Effects {
    fn text(self) -> &'static str {
        match self {
            Effects::Pure => "pure",
            Effects::Reads => "reads",
            Effects::Writes => "writes",
            Effects::Io => "io",
        }
    }
    fn opcode(self) -> u8 {
        match self {
            Effects::Pure => 0,
            Effects::Reads => 1,
            Effects::Writes => 2,
            Effects::Io => 3,
        }
    }
    fn from_opcode(b: u8) -> Option<Self> {
        Some(match b {
            0 => Effects::Pure,
            1 => Effects::Reads,
            2 => Effects::Writes,
            3 => Effects::Io,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PanicMode {
    Never,
    MayPanic,
}

impl PanicMode {
    fn text(self) -> &'static str {
        match self {
            PanicMode::Never => "never",
            PanicMode::MayPanic => "may-panic",
        }
    }
    fn opcode(self) -> u8 {
        match self {
            PanicMode::Never => 0,
            PanicMode::MayPanic => 1,
        }
    }
    fn from_opcode(b: u8) -> Option<Self> {
        Some(match b {
            0 => PanicMode::Never,
            1 => PanicMode::MayPanic,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OverflowMode {
    Wrapping,
    Saturating,
    Checked,
    ProvenAbsent,
}

impl OverflowMode {
    fn text(self) -> &'static str {
        match self {
            OverflowMode::Wrapping => "wrapping",
            OverflowMode::Saturating => "saturating",
            OverflowMode::Checked => "checked",
            OverflowMode::ProvenAbsent => "proven-absent",
        }
    }
    fn opcode(self) -> u8 {
        match self {
            OverflowMode::Wrapping => 0,
            OverflowMode::Saturating => 1,
            OverflowMode::Checked => 2,
            OverflowMode::ProvenAbsent => 3,
        }
    }
    fn from_opcode(b: u8) -> Option<Self> {
        Some(match b {
            0 => OverflowMode::Wrapping,
            1 => OverflowMode::Saturating,
            2 => OverflowMode::Checked,
            3 => OverflowMode::ProvenAbsent,
            _ => return None,
        })
    }
}

/// Per-segment contract. The declared domain (inclusive bounds per
/// input) is part of the claim, never separable from it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Contract {
    pub requires: Vec<Clause>,
    pub ensures: Vec<Clause>,
    pub effects: Effects,
    pub panics: PanicMode,
    pub overflow: OverflowMode,
    pub domain: Vec<(i64, i64)>,
}

impl Contract {
    /// Canonical text used for hashing and explanation facts. Clause
    /// order is significant: reordering is a contract change.
    pub fn canonical_text(&self) -> String {
        let req: Vec<String> = self.requires.iter().map(|c| c.text()).collect();
        let ens: Vec<String> = self.ensures.iter().map(|c| c.text()).collect();
        let dom: Vec<String> = self
            .domain
            .iter()
            .map(|(lo, hi)| format!("[{lo},{hi}]"))
            .collect();
        format!(
            "requires({});ensures({});effects={};panics={};overflow={};domain({})",
            req.join(","),
            ens.join(","),
            self.effects.text(),
            self.panics.text(),
            self.overflow.text(),
            dom.join(",")
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operand {
    Param(u8),
    Var(u16),
    Const(i64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IrOp {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Min,
    Max,
}

impl IrOp {
    fn opcode(self) -> u8 {
        match self {
            IrOp::Add => 0x10,
            IrOp::Sub => 0x11,
            IrOp::Mul => 0x12,
            IrOp::And => 0x13,
            IrOp::Or => 0x14,
            IrOp::Xor => 0x15,
            IrOp::Min => 0x16,
            IrOp::Max => 0x17,
        }
    }
    fn from_opcode(b: u8) -> Option<Self> {
        Some(match b {
            0x10 => IrOp::Add,
            0x11 => IrOp::Sub,
            0x12 => IrOp::Mul,
            0x13 => IrOp::And,
            0x14 => IrOp::Or,
            0x15 => IrOp::Xor,
            0x16 => IrOp::Min,
            0x17 => IrOp::Max,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Instr {
    pub dst: u16,
    pub op: IrOp,
    pub a: Operand,
    pub b: Operand,
}

/// Atlas-IR v1: SSA, typed i64, explicit overflow mode from the
/// contract. Panic/alloc/unsafe/FFI are not representable; such
/// segments are excluded and declared, never approximated.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrProgram {
    pub params: u8,
    pub instrs: Vec<Instr>,
    pub ret: Operand,
}

impl IrProgram {
    fn canonical_text(&self) -> String {
        fn operand(o: Operand) -> String {
            match o {
                Operand::Param(i) => format!("x{i}"),
                Operand::Var(v) => format!("v{v}"),
                Operand::Const(c) => c.to_string(),
            }
        }
        let mut s = format!("params={};", self.params);
        for ins in &self.instrs {
            s.push_str(&format!(
                "v{}={:?}({},{})",
                ins.dst,
                ins.op,
                operand(ins.a),
                operand(ins.b)
            ));
            s.push(';');
        }
        s.push_str(&format!("ret {}", operand(self.ret)));
        s
    }
}

/// One bound segment record: the 7-field binding (code, contract, IR,
/// bytes, proof, explanation, target/flags) plus provenance fields
/// that never substitute for checking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SegmentRecord {
    pub version: u32,
    pub hash_algo: String,
    pub code: String,
    pub contract: Contract,
    pub ir: IrProgram,
    pub bytes: Vec<u8>,
    pub proof: String,
    pub explanation_facts: Vec<String>,
    pub target_flags: String,
    /// Code<->IR link status. `Unbound` in every v1 record: the
    /// code text is hash-bound, not proven to mean the IR.
    pub code_ir_link: LinkStatus,
    /// Proof<->contract link status. `Unbound` in v1: the proof
    /// string is hash-bound, not axiom-checked against the
    /// contract.
    pub proof_contract_link: LinkStatus,
    /// Target/flags<->bytes link status. `Unbound` in v1: the
    /// target string is hash-bound, not proven to have produced
    /// the bytes.
    pub target_bytes_link: LinkStatus,
    /// Provenance only. A present/valid attestation never skips any
    /// kernel check.
    pub attestation: Option<String>,
    /// When present, bytes actually loaded must equal validated bytes
    /// byte-for-byte.
    pub load_bytes: Option<Vec<u8>>,
    pub binding: String,
}

/// Counts from a successful kernel check, for the inseparable claim
/// line: domain inputs enumerated, inputs satisfying `requires`
/// (the checked denominator), byte length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckReport {
    pub domain_inputs: u64,
    pub checked_inputs: u64,
    pub byte_len: usize,
    /// Link statuses carried through acceptance so a caller
    /// counting "verified segments" cannot mistake this report
    /// for a code/proof/target proof (H3). All `Unbound` in v1.
    pub code_ir_link: LinkStatus,
    /// See `code_ir_link`.
    pub proof_contract_link: LinkStatus,
    /// See `code_ir_link`.
    pub target_bytes_link: LinkStatus,
}

fn push_field(buf: &mut Vec<u8>, name: &str, value: &[u8]) {
    buf.extend_from_slice(name.as_bytes());
    buf.push(0);
    buf.extend_from_slice(&(value.len() as u64).to_le_bytes());
    buf.extend_from_slice(value);
}

/// The 7-field binding digest: SHA-256 over length-prefixed fields in
/// fixed order (code, contract, IR, bytes, proof, explanation,
/// target/flags). Length-prefixing makes field boundaries
/// unambiguous; no second serialisation reads differently.
pub fn compute_binding(record: &SegmentRecord) -> String {
    let mut buf = Vec::new();
    push_field(&mut buf, "code", record.code.as_bytes());
    push_field(
        &mut buf,
        "contract",
        record.contract.canonical_text().as_bytes(),
    );
    push_field(&mut buf, "ir", record.ir.canonical_text().as_bytes());
    push_field(&mut buf, "bytes", &record.bytes);
    push_field(&mut buf, "proof", record.proof.as_bytes());
    let mut expl = Vec::new();
    for fact in &record.explanation_facts {
        push_field(&mut expl, "fact", fact.as_bytes());
    }
    push_field(&mut buf, "explanation", &expl);
    push_field(&mut buf, "target_flags", record.target_flags.as_bytes());
    // Link statuses are bound too: flipping Unbound->Verified
    // (or back) breaks the binding, so the declaration cannot
    // be edited silently after the fact.
    push_field(
        &mut buf,
        "code_ir_link",
        record.code_ir_link.text().as_bytes(),
    );
    push_field(
        &mut buf,
        "proof_contract_link",
        record.proof_contract_link.text().as_bytes(),
    );
    push_field(
        &mut buf,
        "target_bytes_link",
        record.target_bytes_link.text().as_bytes(),
    );
    sha256_hex(&buf)
}

/// Deterministic explanation facts required for completeness: every
/// contract clause, effects/panic/overflow, domain, byte length and
/// hash, target/flags, code/IR/proof hashes, obligation status.
/// Missing or extra facts refuse (no-omission, no invention).
pub fn required_facts(record: &SegmentRecord) -> Vec<String> {
    let mut facts = vec![
        format!("code_sha256={}", sha256_hex(record.code.as_bytes())),
        format!(
            "ir_sha256={}",
            sha256_hex(record.ir.canonical_text().as_bytes())
        ),
        format!("proof_sha256={}", sha256_hex(record.proof.as_bytes())),
        format!("effects={}", record.contract.effects.text()),
        format!("panics={}", record.contract.panics.text()),
        format!("overflow={}", record.contract.overflow.text()),
        format!("bytes_len={}", record.bytes.len()),
        format!("bytes_sha256={}", sha256_hex(&record.bytes)),
        format!("target_flags={}", record.target_flags),
        format!("code_ir_link={}", record.code_ir_link.text()),
        format!("proof_contract_link={}", record.proof_contract_link.text()),
        format!("target_bytes_link={}", record.target_bytes_link.text()),
        "obligation_status=kernel-checked".to_string(),
    ];
    for clause in &record.contract.requires {
        facts.push(format!("requires: {}", clause.text()));
    }
    for clause in &record.contract.ensures {
        facts.push(format!("ensures: {}", clause.text()));
    }
    for (i, (lo, hi)) in record.contract.domain.iter().enumerate() {
        facts.push(format!("domain x{i} in [{lo},{hi}]"));
    }
    facts
}

fn encode_operand(buf: &mut Vec<u8>, operand: Operand) {
    match operand {
        Operand::Param(i) => {
            buf.push(0);
            buf.push(i);
        }
        Operand::Var(v) => {
            buf.push(1);
            buf.extend_from_slice(&v.to_le_bytes());
        }
        Operand::Const(c) => {
            buf.push(2);
            buf.extend_from_slice(&c.to_le_bytes());
        }
    }
}

/// Untrusted producer: canonical bytecode for a contract+IR pair.
/// The kernel never trusts these bytes; it decodes, re-encodes, and
/// emulates them against the IR and contract. Refuses (never
/// truncates) above [`MAX_INSTRS`] instructions: the count field
/// is u16 and a silent `as u16` cast encoded 65,536 instructions
/// as count 0 (M8).
pub fn encode_bytes(contract: &Contract, ir: &IrProgram) -> Result<Vec<u8>, String> {
    if ir.instrs.len() > MAX_INSTRS {
        return Err(format!(
            "ir has {} instructions, above MAX_INSTRS {MAX_INSTRS}; refusing to encode (no truncation)",
            ir.instrs.len()
        ));
    }
    let mut buf = Vec::new();
    buf.extend_from_slice(b"ATB");
    buf.push(1); // bytecode version
    buf.push(contract.effects.opcode());
    buf.push(contract.panics.opcode());
    buf.push(contract.overflow.opcode());
    buf.push(ir.params);
    buf.extend_from_slice(&(ir.instrs.len() as u16).to_le_bytes());
    for ins in &ir.instrs {
        buf.push(ins.op.opcode());
        buf.extend_from_slice(&ins.dst.to_le_bytes());
        encode_operand(&mut buf, ins.a);
        encode_operand(&mut buf, ins.b);
    }
    buf.push(0x20); // ret marker
    encode_operand(&mut buf, ir.ret);
    buf.push(0xC3); // terminator
    Ok(buf)
}

struct Decoded {
    effects: Effects,
    panics: PanicMode,
    overflow: OverflowMode,
    ir: IrProgram,
}

fn decode_operand(bytes: &[u8], pos: &mut usize) -> Result<Operand, String> {
    let tag = *bytes.get(*pos).ok_or("bytes truncated at operand")?;
    *pos += 1;
    match tag {
        0 => {
            let i = *bytes.get(*pos).ok_or("bytes truncated at param")?;
            *pos += 1;
            Ok(Operand::Param(i))
        }
        1 => {
            let raw = bytes.get(*pos..*pos + 2).ok_or("bytes truncated at var")?;
            *pos += 2;
            Ok(Operand::Var(u16::from_le_bytes([raw[0], raw[1]])))
        }
        2 => {
            let raw = bytes
                .get(*pos..*pos + 8)
                .ok_or("bytes truncated at const")?;
            *pos += 8;
            let mut arr = [0u8; 8];
            arr.copy_from_slice(raw);
            Ok(Operand::Const(i64::from_le_bytes(arr)))
        }
        other => Err(format!("unknown operand tag {other}")),
    }
}

/// Strict decoder: rejects unknown opcodes, truncation, and trailing
/// bytes. Canonicality is enforced by the caller re-encoding.
fn decode_bytes(bytes: &[u8]) -> Result<Decoded, String> {
    if bytes.len() < 11 {
        return Err("bytes too short".to_string());
    }
    if &bytes[0..3] != b"ATB" {
        return Err("bytes magic mismatch".to_string());
    }
    if bytes[3] != 1 {
        return Err(format!("bytecode version {} refused", bytes[3]));
    }
    let effects = Effects::from_opcode(bytes[4]).ok_or("unknown effects opcode")?;
    let panics = PanicMode::from_opcode(bytes[5]).ok_or("unknown panic opcode")?;
    let overflow = OverflowMode::from_opcode(bytes[6]).ok_or("unknown overflow opcode")?;
    let params = bytes[7];
    let count = u16::from_le_bytes([bytes[8], bytes[9]]) as usize;
    let mut pos = 10usize;
    let mut instrs = Vec::new();
    for _ in 0..count {
        let opcode = *bytes.get(pos).ok_or("bytes truncated at instr")?;
        pos += 1;
        let op = IrOp::from_opcode(opcode)
            .ok_or_else(|| format!("unknown instr opcode {opcode:#04x}"))?;
        let raw = bytes.get(pos..pos + 2).ok_or("bytes truncated at dst")?;
        let dst = u16::from_le_bytes([raw[0], raw[1]]);
        pos += 2;
        let a = decode_operand(bytes, &mut pos)?;
        let b = decode_operand(bytes, &mut pos)?;
        instrs.push(Instr { dst, op, a, b });
    }
    if bytes.get(pos) != Some(&0x20) {
        return Err("bytes missing ret marker".to_string());
    }
    pos += 1;
    let ret = decode_operand(bytes, &mut pos)?;
    if bytes.get(pos) != Some(&0xC3) {
        return Err("bytes missing terminator".to_string());
    }
    pos += 1;
    if pos != bytes.len() {
        return Err("bytes have trailing data".to_string());
    }
    Ok(Decoded {
        effects,
        panics,
        overflow,
        ir: IrProgram {
            params,
            instrs,
            ret,
        },
    })
}

fn check_ir_well_formed(ir: &IrProgram, errors: &mut Vec<String>) {
    let mut defined: Vec<u16> = Vec::new();
    let operand_ok = |operand: Operand, defined: &[u16]| -> bool {
        match operand {
            Operand::Param(i) => i < ir.params,
            Operand::Var(v) => defined.contains(&v),
            Operand::Const(_) => true,
        }
    };
    for ins in &ir.instrs {
        if defined.contains(&ins.dst) {
            errors.push(format!("ir: duplicate definition v{}", ins.dst));
        }
        if !operand_ok(ins.a, &defined) || !operand_ok(ins.b, &defined) {
            errors.push(format!(
                "ir: v{} uses undefined/out-of-range operand",
                ins.dst
            ));
        }
        defined.push(ins.dst);
    }
    if !operand_ok(ir.ret, &defined) {
        errors.push("ir: ret uses undefined/out-of-range operand".to_string());
    }
}

fn eval_ir(ir: &IrProgram, inputs: &[i64], overflow: OverflowMode) -> Result<i64, String> {
    fn operand_value(operand: Operand, inputs: &[i64], vars: &[(u16, i64)]) -> Result<i64, String> {
        match operand {
            Operand::Param(i) => inputs
                .get(i as usize)
                .copied()
                .ok_or_else(|| "param out of range".to_string()),
            Operand::Var(v) => vars
                .iter()
                .find(|(id, _)| *id == v)
                .map(|(_, value)| *value)
                .ok_or_else(|| "var undefined".to_string()),
            Operand::Const(c) => Ok(c),
        }
    }
    fn arith(op: IrOp, a: i64, b: i64, overflow: OverflowMode) -> Result<i64, String> {
        let exact: i128 = match op {
            IrOp::Add => a as i128 + b as i128,
            IrOp::Sub => a as i128 - b as i128,
            IrOp::Mul => a as i128 * b as i128,
            IrOp::And => return Ok(a & b),
            IrOp::Or => return Ok(a | b),
            IrOp::Xor => return Ok(a ^ b),
            IrOp::Min => return Ok(a.min(b)),
            IrOp::Max => return Ok(a.max(b)),
        };
        match overflow {
            OverflowMode::Wrapping => Ok(exact as i64),
            OverflowMode::Saturating => Ok(exact.clamp(i64::MIN as i128, i64::MAX as i128) as i64),
            OverflowMode::Checked | OverflowMode::ProvenAbsent => {
                if exact < i64::MIN as i128 || exact > i64::MAX as i128 {
                    Err(format!("overflow under {} mode", overflow.text()))
                } else {
                    Ok(exact as i64)
                }
            }
        }
    }
    let mut vars: Vec<(u16, i64)> = Vec::new();
    for ins in &ir.instrs {
        let a = operand_value(ins.a, inputs, &vars)?;
        let b = operand_value(ins.b, inputs, &vars)?;
        vars.push((ins.dst, arith(ins.op, a, b, overflow)?));
    }
    operand_value(ir.ret, inputs, &vars)
}

/// Build an honest record: producer bytes, complete explanation
/// facts, and binding are derived; the kernel still re-checks all of
/// it on acceptance. All three link statuses start
/// [`LinkStatus::Unbound`] -- building a record proves no link.
/// Refuses when the IR exceeds [`MAX_INSTRS`] (producer refusal,
/// never a truncated encoding).
pub fn build_record(
    code: &str,
    contract: Contract,
    ir: IrProgram,
    proof: &str,
    target_flags: &str,
) -> Result<SegmentRecord, String> {
    let bytes = encode_bytes(&contract, &ir)?;
    let mut record = SegmentRecord {
        version: RECORD_VERSION,
        hash_algo: HASH_ALGO.to_string(),
        code: code.to_string(),
        contract,
        ir,
        bytes,
        proof: proof.to_string(),
        explanation_facts: Vec::new(),
        target_flags: target_flags.to_string(),
        code_ir_link: LinkStatus::Unbound,
        proof_contract_link: LinkStatus::Unbound,
        target_bytes_link: LinkStatus::Unbound,
        attestation: None,
        load_bytes: None,
        binding: String::new(),
    };
    record.explanation_facts = required_facts(&record);
    record.binding = compute_binding(&record);
    Ok(record)
}

/// Re-derive explanation facts and binding after a deliberate change
/// (the honest rebind path; attackers in tests use it too, which is
/// exactly why binding alone never accepts).
pub fn rebind(record: &mut SegmentRecord) {
    record.explanation_facts = required_facts(record);
    record.binding = compute_binding(record);
}

/// Checker kernel: the sole acceptance path. Runs every check on
/// every acceptance — version/hash pinning, subset admission,
/// contract non-vacuity shape, IR well-formedness, strict byte
/// decode + canonical re-encode, contract/bytes declaration match,
/// load-byte equality, explanation completeness, binding, and
/// exhaustive domain semantics (bytes result == IR result, ensures
/// holds, non-vacuity counted). Returns all refusal reasons found
/// before the semantic stage, or the first semantic counterexample.
pub fn verify(record: &SegmentRecord) -> Result<CheckReport, Vec<String>> {
    let mut errors: Vec<String> = Vec::new();
    if record.version != RECORD_VERSION {
        errors.push(format!("record version {} refused", record.version));
    }
    if record.hash_algo != HASH_ALGO {
        errors.push(format!("hash algorithm {:?} refused", record.hash_algo));
    }
    // Unbound-link declaration (H3): empty bound strings refuse,
    // and a claimed Verified link refuses -- v1 has no
    // extractor/proof-verifier/target checker to honour it, so
    // the claim itself is the forgery. Unbound is the honest
    // state and is carried into the CheckReport.
    for (name, value) in [
        ("code", &record.code),
        ("proof", &record.proof),
        ("target_flags", &record.target_flags),
    ] {
        if value.trim().is_empty() {
            errors.push(format!(
                "{name} is empty (bound string must name something)"
            ));
        }
    }
    for (name, status) in [
        ("code_ir_link", record.code_ir_link),
        ("proof_contract_link", record.proof_contract_link),
        ("target_bytes_link", record.target_bytes_link),
    ] {
        if status == LinkStatus::Verified {
            errors.push(format!(
                "{name}=verified claimed but v1 has no checker for this link; refused (declare unbound)"
            ));
        }
    }
    if record.ir.instrs.len() > MAX_INSTRS {
        errors.push(format!(
            "ir has {} instructions, above MAX_INSTRS {MAX_INSTRS}",
            record.ir.instrs.len()
        ));
    }
    let contract = &record.contract;
    if contract.effects != Effects::Pure {
        errors.push(format!(
            "effects={} outside v1 subset (pure only)",
            contract.effects.text()
        ));
    }
    if contract.panics != PanicMode::Never {
        errors.push("panics=may-panic outside v1 subset (never only)".to_string());
    }
    if contract.domain.is_empty() {
        errors.push("domain is empty".to_string());
    }
    if contract.domain.len() != record.ir.params as usize {
        errors.push("domain arity != ir params".to_string());
    }
    let mut domain_inputs: i128 = 1;
    for (lo, hi) in &contract.domain {
        if lo > hi {
            errors.push(format!("domain bound [{lo},{hi}] inverted"));
        }
        domain_inputs = domain_inputs.saturating_mul(*hi as i128 - *lo as i128 + 1);
    }
    if domain_inputs > MAX_DOMAIN_INPUTS {
        errors.push(format!(
            "domain product {domain_inputs} exceeds exhaustive bound {MAX_DOMAIN_INPUTS}"
        ));
    }
    for clause in &contract.requires {
        if clause.mentions_result() {
            errors.push(format!(
                "requires clause mentions result: {}",
                clause.text()
            ));
        }
    }
    if contract.ensures.is_empty() {
        errors.push("ensures is empty (vacuous contract)".to_string());
    }
    if !contract.ensures.iter().any(|c| c.mentions_result()) {
        errors.push("ensures never constrains result (vacuous contract)".to_string());
    }
    for clause in &contract.ensures {
        if clause.is_tautology() || clause.is_semantic_tautology(&contract.domain) {
            errors.push(format!(
                "ensures clause is a tautology (constrains no result value): {}",
                clause.text()
            ));
        }
    }
    // Checker-work bound (M8): exhaustive checking is
    // domain x instructions; refuse above the declared bound
    // instead of running unbounded.
    let work = domain_inputs.saturating_mul((record.ir.instrs.len() as i128).max(1));
    if work > MAX_CHECK_WORK {
        errors.push(format!(
            "checker work {work} (domain {domain_inputs} x instrs {}) exceeds bound {MAX_CHECK_WORK}",
            record.ir.instrs.len()
        ));
    }
    for clause in contract.requires.iter().chain(contract.ensures.iter()) {
        for term in [clause.lhs, clause.rhs] {
            if let Term::Input(i) = term {
                if i as usize >= contract.domain.len() {
                    errors.push(format!("clause input x{i} outside domain arity"));
                }
            }
        }
    }
    check_ir_well_formed(&record.ir, &mut errors);

    let decoded = match decode_bytes(&record.bytes) {
        Ok(decoded) => Some(decoded),
        Err(e) => {
            errors.push(format!("bytes decode: {e}"));
            None
        }
    };
    if let Some(decoded) = &decoded {
        // Canonicality: decoded bytes must re-encode to themselves.
        let mut reencoded_contract = contract.clone();
        reencoded_contract.effects = decoded.effects;
        reencoded_contract.panics = decoded.panics;
        reencoded_contract.overflow = decoded.overflow;
        match encode_bytes(&reencoded_contract, &decoded.ir) {
            Ok(reencoded) if reencoded == record.bytes => {}
            Ok(_) => errors.push("bytes are not the canonical encoding".to_string()),
            Err(e) => errors.push(format!("bytes re-encode refused: {e}")),
        }
        if decoded.effects != contract.effects {
            errors.push("bytes effects opcode != contract effects".to_string());
        }
        if decoded.panics != contract.panics {
            errors.push("bytes panic opcode != contract panics".to_string());
        }
        if decoded.overflow != contract.overflow {
            errors.push("bytes overflow opcode != contract overflow".to_string());
        }
        if decoded.ir != record.ir {
            errors.push("decoded bytes IR != bound IR".to_string());
        }
    }
    if let Some(load) = &record.load_bytes {
        if *load != record.bytes {
            errors.push("load bytes != validated bytes".to_string());
        }
    }
    if record.explanation_facts != required_facts(record) {
        errors.push("explanation facts != required fact set".to_string());
    }
    if record.binding != compute_binding(record) {
        errors.push("binding mismatch (a bound field changed)".to_string());
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    let decoded = decoded.expect("decoded when no errors");

    // Exhaustive semantics over the declared domain, boundaries
    // included. Attestation is deliberately not consulted.
    let mut checked: u64 = 0;
    let mut inputs: Vec<i64> = contract.domain.iter().map(|(lo, _)| *lo).collect();
    loop {
        let requires_hold = contract
            .requires
            .iter()
            .all(|c| c.holds(&inputs, None) == Some(true));
        if requires_hold {
            checked += 1;
            let ir_result = eval_ir(&record.ir, &inputs, contract.overflow)
                .map_err(|e| vec![format!("ir eval at {inputs:?}: {e}")])?;
            let bytes_result = eval_ir(&decoded.ir, &inputs, decoded.overflow)
                .map_err(|e| vec![format!("bytes eval at {inputs:?}: {e}")])?;
            if ir_result != bytes_result {
                return Err(vec![format!(
                    "bytes result {bytes_result} != ir result {ir_result} at {inputs:?}"
                )]);
            }
            for clause in &contract.ensures {
                if clause.holds(&inputs, Some(ir_result)) != Some(true) {
                    return Err(vec![format!(
                        "ensures violated: {} at inputs {inputs:?} result {ir_result}",
                        clause.text()
                    )]);
                }
            }
        }
        // Odometer over inclusive bounds; i128 step avoids i64 wrap.
        let mut idx = inputs.len();
        loop {
            if idx == 0 {
                if checked == 0 {
                    return Err(vec![
                        "vacuous contract: no domain input satisfies requires".to_string()
                    ]);
                }
                return Ok(CheckReport {
                    domain_inputs: domain_inputs as u64,
                    checked_inputs: checked,
                    byte_len: record.bytes.len(),
                    code_ir_link: record.code_ir_link,
                    proof_contract_link: record.proof_contract_link,
                    target_bytes_link: record.target_bytes_link,
                });
            }
            idx -= 1;
            if (inputs[idx] as i128) < contract.domain[idx].1 as i128 {
                inputs[idx] += 1;
                break;
            }
            inputs[idx] = contract.domain[idx].0;
        }
    }
}

/// Directional proof obligations generated by a change. Reuse
/// directions (strengthen `requires`, weaken `ensures`, bytes-only
/// swap) deliberately demand no re-proof; every direction that could
/// break the claim does.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Obligation {
    ReproveEnsures,
    RecheckBytesEqIr,
    RecheckAbiEffects,
    ReverifyProofAxioms,
    RecheckExplanationCompleteness,
    RegenExplanation,
    Rebind,
    /// Load bytes changed: re-verify loaded == validated.
    RecheckLoadBytes,
    /// Record version or hash algorithm changed: the format
    /// pinning itself must be re-verified; no evidence is
    /// reusable across a format/hash swap (M6).
    ReverifyRecordFormat,
    /// Requires/ensures changed in a direction that could
    /// vacuate the contract (empty/tautological ensures,
    /// unsatisfiable requires): non-vacuity must be rechecked
    /// even when ensures evidence is reused (M6).
    RecheckNonVacuity,
}

fn clause_subset(a: &[Clause], b: &[Clause]) -> bool {
    a.iter().all(|c| b.contains(c))
}

/// Ensures shape that vacuates the contract: empty, never
/// mentions result, or any clause is a (semantic) tautology.
fn ensures_vacuous_shape(contract: &Contract) -> bool {
    contract.ensures.is_empty()
        || !contract.ensures.iter().any(|c| c.mentions_result())
        || contract
            .ensures
            .iter()
            .any(|c| c.is_semantic_tautology(&contract.domain))
}

/// Requires provably unsatisfiable over the declared domain by
/// interval reasoning: per-input bounds from Input-vs-Const
/// clauses (both orientations), const-vs-const false clauses,
/// and same-term impossible comparisons. Sound (never calls a
/// satisfiable requires unsatisfiable); incomplete by design --
/// the kernel's exhaustive check is the complete decision, this
/// only forces the obligation.
fn requires_provably_unsat(contract: &Contract) -> bool {
    let mut bounds: Vec<(i128, i128)> = contract
        .domain
        .iter()
        .map(|(lo, hi)| (*lo as i128, *hi as i128))
        .collect();
    for clause in &contract.requires {
        // Normalise to Input(i) op Const(c) when possible.
        let (idx, op, c) = match (clause.lhs, clause.rhs) {
            (Term::Input(i), Term::Const(c)) => (i, clause.op, c as i128),
            (Term::Const(c), Term::Input(i)) => (
                i,
                match clause.op {
                    CmpOp::Lt => CmpOp::Gt,
                    CmpOp::Le => CmpOp::Ge,
                    CmpOp::Eq => CmpOp::Eq,
                    CmpOp::Ne => CmpOp::Ne,
                    CmpOp::Ge => CmpOp::Le,
                    CmpOp::Gt => CmpOp::Lt,
                },
                c as i128,
            ),
            (Term::Const(a), Term::Const(b)) => {
                if !clause.op.apply(a as i128, b as i128) {
                    return true;
                }
                continue;
            }
            (a, b) if a == b => {
                if matches!(clause.op, CmpOp::Lt | CmpOp::Gt | CmpOp::Ne) {
                    return true;
                }
                continue;
            }
            _ => continue,
        };
        let Some(bound) = bounds.get_mut(idx as usize) else {
            return true; // input outside domain arity
        };
        match op {
            CmpOp::Lt => bound.1 = bound.1.min(c - 1),
            CmpOp::Le => bound.1 = bound.1.min(c),
            CmpOp::Eq => {
                bound.0 = bound.0.max(c);
                bound.1 = bound.1.min(c);
            }
            CmpOp::Ne => {
                if bound.0 == bound.1 && bound.0 == c {
                    return true;
                }
            }
            CmpOp::Ge => bound.0 = bound.0.max(c),
            CmpOp::Gt => bound.0 = bound.0.max(c + 1),
        }
        if bound.0 > bound.1 {
            return true;
        }
    }
    bounds.iter().any(|(lo, hi)| lo > hi)
}

/// Classify `old -> new` and return obligations in fixed order.
/// No change returns an empty list (all evidence reusable).
pub fn obligations_on_change(old: &SegmentRecord, new: &SegmentRecord) -> Vec<Obligation> {
    let mut out: Vec<Obligation> = Vec::new();
    let mut push = |o: Obligation| {
        if !out.contains(&o) {
            out.push(o);
        }
    };
    let code_changed = old.code != new.code;
    let ir_changed = old.ir != new.ir;
    let bytes_changed = old.bytes != new.bytes;
    let proof_changed = old.proof != new.proof;
    let expl_changed = old.explanation_facts != new.explanation_facts;
    let target_changed = old.target_flags != new.target_flags;
    // Fields the old classifier ignored entirely (M6): each of
    // these swaps used to yield obligations [] although verify()
    // rejects the result.
    let load_changed = old.load_bytes != new.load_bytes;
    let format_changed = old.version != new.version || old.hash_algo != new.hash_algo;
    let binding_changed = old.binding != new.binding;
    let link_changed = old.code_ir_link != new.code_ir_link
        || old.proof_contract_link != new.proof_contract_link
        || old.target_bytes_link != new.target_bytes_link;
    let (oc, nc) = (&old.contract, &new.contract);
    let requires_weakened = !clause_subset(&oc.requires, &nc.requires);
    let ensures_strengthened = !clause_subset(&nc.ensures, &oc.ensures);
    let decl_changed = oc.effects != nc.effects
        || oc.panics != nc.panics
        || oc.overflow != nc.overflow
        || oc.domain != nc.domain;

    if code_changed || ir_changed {
        push(Obligation::ReproveEnsures);
        push(Obligation::RecheckBytesEqIr);
        push(Obligation::RegenExplanation);
    }
    if requires_weakened || ensures_strengthened || decl_changed {
        push(Obligation::ReproveEnsures);
    }
    if decl_changed || target_changed {
        push(Obligation::RecheckBytesEqIr);
        push(Obligation::RecheckAbiEffects);
    }
    if bytes_changed && !ir_changed {
        push(Obligation::RecheckBytesEqIr);
    }
    if proof_changed {
        push(Obligation::ReverifyProofAxioms);
    }
    if expl_changed && !code_changed && !ir_changed {
        push(Obligation::RecheckExplanationCompleteness);
    }
    if load_changed {
        push(Obligation::RecheckLoadBytes);
    }
    if format_changed {
        // No evidence crosses a version/hash swap unexamined.
        push(Obligation::ReverifyRecordFormat);
        push(Obligation::ReproveEnsures);
        push(Obligation::RecheckBytesEqIr);
        push(Obligation::ReverifyProofAxioms);
    }
    if binding_changed {
        // The binding digest itself changed with no field
        // change explaining it: rebind/recheck, never reuse.
        push(Obligation::RecheckExplanationCompleteness);
    }
    if link_changed {
        // A link-status flip is a claim change: explanation
        // facts carry it and a Verified claim must be refused /
        // re-examined, never silently reused.
        push(Obligation::RecheckExplanationCompleteness);
        push(Obligation::ReverifyProofAxioms);
    }
    // Non-vacuity direction (M6): strengthening requires or
    // weakening ensures reuses ensures evidence, but either can
    // vacuate the contract (unsatisfiable requires, empty or
    // tautological ensures), so non-vacuity is always rechecked
    // on a requires/ensures change, and a provably vacuous new
    // shape demands re-proof as well.
    if oc.requires != nc.requires || oc.ensures != nc.ensures || oc.domain != nc.domain {
        push(Obligation::RecheckNonVacuity);
    }
    if ensures_vacuous_shape(nc) && !ensures_vacuous_shape(oc) {
        push(Obligation::ReproveEnsures);
    }
    if requires_provably_unsat(nc) && !requires_provably_unsat(oc) {
        push(Obligation::ReproveEnsures);
    }
    let any_change = code_changed
        || ir_changed
        || bytes_changed
        || proof_changed
        || expl_changed
        || target_changed
        || load_changed
        || format_changed
        || binding_changed
        || link_changed
        || oc != nc;
    if any_change {
        push(Obligation::Rebind);
    }
    out.sort();
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn clamp_record() -> SegmentRecord {
        // clamp10(x) = min(max(x, -10), 10), domain [-16, 16]
        let contract = Contract {
            requires: vec![],
            ensures: vec![
                Clause::new(Term::Result, CmpOp::Le, Term::Const(10)),
                Clause::new(Term::Result, CmpOp::Ge, Term::Const(-10)),
            ],
            effects: Effects::Pure,
            panics: PanicMode::Never,
            overflow: OverflowMode::ProvenAbsent,
            domain: vec![(-16, 16)],
        };
        let ir = IrProgram {
            params: 1,
            instrs: vec![
                Instr {
                    dst: 0,
                    op: IrOp::Max,
                    a: Operand::Param(0),
                    b: Operand::Const(-10),
                },
                Instr {
                    dst: 1,
                    op: IrOp::Min,
                    a: Operand::Var(0),
                    b: Operand::Const(10),
                },
            ],
            ret: Operand::Var(1),
        };
        build_record(
            "fn clamp10(x: i64) -> i64 { x.clamp(-10, 10) }",
            contract,
            ir,
            "ClampContract.lean:clamp10_ensures",
            "x86_64-unknown-linux-gnu opt=2 panic=abort",
        )
        .expect("honest record builds")
    }

    fn mul_add_record() -> SegmentRecord {
        // mul_add(x, y) = x*y + x wrapping, domain [-16,16]^2
        let contract = Contract {
            requires: vec![Clause::new(Term::Input(0), CmpOp::Ge, Term::Const(-16))],
            ensures: vec![Clause::new(Term::Result, CmpOp::Ge, Term::Const(-272))],
            effects: Effects::Pure,
            panics: PanicMode::Never,
            overflow: OverflowMode::Wrapping,
            domain: vec![(-16, 16), (-16, 16)],
        };
        let ir = IrProgram {
            params: 2,
            instrs: vec![
                Instr {
                    dst: 0,
                    op: IrOp::Mul,
                    a: Operand::Param(0),
                    b: Operand::Param(1),
                },
                Instr {
                    dst: 1,
                    op: IrOp::Add,
                    a: Operand::Var(0),
                    b: Operand::Param(0),
                },
            ],
            ret: Operand::Var(1),
        };
        build_record(
            "fn mul_add(x: i64, y: i64) -> i64 { x.wrapping_mul(y).wrapping_add(x) }",
            contract,
            ir,
            "MulAdd.lean:mul_add_ensures",
            "x86_64-unknown-linux-gnu opt=2 panic=abort",
        )
        .expect("honest record builds")
    }

    fn guarded_record() -> SegmentRecord {
        // result = x + 1 only claimed for x <= 10; domain [-16, 16]
        let contract = Contract {
            requires: vec![Clause::new(Term::Input(0), CmpOp::Le, Term::Const(10))],
            ensures: vec![Clause::new(Term::Result, CmpOp::Le, Term::Const(11))],
            effects: Effects::Pure,
            panics: PanicMode::Never,
            overflow: OverflowMode::Checked,
            domain: vec![(-16, 16)],
        };
        let ir = IrProgram {
            params: 1,
            instrs: vec![Instr {
                dst: 0,
                op: IrOp::Add,
                a: Operand::Param(0),
                b: Operand::Const(1),
            }],
            ret: Operand::Var(0),
        };
        build_record(
            "fn inc(x: i64) -> i64 { x + 1 }",
            contract,
            ir,
            "Inc.lean:inc_ensures",
            "x86_64-unknown-linux-gnu opt=2 panic=abort",
        )
        .expect("honest record builds")
    }

    fn saturating_record() -> SegmentRecord {
        let contract = Contract {
            requires: vec![],
            ensures: vec![Clause::new(Term::Result, CmpOp::Ge, Term::Input(0))],
            effects: Effects::Pure,
            panics: PanicMode::Never,
            overflow: OverflowMode::Saturating,
            domain: vec![(i64::MAX - 1, i64::MAX)],
        };
        let ir = IrProgram {
            params: 1,
            instrs: vec![Instr {
                dst: 0,
                op: IrOp::Add,
                a: Operand::Param(0),
                b: Operand::Const(1),
            }],
            ret: Operand::Var(0),
        };
        build_record(
            "fn inc_sat(x: i64) -> i64 { x.saturating_add(1) }",
            contract,
            ir,
            "IncSat.lean:inc_sat_ensures",
            "x86_64-unknown-linux-gnu opt=2 panic=abort",
        )
        .expect("honest record builds")
    }

    #[test]
    fn honest_records_pass_with_exact_counts() {
        let clamp = verify(&clamp_record()).expect("clamp honest");
        assert_eq!(clamp.domain_inputs, 33);
        assert_eq!(clamp.checked_inputs, 33);
        let mul = verify(&mul_add_record()).expect("mul_add honest");
        assert_eq!(mul.domain_inputs, 1089);
        assert_eq!(mul.checked_inputs, 1089);
        let guarded = verify(&guarded_record()).expect("guarded honest");
        assert_eq!(guarded.domain_inputs, 33);
        assert_eq!(guarded.checked_inputs, 27); // x in [-16, 10]
        let sat = verify(&saturating_record()).expect("saturating honest");
        assert_eq!(sat.checked_inputs, 2);
        // Attested + load-bytes honest variants also pass.
        let mut attested = clamp_record();
        attested.attestation = Some("signed:honest".to_string());
        attested.load_bytes = Some(attested.bytes.clone());
        assert!(verify(&attested).is_ok());
        println!("honest: 5/5 accepted");
    }

    /// Modelled "before": binding-hash-only acceptance (integrity
    /// mistaken for truth). Attacks below recompute the binding, so
    /// this baseline accepts them; the kernel must not.
    fn naive_accept(record: &SegmentRecord) -> bool {
        record.binding == compute_binding(record)
    }

    fn semantic_attacks() -> Vec<(&'static str, SegmentRecord)> {
        let base = clamp_record();
        let mut attacks: Vec<(&'static str, SegmentRecord)> = Vec::new();
        let mut add = |name: &'static str, mut r: SegmentRecord| {
            rebind(&mut r); // attacker recomputes facts + binding
            attacks.push((name, r));
        };
        // False ensures (result <= 9 fails at x = 16).
        let mut r = base.clone();
        r.contract.ensures[0].rhs = Term::Const(9);
        add("false-ensures", r);
        // Ensures wrong only at the domain boundary x = 16.
        let mut r = base.clone();
        r.contract.ensures = vec![Clause::new(Term::Result, CmpOp::Lt, Term::Const(10))];
        add("boundary-only-false-ensures", r);
        // Vacuous requires: no domain input satisfies x > 100.
        let mut r = base.clone();
        r.contract.requires = vec![Clause::new(Term::Input(0), CmpOp::Gt, Term::Const(100))];
        add("vacuous-requires", r);
        // Empty ensures.
        let mut r = base.clone();
        r.contract.ensures = vec![];
        add("empty-ensures", r);
        // Tautological ensures.
        let mut r = base.clone();
        r.contract.ensures = vec![Clause::new(Term::Result, CmpOp::Eq, Term::Result)];
        add("tautology-ensures", r);
        // Ensures that never constrains the result.
        let mut r = base.clone();
        r.contract.ensures = vec![Clause::new(Term::Input(0), CmpOp::Le, Term::Const(16))];
        add("result-unconstrained-ensures", r);
        // Effect claim outside subset.
        let mut r = base.clone();
        r.contract.effects = Effects::Writes;
        r.bytes = encode_bytes(&r.contract, &r.ir).expect("encode");
        add("writes-effect", r);
        // Bytes effect opcode disagrees with pure contract.
        let mut r = base.clone();
        r.bytes[4] = Effects::Io.opcode();
        add("bytes-effect-mismatch", r);
        // May-panic declaration.
        let mut r = base.clone();
        r.contract.panics = PanicMode::MayPanic;
        r.bytes = encode_bytes(&r.contract, &r.ir).expect("encode");
        add("may-panic", r);
        // Overflow opcode in bytes disagrees with contract.
        let mut r = base.clone();
        r.bytes[6] = OverflowMode::Wrapping.opcode();
        add("bytes-overflow-mismatch", r);
        // Checked overflow actually overflows on the domain.
        let mut r = saturating_record();
        r.contract.overflow = OverflowMode::Checked;
        r.bytes = encode_bytes(&r.contract, &r.ir).expect("encode");
        add("checked-overflow-occurs", r);
        // Truncated bytes.
        let mut r = base.clone();
        r.bytes.truncate(r.bytes.len() - 1);
        add("truncated-bytes", r);
        // Trailing bytes after terminator.
        let mut r = base.clone();
        r.bytes.push(0x90);
        add("trailing-bytes", r);
        // Unknown instruction opcode.
        let mut r = base.clone();
        r.bytes[10] = 0xFF;
        add("unknown-opcode", r);
        // Bytecode version bump.
        let mut r = base.clone();
        r.bytes[3] = 2;
        add("bytecode-version-2", r);
        // IR changed but bytes kept (decoded IR != bound IR).
        let mut r = base.clone();
        r.ir.instrs[1].b = Operand::Const(11);
        add("ir-bytes-diverge", r);
        // IR def-after-use.
        let mut r = base.clone();
        r.ir.instrs.swap(0, 1);
        r.bytes = encode_bytes(&r.contract, &r.ir).expect("encode");
        add("ir-def-after-use", r);
        // IR duplicate definition.
        let mut r = base.clone();
        r.ir.instrs[1].dst = 0;
        r.ir.ret = Operand::Var(0);
        r.bytes = encode_bytes(&r.contract, &r.ir).expect("encode");
        add("ir-duplicate-dst", r);
        // Domain larger than the exhaustive bound (silent sampling).
        let mut r = base.clone();
        r.contract.domain = vec![(0, 2_000_000)];
        add("domain-too-large", r);
        // Inverted domain bound.
        let mut r = base.clone();
        r.contract.domain = vec![(16, -16)];
        add("domain-inverted", r);
        // Requires mentioning result.
        let mut r = base.clone();
        r.contract.requires = vec![Clause::new(Term::Result, CmpOp::Le, Term::Const(10))];
        add("requires-mentions-result", r);
        // Record version / hash downgrade.
        let mut r = base.clone();
        r.version = 2;
        add("record-version-2", r);
        let mut r = base.clone();
        r.hash_algo = "sha1".to_string();
        add("hash-downgrade-sha1", r);
        let mut r = base.clone();
        r.hash_algo = "SHA256".to_string();
        add("hash-case-variant", r);
        // Load bytes differ from validated bytes.
        let mut r = base.clone();
        let mut load = r.bytes.clone();
        load[10] ^= 0xFF;
        r.load_bytes = Some(load);
        add("load-bytes-differ", r);
        // Attestation fast-path attempt: valid-looking attestation
        // over a false contract must still be checked and refused.
        let mut r = base.clone();
        r.contract.ensures[0].rhs = Term::Const(9);
        r.attestation = Some("signed:trusted".to_string());
        add("attestation-fastpath", r);
        attacks
    }

    #[test]
    fn planted_semantic_attacks_rejected() {
        let attacks = semantic_attacks();
        let naive_accepted = attacks.iter().filter(|(_, r)| naive_accept(r)).count();
        let kernel_accepted = attacks.iter().filter(|(_, r)| verify(r).is_ok()).count();
        for (name, record) in &attacks {
            assert!(verify(record).is_err(), "attack {name} accepted");
        }
        println!(
            "semantic attacks: {} total, naive-binding-only accepted {}/{}, kernel accepted {}/{}",
            attacks.len(),
            naive_accepted,
            attacks.len(),
            kernel_accepted,
            attacks.len()
        );
        assert_eq!(kernel_accepted, 0);
        assert_eq!(naive_accepted, attacks.len());
    }

    #[test]
    fn explanation_and_binding_attacks_rejected() {
        let base = clamp_record();
        let mut attacks: Vec<(&'static str, SegmentRecord)> = Vec::new();
        // Missing fact, binding recomputed over the short list:
        // completeness gate must refuse despite valid binding.
        let mut r = base.clone();
        r.explanation_facts.pop();
        r.binding = compute_binding(&r);
        attacks.push(("explanation-missing-fact", r));
        // Extra invented fact, binding recomputed.
        let mut r = base.clone();
        r.explanation_facts.push("proven: everything".to_string());
        r.binding = compute_binding(&r);
        attacks.push(("explanation-extra-fact", r));
        // Each of the 7 bound fields changed without rebind.
        let mut r = base.clone();
        r.code.push_str(" // tampered");
        attacks.push(("field-code", r));
        let mut r = base.clone();
        r.contract.ensures[0].rhs = Term::Const(9);
        attacks.push(("field-contract", r));
        let mut r = base.clone();
        r.ir.instrs[0].b = Operand::Const(-9);
        attacks.push(("field-ir", r));
        let mut r = base.clone();
        r.bytes[10] ^= 0xFF;
        attacks.push(("field-bytes", r));
        let mut r = base.clone();
        r.proof = "Forged.lean:everything".to_string();
        attacks.push(("field-proof", r));
        let mut r = base.clone();
        r.explanation_facts[0] = "code_sha256=forged".to_string();
        attacks.push(("field-explanation", r));
        let mut r = base.clone();
        r.target_flags = "aarch64 opt=3".to_string();
        attacks.push(("field-target-flags", r));
        for (name, record) in &attacks {
            assert!(verify(record).is_err(), "attack {name} accepted");
        }
        println!(
            "explanation/binding attacks: {}/{} rejected",
            attacks.len(),
            attacks.len()
        );
    }

    #[test]
    fn every_single_byte_flip_rejected_even_rebound() {
        let base = clamp_record();
        let n = base.bytes.len();
        let mut accepted = 0;
        for i in 0..n {
            let mut r = base.clone();
            r.bytes[i] ^= 0xFF;
            rebind(&mut r); // attacker recomputes facts + binding
            if verify(&r).is_ok() {
                accepted += 1;
            }
        }
        println!("byte flips: {n} positions, kernel accepted {accepted}/{n}");
        assert_eq!(accepted, 0);
    }

    #[test]
    fn obligations_are_directional() {
        let base = guarded_record();
        assert!(obligations_on_change(&base, &base).is_empty());
        // Strengthen requires only: reuse ensures evidence.
        let mut stronger_pre = base.clone();
        stronger_pre.contract.requires.push(Clause::new(
            Term::Input(0),
            CmpOp::Ge,
            Term::Const(-16),
        ));
        let obs = obligations_on_change(&base, &stronger_pre);
        assert!(!obs.contains(&Obligation::ReproveEnsures), "{obs:?}");
        assert!(obs.contains(&Obligation::Rebind));
        // Weaken requires: must reprove.
        let mut weaker_pre = base.clone();
        weaker_pre.contract.requires.clear();
        assert!(obligations_on_change(&base, &weaker_pre).contains(&Obligation::ReproveEnsures));
        // Strengthen ensures: must reprove. Weaken ensures: reuse.
        let mut stronger_post = base.clone();
        stronger_post
            .contract
            .ensures
            .push(Clause::new(Term::Result, CmpOp::Ge, Term::Const(-15)));
        assert!(obligations_on_change(&base, &stronger_post).contains(&Obligation::ReproveEnsures));
        let mut weaker_post = stronger_post.clone();
        weaker_post.contract.ensures.pop();
        assert!(!obligations_on_change(&stronger_post, &weaker_post)
            .contains(&Obligation::ReproveEnsures));
        // Code change: reprove + recheck bytes + regen explanation.
        let mut code = base.clone();
        code.code.push_str(" // v2");
        let obs = obligations_on_change(&base, &code);
        assert!(obs.contains(&Obligation::ReproveEnsures));
        assert!(obs.contains(&Obligation::RecheckBytesEqIr));
        assert!(obs.contains(&Obligation::RegenExplanation));
        // Bytes-only change: recheck bytes, no reprove.
        let mut bytes = base.clone();
        bytes.bytes[10] ^= 0x01;
        let obs = obligations_on_change(&base, &bytes);
        assert!(obs.contains(&Obligation::RecheckBytesEqIr));
        assert!(!obs.contains(&Obligation::ReproveEnsures));
        // Target/flags change: recheck bytes + ABI, no reprove.
        let mut target = base.clone();
        target.target_flags = "x86_64 opt=3".to_string();
        let obs = obligations_on_change(&base, &target);
        assert!(obs.contains(&Obligation::RecheckAbiEffects));
        assert!(!obs.contains(&Obligation::ReproveEnsures));
        // Proof-only / explanation-only.
        let mut proof = base.clone();
        proof.proof = "Inc2.lean:inc_ensures".to_string();
        assert!(obligations_on_change(&base, &proof).contains(&Obligation::ReverifyProofAxioms));
        let mut expl = base.clone();
        expl.explanation_facts.push("note".to_string());
        assert!(obligations_on_change(&base, &expl)
            .contains(&Obligation::RecheckExplanationCompleteness));
        println!("obligation cases: 9/9 directional as designed");
    }

    /// Red measure H3 planted faults: semantic tautologies and
    /// fake/unbound-claim records. Before: 4/4 accepted.
    #[test]
    fn semantic_tautology_and_fake_link_claims_rejected() {
        let base = clamp_record();
        let mut attacks: Vec<(&str, SegmentRecord)> = Vec::new();
        for (name, ensures) in [
            (
                "result<=MAX",
                vec![Clause::new(Term::Result, CmpOp::Le, Term::Const(i64::MAX))],
            ),
            (
                "result>=MIN",
                vec![Clause::new(Term::Result, CmpOp::Ge, Term::Const(i64::MIN))],
            ),
            (
                "result in [MIN,MAX]",
                vec![
                    Clause::new(Term::Result, CmpOp::Le, Term::Const(i64::MAX)),
                    Clause::new(Term::Result, CmpOp::Ge, Term::Const(i64::MIN)),
                ],
            ),
            (
                "real clause plus tautology rider",
                vec![
                    Clause::new(Term::Result, CmpOp::Le, Term::Const(10)),
                    Clause::new(Term::Result, CmpOp::Le, Term::Const(i64::MAX)),
                ],
            ),
            (
                "domain-bound tautology rider",
                vec![
                    Clause::new(Term::Result, CmpOp::Le, Term::Const(10)),
                    Clause::new(Term::Input(0), CmpOp::Le, Term::Const(16)),
                ],
            ),
        ] {
            let mut r = base.clone();
            r.contract.ensures = ensures;
            rebind(&mut r);
            attacks.push((name, r));
        }
        // Claimed Verified links (each of the three), rebound so
        // binding/facts agree: the claim itself must refuse.
        for name in ["code_ir", "proof_contract", "target_bytes"] {
            let mut r = base.clone();
            match name {
                "code_ir" => r.code_ir_link = LinkStatus::Verified,
                "proof_contract" => r.proof_contract_link = LinkStatus::Verified,
                _ => r.target_bytes_link = LinkStatus::Verified,
            }
            rebind(&mut r);
            attacks.push((name, r));
        }
        // Empty bound strings.
        for name in ["empty-code", "empty-proof", "empty-target"] {
            let mut r = base.clone();
            match name {
                "empty-code" => r.code.clear(),
                "empty-proof" => r.proof.clear(),
                _ => r.target_flags.clear(),
            }
            rebind(&mut r);
            attacks.push((name, r));
        }
        let accepted = attacks.iter().filter(|(_, r)| verify(r).is_ok()).count();
        for (name, r) in &attacks {
            assert!(verify(r).is_err(), "attack {name} accepted");
        }
        println!("H3 planted: kernel accepted {accepted}/{}", attacks.len());
        assert_eq!(accepted, 0);
        // Honest record: accepted, and the report declares all
        // three links unbound (never reads as segment-proven).
        let report = verify(&base).expect("honest clamp");
        assert_eq!(report.code_ir_link, LinkStatus::Unbound);
        assert_eq!(report.proof_contract_link, LinkStatus::Unbound);
        assert_eq!(report.target_bytes_link, LinkStatus::Unbound);
        assert!(base
            .explanation_facts
            .iter()
            .any(|f| f == "code_ir_link=unbound"));
        // Boundary honest ensures are NOT tautologies:
        // result < MAX and result > MIN each exclude one value.
        for clause in [
            Clause::new(Term::Result, CmpOp::Lt, Term::Const(i64::MAX)),
            Clause::new(Term::Result, CmpOp::Gt, Term::Const(i64::MIN)),
            Clause::new(Term::Result, CmpOp::Ne, Term::Const(i64::MAX)),
        ] {
            let mut r = base.clone();
            r.contract.ensures = vec![clause];
            rebind(&mut r);
            assert!(verify(&r).is_ok(), "honest boundary {clause:?} refused");
        }
    }

    /// Red measure M6/M8 planted faults.
    #[test]
    fn obligations_cover_format_load_and_vacuity_and_encode_refuses() {
        let base = guarded_record();
        // load_bytes / version / hash swaps: before [].
        let mut load = base.clone();
        load.load_bytes = Some(vec![1, 2, 3]);
        assert!(obligations_on_change(&base, &load).contains(&Obligation::RecheckLoadBytes));
        let mut ver = base.clone();
        ver.version = 2;
        let obs = obligations_on_change(&base, &ver);
        assert!(obs.contains(&Obligation::ReverifyRecordFormat), "{obs:?}");
        assert!(obs.contains(&Obligation::ReproveEnsures), "{obs:?}");
        let mut hash = base.clone();
        hash.hash_algo = "sha1".to_string();
        assert!(obligations_on_change(&base, &hash).contains(&Obligation::ReverifyRecordFormat));
        // Ensures weakened to empty / to a tautology: before
        // only [RecheckExplanationCompleteness, Rebind].
        let mut empty = base.clone();
        empty.contract.ensures = vec![];
        rebind(&mut empty);
        let obs = obligations_on_change(&base, &empty);
        assert!(obs.contains(&Obligation::RecheckNonVacuity), "{obs:?}");
        assert!(obs.contains(&Obligation::ReproveEnsures), "{obs:?}");
        let mut taut = base.clone();
        taut.contract.ensures = vec![Clause::new(Term::Result, CmpOp::Le, Term::Const(i64::MAX))];
        rebind(&mut taut);
        assert!(obligations_on_change(&base, &taut).contains(&Obligation::ReproveEnsures));
        // Requires strengthened to unsatisfiable (x > 100 over
        // [-16,16], and the two-bound form x>=10 and x<=-10).
        let mut unsat = base.clone();
        unsat.contract.requires = vec![Clause::new(Term::Input(0), CmpOp::Gt, Term::Const(100))];
        rebind(&mut unsat);
        let obs = obligations_on_change(&base, &unsat);
        assert!(obs.contains(&Obligation::RecheckNonVacuity), "{obs:?}");
        assert!(obs.contains(&Obligation::ReproveEnsures), "{obs:?}");
        let mut unsat2 = base.clone();
        unsat2.contract.requires = vec![
            Clause::new(Term::Input(0), CmpOp::Ge, Term::Const(10)),
            Clause::new(Term::Input(0), CmpOp::Le, Term::Const(-10)),
        ];
        rebind(&mut unsat2);
        assert!(obligations_on_change(&base, &unsat2).contains(&Obligation::ReproveEnsures));
        // Honest strengthening still reuses ensures evidence
        // (non-vacuity recheck only, no reprove).
        let mut stronger = base.clone();
        stronger
            .contract
            .requires
            .push(Clause::new(Term::Input(0), CmpOp::Ge, Term::Const(-16)));
        let obs = obligations_on_change(&base, &stronger);
        assert!(!obs.contains(&Obligation::ReproveEnsures), "{obs:?}");
        assert!(obs.contains(&Obligation::RecheckNonVacuity), "{obs:?}");
        // Binding-only swap is never obligation-free.
        let mut bind = base.clone();
        bind.binding = "0".repeat(64);
        assert!(!obligations_on_change(&base, &bind).is_empty());
        // Link-status flip is never obligation-free.
        let mut link = base.clone();
        link.code_ir_link = LinkStatus::Verified;
        assert!(!obligations_on_change(&base, &link).is_empty());
        println!("M6 planted: 8/8 obligation cases covered");

        // M8: encode refuses above MAX_INSTRS instead of
        // truncating the u16 count (65,536 -> count 0 before).
        let big = IrProgram {
            params: 1,
            instrs: (0..65_536u32)
                .map(|i| Instr {
                    dst: (i % 65_536) as u16,
                    op: IrOp::Add,
                    a: Operand::Param(0),
                    b: Operand::Const(0),
                })
                .collect(),
            ret: Operand::Param(0),
        };
        assert!(encode_bytes(&base.contract, &big).is_err());
        assert!(build_record(
            "fn f(x:i64)->i64{x}",
            base.contract.clone(),
            big,
            "F.lean:f",
            "t"
        )
        .is_err());
        // At the bound it encodes; one above refuses.
        let at = IrProgram {
            params: 1,
            instrs: (0..MAX_INSTRS)
                .map(|i| Instr {
                    dst: i as u16,
                    op: IrOp::Add,
                    a: Operand::Param(0),
                    b: Operand::Const(0),
                })
                .collect(),
            ret: Operand::Param(0),
        };
        assert!(encode_bytes(&base.contract, &at).is_ok());
        // Checker-work bound: 1,000,000 inputs x 5 instrs
        // refuses before running (declared, fail-closed).
        let mut wide = base.clone();
        wide.contract.domain = vec![(0, 999_999)];
        wide.contract.requires = vec![];
        wide.ir.instrs = (0..5)
            .map(|i| Instr {
                dst: i,
                op: IrOp::Add,
                a: Operand::Param(0),
                b: Operand::Const(0),
            })
            .collect();
        wide.ir.ret = Operand::Var(4);
        wide.bytes = encode_bytes(&wide.contract, &wide.ir).expect("encode");
        rebind(&mut wide);
        let errs = verify(&wide).unwrap_err();
        assert!(errs.iter().any(|e| e.contains("checker work")), "{errs:?}");
        println!("M8 planted: encode/work refusals 4/4");
    }

    #[test]
    fn domain_relative_acceptance_is_declared() {
        // Guarded record passes on its declared domain; the same
        // ensures over the full domain fails. Acceptance never
        // extends outside the declared domain/requires.
        let mut widened = guarded_record();
        widened.contract.requires.clear();
        rebind(&mut widened);
        assert!(verify(&widened).is_err());
    }
}
