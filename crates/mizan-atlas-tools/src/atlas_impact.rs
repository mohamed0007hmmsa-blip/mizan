//! D6 impact: derived reverse reachability over an Atlas graph
//! (next31 port of `impact`, `_impact_index`,
//! `_exact_match_index`, `_impact_with_index` in
//! tools/code_atlas.py).
//!
//! Semantics preserved exactly: depth counts dependency steps
//! between units; a reached file/proof-card expands to its
//! contained/defined/certified units at the same depth, and a
//! reached non-crate unit expands to its defining file at the
//! same depth. Exact query matching (lowercased name, file
//! path, or any "/" suffix of a file path) wins over the
//! substring fallback; an unknown query is an error, never an
//! empty result. Dangling edges do not conduct impact.
//! Restricting dimensions can only shrink the set.
//!
//! Graph data is the crate JSON `Value` (object order
//! preserved), the same representation `atlas_graph::build`
//! returns. Error strings carry the Python exception type
//! prefix (`ValueError: ...`), matching the next30 bin
//! convention; the missing traceback is the declared diff.

use crate::json::Value;
use crate::py;
use std::collections::{HashMap, HashSet};

pub const DIMENSIONS: &[(&str, &str)] = &[
    ("D1_structure", "containment: crate/file/item hierarchy"),
    (
        "D2_declared",
        "declared dependencies: Cargo path deps, use text",
    ),
    ("D3_semantic", "definition/reference/import occurrences"),
    (
        "D4_proof",
        "explicit proof-card declarations to Rust segments and canonical Lean files",
    ),
    (
        "D5_duplication",
        "repeated normalized line sequences (compression signal)",
    ),
    (
        "D6_impact",
        "derived reverse reachability (change propagation)",
    ),
];

fn get_str<'a>(v: &'a Value, key: &str) -> Option<&'a str> {
    v.get(key).and_then(|x| x.as_str())
}

fn check_dimensions(dimensions: Option<&[String]>) -> Result<(), String> {
    if let Some(dims) = dimensions {
        let mut unknown: Vec<String> = dims
            .iter()
            .filter(|d| !DIMENSIONS.iter().any(|(k, _)| k == d))
            .cloned()
            .collect();
        unknown.sort();
        unknown.dedup();
        if !unknown.is_empty() || dims.is_empty() {
            return Err(format!(
                "ValueError: unknown impact dimensions: {}",
                py::repr_str_list(&unknown)
            ));
        }
    }
    Ok(())
}

fn check_query_depth(query: &str, depth: i64) -> Result<(), String> {
    if query.trim().is_empty() {
        return Err("ValueError: impact query must be non-empty".into());
    }
    if depth < 0 {
        return Err("ValueError: impact depth must be an integer >= 0".into());
    }
    Ok(())
}

/// Precomputed impact adjacency + lowercased match fields.
/// Build once, query many times (fuzz-plan per-file case).
pub struct ImpactIndex {
    nodes: HashMap<String, Value>,
    forward_expand: HashMap<String, Vec<String>>,
    defining_file: HashMap<String, Vec<String>>,
    reverse: HashMap<String, Vec<String>>,
    /// (id, kind, lower(name), lower(path)) in node-list order.
    lower: Vec<(String, String, String, String)>,
    exact: HashMap<String, Vec<String>>,
}

pub fn impact_index(data: &Value, dimensions: Option<&[String]>) -> Result<ImpactIndex, String> {
    check_dimensions(dimensions)?;
    let node_list = data
        .get("nodes")
        .and_then(|v| v.as_list())
        .ok_or("KeyError: 'nodes'")?;
    let mut nodes: HashMap<String, Value> = HashMap::new();
    for node in node_list {
        let id = get_str(node, "id").unwrap_or_default().to_string();
        if nodes.contains_key(&id) {
            return Err(format!(
                "ValueError: impact: duplicate node id {}; refusing to guess which node it means",
                py::repr_str(&id)
            ));
        }
        nodes.insert(id, node.clone());
    }
    let mut forward_expand: HashMap<String, Vec<String>> = HashMap::new();
    let mut defining_file: HashMap<String, Vec<String>> = HashMap::new();
    let mut reverse: HashMap<String, Vec<String>> = HashMap::new();
    let edges = data
        .get("edges")
        .and_then(|v| v.as_list())
        .ok_or("KeyError: 'edges'")?;
    for edge in edges {
        if let Some(dims) = dimensions {
            let dim = get_str(edge, "dimension").unwrap_or_default();
            if !dims.iter().any(|d| d == dim) {
                continue;
            }
        }
        let (Some(src), Some(dst)) = (get_str(edge, "src"), get_str(edge, "dst")) else {
            continue;
        };
        if !nodes.contains_key(src) || !nodes.contains_key(dst) {
            continue;
        }
        reverse
            .entry(dst.to_string())
            .or_default()
            .push(src.to_string());
        let kind = get_str(edge, "type").unwrap_or_default();
        if matches!(kind, "contains" | "defines" | "certifies_segment") {
            forward_expand
                .entry(src.to_string())
                .or_default()
                .push(dst.to_string());
            if matches!(kind, "contains" | "defines") {
                defining_file
                    .entry(dst.to_string())
                    .or_default()
                    .push(src.to_string());
            }
        }
    }
    let lower = node_list
        .iter()
        .map(|n| {
            (
                get_str(n, "id").unwrap_or_default().to_string(),
                get_str(n, "kind").unwrap_or_default().to_string(),
                py::lower(get_str(n, "name").unwrap_or_default()),
                py::lower(get_str(n, "path").unwrap_or_default()),
            )
        })
        .collect();
    Ok(ImpactIndex {
        nodes,
        forward_expand,
        defining_file,
        reverse,
        lower,
        exact: exact_match_index(node_list),
    })
}

/// lowercased name / file path / every "/" suffix -> node ids.
fn exact_match_index(node_list: &[Value]) -> HashMap<String, Vec<String>> {
    let mut exact: HashMap<String, Vec<String>> = HashMap::new();
    for n in node_list {
        let id = get_str(n, "id").unwrap_or_default().to_string();
        exact
            .entry(py::lower(get_str(n, "name").unwrap_or_default()))
            .or_default()
            .push(id.clone());
        if get_str(n, "kind") == Some("file") {
            let path = py::lower(get_str(n, "path").unwrap_or_default());
            let entry = exact.entry(path.clone()).or_default();
            if !entry.contains(&id) {
                entry.push(id.clone());
            }
            let parts: Vec<&str> = path.split('/').collect();
            for i in 1..parts.len() {
                let suffix = parts[i..].join("/");
                let entry = exact.entry(suffix).or_default();
                if !entry.contains(&id) {
                    entry.push(id.clone());
                }
            }
        }
    }
    exact
}

pub fn impact_with_index(index: &ImpactIndex, query: &str, depth: i64) -> Result<Value, String> {
    check_query_depth(query, depth)?;
    let q = py::lower(query);
    let exact = index.exact.get(&q).cloned().unwrap_or_default();
    let starts: Vec<String> = if !exact.is_empty() {
        exact
    } else {
        index
            .lower
            .iter()
            .filter(|(_, _, name, path)| format!("{name} {path}").contains(&q))
            .map(|(id, _, _, _)| id.clone())
            .collect()
    };
    if starts.is_empty() {
        return Err(format!(
            "ValueError: impact: no node matches query {}",
            py::repr_str(query)
        ));
    }
    let mut seen: HashMap<String, i64> = HashMap::new();
    expand(index, &starts, 0, &mut seen);
    let mut frontier: Vec<String> = seen
        .keys()
        .filter(|n| index.reverse.contains_key(*n))
        .cloned()
        .collect();
    for dist in 1..=depth {
        let mut reached: Vec<String> = Vec::new();
        let mut reached_set: HashSet<String> = HashSet::new();
        for node in &frontier {
            if let Some(srcs) = index.reverse.get(node) {
                for nxt in srcs {
                    if !seen.contains_key(nxt) && reached_set.insert(nxt.clone()) {
                        reached.push(nxt.clone());
                    }
                }
            }
        }
        if reached.is_empty() {
            break;
        }
        let before: HashSet<String> = seen.keys().cloned().collect();
        expand(index, &reached, dist, &mut seen);
        frontier = seen
            .keys()
            .filter(|n| !before.contains(*n) && index.reverse.contains_key(*n))
            .cloned()
            .collect();
    }
    let mut rows: Vec<(i64, String)> = seen
        .into_iter()
        .filter(|(id, _)| index.nodes.contains_key(id))
        .map(|(id, dist)| (dist, id))
        .collect();
    rows.sort();
    Ok(Value::List(
        rows.into_iter()
            .map(|(dist, id)| {
                let node = &index.nodes[&id];
                let mut pairs = vec![("depth".to_string(), Value::Int(dist))];
                for k in ["id", "kind", "name", "path", "line"] {
                    pairs.push((k.to_string(), node.get(k).cloned().unwrap_or(Value::Null)));
                }
                Value::Obj(pairs)
            })
            .collect(),
    ))
}

/// Same-depth closure: file/card -> contained units,
/// unit -> defining file. Python `expand` (stack order does
/// not affect final depths: every node reached here is at
/// `dist`, and already-seen nodes keep their smaller depth).
fn expand(index: &ImpactIndex, unit_ids: &[String], dist: i64, seen: &mut HashMap<String, i64>) {
    let mut stack: Vec<String> = Vec::new();
    let mut queued: HashSet<String> = HashSet::new();
    for id in unit_ids {
        if queued.insert(id.clone()) {
            stack.push(id.clone());
        }
    }
    while let Some(node) = stack.pop() {
        if let Some(&prev) = seen.get(&node) {
            if prev <= dist {
                continue;
            }
        }
        seen.insert(node.clone(), dist);
        let kind = index
            .nodes
            .get(&node)
            .and_then(|n| get_str(n, "kind"))
            .map(|s| s.to_string());
        let neighbours: &[String] = match kind.as_deref() {
            Some("file") | Some("proof_card") => index
                .forward_expand
                .get(&node)
                .map(|v| v.as_slice())
                .unwrap_or(&[]),
            Some("crate") | None => &[],
            Some(_) => index
                .defining_file
                .get(&node)
                .map(|v| v.as_slice())
                .unwrap_or(&[]),
        };
        for nxt in neighbours {
            if !queued.contains(nxt) && !seen.contains_key(nxt) {
                queued.insert(nxt.clone());
                stack.push(nxt.clone());
            }
        }
    }
}

/// One-shot impact query (builds the index).
pub fn impact(
    data: &Value,
    query: &str,
    depth: i64,
    dimensions: Option<&[String]>,
) -> Result<Value, String> {
    check_query_depth(query, depth)?;
    check_dimensions(dimensions)?;
    let index = impact_index(data, dimensions)?;
    impact_with_index(&index, query, depth)
}
