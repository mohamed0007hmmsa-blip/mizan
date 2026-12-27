//! Prototype READ leg: the exact JSON contract proposed for the
//! product CLI (`symbol-engine read gen|score`).
//!
//!   read-leg gen   < {"family":"irregular","size":13,"seed":88130000}
//!     -> {"prompt":..., "unique":true,
//!         "canonical_description":..., "ideal_rows":[...]}
//!     -> {"task_null":true}   (generate_propagation_task None)
//!     -> {"error":"..."}      (invalid family/size, canonical fail)
//!   read-leg score < {"family":...,"size":...,"seed":...,"answer":...}
//!     -> {"correct":bool,"verdict":1.0|0.0,"economy":f,
//!         "reference_length":n,"model_length":n,
//!         "canonical_length":n,"issues":[...]}
//!     -> {"error":"generate_propagation_task returned None"} etc.
//!
//! Python originals replaced:
//!   engine.drawing.generate_propagation_task(seed,width,height,family)
//!   engine.textgen.read_prompt(task)
//!   engine.description.canonical_description(task.ideal)
//!   engine.verify.verify_read(task, answer).to_dict()
//! Rust equivalents: engine_generation::drawing::
//! generate_propagation_task, engine_text::textgen::read_prompt,
//! engine_text::description::{canonical_description,
//! verify_read_semantic}. NOTE economy definition may differ from
//! the Python verify_read (canonical/model capped vs reference/
//! model); verdict/correct is the compared field in the harness.

use engine_generation::drawing::{generate_propagation_task, PropagationOptions};
use mizan_small_tools::json::{parse, Value};
use std::io::Read;

fn main() {
    let mode = std::env::args().nth(1).unwrap_or_default();
    let mut input = String::new();
    let _ = std::io::stdin().read_to_string(&mut input);
    let req = match parse(&input) {
        Ok(v) => v,
        Err(e) => {
            println!(
                "{}",
                mizan_small_tools::json::obj(vec![(
                    "error",
                    Value::Str(format!("bad json: {}", e))
                )])
                .dumps_flavor(
                    None,
                    false,
                    false,
                    mizan_small_tools::json::Flavor::SmallTools
                )
            );
            return;
        }
    };
    let family = req
        .get("family")
        .and_then(|v| v.as_str())
        .unwrap_or("")
        .to_string();
    let size = req.get("size").and_then(|v| v.as_f64()).unwrap_or(0.0);
    let seed = req.get("seed").and_then(|v| v.as_f64()).unwrap_or(0.0);
    if size < 0.0 || seed < 0.0 {
        println!(
            "{}",
            mizan_small_tools::json::obj(vec![(
                "error",
                Value::Str("size/seed must be non-negative".into())
            )])
            .dumps_flavor(
                None,
                false,
                false,
                mizan_small_tools::json::Flavor::SmallTools
            )
        );
        return;
    }
    let opts = PropagationOptions {
        seed: Some(seed as u64),
        width: Some(size as usize),
        height: Some(size as usize),
        family: Some(family),
        ..Default::default()
    };
    let task = match generate_propagation_task(&opts) {
        Ok(Some(t)) => t,
        Ok(None) => {
            if mode == "score" {
                println!(
                    "{}",
                    mizan_small_tools::json::obj(vec![(
                        "error",
                        Value::Str("generate_propagation_task returned None".into())
                    )])
                    .dumps_flavor(
                        None,
                        false,
                        false,
                        mizan_small_tools::json::Flavor::SmallTools
                    )
                );
            } else {
                println!(
                    "{}",
                    mizan_small_tools::json::obj(vec![("task_null", Value::Bool(true))])
                        .dumps_flavor(
                            None,
                            false,
                            false,
                            mizan_small_tools::json::Flavor::SmallTools
                        )
                );
            }
            return;
        }
        Err(e) => {
            println!(
                "{}",
                mizan_small_tools::json::obj(vec![("error", Value::Str(e))]).dumps_flavor(
                    None,
                    false,
                    false,
                    mizan_small_tools::json::Flavor::SmallTools
                )
            );
            return;
        }
    };
    match mode.as_str() {
        "gen" => {
            let canon = match engine_text::description::canonical_description(&task.ideal) {
                Ok(c) => Value::Str(c),
                Err(e) => {
                    println!(
                        "{}",
                        mizan_small_tools::json::obj(vec![("error", Value::Str(e))]).dumps_flavor(
                            None,
                            false,
                            false,
                            mizan_small_tools::json::Flavor::SmallTools
                        )
                    );
                    return;
                }
            };
            let out = mizan_small_tools::json::obj(vec![
                (
                    "prompt",
                    Value::Str(engine_text::textgen::read_prompt(&task)),
                ),
                ("unique", Value::Bool(task.unique)),
                ("canonical_description", canon),
                (
                    "ideal_rows",
                    Value::Arr(
                        task.ideal
                            .rows_as_text()
                            .into_iter()
                            .map(Value::Str)
                            .collect(),
                    ),
                ),
            ]);
            println!(
                "{}",
                out.dumps_flavor(
                    None,
                    false,
                    false,
                    mizan_small_tools::json::Flavor::SmallTools
                )
            );
        }
        "score" => {
            let answer = req.get("answer").and_then(|v| v.as_str()).unwrap_or("");
            let r = engine_text::description::verify_read_semantic(&task, answer);
            let out = mizan_small_tools::json::obj(vec![
                ("correct", Value::Bool(r.correct)),
                ("verdict", Value::Float(if r.correct { 1.0 } else { 0.0 })),
                ("result", Value::Float(r.result)),
                ("economy", Value::Float(r.economy)),
                ("reference_length", Value::int(r.reference_length as i64)),
                ("model_length", Value::int(r.model_length as i64)),
                ("canonical_length", Value::int(r.canonical_length as i64)),
                (
                    "issues",
                    Value::Arr(r.issues.into_iter().map(Value::Str).collect()),
                ),
            ]);
            println!(
                "{}",
                out.dumps_flavor(
                    None,
                    false,
                    false,
                    mizan_small_tools::json::Flavor::SmallTools
                )
            );
        }
        _ => {
            eprintln!("usage: read-leg gen|score < json");
            std::process::exit(2);
        }
    }
}
