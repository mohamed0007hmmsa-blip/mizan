//! Shared std-only helpers replicating Python stdlib semantics used by
//! the converted tools: JSON (parse + `json.dumps`), SHA-1/SHA-256,
//! Python `repr` of strings, OSError strings, argparse, glob/fnmatch,
//! a TOML subset, and Python text helpers (splitlines/lower).

pub mod argparse;
pub mod atlas_contract;
// Parser/state-machine modules: token indices, tuple registries,
// and classification branches are intentionally explicit. Dead
// code, unused assignments, and logic lints remain denied.
#[allow(
    clippy::type_complexity,
    clippy::too_many_arguments,
    clippy::needless_range_loop,
    clippy::if_same_then_else,
    clippy::nonminimal_bool,
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::manual_find,
    clippy::field_reassign_with_default,
    clippy::enum_variant_names,
    clippy::manual_strip,
    clippy::only_used_in_recursion,
    clippy::unnecessary_lazy_evaluations
)]
pub mod atlas_fragment12;
pub mod atlas_gate;
// Parser/state-machine modules: token indices, tuple registries,
// and classification branches are intentionally explicit. Dead
// code, unused assignments, and logic lints remain denied.
#[allow(
    clippy::type_complexity,
    clippy::too_many_arguments,
    clippy::needless_range_loop,
    clippy::if_same_then_else,
    clippy::nonminimal_bool,
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::manual_find,
    clippy::field_reassign_with_default,
    clippy::enum_variant_names,
    clippy::manual_strip,
    clippy::only_used_in_recursion,
    clippy::unnecessary_lazy_evaluations
)]
pub mod atlas_general_gate;
#[allow(
    clippy::needless_range_loop,
    clippy::explicit_counter_loop,
    clippy::if_same_then_else,
    clippy::map_entry,
    clippy::unnecessary_sort_by,
    clippy::same_item_push
)]
pub mod atlas_graph;
pub mod atlas_impact;
#[allow(
    clippy::needless_range_loop,
    clippy::explicit_counter_loop,
    clippy::if_same_then_else,
    clippy::map_entry,
    clippy::unnecessary_sort_by,
    clippy::same_item_push
)]
pub mod atlas_items;
#[allow(
    clippy::needless_range_loop,
    clippy::explicit_counter_loop,
    clippy::if_same_then_else,
    clippy::map_entry,
    clippy::unnecessary_sort_by,
    clippy::same_item_push
)]
pub mod atlas_modes;
#[allow(
    clippy::needless_range_loop,
    clippy::explicit_counter_loop,
    clippy::if_same_then_else,
    clippy::map_entry,
    clippy::unnecessary_sort_by,
    clippy::same_item_push
)]
pub mod atlas_premise;
pub mod atlas_repair;
pub mod atlas_toml;
#[allow(
    clippy::needless_range_loop,
    clippy::explicit_counter_loop,
    clippy::if_same_then_else,
    clippy::map_entry,
    clippy::unnecessary_sort_by,
    clippy::same_item_push
)]
pub mod atlas_write;
pub mod globmatch;
pub mod hash;
pub mod json;
pub mod py;
pub mod toml;
