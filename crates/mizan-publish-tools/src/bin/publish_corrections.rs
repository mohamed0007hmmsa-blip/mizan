//! Rust counterpart of tools/publish_corrections.py.
//! Default --source: parent of the tools/ dir the Python file lives in;
//! here: parent of the directory containing this binary's crate root is
//! unknowable, so default to the current directory's parent-of-tools
//! equivalent only when run from tools/, else "." — pass --source.
use std::process::ExitCode;

fn main() -> ExitCode {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    // Python: Path(__file__).resolve().parent.parent (tools/.. = tree root).
    // Rust binary has no fixed home in the tree; honour MIZAN_SOURCE,
    // else if cwd ends in /tools use its parent, else cwd.
    let default_source = std::env::var("MIZAN_SOURCE").unwrap_or_else(|_| {
        let cwd = std::env::current_dir().unwrap_or_default();
        if cwd.file_name().map(|n| n == "tools").unwrap_or(false) {
            cwd.parent()
                .map(|p| p.to_string_lossy().into_owned())
                .unwrap_or_default()
        } else {
            cwd.to_string_lossy().into_owned()
        }
    });
    ExitCode::from(mizan_publish_tools::publish::main(&argv, &default_source) as u8)
}
