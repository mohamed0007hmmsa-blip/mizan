#!/bin/sh
# Mizan easy install (Linux/macOS): build once, then open the UI.
# No programming knowledge needed beyond running this one file.
set -eu
cd "$(dirname "$0")"
if ! command -v cargo >/dev/null 2>&1; then
  echo "Rust is not installed. Install it from https://rustup.rs then run this again."
  exit 1
fi
cargo build --release -p engine-cli
echo "Built. Starting the Mizan UI at http://127.0.0.1:7878"
echo "Connect your model there (your key stays in memory only). Ctrl-C stops."
exec ./target/release/symbol-engine ui
