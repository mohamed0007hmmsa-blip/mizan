# Mizan easy install (Windows PowerShell): build once, open the UI.
$ErrorActionPreference = "Stop"
Set-Location $PSScriptRoot
if (-not (Get-Command cargo -ErrorAction SilentlyContinue)) {
  Write-Host "Rust is not installed. Install it from https://rustup.rs then run this again."
  exit 1
}
cargo build --release -p engine-cli
Write-Host "Built. Starting the Mizan UI at http://127.0.0.1:7878"
Write-Host "Connect your model there (your key stays in memory only). Ctrl-C stops."
.\target\release\symbol-engine.exe ui
