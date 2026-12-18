---
name: Bug report
about: Report a defect in the engine, scoring, or documentation
title: "[Bug] "
labels: bug
assignees: ""
---

<!--
Security or measurement-integrity issues (leaked TASK/SEED, a model
reaching tools/internet/reference solutions, silently altered scoring)
must NOT be reported here. See SECURITY.md and report privately.
Never paste API keys, tokens, or other secrets into an issue.
-->

## Summary

<!-- One or two sentences: what is wrong. -->

## Expected behavior

<!-- What should happen, and which documented rule or proven claim says so. -->

## Actual behavior

<!-- What actually happens. Paste the exact output, not a paraphrase. -->

## Reproduction

<!--
Minimal steps to reproduce. For engine issues, a seed plus the exact
command and configuration are usually enough:

  cargo run -- <args>

Include the full task configuration (family, size, format, battery
profile) if relevant. Do not include any secret keys used to reach a
model provider.
-->

## Environment

- Mizan version / commit:
- Rust version (`rustc --version`):
- Operating system:

## Impact on measurement

<!--
Does this affect headline numbers, proven uniqueness, scoring, or only
diagnostics/documentation? If reported numbers change, say which ones
and by how much, re-read from actual output.
-->

## Additional context

<!-- Logs, related issues, or a suggested fix. -->
