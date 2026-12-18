# Security Policy

## Reporting a vulnerability

Please report security vulnerabilities **privately to the project owner**,
Mohamed. Do not open a public issue, pull request, or discussion for a
security problem.

Use GitHub's private vulnerability reporting for this repository
(Security tab → "Report a vulnerability") if it is enabled; otherwise
contact the owner directly through the contact route listed on the
owner's GitHub profile.

A useful report includes:

- A clear description of the issue and its impact.
- Steps to reproduce, ideally with a minimal example (a seed and task
  configuration are usually enough for engine issues).
- The version or commit you tested.
- Any suggested fix, if you have one.

You will receive an acknowledgement, and the owner will work with you on
a fix and a disclosure timeline. Please give the project a reasonable
opportunity to fix the issue before any public disclosure.

## Never put secrets in issues

- Do not paste API keys, tokens, passwords, credentials, or private data
  into issues, pull requests, discussions, commit messages, or logs —
  public or private.
- If a secret is accidentally exposed, treat it as compromised: revoke
  or rotate it immediately, then notify the owner privately. Deleting
  the comment is not sufficient.
- Test fixtures and examples must use obviously fake values, never real
  credentials, even expired ones.

## Scope notes

Mizan is a measurement engine. The following are treated as security-
relevant for this project, in addition to conventional vulnerabilities
(memory safety in unsafe code, supply-chain issues in dependencies,
malicious input causing crashes or unbounded resource use):

- Anything that leaks engine-private bookkeeping (TASK ids, SEEDs) to a
  tested model, or lets a model recover them.
- Anything that lets a tested model reach the internet, tools, or the
  reference solution during a measurement run.
- Anything that silently alters scoring, task generation, or uniqueness
  proofs, so reported numbers no longer match what was measured.

Correctness bugs without a security or measurement-integrity impact
belong in the public issue tracker using the bug report template.
