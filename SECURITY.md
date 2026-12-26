# Security Policy

## Scope

This policy covers security vulnerabilities in **Sublemma** tooling and automation, including:

- Go and Rust certificate generators, verifiers, and CLIs under `tools/` (for example: command injection, path traversal, memory safety issues, or verification bypasses that accept invalid certificates).
- GitHub Actions workflows and repository automation under `.github/`.

For mathematical errors, Lean proof bugs, or feature requests that are not security vulnerabilities, please open a regular [GitHub Issue](https://github.com/1-13rm0d/sublemma/issues).

## Reporting a Vulnerability

Please report suspected security vulnerabilities privately using **GitHub Private Vulnerability Reporting**:

1. Go to the **Security** tab of `1-13rm0d/sublemma` on GitHub.
2. Click **Advisories** → **Report a vulnerability**.
3. Include a clear description, affected file(s) or tool(s), minimal reproduction steps, and potential impact.

Please do not open a public issue or pull request for an unpatched security vulnerability. Maintainers will acknowledge reports and coordinate a fix and disclosure timeline.
