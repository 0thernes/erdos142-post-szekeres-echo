# Changelog

### Verification update · 20 December 2026

Check the quantified challenge types and reject unexpected dependencies in continuous integration. Keep the last archived release identifiable.

## Working correction · 20 December 2026

- Separated the family lower bound from the finite completeness search.
- Checked base and lift counts, fixed vectors, and the N=20 enumeration.
- Added a negative test that preserves the vector mass and support size.

## [1.0.1] - 2026-12-15

The release aligned the license text with the standard Apache 2.0 license.
The proofs, computational checks and manuscript are unchanged from version 1.0.0.
The Lake package retains its original version, 1.0.0.

Cite [the archived software](https://doi.org/10.5281/zenodo.25241448) at commit
[`d72ed3470220`](https://github.com/0thernes/erdos142-post-szekeres-echo/tree/d72ed347022059ba1abf9959dd95ae66c1fbfc64).
The archive retains the 1.0.0 labels in `CITATION.cff` and `VERSION`.
The main branch corrects both labels to match the tag and deposit.

## [1.0.0] - 2026-12-15
### Added
- Complete zero-Mathlib Lean 4.35.0 formalization (`PostSzekeres`) resolving Anomalies #26 and #33 (High-Strangeness Frontier of Erdős Problem #142).
- Multi-kernel verification (`lean`, `leanchecker --fresh`, `leanexport` + `nanoda_bin` Rust kernel) and live negative tamper test.
- Independent non-Lean verification oracle (`g++ -O3 -std=c++17 scripts/verify_post_szekeres_oracle.cpp -o /tmp/post_szekeres_oracle && /tmp/post_szekeres_oracle`).
- Publication-grade AMS-LaTeX preprint (`paper/main.tex`), frozen PDF (`dist/Donahue_2026_post_szekeres_echo.pdf`), and clean arXiv tarball (`dist/arxiv_submission.tar.gz`).
- Palomar v0.4 bundle (`lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`) and Build Standard v1.2.0 metadata.
