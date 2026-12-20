# Reproducing the working correction

Use a clean checkout with Git, Lean 4.35.0 through Elan and the tools below. Run the inventory check at the end of this document before rebuilding any tracked output. The commands use a POSIX shell.

## Lean

~~~sh
git rev-parse HEAD
lake build
lake env lean -DwarningAsError=true PostSzekeres/VerifyAxioms.lean
lake env lean -DwarningAsError=true lean/Solution.lean
lake env leanchecker --fresh PostSzekeres
~~~

Expect 20 library reports, each using a subset of propext, Classical.choice and Quot.sound. The challenge template deliberately leaves proofs open. Use the solution file to test those statements. The old kernel receipt and axioms.txt refer to earlier sources.

## Independent computation

~~~sh
set -eu
g++ -std=c++17 -O3 scripts/verify_post_szekeres_oracle.cpp -o /tmp/echo-oracle
/tmp/echo-oracle
g++ -std=c++17 -O3 scripts/check_fixpoint.cpp -o /tmp/echo-fixpoint
/tmp/echo-fixpoint
rc=0
/tmp/echo-fixpoint --mutate 2> /tmp/echo-control.log || rc=$?
test "$rc" -eq 4
grep -Fxq "Vector mismatch at d=5" /tmp/echo-control.log
~~~

The first executable checks all six base and lift counts and all ordinary and mirror-safe counts by size at N=20. It also tests the ternary examples at scales 1 through 10. The second executable compares totals, support sizes and the complete scale-six and scale-seven vectors. Its negative control transfers one unit of mass at offset five while preserving support. Only a vector mismatch at that offset with exit code 4 counts as the expected rejection.

## Manuscript

Run **tectonic --keep-logs main.tex** from the paper directory. The file main.pdf contains the working edition. A local build may differ in embedded metadata.

## Verify the tracked tree

Use a clean Linux checkout of the revision you intend to test. Run these commands from the repository root before rebuilding any artifacts.

```bash
set -euo pipefail
git ls-files -z -- ':!MANIFEST.sha256' | LC_ALL=C sort -z | xargs -0 -r sha256sum -- | diff -u MANIFEST.sha256 -
```

The comparison includes every tracked file except `MANIFEST.sha256` itself. A missing, duplicate, extra or altered entry changes the output. An empty diff and exit code zero mean that the contents agree. Verify the commit independently to establish provenance. The earlier `CHECKSUMS.sha256` and the timestamp response retain their original scope. The current inventory does not extend that timestamp.

## Live dependency and type checks

After **lake build**, run **python3 -I -B -O scripts/verify_proofs.py** with Python 3.11 or later. The [inventory](scripts/proof_inventory.json) lists the core and solution names. Each solution must elaborate in Lean at the complete type extracted from the template, including all quantified hypotheses. The generated example suppresses the unused-binder linter locally. The proof build retains warnings as errors. A separate substitution at type False must fail with a type mismatch.

The parser rejects extra, absent, duplicate or reordered dependency reports and axioms outside the three permitted by the comparator. Seven malformed examples exercise its error handling. This checks the named declarations and solution types. Any mathematical interpretation beyond those types requires separate justification.

The software citation refers to the archived edition. Cite the tested Git revision when using the working corrections. MANIFEST.sha256 inventories the tracked working tree except itself. CHECKSUMS.sha256 and its timestamp retain their historical meaning.
