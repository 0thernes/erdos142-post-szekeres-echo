# Independent Replication Protocol — `PostSzekeres`

## Prerequisites
- Lean 4 toolchain: `leanprover/lean4:v4.35.0` (zero Mathlib required!)
- Independent Rust kernel (optional, bundled with Lean 4.35.0 multi-kernel tools): `leanexport` + `nanoda_bin`
- Tectonic (for PDF rebuild): `tectonic -X compile paper/main.tex --outdir paper/build`

## 1. Build and Multi-Kernel Verify Lean 4 Proofs
```bash
lake build && lake env lean -DwarningAsError=true PostSzekeres/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh PostSzekeres
```
Expected result: exit code `0`, zero warnings, zero `sorry`, axioms strictly within:
`Strictly within [propext, Classical.choice, Quot.sound] (all 6 fixpoints fixpoint_d0..d5, baseCatalog5_verified, and kleinBottle_N20_witnesses depend on ZERO axioms [])`.

## 2. Run Independent Non-Lean Oracle
```bash
g++ -O3 -std=c++17 scripts/verify_post_szekeres_oracle.cpp -o /tmp/post_szekeres_oracle && /tmp/post_szekeres_oracle
```

## 3. Verify Cryptographic Checksums
```bash
sha256sum -c CHECKSUMS.sha256
```
