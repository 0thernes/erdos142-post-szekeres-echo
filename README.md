# Post-Szekeres Renormalization Fixpoint & Klein-Bottle Immunity

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-post-szekeres-echo](https://github.com/0thernes/erdos142-post-szekeres-echo)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomalies #26 and #33 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true PostSzekeres/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh PostSzekeres
```

Verbatim `#print axioms` output (`PostSzekeres/VerifyAxioms.lean`):
```text
'PostSzekeres.KleinBottle.palindromic_3apFree_is_kleinBottleFree' depends on axioms: [propext, Quot.sound]
'PostSzekeres.KleinBottle.szekeres_crystal_kleinBottleFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'PostSzekeres.KleinBottle.cantor_double_palindromic_kb_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'PostSzekeres.KleinBottle.half_interval_kb_free' depends on axioms: [propext, Quot.sound]
'PostSzekeres.KleinBottle.kleinBottle_N20_witnesses' does not depend on any axioms
'PostSzekeres.cantorLift_3apFree_iff_boundary' depends on axioms: [propext, Quot.sound]
'PostSzekeres.compatSig_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PostSzekeres.liftList_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'PostSzekeres.liftList_inj' depends on axioms: [propext, Quot.sound]
'PostSzekeres.realizes_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'PostSzekeres.baseCatalog5_verified' does not depend on any axioms
'PostSzekeres.rogue_gap4_invaders_at_N46' depends on axioms: [propext, Quot.sound]
'PostSzekeres.fixpoint_d0' does not depend on any axioms
'PostSzekeres.fixpoint_d1' does not depend on any axioms
'PostSzekeres.fixpoint_d2' does not depend on any axioms
'PostSzekeres.fixpoint_d3' does not depend on any axioms
'PostSzekeres.fixpoint_d4' does not depend on any axioms
'PostSzekeres.fixpoint_d5' does not depend on any axioms
'PostSzekeres.renormIter_totalCount_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'PostSzekeres.universal_post_szekeres_echo_all_m_ge_5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `PostSzekeres.lean` and `PostSzekeres/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_post_szekeres_echo.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
