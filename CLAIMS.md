# Claims Ledger — `PostSzekeres`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomalies #26 and #33 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Universal Palindromic Mirror Shield: every palindromic 3-AP-free set in [1, N] is 100% Klein-bottle-free | Lean 4.35.0 kernel (`palindromic_3apFree_is_kleinBottleFree`) | Kernel-proved ([propext, Quot.sound]) |
| C2 | All Szekeres crystals T_m (m >= 1) are 100% Klein-bottle-free; r_3^KB(N) >= max(2*r_3(floor(N/3)), ceil(r_3(N)/2)) | Lean 4.35.0 kernel (`szekeres_crystal_kleinBottleFree`, `cantor_double_palindromic_kb_free`, `half_interval_kb_free`) | Kernel-proved ([propext, Classical.choice, Quot.sound]) |
| C3 | Exact Scale-Invariant Cross-Half Boundary Equivalence (B1 & B2) and 21-bit signature law for all m >= 3, d <= 5 | Lean 4.35.0 kernel (`cantorLift_3apFree_iff_boundary`, `compatSig_sound`, `realizes_step`) | Kernel-proved ([propext, Classical.choice, Quot.sound]) |
| C4 | Base catalog of 266 sets at T_4+5=46, two mirror-symmetric gap-4 rogue invaders, exact fixpoints T(v_6) = v_6 for d=0..5, and universal infinite-scale echo (1,4,14,41,99,260) for ALL m >= 5 | Lean 4.35.0 kernel (`baseCatalog5_verified` [], `rogue_gap4_invaders_at_N46`, `fixpoint_d0`..`fixpoint_d5` [], `universal_post_szekeres_echo_all_m_ge_5`) | Kernel-proved (all fixpoints [] zero axioms) |
| C5 | Unpruned exhaustive base catalog completeness (exact 266 sets at N=46) and Klein-bottle checks through m=10 (N=29,525) | Independent C++17 oracles (`scripts/verify_post_szekeres_oracle.cpp`, `scripts/check_fixpoint.cpp`) | Computationally cross-checked (100% match) |
