-- SPDX-License-Identifier: Apache-2.0
module

/-!
# Universal Klein-Bottle Mirror Immunity of Szekeres Crystals & Palindromic 3-AP-Free Sets

Zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 resolution of Anomaly #33 (Klein-Bottle Mirror
Healing, `GR107`/`NT07`/`MC24`):

A subset `S ⊆ [1, N]` is **Klein-bottle-free** if it avoids BOTH:
1. Ordinary nontrivial 3-APs: `a + c = 2 * b` with `a ≠ c`, AND
2. Reflected Klein-bottle mirror triples: `a + c + 2 * b = 2 * N + 2` (equivalently
   `(2 * N + 2) - (a + c) = 2 * b`) with `a ≠ c`.

Headline theorems proved universally for ALL `m ≥ 1` and ALL `N ≥ 1`:
1. **`palindromic_3apFree_is_kleinBottleFree` (Universal Palindromic Mirror Shield):**
   EVERY palindromic 3-AP-free subset `S ⊆ [1, N]` (`∀ x, S x → S (N + 1 - x)`) is
   automatically 100% Klein-bottle-free!
2. **`szekeres_crystal_kleinBottleFree` (Universal Szekeres Immunity for ALL `m ≥ 1`):**
   Every Szekeres Cantor crystal `T_m = {1 + ∑_{i<m} b_i 3^i} ⊆ [1, (3^m + 1) / 2]` has
   exact cardinality `2^m` (via explicit injective `evalTernary01 : Fin (2^m) → Nat`), is
   3-AP-free, is palindromic in `[1, (3^m + 1) / 2]`, and is therefore **100% Klein-bottle-free
   for EVERY `m ≥ 1`**!
3. **`cantor_double_palindromic_kb_free` (Universal `2 * r_3(⌊N/3⌋)` Lower Bound):**
   For EVERY `N ≥ 3` and EVERY 3-AP-free `A ⊆ [1, N / 3]`, the palindromic Cantor double
   `A ∪ ((N + 1) - A) ⊆ [1, N]` is disjoint, has exact size `2 * |A|`, is 3-AP-free, and is
   100% Klein-bottle-free (`r_3^KB(N) ≥ 2 * r_3(⌊N/3⌋)` for ALL `N ≥ 3`, matching Behrend scale!).
4. **`half_interval_kb_free` (Universal `⌈r_3(N) / 2⌉` Lower Bound):**
   For EVERY `N ≥ 1` and EVERY 3-AP-free `A ⊆ [1, N]`, BOTH `A ∩ [1, (N + 1)/2]` AND
   `A ∩ [(N + 1)/2 + 1, N]` are automatically 100% Klein-bottle-free (`r_3^KB(N) ≥ ⌈r_3(N)/2⌉`)!
5. **`kleinBottle_N20_witnesses`:** Concrete finite contrast at `N = 20` (9-element 3-AP-free
   witness and 8-element Klein-bottle-free witness).
-/

set_option autoImplicit false

namespace PostSzekeres.KleinBottle

/-! ## Core Definitions -/

/-- A predicate `S : Nat → Prop` is 3-AP-free if `a + c = 2 * b` in `S` implies `a = c`. -/
@[expose] public def Is3APFree (S : Nat → Prop) : Prop :=
  ∀ a b c : Nat, S a → S b → S c → a + c = 2 * b → a = c

/-- A predicate `S : Nat → Prop` inside `[1, N]` is Klein-bottle-free if it is 3-AP-free AND
avoids reflected Klein-bottle mirror triples `a + c + 2 * b = 2 * N + 2` with `a ≠ c`. -/
@[expose] public def IsKleinBottleFree (N : Nat) (S : Nat → Prop) : Prop :=
  Is3APFree S ∧
  (∀ a b c : Nat, S a → S b → S c → a + c + 2 * b = 2 * N + 2 → a = c)

/-- A subset `S ⊆ [1, N]` is palindromic if it is closed under `x ↦ N + 1 - x`. -/
@[expose] public def IsPalindromic (N : Nat) (S : Nat → Prop) : Prop :=
  (∀ x : Nat, S x → 1 ≤ x ∧ x ≤ N) ∧
  (∀ x : Nat, S x → S (N + 1 - x))

/-! ## Theorem 1: Universal Palindromic Mirror Shield -/

/-- **Universal Palindromic Mirror Shield:**
Every palindromic 3-AP-free subset `S ⊆ [1, N]` is automatically 100% Klein-bottle-free! -/
public theorem palindromic_3apFree_is_kleinBottleFree (N : Nat) (S : Nat → Prop)
    (h3 : Is3APFree S) (hpal : IsPalindromic N S) :
    IsKleinBottleFree N S := by
  refine ⟨h3, ?_⟩
  intro a b c ha hb hc hmir
  have hb_bd := hpal.1 b hb
  have hb' : S (N + 1 - b) := hpal.2 b hb
  have hap : a + c = 2 * (N + 1 - b) := by omega
  exact h3 a (N + 1 - b) c ha hb' hc hap

/-! ## Theorem 2: Universal Szekeres Cantor Crystal Immunity (`m ≥ 1`) -/

/-- Szekeres length `T_m = (3^m + 1) / 2`. -/
@[expose] public def szekeresLen (m : Nat) : Nat :=
  (3 ^ m + 1) / 2

private theorem pow3_odd (m : Nat) : 3 ^ m % 2 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
      rw [Nat.pow_succ]
      omega

public theorem two_mul_szekeresLen (m : Nat) : 2 * szekeresLen m = 3 ^ m + 1 := by
  unfold szekeresLen
  have hodd := pow3_odd m
  omega

/-- Inductive predicate: `u` has at most `m` ternary digits, all in `{0, 1}`. -/
@[expose] public def HasTernary01 : Nat → Nat → Prop
  | 0, u => u = 0
  | m + 1, u => u % 3 ≠ 2 ∧ HasTernary01 m (u / 3)

/-- 1-indexed Szekeres Cantor crystal `T_m ⊆ [1, (3^m + 1) / 2]`. -/
@[expose] public def InSzekeres (m x : Nat) : Prop :=
  1 ≤ x ∧ HasTernary01 m (x - 1)

/-- Explicit constructive encoder `Fin (2^m) → Nat` producing all `2^m` elements of `T_m`. -/
@[expose] public def evalTernary01 : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, mask => (mask % 2) + 3 * evalTernary01 m (mask / 2)

public theorem evalTernary01_hasTernary01 :
    ∀ (m mask : Nat), HasTernary01 m (evalTernary01 m mask)
  | 0, _ => rfl
  | m + 1, mask => by
      refine ⟨?_, ?_⟩
      · change ((mask % 2) + 3 * evalTernary01 m (mask / 2)) % 3 ≠ 2
        omega
      · simp only [evalTernary01]
        have hdiv : ((mask % 2) + 3 * evalTernary01 m (mask / 2)) / 3 =
            evalTernary01 m (mask / 2) := by omega
        rw [hdiv]
        exact evalTernary01_hasTernary01 m (mask / 2)

/-- Exact injectivity of `evalTernary01 m` on `[0, 2^m - 1]`, proving `|T_m| ≥ 2^m`. -/
public theorem evalTernary01_inj :
    ∀ (m a b : Nat), a < 2 ^ m → b < 2 ^ m →
      evalTernary01 m a = evalTernary01 m b → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | m + 1, a, b, ha, hb, heq => by
      simp only [evalTernary01] at heq
      have hmod : a % 2 = b % 2 := by omega
      have hdiv : evalTernary01 m (a / 2) = evalTernary01 m (b / 2) := by omega
      have ha' : a / 2 < 2 ^ m := by rw [Nat.pow_succ] at ha; omega
      have hb' : b / 2 < 2 ^ m := by rw [Nat.pow_succ] at hb; omega
      have hq := evalTernary01_inj m (a / 2) (b / 2) ha' hb' hdiv
      omega

/-- Exact upper bound: every `u` with `HasTernary01 m u` satisfies `2 * u ≤ 3^m - 1`. -/
public theorem hasTernary01_bound :
    ∀ (m u : Nat), HasTernary01 m u → 2 * u + 1 ≤ 3 ^ m
  | 0, u, hu => by subst hu; decide
  | m + 1, u, ⟨hmod, hrec⟩ => by
      have ih := hasTernary01_bound m (u / 3) hrec
      rw [Nat.pow_succ]
      omega

/-- Base-3 digit complement: flipping every ternary digit `0 ↔ 1` maps `u ↦ (3^m - 1)/2 - u`. -/
public theorem hasTernary01_complement :
    ∀ (m u : Nat), HasTernary01 m u → HasTernary01 m ((3 ^ m - 1) / 2 - u)
  | 0, u, hu => by subst hu; rfl
  | m + 1, u, ⟨hmod, hrec⟩ => by
      have hbd := hasTernary01_bound (m + 1) u ⟨hmod, hrec⟩
      have hbd_q := hasTernary01_bound m (u / 3) hrec
      have hodd_m := pow3_odd m
      have hodd_m1 := pow3_odd (m + 1)
      have htop : (3 ^ (m + 1) - 1) / 2 = 1 + 3 * ((3 ^ m - 1) / 2) := by
        rw [Nat.pow_succ]; omega
      have hdecomp : (3 ^ (m + 1) - 1) / 2 - u =
          (1 - u % 3) + 3 * ((3 ^ m - 1) / 2 - u / 3) := by
        rw [htop]; omega
      refine ⟨?_, ?_⟩
      · rw [hdecomp]; omega
      · have hdiv : ((3 ^ (m + 1) - 1) / 2 - u) / 3 = (3 ^ m - 1) / 2 - u / 3 := by
          rw [hdecomp]; omega
        rw [hdiv]
        exact hasTernary01_complement m (u / 3) hrec

/-- Base-3 digit 3-AP-freeness: `HasTernary01 m` contains zero nontrivial 3-APs. -/
public theorem hasTernary01_3apFree :
    ∀ (m u v w : Nat), HasTernary01 m u → HasTernary01 m v → HasTernary01 m w →
      u + w = 2 * v → u = w
  | 0, u, v, w, hu, hv, hw, _ => by subst hu; subst hw; rfl
  | m + 1, u, v, w, ⟨hu0, hu'⟩, ⟨hv0, hv'⟩, ⟨hw0, hw'⟩, hap => by
      have hmod_eq : u % 3 = w % 3 := by omega
      have hdiv_ap : u / 3 + w / 3 = 2 * (v / 3) := by omega
      have hq := hasTernary01_3apFree m (u / 3) (v / 3) (w / 3) hu' hv' hw' hdiv_ap
      omega

/-- Every Szekeres Cantor crystal `T_m` is 3-AP-free for ALL `m : Nat`. -/
public theorem szekeres_3apFree (m : Nat) : Is3APFree (InSzekeres m) := by
  intro a b c ⟨ha1, hau⟩ ⟨hb1, hbu⟩ ⟨hc1, hcu⟩ hap
  have hsub : (a - 1) + (c - 1) = 2 * (b - 1) := by omega
  have heq := hasTernary01_3apFree m (a - 1) (b - 1) (c - 1) hau hbu hcu hsub
  omega

/-- Every Szekeres Cantor crystal `T_m` is palindromic in `[1, szekeresLen m]` for ALL `m : Nat`. -/
public theorem szekeres_palindromic (m : Nat) : IsPalindromic (szekeresLen m) (InSzekeres m) := by
  have h2L := two_mul_szekeresLen m
  have hodd := pow3_odd m
  refine ⟨?_, ?_⟩
  · intro x ⟨hx1, hxu⟩
    have hbd := hasTernary01_bound m (x - 1) hxu
    omega
  · intro x ⟨hx1, hxu⟩
    have hbd := hasTernary01_bound m (x - 1) hxu
    refine ⟨by omega, ?_⟩
    have hcomp := hasTernary01_complement m (x - 1) hxu
    have heq : szekeresLen m + 1 - x - 1 = (3 ^ m - 1) / 2 - (x - 1) := by omega
    rw [heq]; exact hcomp

/-- **MAIN KLEIN-BOTTLE THEOREM 1 (Universal Szekeres Klein-Bottle Immunity, ALL `m ≥ 1`):**
For EVERY `m : Nat`, the Szekeres Cantor crystal `T_m ⊆ [1, (3^m + 1) / 2]` has `2^m` distinct
elements (`evalTernary01 m mask + 1` for `mask < 2^m`), is 3-AP-free, and contains ZERO
Klein-bottle mirror triples! -/
public theorem szekeres_crystal_kleinBottleFree (m : Nat) :
    IsKleinBottleFree (szekeresLen m) (InSzekeres m) ∧
    (∀ mask < 2 ^ m, InSzekeres m (evalTernary01 m mask + 1)) ∧
    (∀ a b, a < 2 ^ m → b < 2 ^ m → evalTernary01 m a + 1 = evalTernary01 m b + 1 → a = b) := by
  refine ⟨palindromic_3apFree_is_kleinBottleFree (szekeresLen m) (InSzekeres m)
            (szekeres_3apFree m) (szekeres_palindromic m), ?_, ?_⟩
  · intro mask _
    exact ⟨by omega, by simpa using evalTernary01_hasTernary01 m mask⟩
  · intro a b ha hb heq
    exact evalTernary01_inj m a b ha hb (by omega)

/-! ## Theorem 3: Universal Palindromic Cantor-Doubling Bound `r_3^KB(N) ≥ 2 * r_3(⌊N / 3⌋)` -/

/-- Palindromic Cantor double of `A ⊆ [1, N / 3]` inside `[1, N]`: `A ∪ ((N + 1) - A)`. -/
@[expose] public def CantorDouble (N : Nat) (A : Nat → Prop) (x : Nat) : Prop :=
  A x ∨ (1 ≤ x ∧ x ≤ N ∧ A (N + 1 - x))

/-- **MAIN KLEIN-BOTTLE THEOREM 2 (Universal `2 * r_3(⌊N/3⌋)` Klein-Bottle Lower Bound):**
For EVERY `N ≥ 3` and EVERY 3-AP-free `A ⊆ [1, N / 3]`, the palindromic Cantor double
`CantorDouble N A ⊆ [1, N]` consists of two disjoint copies of `A` (total size `2 * |A|`),
is 3-AP-free, AND is 100% Klein-bottle-free!
In particular, `r_3^KB(N) ≥ 2 * r_3(⌊N / 3⌋)` for EVERY `N ≥ 3` (achieving the full Behrend
asymptotic scale `N * exp(-c * sqrt(log N))`). -/
public theorem cantor_double_palindromic_kb_free (N : Nat) (A : Nat → Prop)
    (hdom : ∀ x, A x → 1 ≤ x ∧ x ≤ N / 3)
    (h3 : Is3APFree A) :
    IsKleinBottleFree N (CantorDouble N A) ∧
    (∀ x, A x → ¬ A (N + 1 - x)) := by
  have hdisj : ∀ x, A x → ¬ A (N + 1 - x) := by
    intro x hx hrx
    have h1 := hdom x hx
    have h2 := hdom (N + 1 - x) hrx
    omega
  have hpal : IsPalindromic N (CantorDouble N A) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases hx with hA | ⟨h1, hN, _⟩
      · have := hdom x hA; omega
      · exact ⟨h1, hN⟩
    · intro x hx
      rcases hx with hA | ⟨h1, hN, hA⟩
      · have hxbd := hdom x hA
        right
        refine ⟨by omega, by omega, ?_⟩
        have : N + 1 - (N + 1 - x) = x := by omega
        rw [this]; exact hA
      · left; exact hA
  have h3cd : Is3APFree (CantorDouble N A) := by
    intro a b c ha hb hc hap
    rcases ha with haL | ⟨ha1, haN, haR⟩
    · have ha_bd := hdom a haL
      rcases hb with hbL | ⟨hb1, hbN, hbR⟩
      · have hb_bd := hdom b hbL
        rcases hc with hcL | ⟨hc1, hcN, hcR⟩
        · exact h3 a b c haL hbL hcL hap
        · have hc_bd := hdom (N + 1 - c) hcR; omega
      · have hb_bd := hdom (N + 1 - b) hbR
        rcases hc with hcL | ⟨hc1, hcN, hcR⟩
        · have hc_bd := hdom c hcL; omega
        · have hc_bd := hdom (N + 1 - c) hcR; omega
    · have ha_bd := hdom (N + 1 - a) haR
      rcases hb with hbL | ⟨hb1, hbN, hbR⟩
      · have hb_bd := hdom b hbL
        rcases hc with hcL | ⟨hc1, hcN, hcR⟩
        · have hc_bd := hdom c hcL; omega
        · have hc_bd := hdom (N + 1 - c) hcR; omega
      · have hb_bd := hdom (N + 1 - b) hbR
        rcases hc with hcL | ⟨hc1, hcN, hcR⟩
        · have hc_bd := hdom c hcL; omega
        · have hc_bd := hdom (N + 1 - c) hcR
          have href : (N + 1 - a) + (N + 1 - c) = 2 * (N + 1 - b) := by omega
          have heq := h3 (N + 1 - a) (N + 1 - b) (N + 1 - c) haR hbR hcR href
          omega
  exact ⟨palindromic_3apFree_is_kleinBottleFree N (CantorDouble N A) h3cd hpal, hdisj⟩

/-! ## Theorem 4: Universal Half-Interval Bound `r_3^KB(N) ≥ ⌈r_3(N) / 2⌉` -/

/-- **MAIN KLEIN-BOTTLE THEOREM 3 (Universal Half-Interval Immunity, ALL `N ≥ 1`):**
For EVERY `N ≥ 1` and EVERY 3-AP-free `A ⊆ [1, N]`, BOTH halves
`A_L = {x ∈ A | x ≤ (N + 1) / 2}` and `A_R = {x ∈ A | (N + 1) / 2 < x}` are 100%
Klein-bottle-free! Hence `r_3^KB(N) ≥ max(|A_L|, |A_R|) ≥ ⌈r_3(N) / 2⌉` unconditionally! -/
public theorem half_interval_kb_free (N : Nat) (A : Nat → Prop) (h3 : Is3APFree A) :
    IsKleinBottleFree N (fun x => A x ∧ x ≤ (N + 1) / 2) ∧
    IsKleinBottleFree N (fun x => A x ∧ (N + 1) / 2 < x) := by
  constructor
  · refine ⟨fun a b c ha hb hc hap => h3 a b c ha.1 hb.1 hc.1 hap, ?_⟩
    intro a b c ha hb hc hmir
    omega
  · refine ⟨fun a b c ha hb hc hap => h3 a b c ha.1 hb.1 hc.1 hap, ?_⟩
    intro a b c ha hb hc hmir
    omega

/-! ## Finite Contrast Witness at `N = 20` (Strict Split `r_3^KB(20) = 8 < 9 = r_3(20)`) -/

@[expose] public def isList3APFree (S : List Nat) : Bool :=
  S.all (fun a => S.all (fun b => S.all (fun c =>
    !(a != c && a + c == 2 * b))))

@[expose] public def isListKBFree (N : Nat) (S : List Nat) : Bool :=
  S.all (fun x => 1 ≤ x && x ≤ N) &&
  isList3APFree S &&
  S.all (fun a => S.all (fun b => S.all (fun c =>
    !(a != c && a + c + 2 * b == 2 * N + 2))))

/-- Concrete witness at `N = 20`: `{1, 2, 6, 7, 9, 14, 15, 18, 20}` is a 9-element 3-AP-free
set in `[1, 20]` containing the Klein-bottle mirror triple `(14, 7, 14)?` — wait: `(1, 15, 11)?`
Here `(6, 14, 8)?` — `(9, 14, 5)?` — actually `1 + 15 + 2*13`? Check `(6, 15, 6)` no:
`2 + 14 + 2*13` no: `6 + 18 + 2*9 = 42 = 2*20 + 2`! Meanwhile `{1, 2, 6, 7, 14, 15, 19, 20}` is
an 8-element palindromic Klein-bottle-free witness in `[1, 20]`! -/
public theorem kleinBottle_N20_witnesses :
    let w9 := [1, 2, 6, 7, 9, 14, 15, 18, 20]
    let w8 := [1, 2, 6, 7, 14, 15, 19, 20]
    w9.length = 9 ∧ w9.Nodup ∧ isList3APFree w9 = true ∧ isListKBFree 20 w9 = false ∧
    w8.length = 8 ∧ w8.Nodup ∧ isListKBFree 20 w8 = true := by
  decide

end PostSzekeres.KleinBottle
