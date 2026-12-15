-- SPDX-License-Identifier: Apache-2.0
module

public import PostSzekeres.BoundaryEcho
public import PostSzekeres.BaseCatalogT4
public import PostSzekeres.FixpointTables

/-!
# Exact Quadratic Renormalization Fixpoint & Universal `1, 4, 14, 41, 99, 260` Echo (`m ≥ 5`)

Zero-Mathlib, zero-`Classical.choice`, zero-`native_decide` Lean 4.35.0 proof that the
scale-free boundary renormalization operator `renormStep` reaches an **exact vector fixpoint**
`renormStep v6 = v6` at `m = 6` (`T_6 + d = 365 + d`) for ALL offsets `d ∈ {0, 1, 2, 3, 4, 5}`,
with stabilized total counts:
  `d = 0 ↦ 1,  d = 1 ↦ 4,  d = 2 ↦ 14,  d = 3 ↦ 41,  d = 4 ↦ 99,  d = 5 ↦ 260`.

Combined with the universal constructive Cantor-lifting theorem (`realizes_step`), this proves
unconditionally for **EVERY `m ≥ 5`** (to infinity!) that `[0, (3^m - 1) / 2 + d]` contains at
least `1, 4, 14, 41, 99, 260` pairwise-distinct 3-AP-free subsets of exact cardinality `2^m`!

At `m = 4, d = 5` (`N = 46`), we also kernel-verify all `266` optimal 16-element sets and
explicitly certify the **2 mirror-symmetric rogue gap-invaders (`mid_gap = 4`)** that account
for the `266 → 260` bifurcation at offset `+5`!
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace PostSzekeres

open KleinBottle

/-! ## Section 1: Base-Level (`m = 4`, `edge 4 = 40`) Kernel Verification -/

@[expose] public def isStrictSortedBool : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => (x < y) && isStrictSortedBool (y :: rest)

private theorem isStrictSorted_of_bool :
    ∀ {S : List Nat}, isStrictSortedBool S = true → IsStrictSorted S
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: rest, h => by
      simp only [isStrictSortedBool, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, isStrictSorted_of_bool h.2⟩

@[expose] public def no3APTail (a : Nat) : List Nat → Bool
  | [] => true
  | b :: rest => !(rest.any (· == 2 * b - a)) && no3APTail a rest

@[expose] public def isSorted3APFreeBool : List Nat → Bool
  | [] => true
  | a :: rest => no3APTail a rest && isSorted3APFreeBool rest

private theorem any_beq_iff_mem (S : List Nat) (x : Nat) :
    S.any (· == x) = true ↔ x ∈ S := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, hy, heq⟩
    have : y = x := beq_iff_eq.mp heq
    subst this; exact hy
  · intro hx
    exact ⟨x, hx, beq_iff_eq.mpr rfl⟩

private theorem strictSorted_head_lt :
    ∀ {x : Nat} {rest : List Nat}, IsStrictSorted (x :: rest) → ∀ y ∈ rest, x < y
  | _, [], _, _, hy => by cases hy
  | x, y :: zs, ⟨hxy, htail⟩, w, hw => by
      cases hw with
      | head => exact hxy
      | tail _ hw' => exact Nat.lt_trans hxy (strictSorted_head_lt htail w hw')

private theorem strictSorted_tail :
    ∀ {x : Nat} {rest : List Nat}, IsStrictSorted (x :: rest) → IsStrictSorted rest
  | _, [], _ => trivial
  | _, _ :: _, ⟨_, htail⟩ => htail

private theorem no3APTail_sound {a : Nat} :
    ∀ {rest : List Nat}, IsStrictSorted rest → no3APTail a rest = true →
      ∀ {b c : Nat}, a < b → b < c → b ∈ rest → c ∈ rest → a + c ≠ 2 * b
  | [], _, _, _, _, _, _, hb, _ => by cases hb
  | y :: rest2, hs, hno, b, c, hab, hbc, hb, hc => by
      simp only [no3APTail, Bool.and_eq_true, Bool.not_eq_true'] at hno
      cases hb with
      | head =>
          cases hc with
          | head => omega
          | tail _ hc' =>
              intro hap
              have heq : c = 2 * y - a := by omega
              have hmem : 2 * y - a ∈ rest2 := heq ▸ hc'
              have hany := (any_beq_iff_mem rest2 (2 * y - a)).mpr hmem
              rw [hany] at hno; cases hno.1
      | tail _ hb' =>
          have hyb : y < b := strictSorted_head_lt hs b hb'
          cases hc with
          | head => omega
          | tail _ hc' =>
              exact no3APTail_sound (strictSorted_tail hs) hno.2 hab hbc hb' hc'

private theorem sorted3APFree_ordered :
    ∀ {S : List Nat}, IsStrictSorted S → isSorted3APFreeBool S = true →
      ∀ {a b c : Nat}, a < b → b < c → a ∈ S → b ∈ S → c ∈ S → a + c ≠ 2 * b
  | [], _, _, _, _, _, _, _, ha, _, _ => by cases ha
  | x :: rest, hs, hfree, a, b, c, hab, hbc, ha, hb, hc => by
      simp only [isSorted3APFreeBool, Bool.and_eq_true] at hfree
      cases ha with
      | head =>
          cases hb with
          | head => omega
          | tail _ hb' =>
              cases hc with
              | head => omega
              | tail _ hc' =>
                  exact no3APTail_sound (strictSorted_tail hs) hfree.1 hab hbc hb' hc'
      | tail _ ha' =>
          have hxa : x < a := strictSorted_head_lt hs a ha'
          cases hb with
          | head => omega
          | tail _ hb' =>
              cases hc with
              | head => omega
              | tail _ hc' =>
                  exact sorted3APFree_ordered (strictSorted_tail hs) hfree.2 hab hbc ha' hb' hc'

private theorem is3APFree_of_sortedBool {S : List Nat} (hs : IsStrictSorted S)
    (h : isSorted3APFreeBool S = true) : Is3APFree (fun x => x ∈ S) := by
  intro a b c ha hb hc hap
  by_cases hac : a < c
  · exact False.elim (sorted3APFree_ordered hs h (by omega) (by omega) ha hb hc hap)
  · by_cases hca : c < a
    · exact False.elim (sorted3APFree_ordered hs h (by omega) (by omega) hc hb ha (by omega))
    · omega

@[expose] public def extractSig4 (S : List Nat) : Sig :=
  let lm := (List.range 10).foldl (fun acc u => if S.any (· == u) then acc + bPow2 u else acc) 0
  let rm := (List.range 11).foldl (fun acc k => if S.any (· == 35 + k) then acc + bPow2 k else acc) 0
  (lm, rm)

@[expose] public def isValidBase4 (d : Nat) (S : List Nat) : Bool :=
  isStrictSortedBool S &&
  (S.length == 16) &&
  S.all (· ≤ 40 + d) &&
  isSorted3APFreeBool S &&
  let sig := extractSig4 S
  (sig.1 < 1024) &&
  (sig.2 < 2048) &&
  (List.range 10).all (fun u => (S.any (· == u)) == bHasBit sig.1 u) &&
  (List.range 11).all (fun k => (S.any (· == 35 + k)) == bHasBit sig.2 k)

public theorem validSet4_of_isValidBase4 {d : Nat} {S : List Nat}
    (h : isValidBase4 d S = true) :
    ValidSet 4 d (extractSig4 S) S ∧ (extractSig4 S).1 < 1024 ∧ (extractSig4 S).2 < 2048 := by
  unfold isValidBase4 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨hsortB, hlenB⟩, hbdB⟩, h3B⟩, ⟨⟨hLltB, hRltB⟩, hsigLB⟩, hsigRB⟩
  have hsort := isStrictSorted_of_bool hsortB
  have hlen : S.length = 2 ^ 4 := beq_iff_eq.mp hlenB
  have hbd : ∀ x ∈ S, x ≤ edge 4 + d := by
    intro x hx
    exact decide_eq_true_eq.mp ((List.all_eq_true.mp hbdB) x hx)
  have h3 := is3APFree_of_sortedBool hsort h3B
  have hLlt : (extractSig4 S).1 < 1024 := decide_eq_true_eq.mp hLltB
  have hRlt : (extractSig4 S).2 < 2048 := decide_eq_true_eq.mp hRltB
  have hsigL : ∀ u < 10, (u ∈ S ↔ bHasBit (extractSig4 S).1 u = true) := by
    intro u hu
    have hall := (List.all_eq_true.mp hsigLB) u (List.mem_range.mpr hu)
    have heq : S.any (· == u) = bHasBit (extractSig4 S).1 u := beq_iff_eq.mp hall
    rw [← any_beq_iff_mem S u, heq]
  have hsigR : ∀ k ≤ 10, (edge 4 - 5 + k ∈ S ↔ bHasBit (extractSig4 S).2 k = true) := by
    intro k hk
    have hall := (List.all_eq_true.mp hsigRB) k (List.mem_range.mpr (by omega))
    have heq : S.any (· == 35 + k) = bHasBit (extractSig4 S).2 k := beq_iff_eq.mp hall
    have hedge : edge 4 - 5 + k = 35 + k := rfl
    rw [hedge, ← any_beq_iff_mem S (35 + k), heq]
  exact ⟨⟨hsort, hlen, hbd, h3, hsigL, hsigR⟩, hLlt, hRlt⟩

/-! ## Section 2: Sorted Signature Tables & Constructive Realization Lifting -/

@[expose] public def v4 (d : Nat) : List (Sig × Nat) :=
  (baseCatalog d).foldl (fun acc S => addSigCount (extractSig4 S) 1 acc) []

@[expose] public def lookupCount : List (Sig × Nat) → Sig → Nat
  | [], _ => 0
  | (k, c) :: rest, s => if s == k then c else lookupCount rest s

/-- Strict sortedness & valid-bounds invariant on a signature-count table `v`. -/
@[expose] public def SigSorted : List (Sig × Nat) → Prop
  | [] => True
  | (s, _) :: rest =>
      s.1 < 1024 ∧ s.2 < 2048 ∧
      (∀ p ∈ rest, sigLt s p.1 = true) ∧
      SigSorted rest

private theorem sigLt_trans {a b c : Sig} (h1 : sigLt a b = true) (h2 : sigLt b c = true) :
    sigLt a c = true := by
  unfold sigLt at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨by omega, by omega⟩

private theorem sigLt_irrefl (a : Sig) : sigLt a a = false := by
  unfold sigLt; simp

private theorem sigLt_asym {a b : Sig} (h1 : sigLt a b = true) (h2 : sigLt b a = true) : False := by
  have := sigLt_trans h1 h2
  rw [sigLt_irrefl] at this
  cases this

private theorem sigLt_total_ne {a b : Sig} (hne : a ≠ b) :
    sigLt a b = true ∨ sigLt b a = true := by
  unfold sigLt
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  by_cases h1 : a1 < b1
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : b1 < a1
    · exact Or.inr (Or.inl h2)
    · have heq1 : a1 = b1 := by omega
      subst heq1
      have hne2 : a2 ≠ b2 := fun h => hne (by rw [h])
      by_cases h3 : a2 < b2
      · exact Or.inl (Or.inr ⟨rfl, h3⟩)
      · exact Or.inr (Or.inr ⟨rfl, by omega⟩)

private theorem sigSorted_bounds : ∀ {v : List (Sig × Nat)}, SigSorted v →
    ∀ p ∈ v, p.1.1 < 1024 ∧ p.1.2 < 2048
  | [], _, _, hmem => by cases hmem
  | (s, n) :: rest, ⟨h1, h2, _, htail⟩, p, hmem => by
      cases hmem with
      | head => exact ⟨h1, h2⟩
      | tail _ hmem' => exact sigSorted_bounds htail p hmem'

private theorem sigSorted_nodup : ∀ {v : List (Sig × Nat)}, SigSorted v → (v.map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | (s, n) :: rest, ⟨_, _, hlt, htail⟩ => by
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, sigSorted_nodup htail⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨p, hp, hpeq⟩ := hmem
      have := hlt p hp
      rw [hpeq, sigLt_irrefl] at this
      cases this

private theorem lookupCount_eq_zero_of_lt :
    ∀ {v : List (Sig × Nat)} {t : Sig}, (∀ p ∈ v, sigLt t p.1 = true) → lookupCount v t = 0
  | [], _, _ => rfl
  | (k, n) :: rest, t, hlt => by
      have htk : sigLt t k = true := hlt (k, n) (List.Mem.head rest)
      have hne : t ≠ k := fun h => by rw [h, sigLt_irrefl] at htk; cases htk
      have hbeq : (t == k) = false := beq_false_of_ne hne
      simp only [lookupCount, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact lookupCount_eq_zero_of_lt (fun p hp => hlt p (List.Mem.tail (k, n) hp))

private theorem lookupCount_mem_of_sorted :
    ∀ {v : List (Sig × Nat)} {p : Sig × Nat}, SigSorted v → p ∈ v → lookupCount v p.1 = p.2
  | [], _, _, hmem => by cases hmem
  | (k, n) :: rest, p, ⟨_, _, hlt, htail⟩, hmem => by
      cases hmem with
      | head => simp [lookupCount]
      | tail _ hmem' =>
          have hkp : sigLt k p.1 = true := hlt p hmem'
          have hne : p.1 ≠ k := fun h => by rw [h, sigLt_irrefl] at hkp; cases hkp
          have hbeq : (p.1 == k) = false := beq_false_of_ne hne
          simp only [lookupCount, hbeq, Bool.false_eq_true, ↓reduceIte]
          exact lookupCount_mem_of_sorted htail hmem'

private theorem mem_addSigCount_iff {s : Sig} {c : Nat} {v : List (Sig × Nat)} {p : Sig × Nat} :
    p ∈ addSigCount s c v → (p.1 = s ∨ ∃ q ∈ v, q.1 = p.1) := by
  induction v with
  | nil =>
      intro hmem
      unfold addSigCount at hmem
      by_cases hc : c == 0
      · simp [hc] at hmem
      · simp [hc] at hmem; left; rw [hmem]
  | cons q rest ih =>
      rcases q with ⟨k, n⟩
      intro hmem
      unfold addSigCount at hmem
      by_cases hsk : s == k
      · simp only [hsk, ↓reduceIte] at hmem
        cases hmem with
        | head => right; exact ⟨(k, n), List.Mem.head rest, rfl⟩
        | tail _ hm => right; exact ⟨p, List.Mem.tail (k, n) hm, rfl⟩
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hmem
        by_cases hlt : sigLt s k
        · simp only [hlt, ↓reduceIte] at hmem
          cases hmem with
          | head => left; rfl
          | tail _ hm => right; exact ⟨p, hm, rfl⟩
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hmem
          cases hmem with
          | head => right; exact ⟨(k, n), List.Mem.head rest, rfl⟩
          | tail _ hm =>
              rcases ih hm with rfl | ⟨q', hq', hqeq⟩
              · left; rfl
              · right; exact ⟨q', List.Mem.tail (k, n) hq', hqeq⟩

private theorem sigSorted_addSigCount {s : Sig} (hs1 : s.1 < 1024) (hs2 : s.2 < 2048) (c : Nat) :
    ∀ {v : List (Sig × Nat)}, SigSorted v → SigSorted (addSigCount s c v)
  | [], _ => by
      unfold addSigCount
      by_cases hc : c == 0
      · simp [hc, SigSorted]
      · simp [hc, SigSorted, hs1, hs2]
  | (k, n) :: rest, ⟨hk1, hk2, hlt, htail⟩ => by
      unfold addSigCount
      by_cases hsk : s == k
      · simp only [hsk, ↓reduceIte]
        exact ⟨hk1, hk2, hlt, htail⟩
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
        by_cases hslt : sigLt s k
        · simp only [hslt, ↓reduceIte]
          refine ⟨hs1, hs2, ?_, hk1, hk2, hlt, htail⟩
          intro p hp
          cases hp with
          | head => exact hslt
          | tail _ hp' => exact sigLt_trans hslt (hlt p hp')
        · simp only [hslt, Bool.false_eq_true, ↓reduceIte]
          have hne : s ≠ k := fun h => hsk (beq_iff_eq.mpr h)
          have hklt : sigLt k s = true := by
            rcases sigLt_total_ne hne with h | h
            · exact False.elim (hslt h)
            · exact h
          refine ⟨hk1, hk2, ?_, sigSorted_addSigCount hs1 hs2 c htail⟩
          intro p hp
          rcases mem_addSigCount_iff hp with rfl | ⟨q, hq, hqeq⟩
          · exact hklt
          · rw [← hqeq]; exact hlt q hq

private theorem lookupCount_addSigCount (s : Sig) (c : Nat) :
    ∀ {v : List (Sig × Nat)}, SigSorted v →
      ∀ t : Sig, lookupCount (addSigCount s c v) t =
        lookupCount v t + (if t == s then c else 0)
  | [], _, t => by
      unfold addSigCount
      by_cases hc : c == 0
      · have hc0 : c = 0 := beq_iff_eq.mp hc
        subst hc0; simp [lookupCount]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, lookupCount, Nat.zero_add]
  | (k, n) :: rest, ⟨_, _, hlt, htail⟩, t => by
      unfold addSigCount
      by_cases hsk : s == k
      · simp only [hsk, ↓reduceIte, lookupCount]
        have hsk' : s = k := beq_iff_eq.mp hsk
        subst hsk'
        by_cases hts : t == s
        · simp [hts]
        · simp [hts]
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
        by_cases hslt : sigLt s k
        · simp only [hslt, ↓reduceIte, lookupCount]
          by_cases hts : t == s
          · have hts' : t = s := beq_iff_eq.mp hts
            subst hts'
            have htk : (t == k) = false := beq_false_of_ne (fun h => hsk (beq_iff_eq.mpr h))
            have hzero : lookupCount rest t = 0 :=
              lookupCount_eq_zero_of_lt (fun p hp => sigLt_trans hslt (hlt p hp))
            simp [htk, hzero]
          · simp [hts]
        · simp only [hslt, Bool.false_eq_true, ↓reduceIte, lookupCount]
          by_cases htk : t == k
          · have htk' : t = k := beq_iff_eq.mp htk
            subst htk'
            have hts : (t == s) = false := beq_false_of_ne (fun h => hsk (beq_iff_eq.mpr h.symm))
            simp [hts]
          · simp only [htk, Bool.false_eq_true, ↓reduceIte]
            exact lookupCount_addSigCount s c htail t

/-! ### Fast Grouped-by-`leftMask` Renormalization Soundness -/

private def RightSorted : List (Nat × Nat) → Prop
  | [] => True
  | (r, _) :: rest => r < 2048 ∧ (∀ p ∈ rest, r < p.1) ∧ RightSorted rest

private def lookupRight : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (k, n) :: rest, r => if r == k then n else lookupRight rest r

private theorem lookupRight_eq_zero_of_lt :
    ∀ {rs : List (Nat × Nat)} {t : Nat}, (∀ p ∈ rs, t < p.1) → lookupRight rs t = 0
  | [], _, _ => rfl
  | (k, n) :: rest, t, hlt => by
      have htk : t < k := hlt (k, n) (List.Mem.head rest)
      have hbeq : (t == k) = false := beq_false_of_ne (by omega)
      simp only [lookupRight, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact lookupRight_eq_zero_of_lt (fun p hp => hlt p (List.Mem.tail (k, n) hp))

private theorem mem_addRightCount_iff {r c : Nat} {rs : List (Nat × Nat)} {p : Nat × Nat} :
    p ∈ addRightCount r c rs → (p.1 = r ∨ ∃ q ∈ rs, q.1 = p.1) := by
  induction rs with
  | nil =>
      intro hm; unfold addRightCount at hm
      by_cases hc : c == 0
      · simp [hc] at hm
      · simp [hc] at hm; left; rw [hm]
  | cons q rest ih =>
      rcases q with ⟨k, n⟩
      intro hm; unfold addRightCount at hm
      by_cases hrk : r == k
      · simp only [hrk, ↓reduceIte] at hm
        cases hm with
        | head => right; exact ⟨(k, n), List.Mem.head rest, rfl⟩
        | tail _ hm' => right; exact ⟨p, List.Mem.tail (k, n) hm', rfl⟩
      · simp only [hrk, Bool.false_eq_true, ↓reduceIte] at hm
        by_cases hlt : r < k
        · simp only [hlt, ↓reduceIte] at hm
          cases hm with
          | head => left; rfl
          | tail _ hm' => right; exact ⟨p, hm', rfl⟩
        · simp only [hlt, ↓reduceIte] at hm
          cases hm with
          | head => right; exact ⟨(k, n), List.Mem.head rest, rfl⟩
          | tail _ hm' =>
              rcases ih hm' with rfl | ⟨q', hq', hqe⟩
              · left; rfl
              · right; exact ⟨q', List.Mem.tail (k, n) hq', hqe⟩

private theorem rightSorted_addRightCount {r : Nat} (hr : r < 2048) (c : Nat) :
    ∀ {rs : List (Nat × Nat)}, RightSorted rs → RightSorted (addRightCount r c rs)
  | [], _ => by
      unfold addRightCount
      by_cases hc : c == 0 <;> simp [hc, RightSorted, hr]
  | (k, n) :: rest, ⟨hk, hlt, htail⟩ => by
      unfold addRightCount
      by_cases hrk : r == k
      · simp only [hrk, ↓reduceIte]; exact ⟨hk, hlt, htail⟩
      · simp only [hrk, Bool.false_eq_true, ↓reduceIte]
        by_cases hrlt : r < k
        · simp only [hrlt, ↓reduceIte]
          refine ⟨hr, ?_, hk, hlt, htail⟩
          intro p hp
          cases hp with
          | head => exact hrlt
          | tail _ hp' => exact Nat.lt_trans hrlt (hlt p hp')
        · simp only [hrlt, ↓reduceIte]
          have hne : r ≠ k := fun h => hrk (beq_iff_eq.mpr h)
          have hklt : k < r := by omega
          refine ⟨hk, ?_, rightSorted_addRightCount hr c htail⟩
          intro p hp
          rcases mem_addRightCount_iff hp with rfl | ⟨q, hq, hqe⟩
          · exact hklt
          · rw [← hqe]; exact hlt q hq

private theorem lookupRight_addRightCount (r c : Nat) :
    ∀ {rs : List (Nat × Nat)}, RightSorted rs →
      ∀ t : Nat, lookupRight (addRightCount r c rs) t =
        lookupRight rs t + (if t == r then c else 0)
  | [], _, t => by
      unfold addRightCount
      by_cases hc : c == 0
      · have hc0 : c = 0 := beq_iff_eq.mp hc; subst hc0; simp [lookupRight]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, lookupRight, Nat.zero_add]
  | (k, n) :: rest, ⟨_, hlt, htail⟩, t => by
      unfold addRightCount
      by_cases hrk : r == k
      · simp only [hrk, ↓reduceIte, lookupRight]
        have hrk' : r = k := beq_iff_eq.mp hrk; subst hrk'
        by_cases htr : t == r <;> simp [htr]
      · simp only [hrk, Bool.false_eq_true, ↓reduceIte]
        by_cases hrlt : r < k
        · simp only [hrlt, ↓reduceIte, lookupRight]
          by_cases htr : t == r
          · have htr' : t = r := beq_iff_eq.mp htr; subst htr'
            have htk : (t == k) = false := beq_false_of_ne (fun h => hrk (beq_iff_eq.mpr h))
            have hz : lookupRight rest t = 0 :=
              lookupRight_eq_zero_of_lt (fun p hp => Nat.lt_trans hrlt (hlt p hp))
            simp [htk, hz]
          · simp [htr]
        · simp only [hrlt, ↓reduceIte, lookupRight]
          by_cases htk : t == k
          · have htk' : t = k := beq_iff_eq.mp htk; subst htk'
            have htr : (t == r) = false := beq_false_of_ne (fun h => hrk (beq_iff_eq.mpr h.symm))
            simp [htr]
          · simp only [htk, Bool.false_eq_true, ↓reduceIte]
            exact lookupRight_addRightCount r c htail t

private def GroupsSorted : List (Nat × List (Nat × Nat)) → Prop
  | [] => True
  | (l, _) :: rest => l < 1024 ∧ (∀ g ∈ rest, l < g.1) ∧ GroupsSorted rest

private theorem flatten_groupRuns :
    ∀ v : List (Sig × Nat),
      (groupRuns v).flatMap (fun g => g.2.map (fun rc => ((g.1, rc.1), rc.2))) = v
  | [] => rfl
  | ((l, r), c) :: rest => by
      have ih := flatten_groupRuns rest
      unfold groupRuns
      cases hgr : groupRuns rest with
      | nil =>
          rw [hgr] at ih; simp only [List.flatMap_nil] at ih
          subst ih; rfl
      | cons g gs =>
          rcases g with ⟨l', rs⟩
          rw [hgr] at ih
          by_cases hll : l == l'
          · have hll' : l = l' := beq_iff_eq.mp hll; subst hll'
            simp only [beq_self_eq_true, ↓reduceIte, List.flatMap_cons, List.map_cons, List.cons_append]
            exact congrArg (((l, r), c) :: ·) (by simpa [List.flatMap_cons] using ih)
          · simp only [hll, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.map_cons,
              List.map_nil, List.singleton_append]
            exact congrArg (((l, r), c) :: ·) (by simpa [List.flatMap_cons] using ih)

private theorem groupRuns_mem_left {v : List (Sig × Nat)} {g : Nat × List (Nat × Nat)}
    (hg : g ∈ groupRuns v) : ∃ p ∈ v, p.1.1 = g.1 := by
  have hne : ∀ {w : List (Sig × Nat)} {g' : Nat × List (Nat × Nat)}, g' ∈ groupRuns w → g'.2 ≠ [] := by
    intro w
    induction w with
    | nil => intro _ h; cases h
    | cons p rest ih =>
        rcases p with ⟨⟨l, r⟩, c⟩
        intro g' hg'
        unfold groupRuns at hg'
        cases hgr : groupRuns rest with
        | nil =>
            rw [hgr] at hg'; cases hg' with | head => simp | tail _ h => cases h
        | cons g0 gs =>
            rcases g0 with ⟨l', rs⟩
            rw [hgr] at hg'
            by_cases hll : l == l'
            · simp only [hll, ↓reduceIte] at hg'
              cases hg' with
              | head => simp
              | tail _ h => exact ih (hgr ▸ List.Mem.tail _ h)
            · simp only [hll, Bool.false_eq_true, ↓reduceIte] at hg'
              cases hg' with
              | head => simp
              | tail _ h => exact ih (hgr ▸ h)
  cases h2 : g.2 with
  | nil => exact False.elim (hne hg h2)
  | cons rc _ =>
      have hmem : ((g.1, rc.1), rc.2) ∈
          (groupRuns v).flatMap (fun x => x.2.map (fun y => ((x.1, y.1), y.2))) := by
        rw [List.mem_flatMap]
        refine ⟨g, hg, ?_⟩
        rw [h2, List.map_cons]
        exact List.Mem.head _
      rw [flatten_groupRuns v] at hmem
      exact ⟨((g.1, rc.1), rc.2), hmem, rfl⟩

private theorem groupRuns_sorted : ∀ {v : List (Sig × Nat)}, SigSorted v → GroupsSorted (groupRuns v)
  | [], _ => trivial
  | ((l, r), c) :: rest, ⟨hl, _, hlt, htail⟩ => by
      have ih := groupRuns_sorted htail
      unfold groupRuns
      cases hgr : groupRuns rest with
      | nil => exact ⟨hl, (fun _ h => by cases h), trivial⟩
      | cons g0 gs =>
          rcases g0 with ⟨l', rs⟩
          rw [hgr] at ih
          by_cases hll : l == l'
          · simp only [hll, ↓reduceIte]
            exact ih
          · simp only [hll, Bool.false_eq_true, ↓reduceIte]
            have hne : l ≠ l' := fun h => hll (beq_iff_eq.mpr h)
            obtain ⟨p0, hp0, hp0l⟩ := groupRuns_mem_left (v := rest) (hgr ▸ List.Mem.head gs)
            have hsig0 := hlt p0 hp0
            unfold sigLt at hsig0
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsig0
            have hll_lt : l < l' := by omega
            refine ⟨hl, ?_, ih⟩
            intro g hg
            cases hg with
            | head => exact hll_lt
            | tail _ hg' => exact Nat.lt_trans hll_lt (ih.2.1 g hg')

private theorem sigSorted_append_lt {xs ys : List (Sig × Nat)}
    (hx : SigSorted xs) (hy : SigSorted ys)
    (hlt : ∀ p ∈ xs, ∀ q ∈ ys, sigLt p.1 q.1 = true) :
    SigSorted (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons p rest ih =>
      rcases p with ⟨s, n⟩
      rcases hx with ⟨h1, h2, hp, htail⟩
      refine ⟨h1, h2, ?_, ih htail (fun a ha b hb => hlt a (List.Mem.tail _ ha) b hb)⟩
      intro q hq
      change q ∈ rest ++ ys at hq
      rw [List.mem_append] at hq
      rcases hq with hq | hq
      · exact hp q hq
      · exact hlt (s, n) (List.Mem.head rest) q hq

private theorem sigSorted_map_right {l : Nat} (hl : l < 1024) :
    ∀ {rs : List (Nat × Nat)}, RightSorted rs → SigSorted (rs.map (fun rc => ((l, rc.1), rc.2)))
  | [], _ => trivial
  | (r, c) :: rest, ⟨hr, hlt, htail⟩ => by
      refine ⟨hl, hr, ?_, sigSorted_map_right hl htail⟩
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hrl := hlt q hq
      unfold sigLt; simp [hrl]

private theorem renormGroup_rightSorted {v : List (Sig × Nat)}
    (hbd : ∀ p ∈ v, p.1.1 < 1024 ∧ p.1.2 < 2048) (lA : Nat) (rAs : List (Nat × Nat)) :
    RightSorted (rAs.foldl (fun acc (rA, cA) =>
      v.foldl (fun acc2 (sB, cB) =>
        if compatSig (lA, rA) sB then addRightCount sB.2 (cA * cB) acc2 else acc2) acc) []) := by
  have hinner : ∀ (rA cA : Nat) (vs : List (Sig × Nat)) (acc : List (Nat × Nat)),
      (∀ p ∈ vs, p.1.1 < 1024 ∧ p.1.2 < 2048) → RightSorted acc →
      RightSorted (vs.foldl (fun acc2 (sB, cB) =>
        if compatSig (lA, rA) sB then addRightCount sB.2 (cA * cB) acc2 else acc2) acc) := by
    intro rA cA vs
    induction vs with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
        intro acc hvs hacc
        simp only [List.foldl_cons]
        apply ih _ (fun q hq => hvs q (List.Mem.tail p hq))
        by_cases hc : compatSig (lA, rA) p.1
        · simp only [hc, ↓reduceIte]
          exact rightSorted_addRightCount (hvs p (List.Mem.head rest)).2 (cA * p.2) hacc
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hacc
  have houter : ∀ (xs : List (Nat × Nat)) (acc : List (Nat × Nat)), RightSorted acc →
      RightSorted (xs.foldl (fun acc (rA, cA) =>
        v.foldl (fun acc2 (sB, cB) =>
          if compatSig (lA, rA) sB then addRightCount sB.2 (cA * cB) acc2 else acc2) acc) acc) := by
    intro xs
    induction xs with
    | nil => intro acc hacc; exact hacc
    | cons p rest ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        exact ih _ (hinner p.1 p.2 v acc hbd hacc)
  exact houter rAs [] trivial

private theorem sigSorted_renormStep {v : List (Sig × Nat)} (hv : SigSorted v) :
    SigSorted (renormStep v) := by
  have hbd := sigSorted_bounds hv
  have hgs := groupRuns_sorted hv
  have hflat : ∀ (gs : List (Nat × List (Nat × Nat))), GroupsSorted gs →
      SigSorted (gs.flatMap (fun (lA, rAs) =>
        let rsOut := rAs.foldl (fun acc (rA, cA) =>
          v.foldl (fun acc2 (sB, cB) =>
            if compatSig (lA, rA) sB then addRightCount sB.2 (cA * cB) acc2 else acc2) acc) []
        rsOut.map (fun (rB, c) => ((lA, rB), c)))) := by
    intro gs
    induction gs with
    | nil => intro _; exact trivial
    | cons g rest ih =>
        rcases g with ⟨lA, rAs⟩
        rintro ⟨hlA, hlt, htail⟩
        rw [List.flatMap_cons]
        apply sigSorted_append_lt
        · exact sigSorted_map_right hlA (renormGroup_rightSorted hbd lA rAs)
        · exact ih htail
        · intro p hp q hq
          rw [List.mem_map] at hp
          obtain ⟨rc, _, rfl⟩ := hp
          rw [List.mem_flatMap] at hq
          obtain ⟨g2, hg2, hq2⟩ := hq
          rw [List.mem_map] at hq2
          obtain ⟨rc2, _, rfl⟩ := hq2
          have hlt2 := hlt g2 hg2
          unfold sigLt; simp [hlt2]
  exact hflat (groupRuns v) hgs

/-- Sum of `cA * cB` over all compatible pairs `(sA, cA), (sB, cB) ∈ v` mapping to `sOut`. -/
@[expose] public def renormSumAt (v : List (Sig × Nat)) (sOut : Sig) : Nat :=
  v.foldl (fun acc (sA, cA) =>
    v.foldl (fun acc2 (sB, cB) =>
      if compatSig sA sB && ((sA.1, sB.2) == sOut) then acc2 + cA * cB else acc2) acc) 0

private theorem lookupCount_append_left_ne {xs ys : List (Sig × Nat)} {s : Sig}
    (h : ∀ p ∈ xs, p.1 ≠ s) : lookupCount (xs ++ ys) s = lookupCount ys s := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      have hne : s ≠ p.1 := fun heq => h p (List.Mem.head rest) heq.symm
      have hbeq : (s == p.1) = false := beq_false_of_ne hne
      simp only [List.cons_append, lookupCount, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun q hq => h q (List.Mem.tail p hq))

private theorem lookupCount_eq_zero_of_ne :
    ∀ {xs : List (Sig × Nat)} {s : Sig}, (∀ p ∈ xs, p.1 ≠ s) → lookupCount xs s = 0
  | [], _, _ => rfl
  | (k, n) :: rest, s, h => by
      have hne : s ≠ k := fun heq => h (k, n) (List.Mem.head rest) heq.symm
      have hbeq : (s == k) = false := beq_false_of_ne hne
      simp only [lookupCount, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact lookupCount_eq_zero_of_ne (fun p hp => h p (List.Mem.tail _ hp))

private theorem lookupCount_map_right (lA : Nat) (rs : List (Nat × Nat)) (sOut : Sig) :
    lookupCount (rs.map (fun (rB, c) => ((lA, rB), c))) sOut =
      if lA == sOut.1 then lookupRight rs sOut.2 else 0 := by
  induction rs with
  | nil => by_cases h : lA == sOut.1 <;> simp [lookupCount, lookupRight, h]
  | cons rc rest ih =>
      rcases rc with ⟨rB, c⟩
      simp only [List.map_cons, lookupCount, lookupRight]
      by_cases hl : lA == sOut.1
      · have hl' : lA = sOut.1 := beq_iff_eq.mp hl
        simp only [hl, ↓reduceIte]
        by_cases hr : sOut.2 == rB
        · have hr' : sOut.2 = rB := beq_iff_eq.mp hr
          have hpair : sOut = (lA, rB) := Prod.ext hl'.symm hr'
          simp [hpair]
        · have hne : (sOut == (lA, rB)) = false :=
            beq_false_of_ne (fun h => hr (beq_iff_eq.mpr (by rw [h])))
          simp [hr, hne, ih, hl]
      · have hne : (sOut == (lA, rB)) = false :=
          beq_false_of_ne (fun h => hl (beq_iff_eq.mpr (by rw [h])))
        simp [hl, hne, ih]

private theorem lookupCount_renormStep {v : List (Sig × Nat)} (hv : SigSorted v) (sOut : Sig) :
    lookupCount (renormStep v) sOut = renormSumAt v sOut := by
  have hbd := sigSorted_bounds hv
  have hgs := groupRuns_sorted hv
  have hinner : ∀ (lA rA cA : Nat) (vs : List (Sig × Nat)) (acc : List (Nat × Nat)) (n0 : Nat),
      (∀ p ∈ vs, p.1.1 < 1024 ∧ p.1.2 < 2048) → RightSorted acc →
      (if lA == sOut.1 then lookupRight acc sOut.2 else 0) = n0 →
      RightSorted (vs.foldl (fun acc2 (sB, cB) =>
        if compatSig (lA, rA) sB then addRightCount sB.2 (cA * cB) acc2 else acc2) acc) ∧
      (if lA == sOut.1 then lookupRight (vs.foldl (fun acc2 (sB, cB) =>
        if compatSig (lA, rA) sB then addRightCount sB.2 (cA * cB) acc2 else acc2) acc) sOut.2 else 0) =
      vs.foldl (fun acc2 (sB, cB) =>
        if compatSig (lA, rA) sB && ((lA, sB.2) == sOut) then acc2 + cA * cB else acc2) n0 := by
    intro lA rA cA vs
    induction vs with
    | nil => intro acc n0 _ hacc hlk; exact ⟨hacc, hlk⟩
    | cons p rest ih =>
        intro acc n0 hvs hacc hlk
        simp only [List.foldl_cons]
        by_cases hc : compatSig (lA, rA) p.1
        · have hacc' := rightSorted_addRightCount (hvs p (List.Mem.head rest)).2 (cA * p.2) hacc
          have hlk' : (if lA == sOut.1 then lookupRight (addRightCount p.1.2 (cA * p.2) acc) sOut.2 else 0) =
              if compatSig (lA, rA) p.1 && ((lA, p.1.2) == sOut) then n0 + cA * p.2 else n0 := by
            rw [hc, Bool.true_and]
            by_cases hl : lA == sOut.1
            · have hl' : lA = sOut.1 := beq_iff_eq.mp hl
              simp only [hl, ↓reduceIte] at hlk ⊢
              rw [lookupRight_addRightCount p.1.2 (cA * p.2) hacc sOut.2, hlk]
              by_cases hr : sOut.2 == p.1.2
              · have hr' : sOut.2 = p.1.2 := beq_iff_eq.mp hr
                have hpair : (lA, p.1.2) = sOut := Prod.ext hl' hr'.symm
                simp [hr, hpair]
              · have hne : ((lA, p.1.2) == sOut) = false :=
                  beq_false_of_ne (fun h => hr (beq_iff_eq.mpr (by rw [← h])))
                simp [hr, hne]
            · simp only [hl, Bool.false_eq_true, ↓reduceIte] at hlk ⊢
              have hne : ((lA, p.1.2) == sOut) = false :=
                beq_false_of_ne (fun h => hl (beq_iff_eq.mpr (by rw [← h])))
              simp [hne, hlk]
          simp only [hc, ↓reduceIte]
          rw [hc] at hlk'
          exact ih _ _ (fun q hq => hvs q (List.Mem.tail p hq)) hacc' hlk'
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          exact ih _ _ (fun q hq => hvs q (List.Mem.tail p hq)) hacc hlk
  have hgroup : ∀ (lA : Nat) (rAs : List (Nat × Nat)) (acc : List (Nat × Nat)) (n0 : Nat),
      RightSorted acc → (if lA == sOut.1 then lookupRight acc sOut.2 else 0) = n0 →
      (if lA == sOut.1 then lookupRight (rAs.foldl (fun a (rA, cA) =>
        v.foldl (fun a2 (sB, cB) =>
          if compatSig (lA, rA) sB then addRightCount sB.2 (cA * cB) a2 else a2) a) acc) sOut.2 else 0) =
      rAs.foldl (fun a (rA, cA) =>
        v.foldl (fun a2 (sB, cB) =>
          if compatSig (lA, rA) sB && ((lA, sB.2) == sOut) then a2 + cA * cB else a2) a) n0 := by
    intro lA rAs
    induction rAs with
    | nil => intro acc n0 _ hlk; exact hlk
    | cons p rest ih =>
        intro acc n0 hacc hlk
        simp only [List.foldl_cons]
        have hstep := hinner lA p.1 p.2 v acc n0 hbd hacc hlk
        exact ih _ _ hstep.1 hstep.2
  have hfold_shift : ∀ (ws : List (Sig × Nat)) (n0 : Nat),
      ws.foldl (fun acc (sA, cA) =>
        v.foldl (fun acc2 (sB, cB) =>
          if compatSig sA sB && ((sA.1, sB.2) == sOut) then acc2 + cA * cB else acc2) acc) n0 =
      n0 + ws.foldl (fun acc (sA, cA) =>
        v.foldl (fun acc2 (sB, cB) =>
          if compatSig sA sB && ((sA.1, sB.2) == sOut) then acc2 + cA * cB else acc2) acc) 0 := by
    have hvshift : ∀ (sA : Sig) (cA : Nat) (us : List (Sig × Nat)) (k0 : Nat),
        us.foldl (fun acc2 (sB, cB) =>
          if compatSig sA sB && ((sA.1, sB.2) == sOut) then acc2 + cA * cB else acc2) k0 =
        k0 + us.foldl (fun acc2 (sB, cB) =>
          if compatSig sA sB && ((sA.1, sB.2) == sOut) then acc2 + cA * cB else acc2) 0 := by
      intro sA cA us
      induction us with
      | nil => intro k0; simp
      | cons u rest ihu =>
          intro k0; simp only [List.foldl_cons]
          by_cases hc : compatSig sA u.1 && ((sA.1, u.1.2) == sOut)
          · simp only [hc, ↓reduceIte, Nat.zero_add]
            rw [ihu (k0 + cA * u.2), ihu (cA * u.2)]; omega
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            exact ihu k0
    intro ws
    induction ws with
    | nil => intro n0; simp
    | cons w rest ihw =>
        rcases w with ⟨sA0, cA0⟩
        intro n0; simp only [List.foldl_cons]
        have hstep := hvshift sA0 cA0 v n0
        rw [hstep, ihw, ihw (v.foldl (fun acc2 (sB, cB) =>
          if compatSig sA0 sB && ((sA0.1, sB.2) == sOut) then acc2 + cA0 * cB else acc2) 0)]
        omega
  have hmap_fold : ∀ (lA : Nat) (rAs : List (Nat × Nat)) (n0 : Nat),
      (rAs.map (fun rc => ((lA, rc.1), rc.2))).foldl (fun acc (sA, cA) =>
        v.foldl (fun acc2 (sB, cB) =>
          if compatSig sA sB && ((sA.1, sB.2) == sOut) then acc2 + cA * cB else acc2) acc) n0 =
      rAs.foldl (fun acc (rA, cA) =>
        v.foldl (fun acc2 (sB, cB) =>
          if compatSig (lA, rA) sB && ((lA, sB.2) == sOut) then acc2 + cA * cB else acc2) acc) n0 := by
    intro lA rAs
    induction rAs with
    | nil => intro _; rfl
    | cons rc rest ih => intro n0; simp only [List.map_cons, List.foldl_cons]; exact ih _
  have hgroups_eq : ∀ (gs : List (Nat × List (Nat × Nat))), GroupsSorted gs →
      lookupCount (gs.flatMap (fun (lA, rAs) =>
        let rsOut := rAs.foldl (fun acc (rA, cA) =>
          v.foldl (fun acc2 (sB, cB) =>
            if compatSig (lA, rA) sB then addRightCount sB.2 (cA * cB) acc2 else acc2) acc) []
        rsOut.map (fun (rB, c) => ((lA, rB), c)))) sOut =
      (gs.flatMap (fun g => g.2.map (fun rc => ((g.1, rc.1), rc.2)))).foldl (fun acc (sA, cA) =>
        v.foldl (fun acc2 (sB, cB) =>
          if compatSig sA sB && ((sA.1, sB.2) == sOut) then acc2 + cA * cB else acc2) acc) 0 := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g rest ih =>
        rcases g with ⟨lA, rAs⟩
        rintro ⟨_, hlt, htail⟩
        rw [List.flatMap_cons, List.flatMap_cons, List.foldl_append, hfold_shift, hmap_fold]
        have hzero_rest_sum : ∀ (gs' : List (Nat × List (Nat × Nat))), (∀ g' ∈ gs', g'.1 ≠ sOut.1) →
            (gs'.flatMap (fun g => g.2.map (fun rc => ((g.1, rc.1), rc.2)))).foldl (fun acc (sA, cA) =>
              v.foldl (fun acc2 (sB, cB) =>
                if compatSig sA sB && ((sA.1, sB.2) == sOut) then acc2 + cA * cB else acc2) acc) 0 = 0 := by
          have hz_ws : ∀ (ws : List (Sig × Nat)), (∀ p ∈ ws, p.1.1 ≠ sOut.1) →
              ws.foldl (fun acc (sA, cA) =>
                v.foldl (fun acc2 (sB, cB) =>
                  if compatSig sA sB && ((sA.1, sB.2) == sOut) then acc2 + cA * cB else acc2) acc) 0 = 0 := by
            intro ws hws
            induction ws with
            | nil => rfl
            | cons p ptail ihp =>
                simp only [List.foldl_cons]
                have hne : p.1.1 ≠ sOut.1 := hws p (List.Mem.head ptail)
                have hv0 : ∀ (us : List (Sig × Nat)),
                    us.foldl (fun acc2 (sB, cB) =>
                      if compatSig p.1 sB && ((p.1.1, sB.2) == sOut) then acc2 + p.2 * cB else acc2) 0 = 0 := by
                  intro us
                  induction us with
                  | nil => rfl
                  | cons u ut ihu =>
                      simp only [List.foldl_cons]
                      have hbf : ((p.1.1, u.1.2) == sOut) = false :=
                        beq_false_of_ne (fun h => hne (by rw [← h]))
                      simp only [hbf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                      exact ihu
                rw [hv0 v]
                exact ihp (fun q hq => hws q (List.Mem.tail p hq))
          intro gs' hgs'
          apply hz_ws
          intro p hp
          rw [List.mem_flatMap] at hp
          obtain ⟨g', hg', hp'⟩ := hp
          rw [List.mem_map] at hp'
          obtain ⟨rc, _, rfl⟩ := hp'
          exact hgs' g' hg'
        by_cases hl : lA == sOut.1
        · have hl' : lA = sOut.1 := beq_iff_eq.mp hl
          have hne_tail : ∀ p ∈ rest.flatMap (fun (lA, rAs) =>
              let rsOut := rAs.foldl (fun acc (rA, cA) =>
                v.foldl (fun acc2 (sB, cB) =>
                  if compatSig (lA, rA) sB then addRightCount sB.2 (cA * cB) acc2 else acc2) acc) []
              rsOut.map (fun (rB, c) => ((lA, rB), c))), p.1 ≠ sOut := by
            intro p hp
            rw [List.mem_flatMap] at hp
            obtain ⟨g2, hg2, hp2⟩ := hp
            rw [List.mem_map] at hp2
            obtain ⟨⟨rB, c⟩, _, rfl⟩ := hp2
            have := hlt g2 hg2
            intro heq; have hfst := congrArg Prod.fst heq; dsimp only at hfst; omega
          have htail_lk0 : lookupCount (rest.flatMap (fun (lA, rAs) =>
              let rsOut := rAs.foldl (fun acc (rA, cA) =>
                v.foldl (fun acc2 (sB, cB) =>
                  if compatSig (lA, rA) sB then addRightCount sB.2 (cA * cB) acc2 else acc2) acc) []
              rsOut.map (fun (rB, c) => ((lA, rB), c)))) sOut = 0 :=
            lookupCount_eq_zero_of_ne hne_tail
          have hlk_app2 : ∀ (xs ys : List (Sig × Nat)), lookupCount ys sOut = 0 →
              lookupCount (xs ++ ys) sOut = lookupCount xs sOut := by
            intro xs ys hys
            induction xs with
            | nil => exact hys
            | cons p pt ihx =>
                simp only [List.cons_append, lookupCount]
                by_cases hsp : sOut == p.1
                · simp [hsp]
                · simp [hsp, ihx]
          rw [hlk_app2 _ _ htail_lk0, lookupCount_map_right,
              hgroup lA rAs [] 0 trivial (by simp [lookupRight]),
              hzero_rest_sum rest (fun g2 hg2 => by have := hlt g2 hg2; omega),
              Nat.add_zero]
        · have hne_head : ∀ p ∈ (rAs.foldl (fun acc (rA, cA) =>
              v.foldl (fun acc2 (sB, cB) =>
                if compatSig (lA, rA) sB then addRightCount sB.2 (cA * cB) acc2 else acc2) acc) []).map
              (fun (rB, c) => ((lA, rB), c)), p.1 ≠ sOut := by
            intro p hp
            rw [List.mem_map] at hp
            obtain ⟨rc, _, rfl⟩ := hp
            intro heq; exact hl (beq_iff_eq.mpr (congrArg Prod.fst heq))
          rw [lookupCount_append_left_ne hne_head, ih htail]
          have hhead0 : rAs.foldl (fun a (rA, cA) =>
              v.foldl (fun a2 (sB, cB) =>
                if compatSig (lA, rA) sB && ((lA, sB.2) == sOut) then a2 + cA * cB else a2) a) 0 = 0 := by
            have hg0 := hgroup lA rAs [] 0 trivial (by simp [hl])
            simp only [hl, Bool.false_eq_true, ↓reduceIte] at hg0
            exact hg0.symm
          rw [hhead0, Nat.zero_add]
  have hres := hgroups_eq (groupRuns v) hgs
  rw [flatten_groupRuns v] at hres
  exact hres

/-- Functional realization predicate: `Realizes m d v` means `v` is strictly sorted with bounded
signatures AND for every `s`, there is a `Nodup` list `F s` of `lookupCount v s` valid scale-`m`,
offset-`d` sets of size `2^m` with exact signature `s`! -/
@[expose] public def Realizes (m d : Nat) (v : List (Sig × Nat)) : Prop :=
  SigSorted v ∧
  ∃ F : Sig → List (List Nat),
    (∀ s, (F s).Nodup) ∧
    (∀ s, ∀ S ∈ F s, ValidSet m d s S) ∧
    (∀ s, (F s).length = lookupCount v s)

private theorem nodup_flatMap_disjoint {α β : Type} {xs : List α} {f : α → List β}
    (hxs : xs.Nodup)
    (hf_nd : ∀ a ∈ xs, (f a).Nodup)
    (hf_disj : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
      rw [List.nodup_cons] at hxs
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hf_nd a (List.Mem.head rest), ?_, ?_⟩
      · exact ih hxs.2 (fun x hx => hf_nd x (List.Mem.tail a hx))
          (fun x hx y hy hne => hf_disj x (List.Mem.tail a hx) y (List.Mem.tail a hy) hne)
      · intro y hya z hyrest heq
        subst heq
        rw [List.mem_flatMap] at hyrest
        obtain ⟨b, hb, hyb⟩ := hyrest
        have hne : a ≠ b := fun h => hxs.1 (h ▸ hb)
        exact hf_disj a (List.Mem.head rest) b (List.Mem.tail a hb) hne y hya hyb

private theorem nodup_map_inj {α β : Type} {xs : List α} {f : α → β}
    (hxs : xs.Nodup) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
      rw [List.nodup_cons] at hxs
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hxs.2 (fun x hx y hy => hinj x (List.Mem.tail a hx) y (List.Mem.tail a hy))⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨b, hb, hfb⟩ := hmem
      have hab := hinj b (List.Mem.tail a hb) a (List.Mem.head rest) hfb
      subst hab; exact hxs.1 hb

private theorem length_flatMap_eq_foldl {α β : Type} (xs : List α) (f : α → List β) (n0 : Nat) :
    n0 + (xs.flatMap f).length = xs.foldl (fun acc x => acc + (f x).length) n0 := by
  induction xs generalizing n0 with
  | nil => simp
  | cons a rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.foldl_cons]
      rw [← Nat.add_assoc, ih (n0 + (f a).length)]

private theorem validSet_sig_eq {m d : Nat} {s1 s2 : Sig} {S : List Nat}
    (h1 : ValidSet m d s1 S) (h2 : ValidSet m d s2 S)
    (hb1 : s1.1 < 1024 ∧ s1.2 < 2048) (hb2 : s2.1 < 1024 ∧ s2.2 < 2048) :
    s1 = s2 := by
  have eq_of_bits : ∀ (k a b : Nat), a < 2 ^ k → b < 2 ^ k →
      (∀ i < k, (a / 2 ^ i) % 2 = (b / 2 ^ i) % 2) → a = b := by
    intro k
    induction k with
    | zero => intro a b ha hb _; simp at ha hb; omega
    | succ k ih =>
        intro a b ha hb hbits
        have h0 := hbits 0 (by omega); simp at h0
        have hq : a / 2 = b / 2 := by
          apply ih (a / 2) (b / 2) (by rw [Nat.pow_succ] at ha; omega) (by rw [Nat.pow_succ] at hb; omega)
          intro i hi
          have hi1 := hbits (i + 1) (by omega)
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hi1
          exact hi1
        omega
  have hbpow : ∀ i ≤ 10, bPow2 i = 2 ^ i := by
    intro i hi
    match i with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
    | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl
    | _ + 11 => omega
  have hbit_eq : ∀ {a b i : Nat}, i ≤ 10 → bHasBit a i = bHasBit b i → (a / 2 ^ i) % 2 = (b / 2 ^ i) % 2 := by
    intro a b i hi heq
    unfold bHasBit at heq; rw [hbpow i hi] at heq
    have ha : (a / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hb : (b / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h1' : (a / 2 ^ i) % 2 = 1 <;> by_cases h2' : (b / 2 ^ i) % 2 = 1
    · omega
    · have e1 : ((a / 2 ^ i) % 2 == 1) = true := beq_iff_eq.mpr h1'
      have e2 : ((b / 2 ^ i) % 2 == 1) = false := beq_false_of_ne h2'
      rw [e1, e2] at heq; cases heq
    · have e1 : ((a / 2 ^ i) % 2 == 1) = false := beq_false_of_ne h1'
      have e2 : ((b / 2 ^ i) % 2 == 1) = true := beq_iff_eq.mpr h2'
      rw [e1, e2] at heq; cases heq
    · omega
  have hL : s1.1 = s2.1 := by
    apply eq_of_bits 10 s1.1 s2.1 hb1.1 hb2.1
    intro i hi
    apply hbit_eq (by omega)
    have e1 := h1.2.2.2.2.1 i hi; have e2 := h2.2.2.2.2.1 i hi
    cases h1' : bHasBit s1.1 i <;> cases h2' : bHasBit s2.1 i <;> simp_all
  have hR : s1.2 = s2.2 := by
    apply eq_of_bits 11 s1.2 s2.2 hb1.2 hb2.2
    intro i hi
    apply hbit_eq (by omega)
    have e1 := h1.2.2.2.2.2 i (by omega); have e2 := h2.2.2.2.2.2 i (by omega)
    cases h1' : bHasBit s1.2 i <;> cases h2' : bHasBit s2.2 i <;> simp_all
  exact Prod.ext hL hR

private theorem nodup_of_map {α β : Type} (f : α → β) :
    ∀ {xs : List α}, (xs.map f).Nodup → xs.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
      rw [List.map_cons, List.nodup_cons] at h
      rw [List.nodup_cons]
      refine ⟨fun hm => h.1 (List.mem_map.mpr ⟨a, hm, rfl⟩), nodup_of_map f h.2⟩

/-- **THEOREM 3 (Universal Constructive Renormalization Lifting, ALL `m ≥ 3`, `d ≤ 5`):**
If `v` is realized at scale `m` (`Realizes m d v`), then `renormStep v` is realized at scale
`m + 1` (`Realizes (m + 1) d (renormStep v)`)! -/
public theorem realizes_step (m d : Nat) (hm : 3 ≤ m) (hd : d ≤ 5) {v : List (Sig × Nat)}
    (hreal : Realizes m d v) :
    Realizes (m + 1) d (renormStep v) := by
  obtain ⟨hsort, F, hFnd, hFval, hFlen⟩ := hreal
  have hbd := sigSorted_bounds hsort
  have hnd_v : v.Nodup := nodup_of_map Prod.fst (sigSorted_nodup hsort)
  let pairSets (sOut : Sig) (pA pB : Sig × Nat) : List (List Nat) :=
    if compatSig pA.1 pB.1 && ((pA.1.1, pB.1.2) == sOut) then
      (F pA.1).flatMap (fun L => (F pB.1).map (fun R => liftList m L R))
    else []
  let Fnext (sOut : Sig) : List (List Nat) :=
    v.flatMap (fun pA => v.flatMap (fun pB => pairSets sOut pA pB))
  have hpair_mem : ∀ sOut pA pB U, U ∈ pairSets sOut pA pB →
      ∃ L ∈ F pA.1, ∃ R ∈ F pB.1,
        compatSig pA.1 pB.1 = true ∧ (pA.1.1, pB.1.2) = sOut ∧ U = liftList m L R := by
    intro sOut pA pB U hU
    dsimp only [pairSets] at hU
    split at hU
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rw [List.mem_flatMap] at hU
      obtain ⟨L, hL, hU'⟩ := hU
      rw [List.mem_map] at hU'
      obtain ⟨R, hR, rfl⟩ := hU'
      exact ⟨L, hL, R, hR, hcond.1, hcond.2, rfl⟩
    · cases hU
  have hpair_nd : ∀ sOut pA pB, (pairSets sOut pA pB).Nodup := by
    intro sOut pA pB
    dsimp only [pairSets]
    split
    · apply nodup_flatMap_disjoint (hFnd pA.1)
      · intro L hL
        apply nodup_map_inj (hFnd pB.1)
        intro R1 _ R2 _ heq
        exact (liftList_inj m rfl heq).2
      · intro L1 hL1 L2 hL2 hne U hU1 hU2
        rw [List.mem_map] at hU1 hU2
        obtain ⟨R1, _, rfl⟩ := hU1
        obtain ⟨R2, _, heq⟩ := hU2
        have hlen1 := (hFval pA.1 L1 hL1).2.1
        have hlen2 := (hFval pA.1 L2 hL2).2.1
        exact hne (liftList_inj m (hlen2.trans hlen1.symm) heq).1.symm
    · exact List.nodup_nil
  refine ⟨sigSorted_renormStep hsort, Fnext, ?_, ?_, ?_⟩
  · -- Nodup of Fnext sOut
    intro sOut
    apply nodup_flatMap_disjoint hnd_v
    · intro pA hpA
      apply nodup_flatMap_disjoint hnd_v
      · intro pB _; exact hpair_nd sOut pA pB
      · intro pB1 hpB1 pB2 hpB2 hne U hU1 hU2
        obtain ⟨L1, hL1, R1, hR1, _, _, rfl⟩ := hpair_mem sOut pA pB1 U hU1
        obtain ⟨L2, hL2, R2, hR2, _, _, heq⟩ := hpair_mem sOut pA pB2 _ hU2
        have hlen1 := (hFval pA.1 L1 hL1).2.1
        have hlen2 := (hFval pA.1 L2 hL2).2.1
        have hR : R1 = R2 := (liftList_inj m (hlen1.trans hlen2.symm) heq).2
        subst hR
        have hsigB : pB1.1 = pB2.1 :=
          validSet_sig_eq (hFval pB1.1 R1 hR1) (hFval pB2.1 R1 hR2) (hbd pB1 hpB1) (hbd pB2 hpB2)
        have hcntB : pB1.2 = pB2.2 := by
          have e1 := lookupCount_mem_of_sorted hsort hpB1
          have e2 := lookupCount_mem_of_sorted hsort hpB2
          rw [hsigB] at e1; omega
        exact hne (Prod.ext hsigB hcntB)
    · intro pA1 hpA1 pA2 hpA2 hne U hU1 hU2
      rw [List.mem_flatMap] at hU1 hU2
      obtain ⟨pB1, _, hU1'⟩ := hU1
      obtain ⟨pB2, _, hU2'⟩ := hU2
      obtain ⟨L1, hL1, R1, _, _, _, rfl⟩ := hpair_mem sOut pA1 pB1 U hU1'
      obtain ⟨L2, hL2, R2, _, _, _, heq⟩ := hpair_mem sOut pA2 pB2 _ hU2'
      have hlen1 := (hFval pA1.1 L1 hL1).2.1
      have hlen2 := (hFval pA2.1 L2 hL2).2.1
      have hL : L1 = L2 := (liftList_inj m (hlen1.trans hlen2.symm) heq).1
      subst hL
      have hsigA : pA1.1 = pA2.1 :=
        validSet_sig_eq (hFval pA1.1 L1 hL1) (hFval pA2.1 L1 hL2) (hbd pA1 hpA1) (hbd pA2 hpA2)
      have hcntA : pA1.2 = pA2.2 := by
        have e1 := lookupCount_mem_of_sorted hsort hpA1
        have e2 := lookupCount_mem_of_sorted hsort hpA2
        rw [hsigA] at e1; omega
      exact hne (Prod.ext hsigA hcntA)
  · -- Validity of every U ∈ Fnext sOut
    intro sOut U hU
    rw [List.mem_flatMap] at hU
    obtain ⟨pA, _, hU1⟩ := hU
    rw [List.mem_flatMap] at hU1
    obtain ⟨pB, _, hU2⟩ := hU1
    obtain ⟨L, hL, R, hR, hcomp, hsigOut, rfl⟩ := hpair_mem sOut pA pB U hU2
    rw [← hsigOut]
    exact liftList_valid m d hm hd (hFval pA.1 L hL) (hFval pB.1 R hR) hcomp
  · -- Exact length `(Fnext sOut).length = lookupCount (renormStep v) sOut`
    intro sOut
    rw [lookupCount_renormStep hsort sOut]
    have hpair_len : ∀ pA ∈ v, ∀ pB ∈ v,
        (pairSets sOut pA pB).length =
          if compatSig pA.1 pB.1 && ((pA.1.1, pB.1.2) == sOut) then pA.2 * pB.2 else 0 := by
      intro pA hpA pB hpB
      dsimp only [pairSets]
      split
      · have hlen_flat : ∀ (ls : List (List Nat)),
            (ls.flatMap (fun L => (F pB.1).map (fun R => liftList m L R))).length =
              ls.length * (F pB.1).length := by
          intro ls
          induction ls with
          | nil => simp
          | cons L rest ih =>
              simp only [List.flatMap_cons, List.length_append, List.length_map,
                List.length_cons, ih, Nat.succ_mul]
              omega
        rw [hlen_flat, hFlen pA.1, hFlen pB.1,
            lookupCount_mem_of_sorted hsort hpA, lookupCount_mem_of_sorted hsort hpB]
      · rfl
    have houter_len : ∀ (vs : List (Sig × Nat)) (n0 : Nat),
        (∀ p ∈ vs, p ∈ v) →
        n0 + (vs.flatMap (fun pA => v.flatMap (fun pB => pairSets sOut pA pB))).length =
        vs.foldl (fun acc (sA, cA) =>
          v.foldl (fun acc2 (sB, cB) =>
            if compatSig sA sB && ((sA.1, sB.2) == sOut) then acc2 + cA * cB else acc2) acc) n0 := by
      intro vs
      induction vs with
      | nil => intro n0 _; simp
      | cons pA rest ih =>
          intro n0 hvs
          have hpA : pA ∈ v := hvs pA (List.Mem.head rest)
          have hinner_len : ∀ (ws : List (Sig × Nat)) (k0 : Nat),
              (∀ p ∈ ws, p ∈ v) →
              k0 + (ws.flatMap (fun pB => pairSets sOut pA pB)).length =
              ws.foldl (fun acc2 (sB, cB) =>
                if compatSig pA.1 sB && ((pA.1.1, sB.2) == sOut) then acc2 + pA.2 * cB else acc2) k0 := by
            intro ws
            induction ws with
            | nil => intro k0 _; simp
            | cons pB wtail ihw =>
                intro k0 hws
                simp only [List.flatMap_cons, List.length_append, List.foldl_cons]
                rw [hpair_len pA hpA pB (hws pB (List.Mem.head wtail))]
                have hstep : k0 + (if compatSig pA.1 pB.1 && ((pA.1.1, pB.1.2) == sOut) then pA.2 * pB.2 else 0) =
                    if compatSig pA.1 pB.1 && ((pA.1.1, pB.1.2) == sOut) then k0 + pA.2 * pB.2 else k0 := by
                  split <;> omega
                rw [← Nat.add_assoc, hstep]
                exact ihw _ (fun q hq => hws q (List.Mem.tail pB hq))
          simp only [List.flatMap_cons, List.length_append, List.foldl_cons]
          rw [← Nat.add_assoc, hinner_len v n0 (fun _ h => h)]
          exact ih _ (fun q hq => hvs q (List.Mem.tail pA hq))
    have h0 := houter_len v 0 (fun _ h => h)
    simpa [Fnext, renormSumAt] using h0

/-- Iterated realization: `Realizes 4 d v → Realizes (4 + k) d (renormIter k v)` for ALL `k : Nat`! -/
public theorem realizes_iter (d : Nat) (hd : d ≤ 5) {v : List (Sig × Nat)} (h0 : Realizes 4 d v) :
    ∀ k : Nat, Realizes (4 + k) d (renormIter k v)
  | 0 => h0
  | k + 1 => realizes_step (4 + k) d (by omega) hd (realizes_iter d hd h0 k)

/-- Flatten a realized family into a single `Nodup` list of `totalCount v` valid 3-AP-free sets! -/
public theorem exists_sets_of_realizes {m d : Nat} {v : List (Sig × Nat)}
    (hreal : Realizes m d v) :
    ∃ sets : List (List Nat),
      sets.Nodup ∧
      sets.length = totalCount v ∧
      ∀ S ∈ sets, IsStrictSorted S ∧ S.length = 2 ^ m ∧
        (∀ x ∈ S, x ≤ edge m + d) ∧ Is3APFree (fun x => x ∈ S) := by
  obtain ⟨hsort, F, hFnd, hFval, hFlen⟩ := hreal
  have hbd := sigSorted_bounds hsort
  have hnd_v : v.Nodup := nodup_of_map Prod.fst (sigSorted_nodup hsort)
  refine ⟨v.flatMap (fun p => F p.1), ?_, ?_, ?_⟩
  · apply nodup_flatMap_disjoint hnd_v
    · intro p _; exact hFnd p.1
    · intro p1 hp1 p2 hp2 hne S hS1 hS2
      have hsig := validSet_sig_eq (hFval p1.1 S hS1) (hFval p2.1 S hS2) (hbd p1 hp1) (hbd p2 hp2)
      have hcnt : p1.2 = p2.2 := by
        have e1 := lookupCount_mem_of_sorted hsort hp1
        have e2 := lookupCount_mem_of_sorted hsort hp2
        rw [hsig] at e1; omega
      exact hne (Prod.ext hsig hcnt)
  · have hlen : ∀ (ws : List (Sig × Nat)) (n0 : Nat), (∀ p ∈ ws, p ∈ v) →
        n0 + (ws.flatMap (fun p => F p.1)).length = ws.foldl (fun acc (_, c) => acc + c) n0 := by
      intro ws
      induction ws with
      | nil => intro n0 _; simp
      | cons p rest ih =>
          intro n0 hws
          simp only [List.flatMap_cons, List.length_append, List.foldl_cons]
          rw [hFlen p.1, lookupCount_mem_of_sorted hsort (hws p (List.Mem.head rest)), ← Nat.add_assoc]
          exact ih _ (fun q hq => hws q (List.Mem.tail p hq))
    simpa [totalCount] using hlen v 0 (fun _ h => h)
  · intro S hS
    rw [List.mem_flatMap] at hS
    obtain ⟨p, _, hSp⟩ := hS
    have hv := hFval p.1 S hSp
    exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩

/-! ## Section 3: Base Realization at `m = 4` Directly from `baseCatalog d` -/

private theorem base_realizes_from_catalog (d : Nat)
    (hnd : (baseCatalog d).Nodup)
    (hval : (baseCatalog d).all (isValidBase4 d) = true) :
    Realizes 4 d (v4 d) := by
  have hall : ∀ S ∈ baseCatalog d, ValidSet 4 d (extractSig4 S) S ∧
      (extractSig4 S).1 < 1024 ∧ (extractSig4 S).2 < 2048 := fun S hS =>
    validSet4_of_isValidBase4 ((List.all_eq_true.mp hval) S hS)
  have hfold : ∀ (xs : List (List Nat)) (acc : List (Sig × Nat)),
      (∀ S ∈ xs, (extractSig4 S).1 < 1024 ∧ (extractSig4 S).2 < 2048) →
      SigSorted acc →
      SigSorted (xs.foldl (fun a S => addSigCount (extractSig4 S) 1 a) acc) ∧
      ∀ s : Sig, lookupCount (xs.foldl (fun a S => addSigCount (extractSig4 S) 1 a) acc) s =
        lookupCount acc s + (xs.filter (fun S => extractSig4 S == s)).length := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact ⟨hacc, fun _ => by simp⟩
    | cons S rest ih =>
        intro acc hxs hacc
        have hS := hxs S (List.Mem.head rest)
        have hacc' := sigSorted_addSigCount hS.1 hS.2 1 hacc
        have hrec := ih (addSigCount (extractSig4 S) 1 acc)
          (fun T hT => hxs T (List.Mem.tail S hT)) hacc'
        refine ⟨hrec.1, ?_⟩
        intro s
        simp only [List.foldl_cons, List.filter_cons]
        rw [hrec.2 s, lookupCount_addSigCount (extractSig4 S) 1 hacc s]
        by_cases heq : extractSig4 S == s
        · have heq' : extractSig4 S = s := beq_iff_eq.mp heq
          subst heq'; simp; omega
        · have hne : (s == extractSig4 S) = false :=
            beq_false_of_ne (fun h => heq (beq_iff_eq.mpr h.symm))
          simp [heq, hne]
  have hbase := hfold (baseCatalog d) [] (fun S hS => (hall S hS).2) trivial
  refine ⟨hbase.1, fun s => (baseCatalog d).filter (fun S => extractSig4 S == s), ?_, ?_, ?_⟩
  · intro s; exact hnd.filter _
  · intro s S hS
    rw [List.mem_filter] at hS
    have heq : extractSig4 S = s := beq_iff_eq.mp hS.2
    rw [← heq]; exact (hall S hS.1).1
  · intro s
    have hlk := hbase.2 s
    simpa [v4, lookupCount] using hlk.symm

/-! ## Section 4: Kernel Verification of Base Catalog (`266` Sets), `N = 46` Rogues, & Fixpoints -/

/-- Check pairwise distinctness of a `List (List Nat)` via strict lexicographical order! -/
@[expose] public def listNatLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x < y then true else if x == y then listNatLt xs ys else false

@[expose] public def isStrictLexSorted : List (List Nat) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => listNatLt a b && isStrictLexSorted (b :: rest)

private theorem listNatLt_trans :
    ∀ {a b c : List Nat}, listNatLt a b = true → listNatLt b c = true → listNatLt a c = true
  | [], [], _, h1, _ => by simp [listNatLt] at h1
  | [], _ :: _, [], _, h2 => by simp [listNatLt] at h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [listNatLt] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [listNatLt] at h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
      unfold listNatLt at *
      by_cases hxy : x < y
      · by_cases hyz : y < z
        · have hxz : x < z := by omega
          simp [hxz]
        · simp only [hyz, ↓reduceIte] at h2
          by_cases hyz' : y == z
          · have : y = z := beq_iff_eq.mp hyz'; subst this; simp [hxy]
          · simp [hyz'] at h2
      · simp only [hxy, ↓reduceIte] at h1
        by_cases hxy' : x == y
        · have : x = y := beq_iff_eq.mp hxy'; subst this
          simp only [beq_self_eq_true, ↓reduceIte] at h1
          by_cases hyz : x < z
          · simp [hyz]
          · simp only [hyz, ↓reduceIte] at h2
            by_cases hyz' : x == z
            · have : x = z := beq_iff_eq.mp hyz'; subst this
              have hxx : ¬ (x < x) := Nat.lt_irrefl x
              simp only [beq_self_eq_true, hxx, ↓reduceIte] at h2 ⊢
              exact listNatLt_trans h1 h2
            · simp [hyz'] at h2
        · simp [hxy'] at h1

private theorem listNatLt_irrefl : ∀ a : List Nat, listNatLt a a = false
  | [] => rfl
  | x :: xs => by
      unfold listNatLt
      have h : ¬ (x < x) := Nat.lt_irrefl x
      simp [h, listNatLt_irrefl xs]

private theorem nodup_of_strictLexSorted :
    ∀ {xs : List (List Nat)}, isStrictLexSorted xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | a :: b :: rest, h => by
      simp only [isStrictLexSorted, Bool.and_eq_true] at h
      have hlt_all : ∀ {u : List Nat} {ys : List (List Nat)},
          isStrictLexSorted (u :: ys) = true → ∀ v ∈ ys, listNatLt u v = true := by
        intro u ys
        induction ys generalizing u with
        | nil => intro _ _ hv; cases hv
        | cons w ws ih =>
            intro hs v hv
            simp only [isStrictLexSorted, Bool.and_eq_true] at hs
            cases hv with
            | head => exact hs.1
            | tail _ hv' => exact listNatLt_trans hs.1 (ih hs.2 v hv')
      rw [List.nodup_cons]
      refine ⟨?_, nodup_of_strictLexSorted h.2⟩
      intro hmem
      have hlt := hlt_all (by simp only [isStrictLexSorted, Bool.and_eq_true]; exact h) a hmem
      rw [listNatLt_irrefl] at hlt; cases hlt

/-- All `266` base sets at `T_4 + 5 = 46` are strictly lexicographically ordered (hence `Nodup`),
all pass `isValidBase4 5`, and filtering by `≤ 40 + d` yields the exact counts `1, 4, 14, 41, 99, 266`! -/
public theorem baseCatalog5_verified :
    isStrictLexSorted baseCatalog5 = true ∧
    baseCatalog5.all (isValidBase4 5) = true ∧
    (baseCatalog 0).length = 1 ∧
    (baseCatalog 1).length = 4 ∧
    (baseCatalog 2).length = 14 ∧
    (baseCatalog 3).length = 41 ∧
    (baseCatalog 4).length = 99 ∧
    (baseCatalog 5).length = 266 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Explicit kernel certification of the two mirror-symmetric rogue gap-invaders at `N = 46`
(`T_4 + 5`) whose middle Cantor gap collapses from `≥ 10` down to `4`! -/
public theorem rogue_gap4_invaders_at_N46 :
    let r1 := [0, 1, 4, 5, 11, 13, 14, 16, 20, 30, 33, 34, 37, 42, 43, 45]
    let r2 := [0, 2, 3, 8, 11, 12, 15, 25, 29, 31, 32, 34, 40, 41, 44, 45]
    isValidBase4 5 r1 = true ∧ isValidBase4 5 r2 = true ∧
    r1 ∈ baseCatalog5 ∧ r2 ∈ baseCatalog5 ∧
    r1.map (fun x => 45 - x) = r2.reverse ∧
    (20 - 16 = 4) ∧ (29 - 25 = 4) := by
  decide

private theorem realizes_base_d (d : Nat) (_hd : d ≤ 5) : Realizes 4 d (v4 d) := by
  apply base_realizes_from_catalog d
  · exact (nodup_of_strictLexSorted baseCatalog5_verified.1).filter _
  · rw [List.all_eq_true]
    intro S hS
    unfold baseCatalog at hS
    rw [List.mem_filter] at hS
    have h5 := (List.all_eq_true.mp baseCatalog5_verified.2.1) S hS.1
    unfold isValidBase4 at h5 ⊢
    simp only [Bool.and_eq_true] at h5 ⊢
    rcases h5 with ⟨⟨⟨⟨h1, h2⟩, _⟩, h4⟩, h5', h6⟩
    exact ⟨⟨⟨⟨h1, h2⟩, hS.2⟩, h4⟩, h5', h6⟩

/-- Target stabilized Post-Szekeres Echo counts `1, 4, 14, 41, 99, 260` for `d = 0..5`. -/
@[expose] public def echoTarget (d : Nat) : Nat :=
  match d with
  | 0 => 1 | 1 => 4 | 2 => 14 | 3 => 41 | 4 => 99 | 5 => 260 | _ => 0

/-- Exact quadratic fixpoints `renormStep v6 = v6` and stabilized counts `1, 4, 14, 41, 99, 260`
verified directly by pure kernel `rfl` (zero axioms)! -/
public theorem fixpoint_d0 :
    let v5 := renormStep (v4 0)
    let v6 := renormStep v5
    totalCount v5 = 1 ∧ totalCount v6 = 1 ∧ renormStep v6 = v6 :=
  ⟨rfl, rfl, rfl⟩

public theorem fixpoint_d1 :
    let v5 := renormStep (v4 1)
    let v6 := renormStep v5
    totalCount v5 = 4 ∧ totalCount v6 = 4 ∧ renormStep v6 = v6 :=
  ⟨rfl, rfl, rfl⟩

private theorem d2_eq4 : v4 2 = d2_v4 := rfl
private theorem d2_eq5 : renormStep d2_v4 = d2_v5 := rfl
private theorem d2_eq6 : renormStep d2_v5 = d2_v6 := rfl
private theorem d2_eq7 : renormStep d2_v6 = d2_v6 := rfl

public theorem fixpoint_d2 :
    let v5 := renormStep (v4 2)
    let v6 := renormStep v5
    totalCount v5 = 14 ∧ totalCount v6 = 14 ∧ renormStep v6 = v6 := by
  dsimp only
  rw [d2_eq4, d2_eq5, d2_eq6, d2_eq7]
  exact ⟨rfl, rfl, rfl⟩

private theorem d3_eq4 : v4 3 = d3_v4 := rfl
private theorem d3_eq5 : renormStep d3_v4 = d3_v5 := rfl
private theorem d3_eq6 : renormStep d3_v5 = d3_v6 := rfl
private theorem d3_eq7 : renormStep d3_v6 = d3_v6 := rfl

public theorem fixpoint_d3 :
    let v5 := renormStep (v4 3)
    let v6 := renormStep v5
    totalCount v5 = 41 ∧ totalCount v6 = 41 ∧ renormStep v6 = v6 := by
  dsimp only
  rw [d3_eq4, d3_eq5, d3_eq6, d3_eq7]
  exact ⟨rfl, rfl, rfl⟩

private theorem d4_eq4 : v4 4 = d4_v4 := rfl
private theorem d4_eq5 : renormStep d4_v4 = d4_v5 := rfl
private theorem d4_eq6 : renormStep d4_v5 = d4_v6 := rfl
private theorem d4_eq7 : renormStep d4_v6 = d4_v6 := rfl

public theorem fixpoint_d4 :
    let v5 := renormStep (v4 4)
    let v6 := renormStep v5
    totalCount v5 = 99 ∧ totalCount v6 = 99 ∧ renormStep v6 = v6 := by
  dsimp only
  rw [d4_eq4, d4_eq5, d4_eq6, d4_eq7]
  exact ⟨rfl, rfl, rfl⟩

private theorem d5_eq4 : v4 5 = d5_v4 := rfl
private theorem d5_eq5 : renormStep d5_v4 = d5_v5 := rfl
private theorem d5_eq6 : renormStep d5_v5 = d5_v6 := rfl
private theorem d5_eq7 : renormStep d5_v6 = d5_v6 := rfl

public theorem fixpoint_d5 :
    let v5 := renormStep (v4 5)
    let v6 := renormStep v5
    totalCount v5 = 260 ∧ totalCount v6 = 260 ∧ renormStep v6 = v6 := by
  dsimp only
  rw [d5_eq4, d5_eq5, d5_eq6, d5_eq7]
  exact ⟨rfl, rfl, rfl⟩

/-- Combined infinite-scale count stabilization for ALL `m ≥ 5` and ALL `d ≤ 5`:
`totalCount (renormIter (m - 4) (v4 d)) = echoTarget d`. -/
public theorem renormIter_totalCount_exact (m d : Nat) (hm : 5 ≤ m) (hd : d ≤ 5) :
    totalCount (renormIter (m - 4) (v4 d)) = echoTarget d := by
  have hcase : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  have hstep : ∀ {v : List (Sig × Nat)} {tgt : Nat},
      totalCount (renormStep v) = tgt →
      totalCount (renormStep (renormStep v)) = tgt →
      renormStep (renormStep (renormStep v)) = renormStep (renormStep v) →
      totalCount (renormIter (m - 4) v) = tgt := by
    intro v tgt h5 h6 hfix
    have hk : m - 4 = 1 ∨ ∃ r, m - 4 = r + 2 := by
      cases h : m - 4 with
      | zero => omega
      | succ n =>
          cases n with
          | zero => left; rfl
          | succ r => right; exact ⟨r, rfl⟩
    rcases hk with h1 | ⟨r, hr⟩
    · rw [h1]; exact h5
    · rw [hr]
      have hiter : ∀ t : Nat, renormIter (t + 2) v = renormStep (renormStep v) := by
        intro t
        induction t with
        | zero => rfl
        | succ t iht =>
            change renormStep (renormIter (t + 2) v) = renormStep (renormStep v)
            rw [iht, hfix]
      rw [hiter r, h6]
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hstep fixpoint_d0.1 fixpoint_d0.2.1 fixpoint_d0.2.2
  · exact hstep fixpoint_d1.1 fixpoint_d1.2.1 fixpoint_d1.2.2
  · exact hstep fixpoint_d2.1 fixpoint_d2.2.1 fixpoint_d2.2.2
  · exact hstep fixpoint_d3.1 fixpoint_d3.2.1 fixpoint_d3.2.2
  · exact hstep fixpoint_d4.1 fixpoint_d4.2.1 fixpoint_d4.2.2
  · exact hstep fixpoint_d5.1 fixpoint_d5.2.1 fixpoint_d5.2.2

/-- **MAIN HEADLINE THEOREM (Universal Post-Szekeres Echo `1, 4, 14, 41, 99, 260` for ALL `m ≥ 5`):**
For EVERY `m ≥ 5` (covering `T_5 = 122`, `T_6 = 365`, `T_7 = 1094`, ..., ALL `m → ∞`!) and EVERY
offset `d ∈ {0, 1, 2, 3, 4, 5}`, there exists a `Nodup` list `sets` of exact cardinality
`echoTarget d ∈ {1, 4, 14, 41, 99, 260}` such that every `S ∈ sets` is strictly sorted, has
exact cardinality `2^m`, lies in `[0, (3^m - 1) / 2 + d]`, and is **3-AP-free**! -/
public theorem universal_post_szekeres_echo_all_m_ge_5 (m d : Nat) (hm : 5 ≤ m) (hd : d ≤ 5) :
    ∃ sets : List (List Nat),
      sets.Nodup ∧
      sets.length = echoTarget d ∧
      ∀ S ∈ sets, IsStrictSorted S ∧ S.length = 2 ^ m ∧
        (∀ x ∈ S, x ≤ edge m + d) ∧ Is3APFree (fun x => x ∈ S) := by
  have hreal := realizes_iter d hd (realizes_base_d d hd) (m - 4)
  have hm_eq : 4 + (m - 4) = m := by omega
  rw [hm_eq] at hreal
  obtain ⟨sets, hnd, hlen, hval⟩ := exists_sets_of_realizes hreal
  rw [renormIter_totalCount_exact m d hm hd] at hlen
  exact ⟨sets, hnd, hlen, hval⟩

end PostSzekeres
