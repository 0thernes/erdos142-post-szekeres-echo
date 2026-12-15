-- SPDX-License-Identifier: Apache-2.0
module

public import PostSzekeres

/-! # Palomar Solution: Post-Szekeres Echo (`1, 4, 14, 41, 99, 260`) & Klein-Bottle Immunity -/

set_option autoImplicit false

namespace PostSzekeres.Challenge

open KleinBottle

public theorem szekeres_crystal_kleinBottleFree_target (m : Nat) :
    IsKleinBottleFree (szekeresLen m) (InSzekeres m) ∧
    (∀ mask < 2 ^ m, InSzekeres m (evalTernary01 m mask + 1)) ∧
    (∀ a b, a < 2 ^ m → b < 2 ^ m → evalTernary01 m a + 1 = evalTernary01 m b + 1 → a = b) :=
  KleinBottle.szekeres_crystal_kleinBottleFree m

public theorem cantor_double_palindromic_kb_free_target (N : Nat) (A : Nat → Prop)
    (hdom : ∀ x, A x → 1 ≤ x ∧ x ≤ N / 3) (h3 : Is3APFree A) :
    IsKleinBottleFree N (CantorDouble N A) ∧ (∀ x, A x → ¬ A (N + 1 - x)) :=
  KleinBottle.cantor_double_palindromic_kb_free N A hdom h3

public theorem universal_post_szekeres_echo_target (m d : Nat) (hm : 5 ≤ m) (hd : d ≤ 5) :
    ∃ sets : List (List Nat),
      sets.Nodup ∧
      sets.length = echoTarget d ∧
      ∀ S ∈ sets, IsStrictSorted S ∧ S.length = 2 ^ m ∧
        (∀ x ∈ S, x ≤ edge m + d) ∧ Is3APFree (fun x => x ∈ S) :=
  PostSzekeres.universal_post_szekeres_echo_all_m_ge_5 m d hm hd

end PostSzekeres.Challenge
