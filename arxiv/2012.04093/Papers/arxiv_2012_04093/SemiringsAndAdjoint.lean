module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Diego Jaramillo, "Hyperoperations in
   exponential fields", arXiv:2012.04093, https://arxiv.org/abs/2012.04093. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Ring.Nat
public import Papers.arxiv_2012_04093.Defs

import Mathlib.Algebra.Group.InjSurj
import Mathlib.Algebra.Ring.Ext
import Mathlib.Logic.Function.Iterate

/-!
# Semirings, Level Orderings, Tetration, and Right Conjugation

This module formalizes Proposition `prop:Hsemiring`, the explicit inductive verification of
Theorem `th:Fsemiring` together with its `E`-isomorphism and submonoid remarks, the level
ordering `ltLevel` (`prop:mono`, `prop:monday`, equivalence with `<`), the tetration formula
`eq:tetration`, and the right-conjugation framework `Ad_f` distinguishing nonexponential and
exponential sequences (Figures 1a and 1b).

## Main declarations

- `hSemiring`, `hSemiring_equiv_nat`, `nat_hSemiring_eq`: Commutative semiring structure
  `(ℕ, H 1, H 2)` (`prop:Hsemiring`).
- `F_closure`, `F_add_zero`, ..., `F_mul_assoc`: Explicit inductive verification of
  `th:Fsemiring`.
- `natLevelStepRingEquiv`, `natLevelAddSubmonoid`, `natLevelCastPredMonoidHom`: Level-stepping
  semiring isomorphisms and submonoid embedding `(NatLevel w₀ (n + 1), +) ≤ (NatLevel w₀ n, *)`.
- `ltLevel`, `ltLevel_iff_lt`, `prop_mono`, `prop_monday`: Level orderings and monotonicity.
- `eq_tetration`: Iterated exponential identity `(E w₀)^[n + 1] 0 = H 4 w₀ n`.
- `adConj`, `adConjAddCommMonoid`, `adConjCommSemiring`, `adConjStepRingEquiv`,
  `IsExponentialSeq`: Right conjugation `Ad_f`, hyperoperation conjugation, and exponential
  versus nonexponential sequences.

## Source correspondence

- `1-semirings.tex` L23–173 (`prop:Hsemiring`), L274–375 (`th:Fsemiring` and Remarks),
  L376–438 (`ltLevel`, `prop:mono`, `prop:monday`, `eq:tetration`), L439–468 (`Ad_f`, Fig. 1).
- Preprint: `arXiv:2012.04093` (Juan D. Jaramillo, *Hyperoperations in Exponential Fields*).

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2012_04093

/-! ### Proposition `prop:Hsemiring`: `(ℕ, H 1, H 2)` as a commutative semiring -/

section HSemiring

theorem H_one_add_zero (a : ℕ) : H 1 a 0 = a :=
  H_one_zero a

theorem H_one_zero_add (a : ℕ) : H 1 0 a = a := by
  induction a with
  | zero => exact H_one_zero 0
  | succ a ih => rw [H_recursion, ih, H_zero]

private theorem H_one_succ_left (a b : ℕ) : H 1 (a + 1) b = H 1 a b + 1 := by
  induction b with
  | zero => rw [H_one_zero, H_one_zero]
  | succ b ih => rw [H_recursion, H_recursion, H_zero, H_zero, ih]

theorem H_one_comm (a b : ℕ) : H 1 a b = H 1 b a := by
  induction b with
  | zero => rw [H_one_add_zero, H_one_zero_add]
  | succ b ih => rw [H_recursion, H_zero, ih, ← H_one_succ_left]

theorem H_one_assoc (a b c : ℕ) : H 1 (H 1 a b) c = H 1 a (H 1 b c) := by
  induction c with
  | zero => rw [H_one_add_zero, H_one_add_zero]
  | succ c ih =>
    calc
      H 1 (H 1 a b) (c + 1)
          = H 0 (H 1 a b) (H 1 (H 1 a b) c) := H_recursion 0 (H 1 a b) c
      _ = H 1 (H 1 a b) c + 1 := H_zero _ _
      _ = H 1 a (H 1 b c) + 1 := by rw [ih]
      _ = H 0 a (H 1 a (H 1 b c)) := (H_zero a _).symm
      _ = H 1 a (H 1 b c + 1) := (H_recursion 0 a (H 1 b c)).symm
      _ = H 1 a (H 0 b (H 1 b c)) := by rw [H_zero]
      _ = H 1 a (H 1 b (c + 1)) := by rw [← H_recursion 0 b c]

theorem H_two_mul_zero (a : ℕ) : H 2 a 0 = 0 :=
  H_two_zero a

theorem H_two_zero_mul (a : ℕ) : H 2 0 a = 0 := by
  induction a with
  | zero => exact H_two_zero 0
  | succ a ih => rw [H_recursion, ih, H_one_add_zero]

theorem H_two_mul_one (a : ℕ) : H 2 a 1 = a := by
  rw [H_recursion, H_two_zero, H_one_add_zero]

theorem H_two_one_mul (a : ℕ) : H 2 1 a = a := by
  induction a with
  | zero => exact H_two_zero 1
  | succ a ih =>
    rw [H_recursion, ih, H_one_comm, H_recursion, H_one_zero, H_zero]

theorem H_two_left_distrib (a b c : ℕ) :
    H 2 a (H 1 b c) = H 1 (H 2 a b) (H 2 a c) := by
  induction c with
  | zero => rw [H_one_add_zero, H_two_zero, H_one_add_zero]
  | succ c ih =>
    calc
      H 2 a (H 1 b (c + 1))
          = H 2 a (H 0 b (H 1 b c)) := by rw [H_recursion 0 b c]
      _ = H 2 a (H 1 b c + 1) := by rw [H_zero]
      _ = H 1 a (H 2 a (H 1 b c)) := H_recursion 1 a (H 1 b c)
      _ = H 1 a (H 1 (H 2 a b) (H 2 a c)) := by rw [ih]
      _ = H 1 (H 1 a (H 2 a b)) (H 2 a c) := (H_one_assoc _ _ _).symm
      _ = H 1 (H 1 (H 2 a b) a) (H 2 a c) := by rw [H_one_comm a (H 2 a b)]
      _ = H 1 (H 2 a b) (H 1 a (H 2 a c)) := H_one_assoc _ _ _
      _ = H 1 (H 2 a b) (H 2 a (c + 1)) := by rw [← H_recursion 1 a c]

private theorem H_one_succ_eq (a : ℕ) : H 1 a 1 = a + 1 := by
  rw [H_recursion, H_one_zero, H_zero]

private theorem H_one_one_add_eq (a : ℕ) : H 1 1 a = a + 1 := by
  rw [H_one_comm, H_one_succ_eq]

theorem H_two_right_distrib (a b c : ℕ) :
    H 2 (H 1 b c) a = H 1 (H 2 b a) (H 2 c a) := by
  induction a with
  | zero => rw [H_two_zero, H_two_zero, H_two_zero, H_one_zero]
  | succ a ih =>
    have h1 : H 1 (H 2 b a) b = H 2 b (H 1 a 1) := by
      rw [H_two_left_distrib, H_two_mul_one]
    have h2 : H 1 (H 2 c a) c = H 2 c (H 1 a 1) := by
      rw [H_two_left_distrib, H_two_mul_one]
    calc
      H 2 (H 1 b c) (a + 1)
          = H 2 (H 1 b c) (H 1 a 1) := by rw [H_one_succ_eq]
      _ = H 1 (H 2 (H 1 b c) a) (H 2 (H 1 b c) 1) := H_two_left_distrib _ _ _
      _ = H 1 (H 1 (H 2 b a) (H 2 c a)) (H 1 b c) := by rw [ih, H_two_mul_one]
      _ = H 1 (H 2 b a) (H 1 (H 2 c a) (H 1 b c)) := H_one_assoc _ _ _
      _ = H 1 (H 2 b a) (H 1 (H 1 (H 2 c a) b) c) := by rw [← H_one_assoc (H 2 c a) b c]
      _ = H 1 (H 2 b a) (H 1 (H 1 b (H 2 c a)) c) := by rw [H_one_comm (H 2 c a) b]
      _ = H 1 (H 2 b a) (H 1 b (H 1 (H 2 c a) c)) := by rw [H_one_assoc b (H 2 c a) c]
      _ = H 1 (H 1 (H 2 b a) b) (H 1 (H 2 c a) c) := (H_one_assoc _ _ _).symm
      _ = H 1 (H 2 b (H 1 a 1)) (H 2 c (H 1 a 1)) := by rw [h1, h2]
      _ = H 1 (H 2 b (a + 1)) (H 2 c (a + 1)) := by rw [H_one_succ_eq]

theorem H_two_comm (a b : ℕ) : H 2 a b = H 2 b a := by
  induction b with
  | zero => rw [H_two_zero, H_two_zero_mul]
  | succ b ih =>
    calc
      H 2 a (b + 1)
          = H 2 a (H 1 1 b) := by rw [H_one_one_add_eq]
      _ = H 1 (H 2 a 1) (H 2 a b) := H_two_left_distrib _ _ _
      _ = H 1 (H 2 1 a) (H 2 b a) := by rw [H_two_mul_one, H_two_one_mul, ih]
      _ = H 2 (H 1 1 b) a := (H_two_right_distrib a 1 b).symm
      _ = H 2 (b + 1) a := by rw [H_one_one_add_eq]

theorem H_two_assoc (a b c : ℕ) : H 2 (H 2 a b) c = H 2 a (H 2 b c) := by
  induction c with
  | zero => rw [H_two_zero, H_two_zero, H_two_zero]
  | succ c ih =>
    calc
      H 2 (H 2 a b) (c + 1)
          = H 2 (H 2 a b) (H 1 1 c) := by rw [H_one_one_add_eq]
      _ = H 1 (H 2 (H 2 a b) 1) (H 2 (H 2 a b) c) := H_two_left_distrib _ _ _
      _ = H 1 (H 2 a b) (H 2 a (H 2 b c)) := by rw [H_two_mul_one, ih]
      _ = H 2 a (H 1 b (H 2 b c)) := (H_two_left_distrib _ _ _).symm
      _ = H 2 a (H 1 (H 2 b 1) (H 2 b c)) := by rw [H_two_mul_one]
      _ = H 2 a (H 2 b (H 1 1 c)) := by rw [← H_two_left_distrib]
      _ = H 2 a (H 2 b (c + 1)) := by rw [H_one_one_add_eq]

/-- Non-instance `CommSemiring ℕ` whose addition is `H 1` and multiplication is `H 2`
(`prop:Hsemiring`). -/
@[instance_reducible]
def hSemiring : CommSemiring ℕ where
  add := H 1
  add_assoc := H_one_assoc
  zero := 0
  zero_add := H_one_zero_add
  add_zero := H_one_add_zero
  nsmul := fun n a ↦ H 2 n a
  nsmul_zero := H_two_zero_mul
  nsmul_succ n a := by
    change H 2 (n + 1) a = H 1 (H 2 n a) a
    rw [← H_one_succ_eq n, H_two_right_distrib, H_two_one_mul]
  add_comm := H_one_comm
  mul := H 2
  left_distrib a b c := H_two_left_distrib a b c
  right_distrib a b c := H_two_right_distrib c a b
  zero_mul := H_two_zero_mul
  mul_zero := H_two_mul_zero
  mul_assoc := H_two_assoc
  one := 1
  one_mul := H_two_one_mul
  mul_one := H_two_mul_one
  mul_comm := H_two_comm
  natCast := id
  natCast_zero := rfl
  natCast_succ n := (H_one_succ_eq n).symm
  npow := fun k a ↦ H 3 a k
  npow_zero a := H_ge_three_zero 0 a
  npow_succ k a := by
    change H 3 a (k + 1) = H 2 (H 3 a k) a
    rw [H_recursion, H_two_comm]

theorem hSemiring_add (a b : ℕ) : hSemiring.add a b = H 1 a b := by rfl

theorem hSemiring_mul (a b : ℕ) : hSemiring.mul a b = H 2 a b := by rfl

theorem hSemiring_zero : hSemiring.zero = 0 := by rfl

theorem hSemiring_one : hSemiring.one = 1 := by rfl

/-- Semiring isomorphism between `(ℕ, H 1, H 2)` and standard `ℕ`. -/
def hSemiring_equiv_nat :
    @RingEquiv ℕ ℕ hSemiring.toMul inferInstance hSemiring.toAdd inferInstance :=
  @RingEquiv.mk ℕ ℕ hSemiring.toMul inferInstance hSemiring.toAdd inferInstance
    (Equiv.refl ℕ) (fun a b ↦ H_two a b) (fun a b ↦ H_one a b)

theorem hSemiring_equiv_nat_toEquiv :
    @RingEquiv.toEquiv ℕ ℕ hSemiring.toMul inferInstance hSemiring.toAdd inferInstance
      hSemiring_equiv_nat = Equiv.refl ℕ := by
  rfl

theorem hSemiring_add_eq (a b : ℕ) : hSemiring.add a b = a + b :=
  H_one a b

theorem hSemiring_mul_eq (a b : ℕ) : hSemiring.mul a b = a * b :=
  H_two a b

theorem nat_hSemiring_eq : hSemiring = Nat.instCommSemiring := by
  apply CommSemiring.ext
  · funext a b
    exact H_one a b
  · funext a b
    exact H_two a b

end HSemiring

/-! ### Theorem `th:Fsemiring` inductive steps, `E`-isomorphism, and submonoid remark -/

section FSemiring

theorem F_closure {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {a b : ℕ}
    (ha : a ∈ natLevelSet w₀ n) (hb : b ∈ natLevelSet w₀ n) :
    F w₀ n a b ∈ natLevelSet w₀ n := by
  induction n generalizing a b with
  | zero =>
    rw [natLevelSet_zero]
    exact Set.mem_univ _
  | succ n ih =>
    rw [F_succ_step hw ha hb]
    exact E_mem_natLevelSet_succ (ih (L_mem_natLevelSet hw ha) (L_mem_natLevelSet hw hb))

theorem F_add_zero {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {a : ℕ}
    (ha : a ∈ natLevelSet w₀ n) : F w₀ n a ((E w₀)^[n] 0) = a := by
  induction n generalizing a with
  | zero =>
    rw [Function.iterate_zero_apply, F_zero, ← H_one, H_one_add_zero]
  | succ n ih =>
    have hz : (E w₀)^[n + 1] 0 ∈ natLevelSet w₀ (n + 1) := iterate_E_mem_natLevelSet w₀ (n + 1) 0
    rw [F_succ_step hw ha hz, Function.iterate_succ_apply', L_E hw,
      ih (L_mem_natLevelSet hw ha), E_L_eq_self_of_succ hw ha]

theorem F_add_comm {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {a b : ℕ}
    (ha : a ∈ natLevelSet w₀ n) (hb : b ∈ natLevelSet w₀ n) :
    F w₀ n a b = F w₀ n b a := by
  induction n generalizing a b with
  | zero =>
    rw [F_zero, F_zero, ← H_one a b, ← H_one b a, H_one_comm]
  | succ n ih =>
    rw [F_succ_step hw ha hb, F_succ_step hw hb ha,
      ih (L_mem_natLevelSet hw ha) (L_mem_natLevelSet hw hb)]

theorem F_zero_add {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {a : ℕ}
    (ha : a ∈ natLevelSet w₀ n) : F w₀ n ((E w₀)^[n] 0) a = a := by
  rw [F_add_comm hw n (iterate_E_mem_natLevelSet w₀ n 0) ha, F_add_zero hw n ha]

theorem F_add_assoc {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {a b c : ℕ}
    (ha : a ∈ natLevelSet w₀ n) (hb : b ∈ natLevelSet w₀ n) (hc : c ∈ natLevelSet w₀ n) :
    F w₀ n a (F w₀ n b c) = F w₀ n (F w₀ n a b) c := by
  induction n generalizing a b c with
  | zero =>
    simp only [F_zero, ← H_one]
    exact H_one_assoc a b c |>.symm
  | succ n ih =>
    have ha' := L_mem_natLevelSet hw ha
    have hb' := L_mem_natLevelSet hw hb
    have hc' := L_mem_natLevelSet hw hc
    have hbc : F w₀ (n + 1) b c ∈ natLevelSet w₀ (n + 1) := F_closure hw (n + 1) hb hc
    have hab : F w₀ (n + 1) a b ∈ natLevelSet w₀ (n + 1) := F_closure hw (n + 1) ha hb
    have hab' : E w₀ (F w₀ n (L w₀ a) (L w₀ b)) ∈ natLevelSet w₀ (n + 1) := by
      rw [← F_succ_step hw ha hb]
      exact hab
    calc
      F w₀ (n + 1) a (F w₀ (n + 1) b c)
          = E w₀ (F w₀ n (L w₀ a) (L w₀ (F w₀ (n + 1) b c))) := F_succ_step hw ha hbc
      _ = E w₀ (F w₀ n (L w₀ a) (L w₀ (E w₀ (F w₀ n (L w₀ b) (L w₀ c))))) := by
        rw [F_succ_step hw hb hc]
      _ = E w₀ (F w₀ n (L w₀ a) (F w₀ n (L w₀ b) (L w₀ c))) := by rw [L_E hw]
      _ = E w₀ (F w₀ n (F w₀ n (L w₀ a) (L w₀ b)) (L w₀ c)) := by rw [ih ha' hb' hc']
      _ = E w₀ (F w₀ n (L w₀ (E w₀ (F w₀ n (L w₀ a) (L w₀ b)))) (L w₀ c)) := by rw [L_E hw]
      _ = F w₀ (n + 1) (E w₀ (F w₀ n (L w₀ a) (L w₀ b))) c := (F_succ_step hw hab' hc).symm
      _ = F w₀ (n + 1) (F w₀ (n + 1) a b) c := by rw [← F_succ_step hw ha hb]

theorem F_succ_closure {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {a b : ℕ}
    (ha : a ∈ natLevelSet w₀ n) (hb : b ∈ natLevelSet w₀ n) :
    F w₀ (n + 1) a b ∈ natLevelSet w₀ n := by
  induction n generalizing a b with
  | zero =>
    rw [natLevelSet_zero]
    exact Set.mem_univ _
  | succ n ih =>
    rw [F_add_two]
    exact E_mem_natLevelSet_succ (ih (L_mem_natLevelSet hw ha) (L_mem_natLevelSet hw hb))

theorem F_mul_one {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {a : ℕ}
    (ha : a ∈ natLevelSet w₀ n) : F w₀ (n + 1) a ((E w₀)^[n] 1) = a := by
  induction n generalizing a with
  | zero =>
    rw [Function.iterate_zero_apply, F_one, ← H_two, H_two_mul_one]
  | succ n ih =>
    rw [F_add_two, Function.iterate_succ_apply', L_E hw, ih (L_mem_natLevelSet hw ha),
      E_L_eq_self_of_succ hw ha]

theorem F_mul_comm {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {a b : ℕ}
    (ha : a ∈ natLevelSet w₀ n) (hb : b ∈ natLevelSet w₀ n) :
    F w₀ (n + 1) a b = F w₀ (n + 1) b a := by
  induction n generalizing a b with
  | zero =>
    rw [F_one, F_one, ← H_two a b, ← H_two b a, H_two_comm]
  | succ n ih =>
    rw [F_add_two, F_add_two, ih (L_mem_natLevelSet hw ha) (L_mem_natLevelSet hw hb)]

theorem F_one_mul {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {a : ℕ}
    (ha : a ∈ natLevelSet w₀ n) : F w₀ (n + 1) ((E w₀)^[n] 1) a = a := by
  rw [F_mul_comm hw n (iterate_E_mem_natLevelSet w₀ n 1) ha, F_mul_one hw n ha]

theorem F_mul_zero {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {a : ℕ}
    (ha : a ∈ natLevelSet w₀ n) : F w₀ (n + 1) a ((E w₀)^[n] 0) = (E w₀)^[n] 0 := by
  induction n generalizing a with
  | zero =>
    rw [Function.iterate_zero_apply, F_one, ← H_two, H_two_mul_zero]
  | succ n ih =>
    rw [F_add_two, Function.iterate_succ_apply', L_E hw, ih (L_mem_natLevelSet hw ha)]

theorem F_zero_mul {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {a : ℕ}
    (ha : a ∈ natLevelSet w₀ n) : F w₀ (n + 1) ((E w₀)^[n] 0) a = (E w₀)^[n] 0 := by
  rw [F_mul_comm hw n (iterate_E_mem_natLevelSet w₀ n 0) ha, F_mul_zero hw n ha]

theorem F_left_distrib {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {a b c : ℕ}
    (ha : a ∈ natLevelSet w₀ n) (hb : b ∈ natLevelSet w₀ n) (hc : c ∈ natLevelSet w₀ n) :
    F w₀ (n + 1) a (F w₀ n b c) = F w₀ n (F w₀ (n + 1) a b) (F w₀ (n + 1) a c) := by
  induction n generalizing a b c with
  | zero =>
    rw [F_zero, F_one, F_one, F_one, F_zero, ← H_one, ← H_two, ← H_two, ← H_two, ← H_one]
    exact H_two_left_distrib a b c
  | succ n ih =>
    have ha' := L_mem_natLevelSet hw ha
    have hb' := L_mem_natLevelSet hw hb
    have hc' := L_mem_natLevelSet hw hc
    have hbc : F w₀ (n + 1) b c ∈ natLevelSet w₀ (n + 1) := F_closure hw (n + 1) hb hc
    have hab : F w₀ (n + 2) a b ∈ natLevelSet w₀ (n + 1) := F_succ_closure hw (n + 1) ha hb
    have hac : F w₀ (n + 2) a c ∈ natLevelSet w₀ (n + 1) := F_succ_closure hw (n + 1) ha hc
    calc
      F w₀ (n + 2) a (F w₀ (n + 1) b c)
          = E w₀ (F w₀ (n + 1) (L w₀ a) (L w₀ (F w₀ (n + 1) b c))) := F_add_two _ _ _ _
      _ = E w₀ (F w₀ (n + 1) (L w₀ a) (L w₀ (E w₀ (F w₀ n (L w₀ b) (L w₀ c))))) := by
        rw [F_succ_step hw hb hc]
      _ = E w₀ (F w₀ (n + 1) (L w₀ a) (F w₀ n (L w₀ b) (L w₀ c))) := by rw [L_E hw]
      _ = E w₀ (F w₀ n (F w₀ (n + 1) (L w₀ a) (L w₀ b))
          (F w₀ (n + 1) (L w₀ a) (L w₀ c))) := by rw [ih ha' hb' hc']
      _ = E w₀ (F w₀ n (L w₀ (F w₀ (n + 2) a b)) (L w₀ (F w₀ (n + 2) a c))) := by
        rw [F_add_two, L_E hw, F_add_two, L_E hw]
      _ = F w₀ (n + 1) (F w₀ (n + 2) a b) (F w₀ (n + 2) a c) :=
        (F_succ_step hw hab hac).symm

theorem F_right_distrib {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {a b c : ℕ}
    (ha : a ∈ natLevelSet w₀ n) (hb : b ∈ natLevelSet w₀ n) (hc : c ∈ natLevelSet w₀ n) :
    F w₀ (n + 1) (F w₀ n b c) a = F w₀ n (F w₀ (n + 1) b a) (F w₀ (n + 1) c a) := by
  rw [F_mul_comm hw n (F_closure hw n hb hc) ha, F_left_distrib hw n ha hb hc,
    F_mul_comm hw n ha hb, F_mul_comm hw n ha hc]

theorem F_mul_assoc {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {a b c : ℕ}
    (ha : a ∈ natLevelSet w₀ n) (hb : b ∈ natLevelSet w₀ n) (hc : c ∈ natLevelSet w₀ n) :
    F w₀ (n + 1) a (F w₀ (n + 1) b c) = F w₀ (n + 1) (F w₀ (n + 1) a b) c := by
  induction n generalizing a b c with
  | zero =>
    rw [F_one, F_one, F_one, F_one, ← H_two, ← H_two, ← H_two, ← H_two]
    exact (H_two_assoc a b c).symm
  | succ n ih =>
    have ha' := L_mem_natLevelSet hw ha
    have hb' := L_mem_natLevelSet hw hb
    have hc' := L_mem_natLevelSet hw hc
    calc
      F w₀ (n + 2) a (F w₀ (n + 2) b c)
          = E w₀ (F w₀ (n + 1) (L w₀ a) (L w₀ (E w₀ (F w₀ (n + 1) (L w₀ b) (L w₀ c))))) := by
        rw [F_add_two, F_add_two]
      _ = E w₀ (F w₀ (n + 1) (L w₀ a) (F w₀ (n + 1) (L w₀ b) (L w₀ c))) := by rw [L_E hw]
      _ = E w₀ (F w₀ (n + 1) (F w₀ (n + 1) (L w₀ a) (L w₀ b)) (L w₀ c)) := by
        rw [ih ha' hb' hc']
      _ = E w₀ (F w₀ (n + 1) (L w₀ (E w₀ (F w₀ (n + 1) (L w₀ a) (L w₀ b)))) (L w₀ c)) := by
        rw [L_E hw]
      _ = F w₀ (n + 2) (F w₀ (n + 2) a b) c := by rw [← F_add_two, ← F_add_two]

/-- Level-stepping semiring isomorphism `NatLevel w₀ n ≃+* NatLevel w₀ (n + 1)` generated by
`E w₀` (`th:Fsemiring` Remark). -/
def natLevelStepRingEquiv (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    NatLevel w₀ n ≃+* NatLevel w₀ (n + 1) where
  toFun := NatLevel.stepE
  invFun := NatLevel.stepL Fact.out
  left_inv := NatLevel.stepL_stepE Fact.out
  right_inv := NatLevel.stepE_stepL Fact.out
  map_mul' a b := by
    ext
    rw [NatLevel.stepE_val, NatLevel.mul_val, NatLevel.mul_val, NatLevel.stepE_val,
      NatLevel.stepE_val, F_add_two, L_E Fact.out, L_E Fact.out]
  map_add' a b := by
    ext
    rw [NatLevel.stepE_val, NatLevel.add_val, NatLevel.add_val, NatLevel.stepE_val,
      NatLevel.stepE_val, F_succ_E Fact.out n a.mem b.mem]

@[simp]
theorem natLevelStepRingEquiv_apply (w₀ n : ℕ) [Fact (2 ≤ w₀)] (a : NatLevel w₀ n) :
    natLevelStepRingEquiv w₀ n a = NatLevel.stepE a := by rfl

@[simp]
theorem natLevelStepRingEquiv_symm_apply (w₀ n : ℕ) [Fact (2 ≤ w₀)]
    (a : NatLevel w₀ (n + 1)) :
    (natLevelStepRingEquiv w₀ n).symm a = NatLevel.stepL Fact.out a := by rfl

theorem natLevelRingEquiv_succ (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    natLevelRingEquiv w₀ (n + 1) =
      (natLevelRingEquiv w₀ n).trans (natLevelStepRingEquiv w₀ n) := by
  ext k
  rw [RingEquiv.trans_apply, natLevelRingEquiv_apply, natLevelRingEquiv_apply,
    natLevelStepRingEquiv_apply, NatLevel.stepE_toNatLevel]

/-- Submonoid `(NatLevel w₀ (n + 1), F_{n+1}) ≤ (NatLevel w₀ n, F_{n+1})`. -/
def natLevelAddSubmonoid (w₀ n : ℕ) [Fact (2 ≤ w₀)] : Submonoid (NatLevel w₀ n) where
  carrier := {a : NatLevel w₀ n | a.val ∈ natLevelSet w₀ (n + 1)}
  one_mem' := by
    change (1 : NatLevel w₀ n).val ∈ natLevelSet w₀ (n + 1)
    have h0 : (E w₀)^[n] 1 = (E w₀)^[n + 1] 0 := by
      rw [Function.iterate_succ_apply]
      simp [E_eq_pow]
    rw [NatLevel.one_val, h0]
    exact iterate_E_mem_natLevelSet w₀ (n + 1) 0
  mul_mem' {a b} ha hb := by
    change (a * b).val ∈ natLevelSet w₀ (n + 1)
    rw [NatLevel.mul_val]
    exact F_closure Fact.out (n + 1) ha hb

theorem mem_natLevelAddSubmonoid (w₀ n : ℕ) [Fact (2 ≤ w₀)] (a : NatLevel w₀ n) :
    a ∈ natLevelAddSubmonoid w₀ n ↔ a.val ∈ natLevelSet w₀ (n + 1) := by rfl

/-- Predecessor-indexed submonoid `(NatLevel w₀ n, F_n) ≤ (NatLevel w₀ (n - 1), F_n)` for
`1 ≤ n` (`1-semirings.tex` Remark L373–375). -/
def natLevelPredSubmonoid (w₀ : ℕ) {n : ℕ} (hn : 1 ≤ n) [Fact (2 ≤ w₀)] :
    Submonoid (NatLevel w₀ (n - 1)) where
  carrier := {a : NatLevel w₀ (n - 1) | a.val ∈ natLevelSet w₀ n}
  one_mem' := by
    change (1 : NatLevel w₀ (n - 1)).val ∈ natLevelSet w₀ n
    have h0 : (E w₀)^[n - 1] 1 = (E w₀)^[(n - 1) + 1] 0 := by
      rw [Function.iterate_succ_apply]
      simp [E_eq_pow]
    rw [NatLevel.one_val, h0, Nat.sub_add_cancel hn]
    exact iterate_E_mem_natLevelSet w₀ n 0
  mul_mem' {a b} ha hb := by
    change (a * b).val ∈ natLevelSet w₀ n
    rw [NatLevel.mul_val, Nat.sub_add_cancel hn]
    exact F_closure Fact.out n ha hb

theorem mem_natLevelPredSubmonoid (w₀ : ℕ) {n : ℕ} (hn : 1 ≤ n) [Fact (2 ≤ w₀)]
    (a : NatLevel w₀ (n - 1)) :
    a ∈ natLevelPredSubmonoid w₀ hn ↔ a.val ∈ natLevelSet w₀ n := by rfl

/-- Injective `MonoidHom` embedding `(NatLevel w₀ (n + 1), +)` into `(NatLevel w₀ n, *)` via
`NatLevel.castPred`. -/
def natLevelCastPredMonoidHom (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    Multiplicative (NatLevel w₀ (n + 1)) →* NatLevel w₀ n where
  toFun a := NatLevel.castPred (Multiplicative.toAdd a)
  map_one' := by
    ext
    rw [NatLevel.castPred_val, toAdd_one, NatLevel.zero_val, NatLevel.one_val,
      Function.iterate_succ_apply]
    simp
  map_mul' a b := by
    ext
    rw [NatLevel.castPred_val, NatLevel.mul_val, toAdd_mul, NatLevel.add_val,
      NatLevel.castPred_val, NatLevel.castPred_val]

@[simp]
theorem natLevelCastPredMonoidHom_apply (w₀ n : ℕ) [Fact (2 ≤ w₀)]
    (a : Multiplicative (NatLevel w₀ (n + 1))) :
    natLevelCastPredMonoidHom w₀ n a = NatLevel.castPred (Multiplicative.toAdd a) := by rfl

theorem natLevelCastPredMonoidHom_injective (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    Function.Injective (natLevelCastPredMonoidHom w₀ n) := by
  intro a b h
  exact Multiplicative.toAdd.injective (NatLevel.castPred_injective h)

theorem natLevelCastPredMonoidHom_range (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    Set.range (natLevelCastPredMonoidHom w₀ n) =
      (natLevelAddSubmonoid w₀ n : Set (NatLevel w₀ n)) := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    change (natLevelCastPredMonoidHom w₀ n x).val ∈ natLevelSet w₀ (n + 1)
    rw [natLevelCastPredMonoidHom_apply, NatLevel.castPred_val]
    exact (Multiplicative.toAdd x).mem
  · intro ha
    refine ⟨Multiplicative.ofAdd ⟨a.val, ha⟩, ?_⟩
    ext
    simp

/-- `AddMonoidHom` counterpart of `natLevelCastPredMonoidHom` into `Additive (NatLevel w₀ n)`. -/
def natLevelCastPredAddMonoidHom (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    NatLevel w₀ (n + 1) →+ Additive (NatLevel w₀ n) where
  toFun a := Additive.ofMul (NatLevel.castPred a)
  map_zero' := by
    apply Additive.toMul.injective
    ext
    rw [toMul_ofMul, toMul_zero, NatLevel.castPred_val, NatLevel.zero_val, NatLevel.one_val,
      Function.iterate_succ_apply]
    simp
  map_add' a b := by
    apply Additive.toMul.injective
    ext
    rw [toMul_ofMul, toMul_add, toMul_ofMul, toMul_ofMul, NatLevel.castPred_val, NatLevel.mul_val,
      NatLevel.add_val, NatLevel.castPred_val, NatLevel.castPred_val]

theorem natLevelCastPredAddMonoidHom_injective (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    Function.Injective (natLevelCastPredAddMonoidHom w₀ n) := by
  intro a b h
  exact NatLevel.castPred_injective (Additive.ofMul.injective h)

end FSemiring

/-! ### Level ordering `ltLevel`, `prop:mono`, `prop:monday`, and `eq:tetration` -/

section LevelOrder

/-- Strict level ordering `a <^n b` in `(natLevelSet w₀ n, F w₀ n)`. -/
def ltLevel (w₀ n a b : ℕ) : Prop :=
  ∃ c ∈ natLevelSet w₀ n, c ≠ (E w₀)^[n] 0 ∧ F w₀ n a c = b

theorem ltLevel_def (w₀ n a b : ℕ) :
    ltLevel w₀ n a b ↔ ∃ c ∈ natLevelSet w₀ n, c ≠ (E w₀)^[n] 0 ∧ F w₀ n a c = b := by
  rfl

theorem ltLevel_iff_lt {w₀ : ℕ} (hw : 2 ≤ w₀) {n a b : ℕ}
    (ha : a ∈ natLevelSet w₀ n) (hb : b ∈ natLevelSet w₀ n) :
    ltLevel w₀ n a b ↔ a < b := by
  rcases mem_natLevelSet_iff.mp ha with ⟨x, rfl⟩
  rcases mem_natLevelSet_iff.mp hb with ⟨y, rfl⟩
  constructor
  · rintro ⟨c, hc, hc0, hF⟩
    rcases mem_natLevelSet_iff.mp hc with ⟨z, rfl⟩
    have hz : z ≠ 0 := fun h ↦ hc0 (by rw [h])
    rw [F_iterate_E hw n x z] at hF
    have hxy : x + z = y := iterate_E_injective hw n hF
    have hlt : x < y := by omega
    exact iterate_E_strictMono hw n hlt
  · intro hab
    have hlt : x < y := (iterate_E_strictMono hw n).lt_iff_lt.mp hab
    refine ⟨(E w₀)^[n] (y - x), iterate_E_mem_natLevelSet w₀ n (y - x), ?_, ?_⟩
    · intro h0
      have : y - x = 0 := iterate_E_injective hw n h0
      omega
    · rw [F_iterate_E hw n x (y - x), Nat.add_sub_cancel' hlt.le]

theorem NatLevel.lt_iff_ltLevel {w₀ : ℕ} [Fact (2 ≤ w₀)] {n : ℕ} (a b : NatLevel w₀ n) :
    a < b ↔ ltLevel w₀ n a.val b.val := by
  rw [NatLevel.lt_iff, ltLevel_iff_lt Fact.out a.mem b.mem]

theorem prop_mono {w₀ : ℕ} (hw : 2 ≤ w₀) {n a b : ℕ}
    (ha : a ∈ natLevelSet w₀ n) (hb : b ∈ natLevelSet w₀ n) :
    ltLevel w₀ n a b ↔ ltLevel w₀ n (E w₀ a) (E w₀ b) := by
  have ha' : E w₀ a ∈ natLevelSet w₀ n := natLevelSet_succ_subset w₀ n (E_mem_natLevelSet_succ ha)
  have hb' : E w₀ b ∈ natLevelSet w₀ n := natLevelSet_succ_subset w₀ n (E_mem_natLevelSet_succ hb)
  rw [ltLevel_iff_lt hw ha hb, ltLevel_iff_lt hw ha' hb']
  exact (E_strictMono hw).lt_iff_lt.symm

theorem ltLevel_succ_iff_ltLevel_L {w₀ : ℕ} (hw : 2 ≤ w₀) {n a b : ℕ}
    (ha : a ∈ natLevelSet w₀ (n + 1)) (hb : b ∈ natLevelSet w₀ (n + 1)) :
    ltLevel w₀ (n + 1) a b ↔ ltLevel w₀ n (L w₀ a) (L w₀ b) := by
  constructor
  · rintro ⟨c, hc, hc0, hF⟩
    refine ⟨L w₀ c, L_mem_natLevelSet hw hc, ?_, ?_⟩
    · intro hL0
      apply hc0
      rw [← E_L_eq_self_of_succ hw hc, hL0, ← Function.iterate_succ_apply' (E w₀) n 0]
    · apply E_injective hw
      rw [← F_succ_step hw ha hc, hF, E_L_eq_self_of_succ hw hb]
  · rintro ⟨c', hc', hc'0, hF⟩
    refine ⟨E w₀ c', E_mem_natLevelSet_succ hc', ?_, ?_⟩
    · intro hE0
      apply hc'0
      rw [Function.iterate_succ_apply'] at hE0
      exact E_injective hw hE0
    · rw [F_succ_step hw ha (E_mem_natLevelSet_succ hc'), L_E hw, hF, E_L_eq_self_of_succ hw hb]

theorem prop_monday_succ {w₀ : ℕ} (hw : 2 ≤ w₀) {n a b : ℕ}
    (ha : a ∈ natLevelSet w₀ (n + 1)) (hb : b ∈ natLevelSet w₀ (n + 1)) :
    ltLevel w₀ n a b ↔ ltLevel w₀ (n + 1) a b := by
  have hLa : L w₀ a ∈ natLevelSet w₀ n := L_mem_natLevelSet hw ha
  have hLb : L w₀ b ∈ natLevelSet w₀ n := L_mem_natLevelSet hw hb
  rw [ltLevel_succ_iff_ltLevel_L hw ha hb, prop_mono hw hLa hLb,
    E_L_eq_self_of_succ hw ha, E_L_eq_self_of_succ hw hb]

theorem prop_monday {w₀ : ℕ} (hw : 2 ≤ w₀) {n a b : ℕ} (hn : 1 ≤ n)
    (ha : a ∈ natLevelSet w₀ n) (hb : b ∈ natLevelSet w₀ n) :
    ltLevel w₀ (n - 1) a b ↔ ltLevel w₀ n a b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact prop_monday_succ hw ha hb

theorem iterate_E_zero_zero (w₀ : ℕ) : (E w₀)^[0] 0 = 0 := by rfl

theorem iterate_E_one_zero (w₀ : ℕ) : (E w₀)^[1] 0 = 1 := by simp

theorem iterate_E_two_zero (w₀ : ℕ) : (E w₀)^[2] 0 = w₀ := by
  simp [Function.iterate_succ_apply']

theorem eq_tetration (w₀ n : ℕ) : (E w₀)^[n + 1] 0 = H 4 w₀ n := by
  induction n with
  | zero =>
    rw [iterate_E_one_zero]
    exact (H_ge_three_zero 1 w₀).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, E_def, H_recursion 3 w₀ n]

theorem natLevel_zero_val_eq_tetration (w₀ n : ℕ) :
    ((0 : NatLevel w₀ (n + 1)).val) = H 4 w₀ n := by
  rw [NatLevel.zero_val, eq_tetration]

theorem natLevel_one_val_eq_tetration (w₀ n : ℕ) :
    ((1 : NatLevel w₀ n).val) = H 4 w₀ n := by
  rw [natLevel_one_eq_next_zero, natLevel_zero_val_eq_tetration]

/-- Tetration `H_4(w₀, h)` extended to height `h = -1` (`H_4(w₀, -1) = 0`, `eq:tetration`). -/
def tetrationInt (w₀ : ℕ) (h : ℤ) : ℕ :=
  if h < 0 then 0 else H 4 w₀ h.toNat

@[simp]
theorem tetrationInt_neg_one (w₀ : ℕ) : tetrationInt w₀ (-1) = 0 := by
  simp [tetrationInt]

@[simp]
theorem tetrationInt_natCast (w₀ n : ℕ) : tetrationInt w₀ (n : ℤ) = H 4 w₀ n := by
  simp [tetrationInt]

theorem iterate_E_zero_eq_tetrationInt (w₀ n : ℕ) :
    (E w₀)^[n] 0 = tetrationInt w₀ ((n : ℤ) - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
    rw [hsub, tetrationInt_natCast, eq_tetration]

end LevelOrder

/-! ### Right conjugation `Ad_f`, hyperoperation transfer, and exponential sequences -/

section Adjoint

/-- Right conjugation `Ad_f(op)(a, b) = f (op (f⁻¹ a) (f⁻¹ b))` on `α`. -/
noncomputable def adConj {α : Type*} [Nonempty α] (f : α → α) (op : α → α → α) (a b : α) : α :=
  f (op (Function.invFun f a) (Function.invFun f b))

theorem adConj_def {α : Type*} [Nonempty α] (f : α → α) (op : α → α → α) (a b : α) :
    adConj f op a b = f (op (Function.invFun f a) (Function.invFun f b)) := by
  rfl

@[simp]
theorem adConj_apply {α : Type*} [Nonempty α] {f : α → α} (hf : Function.Injective f)
    (op : α → α → α) (x y : α) : adConj f op (f x) (f y) = f (op x y) := by
  rw [adConj_def, Function.leftInverse_invFun hf x, Function.leftInverse_invFun hf y]

theorem adConj_mem_range {α : Type*} [Nonempty α] (f : α → α) (op : α → α → α) (a b : α) :
    adConj f op a b ∈ Set.range f :=
  ⟨op (Function.invFun f a) (Function.invFun f b), rfl⟩

/-- Conjugated successor `Ad_f(S)(a) = f (f⁻¹ a + 1)` on `ℕ`. -/
noncomputable def adSucc (f : ℕ → ℕ) (a : ℕ) : ℕ :=
  f (Function.invFun f a + 1)

theorem adSucc_def (f : ℕ → ℕ) (a : ℕ) :
    adSucc f a = f (Function.invFun f a + 1) := by rfl

@[simp]
theorem adSucc_apply {f : ℕ → ℕ} (hf : Function.Injective f) (x : ℕ) :
    adSucc f (f x) = f (x + 1) := by
  rw [adSucc_def, Function.leftInverse_invFun hf x]

theorem adConj_H_zero {f : ℕ → ℕ} (hf : Function.Injective f) (a : ℕ) {b : ℕ}
    (hb : b ∈ Set.range f) : adConj f (H 0) a b = adSucc f b := by
  rcases hb with ⟨y, rfl⟩
  rw [adConj_def, H_zero, Function.leftInverse_invFun hf y, adSucc_apply hf]

theorem adConj_H_one_zero {f : ℕ → ℕ} (hf : Function.Injective f) {a : ℕ}
    (ha : a ∈ Set.range f) : adConj f (H 1) a (f 0) = a := by
  rcases ha with ⟨x, rfl⟩
  rw [adConj_apply hf, H_one_zero]

theorem adConj_H_two_zero {f : ℕ → ℕ} (hf : Function.Injective f) {a : ℕ}
    (ha : a ∈ Set.range f) : adConj f (H 2) a (f 0) = f 0 := by
  rcases ha with ⟨x, rfl⟩
  rw [adConj_apply hf, H_two_zero]

theorem adConj_H_ge_three_zero {f : ℕ → ℕ} (hf : Function.Injective f) (m : ℕ) {a : ℕ}
    (ha : a ∈ Set.range f) : adConj f (H (m + 3)) a (f 0) = f 1 := by
  rcases ha with ⟨x, rfl⟩
  rw [adConj_apply hf, H_ge_three_zero]

theorem adConj_H_recursion {f : ℕ → ℕ} (hf : Function.Injective f) (m : ℕ) {a b : ℕ}
    (ha : a ∈ Set.range f) (hb : b ∈ Set.range f) :
    adConj f (H (m + 1)) a (adSucc f b) = adConj f (H m) a (adConj f (H (m + 1)) a b) := by
  rcases ha with ⟨x, rfl⟩
  rcases hb with ⟨y, rfl⟩
  rw [adSucc_apply hf, adConj_apply hf, H_recursion, adConj_apply hf, adConj_apply hf]

theorem adConj_H_eq_of_rec {f : ℕ → ℕ} (hf : Function.Injective f) (G : ℕ → ℕ → ℕ → ℕ)
    (h0 : ∀ a, ∀ b ∈ Set.range f, G 0 a b = adSucc f b)
    (h1 : ∀ a ∈ Set.range f, G 1 a (f 0) = a)
    (h2 : ∀ a ∈ Set.range f, G 2 a (f 0) = f 0)
    (h3 : ∀ m, ∀ a ∈ Set.range f, G (m + 3) a (f 0) = f 1)
    (hrec : ∀ m, ∀ a ∈ Set.range f, ∀ b ∈ Set.range f,
      G (m + 1) a (adSucc f b) = G m a (G (m + 1) a b))
    (m : ℕ) {a b : ℕ} (ha : a ∈ Set.range f) (hb : b ∈ Set.range f) :
    G m a b = adConj f (H m) a b := by
  rcases ha with ⟨x, rfl⟩
  rcases hb with ⟨y, rfl⟩
  induction m generalizing x y with
  | zero =>
    rw [h0 _ _ ⟨y, rfl⟩, adConj_H_zero hf _ ⟨y, rfl⟩]
  | succ m ihm =>
    induction y with
    | zero =>
      cases m with
      | zero => rw [h1 _ ⟨x, rfl⟩, adConj_H_one_zero hf ⟨x, rfl⟩]
      | succ m =>
        cases m with
        | zero => rw [h2 _ ⟨x, rfl⟩, adConj_H_two_zero hf ⟨x, rfl⟩]
        | succ m => rw [h3 m _ ⟨x, rfl⟩, adConj_H_ge_three_zero hf m ⟨x, rfl⟩]
    | succ y ihy =>
      rw [← adSucc_apply hf y, hrec m _ ⟨x, rfl⟩ _ ⟨y, rfl⟩, ihy, adConj_apply hf,
        ihm x (H (m + 1) x y), adConj_apply hf, adConj_H_recursion hf m ⟨x, rfl⟩ ⟨y, rfl⟩,
        adConj_apply hf, adConj_apply hf]

private noncomputable def invRange {α : Type*} [Nonempty α] (f : α → α) (a : Set.range f) : α :=
  Function.invFun f a.1

private theorem invRange_mk_apply {α : Type*} [Nonempty α] {f : α → α}
    (hf : Function.Injective f) (x : α) :
    invRange f ⟨f x, x, rfl⟩ = x :=
  Function.leftInverse_invFun hf x

private theorem invRange_injective {α : Type*} [Nonempty α] {f : α → α}
    (hf : Function.Injective f) : Function.Injective (invRange f) := by
  intro a b hab
  rcases a with ⟨_, x, rfl⟩
  rcases b with ⟨_, y, rfl⟩
  rw [invRange_mk_apply hf, invRange_mk_apply hf] at hab
  subst hab
  rfl

/-- Conjugated `AddCommMonoid` structure on `Set.range f` with addition `adConj f (· + ·)`. -/
@[instance_reducible]
noncomputable def adConjAddCommMonoid {α : Type*} [AddCommMonoid α] {f : α → α}
    (hf : Function.Injective f) : AddCommMonoid (Set.range f) := by
  let zero : Zero (Set.range f) := ⟨⟨f 0, 0, rfl⟩⟩
  let add : Add (Set.range f) :=
    ⟨fun a b ↦ ⟨adConj f (· + ·) a.1 b.1, adConj_mem_range f (· + ·) a.1 b.1⟩⟩
  let nsmul : SMul ℕ (Set.range f) := ⟨fun n a ↦ ⟨f (n • invRange f a), _, rfl⟩⟩
  refine Function.Injective.addCommMonoid (invRange f) (invRange_injective hf) ?_ ?_ ?_
  · exact invRange_mk_apply hf 0
  · intro a b
    rcases a with ⟨_, x, rfl⟩
    rcases b with ⟨_, y, rfl⟩
    change invRange f ⟨adConj f (· + ·) (f x) (f y), _⟩ =
      invRange f ⟨f x, x, rfl⟩ + invRange f ⟨f y, y, rfl⟩
    simp only [adConj_apply hf, invRange_mk_apply hf]
  · intro a n
    rcases a with ⟨_, x, rfl⟩
    change invRange f ⟨f (n • invRange f ⟨f x, x, rfl⟩), _⟩ = n • invRange f ⟨f x, x, rfl⟩
    simp only [invRange_mk_apply hf]

theorem adConjAddCommMonoid_add {α : Type*} [AddCommMonoid α] {f : α → α}
    (hf : Function.Injective f) (a b : Set.range f) :
    ((adConjAddCommMonoid hf).add a b).1 = adConj f (· + ·) a.1 b.1 := by rfl

theorem adConjAddCommMonoid_zero {α : Type*} [AddCommMonoid α] {f : α → α}
    (hf : Function.Injective f) : ((adConjAddCommMonoid hf).zero).1 = f 0 := by rfl

/-- Canonical `AddEquiv` from `α` to `(Set.range f, adConj f (+))`. -/
noncomputable def adConjAddEquiv {α : Type*} [AddCommMonoid α] {f : α → α}
    (hf : Function.Injective f) :
    let _ := adConjAddCommMonoid hf
    α ≃+ Set.range f := by
  let _ := adConjAddCommMonoid hf
  exact
    { toEquiv := Equiv.ofInjective f hf
      map_add' x y := by
        ext
        change f (x + y) = adConj f (· + ·) (f x) (f y)
        exact (adConj_apply hf (· + ·) x y).symm }

/-- Conjugated `CommSemiring` structure on `Set.range f` with `adConj f (+)` and
`adConj f (*)`. -/
@[instance_reducible]
noncomputable def adConjCommSemiring {α : Type*} [CommSemiring α] {f : α → α}
    (hf : Function.Injective f) : CommSemiring (Set.range f) := by
  let zero : Zero (Set.range f) := ⟨⟨f 0, 0, rfl⟩⟩
  let one : One (Set.range f) := ⟨⟨f 1, 1, rfl⟩⟩
  let add : Add (Set.range f) :=
    ⟨fun a b ↦ ⟨adConj f (· + ·) a.1 b.1, adConj_mem_range f (· + ·) a.1 b.1⟩⟩
  let mul : Mul (Set.range f) :=
    ⟨fun a b ↦ ⟨adConj f (· * ·) a.1 b.1, adConj_mem_range f (· * ·) a.1 b.1⟩⟩
  let nsmul : SMul ℕ (Set.range f) := ⟨fun n a ↦ ⟨f (n • invRange f a), _, rfl⟩⟩
  let npow : Pow (Set.range f) ℕ := ⟨fun a n ↦ ⟨f ((invRange f a) ^ n), _, rfl⟩⟩
  let natCast : NatCast (Set.range f) := ⟨fun n ↦ ⟨f (n : α), _, rfl⟩⟩
  refine Function.Injective.commSemiring (invRange f) (invRange_injective hf)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact invRange_mk_apply hf 0
  · exact invRange_mk_apply hf 1
  · intro a b
    rcases a with ⟨_, x, rfl⟩
    rcases b with ⟨_, y, rfl⟩
    change invRange f ⟨adConj f (· + ·) (f x) (f y), _⟩ =
      invRange f ⟨f x, x, rfl⟩ + invRange f ⟨f y, y, rfl⟩
    simp only [adConj_apply hf, invRange_mk_apply hf]
  · intro a b
    rcases a with ⟨_, x, rfl⟩
    rcases b with ⟨_, y, rfl⟩
    change invRange f ⟨adConj f (· * ·) (f x) (f y), _⟩ =
      invRange f ⟨f x, x, rfl⟩ * invRange f ⟨f y, y, rfl⟩
    simp only [adConj_apply hf, invRange_mk_apply hf]
  · intro n a
    rcases a with ⟨_, x, rfl⟩
    change invRange f ⟨f (n • invRange f ⟨f x, x, rfl⟩), _⟩ = n • invRange f ⟨f x, x, rfl⟩
    simp only [invRange_mk_apply hf]
  · intro a n
    rcases a with ⟨_, x, rfl⟩
    change invRange f ⟨f ((invRange f ⟨f x, x, rfl⟩) ^ n), _⟩ =
      (invRange f ⟨f x, x, rfl⟩) ^ n
    simp only [invRange_mk_apply hf]
  · intro n
    exact invRange_mk_apply hf (n : α)

theorem adConjCommSemiring_add {α : Type*} [CommSemiring α] {f : α → α}
    (hf : Function.Injective f) (a b : Set.range f) :
    ((adConjCommSemiring hf).add a b).1 = adConj f (· + ·) a.1 b.1 := by rfl

theorem adConjCommSemiring_mul {α : Type*} [CommSemiring α] {f : α → α}
    (hf : Function.Injective f) (a b : Set.range f) :
    ((adConjCommSemiring hf).mul a b).1 = adConj f (· * ·) a.1 b.1 := by rfl

theorem adConjCommSemiring_zero {α : Type*} [CommSemiring α] {f : α → α}
    (hf : Function.Injective f) : ((adConjCommSemiring hf).zero).1 = f 0 := by rfl

theorem adConjCommSemiring_one {α : Type*} [CommSemiring α] {f : α → α}
    (hf : Function.Injective f) : ((adConjCommSemiring hf).one).1 = f 1 := by rfl

/-- Semiring isomorphism `α ≃+* Set.range (f^[n])` induced by `f^[n]`. -/
noncomputable def adConjIterRingEquiv {α : Type*} [CommSemiring α] {f : α → α}
    (hf : Function.Injective f) (n : ℕ) :
    let _ := adConjCommSemiring (hf.iterate n)
    α ≃+* Set.range (f^[n]) := by
  let _ := adConjCommSemiring (hf.iterate n)
  exact
    { toEquiv := Equiv.ofInjective (f^[n]) (hf.iterate n)
      map_mul' x y := by
        ext
        exact (adConj_apply (hf.iterate n) (· * ·) x y).symm
      map_add' x y := by
        ext
        exact (adConj_apply (hf.iterate n) (· + ·) x y).symm }

/-- Semiring isomorphism `Set.range (f^[n]) ≃+* Set.range (f^[n + 1])` generated by `f`. -/
noncomputable def adConjStepRingEquiv {α : Type*} [CommSemiring α] {f : α → α}
    (hf : Function.Injective f) (n : ℕ) :
    let _ := adConjCommSemiring (hf.iterate n)
    let _ := adConjCommSemiring (hf.iterate (n + 1))
    Set.range (f^[n]) ≃+* Set.range (f^[n + 1]) := by
  let _ := adConjCommSemiring (hf.iterate n)
  let _ := adConjCommSemiring (hf.iterate (n + 1))
  exact (adConjIterRingEquiv hf n).symm.trans (adConjIterRingEquiv hf (n + 1))

theorem adConjStepRingEquiv_apply {α : Type*} [CommSemiring α] {f : α → α}
    (hf : Function.Injective f) (n : ℕ) (a : Set.range (f^[n])) :
    let _ := adConjCommSemiring (hf.iterate n)
    let _ := adConjCommSemiring (hf.iterate (n + 1))
    (adConjStepRingEquiv hf n a).1 = f a.1 := by
  let _ := adConjCommSemiring (hf.iterate n)
  let _ := adConjCommSemiring (hf.iterate (n + 1))
  rcases a with ⟨_, x, rfl⟩
  have h1 : (adConjIterRingEquiv hf n).symm ⟨f^[n] x, x, rfl⟩ = x :=
    (adConjIterRingEquiv hf n).symm_apply_apply x
  change ((adConjIterRingEquiv hf (n + 1))
    ((adConjIterRingEquiv hf n).symm ⟨f^[n] x, x, rfl⟩)).1 = f (f^[n] x)
  rw [h1]
  exact Function.iterate_succ_apply' f n x

theorem range_iterate_E_eq_natLevelSet (w₀ n : ℕ) :
    Set.range ((E w₀)^[n]) = natLevelSet w₀ n := by
  ext a
  exact mem_natLevelSet_iff.symm

theorem adConj_E_add {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {a b : ℕ}
    (ha : a ∈ natLevelSet w₀ n) (hb : b ∈ natLevelSet w₀ n) :
    adConj ((E w₀)^[n]) (· + ·) a b = F w₀ n a b := by
  rcases mem_natLevelSet_iff.mp ha with ⟨x, rfl⟩
  rcases mem_natLevelSet_iff.mp hb with ⟨y, rfl⟩
  rw [adConj_apply (iterate_E_injective hw n), F_iterate_E hw n x y]

theorem adConj_E_mul {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {a b : ℕ}
    (ha : a ∈ natLevelSet w₀ n) (hb : b ∈ natLevelSet w₀ n) :
    adConj ((E w₀)^[n]) (· * ·) a b = F w₀ (n + 1) a b := by
  rcases mem_natLevelSet_iff.mp ha with ⟨x, rfl⟩
  rcases mem_natLevelSet_iff.mp hb with ⟨y, rfl⟩
  rw [adConj_apply (iterate_E_injective hw n), F_succ_iterate_E hw n x y]

/-- Exponential sequence condition (`1-semirings.tex` L446–449, Fig. 1b): adjacent conjugated
semirings have nonempty overlap on which level-`n` multiplication equals level-`(n + 1)`
addition. -/
def IsExponentialSeq (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, (Set.range (f^[n]) ∩ Set.range (f^[n + 1])).Nonempty ∧
    ∀ x ∈ Set.range (f^[n]) ∩ Set.range (f^[n + 1]),
      ∀ y ∈ Set.range (f^[n]) ∩ Set.range (f^[n + 1]),
        adConj (f^[n]) (· * ·) x y = adConj (f^[n + 1]) (· + ·) x y

/-- General exponentiality condition along a sequence of conjugated semirings on `S : Set α`
(`1-semirings.tex` L446–449): adjacent images `f^[n] '' S` and `f^[n + 1] '' S` have nonempty
intersection on which `Ad_{f^n}(mul) = Ad_{f^{n+1}}(add)`. -/
@[expose]
noncomputable def IsExponentialOn {α : Type*} [Nonempty α] (S : Set α)
    (add mul : α → α → α) (f : α → α) : Prop :=
  ∀ n : ℕ, (f^[n] '' S ∩ f^[n + 1] '' S).Nonempty ∧
    ∀ x ∈ f^[n] '' S ∩ f^[n + 1] '' S,
      ∀ y ∈ f^[n] '' S ∩ f^[n + 1] '' S,
        adConj (f^[n]) mul x y = adConj (f^[n + 1]) add x y

theorem isExponentialOn_iff {α : Type*} [Nonempty α] (S : Set α)
    (add mul : α → α → α) (f : α → α) :
    IsExponentialOn S add mul f ↔
      ∀ n : ℕ, (f^[n] '' S ∩ f^[n + 1] '' S).Nonempty ∧
        ∀ x ∈ f^[n] '' S ∩ f^[n + 1] '' S,
          ∀ y ∈ f^[n] '' S ∩ f^[n + 1] '' S,
            adConj (f^[n]) mul x y = adConj (f^[n + 1]) add x y :=
  Iff.rfl

theorem isExponentialSeq_iff_isExponentialOn (f : ℕ → ℕ) :
    IsExponentialSeq f ↔ IsExponentialOn Set.univ (· + ·) (· * ·) f := by
  simp only [IsExponentialSeq, IsExponentialOn, Set.image_univ]

theorem isExponentialSeq_E {w₀ : ℕ} (hw : 2 ≤ w₀) : IsExponentialSeq (E w₀) := by
  intro n
  refine ⟨⟨(E w₀)^[n + 1] 0, ⟨E w₀ 0, (Function.iterate_succ_apply (E w₀) n 0).symm⟩,
    ⟨0, rfl⟩⟩, ?_⟩
  rintro _ ⟨_, ⟨a, rfl⟩⟩ _ ⟨_, ⟨b, rfl⟩⟩
  have h1 : (E w₀)^[n + 1] a = (E w₀)^[n] (E w₀ a) := Function.iterate_succ_apply (E w₀) n a
  have h2 : (E w₀)^[n + 1] b = (E w₀)^[n] (E w₀ b) := Function.iterate_succ_apply (E w₀) n b
  have hmul : E w₀ a * E w₀ b = E w₀ (a + b) := by simp [E_eq_pow, pow_add]
  rw [adConj_apply (iterate_E_injective hw (n + 1)), h1, h2,
    adConj_apply (iterate_E_injective hw n), hmul, ← Function.iterate_succ_apply (E w₀) n (a + b)]

theorem not_isExponentialSeq_succ : ¬ IsExponentialSeq Nat.succ := by
  intro hexp
  rcases hexp 0 with ⟨_, h0⟩
  have h2 : (2 : ℕ) ∈ Set.range (Nat.succ^[0]) ∩ Set.range (Nat.succ^[1]) :=
    ⟨⟨2, rfl⟩, ⟨1, rfl⟩⟩
  have heq := h0 2 h2 2 h2
  have hinj1 : Function.Injective (Nat.succ^[1]) := Nat.succ_injective.iterate 1
  have hl : adConj (Nat.succ^[0]) (· * ·) 2 2 = 4 := by
    change adConj id (· * ·) (id 2) (id 2) = 4
    rw [adConj_apply Function.injective_id]
    rfl
  have hr : adConj (Nat.succ^[1]) (· + ·) 2 2 = 3 := by
    change adConj (Nat.succ^[1]) (· + ·) (Nat.succ^[1] 1) (Nat.succ^[1] 1) = 3
    rw [adConj_apply hinj1]
    rfl
  rw [hl, hr] at heq
  omega

end Adjoint

end Papers.arxiv_2012_04093
