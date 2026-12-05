module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac DeJager, Madeleine Naquin, Frank
   Seidl, Paul Drube, "Colored Motzkin Paths of Higher Order", arXiv:2012.14947,
   https://arxiv.org/abs/2012.14947. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RiordanGroup.Sequences
public import Papers.arxiv_2012_14947.ColoredMotzkin

import Mathlib.Tactic.Ring

/-!
# Proper Riordan Arrays, Column Convolutions, and Row Sums for Colored Motzkin Paths

This module formalizes Propositions 2.1–2.2 and Corollaries 2.3–2.4 of Section 2 of *Colored
Motzkin Paths of Higher Order* (`arXiv:2012.14947`), connecting $(\vec{\alpha}, \vec{\beta})$-
colored order-$\ell$ Motzkin triangles to proper Riordan arrays, column convolutions, and row-sum
rational generating functions.

## Main declarations

- `motzkinASeries`, `motzkinZSeries`, `motzkinRiordanArray`,
  `coloredMotzkinCount_eq_riordanArray_entry`: the $A$- and $Z$-sequences
  $A(t) = 1 + \sum_{i=0}^{\ell-1} \beta_i t^{i+1} + t^{\ell+1}$ and
  $Z(t) = \sum_{i=0}^{\ell-1} \alpha_i t^i + t^\ell$ of the $(\vec{\alpha}, \vec{\beta})$-colored
  Motzkin triangle.
- `lastZeroSplitEquiv`, `coloredMotzkinCount_succ_conv`, `coloredMotzkinSeries_succ`,
  `coloredMotzkinSeries_eq_X_pow_mul`: last-hit-of-height-$0$ decomposition and column generating
  function identity $M_m^\ell(\vec{\alpha}, \vec{\beta}, t) = t^m M_0^\ell(\vec{\alpha},
  \vec{\beta}, t) M_0^\ell(\vec{\beta}, \vec{\beta}, t)^m$.
- `motzkinCoordinate`, `motzkinRiordanArray_eq`, `d_motzkinRiordanArray`,
  `h_motzkinRiordanArray`, `coloredMotzkinCount_eq_riordanArray_d_h_entry`: characterization of
  the $(\vec{\alpha}, \vec{\beta})$-colored Motzkin triangle as
  $\mathcal{R}(M_0^\ell(\vec{\alpha}, \vec{\beta}, t), t M_0^\ell(\vec{\beta}, \vec{\beta}, t))$.
- `coloredMotzkinRowSumSeries_mul_one_sub`, `coloredMotzkinRowSumSeries_eq_mul_invOfUnit`,
  `coeff_coloredMotzkinRowSumSeries_eq_coeff_sum`,
  `coeff_coloredMotzkinRowSumSeries_eq_coeff_geom_sum`: row-sum generating function identity
  $\sum_{m=0}^\infty M_m^\ell(\vec{\alpha}, \vec{\beta}, t) =
  M_0^\ell(\vec{\alpha}, \vec{\beta}, t) / (1 - t M_0^\ell(\vec{\beta}, \vec{\beta}, t))$ and
  its geometric-series coefficient expansion.
- `motzkinASeries_one`, `motzkinZSeries_one`, `classicalColoredMotzkinCount_eq_riordanArray_entry`:
  classical $\ell = 1$ specialization with $A(t) = 1 + \beta t + t^2$ and $Z(t) = \alpha + t$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2012.14947`):
- Section : `motzkinASeries_one`, `motzkinZSeries_one`,
  `classicalColoredMotzkinCount_eq_riordanArray_entry`.
- Section :
  - Proposition :
    `motzkinASeries`, `motzkinZSeries`, `motzkinRiordanArray`,
    `coloredMotzkinCount_eq_riordanArray_entry`.
  - Proposition :
    `lastZeroSplitEquiv`, `coloredMotzkinCount_succ_conv`, `coloredMotzkinSeries_succ`,
    `coloredMotzkinSeries_eq_X_pow_mul`.
  - Corollary :
    `motzkinCoordinate`, `motzkinRiordanArray_eq`, `d_motzkinRiordanArray`,
    `h_motzkinRiordanArray`, `coloredMotzkinCount_eq_riordanArray_d_h_entry`.
  - Corollary :
    `coloredMotzkinRowSumSeries_mul_one_sub`, `coloredMotzkinRowSumSeries_eq_mul_invOfUnit`,
    `coeff_coloredMotzkinRowSumSeries_eq_coeff_sum`,
    `coeff_coloredMotzkinRowSumSeries_eq_coeff_geom_sum`.

## Formalization Notes

None (note that the proof text of Proposition  in `arXiv:2012.14947` prints `m = 1` as a
typographical slip for `m = 0` while
establishing the `m = 0` recurrence).
-/

public section

namespace Papers.arxiv_2012_14947

open Finset PowerSeries

/-! ### Proposition 2.1: $A$- and $Z$-Series of Colored Motzkin Triangles -/

/-- The Riordan $A$-series $A(t) = 1 + \sum_{i=0}^{\ell-1} \beta_i t^{i+1} + t^{\ell+1}$
governing height-`m + 1` steps of an `(α, β)`-colored order-`ℓ` Motzkin triangle. -/
@[expose] noncomputable def motzkinASeries (R : Type*) [Semiring R] (ℓ : ℕ) (β : Fin ℓ → ℕ) :
    PowerSeries R :=
  1 + (∑ i : Fin ℓ, PowerSeries.C (β i : R) * PowerSeries.X ^ (i.val + 1)) +
    PowerSeries.X ^ (ℓ + 1)

/-- Defining formula for `motzkinASeries`. -/
theorem motzkinASeries_def (R : Type*) [Semiring R] (ℓ : ℕ) (β : Fin ℓ → ℕ) :
    motzkinASeries R ℓ β =
      1 + (∑ i : Fin ℓ, PowerSeries.C (β i : R) * PowerSeries.X ^ (i.val + 1)) +
        PowerSeries.X ^ (ℓ + 1) :=
  rfl

/-- The Riordan $Z$-series $Z(t) = \sum_{i=0}^{\ell-1} \alpha_i t^i + t^\ell$ governing
height-`0` steps of an `(α, β)`-colored order-`ℓ` Motzkin triangle. -/
@[expose] noncomputable def motzkinZSeries (R : Type*) [Semiring R] (ℓ : ℕ) (α : Fin ℓ → ℕ) :
    PowerSeries R :=
  (∑ i : Fin ℓ, PowerSeries.C (α i : R) * PowerSeries.X ^ i.val) + PowerSeries.X ^ ℓ

/-- Defining formula for `motzkinZSeries`. -/
theorem motzkinZSeries_def (R : Type*) [Semiring R] (ℓ : ℕ) (α : Fin ℓ → ℕ) :
    motzkinZSeries R ℓ α =
      (∑ i : Fin ℓ, PowerSeries.C (α i : R) * PowerSeries.X ^ i.val) + PowerSeries.X ^ ℓ :=
  rfl

theorem coeff_motzkinASeries (R : Type*) [Semiring R] (ℓ : ℕ) (β : Fin ℓ → ℕ) (j : ℕ) :
    PowerSeries.coeff j (motzkinASeries R ℓ β) =
      if j = 0 then 1
      else if h : j - 1 < ℓ then (β ⟨j - 1, h⟩ : R)
      else if j = ℓ + 1 then 1
      else 0 := by
  rw [motzkinASeries_def]
  simp only [map_add, map_sum, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow,
    PowerSeries.coeff_X_pow]
  rcases j with _ | k
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add,
      Nat.add_sub_cancel, add_left_inj]
    by_cases hk : k < ℓ
    · rw [dite_eq_left hk, ite_eq_right (Nat.ne_of_lt hk), add_zero,
        Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hi
        simp [show k ≠ i.val from fun h ↦ hi (Fin.ext h.symm)]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · rw [dite_eq_right hk, Finset.sum_eq_zero, zero_add]
      intro i _
      simp [show k ≠ i.val by omega]

@[simp]
theorem constantCoeff_motzkinASeries (R : Type*) [Semiring R] (ℓ : ℕ) (β : Fin ℓ → ℕ) :
    PowerSeries.constantCoeff (motzkinASeries R ℓ β) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_motzkinASeries]
  simp

theorem isUnit_constantCoeff_motzkinASeries (R : Type*) [Semiring R] (ℓ : ℕ) (β : Fin ℓ → ℕ) :
    IsUnit (PowerSeries.constantCoeff (motzkinASeries R ℓ β)) := by
  rw [constantCoeff_motzkinASeries]
  exact isUnit_one

theorem coeff_motzkinZSeries (R : Type*) [Semiring R] (ℓ : ℕ) (α : Fin ℓ → ℕ) (j : ℕ) :
    PowerSeries.coeff j (motzkinZSeries R ℓ α) =
      if h : j < ℓ then (α ⟨j, h⟩ : R) else if j = ℓ then 1 else 0 := by
  rw [motzkinZSeries_def]
  simp only [map_add, map_sum, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_X_pow]
  by_cases hj : j < ℓ
  · rw [dite_eq_left hj, ite_eq_right (Nat.ne_of_lt hj), add_zero,
      Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro i _ hi
      simp [show j ≠ i.val from fun h ↦ hi (Fin.ext h.symm)]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · rw [dite_eq_right hj, Finset.sum_eq_zero, zero_add]
    intro i _
    simp [show j ≠ i.val by omega]

/-- The proper Riordan array associated to `(motzkinASeries R ℓ β, motzkinZSeries R ℓ α)` with
`(0, 0)`-entry `1`. -/
@[expose] noncomputable def motzkinRiordanArray (R : Type*) [CommRing R] (ℓ : ℕ)
    (α β : Fin ℓ → ℕ) : RiordanArray R :=
  RiordanArray.ofAZSequences 1
    ⟨motzkinASeries R ℓ β, isUnit_constantCoeff_motzkinASeries R ℓ β⟩
    (motzkinZSeries R ℓ α)

/-- Defining formula for `motzkinRiordanArray`. -/
theorem motzkinRiordanArray_def (R : Type*) [CommRing R] (ℓ : ℕ) (α β : Fin ℓ → ℕ) :
    motzkinRiordanArray R ℓ α β =
      RiordanArray.ofAZSequences 1
        ⟨motzkinASeries R ℓ β, isUnit_constantCoeff_motzkinASeries R ℓ β⟩
        (motzkinZSeries R ℓ α) :=
  rfl

private theorem sum_coeff_motzkinZSeries_mul (R : Type*) [Semiring R] (ℓ : ℕ)
    (α : Fin ℓ → ℕ) (n : ℕ) (f : ℕ → R) (hf : ∀ j, n < j → f j = 0) :
    (∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j (motzkinZSeries R ℓ α) * f j) =
      (∑ i : Fin ℓ, (α i : R) * f i.val) + f ℓ := by
  have h1 : (∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j (motzkinZSeries R ℓ α) * f j) =
      ∑ j ∈ Finset.range (max (n + 1) (ℓ + 1)),
        PowerSeries.coeff j (motzkinZSeries R ℓ α) * f j := by
    refine Finset.sum_subset (Finset.range_mono (Nat.le_max_left _ _)) fun j _ hjn ↦ ?_
    simp only [Finset.mem_range, not_lt] at hjn
    rw [hf j hjn, mul_zero]
  have h2 : (∑ j ∈ Finset.range (max (n + 1) (ℓ + 1)),
        PowerSeries.coeff j (motzkinZSeries R ℓ α) * f j) =
      ∑ j ∈ Finset.range (ℓ + 1), PowerSeries.coeff j (motzkinZSeries R ℓ α) * f j := by
    refine (Finset.sum_subset (Finset.range_mono (Nat.le_max_right _ _)) fun j _ hjl ↦ ?_).symm
    simp only [Finset.mem_range, not_lt] at hjl
    rw [coeff_motzkinZSeries, dite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
  rw [h1, h2, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_motzkinZSeries, dite_eq_left i.isLt]
  · rw [coeff_motzkinZSeries, dite_eq_right (lt_irrefl ℓ), ite_eq_left rfl, one_mul]

private theorem sum_coeff_motzkinASeries_mul (R : Type*) [Semiring R] (ℓ : ℕ)
    (β : Fin ℓ → ℕ) (n k : ℕ) (f : ℕ → R) (hf : ∀ j, n < j → f j = 0) :
    (∑ j ∈ Finset.range (n + 1 - k), PowerSeries.coeff j (motzkinASeries R ℓ β) * f (k + j)) =
      f k + (∑ i : Fin ℓ, (β i : R) * f (k + 1 + i.val)) + f (k + 1 + ℓ) := by
  have h1 : (∑ j ∈ Finset.range (n + 1 - k),
        PowerSeries.coeff j (motzkinASeries R ℓ β) * f (k + j)) =
      ∑ j ∈ Finset.range (max (n + 1 - k) (ℓ + 2)),
        PowerSeries.coeff j (motzkinASeries R ℓ β) * f (k + j) := by
    refine Finset.sum_subset (Finset.range_mono (Nat.le_max_left _ _)) fun j _ hjn ↦ ?_
    simp only [Finset.mem_range, not_lt] at hjn
    rw [hf (k + j) (by omega), mul_zero]
  have h2 : (∑ j ∈ Finset.range (max (n + 1 - k) (ℓ + 2)),
        PowerSeries.coeff j (motzkinASeries R ℓ β) * f (k + j)) =
      ∑ j ∈ Finset.range (ℓ + 2), PowerSeries.coeff j (motzkinASeries R ℓ β) * f (k + j) := by
    refine (Finset.sum_subset (Finset.range_mono (Nat.le_max_right _ _)) fun j _ hjl ↦ ?_).symm
    simp only [Finset.mem_range, not_lt] at hjl
    rw [coeff_motzkinASeries, ite_eq_right (by omega), dite_eq_right (by omega),
      ite_eq_right (by omega), zero_mul]
  rw [h1, h2, Finset.sum_range_succ', Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range,
    add_comm _ (PowerSeries.coeff 0 _ * _), ← add_assoc]
  congr 1
  · congr 1
    · rw [coeff_motzkinASeries, ite_eq_left rfl, one_mul, add_zero]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coeff_motzkinASeries, ite_eq_right (Nat.succ_ne_zero _),
        dite_eq_left (by simp [i.isLt])]
      have hfin : (⟨i.val + 1 - 1, by simp [i.isLt]⟩ : Fin ℓ) = i := Fin.ext (by simp)
      rw [hfin, Nat.add_assoc, Nat.add_comm 1 i.val]
  · rw [coeff_motzkinASeries, ite_eq_right (Nat.succ_ne_zero _), dite_eq_right (by omega),
      ite_eq_left rfl, one_mul, Nat.add_assoc, Nat.add_comm 1 ℓ]

/-- The `(α, β)`-colored order-`ℓ` Motzkin triangle agrees entrywise with the proper Riordan
array having `d(0) = 1`, $A$-series `motzkinASeries R ℓ β`, and $Z$-series
`motzkinZSeries R ℓ α`. -/
theorem coloredMotzkinCount_eq_riordanArray_entry (R : Type*) [CommRing R] (ℓ : ℕ)
    (α β : Fin ℓ → ℕ) (n m : ℕ) :
    (coloredMotzkinCount ℓ α β n m : R) = (motzkinRiordanArray R ℓ α β).entry n m := by
  rw [motzkinRiordanArray_def]
  refine RiordanArray.entry_eq_of_recurrence (m := fun n m ↦ (coloredMotzkinCount ℓ α β n m : R))
    1 ⟨motzkinASeries R ℓ β, isUnit_constantCoeff_motzkinASeries R ℓ β⟩
    (motzkinZSeries R ℓ α) ?_ ?_ ?_ ?_ n m
  · simp [coloredMotzkinCount_zero_zero]
  · intro r k hrk
    rw [coloredMotzkinCount_eq_zero_of_lt ℓ α β hrk, Nat.cast_zero]
  · intro r
    rw [coloredMotzkinCount_succ_zero, Nat.cast_add, Nat.cast_sum,
      sum_coeff_motzkinZSeries_mul R ℓ α r _ fun j hj ↦ by
        rw [coloredMotzkinCount_eq_zero_of_lt ℓ α β hj, Nat.cast_zero]]
    simp only [Nat.cast_mul]
  · intro r k
    have hsum := sum_coeff_motzkinASeries_mul R ℓ β r k
      (fun j ↦ (coloredMotzkinCount ℓ α β r j : R)) fun j hj ↦ by
        rw [coloredMotzkinCount_eq_zero_of_lt ℓ α β hj, Nat.cast_zero]
    rw [hsum]
    rw [coloredMotzkinCount_succ_succ, Nat.cast_add, Nat.cast_add, Nat.cast_sum]
    simp only [Nat.cast_mul]

/-! ### Proposition 2.2: Last-Hit-of-Height-0 Decomposition and Column Convolutions -/

/-- Height after one step starting at height `y`. -/
@[expose] def motzkinNextHeight {ℓ : ℕ} (y : ℕ) : ColoredStep ℓ → ℕ
  | .up => y + 1
  | .down i _ => y - i.val

@[simp]
theorem motzkinNextHeight_up {ℓ : ℕ} (y : ℕ) : motzkinNextHeight (ℓ := ℓ) y .up = y + 1 := rfl

@[simp]
theorem motzkinNextHeight_down {ℓ : ℕ} (y : ℕ) (i : Fin (ℓ + 1)) (c : ℕ) :
    motzkinNextHeight y (.down i c) = y - i.val := rfl

private def staysAboveOne {ℓ : ℕ} : ℕ → List (ColoredStep ℓ) → Prop
  | _, [] => True
  | y, s :: rest => 1 ≤ motzkinNextHeight y s ∧ staysAboveOne (motzkinNextHeight y s) rest

private theorem valid_shift_one_iff {ℓ : ℕ} (α β : Fin ℓ → ℕ) :
    ∀ (y m : ℕ) (steps : List (ColoredStep ℓ)),
      (validColoredMotzkinFrom α β (y + 1) (m + 1) steps ∧ staysAboveOne (y + 1) steps) ↔
        validColoredMotzkinFrom β β y m steps
  | y, m, [] => by simp [staysAboveOne]
  | y, m, .up :: rest => by
    simpa [staysAboveOne, motzkinNextHeight, Nat.add_right_comm] using
      valid_shift_one_iff α β (y + 1) m rest
  | y, m, .down i c :: rest => by
    simp only [validColoredMotzkinFrom_cons_down, staysAboveOne, motzkinNextHeight]
    constructor
    · rintro ⟨⟨hi1, hc, hrest⟩, hpos, habove⟩
      have hi : i.val ≤ y := by omega
      have heq : y + 1 - i.val = (y - i.val) + 1 := by omega
      rw [heq] at hc hrest habove
      have hcol : (MotzkinStep.down i).numColors α β ((y - i.val) + 1) =
          (MotzkinStep.down i).numColors β β (y - i.val) := by
        rw [MotzkinStep.numColors_down_def, MotzkinStep.numColors_down_def]
        split_ifs with hlt hzero hzero' <;> simp_all
      rw [hcol] at hc
      exact ⟨hi, hc, (valid_shift_one_iff α β (y - i.val) m rest).mp ⟨hrest, habove⟩⟩
    · rintro ⟨hi, hc, hrest⟩
      have hi1 : i.val ≤ y + 1 := by omega
      have heq : y + 1 - i.val = (y - i.val) + 1 := by omega
      have hcol : (MotzkinStep.down i).numColors α β ((y - i.val) + 1) =
          (MotzkinStep.down i).numColors β β (y - i.val) := by
        rw [MotzkinStep.numColors_down_def, MotzkinStep.numColors_down_def]
        split_ifs with hlt hzero hzero' <;> simp_all
      obtain ⟨hrest', habove⟩ := (valid_shift_one_iff α β (y - i.val) m rest).mpr hrest
      rw [heq]
      exact ⟨⟨hi1, hcol ▸ hc, hrest'⟩, by omega, habove⟩

/-- If `steps` is a valid `(β, β)` walk from `0` to `m`, then `.up :: steps` is a valid
`(α, β)` walk from `0` to `m + 1`. -/
theorem valid_cons_up_of_valid_zero {ℓ : ℕ} (α β : Fin ℓ → ℕ) (m : ℕ)
    (steps : List (ColoredStep ℓ)) (h : validColoredMotzkinFrom β β 0 m steps) :
    validColoredMotzkinFrom α β 0 (m + 1) (.up :: steps) := by
  rw [validColoredMotzkinFrom_cons_up]
  exact ((valid_shift_one_iff α β 0 m steps).mpr h).1

private def splitRightmostZeroAux {ℓ : ℕ} :
    ℕ → List (ColoredStep ℓ) → List (ColoredStep ℓ) × List (ColoredStep ℓ)
  | _, [] => ([], [])
  | y, s :: rest =>
    let y' := motzkinNextHeight y s
    let pq := splitRightmostZeroAux y' rest
    if pq.1.isEmpty then
      if y' = 0 then ([s], rest) else ([], s :: rest)
    else
      (s :: pq.1, pq.2)

private theorem splitRightmostZeroAux_of_staysAboveOne {ℓ : ℕ} :
    ∀ (y : ℕ) (steps : List (ColoredStep ℓ)),
      staysAboveOne y steps → splitRightmostZeroAux y steps = ([], steps)
  | _, [], _ => rfl
  | y, s :: rest, ⟨hpos, habove⟩ => by
    dsimp only [splitRightmostZeroAux]
    rw [splitRightmostZeroAux_of_staysAboveOne (motzkinNextHeight y s) rest habove]
    simp only [List.isEmpty_nil, ↓reduceIte]
    rw [ite_eq_right (by omega : motzkinNextHeight y s ≠ 0)]

private theorem splitRightmostZeroAux_spec {ℓ : ℕ} (α β : Fin ℓ → ℕ) :
    ∀ (y m : ℕ) (steps : List (ColoredStep ℓ)),
      validColoredMotzkinFrom α β y m steps →
        let pq := splitRightmostZeroAux y steps
        steps = pq.1 ++ pq.2 ∧
          staysAboveOne (coloredEndHeight y pq.1) pq.2 ∧
          (pq.1 ≠ [] → coloredEndHeight y pq.1 = 0)
  | _, _, [], _ => ⟨rfl, trivial, fun h ↦ absurd rfl h⟩
  | y, m, s :: rest, hval => by
    have hval' : validColoredMotzkinFrom α β (motzkinNextHeight y s) m rest := by
      cases s with
      | up => exact hval
      | down _ _ => exact hval.2.2
    have ih := splitRightmostZeroAux_spec α β (motzkinNextHeight y s) m rest hval'
    have hend : ∀ z, coloredEndHeight y (s :: z) =
        coloredEndHeight (motzkinNextHeight y s) z := by
      intro z; cases s <;> rfl
    dsimp only [splitRightmostZeroAux]
    by_cases hemp : (splitRightmostZeroAux (motzkinNextHeight y s) rest).1 = []
    · rcases ih with ⟨hrest, habove, _⟩
      rw [hemp, List.nil_append] at hrest
      rw [hemp] at habove
      have hemp_is : (splitRightmostZeroAux (motzkinNextHeight y s) rest).1.isEmpty = true := by
        rw [hemp]; rfl
      rw [hemp_is, ite_eq_left rfl]
      have hrest2 : (splitRightmostZeroAux (motzkinNextHeight y s) rest).2 = rest := hrest.symm
      rw [hrest2] at habove
      by_cases hz : motzkinNextHeight y s = 0
      · rw [ite_eq_left hz]
        refine ⟨rfl, ?_, ?_⟩
        · simpa [hend [], hz] using habove
        · intro _; simpa [hend []] using hz
      · rw [ite_eq_right hz]
        refine ⟨rfl, ⟨?_, ?_⟩, fun h ↦ absurd rfl h⟩
        · rw [coloredEndHeight_nil]
          exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero hz)
        · simpa [coloredEndHeight_nil, hend []] using habove
    · have hne_bool :
          (splitRightmostZeroAux (motzkinNextHeight y s) rest).1.isEmpty = false := by
        cases h1 : (splitRightmostZeroAux (motzkinNextHeight y s) rest).1 with
        | nil => exact absurd h1 hemp
        | cons _ _ => rfl
      rcases ih with ⟨hrest, habove, hzero⟩
      rw [hne_bool]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · simpa [List.cons_append] using congrArg (s :: ·) hrest
      · simpa [hend] using habove
      · intro _; simpa [hend] using hzero hemp

private theorem splitRightmostZeroAux_append_up {ℓ : ℕ} (α β : Fin ℓ → ℕ) (m : ℕ)
    (p q : List (ColoredStep ℓ)) (hq : validColoredMotzkinFrom β β 0 m q) :
    ∀ (y : ℕ), validColoredMotzkinFrom α β y 0 p →
      splitRightmostZeroAux y (p ++ [.up] ++ q) = (p, .up :: q) := by
  induction p with
  | nil =>
    intro y hy
    simp only [validColoredMotzkinFrom_nil] at hy
    subst hy
    have habove : staysAboveOne 1 q := ((valid_shift_one_iff α β 0 m q).mpr hq).2
    have hq0 := splitRightmostZeroAux_of_staysAboveOne 1 q habove
    simp only [List.nil_append, List.singleton_append]
    change (if (splitRightmostZeroAux 1 q).1.isEmpty then
        if (1 : ℕ) = 0 then ([ColoredStep.up], q) else ([], ColoredStep.up :: q)
      else (ColoredStep.up :: (splitRightmostZeroAux 1 q).1, (splitRightmostZeroAux 1 q).2)) =
        ([], ColoredStep.up :: q)
    rw [hq0]
    simp
  | cons s rest ih =>
    intro y hp
    have hp' : validColoredMotzkinFrom α β (motzkinNextHeight y s) 0 rest := by
      cases s with
      | up => exact hp
      | down _ _ => exact hp.2.2
    have hih := ih (motzkinNextHeight y s) hp'
    simp only [List.cons_append]
    dsimp only [splitRightmostZeroAux]
    rw [hih]
    cases rest with
    | nil =>
      have hy0 : motzkinNextHeight y s = 0 := hp'
      simp [hy0]
    | cons _ _ => simp

private theorem splitRightmostZero_of_valid_succ {ℓ : ℕ} (α β : Fin ℓ → ℕ) (m : ℕ)
    (steps : List (ColoredStep ℓ)) (hval : validColoredMotzkinFrom α β 0 (m + 1) steps) :
    let pq := splitRightmostZeroAux 0 steps
    ∃ q, pq.2 = .up :: q ∧
      steps = pq.1 ++ [.up] ++ q ∧
      validColoredMotzkinFrom α β 0 0 pq.1 ∧
      validColoredMotzkinFrom β β 0 m q := by
  have hspec := splitRightmostZeroAux_spec α β 0 (m + 1) steps hval
  have hz : coloredEndHeight 0 (splitRightmostZeroAux 0 steps).1 = 0 := by
    by_cases hemp : (splitRightmostZeroAux 0 steps).1 = []
    · simp [hemp]
    · exact hspec.2.2 hemp
  have hsplit : validColoredMotzkinFrom α β 0 0 (splitRightmostZeroAux 0 steps).1 ∧
      validColoredMotzkinFrom α β 0 (m + 1) (splitRightmostZeroAux 0 steps).2 := by
    have h1 := (validColoredMotzkinFrom_append_iff α β
      (splitRightmostZeroAux 0 steps).1 (splitRightmostZeroAux 0 steps).2).mp
      (hspec.1 ▸ hval)
    rwa [hz] at h1
  have habove : staysAboveOne 0 (splitRightmostZeroAux 0 steps).2 := by
    simpa [hz] using hspec.2.1
  cases hq : (splitRightmostZeroAux 0 steps).2 with
  | nil =>
    rw [hq] at hsplit
    simp at hsplit
  | cons s tl =>
    rw [hq] at hsplit habove
    cases s with
    | up =>
      refine ⟨tl, hq, ?_, hsplit.1, (valid_shift_one_iff α β 0 m tl).mp ⟨hsplit.2, habove.2⟩⟩
      simpa [hq, List.append_assoc] using hspec.1
    | down i c =>
      exfalso
      have hpos := habove.1
      simp [motzkinNextHeight] at hpos

/-- Decompose a valid `(α, β)`-colored path of height `m + 1` into its height-`0` prefix `pq.1`
and its shifted height-`m` suffix `pq.2.tail`. -/
noncomputable def splitRightmostZero {ℓ : ℕ} (steps : List (ColoredStep ℓ)) :
    List (ColoredStep ℓ) × List (ColoredStep ℓ) :=
  let pq := splitRightmostZeroAux 0 steps
  (pq.1, pq.2.tail)

/-- Specification of `splitRightmostZero` on a valid `(α, β)`-colored walk ending at height
`m + 1`. -/
theorem splitRightmostZero_spec {ℓ : ℕ} (α β : Fin ℓ → ℕ) (m : ℕ)
    (steps : List (ColoredStep ℓ)) (hval : validColoredMotzkinFrom α β 0 (m + 1) steps) :
    steps = (splitRightmostZero steps).1 ++ [.up] ++ (splitRightmostZero steps).2 ∧
      validColoredMotzkinFrom α β 0 0 (splitRightmostZero steps).1 ∧
      validColoredMotzkinFrom β β 0 m (splitRightmostZero steps).2 := by
  rcases splitRightmostZero_of_valid_succ α β m steps hval with ⟨q, hq2, hsteps, hp, hq⟩
  simp only [splitRightmostZero, hq2, List.tail_cons]
  exact ⟨hsteps, hp, hq⟩

/-- `splitRightmostZero` recovers `(p, q)` from `p ++ [.up] ++ q` when `p` returns to height `0`
and `q` is valid for `(β, β)`. -/
theorem splitRightmostZero_append_up {ℓ : ℕ} (α β : Fin ℓ → ℕ) (m : ℕ)
    (p q : List (ColoredStep ℓ)) (hp : validColoredMotzkinFrom α β 0 0 p)
    (hq : validColoredMotzkinFrom β β 0 m q) :
    splitRightmostZero (p ++ [.up] ++ q) = (p, q) := by
  rw [splitRightmostZero, splitRightmostZeroAux_append_up α β m p q hq 0 hp, List.tail_cons]

/-- Explicit bijection decomposing an `(α, β)`-colored Motzkin path of length `n` and height
`m + 1` at its rightmost visit to height `0` into an `(α, β)`-colored path of length `k` and
height `0`, an intermediate `U` step, and a `(β, β)`-colored path of length `n - 1 - k` and
height `m`. -/
noncomputable def lastZeroSplitEquiv (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n m : ℕ) :
    ColoredMotzkinPath ℓ α β n (m + 1) ≃
      Σ k : Fin n,
        ColoredMotzkinPath ℓ α β k.val 0 × ColoredMotzkinPath ℓ β β (n - 1 - k.val) m where
  toFun P :=
    let pq := splitRightmostZero P.steps
    have hsp := splitRightmostZero_spec α β m P.steps P.valid
    have hlen : pq.1.length + 1 + pq.2.length = n := by
      have h1 := congrArg List.length hsp.1
      rw [P.length_steps, List.length_append, List.length_append, List.length_singleton] at h1
      exact h1.symm
    ⟨⟨pq.1.length, by omega⟩,
      ⟨pq.1, rfl, hsp.2.1⟩,
      ⟨pq.2, show pq.2.length = n - 1 - pq.1.length by omega, hsp.2.2⟩⟩
  invFun x :=
    ⟨x.2.1.steps ++ [.up] ++ x.2.2.steps,
      by
        simp only [List.length_append, List.length_singleton, x.2.1.length_steps,
          x.2.2.length_steps]
        have hk := x.1.isLt
        omega,
      by
        rw [List.append_assoc, validColoredMotzkinFrom_append_iff,
          coloredEndHeight_eq_of_valid α β x.2.1.steps x.2.1.valid]
        exact ⟨x.2.1.valid, valid_cons_up_of_valid_zero α β m x.2.2.steps x.2.2.valid⟩⟩
  left_inv P := by
    ext1
    exact (splitRightmostZero_spec α β m P.steps P.valid).1.symm
  right_inv x := by
    rcases x with ⟨⟨k, hk⟩, ⟨p, hplen, hp⟩, ⟨q, hqlen, hq⟩⟩
    have hsp := splitRightmostZero_append_up α β m p q hp hq
    have hsp1 : (splitRightmostZero (p ++ [.up] ++ q)).1 = p := congrArg Prod.fst hsp
    have hsp2 : (splitRightmostZero (p ++ [.up] ++ q)).2 = q := congrArg Prod.snd hsp
    have hval_fst : (splitRightmostZero (p ++ [.up] ++ q)).1.length = k := by rw [hsp1, hplen]
    refine Sigma.ext (Fin.ext hval_fst) ?_
    have heq_pair :
        ∀ (k' : ℕ) (hk' : k' = k)
          (P₁ : ColoredMotzkinPath ℓ α β k' 0) (P₂ : ColoredMotzkinPath ℓ β β (n - 1 - k') m),
          P₁.steps = p → P₂.steps = q →
            HEq (P₁, P₂)
              ((⟨p, hplen, hp⟩, ⟨q, hqlen, hq⟩) :
                ColoredMotzkinPath ℓ α β k 0 × ColoredMotzkinPath ℓ β β (n - 1 - k) m) := by
      rintro k' rfl ⟨s₁, hl₁, hv₁⟩ ⟨s₂, hl₂, hv₂⟩ rfl rfl
      rfl
    exact heq_pair _ hval_fst _ _ hsp1 hsp2

/-- Convolution recurrence for height-`m + 1` colored Motzkin numbers:
$M_{n, m+1}^\ell(\vec{\alpha}, \vec{\beta}) =
\sum_{k=0}^{n-1} M_{k, 0}^\ell(\vec{\alpha}, \vec{\beta})
M_{n-1-k, m}^\ell(\vec{\beta}, \vec{\beta})$. -/
theorem coloredMotzkinCount_succ_conv (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n m : ℕ) :
    coloredMotzkinCount ℓ α β n (m + 1) =
      ∑ k ∈ Finset.range n,
        coloredMotzkinCount ℓ α β k 0 * coloredMotzkinCount ℓ β β (n - 1 - k) m := by
  have hcard := Fintype.card_congr (lastZeroSplitEquiv ℓ α β n m)
  rw [← coloredMotzkinCount_def, Fintype.card_sigma] at hcard
  simp only [Fintype.card_prod, ← coloredMotzkinCount_def] at hcard
  rw [hcard]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ coloredMotzkinCount ℓ α β k 0 * coloredMotzkinCount ℓ β β (n - 1 - k) m) n

/-- For every `m : ℕ`, $M_{m+1}^\ell(\vec{\alpha}, \vec{\beta}, t) =
t \cdot M_0^\ell(\vec{\alpha}, \vec{\beta}, t) \cdot M_m^\ell(\vec{\beta}, \vec{\beta}, t)$. -/
theorem coloredMotzkinSeries_succ (R : Type*) [Semiring R] (ℓ : ℕ)
    (α β : Fin ℓ → ℕ) (m : ℕ) :
    coloredMotzkinSeries R ℓ α β (m + 1) =
      PowerSeries.X * coloredMotzkinSeries R ℓ α β 0 * coloredMotzkinSeries R ℓ β β m := by
  ext (_ | n)
  · simp [coloredMotzkinCount_eq_zero_of_lt ℓ α β (Nat.zero_lt_succ m)]
  · rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_coloredMotzkinSeries,
      coloredMotzkinCount_succ_conv, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp

private theorem X_pow_mul_series_comm {R : Type*} [Semiring R] (f : PowerSeries R) (k : ℕ) :
    PowerSeries.X ^ k * f = f * PowerSeries.X ^ k := by
  ext n
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mul_X_pow']

private theorem coloredMotzkinSeries_self_eq_X_pow_mul (R : Type*) [Semiring R] (ℓ : ℕ)
    (β : Fin ℓ → ℕ) (m : ℕ) :
    coloredMotzkinSeries R ℓ β β m =
      PowerSeries.X ^ m * coloredMotzkinSeries R ℓ β β 0 *
        coloredMotzkinSeries R ℓ β β 0 ^ m := by
  induction m with
  | zero => simp
  | succ k ihk =>
    rw [coloredMotzkinSeries_succ, ihk, pow_succ, pow_succ]
    calc
      PowerSeries.X * coloredMotzkinSeries R ℓ β β 0 *
          (PowerSeries.X ^ k * coloredMotzkinSeries R ℓ β β 0 *
            coloredMotzkinSeries R ℓ β β 0 ^ k)
          = PowerSeries.X * (coloredMotzkinSeries R ℓ β β 0 * PowerSeries.X ^ k) *
              (coloredMotzkinSeries R ℓ β β 0 * coloredMotzkinSeries R ℓ β β 0 ^ k) := by
            simp only [mul_assoc]
      _ = PowerSeries.X * (PowerSeries.X ^ k * coloredMotzkinSeries R ℓ β β 0) *
              (coloredMotzkinSeries R ℓ β β 0 ^ k * coloredMotzkinSeries R ℓ β β 0) := by
            rw [X_pow_mul_series_comm, ← pow_succ', pow_succ]
      _ = (PowerSeries.X * PowerSeries.X ^ k) * coloredMotzkinSeries R ℓ β β 0 *
              (coloredMotzkinSeries R ℓ β β 0 ^ k * coloredMotzkinSeries R ℓ β β 0) := by
            simp only [mul_assoc]
      _ = (PowerSeries.X ^ k * PowerSeries.X) * coloredMotzkinSeries R ℓ β β 0 *
              (coloredMotzkinSeries R ℓ β β 0 ^ k * coloredMotzkinSeries R ℓ β β 0) := by
            rw [← pow_succ', pow_succ]

/-- For every `m : ℕ`, $M_m^\ell(\vec{\alpha}, \vec{\beta}, t) =
t^m \cdot M_0^\ell(\vec{\alpha}, \vec{\beta}, t) \cdot
M_0^\ell(\vec{\beta}, \vec{\beta}, t)^m$. -/
theorem coloredMotzkinSeries_eq_X_pow_mul (R : Type*) [Semiring R] (ℓ : ℕ)
    (α β : Fin ℓ → ℕ) (m : ℕ) :
    coloredMotzkinSeries R ℓ α β m =
      PowerSeries.X ^ m * coloredMotzkinSeries R ℓ α β 0 *
        coloredMotzkinSeries R ℓ β β 0 ^ m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [coloredMotzkinSeries_succ, coloredMotzkinSeries_self_eq_X_pow_mul, pow_succ, pow_succ]
    calc
      PowerSeries.X * coloredMotzkinSeries R ℓ α β 0 *
          (PowerSeries.X ^ m * coloredMotzkinSeries R ℓ β β 0 *
            coloredMotzkinSeries R ℓ β β 0 ^ m)
          = PowerSeries.X * (coloredMotzkinSeries R ℓ α β 0 * PowerSeries.X ^ m) *
              (coloredMotzkinSeries R ℓ β β 0 * coloredMotzkinSeries R ℓ β β 0 ^ m) := by
            simp only [mul_assoc]
      _ = PowerSeries.X * (PowerSeries.X ^ m * coloredMotzkinSeries R ℓ α β 0) *
              (coloredMotzkinSeries R ℓ β β 0 ^ m * coloredMotzkinSeries R ℓ β β 0) := by
            rw [X_pow_mul_series_comm, ← pow_succ', pow_succ]
      _ = (PowerSeries.X * PowerSeries.X ^ m) * coloredMotzkinSeries R ℓ α β 0 *
              (coloredMotzkinSeries R ℓ β β 0 ^ m * coloredMotzkinSeries R ℓ β β 0) := by
            simp only [mul_assoc]
      _ = (PowerSeries.X ^ m * PowerSeries.X) * coloredMotzkinSeries R ℓ α β 0 *
              (coloredMotzkinSeries R ℓ β β 0 ^ m * coloredMotzkinSeries R ℓ β β 0) := by
            rw [← pow_succ', pow_succ]

/-! ### Corollary 2.3: Colored Motzkin Triangles as Riordan Arrays -/

/-- The formal coordinate $h(t) = t \cdot M_0^\ell(\vec{\beta}, \vec{\beta}, t)$ of the
`(α, β)`-colored Motzkin Riordan array. -/
@[expose] noncomputable def motzkinCoordinate (R : Type*) [CommRing R] (ℓ : ℕ)
    (β : Fin ℓ → ℕ) : TauCeti.FormalCoordinate R where
  toPowerSeries := PowerSeries.X * coloredMotzkinSeries R ℓ β β 0
  constantCoeff_toPowerSeries := by simp
  isUnit_coeff_one := by
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_coloredMotzkinSeries]
    simp

@[simp]
theorem toPowerSeries_motzkinCoordinate (R : Type*) [CommRing R] (ℓ : ℕ) (β : Fin ℓ → ℕ) :
    (motzkinCoordinate R ℓ β).toPowerSeries = PowerSeries.X * coloredMotzkinSeries R ℓ β β 0 :=
  rfl

/-- The Riordan array `motzkinRiordanArray R ℓ α β` has $d(t) = M_0^\ell(\vec{\alpha},
\vec{\beta}, t)$ and $h(t) = t \cdot M_0^\ell(\vec{\beta}, \vec{\beta}, t)$. -/
theorem motzkinRiordanArray_eq (R : Type*) [CommRing R] (ℓ : ℕ) (α β : Fin ℓ → ℕ) :
    motzkinRiordanArray R ℓ α β =
      ⟨coloredMotzkinSeries R ℓ α β 0,
        by rw [constantCoeff_coloredMotzkinSeries]; simp,
        motzkinCoordinate R ℓ β⟩ := by
  refine RiordanArray.ext_entry fun n m ↦ ?_
  rw [← coloredMotzkinCount_eq_riordanArray_entry, ← coeff_coloredMotzkinSeries,
    coloredMotzkinSeries_eq_X_pow_mul, RiordanArray.entry_def,
    toPowerSeries_motzkinCoordinate, mul_pow]
  ring_nf

@[simp]
theorem d_motzkinRiordanArray (R : Type*) [CommRing R] (ℓ : ℕ) (α β : Fin ℓ → ℕ) :
    (motzkinRiordanArray R ℓ α β).d = coloredMotzkinSeries R ℓ α β 0 :=
  congrArg RiordanArray.d (motzkinRiordanArray_eq R ℓ α β)

@[simp]
theorem h_motzkinRiordanArray (R : Type*) [CommRing R] (ℓ : ℕ) (α β : Fin ℓ → ℕ) :
    (motzkinRiordanArray R ℓ α β).h = motzkinCoordinate R ℓ β :=
  congrArg RiordanArray.h (motzkinRiordanArray_eq R ℓ α β)

/-- Explicit `(d, h)` entry formula for the `(α, β)`-colored Motzkin triangle. -/
theorem coloredMotzkinCount_eq_riordanArray_d_h_entry (R : Type*) [CommRing R] (ℓ : ℕ)
    (α β : Fin ℓ → ℕ) (n m : ℕ) :
    (coloredMotzkinCount ℓ α β n m : R) =
      PowerSeries.coeff n
        (coloredMotzkinSeries R ℓ α β 0 *
          (PowerSeries.X * coloredMotzkinSeries R ℓ β β 0) ^ m) := by
  rw [coloredMotzkinCount_eq_riordanArray_entry, motzkinRiordanArray_eq, RiordanArray.entry_def,
    toPowerSeries_motzkinCoordinate]

/-! ### Corollary 2.4: Row-Sum Generating Function -/

/-- Cleared-denominator row-sum identity:
$\bigl(\sum_{m=0}^\infty M_m^\ell(\vec{\alpha}, \vec{\beta}, t)\bigr) \cdot
(1 - t M_0^\ell(\vec{\beta}, \vec{\beta}, t)) = M_0^\ell(\vec{\alpha}, \vec{\beta}, t)$. -/
theorem coloredMotzkinRowSumSeries_mul_one_sub (R : Type*) [CommRing R] (ℓ : ℕ)
    (α β : Fin ℓ → ℕ) :
    coloredMotzkinRowSumSeries R ℓ α β *
        (1 - PowerSeries.X * coloredMotzkinSeries R ℓ β β 0) =
      coloredMotzkinSeries R ℓ α β 0 := by
  ext (_ | n)
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [map_mul, map_sub, map_one, constantCoeff_X, zero_mul, sub_zero, mul_one]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coloredMotzkinRowSumSeries,
      Finset.sum_range_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_coloredMotzkinSeries]
  · rw [mul_sub, mul_one, map_sub, mul_comm (coloredMotzkinRowSumSeries R ℓ α β), mul_assoc,
      PowerSeries.coeff_succ_X_mul, mul_comm (coloredMotzkinSeries R ℓ β β 0),
      coeff_coloredMotzkinRowSumSeries, Finset.sum_range_succ', add_comm _ (Nat.cast _),
      coeff_coloredMotzkinSeries]
    suffices htail : PowerSeries.coeff n
          (coloredMotzkinRowSumSeries R ℓ α β * coloredMotzkinSeries R ℓ β β 0) =
        ∑ m ∈ Finset.range (n + 1), (coloredMotzkinCount ℓ α β (n + 1) (m + 1) : R) by
      rw [htail, add_sub_cancel_right]
    have htrunc : PowerSeries.coeff n
          (coloredMotzkinRowSumSeries R ℓ α β * coloredMotzkinSeries R ℓ β β 0) =
        PowerSeries.coeff n
          ((∑ m ∈ Finset.range (n + 1), coloredMotzkinSeries R ℓ α β m) *
            coloredMotzkinSeries R ℓ β β 0) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp1 : p.1 ≤ n := (Finset.mem_antidiagonal.mp hp) ▸ Nat.le_add_right p.1 p.2
      congr 1
      rw [coeff_coloredMotzkinRowSumSeries, map_sum]
      simp only [coeff_coloredMotzkinSeries]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp1)) fun m _ hm ↦ ?_
      simp only [Finset.mem_range, not_lt] at hm
      rw [coloredMotzkinCount_eq_zero_of_lt ℓ α β hm, Nat.cast_zero]
    rw [htrunc, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hstep : coloredMotzkinSeries R ℓ α β (m + 1) =
        PowerSeries.X * (coloredMotzkinSeries R ℓ α β m * coloredMotzkinSeries R ℓ β β 0) := by
      rw [coloredMotzkinSeries_eq_X_pow_mul R ℓ α β (m + 1),
        coloredMotzkinSeries_eq_X_pow_mul R ℓ α β m, pow_succ', pow_succ']
      ring
    have hc := congrArg (PowerSeries.coeff (n + 1)) hstep
    rw [coeff_coloredMotzkinSeries, PowerSeries.coeff_succ_X_mul] at hc
    exact hc.symm

/-- Quotient form of the row-sum generating function:
$\sum_{m=0}^\infty M_m^\ell(\vec{\alpha}, \vec{\beta}, t) =
M_0^\ell(\vec{\alpha}, \vec{\beta}, t) \cdot
(1 - t M_0^\ell(\vec{\beta}, \vec{\beta}, t))^{-1}$. -/
theorem coloredMotzkinRowSumSeries_eq_mul_invOfUnit (R : Type*) [CommRing R] (ℓ : ℕ)
    (α β : Fin ℓ → ℕ) :
    coloredMotzkinRowSumSeries R ℓ α β =
      coloredMotzkinSeries R ℓ α β 0 *
        PowerSeries.invOfUnit (1 - PowerSeries.X * coloredMotzkinSeries R ℓ β β 0) 1 := by
  have hconst : PowerSeries.constantCoeff (1 - PowerSeries.X * coloredMotzkinSeries R ℓ β β 0) =
      ((1 : Rˣ) : R) := by simp
  calc
    coloredMotzkinRowSumSeries R ℓ α β
        = coloredMotzkinRowSumSeries R ℓ α β *
            ((1 - PowerSeries.X * coloredMotzkinSeries R ℓ β β 0) *
              PowerSeries.invOfUnit (1 - PowerSeries.X * coloredMotzkinSeries R ℓ β β 0) 1) := by
          rw [PowerSeries.mul_invOfUnit _ 1 hconst, mul_one]
    _ = (coloredMotzkinRowSumSeries R ℓ α β *
            (1 - PowerSeries.X * coloredMotzkinSeries R ℓ β β 0)) *
          PowerSeries.invOfUnit (1 - PowerSeries.X * coloredMotzkinSeries R ℓ β β 0) 1 := by
          ring
    _ = coloredMotzkinSeries R ℓ α β 0 *
          PowerSeries.invOfUnit (1 - PowerSeries.X * coloredMotzkinSeries R ℓ β β 0) 1 := by
          rw [coloredMotzkinRowSumSeries_mul_one_sub]

/-- Coefficientwise agreement between the row-sum series and the truncated sum of column
generating series $\sum_{m=0}^{N-1} M_m^\ell(\vec{\alpha}, \vec{\beta}, t)$ for `n < N`. -/
theorem coeff_coloredMotzkinRowSumSeries_eq_coeff_sum (R : Type*) [Semiring R] (ℓ : ℕ)
    (α β : Fin ℓ → ℕ) {n N : ℕ} (hn : n < N) :
    PowerSeries.coeff n (coloredMotzkinRowSumSeries R ℓ α β) =
      PowerSeries.coeff n (∑ m ∈ Finset.range N, coloredMotzkinSeries R ℓ α β m) := by
  rw [coeff_coloredMotzkinRowSumSeries, map_sum]
  simp only [coeff_coloredMotzkinSeries, ← Nat.cast_sum]
  congr 1
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hn)) fun m _ hm ↦ ?_
  simp only [Finset.mem_range, not_lt] at hm
  exact coloredMotzkinCount_eq_zero_of_lt ℓ α β hm

/-- Coefficientwise geometric-series expansion of the row-sum series:
$[t^n] \sum_{m=0}^\infty M_m^\ell(\vec{\alpha}, \vec{\beta}, t) =
[t^n]\bigl(M_0^\ell(\vec{\alpha}, \vec{\beta}, t) \sum_{m=0}^{N-1}
(t M_0^\ell(\vec{\beta}, \vec{\beta}, t))^m\bigr)$ for `n < N`. -/
theorem coeff_coloredMotzkinRowSumSeries_eq_coeff_geom_sum (R : Type*) [CommRing R] (ℓ : ℕ)
    (α β : Fin ℓ → ℕ) {n N : ℕ} (hn : n < N) :
    PowerSeries.coeff n (coloredMotzkinRowSumSeries R ℓ α β) =
      PowerSeries.coeff n
        (coloredMotzkinSeries R ℓ α β 0 *
          ∑ m ∈ Finset.range N,
            (PowerSeries.X * coloredMotzkinSeries R ℓ β β 0) ^ m) := by
  rw [coeff_coloredMotzkinRowSumSeries_eq_coeff_sum R ℓ α β hn, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coloredMotzkinSeries_eq_X_pow_mul R ℓ α β m, mul_pow]
  ring

/-! ### Classical Order-1 Riordan Array Specialization -/

/-- At order `ℓ = 1`, `motzkinASeries R 1 (fun _ ↦ b) = 1 + b t + t^2`. -/
theorem motzkinASeries_one (R : Type*) [Semiring R] (b : ℕ) :
    motzkinASeries R 1 (fun _ ↦ b) =
      1 + PowerSeries.C (b : R) * PowerSeries.X + PowerSeries.X ^ 2 := by
  rw [motzkinASeries_def, Fin.sum_univ_one]
  simp

/-- At order `ℓ = 1`, `motzkinZSeries R 1 (fun _ ↦ a) = a + t`. -/
theorem motzkinZSeries_one (R : Type*) [Semiring R] (a : ℕ) :
    motzkinZSeries R 1 (fun _ ↦ a) = PowerSeries.C (a : R) + PowerSeries.X := by
  rw [motzkinZSeries_def, Fin.sum_univ_one]
  simp

/-- Classical `(a, b)`-colored Motzkin numbers agree entrywise with the proper Riordan array
determined by `A(t) = 1 + b t + t^2` and `Z(t) = a + t`. -/
theorem classicalColoredMotzkinCount_eq_riordanArray_entry (R : Type*) [CommRing R]
    (a b n m : ℕ) :
    (classicalColoredMotzkinCount a b n m : R) =
      (RiordanArray.ofAZSequences 1
        ⟨1 + PowerSeries.C (b : R) * PowerSeries.X + PowerSeries.X ^ 2, by simp⟩
        (PowerSeries.C (a : R) + PowerSeries.X)).entry n m := by
  rw [classicalColoredMotzkinCount_def, coloredMotzkinCount_eq_riordanArray_entry,
    motzkinRiordanArray_def]
  simp [motzkinASeries_one, motzkinZSeries_one]

end Papers.arxiv_2012_14947
