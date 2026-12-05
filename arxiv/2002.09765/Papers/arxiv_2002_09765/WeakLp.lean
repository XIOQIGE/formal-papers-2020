module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Nava-Tudela, "Predictive refinement
   methodology for compressed sensing imaging", arXiv:2002.09765 (v1),
   https://arxiv.org/abs/2002.09765. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The Weak-`ℓᵖ` Quasi-Norm and Ordering Operator on `ℝⁿ`

This module formalizes Section 2.1 of Alfredo Nava-Tudela,
*"Predictive refinement methodology for compressed sensing imaging"*, `arXiv:2002.09765v1`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All vector operations are stated on `EuclideanSpace ℝ (Fin n)` and bridged to
`MeasureTheory.eLorentzNorm` at secondary exponent `∞` with `MeasureTheory.Measure.count`.
-/

@[expose] public section

noncomputable section

open Finset Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2002_09765

/-! ### Nondecreasing magnitude rearrangement -/

/-- Stable permutation sorting `i ↦ |x i|` on `Fin n` in nondecreasing order via `Tuple.sort`. -/
def absSortPerm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i : Fin n ↦ |x i|)

/-- Definitional unfolding of `absSortPerm`. -/
theorem absSortPerm_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    absSortPerm x = Tuple.sort (fun i : Fin n ↦ |x i|) := rfl

/-- Ordering operator `Ω : ℝⁿ → ℝⁿ` rearranging `|x_i|` in nondecreasing order. -/
def ordering {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ |x (absSortPerm x i)|)

/-- Definitional unfolding of `ordering`. -/
theorem ordering_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ordering x = WithLp.toLp 2 (fun i : Fin n ↦ |x (absSortPerm x i)|) := rfl

/-- Coordinate evaluation of `ordering x` at `i : Fin n`. -/
@[simp] theorem ordering_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ordering x i = |x (absSortPerm x i)| := rfl

/-- The coordinates of `ordering x` form a nondecreasing tuple on `Fin n`. -/
theorem monotone_ordering {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Monotone (fun i : Fin n ↦ ordering x i) := Tuple.monotone_sort (fun i : Fin n ↦ |x i|)

/-- Every coordinate of `ordering x` is nonnegative. -/
theorem ordering_apply_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ ordering x i := abs_nonneg _

/-- Taking the absolute value of a coordinate of `ordering x` is idempotent. -/
theorem abs_ordering_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |ordering x i| = ordering x i := abs_of_nonneg (ordering_apply_nonneg x i)

/-- `y = ordering x` holds if and only if `y` is a monotone permutation of `i ↦ |x i|`. -/
theorem eq_ordering_iff_exists_perm_and_monotone {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} :
    y = ordering x ↔ (∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, y i = |x (σ i)|) ∧
      Monotone (fun i : Fin n ↦ y i) := by
  refine ⟨fun h ↦ h ▸ ⟨⟨absSortPerm x, fun _ ↦ rfl⟩, monotone_ordering x⟩, ?_⟩
  rintro ⟨⟨σ, hσ⟩, hmono⟩
  have hcomp : ((fun i : Fin n ↦ |x i|) ∘ σ) = fun i : Fin n ↦ y i := funext fun i ↦ (hσ i).symm
  have huniq := Tuple.unique_monotone (f := fun i : Fin n ↦ |x i|)
    (hcomp.symm ▸ hmono) (Tuple.monotone_sort (fun i : Fin n ↦ |x i|))
  ext i; exact (hσ i).trans (congr_fun huniq i)

/-- Unique existence of a monotone permutation of `i ↦ |x i|`, given by `ordering x`. -/
theorem existsUnique_monotone_perm_abs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∃! y : EuclideanSpace ℝ (Fin n),
      (∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, y i = |x (σ i)|) ∧
        Monotone (fun i : Fin n ↦ y i) :=
  ⟨ordering x, eq_ordering_iff_exists_perm_and_monotone.1 rfl,
    fun _ hy ↦ eq_ordering_iff_exists_perm_and_monotone.2 hy⟩

/-- The ordering of the zero vector is zero. -/
@[simp] theorem ordering_zero {n : ℕ} : ordering (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i; simp

/-- Positive homogeneity of `ordering` with respect to scalar multiplication. -/
theorem ordering_smul {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ordering (α • x) = |α| • ordering x :=
  (eq_ordering_iff_exists_perm_and_monotone.2
    ⟨⟨absSortPerm x, fun i ↦ by simp [abs_mul]⟩,
      fun _ _ hij ↦ mul_le_mul_of_nonneg_left (monotone_ordering x hij) (abs_nonneg α)⟩).symm

/-- Summing any function `g` across `ordering x` agrees with summing `g |x i|`. -/
theorem sum_ordering_comp {n : ℕ} {β : Type*} [AddCommMonoid β]
    (x : EuclideanSpace ℝ (Fin n)) (g : ℝ → β) :
    ∑ i : Fin n, g (ordering x i) = ∑ i : Fin n, g |x i| :=
  Equiv.sum_comp (absSortPerm x) (fun i ↦ g |x i|)

/-- Preservation of `ℓᵖ` power sums under `ordering`. -/
theorem sum_ordering_rpow {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    ∑ i : Fin n, |ordering x i| ^ p = ∑ i : Fin n, |x i| ^ p := by
  simp_rw [abs_ordering_apply]; exact sum_ordering_comp x (fun t ↦ t ^ p)

/-- Preservation of Euclidean `ℓ²` norm under `ordering`. -/
@[simp] theorem norm_ordering {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ‖ordering x‖ = ‖x‖ := by
  have h := sum_ordering_comp x (fun t ↦ t ^ 2); simp only [sq_abs] at h
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; simpa using congrArg Real.sqrt h

/-- On `EuclideanSpace ℝ (Fin 2)` at `x = (1, 1)`, no permutation `y` of `i ↦ |x i|` satisfies
`∀ i j, y i ≤ y j ↔ i ≤ j`. -/
theorem not_exists_perm_abs_le_iff_le :
    ¬ ∃ y : EuclideanSpace ℝ (Fin 2),
      (∃ σ : Equiv.Perm (Fin 2),
        ∀ i : Fin 2, y i = |(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) (σ i)|) ∧
      (∀ i j : Fin 2, y i ≤ y j ↔ i ≤ j) := by
  rintro ⟨y, ⟨σ, hσ⟩, hiff⟩
  have hconst : ∀ k : Fin 2, (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) k = 1 :=
    fun k ↦ by fin_cases k <;> rfl
  exact absurd ((hiff 1 0).1 (by rw [hσ 1, hσ 0, hconst, hconst])) (by decide)

/-- On `EuclideanSpace ℝ (Fin 2)` at `x = (1, 1)`, the literal non-bijective pair of conditions
`(∀ i, ∃ j, |x i| = y j) ∧ (∀ i j, y i ≤ y j ↔ i ≤ j)` admits distinct solutions `(1, 2)` and
`(1, 3)`. -/
theorem exists_ne_literal_ordering_spec :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let y₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 3]
    y₁ ≠ y₂ ∧
      ((∀ i : Fin 2, ∃ j : Fin 2, |x i| = y₁ j) ∧ (∀ i j : Fin 2, y₁ i ≤ y₁ j ↔ i ≤ j)) ∧
      ((∀ i : Fin 2, ∃ j : Fin 2, |x i| = y₂ j) ∧ (∀ i j : Fin 2, y₂ i ≤ y₂ j ↔ i ≤ j)) := by
  refine ⟨fun h ↦ ?_, ⟨fun i ↦ ⟨0, ?_⟩, fun i j ↦ ?_⟩, ⟨fun i ↦ ⟨0, ?_⟩, fun i j ↦ ?_⟩⟩
  · have h1 : (2 : ℝ) = 3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; norm_num at h1
  · fin_cases i <;> norm_num [PiLp.toLp_apply]
  · fin_cases i <;> fin_cases j <;> norm_num [PiLp.toLp_apply]
  · fin_cases i <;> norm_num [PiLp.toLp_apply]
  · fin_cases i <;> fin_cases j <;> norm_num [PiLp.toLp_apply]

/-! ### Exceedance count, weak-`ℓᵖ` quasi-norm, and Lorentz space bridge -/

/-- Exceedance counting function `N(ε, x) = #{j : |x_j| > ε}` on `EuclideanSpace ℝ (Fin n)`. -/
def exceedanceCount {n : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ ε < |x j|).card

/-- Definitional unfolding of `exceedanceCount`. -/
theorem exceedanceCount_def {n : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    exceedanceCount ε x = (Finset.univ.filter fun j : Fin n ↦ ε < |x j|).card := rfl

/-- Rearrangement invariance of the exceedance count: `N(ε, Ω(x)) = N(ε, x)`. -/
@[simp] theorem exceedanceCount_ordering {n : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    exceedanceCount ε (ordering x) = exceedanceCount ε x := by
  rw [exceedanceCount_def, exceedanceCount_def]
  refine Finset.card_bij (fun i _ ↦ absSortPerm x i) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ (absSortPerm x).injective h) fun j hj ↦
      ⟨(absSortPerm x).symm j, by simpa using hj, (absSortPerm x).apply_symm_apply j⟩

/-- Chebyshev upper bound `N(ε, x) ε^p ≤ ∑_i |x_i|^p` for `0 < p` and `0 < ε`. -/
theorem exceedanceCount_mul_rpow_le_sum {n : ℕ} {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    (exceedanceCount ε x : ℝ) * ε ^ p ≤ ∑ i : Fin n, |x i| ^ p := by
  calc (exceedanceCount ε x : ℝ) * ε ^ p
      = ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ ε < |x j|), ε ^ p := by
          rw [exceedanceCount_def, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ε < |x j|), |x j| ^ p :=
          Finset.sum_le_sum fun j hj ↦
            Real.rpow_le_rpow hε.le (Finset.mem_filter.1 hj).2.le hp.le
    _ ≤ ∑ i : Fin n, |x i| ^ p :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ Real.rpow_nonneg (abs_nonneg (x i)) p

/-- For `0 < p`, `{N(ε, x) ε^p | ε > 0}` is bounded above in `ℝ` by `∑_i |x_i|^p`. -/
theorem bddAbove_exceedanceCount_mul_rpow {n : ℕ} {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun ε : ℝ ↦ (exceedanceCount ε x : ℝ) * ε ^ p) '' Set.Ioi 0) :=
  ⟨∑ i : Fin n, |x i| ^ p, by rintro _ ⟨ε, hε, rfl⟩; exact exceedanceCount_mul_rpow_le_sum hp hε x⟩

/-- Weak-`ℓᵖ` quasi-norm `‖x‖_{wℓᵖ} = (sup_{ε > 0} N(ε, x) ε^p)^{1/p}` on
`EuclideanSpace ℝ (Fin n)`. -/
def weakLpNorm {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (sSup ((fun ε : ℝ ↦ (exceedanceCount ε x : ℝ) * ε ^ p) '' Set.Ioi 0)) ^ (1 / p)

/-- Definitional unfolding of `weakLpNorm`. -/
theorem weakLpNorm_def {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    weakLpNorm p x =
      (sSup ((fun ε : ℝ ↦ (exceedanceCount ε x : ℝ) * ε ^ p) '' Set.Ioi 0)) ^ (1 / p) := rfl

/-- Rearrangement invariance of `weakLpNorm`: `‖Ω(x)‖_{wℓᵖ} = ‖x‖_{wℓᵖ}`. -/
@[simp] theorem weakLpNorm_ordering {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    weakLpNorm p (ordering x) = weakLpNorm p x := by
  simp only [weakLpNorm_def, exceedanceCount_ordering]

/-- For `0 < p`, raising `weakLpNorm p x` to the `p`-th power recovers `sup_{ε > 0} N(ε, x) ε^p`. -/
theorem weakLpNorm_rpow {n : ℕ} {p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin n)) :
    weakLpNorm p x ^ p = sSup ((fun ε : ℝ ↦ (exceedanceCount ε x : ℝ) * ε ^ p) '' Set.Ioi 0) := by
  have hnonneg : 0 ≤ sSup ((fun ε : ℝ ↦ (exceedanceCount ε x : ℝ) * ε ^ p) '' Set.Ioi 0) :=
    Real.sSup_nonneg (by rintro _ ⟨ε, hε : 0 < ε, rfl⟩; positivity)
  rw [weakLpNorm_def, ← Real.rpow_mul hnonneg, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Bridge identifying `weakLpNorm p x` for `0 < p` with the counting-measure weak-`L^p` Lorentz
functional `MeasureTheory.eLorentzNorm (fun i ↦ x i) (ENNReal.ofReal p) ∞ Measure.count`. -/
theorem weakLpNorm_eq_toReal_eLorentzNorm {n : ℕ} {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin n)) :
    weakLpNorm p x =
      (MeasureTheory.eLorentzNorm (fun i : Fin n ↦ x i)
        (ENNReal.ofReal p) ∞ MeasureTheory.Measure.count).toReal := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hqinv : (q⁻¹).toReal = 1 / p := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, one_div]
  have hterm : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t *
          MeasureTheory.Measure.count {j : Fin n | ENNReal.ofReal t < ‖x j‖ₑ} ^ (q⁻¹).toReal =
        ENNReal.ofReal (((exceedanceCount t x : ℝ) * t ^ p) ^ (1 / p)) := fun t ht ↦ by
    have hset : {j : Fin n | ENNReal.ofReal t < ‖x j‖ₑ} =
        ↑(Finset.univ.filter fun j : Fin n ↦ t < |x j|) := by
      ext j; simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and,
        ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
    rw [hset, MeasureTheory.Measure.count_apply_finset, hqinv, ← exceedanceCount_def,
      ← ENNReal.ofReal_natCast (exceedanceCount t x),
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
      ← ENNReal.ofReal_mul ht.le, Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg ht.le p),
      ← Real.rpow_mul ht.le, mul_one_div_cancel hp.ne', Real.rpow_one, mul_comm]
  let L := MeasureTheory.eLorentzNorm (fun i : Fin n ↦ x i) q ∞ MeasureTheory.Measure.count
  have hL_eq : L = ⨆ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (((exceedanceCount t x : ℝ) * t ^ p) ^ (1 / p)) := by
    dsimp only [L]
    rw [MeasureTheory.eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 ENNReal.ofReal_ne_top]
    exact iSup_congr fun t ↦ iSup_congr fun ht ↦ hterm t ht
  have hL_le : L ≤ ENNReal.ofReal (weakLpNorm p x) := by
    rw [hL_eq]; refine iSup₂_le fun t (ht : 0 < t) ↦ ENNReal.ofReal_le_ofReal ?_
    exact Real.rpow_le_rpow (by positivity)
      (le_csSup (bddAbove_exceedanceCount_mul_rpow hp x) (Set.mem_image_of_mem _ ht))
      (by positivity)
  have hL_ne_top : L ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL_le
  have hnonneg : 0 ≤ sSup ((fun ε : ℝ ↦ (exceedanceCount ε x : ℝ) * ε ^ p) '' Set.Ioi 0) :=
    Real.sSup_nonneg (by rintro _ ⟨ε, hε : 0 < ε, rfl⟩; positivity)
  refine le_antisymm ?_ ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hL_le).trans_eq
    (ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _)))
  have hsSup_le :
      sSup ((fun ε : ℝ ↦ (exceedanceCount ε x : ℝ) * ε ^ p) '' Set.Ioi 0) ≤ L.toReal ^ p := by
    refine csSup_le (Set.nonempty_Ioi.image _) ?_
    rintro _ ⟨t, ht : 0 < t, rfl⟩
    have hr := Real.rpow_le_rpow (by positivity)
      ((ENNReal.ofReal_le_iff_le_toReal hL_ne_top).1 (hL_eq ▸ le_iSup₂_of_le t ht le_rfl)) hp.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one] at hr
  exact (Real.rpow_le_rpow hnonneg hsSup_le (by positivity)).trans_eq
    (by rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one])

/-! ### Finite maximum computation and minimal maximizer index -/

/-- Upper-tail count `#{j : y_j ≥ y_i}` of entries of `y` at least `y i`. -/
def tailGeCount {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ y i ≤ y j).card

/-- Definitional unfolding of `tailGeCount`. -/
theorem tailGeCount_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    tailGeCount y i = (Finset.univ.filter fun j : Fin n ↦ y i ≤ y j).card := rfl

private lemma tailGeCount_pos {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 < tailGeCount y i := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, le_rfl⟩⟩

/-- Exact computation of `‖x‖_{wℓᵖ}^p` as `max_i #{j : y_j ≥ y_i} y_i^p` on `y = ordering x` for
`[NeZero n]` and `0 < p`. -/
theorem weakLpNorm_rpow_eq_max {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin n)) :
    weakLpNorm p x ^ p = Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n ↦ (tailGeCount (ordering x) i : ℝ) * ordering x i ^ p) := by
  set y := ordering x
  have hy_abs : ∀ j : Fin n, |y j| = y j := abs_ordering_apply x
  rw [← weakLpNorm_ordering p x, weakLpNorm_rpow hp y]
  have h0_le_M : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n ↦ (tailGeCount y i : ℝ) * y i ^ p) :=
    le_trans (by have := ordering_apply_nonneg x (0 : Fin n); positivity)
      (Finset.le_sup' (fun i : Fin n ↦ (tailGeCount y i : ℝ) * y i ^ p) (Finset.mem_univ 0))
  refine le_antisymm (csSup_le (Set.nonempty_Ioi.image _) ?_)
    (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
  · rintro _ ⟨ε, hε : 0 < ε, rfl⟩
    set Sε := Finset.univ.filter fun j : Fin n ↦ ε < |y j|
    by_cases hS : Sε.Nonempty
    · let k := Sε.min' hS
      have hk : ε < y k := hy_abs k ▸ (Finset.mem_filter.1 (Finset.min'_mem Sε hS)).2
      have hcard : exceedanceCount ε y ≤ tailGeCount y k := Finset.card_le_card fun j hj ↦
        Finset.mem_filter.2 ⟨Finset.mem_univ j, monotone_ordering x (Finset.min'_le Sε j hj)⟩
      exact (mul_le_mul (Nat.cast_le.2 hcard) (Real.rpow_le_rpow hε.le hk.le hp.le)
        (by positivity) (by positivity)).trans
        (Finset.le_sup' (fun i : Fin n ↦ (tailGeCount y i : ℝ) * y i ^ p) (Finset.mem_univ k))
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      simpa [show exceedanceCount ε y = 0 from Finset.card_eq_zero.2 hS] using h0_le_M
  · rcases eq_or_lt_of_le (ordering_apply_nonneg x i) with hy0 | hy_pos
    · rw [← hy0, Real.zero_rpow hp.ne', mul_zero]
      exact Real.sSup_nonneg (by rintro _ ⟨ε, hε : 0 < ε, rfl⟩; positivity)
    · set Slt := Finset.univ.filter fun j : Fin n ↦ y j < y i
      let δ : ℝ := if h : Slt.Nonempty then Slt.sup' h (fun j ↦ y j) else 0
      have hδ_nonneg : 0 ≤ δ := by
        dsimp only [δ]; split_ifs with h
        · obtain ⟨j, hj⟩ := h; exact (ordering_apply_nonneg x j).trans (Finset.le_sup' _ hj)
        · exact le_rfl
      have hδ_lt : δ < y i := by
        dsimp only [δ]; split_ifs with h
        · exact (Finset.sup'_lt_iff h).2 fun j hj ↦ (Finset.mem_filter.1 hj).2
        · exact hy_pos
      refine le_of_forall_lt fun c hc ↦ ?_
      rcases le_or_gt c 0 with hc0 | hc_pos
      · have hi_mem : i ∈ Finset.univ.filter (fun j : Fin n ↦ y i / 2 < |y j|) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ i, by rw [hy_abs]; linarith⟩
        have hpos_val : 0 < (exceedanceCount (y i / 2) y : ℝ) * (y i / 2) ^ p :=
          mul_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, hi_mem⟩))
            (Real.rpow_pos_of_pos (half_pos hy_pos) p)
        exact (hc0.trans_lt hpos_val).trans_le (le_csSup
          (bddAbove_exceedanceCount_mul_rpow hp y) (Set.mem_image_of_mem _ (half_pos hy_pos)))
      · have hA_pos : 0 < (tailGeCount y i : ℝ) := Nat.cast_pos.2 (tailGeCount_pos y i)
        have hbase_lt : (c / (tailGeCount y i : ℝ)) ^ (1 / p) < y i := by
          have hdiv_lt := (div_lt_iff₀ hA_pos).2 (mul_comm (tailGeCount y i : ℝ) (y i ^ p) ▸ hc)
          have hr := Real.rpow_lt_rpow (by positivity) hdiv_lt (one_div_pos.2 hp)
          rwa [← Real.rpow_mul hy_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one] at hr
        set b := max δ ((c / (tailGeCount y i : ℝ)) ^ (1 / p))
        have hb_lt : b < y i := max_lt hδ_lt hbase_lt
        set ε := (b + y i) / 2
        have hb_ε : b < ε := by dsimp [ε]; linarith
        have hε_yi : ε < y i := by dsimp [ε]; linarith
        have hδ_ε : δ < ε := (le_max_left _ _).trans_lt hb_ε
        have hexc_eq : exceedanceCount ε y = tailGeCount y i := by
          rw [exceedanceCount_def, tailGeCount_def]; congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hy_abs]
          refine ⟨fun hlt ↦ le_of_not_gt fun hj_lt ↦ ?_, fun hle ↦ hε_yi.trans_le hle⟩
          have hj_mem : j ∈ Slt := Finset.mem_filter.2 ⟨Finset.mem_univ j, hj_lt⟩
          have hj_le_δ : y j ≤ δ := by
            dsimp only [δ]; split_ifs with h
            · exact Finset.le_sup' (fun k ↦ y k) hj_mem
            · exact (h ⟨j, hj_mem⟩).elim
          exact not_lt_of_ge (hj_le_δ.trans hδ_ε.le) hlt
        have h2 := Real.rpow_lt_rpow (by positivity) ((le_max_right _ _).trans_lt hb_ε) hp
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one,
          div_lt_iff₀ hA_pos, mul_comm, ← hexc_eq] at h2
        exact h2.trans_le (le_csSup (bddAbove_exceedanceCount_mul_rpow hp y)
          (Set.mem_image_of_mem _ (hδ_nonneg.trans_lt hδ_ε)))

/-- Companion rectangle-area identity `sup'_i #{j : y_j ≥ y_i} y_i^p = sup'_i (n - i.1) y_i^p`. -/
theorem sup_tailGeCount_ordering_eq_sup_sub {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin n ↦ (tailGeCount (ordering x) i : ℝ) * ordering x i ^ p) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin n ↦ ((n - i.1 : ℕ) : ℝ) * ordering x i ^ p) := by
  let y := ordering x
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
    (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
  · have hne : (Finset.univ.filter fun k : Fin n ↦ y k = y i).Nonempty :=
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩
    let i₀ := (Finset.univ.filter fun k : Fin n ↦ y k = y i).min' hne
    have hyi₀ : y i₀ = y i := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    have htail : tailGeCount y i = n - i₀.1 := by
      rw [← Fin.card_Ici i₀, tailGeCount_def]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
      refine ⟨fun hij ↦ le_of_not_gt fun hji₀ ↦ ?_,
        fun hi₀j ↦ hyi₀ ▸ monotone_ordering x hi₀j⟩
      have hji : y j = y i := ((monotone_ordering x hji₀.le).trans_eq hyi₀).antisymm hij
      exact not_le_of_gt hji₀
        (Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hji⟩))
    rw [htail, ← hyi₀]
    exact Finset.le_sup' (fun k : Fin n ↦ ((n - k.1 : ℕ) : ℝ) * y k ^ p) (Finset.mem_univ i₀)
  · have hsub : n - i.1 ≤ tailGeCount y i := by
      rw [← Fin.card_Ici i, tailGeCount_def]
      exact Finset.card_le_card fun j hj ↦
        Finset.mem_filter.2 ⟨Finset.mem_univ j, monotone_ordering x (Finset.mem_Ici.1 hj)⟩
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hsub)
      (Real.rpow_nonneg (ordering_apply_nonneg x i) p)).trans
      (Finset.le_sup' (fun k : Fin n ↦ (tailGeCount y k : ℝ) * y k ^ p) (Finset.mem_univ i))

/-- Companion maximum formula `weakLpNorm p x ^ p = max_i (n - i.1) (ordering x i)^p` for
`[NeZero n]` and `0 < p`. -/
theorem weakLpNorm_rpow_eq_max_sub {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin n)) :
    weakLpNorm p x ^ p = Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n ↦ ((n - i.1 : ℕ) : ℝ) * ordering x i ^ p) :=
  (weakLpNorm_rpow_eq_max hp x).trans (sup_tailGeCount_ordering_eq_sup_sub x p)

/-- Nonemptiness of the maximizer `Finset` defining `iStar`. -/
theorem nonempty_filter_eq_sup_tailGeCount {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    (Finset.univ.filter fun i : Fin n ↦
      (tailGeCount (ordering x) i : ℝ) * ordering x i ^ p =
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin n ↦ (tailGeCount (ordering x) j : ℝ) * ordering x j ^ p)).Nonempty := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin n ↦ (tailGeCount (ordering x) j : ℝ) * ordering x j ^ p)
  exact ⟨i, Finset.mem_filter.2 ⟨hi, hmax.symm⟩⟩

/-- Minimal index `i_⋆(x, p) : Fin n` maximizing `(tailGeCount (ordering x) i) * (ordering x i)^p`
over `Fin n`. -/
def iStar {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (p : ℝ) [NeZero n] : Fin n :=
  (Finset.univ.filter fun i : Fin n ↦
    (tailGeCount (ordering x) i : ℝ) * ordering x i ^ p =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n ↦ (tailGeCount (ordering x) j : ℝ) * ordering x j ^ p)).min'
    (nonempty_filter_eq_sup_tailGeCount x p)

/-- Definitional unfolding of `iStar`. -/
theorem iStar_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (p : ℝ) [NeZero n] :
    iStar x p = (Finset.univ.filter fun i : Fin n ↦
      (tailGeCount (ordering x) i : ℝ) * ordering x i ^ p =
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin n ↦ (tailGeCount (ordering x) j : ℝ) * ordering x j ^ p)).min'
      (nonempty_filter_eq_sup_tailGeCount x p) := rfl

/-- `iStar x p` achieves `sup'_j (tailGeCount (ordering x) j) * (ordering x j)^p` for all `p`. -/
theorem iStar_spec_sup' {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    (tailGeCount (ordering x) (iStar x p) : ℝ) * ordering x (iStar x p) ^ p =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n ↦ (tailGeCount (ordering x) j : ℝ) * ordering x j ^ p) :=
  (Finset.mem_filter.1 (Finset.min'_mem _ (nonempty_filter_eq_sup_tailGeCount x p))).2

/-- Every index `i : Fin n` has rectangle area bounded above by that at `iStar x p`. -/
theorem mul_rpow_le_iStar {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) (p : ℝ) (i : Fin n) :
    (tailGeCount (ordering x) i : ℝ) * ordering x i ^ p ≤
      (tailGeCount (ordering x) (iStar x p) : ℝ) * ordering x (iStar x p) ^ p :=
  (iStar_spec_sup' x p).symm ▸ Finset.le_sup'
    (fun j : Fin n ↦ (tailGeCount (ordering x) j : ℝ) * ordering x j ^ p) (Finset.mem_univ i)

/-- For `0 < p`, `(tailGeCount (ordering x) (iStar x p)) * (ordering x (iStar x p))^p` equals
`weakLpNorm p x ^ p`. -/
theorem iStar_spec {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) {p : ℝ} (hp : 0 < p) :
    (tailGeCount (ordering x) (iStar x p) : ℝ) * ordering x (iStar x p) ^ p =
      weakLpNorm p x ^ p :=
  (iStar_spec_sup' x p).trans (weakLpNorm_rpow_eq_max hp x).symm

/-- Minimality of `iStar x p` among all maximizers of `weakLpNorm p x ^ p` for `0 < p`. -/
theorem iStar_le_of_eq_max {n : ℕ} [NeZero n] {x : EuclideanSpace ℝ (Fin n)} {p : ℝ} (hp : 0 < p)
    {i : Fin n}
    (hi : (tailGeCount (ordering x) i : ℝ) * ordering x i ^ p = weakLpNorm p x ^ p) :
    iStar x p ≤ i :=
  Finset.min'_le _ i
    (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi.trans (weakLpNorm_rpow_eq_max hp x)⟩)

/-- Every index `i < iStar x p` satisfies `ordering x i < ordering x (iStar x p)`. -/
theorem ordering_lt_ordering_iStar {n : ℕ} [NeZero n] {x : EuclideanSpace ℝ (Fin n)} {p : ℝ}
    {i : Fin n} (hi : i < iStar x p) : ordering x i < ordering x (iStar x p) := by
  refine lt_of_le_of_ne (monotone_ordering x hi.le) fun heq ↦ ?_
  have htail : tailGeCount (ordering x) i = tailGeCount (ordering x) (iStar x p) := by
    simp only [tailGeCount_def, heq]
  have hmem : i ∈ Finset.univ.filter (fun k : Fin n ↦
      (tailGeCount (ordering x) k : ℝ) * ordering x k ^ p =
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin n ↦ (tailGeCount (ordering x) j : ℝ) * ordering x j ^ p)) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ i, by rw [htail, heq, iStar_spec_sup']⟩
  exact not_le_of_gt hi (Finset.min'_le _ i hmem)

/-- At `iStar x p`, `tailGeCount (ordering x) (iStar x p) = n - (iStar x p).1` (matching
`n - i_⋆ + 1` in 1-based indexing). -/
@[simp] theorem tailGeCount_ordering_iStar {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    tailGeCount (ordering x) (iStar x p) = n - (iStar x p).1 := by
  rw [← Fin.card_Ici (iStar x p), tailGeCount_def]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
  exact ⟨fun hij ↦ le_of_not_gt fun hji ↦ (ordering_lt_ordering_iStar hji).not_ge hij,
    fun hij ↦ monotone_ordering x hij⟩

/-- Explicit identity `(n - (iStar x p).1) * (ordering x (iStar x p))^p = weakLpNorm p x ^ p`
for `[NeZero n]` and `0 < p`. -/
theorem sub_iStar_mul_ordering_rpow_eq {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    {p : ℝ} (hp : 0 < p) :
    ((n - (iStar x p).1 : ℕ) : ℝ) * ordering x (iStar x p) ^ p = weakLpNorm p x ^ p := by
  rw [← tailGeCount_ordering_iStar x p, iStar_spec x hp]

/-! ### Quasi-norm properties, failure of the triangle inequality, and `ℓᵖ` domination -/

/-- Nonnegativity of `weakLpNorm p x` for all exponents `p : ℝ`. -/
theorem weakLpNorm_nonneg {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ weakLpNorm p x :=
  Real.rpow_nonneg (Real.sSup_nonneg (by rintro _ ⟨ε, hε : 0 < ε, rfl⟩; positivity)) _

/-- Power-form `ℓᵖ` domination: `weakLpNorm p x ^ p ≤ ∑_i |x_i|^p` for `0 < p`. -/
theorem weakLpNorm_rpow_le_sum_abs_rpow {n : ℕ} {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin n)) : weakLpNorm p x ^ p ≤ ∑ i : Fin n, |x i| ^ p := by
  rw [weakLpNorm_rpow hp x]; refine csSup_le (Set.nonempty_Ioi.image _) ?_
  rintro _ ⟨ε, hε, rfl⟩; exact exceedanceCount_mul_rpow_le_sum hp hε x

/-- Domination of the weak-`ℓᵖ` quasi-norm by `(∑_i |x_i|^p)^{1/p}` for `0 < p`. -/
theorem weakLpNorm_le_lpNorm {n : ℕ} {p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin n)) :
    weakLpNorm p x ≤ (∑ i : Fin n, |x i| ^ p) ^ (1 / p) :=
  Real.rpow_le_rpow (Real.sSup_nonneg (by rintro _ ⟨ε, hε : 0 < ε, rfl⟩; positivity))
    (weakLpNorm_rpow hp x ▸ weakLpNorm_rpow_le_sum_abs_rpow hp x) (by positivity)

/-- Domination of `weakLpNorm p x` by `‖WithLp.toLp (ENNReal.ofReal p) (fun i ↦ x i)‖`
for `0 < p`. -/
theorem weakLpNorm_le_norm_toLp {n : ℕ} {p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin n)) :
    weakLpNorm p x ≤ ‖WithLp.toLp (ENNReal.ofReal p) (fun i : Fin n ↦ x i)‖ := by
  have hp_toReal : 0 < (ENNReal.ofReal p).toReal := by simpa [ENNReal.toReal_ofReal hp.le]
  rw [PiLp.norm_eq_sum hp_toReal, ENNReal.toReal_ofReal hp.le]
  simpa [Real.norm_eq_abs] using weakLpNorm_le_lpNorm hp x

/-- `weakLpNorm p 0 = 0` for every `0 < p`. -/
@[simp] theorem weakLpNorm_zero {n : ℕ} {p : ℝ} (hp : 0 < p) :
    weakLpNorm p (0 : EuclideanSpace ℝ (Fin n)) = 0 :=
  le_antisymm ((weakLpNorm_le_lpNorm hp 0).trans_eq
    (by simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]))
    (weakLpNorm_nonneg p 0)

/-- Positive definiteness of `weakLpNorm`: for `0 < p`, `weakLpNorm p x = 0 ↔ x = 0`. -/
theorem weakLpNorm_eq_zero_iff {n : ℕ} {p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin n)) :
    weakLpNorm p x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ hx ▸ weakLpNorm_zero hp⟩
  ext j; by_contra hj
  have hpos : 0 < |x j| := abs_pos.2 hj
  have hj_mem : j ∈ Finset.univ.filter (fun k : Fin n ↦ |x j| / 2 < |x k|) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ j, half_lt_self hpos⟩
  have hpos_val : 0 < (exceedanceCount (|x j| / 2) x : ℝ) * (|x j| / 2) ^ p :=
    mul_pos (Nat.cast_pos.2 (Finset.one_le_card.2 ⟨j, hj_mem⟩))
      (Real.rpow_pos_of_pos (half_pos hpos) p)
  have hle : (exceedanceCount (|x j| / 2) x : ℝ) * (|x j| / 2) ^ p ≤ weakLpNorm p x ^ p :=
    (weakLpNorm_rpow hp x).symm ▸ le_csSup (bddAbove_exceedanceCount_mul_rpow hp x)
      (Set.mem_image_of_mem _ (half_pos hpos))
  rw [h0, Real.zero_rpow hp.ne'] at hle; exact hpos_val.not_ge hle

/-- For `0 < p`, `0 < weakLpNorm p x ↔ x ≠ 0`. -/
theorem weakLpNorm_pos_iff {n : ℕ} {p : ℝ} (hp : 0 < p) {x : EuclideanSpace ℝ (Fin n)} :
    0 < weakLpNorm p x ↔ x ≠ 0 :=
  (weakLpNorm_nonneg p x).lt_iff_ne'.trans (weakLpNorm_eq_zero_iff hp x).not

/-- Positive homogeneity of `weakLpNorm` for `0 < p`:
`weakLpNorm p (α • x) = |α| * weakLpNorm p x`. -/
theorem weakLpNorm_smul {n : ℕ} {p : ℝ} (hp : 0 < p) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    weakLpNorm p (α • x) = |α| * weakLpNorm p x := by
  rw [weakLpNorm_eq_toReal_eLorentzNorm hp (α • x), weakLpNorm_eq_toReal_eLorentzNorm hp x]
  change (MeasureTheory.eLorentzNorm (α • fun i : Fin n ↦ x i)
    (ENNReal.ofReal p) ∞ MeasureTheory.Measure.count).toReal = _
  rw [MeasureTheory.eLorentzNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs]

/-- On `EuclideanSpace ℝ (Fin 1)`, `weakLpNorm p y = |y 0|` for every `0 < p`. -/
@[simp] theorem weakLpNorm_fin_one {p : ℝ} (hp : 0 < p) (y : EuclideanSpace ℝ (Fin 1)) :
    weakLpNorm p y = |y 0| := by
  refine le_antisymm ?_ ?_
  · have h1 := weakLpNorm_le_lpNorm hp y
    rwa [Fin.sum_univ_one, ← Real.rpow_mul (abs_nonneg (y 0)), mul_one_div_cancel hp.ne',
      Real.rpow_one] at h1
  · have hord0 : ordering y 0 = |y 0| := by
      rw [ordering_apply, Subsingleton.elim (absSortPerm y 0) 0]
    have hle : |y 0| ^ p ≤ weakLpNorm p y ^ p := by
      calc |y 0| ^ p = 1 * ordering y 0 ^ p := by rw [one_mul, hord0]
        _ ≤ (tailGeCount (ordering y) 0 : ℝ) * ordering y 0 ^ p :=
            mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 (tailGeCount_pos (ordering y) 0))
              (Real.rpow_nonneg (ordering_apply_nonneg y 0) p)
        _ ≤ weakLpNorm p y ^ p := (weakLpNorm_rpow_eq_max hp y).symm ▸ Finset.le_sup'
            (fun i : Fin 1 ↦ (tailGeCount (ordering y) i : ℝ) * ordering y i ^ p)
            (Finset.mem_univ 0)
    have hr := Real.rpow_le_rpow (by positivity) hle (one_div_nonneg.2 hp.le)
    rwa [← Real.rpow_mul (abs_nonneg (y 0)), ← Real.rpow_mul (weakLpNorm_nonneg p y),
      mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one] at hr

/-- For ambient dimension `n ≤ 1` and `0 < p`, `weakLpNorm p` satisfies the triangle inequality. -/
theorem weakLpNorm_add_le_of_le_one {n : ℕ} (hn : n ≤ 1) {p : ℝ} (hp : 0 < p)
    (x z : EuclideanSpace ℝ (Fin n)) :
    weakLpNorm p (x + z) ≤ weakLpNorm p x + weakLpNorm p z := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
  · rw [Subsingleton.elim x 0, Subsingleton.elim z 0, add_zero, weakLpNorm_zero hp, add_zero]
  · simp only [weakLpNorm_fin_one hp, PiLp.add_apply]; exact abs_add_le (x 0) (z 0)

/-- For `2 ≤ n` and `0 < p`, `weakLpNorm p` fails the triangle inequality. -/
theorem exists_weakLpNorm_add_gt {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) :
    ∃ x z : EuclideanSpace ℝ (Fin n),
      weakLpNorm p x + weakLpNorm p z < weakLpNorm p (x + z) := by
  let pad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin n) := fun v ↦
    WithLp.toLp 2 (fun j : Fin n ↦ if h : j.1 < 2 then v ⟨j.1, h⟩ else 0)
  have hpad_norm : ∀ v : EuclideanSpace ℝ (Fin 2), weakLpNorm p (pad v) = weakLpNorm p v := by
    intro v; simp only [weakLpNorm_def]; congr 2; refine Set.image_congr fun ε (hε : 0 < ε) ↦ ?_
    congr 2; rw [exceedanceCount_def, exceedanceCount_def]
    have hj_lt : ∀ j : Fin n, j ∈ Finset.univ.filter (fun j ↦ ε < |pad v j|) → j.1 < 2 := by
      intro j hj; by_contra hge
      have hjt := (Finset.mem_filter.1 hj).2; simp [pad, hge, not_lt_of_ge hε.le] at hjt
    refine Finset.card_bij (fun j hj ↦ (⟨j.1, hj_lt j hj⟩ : Fin 2)) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin 2 → ℕ) h)) fun k hk ↦
        ⟨⟨k.1, k.2.trans_le hn⟩, ?_, Fin.ext rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pad] at hj ⊢
      split_ifs at hj
      · exact hj
      · simp [not_lt_of_ge hε.le] at hj
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pad] at hk ⊢
      split_ifs with hlt
      · exact hk
      · exact (hlt k.2).elim
  let a : ℝ := (2 : ℝ) ^ (-(1 / p))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos two_pos _
  have hap : a ^ p = 2⁻¹ := by
    dsimp only [a]
    rw [← Real.rpow_mul two_pos.le, neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg_one]
  have ha_le_one : a ≤ 1 := by
    have hlt := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.2 (one_div_pos.2 hp))
    rw [Real.rpow_zero] at hlt; exact hlt.le
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, 1]
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, a]
  have hv₁_ord : ordering v₁ = v₁ := (eq_ordering_iff_exists_perm_and_monotone.2
    ⟨⟨Equiv.refl _, fun i ↦ by fin_cases i <;> simp [v₁, abs_of_pos ha_pos]⟩,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [v₁, ha_le_one] at hij ⊢⟩).symm
  have hv₂_ord : ordering v₂ = v₁ := (eq_ordering_iff_exists_perm_and_monotone.2
    ⟨⟨Equiv.swap 0 1, fun i ↦ by fin_cases i <;> simp [v₁, v₂, abs_of_pos ha_pos]⟩,
      hv₁_ord ▸ monotone_ordering v₁⟩).symm
  have hv₁_le : weakLpNorm p v₁ ≤ 1 := by
    have hr : weakLpNorm p v₁ ^ p ≤ 1 := by
      rw [weakLpNorm_rpow_eq_max_sub hp v₁, hv₁_ord]
      refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      fin_cases i <;> simp [v₁, hap]
    have h1 := (Real.rpow_le_rpow (Real.rpow_nonneg (weakLpNorm_nonneg p v₁) p) hr
      (one_div_nonneg.2 hp.le)).trans_eq (Real.one_rpow _)
    rwa [← Real.rpow_mul (weakLpNorm_nonneg p v₁), mul_one_div_cancel hp.ne', Real.rpow_one] at h1
  have hv₂_le : weakLpNorm p v₂ ≤ 1 := by rw [← weakLpNorm_ordering p v₂, hv₂_ord]; exact hv₁_le
  have hsum_ord : ordering (v₁ + v₂) = v₁ + v₂ := (eq_ordering_iff_exists_perm_and_monotone.2
    ⟨⟨Equiv.refl _, fun i ↦ by
      fin_cases i <;> simp [v₁, v₂, abs_of_pos (by positivity : 0 < a + 1),
        abs_of_pos (by positivity : 0 < 1 + a)]⟩,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [v₁, v₂, add_comm a 1]⟩).symm
  have h2_lt : 2 < weakLpNorm p (v₁ + v₂) := by
    have hle0 : 2 * (1 + a) ^ p ≤ weakLpNorm p (v₁ + v₂) ^ p := by
      rw [weakLpNorm_rpow_eq_max_sub hp (v₁ + v₂), hsum_ord]
      have h0 : ((2 - (0 : Fin 2).1 : ℕ) : ℝ) * (v₁ + v₂) 0 ^ p = 2 * (1 + a) ^ p := by
        simp [v₁, v₂, add_comm a 1]
      exact h0 ▸ Finset.le_sup' (fun i : Fin 2 ↦ ((2 - i.1 : ℕ) : ℝ) * (v₁ + v₂) i ^ p)
        (Finset.mem_univ 0)
    have h1a : 0 < 1 + a := by positivity
    have hr := Real.rpow_le_rpow (by positivity) hle0 (one_div_nonneg.2 hp.le)
    rw [Real.mul_rpow two_pos.le (Real.rpow_nonneg h1a.le p), ← Real.rpow_mul h1a.le,
      ← Real.rpow_mul (weakLpNorm_nonneg p (v₁ + v₂)), mul_one_div_cancel hp.ne', Real.rpow_one,
      Real.rpow_one, mul_add, mul_one] at hr
    have hprod : (2 : ℝ) ^ (1 / p) * a = 1 := by
      dsimp only [a]; rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    have hgt1 : 1 < (2 : ℝ) ^ (1 / p) := by
      have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (one_div_pos.2 hp)
      rwa [Real.rpow_zero] at h
    linarith
  have hpad_add : pad v₁ + pad v₂ = pad (v₁ + v₂) := by ext j; dsimp [pad]; split_ifs <;> simp
  exact ⟨pad v₁, pad v₂, by rw [hpad_add, hpad_norm, hpad_norm, hpad_norm]; linarith⟩

/-- For `0 < p`, the triangle inequality for `weakLpNorm p` on `EuclideanSpace ℝ (Fin n)` fails
if and only if `2 ≤ n`. -/
theorem not_forall_weakLpNorm_add_le_iff {n : ℕ} {p : ℝ} (hp : 0 < p) :
    (¬ ∀ x z : EuclideanSpace ℝ (Fin n),
      weakLpNorm p (x + z) ≤ weakLpNorm p x + weakLpNorm p z) ↔ 2 ≤ n :=
  ⟨fun h ↦ not_lt.1 fun hn ↦ h (weakLpNorm_add_le_of_le_one (by omega) hp),
    fun hn h ↦ let ⟨x, z, hxz⟩ := exists_weakLpNorm_add_gt hn hp; (h x z).not_gt hxz⟩

/-! ### Support count (`ℓ⁰` functional), limit as `p → 0⁺`, and continuity -/

/-- Support cardinality `‖x‖₀ = #{j : x_j ≠ 0}` counting nonzero entries of `x`. -/
def l0Count {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ x j ≠ 0).card

/-- Definitional unfolding of `l0Count`. -/
theorem l0Count_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l0Count x = (Finset.univ.filter fun j : Fin n ↦ x j ≠ 0).card := rfl

/-- Identification of `l0Count x` with the cardinality of `Function.support (fun j ↦ x j)`. -/
theorem l0Count_eq_support_card {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    [Fintype (Function.support fun j : Fin n ↦ x j)] :
    l0Count x = (Function.support fun j : Fin n ↦ x j).toFinset.card := by
  rw [l0Count_def]; apply congrArg Finset.card; ext j; simp

/-- Identification of `l0Count x` with the cardinality of the finite support `Finset`
`(Set.toFinite (Function.support fun j ↦ x j)).toFinset`. -/
theorem l0Count_eq_toFinite_support_card {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l0Count x = (Set.toFinite (Function.support fun j : Fin n ↦ x j)).toFinset.card := by
  rw [l0Count_def]; apply congrArg Finset.card; ext j; simp

/-- Rearrangement invariance of `l0Count`: `l0Count (ordering x) = l0Count x`. -/
@[simp] theorem l0Count_ordering {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l0Count (ordering x) = l0Count x := by
  rw [l0Count_def, l0Count_def]
  refine Finset.card_bij (fun i _ ↦ absSortPerm x i) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ (absSortPerm x).injective h) fun j hj ↦
      ⟨(absSortPerm x).symm j, by simpa using hj, (absSortPerm x).apply_symm_apply j⟩

/-- `l0Count` of the zero vector is `0`. -/
@[simp] theorem l0Count_zero {n : ℕ} : l0Count (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [l0Count_def]

private lemma tendsto_finset_sup' {ι α : Type*} {s : Finset ι} (hs : s.Nonempty)
    {l : Filter α} {f : ι → α → ℝ} {c : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (c i))) :
    Filter.Tendsto (fun p ↦ s.sup' hs (fun i ↦ f i p)) l (nhds (s.sup' hs c)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t _ htn ih =>
    simp only [Finset.sup'_cons htn]
    exact (hf a (Finset.mem_cons_self a t)).max (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma continuousOn_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {u : Set ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) u) :
    ContinuousOn (fun p ↦ s.sup' hs (fun i ↦ f i p)) u := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t _ htn ih =>
    simp only [Finset.sup'_cons htn]
    exact (hf a (Finset.mem_cons_self a t)).sup (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Limit `lim_{p → 0⁺} ‖x‖_{wℓᵖ}^p = ‖x‖₀` recovering `l0Count x` as `p → 0⁺`. -/
theorem tendsto_weakLpNorm_rpow_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (fun p : ℝ ↦ weakLpNorm p x ^ p)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (l0Count x : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim x 0, l0Count_zero, Nat.cast_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    rw [weakLpNorm_zero hp, Real.zero_rpow hp.ne']
  · have : NeZero n := ⟨hn.ne'⟩
    let y := ordering x
    have hpt : ∀ i : Fin n, Filter.Tendsto (fun p : ℝ ↦ (tailGeCount y i : ℝ) * y i ^ p)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (if y i = 0 then (0 : ℝ) else (tailGeCount y i : ℝ))) := fun i ↦ by
      by_cases hy0 : y i = 0
      · simp only [hy0, ↓reduceIte]; refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
        rw [Real.zero_rpow hp.ne', mul_zero]
      · simp only [hy0, ↓reduceIte]
        have hc : Filter.Tendsto (fun p : ℝ ↦ y i ^ p)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (y i ^ (0 : ℝ))) :=
          (Real.continuousAt_const_rpow (b := 0) hy0).tendsto.mono_left nhdsWithin_le_nhds
        rw [Real.rpow_zero] at hc; simpa using tendsto_const_nhds.mul hc
    have hsup_eq : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin n ↦ if y i = 0 then (0 : ℝ) else (tailGeCount y i : ℝ)) =
          (l0Count x : ℝ) := by
      rw [← l0Count_ordering x]
      set S := Finset.univ.filter fun j : Fin n ↦ y j ≠ 0
      change _ = (S.card : ℝ)
      by_cases hS : S.Nonempty
      · refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
        · split_ifs with hy0
          · exact Nat.cast_nonneg _
          · have hy_pos : 0 < y i := lt_of_le_of_ne (ordering_apply_nonneg x i) (Ne.symm hy0)
            exact Nat.cast_le.2 (Finset.card_le_card fun j hj ↦ Finset.mem_filter.2
              ⟨Finset.mem_univ j, (hy_pos.trans_le (Finset.mem_filter.1 hj).2).ne'⟩)
        · let i₀ := S.min' hS
          have hi₀_ne : y i₀ ≠ 0 := (Finset.mem_filter.1 (Finset.min'_mem S hS)).2
          have hle_tail : S.card ≤ tailGeCount y i₀ := Finset.card_le_card fun j hj ↦
            Finset.mem_filter.2 ⟨Finset.mem_univ j, monotone_ordering x (Finset.min'_le S j hj)⟩
          calc (S.card : ℝ) ≤ (tailGeCount y i₀ : ℝ) := Nat.cast_le.2 hle_tail
            _ = if y i₀ = 0 then (0 : ℝ) else (tailGeCount y i₀ : ℝ) := by simp [hi₀_ne]
            _ ≤ _ := Finset.le_sup'
                (fun i : Fin n ↦ if y i = 0 then (0 : ℝ) else (tailGeCount y i : ℝ))
                (Finset.mem_univ i₀)
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        have hall : ∀ i : Fin n, y i = 0 := fun i ↦ by
          by_contra hne
          exact Finset.notMem_empty i (hS ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
        simp [hS, hall]
    rw [← hsup_eq]
    refine (tendsto_finset_sup' Finset.univ_nonempty fun i _ ↦ hpt i).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    exact (weakLpNorm_rpow_eq_max hp x).symm

/-- Continuity of `p ↦ weakLpNorm p x ^ p` on `(0, ∞)`. -/
theorem continuousOn_weakLpNorm_rpow {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun p : ℝ ↦ weakLpNorm p x ^ p) (Set.Ioi 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim x 0]
    refine (continuousOn_const (c := (0 : ℝ))).congr fun p (hp : 0 < p) ↦ ?_
    rw [weakLpNorm_zero hp, Real.zero_rpow hp.ne']
  · have : NeZero n := ⟨hn.ne'⟩
    refine (continuousOn_finset_sup' Finset.univ_nonempty fun i _ ↦ ?_).congr
      fun p (hp : 0 < p) ↦ weakLpNorm_rpow_eq_max hp x
    by_cases hy0 : ordering x i = 0
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun p (hp : 0 < p) ↦ ?_
      rw [hy0, Real.zero_rpow hp.ne', mul_zero]
    · exact (continuous_const.mul (Real.continuous_const_rpow hy0)).continuousOn

end Papers.arxiv_2002_09765
