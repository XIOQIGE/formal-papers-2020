/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2012_06184.BoundEstimates

import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Existence of Best Blaschke and Rational Approximations in `H²(𝔻)`

Main existence, non-degeneracy, and rational-equivalence theorems for Yan-Bo Wang and Tao Qian,
*Pseudo-hyperbolic distance and $n$-best rational approximation in $\mathbb{H}^2$ space*
(`arXiv:2012.06184v1`, `main.tex`), together with a transcendental
witness (`Papers.arxiv_2012_06184.hardyExp`) and compiling witnesses for formalization notes.

## Main declarations

* `Papers.arxiv_2012_06184.norm_sub_starProjection_takenakaMalmquistSpan_le_sum`,
  `Papers.arxiv_2012_06184.norm_sub_starProjection_takenakaMalmquistSpan_eq_zero_iff`:
  Hilbert-space optimality over explicit `n`-Blaschke sums and zero-residual span characterization
  (`‖f - P_a f‖ = 0 ↔ f ∈ span`).
* `Papers.arxiv_2012_06184.backwardShift`, `Papers.arxiv_2012_06184.backwardShift_hardyShift`,
  `Papers.arxiv_2012_06184.hardyShift_backwardShift_add`,
  `Papers.arxiv_2012_06184.norm_sq_sub_smul_hardyBasis_zero_add_hardyShift`: backward shift `S^*`
  and orthogonal constant-mode splitting on `TauCeti.HardySpace`.
* `exists_isAdmissibleRationalPair_eq_of_mem_takenakaMalmquistSpan_of_exists_zero`,
  `exists_isAdmissibleRationalPair_eq_of_isNondegenBlaschkeForm_of_exists_zero`,
  `exists_mem_takenakaMalmquistSpan_eq_sub_hardyShift_of_isAdmissibleRationalPair`:
  equivalence between $n$-admissible rationals and $(n + 1)$-Blaschke forms with a zero pole.
* `Papers.arxiv_2012_06184.exists_bestBlaschkeApprox`,
  `Papers.arxiv_2012_06184.exists_bestBlaschkeApprox_one`,
  `Papers.arxiv_2012_06184.exists_bestBlaschkeApprox_two`,
  `Papers.arxiv_2012_06184.exists_nonDegenerate_bestBlaschkeApprox`: existence of $n$-best
  Blaschke approximations and non-degeneracy when `f` is not $m$-Blaschke for any `m < n`.
* `Papers.arxiv_2012_06184.exists_bestRationalApprox`: $n$-best rational approximation for every
  `n : ℕ`.
* `Papers.arxiv_2012_06184.hardyExp`, `Papers.arxiv_2012_06184.not_isBlaschkeForm_hardyExp`,
  `Papers.arxiv_2012_06184.theorem1_witness_hardyExp`: transcendental `exp z` non-vacuity
  witness.
* `Papers.arxiv_2012_06184.boundary_pole_not_memLp_two`,
  `Papers.arxiv_2012_06184.inner_product_conjugate_convention`,
  `Papers.arxiv_2012_06184.erratum_projection_norm_missing_square`,
  `Papers.arxiv_2012_06184.erratum_literal_minus_c0_not_best_rational`: compiling witnesses for
  formalization notes.

## Source correspondence (`main.tex`, `arXiv:2012.06184v1`)

* Section 1 (lines 178–183):
  `Papers.arxiv_2012_06184.norm_sub_starProjection_takenakaMalmquistSpan_le_sum`,
  `Papers.arxiv_2012_06184.norm_sub_starProjection_takenakaMalmquistSpan_eq_zero_iff`.
* Line 189:
  `exists_isAdmissibleRationalPair_eq_of_mem_takenakaMalmquistSpan_of_exists_zero`,
  `exists_isAdmissibleRationalPair_eq_of_isNondegenBlaschkeForm_of_exists_zero`.
* Line 191: `Papers.arxiv_2012_06184.backwardShift`,
  `Papers.arxiv_2012_06184.norm_sq_sub_smul_hardyBasis_zero_add_hardyShift`,
  `exists_mem_takenakaMalmquistSpan_eq_sub_hardyShift_of_isAdmissibleRationalPair`.
* Eq. (1) (line 158): `Papers.arxiv_2012_06184.exists_bestRationalApprox`.
* Theorem 1 (lines 193–195) & Sections 2.1–2.3 (lines 266–337):
  `Papers.arxiv_2012_06184.exists_bestBlaschkeApprox`,
  `Papers.arxiv_2012_06184.exists_bestBlaschkeApprox_one`,
  `Papers.arxiv_2012_06184.exists_bestBlaschkeApprox_two`,
  `Papers.arxiv_2012_06184.exists_nonDegenerate_bestBlaschkeApprox`.

## Formalization notes

* Line 156 ("zeros of $q$ are in the exterior of $\mathbb{D}$"): boundary poles fail
  $L^2(\mathbb{T})$ integrability (`Papers.arxiv_2012_06184.boundary_pole_not_memLp_two`), so
  `1 < ‖z‖`.
* Line 155 uses the standard mathematics inner product (linear in the first argument,
  conjugate-linear in the second argument), whereas Mathlib/TauCeti `⟪·, ·⟫_ℂ` is conjugate-linear
  in the first argument and linear in the second
  (`Papers.arxiv_2012_06184.inner_product_conjugate_convention`).
* Eq. (12) and Eq. (13) (lines 318 and 321): write `‖P_a f‖` instead of `‖P_a f‖^2`
  on the LHS (`Papers.arxiv_2012_06184.erratum_projection_norm_missing_square`).
* Line 191 states that solving the $n$-Blaschke problem for $f - c_0$ solves the $n$-best rational
  problem without passing to `backwardShift f` (dividing out $z$); separated on `hardyBasis 2`
  for `n = 1` (`Papers.arxiv_2012_06184.erratum_literal_minus_c0_not_best_rational`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Submodule Topology TauCeti
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2012_06184

/-! ### Private circle, kernel, and polynomial helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma haarAddCircle_singleton_zero : μT ({0} : Set UnitAddCircle) = 0 := by
  have hvol : (volume : Measure UnitAddCircle) = μT := by
    simp [μT, AddCircle.volume_eq_smul_haarAddCircle]
  rw [← hvol, ← AddCircle.volume_preimage_coe_eq_zero_iff,
    show (((↑) : ℝ → UnitAddCircle) ⁻¹' {0}) = Set.range (fun n : ℤ ↦ (n : ℝ)) by
      ext x; simp [AddSubgroup.mem_zmultiples_iff]]
  exact (Set.countable_range _).measure_zero volume

private lemma reproducingKernel_zero_eq_hardyBasis_zero :
    HardySpace.reproducingKernel (0 : Metric.ball (0 : ℂ) 1) = hardyBasis 0 := by
  refine ((HardySpace.eq_reproducingKernel_iff (0 : Metric.ball (0 : ℂ) 1)
    (hardyBasis 0)).mpr fun x ↦ ?_).symm
  rw [← HilbertBasis.repr_apply_apply, hardyBasis_repr, Metric.unitBall.coe_zero,
    HardySpace.diskFunction_apply_zero, Nat.cast_zero]

private lemma normalize_reproducingKernel_zero_eq_hardyBasis_zero :
    NormedSpace.normalize (HardySpace.reproducingKernel (0 : Metric.ball (0 : ℂ) 1)) =
      hardyBasis 0 := by
  rw [HardySpace.normalize_reproducingKernel, Metric.unitBall.coe_zero, norm_zero]
  norm_num [reproducingKernel_zero_eq_hardyBasis_zero]

private lemma mem_takenakaMalmquistSpan_cons_of_mem {n : ℕ} (w : Metric.ball (0 : ℂ) 1)
    {b : Fin n → Metric.ball (0 : ℂ) 1} {h : HardySpace} (hh : h ∈ takenakaMalmquistSpan b) :
    toeplitz (blaschkeFactorLp w) h ∈ takenakaMalmquistSpan (Fin.cons w b) := by
  rw [takenakaMalmquistSpan_def] at hh ⊢
  induction hh using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨j, rfl⟩
    rw [← takenakaMalmquist_cons_succ w b j]
    exact Submodule.subset_span ⟨j.succ, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

private lemma inner_hardyShift (x y : HardySpace) : ⟪hardyShift x, hardyShift y⟫_ℂ = ⟪x, y⟫_ℂ :=
  ({ toLinearMap := hardyShift.toLinearMap
     norm_map' := norm_hardyShift_apply } : HardySpace →ₗᵢ[ℂ] HardySpace).inner_map_map x y

private lemma diskFunction_sub (x y : HardySpace) {w : ℂ} (hw : ‖w‖ < 1) :
    (x - y).diskFunction w = x.diskFunction w - y.diskFunction w := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ y, HardySpace.diskFunction_add _ _ hw,
    HardySpace.diskFunction_smul]; ring

/-! ### Hilbert-space span optimality and zero-residual characterization -/

section SpanCharacterization

/-- Hilbert-space optimality over explicit `n`-Blaschke linear combinations
`∑ k, c k • takenakaMalmquist a k`. -/
theorem norm_sub_starProjection_takenakaMalmquistSpan_le_sum {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (f : HardySpace) (c : Fin n → ℂ) :
    ‖f - (takenakaMalmquistSpan a).starProjection f‖ ≤
      ‖f - ∑ k : Fin n, c k • takenakaMalmquist a k‖ := by
  refine norm_sub_starProjection_takenakaMalmquistSpan_le a f ?_
  rw [takenakaMalmquistSpan_def]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The projection residual norm `‖f - P_a f‖` vanishes if and only if `f` lies in the
Takenaka–Malmquist model space `takenakaMalmquistSpan a`. -/
theorem norm_sub_starProjection_takenakaMalmquistSpan_eq_zero_iff {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (f : HardySpace) :
    ‖f - (takenakaMalmquistSpan a).starProjection f‖ = 0 ↔ f ∈ takenakaMalmquistSpan a := by
  rw [norm_eq_zero, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

end SpanCharacterization

/-! ### Backward shift and orthogonal shift splitting -/

/-- The backward shift operator `S^*` on `TauCeti.HardySpace`, defined as the Hilbert-space
adjoint of `hardyShift`. -/
def backwardShift : HardySpace →L[ℂ] HardySpace :=
  ContinuousLinearMap.adjoint hardyShift

/-- Defining formula for `TauCeti.backwardShift`. -/
theorem backwardShift_def : backwardShift = ContinuousLinearMap.adjoint hardyShift := by rfl

private lemma backwardShift_inner_right (f g : HardySpace) :
    ⟪f, backwardShift g⟫_ℂ = ⟪hardyShift f, g⟫_ℂ := by
  rw [backwardShift_def, ContinuousLinearMap.adjoint_inner_right]

private lemma backwardShift_inner_left (f g : HardySpace) :
    ⟪backwardShift f, g⟫_ℂ = ⟪f, hardyShift g⟫_ℂ := by
  rw [backwardShift_def, ContinuousLinearMap.adjoint_inner_left]

/-- The backward shift annihilates the constant mode `hardyBasis 0`. -/
@[simp]
theorem backwardShift_apply_hardyBasis_zero : backwardShift (hardyBasis 0) = 0 := by
  refine ext_inner_right ℂ fun g ↦ ?_
  rw [backwardShift_inner_left, inner_zero_left, ← HilbertBasis.repr_apply_apply, hardyBasis_repr,
    Nat.cast_zero, ← HardySpace.diskFunction_apply_zero, diskFunction_hardyShift g (by norm_num),
    zero_mul]

/-- The backward shift lowers positive Hardy basis vectors by one. -/
@[simp]
theorem backwardShift_apply_hardyBasis_succ (n : ℕ) :
    backwardShift (hardyBasis (n + 1)) = hardyBasis n := by
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [backwardShift_inner_right, ← hardyShift_hardyBasis n, inner_hardyShift]

/-- The backward shift is a left inverse to `hardyShift`. -/
@[simp]
theorem backwardShift_hardyShift (f : HardySpace) : backwardShift (hardyShift f) = f := by
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [backwardShift_inner_right, inner_hardyShift]

/-- Every `f : HardySpace` decomposes orthogonally as `f.diskFunction 0 • hardyBasis 0 + S (S^* f)`.
-/
theorem hardyShift_backwardShift_add (f : HardySpace) :
    f.diskFunction 0 • hardyBasis 0 + hardyShift (backwardShift f) = f := by
  refine hardyBasis.repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    HilbertBasis.repr_self, lp.single_apply]
  cases k with
  | zero =>
    rw [Pi.single_eq_same, mul_one, HilbertBasis.repr_apply_apply, ← backwardShift_inner_left,
      backwardShift_apply_hardyBasis_zero, inner_zero_left, add_zero, hardyBasis_repr,
      Nat.cast_zero, HardySpace.diskFunction_apply_zero]
  | succ m =>
    rw [Pi.single_eq_of_ne (Nat.succ_ne_zero m), mul_zero, zero_add,
      HilbertBasis.repr_apply_apply, ← hardyShift_hardyBasis m, inner_hardyShift,
      backwardShift_inner_right, hardyShift_hardyBasis m, ← HilbertBasis.repr_apply_apply]

/-- Orthogonal Pythagorean identity for approximation by `c₀ • hardyBasis 0 + hardyShift h`. -/
theorem norm_sq_sub_smul_hardyBasis_zero_add_hardyShift (f h : HardySpace) (c₀ : ℂ) :
    ‖f - (c₀ • hardyBasis 0 + hardyShift h)‖ ^ 2 =
      ‖f.diskFunction 0 - c₀‖ ^ 2 + ‖backwardShift f - h‖ ^ 2 := by
  have hsplit : f - (c₀ • hardyBasis 0 + hardyShift h) =
      (f.diskFunction 0 - c₀) • hardyBasis 0 + hardyShift (backwardShift f - h) := by
    have hf := hardyShift_backwardShift_add f
    rw [map_sub, sub_smul]
    conv_lhs => rw [← hf]
    abel
  have horth : ⟪(f.diskFunction 0 - c₀) • hardyBasis 0,
      hardyShift (backwardShift f - h)⟫_ℂ = 0 := by
    rw [inner_smul_left, ← backwardShift_inner_left, backwardShift_apply_hardyBasis_zero,
      inner_zero_left, mul_zero]
  rw [hsplit, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
    norm_smul, hardyBasis.orthonormal.1 0, mul_one, norm_hardyShift_apply, ← sq, ← sq]

/-! ### Blaschke and admissible rational correspondence -/

private def denomPoly {m : ℕ} (a : Fin m → Metric.ball (0 : ℂ) 1) : Polynomial ℂ :=
  ∏ i : Fin m, (1 - Polynomial.C (starRingEnd ℂ (a i : ℂ)) * Polynomial.X)

private lemma denomPoly_ne_zero {m : ℕ} (a : Fin m → Metric.ball (0 : ℂ) 1) : denomPoly a ≠ 0 := by
  intro h0
  simpa [denomPoly, Polynomial.eval_prod] using congrArg (fun p : Polynomial ℂ ↦ p.eval 0) h0

private lemma root_norm_gt_one_of_denomPoly_isRoot {m : ℕ}
    (a : Fin m → Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : (denomPoly a).IsRoot z) : 1 < ‖z‖ := by
  rw [Polynomial.IsRoot, denomPoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, _, hi⟩ := hz
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, sub_eq_zero] at hi
  have hnorm : ‖(a i : ℂ)‖ * ‖z‖ = 1 := by
    have h1 := congrArg norm hi.symm; rwa [norm_mul, Complex.norm_conj, norm_one] at h1
  nlinarith [norm_nonneg (a i : ℂ), mem_ball_zero_iff.mp (a i).2]

private lemma natDegree_one_sub_C_mul_X_le (c : ℂ) :
    (1 - Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans
    (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))

private lemma natDegree_X_sub_C_le (c : ℂ) : (Polynomial.X - Polynomial.C c).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))

private lemma finset_Iio_union_insert_Ioi {m : ℕ} (k : Fin m) :
    Finset.Iio k ∪ insert k (Finset.Ioi k) = Finset.univ := by
  ext i
  simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_insert, Finset.mem_Ioi,
    Finset.mem_univ, iff_true]
  exact lt_trichotomy i k

private lemma disjoint_Iio_insert_Ioi {m : ℕ} (k : Fin m) :
    Disjoint (Finset.Iio k) (insert k (Finset.Ioi k)) := by
  rw [Finset.disjoint_left]; intro i hi hmem
  simp only [Finset.mem_Iio] at hi; simp only [Finset.mem_insert, Finset.mem_Ioi] at hmem; omega

private lemma natDegree_denomPoly_cons_zero {n : ℕ} (a' : Fin n → Metric.ball (0 : ℂ) 1) :
    (denomPoly (Fin.cons 0 a')).natDegree ≤ n := by
  rw [denomPoly, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Metric.unitBall.coe_zero, map_zero, zero_mul,
    sub_zero, one_mul, Fin.cons_succ]
  exact (Polynomial.natDegree_prod_le Finset.univ fun i : Fin n ↦
    1 - Polynomial.C (starRingEnd ℂ (a' i : ℂ)) * Polynomial.X).trans
    ((Finset.sum_le_sum fun i _ ↦ natDegree_one_sub_C_mul_X_le _).trans (by simp))

private def tmNumPoly {m : ℕ} (a : Fin m → Metric.ball (0 : ℂ) 1) (k : Fin m) : Polynomial ℂ :=
  Polynomial.C (√(1 - ‖(a k : ℂ)‖ ^ 2) : ℂ) *
    (∏ i ∈ Finset.Iio k, (Polynomial.X - Polynomial.C (a i : ℂ))) *
    (∏ i ∈ Finset.Ioi k, (1 - Polynomial.C (starRingEnd ℂ (a i : ℂ)) * Polynomial.X))

private lemma natDegree_tmNumPoly_le {n : ℕ} (a : Fin (n + 1) → Metric.ball (0 : ℂ) 1)
    (k : Fin (n + 1)) : (tmNumPoly a k).natDegree ≤ n := by
  rw [tmNumPoly]
  have h1 : (Polynomial.C (√(1 - ‖(a k : ℂ)‖ ^ 2) : ℂ) *
      ∏ i ∈ Finset.Iio k, (Polynomial.X - Polynomial.C (a i : ℂ))).natDegree ≤
      (Finset.Iio k).card := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact (Polynomial.natDegree_prod_le _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ natDegree_X_sub_C_le _).trans (by simp))
  have h2 : (∏ i ∈ Finset.Ioi k,
      (1 - Polynomial.C (starRingEnd ℂ (a i : ℂ)) * Polynomial.X)).natDegree ≤
      (Finset.Ioi k).card :=
    (Polynomial.natDegree_prod_le _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ natDegree_one_sub_C_mul_X_le _).trans (by simp))
  have hcard : (Finset.Iio k).card + (Finset.Ioi k).card = n := by
    have hsum := congrArg Finset.card (finset_Iio_union_insert_Ioi k)
    rw [Finset.card_union_of_disjoint (disjoint_Iio_insert_Ioi k),
      Finset.card_insert_of_notMem (by simp), Finset.card_univ, Fintype.card_fin] at hsum; omega
  exact (Polynomial.natDegree_mul_le.trans (add_le_add h1 h2)).trans_eq hcard

private lemma eval_tmNumPoly_eq {m : ℕ} (a : Fin m → Metric.ball (0 : ℂ) 1) (k : Fin m)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (tmNumPoly a k).eval w = (takenakaMalmquist a k).diskFunction w * (denomPoly a).eval w := by
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hden : ∀ i : Fin m, 1 - starRingEnd ℂ (a i : ℂ) * w ≠ 0 := fun i ↦
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw'.le (mem_ball_zero_iff.mp (a i).2)
  have hdenom : (denomPoly a).eval w =
      (∏ i ∈ Finset.Iio k, (1 - starRingEnd ℂ (a i : ℂ) * w)) *
        (1 - starRingEnd ℂ (a k : ℂ) * w) *
        (∏ i ∈ Finset.Ioi k, (1 - starRingEnd ℂ (a i : ℂ) * w)) := by
    rw [denomPoly, Polynomial.eval_prod, ← finset_Iio_union_insert_Ioi k,
      Finset.prod_union (disjoint_Iio_insert_Ioi k), Finset.prod_insert (by simp)]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; ring
  have hblaschke :
      finiteBlaschkeDisk (fun j : Fin k.1 ↦ a (Fin.castLE k.isLt.le j)) w =
        ∏ i ∈ Finset.Iio k, ((w - (a i : ℂ)) / (1 - starRingEnd ℂ (a i : ℂ) * w)) := by
    rw [finiteBlaschkeDisk_def]
    refine Finset.prod_bij (fun j _ ↦ Fin.castLE k.isLt.le j)
      (fun j _ ↦ Finset.mem_Iio.mpr j.2) (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
      (fun i hi ↦ ⟨⟨i.1, Fin.lt_def.mp (Finset.mem_Iio.mp hi)⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun j _ ↦ blaschkeFactorDisk_def _ _
  rw [diskFunction_takenakaMalmquist a k hw', hblaschke, hdenom]
  have hprod_cancel :
      (∏ i ∈ Finset.Iio k, ((w - (a i : ℂ)) / (1 - starRingEnd ℂ (a i : ℂ) * w))) *
        (∏ i ∈ Finset.Iio k, (1 - starRingEnd ℂ (a i : ℂ) * w)) =
        ∏ i ∈ Finset.Iio k, (w - (a i : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ div_mul_cancel₀ _ (hden i)
  rw [show (∏ i ∈ Finset.Iio k, ((w - (a i : ℂ)) / (1 - starRingEnd ℂ (a i : ℂ) * w))) *
        ((√(1 - ‖(a k : ℂ)‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ (a k : ℂ) * w)⁻¹) *
        ((∏ i ∈ Finset.Iio k, (1 - starRingEnd ℂ (a i : ℂ) * w)) *
          (1 - starRingEnd ℂ (a k : ℂ) * w) *
          (∏ i ∈ Finset.Ioi k, (1 - starRingEnd ℂ (a i : ℂ) * w))) =
        (√(1 - ‖(a k : ℂ)‖ ^ 2) : ℂ) *
          ((∏ i ∈ Finset.Iio k, ((w - (a i : ℂ)) / (1 - starRingEnd ℂ (a i : ℂ) * w))) *
            (∏ i ∈ Finset.Iio k, (1 - starRingEnd ℂ (a i : ℂ) * w))) *
          ((1 - starRingEnd ℂ (a k : ℂ) * w)⁻¹ * (1 - starRingEnd ℂ (a k : ℂ) * w)) *
          (∏ i ∈ Finset.Ioi k, (1 - starRingEnd ℂ (a i : ℂ) * w)) by ring,
    hprod_cancel, inv_mul_cancel₀ (hden k), mul_one, tmNumPoly]
  simp [Polynomial.eval_mul, Polynomial.eval_prod]

private lemma diskFunction_eq_sum_of_mem_takenakaMalmquistSpan {m : ℕ}
    (a : Fin m → Metric.ball (0 : ℂ) 1) {g : HardySpace} (hg : g ∈ takenakaMalmquistSpan a)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    g.diskFunction w =
      ∑ k : Fin m, ⟪takenakaMalmquist a k, g⟫_ℂ * (takenakaMalmquist a k).diskFunction w := by
  have hproj := Submodule.starProjection_eq_self_iff.mpr hg
  rw [starProjection_takenakaMalmquistSpan_eq_sum] at hproj
  conv_lhs => rw [← hproj]
  have hsum : ∀ (s : Finset (Fin m)) (c : Fin m → ℂ),
      (∑ k ∈ s, c k • takenakaMalmquist a k).diskFunction w =
        ∑ k ∈ s, c k * (takenakaMalmquist a k).diskFunction w := fun s c ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih =>
      rw [Finset.sum_insert hks, HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp hw),
        HardySpace.diskFunction_smul, Finset.sum_insert hks, ih]
  exact hsum Finset.univ (fun k ↦ ⟪takenakaMalmquist a k, g⟫_ℂ)

private lemma eval_sum_tmNumPoly_eq {m : ℕ}
    (a : Fin m → Metric.ball (0 : ℂ) 1) {g : HardySpace} (hg : g ∈ takenakaMalmquistSpan a)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (∑ k : Fin m, ⟪takenakaMalmquist a k, g⟫_ℂ • tmNumPoly a k).eval w =
      g.diskFunction w * (denomPoly a).eval w := by
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul]
  simp_rw [eval_tmNumPoly_eq a _ hw, diskFunction_eq_sum_of_mem_takenakaMalmquistSpan a hg hw,
    Finset.sum_mul, mul_assoc]

/-- Every Hardy function in `takenakaMalmquistSpan a` where `a : Fin (n + 1) → ball 0 1` contains
a zero pole is realized by an `n`-admissible rational pair `(p, q)`. -/
theorem exists_isAdmissibleRationalPair_eq_of_mem_takenakaMalmquistSpan_of_exists_zero
    {n : ℕ} (a : Fin (n + 1) → Metric.ball (0 : ℂ) 1) (ha0 : ∃ k₀, a k₀ = 0)
    {g : HardySpace} (hg : g ∈ takenakaMalmquistSpan a) :
    ∃ p q : Polynomial ℂ, ∃ hq : IsAdmissibleRationalPair n p q,
      rationalHardy p q (fun _ hz ↦ hq.root_norm_gt_one hz) = g := by
  classical
  obtain ⟨k₀, hk₀⟩ := ha0
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k₀
  let b : Fin (n + 1) → Metric.ball (0 : ℂ) 1 := a ∘ σ
  have hb0 : b 0 = 0 := by simp [b, σ, hk₀]
  have hg_b : g ∈ takenakaMalmquistSpan b := by rwa [takenakaMalmquistSpan_comp_equiv a σ]
  let P : Polynomial ℂ := ∑ k : Fin (n + 1), ⟪takenakaMalmquist b k, g⟫_ℂ • tmNumPoly b k
  let D : Polynomial ℂ := denomPoly b
  have hD_ne : D ≠ 0 := denomPoly_ne_zero b
  have hP_deg : P.natDegree ≤ n := (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le
    fun k _ ↦ (Polynomial.natDegree_smul_le _ _).trans (natDegree_tmNumPoly_le b k)
  have hD_deg : D.natDegree ≤ n := by
    have hcons : Fin.cons (0 : Metric.ball (0 : ℂ) 1) (Fin.tail b) = b :=
      hb0 ▸ Fin.cons_self_tail b
    change (denomPoly b).natDegree ≤ n
    rw [← hcons]; exact natDegree_denomPoly_cons_zero (Fin.tail b)
  let d : Polynomial ℂ := GCDMonoid.gcd P D
  let p : Polynomial ℂ := P / d
  let q : Polynomial ℂ := D / d
  have hd_ne : d ≠ 0 := fun hd0 ↦ hD_ne (zero_dvd_iff.mp (hd0 ▸ GCDMonoid.gcd_dvd_right P D))
  have hpd : p * d = P :=
    mul_comm d p ▸ EuclideanDomain.mul_div_cancel' hd_ne (GCDMonoid.gcd_dvd_left P D)
  have hqd : q * d = D :=
    mul_comm d q ▸ EuclideanDomain.mul_div_cancel' hd_ne (GCDMonoid.gcd_dvd_right P D)
  have hq_roots : ∀ z : ℂ, q.IsRoot z → 1 < ‖z‖ := fun z hz ↦
    root_norm_gt_one_of_denomPoly_isRoot b
      (show D.IsRoot z by rw [Polynomial.IsRoot, ← hqd, Polynomial.eval_mul, hz, zero_mul])
  have hp_deg : p.natDegree ≤ n := by
    by_cases hP0 : P = 0 <;>
      [simp [p, hP0]; exact (Polynomial.natDegree_le_of_dvd ⟨d, hpd.symm⟩ hP0).trans hP_deg]
  have hq_deg : q.natDegree ≤ n :=
    (Polynomial.natDegree_le_of_dvd ⟨d, hqd.symm⟩ hD_ne).trans hD_deg
  refine ⟨p, q, isAdmissibleRationalPair_iff.mpr ⟨isCoprime_div_gcd_div_gcd hD_ne,
    right_div_gcd_ne_zero hD_ne, hq_roots, hp_deg, hq_deg⟩, ?_⟩
  rw [rationalHardy_def, hardyOfDiffContOnCl_eq_iff]
  intro w hw
  have hDw : D.eval w ≠ 0 := fun hroot ↦
    not_lt_of_ge (mem_ball_zero_iff.mp hw).le (root_norm_gt_one_of_denomPoly_isRoot b hroot)
  have hqw : q.eval w ≠ 0 := fun hroot ↦
    not_lt_of_ge (mem_ball_zero_iff.mp hw).le (hq_roots w hroot)
  have hmul : p.eval w * D.eval w = g.diskFunction w * D.eval w * q.eval w := by
    have hev := congrArg (fun r : Polynomial ℂ ↦ r.eval w)
      (calc p * D = p * (q * d) := by rw [hqd]
      _ = (p * d) * q := by ring
      _ = P * q := by rw [hpd])
    rwa [Polynomial.eval_mul, Polynomial.eval_mul,
      show P.eval w = g.diskFunction w * D.eval w from eval_sum_tmNumPoly_eq b hg_b hw] at hev
  exact ((div_eq_iff hqw).mpr (mul_right_cancel₀ hDw (by linear_combination hmul))).symm

/-- Every non-degenerate `(n + 1)`-Blaschke form whose poles include `0` is realized by an
`n`-admissible rational pair `(p, q)`. -/
theorem exists_isAdmissibleRationalPair_eq_of_isNondegenBlaschkeForm_of_exists_zero
    {n : ℕ} (a : Fin (n + 1) → Metric.ball (0 : ℂ) 1) (ha0 : ∃ k₀, a k₀ = 0)
    {g : HardySpace} (hg : IsNondegenBlaschkeForm a g) :
    ∃ p q : Polynomial ℂ, ∃ hq : IsAdmissibleRationalPair n p q,
      rationalHardy p q (fun _ hz ↦ hq.root_norm_gt_one hz) = g :=
  exists_isAdmissibleRationalPair_eq_of_mem_takenakaMalmquistSpan_of_exists_zero a ha0 hg.mem_span

private lemma degree_C_mul_le_of_natDegree_le (c : ℂ) {q : Polynomial ℂ} {n : ℕ}
    (hq : q.natDegree ≤ n) : (Polynomial.C c * q).degree ≤ (n : WithBot ℕ) := by
  refine (Polynomial.degree_mul_le _ _).trans ?_
  have hsum : (Polynomial.C c).degree + q.degree ≤ 0 + (n : WithBot ℕ) :=
    add_le_add Polynomial.degree_C_le (q.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hq))
  rwa [zero_add] at hsum

private lemma degree_lt_of_mul_degree_le {L p' : Polynomial ℂ} {n : ℕ} (hL : L.degree = 1)
    (hprod : (L * p').degree ≤ (n : WithBot ℕ)) : p'.degree < (n : WithBot ℕ) := by
  by_cases hp'0 : p' = 0
  · rw [hp'0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
  · rw [Polynomial.degree_mul, hL, Polynomial.degree_eq_natDegree hp'0] at hprod
    have hnat : 1 + p'.natDegree ≤ n := by exact_mod_cast hprod
    rw [Polynomial.degree_eq_natDegree hp'0]; exact_mod_cast (by omega : p'.natDegree < n)

private lemma exists_mem_takenakaMalmquistSpan_rationalHardy_of_degree_lt (n : ℕ) :
    ∀ (p q : Polynomial ℂ) (_ : q ≠ 0) (hq : ∀ z : ℂ, q.IsRoot z → 1 < ‖z‖),
      q.natDegree ≤ n → p.degree < (n : WithBot ℕ) →
      ∃ b : Fin n → Metric.ball (0 : ℂ) 1, rationalHardy p q hq ∈ takenakaMalmquistSpan b := by
  induction n with
  | zero =>
    intro p q _ _ _ hpdeg
    rcases eq_or_ne p 0 with rfl | hp0
    · exact ⟨Fin.elim0, by simp⟩
    · have hnat := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hpdeg; omega
  | succ n ih =>
    intro p q hq0 hq _ hpdeg
    by_cases hqdeg0 : q.natDegree = 0
    · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hqdeg0
      have hc0 : c ≠ 0 := fun h ↦ hq0 (by rw [← hc, h, map_zero])
      have hrat : rationalHardy p q hq = polyHardy (c⁻¹ • p) := by
        rw [← rationalHardy_poly_one (c⁻¹ • p) (fun z hz ↦ by simp at hz)]
        refine rationalHardy_congr ?_
        rw [← hc, mul_one, Polynomial.smul_eq_C_mul, mul_comm (Polynomial.C c⁻¹) p,
          mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1, mul_one]
      refine ⟨fun _ ↦ 0, ?_⟩
      rw [hrat, polyHardy_eq_sum]
      refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
      have hk_lt : k < n + 1 := by
        rcases eq_or_ne (c⁻¹ • p) 0 with h0 | hne
        · rw [h0, Polynomial.natDegree_zero, zero_add, Finset.mem_range] at hk; omega
        · have hdeg' : (c⁻¹ • p).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
            simpa [Polynomial.smul_eq_C_mul, Polynomial.degree_C_mul (inv_ne_zero hc0)] using hpdeg
          have hnat := (Polynomial.natDegree_lt_iff_degree_lt hne).mpr hdeg'
          rw [Finset.mem_range] at hk; omega
      have htm : hardyBasis k = takenakaMalmquist (fun _ : Fin (n + 1) ↦ 0) ⟨k, hk_lt⟩ := by
        rw [← sub_eq_zero, ← HardySpace.eqOn_diskFunction_zero_iff]
        intro w hw
        have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        rw [diskFunction_sub _ _ hw', HardySpace.diskFunction_hardyBasis,
          diskFunction_takenakaMalmquist _ ⟨k, hk_lt⟩ hw', finiteBlaschkeDisk_def]
        simp [Fintype.card_fin]
      rw [htm, takenakaMalmquistSpan_def]
      exact Submodule.subset_span ⟨⟨k, hk_lt⟩, rfl⟩
    · obtain ⟨z₀, hz₀⟩ := Complex.exists_root
        (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hqdeg0))
      have hz₀_gt : 1 < ‖z₀‖ := hq z₀ hz₀
      have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      let w₀ : ℂ := (starRingEnd ℂ z₀)⁻¹
      have hw₀_lt : ‖w₀‖ < 1 := by simpa [w₀] using inv_lt_one_of_one_lt₀ hz₀_gt
      have hw₀_ne : starRingEnd ℂ w₀ ≠ 0 := by simpa [w₀] using inv_ne_zero hz₀_ne
      let w : Metric.ball (0 : ℂ) 1 := ⟨w₀, mem_ball_zero_iff.mpr hw₀_lt⟩
      obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hz₀
      let L : Polynomial ℂ := 1 - Polynomial.C (starRingEnd ℂ w₀) * Polynomial.X
      let q'' : Polynomial ℂ := -Polynomial.C z₀ * q₁
      have hfac_q : q = L * q'' := by
        have hlin : Polynomial.X - Polynomial.C z₀ = L * (-Polynomial.C z₀) := by
          dsimp only [L, w₀]
          rw [map_inv₀, RingHomCompTriple.comp_apply, RingHom.id_apply, sub_mul, one_mul, mul_neg,
            mul_assoc, mul_comm Polynomial.X, ← mul_assoc, ← Polynomial.C_mul,
            inv_mul_cancel₀ hz₀_ne, Polynomial.C_1, one_mul]
          ring
        rw [hq₁, hlin, mul_assoc]
      have hL_ne : L ≠ 0 := fun h ↦ by simpa [L] using congrArg (fun r : Polynomial ℂ ↦ r.eval 0) h
      have hq''0 : q'' ≠ 0 := fun h ↦ hq0 (by rw [hfac_q, h, mul_zero])
      have hq''_roots : ∀ z : ℂ, q''.IsRoot z → 1 < ‖z‖ := fun z hz ↦
        hq z (by rw [Polynomial.IsRoot, hfac_q, Polynomial.eval_mul, hz, mul_zero])
      have hL_deg : L.natDegree = 1 := by
        refine le_antisymm (natDegree_one_sub_C_mul_X_le _) (Polynomial.le_natDegree_of_ne_zero ?_)
        rw [show L = 1 - Polynomial.C (starRingEnd ℂ w₀) * Polynomial.X from rfl,
          Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
        simpa using hw₀_ne
      have hq''_deg : q''.natDegree ≤ n := by
        have hmul := Polynomial.natDegree_mul hL_ne hq''0; rw [← hfac_q, hL_deg] at hmul; omega
      have hq''_w₀ : q''.eval w₀ ≠ 0 := fun hr ↦ not_lt_of_ge hw₀_lt.le (hq''_roots w₀ hr)
      let β : ℂ := p.eval w₀ / q''.eval w₀
      have hsub_root : (p - Polynomial.C β * q'').IsRoot w₀ := by
        rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          div_mul_cancel₀ _ hq''_w₀, sub_self]
      obtain ⟨p', hp'⟩ := Polynomial.dvd_iff_isRoot.mpr hsub_root
      have hp'_deg : p'.degree < (n : WithBot ℕ) :=
        degree_lt_of_mul_degree_le (Polynomial.degree_X_sub_C w₀) <| hp' ▸
          (Polynomial.degree_sub_le p _).trans
            (max_le (Order.le_of_lt_succ hpdeg) (degree_C_mul_le_of_natDegree_le β hq''_deg))
      obtain ⟨b', hb'⟩ := ih p' q'' hq''0 hq''_roots hq''_deg hp'_deg
      let c : ℂ := β / √(1 - ‖w₀‖ ^ 2)
      have hsq_ne : (√(1 - ‖w₀‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (one_sub_sq_norm_pos_of_norm_lt_one hw₀_lt)).ne'
      have hdiff : rationalHardy p q hq -
          c • NormedSpace.normalize (HardySpace.reproducingKernel w) =
          toeplitz (blaschkeFactorLp w) (rationalHardy p' q'' hq''_roots) := by
        rw [← sub_eq_zero, ← HardySpace.eqOn_diskFunction_zero_iff]
        intro z hz
        have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        have hden_z : 1 - starRingEnd ℂ w₀ * z ≠ 0 :=
          one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz'.le hw₀_lt
        have hq''_z : q''.eval z ≠ 0 := fun hroot ↦ not_lt_of_ge hz'.le (hq''_roots z hroot)
        have hq_eval : q.eval z = (1 - starRingEnd ℂ w₀ * z) * q''.eval z := by
          rw [hfac_q, Polynomial.eval_mul]; simp [L]
        have hp_eval : p.eval z - β * q''.eval z = (z - w₀) * p'.eval z := by
          simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X] using congrArg (fun r : Polynomial ℂ ↦ r.eval z) hp'
        rw [diskFunction_sub _ _ hz', diskFunction_sub _ _ hz', HardySpace.diskFunction_smul,
          diskFunction_rationalHardy p q hq hz',
          HardySpace.diskFunction_normalize_reproducingKernel w hz',
          diskFunction_toeplitz_blaschkeFactorLp w _ hz',
          diskFunction_rationalHardy p' q'' hq''_roots hz', blaschkeFactorDisk_def]
        change p.eval z / q.eval z - c * ((√(1 - ‖w₀‖ ^ 2) : ℂ) *
            (1 - starRingEnd ℂ w₀ * z)⁻¹) -
          ((z - w₀) / (1 - starRingEnd ℂ w₀ * z)) * (p'.eval z / q''.eval z) = 0
        have h1 : c * ((√(1 - ‖w₀‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ w₀ * z)⁻¹) =
            β / (1 - starRingEnd ℂ w₀ * z) := by dsimp only [c]; field_simp [hsq_ne, hden_z]
        have hfrac : ∀ (A B C D E F : ℂ), B ≠ 0 → D ≠ 0 →
            A / (B * D) - C / B - E / B * (F / D) = (A - C * D - E * F) / (B * D) := by
          intro A B C D E F hB hD; field_simp [hB, hD]
        rw [hq_eval, h1, hfrac _ _ _ _ _ _ hden_z hq''_z, hp_eval, sub_self, zero_div]
      refine ⟨Fin.cons w b', ?_⟩
      have hmem1 : c • NormedSpace.normalize (HardySpace.reproducingKernel w) ∈
          takenakaMalmquistSpan (Fin.cons w b') := by
        rw [← takenakaMalmquist_cons_zero w b', takenakaMalmquistSpan_def]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
      rw [eq_add_of_sub_eq' hdiff]
      exact Submodule.add_mem _ hmem1 (mem_takenakaMalmquistSpan_cons_of_mem w hb')

/-- Every `n`-admissible rational function decomposes as its value at `0` times `hardyBasis 0`
plus `hardyShift h` for an `n`-Blaschke form `h`. -/
theorem exists_mem_takenakaMalmquistSpan_eq_sub_hardyShift_of_isAdmissibleRationalPair
    {n : ℕ} {p q : Polynomial ℂ} (hq : IsAdmissibleRationalPair n p q) :
    ∃ b : Fin n → Metric.ball (0 : ℂ) 1, ∃ h ∈ takenakaMalmquistSpan b,
      rationalHardy p q (fun _ hz ↦ hq.root_norm_gt_one hz) =
        (rationalHardy p q (fun _ hz ↦ hq.root_norm_gt_one hz)).diskFunction 0 • hardyBasis 0 +
          hardyShift h := by
  let hq_roots : ∀ z : ℂ, q.IsRoot z → 1 < ‖z‖ := fun _ hz ↦ hq.root_norm_gt_one hz
  let c₀ : ℂ := (rationalHardy p q hq_roots).diskFunction 0
  have hc₀ : c₀ = p.eval 0 / q.eval 0 := diskFunction_rationalHardy p q hq_roots (by simp)
  have hroot0 : (p - Polynomial.C c₀ * q).IsRoot 0 := by
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      hc₀, div_mul_cancel₀ _ (hq.eval_ne_zero (mem_closedBall_self zero_le_one)), sub_self]
  obtain ⟨p₁, hp₁⟩ := Polynomial.dvd_iff_isRoot.mpr hroot0
  rw [map_zero, sub_zero] at hp₁
  have hp₁_deg : p₁.degree < (n : WithBot ℕ) := degree_lt_of_mul_degree_le Polynomial.degree_X <|
    hp₁ ▸ (Polynomial.degree_sub_le p _).trans (max_le
      (p.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hq.natDegree_fst_le))
      (degree_C_mul_le_of_natDegree_le c₀ hq.natDegree_snd_le))
  obtain ⟨b, hb⟩ := exists_mem_takenakaMalmquistSpan_rationalHardy_of_degree_lt n p₁ q hq.ne_zero
    hq_roots hq.natDegree_snd_le hp₁_deg
  refine ⟨b, rationalHardy p₁ q hq_roots, hb, ?_⟩
  rw [← sub_eq_zero, ← HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsub_eval : p.eval z - c₀ * q.eval z = z * p₁.eval z := by
    simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      using congrArg (fun s : Polynomial ℂ ↦ s.eval z) hp₁
  rw [diskFunction_sub _ _ hz', HardySpace.diskFunction_add _ _ hz',
    HardySpace.diskFunction_smul, HardySpace.diskFunction_hardyBasis, pow_zero, mul_one,
    diskFunction_hardyShift _ hz', diskFunction_rationalHardy p q hq_roots hz',
    diskFunction_rationalHardy p₁ q hq_roots hz']
  change p.eval z / q.eval z - (c₀ + z * (p₁.eval z / q.eval z)) = 0
  field_simp [hq.eval_ne_zero (Metric.ball_subset_closedBall hz)]
  linear_combination hsub_eval

/-! ### Existence of best Blaschke and rational approximations -/

private lemma exists_snoc_norm_starProjection_gt {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    {f : HardySpace} (hf : f ∉ takenakaMalmquistSpan a) :
    ∃ w : Metric.ball (0 : ℂ) 1,
      ‖(takenakaMalmquistSpan a).starProjection f‖ <
        ‖(takenakaMalmquistSpan (Fin.snoc a w)).starProjection f‖ := by
  have hr_ne : (takenakaMalmquistSpan a)ᗮ.starProjection f ≠ 0 := by
    rw [starProjection_orthogonal_takenakaMalmquistSpan_eq_sub, ne_eq, sub_eq_zero, eq_comm,
      Submodule.starProjection_eq_self_iff]
    exact hf
  obtain ⟨g₀, hg₀, -⟩ := existsUnique_toeplitz_finiteBlaschkeLp_eq_starProjection_orthogonal a f
  have hg₀_ne : g₀ ≠ 0 := by
    rw [← norm_pos_iff, norm_quotient_eq_starProjection_orthogonal a hg₀]
    exact norm_pos_iff.mpr hr_ne
  have hnot_eq : ¬ Set.EqOn g₀.diskFunction 0 (Metric.ball 0 1) :=
    fun heq ↦ hg₀_ne ((HardySpace.eqOn_diskFunction_zero_iff g₀).mp heq)
  simp only [Set.EqOn, Pi.zero_apply, not_forall] at hnot_eq
  obtain ⟨w₀, hw₀, hw₀_ne⟩ := hnot_eq
  refine ⟨⟨w₀, hw₀⟩, ?_⟩
  have hinner_ne : ⟪takenakaMalmquist (Fin.snoc a ⟨w₀, hw₀⟩) (Fin.last n), f⟫_ℂ ≠ 0 := by
    rw [inner_takenakaMalmquist_snoc_last_eq a ⟨w₀, hw₀⟩ hg₀, mul_ne_zero_iff]
    exact ⟨Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hw₀))).ne', hw₀_ne⟩
  have hsq : ‖(takenakaMalmquistSpan a).starProjection f‖ ^ 2 <
      ‖(takenakaMalmquistSpan (Fin.snoc a ⟨w₀, hw₀⟩)).starProjection f‖ ^ 2 := by
    rw [norm_sq_starProjection_takenakaMalmquistSpan_snoc]
    linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hinner_ne)]
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Existence of an `n`-best Blaschke form approximation to any `f : HardySpace` and any `n : ℕ`.
-/
theorem exists_bestBlaschkeApprox (n : ℕ) (f : HardySpace) :
    ∃ a : Fin n → Metric.ball (0 : ℂ) 1, IsBestBlaschkeApprox f a := by
  induction n with
  | zero => exact ⟨Fin.elim0, isBestBlaschkeApprox_iff.mpr fun b ↦ by rw [Subsingleton.elim b]⟩
  | succ n ih =>
    by_cases hform : IsBlaschkeForm n f
    · obtain ⟨b, hb⟩ := isBlaschkeForm_iff.mp hform
      refine ⟨Fin.snoc b 0, isBestBlaschkeApprox_iff.mpr fun c ↦ ?_⟩
      rw [Submodule.starProjection_eq_self_iff.mpr (takenakaMalmquistSpan_snoc_ge b 0 hb),
        sub_self, norm_zero]
      exact norm_nonneg _
    · obtain ⟨b₀, hb₀⟩ := ih
      let S₀ : ℝ := ‖(takenakaMalmquistSpan b₀).starProjection f‖
      let vals : Set ℝ := Set.range
        (fun a : Fin (n + 1) → Metric.ball (0 : ℂ) 1 ↦ ‖(takenakaMalmquistSpan a).starProjection f‖)
      have hvals_ne : vals.Nonempty := ⟨_, ⟨fun _ ↦ 0, rfl⟩⟩
      have hvals_bdd : BddAbove vals :=
        ⟨‖f‖, by rintro _ ⟨a, rfl⟩; exact Submodule.norm_starProjection_apply_le _ f⟩
      let S : ℝ := sSup vals
      have hS₀_lt : S₀ < S := by
        obtain ⟨w, hw⟩ := exists_snoc_norm_starProjection_gt b₀
          fun hmem ↦ hform (isBlaschkeForm_iff.mpr ⟨b₀, hmem⟩)
        exact hw.trans_le (le_csSup hvals_bdd ⟨Fin.snoc b₀ w, rfl⟩)
      have haSeq_ex : ∀ l : ℕ, ∃ a : Fin (n + 1) → Metric.ball (0 : ℂ) 1,
          S - 1 / ((l : ℝ) + 1) < ‖(takenakaMalmquistSpan a).starProjection f‖ := fun l ↦ by
        obtain ⟨_, ⟨a, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hvals_ne
          (sub_lt_self S (by positivity : (0 : ℝ) < 1 / ((l : ℝ) + 1)))
        exact ⟨a, hlt⟩
      choose aSeq haSeq using haSeq_ex
      have hlim_aSeq : Tendsto
          (fun l ↦ ‖(takenakaMalmquistSpan (aSeq l)).starProjection f‖) atTop (𝓝 S) := by
        have hsub : Tendsto (fun l : ℕ ↦ S - 1 / ((l : ℝ) + 1)) atTop (𝓝 S) := by
          simpa using (tendsto_const_nhds (x := S)).sub
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hsub tendsto_const_nhds
          (fun l ↦ (haSeq l).le) fun l ↦ le_csSup hvals_bdd ⟨aSeq l, rfl⟩
      obtain ⟨cLim, hcLim_K, φ, hφ_mono, hφ_lim⟩ :=
        (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
          (fun l k _ ↦ Metric.ball_subset_closedBall (aSeq l k).2)
      have hcLim_ball : ∀ k : Fin (n + 1), ‖cLim k‖ < 1 := by
        intro k₀; by_contra hnot
        have hk₀_ge : 1 ≤ ‖cLim k₀‖ := not_lt.mp hnot
        have hgap : 0 < S ^ 2 - S₀ ^ 2 := by
          nlinarith [norm_nonneg ((takenakaMalmquistSpan b₀).starProjection f)]
        let ε : ℝ := √((S ^ 2 - S₀ ^ 2) / 2)
        have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
        have hε_sq : ε ^ 2 = (S ^ 2 - S₀ ^ 2) / 2 := Real.sq_sqrt (by positivity)
        obtain ⟨r, hr, hBVC⟩ := exists_lt_one_forall_norm_inner_takenakaMalmquist_snoc_last_lt
          f n hε_pos
        have hev1 : ∀ᶠ l in atTop, r < ‖(aSeq (φ l) k₀ : ℂ)‖ :=
          (((continuous_apply k₀).tendsto cLim |>.comp hφ_lim).norm).eventually
            (lt_mem_nhds (hr.trans_le hk₀_ge))
        have hev2 : ∀ᶠ l in atTop,
            S₀ ^ 2 + ε ^ 2 < ‖(takenakaMalmquistSpan (aSeq (φ l))).starProjection f‖ ^ 2 :=
          ((hlim_aSeq.comp hφ_mono.tendsto_atTop).pow 2).eventually (lt_mem_nhds (by linarith))
        obtain ⟨l, hl1, hl2⟩ := (hev1.and hev2).exists
        let aL := aSeq (φ l)
        let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap k₀ (Fin.last n)
        let aPrefix := Fin.init (aL ∘ σ)
        let bLast := (aL ∘ σ) (Fin.last n)
        have hperm : ‖(takenakaMalmquistSpan aL).starProjection f‖ ^ 2 =
            ‖(takenakaMalmquistSpan aPrefix).starProjection f‖ ^ 2 +
              ‖⟪takenakaMalmquist (Fin.snoc aPrefix bLast) (Fin.last n), f⟫_ℂ‖ ^ 2 := by
          rw [← starProjection_takenakaMalmquistSpan_comp_equiv aL σ f,
            ← Fin.snoc_init_self (aL ∘ σ), norm_sq_starProjection_takenakaMalmquistSpan_snoc]
        have hpref_le : ‖(takenakaMalmquistSpan aPrefix).starProjection f‖ ^ 2 ≤ S₀ ^ 2 :=
          sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr
            (isBestBlaschkeApprox_iff_norm_starProjection.mp hb₀ aPrefix)
        have hcoeff_lt :
            ‖⟪takenakaMalmquist (Fin.snoc aPrefix bLast) (Fin.last n), f⟫_ℂ‖ ^ 2 < ε ^ 2 :=
          sq_lt_sq₀ (norm_nonneg _) hε_pos.le |>.mpr
            (hBVC aPrefix bLast (by simpa [bLast, aL, σ] using hl1))
        linarith
      let aStar : Fin (n + 1) → Metric.ball (0 : ℂ) 1 :=
        fun k ↦ ⟨cLim k, mem_ball_zero_iff.mpr (hcLim_ball k)⟩
      have haStar_lim : Tendsto (fun l ↦ aSeq (φ l)) atTop (𝓝 aStar) :=
        tendsto_pi_nhds.mpr fun k ↦
          tendsto_subtype_rng.mpr ((continuous_apply k).tendsto cLim |>.comp hφ_lim)
      have heq_S : ‖(takenakaMalmquistSpan aStar).starProjection f‖ = S := tendsto_nhds_unique
        (((continuous_norm_starProjection_takenakaMalmquistSpan (n + 1) f).tendsto aStar).comp
          haStar_lim)
        (hlim_aSeq.comp hφ_mono.tendsto_atTop)
      exact ⟨aStar, isBestBlaschkeApprox_iff_norm_starProjection.mpr fun b ↦
        heq_S ▸ le_csSup hvals_bdd ⟨b, rfl⟩⟩

/-- Existence of a `1`-best Blaschke form approximation in `TauCeti.HardySpace`. -/
theorem exists_bestBlaschkeApprox_one (f : HardySpace) :
    ∃ a : Fin 1 → Metric.ball (0 : ℂ) 1, IsBestBlaschkeApprox f a :=
  exists_bestBlaschkeApprox 1 f

/-- Existence of a `2`-best Blaschke form approximation in `TauCeti.HardySpace`. -/
theorem exists_bestBlaschkeApprox_two (f : HardySpace) :
    ∃ a : Fin 2 → Metric.ball (0 : ℂ) 1, IsBestBlaschkeApprox f a :=
  exists_bestBlaschkeApprox 2 f

/-- For `0 < n`, if `f : HardySpace` is not an `m`-Blaschke form for any `m < n`, then there
exists a non-degenerate `n`-best Blaschke form approximation to `f`. -/
theorem exists_nonDegenerate_bestBlaschkeApprox {n : ℕ} (hn : 0 < n) (f : HardySpace)
    (hf : ∀ m < n, ¬ IsBlaschkeForm m f) :
    ∃ a : Fin n → Metric.ball (0 : ℂ) 1,
      IsBestBlaschkeApprox f a ∧
        IsNondegenBlaschkeForm a ((takenakaMalmquistSpan a).starProjection f) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨a, ha⟩ := exists_bestBlaschkeApprox (m + 1) f
  refine ⟨a, ha, (isNondegenBlaschkeForm_starProjection_succ_iff a f).mpr fun hzero ↦ ?_⟩
  let a' := Fin.init a
  have hnorm_eq : ‖(takenakaMalmquistSpan a).starProjection f‖ ^ 2 =
      ‖(takenakaMalmquistSpan a').starProjection f‖ ^ 2 := by
    rw [← Fin.snoc_init_self a, norm_sq_starProjection_takenakaMalmquistSpan_snoc,
      Fin.snoc_init_self a, hzero, norm_zero, zero_pow two_ne_zero, add_zero]
  obtain ⟨w, hw⟩ := exists_snoc_norm_starProjection_gt a'
    fun hmem ↦ hf m (Nat.lt_succ_self m) (isBlaschkeForm_iff.mpr ⟨a', hmem⟩)
  have hle := isBestBlaschkeApprox_iff_norm_starProjection.mp ha (Fin.snoc a' w)
  linarith [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_eq]

/-- Existence of an `n`-best rational approximation in `TauCeti.HardySpace` for every `n : ℕ`
(strictly generalizing `0 < n`) and `f : HardySpace`. -/
theorem exists_bestRationalApprox (n : ℕ) (f : HardySpace) :
    ∃ p q : Polynomial ℂ, IsBestRationalApprox f n p q := by
  obtain ⟨b, hb⟩ := exists_bestBlaschkeApprox n (backwardShift f)
  let h₀ : HardySpace := (takenakaMalmquistSpan b).starProjection (backwardShift f)
  let g₀ : HardySpace := f.diskFunction 0 • hardyBasis 0 + hardyShift h₀
  have hg₀_mem : g₀ ∈ takenakaMalmquistSpan (Fin.cons 0 b) := by
    refine Submodule.add_mem _ ?_ ?_
    · rw [← normalize_reproducingKernel_zero_eq_hardyBasis_zero, ← takenakaMalmquist_cons_zero 0 b,
        takenakaMalmquistSpan_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · rw [hardyShift_def, ← blaschkeFactorLp_zero]
      exact mem_takenakaMalmquistSpan_cons_of_mem 0 (Submodule.starProjection_apply_mem _ _)
  obtain ⟨p₀, q₀, hq₀, hr₀⟩ :=
    exists_isAdmissibleRationalPair_eq_of_mem_takenakaMalmquistSpan_of_exists_zero
      (Fin.cons 0 b) ⟨0, by simp⟩ hg₀_mem
  refine ⟨p₀, q₀, isBestRationalApprox_iff.mpr ⟨hq₀, fun p q hpq ↦ ?_⟩⟩
  obtain ⟨b', h, hh_mem, hh_eq⟩ :=
    exists_mem_takenakaMalmquistSpan_eq_sub_hardyShift_of_isAdmissibleRationalPair hpq
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hr₀, hh_eq,
    norm_sq_sub_smul_hardyBasis_zero_add_hardyShift,
    norm_sq_sub_smul_hardyBasis_zero_add_hardyShift, sub_self, norm_zero, zero_pow two_ne_zero,
    zero_add]
  have hbest_sq : ‖backwardShift f - h₀‖ ^ 2 ≤ ‖backwardShift f - h‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (isBestBlaschkeApprox_iff_forall_isBlaschkeForm.mp hb h (isBlaschkeForm_iff.mpr ⟨b', hh_mem⟩))
  linarith [sq_nonneg ‖f.diskFunction 0 -
    (rationalHardy p q (fun _ hz ↦ hpq.root_norm_gt_one hz)).diskFunction 0‖]

/-! ### Intended-domain transcendental non-vacuity witness (`exp z`) -/

private lemma summable_hardyExp_terms :
    Summable fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ : ℂ) • hardyBasis n := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial 1) fun n ↦ ?_
  rw [norm_smul, hardyBasis.orthonormal.1 n, mul_one, norm_inv, Complex.norm_natCast,
    one_pow, one_div]

/-- The exponential Hardy vector `∑' n : ℕ, (n!)⁻¹ • hardyBasis n`, realizing `w ↦ exp w` on the
open unit disc. -/
def hardyExp : HardySpace :=
  ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ : ℂ) • hardyBasis n

/-- Defining series for `TauCeti.hardyExp`. -/
theorem hardyExp_def :
    hardyExp = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ : ℂ) • hardyBasis n := by rfl

/-- The `n`-th Hardy basis coordinate of `hardyExp` is `(n!)⁻¹`. -/
@[simp]
theorem hardyBasis_repr_hardyExp (n : ℕ) :
    hardyBasis.repr hardyExp n = (n.factorial : ℂ)⁻¹ := by
  rw [HilbertBasis.repr_apply_apply, hardyExp_def, ← innerSL_apply_apply ℂ,
    ContinuousLinearMap.map_tsum _ summable_hardyExp_terms,
    tsum_eq_single n fun m hm ↦ by
      rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ) (E := HardySpace),
        (orthonormal_iff_ite.mp hardyBasis.orthonormal n m).trans (ite_eq_right (Ne.symm hm)),
        mul_zero]]
  rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ) (E := HardySpace),
    inner_self_eq_one_of_norm_eq_one (hardyBasis.orthonormal.1 n), mul_one]

/-- On the open unit disc, the disc function of `hardyExp` is `Complex.exp`. -/
@[simp, grind =]
theorem diskFunction_hardyExp {w : ℂ} (hw : ‖w‖ < 1) :
    hardyExp.diskFunction w = Complex.exp w := by
  refine (hardyExp.hasSum_diskFunction hw).unique ?_
  have hsum : HasSum (fun n : ℕ ↦ w ^ n / (n.factorial : ℂ)) (Complex.exp w) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp w
  exact hsum.congr_fun fun n ↦ by rw [← hardyBasis_repr, hardyBasis_repr_hardyExp, div_eq_inv_mul]

/-- The transcendental Hardy function `hardyExp` is not an `m`-Blaschke form for any `m : ℕ`. -/
theorem not_isBlaschkeForm_hardyExp (m : ℕ) : ¬ IsBlaschkeForm m hardyExp := by
  intro hform
  obtain ⟨a, ha⟩ := isBlaschkeForm_iff.mp hform
  let P : Polynomial ℂ := ∑ k : Fin m, ⟪takenakaMalmquist a k, hardyExp⟫_ℂ • tmNumPoly a k
  let D : Polynomial ℂ := denomPoly a
  have hglob : ∀ z : ℂ, P.eval z = Complex.exp z * D.eval z := by
    have hP_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ P.eval z) Set.univ :=
      P.differentiable.differentiableOn.analyticOnNhd isOpen_univ
    have hED_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.exp z * D.eval z) Set.univ :=
      (Complex.differentiable_exp.mul D.differentiable).differentiableOn.analyticOnNhd isOpen_univ
    refine congrFun (hP_an.eq_of_frequently_eq (z₀ := 0) hED_an ?_)
    have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), P.eval z = Complex.exp z * D.eval z := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))]
        with z hz
      have hP := eval_sum_tmNumPoly_eq a ha hz
      change P.eval z = hardyExp.diskFunction z * D.eval z at hP
      rwa [diskFunction_hardyExp (mem_ball_zero_iff.mp hz)] at hP
    exact hev.frequently
  have hD_large : ∀ᶠ x : ℝ in atTop, 1 ≤ ‖D.eval (x : ℂ)‖ := by
    have hfac : ∀ i : Fin m, ∀ᶠ x : ℝ in atTop,
        1 ≤ ‖1 - starRingEnd ℂ (a i : ℂ) * (x : ℂ)‖ := fun i ↦ by
      by_cases hi : (a i : ℂ) = 0
      · exact Eventually.of_forall fun _ ↦ by simp [hi]
      · have hpos : 0 < ‖(a i : ℂ)‖ := norm_pos_iff.mpr hi
        filter_upwards [eventually_ge_atTop (2 / ‖(a i : ℂ)‖)] with x hx
        have hmul : 2 ≤ ‖starRingEnd ℂ (a i : ℂ) * (x : ℂ)‖ := by
          rw [norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (le_trans (by positivity) hx)]
          exact (div_le_iff₀' hpos).mp hx
        have htri := norm_sub_norm_le (starRingEnd ℂ (a i : ℂ) * (x : ℂ)) 1
        rw [norm_sub_rev, norm_one] at htri; linarith
    filter_upwards [eventually_all.mpr hfac] with x hx
    rw [show D.eval (x : ℂ) = ∏ i : Fin m, (1 - starRingEnd ℂ (a i : ℂ) * (x : ℂ)) by
      simp [D, denomPoly, Polynomial.eval_prod], norm_prod]
    exact Finset.prod_induction _ (fun y : ℝ ↦ 1 ≤ y)
      (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun i _ ↦ hx i
  let C : ℝ := ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖
  have hP_large : ∀ᶠ x : ℝ in atTop, ‖P.eval (x : ℂ)‖ ≤ C * x ^ P.natDegree := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    rw [Polynomial.eval_eq_sum_range]
    calc
      ‖∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (x : ℂ) ^ k‖
          ≤ ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖ * x ^ k := by
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
            rw [norm_mul, norm_pow, Complex.norm_of_nonneg (by linarith)]
      _ ≤ C * x ^ P.natDegree := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hx1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (norm_nonneg _)
  have h_small : ∀ᶠ x : ℝ in atTop, C * x ^ P.natDegree < Real.exp x := by
    filter_upwards [((Real.isLittleO_pow_exp_atTop (n := P.natDegree)).const_mul_left C).bound
      (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    linarith [Real.le_norm_self (C * x ^ P.natDegree), Real.norm_of_nonneg (Real.exp_pos x).le,
      Real.exp_pos x]
  obtain ⟨x, hxD, hxP, hxs⟩ := (hD_large.and (hP_large.and h_small)).exists
  have heq_x := congrArg norm (hglob (x : ℂ))
  rw [norm_mul, ← Complex.ofReal_exp, Complex.norm_of_nonneg (Real.exp_pos x).le] at heq_x
  linarith [(mul_one (Real.exp x)).symm.trans_le
    ((mul_le_mul_of_nonneg_left hxD (Real.exp_pos x).le).trans_eq heq_x.symm)]

/-- Non-vacuity witness on `hardyExp`: for every `n > 0`, `hardyExp` admits a non-degenerate
`n`-best Blaschke form approximation. -/
theorem theorem1_witness_hardyExp {n : ℕ} (hn : 0 < n) :
    ∃ a : Fin n → Metric.ball (0 : ℂ) 1,
      IsBestBlaschkeApprox hardyExp a ∧
        IsNondegenBlaschkeForm a ((takenakaMalmquistSpan a).starProjection hardyExp) :=
  exists_nonDegenerate_bestBlaschkeApprox hn hardyExp fun m _ ↦ not_isBlaschkeForm_hardyExp m

/-! ### Compiling formalization-note witnesses -/

section FormalizationNotes

private lemma norm_sq_one_sub_ofReal_mul_circle (r : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖1 - (r : ℂ) * ζ‖ ^ 2 = (1 - r) ^ 2 + r * ‖1 - ζ‖ ^ 2 := by
  have hζ_sq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ ↦ x ^ 2) hζ
    rwa [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
    zero_sub]
  linear_combination (r ^ 2 - r) * hζ_sq

/-- Boundary-pole witness: `(1 - e^{2πit})⁻¹` does not belong to `L²(UnitAddCircle)`,
confirming that admissible denominators in `H²(𝔻)` must have all roots strictly outside the closed
unit disc (`1 < ‖z‖`, not merely `1 ≤ ‖z‖`). -/
theorem boundary_pole_not_memLp_two :
    ¬ MemLp (fun t : UnitAddCircle ↦ (1 - (AddCircle.toCircle t : ℂ))⁻¹) 2
      (AddCircle.haarAddCircle (T := 1)) := by
  intro hmem
  have hint_f : Integrable (fun t : UnitAddCircle ↦ ‖(1 - toC t)⁻¹‖ ^ 2) μT :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  let I : ℝ := ∫ t : UnitAddCircle, ‖(1 - toC t)⁻¹‖ ^ 2 ∂μT
  have hbound : ∀ r : ℝ, 1 / 2 ≤ r → r < 1 → (1 - r ^ 2)⁻¹ ≤ 2 * I := by
    intro r hr1 hr2
    let wr : Metric.ball (0 : ℂ) 1 := ⟨(r : ℂ), mem_ball_zero_iff.mpr
      (by rw [Complex.norm_of_nonneg (by linarith)]; exact hr2)⟩
    have hnorm_rk : ‖HardySpace.reproducingKernel wr‖ ^ 2 = (1 - r ^ 2)⁻¹ := by
      rw [HardySpace.norm_reproducingKernel_sq]; simp [wr]
    have hint_rk : Integrable (fun t : UnitAddCircle ↦ ‖invOneSubConjMulCircle wr t‖ ^ 2) μT :=
      ((invOneSubConjMulCircle wr).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h_rk_int : ‖HardySpace.reproducingKernel wr‖ ^ 2 =
        ∫ t : UnitAddCircle, ‖invOneSubConjMulCircle wr t‖ ^ 2 ∂μT := by
      rw [← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq, coe_reproducingKernel_eq_toLp]
      exact integral_congr_ae ((ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μT
        (invOneSubConjMulCircle wr)).fun_comp (fun z : ℂ ↦ ‖z‖ ^ 2))
    have hae_le : ∀ᵐ t : UnitAddCircle ∂μT,
        ‖invOneSubConjMulCircle wr t‖ ^ 2 ≤ 2 * ‖(1 - toC t)⁻¹‖ ^ 2 := by
      have hae_ne : ∀ᵐ t : UnitAddCircle ∂μT, t ≠ 0 := by
        rw [ae_iff]
        simp
      filter_upwards [hae_ne] with t ht0
      have h1ne : 1 - toC t ≠ 0 := sub_ne_zero.mpr fun h ↦ ht0 <|
        (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).injective
          (Circle.ext (by simpa [AddCircle.homeomorphCircle_apply] using h.symm))
      have hpos1 : 0 < ‖1 - toC t‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h1ne)
      have hden_ge : (1 / 2 : ℝ) * ‖1 - toC t‖ ^ 2 ≤ ‖1 - (r : ℂ) * toC t‖ ^ 2 := by
        rw [norm_sq_one_sub_ofReal_mul_circle r (Circle.norm_coe _)]; nlinarith [sq_nonneg (1 - r)]
      rw [invOneSubConjMulCircle_apply, show (starRingEnd ℂ (wr : ℂ)) = (r : ℂ) by simp [wr]]
      simp only [norm_inv, inv_pow]
      rw [show 2 * (‖1 - toC t‖ ^ 2)⁻¹ = ((1 / 2 : ℝ) * ‖1 - toC t‖ ^ 2)⁻¹ by ring]
      exact inv_anti₀ (by linarith) hden_ge
    rw [← hnorm_rk, h_rk_int]
    exact (integral_mono_ae hint_rk (hint_f.const_mul 2) hae_le).trans_eq (integral_const_mul 2 _)
  let M : ℝ := max I 0 + 1
  have hM_ge : 1 ≤ M := by simp [M]
  let r : ℝ := 1 - (4 * M)⁻¹
  have hr_ge : 1 / 2 ≤ r := by
    have : (4 * M)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith [show r = 1 - (4 * M)⁻¹ from rfl]
  have hr_lt : r < 1 := sub_lt_self 1 (inv_pos.mpr (by linarith))
  have h1r_le : 1 - r ^ 2 ≤ (2 * M)⁻¹ := by
    have h2 : (4 * M)⁻¹ * (2 - (4 * M)⁻¹) ≤ (4 * M)⁻¹ * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [inv_pos.mpr (by linarith : 0 < 4 * M)])
        (inv_nonneg.mpr (by linarith))
    have h3 : (4 * M)⁻¹ * 2 = (2 * M)⁻¹ := by field_simp [show M ≠ 0 by linarith]; norm_num
    linarith [show 1 - r ^ 2 = (4 * M)⁻¹ * (2 - (4 * M)⁻¹) by dsimp only [r]; ring]
  have hinv_ge : 2 * M ≤ (1 - r ^ 2)⁻¹ := (inv_inv (2 * M)).symm ▸ inv_anti₀ (by nlinarith) h1r_le
  linarith [hbound r hr_ge hr_lt, show I < M by simp [M]; linarith [le_max_left I 0]]

/-- Inner-product sesquilinearity witness: Mathlib/TauCeti `⟪·, ·⟫_ℂ` is conjugate-linear in the
first argument and linear in the second argument (opposite to the convention in the source).
-/
theorem inner_product_conjugate_convention :
    ⟪hardyBasis 0, (I : ℂ) • hardyBasis 0⟫_ℂ = I ∧
      ⟪(I : ℂ) • hardyBasis 0, hardyBasis 0⟫_ℂ = -I := by
  have h0 : ⟪hardyBasis 0, hardyBasis 0⟫_ℂ = 1 :=
    inner_self_eq_one_of_norm_eq_one (hardyBasis.orthonormal.1 0)
  refine ⟨?_, ?_⟩
  · rw [inner_smul_right, h0, mul_one]
  · rw [inner_smul_left, h0, mul_one, Complex.conj_I]

/-- Projection-norm missing-square erratum witness: the squared projection norm `‖P_a f‖ ^ 2`
(rather than `‖P_a f‖`) equals `∑ k, ‖⟪takenakaMalmquist a k, f⟫_ℂ‖ ^ 2`; on
`f = (2 : ℂ) • hardyBasis 0` and `a = ![0]`, `‖P_a f‖ = 2 ≠ 4 = ‖P_a f‖ ^ 2`. -/
theorem erratum_projection_norm_missing_square :
    (let a : Fin 1 → Metric.ball (0 : ℂ) 1 := ![0]
    let f : HardySpace := (2 : ℂ) • hardyBasis 0
    ‖(takenakaMalmquistSpan a).starProjection f‖ ≠
        ∑ k : Fin 1, ‖⟪takenakaMalmquist a k, f⟫_ℂ‖ ^ 2 ∧
      ‖(takenakaMalmquistSpan a).starProjection f‖ ^ 2 =
        ∑ k : Fin 1, ‖⟪takenakaMalmquist a k, f⟫_ℂ‖ ^ 2) := by
  let a : Fin 1 → Metric.ball (0 : ℂ) 1 := ![0]
  let f : HardySpace := (2 : ℂ) • hardyBasis 0
  change ‖(takenakaMalmquistSpan a).starProjection f‖ ≠
      ∑ k : Fin 1, ‖⟪takenakaMalmquist a k, f⟫_ℂ‖ ^ 2 ∧
    ‖(takenakaMalmquistSpan a).starProjection f‖ ^ 2 =
      ∑ k : Fin 1, ‖⟪takenakaMalmquist a k, f⟫_ℂ‖ ^ 2
  have hsq : ‖(takenakaMalmquistSpan a).starProjection f‖ ^ 2 =
      ∑ k : Fin 1, ‖⟪takenakaMalmquist a k, f⟫_ℂ‖ ^ 2 :=
    norm_sq_starProjection_takenakaMalmquistSpan a f
  have hf_mem : f ∈ takenakaMalmquistSpan a := by
    have h0 : takenakaMalmquist a 0 = hardyBasis 0 := by
      rw [takenakaMalmquist_zero_index]
      exact normalize_reproducingKernel_zero_eq_hardyBasis_zero
    rw [show f = (2 : ℂ) • hardyBasis 0 from rfl, ← h0, takenakaMalmquistSpan_def]
    exact Submodule.smul_mem _ 2 (Submodule.subset_span ⟨0, rfl⟩)
  have hproj_norm : ‖(takenakaMalmquistSpan a).starProjection f‖ = 2 := by
    rw [Submodule.starProjection_eq_self_iff.mpr hf_mem]
    dsimp only [f]
    rw [norm_smul, hardyBasis.orthonormal.1 0, mul_one]
    norm_num
  refine ⟨?_, hsq⟩
  rw [← hsq, hproj_norm]
  norm_num

/-- Literal `f - c₀` erratum witness: `hardyBasis 2` satisfies `(hardyBasis 2).diskFunction 0 = 0`
(so literal `f - c₀ = f`), yet every `1`-Blaschke approximation has squared error at least
`23 / 27`, whereas the `1`-admissible rational `(3 / 8) * X / (1 - (1 / 2) * X)` achieves squared
error `13 / 16 < 23 / 27` (corresponding to `1`-Blaschke approximation of `backwardShift f`). -/
theorem erratum_literal_minus_c0_not_best_rational :
    (hardyBasis 2).diskFunction 0 = 0 ∧
      (∀ g : HardySpace, IsBlaschkeForm 1 g → (23 / 27 : ℝ) ≤ ‖hardyBasis 2 - g‖ ^ 2) ∧
      (∃ p q : Polynomial ℂ, ∃ hq : IsAdmissibleRationalPair 1 p q,
        ‖hardyBasis 2 - rationalHardy p q (fun _ hz ↦ hq.root_norm_gt_one hz)‖ ^ 2 ≤ 13 / 16 ∧
          (13 / 16 : ℝ) < 23 / 27) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [HardySpace.diskFunction_hardyBasis]
    norm_num
  · intro g hg_form
    obtain ⟨a, hg⟩ := isBlaschkeForm_iff.mp hg_form
    have hopt : ‖hardyBasis 2 - (takenakaMalmquistSpan a).starProjection (hardyBasis 2)‖ ^ 2 ≤
        ‖hardyBasis 2 - g‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (norm_sub_starProjection_takenakaMalmquistSpan_le a (hardyBasis 2) hg)
    have hres : ‖hardyBasis 2 - (takenakaMalmquistSpan a).starProjection (hardyBasis 2)‖ ^ 2 =
        1 - ‖⟪takenakaMalmquist a 0, hardyBasis 2⟫_ℂ‖ ^ 2 := by
      rw [norm_sq_sub_starProjection_takenakaMalmquistSpan, Fin.sum_univ_one,
        hardyBasis.orthonormal.1 2, one_pow]
    have ha0_lt : ‖(a 0 : ℂ)‖ < 1 := mem_ball_zero_iff.mp (a 0).2
    have hcoeff : ‖⟪takenakaMalmquist a 0, hardyBasis 2⟫_ℂ‖ ^ 2 =
        (1 - ‖(a 0 : ℂ)‖ ^ 2) * (‖(a 0 : ℂ)‖ ^ 2) ^ 2 := by
      rw [takenakaMalmquist_zero_index, HardySpace.inner_normalize_reproducingKernel,
        HardySpace.diskFunction_hardyBasis, norm_mul, norm_pow,
        Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (one_sub_sq_norm_pos_of_norm_lt_one ha0_lt).le]
    have hpoly : 0 ≤ (3 * ‖(a 0 : ℂ)‖ ^ 2 - 2) ^ 2 * (3 * ‖(a 0 : ℂ)‖ ^ 2 + 1) := by positivity
    linarith
  · let p : Polynomial ℂ := Polynomial.C (3 / 8 : ℂ) * Polynomial.X
    let q : Polynomial ℂ := 1 - Polynomial.C (1 / 2 : ℂ) * Polynomial.X
    have hq : IsAdmissibleRationalPair 1 p q := by
      rw [isAdmissibleRationalPair_iff_no_common_root]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro z ⟨hzp, hzq⟩
        simp only [p, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, mul_eq_zero] at hzp
        rcases hzp with h0 | rfl
        · norm_num at h0
        · simp [q] at hzq
      · intro h0
        have hev := congrArg (fun r : Polynomial ℂ ↦ r.eval 0) h0
        simp [q] at hev
      · intro z hz
        simp only [q, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sub_eq_zero] at hz
        have hz2 : z = 2 := by linear_combination -2 * hz
        rw [hz2]
        norm_num
      · exact Polynomial.natDegree_mul_le.trans (by simp)
      · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact Polynomial.natDegree_mul_le.trans (by simp)
    let w : Metric.ball (0 : ℂ) 1 := ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩
    let a : Fin 1 → Metric.ball (0 : ℂ) 1 := ![w]
    let h₀ : HardySpace := (takenakaMalmquistSpan a).starProjection (hardyBasis 1)
    have hrat_eq :
        rationalHardy p q (fun _ hz ↦ hq.root_norm_gt_one hz) =
          (0 : ℂ) • hardyBasis 0 + hardyShift h₀ := by
      rw [zero_smul, zero_add, rationalHardy_def, hardyOfDiffContOnCl_eq_iff]
      intro z hz
      have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hh₀ : h₀ = ⟪takenakaMalmquist a 0, hardyBasis 1⟫_ℂ • takenakaMalmquist a 0 := by
        dsimp only [h₀]
        rw [starProjection_takenakaMalmquistSpan_eq_sum, Fin.sum_univ_one]
      have hdisk_h₀ : h₀.diskFunction z = (3 / 8 : ℂ) / (1 - (1 / 2 : ℂ) * z) := by
        have hw_norm : ‖(w : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by simp [w]; norm_num
        have hconj : starRingEnd ℂ (w : ℂ) = (1 / 2 : ℂ) := by
          dsimp [w]; rw [map_div₀, map_one, map_ofNat]
        have hw_val : (w : ℂ) = (1 / 2 : ℂ) := rfl
        have hsqrt_sq : (√(1 - (1 / 4 : ℝ)) : ℂ) * (√(1 - (1 / 4 : ℝ)) : ℂ) = (3 / 4 : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
          norm_num
        rw [hh₀, HardySpace.diskFunction_smul, takenakaMalmquist_zero_index, show a 0 = w from rfl,
          HardySpace.inner_normalize_reproducingKernel, HardySpace.diskFunction_hardyBasis,
          pow_one, HardySpace.diskFunction_normalize_reproducingKernel w hz',
          hconj, hw_norm, hw_val,
          show (3 / 8 : ℂ) / (1 - (1 / 2 : ℂ) * z) =
            (3 / 4 : ℂ) * (1 / 2 : ℂ) * (1 - (1 / 2 : ℂ) * z)⁻¹ by ring]
        linear_combination (1 / 2 : ℂ) * (1 - (1 / 2 : ℂ) * z)⁻¹ * hsqrt_sq
      rw [diskFunction_hardyShift _ hz', hdisk_h₀]
      simp only [p, q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_sub, Polynomial.eval_one]
      ring
    refine ⟨p, q, hq, ?_, by norm_num⟩
    rw [hrat_eq, norm_sq_sub_smul_hardyBasis_zero_add_hardyShift,
      HardySpace.diskFunction_hardyBasis, zero_pow two_ne_zero, sub_self, norm_zero,
      zero_pow two_ne_zero, zero_add, backwardShift_apply_hardyBasis_succ]
    dsimp only [h₀]
    rw [norm_sq_sub_starProjection_takenakaMalmquistSpan, Fin.sum_univ_one,
      hardyBasis.orthonormal.1 1, one_pow, takenakaMalmquist_zero_index,
      show a 0 = w from rfl, HardySpace.inner_normalize_reproducingKernel,
      HardySpace.diskFunction_hardyBasis, pow_one, norm_mul,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp w.2)).le]
    have hw_norm : ‖(w : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by simp [w]; norm_num
    rw [hw_norm]
    norm_num

end FormalizationNotes

end Papers.arxiv_2012_06184
