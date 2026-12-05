module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-pei Lee, "Accelerating Inexact
   Successive Quadratic Approximation for Regularized Optimization Through Manifold
   Identification", arXiv:2012.02522 (v5), https://arxiv.org/abs/2012.02522v5, DOI:
   https://doi.org/10.1007/s10107-022-01916-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ManifoldIdentification
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2012_02522.Defs

import PaperLib.Dynamics.HybridSystem.BasicCondition
import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
import PaperLib.Optimization.NonsmoothOptimization.CompositeWeakMoreau
import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Sort
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# $\ell_1$-Regularized Logistic Regression on $\mathbb{R}^d$

$\ell_1$-regularized logistic regression on genuine Euclidean carriers, including convexity,
explicit Lipschitz gradient smoothness, convex subdifferential characterization, and embedded
partial smoothness of the $\ell_1$ norm relative to the active coordinate subspace, proved under
standard Lean axioms.

## Main declarations

- `l1NormReg`, `l1ActiveManifold`, `isGammaZero_l1NormReg`, `mem_subdifferential_l1NormReg_iff`,
  `isEmbeddedPartlySmoothAt_l1NormReg`: $\ell_1$ regularizer on $\mathbb{R}^d$, its convex
  subdifferential, and embedded partial smoothness relative to the active coordinate subspace.
- `logisticLoss`, `logisticLossGrad`, `convexOn_logisticLoss`, `hasLipschitzGrad_logisticLoss`:
  $\ell_1$-regularized logistic regression loss, gradient, convexity, and global smoothness.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_02522

open Filter Set Topology
open scoped ContDiff InnerProductSpace Manifold

section L1Logistic

/-- Scaled $\ell_1$ regularizer `Ψ(x) = λ ∑_i |x_i|` on `ℝ^d` as an extended-real function. -/
def l1NormReg {d : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  ((lam * ∑ i : Fin d, |x i| : ℝ) : EReal)

/-- Defining formula for `l1NormReg`. -/
theorem l1NormReg_def {d : ℕ} (lam : ℝ) :
    l1NormReg (d := d) lam = fun x ↦ ((lam * ∑ i : Fin d, |x i| : ℝ) : EReal) :=
  (rfl)

/-- Pointwise evaluation of `l1NormReg`. -/
@[simp]
theorem l1NormReg_apply {d : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    l1NormReg lam x = ((lam * ∑ i : Fin d, |x i| : ℝ) : EReal) :=
  (rfl)

/-- Active coordinate subspace `M_x = {y ∈ ℝ^d | ∀ i, x_i = 0 → y_i = 0}` for the $\ell_1$ norm. -/
def l1ActiveManifold {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin d, x i = 0 → y i = 0}

/-- Defining formula for `l1ActiveManifold`. -/
theorem l1ActiveManifold_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    l1ActiveManifold x = {y | ∀ i : Fin d, x i = 0 → y i = 0} :=
  (rfl)

/-- Membership characterization for `l1ActiveManifold`. -/
@[simp]
theorem mem_l1ActiveManifold_iff {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} :
    y ∈ l1ActiveManifold x ↔ ∀ i : Fin d, x i = 0 → y i = 0 :=
  Iff.rfl

/-- Real-valued $\ell_1$ norm `x ↦ λ ∑_i |x_i|` is convex for `0 ≤ λ`. -/
private lemma convexOn_l1NormReal {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ lam * ∑ i : Fin d, |x i|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  have hsum : ∑ i : Fin d, |(a • x + b • y) i| ≤
      a * ∑ i : Fin d, |x i| + b * ∑ i : Fin d, |y i| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * x i + b * y i|
        ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hmul := mul_le_mul_of_nonneg_left hsum hlam
  simpa [smul_eq_mul, mul_add, mul_left_comm] using hmul

/-- For `0 ≤ lam`, `l1NormReg lam` belongs to `Γ₀`. -/
theorem isGammaZero_l1NormReg {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    IsGammaZero (l1NormReg (d := d) lam) := by
  rw [isGammaZero_iff, TauCeti.isProper_iff]
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    simp only [mem_ofPred_eq, l1NormReg_apply, EReal.coe_le_coe_iff] at hp hq ⊢
    have hconv := (convexOn_l1NormReal (d := d) hlam).2 (mem_univ p.1) (mem_univ q.1) ha hb hab
    have hlin : a * (lam * ∑ i, |p.1 i|) + b * (lam * ∑ i, |q.1 i|) ≤ a * p.2 + b * q.2 :=
      add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
    simpa [smul_eq_mul] using hconv.trans hlin
  · have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ lam * ∑ i : Fin d, |x i|) := by
      fun_prop
    exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous

/-- Coordinatewise characterization of the convex subdifferential of `l1NormReg lam`. -/
theorem mem_subdifferential_l1NormReg_iff {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {x v : EuclideanSpace ℝ (Fin d)} :
    v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (l1NormReg lam) x ↔
      ∀ i : Fin d, (0 < x i → v i = lam) ∧ (x i < 0 → v i = -lam) ∧ (x i = 0 → |v i| ≤ lam) := by
  rw [TauCeti.mem_subdifferential_iff]
  constructor
  · intro hv i
    have hstep : ∀ t : ℝ, lam * |x i| + t * v i ≤ lam * |x i + t| := fun t ↦ by
      have hz := hv.2.2 (x + t • EuclideanSpace.single i (1 : ℝ))
      simp only [l1NormReg_apply, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hz
      have hinner : ⟪(x + t • EuclideanSpace.single i (1 : ℝ)) - x, v⟫_ℝ = t * v i := by
        rw [add_sub_cancel_left, inner_smul_left, EuclideanSpace.inner_single_left]
        simp
      rw [hinner] at hz
      have hsum : ∑ j : Fin d, |(x + t • EuclideanSpace.single i (1 : ℝ)) j| -
          ∑ j : Fin d, |x j| = |x i + t| - |x i| := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]
        · intro j _ hji
          simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      nlinarith
    refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_, fun hzero ↦ ?_⟩
    · have h1 := hstep 1
      have h2 := hstep (-x i)
      rw [abs_of_pos hpos, abs_of_pos (by linarith : 0 < x i + 1)] at h1
      rw [abs_of_pos hpos, add_neg_cancel, abs_zero] at h2
      nlinarith
    · have h1 := hstep (-1)
      have h2 := hstep (-x i)
      rw [abs_of_neg hneg, abs_of_neg (by linarith : x i + -1 < 0)] at h1
      rw [abs_of_neg hneg, add_neg_cancel, abs_zero] at h2
      nlinarith
    · have h1 := hstep 1
      have h2 := hstep (-1)
      rw [hzero, abs_zero, zero_add, abs_one] at h1
      rw [hzero, abs_zero, zero_add, abs_neg, abs_one] at h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hcoord
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
    simp only [l1NormReg_apply, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hinner : ⟪z - x, v⟫_ℝ = ∑ i : Fin d, v i * (z i - x i) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [PiLp.sub_apply]
    rw [hinner, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases hcoord i with ⟨hpos, hneg, hzero⟩
    rcases lt_trichotomy (x i) 0 with hlt | heq | hgt
    · rw [hneg hlt, abs_of_neg hlt]
      have hz : -z i ≤ |z i| := neg_le_abs (z i)
      nlinarith
    · rw [heq, abs_zero, sub_zero, mul_zero, zero_add]
      calc v i * z i ≤ |v i * z i| := le_abs_self _
        _ = |v i| * |z i| := abs_mul _ _
        _ ≤ lam * |z i| := mul_le_mul_of_nonneg_right (hzero heq) (abs_nonneg _)
    · rw [hpos hgt, abs_of_pos hgt]
      have hz : z i ≤ |z i| := le_abs_self (z i)
      nlinarith

/-- For `0 < lam`, `l1NormReg lam` is partly smooth at every `x ∈ ℝ^d` relative to the active
coordinate subspace `l1ActiveManifold x`. -/
theorem isEmbeddedPartlySmoothAt_l1NormReg {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) :
    VariationalAnalysis.IsEmbeddedPartlySmoothAt (l1NormReg lam) (l1ActiveManifold x) x := by
  have hgz : IsGammaZero (l1NormReg (d := d) lam) := isGammaZero_l1NormReg hlam.le
  have hccp : NonsmoothOptimization.IsClosedConvexProper (l1NormReg (d := d) lam) :=
    NonsmoothOptimization.isClosedConvexProper_iff.2
      ⟨hgz.isProper, hgz.lowerSemicontinuous, hgz.convex_epigraph⟩
  have hsub_eq : ∀ y : EuclideanSpace ℝ (Fin d),
      VariationalAnalysis.innerLimitingSubdiff (l1NormReg lam) y =
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (l1NormReg lam) y := fun y ↦
    NonsmoothOptimization.innerLimitingSubdiff_eq_subdifferential_of_isClosedConvexProper hccp y
  have hfrech_eq : ∀ y : EuclideanSpace ℝ (Fin d),
      VariationalAnalysis.innerFrechetSubdiff (l1NormReg lam) y =
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (l1NormReg lam) y := fun y ↦
    NonsmoothOptimization.innerFrechetSubdiff_eq_subdifferential_of_isClosedConvexProper hccp y
  -- Zero-coordinate set `Z` and continuous linear submersion `π` onto the zero coordinates.
  let Z : Finset (Fin d) := Finset.univ.filter (fun i ↦ x i = 0)
  have hZ_card : Z.card ≤ d := by
    simpa [Fintype.card_fin] using Z.card_le_univ
  let m : ℕ := d - Z.card
  have hm_le : m ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; exact Nat.sub_le d Z.card
  have hdim_eq : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - m = Z.card := by
    rw [finrank_euclideanSpace_fin]; exact Nat.sub_sub_self hZ_card
  let eIdx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - m) ≃o Z :=
    (Fin.castOrderIso hdim_eq).trans (Z.orderIsoOfFin rfl)
  let πLin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - m) → ℝ) :=
    { toFun := fun y j ↦ y (eIdx j).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let π : EuclideanSpace ℝ (Fin d) →L[ℝ]
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - m) → ℝ) := πLin.toContinuousLinearMap
  have hπ_apply : ∀ (y : EuclideanSpace ℝ (Fin d))
      (j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - m)), π y j = y (eIdx j).1 :=
    fun _ _ ↦ rfl
  have hπ_zero_iff : ∀ y : EuclideanSpace ℝ (Fin d), π y = 0 ↔ y ∈ l1ActiveManifold x := fun y ↦ by
    constructor
    · intro h i hi
      have hiZ : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hj := congr_fun h (eIdx.symm ⟨i, hiZ⟩)
      rw [hπ_apply] at hj
      simpa using hj
    · intro hy; ext j
      rw [hπ_apply]
      have hjZ : (eIdx j).1 ∈ Z := (eIdx j).2
      exact hy (eIdx j).1 (Finset.mem_filter.mp hjZ).2
  have hπ_surj : Function.Surjective π := fun w ↦ by
    refine ⟨WithLp.toLp 2 fun i ↦ if hi : i ∈ Z then w (eIdx.symm ⟨i, hi⟩) else 0, ?_⟩
    ext j
    rw [hπ_apply]
    simp [(eIdx j).2]
  -- Open neighborhood `U` preserving the signs of all nonzero coordinates of `x`.
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ i ∈ (Finset.univ.filter fun i : Fin d ↦ x i ≠ 0), {y | 0 < x i * y i}
  have hU_open : IsOpen U := isOpen_biInter_finset fun i _ ↦
    isOpen_lt continuous_const (continuous_const.mul (EuclideanSpace.proj i).continuous)
  have hxU : x ∈ U := by
    simp only [U, mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi; exact mul_self_pos.mpr hi
  have hπ_surj_mf : ∀ y : EuclideanSpace ℝ (Fin d),
      Function.Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - m) → ℝ) π y) := fun y ↦ by
    rw [mfderiv_eq_fderiv, π.fderiv]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (π y)).symm.surjective.comp
      (hπ_surj.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).surjective)
  have hsubm : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 2 m
      (l1ActiveManifold x ∩ U) := by
    refine Manifold.isEmbeddedSubmanifold_of_local_submersion (by norm_num) hm_le fun y hy ↦ ?_
    refine ⟨U, π, hU_open, hy.2, π.contMDiff.contMDiffOn, ?_, hπ_surj_mf y⟩
    ext z; simp [hπ_zero_iff, and_comm]
  -- Linear smooth representative `g` agreeing with `l1NormReg lam` on `l1ActiveManifold x ∩ U`.
  let sgn : Fin d → ℝ := fun i ↦ if 0 < x i then 1 else if x i < 0 then -1 else 0
  let gLin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ lam * ∑ i : Fin d, sgn i * y i
      map_add' := fun y₁ y₂ ↦ by
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [show ∑ i : Fin d, sgn i * (c * y i) = c * ∑ i : Fin d, sgn i * y i by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring]
        ring }
  let g : EuclideanSpace ℝ (Fin d) → ℝ := gLin.toContinuousLinearMap
  have hg_cd : ContDiffOn ℝ 2 g U := gLin.toContinuousLinearMap.contDiff.contDiffOn
  have hg_eq : ∀ y ∈ l1ActiveManifold x ∩ U, l1NormReg lam y = (g y : EReal) := fun y hy ↦ by
    simp only [l1NormReg_apply, EReal.coe_eq_coe_iff, g, gLin,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (x i) 0 with hlt | heq | hgt
    · have hmul : 0 < x i * y i := by
        have h := hy.2
        simp only [U, mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h i hlt.ne
      have hy_neg : y i < 0 := by nlinarith
      simp [sgn, not_lt.mpr hlt.le, hlt, abs_of_neg hy_neg]
    · have hy0 : y i = 0 := hy.1 i heq
      simp [sgn, heq, hy0]
    · have hmul : 0 < x i * y i := by
        have h := hy.2
        simp only [U, mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h i hgt.ne'
      have hy_pos : 0 < y i := by nlinarith
      simp [sgn, hgt, abs_of_pos hy_pos]
  -- Center subgradient `v₀` at `x`.
  let v₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ lam * sgn i
  have hv₀_mem : v₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (l1NormReg lam) x := by
    rw [mem_subdifferential_l1NormReg_iff hlam.le]
    intro i
    refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_, fun heq ↦ ?_⟩
    · simp [v₀, sgn, hgt]
    · simp [v₀, sgn, not_lt.mpr hlt.le, hlt]
    · simp [v₀, sgn, heq, hlam.le]
  -- `innerLimitingSubdiff (l1NormReg lam)` is constant on `l1ActiveManifold x ∩ U`.
  have hsub_const : ∀ y ∈ l1ActiveManifold x ∩ U,
      VariationalAnalysis.innerLimitingSubdiff (l1NormReg lam) y =
        VariationalAnalysis.innerLimitingSubdiff (l1NormReg lam) x := fun y hy ↦ by
    rw [hsub_eq y, hsub_eq x]
    ext v
    rw [mem_subdifferential_l1NormReg_iff hlam.le, mem_subdifferential_l1NormReg_iff hlam.le]
    refine forall_congr' fun i ↦ ?_
    rcases lt_trichotomy (x i) 0 with hlt | heq | hgt
    · have hmul : 0 < x i * y i := by
        have h := hy.2
        simp only [U, mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h i hlt.ne
      have hy_neg : y i < 0 := by nlinarith
      constructor
      · intro h; exact ⟨fun _ ↦ by linarith, fun _ ↦ h.2.1 hy_neg, fun _ ↦ by linarith⟩
      · intro h; exact ⟨fun _ ↦ by linarith, fun _ ↦ h.2.1 hlt, fun _ ↦ by linarith⟩
    · have hy0 : y i = 0 := hy.1 i heq
      constructor
      · intro h; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith, fun _ ↦ h.2.2 hy0⟩
      · intro h; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith, fun _ ↦ h.2.2 heq⟩
    · have hmul : 0 < x i * y i := by
        have h := hy.2
        simp only [U, mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h i hgt.ne'
      have hy_pos : 0 < y i := by nlinarith
      constructor
      · intro h; exact ⟨fun _ ↦ h.1 hy_pos, fun _ ↦ by linarith, fun _ ↦ by linarith⟩
      · intro h; exact ⟨fun _ ↦ h.1 hgt, fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  -- Tangent subspace of `l1ActiveManifold x` at `x` mapped into the ambient space.
  have htang : (Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (l1ActiveManifold x) x).map
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toLinearMap =
      LinearMap.ker π.toLinearMap := by
    have hker := Manifold.submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (r := (2 : ℕ∞ω)) (by norm_num) hU_open hxU
      (show x ∈ l1ActiveManifold x from fun _ h ↦ h)
      π.contMDiff.contMDiffOn
      (show l1ActiveManifold x ∩ U = {y ∈ U | π y = 0} by ext z; simp [hπ_zero_iff, and_comm])
      (hπ_surj_mf x)
    rw [hker, mfderiv_eq_fderiv, π.fderiv]
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
    let e₀ := NormedSpace.fromTangentSpace (𝕜 := ℝ) (π x)
    ext u
    simp only [Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    refine ⟨fun ⟨v, hv, heq⟩ ↦ heq ▸ e₀.symm.injective (hv.trans (map_zero _).symm),
      fun hu ↦ ⟨e.symm u, ?_, e.apply_symm_apply u⟩⟩
    change e₀.symm (π (e (e.symm u))) = 0
    rw [e.apply_symm_apply, hu]
    exact map_zero _
  -- Assemble all 6 conjuncts of `IsEmbeddedPartlySmoothAt`.
  rw [VariationalAnalysis.isEmbeddedPartlySmoothAt_iff]
  refine ⟨fun _ h ↦ h, ⟨U, hU_open, hxU, m, hsubm, g, hg_cd, hg_eq⟩, ?_, ?_, ?_, ?_⟩
  · -- Local finiteness, nonemptiness, and subdifferential regularity along `M`.
    refine Filter.eventually_of_mem (mem_nhdsWithin.mpr ⟨U, hU_open, hxU, Subset.rfl⟩)
      fun y hy ↦ ?_
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_, by rw [hsub_eq y, hfrech_eq y]⟩
    rw [hsub_const y ⟨hy.2, hy.1⟩, hsub_eq x]
    exact ⟨v₀, hv₀_mem⟩
  · -- `(affineSpan ℝ (innerLimitingSubdiff (l1NormReg lam) x)).direction = (T_M x)ᗮ`.
    rw [direction_affineSpan, hsub_eq, htang]
    ext w
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hw u hu
      have hu_mem : u ∈ l1ActiveManifold x := (hπ_zero_iff u).mp (LinearMap.mem_ker.mp hu)
      have hsub : vectorSpan ℝ (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (l1NormReg lam) x) ≤
          Submodule.span ℝ (Set.range fun i : Z ↦ EuclideanSpace.single i.1 (1 : ℝ)) := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
        rw [mem_subdifferential_l1NormReg_iff hlam.le] at hv₁ hv₂
        have hdecomp : v₁ - v₂ =
            ∑ i ∈ Z, (v₁ i - v₂ i) • EuclideanSpace.single i (1 : ℝ) := by
          ext j
          simp only [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
            EuclideanSpace.single, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq]
          by_cases hj : j ∈ Z
          · simp [hj]
          · simp only [hj, ite_false]
            have hxj : x j ≠ 0 := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
            rcases lt_or_gt_of_ne hxj with hlt | hgt
            · rw [(hv₁ j).2.1 hlt, (hv₂ j).2.1 hlt, sub_self]
            · rw [(hv₁ j).1 hgt, (hv₂ j).1 hgt, sub_self]
        change v₁ - v₂ ∈ Submodule.span ℝ _
        rw [hdecomp]
        refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      have hw' := hsub hw
      have hzero_on : ∀ i : Z, ⟪u, EuclideanSpace.single i.1 (1 : ℝ)⟫_ℝ = 0 := fun i ↦ by
        rw [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
        exact hu_mem i.1 (Finset.mem_filter.mp i.2).2
      have : ∀ z ∈ Submodule.span ℝ (Set.range fun i : Z ↦ EuclideanSpace.single i.1 (1 : ℝ)),
          ⟪u, z⟫_ℝ = 0 := fun z hz ↦ by
        refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
          rw [inner_add_right, ha, hb, add_zero])
          (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hz
        rintro _ ⟨i, rfl⟩; exact hzero_on i
      exact this w hw'
    · intro hw
      have hw_off : ∀ i : Fin d, x i ≠ 0 → w i = 0 := fun i hi ↦ by
        have hei : EuclideanSpace.single i (1 : ℝ) ∈ LinearMap.ker π.toLinearMap := by
          rw [LinearMap.mem_ker]; exact (hπ_zero_iff _).mpr fun j hj ↦ by
            simp [EuclideanSpace.single, show j ≠ i from fun h ↦ hi (h ▸ hj)]
        have h0 := hw _ hei
        rwa [EuclideanSpace.inner_single_left, map_one, one_mul] at h0
      have hdecomp : w = ∑ i ∈ Z, w i • EuclideanSpace.single i (1 : ℝ) := by
        ext j
        simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, EuclideanSpace.single,
          PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
        by_cases hj : j ∈ Z
        · simp [hj]
        · simp only [hj, ite_false]
          exact hw_off j fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      rw [hdecomp]
      refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
      have hxi : x i = 0 := (Finset.mem_filter.mp hi).2
      let v₁ : EuclideanSpace ℝ (Fin d) := v₀ + lam • EuclideanSpace.single i (1 : ℝ)
      have hv₁_mem : v₁ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (l1NormReg lam) x := by
        rw [mem_subdifferential_l1NormReg_iff hlam.le]
        intro j
        by_cases hji : j = i
        · subst hji
          refine ⟨fun hgt ↦ (hgt.ne' hxi).elim, fun hlt ↦ (hlt.ne hxi).elim, fun _ ↦ ?_⟩
          simp [v₁, v₀, sgn, hxi, EuclideanSpace.single, abs_of_pos hlam]
        · have hv₀c := (mem_subdifferential_l1NormReg_iff hlam.le).mp hv₀_mem j
          have heq : v₁ j = v₀ j := by
            simp [v₁, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, hji]
          simpa [heq] using hv₀c
      have hdiff : lam • EuclideanSpace.single i (1 : ℝ) ∈
          vectorSpan ℝ (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
            (l1NormReg lam) x) := by
        have h := vsub_mem_vectorSpan ℝ hv₁_mem hv₀_mem
        simpa [v₁, vsub_eq_sub, add_sub_cancel_left] using h
      have hsmul := Submodule.smul_mem _ lam⁻¹ hdiff
      simpa [smul_smul, inv_mul_cancel₀ hlam.ne'] using hsmul
  · -- Lower semicontinuity of `y ↦ ∂(l1NormReg lam)(y)` along `M` at `x`.
    intro V _ hne
    refine Filter.eventually_of_mem (mem_nhdsWithin.mpr ⟨U, hU_open, hxU, Subset.rfl⟩)
      fun y hy ↦ ?_
    rwa [hsub_const y ⟨hy.2, hy.1⟩]
  · -- Outer semicontinuity of `y ↦ ∂(l1NormReg lam)(y)` along `M` at `x`.
    rw [Dynamics.isOuterSemicontinuousWithinAt_iff]
    intro xs ys y hxsM hxst hyst hyt
    have hmem_ev : ∀ᶠ n in atTop,
        ys n ∈ VariationalAnalysis.innerLimitingSubdiff (l1NormReg lam) x := by
      filter_upwards [hxst.eventually (hU_open.mem_nhds hxU)] with n hxnU
      rw [← hsub_const (xs n) ⟨hxsM n, hxnU⟩]
      exact hyst n
    exact (VariationalAnalysis.isClosed_innerLimitingSubdiff (l1NormReg lam) x).mem_of_tendsto
      hyt hmem_ev

/-- Logistic loss `f(x) = ∑_i log(1 + exp(-b_i ⟪a_i, x⟫))` on `ℝ^d`. -/
def logisticLoss {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, Real.log (1 + Real.exp (-(b i) * ⟪a i, x⟫_ℝ))

/-- Defining formula for `logisticLoss`. -/
theorem logisticLoss_def {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    logisticLoss a b = fun x ↦ ∑ i : Fin n, Real.log (1 + Real.exp (-(b i) * ⟪a i, x⟫_ℝ)) :=
  (rfl)

/-- Pointwise evaluation of `logisticLoss`. -/
@[simp]
theorem logisticLoss_apply {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    logisticLoss a b x = ∑ i : Fin n, Real.log (1 + Real.exp (-(b i) * ⟪a i, x⟫_ℝ)) :=
  (rfl)

/-- Gradient `∇f(x) = ∑_i (-b_i / (1 + exp(b_i ⟪a_i, x⟫))) a_i` of `logisticLoss`. -/
def logisticLossGrad {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin n, (-(b i) / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) • a i

/-- Defining formula for `logisticLossGrad`. -/
theorem logisticLossGrad_def {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    logisticLossGrad a b =
      fun x ↦ ∑ i : Fin n, (-(b i) / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) • a i :=
  (rfl)

/-- Pointwise evaluation of `logisticLossGrad`. -/
@[simp]
theorem logisticLossGrad_apply {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    logisticLossGrad a b x =
      ∑ i : Fin n, (-(b i) / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) • a i :=
  (rfl)

/-- Derivative of the scalar logistic function `t ↦ log(1 + exp(-t))`. -/
private lemma hasDerivAt_scalarLogistic (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp (-s))) (-(1 / (1 + Real.exp t))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t) |>.const_add 1
  have hpos : 1 + Real.exp (-t) ≠ 0 := (add_pos zero_lt_one (Real.exp_pos (-t))).ne'
  have hlog := h1.log hpos
  have heq : -Real.exp (-t) / (1 + Real.exp (-t)) = -(1 / (1 + Real.exp t)) := by
    have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have hpos' : 1 + Real.exp t ≠ 0 := (add_pos zero_lt_one (Real.exp_pos t)).ne'
    rw [Real.exp_neg]
    field_simp [hexp, hpos']
    ring
  rwa [heq] at hlog

/-- The scalar logistic function `t ↦ log(1 + exp(-t))` is convex on `ℝ`. -/
private lemma convexOn_scalarLogistic :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) := by
  refine MonotoneOn.convexOn_of_deriv convex_univ
    (fun t _ ↦ (hasDerivAt_scalarLogistic t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hasDerivAt_scalarLogistic t).differentiableAt.differentiableWithinAt) ?_
  intro u _ v _ huv
  rw [(hasDerivAt_scalarLogistic u).deriv, (hasDerivAt_scalarLogistic v).deriv]
  have h1 : 0 < 1 + Real.exp u := add_pos zero_lt_one (Real.exp_pos u)
  have h2 : 1 + Real.exp u ≤ 1 + Real.exp v := by linarith [Real.exp_le_exp.mpr huv]
  exact neg_le_neg (one_div_le_one_div_of_le h1 h2)

/-- The scalar logistic derivative `t ↦ -1 / (1 + exp t)` is `(1/4)`-Lipschitz. -/
private lemma abs_sub_scalarLogisticDeriv_le (u v : ℝ) :
    |-(1 / (1 + Real.exp u)) - -(1 / (1 + Real.exp v))| ≤ (1 / 4 : ℝ) * |u - v| := by
  let σ : ℝ → ℝ := fun t ↦ -(1 / (1 + Real.exp t))
  have hσ_deriv : ∀ t : ℝ, HasDerivAt σ (Real.exp t / (1 + Real.exp t) ^ 2) t := fun t ↦ by
    have hpos : 1 + Real.exp t ≠ 0 := (add_pos zero_lt_one (Real.exp_pos t)).ne'
    have hd := (((Real.hasDerivAt_exp t).const_add 1).inv hpos).neg
    convert hd using 1
    · ext s; simp [σ, one_div]
    · simp [div_eq_mul_inv]
  have hbound : ∀ t : ℝ, ‖Real.exp t / (1 + Real.exp t) ^ 2‖ ≤ (1 / 4 : ℝ) := fun t ↦ by
    have hpos : 0 < (1 + Real.exp t) ^ 2 := sq_pos_of_pos (add_pos zero_lt_one (Real.exp_pos t))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos t).le hpos.le),
      div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_nonneg (1 - Real.exp t)]
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hσ_deriv t).hasDerivWithinAt) (fun t _ ↦ hbound t) convex_univ
    (mem_univ v) (mem_univ u)
  simpa [σ, Real.norm_eq_abs] using hlip

/-- `logisticLoss a b` is convex on `ℝ^d`. -/
theorem convexOn_logisticLoss {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (logisticLoss a b) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  simp only [logisticLoss_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := (b i) • (innerSL ℝ (a i)).toLinearMap
  have hcomp := (convexOn_scalarLogistic.comp_linearMap L).2 (mem_univ x) (mem_univ y) hs ht hst
  simpa [L, smul_eq_mul, neg_mul] using hcomp

/-- `logisticLoss a b` has Lipschitz gradient `logisticLossGrad a b` with explicit positive constant
`L = (1/4) ∑_i b_i^2 ‖a_i‖^2 + 1`. -/
theorem hasLipschitzGrad_logisticLoss {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) :
    TauCeti.HasLipschitzGrad ((1 / 4 : ℝ) * ∑ i : Fin n, (b i) ^ 2 * ‖a i‖ ^ 2 + 1)
      (logisticLoss a b) (logisticLossGrad a b) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hterm : ∀ i : Fin n,
        HasFDerivAt (fun z ↦ Real.log (1 + Real.exp (-(b i) * ⟪a i, z⟫_ℝ)))
          (innerSL ℝ ((-(b i) / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) • a i)) x := fun i ↦ by
      let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (b i) • innerSL ℝ (a i)
      have hcomp := (hasDerivAt_scalarLogistic (L x)).comp_hasFDerivAt x L.hasFDerivAt
      have hfun : (fun z ↦ Real.log (1 + Real.exp (-(b i) * ⟪a i, z⟫_ℝ))) =
          (fun t ↦ Real.log (1 + Real.exp (-t))) ∘ L := by
        ext z; simp [L, neg_mul]
      have hlin : (-(1 / (1 + Real.exp (L x)))) • L =
          innerSL ℝ ((-(b i) / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) • a i) := by
        ext v
        simp only [L, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
          inner_smul_left, RCLike.conj_to_real]
        ring
      rw [hfun, ← hlin]
      exact hcomp
    have hsum := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    have hlin_sum : (∑ i : Fin n,
        innerSL ℝ ((-(b i) / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) • a i)) =
        innerSL ℝ (logisticLossGrad a b x) := by
      ext v
      simp [logisticLossGrad_apply, innerSL_apply_apply]
    rw [logisticLoss_def, ← hlin_sum]
    convert hsum using 1
    ext z
    simp
  · have hdiff : logisticLossGrad a b x - logisticLossGrad a b y =
        ∑ i : Fin n,
          ((-(b i) / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) -
            (-(b i) / (1 + Real.exp (b i * ⟪a i, y⟫_ℝ)))) • a i := by
      simp only [logisticLossGrad_apply, ← Finset.sum_sub_distrib, sub_smul]
    rw [hdiff]
    calc ‖∑ i : Fin n,
            ((-(b i) / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) -
              (-(b i) / (1 + Real.exp (b i * ⟪a i, y⟫_ℝ)))) • a i‖
        ≤ ∑ i : Fin n,
            ‖((-(b i) / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) -
              (-(b i) / (1 + Real.exp (b i * ⟪a i, y⟫_ℝ)))) • a i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, (1 / 4 : ℝ) * ((b i) ^ 2 * ‖a i‖ ^ 2) * ‖x - y‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hfac : -(b i) / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ)) -
              -(b i) / (1 + Real.exp (b i * ⟪a i, y⟫_ℝ)) =
              b i * (-(1 / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) -
                -(1 / (1 + Real.exp (b i * ⟪a i, y⟫_ℝ)))) := by ring
          rw [hfac, abs_mul]
          have hlip := abs_sub_scalarLogisticDeriv_le (b i * ⟪a i, x⟫_ℝ) (b i * ⟪a i, y⟫_ℝ)
          have hcs : |b i * ⟪a i, x⟫_ℝ - b i * ⟪a i, y⟫_ℝ| ≤ |b i| * ‖a i‖ * ‖x - y‖ := by
            rw [← mul_sub, ← inner_sub_right, abs_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (a i) (x - y)) (abs_nonneg _)
          have hstep1 : |-(1 / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) -
              -(1 / (1 + Real.exp (b i * ⟪a i, y⟫_ℝ)))| ≤
              (1 / 4 : ℝ) * (|b i| * ‖a i‖ * ‖x - y‖) :=
            hlip.trans (mul_le_mul_of_nonneg_left hcs (by norm_num))
          have hstep2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hstep1 (abs_nonneg (b i))) (norm_nonneg (a i))
          have hsq : |b i| * ((1 / 4 : ℝ) * (|b i| * ‖a i‖ * ‖x - y‖)) * ‖a i‖ =
              (1 / 4 : ℝ) * ((b i) ^ 2 * ‖a i‖ ^ 2) * ‖x - y‖ := by
            rw [show |b i| * ((1 / 4 : ℝ) * (|b i| * ‖a i‖ * ‖x - y‖)) * ‖a i‖ =
                (1 / 4 : ℝ) * ((|b i| * |b i|) * (‖a i‖ * ‖a i‖)) * ‖x - y‖ by ring,
              ← sq, ← sq, sq_abs]
          linarith
      _ = ((1 / 4 : ℝ) * ∑ i : Fin n, (b i) ^ 2 * ‖a i‖ ^ 2) * ‖x - y‖ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ ((1 / 4 : ℝ) * ∑ i : Fin n, (b i) ^ 2 * ‖a i‖ ^ 2 + 1) * ‖x - y‖ := by
          nlinarith [norm_nonneg (x - y)]

end L1Logistic

end Papers.arxiv_2012_02522
