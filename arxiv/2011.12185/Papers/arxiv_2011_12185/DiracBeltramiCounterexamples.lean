module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Duse, "A generalized Montel theorem
   for a class of first order elliptic equations with measurable coefficients",
   arXiv:2011.12185, https://arxiv.org/abs/2011.12185v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.DiracBeltrami
public import PaperLib.Analysis.EllipticPDE.HodgeDiracEnergy
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.PDE.SemilinearParabolicSystem.Defs
public import PaperLib.Analysis.Sobolev.Duality.Basic

import PaperLib.Analysis.EllipticPDE.DiracBeltramiCaccioppoli
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Counterexamples for Dirac--Beltrami Caccioppoli Constants and Global `H¹` Compactness

This module constructs explicit counterexamples refuting three flawed claims in Erik Duse's
paper (`arXiv:2011.12185`), proved unconditionally under standard Lean axioms:

1. **`counterexample_eq_Cap_constant_depends_on_n`**: refutes `eq:Cap`
   (`main.tex:288-291`) claiming a constant `C` depending only on `n` (independent of `M₀ < 1`).
2. **`counterexample_eq_Cap2_constant_depends_on_nUV`**: refutes `eq:Cap2`
   (`main.tex:292-296`) and `main.tex:342` claiming `C'` depends only on `(n, U, V)` (or `1`).
3. **`counterexample_prop1_no_global_h1_convergence`**: refutes global strong `H¹(Ω; ⋀)`
   convergence claimed in Proposition 0.1 (`prop:Mont`, `main.tex:308,326`).
-/

public section

namespace Papers.arxiv_2011_12185

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace Real Topology

/-! ### Section 1: Exterior-Form and Sobolev Derivative Helpers on `ℝ²` -/

section Helpers

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private lemma fin2_sum {M : Type*} [AddCommMonoid M] (f : Finset (Fin 2) → M) :
    ∑ s : Finset (Fin 2), f s = f ∅ + f {0} + f {1} + f Finset.univ := by
  have hs : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by decide
  rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; abel

private noncomputable def singlePiLpL {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Finset (Fin 2)) : X →L[ℝ] PiLp 2 (fun _ : Finset (Fin 2) ↦ X) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun t ↦ if t = s then u else 0)
      map_add' := fun u v ↦ PiLp.ext fun t ↦ by
        rw [PiLp.add_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
        split_ifs <;> simp
      map_smul' := fun c u ↦ PiLp.ext fun t ↦ by
        rw [PiLp.smul_apply, RingHom.id_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
        split_ifs <;> simp }
    1 fun u ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg u); rw [PiLp.norm_sq_eq_of_L2]
      have hterm (t : Finset (Fin 2)) :
          ‖(if t = s then u else 0 : X)‖ ^ 2 = if t = s then ‖u‖ ^ 2 else 0 := by
        split_ifs <;> simp
      change (∑ t : Finset (Fin 2), ‖(if t = s then u else 0 : X)‖ ^ 2) ≤ ‖u‖ ^ 2
      simp_rw [hterm]; simp

private lemma singlePiLpL_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s t : Finset (Fin 2)) (u : X) : singlePiLpL s u t = if t = s then u else 0 := by
  rw [singlePiLpL, LinearMap.mkContinuous_apply]; rfl

private lemma singlePiLpL_apply_of_ne {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s t : Finset (Fin 2)} (h : t ≠ s) (u : X) : singlePiLpL s u t = 0 := by
  rw [singlePiLpL_apply, ite_eq_right_iff.mpr fun ht ↦ (h ht).elim]

private noncomputable def zeroTwoForm {Ω : Opens R2} (U W : TauCeti.W1p volume Ω 2) :
    EllipticPDE.ExteriorFormH1 Ω :=
  EllipticPDE.zeroFormOfW1p U + singlePiLpL (Finset.univ : Finset (Fin 2)) W

private lemma zeroTwoForm_apply_empty {Ω : Opens R2} (U W : TauCeti.W1p volume Ω 2) :
    zeroTwoForm U W ∅ = U := by
  rw [zeroTwoForm, PiLp.add_apply, EllipticPDE.zeroFormOfW1p_apply,
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), singlePiLpL_apply_of_ne (by decide), add_zero]

private lemma zeroTwoForm_apply_singleton {Ω : Opens R2} (U W : TauCeti.W1p volume Ω 2)
    (i : Fin 2) : zeroTwoForm U W {i} = 0 := by
  have h1 : ({i} : Finset (Fin 2)) ≠ ∅ := Finset.singleton_ne_empty i
  have h2 : ({i} : Finset (Fin 2)) ≠ Finset.univ := by fin_cases i <;> decide
  rw [zeroTwoForm, PiLp.add_apply, EllipticPDE.zeroFormOfW1p_apply,
    ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), singlePiLpL_apply_of_ne h2, add_zero]

private lemma zeroTwoForm_apply_univ {Ω : Opens R2} (U W : TauCeti.W1p volume Ω 2) :
    zeroTwoForm U W Finset.univ = W := by
  rw [zeroTwoForm, PiLp.add_apply, EllipticPDE.zeroFormOfW1p_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
    singlePiLpL_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), zero_add]

private lemma exteriorDerivFormL_twoForm_eq_zero {Ω : Opens R2} (w : TauCeti.W1p volume Ω 2) :
    EllipticPDE.exteriorDerivFormL (singlePiLpL (Finset.univ : Finset (Fin 2)) w) = 0 := by
  refine PiLp.ext fun t ↦ ?_; rw [EllipticPDE.exteriorDerivFormL_apply, PiLp.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : t.erase i ≠ Finset.univ := fun h ↦ Finset.notMem_erase i t (h ▸ Finset.mem_univ i)
  rw [singlePiLpL_apply_of_ne hne, map_zero, smul_zero]

private lemma codifferentialFormL_zeroForm_eq_zero {Ω : Opens R2} (u : TauCeti.W1p volume Ω 2) :
    EllipticPDE.codifferentialFormL (EllipticPDE.zeroFormOfW1p u) = 0 := by
  refine PiLp.ext fun s ↦ ?_; rw [EllipticPDE.codifferentialFormL_apply, PiLp.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [EllipticPDE.zeroFormOfW1p_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.insert_ne_empty i s)), map_zero, smul_zero]

private lemma exteriorDeriv_zeroForm_apply {Ω : Opens R2} (u : TauCeti.W1p volume Ω 2)
    (i : Fin 2) :
    (EllipticPDE.exteriorDerivFormL (EllipticPDE.zeroFormOfW1p u)).ofLp {i} =
      TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i u := by
  have hsign : (TauCeti.ExteriorAlgebra.basisEraseSign i ({i} : Finset (Fin 2)) : ℝ) = 1 := by
    have hf : ({i} : Finset (Fin 2)).filter (· < i) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hlt⟩; exact lt_irrefl _ hlt
    rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hf]; simp
  rw [EllipticPDE.exteriorDerivFormL_apply]
  trans (TauCeti.ExteriorAlgebra.basisEraseSign i ({i} : Finset (Fin 2)) : ℝ) •
      TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i
        ((EllipticPDE.zeroFormOfW1p u).ofLp (({i} : Finset (Fin 2)).erase i))
  · exact Finset.sum_singleton _ _
  · rw [Finset.erase_singleton, EllipticPDE.zeroFormOfW1p_apply,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hsign, one_smul]

private lemma codifferential_twoForm_zero {Ω : Opens R2} (w : TauCeti.W1p volume Ω 2) :
    (EllipticPDE.codifferentialFormL (singlePiLpL (Finset.univ : Finset (Fin 2)) w)).ofLp {0} =
      -(TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1 w) := by
  have hsign :
      (TauCeti.ExteriorAlgebra.basisEraseSign (1 : Fin 2) ({0} : Finset (Fin 2)) : ℝ) = -1 := by
    rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
      show ({0} : Finset (Fin 2)).filter (· < (1 : Fin 2)) = {0} by decide]; simp
  rw [EllipticPDE.codifferentialFormL_apply,
    show Finset.univ.filter (fun i : Fin 2 ↦ i ∉ ({0} : Finset (Fin 2))) = {1} by decide]
  trans (TauCeti.ExteriorAlgebra.basisEraseSign (1 : Fin 2) ({0} : Finset (Fin 2)) : ℝ) •
      TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1
        ((singlePiLpL (Finset.univ : Finset (Fin 2)) w).ofLp (insert 1 {0}))
  · exact Finset.sum_singleton _ _
  · rw [singlePiLpL_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h),
      hsign, neg_one_smul]

private lemma codifferential_twoForm_one {Ω : Opens R2} (w : TauCeti.W1p volume Ω 2) :
    (EllipticPDE.codifferentialFormL (singlePiLpL (Finset.univ : Finset (Fin 2)) w)).ofLp {1} =
      TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 0 w := by
  have hsign :
      (TauCeti.ExteriorAlgebra.basisEraseSign (0 : Fin 2) ({1} : Finset (Fin 2)) : ℝ) = 1 := by
    rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
      show ({1} : Finset (Fin 2)).filter (· < (0 : Fin 2)) = ∅ by decide]; simp
  rw [EllipticPDE.codifferentialFormL_apply,
    show Finset.univ.filter (fun i : Fin 2 ↦ i ∉ ({1} : Finset (Fin 2))) = {0} by decide]
  trans (TauCeti.ExteriorAlgebra.basisEraseSign (0 : Fin 2) ({1} : Finset (Fin 2)) : ℝ) •
      TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 0
        ((singlePiLpL (Finset.univ : Finset (Fin 2)) w).ofLp (insert 0 {1}))
  · exact Finset.sum_singleton _ _
  · rw [singlePiLpL_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), hsign, one_smul]

private lemma hodgeDirac_zeroTwo_split {Ω : Opens R2} (U W : TauCeti.W1p volume Ω 2) :
    EllipticPDE.hodgeDiracPlusL (zeroTwoForm U W) =
      EllipticPDE.exteriorDerivFormL (EllipticPDE.zeroFormOfW1p U) +
        EllipticPDE.codifferentialFormL (singlePiLpL (Finset.univ : Finset (Fin 2)) W) ∧
    EllipticPDE.hodgeDiracMinusL (zeroTwoForm U W) =
      EllipticPDE.exteriorDerivFormL (EllipticPDE.zeroFormOfW1p U) -
        EllipticPDE.codifferentialFormL (singlePiLpL (Finset.univ : Finset (Fin 2)) W) := by
  have hd : EllipticPDE.exteriorDerivFormL (zeroTwoForm U W) =
      EllipticPDE.exteriorDerivFormL (EllipticPDE.zeroFormOfW1p U) :=
    (map_add (EllipticPDE.exteriorDerivFormL (Ω := Ω))
      (EllipticPDE.zeroFormOfW1p U) (singlePiLpL (Finset.univ : Finset (Fin 2)) W)).trans
      (by rw [exteriorDerivFormL_twoForm_eq_zero, add_zero])
  have hdel : EllipticPDE.codifferentialFormL (zeroTwoForm U W) =
      EllipticPDE.codifferentialFormL (singlePiLpL (Finset.univ : Finset (Fin 2)) W) :=
    (map_add (EllipticPDE.codifferentialFormL (Ω := Ω))
      (EllipticPDE.zeroFormOfW1p U) (singlePiLpL (Finset.univ : Finset (Fin 2)) W)).trans
      (by rw [codifferentialFormL_zeroForm_eq_zero, zero_add])
  exact ⟨(EllipticPDE.hodgeDiracPlusL_apply _).trans (congrArg₂ (· + ·) hd hdel),
    (EllipticPDE.hodgeDiracMinusL_apply _).trans (congrArg₂ (· - ·) hd hdel)⟩

private lemma gradient_of_hasFDerivAt_eval {f : R2 → ℝ} {x : R2} {D : R2 →L[ℝ] ℝ} {a b : ℝ}
    (hf : HasFDerivAt f D x) (hD : ∀ v, D v = a * v 0 + b * v 1) :
    gradient f x = a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 := by
  have hfd : HasGradientAt f
      (a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1) x := by
    rw [hasGradientAt_iff_hasFDerivAt]; convert hf using 1; ext v
    rw [InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
      hD v]; simp
  exact hfd.gradient

private lemma norm_sq_single_add_single (a b : ℝ) :
    ‖a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have h0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  have h1 : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hin : ⟪a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left]; norm_num
  rw [norm_add_sq_real, hin, mul_zero, add_zero, norm_smul, norm_smul, h0, h1, mul_one, mul_one]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma w1pPartialDerivL_of_gradient_ae {Ω : Opens R2} {u : TauCeti.W1p volume Ω 2}
    {a b : R2 → ℝ}
    (hg : (TauCeti.W1p.gradient u : R2 → R2) =ᵐ[volume.restrict ↑Ω]
      fun x ↦ a x • EuclideanSpace.single 0 1 + b x • EuclideanSpace.single 1 1) :
    (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 0 u : R2 → ℝ) =ᵐ[volume.restrict ↑Ω] a ∧
    (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1 u : R2 → ℝ) =ᵐ[volume.restrict ↑Ω] b := by
  refine ⟨?_, ?_⟩
  · filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae (Ω := Ω) 0 u, hg] with x hpx hgx
    rw [hpx, hgx, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]; norm_num
  · filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae (Ω := Ω) 1 u, hg] with x hpx hgx
    rw [hpx, hgx, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]; norm_num

private lemma exteriorFormH1ToFun_zeroTwoForm_ae {Ω : Opens R2} {U W : TauCeti.W1p volume Ω 2}
    {uFun wFun : R2 → ℝ}
    (hU : (TauCeti.W1p.value U : R2 → ℝ) =ᵐ[volume.restrict ↑Ω] uFun)
    (hW : (TauCeti.W1p.value W : R2 → ℝ) =ᵐ[volume.restrict ↑Ω] wFun) :
    ∀ᵐ x ∂volume.restrict (Ω : Set R2),
      ‖EllipticPDE.exteriorFormH1ToFun (zeroTwoForm U W) x‖ ^ 2 = uFun x ^ 2 + wFun x ^ 2 := by
  have hv0 : (TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) : R2 → ℝ)
      =ᵐ[volume.restrict ↑Ω] 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set R2))
  filter_upwards [hU, hW, hv0] with x hxU hxW hx0
  rw [PiLp.norm_sq_eq_of_L2, fin2_sum]
  simp only [EllipticPDE.exteriorFormH1ToFun_apply, zeroTwoForm_apply_empty,
    zeroTwoForm_apply_singleton, zeroTwoForm_apply_univ, hxU, hxW, hx0, Pi.zero_apply,
    Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  ring

private lemma norm_sq_zeroTwoForm {Ω : Opens R2} (U W : TauCeti.W1p volume Ω 2) :
    ‖zeroTwoForm U W‖ ^ 2 =
      ‖EllipticPDE.exteriorFormH1ValueL (zeroTwoForm U W)‖ ^ 2 +
        ‖TauCeti.W1p.gradient U‖ ^ 2 + ‖TauCeti.W1p.gradient W‖ ^ 2 ∧
    ‖EllipticPDE.exteriorFormH1ValueL (zeroTwoForm U W)‖ ^ 2 =
      ‖TauCeti.W1p.value U‖ ^ 2 + ‖TauCeti.W1p.value W‖ ^ 2 := by
  have hval : ‖EllipticPDE.exteriorFormH1ValueL (zeroTwoForm U W)‖ ^ 2 =
      ‖TauCeti.W1p.value U‖ ^ 2 + ‖TauCeti.W1p.value W‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, fin2_sum]
    simp only [EllipticPDE.exteriorFormH1ValueL_apply, zeroTwoForm_apply_empty,
      zeroTwoForm_apply_singleton, zeroTwoForm_apply_univ, ← TauCeti.W1p.valueL_apply, map_zero,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; ring
  have hfull : ‖zeroTwoForm U W‖ ^ 2 = ‖U‖ ^ 2 + ‖W‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, fin2_sum, zeroTwoForm_apply_empty, zeroTwoForm_apply_singleton,
      zeroTwoForm_apply_singleton, zeroTwoForm_apply_univ]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; ring
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq U,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq W] at hfull
  exact ⟨by linarith, hval⟩

private noncomputable def projSingletonOne :
    EllipticPDE.ExteriorFormFiber 2 →L[ℝ] EllipticPDE.ExteriorFormFiber 2 :=
  (singlePiLpL {1}).comp (PiLp.proj 2 (fun _ : Finset (Fin 2) ↦ ℝ) {1})

private lemma projSingletonOne_apply (α : EllipticPDE.ExteriorFormFiber 2) (s : Finset (Fin 2)) :
    projSingletonOne α s = if s = {1} then α {1} else 0 := by
  rw [projSingletonOne, ContinuousLinearMap.comp_apply, PiLp.proj_apply, singlePiLpL_apply]

private lemma norm_projSingletonOne_le : ‖projSingletonOne‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun α ↦ ?_
  calc ‖projSingletonOne α‖
      ≤ ‖singlePiLpL {1}‖ * ‖α {1}‖ := ContinuousLinearMap.le_opNorm (singlePiLpL {1}) (α {1})
    _ ≤ 1 * ‖α‖ := mul_le_mul (LinearMap.mkContinuous_norm_le _ zero_le_one _)
        (PiLp.norm_apply_le α {1}) (norm_nonneg _) zero_le_one

private lemma hodgeDiracMinus_zeroTwo_empty {Ω : Opens R2} (U W : TauCeti.W1p volume Ω 2) :
    (EllipticPDE.hodgeDiracMinusL (zeroTwoForm U W)).ofLp ∅ = 0 := by
  have hd : (EllipticPDE.exteriorDerivFormL (EllipticPDE.zeroFormOfW1p U)).ofLp ∅ = 0 := by
    rw [EllipticPDE.exteriorDerivFormL_apply]; exact Finset.sum_empty
  have hdel :
      (EllipticPDE.codifferentialFormL (singlePiLpL (Finset.univ : Finset (Fin 2)) W)).ofLp ∅ =
        0 := by
    rw [EllipticPDE.codifferentialFormL_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : (insert i ∅ : Finset (Fin 2)) ≠ Finset.univ := by fin_cases i <;> decide
    rw [singlePiLpL_apply_of_ne hne, map_zero, smul_zero]
  rw [(hodgeDirac_zeroTwo_split U W).2, PiLp.sub_apply, hd, hdel, sub_zero]

private lemma hodgeDiracMinus_zeroTwo_univ {Ω : Opens R2} (U W : TauCeti.W1p volume Ω 2) :
    (EllipticPDE.hodgeDiracMinusL (zeroTwoForm U W)).ofLp Finset.univ = 0 := by
  have hd :
      (EllipticPDE.exteriorDerivFormL (EllipticPDE.zeroFormOfW1p U)).ofLp Finset.univ = 0 := by
    rw [EllipticPDE.exteriorDerivFormL_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : (Finset.univ.erase i : Finset (Fin 2)) ≠ ∅ := by fin_cases i <;> decide
    rw [EllipticPDE.zeroFormOfW1p_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      map_zero, smul_zero]
  have hdel : (EllipticPDE.codifferentialFormL
      (singlePiLpL (Finset.univ : Finset (Fin 2)) W)).ofLp Finset.univ = 0 := by
    rw [EllipticPDE.codifferentialFormL_apply]
    rw [show Finset.univ.filter (fun i : Fin 2 ↦ i ∉ (Finset.univ : Finset (Fin 2))) = ∅ by simp,
      Finset.sum_empty]
  rw [(hodgeDirac_zeroTwo_split U W).2, PiLp.sub_apply, hd, hdel, sub_zero]

private lemma hodgeDiracMinus_zeroTwo_zero {Ω : Opens R2} (U W : TauCeti.W1p volume Ω 2) :
    (EllipticPDE.hodgeDiracMinusL (zeroTwoForm U W)).ofLp {0} =
      TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 0 U + TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1 W := by
  rw [(hodgeDirac_zeroTwo_split U W).2, PiLp.sub_apply, exteriorDeriv_zeroForm_apply,
    codifferential_twoForm_zero, sub_neg_eq_add]

private lemma hodgeDiracMinus_zeroTwo_one {Ω : Opens R2} (U W : TauCeti.W1p volume Ω 2) :
    (EllipticPDE.hodgeDiracMinusL (zeroTwoForm U W)).ofLp {1} =
      TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1 U - TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 0 W := by
  rw [(hodgeDirac_zeroTwo_split U W).2, PiLp.sub_apply, exteriorDeriv_zeroForm_apply,
    codifferential_twoForm_one]

private lemma hodgeDiracPlus_zeroTwo_one {Ω : Opens R2} (U W : TauCeti.W1p volume Ω 2) :
    (EllipticPDE.hodgeDiracPlusL (zeroTwoForm U W)).ofLp {1} =
      TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1 U + TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 0 W := by
  rw [(hodgeDirac_zeroTwo_split U W).1, PiLp.add_apply, exteriorDeriv_zeroForm_apply,
    codifferential_twoForm_one]

private lemma hodgeDiracMinus_zeroTwo_ae_zero {Ω : Opens R2} {U W : TauCeti.W1p volume Ω 2}
    {u0 w1 : R2 → ℝ}
    (hu0 : (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 0 U : R2 → ℝ) =ᵐ[volume.restrict ↑Ω] u0)
    (hw1 : (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1 W : R2 → ℝ) =ᵐ[volume.restrict ↑Ω] w1)
    (h0 : ∀ᵐ x ∂volume.restrict (Ω : Set R2), u0 x + w1 x = 0) :
    ∀ᵐ x ∂volume.restrict (Ω : Set R2),
      ((EllipticPDE.hodgeDiracMinusL (zeroTwoForm U W)).ofLp {0} : R2 → ℝ) x = 0 := by
  have ha0 := Lp.coeFn_add (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 0 U)
    (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1 W)
  filter_upwards [ha0, hu0, hw1, h0] with x ha0x hu0x hw1x h0x
  rw [hodgeDiracMinus_zeroTwo_zero, ha0x, Pi.add_apply, hu0x, hw1x, h0x]

private lemma hodgeDiracMinus_zeroTwo_ae_one {Ω : Opens R2} (μ : ℝ)
    {U W : TauCeti.W1p volume Ω 2} {u1 w0 : R2 → ℝ}
    (hu1 : (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1 U : R2 → ℝ) =ᵐ[volume.restrict ↑Ω] u1)
    (hw0 : (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 0 W : R2 → ℝ) =ᵐ[volume.restrict ↑Ω] w0)
    (h1 : ∀ᵐ x ∂volume.restrict (Ω : Set R2), u1 x - w0 x = μ * (u1 x + w0 x)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set R2),
      ((EllipticPDE.hodgeDiracMinusL (zeroTwoForm U W)).ofLp {1} : R2 → ℝ) x =
      μ * ((EllipticPDE.hodgeDiracPlusL (zeroTwoForm U W)).ofLp {1} : R2 → ℝ) x := by
  have ha1 := Lp.coeFn_add (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1 U)
    (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 0 W)
  have hs1 := Lp.coeFn_sub (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1 U)
    (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 0 W)
  filter_upwards [ha1, hs1, hu1, hw0, h1] with x ha1x hs1x hu1x hw0x h1x
  rw [hodgeDiracMinus_zeroTwo_one, hodgeDiracPlus_zeroTwo_one, hs1x, ha1x, Pi.sub_apply,
    Pi.add_apply, hu1x, hw0x, h1x]

private lemma isDiracBeltramiSol_zeroTwo_of_partials_ae {Ω : Opens R2} (μ : ℝ)
    {U W : TauCeti.W1p volume Ω 2} {u0 u1 w0 w1 : R2 → ℝ}
    (hUp : (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 0 U : R2 → ℝ) =ᵐ[volume.restrict ↑Ω] u0 ∧
      (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1 U : R2 → ℝ) =ᵐ[volume.restrict ↑Ω] u1)
    (hWp : (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 0 W : R2 → ℝ) =ᵐ[volume.restrict ↑Ω] w0 ∧
      (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1 W : R2 → ℝ) =ᵐ[volume.restrict ↑Ω] w1)
    (h0 : ∀ᵐ x ∂volume.restrict (Ω : Set R2), u0 x + w1 x = 0)
    (h1 : ∀ᵐ x ∂volume.restrict (Ω : Set R2), u1 x - w0 x = μ * (u1 x + w0 x)) :
    EllipticPDE.IsDiracBeltramiSol Ω (fun _ ↦ μ • projSingletonOne) (zeroTwoForm U W) := by
  have hzero := Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set R2))
  have hae0 := hodgeDiracMinus_zeroTwo_ae_zero hUp.1 hWp.2 h0
  have hae1 := hodgeDiracMinus_zeroTwo_ae_one μ hUp.2 hWp.1 h1
  rw [EllipticPDE.isDiracBeltramiSol_iff]
  filter_upwards [hzero, hae0, hae1] with x hzx hx0 hx1
  refine PiLp.ext fun s ↦ ?_
  rw [EllipticPDE.exteriorFormL2ToFun_apply, smul_apply, PiLp.smul_apply,
    projSingletonOne_apply, EllipticPDE.exteriorFormL2ToFun_apply, smul_eq_mul]
  have hs : s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by revert s; decide
  rcases hs with rfl | rfl | rfl | rfl
  · rw [hodgeDiracMinus_zeroTwo_empty, hzx, Pi.zero_apply]
    simp only [show (∅ : Finset (Fin 2)) ≠ {1} by decide, ↓reduceIte, mul_zero]
  · rw [hx0]; simp only [show ({0} : Finset (Fin 2)) ≠ {1} by decide, ↓reduceIte, mul_zero]
  · rw [hx1]; simp only [↓reduceIte]
  · rw [hodgeDiracMinus_zeroTwo_univ, hzx, Pi.zero_apply]
    simp only [show (Finset.univ : Finset (Fin 2)) ≠ {1} by decide, ↓reduceIte, mul_zero]

end Helpers

/-! ### Section 2: Counterexamples to `eq:Cap` and `eq:Cap2` -/

section CaccioppoliCounterexamples

private noncomputable def beltramiCoeffBox (m : ℕ) :
    R2 → (EllipticPDE.ExteriorFormFiber 2 →L[ℝ] EllipticPDE.ExteriorFormFiber 2) :=
  fun _ ↦ (((m : ℝ) ^ 2 - 1) / ((m : ℝ) ^ 2 + 1)) • projSingletonOne

private lemma beltramiCoeffBox_elliptic (Ω : Opens R2) {m : ℕ} (hm : 4 ≤ m) :
    EllipticPDE.IsUniformlyEllipticBeltramiCoeff Ω (beltramiCoeffBox m)
      (((m : ℝ) ^ 2 - 1) / ((m : ℝ) ^ 2 + 1)) := by
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hμ_nn : 0 ≤ ((m : ℝ) ^ 2 - 1) / ((m : ℝ) ^ 2 + 1) := by apply div_nonneg <;> nlinarith
  have hμ_lt : ((m : ℝ) ^ 2 - 1) / ((m : ℝ) ^ 2 + 1) < 1 := by
    rw [div_lt_one (by nlinarith)]; linarith
  rw [EllipticPDE.isUniformlyEllipticBeltramiCoeff_iff]
  refine ⟨hμ_nn, hμ_lt, Filter.Eventually.of_forall fun _ ↦ ?_⟩
  rw [beltramiCoeffBox, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ_nn]
  exact mul_le_of_le_one_right hμ_nn norm_projSingletonOne_le

private lemma contDiff_coord (i : Fin 2) : ContDiff ℝ 1 (fun x : R2 ↦ x i) :=
  (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : R2 →L[ℝ] ℝ).contDiff

private noncomputable def solUFun (m : ℕ) (x : R2) : ℝ :=
  Real.exp (x 0) * Real.cos ((m : ℝ) * x 1)

private noncomputable def solWFun (m : ℕ) (x : R2) : ℝ :=
  -(1 / (m : ℝ)) * Real.exp (x 0) * Real.sin ((m : ℝ) * x 1)

private lemma contDiff_solUFun (m : ℕ) : ContDiff ℝ 1 (solUFun m) :=
  (contDiff_coord 0).exp.mul ((contDiff_const.mul (contDiff_coord 1)).cos)

private lemma contDiff_solWFun (m : ℕ) : ContDiff ℝ 1 (solWFun m) :=
  (contDiff_const.mul (contDiff_coord 0).exp).mul ((contDiff_const.mul (contDiff_coord 1)).sin)

private lemma gradient_solUFun (m : ℕ) (x : R2) :
    gradient (solUFun m) x =
      (Real.exp (x 0) * Real.cos ((m : ℝ) * x 1)) • EuclideanSpace.single 0 1 +
        (-(m : ℝ) * Real.exp (x 0) * Real.sin ((m : ℝ) * x 1)) • EuclideanSpace.single 1 1 := by
  let p0 : R2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : R2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hexp := (Real.hasDerivAt_exp (x 0)).hasFDerivAt.comp x p0.hasFDerivAt
  have hcos := (Real.hasDerivAt_cos ((m : ℝ) * x 1)).hasFDerivAt.comp x ((m : ℝ) • p1).hasFDerivAt
  refine gradient_of_hasFDerivAt_eval (hexp.mul hcos) fun v ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Function.comp_apply, p0, p1,
    PiLp.proj_apply]; ring

private lemma gradient_solWFun (m : ℕ) (hm : 4 ≤ m) (x : R2) :
    gradient (solWFun m) x =
      (-(1 / (m : ℝ)) * Real.exp (x 0) * Real.sin ((m : ℝ) * x 1)) • EuclideanSpace.single 0 1 +
        (-(Real.exp (x 0) * Real.cos ((m : ℝ) * x 1))) • EuclideanSpace.single 1 1 := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  let p0 : R2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : R2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hexp := ((Real.hasDerivAt_exp (x 0)).hasFDerivAt.comp x p0.hasFDerivAt).const_mul
    (-(1 / (m : ℝ)))
  have hsin := (Real.hasDerivAt_sin ((m : ℝ) * x 1)).hasFDerivAt.comp x ((m : ℝ) • p1).hasFDerivAt
  refine gradient_of_hasFDerivAt_eval ((hexp.mul hsin).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by
      simp only [solWFun, p0, p1, Pi.mul_apply, PiLp.proj_apply, Function.comp_apply,
        smul_apply, smul_eq_mul, mul_assoc])) fun v ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Function.comp_apply, p0, p1,
    PiLp.proj_apply]; field_simp [hm0]; ring

private lemma exists_beltramiSolBox (m : ℕ) (hm : 4 ≤ m) :
    let Ω : Opens R2 := ⟨Metric.ball 0 3, Metric.isOpen_ball⟩
    ∃ F : EllipticPDE.ExteriorFormH1 Ω,
      EllipticPDE.IsDiracBeltramiSol Ω (beltramiCoeffBox m) F ∧
      (TauCeti.W1p.gradient (F ∅) : R2 → R2)
        =ᵐ[volume.restrict (Metric.ball 0 3)] gradient (solUFun m) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : R2) 3),
        ‖EllipticPDE.exteriorFormH1ToFun F x‖ ^ 2 = solUFun m x ^ 2 + solWFun m x ^ 2) := by
  intro Ω
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm_den : (m : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  obtain ⟨U, hU_val, hU_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
      (Omega := Ω) (p := 2) isOpen_univ (contDiff_solUFun m).contDiffOn
      (isCompact_closedBall (0 : R2) 3) Metric.ball_subset_closedBall (Set.subset_univ _)
  obtain ⟨W, hW_val, hW_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
      (Omega := Ω) (p := 2) isOpen_univ (contDiff_solWFun m).contDiffOn
      (isCompact_closedBall (0 : R2) 3) Metric.ball_subset_closedBall (Set.subset_univ _)
  have hUp := w1pPartialDerivL_of_gradient_ae (Ω := Ω) (u := U)
    (hU_grad.trans (Filter.Eventually.of_forall (gradient_solUFun m)))
  have hWp := w1pPartialDerivL_of_gradient_ae (Ω := Ω) (u := W)
    (hW_grad.trans (Filter.Eventually.of_forall (gradient_solWFun m hm)))
  refine ⟨zeroTwoForm U W,
    isDiracBeltramiSol_zeroTwo_of_partials_ae (((m : ℝ) ^ 2 - 1) / ((m : ℝ) ^ 2 + 1)) hUp hWp
      (Filter.Eventually.of_forall fun _ ↦ by ring)
      (Filter.Eventually.of_forall fun _ ↦ by field_simp [hm0, hm_den]; ring),
    by rw [zeroTwoForm_apply_empty]; exact hU_grad,
    exteriorFormH1ToFun_zeroTwoForm_ae hU_val hW_val⟩

private def lowerBox (m : ℕ) : Set R2 :=
  { x | x 0 ∈ Icc 0 (1 / 2 : ℝ) ∧ x 1 ∈ Icc (π / (6 * (m : ℝ))) (5 * π / (6 * (m : ℝ))) }

private lemma lowerBox_subset_ball_one {m : ℕ} (hm : 4 ≤ m) :
    lowerBox m ⊆ Metric.ball (0 : R2) 1 := by
  intro x ⟨hx0, hx1⟩
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi4 : π < 4 := Real.pi_lt_four
  have hx1_nn : 0 ≤ x 1 := le_trans (div_nonneg Real.pi_pos.le (by positivity)) hx1.1
  have hx1_le : x 1 ≤ 5 / 6 := calc
    x 1 ≤ 5 * π / (6 * (m : ℝ)) := hx1.2
    _ ≤ 5 * 4 / (6 * 4) := by gcongr
    _ = 5 / 6 := by norm_num
  have h0sq : ‖x 0‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [hx0.1], hx0.2⟩) 2
  have h1sq : ‖x 1‖ ^ 2 ≤ (5 / 6 : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx1_nn]; exact pow_le_pow_left₀ hx1_nn hx1_le 2
  have hnorm_sq : ‖x‖ ^ 2 < 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; linarith
  rw [Metric.mem_ball, dist_zero_right]; nlinarith [norm_nonneg x]

private lemma lowerBox_measurableSet (m : ℕ) : MeasurableSet (lowerBox m) :=
  (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
    (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 1).measurable)

private lemma lowerBox_volume_real {m : ℕ} (hm : 4 ≤ m) :
    volume.real (lowerBox m) = π / (3 * (m : ℝ)) := by
  have hm0 : (0 : ℝ) < m := by positivity
  let a : Fin 2 → ℝ := ![0, π / (6 * (m : ℝ))]
  let b : Fin 2 → ℝ := ![1 / 2, 5 * π / (6 * (m : ℝ))]
  have hab : a ≤ b := fun i ↦ by
    fin_cases i
    · dsimp [a, b]; norm_num
    · dsimp [a, b]; exact div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (by positivity)
  have hpre : lowerBox m = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' Set.Icc a b := by
    ext x; simp only [lowerBox, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc,
      MeasurableEquiv.toLp_symm_apply]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨fun i ↦ by fin_cases i; exacts [h0.1, h1.1],
        fun i ↦ by fin_cases i; exacts [h0.2, h1.2]⟩,
      fun ⟨ha, hb⟩ ↦ ⟨⟨ha 0, hb 0⟩, ⟨ha 1, hb 1⟩⟩⟩
  rw [measureReal_def, hpre,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
      measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi_toReal hab, Fin.prod_univ_two]
  dsimp [a, b]; field_simp [hm0.ne']; ring

private lemma sin_ge_half_on_Icc {θ : ℝ} (hθ : θ ∈ Icc (π / 6) (5 * π / 6)) :
    (1 / 2 : ℝ) ≤ Real.sin θ := by
  by_cases hmid : θ ≤ π / 2
  · simpa [Real.sin_pi_div_six] using Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos, hθ.1], hmid⟩ hθ.1
  · have hmem : π - θ ∈ Icc (π / 6) (π / 2) :=
      ⟨by linarith [hθ.2], by linarith [le_of_not_ge hmid]⟩
    simpa [Real.sin_pi_div_six, Real.sin_pi_sub] using Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos, hmem.1], hmem.2⟩ hmem.1

private lemma norm_grad_solUFun_sq_ge_on_lowerBox {m : ℕ} (hm : 4 ≤ m) {x : R2}
    (hx : x ∈ lowerBox m) : (m : ℝ) ^ 2 / 4 ≤ ‖gradient (solUFun m) x‖ ^ 2 := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hθ : (m : ℝ) * x 1 ∈ Icc (π / 6) (5 * π / 6) :=
    ⟨by calc π / 6 = (m : ℝ) * (π / (6 * (m : ℝ))) := by field_simp [hm0.ne']
        _ ≤ (m : ℝ) * x 1 := mul_le_mul_of_nonneg_left hx.2.1 hm0.le,
      by calc (m : ℝ) * x 1 ≤ (m : ℝ) * (5 * π / (6 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hx.2.2 hm0.le
        _ = 5 * π / 6 := by field_simp [hm0.ne']⟩
  have hcomp : (m : ℝ) / 2 ≤ -(-(m : ℝ) * Real.exp (x 0) * Real.sin ((m : ℝ) * x 1)) := by
    nlinarith [mul_le_mul (Real.one_le_exp hx.1.1) (sin_ge_half_on_Icc hθ)
      (by norm_num) (Real.exp_pos (x 0)).le]
  have hgrad1 : ⟪gradient (solUFun m) x, EuclideanSpace.single 1 1⟫_ℝ =
      -(m : ℝ) * Real.exp (x 0) * Real.sin ((m : ℝ) * x 1) := by
    rw [gradient_solUFun, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]; norm_num
  have hle_norm : |(-(m : ℝ) * Real.exp (x 0) * Real.sin ((m : ℝ) * x 1))| ≤
      ‖gradient (solUFun m) x‖ := by
    rw [← hgrad1]
    exact (abs_real_inner_le_norm _ _).trans_eq (by
      simp [EuclideanSpace.single, PiLp.norm_single])
  have hsq : ((m : ℝ) / 2) ^ 2 ≤ ‖gradient (solUFun m) x‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) ((hcomp.trans (neg_le_abs _)).trans hle_norm) 2
  linarith

private lemma lowerBox_grad_integral_ge {m : ℕ} (hm : 4 ≤ m) {S : Set R2} (hS : lowerBox m ⊆ S)
    (f : R2 → ℝ) (hf_int : IntegrableOn f S)
    (hf_ae : f =ᵐ[volume.restrict (lowerBox m)] fun x ↦ ‖gradient (solUFun m) x‖ ^ 2) :
    (π / 12) * (m : ℝ) ≤ ∫ x in lowerBox m, f x := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hR_fin : volume (lowerBox m) < ⊤ :=
    (measure_mono (lowerBox_subset_ball_one hm)).trans_lt measure_ball_lt_top
  have hbox := setIntegral_mono_on (integrableOn_const hR_fin.ne)
    (MeasureTheory.Integrable.congr (hf_int.mono_set hS) hf_ae) (lowerBox_measurableSet m)
    fun x hx ↦ norm_grad_solUFun_sq_ge_on_lowerBox hm hx
  rw [setIntegral_const, smul_eq_mul, lowerBox_volume_real hm, mul_comm] at hbox
  have hval : ((m : ℝ) ^ 2 / 4) * (π / (3 * (m : ℝ))) = (π / 12) * (m : ℝ) := by
    field_simp [hm0.ne']; ring
  exact (hval ▸ hbox).trans_eq (integral_congr_ae hf_ae.symm)

private lemma caccioppoli_lhs_ge {m : ℕ} (hm : 4 ≤ m)
    {F : EllipticPDE.ExteriorFormH1 ⟨Metric.ball (0 : R2) 3, Metric.isOpen_ball⟩}
    (hgrad : (TauCeti.W1p.gradient (F ∅) : R2 → R2)
      =ᵐ[volume.restrict (Metric.ball 0 3)] gradient (solUFun m))
    {ψ : R2 → ℝ} (hψ_cont : Continuous ψ) (hψ_bd : ∀ x, |ψ x| ≤ 1)
    (hψ_one : ∀ x ∈ Metric.closedBall (0 : R2) 1, ψ x = 1) :
    (π / 12) * (m : ℝ) ≤
      ∑ s : Finset (Fin 2), ∫ x in Metric.ball (0 : R2) 3,
        ψ x ^ 2 * ‖TauCeti.W1p.gradient (F s) x‖ ^ 2 := by
  have hR_sub1 := lowerBox_subset_ball_one hm
  have hR_sub3 : lowerBox m ⊆ Metric.ball (0 : R2) 3 :=
    hR_sub1.trans (Metric.ball_subset_ball (by norm_num))
  have hint_ball : IntegrableOn (fun x ↦ ψ x ^ 2 * ‖TauCeti.W1p.gradient (F ∅) x‖ ^ 2)
      (Metric.ball (0 : R2) 3) := by
    have hg : IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient (F ∅) x‖ ^ 2)
        (Metric.ball (0 : R2) 3) := (Lp.memLp (TauCeti.W1p.gradient (F ∅))).norm.integrable_sq
    refine hg.mono' ((hψ_cont.pow 2).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hψ_bd x) 2)
  have hae : (fun x ↦ ψ x ^ 2 * ‖TauCeti.W1p.gradient (F ∅) x‖ ^ 2)
      =ᵐ[volume.restrict (lowerBox m)] fun x ↦ ‖gradient (solUFun m) x‖ ^ 2 := by
    filter_upwards [ae_restrict_mem (lowerBox_measurableSet m),
      ae_restrict_of_ae_restrict_of_subset hR_sub3 hgrad] with x hx hgx
    rw [hψ_one x (Metric.ball_subset_closedBall (hR_sub1 hx)), one_pow, one_mul, hgx]
  exact (lowerBox_grad_integral_ge hm hR_sub3 _ hint_ball hae).trans
    ((setIntegral_mono_set hint_ball
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Filter.Eventually.of_forall hR_sub3)).trans
      (Finset.single_le_sum (f := fun s : Finset (Fin 2) ↦
          ∫ x in Metric.ball (0 : R2) 3, ψ x ^ 2 * ‖TauCeti.W1p.gradient (F s) x‖ ^ 2)
        (fun _ _ ↦ integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ ∅)))

private lemma contDiff_norm_gradient_sq_continuous {ψ : R2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (fun x ↦ ‖gradient ψ x‖ ^ 2) := by
  have hfcont : Continuous (fderiv ℝ ψ) := (hψ.of_le (by norm_cast)).continuous_fderiv (by decide)
  change Continuous (fun x ↦ ‖(InnerProductSpace.toDual ℝ R2).symm (fderiv ℝ ψ x)‖ ^ 2)
  exact ((InnerProductSpace.toDual ℝ R2).symm.continuous.comp hfcont).norm.pow 2

private lemma exists_fixed_cutoff_ball :
    ∃ ψ : R2 → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Metric.ball 0 2 ∧
      (∀ x, |ψ x| ≤ 1) ∧ (∀ x ∈ Metric.closedBall (0 : R2) 1, ψ x = 1) ∧
      ∃ G₀ ≥ 0, ∀ x, ‖gradient ψ x‖ ^ 2 ≤ G₀ := by
  let Ω : Opens R2 := ⟨Metric.ball 0 3, Metric.isOpen_ball⟩
  obtain ⟨χ, hχ01, hχ1, hχ_supp⟩ :=
    TestFunction.exists_cutoff_tsupport_subset (n := (⊤ : ℕ∞)) (Ω := Ω)
      (isCompact_closedBall (0 : R2) 1) Metric.isOpen_ball
      (Metric.closedBall_subset_ball one_lt_two) (Metric.ball_subset_ball (by norm_num))
  obtain ⟨G₀, hG₀⟩ := (isCompact_closedBall (0 : R2) 2).exists_bound_of_continuousOn
    (contDiff_norm_gradient_sq_continuous χ.contDiff).continuousOn
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, hχ_supp,
    fun x ↦ abs_le.mpr ⟨by linarith [(hχ01 x).1], (hχ01 x).2⟩,
    fun x hx ↦ hχ1.self_of_nhdsSet x hx, max G₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx2 : x ∈ Metric.ball (0 : R2) 2
  · have hbd := hG₀ x (Metric.ball_subset_closedBall hx2)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hbd; exact hbd.trans (le_max_left _ _)
  · have hgz : gradient (χ : R2 → ℝ) x = 0 :=
      ((hasGradientAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx2 (hχ_supp h))).gradient
    simp [hgz]

private lemma sol_norm_sq_le_on_ball {m : ℕ} (hm : 4 ≤ m) {R : ℝ} {x : R2}
    (hx : x ∈ Metric.ball (0 : R2) R) :
    solUFun m x ^ 2 + solWFun m x ^ 2 ≤ 2 * Real.exp (2 * R) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans (by decide : 1 ≤ 4) hm
  have habs : |x 0| ≤ R := by
    have h0 : |x 0| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) x 0
    exact h0.trans (by simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hx).le)
  have hexp : Real.exp (x 0) ≤ Real.exp R := Real.exp_le_exp.mpr ((le_abs_self (x 0)).trans habs)
  have h2R : (Real.exp R) ^ 2 = Real.exp (2 * R) := by rw [← Real.exp_nat_mul]; ring_nf
  have hu : solUFun m x ^ 2 ≤ Real.exp (2 * R) := h2R ▸ (sq_abs _).symm.trans_le
    (pow_le_pow_left₀ (abs_nonneg _) (by
      rw [solUFun, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul hexp (Real.abs_cos_le_one _) (abs_nonneg _)
        (Real.exp_pos R).le).trans_eq (mul_one _)) 2)
  have hw : solWFun m x ^ 2 ≤ Real.exp (2 * R) := h2R ▸ (sq_abs _).symm.trans_le
    (pow_le_pow_left₀ (abs_nonneg _) (by
      have hinv : |1 / (m : ℝ)| ≤ 1 := by
        rw [one_div, abs_inv, abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ hm1
      rw [solWFun, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      calc |1 / (m : ℝ)| * Real.exp (x 0) * |Real.sin ((m : ℝ) * x 1)|
          ≤ 1 * Real.exp R * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = Real.exp R := by ring) 2)
  linarith

private lemma sol_integrableOn_ball {m : ℕ} {S : Set R2} (hS : S ⊆ Metric.ball (0 : R2) 3)
    {F : EllipticPDE.ExteriorFormH1 ⟨Metric.ball (0 : R2) 3, Metric.isOpen_ball⟩}
    (hF_norm : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : R2) 3),
      ‖EllipticPDE.exteriorFormH1ToFun F x‖ ^ 2 = solUFun m x ^ 2 + solWFun m x ^ 2) :
    IntegrableOn (fun x ↦ ‖EllipticPDE.exteriorFormH1ToFun F x‖ ^ 2) S := by
  have hcont : Continuous (fun x ↦ solUFun m x ^ 2 + solWFun m x ^ 2) :=
    ((contDiff_solUFun m).continuous.pow 2).add ((contDiff_solWFun m).continuous.pow 2)
  have hint3 : IntegrableOn (fun x ↦ solUFun m x ^ 2 + solWFun m x ^ 2)
      (Metric.ball (0 : R2) 3) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 3)).mono_set
      Metric.ball_subset_closedBall
  exact MeasureTheory.Integrable.congr (hint3.mono_set hS)
    ((ae_restrict_of_ae_restrict_of_subset hS hF_norm).mono fun _ hx ↦ hx.symm)

private lemma caccioppoli_rhs_le {m : ℕ} (hm : 4 ≤ m)
    {F : EllipticPDE.ExteriorFormH1 ⟨Metric.ball (0 : R2) 3, Metric.isOpen_ball⟩}
    (hF_norm : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : R2) 3),
      ‖EllipticPDE.exteriorFormH1ToFun F x‖ ^ 2 = solUFun m x ^ 2 + solWFun m x ^ 2)
    {ψ : R2 → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : tsupport ψ ⊆ Metric.ball (0 : R2) 2)
    {G₀ : ℝ} (hG₀ : ∀ x, ‖gradient ψ x‖ ^ 2 ≤ G₀) :
    ∫ x in Metric.ball (0 : R2) 3,
        ‖gradient ψ x‖ ^ 2 * ‖EllipticPDE.exteriorFormH1ToFun F x‖ ^ 2 ≤
      G₀ * (2 * Real.exp 4) * volume.real (Metric.ball (0 : R2) 3) := by
  have hG₀_nn : 0 ≤ G₀ := (sq_nonneg _).trans (hG₀ 0)
  have hF_int := sol_integrableOn_ball Subset.rfl hF_norm
  have hlhs_int : IntegrableOn
      (fun x ↦ ‖gradient ψ x‖ ^ 2 * ‖EllipticPDE.exteriorFormH1ToFun F x‖ ^ 2)
      (Metric.ball (0 : R2) 3) := by
    refine (hF_int.const_mul G₀).mono' ((contDiff_norm_gradient_sq_continuous
      hψ_cd).aestronglyMeasurable.mul hF_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hG₀ x) (sq_nonneg _)
  have hae_le : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : R2) 3),
      ‖gradient ψ x‖ ^ 2 * ‖EllipticPDE.exteriorFormH1ToFun F x‖ ^ 2 ≤ G₀ * (2 * Real.exp 4) := by
    filter_upwards [hF_norm] with x hx
    by_cases hx2 : x ∈ Metric.ball (0 : R2) 2
    · have hsol := sol_norm_sq_le_on_ball hm (R := 2) hx2
      rw [show (2 : ℝ) * 2 = 4 by norm_num] at hsol
      rw [hx]; exact mul_le_mul (hG₀ x) hsol (by positivity) hG₀_nn
    · have hgz : gradient ψ x = 0 := ((hasGradientAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx2 (hψ_supp h))).gradient
      simp only [hgz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul]
      positivity
  exact (integral_mono_ae hlhs_int (integrableOn_const (measure_ball_lt_top (x := (0 : R2))
    (r := 3)).ne) hae_le).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])

private lemma exists_nat_ge_four_mul_pi_div_twelve (B : ℝ) :
    ∃ m : ℕ, 4 ≤ m ∧ B < (π / 12) * (m : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (B / (π / 12))
  refine ⟨max N 4, le_max_right N 4, ?_⟩
  have hmN : (N : ℝ) ≤ max N 4 := by exact_mod_cast le_max_left N 4
  have hlt : B < (N : ℝ) * (π / 12) := (div_lt_iff₀ (by positivity)).mp hN
  nlinarith [Real.pi_pos]

/-- **Counterexample to `eq:Cap` (`main.tex:288-291`)**: on `Ω = B(0, 3) ⊂ ℝ²`, there
is no universal constant `C` (depending only on the dimension `n = 2`, independent of the
ellipticity constant `M₀ < 1`) satisfying the cutoff Caccioppoli inequality for all uniformly
elliptic Dirac--Beltrami solutions `F` and smooth cutoffs `ψ ∈ C_c^∞(Ω)`. -/
theorem counterexample_eq_Cap_constant_depends_on_n :
    let ΩSet : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 3
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ΩSet, Metric.isOpen_ball⟩
    ¬ ∃ C : ℝ, ∀ (M₀ : ℝ)
      (M : EuclideanSpace ℝ (Fin 2) →
        (EllipticPDE.ExteriorFormFiber 2 →L[ℝ] EllipticPDE.ExteriorFormFiber 2))
      (F : EllipticPDE.ExteriorFormH1 Ω),
      EllipticPDE.IsUniformlyEllipticBeltramiCoeff Ω M M₀ →
      EllipticPDE.IsDiracBeltramiSol Ω M F →
      ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ ΩSet →
        ∑ s : Finset (Fin 2), ∫ x in ΩSet, ψ x ^ 2 * ‖TauCeti.W1p.gradient (F s) x‖ ^ 2 ≤
          C * ∫ x in ΩSet, ‖gradient ψ x‖ ^ 2 * ‖EllipticPDE.exteriorFormH1ToFun F x‖ ^ 2 := by
  intro ΩSet Ω ⟨C, hC⟩
  obtain ⟨ψ, hψ_cd, hψ_cpt, hψ_supp, hψ_bd, hψ_one, G₀, _, hG₀⟩ := exists_fixed_cutoff_ball
  let K₀ : ℝ := G₀ * (2 * Real.exp 4) * volume.real ΩSet
  obtain ⟨m, hm4, hm_lt⟩ := exists_nat_ge_four_mul_pi_div_twelve (max C 0 * K₀)
  obtain ⟨F, hF_sol, hF_grad, hF_norm⟩ := exists_beltramiSolBox m hm4
  have hCap := hC (((m : ℝ) ^ 2 - 1) / ((m : ℝ) ^ 2 + 1)) (beltramiCoeffBox m) F
    (beltramiCoeffBox_elliptic Ω hm4) hF_sol ψ hψ_cd hψ_cpt
    (hψ_supp.trans (Metric.ball_subset_ball (by norm_num)))
  have hlhs := caccioppoli_lhs_ge hm4 hF_grad hψ_cd.continuous hψ_bd hψ_one
  have hrhs := caccioppoli_rhs_le hm4 hF_norm hψ_cd hψ_supp hG₀
  have hCrhs : C * ∫ x in ΩSet,
      ‖gradient ψ x‖ ^ 2 * ‖EllipticPDE.exteriorFormH1ToFun F x‖ ^ 2 ≤ max C 0 * K₀ :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (integral_nonneg fun _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hrhs (le_max_right C 0))
  linarith

private lemma exteriorFormH1ValueL_restrict_norm_sq {Ω V' : Opens R2} (hV' : V' ≤ Ω)
    (F : EllipticPDE.ExteriorFormH1 Ω) :
    ‖EllipticPDE.exteriorFormH1ValueL (EllipticPDE.restrictExteriorFormH1L hV' F)‖ ^ 2 =
      ∫ x in (V' : Set R2), ‖EllipticPDE.exteriorFormH1ToFun F x‖ ^ 2 := by
  have hterm (s : Finset (Fin 2)) :
      ‖EllipticPDE.exteriorFormH1ValueL (EllipticPDE.restrictExteriorFormH1L hV' F) s‖ ^ 2 =
        ∫ x in (V' : Set R2), (TauCeti.W1p.value (F s) x) ^ 2 := by
    rw [EllipticPDE.exteriorFormH1ValueL_apply, ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_restrictL_ae hV' (F s)] with x hx
    rw [EllipticPDE.restrictExteriorFormH1L_apply, hx]
  have hint (s : Finset (Fin 2)) :
      IntegrableOn (fun x ↦ (TauCeti.W1p.value (F s) x) ^ 2) (V' : Set R2) :=
    IntegrableOn.mono_set (Lp.memLp (TauCeti.W1p.value (F s))).integrable_sq
      (SetLike.coe_subset_coe.mpr hV')
  rw [PiLp.norm_sq_eq_of_L2]; simp_rw [hterm]; rw [← integral_finsetSum _ fun s _ ↦ hint s]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [EllipticPDE.exteriorFormH1ToFun_apply, Real.norm_eq_abs, sq_abs]

private lemma restrict_l2_norm_le_box {m : ℕ} (hm : 4 ≤ m) {V' : Opens R2}
    (hV' : V' ≤ ⟨Metric.ball 0 3, Metric.isOpen_ball⟩)
    {F : EllipticPDE.ExteriorFormH1 ⟨Metric.ball (0 : R2) 3, Metric.isOpen_ball⟩}
    (hF_norm : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : R2) 3),
      ‖EllipticPDE.exteriorFormH1ToFun F x‖ ^ 2 = solUFun m x ^ 2 + solWFun m x ^ 2) :
    ‖EllipticPDE.exteriorFormH1ValueL (EllipticPDE.restrictExteriorFormH1L hV' F)‖ ^ 2 ≤
      2 * Real.exp 6 * volume.real (Metric.ball (0 : R2) 3) := by
  have hV'sub : (V' : Set R2) ⊆ Metric.ball 0 3 := SetLike.coe_subset_coe.mpr hV'
  have hint_3 : IntegrableOn (fun _ : R2 ↦ 2 * Real.exp 6) (Metric.ball (0 : R2) 3) :=
    integrableOn_const (measure_ball_lt_top (x := (0 : R2)) (r := 3)).ne
  have hae_le : ∀ᵐ x ∂volume.restrict (V' : Set R2),
      ‖EllipticPDE.exteriorFormH1ToFun F x‖ ^ 2 ≤ 2 * Real.exp 6 := by
    filter_upwards [ae_restrict_mem V'.isOpen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hV'sub hF_norm] with x hxV hx
    have hsol := sol_norm_sq_le_on_ball hm (R := 3) (hV' hxV)
    rw [show (2 : ℝ) * 3 = 6 by norm_num] at hsol; exact hx.trans_le hsol
  calc ‖EllipticPDE.exteriorFormH1ValueL (EllipticPDE.restrictExteriorFormH1L hV' F)‖ ^ 2
      = ∫ x in (V' : Set R2), ‖EllipticPDE.exteriorFormH1ToFun F x‖ ^ 2 :=
        exteriorFormH1ValueL_restrict_norm_sq hV' F
    _ ≤ ∫ _ in (V' : Set R2), (2 * Real.exp 6) :=
        integral_mono_ae (sol_integrableOn_ball hV'sub hF_norm) (hint_3.mono_set hV'sub) hae_le
    _ ≤ ∫ _ in Metric.ball (0 : R2) 3, (2 * Real.exp 6) :=
        setIntegral_mono_set hint_3 (Filter.Eventually.of_forall fun _ ↦ by positivity)
          (Filter.Eventually.of_forall hV'sub)
    _ = 2 * Real.exp 6 * volume.real (Metric.ball (0 : R2) 3) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

private lemma restrict_h1_norm_sq_ge_box {m : ℕ} (hm : 4 ≤ m)
    {F : EllipticPDE.ExteriorFormH1 ⟨Metric.ball (0 : R2) 3, Metric.isOpen_ball⟩}
    (hF_grad : (TauCeti.W1p.gradient (F ∅) : R2 → R2)
      =ᵐ[volume.restrict (Metric.ball 0 3)] gradient (solUFun m)) :
    (π / 12) * (m : ℝ) ≤
      ‖EllipticPDE.restrictExteriorFormH1L (U := ⟨Metric.ball (0 : R2) 1, Metric.isOpen_ball⟩)
        (Metric.ball_subset_ball (by norm_num)) F‖ ^ 2 := by
  let U : Opens R2 := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let hUΩ : U ≤ ⟨Metric.ball (0 : R2) 3, Metric.isOpen_ball⟩ :=
    Metric.ball_subset_ball (by norm_num)
  let FU := EllipticPDE.restrictExteriorFormH1L hUΩ F
  have hgradU : (TauCeti.W1p.gradient (FU ∅) : R2 → R2) =ᵐ[volume.restrict ↑U]
      gradient (solUFun m) := by
    rw [EllipticPDE.restrictExteriorFormH1L_apply]
    exact (TauCeti.W1p.gradient_restrictL_ae hUΩ (F ∅)).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hUΩ) hF_grad)
  have hR_subU : lowerBox m ⊆ (U : Set R2) := lowerBox_subset_ball_one hm
  have hbox := lowerBox_grad_integral_ge hm hR_subU
    (fun x ↦ ‖TauCeti.W1p.gradient (FU ∅) x‖ ^ 2)
    (Lp.memLp (TauCeti.W1p.gradient (FU ∅))).norm.integrable_sq
    (by filter_upwards [ae_restrict_of_ae_restrict_of_subset hR_subU hgradU] with x hx; rw [hx])
  have hmono := setIntegral_mono_set (Lp.memLp (TauCeti.W1p.gradient (FU ∅))).norm.integrable_sq
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall hR_subU)
  rw [TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq] at hmono
  have hle1 : ‖TauCeti.W1p.gradient (FU ∅)‖ ^ 2 ≤ ‖FU ∅‖ ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    linarith [sq_nonneg ‖TauCeti.W1p.value (FU ∅)‖]
  exact hbox.trans (hmono.trans (hle1.trans (pow_le_pow_left₀ (norm_nonneg _)
    (PiLp.norm_apply_le FU ∅) 2)))

private lemma exists_beltramiSolBox_counter {V' : Opens R2}
    (hV' : V' ≤ ⟨Metric.ball 0 3, Metric.isOpen_ball⟩) (C' : ℝ) :
    let Ω : Opens R2 := ⟨Metric.ball 0 3, Metric.isOpen_ball⟩
    let U : Opens R2 := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ (M₀ : ℝ) (M : R2 → (EllipticPDE.ExteriorFormFiber 2 →L[ℝ] EllipticPDE.ExteriorFormFiber 2))
      (F : EllipticPDE.ExteriorFormH1 Ω),
      EllipticPDE.IsUniformlyEllipticBeltramiCoeff Ω M M₀ ∧
      EllipticPDE.IsDiracBeltramiSol Ω M F ∧
      C' * ‖EllipticPDE.exteriorFormH1ValueL (EllipticPDE.restrictExteriorFormH1L hV' F)‖ <
        ‖EllipticPDE.restrictExteriorFormH1L (U := U)
          (Metric.ball_subset_ball (by norm_num)) F‖ := by
  intro Ω U
  let Bsq : ℝ := 2 * Real.exp 6 * volume.real (Metric.ball (0 : R2) 3)
  obtain ⟨m, hm4, hm_lt⟩ := exists_nat_ge_four_mul_pi_div_twelve (max C' 0 ^ 2 * Bsq)
  obtain ⟨F, hF_sol, hF_grad, hF_norm⟩ := exists_beltramiSolBox m hm4
  refine ⟨((m : ℝ) ^ 2 - 1) / ((m : ℝ) ^ 2 + 1), beltramiCoeffBox m, F,
    beltramiCoeffBox_elliptic Ω hm4, hF_sol, ?_⟩
  have hl2 := restrict_l2_norm_le_box hm4 hV' hF_norm
  have hh1 := restrict_h1_norm_sq_ge_box hm4 hF_grad
  have hle : C' * ‖EllipticPDE.exteriorFormH1ValueL (EllipticPDE.restrictExteriorFormH1L hV' F)‖ ≤
      max C' 0 * ‖EllipticPDE.exteriorFormH1ValueL
        (EllipticPDE.restrictExteriorFormH1L hV' F)‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hsq : (max C' 0 * ‖EllipticPDE.exteriorFormH1ValueL
      (EllipticPDE.restrictExteriorFormH1L hV' F)‖) ^ 2 <
      ‖EllipticPDE.restrictExteriorFormH1L (U := U)
        (Metric.ball_subset_ball (by norm_num)) F‖ ^ 2 := by
    rw [mul_pow]; linarith [mul_le_mul_of_nonneg_left hl2 (sq_nonneg (max C' 0))]
  exact hle.trans_lt (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq)

/-- **Counterexample to `eq:Cap2` (`main.tex:292-296`) and `main.tex:342`**: on
`U = B(0, 1) ⋐ V = B(0, 2) ⋐ Ω = B(0, 3) ⊂ ℝ²`, there is no constant `C'` depending only on
`(n, U, V)` (independent of `M₀ < 1`) such that `‖F|_U‖_{H¹(U)} ≤ C' ‖F|_V‖_{L²(V)}` for all
uniformly elliptic Dirac--Beltrami solutions `F`; moreover, for every `V' ⋐ Ω` containing
`closure U`, no constant `C'` (and in particular not `C' = 1` as written in `main.tex:342`)
holds uniformly over `M₀ < 1`. -/
theorem counterexample_eq_Cap2_constant_depends_on_nUV :
    let ΩSet : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 3
    let VSet : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
    let USet : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ΩSet, Metric.isOpen_ball⟩
    let V : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨VSet, Metric.isOpen_ball⟩
    let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨USet, Metric.isOpen_ball⟩
    let hUΩ : U ≤ Ω := Metric.ball_subset_ball (by norm_num)
    let hVΩ : V ≤ Ω := Metric.ball_subset_ball (by norm_num)
    (TauCeti.PDE.IsSmoothBoundedDomain USet ∧ TauCeti.PDE.IsSmoothBoundedDomain VSet ∧
      TauCeti.PDE.IsSmoothBoundedDomain ΩSet ∧
      closure USet ⊆ VSet ∧ closure VSet ⊆ ΩSet) ∧
    (¬ ∃ C' : ℝ, ∀ (M₀ : ℝ)
      (M : EuclideanSpace ℝ (Fin 2) →
        (EllipticPDE.ExteriorFormFiber 2 →L[ℝ] EllipticPDE.ExteriorFormFiber 2))
      (F : EllipticPDE.ExteriorFormH1 Ω),
      EllipticPDE.IsUniformlyEllipticBeltramiCoeff Ω M M₀ →
      EllipticPDE.IsDiracBeltramiSol Ω M F →
      ‖EllipticPDE.restrictExteriorFormH1L hUΩ F‖ ≤
        C' * ‖EllipticPDE.exteriorFormH1ValueL
          (EllipticPDE.restrictExteriorFormH1L hVΩ F)‖) ∧
    (¬ ∃ (V' : Opens (EuclideanSpace ℝ (Fin 2))) (C' : ℝ),
      closure USet ⊆ (V' : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∃ hV'Ω : closure (V' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ΩSet,
        ∀ (M₀ : ℝ)
          (M : EuclideanSpace ℝ (Fin 2) →
            (EllipticPDE.ExteriorFormFiber 2 →L[ℝ] EllipticPDE.ExteriorFormFiber 2))
          (F : EllipticPDE.ExteriorFormH1 Ω),
          EllipticPDE.IsUniformlyEllipticBeltramiCoeff Ω M M₀ →
          EllipticPDE.IsDiracBeltramiSol Ω M F →
          ‖EllipticPDE.restrictExteriorFormH1L hUΩ F‖ ≤
            C' * ‖EllipticPDE.exteriorFormH1ValueL
              (EllipticPDE.restrictExteriorFormH1L (subset_closure.trans hV'Ω) F)‖) := by
  intro ΩSet VSet USet Ω V U hUΩ hVΩ
  refine ⟨⟨TauCeti.PDE.isSmoothBoundedDomain_ball 0 one_pos,
      TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos,
      TauCeti.PDE.isSmoothBoundedDomain_ball 0 (by norm_num),
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball one_lt_two),
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))⟩,
    ?_, ?_⟩
  · rintro ⟨C', hC'⟩
    obtain ⟨M₀, M, F, hM, hF, hlt⟩ := exists_beltramiSolBox_counter hVΩ C'
    linarith [hC' M₀ M F hM hF]
  · rintro ⟨V', C', _, hV'Ω, hbd⟩
    obtain ⟨M₀, M, F, hM, hF, hlt⟩ :=
      exists_beltramiSolBox_counter (subset_closure.trans hV'Ω) C'
    linarith [hbd M₀ M F hM hF]

end CaccioppoliCounterexamples

/-! ### Section 3: Counterexample to Global Strong `H¹` Convergence in Proposition 0.1 -/

section MontelGlobalCounterexample

private noncomputable def planeEquivComplex : R2 ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := !₂[z.re, z.im]
  map_add' _ _ := Complex.ext rfl rfl
  map_smul' _ _ := Complex.ext (by simp) (by simp)
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := Complex.ext rfl rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖({ re := x 0, im := x 1 } : ℂ)‖ ^ 2 = ‖x‖ ^ 2
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq]

private lemma planeEquivComplex_toCLM_apply (x : R2) :
    planeEquivComplex.toContinuousLinearMap x = ⟨x 0, x 1⟩ := rfl

private noncomputable def montelUFun (j : ℕ) (x : R2) : ℝ :=
  (Real.sqrt ((j : ℝ) + 1))⁻¹ * ((planeEquivComplex x) ^ (j + 1)).re

private noncomputable def montelWFun (j : ℕ) (x : R2) : ℝ :=
  -((Real.sqrt ((j : ℝ) + 1))⁻¹ * ((planeEquivComplex x) ^ (j + 1)).im)

private lemma contDiff_montelUFun (j : ℕ) : ContDiff ℝ 1 (montelUFun j) := by
  change ContDiff ℝ 1 fun x : R2 ↦
    (Real.sqrt ((j : ℝ) + 1))⁻¹ *
      Complex.reCLM ((planeEquivComplex.toContinuousLinearMap x) ^ (j + 1))
  fun_prop

private lemma contDiff_montelWFun (j : ℕ) : ContDiff ℝ 1 (montelWFun j) := by
  change ContDiff ℝ 1 fun x : R2 ↦
    -((Real.sqrt ((j : ℝ) + 1))⁻¹ *
      Complex.imCLM ((planeEquivComplex.toContinuousLinearMap x) ^ (j + 1)))
  fun_prop

private lemma hasDerivAt_montelPoly (j : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ ((Real.sqrt ((j : ℝ) + 1))⁻¹ : ℂ) * w ^ (j + 1))
      ((Real.sqrt ((j : ℝ) + 1) : ℂ) * z ^ j) z := by
  have hpow := (hasDerivAt_pow (j + 1) z).const_mul ((Real.sqrt ((j : ℝ) + 1))⁻¹ : ℂ)
  have hcoeff : ((Real.sqrt ((j : ℝ) + 1))⁻¹ : ℂ) * (((j + 1 : ℕ) : ℂ)) =
      (Real.sqrt ((j : ℝ) + 1) : ℂ) := by
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    exact_mod_cast (by
      field_simp [(Real.sqrt_pos.mpr hj).ne']; exact (Real.sq_sqrt hj.le).symm :
      (Real.sqrt ((j : ℝ) + 1))⁻¹ * ((j : ℝ) + 1) = Real.sqrt ((j : ℝ) + 1))
  simp only [Nat.add_sub_cancel] at hpow
  convert hpow using 1; rw [← mul_assoc, hcoeff]

private lemma hasFDerivAt_montelHolo (j : ℕ) (x : R2) :
    let D : ℂ := (Real.sqrt ((j : ℝ) + 1) : ℂ) * (planeEquivComplex x) ^ j
    HasFDerivAt
      (fun y : R2 ↦ ((Real.sqrt ((j : ℝ) + 1))⁻¹ : ℂ) * (planeEquivComplex y) ^ (j + 1))
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) D).restrictScalars ℝ).comp
        planeEquivComplex.toContinuousLinearMap) x :=
  ((hasDerivAt_montelPoly j (planeEquivComplex x)).hasFDerivAt.restrictScalars ℝ).comp x
    planeEquivComplex.toContinuousLinearMap.hasFDerivAt

private lemma gradient_montelUFun (j : ℕ) (x : R2) :
    let D : ℂ := (Real.sqrt ((j : ℝ) + 1) : ℂ) * (planeEquivComplex x) ^ j
    gradient (montelUFun j) x =
      D.re • EuclideanSpace.single 0 1 + (-D.im) • EuclideanSpace.single 1 1 := by
  intro D
  have hre : HasFDerivAt (montelUFun j)
      (Complex.reCLM.comp
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) D).restrictScalars ℝ).comp
          planeEquivComplex.toContinuousLinearMap)) x := by
    convert Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_montelHolo j x) using 1
    ext y; simp [montelUFun]
  refine gradient_of_hasFDerivAt_eval hre fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul, planeEquivComplex_toCLM_apply, Complex.mul_re]; ring

private lemma gradient_montelWFun (j : ℕ) (x : R2) :
    let D : ℂ := (Real.sqrt ((j : ℝ) + 1) : ℂ) * (planeEquivComplex x) ^ j
    gradient (montelWFun j) x =
      (-D.im) • EuclideanSpace.single 0 1 + (-D.re) • EuclideanSpace.single 1 1 := by
  intro D
  have him : HasFDerivAt (montelWFun j)
      ((-Complex.imCLM).comp
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) D).restrictScalars ℝ).comp
          planeEquivComplex.toContinuousLinearMap)) x := by
    convert (-Complex.imCLM).hasFDerivAt.comp x (hasFDerivAt_montelHolo j x) using 1
    ext y; simp [montelWFun]
  refine gradient_of_hasFDerivAt_eval him fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, neg_apply, Complex.imCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul, planeEquivComplex_toCLM_apply, Complex.mul_im]; ring

private lemma norm_sq_gradient_montel (j : ℕ) (x : R2) :
    ‖gradient (montelUFun j) x‖ ^ 2 = ((j : ℝ) + 1) * ‖planeEquivComplex x‖ ^ (2 * j) ∧
    ‖gradient (montelWFun j) x‖ ^ 2 = ((j : ℝ) + 1) * ‖planeEquivComplex x‖ ^ (2 * j) := by
  let D : ℂ := (Real.sqrt ((j : ℝ) + 1) : ℂ) * (planeEquivComplex x) ^ j
  have hDsq : D.re ^ 2 + D.im ^ 2 = ((j : ℝ) + 1) * ‖planeEquivComplex x‖ ^ (2 * j) := by
    have hnorm : ‖D‖ ^ 2 = ((j : ℝ) + 1) * ‖planeEquivComplex x‖ ^ (2 * j) := by
      dsimp [D]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        norm_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm j 2]
    rw [← hnorm, Complex.sq_norm, Complex.normSq_apply]; ring
  have hu : ‖gradient (montelUFun j) x‖ ^ 2 = D.re ^ 2 + D.im ^ 2 := by
    rw [gradient_montelUFun, norm_sq_single_add_single]; ring
  have hw : ‖gradient (montelWFun j) x‖ ^ 2 = D.re ^ 2 + D.im ^ 2 := by
    rw [gradient_montelWFun, norm_sq_single_add_single]; ring
  exact ⟨hu.trans hDsq, hw.trans hDsq⟩

private lemma integral_ball_norm_pow_eq_pi (j : ℕ) :
    ∫ x in Metric.ball (0 : R2) 1, ((j : ℝ) + 1) * ‖planeEquivComplex x‖ ^ (2 * j) = π := by
  let f : ℂ → ℝ := fun z ↦ ((j : ℝ) + 1) * ‖z‖ ^ (2 * j)
  have hpre : planeEquivComplex ⁻¹' Metric.ball (0 : ℂ) 1 = Metric.ball (0 : R2) 1 := by
    ext x; simp [Metric.mem_ball, dist_zero_right]
  have hpush : ∫ x in Metric.ball (0 : R2) 1, f (planeEquivComplex x) =
      ∫ z in Metric.ball (0 : ℂ) 1, f z := by
    rw [← hpre]; exact planeEquivComplex.measurePreserving.setIntegral_preimage_emb
      planeEquivComplex.toHomeomorph.measurableEmbedding f (Metric.ball 0 1)
  have hae_ball : (Metric.ball (0 : ℂ) 1 : Set ℂ) =ᵐ[volume] Metric.closedBall (0 : ℂ) 1 := by
    rw [MeasureTheory.ae_eq_set, Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall,
      Metric.closedBall_sdiff_ball, measure_empty,
      MeasureTheory.Measure.addHaar_sphere volume (0 : ℂ) 1]
    exact ⟨rfl, rfl⟩
  have hann : Metric.closedBall (0 : ℂ) 1 = { z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1 } := by
    ext z; simp [Metric.mem_closedBall, dist_zero_right, norm_nonneg]
  have hpolar := TauCeti.integral_annulus_eq_integral_circleMap (f := f) (z₀ := 0)
    (a := 0) (b := 1) le_rfl zero_le_one (Continuous.continuousOn (by fun_prop))
  have hrad : ∫ r in (0 : ℝ)..1, r • ∫ θ in -π..π, f (circleMap 0 r θ) =
      ∫ r in (0 : ℝ)..1, (2 * π * ((j : ℝ) + 1)) * r ^ (2 * j + 1) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hr
    have hcon : ∫ θ in -π..π, f (circleMap 0 r θ) =
        ∫ _ in -π..π, ((j : ℝ) + 1) * r ^ (2 * j) :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        dsimp [f]; rw [norm_circleMap_zero, abs_of_nonneg hr.1]
    rw [hcon, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]; ring
  rw [hpush, setIntegral_congr_set hae_ball, hann, hpolar, hrad,
    intervalIntegral.integral_const_mul, integral_pow]
  have hden : (2 * j + 1 : ℕ) + 1 = 2 * j + 2 := by omega
  rw [hden, one_pow, zero_pow (by omega), sub_zero]
  have hj0 : (j : ℝ) + 1 ≠ 0 := by positivity
  push_cast; field_simp [hj0]; ring

private lemma montel_l2_bound {Ω : Opens R2} (j : ℕ) (hΩ : (Ω : Set R2) = Metric.ball 0 1)
    {U W : TauCeti.W1p volume Ω 2}
    (hU_val : (TauCeti.W1p.value U : R2 → ℝ) =ᵐ[volume.restrict ↑Ω] montelUFun j)
    (hW_val : (TauCeti.W1p.value W : R2 → ℝ) =ᵐ[volume.restrict ↑Ω] montelWFun j) :
    ‖EllipticPDE.exteriorFormH1ValueL (zeroTwoForm U W)‖ ^ 2 ≤
      2 * volume.real (Metric.ball (0 : R2) 1) / ((j : ℝ) + 1) := by
  have hcomp (V : TauCeti.W1p volume Ω 2) (f : R2 → ℝ)
      (hV : (TauCeti.W1p.value V : R2 → ℝ) =ᵐ[volume.restrict ↑Ω] f) :
      IntegrableOn (fun x ↦ f x ^ 2) ↑Ω ∧
        ‖TauCeti.W1p.value V‖ ^ 2 = ∫ x in (Ω : Set R2), f x ^ 2 :=
    ⟨MeasureTheory.Integrable.congr (Lp.memLp (TauCeti.W1p.value V)).integrable_sq
        (by filter_upwards [hV] with x hx; rw [hx]),
      (TauCeti.W1p.integral_value_sq_eq_norm_value_sq V).symm.trans
        (integral_congr_ae (by filter_upwards [hV] with x hx; rw [hx]))⟩
  obtain ⟨hu_int, hu_eq⟩ := hcomp U (montelUFun j) hU_val
  obtain ⟨hw_int, hw_eq⟩ := hcomp W (montelWFun j) hW_val
  have hl2_eq : ‖EllipticPDE.exteriorFormH1ValueL (zeroTwoForm U W)‖ ^ 2 =
      ∫ x in (Ω : Set R2), (montelUFun j x ^ 2 + montelWFun j x ^ 2) := by
    rw [(norm_sq_zeroTwoForm U W).2, hu_eq, hw_eq, integral_add hu_int hw_int]
  have hpt : ∀ᵐ x ∂volume.restrict (Ω : Set R2),
      montelUFun j x ^ 2 + montelWFun j x ^ 2 ≤ 2 / ((j : ℝ) + 1) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [hΩ, Metric.mem_ball, dist_zero_right] at hx
    have hzpow : ‖(planeEquivComplex x) ^ (j + 1)‖ ^ 2 ≤ 1 := by
      rw [norm_pow, ← pow_mul]
      exact pow_le_one₀ (norm_nonneg _) (by rw [planeEquivComplex.norm_map]; exact hx.le)
    have hsq : montelUFun j x ^ 2 + montelWFun j x ^ 2 =
        ((j : ℝ) + 1)⁻¹ * ‖(planeEquivComplex x) ^ (j + 1)‖ ^ 2 := by
      rw [montelUFun, montelWFun, Complex.sq_norm, Complex.normSq_apply]
      have hsq_inv : ((Real.sqrt ((j : ℝ) + 1))⁻¹) ^ 2 = ((j : ℝ) + 1)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (by positivity)]
      nlinarith [hsq_inv]
    rw [hsq]; exact (mul_le_of_le_one_right (by positivity) hzpow).trans
      (by rw [← one_div]; gcongr; norm_num)
  have hle := integral_mono_ae (hu_int.add hw_int) (integrableOn_const <| by
    rw [hΩ]; exact (measure_ball_lt_top (x := (0 : R2)) (r := 1)).ne) hpt
  dsimp only [Pi.add_apply] at hle
  rw [← hl2_eq, setIntegral_const, smul_eq_mul] at hle
  have hvol : volume.real (Ω : Set R2) = volume.real (Metric.ball (0 : R2) 1) :=
    congrArg volume.real hΩ
  rw [hvol] at hle; exact hle.trans_eq (by ring)

private lemma exists_montelCounterSeq (j : ℕ) :
    let ΩSet : Set R2 := Metric.ball 0 1
    let Ω : Opens R2 := ⟨ΩSet, Metric.isOpen_ball⟩
    ∃ F : EllipticPDE.ExteriorFormH1 Ω,
      EllipticPDE.IsDiracBeltramiSol Ω 0 F ∧
      ‖F‖ ^ 2 = ‖EllipticPDE.exteriorFormH1ValueL F‖ ^ 2 + 2 * π ∧
      ‖EllipticPDE.exteriorFormH1ValueL F‖ ^ 2 ≤ 2 * volume.real ΩSet / ((j : ℝ) + 1) := by
  intro ΩSet Ω
  obtain ⟨U, hU_val, hU_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
      (Omega := Ω) (p := 2) isOpen_univ (contDiff_montelUFun j).contDiffOn
      (isCompact_closedBall (0 : R2) 1) Metric.ball_subset_closedBall (Set.subset_univ _)
  obtain ⟨W, hW_val, hW_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
      (Omega := Ω) (p := 2) isOpen_univ (contDiff_montelWFun j).contDiffOn
      (isCompact_closedBall (0 : R2) 1) Metric.ball_subset_closedBall (Set.subset_univ _)
  have hsol0 := isDiracBeltramiSol_zeroTwo_of_partials_ae 0
    (w1pPartialDerivL_of_gradient_ae (Ω := Ω) (u := U)
      (hU_grad.trans (Filter.Eventually.of_forall (gradient_montelUFun j))))
    (w1pPartialDerivL_of_gradient_ae (Ω := Ω) (u := W)
      (hW_grad.trans (Filter.Eventually.of_forall (gradient_montelWFun j))))
    (Filter.Eventually.of_forall fun _ ↦ by ring) (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hsol : EllipticPDE.IsDiracBeltramiSol Ω 0 (zeroTwoForm U W) := by
    convert hsol0 using 1; ext; simp
  have hUg : ‖TauCeti.W1p.gradient U‖ ^ 2 = π := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact (integral_congr_ae (by
      filter_upwards [hU_grad] with x hx; rw [hx, (norm_sq_gradient_montel j x).1])).trans
      (integral_ball_norm_pow_eq_pi j)
  have hWg : ‖TauCeti.W1p.gradient W‖ ^ 2 = π := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact (integral_congr_ae (by
      filter_upwards [hW_grad] with x hx; rw [hx, (norm_sq_gradient_montel j x).2])).trans
      (integral_ball_norm_pow_eq_pi j)
  exact ⟨zeroTwoForm U W, hsol, by rw [(norm_sq_zeroTwoForm U W).1, hUg, hWg]; ring,
    montel_l2_bound j rfl hU_val hW_val⟩

private lemma montel_tendsto_zero_local {Ω : Opens R2}
    (hΩ : (Ω : Set R2) = Metric.ball 0 1)
    {M : R2 → (EllipticPDE.ExteriorFormFiber 2 →L[ℝ] EllipticPDE.ExteriorFormFiber 2)}
    (hM : EllipticPDE.IsUniformlyEllipticBeltramiCoeff Ω M 0)
    {F : ℕ → EllipticPDE.ExteriorFormH1 Ω}
    (hF_sol : ∀ j, EllipticPDE.IsDiracBeltramiSol Ω M (F j))
    (hF_l2 : ∀ j, ‖EllipticPDE.exteriorFormH1ValueL (F j)‖ ^ 2 ≤
      2 * volume.real (Metric.ball (0 : R2) 1) / ((j : ℝ) + 1)) :
    Filter.Tendsto (fun j ↦ EllipticPDE.exteriorFormH1ValueL (F j)) Filter.atTop (𝓝 0) ∧
    ∀ U : Opens R2, ∀ hU : closure (U : Set R2) ⊆ (Ω : Set R2),
      Filter.Tendsto (fun j ↦ EllipticPDE.restrictExteriorFormH1L (subset_closure.trans hU) (F j))
        Filter.atTop (𝓝 0) := by
  have hL2 : Filter.Tendsto (fun j ↦ EllipticPDE.exteriorFormH1ValueL (F j))
      Filter.atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
    have hsq : Filter.Tendsto (fun j ↦ ‖EllipticPDE.exteriorFormH1ValueL (F j)‖ ^ 2)
        Filter.atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) hF_l2 ?_
      have hinv : Filter.Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := 2 * volume.real (Metric.ball (0 : R2) 1))).mul hinv
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  refine ⟨hL2, fun U hU ↦ ?_⟩
  have hUc : IsCompact (closure (U : Set R2)) :=
    (isCompact_closedBall (0 : R2) 1).of_isClosed_subset isClosed_closure
      (hU.trans (hΩ ▸ Metric.ball_subset_closedBall))
  obtain ⟨C, _, hC⟩ := EllipticPDE.norm_exteriorFormH1_le_of_isDiracBeltramiSol hM hUc hU
  rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ hC (F j) (hF_sol j)) ?_
  simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := C)).mul hL2.norm

/-- **Counterexample to global strong `H¹(Ω; ⋀)` convergence in Proposition 0.1
(`prop:Mont`, `main.tex:308,326`)**: on `Ω = B(0, 1) ⊂ ℝ²` with `M = 0`, the sequence
`F_j(z) = (j + 1)^{-1/2} (Re(z^{j+1}) e_∅ - Im(z^{j+1}) e_{0,1})` solves `𝓓⁻ F_j = 0`, is
uniformly bounded in `H¹(Ω; ⋀)`, converges to `0` in `L²(Ω; ⋀)` (and in `H¹(U; ⋀)` on every
`U ⋐ Ω`), yet satisfies `√(2π) ≤ ‖F_j‖_{H¹(Ω)}` and admits no strongly convergent subsequence
in `H¹(Ω; ⋀)`. -/
theorem counterexample_prop1_no_global_h1_convergence :
    let ΩSet : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ΩSet, Metric.isOpen_ball⟩
    let M : EuclideanSpace ℝ (Fin 2) →
        (EllipticPDE.ExteriorFormFiber 2 →L[ℝ] EllipticPDE.ExteriorFormFiber 2) := 0
    ∃ (F : ℕ → EllipticPDE.ExteriorFormH1 Ω) (B : ℝ),
      TauCeti.PDE.IsSmoothBoundedDomain ΩSet ∧
      EllipticPDE.IsUniformlyEllipticBeltramiCoeff Ω M 0 ∧
      (∀ j, EllipticPDE.IsDiracBeltramiSol Ω M (F j)) ∧
      (∀ j, ‖F j‖ ≤ B) ∧
      Filter.Tendsto (fun j ↦ EllipticPDE.exteriorFormH1ValueL (F j)) Filter.atTop (𝓝 0) ∧
      (∀ U : Opens (EuclideanSpace ℝ (Fin 2)),
        ∀ hU : closure (U : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ΩSet,
          Filter.Tendsto
            (fun j ↦ EllipticPDE.restrictExteriorFormH1L (subset_closure.trans hU) (F j))
            Filter.atTop (𝓝 0)) ∧
      (¬ ∃ (φ : ℕ → ℕ) (F_lim : EllipticPDE.ExteriorFormH1 Ω),
        StrictMono φ ∧ Filter.Tendsto (fun k ↦ F (φ k)) Filter.atTop (𝓝 F_lim)) := by
  intro ΩSet Ω M
  choose F hF_sol hF_norm hF_l2 using exists_montelCounterSeq
  let B : ℝ := Real.sqrt (2 * volume.real ΩSet + 2 * π)
  have hM : EllipticPDE.IsUniformlyEllipticBeltramiCoeff Ω M 0 := by
    rw [EllipticPDE.isUniformlyEllipticBeltramiCoeff_iff]
    exact ⟨le_rfl, zero_lt_one, Filter.Eventually.of_forall fun _ ↦ by simp [M]⟩
  have hF_bd : ∀ j, ‖F j‖ ≤ B := fun j ↦ Real.le_sqrt_of_sq_le <| by
    have hdiv : 2 * volume.real ΩSet / ((j : ℝ) + 1) ≤ 2 * volume.real ΩSet :=
      div_le_self (by positivity) (by linarith)
    linarith [hF_norm j, hF_l2 j]
  obtain ⟨hL2_tend, hU_tend⟩ := montel_tendsto_zero_local rfl hM hF_sol hF_l2
  refine ⟨F, B, TauCeti.PDE.isSmoothBoundedDomain_ball 0 one_pos, hM, hF_sol, hF_bd,
    hL2_tend, hU_tend, ?_⟩
  rintro ⟨φ, F_lim, hφ, hlim⟩
  have hv0 : EllipticPDE.exteriorFormH1ValueL F_lim = 0 :=
    tendsto_nhds_unique ((EllipticPDE.exteriorFormH1ValueL.continuous.tendsto F_lim).comp hlim)
      (hL2_tend.comp hφ.tendsto_atTop)
  have hFlim0 : F_lim = 0 := by
    refine PiLp.ext fun s ↦ TauCeti.W1p.ext_value ?_
    have hs := congrArg (fun G : EllipticPDE.ExteriorFormL2 Ω ↦ G s) hv0
    simpa only [EllipticPDE.exteriorFormH1ValueL_apply, PiLp.zero_apply,
      ← TauCeti.W1p.valueL_apply, map_zero] using hs
  have hnorm_lim : Filter.Tendsto (fun k ↦ ‖F (φ k)‖) Filter.atTop (𝓝 0) := by
    simpa only [hFlim0, norm_zero] using hlim.norm
  have hle0 : Real.sqrt (2 * π) ≤ 0 := ge_of_tendsto hnorm_lim <| Filter.Eventually.of_forall
    fun k ↦ Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by
      linarith [hF_norm (φ k), sq_nonneg ‖EllipticPDE.exteriorFormH1ValueL (F (φ k))‖]⟩
  linarith [Real.sqrt_pos.mpr (by positivity : 0 < 2 * π)]

end MontelGlobalCounterexample

end Papers.arxiv_2011_12185

end
