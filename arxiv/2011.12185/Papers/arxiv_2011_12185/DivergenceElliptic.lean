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
public import PaperLib.Analysis.EllipticPDE.DivergenceCaccioppoli
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Geometry.SmoothBoundary.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Divergence-Form Elliptic Compactness, Cayley Contraction, and Hodge Equivalence

This module formalizes Section 3 (`Applications`) of Erik Duse's paper on generalized
Montel theorems for elliptic systems and the erratum counterexample in dimension `3`, proved
unconditionally under standard Lean axioms:

1. **Cayley transform contraction (`Lemma A.3` of `[D]`, `main.tex:374-381`)**:
   `cayley_contraction_lemma_a3`, `cayleyInverseField`, `cayleyBeltramiField`, and
   `cayleyBeltramiField_isUniformlyElliptic`.
2. **Algebraic Hodge equivalence (`Theorem 6.2` of `[D]`, `main.tex:382-386`)**:
   `hodge_equivalence_zeroTwoForm` and `weakDivElliptic_of_diracBeltrami_zeroTwoForm`.
3. **Erratum counterexample (`main.tex:382-386`)**:
   `counterexample_hodge_converse_simplyConnected_dim3` on `B(0, 2) \ closedBall 0 1 ⊂ ℝ³`.
4. **Proposition 0.2 (`thm:main2`, `main.tex:360-370`) & Non-vacuity witness**:
   `prop2_div_elliptic_montel`, `prop2_div_elliptic_montel_domain`, `witness_prop2_div_elliptic`.
-/

public section

namespace Papers.arxiv_2011_12185

open EllipticPDE Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ContinuousMap Distributions InnerProductSpace Laplacian Topology

/-! ### Section 1: Cayley Transform Contraction (`Lemma A.3` of `[D]`) -/

section CayleyContraction

/-- **Cayley transform contraction (`Lemma A.3` of `[D]`)**: on any real Hilbert space `V`, if
`A : V →L[ℝ] V` satisfies `lam * ‖v‖² ≤ ⟪A v, v⟫` for all `v` and `‖A‖ < Lam` with
`0 < lam ≤ Lam`, then `I + A` is invertible and for its inverse `B`, the Cayley transform
`(I - A) ∘ B` has operator norm at most `√(1 - 4 * lam / (1 + Lam)²) < 1`. -/
theorem cayley_contraction_lemma_a3 {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {A : V →L[ℝ] V} {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hcoerc : ∀ v : V, lam * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ)
    (hbound : ‖A‖ < Lam) :
    (∃ B : V →L[ℝ] V,
      (ContinuousLinearMap.id ℝ V + A).comp B = ContinuousLinearMap.id ℝ V ∧
      B.comp (ContinuousLinearMap.id ℝ V + A) = ContinuousLinearMap.id ℝ V) ∧
    ∀ B : V →L[ℝ] V, (ContinuousLinearMap.id ℝ V + A).comp B = ContinuousLinearMap.id ℝ V →
      ‖cayleyTransform A B‖ ≤ Real.sqrt (1 - 4 * lam / (1 + Lam) ^ 2) ∧
        Real.sqrt (1 - 4 * lam / (1 + Lam) ^ 2) < 1 :=
  norm_cayleyTransform_le hlam hlamLam hcoerc hbound

/-- Pointwise inverse field `(I + A x)⁻¹` on the coercivity/norm locus where `0 < lam ≤ Lam`,
`lam * ‖v‖² ≤ ⟪A x v, v⟫` for all `v`, and `‖A x‖ < Lam`, extended by `0` outside. -/
noncomputable def cayleyInverseField {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (lam Lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : 0 < lam ∧ lam ≤ Lam ∧
      (∀ v : EuclideanSpace ℝ (Fin n), lam * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) ∧ ‖A x‖ < Lam then
    Classical.choose (cayley_contraction_lemma_a3 h.1 h.2.1 h.2.2.1 h.2.2.2).1
  else 0

/-- Definitional unfolding of `cayleyInverseField`. -/
theorem cayleyInverseField_def {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (lam Lam : ℝ) :
    cayleyInverseField A lam Lam = fun x ↦ by
      classical
      exact if h : 0 < lam ∧ lam ≤ Lam ∧
          (∀ v : EuclideanSpace ℝ (Fin n), lam * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) ∧ ‖A x‖ < Lam then
        Classical.choose (cayley_contraction_lemma_a3 h.1 h.2.1 h.2.2.1 h.2.2.2).1
      else 0 := by rfl

/-- Pointwise specification of `cayleyInverseField` on the ellipticity locus: `cayleyInverseField`
is a two-sided inverse to `I + A x`. -/
theorem cayleyInverseField_spec {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {lam Lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hcoerc : ∀ v : EuclideanSpace ℝ (Fin n), lam * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ)
    (hbound : ‖A x‖ < Lam) :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + A x).comp
        (cayleyInverseField A lam Lam x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) ∧
    (cayleyInverseField A lam Lam x).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + A x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  classical
  rw [cayleyInverseField_def]; dsimp only; split_ifs with h'
  · exact Classical.choose_spec (cayley_contraction_lemma_a3 h'.1 h'.2.1 h'.2.2.1 h'.2.2.2).1
  · exact (h' ⟨hlam, hlamLam, hcoerc, hbound⟩).elim

/-- Pointwise Cayley Beltrami operator field `M x` on `ExteriorFormFiber n`, acting on degree-`1`
forms as `EllipticPDE.cayleyTransform (A x) (cayleyInverseField A lam Lam x)` and annihilating
degrees `≠ 1`. -/
noncomputable def cayleyBeltramiField {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (lam Lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n :=
  (vecToOneForm n).comp
    ((cayleyTransform (A x) (cayleyInverseField A lam Lam x)).comp (oneFormToVec n))

/-- Definitional unfolding of `cayleyBeltramiField`. -/
theorem cayleyBeltramiField_def {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (lam Lam : ℝ) :
    cayleyBeltramiField A lam Lam = fun x ↦
      (vecToOneForm n).comp
        ((cayleyTransform (A x) (cayleyInverseField A lam Lam x)).comp (oneFormToVec n)) := by rfl

/-- Pointwise application formula for `cayleyBeltramiField`. -/
@[simp, grind =]
theorem cayleyBeltramiField_apply {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (lam Lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cayleyBeltramiField A lam Lam x =
      (vecToOneForm n).comp
        ((cayleyTransform (A x) (cayleyInverseField A lam Lam x)).comp (oneFormToVec n)) := by rfl

private lemma norm_vecToOneForm_le_one (n : ℕ) : ‖vecToOneForm n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
  rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg ξ)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_vecToOneForm]

private lemma norm_oneFormToVec_le_one (n : ℕ) : ‖oneFormToVec n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun α ↦ ?_
  rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg α)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [oneFormToVec_apply]
  exact Finset.sum_le_sum_of_injOn (fun i : Fin n ↦ ({i} : Finset (Fin n)))
    (fun _ _ _ _ h ↦ Finset.singleton_injective h) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ sq_nonneg _)

/-- **Uniform Beltrami ellipticity of the Cayley transform (`Lemma A.3` on `Ω`)**: under
`0 < lam ≤ Lam` and almost-everywhere coercivity `lam * ‖v‖² ≤ ⟪A x v, v⟫` and `‖A x‖ < Lam`
on `Ω`, the Beltrami field `cayleyBeltramiField A lam Lam` satisfies
`IsUniformlyEllipticBeltramiCoeff Ω (cayleyBeltramiField A lam Lam) √(1 - 4 * lam / (1 + Lam)²)`,
together with the almost-everywhere inverse and Cayley-factorization identities. -/
theorem cayleyBeltramiField_isUniformlyElliptic {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hA_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (∀ v : EuclideanSpace ℝ (Fin n), lam * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) ∧ ‖A x‖ < Lam) :
    IsUniformlyEllipticBeltramiCoeff Ω (cayleyBeltramiField A lam Lam)
        (Real.sqrt (1 - 4 * lam / (1 + Lam) ^ 2)) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + A x).comp
            (cayleyInverseField A lam Lam x) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) ∧
        (cayleyInverseField A lam Lam x).comp
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + A x) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        cayleyBeltramiField A lam Lam x =
          (vecToOneForm n).comp
            ((cayleyTransform (A x) (cayleyInverseField A lam Lam x)).comp
              (oneFormToVec n))) := by
  have h1 : Real.sqrt (1 - 4 * lam / (1 + Lam) ^ 2) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    linarith [div_pos (by positivity : 0 < 4 * lam) (sq_pos_of_pos (by linarith : 0 < 1 + Lam))]
  have hB := hA_ae.mono fun _ ⟨hc, hb⟩ ↦ cayleyInverseField_spec hlam hlamLam hc hb
  have hM_norm : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖cayleyBeltramiField A lam Lam x‖ ≤ Real.sqrt (1 - 4 * lam / (1 + Lam) ^ 2) := by
    filter_upwards [hA_ae, hB] with x ⟨hc, hb⟩ ⟨hBx1, _⟩
    have hbd := ((cayley_contraction_lemma_a3 hlam hlamLam hc hb).2 _ hBx1).1
    rw [cayleyBeltramiField_apply]
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (norm_vecToOneForm_le_one n)
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hbd (norm_oneFormToVec_le_one n) (norm_nonneg _) (Real.sqrt_nonneg _)))
        (norm_nonneg _) zero_le_one)).trans_eq (by ring)
  exact ⟨isUniformlyEllipticBeltramiCoeff_iff.mpr ⟨Real.sqrt_nonneg _, h1, hM_norm⟩, hB,
    Filter.Eventually.of_forall fun _ ↦ rfl⟩

end CayleyContraction

/-! ### Section 2: Algebraic Hodge Equivalence (`Theorem 6.2` of `[D]`) -/

section HodgeEquivalence

/-- **Algebraic Hodge equivalence (`Theorem 6.2` of `[D]`, `main.tex:382-386`)**: for a degree-`0`
Sobolev form `u` and a closed degree-`2` Sobolev form `v` on `U`, `F = u + v` satisfies the
Dirac--Beltrami equation `𝓓⁻ F = M 𝓓⁺ F` (with `M = cayleyBeltramiField A lam Lam`) if and
only if `A(d u) = δ v` almost everywhere on `U`. -/
theorem hodge_equivalence_zeroTwoForm {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}
    {u v : ExteriorFormH1 U} (hu : IsConcentratedInDegree 0 u) (hv : IsConcentratedInDegree 2 v)
    (hdv : exteriorDerivFormL v = 0)
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hA_ae : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))),
      (∀ w : EuclideanSpace ℝ (Fin n), lam * ‖w‖ ^ 2 ≤ ⟪A x w, w⟫_ℝ) ∧ ‖A x‖ < Lam) :
    IsDiracBeltramiSol U (cayleyBeltramiField A lam Lam) (u + v) ↔
      ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))),
        A x (oneFormToVec n (exteriorFormL2ToFun (exteriorDerivFormL u) x)) =
          oneFormToVec n (exteriorFormL2ToFun (codifferentialFormL v) x) := by
  obtain ⟨_, hB, hM⟩ := cayleyBeltramiField_isUniformlyElliptic U A hlam hlamLam hA_ae
  exact isDiracBeltramiSol_zeroTwoForm_iff hu hv hdv hB hM

/-- **Weak divergence-form elliptic equation from degree `0 + 2` Dirac--Beltrami (`Theorem 6.2`
of `[D]`)**: if `u₀ ∈ W¹'²(U)` and a closed `2`-form `v ∈ H¹(U; ⋀)` satisfy
`𝓓⁻(u₀ + v) = M 𝓓⁺(u₀ + v)` with `M = cayleyBeltramiField A lam Lam`, then `u₀` is a weak
solution of `-div(A ∇u₀) = 0` on `U`. -/
theorem weakDivElliptic_of_diracBeltrami_zeroTwoForm {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    {u₀ : TauCeti.W1p volume U 2} {v : ExteriorFormH1 U} (hv : IsConcentratedInDegree 2 v)
    (hdv : exteriorDerivFormL v = 0)
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hA_ae : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))),
      (∀ w : EuclideanSpace ℝ (Fin n), lam * ‖w‖ ^ 2 ≤ ⟪A x w, w⟫_ℝ) ∧ ‖A x‖ < Lam)
    (hsol : IsDiracBeltramiSol U (cayleyBeltramiField A lam Lam) (zeroFormOfW1p u₀ + v)) :
    IsWeakDivEllipticSol U A u₀ := by
  obtain ⟨_, hB, hM⟩ := cayleyBeltramiField_isUniformlyElliptic U A hlam hlamLam hA_ae
  rw [isWeakDivEllipticSol_iff]
  exact fun φ ↦ weakDivElliptic_of_isDiracBeltramiSol_zeroTwoForm hv hdv hB hM hsol φ

end HodgeEquivalence

/-! ### Section 3: Erratum Counterexample to the Hodge Converse on Simply Connected Domains -/

section CounterexampleHodgeConverse

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def ceUSet : Set R3 := ball 0 2 \ closedBall 0 1
private lemma ceUSet_isOpen : IsOpen ceUSet := isOpen_ball.sdiff isClosed_closedBall
private noncomputable def ceU : Opens R3 := ⟨ceUSet, ceUSet_isOpen⟩

private lemma mem_ceUSet_iff_norm {x : R3} : x ∈ ceUSet ↔ ‖x‖ ∈ Set.Ioo (1 : ℝ) 2 := by
  simp only [ceUSet, Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le,
    Set.mem_Ioo, and_comm]

private lemma ceToSphere_mem {x : ceUSet} : ‖(x : R3)‖⁻¹ • (x : R3) ∈ sphere (0 : R3) 1 := by
  have hnx : 0 < ‖(x : R3)‖ := lt_trans zero_lt_one (mem_ceUSet_iff_norm.mp x.2).1
  rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx),
    inv_mul_cancel₀ hnx.ne']

private lemma ceFromSphere_mem {y : sphere (0 : R3) 1} : (3 / 2 : ℝ) • (y : R3) ∈ ceUSet := by
  have hy : ‖(y : R3)‖ = 1 := by rw [← dist_zero_right]; exact mem_sphere.mp y.2
  rw [mem_ceUSet_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hy]; norm_num

private lemma ceUSet_homotopy_mem {t : unitInterval} {x : ceUSet} :
    ((1 - (t : ℝ)) + (t : ℝ) * (3 / (2 * ‖(x : R3)‖))) • (x : R3) ∈ ceUSet := by
  obtain ⟨hx1, hx2⟩ := mem_ceUSet_iff_norm.mp x.2
  have hnx : 0 < ‖(x : R3)‖ := lt_trans zero_lt_one hx1
  rw [mem_ceUSet_iff_norm]
  by_cases ht : (t : ℝ) = 0
  · rw [ht]; norm_num; exact ⟨hx1, hx2⟩
  · have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have hc : 0 < (1 - (t : ℝ)) + (t : ℝ) * (3 / (2 * ‖(x : R3)‖)) := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      show ((1 - (t : ℝ)) + (t : ℝ) * (3 / (2 * ‖(x : R3)‖))) * ‖(x : R3)‖ =
        (1 - (t : ℝ)) * ‖(x : R3)‖ + (t : ℝ) * (3 / 2) by field_simp [hnx.ne']]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hx1.le ht1],
      by nlinarith [mul_le_mul_of_nonneg_left hx2.le ht1]⟩

private noncomputable def ceToSphereMap : C(ceUSet, sphere (0 : R3) 1) where
  toFun x := ⟨‖(x : R3)‖⁻¹ • (x : R3), ceToSphere_mem⟩
  continuous_toFun := Continuous.subtype_mk
    (Continuous.smul ((continuous_norm.comp continuous_subtype_val).inv₀
      fun x ↦ (lt_trans zero_lt_one (mem_ceUSet_iff_norm.mp x.2).1).ne') continuous_subtype_val)
    fun _ ↦ ceToSphere_mem

private noncomputable def ceFromSphereMap : C(sphere (0 : R3) 1, ceUSet) where
  toFun y := ⟨(3 / 2 : ℝ) • (y : R3), ceFromSphere_mem⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) fun _ ↦ ceFromSphere_mem

private lemma ceUSet_simplyConnected : SimplyConnectedSpace ceUSet := by
  have heq_right : ceToSphereMap.comp ceFromSphereMap = ContinuousMap.id (sphere (0 : R3) 1) := by
    ext y i
    have hy : ‖(y : R3)‖ = 1 := by rw [← dist_zero_right]; exact mem_sphere.mp y.2
    simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, ceToSphereMap, ceFromSphereMap,
      ContinuousMap.coe_mk]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hy, mul_one, smul_smul,
      inv_mul_cancel₀ (by norm_num), one_smul]
  have hcont_H : Continuous (fun p : unitInterval × ceUSet ↦
      ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * (3 / (2 * ‖(p.2 : R3)‖))) • (p.2 : R3)) := by
    fun_prop (disch := intro p; obtain ⟨hx1, _⟩ := mem_ceUSet_iff_norm.mp p.2.2; linarith)
  let H : ContinuousMap.Homotopy (ContinuousMap.id ceUSet)
      (ceFromSphereMap.comp ceToSphereMap) :=
    { toFun := fun p ↦ ⟨((1 - (p.1 : ℝ)) + (p.1 : ℝ) * (3 / (2 * ‖(p.2 : R3)‖))) •
        (p.2 : R3), ceUSet_homotopy_mem⟩
      continuous_toFun := Continuous.subtype_mk hcont_H fun _ ↦ ceUSet_homotopy_mem
      map_zero_left := fun x ↦ Subtype.ext (by simp [ContinuousMap.id_apply])
      map_one_left := fun x ↦ Subtype.ext <| by
        change ((1 - (1 : ℝ)) + (1 : ℝ) * (3 / (2 * ‖(x : R3)‖))) • (x : R3) =
          (3 / 2 : ℝ) • (‖(x : R3)‖⁻¹ • (x : R3))
        rw [smul_smul]; congr 1; ring }
  let e : ceUSet ≃ₕ sphere (0 : R3) 1 :=
    { toFun := ceToSphereMap, invFun := ceFromSphereMap, left_inv := ⟨H.symm⟩,
      right_inv := heq_right ▸ ContinuousMap.Homotopic.refl _ }
  have _ : SimplyConnectedSpace (sphere (0 : R3) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  exact e.simplyConnectedSpace

private lemma ceU_exists_w1p_invNorm :
    ∃ u₀ : TauCeti.W1p volume ceU 2,
      (TauCeti.W1p.value u₀ : R3 → ℝ) =ᵐ[volume.restrict ceUSet] (fun x ↦ ‖x‖⁻¹) ∧
      TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict ceUSet]
        (fun x ↦ gradient (fun y : R3 ↦ ‖y‖⁻¹) x) := by
  refine TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    isClosed_singleton.isOpen_compl
    (fun x hx ↦ ((contDiffAt_norm ℝ (Set.mem_compl_singleton_iff.mp hx)).inv
      (norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp hx))).contDiffWithinAt)
    (TauCeti.PDE.isSmoothBoundedDomain_ball_diff_closedBall (0 : R3) zero_lt_one
      one_lt_two).isCompact_closure
    subset_closure ?_
  change closure ceUSet ⊆ ({0}ᶜ : Set R3)
  rw [ceUSet, TauCeti.PDE.closure_ball_diff_closedBall 0 zero_lt_one one_lt_two]
  intro x hx hx0; subst hx0
  simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_self, not_lt] at hx; linarith [hx.2]

private lemma ce_laplacian_testFunction_eq_zero_of_notMem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {U : Opens E} (φ : 𝓓(U, ℝ))
    {x : E} (hx : x ∉ (U : Set E)) : Δ (φ : E → ℝ) x = 0 := by
  have hS : IsOpen (tsupport (φ : E → ℝ))ᶜ := isClosed_closure.isOpen_compl
  have hfd : fderiv ℝ (φ : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : E →L[ℝ] ℝ) := by
    filter_upwards [hS.mem_nhds fun h ↦ hx (φ.tsupport_subset h)] with y hy
    rw [(Filter.eventuallyEq_of_mem (hS.mem_nhds hy) fun _ hz ↦
      image_eq_zero_of_notMem_tsupport hz).fderiv_eq, fderiv_const_apply]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (φ : E → ℝ) (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [iteratedFDeriv_two_apply, hfd.fderiv_eq, fderiv_const_apply]; simp

private lemma ceU_invNorm_harmonicOnNhd : HarmonicOnNhd (fun x : R3 ↦ ‖x‖⁻¹) ceUSet := by
  intro x hx
  have hx0 : x ≠ 0 := fun h0 ↦ by
    have h := mem_ceUSet_iff_norm.mp hx; rw [h0, norm_zero] at h; linarith [h.1]
  have hfn : (fun y : R3 ↦ ‖y‖⁻¹) = fun y ↦ ‖y‖ ^ (2 - Module.finrank ℝ R3 : ℝ) := by
    ext y; rw [finrank_euclideanSpace_fin]; norm_num; exact (Real.rpow_neg_one ‖y‖).symm
  rw [hfn]; exact TauCeti.harmonicAt_norm_rpow_two_sub_finrank hx0

private lemma ceU_w1p_invNorm_isWeakDivEllipticSol (u₀ : TauCeti.W1p volume ceU 2)
    (hu₀ : (TauCeti.W1p.value u₀ : R3 → ℝ) =ᵐ[volume.restrict ceUSet] (fun x ↦ ‖x‖⁻¹)) :
    IsWeakDivEllipticSol ceU (fun _ ↦ ContinuousLinearMap.id ℝ R3) u₀ := by
  rw [isWeakDivEllipticSol_iff]; intro φ
  have hL : ∫ x in ceUSet,
        ⟪ContinuousLinearMap.id ℝ R3 (TauCeti.W1p.gradient u₀ x), gradient (φ : R3 → ℝ) x⟫_ℝ =
      ∫ x, ⟪gradient (φ : R3 → ℝ) x, TauCeti.W1p.gradient u₀ x⟫_ℝ := by
    simp_rw [ContinuousLinearMap.id_apply, real_inner_comm]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h), inner_zero_right]
  have hibp := (TauCeti.W1p.hasWeakFDerivOn u₀).integral_laplacian_smul_eq_neg_integral_inner
    (μ := volume) φ
  have hΔ_eq : ∫ x, Δ (φ : R3 → ℝ) x • TauCeti.W1p.value u₀ x =
      ∫ x, Δ (φ : R3 → ℝ) x • (‖x‖⁻¹ : ℝ) := integral_congr_ae <| by
    filter_upwards [(ae_restrict_iff' ceUSet_isOpen.measurableSet).mp hu₀] with x hx
    by_cases h : x ∈ ceUSet
    · rw [hx h]
    · simp [ce_laplacian_testFunction_eq_zero_of_notMem φ h]
  rw [hΔ_eq, ceU_invNorm_harmonicOnNhd.integral_laplacian_smul_eq_zero (μ := volume) φ] at hibp
  change ∫ x in ceUSet, _ = 0; linarith [hL]

private lemma ceU_bump_one_of_norm_lt {χ : ContDiffBump (0 : ℝ)} (hrIn : χ.rIn = 4 / 3)
    {y : R3} (hy : ‖y‖ < 4 / 3) : χ ‖y‖ = 1 :=
  χ.one_of_mem_closedBall (mem_closedBall.mpr
    (by rw [dist_zero_right, norm_norm, hrIn]; exact hy.le))

private lemma ceU_deriv_bump_outer_zero (χ : ContDiffBump (0 : ℝ))
    (hrIn : χ.rIn = 4 / 3) (hrOut : χ.rOut = 5 / 3) :
    ∀ x : R3, x ∉ (closedBall (0 : R3) (5 / 3) \ ball 0 (4 / 3)) →
      gradient (fun y : R3 ↦ χ ‖y‖) x = 0 := by
  intro x hx
  simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_and, not_not] at hx
  have hloc : ∃ c : ℝ, (fun y : R3 ↦ χ ‖y‖) =ᶠ[𝓝 x] fun _ ↦ c := by
    by_cases h53 : ‖x‖ ≤ 5 / 3
    · refine ⟨1, ?_⟩
      filter_upwards [isOpen_ball.mem_nhds
        (mem_ball.mpr (by rw [dist_zero_right]; exact hx h53))] with y hy
      exact ceU_bump_one_of_norm_lt hrIn (by simpa [mem_ball, dist_zero_right] using hy)
    · refine ⟨0, ?_⟩
      have hU : IsOpen (closedBall (0 : R3) (5 / 3))ᶜ := isClosed_closedBall.isOpen_compl
      filter_upwards [hU.mem_nhds (by simpa [mem_closedBall] using h53)] with y hy
      rw [Set.mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy
      exact χ.zero_of_le_dist (by rw [dist_zero_right, norm_norm, hrOut]; exact hy.le)
  obtain ⟨c, hc⟩ := hloc
  rw [gradient, hc.fderiv_eq, fderiv_const_apply, map_zero]

private lemma ceU_bump_contDiff (χ : ContDiffBump (0 : ℝ)) (hrIn : χ.rIn = 4 / 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 ↦ χ ‖x‖) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx0 : x = 0
  · subst hx0
    have heq : (fun y : R3 ↦ χ ‖y‖) =ᶠ[𝓝 (0 : R3)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds
        (mem_ball_self (by norm_num : (0 : ℝ) < 4 / 3))] with y hy
      exact ceU_bump_one_of_norm_lt hrIn (by simpa [mem_ball, dist_zero_right] using hy)
    exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq heq
  · exact χ.contDiffAt.comp x (contDiffAt_norm ℝ hx0)

private noncomputable def ceRadialGradTestForm (χ : ContDiffBump (0 : ℝ))
    (hrIn : χ.rIn = 4 / 3) (hrOut : χ.rOut = 5 / 3) : 𝓓(ceU, ExteriorFormFiber 3) :=
  let ψ : R3 → ℝ := fun x ↦ χ ‖x‖
  let K : Set R3 := closedBall (0 : R3) (5 / 3) \ ball 0 (4 / 3)
  have hK_closed : IsClosed K := isClosed_closedBall.sdiff isOpen_ball
  have hK_sub : K ⊆ ceUSet := fun x hx ↦ by
    simp only [K, Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt] at hx
    rw [mem_ceUSet_iff_norm]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hsupp : Function.support (fun x ↦ vecToOneForm 3 (gradient ψ x)) ⊆ K := fun x hx ↦
    by_contra fun hxK ↦ hx (by
      dsimp only [ψ]; rw [ceU_deriv_bump_outer_zero χ hrIn hrOut x hxK, map_zero])
  ⟨fun x ↦ vecToOneForm 3 (gradient ψ x),
    (vecToOneForm 3).contDiff.comp ((ceU_bump_contDiff χ hrIn).gradient_right (by simp)),
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : R3) (5 / 3)).of_isClosed_subset hK_closed Set.sdiff_subset)
      hsupp,
    (closure_minimal hsupp hK_closed).trans hK_sub⟩

private lemma ceRadialGradTestForm_closed_symm {ψ : R3 → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : R3) (i j : Fin 3) :
    lineDeriv ℝ (fun y ↦ gradient ψ y j) x (EuclideanSpace.single i (1 : ℝ)) =
      lineDeriv ℝ (fun y ↦ gradient ψ y i) x (EuclideanSpace.single j (1 : ℝ)) := by
  have hg_cd : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
  have hg_at (k : Fin 3) (y : R3) :
      gradient ψ y k = fderiv ℝ ψ y (EuclideanSpace.single k (1 : ℝ)) := by
    rw [← toDual_gradient, toDual_apply_apply, EuclideanSpace.inner_single_right]; simp
  simp_rw [hg_at]
  have hfd (k : Fin 3) : HasFDerivAt (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single k (1 : ℝ)))
      ((fderiv ℝ (fderiv ℝ ψ) x).flip (EuclideanSpace.single k (1 : ℝ))) x := by
    simpa using (hg_cd.differentiable one_ne_zero x).hasFDerivAt.clm_apply (hasFDerivAt_const _ _)
  rw [(hfd j).differentiableAt.lineDeriv_eq_fderiv, (hfd i).differentiableAt.lineDeriv_eq_fderiv,
    (hfd j).fderiv, (hfd i).fderiv, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.flip_apply]
  exact (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private lemma ceRadialGradTestForm_closed_card2 (χ : ContDiffBump (0 : ℝ))
    (hrIn : χ.rIn = 4 / 3) (hrOut : χ.rOut = 5 / 3) (x : R3) {i j : Fin 3} (hij : i < j) :
    smoothExteriorDeriv (ceRadialGradTestForm χ hrIn hrOut) x {i, j} = 0 := by
  let ψ : R3 → ℝ := fun x ↦ χ ‖x‖
  have he1 : ({i, j} : Finset (Fin 3)).erase i = {j} :=
    Finset.erase_insert (Finset.notMem_singleton.mpr hij.ne)
  have he2 : ({i, j} : Finset (Fin 3)).erase j = {i} :=
    Finset.pair_comm i j ▸ Finset.erase_insert (Finset.notMem_singleton.mpr hij.ne.symm)
  have hfun (k : Fin 3) : (fun y ↦ ceRadialGradTestForm χ hrIn hrOut y {k}) =
      fun y ↦ gradient ψ y k := funext fun y ↦ vecToOneForm_apply_singleton 3 (gradient ψ y) k
  have hf1 : ({i, j} : Finset (Fin 3)).filter (· < i) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k hk ↦ (Finset.mem_insert.mp hk).elim
      (fun h ↦ h ▸ lt_irrefl i) fun h ↦ not_lt.mpr ((Finset.mem_singleton.mp h) ▸ hij.le)
  have hf2 : ({i, j} : Finset (Fin 3)).filter (· < j) = {i} := Finset.ext fun k ↦ by
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hlt⟩ ↦ h.resolve_right fun hkj ↦ lt_irrefl j (hkj ▸ hlt),
      fun h ↦ ⟨Or.inl h, h ▸ hij⟩⟩
  rw [smoothExteriorDeriv_apply, Finset.sum_pair hij.ne, he1, he2, hfun j, hfun i,
    ceRadialGradTestForm_closed_symm (ceU_bump_contDiff χ hrIn) x i j,
    TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hf1,
    TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hf2]
  dsimp only [ψ]
  simp only [Finset.card_empty, pow_zero, Finset.card_singleton, pow_one, Units.val_one,
    Units.val_neg, Int.cast_one, Int.cast_neg]; ring

private lemma ceRadialGradTestForm_closed (χ : ContDiffBump (0 : ℝ))
    (hrIn : χ.rIn = 4 / 3) (hrOut : χ.rOut = 5 / 3) :
    smoothExteriorDeriv (ceRadialGradTestForm χ hrIn hrOut) = 0 := by
  ext x t; rw [FunLike.coe_zero, Pi.zero_apply, PiLp.zero_apply]
  by_cases ht : t.card = 2
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp ht
    rcases lt_or_gt_of_ne hij with h | h
    · exact ceRadialGradTestForm_closed_card2 χ hrIn hrOut x h
    · rw [Finset.pair_comm]; exact ceRadialGradTestForm_closed_card2 χ hrIn hrOut x h
  · rw [smoothExteriorDeriv_apply]; refine Finset.sum_eq_zero fun i hit ↦ ?_
    have hcard : (t.erase i).card ≠ 1 := by
      have := Finset.card_erase_of_mem hit; have := Finset.card_pos.mpr ⟨i, hit⟩; omega
    have hzero : (fun y ↦ ceRadialGradTestForm χ hrIn hrOut y (t.erase i)) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ vecToOneForm_apply_of_card_ne_one 3 (gradient (fun z ↦ χ ‖z‖) y) hcard
    rw [hzero, ((hasFDerivAt_const (0 : ℝ) x).hasLineDerivAt _).lineDeriv, zero_apply, mul_zero]

private lemma ceU_integral_pm_test_integrable (G : ExteriorFormL2 ceU)
    (η : 𝓓(ceU, ExteriorFormFiber 3)) :
    Integrable (fun x ↦ ⟪exteriorFormL2ToFun G x, η x⟫_ℝ) (volume.restrict (ceU : Set R3)) := by
  have hfun : (fun x ↦ ⟪exteriorFormL2ToFun G x, η x⟫_ℝ) = fun x ↦
      ∑ s : Finset (Fin 3), (G s : R3 → ℝ) x * η x s := funext fun x ↦ by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [exteriorFormL2ToFun_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hfun]; refine integrable_finsetSum Finset.univ fun s _ ↦ ?_
  let ηs : 𝓓(ceU, ℝ) := TestFunction.postcompCLM (n := ⊤)
    (PiLp.proj 2 (fun _ : Finset (Fin 3) ↦ ℝ) s : ExteriorFormFiber 3 →L[ℝ] ℝ) η
  rw [show (fun x ↦ (G s : R3 → ℝ) x * η x s) = fun x ↦ (G s : R3 → ℝ) x * ηs x from
    funext fun x ↦ by simp [ηs, TestFunction.postcompCLM_apply]]
  exact (Lp.memLp (G s)).integrable_mul (TauCeti.memLp_testFunction 2 ηs)

private lemma ceU_codiff_eq_half_pm_ae (v : ExteriorFormH1 ceU) :
    ∀ᵐ x ∂volume.restrict (ceU : Set R3),
      exteriorFormL2ToFun (codifferentialFormL v) x =
        (1 / 2 : ℝ) • (exteriorFormL2ToFun (hodgeDiracPlusL v) x -
          exteriorFormL2ToFun (hodgeDiracMinusL v) x) := by
  have hcodiff : codifferentialFormL v = (1 / 2 : ℝ) • (hodgeDiracPlusL v - hodgeDiracMinusL v) :=
    by rw [hodgeDiracPlusL_apply, hodgeDiracMinusL_apply]; module
  filter_upwards [Filter.eventually_all.mpr fun s ↦ Lp.coeFn_sub (hodgeDiracPlusL v s)
    (hodgeDiracMinusL v s), Filter.eventually_all.mpr fun s ↦
    Lp.coeFn_smul (1 / 2 : ℝ) (hodgeDiracPlusL v s - hodgeDiracMinusL v s)] with x hs hm
  refine PiLp.ext fun s ↦ ?_
  have hcs : codifferentialFormL v s =
      (1 / 2 : ℝ) • (hodgeDiracPlusL v s - hodgeDiracMinusL v s) := by
    rw [hcodiff, PiLp.smul_apply, PiLp.sub_apply]
  simp only [exteriorFormL2ToFun_apply, hcs, hm s, Pi.smul_apply, hs s, Pi.sub_apply,
    PiLp.smul_apply, PiLp.sub_apply]

private lemma ceU_integral_codiff_radialTest_eq_zero (v : ExteriorFormH1 ceU)
    (χ : ContDiffBump (0 : ℝ)) (hrIn : χ.rIn = 4 / 3) (hrOut : χ.rOut = 5 / 3) :
    ∫ x in (ceU : Set R3), ⟪exteriorFormL2ToFun (codifferentialFormL v) x,
      ceRadialGradTestForm χ hrIn hrOut x⟫_ℝ = 0 := by
  let η := ceRadialGradTestForm χ hrIn hrOut
  have h1 := integral_inner_hodgeDiracPlusL_eq_neg v η
  have h2 := integral_inner_hodgeDiracMinusL_eq v η
  have hη : smoothExteriorDeriv η = 0 := ceRadialGradTestForm_closed χ hrIn hrOut
  rw [show smoothHodgeDiracPlus η = smoothCodifferential η by
    rw [smoothHodgeDiracPlus_apply, hη, zero_add]] at h1
  rw [show smoothHodgeDiracMinus η = -smoothCodifferential η by
    rw [smoothHodgeDiracMinus_apply, hη, zero_sub]] at h2
  have hae : (fun x ↦ ⟪exteriorFormL2ToFun (codifferentialFormL v) x, η x⟫_ℝ) =ᵐ[
        volume.restrict (ceU : Set R3)] fun x ↦ (1 / 2 : ℝ) *
      (⟪exteriorFormL2ToFun (hodgeDiracPlusL v) x, η x⟫_ℝ -
        ⟪exteriorFormL2ToFun (hodgeDiracMinusL v) x, η x⟫_ℝ) := (ceU_codiff_eq_half_pm_ae v).mono
    fun x hx ↦ by simp only [hx, real_inner_smul_left, inner_sub_left]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_sub (ceU_integral_pm_test_integrable _ η) (ceU_integral_pm_test_integrable _ η),
    h1, h2]
  simp_rw [FunLike.coe_neg, Pi.neg_apply, inner_neg_right, integral_neg]; ring

private lemma ceU_codifferential_deg1_ae (v : ExteriorFormH1 ceU)
    (hv : IsConcentratedInDegree 2 v) :
    ∀ᵐ x ∂volume.restrict ceUSet,
      vecToOneForm 3 (oneFormToVec 3 (exteriorFormL2ToFun (codifferentialFormL v) x)) =
        exteriorFormL2ToFun (codifferentialFormL v) x := by
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict ceUSet)] with x hx
  refine vecToOneForm_oneFormToVec_of_deg1 fun s _ ↦ ?_
  rw [exteriorFormL2ToFun_apply]
  have hcomp : codifferentialFormL v s = 0 := by
    rw [codifferentialFormL_apply]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    have := Finset.card_insert_of_notMem (Finset.mem_filter.mp hi).2
    rw [(isConcentratedInDegree_iff.mp hv) (insert i s) (by omega), map_zero, smul_zero]
  rw [hcomp]; exact hx

private lemma ceU_radial_point_inner (χ : ContDiffBump (0 : ℝ)) {x : R3} (hx : x ∈ ceUSet) :
    ⟪gradient (fun y : R3 ↦ ‖y‖⁻¹) x, gradient (fun y : R3 ↦ χ ‖y‖) x⟫_ℝ =
      -(deriv χ ‖x‖ / ‖x‖ ^ 2) := by
  have hnx : 0 < ‖x‖ := lt_trans zero_lt_one (mem_ceUSet_iff_norm.mp hx).1
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp hnx.ne'
  have hdual (c : ℝ) : c • innerSL ℝ x = toDual ℝ R3 (c • x) := by ext v; simp
  have hgu : HasGradientAt (fun y : R3 ↦ ‖y‖⁻¹) (-(‖x‖ ^ (-3 : ℝ)) • x) x := by
    have hu_eq : (fun y : R3 ↦ ‖y‖⁻¹) = fun y ↦ ‖y‖ ^ (-1 : ℝ) :=
      funext fun y ↦ (Real.rpow_neg_one ‖y‖).symm
    have hlin : (-1 * ‖x‖ ^ ((-1 : ℝ) - 2)) • innerSL ℝ x =
        toDual ℝ R3 (-(‖x‖ ^ (-3 : ℝ)) • x) := by rw [hdual]; norm_num
    exact hasGradientAt_iff_hasFDerivAt.mpr
      (hu_eq ▸ hlin ▸ TauCeti.hasFDerivAt_norm_rpow_of_ne (E := R3) (-1) hx0)
  have hgψ : HasGradientAt (fun y : R3 ↦ χ ‖y‖) ((deriv χ ‖x‖ * ‖x‖⁻¹) • x) x := by
    have hnorm : HasGradientAt (fun y : R3 ↦ ‖y‖) (‖x‖⁻¹ • x) x :=
      hasGradientAt_iff_hasFDerivAt.mpr
        (hdual (‖x‖⁻¹) ▸ TauCeti.hasFDerivAt_norm_of_ne (E := R3) hx0)
    have hχ : HasDerivAt χ (deriv χ ‖x‖) ‖x‖ :=
      (χ.contDiff (n := (⊤ : ℕ∞)) |>.differentiable (by simp) ‖x‖).hasDerivAt
    simpa [Function.comp_def, smul_smul] using hχ.comp_hasGradientAt hnorm
  rw [hgu.gradient, hgψ.gradient, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hnx.le, Real.rpow_natCast]
  field_simp [hnx.ne']

private lemma ceU_radial_line_integral (χ : ContDiffBump (0 : ℝ))
    (hrIn : χ.rIn = 4 / 3) (hrOut : χ.rOut = 5 / 3) :
    ∫ r in Set.Ioo (1 : ℝ) 2, -deriv χ r = 1 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  have hderiv : ∀ r ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt (fun t ↦ -χ t) (-deriv χ r) r :=
    fun r _ ↦ (χ.contDiff (n := (⊤ : ℕ∞)) |>.differentiable (by simp) r).hasDerivAt.neg
  have hint : IntervalIntegrable (fun r ↦ -deriv χ r) volume 1 2 :=
    ((χ.contDiff (n := (⊤ : ℕ∞)) |>.continuous_deriv (by simp)).neg).intervalIntegrable 1 2
  have hχ1 : χ 1 = 1 :=
    χ.one_of_mem_closedBall (by rw [hrIn, mem_closedBall, dist_zero_right]; norm_num)
  have hχ2 : χ 2 = 0 := χ.zero_of_le_dist (by rw [hrOut, dist_zero_right]; norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hχ1, hχ2]; norm_num

private lemma ceU_integral_radial_pos (χ : ContDiffBump (0 : ℝ))
    (hrIn : χ.rIn = 4 / 3) (hrOut : χ.rOut = 5 / 3) :
    0 < ∫ x in ceUSet, ⟪gradient (fun y : R3 ↦ ‖y‖⁻¹) x, gradient (fun y : R3 ↦ χ ‖y‖) x⟫_ℝ := by
  let f : ℝ → ℝ := Set.indicator (Set.Ioo (1 : ℝ) 2) (fun r ↦ -(deriv χ r / r ^ 2))
  have hind : Set.indicator ceUSet (fun x : R3 ↦
        ⟪gradient (fun y : R3 ↦ ‖y‖⁻¹) x, gradient (fun y : R3 ↦ χ ‖y‖) x⟫_ℝ) =
      fun x ↦ f ‖x‖ := funext fun x ↦ by
    by_cases hx : x ∈ ceUSet <;> dsimp only [f]
    · rw [Set.indicator_of_mem hx, ceU_radial_point_inner χ hx,
        Set.indicator_of_mem (mem_ceUSet_iff_norm.mp hx)]
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem fun h ↦ hx (mem_ceUSet_iff_norm.mpr h)]
  have hhaar := integral_fun_norm_addHaar (volume : Measure R3) f
  rw [finrank_euclideanSpace_fin] at hhaar
  simp only [Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul] at hhaar
  have hr_eq : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r = ∫ r in Set.Ioo (1 : ℝ) 2, -deriv χ r := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    congr 1; ext r; by_cases hr : r ∈ Set.Ioo (1 : ℝ) 2
    · have hr0 : r ∈ Set.Ioi (0 : ℝ) := lt_trans zero_lt_one hr.1
      simp [f, hr, hr0]; field_simp [(by linarith [hr.1] : r ≠ 0)]
    · by_cases hr0 : r ∈ Set.Ioi (0 : ℝ) <;> simp [f, hr, hr0]
  rw [← integral_indicator ceUSet_isOpen.measurableSet,
    show (∫ x, Set.indicator ceUSet (fun x ↦ ⟪gradient (fun y : R3 ↦ ‖y‖⁻¹) x,
        gradient (fun y : R3 ↦ χ ‖y‖) x⟫_ℝ) x) = 3 * (volume.real (ball (0 : R3) 1) * 1) from by
      rw [hind, hhaar, hr_eq, ceU_radial_line_integral χ hrIn hrOut], mul_one]
  exact mul_pos (by norm_num) (ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
    isBounded_ball.measure_lt_top.ne)

private lemma ceU_hodgeDiracMinusL_deg3 {u₀ : TauCeti.W1p volume ceU 2} {v : ExteriorFormH1 ceU}
    (hv : IsConcentratedInDegree 2 v) {t : Finset (Fin 3)} (ht : t.card = 3) :
    hodgeDiracMinusL (zeroFormOfW1p u₀ + v) t = exteriorDerivFormL v t := by
  have h0 : exteriorDerivFormL (zeroFormOfW1p u₀) t = 0 :=
    exteriorDerivFormL_apply (zeroFormOfW1p u₀) t ▸ Finset.sum_eq_zero fun i hit ↦ by
      have hne : t.erase i ≠ ∅ := Finset.Nonempty.ne_empty (Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hit, ht]; norm_num))
      rw [zeroFormOfW1p_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, map_zero, smul_zero]
  have h1 : codifferentialFormL (zeroFormOfW1p u₀) t = 0 :=
    codifferentialFormL_apply (zeroFormOfW1p u₀) t ▸ Finset.sum_eq_zero fun i _ ↦ by
      rw [zeroFormOfW1p_apply, ite_eq_right_iff.mpr fun h ↦ (Finset.insert_ne_empty i t h).elim,
        map_zero, smul_zero]
  have h2 : codifferentialFormL v t = 0 :=
    codifferentialFormL_apply v t ▸ Finset.sum_eq_zero fun i hi ↦ by
      have := Finset.card_insert_of_notMem (Finset.mem_filter.mp hi).2
      rw [(isConcentratedInDegree_iff.mp hv) (insert i t) (by omega), map_zero, smul_zero]
  rw [hodgeDiracMinusL_apply, map_add, map_add]
  simp only [PiLp.sub_apply, PiLp.add_apply, h0, h1, h2, zero_add, add_zero, sub_zero]

private lemma ceU_diracBeltrami_zero_implies_closed {u₀ : TauCeti.W1p volume ceU 2}
    {v : ExteriorFormH1 ceU} (hv : IsConcentratedInDegree 2 v)
    (hsol : IsDiracBeltramiSol ceU (fun _ ↦ 0) (zeroFormOfW1p u₀ + v)) :
    exteriorDerivFormL v = 0 := by
  refine PiLp.ext fun t ↦ ?_; rw [PiLp.zero_apply]
  by_cases ht : t.card = 3
  · refine Lp.ext ?_
    have hcomb := ceU_hodgeDiracMinusL_deg3 (u₀ := u₀) hv ht
    rw [isDiracBeltramiSol_iff] at hsol
    filter_upwards [hsol, Lp.coeFn_zero ℝ 2 (volume.restrict (ceU : Set R3))] with x hx hz
    have h1 : (exteriorDerivFormL v t : R3 → ℝ) x =
        exteriorFormL2ToFun (hodgeDiracMinusL (zeroFormOfW1p u₀ + v)) x t := by
      rw [exteriorFormL2ToFun_apply]
      exact congrArg (fun z : Lp ℝ 2 (volume.restrict ↑ceU) ↦ (z : R3 → ℝ) x) hcomb.symm
    rw [h1, hx, zero_apply, PiLp.zero_apply, hz, Pi.zero_apply]
  · rw [exteriorDerivFormL_apply]; refine Finset.sum_eq_zero fun i hit ↦ ?_
    have := Finset.card_erase_of_mem hit; have := Finset.card_pos.mpr ⟨i, hit⟩
    rw [(isConcentratedInDegree_iff.mp hv) (t.erase i) (by omega), map_zero, smul_zero]

private lemma ceU_du0_eq_grad (u₀ : TauCeti.W1p volume ceU 2) :
    ∀ᵐ x ∂volume.restrict ceUSet, oneFormToVec 3 (exteriorFormL2ToFun
      (exteriorDerivFormL (zeroFormOfW1p u₀)) x) = TauCeti.W1p.gradient u₀ x := by
  filter_upwards [Filter.eventually_all.mpr fun i : Fin 3 ↦
    TauCeti.PDE.w1pPartialDerivL_apply_ae (Ω := ceU) i u₀] with x hx
  ext i
  have hsign : (TauCeti.ExteriorAlgebra.basisEraseSign i ({i} : Finset (Fin 3)) : ℝ) = 1 := by
    rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
      Finset.filter_eq_empty_iff.mpr fun j hj ↦ (Finset.mem_singleton.mp hj ▸ lt_irrefl i)]; simp
  rw [oneFormToVec_apply, exteriorFormL2ToFun_apply, exteriorDerivFormL_apply,
    Finset.sum_singleton, Finset.erase_singleton, zeroFormOfW1p_apply,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hsign, one_smul, hx i,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul]

private lemma ceU_not_exists_diracBeltrami_twoForm {u₀ : TauCeti.W1p volume ceU 2}
    (hu₀_grad : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict ceUSet]
      (fun x ↦ gradient (fun y : R3 ↦ ‖y‖⁻¹) x)) :
    ¬ ∃ v : ExteriorFormH1 ceU, IsConcentratedInDegree 2 v ∧
      IsDiracBeltramiSol ceU (fun _ ↦ 0) (zeroFormOfW1p u₀ + v) := by
  rintro ⟨v, hv, hsol⟩
  have hdv : exteriorDerivFormL v = 0 := ceU_diracBeltrami_zero_implies_closed hv hsol
  have hAeq := (isDiracBeltramiSol_zeroTwoForm_iff (isConcentratedInDegree_zeroFormOfW1p u₀) hv
    hdv (Filter.Eventually.of_forall fun _ ↦ ⟨by ext1; simp; module, by ext1; simp; module⟩)
    (Filter.Eventually.of_forall fun _ ↦ by
      ext1; simp [cayleyTransform_apply] :
      ∀ᵐ _ ∂volume.restrict ceUSet,
        (0 : ExteriorFormFiber 3 →L[ℝ] ExteriorFormFiber 3) = (vecToOneForm 3).comp
          ((cayleyTransform (ContinuousLinearMap.id ℝ R3)
            ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ R3)).comp (oneFormToVec 3)))).mp hsol
  simp only [ContinuousLinearMap.id_apply] at hAeq
  let χ : ContDiffBump (0 : ℝ) := ⟨4 / 3, 5 / 3, by norm_num, by norm_num⟩
  have hint_eq : (fun x ↦ ⟪gradient (fun y : R3 ↦ ‖y‖⁻¹) x, gradient (fun y : R3 ↦ χ ‖y‖) x⟫_ℝ)
      =ᵐ[volume.restrict ceUSet] fun x ↦
        ⟪exteriorFormL2ToFun (codifferentialFormL v) x, ceRadialGradTestForm χ rfl rfl x⟫_ℝ := by
    filter_upwards [hu₀_grad, ceU_du0_eq_grad u₀, hAeq, ceU_codifferential_deg1_ae v hv] with
      x hgx hdx hax hvx
    rw [← hgx, ← hdx, hax, ← inner_vecToOneForm 3, hvx]; rfl
  exact (ceU_integral_radial_pos χ rfl rfl).ne'
    (by rw [integral_congr_ae hint_eq]; exact ceU_integral_codiff_radialTest_eq_zero v χ rfl rfl)

/-- **Erratum counterexample to the Hodge converse claim at `main.tex:382-386`**:
on the spatial domain `Ω = B(0, 3) ⊂ ℝ³` and the smooth, bounded, connected, simply connected
open annulus `U = B(0, 2) \ closedBall 0 1 ⋐ Ω`, the identity coefficient field `A = id` is
normal (`A* A = A A*`), uniformly elliptic (`IsUniformlyEllipticLinCoeff Ω A 1 2`), and has
vanishing Cayley Beltrami field `cayleyBeltramiField A 1 2 = 0`. Yet the harmonic function
`u₀(x) = ‖x‖⁻¹ ∈ W¹'²(U)` solves `-div(A ∇u₀) = 0` weakly on `U` without admitting any `2`-form
`v ∈ H¹(U; ⋀²)` satisfying `𝓓⁻(u₀ + v) = 0` (`H²(U) ≠ 0` despite `SimplyConnectedSpace U`). -/
theorem counterexample_hodge_converse_simplyConnected_dim3 :
    let ΩSet : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 3
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ΩSet, Metric.isOpen_ball⟩
    let USet : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 2 \ Metric.closedBall 0 1
    let U : Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨USet, Metric.isOpen_ball.sdiff Metric.isClosed_closedBall⟩
    let A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))
    (IsOpen ΩSet ∧ IsPreconnected ΩSet ∧ ΩSet.Nonempty) ∧
    TauCeti.PDE.IsSmoothBoundedDomain USet ∧ IsConnected USet ∧ SimplyConnectedSpace USet ∧
    closure USet ⊆ ΩSet ∧
    (∀ x, (ContinuousLinearMap.adjoint (A x)).comp (A x) =
      (A x).comp (ContinuousLinearMap.adjoint (A x))) ∧
    IsUniformlyEllipticLinCoeff Ω A 1 2 ∧ cayleyBeltramiField A 1 2 = (fun _ ↦ 0) ∧
    ∃ u₀ : TauCeti.W1p volume U 2,
      (TauCeti.W1p.value u₀ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict ↑U]
        (fun x ↦ ‖x‖⁻¹) ∧ IsWeakDivEllipticSol U A u₀ ∧
      ¬ ∃ v : ExteriorFormH1 U, IsConcentratedInDegree 2 v ∧
        IsDiracBeltramiSol U (fun _ ↦ 0) (zeroFormOfW1p u₀ + v) := by
  intro ΩSet Ω USet U A
  have _ : SimplyConnectedSpace USet := ceUSet_simplyConnected
  obtain ⟨u₀, hu₀_val, hu₀_grad⟩ := ceU_exists_w1p_invNorm
  exact ⟨⟨isOpen_ball, (convex_ball 0 3).isPreconnected, nonempty_ball.mpr (by norm_num)⟩,
    TauCeti.PDE.isSmoothBoundedDomain_ball_diff_closedBall (0 : R3) zero_lt_one one_lt_two,
    isConnected_iff_connectedSpace.mpr inferInstance, ceUSet_simplyConnected,
    (TauCeti.PDE.closure_ball_diff_closedBall 0 zero_lt_one one_lt_two).symm ▸
      Set.sdiff_subset.trans (closedBall_subset_ball (by norm_num)),
    fun _ ↦ by simp [A, ContinuousLinearMap.adjoint_id],
    isUniformlyEllipticLinCoeff_iff.mpr ⟨zero_lt_one, one_le_two,
      Filter.Eventually.of_forall fun _ ↦
        ⟨fun v ↦ by rw [ContinuousLinearMap.id_apply, one_mul, real_inner_self_eq_norm_sq],
          ContinuousLinearMap.norm_id_le.trans one_le_two⟩⟩,
    by ext x s; simp [cayleyBeltramiField_apply, cayleyTransform_apply, A],
    u₀, hu₀_val, ceU_w1p_invNorm_isWeakDivEllipticSol u₀ hu₀_val,
    ceU_not_exists_diracBeltrami_twoForm hu₀_grad⟩

end CounterexampleHodgeConverse

/-! ### Section 4: Generalized Proposition 0.2 (`thm:main2`, `main.tex:360-370`) -/

section PropositionTwo

/-- **Generalized Proposition 0.2 (`thm:main2`, `main.tex:360-370`)**:
on any open set `Ω ⊆ ℝⁿ`, let `A : ℝⁿ → (ℝⁿ →L[ℝ] ℝⁿ)` be measurable and uniformly elliptic
on `Ω` (`lam ‖v‖² ≤ ⟪A x v, v⟫` and `‖A x‖ ≤ Lam` a.e. for `0 < lam ≤ Lam`). If
`u : ℕ → ℝⁿ → ℝ` is a sequence of local `W^{1,2}_{loc}(Ω)` weak divergence solutions of
`-div(A ∇uⱼ) = 0` that is uniformly bounded in `L²(V)` on every relatively compact open `V ⋐ Ω`,
then on every relatively compact open `U ⋐ Ω` there exist a subsequence `φ` and a weak
divergence solution `u_U ∈ W^{1,2}(U)` such that every sequence of `W^{1,2}(U)` representatives
of `uⱼ` converges strongly in `W^{1,2}(U)` along `φ` to `u_U`.

Note: Unlike `main.tex:360-370`, no normality of `A`, connectedness of `Ω`, boundary smoothness of
`U`, or simple connectedness of `U` is needed. -/
theorem prop2_div_elliptic_montel {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {lam Lam : ℝ} (hA : IsUniformlyEllipticLinCoeff Ω A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ j, IsWeakDivEllipticSolLoc Ω A (u j))
    (hL2 : ∀ V : Opens (EuclideanSpace ℝ (Fin n)),
      IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))) →
      closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      ∃ B : ℝ, ∀ j (u_V : TauCeti.W1p volume V 2),
        (TauCeti.W1p.value u_V : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑V] u j →
        ‖TauCeti.W1p.value u_V‖ ≤ B)
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    (hUc : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))))
    (hUΩ : closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (φ : ℕ → ℕ) (u_U : TauCeti.W1p volume U 2),
      StrictMono φ ∧ IsWeakDivEllipticSol U A u_U ∧
        ∀ w : ℕ → TauCeti.W1p volume U 2,
          (∀ j, (TauCeti.W1p.value (w j) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑U]
            u j) →
          Tendsto (fun k ↦ w (φ k)) atTop (𝓝 u_U) :=
  exists_subseq_tendsto_of_isWeakDivEllipticSolLoc hA hAm hu hL2 hUc hUΩ

/-- **Proposition 0.2 (`thm:main2`, domain and smooth-subdomain specialization)**:
specializes `prop2_div_elliptic_montel` to a domain `ΩSet ⊆ ℝⁿ`, strict bound `‖A x‖ < Lam`
a.e. (`main.tex:367`), and a smooth bounded subdomain `USet ⋐ ΩSet`. Normality of `A` and
simple connectedness of `USet` are unnecessary and therefore omitted (see
`counterexample_hodge_converse_simplyConnected_dim3` for why the proof route via Theorem 6.2 of
`[D]` on simply connected domains fails in dimension `3`). -/
theorem prop2_div_elliptic_montel_domain {n : ℕ} {ΩSet : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen ΩSet ∧ IsPreconnected ΩSet ∧ ΩSet.Nonempty)
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hA_ae : ∀ᵐ x ∂volume.restrict ΩSet,
      (∀ v : EuclideanSpace ℝ (Fin n), lam * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) ∧ ‖A x‖ < Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict ΩSet))
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ j, IsWeakDivEllipticSolLoc ⟨ΩSet, hΩ.1⟩ A (u j))
    (hL2 : ∀ V : Opens (EuclideanSpace ℝ (Fin n)),
      IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))) →
      closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ ΩSet →
      ∃ B : ℝ, ∀ j (u_V : TauCeti.W1p volume V 2),
        (TauCeti.W1p.value u_V : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑V] u j →
        ‖TauCeti.W1p.value u_V‖ ≤ B)
    {USet : Set (EuclideanSpace ℝ (Fin n))} (hU_smooth : TauCeti.PDE.IsSmoothBoundedDomain USet)
    (hUΩ : closure USet ⊆ ΩSet) :
    ∃ (φ : ℕ → ℕ) (u_U : TauCeti.W1p volume ⟨USet, hU_smooth.isOpen⟩ 2),
      StrictMono φ ∧ IsWeakDivEllipticSol ⟨USet, hU_smooth.isOpen⟩ A u_U ∧
        ∀ w : ℕ → TauCeti.W1p volume ⟨USet, hU_smooth.isOpen⟩ 2,
          (∀ j, (TauCeti.W1p.value (w j) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict USet]
            u j) →
          Tendsto (fun k ↦ w (φ k)) atTop (𝓝 u_U) :=
  prop2_div_elliptic_montel (Ω := ⟨ΩSet, hΩ.1⟩) (U := ⟨USet, hU_smooth.isOpen⟩)
    (isUniformlyEllipticLinCoeff_iff.mpr
      ⟨hlam, hlamLam, hA_ae.mono fun _ hx ↦ ⟨hx.1, hx.2.le⟩⟩)
    hAm hu hL2 hU_smooth.isCompact_closure hUΩ

end PropositionTwo

/-! ### Section 5: Non-Vacuity Witness for Proposition 0.2 -/

section Witness

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def witnessLinOp : R2 →L[ℝ] R2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ if i = 0 then 2 * v 0 - v 1 else v 0 + 2 * v 1
      map_add' := fun _ _ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring }

private noncomputable def witnessLinOpAdj : R2 →L[ℝ] R2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ if i = 0 then 2 * v 0 + v 1 else -v 0 + 2 * v 1
      map_add' := fun _ _ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring }

private lemma witnessLinOpAdj_eq :
    ContinuousLinearMap.adjoint witnessLinOp = witnessLinOpAdj := by
  symm; refine (ContinuousLinearMap.eq_adjoint_iff witnessLinOpAdj witnessLinOp).mpr fun v w ↦ ?_
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [witnessLinOp, witnessLinOpAdj, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial]; norm_num; ring

private lemma witnessLinOp_normal :
    (ContinuousLinearMap.adjoint witnessLinOp).comp witnessLinOp =
      (5 : ℝ) • ContinuousLinearMap.id ℝ R2 ∧
    witnessLinOp.comp (ContinuousLinearMap.adjoint witnessLinOp) =
      (5 : ℝ) • ContinuousLinearMap.id ℝ R2 := by
  rw [witnessLinOpAdj_eq]; constructor <;> ext v i <;> fin_cases i <;>
    simp [witnessLinOp, witnessLinOpAdj] <;> ring

private lemma witnessLinOp_elliptic (v : R2) :
    (2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪witnessLinOp v, v⟫_ℝ ∧ ‖witnessLinOp v‖ ≤ Real.sqrt 5 * ‖v‖ := by
  have hinner : ⟪witnessLinOp v, v⟫_ℝ = 2 * ‖v‖ ^ 2 := by
    rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [witnessLinOp, RCLike.inner_apply, conj_trivial]; ring
  have hnorm_sq : ‖witnessLinOp v‖ ^ 2 = 5 * ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [witnessLinOp]; ring
  exact ⟨hinner.ge, le_of_sq_le_sq
    (by rw [mul_pow, Real.sq_sqrt (by norm_num), hnorm_sq])
    (mul_nonneg (Real.sqrt_nonneg 5) (norm_nonneg v))⟩

private lemma witness_u_sol (j : ℕ) (ΩSet : Set R2) (hΩ : IsOpen ΩSet) :
    IsWeakDivEllipticSolLoc ⟨ΩSet, hΩ⟩ (fun _ ↦ witnessLinOp)
      (fun x ↦ ((j : ℝ) + 1)⁻¹ * x 0) := by
  rw [isWeakDivEllipticSolLoc_iff]; intro V _ hVc
  let g : R2 →L[ℝ] ℝ := ((j : ℝ) + 1)⁻¹ • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : R2 →L[ℝ] ℝ)
  obtain ⟨u_V, hu_val, hu_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := V)
      (p := 2) (hVc.isBounded.subset subset_closure) g
  refine ⟨u_V, hu_val.mono fun x hx ↦ by simpa [g, smul_eq_mul] using hx, ?_⟩
  rw [isWeakDivEllipticSol_iff]; intro φ
  let w₀ : R2 := (toDual ℝ R2).symm g
  have hcongr : ∫ x in (V : Set R2), ⟪witnessLinOp (TauCeti.W1p.gradient u_V x),
        gradient (φ : R2 → ℝ) x⟫_ℝ = ∫ x, fderiv ℝ (φ : R2 → ℝ) x (witnessLinOp w₀) :=
    (integral_congr_ae
      (hu_grad.mono fun x hx ↦ by rw [hx, real_inner_comm, inner_gradient_left])).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (φ.tsupport_subset h), zero_apply])
  exact hcongr ▸ TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (witnessLinOp w₀)

private lemma witness_L2_bound (V : Opens R2) (hVΩ : closure (V : Set R2) ⊆ ball 0 2) :
    ∃ B : ℝ, ∀ (j : ℕ) (u_V : TauCeti.W1p volume V 2),
      (TauCeti.W1p.value u_V : R2 → ℝ) =ᵐ[volume.restrict ↑V] (fun x ↦ ((j : ℝ) + 1)⁻¹ * x 0) →
      ‖TauCeti.W1p.value u_V‖ ≤ B := by
  refine ⟨2 * Real.sqrt (volume.real (ball (0 : R2) 2)),
    fun j u_V hu_V ↦ le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))⟩
  rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq u_V, mul_pow,
    Real.sq_sqrt measureReal_nonneg]
  have hsq_le : (fun x ↦ TauCeti.W1p.value u_V x ^ 2) ≤ᵐ[volume.restrict ↑V] fun _ ↦ (4 : ℝ) := by
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet, hu_V] with x hxV hx_val
    have hxΩ : ‖x‖ < 2 := by simpa [mem_ball, dist_zero_right] using hVΩ (subset_closure hxV)
    have hx0 : |x 0| ≤ 2 := (PiLp.norm_apply_le x 0).trans hxΩ.le
    have hj : |((j : ℝ) + 1)⁻¹| ≤ 1 := by
      rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (by linarith)
    have hbd : |((j : ℝ) + 1)⁻¹ * x 0| ≤ 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg (x 0), abs_nonneg (((j : ℝ) + 1)⁻¹)]
    rw [hx_val, ← sq_abs]; nlinarith [abs_nonneg (((j : ℝ) + 1)⁻¹ * x 0)]
  have hV_sub : (V : Set R2) ⊆ ball 0 2 := subset_closure.trans hVΩ
  refine (integral_mono_ae (Lp.memLp (TauCeti.W1p.value u_V)).integrable_sq
    (integrableOn_const (lt_of_le_of_lt (measure_mono hV_sub) isBounded_ball.measure_lt_top).ne)
    hsq_le).trans ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm]
  simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using mul_le_mul_of_nonneg_left
    (measureReal_mono hV_sub isBounded_ball.measure_lt_top.ne) (by norm_num : (0 : ℝ) ≤ 4)

/-- **Non-vacuity witness for Proposition 0.2 (`prop2_div_elliptic_montel_domain`)**:
on `Ω = B(0, 2) ⊂ ℝ²` and `U = B(0, 1) ⋐ Ω`, the non-diagonal normal elliptic operator
`A x (v₀, v₁) = (2 v₀ - v₁, v₀ + 2 v₁)` satisfies `A* A = A A* = 5 I`, `2 ‖v‖² ≤ ⟪A x v, v⟫`,
and `‖A x‖ < 3`, and the sequence `u j x = (j + 1)⁻¹ * x 0` satisfies every hypothesis and
conclusion of `prop2_div_elliptic_montel_domain` jointly. -/
theorem witness_prop2_div_elliptic :
    let ΩSet : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
    let USet : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦
            WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 2 * v 0 - v 1 else v 0 + 2 * v 1)
          map_add' := fun u v ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring
          map_smul' := fun c v ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring }
    let u : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun j x ↦ ((j : ℝ) + 1)⁻¹ * x 0
    (IsOpen ΩSet ∧ IsPreconnected ΩSet ∧ ΩSet.Nonempty) ∧
    (A 0 (EuclideanSpace.single 0 1) 1 ≠ 0) ∧
    (∀ x, (ContinuousLinearMap.adjoint (A x)).comp (A x) =
        (5 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      (A x).comp (ContinuousLinearMap.adjoint (A x)) =
        (5 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ∧
    ((0 : ℝ) < 2 ∧ (2 : ℝ) ≤ 3) ∧
    (∀ᵐ x ∂volume.restrict ΩSet,
      (∀ v : EuclideanSpace ℝ (Fin 2), (2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) ∧ ‖A x‖ < (3 : ℝ)) ∧
    AEStronglyMeasurable A (volume.restrict ΩSet) ∧
    (TauCeti.PDE.IsSmoothBoundedDomain USet) ∧ closure USet ⊆ ΩSet ∧
    (∀ j, IsWeakDivEllipticSolLoc ⟨ΩSet, Metric.isOpen_ball⟩ A (u j)) ∧
    (∀ V : Opens (EuclideanSpace ℝ (Fin 2)),
      IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin 2)))) →
      closure (V : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ΩSet →
      ∃ B : ℝ, ∀ j (u_V : TauCeti.W1p volume V 2),
        (TauCeti.W1p.value u_V : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict ↑V] u j →
        ‖TauCeti.W1p.value u_V‖ ≤ B) ∧
    u 0 ≠ u 1 ∧ u 0 ≠ 0 ∧
    ∃ (φ : ℕ → ℕ) (u_U : TauCeti.W1p volume ⟨USet, Metric.isOpen_ball⟩ 2),
      StrictMono φ ∧ IsWeakDivEllipticSol ⟨USet, Metric.isOpen_ball⟩ A u_U ∧
        ∀ w : ℕ → TauCeti.W1p volume ⟨USet, Metric.isOpen_ball⟩ 2,
          (∀ j, (TauCeti.W1p.value (w j) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict USet]
            u j) →
          Tendsto (fun k ↦ w (φ k)) atTop (𝓝 u_U) := by
  intro ΩSet USet A u
  have hA_eq : A = fun _ ↦ witnessLinOp := rfl
  have hΩ : IsOpen ΩSet ∧ IsPreconnected ΩSet ∧ ΩSet.Nonempty :=
    ⟨isOpen_ball, (convex_ball 0 2).isPreconnected, nonempty_ball.mpr (by norm_num)⟩
  have hA_ae : ∀ᵐ x ∂volume.restrict ΩSet,
      (∀ v : R2, (2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) ∧ ‖A x‖ < (3 : ℝ) :=
    Filter.Eventually.of_forall fun _ ↦ ⟨fun v ↦ (witnessLinOp_elliptic v).1,
      (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 5)
        fun v ↦ (witnessLinOp_elliptic v).2).trans_lt
          (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)⟩
  have hU_smooth := TauCeti.PDE.isSmoothBoundedDomain_ball (0 : R2) zero_lt_one
  have hUΩ : closure USet ⊆ ΩSet :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball one_lt_two)
  have hu_sol : ∀ j, IsWeakDivEllipticSolLoc ⟨ΩSet, isOpen_ball⟩ A (u j) :=
    fun j ↦ hA_eq ▸ witness_u_sol j ΩSet isOpen_ball
  have hL2 : ∀ V : Opens R2, IsCompact (closure (V : Set R2)) → closure (V : Set R2) ⊆ ΩSet →
      ∃ B : ℝ, ∀ j (u_V : TauCeti.W1p volume V 2),
        (TauCeti.W1p.value u_V : R2 → ℝ) =ᵐ[volume.restrict ↑V] u j →
        ‖TauCeti.W1p.value u_V‖ ≤ B := fun V _ hVΩ ↦ witness_L2_bound V hVΩ
  exact ⟨hΩ, by change witnessLinOp (EuclideanSpace.single 0 1) 1 ≠ 0; simp [witnessLinOp],
    fun _ ↦ hA_eq ▸ witnessLinOp_normal, ⟨by norm_num, by norm_num⟩, hA_ae,
    aestronglyMeasurable_const, hU_smooth, hUΩ, hu_sol, hL2,
    fun h ↦ by simpa [u] using congrFun h (EuclideanSpace.single 0 1),
    fun h ↦ by simpa [u] using congrFun h (EuclideanSpace.single 0 1),
    prop2_div_elliptic_montel_domain hΩ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 3)
      hA_ae aestronglyMeasurable_const hu_sol hL2 hU_smooth hUΩ⟩

end Witness

end Papers.arxiv_2011_12185

end
