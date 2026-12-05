module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter D. van Suijlekom, "Gromov-Hausdorff
   convergence of state spaces for spectral truncations", arXiv:2005.08544v1,
   https://arxiv.org/abs/2005.08544v1, DOI: https://doi.org/10.1016/j.geomphys.2020.104075.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_08544.BerezinOrbit
public import PaperLib.Geometry.Sphere.VoronoiComparison

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Berezin Symbol, Berezin Quantization, and Berezin Transform on the Two-Sphere

This module formalizes Section 3.3.1 (`L638-681`) of Walter D. van Suijlekom,
*Gromov--Hausdorff convergence of state spaces for spectral truncations* (`arXiv:2005.08544v1`):

- The Berezin symbol `σ : L(V_{d+1}) → C(S²)` (`eq:berezin-symbol`, `L641`), the Berezin
  quantization `σ̆ : C(S²) → L(V_{d+1})`, and the Berezin probability kernel
  `H_P(g) = (d + 1) tr(P α_g(P)) = (d + 1) ((1 + ⟪e₂, g • e₂⟫)/2)^d`;
- Proposition 19 (, `L648-677`): the bilinear/Hermitian adjointness
  between `σ` and `σ̆` and the convolution formula `σ(σ̆_f)(g) = ∫ f(g h⁻¹) H_P(h) dh`;
- Positivity, unitality, contractivity, `SU(2)`-equivariance, `2 × 2` matrix amplification
  contractivity bounds for `σ` and `σ̆`, and first-moment convergence
  `∫ d_{S²}(e₂, g • e₂) H_P(g) dg ≤ π / √(d + 2) → 0`.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal
open scoped Papers.arxiv_2005_08544

namespace Papers.arxiv_2005_08544

noncomputable section

private lemma continuous_sum_of {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_of {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_of {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_sum_of t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Berezin Symbol, Berezin Quantization, Berezin Kernel, and Proposition 19 -/

section BerezinMaps

private def berezinSymbolRaw (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) (x : SphereSpace) : ℂ :=
  LinearMap.trace ℂ (FuzzyV d)
    ((T * fuzzyConjugation d (su2ToSphere_surjective x).choose (highestWeightProj d) :
      FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d)

private lemma berezinSymbolRaw_su2ToSphere (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d)
    (g : TauCeti.SU2) :
    berezinSymbolRaw d T (su2ToSphere g) =
      LinearMap.trace ℂ (FuzzyV d)
        ((T * fuzzyConjugation d g (highestWeightProj d) : FuzzyV d →L[ℂ] FuzzyV d) :
          FuzzyV d →ₗ[ℂ] FuzzyV d) := by
  have hspec := (su2ToSphere_surjective (su2ToSphere g)).choose_spec
  obtain ⟨z, hz⟩ := (su2ToSphere_eq_iff g (su2ToSphere_surjective (su2ToSphere g)).choose).mp
    hspec.symm
  simp only [berezinSymbolRaw, hz, fuzzyConjugation_mul,
    fuzzyConjugation_highestWeightProj_torusHom]

private lemma continuous_berezinSymbolRaw (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    Continuous (berezinSymbolRaw d T) := by
  rw [isQuotientMap_su2ToSphere.continuous_iff]
  have heq : berezinSymbolRaw d T ∘ su2ToSphere =
      fun g ↦ ⟪fuzzyRep d g (highestWeightVec d), T (fuzzyRep d g (highestWeightVec d))⟫_ℂ := by
    funext g
    rw [Function.comp_apply, berezinSymbolRaw_su2ToSphere,
      trace_mul_fuzzyConjugation_highestWeightProj]
  rw [heq]
  have hv : Continuous fun g : TauCeti.SU2 ↦ fuzzyRep d g (highestWeightVec d) :=
    (continuous_fuzzyRep d).clm_apply continuous_const
  exact hv.inner (T.continuous.comp hv)

/-- The **Berezin symbol** `σ : L(V_{d+1}) → C(S²)` defined by `σ(T)(g • e₂) = tr(T α_g(P))`. -/
def berezinSymbolFun (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) : C(SphereSpace, ℂ) :=
  ⟨berezinSymbolRaw d T, continuous_berezinSymbolRaw d T⟩

theorem berezinSymbolFun_su2ToSphere (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) (g : TauCeti.SU2) :
    berezinSymbolFun d T (su2ToSphere g) =
      LinearMap.trace ℂ (FuzzyV d)
        ((T * fuzzyConjugation d g (highestWeightProj d) : FuzzyV d →L[ℂ] FuzzyV d) :
          FuzzyV d →ₗ[ℂ] FuzzyV d) :=
  berezinSymbolRaw_su2ToSphere d T g

theorem berezinSymbolFun_su2ToSphere_eq_inner (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d)
    (g : TauCeti.SU2) :
    berezinSymbolFun d T (su2ToSphere g) =
      ⟪fuzzyRep d g (highestWeightVec d), T (fuzzyRep d g (highestWeightVec d))⟫_ℂ := by
  rw [berezinSymbolFun_su2ToSphere, trace_mul_fuzzyConjugation_highestWeightProj]

@[simp]
theorem berezinSymbolFun_zero (d : ℕ) : berezinSymbolFun d 0 = 0 := by
  ext x; obtain ⟨g, rfl⟩ := su2ToSphere_surjective x
  simp [berezinSymbolFun_su2ToSphere_eq_inner]

@[simp]
theorem berezinSymbolFun_add (d : ℕ) (S T : FuzzyV d →L[ℂ] FuzzyV d) :
    berezinSymbolFun d (S + T) = berezinSymbolFun d S + berezinSymbolFun d T := by
  ext x; obtain ⟨g, rfl⟩ := su2ToSphere_surjective x
  simp [berezinSymbolFun_su2ToSphere_eq_inner]

@[simp]
theorem berezinSymbolFun_smul (d : ℕ) (c : ℂ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    berezinSymbolFun d (c • T) = c • berezinSymbolFun d T := by
  ext x; obtain ⟨g, rfl⟩ := su2ToSphere_surjective x
  simp [berezinSymbolFun_su2ToSphere_eq_inner]

@[simp]
theorem berezinSymbolFun_one (d : ℕ) : berezinSymbolFun d 1 = 1 := by
  ext x; obtain ⟨g, rfl⟩ := su2ToSphere_surjective x
  rw [berezinSymbolFun_su2ToSphere_eq_inner, one_apply_eq_self,
    inner_self_eq_norm_sq_to_K, (isUnitary_fuzzyRep d).norm_map, norm_highestWeightVec]
  simp

theorem berezinSymbolFun_adjoint (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    berezinSymbolFun d (ContinuousLinearMap.adjoint T) = star (berezinSymbolFun d T) := by
  ext x; obtain ⟨g, rfl⟩ := su2ToSphere_surjective x
  rw [berezinSymbolFun_su2ToSphere_eq_inner, ContinuousLinearMap.adjoint_inner_right,
    ContinuousMap.star_apply, berezinSymbolFun_su2ToSphere_eq_inner,
    RCLike.star_def, inner_conj_symm]

theorem berezinSymbolFun_nonneg (d : ℕ) {T : FuzzyV d →L[ℂ] FuzzyV d} (hT : 0 ≤ T)
    (x : SphereSpace) : 0 ≤ berezinSymbolFun d T x := by
  obtain ⟨g, rfl⟩ := su2ToSphere_surjective x
  rw [berezinSymbolFun_su2ToSphere_eq_inner]
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex] at hT
  have hv := hT (fuzzyRep d g (highestWeightVec d))
  have hsym : ⟪fuzzyRep d g (highestWeightVec d), T (fuzzyRep d g (highestWeightVec d))⟫_ℂ =
      ⟪T (fuzzyRep d g (highestWeightVec d)), fuzzyRep d g (highestWeightVec d)⟫_ℂ := by
    rw [← inner_conj_symm, ← hv.1, Complex.conj_ofReal]
  rw [hsym, ← hv.1]
  exact Complex.nonneg_iff.mpr ⟨by simpa using hv.2, by simp⟩

theorem norm_berezinSymbolFun_le (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ‖berezinSymbolFun d T‖ ≤ ‖T‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg T)]
  intro x
  obtain ⟨g, rfl⟩ := su2ToSphere_surjective x
  rw [berezinSymbolFun_su2ToSphere_eq_inner]
  have hv : ‖fuzzyRep d g (highestWeightVec d)‖ = 1 := by
    rw [(isUnitary_fuzzyRep d).norm_map, norm_highestWeightVec]
  calc ‖⟪fuzzyRep d g (highestWeightVec d), T (fuzzyRep d g (highestWeightVec d))⟫_ℂ‖
    _ ≤ ‖fuzzyRep d g (highestWeightVec d)‖ * ‖T (fuzzyRep d g (highestWeightVec d))‖ :=
      norm_inner_le_norm _ _
    _ = ‖T (fuzzyRep d g (highestWeightVec d))‖ := by rw [hv, one_mul]
    _ ≤ ‖T‖ * ‖fuzzyRep d g (highestWeightVec d)‖ := T.le_opNorm _
    _ = ‖T‖ := by rw [hv, mul_one]

/-- `SU(2)`-equivariance of the Berezin symbol: `σ(α_g(T))(x) = σ(T)(g⁻¹ • x)`. -/
theorem berezinSymbolFun_fuzzyConjugation (d : ℕ) (g : TauCeti.SU2)
    (T : FuzzyV d →L[ℂ] FuzzyV d) (x : SphereSpace) :
    berezinSymbolFun d (fuzzyConjugation d g T) x =
      berezinSymbolFun d T (su2SphereAct g⁻¹ x) := by
  obtain ⟨h, rfl⟩ := su2ToSphere_surjective x
  rw [← su2ToSphere_mul, berezinSymbolFun_su2ToSphere_eq_inner,
    berezinSymbolFun_su2ToSphere_eq_inner, fuzzyConjugation_apply,
    ← ContinuousLinearMap.adjoint_inner_left, fuzzyRep_adjoint]
  have hmul : fuzzyRep d g⁻¹ (fuzzyRep d h (highestWeightVec d)) =
      fuzzyRep d (g⁻¹ * h) (highestWeightVec d) := by
    rw [map_mul]; rfl
  rw [hmul]

/-- The Berezin symbol as a unital positive contractive map `fuzzyOpSys d →ₗ[ℂ] sphereOpSys`. -/
def berezinSymbol (d : ℕ) : fuzzyOpSys d →ₗ[ℂ] sphereOpSys where
  toFun x := sphereOpOfContinuous (berezinSymbolFun d (clmOfFuzzyOp d x))
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

@[simp]
theorem berezinSymbol_apply (d : ℕ) (x : fuzzyOpSys d) :
    berezinSymbol d x = sphereOpOfContinuous (berezinSymbolFun d (clmOfFuzzyOp d x)) := by rfl

theorem berezinSymbol_fuzzyOpOfCLM (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    berezinSymbol d (fuzzyOpOfCLM d T) = sphereOpOfContinuous (berezinSymbolFun d T) := by
  simp [berezinSymbol_apply]

theorem berezinSymbol_one (d : ℕ) : berezinSymbol d 1 = 1 := by
  rw [← fuzzyOpOfCLM_one d, berezinSymbol_fuzzyOpOfCLM, berezinSymbolFun_one,
    sphereOpOfContinuous_one]

theorem berezinSymbol_nonneg (d : ℕ) {x : fuzzyOpSys d}
    (hx : (0 : FuzzySpinorH d →L[ℂ] FuzzySpinorH d) ≤ x) :
    (0 : SphereSpinorH →L[ℂ] SphereSpinorH) ≤ berezinSymbol d x := by
  rw [berezinSymbol_apply, coe_sphereOpOfContinuous, nonneg_sphereOpMul_iff]
  have hT : 0 ≤ clmOfFuzzyOp d x := by
    rw [← nonneg_fuzzyOpMul_iff, fuzzyOpMul_clmOfFuzzyOp]
    exact hx
  exact berezinSymbolFun_nonneg d hT

theorem norm_berezinSymbol_le (d : ℕ) (x : fuzzyOpSys d) : ‖berezinSymbol d x‖ ≤ ‖x‖ := by
  rw [berezinSymbol_apply, norm_sphereOpOfContinuous, ← norm_clmOfFuzzyOp d x]
  exact norm_berezinSymbolFun_le d (clmOfFuzzyOp d x)

/-- The **Berezin quantization** `σ̆ : C(S²) → L(V_{d+1})` defined by
`σ̆(f) = (d + 1) ∫_{SU(2)} f(g • e₂) α_g(P) dg`. -/
def berezinQuantOp (d : ℕ) (f : C(SphereSpace, ℂ)) : FuzzyV d →L[ℂ] FuzzyV d :=
  (d + 1 : ℂ) • ∫ g, f (su2ToSphere g) • fuzzyConjugation d g (highestWeightProj d)
    ∂TauCeti.haarProb TauCeti.SU2

theorem berezinQuantOp_def (d : ℕ) (f : C(SphereSpace, ℂ)) :
    berezinQuantOp d f =
      (d + 1 : ℂ) • ∫ g, f (su2ToSphere g) • fuzzyConjugation d g (highestWeightProj d)
        ∂TauCeti.haarProb TauCeti.SU2 := by rfl

private lemma integrable_berezinQuantOp_integrand (d : ℕ) (f : C(SphereSpace, ℂ)) :
    Integrable (fun g : TauCeti.SU2 ↦
        f (su2ToSphere g) • fuzzyConjugation d g (highestWeightProj d))
      (TauCeti.haarProb TauCeti.SU2) :=
  ((f.continuous.comp continuous_su2ToSphere).smul
    (continuous_fuzzyConjugation d (highestWeightProj d))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem inner_berezinQuantOp (d : ℕ) (f : C(SphereSpace, ℂ)) (u v : FuzzyV d) :
    ⟪u, berezinQuantOp d f v⟫_ℂ =
      (d + 1 : ℂ) * ∫ g, f (su2ToSphere g) *
        ⟪u, fuzzyRep d g (highestWeightVec d)⟫_ℂ *
        ⟪fuzzyRep d g (highestWeightVec d), v⟫_ℂ ∂TauCeti.haarProb TauCeti.SU2 := by
  rw [berezinQuantOp_def, smul_apply, inner_smul_right,
    ContinuousLinearMap.integral_apply (integrable_berezinQuantOp_integrand d f) v]
  congr 1
  let φ : FuzzyV d →L[ℂ] ℂ := innerSL ℂ u
  have hint_v : Integrable (fun g : TauCeti.SU2 ↦
      (f (su2ToSphere g) • fuzzyConjugation d g (highestWeightProj d)) v)
      (TauCeti.haarProb TauCeti.SU2) :=
    (((f.continuous.comp continuous_su2ToSphere).smul
      (continuous_fuzzyConjugation d (highestWeightProj d))).clm_apply
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomm := ContinuousLinearMap.integral_comp_comm φ hint_v
  change φ (∫ g, (f (su2ToSphere g) • fuzzyConjugation d g (highestWeightProj d)) v
    ∂TauCeti.haarProb TauCeti.SU2) = _
  rw [← hcomm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  simp only [φ, innerSL_apply_apply, smul_apply,
    fuzzyConjugation_highestWeightProj, InnerProductSpace.rankOne_apply, inner_smul_right]
  ring

@[simp]
theorem berezinQuantOp_zero (d : ℕ) : berezinQuantOp d 0 = 0 := by
  simp [berezinQuantOp_def]

@[simp]
theorem berezinQuantOp_add (d : ℕ) (f₁ f₂ : C(SphereSpace, ℂ)) :
    berezinQuantOp d (f₁ + f₂) = berezinQuantOp d f₁ + berezinQuantOp d f₂ := by
  rw [berezinQuantOp_def, berezinQuantOp_def, berezinQuantOp_def, ← smul_add]
  congr 1
  simp_rw [ContinuousMap.add_apply, add_smul]
  exact integral_add (integrable_berezinQuantOp_integrand d f₁)
    (integrable_berezinQuantOp_integrand d f₂)

@[simp]
theorem berezinQuantOp_smul (d : ℕ) (c : ℂ) (f : C(SphereSpace, ℂ)) :
    berezinQuantOp d (c • f) = c • berezinQuantOp d f := by
  rw [berezinQuantOp_def, berezinQuantOp_def]
  simp_rw [ContinuousMap.smul_apply, smul_assoc]
  rw [integral_smul, smul_comm]

@[simp]
theorem berezinQuantOp_one (d : ℕ) : berezinQuantOp d 1 = 1 := by
  simpa [berezinQuantOp_def] using schur_resolution_identity d

theorem berezinQuantOp_star (d : ℕ) (f : C(SphereSpace, ℂ)) :
    ContinuousLinearMap.adjoint (berezinQuantOp d f) = berezinQuantOp d (star f) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (berezinQuantOp d (star f))
    (berezinQuantOp d f)).mpr fun u v ↦ ?_).symm
  rw [← inner_conj_symm (berezinQuantOp d (star f) u) v, inner_berezinQuantOp,
    inner_berezinQuantOp, map_mul, show starRingEnd ℂ (d + 1 : ℂ) = (d + 1 : ℂ) by simp]
  change (d + 1 : ℂ) * Complex.conjCLE.toContinuousLinearMap
      (∫ g, (star f) (su2ToSphere g) * ⟪v, fuzzyRep d g (highestWeightVec d)⟫_ℂ *
        ⟪fuzzyRep d g (highestWeightVec d), u⟫_ℂ ∂TauCeti.haarProb TauCeti.SU2) = _
  rw [← ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap]
  · congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul,
      ContinuousMap.star_apply, RCLike.star_def, starRingEnd_self_apply, inner_conj_symm]
    ring
  · exact ((((star f).continuous.comp continuous_su2ToSphere).mul
      (continuous_const.inner ((continuous_fuzzyRep d).clm_apply continuous_const))).mul
        (((continuous_fuzzyRep d).clm_apply continuous_const).inner
          continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem berezinQuantOp_nonneg (d : ℕ) {f : C(SphereSpace, ℂ)} (hf : ∀ x : SphereSpace, 0 ≤ f x) :
    0 ≤ berezinQuantOp d f := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro v
  have h1 : ⟪berezinQuantOp d f v, v⟫_ℂ =
      (((d + 1 : ℝ) * ∫ g, (f (su2ToSphere g)).re *
        ‖⟪fuzzyRep d g (highestWeightVec d), v⟫_ℂ‖ ^ 2 ∂TauCeti.haarProb TauCeti.SU2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, inner_berezinQuantOp]
    have hpt : (fun g : TauCeti.SU2 ↦ f (su2ToSphere g) *
          ⟪v, fuzzyRep d g (highestWeightVec d)⟫_ℂ *
          ⟪fuzzyRep d g (highestWeightVec d), v⟫_ℂ) =
        fun g ↦ (((f (su2ToSphere g)).re *
          ‖⟪fuzzyRep d g (highestWeightVec d), v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      funext g
      obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (hf (su2ToSphere g))
      have hfg : f (su2ToSphere g) = ((f (su2ToSphere g)).re : ℂ) := Complex.ext rfl him.symm
      calc f (su2ToSphere g) * ⟪v, fuzzyRep d g (highestWeightVec d)⟫_ℂ *
            ⟪fuzzyRep d g (highestWeightVec d), v⟫_ℂ
        _ = ((f (su2ToSphere g)).re : ℂ) *
              (⟪v, fuzzyRep d g (highestWeightVec d)⟫_ℂ *
                starRingEnd ℂ ⟪v, fuzzyRep d g (highestWeightVec d)⟫_ℂ) := by
          rw [mul_assoc, inner_conj_symm]
          exact congrArg (· * _) hfg
        _ = ((f (su2ToSphere g)).re : ℂ) *
              ((‖⟪fuzzyRep d g (highestWeightVec d), v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_inner_symm]
        _ = (((f (su2ToSphere g)).re *
              ‖⟪fuzzyRep d g (highestWeightVec d), v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul]
    rw [hpt, integral_complex_ofReal, map_mul, Complex.conj_ofReal,
      show starRingEnd ℂ (d + 1 : ℂ) = ((d + 1 : ℝ) : ℂ) by simp, Complex.ofReal_mul]
  rw [h1]
  refine ⟨rfl, ?_⟩
  rw [RCLike.re_to_complex, Complex.ofReal_re]
  refine mul_nonneg (by positivity) (integral_nonneg fun g ↦ ?_)
  exact mul_nonneg (Complex.nonneg_iff.mp (hf (su2ToSphere g))).1 (sq_nonneg _)

theorem norm_berezinQuantOp_le (d : ℕ) (f : C(SphereSpace, ℂ)) :
    ‖berezinQuantOp d f‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun v ↦ ?_
  by_cases hv0 : v = 0
  · subst hv0; simp
  by_cases hTv0 : berezinQuantOp d f v = 0
  · rw [hTv0, norm_zero]; exact mul_nonneg (norm_nonneg f) (norm_nonneg v)
  let u : FuzzyV d := (‖berezinQuantOp d f v‖⁻¹ : ℂ) • berezinQuantOp d f v
  let w : FuzzyV d := (‖v‖⁻¹ : ℂ) • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hTv0)]
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have hinner_eq : ‖⟪u, berezinQuantOp d f w⟫_ℂ‖ = ‖berezinQuantOp d f v‖ / ‖v‖ := by
    have h1 : ⟪u, berezinQuantOp d f w⟫_ℂ =
        ((‖berezinQuantOp d f v‖ / ‖v‖ : ℝ) : ℂ) := by
      simp only [u, w, map_smul, inner_smul_left, inner_smul_right,
        inner_self_eq_norm_sq_to_K, map_inv₀, Complex.conj_ofReal,
        RCLike.ofReal_eq_complex_ofReal]
      have hne : (‖berezinQuantOp d f v‖ : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr hTv0
      have hvne : (‖v‖ : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr hv0
      push_cast
      field_simp [hne, hvne]
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hbound : ‖⟪u, berezinQuantOp d f w⟫_ℂ‖ ≤ ‖f‖ := by
    have hd_norm : ‖(d + 1 : ℂ)‖ = (d + 1 : ℝ) := by
      rw [show (d + 1 : ℂ) = ((d + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [inner_berezinQuantOp, norm_mul, hd_norm]
    have hcont_u : Continuous fun g : TauCeti.SU2 ↦
        ‖⟪fuzzyRep d g (highestWeightVec d), u⟫_ℂ‖ ^ 2 :=
      (((continuous_fuzzyRep d).clm_apply continuous_const).inner continuous_const).norm.pow 2
    have hcont_w : Continuous fun g : TauCeti.SU2 ↦
        ‖⟪fuzzyRep d g (highestWeightVec d), w⟫_ℂ‖ ^ 2 :=
      (((continuous_fuzzyRep d).clm_apply continuous_const).inner continuous_const).norm.pow 2
    have hint_u : Integrable (fun g : TauCeti.SU2 ↦
        ‖⟪fuzzyRep d g (highestWeightVec d), u⟫_ℂ‖ ^ 2) (TauCeti.haarProb TauCeti.SU2) :=
      hcont_u.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_w : Integrable (fun g : TauCeti.SU2 ↦
        ‖⟪fuzzyRep d g (highestWeightVec d), w⟫_ℂ‖ ^ 2) (TauCeti.haarProb TauCeti.SU2) :=
      hcont_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle_int : ‖∫ g, f (su2ToSphere g) * ⟪u, fuzzyRep d g (highestWeightVec d)⟫_ℂ *
          ⟪fuzzyRep d g (highestWeightVec d), w⟫_ℂ ∂TauCeti.haarProb TauCeti.SU2‖ ≤
        ∫ g, (‖f‖ / 2) * (‖⟪fuzzyRep d g (highestWeightVec d), u⟫_ℂ‖ ^ 2 +
          ‖⟪fuzzyRep d g (highestWeightVec d), w⟫_ℂ‖ ^ 2) ∂TauCeti.haarProb TauCeti.SU2 := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ ?_ fun g ↦ ?_)
      · exact ((((f.continuous.comp continuous_su2ToSphere).mul
          (continuous_const.inner ((continuous_fuzzyRep d).clm_apply continuous_const))).mul
            (((continuous_fuzzyRep d).clm_apply continuous_const).inner
              continuous_const)).norm).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact (hint_u.add hint_w).const_mul _
      · rw [norm_mul, norm_mul, norm_inner_symm]
        have hf_le : ‖f (su2ToSphere g)‖ ≤ ‖f‖ := f.norm_coe_le_norm _
        have ham : ‖⟪fuzzyRep d g (highestWeightVec d), u⟫_ℂ‖ *
            ‖⟪fuzzyRep d g (highestWeightVec d), w⟫_ℂ‖ ≤
            (‖⟪fuzzyRep d g (highestWeightVec d), u⟫_ℂ‖ ^ 2 +
              ‖⟪fuzzyRep d g (highestWeightVec d), w⟫_ℂ‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖⟪fuzzyRep d g (highestWeightVec d), u⟫_ℂ‖ -
            ‖⟪fuzzyRep d g (highestWeightVec d), w⟫_ℂ‖)]
        calc ‖f (su2ToSphere g)‖ * ‖⟪fuzzyRep d g (highestWeightVec d), u⟫_ℂ‖ *
              ‖⟪fuzzyRep d g (highestWeightVec d), w⟫_ℂ‖
          _ = ‖f (su2ToSphere g)‖ * (‖⟪fuzzyRep d g (highestWeightVec d), u⟫_ℂ‖ *
              ‖⟪fuzzyRep d g (highestWeightVec d), w⟫_ℂ‖) := mul_assoc _ _ _
          _ ≤ ‖f‖ * ((‖⟪fuzzyRep d g (highestWeightVec d), u⟫_ℂ‖ ^ 2 +
              ‖⟪fuzzyRep d g (highestWeightVec d), w⟫_ℂ‖ ^ 2) / 2) :=
            mul_le_mul hf_le ham (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg f)
          _ = (‖f‖ / 2) * (‖⟪fuzzyRep d g (highestWeightVec d), u⟫_ℂ‖ ^ 2 +
              ‖⟪fuzzyRep d g (highestWeightVec d), w⟫_ℂ‖ ^ 2) := by ring
    calc (d + 1 : ℝ) * ‖∫ g, f (su2ToSphere g) * ⟪u, fuzzyRep d g (highestWeightVec d)⟫_ℂ *
            ⟪fuzzyRep d g (highestWeightVec d), w⟫_ℂ ∂TauCeti.haarProb TauCeti.SU2‖
      _ ≤ (d + 1 : ℝ) * ∫ g, (‖f‖ / 2) * (‖⟪fuzzyRep d g (highestWeightVec d), u⟫_ℂ‖ ^ 2 +
            ‖⟪fuzzyRep d g (highestWeightVec d), w⟫_ℂ‖ ^ 2) ∂TauCeti.haarProb TauCeti.SU2 :=
        mul_le_mul_of_nonneg_left hle_int (by positivity)
      _ = (‖f‖ / 2) * ((d + 1 : ℝ) * ∫ g, ‖⟪fuzzyRep d g (highestWeightVec d), u⟫_ℂ‖ ^ 2
            ∂TauCeti.haarProb TauCeti.SU2 +
          (d + 1 : ℝ) * ∫ g, ‖⟪fuzzyRep d g (highestWeightVec d), w⟫_ℂ‖ ^ 2
            ∂TauCeti.haarProb TauCeti.SU2) := by
        rw [integral_const_mul, integral_add hint_u hint_w]; ring
      _ = (‖f‖ / 2) * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
        rw [integral_norm_sq_inner_highestWeight, integral_norm_sq_inner_highestWeight]
      _ = ‖f‖ := by rw [hu_norm, hw_norm]; ring
  rw [hinner_eq] at hbound
  exact (div_le_iff₀ (norm_pos_iff.mpr hv0)).mp hbound

/-- `SU(2)`-equivariance of Berezin quantization: `α_g(σ̆(f)) = σ̆(x ↦ f(g⁻¹ • x))`. -/
theorem fuzzyConjugation_berezinQuantOp (d : ℕ) (g : TauCeti.SU2) (f : C(SphereSpace, ℂ)) :
    fuzzyConjugation d g (berezinQuantOp d f) =
      berezinQuantOp d ⟨fun x ↦ f (su2SphereAct g⁻¹ x),
        f.continuous.comp (continuous_su2SphereAct_right g⁻¹)⟩ := by
  let conjCLM : (FuzzyV d →L[ℂ] FuzzyV d) →L[ℂ] (FuzzyV d →L[ℂ] FuzzyV d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fuzzyConjugation d g
        map_add' := fuzzyConjugation_add d g
        map_smul' := fuzzyConjugation_smul d g }
  change conjCLM (berezinQuantOp d f) = _
  rw [berezinQuantOp_def, berezinQuantOp_def, map_smul,
    ← ContinuousLinearMap.integral_comp_comm conjCLM (integrable_berezinQuantOp_integrand d f)]
  congr 1
  have h1 : (fun h : TauCeti.SU2 ↦
        conjCLM (f (su2ToSphere h) • fuzzyConjugation d h (highestWeightProj d))) =
      fun h ↦ f (su2ToSphere (g⁻¹ * (g * h))) •
        fuzzyConjugation d (g * h) (highestWeightProj d) := by
    funext h
    simp only [conjCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      fuzzyConjugation_smul, ← fuzzyConjugation_mul, inv_mul_cancel_left]
  rw [h1]
  simpa only [su2ToSphere_mul, ContinuousMap.coe_mk] using
    MeasureTheory.integral_mul_left_eq_self
      (fun h : TauCeti.SU2 ↦
        f (su2SphereAct g⁻¹ (su2ToSphere h)) • fuzzyConjugation d h (highestWeightProj d)) g

/-- Berezin quantization as a unital positive contractive map `sphereOpSys →ₗ[ℂ] fuzzyOpSys d`. -/
def berezinQuant (d : ℕ) : sphereOpSys →ₗ[ℂ] fuzzyOpSys d where
  toFun x := fuzzyOpOfCLM d (berezinQuantOp d (continuousOfSphereOp x))
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

@[simp]
theorem berezinQuant_apply (d : ℕ) (x : sphereOpSys) :
    berezinQuant d x = fuzzyOpOfCLM d (berezinQuantOp d (continuousOfSphereOp x)) := by rfl

theorem berezinQuant_sphereOpOfContinuous (d : ℕ) (f : C(SphereSpace, ℂ)) :
    berezinQuant d (sphereOpOfContinuous f) = fuzzyOpOfCLM d (berezinQuantOp d f) := by
  simp [berezinQuant_apply]

theorem berezinQuant_one (d : ℕ) : berezinQuant d 1 = 1 := by
  rw [← sphereOpOfContinuous_one, berezinQuant_sphereOpOfContinuous, berezinQuantOp_one,
    fuzzyOpOfCLM_one]

theorem berezinQuant_nonneg (d : ℕ) {x : sphereOpSys}
    (hx : (0 : SphereSpinorH →L[ℂ] SphereSpinorH) ≤ x) :
    (0 : FuzzySpinorH d →L[ℂ] FuzzySpinorH d) ≤ berezinQuant d x := by
  rw [berezinQuant_apply, coe_fuzzyOpOfCLM, nonneg_fuzzyOpMul_iff]
  have hf : ∀ p : SphereSpace, 0 ≤ continuousOfSphereOp x p := by
    rw [← nonneg_sphereOpMul_iff, sphereOpMul_continuousOfSphereOp]
    exact hx
  exact berezinQuantOp_nonneg d hf

theorem norm_berezinQuant_le (d : ℕ) (x : sphereOpSys) : ‖berezinQuant d x‖ ≤ ‖x‖ := by
  rw [berezinQuant_apply, norm_fuzzyOpOfCLM, ← norm_continuousOfSphereOp x]
  exact norm_berezinQuantOp_le d (continuousOfSphereOp x)

/-- The **Berezin kernel** `H_P(g) = (d + 1) tr(P α_g(P))` on `SU(2)`. -/
def berezinKernel (d : ℕ) (g : TauCeti.SU2) : ℝ :=
  (d + 1 : ℝ) * (LinearMap.trace ℂ (FuzzyV d)
    ((highestWeightProj d * fuzzyConjugation d g (highestWeightProj d) :
      FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d)).re

theorem berezinKernel_eq_norm_sq (d : ℕ) (g : TauCeti.SU2) :
    berezinKernel d g = (d + 1 : ℝ) * ‖⟪highestWeightVec d,
      fuzzyRep d g (highestWeightVec d)⟫_ℂ‖ ^ 2 := by
  rw [berezinKernel, trace_mul_fuzzyConjugation_highestWeightProj, highestWeightProj_apply,
    inner_smul_right, ← inner_conj_symm (fuzzyRep d g (highestWeightVec d)) (highestWeightVec d),
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem ofReal_berezinKernel (d : ℕ) (g : TauCeti.SU2) :
    (berezinKernel d g : ℂ) =
      (d + 1 : ℂ) * LinearMap.trace ℂ (FuzzyV d)
        ((highestWeightProj d * fuzzyConjugation d g (highestWeightProj d) :
          FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) := by
  rw [berezinKernel_eq_norm_sq, trace_mul_fuzzyConjugation_highestWeightProj,
    highestWeightProj_apply, inner_smul_right,
    ← inner_conj_symm (fuzzyRep d g (highestWeightVec d)) (highestWeightVec d),
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

theorem berezinKernel_nonneg (d : ℕ) (g : TauCeti.SU2) : 0 ≤ berezinKernel d g := by
  rw [berezinKernel_eq_norm_sq]; positivity

theorem continuous_berezinKernel (d : ℕ) : Continuous (berezinKernel d) := by
  have heq : berezinKernel d = fun g ↦ (d + 1 : ℝ) *
      ‖⟪highestWeightVec d, fuzzyRep d g (highestWeightVec d)⟫_ℂ‖ ^ 2 :=
    funext (berezinKernel_eq_norm_sq d)
  rw [heq]
  exact continuous_const.mul
    ((continuous_const.inner ((continuous_fuzzyRep d).clm_apply continuous_const)).norm.pow 2)

theorem berezinKernel_inv (d : ℕ) (g : TauCeti.SU2) :
    berezinKernel d g⁻¹ = berezinKernel d g := by
  rw [berezinKernel_eq_norm_sq, berezinKernel_eq_norm_sq, ← fuzzyRep_adjoint,
    ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]

/-- Explicit closed form of the Berezin kernel on `S²`:
`H_P(g) = (d + 1) ((1 + ⟪e₂, g • e₂⟫) / 2)^d`. -/
theorem berezinKernel_eq_pow (d : ℕ) (g : TauCeti.SU2) :
    berezinKernel d g = (d + 1 : ℝ) *
      ((1 + ⟪(northPole : EuclideanSpace ℝ (Fin 3)),
        (su2ToSphere g : EuclideanSpace ℝ (Fin 3))⟫_ℝ) / 2) ^ d := by
  rw [berezinKernel_eq_norm_sq, inner_highestWeightVec_fuzzyRep, norm_pow, ← pow_mul,
    mul_comm d 2, pow_mul, ← Complex.normSq_eq_norm_sq]
  have hinner : ⟪(northPole : EuclideanSpace ℝ (Fin 3)),
      (su2ToSphere g : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      (su2ToSphere g : EuclideanSpace ℝ (Fin 3)) 2 := by
    rw [coe_northPole, EuclideanSpace.inner_single_left]
    simp
  rw [hinner, su2ToSphere_coord_two]
  congr 1
  ring

theorem integral_berezinKernel (d : ℕ) :
    ∫ g, berezinKernel d g ∂TauCeti.haarProb TauCeti.SU2 = 1 := by
  have h1 := integral_norm_sq_inner_highestWeight d (highestWeightVec d)
  rw [norm_highestWeightVec, one_pow] at h1
  rw [← h1, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [berezinKernel_eq_norm_sq, norm_inner_symm]

/-- **Bilinear adjointness between Berezin symbol and Berezin quantization**:
`∫ f(g • e₂) σ_T(g • e₂) dg = (d + 1)⁻¹ tr(σ̆_f T)`. -/
theorem berezin_adjoint_bilinear (d : ℕ) (f : C(SphereSpace, ℂ)) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ∫ g, f (su2ToSphere g) * berezinSymbolFun d T (su2ToSphere g) ∂TauCeti.haarProb TauCeti.SU2 =
      ((d + 1 : ℂ)⁻¹) * LinearMap.trace ℂ (FuzzyV d)
        ((berezinQuantOp d f * T : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) := by
  let L : (FuzzyV d →L[ℂ] FuzzyV d) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun S ↦ LinearMap.trace ℂ (FuzzyV d)
          ((S * T : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d)
        map_add' := fun S₁ S₂ ↦ by simp [add_mul, ContinuousLinearMap.toLinearMap_add]
        map_smul' := fun c S ↦ by simp [ContinuousLinearMap.toLinearMap_smul] }
  have hL : L (berezinQuantOp d f) =
      (d + 1 : ℂ) * ∫ g, f (su2ToSphere g) * berezinSymbolFun d T (su2ToSphere g)
        ∂TauCeti.haarProb TauCeti.SU2 := by
    rw [berezinQuantOp_def, map_smul, smul_eq_mul,
      ← ContinuousLinearMap.integral_comp_comm L (integrable_berezinQuantOp_integrand d f)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    dsimp only
    rw [map_smul, smul_eq_mul, berezinSymbolFun_su2ToSphere]
    congr 1
    exact LinearMap.trace_mul_comm ℂ
      ((fuzzyConjugation d g (highestWeightProj d) : FuzzyV d →L[ℂ] FuzzyV d) :
        FuzzyV d →ₗ[ℂ] FuzzyV d)
      (T : FuzzyV d →ₗ[ℂ] FuzzyV d)
  have hne : (d + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  change _ = ((d + 1 : ℂ)⁻¹) * L (berezinQuantOp d f)
  rw [hL, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Bilinear adjointness expressed over the normalized uniform measure `sphereMeasure` on `S²`. -/
theorem berezin_adjoint_bilinear_sphere (d : ℕ) (f : C(SphereSpace, ℂ))
    (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ∫ x, f x * berezinSymbolFun d T x ∂sphereMeasure =
      ((d + 1 : ℂ)⁻¹) * LinearMap.trace ℂ (FuzzyV d)
        ((berezinQuantOp d f * T : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) := by
  have hcont : Continuous fun x : SphereSpace ↦ f x * berezinSymbolFun d T x :=
    f.continuous.mul (berezinSymbolFun d T).continuous
  rw [integral_sphereMeasure_eq_haar hcont]
  exact berezin_adjoint_bilinear d f T

/-- Hermitian `L²` / Hilbert–Schmidt adjointness:
`⟪f, σ_T⟫_{L²(S²)} = (d + 1)⁻¹ ⟪σ̆_f, T⟫_{HS}`. -/
theorem berezin_adjoint_inner (d : ℕ) (f : C(SphereSpace, ℂ)) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ∫ x, starRingEnd ℂ (f x) * berezinSymbolFun d T x ∂sphereMeasure =
      ((d + 1 : ℂ)⁻¹) * ⟪fuzzyMatEquiv d (berezinQuantOp d f), fuzzyMatEquiv d T⟫_ℂ := by
  rw [inner_fuzzyMatEquiv_eq_trace, berezinQuantOp_star]
  simpa only [ContinuousMap.star_apply, RCLike.star_def] using
    berezin_adjoint_bilinear_sphere d (star f) T

/-- **Berezin transform as convolution with the Berezin kernel**:
`σ(σ̆_f)(g • e₂) = ∫_{SU(2)} f(g h⁻¹ • e₂) H_P(h) dh`. -/
theorem berezinTransform_eq_convolution (d : ℕ) (f : C(SphereSpace, ℂ)) (g : TauCeti.SU2) :
    berezinSymbolFun d (berezinQuantOp d f) (su2ToSphere g) =
      ∫ h, f (su2ToSphere (g * h⁻¹)) * (berezinKernel d h : ℂ)
        ∂TauCeti.haarProb TauCeti.SU2 := by
  let L : (FuzzyV d →L[ℂ] FuzzyV d) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun S ↦ LinearMap.trace ℂ (FuzzyV d)
          ((S * fuzzyConjugation d g (highestWeightProj d) : FuzzyV d →L[ℂ] FuzzyV d) :
            FuzzyV d →ₗ[ℂ] FuzzyV d)
        map_add' := fun S₁ S₂ ↦ by simp [add_mul, ContinuousLinearMap.toLinearMap_add]
        map_smul' := fun c S ↦ by simp [ContinuousLinearMap.toLinearMap_smul] }
  rw [berezinSymbolFun_su2ToSphere]
  change L (berezinQuantOp d f) = _
  rw [berezinQuantOp_def, map_smul, smul_eq_mul,
    ← ContinuousLinearMap.integral_comp_comm L (integrable_berezinQuantOp_integrand d f),
    ← integral_const_mul]
  have h1 : (fun h : TauCeti.SU2 ↦
        (d + 1 : ℂ) * L (f (su2ToSphere h) • fuzzyConjugation d h (highestWeightProj d))) =
      fun h ↦ f (su2ToSphere h) * (berezinKernel d (h⁻¹ * g) : ℂ) := by
    funext h
    rw [map_smul, smul_eq_mul]
    have htr : LinearMap.trace ℂ (FuzzyV d)
        ((fuzzyConjugation d h (highestWeightProj d) * fuzzyConjugation d g (highestWeightProj d) :
          FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) =
        LinearMap.trace ℂ (FuzzyV d)
          ((highestWeightProj d * fuzzyConjugation d (h⁻¹ * g) (highestWeightProj d) :
            FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) := by
      have hconj : fuzzyConjugation d h (highestWeightProj d) *
          fuzzyConjugation d g (highestWeightProj d) =
          fuzzyRep d h *
            (highestWeightProj d * fuzzyConjugation d (h⁻¹ * g) (highestWeightProj d)) *
            fuzzyRep d h⁻¹ := by
        rw [fuzzyConjugation_def, fuzzyConjugation_def, fuzzyConjugation_def]
        have hmul_right : fuzzyRep d h * fuzzyRep d h⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel, map_one]
        have hhg : fuzzyRep d (h⁻¹ * g) = fuzzyRep d h⁻¹ * fuzzyRep d g := map_mul _ _ _
        have hhg' : fuzzyRep d (h⁻¹ * g)⁻¹ = fuzzyRep d g⁻¹ * fuzzyRep d h := by
          rw [mul_inv_rev, inv_inv, map_mul]
        rw [hhg, hhg']
        simp only [mul_assoc, hmul_right, mul_one]
      rw [hconj]
      have hcoe_mul :
          ((fuzzyRep d h *
              (highestWeightProj d * fuzzyConjugation d (h⁻¹ * g) (highestWeightProj d)) *
              fuzzyRep d h⁻¹ : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) =
          (((fuzzyRep d h *
              (highestWeightProj d * fuzzyConjugation d (h⁻¹ * g) (highestWeightProj d))) :
                FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) *
          ((fuzzyRep d h⁻¹ : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) := rfl
      rw [hcoe_mul, LinearMap.trace_mul_comm ℂ]
      have hcancel : (fuzzyRep d h⁻¹ : FuzzyV d →ₗ[ℂ] FuzzyV d) *
          (((fuzzyRep d h *
            (highestWeightProj d * fuzzyConjugation d (h⁻¹ * g) (highestWeightProj d))) :
              FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) =
          ((highestWeightProj d * fuzzyConjugation d (h⁻¹ * g) (highestWeightProj d) :
            FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) := by
        refine LinearMap.ext fun v ↦ ?_
        change fuzzyRep d h⁻¹ (fuzzyRep d h ((highestWeightProj d *
          fuzzyConjugation d (h⁻¹ * g) (highestWeightProj d)) v)) = _
        have hmul_inv : fuzzyRep d h⁻¹ * fuzzyRep d h = 1 := by
          rw [← map_mul, inv_mul_cancel, map_one]
        exact congrArg (fun K : FuzzyV d →L[ℂ] FuzzyV d ↦ K _) hmul_inv
      rw [hcancel]
    change (d + 1 : ℂ) * (f (su2ToSphere h) * LinearMap.trace ℂ (FuzzyV d)
      ((fuzzyConjugation d h (highestWeightProj d) * fuzzyConjugation d g (highestWeightProj d) :
        FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d)) = _
    rw [htr, ofReal_berezinKernel]
    ring
  rw [h1]
  have hsub1 := MeasureTheory.integral_mul_left_eq_self
    (μ := TauCeti.haarProb TauCeti.SU2)
    (fun h : TauCeti.SU2 ↦ f (su2ToSphere h) * (berezinKernel d (h⁻¹ * g) : ℂ)) g
  rw [← hsub1]
  have hsub2 := MeasureTheory.integral_inv_eq_self
    (fun h : TauCeti.SU2 ↦ f (su2ToSphere (g * h)) * (berezinKernel d ((g * h)⁻¹ * g) : ℂ))
    (TauCeti.haarProb TauCeti.SU2)
  rw [← hsub2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  dsimp only
  have harg : (g * h⁻¹)⁻¹ * g = h := by group
  rw [harg]

end BerezinMaps

/-! ### 2. `2 × 2` Matrix Amplification Contractivity and Berezin Kernel First Moment -/

section AmplificationAndFirstMoment

/-- Direct `2 × 2` matrix amplification contractivity of the Berezin symbol:
`‖[σ(T_{ij})]‖_{B(ℂ² ⊗ L²(S²))} ≤ ‖[T_{ij}]‖_{B(ℂ² ⊗ L(V_{d+1}))}`. -/
theorem norm_matrixFuncSpinorOp_berezinSymbol_le (d : ℕ)
    (T : Fin 2 → Fin 2 → (FuzzyV d →L[ℂ] FuzzyV d)) :
    ‖matrixFuncSpinorOp ⟨fun x i j ↦ berezinSymbolFun d (T i j) x,
      continuous_matrix fun i j ↦ (berezinSymbolFun d (T i j)).continuous⟩‖ ≤
      ‖fuzzySpinorBlockOp d T‖ := by
  refine norm_matrixFuncSpinorOp_le _ (norm_nonneg _) fun x ↦ ?_
  open scoped Matrix.Norms.L2Operator in rw [← Matrix.l2_opNorm_toEuclideanCLM]
  obtain ⟨g, rfl⟩ := su2ToSphere_surjective x
  let v : FuzzyV d := fuzzyRep d g (highestWeightVec d)
  have hv_norm : ‖v‖ = 1 := by
    rw [(isUnitary_fuzzyRep d).norm_map, norm_highestWeightVec]
  let e0 : FuzzyV d := EuclideanSpace.single (0 : Fin (d + 1)) 1
  have hr1_apply (z : FuzzyV d) (j : Fin (d + 1)) :
      InnerProductSpace.rankOne ℂ z e0 (EuclideanSpace.single j 1) = if j = 0 then z else 0 := by
    simp [InnerProductSpace.rankOne_apply, e0, EuclideanSpace.inner_single_left,
      EuclideanSpace.single, eq_comm]
  have hr1_norm (z : FuzzyV d) :
      ‖fuzzyMatEquiv d (InnerProductSpace.rankOne ℂ z e0)‖ = ‖z‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_sq_fuzzyMatEquiv]; simp [hr1_apply, apply_ite norm])
  have hr1_inner (z₁ z₂ : FuzzyV d) (S : FuzzyV d →L[ℂ] FuzzyV d) :
      ⟪fuzzyMatEquiv d (InnerProductSpace.rankOne ℂ z₁ e0),
        fuzzyLeftMul d S (fuzzyMatEquiv d (InnerProductSpace.rankOne ℂ z₂ e0))⟫_ℂ =
      ⟪z₁, S z₂⟫_ℂ := by
    rw [fuzzyLeftMul_fuzzyMatEquiv, inner_fuzzyMatEquiv_eq_trace, trace_fuzzyCLM_eq_sum]
    have hterm (r : Fin (d + 1)) :
        fuzzyMatEquiv d (ContinuousLinearMap.adjoint (InnerProductSpace.rankOne ℂ z₁ e0) *
          (S * InnerProductSpace.rankOne ℂ z₂ e0)) (r, r) =
        if r = 0 then ⟪z₁, S z₂⟫_ℂ else 0 := by
      rw [fuzzyMatEquiv_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hr1_apply]
      split_ifs with hr
      · subst hr
        have h1 : (ContinuousLinearMap.adjoint (InnerProductSpace.rankOne ℂ z₁ e0) (S z₂)) 0 =
            ⟪e0, ContinuousLinearMap.adjoint (InnerProductSpace.rankOne ℂ z₁ e0) (S z₂)⟫_ℂ := by
          simp [e0]
        rw [h1, ContinuousLinearMap.adjoint_inner_right,
          show e0 = EuclideanSpace.single 0 1 from rfl, hr1_apply z₁ 0]
        simp
      · simp
    simp_rw [hterm]
    simp
  let M : Matrix (Fin 2) (Fin 2) ℂ := fun i j ↦ berezinSymbolFun d (T i j) (su2ToSphere g)
  change ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M‖ ≤ ‖fuzzySpinorBlockOp d T‖
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  set y : EuclideanSpace ℂ (Fin 2) := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M w
  by_cases hy0 : y = 0
  · rw [hy0, norm_zero]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let φ : FuzzySpinorH d := WithLp.toLp 2 fun i : Fin 2 ↦
    fuzzyMatEquiv d (InnerProductSpace.rankOne ℂ (y i • v) e0)
  let ψ : FuzzySpinorH d := WithLp.toLp 2 fun j : Fin 2 ↦
    fuzzyMatEquiv d (InnerProductSpace.rankOne ℂ (w j • v) e0)
  have hφ_norm : ‖φ‖ = ‖y‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [φ, hr1_norm, norm_smul, hv_norm])
  have hψ_norm : ‖ψ‖ = ‖w‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [ψ, hr1_norm, norm_smul, hv_norm])
  have hinner : ⟪φ, fuzzySpinorBlockOp d T ψ⟫_ℂ = ⟪y, y⟫_ℂ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fuzzySpinorBlockOp_apply, inner_sum]
    have hyi : y i = ∑ j : Fin 2, M i j * w j := by
      simp [y, Matrix.mulVec, dotProduct]
    rw [RCLike.inner_apply, mul_comm]
    conv_rhs => arg 2; rw [hyi]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [φ, ψ]
    rw [hr1_inner]
    simp only [map_smul, inner_smul_left, inner_smul_right, M,
      berezinSymbolFun_su2ToSphere_eq_inner, v]
    ring
  have hcs : ‖y‖ ^ 2 ≤ ‖y‖ * (‖fuzzySpinorBlockOp d T‖ * ‖w‖) := by
    have h1 : ‖⟪φ, fuzzySpinorBlockOp d T ψ⟫_ℂ‖ ≤ ‖φ‖ * (‖fuzzySpinorBlockOp d T‖ * ‖ψ‖) :=
      (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((fuzzySpinorBlockOp d T).le_opNorm ψ) (norm_nonneg φ))
    rw [hinner, hφ_norm, hψ_norm, inner_self_eq_norm_sq_to_K, norm_pow,
      RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg y)] at h1
    exact h1
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  nlinarith

/-- Direct `2 × 2` matrix amplification contractivity of Berezin quantization:
`‖[σ̆(M_{ij})]‖_{B(ℂ² ⊗ L(V_{d+1}))} ≤ ‖[M_{ij}]‖_{B(ℂ² ⊗ L²(S²))}`. -/
theorem norm_fuzzySpinorBlockOp_berezinQuant_le (d : ℕ)
    (M : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ)) :
    ‖fuzzySpinorBlockOp d (fun i j ↦ berezinQuantOp d
        ⟨fun x ↦ M x i j, (continuous_apply j).comp ((continuous_apply i).comp M.continuous)⟩)‖ ≤
      ‖matrixFuncSpinorOp M‖ := by
  let B : FuzzySpinorH d →L[ℂ] FuzzySpinorH d :=
    fuzzySpinorBlockOp d (fun i j ↦ berezinQuantOp d
      ⟨fun x ↦ M x i j, (continuous_apply j).comp ((continuous_apply i).comp M.continuous)⟩)
  set C : ℝ := ‖matrixFuncSpinorOp M‖
  have hC : 0 ≤ C := norm_nonneg _
  have hM_le (x : SphereSpace) :
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x)‖ ≤ C := by
    have heq := norm_matrixFuncSpinorOp_eq_iSup M
    have hcont : Continuous fun y : SphereSpace ↦
        (open scoped Matrix.Norms.L2Operator in ‖M y‖) := by
      have hf : (fun y : SphereSpace ↦ (open scoped Matrix.Norms.L2Operator in ‖M y‖)) =
          fun y ↦ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M y)‖ := by
        funext y
        open scoped Matrix.Norms.L2Operator in exact (Matrix.l2_opNorm_toEuclideanCLM (M y)).symm
      rw [hf]
      exact ((Matrix.continuous_toEuclideanCLM (ι := Fin 2) (𝕜 := ℂ)).comp M.continuous).norm
    have hbdd : BddAbove (Set.range fun y : SphereSpace ↦
        (open scoped Matrix.Norms.L2Operator in ‖M y‖)) :=
      (isCompact_range hcont).bddAbove
    have h1 := le_ciSup hbdd x
    rw [← heq] at h1
    open scoped Matrix.Norms.L2Operator in simpa [Matrix.l2_opNorm_toEuclideanCLM] using h1
  have hquad (φ ψ : FuzzySpinorH d) :
      ‖⟪φ, B ψ⟫_ℂ‖ ≤ (C / 2) * (‖φ‖ ^ 2 + ‖ψ‖ ^ 2) := by
    let Y : Fin 2 → (FuzzyV d →L[ℂ] FuzzyV d) := fun i ↦ (fuzzyMatEquiv d).symm (φ i)
    let X : Fin 2 → (FuzzyV d →L[ℂ] FuzzyV d) := fun j ↦ (fuzzyMatEquiv d).symm (ψ j)
    have hY (i : Fin 2) : fuzzyMatEquiv d (Y i) = φ i := (fuzzyMatEquiv d).apply_symm_apply (φ i)
    have hX (j : Fin 2) : fuzzyMatEquiv d (X j) = ψ j := (fuzzyMatEquiv d).apply_symm_apply (ψ j)
    have hhs_inner (S₁ S₂ T : FuzzyV d →L[ℂ] FuzzyV d) :
        ⟪fuzzyMatEquiv d S₁, fuzzyLeftMul d T (fuzzyMatEquiv d S₂)⟫_ℂ =
          ∑ r : Fin (d + 1), ⟪S₁ (EuclideanSpace.single r 1),
            T (S₂ (EuclideanSpace.single r 1))⟫_ℂ := by
      rw [fuzzyLeftMul_fuzzyMatEquiv, inner_fuzzyMatEquiv_eq_trace, trace_fuzzyCLM_eq_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h1 : fuzzyMatEquiv d (ContinuousLinearMap.adjoint S₁ * (T * S₂)) (r, r) =
          ⟪EuclideanSpace.single r 1,
            ContinuousLinearMap.adjoint S₁ (T (S₂ (EuclideanSpace.single r 1)))⟫_ℂ := by
        simp [EuclideanSpace.inner_single_left, ContinuousLinearMap.mul_def]
      rw [h1, ContinuousLinearMap.adjoint_inner_right]
    let a (g : TauCeti.SU2) (r : Fin (d + 1)) : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 fun i : Fin 2 ↦
        ⟪fuzzyRep d g (highestWeightVec d), Y i (EuclideanSpace.single r 1)⟫_ℂ
    let b (g : TauCeti.SU2) (r : Fin (d + 1)) : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 fun j : Fin 2 ↦
        ⟪fuzzyRep d g (highestWeightVec d), X j (EuclideanSpace.single r 1)⟫_ℂ
    have hinner_eq : ⟪φ, B ψ⟫_ℂ =
        (d + 1 : ℂ) * ∫ g, ∑ r : Fin (d + 1),
          ⟪a g r, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M (su2ToSphere g)) (b g r)⟫_ℂ
            ∂TauCeti.haarProb TauCeti.SU2 := by
      have hsum : ⟪φ, B ψ⟫_ℂ =
          ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin (d + 1),
            ⟪Y i (EuclideanSpace.single r 1),
              berezinQuantOp d
                ⟨fun x ↦ M x i j,
                  (continuous_apply j).comp ((continuous_apply i).comp M.continuous)⟩
                (X j (EuclideanSpace.single r 1))⟫_ℂ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [fuzzySpinorBlockOp_apply, inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hY i, ← hX j, hhs_inner]
      rw [hsum]
      simp_rw [inner_berezinQuantOp, ← Finset.mul_sum, ContinuousMap.coe_mk]
      congr 1
      have hint_term (i j : Fin 2) (r : Fin (d + 1)) :
          Integrable (fun g : TauCeti.SU2 ↦
            M (su2ToSphere g) i j *
              ⟪Y i (EuclideanSpace.single r 1), fuzzyRep d g (highestWeightVec d)⟫_ℂ *
              ⟪fuzzyRep d g (highestWeightVec d), X j (EuclideanSpace.single r 1)⟫_ℂ)
            (TauCeti.haarProb TauCeti.SU2) :=
        (((((continuous_apply j).comp ((continuous_apply i).comp M.continuous)).comp
            continuous_su2ToSphere).mul
          ((continuous_const.inner ((continuous_fuzzyRep d).clm_apply continuous_const)))).mul
          (((continuous_fuzzyRep d).clm_apply continuous_const).inner
            continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hpush :
          (∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin (d + 1),
            ∫ g, M (su2ToSphere g) i j *
              ⟪Y i (EuclideanSpace.single r 1), fuzzyRep d g (highestWeightVec d)⟫_ℂ *
              ⟪fuzzyRep d g (highestWeightVec d), X j (EuclideanSpace.single r 1)⟫_ℂ
                ∂TauCeti.haarProb TauCeti.SU2) =
          ∫ g, ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin (d + 1),
            M (su2ToSphere g) i j *
              ⟪Y i (EuclideanSpace.single r 1), fuzzyRep d g (highestWeightVec d)⟫_ℂ *
              ⟪fuzzyRep d g (highestWeightVec d), X j (EuclideanSpace.single r 1)⟫_ℂ
                ∂TauCeti.haarProb TauCeti.SU2 := by
        rw [integral_sum_of _ fun i _ ↦ integrable_sum_of _ fun j _ ↦
            integrable_sum_of _ fun r _ ↦ hint_term i j r]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_sum_of _ fun j _ ↦ integrable_sum_of _ fun r _ ↦ hint_term i j r]
        refine Finset.sum_congr rfl fun j _ ↦
          (integral_sum_of _ fun r _ ↦ hint_term i j r).symm
      rw [hpush]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
      dsimp only
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext j
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.toEuclideanCLM_apply_apply, RCLike.inner_apply, Finset.sum_mul, a, b]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_conj_symm]
      ring
    have hcont_a : Continuous fun g : TauCeti.SU2 ↦ ∑ r : Fin (d + 1), ‖a g r‖ ^ 2 := by
      refine continuous_sum_of _ fun r _ ↦ ?_
      have ha_sq : (fun g : TauCeti.SU2 ↦ ‖a g r‖ ^ 2) =
          fun g ↦ ∑ i : Fin 2,
            ‖⟪fuzzyRep d g (highestWeightVec d), Y i (EuclideanSpace.single r 1)⟫_ℂ‖ ^ 2 := by
        funext g; simp [a, EuclideanSpace.norm_sq_eq]
      rw [ha_sq]
      exact continuous_sum_of _ fun i _ ↦
        (((continuous_fuzzyRep d).clm_apply continuous_const).inner continuous_const).norm.pow 2
    have hcont_b : Continuous fun g : TauCeti.SU2 ↦ ∑ r : Fin (d + 1), ‖b g r‖ ^ 2 := by
      refine continuous_sum_of _ fun r _ ↦ ?_
      have hb_sq : (fun g : TauCeti.SU2 ↦ ‖b g r‖ ^ 2) =
          fun g ↦ ∑ j : Fin 2,
            ‖⟪fuzzyRep d g (highestWeightVec d), X j (EuclideanSpace.single r 1)⟫_ℂ‖ ^ 2 := by
        funext g; simp [b, EuclideanSpace.norm_sq_eq]
      rw [hb_sq]
      exact continuous_sum_of _ fun j _ ↦
        (((continuous_fuzzyRep d).clm_apply continuous_const).inner continuous_const).norm.pow 2
    have hint_a : Integrable (fun g : TauCeti.SU2 ↦ ∑ r : Fin (d + 1), ‖a g r‖ ^ 2)
        (TauCeti.haarProb TauCeti.SU2) :=
      hcont_a.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_b : Integrable (fun g : TauCeti.SU2 ↦ ∑ r : Fin (d + 1), ‖b g r‖ ^ 2)
        (TauCeti.haarProb TauCeti.SU2) :=
      hcont_b.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_norm : Integrable (fun g : TauCeti.SU2 ↦
        ‖∑ r : Fin (d + 1),
          ⟪a g r, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M (su2ToSphere g)) (b g r)⟫_ℂ‖)
        (TauCeti.haarProb TauCeti.SU2) := by
      have ha_c (r : Fin (d + 1)) : Continuous fun g : TauCeti.SU2 ↦ a g r :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
          ((continuous_fuzzyRep d).clm_apply continuous_const).inner continuous_const)
      have hb_c (r : Fin (d + 1)) : Continuous fun g : TauCeti.SU2 ↦ b g r :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
          ((continuous_fuzzyRep d).clm_apply continuous_const).inner continuous_const)
      have hM_c : Continuous fun g : TauCeti.SU2 ↦
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M (su2ToSphere g)) :=
        ((Matrix.continuous_toEuclideanCLM (ι := Fin 2) (𝕜 := ℂ)).comp M.continuous).comp
          continuous_su2ToSphere
      exact ((continuous_sum_of _ fun r _ ↦
        (ha_c r).inner (hM_c.clm_apply (hb_c r))).norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt (g : TauCeti.SU2) :
        ‖∑ r : Fin (d + 1),
          ⟪a g r, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M (su2ToSphere g)) (b g r)⟫_ℂ‖ ≤
        (C / 2) * ((∑ r : Fin (d + 1), ‖a g r‖ ^ 2) + (∑ r : Fin (d + 1), ‖b g r‖ ^ 2)) := by
      calc ‖∑ r : Fin (d + 1),
            ⟪a g r, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M (su2ToSphere g)) (b g r)⟫_ℂ‖
        _ ≤ ∑ r : Fin (d + 1),
            ‖⟪a g r, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M (su2ToSphere g)) (b g r)⟫_ℂ‖ :=
          norm_sum_le _ _
        _ ≤ ∑ r : Fin (d + 1), (C / 2) * (‖a g r‖ ^ 2 + ‖b g r‖ ^ 2) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have h1 : ‖⟪a g r, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
              (M (su2ToSphere g)) (b g r)⟫_ℂ‖ ≤ C * (‖a g r‖ * ‖b g r‖) := by
            calc ‖⟪a g r, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
                    (M (su2ToSphere g)) (b g r)⟫_ℂ‖
              _ ≤ ‖a g r‖ * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
                    (M (su2ToSphere g)) (b g r)‖ :=
                norm_inner_le_norm (𝕜 := ℂ) (a g r) _
              _ ≤ ‖a g r‖ * (‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
                    (M (su2ToSphere g))‖ * ‖b g r‖) :=
                mul_le_mul_of_nonneg_left
                  ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
                    (M (su2ToSphere g))).le_opNorm (b g r)) (norm_nonneg _)
              _ ≤ ‖a g r‖ * (C * ‖b g r‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hM_le (su2ToSphere g)) (norm_nonneg _))
                  (norm_nonneg _)
              _ = C * (‖a g r‖ * ‖b g r‖) := by ring
          have ham : ‖a g r‖ * ‖b g r‖ ≤ (‖a g r‖ ^ 2 + ‖b g r‖ ^ 2) / 2 := by
            nlinarith [sq_nonneg (‖a g r‖ - ‖b g r‖)]
          nlinarith
        _ = (C / 2) * ((∑ r : Fin (d + 1), ‖a g r‖ ^ 2) + (∑ r : Fin (d + 1), ‖b g r‖ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hint_a_eq :
        (d + 1 : ℝ) * ∫ g, ∑ r : Fin (d + 1), ‖a g r‖ ^ 2 ∂TauCeti.haarProb TauCeti.SU2 =
          ‖φ‖ ^ 2 := by
      have ha_sum (g : TauCeti.SU2) :
          ∑ r : Fin (d + 1), ‖a g r‖ ^ 2 =
            ∑ i : Fin 2, ∑ r : Fin (d + 1),
              ‖⟪fuzzyRep d g (highestWeightVec d), Y i (EuclideanSpace.single r 1)⟫_ℂ‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [a, EuclideanSpace.norm_sq_eq]
      simp_rw [ha_sum]
      have hterm_int (i : Fin 2) (r : Fin (d + 1)) :
          Integrable (fun g : TauCeti.SU2 ↦
            ‖⟪fuzzyRep d g (highestWeightVec d), Y i (EuclideanSpace.single r 1)⟫_ℂ‖ ^ 2)
            (TauCeti.haarProb TauCeti.SU2) :=
        ((((continuous_fuzzyRep d).clm_apply continuous_const).inner
          continuous_const).norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_sum_of _ fun i _ ↦ integrable_sum_of _ fun r _ ↦ hterm_int i r,
        Finset.mul_sum, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_sum_of _ fun r _ ↦ hterm_int i r, Finset.mul_sum, ← hY i,
        norm_sq_fuzzyMatEquiv]
      refine Finset.sum_congr rfl fun r _ ↦ integral_norm_sq_inner_highestWeight d _
    have hint_b_eq :
        (d + 1 : ℝ) * ∫ g, ∑ r : Fin (d + 1), ‖b g r‖ ^ 2 ∂TauCeti.haarProb TauCeti.SU2 =
          ‖ψ‖ ^ 2 := by
      have hb_sum (g : TauCeti.SU2) :
          ∑ r : Fin (d + 1), ‖b g r‖ ^ 2 =
            ∑ j : Fin 2, ∑ r : Fin (d + 1),
              ‖⟪fuzzyRep d g (highestWeightVec d), X j (EuclideanSpace.single r 1)⟫_ℂ‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [b, EuclideanSpace.norm_sq_eq]
      simp_rw [hb_sum]
      have hterm_int (j : Fin 2) (r : Fin (d + 1)) :
          Integrable (fun g : TauCeti.SU2 ↦
            ‖⟪fuzzyRep d g (highestWeightVec d), X j (EuclideanSpace.single r 1)⟫_ℂ‖ ^ 2)
            (TauCeti.haarProb TauCeti.SU2) :=
        ((((continuous_fuzzyRep d).clm_apply continuous_const).inner
          continuous_const).norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_sum_of _ fun j _ ↦ integrable_sum_of _ fun r _ ↦ hterm_int j r,
        Finset.mul_sum, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_sum_of _ fun r _ ↦ hterm_int j r, Finset.mul_sum, ← hX j,
        norm_sq_fuzzyMatEquiv]
      refine Finset.sum_congr rfl fun r _ ↦ integral_norm_sq_inner_highestWeight d _
    have hd_norm : ‖(d + 1 : ℂ)‖ = (d + 1 : ℝ) := by
      rw [show (d + 1 : ℂ) = ((d + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hinner_eq, norm_mul, hd_norm]
    calc (d + 1 : ℝ) * ‖∫ g, ∑ r : Fin (d + 1),
            ⟪a g r, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M (su2ToSphere g)) (b g r)⟫_ℂ
              ∂TauCeti.haarProb TauCeti.SU2‖
      _ ≤ (d + 1 : ℝ) * ∫ g, (C / 2) *
            ((∑ r : Fin (d + 1), ‖a g r‖ ^ 2) + (∑ r : Fin (d + 1), ‖b g r‖ ^ 2))
              ∂TauCeti.haarProb TauCeti.SU2 :=
        mul_le_mul_of_nonneg_left
          ((norm_integral_le_integral_norm _).trans
            (integral_mono hint_norm ((hint_a.add hint_b).const_mul _) hpt))
          (by positivity)
      _ = (C / 2) * ((d + 1 : ℝ) * ∫ g, ∑ r : Fin (d + 1), ‖a g r‖ ^ 2
              ∂TauCeti.haarProb TauCeti.SU2 +
            (d + 1 : ℝ) * ∫ g, ∑ r : Fin (d + 1), ‖b g r‖ ^ 2
              ∂TauCeti.haarProb TauCeti.SU2) := by
        rw [integral_const_mul, integral_add hint_a hint_b]; ring
      _ = (C / 2) * (‖φ‖ ^ 2 + ‖ψ‖ ^ 2) := by rw [hint_a_eq, hint_b_eq]
  refine ContinuousLinearMap.opNorm_le_bound B hC fun ψ ↦ ?_
  by_cases hψ0 : ψ = 0
  · subst hψ0; simp
  by_cases hBψ0 : B ψ = 0
  · rw [hBψ0, norm_zero]; exact mul_nonneg hC (norm_nonneg ψ)
  let u : FuzzySpinorH d := (‖B ψ‖⁻¹ : ℂ) • B ψ
  let w : FuzzySpinorH d := (‖ψ‖⁻¹ : ℂ) • ψ
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hBψ0)]
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ0)]
  have hinner_eq : ‖⟪u, B w⟫_ℂ‖ = ‖B ψ‖ / ‖ψ‖ := by
    have h1 : ⟪u, B w⟫_ℂ = ((‖B ψ‖ / ‖ψ‖ : ℝ) : ℂ) := by
      simp only [u, w, map_smul, inner_smul_left, inner_smul_right,
        inner_self_eq_norm_sq_to_K, map_inv₀, Complex.conj_ofReal,
        RCLike.ofReal_eq_complex_ofReal]
      have hne : (‖B ψ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hBψ0
      have hψne : (‖ψ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hψ0
      push_cast
      field_simp [hne, hψne]
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hbound : ‖B ψ‖ / ‖ψ‖ ≤ C := by
    have h := hquad u w
    rw [hinner_eq, hu_norm, hw_norm] at h
    linarith
  exact (div_le_iff₀ (norm_pos_iff.mpr hψ0)).mp hbound

/-- Explicit `O(1 / √(d + 2))` first-moment bound for the Berezin kernel with respect to the
geodesic distance on `S²`. -/
theorem berezinKernel_firstMoment_le (d : ℕ) :
    ∫ g, Metric.sphericalDist northPole (su2ToSphere g) * berezinKernel d g
      ∂TauCeti.haarProb TauCeti.SU2 ≤ Real.pi / Real.sqrt (d + 2 : ℝ) := by
  have hmap_eq :
      ∫ g, Metric.sphericalDist northPole (su2ToSphere g) * berezinKernel d g
        ∂TauCeti.haarProb TauCeti.SU2 =
      ∫ x, Metric.sphericalDist northPole x *
        ((d + 1 : ℝ) * ((1 + x.1 2) / 2) ^ d) ∂sphereMeasure := by
    have hcont : Continuous fun x : SphereSpace ↦
        Metric.sphericalDist northPole x * ((d + 1 : ℝ) * ((1 + x.1 2) / 2) ^ d) :=
      (Metric.continuous_sphericalDist.comp (continuous_const.prodMk continuous_id)).mul
        (continuous_const.mul ((((continuous_const.add
          ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val)).div_const 2).pow
            d)))
    rw [integral_sphereMeasure_eq_haar hcont]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    dsimp only
    rw [berezinKernel_eq_pow]
    congr 2
    have hinner : ⟪(northPole : EuclideanSpace ℝ (Fin 3)),
        (su2ToSphere g : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
        (su2ToSphere g : EuclideanSpace ℝ (Fin 3)) 2 := by
      rw [coe_northPole, EuclideanSpace.inner_single_left]; simp
    rw [hinner]
  rw [hmap_eq]
  set c : ℝ := Real.pi / Real.sqrt (d + 2 : ℝ)
  have hc_pos : 0 < c := by positivity
  have hpt (x : SphereSpace) :
      Metric.sphericalDist northPole x * ((d + 1 : ℝ) * ((1 + x.1 2) / 2) ^ d) ≤
        ((Real.pi ^ 2 / (2 * c)) * (1 - (x.1 2 + 1) / 2) + c / 2) *
          ((d + 1 : ℝ) * ((x.1 2 + 1) / 2) ^ d) := by
    set θ : ℝ := Metric.sphericalDist northPole x
    set t : ℝ := (x.1 2 + 1) / 2
    have hθ0 : 0 ≤ θ := Metric.sphericalDist_nonneg _ _
    have hθpi : θ ≤ Real.pi := Metric.sphericalDist_le_pi _ _
    have hcos : Real.cos θ = x.1 2 := by
      rw [Metric.cos_sphericalDist, coe_northPole, EuclideanSpace.inner_single_left]; simp
    have hsin_sq : 1 - t = Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring, hcos] at h1
      have h2 := Real.sin_sq_add_cos_sq (θ / 2)
      dsimp only [t]
      linarith
    have hjordan : θ / Real.pi ≤ Real.sin (θ / 2) := by
      have h := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ Real.pi / 2)
      rwa [show 2 / Real.pi * (θ / 2) = θ / Real.pi by ring] at h
    have hθ_sq : θ ^ 2 ≤ Real.pi ^ 2 * (1 - t) := by
      have hsq : (θ / Real.pi) ^ 2 ≤ Real.sin (θ / 2) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hθ0 Real.pi_pos.le) hjordan 2
      rw [← hsin_sq, div_pow] at hsq
      exact ((div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mp hsq).trans_eq (mul_comm _ _)
    have hquad : θ ≤ (1 / (2 * c)) * θ ^ 2 + c / 2 := by
      have h0 : 0 ≤ (θ - c) ^ 2 := sq_nonneg _
      have h2c : 0 < 2 * c := by positivity
      have hmul : 2 * c * θ ≤ θ ^ 2 + c ^ 2 := by nlinarith
      rw [show (1 / (2 * c)) * θ ^ 2 + c / 2 = (θ ^ 2 + c ^ 2) / (2 * c) by
        field_simp [hc_pos.ne']]
      exact (le_div_iff₀ h2c).mpr (by linarith)
    have hθ_le : θ ≤ (Real.pi ^ 2 / (2 * c)) * (1 - t) + c / 2 := by
      have h1 : (1 / (2 * c)) * θ ^ 2 ≤ (1 / (2 * c)) * (Real.pi ^ 2 * (1 - t)) :=
        mul_le_mul_of_nonneg_left hθ_sq (by positivity)
      rw [show (1 / (2 * c)) * (Real.pi ^ 2 * (1 - t)) =
        (Real.pi ^ 2 / (2 * c)) * (1 - t) by ring] at h1
      linarith
    have ht_nonneg : 0 ≤ t := by
      have hx : -1 ≤ x.1 2 := by
        have h := abs_le.mp (show |x.1 2| ≤ 1 by
          have h1 : ‖x.1 2‖ ≤ ‖x.1‖ := PiLp.norm_apply_le x.1 2
          rw [mem_sphere_zero_iff_norm.mp x.2, Real.norm_eq_abs] at h1
          exact h1)
        exact h.1
      dsimp only [t]; linarith
    have hd_nonneg : 0 ≤ (d + 1 : ℝ) * t ^ d := by positivity
    rw [show (1 + x.1 2) / 2 = t by dsimp only [t]; ring]
    exact mul_le_mul_of_nonneg_right hθ_le hd_nonneg
  have hcontL : Continuous fun x : SphereSpace ↦
      Metric.sphericalDist northPole x * ((d + 1 : ℝ) * ((1 + x.1 2) / 2) ^ d) :=
    (Metric.continuous_sphericalDist.comp (continuous_const.prodMk continuous_id)).mul
      (continuous_const.mul ((((continuous_const.add
        ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val)).div_const 2).pow
          d)))
  have hcontR : Continuous fun x : SphereSpace ↦
      ((Real.pi ^ 2 / (2 * c)) * (1 - (x.1 2 + 1) / 2) + c / 2) *
        ((d + 1 : ℝ) * ((x.1 2 + 1) / 2) ^ d) := by
    have ht : Continuous fun x : SphereSpace ↦ (x.1 2 + 1) / 2 :=
      (((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val).add
        continuous_const).div_const 2
    exact ((continuous_const.mul (continuous_const.sub ht)).add continuous_const).mul
      (continuous_const.mul (ht.pow d))
  have hmono := integral_mono (μ := sphereMeasure)
    (hcontL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hcontR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hpt
  have hbeta : sphereMeasure.map (fun x : SphereSpace ↦ (x.1 2 + 1) / 2) =
      ProbabilityTheory.betaMeasure 1 1 := by
    have h := TauCeti.Probability.map_add_one_div_two_eval_uniformSphereMeasure
      (ι := Fin 3) (2 : Fin 3)
    have hcard : ((Fintype.card (Fin 3) : ℝ) - 1) / 2 = 1 := by norm_num
    rw [hcard] at h
    exact h
  have hpow_int (k : ℕ) :
      ∫ x, ((x.1 2 + 1) / 2) ^ k ∂sphereMeasure = ((k + 1 : ℝ))⁻¹ := by
    have ht_meas : Measurable (fun x : SphereSpace ↦ (x.1 2 + 1) / 2) :=
      ((((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val).add
        continuous_const).div_const 2).measurable
    have h1 := MeasureTheory.integral_map (μ := sphereMeasure) ht_meas.aemeasurable
      (continuous_pow k).aestronglyMeasurable
    rw [hbeta] at h1
    rw [← h1, TauCeti.Probability.integral_pow_betaMeasure_eq_prod zero_lt_one zero_lt_one]
    have hprod : (∏ i ∈ Finset.range k, ((1 : ℝ) + (i : ℝ)) / ((1 : ℝ) + (1 : ℝ) + (i : ℝ))) =
        ((k + 1 : ℝ))⁻¹ := by
      clear h1
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ih]
        have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
        have hm2 : (m + 1 + 1 : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hm1, hm2]
        ring
    exact hprod
  have hRHS_eq :
      ∫ x, ((Real.pi ^ 2 / (2 * c)) * (1 - (x.1 2 + 1) / 2) + c / 2) *
          ((d + 1 : ℝ) * ((x.1 2 + 1) / 2) ^ d) ∂sphereMeasure = c := by
    have hsplit : (fun x : SphereSpace ↦
          ((Real.pi ^ 2 / (2 * c)) * (1 - (x.1 2 + 1) / 2) + c / 2) *
            ((d + 1 : ℝ) * ((x.1 2 + 1) / 2) ^ d)) =
        fun x ↦
          (((Real.pi ^ 2 / (2 * c) + c / 2) * (d + 1 : ℝ)) * ((x.1 2 + 1) / 2) ^ d) +
          (-((Real.pi ^ 2 / (2 * c)) * (d + 1 : ℝ)) * ((x.1 2 + 1) / 2) ^ (d + 1)) := by
      funext x
      rw [pow_succ]
      ring
    have hint_pow (k : ℕ) : Integrable (fun x : SphereSpace ↦ ((x.1 2 + 1) / 2) ^ k)
        sphereMeasure :=
      (((((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val).add
        continuous_const).div_const 2).pow k).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hsplit, integral_add ((hint_pow d).const_mul _) ((hint_pow (d + 1)).const_mul _),
      integral_const_mul, integral_const_mul, hpow_int d, hpow_int (d + 1)]
    have hd1 : (d + 1 : ℝ) ≠ 0 := by positivity
    have hd2 : (d + 2 : ℝ) ≠ 0 := by positivity
    have hsq_c : Real.sqrt (d + 2 : ℝ) ^ 2 = (d + 2 : ℝ) := Real.sq_sqrt (by positivity)
    have hsr : Real.sqrt (d + 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [c]
    push_cast
    field_simp [hd1, hd2, hsr, Real.pi_pos.ne']
    nlinarith [hsq_c]
  exact hmono.trans_eq hRHS_eq

/-- The first moment of the Berezin kernel against the geodesic distance on `S²` converges to `0`
as `d → ∞`. -/
theorem tendsto_berezinKernel_firstMoment :
    Tendsto (fun d : ℕ ↦
      ∫ g, Metric.sphericalDist northPole (su2ToSphere g) * berezinKernel d g
        ∂TauCeti.haarProb TauCeti.SU2)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun d ↦ integral_nonneg fun g ↦
      mul_nonneg (Metric.sphericalDist_nonneg _ _) (berezinKernel_nonneg d g))
    berezinKernel_firstMoment_le ?_
  have h1 : Tendsto (fun d : ℕ ↦ Real.sqrt ((d : ℝ) + 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.pi)).mul
    (tendsto_inv_atTop_zero.comp h1)

end AmplificationAndFirstMoment

end

end Papers.arxiv_2005_08544
