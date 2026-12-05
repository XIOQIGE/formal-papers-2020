module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achilles D. Speliotopoulos, "Constrained
   Dynamics: Generalized Lie Symmetries, Singular Lagrangians, and the Passage to Hamiltonian
   Mechanics", arXiv:2006.02614 (v1), https://arxiv.org/abs/2006.02614, DOI:
   https://doi.org/10.1088/2399-6528/ab923c. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_02614.ConformalReparamParticle

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Conformal and Time-Reparametrization Invariant Particle `S₃`: Dynamics and Hamiltonian Passage

Formalization of the dynamics, symmetry algebra `Sym`, SOELVF classification, canonical
Hamiltonian passage, Erratum V.C.1, and Euclidean witness of Section V.C
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`, lines 2948–2986) of `arXiv:2006.02614v1`,
continuing `ConformalReparamParticle`, under standard Lean axioms.

## Main declarations

- **Vanishing energy `E = 0` and first-order constraints**:
  `lagrangianLinearEnergy_conformalReparamLagrangian`,
  `fderiv_lagrangianLinearEnergy_conformalReparamLagrangian`,
  `solvfForceForm_conformalReparamLagrangian`, `firstOrderConstraintSet_conformalReparamLagrangian`.
- **`X_L`, `X̄_L = 0`, and SOELVF classification**: `reparamSolvf`,
  `isEnergySolutionOn_reparamSolvf`, `lieBracket_reparamSolvf_reparamVertNull₁`,
  `lieBracket_reparamSolvf_reparamVertNull₂`, `not_isVertNullNormalizerOn_reparamSolvf`,
  `reparamSolvfBar`, `isEulerLagrangeEnergySolutionOn_reparamSolvfBar`,
  `isEulerLagrangeEnergySolutionOn_reparam_soelvf`, `reparam_soelvf_iff`.
- **Symmetry algebra `Sym`**: `isSymmetryGeneratorOn_reparamHorizNull₁`,
  `isSymmetryGeneratorOn_reparamHorizNull₂`, `reparamHorizNull_linearIndependent`,
  `lieBracket_reparamHorizNull`, `isVertNullInvariantFunOn_neg_inv_norm`.
- **Hamiltonian passage, Erratum V.C.1, and Euclidean witness**: `reparamHamC`,
  `reparamPrimaryConstraint₁`, `reparamPrimaryConstraint₁_def`, `reparamPrimaryConstraint₂`,
  `reparamPrimaryConstraint₂_def`, `image_linearLegendreMap_conformalReparamLagrangian`,
  `reparamConstraintFactor₁`, `reparamConstraintFactor₁_def`, `reparamConstraintFactor₂`,
  `reparamConstraintFactor₂_def`, `reparamProjVec₁`, `reparamProjVec₂`,
  `fderiv_linearLegendreMap_reparamHorizNull₁`, `fderiv_linearLegendreMap_reparamHorizNull₂`,
  `reparamProjVec₂_typo_counterexample`, `reparamTotalHamiltonian`,
  `reparam_soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian`,
  `conformalReparamParticle_witness`.

## Source correspondence

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`), Section V.C
(lines 2948–2986):
- `E = 0`, `P_L^{[1]}`, `X_L`, `X̄_L = 0`, SOELVF, and `Sym` (lines 2948–2962).
- `H_C = 0`, `P_{(1,2)}`, `π_{(1,2)}`, `γ₀^{1,2}`, and `H_T` (lines 2964–2985).

## Formalization notes

- **Erratum V.C.1** (`CombConDyn_JOPC_PublishedVersion_20200519.tex`, lines 2971–2974): for
  `P_{(2)} = d(FL)(U^q_{(2)}) = π_{(2)}^♯ = (2 m |q|)⁻¹ X_{γ₀²}`, the printed formula writes
  `(q / m) p · ∂_q - (p^2 / m) \widehat{|q|} · ∂_p`, omitting the norm around `q` in the first
  component and placing the unit-vector hat over `|q|` instead of `q` in the second component.
  `reparamProjVec₂` gives the exact pushforward `((‖q‖ / m) • p^♯, -(‖p‖^2 / m) • q̂^♭)`, proved
  in `fderiv_linearLegendreMap_reparamHorizNull₂`, while `reparamProjVec₂_typo_counterexample`
  refutes the literal printed typos on `EuclideanSpace ℝ (Fin 3)`.
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

/-! ### 1. Vanishing Energy `E = 0` and First-Order Constraints -/

section EnergyAndConstraints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem eq_one_of_mem_domain {s : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) : s = 1 := by
  have hs_pos : 0 < s := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle (inner_angularProj_nonneg u.1 u.2),
      ((mem_conformalReparamDomain_iff s u).mp hu).2]
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> linarith

/-- Vanishing linear energy `E(u) = 0` on `conformalReparamDomain s` (line 2948). -/
theorem lagrangianLinearEnergy_conformalReparamLagrangian {s m : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    lagrangianLinearEnergy (conformalReparamLagrangian s m) u = 0 := by
  rw [lagrangianLinearEnergy_def, linearLegendreMap_conformalReparamLagrangian hs hu,
    smul_apply, innerSL_apply_apply, smul_eq_mul, inner_unitAngularVel_snd hs hu,
    conformalReparamLagrangian_apply]
  have hs1 : s = 1 := eq_one_of_mem_domain hs hu
  have hnq : ‖u.1‖ ≠ 0 := norm_ne_zero_iff.mpr ((mem_conformalReparamDomain_iff s u).mp hu).1
  field_simp [hnq]
  rw [hs1]; ring

theorem fderiv_lagrangianLinearEnergy_conformalReparamLagrangian {s m : ℝ} (hs : s ^ 2 = 1)
    {u : E × E} (hu : u ∈ conformalReparamDomain s) :
    fderiv ℝ (lagrangianLinearEnergy (conformalReparamLagrangian s m)) u = 0 := by
  have hev : lagrangianLinearEnergy (conformalReparamLagrangian (E := E) s m) =ᶠ[𝓝 u]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_conformalReparamDomain s).mem_nhds hu] with x hx
    exact lagrangianLinearEnergy_conformalReparamLagrangian hs hx
  rw [hev.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u).fderiv]

theorem solvfForceForm_conformalReparamLagrangian {s m : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    solvfForceForm (conformalReparamLagrangian s m) u = 0 := by
  have hev :
      (fun q ↦ lagrangianLinearEnergy (conformalReparamLagrangian (E := E) s m) (q, u.2)) =ᶠ[𝓝 u.1]
        fun _ ↦ (0 : ℝ) := by
    filter_upwards [((isOpen_conformalReparamDomain s).preimage
      (continuous_id.prodMk continuous_const)).mem_nhds hu] with q hq
    exact lagrangianLinearEnergy_conformalReparamLagrangian hs hq
  ext δq
  rw [solvfForceForm_apply, hev.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u.1).fderiv,
    lagrangianForceBilin_conformalReparamLagrangian hs hu, zero_apply, zero_apply, zero_apply,
    add_zero]

/-- Absence of first-order Lagrangian constraints: `P_L^{[1]} = U_3` (line 2949). -/
theorem firstOrderConstraintSet_conformalReparamLagrangian {s m : ℝ} (hs : s ^ 2 = 1) :
    firstOrderConstraintSet (conformalReparamLagrangian (E := E) s m) (conformalReparamDomain s) =
      conformalReparamDomain s := by
  ext u
  simp only [mem_firstOrderConstraintSet_iff, and_iff_left_iff_imp]
  intro hu c _
  rw [solvfForceForm_conformalReparamLagrangian hs hu, zero_apply]

end EnergyAndConstraints

/-! ### 2. `X_L`, `X̄_L = 0`, and SOELVF Classification -/

section VectorFieldsAndSOELVF
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Candidate second-order solution `X_L(q, v) = (v, 0)` of the energy equation (line 2950). -/
def reparamSolvf (u : E × E) : E × E := (u.2, 0)
omit [InnerProductSpace ℝ E] in
theorem reparamSolvf_def (u : E × E) : reparamSolvf u = (u.2, 0) := by rfl
omit [InnerProductSpace ℝ E] in
@[simp, grind =] theorem reparamSolvf_apply (u : E × E) : reparamSolvf u = (u.2, 0) := by rfl

private noncomputable def reparamSolvfCLM : (E × E) →L[ℝ] (E × E) :=
  (ContinuousLinearMap.snd ℝ E E).prod 0

private theorem reparamSolvf_eq_clm :
    (reparamSolvf : E × E → E × E) = reparamSolvfCLM := by
  ext <;> rfl

theorem contDiffOn_reparamSolvf (s : ℝ) :
    ContDiffOn ℝ ∞ (reparamSolvf (E := E)) (conformalReparamDomain s) := by
  rw [reparamSolvf_eq_clm]
  exact (reparamSolvfCLM (E := E)).contDiff.contDiffOn

theorem reparamSolvf_mem_omegaLKer {s m : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    reparamSolvf u ∈ omegaLKer (conformalReparamLagrangian s m) u := by
  have hL2 : ContDiffAt ℝ 2 (conformalReparamLagrangian (E := E) s m) u :=
    ((contDiffOn_conformalReparamLagrangian s m).contDiffAt
      ((isOpen_conformalReparamDomain s).mem_nhds hu)).of_le (by simp)
  refine (mem_omegaLKer_iff hL2).mpr ⟨mem_hessianKer_iff.mpr (ContinuousLinearMap.ext fun w ↦ ?_),
    fun w ↦ ?_⟩
  · rw [reparamSolvf_apply, lagrangianHessian_conformalReparamLagrangian hs hu,
      conformalReparamProjector_snd hs hu, map_zero, smul_zero, zero_apply]
  · simp [lagrangianForceBilin_conformalReparamLagrangian hs hu]

theorem constraintOneForm_reparamSolvf {s m : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    constraintOneForm (conformalReparamLagrangian s m) reparamSolvf u = 0 := by
  ext v
  rw [constraintOneForm_apply, fderiv_lagrangianLinearEnergy_conformalReparamLagrangian hs hu,
    zero_apply, zero_sub, ← omegaLFlat_apply,
    mem_omegaLKer_iff_flat.mp (reparamSolvf_mem_omegaLKer hs hu), zero_apply, neg_zero]
  rfl

theorem isEnergySolutionOn_reparamSolvf {s m : ℝ} (hs : s ^ 2 = 1) :
    IsEnergySolutionOn (conformalReparamLagrangian (E := E) s m) (conformalReparamDomain s)
      reparamSolvf :=
  isEnergySolutionOn_iff.mpr fun _ hu ↦
    constraintOneForm_reparamSolvf hs (mem_firstOrderConstraintSet_iff.mp hu).1

theorem lieBracket_reparamSolvf_reparamVertNull₁ {s : ℝ} {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    VectorField.lieBracket ℝ reparamSolvf reparamVertNull₁ u =
      (-radialUnit u.1, ‖u.1‖⁻¹ • angularProj u.1 u.2) := by
  have hG1 : HasFDerivAt (reparamVertNull₁ (E := E))
      ((0 : (E × E) →L[ℝ] E).prod
        ((‖u.1‖⁻¹ • angularProj u.1).comp (ContinuousLinearMap.fst ℝ E E))) u :=
    ((hasFDerivAt_const (0 : E) u).prodMk
      ((hasFDerivAt_radialUnit ((mem_conformalReparamDomain_iff s u).mp hu).1).comp u
        hasFDerivAt_fst)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall reparamVertNull₁_apply)
  rw [VectorField.lieBracket, hG1.fderiv, reparamSolvf_eq_clm, (reparamSolvfCLM (E := E)).fderiv]
  ext <;> simp [reparamSolvfCLM, reparamVertNull₁_apply]

theorem lieBracket_reparamSolvf_reparamVertNull₂ {s : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    VectorField.lieBracket ℝ reparamSolvf (reparamVertNull₂ s) u =
      (-unitAngularVel s u,
        -(Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ) / ‖u.1‖) • radialUnit u.1) := by
  have hG2 : HasFDerivAt (reparamVertNull₂ (E := E) s)
      ((0 : (E × E) →L[ℝ] E).prod
        (((-‖u.1‖⁻¹ • ((innerSL ℝ (unitAngularVel s u)).smulRight (radialUnit u.1) +
              ((Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ))⁻¹ *
                  ⟪radialUnit u.1, u.2⟫_ℝ) •
                conformalReparamProjector s u))).comp (ContinuousLinearMap.fst ℝ E E) +
          (((Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ))⁻¹ •
              conformalReparamProjector s u).comp (ContinuousLinearMap.snd ℝ E E)))) u :=
    ((hasFDerivAt_const (0 : E) u).prodMk
      (hasFDerivAt_unitAngularVel hs hu)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (reparamVertNull₂_apply s))
  rw [VectorField.lieBracket, hG2.fderiv, reparamSolvf_eq_clm, (reparamSolvfCLM (E := E)).fderiv]
  ext
  · simp [reparamSolvfCLM, reparamVertNull₂_apply]
  · simp only [Prod.snd_sub, ContinuousLinearMap.prod_apply, zero_apply, neg_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      reparamSolvfCLM, reparamVertNull₂_apply, map_zero, add_zero, sub_zero, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      conformalReparamProjector_snd hs hu, smul_zero, inner_unitAngularVel_snd hs hu, neg_smul]
    rw [smul_smul, mul_comm, ← div_eq_mul_inv]

theorem lieBracket_reparamSolvf_reparamVertNull₁_add_mem {s m : ℝ} (hs : s ^ 2 = 1) (hm : m ≠ 0)
    {u : E × E} (hu : u ∈ conformalReparamDomain s) :
    VectorField.lieBracket ℝ reparamSolvf reparamVertNull₁ u + reparamHorizNull₁ u ∈
      vertNullSubspace (conformalReparamLagrangian s m) u := by
  rw [lieBracket_reparamSolvf_reparamVertNull₁ hu, reparamHorizNull₁_apply,
    mem_vertNullSubspace_iff, hessianKer_conformalReparamLagrangian hs hm hu]
  refine ⟨by simp, ?_⟩
  simp only [Prod.snd_add, add_zero]
  have hpu : angularProj u.1 u.2 =
      Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ) • unitAngularVel s u := by
    rw [unitAngularVel_apply, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr ((mem_conformalReparamDomain_iff s u).mp hu).2).ne',
      one_smul]
  rw [hpu, smul_smul]
  exact Submodule.mem_sup_right
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))

theorem lieBracket_reparamSolvf_reparamVertNull₂_add_mem {s m : ℝ} (hs : s ^ 2 = 1) (hm : m ≠ 0)
    {u : E × E} (hu : u ∈ conformalReparamDomain s) :
    VectorField.lieBracket ℝ reparamSolvf (reparamVertNull₂ s) u + reparamHorizNull₂ s u ∈
      vertNullSubspace (conformalReparamLagrangian s m) u := by
  rw [lieBracket_reparamSolvf_reparamVertNull₂ hs hu, reparamHorizNull₂_apply,
    mem_vertNullSubspace_iff, hessianKer_conformalReparamLagrangian hs hm hu]
  refine ⟨by simp, ?_⟩
  simp only [Prod.snd_add, add_zero]
  exact Submodule.mem_sup_left
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))

theorem not_mem_vertNullSubspace_lieBracket_reparamSolvf_reparamVertNull₁ {s m : ℝ} {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    VectorField.lieBracket ℝ reparamSolvf reparamVertNull₁ u ∉
      vertNullSubspace (conformalReparamLagrangian s m) u := by
  rw [lieBracket_reparamSolvf_reparamVertNull₁ hu, mem_vertNullSubspace_iff]
  intro ⟨h0, _⟩
  exact radialUnit_ne_zero ((mem_conformalReparamDomain_iff s u).mp hu).1 (neg_eq_zero.mp h0)

theorem not_mem_vertNullSubspace_lieBracket_reparamSolvf_reparamVertNull₂ {s m : ℝ} (hs : s ^ 2 = 1)
    {u : E × E} (hu : u ∈ conformalReparamDomain s) :
    VectorField.lieBracket ℝ reparamSolvf (reparamVertNull₂ s) u ∉
      vertNullSubspace (conformalReparamLagrangian s m) u := by
  rw [lieBracket_reparamSolvf_reparamVertNull₂ hs hu, mem_vertNullSubspace_iff]
  intro ⟨h0, _⟩
  exact unitAngularVel_ne_zero hs hu (neg_eq_zero.mp h0)

/-- `reparamSolvf` fails to normalize `G` whenever `conformalReparamDomain s` is nonempty. -/
theorem not_isVertNullNormalizerOn_reparamSolvf {s m : ℝ} (hs : s ^ 2 = 1) (hm : m ≠ 0)
    (hne : (conformalReparamDomain (E := E) s).Nonempty) :
    ¬IsVertNullNormalizerOn (conformalReparamLagrangian (E := E) s m)
        (conformalReparamDomain s) reparamSolvf := by
  intro hnorm
  rcases hne with ⟨u, hu⟩
  have hmem := (isVertNullNormalizerOn_iff.mp hnorm).2.2 reparamVertNull₁
    ((contDiffOn_reparamVertNull₁ s).differentiableOn (by simp))
    (isVertNullSectionOn_reparamVertNull₁ hs hm) u hu
  exact not_mem_vertNullSubspace_lieBracket_reparamSolvf_reparamVertNull₁ hu hmem

/-- Canonical Euler–Lagrange energy solution `X̄_L = 0` for the fully constrained system `S₃`
(line 2956). -/
def reparamSolvfBar : E × E → E × E := 0
omit [InnerProductSpace ℝ E] in
theorem reparamSolvfBar_def : (reparamSolvfBar : E × E → E × E) = 0 := by rfl
omit [InnerProductSpace ℝ E] in
@[simp, grind =] theorem reparamSolvfBar_apply (u : E × E) :
    (reparamSolvfBar : E × E → E × E) u = 0 := by rfl

theorem constraintOneForm_reparamSolvfBar {s m : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    constraintOneForm (conformalReparamLagrangian s m) reparamSolvfBar u = 0 := by
  ext v
  rw [constraintOneForm_apply, fderiv_lagrangianLinearEnergy_conformalReparamLagrangian hs hu,
    zero_apply, zero_sub, ← omegaLFlat_apply, reparamSolvfBar_apply, (omegaLFlat _ u).map_zero,
    zero_apply, neg_zero]
  rfl

theorem isEnergySolutionOn_reparamSolvfBar {s m : ℝ} (hs : s ^ 2 = 1) :
    IsEnergySolutionOn (conformalReparamLagrangian (E := E) s m) (conformalReparamDomain s)
      reparamSolvfBar :=
  isEnergySolutionOn_iff.mpr fun _ hu ↦
    constraintOneForm_reparamSolvfBar hs (mem_firstOrderConstraintSet_iff.mp hu).1

theorem isVertNullNormalizerOn_reparamSolvfBar (s m : ℝ) :
    IsVertNullNormalizerOn (conformalReparamLagrangian (E := E) s m) (conformalReparamDomain s)
      reparamSolvfBar :=
  isVertNullNormalizerOn_iff.mpr
    ⟨isOpen_conformalReparamDomain s, differentiableOn_const 0, fun _ _ _ _ _ ↦ by
      rw [reparamSolvfBar_def, VectorField.lieBracket_zero_left]
      exact Submodule.zero_mem _⟩

theorem isEulerLagrangeEnergySolutionOn_reparamSolvfBar {s m : ℝ} (hs : s ^ 2 = 1) :
    IsEulerLagrangeEnergySolutionOn (conformalReparamLagrangian (E := E) s m)
      (conformalReparamDomain s) reparamSolvfBar :=
  isEulerLagrangeEnergySolutionOn_iff.mpr
    ⟨isOpen_conformalReparamDomain s, differentiableOn_const 0,
      isEnergySolutionOn_reparamSolvfBar hs,
      fun _ _ _ _ _ ↦ by rw [reparamSolvfBar_def, VectorField.lieBracket_zero_right]; simp⟩

/-- Forward SOELVF theorem for `S₃` (lines 2956–2960): any `u₁ • U^q_{(1)} + u₂ • U^q_{(2)} + G₀`
with `u₁, u₂ ∈ F̄` and `G₀ ∈ G` is an Euler–Lagrange energy solution normalizing `G`. -/
theorem isEulerLagrangeEnergySolutionOn_reparam_soelvf {s m : ℝ} (hs : s ^ 2 = 1) (hm : m ≠ 0)
    {u₁ u₂ : E × E → ℝ} {G₀ : E × E → E × E}
    (hu₁_diff : DifferentiableOn ℝ u₁ (conformalReparamDomain s))
    (hu₂_diff : DifferentiableOn ℝ u₂ (conformalReparamDomain s))
    (hu₁_inv : IsVertNullInvariantFunOn (conformalReparamLagrangian s m)
      (conformalReparamDomain s) u₁)
    (hu₂_inv : IsVertNullInvariantFunOn (conformalReparamLagrangian s m)
      (conformalReparamDomain s) u₂)
    (hG₀_diff : DifferentiableOn ℝ G₀ (conformalReparamDomain s))
    (hG₀ : IsVertNullSectionOn (conformalReparamLagrangian s m) (conformalReparamDomain s) G₀) :
    let X_EL := fun x ↦ u₁ x • reparamHorizNull₁ x + u₂ x • reparamHorizNull₂ s x + G₀ x
    IsEnergySolutionOn (conformalReparamLagrangian s m) (conformalReparamDomain s) X_EL ∧
      IsVertNullNormalizerOn (conformalReparamLagrangian s m) (conformalReparamDomain s) X_EL ∧
      IsEulerLagrangeEnergySolutionOn (conformalReparamLagrangian s m)
        (conformalReparamDomain s) X_EL := by
  intro X_EL
  have hmain := isEnergySolutionOn_and_isVertNullNormalizerOn_soelvf
    (isOpen_conformalReparamDomain s) ((contDiffOn_conformalReparamLagrangian s m).of_le (by simp))
    (Xbar := (reparamSolvfBar : E × E → E × E)) (G₀ := G₀)
    (P := ![reparamHorizNull₁, reparamHorizNull₂ s]) (u_coeff := ![u₁, u₂])
    (differentiableOn_const 0) (isEnergySolutionOn_reparamSolvfBar hs)
    (isVertNullNormalizerOn_reparamSolvfBar s m)
    (fun i ↦ by
      fin_cases i
      · exact (contDiffOn_reparamHorizNull₁ s).differentiableOn (by simp)
      · exact (contDiffOn_reparamHorizNull₂ s).differentiableOn (by simp))
    (fun i ↦ by
      fin_cases i
      · exact isOmegaLBarKerSectionOn_reparamHorizNull₁ hs hm
      · exact isOmegaLBarKerSectionOn_reparamHorizNull₂ hs hm)
    (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> assumption)
    hG₀_diff hG₀
  have hXeq : (reparamSolvfBar + (fun x ↦ ∑ k : Fin 2, (![u₁, u₂] k x) •
      ![reparamHorizNull₁, reparamHorizNull₂ s] k x) + G₀) = X_EL := funext fun x ↦ by
    simp [X_EL, Fin.sum_univ_two]
  simpa only [hXeq] using hmain

private noncomputable def innerDualFun₁ : E × E → StrongDual ℝ E :=
  fun x ↦ innerSL ℝ (radialUnit x.1)

private noncomputable def innerDualFun₂ (s : ℝ) : E × E → StrongDual ℝ E :=
  fun x ↦ innerSL ℝ (unitAngularVel s x)

private theorem differentiableOn_innerDualFun₁ (s : ℝ) :
    DifferentiableOn ℝ (innerDualFun₁ (E := E)) (conformalReparamDomain s) := fun x hx ↦
  (((innerSL ℝ : E →L[ℝ] StrongDual ℝ E).hasFDerivAt.comp x
    ((hasFDerivAt_radialUnit ((mem_conformalReparamDomain_iff s x).mp hx).1).comp x
      hasFDerivAt_fst)).differentiableAt).differentiableWithinAt

private theorem differentiableOn_innerDualFun₂ {s : ℝ} (hs : s ^ 2 = 1) :
    DifferentiableOn ℝ (innerDualFun₂ (E := E) s) (conformalReparamDomain s) := fun x hx ↦
  (((innerSL ℝ : E →L[ℝ] StrongDual ℝ E).hasFDerivAt.comp x
    (hasFDerivAt_unitAngularVel hs hx)).differentiableAt).differentiableWithinAt

/-- Converse and uniqueness of the SOELVF classification for `S₃` (lines 2956–2960). -/
theorem reparam_soelvf_iff [FiniteDimensional ℝ E] {s m : ℝ} (hs : s ^ 2 = 1) (hm : m ≠ 0)
    {Y_EL : E × E → E × E} (hY_diff : DifferentiableOn ℝ Y_EL (conformalReparamDomain s))
    (hY_ker : ∀ u ∈ conformalReparamDomain s,
      Y_EL u ∈ omegaLKer (conformalReparamLagrangian s m) u) :
    IsVertNullNormalizerOn (conformalReparamLagrangian s m) (conformalReparamDomain s) Y_EL ↔
      ∃ u₁ u₂ : E × E → ℝ,
        DifferentiableOn ℝ u₁ (conformalReparamDomain s) ∧
        DifferentiableOn ℝ u₂ (conformalReparamDomain s) ∧
        IsVertNullInvariantFunOn (conformalReparamLagrangian s m) (conformalReparamDomain s) u₁ ∧
        IsVertNullInvariantFunOn (conformalReparamLagrangian s m) (conformalReparamDomain s) u₂ ∧
        VertNullEquivOn (conformalReparamLagrangian s m) (conformalReparamDomain s) Y_EL
          (fun x ↦ u₁ x • reparamHorizNull₁ x + u₂ x • reparamHorizNull₂ s x) ∧
        ∀ v₁ v₂ : E × E → ℝ,
          VertNullEquivOn (conformalReparamLagrangian s m) (conformalReparamDomain s) Y_EL
            (fun x ↦ v₁ x • reparamHorizNull₁ x + v₂ x • reparamHorizNull₂ s x) →
            ∀ u ∈ conformalReparamDomain s, v₁ u = u₁ u ∧ v₂ u = u₂ u := by
  let P : Fin 2 → E × E → E × E := ![reparamHorizNull₁, reparamHorizNull₂ s]
  let G_frame : Fin 2 → E × E → E × E := ![reparamVertNull₁, reparamVertNull₂ s]
  let Θ : Fin 2 → E × E → StrongDual ℝ E := ![innerDualFun₁, innerDualFun₂ s]
  have hiff := soelvf_iff (N₀ := 2) (L := conformalReparamLagrangian s m)
    (U := conformalReparamDomain s) (isOpen_conformalReparamDomain s)
    ((contDiffOn_conformalReparamLagrangian s m).of_le (by simp))
    (fun u hu ↦ by
      filter_upwards [(isOpen_conformalReparamDomain s).mem_nhds hu] with x hx
      rw [finrank_hessianKer_conformalReparamLagrangian hs hm hx,
        finrank_hessianKer_conformalReparamLagrangian hs hm hu])
    (Xbar := (reparamSolvfBar : E × E → E × E)) (Y_EL := Y_EL) (P := P) (G_frame := G_frame)
    (Θ := Θ) (differentiableOn_const 0) (isVertNullNormalizerOn_reparamSolvfBar s m) hY_diff
    (fun i ↦ by
      fin_cases i
      · exact (contDiffOn_reparamHorizNull₁ s).differentiableOn (by simp)
      · exact (contDiffOn_reparamHorizNull₂ s).differentiableOn (by simp))
    (fun i ↦ by
      fin_cases i
      · exact isOmegaLBarKerSectionOn_reparamHorizNull₁ hs hm
      · exact isOmegaLBarKerSectionOn_reparamHorizNull₂ hs hm)
    (fun i ↦ by
      fin_cases i
      · exact isVertNullSectionOn_reparamVertNull₁ hs hm
      · exact isVertNullSectionOn_reparamVertNull₂ hs hm)
    (fun u hu ↦ by
      rw [omegaLKer_conformalReparamLagrangian hs hm hu]
      refine Submodule.span_mono ?_
      rintro x (rfl | rfl | rfl | rfl)
      · exact Set.mem_union_left _ ⟨0, rfl⟩
      · exact Set.mem_union_left _ ⟨1, rfl⟩
      · exact Set.mem_union_right _ ⟨0, rfl⟩
      · exact Set.mem_union_right _ ⟨1, rfl⟩)
    (fun i ↦ by
      fin_cases i
      · exact differentiableOn_innerDualFun₁ s
      · exact differentiableOn_innerDualFun₂ hs)
    (fun u hu a b ↦ by
      have hs1 : s = 1 := eq_one_of_mem_domain hs hu
      fin_cases a <;> fin_cases b
      · change innerSL ℝ (radialUnit u.1) (reparamHorizNull₁ u).1 = 1
        rw [reparamHorizNull₁_apply, innerSL_apply_apply,
          inner_radialUnit_self ((mem_conformalReparamDomain_iff s u).mp hu).1]
      · change innerSL ℝ (radialUnit u.1) (reparamHorizNull₂ s u).1 = 0
        rw [reparamHorizNull₂_apply, innerSL_apply_apply, inner_radialUnit_unitAngularVel]
      · change innerSL ℝ (unitAngularVel s u) (reparamHorizNull₁ u).1 = 0
        rw [reparamHorizNull₁_apply, innerSL_apply_apply, inner_unitAngularVel_radialUnit]
      · change innerSL ℝ (unitAngularVel s u) (reparamHorizNull₂ s u).1 = 1
        rw [reparamHorizNull₂_apply, innerSL_apply_apply,
          inner_unitAngularVel_self hs hu, hs1])
    (fun u hu ↦ by simpa [reparamSolvfBar_def] using hY_ker u hu)
  rw [hiff]
  refine ⟨fun ⟨u_c, hud, hui, heqv, huniq⟩ ↦ ?_, fun ⟨u₁, u₂, hd₁, hd₂, hi₁, hi₂, heqv, _⟩ ↦ ?_⟩
  · have hsum : (reparamSolvfBar + fun x ↦ ∑ k : Fin 2, u_c k x • P k x) =
        fun x ↦ u_c 0 x • reparamHorizNull₁ x + u_c 1 x • reparamHorizNull₂ s x := funext fun x ↦ by
      simp [P, Fin.sum_univ_two]
    refine ⟨u_c 0, u_c 1, hud 0, hud 1, hui 0, hui 1, hsum ▸ heqv, fun v₁ v₂ hv u hu ↦ ?_⟩
    have hv' := huniq ![v₁, v₂] (by simpa [P, Fin.sum_univ_two] using hv)
    exact ⟨hv' 0 u hu, hv' 1 u hu⟩
  · refine ⟨![u₁, u₂], fun i ↦ by fin_cases i <;> assumption,
      fun i ↦ by fin_cases i <;> assumption, ?_, fun v_c hv i u hu ↦ ?_⟩
    · simpa [P, Fin.sum_univ_two] using heqv
    · have heqv_v : ∀ x ∈ conformalReparamDomain s,
          (v_c 0 x - u₁ x) • radialUnit x.1 + (v_c 1 x - u₂ x) • unitAngularVel s x = 0 := by
        intro x hx
        have h1 := (mem_vertNullSubspace_iff.mp (vertNullEquivOn_iff.mp hv x hx)).1
        have h2 := (mem_vertNullSubspace_iff.mp (vertNullEquivOn_iff.mp heqv x hx)).1
        have hsub : (Y_EL x - (reparamSolvfBar x + (v_c 0 x • reparamHorizNull₁ x +
            v_c 1 x • reparamHorizNull₂ s x))).1 = 0 := by
          simpa [P, Fin.sum_univ_two] using h1
        have hsub2 : (Y_EL x - (u₁ x • reparamHorizNull₁ x +
            u₂ x • reparamHorizNull₂ s x)).1 = 0 := h2
        have hd : ((v_c 0 x - u₁ x) • reparamHorizNull₁ x +
            (v_c 1 x - u₂ x) • reparamHorizNull₂ s x).1 = 0 := by
          simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, reparamSolvfBar_apply,
            zero_add, reparamHorizNull₁_apply, reparamHorizNull₂_apply, sub_eq_zero] at hsub hsub2
          rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, reparamHorizNull₁_apply,
            reparamHorizNull₂_apply, sub_smul, sub_smul]
          calc (v_c 0 x • radialUnit x.1 - u₁ x • radialUnit x.1) +
                (v_c 1 x • unitAngularVel s x - u₂ x • unitAngularVel s x)
              = (v_c 0 x • radialUnit x.1 + v_c 1 x • unitAngularVel s x) -
                  (u₁ x • radialUnit x.1 + u₂ x • unitAngularVel s x) := by abel
            _ = (Y_EL x).1 - (Y_EL x).1 := by rw [← hsub, ← hsub2]
            _ = 0 := sub_self _
        simpa [reparamHorizNull₁_apply, reparamHorizNull₂_apply] using hd
      have hv0 := heqv_v u hu
      have hs1 : s = 1 := eq_one_of_mem_domain hs hu
      fin_cases i
      · dsimp
        have h0 := congr_arg (fun w : E ↦ ⟪radialUnit u.1, w⟫_ℝ) hv0
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          inner_radialUnit_self ((mem_conformalReparamDomain_iff s u).mp hu).1,
          inner_radialUnit_unitAngularVel, inner_zero_right] at h0
        linarith
      · dsimp
        have h0 := congr_arg (fun w : E ↦ ⟪unitAngularVel s u, w⟫_ℝ) hv0
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          inner_unitAngularVel_radialUnit, inner_unitAngularVel_self hs hu, hs1,
          inner_zero_right] at h0
        linarith

end VectorFieldsAndSOELVF

/-! ### 3. Generalized Lie Symmetry Algebra `Sym` -/

section SymmetryAlgebra
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem isSymmetryGeneratorOn_of_isOmegaLBarKerSectionOn {s m : ℝ} (hs : s ^ 2 = 1)
    {P : E × E → E × E}
    (hP : IsOmegaLBarKerSectionOn (conformalReparamLagrangian s m) (conformalReparamDomain s) P) :
    IsSymmetryGeneratorOn (conformalReparamLagrangian s m) (conformalReparamDomain s)
      reparamSolvfBar P := by
  have hevβ_at : ∀ u ∈ conformalReparamDomain (E := E) s,
      constraintOneForm (conformalReparamLagrangian (E := E) s m) reparamSolvfBar =ᶠ[𝓝 u]
        0 := by
    intro u huU
    filter_upwards [(isOpen_conformalReparamDomain s).mem_nhds huU] with x hx using
      constraintOneForm_reparamSolvfBar hs hx
  have hβ_diff : DifferentiableOn ℝ
      (constraintOneForm (conformalReparamLagrangian (E := E) s m) reparamSolvfBar)
      (conformalReparamDomain s) := fun u huU ↦
    ((differentiableAt_const (0 : (E × E) [⋀^Fin 1]→L[ℝ] ℝ)).congr_of_eventuallyEq
      (hevβ_at u huU)).differentiableWithinAt
  refine isSymmetryGeneratorOn_iff.mpr
    ⟨isOpen_conformalReparamDomain s, hβ_diff, hP, fun u hu ↦ ?_⟩
  have huU : u ∈ conformalReparamDomain s := (mem_firstOrderConstraintSet_iff.mp hu).1
  have hnhds : conformalReparamDomain (E := E) s ∈ 𝓝 u :=
    (isOpen_conformalReparamDomain s).mem_nhds huU
  have hevβ := hevβ_at u huU
  have hev0 : zeroFormOfFun
      (fun x ↦ constraintOneForm (conformalReparamLagrangian (E := E) s m)
        reparamSolvfBar x ![P x]) =ᶠ[𝓝 u] 0 := by
    filter_upwards [hnhds] with x hx
    ext v
    rw [zeroFormOfFun_apply, constraintOneForm_reparamSolvfBar hs hx]
    rfl
  have hLβ : lieDerivOneForm P
      (constraintOneForm (conformalReparamLagrangian s m) reparamSolvfBar) u = 0 := by
    rw [lieDerivOneForm_def, hevβ.fderiv_eq, fderiv_zero, Pi.zero_apply,
      zero_apply, constraintOneForm_reparamSolvfBar hs huU, zero_add]
    ext v; rfl
  have hd0 : extDeriv (zeroFormOfFun fun x ↦
      constraintOneForm (conformalReparamLagrangian s m) reparamSolvfBar x ![P x]) u = 0 := by
    rw [hev0.extDeriv_eq]
    ext v
    rw [show (0 : E × E → (E × E) [⋀^Fin 0]→L[ℝ] ℝ) = fun _ ↦ 0 from rfl,
      extDeriv_apply (differentiableAt_const _)]
    simp
  rw [hLβ, hd0]

theorem isSymmetryGeneratorOn_reparamHorizNull₁ {s m : ℝ} (hs : s ^ 2 = 1) (hm : m ≠ 0) :
    IsSymmetryGeneratorOn (conformalReparamLagrangian (E := E) s m) (conformalReparamDomain s)
      reparamSolvfBar reparamHorizNull₁ :=
  isSymmetryGeneratorOn_of_isOmegaLBarKerSectionOn hs
    (isOmegaLBarKerSectionOn_reparamHorizNull₁ hs hm)

theorem isSymmetryGeneratorOn_reparamHorizNull₂ {s m : ℝ} (hs : s ^ 2 = 1) (hm : m ≠ 0) :
    IsSymmetryGeneratorOn (conformalReparamLagrangian (E := E) s m) (conformalReparamDomain s)
      reparamSolvfBar (reparamHorizNull₂ s) :=
  isSymmetryGeneratorOn_of_isOmegaLBarKerSectionOn hs
    (isOmegaLBarKerSectionOn_reparamHorizNull₂ hs hm)

/-- `U^q_{(1)}` and `U^q_{(2)}` are linearly independent in `ker̄ Ω_L / G` whenever `U_3 ≠ ∅`
(lines 2960–2962). -/
theorem reparamHorizNull_linearIndependent {s m : ℝ} (hs : s ^ 2 = 1) (hm : m ≠ 0)
    (hne : (conformalReparamDomain (E := E) s).Nonempty) :
    LinearIndependent ℝ
      (![Submodule.Quotient.mk ⟨reparamHorizNull₁, mem_omegaLBarKerSubmodule_iff.mpr
            ⟨contDiffOn_reparamHorizNull₁ s, isOmegaLBarKerSectionOn_reparamHorizNull₁ hs hm⟩⟩,
          Submodule.Quotient.mk ⟨reparamHorizNull₂ s, mem_omegaLBarKerSubmodule_iff.mpr
            ⟨contDiffOn_reparamHorizNull₂ s,
              isOmegaLBarKerSectionOn_reparamHorizNull₂ hs hm⟩⟩] :
        Fin 2 → omegaLBarKerQuotient (conformalReparamLagrangian (E := E) s m)
          (isOpen_conformalReparamDomain s)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rcases hne with ⟨u, hu⟩
  have hs1 : s = 1 := eq_one_of_mem_domain hs hu
  let qsub := (vertNullSectionSubmodule (conformalReparamLagrangian (E := E) s m)
    (conformalReparamDomain s)).comap
    (omegaLBarKerSubmodule (conformalReparamLagrangian (E := E) s m)
      (isOpen_conformalReparamDomain s)).subtype
  let P₁ : omegaLBarKerSubmodule (conformalReparamLagrangian (E := E) s m)
      (isOpen_conformalReparamDomain s) :=
    ⟨reparamHorizNull₁, mem_omegaLBarKerSubmodule_iff.mpr
      ⟨contDiffOn_reparamHorizNull₁ s, isOmegaLBarKerSectionOn_reparamHorizNull₁ hs hm⟩⟩
  let P₂ : omegaLBarKerSubmodule (conformalReparamLagrangian (E := E) s m)
      (isOpen_conformalReparamDomain s) :=
    ⟨reparamHorizNull₂ s, mem_omegaLBarKerSubmodule_iff.mpr
      ⟨contDiffOn_reparamHorizNull₂ s, isOmegaLBarKerSectionOn_reparamHorizNull₂ hs hm⟩⟩
  change ∑ i : Fin 2, g i • Submodule.Quotient.mk (p := qsub) (![P₁, P₂] i) = 0 at hg
  rw [Fin.sum_univ_two, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_zero (p := qsub),
    omegaLBarKerQuotient_mk_eq_iff, vertNullEquivOn_iff] at hg
  have hfst : g 0 • radialUnit u.1 + g 1 • unitAngularVel s u = 0 := by
    have h1 := (mem_vertNullSubspace_iff.mp (hg u hu)).1
    simpa [P₁, P₂] using h1
  intro i
  fin_cases i
  · dsimp
    have h0 := congr_arg (fun w : E ↦ ⟪radialUnit u.1, w⟫_ℝ) hfst
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_radialUnit_self ((mem_conformalReparamDomain_iff s u).mp hu).1,
      inner_radialUnit_unitAngularVel, inner_zero_right] at h0
    linarith
  · dsimp
    have h0 := congr_arg (fun w : E ↦ ⟪unitAngularVel s u, w⟫_ℝ) hfst
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_unitAngularVel_radialUnit, inner_unitAngularVel_self hs hu, hs1, inner_zero_right] at h0
    linarith

/-- Lie bracket closure of the two-dimensional symmetry algebra `Sym`:
`[U^q_{(1)}, U^q_{(2)}] = -‖q‖⁻¹ • U^q_{(2)}`. -/
theorem lieBracket_reparamHorizNull {s : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    VectorField.lieBracket ℝ reparamHorizNull₁ (reparamHorizNull₂ s) u =
      -‖u.1‖⁻¹ • reparamHorizNull₂ s u := by
  have hP₁ : HasFDerivAt (reparamHorizNull₁ (E := E))
      (((‖u.1‖⁻¹ • angularProj u.1).comp (ContinuousLinearMap.fst ℝ E E)).prod 0) u :=
    (((hasFDerivAt_radialUnit ((mem_conformalReparamDomain_iff s u).mp hu).1).comp u
      hasFDerivAt_fst).prodMk (hasFDerivAt_const (0 : E) u)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall reparamHorizNull₁_apply)
  have hP₂ : HasFDerivAt (reparamHorizNull₂ (E := E) s)
      (((((-‖u.1‖⁻¹ • ((innerSL ℝ (unitAngularVel s u)).smulRight (radialUnit u.1) +
            ((Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ))⁻¹ *
                ⟪radialUnit u.1, u.2⟫_ℝ) •
              conformalReparamProjector s u))).comp (ContinuousLinearMap.fst ℝ E E) +
          (((Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ))⁻¹ •
              conformalReparamProjector s u).comp (ContinuousLinearMap.snd ℝ E E)))).prod 0) u :=
    ((hasFDerivAt_unitAngularVel hs hu).prodMk
      (hasFDerivAt_const (0 : E) u)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (reparamHorizNull₂_apply s))
  rw [VectorField.lieBracket, hP₁.fderiv, hP₂.fderiv]
  ext
  · simp only [Prod.fst_sub, Prod.fst_neg, Prod.smul_fst, ContinuousLinearMap.prod_apply,
      add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', reparamHorizNull₁_apply, reparamHorizNull₂_apply,
      neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_unitAngularVel_radialUnit, conformalReparamProjector_radialUnit,
      angularProj_unitAngularVel, map_zero, zero_smul, smul_zero, add_zero, neg_zero, zero_sub,
      neg_smul]
  · simp

/-- The structure coefficient `-‖q‖⁻¹` lies in `F̄` (`IsVertNullInvariantFunOn`). -/
theorem isVertNullInvariantFunOn_neg_inv_norm {s m : ℝ} :
    IsVertNullInvariantFunOn (conformalReparamLagrangian (E := E) s m) (conformalReparamDomain s)
      (fun u ↦ -‖u.1‖⁻¹) := by
  have hd : ∀ u ∈ conformalReparamDomain (E := E) s, HasFDerivAt (fun x : E × E ↦ -‖x.1‖⁻¹)
      (-(-(‖u.1‖ ^ 2)⁻¹ • innerSL ℝ (radialUnit u.1)).comp (ContinuousLinearMap.fst ℝ E E)) u :=
    fun u hu ↦ ((hasFDerivAt_inv_norm ((mem_conformalReparamDomain_iff s u).mp hu).1).comp u
      hasFDerivAt_fst).neg
  exact isVertNullInvariantFunOn_iff.mpr
    ⟨isOpen_conformalReparamDomain s,
      fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt,
      fun u hu G hG ↦ by
        rw [(hd u hu).fderiv]
        simp [(mem_vertNullSubspace_iff.mp hG).1]⟩

end SymmetryAlgebra

/-! ### 4. Hamiltonian Passage, Erratum V.C.1, and Euclidean Witness -/

section HamiltonianPassage
section Defs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vanishing canonical Hamiltonian `H_C = 0` for `S₃` (line 2964). -/
def reparamHamC (_ : E × StrongDual ℝ E) : ℝ := 0
theorem reparamHamC_def (s' : E × StrongDual ℝ E) : reparamHamC s' = 0 := by rfl
@[simp, grind =] theorem reparamHamC_apply (s' : E × StrongDual ℝ E) :
    reparamHamC s' = 0 := by rfl

theorem reparamHamC_comp_linearLegendreMap {s m : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    reparamHamC (linearLegendreMap (conformalReparamLagrangian s m) u) =
      lagrangianLinearEnergy (conformalReparamLagrangian s m) u := by
  rw [reparamHamC_apply, lagrangianLinearEnergy_conformalReparamLagrangian hs hu]

/-- First primary Hamiltonian constraint `γ₀¹(q, p) = p(q)` (line 2978–2979). -/
def reparamPrimaryConstraint₁ (s' : E × StrongDual ℝ E) : ℝ := s'.2 s'.1
theorem reparamPrimaryConstraint₁_def (s' : E × StrongDual ℝ E) :
    reparamPrimaryConstraint₁ s' = s'.2 s'.1 := by rfl
@[simp, grind =] theorem reparamPrimaryConstraint₁_apply (s' : E × StrongDual ℝ E) :
    reparamPrimaryConstraint₁ s' = s'.2 s'.1 := by rfl

/-- Second primary Hamiltonian constraint `γ₀²(q, p) = ‖q‖^2 ‖p‖^2 - s m^2` (line 2979). -/
noncomputable def reparamPrimaryConstraint₂ (s m : ℝ) (s' : E × StrongDual ℝ E) : ℝ :=
  ‖s'.1‖ ^ 2 * ‖s'.2‖ ^ 2 - s * m ^ 2
theorem reparamPrimaryConstraint₂_def (s m : ℝ) (s' : E × StrongDual ℝ E) :
    reparamPrimaryConstraint₂ s m s' = ‖s'.1‖ ^ 2 * ‖s'.2‖ ^ 2 - s * m ^ 2 := by rfl
@[simp, grind =] theorem reparamPrimaryConstraint₂_apply (s m : ℝ) (s' : E × StrongDual ℝ E) :
    reparamPrimaryConstraint₂ s m s' = ‖s'.1‖ ^ 2 * ‖s'.2‖ ^ 2 - s * m ^ 2 := by rfl

/-- Integrating factor `f₁(q, p) = ‖q‖⁻¹` for `γ₀¹` (line 2976; Eq. (153)). -/
noncomputable def reparamConstraintFactor₁ (s' : E × StrongDual ℝ E) : ℝ := ‖s'.1‖⁻¹
theorem reparamConstraintFactor₁_def (s' : E × StrongDual ℝ E) :
    reparamConstraintFactor₁ s' = ‖s'.1‖⁻¹ := by rfl
@[simp, grind =] theorem reparamConstraintFactor₁_apply (s' : E × StrongDual ℝ E) :
    reparamConstraintFactor₁ s' = ‖s'.1‖⁻¹ := by rfl

/-- Integrating factor `f₂(q, p) = (2 m ‖q‖)⁻¹` for `γ₀²` (line 2977; Eq. (153)). -/
noncomputable def reparamConstraintFactor₂ (m : ℝ) (s' : E × StrongDual ℝ E) : ℝ :=
  (2 * m * ‖s'.1‖)⁻¹
theorem reparamConstraintFactor₂_def (m : ℝ) (s' : E × StrongDual ℝ E) :
    reparamConstraintFactor₂ m s' = (2 * m * ‖s'.1‖)⁻¹ := by rfl
@[simp, grind =] theorem reparamConstraintFactor₂_apply (m : ℝ) (s' : E × StrongDual ℝ E) :
    reparamConstraintFactor₂ m s' = (2 * m * ‖s'.1‖)⁻¹ := by rfl

/-- First projected symmetry generator `P_{(1)}(q, p) = (q̂, -‖q‖⁻¹ p)` (Eq. (152)). -/
noncomputable def reparamProjVec₁ (s' : E × StrongDual ℝ E) : E × StrongDual ℝ E :=
  (radialUnit s'.1, -‖s'.1‖⁻¹ • s'.2)
theorem reparamProjVec₁_def (s' : E × StrongDual ℝ E) :
    reparamProjVec₁ s' = (radialUnit s'.1, -‖s'.1‖⁻¹ • s'.2) := by rfl
@[simp, grind =] theorem reparamProjVec₁_apply (s' : E × StrongDual ℝ E) :
    reparamProjVec₁ s' = (radialUnit s'.1, -‖s'.1‖⁻¹ • s'.2) := by rfl

end Defs

section FiniteDimPassage
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Second projected symmetry generator (repaired Eq. (152), lines 2971–2974):
`P_{(2)}(q, p) = ((‖q‖ / m) • p^♯, -(‖p‖^2 / m) • q̂^♭)`. -/
noncomputable def reparamProjVec₂ (m : ℝ) (s' : E × StrongDual ℝ E) : E × StrongDual ℝ E :=
  ((‖s'.1‖ / m) • (InnerProductSpace.toDual ℝ E).symm s'.2,
    -(‖s'.2‖ ^ 2 / m) • innerSL ℝ (radialUnit s'.1))
theorem reparamProjVec₂_def (m : ℝ) (s' : E × StrongDual ℝ E) :
    reparamProjVec₂ m s' =
      ((‖s'.1‖ / m) • (InnerProductSpace.toDual ℝ E).symm s'.2,
        -(‖s'.2‖ ^ 2 / m) • innerSL ℝ (radialUnit s'.1)) := by rfl
@[simp, grind =] theorem reparamProjVec₂_apply (m : ℝ) (s' : E × StrongDual ℝ E) :
    reparamProjVec₂ m s' =
      ((‖s'.1‖ / m) • (InnerProductSpace.toDual ℝ E).symm s'.2,
        -(‖s'.2‖ ^ 2 / m) • innerSL ℝ (radialUnit s'.1)) := by rfl

private theorem norm_innerSL_eq (w : E) : ‖innerSL ℝ w‖ = ‖w‖ := by
  have heq : innerSL ℝ w = (InnerProductSpace.toDual ℝ E) w := by
    ext y; simp [InnerProductSpace.toDual_apply_apply]
  rw [heq, (InnerProductSpace.toDual ℝ E).norm_map]

private theorem toDual_symm_innerSL (w : E) :
    (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ w) = w := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext y; simp [InnerProductSpace.toDual_apply_apply]

omit [FiniteDimensional ℝ E] in
private theorem reparamPrimaryConstraint₁_comp_linearLegendreMap {s m : ℝ} (hs : s ^ 2 = 1)
    {u : E × E} (hu : u ∈ conformalReparamDomain s) :
    reparamPrimaryConstraint₁ (linearLegendreMap (conformalReparamLagrangian s m) u) = 0 := by
  rw [linearLegendreMap_conformalReparamLagrangian hs hu, reparamPrimaryConstraint₁_apply,
    smul_apply, innerSL_apply_apply, ← norm_smul_radialUnit u.1, real_inner_smul_right,
    inner_unitAngularVel_radialUnit, mul_zero, smul_zero]

private theorem reparamPrimaryConstraint₂_comp_linearLegendreMap {s m : ℝ} (hs : s ^ 2 = 1)
    {u : E × E} (hu : u ∈ conformalReparamDomain s) :
    reparamPrimaryConstraint₂ s m (linearLegendreMap (conformalReparamLagrangian s m) u) = 0 := by
  have hs1 : s = 1 := eq_one_of_mem_domain hs hu
  have hnq : ‖u.1‖ ≠ 0 := norm_ne_zero_iff.mpr ((mem_conformalReparamDomain_iff s u).mp hu).1
  rw [linearLegendreMap_conformalReparamLagrangian hs hu, reparamPrimaryConstraint₂_apply,
    norm_smul, norm_innerSL_eq, norm_unitAngularVel hs hu, mul_one, Real.norm_eq_abs, sq_abs,
    div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hnq), hs1, one_mul, sub_self]

/-- Exact Legendre image / primary constraint surface `P_C^{[0]}` for `S₃` (line 2978–2979). -/
theorem image_linearLegendreMap_conformalReparamLagrangian {s m : ℝ} (hs : s ^ 2 = 1)
    (hm : m ≠ 0) :
    linearLegendreMap (conformalReparamLagrangian (E := E) s m) '' conformalReparamDomain s =
      {s' : E × StrongDual ℝ E |
        s'.1 ≠ 0 ∧ reparamPrimaryConstraint₁ s' = 0 ∧ reparamPrimaryConstraint₂ s m s' = 0} := by
  ext ⟨q, p⟩; refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, hFL⟩
    have h1 := reparamPrimaryConstraint₁_comp_linearLegendreMap (m := m) hs hu
    have h2 := reparamPrimaryConstraint₂_comp_linearLegendreMap (m := m) hs hu
    have hq_ne : (linearLegendreMap (conformalReparamLagrangian s m) u).1 ≠ 0 := by
      rw [linearLegendreMap_conformalReparamLagrangian hs hu]
      exact ((mem_conformalReparamDomain_iff s u).mp hu).1
    rw [hFL] at h1 h2 hq_ne
    exact ⟨hq_ne, h1, h2⟩
  · rintro ⟨hq, hp1, hp2⟩
    simp only [reparamPrimaryConstraint₁_apply, reparamPrimaryConstraint₂_apply,
      sub_eq_zero] at hp1 hp2
    have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    have hs1 : s = 1 := by
      have hpos : 0 < s * m ^ 2 := by
        rw [← hp2]
        have hp_ne : ‖p‖ ≠ 0 := by
          intro h0
          have hm0 : s * m ^ 2 = 0 := by rw [← hp2, h0]; ring
          rcases mul_eq_zero.mp hm0 with hs0 | hm2
          · rw [hs0] at hs; norm_num at hs
          · exact hm (sq_eq_zero_iff.mp hm2)
        positivity
      rcases sq_eq_one_iff.mp hs with rfl | rfl
      · rfl
      · linarith [mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) (sq_nonneg m)]
    let p_vec : E := (InnerProductSpace.toDual ℝ E).symm p
    have hp_orth : ⟪radialUnit q, p_vec⟫_ℝ = 0 := by
      rw [real_inner_comm, radialUnit_def, real_inner_smul_right,
        InnerProductSpace.toDual_symm_apply, hp1, mul_zero]
    have hp_proj : angularProj q p_vec = p_vec := (angularProj_eq_self_iff q p_vec).mpr hp_orth
    have hp_norm : ‖p_vec‖ = ‖p‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map p
    let v : E := (‖q‖ / m) • p_vec
    have hv_proj : angularProj q v = (‖q‖ / m) • p_vec := by
      rw [map_smul, hp_proj]
    have hv_quad : ⟪v, angularProj q v⟫_ℝ = 1 := by
      rw [hv_proj, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hp_norm]
      have hp_sq : ‖q‖ ^ 2 * ‖p‖ ^ 2 = m ^ 2 := by rw [hp2, hs1, one_mul]
      calc (‖q‖ / m) * ((‖q‖ / m) * ‖p‖ ^ 2)
          = (‖q‖ ^ 2 * ‖p‖ ^ 2) / m ^ 2 := by ring
        _ = m ^ 2 / m ^ 2 := by rw [hp_sq]
        _ = 1 := div_self (pow_ne_zero 2 hm)
    have hu_dom : (q, v) ∈ conformalReparamDomain s :=
      (mem_conformalReparamDomain_iff s (q, v)).mpr
        ⟨hq, by rw [hv_quad, hs1, one_mul]; exact zero_lt_one⟩
    refine ⟨(q, v), hu_dom, ?_⟩
    rw [linearLegendreMap_conformalReparamLagrangian hs hu_dom]
    refine Prod.ext rfl ?_
    have huvec : unitAngularVel s (q, v) = (‖q‖ / m) • p_vec := by
      rw [unitAngularVel_apply, hv_quad, hs1, mul_one, Real.sqrt_one, inv_one, one_smul, hv_proj]
    rw [huvec]
    ext y
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    dsimp only [p_vec]
    rw [InnerProductSpace.toDual_symm_apply]
    field_simp [hnq, hm]

omit [FiniteDimensional ℝ E] in
theorem hasFDerivAt_reparamPrimaryConstraint₁ (s' : E × StrongDual ℝ E) :
    HasFDerivAt reparamPrimaryConstraint₁
      (s'.2.comp (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) +
        (ContinuousLinearMap.apply ℝ ℝ s'.1).comp
          (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))) s' := by
  have hfst : HasFDerivAt (fun x : E × StrongDual ℝ E ↦ x.1)
      (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) s' := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun x : E × StrongDual ℝ E ↦ x.2)
      (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)) s' := hasFDerivAt_snd
  exact (hsnd.clm_apply hfst).congr_fderiv (ContinuousLinearMap.ext fun ⟨δq, δp⟩ ↦ by
    simp [add_comm])

theorem hasFDerivAt_reparamPrimaryConstraint₂ (s m : ℝ) (s' : E × StrongDual ℝ E) :
    HasFDerivAt (reparamPrimaryConstraint₂ s m)
      (((2 * ‖s'.2‖ ^ 2) • innerSL ℝ s'.1).comp (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) +
        ((2 * ‖s'.1‖ ^ 2) • ContinuousLinearMap.apply ℝ ℝ
            ((InnerProductSpace.toDual ℝ E).symm s'.2)).comp
          (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))) s' := by
  let e : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h1 : HasFDerivAt (fun x : E × StrongDual ℝ E ↦ ‖x.1‖ ^ 2)
      (((2 : ℝ) • innerSL ℝ s'.1).comp (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E))) s' :=
    ((hasStrictFDerivAt_norm_sq s'.1).hasFDerivAt.comp s' hasFDerivAt_fst).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨δq, δp⟩ ↦ by simp [nsmul_eq_mul])
  have h2_fun : (fun x : E × StrongDual ℝ E ↦ ‖x.2‖ ^ 2) = fun x ↦ ‖e x.2‖ ^ 2 :=
    funext fun x ↦ by
      change ‖x.2‖ ^ 2 = ‖(InnerProductSpace.toDual ℝ E).symm x.2‖ ^ 2
      rw [(InnerProductSpace.toDual ℝ E).symm.norm_map]
  have h2 : HasFDerivAt (fun x : E × StrongDual ℝ E ↦ ‖x.2‖ ^ 2)
      (((2 : ℝ) • ContinuousLinearMap.apply ℝ ℝ (e s'.2)).comp
        (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))) s' := by
    rw [h2_fun]
    refine ((hasStrictFDerivAt_norm_sq (e s'.2)).hasFDerivAt.comp s'
      (e.hasFDerivAt.comp s' hasFDerivAt_snd)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨δq, δp⟩ ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      smul_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat]
    rw [real_inner_comm (e δp) (e s'.2)]
    change 2 * ⟪(InnerProductSpace.toDual ℝ E).symm δp,
      (InnerProductSpace.toDual ℝ E).symm s'.2⟫_ℝ = _
    rw [InnerProductSpace.toDual_symm_apply]; rfl
  refine ((h1.mul h2).sub (hasFDerivAt_const (s * m ^ 2) s')).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨δq, δp⟩
  simp only [sub_zero, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply,
    smul_eq_mul]
  rw [show e s'.2 = (InnerProductSpace.toDual ℝ E).symm s'.2 from rfl]; ring

theorem hamiltonianVectorField_reparamPrimaryConstraint₁ (s' : E × StrongDual ℝ E) :
    (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
        reparamPrimaryConstraint₁ s' = (s'.1, -s'.2) := by
  rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff]
  intro ⟨δq, δp⟩
  rw [strongDualCotangentSymplecticForm_apply, (hasFDerivAt_reparamPrimaryConstraint₁ s').fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply, neg_apply, sub_neg_eq_add]
  ring

theorem hamiltonianVectorField_reparamPrimaryConstraint₂ (s m : ℝ) (s' : E × StrongDual ℝ E) :
    (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
        (reparamPrimaryConstraint₂ s m) s' =
      ((2 * ‖s'.1‖ ^ 2) • (InnerProductSpace.toDual ℝ E).symm s'.2,
        -(2 * ‖s'.2‖ ^ 2) • innerSL ℝ s'.1) := by
  rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff]
  intro ⟨δq, δp⟩
  rw [strongDualCotangentSymplecticForm_apply,
    (hasFDerivAt_reparamPrimaryConstraint₂ s m s').fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply,
    neg_smul, neg_apply, smul_eq_mul, map_smul, sub_neg_eq_add]
  ring

private noncomputable def innerDualCLMH : E →L[ℝ] StrongDual ℝ E where
  toFun := innerSL ℝ
  map_add' := map_add _
  map_smul' c x := by ext y; simp
  cont := (innerSL ℝ).continuous

omit [FiniteDimensional ℝ E] in
private theorem fderiv_linearLegendreMap_reparam_horiz {s m : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) (dq : E) :
    fderiv ℝ (linearLegendreMap (conformalReparamLagrangian s m)) u (dq, 0) =
      (dq, -(m / ‖u.1‖ ^ 2) •
        (⟪radialUnit u.1, dq⟫_ℝ • innerSL ℝ (unitAngularVel s u) +
          ⟪unitAngularVel s u, dq⟫_ℝ • innerSL ℝ (radialUnit u.1) +
          ((Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ))⁻¹ * ⟪radialUnit u.1, u.2⟫_ℝ) •
            innerSL ℝ (conformalReparamProjector s u dq))) := by
  have hev : linearLegendreMap (conformalReparamLagrangian (E := E) s m) =ᶠ[𝓝 u]
      fun x ↦ (x.1, (m / ‖x.1‖) • innerSL ℝ (unitAngularVel s x)) := by
    filter_upwards [(isOpen_conformalReparamDomain s).mem_nhds hu] with x hx
    exact linearLegendreMap_conformalReparamLagrangian hs hx
  have hscalar : HasFDerivAt (fun x : E × E ↦ m / ‖x.1‖)
      ((-(m / ‖u.1‖ ^ 2) • innerSL ℝ (radialUnit u.1)).comp (ContinuousLinearMap.fst ℝ E E)) u := by
    have h := ((hasFDerivAt_inv_norm ((mem_conformalReparamDomain_iff s u).mp hu).1).comp u
      (hasFDerivAt_fst (𝕜 := ℝ))).const_mul m
    refine (show (fun x : E × E ↦ m / ‖x.1‖) = fun x ↦ m * ‖x.1‖⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _) ▸ h.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp [smul_eq_mul]; ring
  have hdual : HasFDerivAt (fun x : E × E ↦ innerSL ℝ (unitAngularVel s x))
      (innerDualCLMH.comp
        (((-‖u.1‖⁻¹ • ((innerSL ℝ (unitAngularVel s u)).smulRight (radialUnit u.1) +
              ((Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ))⁻¹ *
                  ⟪radialUnit u.1, u.2⟫_ℝ) •
                conformalReparamProjector s u))).comp (ContinuousLinearMap.fst ℝ E E) +
          (((Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ))⁻¹ •
              conformalReparamProjector s u).comp (ContinuousLinearMap.snd ℝ E E)))) u :=
    innerDualCLMH.hasFDerivAt.comp u (hasFDerivAt_unitAngularVel hs hu)
  have hfull :
      HasFDerivAt (fun x : E × E ↦ (x.1, (m / ‖x.1‖) • innerSL ℝ (unitAngularVel s x))) _ u :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E)).prodMk (hscalar.smul hdual)
  rw [hev.fderiv_eq, hfull.fderiv]
  refine Prod.ext rfl ?_
  ext δw
  have hnq : ‖u.1‖ ≠ 0 := norm_ne_zero_iff.mpr ((mem_conformalReparamDomain_iff s u).mp hu).1
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    map_zero, add_zero, ContinuousLinearMap.smulRight_apply, innerDualCLMH,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, innerSL_apply_apply,
    map_add, map_smul, smul_eq_mul]
  field_simp [hnq]; ring

/-- Pushforward of `U^q_{(1)}` equals `‖q‖⁻¹ • X_{γ₀¹} = reparamProjVec₁` (Eq. (152)). -/
theorem fderiv_linearLegendreMap_reparamHorizNull₁ {s m : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    let Ω_can := strongDualCotangentSymplecticForm (V := E)
    let s' := linearLegendreMap (conformalReparamLagrangian s m) u
    fderiv ℝ (linearLegendreMap (conformalReparamLagrangian s m)) u (reparamHorizNull₁ u) =
        reparamConstraintFactor₁ s' •
          Ω_can.hamiltonianVectorField reparamPrimaryConstraint₁ s' ∧
      fderiv ℝ (linearLegendreMap (conformalReparamLagrangian s m)) u (reparamHorizNull₁ u) =
        reparamProjVec₁ s' := by
  intro Ω_can s'
  have hpush : fderiv ℝ (linearLegendreMap (conformalReparamLagrangian s m)) u
      (reparamHorizNull₁ u) = reparamProjVec₁ s' := by
    rw [reparamHorizNull₁_apply, fderiv_linearLegendreMap_reparam_horiz hs hu (radialUnit u.1),
      reparamProjVec₁_apply]
    dsimp only [s']
    rw [linearLegendreMap_conformalReparamLagrangian hs hu,
      inner_radialUnit_self ((mem_conformalReparamDomain_iff s u).mp hu).1,
      inner_unitAngularVel_radialUnit, conformalReparamProjector_radialUnit]
    refine Prod.ext rfl ?_
    ext δw
    have hnq : ‖u.1‖ ≠ 0 := norm_ne_zero_iff.mpr ((mem_conformalReparamDomain_iff s u).mp hu).1
    simp only [one_smul, zero_smul, map_zero, smul_zero, add_zero, neg_smul, neg_apply,
      smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hnq]
  have hham : reparamConstraintFactor₁ s' •
      Ω_can.hamiltonianVectorField reparamPrimaryConstraint₁ s' = reparamProjVec₁ s' := by
    rw [hamiltonianVectorField_reparamPrimaryConstraint₁, reparamConstraintFactor₁_apply,
      reparamProjVec₁_apply]
    ext <;> simp [radialUnit_def]
  exact ⟨hpush.trans hham.symm, hpush⟩

/-- Pushforward of `U^q_{(2)}` equals `(2 m ‖q‖)⁻¹ • X_{γ₀²} = reparamProjVec₂`
(repaired Eq. (152), lines 2971–2974). -/
theorem fderiv_linearLegendreMap_reparamHorizNull₂ {s m : ℝ} (hs : s ^ 2 = 1) (hm : m ≠ 0)
    {u : E × E} (hu : u ∈ conformalReparamDomain s) :
    let Ω_can := strongDualCotangentSymplecticForm (V := E)
    let s' := linearLegendreMap (conformalReparamLagrangian s m) u
    fderiv ℝ (linearLegendreMap (conformalReparamLagrangian s m)) u (reparamHorizNull₂ s u) =
        reparamConstraintFactor₂ m s' •
          Ω_can.hamiltonianVectorField (reparamPrimaryConstraint₂ s m) s' ∧
      fderiv ℝ (linearLegendreMap (conformalReparamLagrangian s m)) u (reparamHorizNull₂ s u) =
        reparamProjVec₂ m s' := by
  intro Ω_can s'
  have hs1 : s = 1 := eq_one_of_mem_domain hs hu
  have hnq : ‖u.1‖ ≠ 0 := norm_ne_zero_iff.mpr ((mem_conformalReparamDomain_iff s u).mp hu).1
  have hpush : fderiv ℝ (linearLegendreMap (conformalReparamLagrangian s m)) u
      (reparamHorizNull₂ s u) = reparamProjVec₂ m s' := by
    rw [reparamHorizNull₂_apply,
      fderiv_linearLegendreMap_reparam_horiz hs hu (unitAngularVel s u), reparamProjVec₂_apply]
    dsimp only [s']
    rw [linearLegendreMap_conformalReparamLagrangian hs hu, inner_radialUnit_unitAngularVel,
      inner_unitAngularVel_self hs hu, conformalReparamProjector_unitAngularVel hs hu,
      norm_smul, norm_innerSL_eq, norm_unitAngularVel hs hu, hs1, mul_one, Real.norm_eq_abs,
      sq_abs, map_smul, toDual_symm_innerSL, smul_smul]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [show (‖u.1‖ / m) * (m / ‖u.1‖) = 1 by field_simp [hnq, hm], one_smul]
    · ext δw
      simp only [zero_smul, one_smul, zero_add, map_zero, smul_zero, add_zero, neg_smul,
        neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      field_simp [hnq, hm]
  have hham : reparamConstraintFactor₂ m s' •
      Ω_can.hamiltonianVectorField (reparamPrimaryConstraint₂ s m) s' = reparamProjVec₂ m s' := by
    rw [hamiltonianVectorField_reparamPrimaryConstraint₂, reparamConstraintFactor₂_apply,
      reparamProjVec₂_apply]
    have hq_ne : s'.1 ≠ 0 := by
      dsimp only [s']; rw [linearLegendreMap_conformalReparamLagrangian hs hu]
      exact ((mem_conformalReparamDomain_iff s u).mp hu).1
    have hnq' : ‖s'.1‖ ≠ 0 := norm_ne_zero_iff.mpr hq_ne
    refine Prod.ext ?_ ?_
    · rw [Prod.smul_fst, smul_smul]; congr 1; field_simp [hm, hnq']
    · ext δw
      simp only [Prod.smul_snd, neg_smul, neg_apply, smul_apply, innerSL_apply_apply,
        radialUnit_def, real_inner_smul_left, smul_eq_mul]
      field_simp [hm, hnq']
  exact ⟨hpush.trans hham.symm, hpush⟩

/-- **Erratum V.C.1** (`CombConDyn_JOPC_PublishedVersion_20200519.tex`, lines 2971–2974):
at `q = (2, 0, 0)`, `v = (0, 1, 0)`, `m = 1`, `s = 1` in `EuclideanSpace ℝ (Fin 3)`, the true
pushforward `reparamProjVec₂` refutes both printed typos in Eq. (152) (lines 2971–2974):
`(q / m) p` (missing
norm `‖q‖` / vector contraction) and `-(p^2 / m) \widehat{|q|}` (`s'.1` or `‖s'.1‖⁻¹ • radialUnit`
instead of `radialUnit s'.1`). -/
theorem reparamProjVec₂_typo_counterexample :
    let E := EuclideanSpace ℝ (Fin 3)
    let q : E := (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    let v : E := EuclideanSpace.single 1 (1 : ℝ)
    let u : E × E := (q, v)
    let s : ℝ := 1
    let m : ℝ := 1
    let s' := linearLegendreMap (conformalReparamLagrangian s m) u
    u ∈ conformalReparamDomain s ∧
    fderiv ℝ (linearLegendreMap (conformalReparamLagrangian s m)) u (reparamHorizNull₂ s u) =
      reparamProjVec₂ m s' ∧
    (reparamProjVec₂ m s').1 ≠ (1 / m) • (s'.2 s'.1 • s'.1) ∧
    (reparamProjVec₂ m s').1 ≠ (1 / m) • (InnerProductSpace.toDual ℝ E).symm s'.2 ∧
    (reparamProjVec₂ m s').2 ≠ -(‖s'.2‖ ^ 2 / m) • innerSL ℝ s'.1 ∧
    (reparamProjVec₂ m s').2 ≠ -(‖s'.2‖ ^ 2 / m) • innerSL ℝ (‖s'.1‖⁻¹ • radialUnit s'.1) := by
  intro E q v u s m s'
  have hq0_ne : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ≠ 0 := by
    intro h0
    have := congr_fun (congr_arg WithLp.ofLp h0) 0
    simp at this
  have hq_ne : q ≠ 0 := smul_ne_zero (by norm_num) hq0_ne
  have hsingle0 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  have hnq : ‖q‖ = 2 := by
    rw [show q = (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) from rfl, norm_smul, hsingle0]
    norm_num
  have hrad_q : radialUnit q = EuclideanSpace.single 0 (1 : ℝ) := by
    rw [show q = (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) from rfl,
      radialUnit_smul_pos (by norm_num), radialUnit_def, hsingle0, inv_one, one_smul]
  have hqv_orth : ⟪radialUnit q, v⟫_ℝ = 0 := by
    rw [hrad_q, EuclideanSpace.inner_single_left]
    simp [v]
  have hv_proj : angularProj q v = v := (angularProj_eq_self_iff q v).mpr hqv_orth
  have hnv : ‖v‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 1
  have hv_quad : ⟪v, angularProj q v⟫_ℝ = 1 := by
    rw [hv_proj, real_inner_self_eq_norm_sq, hnv, one_pow]
  have hu_dom : u ∈ conformalReparamDomain s :=
    (mem_conformalReparamDomain_iff s u).mpr ⟨hq_ne, by simp [u, s, hv_quad]⟩
  have hpush := (fderiv_linearLegendreMap_reparamHorizNull₂ (s := s) (m := m) (by norm_num)
    (by norm_num) hu_dom).2
  have hs'_eq : s' = (q, ((1 / 2 : ℝ) • innerSL ℝ v)) := by
    dsimp only [s']
    rw [linearLegendreMap_conformalReparamLagrangian (by norm_num) hu_dom]
    have huvec : unitAngularVel s u = v := by
      dsimp only [u]; rw [unitAngularVel_apply, hv_quad, hv_proj]; simp [s]
    rw [huvec, hnq]
  have hp_norm : ‖s'.2‖ = 1 / 2 := by
    rw [hs'_eq, norm_smul, norm_innerSL_eq, hnv, mul_one]; norm_num
  have hP2_1 : (reparamProjVec₂ m s').1 = v := by
    rw [reparamProjVec₂_apply, hs'_eq]
    dsimp only
    rw [hnq, map_smul, toDual_symm_innerSL, smul_smul,
      show 2 / m * (1 / 2 : ℝ) = 1 by norm_num [m], one_smul]
  have hP2_2 : (reparamProjVec₂ m s').2 = -(1 / 4 : ℝ) • innerSL ℝ (radialUnit q) := by
    rw [reparamProjVec₂_apply, hp_norm, hs'_eq]; norm_num [m]
  refine ⟨hu_dom, hpush, ?_, ?_, ?_, ?_⟩
  · intro h
    have hs'0 : s'.2 s'.1 = 0 := by
      rw [← reparamPrimaryConstraint₁_apply]
      exact reparamPrimaryConstraint₁_comp_linearLegendreMap (m := m) (by norm_num) hu_dom
    have hv0 : v = 0 := by
      rw [hP2_1, hs'0, zero_smul, smul_zero] at h
      exact h
    rw [hv0, norm_zero] at hnv; norm_num at hnv
  · intro h
    have hnorm := congr_arg norm h
    rw [hP2_1, hnv, norm_smul, (InnerProductSpace.toDual ℝ E).symm.norm_map, hp_norm] at hnorm
    norm_num [m] at hnorm
  · intro h
    have hnorm := congr_arg norm h
    rw [hP2_2, norm_smul, norm_smul, norm_innerSL_eq, norm_innerSL_eq,
      norm_radialUnit hq_ne, hp_norm, hs'_eq, hnq] at hnorm
    norm_num [m] at hnorm
  · intro h
    have hnorm := congr_arg norm h
    rw [hP2_2, hp_norm, hs'_eq] at hnorm
    dsimp only at hnorm
    rw [norm_smul, norm_smul, norm_innerSL_eq, norm_innerSL_eq, norm_smul,
      norm_radialUnit hq_ne, hnq] at hnorm
    norm_num [m] at hnorm

/-- Total Hamiltonian `H_T = H_C + (u₁ / ‖q‖) γ₀¹ + (u₂ / (2 m ‖q‖)) γ₀²` for `S₃`
(Eq. (153)). -/
noncomputable def reparamTotalHamiltonian (s m : ℝ)
    (u_C : Fin 2 → E × StrongDual ℝ E → ℝ) (s' : E × StrongDual ℝ E) : ℝ :=
  totalHamiltonian reparamHamC u_C ![reparamConstraintFactor₁, reparamConstraintFactor₂ m]
    ![reparamPrimaryConstraint₁, reparamPrimaryConstraint₂ s m] s'

omit [FiniteDimensional ℝ E] in
theorem reparamTotalHamiltonian_def (s m : ℝ) (u_C : Fin 2 → E × StrongDual ℝ E → ℝ)
    (s' : E × StrongDual ℝ E) :
    reparamTotalHamiltonian s m u_C s' =
      totalHamiltonian reparamHamC u_C ![reparamConstraintFactor₁, reparamConstraintFactor₂ m]
        ![reparamPrimaryConstraint₁, reparamPrimaryConstraint₂ s m] s' := by rfl

omit [FiniteDimensional ℝ E] in
@[simp, grind =] theorem reparamTotalHamiltonian_apply (s m : ℝ)
    (u_C : Fin 2 → E × StrongDual ℝ E → ℝ) (s' : E × StrongDual ℝ E) :
    reparamTotalHamiltonian s m u_C s' =
      u_C 0 s' * ‖s'.1‖⁻¹ * (s'.2 s'.1) +
        u_C 1 s' * (2 * m * ‖s'.1‖)⁻¹ * (‖s'.1‖ ^ 2 * ‖s'.2‖ ^ 2 - s * m ^ 2) := by
  rw [reparamTotalHamiltonian_def, totalHamiltonian_apply, Fin.sum_univ_two]
  simp [reparamHamC_apply, reparamConstraintFactor₁_apply, reparamConstraintFactor₂_apply,
    reparamPrimaryConstraint₁_apply, reparamPrimaryConstraint₂_apply]

/-- Complete Hamiltonian equivalence for `S₃` (Eq. (153), lines 2980–2985): any SOELVF
`X_EL = u₁ • U^q_{(1)} + u₂ • U^q_{(2)} + G₀` pushes forward to `X_{H_T}` and all primary
constraints satisfy `{γ₀^i, H_T} = 0` (`-γ_i^{[1]} = 0`). -/
theorem reparam_soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian
    {s m : ℝ} (hs : s ^ 2 = 1) (hm : m ≠ 0) {u : E × E} (hu : u ∈ conformalReparamDomain s)
    {G₀ : E × E} (hG₀ : G₀ ∈ vertNullSubspace (conformalReparamLagrangian s m) u)
    {u₁ u₂ : E × E → ℝ} {u_C : Fin 2 → E × StrongDual ℝ E → ℝ}
    (hu_C : ∀ i, DifferentiableAt ℝ (u_C i)
      (linearLegendreMap (conformalReparamLagrangian s m) u))
    (hu₁_eq : u₁ u = u_C 0 (linearLegendreMap (conformalReparamLagrangian s m) u))
    (hu₂_eq : u₂ u = u_C 1 (linearLegendreMap (conformalReparamLagrangian s m) u)) :
    let L := conformalReparamLagrangian (E := E) s m
    let X_EL := u₁ u • reparamHorizNull₁ u + u₂ u • reparamHorizNull₂ s u + G₀
    let H_T := reparamTotalHamiltonian s m u_C
    let γ₀ : Fin 2 → E × StrongDual ℝ E → ℝ :=
      ![reparamPrimaryConstraint₁, reparamPrimaryConstraint₂ s m]
    let f : Fin 2 → E × StrongDual ℝ E → ℝ :=
      ![reparamConstraintFactor₁, reparamConstraintFactor₂ m]
    let Ω_can := strongDualCotangentSymplecticForm (V := E)
    fderiv ℝ (linearLegendreMap L) u X_EL =
      Ω_can.hamiltonianVectorField H_T (linearLegendreMap L u) ∧
    (cotangentSymplecticOneFormCLM
      (Ω_can.hamiltonianVectorField H_T (linearLegendreMap L u))).compContinuousLinearMap
        (fderiv ℝ (linearLegendreMap L) u) =
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ) (0 : Fin 1))
        (fderiv ℝ (lagrangianLinearEnergy L) u) ∧
    ∀ i : Fin 2, f i (linearLegendreMap L u) *
      Ω_can.poissonBracket (γ₀ i) H_T (linearLegendreMap L u) = 0 := by
  intro L X_EL H_T γ₀ f Ω_can
  have hL2 : ContDiffAt ℝ 2 L u :=
    ((contDiffOn_conformalReparamLagrangian s m).contDiffAt
      ((isOpen_conformalReparamDomain s).mem_nhds hu)).of_le (by simp)
  have hFL_q : (linearLegendreMap L u).1 ≠ 0 := by
    dsimp only [L]
    rw [linearLegendreMap_conformalReparamLagrangian hs hu]
    exact ((mem_conformalReparamDomain_iff s u).mp hu).1
  let hP : Fin 2 → E × E → E × E := ![reparamHorizNull₁, reparamHorizNull₂ s]
  have hP_push : ∀ i : Fin 2, fderiv ℝ (linearLegendreMap L) u (hP i u) =
      f i (linearLegendreMap L u) •
        Ω_can.hamiltonianVectorField (γ₀ i) (linearLegendreMap L u) := by
    intro i; fin_cases i <;> dsimp [hP, f, γ₀]
    · exact (fderiv_linearLegendreMap_reparamHorizNull₁ hs hu).1
    · exact (fderiv_linearLegendreMap_reparamHorizNull₂ hs hm hu).1
  have hf_diff : ∀ i : Fin 2, DifferentiableAt ℝ (f i) (linearLegendreMap L u) := fun i ↦ by
    fin_cases i <;> dsimp [f]
    · exact ((hasFDerivAt_inv_norm hFL_q).comp _ hasFDerivAt_fst).differentiableAt
    · rw [show (reparamConstraintFactor₂ (E := E) m) = fun s' ↦ (2 * m)⁻¹ * ‖s'.1‖⁻¹ from
        funext fun s' ↦ by rw [reparamConstraintFactor₂_apply]; ring]
      exact (((hasFDerivAt_inv_norm hFL_q).comp _ hasFDerivAt_fst).const_mul
        (2 * m)⁻¹).differentiableAt
  have hγ_diff : ∀ i : Fin 2, DifferentiableAt ℝ (γ₀ i) (linearLegendreMap L u) := fun i ↦ by
    fin_cases i
    · exact (hasFDerivAt_reparamPrimaryConstraint₁ _).differentiableAt
    · exact (hasFDerivAt_reparamPrimaryConstraint₂ s m _).differentiableAt
  have hprim : ∀ x ∈ conformalReparamDomain s, ∀ i : Fin 2, γ₀ i (linearLegendreMap L x) = 0 :=
    fun x hx i ↦ by
      fin_cases i
      · exact reparamPrimaryConstraint₁_comp_linearLegendreMap hs hx
      · exact reparamPrimaryConstraint₂_comp_linearLegendreMap hs hx
  have hXbar : fderiv ℝ (linearLegendreMap L) u (reparamSolvfBar u) =
      Ω_can.hamiltonianVectorField reparamHamC (linearLegendreMap L u) := by
    rw [reparamSolvfBar_apply, map_zero, Ω_can.eq_hamiltonianVectorField_iff]
    intro v
    rw [show reparamHamC = (0 : E × StrongDual ℝ E → ℝ) from rfl, fderiv_zero]; simp
  have hmain := soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian
    (G₀ := fun _ ↦ G₀) (u_coeff := ![u₁, u₂])
    (isOpen_conformalReparamDomain s) hu hL2 hXbar hP_push hG₀
    (fun i ↦ by fin_cases i <;> dsimp <;> assumption)
    (differentiableAt_const (0 : ℝ)) hu_C hf_diff hγ_diff hprim
    (fun x hx ↦ reparamHamC_comp_linearLegendreMap hs hx)
  have hXeq : (((reparamSolvfBar (E := E) + fun x ↦ ∑ k : Fin 2, ![u₁, u₂] k x • hP k x) +
      fun _ : E × E ↦ G₀) : E × E → E × E) u = X_EL := by
    simp [X_EL, hP, Fin.sum_univ_two]
  have hH_eq : totalHamiltonian reparamHamC u_C f γ₀ = H_T := rfl
  refine ⟨by simpa only [hXeq, hH_eq] using hmain.1, hH_eq ▸ hmain.2.2, fun i ↦ ?_⟩
  have hP_ker : hP i u ∈ omegaLKer L u := by
    fin_cases i
    · exact (isOmegaLBarKerSectionOn_iff.mp
        (isOmegaLBarKerSectionOn_reparamHorizNull₁ hs hm)).2.2.1 u hu
    · exact (isOmegaLBarKerSectionOn_iff.mp
        (isOmegaLBarKerSectionOn_reparamHorizNull₂ hs hm)).2.2.1 u hu
  have hpb := (mul_poissonBracket_primaryConstraint_totalHamiltonian
    (isOpen_conformalReparamDomain s) hu hL2 (u_C := u_C) i hP_ker (hP_push i)
    (differentiableAt_const (0 : ℝ)) hu_C hf_diff hγ_diff hprim
    (fun x hx ↦ reparamHamC_comp_linearLegendreMap hs hx)).1
  have hγ1 : firstOrderConstraintFun L (fun x ↦ (hP i x).1) u = 0 := by
    rw [firstOrderConstraintFun_def, solvfForceForm_conformalReparamLagrangian hs hu, zero_apply]
  rw [hγ1, neg_zero] at hpb
  exact hpb

/-- Non-vacuous Euclidean witness for Section V.C over `EuclideanSpace ℝ (Fin D)` (`3 ≤ D`),
showing non-empty domain, non-trivial rank `(D - 2) ≥ 1`, almost regularity, vanishing `E` and
`Ω_F`, `X_L ∉ T̄P_L`, `X̄_L = 0`, 2D symmetry algebra `Sym`, exact Legendre image, and a non-zero
SOELVF pushing forward to `X_{H_T}`. -/
theorem conformalReparamParticle_witness {D : ℕ} (hD : 3 ≤ D) {m : ℝ} (hm : m ≠ 0) :
    let E := EuclideanSpace ℝ (Fin D)
    let s : ℝ := 1
    let L := conformalReparamLagrangian (E := E) s m
    let U := conformalReparamDomain (E := E) s
    let u₁ : E × E → ℝ := fun _ ↦ 1
    let u₂ : E × E → ℝ := fun _ ↦ 2
    let X_EL : E × E → E × E := fun x ↦ u₁ x • reparamHorizNull₁ x + u₂ x • reparamHorizNull₂ s x
    let H_T := reparamTotalHamiltonian (E := E) s m ![fun _ ↦ 1, fun _ ↦ 2]
    let Ω_can := strongDualCotangentSymplecticForm (V := E)
    IsAlmostRegularLagrangianOn L U 2 ∧
    firstOrderConstraintSet L U = U ∧
    IsEulerLagrangeEnergySolutionOn L U reparamSolvfBar ∧
    ¬IsVertNullNormalizerOn L U reparamSolvf ∧
    IsSymmetryGeneratorOn L U reparamSolvfBar reparamHorizNull₁ ∧
    IsSymmetryGeneratorOn L U reparamSolvfBar (reparamHorizNull₂ s) ∧
    IsEulerLagrangeEnergySolutionOn L U X_EL ∧
    linearLegendreMap L '' U = {s' : E × StrongDual ℝ E |
      s'.1 ≠ 0 ∧ reparamPrimaryConstraint₁ s' = 0 ∧ reparamPrimaryConstraint₂ s m s' = 0} ∧
    ∃ u₀ ∈ U, ∃ w : E, w ≠ 0 ∧ conformalReparamProjector s u₀ w = w ∧
      Module.finrank ℝ (LinearMap.range (conformalReparamProjector s u₀).toLinearMap) = D - 2 ∧
      lagrangianLinearEnergy L u₀ = 0 ∧ lagrangianOmegaF L u₀ = 0 ∧
      X_EL u₀ ≠ 0 ∧
      fderiv ℝ (linearLegendreMap L) u₀ (X_EL u₀) =
        Ω_can.hamiltonianVectorField H_T (linearLegendreMap L u₀) := by
  intro E s L U u₁ u₂ X_EL H_T Ω_can
  have hDpos : 0 < D := by omega
  let q₀ : E := EuclideanSpace.single ⟨0, hDpos⟩ (1 : ℝ)
  have hq₀ : q₀ ≠ 0 := by
    intro h0
    have := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, hDpos⟩
    simp [q₀] at this
  obtain ⟨v₁, v₂, hfix₁, hfix₂, hnorm₁, hnorm₂, horth⟩ := exists_two_orthogonal_ne_zero hD hq₀
  let u₀ : E × E := (q₀, v₁)
  have hv₁_quad : ⟪v₁, angularProj q₀ v₁⟫_ℝ = 1 := by
    rw [hfix₁, real_inner_self_eq_norm_sq, hnorm₁, one_pow]
  have hu₀ : u₀ ∈ U :=
    (mem_conformalReparamDomain_iff s u₀).mpr ⟨hq₀, by simp [u₀, s, hv₁_quad]⟩
  have huvec : unitAngularVel s u₀ = v₁ := by
    rw [unitAngularVel_apply]; dsimp only [u₀]; rw [hv₁_quad, hfix₁]; simp [s]
  have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm₂; norm_num at hnorm₂
  have hPw : conformalReparamProjector s u₀ v₂ = v₂ := by
    rw [conformalReparamProjector_apply, hfix₂, huvec, horth, mul_zero, zero_smul, sub_zero]
  have hrng : Module.finrank ℝ (LinearMap.range (conformalReparamProjector s u₀).toLinearMap) =
      D - 2 := by
    rw [finrank_range_conformalReparamProjector (by norm_num) hu₀, finrank_euclideanSpace_fin]
  have hX_EL_ne : X_EL u₀ ≠ 0 := by
    intro h0
    have hfst := congr_arg Prod.fst h0
    simp only [X_EL, Prod.fst_add, Prod.smul_fst, reparamHorizNull₁_apply, reparamHorizNull₂_apply,
      Prod.fst_zero, u₁, u₂, one_smul, huvec] at hfst
    have hdot := congr_arg (fun x : E ↦ ⟪v₁, x⟫_ℝ) hfst
    rw [inner_add_right, real_inner_smul_right, inner_zero_right, ← huvec,
      inner_unitAngularVel_radialUnit, inner_unitAngularVel_self (by norm_num) hu₀] at hdot
    norm_num [s] at hdot
  have hpush := (reparam_soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian
    (s := s) (m := m) (by norm_num) hm hu₀ (Submodule.zero_mem _)
    (u₁ := u₁) (u₂ := u₂) (u_C := ![fun _ ↦ 1, fun _ ↦ 2])
    (fun i ↦ by fin_cases i <;> exact differentiableAt_const _) rfl rfl).1
  have hXeq : u₁ u₀ • reparamHorizNull₁ u₀ + u₂ u₀ • reparamHorizNull₂ s u₀ + 0 = X_EL u₀ := by
    simp [X_EL]
  have hsoelvf := (isEulerLagrangeEnergySolutionOn_reparam_soelvf (E := E) (s := s) (m := m)
    (by norm_num) hm (differentiableOn_const 1) (differentiableOn_const 2)
    (isVertNullInvariantFunOn_iff.mpr
      ⟨isOpen_conformalReparamDomain s, differentiableOn_const _, fun x _ _ _ ↦ by
        rw [(hasFDerivAt_const (1 : ℝ) x).fderiv, zero_apply]⟩)
    (isVertNullInvariantFunOn_iff.mpr
      ⟨isOpen_conformalReparamDomain s, differentiableOn_const _, fun x _ _ _ ↦ by
        rw [(hasFDerivAt_const (2 : ℝ) x).fderiv, zero_apply]⟩)
    (differentiableOn_const 0) (isVertNullSectionOn_iff.mpr fun _ _ ↦ Submodule.zero_mem _)).2.2
  have hXEL_fun : (fun x ↦ u₁ x • reparamHorizNull₁ x + u₂ x • reparamHorizNull₂ s x + 0) =
      X_EL := funext fun x ↦ by simp [X_EL]
  refine ⟨isAlmostRegularLagrangianOn_conformalReparamLagrangian
      (by rw [finrank_euclideanSpace_fin]; omega) (rfl : s = 1) hm,
    firstOrderConstraintSet_conformalReparamLagrangian (by norm_num),
    isEulerLagrangeEnergySolutionOn_reparamSolvfBar (by norm_num),
    not_isVertNullNormalizerOn_reparamSolvf (by norm_num) hm ⟨u₀, hu₀⟩,
    isSymmetryGeneratorOn_reparamHorizNull₁ (by norm_num) hm,
    isSymmetryGeneratorOn_reparamHorizNull₂ (by norm_num) hm,
    hXEL_fun ▸ hsoelvf,
    image_linearLegendreMap_conformalReparamLagrangian (by norm_num) hm,
    u₀, hu₀, v₂, hv₂_ne, hPw, hrng,
    lagrangianLinearEnergy_conformalReparamLagrangian (by norm_num) hu₀,
    lagrangianOmegaF_conformalReparamLagrangian (by norm_num) hu₀,
    hX_EL_ne, hXeq ▸ hpush⟩

end FiniteDimPassage

end HamiltonianPassage

end Papers.arxiv_2006_02614
