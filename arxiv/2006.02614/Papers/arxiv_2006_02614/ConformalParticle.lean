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

public import Papers.arxiv_2006_02614.RadialProjector
public import Papers.arxiv_2006_02614.HamiltonianEquivalence

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Section V.A: Conformal Particle `S₁` — Geometry, Constraints, and SOELVF Analysis

Formalization of Section V.A (`arXiv:2006.02614v1`, lines 2401–2499): `L₁` on
`{u : E × E | u.1 ≠ 0}`, conformal invariance, Legendre map, `Ω_M` and `Ω_F`, almost regularity
(`N₀ = 1`), sections `U^q_{(1)}`, `U^v_{(1)}`, `P_{(1)}`, energy `E₁`, constraint `γ^{[1]}`,
1-form `β`, SOLVF `X_L`, symmetrized `X̄_L`, SOELVF `X̄_{EL}`, and `L_{P_{(1)}} β` with Erratum
V.A.1, under standard Lean axioms.

## Main declarations

- **Domain, Lagrangian `L₁`, and forms**: `conformalParticleDomain`,
  `isOpen_conformalParticleDomain`, `conformalParticleLagrangian`,
  `conformalParticleLagrangian_gaugeTransform`, `contDiffOn_conformalParticleLagrangian`,
  `linearLegendreMap_conformalParticle`, `lagrangianHessian_conformalParticle`,
  `lagrangianOmegaM_conformalParticle`, `lagrangianMixedDeriv_conformalParticle_apply`,
  `fderiv_linearLegendreMap_conformalParticle_apply`, `lagrangianForceBilin_conformalParticle`,
  `lagrangianOmegaF_conformalParticle`, `hessianKer_conformalParticle`,
  `isAlmostRegularLagrangianOn_conformalParticle`.
- **Null sections, `γ^{[1]}`, `X_L`, `X̄_L`, and Erratum V.A.1**: `conformalHorizNull`,
  `conformalVertNull`, `conformalSymmSection`, `conformalSymmSectionProj`,
  `isVertNullSectionOn_conformalVertNull`, `isOmegaLBarKerSectionOn_conformalSymmSection`,
  `conformalFirstConstraint`, `mem_firstOrderConstraintSet_conformalParticle_iff`,
  `isVertNullInvariantFunOn_conformalFirstConstraint`, `conformalSolvf`, `conformalSolvfBar`,
  `isEnergySolutionOn_conformalSolvf`, `not_isVertNullNormalizerOn_conformalSolvf`,
  `isVertNullNormalizerOn_conformalSolvfBar`,
  `isEulerLagrangeEnergySolutionOn_conformalSolvfBar`,
  `fderiv_conformalFirstConstraint_soelvf`, `lieDerivOneForm_conformalSymmSection_beta`,
  `lieDerivOneForm_beta_invNormSq_counterexample`.

## Source correspondence & formalization notes

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`, lines 2401–2499).
Eq. (119) (line 2481) prints `-\|q\|^{-2}` in front of
`\widehat{q}\cdot\partial_q (\Pi(q)\,\partial V/\partial\widehat{q})`; the sharp factor is
`-\|q\|^{-1}` (`lieDerivOneForm_conformalSymmSection_beta`), and the literal `-\|q\|^{-2}`
formula is refuted in `lieDerivOneForm_beta_invNormSq_counterexample`.
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff

private noncomputable def innerDualCLM (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : E →L[ℝ] StrongDual ℝ E where
  toFun := innerSL ℝ; map_add' := map_add _; map_smul' _ _ := by simp
  cont := (innerSL ℝ).continuous

private noncomputable def fromDualCLM (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : StrongDual ℝ E →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap

private noncomputable def evalOneFormCLM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : V) : (V [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ w).comp
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
      (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] private theorem innerDualCLM_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) : innerDualCLM E x y = ⟪x, y⟫_ℝ := rfl

@[simp] private theorem fromDualCLM_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (φ : StrongDual ℝ E) :
    fromDualCLM E φ = (InnerProductSpace.toDual ℝ E).symm φ := rfl

@[simp] private theorem evalOneFormCLM_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (w : V) (η : V [⋀^Fin 1]→L[ℝ] ℝ) : evalOneFormCLM w η = η ![w] := by
  simp only [evalOneFormCLM, comp_apply, apply_apply, ContinuousLinearEquiv.coe_coe]
  exact congr_arg η (funext fun i ↦ by fin_cases i; rfl)

private theorem fderiv_apply_zero_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × E → F} {q v : E}
    (hf : DifferentiableAt ℝ f (q, v)) (w : E) :
    fderiv ℝ f (q, v) (0, w) = fderiv ℝ (fun x ↦ f (q, x)) v w := by
  have h := (hf.hasFDerivAt.comp v ((hasFDerivAt_const q v).prodMk (hasFDerivAt_id v))).fderiv
  change fderiv ℝ f (q, v) (0, w) = fderiv ℝ (f ∘ Prod.mk q) v w; rw [h]; rfl

private theorem differentiableAt_conformalGradV {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {V : E → ℝ} {q : E} (hV : ContDiffAt ℝ 2 V q) :
    DifferentiableAt ℝ (fun x : E ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x)) q :=
  (fromDualCLM E).differentiableAt.comp q
    ((hV.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

/-! ### 1. Domain, Lagrangian `L₁`, and local conformal invariance -/

/-- Punctured velocity phase space `{u : E × E | u.1 ≠ 0}` for the conformal particle `S₁`. -/
def conformalParticleDomain {E : Type*} [Zero E] : Set (E × E) := {u | u.1 ≠ 0}

theorem conformalParticleDomain_def {E : Type*} [Zero E] :
    (conformalParticleDomain : Set (E × E)) = {u | u.1 ≠ 0} := by rfl

@[simp, grind =] theorem mem_conformalParticleDomain_iff {E : Type*} [Zero E] {u : E × E} :
    u ∈ conformalParticleDomain ↔ u.1 ≠ 0 := Iff.rfl

/-- The punctured velocity phase space `conformalParticleDomain` is open. -/
theorem isOpen_conformalParticleDomain {E : Type*} [NormedAddCommGroup E] :
    IsOpen (conformalParticleDomain : Set (E × E)) := isOpen_ne.preimage continuous_fst

section DomainAndLagrangian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Conformal particle Lagrangian
`L₁(q, v) = (1 / 2) * (m / ‖q‖ ^ 2) * ⟪v, angularProj q v⟫_ℝ - V q` (Eq. (112)). -/
noncomputable def conformalParticleLagrangian (m : ℝ) (V : E → ℝ) (u : E × E) : ℝ :=
  (1 / 2 : ℝ) * (m / ‖u.1‖ ^ 2) * ⟪u.2, angularProj u.1 u.2⟫_ℝ - V u.1

theorem conformalParticleLagrangian_def (m : ℝ) (V : E → ℝ) (u : E × E) :
    conformalParticleLagrangian m V u =
      (1 / 2 : ℝ) * (m / ‖u.1‖ ^ 2) * ⟪u.2, angularProj u.1 u.2⟫_ℝ - V u.1 := by rfl

@[simp, grind =] theorem conformalParticleLagrangian_apply (m : ℝ) (V : E → ℝ) (q v : E) :
    conformalParticleLagrangian m V (q, v) =
      (1 / 2 : ℝ) * (m / ‖q‖ ^ 2) * ⟪v, angularProj q v⟫_ℝ - V q := by rfl

/-- Local conformal scaling invariance of `L₁` (Eq. (112)). -/
theorem conformalParticleLagrangian_gaugeTransform (m : ℝ) (V : E → ℝ) {q v : E} {α : ℝ}
    (hα : 0 < α) (α' : ℝ) (hV : V (α • q) = V q) :
    conformalParticleLagrangian m V (α • q, α' • q + α • v) =
      conformalParticleLagrangian m V (q, v) := by
  have hproj : angularProj (α • q) (α' • q + α • v) = α • angularProj q v := by
    rw [angularProj_smul_ne_zero hα.ne', map_add, map_smul, map_smul, angularProj_self,
      smul_zero, zero_add]
  have hinner : ⟪α' • q + α • v, α • angularProj q v⟫_ℝ = α ^ 2 * ⟪v, angularProj q v⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, inner_self_angularProj,
      mul_zero, mul_zero, zero_add, real_inner_smul_left, real_inner_smul_right]; ring
  rw [conformalParticleLagrangian_apply, conformalParticleLagrangian_apply, hproj, hinner, hV,
    norm_smul, Real.norm_eq_abs, abs_of_pos hα, mul_pow]
  by_cases hq : ‖q‖ = 0
  · simp [hq]
  · field_simp [hα.ne', hq]

/-- Pointwise `ContDiffAt` smoothness of `conformalParticleLagrangian m V` at `u.1 ≠ 0`. -/
theorem contDiffAt_conformalParticleLagrangian (m : ℝ) {V : E → ℝ} {n : ℕ∞ω}
    {u : E × E} (hu : u.1 ≠ 0) (hV : ContDiffAt ℝ n V u.1) :
    ContDiffAt ℝ n (conformalParticleLagrangian m V) u := by
  let K : E × E → ℝ := fun x ↦
    (1 / 2 : ℝ) * (m / ⟪x.1, x.1⟫_ℝ) * (⟪x.2, x.2⟫_ℝ - ⟪x.1, x.2⟫_ℝ ^ 2 / ⟪x.1, x.1⟫_ℝ)
  have hne : ⟪u.1, u.1⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hu
  have hK : ContDiffAt ℝ n K u :=
    ((contDiffAt_const.mul (contDiffAt_const.div (contDiff_fst.inner ℝ contDiff_fst).contDiffAt
      hne)).mul ((contDiff_snd.inner ℝ contDiff_snd).contDiffAt.sub
      (((contDiff_fst.inner ℝ contDiff_snd).contDiffAt.pow 2).div
        (contDiff_fst.inner ℝ contDiff_fst).contDiffAt hne)))
  have hev : conformalParticleLagrangian m V =ᶠ[𝓝 u] fun x ↦ K x - V x.1 := by
    filter_upwards [isOpen_conformalParticleDomain.mem_nhds hu] with x hx
    have hnq : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr (mem_conformalParticleDomain_iff.mp hx)
    rw [conformalParticleLagrangian_def, inner_angularProj_eq_norm_sq_sub, inner_radialUnit_left,
      mul_pow, inv_pow, ← real_inner_self_eq_norm_sq x.1, ← real_inner_self_eq_norm_sq x.2]
    dsimp only [K]; field_simp [hnq]
  exact (hK.sub (hV.comp u contDiffAt_fst)).congr_of_eventuallyEq hev

/-- Smoothness (`C^n`) of `conformalParticleLagrangian m V` on `conformalParticleDomain`. -/
theorem contDiffOn_conformalParticleLagrangian (m : ℝ) {V : E → ℝ} {n : ℕ∞ω}
    (hV : ContDiffOn ℝ n V {q : E | q ≠ 0}) :
    ContDiffOn ℝ n (conformalParticleLagrangian m V) conformalParticleDomain :=
  fun _ hu ↦ (contDiffAt_conformalParticleLagrangian m (mem_conformalParticleDomain_iff.mp hu)
    (hV.contDiffAt (isOpen_ne.mem_nhds hu))).contDiffWithinAt

end DomainAndLagrangian

/-! ### 2. Legendre map, Hessian, mixed derivative, and 2-forms -/

section LegendreAndTwoForms
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem hasFDerivAt_conformalParticleLagrangian_snd (m : ℝ) (V : E → ℝ) (q v : E) :
    HasFDerivAt (fun x : E ↦ conformalParticleLagrangian m V (q, x))
      ((m / ‖q‖ ^ 2) • innerSL ℝ (angularProj q v)) v := by
  have hquad : HasFDerivAt (fun x : E ↦ ⟪x, angularProj q x⟫_ℝ)
      ((2 : ℝ) • innerSL ℝ (angularProj q v)) v := by
    refine ((hasFDerivAt_id v).inner ℝ (angularProj q).hasFDerivAt).congr_fderiv ?_
    ext h; simp only [comp_apply, ContinuousLinearMap.prod_apply, id_apply, id_eq,
      fderivInnerCLM_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [← inner_angularProj_left q v h, real_inner_comm (angularProj q v) h]; ring
  refine ((hquad.const_mul ((1 / 2 : ℝ) * (m / ‖q‖ ^ 2))).sub_const (V q)).congr_fderiv ?_
  ext h; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring

/-- Legendre map `linearLegendreMap (L₁ m V) (q, v)`. -/
@[simp] theorem linearLegendreMap_conformalParticle (m : ℝ) (V : E → ℝ) (q v : E) :
    linearLegendreMap (conformalParticleLagrangian m V) (q, v) =
      (q, (m / ‖q‖ ^ 2) • innerSL ℝ (angularProj q v)) :=
  Prod.ext (linearLegendreMap_fst _ _)
    ((linearLegendreMap_snd _ _).trans (hasFDerivAt_conformalParticleLagrangian_snd m V q v).fderiv)

/-- Fiber Hessian of `conformalParticleLagrangian m V` at `(q, v)`. -/
@[simp] theorem lagrangianHessian_conformalParticle (m : ℝ) (V : E → ℝ) (q v w : E) :
    lagrangianHessian (conformalParticleLagrangian m V) (q, v) w =
      (m / ‖q‖ ^ 2) • innerSL ℝ (angularProj q w) := by
  let T : E →L[ℝ] StrongDual ℝ E := (m / ‖q‖ ^ 2) • ((innerDualCLM E).comp (angularProj q))
  have heq : (fun x : E ↦ (linearLegendreMap (conformalParticleLagrangian m V) (q, x)).2) = T :=
    funext fun x ↦ by ext y; simp [T]
  rw [lagrangianHessian_def, heq, T.fderiv]; rfl

/-- Mixed Hessian 2-form `Ω_M` of `conformalParticleLagrangian m V` (Eq. (113)). -/
theorem lagrangianOmegaM_conformalParticle (m : ℝ) (V : E → ℝ) (q v : E) (X Y : E × E) :
    lagrangianOmegaM (conformalParticleLagrangian m V) (q, v) ![X, Y] =
      (m / ‖q‖ ^ 2) * (⟪X.1, angularProj q Y.2⟫_ℝ - ⟪Y.1, angularProj q X.2⟫_ℝ) := by
  rw [lagrangianOmegaM_apply, lagrangianHessian_conformalParticle,
    lagrangianHessian_conformalParticle]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm (angularProj q Y.2) X.1, real_inner_comm (angularProj q X.2) Y.1]; ring

private theorem hasFDerivAt_conformalMomentum_fst (m : ℝ) {q : E} (hq : q ≠ 0) (v : E) :
    HasFDerivAt (fun x : E ↦ (m / ‖x‖ ^ 2) • innerSL ℝ (angularProj x v))
      (((-(2 * m / ‖q‖ ^ 3) • innerSL ℝ (radialUnit q)).smulRight
          (innerSL ℝ (angularProj q v))) +
        (m / ‖q‖ ^ 2) • ((innerDualCLM E).comp
          (-‖q‖⁻¹ • ((innerSL ℝ (angularProj q v)).smulRight (radialUnit q) +
            ⟪radialUnit q, v⟫_ℝ • angularProj q)))) q := by
  have h1 : HasFDerivAt (fun x : E ↦ m / ‖x‖ ^ 2)
      (-(2 * m / ‖q‖ ^ 3) • innerSL ℝ (radialUnit q)) q := by
    rw [show (fun x : E ↦ m / ‖x‖ ^ 2) = fun x : E ↦ m * (‖x‖ ^ 2)⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _]
    refine ((hasFDerivAt_inv_norm_sq hq).const_mul m).congr_fderiv ?_
    ext h; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  refine (h1.smul ((innerDualCLM E).hasFDerivAt.comp q
    (hasFDerivAt_angularProj_apply hq v))).congr_fderiv ?_
  ext h; simp only [add_apply, smul_apply, smulRight_apply, comp_apply, innerDualCLM_apply]; abel

/-- Evaluation of the mixed derivative `N = ∂_q(∂_v L₁)` at `q ≠ 0`. -/
theorem lagrangianMixedDeriv_conformalParticle_apply (m : ℝ) (V : E → ℝ) {q : E} (hq : q ≠ 0)
    (v δq w : E) :
    lagrangianMixedDeriv (conformalParticleLagrangian m V) (q, v) δq w =
      -(m / ‖q‖ ^ 3) * (2 * ⟪radialUnit q, δq⟫_ℝ * ⟪v, angularProj q w⟫_ℝ +
        ⟪v, angularProj q δq⟫_ℝ * ⟪radialUnit q, w⟫_ℝ +
        ⟪radialUnit q, v⟫_ℝ * ⟪δq, angularProj q w⟫_ℝ) := by
  have heq : (fun x : E ↦ (linearLegendreMap (conformalParticleLagrangian m V) (x, v)).2) =
      fun x : E ↦ (m / ‖x‖ ^ 2) • innerSL ℝ (angularProj x v) := funext fun x ↦ by simp
  rw [lagrangianMixedDeriv_def, heq, (hasFDerivAt_conformalMomentum_fst m hq v).fderiv]
  have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  simp only [add_apply, smul_apply, smulRight_apply, comp_apply, innerDualCLM_apply,
    innerSL_apply_apply, inner_add_left, real_inner_smul_left, smul_eq_mul]
  rw [inner_angularProj_left q v w, inner_angularProj_left q v δq, inner_angularProj_left q δq w]
  field_simp [hnq]; ring

/-- Differential of the Legendre map `d(FL)_{(q, v)} (δq, δv)` at `q ≠ 0` (independent of `V`).
-/
theorem fderiv_linearLegendreMap_conformalParticle_apply (m : ℝ) (V : E → ℝ) {q : E} (hq : q ≠ 0)
    (v δq δv : E) :
    fderiv ℝ (linearLegendreMap (conformalParticleLagrangian m V)) (q, v) (δq, δv) =
      (δq, lagrangianMixedDeriv (conformalParticleLagrangian m V) (q, v) δq +
        lagrangianHessian (conformalParticleLagrangian m V) (q, v) δv) := by
  have hFL : linearLegendreMap (conformalParticleLagrangian m V) =
      linearLegendreMap (conformalParticleLagrangian m 0) :=
    funext fun ⟨x, y⟩ ↦ by simp only [linearLegendreMap_conformalParticle]
  have hM : lagrangianMixedDeriv (conformalParticleLagrangian m V) (q, v) =
      lagrangianMixedDeriv (conformalParticleLagrangian m 0) (q, v) := by
    ext δ w; rw [lagrangianMixedDeriv_conformalParticle_apply m V hq,
      lagrangianMixedDeriv_conformalParticle_apply m 0 hq]
  have hH : lagrangianHessian (conformalParticleLagrangian m V) (q, v) =
      lagrangianHessian (conformalParticleLagrangian m 0) (q, v) := by
    ext δ w; simp only [lagrangianHessian_conformalParticle]
  rw [hFL, hM, hH]
  exact fderiv_linearLegendreMap_apply
    (contDiffAt_conformalParticleLagrangian m hq contDiffAt_const) δq δv

/-- Skew force bilinear form `lagrangianForceBilin` of `L₁` at `q ≠ 0`. -/
theorem lagrangianForceBilin_conformalParticle (m : ℝ) (V : E → ℝ) {q : E} (hq : q ≠ 0)
    (v w₁ w₂ : E) :
    lagrangianForceBilin (conformalParticleLagrangian m V) (q, v) w₁ w₂ =
      (m / ‖q‖ ^ 3) * (⟪radialUnit q, w₁⟫_ℝ * ⟪v, angularProj q w₂⟫_ℝ -
        ⟪radialUnit q, w₂⟫_ℝ * ⟪v, angularProj q w₁⟫_ℝ) := by
  rw [lagrangianForceBilin_apply, lagrangianMixedDeriv_conformalParticle_apply m V hq v w₂ w₁,
    lagrangianMixedDeriv_conformalParticle_apply m V hq v w₁ w₂,
    ← inner_angularProj_left q w₂ w₁, real_inner_comm (angularProj q w₂) w₁]; ring

/-- Horizontal force 2-form `Ω_F` of `L₁` at `q ≠ 0` (Eq. (113), lines 2423–2425). -/
theorem lagrangianOmegaF_conformalParticle (m : ℝ) (V : E → ℝ) {q : E} (hq : q ≠ 0)
    (v : E) (X Y : E × E) :
    lagrangianOmegaF (conformalParticleLagrangian m V) (q, v) ![X, Y] =
      (m / ‖q‖ ^ 3) * (⟪radialUnit q, X.1⟫_ℝ * ⟪v, angularProj q Y.1⟫_ℝ -
        ⟪radialUnit q, Y.1⟫_ℝ * ⟪v, angularProj q X.1⟫_ℝ) := by
  rw [lagrangianOmegaF_apply, lagrangianForceBilin_conformalParticle m V hq]

end LegendreAndTwoForms

/-! ### 3. Kernels, almost regularity (`N₀ = 1`), and symmetry sections -/

section KernelsAndSymmetrySections
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Hessian kernel `ker M(q, v) = ℝ ∙ radialUnit q` for `m ≠ 0` and `q ≠ 0` (line 2427). -/
theorem hessianKer_conformalParticle {m : ℝ} (hm : m ≠ 0) (V : E → ℝ) {q : E} (hq : q ≠ 0)
    (v : E) :
    hessianKer (conformalParticleLagrangian m V) (q, v) = Submodule.span ℝ {radialUnit q} := by
  have hm_ne : m / ‖q‖ ^ 2 ≠ 0 := div_ne_zero hm (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq))
  ext z
  simp only [mem_hessianKer_iff, lagrangianHessian_conformalParticle, ContinuousLinearMap.ext_iff,
    smul_apply, innerSL_apply_apply, zero_apply, smul_eq_mul, mul_eq_zero, hm_ne, false_or,
    Submodule.mem_span_singleton]
  refine ⟨fun hz ↦ ?_, fun ⟨c, hc⟩ w ↦ by rw [← hc, map_smul, angularProj_radialUnit]; simp⟩
  have hnorm : ‖angularProj q z‖ ^ 2 = 0 := by rw [← real_inner_self_eq_norm_sq]; exact hz _
  rcases (angularProj_eq_zero_iff q z).mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)) with ⟨c, hc⟩
  exact ⟨c, hc.symm⟩

/-- For `m ≠ 0` and `q ≠ 0`, `hessianKer (L₁ m V) (q, v)` has dimension `1`. -/
@[simp] theorem finrank_hessianKer_conformalParticle {m : ℝ} (hm : m ≠ 0) (V : E → ℝ) {q : E}
    (hq : q ≠ 0) (v : E) :
    Module.finrank ℝ (hessianKer (conformalParticleLagrangian m V) (q, v)) = 1 := by
  rw [hessianKer_conformalParticle hm V hq v]; exact finrank_span_singleton (radialUnit_ne_zero hq)

/-- Vanishing of `reducedForceBilin` for `L₁` when `m ≠ 0` and `q ≠ 0`. -/
@[simp] theorem reducedForceBilin_conformalParticle {m : ℝ} (hm : m ≠ 0) (V : E → ℝ) {q : E}
    (hq : q ≠ 0) (v : E) :
    reducedForceBilin (conformalParticleLagrangian m V) (q, v) = 0 := by
  ext z₁ z₂
  have hz₁ : z₁.1 ∈ Submodule.span ℝ {radialUnit q} := by
    rw [← hessianKer_conformalParticle hm V hq v]; exact z₁.prop
  have hz₂ : z₂.1 ∈ Submodule.span ℝ {radialUnit q} := by
    rw [← hessianKer_conformalParticle hm V hq v]; exact z₂.prop
  rw [Submodule.mem_span_singleton] at hz₁ hz₂
  rcases hz₁ with ⟨c₁, hc₁⟩; rcases hz₂ with ⟨c₂, hc₂⟩
  rw [reducedForceBilin_apply, lagrangianForceBilin_conformalParticle m V hq, ← hc₁, ← hc₂]
  simp [angularProj_radialUnit]

/-- Almost regularity (`N₀ = 1`) of `L₁` on `conformalParticleDomain`. -/
theorem isAlmostRegularLagrangianOn_conformalParticle [FiniteDimensional ℝ E] [Nontrivial E]
    {m : ℝ} (hm : m ≠ 0) {V : E → ℝ} (hV : ContDiffOn ℝ ∞ V {q : E | q ≠ 0}) :
    IsAlmostRegularLagrangianOn (conformalParticleLagrangian m V) conformalParticleDomain 1 := by
  have hL_inf := contDiffOn_conformalParticleLagrangian m hV
  have hne : (conformalParticleDomain : Set (E × E)).Nonempty := by
    obtain ⟨q, hq⟩ := exists_ne (0 : E)
    exact ⟨(q, 0), mem_conformalParticleDomain_iff.mpr hq⟩
  rw [isAlmostRegularLagrangianOn_iff]
  refine ⟨isOpen_conformalParticleDomain, hne, hL_inf, fun ⟨q, v⟩ hq ↦
    finrank_hessianKer_conformalParticle hm V (mem_conformalParticleDomain_iff.mp hq) v,
    ⟨2, fun ⟨q, v⟩ hu ↦ ?_⟩, ?_, inferInstance⟩
  · have hq : q ≠ 0 := mem_conformalParticleDomain_iff.mp hu
    have hL2 := (hL_inf.contDiffAt (isOpen_conformalParticleDomain.mem_nhds hu)).of_le
      (m := 2) (by simp)
    rw [(finrank_omegaLKer_eq_two_mul_iff hL2).mpr (reducedForceBilin_conformalParticle hm V hq v),
      finrank_hessianKer_conformalParticle hm V hq v, mul_one]
  · rintro s ⟨⟨q₀, v₀⟩, hq₀, rfl⟩
    have hq₀' : q₀ ≠ 0 := mem_conformalParticleDomain_iff.mp hq₀
    have hm_ne : m / ‖q₀‖ ^ 2 ≠ 0 := div_ne_zero hm (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq₀'))
    have hfib : {u ∈ (conformalParticleDomain : Set (E × E)) |
        linearLegendreMap (conformalParticleLagrangian m V) u =
          linearLegendreMap (conformalParticleLagrangian m V) (q₀, v₀)} =
        (fun t : ℝ ↦ (q₀, v₀ + t • radialUnit q₀)) '' Set.univ := by
      ext ⟨q, v⟩
      simp only [mem_conformalParticleDomain_iff, mem_ofPred_eq,
        linearLegendreMap_conformalParticle, Prod.ext_iff, mem_image, mem_univ, true_and]
      refine ⟨fun ⟨_, hq_eq, hp⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
      · subst hq_eq
        have hdiff : (m / ‖q‖ ^ 2) • innerSL ℝ (angularProj q (v - v₀)) = 0 := by
          rw [map_sub, map_sub, smul_sub, sub_eq_zero]; exact hp
        have hnorm : ‖angularProj q (v - v₀)‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq]
          exact congr_arg (· (angularProj q (v - v₀))) ((smul_eq_zero.mp hdiff).resolve_left hm_ne)
        rcases (angularProj_eq_zero_iff q (v - v₀)).mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
          with ⟨t, ht⟩
        exact ⟨t, rfl, (eq_add_of_sub_eq' ht).symm⟩
      · rcases ht with ⟨rfl, rfl⟩
        exact ⟨hq₀', rfl, by rw [map_add, map_smul, angularProj_radialUnit, smul_zero, add_zero]⟩
    rw [hfib]; exact isConnected_univ.image _ (by fun_prop)

/-- Horizontal Hessian-null vector field `U^q_{(1)}(q, v) = (radialUnit q, 0)` (line 2427). -/
noncomputable def conformalHorizNull (u : E × E) : E × E := (radialUnit u.1, 0)

theorem conformalHorizNull_def (u : E × E) : conformalHorizNull u = (radialUnit u.1, 0) := by rfl

@[simp, grind =] theorem conformalHorizNull_apply (q v : E) :
    conformalHorizNull (q, v) = (radialUnit q, 0) := by rfl

/-- Vertical Hessian-null vector field `U^v_{(1)}(q, v) = (0, radialUnit q)` (line 2429). -/
noncomputable def conformalVertNull (u : E × E) : E × E := (0, radialUnit u.1)

theorem conformalVertNull_def (u : E × E) : conformalVertNull u = (0, radialUnit u.1) := by rfl

@[simp, grind =] theorem conformalVertNull_apply (q v : E) :
    conformalVertNull (q, v) = (0, radialUnit q) := by rfl

/-- Symmetry kernel section `P_{(1)}(q, v) = (radialUnit q, ‖q‖⁻¹ • v)` (Eq. (114)). -/
noncomputable def conformalSymmSection (u : E × E) : E × E := (radialUnit u.1, ‖u.1‖⁻¹ • u.2)

theorem conformalSymmSection_def (u : E × E) :
    conformalSymmSection u = (radialUnit u.1, ‖u.1‖⁻¹ • u.2) := by rfl

@[simp, grind =] theorem conformalSymmSection_apply (q v : E) :
    conformalSymmSection (q, v) = (radialUnit q, ‖q‖⁻¹ • v) := by rfl

/-- Angularly projected section `(radialUnit q, ‖q‖⁻¹ • angularProj q v)` equivalent to
`conformalSymmSection` modulo `vertNullSubspace`. -/
noncomputable def conformalSymmSectionProj (u : E × E) : E × E :=
  (radialUnit u.1, ‖u.1‖⁻¹ • angularProj u.1 u.2)

theorem conformalSymmSectionProj_def (u : E × E) :
    conformalSymmSectionProj u = (radialUnit u.1, ‖u.1‖⁻¹ • angularProj u.1 u.2) := by rfl

@[simp, grind =] theorem conformalSymmSectionProj_apply (q v : E) :
    conformalSymmSectionProj (q, v) = (radialUnit q, ‖q‖⁻¹ • angularProj q v) := by rfl

/-- Smoothness (`C^∞`) of `conformalVertNull` on `conformalParticleDomain`. -/
theorem contDiffOn_conformalVertNull :
    ContDiffOn ℝ ∞ (conformalVertNull : E × E → E × E) conformalParticleDomain :=
  contDiffOn_const.prodMk (contDiffOn_radialUnit.comp contDiff_fst.contDiffOn fun _ hu ↦
    mem_conformalParticleDomain_iff.mp hu)

/-- Smoothness (`C^∞`) of `conformalSymmSection` on `conformalParticleDomain`. -/
theorem contDiffOn_conformalSymmSection :
    ContDiffOn ℝ ∞ (conformalSymmSection : E × E → E × E) conformalParticleDomain :=
  (contDiffOn_radialUnit.comp contDiff_fst.contDiffOn fun _ hu ↦
    mem_conformalParticleDomain_iff.mp hu).prodMk
    (((contDiffOn_norm_ne_zero.comp contDiff_fst.contDiffOn fun _ hu ↦
      mem_conformalParticleDomain_iff.mp hu).inv
      fun _ hu ↦ norm_ne_zero_iff.mpr (mem_conformalParticleDomain_iff.mp hu)).smul
      contDiff_snd.contDiffOn)

private theorem fderiv_conformalVertNull_apply {q : E} (hq : q ≠ 0) (v : E) (W : E × E) :
    fderiv ℝ (conformalVertNull : E × E → E × E) (q, v) W = (0, ‖q‖⁻¹ • angularProj q W.1) := by
  have hdU : HasFDerivAt (conformalVertNull : E × E → E × E)
      ((0 : E × E →L[ℝ] E).prod ((‖q‖⁻¹ • angularProj q).comp (fst ℝ E E))) (q, v) :=
    (hasFDerivAt_const (0 : E) (q, v)).prodMk
      ((hasFDerivAt_radialUnit hq).comp (q, v) (hasFDerivAt_fst (𝕜 := ℝ)))
  rw [hdU.fderiv]; rfl

/-- `conformalVertNull u ∈ vertNullSubspace (L₁ m V) u` on `conformalParticleDomain`. -/
theorem conformalVertNull_mem_vertNullSubspace {m : ℝ} (hm : m ≠ 0) (V : E → ℝ) {u : E × E}
    (hu : u ∈ conformalParticleDomain) :
    conformalVertNull u ∈ vertNullSubspace (conformalParticleLagrangian m V) u := by
  rcases u with ⟨q, v⟩
  rw [mem_vertNullSubspace_iff,
    hessianKer_conformalParticle hm V (mem_conformalParticleDomain_iff.mp hu) v]
  exact ⟨rfl, Submodule.subset_span (Set.mem_singleton _)⟩

/-- `conformalVertNull` is a vertical-null section of `L₁ m V` on `conformalParticleDomain`. -/
theorem isVertNullSectionOn_conformalVertNull {m : ℝ} (hm : m ≠ 0) (V : E → ℝ) :
    IsVertNullSectionOn (conformalParticleLagrangian m V) conformalParticleDomain
      conformalVertNull :=
  isVertNullSectionOn_iff.mpr fun _ hu ↦ conformalVertNull_mem_vertNullSubspace hm V hu

/-- `conformalSymmSection u ∈ omegaLKer (L₁ m V) u` at `u ∈ conformalParticleDomain`. -/
theorem conformalSymmSection_mem_omegaLKer {m : ℝ} (hm : m ≠ 0) {V : E → ℝ} {u : E × E}
    (hu : u ∈ conformalParticleDomain) (hV : ContDiffAt ℝ 2 V u.1) :
    conformalSymmSection u ∈ omegaLKer (conformalParticleLagrangian m V) u := by
  rcases u with ⟨q, v⟩
  have hq : q ≠ 0 := mem_conformalParticleDomain_iff.mp hu
  have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  rw [mem_omegaLKer_iff (contDiffAt_conformalParticleLagrangian m hq hV)]
  refine ⟨by rw [conformalSymmSection_apply, hessianKer_conformalParticle hm V hq v]
             exact Submodule.subset_span (Set.mem_singleton _), fun w ↦ ?_⟩
  rw [conformalSymmSection_apply, lagrangianHessian_conformalParticle,
    lagrangianForceBilin_conformalParticle m V hq]
  simp only [smul_apply, innerSL_apply_apply, map_smul, angularProj_radialUnit, inner_zero_right,
    mul_zero, zero_sub, inner_radialUnit_self hq, one_mul, smul_eq_mul]
  rw [inner_angularProj_left]; field_simp [hnq]

/-- `conformalSymmSectionProj` is equivalent to `conformalSymmSection` modulo `G`. -/
theorem conformalSymmSectionProj_vertNullEquiv {m : ℝ} (hm : m ≠ 0) (V : E → ℝ) :
    VertNullEquivOn (conformalParticleLagrangian m V) conformalParticleDomain
      conformalSymmSectionProj conformalSymmSection := by
  rw [vertNullEquivOn_iff]; rintro ⟨q, v⟩ hu
  have hq : q ≠ 0 := mem_conformalParticleDomain_iff.mp hu
  rw [mem_vertNullSubspace_iff, conformalSymmSectionProj_apply, conformalSymmSection_apply,
    Prod.fst_sub, Prod.snd_sub, sub_self, hessianKer_conformalParticle hm V hq v]
  refine ⟨rfl, ?_⟩
  rw [angularProj_apply, smul_sub, sub_sub_cancel_left, smul_smul]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))

/-- `conformalSymmSection` is a section of `ker̄ Ω_L` on `conformalParticleDomain`. -/
theorem isOmegaLBarKerSectionOn_conformalSymmSection {m : ℝ} (hm : m ≠ 0) {V : E → ℝ}
    (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0}) :
    IsOmegaLBarKerSectionOn (conformalParticleLagrangian m V) conformalParticleDomain
      conformalSymmSection := by
  rw [isOmegaLBarKerSectionOn_iff]
  refine ⟨isOpen_conformalParticleDomain,
    contDiffOn_conformalSymmSection.differentiableOn (by simp),
    fun u hu ↦ conformalSymmSection_mem_omegaLKer hm hu
      (hV.contDiffAt (isOpen_ne.mem_nhds (mem_conformalParticleDomain_iff.mp hu))),
    fun G hGd hG u hu ↦ ?_⟩
  have hnhds := isOpen_conformalParticleDomain.mem_nhds hu
  have hPd : DifferentiableAt ℝ (conformalSymmSection : E × E → E × E) u :=
    (contDiffOn_conformalSymmSection.contDiffAt hnhds).differentiableAt (by simp)
  have hPfst : (fun x : E × E ↦ (conformalSymmSection x).1) = radialUnit ∘ Prod.fst :=
    funext fun x ↦ by rw [conformalSymmSection_def]; rfl
  rw [mem_vertSubspace_iff, fst_lieBracket_of_vert isOpen_conformalParticleDomain hu
    (hGd.differentiableAt hnhds) hPd
    fun x hx ↦ (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG x hx)).1,
    hPfst, ((hasFDerivAt_radialUnit (mem_conformalParticleDomain_iff.mp hu)).comp u
      (hasFDerivAt_fst (𝕜 := ℝ))).fderiv, comp_apply, coe_fst',
    (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG u hu)).1, map_zero]

end KernelsAndSymmetrySections

/-! ### 4. Energy, first-order constraint `γ^{[1]}`, and constraint 1-form `β` -/

section EnergyAndFirstOrderConstraint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Energy `E₁(q, v) = (1 / 2) * (m / ‖q‖ ^ 2) * ⟪v, angularProj q v⟫_ℝ + V q` (Eq. (115)). -/
@[simp] theorem lagrangianLinearEnergy_conformalParticle (m : ℝ) (V : E → ℝ) (q v : E) :
    lagrangianLinearEnergy (conformalParticleLagrangian m V) (q, v) =
      (1 / 2 : ℝ) * (m / ‖q‖ ^ 2) * ⟪v, angularProj q v⟫_ℝ + V q := by
  rw [lagrangianLinearEnergy_def, linearLegendreMap_conformalParticle,
    conformalParticleLagrangian_apply]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm (angularProj q v) v]; ring

/-- Evaluation of `solvfForceForm (L₁ m V) (q, v) δq` at `q ≠ 0`. -/
theorem solvfForceForm_conformalParticle_apply (m : ℝ) {V : E → ℝ} {q : E} (hq : q ≠ 0)
    (hV : DifferentiableAt ℝ V q) (v δq : E) :
    solvfForceForm (conformalParticleLagrangian m V) (q, v) δq =
      fderiv ℝ V q δq - (2 * m / ‖q‖ ^ 3) * ⟪radialUnit q, v⟫_ℝ * ⟪v, angularProj q δq⟫_ℝ := by
  have heq : (fun x : E ↦ lagrangianLinearEnergy (conformalParticleLagrangian m V) (x, v)) =
      fun x : E ↦ (1 / 2 : ℝ) * m * (⟪v, angularProj x v⟫_ℝ / ‖x‖ ^ 2) + V x :=
    funext fun x ↦ by rw [lagrangianLinearEnergy_conformalParticle]; ring
  have hE : HasFDerivAt
      (fun x : E ↦ lagrangianLinearEnergy (conformalParticleLagrangian m V) (x, v))
      (((1 / 2 : ℝ) * m) • (-((2 : ℝ) / ‖q‖ ^ 3) •
        (⟪v, angularProj q v⟫_ℝ • innerSL ℝ (radialUnit q) +
          ⟪radialUnit q, v⟫_ℝ • innerSL ℝ (angularProj q v))) + fderiv ℝ V q) q := by
    rw [heq]; exact ((hasFDerivAt_conformalKinetic hq v).const_mul ((1 / 2 : ℝ) * m)).add
      hV.hasFDerivAt
  rw [solvfForceForm_apply, hE.fderiv, lagrangianForceBilin_conformalParticle m V hq]
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [inner_angularProj_left q v δq]; ring

/-- First-order constraint `γ^{[1]}(q, v) = dV_q(radialUnit q)` (Eq. (116)). -/
noncomputable def conformalFirstConstraint (V : E → ℝ) (u : E × E) : ℝ :=
  fderiv ℝ V u.1 (radialUnit u.1)

theorem conformalFirstConstraint_def (V : E → ℝ) (u : E × E) :
    conformalFirstConstraint V u = fderiv ℝ V u.1 (radialUnit u.1) := by rfl

@[simp, grind =] theorem conformalFirstConstraint_apply (V : E → ℝ) (q v : E) :
    conformalFirstConstraint V (q, v) = fderiv ℝ V q (radialUnit q) := by rfl

/-- Contraction `Ψ(q, v)(radialUnit q) = γ^{[1]}(q, v)` at `q ≠ 0` (Eq. (116)). -/
theorem solvfForceForm_conformalParticle_radialUnit (m : ℝ) {V : E → ℝ} {q : E}
    (hq : q ≠ 0) (hV : DifferentiableAt ℝ V q) (v : E) :
    solvfForceForm (conformalParticleLagrangian m V) (q, v) (radialUnit q) =
      conformalFirstConstraint V (q, v) := by
  rw [solvfForceForm_conformalParticle_apply m hq hV, angularProj_radialUnit, inner_zero_right,
    mul_zero, sub_zero, conformalFirstConstraint_apply]

/-- Characterization of `firstOrderConstraintSet (L₁ m V) conformalParticleDomain`. -/
theorem mem_firstOrderConstraintSet_conformalParticle_iff {m : ℝ} (hm : m ≠ 0) {V : E → ℝ}
    (hV : DifferentiableOn ℝ V {q : E | q ≠ 0}) {u : E × E} :
    u ∈ firstOrderConstraintSet (conformalParticleLagrangian m V) conformalParticleDomain ↔
      u.1 ≠ 0 ∧ conformalFirstConstraint V u = 0 := by
  rcases u with ⟨q, v⟩
  rw [mem_firstOrderConstraintSet_iff, mem_conformalParticleDomain_iff]
  refine ⟨fun ⟨hq, hker⟩ ↦ ⟨hq, ?_⟩, fun ⟨hq, hγ⟩ ↦ ⟨hq, fun c hc ↦ ?_⟩⟩
  · rw [← solvfForceForm_conformalParticle_radialUnit m hq
      (hV.differentiableAt (isOpen_ne.mem_nhds hq)) v]
    exact hker _ (by rw [hessianKer_conformalParticle hm V hq v]; exact Submodule.subset_span rfl)
  · rw [hessianKer_conformalParticle hm V hq v, Submodule.mem_span_singleton] at hc
    rcases hc with ⟨a, rfl⟩
    rw [map_smul, solvfForceForm_conformalParticle_radialUnit m hq
      (hV.differentiableAt (isOpen_ne.mem_nhds hq)) v, hγ, smul_zero]

/-- Differentiability of `x ↦ fderiv ℝ V x (radialUnit x)` at `q ≠ 0` when `V` is `C^2` at `q`. -/
theorem differentiableAt_conformalFirstConstraint_fst {V : E → ℝ} {q : E} (hq : q ≠ 0)
    (hV : ContDiffAt ℝ 2 V q) :
    DifferentiableAt ℝ (fun x : E ↦ fderiv ℝ V x (radialUnit x)) q :=
  ((hV.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (hasFDerivAt_radialUnit hq).differentiableAt

/-- Fréchet derivative of `conformalFirstConstraint V` at `(q, v)` for `q ≠ 0` and `C^2` `V`. -/
theorem hasFDerivAt_conformalFirstConstraint {V : E → ℝ} {q : E} (hq : q ≠ 0)
    (hV : ContDiffAt ℝ 2 V q) (v : E) :
    HasFDerivAt (conformalFirstConstraint V)
      ((fderiv ℝ (fun x : E ↦ fderiv ℝ V x (radialUnit x)) q).comp (fst ℝ E E)) (q, v) := by
  have heq : conformalFirstConstraint V =
      (fun x : E ↦ fderiv ℝ V x (radialUnit x)) ∘ Prod.fst :=
    funext fun x ↦ conformalFirstConstraint_def V x
  rw [heq]
  exact (differentiableAt_conformalFirstConstraint_fst hq hV).hasFDerivAt.comp (q, v)
    (hasFDerivAt_fst (𝕜 := ℝ))

/-- Evaluation of `fderiv ℝ (conformalFirstConstraint V) (q, v) (δq, δv)` at `q ≠ 0`. -/
theorem fderiv_conformalFirstConstraint_apply {V : E → ℝ} {q : E} (hq : q ≠ 0)
    (hV : ContDiffAt ℝ 2 V q) (v δq δv : E) :
    fderiv ℝ (conformalFirstConstraint V) (q, v) (δq, δv) =
      fderiv ℝ (fun x : E ↦ fderiv ℝ V x (radialUnit x)) q δq := by
  rw [(hasFDerivAt_conformalFirstConstraint hq hV v).fderiv]; rfl

/-- Vertical-null invariance `L_G γ^{[1]} = 0` on `conformalParticleDomain` (line 2451). -/
theorem isVertNullInvariantFunOn_conformalFirstConstraint (m : ℝ) {V : E → ℝ}
    (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0}) :
    IsVertNullInvariantFunOn (conformalParticleLagrangian m V) conformalParticleDomain
      (conformalFirstConstraint V) := by
  rw [isVertNullInvariantFunOn_iff]
  refine ⟨isOpen_conformalParticleDomain, fun ⟨q, v⟩ hu ↦
    (hasFDerivAt_conformalFirstConstraint (mem_conformalParticleDomain_iff.mp hu)
      (hV.contDiffAt (isOpen_ne.mem_nhds (mem_conformalParticleDomain_iff.mp hu)))
      v).differentiableAt.differentiableWithinAt, ?_⟩
  rintro ⟨q, v⟩ hu ⟨Gq, Gv⟩ hG
  have hq : q ≠ 0 := mem_conformalParticleDomain_iff.mp hu
  have hGq : Gq = 0 := (mem_vertNullSubspace_iff.mp hG).1
  rw [fderiv_conformalFirstConstraint_apply hq (hV.contDiffAt (isOpen_ne.mem_nhds hq)),
    hGq, map_zero]

/-- Horizontal-null contraction `β[X]![conformalHorizNull u] = γ^{[1]}(u)` (line 2448). -/
theorem constraintOneForm_conformalParticle_horizNull {m : ℝ} (hm : m ≠ 0) {V : E → ℝ}
    {X : E × E → E × E} {u : E × E} (hu : u ∈ conformalParticleDomain) (hV : ContDiffAt ℝ 2 V u.1)
    (hX : (X u).1 - u.2 ∈ reducedHessianKer (conformalParticleLagrangian m V) u) :
    constraintOneForm (conformalParticleLagrangian m V) X u ![conformalHorizNull u] =
      conformalFirstConstraint V u := by
  rcases u with ⟨q, v⟩
  have hq : q ≠ 0 := mem_conformalParticleDomain_iff.mp hu
  rw [conformalHorizNull_apply, constraintOneForm_apply_horizNull
    (contDiffAt_conformalParticleLagrangian m hq hV)
    (by rw [hessianKer_conformalParticle hm V hq v]; exact Submodule.subset_span rfl) hX,
    solvfForceForm_conformalParticle_radialUnit m hq (hV.differentiableAt two_ne_zero) v]

end EnergyAndFirstOrderConstraint

/-! ### 5. SOLVF `X_L`, symmetrized `X̄_L`, SOELVF `X̄_{EL}`, and bracket tests -/

section SolvfAndSoelvf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Second-order Lagrangian vector field `X_L` for `S₁` (Eq. (117)). -/
noncomputable def conformalSolvf (m : ℝ) (V : E → ℝ) (u : E × E) : E × E :=
  (u.2, (2 * ⟪radialUnit u.1, u.2⟫_ℝ / ‖u.1‖) • u.2 -
    (‖u.1‖ ^ 2 / m) • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V u.1))

theorem conformalSolvf_def (m : ℝ) (V : E → ℝ) (u : E × E) :
    conformalSolvf m V u = (u.2, (2 * ⟪radialUnit u.1, u.2⟫_ℝ / ‖u.1‖) • u.2 -
      (‖u.1‖ ^ 2 / m) • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V u.1)) := by rfl

@[simp, grind =] theorem conformalSolvf_apply (m : ℝ) (V : E → ℝ) (q v : E) :
    conformalSolvf m V (q, v) = (v, (2 * ⟪radialUnit q, v⟫_ℝ / ‖q‖) • v -
      (‖q‖ ^ 2 / m) • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V q)) := by rfl

/-- Symmetrized vector field `X̄_L` for `S₁` (Eq. (118)). -/
noncomputable def conformalSolvfBar (m : ℝ) (V : E → ℝ) (u : E × E) : E × E :=
  (angularProj u.1 u.2, (⟪radialUnit u.1, u.2⟫_ℝ / ‖u.1‖) • u.2 -
    (‖u.1‖ ^ 2 / m) • angularProj u.1 ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V u.1)))

theorem conformalSolvfBar_def (m : ℝ) (V : E → ℝ) (u : E × E) :
    conformalSolvfBar m V u = (angularProj u.1 u.2, (⟪radialUnit u.1, u.2⟫_ℝ / ‖u.1‖) • u.2 -
      (‖u.1‖ ^ 2 / m) •
        angularProj u.1 ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V u.1))) := by rfl

@[simp, grind =] theorem conformalSolvfBar_apply (m : ℝ) (V : E → ℝ) (q v : E) :
    conformalSolvfBar m V (q, v) = (angularProj q v, (⟪radialUnit q, v⟫_ℝ / ‖q‖) • v -
      (‖q‖ ^ 2 / m) • angularProj q ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V q))) := by
  rfl

/-- Exact decomposition
`X̄_L u - X_L u = (-⟪q̂, v⟫) • P_{(1)} u + (‖q‖² / m * γ^{[1]}) • U^v_{(1)} u`. -/
theorem conformalSolvfBar_sub_conformalSolvf_eq (m : ℝ) (V : E → ℝ) (u : E × E) :
    conformalSolvfBar m V u - conformalSolvf m V u =
      (-⟪radialUnit u.1, u.2⟫_ℝ) • conformalSymmSection u +
        ((‖u.1‖ ^ 2 / m) * conformalFirstConstraint V u) • conformalVertNull u := by
  rcases u with ⟨q, v⟩; ext
  · simp [angularProj_apply, sub_eq_add_neg, neg_smul]
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, conformalSolvfBar_apply,
      conformalSolvf_apply, conformalSymmSection_apply, conformalVertNull_apply, angularProj_apply,
      conformalFirstConstraint_apply]
    rw [real_inner_comm ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V q)) (radialUnit q),
      InnerProductSpace.toDual_symm_apply]; module

/-- `X̄_L u - X_L u ∈ omegaLKer (L₁ m V) u` on `conformalParticleDomain`. -/
theorem conformalSolvfBar_sub_conformalSolvf_mem_omegaLKer {m : ℝ} (hm : m ≠ 0) {V : E → ℝ}
    {u : E × E} (hu : u ∈ conformalParticleDomain) (hV : ContDiffAt ℝ 2 V u.1) :
    conformalSolvfBar m V u - conformalSolvf m V u ∈
      omegaLKer (conformalParticleLagrangian m V) u := by
  have hL2 := contDiffAt_conformalParticleLagrangian m (mem_conformalParticleDomain_iff.mp hu) hV
  rw [conformalSolvfBar_sub_conformalSolvf_eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (conformalSymmSection_mem_omegaLKer hm hu hV))
    (Submodule.smul_mem _ _
      (vertNullSubspace_le_omegaLKer hL2 (conformalVertNull_mem_vertNullSubspace hm V hu)))

/-- Constraint 1-form `β[X_L] = γ^{[1]} • horizOneForm (innerSL ℝ q̂)` (lines 2448–2450). -/
theorem constraintOneForm_conformalSolvf {m : ℝ} (hm : m ≠ 0) {V : E → ℝ} {u : E × E}
    (hu : u ∈ conformalParticleDomain) (hV : ContDiffAt ℝ 2 V u.1) :
    constraintOneForm (conformalParticleLagrangian m V) (conformalSolvf m V) u =
      conformalFirstConstraint V u • horizOneForm (innerSL ℝ (radialUnit u.1)) := by
  rcases u with ⟨q, v⟩
  have hq : q ≠ 0 := mem_conformalParticleDomain_iff.mp hu
  have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  ext w
  rw [show w = ![((w 0).1, (w 0).2)] from funext fun i ↦ by fin_cases i; rfl,
    constraintOneForm_apply_of_snd_eq (contDiffAt_conformalParticleLagrangian m hq hV) rfl,
    solvfForceForm_conformalParticle_apply m hq (hV.differentiableAt two_ne_zero),
    omegaMqFlat_apply, lagrangianHessian_conformalParticle]
  simp only [conformalSolvf_apply, smul_apply, innerSL_apply_apply,
    ContinuousAlternatingMap.smul_apply, horizOneForm_apply, Matrix.cons_val_zero, smul_eq_mul,
    conformalFirstConstraint_apply]
  rw [map_sub, map_smul, map_smul, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_angularProj_left q v (w 0).1, inner_angularProj_left q _ (w 0).1,
    InnerProductSpace.toDual_symm_apply, angularProj_apply, map_sub, map_smul, smul_eq_mul]
  field_simp [hnq, hm]; ring

/-- If `X u - conformalSolvf m V u ∈ omegaLKer (L₁ m V) u`, then
`β[X](u) = γ^{[1]}(u) • horizOneForm (innerSL ℝ q̂)`. -/
theorem constraintOneForm_of_sub_conformalSolvf_mem_omegaLKer {m : ℝ} (hm : m ≠ 0) {V : E → ℝ}
    {X : E × E → E × E} {u : E × E} (hu : u ∈ conformalParticleDomain) (hV : ContDiffAt ℝ 2 V u.1)
    (hX : X u - conformalSolvf m V u ∈ omegaLKer (conformalParticleLagrangian m V) u) :
    constraintOneForm (conformalParticleLagrangian m V) X u =
      conformalFirstConstraint V u • horizOneForm (innerSL ℝ (radialUnit u.1)) := by
  rw [show X = conformalSolvf m V + (X - conformalSolvf m V) from
      funext fun _ ↦ (add_sub_cancel _ _).symm,
    constraintOneForm_add_omegaLKer hX, constraintOneForm_conformalSolvf hm hu hV]

/-- Constraint 1-form `β[X̄_L] = γ^{[1]} • horizOneForm (innerSL ℝ q̂)`. -/
theorem constraintOneForm_conformalSolvfBar {m : ℝ} (hm : m ≠ 0) {V : E → ℝ} {u : E × E}
    (hu : u ∈ conformalParticleDomain) (hV : ContDiffAt ℝ 2 V u.1) :
    constraintOneForm (conformalParticleLagrangian m V) (conformalSolvfBar m V) u =
      conformalFirstConstraint V u • horizOneForm (innerSL ℝ (radialUnit u.1)) :=
  constraintOneForm_of_sub_conformalSolvf_mem_omegaLKer hm hu hV
    (conformalSolvfBar_sub_conformalSolvf_mem_omegaLKer hm hu hV)

/-- `conformalSolvf m V` is an energy-equation solution on `conformalParticleDomain`. -/
theorem isEnergySolutionOn_conformalSolvf {m : ℝ} (hm : m ≠ 0) {V : E → ℝ}
    (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0}) :
    IsEnergySolutionOn (conformalParticleLagrangian m V) conformalParticleDomain
      (conformalSolvf m V) := isEnergySolutionOn_iff.mpr fun _ hu ↦ by
  rcases (mem_firstOrderConstraintSet_conformalParticle_iff hm
    (hV.differentiableOn (by simp))).mp hu with ⟨hq, hγ⟩
  rw [constraintOneForm_conformalSolvf hm (mem_conformalParticleDomain_iff.mpr hq)
    (hV.contDiffAt (isOpen_ne.mem_nhds hq)), hγ, zero_smul]

/-- `conformalSolvfBar m V` is an energy-equation solution on `conformalParticleDomain`. -/
theorem isEnergySolutionOn_conformalSolvfBar {m : ℝ} (hm : m ≠ 0) {V : E → ℝ}
    (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0}) :
    IsEnergySolutionOn (conformalParticleLagrangian m V) conformalParticleDomain
      (conformalSolvfBar m V) := isEnergySolutionOn_iff.mpr fun _ hu ↦ by
  rcases (mem_firstOrderConstraintSet_conformalParticle_iff hm
    (hV.differentiableOn (by simp))).mp hu with ⟨hq, hγ⟩
  rw [constraintOneForm_conformalSolvfBar hm (mem_conformalParticleDomain_iff.mpr hq)
    (hV.contDiffAt (isOpen_ne.mem_nhds hq)), hγ, zero_smul]

private theorem differentiableAt_conformalSolvf (m : ℝ) {V : E → ℝ} {u : E × E}
    (hu : u.1 ≠ 0) (hV : ContDiffAt ℝ 2 V u.1) :
    DifferentiableAt ℝ (conformalSolvf m V) u := by
  have hq := ((hasFDerivAt_norm_of_ne_zero hu).differentiableAt).comp u (differentiableAt_fst)
  have hrad := ((hasFDerivAt_radialUnit hu).differentiableAt).comp u (differentiableAt_fst)
  have hc : DifferentiableAt ℝ (fun x : E × E ↦ 2 * ⟪radialUnit x.1, x.2⟫_ℝ / ‖x.1‖) u := by
    simp_rw [div_eq_mul_inv]
    exact ((hrad.inner ℝ differentiableAt_snd).const_mul 2).fun_mul
      (hq.inv (norm_ne_zero_iff.mpr hu))
  exact differentiableAt_snd.prodMk ((hc.smul differentiableAt_snd).sub
    (((hq.fun_pow 2).fun_mul (differentiableAt_const m⁻¹)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [div_eq_mul_inv]) |>.smul
      ((differentiableAt_conformalGradV hV).comp u differentiableAt_fst)))

private theorem differentiableAt_conformalSolvfBar (m : ℝ) {V : E → ℝ} {u : E × E}
    (hu : u.1 ≠ 0) (hV : ContDiffAt ℝ 2 V u.1) :
    DifferentiableAt ℝ (conformalSolvfBar m V) u := by
  have hq := ((hasFDerivAt_norm_of_ne_zero hu).differentiableAt).comp u (differentiableAt_fst)
  have hrad := ((hasFDerivAt_radialUnit hu).differentiableAt).comp u (differentiableAt_fst)
  have hproj := ((contDiffOn_angularProj.contDiffAt (isOpen_ne.mem_nhds hu)).differentiableAt
    (by simp)).comp u (differentiableAt_fst (𝕜 := ℝ))
  have hc : DifferentiableAt ℝ (fun x : E × E ↦ ⟪radialUnit x.1, x.2⟫_ℝ / ‖x.1‖) u := by
    simp_rw [div_eq_mul_inv]
    exact (hrad.inner ℝ differentiableAt_snd).fun_mul (hq.inv (norm_ne_zero_iff.mpr hu))
  exact (hproj.clm_apply differentiableAt_snd).prodMk ((hc.smul differentiableAt_snd).sub
    (((hq.fun_pow 2).fun_mul (differentiableAt_const m⁻¹)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [div_eq_mul_inv]) |>.smul
      (hproj.clm_apply ((differentiableAt_conformalGradV hV).comp u differentiableAt_fst))))

/-- Exact Lie bracket `[X_L, U^v_{(1)}] = -P_{(1)} - (3 ⟪q̂, v⟫ / ‖q‖) U^v_{(1)}` (line 2462). -/
theorem lieBracket_conformalSolvf_vertNull (m : ℝ) {V : E → ℝ} {q : E} (hq : q ≠ 0)
    (hV : ContDiffAt ℝ 2 V q) (v : E) :
    VectorField.lieBracket ℝ (conformalSolvf m V) conformalVertNull (q, v) =
      -conformalSymmSection (q, v) -
        (3 * ⟪radialUnit q, v⟫_ℝ / ‖q‖) • conformalVertNull (q, v) := by
  have h1 : HasFDerivAt (fun x : E ↦ 2 * ⟪radialUnit q, x⟫_ℝ / ‖q‖)
      ((2 / ‖q‖) • innerSL ℝ (radialUnit q)) v := by
    rw [show (fun x : E ↦ 2 * ⟪radialUnit q, x⟫_ℝ / ‖q‖) = ⇑((2 / ‖q‖) • innerSL ℝ (radialUnit q))
      from funext fun x ↦ by simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring]
    exact ((2 / ‖q‖) • innerSL ℝ (radialUnit q)).hasFDerivAt
  have hd_sl : HasFDerivAt (fun x : E ↦ conformalSolvf m V (q, x))
      ((ContinuousLinearMap.id ℝ E).prod ((2 * ⟪radialUnit q, v⟫_ℝ / ‖q‖) •
        ContinuousLinearMap.id ℝ E + ((2 / ‖q‖) • innerSL ℝ (radialUnit q)).smulRight v)) v := by
    rw [show (fun x : E ↦ conformalSolvf m V (q, x)) = fun x : E ↦
        (x, (2 * ⟪radialUnit q, x⟫_ℝ / ‖q‖) • x -
          (‖q‖ ^ 2 / m) • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V q)) from rfl]
    exact (hasFDerivAt_id v).prodMk (((h1.smul (hasFDerivAt_id v)).sub_const _).congr_fderiv
      (by ext h; simp only [add_apply, smul_apply, id_apply, id_eq, smulRight_apply,
        innerSL_apply_apply, smul_eq_mul, div_eq_mul_inv]))
  rw [VectorField.lieBracket, fderiv_conformalVertNull_apply hq, conformalVertNull_apply,
    fderiv_apply_zero_snd (differentiableAt_conformalSolvf m hq hV), hd_sl.fderiv]
  ext
  · simp [conformalSolvf_apply, conformalSymmSection_apply]
  · simp only [Prod.snd_sub, ContinuousLinearMap.prod_apply, add_apply, smul_apply, id_apply,
      smulRight_apply, innerSL_apply_apply, inner_radialUnit_self hq, conformalSolvf_apply,
      conformalSymmSection_apply, Prod.snd_neg, Prod.smul_snd, angularProj_apply, div_eq_mul_inv]
    module

/-- `conformalSolvf m V` fails `IsVertNullNormalizerOn` whenever `Nontrivial E`. -/
theorem not_isVertNullNormalizerOn_conformalSolvf [Nontrivial E] {m : ℝ} (hm : m ≠ 0) {V : E → ℝ}
    (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0}) :
    ¬IsVertNullNormalizerOn (conformalParticleLagrangian m V) conformalParticleDomain
      (conformalSolvf m V) := by
  intro hnorm; obtain ⟨q, hq⟩ := exists_ne (0 : E)
  have hfst := (mem_vertNullSubspace_iff.mp ((isVertNullNormalizerOn_iff.mp hnorm).2.2
    conformalVertNull (contDiffOn_conformalVertNull.differentiableOn (by simp))
    (isVertNullSectionOn_conformalVertNull hm V) (q, (0 : E))
    (mem_conformalParticleDomain_iff.mpr hq))).1
  rw [lieBracket_conformalSolvf_vertNull m hq (hV.contDiffAt (isOpen_ne.mem_nhds hq)) 0] at hfst
  simp only [Prod.fst_sub, Prod.fst_neg, Prod.smul_fst, conformalSymmSection_apply,
    conformalVertNull_apply, smul_zero, sub_zero, neg_eq_zero] at hfst
  exact radialUnit_ne_zero hq hfst

/-- Exact Lie bracket `[X̄_L, U^v_{(1)}] = -(2 ⟪q̂, v⟫ / ‖q‖) U^v_{(1)} ∈ vertNullSubspace`. -/
theorem lieBracket_conformalSolvfBar_vertNull (m : ℝ) {V : E → ℝ} {q : E} (hq : q ≠ 0)
    (hV : ContDiffAt ℝ 2 V q) (v : E) :
    VectorField.lieBracket ℝ (conformalSolvfBar m V) conformalVertNull (q, v) =
      -(2 * ⟪radialUnit q, v⟫_ℝ / ‖q‖) • conformalVertNull (q, v) := by
  have h1 : HasFDerivAt (fun x : E ↦ ⟪radialUnit q, x⟫_ℝ / ‖q‖)
      ((1 / ‖q‖) • innerSL ℝ (radialUnit q)) v := by
    rw [show (fun x : E ↦ ⟪radialUnit q, x⟫_ℝ / ‖q‖) = ⇑((1 / ‖q‖) • innerSL ℝ (radialUnit q)) from
      funext fun x ↦ by simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring]
    exact ((1 / ‖q‖) • innerSL ℝ (radialUnit q)).hasFDerivAt
  have hd_sl : HasFDerivAt (fun x : E ↦ conformalSolvfBar m V (q, x))
      ((angularProj q).prod ((⟪radialUnit q, v⟫_ℝ / ‖q‖) • ContinuousLinearMap.id ℝ E +
        ((1 / ‖q‖) • innerSL ℝ (radialUnit q)).smulRight v)) v := by
    rw [show (fun x : E ↦ conformalSolvfBar m V (q, x)) = fun x : E ↦
        (angularProj q x, (⟪radialUnit q, x⟫_ℝ / ‖q‖) • x -
          (‖q‖ ^ 2 / m) • angularProj q ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V q)))
      from rfl]
    exact (angularProj q).hasFDerivAt.prodMk
      (((h1.smul (hasFDerivAt_id v)).sub_const _).congr_fderiv (by
        ext h; simp only [add_apply, smul_apply, id_apply, id_eq, smulRight_apply,
          innerSL_apply_apply, smul_eq_mul, div_eq_mul_inv]))
  rw [VectorField.lieBracket, fderiv_conformalVertNull_apply hq, conformalVertNull_apply,
    fderiv_apply_zero_snd (differentiableAt_conformalSolvfBar m hq hV), hd_sl.fderiv]
  ext
  · simp [conformalSolvfBar_apply]
  · simp only [Prod.snd_sub, Prod.snd_neg, Prod.smul_snd, ContinuousLinearMap.prod_apply,
      add_apply, smul_apply, id_apply, smulRight_apply, innerSL_apply_apply,
      inner_radialUnit_self hq, conformalSolvfBar_apply, angularProj_apply, neg_smul,
      div_eq_mul_inv, smul_eq_mul, inner_sub_right, real_inner_smul_right]
    module

omit [FiniteDimensional ℝ E] in
/-- Exact Lie bracket `[P_{(1)}, U^v_{(1)}](q, v) = -‖q‖⁻¹ • U^v_{(1)}(q, v)`. -/
theorem lieBracket_conformalSymmSection_vertNull {q : E} (hq : q ≠ 0) (v : E) :
    VectorField.lieBracket ℝ conformalSymmSection conformalVertNull (q, v) =
      -‖q‖⁻¹ • conformalVertNull (q, v) := by
  have hdP : DifferentiableAt ℝ (conformalSymmSection : E × E → E × E) (q, v) :=
    (contDiffOn_conformalSymmSection.contDiffAt
      (isOpen_conformalParticleDomain.mem_nhds hq)).differentiableAt (by simp)
  have hP_sl : HasFDerivAt (fun x : E ↦ conformalSymmSection (q, x))
      ((0 : E →L[ℝ] E).prod (‖q‖⁻¹ • ContinuousLinearMap.id ℝ E)) v :=
    (hasFDerivAt_const (radialUnit q) v).prodMk ((hasFDerivAt_id v).const_smul ‖q‖⁻¹)
  rw [VectorField.lieBracket, fderiv_conformalVertNull_apply hq, conformalVertNull_apply,
    fderiv_apply_zero_snd hdP, hP_sl.fderiv, conformalSymmSection_apply]
  ext <;> simp

omit [FiniteDimensional ℝ E] in
private theorem lieBracket_vertNullSection_of_vertNull {m : ℝ} (hm : m ≠ 0) {V : E → ℝ}
    {X : E × E → E × E} (hXU : ∀ q ≠ 0, ∀ v,
      VectorField.lieBracket ℝ X conformalVertNull (q, v) ∈
        vertNullSubspace (conformalParticleLagrangian m V) (q, v))
    {G : E × E → E × E} (hGd : DifferentiableOn ℝ G conformalParticleDomain)
    (hG : IsVertNullSectionOn (conformalParticleLagrangian m V) conformalParticleDomain G)
    {u : E × E} (hu : u ∈ conformalParticleDomain) :
    VectorField.lieBracket ℝ X G u ∈ vertNullSubspace (conformalParticleLagrangian m V) u := by
  rcases u with ⟨q, v⟩
  have hq : q ≠ 0 := mem_conformalParticleDomain_iff.mp hu
  have hnhds := isOpen_conformalParticleDomain.mem_nhds hu
  let c : E × E → ℝ := fun x ↦ ⟪radialUnit x.1, (G x).2⟫_ℝ
  have hc_diff : DifferentiableAt ℝ c (q, v) :=
    ((hasFDerivAt_radialUnit hq).comp (q, v) (hasFDerivAt_fst (𝕜 := ℝ))).differentiableAt.inner ℝ
      (hGd.differentiableAt hnhds).snd
  have hU_diff : DifferentiableAt ℝ (conformalVertNull : E × E → E × E) (q, v) :=
    (contDiffOn_conformalVertNull.contDiffAt hnhds).differentiableAt (by simp)
  have heq : G =ᶠ[𝓝 (q, v)] fun x ↦ c x • conformalVertNull x := by
    filter_upwards [hnhds] with x hx
    rcases mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG x hx) with ⟨hx1, hx2⟩
    rw [hessianKer_conformalParticle hm V (mem_conformalParticleDomain_iff.mp hx) x.2,
      Submodule.mem_span_singleton] at hx2
    rcases hx2 with ⟨a, ha⟩
    have ha' : c x = a := by
      simp only [c, ← ha, real_inner_smul_right,
        inner_radialUnit_self (mem_conformalParticleDomain_iff.mp hx), mul_one]
    ext <;> [rw [hx1, Prod.smul_fst, conformalVertNull_def, smul_zero];
      (dsimp; rw [conformalVertNull_def, ha', ← ha])]
  rw [(Filter.EventuallyEq.refl (𝓝 (q, v)) X).lieBracket_vectorField_eq heq,
    VectorField.lieBracket_smul_right hc_diff hU_diff]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (conformalVertNull_mem_vertNullSubspace hm V hu))
    (Submodule.smul_mem _ _ (hXU q hq v))

/-- `conformalSolvfBar m V` normalizes `vertNullSubspace (L₁ m V)` (`IsVertNullNormalizerOn`). -/
theorem isVertNullNormalizerOn_conformalSolvfBar {m : ℝ} (hm : m ≠ 0) {V : E → ℝ}
    (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0}) :
    IsVertNullNormalizerOn (conformalParticleLagrangian m V) conformalParticleDomain
      (conformalSolvfBar m V) :=
  isVertNullNormalizerOn_iff.mpr ⟨isOpen_conformalParticleDomain,
    fun _ hu ↦ (differentiableAt_conformalSolvfBar m (mem_conformalParticleDomain_iff.mp hu)
      (hV.contDiffAt (isOpen_ne.mem_nhds
        (mem_conformalParticleDomain_iff.mp hu)))).differentiableWithinAt,
    fun G hGd hG u hu ↦
      lieBracket_vertNullSection_of_vertNull hm
        (fun q hq v ↦ by
          rw [lieBracket_conformalSolvfBar_vertNull m hq (hV.contDiffAt (isOpen_ne.mem_nhds hq)) v]
          exact Submodule.smul_mem _ _ (conformalVertNull_mem_vertNullSubspace hm V hq))
        hGd hG hu⟩

/-- General SOELVF `X̄_{EL} = X̄_L + mult • P_{(1)}` for `mult ∈ F̄`. -/
theorem isEulerLagrangeEnergySolutionOn_conformalSolvfBar_add_smul {m : ℝ} (hm : m ≠ 0)
    {V : E → ℝ} (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0}) {mult : E × E → ℝ}
    (hmult_diff : DifferentiableOn ℝ mult conformalParticleDomain)
    (hmult_inv : IsVertNullInvariantFunOn (conformalParticleLagrangian m V)
      conformalParticleDomain mult) :
    let X_EL : E × E → E × E := fun u ↦ conformalSolvfBar m V u + mult u • conformalSymmSection u
    IsVertNullNormalizerOn (conformalParticleLagrangian m V) conformalParticleDomain X_EL ∧
      IsEulerLagrangeEnergySolutionOn (conformalParticleLagrangian m V)
        conformalParticleDomain X_EL := by
  intro X_EL
  have hX_EL_diff : DifferentiableOn ℝ X_EL conformalParticleDomain :=
    (isVertNullNormalizerOn_iff.mp (isVertNullNormalizerOn_conformalSolvfBar hm hV)).2.1.add
      (hmult_diff.smul (contDiffOn_conformalSymmSection.differentiableOn (by simp)))
  have hsol : IsEnergySolutionOn (conformalParticleLagrangian m V) conformalParticleDomain X_EL :=
    isEnergySolutionOn_iff.mpr fun u hu ↦ by
      have huD := (mem_firstOrderConstraintSet_iff.mp hu).1
      have hK : (mult • conformalSymmSection) u ∈
          omegaLKer (conformalParticleLagrangian m V) u :=
        Submodule.smul_mem _ (mult u) (conformalSymmSection_mem_omegaLKer hm huD
          (hV.contDiffAt (isOpen_ne.mem_nhds (mem_conformalParticleDomain_iff.mp huD))))
      rw [show X_EL = conformalSolvfBar m V + (mult • conformalSymmSection) from rfl,
        constraintOneForm_add_omegaLKer hK]
      exact isEnergySolutionOn_iff.mp (isEnergySolutionOn_conformalSolvfBar hm hV) u hu
  have hnorm : IsVertNullNormalizerOn (conformalParticleLagrangian m V)
      conformalParticleDomain X_EL :=
    isVertNullNormalizerOn_iff.mpr ⟨isOpen_conformalParticleDomain, hX_EL_diff,
      fun G hGd hG u hu ↦ by
        have hnhds := isOpen_conformalParticleDomain.mem_nhds hu
        have hXbar_d := differentiableAt_conformalSolvfBar m (mem_conformalParticleDomain_iff.mp hu)
          (hV.contDiffAt (isOpen_ne.mem_nhds (mem_conformalParticleDomain_iff.mp hu)))
        have hP_d : DifferentiableAt ℝ (conformalSymmSection : E × E → E × E) u :=
          (contDiffOn_conformalSymmSection.contDiffAt hnhds).differentiableAt (by simp)
        have hm_d := hmult_diff.differentiableAt hnhds
        rw [show X_EL = conformalSolvfBar m V + (mult • conformalSymmSection) from rfl,
          VectorField.lieBracket_add_left hXbar_d (hm_d.smul hP_d)]
        refine Submodule.add_mem _ ((isVertNullNormalizerOn_iff.mp
          (isVertNullNormalizerOn_conformalSolvfBar hm hV)).2.2 G hGd hG u hu) ?_
        rw [show (mult • conformalSymmSection : E × E → E × E) =
            fun y ↦ mult y • conformalSymmSection y from rfl,
          VectorField.lieBracket_smul_left hm_d hP_d,
          (isVertNullInvariantFunOn_iff.mp hmult_inv).2.2 u hu
            (G u) (isVertNullSectionOn_iff.mp hG u hu), neg_zero, zero_smul, zero_add]
        exact Submodule.smul_mem _ _ (lieBracket_vertNullSection_of_vertNull hm
          (fun q hq v ↦ by
            rw [lieBracket_conformalSymmSection_vertNull hq v]
            exact Submodule.smul_mem _ _ (conformalVertNull_mem_vertNullSubspace hm V hq))
          hGd hG hu)⟩
  refine ⟨hnorm, isEulerLagrangeEnergySolutionOn_iff.mpr
    ⟨isOpen_conformalParticleDomain, hX_EL_diff, hsol, fun G hGd hG u hu ↦ ?_⟩⟩
  rw [VectorField.lieBracket_swap]
  exact Submodule.neg_mem _ (mem_vertSubspace_iff.mpr (mem_vertNullSubspace_iff.mp
    ((isVertNullNormalizerOn_iff.mp hnorm).2.2 G hGd hG u hu)).1)

/-- `conformalSolvfBar m V` is a SOELVF (`IsEulerLagrangeEnergySolutionOn`). -/
theorem isEulerLagrangeEnergySolutionOn_conformalSolvfBar {m : ℝ} (hm : m ≠ 0) {V : E → ℝ}
    (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0}) :
    IsEulerLagrangeEnergySolutionOn (conformalParticleLagrangian m V) conformalParticleDomain
      (conformalSolvfBar m V) := by
  have h := (isEulerLagrangeEnergySolutionOn_conformalSolvfBar_add_smul hm hV
    (differentiableOn_const (0 : ℝ))
    (isVertNullInvariantFunOn_iff.mpr ⟨isOpen_conformalParticleDomain,
      differentiableOn_const (0 : ℝ), by simp⟩)).2
  simpa using h

/-- Directional derivative `L_{X̄_{EL}} γ^{[1]}` (Eq. (120)). -/
theorem fderiv_conformalFirstConstraint_soelvf (m : ℝ) {V : E → ℝ} {q : E} (hq : q ≠ 0)
    (hV : ContDiffAt ℝ 2 V q) (v : E) (mult : E × E → ℝ) :
    fderiv ℝ (conformalFirstConstraint V) (q, v)
        (conformalSolvfBar m V (q, v) + mult (q, v) • conformalSymmSection (q, v)) =
      fderiv ℝ (conformalFirstConstraint V) (q, v) (angularProj q v, 0) + mult (q, v) *
        fderiv ℝ (fun x : E ↦ conformalFirstConstraint V (x, v)) q (radialUnit q) := by
  rw [fderiv_conformalFirstConstraint_apply hq hV, fderiv_conformalFirstConstraint_apply hq hV]
  simp only [Prod.fst_add, Prod.smul_fst, conformalSolvfBar_apply, conformalSymmSection_apply,
    map_add, map_smul, smul_eq_mul, conformalFirstConstraint_def]

end SolvfAndSoelvf

/-! ### 6. Lie derivative `L_{P_{(1)}} β` and Erratum V.A.1 -/

section LieDerivativeAndErratumVA1
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Radial directional derivative of `x ↦ ‖x‖ • angularProj x (gradV x)` at `q ≠ 0`. -/
theorem fderiv_radialAngularGrad_radialUnit {V : E → ℝ} {q : E} (hq : q ≠ 0)
    (hV : ContDiffAt ℝ 2 V q) :
    let gradV : E → E := fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x)
    fderiv ℝ (fun x ↦ ‖x‖ • angularProj x (gradV x)) q (radialUnit q) =
      angularProj q (gradV q) + ‖q‖ • angularProj q (fderiv ℝ gradV q (radialUnit q)) := by
  intro gradV
  have hproj_d : DifferentiableAt ℝ angularProj q :=
    (contDiffOn_angularProj.contDiffAt (isOpen_ne.mem_nhds hq)).differentiableAt (by simp)
  have hgradV_d : DifferentiableAt ℝ gradV q := differentiableAt_conformalGradV hV
  have hfull : HasFDerivAt (fun x ↦ ‖x‖ • angularProj x (gradV x))
      (‖q‖ • (angularProj q ∘L fderiv ℝ gradV q +
        (fderiv ℝ angularProj q).flip (gradV q)) +
        (innerSL ℝ (radialUnit q)).smulRight (angularProj q (gradV q))) q :=
    (hasFDerivAt_norm_of_ne_zero hq).smul (hproj_d.hasFDerivAt.clm_apply hgradV_d.hasFDerivAt)
  have hrad0 : fderiv ℝ angularProj q (radialUnit q) = 0 := by
    ext w
    have hc := ((apply ℝ E w).hasFDerivAt.comp q hproj_d.hasFDerivAt).fderiv
    rw [show ⇑(apply ℝ E w) ∘ angularProj = fun x ↦ angularProj x w from rfl,
      (hasFDerivAt_angularProj_apply hq w).fderiv] at hc
    have hv := congr_arg (fun T : E →L[ℝ] E ↦ T (radialUnit q)) hc
    simp only [comp_apply, apply_apply, smul_apply, add_apply, smulRight_apply,
      innerSL_apply_apply, inner_angularProj_radialUnit, zero_smul, angularProj_radialUnit,
      smul_zero, add_zero] at hv
    exact hv.symm
  rw [hfull.fderiv]
  simp only [add_apply, smul_apply, flip_apply, comp_apply, smulRight_apply,
    innerSL_apply_apply, inner_radialUnit_self hq, one_smul, hrad0, zero_apply]
  abel

/-- Lie derivative `L_{P_{(1)}} β[X_E]` on `conformalParticleDomain` (Eq. (119), repairing the
printed `-\|q\|^{-2}` factor at line 2481 to `-\|q\|^{-1}`). -/
theorem lieDerivOneForm_conformalSymmSection_beta {m : ℝ} {V : E → ℝ}
    (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0}) {X_E : E × E → E × E}
    (hβ : ∀ x ∈ conformalParticleDomain,
      constraintOneForm (conformalParticleLagrangian m V) X_E x =
        conformalFirstConstraint V x • horizOneForm (innerSL ℝ (radialUnit x.1)))
    {q : E} (hq : q ≠ 0) (v δq δv : E) :
    let γ₁ : E → ℝ := fun x ↦ fderiv ℝ V x (radialUnit x)
    let gradV : E → E := fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x)
    lieDerivOneForm conformalSymmSection (constraintOneForm (conformalParticleLagrangian m V) X_E)
        (q, v) ![(δq, δv)] =
      fderiv ℝ γ₁ q (radialUnit q) * ⟪radialUnit q, δq⟫_ℝ ∧
    lieDerivOneForm conformalSymmSection (constraintOneForm (conformalParticleLagrangian m V) X_E)
        (q, v) ![(δq, δv)] =
      fderiv ℝ γ₁ q δq -
        ‖q‖⁻¹ * ⟪fderiv ℝ (fun x ↦ ‖x‖ • angularProj x (gradV x)) q (radialUnit q), δq⟫_ℝ := by
  intro γ₁ gradV
  let β_eq : E × E → (E × E) [⋀^Fin 1]→L[ℝ] ℝ := fun x ↦
    conformalFirstConstraint V x • horizOneForm (innerSL ℝ (radialUnit x.1))
  have hu_mem : (q, v) ∈ conformalParticleDomain := hq
  have hV2 : ContDiffAt ℝ 2 V q := hV.contDiffAt (isOpen_ne.mem_nhds hq)
  have hγ₁_d := differentiableAt_conformalFirstConstraint_fst hq hV2
  have hβ_ev : constraintOneForm (conformalParticleLagrangian m V) X_E =ᶠ[𝓝 (q, v)] β_eq := by
    filter_upwards [isOpen_conformalParticleDomain.mem_nhds hu_mem] with x hx using hβ x hx
  have hev_eval :
      (fun x ↦ constraintOneForm (conformalParticleLagrangian m V) X_E x ![(δq, δv)]) =ᶠ[𝓝 (q, v)]
      fun x ↦ γ₁ x.1 * ⟪radialUnit x.1, δq⟫_ℝ := by
    filter_upwards [isOpen_conformalParticleDomain.mem_nhds hu_mem] with x hx
    rw [hβ x hx, ContinuousAlternatingMap.smul_apply, horizOneForm_apply, Matrix.cons_val_zero,
      innerSL_apply_apply, smul_eq_mul, conformalFirstConstraint_def]
  have hβ_d : DifferentiableAt ℝ β_eq (q, v) := by
    let H : E →L[ℝ] ((E × E) [⋀^Fin 1]→L[ℝ] ℝ) :=
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ)
        (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap).comp
        (((compL ℝ (E × E) E ℝ).flip (fst ℝ E E)).comp (innerDualCLM E))
    rw [show β_eq = fun x ↦ conformalFirstConstraint V x • H (radialUnit x.1) from
      funext fun x ↦ by ext w; simp [β_eq, H]]
    exact (hγ₁_d.comp (q, v) (differentiableAt_fst (𝕜 := ℝ))).smul (H.differentiableAt.comp
      (q, v) ((hasFDerivAt_radialUnit hq).differentiableAt.comp (q, v)
      (differentiableAt_fst (𝕜 := ℝ))))
  have hfd_eval : (fderiv ℝ (constraintOneForm (conformalParticleLagrangian m V) X_E) (q, v)
      (conformalSymmSection (q, v))) ![(δq, δv)] =
      fderiv ℝ (fun x ↦ constraintOneForm (conformalParticleLagrangian m V) X_E x ![(δq, δv)])
        (q, v) (conformalSymmSection (q, v)) := by
    have hc := ((evalOneFormCLM (δq, δv)).hasFDerivAt.comp (q, v)
      (hβ_ev.differentiableAt_iff.mpr hβ_d).hasFDerivAt).fderiv
    rw [show (fun x ↦ constraintOneForm (conformalParticleLagrangian m V) X_E x ![(δq, δv)]) =
      ⇑(evalOneFormCLM (δq, δv)) ∘ constraintOneForm (conformalParticleLagrangian m V) X_E from
      funext fun x ↦ (evalOneFormCLM_apply _ _).symm, hc, comp_apply, evalOneFormCLM_apply]
  have hP_fst : (fderiv ℝ (conformalSymmSection : E × E → E × E) (q, v) (δq, δv)).1 =
      ‖q‖⁻¹ • angularProj q δq := by
    have hP_d : DifferentiableAt ℝ (conformalSymmSection : E × E → E × E) (q, v) :=
      (contDiffOn_conformalSymmSection.contDiffAt
        (isOpen_conformalParticleDomain.mem_nhds hu_mem)).differentiableAt (by simp)
    have h1 := ((fst ℝ E E).hasFDerivAt.comp (q, v) hP_d.hasFDerivAt).fderiv
    have h2 := ((hasFDerivAt_radialUnit hq).comp (q, v) (hasFDerivAt_fst (𝕜 := ℝ))).fderiv
    have heq : (⇑(fst ℝ E E) ∘ (conformalSymmSection : E × E → E × E)) =
        radialUnit ∘ Prod.fst := funext fun x ↦ by simp [conformalSymmSection_def]
    exact congr_arg (fun T : E × E →L[ℝ] E ↦ T (δq, δv)) (h1.symm.trans (by rw [heq, h2]))
  have hd_prod : HasFDerivAt (fun x : E × E ↦ γ₁ x.1 * ⟪radialUnit x.1, δq⟫_ℝ)
      ((⟪radialUnit q, δq⟫_ℝ • fderiv ℝ γ₁ q +
        γ₁ q • (‖q‖⁻¹ • innerSL ℝ (angularProj q δq))).comp (fst ℝ E E)) (q, v) := by
    refine ((hγ₁_d.hasFDerivAt.comp (q, v) (hasFDerivAt_fst (𝕜 := ℝ))).mul
      ((hasFDerivAt_inner_radialUnit hq δq).comp (q, v) (hasFDerivAt_fst (𝕜 := ℝ)))).congr_fderiv
      (ContinuousLinearMap.ext fun x ↦ ?_)
    simp only [add_apply, comp_apply, coe_fst', smul_apply, innerSL_apply_apply, smul_eq_mul,
      Function.comp_apply]; ring
  have hlhs : lieDerivOneForm conformalSymmSection
      (constraintOneForm (conformalParticleLagrangian m V) X_E) (q, v) ![(δq, δv)] =
      fderiv ℝ γ₁ q (radialUnit q) * ⟪radialUnit q, δq⟫_ℝ := by
    have ht1 : fderiv ℝ (fun x ↦ constraintOneForm (conformalParticleLagrangian m V) X_E x
        ![(δq, δv)]) (q, v) (conformalSymmSection (q, v)) =
        fderiv ℝ γ₁ q (radialUnit q) * ⟪radialUnit q, δq⟫_ℝ := by
      rw [hev_eval.fderiv_eq, hd_prod.fderiv]
      simp [conformalSymmSection_apply, inner_angularProj_radialUnit, mul_comm]
    have ht2 : constraintOneForm (conformalParticleLagrangian m V) X_E (q, v)
        ![fderiv ℝ conformalSymmSection (q, v) (δq, δv)] = 0 := by
      rw [hβ (q, v) hu_mem, ContinuousAlternatingMap.smul_apply, horizOneForm_apply,
        Matrix.cons_val_zero, hP_fst, innerSL_apply_apply, real_inner_smul_right,
        inner_radialUnit_angularProj, mul_zero, smul_zero]
    rw [lieDerivOneForm_apply, Matrix.cons_val_zero, hfd_eval, ht1, ht2, add_zero]
  refine ⟨hlhs, hlhs.trans ?_⟩
  have hd_γ₁ (h : E) : fderiv ℝ γ₁ q h =
      ⟪fderiv ℝ gradV q (radialUnit q), h⟫_ℝ + ‖q‖⁻¹ * ⟪angularProj q (gradV q), h⟫_ℝ := by
    have hfd := ((fromDualCLM E).hasFDerivAt.comp q
      ((hV2.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasFDerivAt).fderiv
    have hcomp := ((((hV2.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_radialUnit hq))).fderiv
    change fderiv ℝ (fun x : E ↦ fderiv ℝ V x (radialUnit x)) q h = _
    rw [hcomp]; simp only [add_apply, comp_apply, flip_apply, smul_apply, map_smul, smul_eq_mul]
    have h1 : fderiv ℝ (fderiv ℝ V) q h (radialUnit q) =
        ⟪fderiv ℝ gradV q (radialUnit q), h⟫_ℝ := by
      have hgrad_eq : gradV = ⇑(fromDualCLM E) ∘ fderiv ℝ V :=
        funext fun x ↦ (fromDualCLM_apply _).symm
      rw [(hV2.isSymmSndFDerivAt (by simp)).eq h (radialUnit q), hgrad_eq, hfd,
        comp_apply, fromDualCLM_apply]
      exact (InnerProductSpace.toDual_symm_apply).symm
    have h2 : fderiv ℝ V q (angularProj q h) = ⟪angularProj q (gradV q), h⟫_ℝ := by
      rw [inner_angularProj_left]; exact (InnerProductSpace.toDual_symm_apply).symm
    rw [h1, h2, add_comm]
  have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hrad := fderiv_radialAngularGrad_radialUnit hq hV2
  dsimp only at hrad
  change fderiv ℝ (fun x ↦ ‖x‖ • angularProj x (gradV x)) q (radialUnit q) =
    angularProj q (gradV q) + ‖q‖ • angularProj q (fderiv ℝ gradV q (radialUnit q)) at hrad
  rw [hd_γ₁ (radialUnit q), hd_γ₁ δq, hrad, inner_angularProj_radialUnit, mul_zero, add_zero,
    inner_add_left, real_inner_smul_left]
  simp_rw [angularProj_apply]
  simp only [inner_sub_left, real_inner_smul_left,
    real_inner_comm (radialUnit q) (fderiv ℝ gradV q (radialUnit q))]
  field_simp [hnq]; ring

/-- Note V.A.1 counterexample (Eq. (119), line 2481): on `E = EuclideanSpace ℝ (Fin 2)` with
`V q = q 1`,
`m = 1`, `q = !₂[2, 0]`, `v = 0`, and `δq = !₂[0, 1]`, `L_{P_{(1)}} β[X̄_L] = 0`, whereas the
literal printed formula with `-‖q‖⁻²` gives `1 / 4 ≠ 0`. -/
theorem lieDerivOneForm_beta_invNormSq_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let V : E → ℝ := fun x ↦ x 1
    let q : E := !₂[2, 0]
    let δq : E := !₂[0, 1]
    let γ₁ : E → ℝ := fun x ↦ fderiv ℝ V x (radialUnit x)
    let gradV : E → E := fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x)
    lieDerivOneForm conformalSymmSection
        (constraintOneForm (conformalParticleLagrangian 1 V) (conformalSolvfBar 1 V))
        (q, (0 : E)) ![(δq, (0 : E))] = 0 ∧
      fderiv ℝ γ₁ q δq -
        (‖q‖ ^ 2)⁻¹ * ⟪fderiv ℝ (fun x ↦ ‖x‖ • angularProj x (gradV x)) q (radialUnit q), δq⟫_ℝ =
        (1 / 4 : ℝ) := by
  intro E V q δq γ₁ gradV
  let e₁ : E := !₂[1, 0]; let e₂ : E := !₂[0, 1]
  have hV_clm : V = ⇑(innerSL ℝ e₂) := funext fun x ↦ by
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [V, e₂]
  have hV_cd : ContDiff ℝ 2 V := hV_clm ▸ (innerSL ℝ e₂).contDiff
  have hq : q ≠ 0 := fun h ↦ by simpa [q] using congr_arg (fun x : E ↦ x 0) h
  have hq_norm : ‖q‖ = 2 := by
    have hsq : ‖q‖ ^ 2 = 4 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [q]
    nlinarith [norm_nonneg q]
  have hq_unit : radialUnit q = e₁ := by
    rw [radialUnit_def, hq_norm]; dsimp only [E]
    ext i; fin_cases i <;> simp [q, e₁, PiLp.smul_apply]
  have hgradV : gradV = fun _ ↦ e₂ := funext fun x ↦ (InnerProductSpace.toDual ℝ E).injective (by
    rw [(InnerProductSpace.toDual ℝ E).apply_symm_apply, hV_clm, (innerSL ℝ e₂).fderiv]
    ext y; simp [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply])
  have hγ₁ : γ₁ = fun x ↦ ⟪radialUnit x, e₂⟫_ℝ := funext fun x ↦ by
    rw [show γ₁ x = fderiv ℝ V x (radialUnit x) from rfl, hV_clm, (innerSL ℝ e₂).fderiv,
      innerSL_apply_apply, real_inner_comm]
  have hdγ₁_val (h : E) : fderiv ℝ γ₁ q h = (1 / 2 : ℝ) * ⟪angularProj q e₂, h⟫_ℝ := by
    rw [hγ₁, (hasFDerivAt_inner_radialUnit hq e₂).fderiv, hq_norm]
    simp [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hinner_q_e2 : ⟪e₁, e₂⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [e₁, e₂]
  have hproj_e2 : angularProj q e₂ = e₂ := by
    rw [angularProj_apply, hq_unit, hinner_q_e2, zero_smul, sub_zero]
  have hd_g : fderiv ℝ (fun x ↦ ‖x‖ • angularProj x (gradV x)) q (radialUnit q) = e₂ := by
    have hproj_d : DifferentiableAt ℝ angularProj q :=
      (contDiffOn_angularProj.contDiffAt (isOpen_ne.mem_nhds hq)).differentiableAt (by simp)
    have hrad0 : fderiv ℝ (fun x ↦ angularProj x e₂) q (radialUnit q) = 0 := by
      rw [(hasFDerivAt_angularProj_apply hq e₂).fderiv]
      simp [hproj_e2, hq_unit, real_inner_comm e₁ e₂, hinner_q_e2]
    have hd_full : HasFDerivAt (fun x ↦ ‖x‖ • angularProj x e₂)
        (‖q‖ • fderiv ℝ (fun y : E ↦ angularProj y e₂) q +
          (innerSL ℝ (radialUnit q)).smulRight (angularProj q e₂)) q :=
      (hasFDerivAt_norm_of_ne_zero hq).smul
        (hproj_d.clm_apply (differentiableAt_const e₂)).hasFDerivAt
    rw [show (fun x : E ↦ ‖x‖ • angularProj x (gradV x)) = fun x ↦ ‖x‖ • angularProj x e₂ from
      funext fun x ↦ by rw [hgradV], hd_full.fderiv]
    simp [hrad0, hproj_e2, norm_radialUnit hq]
  have hlhs := (lieDerivOneForm_conformalSymmSection_beta (m := 1) hV_cd.contDiffOn
    (fun x hx ↦ constraintOneForm_conformalSolvfBar one_ne_zero hx hV_cd.contDiffAt) hq
    0 δq 0).1
  rw [hdγ₁_val (radialUnit q), hproj_e2, hq_unit, real_inner_comm e₁ e₂, hinner_q_e2, mul_zero]
    at hlhs
  have he2_norm : ⟪e₂, e₂⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [e₂]
  refine ⟨hlhs, ?_⟩
  rw [hdγ₁_val δq, hproj_e2, show δq = e₂ from rfl, he2_norm, hd_g, he2_norm, hq_norm]; norm_num

end LieDerivativeAndErratumVA1

end Papers.arxiv_2006_02614
