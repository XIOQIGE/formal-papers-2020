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

public import Papers.arxiv_2006_02614.ConformalParticlePotentials

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Section V.A.3: Conformal Particle `S₁` Hamiltonian Passage and Erratum V.A.3

Formalization of the cotangent Hamiltonian passage of Section V.A (`arXiv:2006.02614v1`, lines
2591–2627) for the conformal particle `S₁`: canonical Hamiltonian `H_C`, primary constraint
`γ^{[0]}`, integrating factor `‖q‖⁻¹`, projected flow `X_C` and total Hamiltonian `H_T`, pullback
`H_C ∘ FL = E₁`, primary constraint locus `FL(P_L) = {q ≠ 0 ∧ γ^{[0]} = 0}`, pushforwards
`d(FL)(P_{(1)}) = ‖q‖⁻¹ X_{γ^{[0]}}` and `d(FL)(X̄_L) = X_C`, Erratum V.A.3 comparing `X_{H_C}`
and `X_C` off `γ^{[1]} = 0`, SOELVF pushforward to `X_{H_T}`, `‖q‖⁻¹ {γ^{[0]}, H_T} = -γ^{[1]}`,
cotangent constraint stability Eq. (130), and a concrete Euclidean witness for all three
potential classes (Case 1, Mexican hat Case 2, and asymmetric potential) on
`EuclideanSpace ℝ (Fin 2)`, under standard Lean axioms.

## Main declarations

- **Canonical Hamiltonian and constraints**: `conformalParticleHamC`,
  `conformalParticleHamC_def`, `conformalParticleHamC_apply`,
  `conformalParticlePrimaryConstraint`, `conformalParticlePrimaryConstraint_def`,
  `conformalParticlePrimaryConstraint_apply`, `conformalParticleConstraintFactor`,
  `conformalParticleConstraintFactor_def`, `conformalParticleConstraintFactor_apply`,
  `conformalParticleHamVecC`, `conformalParticleHamVecC_def`, `conformalParticleHamVecC_apply`,
  `conformalParticleTotalHam`, `conformalParticleTotalHam_def`,
  `conformalParticleTotalHam_apply`.
- **Hamiltonian passage and Erratum V.A.3**: `conformalParticleHamC_comp_linearLegendreMap`,
  `image_linearLegendreMap_conformalParticle`,
  `hamiltonianVectorField_conformalParticlePrimaryConstraint`,
  `fderiv_linearLegendreMap_conformalSymmSection`, `fderiv_linearLegendreMap_conformalSolvfBar`,
  `hamiltonianVectorField_conformalParticleHamC`,
  `fderiv_linearLegendreMap_conformalSolvfBar_sub_hamiltonianVectorField`,
  `hamiltonianVectorField_conformalParticleHamC_eq_conformalParticleHamVecC_iff`,
  `conformalParticleHamVecC_off_constraint_counterexample`,
  `conformalParticle_soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian`,
  `conformalParticle_poissonBracket_primaryConstraint`,
  `conformalParticle_stability_cotangent_eq`, `conformalParticlePotentials_witness`.

## Source correspondence & formalization notes

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`, lines 2591–2627):
- **Erratum V.A.3** (lines 2608–2617): the projected vector field `X_C` (`conformalParticleHamVecC`,
  Eq. (129)) contains the projected force `Π(q) ∇V(q)` and equals `d(FL)(X̄_L)` on all of
  `conformalParticleDomain` (`fderiv_linearLegendreMap_conformalSolvfBar`), whereas `X_{H_C}` uses
  the full gradient `∇V(q)`. Their difference is `(0, γ^{[1]} • innerSL ℝ q̂)`, so `X_{H_C} = X_C`
  holds iff `γ^{[1]} = 0` (`conformalParticleHamVecC_off_constraint_counterexample`).
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff

private noncomputable def fromDualCLMH (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : StrongDual ℝ E →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem norm_innerSL_eqH {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (w : E) : ‖innerSL ℝ w‖ = ‖w‖ := by
  have heq : innerSL ℝ w = (InnerProductSpace.toDual ℝ E) w := by
    ext y; simp [InnerProductSpace.toDual_apply_apply]
  rw [heq, (InnerProductSpace.toDual ℝ E).norm_map]

private theorem toDual_symm_innerSLH {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (w : E) : (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ w) = w := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [LinearIsometryEquiv.apply_symm_apply]; ext y; simp [InnerProductSpace.toDual_apply_apply]

private theorem norm_fin2_sqH (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num

/-! ### Hamiltonian Passage, Erratum V.A.3, and Euclidean Witness -/

section HamiltonianPassage
section Defs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Canonical Hamiltonian `H_C(q, p) = (1 / 2) * (‖q‖^2 / m) * ‖p‖^2 + V q` (line 2597). -/
noncomputable def conformalParticleHamC (m : ℝ) (V : E → ℝ) (s : E × StrongDual ℝ E) : ℝ :=
  (1 / 2 : ℝ) * (‖s.1‖ ^ 2 / m) * ‖s.2‖ ^ 2 + V s.1

theorem conformalParticleHamC_def (m : ℝ) (V : E → ℝ) (s : E × StrongDual ℝ E) :
    conformalParticleHamC m V s = (1 / 2 : ℝ) * (‖s.1‖ ^ 2 / m) * ‖s.2‖ ^ 2 + V s.1 := by rfl

@[simp, grind =] theorem conformalParticleHamC_apply (m : ℝ) (V : E → ℝ) (q : E)
    (p : StrongDual ℝ E) :
    conformalParticleHamC m V (q, p) = (1 / 2 : ℝ) * (‖q‖ ^ 2 / m) * ‖p‖ ^ 2 + V q := by rfl

/-- Primary Hamiltonian constraint `γ^{[0]}(q, p) = p(q)` (line 2606). -/
def conformalParticlePrimaryConstraint (s : E × StrongDual ℝ E) : ℝ := s.2 s.1

theorem conformalParticlePrimaryConstraint_def (s : E × StrongDual ℝ E) :
    conformalParticlePrimaryConstraint s = s.2 s.1 := by rfl

@[simp, grind =] theorem conformalParticlePrimaryConstraint_apply (q : E)
    (p : StrongDual ℝ E) :
    conformalParticlePrimaryConstraint (q, p) = p q := by rfl

/-- Constraint integrating factor `‖q‖⁻¹` on `E × StrongDual ℝ E` (Eq. (128), line 2605). -/
noncomputable def conformalParticleConstraintFactor (s : E × StrongDual ℝ E) : ℝ := ‖s.1‖⁻¹

theorem conformalParticleConstraintFactor_def (s : E × StrongDual ℝ E) :
    conformalParticleConstraintFactor s = ‖s.1‖⁻¹ := by rfl

@[simp, grind =] theorem conformalParticleConstraintFactor_apply (q : E)
    (p : StrongDual ℝ E) :
    conformalParticleConstraintFactor (q, p) = ‖q‖⁻¹ := by rfl

/-- Projected Hamiltonian-like flow `X_C` obtained by pushing forward `X̄_L` (Eq. (129),
with `Π(q) ∇V(q)`). -/
noncomputable def conformalParticleHamVecC [FiniteDimensional ℝ E] (m : ℝ) (V : E → ℝ)
    (s : E × StrongDual ℝ E) : E × StrongDual ℝ E :=
  ((‖s.1‖ ^ 2 / m) • (InnerProductSpace.toDual ℝ E).symm s.2,
    -((‖s.1‖ * ‖s.2‖ ^ 2 / m) • innerSL ℝ (radialUnit s.1)) -
      innerSL ℝ (angularProj s.1 ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V s.1))))

theorem conformalParticleHamVecC_def [FiniteDimensional ℝ E] (m : ℝ) (V : E → ℝ)
    (s : E × StrongDual ℝ E) :
    conformalParticleHamVecC m V s =
      ((‖s.1‖ ^ 2 / m) • (InnerProductSpace.toDual ℝ E).symm s.2,
        -((‖s.1‖ * ‖s.2‖ ^ 2 / m) • innerSL ℝ (radialUnit s.1)) -
          innerSL ℝ (angularProj s.1 ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V s.1)))) := by
  rfl

@[simp, grind =] theorem conformalParticleHamVecC_apply [FiniteDimensional ℝ E] (m : ℝ)
    (V : E → ℝ) (q : E) (p : StrongDual ℝ E) :
    conformalParticleHamVecC m V (q, p) =
      ((‖q‖ ^ 2 / m) • (InnerProductSpace.toDual ℝ E).symm p,
        -((‖q‖ * ‖p‖ ^ 2 / m) • innerSL ℝ (radialUnit q)) -
          innerSL ℝ (angularProj q ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V q)))) := by
  rfl

/-- Total Hamiltonian `H_T = H_C + u_C * ‖q‖⁻¹ * γ^{[0]}` for `S₁` (line 2618). -/
noncomputable def conformalParticleTotalHam (m : ℝ) (V : E → ℝ)
    (u_C : E × StrongDual ℝ E → ℝ) (s : E × StrongDual ℝ E) : ℝ :=
  totalHamiltonian (conformalParticleHamC m V) (fun _ : Fin 1 ↦ u_C)
    (fun _ : Fin 1 ↦ conformalParticleConstraintFactor)
    (fun _ : Fin 1 ↦ conformalParticlePrimaryConstraint) s

theorem conformalParticleTotalHam_def (m : ℝ) (V : E → ℝ) (u_C : E × StrongDual ℝ E → ℝ)
    (s : E × StrongDual ℝ E) :
    conformalParticleTotalHam m V u_C s =
      totalHamiltonian (conformalParticleHamC m V) (fun _ : Fin 1 ↦ u_C)
        (fun _ : Fin 1 ↦ conformalParticleConstraintFactor)
        (fun _ : Fin 1 ↦ conformalParticlePrimaryConstraint) s := by
  rfl

@[simp, grind =] theorem conformalParticleTotalHam_apply (m : ℝ) (V : E → ℝ)
    (u_C : E × StrongDual ℝ E → ℝ) (s : E × StrongDual ℝ E) :
    conformalParticleTotalHam m V u_C s =
      conformalParticleHamC m V s + u_C s * ‖s.1‖⁻¹ * s.2 s.1 := by
  rw [conformalParticleTotalHam_def, totalHamiltonian_apply, Fin.sum_univ_one]; rfl

end Defs

section FiniteDimPassage
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pullback identity `H_C(FL u) = E₁ u` on `conformalParticleDomain` (line 2597). -/
theorem conformalParticleHamC_comp_linearLegendreMap {m : ℝ} (hm : m ≠ 0) (V : E → ℝ)
    {u : E × E} (hu : u ∈ conformalParticleDomain) :
    conformalParticleHamC m V (linearLegendreMap (conformalParticleLagrangian m V) u) =
      lagrangianLinearEnergy (conformalParticleLagrangian m V) u := by
  rcases u with ⟨q, v⟩
  have hq2 : ‖q‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (mem_conformalParticleDomain_iff.mp hu))
  have hcoeff : (‖q‖ ^ 2 / m) * (m / ‖q‖ ^ 2) ^ 2 = m / ‖q‖ ^ 2 := by
    rw [div_pow, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hm (pow_ne_zero 2 hq2)) hq2]; ring
  rw [linearLegendreMap_conformalParticle, conformalParticleHamC_apply,
    lagrangianLinearEnergy_conformalParticle, norm_smul, norm_innerSL_eqH, Real.norm_eq_abs,
    mul_pow, sq_abs, norm_angularProj_sq]
  have hterm : (1 / 2 : ℝ) * (‖q‖ ^ 2 / m) * ((m / ‖q‖ ^ 2) ^ 2 * ⟪v, angularProj q v⟫_ℝ) =
      (1 / 2 : ℝ) * ((‖q‖ ^ 2 / m) * (m / ‖q‖ ^ 2) ^ 2) * ⟪v, angularProj q v⟫_ℝ := by ring
  rw [hterm, hcoeff]

/-- Exact Legendre image / primary constraint locus `{s | s.1 ≠ 0 ∧ γ^{[0]} s = 0}` (line 2606).
-/
theorem image_linearLegendreMap_conformalParticle {m : ℝ} (hm : m ≠ 0) (V : E → ℝ) :
    linearLegendreMap (conformalParticleLagrangian (E := E) m V) '' conformalParticleDomain =
      {s : E × StrongDual ℝ E | s.1 ≠ 0 ∧ conformalParticlePrimaryConstraint s = 0} := by
  ext ⟨q, p⟩; refine ⟨?_, ?_⟩
  · rintro ⟨⟨q', v'⟩, hq', hFL⟩
    have hq0 : q' ≠ 0 := mem_conformalParticleDomain_iff.mp hq'
    rw [linearLegendreMap_conformalParticle] at hFL
    rcases Prod.ext_iff.mp hFL with ⟨rfl, rfl⟩
    exact ⟨hq0, by simp [conformalParticlePrimaryConstraint_apply, inner_angularProj_self_right]⟩
  · rintro ⟨hq, hp0⟩
    rw [conformalParticlePrimaryConstraint_apply] at hp0
    let p_vec : E := (InnerProductSpace.toDual ℝ E).symm p
    have hp_orth : ⟪radialUnit q, p_vec⟫_ℝ = 0 := by
      rw [real_inner_comm, radialUnit_def, real_inner_smul_right,
        InnerProductSpace.toDual_symm_apply, hp0, mul_zero]
    have hp_proj : angularProj q p_vec = p_vec := (angularProj_eq_self_iff q p_vec).mpr hp_orth
    have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    refine ⟨(q, (‖q‖ ^ 2 / m) • p_vec), mem_conformalParticleDomain_iff.mpr hq, ?_⟩
    rw [linearLegendreMap_conformalParticle]
    refine Prod.ext rfl (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [map_smul, hp_proj, smul_apply, innerSL_apply_apply, smul_eq_mul]
    dsimp only [p_vec]; rw [InnerProductSpace.toDual_symm_apply]; field_simp [hm, hnq]

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_conformalParticlePrimaryConstraint (s : E × StrongDual ℝ E) :
    HasFDerivAt conformalParticlePrimaryConstraint
      (s.2.comp (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) +
        (ContinuousLinearMap.apply ℝ ℝ s.1).comp
          (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))) s := by
  have heq : (conformalParticlePrimaryConstraint : E × StrongDual ℝ E → ℝ) = fun x ↦ x.2 x.1 :=
    funext conformalParticlePrimaryConstraint_def
  rw [heq]
  exact ((hasFDerivAt_snd (𝕜 := ℝ)).clm_apply (hasFDerivAt_fst (𝕜 := ℝ))).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ by simp [add_comm])

omit [FiniteDimensional ℝ E] in
private theorem conformalParticlePrimaryConstraint_linearLegendreMap (m : ℝ) (V : E → ℝ)
    (q v : E) :
    conformalParticlePrimaryConstraint
        (linearLegendreMap (conformalParticleLagrangian m V) (q, v)) = 0 := by
  rw [linearLegendreMap_conformalParticle, conformalParticlePrimaryConstraint_apply, smul_apply,
    innerSL_apply_apply, inner_angularProj_self_right, smul_zero]

omit [FiniteDimensional ℝ E] in
private theorem differentiableAt_conformalParticleConstraintFactor {s : E × StrongDual ℝ E}
    (hq : s.1 ≠ 0) : DifferentiableAt ℝ conformalParticleConstraintFactor s := by
  have heq : (conformalParticleConstraintFactor : E × StrongDual ℝ E → ℝ) = fun x ↦ ‖x.1‖⁻¹ :=
    funext conformalParticleConstraintFactor_def
  rw [heq]
  exact ((hasFDerivAt_inv_norm hq).comp s (hasFDerivAt_fst (𝕜 := ℝ))).differentiableAt

/-- Hamiltonian vector field of `γ^{[0]}`: `X_{γ^{[0]}}(q, p) = (q, -p)`. -/
theorem hamiltonianVectorField_conformalParticlePrimaryConstraint (s : E × StrongDual ℝ E) :
    (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
        conformalParticlePrimaryConstraint s = (s.1, -s.2) := by
  rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff]
  intro ⟨dq, dp⟩
  rw [strongDualCotangentSymplecticForm_apply,
    (hasFDerivAt_conformalParticlePrimaryConstraint s).fderiv]
  simp only [add_apply, comp_apply, coe_fst', coe_snd', apply_apply, neg_apply, sub_neg_eq_add]
  ring

/-- Pushforward of `P_{(1)}`: `d(FL)(P_{(1)}) = ‖q‖⁻¹ • X_{γ^{[0]}} = (q̂, -‖q‖⁻¹ • p)` (Eqs.
2600–2605). -/
theorem fderiv_linearLegendreMap_conformalSymmSection (m : ℝ) (V : E → ℝ) {q : E} (hq : q ≠ 0)
    (v : E) :
    let s := linearLegendreMap (conformalParticleLagrangian m V) (q, v)
    fderiv ℝ (linearLegendreMap (conformalParticleLagrangian m V)) (q, v)
        (conformalSymmSection (q, v)) =
      conformalParticleConstraintFactor s •
        (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
          conformalParticlePrimaryConstraint s ∧
    fderiv ℝ (linearLegendreMap (conformalParticleLagrangian m V)) (q, v)
        (conformalSymmSection (q, v)) =
      (radialUnit q, -(‖q‖⁻¹ • s.2)) := by
  intro s
  have hpush : fderiv ℝ (linearLegendreMap (conformalParticleLagrangian m V)) (q, v)
      (conformalSymmSection (q, v)) = (radialUnit q, -(‖q‖⁻¹ • s.2)) := by
    rw [conformalSymmSection_apply, fderiv_linearLegendreMap_conformalParticle_apply m V hq]
    refine Prod.ext rfl (ContinuousLinearMap.ext fun w ↦ ?_)
    have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    dsimp only [s]; rw [linearLegendreMap_conformalParticle]
    simp only [add_apply, lagrangianMixedDeriv_conformalParticle_apply m V hq,
      lagrangianHessian_conformalParticle, inner_radialUnit_self hq, angularProj_radialUnit,
      inner_radialUnit_angularProj, inner_zero_right, map_smul, neg_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [inner_angularProj_left q v w]; field_simp [hnq]; ring
  have hham : conformalParticleConstraintFactor s •
      (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
        conformalParticlePrimaryConstraint s = (radialUnit q, -(‖q‖⁻¹ • s.2)) := by
    rw [hamiltonianVectorField_conformalParticlePrimaryConstraint,
      conformalParticleConstraintFactor_apply]
    dsimp only [s]
    rw [linearLegendreMap_conformalParticle]
    ext <;> simp [radialUnit_def, smul_neg]
  exact ⟨hpush.trans hham.symm, hpush⟩

/-- Pushforward of `X̄_L` equals `X_C` (`conformalParticleHamVecC`) on all of
`conformalParticleDomain` (Eq. (129)). -/
theorem fderiv_linearLegendreMap_conformalSolvfBar {m : ℝ} (hm : m ≠ 0) (V : E → ℝ) {q : E}
    (hq : q ≠ 0) (v : E) :
    fderiv ℝ (linearLegendreMap (conformalParticleLagrangian m V)) (q, v)
        (conformalSolvfBar m V (q, v)) =
      conformalParticleHamVecC m V
        (linearLegendreMap (conformalParticleLagrangian m V) (q, v)) := by
  have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  rw [conformalSolvfBar_apply, fderiv_linearLegendreMap_conformalParticle_apply m V hq,
    conformalParticleHamVecC_apply, linearLegendreMap_conformalParticle]
  dsimp only
  rw [map_smul, toDual_symm_innerSLH, smul_smul, norm_smul, norm_innerSL_eqH, Real.norm_eq_abs,
    mul_pow, sq_abs, norm_angularProj_sq]
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun w ↦ ?_)
  · rw [show (‖q‖ ^ 2 / m) * (m / ‖q‖ ^ 2) = 1 by field_simp [hm, hnq], one_smul]
  · simp only [add_apply, lagrangianMixedDeriv_conformalParticle_apply m V hq,
      inner_radialUnit_angularProj, mul_zero, zero_mul, angularProj_angularProj,
      lagrangianHessian_conformalParticle, map_sub, map_smul, sub_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, neg_apply]
    rw [inner_angularProj_left q v (angularProj q w), angularProj_angularProj,
      inner_angularProj_left q v w, inner_angularProj_left q _ w]
    field_simp [hm, hnq]; ring

private theorem hasFDerivAt_conformalParticleHamC {m : ℝ} (hm : m ≠ 0) {V : E → ℝ}
    {s : E × StrongDual ℝ E} (hq : s.1 ≠ 0) (hV : DifferentiableAt ℝ V s.1) :
    HasFDerivAt (conformalParticleHamC m V)
      (((‖s.1‖ * ‖s.2‖ ^ 2 / m) • innerSL ℝ (radialUnit s.1) + fderiv ℝ V s.1).comp
          (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) +
        ((‖s.1‖ ^ 2 / m) • ContinuousLinearMap.apply ℝ ℝ
            ((InnerProductSpace.toDual ℝ E).symm s.2)).comp
          (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))) s := by
  let e : StrongDual ℝ E →L[ℝ] E := fromDualCLMH E
  have h1 : HasFDerivAt (fun x : E × StrongDual ℝ E ↦ ‖x.1‖ ^ 2)
      (((2 : ℝ) • innerSL ℝ s.1).comp (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E))) s :=
    ((hasStrictFDerivAt_norm_sq s.1).hasFDerivAt.comp s hasFDerivAt_fst).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ by simp [nsmul_eq_mul])
  have h2_fun : (fun x : E × StrongDual ℝ E ↦ ‖x.2‖ ^ 2) = fun x ↦ ‖e x.2‖ ^ 2 :=
    funext fun x ↦ by
      change ‖x.2‖ ^ 2 = ‖(InnerProductSpace.toDual ℝ E).symm x.2‖ ^ 2
      rw [(InnerProductSpace.toDual ℝ E).symm.norm_map]
  have h2 : HasFDerivAt (fun x : E × StrongDual ℝ E ↦ ‖x.2‖ ^ 2)
      (((2 : ℝ) • ContinuousLinearMap.apply ℝ ℝ (e s.2)).comp
        (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))) s := by
    rw [h2_fun]
    refine ((hasStrictFDerivAt_norm_sq (e s.2)).hasFDerivAt.comp s
      (e.hasFDerivAt.comp s hasFDerivAt_snd)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    simp only [comp_apply, coe_snd', smul_apply, innerSL_apply_apply, apply_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    rw [real_inner_comm (e dp) (e s.2)]
    change 2 * ⟪(InnerProductSpace.toDual ℝ E).symm dp,
      (InnerProductSpace.toDual ℝ E).symm s.2⟫_ℝ = _
    rw [InnerProductSpace.toDual_symm_apply]; rfl
  have heq : (conformalParticleHamC m V) =
      fun x ↦ ((1 / (2 * m)) * ‖x.1‖ ^ 2) * ‖x.2‖ ^ 2 + V x.1 := by
    ext x; rw [conformalParticleHamC_def]; ring
  rw [heq]
  refine (((h1.const_mul (1 / (2 * m))).mul h2).add
    (hV.hasFDerivAt.comp s hasFDerivAt_fst)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dq, dp⟩
  simp only [add_apply, comp_apply, coe_fst', coe_snd', smul_apply, innerSL_apply_apply,
    apply_apply, smul_eq_mul, radialUnit_def, real_inner_smul_left]
  have hnq : ‖s.1‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  change _ = ((‖s.1‖ * ‖s.2‖ ^ 2 / m) * (‖s.1‖⁻¹ * ⟪s.1, dq⟫_ℝ) + fderiv ℝ V s.1 dq) +
    (‖s.1‖ ^ 2 / m) * dp (e s.2)
  field_simp [hm, hnq]; ring

/-- Hamiltonian vector field `X_{H_C}` of `conformalParticleHamC m V` at `s.1 ≠ 0`. -/
theorem hamiltonianVectorField_conformalParticleHamC {m : ℝ} (hm : m ≠ 0) {V : E → ℝ}
    {s : E × StrongDual ℝ E} (hq : s.1 ≠ 0) (hV : DifferentiableAt ℝ V s.1) :
    (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
        (conformalParticleHamC m V) s =
      ((‖s.1‖ ^ 2 / m) • (InnerProductSpace.toDual ℝ E).symm s.2,
        -((‖s.1‖ * ‖s.2‖ ^ 2 / m) • innerSL ℝ (radialUnit s.1)) - fderiv ℝ V s.1) := by
  rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff]
  intro ⟨dq, dp⟩
  rw [strongDualCotangentSymplecticForm_apply, (hasFDerivAt_conformalParticleHamC hm hq hV).fderiv]
  simp only [add_apply, comp_apply, coe_fst', coe_snd', sub_apply, neg_apply, smul_apply,
    innerSL_apply_apply, apply_apply, smul_eq_mul, map_smul]
  ring

/-- **Erratum V.A.3** (`CombConDyn_JOPC_PublishedVersion_20200519.tex`, lines 2608–2617):
`d(FL)(X̄_L) - X_{H_C} = (0, γ^{[1]} • innerSL ℝ q̂)` everywhere on `conformalParticleDomain`. -/
theorem fderiv_linearLegendreMap_conformalSolvfBar_sub_hamiltonianVectorField {m : ℝ}
    (hm : m ≠ 0) {V : E → ℝ} {q : E} (hq : q ≠ 0) (hV : DifferentiableAt ℝ V q) (v : E) :
    let s := linearLegendreMap (conformalParticleLagrangian m V) (q, v)
    fderiv ℝ (linearLegendreMap (conformalParticleLagrangian m V)) (q, v)
          (conformalSolvfBar m V (q, v)) -
        (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
          (conformalParticleHamC m V) s =
      (0, conformalFirstConstraint V (q, v) • innerSL ℝ (radialUnit q)) := by
  intro s
  have hs1 : s.1 = q := by dsimp only [s]; rw [linearLegendreMap_conformalParticle]
  rw [fderiv_linearLegendreMap_conformalSolvfBar hm V hq v,
    hamiltonianVectorField_conformalParticleHamC hm (by rw [hs1]; exact hq)
      (by rw [hs1]; exact hV), conformalParticleHamVecC_apply]
  dsimp only [s]; rw [linearLegendreMap_conformalParticle]
  refine Prod.ext (sub_self _) (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [Prod.snd_sub, sub_apply, neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    conformalFirstConstraint_apply]
  rw [inner_angularProj_left, InnerProductSpace.toDual_symm_apply, angularProj_apply q w, map_sub,
    map_smul, smul_eq_mul]
  ring

/-- `X_{H_C}(FL u) = X_C(FL u)` iff `γ^{[1]}(u) = 0`. -/
theorem hamiltonianVectorField_conformalParticleHamC_eq_conformalParticleHamVecC_iff {m : ℝ}
    (hm : m ≠ 0) {V : E → ℝ} {q : E} (hq : q ≠ 0) (hV : DifferentiableAt ℝ V q) (v : E) :
    let s := linearLegendreMap (conformalParticleLagrangian m V) (q, v)
    (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
        (conformalParticleHamC m V) s = conformalParticleHamVecC m V s ↔
      conformalFirstConstraint V (q, v) = 0 := by
  intro s
  have hsub := fderiv_linearLegendreMap_conformalSolvfBar_sub_hamiltonianVectorField hm hq hV v
  dsimp only at hsub; rw [fderiv_linearLegendreMap_conformalSolvfBar hm V hq v] at hsub
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, sub_self, Prod.ext_iff] at hsub
    have h0 := congr_arg (fun α : StrongDual ℝ E ↦ α (radialUnit q)) hsub.2.symm
    simp only [Prod.snd_zero, zero_apply, smul_apply, innerSL_apply_apply,
      inner_radialUnit_self hq, smul_eq_mul, mul_one] at h0
    exact h0
  · rw [h, zero_smul, Prod.mk_zero_zero, sub_eq_zero] at hsub; exact hsub.symm

/-- **Erratum V.A.3 counterexample** (lines 2608–2617): on `EuclideanSpace ℝ (Fin 2)` with
`m = 1`, `V q = q 0`, `q = !₂[1, 0]`, `v = !₂[0, 1]`, we have `(q, v) ∈ conformalParticleDomain`,
`γ^{[1]}(q, v) = 1 ≠ 0`, `d(FL)(X̄_L) = X_C`, and `X_{H_C}(FL(q, v)) ≠ X_C(FL(q, v))`. -/
theorem conformalParticleHamVecC_off_constraint_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let V : E → ℝ := fun q ↦ q 0
    let q : E := !₂[1, 0]
    let v : E := !₂[0, 1]
    let u : E × E := (q, v)
    let s := linearLegendreMap (conformalParticleLagrangian 1 V) u
    u ∈ conformalParticleDomain ∧ conformalFirstConstraint V u = 1 ∧
      conformalFirstConstraint V u ≠ 0 ∧
      fderiv ℝ (linearLegendreMap (conformalParticleLagrangian 1 V)) u
          (conformalSolvfBar 1 V u) = conformalParticleHamVecC 1 V s ∧
      (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
          (conformalParticleHamC 1 V) s ≠ conformalParticleHamVecC 1 V s := by
  intro E V q v u s
  let e₀ : E := !₂[1, 0]
  have hV_clm : V = ⇑(innerSL ℝ e₀) := funext fun x ↦ by
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [V, e₀]
  have hq : q ≠ 0 := fun h ↦ by simpa [q] using congr_arg (fun x : E ↦ x 0) h
  have hqn : ‖q‖ = 1 := by nlinarith [norm_nonneg q, norm_fin2_sqH 1 0]
  have hγ : conformalFirstConstraint V u = 1 := by
    dsimp only [u]; rw [conformalFirstConstraint_apply, hV_clm, (innerSL ℝ e₀).fderiv,
      innerSL_apply_apply, radialUnit_def, hqn, inv_one, one_smul, show q = e₀ from rfl,
      PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [e₀]
  have hpush := fderiv_linearLegendreMap_conformalSolvfBar (m := 1) one_ne_zero V hq v
  have hdiff := hamiltonianVectorField_conformalParticleHamC_eq_conformalParticleHamVecC_iff
    (m := 1) one_ne_zero hq (hV_clm ▸ (innerSL ℝ e₀).differentiableAt) v
  exact ⟨mem_conformalParticleDomain_iff.mpr hq, hγ, by rw [hγ]; exact one_ne_zero, hpush,
    mt hdiff.mp (by rw [hγ]; exact one_ne_zero)⟩

/-- On `firstOrderConstraintSet (L₁ m V) conformalParticleDomain`, every SOELVF
`X_EL = X̄_L + u_coeff • P_{(1)} + G₀` pushes forward to `X_{H_T}` (lines 2618–2619). -/
theorem conformalParticle_soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian
    {m : ℝ} (hm : m ≠ 0) {V : E → ℝ} (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0})
    {u : E × E} (hu : u ∈ firstOrderConstraintSet (conformalParticleLagrangian m V)
      conformalParticleDomain)
    {G₀ : E × E → E × E} (hG₀ : G₀ u ∈ vertNullSubspace (conformalParticleLagrangian m V) u)
    {u_coeff : E × E → ℝ} {u_C : E × StrongDual ℝ E → ℝ}
    (hu_C : DifferentiableAt ℝ u_C (linearLegendreMap (conformalParticleLagrangian m V) u))
    (hu_eq : u_coeff u = u_C (linearLegendreMap (conformalParticleLagrangian m V) u)) :
    let L := conformalParticleLagrangian (E := E) m V
    let X_EL := conformalSolvfBar m V + (fun x ↦ u_coeff x • conformalSymmSection x) + G₀
    let H_T := conformalParticleTotalHam m V u_C
    let Ω_can := strongDualCotangentSymplecticForm (V := E)
    fderiv ℝ (linearLegendreMap L) u (X_EL u) =
      Ω_can.hamiltonianVectorField H_T (linearLegendreMap L u) ∧
    (cotangentSymplecticOneFormCLM
      (Ω_can.hamiltonianVectorField H_T (linearLegendreMap L u))).compContinuousLinearMap
        (fderiv ℝ (linearLegendreMap L) u) =
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ) (0 : Fin 1))
        (fderiv ℝ (lagrangianLinearEnergy L) u) := by
  intro L X_EL H_T Ω_can
  rcases u with ⟨q, v⟩
  rcases (mem_firstOrderConstraintSet_conformalParticle_iff hm
    (hV.differentiableOn (by simp))).mp hu with ⟨hq, hγ⟩
  have hV2 : ContDiffAt ℝ 2 V q := hV.contDiffAt (isOpen_ne.mem_nhds hq)
  have hXbar : fderiv ℝ (linearLegendreMap L) (q, v) (conformalSolvfBar m V (q, v)) =
      Ω_can.hamiltonianVectorField (conformalParticleHamC m V) (linearLegendreMap L (q, v)) := by
    rw [fderiv_linearLegendreMap_conformalSolvfBar hm V hq v,
      (hamiltonianVectorField_conformalParticleHamC_eq_conformalParticleHamVecC_iff hm hq
        (hV2.differentiableAt two_ne_zero) v).mpr hγ]
  have hs1 : (linearLegendreMap (conformalParticleLagrangian m V) (q, v)).1 = q := by
    rw [linearLegendreMap_conformalParticle]
  have hsq : (linearLegendreMap (conformalParticleLagrangian m V) (q, v)).1 ≠ 0 := by
    rw [hs1]; exact hq
  have hsV : DifferentiableAt ℝ V
      (linearLegendreMap (conformalParticleLagrangian m V) (q, v)).1 := by
    rw [hs1]; exact hV2.differentiableAt two_ne_zero
  have hmain := soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian (N₀ := 1)
    (G₀ := G₀) (P := fun _ : Fin 1 ↦ conformalSymmSection) (u_coeff := fun _ ↦ u_coeff)
    isOpen_conformalParticleDomain (mem_conformalParticleDomain_iff.mpr hq)
    (contDiffAt_conformalParticleLagrangian m hq hV2) hXbar
    (fun _ ↦ (fderiv_linearLegendreMap_conformalSymmSection m V hq v).1) hG₀
    (fun _ ↦ hu_eq) (hasFDerivAt_conformalParticleHamC hm hsq hsV).differentiableAt
    (fun _ ↦ hu_C) (fun _ ↦ differentiableAt_conformalParticleConstraintFactor hsq)
    (fun _ ↦ (hasFDerivAt_conformalParticlePrimaryConstraint _).differentiableAt)
    (fun ⟨qx, vx⟩ _ _ ↦ conformalParticlePrimaryConstraint_linearLegendreMap m V qx vx)
    (fun x hx ↦ conformalParticleHamC_comp_linearLegendreMap hm V hx)
  dsimp only at hmain
  have hXeq : (((conformalSolvfBar m V + fun x ↦ ∑ _ : Fin 1, u_coeff x • conformalSymmSection x) +
      G₀) : E × E → E × E) (q, v) = X_EL (q, v) := by simp [X_EL]
  have hHT_eq : totalHamiltonian (conformalParticleHamC m V) (fun _ ↦ u_C)
      (fun _ ↦ conformalParticleConstraintFactor)
      (fun _ ↦ conformalParticlePrimaryConstraint) = H_T := rfl
  rw [hXeq, hHT_eq] at hmain
  exact ⟨hmain.1, hmain.2.2⟩

/-- Primary-constraint Poisson bracket identity: `‖q‖⁻¹ * {γ^{[0]}, H_T}(FL u) = -γ^{[1]}(u)`
throughout `conformalParticleDomain`. -/
theorem conformalParticle_poissonBracket_primaryConstraint {m : ℝ} (hm : m ≠ 0) {V : E → ℝ}
    (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0}) {u : E × E} (hu : u ∈ conformalParticleDomain)
    {u_C : E × StrongDual ℝ E → ℝ}
    (hu_C : DifferentiableAt ℝ u_C (linearLegendreMap (conformalParticleLagrangian m V) u)) :
    let L := conformalParticleLagrangian (E := E) m V
    let H_T := conformalParticleTotalHam m V u_C
    let Ω_can := strongDualCotangentSymplecticForm (V := E)
    conformalParticleConstraintFactor (linearLegendreMap L u) *
        Ω_can.poissonBracket conformalParticlePrimaryConstraint H_T (linearLegendreMap L u) =
      -conformalFirstConstraint V u ∧
    -(conformalParticleConstraintFactor (linearLegendreMap L u) *
        Ω_can.poissonBracket H_T conformalParticlePrimaryConstraint (linearLegendreMap L u)) =
      -conformalFirstConstraint V u := by
  intro L H_T Ω_can
  rcases u with ⟨q, v⟩
  have hq : q ≠ 0 := mem_conformalParticleDomain_iff.mp hu
  have hV2 : ContDiffAt ℝ 2 V q := hV.contDiffAt (isOpen_ne.mem_nhds hq)
  have hs1 : (linearLegendreMap (conformalParticleLagrangian m V) (q, v)).1 = q := by
    rw [linearLegendreMap_conformalParticle]
  have hsq : (linearLegendreMap (conformalParticleLagrangian m V) (q, v)).1 ≠ 0 := by
    rw [hs1]; exact hq
  have hsV : DifferentiableAt ℝ V
      (linearLegendreMap (conformalParticleLagrangian m V) (q, v)).1 := by
    rw [hs1]; exact hV2.differentiableAt two_ne_zero
  have hpb := mul_poissonBracket_primaryConstraint_totalHamiltonian (N₀ := 1)
    isOpen_conformalParticleDomain hu (contDiffAt_conformalParticleLagrangian m hq hV2)
    (P := fun _ ↦ conformalSymmSection) (u_C := fun _ ↦ u_C)
    (f := fun _ ↦ conformalParticleConstraintFactor)
    (γ₀ := fun _ ↦ conformalParticlePrimaryConstraint) 0
    (conformalSymmSection_mem_omegaLKer hm hu hV2)
    (fderiv_linearLegendreMap_conformalSymmSection m V hq v).1
    (hasFDerivAt_conformalParticleHamC hm hsq hsV).differentiableAt (fun _ ↦ hu_C)
    (fun _ ↦ differentiableAt_conformalParticleConstraintFactor hsq)
    (fun _ ↦ (hasFDerivAt_conformalParticlePrimaryConstraint _).differentiableAt)
    (fun ⟨qx, vx⟩ _ _ ↦ conformalParticlePrimaryConstraint_linearLegendreMap m V qx vx)
    (fun x hx ↦ conformalParticleHamC_comp_linearLegendreMap hm V hx)
  have hγ1_eq : firstOrderConstraintFun L (fun x ↦ (conformalSymmSection x).1) (q, v) =
      conformalFirstConstraint V (q, v) := by
    rw [firstOrderConstraintFun_def, conformalSymmSection_apply,
      solvfForceForm_conformalParticle_radialUnit m hq (hV2.differentiableAt two_ne_zero) v]
  rwa [hγ1_eq] at hpb

/-- Projected constraint stability Eq. (130):
`L_{X̄_L + mult • P_{(1)}} γ^{[1]} = (‖q‖^2 / m) * p_sharp · ∇γ^{[1]} + mult * U^q_{(1)} γ^{[1]}`
on `s = FL(q, v)`, coinciding with `{γ^{[1]}_C, H_T}(FL(q, v))` when `mult(q, v) = u_C(FL(q, v))`.
-/
theorem conformalParticle_stability_cotangent_eq {m : ℝ} (hm : m ≠ 0) {V : E → ℝ} {q : E}
    (hq : q ≠ 0) (hV : ContDiffAt ℝ 2 V q) (v : E) (mult : E × E → ℝ)
    (u_C : E × StrongDual ℝ E → ℝ) :
    let L := conformalParticleLagrangian (E := E) m V
    let s := linearLegendreMap L (q, v)
    let p_sharp := (InnerProductSpace.toDual ℝ E).symm s.2
    let γ₁ : E → ℝ := fun x ↦ conformalFirstConstraint V (x, 0)
    let H_T := conformalParticleTotalHam m V u_C
    let Ω_can := strongDualCotangentSymplecticForm (V := E)
    fderiv ℝ (conformalFirstConstraint V) (q, v)
        (conformalSolvfBar m V (q, v) + mult (q, v) • conformalSymmSection (q, v)) =
      (‖s.1‖ ^ 2 / m) * fderiv ℝ γ₁ s.1 p_sharp + mult (q, v) * fderiv ℝ γ₁ s.1 (radialUnit s.1) ∧
    (mult (q, v) = u_C s → DifferentiableAt ℝ u_C s →
      Ω_can.poissonBracket (fun y ↦ γ₁ y.1) H_T s =
        (‖s.1‖ ^ 2 / m) * fderiv ℝ γ₁ s.1 p_sharp +
          u_C s * fderiv ℝ γ₁ s.1 (radialUnit s.1)) := by
  intro L s p_sharp γ₁ H_T Ω_can
  have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hs1 : s.1 = q := by dsimp only [s, L]; rw [linearLegendreMap_conformalParticle]
  have hsq : s.1 ≠ 0 := by rw [hs1]; exact hq
  have hsV : DifferentiableAt ℝ V s.1 := by rw [hs1]; exact hV.differentiableAt two_ne_zero
  have hp_eq : p_sharp = (m / ‖q‖ ^ 2) • angularProj q v := by
    dsimp only [p_sharp, s, L]
    rw [linearLegendreMap_conformalParticle, map_smul, toDual_symm_innerSLH]
  have hscaled : (‖s.1‖ ^ 2 / m) • p_sharp = angularProj q v := by
    rw [hs1, hp_eq, smul_smul, show (‖q‖ ^ 2 / m) * (m / ‖q‖ ^ 2) = 1 by field_simp [hm, hnq],
      one_smul]
  have hγ₁_eq : (fun x : E ↦ fderiv ℝ V x (radialUnit x)) = γ₁ :=
    funext fun x ↦ (conformalFirstConstraint_apply V x 0).symm
  have h1 : fderiv ℝ (conformalFirstConstraint V) (q, v)
      (conformalSolvfBar m V (q, v) + mult (q, v) • conformalSymmSection (q, v)) =
      (‖s.1‖ ^ 2 / m) * fderiv ℝ γ₁ s.1 p_sharp +
        mult (q, v) * fderiv ℝ γ₁ s.1 (radialUnit s.1) := by
    rw [fderiv_conformalFirstConstraint_soelvf m hq hV v mult,
      fderiv_conformalFirstConstraint_apply hq hV, hγ₁_eq, hs1, ← smul_eq_mul (‖q‖ ^ 2 / m),
      ← map_smul, show (‖q‖ ^ 2 / m) • p_sharp = angularProj q v from hs1 ▸ hscaled]
    simp_rw [conformalFirstConstraint_apply, hγ₁_eq]
  refine ⟨h1, fun hmu hu_C ↦ ?_⟩
  have hγ₁_d : DifferentiableAt ℝ γ₁ s.1 := by
    rw [hs1, ← hγ₁_eq]; exact differentiableAt_conformalFirstConstraint_fst hq hV
  have hcomp_fd : fderiv ℝ (fun y : E × StrongDual ℝ E ↦ γ₁ y.1) s =
      (fderiv ℝ γ₁ s.1).comp (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) :=
    (hγ₁_d.hasFDerivAt.comp s (hasFDerivAt_fst (𝕜 := ℝ))).fderiv
  have hprim : conformalParticlePrimaryConstraint s = 0 :=
    conformalParticlePrimaryConstraint_linearLegendreMap m V q v
  have hXHT : Ω_can.hamiltonianVectorField H_T s =
      Ω_can.hamiltonianVectorField (conformalParticleHamC m V) s +
        (u_C s * conformalParticleConstraintFactor s) •
          Ω_can.hamiltonianVectorField conformalParticlePrimaryConstraint s := by
    have hraw := hamiltonianVectorField_totalHamiltonian_on_primaryConstraint Ω_can
      (N₀ := 1) (hasFDerivAt_conformalParticleHamC hm hsq hsV).differentiableAt (fun _ ↦ hu_C)
      (fun _ ↦ differentiableAt_conformalParticleConstraintFactor hsq)
      (fun _ ↦ (hasFDerivAt_conformalParticlePrimaryConstraint s).differentiableAt)
      (fun _ ↦ hprim)
    rw [Fin.sum_univ_one] at hraw
    rwa [show totalHamiltonian (conformalParticleHamC m V) (fun _ : Fin 1 ↦ u_C)
      (fun _ : Fin 1 ↦ conformalParticleConstraintFactor)
      (fun _ : Fin 1 ↦ conformalParticlePrimaryConstraint) = H_T from
      (funext (conformalParticleTotalHam_def m V u_C)).symm] at hraw
  rw [Ω_can.poissonBracket_eq_fderiv, hXHT, hcomp_fd, comp_apply, coe_fst',
    hamiltonianVectorField_conformalParticleHamC hm hsq hsV,
    hamiltonianVectorField_conformalParticlePrimaryConstraint,
    conformalParticleConstraintFactor_apply]
  simp only [Prod.fst_add, Prod.smul_fst, map_add, map_smul, smul_eq_mul]
  rw [radialUnit_def, map_smul, smul_eq_mul]; dsimp only [p_sharp, s]; ring

/-- Comprehensive Euclidean witness on `E = EuclideanSpace ℝ (Fin 2)` (`m = 1`) instantiating
Case 1 (`V₁ q = q 0 / ‖q‖`), Case 2 (`V₂ = mexicanHatPotential 4 1`), and an asymmetric potential
(`V₃ q = (1 / 2) * (‖q‖ - 1)^2 + q 0`) together with SOELVF stability and Hamiltonian passage. -/
theorem conformalParticlePotentials_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let V₁ : E → ℝ := fun q ↦ q 0 / ‖q‖
    let q₁ : E := !₂[0, 1]
    let v₁ : E := !₂[1, 0]
    let V₂ : E → ℝ := mexicanHatPotential 4 1
    let q₂ : E := !₂[2, 0]
    let v₂ : E := !₂[0, 1]
    let V₃ : E → ℝ := fun q ↦ (1 / 2 : ℝ) * (‖q‖ - 1) ^ 2 + q 0
    let q₃ : E := !₂[0, 1]
    let v₃ : E := !₂[1, 0]
    let Ω_can := strongDualCotangentSymplecticForm (V := E)
    (ContDiffOn ℝ 2 V₁ {q : E | q ≠ 0} ∧
      IsSymmetryGeneratorOn (conformalParticleLagrangian 1 V₁) conformalParticleDomain
        (conformalSolvfBar 1 V₁) conformalSymmSection ∧
      (∀ q : E, q ≠ 0 → ∀ v : E, conformalFirstConstraint V₁ (q, v) = 0) ∧
      (∀ q : E, q ≠ 0 → ∀ v : E, ∀ mult : E × E → ℝ,
        fderiv ℝ (conformalFirstConstraint V₁) (q, v)
          (conformalSolvfBar 1 V₁ (q, v) + mult (q, v) • conformalSymmSection (q, v)) = 0) ∧
      conformalParticleLagrangian 1 V₁ ((2 : ℝ) • q₁, (3 : ℝ) • q₁ + (2 : ℝ) • v₁) =
        conformalParticleLagrangian 1 V₁ (q₁, v₁)) ∧
    (IsSymmetryGeneratorOn (conformalParticleLagrangian 1 V₂) conformalParticleDomain
        (conformalSolvfBar 1 V₂) conformalSymmSection ∧
      (q₂, v₂) ∈ firstOrderConstraintSet (conformalParticleLagrangian 1 V₂)
        conformalParticleDomain ∧
      (∀ mult : E × E → ℝ,
        fderiv ℝ (conformalFirstConstraint V₂) (q₂, v₂)
          (conformalSolvfBar 1 V₂ (q₂, v₂) + mult (q₂, v₂) • conformalSymmSection (q₂, v₂)) = 0 ↔
          mult (q₂, v₂) = 0) ∧
      fderiv ℝ (linearLegendreMap (conformalParticleLagrangian 1 V₂)) (q₂, v₂)
          (conformalSolvfBar 1 V₂ (q₂, v₂)) =
        Ω_can.hamiltonianVectorField (conformalParticleTotalHam 1 V₂ (fun _ ↦ 0))
          (linearLegendreMap (conformalParticleLagrangian 1 V₂) (q₂, v₂)) ∧
      conformalParticleLagrangian 1 V₂ ((2 : ℝ) • q₂, 0) ≠
        conformalParticleLagrangian 1 V₂ (q₂, 0)) ∧
    (ContDiffOn ℝ 2 V₃ {q : E | q ≠ 0} ∧
      (q₃, v₃) ∈ firstOrderConstraintSet (conformalParticleLagrangian 1 V₃)
        conformalParticleDomain ∧
      ¬ IsSymmetryGeneratorOn (conformalParticleLagrangian 1 V₃) conformalParticleDomain
        (conformalSolvfBar 1 V₃) conformalSymmSection ∧
      (∀ mult : E × E → ℝ,
        fderiv ℝ (conformalFirstConstraint V₃) (q₃, v₃)
          (conformalSolvfBar 1 V₃ (q₃, v₃) + mult (q₃, v₃) • conformalSymmSection (q₃, v₃)) = 0 ↔
          mult (q₃, v₃) = -1) ∧
      fderiv ℝ (linearLegendreMap (conformalParticleLagrangian 1 V₃)) (q₃, v₃)
          (conformalSolvfBar 1 V₃ (q₃, v₃) + (-1 : ℝ) • conformalSymmSection (q₃, v₃)) =
        Ω_can.hamiltonianVectorField (conformalParticleTotalHam 1 V₃ (fun _ ↦ -1))
          (linearLegendreMap (conformalParticleLagrangian 1 V₃) (q₃, v₃)) ∧
      Ω_can.poissonBracket (fun y ↦ conformalFirstConstraint V₃ (y.1, 0))
          (conformalParticleTotalHam 1 V₃ (fun _ ↦ -1))
          (linearLegendreMap (conformalParticleLagrangian 1 V₃) (q₃, v₃)) = 0) := by
  intro E V₁ q₁ v₁ V₂ q₂ v₂ V₃ q₃ v₃ Ω_can
  let e₀ : E := !₂[1, 0]; let e₁ : E := !₂[0, 1]
  have hinner0 (x : E) : ⟪e₀, x⟫_ℝ = x 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀]
  have he0_norm : ‖e₀‖ = 1 := by nlinarith [norm_nonneg e₀, norm_fin2_sqH 1 0]
  have he1_norm : ‖e₁‖ = 1 := by nlinarith [norm_nonneg e₁, norm_fin2_sqH 0 1]
  have hq₁ : q₁ ≠ 0 := fun h ↦ by simpa [q₁] using congr_arg (fun x : E ↦ x 1) h
  have hq₂ : q₂ ≠ 0 := fun h ↦ by simpa [q₂] using congr_arg (fun x : E ↦ x 0) h
  have hq₃ : q₃ ≠ 0 := hq₁
  have hnq₂ : ‖q₂‖ = 2 := by nlinarith [norm_nonneg q₂, norm_fin2_sqH 2 0]
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have he0_e1 : ⟪e₀, e₁⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [e₀, e₁]
  have he1_e0 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he0_e1]
  have hV₁_eq : V₁ = fun q : E ↦ ⟪e₀, radialUnit q⟫_ℝ := funext fun q ↦ by
    dsimp only [V₁]; rw [inner_radialUnit_right, hinner0, div_eq_inv_mul]
  have hV₁_cd : ContDiffOn ℝ 2 V₁ {q : E | q ≠ 0} := by
    rw [hV₁_eq]; exact contDiffOn_const.inner ℝ (contDiffOn_radialUnit.of_le (by simp))
  have hV₁_hom : ∀ q : E, q ≠ 0 → ∀ α : ℝ, 0 < α → V₁ (α • q) = V₁ q := fun q _ α hα ↦ by
    simp [hV₁_eq, radialUnit_smul_pos hα]
  have hc1 := symmetricPotential_case1_dynamics 1 hV₁_cd contDiffOn_const hV₁_cd hV₁_hom
    (fun q _ ↦ (zero_add _).symm) (fun r _ ↦ by simp) ⟨q₁, hq₁, by
      rw [conformalFirstConstraint_sph_add_as (differentiableOn_const 0)
        (hV₁_cd.differentiableOn (by simp)) hV₁_hom (fun q _ ↦ (zero_add _).symm) hq₁ 0]; simp⟩
  have hV₂_cd : ContDiffOn ℝ 2 V₂ {q : E | q ≠ 0} :=
    (contDiff_mexicanHatPotential 4 1).contDiffOn.of_le (by simp)
  have hV₂_dom : (q₂, v₂) ∈ firstOrderConstraintSet (conformalParticleLagrangian 1 V₂)
      conformalParticleDomain := (mem_firstOrderConstraintSet_conformalParticle_iff one_ne_zero
    (hV₂_cd.differentiableOn (by simp))).mpr ⟨hq₂, by
      rw [conformalFirstConstraint_mexicanHatPotential, hnq₂]; norm_num⟩
  have hV₂_push : fderiv ℝ (linearLegendreMap (conformalParticleLagrangian 1 V₂)) (q₂, v₂)
      (conformalSolvfBar 1 V₂ (q₂, v₂)) =
      Ω_can.hamiltonianVectorField (conformalParticleTotalHam 1 V₂ (fun _ ↦ 0))
        (linearLegendreMap (conformalParticleLagrangian 1 V₂) (q₂, v₂)) := by
    simpa using (conformalParticle_soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian
      one_ne_zero hV₂_cd hV₂_dom (G₀ := 0) (Submodule.zero_mem _) (u_coeff := fun _ ↦ 0)
      (u_C := fun _ ↦ 0) (differentiableAt_const _) rfl).1
  have hV₂_noninv : conformalParticleLagrangian 1 V₂ ((2 : ℝ) • q₂, 0) ≠
      conformalParticleLagrangian 1 V₂ (q₂, 0) := by
    have h2n : ‖(2 : ℝ) • q₂‖ = 4 := by
      rw [norm_smul, Real.norm_ofNat, hnq₂]; norm_num
    simp only [conformalParticleLagrangian_apply, map_zero, inner_zero_left, mul_zero, zero_sub,
      ne_eq, neg_inj, V₂, mexicanHatPotential_apply, h2n, hnq₂]
    norm_num
  have hV₃_eq : V₃ = fun q : E ↦ (1 / 2 : ℝ) * (‖q‖ - 1) ^ 2 + ⟪e₀, q⟫_ℝ := funext fun q ↦ by
    simp [V₃, hinner0]
  have hV₃_cd : ContDiffOn ℝ 2 V₃ {q : E | q ≠ 0} := by
    rw [hV₃_eq]
    exact (contDiffOn_const.mul
      (((contDiffOn_norm_ne_zero.of_le (by simp)).sub contDiffOn_const).pow 2)).add
      (contDiff_const.inner ℝ contDiff_id).contDiffOn
  have hV₃_fd (x : E) (hx : x ≠ 0) :
      fderiv ℝ V₃ x = (‖x‖ - 1) • innerSL ℝ (radialUnit x) + innerSL ℝ e₀ := by
    have h1 : HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * (‖y‖ - 1) ^ 2)
        ((‖x‖ - 1) • innerSL ℝ (radialUnit x)) x := by
      refine ((((hasFDerivAt_norm_of_ne_zero hx).sub_const 1).pow 2).const_mul
        (1 / 2 : ℝ)).congr_fderiv ?_
      ext w; simp [smul_apply, innerSL_apply_apply]; ring
    rw [hV₃_eq]; exact (h1.fun_add (innerSL ℝ e₀).hasFDerivAt).fderiv
  have hγ₃ (x : E) (hx : x ≠ 0) :
      conformalFirstConstraint V₃ (x, 0) = ‖x‖ - 1 + ⟪e₀, radialUnit x⟫_ℝ := by
    rw [conformalFirstConstraint_apply, hV₃_fd x hx]; simp [hx]
  have hq₃_rad : radialUnit q₃ = e₁ := by rw [radialUnit_def, he1_norm, inv_one, one_smul]
  have hV₃_dom : (q₃, v₃) ∈ firstOrderConstraintSet (conformalParticleLagrangian 1 V₃)
      conformalParticleDomain := (mem_firstOrderConstraintSet_conformalParticle_iff one_ne_zero
    (hV₃_cd.differentiableOn (by simp))).mpr ⟨hq₃, by
      rw [conformalFirstConstraint_apply]; simpa [conformalFirstConstraint_apply] using
        show conformalFirstConstraint V₃ (q₃, 0) = 0 by
          rw [hγ₃ q₃ hq₃, he1_norm, hq₃_rad, he0_e1]; norm_num⟩
  have hV₃_not_symm : ¬ IsSymmetryGeneratorOn (conformalParticleLagrangian 1 V₃)
      conformalParticleDomain (conformalSolvfBar 1 V₃) conformalSymmSection := by
    refine not_isSymmetryGeneratorOn_conformalSymmSection_of_ne_zero one_ne_zero hV₃_cd
      ⟨q₃, hq₃, by simpa using ((mem_firstOrderConstraintSet_conformalParticle_iff
        one_ne_zero (hV₃_cd.differentiableOn (by simp))).mp hV₃_dom).2, ?_⟩
    have hev : (fun x : E ↦ ‖x‖ • angularProj x ((InnerProductSpace.toDual ℝ E).symm
        (fderiv ℝ V₃ x))) =ᶠ[𝓝 q₃] fun x : E ↦ ‖x‖ • angularProj x e₀ := by
      filter_upwards [isOpen_ne.mem_nhds hq₃] with x hx
      rw [hV₃_fd x hx, map_add, map_smul, toDual_symm_innerSLH, toDual_symm_innerSLH, map_add,
        map_smul, angularProj_radialUnit, smul_zero, zero_add]
    have hproj_d : DifferentiableAt ℝ angularProj q₃ :=
      (contDiffOn_angularProj.contDiffAt (isOpen_ne.mem_nhds hq₃)).differentiableAt (by simp)
    have hrad0 : fderiv ℝ (fun x : E ↦ angularProj x e₀) q₃ (radialUnit q₃) = 0 := by
      rw [(hasFDerivAt_angularProj_apply hq₃ e₀).fderiv]; simp
    have hd_full := ((hasFDerivAt_norm_of_ne_zero hq₃).fun_smul
      (hproj_d.clm_apply (differentiableAt_const e₀)).hasFDerivAt).fderiv
    rw [hev.fderiv_eq, hd_full]
    simp only [add_apply, smul_apply, smulRight_apply, innerSL_apply_apply,
      inner_radialUnit_self hq₃, one_smul]
    change ‖q₃‖ • fderiv ℝ (fun x : E ↦ angularProj x e₀) q₃ (radialUnit q₃) +
      angularProj q₃ e₀ ≠ 0
    rw [hrad0, smul_zero, zero_add, angularProj_apply, hq₃_rad, he1_e0, zero_smul, sub_zero]
    intro h0; have := congr_arg (fun x : E ↦ x 0) h0; simp [e₀] at this
  have hγ₃_fd : fderiv ℝ (fun x : E ↦ conformalFirstConstraint V₃ (x, v₃)) q₃ =
      innerSL ℝ (e₁ + e₀) := by
    have hev : (fun x : E ↦ conformalFirstConstraint V₃ (x, v₃)) =ᶠ[𝓝 q₃]
        fun x : E ↦ ‖x‖ - 1 + ⟪e₀, radialUnit x⟫_ℝ := by
      filter_upwards [isOpen_ne.mem_nhds hq₃] with x hx
      simpa [conformalFirstConstraint_apply] using hγ₃ x hx
    have hd1 := (hasFDerivAt_norm_of_ne_zero hq₃).sub_const 1
    have hd2 : HasFDerivAt (fun x : E ↦ ⟪e₀, radialUnit x⟫_ℝ)
        (‖q₃‖⁻¹ • innerSL ℝ (angularProj q₃ e₀)) q₃ := by
      simpa only [real_inner_comm e₀] using hasFDerivAt_inner_radialUnit hq₃ e₀
    have hnq₃ : ‖q₃‖ = 1 := he1_norm
    rw [hev.fderiv_eq, (hd1.fun_add hd2).fderiv, hnq₃, inv_one, one_smul, angularProj_apply,
      hq₃_rad, he1_e0, zero_smul, sub_zero]
    ext w; simp
  have hU1 : fderiv ℝ (fun x : E ↦ conformalFirstConstraint V₃ (x, v₃)) q₃ (radialUnit q₃) = 1 := by
    rw [hγ₃_fd, innerSL_apply_apply, hq₃_rad, inner_add_left, he0_e1, add_zero,
      real_inner_self_eq_norm_sq, he1_norm, one_pow]
  have hV₃_stab (mult : E × E → ℝ) :
      fderiv ℝ (conformalFirstConstraint V₃) (q₃, v₃)
        (conformalSolvfBar 1 V₃ (q₃, v₃) + mult (q₃, v₃) • conformalSymmSection (q₃, v₃)) = 0 ↔
        mult (q₃, v₃) = -1 := by
    rw [asymmetric_soelvf_stability_iff 1 hq₃ (hV₃_cd.contDiffAt (isOpen_ne.mem_nhds hq₃)) v₃
      mult (by rw [hU1]; exact one_ne_zero), hU1, div_one,
      fderiv_conformalFirstConstraint_apply hq₃ (hV₃_cd.contDiffAt (isOpen_ne.mem_nhds hq₃))]
    simp_rw [conformalFirstConstraint_apply] at hγ₃_fd
    rw [hγ₃_fd, innerSL_apply_apply, angularProj_apply, hq₃_rad, show v₃ = e₀ from rfl, he1_e0,
      zero_smul, sub_zero, inner_add_left, he1_e0, real_inner_self_eq_norm_sq, he0_norm]
    norm_num
  have hV₃_push : fderiv ℝ (linearLegendreMap (conformalParticleLagrangian 1 V₃)) (q₃, v₃)
      (conformalSolvfBar 1 V₃ (q₃, v₃) + (-1 : ℝ) • conformalSymmSection (q₃, v₃)) =
      Ω_can.hamiltonianVectorField (conformalParticleTotalHam 1 V₃ (fun _ ↦ -1))
        (linearLegendreMap (conformalParticleLagrangian 1 V₃) (q₃, v₃)) := by
    simpa using (conformalParticle_soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian
      one_ne_zero hV₃_cd hV₃_dom (G₀ := 0) (Submodule.zero_mem _) (u_coeff := fun _ ↦ -1)
      (u_C := fun _ ↦ -1) (differentiableAt_const _) rfl).1
  have hV₃_pb0 : Ω_can.poissonBracket (fun y ↦ conformalFirstConstraint V₃ (y.1, 0))
      (conformalParticleTotalHam 1 V₃ (fun _ ↦ -1))
      (linearLegendreMap (conformalParticleLagrangian 1 V₃) (q₃, v₃)) = 0 := by
    have hpb := (conformalParticle_stability_cotangent_eq one_ne_zero hq₃
      (hV₃_cd.contDiffAt (isOpen_ne.mem_nhds hq₃)) v₃ (fun _ ↦ -1) (fun _ ↦ -1)).2 rfl
      (differentiableAt_const _)
    have h1 := (conformalParticle_stability_cotangent_eq one_ne_zero hq₃
      (hV₃_cd.contDiffAt (isOpen_ne.mem_nhds hq₃)) v₃ (fun _ ↦ -1) (fun _ ↦ -1)).1
    have hstab := (hV₃_stab (fun _ ↦ -1)).mpr rfl
    dsimp only at h1 hpb; linarith
  rcases hc1 with ⟨_, _, _, hγ1, hinv, hstab⟩
  refine ⟨⟨hV₁_cd, isSymmetryGeneratorOn_conformalSymmSection_of_sph_add_as one_ne_zero hV₁_cd
      (differentiableOn_const 0) (hV₁_cd.differentiableOn (by simp)) hV₁_hom
      (fun q _ ↦ (zero_add _).symm), hγ1, hstab, (hinv hq₁ (by norm_num) 3).1⟩,
    ⟨(isSymmetryGeneratorOn_mexicanHatPotential one_ne_zero 4 1).1, hV₂_dom, fun mult ↦ ?_,
      hV₂_push, hV₂_noninv⟩,
    ⟨hV₃_cd, hV₃_dom, hV₃_not_symm, hV₃_stab, hV₃_push, hV₃_pb0⟩⟩
  rw [mexicanHatPotential_soelvf_stability_forces_zero 1 (by norm_num) (by norm_num) hq₂
    (by rw [hnq₂, div_one, hs4]) v₂ mult, mul_eq_zero, or_iff_left (by norm_num)]

end FiniteDimPassage

end HamiltonianPassage

end Papers.arxiv_2006_02614
