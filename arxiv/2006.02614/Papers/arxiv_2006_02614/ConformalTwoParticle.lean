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

/-!
# Two-Particle Conformal System `S₂`: Lagrangian Geometry, Symmetry Subbundle, and SOELVF

Formalization of the Lagrangian side of Section V.B (`\label{Exam}`, lines 2628–2777) of
`arXiv:2006.02614v1` over configuration space `E × E` and velocity phase space
`(E × E) × (E × E)`: the locally conformally invariant Lagrangian `twoParticleLagrangian`,
canonical momenta, Hessian, Lagrange 2-forms `Ω_M` and `Ω_F`, almost regularity (`N₀ = 2`),
symmetry sections `P_{(1,2)}`, first-order constraint `γ^{[1]}`, constraint 1-form `β`, repaired
SOLVF `X_L`, Erratum V.B.1 on the repeated `v₁ · ∂/∂q₁ + v₁ · ∂/∂q₁` typo, and normalizer
`X̄_L ∈ Sol̄`, under standard Lean axioms.

## Main declarations

- **Domain and Lagrangian**: `twoParticleDomain`, `isOpen_twoParticleDomain`,
  `twoParticleLagrangian`, `twoParticleLagrangian_eq_curveForm`, `twoParticleLagrangian_curve_eq`,
  `contDiffOn_twoParticleLagrangian`, `twoParticleLagrangian_conformal_invariant`.
- **Momenta, Hessian, and forms**: `pairInnerDual`, `twoParticleMomVec₁`, `twoParticleMomVec₂`,
  `linearLegendreMap_twoParticleLagrangian_snd`, `lagrangianHessian_twoParticleLagrangian_apply`,
  `lagrangianOmegaM_twoParticleLagrangian_apply`,
  `lagrangianMixedDeriv_twoParticleLagrangian_apply`,
  `lagrangianForceBilin_twoParticleLagrangian_apply`,
  `lagrangianOmegaF_twoParticleLagrangian_apply`.
- **Kernels and symmetry sections**: `mem_hessianKer_twoParticleLagrangian_iff`,
  `hessianKer_twoParticleLagrangian`, `finrank_hessianKer_twoParticleLagrangian`,
  `reducedForceBilin_twoParticleLagrangian_eq_zero`, `finrank_omegaLKer_twoParticleLagrangian`,
  `linearLegendreMap_twoParticleLagrangian_eq_iff`,
  `isAlmostRegularLagrangianOn_twoParticleLagrangian`, `twoParticleHorizNull₁`,
  `twoParticleHorizNull₂`, `twoParticleVertNull₁`, `twoParticleVertNull₂`,
  `twoParticleSymmSection₁`, `twoParticleSymmSection₂`,
  `isOmegaLBarKerSectionOn_twoParticleSymmSection₁`,
  `isOmegaLBarKerSectionOn_twoParticleSymmSection₂`.
- **Constraint, `X_L`, Erratum V.B.1, and `X̄_L`**:
  `lagrangianLinearEnergy_twoParticleLagrangian`, `twoParticleConstraint`,
  `mem_firstOrderConstraintSet_twoParticleLagrangian_iff`,
  `isVertNullInvariantFunOn_twoParticleConstraint`, `twoParticleSolvf`,
  `constraintOneForm_twoParticleSolvf`, `isEnergySolutionOn_twoParticleSolvf`,
  `not_isVertNullNormalizerOn_twoParticleSolvf`, `twoParticleSolvfTypo`,
  `twoParticleSolvfTypo_not_solvf`, `twoParticleSolvfTypo_not_energySolution`,
  `twoParticleSolvf_literal_q1_typo_refuted`, `twoParticleSolvfBar`,
  `constraintOneForm_twoParticleSolvfBar`, `isEnergySolutionOn_twoParticleSolvfBar`,
  `isEulerLagrangeEnergySolutionOn_twoParticleSolvfBar`,
  `isVertNullNormalizerOn_twoParticleSolvfBar`.

## Source correspondence

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`, lines 2628–2777).

## Formalization notes

- **Erratum V.B.1 (lines 2737–2739)**: Printed `X_L` repeats `v₁ · ∂/∂q₁ + v₁ · ∂/∂q₁`.
  `twoParticleSolvf` uses `(v₁, v₂)`, while `twoParticleSolvfTypo_not_solvf` and
  `twoParticleSolvfTypo_not_energySolution` refute `(v₁, v₁)` (and
  `twoParticleSolvf_literal_q1_typo_refuted` refutes `(2 • v₁, 0)`).
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped InnerProductSpace Topology ContDiff

section Domain

variable {E : Type*}

/-- Open punctured domain `{u : (E × E) × (E × E) | u.1.1 ≠ 0 ∧ u.1.2 ≠ 0}` for `S₂`. -/
def twoParticleDomain [Zero E] : Set ((E × E) × (E × E)) := {u | u.1.1 ≠ 0 ∧ u.1.2 ≠ 0}

theorem twoParticleDomain_def [Zero E] :
    (twoParticleDomain : Set ((E × E) × (E × E))) = {u | u.1.1 ≠ 0 ∧ u.1.2 ≠ 0} := by rfl

@[simp, grind =]
theorem mem_twoParticleDomain_iff [Zero E] {u : (E × E) × (E × E)} :
    u ∈ (twoParticleDomain : Set ((E × E) × (E × E))) ↔ u.1.1 ≠ 0 ∧ u.1.2 ≠ 0 := by exact Iff.rfl

/-- `twoParticleDomain` is open in `(E × E) × (E × E)`. -/
theorem isOpen_twoParticleDomain [NormedAddCommGroup E] :
    IsOpen (twoParticleDomain : Set ((E × E) × (E × E))) :=
  (isOpen_ne_zero.preimage (continuous_fst.comp continuous_fst)).inter
    (isOpen_ne_zero.preimage (continuous_snd.comp continuous_fst))

end Domain

section DomainAndLagrangian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two-particle locally conformally invariant Lagrangian `L₂` (Section V.B, lines 2633–2640). -/
noncomputable def twoParticleLagrangian (m lam : ℝ) (u : (E × E) × (E × E)) : ℝ :=
  (1 / 2 : ℝ) * m * (⟪u.2.1, angularProj u.1.1 u.2.1⟫_ℝ / ‖u.1.1‖ ^ 2 +
      ⟪u.2.2, angularProj u.1.2 u.2.2⟫_ℝ / ‖u.1.2‖ ^ 2) +
    (lam / 2 : ℝ) * (⟪radialUnit u.1.1, conformalTensor u.1.2 u.2.2⟫_ℝ / ‖u.1.2‖ -
      ⟪radialUnit u.1.2, conformalTensor u.1.1 u.2.1⟫_ℝ / ‖u.1.1‖)

theorem twoParticleLagrangian_def (m lam : ℝ) (u : (E × E) × (E × E)) :
    twoParticleLagrangian m lam u = (1 / 2 : ℝ) * m * (⟪u.2.1, angularProj u.1.1 u.2.1⟫_ℝ /
        ‖u.1.1‖ ^ 2 + ⟪u.2.2, angularProj u.1.2 u.2.2⟫_ℝ / ‖u.1.2‖ ^ 2) +
      (lam / 2 : ℝ) * (⟪radialUnit u.1.1, conformalTensor u.1.2 u.2.2⟫_ℝ / ‖u.1.2‖ -
        ⟪radialUnit u.1.2, conformalTensor u.1.1 u.2.1⟫_ℝ / ‖u.1.1‖) := by rfl

@[simp, grind =]
theorem twoParticleLagrangian_apply (m lam : ℝ) (q₁ q₂ v₁ v₂ : E) :
    twoParticleLagrangian m lam ((q₁, q₂), (v₁, v₂)) = (1 / 2 : ℝ) * m *
        (⟪v₁, angularProj q₁ v₁⟫_ℝ / ‖q₁‖ ^ 2 + ⟪v₂, angularProj q₂ v₂⟫_ℝ / ‖q₂‖ ^ 2) +
      (lam / 2 : ℝ) * (⟪radialUnit q₁, conformalTensor q₂ v₂⟫_ℝ / ‖q₂‖ -
        ⟪radialUnit q₂, conformalTensor q₁ v₁⟫_ℝ / ‖q₁‖) := by rfl

/-- Equivalence of `twoParticleLagrangian` with the action integrand on `twoParticleDomain`. -/
theorem twoParticleLagrangian_eq_curveForm (m lam : ℝ) {q₁ q₂ : E} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (v₁ v₂ : E) :
    twoParticleLagrangian m lam ((q₁, q₂), (v₁, v₂)) =
      (1 / 2 : ℝ) * m * ‖‖q₁‖⁻¹ • angularProj q₁ v₁‖ ^ 2 +
        (1 / 2 : ℝ) * m * ‖‖q₂‖⁻¹ • angularProj q₂ v₂‖ ^ 2 +
        (lam / 2 : ℝ) *
          (⟪‖q₂‖⁻¹ • q₁, ‖q₁‖⁻¹ • v₂ - ((‖q₁‖ ^ 2)⁻¹ * ⟪radialUnit q₁, v₁⟫_ℝ) • q₂⟫_ℝ -
            ⟪‖q₁‖⁻¹ • q₂, ‖q₂‖⁻¹ • v₁ - ((‖q₂‖ ^ 2)⁻¹ * ⟪radialUnit q₂, v₂⟫_ℝ) • q₁⟫_ℝ) := by
  rw [twoParticleLagrangian_apply, norm_sq_deriv_radialUnit q₁ v₁,
    norm_sq_deriv_radialUnit q₂ v₂, conformalCoupling_skew_eq hq₁ hq₂ v₁ v₂]; ring

/-- Along differentiable curves `q₁, q₂ : ℝ → E`, `twoParticleLagrangian` matches Eq. (131).
-/
theorem twoParticleLagrangian_curve_eq (m lam : ℝ) {q₁ q₂ : ℝ → E} {v₁ v₂ : E} {t : ℝ}
    (hq₁ : HasDerivAt q₁ v₁ t) (hq₂ : HasDerivAt q₂ v₂ t) (hne₁ : q₁ t ≠ 0) (hne₂ : q₂ t ≠ 0) :
    ∃ r₁' r₂' c₁' c₂' : E,
      HasDerivAt (fun s ↦ radialUnit (q₁ s)) r₁' t ∧
      HasDerivAt (fun s ↦ radialUnit (q₂ s)) r₂' t ∧
      HasDerivAt (fun s ↦ ‖q₁ s‖⁻¹ • q₂ s) c₁' t ∧
      HasDerivAt (fun s ↦ ‖q₂ s‖⁻¹ • q₁ s) c₂' t ∧
      twoParticleLagrangian m lam ((q₁ t, q₂ t), (v₁, v₂)) =
        (1 / 2 : ℝ) * m * ‖r₁'‖ ^ 2 + (1 / 2 : ℝ) * m * ‖r₂'‖ ^ 2 +
          (lam / 2 : ℝ) * (⟪‖q₂ t‖⁻¹ • q₁ t, c₁'⟫_ℝ - ⟪‖q₁ t‖⁻¹ • q₂ t, c₂'⟫_ℝ) := by
  have hc₁ : HasDerivAt (fun s ↦ ‖q₁ s‖⁻¹ • q₂ s)
      (‖q₁ t‖⁻¹ • v₂ - ((‖q₁ t‖ ^ 2)⁻¹ * ⟪radialUnit (q₁ t), v₁⟫_ℝ) • q₂ t) t :=
    (((hasFDerivAt_inv_norm hne₁).comp_hasDerivAt t hq₁).smul hq₂).congr_deriv (by
      simp only [Function.comp_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      module)
  have hc₂ : HasDerivAt (fun s ↦ ‖q₂ s‖⁻¹ • q₁ s)
      (‖q₂ t‖⁻¹ • v₁ - ((‖q₂ t‖ ^ 2)⁻¹ * ⟪radialUnit (q₂ t), v₂⟫_ℝ) • q₁ t) t :=
    (((hasFDerivAt_inv_norm hne₂).comp_hasDerivAt t hq₂).smul hq₁).congr_deriv (by
      simp only [Function.comp_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      module)
  exact ⟨_, _, _, _, hasDerivAt_radialUnit hq₁ hne₁, hasDerivAt_radialUnit hq₂ hne₂, hc₁, hc₂,
    twoParticleLagrangian_eq_curveForm m lam hne₁ hne₂ v₁ v₂⟩

private theorem cd_q1 :
    ContDiffOn ℝ ∞ (fun u : (E × E) × (E × E) ↦ u.1.1) twoParticleDomain :=
  (contDiff_fst.comp contDiff_fst).contDiffOn
private theorem cd_q2 :
    ContDiffOn ℝ ∞ (fun u : (E × E) × (E × E) ↦ u.1.2) twoParticleDomain :=
  (contDiff_snd.comp contDiff_fst).contDiffOn
private theorem cd_v1 :
    ContDiffOn ℝ ∞ (fun u : (E × E) × (E × E) ↦ u.2.1) twoParticleDomain :=
  (contDiff_fst.comp contDiff_snd).contDiffOn
private theorem cd_v2 :
    ContDiffOn ℝ ∞ (fun u : (E × E) × (E × E) ↦ u.2.2) twoParticleDomain :=
  (contDiff_snd.comp contDiff_snd).contDiffOn
private theorem cd_n1 :
    ContDiffOn ℝ ∞ (fun u : (E × E) × (E × E) ↦ ‖u.1.1‖) twoParticleDomain :=
  contDiffOn_norm_ne_zero.comp cd_q1 fun _ hu ↦ hu.1
private theorem cd_n2 :
    ContDiffOn ℝ ∞ (fun u : (E × E) × (E × E) ↦ ‖u.1.2‖) twoParticleDomain :=
  contDiffOn_norm_ne_zero.comp cd_q2 fun _ hu ↦ hu.2
private theorem cd_r1 :
    ContDiffOn ℝ ∞ (fun u : (E × E) × (E × E) ↦ radialUnit u.1.1) twoParticleDomain :=
  contDiffOn_radialUnit.comp cd_q1 fun _ hu ↦ hu.1
private theorem cd_r2 :
    ContDiffOn ℝ ∞ (fun u : (E × E) × (E × E) ↦ radialUnit u.1.2) twoParticleDomain :=
  contDiffOn_radialUnit.comp cd_q2 fun _ hu ↦ hu.2
private theorem cd_pi1 :
    ContDiffOn ℝ ∞ (fun u : (E × E) × (E × E) ↦ angularProj u.1.1) twoParticleDomain :=
  contDiffOn_angularProj.comp cd_q1 fun _ hu ↦ hu.1
private theorem cd_pi2 :
    ContDiffOn ℝ ∞ (fun u : (E × E) × (E × E) ↦ angularProj u.1.2) twoParticleDomain :=
  contDiffOn_angularProj.comp cd_q2 fun _ hu ↦ hu.2

/-- Smoothness (`C^∞`) of `twoParticleLagrangian m lam` on `twoParticleDomain`. -/
theorem contDiffOn_twoParticleLagrangian (m lam : ℝ) :
    ContDiffOn ℝ ∞ (twoParticleLagrangian (E := E) m lam) twoParticleDomain := by
  have ht₁ := contDiffOn_conformalTensor.comp (cd_q1 (E := E)) fun _ hu ↦ hu.1
  have ht₂ := contDiffOn_conformalTensor.comp (cd_q2 (E := E)) fun _ hu ↦ hu.2
  have hk₁ := ((cd_v1 (E := E)).inner ℝ (cd_pi1.clm_apply cd_v1)).div (cd_n1.pow 2)
    fun _ hu ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hu.1)
  have hk₂ := ((cd_v2 (E := E)).inner ℝ (cd_pi2.clm_apply cd_v2)).div (cd_n2.pow 2)
    fun _ hu ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hu.2)
  have hc₁ := ((cd_r1 (E := E)).inner ℝ (ht₂.clm_apply cd_v2)).div cd_n2
    fun _ hu ↦ norm_ne_zero_iff.mpr hu.2
  have hc₂ := ((cd_r2 (E := E)).inner ℝ (ht₁.clm_apply cd_v1)).div cd_n1
    fun _ hu ↦ norm_ne_zero_iff.mpr hu.1
  rw [show twoParticleLagrangian (E := E) m lam = fun u ↦ (1 / 2 : ℝ) * m *
      (⟪u.2.1, angularProj u.1.1 u.2.1⟫_ℝ / ‖u.1.1‖ ^ 2 +
        ⟪u.2.2, angularProj u.1.2 u.2.2⟫_ℝ / ‖u.1.2‖ ^ 2) +
      (lam / 2 : ℝ) * (⟪radialUnit u.1.1, conformalTensor u.1.2 u.2.2⟫_ℝ / ‖u.1.2‖ -
        ⟪radialUnit u.1.2, conformalTensor u.1.1 u.2.1⟫_ℝ / ‖u.1.1‖) from
    funext (twoParticleLagrangian_def m lam)]
  exact ((contDiffOn_const (c := (1 / 2 : ℝ) * m)).mul (hk₁.add hk₂)).add
    ((contDiffOn_const (c := (lam / 2 : ℝ))).mul (hc₁.sub hc₂))

private theorem contDiffAt_twoParticleLagrangian_two (m lam : ℝ) {u : (E × E) × (E × E)}
    (hu : u ∈ twoParticleDomain) :
    ContDiffAt ℝ 2 (twoParticleLagrangian m lam) u :=
  ((contDiffOn_twoParticleLagrangian m lam).contDiffAt
    (isOpen_twoParticleDomain.mem_nhds hu)).of_le (by simp)

/-- Local conformal invariance of `twoParticleLagrangian m lam` (`0 < α`). -/
theorem twoParticleLagrangian_conformal_invariant (m lam α α' : ℝ) (hα : 0 < α)
    (u : (E × E) × (E × E)) :
    twoParticleLagrangian m lam
        ((α • u.1.1, α • u.1.2), (α' • u.1.1 + α • u.2.1, α' • u.1.2 + α • u.2.2)) =
      twoParticleLagrangian m lam u := by
  rcases u with ⟨⟨q₁, q₂⟩, ⟨v₁, v₂⟩⟩
  have hkin (q v : E) :
      ⟪α' • q + α • v, angularProj (α • q) (α' • q + α • v)⟫_ℝ / ‖α • q‖ ^ 2 =
        ⟪v, angularProj q v⟫_ℝ / ‖q‖ ^ 2 := by
    rw [angularProj_smul_ne_zero hα.ne', map_add, map_smul, angularProj_self, smul_zero, zero_add,
      map_smul, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, inner_self_angularProj, mul_zero, mul_zero,
      zero_add, norm_smul, Real.norm_of_nonneg hα.le, mul_pow]
    have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα.ne'; field_simp [hα2]
  have hcoup (q₁' q₂' v₂' : E) :
      ⟪radialUnit (α • q₁'), conformalTensor (α • q₂') (α' • q₂' + α • v₂')⟫_ℝ / ‖α • q₂'‖ =
        2 * (α' / α) * ⟪radialUnit q₁', radialUnit q₂'⟫_ℝ +
          ⟪radialUnit q₁', conformalTensor q₂' v₂'⟫_ℝ / ‖q₂'‖ := by
    by_cases hq₂ : q₂' = 0
    · simp [hq₂]
    · have hnq₂ : ‖q₂'‖ ≠ 0 := norm_ne_zero_iff.mpr hq₂
      rw [radialUnit_smul_pos hα, conformalTensor_smul_ne_zero hα.ne', map_add, map_smul,
        conformalTensor_self, map_smul, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα.le]
      nth_rw 1 [← norm_smul_radialUnit q₂']
      rw [real_inner_smul_right]; field_simp [hα.ne', hnq₂]
  simp only [twoParticleLagrangian_apply, hkin q₁ v₁, hkin q₂ v₂, hcoup q₁ q₂ v₂,
    hcoup q₂ q₁ v₁, real_inner_comm (radialUnit q₂) (radialUnit q₁)]
  ring

end DomainAndLagrangian

section MomentaHessianAndForms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Product inner-product functional on `E × E`: `⟪p₁, δq.1⟫_ℝ + ⟪p₂, δq.2⟫_ℝ`. -/
noncomputable def pairInnerDual (p₁ p₂ : E) : StrongDual ℝ (E × E) :=
  (innerSL ℝ p₁).comp (ContinuousLinearMap.fst ℝ E E) +
    (innerSL ℝ p₂).comp (ContinuousLinearMap.snd ℝ E E)
theorem pairInnerDual_def (p₁ p₂ : E) :
    pairInnerDual p₁ p₂ = (innerSL ℝ p₁).comp (ContinuousLinearMap.fst ℝ E E) +
      (innerSL ℝ p₂).comp (ContinuousLinearMap.snd ℝ E E) := by rfl
@[simp, grind =] theorem pairInnerDual_apply (p₁ p₂ : E) (δq : E × E) :
    pairInnerDual p₁ p₂ δq = ⟪p₁, δq.1⟫_ℝ + ⟪p₂, δq.2⟫_ℝ := by rfl

/-- First canonical momentum vector `p₁` for `twoParticleLagrangian m lam` (Eq. (143)). -/
noncomputable def twoParticleMomVec₁ (m lam : ℝ) (u : (E × E) × (E × E)) : E :=
  (m / ‖u.1.1‖ ^ 2) • angularProj u.1.1 u.2.1 -
    (lam / (2 * ‖u.1.1‖)) • conformalTensor u.1.1 (radialUnit u.1.2)
theorem twoParticleMomVec₁_def (m lam : ℝ) (u : (E × E) × (E × E)) :
    twoParticleMomVec₁ m lam u = (m / ‖u.1.1‖ ^ 2) • angularProj u.1.1 u.2.1 -
      (lam / (2 * ‖u.1.1‖)) • conformalTensor u.1.1 (radialUnit u.1.2) := by rfl
@[simp, grind =] theorem twoParticleMomVec₁_apply (m lam : ℝ) (q₁ q₂ v₁ v₂ : E) :
    twoParticleMomVec₁ m lam ((q₁, q₂), (v₁, v₂)) = (m / ‖q₁‖ ^ 2) • angularProj q₁ v₁ -
      (lam / (2 * ‖q₁‖)) • conformalTensor q₁ (radialUnit q₂) := by rfl

/-- Second canonical momentum vector `p₂` for `twoParticleLagrangian m lam` (Eq. (143)). -/
noncomputable def twoParticleMomVec₂ (m lam : ℝ) (u : (E × E) × (E × E)) : E :=
  (m / ‖u.1.2‖ ^ 2) • angularProj u.1.2 u.2.2 +
    (lam / (2 * ‖u.1.2‖)) • conformalTensor u.1.2 (radialUnit u.1.1)
theorem twoParticleMomVec₂_def (m lam : ℝ) (u : (E × E) × (E × E)) :
    twoParticleMomVec₂ m lam u = (m / ‖u.1.2‖ ^ 2) • angularProj u.1.2 u.2.2 +
      (lam / (2 * ‖u.1.2‖)) • conformalTensor u.1.2 (radialUnit u.1.1) := by rfl
@[simp, grind =] theorem twoParticleMomVec₂_apply (m lam : ℝ) (q₁ q₂ v₁ v₂ : E) :
    twoParticleMomVec₂ m lam ((q₁, q₂), (v₁, v₂)) = (m / ‖q₂‖ ^ 2) • angularProj q₂ v₂ +
      (lam / (2 * ‖q₂‖)) • conformalTensor q₂ (radialUnit q₁) := by rfl

/-- Vertical Fréchet derivative of `twoParticleLagrangian m lam`. -/
theorem hasFDerivAt_twoParticleLagrangian_snd (m lam : ℝ) (u : (E × E) × (E × E)) :
    HasFDerivAt (fun v : E × E ↦ twoParticleLagrangian m lam (u.1, v))
      (pairInnerDual (twoParticleMomVec₁ m lam u) (twoParticleMomVec₂ m lam u)) u.2 := by
  let A₁ := (angularProj u.1.1).comp (ContinuousLinearMap.fst ℝ E E)
  let A₂ := (angularProj u.1.2).comp (ContinuousLinearMap.snd ℝ E E)
  have hQ₁ : HasFDerivAt (fun v : E × E ↦ ⟪v.1, angularProj u.1.1 v.1⟫_ℝ)
      ((2 : ℝ) • (innerSL ℝ (angularProj u.1.1 u.2.1)).comp
        (ContinuousLinearMap.fst ℝ E E)) u.2 :=
    ((hasFDerivAt_fst (𝕜 := ℝ)).inner ℝ (A₁.hasFDerivAt (x := u.2))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨δ₁, δ₂⟩ ↦ by
        simp only [A₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          fderivInnerCLM_apply, coe_fst', innerSL_apply_apply, smul_apply, smul_eq_mul]
        rw [← inner_angularProj_left, real_inner_comm δ₁]; ring)
  have hQ₂ : HasFDerivAt (fun v : E × E ↦ ⟪v.2, angularProj u.1.2 v.2⟫_ℝ)
      ((2 : ℝ) • (innerSL ℝ (angularProj u.1.2 u.2.2)).comp
        (ContinuousLinearMap.snd ℝ E E)) u.2 :=
    ((hasFDerivAt_snd (𝕜 := ℝ)).inner ℝ (A₂.hasFDerivAt (x := u.2))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨δ₁, δ₂⟩ ↦ by
        simp only [A₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          fderivInnerCLM_apply, coe_snd', innerSL_apply_apply, smul_apply, smul_eq_mul]
        rw [← inner_angularProj_left, real_inner_comm δ₂]; ring)
  let B₁ := (innerSL ℝ (conformalTensor u.1.1 (radialUnit u.1.2))).comp
    (ContinuousLinearMap.fst ℝ E E)
  let B₂ := (innerSL ℝ (conformalTensor u.1.2 (radialUnit u.1.1))).comp
    (ContinuousLinearMap.snd ℝ E E)
  have hB₁ : (fun v : E × E ↦ ⟪radialUnit u.1.2, conformalTensor u.1.1 v.1⟫_ℝ) = ⇑B₁ := by
    ext ⟨v₁, v₂⟩; simp only [B₁, ContinuousLinearMap.comp_apply, coe_fst', innerSL_apply_apply]
    rw [← inner_conformalTensor_left]
  have hB₂ : (fun v : E × E ↦ ⟪radialUnit u.1.1, conformalTensor u.1.2 v.2⟫_ℝ) = ⇑B₂ := by
    ext ⟨v₁, v₂⟩; simp only [B₂, ContinuousLinearMap.comp_apply, coe_snd', innerSL_apply_apply]
    rw [← inner_conformalTensor_left]
  have htot := (((hQ₁.mul_const (‖u.1.1‖ ^ 2)⁻¹).add (hQ₂.mul_const (‖u.1.2‖ ^ 2)⁻¹)).const_mul
    ((1 / 2 : ℝ) * m)).add (((hB₂ ▸ B₂.hasFDerivAt (x := u.2)).mul_const ‖u.1.2‖⁻¹).sub
      ((hB₁ ▸ B₁.hasFDerivAt (x := u.2)).mul_const ‖u.1.1‖⁻¹) |>.const_mul (lam / 2 : ℝ))
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun ⟨δ₁, δ₂⟩ ↦ ?_)
  simp only [twoParticleMomVec₁_def, twoParticleMomVec₂_def, pairInnerDual_apply, inner_sub_left,
    inner_add_left, real_inner_smul_left, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, coe_fst', coe_snd', innerSL_apply_apply, B₁, B₂, smul_eq_mul,
    div_eq_mul_inv]; ring

theorem linearLegendreMap_twoParticleLagrangian_snd (m lam : ℝ) (u : (E × E) × (E × E)) :
    (linearLegendreMap (twoParticleLagrangian m lam) u).2 =
      pairInnerDual (twoParticleMomVec₁ m lam u) (twoParticleMomVec₂ m lam u) := by
  rw [linearLegendreMap_snd, (hasFDerivAt_twoParticleLagrangian_snd m lam u).fderiv]

/-- Explicit block-diagonal Hessian formula for `twoParticleLagrangian m lam`. -/
@[simp]
theorem lagrangianHessian_twoParticleLagrangian_apply (m lam : ℝ) (u : (E × E) × (E × E))
    (w₁ w₂ z₁ z₂ : E) :
    lagrangianHessian (twoParticleLagrangian m lam) u (w₁, w₂) (z₁, z₂) =
      (m / ‖u.1.1‖ ^ 2) * ⟪angularProj u.1.1 w₁, z₁⟫_ℝ +
        (m / ‖u.1.2‖ ^ 2) * ⟪angularProj u.1.2 w₂, z₂⟫_ℝ := by
  let cL : E →L[ℝ] StrongDual ℝ (E × E) :=
    ((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip (ContinuousLinearMap.fst ℝ E E)).comp
      (innerSL ℝ)
  let cR : E →L[ℝ] StrongDual ℝ (E × E) :=
    ((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip (ContinuousLinearMap.snd ℝ E E)).comp
      (innerSL ℝ)
  let H₀ : (E × E) →L[ℝ] StrongDual ℝ (E × E) :=
    (cL.comp (((m / ‖u.1.1‖ ^ 2) • angularProj u.1.1).comp (ContinuousLinearMap.fst ℝ E E))) +
      (cR.comp (((m / ‖u.1.2‖ ^ 2) • angularProj u.1.2).comp (ContinuousLinearMap.snd ℝ E E)))
  have hconst : HasFDerivAt
      (fun v : E × E ↦ (linearLegendreMap (twoParticleLagrangian m lam) (u.1, v)).2) H₀ u.2 := by
    have heq : (fun v : E × E ↦ (linearLegendreMap (twoParticleLagrangian m lam) (u.1, v)).2) =
        fun v : E × E ↦ H₀ v +
          pairInnerDual (-(lam / (2 * ‖u.1.1‖)) • conformalTensor u.1.1 (radialUnit u.1.2))
            ((lam / (2 * ‖u.1.2‖)) • conformalTensor u.1.2 (radialUnit u.1.1)) :=
      funext fun ⟨v₁, v₂⟩ ↦ ContinuousLinearMap.ext fun ⟨d₁, d₂⟩ ↦ by
        rw [linearLegendreMap_twoParticleLagrangian_snd]
        simp only [H₀, cL, cR, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, smul_apply,
          innerSL_apply_apply, coe_fst', coe_snd', pairInnerDual_apply, twoParticleMomVec₁_def,
          twoParticleMomVec₂_def, inner_sub_left, inner_add_left, real_inner_smul_left,
          div_eq_mul_inv]; ring
    rw [heq]; exact (H₀.hasFDerivAt.add (hasFDerivAt_const _ u.2)).congr_fderiv (add_zero H₀)
  rw [lagrangianHessian_def, hconst.fderiv]; simp [H₀, cL, cR]

/-- Coordinate-free formula for `lagrangianOmegaM (twoParticleLagrangian m lam)` (Eq. (132)).
-/
theorem lagrangianOmegaM_twoParticleLagrangian_apply (m lam : ℝ)
    (u X Y : (E × E) × (E × E)) :
    lagrangianOmegaM (twoParticleLagrangian m lam) u ![X, Y] = (m / ‖u.1.1‖ ^ 2) *
        (⟪angularProj u.1.1 X.1.1, Y.2.1⟫_ℝ - ⟪angularProj u.1.1 Y.1.1, X.2.1⟫_ℝ) +
      (m / ‖u.1.2‖ ^ 2) *
        (⟪angularProj u.1.2 X.1.2, Y.2.2⟫_ℝ - ⟪angularProj u.1.2 Y.1.2, X.2.2⟫_ℝ) := by
  rw [lagrangianOmegaM_apply, lagrangianHessian_twoParticleLagrangian_apply,
    lagrangianHessian_twoParticleLagrangian_apply, inner_angularProj_left u.1.1 Y.2.1 X.1.1,
    real_inner_comm Y.2.1 (angularProj u.1.1 X.1.1), inner_angularProj_left u.1.1 X.2.1 Y.1.1,
    real_inner_comm X.2.1 (angularProj u.1.1 Y.1.1), inner_angularProj_left u.1.2 Y.2.2 X.1.2,
    real_inner_comm Y.2.2 (angularProj u.1.2 X.1.2), inner_angularProj_left u.1.2 X.2.2 Y.1.2,
    real_inner_comm X.2.2 (angularProj u.1.2 Y.1.2)]; ring

private theorem hasFDerivAt_twoParticleMomVec₁ (m lam : ℝ) {u : (E × E) × (E × E)}
    (hu : u ∈ twoParticleDomain) :
    ∃ D₁ : E × E →L[ℝ] E,
      HasFDerivAt (fun q : E × E ↦ twoParticleMomVec₁ m lam (q, u.2)) D₁ u.1 ∧
      ∀ d : E × E, D₁ d =
        (-((2 * m) / ‖u.1.1‖ ^ 3) * ⟪radialUnit u.1.1, d.1⟫_ℝ) • angularProj u.1.1 u.2.1 -
          (m / ‖u.1.1‖ ^ 3) • (⟪angularProj u.1.1 u.2.1, d.1⟫_ℝ • radialUnit u.1.1 +
            ⟪radialUnit u.1.1, u.2.1⟫_ℝ • angularProj u.1.1 d.1) +
          ((lam / (2 * ‖u.1.1‖ ^ 2)) * ⟪radialUnit u.1.1, d.1⟫_ℝ) •
            conformalTensor u.1.1 (radialUnit u.1.2) -
          (lam / (2 * ‖u.1.1‖ ^ 2)) • (⟪angularProj u.1.1 (radialUnit u.1.2), d.1⟫_ℝ •
            radialUnit u.1.1 + ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ • angularProj u.1.1 d.1) -
          (lam / (2 * ‖u.1.1‖ * ‖u.1.2‖)) • conformalTensor u.1.1 (angularProj u.1.2 d.2) := by
  have hc₁ : HasFDerivAt (fun q : E × E ↦ m * (‖q.1‖ ^ 2)⁻¹)
      ((-(2 * m / ‖u.1.1‖ ^ 3) • innerSL ℝ (radialUnit u.1.1)).comp
        (ContinuousLinearMap.fst ℝ E E)) u.1 :=
    (((hasFDerivAt_inv_norm_sq hu.1).const_mul m).comp u.1
      (hasFDerivAt_fst (𝕜 := ℝ))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨d₁, d₂⟩ ↦ by simp; ring)
  have hPi₁ := (hasFDerivAt_angularProj_apply hu.1 u.2.1).comp u.1 (hasFDerivAt_fst (𝕜 := ℝ))
  have hc₂ : HasFDerivAt (fun q : E × E ↦ (lam / 2) * ‖q.1‖⁻¹)
      ((-(lam / (2 * ‖u.1.1‖ ^ 2)) • innerSL ℝ (radialUnit u.1.1)).comp
        (ContinuousLinearMap.fst ℝ E E)) u.1 :=
    (((hasFDerivAt_inv_norm hu.1).const_mul (lam / 2)).comp u.1
      (hasFDerivAt_fst (𝕜 := ℝ))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨d₁, d₂⟩ ↦ by simp; ring)
  have hr₁ := (hasFDerivAt_radialUnit hu.1).comp u.1 (hasFDerivAt_fst (𝕜 := ℝ))
  have hr₂ := (hasFDerivAt_radialUnit hu.2).comp u.1 (hasFDerivAt_snd (𝕜 := ℝ))
  have hτ₁₂ := hr₂.add ((hr₁.inner ℝ hr₂).smul hr₁)
  have hfun : (fun q : E × E ↦ twoParticleMomVec₁ m lam (q, u.2)) =
      fun q : E × E ↦ (m * (‖q.1‖ ^ 2)⁻¹) • angularProj q.1 u.2.1 -
        ((lam / 2) * ‖q.1‖⁻¹) •
          (radialUnit q.2 + ⟪radialUnit q.1, radialUnit q.2⟫_ℝ • radialUnit q.1) := by
    ext q; simp only [twoParticleMomVec₁_def, conformalTensor_apply, div_eq_mul_inv]
    congr 2; ring
  refine ⟨_, ((hc₁.smul hPi₁).sub (hc₂.smul hτ₁₂)).congr_of_eventuallyEq
    (Eventually.of_forall (congr_fun hfun)), fun ⟨d₁, d₂⟩ ↦ ?_⟩
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu.1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hu.2
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, Function.comp_apply, Pi.add_apply, Pi.smul_apply', coe_fst',
    coe_snd', smulRight_apply, innerSL_apply_apply, fderivInnerCLM_apply, conformalTensor_apply,
    inner_angularProj_left, real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv, mul_inv]
  rw [real_inner_comm (angularProj u.1.1 (radialUnit u.1.2)) d₁, inner_angularProj_left]; module

/-- Explicit formula for `lagrangianMixedDeriv (twoParticleLagrangian m lam) u w z` on
`twoParticleDomain`. -/
theorem lagrangianMixedDeriv_twoParticleLagrangian_apply (m lam : ℝ) {u : (E × E) × (E × E)}
    (hu : u ∈ twoParticleDomain) (w z : E × E) :
    lagrangianMixedDeriv (twoParticleLagrangian m lam) u w z =
      (-((2 * m) / ‖u.1.1‖ ^ 3) * ⟪radialUnit u.1.1, w.1⟫_ℝ * ⟪angularProj u.1.1 u.2.1, z.1⟫_ℝ -
        (m / ‖u.1.1‖ ^ 3) * (⟪angularProj u.1.1 u.2.1, w.1⟫_ℝ * ⟪radialUnit u.1.1, z.1⟫_ℝ +
          ⟪radialUnit u.1.1, u.2.1⟫_ℝ * ⟪angularProj u.1.1 w.1, z.1⟫_ℝ) +
        (lam / (2 * ‖u.1.1‖ ^ 2)) * ⟪radialUnit u.1.1, w.1⟫_ℝ *
          ⟪conformalTensor u.1.1 (radialUnit u.1.2), z.1⟫_ℝ -
        (lam / (2 * ‖u.1.1‖ ^ 2)) * (⟪angularProj u.1.1 (radialUnit u.1.2), w.1⟫_ℝ *
          ⟪radialUnit u.1.1, z.1⟫_ℝ + ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ *
          ⟪angularProj u.1.1 w.1, z.1⟫_ℝ) -
        (lam / (2 * ‖u.1.1‖ * ‖u.1.2‖)) *
          ⟪conformalTensor u.1.1 (angularProj u.1.2 w.2), z.1⟫_ℝ) +
      (-((2 * m) / ‖u.1.2‖ ^ 3) * ⟪radialUnit u.1.2, w.2⟫_ℝ * ⟪angularProj u.1.2 u.2.2, z.2⟫_ℝ -
        (m / ‖u.1.2‖ ^ 3) * (⟪angularProj u.1.2 u.2.2, w.2⟫_ℝ * ⟪radialUnit u.1.2, z.2⟫_ℝ +
          ⟪radialUnit u.1.2, u.2.2⟫_ℝ * ⟪angularProj u.1.2 w.2, z.2⟫_ℝ) -
        (lam / (2 * ‖u.1.2‖ ^ 2)) * ⟪radialUnit u.1.2, w.2⟫_ℝ *
          ⟪conformalTensor u.1.2 (radialUnit u.1.1), z.2⟫_ℝ +
        (lam / (2 * ‖u.1.2‖ ^ 2)) * (⟪angularProj u.1.2 (radialUnit u.1.1), w.2⟫_ℝ *
          ⟪radialUnit u.1.2, z.2⟫_ℝ + ⟪radialUnit u.1.2, radialUnit u.1.1⟫_ℝ *
          ⟪angularProj u.1.2 w.2, z.2⟫_ℝ) +
        (lam / (2 * ‖u.1.2‖ * ‖u.1.1‖)) *
          ⟪conformalTensor u.1.2 (angularProj u.1.1 w.1), z.2⟫_ℝ) := by
  have hd₁ := hasFDerivAt_twoParticleMomVec₁ m lam hu
  have hd₂ := hasFDerivAt_twoParticleMomVec₁ m (-lam)
    (u := ((u.1.2, u.1.1), (u.2.2, u.2.1))) ⟨hu.2, hu.1⟩
  have h₂_eq : (fun q : E × E ↦ twoParticleMomVec₂ m lam (q, u.2)) =
      fun q : E × E ↦ twoParticleMomVec₁ m (-lam) ((q.2, q.1), (u.2.2, u.2.1)) := by
    ext ⟨q₁, q₂⟩; simp [twoParticleMomVec₂_def, twoParticleMomVec₁_def, neg_div, sub_neg_eq_add]
  have h₂ := (hd₂.choose_spec.1.comp u.1
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E)).prodMk
      (hasFDerivAt_fst (𝕜 := ℝ)))).congr_of_eventuallyEq (Eventually.of_forall (congr_fun h₂_eq))
  let cL : E →L[ℝ] StrongDual ℝ (E × E) :=
    ((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip (ContinuousLinearMap.fst ℝ E E)).comp
      (innerSL ℝ)
  let cR : E →L[ℝ] StrongDual ℝ (E × E) :=
    ((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip (ContinuousLinearMap.snd ℝ E E)).comp
      (innerSL ℝ)
  have hcomp_eq : (fun q : E × E ↦ (linearLegendreMap (twoParticleLagrangian m lam) (q, u.2)).2) =
      fun q : E × E ↦ cL (twoParticleMomVec₁ m lam (q, u.2)) +
        cR (twoParticleMomVec₂ m lam (q, u.2)) :=
    funext fun q ↦ by rw [linearLegendreMap_twoParticleLagrangian_snd]; rfl
  have hcomp := ((cL.hasFDerivAt.comp u.1 hd₁.choose_spec.1).add
    (cR.hasFDerivAt.comp u.1 h₂)).congr_of_eventuallyEq (Eventually.of_forall (congr_fun hcomp_eq))
  rw [lagrangianMixedDeriv_def, hcomp.fderiv]
  simp only [cL, cR, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.prod_apply, coe_fst', coe_snd',
    innerSL_apply_apply, hd₁.choose_spec.2, hd₂.choose_spec.2, inner_sub_left, inner_add_left,
    real_inner_smul_left]; ring

private theorem inner_angularProj_angularProj_left (q₁ q₂ a b : E) :
    ⟪angularProj q₁ a, angularProj q₂ b⟫_ℝ =
      ⟪a, angularProj q₂ b⟫_ℝ - ⟪radialUnit q₁, a⟫_ℝ * ⟪radialUnit q₁, angularProj q₂ b⟫_ℝ := by
  rw [angularProj_apply q₁ a, inner_sub_left, real_inner_smul_left]

private theorem inner_angularProj_angularProj_right (q₁ q₂ a b : E) :
    ⟪angularProj q₁ a, angularProj q₂ b⟫_ℝ =
      ⟪angularProj q₁ a, b⟫_ℝ - ⟪radialUnit q₂, b⟫_ℝ * ⟪radialUnit q₂, angularProj q₁ a⟫_ℝ := by
  rw [angularProj_apply q₂ b, inner_sub_right, real_inner_smul_right,
    real_inner_comm (angularProj q₁ a) (radialUnit q₂), mul_comm]

/-- Coordinate-free formula for `lagrangianForceBilin (twoParticleLagrangian m lam)`
(Eq. (132), lines 2655–2677). -/
theorem lagrangianForceBilin_twoParticleLagrangian_apply (m lam : ℝ)
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) (w z : E × E) :
    lagrangianForceBilin (twoParticleLagrangian m lam) u w z =
      (m / ‖u.1.1‖ ^ 3) * (⟪radialUnit u.1.1, w.1⟫_ℝ * ⟪u.2.1, angularProj u.1.1 z.1⟫_ℝ -
          ⟪radialUnit u.1.1, z.1⟫_ℝ * ⟪u.2.1, angularProj u.1.1 w.1⟫_ℝ) +
        (m / ‖u.1.2‖ ^ 3) * (⟪radialUnit u.1.2, w.2⟫_ℝ * ⟪u.2.2, angularProj u.1.2 z.2⟫_ℝ -
          ⟪radialUnit u.1.2, z.2⟫_ℝ * ⟪u.2.2, angularProj u.1.2 w.2⟫_ℝ) -
        (lam / (‖u.1.1‖ * ‖u.1.2‖)) *
          ((⟪w.1, angularProj u.1.2 z.2⟫_ℝ - ⟪z.1, angularProj u.1.2 w.2⟫_ℝ) +
            (⟪angularProj u.1.1 w.1, z.2⟫_ℝ - ⟪angularProj u.1.1 z.1, w.2⟫_ℝ) -
            (⟪angularProj u.1.1 w.1, angularProj u.1.2 z.2⟫_ℝ -
              ⟪angularProj u.1.1 z.1, angularProj u.1.2 w.2⟫_ℝ)) -
        (lam / ‖u.1.1‖ ^ 2) *
          (⟪radialUnit u.1.1, w.1⟫_ℝ * ⟪radialUnit u.1.2, angularProj u.1.1 z.1⟫_ℝ -
            ⟪radialUnit u.1.1, z.1⟫_ℝ * ⟪radialUnit u.1.2, angularProj u.1.1 w.1⟫_ℝ) +
        (lam / ‖u.1.2‖ ^ 2) *
          (⟪radialUnit u.1.2, w.2⟫_ℝ * ⟪radialUnit u.1.1, angularProj u.1.2 z.2⟫_ℝ -
            ⟪radialUnit u.1.2, z.2⟫_ℝ * ⟪radialUnit u.1.1, angularProj u.1.2 w.2⟫_ℝ) := by
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu.1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hu.2
  have hm1 : ⟪angularProj u.1.1 w.1, angularProj u.1.2 z.2⟫_ℝ =
      (1 / 2 : ℝ) *
        ((⟪w.1, angularProj u.1.2 z.2⟫_ℝ -
          ⟪radialUnit u.1.1, w.1⟫_ℝ * ⟪radialUnit u.1.1, angularProj u.1.2 z.2⟫_ℝ) +
        (⟪angularProj u.1.1 w.1, z.2⟫_ℝ -
          ⟪radialUnit u.1.2, z.2⟫_ℝ * ⟪radialUnit u.1.2, angularProj u.1.1 w.1⟫_ℝ)) := by
    linarith [inner_angularProj_angularProj_left u.1.1 u.1.2 w.1 z.2,
      inner_angularProj_angularProj_right u.1.1 u.1.2 w.1 z.2]
  have hm2 : ⟪angularProj u.1.1 z.1, angularProj u.1.2 w.2⟫_ℝ =
      (1 / 2 : ℝ) *
        ((⟪z.1, angularProj u.1.2 w.2⟫_ℝ -
          ⟪radialUnit u.1.1, z.1⟫_ℝ * ⟪radialUnit u.1.1, angularProj u.1.2 w.2⟫_ℝ) +
        (⟪angularProj u.1.1 z.1, w.2⟫_ℝ -
          ⟪radialUnit u.1.2, w.2⟫_ℝ * ⟪radialUnit u.1.2, angularProj u.1.1 z.1⟫_ℝ)) := by
    linarith [inner_angularProj_angularProj_left u.1.1 u.1.2 z.1 w.2,
      inner_angularProj_angularProj_right u.1.1 u.1.2 z.1 w.2]
  have ha₁ (x : E) : ⟪radialUnit u.1.2, angularProj u.1.1 x⟫_ℝ = ⟪radialUnit u.1.2, x⟫_ℝ -
      ⟪radialUnit u.1.1, x⟫_ℝ * ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ := by
    rw [angularProj_apply, inner_sub_right, real_inner_smul_right,
      real_inner_comm (radialUnit u.1.1) (radialUnit u.1.2)]
  have ha₂ (x : E) : ⟪radialUnit u.1.1, angularProj u.1.2 x⟫_ℝ = ⟪radialUnit u.1.1, x⟫_ℝ -
      ⟪radialUnit u.1.2, x⟫_ℝ * ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ := by
    rw [angularProj_apply, inner_sub_right, real_inner_smul_right]
  have hb₁ (x : E) : ⟪angularProj u.1.1 (radialUnit u.1.2), x⟫_ℝ = ⟪radialUnit u.1.2, x⟫_ℝ -
      ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ * ⟪radialUnit u.1.1, x⟫_ℝ := by
    rw [angularProj_apply, inner_sub_left, real_inner_smul_left]
  have hb₂ (x : E) : ⟪angularProj u.1.2 (radialUnit u.1.1), x⟫_ℝ = ⟪radialUnit u.1.1, x⟫_ℝ -
      ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ * ⟪radialUnit u.1.2, x⟫_ℝ := by
    rw [angularProj_apply, inner_sub_left, real_inner_smul_left,
      real_inner_comm (radialUnit u.1.1) (radialUnit u.1.2)]
  rw [lagrangianForceBilin_apply, lagrangianMixedDeriv_twoParticleLagrangian_apply m lam hu z w,
    lagrangianMixedDeriv_twoParticleLagrangian_apply m lam hu w z, hm1, hm2]
  simp only [conformalTensor_apply, inner_add_left, real_inner_smul_left, ha₁, ha₂, hb₁, hb₂]
  rw [inner_angularProj_left u.1.1 u.2.1 w.1, inner_angularProj_left u.1.1 u.2.1 z.1,
    inner_angularProj_left u.1.2 u.2.2 w.2, inner_angularProj_left u.1.2 u.2.2 z.2,
    inner_angularProj_left u.1.1 z.1 w.1, real_inner_comm (angularProj u.1.1 w.1) z.1,
    inner_angularProj_left u.1.2 z.2 w.2, real_inner_comm (angularProj u.1.2 w.2) z.2,
    real_inner_comm (angularProj u.1.2 z.2) w.1, real_inner_comm (angularProj u.1.2 w.2) z.1,
    real_inner_comm u.2.1 (radialUnit u.1.1), real_inner_comm u.2.2 (radialUnit u.1.2),
    real_inner_comm (radialUnit u.1.2) (radialUnit u.1.1),
    real_inner_comm z.1 (radialUnit u.1.1), real_inner_comm w.1 (radialUnit u.1.1),
    real_inner_comm z.2 (radialUnit u.1.2), real_inner_comm w.2 (radialUnit u.1.2)]
  field_simp [hnq₁, hnq₂]; ring

/-- Coordinate-free formula for `lagrangianOmegaF (twoParticleLagrangian m lam)` (Eq. (132)).
-/
theorem lagrangianOmegaF_twoParticleLagrangian_apply (m lam : ℝ)
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) (X Y : (E × E) × (E × E)) :
    lagrangianOmegaF (twoParticleLagrangian m lam) u ![X, Y] =
      (m / ‖u.1.1‖ ^ 3) * (⟪radialUnit u.1.1, X.1.1⟫_ℝ * ⟪u.2.1, angularProj u.1.1 Y.1.1⟫_ℝ -
          ⟪radialUnit u.1.1, Y.1.1⟫_ℝ * ⟪u.2.1, angularProj u.1.1 X.1.1⟫_ℝ) +
        (m / ‖u.1.2‖ ^ 3) * (⟪radialUnit u.1.2, X.1.2⟫_ℝ * ⟪u.2.2, angularProj u.1.2 Y.1.2⟫_ℝ -
          ⟪radialUnit u.1.2, Y.1.2⟫_ℝ * ⟪u.2.2, angularProj u.1.2 X.1.2⟫_ℝ) -
        (lam / (‖u.1.1‖ * ‖u.1.2‖)) *
          ((⟪X.1.1, angularProj u.1.2 Y.1.2⟫_ℝ - ⟪Y.1.1, angularProj u.1.2 X.1.2⟫_ℝ) +
            (⟪angularProj u.1.1 X.1.1, Y.1.2⟫_ℝ - ⟪angularProj u.1.1 Y.1.1, X.1.2⟫_ℝ) -
            (⟪angularProj u.1.1 X.1.1, angularProj u.1.2 Y.1.2⟫_ℝ -
              ⟪angularProj u.1.1 Y.1.1, angularProj u.1.2 X.1.2⟫_ℝ)) -
        (lam / ‖u.1.1‖ ^ 2) *
          (⟪radialUnit u.1.1, X.1.1⟫_ℝ * ⟪radialUnit u.1.2, angularProj u.1.1 Y.1.1⟫_ℝ -
            ⟪radialUnit u.1.1, Y.1.1⟫_ℝ * ⟪radialUnit u.1.2, angularProj u.1.1 X.1.1⟫_ℝ) +
        (lam / ‖u.1.2‖ ^ 2) *
          (⟪radialUnit u.1.2, X.1.2⟫_ℝ * ⟪radialUnit u.1.1, angularProj u.1.2 Y.1.2⟫_ℝ -
            ⟪radialUnit u.1.2, Y.1.2⟫_ℝ * ⟪radialUnit u.1.1, angularProj u.1.2 X.1.2⟫_ℝ) := by
  rw [lagrangianOmegaF_apply, lagrangianForceBilin_twoParticleLagrangian_apply m lam hu]

end MomentaHessianAndForms

section KernelsAndSymmetrySections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mem_hessianKer_twoParticleLagrangian_iff {m lam : ℝ} (hm : m ≠ 0)
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) {z : E × E} :
    z ∈ hessianKer (twoParticleLagrangian m lam) u ↔
      (∃ c₁ : ℝ, z.1 = c₁ • radialUnit u.1.1) ∧ (∃ c₂ : ℝ, z.2 = c₂ • radialUnit u.1.2) := by
  rcases z with ⟨w₁, w₂⟩
  have h1 : m / ‖u.1.1‖ ^ 2 ≠ 0 := div_ne_zero hm (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu.1))
  have h2 : m / ‖u.1.2‖ ^ 2 ≠ 0 := div_ne_zero hm (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu.2))
  simp only [mem_hessianKer_iff, ContinuousLinearMap.ext_iff, zero_apply, Prod.forall,
    lagrangianHessian_twoParticleLagrangian_apply, ← angularProj_eq_zero_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hz₁, hz₂⟩ z₁ z₂ ↦ by simp [hz₁, hz₂]⟩
  · have h0 := h (angularProj u.1.1 w₁) 0
    rw [inner_zero_right, mul_zero, add_zero, real_inner_self_eq_norm_sq, mul_eq_zero,
      sq_eq_zero_iff, norm_eq_zero] at h0
    exact h0.resolve_left h1
  · have h0 := h 0 (angularProj u.1.2 w₂)
    rw [inner_zero_right, mul_zero, zero_add, real_inner_self_eq_norm_sq, mul_eq_zero,
      sq_eq_zero_iff, norm_eq_zero] at h0
    exact h0.resolve_left h2

theorem hessianKer_twoParticleLagrangian {m lam : ℝ} (hm : m ≠ 0)
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) :
    hessianKer (twoParticleLagrangian m lam) u =
      Submodule.span ℝ {(radialUnit u.1.1, (0 : E)), ((0 : E), radialUnit u.1.2)} := by
  ext ⟨z₁, z₂⟩
  simp only [mem_hessianKer_twoParticleLagrangian_iff hm hu, Submodule.mem_span_pair,
    Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_zero, add_zero,
    zero_add]
  exact ⟨fun ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩ ↦ ⟨c₁, c₂, h₁.symm, h₂.symm⟩,
    fun ⟨c₁, c₂, h₁, h₂⟩ ↦ ⟨⟨c₁, h₁.symm⟩, ⟨c₂, h₂.symm⟩⟩⟩

theorem finrank_hessianKer_twoParticleLagrangian {m lam : ℝ} (hm : m ≠ 0)
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) :
    Module.finrank ℝ (hessianKer (twoParticleLagrangian m lam) u) = 2 := by
  let v : Fin 2 → E × E := ![(radialUnit u.1.1, (0 : E)), ((0 : E), radialUnit u.1.2)]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    · exact (smul_eq_zero.mp (by simpa [v] using congr_arg Prod.fst hc)).resolve_right
        (radialUnit_ne_zero hu.1)
    · exact (smul_eq_zero.mp (by simpa [v] using congr_arg Prod.snd hc)).resolve_right
        (radialUnit_ne_zero hu.2)
  rw [hessianKer_twoParticleLagrangian hm hu, show ({(radialUnit u.1.1, (0 : E)),
    ((0 : E), radialUnit u.1.2)} : Set (E × E)) = Set.range v by ext x; simp [v]; tauto,
    finrank_span_eq_card hli, Fintype.card_fin]

theorem reducedForceBilin_twoParticleLagrangian_eq_zero {m lam : ℝ} (hm : m ≠ 0)
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) :
    reducedForceBilin (twoParticleLagrangian m lam) u = 0 := by
  ext z₁ z₂
  rcases (mem_hessianKer_twoParticleLagrangian_iff hm hu).mp z₁.2 with ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
  rcases (mem_hessianKer_twoParticleLagrangian_iff hm hu).mp z₂.2 with ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩
  rw [LinearMap.zero_apply, LinearMap.zero_apply, reducedForceBilin_apply,
    lagrangianForceBilin_twoParticleLagrangian_apply m lam hu]
  simp [hc₁, hc₂, hd₁, hd₂]

theorem finrank_omegaLKer_twoParticleLagrangian [FiniteDimensional ℝ E] {m lam : ℝ} (hm : m ≠ 0)
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) :
    Module.finrank ℝ (omegaLKer (twoParticleLagrangian m lam) u) = 4 := by
  have hL2 := contDiffAt_twoParticleLagrangian_two m lam hu
  have h := (finrank_omegaLKer_eq_two_mul_iff hL2).mpr
    (reducedForceBilin_twoParticleLagrangian_eq_zero hm hu)
  rw [finrank_hessianKer_twoParticleLagrangian hm hu] at h; omega

theorem linearLegendreMap_twoParticleLagrangian_eq_iff {m lam : ℝ} (hm : m ≠ 0)
    {u₁ u₂ : (E × E) × (E × E)} (hu₁ : u₁ ∈ twoParticleDomain) :
    linearLegendreMap (twoParticleLagrangian m lam) u₁ =
        linearLegendreMap (twoParticleLagrangian m lam) u₂ ↔
      u₁.1 = u₂.1 ∧ angularProj u₁.1.1 u₁.2.1 = angularProj u₁.1.1 u₂.2.1 ∧
        angularProj u₁.1.2 u₁.2.2 = angularProj u₁.1.2 u₂.2.2 := by
  rcases u₁ with ⟨⟨q₁, q₂⟩, ⟨v₁, v₂⟩⟩; rcases u₂ with ⟨⟨q₁', q₂'⟩, ⟨v₁', v₂'⟩⟩
  have hc₁ : m / ‖q₁‖ ^ 2 ≠ 0 := div_ne_zero hm (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu₁.1))
  have hc₂ : m / ‖q₂‖ ^ 2 ≠ 0 := div_ne_zero hm (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu₁.2))
  refine ⟨fun h ↦ ?_, fun ⟨hfst, ha₁, ha₂⟩ ↦ Prod.ext
    ((linearLegendreMap_fst _ _).trans (hfst.trans (linearLegendreMap_fst _ _).symm)) (by
      rw [linearLegendreMap_twoParticleLagrangian_snd,
        linearLegendreMap_twoParticleLagrangian_snd]
      dsimp only at hfst ha₁ ha₂
      simp only [twoParticleMomVec₁_apply, twoParticleMomVec₂_apply, ← hfst, ha₁, ha₂])⟩
  have hfst : (q₁, q₂) = (q₁', q₂') := by simpa [linearLegendreMap_fst] using congr_arg Prod.fst h
  have hsnd := congr_arg Prod.snd h
  rw [linearLegendreMap_twoParticleLagrangian_snd, linearLegendreMap_twoParticleLagrangian_snd,
    ← hfst] at hsnd
  have hp₁ : twoParticleMomVec₁ m lam ((q₁, q₂), (v₁, v₂)) =
      twoParticleMomVec₁ m lam ((q₁, q₂), (v₁', v₂')) := by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    have hev := congr_arg (fun α : StrongDual ℝ (E × E) ↦
      α (twoParticleMomVec₁ m lam ((q₁, q₂), (v₁, v₂)) -
        twoParticleMomVec₁ m lam ((q₁, q₂), (v₁', v₂')), 0)) hsnd
    simp only [pairInnerDual_apply, inner_zero_right, add_zero] at hev
    rw [inner_sub_left, hev, sub_self]
  have hp₂ : twoParticleMomVec₂ m lam ((q₁, q₂), (v₁, v₂)) =
      twoParticleMomVec₂ m lam ((q₁, q₂), (v₁', v₂')) := by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    have hev := congr_arg (fun α : StrongDual ℝ (E × E) ↦
      α (0, twoParticleMomVec₂ m lam ((q₁, q₂), (v₁, v₂)) -
        twoParticleMomVec₂ m lam ((q₁, q₂), (v₁', v₂')))) hsnd
    simp only [pairInnerDual_apply, inner_zero_right, zero_add] at hev
    rw [inner_sub_left, hev, sub_self]
  simp only [twoParticleMomVec₁_apply, twoParticleMomVec₂_apply, sub_left_inj, add_left_inj]
    at hp₁ hp₂
  exact ⟨hfst, smul_right_injective E hc₁ hp₁, smul_right_injective E hc₂ hp₂⟩

/-- Almost regularity of `twoParticleLagrangian m lam` (`N₀ = 2`) whenever `m ≠ 0`. -/
theorem isAlmostRegularLagrangianOn_twoParticleLagrangian [FiniteDimensional ℝ E] [Nontrivial E]
    {m lam : ℝ} (hm : m ≠ 0) :
    IsAlmostRegularLagrangianOn (twoParticleLagrangian (E := E) m lam) twoParticleDomain 2 := by
  obtain ⟨q, hq⟩ := exists_ne (0 : E)
  refine isAlmostRegularLagrangianOn_iff.mpr ⟨isOpen_twoParticleDomain,
    ⟨((q, q), (0, 0)), hq, hq⟩, contDiffOn_twoParticleLagrangian m lam,
    fun _ hu ↦ finrank_hessianKer_twoParticleLagrangian hm hu,
    ⟨4, fun _ hu ↦ finrank_omegaLKer_twoParticleLagrangian hm hu⟩, ?_, inferInstance⟩
  rintro s ⟨u₀, hu₀, rfl⟩
  have hconv : Convex ℝ {u ∈ (twoParticleDomain : Set ((E × E) × (E × E))) |
      linearLegendreMap (twoParticleLagrangian m lam) u =
        linearLegendreMap (twoParticleLagrangian m lam) u₀} := by
    intro u hu v hv a b ha hb hab
    have hu_eq := (linearLegendreMap_twoParticleLagrangian_eq_iff hm hu₀).mp hu.2.symm
    have hv_eq := (linearLegendreMap_twoParticleLagrangian_eq_iff hm hu₀).mp hv.2.symm
    have hq : (a • u + b • v).1 = u₀.1 := by
      simp only [Prod.fst_add, Prod.smul_fst, ← hu_eq.1, ← hv_eq.1, ← add_smul, hab, one_smul]
    refine ⟨by rw [mem_twoParticleDomain_iff, hq]; exact hu₀,
      ((linearLegendreMap_twoParticleLagrangian_eq_iff hm hu₀).mpr ⟨hq.symm, ?_, ?_⟩).symm⟩
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, map_add, map_smul,
        ← hu_eq.2.1, ← hv_eq.2.1, ← add_smul, hab, one_smul]
    · simp only [Prod.snd_add, Prod.smul_snd, map_add, map_smul,
        ← hu_eq.2.2, ← hv_eq.2.2, ← add_smul, hab, one_smul]
  exact hconv.isConnected ⟨u₀, hu₀, rfl⟩

/-- First horizontal Hessian-null generator `U^q_{(1)} = ((q̂₁, 0), (0, 0))`. -/
noncomputable def twoParticleHorizNull₁ (u : (E × E) × (E × E)) : (E × E) × (E × E) :=
  ((radialUnit u.1.1, 0), (0, 0))
theorem twoParticleHorizNull₁_def (u : (E × E) × (E × E)) :
    twoParticleHorizNull₁ u = ((radialUnit u.1.1, 0), (0, 0)) := by rfl
@[simp, grind =] theorem twoParticleHorizNull₁_apply (q₁ q₂ v₁ v₂ : E) :
    twoParticleHorizNull₁ ((q₁, q₂), (v₁, v₂)) = ((radialUnit q₁, 0), (0, 0)) := by rfl

/-- Second horizontal Hessian-null generator `U^q_{(2)} = ((0, q̂₂), (0, 0))`. -/
noncomputable def twoParticleHorizNull₂ (u : (E × E) × (E × E)) : (E × E) × (E × E) :=
  ((0, radialUnit u.1.2), (0, 0))
theorem twoParticleHorizNull₂_def (u : (E × E) × (E × E)) :
    twoParticleHorizNull₂ u = ((0, radialUnit u.1.2), (0, 0)) := by rfl
@[simp, grind =] theorem twoParticleHorizNull₂_apply (q₁ q₂ v₁ v₂ : E) :
    twoParticleHorizNull₂ ((q₁, q₂), (v₁, v₂)) = ((0, radialUnit q₂), (0, 0)) := by rfl

/-- First vertical Hessian-null generator `U^v_{(1)} = ((0, 0), (q̂₁, 0))`. -/
noncomputable def twoParticleVertNull₁ (u : (E × E) × (E × E)) : (E × E) × (E × E) :=
  ((0, 0), (radialUnit u.1.1, 0))
theorem twoParticleVertNull₁_def (u : (E × E) × (E × E)) :
    twoParticleVertNull₁ u = ((0, 0), (radialUnit u.1.1, 0)) := by rfl
@[simp, grind =] theorem twoParticleVertNull₁_apply (q₁ q₂ v₁ v₂ : E) :
    twoParticleVertNull₁ ((q₁, q₂), (v₁, v₂)) = ((0, 0), (radialUnit q₁, 0)) := by rfl

/-- Second vertical Hessian-null generator `U^v_{(2)} = ((0, 0), (0, q̂₂))`. -/
noncomputable def twoParticleVertNull₂ (u : (E × E) × (E × E)) : (E × E) × (E × E) :=
  ((0, 0), (0, radialUnit u.1.2))
theorem twoParticleVertNull₂_def (u : (E × E) × (E × E)) :
    twoParticleVertNull₂ u = ((0, 0), (0, radialUnit u.1.2)) := by rfl
@[simp, grind =] theorem twoParticleVertNull₂_apply (q₁ q₂ v₁ v₂ : E) :
    twoParticleVertNull₂ ((q₁, q₂), (v₁, v₂)) = ((0, 0), (0, radialUnit q₂)) := by rfl

theorem isVertNullSectionOn_twoParticleVertNull₁ (m lam : ℝ) :
    IsVertNullSectionOn (twoParticleLagrangian (E := E) m lam) twoParticleDomain
      twoParticleVertNull₁ :=
  isVertNullSectionOn_iff.mpr fun _ _ ↦ mem_vertNullSubspace_iff.mpr
    ⟨rfl, mem_hessianKer_iff.mpr (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by
      simp [twoParticleVertNull₁_def])⟩

theorem isVertNullSectionOn_twoParticleVertNull₂ (m lam : ℝ) :
    IsVertNullSectionOn (twoParticleLagrangian (E := E) m lam) twoParticleDomain
      twoParticleVertNull₂ :=
  isVertNullSectionOn_iff.mpr fun _ _ ↦ mem_vertNullSubspace_iff.mpr
    ⟨rfl, mem_hessianKer_iff.mpr (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by
      simp [twoParticleVertNull₂_def])⟩

theorem contDiffOn_twoParticleVertNull₁ :
    ContDiffOn ℝ ∞ (twoParticleVertNull₁ (E := E)) twoParticleDomain :=
  (contDiffOn_const.prodMk contDiffOn_const).prodMk ((cd_r1 (E := E)).prodMk contDiffOn_const)

theorem contDiffOn_twoParticleVertNull₂ :
    ContDiffOn ℝ ∞ (twoParticleVertNull₂ (E := E)) twoParticleDomain :=
  (contDiffOn_const.prodMk contDiffOn_const).prodMk (contDiffOn_const.prodMk (cd_r2 (E := E)))

/-- First kernel section `P_{(1)}` of `ker̄ Ω_L` (Eq. (134)). -/
noncomputable def twoParticleSymmSection₁ (m lam : ℝ)
    (u : (E × E) × (E × E)) : (E × E) × (E × E) :=
  ((radialUnit u.1.1, 0),
    (‖u.1.1‖⁻¹ • angularProj u.1.1 u.2.1 - (lam / m) • angularProj u.1.1 (radialUnit u.1.2),
      -((lam / m) * (‖u.1.2‖ / ‖u.1.1‖)) • angularProj u.1.2 (radialUnit u.1.1)))
theorem twoParticleSymmSection₁_def (m lam : ℝ) (u : (E × E) × (E × E)) :
    twoParticleSymmSection₁ m lam u = ((radialUnit u.1.1, 0),
      (‖u.1.1‖⁻¹ • angularProj u.1.1 u.2.1 - (lam / m) • angularProj u.1.1 (radialUnit u.1.2),
        -((lam / m) * (‖u.1.2‖ / ‖u.1.1‖)) • angularProj u.1.2 (radialUnit u.1.1))) := by rfl
@[simp, grind =] theorem twoParticleSymmSection₁_apply (m lam : ℝ) (q₁ q₂ v₁ v₂ : E) :
    twoParticleSymmSection₁ m lam ((q₁, q₂), (v₁, v₂)) = ((radialUnit q₁, 0),
      (‖q₁‖⁻¹ • angularProj q₁ v₁ - (lam / m) • angularProj q₁ (radialUnit q₂),
        -((lam / m) * (‖q₂‖ / ‖q₁‖)) • angularProj q₂ (radialUnit q₁))) := by rfl

/-- Second kernel section `P_{(2)}` of `ker̄ Ω_L` (Eq. (134)). -/
noncomputable def twoParticleSymmSection₂ (m lam : ℝ)
    (u : (E × E) × (E × E)) : (E × E) × (E × E) :=
  ((0, radialUnit u.1.2),
    (((lam / m) * (‖u.1.1‖ / ‖u.1.2‖)) • angularProj u.1.1 (radialUnit u.1.2),
      ‖u.1.2‖⁻¹ • angularProj u.1.2 u.2.2 + (lam / m) • angularProj u.1.2 (radialUnit u.1.1)))
theorem twoParticleSymmSection₂_def (m lam : ℝ) (u : (E × E) × (E × E)) :
    twoParticleSymmSection₂ m lam u = ((0, radialUnit u.1.2),
      (((lam / m) * (‖u.1.1‖ / ‖u.1.2‖)) • angularProj u.1.1 (radialUnit u.1.2),
        ‖u.1.2‖⁻¹ • angularProj u.1.2 u.2.2 +
          (lam / m) • angularProj u.1.2 (radialUnit u.1.1))) := by rfl
@[simp, grind =] theorem twoParticleSymmSection₂_apply (m lam : ℝ) (q₁ q₂ v₁ v₂ : E) :
    twoParticleSymmSection₂ m lam ((q₁, q₂), (v₁, v₂)) = ((0, radialUnit q₂),
      (((lam / m) * (‖q₁‖ / ‖q₂‖)) • angularProj q₁ (radialUnit q₂),
        ‖q₂‖⁻¹ • angularProj q₂ v₂ + (lam / m) • angularProj q₂ (radialUnit q₁))) := by rfl

theorem contDiffOn_twoParticleSymmSection₁ (m lam : ℝ) :
    ContDiffOn ℝ ∞ (twoParticleSymmSection₁ (E := E) m lam) twoParticleDomain := by
  have hi₁ := (cd_n1 (E := E)).inv fun _ hu ↦ norm_ne_zero_iff.mpr hu.1
  have hs₁ := (hi₁.smul (cd_pi1.clm_apply cd_v1)).sub
    ((contDiffOn_const (c := lam / m)).smul (cd_pi1.clm_apply cd_r2))
  have hs₂ := (((contDiffOn_const (c := lam / m)).mul ((cd_n2 (E := E)).div cd_n1
    fun _ hu ↦ norm_ne_zero_iff.mpr hu.1)).neg).smul (cd_pi2.clm_apply cd_r1)
  rw [show twoParticleSymmSection₁ (E := E) m lam = fun u ↦ ((radialUnit u.1.1, 0),
      (‖u.1.1‖⁻¹ • angularProj u.1.1 u.2.1 - (lam / m) • angularProj u.1.1 (radialUnit u.1.2),
        -((lam / m) * (‖u.1.2‖ / ‖u.1.1‖)) • angularProj u.1.2 (radialUnit u.1.1))) from
    funext (twoParticleSymmSection₁_def m lam)]
  exact (cd_r1.prodMk contDiffOn_const).prodMk (hs₁.prodMk hs₂)

theorem contDiffOn_twoParticleSymmSection₂ (m lam : ℝ) :
    ContDiffOn ℝ ∞ (twoParticleSymmSection₂ (E := E) m lam) twoParticleDomain := by
  have hi₂ := (cd_n2 (E := E)).inv fun _ hu ↦ norm_ne_zero_iff.mpr hu.2
  have hs₁ := ((contDiffOn_const (c := lam / m)).mul ((cd_n1 (E := E)).div cd_n2
    fun _ hu ↦ norm_ne_zero_iff.mpr hu.2)).smul (cd_pi1.clm_apply cd_r2)
  have hs₂ := (hi₂.smul (cd_pi2.clm_apply cd_v2)).add
    ((contDiffOn_const (c := lam / m)).smul (cd_pi2.clm_apply cd_r1))
  rw [show twoParticleSymmSection₂ (E := E) m lam = fun u ↦ ((0, radialUnit u.1.2),
      (((lam / m) * (‖u.1.1‖ / ‖u.1.2‖)) • angularProj u.1.1 (radialUnit u.1.2),
        ‖u.1.2‖⁻¹ • angularProj u.1.2 u.2.2 + (lam / m) • angularProj u.1.2 (radialUnit u.1.1)))
    from funext (twoParticleSymmSection₂_def m lam)]
  exact (contDiffOn_const.prodMk cd_r2).prodMk (hs₁.prodMk hs₂)

theorem mem_omegaLKer_twoParticleSymmSection₁ {m lam : ℝ} (hm : m ≠ 0)
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) :
    twoParticleSymmSection₁ m lam u ∈ omegaLKer (twoParticleLagrangian m lam) u := by
  have hL2 := contDiffAt_twoParticleLagrangian_two m lam hu
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu.1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hu.2
  refine (mem_omegaLKer_iff hL2).mpr ⟨(mem_hessianKer_twoParticleLagrangian_iff hm hu).mpr
    ⟨⟨1, by simp [twoParticleSymmSection₁_def]⟩, ⟨0, by simp [twoParticleSymmSection₁_def]⟩⟩,
    fun ⟨w₁, w₂⟩ ↦ ?_⟩
  rw [lagrangianHessian_twoParticleLagrangian_apply,
    lagrangianForceBilin_twoParticleLagrangian_apply m lam hu]
  simp only [twoParticleSymmSection₁_def, map_sub, map_smul, map_zero, angularProj_angularProj,
    inner_sub_left, real_inner_smul_left, angularProj_radialUnit, inner_zero_right,
    inner_zero_left, inner_radialUnit_self hu.1, inner_angularProj_left u.1.1,
    inner_angularProj_left u.1.2]
  field_simp [hm, hnq₁, hnq₂]; ring

theorem mem_omegaLKer_twoParticleSymmSection₂ {m lam : ℝ} (hm : m ≠ 0)
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) :
    twoParticleSymmSection₂ m lam u ∈ omegaLKer (twoParticleLagrangian m lam) u := by
  have hL2 := contDiffAt_twoParticleLagrangian_two m lam hu
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu.1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hu.2
  refine (mem_omegaLKer_iff hL2).mpr ⟨(mem_hessianKer_twoParticleLagrangian_iff hm hu).mpr
    ⟨⟨0, by simp [twoParticleSymmSection₂_def]⟩, ⟨1, by simp [twoParticleSymmSection₂_def]⟩⟩,
    fun ⟨w₁, w₂⟩ ↦ ?_⟩
  rw [lagrangianHessian_twoParticleLagrangian_apply,
    lagrangianForceBilin_twoParticleLagrangian_apply m lam hu]
  simp only [twoParticleSymmSection₂_def, map_add, map_smul, map_zero, angularProj_angularProj,
    inner_add_left, real_inner_smul_left, angularProj_radialUnit, inner_zero_right,
    inner_zero_left, inner_radialUnit_self hu.2, inner_angularProj_left u.1.1,
    inner_angularProj_left u.1.2]
  rw [← inner_angularProj_left u.1.1 w₁ (radialUnit u.1.2),
    real_inner_comm (angularProj u.1.1 w₁) (radialUnit u.1.2)]
  field_simp [hm, hnq₁, hnq₂]; ring

/-- Sufficient condition for `IsOmegaLBarKerSectionOn` when `(P x).1 = Pq x.1` depends only
on `q`. -/
theorem isOmegaLBarKerSectionOn_of_fst_only_q {m lam : ℝ}
    {P : (E × E) × (E × E) → (E × E) × (E × E)} {Pq : E × E → E × E}
    (hPq : ∀ x, (P x).1 = Pq x.1) (hP_diff : DifferentiableOn ℝ P twoParticleDomain)
    (hPq_diff : ∀ q : E × E, q.1 ≠ 0 → q.2 ≠ 0 → DifferentiableAt ℝ Pq q)
    (hP_ker : ∀ u ∈ twoParticleDomain, P u ∈ omegaLKer (twoParticleLagrangian m lam) u) :
    IsOmegaLBarKerSectionOn (twoParticleLagrangian m lam) twoParticleDomain P := by
  refine isOmegaLBarKerSectionOn_iff.mpr
    ⟨isOpen_twoParticleDomain, hP_diff, hP_ker, fun G hGd hG u hu ↦ ?_⟩
  have hnhds := isOpen_twoParticleDomain.mem_nhds hu
  have hu' := mem_twoParticleDomain_iff.mp hu
  have hG1 : ∀ x ∈ (twoParticleDomain : Set ((E × E) × (E × E))), (G x).1 = 0 := fun x hx ↦
    (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG x hx)).1
  have hfd : fderiv ℝ (fun x ↦ (P x).1) u =
      (fderiv ℝ Pq u.1).comp (ContinuousLinearMap.fst ℝ (E × E) (E × E)) := by
    rw [show (fun x ↦ (P x).1) = fun x ↦ Pq x.1 from funext hPq]
    exact ((hPq_diff u.1 hu'.1 hu'.2).hasFDerivAt.comp u (hasFDerivAt_fst (𝕜 := ℝ))).fderiv
  have hGd_u : DifferentiableAt ℝ G u := hGd.differentiableAt hnhds
  have hP_u : DifferentiableAt ℝ P u := hP_diff.differentiableAt hnhds
  rw [mem_vertSubspace_iff,
    fst_lieBracket_of_vert (E := E × E) isOpen_twoParticleDomain hu hGd_u hP_u hG1, hfd,
    ContinuousLinearMap.comp_apply, coe_fst', hG1 u hu, map_zero]

theorem isOmegaLBarKerSectionOn_twoParticleSymmSection₁ {m lam : ℝ} (hm : m ≠ 0) :
    IsOmegaLBarKerSectionOn (twoParticleLagrangian (E := E) m lam) twoParticleDomain
      (twoParticleSymmSection₁ m lam) :=
  isOmegaLBarKerSectionOn_of_fst_only_q (Pq := fun q ↦ (radialUnit q.1, 0))
    (fun x ↦ by simp [twoParticleSymmSection₁_def])
    ((contDiffOn_twoParticleSymmSection₁ m lam).differentiableOn (by simp))
    (fun q hq₁ _ ↦ (hasFDerivAt_radialUnit hq₁).differentiableAt.comp q
      (hasFDerivAt_fst (𝕜 := ℝ)).differentiableAt |>.prodMk (differentiableAt_const 0))
    fun _ hu ↦ mem_omegaLKer_twoParticleSymmSection₁ hm hu

theorem isOmegaLBarKerSectionOn_twoParticleSymmSection₂ {m lam : ℝ} (hm : m ≠ 0) :
    IsOmegaLBarKerSectionOn (twoParticleLagrangian (E := E) m lam) twoParticleDomain
      (twoParticleSymmSection₂ m lam) :=
  isOmegaLBarKerSectionOn_of_fst_only_q (Pq := fun q ↦ (0, radialUnit q.2))
    (fun x ↦ by simp [twoParticleSymmSection₂_def])
    ((contDiffOn_twoParticleSymmSection₂ m lam).differentiableOn (by simp))
    (fun q _ hq₂ ↦ (differentiableAt_const (0 : E)).prodMk
      ((hasFDerivAt_radialUnit hq₂).differentiableAt.comp q
        (hasFDerivAt_snd (𝕜 := ℝ)).differentiableAt))
    fun _ hu ↦ mem_omegaLKer_twoParticleSymmSection₂ hm hu

end KernelsAndSymmetrySections

section EnergyConstraintAndSolvf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact kinetic-energy formula for `twoParticleLagrangian m lam` (Eq. (135)). -/
@[simp]
theorem lagrangianLinearEnergy_twoParticleLagrangian (m lam : ℝ) (u : (E × E) × (E × E)) :
    lagrangianLinearEnergy (twoParticleLagrangian m lam) u = (1 / 2 : ℝ) * m *
      (⟪u.2.1, angularProj u.1.1 u.2.1⟫_ℝ / ‖u.1.1‖ ^ 2 +
        ⟪u.2.2, angularProj u.1.2 u.2.2⟫_ℝ / ‖u.1.2‖ ^ 2) := by
  rw [lagrangianLinearEnergy_def, linearLegendreMap_twoParticleLagrangian_snd,
    twoParticleLagrangian_def]
  simp only [pairInnerDual_apply, twoParticleMomVec₁_def, twoParticleMomVec₂_def, inner_sub_left,
    inner_add_left, real_inner_smul_left, inner_conformalTensor_left,
    real_inner_comm (angularProj u.1.1 u.2.1) u.2.1,
    real_inner_comm (angularProj u.1.2 u.2.2) u.2.2]; ring

/-- First-order Lagrangian constraint `γ^{[1]}` for `twoParticleLagrangian` (Eq. (136)). -/
noncomputable def twoParticleConstraint (u : (E × E) × (E × E)) : ℝ :=
  ⟪radialUnit u.1.2, angularProj u.1.1 u.2.1⟫_ℝ / ‖u.1.1‖ +
    ⟪radialUnit u.1.1, angularProj u.1.2 u.2.2⟫_ℝ / ‖u.1.2‖
theorem twoParticleConstraint_def (u : (E × E) × (E × E)) :
    twoParticleConstraint u = ⟪radialUnit u.1.2, angularProj u.1.1 u.2.1⟫_ℝ / ‖u.1.1‖ +
      ⟪radialUnit u.1.1, angularProj u.1.2 u.2.2⟫_ℝ / ‖u.1.2‖ := by rfl
@[simp, grind =] theorem twoParticleConstraint_apply (q₁ q₂ v₁ v₂ : E) :
    twoParticleConstraint ((q₁, q₂), (v₁, v₂)) = ⟪radialUnit q₂, angularProj q₁ v₁⟫_ℝ / ‖q₁‖ +
      ⟪radialUnit q₁, angularProj q₂ v₂⟫_ℝ / ‖q₂‖ := by rfl

theorem contDiffOn_twoParticleConstraint :
    ContDiffOn ℝ ∞ (twoParticleConstraint (E := E)) twoParticleDomain := by
  rw [show twoParticleConstraint (E := E) = fun u ↦
      ⟪radialUnit u.1.2, angularProj u.1.1 u.2.1⟫_ℝ / ‖u.1.1‖ +
        ⟪radialUnit u.1.1, angularProj u.1.2 u.2.2⟫_ℝ / ‖u.1.2‖ from
    funext twoParticleConstraint_def]
  exact (((cd_r2 (E := E)).inner ℝ (cd_pi1.clm_apply cd_v1)).div cd_n1
      fun _ hu ↦ norm_ne_zero_iff.mpr hu.1).add
    ((cd_r1.inner ℝ (cd_pi2.clm_apply cd_v2)).div cd_n2
      fun _ hu ↦ norm_ne_zero_iff.mpr hu.2)

/-- Exact evaluation of `solvfForceForm (twoParticleLagrangian m lam)` on `twoParticleDomain`. -/
theorem solvfForceForm_twoParticleLagrangian_apply (m lam : ℝ) {u : (E × E) × (E × E)}
    (hu : u ∈ twoParticleDomain) (δq₁ δq₂ : E) :
    solvfForceForm (twoParticleLagrangian m lam) u (δq₁, δq₂) =
      -((2 : ℝ) * m * ⟪radialUnit u.1.1, u.2.1⟫_ℝ / ‖u.1.1‖ ^ 3) *
          ⟪angularProj u.1.1 u.2.1, δq₁⟫_ℝ -
        ((2 : ℝ) * m * ⟪radialUnit u.1.2, u.2.2⟫_ℝ / ‖u.1.2‖ ^ 3) *
          ⟪angularProj u.1.2 u.2.2, δq₂⟫_ℝ -
        (lam / (‖u.1.1‖ * ‖u.1.2‖)) *
          ((⟪δq₁, angularProj u.1.2 u.2.2⟫_ℝ - ⟪u.2.1, angularProj u.1.2 δq₂⟫_ℝ) +
            (⟪angularProj u.1.1 δq₁, u.2.2⟫_ℝ - ⟪angularProj u.1.1 u.2.1, δq₂⟫_ℝ) -
            (⟪angularProj u.1.1 δq₁, angularProj u.1.2 u.2.2⟫_ℝ -
              ⟪angularProj u.1.1 u.2.1, angularProj u.1.2 δq₂⟫_ℝ)) -
        (lam / ‖u.1.1‖ ^ 2) *
          (⟪radialUnit u.1.1, δq₁⟫_ℝ * ⟪radialUnit u.1.2, angularProj u.1.1 u.2.1⟫_ℝ -
            ⟪radialUnit u.1.1, u.2.1⟫_ℝ * ⟪radialUnit u.1.2, angularProj u.1.1 δq₁⟫_ℝ) +
        (lam / ‖u.1.2‖ ^ 2) *
          (⟪radialUnit u.1.2, δq₂⟫_ℝ * ⟪radialUnit u.1.1, angularProj u.1.2 u.2.2⟫_ℝ -
            ⟪radialUnit u.1.2, u.2.2⟫_ℝ * ⟪radialUnit u.1.1, angularProj u.1.2 δq₂⟫_ℝ) := by
  have hdE_eq : (fun q : E × E ↦ lagrangianLinearEnergy (twoParticleLagrangian m lam) (q, u.2)) =
      fun q : E × E ↦ (1 / 2 : ℝ) * m * (⟪u.2.1, angularProj q.1 u.2.1⟫_ℝ / ‖q.1‖ ^ 2 +
        ⟪u.2.2, angularProj q.2 u.2.2⟫_ℝ / ‖q.2‖ ^ 2) :=
    funext fun q ↦ lagrangianLinearEnergy_twoParticleLagrangian m lam (q, u.2)
  have hdE := hdE_eq ▸ (((hasFDerivAt_conformalKinetic hu.1 u.2.1).comp u.1
    (hasFDerivAt_fst (𝕜 := ℝ))).add ((hasFDerivAt_conformalKinetic hu.2 u.2.2).comp u.1
      (hasFDerivAt_snd (𝕜 := ℝ)))).const_mul ((1 / 2 : ℝ) * m)
  rw [solvfForceForm_apply, hdE.fderiv, lagrangianForceBilin_twoParticleLagrangian_apply m lam hu]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, coe_fst', coe_snd',
    innerSL_apply_apply, smul_eq_mul]
  rw [← inner_angularProj_left u.1.1 u.2.1 δq₁, ← inner_angularProj_left u.1.2 u.2.2 δq₂]
  ring

theorem solvfForceForm_twoParticleLagrangian_horizNull₁ (m lam : ℝ) {u : (E × E) × (E × E)}
    (hu : u ∈ twoParticleDomain) :
    solvfForceForm (twoParticleLagrangian m lam) u (twoParticleHorizNull₁ u).1 =
      -lam * twoParticleConstraint u / ‖u.1.1‖ := by
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu.1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hu.2
  rw [twoParticleHorizNull₁_def, solvfForceForm_twoParticleLagrangian_apply m lam hu,
    twoParticleConstraint_def]
  simp only [angularProj_radialUnit, inner_zero_right, inner_zero_left, map_zero,
    inner_radialUnit_self hu.1, inner_angularProj_radialUnit]; field_simp [hnq₁, hnq₂]; ring

theorem solvfForceForm_twoParticleLagrangian_horizNull₂ (m lam : ℝ) {u : (E × E) × (E × E)}
    (hu : u ∈ twoParticleDomain) :
    solvfForceForm (twoParticleLagrangian m lam) u (twoParticleHorizNull₂ u).1 =
      lam * twoParticleConstraint u / ‖u.1.2‖ := by
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu.1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hu.2
  rw [twoParticleHorizNull₂_def, solvfForceForm_twoParticleLagrangian_apply m lam hu,
    twoParticleConstraint_def]
  simp only [angularProj_radialUnit, inner_zero_right, inner_zero_left, map_zero,
    inner_radialUnit_self hu.2, inner_angularProj_radialUnit,
    real_inner_comm (angularProj u.1.1 u.2.1) (radialUnit u.1.2)]
  field_simp [hnq₁, hnq₂]; ring

theorem mem_firstOrderConstraintSet_twoParticleLagrangian_iff {m lam : ℝ} (hm : m ≠ 0)
    (hlam : lam ≠ 0) {u : (E × E) × (E × E)} :
    u ∈ firstOrderConstraintSet (twoParticleLagrangian m lam) twoParticleDomain ↔
      u ∈ twoParticleDomain ∧ twoParticleConstraint u = 0 := by
  rw [mem_firstOrderConstraintSet_iff]
  refine and_congr_right fun hu ↦ ⟨fun h ↦ ?_, fun h c hc ↦ ?_⟩
  · have h1 := h (twoParticleHorizNull₁ u).1 ((mem_hessianKer_twoParticleLagrangian_iff hm hu).mpr
      ⟨⟨1, by simp [twoParticleHorizNull₁_def]⟩, ⟨0, by simp [twoParticleHorizNull₁_def]⟩⟩)
    rw [solvfForceForm_twoParticleLagrangian_horizNull₁ m lam hu, div_eq_zero_iff,
      mul_eq_zero] at h1
    rcases h1 with (h0 | h0) | h0
    · exact absurd (neg_eq_zero.mp h0) hlam
    · exact h0
    · exact absurd h0 (norm_ne_zero_iff.mpr hu.1)
  · rcases (mem_hessianKer_twoParticleLagrangian_iff hm hu).mp hc with ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    have hc_eq : c = c₁ • (twoParticleHorizNull₁ u).1 + c₂ • (twoParticleHorizNull₂ u).1 := by
      ext <;> simp [twoParticleHorizNull₁_def, twoParticleHorizNull₂_def, hc₁, hc₂]
    rw [hc_eq, map_add, map_smul, map_smul,
      solvfForceForm_twoParticleLagrangian_horizNull₁ m lam hu,
      solvfForceForm_twoParticleLagrangian_horizNull₂ m lam hu, h]; simp

theorem isVertNullInvariantFunOn_twoParticleConstraint {m lam : ℝ} (hm : m ≠ 0) :
    IsVertNullInvariantFunOn (twoParticleLagrangian (E := E) m lam) twoParticleDomain
      twoParticleConstraint := by
  refine isVertNullInvariantFunOn_iff.mpr ⟨isOpen_twoParticleDomain,
    contDiffOn_twoParticleConstraint.differentiableOn (by simp), fun u hu G hG ↦ ?_⟩
  rcases mem_vertNullSubspace_iff.mp hG with ⟨hG1, hG2⟩
  rcases (mem_hessianKer_twoParticleLagrangian_iff hm hu).mp hG2 with ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
  have hconst : (fun t : ℝ ↦ twoParticleConstraint (u + t • G)) =
      fun _ ↦ twoParticleConstraint u := funext fun t ↦ by
    have hq₁ : (u + t • G).1.1 = u.1.1 := by simp [hG1]
    have hq₂ : (u + t • G).1.2 = u.1.2 := by simp [hG1]
    rw [twoParticleConstraint_def, hq₁, hq₂]; simp [twoParticleConstraint_def, hc₁, hc₂]
  have hγd := ((contDiffOn_twoParticleConstraint.contDiffAt
    (isOpen_twoParticleDomain.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hγd' : HasFDerivAt (twoParticleConstraint (E := E))
      (fderiv ℝ (twoParticleConstraint (E := E)) u) (u + (0 : ℝ) • G) := by
    simpa using hγd
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • G) G 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const G).const_add u
  have hd : HasDerivAt (fun t : ℝ ↦ twoParticleConstraint (u + t • G))
      (fderiv ℝ (twoParticleConstraint (E := E)) u G) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := twoParticleConstraint (E := E)) 0 hγd' hline
  rw [hconst] at hd; exact hd.unique (hasDerivAt_const 0 (twoParticleConstraint u))

/-- Repaired second-order Lagrangian vector field `X_L` (Eq. (138), Note V.B.1). -/
noncomputable def twoParticleSolvf (m lam : ℝ) (u : (E × E) × (E × E)) : (E × E) × (E × E) :=
  ((u.2.1, u.2.2),
    ((2 * ⟪radialUnit u.1.1, u.2.1⟫_ℝ / ‖u.1.1‖) • u.2.1 +
        (lam / m) •
          ((‖u.1.1‖ / ‖u.1.2‖) • u.2.2 - ⟪radialUnit u.1.1, u.2.1⟫_ℝ • radialUnit u.1.2),
      (2 * ⟪radialUnit u.1.2, u.2.2⟫_ℝ / ‖u.1.2‖) • u.2.2 -
        (lam / m) •
          ((‖u.1.2‖ / ‖u.1.1‖) • u.2.1 - ⟪radialUnit u.1.2, u.2.2⟫_ℝ • radialUnit u.1.1)))
theorem twoParticleSolvf_def (m lam : ℝ) (u : (E × E) × (E × E)) :
    twoParticleSolvf m lam u = ((u.2.1, u.2.2),
      ((2 * ⟪radialUnit u.1.1, u.2.1⟫_ℝ / ‖u.1.1‖) • u.2.1 +
          (lam / m) • ((‖u.1.1‖ / ‖u.1.2‖) • u.2.2 -
            ⟪radialUnit u.1.1, u.2.1⟫_ℝ • radialUnit u.1.2),
        (2 * ⟪radialUnit u.1.2, u.2.2⟫_ℝ / ‖u.1.2‖) • u.2.2 -
          (lam / m) • ((‖u.1.2‖ / ‖u.1.1‖) • u.2.1 -
            ⟪radialUnit u.1.2, u.2.2⟫_ℝ • radialUnit u.1.1))) := by rfl
@[simp, grind =] theorem twoParticleSolvf_apply (m lam : ℝ) (q₁ q₂ v₁ v₂ : E) :
    twoParticleSolvf m lam ((q₁, q₂), (v₁, v₂)) = ((v₁, v₂),
      ((2 * ⟪radialUnit q₁, v₁⟫_ℝ / ‖q₁‖) • v₁ +
          (lam / m) • ((‖q₁‖ / ‖q₂‖) • v₂ - ⟪radialUnit q₁, v₁⟫_ℝ • radialUnit q₂),
        (2 * ⟪radialUnit q₂, v₂⟫_ℝ / ‖q₂‖) • v₂ -
          (lam / m) • ((‖q₂‖ / ‖q₁‖) • v₁ - ⟪radialUnit q₂, v₂⟫_ℝ • radialUnit q₁))) := by rfl

theorem contDiffOn_twoParticleSolvf (m lam : ℝ) :
    ContDiffOn ℝ ∞ (twoParticleSolvf (E := E) m lam) twoParticleDomain := by
  have hr₁v₁ := (cd_r1 (E := E)).inner ℝ cd_v1
  have hr₂v₂ := (cd_r2 (E := E)).inner ℝ cd_v2
  have hs₁ := ((((contDiffOn_const (c := (2 : ℝ))).mul hr₁v₁).div cd_n1
      fun _ hu ↦ norm_ne_zero_iff.mpr hu.1).smul cd_v1).add
    ((contDiffOn_const (c := lam / m)).smul (((cd_n1.div cd_n2
      fun _ hu ↦ norm_ne_zero_iff.mpr hu.2).smul cd_v2).sub (hr₁v₁.smul cd_r2)))
  have hs₂ := ((((contDiffOn_const (c := (2 : ℝ))).mul hr₂v₂).div cd_n2
      fun _ hu ↦ norm_ne_zero_iff.mpr hu.2).smul cd_v2).sub
    ((contDiffOn_const (c := lam / m)).smul (((cd_n2.div cd_n1
      fun _ hu ↦ norm_ne_zero_iff.mpr hu.1).smul cd_v1).sub (hr₂v₂.smul cd_r1)))
  rw [show twoParticleSolvf (E := E) m lam = fun u ↦ ((u.2.1, u.2.2),
      ((2 * ⟪radialUnit u.1.1, u.2.1⟫_ℝ / ‖u.1.1‖) • u.2.1 +
          (lam / m) • ((‖u.1.1‖ / ‖u.1.2‖) • u.2.2 -
            ⟪radialUnit u.1.1, u.2.1⟫_ℝ • radialUnit u.1.2),
        (2 * ⟪radialUnit u.1.2, u.2.2⟫_ℝ / ‖u.1.2‖) • u.2.2 -
          (lam / m) • ((‖u.1.2‖ / ‖u.1.1‖) • u.2.1 -
            ⟪radialUnit u.1.2, u.2.2⟫_ℝ • radialUnit u.1.1))) from
    funext (twoParticleSolvf_def m lam)]
  exact (cd_v1.prodMk cd_v2).prodMk (hs₁.prodMk hs₂)

theorem isSecondOrderVectorFieldOn_twoParticleSolvf (m lam : ℝ) :
    IsSecondOrderVectorFieldOn (twoParticleDomain (E := E)) (twoParticleSolvf m lam) :=
  isSecondOrderVectorFieldOn_iff.mpr fun _ _ ↦ rfl

theorem constraintOneForm_twoParticleSolvf {m lam : ℝ} (hm : m ≠ 0) {u : (E × E) × (E × E)}
    (hu : u ∈ twoParticleDomain) :
    constraintOneForm (twoParticleLagrangian m lam) (twoParticleSolvf m lam) u =
      (-lam * twoParticleConstraint u) •
        (horizOneForm (pairInnerDual (‖u.1.1‖⁻¹ • radialUnit u.1.1) 0) -
          horizOneForm (pairInnerDual 0 (‖u.1.2‖⁻¹ • radialUnit u.1.2))) := by
  have hL2 := contDiffAt_twoParticleLagrangian_two m lam hu
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu.1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hu.2
  ext v
  have hv : v = ![((v 0).1, (v 0).2)] := funext fun i ↦ by fin_cases i; simp
  change constraintOneForm (twoParticleLagrangian m lam) (twoParticleSolvf m lam) u v =
    ((-lam * twoParticleConstraint u) •
      (horizOneForm (pairInnerDual (‖u.1.1‖⁻¹ • radialUnit u.1.1) 0) -
        horizOneForm (pairInnerDual 0 (‖u.1.2‖⁻¹ • radialUnit u.1.2)))) v
  rw [hv, constraintOneForm_apply_of_snd_eq hL2 rfl,
    show (v 0).1 = ((v 0).1.1, (v 0).1.2) from rfl]
  simp only [omegaMqFlat_apply, lagrangianHessian_twoParticleLagrangian_apply,
    twoParticleSolvf_def, solvfForceForm_twoParticleLagrangian_apply m lam hu,
    twoParticleConstraint_def, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply, horizOneForm_apply, Matrix.cons_val_zero, smul_eq_mul,
    map_add, map_sub, map_smul, inner_add_left, inner_sub_left, real_inner_smul_left]
  rw [inner_angularProj_angularProj_left u.1.1 u.1.2 (v 0).1.1 u.2.2,
    inner_angularProj_angularProj_right u.1.1 u.1.2 u.2.1 (v 0).1.2,
    inner_angularProj_left u.1.1 (radialUnit u.1.2) (v 0).1.1,
    inner_angularProj_left u.1.2 (radialUnit u.1.1) (v 0).1.2,
    inner_angularProj_left u.1.1 u.2.2 (v 0).1.1,
    inner_angularProj_left u.1.2 u.2.1 (v 0).1.2,
    inner_angularProj_left u.1.1 u.2.1 (v 0).1.1,
    inner_angularProj_left u.1.2 u.2.2 (v 0).1.2,
    real_inner_comm u.2.2 (angularProj u.1.1 (v 0).1.1)]
  simp only [pairInnerDual_apply, inner_zero_left, real_inner_smul_left, add_zero, zero_add]
  field_simp [hm, hnq₁, hnq₂]; ring

theorem isEnergySolutionOn_twoParticleSolvf {m lam : ℝ} (hm : m ≠ 0) :
    IsEnergySolutionOn (twoParticleLagrangian (E := E) m lam) twoParticleDomain
      (twoParticleSolvf m lam) := isEnergySolutionOn_iff.mpr fun u hu ↦ by
  rw [constraintOneForm_twoParticleSolvf hm (mem_firstOrderConstraintSet_iff.mp hu).1]
  by_cases hlam : lam = 0
  · simp [hlam]
  · simp [(mem_firstOrderConstraintSet_twoParticleLagrangian_iff hm hlam).mp hu |>.2]

theorem not_isVertNullNormalizerOn_twoParticleSolvf [Nontrivial E] (m lam : ℝ) :
    ¬ IsVertNullNormalizerOn (twoParticleLagrangian (E := E) m lam) twoParticleDomain
        (twoParticleSolvf m lam) := by
  intro hnorm; obtain ⟨e, he⟩ := exists_ne (0 : E)
  let u : (E × E) × (E × E) := ((e, e), (0, 0))
  have hu : u ∈ (twoParticleDomain : Set ((E × E) × (E × E))) := ⟨he, he⟩
  have h1 := (mem_vertNullSubspace_iff.mp ((isVertNullNormalizerOn_iff.mp hnorm).2.2
    twoParticleVertNull₁ (contDiffOn_twoParticleVertNull₁.differentiableOn (by simp))
    (isVertNullSectionOn_twoParticleVertNull₁ m lam) u hu)).1
  have hX1 : fderiv ℝ (fun x : (E × E) × (E × E) ↦ (twoParticleSolvf m lam x).1) u =
      ContinuousLinearMap.snd ℝ (E × E) (E × E) :=
    (hasFDerivAt_snd (𝕜 := ℝ)).fderiv
  have hV1d : DifferentiableAt ℝ (twoParticleVertNull₁ (E := E)) u :=
    (contDiffOn_twoParticleVertNull₁.contDiffAt
      (isOpen_twoParticleDomain.mem_nhds hu)).differentiableAt (by simp)
  have hXd : DifferentiableAt ℝ (twoParticleSolvf (E := E) m lam) u :=
    ((contDiffOn_twoParticleSolvf m lam).contDiffAt
      (isOpen_twoParticleDomain.mem_nhds hu)).differentiableAt (by simp)
  rw [VectorField.lieBracket_swap, Prod.fst_neg, neg_eq_zero,
    fst_lieBracket_of_vert (E := E × E) isOpen_twoParticleDomain hu hV1d hXd (fun _ _ ↦ rfl), hX1]
    at h1
  exact radialUnit_ne_zero he (congr_arg Prod.fst h1)

/-- Literal `(v₁, v₁)` horizontal typo from Eq. (138) (line 2738, Note V.B.1). -/
noncomputable def twoParticleSolvfTypo (m lam : ℝ) (u : (E × E) × (E × E)) : (E × E) × (E × E) :=
  ((u.2.1, u.2.1), (twoParticleSolvf m lam u).2)
theorem twoParticleSolvfTypo_def (m lam : ℝ) (u : (E × E) × (E × E)) :
    twoParticleSolvfTypo m lam u = ((u.2.1, u.2.1), (twoParticleSolvf m lam u).2) := by rfl
@[simp, grind =] theorem twoParticleSolvfTypo_apply (m lam : ℝ) (q₁ q₂ v₁ v₂ : E) :
    twoParticleSolvfTypo m lam ((q₁, q₂), (v₁, v₂)) =
      ((v₁, v₁), (twoParticleSolvf m lam ((q₁, q₂), (v₁, v₂))).2) := by rfl

private theorem constraintOneForm_sub_solvf_vert {m lam : ℝ} (hm : m ≠ 0)
    {u : (E × E) × (E × E)} (hu : u ∈ firstOrderConstraintSet (twoParticleLagrangian m lam)
      twoParticleDomain) {X : (E × E) × (E × E) → (E × E) × (E × E)}
    {v : E × E} (hdiff : X u - twoParticleSolvf m lam u = (v, 0)) :
    ∀ w : E × E, constraintOneForm (twoParticleLagrangian m lam) X u ![((0 : E × E), w)] =
      -(m / ‖u.1.1‖ ^ 2 * ⟪angularProj u.1.1 v.1, w.1⟫_ℝ +
        m / ‖u.1.2‖ ^ 2 * ⟪angularProj u.1.2 v.2, w.2⟫_ℝ) := fun w ↦ by
  have hu1 := (mem_firstOrderConstraintSet_iff.mp hu).1
  have hL2 := contDiffAt_twoParticleLagrangian_two m lam hu1
  have hβ0 := isEnergySolutionOn_iff.mp (isEnergySolutionOn_twoParticleSolvf (lam := lam) hm) u hu
  have hsub : constraintOneForm (twoParticleLagrangian m lam) X u ![((0 : E × E), w)] =
      constraintOneForm (twoParticleLagrangian m lam) (twoParticleSolvf m lam) u
        ![((0 : E × E), w)] - omegaLFlat (twoParticleLagrangian m lam) u
          (X u - twoParticleSolvf m lam u) ((0 : E × E), w) := by
    simp only [constraintOneForm_apply, Matrix.cons_val_zero]
    rw [map_sub, sub_apply, omegaLFlat_apply, omegaLFlat_apply]; ring
  rw [hsub, hβ0, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, zero_sub, hdiff,
    omegaLFlat_apply, lagrangianOmega_apply hL2]
  simp only [map_zero, zero_add, sub_zero]
  rw [show (v : E × E) = (v.1, v.2) from rfl, show (w : E × E) = (w.1, w.2) from rfl,
    lagrangianHessian_twoParticleLagrangian_apply,
    inner_angularProj_left u.1.1 w.1 v.1, real_inner_comm (angularProj u.1.1 v.1) w.1,
    inner_angularProj_left u.1.2 w.2 v.2, real_inner_comm (angularProj u.1.2 v.2) w.2]

/-- **Erratum V.B.1** (part 1): `twoParticleSolvfTypo` fails `IsSecondOrderVectorFieldOn`. -/
theorem twoParticleSolvfTypo_not_solvf (m lam : ℝ) {u : (E × E) × (E × E)}
    (hu : u ∈ (twoParticleDomain : Set ((E × E) × (E × E)))) (hne : u.2.1 ≠ u.2.2) :
    ¬ IsSecondOrderVectorFieldOn (twoParticleDomain (E := E)) (twoParticleSolvfTypo m lam) :=
  fun h ↦ hne (congr_arg Prod.snd (isSecondOrderVectorFieldOn_iff.mp h u hu))

/-- **Erratum V.B.1** (part 2): `twoParticleSolvfTypo` fails `IsEnergySolutionOn`
on `P_L^{[1]}`. -/
theorem twoParticleSolvfTypo_not_energySolution {m lam : ℝ} (hm : m ≠ 0) {u : (E × E) × (E × E)}
    (hu : u ∈ firstOrderConstraintSet (twoParticleLagrangian m lam) twoParticleDomain)
    (hang : angularProj u.1.2 (u.2.1 - u.2.2) ≠ 0) :
    constraintOneForm (twoParticleLagrangian m lam) (twoParticleSolvfTypo m lam) u ≠ 0 ∧
      ¬ IsEnergySolutionOn (twoParticleLagrangian m lam) (twoParticleDomain (E := E))
        (twoParticleSolvfTypo m lam) := by
  have hval := constraintOneForm_sub_solvf_vert hm hu
    (X := twoParticleSolvfTypo m lam) (v := (0, u.2.1 - u.2.2))
    (by ext <;> simp [twoParticleSolvfTypo_def, twoParticleSolvf_def])
    (0, angularProj u.1.2 (u.2.1 - u.2.2))
  simp only [map_zero, inner_zero_left, mul_zero, zero_add] at hval
  have hne : -(m / ‖u.1.2‖ ^ 2 *
      ⟪angularProj u.1.2 (u.2.1 - u.2.2), angularProj u.1.2 (u.2.1 - u.2.2)⟫_ℝ) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact neg_ne_zero.mpr (mul_ne_zero (div_ne_zero hm (pow_ne_zero 2
      (norm_ne_zero_iff.mpr (mem_firstOrderConstraintSet_iff.mp hu).1.2)))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hang)))
  exact ⟨fun h ↦ hne (by rw [h] at hval; change (0 : ℝ) = _ at hval; exact hval.symm),
    fun hsol ↦ hne (by
      rw [isEnergySolutionOn_iff.mp hsol u hu] at hval
      change (0 : ℝ) = _ at hval; exact hval.symm)⟩

/-- **Erratum V.B.1** (literal `((2 • v₁, 0), X_L.2)`): fails SOLVF and `IsEnergySolutionOn`. -/
theorem twoParticleSolvf_literal_q1_typo_refuted {m lam : ℝ} (hm : m ≠ 0) {u : (E × E) × (E × E)}
    (hu : u ∈ firstOrderConstraintSet (twoParticleLagrangian m lam) twoParticleDomain)
    (hang₁ : angularProj u.1.1 u.2.1 ≠ 0) :
    let X_lit : (E × E) × (E × E) → (E × E) × (E × E) :=
      fun x ↦ (((2 : ℝ) • x.2.1, 0), (twoParticleSolvf m lam x).2)
    ¬ IsSecondOrderVectorFieldOn (twoParticleDomain (E := E)) X_lit ∧
      constraintOneForm (twoParticleLagrangian m lam) X_lit u ≠ 0 ∧
      ¬ IsEnergySolutionOn (twoParticleLagrangian m lam) (twoParticleDomain (E := E)) X_lit := by
  intro X_lit
  have hval := constraintOneForm_sub_solvf_vert hm hu (X := X_lit) (v := (u.2.1, -u.2.2))
    (by ext <;> simp [X_lit, twoParticleSolvf_def, two_smul]) (angularProj u.1.1 u.2.1, 0)
  simp only [inner_zero_right, mul_zero, add_zero] at hval
  have hne : -(m / ‖u.1.1‖ ^ 2 * ⟪angularProj u.1.1 u.2.1, angularProj u.1.1 u.2.1⟫_ℝ) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact neg_ne_zero.mpr (mul_ne_zero (div_ne_zero hm (pow_ne_zero 2
      (norm_ne_zero_iff.mpr (mem_firstOrderConstraintSet_iff.mp hu).1.1)))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hang₁)))
  refine ⟨fun h ↦ hang₁ ?_,
    fun h ↦ hne (by rw [h] at hval; change (0 : ℝ) = _ at hval; exact hval.symm),
    fun hsol ↦ hne (by
      rw [isEnergySolutionOn_iff.mp hsol u hu] at hval
      change (0 : ℝ) = _ at hval; exact hval.symm)⟩
  have hv1 : u.2.1 = 0 := by
    simpa [X_lit, two_smul] using congr_arg Prod.fst
      (isSecondOrderVectorFieldOn_iff.mp h u (mem_firstOrderConstraintSet_iff.mp hu).1)
  simp [hv1]

/-- Lifted Euler–Lagrange energy solution `X̄_L` (Eq. (139)). -/
noncomputable def twoParticleSolvfBar (m lam : ℝ) (u : (E × E) × (E × E)) : (E × E) × (E × E) :=
  ((angularProj u.1.1 u.2.1, angularProj u.1.2 u.2.2),
    ((⟪radialUnit u.1.1, u.2.1⟫_ℝ / ‖u.1.1‖) • angularProj u.1.1 u.2.1 +
        ((lam / m) * (‖u.1.1‖ / ‖u.1.2‖)) • angularProj u.1.1 (angularProj u.1.2 u.2.2),
      (⟪radialUnit u.1.2, u.2.2⟫_ℝ / ‖u.1.2‖) • angularProj u.1.2 u.2.2 -
        ((lam / m) * (‖u.1.2‖ / ‖u.1.1‖)) • angularProj u.1.2 (angularProj u.1.1 u.2.1)))
theorem twoParticleSolvfBar_def (m lam : ℝ) (u : (E × E) × (E × E)) :
    twoParticleSolvfBar m lam u = ((angularProj u.1.1 u.2.1, angularProj u.1.2 u.2.2),
      ((⟪radialUnit u.1.1, u.2.1⟫_ℝ / ‖u.1.1‖) • angularProj u.1.1 u.2.1 +
          ((lam / m) * (‖u.1.1‖ / ‖u.1.2‖)) • angularProj u.1.1 (angularProj u.1.2 u.2.2),
        (⟪radialUnit u.1.2, u.2.2⟫_ℝ / ‖u.1.2‖) • angularProj u.1.2 u.2.2 -
          ((lam / m) * (‖u.1.2‖ / ‖u.1.1‖)) • angularProj u.1.2 (angularProj u.1.1 u.2.1))) :=
  by rfl
@[simp, grind =] theorem twoParticleSolvfBar_apply (m lam : ℝ) (q₁ q₂ v₁ v₂ : E) :
    twoParticleSolvfBar m lam ((q₁, q₂), (v₁, v₂)) = ((angularProj q₁ v₁, angularProj q₂ v₂),
      ((⟪radialUnit q₁, v₁⟫_ℝ / ‖q₁‖) • angularProj q₁ v₁ +
          ((lam / m) * (‖q₁‖ / ‖q₂‖)) • angularProj q₁ (angularProj q₂ v₂),
        (⟪radialUnit q₂, v₂⟫_ℝ / ‖q₂‖) • angularProj q₂ v₂ -
          ((lam / m) * (‖q₂‖ / ‖q₁‖)) • angularProj q₂ (angularProj q₁ v₁))) := by rfl

theorem contDiffOn_twoParticleSolvfBar (m lam : ℝ) :
    ContDiffOn ℝ ∞ (twoParticleSolvfBar (E := E) m lam) twoParticleDomain := by
  have hp₁v₁ := (cd_pi1 (E := E)).clm_apply cd_v1
  have hp₂v₂ := (cd_pi2 (E := E)).clm_apply cd_v2
  have hs₁ := ((((cd_r1 (E := E)).inner ℝ cd_v1).div cd_n1
      fun _ hu ↦ norm_ne_zero_iff.mpr hu.1).smul hp₁v₁).add
    (((contDiffOn_const (c := lam / m)).mul (cd_n1.div cd_n2
      fun _ hu ↦ norm_ne_zero_iff.mpr hu.2)).smul (cd_pi1.clm_apply hp₂v₂))
  have hs₂ := ((((cd_r2 (E := E)).inner ℝ cd_v2).div cd_n2
      fun _ hu ↦ norm_ne_zero_iff.mpr hu.2).smul hp₂v₂).sub
    (((contDiffOn_const (c := lam / m)).mul (cd_n2.div cd_n1
      fun _ hu ↦ norm_ne_zero_iff.mpr hu.1)).smul (cd_pi2.clm_apply hp₁v₁))
  rw [show twoParticleSolvfBar (E := E) m lam = fun u ↦
      ((angularProj u.1.1 u.2.1, angularProj u.1.2 u.2.2),
        ((⟪radialUnit u.1.1, u.2.1⟫_ℝ / ‖u.1.1‖) • angularProj u.1.1 u.2.1 +
            ((lam / m) * (‖u.1.1‖ / ‖u.1.2‖)) • angularProj u.1.1 (angularProj u.1.2 u.2.2),
          (⟪radialUnit u.1.2, u.2.2⟫_ℝ / ‖u.1.2‖) • angularProj u.1.2 u.2.2 -
            ((lam / m) * (‖u.1.2‖ / ‖u.1.1‖)) • angularProj u.1.2 (angularProj u.1.1 u.2.1)))
    from funext (twoParticleSolvfBar_def m lam)]
  exact (hp₁v₁.prodMk hp₂v₂).prodMk (hs₁.prodMk hs₂)

theorem twoParticleSolvfBar_sub_twoParticleSolvf_mem_omegaLKer {m lam : ℝ} (hm : m ≠ 0)
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) :
    twoParticleSolvfBar m lam u - twoParticleSolvf m lam u ∈
      omegaLKer (twoParticleLagrangian m lam) u := by
  let c₁ := ⟪radialUnit u.1.1, u.2.1⟫_ℝ; let c₂ := ⟪radialUnit u.1.2, u.2.2⟫_ℝ
  let K := c₁ • twoParticleSymmSection₁ m lam u + c₂ • twoParticleSymmSection₂ m lam u
  let G := (twoParticleSolvfBar m lam u - twoParticleSolvf m lam u) + K
  have hL2 := contDiffAt_twoParticleLagrangian_two m lam hu
  have hG1 : G.1 = 0 := by
    ext <;> simp [G, K, twoParticleSolvfBar_def, twoParticleSolvf_def,
      twoParticleSymmSection₁_def, twoParticleSymmSection₂_def, c₁, c₂, angularProj_apply]
  have hu22 : angularProj u.1.1 u.2.2 = angularProj u.1.1 (angularProj u.1.2 u.2.2) +
      ⟪radialUnit u.1.2, u.2.2⟫_ℝ • angularProj u.1.1 (radialUnit u.1.2) := by
    nth_rw 1 [show u.2.2 =
        angularProj u.1.2 u.2.2 + ⟪radialUnit u.1.2, u.2.2⟫_ℝ • radialUnit u.1.2 from by
      simp [angularProj_apply]]
    rw [map_add, map_smul]
  have hp1 : angularProj u.1.1 G.2.1 = 0 := by
    simp only [G, K, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Prod.fst_sub,
      Prod.snd_sub, twoParticleSolvfBar_def, twoParticleSolvf_def, twoParticleSymmSection₁_def,
      twoParticleSymmSection₂_def, map_add, map_sub, map_smul, angularProj_angularProj, hu22,
      div_eq_mul_inv, c₁, c₂]
    module
  have hu21 : angularProj u.1.2 u.2.1 = angularProj u.1.2 (angularProj u.1.1 u.2.1) +
      ⟪radialUnit u.1.1, u.2.1⟫_ℝ • angularProj u.1.2 (radialUnit u.1.1) := by
    nth_rw 1 [show u.2.1 =
        angularProj u.1.1 u.2.1 + ⟪radialUnit u.1.1, u.2.1⟫_ℝ • radialUnit u.1.1 from by
      simp [angularProj_apply]]
    rw [map_add, map_smul]
  have hp2 : angularProj u.1.2 G.2.2 = 0 := by
    simp only [G, K, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, twoParticleSolvfBar_def,
      twoParticleSolvf_def, twoParticleSymmSection₁_def, twoParticleSymmSection₂_def, map_add,
      map_sub, map_smul, angularProj_angularProj, hu21, div_eq_mul_inv, c₁, c₂]
    module
  have hG_mem : G ∈ vertNullSubspace (twoParticleLagrangian m lam) u :=
    mem_vertNullSubspace_iff.mpr ⟨hG1, (mem_hessianKer_twoParticleLagrangian_iff hm hu).mpr
      ⟨(angularProj_eq_zero_iff u.1.1 G.2.1).mp hp1,
       (angularProj_eq_zero_iff u.1.2 G.2.2).mp hp2⟩⟩
  have hK : K ∈ omegaLKer (twoParticleLagrangian m lam) u :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_omegaLKer_twoParticleSymmSection₁ hm hu))
      (Submodule.smul_mem _ _ (mem_omegaLKer_twoParticleSymmSection₂ hm hu))
  simpa [G] using Submodule.sub_mem _ (vertNullSubspace_le_omegaLKer hL2 hG_mem) hK

theorem constraintOneForm_twoParticleSolvfBar {m lam : ℝ} (hm : m ≠ 0) {u : (E × E) × (E × E)}
    (hu : u ∈ twoParticleDomain) :
    constraintOneForm (twoParticleLagrangian m lam) (twoParticleSolvfBar m lam) u =
      (-lam * twoParticleConstraint u) •
        (horizOneForm (pairInnerDual (‖u.1.1‖⁻¹ • radialUnit u.1.1) 0) -
          horizOneForm (pairInnerDual 0 (‖u.1.2‖⁻¹ • radialUnit u.1.2))) := by
  have hadd : twoParticleSolvfBar (E := E) m lam = twoParticleSolvf m lam +
      (fun x ↦ twoParticleSolvfBar m lam x - twoParticleSolvf m lam x) := by ext <;> simp
  rw [hadd, constraintOneForm_add_omegaLKer
    (twoParticleSolvfBar_sub_twoParticleSolvf_mem_omegaLKer hm hu)]
  exact constraintOneForm_twoParticleSolvf hm hu

theorem isEnergySolutionOn_twoParticleSolvfBar {m lam : ℝ} (hm : m ≠ 0) :
    IsEnergySolutionOn (twoParticleLagrangian (E := E) m lam) twoParticleDomain
      (twoParticleSolvfBar m lam) := isEnergySolutionOn_iff.mpr fun u hu ↦ by
  rw [constraintOneForm_twoParticleSolvfBar hm (mem_firstOrderConstraintSet_iff.mp hu).1]
  by_cases hlam : lam = 0
  · simp [hlam]
  · simp [(mem_firstOrderConstraintSet_twoParticleLagrangian_iff hm hlam).mp hu |>.2]

theorem isEulerLagrangeEnergySolutionOn_twoParticleSolvfBar {m lam : ℝ} (hm : m ≠ 0) :
    IsEulerLagrangeEnergySolutionOn (twoParticleLagrangian (E := E) m lam) twoParticleDomain
      (twoParticleSolvfBar m lam) := by
  refine isEulerLagrangeEnergySolutionOn_iff.mpr ⟨isOpen_twoParticleDomain,
    (contDiffOn_twoParticleSolvfBar m lam).differentiableOn (by simp),
    isEnergySolutionOn_twoParticleSolvfBar hm, fun G hGd hG u hu ↦ ?_⟩
  have hnhds := isOpen_twoParticleDomain.mem_nhds hu
  have hG1 : ∀ x ∈ (twoParticleDomain : Set ((E × E) × (E × E))), (G x).1 = 0 := fun x hx ↦
    (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG x hx)).1
  rcases (mem_hessianKer_twoParticleLagrangian_iff hm hu).mp
    (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG u hu)).2 with
    ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
  have hconst : (fun t : ℝ ↦ (twoParticleSolvfBar m lam (u + t • G u)).1) =
      fun _ ↦ (twoParticleSolvfBar m lam u).1 := funext fun t ↦ by
    have hq₁ : (u + t • G u).1.1 = u.1.1 := by simp [hG1 u hu]
    have hq₂ : (u + t • G u).1.2 = u.1.2 := by simp [hG1 u hu]
    rw [twoParticleSolvfBar_def, twoParticleSolvfBar_def, hq₁, hq₂]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, hc₁, hc₂, map_add,
      map_smul, angularProj_radialUnit, smul_zero, add_zero]
  have hX_u : DifferentiableAt ℝ (twoParticleSolvfBar (E := E) m lam) u :=
    ((contDiffOn_twoParticleSolvfBar m lam).contDiffAt hnhds).differentiableAt (by simp)
  have hfx : DifferentiableAt ℝ (fun x ↦ (twoParticleSolvfBar m lam x).1) u :=
    differentiableAt_fst.comp u hX_u
  have hfx' : HasFDerivAt (fun x ↦ (twoParticleSolvfBar m lam x).1)
      (fderiv ℝ (fun x ↦ (twoParticleSolvfBar m lam x).1) u) (u + (0 : ℝ) • G u) := by
    simpa using hfx.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • G u) (G u) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (G u)).const_add u
  have hd : HasDerivAt (fun t : ℝ ↦ (twoParticleSolvfBar m lam (u + t • G u)).1)
      (fderiv ℝ (fun x ↦ (twoParticleSolvfBar m lam x).1) u (G u)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun x ↦ (twoParticleSolvfBar m lam x).1) 0 hfx' hline
  rw [hconst] at hd
  have hGd_u : DifferentiableAt ℝ G u := hGd.differentiableAt hnhds
  rw [mem_vertSubspace_iff,
    fst_lieBracket_of_vert (E := E × E) isOpen_twoParticleDomain hu hGd_u hX_u hG1]
  exact hd.unique (hasDerivAt_const 0 _)

theorem isVertNullNormalizerOn_twoParticleSolvfBar {m lam : ℝ} (hm : m ≠ 0) :
    IsVertNullNormalizerOn (twoParticleLagrangian (E := E) m lam) twoParticleDomain
      (twoParticleSolvfBar m lam) := by
  have hL3 : ContDiffOn ℝ 3 (twoParticleLagrangian (E := E) m lam) twoParticleDomain :=
    (contDiffOn_twoParticleLagrangian m lam).of_le (by simp)
  have hX1 : ContDiffOn ℝ 1 (twoParticleSolvfBar (E := E) m lam) twoParticleDomain :=
    (contDiffOn_twoParticleSolvfBar m lam).of_le (by simp)
  refine ((isEulerLagrangeEnergySolutionOn_and_extDeriv_vertNull_iff (E := E × E)
    isOpen_twoParticleDomain hL3 hX1).mp
      ⟨isEulerLagrangeEnergySolutionOn_twoParticleSolvfBar hm, fun G _ hG u hu Y ↦ ?_⟩).2
  have hnhds := isOpen_twoParticleDomain.mem_nhds hu
  have hβd : DifferentiableAt ℝ (constraintOneForm (twoParticleLagrangian m lam)
      (twoParticleSolvfBar m lam)) u :=
    ((contDiffOn_constraintOneForm (E := E × E) isOpen_twoParticleDomain hL3 hX1).contDiffAt
      hnhds).differentiableAt one_ne_zero
  have hG1 : (G u).1 = 0 := (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG u hu)).1
  have hcG : (fun x ↦ constraintOneForm (twoParticleLagrangian m lam)
      (twoParticleSolvfBar m lam) x ![G u]) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hnhds] with x hx
    rw [constraintOneForm_twoParticleSolvfBar hm hx]; simp [hG1]
  have hcY : (fun t : ℝ ↦ constraintOneForm (twoParticleLagrangian m lam)
      (twoParticleSolvfBar m lam) (u + t • G u) ![Y]) =
      fun _ ↦ constraintOneForm (twoParticleLagrangian m lam)
        (twoParticleSolvfBar m lam) u ![Y] := funext fun t ↦ by
    have hq₁ : (u + t • G u).1.1 = u.1.1 := by simp [hG1]
    have hq₂ : (u + t • G u).1.2 = u.1.2 := by simp [hG1]
    have hut : u + t • G u ∈ (twoParticleDomain : Set ((E × E) × (E × E))) := by
      rw [mem_twoParticleDomain_iff, hq₁, hq₂]; exact hu
    rcases (mem_hessianKer_twoParticleLagrangian_iff hm hu).mp
      (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG u hu)).2 with
      ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    have hγ : twoParticleConstraint (u + t • G u) = twoParticleConstraint u := by
      rw [twoParticleConstraint_def, hq₁, hq₂]; simp [twoParticleConstraint_def, hc₁, hc₂]
    rw [constraintOneForm_twoParticleSolvfBar hm hut, constraintOneForm_twoParticleSolvfBar hm hu,
      hγ, hq₁, hq₂]
  have hdY : fderiv ℝ (fun x ↦ constraintOneForm (twoParticleLagrangian m lam)
      (twoParticleSolvfBar m lam) x ![Y]) u (G u) = 0 := by
    let evY := ContinuousAlternatingMap.apply ℝ ((E × E) × (E × E)) ℝ ![Y]
    have hline : HasDerivAt (fun t : ℝ ↦ u + t • G u) (G u) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (G u)).const_add u
    have hβd' : HasFDerivAt (fun x ↦ constraintOneForm (twoParticleLagrangian m lam)
          (twoParticleSolvfBar m lam) x ![Y])
        (fderiv ℝ (fun x ↦ constraintOneForm (twoParticleLagrangian m lam)
          (twoParticleSolvfBar m lam) x ![Y]) u)
        (u + (0 : ℝ) • G u) := by
      simp only [zero_smul, add_zero]
      exact (evY.differentiableAt.comp u hβd).hasFDerivAt
    have hd := HasFDerivAt.comp_hasDerivAt (l := fun x ↦ constraintOneForm
      (twoParticleLagrangian m lam) (twoParticleSolvfBar m lam) x ![Y]) 0 hβd' hline
    rw [show (fun x ↦ constraintOneForm (twoParticleLagrangian m lam)
        (twoParticleSolvfBar m lam) x ![Y]) ∘ (fun t : ℝ ↦ u + t • G u) =
        fun t ↦ constraintOneForm (twoParticleLagrangian m lam)
          (twoParticleSolvfBar m lam) (u + t • G u) ![Y] from rfl, hcY] at hd
    exact hd.unique (hasDerivAt_const 0 _)
  have hdG : fderiv ℝ (fun x ↦ constraintOneForm (twoParticleLagrangian m lam)
      (twoParticleSolvfBar m lam) x ![G u]) u Y = 0 := by
    rw [hcG.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u).fderiv, zero_apply]
  rw [extDeriv_apply hβd, Fin.sum_univ_two]
  have hr0 : Fin.removeNth (0 : Fin 2) ![G u, Y] = ![Y] := funext fun i ↦ by fin_cases i; rfl
  have hr1 : Fin.removeNth (1 : Fin 2) ![G u, Y] = ![G u] := funext fun i ↦ by fin_cases i; rfl
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, hr0, hr1, hdY, hdG, neg_zero, add_zero]

end EnergyConstraintAndSolvf

end Papers.arxiv_2006_02614
