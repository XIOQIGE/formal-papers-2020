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

public import Papers.arxiv_2006_02614.ConformalTwoParticle

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Two-Particle Conformal System `S₂`: Symmetry Combinations `P_{(±)}`, Stability, and `Sym`

Formalization of the symmetry algebra `Sym`, SOELVF stability multiplier `u^{(-)}`,
`dγ^{[1]}(X̄_L)`, `L_{P_{(±)}} β[X̄_L]`, and Errata V.B.2–V.B.4 for Section V.B
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`, lines 2778–2813) of `arXiv:2006.02614v1`,
continuing `ConformalTwoParticle`, under standard Lean axioms. Canonical Hamiltonian passage and
Errata V.B.5–V.B.8 live in `ConformalTwoParticlePassage`.

## Main declarations

- **Symmetry combinations `P_{(±)}` and Erratum V.B.2**: `twoParticleSymmPlus`,
  `twoParticleSymmPlus_def`, `twoParticleSymmMinus`, `twoParticleSymmMinus_def`,
  `contDiffOn_twoParticleSymmPlus`, `contDiffOn_twoParticleSymmMinus`,
  `mem_omegaLKer_twoParticleSymmPlus`, `mem_omegaLKer_twoParticleSymmMinus`,
  `isOmegaLBarKerSectionOn_twoParticleSymmPlus`, `isOmegaLBarKerSectionOn_twoParticleSymmMinus`,
  `fderiv_twoParticleConstraint_apply`, `fderiv_twoParticleConstraint_symmPlus`,
  `fderiv_twoParticleConstraint_symmMinus`, `twoParticleMultMinusLag`,
  `twoParticleMultMinusLag_def`, `twoParticleSoelvf_constraintStability_iff`,
  `twoParticleMultMinus_denom_typo_counterexample`.
- **`dγ^{[1]}(X̄_L)` and Erratum V.B.3**: `fderiv_twoParticleConstraint_solvfBar`,
  `fderiv_twoParticleConstraint_solvfBar_typo_counterexample`.
- **`L_{P_{(±)}} β`, `Sym`, and Erratum V.B.4**: `lieDerivOneForm_twoParticleSymmPlus_beta`,
  `isSymmetryGeneratorOn_twoParticleSymmPlus`, `lieDerivOneForm_twoParticleSymmMinus_beta`,
  `not_isSymmetryGeneratorOn_twoParticleSymmMinus`,
  `lieDerivOneForm_twoParticleSymmMinus_typo_counterexample`.

## Source correspondence

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`), Section V.B
(lines 2778–2813).

## Formalization notes

- **Note V.B.2** (Eq. (140), line 2786): unsquared denominator `1 - (q̂₁ · q̂₂)` in
  `u^{(-)}`, refuted by `twoParticleMultMinus_denom_typo_counterexample`.
- **Note V.B.3** (Eq. (141), lines 2799–2800): missing `/ ‖q₂‖` and `/ ‖q₁‖` factors
  in the `λ/m` bracket of `i_{X̄_L} dγ^{[1]}`, refuted by
  `fderiv_twoParticleConstraint_solvfBar_typo_counterexample`.
- **Note V.B.4** (Eq. (142)): `L_{P_{(-)}} β` prints scalar `-(4 λ / m)(1 - (q̂₁·q̂₂)²)`
  instead of `(4 λ² / m)(1 - (q̂₁·q̂₂)²)` times `(‖q₁‖⁻¹ q̂₁ · dq₁ - ‖q₂‖⁻¹ q̂₂ · dq₂)`, refuted by
  `lieDerivOneForm_twoParticleSymmMinus_typo_counterexample`.
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped InnerProductSpace Topology ContDiff

/-! ### 1. Symmetry Combinations `P_{(±)}` and Erratum V.B.2 -/

section SymmetryCombinationsAndErratumVB2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem cd_q1H :
    ContDiffOn ℝ ∞ (fun u : (E × E) × (E × E) ↦ u.1.1) twoParticleDomain :=
  (contDiff_fst.comp contDiff_fst).contDiffOn

private theorem cd_q2H :
    ContDiffOn ℝ ∞ (fun u : (E × E) × (E × E) ↦ u.1.2) twoParticleDomain :=
  (contDiff_snd.comp contDiff_fst).contDiffOn

private theorem cd_n1H :
    ContDiffOn ℝ ∞ (fun u : (E × E) × (E × E) ↦ ‖u.1.1‖) twoParticleDomain :=
  contDiffOn_norm_ne_zero.comp cd_q1H fun _ hu ↦ (mem_twoParticleDomain_iff.mp hu).1

private theorem cd_n2H :
    ContDiffOn ℝ ∞ (fun u : (E × E) × (E × E) ↦ ‖u.1.2‖) twoParticleDomain :=
  contDiffOn_norm_ne_zero.comp cd_q2H fun _ hu ↦ (mem_twoParticleDomain_iff.mp hu).2

/-- Symmetric kernel combination `P_{(+)} = ‖q₁‖ P_{(1)} + ‖q₂‖ P_{(2)}` (line 2782). -/
noncomputable def twoParticleSymmPlus (m lam : ℝ) (u : (E × E) × (E × E)) :
    (E × E) × (E × E) :=
  ‖u.1.1‖ • twoParticleSymmSection₁ m lam u + ‖u.1.2‖ • twoParticleSymmSection₂ m lam u

theorem twoParticleSymmPlus_def (m lam : ℝ) (u : (E × E) × (E × E)) :
    twoParticleSymmPlus m lam u =
      ‖u.1.1‖ • twoParticleSymmSection₁ m lam u + ‖u.1.2‖ • twoParticleSymmSection₂ m lam u := by
  rfl

@[simp, grind =]
theorem twoParticleSymmPlus_apply (m lam : ℝ) (q₁ q₂ v₁ v₂ : E) :
    twoParticleSymmPlus m lam ((q₁, q₂), (v₁, v₂)) =
      ‖q₁‖ • twoParticleSymmSection₁ m lam ((q₁, q₂), (v₁, v₂)) +
        ‖q₂‖ • twoParticleSymmSection₂ m lam ((q₁, q₂), (v₁, v₂)) := by
  rfl

/-- Antisymmetric kernel combination `P_{(-)} = ‖q₁‖ P_{(1)} - ‖q₂‖ P_{(2)}` (line 2782). -/
noncomputable def twoParticleSymmMinus (m lam : ℝ) (u : (E × E) × (E × E)) :
    (E × E) × (E × E) :=
  ‖u.1.1‖ • twoParticleSymmSection₁ m lam u - ‖u.1.2‖ • twoParticleSymmSection₂ m lam u

theorem twoParticleSymmMinus_def (m lam : ℝ) (u : (E × E) × (E × E)) :
    twoParticleSymmMinus m lam u =
      ‖u.1.1‖ • twoParticleSymmSection₁ m lam u - ‖u.1.2‖ • twoParticleSymmSection₂ m lam u := by
  rfl

@[simp, grind =]
theorem twoParticleSymmMinus_apply (m lam : ℝ) (q₁ q₂ v₁ v₂ : E) :
    twoParticleSymmMinus m lam ((q₁, q₂), (v₁, v₂)) =
      ‖q₁‖ • twoParticleSymmSection₁ m lam ((q₁, q₂), (v₁, v₂)) -
        ‖q₂‖ • twoParticleSymmSection₂ m lam ((q₁, q₂), (v₁, v₂)) := by
  rfl

/-- Simplified coordinate-free formula for `twoParticleSymmPlus` on `twoParticleDomain`. -/
theorem twoParticleSymmPlus_eq (m lam : ℝ) {u : (E × E) × (E × E)}
    (hu : u ∈ twoParticleDomain) :
    twoParticleSymmPlus m lam u =
      ((u.1.1, u.1.2), (angularProj u.1.1 u.2.1, angularProj u.1.2 u.2.2)) := by
  have hu' := mem_twoParticleDomain_iff.mp hu
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.2
  rw [twoParticleSymmPlus_def, twoParticleSymmSection₁_def, twoParticleSymmSection₂_def]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · simp [norm_smul_radialUnit]
  · simp [norm_smul_radialUnit]
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_sub, smul_smul]
    rw [mul_inv_cancel₀ hnq₁, one_smul,
      show ‖u.1.2‖ * (lam / m * (‖u.1.1‖ / ‖u.1.2‖)) = ‖u.1.1‖ * (lam / m) by
        field_simp [hnq₂]]
    abel
  · simp only [Prod.snd_add, Prod.smul_snd, smul_add, smul_smul]
    rw [mul_inv_cancel₀ hnq₂, one_smul,
      show ‖u.1.1‖ * -(lam / m * (‖u.1.2‖ / ‖u.1.1‖)) = -(‖u.1.2‖ * (lam / m)) by
        field_simp [hnq₁], neg_smul]
    abel

/-- Simplified coordinate-free formula for `twoParticleSymmMinus` on `twoParticleDomain`. -/
theorem twoParticleSymmMinus_eq (m lam : ℝ) {u : (E × E) × (E × E)}
    (hu : u ∈ twoParticleDomain) :
    twoParticleSymmMinus m lam u =
      ((u.1.1, -u.1.2),
        (angularProj u.1.1 u.2.1 - (2 * lam / m * ‖u.1.1‖) • angularProj u.1.1 (radialUnit u.1.2),
          -angularProj u.1.2 u.2.2 -
            (2 * lam / m * ‖u.1.2‖) • angularProj u.1.2 (radialUnit u.1.1))) := by
  have hu' := mem_twoParticleDomain_iff.mp hu
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.2
  rw [twoParticleSymmMinus_def, twoParticleSymmSection₁_def, twoParticleSymmSection₂_def]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · simp [norm_smul_radialUnit]
  · simp [norm_smul_radialUnit]
  · simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, smul_sub, smul_smul]
    rw [mul_inv_cancel₀ hnq₁, one_smul,
      show ‖u.1.2‖ * (lam / m * (‖u.1.1‖ / ‖u.1.2‖)) = ‖u.1.1‖ * (lam / m) by
        field_simp [hnq₂],
      show 2 * lam / m * ‖u.1.1‖ = ‖u.1.1‖ * (lam / m) + ‖u.1.1‖ * (lam / m) by ring]
    module
  · simp only [Prod.snd_sub, Prod.smul_snd, smul_add, smul_smul]
    rw [mul_inv_cancel₀ hnq₂, one_smul,
      show ‖u.1.1‖ * -(lam / m * (‖u.1.2‖ / ‖u.1.1‖)) = -(‖u.1.2‖ * (lam / m)) by
        field_simp [hnq₁],
      show 2 * lam / m * ‖u.1.2‖ = ‖u.1.2‖ * (lam / m) + ‖u.1.2‖ * (lam / m) by ring]
    module

theorem contDiffOn_twoParticleSymmPlus (m lam : ℝ) :
    ContDiffOn ℝ ∞ (twoParticleSymmPlus (E := E) m lam) twoParticleDomain := by
  rw [show twoParticleSymmPlus (E := E) m lam = fun u ↦
      ‖u.1.1‖ • twoParticleSymmSection₁ m lam u + ‖u.1.2‖ • twoParticleSymmSection₂ m lam u from
    funext (twoParticleSymmPlus_def m lam)]
  exact (cd_n1H.smul (contDiffOn_twoParticleSymmSection₁ m lam)).add
    (cd_n2H.smul (contDiffOn_twoParticleSymmSection₂ m lam))

theorem contDiffOn_twoParticleSymmMinus (m lam : ℝ) :
    ContDiffOn ℝ ∞ (twoParticleSymmMinus (E := E) m lam) twoParticleDomain := by
  rw [show twoParticleSymmMinus (E := E) m lam = fun u ↦
      ‖u.1.1‖ • twoParticleSymmSection₁ m lam u - ‖u.1.2‖ • twoParticleSymmSection₂ m lam u from
    funext (twoParticleSymmMinus_def m lam)]
  exact (cd_n1H.smul (contDiffOn_twoParticleSymmSection₁ m lam)).sub
    (cd_n2H.smul (contDiffOn_twoParticleSymmSection₂ m lam))

theorem mem_omegaLKer_twoParticleSymmPlus {m lam : ℝ} (hm : m ≠ 0) {u : (E × E) × (E × E)}
    (hu : u ∈ twoParticleDomain) :
    twoParticleSymmPlus m lam u ∈ omegaLKer (twoParticleLagrangian m lam) u := by
  rw [twoParticleSymmPlus_def]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (mem_omegaLKer_twoParticleSymmSection₁ hm hu))
    (Submodule.smul_mem _ _ (mem_omegaLKer_twoParticleSymmSection₂ hm hu))

theorem mem_omegaLKer_twoParticleSymmMinus {m lam : ℝ} (hm : m ≠ 0) {u : (E × E) × (E × E)}
    (hu : u ∈ twoParticleDomain) :
    twoParticleSymmMinus m lam u ∈ omegaLKer (twoParticleLagrangian m lam) u := by
  rw [twoParticleSymmMinus_def]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (mem_omegaLKer_twoParticleSymmSection₁ hm hu))
    (Submodule.smul_mem _ _ (mem_omegaLKer_twoParticleSymmSection₂ hm hu))

theorem isOmegaLBarKerSectionOn_twoParticleSymmPlus {m lam : ℝ} (hm : m ≠ 0) :
    IsOmegaLBarKerSectionOn (twoParticleLagrangian (E := E) m lam) twoParticleDomain
      (twoParticleSymmPlus m lam) :=
  isOmegaLBarKerSectionOn_of_fst_only_q (Pq := fun q : E × E ↦ (q.1, q.2))
    (fun x ↦ by simp [twoParticleSymmPlus_def, twoParticleSymmSection₁_def,
      twoParticleSymmSection₂_def, norm_smul_radialUnit])
    ((contDiffOn_twoParticleSymmPlus m lam).differentiableOn (by simp))
    (fun _ _ _ ↦ differentiableAt_id)
    fun _ hu ↦ mem_omegaLKer_twoParticleSymmPlus hm hu

theorem isOmegaLBarKerSectionOn_twoParticleSymmMinus {m lam : ℝ} (hm : m ≠ 0) :
    IsOmegaLBarKerSectionOn (twoParticleLagrangian (E := E) m lam) twoParticleDomain
      (twoParticleSymmMinus m lam) :=
  isOmegaLBarKerSectionOn_of_fst_only_q (Pq := fun q : E × E ↦ (q.1, -q.2))
    (fun x ↦ by simp [twoParticleSymmMinus_def, twoParticleSymmSection₁_def,
      twoParticleSymmSection₂_def, norm_smul_radialUnit])
    ((contDiffOn_twoParticleSymmMinus m lam).differentiableOn (by simp))
    (fun _ _ _ ↦ differentiableAt_fst.prodMk differentiableAt_snd.neg)
    fun _ hu ↦ mem_omegaLKer_twoParticleSymmMinus hm hu

/-- Exact Fréchet derivative of the first half `u ↦ ⟪q̂₂, Π(q₁) v₁⟫ / ‖q₁‖` of `γ^{[1]}`. -/
private theorem hasFDerivAt_constraintHalf₁ {u : (E × E) × (E × E)}
    (hu : u ∈ twoParticleDomain) :
    ∃ D : ((E × E) × (E × E)) →L[ℝ] ℝ,
      HasFDerivAt (fun x : (E × E) × (E × E) ↦
        ⟪radialUnit x.1.2, angularProj x.1.1 x.2.1⟫_ℝ / ‖x.1.1‖) D u ∧
      ∀ d : (E × E) × (E × E), D d =
        ⟪radialUnit u.1.2, angularProj u.1.1 d.2.1⟫_ℝ / ‖u.1.1‖ +
        ⟪angularProj u.1.2 d.1.2, angularProj u.1.1 u.2.1⟫_ℝ / (‖u.1.1‖ * ‖u.1.2‖) -
        (⟪radialUnit u.1.1, d.1.1⟫_ℝ * ⟪radialUnit u.1.2, angularProj u.1.1 u.2.1⟫_ℝ +
          ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ * ⟪angularProj u.1.1 u.2.1, d.1.1⟫_ℝ +
          ⟪radialUnit u.1.1, u.2.1⟫_ℝ * ⟪angularProj u.1.1 (radialUnit u.1.2), d.1.1⟫_ℝ) /
          ‖u.1.1‖ ^ 2 := by
  have hu' := mem_twoParticleDomain_iff.mp hu
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.2
  have hq₁ : HasFDerivAt (fun x : (E × E) × (E × E) ↦ x.1.1)
      ((fst ℝ E E).comp (fst ℝ (E × E) (E × E))) u :=
    (hasFDerivAt_fst (𝕜 := ℝ)).comp u (hasFDerivAt_fst (𝕜 := ℝ))
  have hq₂ : HasFDerivAt (fun x : (E × E) × (E × E) ↦ x.1.2)
      ((snd ℝ E E).comp (fst ℝ (E × E) (E × E))) u :=
    (hasFDerivAt_snd (𝕜 := ℝ)).comp u (hasFDerivAt_fst (𝕜 := ℝ))
  have hv₁ : HasFDerivAt (fun x : (E × E) × (E × E) ↦ x.2.1)
      ((fst ℝ E E).comp (snd ℝ (E × E) (E × E))) u :=
    (hasFDerivAt_fst (𝕜 := ℝ)).comp u (hasFDerivAt_snd (𝕜 := ℝ))
  have hr₁ := (hasFDerivAt_radialUnit hu'.1).comp u hq₁
  have hr₂ := (hasFDerivAt_radialUnit hu'.2).comp u hq₂
  have hinv₁ := (hasFDerivAt_inv_norm hu'.1).comp u hq₁
  have hpi₁ := hv₁.sub ((hr₁.inner ℝ hv₁).smul hr₁)
  have hprod := (hr₂.inner ℝ hpi₁).mul hinv₁
  refine ⟨_, hprod.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
    simp only [Pi.sub_apply, Pi.smul_apply', Function.comp_apply, angularProj_apply,
      div_eq_mul_inv]; rfl), fun d ↦ ?_⟩
  simp only [add_apply, sub_apply, smul_apply, comp_apply, ContinuousLinearMap.prod_apply,
    coe_fst', coe_snd', Function.comp_apply, Pi.sub_apply, Pi.smul_apply',
    fderivInnerCLM_apply, innerSL_apply_apply, smulRight_apply, inner_add_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, smul_eq_mul, angularProj_apply,
    inner_sub_left]
  rw [real_inner_comm d.1.1 u.2.1, real_inner_comm (radialUnit u.1.1) (radialUnit u.1.2)]
  field_simp [hnq₁, hnq₂]; ring

/-- Exact Fréchet derivative of `twoParticleConstraint` at `u ∈ twoParticleDomain`. -/
theorem fderiv_twoParticleConstraint_apply {u : (E × E) × (E × E)}
    (hu : u ∈ twoParticleDomain) (d : (E × E) × (E × E)) :
    fderiv ℝ twoParticleConstraint u d =
      ⟪radialUnit u.1.2, angularProj u.1.1 d.2.1⟫_ℝ / ‖u.1.1‖ +
      ⟪radialUnit u.1.1, angularProj u.1.2 d.2.2⟫_ℝ / ‖u.1.2‖ +
      (⟪angularProj u.1.2 d.1.2, angularProj u.1.1 u.2.1⟫_ℝ +
        ⟪angularProj u.1.1 d.1.1, angularProj u.1.2 u.2.2⟫_ℝ) / (‖u.1.1‖ * ‖u.1.2‖) -
      (⟪radialUnit u.1.1, d.1.1⟫_ℝ * ⟪radialUnit u.1.2, angularProj u.1.1 u.2.1⟫_ℝ +
        ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ * ⟪angularProj u.1.1 u.2.1, d.1.1⟫_ℝ +
        ⟪radialUnit u.1.1, u.2.1⟫_ℝ * ⟪angularProj u.1.1 (radialUnit u.1.2), d.1.1⟫_ℝ) /
        ‖u.1.1‖ ^ 2 -
      (⟪radialUnit u.1.2, d.1.2⟫_ℝ * ⟪radialUnit u.1.1, angularProj u.1.2 u.2.2⟫_ℝ +
        ⟪radialUnit u.1.2, radialUnit u.1.1⟫_ℝ * ⟪angularProj u.1.2 u.2.2, d.1.2⟫_ℝ +
        ⟪radialUnit u.1.2, u.2.2⟫_ℝ * ⟪angularProj u.1.2 (radialUnit u.1.1), d.1.2⟫_ℝ) /
        ‖u.1.2‖ ^ 2 := by
  have hu' := mem_twoParticleDomain_iff.mp hu
  let sw : ((E × E) × (E × E)) →L[ℝ] ((E × E) × (E × E)) :=
    ((snd ℝ E E).prod (fst ℝ E E)).comp (fst ℝ (E × E) (E × E)) |>.prod
      (((snd ℝ E E).prod (fst ℝ E E)).comp (snd ℝ (E × E) (E × E)))
  have hswu : sw u ∈ (twoParticleDomain : Set ((E × E) × (E × E))) :=
    mem_twoParticleDomain_iff.mpr ⟨hu'.2, hu'.1⟩
  obtain ⟨D₁, hD₁, hD₁_eq⟩ := hasFDerivAt_constraintHalf₁ hu
  obtain ⟨D₂, hD₂, hD₂_eq⟩ := hasFDerivAt_constraintHalf₁ hswu
  have htot := hD₁.fun_add (hD₂.comp u sw.hasFDerivAt)
  have hfun : twoParticleConstraint (E := E) = fun x ↦
      ⟪radialUnit x.1.2, angularProj x.1.1 x.2.1⟫_ℝ / ‖x.1.1‖ +
        ((fun y : (E × E) × (E × E) ↦
          ⟪radialUnit y.1.2, angularProj y.1.1 y.2.1⟫_ℝ / ‖y.1.1‖) ∘ ⇑sw) x :=
    funext fun x ↦ twoParticleConstraint_def x
  rw [hfun, htot.fderiv, add_apply, comp_apply, hD₁_eq d, hD₂_eq (sw d)]
  simp only [sw, ContinuousLinearMap.prod_apply, comp_apply, coe_fst', coe_snd']
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.2
  field_simp [hnq₁, hnq₂]; ring

/-- `dγ^{[1]}(P_{(+)}) = 0` identically on `twoParticleDomain` (line 2783). -/
theorem fderiv_twoParticleConstraint_symmPlus (m lam : ℝ) {u : (E × E) × (E × E)}
    (hu : u ∈ twoParticleDomain) :
    fderiv ℝ twoParticleConstraint u (twoParticleSymmPlus m lam u) = 0 := by
  have hu' := mem_twoParticleDomain_iff.mp hu
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.2
  rw [twoParticleSymmPlus_eq m lam hu, fderiv_twoParticleConstraint_apply hu]
  simp only [angularProj_angularProj, angularProj_self, inner_zero_left,
    inner_radialUnit_self_right, inner_angularProj_self_right, mul_zero, add_zero]
  field_simp [hnq₁, hnq₂]; ring

/-- `dγ^{[1]}(P_{(-)}) = -(4 λ / m)(1 - ⟪q̂₁, q̂₂⟫²)` on `twoParticleDomain` (lines 2783–2787). -/
theorem fderiv_twoParticleConstraint_symmMinus (m lam : ℝ) {u : (E × E) × (E × E)}
    (hu : u ∈ twoParticleDomain) :
    fderiv ℝ twoParticleConstraint u (twoParticleSymmMinus m lam u) =
      -(4 * lam / m) * (1 - ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ ^ 2) := by
  have hu' := mem_twoParticleDomain_iff.mp hu
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.2
  rw [twoParticleSymmMinus_eq m lam hu, fderiv_twoParticleConstraint_apply hu]
  simp only [map_sub, map_neg, map_smul, angularProj_angularProj, angularProj_self, inner_sub_right,
    inner_neg_right, real_inner_smul_right, inner_zero_left, inner_radialUnit_self_right,
    inner_angularProj_self_right, mul_zero, add_zero, neg_zero]
  rw [← norm_angularProj_sq u.1.1 (radialUnit u.1.2), norm_angularProj_radialUnit_sq u.1.1 hu'.2,
    ← norm_angularProj_sq u.1.2 (radialUnit u.1.1), norm_angularProj_radialUnit_sq u.1.2 hu'.1,
    real_inner_comm (radialUnit u.1.2) (radialUnit u.1.1)]
  field_simp [hnq₁, hnq₂]; ring

/-- Repaired SOELVF stability multiplier `u^{(-)}` in velocity coordinates (Eq. (140),
line 2786, with the corrected squared denominator `1 - ⟪q̂₁, q̂₂⟫²`). -/
noncomputable def twoParticleMultMinusLag (m lam : ℝ) (u : (E × E) × (E × E)) : ℝ :=
  (m / (4 * lam)) * (fderiv ℝ twoParticleConstraint u (twoParticleSolvfBar m lam u)) /
    (1 - ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ ^ 2)

theorem twoParticleMultMinusLag_def (m lam : ℝ) (u : (E × E) × (E × E)) :
    twoParticleMultMinusLag m lam u =
      (m / (4 * lam)) * (fderiv ℝ twoParticleConstraint u (twoParticleSolvfBar m lam u)) /
        (1 - ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ ^ 2) := by
  rfl

@[simp, grind =]
theorem twoParticleMultMinusLag_apply (m lam : ℝ) (q₁ q₂ v₁ v₂ : E) :
    twoParticleMultMinusLag m lam ((q₁, q₂), (v₁, v₂)) =
      (m / (4 * lam)) *
          (fderiv ℝ twoParticleConstraint ((q₁, q₂), (v₁, v₂))
            (twoParticleSolvfBar m lam ((q₁, q₂), (v₁, v₂)))) /
        (1 - ⟪radialUnit q₁, radialUnit q₂⟫_ℝ ^ 2) := by
  rfl

/-- SOELVF stability equation for `X̄_{EL} = X̄_L + mult⁺ • P_{(+)} + mult⁻ • P_{(-)}`: when
`m ≠ 0`, `lam ≠ 0`, and `q₁, q₂` are non-collinear (`1 - ⟪q̂₁, q̂₂⟫² ≠ 0`), tangency to
`γ^{[1]} = 0` determines `mult⁻` uniquely as `twoParticleMultMinusLag m lam u` while leaving
`mult⁺` completely free (lines 2778–2803). -/
theorem twoParticleSoelvf_constraintStability_iff {m lam : ℝ} (hm : m ≠ 0) (hlam : lam ≠ 0)
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain)
    (hnc : 1 - ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ ^ 2 ≠ 0)
    (multPlus multMinus : (E × E) × (E × E) → ℝ) :
    fderiv ℝ twoParticleConstraint u
        (twoParticleSolvfBar m lam u + multPlus u • twoParticleSymmPlus m lam u +
          multMinus u • twoParticleSymmMinus m lam u) = 0 ↔
      multMinus u = twoParticleMultMinusLag m lam u := by
  rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    fderiv_twoParticleConstraint_symmPlus m lam hu, mul_zero, add_zero,
    fderiv_twoParticleConstraint_symmMinus m lam hu, twoParticleMultMinusLag_def]
  have hcoef : (4 * lam / m) * (1 - ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ ^ 2) ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) hlam) hm) hnc
  constructor <;> intro h
  · have h1 : multMinus u * ((4 * lam / m) * (1 - ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ ^ 2)) =
        fderiv ℝ twoParticleConstraint u (twoParticleSolvfBar m lam u) := by linarith
    rw [← h1]; field_simp [hm, hlam, hnc]
  · rw [h]; field_simp [hm, hlam, hnc]; ring

end SymmetryCombinationsAndErratumVB2

/-! ### 2. Exact `dγ^{[1]}(X̄_L)` and Errata V.B.2–V.B.3 Counterexamples -/

section SolvfBarConstraintDerivAndErrata

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact formula for `i_{X̄_L} dγ^{[1]}` on `twoParticleDomain` (repaired Eq. (141),
lines 2790–2801, restoring `/ ‖q₂‖` and `/ ‖q₁‖` in the `λ / m` bracket). -/
theorem fderiv_twoParticleConstraint_solvfBar {m lam : ℝ} (hm : m ≠ 0) {u : (E × E) × (E × E)}
    (hu : u ∈ twoParticleDomain) :
    fderiv ℝ twoParticleConstraint u (twoParticleSolvfBar m lam u) =
      -2 * ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ *
          (lagrangianLinearEnergy (twoParticleLagrangian m lam) u / m) +
        (2 / (‖u.1.1‖ * ‖u.1.2‖)) *
          ⟪angularProj u.1.1 u.2.1, angularProj u.1.2 u.2.2⟫_ℝ -
        (lam / m) * ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ *
          (⟪u.2.2, angularProj u.1.2 (radialUnit u.1.1)⟫_ℝ / ‖u.1.2‖ -
            ⟪u.2.1, angularProj u.1.1 (radialUnit u.1.2)⟫_ℝ / ‖u.1.1‖) := by
  have hu' := mem_twoParticleDomain_iff.mp hu
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.2
  have hcross₁ : ⟪radialUnit u.1.2, angularProj u.1.1 (angularProj u.1.2 u.2.2)⟫_ℝ =
      -⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ *
        ⟪u.2.2, angularProj u.1.2 (radialUnit u.1.1)⟫_ℝ := by
    rw [angularProj_apply, inner_sub_right, inner_radialUnit_angularProj, zero_sub,
      real_inner_smul_right, ← inner_angularProj_left u.1.2 (radialUnit u.1.1) u.2.2,
      real_inner_comm (radialUnit u.1.2) (radialUnit u.1.1),
      real_inner_comm (angularProj u.1.2 (radialUnit u.1.1)) u.2.2]
    ring
  have hcross₂ : ⟪radialUnit u.1.1, angularProj u.1.2 (angularProj u.1.1 u.2.1)⟫_ℝ =
      -⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ *
        ⟪u.2.1, angularProj u.1.1 (radialUnit u.1.2)⟫_ℝ := by
    rw [angularProj_apply, inner_sub_right, inner_radialUnit_angularProj, zero_sub,
      real_inner_smul_right, ← inner_angularProj_left u.1.1 (radialUnit u.1.2) u.2.1,
      real_inner_comm (angularProj u.1.1 (radialUnit u.1.2)) u.2.1]
    ring
  rw [twoParticleSolvfBar_def, fderiv_twoParticleConstraint_apply hu,
    lagrangianLinearEnergy_twoParticleLagrangian]
  simp only [map_add, map_sub, map_smul, angularProj_angularProj, inner_add_right, inner_sub_right,
    real_inner_smul_right, inner_radialUnit_angularProj, zero_mul, zero_add]
  rw [hcross₁, hcross₂, inner_angularProj_self u.1.1 u.2.1, inner_angularProj_self u.1.2 u.2.2,
    inner_angularProj_left u.1.1 (radialUnit u.1.2) (angularProj u.1.1 u.2.1),
    angularProj_angularProj,
    inner_angularProj_left u.1.2 (radialUnit u.1.1) (angularProj u.1.2 u.2.2),
    angularProj_angularProj,
    real_inner_comm (angularProj u.1.2 u.2.2) (angularProj u.1.1 u.2.1),
    real_inner_comm (radialUnit u.1.2) (radialUnit u.1.1)]
  field_simp [hm, hnq₁, hnq₂]; ring

/-- Concrete non-collinear rational point on `P_L^{[1]}` in `EuclideanSpace ℝ (Fin 2)` used to
refute Errata V.B.2, V.B.3, and V.B.8(b): `q₁ = (5, 0)`, `q₂ = (3, 4)`, `v₁ = (0, 1)`,
`v₂ = (-4/5, 3/5)`. -/
private theorem rational_noncollinear_eval :
    let E := EuclideanSpace ℝ (Fin 2)
    let q₁ : E := !₂[5, 0]
    let q₂ : E := !₂[3, 4]
    let v₁ : E := !₂[0, 1]
    let v₂ : E := !₂[-4 / 5, 3 / 5]
    let u : (E × E) × (E × E) := ((q₁, q₂), (v₁, v₂))
    u ∈ twoParticleDomain ∧
    ‖q₁‖ = 5 ∧ ‖q₂‖ = 5 ∧
    radialUnit q₁ = !₂[1, 0] ∧ radialUnit q₂ = !₂[3 / 5, 4 / 5] ∧
    ⟪radialUnit q₁, radialUnit q₂⟫_ℝ = 3 / 5 ∧
    angularProj q₁ v₁ = v₁ ∧ angularProj q₂ v₂ = v₂ ∧
    twoParticleConstraint u = 0 ∧
    fderiv ℝ twoParticleConstraint u (twoParticleSolvfBar 1 1 u) = 24 / 125 := by
  intro E q₁ q₂ v₁ v₂ u
  have hq₁_ne : q₁ ≠ 0 := fun h ↦ by simpa [q₁] using congr_arg (fun x : E ↦ x 0) h
  have hq₂_ne : q₂ ≠ 0 := fun h ↦ by simpa [q₂] using congr_arg (fun x : E ↦ x 0) h
  have hnq₁ : ‖q₁‖ = 5 := by
    have hsq : ‖q₁‖ ^ 2 = 25 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [q₁]
    nlinarith [norm_nonneg q₁]
  have hnq₂ : ‖q₂‖ = 5 := by
    have hsq : ‖q₂‖ ^ 2 = 25 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [q₂]
    nlinarith [norm_nonneg q₂]
  have hr₁ : radialUnit q₁ = !₂[1, 0] := by
    rw [radialUnit_def, hnq₁]; ext i; fin_cases i
    · change (5 : ℝ)⁻¹ * 5 = 1; norm_num
    · change (5 : ℝ)⁻¹ * 0 = 0; norm_num
  have hr₂ : radialUnit q₂ = !₂[3 / 5, 4 / 5] := by
    rw [radialUnit_def, hnq₂]; ext i; fin_cases i
    · change (5 : ℝ)⁻¹ * 3 = 3 / 5; norm_num
    · change (5 : ℝ)⁻¹ * 4 = 4 / 5; norm_num
  have hr₁r₂ : ⟪radialUnit q₁, radialUnit q₂⟫_ℝ = 3 / 5 := by
    rw [hr₁, hr₂, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hp₁v₁ : angularProj q₁ v₁ = v₁ := (angularProj_eq_self_iff q₁ v₁).mpr (by
    rw [hr₁, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [v₁])
  have hp₂v₂ : angularProj q₂ v₂ = v₂ := (angularProj_eq_self_iff q₂ v₂).mpr (by
    rw [hr₂, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [v₂])
  have hr₂v₁ : ⟪radialUnit q₂, v₁⟫_ℝ = 4 / 5 := by
    rw [hr₂, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [v₁]
  have hr₁v₂ : ⟪radialUnit q₁, v₂⟫_ℝ = -4 / 5 := by
    rw [hr₁, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [v₂]
  have hγ : twoParticleConstraint u = 0 := by
    rw [twoParticleConstraint_apply, hp₁v₁, hp₂v₂, hnq₁, hnq₂, hr₂v₁, hr₁v₂]; norm_num
  have hu : u ∈ twoParticleDomain := mem_twoParticleDomain_iff.mpr ⟨hq₁_ne, hq₂_ne⟩
  have hv₁v₁ : ⟪v₁, v₁⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [v₁]
  have hv₂v₂ : ⟪v₂, v₂⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [v₂]
  have hv₁v₂ : ⟪v₁, v₂⟫_ℝ = 3 / 5 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [v₁, v₂]
  have hfd : fderiv ℝ twoParticleConstraint u (twoParticleSolvfBar 1 1 u) = 24 / 125 := by
    rw [fderiv_twoParticleConstraint_solvfBar one_ne_zero hu,
      lagrangianLinearEnergy_twoParticleLagrangian]
    simp only [u, ← inner_angularProj_left q₂ v₂ (radialUnit q₁),
      ← inner_angularProj_left q₁ v₁ (radialUnit q₂), hp₁v₁, hp₂v₂, hnq₁, hnq₂, hr₁r₂, hv₁v₁,
      hv₂v₂, hv₁v₂]
    rw [real_inner_comm (radialUnit q₁) v₂, real_inner_comm (radialUnit q₂) v₁, hr₁v₂, hr₂v₁]
    norm_num
  exact ⟨hu, hnq₁, hnq₂, hr₁, hr₂, hr₁r₂, hp₁v₁, hp₂v₂, hγ, hfd⟩

/-- **Note V.B.2** (Eq. (140), line 2786): on `EuclideanSpace ℝ (Fin 2)` with `m = 1`,
`lam = 1`, `q₁ = (5, 0)`, `q₂ = (3, 4)`, `v₁ = (0, 1)`, `v₂ = (-4/5, 3/5)` (a non-collinear point
of `P_L^{[1]}`), the true multiplier `twoParticleMultMinusLag` equals `3 / 40` and annihilates
`dγ^{[1]}(X̄_L + u^{(-)} P_{(-)})`, whereas the printed unsquared denominator `1 - ⟪q̂₁, q̂₂⟫` gives
`3 / 25 ≠ 3 / 40` and fails constraint stability. -/
theorem twoParticleMultMinus_denom_typo_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let u : (E × E) × (E × E) := ((!₂[5, 0], !₂[3, 4]), (!₂[0, 1], !₂[-4 / 5, 3 / 5]))
    let u_typo : ℝ := (1 / (4 * 1 : ℝ)) *
      (fderiv ℝ twoParticleConstraint u (twoParticleSolvfBar 1 1 u)) /
      (1 - ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ)
    u ∈ firstOrderConstraintSet (twoParticleLagrangian 1 1) twoParticleDomain ∧
    twoParticleMultMinusLag 1 1 u = 3 / 40 ∧
    u_typo = 3 / 25 ∧
    fderiv ℝ twoParticleConstraint u
      (twoParticleSolvfBar 1 1 u + twoParticleMultMinusLag 1 1 u • twoParticleSymmMinus 1 1 u) =
      0 ∧
    fderiv ℝ twoParticleConstraint u
      (twoParticleSolvfBar 1 1 u + u_typo • twoParticleSymmMinus 1 1 u) ≠ 0 := by
  intro E u u_typo
  obtain ⟨hu, -, -, -, -, hr₁r₂, -, -, hγ, hfd⟩ := rational_noncollinear_eval
  have hnc : 1 - ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ ^ 2 ≠ 0 := by rw [hr₁r₂]; norm_num
  have htrue : twoParticleMultMinusLag 1 1 u = 3 / 40 := by
    rw [twoParticleMultMinusLag_def, hfd, hr₁r₂]; norm_num
  have htypo : u_typo = 3 / 25 := by dsimp only [u_typo]; rw [hfd, hr₁r₂]; norm_num
  have hstab := (twoParticleSoelvf_constraintStability_iff one_ne_zero one_ne_zero hu hnc
    (fun _ ↦ 0) (fun _ ↦ twoParticleMultMinusLag 1 1 u)).mpr rfl
  rw [zero_smul, add_zero] at hstab
  have hfail : fderiv ℝ twoParticleConstraint u
      (twoParticleSolvfBar 1 1 u + u_typo • twoParticleSymmMinus 1 1 u) ≠ 0 := by
    intro h0
    have h0' : fderiv ℝ twoParticleConstraint u
        (twoParticleSolvfBar 1 1 u + (0 : ℝ) • twoParticleSymmPlus 1 1 u +
          u_typo • twoParticleSymmMinus 1 1 u) = 0 := by
      rw [zero_smul, add_zero]; exact h0
    have heq := (twoParticleSoelvf_constraintStability_iff one_ne_zero one_ne_zero hu hnc
      (fun _ ↦ 0) (fun _ ↦ u_typo)).mp h0'
    rw [htypo, htrue] at heq; norm_num at heq
  exact ⟨(mem_firstOrderConstraintSet_twoParticleLagrangian_iff one_ne_zero one_ne_zero).mpr
    ⟨hu, hγ⟩, htrue, htypo, hstab, hfail⟩

/-- **Note V.B.3** (Eq. (141), lines 2799–2800): at the same point of `P_L^{[1]}`,
the exact `fderiv ℝ twoParticleConstraint u (twoParticleSolvfBar 1 1 u)` equals `24 / 125`, whereas
the printed formula omitting `/ ‖q₂‖` and `/ ‖q₁‖` evaluates to `24 / 25 ≠ 24 / 125`. -/
theorem fderiv_twoParticleConstraint_solvfBar_typo_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let u : (E × E) × (E × E) := ((!₂[5, 0], !₂[3, 4]), (!₂[0, 1], !₂[-4 / 5, 3 / 5]))
    let printed : ℝ :=
      -2 * ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ *
          (lagrangianLinearEnergy (twoParticleLagrangian 1 1) u / 1) +
        (2 / (‖u.1.1‖ * ‖u.1.2‖)) *
          ⟪angularProj u.1.1 u.2.1, angularProj u.1.2 u.2.2⟫_ℝ -
        (1 / 1 : ℝ) * ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ *
          (⟪u.2.2, angularProj u.1.2 (radialUnit u.1.1)⟫_ℝ -
            ⟪u.2.1, angularProj u.1.1 (radialUnit u.1.2)⟫_ℝ)
    fderiv ℝ twoParticleConstraint u (twoParticleSolvfBar 1 1 u) = 24 / 125 ∧
    printed = 24 / 25 ∧
    fderiv ℝ twoParticleConstraint u (twoParticleSolvfBar 1 1 u) ≠ printed := by
  intro E u printed
  obtain ⟨-, hnq₁, hnq₂, hr₁, hr₂, hr₁r₂, hp₁v₁, hp₂v₂, -, hfd⟩ := rational_noncollinear_eval
  have hr₂v₁ : ⟪radialUnit u.1.2, u.2.1⟫_ℝ = 4 / 5 := by
    change ⟪radialUnit !₂[3, 4], !₂[0, 1]⟫_ℝ = 4 / 5
    rw [hr₂, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hr₁v₂ : ⟪radialUnit u.1.1, u.2.2⟫_ℝ = -4 / 5 := by
    change ⟪radialUnit !₂[5, 0], !₂[-4 / 5, 3 / 5]⟫_ℝ = -4 / 5
    rw [hr₁, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hv₁v₁ : ⟪u.2.1, u.2.1⟫_ℝ = 1 := by
    change ⟪(!₂[0, 1] : E), !₂[0, 1]⟫_ℝ = 1; rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hv₂v₂ : ⟪u.2.2, u.2.2⟫_ℝ = 1 := by
    change ⟪(!₂[-4 / 5, 3 / 5] : E), !₂[-4 / 5, 3 / 5]⟫_ℝ = 1
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hv₁v₂ : ⟪u.2.1, u.2.2⟫_ℝ = 3 / 5 := by
    change ⟪(!₂[0, 1] : E), !₂[-4 / 5, 3 / 5]⟫_ℝ = 3 / 5
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hpr : printed = 24 / 25 := by
    dsimp only [printed]
    rw [lagrangianLinearEnergy_twoParticleLagrangian]
    have hp₁' : angularProj u.1.1 u.2.1 = u.2.1 := hp₁v₁
    have hp₂' : angularProj u.1.2 u.2.2 = u.2.2 := hp₂v₂
    have hn₁' : ‖u.1.1‖ = 5 := hnq₁
    have hn₂' : ‖u.1.2‖ = 5 := hnq₂
    have hr' : ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ = 3 / 5 := hr₁r₂
    rw [← inner_angularProj_left u.1.2 u.2.2 (radialUnit u.1.1),
      ← inner_angularProj_left u.1.1 u.2.1 (radialUnit u.1.2),
      hp₁', hp₂', hn₁', hn₂', hr', hv₁v₁, hv₂v₂, hv₁v₂,
      real_inner_comm (radialUnit u.1.1) u.2.2, real_inner_comm (radialUnit u.1.2) u.2.1]
    rw [hr₁v₂, hr₂v₁]
    norm_num
  exact ⟨hfd, hpr, by rw [hfd, hpr]; norm_num⟩

end SolvfBarConstraintDerivAndErrata

/-! ### 3. Lie Derivative `L_{P_{(±)}} β`, Symmetry Algebra `Sym`, and Erratum V.B.4 -/

section LieDerivativeBetaAndSymmetryAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Auxiliary log-norm difference 1-form
`horizOneForm (pairInnerDual (‖q₁‖⁻¹ • q̂₁) 0) - horizOneForm (pairInnerDual 0 (‖q₂‖⁻¹ • q̂₂))`. -/
private noncomputable def twoParticleLogDiffForm (u : (E × E) × (E × E)) :
    ((E × E) × (E × E)) [⋀^Fin 1]→L[ℝ] ℝ :=
  horizOneForm (pairInnerDual (‖u.1.1‖⁻¹ • radialUnit u.1.1) 0) -
    horizOneForm (pairInnerDual 0 (‖u.1.2‖⁻¹ • radialUnit u.1.2))

private theorem twoParticleLogDiffForm_apply (u Y : (E × E) × (E × E)) :
    twoParticleLogDiffForm u ![Y] =
      ⟪u.1.1, Y.1.1⟫_ℝ / ‖u.1.1‖ ^ 2 - ⟪u.1.2, Y.1.2⟫_ℝ / ‖u.1.2‖ ^ 2 := by
  simp only [twoParticleLogDiffForm, ContinuousAlternatingMap.sub_apply, horizOneForm_apply,
    Matrix.cons_val_zero, pairInnerDual_apply, inner_zero_left, add_zero, zero_add,
    real_inner_smul_left, radialUnit_def, smul_smul, ← sq, inv_pow, div_eq_inv_mul]

private theorem hasFDerivAt_invNormSq_inner {q : E} (hq : q ≠ 0) (w : E) :
    HasFDerivAt (fun x : E ↦ ⟪x, w⟫_ℝ / ‖x‖ ^ 2)
      ((‖q‖ ^ 2)⁻¹ • innerSL ℝ w -
        ((2 * ⟪q, w⟫_ℝ) / ‖q‖ ^ 3) • innerSL ℝ (radialUnit q)) q := by
  have hfun : (fun x : E ↦ ⟪x, w⟫_ℝ / ‖x‖ ^ 2) = fun x : E ↦ ⟪w, x⟫_ℝ * (‖x‖ ^ 2)⁻¹ :=
    funext fun x ↦ by rw [real_inner_comm, div_eq_mul_inv]
  rw [hfun]
  refine (((innerSL ℝ w).hasFDerivAt (x := q)).mul (hasFDerivAt_inv_norm_sq hq)).congr_fderiv
    (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_comm w q]
  ring

/-- Exact Lie derivative `L_P β[X̄_L]` for any differentiable vector field `P` whose horizontal part
is a constant scaling `(c₁ • q₁, c₂ • q₂)` on `twoParticleDomain`. -/
private theorem lieDerivOneForm_beta_of_scaling_fst {m lam c₁ c₂ : ℝ} (hm : m ≠ 0)
    {P : (E × E) × (E × E) → (E × E) × (E × E)}
    (hP_diff : DifferentiableOn ℝ P twoParticleDomain)
    (hP_fst : ∀ x ∈ twoParticleDomain, (P x).1 = (c₁ • x.1.1, c₂ • x.1.2))
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) :
    lieDerivOneForm P (constraintOneForm (twoParticleLagrangian m lam)
        (twoParticleSolvfBar m lam)) u =
      (-lam * fderiv ℝ twoParticleConstraint u (P u)) • twoParticleLogDiffForm u := by
  have hu' := mem_twoParticleDomain_iff.mp hu
  have hnhds := isOpen_twoParticleDomain.mem_nhds hu
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.2
  have hL3 : ContDiffOn ℝ 3 (twoParticleLagrangian (E := E) m lam) twoParticleDomain :=
    (contDiffOn_twoParticleLagrangian m lam).of_le (by simp)
  have hX1 : ContDiffOn ℝ 1 (twoParticleSolvfBar (E := E) m lam) twoParticleDomain :=
    (contDiffOn_twoParticleSolvfBar m lam).of_le (by simp)
  have hβd : DifferentiableAt ℝ (constraintOneForm (twoParticleLagrangian m lam)
      (twoParticleSolvfBar m lam)) u :=
    ((contDiffOn_constraintOneForm (E := E × E) isOpen_twoParticleDomain hL3 hX1).contDiffAt
      hnhds).differentiableAt one_ne_zero
  have hγd : DifferentiableAt ℝ (twoParticleConstraint (E := E)) u :=
    (contDiffOn_twoParticleConstraint.contDiffAt hnhds).differentiableAt (by simp)
  have hPd : DifferentiableAt ℝ P u := hP_diff.differentiableAt hnhds
  ext v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  let Y := v 0
  rw [hv, lieDerivOneForm_apply, Matrix.cons_val_zero, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  let evY : (((E × E) × (E × E)) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ ((E × E) × (E × E)) ℝ ![Y]
  have hfd_eval : (fderiv ℝ (constraintOneForm (twoParticleLagrangian m lam)
      (twoParticleSolvfBar m lam)) u (P u)) ![Y] =
      fderiv ℝ (fun x ↦ constraintOneForm (twoParticleLagrangian m lam)
        (twoParticleSolvfBar m lam) x ![Y]) u (P u) := by
    have hc := (evY.hasFDerivAt.comp u hβd.hasFDerivAt).fderiv
    exact (congr_arg (fun T : StrongDual ℝ ((E × E) × (E × E)) ↦ T (P u)) hc).symm
  have hev_β : (fun x ↦ constraintOneForm (twoParticleLagrangian m lam)
      (twoParticleSolvfBar m lam) x ![Y]) =ᶠ[𝓝 u]
      fun x ↦ (-lam * twoParticleConstraint x) *
        (((fun z : E ↦ ⟪z, Y.1.1⟫_ℝ / ‖z‖ ^ 2) ∘ Prod.fst ∘ Prod.fst) x -
          ((fun z : E ↦ ⟪z, Y.1.2⟫_ℝ / ‖z‖ ^ 2) ∘ Prod.snd ∘ Prod.fst) x) := by
    filter_upwards [hnhds] with x hx
    rw [constraintOneForm_twoParticleSolvfBar hm hx]
    change ((-lam * twoParticleConstraint x) • twoParticleLogDiffForm x) ![Y] = _
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, twoParticleLogDiffForm_apply]; rfl
  have hη1 := (hasFDerivAt_invNormSq_inner hu'.1 Y.1.1).comp u
    ((hasFDerivAt_fst (𝕜 := ℝ)).comp u (hasFDerivAt_fst (𝕜 := ℝ)))
  have hη2 := (hasFDerivAt_invNormSq_inner hu'.2 Y.1.2).comp u
    ((hasFDerivAt_snd (𝕜 := ℝ)).comp u (hasFDerivAt_fst (𝕜 := ℝ)))
  have hprod := (hγd.hasFDerivAt.const_mul (-lam)).fun_mul (hη1.fun_sub hη2)
  have hterm1 : (fderiv ℝ (constraintOneForm (twoParticleLagrangian m lam)
      (twoParticleSolvfBar m lam)) u (P u)) ![Y] =
      (-lam * fderiv ℝ twoParticleConstraint u (P u)) * twoParticleLogDiffForm u ![Y] +
        (-lam * twoParticleConstraint u) *
          (-c₁ * (⟪u.1.1, Y.1.1⟫_ℝ / ‖u.1.1‖ ^ 2) +
            c₂ * (⟪u.1.2, Y.1.2⟫_ℝ / ‖u.1.2‖ ^ 2)) := by
    rw [hfd_eval, hev_β.fderiv_eq, hprod.fderiv, twoParticleLogDiffForm_apply]
    have hPu1 := hP_fst u hu
    simp only [add_apply, sub_apply, smul_apply, comp_apply, Function.comp_apply, coe_fst',
      coe_snd', innerSL_apply_apply, smul_eq_mul, hPu1, real_inner_smul_right,
      inner_radialUnit_self_right]
    rw [real_inner_comm Y.1.1 u.1.1, real_inner_comm Y.1.2 u.1.2]
    field_simp [hnq₁, hnq₂]; ring
  have hPfst_ev : (fun x ↦ (P x).1) =ᶠ[𝓝 u] fun x ↦ (c₁ • x.1.1, c₂ • x.1.2) := by
    filter_upwards [hnhds] with x hx using hP_fst x hx
  have hPfst_d : (fderiv ℝ P u Y).1 = (c₁ • Y.1.1, c₂ • Y.1.2) := by
    have h1 := ((fst ℝ (E × E) (E × E)).hasFDerivAt.comp u hPd.hasFDerivAt).fderiv
    have h2 : HasFDerivAt (fun x : (E × E) × (E × E) ↦ (c₁ • x.1.1, c₂ • x.1.2))
        (((c₁ • fst ℝ E E).prod (c₂ • snd ℝ E E)).comp (fst ℝ (E × E) (E × E))) u :=
      (((hasFDerivAt_fst (𝕜 := ℝ)).comp u (hasFDerivAt_fst (𝕜 := ℝ))).const_smul c₁).prodMk
        (((hasFDerivAt_snd (𝕜 := ℝ)).comp u (hasFDerivAt_fst (𝕜 := ℝ))).const_smul c₂)
    have h3 : fderiv ℝ (fun x ↦ (P x).1) u Y = (c₁ • Y.1.1, c₂ • Y.1.2) := by
      rw [hPfst_ev.fderiv_eq, h2.fderiv]; rfl
    exact (congr_arg (fun T : ((E × E) × (E × E)) →L[ℝ] (E × E) ↦ T Y) h1).symm.trans h3
  have hterm2 : constraintOneForm (twoParticleLagrangian m lam)
      (twoParticleSolvfBar m lam) u ![fderiv ℝ P u Y] =
      (-lam * twoParticleConstraint u) *
        (c₁ * (⟪u.1.1, Y.1.1⟫_ℝ / ‖u.1.1‖ ^ 2) -
          c₂ * (⟪u.1.2, Y.1.2⟫_ℝ / ‖u.1.2‖ ^ 2)) := by
    rw [constraintOneForm_twoParticleSolvfBar hm hu]
    change ((-lam * twoParticleConstraint u) • twoParticleLogDiffForm u) ![fderiv ℝ P u Y] = _
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, twoParticleLogDiffForm_apply, hPfst_d,
      real_inner_smul_right, real_inner_smul_right]
    ring
  rw [hterm1, hterm2]; ring

/-- `L_{P_{(+)}} β[X̄_L] = 0` on `twoParticleDomain` (line 2805–2806). -/
theorem lieDerivOneForm_twoParticleSymmPlus_beta {m lam : ℝ} (hm : m ≠ 0)
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) :
    lieDerivOneForm (twoParticleSymmPlus m lam)
        (constraintOneForm (twoParticleLagrangian m lam) (twoParticleSolvfBar m lam)) u = 0 := by
  rw [lieDerivOneForm_beta_of_scaling_fst (c₁ := 1) (c₂ := 1) hm
    ((contDiffOn_twoParticleSymmPlus m lam).differentiableOn (by simp))
    (fun x hx ↦ by rw [twoParticleSymmPlus_eq m lam hx]; simp) hu,
    fderiv_twoParticleConstraint_symmPlus m lam hu, mul_zero, zero_smul]

/-- `P_{(+)} ∈ Sym`: `twoParticleSymmPlus m lam` is a generalized Lie symmetry generator of
`twoParticleLagrangian m lam` on `twoParticleDomain` (lines 2805–2812). -/
theorem isSymmetryGeneratorOn_twoParticleSymmPlus {m lam : ℝ} (hm : m ≠ 0) :
    IsSymmetryGeneratorOn (twoParticleLagrangian (E := E) m lam) twoParticleDomain
      (twoParticleSolvfBar m lam) (twoParticleSymmPlus m lam) := by
  have hL3 : ContDiffOn ℝ 3 (twoParticleLagrangian (E := E) m lam) twoParticleDomain :=
    (contDiffOn_twoParticleLagrangian m lam).of_le (by simp)
  have hX1 : ContDiffOn ℝ 1 (twoParticleSolvfBar (E := E) m lam) twoParticleDomain :=
    (contDiffOn_twoParticleSolvfBar m lam).of_le (by simp)
  have hβ : DifferentiableOn ℝ
      (constraintOneForm (twoParticleLagrangian m lam) (twoParticleSolvfBar m lam))
      twoParticleDomain :=
    (contDiffOn_constraintOneForm (E := E × E) isOpen_twoParticleDomain hL3
      hX1).differentiableOn one_ne_zero
  refine isSymmetryGeneratorOn_iff.mpr ⟨isOpen_twoParticleDomain, hβ,
    isOmegaLBarKerSectionOn_twoParticleSymmPlus hm, fun u hu ↦ ?_⟩
  have huD := (mem_firstOrderConstraintSet_iff.mp hu).1
  rw [lieDerivOneForm_twoParticleSymmPlus_beta hm huD]
  have hev : (fun x ↦ constraintOneForm (twoParticleLagrangian m lam)
      (twoParticleSolvfBar m lam) x ![twoParticleSymmPlus m lam x]) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_twoParticleDomain.mem_nhds huD] with x hx
    have hx' := mem_twoParticleDomain_iff.mp hx
    rw [constraintOneForm_twoParticleSolvfBar hm hx]
    change ((-lam * twoParticleConstraint x) • twoParticleLogDiffForm x)
      ![twoParticleSymmPlus m lam x] = 0
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, twoParticleLogDiffForm_apply,
      twoParticleSymmPlus_eq m lam hx, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx'.1)),
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx'.2)), sub_self, mul_zero]
  ext v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  have hd : DifferentiableAt ℝ (fun x ↦ constraintOneForm (twoParticleLagrangian m lam)
      (twoParticleSolvfBar m lam) x ![twoParticleSymmPlus m lam x]) u :=
    hev.differentiableAt_iff.mpr (differentiableAt_const (0 : ℝ))
  rw [hv, extDeriv_zeroFormOfFun_apply hd, hev.fderiv_eq,
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u).fderiv]
  rfl

/-- Exact Lie derivative `L_{P_{(-)}} β[X̄_L]` on `twoParticleDomain` (repaired Eq. (142),
Erratum V.B.4). -/
theorem lieDerivOneForm_twoParticleSymmMinus_beta {m lam : ℝ} (hm : m ≠ 0)
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) :
    lieDerivOneForm (twoParticleSymmMinus m lam)
        (constraintOneForm (twoParticleLagrangian m lam) (twoParticleSolvfBar m lam)) u =
      ((4 * lam ^ 2 / m) * (1 - ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ ^ 2)) •
        (horizOneForm (pairInnerDual (‖u.1.1‖⁻¹ • radialUnit u.1.1) 0) -
          horizOneForm (pairInnerDual 0 (‖u.1.2‖⁻¹ • radialUnit u.1.2))) := by
  rw [lieDerivOneForm_beta_of_scaling_fst (c₁ := 1) (c₂ := -1) hm
    ((contDiffOn_twoParticleSymmMinus m lam).differentiableOn (by simp))
    (fun x hx ↦ by rw [twoParticleSymmMinus_eq m lam hx]; simp) hu,
    fderiv_twoParticleConstraint_symmMinus m lam hu]
  congr 1; ring

/-- `P_{(-)} ∉ Sym`: whenever `2 ≤ Module.finrank ℝ E`, `m ≠ 0`, and `lam ≠ 0`,
`twoParticleSymmMinus` fails `IsSymmetryGeneratorOn` at orthogonal unit positions
`((e₁, e₂), (0, 0)) ∈ P_L^{[1]}` (lines 2807–2812). -/
theorem not_isSymmetryGeneratorOn_twoParticleSymmMinus [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) {m lam : ℝ} (hm : m ≠ 0) (hlam : lam ≠ 0) :
    ¬ IsSymmetryGeneratorOn (twoParticleLagrangian (E := E) m lam) twoParticleDomain
        (twoParticleSolvfBar m lam) (twoParticleSymmMinus m lam) := by
  intro hsym
  let b := stdOrthonormalBasis ℝ E
  let e₁ : E := b ⟨0, by omega⟩
  let e₂ : E := b ⟨1, by omega⟩
  have he₁_norm : ‖e₁‖ = 1 := b.orthonormal.1 ⟨0, by omega⟩
  have he₂_norm : ‖e₂‖ = 1 := b.orthonormal.1 ⟨1, by omega⟩
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₁_norm; norm_num at he₁_norm
  have he₂_ne : e₂ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₂_norm; norm_num at he₂_norm
  have horth : ⟪e₁, e₂⟫_ℝ = 0 := b.orthonormal.2 (by simp : (⟨0, by omega⟩ : Fin _) ≠ ⟨1, by omega⟩)
  have hr₁ : radialUnit e₁ = e₁ := by rw [radialUnit_def, he₁_norm, inv_one, one_smul]
  have hr₂ : radialUnit e₂ = e₂ := by rw [radialUnit_def, he₂_norm, inv_one, one_smul]
  let u : (E × E) × (E × E) := ((e₁, e₂), (0, 0))
  have huD : u ∈ twoParticleDomain := mem_twoParticleDomain_iff.mpr ⟨he₁_ne, he₂_ne⟩
  have huP1 : u ∈ firstOrderConstraintSet (twoParticleLagrangian m lam) twoParticleDomain :=
    (mem_firstOrderConstraintSet_twoParticleLagrangian_iff hm hlam).mpr ⟨huD, by simp [u]⟩
  have heq := (isSymmetryGeneratorOn_iff.mp hsym).2.2.2 u huP1
  let Y : (E × E) × (E × E) := ((e₁, 0), (0, 0))
  have hev_iP : (fun x ↦ constraintOneForm (twoParticleLagrangian m lam)
      (twoParticleSolvfBar m lam) x ![twoParticleSymmMinus m lam x]) =ᶠ[𝓝 u]
      fun x ↦ -2 * lam * twoParticleConstraint x := by
    filter_upwards [isOpen_twoParticleDomain.mem_nhds huD] with x hx
    have hx' := mem_twoParticleDomain_iff.mp hx
    rw [constraintOneForm_twoParticleSolvfBar hm hx]
    change ((-lam * twoParticleConstraint x) • twoParticleLogDiffForm x)
      ![twoParticleSymmMinus m lam x] = _
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, twoParticleLogDiffForm_apply,
      twoParticleSymmMinus_eq m lam hx, inner_neg_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx'.1)),
      neg_div, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx'.2))]
    ring
  have hd_iP : DifferentiableAt ℝ (fun x ↦ constraintOneForm (twoParticleLagrangian m lam)
      (twoParticleSolvfBar m lam) x ![twoParticleSymmMinus m lam x]) u :=
    hev_iP.differentiableAt_iff.mpr
      (((contDiffOn_twoParticleConstraint.contDiffAt
        (isOpen_twoParticleDomain.mem_nhds huD)).differentiableAt (by simp)).const_mul (-2 * lam))
  have hrhs : extDeriv (zeroFormOfFun fun x ↦ constraintOneForm (twoParticleLagrangian m lam)
      (twoParticleSolvfBar m lam) x ![twoParticleSymmMinus m lam x]) u ![Y] = 0 := by
    rw [extDeriv_zeroFormOfFun_apply hd_iP, Matrix.cons_val_zero, hev_iP.fderiv_eq,
      fderiv_const_mul ((contDiffOn_twoParticleConstraint.contDiffAt
        (isOpen_twoParticleDomain.mem_nhds huD)).differentiableAt (by simp)),
      smul_apply, smul_eq_mul, fderiv_twoParticleConstraint_apply huD]
    simp [u, Y]
  have hlhs : lieDerivOneForm (twoParticleSymmMinus m lam)
      (constraintOneForm (twoParticleLagrangian m lam) (twoParticleSolvfBar m lam)) u ![Y] =
      4 * lam ^ 2 / m := by
    rw [lieDerivOneForm_twoParticleSymmMinus_beta hm huD]
    change (((4 * lam ^ 2 / m) * (1 - ⟪radialUnit e₁, radialUnit e₂⟫_ℝ ^ 2)) •
      twoParticleLogDiffForm u) ![Y] = _
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, twoParticleLogDiffForm_apply]
    simp only [u, Y, hr₁, hr₂, horth, real_inner_self_eq_norm_sq, he₁_norm, inner_zero_right]
    ring
  have hzero : 4 * lam ^ 2 / m = 0 := by
    have hval := congr_arg (fun η : ((E × E) × (E × E)) [⋀^Fin 1]→L[ℝ] ℝ ↦ η ![Y]) heq
    rw [hlhs, hrhs] at hval; exact hval
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hlam)) hm hzero

/-- **Note V.B.4** (Eq. (142), lines 2808–2809): on `EuclideanSpace ℝ (Fin 2)` with `m = 1`,
`lam = 1`,
`u = (((1, 0), (0, 1)), (0, 0))`, and `Y = (((1, 0), (0, 0)), (0, 0))`, the true evaluation
`(L_{P_{(-)}} β[X̄_L])_u(Y)` equals `+4`, whereas the printed scalar
`-(4 λ / m)(1 - (q̂₁ · q̂₂)²)` equals `-4 ≠ +4` (missing both a factor of `-λ` and the 1-form
`‖q₁‖⁻¹ q̂₁ · dq₁ - ‖q₂‖⁻¹ q̂₂ · dq₂`). -/
theorem lieDerivOneForm_twoParticleSymmMinus_typo_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let e₁ : E := !₂[1, 0]
    let e₂ : E := !₂[0, 1]
    let u : (E × E) × (E × E) := ((e₁, e₂), (0, 0))
    let Y : (E × E) × (E × E) := ((e₁, 0), (0, 0))
    let printedScalar : ℝ := -(4 * 1 / 1 : ℝ) * (1 - ⟪radialUnit e₁, radialUnit e₂⟫_ℝ ^ 2)
    lieDerivOneForm (twoParticleSymmMinus 1 1)
        (constraintOneForm (twoParticleLagrangian 1 1) (twoParticleSolvfBar 1 1)) u ![Y] = 4 ∧
    printedScalar = -4 ∧
    lieDerivOneForm (twoParticleSymmMinus 1 1)
        (constraintOneForm (twoParticleLagrangian 1 1) (twoParticleSolvfBar 1 1)) u ![Y] ≠
      printedScalar := by
  intro E e₁ e₂ u Y printedScalar
  have he₁_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [e₁]
    nlinarith [norm_nonneg e₁]
  have he₂_norm : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [e₂]
    nlinarith [norm_nonneg e₂]
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₁_norm; norm_num at he₁_norm
  have he₂_ne : e₂ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₂_norm; norm_num at he₂_norm
  have hr₁ : radialUnit e₁ = e₁ := by rw [radialUnit_def, he₁_norm, inv_one, one_smul]
  have hr₂ : radialUnit e₂ = e₂ := by rw [radialUnit_def, he₂_norm, inv_one, one_smul]
  have horth : ⟪e₁, e₂⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [e₁, e₂]
  have huD : u ∈ twoParticleDomain := mem_twoParticleDomain_iff.mpr ⟨he₁_ne, he₂_ne⟩
  have hlhs : lieDerivOneForm (twoParticleSymmMinus 1 1)
      (constraintOneForm (twoParticleLagrangian 1 1) (twoParticleSolvfBar 1 1)) u ![Y] = 4 := by
    rw [lieDerivOneForm_twoParticleSymmMinus_beta one_ne_zero huD]
    change (((4 * 1 ^ 2 / 1 : ℝ) * (1 - ⟪radialUnit e₁, radialUnit e₂⟫_ℝ ^ 2)) •
      twoParticleLogDiffForm u) ![Y] = 4
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, twoParticleLogDiffForm_apply]
    simp only [u, Y, hr₁, hr₂, horth, real_inner_self_eq_norm_sq, he₁_norm, inner_zero_right]
    norm_num
  have hpr : printedScalar = -4 := by
    dsimp only [printedScalar]; rw [hr₁, hr₂, horth]; norm_num
  exact ⟨hlhs, hpr, by rw [hlhs, hpr]; norm_num⟩

end LieDerivativeBetaAndSymmetryAlgebra

end Papers.arxiv_2006_02614
