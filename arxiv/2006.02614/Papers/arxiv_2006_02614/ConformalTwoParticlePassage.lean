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

public import Papers.arxiv_2006_02614.ConformalTwoParticleHamiltonian

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Two-Particle Conformal System `S₂`: Canonical Hamiltonian Passage and Errata V.B.5–V.B.7

Formalization of the first part of the canonical Hamiltonian passage of Section V.B
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`, lines 2814–2889) of `arXiv:2006.02614v1`,
continuing `ConformalTwoParticle` and `ConformalTwoParticleHamiltonian`: auxiliary momentum vectors
`L₁, L₂`, canonical Hamiltonian `H_C`, projected first-order constraint `γ^{[1]}`, primary
constraints `γ^{[0]}_{(±)}`, exact Legendre image `FL(twoParticleDomain)`, pushforwards
`d(FL)(P_{(±)}) = X_{γ^{[0]}_{(±)}}`, `X_{H_C}` vs. `d(FL)(X̄_L)`, and Errata V.B.5–V.B.7(a),
under standard Lean axioms. The total Hamiltonian `H_T`, stability multiplier `u^{(-)}`, Poisson
brackets, Errata V.B.7–V.B.8, and Euclidean witness continue in `ConformalTwoParticleTotalHam`.

## Main declarations

- **Momenta, `L₁, L₂`, `H_C`, `γ^{[1]}`, and Erratum V.B.5**: `twoParticleMomDualVec₁`,
  `twoParticleMomDualVec₂`, `twoParticleLVec₁`, `twoParticleLVec₂`, `twoParticleHamC`,
  `twoParticleConstraintHam`, `twoParticleLVec₁_linearLegendreMap`,
  `twoParticleLVec₂_linearLegendreMap`, `twoParticleHamC_comp_linearLegendreMap`,
  `twoParticleConstraintHam_comp_linearLegendreMap`, `twoParticleHamC_printed_counterexample`.
- **Primary constraints `γ^{[0]}_{(±)}`, Legendre image, `d(FL)(P_{(±)})`, and Erratum V.B.6**:
  `twoParticlePrimaryConstraintPlus`, `twoParticlePrimaryConstraintMinus`,
  `image_linearLegendreMap_twoParticleLagrangian`,
  `hamiltonianVectorField_twoParticlePrimaryConstraintPlus`,
  `hamiltonianVectorField_twoParticlePrimaryConstraintMinus`,
  `fderiv_linearLegendreMap_twoParticleSymmPlus`, `fderiv_linearLegendreMap_twoParticleSymmMinus`,
  `twoParticlePrimaryConstraintMinus_and_projSymm_typo_counterexample`.
- **`X_{H_C}`, `d(FL)(X̄_L)`, and Erratum V.B.7(a)**: `hamiltonianVectorField_twoParticleHamC`,
  `fderiv_linearLegendreMap_twoParticleSolvfBar_sub_hamiltonianVectorField`,
  `hamiltonianVectorField_twoParticleHamC_eq_pushforward_iff`.

## Source correspondence

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`), Section V.B
(lines 2814–2889).

## Formalization notes

- **Erratum V.B.5** (line 2824): printed `H_C = |q₁|² L₁²/(2m) + |q₂|² L₂²/(2m)` has spurious
  factors `|q₁|²`, `|q₂|²`; the sharp canonical Hamiltonian satisfying `H_C ∘ FL = E₂` is
  `H_C = (‖L₁‖² + ‖L₂‖²) / (2m)`, refuted by `twoParticleHamC_printed_counterexample`.
- **Erratum V.B.6** (lines 2836–2862): (a) printed `P_{(±)}` writes unit vectors `q̂₁, q̂₂` instead
  of `q₁, q₂` in the position components; (b) printed `π_{(-)}` and `γ^{[0]}_{(-)}` write
  `q₁·p₁ - q₂·p₂ + λ (q̂₁·q̂₂)` instead of `q₁·p₁ - q₂·p₂ + 2 λ (q̂₁·q̂₂)`, refuted by
  `twoParticlePrimaryConstraintMinus_and_projSymm_typo_counterexample`.
- **Erratum V.B.7(a)** (lines 2866–2888): `d(FL)(X̄_L)` equals `X_{H_C}` on `FL(P_L)` iff
  `lam * γ^{[1]} = 0`, established by
  `fderiv_linearLegendreMap_twoParticleSolvfBar_sub_hamiltonianVectorField` and
  `hamiltonianVectorField_twoParticleHamC_eq_pushforward_iff`.
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped InnerProductSpace Topology ContDiff

/-! ### 1. Auxiliary Momenta `L₁, L₂`, Canonical Hamiltonian `H_C`, and Erratum V.B.5 -/

section CanonicalHamiltonianAndErratumVB5

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First momentum vector extracted from `p : StrongDual ℝ (E × E)` via Riesz duality. -/
noncomputable def twoParticleMomDualVec₁ [CompleteSpace E] : StrongDual ℝ (E × E) →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inl ℝ E E))

/-- Second momentum vector extracted from `p : StrongDual ℝ (E × E)` via Riesz duality. -/
noncomputable def twoParticleMomDualVec₂ [CompleteSpace E] : StrongDual ℝ (E × E) →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inr ℝ E E))

private theorem twoParticleMomDualVec₁_def [CompleteSpace E] (p : StrongDual ℝ (E × E)) :
    twoParticleMomDualVec₁ p =
      (InnerProductSpace.toDual ℝ E).symm (p.comp (ContinuousLinearMap.inl ℝ E E)) := by
  rfl

private theorem twoParticleMomDualVec₂_def [CompleteSpace E] (p : StrongDual ℝ (E × E)) :
    twoParticleMomDualVec₂ p =
      (InnerProductSpace.toDual ℝ E).symm (p.comp (ContinuousLinearMap.inr ℝ E E)) := by
  rfl

@[simp, grind =]
theorem inner_twoParticleMomDualVec₁ [CompleteSpace E] (p : StrongDual ℝ (E × E)) (w : E) :
    ⟪twoParticleMomDualVec₁ p, w⟫_ℝ = p (w, 0) := by
  rw [twoParticleMomDualVec₁_def, InnerProductSpace.toDual_symm_apply]; rfl

@[simp, grind =]
theorem inner_twoParticleMomDualVec₂ [CompleteSpace E] (p : StrongDual ℝ (E × E)) (w : E) :
    ⟪twoParticleMomDualVec₂ p, w⟫_ℝ = p (0, w) := by
  rw [twoParticleMomDualVec₂_def, InnerProductSpace.toDual_symm_apply]; rfl

@[simp, grind =]
theorem pairInnerDual_twoParticleMomDualVec [CompleteSpace E] (p : StrongDual ℝ (E × E)) :
    pairInnerDual (twoParticleMomDualVec₁ p) (twoParticleMomDualVec₂ p) = p := by
  refine ContinuousLinearMap.ext fun ⟨w₁, w₂⟩ ↦ ?_
  rw [pairInnerDual_apply, inner_twoParticleMomDualVec₁, inner_twoParticleMomDualVec₂,
    ← map_add, Prod.mk_add_mk, add_zero, zero_add]

@[simp, grind =]
theorem twoParticleMomDualVec₁_pairInnerDual [CompleteSpace E] (p₁ p₂ : E) :
    twoParticleMomDualVec₁ (pairInnerDual p₁ p₂) = p₁ := by
  apply ext_inner_right ℝ; intro w
  rw [inner_twoParticleMomDualVec₁, pairInnerDual_apply, inner_zero_right, add_zero]

@[simp, grind =]
theorem twoParticleMomDualVec₂_pairInnerDual [CompleteSpace E] (p₁ p₂ : E) :
    twoParticleMomDualVec₂ (pairInnerDual p₁ p₂) = p₂ := by
  apply ext_inner_right ℝ; intro w
  rw [inner_twoParticleMomDualVec₂, pairInnerDual_apply, inner_zero_right, zero_add]

/-- Auxiliary vector `L₁ = ‖q₁‖ p₁ + (λ / 2) τ(q₁) q̂₂` on cotangent space (Eq. (144)). -/
noncomputable def twoParticleLVec₁ [CompleteSpace E] (lam : ℝ)
    (s : (E × E) × StrongDual ℝ (E × E)) : E :=
  ‖s.1.1‖ • twoParticleMomDualVec₁ s.2 +
    (lam / 2) • conformalTensor s.1.1 (radialUnit s.1.2)

theorem twoParticleLVec₁_def [CompleteSpace E] (lam : ℝ)
    (s : (E × E) × StrongDual ℝ (E × E)) :
    twoParticleLVec₁ lam s =
      ‖s.1.1‖ • twoParticleMomDualVec₁ s.2 +
        (lam / 2) • conformalTensor s.1.1 (radialUnit s.1.2) := by
  rfl

@[simp, grind =]
theorem twoParticleLVec₁_apply [CompleteSpace E] (lam : ℝ) (q₁ q₂ : E)
    (p : StrongDual ℝ (E × E)) :
    twoParticleLVec₁ lam ((q₁, q₂), p) =
      ‖q₁‖ • twoParticleMomDualVec₁ p + (lam / 2) • conformalTensor q₁ (radialUnit q₂) := by
  rfl

/-- Auxiliary vector `L₂ = ‖q₂‖ p₂ - (λ / 2) τ(q₂) q̂₁` on cotangent space (Eq. (144)). -/
noncomputable def twoParticleLVec₂ [CompleteSpace E] (lam : ℝ)
    (s : (E × E) × StrongDual ℝ (E × E)) : E :=
  ‖s.1.2‖ • twoParticleMomDualVec₂ s.2 -
    (lam / 2) • conformalTensor s.1.2 (radialUnit s.1.1)

theorem twoParticleLVec₂_def [CompleteSpace E] (lam : ℝ)
    (s : (E × E) × StrongDual ℝ (E × E)) :
    twoParticleLVec₂ lam s =
      ‖s.1.2‖ • twoParticleMomDualVec₂ s.2 -
        (lam / 2) • conformalTensor s.1.2 (radialUnit s.1.1) := by
  rfl

@[simp, grind =]
theorem twoParticleLVec₂_apply [CompleteSpace E] (lam : ℝ) (q₁ q₂ : E)
    (p : StrongDual ℝ (E × E)) :
    twoParticleLVec₂ lam ((q₁, q₂), p) =
      ‖q₂‖ • twoParticleMomDualVec₂ p - (lam / 2) • conformalTensor q₂ (radialUnit q₁) := by
  rfl

/-- Canonical Hamiltonian `H_C = ‖L₁‖² / (2m) + ‖L₂‖² / (2m)` (repaired line 2824). -/
noncomputable def twoParticleHamC [CompleteSpace E] (m lam : ℝ)
    (s : (E × E) × StrongDual ℝ (E × E)) : ℝ :=
  ‖twoParticleLVec₁ lam s‖ ^ 2 / (2 * m) + ‖twoParticleLVec₂ lam s‖ ^ 2 / (2 * m)

theorem twoParticleHamC_def [CompleteSpace E] (m lam : ℝ)
    (s : (E × E) × StrongDual ℝ (E × E)) :
    twoParticleHamC m lam s =
      ‖twoParticleLVec₁ lam s‖ ^ 2 / (2 * m) + ‖twoParticleLVec₂ lam s‖ ^ 2 / (2 * m) := by
  rfl

@[simp, grind =]
theorem twoParticleHamC_apply [CompleteSpace E] (m lam : ℝ) (q₁ q₂ : E)
    (p : StrongDual ℝ (E × E)) :
    twoParticleHamC m lam ((q₁, q₂), p) =
      ‖twoParticleLVec₁ lam ((q₁, q₂), p)‖ ^ 2 / (2 * m) +
        ‖twoParticleLVec₂ lam ((q₁, q₂), p)‖ ^ 2 / (2 * m) := by
  rfl

/-- Projected first-order constraint `γ^{[1]}(q, p) = (⟪q̂₁, L₂⟫ + ⟪q̂₂, L₁⟫) / m`
(lines 2831–2833). -/
noncomputable def twoParticleConstraintHam [CompleteSpace E] (m lam : ℝ)
    (s : (E × E) × StrongDual ℝ (E × E)) : ℝ :=
  (⟪radialUnit s.1.1, twoParticleLVec₂ lam s⟫_ℝ +
    ⟪radialUnit s.1.2, twoParticleLVec₁ lam s⟫_ℝ) / m

theorem twoParticleConstraintHam_def [CompleteSpace E] (m lam : ℝ)
    (s : (E × E) × StrongDual ℝ (E × E)) :
    twoParticleConstraintHam m lam s =
      (⟪radialUnit s.1.1, twoParticleLVec₂ lam s⟫_ℝ +
        ⟪radialUnit s.1.2, twoParticleLVec₁ lam s⟫_ℝ) / m := by
  rfl

@[simp, grind =]
theorem twoParticleConstraintHam_apply [CompleteSpace E] (m lam : ℝ) (q₁ q₂ : E)
    (p : StrongDual ℝ (E × E)) :
    twoParticleConstraintHam m lam ((q₁, q₂), p) =
      (⟪radialUnit q₁, twoParticleLVec₂ lam ((q₁, q₂), p)⟫_ℝ +
        ⟪radialUnit q₂, twoParticleLVec₁ lam ((q₁, q₂), p)⟫_ℝ) / m := by
  rfl

theorem twoParticleLVec₁_linearLegendreMap [CompleteSpace E] (m lam : ℝ)
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) :
    twoParticleLVec₁ lam (linearLegendreMap (twoParticleLagrangian m lam) u) =
      (m / ‖u.1.1‖) • angularProj u.1.1 u.2.1 := by
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr (mem_twoParticleDomain_iff.mp hu).1
  rw [twoParticleLVec₁_def, linearLegendreMap_fst, linearLegendreMap_twoParticleLagrangian_snd,
    twoParticleMomDualVec₁_pairInnerDual, twoParticleMomVec₁_def, smul_sub, smul_smul, smul_smul,
    show ‖u.1.1‖ * (m / ‖u.1.1‖ ^ 2) = m / ‖u.1.1‖ by field_simp [hnq₁],
    show ‖u.1.1‖ * (lam / (2 * ‖u.1.1‖)) = lam / 2 by field_simp [hnq₁], sub_add_cancel]

theorem twoParticleLVec₂_linearLegendreMap [CompleteSpace E] (m lam : ℝ)
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) :
    twoParticleLVec₂ lam (linearLegendreMap (twoParticleLagrangian m lam) u) =
      (m / ‖u.1.2‖) • angularProj u.1.2 u.2.2 := by
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr (mem_twoParticleDomain_iff.mp hu).2
  rw [twoParticleLVec₂_def, linearLegendreMap_fst, linearLegendreMap_twoParticleLagrangian_snd,
    twoParticleMomDualVec₂_pairInnerDual, twoParticleMomVec₂_def, smul_add, smul_smul, smul_smul,
    show ‖u.1.2‖ * (m / ‖u.1.2‖ ^ 2) = m / ‖u.1.2‖ by field_simp [hnq₂],
    show ‖u.1.2‖ * (lam / (2 * ‖u.1.2‖)) = lam / 2 by field_simp [hnq₂], add_sub_cancel_right]

/-- Pullback identity `H_C(FL u) = E₂(u)` on `twoParticleDomain` (repaired line 2824). -/
theorem twoParticleHamC_comp_linearLegendreMap [CompleteSpace E] {m : ℝ} (hm : m ≠ 0) (lam : ℝ)
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) :
    twoParticleHamC m lam (linearLegendreMap (twoParticleLagrangian m lam) u) =
      lagrangianLinearEnergy (twoParticleLagrangian m lam) u := by
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr (mem_twoParticleDomain_iff.mp hu).1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr (mem_twoParticleDomain_iff.mp hu).2
  rw [twoParticleHamC_def, twoParticleLVec₁_linearLegendreMap m lam hu,
    twoParticleLVec₂_linearLegendreMap m lam hu, lagrangianLinearEnergy_twoParticleLagrangian,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    norm_angularProj_sq, norm_angularProj_sq]
  field_simp [hm, hnq₁, hnq₂]

/-- Pullback identity `γ^{[1]}(FL u) = twoParticleConstraint u` (lines 2831–2833). -/
theorem twoParticleConstraintHam_comp_linearLegendreMap [CompleteSpace E] {m : ℝ} (hm : m ≠ 0)
    (lam : ℝ) {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) :
    twoParticleConstraintHam m lam (linearLegendreMap (twoParticleLagrangian m lam) u) =
      twoParticleConstraint u := by
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr (mem_twoParticleDomain_iff.mp hu).1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr (mem_twoParticleDomain_iff.mp hu).2
  rw [twoParticleConstraintHam_def, linearLegendreMap_fst,
    twoParticleLVec₁_linearLegendreMap m lam hu, twoParticleLVec₂_linearLegendreMap m lam hu,
    twoParticleConstraint_def, real_inner_smul_right, real_inner_smul_right]
  field_simp [hm, hnq₁, hnq₂]; ring

/-- **Erratum V.B.5** (line 2824): on `EuclideanSpace ℝ (Fin 2)` with `m = 1`, `lam = 1`,
`q₁ = (2, 0)`, `q₂ = (0, 2)`, `v₁ = (0, 2)`, `v₂ = (0, 0)`, the true energy and canonical
Hamiltonian equal `1 / 2`, whereas the printed `‖q₁‖² ‖L₁‖² / (2m) + ‖q₂‖² ‖L₂‖² / (2m)` equals
`2 ≠ 1 / 2`. -/
theorem twoParticleHamC_printed_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let q₁ : E := !₂[2, 0]
    let q₂ : E := !₂[0, 2]
    let v₁ : E := !₂[0, 2]
    let v₂ : E := !₂[0, 0]
    let u : (E × E) × (E × E) := ((q₁, q₂), (v₁, v₂))
    let s := linearLegendreMap (twoParticleLagrangian 1 1) u
    let H_C_printed : ℝ :=
      ‖s.1.1‖ ^ 2 * ‖twoParticleLVec₁ 1 s‖ ^ 2 / (2 * 1) +
        ‖s.1.2‖ ^ 2 * ‖twoParticleLVec₂ 1 s‖ ^ 2 / (2 * 1)
    u ∈ twoParticleDomain ∧
    lagrangianLinearEnergy (twoParticleLagrangian 1 1) u = 1 / 2 ∧
    twoParticleHamC 1 1 s = 1 / 2 ∧
    H_C_printed = 2 ∧
    H_C_printed ≠ lagrangianLinearEnergy (twoParticleLagrangian 1 1) u := by
  intro E q₁ q₂ v₁ v₂ u s H_C_printed
  have hq₁_ne : q₁ ≠ 0 := fun h ↦ by simpa [q₁] using congr_arg (fun x : E ↦ x 0) h
  have hq₂_ne : q₂ ≠ 0 := fun h ↦ by simpa [q₂] using congr_arg (fun x : E ↦ x 1) h
  have hu : u ∈ twoParticleDomain := mem_twoParticleDomain_iff.mpr ⟨hq₁_ne, hq₂_ne⟩
  have hnq₁ : ‖q₁‖ = 2 := by
    have hsq : ‖q₁‖ ^ 2 = 4 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [q₁]
    nlinarith [norm_nonneg q₁]
  have hr₁ : radialUnit q₁ = !₂[1, 0] := by
    rw [radialUnit_def, hnq₁]; ext i; fin_cases i
    · change (2 : ℝ)⁻¹ * 2 = 1; norm_num
    · change (2 : ℝ)⁻¹ * 0 = 0; norm_num
  have hp₁v₁ : angularProj q₁ v₁ = v₁ := (angularProj_eq_self_iff q₁ v₁).mpr (by
    rw [hr₁, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [v₁])
  have hv₁_sq : ⟪v₁, v₁⟫_ℝ = 4 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [v₁]
  have hE : lagrangianLinearEnergy (twoParticleLagrangian 1 1) u = 1 / 2 := by
    rw [lagrangianLinearEnergy_twoParticleLagrangian]
    simp only [u, hp₁v₁, hnq₁, hv₁_sq, show v₂ = 0 by ext i; fin_cases i <;> simp [v₂],
      map_zero, inner_zero_left]
    norm_num
  have hHC : twoParticleHamC 1 1 s = 1 / 2 :=
    (twoParticleHamC_comp_linearLegendreMap one_ne_zero 1 hu).trans hE
  have hL₁ : ‖twoParticleLVec₁ 1 s‖ ^ 2 = 1 := by
    rw [show s = linearLegendreMap (twoParticleLagrangian 1 1) u from rfl,
      twoParticleLVec₁_linearLegendreMap 1 1 hu]
    simp only [u, hp₁v₁, hnq₁, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← real_inner_self_eq_norm_sq, hv₁_sq]
    norm_num
  have hL₂ : ‖twoParticleLVec₂ 1 s‖ ^ 2 = 0 := by
    rw [show s = linearLegendreMap (twoParticleLagrangian 1 1) u from rfl,
      twoParticleLVec₂_linearLegendreMap 1 1 hu]
    simp [u, show v₂ = 0 by ext i; fin_cases i <;> simp [v₂]]
  have hs1 : s.1 = (q₁, q₂) := linearLegendreMap_fst (twoParticleLagrangian 1 1) u
  have hpr : H_C_printed = 2 := by
    dsimp only [H_C_printed]
    rw [hL₁, hL₂, hs1, hnq₁]
    norm_num
  exact ⟨hu, hE, hHC, hpr, by rw [hpr, hE]; norm_num⟩

end CanonicalHamiltonianAndErratumVB5

/-- Sign-flipping map `(dq₁, dq₂) ↦ (dq₁, -dq₂)` on `E × E`. -/
noncomputable def twoParticleNegSndCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × E) →L[ℝ] (E × E) :=
  (ContinuousLinearMap.fst ℝ E E).prod (-(ContinuousLinearMap.snd ℝ E E))

@[simp, grind =]
theorem twoParticleNegSndCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q₁ q₂ : E) :
    twoParticleNegSndCLM E (q₁, q₂) = (q₁, -q₂) := by
  rfl

private theorem hasFDerivAt_radialUnit_cotangent_fst {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : (E × E) × StrongDual ℝ (E × E)} (hq₁ : s.1.1 ≠ 0) :
    HasFDerivAt (fun x : (E × E) × StrongDual ℝ (E × E) ↦ radialUnit x.1.1)
      ((‖s.1.1‖⁻¹ • angularProj s.1.1).comp
        ((ContinuousLinearMap.fst ℝ E E).comp
          (ContinuousLinearMap.fst ℝ (E × E) (StrongDual ℝ (E × E))))) s :=
  (hasFDerivAt_radialUnit hq₁).comp s
    ((hasFDerivAt_fst (𝕜 := ℝ)).comp s (hasFDerivAt_fst (𝕜 := ℝ)))

private theorem hasFDerivAt_radialUnit_cotangent_snd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : (E × E) × StrongDual ℝ (E × E)} (hq₂ : s.1.2 ≠ 0) :
    HasFDerivAt (fun x : (E × E) × StrongDual ℝ (E × E) ↦ radialUnit x.1.2)
      ((‖s.1.2‖⁻¹ • angularProj s.1.2).comp
        ((ContinuousLinearMap.snd ℝ E E).comp
          (ContinuousLinearMap.fst ℝ (E × E) (StrongDual ℝ (E × E))))) s :=
  (hasFDerivAt_radialUnit hq₂).comp s
    ((hasFDerivAt_snd (𝕜 := ℝ)).comp s (hasFDerivAt_fst (𝕜 := ℝ)))

/-! ### 2. Primary Constraints `γ^{[0]}_{(±)}`, Legendre Image, `d(FL)(P_{(±)})`, Erratum V.B.6 -/

section PrimaryConstraintsAndErratumVB6

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First primary Hamiltonian constraint `γ^{[0]}_{(+)}(q₁, q₂, p) = p(q₁, q₂) = q₁·p₁ + q₂·p₂`
(line 2860–2861). -/
def twoParticlePrimaryConstraintPlus (s : (E × E) × StrongDual ℝ (E × E)) : ℝ :=
  s.2 s.1

theorem twoParticlePrimaryConstraintPlus_def (s : (E × E) × StrongDual ℝ (E × E)) :
    twoParticlePrimaryConstraintPlus s = s.2 s.1 := by
  rfl

@[simp, grind =]
theorem twoParticlePrimaryConstraintPlus_apply (q₁ q₂ : E) (p : StrongDual ℝ (E × E)) :
    twoParticlePrimaryConstraintPlus ((q₁, q₂), p) = p (q₁, q₂) := by
  rfl

/-- Second primary Hamiltonian constraint `γ^{[0]}_{(-)} = q₁·p₁ - q₂·p₂ + 2 λ (q̂₁ · q̂₂)`
(repaired lines 2858–2862, restoring the factor of `2` required on `FL(twoParticleDomain)`). -/
noncomputable def twoParticlePrimaryConstraintMinus (lam : ℝ)
    (s : (E × E) × StrongDual ℝ (E × E)) : ℝ :=
  s.2 (s.1.1, -s.1.2) + 2 * lam * ⟪radialUnit s.1.1, radialUnit s.1.2⟫_ℝ

theorem twoParticlePrimaryConstraintMinus_def (lam : ℝ)
    (s : (E × E) × StrongDual ℝ (E × E)) :
    twoParticlePrimaryConstraintMinus lam s =
      s.2 (s.1.1, -s.1.2) + 2 * lam * ⟪radialUnit s.1.1, radialUnit s.1.2⟫_ℝ := by
  rfl

@[simp, grind =]
theorem twoParticlePrimaryConstraintMinus_apply (lam : ℝ) (q₁ q₂ : E)
    (p : StrongDual ℝ (E × E)) :
    twoParticlePrimaryConstraintMinus lam ((q₁, q₂), p) =
      p (q₁, -q₂) + 2 * lam * ⟪radialUnit q₁, radialUnit q₂⟫_ℝ := by
  rfl

/-- Characterization of the radial components of `L₁, L₂` via `γ^{[0]}_{(±)}`. -/
theorem inner_radialUnit_twoParticleLVec_eq_zero_iff [CompleteSpace E] (lam : ℝ)
    (s : (E × E) × StrongDual ℝ (E × E)) :
    (⟪radialUnit s.1.1, twoParticleLVec₁ lam s⟫_ℝ = 0 ∧
      ⟪radialUnit s.1.2, twoParticleLVec₂ lam s⟫_ℝ = 0) ↔
    (twoParticlePrimaryConstraintPlus s = 0 ∧
      twoParticlePrimaryConstraintMinus lam s = 0) := by
  have h1 : ⟪radialUnit s.1.1, twoParticleLVec₁ lam s⟫_ℝ =
      s.2 (s.1.1, 0) + lam * ⟪radialUnit s.1.1, radialUnit s.1.2⟫_ℝ := by
    rw [twoParticleLVec₁_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (twoParticleMomDualVec₁ s.2) (radialUnit s.1.1),
      inner_twoParticleMomDualVec₁, ← smul_eq_mul, ← map_smul, Prod.smul_mk, smul_zero,
      norm_smul_radialUnit s.1.1, ← inner_conformalTensor_left,
      conformalTensor_radialUnit s.1.1, real_inner_smul_left]
    ring
  have h2 : ⟪radialUnit s.1.2, twoParticleLVec₂ lam s⟫_ℝ =
      s.2 (0, s.1.2) - lam * ⟪radialUnit s.1.1, radialUnit s.1.2⟫_ℝ := by
    rw [twoParticleLVec₂_def, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (twoParticleMomDualVec₂ s.2) (radialUnit s.1.2),
      inner_twoParticleMomDualVec₂, ← smul_eq_mul, ← map_smul, Prod.smul_mk, smul_zero,
      norm_smul_radialUnit s.1.2, ← inner_conformalTensor_left,
      conformalTensor_radialUnit s.1.2, real_inner_smul_left,
      real_inner_comm (radialUnit s.1.2) (radialUnit s.1.1)]
    ring
  have hp : twoParticlePrimaryConstraintPlus s = s.2 (s.1.1, 0) + s.2 (0, s.1.2) := by
    rw [twoParticlePrimaryConstraintPlus_def, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hm : twoParticlePrimaryConstraintMinus lam s =
      s.2 (s.1.1, 0) - s.2 (0, s.1.2) + 2 * lam * ⟪radialUnit s.1.1, radialUnit s.1.2⟫_ℝ := by
    rw [twoParticlePrimaryConstraintMinus_def]
    have hsplit : (s.1.1, -s.1.2) = (s.1.1, (0 : E)) - ((0 : E), s.1.2) := by
      ext <;> simp
    rw [hsplit, map_sub]
  rw [h1, h2, hp, hm]
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

/-- Exact Legendre image / primary constraint locus
`FL(twoParticleDomain) = {s | q₁ ≠ 0 ∧ q₂ ≠ 0 ∧ γ^{[0]}_{(+)} = 0 ∧ γ^{[0]}_{(-)} = 0}`. -/
theorem image_linearLegendreMap_twoParticleLagrangian [CompleteSpace E] {m : ℝ} (hm : m ≠ 0)
    (lam : ℝ) :
    linearLegendreMap (twoParticleLagrangian (E := E) m lam) '' twoParticleDomain =
      {s : (E × E) × StrongDual ℝ (E × E) |
        s.1.1 ≠ 0 ∧ s.1.2 ≠ 0 ∧
        twoParticlePrimaryConstraintPlus s = 0 ∧
        twoParticlePrimaryConstraintMinus lam s = 0} := by
  ext ⟨⟨q₁, q₂⟩, p⟩; refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, hFL⟩
    have hu' := mem_twoParticleDomain_iff.mp hu
    have hq₁ : q₁ = u.1.1 := by
      have h := congr_arg (fun x ↦ x.1.1) hFL.symm
      rw [linearLegendreMap_fst] at h; exact h
    have hq₂ : q₂ = u.1.2 := by
      have h := congr_arg (fun x ↦ x.1.2) hFL.symm
      rw [linearLegendreMap_fst] at h; exact h
    have hq₁_ne : q₁ ≠ 0 := hq₁ ▸ hu'.1
    have hq₂_ne : q₂ ≠ 0 := hq₂ ▸ hu'.2
    refine ⟨hq₁_ne, hq₂_ne,
      (inner_radialUnit_twoParticleLVec_eq_zero_iff lam ((q₁, q₂), p)).mp ⟨?_, ?_⟩⟩
    · rw [← hFL, twoParticleLVec₁_linearLegendreMap m lam hu, linearLegendreMap_fst,
        real_inner_smul_right, inner_radialUnit_angularProj, mul_zero]
    · rw [← hFL, twoParticleLVec₂_linearLegendreMap m lam hu, linearLegendreMap_fst,
        real_inner_smul_right, inner_radialUnit_angularProj, mul_zero]
  · rintro ⟨hq₁, hq₂, hp, hm0⟩
    have ⟨hL₁_orth, hL₂_orth⟩ :=
      (inner_radialUnit_twoParticleLVec_eq_zero_iff lam ((q₁, q₂), p)).mpr ⟨hp, hm0⟩
    let L₁ : E := twoParticleLVec₁ lam ((q₁, q₂), p)
    let L₂ : E := twoParticleLVec₂ lam ((q₁, q₂), p)
    have hL₁_proj : angularProj q₁ L₁ = L₁ := (angularProj_eq_self_iff q₁ L₁).mpr hL₁_orth
    have hL₂_proj : angularProj q₂ L₂ = L₂ := (angularProj_eq_self_iff q₂ L₂).mpr hL₂_orth
    have hnq₁ : ‖q₁‖ ≠ 0 := norm_ne_zero_iff.mpr hq₁
    have hnq₂ : ‖q₂‖ ≠ 0 := norm_ne_zero_iff.mpr hq₂
    refine ⟨((q₁, q₂), ((‖q₁‖ / m) • L₁, (‖q₂‖ / m) • L₂)),
      mem_twoParticleDomain_iff.mpr ⟨hq₁, hq₂⟩, ?_⟩
    refine Prod.ext (linearLegendreMap_fst _ _) ?_
    rw [linearLegendreMap_twoParticleLagrangian_snd, ← pairInnerDual_twoParticleMomDualVec p]
    congr 1
    · rw [twoParticleMomVec₁_apply, map_smul, hL₁_proj, smul_smul,
        show (m / ‖q₁‖ ^ 2) * (‖q₁‖ / m) = ‖q₁‖⁻¹ by field_simp [hm, hnq₁]]
      dsimp only [L₁]; rw [twoParticleLVec₁_apply, smul_add, smul_smul, smul_smul,
        inv_mul_cancel₀ hnq₁, one_smul,
        show ‖q₁‖⁻¹ * (lam / 2) = lam / (2 * ‖q₁‖) by field_simp [hnq₁], add_sub_cancel_right]
    · rw [twoParticleMomVec₂_apply, map_smul, hL₂_proj, smul_smul,
        show (m / ‖q₂‖ ^ 2) * (‖q₂‖ / m) = ‖q₂‖⁻¹ by field_simp [hm, hnq₂]]
      dsimp only [L₂]; rw [twoParticleLVec₂_apply, smul_sub, smul_smul, smul_smul,
        inv_mul_cancel₀ hnq₂, one_smul,
        show ‖q₂‖⁻¹ * (lam / 2) = lam / (2 * ‖q₂‖) by field_simp [hnq₂], sub_add_cancel]

/-- Fréchet derivative of `twoParticlePrimaryConstraintPlus`. -/
theorem hasFDerivAt_twoParticlePrimaryConstraintPlus
    (s : (E × E) × StrongDual ℝ (E × E)) :
    HasFDerivAt twoParticlePrimaryConstraintPlus
      (s.2.comp (ContinuousLinearMap.fst ℝ (E × E) (StrongDual ℝ (E × E))) +
        (ContinuousLinearMap.apply ℝ ℝ s.1).comp
          (ContinuousLinearMap.snd ℝ (E × E) (StrongDual ℝ (E × E)))) s := by
  have heq : (twoParticlePrimaryConstraintPlus : (E × E) × StrongDual ℝ (E × E) → ℝ) =
      fun x ↦ x.2 x.1 := funext twoParticlePrimaryConstraintPlus_def
  rw [heq]
  exact ((hasFDerivAt_snd (𝕜 := ℝ)).clm_apply (hasFDerivAt_fst (𝕜 := ℝ))).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ by simp [add_comm])

/-- Fréchet derivative of `twoParticlePrimaryConstraintMinus` away from `q₁ = 0` and `q₂ = 0`. -/
theorem hasFDerivAt_twoParticlePrimaryConstraintMinus (lam : ℝ)
    {s : (E × E) × StrongDual ℝ (E × E)} (hq₁ : s.1.1 ≠ 0) (hq₂ : s.1.2 ≠ 0) :
    HasFDerivAt (twoParticlePrimaryConstraintMinus lam)
      ((s.2.comp (twoParticleNegSndCLM E) +
          pairInnerDual ((2 * lam / ‖s.1.1‖) • angularProj s.1.1 (radialUnit s.1.2))
            ((2 * lam / ‖s.1.2‖) • angularProj s.1.2 (radialUnit s.1.1))).comp
          (ContinuousLinearMap.fst ℝ (E × E) (StrongDual ℝ (E × E))) +
        (ContinuousLinearMap.apply ℝ ℝ (s.1.1, -s.1.2)).comp
          (ContinuousLinearMap.snd ℝ (E × E) (StrongDual ℝ (E × E)))) s := by
  have hlin : HasFDerivAt (fun x : (E × E) × StrongDual ℝ (E × E) ↦ x.2 (x.1.1, -x.1.2))
      ((s.2.comp (twoParticleNegSndCLM E)).comp
          (ContinuousLinearMap.fst ℝ (E × E) (StrongDual ℝ (E × E))) +
        (ContinuousLinearMap.apply ℝ ℝ (s.1.1, -s.1.2)).comp
          (ContinuousLinearMap.snd ℝ (E × E) (StrongDual ℝ (E × E)))) s := by
    have harg : HasFDerivAt (fun x : (E × E) × StrongDual ℝ (E × E) ↦ (x.1.1, -x.1.2))
        ((twoParticleNegSndCLM E).comp
          (ContinuousLinearMap.fst ℝ (E × E) (StrongDual ℝ (E × E)))) s :=
      ((twoParticleNegSndCLM E).hasFDerivAt).comp s (hasFDerivAt_fst (𝕜 := ℝ))
    exact ((hasFDerivAt_snd (𝕜 := ℝ)).clm_apply harg).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ by simp [twoParticleNegSndCLM, add_comm])
  have hr₁ := hasFDerivAt_radialUnit_cotangent_fst hq₁
  have hr₂ := hasFDerivAt_radialUnit_cotangent_snd hq₂
  have hdot := (hr₁.inner ℝ hr₂).const_mul (2 * lam)
  have heq : (twoParticlePrimaryConstraintMinus (E := E) lam) =
      fun x : (E × E) × StrongDual ℝ (E × E) ↦
        x.2 (x.1.1, -x.1.2) + 2 * lam * ⟪radialUnit x.1.1, radialUnit x.1.2⟫_ℝ :=
    funext (twoParticlePrimaryConstraintMinus_def lam)
  rw [heq]
  refine (hlin.add hdot).congr_fderiv (ContinuousLinearMap.ext fun ⟨⟨dq₁, dq₂⟩, dp⟩ ↦ ?_)
  simp only [add_apply, comp_apply, coe_fst', coe_snd', smul_apply, apply_apply,
    fderivInnerCLM_apply, pairInnerDual_apply, real_inner_smul_left, real_inner_smul_right,
    smul_eq_mul, ContinuousLinearMap.prod_apply, twoParticleNegSndCLM_apply]
  rw [inner_angularProj_left s.1.1 (radialUnit s.1.2) dq₁,
    inner_angularProj_left s.1.2 (radialUnit s.1.1) dq₂,
    real_inner_comm (radialUnit s.1.2) (angularProj s.1.1 dq₁)]
  ring

/-- Hamiltonian vector field `X_{γ^{[0]}_{(+)}}(q₁, q₂, p) = ((q₁, q₂), -p)` (repaired Eq.
2836–2840). -/
theorem hamiltonianVectorField_twoParticlePrimaryConstraintPlus [FiniteDimensional ℝ E]
    (s : (E × E) × StrongDual ℝ (E × E)) :
    (strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
        twoParticlePrimaryConstraintPlus s = (s.1, -s.2) := by
  rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff]
  intro ⟨dq, dp⟩
  rw [strongDualCotangentSymplecticForm_apply,
    (hasFDerivAt_twoParticlePrimaryConstraintPlus s).fderiv]
  simp only [add_apply, comp_apply, coe_fst', coe_snd', apply_apply, neg_apply, sub_neg_eq_add]
  ring

/-- Hamiltonian vector field `X_{γ^{[0]}_{(-)}}` (repaired Eq. (145), lines 2843–2855). -/
theorem hamiltonianVectorField_twoParticlePrimaryConstraintMinus [FiniteDimensional ℝ E]
    (lam : ℝ) {s : (E × E) × StrongDual ℝ (E × E)} (hq₁ : s.1.1 ≠ 0) (hq₂ : s.1.2 ≠ 0) :
    (strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
        (twoParticlePrimaryConstraintMinus lam) s =
      ((s.1.1, -s.1.2),
        -(s.2.comp (twoParticleNegSndCLM E)) -
          pairInnerDual ((2 * lam / ‖s.1.1‖) • angularProj s.1.1 (radialUnit s.1.2))
            ((2 * lam / ‖s.1.2‖) • angularProj s.1.2 (radialUnit s.1.1))) := by
  rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff]
  intro ⟨dq, dp⟩
  rw [strongDualCotangentSymplecticForm_apply,
    (hasFDerivAt_twoParticlePrimaryConstraintMinus lam hq₁ hq₂).fderiv]
  simp only [add_apply, sub_apply, neg_apply, comp_apply, coe_fst', coe_snd', apply_apply]
  ring

/-- Pushforward of `P_{(+)}` equals `X_{γ^{[0]}_{(+)}}` on `twoParticleDomain` (repaired Eq.
2836–2840). -/
theorem fderiv_linearLegendreMap_twoParticleSymmPlus [FiniteDimensional ℝ E] (m lam : ℝ)
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) :
    fderiv ℝ (linearLegendreMap (twoParticleLagrangian m lam)) u (twoParticleSymmPlus m lam u) =
      (strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
        twoParticlePrimaryConstraintPlus
        (linearLegendreMap (twoParticleLagrangian m lam) u) := by
  have hu' := mem_twoParticleDomain_iff.mp hu
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.2
  have hL : ContDiffAt ℝ 2 (twoParticleLagrangian (E := E) m lam) u :=
    ((contDiffOn_twoParticleLagrangian m lam).contDiffAt
      (isOpen_twoParticleDomain.mem_nhds hu)).of_le (by simp)
  rw [hamiltonianVectorField_twoParticlePrimaryConstraintPlus,
    fderiv_linearLegendreMap_apply hL, twoParticleSymmPlus_eq m lam hu,
    linearLegendreMap_fst, linearLegendreMap_twoParticleLagrangian_snd]
  refine Prod.ext rfl (ContinuousLinearMap.ext fun ⟨z₁, z₂⟩ ↦ ?_)
  simp only [add_apply, neg_apply, pairInnerDual_apply,
    lagrangianMixedDeriv_twoParticleLagrangian_apply m lam hu,
    lagrangianHessian_twoParticleLagrangian_apply, twoParticleMomVec₁_def, twoParticleMomVec₂_def,
    angularProj_angularProj, inner_sub_left, inner_add_left, real_inner_smul_left]
  rw [show ⟪radialUnit u.1.1, u.1.1⟫_ℝ = ‖u.1.1‖ by
      rw [radialUnit_def, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hnq₁],
    show ⟪radialUnit u.1.2, u.1.2⟫_ℝ = ‖u.1.2‖ by
      rw [radialUnit_def, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hnq₂],
    angularProj_self u.1.1, angularProj_self u.1.2]
  simp only [map_zero, inner_angularProj_self_right, inner_zero_left]
  field_simp [hnq₁, hnq₂]; ring

/-- Pushforward of `P_{(-)}` equals `X_{γ^{[0]}_{(-)}}` on `twoParticleDomain` (repaired Eq.
2843–2855). -/
theorem fderiv_linearLegendreMap_twoParticleSymmMinus [FiniteDimensional ℝ E] {m : ℝ} (hm : m ≠ 0)
    (lam : ℝ) {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) :
    fderiv ℝ (linearLegendreMap (twoParticleLagrangian m lam)) u (twoParticleSymmMinus m lam u) =
      (strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
        (twoParticlePrimaryConstraintMinus lam)
        (linearLegendreMap (twoParticleLagrangian m lam) u) := by
  have hu' := mem_twoParticleDomain_iff.mp hu
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.2
  have hL : ContDiffAt ℝ 2 (twoParticleLagrangian (E := E) m lam) u :=
    ((contDiffOn_twoParticleLagrangian m lam).contDiffAt
      (isOpen_twoParticleDomain.mem_nhds hu)).of_le (by simp)
  have hs1 : (linearLegendreMap (twoParticleLagrangian m lam) u).1.1 ≠ 0 := by
    rw [linearLegendreMap_fst]; exact hu'.1
  have hs2 : (linearLegendreMap (twoParticleLagrangian m lam) u).1.2 ≠ 0 := by
    rw [linearLegendreMap_fst]; exact hu'.2
  rw [hamiltonianVectorField_twoParticlePrimaryConstraintMinus lam hs1 hs2,
    fderiv_linearLegendreMap_apply hL, twoParticleSymmMinus_eq m lam hu,
    linearLegendreMap_fst, linearLegendreMap_twoParticleLagrangian_snd]
  refine Prod.ext rfl (ContinuousLinearMap.ext fun ⟨z₁, z₂⟩ ↦ ?_)
  simp only [add_apply, sub_apply, neg_apply, comp_apply, twoParticleNegSndCLM_apply,
    pairInnerDual_apply, lagrangianMixedDeriv_twoParticleLagrangian_apply m lam hu,
    lagrangianHessian_twoParticleLagrangian_apply, twoParticleMomVec₁_def, twoParticleMomVec₂_def,
    map_sub, map_neg, map_smul, angularProj_angularProj, inner_sub_left, inner_add_left,
    inner_neg_left, inner_neg_right, real_inner_smul_left]
  rw [show ⟪radialUnit u.1.1, u.1.1⟫_ℝ = ‖u.1.1‖ by
      rw [radialUnit_def, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hnq₁],
    show ⟪radialUnit u.1.2, u.1.2⟫_ℝ = ‖u.1.2‖ by
      rw [radialUnit_def, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hnq₂],
    angularProj_self u.1.1, angularProj_self u.1.2]
  simp only [map_zero, neg_zero, inner_angularProj_self_right, inner_zero_left]
  field_simp [hm, hnq₁, hnq₂]; ring

/-- **Erratum V.B.6** (lines 2836–2862): on `EuclideanSpace ℝ (Fin 2)` with `m = 1`, `lam = 1`,
`q₁ = (2, 0)`, `q₂ = (2, 0)`, `v₁ = (0, 0)`, `v₂ = (0, 0)`:
(a) the true primary constraint `γ^{[0]}_{(-)}(FL u) = 0`, whereas the printed
`q₁·p₁ - q₂·p₂ + λ (q̂₁·q̂₂)` equals `-1 ≠ 0`;
(b) the position component of `d(FL)(P_{(+)})` is `(q₁, q₂) = ((2, 0), (2, 0))`, whereas the
printed `(q̂₁, q̂₂) = ((1, 0), (1, 0))` differs. -/
theorem twoParticlePrimaryConstraintMinus_and_projSymm_typo_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let q₁ : E := !₂[2, 0]
    let q₂ : E := !₂[2, 0]
    let u : (E × E) × (E × E) := ((q₁, q₂), (0, 0))
    let s := linearLegendreMap (twoParticleLagrangian 1 1) u
    let printedGammaMinus : ℝ := s.2 (s.1.1, -s.1.2) + 1 * ⟪radialUnit s.1.1, radialUnit s.1.2⟫_ℝ
    u ∈ twoParticleDomain ∧
    twoParticlePrimaryConstraintMinus 1 s = 0 ∧
    printedGammaMinus = -1 ∧
    printedGammaMinus ≠ 0 ∧
    (fderiv ℝ (linearLegendreMap (twoParticleLagrangian 1 1)) u
        (twoParticleSymmPlus 1 1 u)).1 = (q₁, q₂) ∧
    (fderiv ℝ (linearLegendreMap (twoParticleLagrangian 1 1)) u
        (twoParticleSymmPlus 1 1 u)).1 ≠ (radialUnit q₁, radialUnit q₂) := by
  intro E q₁ q₂ u s printedGammaMinus
  have hq₁_ne : q₁ ≠ 0 := fun h ↦ by simpa [q₁] using congr_arg (fun x : E ↦ x 0) h
  have hu : u ∈ twoParticleDomain := mem_twoParticleDomain_iff.mpr ⟨hq₁_ne, hq₁_ne⟩
  have hnq₁ : ‖q₁‖ = 2 := by
    have hsq : ‖q₁‖ ^ 2 = 4 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [q₁]
    nlinarith [norm_nonneg q₁]
  have hr₁ : radialUnit q₁ = !₂[1, 0] := by
    rw [radialUnit_def, hnq₁]; ext i; fin_cases i
    · change (2 : ℝ)⁻¹ * 2 = 1; norm_num
    · change (2 : ℝ)⁻¹ * 0 = 0; norm_num
  have hs1 : s.1 = (q₁, q₂) := linearLegendreMap_fst (twoParticleLagrangian 1 1) u
  have hγ0 : twoParticlePrimaryConstraintMinus 1 s = 0 := by
    have hmem : s ∈ linearLegendreMap (twoParticleLagrangian (E := E) 1 1) '' twoParticleDomain :=
      ⟨u, hu, rfl⟩
    rw [image_linearLegendreMap_twoParticleLagrangian one_ne_zero 1] at hmem
    exact hmem.2.2.2
  have hdot : ⟪radialUnit q₁, radialUnit q₁⟫_ℝ = 1 := inner_radialUnit_self hq₁_ne
  have hpr : printedGammaMinus = -1 := by
    have h0 := hγ0
    rw [twoParticlePrimaryConstraintMinus_def, hs1] at h0
    dsimp only [printedGammaMinus]
    rw [hs1]; dsimp only [q₂] at h0 ⊢; linarith [hdot]
  have hpush : (fderiv ℝ (linearLegendreMap (twoParticleLagrangian 1 1)) u
      (twoParticleSymmPlus 1 1 u)).1 = (q₁, q₂) := by
    rw [fderiv_linearLegendreMap_twoParticleSymmPlus 1 1 hu,
      hamiltonianVectorField_twoParticlePrimaryConstraintPlus, linearLegendreMap_fst]
  have hne : (q₁, q₂) ≠ (radialUnit q₁, radialUnit q₂) := by
    intro h
    have h0 := congr_arg (fun p : E × E ↦ p.1 0) h
    rw [hr₁] at h0; norm_num [q₁] at h0
  exact ⟨hu, hγ0, hpr, by rw [hpr]; norm_num, hpush, by rw [hpush]; exact hne⟩

end PrimaryConstraintsAndErratumVB6

/-! ### 3. `X_{H_C}`, `d(FL)(X̄_L)`, and Erratum V.B.7 -/

section HamiltonianVectorFieldAndErratumVB7

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Fréchet derivative of `twoParticleLVec₁` away from `q₁ = 0` and `q₂ = 0`. -/
theorem hasFDerivAt_twoParticleLVec₁ (lam : ℝ) {s : (E × E) × StrongDual ℝ (E × E)}
    (hq₁ : s.1.1 ≠ 0) (hq₂ : s.1.2 ≠ 0) :
    HasFDerivAt (twoParticleLVec₁ lam)
      (((innerSL ℝ (radialUnit s.1.1)).smulRight (twoParticleMomDualVec₁ s.2)).comp
          ((ContinuousLinearMap.fst ℝ E E).comp
            (ContinuousLinearMap.fst ℝ (E × E) (StrongDual ℝ (E × E)))) +
        (‖s.1.1‖ • twoParticleMomDualVec₁).comp
          (ContinuousLinearMap.snd ℝ (E × E) (StrongDual ℝ (E × E))) +
        (lam / 2) •
          ((‖s.1.2‖⁻¹ • conformalTensor s.1.1 (E := E)).comp
              ((angularProj s.1.2).comp ((ContinuousLinearMap.snd ℝ E E).comp
                (ContinuousLinearMap.fst ℝ (E × E) (StrongDual ℝ (E × E))))) +
            (‖s.1.1‖⁻¹ •
              (((innerSL ℝ (angularProj s.1.1 (radialUnit s.1.2))).smulRight (radialUnit s.1.1) +
                ⟪radialUnit s.1.1, radialUnit s.1.2⟫_ℝ • angularProj s.1.1).comp
                ((ContinuousLinearMap.fst ℝ E E).comp
                  (ContinuousLinearMap.fst ℝ (E × E) (StrongDual ℝ (E × E)))))))) s := by
  have hn₁ : HasFDerivAt (fun x : (E × E) × StrongDual ℝ (E × E) ↦ ‖x.1.1‖)
      ((innerSL ℝ (radialUnit s.1.1)).comp
        ((ContinuousLinearMap.fst ℝ E E).comp
          (ContinuousLinearMap.fst ℝ (E × E) (StrongDual ℝ (E × E))))) s :=
    (hasFDerivAt_norm_of_ne_zero hq₁).comp s
      ((hasFDerivAt_fst (𝕜 := ℝ)).comp s (hasFDerivAt_fst (𝕜 := ℝ)))
  have hp₁ : HasFDerivAt (fun x : (E × E) × StrongDual ℝ (E × E) ↦ twoParticleMomDualVec₁ x.2)
      ((twoParticleMomDualVec₁ (E := E)).comp
        (ContinuousLinearMap.snd ℝ (E × E) (StrongDual ℝ (E × E)))) s :=
    (twoParticleMomDualVec₁ (E := E)).hasFDerivAt.comp s (hasFDerivAt_snd (𝕜 := ℝ))
  have hr₁ := hasFDerivAt_radialUnit_cotangent_fst hq₁
  have hr₂ := hasFDerivAt_radialUnit_cotangent_snd hq₂
  have heq : (twoParticleLVec₁ (E := E) lam) = fun x ↦
      ‖x.1.1‖ • twoParticleMomDualVec₁ x.2 +
        (lam / 2) • (radialUnit x.1.2 +
          ⟪radialUnit x.1.1, radialUnit x.1.2⟫_ℝ • radialUnit x.1.1) := by
    ext x; rw [twoParticleLVec₁_def, conformalTensor_apply]
  rw [heq]
  have htot := (hn₁.smul hp₁).add ((hr₂.add ((hr₁.inner ℝ hr₂).smul hr₁)).const_smul (lam / 2))
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun ⟨⟨dq₁, dq₂⟩, dp⟩ ↦ ?_)
  simp only [add_apply, comp_apply, ContinuousLinearMap.prod_apply, coe_fst', coe_snd', smul_apply,
    smulRight_apply, innerSL_apply_apply, fderivInnerCLM_apply, conformalTensor_apply]
  rw [inner_angularProj_left s.1.1 (radialUnit s.1.2) dq₁,
    real_inner_comm (angularProj s.1.1 dq₁) (radialUnit s.1.2),
    real_inner_smul_left, real_inner_smul_right]
  module

/-- Fréchet derivative of `twoParticleLVec₂` away from `q₁ = 0` and `q₂ = 0`. -/
theorem hasFDerivAt_twoParticleLVec₂ (lam : ℝ) {s : (E × E) × StrongDual ℝ (E × E)}
    (hq₁ : s.1.1 ≠ 0) (hq₂ : s.1.2 ≠ 0) :
    HasFDerivAt (twoParticleLVec₂ lam)
      (((innerSL ℝ (radialUnit s.1.2)).smulRight (twoParticleMomDualVec₂ s.2)).comp
          ((ContinuousLinearMap.snd ℝ E E).comp
            (ContinuousLinearMap.fst ℝ (E × E) (StrongDual ℝ (E × E)))) +
        (‖s.1.2‖ • twoParticleMomDualVec₂).comp
          (ContinuousLinearMap.snd ℝ (E × E) (StrongDual ℝ (E × E))) -
        (lam / 2) •
          ((‖s.1.1‖⁻¹ • conformalTensor s.1.2 (E := E)).comp
              ((angularProj s.1.1).comp ((ContinuousLinearMap.fst ℝ E E).comp
                (ContinuousLinearMap.fst ℝ (E × E) (StrongDual ℝ (E × E))))) +
            (‖s.1.2‖⁻¹ •
              (((innerSL ℝ (angularProj s.1.2 (radialUnit s.1.1))).smulRight (radialUnit s.1.2) +
                ⟪radialUnit s.1.2, radialUnit s.1.1⟫_ℝ • angularProj s.1.2).comp
                ((ContinuousLinearMap.snd ℝ E E).comp
                  (ContinuousLinearMap.fst ℝ (E × E) (StrongDual ℝ (E × E)))))))) s := by
  have hn₂ : HasFDerivAt (fun x : (E × E) × StrongDual ℝ (E × E) ↦ ‖x.1.2‖)
      ((innerSL ℝ (radialUnit s.1.2)).comp
        ((ContinuousLinearMap.snd ℝ E E).comp
          (ContinuousLinearMap.fst ℝ (E × E) (StrongDual ℝ (E × E))))) s :=
    (hasFDerivAt_norm_of_ne_zero hq₂).comp s
      ((hasFDerivAt_snd (𝕜 := ℝ)).comp s (hasFDerivAt_fst (𝕜 := ℝ)))
  have hp₂ : HasFDerivAt (fun x : (E × E) × StrongDual ℝ (E × E) ↦ twoParticleMomDualVec₂ x.2)
      ((twoParticleMomDualVec₂ (E := E)).comp
        (ContinuousLinearMap.snd ℝ (E × E) (StrongDual ℝ (E × E)))) s :=
    (twoParticleMomDualVec₂ (E := E)).hasFDerivAt.comp s (hasFDerivAt_snd (𝕜 := ℝ))
  have hr₁ := hasFDerivAt_radialUnit_cotangent_fst hq₁
  have hr₂ := hasFDerivAt_radialUnit_cotangent_snd hq₂
  have heq : (twoParticleLVec₂ (E := E) lam) = fun x ↦
      ‖x.1.2‖ • twoParticleMomDualVec₂ x.2 -
        (lam / 2) • (radialUnit x.1.1 +
          ⟪radialUnit x.1.2, radialUnit x.1.1⟫_ℝ • radialUnit x.1.2) := by
    ext x; rw [twoParticleLVec₂_def, conformalTensor_apply]
  rw [heq]
  have htot := (hn₂.smul hp₂).sub ((hr₁.add ((hr₂.inner ℝ hr₁).smul hr₂)).const_smul (lam / 2))
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun ⟨⟨dq₁, dq₂⟩, dp⟩ ↦ ?_)
  simp only [add_apply, sub_apply, comp_apply, ContinuousLinearMap.prod_apply, coe_fst', coe_snd',
    smul_apply, smulRight_apply, innerSL_apply_apply, fderivInnerCLM_apply, conformalTensor_apply]
  rw [inner_angularProj_left s.1.2 (radialUnit s.1.1) dq₂,
    real_inner_comm (angularProj s.1.2 dq₂) (radialUnit s.1.1),
    real_inner_smul_left, real_inner_smul_right]
  module

/-- Inner products `⟪L₁, p₁⟫` and `⟪L₂, p₂⟫` on the primary constraint locus `P_C^{[0]}`. -/
theorem twoParticle_inner_momDualVec_LVec (lam : ℝ)
    {s : (E × E) × StrongDual ℝ (E × E)} (hq₁ : s.1.1 ≠ 0) (hq₂ : s.1.2 ≠ 0)
    (hp : twoParticlePrimaryConstraintPlus s = 0)
    (hmn : twoParticlePrimaryConstraintMinus lam s = 0) :
    ⟪twoParticleLVec₁ lam s, twoParticleMomDualVec₁ s.2⟫_ℝ =
      (‖twoParticleLVec₁ lam s‖ ^ 2 - (lam / 2) * ⟪radialUnit s.1.2, twoParticleLVec₁ lam s⟫_ℝ) /
        ‖s.1.1‖ ∧
    ⟪twoParticleLVec₂ lam s, twoParticleMomDualVec₂ s.2⟫_ℝ =
      (‖twoParticleLVec₂ lam s‖ ^ 2 + (lam / 2) * ⟪radialUnit s.1.1, twoParticleLVec₂ lam s⟫_ℝ) /
        ‖s.1.2‖ := by
  have hnq₁ : ‖s.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hq₁
  have hnq₂ : ‖s.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hq₂
  have ⟨hL₁_orth, hL₂_orth⟩ :=
    (inner_radialUnit_twoParticleLVec_eq_zero_iff lam s).mpr ⟨hp, hmn⟩
  have hL₁_tau : conformalTensor s.1.1 (twoParticleLVec₁ lam s) = twoParticleLVec₁ lam s := by
    rw [conformalTensor_apply, hL₁_orth, zero_smul, add_zero]
  have hL₂_tau : conformalTensor s.1.2 (twoParticleLVec₂ lam s) = twoParticleLVec₂ lam s := by
    rw [conformalTensor_apply, hL₂_orth, zero_smul, add_zero]
  refine ⟨?_, ?_⟩
  · have hL₁_eq : ‖s.1.1‖ • twoParticleMomDualVec₁ s.2 =
        twoParticleLVec₁ lam s - (lam / 2) • conformalTensor s.1.1 (radialUnit s.1.2) := by
      rw [twoParticleLVec₁_def]; abel
    have h1 : ‖s.1.1‖ * ⟪twoParticleLVec₁ lam s, twoParticleMomDualVec₁ s.2⟫_ℝ =
        ‖twoParticleLVec₁ lam s‖ ^ 2 -
          (lam / 2) * ⟪radialUnit s.1.2, twoParticleLVec₁ lam s⟫_ℝ := by
      rw [← real_inner_smul_right, hL₁_eq, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_smul_right, ← inner_conformalTensor_left, hL₁_tau,
        real_inner_comm (twoParticleLVec₁ lam s)]
    exact eq_div_of_mul_eq hnq₁ (by linarith)
  · have hL₂_eq : ‖s.1.2‖ • twoParticleMomDualVec₂ s.2 =
        twoParticleLVec₂ lam s + (lam / 2) • conformalTensor s.1.2 (radialUnit s.1.1) := by
      rw [twoParticleLVec₂_def]; abel
    have h2 : ‖s.1.2‖ * ⟪twoParticleLVec₂ lam s, twoParticleMomDualVec₂ s.2⟫_ℝ =
        ‖twoParticleLVec₂ lam s‖ ^ 2 +
          (lam / 2) * ⟪radialUnit s.1.1, twoParticleLVec₂ lam s⟫_ℝ := by
      rw [← real_inner_smul_right, hL₂_eq, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_smul_right, ← inner_conformalTensor_left, hL₂_tau,
        real_inner_comm (twoParticleLVec₂ lam s)]
    exact eq_div_of_mul_eq hnq₂ (by linarith)

/-- Fréchet derivative of `twoParticleHamC` on the primary constraint locus `P_C^{[0]}`. -/
theorem hasFDerivAt_twoParticleHamC_on_primary {m : ℝ} (hm : m ≠ 0) (lam : ℝ)
    {s : (E × E) × StrongDual ℝ (E × E)} (hq₁ : s.1.1 ≠ 0) (hq₂ : s.1.2 ≠ 0)
    (hp : twoParticlePrimaryConstraintPlus s = 0)
    (hmn : twoParticlePrimaryConstraintMinus lam s = 0) :
    let L₁ := twoParticleLVec₁ lam s
    let L₂ := twoParticleLVec₂ lam s
    let r₁ := radialUnit s.1.1
    let r₂ := radialUnit s.1.2
    let f₁ : E := (lam / (2 * m * ‖s.1.1‖)) • (⟪r₁, r₂⟫_ℝ • L₁ - L₂) +
      ((‖L₁‖ ^ 2 + (lam / 2) * (⟪r₁, L₂⟫_ℝ - ⟪r₂, L₁⟫_ℝ)) / (m * ‖s.1.1‖)) • r₁
    let f₂ : E := -((lam / (2 * m * ‖s.1.2‖)) • (⟪r₁, r₂⟫_ℝ • L₂ - L₁)) +
      ((‖L₂‖ ^ 2 + (lam / 2) * (⟪r₁, L₂⟫_ℝ - ⟪r₂, L₁⟫_ℝ)) / (m * ‖s.1.2‖)) • r₂
    HasFDerivAt (twoParticleHamC m lam)
      ((pairInnerDual f₁ f₂).comp (ContinuousLinearMap.fst ℝ (E × E) (StrongDual ℝ (E × E))) +
        (ContinuousLinearMap.apply ℝ ℝ ((‖s.1.1‖ / m) • L₁, (‖s.1.2‖ / m) • L₂)).comp
          (ContinuousLinearMap.snd ℝ (E × E) (StrongDual ℝ (E × E)))) s := by
  intro L₁ L₂ r₁ r₂ f₁ f₂
  have hnq₁ : ‖s.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hq₁
  have hnq₂ : ‖s.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hq₂
  have ⟨hL₁_orth, hL₂_orth⟩ :=
    (inner_radialUnit_twoParticleLVec_eq_zero_iff lam s).mpr ⟨hp, hmn⟩
  have hL₁_proj : angularProj s.1.1 L₁ = L₁ := (angularProj_eq_self_iff s.1.1 L₁).mpr hL₁_orth
  have hL₂_proj : angularProj s.1.2 L₂ = L₂ := (angularProj_eq_self_iff s.1.2 L₂).mpr hL₂_orth
  have hL₁_tau : conformalTensor s.1.1 L₁ = L₁ := by
    rw [conformalTensor_apply, hL₁_orth, zero_smul, add_zero]
  have hL₂_tau : conformalTensor s.1.2 L₂ = L₂ := by
    rw [conformalTensor_apply, hL₂_orth, zero_smul, add_zero]
  have ⟨hp₁_inner, hp₂_inner⟩ := twoParticle_inner_momDualVec_LVec lam hq₁ hq₂ hp hmn
  have h1 := ((hasFDerivAt_twoParticleLVec₁ lam hq₁ hq₂).inner ℝ
    (hasFDerivAt_twoParticleLVec₁ lam hq₁ hq₂)).mul_const (2 * m)⁻¹
  have h2 := ((hasFDerivAt_twoParticleLVec₂ lam hq₁ hq₂).inner ℝ
    (hasFDerivAt_twoParticleLVec₂ lam hq₁ hq₂)).mul_const (2 * m)⁻¹
  have heq : (twoParticleHamC (E := E) m lam) = fun x ↦
      ⟪twoParticleLVec₁ lam x, twoParticleLVec₁ lam x⟫_ℝ * (2 * m)⁻¹ +
        ⟪twoParticleLVec₂ lam x, twoParticleLVec₂ lam x⟫_ℝ * (2 * m)⁻¹ := by
    ext x
    rw [twoParticleHamC_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      div_eq_mul_inv, div_eq_mul_inv]
  rw [heq]
  refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun ⟨⟨dq₁, dq₂⟩, dp⟩ ↦ ?_)
  simp only [add_apply, sub_apply, comp_apply, ContinuousLinearMap.prod_apply, coe_fst', coe_snd',
    smul_apply, smulRight_apply, innerSL_apply_apply, fderivInnerCLM_apply, apply_apply,
    pairInnerDual_apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  have hdp : dp ((‖s.1.1‖ / m) • L₁, (‖s.1.2‖ / m) • L₂) =
      (‖s.1.1‖ / m) * ⟪L₁, twoParticleMomDualVec₁ dp⟫_ℝ +
        (‖s.1.2‖ / m) * ⟪L₂, twoParticleMomDualVec₂ dp⟫_ℝ := by
    have hsp : ((‖s.1.1‖ / m) • L₁, (‖s.1.2‖ / m) • L₂) =
        ((‖s.1.1‖ / m) • L₁, (0 : E)) + ((0 : E), (‖s.1.2‖ / m) • L₂) := by ext <;> simp
    rw [hsp, map_add, ← inner_twoParticleMomDualVec₁, ← inner_twoParticleMomDualVec₂,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm (twoParticleMomDualVec₁ dp),
      real_inner_comm (twoParticleMomDualVec₂ dp)]
  rw [hdp]
  have hL₁_r₁ : ⟪L₁, r₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact hL₁_orth
  have hL₂_r₂ : ⟪L₂, r₂⟫_ℝ = 0 := by rw [real_inner_comm]; exact hL₂_orth
  have hL₁_p₁_dq₁ : ⟪L₁, angularProj s.1.1 dq₁⟫_ℝ = ⟪L₁, dq₁⟫_ℝ := by
    rw [← inner_angularProj_left, hL₁_proj]
  have hL₂_p₂_dq₂ : ⟪L₂, angularProj s.1.2 dq₂⟫_ℝ = ⟪L₂, dq₂⟫_ℝ := by
    rw [← inner_angularProj_left, hL₂_proj]
  have hL₁_tau_p₂ : ⟪L₁, conformalTensor s.1.1 (angularProj s.1.2 dq₂)⟫_ℝ =
      ⟪L₁, dq₂⟫_ℝ - ⟪r₂, L₁⟫_ℝ * ⟪r₂, dq₂⟫_ℝ := by
    rw [← inner_conformalTensor_left, hL₁_tau, angularProj_apply, inner_sub_right,
      real_inner_smul_right, real_inner_comm (radialUnit s.1.2) L₁]
    change ⟪L₁, dq₂⟫_ℝ - ⟪r₂, dq₂⟫_ℝ * ⟪r₂, L₁⟫_ℝ = _
    ring
  have hL₂_tau_p₁ : ⟪L₂, conformalTensor s.1.2 (angularProj s.1.1 dq₁)⟫_ℝ =
      ⟪L₂, dq₁⟫_ℝ - ⟪r₁, L₂⟫_ℝ * ⟪r₁, dq₁⟫_ℝ := by
    rw [← inner_conformalTensor_left, hL₂_tau, angularProj_apply, inner_sub_right,
      real_inner_smul_right, real_inner_comm (radialUnit s.1.1) L₂]
    change ⟪L₂, dq₁⟫_ℝ - ⟪r₁, dq₁⟫_ℝ * ⟪r₁, L₂⟫_ℝ = _
    ring
  have hp₁' : ⟪L₁, twoParticleMomDualVec₁ s.2⟫_ℝ =
      (‖L₁‖ ^ 2 - (lam / 2) * ⟪r₂, L₁⟫_ℝ) / ‖s.1.1‖ := hp₁_inner
  have hp₂' : ⟪L₂, twoParticleMomDualVec₂ s.2⟫_ℝ =
      (‖L₂‖ ^ 2 + (lam / 2) * ⟪r₁, L₂⟫_ℝ) / ‖s.1.2‖ := hp₂_inner
  have hcomm1 : ∀ v : E, ⟪v, L₁⟫_ℝ = ⟪L₁, v⟫_ℝ := fun v ↦ real_inner_comm L₁ v
  have hcomm2 : ∀ v : E, ⟪v, L₂⟫_ℝ = ⟪L₂, v⟫_ℝ := fun v ↦ real_inner_comm L₂ v
  dsimp only [f₁, f₂]
  simp only [show twoParticleLVec₁ lam s = L₁ from rfl, show twoParticleLVec₂ lam s = L₂ from rfl,
    show radialUnit s.1.1 = r₁ from rfl, show radialUnit s.1.2 = r₂ from rfl,
    inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left,
    hcomm1, hcomm2, hL₁_r₁, hL₂_r₂, hL₁_p₁_dq₁, hL₂_p₂_dq₂, hL₁_tau_p₂, hL₂_tau_p₁,
    hp₁', hp₂', real_inner_comm r₁ r₂]
  field_simp [hm, hnq₁, hnq₂]; ring

/-- Exact Hamiltonian vector field `X_{H_C}` on the primary constraint locus
`q₁ ≠ 0 ∧ q₂ ≠ 0 ∧ γ^{[0]}_{(+)} = 0 ∧ γ^{[0]}_{(-)} = 0` (repaired Eq. (146)). -/
theorem hamiltonianVectorField_twoParticleHamC {m : ℝ} (hm : m ≠ 0) (lam : ℝ)
    {s : (E × E) × StrongDual ℝ (E × E)} (hq₁ : s.1.1 ≠ 0) (hq₂ : s.1.2 ≠ 0)
    (hp : twoParticlePrimaryConstraintPlus s = 0)
    (hmn : twoParticlePrimaryConstraintMinus lam s = 0) :
    let L₁ := twoParticleLVec₁ lam s
    let L₂ := twoParticleLVec₂ lam s
    let r₁ := radialUnit s.1.1
    let r₂ := radialUnit s.1.2
    let p₁dot : E := -((lam / (2 * m * ‖s.1.1‖)) • (⟪r₁, r₂⟫_ℝ • L₁ - L₂)) -
      ((‖L₁‖ ^ 2 + (lam / 2) * (⟪r₁, L₂⟫_ℝ - ⟪r₂, L₁⟫_ℝ)) / (m * ‖s.1.1‖)) • r₁
    let p₂dot : E := (lam / (2 * m * ‖s.1.2‖)) • (⟪r₁, r₂⟫_ℝ • L₂ - L₁) -
      ((‖L₂‖ ^ 2 + (lam / 2) * (⟪r₁, L₂⟫_ℝ - ⟪r₂, L₁⟫_ℝ)) / (m * ‖s.1.2‖)) • r₂
    (strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
        (twoParticleHamC m lam) s =
      (((‖s.1.1‖ / m) • L₁, (‖s.1.2‖ / m) • L₂), pairInnerDual p₁dot p₂dot) := by
  intro L₁ L₂ r₁ r₂ p₁dot p₂dot
  rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff]
  intro ⟨⟨dq₁, dq₂⟩, dp⟩
  rw [strongDualCotangentSymplecticForm_apply,
    (hasFDerivAt_twoParticleHamC_on_primary hm lam hq₁ hq₂ hp hmn).fderiv]
  simp only [add_apply, comp_apply, coe_fst', coe_snd', apply_apply, pairInnerDual_apply,
    p₁dot, p₂dot, inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left]
  ring

/-- **Erratum V.B.7(a)**: exact discrepancy between `d(FL)(X̄_L)` and `X_{H_C}(FL u)` everywhere on
`twoParticleDomain`:
`d(FL)(X̄_L) - X_{H_C}(FL u) = ((0, 0), pairInnerDual (-(lam * γ^{[1]} / ‖q₁‖) • q̂₁)
  ((lam * γ^{[1]} / ‖q₂‖) • q̂₂))`. -/
theorem fderiv_linearLegendreMap_twoParticleSolvfBar_sub_hamiltonianVectorField {m : ℝ}
    (hm : m ≠ 0) (lam : ℝ) {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) :
    let L := twoParticleLagrangian (E := E) m lam
    let s := linearLegendreMap L u
    fderiv ℝ (linearLegendreMap L) u (twoParticleSolvfBar m lam u) -
        (strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
          (twoParticleHamC m lam) s =
      ((0, 0), pairInnerDual
        (-((lam * twoParticleConstraint u / ‖u.1.1‖) • radialUnit u.1.1))
        ((lam * twoParticleConstraint u / ‖u.1.2‖) • radialUnit u.1.2)) := by
  intro L s
  have hu' := mem_twoParticleDomain_iff.mp hu
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.2
  have hmem : s ∈ linearLegendreMap L '' twoParticleDomain := ⟨u, hu, rfl⟩
  rw [image_linearLegendreMap_twoParticleLagrangian hm lam] at hmem
  have hs1 : s.1 = u.1 := linearLegendreMap_fst L u
  have hs11 : s.1.1 = u.1.1 := congr_arg Prod.fst hs1
  have hs12 : s.1.2 = u.1.2 := congr_arg Prod.snd hs1
  have hL : ContDiffAt ℝ 2 L u :=
    ((contDiffOn_twoParticleLagrangian m lam).contDiffAt
      (isOpen_twoParticleDomain.mem_nhds hu)).of_le (by simp)
  rw [fderiv_linearLegendreMap_apply hL,
    hamiltonianVectorField_twoParticleHamC hm lam hmem.1 hmem.2.1 hmem.2.2.1 hmem.2.2.2]
  have hsL₁ : twoParticleLVec₁ lam s = (m / ‖u.1.1‖) • angularProj u.1.1 u.2.1 :=
    twoParticleLVec₁_linearLegendreMap m lam hu
  have hsL₂ : twoParticleLVec₂ lam s = (m / ‖u.1.2‖) • angularProj u.1.2 u.2.2 :=
    twoParticleLVec₂_linearLegendreMap m lam hu
  refine Prod.ext (Prod.ext ?_ ?_) (ContinuousLinearMap.ext fun ⟨z₁, z₂⟩ ↦ ?_)
  · simp only [Prod.fst_sub, twoParticleSolvfBar_def, hsL₁, hs11, smul_smul,
      show (‖u.1.1‖ / m) * (m / ‖u.1.1‖) = 1 by field_simp [hm, hnq₁], one_smul, sub_self]
  · simp only [Prod.fst_sub, Prod.snd_sub, twoParticleSolvfBar_def, hsL₂, hs12, smul_smul,
      show (‖u.1.2‖ / m) * (m / ‖u.1.2‖) = 1 by field_simp [hm, hnq₂], one_smul, sub_self]
  · dsimp only [L]
    simp only [Prod.snd_sub, sub_apply, add_apply, pairInnerDual_apply, twoParticleSolvfBar_def,
      lagrangianMixedDeriv_twoParticleLagrangian_apply m lam hu,
      lagrangianHessian_twoParticleLagrangian_apply, hsL₁, hsL₂, hs11, hs12,
      twoParticleConstraint_def]
    simp only [map_add, map_sub, map_smul, angularProj_angularProj, inner_add_left, inner_sub_left,
      inner_neg_left, real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, norm_angularProj_sq, inner_radialUnit_angularProj]
    have h1 : ⟪angularProj u.1.1 (radialUnit u.1.2), angularProj u.1.1 u.2.1⟫_ℝ =
        ⟪radialUnit u.1.2, angularProj u.1.1 u.2.1⟫_ℝ := by
      rw [inner_angularProj_left, angularProj_angularProj]
    have h2 : ⟪angularProj u.1.2 (radialUnit u.1.1), angularProj u.1.2 u.2.2⟫_ℝ =
        ⟪radialUnit u.1.1, angularProj u.1.2 u.2.2⟫_ℝ := by
      rw [inner_angularProj_left, angularProj_angularProj]
    have h3 : ⟪angularProj u.1.1 (angularProj u.1.2 u.2.2), z₁⟫_ℝ =
        ⟪angularProj u.1.2 u.2.2, z₁⟫_ℝ -
          ⟪radialUnit u.1.1, angularProj u.1.2 u.2.2⟫_ℝ * ⟪radialUnit u.1.1, z₁⟫_ℝ := by
      rw [angularProj_apply, inner_sub_left, real_inner_smul_left]
    have h4 : ⟪angularProj u.1.2 (angularProj u.1.1 u.2.1), z₂⟫_ℝ =
        ⟪angularProj u.1.1 u.2.1, z₂⟫_ℝ -
          ⟪radialUnit u.1.2, angularProj u.1.1 u.2.1⟫_ℝ * ⟪radialUnit u.1.2, z₂⟫_ℝ := by
      rw [angularProj_apply, inner_sub_left, real_inner_smul_left]
    have h5 : ⟪conformalTensor u.1.1 (angularProj u.1.2 u.2.2), z₁⟫_ℝ =
        ⟪angularProj u.1.2 u.2.2, z₁⟫_ℝ +
          ⟪radialUnit u.1.1, angularProj u.1.2 u.2.2⟫_ℝ * ⟪radialUnit u.1.1, z₁⟫_ℝ := by
      rw [conformalTensor_apply, inner_add_left, real_inner_smul_left]
    have h6 : ⟪conformalTensor u.1.2 (angularProj u.1.1 u.2.1), z₂⟫_ℝ =
        ⟪angularProj u.1.1 u.2.1, z₂⟫_ℝ +
          ⟪radialUnit u.1.2, angularProj u.1.1 u.2.1⟫_ℝ * ⟪radialUnit u.1.2, z₂⟫_ℝ := by
      rw [conformalTensor_apply, inner_add_left, real_inner_smul_left]
    have h9 : ⟪angularProj u.1.1 u.2.1, angularProj u.1.1 u.2.1⟫_ℝ =
        ⟪u.2.1, angularProj u.1.1 u.2.1⟫_ℝ := by
      rw [inner_angularProj_left, angularProj_angularProj, real_inner_comm]
    have h10 : ⟪angularProj u.1.2 u.2.2, angularProj u.1.2 u.2.2⟫_ℝ =
        ⟪u.2.2, angularProj u.1.2 u.2.2⟫_ℝ := by
      rw [inner_angularProj_left, angularProj_angularProj, real_inner_comm]
    rw [h1, h2, h3, h4, h5, h6, h9, h10, real_inner_comm (radialUnit u.1.2) (radialUnit u.1.1)]
    field_simp [hm, hnq₁, hnq₂]; ring

/-- `X_{H_C}(FL u) = d(FL)(X̄_L)` on `twoParticleDomain` iff `lam * γ^{[1]}(u) = 0`. -/
theorem hamiltonianVectorField_twoParticleHamC_eq_pushforward_iff {m : ℝ} (hm : m ≠ 0) (lam : ℝ)
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) :
    let L := twoParticleLagrangian (E := E) m lam
    (strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
        (twoParticleHamC m lam) (linearLegendreMap L u) =
      fderiv ℝ (linearLegendreMap L) u (twoParticleSolvfBar m lam u) ↔
    lam * twoParticleConstraint u = 0 := by
  intro L
  have hu' := mem_twoParticleDomain_iff.mp hu
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu'.1
  have hsub := fderiv_linearLegendreMap_twoParticleSolvfBar_sub_hamiltonianVectorField hm lam hu
  dsimp only at hsub
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, sub_self, Prod.ext_iff] at hsub
    have h0 := congr_arg (fun α : StrongDual ℝ (E × E) ↦ α (radialUnit u.1.1, 0)) hsub.2.symm
    simp only [Prod.snd_zero, zero_apply, pairInnerDual_apply, inner_neg_left,
      real_inner_smul_left, inner_radialUnit_self hu'.1, inner_zero_right, add_zero, mul_one,
      neg_eq_zero, div_eq_zero_iff] at h0
    exact h0.resolve_right hnq₁
  · rw [h, zero_div, zero_div, zero_smul, zero_smul, neg_zero] at hsub
    have hzero : pairInnerDual (0 : E) (0 : E) = 0 :=
      ContinuousLinearMap.ext fun ⟨w₁, w₂⟩ ↦ by simp
    rw [hzero, Prod.mk_zero_zero, Prod.mk_zero_zero, sub_eq_zero] at hsub
    exact hsub.symm

end HamiltonianVectorFieldAndErratumVB7

end Papers.arxiv_2006_02614
