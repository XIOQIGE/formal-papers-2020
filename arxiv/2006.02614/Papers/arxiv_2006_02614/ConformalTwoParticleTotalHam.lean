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

public import Papers.arxiv_2006_02614.ConformalTwoParticlePassage

/-!
# Two-Particle Conformal System `S₂`: Total Hamiltonian, Stability, Errata V.B.7–V.B.8, and Witness

Continuation of `ConformalTwoParticlePassage` completing Section V.B
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`, lines 2866–2904) of `arXiv:2006.02614v1`:
Erratum V.B.7 counterexample (`twoParticleHamVecC_erratum_counterexample`), total Hamiltonian
`H_T`, stability multiplier `u^{(-)}`, SOELVF pushforward to `X_{H_T}`, primary and secondary
Dirac–Bergmann Poisson-bracket stability analysis, Erratum V.B.8 counterexample, and a
comprehensive non-vacuous Euclidean witness on `EuclideanSpace ℝ (Fin 2)`, under standard Lean
axioms.

## Main declarations

- **Erratum V.B.7 counterexample**: `twoParticleHamVecC_erratum_counterexample`.
- **Total Hamiltonian `H_T` and stability multiplier `u^{(-)}`**: `twoParticleTotalHam`,
  `twoParticleMultMinusHam`, `twoParticleMultMinusHam_eq_of_constraint_eq_zero`,
  `twoParticleMultMinusHam_comp_linearLegendreMap`,
  `twoParticle_soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian`.
- **Dirac–Bergmann Poisson brackets**: `poissonBracket_twoParticlePrimaryConstraints`,
  `poissonBracket_twoParticlePrimaryConstraintPlus_totalHamiltonian`,
  `poissonBracket_twoParticlePrimaryConstraintMinus_totalHamiltonian`,
  `poissonBracket_twoParticleConstraintHam_totalHamiltonian_eq_zero_iff`.
- **Erratum V.B.8 and comprehensive witness**: `twoParticleMultMinusHam_typo_counterexample`,
  `conformalTwoParticle_witness`.

## Source correspondence

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`), Section V.B
(lines 2866–2904).

## Formalization notes

- **Erratum V.B.7** (lines 2866–2888): (a) `d(FL)(X̄_L)` equals `X_{H_C}` on `FL(P_L)` iff
  `lam * γ^{[1]} = 0`; (b) even on `γ^{[1]} = 0`, the radial `∂/∂p₂` numerator in line 2885 prints
  `L₂² + λ (q̂₂ · L₁)` instead of `L₂² - λ (q̂₂ · L₁)`, refuted by
  `twoParticleHamVecC_erratum_counterexample`.
- **Erratum V.B.8** (lines 2895–2901): the printed Hamiltonian multiplier `u^{(-)}` writes
  `+ λ (q̂₁ · q̂₂)(q̂₁ · L₂)` in the numerator instead of `-(λ / m) (q̂₁ · q̂₂)(q̂₁ · L₂)` (wrong
  sign and missing `/ m`), refuted by `twoParticleMultMinusHam_typo_counterexample`.
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped InnerProductSpace Topology ContDiff

/-! ### 1. Erratum V.B.7 Counterexample -/

/-- **Erratum V.B.7** (lines 2866–2888): on `EuclideanSpace ℝ (Fin 2)` with `m = 1`, `lam = 1`:
(a) at `u_off = (((1, 0), (0, 1)), ((0, 1), (0, 0)))`, `γ^{[1]} = 1 ≠ 0` and
`d(FL)(X̄_L) ≠ X_{H_C}(FL u_off)`;
(b) even on `γ^{[1]} = 0` at `u_on = (((1, 0), (0, 1)), ((0, 1), (-1, 0)))`, the radial `∂/∂p₂`
component of `X_{H_C}(FL u_on) = d(FL)(X̄_L)` paired with `(0, q̂₂)` equals `-1 / 2` (from
`-((‖L₂‖² - (λ/2) ⟪q̂₂, L₁⟫) / (m ‖q₂‖))`, since `-(λ/(2m‖q₂‖)) L₁` contributes `-(λ/2)⟪q̂₂, L₁⟫`
along `q̂₂` and the explicit `q̂₂` term has `L₂² - λ(q̂₂·L₁)`), whereas the literal printed
`∂/∂p₂` vector field in lines 2882–2887
(`+ (λ/(2m‖q₂‖)) ((q̂₁·q̂₂) L₂ - L₁) - (L₂² + λ(q̂₂·L₁)) q̂₂`) yields `-5 / 2 ≠ -1 / 2`. -/
theorem twoParticleHamVecC_erratum_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let e₁ : E := !₂[1, 0]
    let e₂ : E := !₂[0, 1]
    let u_off : (E × E) × (E × E) := ((e₁, e₂), (e₂, 0))
    let u_on : (E × E) × (E × E) := ((e₁, e₂), (e₂, -e₁))
    let L := twoParticleLagrangian (E := E) 1 1
    let s_off := linearLegendreMap L u_off
    let s_on := linearLegendreMap L u_on
    let L₁_on := twoParticleLVec₁ 1 s_on
    let L₂_on := twoParticleLVec₂ 1 s_on
    let printedP2Dot : E :=
      (1 / (2 * 1 * ‖e₂‖)) • (⟪radialUnit e₁, radialUnit e₂⟫_ℝ • L₂_on - L₁_on) -
        ((‖L₂_on‖ ^ 2 + 1 * ⟪radialUnit e₂, L₁_on⟫_ℝ) / (1 * ‖e₂‖)) • radialUnit e₂
    u_off ∈ twoParticleDomain ∧ twoParticleConstraint u_off = 1 ∧
    (strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
        (twoParticleHamC 1 1) s_off ≠
      fderiv ℝ (linearLegendreMap L) u_off (twoParticleSolvfBar 1 1 u_off) ∧
    u_on ∈ twoParticleDomain ∧ twoParticleConstraint u_on = 0 ∧
    ((strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
        (twoParticleHamC 1 1) s_on).2 (0, radialUnit e₂) = -1 / 2 ∧
    ⟪printedP2Dot, radialUnit e₂⟫_ℝ = -5 / 2 ∧
    ((strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
        (twoParticleHamC 1 1) s_on).2 (0, radialUnit e₂) ≠ ⟪printedP2Dot, radialUnit e₂⟫_ℝ := by
  intro E e₁ e₂ u_off u_on L s_off s_on L₁_on L₂_on printedP2Dot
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
  have horth : ⟪e₁, e₂⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [e₁, e₂]
  have he₁e₁ : ⟪e₁, e₁⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [e₁]
  have he₂e₂ : ⟪e₂, e₂⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [e₂]
  have hp₁e₂ : angularProj e₁ e₂ = e₂ := (angularProj_eq_self_iff e₁ e₂).mpr (by rw [hr₁, horth])
  have hp₂e₁ : angularProj e₂ (-e₁) = -e₁ := (angularProj_eq_self_iff e₂ (-e₁)).mpr (by
    rw [hr₂, inner_neg_right, real_inner_comm, horth, neg_zero])
  have hu_off : u_off ∈ twoParticleDomain := mem_twoParticleDomain_iff.mpr ⟨he₁_ne, he₂_ne⟩
  have hu_on : u_on ∈ twoParticleDomain := mem_twoParticleDomain_iff.mpr ⟨he₁_ne, he₂_ne⟩
  have hγ_off : twoParticleConstraint u_off = 1 := by
    rw [twoParticleConstraint_apply, hp₁e₂, map_zero, inner_zero_right, zero_div, add_zero,
      hr₂, he₁_norm, he₂e₂]; norm_num
  have hne_off : (strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
      (twoParticleHamC 1 1) s_off ≠
      fderiv ℝ (linearLegendreMap L) u_off (twoParticleSolvfBar 1 1 u_off) := by
    intro h
    have h0 := (hamiltonianVectorField_twoParticleHamC_eq_pushforward_iff one_ne_zero 1 hu_off).mp h
    rw [hγ_off] at h0; norm_num at h0
  have hγ_on : twoParticleConstraint u_on = 0 := by
    rw [twoParticleConstraint_apply, hp₁e₂, hp₂e₁, hr₁, hr₂, he₁_norm, he₂_norm, inner_neg_right,
      he₁e₁, he₂e₂]; norm_num
  have hL₁_eq : L₁_on = e₂ := by
    dsimp only [L₁_on, s_on]
    rw [twoParticleLVec₁_linearLegendreMap 1 1 hu_on]; simp [u_on, he₁_norm, hp₁e₂]
  have hL₂_eq : L₂_on = -e₁ := by
    dsimp only [L₂_on, s_on]
    rw [twoParticleLVec₂_linearLegendreMap 1 1 hu_on]; simp [u_on, he₂_norm, hp₂e₁]
  have hs_on1 : s_on.1 = (e₁, e₂) := linearLegendreMap_fst L u_on
  have hmem_on : s_on ∈ linearLegendreMap L '' twoParticleDomain := ⟨u_on, hu_on, rfl⟩
  rw [image_linearLegendreMap_twoParticleLagrangian one_ne_zero 1] at hmem_on
  have htrue : ((strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
      (twoParticleHamC 1 1) s_on).2 (0, radialUnit e₂) = -1 / 2 := by
    rw [hamiltonianVectorField_twoParticleHamC one_ne_zero 1
      hmem_on.1 hmem_on.2.1 hmem_on.2.2.1 hmem_on.2.2.2]
    dsimp only
    rw [pairInnerDual_apply, inner_zero_right, zero_add]
    simp only [congr_arg Prod.fst hs_on1, congr_arg Prod.snd hs_on1,
      show twoParticleLVec₁ 1 s_on = L₁_on from rfl, show twoParticleLVec₂ 1 s_on = L₂_on from rfl,
      hL₁_eq, hL₂_eq, hr₁, hr₂, he₂_norm, inner_sub_left, inner_neg_left, inner_neg_right,
      real_inner_smul_left, horth, he₁e₁, he₂e₂, norm_neg, he₁_norm]
    norm_num
  have hpr : ⟪printedP2Dot, radialUnit e₂⟫_ℝ = -5 / 2 := by
    dsimp only [printedP2Dot]
    rw [hL₁_eq, hL₂_eq, hr₁, hr₂, he₂_norm, norm_neg, he₁_norm,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left,
      real_inner_smul_left, horth, inner_neg_left, he₂e₂]
    norm_num
  exact ⟨hu_off, hγ_off, hne_off, hu_on, hγ_on, htrue, hpr, by rw [htrue, hpr]; norm_num⟩

/-! ### 2. Total Hamiltonian `H_T`, `u^{(-)}`, Poisson Brackets, Erratum V.B.8, and Witness -/

section TotalHamiltonianAndWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Total Hamiltonian `H_T = H_C + u^{(+)} γ^{[0]}_{(+)} + u^{(-)} γ^{[0]}_{(-)}` for `S₂`
(line 2890–2891), instantiated via `totalHamiltonian`. -/
noncomputable def twoParticleTotalHam (m lam : ℝ)
    (uPlus uMinus : (E × E) × StrongDual ℝ (E × E) → ℝ)
    (s : (E × E) × StrongDual ℝ (E × E)) : ℝ :=
  totalHamiltonian (twoParticleHamC m lam) ![uPlus, uMinus] ![fun _ ↦ 1, fun _ ↦ 1]
    ![twoParticlePrimaryConstraintPlus, twoParticlePrimaryConstraintMinus lam] s

theorem twoParticleTotalHam_def (m lam : ℝ)
    (uPlus uMinus : (E × E) × StrongDual ℝ (E × E) → ℝ)
    (s : (E × E) × StrongDual ℝ (E × E)) :
    twoParticleTotalHam m lam uPlus uMinus s =
      totalHamiltonian (twoParticleHamC m lam) ![uPlus, uMinus] ![fun _ ↦ 1, fun _ ↦ 1]
        ![twoParticlePrimaryConstraintPlus, twoParticlePrimaryConstraintMinus lam] s := by
  rfl

@[simp, grind =]
theorem twoParticleTotalHam_apply (m lam : ℝ)
    (uPlus uMinus : (E × E) × StrongDual ℝ (E × E) → ℝ)
    (s : (E × E) × StrongDual ℝ (E × E)) :
    twoParticleTotalHam m lam uPlus uMinus s =
      twoParticleHamC m lam s +
        uPlus s * twoParticlePrimaryConstraintPlus s +
        uMinus s * twoParticlePrimaryConstraintMinus lam s := by
  rw [twoParticleTotalHam_def, totalHamiltonian_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  ring

/-- Repaired Hamiltonian formula for the stability multiplier `u^{(-)}` (Eq. (147), restoring
the `-` sign and `/ m` factor on the middle term, valid everywhere on `P_C^{[0]}`). -/
noncomputable def twoParticleMultMinusHam (m lam : ℝ)
    (s : (E × E) × StrongDual ℝ (E × E)) : ℝ :=
  let L₁ := twoParticleLVec₁ lam s
  let L₂ := twoParticleLVec₂ lam s
  let r₁ := radialUnit s.1.1
  let r₂ := radialUnit s.1.2
  (1 / (2 * lam)) *
    ((⟪L₁, L₂⟫_ℝ / m - (lam / (2 * m)) * ⟪r₁, r₂⟫_ℝ * (⟪r₁, L₂⟫_ℝ - ⟪r₂, L₁⟫_ℝ) -
        ⟪r₁, r₂⟫_ℝ * twoParticleHamC m lam s) /
      (1 - ⟪r₁, r₂⟫_ℝ ^ 2))

theorem twoParticleMultMinusHam_def (m lam : ℝ)
    (s : (E × E) × StrongDual ℝ (E × E)) :
    twoParticleMultMinusHam m lam s =
      (1 / (2 * lam)) *
        ((⟪twoParticleLVec₁ lam s, twoParticleLVec₂ lam s⟫_ℝ / m -
            (lam / (2 * m)) * ⟪radialUnit s.1.1, radialUnit s.1.2⟫_ℝ *
              (⟪radialUnit s.1.1, twoParticleLVec₂ lam s⟫_ℝ -
                ⟪radialUnit s.1.2, twoParticleLVec₁ lam s⟫_ℝ) -
            ⟪radialUnit s.1.1, radialUnit s.1.2⟫_ℝ * twoParticleHamC m lam s) /
          (1 - ⟪radialUnit s.1.1, radialUnit s.1.2⟫_ℝ ^ 2)) := by
  rfl

/-- Simplified formula for `twoParticleMultMinusHam` on `γ^{[1]} = 0` (repaired Eq. (147)). -/
theorem twoParticleMultMinusHam_eq_of_constraint_eq_zero {m : ℝ} (hm : m ≠ 0) (lam : ℝ)
    {s : (E × E) × StrongDual ℝ (E × E)}
    (hγ : twoParticleConstraintHam m lam s = 0) :
    let L₁ := twoParticleLVec₁ lam s
    let L₂ := twoParticleLVec₂ lam s
    let r₁ := radialUnit s.1.1
    let r₂ := radialUnit s.1.2
    twoParticleMultMinusHam m lam s =
      (1 / (2 * lam)) *
        ((⟪L₁, L₂⟫_ℝ / m - (lam / m) * ⟪r₁, r₂⟫_ℝ * ⟪r₁, L₂⟫_ℝ -
            ⟪r₁, r₂⟫_ℝ * twoParticleHamC m lam s) /
          (1 - ⟪r₁, r₂⟫_ℝ ^ 2)) := by
  rw [twoParticleConstraintHam_def, div_eq_zero_iff] at hγ
  have hsum : ⟪radialUnit s.1.1, twoParticleLVec₂ lam s⟫_ℝ +
      ⟪radialUnit s.1.2, twoParticleLVec₁ lam s⟫_ℝ = 0 := hγ.resolve_right hm
  have hdiff : ⟪radialUnit s.1.1, twoParticleLVec₂ lam s⟫_ℝ -
      ⟪radialUnit s.1.2, twoParticleLVec₁ lam s⟫_ℝ =
      2 * ⟪radialUnit s.1.1, twoParticleLVec₂ lam s⟫_ℝ := by linarith
  rw [twoParticleMultMinusHam_def, hdiff]; ring

/-- Pullback identity `twoParticleMultMinusHam m lam (FL u) = twoParticleMultMinusLag m lam u`
on `twoParticleDomain` (lines 2892–2901). -/
theorem twoParticleMultMinusHam_comp_linearLegendreMap {m : ℝ} (hm : m ≠ 0) (lam : ℝ)
    {u : (E × E) × (E × E)} (hu : u ∈ twoParticleDomain) :
    twoParticleMultMinusHam m lam (linearLegendreMap (twoParticleLagrangian m lam) u) =
      twoParticleMultMinusLag m lam u := by
  have hnq₁ : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr (mem_twoParticleDomain_iff.mp hu).1
  have hnq₂ : ‖u.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr (mem_twoParticleDomain_iff.mp hu).2
  rw [twoParticleMultMinusHam_def, twoParticleMultMinusLag_def,
    fderiv_twoParticleConstraint_solvfBar hm hu, twoParticleHamC_comp_linearLegendreMap hm lam hu,
    twoParticleLVec₁_linearLegendreMap m lam hu, twoParticleLVec₂_linearLegendreMap m lam hu,
    linearLegendreMap_fst, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right,
    ← inner_angularProj_left u.1.2 u.2.2 (radialUnit u.1.1),
    ← inner_angularProj_left u.1.1 u.2.1 (radialUnit u.1.2),
    real_inner_comm (angularProj u.1.2 u.2.2) (radialUnit u.1.1),
    real_inner_comm (angularProj u.1.1 u.2.1) (radialUnit u.1.2)]
  field_simp [hm, hnq₁, hnq₂]; ring

private theorem hamiltonianVectorField_twoParticleTotalHam_on_primary {m : ℝ} (hm : m ≠ 0)
    (lam : ℝ) {uPlus uMinus : (E × E) × StrongDual ℝ (E × E) → ℝ}
    {s : (E × E) × StrongDual ℝ (E × E)} (hq₁ : s.1.1 ≠ 0) (hq₂ : s.1.2 ≠ 0)
    (hp : twoParticlePrimaryConstraintPlus s = 0)
    (hmn : twoParticlePrimaryConstraintMinus lam s = 0)
    (huP : DifferentiableAt ℝ uPlus s) (huM : DifferentiableAt ℝ uMinus s) :
    (strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
        (twoParticleTotalHam m lam uPlus uMinus) s =
      (strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
          (twoParticleHamC m lam) s +
        uPlus s • (strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
          twoParticlePrimaryConstraintPlus s +
        uMinus s • (strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
          (twoParticlePrimaryConstraintMinus lam) s := by
  have hHC : DifferentiableAt ℝ (twoParticleHamC m lam) s :=
    (hasFDerivAt_twoParticleHamC_on_primary hm lam hq₁ hq₂ hp hmn).differentiableAt
  have hraw := hamiltonianVectorField_totalHamiltonian_on_primaryConstraint
    (Ω := strongDualCotangentSymplecticForm (V := E × E))
    (H_C := twoParticleHamC m lam) (u_C := ![uPlus, uMinus]) (f := ![fun _ ↦ (1 : ℝ), fun _ ↦ 1])
    (γ₀ := ![twoParticlePrimaryConstraintPlus, twoParticlePrimaryConstraintMinus lam])
    hHC (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> exact differentiableAt_const (1 : ℝ))
    (fun i ↦ by
      fin_cases i
      · exact (hasFDerivAt_twoParticlePrimaryConstraintPlus s).differentiableAt
      · exact (hasFDerivAt_twoParticlePrimaryConstraintMinus lam hq₁ hq₂).differentiableAt)
    (fun i ↦ by fin_cases i <;> assumption)
  rw [Fin.sum_univ_two] at hraw
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hraw
  rw [show totalHamiltonian (twoParticleHamC m lam) ![uPlus, uMinus] ![fun _ ↦ 1, fun _ ↦ 1]
    ![twoParticlePrimaryConstraintPlus, twoParticlePrimaryConstraintMinus lam] =
    twoParticleTotalHam m lam uPlus uMinus from
    (funext (twoParticleTotalHam_def m lam uPlus uMinus)).symm] at hraw
  rw [hraw, add_assoc]

/-- On `firstOrderConstraintSet (twoParticleLagrangian m lam) twoParticleDomain`, every SOELVF
`X_EL = X̄_L + u⁺ • P_{(+)} + u⁻ • P_{(-)} + G₀` pushes forward to `X_{H_T}` (lines 2890–2903). -/
theorem twoParticle_soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian
    {m lam : ℝ} (hm : m ≠ 0) (hlam : lam ≠ 0)
    {u : (E × E) × (E × E)}
    (hu : u ∈ firstOrderConstraintSet (twoParticleLagrangian m lam) twoParticleDomain)
    {G₀ : (E × E) × (E × E) → (E × E) × (E × E)}
    (hG₀ : G₀ u ∈ vertNullSubspace (twoParticleLagrangian m lam) u)
    {uPlusLag uMinusLag : (E × E) × (E × E) → ℝ}
    {uPlusHam uMinusHam : (E × E) × StrongDual ℝ (E × E) → ℝ}
    (huP : DifferentiableAt ℝ uPlusHam (linearLegendreMap (twoParticleLagrangian m lam) u))
    (huM : DifferentiableAt ℝ uMinusHam (linearLegendreMap (twoParticleLagrangian m lam) u))
    (hEqP : uPlusLag u = uPlusHam (linearLegendreMap (twoParticleLagrangian m lam) u))
    (hEqM : uMinusLag u = uMinusHam (linearLegendreMap (twoParticleLagrangian m lam) u)) :
    let L := twoParticleLagrangian (E := E) m lam
    let X_EL := twoParticleSolvfBar m lam +
      (fun x ↦ uPlusLag x • twoParticleSymmPlus m lam x) +
      (fun x ↦ uMinusLag x • twoParticleSymmMinus m lam x) + G₀
    let H_T := twoParticleTotalHam m lam uPlusHam uMinusHam
    fderiv ℝ (linearLegendreMap L) u (X_EL u) =
      (strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField H_T
        (linearLegendreMap L u) := by
  intro L X_EL H_T
  rcases (mem_firstOrderConstraintSet_twoParticleLagrangian_iff hm hlam).mp hu with ⟨huD, hγ⟩
  let s := linearLegendreMap L u
  have hmem : s ∈ linearLegendreMap L '' twoParticleDomain := ⟨u, huD, rfl⟩
  rw [image_linearLegendreMap_twoParticleLagrangian hm lam] at hmem
  have hXHT := hamiltonianVectorField_twoParticleTotalHam_on_primary hm lam
    hmem.1 hmem.2.1 hmem.2.2.1 hmem.2.2.2 huP huM
  have hL : ContDiffAt ℝ 2 L u :=
    ((contDiffOn_twoParticleLagrangian m lam).contDiffAt
      (isOpen_twoParticleDomain.mem_nhds huD)).of_le (by simp)
  have hG0_ker : fderiv ℝ (linearLegendreMap L) u (G₀ u) = 0 :=
    LinearMap.mem_ker.mp (by rw [ker_fderiv_linearLegendreMap hL]; exact hG₀)
  have hXbar : fderiv ℝ (linearLegendreMap L) u (twoParticleSolvfBar m lam u) =
      (strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
        (twoParticleHamC m lam) s :=
    ((hamiltonianVectorField_twoParticleHamC_eq_pushforward_iff hm lam huD).mpr
      (by rw [hγ, mul_zero])).symm
  dsimp only [X_EL, Pi.add_apply]
  rw [map_add, map_add, map_add, map_smul, map_smul, hG0_ker, add_zero, hXbar,
    fderiv_linearLegendreMap_twoParticleSymmPlus m lam huD,
    fderiv_linearLegendreMap_twoParticleSymmMinus hm lam huD, hEqP, hEqM, hXHT]

/-- Primary constraints are in involution: `{γ^{[0]}_{(+)}, γ^{[0]}_{(-)}} = 0`. -/
theorem poissonBracket_twoParticlePrimaryConstraints (lam : ℝ)
    {s : (E × E) × StrongDual ℝ (E × E)} (hq₁ : s.1.1 ≠ 0) (hq₂ : s.1.2 ≠ 0) :
    (strongDualCotangentSymplecticForm (V := E × E)).poissonBracket
        twoParticlePrimaryConstraintPlus (twoParticlePrimaryConstraintMinus lam) s = 0 := by
  rcases s with ⟨⟨q₁, q₂⟩, p⟩
  rw [SymplecticForm.poissonBracket_eq_fderiv,
    (hasFDerivAt_twoParticlePrimaryConstraintPlus ((q₁, q₂), p)).fderiv,
    hamiltonianVectorField_twoParticlePrimaryConstraintMinus lam hq₁ hq₂]
  simp only [add_apply, sub_apply, neg_apply, comp_apply, coe_fst', coe_snd', apply_apply,
    pairInnerDual_apply, twoParticleNegSndCLM_apply, real_inner_smul_left,
    inner_angularProj_self_right, mul_zero, add_zero]
  ring

private theorem twoParticle_s2_eval_LVec {m : ℝ} (hm : m ≠ 0) (lam : ℝ)
    {s : (E × E) × StrongDual ℝ (E × E)} (hq₁ : s.1.1 ≠ 0) (hq₂ : s.1.2 ≠ 0)
    (hp : twoParticlePrimaryConstraintPlus s = 0)
    (hmn : twoParticlePrimaryConstraintMinus lam s = 0) :
    s.2 ((‖s.1.1‖ / m) • twoParticleLVec₁ lam s, 0) =
      (‖twoParticleLVec₁ lam s‖ ^ 2 -
        (lam / 2) * ⟪radialUnit s.1.2, twoParticleLVec₁ lam s⟫_ℝ) / m ∧
    s.2 (0, (‖s.1.2‖ / m) • twoParticleLVec₂ lam s) =
      (‖twoParticleLVec₂ lam s‖ ^ 2 +
        (lam / 2) * ⟪radialUnit s.1.1, twoParticleLVec₂ lam s⟫_ℝ) / m := by
  have hnq₁ : ‖s.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hq₁
  have hnq₂ : ‖s.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hq₂
  have ⟨h1, h2⟩ := twoParticle_inner_momDualVec_LVec lam hq₁ hq₂ hp hmn
  rw [real_inner_comm] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [← inner_twoParticleMomDualVec₁, real_inner_smul_right, h1]
    field_simp [hm, hnq₁]
  · rw [← inner_twoParticleMomDualVec₂, real_inner_smul_right, h2]
    field_simp [hm, hnq₂]

/-- Poisson bracket of `γ^{[0]}_{(+)}` with `H_T` vanishes identically on `P_C^{[0]}` (first-class
constraint generating `Sym`). -/
theorem poissonBracket_twoParticlePrimaryConstraintPlus_totalHamiltonian {m : ℝ} (hm : m ≠ 0)
    (lam : ℝ) {uPlus uMinus : (E × E) × StrongDual ℝ (E × E) → ℝ}
    {s : (E × E) × StrongDual ℝ (E × E)} (hq₁ : s.1.1 ≠ 0) (hq₂ : s.1.2 ≠ 0)
    (hp : twoParticlePrimaryConstraintPlus s = 0)
    (hmn : twoParticlePrimaryConstraintMinus lam s = 0)
    (huP : DifferentiableAt ℝ uPlus s) (huM : DifferentiableAt ℝ uMinus s) :
    (strongDualCotangentSymplecticForm (V := E × E)).poissonBracket
        twoParticlePrimaryConstraintPlus (twoParticleTotalHam m lam uPlus uMinus) s = 0 := by
  rw [SymplecticForm.poissonBracket_eq_fderiv,
    hamiltonianVectorField_twoParticleTotalHam_on_primary hm lam hq₁ hq₂ hp hmn huP huM,
    map_add, map_add, map_smul, map_smul]
  have hself : fderiv ℝ twoParticlePrimaryConstraintPlus s
      ((strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
        twoParticlePrimaryConstraintPlus s) = 0 := by
    rw [(hasFDerivAt_twoParticlePrimaryConstraintPlus s).fderiv,
      hamiltonianVectorField_twoParticlePrimaryConstraintPlus]
    simp only [add_apply, comp_apply, coe_fst', coe_snd', apply_apply, neg_apply]; ring
  have hcross : fderiv ℝ twoParticlePrimaryConstraintPlus s
      ((strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
        (twoParticlePrimaryConstraintMinus lam) s) = 0 := by
    rw [← SymplecticForm.poissonBracket_eq_fderiv]
    exact poissonBracket_twoParticlePrimaryConstraints lam hq₁ hq₂
  have hmain : fderiv ℝ twoParticlePrimaryConstraintPlus s
      ((strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
        (twoParticleHamC m lam) s) = 0 := by
    have ⟨hL₁_orth, hL₂_orth⟩ :=
      (inner_radialUnit_twoParticleLVec_eq_zero_iff lam s).mpr ⟨hp, hmn⟩
    have hnq₁ : ‖s.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hq₁
    have hnq₂ : ‖s.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hq₂
    have ⟨h1, h2⟩ := twoParticle_s2_eval_LVec hm lam hq₁ hq₂ hp hmn
    rw [(hasFDerivAt_twoParticlePrimaryConstraintPlus s).fderiv,
      hamiltonianVectorField_twoParticleHamC hm lam hq₁ hq₂ hp hmn]
    simp only [add_apply, comp_apply, coe_fst', coe_snd', apply_apply, pairInnerDual_apply]
    have hsp : ((‖s.1.1‖ / m) • twoParticleLVec₁ lam s, (‖s.1.2‖ / m) • twoParticleLVec₂ lam s) =
        ((‖s.1.1‖ / m) • twoParticleLVec₁ lam s, (0 : E)) +
        ((0 : E), (‖s.1.2‖ / m) • twoParticleLVec₂ lam s) := by ext <;> simp
    rw [hsp, map_add, h1, h2]
    simp only [inner_sub_left, inner_neg_left, real_inner_smul_left]
    rw [show ⟪twoParticleLVec₁ lam s, s.1.1⟫_ℝ = 0 by
        rw [← norm_smul_radialUnit s.1.1, real_inner_smul_right, real_inner_comm, hL₁_orth,
          mul_zero],
      show ⟪twoParticleLVec₂ lam s, s.1.2⟫_ℝ = 0 by
        rw [← norm_smul_radialUnit s.1.2, real_inner_smul_right, real_inner_comm, hL₂_orth,
          mul_zero],
      show ⟪twoParticleLVec₂ lam s, s.1.1⟫_ℝ =
          ‖s.1.1‖ * ⟪radialUnit s.1.1, twoParticleLVec₂ lam s⟫_ℝ by
        nth_rw 1 [← norm_smul_radialUnit s.1.1]
        rw [real_inner_smul_right, real_inner_comm],
      show ⟪twoParticleLVec₁ lam s, s.1.2⟫_ℝ =
          ‖s.1.2‖ * ⟪radialUnit s.1.2, twoParticleLVec₁ lam s⟫_ℝ by
        nth_rw 1 [← norm_smul_radialUnit s.1.2]
        rw [real_inner_smul_right, real_inner_comm],
      show ⟪radialUnit s.1.1, s.1.1⟫_ℝ = ‖s.1.1‖ by
        rw [radialUnit_def, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hnq₁],
      show ⟪radialUnit s.1.2, s.1.2⟫_ℝ = ‖s.1.2‖ by
        rw [radialUnit_def, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hnq₂]]
    field_simp [hm, hnq₁, hnq₂]; ring
  rw [hmain, hself, hcross]; simp

/-- Poisson bracket of `γ^{[0]}_{(-)}` with `H_T` on `P_C^{[0]}` generates the secondary
constraint `γ^{[1]}`: `{γ^{[0]}_{(-)}, H_T} = 2 * lam * γ^{[1]}` (under `TauCeti`'s convention
`{F, G} = dF(X_G)`). -/
theorem poissonBracket_twoParticlePrimaryConstraintMinus_totalHamiltonian {m : ℝ} (hm : m ≠ 0)
    (lam : ℝ) {uPlus uMinus : (E × E) × StrongDual ℝ (E × E) → ℝ}
    {s : (E × E) × StrongDual ℝ (E × E)} (hq₁ : s.1.1 ≠ 0) (hq₂ : s.1.2 ≠ 0)
    (hp : twoParticlePrimaryConstraintPlus s = 0)
    (hmn : twoParticlePrimaryConstraintMinus lam s = 0)
    (huP : DifferentiableAt ℝ uPlus s) (huM : DifferentiableAt ℝ uMinus s) :
    (strongDualCotangentSymplecticForm (V := E × E)).poissonBracket
        (twoParticlePrimaryConstraintMinus lam) (twoParticleTotalHam m lam uPlus uMinus) s =
      2 * lam * twoParticleConstraintHam m lam s := by
  rw [SymplecticForm.poissonBracket_eq_fderiv,
    hamiltonianVectorField_twoParticleTotalHam_on_primary hm lam hq₁ hq₂ hp hmn huP huM,
    map_add, map_add, map_smul, map_smul]
  have hself : fderiv ℝ (twoParticlePrimaryConstraintMinus lam) s
      ((strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
        (twoParticlePrimaryConstraintMinus lam) s) = 0 := by
    rw [← SymplecticForm.poissonBracket_eq_fderiv, SymplecticForm.poissonBracket_self]
  have hcross : fderiv ℝ (twoParticlePrimaryConstraintMinus lam) s
      ((strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
        twoParticlePrimaryConstraintPlus s) = 0 := by
    rw [← neg_eq_zero, ← SymplecticForm.poissonBracket_eq_neg_fderiv]
    exact poissonBracket_twoParticlePrimaryConstraints lam hq₁ hq₂
  have hmain : fderiv ℝ (twoParticlePrimaryConstraintMinus lam) s
      ((strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField
        (twoParticleHamC m lam) s) = 2 * lam * twoParticleConstraintHam m lam s := by
    have ⟨hL₁_orth, hL₂_orth⟩ :=
      (inner_radialUnit_twoParticleLVec_eq_zero_iff lam s).mpr ⟨hp, hmn⟩
    have hnq₁ : ‖s.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hq₁
    have hnq₂ : ‖s.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hq₂
    have ⟨h1, h2⟩ := twoParticle_s2_eval_LVec hm lam hq₁ hq₂ hp hmn
    rw [(hasFDerivAt_twoParticlePrimaryConstraintMinus lam hq₁ hq₂).fderiv,
      hamiltonianVectorField_twoParticleHamC hm lam hq₁ hq₂ hp hmn]
    simp only [add_apply, comp_apply, coe_fst', coe_snd', apply_apply, twoParticleNegSndCLM_apply,
      pairInnerDual_apply]
    have hsp : ((‖s.1.1‖ / m) • twoParticleLVec₁ lam s,
        -((‖s.1.2‖ / m) • twoParticleLVec₂ lam s)) =
        ((‖s.1.1‖ / m) • twoParticleLVec₁ lam s, (0 : E)) -
        ((0 : E), (‖s.1.2‖ / m) • twoParticleLVec₂ lam s) := by ext <;> simp
    rw [hsp, map_sub, h1, h2]
    simp only [inner_sub_left, inner_neg_left, inner_neg_right, real_inner_smul_left,
      real_inner_smul_right, twoParticleConstraintHam_def]
    rw [inner_angularProj_left s.1.1 (radialUnit s.1.2) (twoParticleLVec₁ lam s),
      (angularProj_eq_self_iff s.1.1 (twoParticleLVec₁ lam s)).mpr hL₁_orth,
      inner_angularProj_left s.1.2 (radialUnit s.1.1) (twoParticleLVec₂ lam s),
      (angularProj_eq_self_iff s.1.2 (twoParticleLVec₂ lam s)).mpr hL₂_orth,
      show ⟪twoParticleLVec₁ lam s, s.1.1⟫_ℝ = 0 by
        rw [← norm_smul_radialUnit s.1.1, real_inner_smul_right, real_inner_comm, hL₁_orth,
          mul_zero],
      show ⟪twoParticleLVec₂ lam s, s.1.2⟫_ℝ = 0 by
        rw [← norm_smul_radialUnit s.1.2, real_inner_smul_right, real_inner_comm, hL₂_orth,
          mul_zero],
      show ⟪twoParticleLVec₂ lam s, s.1.1⟫_ℝ =
          ‖s.1.1‖ * ⟪radialUnit s.1.1, twoParticleLVec₂ lam s⟫_ℝ by
        nth_rw 1 [← norm_smul_radialUnit s.1.1]
        rw [real_inner_smul_right, real_inner_comm],
      show ⟪twoParticleLVec₁ lam s, s.1.2⟫_ℝ =
          ‖s.1.2‖ * ⟪radialUnit s.1.2, twoParticleLVec₁ lam s⟫_ℝ by
        nth_rw 1 [← norm_smul_radialUnit s.1.2]
        rw [real_inner_smul_right, real_inner_comm],
      show ⟪radialUnit s.1.1, s.1.1⟫_ℝ = ‖s.1.1‖ by
        rw [radialUnit_def, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hnq₁],
      show ⟪radialUnit s.1.2, s.1.2⟫_ℝ = ‖s.1.2‖ by
        rw [radialUnit_def, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hnq₂]]
    field_simp [hm, hnq₁, hnq₂]; ring
  rw [hmain, hself, hcross]; simp

/-- Dirac–Bergmann secondary constraint stability `{γ^{[1]}, H_T} = 0` on
`P_C^{[0]} ∩ {γ^{[1]} = 0}` uniquely determines `u^{(-)} = twoParticleMultMinusHam m lam s` and
leaves `u^{(+)}` completely undetermined (lines 2890–2903). -/
theorem poissonBracket_twoParticleConstraintHam_totalHamiltonian_eq_zero_iff
    {m lam : ℝ} (hm : m ≠ 0) (hlam : lam ≠ 0)
    {u : (E × E) × (E × E)}
    (hu : u ∈ firstOrderConstraintSet (twoParticleLagrangian m lam) twoParticleDomain)
    (hnc : 1 - ⟪radialUnit u.1.1, radialUnit u.1.2⟫_ℝ ^ 2 ≠ 0)
    {uPlus uMinus : (E × E) × StrongDual ℝ (E × E) → ℝ}
    (huP : DifferentiableAt ℝ uPlus (linearLegendreMap (twoParticleLagrangian m lam) u))
    (huM : DifferentiableAt ℝ uMinus (linearLegendreMap (twoParticleLagrangian m lam) u)) :
    let L := twoParticleLagrangian (E := E) m lam
    let s := linearLegendreMap L u
    (strongDualCotangentSymplecticForm (V := E × E)).poissonBracket
        (twoParticleConstraintHam m lam) (twoParticleTotalHam m lam uPlus uMinus) s = 0 ↔
      uMinus s = twoParticleMultMinusHam m lam s := by
  intro L s
  dsimp only [L, s]
  rcases (mem_firstOrderConstraintSet_twoParticleLagrangian_iff hm hlam).mp hu with ⟨huD, hγ⟩
  have hu' := mem_twoParticleDomain_iff.mp huD
  have hs1 : (linearLegendreMap (twoParticleLagrangian (E := E) m lam) u).1 = u.1 :=
    linearLegendreMap_fst _ u
  have hs11 : (linearLegendreMap (twoParticleLagrangian (E := E) m lam) u).1.1 ≠ 0 := by
    rw [congr_arg Prod.fst hs1]; exact hu'.1
  have hs12 : (linearLegendreMap (twoParticleLagrangian (E := E) m lam) u).1.2 ≠ 0 := by
    rw [congr_arg Prod.snd hs1]; exact hu'.2
  let s₀ := linearLegendreMap (twoParticleLagrangian (E := E) m lam) u
  have hL_diff : DifferentiableAt ℝ (linearLegendreMap (twoParticleLagrangian (E := E) m lam)) u :=
    (contDiffAt_linearLegendreMap (m := 1) (n := 2)
      (((contDiffOn_twoParticleLagrangian m lam).contDiffAt
        (isOpen_twoParticleDomain.mem_nhds huD)).of_le (by simp))
      (by norm_num)).differentiableAt (by simp)
  have hγ_ham_diff : DifferentiableAt ℝ (twoParticleConstraintHam m lam) s₀ := by
    have h1 : DifferentiableAt ℝ (fun x : (E × E) × StrongDual ℝ (E × E) ↦ radialUnit x.1.1) s₀ :=
      ((hasFDerivAt_radialUnit hs11).comp s₀
        ((hasFDerivAt_fst (𝕜 := ℝ)).comp s₀ (hasFDerivAt_fst (𝕜 := ℝ)))).differentiableAt
    have h2 : DifferentiableAt ℝ (fun x : (E × E) × StrongDual ℝ (E × E) ↦ radialUnit x.1.2) s₀ :=
      ((hasFDerivAt_radialUnit hs12).comp s₀
        ((hasFDerivAt_snd (𝕜 := ℝ)).comp s₀ (hasFDerivAt_fst (𝕜 := ℝ)))).differentiableAt
    have hL₁ : DifferentiableAt ℝ (twoParticleLVec₁ lam) s₀ :=
      (hasFDerivAt_twoParticleLVec₁ lam hs11 hs12).differentiableAt
    have hL₂ : DifferentiableAt ℝ (twoParticleLVec₂ lam) s₀ :=
      (hasFDerivAt_twoParticleLVec₂ lam hs11 hs12).differentiableAt
    have heq : (twoParticleConstraintHam (E := E) m lam) = fun x ↦
        (⟪radialUnit x.1.1, twoParticleLVec₂ lam x⟫_ℝ +
          ⟪radialUnit x.1.2, twoParticleLVec₁ lam x⟫_ℝ) * m⁻¹ := by
      ext x; rw [twoParticleConstraintHam_def, div_eq_mul_inv]
    rw [heq]
    exact ((h1.inner ℝ hL₂).add (h2.inner ℝ hL₁)).mul_const m⁻¹
  have hpush := twoParticle_soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian
    hm hlam hu (G₀ := fun _ ↦ 0) (Submodule.zero_mem _)
    (uPlusLag := fun _ ↦ uPlus s₀) (uMinusLag := fun _ ↦ uMinus s₀)
    huP huM rfl rfl
  simp only [Pi.add_apply, add_zero] at hpush
  have hcomp_eq :
      (twoParticleConstraintHam m lam ∘ linearLegendreMap (twoParticleLagrangian (E := E) m lam))
        =ᶠ[𝓝 u] twoParticleConstraint := by
    filter_upwards [isOpen_twoParticleDomain.mem_nhds huD] with x hx
    exact twoParticleConstraintHam_comp_linearLegendreMap hm lam hx
  have hc := fderiv_comp u hγ_ham_diff hL_diff
  rw [hcomp_eq.fderiv_eq] at hc
  let V : (E × E) × (E × E) :=
    twoParticleSolvfBar m lam u + (uPlus s₀) • twoParticleSymmPlus m lam u +
      (uMinus s₀) • twoParticleSymmMinus m lam u
  have hchain : fderiv ℝ (twoParticleConstraintHam m lam) s₀
      (fderiv ℝ (linearLegendreMap (twoParticleLagrangian (E := E) m lam)) u V) =
      fderiv ℝ twoParticleConstraint u V :=
    (congr_arg (fun f : ((E × E) × (E × E)) →L[ℝ] ℝ ↦ f V) hc).symm
  have hstab := twoParticleSoelvf_constraintStability_iff hm hlam huD hnc
    (fun _ ↦ uPlus s₀) (fun _ ↦ uMinus s₀)
  rw [SymplecticForm.poissonBracket_eq_fderiv, ← hpush, hchain, hstab,
    twoParticleMultMinusHam_comp_linearLegendreMap hm lam huD]

/-- **Note V.B.8** (Eq. (147), lines 2895–2901): on `EuclideanSpace ℝ (Fin 2)` at the
non-collinear point
`q₁ = (5, 0)`, `q₂ = (3, 4)`, `v₁ = (0, 1)`, `v₂ = (-4/5, 3/5)` on `P_L^{[1]}`, the printed
formula `(1 / (2λ)) * (L₁·L₂/m + λ (q̂₁·q̂₂)(q̂₁·L₂) - (q̂₁·q̂₂) H_C) / (1 - (q̂₁·q̂₂)²)` disagrees
with the true `twoParticleMultMinusHam` (which equals `3 / 40` independently of `m ≠ 0`) at both
`m = 1` (wrong sign: `3 / 40 ≠ -3 / 40`) and `m = 2` (wrong sign and missing `/ m`:
`3 / 40 ≠ -3 / 20`). -/
theorem twoParticleMultMinusHam_typo_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let q₁ : E := !₂[5, 0]
    let q₂ : E := !₂[3, 4]
    let v₁ : E := !₂[0, 1]
    let v₂ : E := !₂[-4 / 5, 3 / 5]
    let u : (E × E) × (E × E) := ((q₁, q₂), (v₁, v₂))
    let printedMult (m lam : ℝ) (s : (E × E) × StrongDual ℝ (E × E)) : ℝ :=
      (1 / (2 * lam)) *
        ((⟪twoParticleLVec₁ lam s, twoParticleLVec₂ lam s⟫_ℝ / m +
            lam * ⟪radialUnit s.1.1, radialUnit s.1.2⟫_ℝ *
              ⟪radialUnit s.1.1, twoParticleLVec₂ lam s⟫_ℝ -
            ⟪radialUnit s.1.1, radialUnit s.1.2⟫_ℝ * twoParticleHamC m lam s) /
          (1 - ⟪radialUnit s.1.1, radialUnit s.1.2⟫_ℝ ^ 2))
    let s₁ := linearLegendreMap (twoParticleLagrangian 1 1) u
    let s₂ := linearLegendreMap (twoParticleLagrangian 2 1) u
    u ∈ twoParticleDomain ∧ twoParticleConstraint u = 0 ∧
    twoParticleMultMinusHam 1 1 s₁ = 3 / 40 ∧
    printedMult 1 1 s₁ = -3 / 40 ∧
    twoParticleMultMinusHam 1 1 s₁ ≠ printedMult 1 1 s₁ ∧
    twoParticleMultMinusHam 2 1 s₂ = 3 / 40 ∧
    printedMult 2 1 s₂ = -3 / 20 ∧
    twoParticleMultMinusHam 2 1 s₂ ≠ printedMult 2 1 s₂ := by
  intro E q₁ q₂ v₁ v₂ u printedMult s₁ s₂
  have hq₁_ne : q₁ ≠ 0 := fun h ↦ by simpa [q₁] using congr_arg (fun x : E ↦ x 0) h
  have hq₂_ne : q₂ ≠ 0 := fun h ↦ by simpa [q₂] using congr_arg (fun x : E ↦ x 0) h
  have hu : u ∈ twoParticleDomain := mem_twoParticleDomain_iff.mpr ⟨hq₁_ne, hq₂_ne⟩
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
  have hv₁v₁ : ⟪v₁, v₁⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [v₁]
  have hv₂v₂ : ⟪v₂, v₂⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [v₂]
  have hv₁v₂ : ⟪v₁, v₂⟫_ℝ = 3 / 5 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [v₁, v₂]
  have hγ : twoParticleConstraint u = 0 := by
    rw [twoParticleConstraint_apply, hp₁v₁, hp₂v₂, hnq₁, hnq₂, hr₂v₁, hr₁v₂]; norm_num
  have eval_both : ∀ (m : ℝ), m ≠ 0 →
      let s := linearLegendreMap (twoParticleLagrangian m 1) u
      twoParticleMultMinusHam m 1 s = 3 / 40 ∧
      printedMult m 1 s = -3 * m / 40 := by
    intro m hm s
    have hs1 : s.1 = (q₁, q₂) := linearLegendreMap_fst (twoParticleLagrangian m 1) u
    have hs11 : s.1.1 = q₁ := congr_arg Prod.fst hs1
    have hs12 : s.1.2 = q₂ := congr_arg Prod.snd hs1
    have hγH : twoParticleConstraintHam m 1 s = 0 :=
      (twoParticleConstraintHam_comp_linearLegendreMap hm 1 hu).trans hγ
    have hL₁ : twoParticleLVec₁ 1 s = (m / 5) • v₁ := by
      dsimp only [s]; rw [twoParticleLVec₁_linearLegendreMap m 1 hu]; simp [u, hnq₁, hp₁v₁]
    have hL₂ : twoParticleLVec₂ 1 s = (m / 5) • v₂ := by
      dsimp only [s]; rw [twoParticleLVec₂_linearLegendreMap m 1 hu]; simp [u, hnq₂, hp₂v₂]
    have hHC : twoParticleHamC m 1 s = m / 25 := by
      dsimp only [s]
      rw [twoParticleHamC_comp_linearLegendreMap hm 1 hu,
        lagrangianLinearEnergy_twoParticleLagrangian]
      simp only [u, hp₁v₁, hp₂v₂, hnq₁, hnq₂, hv₁v₁, hv₂v₂]; ring
    have hdotL : ⟪twoParticleLVec₁ 1 s, twoParticleLVec₂ 1 s⟫_ℝ = 3 * m ^ 2 / 125 := by
      rw [hL₁, hL₂, real_inner_smul_left, real_inner_smul_right, hv₁v₂]; ring
    have hr₁L₂ : ⟪radialUnit s.1.1, twoParticleLVec₂ 1 s⟫_ℝ = -4 * m / 25 := by
      rw [hs11, hL₂, real_inner_smul_right, hr₁v₂]; ring
    refine ⟨?_, ?_⟩
    · rw [twoParticleMultMinusHam_eq_of_constraint_eq_zero hm 1 hγH]
      rw [hr₁L₂, hs11, hs12, hdotL, hHC, hr₁r₂]; field_simp [hm]; ring
    · dsimp only [printedMult]
      rw [hr₁L₂, hs11, hs12, hdotL, hHC, hr₁r₂]; field_simp [hm]; ring
  have ⟨ht1, hp1⟩ := eval_both 1 one_ne_zero
  have ⟨ht2, hp2⟩ := eval_both 2 two_ne_zero
  have ht1' : twoParticleMultMinusHam 1 1 s₁ = 3 / 40 := by linarith [ht1]
  have hp1' : printedMult 1 1 s₁ = -3 / 40 := by linarith [hp1]
  have ht2' : twoParticleMultMinusHam 2 1 s₂ = 3 / 40 := by linarith [ht2]
  have hp2' : printedMult 2 1 s₂ = -3 / 20 := by linarith [hp2]
  exact ⟨hu, hγ, ht1', hp1', by rw [ht1', hp1']; norm_num, ht2', hp2',
    by rw [ht2', hp2']; norm_num⟩

/-- Comprehensive non-vacuous Euclidean witness on `E = EuclideanSpace ℝ (Fin 2)` (`m = 1`,
`lam = 1`) certifying all Section V.B properties jointly: almost regularity (`N₀ = 2`), SOELVF
energy solution `X̄_L`, `P_{(+)} ∈ Sym` and `P_{(-)} ∉ Sym`, exact Legendre image `P_C^{[0]}`,
`H_C(FL u) = E₂(u)`, `γ^{[1]}(FL u) = 0`, SOELVF pushforward to `X_{H_T}`, primary constraint
Poisson brackets, and secondary constraint stability determining `u^{(-)} = 3 / 40`. -/
theorem conformalTwoParticle_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let L := twoParticleLagrangian (E := E) 1 1
    let q₁ : E := !₂[5, 0]
    let q₂ : E := !₂[3, 4]
    let v₁ : E := !₂[0, 1]
    let v₂ : E := !₂[-4 / 5, 3 / 5]
    let u : (E × E) × (E × E) := ((q₁, q₂), (v₁, v₂))
    let s := linearLegendreMap L u
    let H_T := twoParticleTotalHam (E := E) 1 1 (fun _ ↦ 7) (fun _ ↦ 3 / 40)
    IsAlmostRegularLagrangianOn L twoParticleDomain 2 ∧
    IsEulerLagrangeEnergySolutionOn L twoParticleDomain (twoParticleSolvfBar 1 1) ∧
    IsSymmetryGeneratorOn L twoParticleDomain (twoParticleSolvfBar 1 1) (twoParticleSymmPlus 1 1) ∧
    ¬ IsSymmetryGeneratorOn L twoParticleDomain (twoParticleSolvfBar 1 1)
        (twoParticleSymmMinus 1 1) ∧
    u ∈ firstOrderConstraintSet L twoParticleDomain ∧
    twoParticleHamC 1 1 s = lagrangianLinearEnergy L u ∧
    twoParticlePrimaryConstraintPlus s = 0 ∧
    twoParticlePrimaryConstraintMinus 1 s = 0 ∧
    twoParticleConstraintHam 1 1 s = 0 ∧
    fderiv ℝ (linearLegendreMap L) u
        (twoParticleSolvfBar 1 1 u + (7 : ℝ) • twoParticleSymmPlus 1 1 u +
          (3 / 40 : ℝ) • twoParticleSymmMinus 1 1 u) =
      (strongDualCotangentSymplecticForm (V := E × E)).hamiltonianVectorField H_T s ∧
    (strongDualCotangentSymplecticForm (V := E × E)).poissonBracket
        twoParticlePrimaryConstraintPlus H_T s = 0 ∧
    (strongDualCotangentSymplecticForm (V := E × E)).poissonBracket
        (twoParticlePrimaryConstraintMinus 1) H_T s = 0 ∧
    (strongDualCotangentSymplecticForm (V := E × E)).poissonBracket
        (twoParticleConstraintHam 1 1) H_T s = 0 := by
  intro E L q₁ q₂ v₁ v₂ u s H_T
  have hce := twoParticleMultMinusHam_typo_counterexample
  have huD : u ∈ twoParticleDomain := hce.1
  have hγ : twoParticleConstraint u = 0 := hce.2.1
  have hmult : twoParticleMultMinusHam 1 1 s = 3 / 40 := hce.2.2.1
  have huP1 : u ∈ firstOrderConstraintSet L twoParticleDomain :=
    (mem_firstOrderConstraintSet_twoParticleLagrangian_iff one_ne_zero one_ne_zero).mpr ⟨huD, hγ⟩
  have hmem : s ∈ linearLegendreMap L '' twoParticleDomain := ⟨u, huD, rfl⟩
  rw [image_linearLegendreMap_twoParticleLagrangian one_ne_zero 1] at hmem
  have hdim : 2 ≤ Module.finrank ℝ E := by simp [E]
  have hnc : 1 - ⟪radialUnit q₁, radialUnit q₂⟫_ℝ ^ 2 ≠ 0 := by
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
    rw [hr₁, hr₂, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hγH : twoParticleConstraintHam 1 1 s = 0 :=
    (twoParticleConstraintHam_comp_linearLegendreMap one_ne_zero 1 huD).trans hγ
  have hpush := twoParticle_soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian
    one_ne_zero one_ne_zero huP1 (G₀ := fun _ ↦ 0) (Submodule.zero_mem _)
    (uPlusLag := fun _ ↦ 7) (uMinusLag := fun _ ↦ 3 / 40)
    (uPlusHam := fun _ ↦ 7) (uMinusHam := fun _ ↦ 3 / 40)
    (differentiableAt_const 7) (differentiableAt_const (3 / 40)) rfl rfl
  simp only [Pi.add_apply, add_zero] at hpush
  have hpbM := poissonBracket_twoParticlePrimaryConstraintMinus_totalHamiltonian one_ne_zero 1
    hmem.1 hmem.2.1 hmem.2.2.1 hmem.2.2.2 (differentiableAt_const 7)
    (differentiableAt_const (3 / 40))
  rw [hγH, mul_zero] at hpbM
  refine ⟨isAlmostRegularLagrangianOn_twoParticleLagrangian one_ne_zero,
    isEulerLagrangeEnergySolutionOn_twoParticleSolvfBar one_ne_zero,
    isSymmetryGeneratorOn_twoParticleSymmPlus one_ne_zero,
    not_isSymmetryGeneratorOn_twoParticleSymmMinus hdim one_ne_zero one_ne_zero,
    huP1,
    twoParticleHamC_comp_linearLegendreMap one_ne_zero 1 huD,
    hmem.2.2.1, hmem.2.2.2, hγH, hpush,
    poissonBracket_twoParticlePrimaryConstraintPlus_totalHamiltonian one_ne_zero 1
      hmem.1 hmem.2.1 hmem.2.2.1 hmem.2.2.2 (differentiableAt_const 7)
      (differentiableAt_const (3 / 40)),
    hpbM,
    (poissonBracket_twoParticleConstraintHam_totalHamiltonian_eq_zero_iff
      one_ne_zero one_ne_zero huP1 hnc
      (differentiableAt_const 7) (differentiableAt_const (3 / 40))).mpr hmult.symm⟩

end TotalHamiltonianAndWitness

end Papers.arxiv_2006_02614
