module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangqin Zhang, Yisong Yang, "Yang–Mills
   monopoles in extremal Reissner–Nordström black hole metric", arXiv:2012.12452,
   https://arxiv.org/abs/2012.12452, DOI: https://doi.org/10.1063/5.0046290. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_12452.ActionAndWaveDefs

/-!
# Curved-Spacetime Yang–Mills Stress–Energy Tensor and Hamiltonian Energy Densities

Curved-spacetime Yang–Mills stress–energy tensor `T_{μν}`, mixed Hamiltonian energy density
`T^0_0 √|det g|`, reduced exterior and interior Hamiltonian densities `ℋ_W`, static energy
specializations, and angular `(θ, φ)` integrals under standard Lean axioms.

## Main declarations
`ymStressEnergy`, `ymEnergyDensityT00Upper`, `extHamiltonianDensity`,
`extHamiltonianDensity_static`, `intHamiltonianDensity`, `intHamiltonianDensity_static`,
`ymEnergyDensityT00Upper_extMetric`, `angular_integral_ymEnergyDensity_extMetric`,
`angular_integral_ymEnergyDensity_extMetric_static`, `ymEnergyDensityT00Upper_intMetric`,
`angular_integral_ymEnergyDensity_intMetric`, `angular_integral_ymEnergyDensity_intMetric_static`.

## Source correspondence & errata
`black-hole-ym.tex` (`arXiv:2012.12452`): Section 3 lines 315–335
(`\label{3.8}`, `\label{3.10}`, `\label{3.13}`, `\label{3.14}`).
Source discrepancies: None.
-/
public section
namespace Papers.arxiv_2012_12452

open MeasureTheory Set Filter
open scoped BigOperators Matrix Topology

/-! ### 4. Stress–Energy Tensor and Hamiltonian Energy Densities -/
section StressEnergyAndHamiltonian

/-- Curved-spacetime Yang–Mills stress–energy tensor
`T_{μν} = -F^a_{μα} g^{αβ} F^a_{νβ} + (1 / 4) g_{μν} (F^a_{γδ} g^{γα} g^{δβ} F^a_{αβ})`. -/
noncomputable def ymStressEnergy
    (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (F : Fin 3 → (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (y : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  -(∑ a : Fin 3, ∑ α : Fin 4, ∑ β : Fin 4, F a y μ α * gInv y α β * F a y ν β) +
    (1 / 4 : ℝ) * g y μ ν *
      (∑ a : Fin 3, ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        F a y γ δ * gInv y γ α * gInv y δ β * F a y α β)

theorem ymStressEnergy_def
    (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (F : Fin 3 → (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (y : Fin 4 → ℝ) (μ ν : Fin 4) :
    ymStressEnergy g gInv F y μ ν =
      -(∑ a : Fin 3, ∑ α : Fin 4, ∑ β : Fin 4, F a y μ α * gInv y α β * F a y ν β) +
        (1 / 4 : ℝ) * g y μ ν *
          (∑ a : Fin 3, ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            F a y γ δ * gInv y γ α * gInv y δ β * F a y α β) := by rfl

/-- Mixed energy density component `ℋ = T^0_0 = g^{00} T_{00}` (for diagonal `g^{0ν}`). -/
noncomputable def ymEnergyDensityT00Upper
    (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (F : Fin 3 → (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (y : Fin 4 → ℝ) : ℝ :=
  gInv y 0 0 * ymStressEnergy g gInv F y 0 0

theorem ymEnergyDensityT00Upper_def
    (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (F : Fin 3 → (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (y : Fin 4 → ℝ) :
    ymEnergyDensityT00Upper g gInv F y = gInv y 0 0 * ymStressEnergy g gInv F y 0 0 := by rfl

/-- Exterior time-dependent Hamiltonian energy density
`ℋ_W = (C² / 2) W_τ² + (2 C²)⁻¹ W_x² + (4 C²)⁻¹ (1 - W²)²`. -/
noncomputable def extHamiltonianDensity (u : ℝ → ℝ → ℝ) (τ x : ℝ) : ℝ :=
  (extC x ^ 2 / 2) * deriv (fun s ↦ u s x) τ ^ 2 +
    (2 * extC x ^ 2)⁻¹ * deriv (u τ) x ^ 2 +
    (4 * extC x ^ 2)⁻¹ * (1 - u τ x ^ 2) ^ 2

theorem extHamiltonianDensity_def (u : ℝ → ℝ → ℝ) (τ x : ℝ) :
    extHamiltonianDensity u τ x =
      (extC x ^ 2 / 2) * deriv (fun s ↦ u s x) τ ^ 2 +
        (2 * extC x ^ 2)⁻¹ * deriv (u τ) x ^ 2 +
        (4 * extC x ^ 2)⁻¹ * (1 - u τ x ^ 2) ^ 2 := by rfl

/-- Static specialization `extHamiltonianDensity (fun _ x ↦ W x) τ x = extEnergyDensity W x`. -/
theorem extHamiltonianDensity_static (W : ℝ → ℝ) (τ x : ℝ) :
    extHamiltonianDensity (fun _ x ↦ W x) τ x = extEnergyDensity W x := by
  rw [extHamiltonianDensity_def, extEnergyDensity_apply]
  simp only [deriv_const', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add]
  ring

/-- Interior time-dependent Hamiltonian energy density
`ℋ_W = (S² / 2) W_τ² + (2 S²)⁻¹ W_x² + (4 S²)⁻¹ (1 - W²)²`. -/
noncomputable def intHamiltonianDensity (u : ℝ → ℝ → ℝ) (τ x : ℝ) : ℝ :=
  (intS x ^ 2 / 2) * deriv (fun s ↦ u s x) τ ^ 2 +
    (2 * intS x ^ 2)⁻¹ * deriv (u τ) x ^ 2 +
    (4 * intS x ^ 2)⁻¹ * (1 - u τ x ^ 2) ^ 2

theorem intHamiltonianDensity_def (u : ℝ → ℝ → ℝ) (τ x : ℝ) :
    intHamiltonianDensity u τ x =
      (intS x ^ 2 / 2) * deriv (fun s ↦ u s x) τ ^ 2 +
        (2 * intS x ^ 2)⁻¹ * deriv (u τ) x ^ 2 +
        (4 * intS x ^ 2)⁻¹ * (1 - u τ x ^ 2) ^ 2 := by rfl

/-- Static specialization `intHamiltonianDensity (fun _ x ↦ W x) τ x = intEnergyDensity W x`. -/
theorem intHamiltonianDensity_static (W : ℝ → ℝ) (τ x : ℝ) :
    intHamiltonianDensity (fun _ x ↦ W x) τ x = intEnergyDensity W x := by
  rw [intHamiltonianDensity_def, intEnergyDensity_apply]
  simp only [deriv_const', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add]
  ring

private theorem diag4_monopole_energy_identity
    {u : ℝ → ℝ → ℝ} {y : Fin 4 → ℝ}
    (hu0 : DifferentiableAt ℝ (fun s ↦ u s (y 1)) (y 0))
    (hu1 : DifferentiableAt ℝ (u (y 0)) (y 1))
    {ω w : ℝ} (hω : 0 < ω) (hw : w ≠ 0) (hs : 0 < Real.sin (y 2)) :
    let g := Matrix.diagonal ![-ω, ω * w ^ 4, ω * w ^ 4, ω * w ^ 4 * Real.sin (y 2) ^ 2]
    let gInv := Matrix.diagonal ![-(ω⁻¹), (ω * w ^ 4)⁻¹, (ω * w ^ 4)⁻¹,
      (ω * w ^ 4 * Real.sin (y 2) ^ 2)⁻¹]
    ymEnergyDensityT00Upper (fun _ ↦ g) (fun _ ↦ gInv) (ymCurvatureComp (ymGaugeConn u)) y *
        Real.sqrt |g.det| =
      ((w ^ 2 / 4) * deriv (fun s ↦ u s (y 1)) (y 0) ^ 2 +
        (4 * w ^ 2)⁻¹ * deriv (u (y 0)) (y 1) ^ 2 +
        (8 * w ^ 2)⁻¹ * (1 - u (y 0) (y 1) ^ 2) ^ 2) * Real.sin (y 2) := by
  intro g gInv
  rw [ymEnergyDensityT00Upper_def, ymStressEnergy_def]
  have hdet : Real.sqrt |g.det| = ω ^ 2 * |w| ^ 6 * Real.sin (y 2) := by
    have hdet0 : g.det = -(ω ^ 4 * w ^ 12 * Real.sin (y 2) ^ 2) := by
      dsimp [g]; rw [Matrix.det_diagonal]; simp [Fin.prod_univ_four]; ring
    have hnn : 0 ≤ ω ^ 2 * |w| ^ 6 * Real.sin (y 2) := by positivity
    rw [hdet0, abs_neg, abs_of_nonneg (by positivity),
      show ω ^ 4 * w ^ 12 * Real.sin (y 2) ^ 2 =
        (ω ^ 2 * |w| ^ 6 * Real.sin (y 2)) ^ 2 by
        rw [mul_pow, mul_pow, show (|w| ^ 6) ^ 2 = (|w| ^ 2) ^ 6 by ring, sq_abs]; ring,
      Real.sqrt_sq hnn]
  have hcon := diag4_curvature_contract
    (F := fun a μ ν ↦ ymCurvatureComp (ymGaugeConn u) a y μ ν)
    (fun a μ ν ↦ ymCurvatureComp_swap _ a y μ ν)
    (fun a μ ↦ ymCurvatureComp_self _ a y μ)
    (d0 := -(ω⁻¹)) (d1 := (ω * w ^ 4)⁻¹) (d2 := (ω * w ^ 4)⁻¹)
    (d3 := (ω * w ^ 4 * Real.sin (y 2) ^ 2)⁻¹)
  have h00_term :
      (∑ a : Fin 3, ∑ α : Fin 4, ∑ β : Fin 4,
        ymCurvatureComp (ymGaugeConn u) a y 0 α * gInv α β *
          ymCurvatureComp (ymGaugeConn u) a y 0 β) =
      ∑ a : Fin 3,
        ((ω * w ^ 4)⁻¹ * ymCurvatureComp (ymGaugeConn u) a y 0 1 ^ 2 +
          (ω * w ^ 4)⁻¹ * ymCurvatureComp (ymGaugeConn u) a y 0 2 ^ 2 +
          (ω * w ^ 4 * Real.sin (y 2) ^ 2)⁻¹ *
            ymCurvatureComp (ymGaugeConn u) a y 0 3 ^ 2) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    let d : Fin 4 → ℝ := ![-(ω⁻¹), (ω * w ^ 4)⁻¹, (ω * w ^ 4)⁻¹,
      (ω * w ^ 4 * Real.sin (y 2) ^ 2)⁻¹]
    have hg : ∀ i j : Fin 4, gInv i j = if i = j then d i else 0 := Matrix.diagonal_apply d
    have hdiag : ∀ α : Fin 4,
        (∑ β : Fin 4, ymCurvatureComp (ymGaugeConn u) a y 0 α * gInv α β *
            ymCurvatureComp (ymGaugeConn u) a y 0 β) =
          d α * ymCurvatureComp (ymGaugeConn u) a y 0 α ^ 2 := fun α ↦ by
      rw [Finset.sum_eq_single α
        (fun β _ hne ↦ by simp only [hg α β, hne.symm, ↓reduceIte, mul_zero, zero_mul])
        (fun hmem ↦ absurd (Finset.mem_univ α) hmem)]
      simp only [hg α α, ↓reduceIte]; ring
    simp_rw [hdiag, Fin.sum_univ_four, ymCurvatureComp_self]
    have hd1 : d 1 = (ω * w ^ 4)⁻¹ := rfl
    have hd2 : d 2 = (ω * w ^ 4)⁻¹ := rfl
    have hd3 : d 3 = (ω * w ^ 4 * Real.sin (y 2) ^ 2)⁻¹ := rfl
    rw [hd1, hd2, hd3]
    ring
  have hg00 : g 0 0 = -ω := by simp [g]
  have hginv00 : gInv 0 0 = -(ω⁻¹) := by simp [gInv]
  have hcomp := (ymCurvatureComp_ymGaugeConn hu0 hu1).1
  rw [h00_term, hcon, hg00, hginv00, hdet, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [hcomp, monopoleCurvatureFormula_def]
  have hw2 : |w| ^ 6 = w ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul]
  rw [hw2]
  have hω0 := hω.ne'; have hs0 := hs.ne'
  field_simp [hω0, hw, hs0]
  ring

/-- Closed-form exterior 4D Hamiltonian energy density `T^0_0 √|det g|` under `extMetric M`. -/
theorem ymEnergyDensityT00Upper_extMetric {M : ℝ} (hM : 0 < M) {u : ℝ → ℝ → ℝ}
    {y : Fin 4 → ℝ} (hu0 : DifferentiableAt ℝ (fun s ↦ u s (y 1)) (y 0))
    (hu1 : DifferentiableAt ℝ (u (y 0)) (y 1)) (hθ : y 2 ∈ Set.Ioo 0 Real.pi) :
    ymEnergyDensityT00Upper (extMetric M) (extInvMetric M)
        (ymCurvatureComp (ymGaugeConn u)) y * Real.sqrt |(extMetric M y).det| =
      ((extC (y 1) ^ 2 / 4) * deriv (fun s ↦ u s (y 1)) (y 0) ^ 2 +
        (4 * extC (y 1) ^ 2)⁻¹ * deriv (u (y 0)) (y 1) ^ 2 +
        (8 * extC (y 1) ^ 2)⁻¹ * (1 - u (y 0) (y 1) ^ 2) ^ 2) * Real.sin (y 2) := by
  have h0 := diag4_monopole_energy_identity hu0 hu1
    (extOmega_pos hM.ne' (y 1)) (extC_pos (y 1)).ne' (Real.sin_pos_of_mem_Ioo hθ)
  simpa [ymEnergyDensityT00Upper_def, ymStressEnergy_def, extMetric_def, extInvMetric_def] using h0

/-- Angular `(θ, φ)` integral of the exterior 4D Hamiltonian energy density reduces to
`2π ℋ_W(τ, x)`. -/
theorem angular_integral_ymEnergyDensity_extMetric {M : ℝ} (hM : 0 < M) {u : ℝ → ℝ → ℝ}
    {τ x : ℝ} (hu0 : DifferentiableAt ℝ (fun s ↦ u s x) τ) (hu1 : DifferentiableAt ℝ (u τ) x) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
        ymEnergyDensityT00Upper (extMetric M) (extInvMetric M)
          (ymCurvatureComp (ymGaugeConn u)) ![τ, x, θ, φ] *
          Real.sqrt |(extMetric M ![τ, x, θ, φ]).det| =
      2 * Real.pi * extHamiltonianDensity u τ x := by
  refine intervalIntegral_eq_sin_of_Ioo fun φ θ hθ ↦ ?_
  have hpt := ymEnergyDensityT00Upper_extMetric hM (u := u) (y := ![τ, x, θ, φ])
    hu0 hu1 hθ
  change ymEnergyDensityT00Upper (extMetric M) (extInvMetric M)
      (ymCurvatureComp (ymGaugeConn u)) ![τ, x, θ, φ] *
      Real.sqrt |(extMetric M ![τ, x, θ, φ]).det| = _ at hpt
  have h0 : (![τ, x, θ, φ] : Fin 4 → ℝ) 0 = τ := rfl
  have h1 : (![τ, x, θ, φ] : Fin 4 → ℝ) 1 = x := rfl
  have h2 : (![τ, x, θ, φ] : Fin 4 → ℝ) 2 = θ := rfl
  rw [h0, h1, h2] at hpt
  rw [hpt, extHamiltonianDensity_def]; ring

/-- Static specialization of the angular integral of the exterior 4D energy density to
`2π extEnergyDensity W x`. -/
theorem angular_integral_ymEnergyDensity_extMetric_static {M : ℝ} (hM : 0 < M) {W : ℝ → ℝ}
    {τ x : ℝ} (hW : DifferentiableAt ℝ W x) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
        ymEnergyDensityT00Upper (extMetric M) (extInvMetric M)
          (ymCurvatureComp (ymGaugeConn (fun _ z ↦ W z))) ![τ, x, θ, φ] *
          Real.sqrt |(extMetric M ![τ, x, θ, φ]).det| =
      2 * Real.pi * extEnergyDensity W x := by
  rw [angular_integral_ymEnergyDensity_extMetric hM (differentiableAt_const (c := W x)) hW,
    extHamiltonianDensity_static]

/-- Closed-form interior 4D Hamiltonian energy density `T^0_0 √|det g|` under `intMetric M`. -/
theorem ymEnergyDensityT00Upper_intMetric {M : ℝ} (hM : 0 < M) {u : ℝ → ℝ → ℝ}
    {y : Fin 4 → ℝ} (hu0 : DifferentiableAt ℝ (fun s ↦ u s (y 1)) (y 0))
    (hu1 : DifferentiableAt ℝ (u (y 0)) (y 1)) (hx : y 1 < 0)
    (hθ : y 2 ∈ Set.Ioo 0 Real.pi) :
    ymEnergyDensityT00Upper (intMetric M) (intInvMetric M)
        (ymCurvatureComp (ymGaugeConn u)) y * Real.sqrt |(intMetric M y).det| =
      ((intS (y 1) ^ 2 / 4) * deriv (fun s ↦ u s (y 1)) (y 0) ^ 2 +
        (4 * intS (y 1) ^ 2)⁻¹ * deriv (u (y 0)) (y 1) ^ 2 +
        (8 * intS (y 1) ^ 2)⁻¹ * (1 - u (y 0) (y 1) ^ 2) ^ 2) * Real.sin (y 2) := by
  have h0 := diag4_monopole_energy_identity hu0 hu1
    (intOmega_pos hM.ne' hx.ne) (intS_ne_zero hx.ne) (Real.sin_pos_of_mem_Ioo hθ)
  simpa [ymEnergyDensityT00Upper_def, ymStressEnergy_def, intMetric_def, intInvMetric_def] using h0

/-- Angular `(θ, φ)` integral of the interior 4D Hamiltonian energy density reduces to
`2π ℋ_W(τ, x)`. -/
theorem angular_integral_ymEnergyDensity_intMetric {M : ℝ} (hM : 0 < M) {u : ℝ → ℝ → ℝ}
    {τ x : ℝ} (hu0 : DifferentiableAt ℝ (fun s ↦ u s x) τ) (hu1 : DifferentiableAt ℝ (u τ) x)
    (hx : x < 0) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
        ymEnergyDensityT00Upper (intMetric M) (intInvMetric M)
          (ymCurvatureComp (ymGaugeConn u)) ![τ, x, θ, φ] *
          Real.sqrt |(intMetric M ![τ, x, θ, φ]).det| =
      2 * Real.pi * intHamiltonianDensity u τ x := by
  refine intervalIntegral_eq_sin_of_Ioo fun φ θ hθ ↦ ?_
  have hpt := ymEnergyDensityT00Upper_intMetric hM (u := u) (y := ![τ, x, θ, φ])
    hu0 hu1 hx hθ
  change ymEnergyDensityT00Upper (intMetric M) (intInvMetric M)
      (ymCurvatureComp (ymGaugeConn u)) ![τ, x, θ, φ] *
      Real.sqrt |(intMetric M ![τ, x, θ, φ]).det| = _ at hpt
  have h0 : (![τ, x, θ, φ] : Fin 4 → ℝ) 0 = τ := rfl
  have h1 : (![τ, x, θ, φ] : Fin 4 → ℝ) 1 = x := rfl
  have h2 : (![τ, x, θ, φ] : Fin 4 → ℝ) 2 = θ := rfl
  rw [h0, h1, h2] at hpt
  rw [hpt, intHamiltonianDensity_def]; ring

/-- Static specialization of the angular integral of the interior 4D energy density to
`2π intEnergyDensity W x`. -/
theorem angular_integral_ymEnergyDensity_intMetric_static {M : ℝ} (hM : 0 < M) {W : ℝ → ℝ}
    {τ x : ℝ} (hW : DifferentiableAt ℝ W x) (hx : x < 0) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
        ymEnergyDensityT00Upper (intMetric M) (intInvMetric M)
          (ymCurvatureComp (ymGaugeConn (fun _ z ↦ W z))) ![τ, x, θ, φ] *
          Real.sqrt |(intMetric M ![τ, x, θ, φ]).det| =
      2 * Real.pi * intEnergyDensity W x := by
  rw [angular_integral_ymEnergyDensity_intMetric hM (differentiableAt_const (c := W x)) hW hx,
    intHamiltonianDensity_static]

end StressEnergyAndHamiltonian

end Papers.arxiv_2012_12452
