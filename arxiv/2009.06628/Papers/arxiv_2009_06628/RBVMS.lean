module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makrand A Khanwale, Kumar Saurabh, Milinda
   Fernando, Victor M. Calo, James A. Rossmanith, Hari Sundar, Baskar Ganapathysubramanian, "A
   fully-coupled framework for solving Cahn-Hilliard Navier-Stokes equations: Second-order,
   energy-stable numerical methods on adaptive octree based meshes", arXiv:2009.06628,
   https://arxiv.org/abs/2009.06628, DOI: https://doi.org/10.1016/j.cpc.2022.108501. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2009_06628.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RBVMS Spatial Discretization for the CHNS System (Definition 2)

Formalizes Definition 2 (`eqn:weak_VMS_disc`, `numerical_method.tex:997-1068`) and its
stabilization parameters, strong residuals, and variational consistency under standard Lean axioms:

* `rbvmsTauM`, `rbvmsTauC`, `rbvmsTauPhi` and `rbvmsTauM_pos`, `rbvmsTauC_pos`, `rbvmsTauPhi_pos`:
  the elementwise RBVMS stabilization parameters (`numerical_method.tex:1051-1056`) and their
  strict positivity.
* `rbvmsResidualM`, `rbvmsResidualC`, `rbvmsResidualPhi`: the strong momentum, continuity
  (`= sobolevDivH10L v`), and phase-field residuals (`numerical_method.tex:1059-1068`).
* `IsRBVMSDiscreteSolution`: the spatially discrete conforming finite-element RBVMS variational
  formulation (`numerical_method.tex:997-1040`), with `τ_m`, `τ_c`, `τ_φ`, `R_m`, `R_c`, and
  `R_φ` wired directly to the definitions above and flux-compatibility conditions bundled.
* `rbvms_consistency_of_zero_residuals`: variational consistency showing that whenever the wired
  strong residuals vanish almost everywhere on `Ω`, the RBVMS weak form reduces identically to the
  unstabilized continuous-in-time Galerkin CHNS variational equations on `Vh × Qh`.
-/

public section

noncomputable section

namespace Papers.arxiv_2009_06628

open MeasureTheory TopologicalSpace
open TauCeti
open TauCeti.PDE

/-! ### 1. Stabilization Parameters (`numerical_method.tex:1050-1057`) -/

/-- Momentum RBVMS stabilization parameter `τ_m` (`numerical_method.tex:1052-1053`). -/
def rbvmsTauM {d : ℕ} (Δt Re Pe ρ η C_I : ℝ) (G : Matrix (Fin d) (Fin d) ℝ)
    (v J : Fin d → ℝ) : ℝ :=
  (4 / Δt ^ 2 +
    (∑ i : Fin d, ∑ j : Fin d, v i * G i j * v j) +
    (1 / (ρ * Pe)) * (∑ i : Fin d, ∑ j : Fin d, v i * G i j * J j) +
    C_I * (η / (ρ * Re)) ^ 2 * (∑ i : Fin d, ∑ j : Fin d, G i j * G i j)) ^ (-(1 / 2 : ℝ))

/-- Continuity RBVMS stabilization parameter `τ_c = 1 / (tr(G) τ_m)`
(`numerical_method.tex:1054`). -/
def rbvmsTauC {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (τm : ℝ) : ℝ :=
  1 / (G.trace * τm)

/-- Phase-field RBVMS stabilization parameter `τ_φ` (`numerical_method.tex:1055`). -/
def rbvmsTauPhi {d : ℕ} (Δt Pe Cn C_phi : ℝ) (G : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) : ℝ :=
  (4 / Δt ^ 2 +
    (∑ i : Fin d, ∑ j : Fin d, v i * G i j * v j) +
    C_phi * (1 / (Pe * Cn)) ^ 2 * (∑ i : Fin d, ∑ j : Fin d, G i j * G i j)) ^ (-(1 / 2 : ℝ))

/-- Unfolding identity for `rbvmsTauM`. -/
lemma rbvmsTauM_def {d : ℕ} (Δt Re Pe ρ η C_I : ℝ) (G : Matrix (Fin d) (Fin d) ℝ)
    (v J : Fin d → ℝ) :
    rbvmsTauM Δt Re Pe ρ η C_I G v J =
      (4 / Δt ^ 2 +
        (∑ i : Fin d, ∑ j : Fin d, v i * G i j * v j) +
        (1 / (ρ * Pe)) * (∑ i : Fin d, ∑ j : Fin d, v i * G i j * J j) +
        C_I * (η / (ρ * Re)) ^ 2 * (∑ i : Fin d, ∑ j : Fin d, G i j * G i j)) ^
        (-(1 / 2 : ℝ)) := by rfl

/-- Unfolding identity for `rbvmsTauC`. -/
lemma rbvmsTauC_def {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (τm : ℝ) :
    rbvmsTauC G τm = 1 / (G.trace * τm) := by rfl

/-- Unfolding identity for `rbvmsTauPhi`. -/
lemma rbvmsTauPhi_def {d : ℕ} (Δt Pe Cn C_phi : ℝ) (G : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    rbvmsTauPhi Δt Pe Cn C_phi G v =
      (4 / Δt ^ 2 +
        (∑ i : Fin d, ∑ j : Fin d, v i * G i j * v j) +
        C_phi * (1 / (Pe * Cn)) ^ 2 * (∑ i : Fin d, ∑ j : Fin d, G i j * G i j)) ^
        (-(1 / 2 : ℝ)) := by rfl

private lemma quad_nonneg_of_posSemidef {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosSemidef) (v : Fin d → ℝ) :
    0 ≤ ∑ i : Fin d, ∑ j : Fin d, v i * G i j * v j := by
  have h := hG.dotProduct_mulVec_nonneg v
  have heq : star v ⬝ᵥ G.mulVec v = ∑ i : Fin d, ∑ j : Fin d, v i * G i j * v j := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rwa [heq] at h

private lemma frob_sq_nonneg {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ ∑ i : Fin d, ∑ j : Fin d, G i j * G i j :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (G i j)

/-- Strict positivity of `rbvmsTauM` when `G` is positive semidefinite, `0 ≤ C_I`, and the
diffusive cross term does not overcome `4 / Δt²`. -/
theorem rbvmsTauM_pos {d : ℕ} {Δt Re Pe ρ η C_I : ℝ} {G : Matrix (Fin d) (Fin d) ℝ}
    {v J : Fin d → ℝ} (hCI : 0 ≤ C_I) (hG : G.PosSemidef)
    (hcross : -(4 / Δt ^ 2) < (1 / (ρ * Pe)) * ∑ i : Fin d, ∑ j : Fin d, v i * G i j * J j) :
    0 < rbvmsTauM Δt Re Pe ρ η C_I G v J := by
  rw [rbvmsTauM_def]
  apply Real.rpow_pos_of_pos
  have h1 := quad_nonneg_of_posSemidef hG v
  have h2 : 0 ≤ C_I * (η / (ρ * Re)) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, G i j * G i j :=
    mul_nonneg (mul_nonneg hCI (sq_nonneg _)) (frob_sq_nonneg G)
  linarith

/-- Strict positivity of `rbvmsTauC` when `tr(G) > 0` and `τ_m > 0`. -/
theorem rbvmsTauC_pos {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} {τm : ℝ}
    (hG : 0 < G.trace) (hτm : 0 < τm) :
    0 < rbvmsTauC G τm := by
  rw [rbvmsTauC_def]
  exact div_pos one_pos (mul_pos hG hτm)

/-- Strict positivity of `rbvmsTauPhi` when `Δt ≠ 0`, `0 ≤ C_φ`, and `G` is positive
semidefinite. -/
theorem rbvmsTauPhi_pos {d : ℕ} {Δt Pe Cn C_phi : ℝ} {G : Matrix (Fin d) (Fin d) ℝ}
    {v : Fin d → ℝ} (hΔt : Δt ≠ 0) (hCphi : 0 ≤ C_phi) (hG : G.PosSemidef) :
    0 < rbvmsTauPhi Δt Pe Cn C_phi G v := by
  rw [rbvmsTauPhi_def]
  apply Real.rpow_pos_of_pos
  have h0 : 0 < 4 / Δt ^ 2 := div_pos (by norm_num) (sq_pos_of_ne_zero hΔt)
  have h1 := quad_nonneg_of_posSemidef hG v
  have h2 : 0 ≤ C_phi * (1 / (Pe * Cn)) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, G i j * G i j :=
    mul_nonneg (mul_nonneg hCphi (sq_nonneg _)) (frob_sq_nonneg G)
  linarith

/-! ### 2. Strong RBVMS Residuals (`numerical_method.tex:1059-1068`) -/

/-- Strong continuity residual `R_c(v) = ∂_i v_i = div v` (`numerical_method.tex:1064`). -/
def rbvmsResidualC {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v : SobolevH10Vec Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sobolevDivH10L v x

/-- Unfolding identity for `rbvmsResidualC`. -/
lemma rbvmsResidualC_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v : SobolevH10Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    rbvmsResidualC v x = sobolevDivH10L v x := by rfl

/-- Strong momentum residual `R_m(v, p)` (`numerical_method.tex:1061-1063`), with the second-order
capillary and viscous stress divergences represented by the weak partial derivatives of
`phiStress i j ≈ ∂_i φ ∂_j φ` and `viscStress i k ≈ η(φ) ∂_k v_i`. -/
def rbvmsResidualM {d : ℕ} (hd : 1 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ρPos ρNeg Pe Re We Cn Fr : ℝ)
    (v : SobolevH10Vec Ω) (p φ μ : W1p volume Ω 2)
    (dvdt : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (phiStress viscStress : Fin d → Fin d → W1p volume Ω 2)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  density ρPos ρNeg (W1p.value φ x) * dvdt i x +
    (∑ j : Fin d,
      density ρPos ρNeg (W1p.value φ x) *
        W1p.value (v j : W1p volume Ω 2) x *
        w1pPartialDerivL j (v i : W1p volume Ω 2) x) +
    (1 / Pe) * (∑ j : Fin d,
      thermoFlux ρPos ρNeg Cn μ j x *
        w1pPartialDerivL j (v i : W1p volume Ω 2) x) +
    (Cn / We) * (∑ j : Fin d, w1pPartialDerivL j (phiStress i j) x) +
    (1 / We) * w1pPartialDerivL i p x -
    (1 / Re) * (∑ k : Fin d, w1pPartialDerivL k (viscStress i k) x) -
    density ρPos ρNeg (W1p.value φ x) * gravityVec hd i / Fr

/-- Unfolding identity for `rbvmsResidualM`. -/
lemma rbvmsResidualM_def {d : ℕ} (hd : 1 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ρPos ρNeg Pe Re We Cn Fr : ℝ)
    (v : SobolevH10Vec Ω) (p φ μ : W1p volume Ω 2)
    (dvdt : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (phiStress viscStress : Fin d → Fin d → W1p volume Ω 2)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    rbvmsResidualM hd ρPos ρNeg Pe Re We Cn Fr v p φ μ dvdt phiStress viscStress i x =
      density ρPos ρNeg (W1p.value φ x) * dvdt i x +
        (∑ j : Fin d,
          density ρPos ρNeg (W1p.value φ x) *
            W1p.value (v j : W1p volume Ω 2) x *
            w1pPartialDerivL j (v i : W1p volume Ω 2) x) +
        (1 / Pe) * (∑ j : Fin d,
          thermoFlux ρPos ρNeg Cn μ j x *
            w1pPartialDerivL j (v i : W1p volume Ω 2) x) +
        (Cn / We) * (∑ j : Fin d, w1pPartialDerivL j (phiStress i j) x) +
        (1 / We) * w1pPartialDerivL i p x -
        (1 / Re) * (∑ k : Fin d, w1pPartialDerivL k (viscStress i k) x) -
        density ρPos ρNeg (W1p.value φ x) * gravityVec hd i / Fr := by rfl

/-- Strong phase-field residual `R_φ(v, φ, μ)` (`numerical_method.tex:1066`), with the advective
and diffusive flux divergences represented by the weak partial derivatives of
`advPhi i ≈ v_i φ` and `mobGradMu i ≈ mBar ∂_i μ`. -/
def rbvmsResidualPhi {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (Pe Cn : ℝ) (dφdt : EuclideanSpace ℝ (Fin d) → ℝ)
    (advPhi mobGradMu : Fin d → W1p volume Ω 2)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dφdt x +
    (∑ i : Fin d, w1pPartialDerivL i (advPhi i) x) -
    (1 / (Pe * Cn)) * (∑ i : Fin d, w1pPartialDerivL i (mobGradMu i) x)

/-- Unfolding identity for `rbvmsResidualPhi`. -/
lemma rbvmsResidualPhi_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (Pe Cn : ℝ) (dφdt : EuclideanSpace ℝ (Fin d) → ℝ)
    (advPhi mobGradMu : Fin d → W1p volume Ω 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    rbvmsResidualPhi Pe Cn dφdt advPhi mobGradMu x =
      dφdt x +
        (∑ i : Fin d, w1pPartialDerivL i (advPhi i) x) -
        (1 / (Pe * Cn)) * (∑ i : Fin d, w1pPartialDerivL i (mobGradMu i) x) := by rfl

/-! ### 3. Definition 2 (`eqn:weak_VMS_disc`) and Variational Consistency -/

/-- Spatially discrete conforming finite-element RBVMS variational formulation of the
Cahn--Hilliard Navier--Stokes equations on subspaces `Vh ≤ H₀¹(Ω)^d` and `Qh ≤ H¹(Ω)`
(`eqn:weak_VMS_disc`, `numerical_method.tex:997-1068`).

The stabilization fields `τ_m`, `τ_c`, `τ_φ` are wired directly to `rbvmsTauM`, `rbvmsTauC`,
`rbvmsTauPhi` via the elementwise metric tensor `G`, and the residuals `R_m`, `R_c`, `R_φ` are
wired directly to `rbvmsResidualM`, `rbvmsResidualC` (`= sobolevDivH10L v`), and
`rbvmsResidualPhi`, with flux-compatibility fields verifying the `W^{1,2}` flux representations.
Note that the Cahn--Hilliard diffusion term carries the literal minus sign written in
`eqn:phi_eqn_var_decom_rb` (`numerical_method.tex:1031`), whereas Definition 1
(`eqn:phi_eqn_var_semi_disc`) uses a plus sign. -/
structure IsRBVMSDiscreteSolution {d : ℕ} (hd : 1 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr Δt C_I C_phi : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Vh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (W1p volume Ω 2))
    (v : SobolevH10Vec Ω) (p φ μ : W1p volume Ω 2)
    (dvdt : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (dφdt mBar : EuclideanSpace ℝ (Fin d) → ℝ)
    (phiStress viscStress : Fin d → Fin d → W1p volume Ω 2)
    (advPhi mobGradMu : Fin d → W1p volume Ω 2) : Prop where
  /-- Coarse velocity belongs to the conforming discrete velocity space `Vh`. -/
  v_mem : v ∈ Vh
  /-- Coarse pressure belongs to the conforming discrete scalar space `Qh`. -/
  p_mem : p ∈ Qh
  /-- Coarse phase field belongs to the conforming discrete scalar space `Qh`. -/
  φ_mem : φ ∈ Qh
  /-- Discrete chemical potential belongs to the conforming discrete scalar space `Qh`. -/
  μ_mem : μ ∈ Qh
  /-- Capillary stress tensor `phiStress i j` represents `∂_i φ ∂_j φ` a.e. on `Ω`. -/
  phiStress_val :
    ∀ i j : Fin d,
      W1p.value (phiStress i j) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ w1pPartialDerivL i φ x * w1pPartialDerivL j φ x
  /-- Viscous stress tensor `viscStress i k` represents `η(φ) ∂_k v_i` a.e. on `Ω`. -/
  viscStress_val :
    ∀ i k : Fin d,
      W1p.value (viscStress i k) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ viscosity ηPos ηNeg (W1p.value φ x) *
          w1pPartialDerivL k (v i : W1p volume Ω 2) x
  /-- Advective phase-field flux `advPhi i` represents `v_i φ` a.e. on `Ω`. -/
  advPhi_val :
    ∀ i : Fin d,
      W1p.value (advPhi i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ W1p.value (v i : W1p volume Ω 2) x * W1p.value φ x
  /-- Diffusive phase-field flux `mobGradMu i` represents `mBar ∂_i μ` a.e. on `Ω`. -/
  mobGradMu_val :
    ∀ i : Fin d,
      W1p.value (mobGradMu i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ mBar x * w1pPartialDerivL i μ x
  /-- Stabilized RBVMS momentum equation (`eqn:nav_stokes_eqn_var_decom`). -/
  momentum :
    let Rm := rbvmsResidualM hd ρPos ρNeg Pe Re We Cn Fr v p φ μ dvdt phiStress viscStress
    let Rc := rbvmsResidualC v
    let τm := fun x ↦ rbvmsTauM Δt Re Pe (density ρPos ρNeg (W1p.value φ x))
      (viscosity ηPos ηNeg (W1p.value φ x)) C_I (G x)
      (fun i ↦ W1p.value (v i : W1p volume Ω 2) x) (fun j ↦ thermoFlux ρPos ρNeg Cn μ j x)
    let τc := fun x ↦ rbvmsTauC (G x) (τm x)
    ∀ w ∈ Vh,
      (∑ i : Fin d,
        l2Inner Ω (W1p.value (w i : W1p volume Ω 2))
          (fun x ↦ density ρPos ρNeg (W1p.value φ x) * dvdt i x)) +
      (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (W1p.value (w i : W1p volume Ω 2))
          (fun x ↦ density ρPos ρNeg (W1p.value φ x) *
            W1p.value (v j : W1p volume Ω 2) x *
            w1pPartialDerivL j (v i : W1p volume Ω 2) x)) -
      (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (W1p.value (w i : W1p volume Ω 2))
          (fun x ↦ τm x * Rm j x * w1pPartialDerivL j (v i : W1p volume Ω 2) x)) +
      (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (w1pPartialDerivL j (w i : W1p volume Ω 2))
          (fun x ↦ W1p.value (v j : W1p volume Ω 2) x * (τm x * Rm i x))) -
      (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (w1pPartialDerivL j (w i : W1p volume Ω 2))
          (fun x ↦ (τm x ^ 2 / density ρPos ρNeg (W1p.value φ x)) * Rm j x * Rm i x)) +
      (1 / Pe) * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (W1p.value (w i : W1p volume Ω 2))
          (fun x ↦ thermoFlux ρPos ρNeg Cn μ j x *
            w1pPartialDerivL j (v i : W1p volume Ω 2) x)) +
      (1 / Pe) * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (w1pPartialDerivL j (w i : W1p volume Ω 2))
          (fun x ↦ thermoFlux ρPos ρNeg Cn μ j x *
            (τm x / density ρPos ρNeg (W1p.value φ x)) * Rm i x)) -
      (Cn / We) * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (w1pPartialDerivL j (w i : W1p volume Ω 2))
          (fun x ↦ w1pPartialDerivL i φ x * w1pPartialDerivL j φ x)) -
      (1 / We) * (∑ i : Fin d,
        l2Inner Ω (w1pPartialDerivL i (w i : W1p volume Ω 2)) (W1p.value p)) +
      (1 / We) * (∑ i : Fin d,
        l2Inner Ω (w1pPartialDerivL i (w i : W1p volume Ω 2))
          (fun x ↦ density ρPos ρNeg (W1p.value φ x) * τc x * Rc x)) +
      (1 / Re) * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (w1pPartialDerivL j (w i : W1p volume Ω 2))
          (fun x ↦ viscosity ηPos ηNeg (W1p.value φ x) *
            w1pPartialDerivL j (v i : W1p volume Ω 2) x)) -
      (∑ i : Fin d,
        l2Inner Ω (W1p.value (w i : W1p volume Ω 2))
          (fun x ↦ density ρPos ρNeg (W1p.value φ x) * gravityVec hd i / Fr)) = 0
  /-- Stabilized RBVMS solenoidality equation (`numerical_method.tex:1025`). -/
  solenoidal :
    let Rm := rbvmsResidualM hd ρPos ρNeg Pe Re We Cn Fr v p φ μ dvdt phiStress viscStress
    let τm := fun x ↦ rbvmsTauM Δt Re Pe (density ρPos ρNeg (W1p.value φ x))
      (viscosity ηPos ηNeg (W1p.value φ x)) C_I (G x)
      (fun i ↦ W1p.value (v i : W1p volume Ω 2) x) (fun j ↦ thermoFlux ρPos ρNeg Cn μ j x)
    ∀ q ∈ Qh,
      l2Inner Ω (W1p.value q) (sobolevDivH10L v) +
      (∑ i : Fin d,
        l2Inner Ω (w1pPartialDerivL i q)
          (fun x ↦ (τm x / density ρPos ρNeg (W1p.value φ x)) * Rm i x)) = 0
  /-- Stabilized RBVMS Cahn--Hilliard equation (`eqn:phi_eqn_var_decom_rb`). -/
  cahnHilliard :
    let Rm := rbvmsResidualM hd ρPos ρNeg Pe Re We Cn Fr v p φ μ dvdt phiStress viscStress
    let Rphi := rbvmsResidualPhi Pe Cn dφdt advPhi mobGradMu
    let τm := fun x ↦ rbvmsTauM Δt Re Pe (density ρPos ρNeg (W1p.value φ x))
      (viscosity ηPos ηNeg (W1p.value φ x)) C_I (G x)
      (fun i ↦ W1p.value (v i : W1p volume Ω 2) x) (fun j ↦ thermoFlux ρPos ρNeg Cn μ j x)
    let τphi := fun x ↦ rbvmsTauPhi Δt Pe Cn C_phi (G x)
      (fun i ↦ W1p.value (v i : W1p volume Ω 2) x)
    ∀ q ∈ Qh,
      l2Inner Ω (W1p.value q) dφdt -
      (∑ i : Fin d,
        l2Inner Ω (w1pPartialDerivL i q)
          (fun x ↦ W1p.value (v i : W1p volume Ω 2) x * W1p.value φ x)) +
      (∑ i : Fin d,
        l2Inner Ω (w1pPartialDerivL i q)
          (fun x ↦ (τm x / density ρPos ρNeg (W1p.value φ x)) * Rm i x * W1p.value φ x)) +
      (∑ i : Fin d,
        l2Inner Ω (w1pPartialDerivL i q)
          (fun x ↦ W1p.value (v i : W1p volume Ω 2) x * τphi x * Rphi x)) -
      (1 / (Pe * Cn)) * (∑ i : Fin d,
        l2Inner Ω (w1pPartialDerivL i q)
          (fun x ↦ mBar x * w1pPartialDerivL i μ x)) = 0
  /-- Discrete chemical potential equation (`eqn:mu_eqn_var_decom_disc`). -/
  chemPot :
    ∀ q ∈ Qh,
      -l2Inner Ω (W1p.value q) (W1p.value μ) +
      l2Inner Ω (W1p.value q) (fun x ↦ freeEnergyDeriv (W1p.value φ x)) +
      Cn ^ 2 * (∑ i : Fin d, l2Inner Ω (w1pPartialDerivL i q) (w1pPartialDerivL i φ)) = 0

private lemma l2Inner_zero_right_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : g =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0) :
    l2Inner Ω f g = 0 := by
  rw [l2Inner_def]
  have h0 :
      (fun x ↦ f x * g x) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun _ ↦ (0 : ℝ) := by
    filter_upwards [hg] with x hx
    simp [hx]
  rw [integral_congr_ae h0, integral_zero]

private lemma real_rbvms_mom_zero {a1 a2 z1 z2 z3 a3 z4 a4 a5 z5 a6 a7 : ℝ}
    (h : a1 + a2 - z1 + z2 - z3 + a3 + z4 - a4 - a5 + z5 + a6 - a7 = 0)
    (h1 : z1 = 0) (h2 : z2 = 0) (h3 : z3 = 0) (h4 : z4 = 0) (h5 : z5 = 0) :
    a1 + a2 + a3 - a4 - a5 + a6 - a7 = 0 := by linarith

private lemma real_rbvms_ch_zero {a1 a2 z1 z2 a3 : ℝ}
    (h : a1 - a2 + z1 + z2 - a3 = 0) (h1 : z1 = 0) (h2 : z2 = 0) :
    a1 - a2 - a3 = 0 := by linarith

/-- Variational consistency of the RBVMS formulation: whenever the wired strong residuals
`rbvmsResidualM`, `rbvmsResidualC`, and `rbvmsResidualPhi` vanish almost everywhere on `Ω`,
every `IsRBVMSDiscreteSolution` satisfies the unstabilized continuous-in-time Galerkin CHNS
variational equations on `Vh × Qh` (retaining the literal minus sign on the Cahn--Hilliard
diffusion term from `eqn:phi_eqn_var_decom_rb`, `numerical_method.tex:1031`, opposite to
Definition 1's plus sign). -/
theorem rbvms_consistency_of_zero_residuals {d : ℕ} {hd : 1 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr Δt C_I C_phi : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Vh : Submodule ℝ (SobolevH10Vec Ω)}
    {Qh : Submodule ℝ (W1p volume Ω 2)}
    {v : SobolevH10Vec Ω} {p φ μ : W1p volume Ω 2}
    {dvdt : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {dφdt mBar : EuclideanSpace ℝ (Fin d) → ℝ}
    {phiStress viscStress : Fin d → Fin d → W1p volume Ω 2}
    {advPhi mobGradMu : Fin d → W1p volume Ω 2}
    (hsol : IsRBVMSDiscreteSolution hd Ω ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr Δt C_I C_phi G
      Vh Qh v p φ μ dvdt dφdt mBar phiStress viscStress advPhi mobGradMu)
    (hRm : ∀ i : Fin d,
      rbvmsResidualM hd ρPos ρNeg Pe Re We Cn Fr v p φ μ dvdt phiStress viscStress i =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0)
    (hRc : rbvmsResidualC v =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0)
    (hRphi : rbvmsResidualPhi Pe Cn dφdt advPhi mobGradMu =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0) :
    (∀ w ∈ Vh,
      (∑ i : Fin d,
        l2Inner Ω (W1p.value (w i : W1p volume Ω 2))
          (fun x ↦ density ρPos ρNeg (W1p.value φ x) * dvdt i x)) +
      (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (W1p.value (w i : W1p volume Ω 2))
          (fun x ↦ density ρPos ρNeg (W1p.value φ x) *
            W1p.value (v j : W1p volume Ω 2) x *
            w1pPartialDerivL j (v i : W1p volume Ω 2) x)) +
      (1 / Pe) * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (W1p.value (w i : W1p volume Ω 2))
          (fun x ↦ thermoFlux ρPos ρNeg Cn μ j x *
            w1pPartialDerivL j (v i : W1p volume Ω 2) x)) -
      (Cn / We) * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (w1pPartialDerivL j (w i : W1p volume Ω 2))
          (fun x ↦ w1pPartialDerivL i φ x * w1pPartialDerivL j φ x)) -
      (1 / We) * (∑ i : Fin d,
        l2Inner Ω (w1pPartialDerivL i (w i : W1p volume Ω 2)) (W1p.value p)) +
      (1 / Re) * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (w1pPartialDerivL j (w i : W1p volume Ω 2))
          (fun x ↦ viscosity ηPos ηNeg (W1p.value φ x) *
            w1pPartialDerivL j (v i : W1p volume Ω 2) x)) -
      (∑ i : Fin d,
        l2Inner Ω (W1p.value (w i : W1p volume Ω 2))
          (fun x ↦ density ρPos ρNeg (W1p.value φ x) * gravityVec hd i / Fr)) = 0) ∧
    (∀ q ∈ Qh, l2Inner Ω (W1p.value q) (sobolevDivH10L v) = 0) ∧
    (∀ q ∈ Qh,
      l2Inner Ω (W1p.value q) dφdt -
      (∑ i : Fin d,
        l2Inner Ω (w1pPartialDerivL i q)
          (fun x ↦ W1p.value (v i : W1p volume Ω 2) x * W1p.value φ x)) -
      (1 / (Pe * Cn)) * (∑ i : Fin d,
        l2Inner Ω (w1pPartialDerivL i q)
          (fun x ↦ mBar x * w1pPartialDerivL i μ x)) = 0) ∧
    (∀ q ∈ Qh,
      -l2Inner Ω (W1p.value q) (W1p.value μ) +
      l2Inner Ω (W1p.value q) (fun x ↦ freeEnergyDeriv (W1p.value φ x)) +
      Cn ^ 2 * (∑ i : Fin d, l2Inner Ω (w1pPartialDerivL i q) (w1pPartialDerivL i φ)) = 0) := by
  refine ⟨fun w hw ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, hsol.chemPot⟩
  · refine real_rbvms_mom_zero (hsol.momentum w hw) ?_ ?_ ?_ ?_ ?_
    · exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        l2Inner_zero_right_ae ((hRm j).mono fun x hx ↦ by simp [hx])
    · exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        l2Inner_zero_right_ae ((hRm i).mono fun x hx ↦ by simp [hx])
    · exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        l2Inner_zero_right_ae ((hRm i).mono fun x hx ↦ by simp [hx])
    · rw [Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        l2Inner_zero_right_ae ((hRm i).mono fun x hx ↦ by simp [hx]), mul_zero]
    · rw [Finset.sum_eq_zero fun i _ ↦
        l2Inner_zero_right_ae (hRc.mono fun x hx ↦ by simp [hx]), mul_zero]
  · have hs := hsol.solenoidal q hq
    have hz :
        (∑ i : Fin d, l2Inner Ω (w1pPartialDerivL i q)
          (fun x ↦ (rbvmsTauM Δt Re Pe (density ρPos ρNeg (W1p.value φ x))
            (viscosity ηPos ηNeg (W1p.value φ x)) C_I (G x)
            (fun k ↦ W1p.value (v k : W1p volume Ω 2) x)
            (fun j ↦ thermoFlux ρPos ρNeg Cn μ j x) /
              density ρPos ρNeg (W1p.value φ x)) *
            rbvmsResidualM hd ρPos ρNeg Pe Re We Cn Fr v p φ μ dvdt phiStress viscStress i x)) =
        0 :=
      Finset.sum_eq_zero fun i _ ↦
        l2Inner_zero_right_ae ((hRm i).mono fun x hx ↦ by simp [hx])
    linarith
  · refine real_rbvms_ch_zero (hsol.cahnHilliard q hq) ?_ ?_
    · exact Finset.sum_eq_zero fun i _ ↦
        l2Inner_zero_right_ae ((hRm i).mono fun x hx ↦ by simp [hx])
    · exact Finset.sum_eq_zero fun i _ ↦
        l2Inner_zero_right_ae (hRphi.mono fun x hx ↦ by simp [hx])

end Papers.arxiv_2009_06628
