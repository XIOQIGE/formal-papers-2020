module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sarowar Morshed, Sabbir Ahmad, Md
   Noor-E-Alam, "Stochastic Steepest Descent Methods for Linear Systems: Greedy Sampling &
   Momentum", arXiv:2012.13087 (v1), https://arxiv.org/abs/2012.13087. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13087.Defs
public import Papers.arxiv_2012_13087.RuleObjective
public import Papers.arxiv_2012_13087.Trajectory

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Papers.arxiv_2012_13087.SpectralBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Lyapunov Linear Convergence for Stochastic Steepest Descent with Momentum (SSDM)

Formalizes the Lyapunov linear convergence theory of Stochastic Steepest Descent with Momentum
(`SSDM`) from Theorem 15 (`th:momentum1`) of Morshed–Ahmad–Noor-E-Alam (`arXiv:2012.13087v1`):

1. **Lyapunov coefficients and functional**: `SketchProblem.ssdmPhi1`, `SketchProblem.ssdmPhi2`,
   `SketchProblem.ssdmDelta`, `SketchProblem.ssdmRho`, and `SketchProblem.ssdmLyapunov`.
2. **Automatic relaxation bound and algebraic properties**: `ssdm_omega_lt_two_of_phi_sum_lt_one`
   and `ssdm_rho_delta_properties`.
3. **One-step conditional expectation and full recurrence**: `ssdm_one_step_expected_normSq` and
   `ssdm_expected_recurrence`.
4. **Geometric Lyapunov contraction and constant-rule specialization**:
   `ssdm_lyapunov_contraction` and `ssdm_lyapunov_contraction_constRule`.
5. **Negative-relaxation counterexample**: `th_momentum1_negative_omega_counterexample` showing
   that `0 < ω` is required in Theorem 15 (`th:momentum1`).

## Main declarations

- `Papers.«arxiv-2012.13087».SketchProblem.ssdmPhi1`,
  `Papers.«arxiv-2012.13087».SketchProblem.ssdmPhi2`,
  `Papers.«arxiv-2012.13087».SketchProblem.ssdmDelta`,
  `Papers.«arxiv-2012.13087».SketchProblem.ssdmRho`,
  `Papers.«arxiv-2012.13087».SketchProblem.ssdmLyapunov`
- `Papers.«arxiv-2012.13087».ssdm_omega_lt_two_of_phi_sum_lt_one`,
  `Papers.«arxiv-2012.13087».ssdm_rho_delta_properties`,
  `Papers.«arxiv-2012.13087».ssdm_one_step_expected_normSq`,
  `Papers.«arxiv-2012.13087».ssdm_expected_recurrence`,
  `Papers.«arxiv-2012.13087».ssdm_lyapunov_contraction`,
  `Papers.«arxiv-2012.13087».ssdm_lyapunov_contraction_constRule`,
  `Papers.«arxiv-2012.13087».th_momentum1_negative_omega_counterexample`

## Source correspondence

- `sample.tex`:
  - Theorem 15 (`th:momentum1`, lines 667–683) and proof eqs. `(29)–(36)` (lines 1227–1318):
    `SketchProblem.ssdmPhi1`, `SketchProblem.ssdmPhi2`, `SketchProblem.ssdmDelta`,
    `SketchProblem.ssdmRho`, `SketchProblem.ssdmLyapunov`, `ssdm_omega_lt_two_of_phi_sum_lt_one`,
    `ssdm_rho_delta_properties`, `ssdm_one_step_expected_normSq`, `ssdm_expected_recurrence`,
    `ssdm_lyapunov_contraction`, `ssdm_lyapunov_contraction_constRule`

## Formalization notes

- Theorem 15 (`th:momentum1`, lines 667–683) omits `0 < ω` (used in proof line 1246); for
  `ω = -10, γ = 1/10, ξ = 0, ζ = 121/10` on `A = G = B = S_0 = I_2`, all stated conditions hold
  (`φ_1 + φ_2 = 11/25 < 1`), yet iterates diverge (`th_momentum1_negative_omega_counterexample`).
-/

public section

namespace Papers.arxiv_2012_13087

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped ENNReal MatrixOrder

section LyapunovConvergence

namespace SketchProblem

variable {m n p q : ℕ} (P : SketchProblem m n p q)

/-- First Lyapunov recurrence coefficient
`φ_1 = 1 + 3 γ + 2 γ^2 - ((γ + 2 - ω - ζ) ω / μ_2) lam1`. -/
noncomputable def ssdmPhi1 (ω γ ζ lam1 : ℝ) : ℝ :=
  1 + 3 * γ + 2 * γ ^ 2 - (γ + 2 - ω - ζ) * ω / P.globalMu2 * lam1
/-- Definitional unfolding of `ssdmPhi1`. -/
theorem ssdmPhi1_def (ω γ ζ lam1 : ℝ) :
    P.ssdmPhi1 ω γ ζ lam1 =
      1 + 3 * γ + 2 * γ ^ 2 - (γ + 2 - ω - ζ) * ω / P.globalMu2 * lam1 := by rfl
/-- Second Lyapunov recurrence coefficient `φ_2 = γ + 2 γ^2 + ((γ - ξ) ω / μ_1^+) lam2`. -/
noncomputable def ssdmPhi2 (ω γ ξ lam2 : ℝ) : ℝ :=
  γ + 2 * γ ^ 2 + (γ - ξ) * ω / P.globalMu1Pos * lam2
/-- Definitional unfolding of `ssdmPhi2`. -/
theorem ssdmPhi2_def (ω γ ξ lam2 : ℝ) :
    P.ssdmPhi2 ω γ ξ lam2 = γ + 2 * γ ^ 2 + (γ - ξ) * ω / P.globalMu1Pos * lam2 := by rfl
/-- Auxiliary Lyapunov weight
`δ = max {0, ξ μ_2 / (ζ μ_1^+) - φ_1, (-φ_1 + √(φ_1^2 + 4 φ_2)) / 2}`. -/
noncomputable def ssdmDelta (ω γ ζ ξ lam1 lam2 : ℝ) : ℝ :=
  let φ₁ := P.ssdmPhi1 ω γ ζ lam1; let φ₂ := P.ssdmPhi2 ω γ ξ lam2
  max 0 (max (ξ * P.globalMu2 / (ζ * P.globalMu1Pos) - φ₁)
    ((-φ₁ + Real.sqrt (φ₁ ^ 2 + 4 * φ₂)) / 2))
/-- Definitional unfolding of `ssdmDelta`. -/
theorem ssdmDelta_def (ω γ ζ ξ lam1 lam2 : ℝ) :
    P.ssdmDelta ω γ ζ ξ lam1 lam2 =
      max 0 (max (ξ * P.globalMu2 / (ζ * P.globalMu1Pos) - P.ssdmPhi1 ω γ ζ lam1)
        ((-P.ssdmPhi1 ω γ ζ lam1 +
          Real.sqrt (P.ssdmPhi1 ω γ ζ lam1 ^ 2 + 4 * P.ssdmPhi2 ω γ ξ lam2)) / 2)) := by rfl
/-- Linear convergence rate `ρ = max {ξ μ_2 / (ζ μ_1^+), (φ_1 + √(φ_1^2 + 4 φ_2)) / 2}`. -/
noncomputable def ssdmRho (ω γ ζ ξ lam1 lam2 : ℝ) : ℝ :=
  let φ₁ := P.ssdmPhi1 ω γ ζ lam1; let φ₂ := P.ssdmPhi2 ω γ ξ lam2
  max (ξ * P.globalMu2 / (ζ * P.globalMu1Pos)) ((φ₁ + Real.sqrt (φ₁ ^ 2 + 4 * φ₂)) / 2)
/-- Definitional unfolding of `ssdmRho`. -/
theorem ssdmRho_def (ω γ ζ ξ lam1 lam2 : ℝ) :
    P.ssdmRho ω γ ζ ξ lam1 lam2 =
      max (ξ * P.globalMu2 / (ζ * P.globalMu1Pos))
        ((P.ssdmPhi1 ω γ ζ lam1 +
          Real.sqrt (P.ssdmPhi1 ω γ ζ lam1 ^ 2 + 4 * P.ssdmPhi2 ω γ ξ lam2)) / 2) := by rfl
/-- Momentum Lyapunov functional
`V(xCurr, xPrev) = ‖xCurr - x*‖_G^2 + δ ‖xPrev - x*‖_G^2 + (2 ζ ω / μ_2) (f(xPrev) - f(x*))`. -/
noncomputable def ssdmLyapunov (rule : (Fin n → ℝ) → PMF (Fin q))
    (xStar : Fin n → ℝ) (ω ζ δ : ℝ) (s : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  matNormSq P.G (s.1 - xStar) + δ * matNormSq P.G (s.2 - xStar) +
    (2 * ζ * ω / P.globalMu2) * (P.ruleObj rule s.2 - P.ruleObj rule xStar)
/-- Unapplied definitional unfolding of `ssdmLyapunov`. -/
theorem ssdmLyapunov_def (rule : (Fin n → ℝ) → PMF (Fin q))
    (xStar : Fin n → ℝ) (ω ζ δ : ℝ) :
    P.ssdmLyapunov rule xStar ω ζ δ =
      fun s ↦ matNormSq P.G (s.1 - xStar) + δ * matNormSq P.G (s.2 - xStar) +
        (2 * ζ * ω / P.globalMu2) * (P.ruleObj rule s.2 - P.ruleObj rule xStar) := by rfl
/-- Pointwise evaluation of `ssdmLyapunov`. -/
@[simp, grind =]
theorem ssdmLyapunov_apply (rule : (Fin n → ℝ) → PMF (Fin q))
    (xStar : Fin n → ℝ) (ω ζ δ : ℝ) (s : (Fin n → ℝ) × (Fin n → ℝ)) :
    P.ssdmLyapunov rule xStar ω ζ δ s =
      matNormSq P.G (s.1 - xStar) + δ * matNormSq P.G (s.2 - xStar) +
        (2 * ζ * ω / P.globalMu2) * (P.ruleObj rule s.2 - P.ruleObj rule xStar) := by rfl
/-- At a consistent solution `A *ᵥ xStar = b`, `f(x*) = 0`, simplifying `ssdmLyapunov`. -/
theorem ssdmLyapunov_of_sol (rule : (Fin n → ℝ) → PMF (Fin q)) {xStar : Fin n → ℝ}
    (hxStar : P.A *ᵥ xStar = P.b) (ω ζ δ : ℝ) (s : (Fin n → ℝ) × (Fin n → ℝ)) :
    P.ssdmLyapunov rule xStar ω ζ δ s =
      matNormSq P.G (s.1 - xStar) + δ * matNormSq P.G (s.2 - xStar) +
        (2 * ζ * ω / P.globalMu2) * P.ruleObj rule s.2 := by
  rw [ssdmLyapunov_apply, P.ruleObj_eq_zero_of_sol rule hxStar, sub_zero]
/-- At the initialized diagonal pair `(x₀, x₀)`, `ssdmLyapunov` simplifies to
`(1 + δ) ‖x₀ - x*‖_G^2 + (2 ζ ω / μ_2) f(x₀)`. -/
theorem ssdmLyapunov_diag_of_sol (rule : (Fin n → ℝ) → PMF (Fin q)) {xStar : Fin n → ℝ}
    (hxStar : P.A *ᵥ xStar = P.b) (ω ζ δ : ℝ) (x₀ : Fin n → ℝ) :
    P.ssdmLyapunov rule xStar ω ζ δ (x₀, x₀) =
      (1 + δ) * matNormSq P.G (x₀ - xStar) + (2 * ζ * ω / P.globalMu2) * P.ruleObj rule x₀ := by
  rw [P.ssdmLyapunov_of_sol rule hxStar]; ring

end SketchProblem

/-- Under positive relaxation `0 < ω` and spectral ordering `0 < lam1 ≤ lam2`, the Lyapunov
stability condition `φ_1 + φ_2 < 1` together with `0 ≤ ξ < ζ μ_1^+ / μ_2` and
`γ ≥ max {ξ, ζ - 2 + ω}` automatically implies `ω < 2`. -/
theorem ssdm_omega_lt_two_of_phi_sum_lt_one {m n p q : ℕ} (P : SketchProblem m n p q)
    {ω γ ζ ξ lam1 lam2 : ℝ} (hμ1 : 0 < P.globalMu1Pos) (hlam1 : 0 < lam1) (hlam12 : lam1 ≤ lam2)
    (hω0 : 0 < ω) (hξ0 : 0 ≤ ξ) (hξ_lt : ξ < ζ * P.globalMu1Pos / P.globalMu2)
    (hγ_ge : max ξ (ζ - 2 + ω) ≤ γ)
    (hphi : P.ssdmPhi1 ω γ ζ lam1 + P.ssdmPhi2 ω γ ξ lam2 < 1) : ω < 2 := by
  have ⟨hμ12, hμ2⟩ := globalMu1Pos_le_globalMu2_of_pos P hμ1
  have hζ_pos : 0 < ζ :=
    (mul_pos_iff_of_pos_right hμ1).mp ((div_pos_iff_of_pos_right hμ2).mp (hξ0.trans_lt hξ_lt))
  have hγ_ge_ξ : ξ ≤ γ := (le_max_left _ _).trans hγ_ge
  have hγ0 : 0 ≤ γ := hξ0.trans hγ_ge_ξ
  by_contra hω2; push Not at hω2
  rw [SketchProblem.ssdmPhi1_def, SketchProblem.ssdmPhi2_def] at hphi
  have hγ_ge_ζ : ζ ≤ γ := by linarith [(le_max_right _ _).trans hγ_ge]
  have hξ_le_ζ : ξ ≤ ζ := le_of_mul_le_mul_right
    (((lt_div_iff₀ hμ2).mp hξ_lt).le.trans (mul_le_mul_of_nonneg_left hμ12 hζ_pos.le)) hμ2
  have hstepA : (γ + 2 - ω - ζ) / P.globalMu2 ≤ (γ - ξ) / P.globalMu1Pos := by
    rw [div_le_div_iff₀ hμ2 hμ1]
    have h1' := mul_le_mul_of_nonneg_right (show γ + 2 - ω - ζ ≤ γ - ζ by linarith) hμ1.le
    have h2' := mul_le_mul_of_nonneg_left hμ12 (sub_nonneg.mpr hγ_ge_ζ)
    have h3' := mul_le_mul_of_nonneg_right (show γ - ζ ≤ γ - ξ by linarith) hμ2.le
    linarith
  have hstepB : (γ + 2 - ω - ζ) / P.globalMu2 * lam1 ≤ (γ - ξ) / P.globalMu1Pos * lam2 :=
    (mul_le_mul_of_nonneg_right hstepA hlam1.le).trans
      (mul_le_mul_of_nonneg_left hlam12 (div_nonneg (sub_nonneg.mpr hγ_ge_ξ) hμ1.le))
  have hmul := mul_le_mul_of_nonneg_left hstepB hω0.le
  have hdiff_ge : (γ + 2 - ω - ζ) * ω / P.globalMu2 * lam1 ≤
      (γ - ξ) * ω / P.globalMu1Pos * lam2 := by
    have ha : ω * ((γ + 2 - ω - ζ) / P.globalMu2 * lam1) =
        (γ + 2 - ω - ζ) * ω / P.globalMu2 * lam1 := by ring
    have hb : ω * ((γ - ξ) / P.globalMu1Pos * lam2) =
        (γ - ξ) * ω / P.globalMu1Pos * lam2 := by ring
    linarith
  nlinarith [sq_nonneg γ]

/-- Core algebraic properties of `ssdmDelta` and `ssdmRho`: under `0 ≤ ω`,
`0 ≤ ξ < ζ μ_1^+ / μ_2`, `max {ξ, ζ - 2 + ω} ≤ γ`, and `φ_1 + φ_2 < 1`, we have `0 ≤ φ_2`,
`0 ≤ δ`, `δ = ρ - φ_1`, `0 ≤ ρ < 1`, `φ_1 + φ_2 ≤ ρ`, `ξ ≤ ζ μ_1^+ (δ + φ_1) / μ_2`, and
`φ_2 ≤ δ (δ + φ_1)`. -/
theorem ssdm_rho_delta_properties {m n p q : ℕ} (P : SketchProblem m n p q)
    {ω γ ζ ξ lam1 lam2 : ℝ} (hμ1 : 0 < P.globalMu1Pos) (hlam2 : 0 ≤ lam2) (hω0 : 0 ≤ ω)
    (hξ0 : 0 ≤ ξ) (hξ_lt : ξ < ζ * P.globalMu1Pos / P.globalMu2)
    (hγ_ge : max ξ (ζ - 2 + ω) ≤ γ)
    (hphi : P.ssdmPhi1 ω γ ζ lam1 + P.ssdmPhi2 ω γ ξ lam2 < 1) :
    let φ₁ := P.ssdmPhi1 ω γ ζ lam1
    let φ₂ := P.ssdmPhi2 ω γ ξ lam2
    let δ := P.ssdmDelta ω γ ζ ξ lam1 lam2
    let ρ := P.ssdmRho ω γ ζ ξ lam1 lam2
    0 ≤ φ₂ ∧ 0 ≤ δ ∧ δ = ρ - φ₁ ∧ 0 ≤ ρ ∧ ρ < 1 ∧ φ₁ + φ₂ ≤ ρ ∧
      ξ ≤ ζ * P.globalMu1Pos * (δ + φ₁) / P.globalMu2 ∧ φ₂ ≤ δ * (δ + φ₁) := by
  have ⟨_, hμ2⟩ := globalMu1Pos_le_globalMu2_of_pos P hμ1
  have hζ_pos : 0 < ζ :=
    (mul_pos_iff_of_pos_right hμ1).mp ((div_pos_iff_of_pos_right hμ2).mp (hξ0.trans_lt hξ_lt))
  have hγ_ge_ξ : ξ ≤ γ := (le_max_left _ _).trans hγ_ge
  have hγ0 : 0 ≤ γ := hξ0.trans hγ_ge_ξ
  set φ₁ := P.ssdmPhi1 ω γ ζ lam1; set φ₂ := P.ssdmPhi2 ω γ ξ lam2
  set δ := P.ssdmDelta ω γ ζ ξ lam1 lam2; set ρ := P.ssdmRho ω γ ζ ξ lam1 lam2
  have hφ₂_nn : 0 ≤ φ₂ := by
    rw [show φ₂ = γ + 2 * γ ^ 2 + (γ - ξ) * ω / P.globalMu1Pos * lam2 from P.ssdmPhi2_def ..]
    have : 0 ≤ γ - ξ := sub_nonneg.mpr hγ_ge_ξ; positivity
  have hdisc_nn : 0 ≤ φ₁ ^ 2 + 4 * φ₂ := by nlinarith
  have hsqrt_ge_abs : |φ₁| ≤ Real.sqrt (φ₁ ^ 2 + 4 * φ₂) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hroot_nn : 0 ≤ (φ₁ + Real.sqrt (φ₁ ^ 2 + 4 * φ₂)) / 2 := by
    linarith [(neg_le_abs φ₁).trans hsqrt_ge_abs]
  have hroot_sub_nn : 0 ≤ (-φ₁ + Real.sqrt (φ₁ ^ 2 + 4 * φ₂)) / 2 := by
    linarith [(le_abs_self φ₁).trans hsqrt_ge_abs]
  have hδ_def : δ = max 0 (max (ξ * P.globalMu2 / (ζ * P.globalMu1Pos) - φ₁)
      ((-φ₁ + Real.sqrt (φ₁ ^ 2 + 4 * φ₂)) / 2)) := P.ssdmDelta_def ..
  have hρ_def : ρ = max (ξ * P.globalMu2 / (ζ * P.globalMu1Pos))
      ((φ₁ + Real.sqrt (φ₁ ^ 2 + 4 * φ₂)) / 2) := P.ssdmRho_def ..
  have hδ_eq : δ = ρ - φ₁ := by
    rw [hδ_def, hρ_def, max_eq_right (hroot_sub_nn.trans (le_max_right _ _)),
      show (-φ₁ + Real.sqrt (φ₁ ^ 2 + 4 * φ₂)) / 2 =
        (φ₁ + Real.sqrt (φ₁ ^ 2 + 4 * φ₂)) / 2 + -φ₁ by ring,
      sub_eq_add_neg, max_add_add_right]
    ring
  have hδ_nn : 0 ≤ δ := hδ_def ▸ le_max_left _ _
  have hρ_nn : 0 ≤ ρ := hroot_nn.trans (hρ_def ▸ le_max_right _ _)
  have hρ_lt1 : ρ < 1 := by
    rw [hρ_def]
    refine max_lt ((div_lt_one (mul_pos hζ_pos hμ1)).mpr ((lt_div_iff₀ hμ2).mp hξ_lt)) ?_
    have h2sub : 0 < 2 - φ₁ := by linarith
    have hsqrt_lt : Real.sqrt (φ₁ ^ 2 + 4 * φ₂) < 2 - φ₁ := by
      rw [← Real.sqrt_sq h2sub.le]; exact Real.sqrt_lt_sqrt hdisc_nn (by nlinarith)
    linarith
  have hsum_le_ρ : φ₁ + φ₂ ≤ ρ := by
    refine le_trans ?_ (hρ_def ▸ le_max_right _ _)
    by_cases hsign : φ₁ + 2 * φ₂ ≤ 0
    · linarith [Real.sqrt_nonneg (φ₁ ^ 2 + 4 * φ₂)]
    · push Not at hsign
      have hsqrt_ge : φ₁ + 2 * φ₂ ≤ Real.sqrt (φ₁ ^ 2 + 4 * φ₂) := by
        rw [← Real.sqrt_sq hsign.le]; exact Real.sqrt_le_sqrt (by nlinarith)
      linarith
  have hξ_le : ξ ≤ ζ * P.globalMu1Pos * (δ + φ₁) / P.globalMu2 := by
    have h1 : ξ * P.globalMu2 / (ζ * P.globalMu1Pos) ≤ ρ := hρ_def ▸ le_max_left _ _
    have h2 := (div_le_iff₀ (mul_pos hζ_pos hμ1)).mp h1
    have hρ_eq : δ + φ₁ = ρ := by linarith
    rw [le_div_iff₀ hμ2, hρ_eq]; linarith
  have hφ₂_le : φ₂ ≤ δ * (δ + φ₁) := by
    have hroot_le_ρ : (φ₁ + Real.sqrt (φ₁ ^ 2 + 4 * φ₂)) / 2 ≤ ρ := hρ_def ▸ le_max_right _ _
    have hquad_eq : ((-φ₁ + Real.sqrt (φ₁ ^ 2 + 4 * φ₂)) / 2) *
        ((φ₁ + Real.sqrt (φ₁ ^ 2 + 4 * φ₂)) / 2) = φ₂ := by
      have := Real.sq_sqrt hdisc_nn; nlinarith
    have hδ_ge : (-φ₁ + Real.sqrt (φ₁ ^ 2 + 4 * φ₂)) / 2 ≤ δ := by linarith
    rw [show δ + φ₁ = ρ by linarith, ← hquad_eq]
    exact mul_le_mul hδ_ge hroot_le_ρ hroot_nn hδ_nn
  exact ⟨hφ₂_nn, hδ_nn, hδ_eq, hρ_nn, hρ_lt1, hsum_le_ρ, hξ_le, hφ₂_le⟩

/-- **One-step conditional expectation inequality for SSDM**:
For `0 < ω < 2`, `0 ≤ γ`, `0 < μ_1^+`, and a variational-max sketching rule `rule`,
the one-step conditional expectation of `‖x_{k+1} - x*‖_G^2` satisfies
`E_{i_k}[‖r_{k+1}‖^2] ≤ (1 + 3 γ + 2 γ^2) ‖r_k‖^2 + (γ + 2 γ^2) ‖r_{k-1}‖^2
  + (2 γ ω / μ_1^+) f(x_{k-1}) - ((2 γ ω + 4 ω - 2 ω^2) / μ_2) f(x_k)`. -/
theorem ssdm_one_step_expected_normSq {m n p q : ℕ} (P : SketchProblem m n p q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (hμ1 : 0 < P.globalMu1Pos)
    (rule : (Fin n → ℝ) → PMF (Fin q)) (hvar : P.IsVariationalMaxRule rule)
    {ω γ : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (hγ0 : 0 ≤ γ) (xCurr xPrev : Fin n → ℝ) :
    ∑ i : Fin q, (rule xCurr i).toReal * matNormSq P.G (P.ssdmStep ω γ i xCurr xPrev - xStar) ≤
      (1 + 3 * γ + 2 * γ ^ 2) * matNormSq P.G (xCurr - xStar) +
        (γ + 2 * γ ^ 2) * matNormSq P.G (xPrev - xStar) +
        (2 * γ * ω / P.globalMu1Pos) * P.ruleObj rule xPrev -
        ((2 * γ * ω + 4 * ω - 2 * ω ^ 2) / P.globalMu2) * P.ruleObj rule xCurr := by
  have hsym := P.G_posDef.isHermitian.isSymm
  have hpoint : ∀ i : Fin q,
      matNormSq P.G (P.ssdmStep ω γ i xCurr xPrev - xStar) ≤
        (1 + 3 * γ + 2 * γ ^ 2) * matNormSq P.G (xCurr - xStar) +
          (γ + 2 * γ ^ 2) * matNormSq P.G (xPrev - xStar) +
          (2 * γ * ω / P.globalMu1Pos) * P.sketchObj i xPrev -
          ((2 * γ * ω + 4 * ω - 2 * ω ^ 2) / P.globalMu2) * P.sketchObj i xCurr := fun i ↦ by
    have hdecomp : P.ssdmStep ω γ i xCurr xPrev - xStar =
        (P.ssdStep ω i xCurr - xStar) + γ • (xCurr - xPrev) := by
      rw [SketchProblem.ssdmStep_def, SketchProblem.ssdStep_def]; abel
    rw [hdecomp, matNormSq_add hsym, matNormSq_smul]
    have hinner_split : matInner P.G (P.ssdStep ω i xCurr - xStar) (γ • (xCurr - xPrev)) =
        γ * matInner P.G (xCurr - xStar) (xCurr - xPrev) -
          γ * ω * P.ssdStepsize i xCurr *
            matInner P.G (P.sketchGradG i xCurr) (xCurr - xPrev) := by
      have hssd_sub : P.ssdStep ω i xCurr - xStar =
          (xCurr - xStar) - (ω * P.ssdStepsize i xCurr) • P.sketchGradG i xCurr := by
        rw [SketchProblem.ssdStep_def]; abel
      rw [hssd_sub, matInner_def, matInner_def, matInner_def,
        Matrix.mulVec_smul, sub_dotProduct, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    have hm1 := P.ssdStep_normSq_le i hxStar hω0 hω2 xCurr
    have hm2 := mul_le_mul_of_nonneg_left
      (matNormSq_sub_le_two_add_two P xCurr xPrev xStar) (sq_nonneg γ)
    have hm3 := mul_le_mul_of_nonneg_left (two_mul_matInner_diff_le P xCurr xPrev xStar) hγ0
    have hm4 := mul_le_mul_of_nonneg_left (P.ssdStepsize_mul_inner_diff_ge hμ1 i xCurr xPrev)
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hγ0) hω0.le)
    rw [hinner_split]
    have halg1 : (2 * ω * (2 - ω) / P.globalMu2) * P.sketchObj i xCurr +
        2 * γ * ω * (P.sketchObj i xCurr / P.globalMu2) =
        ((2 * γ * ω + 4 * ω - 2 * ω ^ 2) / P.globalMu2) * P.sketchObj i xCurr := by ring
    have halg2 : 2 * γ * ω * (P.sketchObj i xPrev / P.globalMu1Pos) =
        (2 * γ * ω / P.globalMu1Pos) * P.sketchObj i xPrev := by ring
    linarith
  have hsum1 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    mul_le_mul_of_nonneg_left (hpoint i) (ENNReal.toReal_nonneg (a := rule xCurr i))
  have hp1 : ∑ i : Fin q, (rule xCurr i).toReal = 1 := PMF.sum_toReal_eq_one (rule xCurr)
  have hrhs_eq : ∑ i : Fin q, (rule xCurr i).toReal *
        ((1 + 3 * γ + 2 * γ ^ 2) * matNormSq P.G (xCurr - xStar) +
          (γ + 2 * γ ^ 2) * matNormSq P.G (xPrev - xStar) +
          (2 * γ * ω / P.globalMu1Pos) * P.sketchObj i xPrev -
          ((2 * γ * ω + 4 * ω - 2 * ω ^ 2) / P.globalMu2) * P.sketchObj i xCurr) =
      (1 + 3 * γ + 2 * γ ^ 2) * matNormSq P.G (xCurr - xStar) +
        (γ + 2 * γ ^ 2) * matNormSq P.G (xPrev - xStar) +
        (2 * γ * ω / P.globalMu1Pos) * P.expectedObj (fun i ↦ (rule xCurr i).toReal) xPrev -
        ((2 * γ * ω + 4 * ω - 2 * ω ^ 2) / P.globalMu2) * P.ruleObj rule xCurr := by
    rw [SketchProblem.ruleObj_apply, SketchProblem.expectedObj_def, SketchProblem.expectedObj_def]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA : ∑ i : Fin q, (rule xCurr i).toReal *
          ((1 + 3 * γ + 2 * γ ^ 2) * matNormSq P.G (xCurr - xStar)) =
        (1 + 3 * γ + 2 * γ ^ 2) * matNormSq P.G (xCurr - xStar) := by
      rw [← Finset.sum_mul, hp1, one_mul]
    have hB : ∑ i : Fin q, (rule xCurr i).toReal *
          ((γ + 2 * γ ^ 2) * matNormSq P.G (xPrev - xStar)) =
        (γ + 2 * γ ^ 2) * matNormSq P.G (xPrev - xStar) := by
      rw [← Finset.sum_mul, hp1, one_mul]
    have hC : ∑ i : Fin q, (rule xCurr i).toReal *
          ((2 * γ * ω / P.globalMu1Pos) * P.sketchObj i xPrev) =
        (2 * γ * ω / P.globalMu1Pos) * ∑ i : Fin q, (rule xCurr i).toReal * P.sketchObj i xPrev :=
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hD : ∑ i : Fin q, (rule xCurr i).toReal *
          (((2 * γ * ω + 4 * ω - 2 * ω ^ 2) / P.globalMu2) * P.sketchObj i xCurr) =
        ((2 * γ * ω + 4 * ω - 2 * ω ^ 2) / P.globalMu2) *
          ∑ i : Fin q, (rule xCurr i).toReal * P.sketchObj i xCurr := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hA, hB, hC, hD]
  have hvar_mul := mul_le_mul_of_nonneg_left
    ((P.isVariationalMaxRule_iff rule).mp hvar xCurr xPrev)
    (show 0 ≤ 2 * γ * ω / P.globalMu1Pos by positivity)
  linarith

/-- **Full expectation recurrence for SSDM** (valid for `ζ ≥ 0`, `ξ ≥ 0`, `0 < ω < 2`,
`max {ξ, ζ - 2 + ω} ≤ γ`, including the Loizou–Richtárik boundary `ζ = ξ = 0`). -/
theorem ssdm_expected_recurrence {m n p q : ℕ} (P : SketchProblem m n p q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (hμ1 : 0 < P.globalMu1Pos)
    (rule : (Fin n → ℝ) → PMF (Fin q)) (hrule : Measurable fun x ↦ (rule x).toMeasure)
    (hvar : P.IsVariationalMaxRule rule)
    {Inv : (Fin n → ℝ) → Prop} {x₀ : Fin n → ℝ} (hInv₀ : Inv x₀)
    {ω γ ζ ξ lam1 lam2 : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (hξ0 : 0 ≤ ξ)
    (hγ_ge : max ξ (ζ - 2 + ω) ≤ γ)
    (hInv_step : ∀ (xCurr xPrev : Fin n → ℝ) (i : Fin q),
      Inv xCurr → Inv xPrev → Inv (P.ssdmStep ω γ i xCurr xPrev))
    (hspec : ∀ x : Fin n → ℝ, Inv x →
      lam1 * matNormSq P.G (x - xStar) ≤ 2 * P.ruleObj rule x ∧
        2 * P.ruleObj rule x ≤ lam2 * matNormSq P.G (x - xStar))
    (k : ℕ) :
    let μ := P.ssdmTrajLaw ω γ x₀ rule hrule
    (∫ z, matNormSq P.G ((z (k + 1)).1 - xStar) ∂μ) +
        (2 * ζ * ω / P.globalMu2) * (∫ z, P.ruleObj rule (z k).1 ∂μ) ≤
      P.ssdmPhi1 ω γ ζ lam1 * (∫ z, matNormSq P.G ((z k).1 - xStar) ∂μ) +
        P.ssdmPhi2 ω γ ξ lam2 * (∫ z, matNormSq P.G ((z k).2 - xStar) ∂μ) +
        (2 * ξ * ω / P.globalMu1Pos) * (∫ z, P.ruleObj rule (z k).2 ∂μ) := by
  have ⟨_, hμ2⟩ := globalMu1Pos_le_globalMu2_of_pos P hμ1
  have hγ_ge_ξ : ξ ≤ γ := (le_max_left _ _).trans hγ_ge
  have hγ_ge_ζ : ζ - 2 + ω ≤ γ := (le_max_right _ _).trans hγ_ge
  have hγ0 : 0 ≤ γ := hξ0.trans hγ_ge_ξ
  set μ := P.ssdmTrajLaw ω γ x₀ rule hrule
  have hae_inv : ∀ᵐ z ∂μ, Inv (z k).1 ∧ Inv (z k).2 :=
    P.ae_invariant_ssdmTrajLaw ω γ x₀ rule hrule (Inv := fun s ↦ Inv s.1 ∧ Inv s.2)
      ⟨hInv₀, hInv₀⟩ (fun s i ⟨h1, h2⟩ ↦ ⟨hInv_step s.1 s.2 i h1 h2, h1⟩) k
  have htower := P.integral_eval_succ_ssdmTrajLaw ω γ x₀ rule hrule k
    ((measurable_matNormSq_sub_const P.G xStar).comp measurable_fst)
  dsimp only [Function.comp] at htower
  have hpoint_ae : ∀ᵐ z ∂μ,
      (∑ i : Fin q, (rule (z k).1 i).toReal *
          matNormSq P.G (P.ssdmStep ω γ i (z k).1 (z k).2 - xStar)) +
        (2 * ζ * ω / P.globalMu2) * P.ruleObj rule (z k).1 ≤
      P.ssdmPhi1 ω γ ζ lam1 * matNormSq P.G ((z k).1 - xStar) +
        P.ssdmPhi2 ω γ ξ lam2 * matNormSq P.G ((z k).2 - xStar) +
        (2 * ξ * ω / P.globalMu1Pos) * P.ruleObj rule (z k).2 := by
    filter_upwards [hae_inv] with z ⟨hz1, hz2⟩
    have hstep := ssdm_one_step_expected_normSq P hxStar hμ1 rule hvar hω0 hω2 hγ0 (z k).1 (z k).2
    have hmul1 := mul_le_mul_of_nonneg_left (hspec (z k).1 hz1).1
      (show 0 ≤ (γ + 2 - ω - ζ) * ω / P.globalMu2 by
        have hge : 0 ≤ γ + 2 - ω - ζ := by linarith
        positivity)
    have hmul2 := mul_le_mul_of_nonneg_left (hspec (z k).2 hz2).2
      (show 0 ≤ (γ - ξ) * ω / P.globalMu1Pos by
        have hge : 0 ≤ γ - ξ := sub_nonneg.mpr hγ_ge_ξ
        positivity)
    rw [SketchProblem.ssdmPhi1_def, SketchProblem.ssdmPhi2_def]
    have halg1 : ((2 * γ * ω + 4 * ω - 2 * ω ^ 2) / P.globalMu2) * P.ruleObj rule (z k).1 -
        (2 * ζ * ω / P.globalMu2) * P.ruleObj rule (z k).1 =
        ((γ + 2 - ω - ζ) * ω / P.globalMu2) * (2 * P.ruleObj rule (z k).1) := by ring
    have halg2 : (2 * γ * ω / P.globalMu1Pos) * P.ruleObj rule (z k).2 =
        (2 * ξ * ω / P.globalMu1Pos) * P.ruleObj rule (z k).2 +
        ((γ - ξ) * ω / P.globalMu1Pos) * (2 * P.ruleObj rule (z k).2) := by ring
    linarith
  have hint_l1 := P.integrable_eval_ssdmTrajLaw ω γ x₀ rule hrule k
    (fun s ↦ ∑ i : Fin q, (rule s.1 i).toReal * matNormSq P.G (P.ssdmStep ω γ i s.1 s.2 - xStar))
  have hint_f1 := P.integrable_eval_ssdmTrajLaw ω γ x₀ rule hrule k (fun s ↦ P.ruleObj rule s.1)
  have hint_f2 := P.integrable_eval_ssdmTrajLaw ω γ x₀ rule hrule k (fun s ↦ P.ruleObj rule s.2)
  have hint_r1 := P.integrable_eval_ssdmTrajLaw ω γ x₀ rule hrule k
    (fun s ↦ matNormSq P.G (s.1 - xStar))
  have hint_r2 := P.integrable_eval_ssdmTrajLaw ω γ x₀ rule hrule k
    (fun s ↦ matNormSq P.G (s.2 - xStar))
  have hint_lhs : Integrable (fun z ↦
      (∑ i : Fin q, (rule (z k).1 i).toReal *
          matNormSq P.G (P.ssdmStep ω γ i (z k).1 (z k).2 - xStar)) +
        (2 * ζ * ω / P.globalMu2) * P.ruleObj rule (z k).1) μ :=
    hint_l1.add (hint_f1.const_mul _)
  have hint_rhs : Integrable (fun z ↦
      P.ssdmPhi1 ω γ ζ lam1 * matNormSq P.G ((z k).1 - xStar) +
        P.ssdmPhi2 ω γ ξ lam2 * matNormSq P.G ((z k).2 - xStar) +
        (2 * ξ * ω / P.globalMu1Pos) * P.ruleObj rule (z k).2) μ :=
    ((hint_r1.const_mul _).add (hint_r2.const_mul _)).add (hint_f2.const_mul _)
  have hint_le := integral_mono_ae hint_lhs hint_rhs hpoint_ae
  have hadd_l := integral_add hint_l1 (hint_f1.const_mul (2 * ζ * ω / P.globalMu2))
  have hadd_r1 := integral_add ((hint_r1.const_mul (P.ssdmPhi1 ω γ ζ lam1)).add
      (hint_r2.const_mul (P.ssdmPhi2 ω γ ξ lam2)))
    (hint_f2.const_mul (2 * ξ * ω / P.globalMu1Pos))
  have hadd_r2 := integral_add (hint_r1.const_mul (P.ssdmPhi1 ω γ ζ lam1))
    (hint_r2.const_mul (P.ssdmPhi2 ω γ ξ lam2))
  simp only [Pi.add_apply, integral_const_mul] at hadd_l hadd_r1 hadd_r2
  rw [← htower] at hadd_l
  linarith

/-- **Lyapunov linear convergence of SSDM**:
For `0 < ω`, `0 < μ_1^+`, `0 < lam1 ≤ lam2`, `0 ≤ ξ < ζ μ_1^+ / μ_2`, `max {ξ, ζ - 2 + ω} ≤ γ`,
`φ_1 + φ_2 < 1`, and a measurable variational-max rule `rule` satisfying the spectral sandwich
`lam1 ‖x - x*‖_G^2 ≤ 2 f(x) ≤ lam2 ‖x - x*‖_G^2` on an invariant set `Inv` containing `x₀`,
the Lyapunov expectation contracts geometrically at rate `ρ ∈ [0, 1)` with `δ = ρ - φ_1` and
`φ_1 + φ_2 ≤ ρ < 1`, and both `E[‖x_k - x*‖_G^2]` and `E[f(x_{k-1})]` converge to `0`. -/
theorem ssdm_lyapunov_contraction {m n p q : ℕ} (P : SketchProblem m n p q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (hμ1 : 0 < P.globalMu1Pos)
    (rule : (Fin n → ℝ) → PMF (Fin q)) (hrule : Measurable fun x ↦ (rule x).toMeasure)
    (hvar : P.IsVariationalMaxRule rule)
    {Inv : (Fin n → ℝ) → Prop} {x₀ : Fin n → ℝ} (hInv₀ : Inv x₀)
    {ω γ ζ ξ lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam12 : lam1 ≤ lam2) (hω0 : 0 < ω)
    (hξ0 : 0 ≤ ξ) (hξ_lt : ξ < ζ * P.globalMu1Pos / P.globalMu2)
    (hγ_ge : max ξ (ζ - 2 + ω) ≤ γ)
    (hphi : P.ssdmPhi1 ω γ ζ lam1 + P.ssdmPhi2 ω γ ξ lam2 < 1)
    (hInv_step : ∀ (xCurr xPrev : Fin n → ℝ) (i : Fin q),
      Inv xCurr → Inv xPrev → Inv (P.ssdmStep ω γ i xCurr xPrev))
    (hspec : ∀ x : Fin n → ℝ, Inv x →
      lam1 * matNormSq P.G (x - xStar) ≤ 2 * P.ruleObj rule x ∧
        2 * P.ruleObj rule x ≤ lam2 * matNormSq P.G (x - xStar)) :
    let δ := P.ssdmDelta ω γ ζ ξ lam1 lam2
    let ρ := P.ssdmRho ω γ ζ ξ lam1 lam2
    let μ := P.ssdmTrajLaw ω γ x₀ rule hrule
    let V := P.ssdmLyapunov rule xStar ω ζ δ
    0 ≤ δ ∧ δ = ρ - P.ssdmPhi1 ω γ ζ lam1 ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      P.ssdmPhi1 ω γ ζ lam1 + P.ssdmPhi2 ω γ ξ lam2 ≤ ρ ∧
      (∀ k : ℕ, ∫ z, V (z (k + 1)) ∂μ ≤ ρ * ∫ z, V (z k) ∂μ) ∧
      (∀ k : ℕ, ∫ z, V (z k) ∂μ ≤
        ρ ^ k * ((1 + δ) * matNormSq P.G (x₀ - xStar) +
          (2 * ζ * ω / P.globalMu2) * P.ruleObj rule x₀)) ∧
      Tendsto (fun k ↦ ∫ z, matNormSq P.G ((z k).1 - xStar) ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ z, P.ruleObj rule (z k).2 ∂μ) atTop (𝓝 0) := by
  have ⟨_, hμ2⟩ := globalMu1Pos_le_globalMu2_of_pos P hμ1
  have hω2 := ssdm_omega_lt_two_of_phi_sum_lt_one P hμ1 hlam1 hlam12 hω0 hξ0 hξ_lt hγ_ge hphi
  have hζ_pos : 0 < ζ :=
    (mul_pos_iff_of_pos_right hμ1).mp ((div_pos_iff_of_pos_right hμ2).mp (hξ0.trans_lt hξ_lt))
  rcases ssdm_rho_delta_properties P hμ1 (hlam1.le.trans hlam12) hω0.le hξ0 hξ_lt hγ_ge hphi with
    ⟨_, hδ_nn, hδ_eq, hρ_nn, hρ_lt1, hsum_le_ρ, hξ_le, hφ₂_le⟩
  set δ := P.ssdmDelta ω γ ζ ξ lam1 lam2; set ρ := P.ssdmRho ω γ ζ ξ lam1 lam2
  set μ := P.ssdmTrajLaw ω γ x₀ rule hrule; set V := P.ssdmLyapunov rule xStar ω ζ δ
  have hV_split : ∀ k : ℕ, ∫ z, V (z k) ∂μ =
      (∫ z, matNormSq P.G ((z k).1 - xStar) ∂μ) +
        δ * (∫ z, matNormSq P.G ((z k).2 - xStar) ∂μ) +
        (2 * ζ * ω / P.globalMu2) * (∫ z, P.ruleObj rule (z k).2 ∂μ) := fun k ↦ by
    have h1 := P.integrable_eval_ssdmTrajLaw ω γ x₀ rule hrule k
      (fun s ↦ matNormSq P.G (s.1 - xStar))
    have h2 := P.integrable_eval_ssdmTrajLaw ω γ x₀ rule hrule k
      (fun s ↦ matNormSq P.G (s.2 - xStar))
    have h3 := P.integrable_eval_ssdmTrajLaw ω γ x₀ rule hrule k (fun s ↦ P.ruleObj rule s.2)
    have hcongr : (fun z : ℕ → (Fin n → ℝ) × (Fin n → ℝ) ↦ V (z k)) =
        fun z : ℕ → (Fin n → ℝ) × (Fin n → ℝ) ↦
          matNormSq P.G ((z k).1 - xStar) + δ * matNormSq P.G ((z k).2 - xStar) +
            (2 * ζ * ω / P.globalMu2) * P.ruleObj rule (z k).2 :=
      funext fun z ↦ P.ssdmLyapunov_of_sol rule hxStar ω ζ δ (z k)
    have hadd1 := integral_add (h1.add (h2.const_mul δ))
      (h3.const_mul (2 * ζ * ω / P.globalMu2))
    have hadd2 := integral_add h1 (h2.const_mul δ)
    simp only [Pi.add_apply, integral_const_mul] at hadd1 hadd2
    rw [hcongr, hadd1, hadd2]
  have hone : ∀ k : ℕ, ∫ z, V (z (k + 1)) ∂μ ≤ ρ * ∫ z, V (z k) ∂μ := fun k ↦ by
    have hrec := ssdm_expected_recurrence P hxStar hμ1 rule hrule hvar hInv₀
      hω0 hω2 hξ0 hγ_ge hInv_step hspec k
    have hr2_nn : 0 ≤ ∫ z, matNormSq P.G ((z k).2 - xStar) ∂μ :=
      integral_nonneg fun z ↦ matNormSq_nonneg_of_posSemidef P.G_posDef.posSemidef _
    have hf2_nn : 0 ≤ ∫ z, P.ruleObj rule (z k).2 ∂μ :=
      integral_nonneg fun z ↦ P.ruleObj_nonneg rule _
    have h1 := mul_le_mul_of_nonneg_right hφ₂_le hr2_nn
    have h2 : (2 * ξ * ω / P.globalMu1Pos) * (∫ z, P.ruleObj rule (z k).2 ∂μ) ≤
        (2 * ω * ζ * (δ + P.ssdmPhi1 ω γ ζ lam1) / P.globalMu2) *
          (∫ z, P.ruleObj rule (z k).2 ∂μ) := by
      refine mul_le_mul_of_nonneg_right ?_ hf2_nn
      have hratio : ξ / P.globalMu1Pos ≤ ζ * (δ + P.ssdmPhi1 ω γ ζ lam1) / P.globalMu2 := by
        rw [div_le_div_iff₀ hμ1 hμ2]; linarith [(le_div_iff₀ hμ2).mp hξ_le]
      have hmul := mul_le_mul_of_nonneg_left hratio (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hω0.le)
      have ha : 2 * ω * (ξ / P.globalMu1Pos) = 2 * ξ * ω / P.globalMu1Pos := by ring
      have hb : 2 * ω * (ζ * (δ + P.ssdmPhi1 ω γ ζ lam1) / P.globalMu2) =
          2 * ω * ζ * (δ + P.ssdmPhi1 ω γ ζ lam1) / P.globalMu2 := by ring
      linarith
    have hρ_eq : δ + P.ssdmPhi1 ω γ ζ lam1 = ρ := by linarith
    have halg : (δ + P.ssdmPhi1 ω γ ζ lam1) *
          ((∫ z, matNormSq P.G ((z k).1 - xStar) ∂μ) +
            δ * (∫ z, matNormSq P.G ((z k).2 - xStar) ∂μ) +
            (2 * ζ * ω / P.globalMu2) * (∫ z, P.ruleObj rule (z k).2 ∂μ)) =
        (P.ssdmPhi1 ω γ ζ lam1 + δ) * (∫ z, matNormSq P.G ((z k).1 - xStar) ∂μ) +
          δ * (δ + P.ssdmPhi1 ω γ ζ lam1) * (∫ z, matNormSq P.G ((z k).2 - xStar) ∂μ) +
          (2 * ω * ζ * (δ + P.ssdmPhi1 ω γ ζ lam1) / P.globalMu2) *
            (∫ z, P.ruleObj rule (z k).2 ∂μ) := by ring
    rw [hV_split (k + 1), hV_split k,
      P.ssdmTrajLaw_integral_shift_snd ω γ x₀ rule hrule
        (measurable_matNormSq_sub_const P.G xStar) k,
      P.ssdmTrajLaw_integral_shift_snd ω γ x₀ rule hrule (P.measurable_ruleObj hrule) k,
      ← hρ_eq, halg]
    linarith
  set C₀ : ℝ := (1 + δ) * matNormSq P.G (x₀ - xStar) +
      (2 * ζ * ω / P.globalMu2) * P.ruleObj rule x₀
  have hpow : ∀ k : ℕ, ∫ z, V (z k) ∂μ ≤ ρ ^ k * C₀ := fun k ↦ by
    induction k with
    | zero =>
      dsimp only [V, C₀]
      rw [pow_zero, one_mul, P.integral_zero_ssdmTrajLaw, P.ssdmLyapunov_diag_of_sol rule hxStar]
    | succ k ih =>
      calc ∫ z, V (z (k + 1)) ∂μ ≤ ρ * ∫ z, V (z k) ∂μ := hone k
        _ ≤ ρ * (ρ ^ k * C₀) := mul_le_mul_of_nonneg_left ih hρ_nn
        _ = ρ ^ (k + 1) * C₀ := by rw [pow_succ', mul_assoc]
  have hC₀_tend : Tendsto (fun k : ℕ ↦ ρ ^ k * C₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1).mul_const C₀
  have htend_r : Tendsto (fun k ↦ ∫ z, matNormSq P.G ((z k).1 - xStar) ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ integral_nonneg fun z ↦
      matNormSq_nonneg_of_posSemidef P.G_posDef.posSemidef _) (fun k ↦ ?_) hC₀_tend
    have h1 := hpow k; rw [hV_split k] at h1
    have hr2_nn : 0 ≤ δ * ∫ z, matNormSq P.G ((z k).2 - xStar) ∂μ :=
      mul_nonneg hδ_nn (integral_nonneg fun z ↦
        matNormSq_nonneg_of_posSemidef P.G_posDef.posSemidef _)
    have hf2_nn : 0 ≤ (2 * ζ * ω / P.globalMu2) * ∫ z, P.ruleObj rule (z k).2 ∂μ :=
      mul_nonneg (by positivity) (integral_nonneg fun z ↦ P.ruleObj_nonneg rule _)
    linarith
  have htend_f : Tendsto (fun k ↦ ∫ z, P.ruleObj rule (z k).2 ∂μ) atTop (𝓝 0) := by
    have hc_pos : 0 < 2 * ζ * ω / P.globalMu2 := by positivity
    have hf_tend : Tendsto (fun k : ℕ ↦ ρ ^ k * (C₀ / (2 * ζ * ω / P.globalMu2))) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1).mul_const
        (C₀ / (2 * ζ * ω / P.globalMu2))
    refine squeeze_zero (fun k ↦ integral_nonneg fun z ↦ P.ruleObj_nonneg rule _) (fun k ↦ ?_)
      hf_tend
    have h1 := hpow k; rw [hV_split k] at h1
    have hr1_nn : 0 ≤ ∫ z, matNormSq P.G ((z k).1 - xStar) ∂μ :=
      integral_nonneg fun z ↦ matNormSq_nonneg_of_posSemidef P.G_posDef.posSemidef _
    have hr2_nn : 0 ≤ δ * ∫ z, matNormSq P.G ((z k).2 - xStar) ∂μ :=
      mul_nonneg hδ_nn (integral_nonneg fun z ↦
        matNormSq_nonneg_of_posSemidef P.G_posDef.posSemidef _)
    calc ∫ z, P.ruleObj rule (z k).2 ∂μ
        ≤ (ρ ^ k * C₀) / (2 * ζ * ω / P.globalMu2) := (le_div_iff₀' hc_pos).mpr (by linarith)
      _ = ρ ^ k * (C₀ / (2 * ζ * ω / P.globalMu2)) := by ring
  exact ⟨hδ_nn, hδ_eq, hρ_nn, hρ_lt1, hsum_le_ρ, hone, hpow, htend_r, htend_f⟩

/-- Specialization of `ssdm_lyapunov_contraction` to any state-independent sketching rule
`fun _ ↦ prob` on the canonical affine range invariant `x₀ - t ∈ range(G⁻¹ Aᵀ)`. -/
theorem ssdm_lyapunov_contraction_constRule {m n p q : ℕ} (P : SketchProblem m n p q)
    (hμ1 : 0 < P.globalMu1Pos) (prob : PMF (Fin q))
    {x₀ : Fin n → ℝ} (hx₀ : x₀ - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin)
    {ω γ ζ ξ lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam12 : lam1 ≤ lam2) (hω0 : 0 < ω)
    (hξ0 : 0 ≤ ξ) (hξ_lt : ξ < ζ * P.globalMu1Pos / P.globalMu2)
    (hγ_ge : max ξ (ζ - 2 + ω) ≤ γ)
    (hphi : P.ssdmPhi1 ω γ ζ lam1 + P.ssdmPhi2 ω γ ξ lam2 < 1)
    (hspec : ∀ x : Fin n → ℝ, x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin →
      lam1 * matNormSq P.G (x - P.optSol) ≤ 2 * P.ruleObj (fun _ ↦ prob) x ∧
        2 * P.ruleObj (fun _ ↦ prob) x ≤ lam2 * matNormSq P.G (x - P.optSol)) :
    let δ := P.ssdmDelta ω γ ζ ξ lam1 lam2
    let ρ := P.ssdmRho ω γ ζ ξ lam1 lam2
    let μ := P.ssdmTrajLaw ω γ x₀ (fun _ ↦ prob) measurable_const
    let V := P.ssdmLyapunov (fun _ ↦ prob) P.optSol ω ζ δ
    0 ≤ δ ∧ δ = ρ - P.ssdmPhi1 ω γ ζ lam1 ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      P.ssdmPhi1 ω γ ζ lam1 + P.ssdmPhi2 ω γ ξ lam2 ≤ ρ ∧
      (∀ k : ℕ, ∫ z, V (z (k + 1)) ∂μ ≤ ρ * ∫ z, V (z k) ∂μ) ∧
      (∀ k : ℕ, ∫ z, V (z k) ∂μ ≤
        ρ ^ k * ((1 + δ) * matNormSq P.G (x₀ - P.optSol) +
          (2 * ζ * ω / P.globalMu2) * P.ruleObj (fun _ ↦ prob) x₀)) ∧
      Tendsto (fun k ↦ ∫ z, matNormSq P.G ((z k).1 - P.optSol) ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ z, P.ruleObj (fun _ ↦ prob) (z k).2 ∂μ) atTop (𝓝 0) :=
  ssdm_lyapunov_contraction P P.A_mulVec_optSol hμ1 (fun _ ↦ prob) measurable_const
    (P.isVariationalMaxRule_const prob)
    (Inv := fun x ↦ x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin)
    hx₀ hlam1 hlam12 hω0 hξ0 hξ_lt hγ_ge hphi
    (fun _ _ i h1 h2 ↦ ssdmStep_mem_range P ω γ i h1 h2) hspec

/-- **Counterexample for negative relaxation `ω < 0`**:
On `A = G = B = S_0 = I_2` (`q = 1`, `μ_1^+ = μ_2 = lam1 = lam2 = 1`), the parameters
`ω = -10, γ = 1/10, ξ = 0, ζ = 121/10` satisfy every explicitly written inequality of the
momentum theorem (`0 ≤ ξ < ζ μ_1^+ / μ_2`, `max {ξ, ζ - 2 + ω} ≤ γ`, `φ_1 + φ_2 = 11/25 < 1`),
and `x₀ = ![1, 0] ∈ range(G⁻¹ Aᵀ)`, yet `‖x_2 - x*‖_G^2 = 121 > 1 = ‖x_1 - x*‖_G^2` and
`E[V(z 1)] > ρ * E[V(z 0)]`. -/
theorem th_momentum1_negative_omega_counterexample :
    ∃ (P : SketchProblem 2 2 2 1) (prob : PMF (Fin 1)) (x₀ : Fin 2 → ℝ)
      (ω γ ζ ξ lam1 lam2 : ℝ),
      P.Exactness ∧ P.globalMu1Pos = 1 ∧ P.globalMu2 = 1 ∧ lam1 = 1 ∧ lam2 = 1 ∧
      x₀ - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin ∧
      (∀ x : Fin 2 → ℝ, lam1 * matNormSq P.G (x - P.optSol) = 2 * P.ruleObj (fun _ ↦ prob) x) ∧
      0 ≤ ξ ∧ ξ < ζ * P.globalMu1Pos / P.globalMu2 ∧
      max ξ (ζ - 2 + ω) ≤ γ ∧ P.ssdmPhi1 ω γ ζ lam1 + P.ssdmPhi2 ω γ ξ lam2 < 1 ∧
      matNormSq P.G (x₀ - P.optSol) <
        ∫ z, matNormSq P.G ((z 1).1 - P.optSol)
          ∂(P.ssdmTrajLaw ω γ x₀ (fun _ ↦ prob) measurable_const) ∧
      P.ssdmRho ω γ ζ ξ lam1 lam2 *
          ∫ z, P.ssdmLyapunov (fun _ ↦ prob) P.optSol ω ζ (P.ssdmDelta ω γ ζ ξ lam1 lam2) (z 0)
            ∂(P.ssdmTrajLaw ω γ x₀ (fun _ ↦ prob) measurable_const) <
        ∫ z, P.ssdmLyapunov (fun _ ↦ prob) P.optSol ω ζ (P.ssdmDelta ω γ ζ ξ lam1 lam2) (z 1)
          ∂(P.ssdmTrajLaw ω γ x₀ (fun _ ↦ prob) measurable_const) := by
  classical
  have hrows : ∀ r : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ).row r ≠ 0 := fun r h ↦ by
    have := congrFun h r; simp [Matrix.row_apply] at this
  let P : SketchProblem 2 2 2 1 :=
    { A := 1, b := 0, t := 0, G := 1, B := 1, S := fun _ ↦ 1,
      G_posDef := Matrix.PosDef.one, B_posDef := Matrix.PosDef.one,
      consistent := ⟨0, by simp⟩, no_zero_rows := hrows }
  have hinv1 : matrixInvHalf (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [matrixInvHalf_def, CFC.sqrt_one, inv_one]
  have hH0 : P.sketchProjH 0 = 1 := by
    rw [SketchProblem.sketchProjH_def]
    simp only [P, Matrix.transpose_one, Matrix.mul_one, inv_one, symmPinv_def,
      covariancePseudoInverse_of_posDef Matrix.PosDef.one]
  have hT0 : P.sketchT 0 = 1 := by
    rw [SketchProblem.sketchT_def, SketchProblem.sketchZ_def, hH0]; simp [P, hinv1]
  have hEx : P.Exactness :=
    Or.inl (by rw [SketchProblem.sumH_def, Fin.sum_univ_one, hH0]; exact Matrix.PosDef.one)
  have heig : P.mu1PosOf 0 = 1 ∧ P.mu2Of 0 = 1 :=
    idempotent_posSemidef_eigs (P.posSemidef_sketchT 0) (P.sketchT_sq_of_G_eq_B rfl 0)
      (by rw [hT0]; exact one_ne_zero)
  obtain ⟨hμ1, hμ2⟩ := P.globalMu_eq_const_of_forall
    (fun i ↦ by fin_cases i; exact heig.1) (fun i ↦ by fin_cases i; exact heig.2)
  have hopt : P.optSol = 0 := (P.eq_optSol_iff.mpr ⟨by simp [P], by simp [P]⟩).symm
  let prob : PMF (Fin 1) := PMF.pure 0; let x₀ : Fin 2 → ℝ := ![1, 0]
  let ω : ℝ := -10; let γ : ℝ := 1 / 10; let ζ : ℝ := 121 / 10; let ξ : ℝ := 0
  have hobj_eq : ∀ x : Fin 2 → ℝ, P.ruleObj (fun _ ↦ prob) x = (1 / 2 : ℝ) * matNormSq P.G x := by
    intro x; rw [SketchProblem.ruleObj_apply, SketchProblem.expectedObj_def, Fin.sum_univ_one]
    simp [prob, SketchProblem.sketchObj_def, hH0, P]
  have hstep0 : P.ssdmStep ω γ 0 x₀ x₀ = ![11, 0] := by
    have hg : P.sketchGradG 0 x₀ = x₀ := by
      rw [SketchProblem.sketchGradG_def, SketchProblem.sketchGrad_def, hH0]; simp [P]
    rw [SketchProblem.ssdmStep_def, ssdStepsize_eq_one_of_G_eq_B P rfl 0 x₀, hg, sub_self,
      smul_zero, add_zero]
    ext i; fin_cases i <;> norm_num [x₀, ω]
  refine ⟨P, prob, x₀, ω, γ, ζ, ξ, 1, 1, hEx, hμ1, hμ2, rfl, rfl, ⟨x₀, by simp [P]⟩,
    fun x ↦ by rw [hopt, sub_zero, hobj_eq x]; ring, le_rfl,
    by rw [hμ1, hμ2]; norm_num [ξ, ζ], by norm_num [ξ, ζ, ω, γ],
    by rw [SketchProblem.ssdmPhi1_def, SketchProblem.ssdmPhi2_def, hμ1, hμ2]; norm_num [ω, γ, ζ, ξ],
    ?_, ?_⟩
  · change matNormSq P.G (x₀ - P.optSol) <
      ∫ z, ((fun x ↦ matNormSq P.G (x - P.optSol)) ∘ Prod.fst) (z (0 + 1))
        ∂(P.ssdmTrajLaw ω γ x₀ (fun _ ↦ prob) measurable_const)
    rw [P.integral_eval_succ_ssdmTrajLaw ω γ x₀ (fun _ ↦ prob) measurable_const 0
      ((measurable_matNormSq_sub_const P.G P.optSol).comp measurable_fst)]
    dsimp only [Function.comp]
    simp only [Fin.sum_univ_one, prob, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    rw [P.integral_zero_ssdmTrajLaw
      (ψ := fun s ↦ matNormSq P.G (P.ssdmStep ω γ 0 s.1 s.2 - P.optSol)),
      hstep0, hopt, sub_zero, sub_zero]
    simp [P, x₀, matNormSq_one, dotProduct, Fin.sum_univ_two]; norm_num
  · have hφ1 : P.ssdmPhi1 ω γ ζ 1 = 33 / 25 := by
      rw [SketchProblem.ssdmPhi1_def, hμ2]; norm_num [ω, γ, ζ]
    have hφ2 : P.ssdmPhi2 ω γ ξ 1 = -22 / 25 := by
      rw [SketchProblem.ssdmPhi2_def, hμ1]; norm_num [ω, γ, ξ]
    have hsqrt0 : Real.sqrt (P.ssdmPhi1 ω γ ζ 1 ^ 2 + 4 * P.ssdmPhi2 ω γ ξ 1) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (by rw [hφ1, hφ2]; norm_num)
    have hδ_val : P.ssdmDelta ω γ ζ ξ 1 1 = 0 := by
      rw [SketchProblem.ssdmDelta_def, hsqrt0, hφ1, hμ1, hμ2]; norm_num [ξ, ζ]
    have hρ_val : P.ssdmRho ω γ ζ ξ 1 1 = 33 / 50 := by
      rw [SketchProblem.ssdmRho_def, hsqrt0, hφ1, hμ1, hμ2]; norm_num [ξ, ζ]
    have hmeas_V : Measurable (P.ssdmLyapunov (fun _ ↦ prob) P.optSol ω ζ
        (P.ssdmDelta ω γ ζ ξ 1 1)) := by
      rw [SketchProblem.ssdmLyapunov_def]
      exact (((measurable_matNormSq_sub_const P.G P.optSol).comp measurable_fst).add
        (((measurable_matNormSq_sub_const P.G P.optSol).comp measurable_snd).const_mul _)).add
        ((((P.measurable_ruleObj measurable_const).comp measurable_snd).sub
          measurable_const).const_mul _)
    rw [P.integral_zero_ssdmTrajLaw,
      P.integral_eval_succ_ssdmTrajLaw ω γ x₀ (fun _ ↦ prob) measurable_const 0 hmeas_V]
    simp only [Fin.sum_univ_one, prob, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    rw [P.integral_zero_ssdmTrajLaw (ψ := fun s ↦
        P.ssdmLyapunov (fun _ ↦ prob) P.optSol ω ζ (P.ssdmDelta ω γ ζ ξ 1 1)
          (P.ssdmStep ω γ 0 s.1 s.2, s.1)),
      P.ssdmLyapunov_of_sol _ P.A_mulVec_optSol, P.ssdmLyapunov_of_sol _ P.A_mulVec_optSol,
      hstep0, hδ_val, hρ_val, hμ2, hopt, sub_zero, sub_zero, hobj_eq x₀]
    have hn1 : matNormSq P.G x₀ = 1 := by
      simp [P, x₀, matNormSq_one, dotProduct, Fin.sum_univ_two]
    have hn2 : matNormSq P.G ![11, 0] = 121 := by
      simp [P, matNormSq_one, dotProduct, Fin.sum_univ_two]; norm_num
    rw [hn1, hn2]; norm_num [ω, ζ]

end LyapunovConvergence

end Papers.arxiv_2012_13087
