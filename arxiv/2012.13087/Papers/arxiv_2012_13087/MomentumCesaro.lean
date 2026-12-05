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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2012_13087.Defs
public import Papers.arxiv_2012_13087.Momentum
public import Papers.arxiv_2012_13087.RuleObjective
public import Papers.arxiv_2012_13087.Trajectory

import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Papers.arxiv_2012_13087.SpectralBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Projection Specialization (`G = B`) and Cesàro `O(1/k)` Convergence for SSDM

Formalizes Remark 16 (`rem1`) and Theorem 17 (`th:cesaro`) of Morshed–Ahmad–Noor-E-Alam
(`arXiv:2012.13087v1`):

1. **Projection specialization `G = B` and Loizou–Richtárik limit (`rem1`)**:
   `globalMu_eq_one_of_G_eq_B`, `ssdmGammaBound`, `rem1_phi_sum_lt_one_iff`,
   `rem1_loizou_richtarik_convergence`, `rem1_comparison_reversed`, and
   `rem1_comparison_counterexample`.
2. **Cesàro `O(1/k)` function-value convergence (`th:cesaro`)**:
   `ssdm_cesaro_avg_sum_bound`, `ssdm_cesaro_convergence`, `ssdm_cesaro_convergence_constRule`,
   `ssdm_cesaro_convergence_of_G_eq_B`, and `th_cesaro_counterexample`.

## Main declarations

- `Papers.«arxiv-2012.13087».globalMu_eq_one_of_G_eq_B`,
  `Papers.«arxiv-2012.13087».ssdmGammaBound`,
  `Papers.«arxiv-2012.13087».rem1_phi_sum_lt_one_iff`,
  `Papers.«arxiv-2012.13087».rem1_loizou_richtarik_convergence`,
  `Papers.«arxiv-2012.13087».rem1_comparison_reversed`,
  `Papers.«arxiv-2012.13087».rem1_comparison_counterexample`
- `Papers.«arxiv-2012.13087».ssdm_cesaro_avg_sum_bound`,
  `Papers.«arxiv-2012.13087».ssdm_cesaro_convergence`,
  `Papers.«arxiv-2012.13087».ssdm_cesaro_convergence_constRule`,
  `Papers.«arxiv-2012.13087».ssdm_cesaro_convergence_of_G_eq_B`,
  `Papers.«arxiv-2012.13087».th_cesaro_counterexample`

## Source correspondence

- `sample.tex`:
  - Remark 16 (`rem1`, lines 687–698): `globalMu_eq_one_of_G_eq_B`, `ssdmGammaBound`,
    `rem1_phi_sum_lt_one_iff`, `rem1_loizou_richtarik_convergence`, `rem1_comparison_reversed`,
    `rem1_comparison_counterexample`
  - Theorem 17 (`th:cesaro`, lines 731–737) and proof eqs. `(37)–(41)` (lines 1321–1375):
    `ssdm_cesaro_avg_sum_bound`, `ssdm_cesaro_convergence`, `ssdm_cesaro_convergence_constRule`,
    `ssdm_cesaro_convergence_of_G_eq_B`, `th_cesaro_counterexample`

## Formalization Notes

- Remark 16 (`rem1`, line 695) states `φ_1(ζ, ξ) + φ_2(ζ, ξ) ≤ φ_1(0, 0) + φ_2(0, 0)`,
  `γ(0, 0) ≤ γ(ζ, ξ)`, and `ρ(ζ, ξ) ≤ ρ(0, 0)` under `0 < ζ` and `ξ / ζ < λ_1^+ / λ_2`; since
  `(φ_1(ζ, ξ) + φ_2(ζ, ξ)) - (φ_1(0, 0) + φ_2(0, 0)) = ω (ζ λ_1^+ - ξ λ_2) > 0`, these
  comparisons hold in the opposite direction (`rem1_comparison_reversed`,
  `rem1_comparison_counterexample`).
- Theorem 17 (`th:cesaro`, line 735, proof lines 1327, 1339) bounds `α_i^2 ‖∇^G f_i(x_l)‖_G^2` by
  `(2 / μ_2^2) f_i(x_l)` instead of `2 α_i f_i(x_l)`, omitting a factor of `μ_2` on `- ω μ_1^+`
  in the denominator and using `ω / μ_2 + γ (1 + μ_2 / μ_1^+) < 2` in place of the scale-invariant
  `ω + γ (1 + μ_2 / μ_1^+) < 2`. When `B = 4 I_1, G = I_1` (`μ_1^+ = μ_2 = 4`),
  `γ = 0, ω = 3/2, k = 1`, the literal bound gives `8/39 < 2 = f(x_1)`
  (`th_cesaro_counterexample`); the scale-invariant bound has denominator
  `2 ω k (2 μ_1^+ - γ μ_1^+ - γ μ_2 - ω μ_1^+)` (`ssdm_cesaro_convergence`).
-/

public section

namespace Papers.arxiv_2012_13087

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped ENNReal MatrixOrder

section ProjectionSpecialization

/-- When `G = B`, every nonzero sketch operator `T_i` is an orthogonal projector with
`μ_1^+(i) = μ_2(i) = 1`, hence `globalMu1Pos = 1` and `globalMu2 = 1` whenever every `T_i ≠ 0`. -/
theorem globalMu_eq_one_of_G_eq_B {m n p q : ℕ} [NeZero q] (P : SketchProblem m n p q)
    (hGB : P.G = P.B) (hTne : ∀ i : Fin q, P.sketchT i ≠ 0) :
    P.globalMu1Pos = 1 ∧ P.globalMu2 = 1 := by
  have heig : ∀ i : Fin q, P.mu1PosOf i = 1 ∧ P.mu2Of i = 1 := fun i ↦
    idempotent_posSemidef_eigs (P.posSemidef_sketchT i) (P.sketchT_sq_of_G_eq_B hGB i) (hTne i)
  exact P.globalMu_eq_const_of_forall (fun i ↦ (heig i).1) (fun i ↦ (heig i).2)

/-- Quadratic upper threshold `γ(ζ, ξ)` for the heavy-ball momentum parameter when
`μ_1^+ = μ_2 = 1`:
`γ(ζ, ξ) = (-4 + ω lam1 - ω lam2 + √((4 - ω lam1 + ω lam2)^2 + 16 ξ ω lam2 +`
`16 ω (2 - ω - ζ) lam1)) / 8`. -/
noncomputable def ssdmGammaBound (ω lam1 lam2 ζ ξ : ℝ) : ℝ :=
  (-4 + ω * lam1 - ω * lam2 +
    Real.sqrt ((4 - ω * lam1 + ω * lam2) ^ 2 +
      16 * ξ * ω * lam2 + 16 * ω * (2 - ω - ζ) * lam1)) / 8
/-- Definitional unfolding of `ssdmGammaBound`. -/
theorem ssdmGammaBound_def (ω lam1 lam2 ζ ξ : ℝ) :
    ssdmGammaBound ω lam1 lam2 ζ ξ =
      (-4 + ω * lam1 - ω * lam2 +
        Real.sqrt ((4 - ω * lam1 + ω * lam2) ^ 2 +
          16 * ξ * ω * lam2 + 16 * ω * (2 - ω - ζ) * lam1)) / 8 := by rfl

/-- Exact quadratic characterization of `φ_1 + φ_2 < 1` in the projection case `μ_1^+ = μ_2 = 1`. -/
theorem rem1_phi_sum_lt_one_iff {m n p q : ℕ} (P : SketchProblem m n p q)
    (hμ1 : P.globalMu1Pos = 1) (hμ2 : P.globalMu2 = 1)
    {ω γ lam1 lam2 ζ ξ : ℝ} (hγ0 : 0 ≤ γ) (hω0 : 0 < ω) (hlam12 : lam1 ≤ lam2)
    (hconst_pos : 0 < ω * (2 - ω - ζ) * lam1 + ξ * ω * lam2) :
    P.ssdmPhi1 ω γ ζ lam1 + P.ssdmPhi2 ω γ ξ lam2 < 1 ↔ γ < ssdmGammaBound ω lam1 lam2 ζ ξ := by
  set b : ℝ := 4 - ω * lam1 + ω * lam2; set c : ℝ := ω * (2 - ω - ζ) * lam1 + ξ * ω * lam2
  have hb_pos : 0 < b := by
    have := mul_nonneg hω0.le (sub_nonneg.mpr hlam12); dsimp only [b]; linarith
  have hdisc_pos : 0 < b ^ 2 + 16 * c := by nlinarith
  have hquad : P.ssdmPhi1 ω γ ζ lam1 + P.ssdmPhi2 ω γ ξ lam2 - 1 = 4 * γ ^ 2 + b * γ - c := by
    rw [SketchProblem.ssdmPhi1_def, SketchProblem.ssdmPhi2_def, hμ1, hμ2]; dsimp only [b, c]; ring
  have hbound : ssdmGammaBound ω lam1 lam2 ζ ξ = (-b + Real.sqrt (b ^ 2 + 16 * c)) / 8 := by
    rw [ssdmGammaBound_def]
    have hrad : (4 - ω * lam1 + ω * lam2) ^ 2 + 16 * ξ * ω * lam2 +
        16 * ω * (2 - ω - ζ) * lam1 = b ^ 2 + 16 * c := by dsimp only [b, c]; ring
    have hlin : -4 + ω * lam1 - ω * lam2 = -b := by dsimp only [b]; ring
    rw [hrad, hlin]
  have h8γb_pos : 0 < 8 * γ + b := by linarith
  rw [← sub_lt_zero, hquad, hbound,
    show 4 * γ ^ 2 + b * γ - c < 0 ↔ (8 * γ + b) ^ 2 < b ^ 2 + 16 * c from
      ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩]
  constructor
  · intro hsq
    have hsqrt : 8 * γ + b < Real.sqrt (b ^ 2 + 16 * c) := by
      rw [← Real.sqrt_sq h8γb_pos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    linarith
  · intro hlt
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (b ^ 2 + 16 * c)])
      (show 8 * γ + b < Real.sqrt (b ^ 2 + 16 * c) by linarith)
    rwa [Real.sq_sqrt hdisc_pos.le] at hsq

/-- **Loizou–Richtárik `(ζ = 0, ξ = 0)` specialization for `G = B`**:
When `G = B`, every `T_i ≠ 0` (`μ_1^+ = μ_2 = 1`), `0 < ω < 2`, and
`0 ≤ γ < ssdmGammaBound ω lam1 lam2 0 0`, the heavy-ball iterates satisfy
`E[‖x_{k+1} - x*‖_G^2] ≤ ρ_0^k (1 + δ_0) ‖x_0 - x*‖_G^2` and
`E[f(x_{k+1})] ≤ ((1 + δ_0) lam2 / 2) ρ_0^k ‖x_0 - x*‖_G^2`. -/
theorem rem1_loizou_richtarik_convergence {m n p q : ℕ} [NeZero q] (P : SketchProblem m n p q)
    (hGB : P.G = P.B) (hTne : ∀ i : Fin q, P.sketchT i ≠ 0)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b)
    (rule : (Fin n → ℝ) → PMF (Fin q)) (hrule : Measurable fun x ↦ (rule x).toMeasure)
    (hvar : P.IsVariationalMaxRule rule)
    {Inv : (Fin n → ℝ) → Prop} {x₀ : Fin n → ℝ} (hInv₀ : Inv x₀)
    {ω γ lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam12 : lam1 ≤ lam2) (hω0 : 0 < ω) (hω2 : ω < 2)
    (hγ0 : 0 ≤ γ) (hγ_lt : γ < ssdmGammaBound ω lam1 lam2 0 0)
    (hInv_step : ∀ (xCurr xPrev : Fin n → ℝ) (i : Fin q),
      Inv xCurr → Inv xPrev → Inv (P.ssdmStep ω γ i xCurr xPrev))
    (hspec : ∀ x : Fin n → ℝ, Inv x →
      lam1 * matNormSq P.G (x - xStar) ≤ 2 * P.ruleObj rule x ∧
        2 * P.ruleObj rule x ≤ lam2 * matNormSq P.G (x - xStar)) :
    let φ₁ := P.ssdmPhi1 ω γ 0 lam1
    let φ₂ := P.ssdmPhi2 ω γ 0 lam2
    let ρ₀ := (φ₁ + Real.sqrt (φ₁ ^ 2 + 4 * φ₂)) / 2
    let δ₀ := ρ₀ - φ₁
    let μ := P.ssdmTrajLaw ω γ x₀ rule hrule
    0 ≤ δ₀ ∧ 0 ≤ ρ₀ ∧ ρ₀ < 1 ∧ φ₁ + φ₂ ≤ ρ₀ ∧
      (∀ k : ℕ, ∫ z, matNormSq P.G ((z k).1 - xStar) ∂μ ≤
        ρ₀ ^ k * (1 + δ₀) * matNormSq P.G (x₀ - xStar)) ∧
      (∀ k : ℕ, ∫ z, P.ruleObj rule (z k).1 ∂μ ≤
        ((1 + δ₀) * lam2 / 2) * ρ₀ ^ k * matNormSq P.G (x₀ - xStar)) := by
  have ⟨hμ1, hμ2⟩ := globalMu_eq_one_of_G_eq_B P hGB hTne
  have hμ1_pos : 0 < P.globalMu1Pos := by rw [hμ1]; exact zero_lt_one
  have hconst_pos : 0 < ω * (2 - ω - 0) * lam1 + 0 * ω * lam2 := by
    have : 0 < 2 - ω := sub_pos.mpr hω2
    rw [sub_zero, zero_mul, zero_mul, add_zero]; positivity
  have hphi : P.ssdmPhi1 ω γ 0 lam1 + P.ssdmPhi2 ω γ 0 lam2 < 1 :=
    (rem1_phi_sum_lt_one_iff P hμ1 hμ2 hγ0 hω0 hlam12 hconst_pos).mpr hγ_lt
  set φ₁ := P.ssdmPhi1 ω γ 0 lam1; set φ₂ := P.ssdmPhi2 ω γ 0 lam2
  set ρ₀ := (φ₁ + Real.sqrt (φ₁ ^ 2 + 4 * φ₂)) / 2; set δ₀ := ρ₀ - φ₁
  set μ := P.ssdmTrajLaw ω γ x₀ rule hrule
  have hφ₂_nn : 0 ≤ φ₂ := by
    rw [show φ₂ = γ + 2 * γ ^ 2 + (γ - 0) * ω / P.globalMu1Pos * lam2 from P.ssdmPhi2_def .., hμ1]
    have : 0 ≤ lam2 := hlam1.le.trans hlam12; positivity
  have hdisc_nn : 0 ≤ φ₁ ^ 2 + 4 * φ₂ := by nlinarith
  have hsqrt_ge : |φ₁| ≤ Real.sqrt (φ₁ ^ 2 + 4 * φ₂) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hδ₀_nn : 0 ≤ δ₀ := by dsimp only [δ₀, ρ₀]; linarith [(le_abs_self φ₁).trans hsqrt_ge]
  have hρ₀_nn : 0 ≤ ρ₀ := by dsimp only [ρ₀]; linarith [(neg_le_abs φ₁).trans hsqrt_ge]
  have hρ₀_lt1 : ρ₀ < 1 := by
    have h2sub : 0 < 2 - φ₁ := by linarith
    have hsqrt_lt : Real.sqrt (φ₁ ^ 2 + 4 * φ₂) < 2 - φ₁ := by
      rw [← Real.sqrt_sq h2sub.le]; exact Real.sqrt_lt_sqrt hdisc_nn (by nlinarith)
    dsimp only [ρ₀]; linarith
  have hsum_le : φ₁ + φ₂ ≤ ρ₀ := by
    dsimp only [ρ₀]
    by_cases hsign : φ₁ + 2 * φ₂ ≤ 0
    · linarith [Real.sqrt_nonneg (φ₁ ^ 2 + 4 * φ₂)]
    · push Not at hsign
      have hsqrt_ge' : φ₁ + 2 * φ₂ ≤ Real.sqrt (φ₁ ^ 2 + 4 * φ₂) := by
        rw [← Real.sqrt_sq hsign.le]; exact Real.sqrt_le_sqrt (by nlinarith)
      linarith
  have hquad_eq : δ₀ * ρ₀ = φ₂ := by have := Real.sq_sqrt hdisc_nn; dsimp only [δ₀, ρ₀]; nlinarith
  have hV_step : ∀ k : ℕ,
      (∫ z, matNormSq P.G ((z (k + 1)).1 - xStar) ∂μ) +
          δ₀ * (∫ z, matNormSq P.G ((z (k + 1)).2 - xStar) ∂μ) ≤
        ρ₀ * ((∫ z, matNormSq P.G ((z k).1 - xStar) ∂μ) +
          δ₀ * (∫ z, matNormSq P.G ((z k).2 - xStar) ∂μ)) := fun k ↦ by
    have hrec := ssdm_expected_recurrence (ζ := 0) (ξ := 0) P hxStar hμ1_pos rule hrule hvar hInv₀
      hω0 hω2 le_rfl (max_le hγ0 (by linarith)) hInv_step hspec k
    simp only [mul_zero, zero_mul, zero_div, add_zero] at hrec
    rw [P.ssdmTrajLaw_integral_shift_snd ω γ x₀ rule hrule
      (measurable_matNormSq_sub_const P.G xStar) k]
    have hρ_eq : φ₁ + δ₀ = ρ₀ := by dsimp only [δ₀]; ring
    have halg : ρ₀ * ((∫ z, matNormSq P.G ((z k).1 - xStar) ∂μ) +
          δ₀ * (∫ z, matNormSq P.G ((z k).2 - xStar) ∂μ)) =
        (φ₁ + δ₀) * (∫ z, matNormSq P.G ((z k).1 - xStar) ∂μ) +
          (δ₀ * ρ₀) * (∫ z, matNormSq P.G ((z k).2 - xStar) ∂μ) := by rw [← hρ_eq]; ring
    rw [halg, hquad_eq]; linarith
  have hV_pow : ∀ k : ℕ,
      (∫ z, matNormSq P.G ((z k).1 - xStar) ∂μ) +
          δ₀ * (∫ z, matNormSq P.G ((z k).2 - xStar) ∂μ) ≤
        ρ₀ ^ k * (1 + δ₀) * matNormSq P.G (x₀ - xStar) := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_zero, one_mul, P.integral_zero_ssdmTrajLaw (ψ := fun s ↦ matNormSq P.G (s.1 - xStar)),
        P.integral_zero_ssdmTrajLaw (ψ := fun s ↦ matNormSq P.G (s.2 - xStar))]
      linarith
    | succ k ih =>
      calc _ ≤ ρ₀ * _ := hV_step k
        _ ≤ ρ₀ * (ρ₀ ^ k * (1 + δ₀) * matNormSq P.G (x₀ - xStar)) :=
            mul_le_mul_of_nonneg_left ih hρ₀_nn
        _ = ρ₀ ^ (k + 1) * (1 + δ₀) * matNormSq P.G (x₀ - xStar) := by rw [pow_succ']; ring
  have hr_pow : ∀ k : ℕ, ∫ z, matNormSq P.G ((z k).1 - xStar) ∂μ ≤
      ρ₀ ^ k * (1 + δ₀) * matNormSq P.G (x₀ - xStar) := fun k ↦ by
    have : 0 ≤ δ₀ * ∫ z, matNormSq P.G ((z k).2 - xStar) ∂μ :=
      mul_nonneg hδ₀_nn (integral_nonneg fun z ↦
        matNormSq_nonneg_of_posSemidef P.G_posDef.posSemidef _)
    linarith [hV_pow k]
  have hf_pow : ∀ k : ℕ, ∫ z, P.ruleObj rule (z k).1 ∂μ ≤
      ((1 + δ₀) * lam2 / 2) * ρ₀ ^ k * matNormSq P.G (x₀ - xStar) := fun k ↦ by
    have hae_inv := P.ae_invariant_ssdmTrajLaw ω γ x₀ rule hrule (Inv := fun s ↦ Inv s.1 ∧ Inv s.2)
      ⟨hInv₀, hInv₀⟩ (fun s i ⟨h1, h2⟩ ↦ ⟨hInv_step s.1 s.2 i h1 h2, h1⟩) k
    have hf_le_r : ∫ z, P.ruleObj rule (z k).1 ∂μ ≤
        (lam2 / 2) * ∫ z, matNormSq P.G ((z k).1 - xStar) ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_ae
        (P.integrable_eval_ssdmTrajLaw ω γ x₀ rule hrule k (fun s ↦ P.ruleObj rule s.1))
        ((P.integrable_eval_ssdmTrajLaw ω γ x₀ rule hrule k
          (fun s ↦ matNormSq P.G (s.1 - xStar))).const_mul (lam2 / 2)) ?_
      filter_upwards [hae_inv] with z ⟨hz1, _⟩; linarith [(hspec (z k).1 hz1).2]
    calc ∫ z, P.ruleObj rule (z k).1 ∂μ ≤ (lam2 / 2) * ∫ z, matNormSq P.G ((z k).1 - xStar) ∂μ :=
          hf_le_r
      _ ≤ (lam2 / 2) * (ρ₀ ^ k * (1 + δ₀) * matNormSq P.G (x₀ - xStar)) :=
          mul_le_mul_of_nonneg_left (hr_pow k) (by linarith)
      _ = ((1 + δ₀) * lam2 / 2) * ρ₀ ^ k * matNormSq P.G (x₀ - xStar) := by ring
  exact ⟨hδ₀_nn, hρ₀_nn, hρ₀_lt1, hsum_le, hr_pow, hf_pow⟩

/-- **Sign reversal of the `(ζ, ξ)` vs `(0, 0)` comparison**:
When `μ_1^+ = μ_2 = 1`, `0 < ω`, `0 < ζ`, `0 < lam2`, and `ξ / ζ < lam1 / lam2`,
the difference `(φ_1(ζ, ξ) + φ_2(ζ, ξ)) - (φ_1(0, 0) + φ_2(0, 0))` equals `ω (ζ lam1 - ξ lam2) > 0`,
hence `φ_1(0, 0) + φ_2(0, 0) < φ_1(ζ, ξ) + φ_2(ζ, ξ)` and `γ(ζ, ξ) < γ(0, 0)`. -/
theorem rem1_comparison_reversed {m n p q : ℕ} (P : SketchProblem m n p q)
    (hμ1 : P.globalMu1Pos = 1) (hμ2 : P.globalMu2 = 1)
    {ω γ lam1 lam2 ζ ξ : ℝ} (hω0 : 0 < ω) (hζ0 : 0 < ζ) (hlam2 : 0 < lam2)
    (hratio : ξ / ζ < lam1 / lam2)
    (hdisc0 : 0 < (4 - ω * lam1 + ω * lam2) ^ 2 + 16 * ω * (2 - ω) * lam1) :
    (P.ssdmPhi1 ω γ ζ lam1 + P.ssdmPhi2 ω γ ξ lam2) -
        (P.ssdmPhi1 ω γ 0 lam1 + P.ssdmPhi2 ω γ 0 lam2) = ω * (ζ * lam1 - ξ * lam2) ∧
      P.ssdmPhi1 ω γ 0 lam1 + P.ssdmPhi2 ω γ 0 lam2 <
        P.ssdmPhi1 ω γ ζ lam1 + P.ssdmPhi2 ω γ ξ lam2 ∧
      ssdmGammaBound ω lam1 lam2 ζ ξ < ssdmGammaBound ω lam1 lam2 0 0 := by
  have hdiff_pos : 0 < ζ * lam1 - ξ * lam2 := by linarith [(div_lt_div_iff₀ hζ0 hlam2).mp hratio]
  have hident : (P.ssdmPhi1 ω γ ζ lam1 + P.ssdmPhi2 ω γ ξ lam2) -
        (P.ssdmPhi1 ω γ 0 lam1 + P.ssdmPhi2 ω γ 0 lam2) = ω * (ζ * lam1 - ξ * lam2) := by
    rw [SketchProblem.ssdmPhi1_def, SketchProblem.ssdmPhi2_def,
      SketchProblem.ssdmPhi1_def, SketchProblem.ssdmPhi2_def, hμ1, hμ2]; ring
  have hphi_lt : P.ssdmPhi1 ω γ 0 lam1 + P.ssdmPhi2 ω γ 0 lam2 <
      P.ssdmPhi1 ω γ ζ lam1 + P.ssdmPhi2 ω γ ξ lam2 := by
    have := mul_pos hω0 hdiff_pos; linarith
  have hγ_lt : ssdmGammaBound ω lam1 lam2 ζ ξ < ssdmGammaBound ω lam1 lam2 0 0 := by
    rw [ssdmGammaBound_def, ssdmGammaBound_def]
    set D0 : ℝ := (4 - ω * lam1 + ω * lam2) ^ 2 + 16 * ω * (2 - ω) * lam1
    set D1 : ℝ := (4 - ω * lam1 + ω * lam2) ^ 2 + 16 * ξ * ω * lam2 + 16 * ω * (2 - ω - ζ) * lam1
    have hD_lt : D1 < D0 := by
      have : D0 - D1 = 16 * ω * (ζ * lam1 - ξ * lam2) := by dsimp only [D0, D1]; ring
      nlinarith
    have hsqrt_lt : Real.sqrt D1 < Real.sqrt D0 := by
      by_cases hD1 : 0 ≤ D1
      · exact Real.sqrt_lt_sqrt hD1 hD_lt
      · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hD1)]; exact Real.sqrt_pos.mpr hdisc0
    rw [show (4 - ω * lam1 + ω * lam2) ^ 2 + 16 * 0 * ω * lam2 +
        16 * ω * (2 - ω - 0) * lam1 = D0 by dsimp only [D0]; ring]
    linarith
  exact ⟨hident, hphi_lt, hγ_lt⟩

/-- **Concrete counterexample to the `(ζ, ξ)` vs `(0, 0)` improvement inequalities**:
On `A = G = B = S_0 = I_2` (`μ_1^+ = μ_2 = lam1 = lam2 = 1`), `ζ = 1/10, ξ = 1/20, ω = 1, γ = 1/10`
satisfy every stated condition, yet `φ_1(0, 0) + φ_2(0, 0) < φ_1(ζ, ξ) + φ_2(ζ, ξ)`,
`γ(ζ, ξ) < γ(0, 0)`, and `ρ(0, 0) < ρ(ζ, ξ)`. -/
theorem rem1_comparison_counterexample :
    ∃ (P : SketchProblem 2 2 2 1) (ω γ lam1 lam2 ζ ξ : ℝ),
      P.G = P.B ∧ P.globalMu1Pos = 1 ∧ P.globalMu2 = 1 ∧
      lam1 = 1 ∧ lam2 = 1 ∧ 0 < ζ ∧ 0 ≤ ξ ∧
      ξ / ζ < lam1 / lam2 ∧ lam1 / lam2 ≤ 4 * ξ / ζ ∧
      0 < ω ∧ ω < min 2 ((4 * ξ * lam2 - ζ * lam1) / (ζ ^ 2 * lam1 ^ 2)) ∧
      max ξ (ζ - 2 + ω) ≤ γ ∧ γ < ssdmGammaBound ω lam1 lam2 ζ ξ ∧
      P.ssdmPhi1 ω γ ζ lam1 + P.ssdmPhi2 ω γ ξ lam2 < 1 ∧
      P.ssdmPhi1 ω γ 0 lam1 + P.ssdmPhi2 ω γ 0 lam2 <
        P.ssdmPhi1 ω γ ζ lam1 + P.ssdmPhi2 ω γ ξ lam2 ∧
      ssdmGammaBound ω lam1 lam2 ζ ξ < ssdmGammaBound ω lam1 lam2 0 0 ∧
      (P.ssdmPhi1 ω γ 0 lam1 +
          Real.sqrt (P.ssdmPhi1 ω γ 0 lam1 ^ 2 + 4 * P.ssdmPhi2 ω γ 0 lam2)) / 2 <
        P.ssdmRho ω γ ζ ξ lam1 lam2 := by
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
  have ⟨hμ1, hμ2⟩ := globalMu_eq_one_of_G_eq_B P rfl
    (fun i ↦ by fin_cases i; exact hT0.symm ▸ one_ne_zero)
  let ω : ℝ := 1; let γ : ℝ := 1 / 10; let lam1 : ℝ := 1
  let lam2 : ℝ := 1; let ζ : ℝ := 1 / 10; let ξ : ℝ := 1 / 20
  have hrev := rem1_comparison_reversed P hμ1 hμ2 (ω := ω) (γ := γ) (lam1 := lam1) (lam2 := lam2)
    (ζ := ζ) (ξ := ξ) (by norm_num [ω]) (by norm_num [ζ]) (by norm_num [lam2])
    (by norm_num [ξ, ζ, lam1, lam2]) (by norm_num [ω, lam1, lam2])
  have hphi_lt1 : P.ssdmPhi1 ω γ ζ lam1 + P.ssdmPhi2 ω γ ξ lam2 < 1 := by
    rw [SketchProblem.ssdmPhi1_def, SketchProblem.ssdmPhi2_def, hμ1, hμ2]
    norm_num [ω, γ, lam1, lam2, ζ, ξ]
  have hγ_lt : γ < ssdmGammaBound ω lam1 lam2 ζ ξ :=
    (rem1_phi_sum_lt_one_iff P hμ1 hμ2 (by norm_num [γ]) (by norm_num [ω]) le_rfl
      (by norm_num [ω, ζ, ξ, lam1, lam2])).mp hphi_lt1
  have hρ_lt : (P.ssdmPhi1 ω γ 0 lam1 +
        Real.sqrt (P.ssdmPhi1 ω γ 0 lam1 ^ 2 + 4 * P.ssdmPhi2 ω γ 0 lam2)) / 2 <
      P.ssdmRho ω γ ζ ξ lam1 lam2 := by
    have hφ10 : P.ssdmPhi1 ω γ 0 lam1 = 11 / 50 := by
      rw [SketchProblem.ssdmPhi1_def, hμ2]; norm_num [ω, γ, lam1]
    have hφ20 : P.ssdmPhi2 ω γ 0 lam2 = 11 / 50 := by
      rw [SketchProblem.ssdmPhi2_def, hμ1]; norm_num [ω, γ, lam2]
    have hφ1z : P.ssdmPhi1 ω γ ζ lam1 = 16 / 50 := by
      rw [SketchProblem.ssdmPhi1_def, hμ2]; norm_num [ω, γ, lam1, ζ]
    have hφ2z : P.ssdmPhi2 ω γ ξ lam2 = 17 / 100 := by
      rw [SketchProblem.ssdmPhi2_def, hμ1]; norm_num [ω, γ, lam2, ξ]
    rw [SketchProblem.ssdmRho_def]
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    rw [hφ10, hφ20, hφ1z, hφ2z]
    have hsqrt1 : Real.sqrt ((11 / 50 : ℝ) ^ 2 + 4 * (11 / 50)) < 482 / 500 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 482 / 500)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt2 : (442 / 500 : ℝ) < Real.sqrt ((16 / 50 : ℝ) ^ 2 + 4 * (17 / 100)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 442 / 500)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact ⟨P, ω, γ, lam1, lam2, ζ, ξ, rfl, hμ1, hμ2, rfl, rfl,
    by norm_num [ζ], by norm_num [ξ], by norm_num [ξ, ζ, lam1, lam2],
    by norm_num [ξ, ζ, lam1, lam2], by norm_num [ω], by norm_num [ω, ξ, ζ, lam1, lam2],
    by norm_num [ξ, ζ, ω, γ], hγ_lt, hphi_lt1, hrev.2.1, hrev.2.2, hρ_lt⟩

end ProjectionSpecialization

/-! ## Cesàro `O(1/k)` Function-Value Convergence of SSDM -/

section CesaroConvergence

/-- **Unconditional Cesàro averaged-objective bound for SSDM**:
For `0 < μ_1^+`, `0 < ω`, `0 ≤ γ < 1` satisfying the scale-invariant stability condition
`ω + γ (1 + μ_2 / μ_1^+) < 2`, a measurable variational-max sketching rule `rule`, and any
horizon `1 ≤ k`, the averaged expected objective along `ssdmTrajLaw` satisfies
`(1 / k) ∑_{m=0}^{k-1} E[f(x_{m+1})] ≤
  (μ_1^+ μ_2 (1 - γ)^2 ‖x_0 - x*‖_G^2 + 2 γ ω μ_2 f(x_0)) /
    (2 ω k (2 μ_1^+ - γ μ_1^+ - γ μ_2 - ω μ_1^+))`. -/
theorem ssdm_cesaro_avg_sum_bound {m n p q : ℕ} (P : SketchProblem m n p q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (hμ1 : 0 < P.globalMu1Pos)
    (rule : (Fin n → ℝ) → PMF (Fin q)) (hrule : Measurable fun x ↦ (rule x).toMeasure)
    (hvar : P.IsVariationalMaxRule rule) (x₀ : Fin n → ℝ)
    {ω γ : ℝ} (hω0 : 0 < ω) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hstab : ω + γ * (1 + P.globalMu2 / P.globalMu1Pos) < 2) {k : ℕ} (hk : 1 ≤ k) :
    let μ := P.ssdmTrajLaw ω γ x₀ rule hrule
    (k : ℝ)⁻¹ * ∑ l ∈ Finset.range k, ∫ z, P.ruleObj rule (z l).1 ∂μ ≤
      (P.globalMu1Pos * P.globalMu2 * (1 - γ) ^ 2 * matNormSq P.G (x₀ - xStar) +
          2 * γ * ω * P.globalMu2 * P.ruleObj rule x₀) /
        (2 * ω * (k : ℝ) *
          (2 * P.globalMu1Pos - γ * P.globalMu1Pos -
            γ * P.globalMu2 - ω * P.globalMu1Pos)) := by
  have ⟨hμ12, hμ2⟩ := globalMu1Pos_le_globalMu2_of_pos P hμ1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h2_sub : 0 < 2 * (1 - γ) - ω := by
    have : 1 ≤ P.globalMu2 / P.globalMu1Pos := (one_le_div hμ1).mpr hμ12; nlinarith
  set varpi : ℝ := 2 * ω * (2 - ω - γ * (1 + P.globalMu2 / P.globalMu1Pos)) /
      (P.globalMu2 * (1 - γ) ^ 2)
  have hstab_pos : 0 < 2 - ω - γ * (1 + P.globalMu2 / P.globalMu1Pos) := by linarith
  have hvarpi_pos : 0 < varpi := by dsimp only [varpi]; positivity
  set c_f : ℝ := 2 * ω * γ / (P.globalMu1Pos * (1 - γ) ^ 2)
  let χ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun s ↦
    matNormSq P.G (s.1 + (γ / (1 - γ)) • (s.1 - s.2) - xStar)
  have hχ_meas : Measurable χ :=
    (measurable_matNormSq_sub_const P.G xStar).comp
      (measurable_fst.add ((measurable_fst.sub measurable_snd).const_smul (γ / (1 - γ))))
  have hsym := P.G_posDef.isHermitian.isSymm
  have hpoint : ∀ (s : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin q),
      χ (P.ssdmStep ω γ i s.1 s.2, s.1) ≤
        χ s + c_f * P.sketchObj i s.2 - c_f * P.sketchObj i s.1 - varpi * P.sketchObj i s.1 := by
    intro s i
    set u : Fin n → ℝ := s.1 + (γ / (1 - γ)) • (s.1 - s.2) - xStar
    set stepVec : Fin n → ℝ := (ω * P.ssdStepsize i s.1 / (1 - γ)) • P.sketchGradG i s.1
    have hnext_eq : P.ssdmStep ω γ i s.1 s.2 +
        (γ / (1 - γ)) • (P.ssdmStep ω γ i s.1 s.2 - s.1) - xStar = u - stepVec := by
      rw [SketchProblem.ssdmStep_def]; dsimp only [u, stepVec]; ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [h1γ.ne']; ring
    have hχ_next : χ (P.ssdmStep ω γ i s.1 s.2, s.1) =
        χ s - 2 * matInner P.G u stepVec + matNormSq P.G stepVec := by
      dsimp only [χ]; rw [hnext_eq, matNormSq_sub hsym u stepVec]
    have hquad_le : matNormSq P.G stepVec ≤
        (2 * ω ^ 2 / (1 - γ) ^ 2) * P.ssdStepsize i s.1 * P.sketchObj i s.1 := by
      dsimp only [stepVec]; rw [matNormSq_smul]
      have hmul := mul_le_mul_of_nonneg_left (P.ssdStepsize_sq_mul_normSq_gradG_le i hxStar s.1)
        (div_nonneg (sq_nonneg ω) (sq_nonneg (1 - γ)))
      have halg1 : (ω * P.ssdStepsize i s.1 / (1 - γ)) ^ 2 *
            matNormSq P.G (P.sketchGradG i s.1) =
          (ω ^ 2 / (1 - γ) ^ 2) *
            ((P.ssdStepsize i s.1) ^ 2 * matNormSq P.G (P.sketchGradG i s.1)) := by
        field_simp [h1γ.ne']
      have halg2 : (ω ^ 2 / (1 - γ) ^ 2) * (2 * P.ssdStepsize i s.1 * P.sketchObj i s.1) =
          (2 * ω ^ 2 / (1 - γ) ^ 2) * P.ssdStepsize i s.1 * P.sketchObj i s.1 := by ring
      linarith
    have hinner_split : matInner P.G u stepVec =
        (ω / (1 - γ)) * (2 * P.ssdStepsize i s.1 * P.sketchObj i s.1) +
          (ω * γ / (1 - γ) ^ 2) *
            (P.ssdStepsize i s.1 * matInner P.G (P.sketchGradG i s.1) (s.1 - s.2)) := by
      have hu_eq : u = (s.1 - xStar) + (γ / (1 - γ)) • (s.1 - s.2) := by dsimp only [u]; abel
      dsimp only [stepVec]
      rw [hu_eq, matInner_def, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, add_dotProduct,
        smul_dotProduct, smul_eq_mul, ← matInner_def,
        P.matInner_sub_sol_sketchGradG i hxStar s.1,
        symm_dotProduct_mulVec_comm hsym (s.1 - s.2) (P.sketchGradG i s.1), ← matInner_def]
      field_simp [h1γ.ne']
    have hmain_mul := mul_le_mul_of_nonneg_left (P.ssdStepsize_mul_sketchObj_ge i hxStar s.1)
      (show 0 ≤ 2 * ω * (2 * (1 - γ) - ω) / (1 - γ) ^ 2 by positivity)
    have hm4_mul := mul_le_mul_of_nonneg_left (P.ssdStepsize_mul_inner_diff_ge hμ1 i s.1 s.2)
      (show 0 ≤ 2 * ω * γ / (1 - γ) ^ 2 by positivity)
    have halg_comb :
        (2 * ω ^ 2 / (1 - γ) ^ 2) * P.ssdStepsize i s.1 * P.sketchObj i s.1 -
          2 * ((ω / (1 - γ)) * (2 * P.ssdStepsize i s.1 * P.sketchObj i s.1)) =
        - ((2 * ω * (2 * (1 - γ) - ω) / (1 - γ) ^ 2) *
            (P.ssdStepsize i s.1 * P.sketchObj i s.1)) := by field_simp [h1γ.ne']; ring
    have halg_rhs :
        - ((2 * ω * (2 * (1 - γ) - ω) / (1 - γ) ^ 2) * (P.sketchObj i s.1 / P.globalMu2)) -
          (2 * ω * γ / (1 - γ) ^ 2) *
            (P.sketchObj i s.1 / P.globalMu2 - P.sketchObj i s.2 / P.globalMu1Pos) =
        c_f * P.sketchObj i s.2 - c_f * P.sketchObj i s.1 - varpi * P.sketchObj i s.1 := by
      dsimp only [c_f, varpi]; field_simp [h1γ.ne', hμ1.ne', hμ2.ne']; ring
    have halg_m4 :
        2 * ((ω * γ / (1 - γ) ^ 2) *
            (P.ssdStepsize i s.1 * matInner P.G (P.sketchGradG i s.1) (s.1 - s.2))) =
        (2 * ω * γ / (1 - γ) ^ 2) *
            (P.ssdStepsize i s.1 * matInner P.G (P.sketchGradG i s.1) (s.1 - s.2)) := by ring
    rw [hχ_next, hinner_split]; linarith
  set μ := P.ssdmTrajLaw ω γ x₀ rule hrule
  let y : ℕ → ℝ := fun l ↦ (∫ z, χ (z l) ∂μ) + c_f * (∫ z, P.ruleObj rule (z l).2 ∂μ)
  have hy_nn : ∀ l : ℕ, 0 ≤ y l := fun l ↦
    add_nonneg (integral_nonneg fun z ↦ matNormSq_nonneg_of_posSemidef P.G_posDef.posSemidef _)
      (mul_nonneg (by dsimp only [c_f]; positivity)
        (integral_nonneg fun z ↦ P.ruleObj_nonneg rule _))
  have hy_step : ∀ l : ℕ, y (l + 1) + varpi * (∫ z, P.ruleObj rule (z l).1 ∂μ) ≤ y l := fun l ↦ by
    have hshift_f := P.ssdmTrajLaw_integral_shift_snd ω γ x₀ rule hrule
      (P.measurable_ruleObj hrule) l
    have htower := P.integral_eval_succ_ssdmTrajLaw ω γ x₀ rule hrule l hχ_meas
    have hcond : ∀ z : ℕ → (Fin n → ℝ) × (Fin n → ℝ),
        ∑ i : Fin q, (rule (z l).1 i).toReal *
            χ (P.ssdmStep ω γ i (z l).1 (z l).2, (z l).1) ≤
          χ (z l) + c_f * P.ruleObj rule (z l).2 -
            c_f * P.ruleObj rule (z l).1 - varpi * P.ruleObj rule (z l).1 := fun z ↦ by
      have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
        mul_le_mul_of_nonneg_left (hpoint (z l) i) (ENNReal.toReal_nonneg (a := rule (z l).1 i))
      have hp1 : ∑ i : Fin q, (rule (z l).1 i).toReal = 1 := PMF.sum_toReal_eq_one _
      have hrhs : ∑ i : Fin q, (rule (z l).1 i).toReal *
            (χ (z l) + c_f * P.sketchObj i (z l).2 -
              c_f * P.sketchObj i (z l).1 - varpi * P.sketchObj i (z l).1) =
          χ (z l) + c_f * P.expectedObj (fun i ↦ (rule (z l).1 i).toReal) (z l).2 -
            c_f * P.ruleObj rule (z l).1 - varpi * P.ruleObj rule (z l).1 := by
        rw [SketchProblem.ruleObj_apply, SketchProblem.expectedObj_def,
          SketchProblem.expectedObj_def]
        simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hA : ∑ i : Fin q, (rule (z l).1 i).toReal * χ (z l) = χ (z l) := by
          rw [← Finset.sum_mul, hp1, one_mul]
        have hB : ∑ i : Fin q, (rule (z l).1 i).toReal * (c_f * P.sketchObj i (z l).2) =
            c_f * ∑ i : Fin q, (rule (z l).1 i).toReal * P.sketchObj i (z l).2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hC : ∑ i : Fin q, (rule (z l).1 i).toReal * (c_f * P.sketchObj i (z l).1) =
            c_f * ∑ i : Fin q, (rule (z l).1 i).toReal * P.sketchObj i (z l).1 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hD : ∑ i : Fin q, (rule (z l).1 i).toReal * (varpi * P.sketchObj i (z l).1) =
            varpi * ∑ i : Fin q, (rule (z l).1 i).toReal * P.sketchObj i (z l).1 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hA, hB, hC, hD]
      have hvar_mul := mul_le_mul_of_nonneg_left
        ((P.isVariationalMaxRule_iff rule).mp hvar (z l).1 (z l).2)
        (show 0 ≤ c_f by dsimp only [c_f]; positivity)
      linarith
    have hint_lhs := P.integrable_eval_ssdmTrajLaw ω γ x₀ rule hrule l
      (fun s ↦ ∑ i : Fin q, (rule s.1 i).toReal * χ (P.ssdmStep ω γ i s.1 s.2, s.1))
    have hint_χ := P.integrable_eval_ssdmTrajLaw ω γ x₀ rule hrule l χ
    have hint_f1 := P.integrable_eval_ssdmTrajLaw ω γ x₀ rule hrule l (fun s ↦ P.ruleObj rule s.1)
    have hint_f2 := P.integrable_eval_ssdmTrajLaw ω γ x₀ rule hrule l (fun s ↦ P.ruleObj rule s.2)
    have hint_rhs : Integrable (fun z ↦ χ (z l) + c_f * P.ruleObj rule (z l).2 -
        c_f * P.ruleObj rule (z l).1 - varpi * P.ruleObj rule (z l).1) μ :=
      ((hint_χ.add (hint_f2.const_mul c_f)).sub (hint_f1.const_mul c_f)).sub
        (hint_f1.const_mul varpi)
    have hint_le := integral_mono hint_lhs hint_rhs hcond
    have hrhs_int : ∫ z, (χ (z l) + c_f * P.ruleObj rule (z l).2 -
          c_f * P.ruleObj rule (z l).1 - varpi * P.ruleObj rule (z l).1) ∂μ =
        (∫ z, χ (z l) ∂μ) + c_f * (∫ z, P.ruleObj rule (z l).2 ∂μ) -
          c_f * (∫ z, P.ruleObj rule (z l).1 ∂μ) - varpi * (∫ z, P.ruleObj rule (z l).1 ∂μ) := by
      have h1 := integral_sub
        ((hint_χ.add (hint_f2.const_mul c_f)).sub (hint_f1.const_mul c_f)) (hint_f1.const_mul varpi)
      have h2 := integral_sub (hint_χ.add (hint_f2.const_mul c_f)) (hint_f1.const_mul c_f)
      have h3 := integral_add hint_χ (hint_f2.const_mul c_f)
      simp only [Pi.sub_apply, Pi.add_apply, integral_const_mul] at h1 h2 h3
      linarith
    have hy_next : y (l + 1) =
        (∫ z, χ (z (l + 1)) ∂μ) + c_f * (∫ z, P.ruleObj rule (z l).1 ∂μ) := by
      dsimp only [y]; rw [hshift_f]
    have hy_curr : y l = (∫ z, χ (z l) ∂μ) + c_f * (∫ z, P.ruleObj rule (z l).2 ∂μ) := rfl
    change _ ≤ _ at hint_le
    rw [← htower, hrhs_int] at hint_le
    linarith
  have htelesc : varpi * ∑ l ∈ Finset.range k, ∫ z, P.ruleObj rule (z l).1 ∂μ ≤ y 0 - y k := by
    have hsum := Finset.sum_le_sum (s := Finset.range k) fun l _ ↦ hy_step l
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have htele := Finset.sum_range_sub y k
    rw [Finset.sum_sub_distrib] at htele; linarith
  have hy0 : y 0 = matNormSq P.G (x₀ - xStar) + c_f * P.ruleObj rule x₀ := by
    dsimp only [y]
    rw [P.integral_zero_ssdmTrajLaw (ψ := χ),
      P.integral_zero_ssdmTrajLaw (ψ := fun s ↦ P.ruleObj rule s.2)]
    simp [χ]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsum_le : (k : ℝ)⁻¹ * ∑ l ∈ Finset.range k, ∫ z, P.ruleObj rule (z l).1 ∂μ ≤
      y 0 / (varpi * (k : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hvarpi_pos hk_pos)]
    have hcancel : (k : ℝ)⁻¹ * (∑ l ∈ Finset.range k, ∫ z, P.ruleObj rule (z l).1 ∂μ) *
        (varpi * (k : ℝ)) = varpi * ∑ l ∈ Finset.range k, ∫ z, P.ruleObj rule (z l).1 ∂μ := by
      field_simp [hk_pos.ne']
    linarith [hy_nn k]
  refine hsum_le.trans_eq ?_
  rw [hy0]; dsimp only [c_f, varpi]
  have hfac : 2 * P.globalMu1Pos - γ * P.globalMu1Pos - γ * P.globalMu2 - ω * P.globalMu1Pos =
      P.globalMu1Pos * (2 - ω - γ * (1 + P.globalMu2 / P.globalMu1Pos)) := by
    field_simp [hμ1.ne']; ring
  have hnum_eq : (matNormSq P.G (x₀ - xStar) +
        2 * ω * γ / (P.globalMu1Pos * (1 - γ) ^ 2) * P.ruleObj rule x₀) *
      (P.globalMu1Pos * P.globalMu2 * (1 - γ) ^ 2) =
      P.globalMu1Pos * P.globalMu2 * (1 - γ) ^ 2 * matNormSq P.G (x₀ - xStar) +
        2 * γ * ω * P.globalMu2 * P.ruleObj rule x₀ := by
    field_simp [hμ1.ne', h1γ.ne']
  have hden_eq : (2 * ω * (2 - ω - γ * (1 + P.globalMu2 / P.globalMu1Pos)) /
        (P.globalMu2 * (1 - γ) ^ 2) * (k : ℝ)) *
      (P.globalMu1Pos * P.globalMu2 * (1 - γ) ^ 2) =
      2 * ω * (k : ℝ) *
        (2 * P.globalMu1Pos - γ * P.globalMu1Pos - γ * P.globalMu2 - ω * P.globalMu1Pos) := by
    rw [hfac]; field_simp [hμ2.ne', h1γ.ne']
  have hmul_ne : P.globalMu1Pos * P.globalMu2 * (1 - γ) ^ 2 ≠ 0 := by positivity
  rw [← mul_div_mul_right _ _ hmul_ne, hnum_eq, hden_eq]

/-- **Cesàro `O(1/k)` function-value convergence for SSDM**:
Under the hypotheses of `ssdm_cesaro_avg_sum_bound` together with convexity of `P.ruleObj rule`,
Jensen's inequality yields
`E[f((1 / k) ∑_{l=1}^k x_l)] ≤
  (μ_1^+ μ_2 (1 - γ)^2 ‖x_0 - x*‖_G^2 + 2 γ ω μ_2 f(x_0)) /
    (2 ω k (2 μ_1^+ - γ μ_1^+ - γ μ_2 - ω μ_1^+))`. -/
theorem ssdm_cesaro_convergence {m n p q : ℕ} (P : SketchProblem m n p q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (hμ1 : 0 < P.globalMu1Pos)
    (rule : (Fin n → ℝ) → PMF (Fin q)) (hrule : Measurable fun x ↦ (rule x).toMeasure)
    (hvar : P.IsVariationalMaxRule rule)
    (hconv : ConvexOn ℝ Set.univ (P.ruleObj rule)) (x₀ : Fin n → ℝ)
    {ω γ : ℝ} (hω0 : 0 < ω) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hstab : ω + γ * (1 + P.globalMu2 / P.globalMu1Pos) < 2) {k : ℕ} (hk : 1 ≤ k) :
    let μ := P.ssdmTrajLaw ω γ x₀ rule hrule
    ∫ z, P.ruleObj rule (ssdmCesaroAvg z k) ∂μ ≤
      (P.globalMu1Pos * P.globalMu2 * (1 - γ) ^ 2 * matNormSq P.G (x₀ - xStar) +
          2 * γ * ω * P.globalMu2 * P.ruleObj rule x₀) /
        (2 * ω * (k : ℝ) *
          (2 * P.globalMu1Pos - γ * P.globalMu1Pos - γ * P.globalMu2 - ω * P.globalMu1Pos)) := by
  set μ := P.ssdmTrajLaw ω γ x₀ rule hrule
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hjensen : ∀ z : ℕ → (Fin n → ℝ) × (Fin n → ℝ),
      P.ruleObj rule (ssdmCesaroAvg z k) ≤
        (k : ℝ)⁻¹ * ∑ l ∈ Finset.range k, P.ruleObj rule (z l).1 := fun z ↦ by
    have havg_eq : ssdmCesaroAvg z k = ∑ l ∈ Finset.range k, (k : ℝ)⁻¹ • (z l).1 := by
      rw [ssdmCesaroAvg_apply, Finset.smul_sum]
    have hw_sum : ∑ _l ∈ Finset.range k, (k : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
    rw [havg_eq]
    simpa only [smul_eq_mul, ← Finset.mul_sum] using
      hconv.map_sum_le (t := Finset.range k) (w := fun _ ↦ (k : ℝ)⁻¹)
        (p := fun l ↦ (z l).1) (fun _ _ ↦ inv_nonneg.mpr hk_pos.le) hw_sum (fun _ _ ↦ trivial)
  have hint_lhs : Integrable (fun z ↦ P.ruleObj rule (ssdmCesaroAvg z k)) μ := by
    let F : (Π _i : Finset.Iic k, (Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun pref ↦
      P.ruleObj rule ((k : ℝ)⁻¹ • ∑ l : Fin k,
        (pref ⟨l.1, Finset.mem_Iic.mpr (le_of_lt l.2)⟩).1)
    have heq : (fun z : ℕ → (Fin n → ℝ) × (Fin n → ℝ) ↦ P.ruleObj rule (ssdmCesaroAvg z k)) =
        fun z ↦ F (Preorder.frestrictLe (π := fun _ ↦ (Fin n → ℝ) × (Fin n → ℝ)) k z) := by
      ext z; dsimp only [F]
      rw [ssdmCesaroAvg_apply, ← Fin.sum_univ_eq_sum_range (fun l ↦ (z l).1) k]; rfl
    rw [heq, show μ = _ from P.ssdmTrajLaw_def ω γ x₀ rule hrule]
    exact integrable_frestrictLe_trajLaw_dirac (E := ℝ) (x₀, x₀) _ _ _ _ k F
  have hint_each : ∀ l ∈ Finset.range k, Integrable (fun z ↦ P.ruleObj rule (z l).1) μ :=
    fun l _ ↦ P.integrable_eval_ssdmTrajLaw ω γ x₀ rule hrule l (fun s ↦ P.ruleObj rule s.1)
  have hint_rhs : Integrable (fun z ↦ (k : ℝ)⁻¹ * ∑ l ∈ Finset.range k, P.ruleObj rule (z l).1) μ :=
    (integrable_finsetSum (Finset.range k) hint_each).const_mul (k : ℝ)⁻¹
  have hint_le : ∫ z, P.ruleObj rule (ssdmCesaroAvg z k) ∂μ ≤
      (k : ℝ)⁻¹ * ∑ l ∈ Finset.range k, ∫ z, P.ruleObj rule (z l).1 ∂μ := by
    calc ∫ z, P.ruleObj rule (ssdmCesaroAvg z k) ∂μ
        ≤ ∫ z, (k : ℝ)⁻¹ * ∑ l ∈ Finset.range k, P.ruleObj rule (z l).1 ∂μ :=
          integral_mono hint_lhs hint_rhs hjensen
      _ = (k : ℝ)⁻¹ * ∫ z, ∑ l ∈ Finset.range k, P.ruleObj rule (z l).1 ∂μ :=
          integral_const_mul _ _
      _ = (k : ℝ)⁻¹ * ∑ l ∈ Finset.range k, ∫ z, P.ruleObj rule (z l).1 ∂μ := by
          rw [integral_finsetSum (Finset.range k) hint_each]
  exact hint_le.trans
    (ssdm_cesaro_avg_sum_bound P hxStar hμ1 rule hrule hvar x₀ hω0 hγ0 hγ1 hstab hk)

/-- Specialization of `ssdm_cesaro_convergence` to any state-independent sketching rule
`fun _ ↦ prob`. -/
theorem ssdm_cesaro_convergence_constRule {m n p q : ℕ} (P : SketchProblem m n p q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (hμ1 : 0 < P.globalMu1Pos)
    (prob : PMF (Fin q)) (x₀ : Fin n → ℝ)
    {ω γ : ℝ} (hω0 : 0 < ω) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hstab : ω + γ * (1 + P.globalMu2 / P.globalMu1Pos) < 2) {k : ℕ} (hk : 1 ≤ k) :
    let μ := P.ssdmTrajLaw ω γ x₀ (fun _ ↦ prob) measurable_const
    ∫ z, P.ruleObj (fun _ ↦ prob) (ssdmCesaroAvg z k) ∂μ ≤
      (P.globalMu1Pos * P.globalMu2 * (1 - γ) ^ 2 * matNormSq P.G (x₀ - xStar) +
          2 * γ * ω * P.globalMu2 * P.ruleObj (fun _ ↦ prob) x₀) /
        (2 * ω * (k : ℝ) *
          (2 * P.globalMu1Pos - γ * P.globalMu1Pos - γ * P.globalMu2 - ω * P.globalMu1Pos)) :=
  ssdm_cesaro_convergence P hxStar hμ1 (fun _ ↦ prob) measurable_const
    (P.isVariationalMaxRule_const prob) (P.convexOn_ruleObj_const prob) x₀ hω0 hγ0 hγ1 hstab hk

/-- In the projection case `G = B` (`μ_1^+ = μ_2 = 1`), the repaired Cesàro bound coincides
identically with `((1 - γ)^2 ‖x₀ - x*‖_G^2 + 2 γ ω f(x₀)) / (2 ω k (2 - 2 γ - ω))`. -/
theorem ssdm_cesaro_convergence_of_G_eq_B {m n p q : ℕ} [NeZero q] (P : SketchProblem m n p q)
    (hGB : P.G = P.B) (hTne : ∀ i : Fin q, P.sketchT i ≠ 0)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b)
    (rule : (Fin n → ℝ) → PMF (Fin q)) (hrule : Measurable fun x ↦ (rule x).toMeasure)
    (hvar : P.IsVariationalMaxRule rule)
    (hconv : ConvexOn ℝ Set.univ (P.ruleObj rule)) (x₀ : Fin n → ℝ)
    {ω γ : ℝ} (hω0 : 0 < ω) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hstab : ω + 2 * γ < 2)
    {k : ℕ} (hk : 1 ≤ k) :
    let μ := P.ssdmTrajLaw ω γ x₀ rule hrule
    ∫ z, P.ruleObj rule (ssdmCesaroAvg z k) ∂μ ≤
      ((1 - γ) ^ 2 * matNormSq P.G (x₀ - xStar) + 2 * γ * ω * P.ruleObj rule x₀) /
        (2 * ω * (k : ℝ) * (2 - 2 * γ - ω)) := by
  have ⟨hμ1, hμ2⟩ := globalMu_eq_one_of_G_eq_B P hGB hTne
  have hbound := ssdm_cesaro_convergence P hxStar (by rw [hμ1]; exact zero_lt_one) rule hrule
    hvar hconv x₀ hω0 hγ0 hγ1 (by rw [hμ1, hμ2]; linarith) hk
  refine hbound.trans_eq ?_; rw [hμ1, hμ2]; ring

/-- **Counterexample to the dimensionally inhomogeneous Cesàro denominator**:
For `A = I_1, b = 0, t = 0, G = I_1, B = 4 I_1, S_0 = I_1` (`μ_1^+ = μ_2 = 4`), `γ = 0`,
`ω = 3 / 2`, `k = 1`, and `x₀ = ![1]`, all literal conditions (`0 < ω < 2`, `0 ≤ γ < 1`,
`ω / μ_2 + γ (1 + μ_2 / μ_1^+) < 2`) hold, yet `E[f(\bar{x}_1)] = f(x₀) = 2 > 8 / 39`, refuting
the unscaled denominator `2 ω k (2 μ_1^+ μ_2 - γ μ_1^+ μ_2 - γ μ_2^2 - ω μ_1^+)`. -/
theorem th_cesaro_counterexample :
    ∃ (P : SketchProblem 1 1 1 1) (prob : PMF (Fin 1)) (x₀ : Fin 1 → ℝ) (ω γ : ℝ) (k : ℕ),
      P.Exactness ∧ P.globalMu1Pos = 4 ∧ P.globalMu2 = 4 ∧
      0 < ω ∧ ω < 2 ∧ 0 ≤ γ ∧ γ < 1 ∧ 1 ≤ k ∧
      ω / P.globalMu2 + γ * (1 + P.globalMu2 / P.globalMu1Pos) < 2 ∧
      (P.globalMu1Pos * P.globalMu2 * (1 - γ) ^ 2 * matNormSq P.G (x₀ - P.optSol) +
          2 * γ * ω * P.globalMu2 * P.ruleObj (fun _ ↦ prob) x₀) /
        (2 * ω * (k : ℝ) *
          (2 * P.globalMu1Pos * P.globalMu2 - γ * P.globalMu1Pos * P.globalMu2 -
            γ * P.globalMu2 ^ 2 - ω * P.globalMu1Pos)) <
        ∫ z, P.ruleObj (fun _ ↦ prob) (ssdmCesaroAvg z k)
          ∂(P.ssdmTrajLaw ω γ x₀ (fun _ ↦ prob) measurable_const) := by
  classical
  have hrows : ∀ r : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ).row r ≠ 0 := fun r h ↦ by
    have := congrFun h r; simp [Matrix.row_apply] at this
  let B : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hB_pd : B.PosDef := by
    rw [show B = diagonal ![4] by ext i j; fin_cases i; fin_cases j; simp [B]]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i; norm_num
  let P : SketchProblem 1 1 1 1 :=
    { A := 1, b := 0, t := 0, G := 1, B := B, S := fun _ ↦ 1,
      G_posDef := Matrix.PosDef.one, B_posDef := hB_pd,
      consistent := ⟨0, by simp⟩, no_zero_rows := hrows }
  have hBinv_inv : (B⁻¹)⁻¹ = B :=
    Matrix.nonsing_inv_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp hB_pd.isUnit)
  have hH0 : P.sketchProjH 0 = B := by
    rw [SketchProblem.sketchProjH_def]
    simp only [P, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, symmPinv_def,
      covariancePseudoInverse_of_posDef hB_pd.inv, hBinv_inv]
  have hinv1 : matrixInvHalf (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    rw [matrixInvHalf_def, CFC.sqrt_one, inv_one]
  have hT0 : P.sketchT 0 = B := by
    rw [SketchProblem.sketchT_def, SketchProblem.sketchZ_def, hH0]; simp [P, hinv1]
  have hEx : P.Exactness :=
    Or.inl (by rw [SketchProblem.sumH_def, Fin.sum_univ_one, hH0]; exact hB_pd)
  have hquad_B : ∀ v : Fin 1 → ℝ, v ⬝ᵥ (B *ᵥ v) = 4 * (v ⬝ᵥ v) := fun v ↦ by
    simp [B, dotProduct, mulVec]; ring
  have heig_B : ∀ i : Fin 1, hB_pd.isHermitian.eigenvalues i = 4 := fun i ↦ by
    let xi := hB_pd.isHermitian.eigenvectorBasis i
    have hv_norm : xi.ofLp ⬝ᵥ xi.ofLp = 1 := by
      have hsq1 : ‖xi‖ ^ 2 = 1 := by
        rw [hB_pd.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one i, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq] at hsq1; simpa [dotProduct, sq] using hsq1
    have hv_quad : xi.ofLp ⬝ᵥ (B *ᵥ xi.ofLp) = hB_pd.isHermitian.eigenvalues i := by
      rw [hB_pd.isHermitian.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
    linarith [hquad_B xi.ofLp]
  have hminB : minEigenvalueReal B = 4 := by
    rw [minEigenvalueReal_def, dite_eq_left hB_pd.isHermitian, dite_eq_left ⟨(0 : Fin 1)⟩]
    dsimp only
    let _ : Nonempty (Fin 1) := ⟨(0 : Fin 1)⟩
    rcases (@Matrix.IsHermitian.isLeast_range_eigenvalues_minEigenvalue _ _ _ _
      (fun a b ↦ Classical.propDecidable (a = b)) ⟨(0 : Fin 1)⟩ _ hB_pd.isHermitian).1 with
      ⟨i, hi⟩
    have hval : hB_pd.isHermitian.eigenvalues i = 4 := heig_B i
    exact hi.symm.trans hval
  have hmaxB : maxEigenvalueReal B = 4 := by
    rw [maxEigenvalueReal_def, dite_eq_left hB_pd.isHermitian, dite_eq_left ⟨(0 : Fin 1)⟩]
    dsimp only
    let _ : Nonempty (Fin 1) := ⟨(0 : Fin 1)⟩
    rcases (@Matrix.IsHermitian.isGreatest_range_eigenvalues_maxEigenvalue _ _ _ _
      (fun a b ↦ Classical.propDecidable (a = b)) ⟨(0 : Fin 1)⟩ _ hB_pd.isHermitian).1 with
      ⟨i, hi⟩
    have hval : hB_pd.isHermitian.eigenvalues i = 4 := heig_B i
    exact hi.symm.trans hval
  obtain ⟨hμ1, hμ2⟩ := P.globalMu_eq_const_of_forall (c := 4)
    (fun i ↦ by
      rw [Fin.eq_zero i, SketchProblem.mu1PosOf_def, hT0,
        minPosEigenvalue_eq_minEigenvalue_of_posDef hB_pd, hminB])
    (fun i ↦ by rw [Fin.eq_zero i, SketchProblem.mu2Of_def, hT0, hmaxB])
  have hopt : P.optSol = 0 := (P.eq_optSol_iff.mpr ⟨by simp [P], by simp [P]⟩).symm
  let prob : PMF (Fin 1) := PMF.pure 0; let x₀ : Fin 1 → ℝ := ![1]
  refine ⟨P, prob, x₀, 3 / 2, 0, 1, hEx, hμ1, hμ2, by norm_num, by norm_num, le_rfl, by norm_num,
    le_rfl, by rw [hμ1, hμ2]; norm_num, ?_⟩
  simp only [ssdmCesaroAvg_one]
  rw [P.integral_zero_ssdmTrajLaw (ψ := fun s ↦ P.ruleObj (fun _ ↦ prob) s.1), hμ1, hμ2, hopt]
  have hf0 : P.ruleObj (fun _ ↦ prob) x₀ = 2 := by
    rw [SketchProblem.ruleObj_apply, SketchProblem.expectedObj_def, Fin.sum_univ_one]
    simp [prob, SketchProblem.sketchObj_def, hH0, P, B, x₀, matNormSq_def, dotProduct, mulVec]
    norm_num
  have hn0 : matNormSq P.G (x₀ - 0) = 1 := by simp [P, x₀, matNormSq_one, dotProduct]
  rw [hf0, hn0]; norm_num

end CesaroConvergence

end Papers.arxiv_2012_13087
