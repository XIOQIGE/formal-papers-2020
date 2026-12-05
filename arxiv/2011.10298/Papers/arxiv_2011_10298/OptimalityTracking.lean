module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Gargiani, Andrea Zanelli, Quoc
   Tran-Dinh, Moritz Diehl, Frank Hutter, "Convergence Analysis of Homotopy-SGD for non-convex
   optimization", arXiv:2011.10298 (v1), https://arxiv.org/abs/2011.10298. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10298.HomotopyTracking

/-!
# Theorem 3.10: Optimality Tracking of Homotopy-SGD

Formalization of Theorem 3.10 / Theorem G.1 from Section 3.3 and Appendix G of *Convergence
Analysis of Homotopy-SGD for
non-convex optimization* (`arXiv:2011.10298v1`, `iclr2021_conference.tex`), deriving step
bounded variance and objective integrability directly from Assumption 3.5
(`HasBoundedGradVariance`), noise independence (`IndepFun` / `iIndepFun`), and
$L$-smoothness (`HasParamLipschitzGrad`):

- `trackingEps₁` (`trackingEps₁_def`, `trackingEps₁_nonneg_iff`) and `trackingEps₂`
  (`trackingEps₂_def`, `trackingEps₂_nonneg_iff_ceil_logb_le`): homotopy step thresholds
  whose nonnegativity corresponds to $r \le B$ and $k \ge \lceil \log_\rho(1 -
  \frac{\sigma^2}{2\mu r}) \rceil$, together with `min_trackingEps_nonneg_of_logb`.
- `norm_homotopyScalarSeq_succ_sub`: increment identity $\|\lambda_{i+1} - \lambda_i\| =
  h(i + 1)$ along a valid Algorithm 1 schedule `IsHomotopySchedule n h`.
- `hsgd_optimality_tracking_step`, `hsgd_optimality_tracking_step_of_eps`,
  `hsgd_optimality_tracking`, `hsgd_optimality_tracking_of_eps`, and
  `hsgd_optimality_tracking_schedule` (with `*_of_step` helpers): inductive $r$-optimality
  tracking $\phi_{w_0}(\lambda_0) \le r \implies \forall i \le n, \phi_{w_i}(\lambda_i) \le
  r$ up to $\lambda_n = 1$.

## Main declarations

- `Papers.arxiv_2011_10298.trackingEps₁`,
  `Papers.arxiv_2011_10298.trackingEps₁_nonneg_iff`,
  `Papers.arxiv_2011_10298.trackingEps₂`,
  `Papers.arxiv_2011_10298.trackingEps₂_nonneg_iff_ceil_logb_le`,
  `Papers.arxiv_2011_10298.min_trackingEps_nonneg_of_logb`,
  `Papers.arxiv_2011_10298.norm_homotopyScalarSeq_succ_sub`.
- `Papers.arxiv_2011_10298.hsgd_optimality_tracking_step`,
  `Papers.arxiv_2011_10298.hsgd_optimality_tracking_step_of_eps`,
  `Papers.arxiv_2011_10298.hsgd_optimality_tracking`,
  `Papers.arxiv_2011_10298.hsgd_optimality_tracking_of_eps`,
  `Papers.arxiv_2011_10298.hsgd_optimality_tracking_schedule`.

## Source correspondence

- `\label{theorem_1}`, `\label{eq:ineq_4}`
  (`iclr2021_conference.tex:328-339, 724-769`): `trackingEps₁`, `trackingEps₂`,
  `min_trackingEps_nonneg_of_logb`, `hsgd_optimality_tracking_step`,
  `hsgd_optimality_tracking_step_of_eps`, `hsgd_optimality_tracking`,
  `hsgd_optimality_tracking_of_eps`, `hsgd_optimality_tracking_schedule`.

## Formalization Notes

None in this module. (Routine formalization hypotheses — $\alpha\mu \le 1$ when Assumption 3.6
is asserted only along iterates, and $k \ge 1$ at the deterministic boundary $\rho = 0$ via the
general contraction form — are stated explicitly in the theorem signatures.) -/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace Papers.arxiv_2011_10298

section Theorem310

/-- Threshold $\epsilon_1 \coloneqq \frac{1}{\delta + \gamma}(B - r)$ from Theorem 3.10. -/
def trackingEps₁ (B r δ γ : ℝ) : ℝ :=
  (B - r) / (δ + γ)

/-- Defining formula for `trackingEps₁`. -/
theorem trackingEps₁_def (B r δ γ : ℝ) :
    trackingEps₁ B r δ γ = (B - r) / (δ + γ) := rfl

/-- For $\delta + \gamma > 0$, `0 ≤ trackingEps₁ B r δ γ` holds iff $r \le B$. -/
theorem trackingEps₁_nonneg_iff {B r δ γ : ℝ} (hdg : 0 < δ + γ) :
    0 ≤ trackingEps₁ B r δ γ ↔ r ≤ B := by
  rw [trackingEps₁_def, le_div_iff₀ hdg, zero_mul, sub_nonneg]

/-- Threshold $\epsilon_2 \coloneqq \frac{(1 - \rho^k) r - \sigma^2 / (2\mu)}
{\rho^k (\delta + \gamma)}$ from Theorem 3.10. -/
def trackingEps₂ (ρ : ℝ) (k : ℕ) (r σSq μ δ γ : ℝ) : ℝ :=
  ((1 - ρ ^ k) * r - σSq / (2 * μ)) / (ρ ^ k * (δ + γ))

/-- Defining formula for `trackingEps₂`. -/
theorem trackingEps₂_def (ρ : ℝ) (k : ℕ) (r σSq μ δ γ : ℝ) :
    trackingEps₂ ρ k r σSq μ δ γ =
      ((1 - ρ ^ k) * r - σSq / (2 * μ)) / (ρ ^ k * (δ + γ)) := rfl

/-- For $0 < \rho < 1$, $\sigma^2 \ge 0$, $\mu > 0$, $\frac{\sigma^2}{2\mu} < r$, and
$\delta + \gamma > 0$, `0 ≤ trackingEps₂ ρ k r σSq μ δ γ` holds iff
$k \ge \lceil \log_\rho(1 - \frac{\sigma^2}{2\mu r}) \rceil$. -/
theorem trackingEps₂_nonneg_iff_ceil_logb_le {ρ r σSq μ δ γ : ℝ} {k : ℕ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hr_low : σSq / (2 * μ) < r) (hdg : 0 < δ + γ) :
    0 ≤ trackingEps₂ ρ k r σSq μ δ γ ↔
      Nat.ceil (Real.logb ρ (1 - σSq / (2 * μ * r))) ≤ k := by
  have hr_pos : 0 < r := (div_nonneg hσ (mul_pos two_pos hμ).le).trans_lt hr_low
  have hden_pos : 0 < ρ ^ k * (δ + γ) := mul_pos (pow_pos hρ₀ k) hdg
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ₀ hρ₁
  have harg_pos : 0 < 1 - σSq / (2 * μ * r) := by
    have h1 : σSq / (2 * μ * r) < 1 := by
      rw [div_lt_one (mul_pos (mul_pos two_pos hμ) hr_pos)]
      have h2 : σSq / (2 * μ) * (2 * μ) = σSq := div_mul_cancel₀ _ (mul_pos two_pos hμ).ne'
      nlinarith [mul_pos two_pos hμ]
    linarith
  have hiff_pow :
      0 ≤ (1 - ρ ^ k) * r - σSq / (2 * μ) ↔ ρ ^ k ≤ 1 - σSq / (2 * μ * r) := by
    have hid : (1 - ρ ^ k) * r - σSq / (2 * μ) =
        r * ((1 - σSq / (2 * μ * r)) - ρ ^ k) := by
      field_simp [hμ.ne', hr_pos.ne']; ring
    rw [hid, mul_nonneg_iff_of_pos_left hr_pos, sub_nonneg]
  rw [trackingEps₂_def, le_div_iff₀ hden_pos, zero_mul, hiff_pow]
  constructor
  · intro hpow
    have hlog : Real.log (ρ ^ k) ≤ Real.log (1 - σSq / (2 * μ * r)) :=
      Real.log_le_log (pow_pos hρ₀ k) hpow
    rw [Real.log_pow] at hlog
    exact Nat.ceil_le.mpr ((div_le_iff_of_neg hlogρ_neg).mpr hlog)
  · intro hk
    have hceil_le : Real.logb ρ (1 - σSq / (2 * μ * r)) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk)
    have hlog_mul : (k : ℝ) * Real.log ρ ≤ Real.log (1 - σSq / (2 * μ * r)) := by
      have h1 := mul_le_mul_of_nonpos_right hceil_le hlogρ_neg.le
      have hlogb : Real.logb ρ (1 - σSq / (2 * μ * r)) * Real.log ρ =
          Real.log (1 - σSq / (2 * μ * r)) := by
        rw [Real.logb, div_mul_cancel₀ _ hlogρ_neg.ne]
      linarith
    calc ρ ^ k = Real.exp ((k : ℝ) * Real.log ρ) := by
          rw [← Real.rpow_natCast ρ k, Real.rpow_def_of_pos hρ₀]
          ring_nf
      _ ≤ Real.exp (Real.log (1 - σSq / (2 * μ * r))) := Real.exp_le_exp.mpr hlog_mul
      _ = 1 - σSq / (2 * μ * r) := Real.exp_log harg_pos

/-- Nonnegativity of the combined step-size threshold $\min(\epsilon_1, \epsilon_2)$ under
Theorem 3.10's hypotheses $\frac{\sigma^2}{2\mu} < r \le B$, $0 < \rho < 1$, and
$k \ge \lceil \log_\rho(1 - \frac{\sigma^2}{2\mu r}) \rceil$. -/
theorem min_trackingEps_nonneg_of_logb {ρ B r σSq μ δ γ : ℝ} {k : ℕ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hr_low : σSq / (2 * μ) < r) (hrB : r ≤ B) (hdg : 0 < δ + γ)
    (hk : Nat.ceil (Real.logb ρ (1 - σSq / (2 * μ * r))) ≤ k) :
    0 ≤ min (trackingEps₁ B r δ γ) (trackingEps₂ ρ k r σSq μ δ γ) :=
  le_min ((trackingEps₁_nonneg_iff hdg).mpr hrB)
    ((trackingEps₂_nonneg_iff_ceil_logb_le hρ₀ hρ₁ hσ hμ hr_low hdg).mpr hk)

/-- Norm increment identity along a scalar homotopy schedule (`IsHomotopySchedule n h`):
for $i < n$, $\|\lambda_{i+1} - \lambda_i\| = h(i + 1)$. -/
theorem norm_homotopyScalarSeq_succ_sub {n : ℕ} {h : ℕ → ℝ} (hsched : IsHomotopySchedule n h)
    {i : ℕ} (hi : i < n) :
    ‖homotopyScalarSeq h (i + 1) - homotopyScalarSeq h i‖ = h (i + 1) := by
  have hmem : i + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hi⟩
  have hpos : 0 < h (i + 1) := (hsched.1 (i + 1) hmem).1
  have hIcc : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : i + 1 ∉ Finset.Icc 1 i := by simp
  have hdiff : homotopyScalarSeq h (i + 1) - homotopyScalarSeq h i =
      scalarParam (h (i + 1)) - scalarParam 0 := by
    ext j
    simp only [PiLp.sub_apply, homotopyScalarSeq_apply, scalarParam_apply, sub_zero, hIcc,
      Finset.sum_insert hnot]
    ring
  rw [hdiff, norm_scalarParam_sub, sub_zero, abs_of_pos hpos]

section StepForm

variable {Ω E Ξ : Type*} {m : MeasurableSpace Ω} {z : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem 3.10 / Theorem G.1 (step-variance form, One-Stage Tracking, Contraction Form)**:
for $0 \le \rho = 1 - \alpha \mu < 1$, $\epsilon \le \epsilon_1$,
$\rho^k(\delta + \gamma)\epsilon \le (1 - \rho^k)r - \frac{\sigma^2}{2\mu}$,
and $\|\lambda_{i+1} - \lambda_i\| \le \epsilon$,
$\phi_{w_i}(\lambda_i) \le r \implies \phi_{w_{i+1}}(\lambda_{i+1}) \le r$. -/
theorem hsgd_optimality_tracking_step_of_step {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α δ γ r ε : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k i : ℕ}
    (hlam_i : lam i ∈ EuclideanSpace.unitCube z)
    (hlam_next : lam (i + 1) ∈ EuclideanSpace.unitCube z)
    (hreg₁ : IsParamLipschitz f δ) (hreg₂ : IsOptValLipschitz fStar γ)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ : α * μ ≤ 1)
    (hε_eps₁ : ε ≤ trackingEps₁ B r δ γ)
    (hε_contr : (1 - α * μ) ^ k * (δ + γ) * ε ≤ (1 - (1 - α * μ) ^ k) * r - σSq / (2 * μ))
    (hdist : ‖lam (i + 1) - lam i‖ ≤ ε)
    (hint_i : Integrable (fun ω ↦ f (hsgdIter g α k lam w₀ ξ i ω) (lam i)) P)
    (hint_next : Integrable (fun ω ↦ f (hsgdIter g α k lam w₀ ξ i ω) (lam (i + 1))) P)
    (hbv : ∀ s < k, HasStepBoundedVariance P f gradF g α (lam (i + 1))
      (hsgdInnerIter g α k lam w₀ ξ i s) (ξ i s) σSq)
    (hpl : ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap_i : expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤ r) :
    expectedGap P f fStar (hsgdIter g α k lam w₀ ξ (i + 1)) (lam (i + 1)) ≤ r := by
  have hdg : 0 < δ + γ := add_pos hreg₁.1 hreg₂.1
  have hdg_eps : (δ + γ) * ε ≤ B - r := by
    rw [trackingEps₁_def, le_div_iff₀ hdg] at hε_eps₁
    linarith
  have hgap_shift_B :
      expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤ B - (δ + γ) * ε := by
    linarith
  have hgap_next_B :
      expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam (i + 1)) ≤ B :=
    hsgd_sublevel_shift hreg₁ hreg₂ hlam_i hlam_next hdist hint_i hint_next hgap_shift_B
  have hconv :=
    hsgd_inner_linear_convergence_of_step hlam_next hsmooth hσ hμ hα₀ hαL hαμ hbv hpl hgap_next_B
  simp only [hsgdInnerIter_at_k] at hconv
  have hshift := expectedGap_shift_le hreg₁ hreg₂ hlam_i hlam_next hint_i hint_next
  have hshift_eps :
      expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam (i + 1)) ≤
        expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) + (δ + γ) * ε := by
    have hmul : (δ + γ) * ‖lam (i + 1) - lam i‖ ≤ (δ + γ) * ε :=
      mul_le_mul_of_nonneg_left hdist hdg.le
    linarith
  have hrho_nn : 0 ≤ (1 - α * μ) ^ k := pow_nonneg (sub_nonneg.mpr hαμ) k
  have hmul_gap :
      (1 - α * μ) ^ k * expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam (i + 1)) ≤
        (1 - α * μ) ^ k * (r + (δ + γ) * ε) :=
    mul_le_mul_of_nonneg_left (by linarith) hrho_nn
  linarith

/-- **Theorem 3.10 / Theorem G.1 (step-variance form, One-Stage Threshold Form)**:
for $0 < \rho = 1 - \alpha \mu$, $\epsilon \le \min(\epsilon_1, \epsilon_2)$, and
$\|\lambda_{i+1} - \lambda_i\| \le \epsilon$,
$\phi_{w_i}(\lambda_i) \le r \implies \phi_{w_{i+1}}(\lambda_{i+1}) \le r$. -/
theorem hsgd_optimality_tracking_step_of_eps_of_step {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α δ γ r ε : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k i : ℕ}
    (hlam_i : lam i ∈ EuclideanSpace.unitCube z)
    (hlam_next : lam (i + 1) ∈ EuclideanSpace.unitCube z)
    (hreg₁ : IsParamLipschitz f δ) (hreg₂ : IsOptValLipschitz fStar γ)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ_lt : α * μ < 1)
    (hε_eps₁ : ε ≤ trackingEps₁ B r δ γ)
    (hε_eps₂ : ε ≤ trackingEps₂ (1 - α * μ) k r σSq μ δ γ)
    (hdist : ‖lam (i + 1) - lam i‖ ≤ ε)
    (hint_i : Integrable (fun ω ↦ f (hsgdIter g α k lam w₀ ξ i ω) (lam i)) P)
    (hint_next : Integrable (fun ω ↦ f (hsgdIter g α k lam w₀ ξ i ω) (lam (i + 1))) P)
    (hbv : ∀ s < k, HasStepBoundedVariance P f gradF g α (lam (i + 1))
      (hsgdInnerIter g α k lam w₀ ξ i s) (ξ i s) σSq)
    (hpl : ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap_i : expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤ r) :
    expectedGap P f fStar (hsgdIter g α k lam w₀ ξ (i + 1)) (lam (i + 1)) ≤ r := by
  have hdg : 0 < δ + γ := add_pos hreg₁.1 hreg₂.1
  have hρ₀ : 0 < 1 - α * μ := sub_pos.mpr hαμ_lt
  have hden_pos : 0 < (1 - α * μ) ^ k * (δ + γ) := mul_pos (pow_pos hρ₀ k) hdg
  have hε_contr :
      (1 - α * μ) ^ k * (δ + γ) * ε ≤ (1 - (1 - α * μ) ^ k) * r - σSq / (2 * μ) := by
    rw [trackingEps₂_def, le_div_iff₀ hden_pos] at hε_eps₂
    linarith
  exact hsgd_optimality_tracking_step_of_step hlam_i hlam_next hreg₁ hreg₂ hsmooth hσ hμ hα₀ hαL
    hαμ_lt.le hε_eps₁ hε_contr hdist hint_i hint_next hbv hpl hgap_i

/-- **Theorem 3.10 (step-variance form, Multi-Stage Recursive Tracking across $n$ Stages)**:
if $\phi_{w_0}(\lambda_0) \le r$ and every stage $i < n$ satisfies the one-step tracking
conditions, then H-SGD preserves $\phi_{w_i}(\lambda_i) \le r$ across all $i \le n$. -/
theorem hsgd_optimality_tracking_of_step {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α δ γ r ε : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k n : ℕ}
    (hlam : ∀ i ≤ n, lam i ∈ EuclideanSpace.unitCube z)
    (hreg₁ : IsParamLipschitz f δ) (hreg₂ : IsOptValLipschitz fStar γ)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ : α * μ ≤ 1)
    (hε_eps₁ : ε ≤ trackingEps₁ B r δ γ)
    (hε_contr : (1 - α * μ) ^ k * (δ + γ) * ε ≤ (1 - (1 - α * μ) ^ k) * r - σSq / (2 * μ))
    (hdist : ∀ i < n, ‖lam (i + 1) - lam i‖ ≤ ε)
    (hint_diag : ∀ i ≤ n, Integrable (fun ω ↦ f (hsgdIter g α k lam w₀ ξ i ω) (lam i)) P)
    (hint_next : ∀ i < n, Integrable (fun ω ↦ f (hsgdIter g α k lam w₀ ξ i ω) (lam (i + 1))) P)
    (hbv : ∀ i < n, ∀ s < k, HasStepBoundedVariance P f gradF g α (lam (i + 1))
      (hsgdInnerIter g α k lam w₀ ξ i s) (ξ i s) σSq)
    (hpl : ∀ i < n, ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap₀ : expectedGap P f fStar w₀ (lam 0) ≤ r) :
    ∀ i ≤ n, expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤ r := by
  intro i hi
  induction i with
  | zero => exact hgap₀
  | succ i ih =>
    have hi_lt : i < n := hi
    exact hsgd_optimality_tracking_step_of_step (hlam i hi_lt.le) (hlam (i + 1) hi) hreg₁ hreg₂
      hsmooth hσ hμ hα₀ hαL hαμ hε_eps₁ hε_contr (hdist i hi_lt) (hint_diag i hi_lt.le)
      (hint_next i hi_lt) (hbv i hi_lt) (hpl i hi_lt) (ih hi_lt.le)

/-- **Theorem 3.10 (step-variance form, Algorithm 1 `IsHomotopySchedule` Specialization)**:
under `IsHomotopySchedule n h` with $h(m) \le \epsilon$, H-SGD along `homotopyScalarSeq h`
preserves $\phi_{w_i}(\lambda_i) \le r$ for every $i \le n$. -/
theorem hsgd_optimality_tracking_schedule_of_step {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin 1) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin 1) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin 1) → E} {fStar : EuclideanSpace ℝ (Fin 1) → ℝ}
    {L σSq B μ α δ γ r ε : ℝ} {h : ℕ → ℝ} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k n : ℕ}
    (hsched : IsHomotopySchedule n h)
    (hreg₁ : IsParamLipschitz f δ) (hreg₂ : IsOptValLipschitz fStar γ)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ : α * μ ≤ 1)
    (hε_eps₁ : ε ≤ trackingEps₁ B r δ γ)
    (hε_contr : (1 - α * μ) ^ k * (δ + γ) * ε ≤ (1 - (1 - α * μ) ^ k) * r - σSq / (2 * μ))
    (hstep : ∀ m ∈ Finset.Icc 1 n, h m ≤ ε)
    (hint_diag : ∀ i ≤ n,
      Integrable (fun ω ↦ f (hsgdIter g α k (homotopyScalarSeq h) w₀ ξ i ω)
        (homotopyScalarSeq h i)) P)
    (hint_next : ∀ i < n,
      Integrable (fun ω ↦ f (hsgdIter g α k (homotopyScalarSeq h) w₀ ξ i ω)
        (homotopyScalarSeq h (i + 1))) P)
    (hbv : ∀ i < n, ∀ s < k,
      HasStepBoundedVariance P f gradF g α (homotopyScalarSeq h (i + 1))
        (hsgdInnerIter g α k (homotopyScalarSeq h) w₀ ξ i s) (ξ i s) σSq)
    (hpl : ∀ i < n, ∀ s < k,
      HasExpectedPL P f gradF fStar B μ σSq
        (hsgdInnerIter g α k (homotopyScalarSeq h) w₀ ξ i s) (homotopyScalarSeq h (i + 1)))
    (hgap₀ : expectedGap P f fStar w₀ 0 ≤ r) :
    ∀ i ≤ n,
      expectedGap P f fStar (hsgdIter g α k (homotopyScalarSeq h) w₀ ξ i)
        (homotopyScalarSeq h i) ≤ r :=
  hsgd_optimality_tracking_of_step (fun _ hi ↦ homotopyScalarSeq_mem_unitCube hsched hi) hreg₁
    hreg₂ hsmooth hσ hμ hα₀ hαL hαμ hε_eps₁ hε_contr
    (fun i hi ↦ (norm_homotopyScalarSeq_succ_sub hsched hi).symm ▸
      hstep (i + 1) (Finset.mem_Icc.mpr ⟨by omega, hi⟩))
    hint_diag hint_next hbv hpl (by simpa only [homotopyScalarSeq_zero] using hgap₀)

end StepForm

section OracleForm

variable {Ω E Ξ : Type*} {m : MeasurableSpace Ω} {z : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]

/-- **Theorem 3.10 / Theorem G.1 (`\label{theorem_1}`, One-Stage Tracking,
General Contraction Form)**:
for $0 \le \rho = 1 - \alpha \mu < 1$, $\epsilon \le \epsilon_1$,
$\rho^k(\delta + \gamma)\epsilon \le (1 - \rho^k)r - \frac{\sigma^2}{2\mu}$, and
$\|\lambda_{i+1} - \lambda_i\| \le \epsilon$, under `IsParamLipschitz`, `IsOptValLipschitz`,
`HasParamLipschitzGrad`, `HasBoundedGradVariance` with independent $w_0 \in L^2(P)$ and
noise $(\xi_s^j)$, and `HasExpectedPL`,
$\phi_{w_i}(\lambda_i) \le r \implies \phi_{w_{i+1}}(\lambda_{i+1}) \le r$. -/
theorem hsgd_optimality_tracking_step {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α δ γ r ε : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k i : ℕ}
    (hlam : ∀ j ≤ i + 1, lam j ∈ EuclideanSpace.unitCube z)
    (hreg₁ : IsParamLipschitz f δ) (hreg₂ : IsOptValLipschitz fStar γ)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ : α * μ ≤ 1)
    (hε_eps₁ : ε ≤ trackingEps₁ B r δ γ)
    (hε_contr : (1 - α * μ) ^ k * (δ + γ) * ε ≤ (1 - (1 - α * μ) ^ k) * r - σSq / (2 * μ))
    (hdist : ‖lam (i + 1) - lam i‖ ≤ ε)
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ j ≤ i, ∀ s < k, Measurable (ξ j s))
    (hg_meas : ∀ j ≤ i, StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 (lam (j + 1))))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun p : Fin (i + 1) × Fin k ↦ ξ p.1 p.2) P)
    (hw₀_indep :
      ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin (i + 1) × Fin k) ↦ ξ p.1 p.2 ω) P)
    (hbv : ∀ j ≤ i, ∀ s < k, HasBoundedGradVariance (P.map (ξ j s)) g gradF σSq)
    (hpl : ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap_i : expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤ r) :
    expectedGap P f fStar (hsgdIter g α k lam w₀ ξ (i + 1)) (lam (i + 1)) ≤ r := by
  have hbridge := hsgdIter_memLp_and_stepBoundedVariance α k (i + 1) hlam hsmooth hw₀_meas hw₀_L2
    (fun j hj s hs ↦ hξ_meas j (Nat.lt_succ_iff.mp hj) s hs)
    (fun j hj ↦ hg_meas j (Nat.lt_succ_iff.mp hj))
    hξ_indep hw₀_indep (fun j hj s hs ↦ hbv j (Nat.lt_succ_iff.mp hj) s hs)
  exact hsgd_optimality_tracking_step_of_step (hlam i (Nat.le_succ i)) (hlam (i + 1) le_rfl)
    hreg₁ hreg₂ hsmooth hσ hμ hα₀ hαL hαμ hε_eps₁ hε_contr hdist
    (hbridge.2.2.2.1 i (Nat.le_succ i)) (hbridge.2.2.2.2 i (Nat.lt_succ_self i))
    (hbridge.2.2.1 i (Nat.lt_succ_self i)) hpl hgap_i

/-- **Theorem 3.10 / Theorem G.1 (`\label{theorem_1}`, Threshold Form)**:
for $0 < \rho = 1 - \alpha \mu$, $\epsilon \le \min(\epsilon_1, \epsilon_2)$, and
$\|\lambda_{i+1} - \lambda_i\| \le \epsilon$, under `HasBoundedGradVariance` and noise
independence, if $\phi_{w_i}(\lambda_i) \le r$, then $\phi_{w_{i+1}}(\lambda_{i+1}) \le r$.
Here $0 \le \epsilon_1$ and $0 \le \epsilon_2$ follow from $0 \le \|\lambda_{i+1} - \lambda_i\|
\le \epsilon$, corresponding via `trackingEps₁_nonneg_iff` and
`trackingEps₂_nonneg_iff_ceil_logb_le` to $r \le B$ and
$k \ge \lceil \log_\rho(1 - \frac{\sigma^2}{2\mu r}) \rceil$. -/
theorem hsgd_optimality_tracking_step_of_eps {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α δ γ r ε : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k i : ℕ}
    (hlam : ∀ j ≤ i + 1, lam j ∈ EuclideanSpace.unitCube z)
    (hreg₁ : IsParamLipschitz f δ) (hreg₂ : IsOptValLipschitz fStar γ)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ_lt : α * μ < 1)
    (hε_eps₁ : ε ≤ trackingEps₁ B r δ γ)
    (hε_eps₂ : ε ≤ trackingEps₂ (1 - α * μ) k r σSq μ δ γ)
    (hdist : ‖lam (i + 1) - lam i‖ ≤ ε)
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ j ≤ i, ∀ s < k, Measurable (ξ j s))
    (hg_meas : ∀ j ≤ i, StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 (lam (j + 1))))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun p : Fin (i + 1) × Fin k ↦ ξ p.1 p.2) P)
    (hw₀_indep :
      ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin (i + 1) × Fin k) ↦ ξ p.1 p.2 ω) P)
    (hbv : ∀ j ≤ i, ∀ s < k, HasBoundedGradVariance (P.map (ξ j s)) g gradF σSq)
    (hpl : ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap_i : expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤ r) :
    expectedGap P f fStar (hsgdIter g α k lam w₀ ξ (i + 1)) (lam (i + 1)) ≤ r := by
  have hdg : 0 < δ + γ := add_pos hreg₁.1 hreg₂.1
  have hρ₀ : 0 < 1 - α * μ := sub_pos.mpr hαμ_lt
  have hden_pos : 0 < (1 - α * μ) ^ k * (δ + γ) := mul_pos (pow_pos hρ₀ k) hdg
  have hε_contr :
      (1 - α * μ) ^ k * (δ + γ) * ε ≤ (1 - (1 - α * μ) ^ k) * r - σSq / (2 * μ) := by
    rw [trackingEps₂_def, le_div_iff₀ hden_pos] at hε_eps₂
    linarith
  exact hsgd_optimality_tracking_step hlam hreg₁ hreg₂ hsmooth hσ hμ hα₀ hαL hαμ_lt.le
    hε_eps₁ hε_contr hdist hw₀_meas hw₀_L2 hξ_meas hg_meas hξ_indep hw₀_indep hbv hpl hgap_i

/-- **Theorem 3.10 (Multi-Stage Recursive Tracking across $n$ Homotopy Iterations)**:
if $\phi_{w_0}(\lambda_0) \le r$ and every stage $i < n$ satisfies the tracking conditions under
`HasBoundedGradVariance` and independent $w_0 \in L^2(P)$ and $(\xi_s^i)$, then H-SGD
preserves $\phi_{w_i}(\lambda_i) \le r$ across all $i \le n$, achieving
$\phi_{w_n}(\lambda_n) \le r$ at the target problem. -/
theorem hsgd_optimality_tracking {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α δ γ r ε : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k n : ℕ}
    (hlam : ∀ i ≤ n, lam i ∈ EuclideanSpace.unitCube z)
    (hreg₁ : IsParamLipschitz f δ) (hreg₂ : IsOptValLipschitz fStar γ)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ : α * μ ≤ 1)
    (hε_eps₁ : ε ≤ trackingEps₁ B r δ γ)
    (hε_contr : (1 - α * μ) ^ k * (δ + γ) * ε ≤ (1 - (1 - α * μ) ^ k) * r - σSq / (2 * μ))
    (hdist : ∀ i < n, ‖lam (i + 1) - lam i‖ ≤ ε)
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ i < n, ∀ s < k, Measurable (ξ i s))
    (hg_meas : ∀ i < n, StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 (lam (i + 1))))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun p : Fin n × Fin k ↦ ξ p.1 p.2) P)
    (hw₀_indep : ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin n × Fin k) ↦ ξ p.1 p.2 ω) P)
    (hbv : ∀ i < n, ∀ s < k, HasBoundedGradVariance (P.map (ξ i s)) g gradF σSq)
    (hpl : ∀ i < n, ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap₀ : expectedGap P f fStar w₀ (lam 0) ≤ r) :
    ∀ i ≤ n, expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤ r := by
  have hbridge := hsgdIter_memLp_and_stepBoundedVariance α k n hlam hsmooth hw₀_meas hw₀_L2
    hξ_meas hg_meas hξ_indep hw₀_indep hbv
  exact hsgd_optimality_tracking_of_step hlam hreg₁ hreg₂ hsmooth hσ hμ hα₀ hαL hαμ hε_eps₁
    hε_contr hdist hbridge.2.2.2.1 hbridge.2.2.2.2 hbridge.2.2.1 hpl hgap₀

/-- **Theorem 3.10 (Multi-Stage Threshold Form with $\min(\epsilon_1, \epsilon_2)$)**:
for $0 < \rho = 1 - \alpha \mu$, $\epsilon \le \min(\epsilon_1, \epsilon_2)$, and
$\|\lambda_{i+1} - \lambda_i\| \le \epsilon$, preserves $\phi_{w_i}(\lambda_i) \le r$ across
all $i \le n$. Whenever $n \ge 1$, $0 \le \epsilon_1$ and $0 \le \epsilon_2$ correspond via
`trackingEps₁_nonneg_iff` and `trackingEps₂_nonneg_iff_ceil_logb_le` to $r \le B$ and
$k \ge \lceil \log_\rho(1 - \frac{\sigma^2}{2\mu r}) \rceil$. -/
theorem hsgd_optimality_tracking_of_eps {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α δ γ r ε : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k n : ℕ}
    (hlam : ∀ i ≤ n, lam i ∈ EuclideanSpace.unitCube z)
    (hreg₁ : IsParamLipschitz f δ) (hreg₂ : IsOptValLipschitz fStar γ)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ_lt : α * μ < 1)
    (hε : ε ≤ min (trackingEps₁ B r δ γ) (trackingEps₂ (1 - α * μ) k r σSq μ δ γ))
    (hdist : ∀ i < n, ‖lam (i + 1) - lam i‖ ≤ ε)
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ i < n, ∀ s < k, Measurable (ξ i s))
    (hg_meas : ∀ i < n, StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 (lam (i + 1))))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun p : Fin n × Fin k ↦ ξ p.1 p.2) P)
    (hw₀_indep : ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin n × Fin k) ↦ ξ p.1 p.2 ω) P)
    (hbv : ∀ i < n, ∀ s < k, HasBoundedGradVariance (P.map (ξ i s)) g gradF σSq)
    (hpl : ∀ i < n, ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap₀ : expectedGap P f fStar w₀ (lam 0) ≤ r) :
    ∀ i ≤ n, expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤ r := by
  have hdg : 0 < δ + γ := add_pos hreg₁.1 hreg₂.1
  have hρ₀ : 0 < 1 - α * μ := sub_pos.mpr hαμ_lt
  have hden_pos : 0 < (1 - α * μ) ^ k * (δ + γ) := mul_pos (pow_pos hρ₀ k) hdg
  have hε_eps₁ : ε ≤ trackingEps₁ B r δ γ := hε.trans (min_le_left _ _)
  have hε_eps₂ : ε ≤ trackingEps₂ (1 - α * μ) k r σSq μ δ γ := hε.trans (min_le_right _ _)
  have hε_contr :
      (1 - α * μ) ^ k * (δ + γ) * ε ≤ (1 - (1 - α * μ) ^ k) * r - σSq / (2 * μ) := by
    rw [trackingEps₂_def, le_div_iff₀ hden_pos] at hε_eps₂
    linarith
  exact hsgd_optimality_tracking hlam hreg₁ hreg₂ hsmooth hσ hμ hα₀ hαL hαμ_lt.le hε_eps₁
    hε_contr hdist hw₀_meas hw₀_L2 hξ_meas hg_meas hξ_indep hw₀_indep hbv hpl hgap₀

/-- **Theorem 3.10 (Algorithm 1 `IsHomotopySchedule` Specialization)**:
under a valid homotopy schedule `IsHomotopySchedule n h` with `h m ≤ ε` for all
$m \in \{1, \dots, n\}$, `HasBoundedGradVariance`, and independent $w_0 \in L^2(P)$ and
$(\xi_s^i)$, H-SGD along `homotopyScalarSeq h` preserves $\phi_{w_i}(\lambda_i) \le r$ for every
$i \le n$, reaching the target parameter $\lambda_n = 1$. -/
theorem hsgd_optimality_tracking_schedule {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin 1) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin 1) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin 1) → E} {fStar : EuclideanSpace ℝ (Fin 1) → ℝ}
    {L σSq B μ α δ γ r ε : ℝ} {h : ℕ → ℝ} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k n : ℕ}
    (hsched : IsHomotopySchedule n h)
    (hreg₁ : IsParamLipschitz f δ) (hreg₂ : IsOptValLipschitz fStar γ)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ : α * μ ≤ 1)
    (hε_eps₁ : ε ≤ trackingEps₁ B r δ γ)
    (hε_contr : (1 - α * μ) ^ k * (δ + γ) * ε ≤ (1 - (1 - α * μ) ^ k) * r - σSq / (2 * μ))
    (hstep : ∀ m ∈ Finset.Icc 1 n, h m ≤ ε)
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ i < n, ∀ s < k, Measurable (ξ i s))
    (hg_meas : ∀ i < n,
      StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 (homotopyScalarSeq h (i + 1))))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun p : Fin n × Fin k ↦ ξ p.1 p.2) P)
    (hw₀_indep : ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin n × Fin k) ↦ ξ p.1 p.2 ω) P)
    (hbv : ∀ i < n, ∀ s < k, HasBoundedGradVariance (P.map (ξ i s)) g gradF σSq)
    (hpl : ∀ i < n, ∀ s < k,
      HasExpectedPL P f gradF fStar B μ σSq
        (hsgdInnerIter g α k (homotopyScalarSeq h) w₀ ξ i s) (homotopyScalarSeq h (i + 1)))
    (hgap₀ : expectedGap P f fStar w₀ 0 ≤ r) :
    ∀ i ≤ n,
      expectedGap P f fStar (hsgdIter g α k (homotopyScalarSeq h) w₀ ξ i)
        (homotopyScalarSeq h i) ≤ r :=
  hsgd_optimality_tracking (fun _ hi ↦ homotopyScalarSeq_mem_unitCube hsched hi) hreg₁ hreg₂
    hsmooth hσ hμ hα₀ hαL hαμ hε_eps₁ hε_contr
    (fun i hi ↦ (norm_homotopyScalarSeq_succ_sub hsched hi).symm ▸
      hstep (i + 1) (Finset.mem_Icc.mpr ⟨by omega, hi⟩))
    hw₀_meas hw₀_L2 hξ_meas hg_meas hξ_indep hw₀_indep hbv hpl
    (by simpa only [homotopyScalarSeq_zero] using hgap₀)

end OracleForm

end Theorem310

end Papers.arxiv_2011_10298

end
