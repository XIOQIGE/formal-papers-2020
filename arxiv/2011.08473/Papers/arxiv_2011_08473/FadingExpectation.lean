module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutong Zhang, Boya Di, Hongliang Zhang,
   Jinlong Lin, Yonghui Li, Lingyang Song, "Beyond Cell-free MIMO: Energy Efficient
   Reconfigurable Intelligent Surface Aided Cell-free MIMO Communications", arXiv:2011.08473
   (v1), https://arxiv.org/abs/2011.08473. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08473.SystemModel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Random Fading Expectations and Jensen Upper Bound for Ergodic Rate

This module formalizes the probabilistic expectation and concave Jensen inequality steps from
Appendix D (lines 926–947) and the random fading/noise expectation background
(Section II-C, line 268; Section III-A, line 300) of `arXiv:2011.08473v1` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2011_08473.ergodicUserRate`, `ergodicSumRate`: Ergodic per-user and sum rates
  $\mathbb{E}[\log_2(1 + \mathrm{SNR}_k)]$ and $\sum_k \mathbb{E}[\log_2(1 + \mathrm{SNR}_k)]$,
  bridged to `SystemModel.userSINR`, `userRate`, and `sumRate` via `ergodicUserRate_userSINR` and
  `ergodicSumRate_userSINR`.
* `Papers.arxiv_2011_08473.expectation_sum_elementPower_eq`: Linearity-of-expectation identity
  for the $M \times L$ elementwise channel-power SNR sum (Appendix D, Equation (46), line 933),
  plus `exists_counterexample_elementPower_pointwise_ne_expected` showing line 933 fails
  pointwise on non-constant fading.
* `Papers.arxiv_2011_08473.ergodicUserRate_le_logb_one_add_expectedSNR`: Concave Jensen upper
  bound on ergodic per-user rate via `ConvexOn.map_integral_le` on `[0, ∞)` (line 940).
* `Papers.arxiv_2011_08473.ergodicSumRate_le_logb_one_add_expectedSNR_sum`,
  `ergodicSumRate_le_logb_one_add_ML_a`, `ergodicSumRate_elementPower_le_logb_one_add_ML_a`:
  Ergodic sum-rate Jensen upper bounds recovering the numerator of Equation (47) (line 944).
* `Papers.arxiv_2011_08473.exists_strict_jensen_gap_ergodicUserRate`: Concrete symmetric
  two-point fading distribution on `Bool` proving `0 < 𝔼[SNR]` and a strict Jensen gap
  (clarifying that line 940 `≈` is a strict upper bound for non-constant fading).
-/

public section

namespace Papers.arxiv_2011_08473

open MeasureTheory
open scoped BigOperators ENNReal Matrix

/-! ### Ergodic Per-User and Sum Rates -/

/-- The ergodic achievable rate $\mathbb{E}[\log_2(1 + \mathrm{SNR})]$ (in bps/Hz) of a user with
random signal-to-noise ratio `snr` under probability measure `μ`. -/
noncomputable def ergodicUserRate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (snr : Ω → ℝ) : ℝ :=
  ∫ ω, Real.logb 2 (1 + snr ω) ∂μ

theorem ergodicUserRate_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (snr : Ω → ℝ) :
    ergodicUserRate μ snr = ∫ ω, Real.logb 2 (1 + snr ω) ∂μ := by
  rfl

theorem ergodicUserRate_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (snr : Ω → ℝ) (h_nonneg : ∀ᵐ ω ∂μ, 0 ≤ snr ω) :
    0 ≤ ergodicUserRate μ snr := by
  rw [ergodicUserRate_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [h_nonneg] with ω hω
  exact Real.logb_nonneg one_lt_two (by linarith)

/-- For a random equivalent channel matrix `H : Ω → Matrix (Fin K) (Fin N × Fin Na) ℂ`, the
ergodic rate of `SystemModel.userSINR` equals the expectation of `SystemModel.userRate`. -/
theorem ergodicUserRate_userSINR {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K N Na : ℕ} (H : Ω → Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) (σ : ℝ) (k : Fin K) :
    ergodicUserRate μ (fun ω ↦ userSINR (H ω) V_D σ k) =
      ∫ ω, userRate (H ω) V_D σ k ∂μ := by
  simp only [ergodicUserRate_def, userRate_def]

/-- The ergodic sum rate $\sum_{k=1}^K \mathbb{E}[\log_2(1 + \mathrm{SNR}_k)]$ across $K$ users
with random SNRs `snr` under measure `μ`. -/
noncomputable def ergodicSumRate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {K : ℕ} (snr : Fin K → Ω → ℝ) : ℝ :=
  ∑ k : Fin K, ergodicUserRate μ (snr k)

theorem ergodicSumRate_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {K : ℕ} (snr : Fin K → Ω → ℝ) :
    ergodicSumRate μ snr = ∑ k : Fin K, ergodicUserRate μ (snr k) := by
  rfl

theorem ergodicSumRate_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {K : ℕ} (snr : Fin K → Ω → ℝ)
    (h_nonneg : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ snr k ω) :
    0 ≤ ergodicSumRate μ snr := by
  rw [ergodicSumRate_def]
  exact Finset.sum_nonneg (fun k _ ↦ ergodicUserRate_nonneg μ (snr k) (h_nonneg k))

/-- For a random equivalent channel matrix `H` whose per-user rates are integrable,
`ergodicSumRate` of `SystemModel.userSINR` equals the expectation of `SystemModel.sumRate`. -/
theorem ergodicSumRate_userSINR {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K N Na : ℕ} (H : Ω → Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) (σ : ℝ)
    (h_int : ∀ k : Fin K, Integrable (fun ω ↦ userRate (H ω) V_D σ k) μ) :
    ergodicSumRate μ (fun k ω ↦ userSINR (H ω) V_D σ k) =
      ∫ ω, sumRate (H ω) V_D σ ∂μ := by
  rw [ergodicSumRate_def]
  simp_rw [ergodicUserRate_userSINR]
  rw [← integral_finsetSum Finset.univ (fun k _ ↦ h_int k)]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [sumRate_def]

/-! ### Expectation of Elementwise RIS Channel Powers -/

/-- Expected zero-forcing SNR identity across $M$ RISs of size $L$: when each elementwise channel
gain squared `‖h m l ω‖ ^ 2` is integrable with common expectation `e_k`, the expectation of
$\sum_{m=1}^M \sum_{l=1}^L \|\mathbf{h}_{m,l}\|^2 (\mathbf{v}^H \mathbf{v}) / \sigma^2$ equals
$M L e_k (\mathbf{v}^H \mathbf{v}) / \sigma^2$. -/
theorem expectation_sum_elementPower_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {M L N Na : ℕ}
    (h : Fin M → Fin L → Ω → ℂ) (v : Fin N × Fin Na → ℂ) (σ e_k : ℝ)
    (hh_int : ∀ m l, Integrable (fun ω ↦ ‖h m l ω‖ ^ 2) μ)
    (hh_exp : ∀ m l, ∫ ω, ‖h m l ω‖ ^ 2 ∂μ = e_k) :
    ∫ ω, (∑ m : Fin M, ∑ l : Fin L, ‖h m l ω‖ ^ 2 * (star v ⬝ᵥ v).re / σ ^ 2) ∂μ =
      (M : ℝ) * (L : ℝ) * (e_k * (star v ⬝ᵥ v).re / σ ^ 2) := by
  have h_inner_int : ∀ m : Fin M,
      Integrable (fun ω ↦ ∑ l : Fin L, ‖h m l ω‖ ^ 2 * (star v ⬝ᵥ v).re / σ ^ 2) μ := by
    intro m
    refine integrable_finsetSum Finset.univ (fun l _ ↦ ?_)
    exact ((hh_int m l).mul_const (star v ⬝ᵥ v).re).div_const (σ ^ 2)
  rw [integral_finsetSum Finset.univ (fun m _ ↦ h_inner_int m)]
  have h_sum_m : ∀ m : Fin M,
      (∫ ω, (∑ l : Fin L, ‖h m l ω‖ ^ 2 * (star v ⬝ᵥ v).re / σ ^ 2) ∂μ) =
        (L : ℝ) * (e_k * (star v ⬝ᵥ v).re / σ ^ 2) := by
    intro m
    rw [integral_finsetSum Finset.univ
      (fun l _ ↦ ((hh_int m l).mul_const (star v ⬝ᵥ v).re).div_const (σ ^ 2))]
    have h_term : ∀ l : Fin L,
        (∫ ω, ‖h m l ω‖ ^ 2 * (star v ⬝ᵥ v).re / σ ^ 2 ∂μ) =
          e_k * (star v ⬝ᵥ v).re / σ ^ 2 := by
      intro l
      rw [integral_div, integral_mul_const, hh_exp m l]
    simp_rw [h_term]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [h_sum_m]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-! ### Concave Jensen Upper Bound for Ergodic Rate -/

private theorem strictConcaveOn_log_one_add_Ici :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ Real.log (1 + x)) := by
  refine StrictConcaveOn.subset
    (StrictConcaveOn.translate_right strictConcaveOn_log_Ioi 1) ?_ (convex_Ici (0 : ℝ))
  intro x hx
  change (0 : ℝ) < 1 + x
  linarith [Set.mem_Ici.mp hx]

private theorem convexOn_neg_log_one_add_Ici :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ -Real.log (1 + x)) :=
  ConcaveOn.neg (StrictConcaveOn.concaveOn strictConcaveOn_log_one_add_Ici)

private theorem continuousOn_neg_log_one_add_Ici :
    ContinuousOn (fun x : ℝ ↦ -Real.log (1 + x)) (Set.Ici (0 : ℝ)) := by
  refine (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
    (fun x hx ↦ ?_)).neg
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  change (1 : ℝ) + x ≠ 0
  linarith [Set.mem_Ici.mp hx]

/-- Jensen upper bound on the ergodic user rate: for any almost-everywhere non-negative integrable
random SNR `snr` with integrable $\log_2(1 + \mathrm{snr})$,
$\mathbb{E}[\log_2(1 + \mathrm{snr})] \le \log_2(1 + \mathbb{E}[\mathrm{snr}])$. -/
theorem ergodicUserRate_le_logb_one_add_expectedSNR {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (snr : Ω → ℝ)
    (h_nonneg : ∀ᵐ ω ∂μ, 0 ≤ snr ω)
    (h_int : Integrable snr μ)
    (h_log_int : Integrable (fun ω ↦ Real.logb 2 (1 + snr ω)) μ) :
    ergodicUserRate μ snr ≤ Real.logb 2 (1 + ∫ ω, snr ω ∂μ) := by
  let g : ℝ → ℝ := fun x ↦ -Real.log (1 + x)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hgi_eq : (g ∘ snr) = fun ω ↦ (-Real.log 2) * Real.logb 2 (1 + snr ω) := by
    ext ω
    dsimp only [Function.comp_apply, g]
    rw [Real.logb, neg_mul, mul_div_cancel₀ _ hlog2_pos.ne']
  have hgi : Integrable (g ∘ snr) μ := by
    rw [hgi_eq]
    exact h_log_int.const_mul (-Real.log 2)
  have hj : g (∫ ω, snr ω ∂μ) ≤ ∫ ω, g (snr ω) ∂μ :=
    convexOn_neg_log_one_add_Ici.map_integral_le
      continuousOn_neg_log_one_add_Ici isClosed_Ici h_nonneg h_int hgi
  have hj_log : ∫ ω, Real.log (1 + snr ω) ∂μ ≤ Real.log (1 + ∫ ω, snr ω ∂μ) := by
    dsimp only [g] at hj
    rw [integral_neg] at hj
    exact neg_le_neg_iff.mp hj
  rw [ergodicUserRate_def]
  simp_rw [Real.logb]
  rw [integral_div]
  exact div_le_div_of_nonneg_right hj_log hlog2_pos.le

/-- Jensen upper bound on the ergodic sum rate across $K$ users:
$\sum_{k=1}^K \mathbb{E}[\log_2(1 + \mathrm{SNR}_k)] \le
\sum_{k=1}^K \log_2(1 + \mathbb{E}[\mathrm{SNR}_k])$. -/
theorem ergodicSumRate_le_logb_one_add_expectedSNR_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : ℕ} (snr : Fin K → Ω → ℝ)
    (h_nonneg : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ snr k ω)
    (h_int : ∀ k, Integrable (snr k) μ)
    (h_log_int : ∀ k, Integrable (fun ω ↦ Real.logb 2 (1 + snr k ω)) μ) :
    ergodicSumRate μ snr ≤ ∑ k : Fin K, Real.logb 2 (1 + ∫ ω, snr k ω ∂μ) := by
  rw [ergodicSumRate_def]
  exact Finset.sum_le_sum fun k _ ↦
    ergodicUserRate_le_logb_one_add_expectedSNR μ (snr k) (h_nonneg k) (h_int k) (h_log_int k)

/-- When each user's expected SNR equals $M L a_k$, the ergodic sum rate is bounded above by
$\sum_{k=1}^K \log_2(1 + M L a_k)$. -/
theorem ergodicSumRate_le_logb_one_add_ML_a {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : ℕ} (M L : ℕ)
    (snr : Fin K → Ω → ℝ) (a : Fin K → ℝ)
    (h_nonneg : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ snr k ω)
    (h_int : ∀ k, Integrable (snr k) μ)
    (h_log_int : ∀ k, Integrable (fun ω ↦ Real.logb 2 (1 + snr k ω)) μ)
    (h_exp : ∀ k, ∫ ω, snr k ω ∂μ = (M : ℝ) * (L : ℝ) * a k) :
    ergodicSumRate μ snr ≤ ∑ k : Fin K, Real.logb 2 (1 + (M : ℝ) * (L : ℝ) * a k) := by
  calc
    ergodicSumRate μ snr
        ≤ ∑ k : Fin K, Real.logb 2 (1 + ∫ ω, snr k ω ∂μ) :=
      ergodicSumRate_le_logb_one_add_expectedSNR_sum μ snr h_nonneg h_int h_log_int
    _ = ∑ k : Fin K, Real.logb 2 (1 + (M : ℝ) * (L : ℝ) * a k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [h_exp k]

/-- Combined expectation and Jensen upper bound for $K$ users with elementwise RIS channels:
combining `expectation_sum_elementPower_eq` and `ergodicSumRate_le_logb_one_add_ML_a` yields the
upper bound $\sum_{k=1}^K \log_2(1 + M L e_k (\mathbf{v}_k^H \mathbf{v}_k) / \sigma^2)$. -/
theorem ergodicSumRate_elementPower_le_logb_one_add_ML_a {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K M L N Na : ℕ}
    (h : Fin K → Fin M → Fin L → Ω → ℂ) (v : Fin K → Fin N × Fin Na → ℂ)
    (σ : ℝ) (e : Fin K → ℝ)
    (hh_int : ∀ k m l, Integrable (fun ω ↦ ‖h k m l ω‖ ^ 2) μ)
    (hh_exp : ∀ k m l, ∫ ω, ‖h k m l ω‖ ^ 2 ∂μ = e k)
    (h_log_int : ∀ k, Integrable (fun ω ↦ Real.logb 2 (1 +
      ∑ m : Fin M, ∑ l : Fin L, ‖h k m l ω‖ ^ 2 * (star (v k) ⬝ᵥ v k).re / σ ^ 2)) μ) :
    ergodicSumRate μ
        (fun k ω ↦ ∑ m : Fin M, ∑ l : Fin L,
          ‖h k m l ω‖ ^ 2 * (star (v k) ⬝ᵥ v k).re / σ ^ 2) ≤
      ∑ k : Fin K,
        Real.logb 2 (1 + (M : ℝ) * (L : ℝ) * (e k * (star (v k) ⬝ᵥ v k).re / σ ^ 2)) := by
  let snr : Fin K → Ω → ℝ := fun k ω ↦
    ∑ m : Fin M, ∑ l : Fin L, ‖h k m l ω‖ ^ 2 * (star (v k) ⬝ᵥ v k).re / σ ^ 2
  let a : Fin K → ℝ := fun k ↦ e k * (star (v k) ⬝ᵥ v k).re / σ ^ 2
  have h_nonneg : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ snr k ω := fun k ↦
    Filter.Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun m _ ↦
      Finset.sum_nonneg fun l _ ↦ div_nonneg (mul_nonneg (sq_nonneg _) (by
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
        exact Finset.sum_nonneg fun i _ ↦ by
          rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          exact sq_nonneg _)) (sq_nonneg _)
  have h_int : ∀ k, Integrable (snr k) μ := fun k ↦
    integrable_finsetSum Finset.univ fun m _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
      ((hh_int k m l).mul_const (star (v k) ⬝ᵥ v k).re).div_const (σ ^ 2)
  have h_exp : ∀ k, ∫ ω, snr k ω ∂μ = (M : ℝ) * (L : ℝ) * a k := fun k ↦
    expectation_sum_elementPower_eq μ (h k) (v k) σ (e k) (hh_int k) (hh_exp k)
  exact ergodicSumRate_le_logb_one_add_ML_a μ M L snr a h_nonneg h_int h_log_int h_exp

/-! ### Strict Jensen Gap for Non-Constant Fading -/

/-- A concrete symmetric two-point fading distribution on `Bool` with SNR values `0` and `2`
satisfies `0 < 𝔼[SNR]` and exhibits a strict Jensen gap
$\mathbb{E}[\log_2(1 + \mathrm{SNR})] < \log_2(1 + \mathbb{E}[\mathrm{SNR}])$. -/
theorem exists_strict_jensen_gap_ergodicUserRate :
    ∃ (μ : Measure Bool) (snr : Bool → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ ω, 0 ≤ snr ω) ∧
      Integrable snr μ ∧
      Integrable (fun ω ↦ Real.logb 2 (1 + snr ω)) μ ∧
      0 < ∫ ω, snr ω ∂μ ∧
      ergodicUserRate μ snr < Real.logb 2 (1 + ∫ ω, snr ω ∂μ) := by
  let μ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  let snr : Bool → ℝ := fun b ↦ if b then 0 else 2
  have h_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.add_halves 1
  have h_half_ne_top : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h_int_true : ∀ f : Bool → ℝ,
      Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := fun f ↦
    (integrable_dirac (by simp)).smul_measure h_half_ne_top
  have h_int_false : ∀ f : Bool → ℝ,
      Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := fun f ↦
    (integrable_dirac (by simp)).smul_measure h_half_ne_top
  have h_half_toReal : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  have h_exp_snr : ∫ ω, snr ω ∂μ = 1 := by
    dsimp only [μ]
    rw [integral_add_measure (h_int_true snr) (h_int_false snr),
      integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul, h_half_toReal]
    norm_num [snr]
  have h_rate_eq : ergodicUserRate μ snr = (1 / 2 : ℝ) * Real.logb 2 3 := by
    rw [ergodicUserRate_def]
    dsimp only [μ]
    rw [integral_add_measure (h_int_true _) (h_int_false _),
      integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul, h_half_toReal]
    norm_num [snr]
  have h_gap : ergodicUserRate μ snr < Real.logb 2 (1 + ∫ ω, snr ω ∂μ) := by
    rw [h_rate_eq, h_exp_snr, show (1 + 1 : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog3_lt : Real.log 3 < 2 * Real.log 2 := by
      have hlog4 : Real.log (2 ^ 2 : ℝ) = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
      rw [← hlog4]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.logb]
    linarith [(div_lt_iff₀ hlog2_pos).mpr hlog3_lt]
  refine ⟨μ, snr, h_prob, fun b ↦ by cases b <;> norm_num [snr],
    (h_int_true snr).add_measure (h_int_false snr),
    (h_int_true _).add_measure (h_int_false _), by linarith, h_gap⟩

/-- Concrete symmetric two-point fading distribution on `Bool` ($M = L = N = N_a = 1$,
$v = 1$, $\sigma = 1$) showing that the elementwise channel power sum in Equation (46) (line 933)
matches $M L \mathbb{E}[\|h\|^2] (\mathbf{v}^H \mathbf{v}) / \sigma^2$ in expectation but fails
to hold pointwise on non-constant fading realizations. -/
theorem exists_counterexample_elementPower_pointwise_ne_expected :
    ∃ (μ : Measure Bool) (h : Fin 1 → Fin 1 → Bool → ℂ) (v : Fin 1 × Fin 1 → ℂ)
      (σ e_k : ℝ),
      IsProbabilityMeasure μ ∧ σ ≠ 0 ∧ 0 < e_k ∧
      (∀ m l, Integrable (fun ω ↦ ‖h m l ω‖ ^ 2) μ) ∧
      (∀ m l, ∫ ω, ‖h m l ω‖ ^ 2 ∂μ = e_k) ∧
      (∫ ω, (∑ m : Fin 1, ∑ l : Fin 1, ‖h m l ω‖ ^ 2 * (star v ⬝ᵥ v).re / σ ^ 2) ∂μ =
        ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (e_k * (star v ⬝ᵥ v).re / σ ^ 2)) ∧
      (∀ ω : Bool,
        (∑ m : Fin 1, ∑ l : Fin 1, ‖h m l ω‖ ^ 2 * (star v ⬝ᵥ v).re / σ ^ 2) ≠
          ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (e_k * (star v ⬝ᵥ v).re / σ ^ 2)) := by
  let μ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  let h : Fin 1 → Fin 1 → Bool → ℂ := fun _ _ b ↦ if b then 0 else Real.sqrt 2
  let v : Fin 1 × Fin 1 → ℂ := fun _ ↦ 1
  have h_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.add_halves 1
  have h_half_ne_top : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h_int : ∀ m l : Fin 1, Integrable (fun ω ↦ ‖h m l ω‖ ^ 2) μ := fun m l ↦
    ((integrable_dirac (by simp)).smul_measure h_half_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure h_half_ne_top)
  have h_exp : ∀ m l : Fin 1, ∫ ω, ‖h m l ω‖ ^ 2 ∂μ = 1 := fun m l ↦ by
    have ht : Integrable (fun ω ↦ ‖h m l ω‖ ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      (integrable_dirac (by simp)).smul_measure h_half_ne_top
    have hf : Integrable (fun ω ↦ ‖h m l ω‖ ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      (integrable_dirac (by simp)).smul_measure h_half_ne_top
    dsimp only [μ]
    rw [integral_add_measure ht hf, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
      show ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 by norm_num]
    simp [h, Complex.norm_real, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨μ, h, v, 1, 1, h_prob, one_ne_zero, zero_lt_one, h_int, h_exp,
    expectation_sum_elementPower_eq μ h v 1 1 h_int h_exp, fun ω ↦ ?_⟩
  cases ω <;> simp [h, v, dotProduct, Complex.norm_real,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end Papers.arxiv_2011_08473

end
