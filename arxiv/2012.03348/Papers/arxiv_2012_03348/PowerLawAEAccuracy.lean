module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tudor Giurgica-Tiron, Iordanis Kerenidis,
   Farrokh Labib, Anupam Prakash, William Zeng, "Low depth algorithms for quantum amplitude
   estimation", arXiv:2012.03348, https://arxiv.org/abs/2012.03348, DOI:
   https://doi.org/10.22331/q-2022-06-27-745. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03348.BernsteinVonMises
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Power-Law Amplitude Estimation Accuracy via Bernstein–von Mises (Theorem 2.3)

Formalizes Algorithm 1 nuances and **Theorem 2.3 (`thm:Bvm_proof_of_MLE`, `main.tex:352–389`)**
of `arXiv:2012.03348`:

- `powerLaw_loglik_zero_in_Ioo`: verifies that for every depth `m ≥ 1`, `cos ((2m + 1) θ)`
  vanishes inside `(0, π / 2)` (confirming Appendix A line 953).
- `tvDist_small_not_control_mode`: shows that small total-variation distance to a Gaussian does not
  constrain an arbitrary posterior mode/argmax (Algorithm 1 line 364), whereas
  `posterior_median_dist_le_of_tvDist_gaussian` and `posterior_sample_accuracy_of_tvDist_gaussian`
  show it rigorously controls posterior medians and posterior samples.
- `powerLawAE_median_accuracy_of_bvm` and `powerLawAE_sample_accuracy_of_bvm`: prove Theorem 2.3's
  `≥ 0.9` accuracy guarantee and `D = O(ε^{-(1-β)})`, `N = O(ε^{-(1+β)})`, `ND = O(ε^{-2})`
  tradeoff in settings where the Bernstein–von Mises approximation applies (`main.tex:374`).
- `gaussianLocationModel_bvm_nonvacuity_witness`: unconditional joint-hypothesis non-vacuity
  witness on the 1D Gaussian location model (`n = 100`, `α* = 1/2`).
-/

public section

namespace Papers.arxiv_2012_03348

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal

private lemma cos_sq_mem_Ioo_of_angle {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) :
    0 < Real.cos θ ^ 2 ∧ Real.cos θ ^ 2 < 1 := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  constructor
  · exact sq_pos_of_pos hcos
  · have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith [sq_pos_of_pos hsin]

private lemma exp_neg_nine_halves_le : Real.exp (-(9 : ℝ) / 2) ≤ 1 / 45 := by
  have h1 : (11 / 8 : ℝ) ≤ Real.exp (3 / 8 : ℝ) := by
    linarith [Real.add_one_le_exp (3 / 8 : ℝ)]
  have hpow : (11 / 8 : ℝ) ^ 12 ≤ Real.exp (9 / 2 : ℝ) := by
    have h2 : (11 / 8 : ℝ) ^ 12 ≤ Real.exp (3 / 8 : ℝ) ^ 12 :=
      pow_le_pow_left₀ (by norm_num) h1 12
    have h3 : Real.exp (3 / 8 : ℝ) ^ 12 = Real.exp (9 / 2 : ℝ) := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have h45 : (45 : ℝ) ≤ Real.exp (9 / 2 : ℝ) := by
    have hnum : (45 : ℝ) ≤ (11 / 8 : ℝ) ^ 12 := by norm_num
    linarith
  have hmul : Real.exp (-(9 : ℝ) / 2) * Real.exp (9 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have h45_mul : 45 * Real.exp (-(9 : ℝ) / 2) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h45 (le_of_lt (Real.exp_pos (-(9 : ℝ) / 2)))
    linarith
  linarith

private lemma exp_neg_two_le : Real.exp (-2 : ℝ) ≤ 1 / 5 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hpow : (3 / 2 : ℝ) ^ 4 ≤ Real.exp 2 := by
    have h2 : (3 / 2 : ℝ) ^ 4 ≤ Real.exp (1 / 2 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) h1 4
    have h3 : Real.exp (1 / 2 : ℝ) ^ 4 = Real.exp 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have h5 : (5 : ℝ) ≤ Real.exp 2 := by
    have hnum : (5 : ℝ) ≤ (3 / 2 : ℝ) ^ 4 := by norm_num
    linarith
  have hmul : Real.exp (-2 : ℝ) * Real.exp 2 = 1 := by
    rw [← Real.exp_add]; norm_num
  have h5_mul : 5 * Real.exp (-2 : ℝ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h5 (le_of_lt (Real.exp_pos (-2 : ℝ)))
    linarith
  linarith

/-! ### 1. Algorithm 1 & Posterior-Mode Observations (`main.tex:358, 363–364, 384–387, 953`) -/

/-- For every Grover depth `m ≥ 1`, `cos ((2m + 1) θ)` has an interior zero in `(0, π / 2)`
(specifically `θ = π / (2 (2m + 1))`), so the noiseless power-law log-likelihood diverges inside
`(0, π / 2)` (`main.tex:358, 953`). -/
theorem powerLaw_loglik_zero_in_Ioo {m : ℕ} (hm : 1 ≤ m) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), Real.cos ((2 * (m : ℝ) + 1) * θ) = 0 := by
  refine ⟨Real.pi / (2 * (2 * (m : ℝ) + 1)), ?_, ?_⟩
  · have hm_pos : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    constructor
    · positivity
    · have hden : (2 : ℝ) < 2 * (2 * (m : ℝ) + 1) := by linarith
      exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) hden
  · have hM_ne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    have harg : (2 * (m : ℝ) + 1) * (Real.pi / (2 * (2 * (m : ℝ) + 1))) = Real.pi / 2 := by
      field_simp
    rw [harg, Real.cos_pi_div_two]

/-- Total-variation closeness to a Gaussian does NOT control an arbitrary posterior mode/argmax
(cf. Algorithm 1 line 364 and `main.tex:384–387`): for any `δ ∈ (0, 1)`, arbitrary offset
`M : ℝ`, mean `m`, and variance `v > 0`, there exists a probability measure `R` on `ℝ` with
`tvDist R (gaussianReal m v) ≤ δ` whose unique point mass (atomic mode) lies at `m + M`. -/
theorem tvDist_small_not_control_mode {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (M m : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ R : Measure ℝ, IsProbabilityMeasure R ∧
      tvDist R (gaussianReal m v) ≤ δ ∧
      R.real {m + M} = δ / 2 ∧
      ∀ x : ℝ, x ≠ m + M → R.real {x} = 0 := by
  set Q : Measure ℝ := gaussianReal m v
  set R : Measure ℝ :=
    ENNReal.ofReal (1 - δ / 2) • Q + ENNReal.ofReal (δ / 2) • Measure.dirac (m + M)
  have hQ_singleton : ∀ x : ℝ, Q {x} = 0 := by
    intro x
    rw [show Q = volume.withDensity (gaussianPDF m v) from gaussianReal_of_var_ne_zero m hv]
    exact (withDensity_apply_eq_zero' (measurable_gaussianPDF m v).aemeasurable).mpr
      (measure_mono_null Set.inter_subset_right Real.volume_singleton)
  have hR_prob : IsProbabilityMeasure R := by
    refine ⟨?_⟩
    simp only [R, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    norm_num
  have htv : tvDist R Q ≤ δ := by
    have hmut : (ENNReal.ofReal (δ / 2) • Measure.dirac (m + M)) ⟂ₘ Q := by
      refine ⟨{m + M}ᶜ, (measurableSet_singleton _).compl, ?_, ?_⟩
      · simp [Measure.dirac_apply' _ (measurableSet_singleton _).compl]
      · simp [hQ_singleton]
    have hfin1 : IsFiniteMeasure (ENNReal.ofReal (1 - δ / 2) • Q) := ⟨by simp⟩
    have hfin2 : IsFiniteMeasure (ENNReal.ofReal (δ / 2) • Measure.dirac (m + M)) := ⟨by simp⟩
    have h1 := tvDist_add_of_ac_of_mutuallySingular
      (μ := ENNReal.ofReal (1 - δ / 2) • Q)
      (μ' := ENNReal.ofReal (δ / 2) • Measure.dirac (m + M)) (ν := Q)
      (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _) hmut
    have hle : ENNReal.ofReal (1 - δ / 2) • Q ≤ Q := by
      intro s
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      calc ENNReal.ofReal (1 - δ / 2) * Q s ≤ 1 * Q s := by
            gcongr; exact ENNReal.ofReal_le_one.mpr (by linarith)
        _ = Q s := one_mul _
    have h2 : tvDist (ENNReal.ofReal (1 - δ / 2) • Q) Q = δ / 2 := by
      rw [tvDist_of_le hle, Measure.real_def, Measure.real_def]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one,
        ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - δ / 2)]
      ring
    have h3 : (ENNReal.ofReal (δ / 2) • Measure.dirac (m + M)).real Set.univ = δ / 2 := by
      rw [Measure.real_def]
      simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ δ / 2)]
    dsimp only [R]
    rw [h1, h2, h3]
    linarith
  refine ⟨R, hR_prob, htv, ?_, ?_⟩
  · rw [Measure.real_def]
    simp only [R, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hQ_singleton, mul_zero, zero_add, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ δ / 2)]
  · intro x hx
    rw [Measure.real_def]
    simp only [R, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hQ_singleton, mul_zero, zero_add, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hx)), mul_zero,
      ENNReal.toReal_zero]

/-! ### 2. Theorem 2.3 (`thm:Bvm_proof_of_MLE`, `main.tex:373–389`) & Non-Vacuity Witness -/

/-- A point `m : ℝ` is a posterior median of a probability measure `R` on `ℝ` if both closed
half-lines `(-∞, m]` and `[m, +∞)` have `R`-mass at least `1 / 2`. -/
def IsPosteriorMedian (R : Measure ℝ) (m : ℝ) : Prop :=
  1 / 2 ≤ R.real (Set.Iic m) ∧ 1 / 2 ≤ R.real (Set.Ici m)

/-- Every Gaussian `N(μ, v)` (`v > 0`) has its mean `μ` as a posterior median. -/
theorem isPosteriorMedian_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsPosteriorMedian (gaussianReal μ v) μ := by
  refine ⟨?_, ?_⟩
  · rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self μ hv]
  · rw [TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf μ hv, sub_self, zero_div,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]

/-- If a probability measure `R` on `ℝ` is within `L¹`/TV distance `δ` of `N(μ, v)` (`v > 0`)
and `cdf (gaussianReal 0 1) (-z) + δ < 1 / 2`, then EVERY posterior median `m̂` of `R`
satisfies `|m̂ - μ| ≤ z * √v`. -/
theorem posterior_median_dist_le_of_tvDist_gaussian {R : Measure ℝ} [IsProbabilityMeasure R]
    {μ δ z : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (htv : tvDist R (gaussianReal μ v) ≤ δ)
    (hgap : cdf (gaussianReal 0 1) (-z) + δ < 1 / 2)
    {mHat : ℝ} (hmed : IsPosteriorMedian R mHat) :
    |mHat - μ| ≤ z * Real.sqrt (v : ℝ) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsq_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
  rw [abs_le]
  constructor
  · by_contra hlt
    push Not at hlt
    have hsub : Set.Iic mHat ⊆ Set.Iic (μ - z * Real.sqrt (v : ℝ)) :=
      Set.Iic_subset_Iic.mpr (by linarith)
    have h1 : 1 / 2 ≤ R.real (Set.Iic (μ - z * Real.sqrt (v : ℝ))) :=
      hmed.1.trans (measureReal_mono hsub)
    have h2 := MeasureTheory.abs_measureReal_sub_le_tvDist (μ := R) (ν := gaussianReal μ v)
      (s := Set.Iic (μ - z * Real.sqrt (v : ℝ))) measurableSet_Iic
    have hQ : (gaussianReal μ v).real (Set.Iic (μ - z * Real.sqrt (v : ℝ))) =
        cdf (gaussianReal 0 1) (-z) := by
      rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv]
      congr 1; field_simp; ring
    rw [hQ] at h2
    have h3 : R.real (Set.Iic (μ - z * Real.sqrt (v : ℝ))) - cdf (gaussianReal 0 1) (-z) ≤ δ :=
      (le_abs_self _).trans (h2.trans htv)
    linarith
  · by_contra hgt
    push Not at hgt
    have hsub : Set.Ici mHat ⊆ Set.Ioi (μ + z * Real.sqrt (v : ℝ)) :=
      fun x hx ↦ lt_of_lt_of_le (by linarith) hx
    have h1 : 1 / 2 ≤ R.real (Set.Ioi (μ + z * Real.sqrt (v : ℝ))) :=
      hmed.2.trans (measureReal_mono hsub)
    have h2 := MeasureTheory.abs_measureReal_sub_le_tvDist (μ := R) (ν := gaussianReal μ v)
      (s := Set.Ioi (μ + z * Real.sqrt (v : ℝ))) measurableSet_Ioi
    have hQ : (gaussianReal μ v).real (Set.Ioi (μ + z * Real.sqrt (v : ℝ))) =
        cdf (gaussianReal 0 1) (-z) := by
      rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μ hv]
      congr 1; field_simp; ring
    rw [hQ] at h2
    have h3 : R.real (Set.Ioi (μ + z * Real.sqrt (v : ℝ))) - cdf (gaussianReal 0 1) (-z) ≤ δ :=
      (le_abs_self _).trans (h2.trans htv)
    linarith

/-- If a probability measure `R` on `ℝ` satisfies `tvDist R (gaussianReal μ v) ≤ δ` (`v > 0`),
then a sample drawn from `R` falls in `[μ - z √v, μ + z √v]` with probability at least
`1 - 2 exp(-z² / 2) - δ`. -/
theorem posterior_sample_accuracy_of_tvDist_gaussian {R : Measure ℝ} [IsProbabilityMeasure R]
    {μ δ z : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hz : 0 ≤ z)
    (htv : tvDist R (gaussianReal μ v) ≤ δ) :
    1 - 2 * Real.exp (-z ^ 2 / 2) - δ ≤
      R.real (Set.Icc (μ - z * Real.sqrt (v : ℝ)) (μ + z * Real.sqrt (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsq_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
  set I : Set ℝ := Set.Icc (μ - z * Real.sqrt (v : ℝ)) (μ + z * Real.sqrt (v : ℝ))
  have htv_I := MeasureTheory.abs_measureReal_sub_le_tvDist (μ := R) (ν := gaussianReal μ v)
    (s := I) measurableSet_Icc
  have hdiff : (gaussianReal μ v).real I - R.real I ≤ δ := by
    rw [abs_sub_comm] at htv_I
    exact (le_abs_self _).trans (htv_I.trans htv)
  have hcompl : (gaussianReal μ v).real Iᶜ ≤ 2 * Real.exp (-z ^ 2 / 2) := by
    have hsub : Iᶜ ⊆ {x : ℝ | z * Real.sqrt (v : ℝ) ≤ |x - μ|} := by
      intro x hx
      simp only [I, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
      simp only [Set.mem_ofPred_eq]
      rcases hx with h | h
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _)
    have h1 := measureReal_mono (μ := gaussianReal μ v) hsub
    have h2 := gaussianReal_two_sided_tail_le μ hv (mul_nonneg hz (le_of_lt hsq_pos))
    have hexp : -(z * Real.sqrt (v : ℝ)) ^ 2 / (2 * (v : ℝ)) = -z ^ 2 / 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hv_pos)]
      field_simp
    rw [hexp] at h2
    exact h1.trans h2
  have hQ_I : (gaussianReal μ v).real I = 1 - (gaussianReal μ v).real Iᶜ := by
    have h1 := measureReal_compl (μ := gaussianReal μ v) (s := I) measurableSet_Icc
    rw [probReal_univ] at h1
    linarith
  linarith

/-- Nonnegative inverse Fisher variance for the power-law schedule, packaged as `ℝ≥0`. -/
noncomputable def powerLawInvFisherNNReal (β ε : ℝ) (Nshot : ℕ) (θstar : ℝ) : ℝ≥0 :=
  Real.toNNReal (1 / powerLawFisherInfo β (powerLawRounds β ε) Nshot (Real.cos θstar ^ 2))

/-- **Theorem 2.3 (`thm:Bvm_proof_of_MLE`, `main.tex:373–389`, corrected MLE-centered BvM form)**:
For any power-law exponent `β ∈ (0, 1]`, true angle `θ* ∈ (0, π / 2)` (`α* = cos² θ*`), small
target accuracy `ε ∈ (0, 1]` with `log(1/ε) ≤ ε^{-2β}`, and shot count `Nshot ≥ ⌈25 / (4 β)⌉`:
1. The power-law schedule attains maximum depth `D = Θ(ε^{-(1-β)})`, total oracle calls
   `N = Θ(Nshot ε^{-(1+β)})`, and tradeoff `N D = O(Nshot ε^{-2})`.
2. Under any observation law `P` where the corrected MLE-centered Bernstein–von Mises approximation
   holds with `P[tvDist(R, N(α̂, I_f⁻¹)) > 1/4] ≤ p_bvm` and MLE concentration
   `P[|α̂ - α*| > 3 / √I_f] ≤ p_mle` with `p_bvm + p_mle ≤ 1/10`, EVERY posterior median estimator
   `αMed` achieves `|αMed - α*| ≤ ε` with probability at least `9 / 10`. -/
theorem powerLawAE_median_accuracy_of_bvm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {β θstar ε p_mle p_bvm : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hθ0 : 0 < θstar) (hθ1 : θstar < Real.pi / 2)
    (hε0 : 0 < ε) (hε_small : Real.log (1 / ε) ≤ ε ^ (-(2 * β))) (hε1 : ε ≤ 1)
    {Nshot : ℕ} (hNshot : 25 / (4 * β) ≤ (Nshot : ℝ))
    (αHat αMed : Ω → ℝ) (R : Ω → Measure ℝ)
    (hR_prob : ∀ ω, IsProbabilityMeasure (R ω))
    (hmed : ∀ ω, IsPosteriorMedian (R ω) (αMed ω))
    (hp_sum : p_mle + p_bvm ≤ 1 / 10)
    (h_mle : P.real {ω | 3 * Real.sqrt (1 / powerLawFisherInfo β (powerLawRounds β ε) Nshot
      (Real.cos θstar ^ 2)) < |αHat ω - Real.cos θstar ^ 2|} ≤ p_mle)
    (h_bvm : P.real {ω | 1 / 4 < tvDist (R ω)
      (gaussianReal (αHat ω) (powerLawInvFisherNNReal β ε Nshot θstar))} ≤ p_bvm)
    (hgood_meas : MeasurableSet {ω | |αMed ω - Real.cos θstar ^ 2| ≤ ε}) :
    let αstar := Real.cos θstar ^ 2
    let K := powerLawRounds β ε
    let D := (powerLawMaxDepth β K : ℝ)
    let N := (powerLawTotalCalls β K Nshot : ℝ)
    9 / 10 ≤ P.real {ω | |αMed ω - αstar| ≤ ε} ∧
    ε ^ (-(1 - β)) ≤ D ∧
    D ≤ 3 * (2 : ℝ) ^ ((1 - β) / (2 * β)) * ε ^ (-(1 - β)) ∧
    N ≤ 3 * (Nshot : ℝ) * (2 * β / (1 + β)) *
        (3 : ℝ) ^ ((1 + β) / (2 * β)) * ε ^ (-(1 + β)) ∧
    N * D ≤ 9 * (Nshot : ℝ) * (2 * β / (1 + β)) *
        (2 : ℝ) ^ ((1 - β) / (2 * β)) * (3 : ℝ) ^ ((1 + β) / (2 * β)) * ε ^ (-2 : ℝ) := by
  intro αstar K D N
  have hα := cos_sq_mem_Ioo_of_angle hθ0 hθ1
  have htr := powerLaw_tradeoff_small_eps hβ0 hβ1 hε0 hε_small hε1 Nshot hα.1 hα.2
  set I : ℝ := powerLawFisherInfo β K Nshot αstar
  have hNshot_pos : (0 : ℝ) < (Nshot : ℝ) := lt_of_lt_of_le (by positivity) hNshot
  have hα_prod_pos : 0 < αstar * (1 - αstar) := mul_pos hα.1 (by linarith)
  have hα_prod_le : αstar * (1 - αstar) ≤ 1 / 4 := by nlinarith [sq_nonneg (αstar - 1 / 2)]
  have hI_ge : 25 * ε ^ (-2 : ℝ) ≤ I := by
    have h1 : (25 / (4 * β)) / (1 / 4) * (β * ε ^ (-2 : ℝ)) = 25 * ε ^ (-2 : ℝ) := by
      field_simp
    have h2 : (25 / (4 * β)) / (1 / 4) ≤ (Nshot : ℝ) / (αstar * (1 - αstar)) := by
      exact (div_le_div_of_nonneg_right hNshot (by norm_num)).trans
        (div_le_div_of_nonneg_left (le_of_lt hNshot_pos) hα_prod_pos hα_prod_le)
    have h3 : (25 / (4 * β)) / (1 / 4) * (β * ε ^ (-2 : ℝ)) ≤
        (Nshot : ℝ) / (αstar * (1 - αstar)) * (β * ε ^ (-2 : ℝ)) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith [htr.2.2.2.2.2]
  have hI_pos : 0 < I := lt_of_lt_of_le (by positivity) hI_ge
  set v : ℝ≥0 := powerLawInvFisherNNReal β ε Nshot θstar
  have hv_coe : (v : ℝ) = 1 / I := Real.coe_toNNReal _ (le_of_lt (div_pos one_pos hI_pos))
  have hv_ne : v ≠ 0 := by
    intro h; have h0 : (v : ℝ) = 0 := by simp [h]
    rw [hv_coe] at h0; exact (div_pos one_pos hI_pos).ne' h0
  have h5σ_le : 5 * Real.sqrt (1 / I) ≤ ε := by
    have hε2 : ε ^ (-2 : ℝ) = 1 / ε ^ 2 := by
      rw [Real.rpow_neg (le_of_lt hε0), one_div]; norm_cast
    have hI_ge' : 25 / ε ^ 2 ≤ I := by rw [hε2, mul_one_div] at hI_ge; exact hI_ge
    have hinv_le : 1 / I ≤ (ε / 5) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hI_pos (by positivity)]
      have hmul := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hI_ge'
      linarith
    have hsq : Real.sqrt (1 / I) ≤ ε / 5 := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, hinv_le⟩
    linarith
  have hgap : cdf (gaussianReal 0 1) (-2) + 1 / 4 < 1 / 2 := by
    have h1 : cdf (gaussianReal 0 1) (-2) ≤ Real.exp (-2 ^ 2 / 2) :=
      cdf_gaussianReal_neg_le_exp (by norm_num)
    have h2 : (-2 ^ 2 / 2 : ℝ) = -2 := by norm_num
    rw [h2] at h1
    linarith [exp_neg_two_le]
  set B₁ : Set Ω := {ω | 3 * Real.sqrt (1 / I) < |αHat ω - αstar|}
  set B₂ : Set Ω := {ω | 1 / 4 < tvDist (R ω) (gaussianReal (αHat ω) v)}
  have hcompl_sub : {ω | |αMed ω - αstar| ≤ ε}ᶜ ⊆ B₁ ∪ B₂ := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or, B₁, B₂, Set.mem_ofPred_eq, not_lt] at hnot
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    have := hR_prob ω
    have hmed_dist := posterior_median_dist_le_of_tvDist_gaussian hv_ne hnot.2 hgap (hmed ω)
    have htri : |αMed ω - αstar| ≤ |αMed ω - αHat ω| + |αHat ω - αstar| := by
      calc |αMed ω - αstar| = |(αMed ω - αHat ω) + (αHat ω - αstar)| := by ring_nf
        _ ≤ |αMed ω - αHat ω| + |αHat ω - αstar| := abs_add_le _ _
    rw [hv_coe] at hmed_dist
    linarith
  have hbad_le : P.real {ω | |αMed ω - αstar| ≤ ε}ᶜ ≤ 1 / 10 := by
    calc P.real {ω | |αMed ω - αstar| ≤ ε}ᶜ
        ≤ P.real (B₁ ∪ B₂) := measureReal_mono hcompl_sub
      _ ≤ P.real B₁ + P.real B₂ := measureReal_union_le B₁ B₂
      _ ≤ p_mle + p_bvm := add_le_add h_mle h_bvm
      _ ≤ 1 / 10 := hp_sum
  have hgood : 9 / 10 ≤ P.real {ω | |αMed ω - αstar| ≤ ε} := by
    rw [measureReal_compl hgood_meas, probReal_univ] at hbad_le
    linarith
  exact ⟨hgood, htr.1, htr.2.1, htr.2.2.2.1, htr.2.2.2.2.1⟩

/-- **Theorem 2.3 (`thm:Bvm_proof_of_MLE`, `main.tex:384–387`, posterior-sample & median bound
under the paper's conditional Gaussian-TV event)**:
When `tvDist (R ω) (gaussianReal α* (1 / I_f(α*))) ≤ 1 / 20` holds except on a bad event of
probability at most `1 / 20` and `Nshot ≥ 9 / (4 β)` (so `3 / √I_f(α*) ≤ ε`), then:
1. With `P`-probability at least `19 / 20`, a random sample drawn from the posterior `R ω` falls in
   `[α* - ε, α* + ε]` with posterior probability at least `9 / 10` (since
   `1 - 2 exp(-9/2) - 1/20 ≥ 1 - 2/45 - 1/20 > 9/10`).
2. Any measurable posterior median `αMed` satisfies `|αMed ω - α*| ≤ ε` with `P`-probability at
   least `19 / 20` (in particular, `≥ 9 / 10`). -/
theorem powerLawAE_sample_accuracy_of_bvm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {β θstar ε : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hθ0 : 0 < θstar) (hθ1 : θstar < Real.pi / 2)
    (hε0 : 0 < ε) (hε_small : Real.log (1 / ε) ≤ ε ^ (-(2 * β))) (hε1 : ε ≤ 1)
    {Nshot : ℕ} (hNshot : 9 / (4 * β) ≤ (Nshot : ℝ))
    (R : Ω → Measure ℝ) (hR_prob : ∀ ω, IsProbabilityMeasure (R ω))
    (αMed : Ω → ℝ) (hmed : ∀ ω, IsPosteriorMedian (R ω) (αMed ω))
    (h_bvm : P.real {ω | 1 / 20 < tvDist (R ω)
      (gaussianReal (Real.cos θstar ^ 2) (powerLawInvFisherNNReal β ε Nshot θstar))} ≤ 1 / 20)
    (hsamp_meas : MeasurableSet
      {ω | 9 / 10 ≤ (R ω).real (Set.Icc (Real.cos θstar ^ 2 - ε) (Real.cos θstar ^ 2 + ε))})
    (hmed_meas : MeasurableSet {ω | |αMed ω - Real.cos θstar ^ 2| ≤ ε}) :
    let αstar := Real.cos θstar ^ 2
    19 / 20 ≤ P.real {ω | 9 / 10 ≤ (R ω).real (Set.Icc (αstar - ε) (αstar + ε))} ∧
    19 / 20 ≤ P.real {ω | |αMed ω - αstar| ≤ ε} := by
  intro αstar
  set I : ℝ := powerLawFisherInfo β (powerLawRounds β ε) Nshot αstar
  have hα := cos_sq_mem_Ioo_of_angle hθ0 hθ1
  have htr := powerLaw_tradeoff_small_eps hβ0 hβ1 hε0 hε_small hε1 Nshot hα.1 hα.2
  have hNshot_pos : (0 : ℝ) < (Nshot : ℝ) := lt_of_lt_of_le (by positivity) hNshot
  have hα_prod_pos : 0 < αstar * (1 - αstar) := mul_pos hα.1 (by linarith)
  have hα_prod_le : αstar * (1 - αstar) ≤ 1 / 4 := by nlinarith [sq_nonneg (αstar - 1 / 2)]
  have hI_ge : 9 * ε ^ (-2 : ℝ) ≤ I := by
    have h1 : (9 / (4 * β)) / (1 / 4) * (β * ε ^ (-2 : ℝ)) = 9 * ε ^ (-2 : ℝ) := by field_simp
    have h2 : (9 / (4 * β)) / (1 / 4) ≤ (Nshot : ℝ) / (αstar * (1 - αstar)) := by
      exact (div_le_div_of_nonneg_right hNshot (by norm_num)).trans
        (div_le_div_of_nonneg_left (le_of_lt hNshot_pos) hα_prod_pos hα_prod_le)
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ β * ε ^ (-2 : ℝ))
    linarith [htr.2.2.2.2.2]
  have hI_pos : 0 < I := lt_of_lt_of_le (by positivity) hI_ge
  set v : ℝ≥0 := powerLawInvFisherNNReal β ε Nshot θstar
  have hv_coe : (v : ℝ) = 1 / I := Real.coe_toNNReal _ (le_of_lt (div_pos one_pos hI_pos))
  have hv_ne : v ≠ 0 := by
    intro h; have h0 : (v : ℝ) = 0 := by simp [h]
    rw [hv_coe] at h0; exact (div_pos one_pos hI_pos).ne' h0
  have h3σ_le : 3 * Real.sqrt (v : ℝ) ≤ ε := by
    have hε2 : ε ^ (-2 : ℝ) = 1 / ε ^ 2 := by
      rw [Real.rpow_neg (le_of_lt hε0), one_div]; norm_cast
    have hI_ge' : 9 / ε ^ 2 ≤ I := by rw [hε2, mul_one_div] at hI_ge; exact hI_ge
    have hinv_le : 1 / I ≤ (ε / 3) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hI_pos (by positivity)]
      have hmul := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hI_ge'
      linarith
    have hsq : Real.sqrt (1 / I) ≤ ε / 3 := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, hinv_le⟩
    rw [hv_coe]; linarith
  set B : Set Ω := {ω | 1 / 20 < tvDist (R ω) (gaussianReal αstar v)}
  have hsub1 : {ω | 9 / 10 ≤ (R ω).real (Set.Icc (αstar - ε) (αstar + ε))}ᶜ ⊆ B := by
    intro ω hω
    by_contra hnot
    simp only [B, Set.mem_ofPred_eq, not_lt] at hnot
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    have := hR_prob ω
    have hs := posterior_sample_accuracy_of_tvDist_gaussian (R := R ω) hv_ne
      (by norm_num : (0 : ℝ) ≤ 3) hnot
    have hsub : Set.Icc (αstar - 3 * Real.sqrt (v : ℝ)) (αstar + 3 * Real.sqrt (v : ℝ)) ⊆
        Set.Icc (αstar - ε) (αstar + ε) :=
      Set.Icc_subset_Icc (by linarith) (by linarith)
    have hmono := measureReal_mono (μ := R ω) hsub
    have hnum : -(3 : ℝ) ^ 2 / 2 = -(9 : ℝ) / 2 := by norm_num
    rw [hnum] at hs
    linarith [exp_neg_nine_halves_le]
  have hsub2 : {ω | |αMed ω - αstar| ≤ ε}ᶜ ⊆ B := by
    intro ω hω
    by_contra hnot
    simp only [B, Set.mem_ofPred_eq, not_lt] at hnot
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    have := hR_prob ω
    have hgap : cdf (gaussianReal 0 1) (-2) + 1 / 20 < 1 / 2 := by
      have h1 := cdf_gaussianReal_neg_le_exp (z := 2) (by norm_num)
      have h2 : (-(2 : ℝ) ^ 2 / 2) = -2 := by norm_num
      rw [h2] at h1
      linarith [exp_neg_two_le]
    have hdist := posterior_median_dist_le_of_tvDist_gaussian (R := R ω) hv_ne hnot hgap (hmed ω)
    have hsq_nn : 0 ≤ Real.sqrt (v : ℝ) := Real.sqrt_nonneg _
    linarith
  constructor
  · have hbad : P.real {ω | 9 / 10 ≤ (R ω).real (Set.Icc (αstar - ε) (αstar + ε))}ᶜ ≤ 1 / 20 :=
      (measureReal_mono hsub1).trans h_bvm
    rw [measureReal_compl hsamp_meas, probReal_univ] at hbad
    linarith
  · have hbad : P.real {ω | |αMed ω - αstar| ≤ ε}ᶜ ≤ 1 / 20 :=
      (measureReal_mono hsub2).trans h_bvm
    rw [measureReal_compl hmed_meas, probReal_univ] at hbad
    linarith

/-- **Unconditional non-vacuity witness for the MLE-centered BvM hypotheses**:
For `n = 100` i.i.d. observations from the 1D Gaussian location model at `α* = 1 / 2` with `N(0, 1)`
prior, all hypotheses of the MLE-centered BvM accuracy theorem hold simultaneously and
unconditionally:
- the model satisfies all nine Appendix A regularity conditions (`BvMRegularity`),
- `P[|S_n / n - 1/2| > 3 / √n] ≤ 1 / 20`,
- `P[tvDist(R_n, N(S_n / n, 1/n)) > 1 / 4] ≤ 1 / 20`,
- and the exact posterior median `S_n / (n + 1)` achieves `|S_n / (n + 1) - 1/2| ≤ 5 / √100 = 1/2`
  with probability at least `9 / 10`. -/
theorem gaussianLocationModel_bvm_nonvacuity_witness :
    let n : ℕ := 100
    let αstar : ℝ := 1 / 2
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal αstar 1
    let v : ℝ≥0 := ⟨1 / (n : ℝ), by positivity⟩
    let αHat : (Fin n → ℝ) → ℝ := fun X ↦ (∑ i : Fin n, X i) / (n : ℝ)
    let R : (Fin n → ℝ) → Measure ℝ :=
      bayesPosterior (gaussianPDFReal 0 1) gaussianLocationDensity
    let αMed : (Fin n → ℝ) → ℝ := fun X ↦ (∑ i : Fin n, X i) / ((n : ℝ) + 1)
    BvMRegularity (volume : Measure ℝ) Set.univ
      gaussianLocationDensity (gaussianPDFReal 0 1) 2 ∧
    (∀ X, IsProbabilityMeasure (R X)) ∧
    (∀ X, IsPosteriorMedian (R X) (αMed X)) ∧
    P.real {X | 3 * Real.sqrt (1 / (n : ℝ)) < |αHat X - αstar|} ≤ 1 / 20 ∧
    P.real {X | 1 / 4 < tvDist (R X) (gaussianReal (αHat X) v)} ≤ 1 / 20 ∧
    9 / 10 ≤ P.real {X | |αMed X - αstar| ≤ 1 / 2} := by
  intro n αstar P v αHat R αMed
  have hn1 : 1 ≤ n := by decide
  have hreg := gaussianLocationModel_satisfies_BvMRegularity
  have hR_prob : ∀ X, IsProbabilityMeasure (R X) := fun X ↦ by
    dsimp only [R]
    rw [gaussianLocation_bayesPosterior_eq X]
    exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have hmed : ∀ X, IsPosteriorMedian (R X) (αMed X) := fun X ↦ by
    dsimp only [R, αMed]
    rw [gaussianLocation_bayesPosterior_eq X]
    have hv1 : (⟨1 / ((n : ℝ) + 1), by positivity⟩ : ℝ≥0) ≠ 0 := by
      intro h
      have h0 := congrArg NNReal.toReal h
      change 1 / ((n : ℝ) + 1) = 0 at h0
      norm_num [n] at h0
    exact isPosteriorMedian_gaussianReal _ hv1
  have h_mle : P.real {X | 3 * Real.sqrt (1 / (n : ℝ)) < |αHat X - αstar|} ≤ 1 / 20 := by
    have hlaw := hasLaw_sum_pi_gaussianReal αstar 1 n
    have hmeas : Measurable (fun X : Fin n → ℝ ↦ ∑ i : Fin n, X i) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    have hsub : {X : Fin n → ℝ | 3 * Real.sqrt (1 / (n : ℝ)) < |αHat X - αstar|} ⊆
        {X : Fin n → ℝ | 3 * Real.sqrt (n : ℝ) ≤ |(∑ i : Fin n, X i) - (n : ℝ) * αstar|} := by
      intro X hX
      simp only [Set.mem_ofPred_eq, αHat] at hX ⊢
      have hn_pos : (0 : ℝ) < (n : ℝ) := by norm_num [n]
      have hrew : |(∑ i : Fin n, X i) / (n : ℝ) - αstar| =
          |(∑ i : Fin n, X i) - (n : ℝ) * αstar| / (n : ℝ) := by
        rw [show (∑ i : Fin n, X i) / (n : ℝ) - αstar =
            ((∑ i : Fin n, X i) - (n : ℝ) * αstar) / (n : ℝ) by field_simp,
          abs_div, abs_of_pos hn_pos]
      rw [hrew] at hX
      have hsq : 3 * Real.sqrt (1 / (n : ℝ)) * (n : ℝ) = 3 * Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
        have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hmul : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt (le_of_lt hn_pos)
        field_simp; linarith [hmul]
      have hlt := (lt_div_iff₀ hn_pos).mp hX
      rw [hsq] at hlt
      exact le_of_lt hlt
    have hmono := measureReal_mono (μ := P) hsub
    have htail_eq : P.real {X : Fin n → ℝ |
        3 * Real.sqrt (n : ℝ) ≤ |(∑ i : Fin n, X i) - (n : ℝ) * αstar|} =
        (gaussianReal ((n : ℝ) * αstar) (n : ℝ≥0)).real
          {s : ℝ | 3 * Real.sqrt (n : ℝ) ≤ |s - (n : ℝ) * αstar|} := by
      have hmeas_set : MeasurableSet {s : ℝ | 3 * Real.sqrt (n : ℝ) ≤ |s - (n : ℝ) * αstar|} :=
        measurableSet_le measurable_const (by fun_prop)
      have h1 := hlaw.map_eq
      simp only [mul_one] at h1
      change P.real ((fun X : Fin n → ℝ ↦ ∑ i : Fin n, X i) ⁻¹'
        {s : ℝ | 3 * Real.sqrt (n : ℝ) ≤ |s - (n : ℝ) * αstar|}) = _
      rw [← h1, Measure.real_def, Measure.real_def, Measure.map_apply hmeas hmeas_set]
    rw [htail_eq] at hmono
    have hn_ne : (n : ℝ≥0) ≠ 0 := by norm_num [n]
    have htail := gaussianReal_two_sided_tail_le ((n : ℝ) * αstar) hn_ne
      (t := 3 * Real.sqrt (n : ℝ)) (by positivity)
    have hexp : -(3 * Real.sqrt (n : ℝ)) ^ 2 / (2 * ((n : ℝ≥0) : ℝ)) = -(9 : ℝ) / 2 := by
      simp only [NNReal.coe_natCast, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hn_ne' : (n : ℝ) ≠ 0 := by norm_num [n]
      field_simp; ring
    rw [hexp] at htail
    have hnum : 2 * Real.exp (-(9 : ℝ) / 2) ≤ 1 / 20 := by linarith [exp_neg_nine_halves_le]
    exact (hmono.trans htail).trans hnum
  have h_bvm : P.real {X | 1 / 4 < tvDist (R X) (gaussianReal (αHat X) v)} ≤ 1 / 20 := by
    have h1 := gaussianLocation_bvm_mle_centered αstar hn1
    have hnum_eq : (|αstar| + 2) / Real.sqrt (n : ℝ) = 1 / 4 := by
      have hsqrt100 : Real.sqrt (n : ℝ) = 10 := by
        have hcast : (n : ℝ) = 10 ^ 2 := by norm_num [n]
        rw [hcast, Real.sqrt_sq (by norm_num)]
      rw [hsqrt100]; dsimp only [αstar]; norm_num
    rw [hnum_eq] at h1
    have hexp50 : 2 * Real.exp (-(n : ℝ) / 2) ≤ 1 / 20 := by
      have hle : Real.exp (-(n : ℝ) / 2) ≤ Real.exp (-(9 : ℝ) / 2) :=
        Real.exp_le_exp.mpr (by norm_num [n])
      linarith [exp_neg_nine_halves_le]
    exact h1.trans hexp50
  have hgood : 9 / 10 ≤ P.real {X | |αMed X - αstar| ≤ 1 / 2} := by
    have hgood_meas : MeasurableSet {X : Fin n → ℝ | |αMed X - αstar| ≤ 1 / 2} :=
      measurableSet_le (by
        have hcont : Continuous (fun X : Fin n → ℝ ↦ |αMed X - αstar|) := by
          dsimp only [αMed]; fun_prop
        exact hcont.measurable) measurable_const
    have hgap : cdf (gaussianReal 0 1) (-2) + 1 / 4 < 1 / 2 := by
      have h1 := cdf_gaussianReal_neg_le_exp (z := 2) (by norm_num)
      have h2 : (-(2 : ℝ) ^ 2 / 2) = -2 := by norm_num
      rw [h2] at h1
      linarith [exp_neg_two_le]
    have hv_coe : (v : ℝ) = 1 / (n : ℝ) := rfl
    have hv_ne : v ≠ 0 := by
      intro h; have h0 : (v : ℝ) = 0 := by simp [h]
      rw [hv_coe] at h0; norm_num [n] at h0
    set B₁ : Set (Fin n → ℝ) := {X | 3 * Real.sqrt (1 / (n : ℝ)) < |αHat X - αstar|}
    set B₂ : Set (Fin n → ℝ) := {X | 1 / 4 < tvDist (R X) (gaussianReal (αHat X) v)}
    have hcompl_sub : {X : Fin n → ℝ | |αMed X - αstar| ≤ 1 / 2}ᶜ ⊆ B₁ ∪ B₂ := by
      intro X hX
      by_contra hnot
      simp only [Set.mem_union, not_or, B₁, B₂, Set.mem_ofPred_eq, not_lt] at hnot
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hX
      have := hR_prob X
      have hmd := posterior_median_dist_le_of_tvDist_gaussian hv_ne hnot.2 hgap (hmed X)
      have htri : |αMed X - αstar| ≤ |αMed X - αHat X| + |αHat X - αstar| := by
        calc |αMed X - αstar| = |(αMed X - αHat X) + (αHat X - αstar)| := by ring_nf
          _ ≤ |αMed X - αHat X| + |αHat X - αstar| := abs_add_le _ _
      have hsqrt_inv : Real.sqrt (1 / (n : ℝ)) = 1 / 10 := by
        have hcast : 1 / (n : ℝ) = (1 / 10 : ℝ) ^ 2 := by norm_num [n]
        rw [hcast, Real.sqrt_sq (by norm_num)]
      rw [hv_coe, hsqrt_inv] at hmd
      rw [hsqrt_inv] at hnot
      linarith
    have hbad : P.real {X : Fin n → ℝ | |αMed X - αstar| ≤ 1 / 2}ᶜ ≤ 1 / 10 := by
      calc P.real {X : Fin n → ℝ | |αMed X - αstar| ≤ 1 / 2}ᶜ
          ≤ P.real (B₁ ∪ B₂) := measureReal_mono hcompl_sub
        _ ≤ P.real B₁ + P.real B₂ := measureReal_union_le B₁ B₂
        _ ≤ 1 / 20 + 1 / 20 := add_le_add h_mle h_bvm
        _ = 1 / 10 := by norm_num
    rw [measureReal_compl hgood_meas, probReal_univ] at hbad
    linarith
  exact ⟨hreg, hR_prob, hmed, h_mle, h_bvm, hgood⟩

end Papers.arxiv_2012_03348
