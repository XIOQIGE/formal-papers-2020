module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Mikhail Lifshits, "On the
   distribution of the last exit time over a slowly growing linear boundary for a Gaussian
   process", arXiv:2012.03222 (v1), https://arxiv.org/abs/2012.03222. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.StationaryGaussian
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2012_03222.BlockBounds
public import Papers.arxiv_2012_03222.Defs
public import Papers.arxiv_2012_03222.LaplaceSum

import PaperLib.Probability.ExtremeValue.PickandsGridWindow
import PaperLib.Probability.ExtremeValue.PickandsPiterbarg
import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.Gaussian.Slepian
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! # Slepian Comparison Bounds for the Covering Long-Block Event $E_1$

This module establishes the Slepian comparison upper and lower bounds for $1 - \mathbb{P}(E_1)$
in Section 2.1 of Karagodin and Lifshits (`arXiv:2012.03222`, `main.tex:456-701`):

- `eventually_one_sub_eventE1_le`: Slepian comparison upper bound on $1 - \mathbb{P}(E_1)$ via
  the mixed independent-block process $Z(t) = \sqrt{1 - \delta^2}\,\widetilde{Y}(t) + \delta\xi$
  and the difference of two Laplace-type sums.
- `eventually_le_one_sub_eventE1`: Slepian comparison lower bound on $1 - \mathbb{P}(E_1)$ via
  the independent-noise block process $\widetilde{Y}_1(t) = \widetilde{Y}(t) + \delta\xi_i$ and
  the choice of block length $\ell$ and upper cutoff $R$.
- `tendsto_one_sub_eventE1`: exact double-exponential convergence
  $1 - \mathbb{P}(E_1) \to \exp(-c e^{-r})$ at unit scale ($v = Q = 1$).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_03222

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Real Set Topology

public section

/-! ## Elementary Measure, Supremum, and Product-Exponential Helpers -/

private noncomputable def laplaceSumTail (α θ a b ε : ℝ) : ℝ :=
  ∑' i : ℤ, if θ ≤ a * (i : ℝ) + b then
      ((a * (i : ℝ) + b) * ε) ^ (2 / α - 1) * Real.exp (-((a * (i : ℝ) + b) * ε) ^ 2 / 2)
    else 0

private lemma sSup_image_affine {K : Set ℝ} (hK : IsCompact K) (hK_ne : K.Nonempty)
    {f : ℝ → ℝ} (hf : ContinuousOn f K) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    sSup ((fun t ↦ a * f t + b) '' K) = a * sSup (f '' K) + b := by
  have hbdd_f : BddAbove (f '' K) := (hK.image_of_continuousOn hf).bddAbove
  have hbdd_af : BddAbove ((fun t ↦ a * f t + b) '' K) :=
    (hK.image_of_continuousOn ((continuousOn_const.mul hf).add continuousOn_const)).bddAbove
  refine le_antisymm ?_ ?_
  · refine csSup_le (hK_ne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have hle : f t ≤ sSup (f '' K) := le_csSup hbdd_f ⟨t, ht, rfl⟩
    nlinarith
  · have hle : sSup (f '' K) ≤ (sSup ((fun t ↦ a * f t + b) '' K) - b) / a := by
      refine csSup_le (hK_ne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1 : a * f t + b ≤ sSup ((fun t ↦ a * f t + b) '' K) :=
        le_csSup hbdd_af ⟨t, ht, rfl⟩
      rw [le_div_iff₀ ha]
      linarith
    have hmul := (le_div_iff₀ ha).mp hle
    linarith

private lemma aemeasurable_sSup_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    {a b : ℝ} (hab : a ≤ b) :
    AEMeasurable (fun ω ↦ sSup ((Y · ω) '' Set.Icc a b)) P := by
  let g : ℕ → Ω → ℝ := fun m ω ↦
    Finset.univ.sup' Finset.univ_nonempty fun j : Fin (2 ^ m + 1) ↦
      Y (dyadicGridPoint a b m j) ω
  have hg_meas (m : ℕ) : AEMeasurable (g m) P := by
    have hvec : AEMeasurable (fun ω (j : Fin (2 ^ m + 1)) ↦ Y (dyadicGridPoint a b m j) ω) P :=
      AEMeasurable.of_eval fun j ↦ hY.aemeasurable (dyadicGridPoint a b m j)
    have hcont : Continuous fun x : Fin (2 ^ m + 1) → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty x := by
      have hfin : ∀ (s : Finset (Fin (2 ^ m + 1))) (hs : s.Nonempty),
          Continuous fun x : Fin (2 ^ m + 1) → ℝ ↦ s.sup' hs x := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
        | @insert c t _ ih =>
          intro hs
          by_cases ht : t.Nonempty
          · have heq : (fun x : Fin (2 ^ m + 1) → ℝ ↦ (insert c t).sup' hs x) =
                fun x ↦ max (x c) (t.sup' ht x) := funext fun _ ↦ Finset.sup'_insert ht _
            rw [heq]
            exact (continuous_apply c).max (ih ht)
          · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
            simpa using continuous_apply c
      exact hfin Finset.univ Finset.univ_nonempty
    exact hcont.measurable.comp_aemeasurable hvec
  refine aemeasurable_of_tendsto_metrizable_ae' hg_meas ?_
  filter_upwards [hY.ae_continuous] with ω hω
  have hmono : Monotone fun m : ℕ ↦ g m ω := fun _ _ hmn ↦
    dyadicGridPoint_mono_sup (Y · ω) hmn
  have hbdd : BddAbove (Set.range fun m : ℕ ↦ g m ω) := by
    refine ⟨sSup ((Y · ω) '' Set.Icc a b), ?_⟩
    rintro _ ⟨m, rfl⟩
    have hbdd_I : BddAbove ((Y · ω) '' Set.Icc a b) :=
      (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
    exact Finset.sup'_le _ _ fun j _ ↦
      le_csSup hbdd_I ⟨dyadicGridPoint a b m j, dyadicGridPoint_mem_Icc hab m j, rfl⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  rwa [← sSup_image_Icc_eq_iSup_dyadicGridPoint hab hω.continuousOn] at hlim

private lemma nullMeasurableSet_blockMaxLong_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    {ℓ s : ℝ} (hℓ : 0 ≤ ℓ) (i : ℤ) (x : ℝ) :
    NullMeasurableSet {ω | x ≤ blockMaxLong Y ℓ s i ω} P := by
  have hab : (ℓ + s) * (i : ℝ) ≤ (ℓ + s) * (i : ℝ) + ℓ := by linarith
  exact (aemeasurable_sSup_Icc hY hab).nullMeasurableSet_preimage measurableSet_Ici

private lemma nullMeasurableSet_eventE1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    {ℓ s τ σ ε : ℝ} (hℓ : 0 ≤ ℓ) :
    NullMeasurableSet (eventE1 Y ℓ s τ σ ε) P := by
  rw [eventE1_def]
  exact NullMeasurableSet.biUnion (finsetI1 ℓ s τ σ).countable_toSet fun i _ ↦
    nullMeasurableSet_blockMaxLong_ge hY hℓ i _

private lemma measureReal_mono_ae_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s t : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ t) :
    P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top P t) (measure_mono_ae h)

private lemma prod_one_sub_le_exp_neg_sum {S : Finset ℤ} {p : ℤ → ℝ}
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) :
    ∏ i ∈ S, (1 - p i) ≤ Real.exp (-∑ i ∈ S, p i) := by
  have h1 : ∏ i ∈ S, (1 - p i) ≤ ∏ i ∈ S, Real.exp (-p i) :=
    Finset.prod_le_prod₀ (fun i hi ↦ by linarith [(hp i hi).2]) fun i hi ↦ by
      linarith [Real.add_one_le_exp (-p i)]
  refine h1.trans_eq ?_
  rw [← Real.exp_sum, Finset.sum_neg_distrib]

private lemma exp_neg_mul_sum_le_prod_one_sub {S : Finset ℤ} {p : ℤ → ℝ} {m : ℝ}
    (hm : m < 1) (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ m) :
    Real.exp (-((1 - m)⁻¹ * ∑ i ∈ S, p i)) ≤ ∏ i ∈ S, (1 - p i) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i hi ↦ ?_
  obtain ⟨hp0, hpm⟩ := hp i hi
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  have h1p : 0 < 1 - p i := by linarith
  have hle_exp : 1 / (1 - p i) ≤ Real.exp (p i / (1 - p i)) := by
    have hrew : 1 / (1 - p i) = p i / (1 - p i) + 1 := by field_simp [h1p.ne']; ring
    rw [hrew]
    exact Real.add_one_le_exp _
  have hinv : Real.exp (-(p i / (1 - p i))) ≤ 1 - p i := by
    rw [Real.exp_neg]
    have h2 := inv_anti₀ (div_pos zero_lt_one h1p) hle_exp
    rwa [one_div, inv_inv] at h2
  have hmono : p i / (1 - p i) ≤ (1 - m)⁻¹ * p i := by
    rw [div_eq_mul_inv, mul_comm (1 - m)⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ h1m (by linarith)) hp0
  exact (Real.exp_le_exp.mpr (neg_le_neg hmono)).trans hinv

private lemma abs_cov_le_δParam_sq_of_ne_longInterval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) {ε : ℝ} (hL : 0 < -Real.log ε)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hs : 0 ≤ sParam ε)
    {i j : ℤ} (hij : i ≠ j) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ longInterval ℓ (sParam ε) i) (ht₂ : t₂ ∈ longInterval ℓ (sParam ε) j) :
    |ρ (t₁ - t₂)| ≤ (δParam ρ ε) ^ 2 := by
  have hsep : sParam ε ≤ |t₁ - t₂| := sep_longInterval hℓ hs hij ht₁ ht₂
  have hρ_abs : ρ (t₁ - t₂) = ρ |t₁ - t₂| := by
    rcases le_total 0 (t₁ - t₂) with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, hY.cov_even]
  rw [hρ_abs]
  exact abs_cov_le_δParam_sq hbd hL hsep

private lemma gaussianReal_Iic_neg_h_div_δ (ρ : ℝ → ℝ) (ε : ℝ) :
    (gaussianReal 0 1).real (Set.Iic (-hParam ρ ε * ε / δParam ρ ε)) = qParam ρ ε := by
  rw [show -hParam ρ ε * ε / δParam ρ ε = -(hParam ρ ε * ε / δParam ρ ε) by ring,
    ← cdf_eq_real, ← gaussianQ_eq_cdf_neg, qParam_apply]

private lemma tendsto_laplaceTailFun_div_of_asymp (p : ℝ) {θ φ : ℝ → ℝ}
    (hφε : Tendsto (fun ε ↦ φ ε * ε) (𝓝[>] 0) atTop)
    (hrat : Tendsto (fun ε ↦ θ ε / φ ε) (𝓝[>] 0) (𝓝 1))
    (hsq : Tendsto (fun ε ↦ (θ ε * ε) ^ 2 - (φ ε * ε) ^ 2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ laplaceTailFun p (θ ε * ε) / laplaceTailFun p (φ ε * ε))
      (𝓝[>] 0) (𝓝 1) := by
  have hpow : Tendsto (fun ε ↦ (θ ε / φ ε) ^ p) (𝓝[>] 0) (𝓝 1) := by
    have hc := Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)
    simpa [Function.comp_def] using hc.tendsto.comp hrat
  have hexp : Tendsto (fun ε ↦ Real.exp (-(((θ ε * ε) ^ 2 - (φ ε * ε) ^ 2) / 2)))
      (𝓝[>] 0) (𝓝 1) := by
    have harg : Tendsto (fun ε ↦ -(((θ ε * ε) ^ 2 - (φ ε * ε) ^ 2) / 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hsq.div_const 2).neg
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp harg
  have hprod : Tendsto
      (fun ε ↦ (θ ε / φ ε) ^ p * Real.exp (-(((θ ε * ε) ^ 2 - (φ ε * ε) ^ 2) / 2)))
      (𝓝[>] 0) (𝓝 1) := by
    simpa using hpow.mul hexp
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hφε.eventually (eventually_gt_atTop (0 : ℝ)),
    hrat.eventually (Ioi_mem_nhds zero_lt_one)] with ε _ hφε_pos hrat_pos
  have hφ_ne : φ ε ≠ 0 := fun h0 ↦ by simp [h0] at hφε_pos
  have hrew : θ ε * ε = (φ ε * ε) * (θ ε / φ ε) := by field_simp [hφ_ne]
  have hpow_eq : (θ ε * ε) ^ p / (φ ε * ε) ^ p = (θ ε / φ ε) ^ p := by
    rw [hrew, Real.mul_rpow hφε_pos.le hrat_pos.le,
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hφε_pos p).ne']
  have hexp_eq :
      Real.exp (-((θ ε * ε) ^ 2 / 2)) / Real.exp (-((φ ε * ε) ^ 2 / 2)) =
        Real.exp (-(((θ ε * ε) ^ 2 - (φ ε * ε) ^ 2) / 2)) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [laplaceTailFun_apply, laplaceTailFun_apply, mul_div_mul_comm, hpow_eq, hexp_eq]

/-! ## Parameter and Perturbed Laplace-Sum Asymptotics -/

private lemma tendsto_neg_log_sb :
    Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] (0 : ℝ)) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

private lemma tendsto_δParam_sq_zero {ρ : ℝ → ℝ} (hdec : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) :
    Tendsto (fun ε : ℝ ↦ (δParam ρ ε) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  refine ((tendsto_δParam_sq_mul_neg_log hdec hbd).div_atTop tendsto_neg_log_sb).congr' ?_
  filter_upwards [tendsto_neg_log_sb.eventually (eventually_gt_atTop (0 : ℝ))] with ε hL
  exact mul_div_cancel_right₀ _ hL.ne'

private lemma tendsto_sqrt_one_sub_δParam_sq {ρ : ℝ → ℝ} (hdec : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) :
    Tendsto (fun ε : ℝ ↦ Real.sqrt (1 - (δParam ρ ε) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun ε : ℝ ↦ 1 - (δParam ρ ε) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_δParam_sq_zero hdec hbd)
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h1

private lemma tendsto_ℓParam_atTop_sb (ρ : ℝ → ℝ) :
    Tendsto (ℓParam ρ) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_sParam_atTop
  filter_upwards [eventually_ℓParam_pos ρ,
    (tendsto_sParam_div_ℓParam ρ).eventually (Iio_mem_nhds zero_lt_one)] with ε hℓ hrat
  exact ((div_lt_one hℓ).mp hrat).le

private lemma tendsto_add_div_ℓParam_sb (ρ : ℝ → ℝ) :
    Tendsto (fun ε : ℝ ↦ (ℓParam ρ ε + sParam ε) / ℓParam ρ ε) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun ε : ℝ ↦ 1 + sParam ε / ℓParam ρ ε) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_sParam_div_ℓParam ρ)
  refine h1.congr' ?_
  filter_upwards [eventually_ℓParam_pos ρ] with ε hℓ
  rw [add_div, div_self hℓ.ne']

private lemma tendsto_ℓParam_div_tau_sb {ρ : ℝ → ℝ} (hdec : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) (α r : ℝ) :
    Tendsto (fun ε : ℝ ↦ ℓParam ρ ε / thresholdTau α 1 r ε) (𝓝[>] 0) (𝓝 0) := by
  have hnum : Tendsto
      (fun ε : ℝ ↦ (ε * Real.sqrt (-Real.log ε) * ℓParam ρ ε) * (-Real.log ε)⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_mul_sqrt_neg_log_mul_ℓParam hdec hbd).mul
      (tendsto_inv_atTop_zero.comp tendsto_neg_log_sb)
  have hden : Tendsto
      (fun ε : ℝ ↦
        (thresholdTau α 1 r ε / (ε⁻¹ * Real.sqrt (-2 * Real.log ε))) * Real.sqrt 2)
      (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
    simpa using (tau_asymp_one α r).mul_const (Real.sqrt 2)
  have hq := hnum.div hden (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [zero_div] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    tendsto_neg_log_sb.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_thresholdTau_pos α zero_lt_one r] with ε hε hL hτ
  set L : ℝ := -Real.log ε
  have hsqL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have h2L : Real.sqrt (-2 * Real.log ε) = Real.sqrt 2 * Real.sqrt L := by
    rw [show -2 * Real.log ε = 2 * L by dsimp only [L]; ring, Real.sqrt_mul (by norm_num)]
  dsimp only [Pi.div_apply]
  rw [h2L]
  change ε * Real.sqrt L * ℓParam ρ ε * L⁻¹ /
      (thresholdTau α 1 r ε / (ε⁻¹ * (Real.sqrt 2 * Real.sqrt L)) * Real.sqrt 2) =
    ℓParam ρ ε / thresholdTau α 1 r ε
  have hsqL2 : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hL.le
  field_simp [hε.ne', hL.ne', hτ.ne', hsqL, hsq2]
  rw [hsqL2]
  ring

private lemma tendsto_tau_mul_ℓParam_mul_sq_sb {ρ : ℝ → ℝ} (hdec : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) (α r : ℝ) :
    Tendsto (fun ε : ℝ ↦ thresholdTau α 1 r ε * ℓParam ρ ε * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hprod : Tendsto
      (fun ε : ℝ ↦
        (ε * Real.sqrt (-Real.log ε) * ℓParam ρ ε) *
          (thresholdTau α 1 r ε / (ε⁻¹ * Real.sqrt (-2 * Real.log ε))) * Real.sqrt 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_mul_sqrt_neg_log_mul_ℓParam hdec hbd).mul (tau_asymp_one α r)).mul_const
      (Real.sqrt 2)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    tendsto_neg_log_sb.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hL
  set L : ℝ := -Real.log ε
  have hsqL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have h2L : Real.sqrt (-2 * Real.log ε) = Real.sqrt 2 * Real.sqrt L := by
    rw [show -2 * Real.log ε = 2 * L by dsimp only [L]; ring, Real.sqrt_mul (by norm_num)]
  rw [h2L]
  change ε * Real.sqrt L * ℓParam ρ ε *
      (thresholdTau α 1 r ε / (ε⁻¹ * (Real.sqrt 2 * Real.sqrt L))) * Real.sqrt 2 =
    thresholdTau α 1 r ε * ℓParam ρ ε * ε ^ 2
  field_simp [hε.ne', hsqL, hsq2]

private lemma tendsto_hParam_div_tau {ρ : ℝ → ℝ} (hdec : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) (α r : ℝ) :
    Tendsto (fun ε : ℝ ↦ hParam ρ ε / thresholdTau α 1 r ε) (𝓝[>] 0) (𝓝 0) := by
  have hnum : Tendsto
      (fun ε : ℝ ↦
        (hParam ρ ε * ε * Real.sqrt (-2 * Real.log ε)) * (2 * (-Real.log ε))⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_hParam_mul_sqrt_neg_two_log hdec hbd).mul
      (tendsto_inv_atTop_zero.comp (tendsto_neg_log_sb.const_mul_atTop two_pos))
  have hq := hnum.div (tau_asymp_one α r) one_ne_zero
  rw [zero_div] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    tendsto_neg_log_sb.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_thresholdTau_pos α zero_lt_one r] with ε hε hL hτ
  set L2 : ℝ := -2 * Real.log ε
  have hL2 : 0 < L2 := by dsimp only [L2]; linarith
  have hsq : Real.sqrt L2 ≠ 0 := (Real.sqrt_pos.mpr hL2).ne'
  have hsq2 : (Real.sqrt L2) ^ 2 = L2 := Real.sq_sqrt hL2.le
  dsimp only [Pi.div_apply]
  rw [show 2 * -Real.log ε = L2 by dsimp only [L2]; ring]
  change hParam ρ ε * ε * Real.sqrt L2 * L2⁻¹ / (thresholdTau α 1 r ε / (ε⁻¹ * Real.sqrt L2)) =
    hParam ρ ε / thresholdTau α 1 r ε
  field_simp [hε.ne', hL2.ne', hτ.ne', hsq]
  rw [hsq2]

private lemma tendsto_tau_mul_hParam_mul_sq {ρ : ℝ → ℝ} (hdec : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) (α r : ℝ) :
    Tendsto (fun ε : ℝ ↦ thresholdTau α 1 r ε * hParam ρ ε * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hprod : Tendsto
      (fun ε : ℝ ↦
        (thresholdTau α 1 r ε / (ε⁻¹ * Real.sqrt (-2 * Real.log ε))) *
          (hParam ρ ε * ε * Real.sqrt (-2 * Real.log ε)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tau_asymp_one α r).mul (tendsto_hParam_mul_sqrt_neg_two_log hdec hbd)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    tendsto_neg_log_sb.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hL
  set L2 : ℝ := -2 * Real.log ε
  have hsq : Real.sqrt L2 ≠ 0 := (Real.sqrt_pos.mpr (by dsimp only [L2]; linarith)).ne'
  change thresholdTau α 1 r ε / (ε⁻¹ * Real.sqrt L2) * (hParam ρ ε * ε * Real.sqrt L2) =
    thresholdTau α 1 r ε * hParam ρ ε * ε ^ 2
  field_simp [hε.ne', hsq]

private lemma tendsto_tau_sq_mul_δParam_sq {ρ : ℝ → ℝ} (hdec : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) (α r : ℝ) :
    Tendsto (fun ε : ℝ ↦ (thresholdTau α 1 r ε * ε) ^ 2 * (δParam ρ ε) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hprod : Tendsto
      (fun ε : ℝ ↦
        2 * (thresholdTau α 1 r ε / (ε⁻¹ * Real.sqrt (-2 * Real.log ε))) ^ 2 *
          ((δParam ρ ε) ^ 2 * (-Real.log ε)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tau_asymp_one α r).pow 2).const_mul 2).mul
      (tendsto_δParam_sq_mul_neg_log hdec hbd)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    tendsto_neg_log_sb.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hL
  set L : ℝ := -Real.log ε
  have h2L : 0 < 2 * L := by linarith
  have hsq : Real.sqrt (2 * L) ≠ 0 := (Real.sqrt_pos.mpr h2L).ne'
  have hsq2 : (Real.sqrt (2 * L)) ^ 2 = 2 * L := Real.sq_sqrt h2L.le
  rw [show -2 * Real.log ε = 2 * L by dsimp only [L]; ring]
  change 2 * (thresholdTau α 1 r ε / (ε⁻¹ * Real.sqrt (2 * L))) ^ 2 *
      ((δParam ρ ε) ^ 2 * L) = (thresholdTau α 1 r ε * ε) ^ 2 * (δParam ρ ε) ^ 2
  field_simp [hε.ne', hsq]
  rw [hsq2]
  field_simp [hL.ne']

private lemma tendsto_pickands_laplace_sum_perturbed
    {ρ : ℝ → ℝ} {α L_lim : ℝ} {φ u d a b : ℝ → ℝ}
    (hφ_mul : Tendsto (fun ε ↦ φ ε * ε) (𝓝[>] 0) atTop)
    (hφ_lap : Tendsto
      (fun ε ↦ ε⁻¹ * (φ ε * ε) ^ (2 / α - 2) * Real.exp (-(φ ε * ε) ^ 2 / 2))
      (𝓝[>] 0) (𝓝 L_lim))
    (hu_div : Tendsto (fun ε ↦ u ε / φ ε) (𝓝[>] 0) (𝓝 0))
    (hφu : Tendsto (fun ε ↦ φ ε * u ε * ε ^ 2) (𝓝[>] 0) (𝓝 0))
    (hd_lim : Tendsto d (𝓝[>] 0) (𝓝 1))
    (hφ_d : Tendsto (fun ε ↦ (φ ε * ε) ^ 2 * (1 - (d ε) ^ 2)) (𝓝[>] 0) (𝓝 0))
    (ha_div : Tendsto (fun ε ↦ a ε / ℓParam ρ ε) (𝓝[>] 0) (𝓝 1))
    (hℓ_div : Tendsto (fun ε ↦ ℓParam ρ ε / φ ε) (𝓝[>] 0) (𝓝 0))
    (hφℓ : Tendsto (fun ε ↦ φ ε * ℓParam ρ ε * ε ^ 2) (𝓝[>] 0) (𝓝 0)) :
    let θ : ℝ → ℝ := fun ε ↦ (φ ε + u ε) / d ε
    Tendsto (fun ε ↦ θ ε * ε) (𝓝[>] 0) atTop ∧
      Tendsto (fun ε ↦ pickandsPiterbargRHS 1 1 α (ℓParam ρ ε) (θ ε * ε)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ pickandsPrefactor 1 α * ℓParam ρ ε * laplaceSumTail α (θ ε) (a ε) (b ε) ε)
        (𝓝[>] 0) (𝓝 (pickandsPrefactor 1 α * L_lim)) := by
  intro θ
  have hθ_div_φ : Tendsto (fun ε ↦ θ ε / φ ε) (𝓝[>] 0) (𝓝 1) := by
    have hnum : Tendsto (fun ε ↦ (1 + u ε / φ ε) / d ε) (𝓝[>] 0) (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hu_div).div hd_lim one_ne_zero
      rw [add_zero, div_one] at h
      exact h
    refine hnum.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hφ_mul.eventually (eventually_gt_atTop (0 : ℝ))] with
      ε _ hφε
    have hφ_ne : φ ε ≠ 0 := fun h0 ↦ by simp [h0] at hφε
    dsimp only [θ]; field_simp [hφ_ne]
  have hθε : Tendsto (fun ε ↦ θ ε * ε) (𝓝[>] 0) atTop := by
    refine (hθ_div_φ.pos_mul_atTop zero_lt_one hφ_mul).congr' ?_
    filter_upwards [hφ_mul.eventually (eventually_gt_atTop (0 : ℝ))] with ε hφε
    have hφ_ne : φ ε ≠ 0 := fun h0 ↦ by simp [h0] at hφε
    field_simp [hφ_ne]
  have hsq_diff : Tendsto (fun ε ↦ (θ ε * ε) ^ 2 - (φ ε * ε) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hnum : Tendsto
        (fun ε ↦
          ((φ ε * ε) ^ 2 * (1 - (d ε) ^ 2) + 2 * (φ ε * u ε * ε ^ 2) +
            (u ε / φ ε) * (φ ε * u ε * ε ^ 2)) / (d ε) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have htop : Tendsto
          (fun ε ↦
            (φ ε * ε) ^ 2 * (1 - (d ε) ^ 2) + 2 * (φ ε * u ε * ε ^ 2) +
              (u ε / φ ε) * (φ ε * u ε * ε ^ 2))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (hφ_d.add (hφu.const_mul 2)).add (hu_div.mul hφu)
      have h := htop.div (hd_lim.pow 2) (by norm_num)
      rw [one_pow, zero_div] at h
      exact h
    refine hnum.congr' ?_
    filter_upwards [hφ_mul.eventually (eventually_gt_atTop (0 : ℝ)),
      hd_lim.eventually (Ioi_mem_nhds zero_lt_one)] with ε hφε hd_pos
    have hφ_ne : φ ε ≠ 0 := fun h0 ↦ by simp [h0] at hφε
    dsimp only [θ]; field_simp [hφ_ne, hd_pos.ne']; ring
  have hlap_rat := tendsto_laplaceTailFun_div_of_asymp (2 / α - 2) hφ_mul hθ_div_φ hsq_diff
  have ha_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a ε := by
    filter_upwards [eventually_ℓParam_pos ρ, ha_div.eventually (Ioi_mem_nhds zero_lt_one)] with
      ε hℓ hrat
    exact (div_pos_iff_of_pos_right hℓ).mp hrat
  have ha_o_θ : Tendsto (fun ε ↦ a ε / θ ε) (𝓝[>] 0) (𝓝 0) := by
    have hq := (ha_div.mul hℓ_div).div hθ_div_φ one_ne_zero
    rw [mul_zero, zero_div] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ℓParam_pos ρ, hφ_mul.eventually (eventually_gt_atTop (0 : ℝ)),
      hθ_div_φ.eventually (Ioi_mem_nhds zero_lt_one)] with ε hℓ hφε hθr
    have hφ_ne : φ ε ≠ 0 := fun h0 ↦ by simp [h0] at hφε
    have hθ_ne : θ ε ≠ 0 := fun h0 ↦ by simp [h0] at hθr
    dsimp only [Pi.div_apply]; field_simp [hℓ.ne', hφ_ne, hθ_ne]
  have hθa : Tendsto (fun ε ↦ θ ε * a ε * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hq := (hθ_div_φ.mul ha_div).mul hφℓ
    rw [one_mul, one_mul] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ℓParam_pos ρ, hφ_mul.eventually (eventually_gt_atTop (0 : ℝ))] with
      ε hℓ hφε
    have hφ_ne : φ ε ≠ 0 := fun h0 ↦ by simp [h0] at hφε
    field_simp [hℓ.ne', hφ_ne]
  have hsum_asymp := laplace_sum_asymp α (θ := θ) (a := a) (b := b) ha_pos hθε ha_o_θ hθa
  have h_rhs :
      Tendsto (fun ε ↦ pickandsPiterbargRHS 1 1 α (ℓParam ρ ε) (θ ε * ε)) (𝓝[>] 0) (𝓝 0) := by
    have hprod := ((((hθ_div_φ.const_mul (pickandsPrefactor 1 α)).mul hφℓ).mul hlap_rat).mul
      hφ_lap)
    have hzero : pickandsPrefactor 1 α * 1 * 0 * 1 * L_lim = 0 := by ring
    rw [hzero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hφ_mul.eventually (eventually_gt_atTop (0 : ℝ)),
      hθε.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hφε hθε_pos
    have hφ_ne : φ ε ≠ 0 := fun h0 ↦ by simp [h0] at hφε
    have hpow : (θ ε * ε) ^ (2 / α - 1) = (θ ε * ε) ^ (2 / α - 2) * (θ ε * ε) := by
      rw [← Real.rpow_add_one hθε_pos.ne']; congr 1; ring
    have h1 :
        ε⁻¹ * (φ ε * ε) ^ (2 / α - 2) * Real.exp (-(φ ε * ε) ^ 2 / 2) =
          ε⁻¹ * laplaceTailFun (2 / α - 2) (φ ε * ε) := by
      rw [laplaceTailFun_apply, neg_div, mul_assoc]
    have h2 :
        pickandsPiterbargRHS 1 1 α (ℓParam ρ ε) (θ ε * ε) =
          pickandsPrefactor 1 α * ℓParam ρ ε * (θ ε * ε) *
            laplaceTailFun (2 / α - 2) (θ ε * ε) := by
      rw [pickandsPiterbargRHS_eq_pickandsPrefactor, div_one, one_pow, mul_one, hpow,
        laplaceTailFun_apply, neg_div]
      ring
    rw [h1, h2]
    set L1 : ℝ := laplaceTailFun (2 / α - 2) (θ ε * ε)
    set L2 : ℝ := laplaceTailFun (2 / α - 2) (φ ε * ε)
    have hL2_ne : L2 ≠ 0 := (laplaceTailFun_pos (2 / α - 2) hφε).ne'
    field_simp [hε.ne', hφ_ne, hL2_ne]
  have h_sum_lim :
      Tendsto (fun ε ↦ pickandsPrefactor 1 α * ℓParam ρ ε * laplaceSumTail α (θ ε) (a ε) (b ε) ε)
        (𝓝[>] 0) (𝓝 (pickandsPrefactor 1 α * L_lim)) := by
    have hinv_a : Tendsto (fun ε ↦ (a ε / ℓParam ρ ε)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa using ha_div.inv₀ one_ne_zero
    have hprod := ((((hinv_a.const_mul (pickandsPrefactor 1 α)).mul hsum_asymp).mul
      hlap_rat).mul hφ_lap)
    have hlim_eq : pickandsPrefactor 1 α * 1 * 1 * 1 * L_lim =
        pickandsPrefactor 1 α * L_lim := by ring
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin, eventually_ℓParam_pos ρ, ha_pos,
      hφ_mul.eventually (eventually_gt_atTop (0 : ℝ)),
      hθε.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hℓ haε hφε hθε_pos
    have h1 :
        (a ε * ε)⁻¹ * (θ ε * ε) ^ (2 / α - 2) * Real.exp (-(θ ε * ε) ^ 2 / 2) =
          (a ε * ε)⁻¹ * laplaceTailFun (2 / α - 2) (θ ε * ε) := by
      rw [laplaceTailFun_apply, neg_div, mul_assoc]
    have h2 :
        ε⁻¹ * (φ ε * ε) ^ (2 / α - 2) * Real.exp (-(φ ε * ε) ^ 2 / 2) =
          ε⁻¹ * laplaceTailFun (2 / α - 2) (φ ε * ε) := by
      rw [laplaceTailFun_apply, neg_div, mul_assoc]
    dsimp only [laplaceSumTail]
    rw [h1, h2]
    set L1 : ℝ := laplaceTailFun (2 / α - 2) (θ ε * ε)
    set L2 : ℝ := laplaceTailFun (2 / α - 2) (φ ε * ε)
    set S0 : ℝ := laplaceSumTail α (θ ε) (a ε) (b ε) ε
    have hL1_ne : L1 ≠ 0 := (laplaceTailFun_pos (2 / α - 2) hθε_pos).ne'
    have hL2_ne : L2 ≠ 0 := (laplaceTailFun_pos (2 / α - 2) hφε).ne'
    change pickandsPrefactor 1 α * (a ε / ℓParam ρ ε)⁻¹ * (S0 / ((a ε * ε)⁻¹ * L1)) *
        (L1 / L2) * (ε⁻¹ * L2) = pickandsPrefactor 1 α * ℓParam ρ ε * S0
    field_simp [hε.ne', hℓ.ne', haε.ne', hL1_ne, hL2_ne]
  exact ⟨hθε, h_rhs, h_sum_lim⟩

private lemma tendsto_card_finsetI1_mul_qParam_zero {ρ : ℝ → ℝ} (hdec : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) (α r : ℝ) :
    Tendsto (fun ε : ℝ ↦
      ((finsetI1 (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
        (cutoffSigma α 1 (RParam ρ) ε)).card : ℝ) * qParam ρ ε)
      (𝓝[>] 0) (𝓝 0) := by
  have hupper : Tendsto
      (fun ε : ℝ ↦
        (2 / Real.sqrt 2) *
          (RParam ρ ε * qParam ρ ε / (ℓParam ρ ε * ε * Real.sqrt (-Real.log ε))) +
        2 * qParam ρ ε)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_RParam_mul_qParam_div_ℓParam_mul hdec hbd).const_mul
      (2 / Real.sqrt 2)).add ((tendsto_qParam_zero hdec hbd).const_mul 2)
  refine squeeze_zero' (.of_forall fun ε ↦ mul_nonneg (Nat.cast_nonneg _) (qParam_pos ρ ε).le)
    ?_ hupper
  filter_upwards [self_mem_nhdsWithin, eventually_ℓParam_pos ρ, eventually_sParam_pos,
    tendsto_neg_log_sb.eventually (eventually_gt_atTop (0 : ℝ)),
    (tendsto_RParam_atTop hdec hbd).eventually (eventually_ge_atTop (max 0 |r|))] with
    ε hε hℓ hs hL hR
  have hℓs : 0 < ℓParam ρ ε + sParam ε := add_pos hℓ hs
  have hR_nn : 0 ≤ RParam ρ ε := le_trans (le_max_left _ _) hR
  have hRr_nn : 0 ≤ RParam ρ ε - r := by
    linarith [le_trans (le_abs_self r) (le_trans (le_max_right _ _) hR)]
  have hRr_le : RParam ρ ε - r ≤ 2 * RParam ρ ε := by
    linarith [le_trans (neg_le_abs r) (le_trans (le_max_right _ _) hR)]
  have hcard :
      ((finsetI1 (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
        (cutoffSigma α 1 (RParam ρ) ε)).card : ℝ) ≤
        (cutoffSigma α 1 (RParam ρ) ε - thresholdTau α 1 r ε) / (ℓParam ρ ε + sParam ε) + 2 := by
    rw [finsetI1_def, Int.card_Icc]
    set a_i : ℤ := ⌈(thresholdTau α 1 r ε - ℓParam ρ ε) / (ℓParam ρ ε + sParam ε)⌉
    set b_i : ℤ := ⌈cutoffSigma α 1 (RParam ρ) ε / (ℓParam ρ ε + sParam ε)⌉
    rw [show b_i - 1 + 1 - a_i = b_i - a_i by omega]
    by_cases hba : 0 ≤ b_i - a_i
    · have hcast : ((b_i - a_i).toNat : ℝ) = (b_i : ℝ) - (a_i : ℝ) := by
        have h1 : ((b_i - a_i).toNat : ℤ) = b_i - a_i := Int.toNat_of_nonneg hba
        exact_mod_cast h1
      have ha_ge : (thresholdTau α 1 r ε - ℓParam ρ ε) / (ℓParam ρ ε + sParam ε) ≤ (a_i : ℝ) :=
        Int.le_ceil _
      have hb_lt : (b_i : ℝ) <
          cutoffSigma α 1 (RParam ρ) ε / (ℓParam ρ ε + sParam ε) + 1 := Int.ceil_lt_add_one _
      have hℓ_le : ℓParam ρ ε / (ℓParam ρ ε + sParam ε) ≤ 1 := (div_le_one hℓs).mpr (by linarith)
      have hdiff :
          cutoffSigma α 1 (RParam ρ) ε / (ℓParam ρ ε + sParam ε) -
              (thresholdTau α 1 r ε - ℓParam ρ ε) / (ℓParam ρ ε + sParam ε) =
            (cutoffSigma α 1 (RParam ρ) ε - thresholdTau α 1 r ε) / (ℓParam ρ ε + sParam ε) +
              ℓParam ρ ε / (ℓParam ρ ε + sParam ε) := by
        ring
      rw [hcast]; linarith
    · rw [Int.toNat_of_nonpos (not_le.mp hba).le, Nat.cast_zero]
      have hB : 0 < scaleB 1 ε := by
        rw [scaleB_apply, div_one]
        exact inv_pos.mpr (mul_pos hε (Real.sqrt_pos.mpr (by linarith)))
      have hστ : 0 ≤ cutoffSigma α 1 (RParam ρ) ε - thresholdTau α 1 r ε := by
        rw [cutoffSigma_apply, thresholdTau_apply]; nlinarith
      linarith [div_nonneg hστ hℓs.le]
  have hστ_eq :
      cutoffSigma α 1 (RParam ρ) ε - thresholdTau α 1 r ε =
        (ε * Real.sqrt (-2 * Real.log ε))⁻¹ * (RParam ρ ε - r) := by
    rw [cutoffSigma_apply, thresholdTau_apply, scaleB_apply, div_one]; ring
  have h2L : Real.sqrt (-2 * Real.log ε) = Real.sqrt 2 * Real.sqrt (-Real.log ε) := by
    rw [show -2 * Real.log ε = 2 * (-Real.log ε) by ring, Real.sqrt_mul (by norm_num)]
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqL : 0 < Real.sqrt (-Real.log ε) := Real.sqrt_pos.mpr hL
  have hden_pos : 0 < ε * (Real.sqrt 2 * Real.sqrt (-Real.log ε)) :=
    mul_pos hε (mul_pos hsq2 hsqL)
  have hfrac :
      (cutoffSigma α 1 (RParam ρ) ε - thresholdTau α 1 r ε) / (ℓParam ρ ε + sParam ε) ≤
        (2 / Real.sqrt 2) * (RParam ρ ε / (ℓParam ρ ε * ε * Real.sqrt (-Real.log ε))) := by
    rw [hστ_eq, h2L]
    have hnum_le :
        (ε * (Real.sqrt 2 * Real.sqrt (-Real.log ε)))⁻¹ * (RParam ρ ε - r) ≤
          (ε * (Real.sqrt 2 * Real.sqrt (-Real.log ε)))⁻¹ * (2 * RParam ρ ε) :=
      mul_le_mul_of_nonneg_left hRr_le (inv_pos.mpr hden_pos).le
    have hstep1 := (div_le_div_of_nonneg_right hnum_le hℓs.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (inv_pos.mpr hden_pos).le (by linarith)) hℓ
        (by linarith))
    refine hstep1.trans_eq ?_
    field_simp [hε.ne', hℓ.ne', hsq2.ne', hsqL.ne']
  have hmul := mul_le_mul_of_nonneg_right
    (show ((finsetI1 (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
        (cutoffSigma α 1 (RParam ρ) ε)).card : ℝ) ≤
        (2 / Real.sqrt 2) * (RParam ρ ε / (ℓParam ρ ε * ε * Real.sqrt (-Real.log ε))) + 2 by
      linarith [hcard, hfrac])
    (qParam_pos ρ ε).le
  refine hmul.trans_eq ?_
  ring

/-! ## Upper Bound on `1 - P.real (eventE1 ...)` via Slepian Comparison -/

/-- Upper bound for `1 - P(E_1)` via Slepian's comparison inequality with the mixed
independent-block process $Z(t) = \sqrt{1 - \delta^2}\,\widetilde{Y}(t) + \delta\xi$. -/
theorem eventually_one_sub_eventE1_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hloc : HasLocalCovExpansion ρ 1 1 α) (hdec : HasLogCovDecay ρ)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (r : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      1 - P.real (eventE1 Y (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
        (cutoffSigma α 1 (RParam ρ) ε) ε) ≤
        Real.exp (-(pickandsPrefactor 1 α * Real.exp (-r))) + η := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hcov0 : ρ 0 = 1 := by simpa using hloc.cov_zero hα0
  have hbd : ∀ t : ℝ, |ρ t| ≤ 1 := fun t ↦ (hY.abs_cov_le_cov_zero t).trans_eq hcov0
  let c : ℝ := pickandsPrefactor 1 α
  have hc_pos : 0 < c := pickandsPrefactor_pos zero_lt_one hα0 hα2
  let L₀ : ℝ := c * Real.exp (-r)
  have hL₀_pos : 0 < L₀ := mul_pos hc_pos (Real.exp_pos _)
  let d : ℝ → ℝ := fun ε ↦ Real.sqrt (1 - (δParam ρ ε) ^ 2)
  let a₁ : ℝ → ℝ := fun ε ↦ (ℓParam ρ ε + sParam ε) / d ε
  let b₁ : ℝ → ℝ := fun ε ↦ hParam ρ ε / d ε
  let θ₁ : ℝ → ℝ := fun ε ↦ (thresholdTau α 1 r ε + (-ℓParam ρ ε + hParam ρ ε)) / d ε
  let θ₂ : ℝ → ℝ := fun ε ↦ (cutoffSigma α 1 (RParam ρ) ε + hParam ρ ε) / d ε
  have hd_lim : Tendsto d (𝓝[>] 0) (𝓝 1) := tendsto_sqrt_one_sub_δParam_sq hdec hbd
  have h1_sub_d2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 - (d ε) ^ 2 = (δParam ρ ε) ^ 2 := by
    filter_upwards [eventually_δParam_pos ρ, eventually_δParam_lt_one hdec hbd] with ε hδ hδ1
    dsimp only [d]; rw [Real.sq_sqrt (by nlinarith)]; ring
  have ha₁_div : Tendsto (fun ε ↦ a₁ ε / ℓParam ρ ε) (𝓝[>] 0) (𝓝 1) := by
    have hq := (tendsto_add_div_ℓParam_sb ρ).div hd_lim one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ℓParam_pos ρ, hd_lim.eventually (Ioi_mem_nhds zero_lt_one)] with
      ε hℓ hd
    dsimp only [a₁, Pi.div_apply]; field_simp [hℓ.ne', hd.ne']
  have hℓ_div_τ := tendsto_ℓParam_div_tau_sb hdec hbd α r
  have hτ_ℓ := tendsto_tau_mul_ℓParam_mul_sq_sb hdec hbd α r
  have hh_div_τ := tendsto_hParam_div_tau hdec hbd α r
  have hτ_h := tendsto_tau_mul_hParam_mul_sq hdec hbd α r
  have hτ_δ := tendsto_tau_sq_mul_δParam_sq hdec hbd α r
  have hσ_rat := sigma_asymp_tau_RParam α r ρ
  have hsum1 := tendsto_pickands_laplace_sum_perturbed (ρ := ρ) (α := α)
    (φ := thresholdTau α 1 r) (u := fun ε ↦ -ℓParam ρ ε + hParam ρ ε) (d := d) (a := a₁) (b := b₁)
    (tendsto_thresholdTau_mul α r) (tau_laplace_asymp α r)
    (by
      have h := hℓ_div_τ.neg.add hh_div_τ
      rw [neg_zero, zero_add] at h; exact h.congr fun ε ↦ by ring)
    (by
      have h := hτ_ℓ.neg.add hτ_h
      rw [neg_zero, zero_add] at h; exact h.congr fun ε ↦ by ring)
    hd_lim
    (hτ_δ.congr' (h1_sub_d2.mono fun ε hε ↦ by dsimp only; rw [hε]))
    ha₁_div hℓ_div_τ hτ_ℓ
  have hsum2 := tendsto_pickands_laplace_sum_perturbed (ρ := ρ) (α := α)
    (φ := cutoffSigma α 1 (RParam ρ)) (u := hParam ρ) (d := d) (a := a₁) (b := b₁)
    (tendsto_cutoffSigma_mul α (tendsto_RParam_atTop hdec hbd))
    (sigma_laplace_tendsto_zero α (tendsto_RParam_atTop hdec hbd))
    (by
      have h := hh_div_τ.div hσ_rat one_ne_zero; rw [zero_div] at h
      refine h.congr' ?_
      filter_upwards [eventually_thresholdTau_pos α zero_lt_one r,
        eventually_cutoffSigma_pos α zero_lt_one (tendsto_RParam_atTop hdec hbd)] with ε hτ hσ
      dsimp only [Pi.div_apply]; field_simp [hτ.ne', hσ.ne'])
    (by
      have h := hσ_rat.mul hτ_h; rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_thresholdTau_pos α zero_lt_one r] with ε hτ
      field_simp [hτ.ne'])
    hd_lim
    (by
      have h := (hσ_rat.pow 2).mul hτ_δ; rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_thresholdTau_pos α zero_lt_one r, h1_sub_d2] with ε hτ hd2
      rw [hd2]; field_simp [hτ.ne'])
    ha₁_div
    (by
      have h := hℓ_div_τ.div hσ_rat one_ne_zero; rw [zero_div] at h
      refine h.congr' ?_
      filter_upwards [eventually_thresholdTau_pos α zero_lt_one r,
        eventually_cutoffSigma_pos α zero_lt_one (tendsto_RParam_atTop hdec hbd)] with ε hτ hσ
      dsimp only [Pi.div_apply]; field_simp [hτ.ne', hσ.ne'])
    (by
      have h := hσ_rat.mul hτ_ℓ; rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_thresholdTau_pos α zero_lt_one r] with ε hτ
      field_simp [hτ.ne'])
  have hcont_exp : ContinuousAt (fun x : ℝ ↦ Real.exp (-x)) L₀ :=
    (Real.continuous_exp.comp continuous_neg).continuousAt
  obtain ⟨γ, hγ_pos, hγ_ball⟩ :=
    Metric.continuousAt_iff.mp hcont_exp (η / 2) (half_pos hη)
  set η₁ : ℝ := min (1 / 2) (γ / (4 * L₀))
  have hη₁_pos : 0 < η₁ := lt_min (by norm_num) (by positivity)
  have h_scale : Tendsto (fun ε ↦ ℓParam ρ ε * (θ₁ ε * ε) ^ (2 / α)) (𝓝[>] 0) atTop :=
    (tendsto_ℓParam_atTop_sb ρ).atTop_mul_atTop₀
      ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 2 / α)).comp hsum1.1)
  have h_unif := eventually_pickands_uniform_bound hY hloc hdec hα0 hα2
    (eventually_ℓParam_pos ρ) hsum1.1 h_scale hsum1.2.1 hη₁_pos
  have hdiff_lim :
      Tendsto (fun ε ↦
        c * ℓParam ρ ε * laplaceSumTail α (θ₁ ε) (a₁ ε) (b₁ ε) ε -
        c * ℓParam ρ ε * laplaceSumTail α (θ₂ ε) (a₁ ε) (b₁ ε) ε) (𝓝[>] 0) (𝓝 L₀) := by
    have h := hsum1.2.2.sub hsum2.2.2
    rw [mul_zero, sub_zero] at h
    exact h
  filter_upwards [self_mem_nhdsWithin,
    tendsto_neg_log_sb.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_ℓParam_pos ρ, eventually_sParam_pos,
    eventually_δParam_pos ρ, eventually_δParam_lt_one hdec hbd,
    eventually_hParam_pos ρ, eventually_scaleB_pos zero_lt_one,
    (tendsto_RParam_atTop hdec hbd).eventually (eventually_gt_atTop r),
    hsum1.1.eventually (eventually_gt_atTop (0 : ℝ)),
    h_unif,
    hdiff_lim.eventually (Ioi_mem_nhds (by linarith : L₀ - γ / 4 < L₀)),
    (tendsto_qParam_zero hdec hbd).eventually (Iio_mem_nhds (half_pos hη))] with
    ε hε hL hℓ hs hδ hδ1 hh hB hRr hθ₁_pos hunif hdiff_gt hq_lt
  have hℓs : 0 < ℓParam ρ ε + sParam ε := add_pos hℓ hs
  have hd_pos : 0 < d ε := Real.sqrt_pos.mpr (by nlinarith)
  have hd_sq : (d ε) ^ 2 = 1 - (δParam ρ ε) ^ 2 := Real.sq_sqrt (by nlinarith)
  have hτσ : thresholdTau α 1 r ε < cutoffSigma α 1 (RParam ρ) ε := by
    rw [thresholdTau_apply, cutoffSigma_apply]; nlinarith
  let I₁ : Finset ℤ := finsetI1 (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
    (cutoffSigma α 1 (RParam ρ) ε)
  let Lset : ↥I₁ → Set ℝ := fun i ↦ longInterval (ℓParam ρ ε) (sParam ε) i.1
  let thresh : ↥I₁ → ℝ := fun i ↦ (ℓParam ρ ε + sParam ε) * (i.1 : ℝ) * ε
  let u : ℤ → ℝ := fun i ↦ ((ℓParam ρ ε + sParam ε) * (i : ℝ) * ε + hParam ρ ε * ε) / d ε
  have hL_disj : Pairwise (Disjoint on Lset) := fun i j hij ↦
    pairwise_disjoint_longInterval hℓ.le hs (Subtype.coe_ne_coe.mpr hij)
  let Q : Measure ((↥I₁ → Ω) × ℝ) := (Measure.pi fun _ : ↥I₁ ↦ P).prod (gaussianReal 0 1)
  let Z : ℝ → (↥I₁ → Ω) × ℝ → ℝ := indepBlockMix Lset Y (d ε) (δParam ρ ε)
  have h1sub :
      1 - P.real (eventE1 Y (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
        (cutoffSigma α 1 (RParam ρ) ε) ε) =
        P.real {ω | ∀ i : ↥I₁, sSup ((Y · ω) '' Lset i) < thresh i} := by
    have hcompl :
        {ω | ∀ i : ↥I₁, sSup ((Y · ω) '' Lset i) < thresh i} =
          (eventE1 Y (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
            (cutoffSigma α 1 (RParam ρ) ε) ε)ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff, mem_eventE1_iff, not_exists, not_and, not_le,
        Subtype.forall, blockMaxLong_apply, Lset, thresh, I₁]
    rw [hcompl, probReal_compl_eq_one_sub₀ (nullMeasurableSet_eventE1 hY hℓ.le)]
  have hslep :
      P.real {ω | ∀ i : ↥I₁, sSup ((Y · ω) '' Lset i) < thresh i} ≤
        Q.real {p | ∀ i : ↥I₁, sSup ((Z · p) '' Lset i) < thresh i} := by
    refine slepian_process_forall_sSup_lt hY.isGaussianProcess
      (isGaussianProcess_indepBlockMix hY.isGaussianProcess (d ε) (δParam ρ ε))
      (fun _ ↦ isCompact_Icc) (fun _ ↦ nonempty_Icc.mpr (by linarith))
      (fun _ ↦ hY.ae_continuous.mono fun _ hω ↦ hω.continuousOn)
      (fun j ↦ ae_continuousOn_indepBlockMix hL_disj hY.ae_continuous (d ε) (δParam ρ ε) j)
      (fun t _ ↦ hY.integral_eval t)
      (fun t _ ↦ integral_indepBlockMix hY.isGaussianProcess hY.integral_eval _ _ t)
      (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ ↦ ?_) thresh
    · obtain ⟨j, hj⟩ := mem_iUnion.mp ht
      rw [hY.covariance_eval, sub_self, hcov0,
        covariance_indepBlockMix_same hY.isGaussianProcess hL_disj (d ε) (δParam ρ ε) hj hj,
        hY.covariance_eval, sub_self, hcov0, hd_sq]
      ring
    · obtain ⟨i, hi⟩ := mem_iUnion.mp ht₁
      obtain ⟨j, hj⟩ := mem_iUnion.mp ht₂
      by_cases hij : i = j
      · subst hij
        rw [covariance_indepBlockMix_same hY.isGaussianProcess hL_disj (d ε) (δParam ρ ε) hi hj,
          hY.covariance_eval, hd_sq]
        have hle1 : ρ (t₁ - t₂) ≤ 1 := (abs_le.mp (hbd (t₁ - t₂))).2
        nlinarith [sq_nonneg (δParam ρ ε)]
      · rw [covariance_indepBlockMix_ne hY.isGaussianProcess hL_disj (d ε) (δParam ρ ε) hij hi hj,
          hY.covariance_eval]
        exact (le_abs_self _).trans
          (abs_cov_le_δParam_sq_of_ne_longInterval hY hbd hL hℓ.le hs.le
            (Subtype.coe_ne_coe.mpr hij) hi hj)
  let A_set : Set (↥I₁ → Ω) :=
    {ω | ∀ i : ↥I₁, sSup ((indepBlockProcess Lset Y · ω) '' Lset i) < u i.1}
  let B_set : Set ℝ := Set.Iic (-hParam ρ ε * ε / δParam ρ ε)
  have hsplit :
      Q.real {p | ∀ i : ↥I₁, sSup ((Z · p) '' Lset i) < thresh i} ≤
        (Measure.pi fun _ : ↥I₁ ↦ P).real A_set + qParam ρ ε := by
    have hae_cont : ∀ᵐ p ∂Q, ∀ i : ↥I₁,
        ContinuousOn (indepBlockProcess Lset Y · p.1) (Lset i) :=
      ae_all_iff.mpr fun i ↦
        (measurePreserving_fst (μ := Measure.pi fun _ : ↥I₁ ↦ P)
          (ν := gaussianReal 0 1)).quasiMeasurePreserving.ae
          (ae_continuousOn_indepBlockProcess hL_disj hY.ae_continuous i)
    have hsub_ae :
        ∀ᵐ p ∂Q, p ∈ {p | ∀ i : ↥I₁, sSup ((Z · p) '' Lset i) < thresh i} →
          p ∈ (A_set ×ˢ Set.univ) ∪ (Set.univ ×ˢ B_set) := by
      filter_upwards [hae_cont] with p hp hlt
      by_cases hξ : p.2 ≤ -hParam ρ ε * ε / δParam ρ ε
      · exact Or.inr ⟨mem_univ _, hξ⟩
      · left
        refine ⟨fun i ↦ ?_, mem_univ _⟩
        push Not at hξ
        have hδξ : -hParam ρ ε * ε < δParam ρ ε * p.2 := by
          have := (div_lt_iff₀ hδ).mp hξ; linarith
        have hZ_i : sSup ((Z · p) '' Lset i) =
            d ε * sSup ((indepBlockProcess Lset Y · p.1) '' Lset i) + δParam ρ ε * p.2 :=
          sSup_image_affine isCompact_Icc (nonempty_Icc.mpr (by linarith))
            (hp i) hd_pos (δParam ρ ε * p.2)
        have hlt_i := hlt i
        rw [hZ_i] at hlt_i
        rw [lt_div_iff₀ hd_pos]
        dsimp only [thresh] at hlt_i
        linarith
    have h1 := measureReal_mono_ae_prob hsub_ae
    have h2 := measureReal_union_le (μ := Q) (A_set ×ˢ Set.univ) (Set.univ ×ˢ B_set)
    have hA_meas : Q.real (A_set ×ˢ Set.univ) = (Measure.pi fun _ : ↥I₁ ↦ P).real A_set := by
      simp only [Q, Measure.real, Measure.prod_prod, measure_univ, mul_one]
    have hB_meas : Q.real (Set.univ ×ˢ B_set) = qParam ρ ε := by
      simp only [Q, Measure.real, Measure.prod_prod, measure_univ, one_mul]
      exact gaussianReal_Iic_neg_h_div_δ ρ ε
    linarith
  have hprod_eq :
      (Measure.pi fun _ : ↥I₁ ↦ P).real A_set =
        ∏ i ∈ I₁, (1 - P.real {ω | u i ≤ blockMaxLong Y (ℓParam ρ ε) (sParam ε) i ω}) := by
    rw [measureReal_forall_sSup_indepBlockProcess_lt (L := Lset) hL_disj (fun _ ↦ Subset.rfl)
        (fun i ↦ u i.1),
      Finset.prod_coe_sort I₁
        (fun i ↦ P.real {ω | sSup ((Y · ω) '' longInterval (ℓParam ρ ε) (sParam ε) i) < u i})]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hcompl :
        {ω | sSup ((Y · ω) '' longInterval (ℓParam ρ ε) (sParam ε) i) < u i} =
          {ω | u i ≤ blockMaxLong Y (ℓParam ρ ε) (sParam ε) i ω}ᶜ := by
      ext ω; simp [blockMaxLong_apply, not_le]
    rw [hcompl, probReal_compl_eq_one_sub₀ (nullMeasurableSet_blockMaxLong_ge hY hℓ.le i _)]
  have hexp_le :
      ∏ i ∈ I₁, (1 - P.real {ω | u i ≤ blockMaxLong Y (ℓParam ρ ε) (sParam ε) i ω}) ≤
        Real.exp (-∑ i ∈ I₁,
          P.real {ω | u i ≤ blockMaxLong Y (ℓParam ρ ε) (sParam ε) i ω}) :=
    prod_one_sub_le_exp_neg_sum fun _ _ ↦
      ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  have hsum_ge :
      (1 - η₁) *
        (c * ℓParam ρ ε * laplaceSumTail α (θ₁ ε) (a₁ ε) (b₁ ε) ε -
        c * ℓParam ρ ε * laplaceSumTail α (θ₂ ε) (a₁ ε) (b₁ ε) ε) ≤
        ∑ i ∈ I₁, P.real {ω | u i ≤ blockMaxLong Y (ℓParam ρ ε) (sParam ε) i ω} := by
    have ha₁_pos : 0 < a₁ ε := div_pos hℓs hd_pos
    have hsumm1 := summable_laplace_sum (2 / α - 1) (θ := θ₁ ε) (a := a₁ ε) (b := b₁ ε) hε ha₁_pos
    have hsumm2 := summable_laplace_sum (2 / α - 1) (θ := θ₂ ε) (a := a₁ ε) (b := b₁ ε) hε ha₁_pos
    have hθ_lt : θ₁ ε < θ₂ ε := div_lt_div_of_pos_right (by linarith) hd_pos
    have hsplit_sum :
        laplaceSumTail α (θ₁ ε) (a₁ ε) (b₁ ε) ε - laplaceSumTail α (θ₂ ε) (a₁ ε) (b₁ ε) ε =
        ∑ i ∈ I₁,
          ((a₁ ε * (i : ℝ) + b₁ ε) * ε) ^ (2 / α - 1) *
            Real.exp (-((a₁ ε * (i : ℝ) + b₁ ε) * ε) ^ 2 / 2) := by
      dsimp only [laplaceSumTail]
      rw [← hsumm1.tsum_sub hsumm2]
      have hite :
          (fun i : ℤ ↦
            (if θ₁ ε ≤ a₁ ε * (i : ℝ) + b₁ ε then
                ((a₁ ε * (i : ℝ) + b₁ ε) * ε) ^ (2 / α - 1) *
                  Real.exp (-((a₁ ε * (i : ℝ) + b₁ ε) * ε) ^ 2 / 2)
              else 0) -
            (if θ₂ ε ≤ a₁ ε * (i : ℝ) + b₁ ε then
                ((a₁ ε * (i : ℝ) + b₁ ε) * ε) ^ (2 / α - 1) *
                  Real.exp (-((a₁ ε * (i : ℝ) + b₁ ε) * ε) ^ 2 / 2)
              else 0)) =
          fun i : ℤ ↦ if i ∈ I₁ then
              ((a₁ ε * (i : ℝ) + b₁ ε) * ε) ^ (2 / α - 1) *
                Real.exp (-((a₁ ε * (i : ℝ) + b₁ ε) * ε) ^ 2 / 2)
            else 0 := by
        ext i
        have hmem_iff : i ∈ I₁ ↔ θ₁ ε ≤ a₁ ε * (i : ℝ) + b₁ ε ∧ a₁ ε * (i : ℝ) + b₁ ε < θ₂ ε := by
          rw [mem_finsetI1_iff hℓs, mem_indexSetI1_iff]
          dsimp only [θ₁, θ₂, a₁, b₁]
          rw [div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right hd_pos,
            div_lt_div_iff_of_pos_right hd_pos]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        by_cases h1 : θ₁ ε ≤ a₁ ε * (i : ℝ) + b₁ ε
        · by_cases h2 : θ₂ ε ≤ a₁ ε * (i : ℝ) + b₁ ε
          · have hnot : i ∉ I₁ := fun hm ↦ not_lt.mpr h2 (hmem_iff.mp hm).2
            simp [h1, h2, hnot]
          · have hmem : i ∈ I₁ := hmem_iff.mpr ⟨h1, not_le.mp h2⟩
            simp [h1, h2, hmem]
        · have h2 : ¬ (θ₂ ε ≤ a₁ ε * (i : ℝ) + b₁ ε) := fun h2 ↦ h1 (le_trans hθ_lt.le h2)
          have hnot : i ∉ I₁ := fun hm ↦ h1 (hmem_iff.mp hm).1
          simp [h1, h2, hnot]
      rw [hite, tsum_eq_sum (s := I₁) fun i hi ↦ by simp [hi]]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    rw [← mul_sub, hsplit_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_mem := (mem_finsetI1_iff hℓs).mp hi
    have hu_eq : u i = (a₁ ε * (i : ℝ) + b₁ ε) * ε := by
      dsimp only [u, a₁, b₁]; field_simp [hd_pos.ne']
    have hu_ge : θ₁ ε * ε ≤ u i := by
      rw [hu_eq]
      refine mul_le_mul_of_nonneg_right ?_ hε.le
      dsimp only [θ₁, a₁, b₁]
      rw [div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right hd_pos]
      linarith [hi_mem.1]
    have hu_pos : 0 < u i := lt_of_lt_of_le hθ₁_pos hu_ge
    have hrat := hunif ((ℓParam ρ ε + sParam ε) * (i : ℝ)) (u i) hu_ge
    have hrhs_pos := pickandsPiterbargRHS_pos zero_lt_one zero_lt_one hα0 hα2 hℓ hu_pos
    have hgt : 1 - η₁ <
        P.real {ω | u i ≤ blockMaxLong Y (ℓParam ρ ε) (sParam ε) i ω} /
          pickandsPiterbargRHS 1 1 α (ℓParam ρ ε) (u i) := by
      have h1 := (abs_lt.mp hrat).1
      have hset_eq :
          {ω | u i ≤ blockMaxLong Y (ℓParam ρ ε) (sParam ε) i ω} =
            {ω | u i ≤ sSup ((Y · ω) '' Set.Icc ((ℓParam ρ ε + sParam ε) * (i : ℝ))
              ((ℓParam ρ ε + sParam ε) * (i : ℝ) + ℓParam ρ ε))} := rfl
      rw [hset_eq]
      linarith
    refine le_trans ?_ ((lt_div_iff₀ hrhs_pos).mp hgt).le
    rw [pickandsPiterbargRHS_eq_pickandsPrefactor, div_one, one_pow, mul_one, ← hu_eq]
    dsimp only [c]; ring_nf; exact le_rfl
  have h34 : L₀ - 3 * γ / 4 <
      ∑ i ∈ I₁, P.real {ω | u i ≤ blockMaxLong Y (ℓParam ρ ε) (sParam ε) i ω} := by
    have hη₁L : η₁ * L₀ ≤ γ / 4 := by
      have hmin : η₁ ≤ γ / (4 * L₀) := min_le_right _ _
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * L₀)).mp hmin
      linarith
    have hη₁_half : η₁ ≤ 1 / 2 := min_le_left _ _
    have h2 := mul_lt_mul_of_pos_left hdiff_gt (show (0 : ℝ) < 1 - η₁ by linarith)
    nlinarith
  have hexp_bound :
      Real.exp (-∑ i ∈ I₁, P.real {ω | u i ≤ blockMaxLong Y (ℓParam ρ ε) (sParam ε) i ω}) ≤
        Real.exp (-L₀) + η / 2 := by
    have hdist34 : dist (L₀ - 3 * γ / 4) L₀ < γ := by
      rw [Real.dist_eq, show L₀ - 3 * γ / 4 - L₀ = -(3 * γ / 4) by ring, abs_neg,
        abs_of_pos (by positivity)]
      linarith
    have hball34 := hγ_ball hdist34
    rw [Real.dist_eq] at hball34
    have hmono :
        Real.exp (-∑ i ∈ I₁, P.real {ω | u i ≤ blockMaxLong Y (ℓParam ρ ε) (sParam ε) i ω}) ≤
          Real.exp (-(L₀ - 3 * γ / 4)) := Real.exp_le_exp.mpr (by linarith)
    linarith [(abs_lt.mp hball34).2]
  linarith [h1sub, hslep, hsplit, hprod_eq, hexp_le, hexp_bound, hq_lt]

/-! ## Lower Bound on `1 - P.real (eventE1 ...)` via Slepian Comparison -/

/-- Lower bound for `1 - P(E_1)` via Slepian's comparison inequality comparing
$Y_1(t) = Y(t) + \delta\xi$ with the independent-noise block process
$\widetilde{Y}_1(t) = \widetilde{Y}(t) + \delta\xi_i$. -/
theorem eventually_le_one_sub_eventE1
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hloc : HasLocalCovExpansion ρ 1 1 α) (hdec : HasLogCovDecay ρ)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (r : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Real.exp (-(pickandsPrefactor 1 α * Real.exp (-r))) - η ≤
        1 - P.real (eventE1 Y (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
          (cutoffSigma α 1 (RParam ρ) ε) ε) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hcov0 : ρ 0 = 1 := by simpa using hloc.cov_zero hα0
  have hbd : ∀ t : ℝ, |ρ t| ≤ 1 := fun t ↦ (hY.abs_cov_le_cov_zero t).trans_eq hcov0
  let c : ℝ := pickandsPrefactor 1 α
  have hc_pos : 0 < c := pickandsPrefactor_pos zero_lt_one hα0 hα2
  let L₀ : ℝ := c * Real.exp (-r)
  have hL₀_pos : 0 < L₀ := mul_pos hc_pos (Real.exp_pos _)
  let a₃ : ℝ → ℝ := fun ε ↦ ℓParam ρ ε + sParam ε
  let b₃ : ℝ → ℝ := fun ε ↦ -(2 * hParam ρ ε)
  let θ₃ : ℝ → ℝ := fun ε ↦ (thresholdTau α 1 r ε + (-ℓParam ρ ε - 2 * hParam ρ ε)) / 1
  have hℓ_div_τ := tendsto_ℓParam_div_tau_sb hdec hbd α r
  have hτ_ℓ := tendsto_tau_mul_ℓParam_mul_sq_sb hdec hbd α r
  have hh_div_τ := tendsto_hParam_div_tau hdec hbd α r
  have hτ_h := tendsto_tau_mul_hParam_mul_sq hdec hbd α r
  have hsum3 := tendsto_pickands_laplace_sum_perturbed (ρ := ρ) (α := α)
    (φ := thresholdTau α 1 r) (u := fun ε ↦ -ℓParam ρ ε - 2 * hParam ρ ε)
    (d := fun _ ↦ 1) (a := a₃) (b := b₃)
    (tendsto_thresholdTau_mul α r) (tau_laplace_asymp α r)
    (by
      have h := hℓ_div_τ.neg.sub (hh_div_τ.const_mul 2)
      rw [neg_zero, mul_zero, sub_zero] at h; exact h.congr fun ε ↦ by ring)
    (by
      have h := hτ_ℓ.neg.sub (hτ_h.const_mul 2)
      rw [neg_zero, mul_zero, sub_zero] at h; exact h.congr fun ε ↦ by ring)
    tendsto_const_nhds (by simp) (tendsto_add_div_ℓParam_sb ρ) hℓ_div_τ hτ_ℓ
  have hcont_exp : ContinuousAt (fun x : ℝ ↦ Real.exp (-x)) L₀ :=
    (Real.continuous_exp.comp continuous_neg).continuousAt
  obtain ⟨γ, hγ_pos, hγ_ball⟩ :=
    Metric.continuousAt_iff.mp hcont_exp (η / 2) (half_pos hη)
  set m : ℝ := min (1 / 2) (γ / (4 * L₀ + 3 * γ))
  have hm_pos : 0 < m := lt_min (by norm_num) (by positivity)
  have hm_lt1 : m < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set η₁ : ℝ := min (1 / 2) (γ / (8 * L₀))
  have hη₁_pos : 0 < η₁ := lt_min (by norm_num) (by positivity)
  have h_scale : Tendsto (fun ε ↦ ℓParam ρ ε * (θ₃ ε * ε) ^ (2 / α)) (𝓝[>] 0) atTop :=
    (tendsto_ℓParam_atTop_sb ρ).atTop_mul_atTop₀
      ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 2 / α)).comp hsum3.1)
  have h_unif := eventually_pickands_uniform_bound hY hloc hdec hα0 hα2
    (eventually_ℓParam_pos ρ) hsum3.1 h_scale hsum3.2.1 hη₁_pos
  obtain ⟨x₀, hx₀_pos, hanti⟩ := antitoneOn_laplaceTailFun (2 / α - 1)
  have hcard_q := tendsto_card_finsetI1_mul_qParam_zero hdec hbd α r
  filter_upwards [self_mem_nhdsWithin,
    tendsto_neg_log_sb.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_ℓParam_pos ρ, eventually_sParam_pos,
    eventually_δParam_pos ρ, eventually_hParam_pos ρ,
    hsum3.1.eventually (eventually_ge_atTop x₀),
    hsum3.2.1.eventually (Iio_mem_nhds (show (0 : ℝ) < m / (2 * (1 + η₁)) by positivity)),
    hsum3.2.2.eventually (Iio_mem_nhds (show L₀ < L₀ + γ / 8 by linarith)),
    h_unif,
    hcard_q.eventually (Iio_mem_nhds (show (0 : ℝ) < γ / 8 by positivity)),
    (tendsto_qParam_zero hdec hbd).eventually
      (Iio_mem_nhds (lt_min (half_pos hη) (half_pos hm_pos)))]
    with ε hε hL hℓ hs hδ hh hθ₃_x₀ hrhs_lt hsum3_lt hunif hcard_lt hq_lt
  have hℓs : 0 < ℓParam ρ ε + sParam ε := add_pos hℓ hs
  have hθ₃_pos : 0 < θ₃ ε * ε := lt_of_lt_of_le hx₀_pos hθ₃_x₀
  have hq_η : qParam ρ ε < η / 2 := lt_of_lt_of_le hq_lt (min_le_left _ _)
  have hq_m : qParam ρ ε < m / 2 := lt_of_lt_of_le hq_lt (min_le_right _ _)
  let I₁ : Finset ℤ := finsetI1 (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
    (cutoffSigma α 1 (RParam ρ) ε)
  let Lset : ↥I₁ → Set ℝ := fun i ↦ longInterval (ℓParam ρ ε) (sParam ε) i.1
  let thresh' : ↥I₁ → ℝ := fun i ↦ (ℓParam ρ ε + sParam ε) * (i.1 : ℝ) * ε - hParam ρ ε * ε
  have hL_disj : Pairwise (Disjoint on Lset) := fun i j hij ↦
    pairwise_disjoint_longInterval hℓ.le hs (Subtype.coe_ne_coe.mpr hij)
  let L_univ : Unit → Set ℝ := fun _ ↦ Set.univ
  have hL_univ : Pairwise (Disjoint on L_univ) := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
  let Q₁ : Measure ((Unit → Ω) × ℝ) := (Measure.pi fun _ : Unit ↦ P).prod (gaussianReal 0 1)
  let Q₂ : Measure (↥I₁ → Ω × ℝ) := Measure.pi fun _ : ↥I₁ ↦ P.prod (gaussianReal 0 1)
  let Y₁ : ℝ → (Unit → Ω) × ℝ → ℝ := indepBlockMix L_univ Y 1 (δParam ρ ε)
  let Y₁tilde : ℝ → (↥I₁ → Ω × ℝ) → ℝ := indepBlockNoise Lset Y (δParam ρ ε)
  have hY₁_eq : ∀ (t : ℝ) (p : (Unit → Ω) × ℝ), Y₁ t p = Y t (p.1 ()) + δParam ρ ε * p.2 := by
    intro t p
    rw [show Y₁ t p = 1 * Y t (p.1 ()) + δParam ρ ε * p.2 from
      indepBlockMix_apply_of_mem hL_univ Y 1 (δParam ρ ε) (mem_univ t) p, one_mul]
  have hslep :
      Q₂.real {ω | ∀ i : ↥I₁, sSup ((Y₁tilde · ω) '' Lset i) ≤ thresh' i} ≤
        Q₁.real {p | ∀ i : ↥I₁, sSup ((Y₁ · p) '' Lset i) ≤ thresh' i} := by
    refine slepian_process_forall_sSup_le
      (isGaussianProcess_indepBlockNoise hY.isGaussianProcess (δParam ρ ε))
      (isGaussianProcess_indepBlockMix hY.isGaussianProcess 1 (δParam ρ ε))
      (fun _ ↦ isCompact_Icc) (fun _ ↦ nonempty_Icc.mpr (by linarith))
      (fun j ↦ ae_continuousOn_indepBlockNoise hL_disj hY.ae_continuous (δParam ρ ε) j)
      (fun _ ↦ (ae_continuousOn_indepBlockMix hL_univ hY.ae_continuous 1 (δParam ρ ε) ()).mono
        fun _ hω ↦ hω.mono (subset_univ _))
      (fun t _ ↦ integral_indepBlockNoise hY.isGaussianProcess hY.integral_eval _ t)
      (fun t _ ↦ integral_indepBlockMix hY.isGaussianProcess hY.integral_eval _ _ t)
      (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ ↦ ?_) thresh'
    · obtain ⟨j, hj⟩ := mem_iUnion.mp ht
      rw [covariance_indepBlockNoise_same hY.isGaussianProcess hL_disj (δParam ρ ε) hj hj,
        covariance_indepBlockMix_same (i := ()) hY.isGaussianProcess hL_univ 1 (δParam ρ ε)
          (mem_univ t) (mem_univ t),
        one_pow, one_mul]
    · obtain ⟨i, hi⟩ := mem_iUnion.mp ht₁
      obtain ⟨j, hj⟩ := mem_iUnion.mp ht₂
      rw [covariance_indepBlockMix_same (i := ()) hY.isGaussianProcess hL_univ 1 (δParam ρ ε)
        (mem_univ t₁) (mem_univ t₂), one_pow, one_mul]
      by_cases hij : i = j
      · subst hij
        rw [covariance_indepBlockNoise_same hY.isGaussianProcess hL_disj (δParam ρ ε) hi hj]
      · rw [covariance_indepBlockNoise_ne hY.isGaussianProcess hL_disj (δParam ρ ε) hij hi hj,
          hY.covariance_eval]
        have hle := abs_cov_le_δParam_sq_of_ne_longInterval hY hbd hL hℓ.le hs.le
          (Subtype.coe_ne_coe.mpr hij) hi hj
        linarith [(abs_le.mp hle).1]
  have hQ₁_le :
      Q₁.real {p | ∀ i : ↥I₁, sSup ((Y₁ · p) '' Lset i) ≤ thresh' i} ≤
        (1 - P.real (eventE1 Y (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
          (cutoffSigma α 1 (RParam ρ) ε) ε)) + qParam ρ ε := by
    let E_good : Set (Unit → Ω) :=
      (Function.eval ()) ⁻¹' (eventE1 Y (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
        (cutoffSigma α 1 (RParam ρ) ε) ε)ᶜ
    let B_set : Set ℝ := Set.Iic (-hParam ρ ε * ε / δParam ρ ε)
    have hae_cont : ∀ᵐ p ∂Q₁, Continuous (Y · (p.1 ())) :=
      (measurePreserving_fst (μ := Measure.pi fun _ : Unit ↦ P)
        (ν := gaussianReal 0 1)).quasiMeasurePreserving.ae
        ((measurePreserving_eval (fun _ : Unit ↦ P) ()).quasiMeasurePreserving.ae
          hY.ae_continuous)
    have hsub_ae :
        ∀ᵐ p ∂Q₁, p ∈ {p | ∀ i : ↥I₁, sSup ((Y₁ · p) '' Lset i) ≤ thresh' i} →
          p ∈ (E_good ×ˢ Set.univ) ∪ (Set.univ ×ˢ B_set) := by
      filter_upwards [hae_cont] with p hp hle
      by_cases hξ : p.2 ≤ -hParam ρ ε * ε / δParam ρ ε
      · exact Or.inr ⟨mem_univ _, hξ⟩
      · left
        refine ⟨?_, mem_univ _⟩
        push Not at hξ
        have hδξ : -hParam ρ ε * ε < δParam ρ ε * p.2 := by
          have := (div_lt_iff₀ hδ).mp hξ; linarith
        simp only [E_good, mem_preimage, mem_compl_iff, mem_eventE1_iff, not_exists, not_and,
          not_le]
        intro i hi
        have haff := sSup_image_affine (K := Lset ⟨i, hi⟩) isCompact_Icc
          (nonempty_Icc.mpr (by linarith)) hp.continuousOn zero_lt_one (δParam ρ ε * p.2)
        have hY₁_i : sSup ((Y₁ · p) '' Lset ⟨i, hi⟩) =
            blockMaxLong Y (ℓParam ρ ε) (sParam ε) i (p.1 ()) + δParam ρ ε * p.2 := by
          have hfn : (Y₁ · p) = fun t ↦ 1 * Y t (p.1 ()) + δParam ρ ε * p.2 := by
            ext t; rw [hY₁_eq, one_mul]
          rw [hfn, haff, one_mul, blockMaxLong_apply]
        have hle_i := hle ⟨i, hi⟩
        rw [hY₁_i] at hle_i
        dsimp only [thresh'] at hle_i
        linarith
    have h1 := measureReal_mono_ae_prob hsub_ae
    have h2 := measureReal_union_le (μ := Q₁) (E_good ×ˢ Set.univ) (Set.univ ×ˢ B_set)
    have hE_meas :
        Q₁.real (E_good ×ˢ Set.univ) =
          1 - P.real (eventE1 Y (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
            (cutoffSigma α 1 (RParam ρ) ε) ε) := by
      have hcompl_nm := (nullMeasurableSet_eventE1 hY hℓ.le (s := sParam ε)
        (τ := thresholdTau α 1 r ε) (σ := cutoffSigma α 1 (RParam ρ) ε) (ε := ε)).compl
      simp only [Q₁, Measure.real, Measure.prod_prod, measure_univ, mul_one]
      rw [(measurePreserving_eval (fun _ : Unit ↦ P) ()).measure_preimage hcompl_nm]
      exact probReal_compl_eq_one_sub₀ (nullMeasurableSet_eventE1 hY hℓ.le)
    have hB_meas : Q₁.real (Set.univ ×ˢ B_set) = qParam ρ ε := by
      simp only [Q₁, Measure.real, Measure.prod_prod, measure_univ, one_mul]
      exact gaussianReal_Iic_neg_h_div_δ ρ ε
    linarith
  let p_blk : ℤ → ℝ := fun i ↦
    (P.prod (gaussianReal 0 1)).real
      {p | (ℓParam ρ ε + sParam ε) * (i : ℝ) * ε - hParam ρ ε * ε <
        sSup ((fun t ↦ Y t p.1 + δParam ρ ε * p.2) '' longInterval (ℓParam ρ ε) (sParam ε) i)}
  have hQ₂_eq :
      Q₂.real {ω | ∀ i : ↥I₁, sSup ((Y₁tilde · ω) '' Lset i) ≤ thresh' i} =
        ∏ i ∈ I₁, (1 - p_blk i) := by
    rw [measureReal_forall_sSup_indepBlockNoise_le (L := Lset) hL_disj (δParam ρ ε)
        (fun _ ↦ Subset.rfl) thresh',
      Finset.prod_coe_sort I₁
        (fun i ↦ (P.prod (gaussianReal 0 1)).real
          {p | sSup ((fun t ↦ Y t p.1 + δParam ρ ε * p.2) ''
              longInterval (ℓParam ρ ε) (sParam ε) i) ≤
            (ℓParam ρ ε + sParam ε) * (i : ℝ) * ε - hParam ρ ε * ε})]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hab : (ℓParam ρ ε + sParam ε) * (i : ℝ) ≤
        (ℓParam ρ ε + sParam ε) * (i : ℝ) + ℓParam ρ ε := by linarith
    have hfst_mp : MeasurePreserving (Prod.fst : Ω × ℝ → Ω) (P.prod (gaussianReal 0 1)) P :=
      measurePreserving_fst
    have hsup_aem :
        AEMeasurable (fun p : Ω × ℝ ↦
          sSup ((Y · p.1) '' longInterval (ℓParam ρ ε) (sParam ε) i) + δParam ρ ε * p.2)
          (P.prod (gaussianReal 0 1)) :=
      ((aemeasurable_sSup_Icc hY hab).comp_quasiMeasurePreserving
        hfst_mp.quasiMeasurePreserving).add
        ((measurable_snd.const_mul (δParam ρ ε)).aemeasurable)
    have hnm_gt : NullMeasurableSet
        {p : Ω × ℝ | (ℓParam ρ ε + sParam ε) * (i : ℝ) * ε - hParam ρ ε * ε <
          sSup ((fun t ↦ Y t p.1 + δParam ρ ε * p.2) '' longInterval (ℓParam ρ ε) (sParam ε) i)}
        (P.prod (gaussianReal 0 1)) := by
      refine (hsup_aem.nullMeasurableSet_preimage
        (measurableSet_Ioi (a := (ℓParam ρ ε + sParam ε) * (i : ℝ) * ε - hParam ρ ε * ε))).congr
        ?_
      filter_upwards [hfst_mp.quasiMeasurePreserving.ae hY.ae_continuous] with p hp
      have haff := sSup_image_affine (K := longInterval (ℓParam ρ ε) (sParam ε) i)
        isCompact_Icc (nonempty_Icc.mpr hab) hp.continuousOn zero_lt_one (δParam ρ ε * p.2)
      have hfn : (fun t ↦ Y t p.1 + δParam ρ ε * p.2) = fun t ↦ 1 * Y t p.1 + δParam ρ ε * p.2 :=
        funext fun t ↦ by ring
      rw [hfn, haff, one_mul]; rfl
    have hcompl :
        {p : Ω × ℝ | sSup ((fun t ↦ Y t p.1 + δParam ρ ε * p.2) ''
            longInterval (ℓParam ρ ε) (sParam ε) i) ≤
          (ℓParam ρ ε + sParam ε) * (i : ℝ) * ε - hParam ρ ε * ε} =
        {p : Ω × ℝ | (ℓParam ρ ε + sParam ε) * (i : ℝ) * ε - hParam ρ ε * ε <
          sSup ((fun t ↦ Y t p.1 + δParam ρ ε * p.2) ''
            longInterval (ℓParam ρ ε) (sParam ε) i)}ᶜ := by
      ext p; simp [not_lt]
    rw [hcompl, probReal_compl_eq_one_sub₀ hnm_gt]
  have hp_split : ∀ i ∈ I₁,
      p_blk i ≤
        P.real {ω | ((a₃ ε * (i : ℝ) + b₃ ε) * ε) ≤
          blockMaxLong Y (ℓParam ρ ε) (sParam ε) i ω} + qParam ρ ε := by
    intro i _
    have hfst_mp : MeasurePreserving (Prod.fst : Ω × ℝ → Ω) (P.prod (gaussianReal 0 1)) P :=
      measurePreserving_fst
    let S₁ : Set Ω := {ω | ((a₃ ε * (i : ℝ) + b₃ ε) * ε) ≤
      blockMaxLong Y (ℓParam ρ ε) (sParam ε) i ω}
    let S₂ : Set ℝ := Set.Ioi (hParam ρ ε * ε / δParam ρ ε)
    have hsub_ae :
        ∀ᵐ p ∂(P.prod (gaussianReal 0 1)),
          p ∈ {p : Ω × ℝ | (ℓParam ρ ε + sParam ε) * (i : ℝ) * ε - hParam ρ ε * ε <
            sSup ((fun t ↦ Y t p.1 + δParam ρ ε * p.2) ''
              longInterval (ℓParam ρ ε) (sParam ε) i)} →
          p ∈ (S₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ S₂) := by
      filter_upwards [hfst_mp.quasiMeasurePreserving.ae hY.ae_continuous] with p hp hgt
      by_cases hξ : hParam ρ ε * ε / δParam ρ ε < p.2
      · exact Or.inr ⟨mem_univ _, hξ⟩
      · left
        refine ⟨?_, mem_univ _⟩
        push Not at hξ
        have hδξ : δParam ρ ε * p.2 ≤ hParam ρ ε * ε := by
          have := (le_div_iff₀ hδ).mp hξ; linarith
        have haff := sSup_image_affine (K := longInterval (ℓParam ρ ε) (sParam ε) i)
          isCompact_Icc (nonempty_Icc.mpr (by linarith)) hp.continuousOn zero_lt_one
          (δParam ρ ε * p.2)
        have hfn : (fun t ↦ Y t p.1 + δParam ρ ε * p.2) =
            fun t ↦ 1 * Y t p.1 + δParam ρ ε * p.2 := funext fun t ↦ by ring
        rw [hfn, haff, one_mul] at hgt
        simp only [S₁, mem_ofPred_eq, blockMaxLong_apply, a₃, b₃]
        linarith
    have h1 := measureReal_mono_ae_prob hsub_ae
    have h2 := measureReal_union_le (μ := P.prod (gaussianReal 0 1))
      (S₁ ×ˢ Set.univ) (Set.univ ×ˢ S₂)
    have hS₁ : (P.prod (gaussianReal 0 1)).real (S₁ ×ˢ Set.univ) = P.real S₁ := by
      simp only [Measure.real, Measure.prod_prod, measure_univ, mul_one]
    have hS₂ : (P.prod (gaussianReal 0 1)).real (Set.univ ×ˢ S₂) = qParam ρ ε := by
      simp only [Measure.real, Measure.prod_prod, measure_univ, one_mul]
      exact (gaussianQ_eq_measureReal_Ioi _).symm
    linarith
  have hp_pickands : ∀ i ∈ I₁,
      P.real {ω | ((a₃ ε * (i : ℝ) + b₃ ε) * ε) ≤ blockMaxLong Y (ℓParam ρ ε) (sParam ε) i ω} ≤
        (1 + η₁) * pickandsPiterbargRHS 1 1 α (ℓParam ρ ε) ((a₃ ε * (i : ℝ) + b₃ ε) * ε) := by
    intro i hi
    have hi_mem := (mem_finsetI1_iff hℓs).mp hi
    have hx_ge : θ₃ ε * ε ≤ (a₃ ε * (i : ℝ) + b₃ ε) * ε := by
      refine mul_le_mul_of_nonneg_right ?_ hε.le
      dsimp only [θ₃, a₃, b₃]; linarith [hi_mem.1]
    have hx_pos : 0 < (a₃ ε * (i : ℝ) + b₃ ε) * ε := lt_of_lt_of_le hθ₃_pos hx_ge
    have hrat := hunif ((ℓParam ρ ε + sParam ε) * (i : ℝ)) ((a₃ ε * (i : ℝ) + b₃ ε) * ε) hx_ge
    have hrhs_pos := pickandsPiterbargRHS_pos zero_lt_one zero_lt_one hα0 hα2 hℓ hx_pos
    have hlt : P.real {ω | ((a₃ ε * (i : ℝ) + b₃ ε) * ε) ≤
          blockMaxLong Y (ℓParam ρ ε) (sParam ε) i ω} /
        pickandsPiterbargRHS 1 1 α (ℓParam ρ ε) ((a₃ ε * (i : ℝ) + b₃ ε) * ε) < 1 + η₁ := by
      have h1 := (abs_lt.mp hrat).2
      have hset_eq :
          {ω | ((a₃ ε * (i : ℝ) + b₃ ε) * ε) ≤ blockMaxLong Y (ℓParam ρ ε) (sParam ε) i ω} =
          {ω | ((a₃ ε * (i : ℝ) + b₃ ε) * ε) ≤
            sSup ((Y · ω) '' Set.Icc ((ℓParam ρ ε + sParam ε) * (i : ℝ))
              ((ℓParam ρ ε + sParam ε) * (i : ℝ) + ℓParam ρ ε))} := rfl
      rw [hset_eq]
      linarith
    exact ((div_lt_iff₀ hrhs_pos).mp hlt).le
  have hp_le_m : ∀ i ∈ I₁, 0 ≤ p_blk i ∧ p_blk i ≤ m := by
    intro i hi
    refine ⟨measureReal_nonneg, ?_⟩
    have hi_mem := (mem_finsetI1_iff hℓs).mp hi
    have hx_ge : θ₃ ε * ε ≤ (a₃ ε * (i : ℝ) + b₃ ε) * ε := by
      refine mul_le_mul_of_nonneg_right ?_ hε.le
      dsimp only [θ₃, a₃, b₃]; linarith [hi_mem.1]
    have hrhs_mono :
        pickandsPiterbargRHS 1 1 α (ℓParam ρ ε) ((a₃ ε * (i : ℝ) + b₃ ε) * ε) ≤
          pickandsPiterbargRHS 1 1 α (ℓParam ρ ε) (θ₃ ε * ε) := by
      rw [pickandsPiterbargRHS_eq_pickandsPrefactor, pickandsPiterbargRHS_eq_pickandsPrefactor,
        div_one, div_one, one_pow, mul_one]
      have h1 := hanti hθ₃_x₀ (le_trans hθ₃_x₀ hx_ge) hx_ge
      simp only [laplaceTailFun_apply] at h1
      have hrew (x : ℝ) :
          pickandsPrefactor 1 α * ℓParam ρ ε * x ^ (2 / α - 1) * Real.exp (-(x ^ 2) / 2) =
            (pickandsPrefactor 1 α * ℓParam ρ ε) *
              (x ^ (2 / α - 1) * Real.exp (-(x ^ 2 / 2))) := by
        rw [neg_div]; ring
      rw [hrew, hrew]
      exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hc_pos.le hℓ.le)
    have h1 := (hp_split i hi).trans (add_le_add (hp_pickands i hi) le_rfl)
    have h2 : (1 + η₁) * pickandsPiterbargRHS 1 1 α (ℓParam ρ ε) (θ₃ ε * ε) < m / 2 := by
      have := (lt_div_iff₀ (show (0 : ℝ) < 2 * (1 + η₁) by positivity)).mp hrhs_lt
      linarith
    have h3 := mul_le_mul_of_nonneg_left hrhs_mono (show (0 : ℝ) ≤ 1 + η₁ by positivity)
    linarith
  have hsum_le :
      ∑ i ∈ I₁, p_blk i ≤
        (1 + η₁) * (c * ℓParam ρ ε * laplaceSumTail α (θ₃ ε) (a₃ ε) (b₃ ε) ε) +
        (I₁.card : ℝ) * qParam ρ ε := by
    have h1 :
        ∑ i ∈ I₁, p_blk i ≤
          (∑ i ∈ I₁, (1 + η₁) *
            pickandsPiterbargRHS 1 1 α (ℓParam ρ ε) ((a₃ ε * (i : ℝ) + b₃ ε) * ε)) +
          (I₁.card : ℝ) * qParam ρ ε := by
      have hsum1 := Finset.sum_le_sum fun i hi ↦
        (hp_split i hi).trans (add_le_add (hp_pickands i hi) le_rfl)
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum1
      exact hsum1
    refine h1.trans (add_le_add ?_ le_rfl)
    have hsumm3 := summable_laplace_sum (2 / α - 1) (θ := θ₃ ε) (a := a₃ ε) (b := b₃ ε) hε hℓs
    have hfin_le :
        ∑ i ∈ I₁,
            (if θ₃ ε ≤ a₃ ε * (i : ℝ) + b₃ ε then
                ((a₃ ε * (i : ℝ) + b₃ ε) * ε) ^ (2 / α - 1) *
                  Real.exp (-((a₃ ε * (i : ℝ) + b₃ ε) * ε) ^ 2 / 2)
              else 0) ≤ laplaceSumTail α (θ₃ ε) (a₃ ε) (b₃ ε) ε := by
      refine hsumm3.sum_le_tsum I₁ fun i _ ↦ ?_
      split_ifs with hcond
      · have hpos : 0 < (a₃ ε * (i : ℝ) + b₃ ε) * ε :=
          lt_of_lt_of_le hθ₃_pos (mul_le_mul_of_nonneg_right hcond hε.le)
        exact mul_nonneg (Real.rpow_nonneg hpos.le _) (Real.exp_nonneg _)
      · exact le_rfl
    have hrew :
        ∑ i ∈ I₁, (1 + η₁) *
            pickandsPiterbargRHS 1 1 α (ℓParam ρ ε) ((a₃ ε * (i : ℝ) + b₃ ε) * ε) =
          (1 + η₁) * (c * ℓParam ρ ε *
            ∑ i ∈ I₁, if θ₃ ε ≤ a₃ ε * (i : ℝ) + b₃ ε then
                ((a₃ ε * (i : ℝ) + b₃ ε) * ε) ^ (2 / α - 1) *
                  Real.exp (-((a₃ ε * (i : ℝ) + b₃ ε) * ε) ^ 2 / 2)
              else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_mem := (mem_finsetI1_iff hℓs).mp hi
      have hcond : θ₃ ε ≤ a₃ ε * (i : ℝ) + b₃ ε := by dsimp only [θ₃, a₃, b₃]; linarith [hi_mem.1]
      rw [pickandsPiterbargRHS_eq_pickandsPrefactor, div_one, one_pow, mul_one]
      simp only [hcond, ↓reduceIte, c]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hfin_le (mul_nonneg hc_pos.le hℓ.le)) (by positivity)
  have hS_upper : (1 - m)⁻¹ * ∑ i ∈ I₁, p_blk i < L₀ + 3 * γ / 4 := by
    have hη₁L : η₁ * L₀ ≤ γ / 8 := by
      have hmin : η₁ ≤ γ / (8 * L₀) := min_le_right _ _
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * L₀)).mp hmin
      linarith
    have hη₁_half : η₁ ≤ 1 / 2 := min_le_left _ _
    have hsum_bound : ∑ i ∈ I₁, p_blk i < L₀ + γ / 2 := by
      have h2 := mul_lt_mul_of_pos_left hsum3_lt (show (0 : ℝ) < 1 + η₁ by positivity)
      nlinarith
    have hm_le : m ≤ γ / (4 * L₀ + 3 * γ) := min_le_right _ _
    have hm_mul : m * (L₀ + 3 * γ / 4) ≤ γ / 4 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * L₀ + 3 * γ)).mp hm_le
      nlinarith
    rw [inv_mul_lt_iff₀ (sub_pos.mpr hm_lt1)]
    nlinarith
  have hexp_ge : Real.exp (-L₀) - η / 2 ≤ ∏ i ∈ I₁, (1 - p_blk i) := by
    have hexp_low := exp_neg_mul_sum_le_prod_one_sub hm_lt1 hp_le_m
    have hmono : Real.exp (-(L₀ + 3 * γ / 4)) ≤ Real.exp (-((1 - m)⁻¹ * ∑ i ∈ I₁, p_blk i)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hdist : dist (L₀ + 3 * γ / 4) L₀ < γ := by
      rw [Real.dist_eq, show L₀ + 3 * γ / 4 - L₀ = 3 * γ / 4 by ring, abs_of_pos (by positivity)]
      linarith
    have hball := hγ_ball hdist
    rw [Real.dist_eq] at hball
    exact le_trans (by linarith [(abs_lt.mp hball).1]) (hmono.trans hexp_low)
  linarith [hslep, hQ₁_le, hQ₂_eq, hexp_ge, hq_η]

/-- Exact convergence of $1 - \mathbb{P}(E_1)$ to $\exp(-c e^{-r})$ at unit scale ($v = Q = 1$). -/
theorem tendsto_one_sub_eventE1
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hloc : HasLocalCovExpansion ρ 1 1 α) (hdec : HasLogCovDecay ρ)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (r : ℝ) :
    Tendsto (fun ε ↦
        1 - P.real (eventE1 Y (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
          (cutoffSigma α 1 (RParam ρ) ε) ε))
      (𝓝[>] 0)
      (𝓝 (Real.exp (-(pickandsPrefactor 1 α * Real.exp (-r))))) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [eventually_one_sub_eventE1_le hY hloc hdec hα0 hα2 r (half_pos hη),
    eventually_le_one_sub_eventE1 hY hloc hdec hα0 hα2 r (half_pos hη)] with ε hup hlo
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end

end Papers.arxiv_2012_03222
