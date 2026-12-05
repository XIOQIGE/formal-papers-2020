module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Kumar, Barry Cardiff, Mark F.
   Flanagan, "NOMA-Based Cooperative Relaying with Receive Diversity in Nakagami-m Fading
   Channels", arXiv:2011.11692 (v1), https://arxiv.org/abs/2011.11692. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IncompleteGammaLaplace
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2011_11692.SystemModel
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Algebra.Order.Antidiag.Pi
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Nakagami.Moments
import TauCeti.Probability.Distributions.Relations

/-!
# Performance Analysis of CRS-NOMA with Selection Combining

Formalization of the selection combining (SC) performance analysis from Section III-A,
Section III-C, and Appendix A of *NOMA-Based Cooperative Relaying with Receive Diversity in
Nakagami-$m$ Fading Channels* (`arXiv:2011.11692v1`):

* Exact CDF of SC effective channel gains and multinomial expansion for integer Nakagami shape
  parameters $m \in \mathbb{Z}_+$ (`cdf_scGain_eq_regularizedGamma_pow`,
  `cdf_scGain_eq_one_add_sum`, Appendix A, Eq. (29)).
* Survival functions of the bottleneck channel gains $X = \min[g_{sr}, g_{sd}]$ and
  $Y = \min[g_{sr} a_2, g_{rd}]$ (`one_sub_cdf_scMinGain1`, `one_sub_cdf_scMinGain2`,
  Eqs. (5) and (30)).
* Closed-form ergodic rates $\bar{C}_{s_1,\mathrm{SC}}$, $\bar{C}_{s_2,\mathrm{SC}}$, and
  $\bar{C}_{\mathrm{SC}}$ (`ergodicRateS1SC_eq_closed`, Theorem 1, Eq. (2);
  `ergodicRateS2SC_eq_closed`, Proposition 1, Eq. (4); `ergodicRateSC_eq_closed`,
  Eq. (6)) together with Rayleigh ($m = 1$) and single-antenna ($N_r = N_d = 1$) reductions.
* Closed-form outage probability $P_{\mathrm{SC}}$ (`outageProbSC_eq_closed`, Eq. (12)) and
  joint instantiation on a non-degenerate Nakagami-$m$ channel space
  (`sc_channel_model_nonvacuous`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_11692

open MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### SC Effective Channel Gain CDFs -/

private theorem iIndepFun_linkGain {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N : ℕ}
    {h : Fin N → Ω₀ → ℂ} (hindep : ProbabilityTheory.iIndepFun h P) :
    ProbabilityTheory.iIndepFun (fun i ↦ linkGain (h i)) P := by
  have hcomp : (fun i ↦ linkGain (h i)) = fun i ω ↦ ‖h i ω‖ ^ 2 := by
    ext i ω
    exact linkGain_apply (h i) ω
  rw [hcomp]
  exact hindep.comp (fun _ (z : ℂ) ↦ ‖z‖ ^ 2) (fun _ ↦ (continuous_norm.pow 2).measurable)

private theorem hasLaw_linkGain_gamma {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {m : ℕ} (hm : 1 ≤ m) {Ω : ℝ} (hΩ : 0 < Ω) {f : Ω₀ → ℂ}
    (hlaw : HasLaw (fun ω ↦ ‖f ω‖) (TauCeti.Probability.nakagamiMeasure m Ω) P) :
    HasLaw (linkGain f) (ProbabilityTheory.gammaMeasure (m : ℝ) ((m : ℝ) / Ω)) P := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hgamma := TauCeti.Probability.hasLaw_gammaMeasure_of_hasLaw_nakagamiMeasure hm_pos hΩ hlaw
  have heq : linkGain f = fun ω ↦ ‖f ω‖ ^ 2 := by
    ext ω
    exact linkGain_apply f ω
  rwa [heq]

/-- Exact CDF of an $N$-branch SC effective channel gain
$g = \max_{1 \le i \le N} |h_i|^2$ under i.i.d. Nakagami-$m$ fading (Appendix A, first equality
in Eq. (29)). -/
theorem cdf_scGain_eq_regularizedGamma_pow
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {Ω : ℝ} (hΩ : 0 < Ω) {h : Fin N → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun h P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖) (TauCeti.Probability.nakagamiMeasure m Ω) P)
    (x : ℝ) :
    ProbabilityTheory.cdf
        (P.map (fun ω ↦ Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ linkGain (h i) ω)))
        x =
      (TauCeti.regularizedGamma m ((m : ℝ) * x / Ω)) ^ N := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (m : ℝ) / Ω := div_pos hm_pos hΩ
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (m : ℝ) ((m : ℝ) / Ω)) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hm_pos hr_pos
  have hsup :
      (fun ω ↦ Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ linkGain (h i) ω)) =
        (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ linkGain (h i) ω)) := rfl
  rw [hsup,
    TauCeti.Probability.cdf_max_iid (iIndepFun_linkGain hindep)
      (fun i ↦ hasLaw_linkGain_gamma hm hΩ (hlaw i)) x,
    TauCeti.Probability.cdf_gammaMeasure_eq hm_pos hr_pos x, Fintype.card_fin]
  congr 1
  ring

/-- Exact CDF of the $S \to R$ SC effective channel gain $g_{sr}$. -/
theorem cdf_scGainSr_eq
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N_r m_sr : ℕ}
    (hNr : 1 ≤ N_r) (hm_sr : 1 ≤ m_sr) {Ω_sr : ℝ} (hΩ_sr : 0 < Ω_sr)
    {h_sr : Fin N_r → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun h_sr P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (x : ℝ) :
    ProbabilityTheory.cdf (P.map (scGainSr hNr h_sr)) x =
      (TauCeti.regularizedGamma m_sr ((m_sr : ℝ) * x / Ω_sr)) ^ N_r := by
  rw [scGainSr_def]
  exact cdf_scGain_eq_regularizedGamma_pow hNr hm_sr hΩ_sr hindep hlaw x

/-- Exact CDF of the $S \to D$ SC effective channel gain $g_{sd}$. -/
theorem cdf_scGainSd_eq
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N_d m_sd : ℕ}
    (hNd : 1 ≤ N_d) (hm_sd : 1 ≤ m_sd) {Ω_sd : ℝ} (hΩ_sd : 0 < Ω_sd)
    {h_sd : Fin N_d → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun h_sd P)
    (hlaw : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    (x : ℝ) :
    ProbabilityTheory.cdf (P.map (scGainSd hNd h_sd)) x =
      (TauCeti.regularizedGamma m_sd ((m_sd : ℝ) * x / Ω_sd)) ^ N_d := by
  rw [scGainSd_def]
  exact cdf_scGain_eq_regularizedGamma_pow hNd hm_sd hΩ_sd hindep hlaw x

/-- Exact CDF of the $R \to D$ SC effective channel gain $g_{rd}$. -/
theorem cdf_scGainRd_eq
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N_d m_rd : ℕ}
    (hNd : 1 ≤ N_d) (hm_rd : 1 ≤ m_rd) {Ω_rd : ℝ} (hΩ_rd : 0 < Ω_rd)
    {h_rd : Fin N_d → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun h_rd P)
    (hlaw : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P)
    (x : ℝ) :
    ProbabilityTheory.cdf (P.map (scGainRd hNd h_rd)) x =
      (TauCeti.regularizedGamma m_rd ((m_rd : ℝ) * x / Ω_rd)) ^ N_d := by
  rw [scGainRd_def]
  exact cdf_scGain_eq_regularizedGamma_pow hNd hm_rd hΩ_rd hindep hlaw x

private theorem continuousAt_regularizedGamma_pow (N m : ℕ) (Ω x : ℝ) :
    ContinuousAt (fun t : ℝ ↦ (TauCeti.regularizedGamma m ((m : ℝ) * t / Ω)) ^ N) x := by
  have hcont : Continuous (fun t : ℝ ↦ (TauCeti.regularizedGamma m ((m : ℝ) * t / Ω)) ^ N) := by
    fun_prop
  exact hcont.continuousAt

private theorem measurable_finset_sup' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hcons : (fun x ↦ (Finset.cons a t ha).sup' ⟨a, Finset.mem_cons_self a t⟩
        (fun i ↦ f i x)) = fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) := by
      ext x; exact Finset.sup'_cons ht _
    rw [hcons]
    exact (hf a (Finset.mem_cons_self a t)).sup (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem measurable_scGain_pi {N : ℕ} (hN : 1 ≤ N) :
    Measurable (fun v : Fin N → ℂ ↦
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ ‖v i‖ ^ 2)) :=
  measurable_finset_sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    (fun i (v : Fin N → ℂ) ↦ ‖v i‖ ^ 2)
    (fun i _ ↦ ((measurable_pi_apply i).norm).pow_const 2)

private theorem measurable_scGainSr {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r : ℕ} (hNr : 1 ≤ N_r)
    {h_sr : Fin N_r → Ω₀ → ℂ} (hm_sr : ∀ i, Measurable (h_sr i)) :
    Measurable (scGainSr hNr h_sr) := by
  have heq : scGainSr hNr h_sr =
      (fun v : Fin N_r → ℂ ↦
        Finset.univ.sup' ⟨⟨0, hNr⟩, Finset.mem_univ _⟩ (fun i ↦ ‖v i‖ ^ 2)) ∘
        (fun ω i ↦ h_sr i ω) := by
    ext ω
    simp [scGainSr_apply, linkGain_apply]
  rw [heq]
  exact (measurable_scGain_pi hNr).comp (Measurable.of_eval hm_sr)

private theorem measurable_scGainSd {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_d : ℕ} (hNd : 1 ≤ N_d)
    {h_sd : Fin N_d → Ω₀ → ℂ} (hm_sd : ∀ j, Measurable (h_sd j)) :
    Measurable (scGainSd hNd h_sd) := by
  have heq : scGainSd hNd h_sd =
      (fun v : Fin N_d → ℂ ↦
        Finset.univ.sup' ⟨⟨0, hNd⟩, Finset.mem_univ _⟩ (fun j ↦ ‖v j‖ ^ 2)) ∘
        (fun ω j ↦ h_sd j ω) := by
    ext ω
    simp [scGainSd_apply, linkGain_apply]
  rw [heq]
  exact (measurable_scGain_pi hNd).comp (Measurable.of_eval hm_sd)

private theorem measurable_scGainRd {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_d : ℕ} (hNd : 1 ≤ N_d)
    {h_rd : Fin N_d → Ω₀ → ℂ} (hm_rd : ∀ k, Measurable (h_rd k)) :
    Measurable (scGainRd hNd h_rd) := by
  have heq : scGainRd hNd h_rd =
      (fun v : Fin N_d → ℂ ↦
        Finset.univ.sup' ⟨⟨0, hNd⟩, Finset.mem_univ _⟩ (fun k ↦ ‖v k‖ ^ 2)) ∘
        (fun ω k ↦ h_rd k ω) := by
    ext ω
    simp [scGainRd_apply, linkGain_apply]
  rw [heq]
  exact (measurable_scGain_pi hNd).comp (Measurable.of_eval hm_rd)

private theorem cdf_scGain_mul_const_eq
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {Ω a₂ : ℝ} (hΩ : 0 < Ω) (ha₂ : 0 < a₂)
    {h : Fin N → Ω₀ → ℂ}
    (hm_h : ∀ i, Measurable (h i))
    (hindep : ProbabilityTheory.iIndepFun h P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖) (TauCeti.Probability.nakagamiMeasure m Ω) P)
    (x : ℝ) :
    ProbabilityTheory.cdf (P.map (fun ω ↦ scGainSr hN h ω * a₂)) x =
      (TauCeti.regularizedGamma m ((m : ℝ) * x / (a₂ * Ω))) ^ N := by
  have hmeas_g : Measurable (scGainSr hN h) := measurable_scGainSr hN hm_h
  have hmeas_ga : Measurable (fun ω ↦ scGainSr hN h ω * a₂) := hmeas_g.mul_const a₂
  have hpre : (fun ω ↦ scGainSr hN h ω * a₂) ⁻¹' Set.Iic x =
      (scGainSr hN h) ⁻¹' Set.Iic (x / a₂) := by
    ext ω
    simp only [mem_preimage, mem_Iic, le_div_iff₀ ha₂]
  have hmap :
      ProbabilityTheory.cdf (P.map (fun ω ↦ scGainSr hN h ω * a₂)) x =
        ProbabilityTheory.cdf (P.map (scGainSr hN h)) (x / a₂) := by
    rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real,
      Measure.real, Measure.real,
      Measure.map_apply hmeas_ga measurableSet_Iic,
      Measure.map_apply hmeas_g measurableSet_Iic, hpre]
  rw [hmap, cdf_scGainSr_eq hN hm hΩ hindep hlaw (x / a₂)]
  congr 2
  field_simp [hΩ.ne', ha₂.ne']

/-! ### Multinomial Index Sets, Coefficients, and Survival Functions -/

/-- Multinomial index set $\{k : \mathrm{Fin}(m + 1) \to \mathbb{N} \mid \sum_{j=0}^m k_j = N\}$. -/
def multinomialTuples (N m : ℕ) : Finset (Fin (m + 1) → ℕ) :=
  Finset.piAntidiag Finset.univ N

theorem multinomialTuples_def (N m : ℕ) :
    multinomialTuples N m = Finset.piAntidiag Finset.univ N := by
  unfold multinomialTuples; rfl

@[simp] theorem mem_multinomialTuples_iff {N m : ℕ} {k : Fin (m + 1) → ℕ} :
    k ∈ multinomialTuples N m ↔ ∑ j : Fin (m + 1), k j = N := by
  rw [multinomialTuples_def, Finset.mem_piAntidiag]
  simp

/-- Non-degenerate multinomial index set
$\{k : \mathrm{Fin}(m + 1) \to \mathbb{N} \mid \sum_{j=0}^m k_j = N \text{ and } k_0 \neq N\}$
appearing in the SC CDF and ergodic rate expansions (Appendix A, Eq. (29)). -/
def nonAllZeroTuples (N m : ℕ) : Finset (Fin (m + 1) → ℕ) :=
  (multinomialTuples N m).filter (fun k ↦ k 0 ≠ N)

theorem nonAllZeroTuples_def (N m : ℕ) :
    nonAllZeroTuples N m = (multinomialTuples N m).filter (fun k ↦ k 0 ≠ N) := by
  unfold nonAllZeroTuples; rfl

@[simp] theorem mem_nonAllZeroTuples_iff {N m : ℕ} {k : Fin (m + 1) → ℕ} :
    k ∈ nonAllZeroTuples N m ↔ (∑ j : Fin (m + 1), k j = N) ∧ k 0 ≠ N := by
  rw [nonAllZeroTuples_def, Finset.mem_filter, mem_multinomialTuples_iff]

/-- Polynomial degree $\tau = \sum_{\mu = 0}^{m - 1} \mu k_{\mu + 1}$ associated with a
multinomial tuple $k = (k_0, k_1, \ldots, k_m)$ (Appendix A, Eq. (29)). -/
def scExponent {m : ℕ} (k : Fin (m + 1) → ℕ) : ℕ :=
  ∑ μ : Fin m, (μ : ℕ) * k μ.succ

theorem scExponent_def {m : ℕ} :
    (scExponent : (Fin (m + 1) → ℕ) → ℕ) =
      fun k ↦ ∑ μ : Fin m, (μ : ℕ) * k μ.succ := by
  unfold scExponent; rfl

@[simp] theorem scExponent_apply {m : ℕ} (k : Fin (m + 1) → ℕ) :
    scExponent k = ∑ μ : Fin m, (μ : ℕ) * k μ.succ := by
  unfold scExponent; rfl

/-- Multinomial coefficient factor
$$\binom{N}{k_0, \ldots, k_m} (-1)^{N - k_0}
  \left[\prod_{\mu=0}^{m-1} \left(\frac{1}{\mu!}\right)^{k_{\mu+1}}\right]
  \left(\frac{m}{\Omega}\right)^{\tau}$$
in the SC CDF expansion (Appendix A, Eq. (29)). -/
def scCoeff (N m : ℕ) (Ω : ℝ) (k : Fin (m + 1) → ℕ) : ℝ :=
  (Nat.multinomial Finset.univ k : ℝ) * (-1 : ℝ) ^ (N - k 0) *
    (∏ μ : Fin m, (1 / ((μ : ℕ).factorial : ℝ)) ^ k μ.succ) *
    ((m : ℝ) / Ω) ^ scExponent k

theorem scCoeff_def (N m : ℕ) (Ω : ℝ) :
    scCoeff N m Ω = fun k ↦
      (Nat.multinomial Finset.univ k : ℝ) * (-1 : ℝ) ^ (N - k 0) *
        (∏ μ : Fin m, (1 / ((μ : ℕ).factorial : ℝ)) ^ k μ.succ) *
        ((m : ℝ) / Ω) ^ scExponent k := by
  unfold scCoeff; rfl

@[simp] theorem scCoeff_apply (N m : ℕ) (Ω : ℝ) (k : Fin (m + 1) → ℕ) :
    scCoeff N m Ω k =
      (Nat.multinomial Finset.univ k : ℝ) * (-1 : ℝ) ^ (N - k 0) *
        (∏ μ : Fin m, (1 / ((μ : ℕ).factorial : ℝ)) ^ k μ.succ) *
        ((m : ℝ) / Ω) ^ scExponent k := by
  unfold scCoeff; rfl

private theorem sum_succ_eq_sub_of_mem_multinomialTuples {N m : ℕ} {k : Fin (m + 1) → ℕ}
    (hk : k ∈ multinomialTuples N m) :
    ∑ μ : Fin m, k μ.succ = N - k 0 := by
  have hsum : ∑ j : Fin (m + 1), k j = N := (mem_multinomialTuples_iff.mp hk)
  rw [Fin.sum_univ_succ] at hsum
  omega

private theorem mem_multinomialTuples_eq_single_iff {N m : ℕ} {k : Fin (m + 1) → ℕ}
    (hk : k ∈ multinomialTuples N m) :
    k 0 = N ↔ k = Pi.single 0 N := by
  constructor
  · intro hk0
    have hrest : ∑ μ : Fin m, k μ.succ = 0 := by
      have hsub := sum_succ_eq_sub_of_mem_multinomialTuples hk
      omega
    have hzero : ∀ μ : Fin m, k μ.succ = 0 := fun μ ↦
      (Finset.sum_eq_zero_iff.mp hrest) μ (Finset.mem_univ μ)
    ext j
    refine Fin.cases ?_ ?_ j
    · simp [hk0]
    · intro μ
      simp [hzero μ]
  · rintro rfl
    simp

private theorem single_zero_mem_multinomialTuples (N m : ℕ) :
    (Pi.single 0 N : Fin (m + 1) → ℕ) ∈ multinomialTuples N m := by
  rw [mem_multinomialTuples_iff, Fin.sum_univ_succ]
  simp

private theorem scTerm_single_zero (N m : ℕ) (Ω x : ℝ) :
    scCoeff N m Ω (Pi.single 0 N : Fin (m + 1) → ℕ) *
        x ^ scExponent (Pi.single 0 N : Fin (m + 1) → ℕ) *
        Real.exp (-(((N - (Pi.single 0 N : Fin (m + 1) → ℕ) 0 : ℕ) : ℝ) * (m : ℝ) / Ω * x)) =
      1 := by
  simp [scCoeff_apply, scExponent_apply, Nat.multinomial_single]

private theorem regularizedGamma_pow_eq_one_add_sum
    {N m : ℕ} (hm : 1 ≤ m) {Ω x : ℝ} (hΩ : 0 < Ω) (hx : 0 ≤ x) :
    (TauCeti.regularizedGamma m ((m : ℝ) * x / Ω)) ^ N =
      1 + ∑ k ∈ nonAllZeroTuples N m,
        scCoeff N m Ω k * x ^ scExponent k *
          Real.exp (-(((N - k 0 : ℕ) : ℝ) * (m : ℝ) / Ω * x)) := by
  have hm_ne : m ≠ 0 := by omega
  have harg_nn : 0 ≤ (m : ℝ) * x / Ω := div_nonneg (mul_nonneg (Nat.cast_nonneg m) hx) hΩ.le
  rw [TauCeti.regularizedGamma_natCast hm_ne harg_nn]
  let f : Fin (m + 1) → ℝ := Fin.cases 1 (fun μ : Fin m ↦
    -(Real.exp (-((m : ℝ) * x / Ω)) *
      (((m : ℝ) * x / Ω) ^ (μ : ℕ) / ((μ : ℕ).factorial : ℝ))))
  have hf_sum :
      1 - Real.exp (-((m : ℝ) * x / Ω)) *
        ∑ μ ∈ Finset.range m, ((m : ℝ) * x / Ω) ^ μ / (μ.factorial : ℝ) =
      ∑ j : Fin (m + 1), f j := by
    rw [Fin.sum_univ_succ, ← Fin.sum_univ_eq_sum_range]
    simp only [f, Fin.cases_zero, Fin.cases_succ, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  rw [hf_sum, Finset.sum_pow_eq_sum_piAntidiag Finset.univ f N, ← multinomialTuples_def]
  have hterm :
      ∀ k ∈ multinomialTuples N m,
        (Nat.multinomial Finset.univ k : ℝ) * ∏ j : Fin (m + 1), f j ^ k j =
          scCoeff N m Ω k * x ^ scExponent k *
            Real.exp (-(((N - k 0 : ℕ) : ℝ) * (m : ℝ) / Ω * x)) := by
    intro k hk
    have hsub := sum_succ_eq_sub_of_mem_multinomialTuples hk
    rw [Fin.prod_univ_succ]
    simp only [f, Fin.cases_zero, Fin.cases_succ, one_pow, one_mul]
    have hfactor :
        ∀ μ : Fin m,
          (-(Real.exp (-((m : ℝ) * x / Ω)) *
            (((m : ℝ) * x / Ω) ^ (μ : ℕ) / ((μ : ℕ).factorial : ℝ)))) ^ k μ.succ =
          ((-1 : ℝ) ^ k μ.succ) *
            ((Real.exp (-((m : ℝ) * x / Ω))) ^ k μ.succ) *
            ((1 / ((μ : ℕ).factorial : ℝ)) ^ k μ.succ) *
            (((m : ℝ) / Ω) ^ ((μ : ℕ) * k μ.succ)) *
            (x ^ ((μ : ℕ) * k μ.succ)) := by
      intro μ
      have hbase :
          -(Real.exp (-((m : ℝ) * x / Ω)) *
            (((m : ℝ) * x / Ω) ^ (μ : ℕ) / ((μ : ℕ).factorial : ℝ))) =
          (-1 : ℝ) * Real.exp (-((m : ℝ) * x / Ω)) *
            (1 / ((μ : ℕ).factorial : ℝ)) * (((m : ℝ) / Ω) ^ (μ : ℕ)) * (x ^ (μ : ℕ)) := by
        rw [show (m : ℝ) * x / Ω = ((m : ℝ) / Ω) * x by ring, mul_pow]
        ring
      rw [hbase, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsub,
      ← Real.exp_nat_mul]
    simp only [scCoeff_apply, scExponent_apply]
    have hexp_arg :
        ((N - k 0 : ℕ) : ℝ) * -((m : ℝ) * x / Ω) =
          -(((N - k 0 : ℕ) : ℝ) * (m : ℝ) / Ω * x) := by
      ring
    rw [hexp_arg]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hsplit := Finset.sum_filter_add_sum_filter_not (multinomialTuples N m) (fun k ↦ k 0 ≠ N)
    (fun k ↦ scCoeff N m Ω k * x ^ scExponent k *
      Real.exp (-(((N - k 0 : ℕ) : ℝ) * (m : ℝ) / Ω * x)))
  rw [← hsplit, ← nonAllZeroTuples_def]
  have hsingle :
      (multinomialTuples N m).filter (fun k ↦ ¬ k 0 ≠ N) = {Pi.single 0 N} := by
    ext k
    simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
    exact ⟨fun ⟨hk, hk0⟩ ↦ (mem_multinomialTuples_eq_single_iff hk).mp hk0,
      fun h ↦ ⟨h ▸ single_zero_mem_multinomialTuples N m, (mem_multinomialTuples_eq_single_iff
        (h ▸ single_zero_mem_multinomialTuples N m)).mpr h⟩⟩
  rw [hsingle, Finset.sum_singleton, scTerm_single_zero, add_comm]

/-- Multinomial series expansion of the SC effective channel gain CDF $F_g(x)$ for integer
Nakagami shape parameter $m \in \mathbb{Z}_+$ and $x \ge 0$ (Appendix A, Eq. (29)). -/
theorem cdf_scGain_eq_one_add_sum
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {Ω : ℝ} (hΩ : 0 < Ω) {h : Fin N → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun h P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖) (TauCeti.Probability.nakagamiMeasure m Ω) P)
    {x : ℝ} (hx : 0 ≤ x) :
    ProbabilityTheory.cdf
        (P.map (fun ω ↦ Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ linkGain (h i) ω)))
        x =
      1 + ∑ k ∈ nonAllZeroTuples N m,
        scCoeff N m Ω k * x ^ scExponent k *
          Real.exp (-(((N - k 0 : ℕ) : ℝ) * (m : ℝ) / Ω * x)) := by
  rw [cdf_scGain_eq_regularizedGamma_pow hN hm hΩ hindep hlaw x]
  exact regularizedGamma_pow_eq_one_add_sum hm hΩ hx

private theorem one_sub_cdf_min_two_eq
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X Y : Ω₀ → ℝ} (hXm : Measurable X) (hYm : Measurable Y)
    (hindep2 : ProbabilityTheory.iIndepFun ![X, Y] P) (x : ℝ) :
    1 - ProbabilityTheory.cdf (P.map (fun ω ↦ min (X ω) (Y ω))) x =
      (1 - ProbabilityTheory.cdf (P.map X) x) * (1 - ProbabilityTheory.cdf (P.map Y) x) := by
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hXm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply hYm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let Z : Fin 2 → Ω₀ → ℝ := ![X, Y]
  let μs : Fin 2 → Measure ℝ := ![P.map X, P.map Y]
  have : ∀ i : Fin 2, IsProbabilityMeasure (μs i) := by
    intro i
    fin_cases i <;> assumption
  have hlaw2 : ∀ i, HasLaw (Z i) (μs i) P := by
    intro i
    fin_cases i
    · exact ⟨hXm.aemeasurable, rfl⟩
    · exact ⟨hYm.aemeasurable, rfl⟩
  have hmin_eq :
      (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Z i ω)) =
        fun ω ↦ min (X ω) (Y ω) := by
    ext ω
    simp [Z, Fin.univ_succ]
  have hcdf := TauCeti.Probability.cdf_min_indep hindep2 hlaw2 x
  rw [hmin_eq, Fin.prod_univ_two] at hcdf
  simp only [μs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hcdf
  rw [hcdf]
  ring

private theorem iIndepFun_two_blocks
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N₁ N₂ : ℕ}
    {h₁ : Fin N₁ → Ω₀ → ℂ} {h₂ : Fin N₂ → Ω₀ → ℂ}
    (hm₁ : ∀ i, Measurable (h₁ i)) (hm₂ : ∀ j, Measurable (h₂ j))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h₁ h₂) P)
    {Φ₁ : (Fin N₁ → ℂ) → ℝ} {Φ₂ : (Fin N₂ → ℂ) → ℝ}
    (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂) :
    ProbabilityTheory.iIndepFun
      ![fun ω ↦ Φ₁ (fun i ↦ h₁ i ω), fun ω ↦ Φ₂ (fun j ↦ h₂ j ω)] P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let I := Fin N₁ ⊕ Fin N₂
  let m₀ : I → MeasurableSpace Ω₀ :=
    fun idx ↦ (inferInstance : MeasurableSpace ℂ).comap (Sum.elim h₁ h₂ idx)
  have hm₀_le : ∀ idx, m₀ idx ≤ ‹MeasurableSpace Ω₀› := by
    intro idx
    rcases idx with i | j
    · exact (hm₁ i).comap_le
    · exact (hm₂ j).comap_le
  let S₀ : Set I := Set.range Sum.inl
  let S₁ : Set I := Set.range Sum.inr
  let M : Fin 2 → MeasurableSpace Ω₀ := ![⨆ idx ∈ S₀, m₀ idx, ⨆ idx ∈ S₁, m₀ idx]
  have hdisj : Disjoint S₀ S₁ := by
    rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  have h0_1 : Indep (M 0) (M 1) P :=
    indep_iSup_of_disjoint hm₀_le hindep.iIndep hdisj
  rw [Indep_iff] at h0_1
  have hindep_M : ProbabilityTheory.iIndep M P := by
    rw [iIndep_iff]
    intro T f hf
    let g : Fin 2 → Set Ω₀ := fun r ↦ if r ∈ T then f r else Set.univ
    have hmem : ∀ r : Fin 2, MeasurableSet[M r] (g r) := by
      intro r; dsimp [g]; split_ifs with hr
      · exact hf r hr
      · exact MeasurableSet.univ
    have hprod_eq : ∏ r ∈ T, P (f r) = P (g 0) * P (g 1) := by
      have h1 : ∏ r ∈ (Finset.univ : Finset (Fin 2)), P (g r) = ∏ r ∈ T, P (f r) := by
        rw [← Finset.prod_subset (Finset.subset_univ T) (fun r _ hr ↦ by simp [g, hr])]
        exact Finset.prod_congr rfl fun r hr ↦ by simp [g, hr]
      rw [← h1, Fin.prod_univ_two]
    have hinter_eq : (⋂ r ∈ T, f r) = g 0 ∩ g 1 := by
      ext ω
      simp only [mem_iInter, mem_inter_iff]
      refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ r hr ↦ ?_⟩
      · dsimp [g]; split_ifs with hr; exacts [h 0 hr, trivial]
      · dsimp [g]; split_ifs with hr; exacts [h 1 hr, trivial]
      · have hite : ∀ k : Fin 2, k ∈ T → g k = f k :=
          fun k hk ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot
        match r with
        | ⟨0, isLt⟩ =>
          have h0' : ω ∈ g ⟨0, isLt⟩ := h0
          rwa [hite ⟨0, isLt⟩ hr] at h0'
        | ⟨1, isLt⟩ =>
          have h1' : ω ∈ g ⟨1, isLt⟩ := h1
          rwa [hite ⟨1, isLt⟩ hr] at h1'
    rw [hinter_eq, hprod_eq, h0_1 _ _ (hmem 0) (hmem 1)]
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le hindep_M fun r ↦ ?_
  match r with
  | ⟨0, _⟩ =>
    change MeasurableSpace.comap (fun ω ↦ Φ₁ (fun i ↦ h₁ i ω)) inferInstance ≤
      ⨆ idx ∈ S₀, m₀ idx
    have h0 : Measurable[⨆ idx ∈ S₀, m₀ idx] (fun ω ↦ Φ₁ (fun i ↦ h₁ i ω)) :=
      hΦ₁.comp (@Measurable.of_eval _ _ _ (⨆ idx ∈ S₀, m₀ idx) _ _ fun i ↦
        (comap_measurable (Sum.elim h₁ h₂ (Sum.inl i))).mono
          (le_biSup (f := m₀) (s := S₀) ⟨i, rfl⟩) le_rfl)
    exact h0.comap_le
  | ⟨1, _⟩ =>
    change MeasurableSpace.comap (fun ω ↦ Φ₂ (fun j ↦ h₂ j ω)) inferInstance ≤
      ⨆ idx ∈ S₁, m₀ idx
    have h1 : Measurable[⨆ idx ∈ S₁, m₀ idx] (fun ω ↦ Φ₂ (fun j ↦ h₂ j ω)) :=
      hΦ₂.comp (@Measurable.of_eval _ _ _ (⨆ idx ∈ S₁, m₀ idx) _ _ fun j ↦
        (comap_measurable (Sum.elim h₁ h₂ (Sum.inr j))).mono
          (le_biSup (f := m₀) (s := S₁) ⟨j, rfl⟩) le_rfl)
    exact h1.comap_le

private theorem precomp_sum_inl {Ω₀ ι₁ ι₂ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {h₁ : ι₁ → Ω₀ → ℂ} {h₂ : ι₂ → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h₁ h₂) P) :
    ProbabilityTheory.iIndepFun h₁ P := by
  have hpre := hindep.precomp (g := Sum.inl) Sum.inl_injective
  exact hpre

private theorem precomp_sum_inr {Ω₀ ι₁ ι₂ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {h₁ : ι₁ → Ω₀ → ℂ} {h₂ : ι₂ → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h₁ h₂) P) :
    ProbabilityTheory.iIndepFun h₂ P := by
  have hpre := hindep.precomp (g := Sum.inr) Sum.inr_injective
  exact hpre

private theorem prod_one_sub_regularizedGamma_pow_eq_double_sum
    {N₁ N₂ m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {Ω₁ Ω₂ x : ℝ} (hΩ₁ : 0 < Ω₁) (hΩ₂ : 0 < Ω₂) (hx : 0 ≤ x) :
    (1 - (TauCeti.regularizedGamma m₁ ((m₁ : ℝ) * x / Ω₁)) ^ N₁) *
      (1 - (TauCeti.regularizedGamma m₂ ((m₂ : ℝ) * x / Ω₂)) ^ N₂) =
    ∑ k ∈ nonAllZeroTuples N₁ m₁, ∑ l ∈ nonAllZeroTuples N₂ m₂,
      (scCoeff N₁ m₁ Ω₁ k * scCoeff N₂ m₂ Ω₂ l) *
        x ^ (scExponent k + scExponent l) *
        Real.exp (-((((N₁ - k 0 : ℕ) : ℝ) * (m₁ : ℝ) / Ω₁ +
          ((N₂ - l 0 : ℕ) : ℝ) * (m₂ : ℝ) / Ω₂) * x)) := by
  rw [regularizedGamma_pow_eq_one_add_sum hm₁ hΩ₁ hx,
    regularizedGamma_pow_eq_one_add_sum hm₂ hΩ₂ hx]
  have h1 :
      1 - (1 + ∑ k ∈ nonAllZeroTuples N₁ m₁,
        scCoeff N₁ m₁ Ω₁ k * x ^ scExponent k *
          Real.exp (-(((N₁ - k 0 : ℕ) : ℝ) * (m₁ : ℝ) / Ω₁ * x))) =
      -(∑ k ∈ nonAllZeroTuples N₁ m₁,
        scCoeff N₁ m₁ Ω₁ k * x ^ scExponent k *
          Real.exp (-(((N₁ - k 0 : ℕ) : ℝ) * (m₁ : ℝ) / Ω₁ * x))) := by ring
  have h2 :
      1 - (1 + ∑ l ∈ nonAllZeroTuples N₂ m₂,
        scCoeff N₂ m₂ Ω₂ l * x ^ scExponent l *
          Real.exp (-(((N₂ - l 0 : ℕ) : ℝ) * (m₂ : ℝ) / Ω₂ * x))) =
      -(∑ l ∈ nonAllZeroTuples N₂ m₂,
        scCoeff N₂ m₂ Ω₂ l * x ^ scExponent l *
          Real.exp (-(((N₂ - l 0 : ℕ) : ℝ) * (m₂ : ℝ) / Ω₂ * x))) := by ring
  rw [h1, h2, neg_mul_neg, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hrearr :
      (scCoeff N₁ m₁ Ω₁ k * x ^ scExponent k *
        Real.exp (-(((N₁ - k 0 : ℕ) : ℝ) * (m₁ : ℝ) / Ω₁ * x))) *
      (scCoeff N₂ m₂ Ω₂ l * x ^ scExponent l *
        Real.exp (-(((N₂ - l 0 : ℕ) : ℝ) * (m₂ : ℝ) / Ω₂ * x))) =
      (scCoeff N₁ m₁ Ω₁ k * scCoeff N₂ m₂ Ω₂ l) *
        (x ^ scExponent k * x ^ scExponent l) *
        (Real.exp (-(((N₁ - k 0 : ℕ) : ℝ) * (m₁ : ℝ) / Ω₁ * x)) *
          Real.exp (-(((N₂ - l 0 : ℕ) : ℝ) * (m₂ : ℝ) / Ω₂ * x))) := by ring
  rw [hrearr, ← pow_add, ← Real.exp_add]
  congr 2
  ring

/-- Survival function $1 - F_X(x)$ of the bottleneck channel gain $X = \min[g_{sr}, g_{sd}]$
for symbol $s_1$ under SC (Appendix A, Eq. (30)). -/
theorem one_sub_cdf_scMinGain1
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_sd : 1 ≤ m_sd)
    {Ω_sr Ω_sd : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i))
    (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_sd) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    {x : ℝ} (hx : 0 ≤ x) :
    1 - ProbabilityTheory.cdf (P.map (scMinGain1 hNr hNd h_sr h_sd)) x =
      ∑ k ∈ nonAllZeroTuples N_r m_sr, ∑ l ∈ nonAllZeroTuples N_d m_sd,
        (scCoeff N_r m_sr Ω_sr k * scCoeff N_d m_sd Ω_sd l) *
          x ^ (scExponent k + scExponent l) *
          Real.exp (-((((N_r - k 0 : ℕ) : ℝ) * (m_sr : ℝ) / Ω_sr +
            ((N_d - l 0 : ℕ) : ℝ) * (m_sd : ℝ) / Ω_sd) * x)) := by
  have hind_pair : ProbabilityTheory.iIndepFun ![scGainSr hNr h_sr, scGainSd hNd h_sd] P := by
    have h2 := iIndepFun_two_blocks hm_h_sr hm_h_sd hindep
      (measurable_scGain_pi hNr) (measurable_scGain_pi hNd)
    convert h2 using 1
    ext idx ω
    fin_cases idx <;> simp [scGainSr_apply, scGainSd_apply, linkGain_apply]
  have hmin_eq :
      scMinGain1 hNr hNd h_sr h_sd =
        fun ω ↦ min (scGainSr hNr h_sr ω) (scGainSd hNd h_sd ω) := by
    ext ω
    exact scMinGain1_apply hNr hNd h_sr h_sd ω
  rw [hmin_eq,
    one_sub_cdf_min_two_eq (measurable_scGainSr hNr hm_h_sr)
      (measurable_scGainSd hNd hm_h_sd) hind_pair x,
    cdf_scGainSr_eq hNr hm_sr hΩ_sr (precomp_sum_inl hindep) hlaw_sr x,
    cdf_scGainSd_eq hNd hm_sd hΩ_sd (precomp_sum_inr hindep) hlaw_sd x]
  exact prod_one_sub_regularizedGamma_pow_eq_double_sum hm_sr hm_sd hΩ_sr hΩ_sd hx

/-- Survival function $1 - F_Y(x)$ of the bottleneck channel gain $Y = \min[g_{sr} a_2, g_{rd}]$
for symbol $s_2$ under SC (Section III-A, Eq. (5)). -/
theorem one_sub_cdf_scMinGain2
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N_r N_d m_sr m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_rd a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_rd) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P)
    {x : ℝ} (hx : 0 ≤ x) :
    1 - ProbabilityTheory.cdf (P.map (scMinGain2 hNr hNd a₂ h_sr h_rd)) x =
      ∑ k ∈ nonAllZeroTuples N_r m_sr, ∑ q ∈ nonAllZeroTuples N_d m_rd,
        (scCoeff N_r m_sr (a₂ * Ω_sr) k * scCoeff N_d m_rd Ω_rd q) *
          x ^ (scExponent k + scExponent q) *
          Real.exp (-((((N_r - k 0 : ℕ) : ℝ) * (m_sr : ℝ) / (a₂ * Ω_sr) +
            ((N_d - q 0 : ℕ) : ℝ) * (m_rd : ℝ) / Ω_rd) * x)) := by
  have hind_pair :
      ProbabilityTheory.iIndepFun
        ![fun ω ↦ scGainSr hNr h_sr ω * a₂, scGainRd hNd h_rd] P := by
    have h2 := iIndepFun_two_blocks hm_h_sr hm_h_rd hindep
      ((measurable_scGain_pi hNr).mul_const a₂) (measurable_scGain_pi hNd)
    convert h2 using 1
    ext idx ω
    fin_cases idx <;> simp [scGainSr_apply, scGainRd_apply, linkGain_apply]
  have hmin_eq :
      scMinGain2 hNr hNd a₂ h_sr h_rd =
        fun ω ↦ min (scGainSr hNr h_sr ω * a₂) (scGainRd hNd h_rd ω) := by
    ext ω
    exact scMinGain2_apply hNr hNd a₂ h_sr h_rd ω
  rw [hmin_eq,
    one_sub_cdf_min_two_eq ((measurable_scGainSr hNr hm_h_sr).mul_const a₂)
      (measurable_scGainRd hNd hm_h_rd) hind_pair x,
    cdf_scGain_mul_const_eq hNr hm_sr hΩ_sr ha₂ hm_h_sr (precomp_sum_inl hindep) hlaw_sr x,
    cdf_scGainRd_eq hNd hm_rd hΩ_rd (precomp_sum_inr hindep) hlaw_rd x]
  exact prod_one_sub_regularizedGamma_pow_eq_double_sum hm_sr hm_rd
    (mul_pos ha₂ hΩ_sr) hΩ_rd hx

/-! ### Closed-Form SC Ergodic Rates (Theorem 1 and Proposition 1) -/

/-- Closed-form ergodic rate expression for symbol $s_1$ in Nakagami-$m$ fading using SC in
CRS-NOMA (Theorem 1, Eq. (2)). -/
def closedErgodicRateS1SC (N_r N_d m_sr m_sd : ℕ) (Ω_sr Ω_sd ρ a₂ : ℝ) : ℝ :=
  (1 / (2 * Real.log 2)) *
    ∑ k ∈ nonAllZeroTuples N_r m_sr, ∑ l ∈ nonAllZeroTuples N_d m_sd,
      let τ := scExponent k
      let ω := scExponent l
      let ψ := ((N_r - k 0 : ℕ) : ℝ) * (m_sr : ℝ) / Ω_sr +
        ((N_d - l 0 : ℕ) : ℝ) * (m_sd : ℝ) / Ω_sd
      scCoeff N_r m_sr Ω_sr k * scCoeff N_d m_sd Ω_sd l *
        (Real.Gamma (((τ + ω : ℕ) : ℝ) + 1) / ρ ^ (τ + ω)) *
        (Real.exp (ψ / ρ) * Real.upperIncompleteGamma (-((τ + ω : ℕ) : ℝ)) (ψ / ρ) -
          (1 / a₂ ^ (τ + ω)) * Real.exp (ψ / (ρ * a₂)) *
            Real.upperIncompleteGamma (-((τ + ω : ℕ) : ℝ)) (ψ / (ρ * a₂)))

theorem closedErgodicRateS1SC_def (N_r N_d m_sr m_sd : ℕ) :
    closedErgodicRateS1SC N_r N_d m_sr m_sd = fun Ω_sr Ω_sd ρ a₂ ↦
      (1 / (2 * Real.log 2)) *
        ∑ k ∈ nonAllZeroTuples N_r m_sr, ∑ l ∈ nonAllZeroTuples N_d m_sd,
          let τ := scExponent k
          let ω := scExponent l
          let ψ := ((N_r - k 0 : ℕ) : ℝ) * (m_sr : ℝ) / Ω_sr +
            ((N_d - l 0 : ℕ) : ℝ) * (m_sd : ℝ) / Ω_sd
          scCoeff N_r m_sr Ω_sr k * scCoeff N_d m_sd Ω_sd l *
            (Real.Gamma (((τ + ω : ℕ) : ℝ) + 1) / ρ ^ (τ + ω)) *
            (Real.exp (ψ / ρ) * Real.upperIncompleteGamma (-((τ + ω : ℕ) : ℝ)) (ψ / ρ) -
              (1 / a₂ ^ (τ + ω)) * Real.exp (ψ / (ρ * a₂)) *
                Real.upperIncompleteGamma (-((τ + ω : ℕ) : ℝ)) (ψ / (ρ * a₂))) := by
  unfold closedErgodicRateS1SC; rfl

@[simp] theorem closedErgodicRateS1SC_apply (N_r N_d m_sr m_sd : ℕ) (Ω_sr Ω_sd ρ a₂ : ℝ) :
    closedErgodicRateS1SC N_r N_d m_sr m_sd Ω_sr Ω_sd ρ a₂ =
      (1 / (2 * Real.log 2)) *
        ∑ k ∈ nonAllZeroTuples N_r m_sr, ∑ l ∈ nonAllZeroTuples N_d m_sd,
          let τ := scExponent k
          let ω := scExponent l
          let ψ := ((N_r - k 0 : ℕ) : ℝ) * (m_sr : ℝ) / Ω_sr +
            ((N_d - l 0 : ℕ) : ℝ) * (m_sd : ℝ) / Ω_sd
          scCoeff N_r m_sr Ω_sr k * scCoeff N_d m_sd Ω_sd l *
            (Real.Gamma (((τ + ω : ℕ) : ℝ) + 1) / ρ ^ (τ + ω)) *
            (Real.exp (ψ / ρ) * Real.upperIncompleteGamma (-((τ + ω : ℕ) : ℝ)) (ψ / ρ) -
              (1 / a₂ ^ (τ + ω)) * Real.exp (ψ / (ρ * a₂)) *
                Real.upperIncompleteGamma (-((τ + ω : ℕ) : ℝ)) (ψ / (ρ * a₂))) := by
  unfold closedErgodicRateS1SC; rfl

/-- Closed-form ergodic rate expression for symbol $s_2$ in Nakagami-$m$ fading using SC in
CRS-NOMA (Proposition 1, Eq. (4)). -/
def closedErgodicRateS2SC (N_r N_d m_sr m_rd : ℕ) (Ω_sr Ω_rd ρ a₂ : ℝ) : ℝ :=
  (1 / (2 * Real.log 2)) *
    ∑ k ∈ nonAllZeroTuples N_r m_sr, ∑ q ∈ nonAllZeroTuples N_d m_rd,
      let τ := scExponent k
      let υ := scExponent q
      let α := ((N_r - k 0 : ℕ) : ℝ) * (m_sr : ℝ) / (a₂ * Ω_sr) +
        ((N_d - q 0 : ℕ) : ℝ) * (m_rd : ℝ) / Ω_rd
      scCoeff N_r m_sr (a₂ * Ω_sr) k * scCoeff N_d m_rd Ω_rd q *
        (Real.Gamma (((τ + υ : ℕ) : ℝ) + 1) / ρ ^ (τ + υ)) *
        Real.exp (α / ρ) * Real.upperIncompleteGamma (-((τ + υ : ℕ) : ℝ)) (α / ρ)

theorem closedErgodicRateS2SC_def (N_r N_d m_sr m_rd : ℕ) :
    closedErgodicRateS2SC N_r N_d m_sr m_rd = fun Ω_sr Ω_rd ρ a₂ ↦
      (1 / (2 * Real.log 2)) *
        ∑ k ∈ nonAllZeroTuples N_r m_sr, ∑ q ∈ nonAllZeroTuples N_d m_rd,
          let τ := scExponent k
          let υ := scExponent q
          let α := ((N_r - k 0 : ℕ) : ℝ) * (m_sr : ℝ) / (a₂ * Ω_sr) +
            ((N_d - q 0 : ℕ) : ℝ) * (m_rd : ℝ) / Ω_rd
          scCoeff N_r m_sr (a₂ * Ω_sr) k * scCoeff N_d m_rd Ω_rd q *
            (Real.Gamma (((τ + υ : ℕ) : ℝ) + 1) / ρ ^ (τ + υ)) *
            Real.exp (α / ρ) * Real.upperIncompleteGamma (-((τ + υ : ℕ) : ℝ)) (α / ρ) := by
  unfold closedErgodicRateS2SC; rfl

@[simp] theorem closedErgodicRateS2SC_apply (N_r N_d m_sr m_rd : ℕ) (Ω_sr Ω_rd ρ a₂ : ℝ) :
    closedErgodicRateS2SC N_r N_d m_sr m_rd Ω_sr Ω_rd ρ a₂ =
      (1 / (2 * Real.log 2)) *
        ∑ k ∈ nonAllZeroTuples N_r m_sr, ∑ q ∈ nonAllZeroTuples N_d m_rd,
          let τ := scExponent k
          let υ := scExponent q
          let α := ((N_r - k 0 : ℕ) : ℝ) * (m_sr : ℝ) / (a₂ * Ω_sr) +
            ((N_d - q 0 : ℕ) : ℝ) * (m_rd : ℝ) / Ω_rd
          scCoeff N_r m_sr (a₂ * Ω_sr) k * scCoeff N_d m_rd Ω_rd q *
            (Real.Gamma (((τ + υ : ℕ) : ℝ) + 1) / ρ ^ (τ + υ)) *
            Real.exp (α / ρ) * Real.upperIncompleteGamma (-((τ + υ : ℕ) : ℝ)) (α / ρ) := by
  unfold closedErgodicRateS2SC; rfl

/-- Total closed-form ergodic sum rate
$\bar{C}_{\mathrm{SC}} = \bar{C}_{s_1,\mathrm{SC}} + \bar{C}_{s_2,\mathrm{SC}}$
for CRS-NOMA with SC (Eq. (6)). -/
def closedErgodicRateSC (N_r N_d m_sr m_sd m_rd : ℕ) (Ω_sr Ω_sd Ω_rd ρ a₂ : ℝ) : ℝ :=
  closedErgodicRateS1SC N_r N_d m_sr m_sd Ω_sr Ω_sd ρ a₂ +
    closedErgodicRateS2SC N_r N_d m_sr m_rd Ω_sr Ω_rd ρ a₂

theorem closedErgodicRateSC_def (N_r N_d m_sr m_sd m_rd : ℕ) :
    closedErgodicRateSC N_r N_d m_sr m_sd m_rd = fun Ω_sr Ω_sd Ω_rd ρ a₂ ↦
      closedErgodicRateS1SC N_r N_d m_sr m_sd Ω_sr Ω_sd ρ a₂ +
        closedErgodicRateS2SC N_r N_d m_sr m_rd Ω_sr Ω_rd ρ a₂ := by
  unfold closedErgodicRateSC; rfl

@[simp] theorem closedErgodicRateSC_apply (N_r N_d m_sr m_sd m_rd : ℕ)
    (Ω_sr Ω_sd Ω_rd ρ a₂ : ℝ) :
    closedErgodicRateSC N_r N_d m_sr m_sd m_rd Ω_sr Ω_sd Ω_rd ρ a₂ =
      closedErgodicRateS1SC N_r N_d m_sr m_sd Ω_sr Ω_sd ρ a₂ +
        closedErgodicRateS2SC N_r N_d m_sr m_rd Ω_sr Ω_rd ρ a₂ := by
  unfold closedErgodicRateSC; rfl

private theorem integrable_finset_sum_aux {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    (s : Finset ι) {f : ι → Ω₀ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero Ω₀ ℝ P
  | @insert a t ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_aux {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    (s : Finset ι) {f : ι → Ω₀ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a t))
        (integrable_finset_sum_aux t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private theorem integrable_log_one_add_mul_of_le_sum_norm_sq
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N m : ℕ}
    {Ω c : ℝ} (hc : 0 < c)
    {h : Fin N → Ω₀ → ℂ}
    (hlaw : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖) (TauCeti.Probability.nakagamiMeasure m Ω) P)
    {Z : Ω₀ → ℝ} (hZm : Measurable Z)
    (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hZ_le : ∀ ω, Z ω ≤ ∑ i : Fin N, ‖h i ω‖ ^ 2) :
    Integrable (fun ω ↦ Real.log (1 + c * Z ω)) P := by
  have hint_sq : ∀ i : Fin N, Integrable (fun ω ↦ ‖h i ω‖ ^ 2) P := fun i ↦
    (hlaw i).integrable_comp (TauCeti.Probability.integrable_pow_nakagamiMeasure (m : ℝ) Ω 2)
  have hint_sum : Integrable (fun ω ↦ c * ∑ i : Fin N, ‖h i ω‖ ^ 2) P :=
    (integrable_finset_sum_aux Finset.univ fun i _ ↦ hint_sq i).const_mul c
  refine hint_sum.mono'
    ((Real.measurable_log.comp
      (measurable_const.add (measurable_const.mul hZm))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h1 : 0 ≤ c * Z ω := mul_nonneg hc.le (hZ0 ω)
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
  exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by nlinarith [hZ_le ω])

private theorem rate_param_pos_of_mem_nonAllZeroTuples
    {N₁ N₂ m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {Ω₁ Ω₂ : ℝ} (hΩ₁ : 0 < Ω₁) (hΩ₂ : 0 < Ω₂)
    {k : Fin (m₁ + 1) → ℕ} (hk : k ∈ nonAllZeroTuples N₁ m₁)
    {l : Fin (m₂ + 1) → ℕ} (hl : l ∈ nonAllZeroTuples N₂ m₂) :
    0 < ((N₁ - k 0 : ℕ) : ℝ) * (m₁ : ℝ) / Ω₁ + ((N₂ - l 0 : ℕ) : ℝ) * (m₂ : ℝ) / Ω₂ := by
  obtain ⟨hk_sum, hk0⟩ := mem_nonAllZeroTuples_iff.mp hk
  obtain ⟨hl_sum, hl0⟩ := mem_nonAllZeroTuples_iff.mp hl
  have hk_le : k 0 ≤ N₁ := by
    rw [← hk_sum, Fin.sum_univ_succ]
    omega
  have hl_le : l 0 ≤ N₂ := by
    rw [← hl_sum, Fin.sum_univ_succ]
    omega
  have h1 : 0 < ((N₁ - k 0 : ℕ) : ℝ) * (m₁ : ℝ) / Ω₁ :=
    div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))) hΩ₁
  have h2 : 0 < ((N₂ - l 0 : ℕ) : ℝ) * (m₂ : ℝ) / Ω₂ :=
    div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))) hΩ₂
  linarith

private theorem integral_Ioi_double_sum_div_one_add_mul
    {N₁ N₂ m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {Ω₁ Ω₂ c : ℝ} (hΩ₁ : 0 < Ω₁) (hΩ₂ : 0 < Ω₂) (hc : 0 < c) :
    ∫ x in Set.Ioi (0 : ℝ),
      (∑ k ∈ nonAllZeroTuples N₁ m₁, ∑ l ∈ nonAllZeroTuples N₂ m₂,
        (scCoeff N₁ m₁ Ω₁ k * scCoeff N₂ m₂ Ω₂ l) *
          x ^ (scExponent k + scExponent l) *
          Real.exp (-((((N₁ - k 0 : ℕ) : ℝ) * (m₁ : ℝ) / Ω₁ +
            ((N₂ - l 0 : ℕ) : ℝ) * (m₂ : ℝ) / Ω₂) * x))) / (1 + c * x) =
      ∑ k ∈ nonAllZeroTuples N₁ m₁, ∑ l ∈ nonAllZeroTuples N₂ m₂,
        let n := scExponent k + scExponent l
        let ψ := ((N₁ - k 0 : ℕ) : ℝ) * (m₁ : ℝ) / Ω₁ +
          ((N₂ - l 0 : ℕ) : ℝ) * (m₂ : ℝ) / Ω₂
        (scCoeff N₁ m₁ Ω₁ k * scCoeff N₂ m₂ Ω₂ l) *
          (Real.Gamma ((n : ℝ) + 1) / c ^ (n + 1) * Real.exp (ψ / c) *
            Real.upperIncompleteGamma (-(n : ℝ)) (ψ / c)) := by
  have hint_inner :
      ∀ k ∈ nonAllZeroTuples N₁ m₁, ∀ l ∈ nonAllZeroTuples N₂ m₂,
        IntegrableOn (fun x : ℝ ↦
          (scCoeff N₁ m₁ Ω₁ k * scCoeff N₂ m₂ Ω₂ l) *
            (x ^ (scExponent k + scExponent l) *
              Real.exp (-((((N₁ - k 0 : ℕ) : ℝ) * (m₁ : ℝ) / Ω₁ +
                ((N₂ - l 0 : ℕ) : ℝ) * (m₂ : ℝ) / Ω₂) * x)) / (1 + c * x)))
          (Set.Ioi 0) := by
    intro k hk l hl
    have hψ := rate_param_pos_of_mem_nonAllZeroTuples hm₁ hm₂ hΩ₁ hΩ₂ hk hl
    exact (Real.integrableOn_pow_mul_exp_neg_div_one_add_mul
      (scExponent k + scExponent l) hψ hc).const_mul _
  have hrewrite :
      ∫ x in Set.Ioi (0 : ℝ),
        (∑ k ∈ nonAllZeroTuples N₁ m₁, ∑ l ∈ nonAllZeroTuples N₂ m₂,
          (scCoeff N₁ m₁ Ω₁ k * scCoeff N₂ m₂ Ω₂ l) *
            x ^ (scExponent k + scExponent l) *
            Real.exp (-((((N₁ - k 0 : ℕ) : ℝ) * (m₁ : ℝ) / Ω₁ +
              ((N₂ - l 0 : ℕ) : ℝ) * (m₂ : ℝ) / Ω₂) * x))) / (1 + c * x) =
      ∫ x in Set.Ioi (0 : ℝ),
        ∑ k ∈ nonAllZeroTuples N₁ m₁, ∑ l ∈ nonAllZeroTuples N₂ m₂,
          (scCoeff N₁ m₁ Ω₁ k * scCoeff N₂ m₂ Ω₂ l) *
            (x ^ (scExponent k + scExponent l) *
              Real.exp (-((((N₁ - k 0 : ℕ) : ℝ) * (m₁ : ℝ) / Ω₁ +
                ((N₂ - l 0 : ℕ) : ℝ) * (m₂ : ℝ) / Ω₂) * x)) / (1 + c * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hrewrite,
    integral_finset_sum_aux _ fun k hk ↦
      integrable_finset_sum_aux _ fun l hl ↦ hint_inner k hk l hl]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_finset_sum_aux _ fun l hl ↦ hint_inner k hk l hl]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hψ := rate_param_pos_of_mem_nonAllZeroTuples hm₁ hm₂ hΩ₁ hΩ₂ hk hl
  rw [MeasureTheory.integral_const_mul,
    Real.integral_Ioi_pow_mul_exp_neg_div_one_add_mul (scExponent k + scExponent l) hψ hc]

/-- **Theorem 1** (Eq. (2)): closed-form expression for the ergodic
rate $\bar{C}_{s_1,\mathrm{SC}}$ of symbol $s_1$ in Nakagami-$m$ fading using SC in CRS-NOMA. -/
theorem ergodicRateS1SC_eq_closed
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_sd : 1 ≤ m_sd)
    {Ω_sr Ω_sd ρ a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd)
    (hρ : 0 < ρ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 < a₂) (ha : a₁ + a₂ = 1)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i))
    (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_sd) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P) :
    ergodicRateS1SC P hNr hNd ρ a₁ a₂ h_sr h_sd =
      closedErgodicRateS1SC N_r N_d m_sr m_sd Ω_sr Ω_sd ρ a₂ := by
  have hXm : Measurable (scMinGain1 hNr hNd h_sr h_sd) := by
    have heq : scMinGain1 hNr hNd h_sr h_sd =
        fun ω ↦ min (scGainSr hNr h_sr ω) (scGainSd hNd h_sd ω) := by
      ext ω
      exact scMinGain1_apply hNr hNd h_sr h_sd ω
    rw [heq]
    exact (measurable_scGainSr hNr hm_h_sr).min (measurable_scGainSd hNd hm_h_sd)
  have hX_le : ∀ ω, scMinGain1 hNr hNd h_sr h_sd ω ≤ ∑ i : Fin N_r, ‖h_sr i ω‖ ^ 2 := by
    intro ω
    rw [scMinGain1_apply]
    refine (min_le_left _ _).trans ((scGainSr_le_mrcGainSr hNr h_sr ω).trans ?_)
    simp [mrcGainSr_apply, linkGain_apply]
  have hint1 : Integrable (fun ω ↦ Real.log (1 + ρ * scMinGain1 hNr hNd h_sr h_sd ω)) P :=
    integrable_log_one_add_mul_of_le_sum_norm_sq hρ hlaw_sr hXm
      (scMinGain1_nonneg hNr hNd h_sr h_sd) hX_le
  have hint2 : Integrable (fun ω ↦ Real.log (1 + a₂ * ρ * scMinGain1 hNr hNd h_sr h_sd ω)) P := by
    have h' := integrable_log_one_add_mul_of_le_sum_norm_sq (mul_pos ha₂ hρ)
      hlaw_sr hXm (scMinGain1_nonneg hNr hNd h_sr h_sd) hX_le
    convert h' using 2 with ω
  rw [ergodicRateS1SC_eq_integral_Ioi P hNr hNd hρ ha₁ ha₂ ha hXm.aemeasurable hint1 hint2]
  have hcongr1 :
      ∫ x in Set.Ioi (0 : ℝ),
        (1 - ProbabilityTheory.cdf (P.map (scMinGain1 hNr hNd h_sr h_sd)) x) / (1 + ρ * x) =
      ∫ x in Set.Ioi (0 : ℝ),
        (∑ k ∈ nonAllZeroTuples N_r m_sr, ∑ l ∈ nonAllZeroTuples N_d m_sd,
          (scCoeff N_r m_sr Ω_sr k * scCoeff N_d m_sd Ω_sd l) *
            x ^ (scExponent k + scExponent l) *
            Real.exp (-((((N_r - k 0 : ℕ) : ℝ) * (m_sr : ℝ) / Ω_sr +
              ((N_d - l 0 : ℕ) : ℝ) * (m_sd : ℝ) / Ω_sd) * x))) / (1 + ρ * x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [one_sub_cdf_scMinGain1 hNr hNd hm_sr hm_sd hΩ_sr hΩ_sd hm_h_sr hm_h_sd hindep
      hlaw_sr hlaw_sd hx.le]
  have hcongr2 :
      ∫ x in Set.Ioi (0 : ℝ),
        (1 - ProbabilityTheory.cdf (P.map (scMinGain1 hNr hNd h_sr h_sd)) x) /
          (1 + ρ * a₂ * x) =
      ∫ x in Set.Ioi (0 : ℝ),
        (∑ k ∈ nonAllZeroTuples N_r m_sr, ∑ l ∈ nonAllZeroTuples N_d m_sd,
          (scCoeff N_r m_sr Ω_sr k * scCoeff N_d m_sd Ω_sd l) *
            x ^ (scExponent k + scExponent l) *
            Real.exp (-((((N_r - k 0 : ℕ) : ℝ) * (m_sr : ℝ) / Ω_sr +
              ((N_d - l 0 : ℕ) : ℝ) * (m_sd : ℝ) / Ω_sd) * x))) / (1 + (ρ * a₂) * x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [one_sub_cdf_scMinGain1 hNr hNd hm_sr hm_sd hΩ_sr hΩ_sd hm_h_sr hm_h_sd hindep
      hlaw_sr hlaw_sd hx.le]
  rw [hcongr1, hcongr2,
    integral_Ioi_double_sum_div_one_add_mul hm_sr hm_sd hΩ_sr hΩ_sd hρ,
    integral_Ioi_double_sum_div_one_add_mul hm_sr hm_sd hΩ_sr hΩ_sd (mul_pos hρ ha₂),
    closedErgodicRateS1SC_apply]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  have ha₂_ne : a₂ ≠ 0 := ha₂.ne'
  rw [pow_succ, pow_succ, mul_pow]
  field_simp [hρ_ne, ha₂_ne]

/-- **Proposition 1** (Eq. (4)): closed-form expression for the ergodic rate
$\bar{C}_{s_2,\mathrm{SC}}$ of symbol $s_2$ in Nakagami-$m$ fading using SC in CRS-NOMA. -/
theorem ergodicRateS2SC_eq_closed
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_rd ρ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd)
    (hρ : 0 < ρ) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_rd) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    ergodicRateS2SC P hNr hNd ρ a₂ h_sr h_rd =
      closedErgodicRateS2SC N_r N_d m_sr m_rd Ω_sr Ω_rd ρ a₂ := by
  have hYm : Measurable (scMinGain2 hNr hNd a₂ h_sr h_rd) := by
    have heq : scMinGain2 hNr hNd a₂ h_sr h_rd =
        fun ω ↦ min (scGainSr hNr h_sr ω * a₂) (scGainRd hNd h_rd ω) := by
      ext ω; exact scMinGain2_apply hNr hNd a₂ h_sr h_rd ω
    rw [heq]
    exact ((measurable_scGainSr hNr hm_h_sr).mul_const a₂).min (measurable_scGainRd hNd hm_h_rd)
  have hY_le : ∀ ω, scMinGain2 hNr hNd a₂ h_sr h_rd ω ≤ ∑ k : Fin N_d, ‖h_rd k ω‖ ^ 2 := by
    intro ω
    rw [scMinGain2_apply]
    refine (min_le_right _ _).trans ((scGainRd_le_mrcGainRd hNd h_rd ω).trans ?_)
    simp [mrcGainRd_apply, linkGain_apply]
  have hint : Integrable (fun ω ↦ Real.log (1 + ρ * scMinGain2 hNr hNd a₂ h_sr h_rd ω)) P :=
    integrable_log_one_add_mul_of_le_sum_norm_sq hρ hlaw_rd hYm
      (scMinGain2_nonneg hNr hNd ha₂.le h_sr h_rd) hY_le
  rw [ergodicRateS2SC_eq_integral_Ioi P hNr hNd hρ ha₂.le hYm.aemeasurable hint]
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ),
        (1 - ProbabilityTheory.cdf (P.map (scMinGain2 hNr hNd a₂ h_sr h_rd)) x) / (1 + ρ * x) =
      ∫ x in Set.Ioi (0 : ℝ),
        (∑ k ∈ nonAllZeroTuples N_r m_sr, ∑ q ∈ nonAllZeroTuples N_d m_rd,
          (scCoeff N_r m_sr (a₂ * Ω_sr) k * scCoeff N_d m_rd Ω_rd q) *
            x ^ (scExponent k + scExponent q) *
            Real.exp (-((((N_r - k 0 : ℕ) : ℝ) * (m_sr : ℝ) / (a₂ * Ω_sr) +
              ((N_d - q 0 : ℕ) : ℝ) * (m_rd : ℝ) / Ω_rd) * x))) / (1 + ρ * x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [one_sub_cdf_scMinGain2 hNr hNd hm_sr hm_rd hΩ_sr hΩ_rd ha₂ hm_h_sr hm_h_rd hindep
      hlaw_sr hlaw_rd hx.le]
  rw [hcongr,
    integral_Ioi_double_sum_div_one_add_mul hm_sr hm_rd (mul_pos ha₂ hΩ_sr) hΩ_rd hρ,
    closedErgodicRateS2SC_apply]
  have hpref :
      ρ / (2 * Real.log 2) = (1 / (2 * Real.log 2)) * ρ := by ring
  rw [hpref, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp only
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  rw [pow_succ]
  field_simp [hρ_ne]

/-- Total ergodic sum rate $\bar{C}_{\mathrm{SC}} = \bar{C}_{s_1,\mathrm{SC}} +
\bar{C}_{s_2,\mathrm{SC}}$ in Nakagami-$m$ fading using SC in CRS-NOMA (Eq. (6)). -/
theorem ergodicRateSC_eq_closed
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_sd : 1 ≤ m_sd) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_sd Ω_rd ρ a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd) (hΩ_rd : 0 < Ω_rd)
    (hρ : 0 < ρ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 < a₂) (ha : a₁ + a₂ = 1)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i))
    (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    ergodicRateSC P hNr hNd ρ a₁ a₂ h_sr h_sd h_rd =
      closedErgodicRateSC N_r N_d m_sr m_sd m_rd Ω_sr Ω_sd Ω_rd ρ a₂ := by
  have hind_sr_sd : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_sd) P := by
    have hpre := hindep.precomp (Function.Injective.sumMap Function.injective_id Sum.inl_injective)
    convert hpre using 1
    ext idx
    rcases idx with i | j <;> rfl
  have hind_sr_rd : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_rd) P := by
    have hpre := hindep.precomp (Function.Injective.sumMap Function.injective_id Sum.inr_injective)
    convert hpre using 1
    ext idx
    rcases idx with i | k <;> rfl
  rw [ergodicRateSC_apply, closedErgodicRateSC_apply,
    ergodicRateS1SC_eq_closed P hNr hNd hm_sr hm_sd hΩ_sr hΩ_sd hρ ha₁ ha₂ ha
      hm_h_sr hm_h_sd hind_sr_sd hlaw_sr hlaw_sd,
    ergodicRateS2SC_eq_closed P hNr hNd hm_sr hm_rd hΩ_sr hΩ_rd hρ ha₂
      hm_h_sr hm_h_rd hind_sr_rd hlaw_sr hlaw_rd]

/-! ### Rayleigh ($m = 1$) and Single-Antenna ($N_r = N_d = 1$) Special Cases (line 147) -/

/-- When $m = 1$ (Rayleigh fading), the polynomial degree $\tau = \sum_{\mu=0}^{0} \mu k_{\mu+1}$
vanishes identically for every tuple $k : \mathrm{Fin}\,2 \to \mathbb{N}$. -/
theorem scExponent_eq_zero_of_m_eq_one (k : Fin (1 + 1) → ℕ) :
    scExponent k = 0 := by
  simp [scExponent_apply]

private def rayleighTuple (N j : ℕ) : Fin (1 + 1) → ℕ := ![N - j, j]

private theorem rayleighTuple_injOn {N : ℕ} :
    Set.InjOn (rayleighTuple N) (Finset.Icc 1 N) := by
  intro j₁ _ j₂ _ h
  have h1 := congr_fun h 1
  simpa [rayleighTuple] using h1

private theorem image_rayleighTuple_Icc (N : ℕ) :
    (Finset.Icc 1 N).image (rayleighTuple N) = nonAllZeroTuples N 1 := by
  ext k
  simp only [Finset.mem_image, Finset.mem_Icc, mem_nonAllZeroTuples_iff]
  constructor
  · rintro ⟨j, ⟨hj1, hjN⟩, rfl⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [rayleighTuple, Matrix.cons_val_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one]
    omega
  · rintro ⟨hsum, hk0⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_one, Fin.succ_zero_eq_one] at hsum
    refine ⟨k 1, ⟨by omega, by omega⟩, ?_⟩
    ext i
    fin_cases i
    · change rayleighTuple N (k 1) 0 = k 0
      simp only [rayleighTuple, Matrix.cons_val_zero]
      omega
    · simp [rayleighTuple]

private theorem scCoeff_rayleighTuple {N j : ℕ} (hjN : j ≤ N) (Ω : ℝ) :
    scCoeff N 1 Ω (rayleighTuple N j) = (N.choose j : ℝ) * (-1 : ℝ) ^ j := by
  have hexp : scExponent (rayleighTuple N j) = 0 := scExponent_eq_zero_of_m_eq_one _
  have hsub : N - (rayleighTuple N j) 0 = j := by
    simp only [rayleighTuple, Matrix.cons_val_zero]
    omega
  have hmult : Nat.multinomial Finset.univ (rayleighTuple N j) = N.choose j := by
    have h1 : Nat.multinomial Finset.univ (rayleighTuple N j) =
        (N - j + j).factorial / ((N - j).factorial * j.factorial) :=
      Nat.multinomial_univ_two (N - j) j
    have hsum : N - j + j = N := Nat.sub_add_cancel hjN
    rw [hsum, Nat.mul_comm] at h1
    rw [Nat.choose_eq_factorial_div_factorial hjN]
    exact h1
  simp only [scCoeff_apply, hexp, hsub, hmult, pow_zero, mul_one, Fin.prod_univ_one]
  simp [rayleighTuple]

/-- Rayleigh fading specialization ($m_{sr} = m_{sd} = 1$) of $\bar{C}_{s_1,\mathrm{SC}}$
(Section III-A, cf. `[SCC, eqn. (6)]`). -/
theorem closedErgodicRateS1SC_rayleigh (N_r N_d : ℕ) (Ω_sr Ω_sd ρ a₂ : ℝ) :
    closedErgodicRateS1SC N_r N_d 1 1 Ω_sr Ω_sd ρ a₂ =
      (1 / (2 * Real.log 2)) *
        ∑ j ∈ Finset.Icc 1 N_r, ∑ r ∈ Finset.Icc 1 N_d,
          (N_r.choose j : ℝ) * (N_d.choose r : ℝ) * (-1 : ℝ) ^ (j + r) *
            (Real.exp (((j : ℝ) / Ω_sr + (r : ℝ) / Ω_sd) / ρ) *
                Real.upperIncompleteGamma 0 (((j : ℝ) / Ω_sr + (r : ℝ) / Ω_sd) / ρ) -
              Real.exp (((j : ℝ) / Ω_sr + (r : ℝ) / Ω_sd) / (ρ * a₂)) *
                Real.upperIncompleteGamma 0 (((j : ℝ) / Ω_sr + (r : ℝ) / Ω_sd) / (ρ * a₂))) := by
  rw [closedErgodicRateS1SC_apply, ← image_rayleighTuple_Icc N_r, ← image_rayleighTuple_Icc N_d]
  rw [Finset.sum_image rayleighTuple_injOn]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.sum_image rayleighTuple_injOn]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  obtain ⟨_, hjN⟩ := Finset.mem_Icc.mp hj
  obtain ⟨_, hrN⟩ := Finset.mem_Icc.mp hr
  have hsub1 : N_r - (rayleighTuple N_r j) 0 = j := by
    simp only [rayleighTuple, Matrix.cons_val_zero]; omega
  have hsub2 : N_d - (rayleighTuple N_d r) 0 = r := by
    simp only [rayleighTuple, Matrix.cons_val_zero]; omega
  simp only [scExponent_eq_zero_of_m_eq_one, scCoeff_rayleighTuple hjN, scCoeff_rayleighTuple hrN,
    hsub1, hsub2, Nat.cast_one, mul_one, add_zero, Nat.cast_zero, zero_add, Real.Gamma_one,
    pow_zero, div_one, neg_zero, pow_add]
  ring

/-- Rayleigh fading specialization ($m_{sr} = m_{rd} = 1$) of $\bar{C}_{s_2,\mathrm{SC}}$
(Section III-A, cf. `[SCC, eqn. (6)]`). -/
theorem closedErgodicRateS2SC_rayleigh (N_r N_d : ℕ) (Ω_sr Ω_rd ρ a₂ : ℝ) :
    closedErgodicRateS2SC N_r N_d 1 1 Ω_sr Ω_rd ρ a₂ =
      (1 / (2 * Real.log 2)) *
        ∑ j ∈ Finset.Icc 1 N_r, ∑ r ∈ Finset.Icc 1 N_d,
          (N_r.choose j : ℝ) * (N_d.choose r : ℝ) * (-1 : ℝ) ^ (j + r) *
            Real.exp (((j : ℝ) / (a₂ * Ω_sr) + (r : ℝ) / Ω_rd) / ρ) *
            Real.upperIncompleteGamma 0 (((j : ℝ) / (a₂ * Ω_sr) + (r : ℝ) / Ω_rd) / ρ) := by
  rw [closedErgodicRateS2SC_apply, ← image_rayleighTuple_Icc N_r, ← image_rayleighTuple_Icc N_d]
  rw [Finset.sum_image rayleighTuple_injOn]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.sum_image rayleighTuple_injOn]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  obtain ⟨_, hjN⟩ := Finset.mem_Icc.mp hj
  obtain ⟨_, hrN⟩ := Finset.mem_Icc.mp hr
  have hsub1 : N_r - (rayleighTuple N_r j) 0 = j := by
    simp only [rayleighTuple, Matrix.cons_val_zero]; omega
  have hsub2 : N_d - (rayleighTuple N_d r) 0 = r := by
    simp only [rayleighTuple, Matrix.cons_val_zero]; omega
  simp only [scExponent_eq_zero_of_m_eq_one, scCoeff_rayleighTuple hjN, scCoeff_rayleighTuple hrN,
    hsub1, hsub2, Nat.cast_one, mul_one, add_zero, Nat.cast_zero, zero_add, Real.Gamma_one,
    pow_zero, div_one, neg_zero, pow_add]
  ring

/-- Single-antenna Rayleigh fading specialization ($N_r = N_d = 1$, $m_{sr} = m_{sd} = m_{rd} = 1$)
of $\bar{C}_{\mathrm{SC}}$ (Section III-A, cf. `[CRS_NOMA, eqn. (14)]`). -/
theorem closedErgodicRateSC_one_antenna_rayleigh (Ω_sr Ω_sd Ω_rd ρ a₂ : ℝ) :
    closedErgodicRateSC 1 1 1 1 1 Ω_sr Ω_sd Ω_rd ρ a₂ =
      (1 / (2 * Real.log 2)) *
        (Real.exp ((1 / Ω_sr + 1 / Ω_sd) / ρ) *
            Real.upperIncompleteGamma 0 ((1 / Ω_sr + 1 / Ω_sd) / ρ) -
          Real.exp ((1 / Ω_sr + 1 / Ω_sd) / (ρ * a₂)) *
            Real.upperIncompleteGamma 0 ((1 / Ω_sr + 1 / Ω_sd) / (ρ * a₂)) +
          Real.exp ((1 / (a₂ * Ω_sr) + 1 / Ω_rd) / ρ) *
            Real.upperIncompleteGamma 0 ((1 / (a₂ * Ω_sr) + 1 / Ω_rd) / ρ)) := by
  rw [closedErgodicRateSC_apply, closedErgodicRateS1SC_rayleigh, closedErgodicRateS2SC_rayleigh]
  have hIcc : Finset.Icc 1 1 = {1} := Finset.Icc_self 1
  rw [hIcc]
  simp only [Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul, Nat.reduceAdd,
    Even.neg_pow ⟨1, rfl⟩, one_pow]
  ring

/-! ### Closed-Form SC Outage Probability (eq. (209)) and Joint Non-Vacuity -/

/-- Closed-form outage probability $P_{\mathrm{SC}}$ of CRS-NOMA with selection combining in
Nakagami-$m$ fading (Section III-C, Eq. (12)). -/
def closedOutageProbSC (N_r N_d m_sr m_sd m_rd : ℕ)
    (Ω_sr Ω_sd Ω_rd ρ R a₁ a₂ : ℝ) : ℝ :=
  1 - (1 - (TauCeti.regularizedGamma m_sd ((m_sd : ℝ) * delta1 ρ R a₁ a₂ / Ω_sd)) ^ N_d) *
    (1 - (TauCeti.regularizedGamma m_sr ((m_sr : ℝ) * delta2 ρ R a₁ a₂ / Ω_sr)) ^ N_r) *
    (1 - (TauCeti.regularizedGamma m_rd ((m_rd : ℝ) * delta3 ρ R / Ω_rd)) ^ N_d)

theorem closedOutageProbSC_def (N_r N_d m_sr m_sd m_rd : ℕ) :
    closedOutageProbSC N_r N_d m_sr m_sd m_rd = fun Ω_sr Ω_sd Ω_rd ρ R a₁ a₂ ↦
      1 - (1 - (TauCeti.regularizedGamma m_sd ((m_sd : ℝ) * delta1 ρ R a₁ a₂ / Ω_sd)) ^ N_d) *
        (1 - (TauCeti.regularizedGamma m_sr ((m_sr : ℝ) * delta2 ρ R a₁ a₂ / Ω_sr)) ^ N_r) *
        (1 - (TauCeti.regularizedGamma m_rd ((m_rd : ℝ) * delta3 ρ R / Ω_rd)) ^ N_d) := by
  unfold closedOutageProbSC; rfl

@[simp] theorem closedOutageProbSC_apply (N_r N_d m_sr m_sd m_rd : ℕ)
    (Ω_sr Ω_sd Ω_rd ρ R a₁ a₂ : ℝ) :
    closedOutageProbSC N_r N_d m_sr m_sd m_rd Ω_sr Ω_sd Ω_rd ρ R a₁ a₂ =
      1 - (1 - (TauCeti.regularizedGamma m_sd ((m_sd : ℝ) * delta1 ρ R a₁ a₂ / Ω_sd)) ^ N_d) *
        (1 - (TauCeti.regularizedGamma m_sr ((m_sr : ℝ) * delta2 ρ R a₁ a₂ / Ω_sr)) ^ N_r) *
        (1 - (TauCeti.regularizedGamma m_rd ((m_rd : ℝ) * delta3 ρ R / Ω_rd)) ^ N_d) := by
  unfold closedOutageProbSC; rfl

/-- Closed-form outage probability theorem for CRS-NOMA with SC (Section III-C, Eq. (12))
under $a_2 \theta < a_1$. -/
theorem outageProbSC_eq_closed
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_sd : 1 ≤ m_sd) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_sd Ω_rd ρ R a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd) (hΩ_rd : 0 < Ω_rd)
    (hρ : 0 < ρ) (ha₂ : 0 < a₂) (ha : a₂ * outageThreshold R < a₁)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i))
    (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    outageProbSC P hNr hNd ρ R a₁ a₂ h_sr h_sd h_rd =
      closedOutageProbSC N_r N_d m_sr m_sd m_rd Ω_sr Ω_sd Ω_rd ρ R a₁ a₂ := by
  have hind_sr : ProbabilityTheory.iIndepFun h_sr P := precomp_sum_inl hindep
  have hind_sd : ProbabilityTheory.iIndepFun h_sd P :=
    precomp_sum_inl (precomp_sum_inr hindep)
  have hind_rd : ProbabilityTheory.iIndepFun h_rd P :=
    precomp_sum_inr (precomp_sum_inr hindep)
  have hcdf_sd : ProbabilityTheory.cdf (P.map (scGainSd hNd h_sd)) =
      fun x ↦ (TauCeti.regularizedGamma m_sd ((m_sd : ℝ) * x / Ω_sd)) ^ N_d :=
    funext fun x ↦ cdf_scGainSd_eq hNd hm_sd hΩ_sd hind_sd hlaw_sd x
  have hcdf_sr : ProbabilityTheory.cdf (P.map (scGainSr hNr h_sr)) =
      fun x ↦ (TauCeti.regularizedGamma m_sr ((m_sr : ℝ) * x / Ω_sr)) ^ N_r :=
    funext fun x ↦ cdf_scGainSr_eq hNr hm_sr hΩ_sr hind_sr hlaw_sr x
  have hcdf_rd : ProbabilityTheory.cdf (P.map (scGainRd hNd h_rd)) =
      fun x ↦ (TauCeti.regularizedGamma m_rd ((m_rd : ℝ) * x / Ω_rd)) ^ N_d :=
    funext fun x ↦ cdf_scGainRd_eq hNd hm_rd hΩ_rd hind_rd hlaw_rd x
  rw [outageProbSC_eq_prod_one_sub_cdf P hNr hNd hρ ha₂ ha hm_h_sr hm_h_sd hm_h_rd hindep
      (hcdf_sd ▸ continuousAt_regularizedGamma_pow N_d m_sd Ω_sd (delta1 ρ R a₁ a₂))
      (hcdf_sr ▸ continuousAt_regularizedGamma_pow N_r m_sr Ω_sr (delta2 ρ R a₁ a₂))
      (hcdf_rd ▸ continuousAt_regularizedGamma_pow N_d m_rd Ω_rd (delta3 ρ R)),
    hcdf_sd, hcdf_sr, hcdf_rd, closedOutageProbSC_apply]

/-- Joint non-vacuity witness for the SC analytical formulas: on a concrete Nakagami-$m$
channel realization with $N_r = 2$, $N_d = 3$, $m_{sr} = 2$, $m_{sd} = 3$, $m_{rd} = 2$,
$\Omega_{sr} = 10$, $\Omega_{sd} = 1$, $\Omega_{rd} = 2.5$, $R = 1$, $a_1 = 9/10$, $a_2 = 1/10$,
and $\rho = 10$, the hypotheses of `ergodicRateS1SC_eq_closed`, `ergodicRateS2SC_eq_closed`,
`ergodicRateSC_eq_closed`, and `outageProbSC_eq_closed` hold jointly and all four closed-form
identities apply simultaneously. -/
theorem sc_channel_model_nonvacuous :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (_ : IsProbabilityMeasure P)
      (h_sr : Fin 2 → Ω₀ → ℂ) (h_sd : Fin 3 → Ω₀ → ℂ) (h_rd : Fin 3 → Ω₀ → ℂ),
      ergodicRateS1SC P (by omega) (by omega) 10 (9 / 10) (1 / 10) h_sr h_sd =
        closedErgodicRateS1SC 2 3 2 3 10 1 10 (1 / 10) ∧
      ergodicRateS2SC P (by omega) (by omega) 10 (1 / 10) h_sr h_rd =
        closedErgodicRateS2SC 2 3 2 2 10 (5 / 2) 10 (1 / 10) ∧
      ergodicRateSC P (by omega) (by omega) 10 (9 / 10) (1 / 10) h_sr h_sd h_rd =
        closedErgodicRateSC 2 3 2 3 2 10 1 (5 / 2) 10 (1 / 10) ∧
      outageProbSC P (by omega) (by omega) 10 1 (9 / 10) (1 / 10) h_sr h_sd h_rd =
        closedOutageProbSC 2 3 2 3 2 10 1 (5 / 2) 10 1 (9 / 10) (1 / 10) := by
  obtain ⟨Ω₀, inst, P, hP, h_sr, h_sd, h_rd, hm_sr, hm_sd, hm_rd,
    hlaw_sr, hlaw_sd, hlaw_rd, hindep⟩ :=
    exists_nakagami_channel_model 2 3 2 3 2 (Ω_sr := 10) (Ω_sd := 1) (Ω_rd := 5 / 2)
      (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
  have hind_sr_sd : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_sd) P := by
    have hpre := hindep.precomp (Function.Injective.sumMap Function.injective_id Sum.inl_injective)
    convert hpre using 1
    ext idx; rcases idx with i | j <;> rfl
  have hind_sr_rd : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_rd) P := by
    have hpre := hindep.precomp (Function.Injective.sumMap Function.injective_id Sum.inr_injective)
    convert hpre using 1
    ext idx; rcases idx with i | k <;> rfl
  have ha : (1 / 10 : ℝ) * outageThreshold 1 < 9 / 10 := by
    rw [outageThreshold_apply]
    norm_num
  refine ⟨Ω₀, inst, P, hP, h_sr, h_sd, h_rd, ?_, ?_, ?_, ?_⟩
  · exact ergodicRateS1SC_eq_closed P (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hm_sr hm_sd hind_sr_sd hlaw_sr hlaw_sd
  · exact ergodicRateS2SC_eq_closed P (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hm_sr hm_rd hind_sr_rd hlaw_sr hlaw_rd
  · exact ergodicRateSC_eq_closed P (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hm_sr hm_sd hm_rd hindep hlaw_sr hlaw_sd hlaw_rd
  · exact outageProbSC_eq_closed P (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha
      hm_sr hm_sd hm_rd hindep hlaw_sr hlaw_sd hlaw_rd

end Papers.arxiv_2011_11692
