module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Griffiths, Christoph Koch, Matheus
   Secco, "Deviation probabilities for arithmetic progressions and irregular discrete
   structures", arXiv:2012.09280, https://arxiv.org/abs/2012.09280, DOI:
   https://doi.org/10.1214/23-ejp1012. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2012_09280.UniformDeviations

import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Subset Moderate Deviations and Central Limit Theorem (`thm:main`, `thm:clt`)

Formalization of the main uniform random subset (`B_m`) results of Griffiths–Koch–Secco
(`arXiv:2012.09280`):

1. **Measure transfer**: `uniformSubsetMeasure_uniformDev_tail_eq_ordering`, pushing
   `uniformOrderingMeasure` forward along `orderingPrefix · m` to `uniformSubsetMeasure`.
2. **Moderate deviations for `D^{H}(B_m)` (`thm:main`)**: log-rate limits
   `uniformDev_tail_upper_tendsto_log_div` / `uniformDev_tail_lower_tendsto_log_div` and
   exponential asymptotics `uniformDev_tail_upper`, `uniformDev_tail_lower`, and
   `uniformDev_tail`, deduced from `degreeProcess_signed_tail_bounds` (`prop:main`) and
   `approximation_tail_bound` (`prop:approx`).
3. **Central limit theorem (`thm:clt`)**: `uniformDev_clt` and `uniformDev_clt_nat`, deduced via
   `IsMartingaleDiffArray.tendstoInDistribution_sum_of_uncondLindeberg`, `degreeQuadVar_close`,
   `approximation_tail_bound`, and `TendstoInDistribution.add_of_tendstoInMeasure_zero`.
4. **Joint non-vacuity witness**: `uniformDev_tail_nonvacuous_witness` instantiating all
   hypotheses of `uniformDev_tail`, `uniformDev_clt`, and `uniformDev_clt_nat` simultaneously on an
   explicit irregular $2$-uniform hypergraph sequence.

## Main declarations

- `Papers.«arxiv-2012.09280».uniformSubsetMeasure_uniformDev_tail_eq_ordering`
- `Papers.«arxiv-2012.09280».uniformDev_signed_tail_bounds`
- `Papers.«arxiv-2012.09280».uniformDev_tail_upper_tendsto_log_div`
- `Papers.«arxiv-2012.09280».uniformDev_tail_lower_tendsto_log_div`
- `Papers.«arxiv-2012.09280».uniformDev_tail_upper`
- `Papers.«arxiv-2012.09280».uniformDev_tail_lower`
- `Papers.«arxiv-2012.09280».uniformDev_tail`
- `Papers.«arxiv-2012.09280».uniformDev_clt`
- `Papers.«arxiv-2012.09280».uniformDev_clt_nat`
- `Papers.«arxiv-2012.09280».uniformDev_tail_nonvacuous_witness`

## Source correspondence

`irreg.tex`:
- Sec. 1 (`\label{thm:main}`): `uniformDev_tail_upper_tendsto_log_div`,
  `uniformDev_tail_lower_tendsto_log_div`, `uniformDev_tail_upper`, `uniformDev_tail_lower`,
  `uniformDev_tail`.
- Sec. 1 (`\label{thm:clt}`): `uniformDev_clt`, `uniformDev_clt_nat`.

## Formalization notes

- For Theorem 1.2 (`\label{thm:main}`, `irreg.tex:469–479`), `uniformDev_tail` explicitly states
  positivity `∀ᶠ N in atTop, 0 < a N` (matching `a_N ≫ ...`) and asymptotic `t ≤ 1 / 2` /
  `m ≤ N`.
- For Theorem 1.5 (`\label{thm:clt}`, `irreg.tex:532–539`), `uniformDev_clt` restricts the index
  to `{N : ℕ // m N ≤ N}` along `Filter.comap Subtype.val atTop` (so `uniformSubsetMeasure` is
  a probability measure at every index); `uniformDev_clt_nat` indexes directly over `ℕ` when
  `∀ N, m N ≤ N`.
-/

public section

namespace Papers.arxiv_2012_09280

open Filter MeasureTheory ProbabilityTheory TauCeti Asymptotics
open scoped ENNReal Finset NNReal Topology

/-! ### 1. Measure Transfer on `Set V` and Asymptotic Bridges -/

section Helpers

private lemma measurableSingletonClass_set_um {V : Type*} [Finite V] :
    MeasurableSingletonClass (Set V) := by
  classical
  let _ := Fintype.ofFinite V; refine ⟨fun S ↦ ?_⟩
  let T : Finset V := Finset.univ.filter (· ∈ S)
  have hTS : (T : Set V) = S := by ext v; simp [T]
  have heq : ({S} : Set (Set V)) = {A : Set V | (T : Set V) ⊆ A} ∩
      {A : Set V | Disjoint ((Tᶜ : Finset V) : Set V) A} := by
    rw [← hTS]; ext A
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.subset_def,
      Set.disjoint_left, Finset.mem_coe, Finset.mem_compl]
    exact ⟨fun h ↦ h ▸ ⟨fun _ hx ↦ hx, fun _ hx hT ↦ hx hT⟩,
      fun ⟨h1, h2⟩ ↦ Set.ext fun v ↦ ⟨fun hv ↦ by_contra fun hvT ↦ h2 hvT hv, fun hv ↦ h1 v hv⟩⟩
  exact heq ▸ (ProbabilityTheory.measurableSet_subset_finset T).inter
    (ProbabilityTheory.measurableSet_disjoint_finset Tᶜ)

/-- Tail probabilities of `H.uniformDev m` under `uniformSubsetMeasure V m` equal those along
`orderingPrefix · m` under `uniformOrderingMeasure V`. -/
theorem uniformSubsetMeasure_uniformDev_tail_eq_ordering {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) {m : ℕ} (hm : m ≤ Fintype.card V) (P : ℝ → Prop) :
    (uniformSubsetMeasure V m).real {S : Set V | P (H.uniformDev m S)} =
      (uniformOrderingMeasure V).real
        {σ : VertexOrdering V | P (H.uniformDev m (orderingPrefix σ m : Set V))} := by
  let _ : MeasurableSingletonClass (Set V) := measurableSingletonClass_set_um
  simp only [measureReal_def]
  rw [← map_orderingPrefix_uniformOrderingMeasure hm,
    Measure.map_apply Measurable.of_discrete (Set.toFinite _).measurableSet]
  rfl

private lemma ht_lb_to_log_div {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) (m : ℕ → ℕ)
    (ht_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N) :
    (fun N : ℕ ↦ Real.log N / N) =o[atTop] fun N ↦ (m N : ℝ) / N := by
  have hk2 : 2 ≤ k := hr.trans hrk
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hp1 : ((r : ℝ) - 1) / ((k : ℝ) - 1) ≤ 1 := (div_le_one hk1).mpr (by gcongr)
  have hlog_ge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    tendsto_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  rw [Asymptotics.isLittleO_iff]
  intro δ hδ
  filter_upwards [Asymptotics.isLittleO_iff.mp ht_lb hδ, hlog_ge1,
    eventually_ge_atTop 1] with N hN hlog _
  have hN_pos : (0 : ℝ) < N := by positivity
  have hle_one : Real.log N / N ≤ 1 :=
    (div_le_one hN_pos).mpr ((Real.log_le_sub_one_of_pos hN_pos).trans (by linarith))
  have hx_pos : 0 < Real.log N / N := div_pos (by linarith) hN_pos
  have hpow : Real.log N / N ≤ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1)) := by
    conv_lhs => rw [← Real.rpow_one (Real.log N / N)]
    exact Real.rpow_le_rpow_of_exponent_ge hx_pos hle_one hp1
  rw [Real.norm_eq_abs, abs_of_nonneg hx_pos.le, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (m N : ℝ) / N)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (m N : ℝ) / N)] at hN
  exact hpow.trans hN

private lemma ha_lb_drop_sqrt_log {k r : ℕ} (m : ℕ → ℕ) (a : ℕ → ℝ)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) *
      Real.sqrt (Real.log N)) =o[atTop] a) :
    (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2))
      =o[atTop] a := by
  have hlog_ge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    tendsto_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  rw [Asymptotics.isLittleO_iff]
  intro δ hδ
  filter_upwards [Asymptotics.isLittleO_iff.mp ha_lb hδ, hlog_ge1] with N hN hlog
  have hnn : 0 ≤ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) := by
    positivity
  have hle : ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) ≤
      ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) *
        Real.sqrt (Real.log N) := le_mul_of_one_le_right hnn (Real.one_le_sqrt.mpr hlog)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hN
  exact hle.trans hN

private lemma ha_ub_to_prop_main {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) (m : ℕ → ℕ)
    (ht_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ)
    (ha_ub : a =o[atTop] fun N : ℕ ↦
      ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) *
        (N : ℝ) ^ r) :
    a =o[atTop] fun N : ℕ ↦ ((m N : ℝ) / N) ^ k * (N : ℝ) ^ r := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hk_le : (k : ℝ) ≤ (k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1)) := by
    have hkr : (r : ℝ) ≤ k := by exact_mod_cast hrk
    rw [← sub_nonneg, show ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) - k =
      ((k : ℝ) - r) / (2 * ((r : ℝ) - 1)) by field_simp [hr1.ne']; ring]
    exact div_nonneg (by linarith) (by positivity)
  have ht_pos : ∀ᶠ N : ℕ in atTop, 0 < (m N : ℝ) / N := by
    have hlog_ge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
      tendsto_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
    filter_upwards [Asymptotics.isLittleO_iff.mp (ht_lb_to_log_div hr hrk m ht_lb) one_pos,
      hlog_ge1, eventually_ge_atTop 1] with N hN hlog _
    have hN_pos : (0 : ℝ) < N := by positivity
    have hx_pos : 0 < Real.log N / N := div_pos (by linarith) hN_pos
    rw [Real.norm_eq_abs, abs_of_pos hx_pos, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (m N : ℝ) / N), one_mul] at hN
    exact hx_pos.trans_le hN
  rw [Asymptotics.isLittleO_iff]
  intro δ hδ
  filter_upwards [Asymptotics.isLittleO_iff.mp ha_ub hδ, ht_pos, ht_ub] with N hN ht0 ht12
  have hpow : ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) ≤
      ((m N : ℝ) / N) ^ k := by
    have h := Real.rpow_le_rpow_of_exponent_ge ht0 (ht12.trans (by norm_num)) hk_le
    rwa [Real.rpow_natCast] at h
  have hle : ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) *
      (N : ℝ) ^ r ≤ ((m N : ℝ) / N) ^ k * (N : ℝ) ^ r :=
    mul_le_mul_of_nonneg_right hpow (by positivity)
  have h1_nn : 0 ≤ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) *
      (N : ℝ) ^ r := mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
  have h2_nn : 0 ≤ ((m N : ℝ) / N) ^ k * (N : ℝ) ^ r := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1_nn] at hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2_nn]
  exact hN.trans (mul_le_mul_of_nonneg_left hle hδ.le)

private lemma propMainAsymp_of_thmMain {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ)
    (ht_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) *
      Real.sqrt (Real.log N)) =o[atTop] a)
    (ha_ub : a =o[atTop] fun N : ℕ ↦
      ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) *
        (N : ℝ) ^ r) :
    PropMainAsymp k r C H m a :=
  prop_main_asymp hr hrk hC H hmax hvar m (ht_lb_to_log_div hr hrk m ht_lb) ht_ub a ha_pos
    (ha_lb_drop_sqrt_log m a ha_lb) (ha_ub_to_prop_main hr hrk m ht_lb ht_ub a ha_ub)

private lemma exp_form_of_tendsto_log_div_um {P rate : ℕ → ℝ}
    (htend : Tendsto (fun N ↦ Real.log (P N) / (-rate N)) atTop (𝓝 1))
    (hrate : ∀ᶠ N in atTop, 0 < rate N) (hP : ∀ᶠ N in atTop, 0 < P N) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, P N = Real.exp (-(1 + o N) * rate N) := by
  refine ⟨fun N ↦ Real.log (P N) / (-rate N) - 1,
    by simpa only [sub_self] using htend.sub_const 1, ?_⟩
  filter_upwards [hrate, hP] with N hrp hPp
  have hne : (-rate N) ≠ 0 := neg_ne_zero.mpr hrp.ne'
  rw [show -(1 + (Real.log (P N) / (-rate N) - 1)) * rate N = Real.log (P N) by
    field_simp [hne]; ring, Real.exp_log hPp]

end Helpers

/-! ### 2. Moderate Deviations for `D^H(B_m)` (`thm:main`) -/

section ThmMain

private lemma approx_tail_eps_a {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C) (m : ℕ → ℕ)
    (ht_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) *
      Real.sqrt (Real.log N)) =o[atTop] a)
    (ha_ub : a =o[atTop] fun N ↦
      ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) *
        (N : ℝ) ^ r)
    (hasymp : PropMainAsymp k r C H m a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (uniformOrderingMeasure (Fin N)).real
        {σ : VertexOrdering (Fin N) |
          ε * a N ≤ |(H N).uniformDev (m N) (orderingPrefix σ (m N) : Set (Fin N)) -
            (H N).degreeProcess (m N) σ|} ≤
        Real.exp (-2 * ((a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) *
          (1 - (m N : ℝ) / N) * (H N).degreeVariance * N)))) := by
  have hα_lb : ∃ c₀ > 0, ∀ᶠ N : ℕ in atTop,
      c₀ * ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) ≤ ε * a N := by
    refine ⟨ε, hε, ?_⟩
    filter_upwards [Asymptotics.isLittleO_iff.mp (ha_lb_drop_sqrt_log m a ha_lb) one_pos,
      ha_pos] with N hN ha0
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_pos ha0,
      one_mul] at hN
    calc ε * ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2)
        = ε * (((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2)) := by ring
      _ ≤ ε * a N := mul_le_mul_of_nonneg_left hN hε.le
  obtain ⟨ω, hω_top, hω_ev⟩ := approximation_tail_bound hr hrk hC H hmax m ht_lb ht_ub
    (fun N ↦ ε * a N) hα_lb (ha_ub.const_mul_left ε)
  filter_upwards [hω_ev, tendsto_atTop.mp hω_top (2 * C / ε ^ 2),
    hasymp.t_pos, hasymp.den_bounds] with N hbd hω ⟨ht0, _, _, hN1⟩ ⟨hD_lb, _⟩
  refine hbd.trans (Real.exp_le_exp.mpr ?_)
  let tN : ℝ := (m N : ℝ) / N
  let DN : ℝ := tN ^ (2 * k - 1) * (1 - tN) * (H N).degreeVariance * N
  have hden_pos : 0 < tN ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by positivity
  have hDN_pos : 0 < DN := lt_of_lt_of_le (by positivity) hD_lb
  have h1 : tN ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) ≤ 2 * C * DN :=
    ((div_le_iff₀ (by positivity : 0 < 2 * C)).mp hD_lb).trans_eq (mul_comm _ _)
  have hω_le : 2 * C ≤ ω N * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε)).mp hω
  rw [neg_mul, neg_div, neg_mul, neg_le_neg_iff, mul_div_assoc',
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc 2 * (a N) ^ 2 * (tN ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1))
      ≤ 2 * (a N) ^ 2 * (2 * C * DN) := by gcongr
    _ = (2 * C) * (a N) ^ 2 * (2 * DN) := by ring
    _ ≤ (ω N * ε ^ 2) * (a N) ^ 2 * (2 * DN) := by gcongr
    _ = ω N * (ε * a N) ^ 2 * (2 * DN) := by ring

/-- **Signed exponential tail bounds for `D^{H_N}(B_m)` (`thm:main`)**: for `s = ±1` and any
`η ∈ (0, 1)`, eventually the tail probability `ℙ(s · D(B_m) ≥ a_N)` lies between
`exp(-(1 + η) · rate_N)` and `exp(-(1 - η) · rate_N)`. -/
theorem uniformDev_signed_tail_bounds {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ)
    (ht_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) *
      Real.sqrt (Real.log N)) =o[atTop] a)
    (ha_ub : a =o[atTop] fun N : ℕ ↦
      ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) *
        (N : ℝ) ^ r)
    {s : ℝ} (hs : s = 1 ∨ s = -1) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ᶠ N : ℕ in atTop,
      Real.exp (-(1 + η) * ((a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) *
          (1 - (m N : ℝ) / N) * (H N).degreeVariance * N)))) ≤
        (uniformSubsetMeasure (Fin N) (m N)).real
          {B : Set (Fin N) | a N ≤ s * (H N).uniformDev (m N) B} ∧
      (uniformSubsetMeasure (Fin N) (m N)).real
          {B : Set (Fin N) | a N ≤ s * (H N).uniformDev (m N) B} ≤
        Real.exp (-(1 - η) * ((a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) *
          (1 - (m N : ℝ) / N) * (H N).degreeVariance * N)))) := by
  have hasymp := propMainAsymp_of_thmMain hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos ha_lb ha_ub
  let ε : ℝ := min (1 / 4) (η / 32)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le32 : ε ≤ η / 32 := min_le_right _ _
  have hε_le14 : ε ≤ 1 / 4 := min_le_left _ _
  have hη2_0 : 0 < η / 2 := half_pos hη0
  have hη2_1 : η / 2 < 1 := by linarith
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have ht_lb_p := ht_lb_to_log_div hr hrk m ht_lb
  have ha_lb_p := ha_lb_drop_sqrt_log m a ha_lb
  have ha_ub_p := ha_ub_to_prop_main hr hrk m ht_lb ht_ub a ha_ub
  have hsub_ev := degreeProcess_signed_tail_bounds hr hrk hC H hmax hvar m ht_lb_p ht_ub
    (fun N ↦ (1 - ε) * a N) (ha_pos.mono fun _ h ↦ mul_pos (by linarith) h)
    (ha_lb_p.const_mul_right (by linarith)) (ha_ub_p.const_mul_left _) hs hη2_0 hη2_1
  have hadd_ev := degreeProcess_signed_tail_bounds hr hrk hC H hmax hvar m ht_lb_p ht_ub
    (fun N ↦ (1 + ε) * a N) (ha_pos.mono fun _ h ↦ mul_pos (by linarith) h)
    (ha_lb_p.const_mul_right (by linarith)) (ha_ub_p.const_mul_left _) hs hη2_0 hη2_1
  have happ_ev := approx_tail_eps_a hr hrk hC H hmax m ht_lb ht_ub a ha_pos ha_lb ha_ub hasymp hε0
  have hgap1 : (1 - η / 2) * (1 - ε) ^ 2 ≥ 1 - 3 * η / 4 := by
    have hsq : 1 - 2 * ε ≤ (1 - ε) ^ 2 := by nlinarith [sq_nonneg ε]
    have h2 : (1 - η / 2) * (1 - η / 16) ≤ (1 - η / 2) * (1 - ε) ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith [sq_nonneg η]
  have hgap2 : (1 + η / 2) * (1 + ε) ^ 2 ≤ 1 + 3 * η / 4 := by
    have hsq : (1 + ε) ^ 2 ≤ 1 + 3 * ε := by nlinarith [hε0, hε_le14]
    have h2 : (1 + η / 2) * (1 + ε) ^ 2 ≤ (1 + η / 2) * (1 + 3 * η / 32) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [hη0, hη1]
  let rate : ℕ → ℝ := fun N ↦ (a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) *
    (1 - (m N : ℝ) / N) * (H N).degreeVariance * N))
  have hrate_cut : ∀ᶠ N : ℕ in atTop,
      Real.exp (-2 * rate N) ≤ (1 / 2) * Real.exp (-(1 + 3 * η / 4) * rate N) ∧
      Real.exp (-(1 + η) * rate N) ≤ (1 / 2) * Real.exp (-(1 + 3 * η / 4) * rate N) ∧
      Real.exp (-(1 - 3 * η / 4) * rate N) ≤ (1 / 2) * Real.exp (-(1 - η) * rate N) ∧
      Real.exp (-2 * rate N) ≤ (1 / 2) * Real.exp (-(1 - η) * rate N) := by
    have hM : ∀ c > 0, ∀ᶠ N : ℕ in atTop, Real.log 2 ≤ c * rate N := fun c hc ↦
      (tendsto_atTop.mp hasymp.rate_top (Real.log 2 / c)).mono fun N hN ↦ (div_le_iff₀' hc).mp hN
    filter_upwards [hM (η / 4) (by positivity), hM (1 / 4) (by norm_num),
      hasymp.rate_pos] with N h1 h2 hrp
    have hlog2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hlog2, ← Real.exp_add, Real.exp_le_exp]; nlinarith [h2, hrp, hη0, hη1]
    · rw [← hlog2, ← Real.exp_add, Real.exp_le_exp]; linarith
    · rw [← hlog2, ← Real.exp_add, Real.exp_le_exp]; linarith
    · rw [← hlog2, ← Real.exp_add, Real.exp_le_exp]; nlinarith [h2, hrp, hη0, hη1]
  filter_upwards [hasymp.t_pos, hasymp.rate_pos, hsub_ev, hadd_ev, happ_ev, hrate_cut] with
    N ⟨_, _, hmN, _⟩ hrp ⟨_, hsub_hi⟩ ⟨hadd_lo, _⟩ happ ⟨hc1, hc2, hc3, hc4⟩
  have htr := uniformSubsetMeasure_uniformDev_tail_eq_ordering (H N)
    (by simpa only [Fintype.card_fin] using hmN) (fun x ↦ a N ≤ s * x)
  change (uniformSubsetMeasure (Fin N) (m N)).real
      {B : Set (Fin N) | a N ≤ s * (H N).uniformDev (m N) B} = _ at htr
  rw [htr]
  let μ := uniformOrderingMeasure (Fin N)
  let DN : Set (VertexOrdering (Fin N)) :=
    {σ | a N ≤ s * (H N).uniformDev (m N) (orderingPrefix σ (m N) : Set (Fin N))}
  let E_err : Set (VertexOrdering (Fin N)) :=
    {σ | ε * a N ≤ |(H N).uniformDev (m N) (orderingPrefix σ (m N) : Set (Fin N)) -
      (H N).degreeProcess (m N) σ|}
  have hcov_hi : DN ⊆ {σ | (1 - ε) * a N ≤ s * (H N).degreeProcess (m N) σ} ∪ E_err := fun σ hσ ↦
    (em (σ ∈ E_err)).elim Or.inr fun herr ↦ Or.inl <| by
      have h1 : |s * (H N).uniformDev (m N) (orderingPrefix σ (m N) : Set (Fin N)) -
          s * (H N).degreeProcess (m N) σ| < ε * a N := by
        rw [← mul_sub, abs_mul, hs_abs, one_mul]; exact lt_of_not_ge herr
      have h2 : a N ≤ s * (H N).uniformDev (m N) (orderingPrefix σ (m N) : Set (Fin N)) := hσ
      change (1 - ε) * a N ≤ s * (H N).degreeProcess (m N) σ; linarith [(abs_lt.mp h1).2]
  have hcov_lo : {σ | (1 + ε) * a N ≤ s * (H N).degreeProcess (m N) σ} ⊆ DN ∪ E_err := fun σ hσ ↦
    (em (σ ∈ E_err)).elim Or.inr fun herr ↦ Or.inl <| by
      have h1 : |s * (H N).degreeProcess (m N) σ -
          s * (H N).uniformDev (m N) (orderingPrefix σ (m N) : Set (Fin N))| < ε * a N := by
        rw [← mul_sub, abs_mul, hs_abs, one_mul, abs_sub_comm]; exact lt_of_not_ge herr
      have h2 : (1 + ε) * a N ≤ s * (H N).degreeProcess (m N) σ := hσ
      change a N ≤ s * (H N).uniformDev (m N) (orderingPrefix σ (m N) : Set (Fin N))
      linarith [(abs_lt.mp h1).2]
  have hsub_arg : ((1 - ε) * a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) *
      (1 - (m N : ℝ) / N) * (H N).degreeVariance * N)) = (1 - ε) ^ 2 * rate N := by
    dsimp only [rate]; ring
  have hadd_arg : ((1 + ε) * a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) *
      (1 - (m N : ℝ) / N) * (H N).degreeVariance * N)) = (1 + ε) ^ 2 * rate N := by
    dsimp only [rate]; ring
  have hsub_exp : Real.exp (-(1 - η / 2) * (((1 - ε) * a N) ^ 2 / (2 * (((m N : ℝ) / N) ^
      (2 * k - 1) * (1 - (m N : ℝ) / N) * (H N).degreeVariance * N)))) ≤
      Real.exp (-(1 - 3 * η / 4) * rate N) := by
    rw [hsub_arg]; exact Real.exp_le_exp.mpr (by nlinarith [hgap1, hrp])
  have hadd_exp : Real.exp (-(1 + 3 * η / 4) * rate N) ≤ Real.exp (-(1 + η / 2) *
      (((1 + ε) * a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) *
      (1 - (m N : ℝ) / N) * (H N).degreeVariance * N)))) := by
    rw [hadd_arg]; exact Real.exp_le_exp.mpr (by nlinarith [hgap2, hrp])
  refine ⟨?_, ?_⟩
  · have hu := (measureReal_mono hcov_lo (μ := μ)).trans (measureReal_union_le DN E_err)
    have hlo' : Real.exp (-(1 + 3 * η / 4) * rate N) ≤ μ.real DN + μ.real E_err :=
      hadd_exp.trans (hadd_lo.trans hu)
    linarith [happ, hc1, hc2, hlo']
  · have hu := (measureReal_mono hcov_hi (μ := μ)).trans (measureReal_union_le _ E_err)
    have hhi' : μ.real DN ≤ Real.exp (-(1 - 3 * η / 4) * rate N) + μ.real E_err :=
      hu.trans (add_le_add (hsub_hi.trans hsub_exp) le_rfl)
    linarith [happ, hc3, hc4, hhi']

private lemma uniformDev_signed_tail_tendsto_log_div {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C : ℝ} (hC : 0 < C) (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ)
    (ht_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) *
      Real.sqrt (Real.log N)) =o[atTop] a)
    (ha_ub : a =o[atTop] fun N ↦
      ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) *
        (N : ℝ) ^ r)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Tendsto (fun N : ℕ ↦
      Real.log ((uniformSubsetMeasure (Fin N) (m N)).real
        {B : Set (Fin N) | a N ≤ s * (H N).uniformDev (m N) B}) /
        (-((a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) * (1 - (m N : ℝ) / N) *
          (H N).degreeVariance * N))))) atTop (𝓝 1) := by
  have hasymp := propMainAsymp_of_thmMain hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos ha_lb ha_ub
  rw [Metric.tendsto_atTop]
  intro η hη
  set η' : ℝ := min (1 / 2) (η / 2)
  have hη'0 : 0 < η' := lt_min (by norm_num) (by positivity)
  have hbds := uniformDev_signed_tail_bounds hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos
    ha_lb ha_ub hs hη'0 ((min_le_left _ _).trans_lt (by norm_num))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hbds.and hasymp.rate_pos)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨⟨hlo, hhi⟩, hrp⟩ := hN₀ N hN
  set P := (uniformSubsetMeasure (Fin N) (m N)).real
    {B : Set (Fin N) | a N ≤ s * (H N).uniformDev (m N) B}
  set rate := (a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) * (1 - (m N : ℝ) / N) *
    (H N).degreeVariance * N))
  have hP_pos : 0 < P := lt_of_lt_of_le (Real.exp_pos _) hlo
  have hlog_lo : -(1 + η') * rate ≤ Real.log P := (Real.le_log_iff_exp_le hP_pos).mpr hlo
  have hlog_hi : Real.log P ≤ -(1 - η') * rate := (Real.log_le_iff_le_exp hP_pos).mpr hhi
  have hdiv_lo : 1 - η' ≤ Real.log P / (-rate) := by
    rw [le_div_iff_of_neg (neg_lt_zero.mpr hrp)]; linarith
  have hdiv_hi : Real.log P / (-rate) ≤ 1 + η' := by
    rw [div_le_iff_of_neg (neg_lt_zero.mpr hrp)]; linarith
  rw [Real.dist_eq, abs_lt]
  have hη'η : η' < η := (min_le_right _ _).trans_lt (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- **Log-rate asymptotic for upper tail of `D^{H_N}(B_m)` (`thm:main`)**. -/
theorem uniformDev_tail_upper_tendsto_log_div {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C : ℝ} (hC : 0 < C) (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ)
    (ht_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) *
      Real.sqrt (Real.log N)) =o[atTop] a)
    (ha_ub : a =o[atTop] fun N ↦
      ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) *
        (N : ℝ) ^ r) :
    Tendsto (fun N : ℕ ↦
      Real.log ((uniformSubsetMeasure (Fin N) (m N)).real
        {B : Set (Fin N) | a N ≤ (H N).uniformDev (m N) B}) /
        (-((a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) * (1 - (m N : ℝ) / N) *
          (H N).degreeVariance * N))))) atTop (𝓝 1) := by
  simpa only [one_mul] using uniformDev_signed_tail_tendsto_log_div hr hrk hC H hmax hvar m
    ht_lb ht_ub a ha_pos ha_lb ha_ub (Or.inl rfl)

/-- **Log-rate asymptotic for lower tail of `D^{H_N}(B_m)` (`thm:main`)**. -/
theorem uniformDev_tail_lower_tendsto_log_div {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C : ℝ} (hC : 0 < C) (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ)
    (ht_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) *
      Real.sqrt (Real.log N)) =o[atTop] a)
    (ha_ub : a =o[atTop] fun N ↦
      ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) *
        (N : ℝ) ^ r) :
    Tendsto (fun N : ℕ ↦
      Real.log ((uniformSubsetMeasure (Fin N) (m N)).real
        {B : Set (Fin N) | (H N).uniformDev (m N) B ≤ -a N}) /
        (-((a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) * (1 - (m N : ℝ) / N) *
          (H N).degreeVariance * N))))) atTop (𝓝 1) := by
  simpa only [Set.mem_ofPred_eq, neg_mul, one_mul, le_neg] using
    uniformDev_signed_tail_tendsto_log_div hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos ha_lb
      ha_ub (Or.inr rfl)

/-- **Upper tail moderate deviations for `D^{H_N}(B_m)` (`thm:main`)**. -/
theorem uniformDev_tail_upper {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ)
    (ht_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) *
      Real.sqrt (Real.log N)) =o[atTop] a)
    (ha_ub : a =o[atTop] fun N ↦
      ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) *
        (N : ℝ) ^ r) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformSubsetMeasure (Fin N) (m N)).real
          {B : Set (Fin N) | a N ≤ (H N).uniformDev (m N) B} =
          Real.exp (-(1 + o N) * (a N) ^ 2 / (2 * (1 - (m N : ℝ) / N) *
            ((m N : ℝ) / N) ^ (2 * k - 1) * (H N).degreeVariance * N)) := by
  have hasymp := propMainAsymp_of_thmMain hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos ha_lb ha_ub
  have hbds := uniformDev_signed_tail_bounds hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos
    ha_lb ha_ub (Or.inl rfl) (η := 1 / 2) (by norm_num) (by norm_num)
  have hP : ∀ᶠ N : ℕ in atTop, 0 < (uniformSubsetMeasure (Fin N) (m N)).real
      {B : Set (Fin N) | a N ≤ (H N).uniformDev (m N) B} :=
    hbds.mono fun _ h ↦ by simpa only [one_mul] using lt_of_lt_of_le (Real.exp_pos _) h.1
  obtain ⟨o, ho, heq⟩ := exp_form_of_tendsto_log_div_um
    (uniformDev_tail_upper_tendsto_log_div hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos
      ha_lb ha_ub) hasymp.rate_pos hP
  refine ⟨o, ho, heq.mono fun N hN ↦ ?_⟩
  rw [hN]; congr 1; ring

/-- **Lower tail moderate deviations for `D^{H_N}(B_m)` (`thm:main`)**. -/
theorem uniformDev_tail_lower {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ)
    (ht_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) *
      Real.sqrt (Real.log N)) =o[atTop] a)
    (ha_ub : a =o[atTop] fun N ↦
      ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) *
        (N : ℝ) ^ r) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformSubsetMeasure (Fin N) (m N)).real
          {B : Set (Fin N) | (H N).uniformDev (m N) B ≤ -a N} =
          Real.exp (-(1 + o N) * (a N) ^ 2 / (2 * (1 - (m N : ℝ) / N) *
            ((m N : ℝ) / N) ^ (2 * k - 1) * (H N).degreeVariance * N)) := by
  have hasymp := propMainAsymp_of_thmMain hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos ha_lb ha_ub
  have hbds := uniformDev_signed_tail_bounds hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos
    ha_lb ha_ub (Or.inr rfl) (η := 1 / 2) (by norm_num) (by norm_num)
  have hP : ∀ᶠ N : ℕ in atTop, 0 < (uniformSubsetMeasure (Fin N) (m N)).real
      {B : Set (Fin N) | (H N).uniformDev (m N) B ≤ -a N} :=
    hbds.mono fun _ h ↦ by
      simpa only [Set.mem_ofPred_eq, neg_mul, one_mul, le_neg] using
        lt_of_lt_of_le (Real.exp_pos _) h.1
  obtain ⟨o, ho, heq⟩ := exp_form_of_tendsto_log_div_um
    (uniformDev_tail_lower_tendsto_log_div hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos
      ha_lb ha_ub) hasymp.rate_pos hP
  refine ⟨o, ho, heq.mono fun N hN ↦ ?_⟩
  rw [hN]; congr 1; ring

/-- **Theorem 1.2 (`\label{thm:main}`, `irreg.tex:469–479`)**: moderate deviations for
`D^{H_N}(B_m)` (both upper and lower tails). -/
theorem uniformDev_tail {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ)
    (ht_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) *
      Real.sqrt (Real.log N)) =o[atTop] a)
    (ha_ub : a =o[atTop] fun N ↦
      ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) *
        (N : ℝ) ^ r) :
    (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformSubsetMeasure (Fin N) (m N)).real
          {B : Set (Fin N) | a N ≤ (H N).uniformDev (m N) B} =
          Real.exp (-(1 + o N) * (a N) ^ 2 / (2 * (1 - (m N : ℝ) / N) *
            ((m N : ℝ) / N) ^ (2 * k - 1) * (H N).degreeVariance * N))) ∧
    (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformSubsetMeasure (Fin N) (m N)).real
          {B : Set (Fin N) | (H N).uniformDev (m N) B ≤ -a N} =
          Real.exp (-(1 + o N) * (a N) ^ 2 / (2 * (1 - (m N : ℝ) / N) *
            ((m N : ℝ) / N) ^ (2 * k - 1) * (H N).degreeVariance * N))) :=
  ⟨uniformDev_tail_upper hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos ha_lb ha_ub,
   uniformDev_tail_lower hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos ha_lb ha_ub⟩

end ThmMain

/-! ### 3. Central Limit Theorem for `D^H(B_m)` (`thm:clt`) -/

section ThmCLT

private lemma clt_log_tN_bounds {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) (m : ℕ → ℕ)
    (ht_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2) :
    let t : ℕ → ℝ := fun N ↦ (m N : ℝ) / N
    (∀ᶠ N : ℕ in atTop, 0 < t N ∧ t N ≤ 1 / 2 ∧ m N ≤ N ∧ 1 ≤ N) ∧
    Tendsto (fun N : ℕ ↦ t N ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) * N) atTop atTop ∧
    Tendsto (fun N : ℕ ↦ t N * N) atTop atTop ∧
    (∀ c > 0, ∀ᶠ N : ℕ in atTop, 2 * Real.log (N : ℝ) ≤ c * (t N * N)) := by
  intro t
  have hk2 : 2 ≤ k := hr.trans hrk
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hkr_pos : 0 < ((k : ℝ) - 1) / ((r : ℝ) - 1) := div_pos hk1 hr1
  have hkr_ge1 : 1 ≤ ((k : ℝ) - 1) / ((r : ℝ) - 1) := (one_le_div hr1).mpr (by gcongr)
  have hmul_exps : (((r : ℝ) - 1) / ((k : ℝ) - 1)) * (((k : ℝ) - 1) / ((r : ℝ) - 1)) = 1 := by
    field_simp [hr1.ne', hk1.ne']
  have hlog_ge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    tendsto_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have ht_pos : ∀ᶠ N : ℕ in atTop, 0 < t N ∧ t N ≤ 1 / 2 ∧ m N ≤ N ∧ 1 ≤ N := by
    filter_upwards [Asymptotics.isLittleO_iff.mp (ht_lb_to_log_div hr hrk m ht_lb) one_pos,
      ht_ub, hlog_ge1, eventually_ge_atTop 1] with N hN htN hlog hN1
    have hN_pos : (0 : ℝ) < N := by positivity
    have hl_pos : 0 < Real.log N / N := div_pos (by linarith) hN_pos
    rw [Real.norm_eq_abs, abs_of_pos hl_pos, Real.norm_eq_abs,
      abs_of_nonneg (by dsimp only [t]; positivity : 0 ≤ t N), one_mul] at hN
    have hmN : m N ≤ N := Nat.cast_le.mp ((div_le_iff₀ hN_pos).mp htN |>.trans (by linarith))
    exact ⟨hl_pos.trans_le hN, htN, hmN, hN1⟩
  let Q : ℕ → ℝ := fun N ↦ t N ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) * N
  have hlog_Q : (fun N : ℕ ↦ Real.log N) =o[atTop] Q := by
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    have hδ' : 0 < δ ^ (((r : ℝ) - 1) / ((k : ℝ) - 1)) := Real.rpow_pos_of_pos hδ _
    filter_upwards [Asymptotics.isLittleO_iff.mp ht_lb hδ', hlog_ge1,
      eventually_ge_atTop 1] with N hN hlog _
    have hN_pos : (0 : ℝ) < N := by positivity
    have ht_nn : 0 ≤ t N := by dsimp only [t]; positivity
    have hl_nn : 0 ≤ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1)) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hl_nn, Real.norm_eq_abs, abs_of_nonneg ht_nn] at hN
    have hpow := Real.rpow_le_rpow hl_nn hN hkr_pos.le
    rw [← Real.rpow_mul (by positivity), hmul_exps, Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg hδ.le _) ht_nn, ← Real.rpow_mul hδ.le, hmul_exps,
      Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow hN_pos.le
    rw [div_mul_cancel₀ _ hN_pos.ne'] at hmul
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith), Real.norm_eq_abs,
      abs_of_nonneg (by dsimp only [Q]; positivity)]
    exact hmul.trans_eq (by dsimp only [Q]; ring)
  have hQ_le : ∀ᶠ N : ℕ in atTop, Q N ≤ t N * N := by
    filter_upwards [ht_pos] with N ⟨ht0, ht12, _, hN1⟩
    have hp : t N ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) ≤ t N :=
      (Real.rpow_le_rpow_of_exponent_ge ht0 (ht12.trans (by norm_num)) hkr_ge1).trans_eq
        (Real.rpow_one _)
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  have hQ_top : Tendsto Q atTop atTop := by
    have hle : ∀ᶠ N : ℕ in atTop, Real.log N ≤ Q N := by
      filter_upwards [Asymptotics.isLittleO_iff.mp hlog_Q one_pos, hlog_ge1] with N hN hlog
      simpa [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log N),
        abs_of_nonneg (by dsimp only [Q]; positivity : 0 ≤ Q N)] using hN
    exact tendsto_atTop_mono' atTop hle (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog_c : ∀ c > 0, ∀ᶠ N : ℕ in atTop, 2 * Real.log (N : ℝ) ≤ c * (t N * N) := by
    intro c hc
    filter_upwards [Asymptotics.isLittleO_iff.mp hlog_Q (by positivity : 0 < c / 2),
      hlog_ge1, hQ_le] with N hN hlog hQt
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith), Real.norm_eq_abs,
      abs_of_nonneg (by dsimp only [Q]; positivity)] at hN
    calc 2 * Real.log (N : ℝ) ≤ 2 * ((c / 2) * Q N) := by linarith
      _ ≤ 2 * ((c / 2) * (t N * N)) := by gcongr
      _ = c * (t N * N) := by ring
  exact ⟨ht_pos, hQ_top, tendsto_atTop_mono' atTop hQ_le hQ_top, hlog_c⟩

private lemma rpow_half_sub_sq {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ ((n : ℝ) - 1 / 2)) ^ 2 = x ^ (2 * n - 1) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx, show ((n : ℝ) - 1 / 2) * 2 = ((2 * n - 1 : ℕ) : ℝ) by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring,
    Real.rpow_natCast]

private lemma clt_norm_bounds {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ)
    (ht_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2) :
    let t : ℕ → ℝ := fun N ↦ (m N : ℝ) / N
    let σ₁ : ℕ → ℝ := fun N ↦
      Real.sqrt (1 - t N) * t N ^ ((k : ℝ) - 1 / 2) * Real.sqrt (H N).degreeVariance * Real.sqrt N
    (∀ᶠ N : ℕ in atTop, 0 < σ₁ N ∧
      t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) / (2 * C) ≤ σ₁ N ^ 2 ∧
      σ₁ N ^ 2 ≤ C ^ 2 * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) ∧
      σ₁ N ^ 2 = t N ^ (2 * k - 1) * (1 - t N) * (H N).degreeVariance * N) ∧
    (σ₁ =o[atTop] fun N : ℕ ↦
      t N ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) * (N : ℝ) ^ r) := by
  intro t σ₁
  obtain ⟨ht_pos, hQ_top, _, _⟩ := clt_log_tN_bounds hr hrk m ht_lb ht_ub
  have hsq_bounds : ∀ᶠ N : ℕ in atTop, 0 < σ₁ N ∧
      t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) / (2 * C) ≤ σ₁ N ^ 2 ∧
      σ₁ N ^ 2 ≤ C ^ 2 * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) ∧
      σ₁ N ^ 2 = t N ^ (2 * k - 1) * (1 - t N) * (H N).degreeVariance * N := by
    filter_upwards [ht_pos, hmax, hvar] with N ⟨ht0, ht12, _, hN1⟩ hmaxN hvarN
    have hN_pos : (0 : ℝ) < N := by positivity
    have h1mt_pos : 0 < 1 - t N := by linarith
    have h1mt_lb : 1 / 2 ≤ 1 - t N := by linarith
    have hvar_pos : 0 < (H N).degreeVariance := lt_of_lt_of_le (by positivity) hvarN
    have hσ_pos : 0 < σ₁ N := by
      dsimp only [σ₁]
      exact mul_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr h1mt_pos)
        (Real.rpow_pos_of_pos ht0 _)) (Real.sqrt_pos.mpr hvar_pos)) (Real.sqrt_pos.mpr hN_pos)
    have ht_sq : (t N ^ ((k : ℝ) - 1 / 2)) ^ 2 = t N ^ (2 * k - 1) :=
      rpow_half_sub_sq ht0.le (by omega)
    have hσ_sq : σ₁ N ^ 2 = t N ^ (2 * k - 1) * (1 - t N) * (H N).degreeVariance * N := by
      dsimp only [σ₁]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h1mt_pos.le, ht_sq,
        Real.sq_sqrt hvar_pos.le, Real.sq_sqrt hN_pos.le]
      ring
    have hN_pow : (N : ℝ) ^ (2 * r - 2) * N = (N : ℝ) ^ (2 * r - 1) := by
      rw [← pow_succ, show 2 * r - 2 + 1 = 2 * r - 1 by omega]
    have hvar_ub : (H N).degreeVariance ≤ C ^ 2 * (N : ℝ) ^ (2 * r - 2) := by
      have h2m : (H N).degreeSecondMoment ≤ C ^ 2 * (N : ℝ) ^ (2 * r - 2) := by
        rw [(H N).degreeSecondMoment_def, Fintype.card_fin, div_le_iff₀ hN_pos]
        have h2r : (r - 1) * 2 = 2 * r - 2 := by omega
        calc ∑ x : Fin N, (H N).degree x ^ 2
            ≤ ∑ _x : Fin N, C ^ 2 * (N : ℝ) ^ (2 * r - 2) := Finset.sum_le_sum fun x _ ↦ by
              have hdx : (H N).degree x ≤ C * (N : ℝ) ^ (r - 1) := by
                have h1 := (H N).degree_le_pow_mul_maxSetDegree (by omega : 1 ≤ r) hrk x
                rw [Fintype.card_fin] at h1
                exact h1.trans ((mul_le_mul_of_nonneg_left hmaxN (by positivity)).trans_eq
                  (mul_comm _ _))
              have hsq := pow_le_pow_left₀ ((H N).degree_nonneg x) hdx 2
              rw [mul_pow, ← pow_mul, h2r] at hsq; exact hsq
          _ = C ^ 2 * (N : ℝ) ^ (2 * r - 2) * N := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      exact ((H N).degreeVariance_eq_sub_sq ▸ sub_le_self _ (sq_nonneg _)).trans h2m
    refine ⟨hσ_pos, ?_, ?_, hσ_sq⟩
    · calc t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) / (2 * C)
          = t N ^ (2 * k - 1) * (1 / 2) * ((N : ℝ) ^ (2 * r - 2) / C) * N := by
            rw [← hN_pow]; ring
        _ ≤ σ₁ N ^ 2 := by rw [hσ_sq]; gcongr
    · calc σ₁ N ^ 2 = t N ^ (2 * k - 1) * (1 - t N) * (H N).degreeVariance * N := hσ_sq
        _ ≤ t N ^ (2 * k - 1) * 1 * (C ^ 2 * (N : ℝ) ^ (2 * r - 2)) * N := by
            gcongr; linarith
        _ = C ^ 2 * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by rw [← hN_pow]; ring
  refine ⟨hsq_bounds, ?_⟩
  rw [Asymptotics.isLittleO_iff]
  intro δ hδ
  filter_upwards [tendsto_atTop.mp hQ_top (C ^ 2 / δ ^ 2), ht_pos, hsq_bounds] with
    N hQ ⟨ht0, _, _, hN1⟩ ⟨hσ0, _, hσ_ub, _⟩
  have hN_pos : (0 : ℝ) < N := by positivity
  have hpow_nn : 0 ≤ t N ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) *
      (N : ℝ) ^ r := by positivity
  rw [Real.norm_eq_abs, abs_of_pos hσ0, Real.norm_eq_abs, abs_of_nonneg hpow_nn]
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hδ.le hpow_nn) (hσ_ub.trans ?_)
  have hr1 : (r : ℝ) - 1 ≠ 0 := by exact_mod_cast (by omega : (r : ℤ) - 1 ≠ 0)
  have hexp : ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) * 2 =
      ((2 * k - 1 : ℕ) : ℝ) + ((k : ℝ) - 1) / ((r : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hr1]
  have ht_sq : (t N ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1)))) ^ 2 =
      t N ^ (2 * k - 1) * t N ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul ht0.le, hexp, Real.rpow_add ht0, Real.rpow_natCast]
  have hN_sq : ((N : ℝ) ^ r) ^ 2 = (N : ℝ) ^ (2 * r - 1) * N := by
    rw [← pow_mul, show r * 2 = (2 * r - 1) + 1 by omega, pow_add, pow_one]
  have hC2_le : C ^ 2 ≤ δ ^ 2 * (t N ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) * N) :=
    (div_le_iff₀' (sq_pos_of_pos hδ)).mp hQ
  rw [mul_pow, mul_pow, ht_sq, hN_sq]
  calc C ^ 2 * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)
      ≤ (δ ^ 2 * (t N ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) * N)) * t N ^ (2 * k - 1) *
          (N : ℝ) ^ (2 * r - 1) := by gcongr
    _ = δ ^ 2 * (t N ^ (2 * k - 1) * t N ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) *
          ((N : ℝ) ^ (2 * r - 1) * N)) := by ring

private lemma uniformDev_clt_ordering {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ)
    (ht_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2) :
    TendstoInDistribution
      (fun (N : ℕ) (σ : VertexOrdering (Fin N)) ↦
        (H N).uniformDev (m N) (orderingPrefix σ (m N) : Set (Fin N)) /
          (Real.sqrt (1 - (m N : ℝ) / N) * ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) *
            Real.sqrt (H N).degreeVariance * Real.sqrt N))
      atTop (id : ℝ → ℝ) (fun N ↦ uniformOrderingMeasure (Fin N)) (gaussianReal 0 1) := by
  let t : ℕ → ℝ := fun N ↦ (m N : ℝ) / N
  let σ₁ : ℕ → ℝ := fun N ↦
    Real.sqrt (1 - t N) * t N ^ ((k : ℝ) - 1 / 2) * Real.sqrt (H N).degreeVariance * Real.sqrt N
  obtain ⟨ht_pos, _, htN_top, hlog_c⟩ := clt_log_tN_bounds hr hrk m ht_lb ht_ub
  obtain ⟨hσ_bds, hσ_o⟩ := clt_norm_bounds hr hrk hC H hmax hvar m ht_lb ht_ub
  let ξ : (N : ℕ) → ℕ → VertexOrdering (Fin N) → ℝ := fun N j σ ↦
    if σ₁ N = 0 then 0
    else (degreeMartingale (H N) (m N) (j + 1) σ - degreeMartingale (H N) (m N) j σ) / σ₁ N
  have hξ_mda : IsMartingaleDiffArray ξ (fun N ↦ orderingFiltration (Fin N)) m
      (fun N ↦ uniformOrderingMeasure (Fin N)) := isMartingaleDiffArray_iff.mpr fun N j _ ↦ by
    by_cases h0 : σ₁ N = 0
    · have hfn : ξ N j = 0 := by ext σ; simp [ξ, h0]
      rw [hfn]
      exact ⟨stronglyMeasurable_zero, MemLp.zero, integrable_zero _ _ _, by simp⟩
    · have hfn : ξ N j = (σ₁ N)⁻¹ •
          (degreeMartingale (H N) (m N) (j + 1) - degreeMartingale (H N) (m N) j) := by
        ext σ; simp [ξ, h0, div_eq_inv_mul]
      have hmg := martingale_degreeMartingale (H N) (m N)
      have hsm : StronglyMeasurable[orderingFiltration (Fin N) (j + 1)]
          (degreeMartingale (H N) (m N) (j + 1) - degreeMartingale (H N) (m N) j) :=
        (hmg.stronglyAdapted (j + 1)).sub
          ((hmg.stronglyAdapted j).mono ((orderingFiltration (Fin N)).mono (Nat.le_succ j)))
      rw [hfn]
      refine ⟨hsm.const_smul _, (memLp_two_iff_integrable_sq
          ((hsm.const_smul _).mono ((orderingFiltration (Fin N)).le _)).aestronglyMeasurable).mpr
          Integrable.of_finite, Integrable.of_finite, ?_⟩
      have hself : (uniformOrderingMeasure (Fin N))[degreeMartingale (H N) (m N) j |
          orderingFiltration (Fin N) j] = degreeMartingale (H N) (m N) j :=
        condExp_of_stronglyMeasurable ((orderingFiltration (Fin N)).le j)
          (hmg.stronglyAdapted j) Integrable.of_finite
      filter_upwards [condExp_smul (μ := uniformOrderingMeasure (Fin N)) (σ₁ N)⁻¹
        (degreeMartingale (H N) (m N) (j + 1) - degreeMartingale (H N) (m N) j)
        (orderingFiltration (Fin N) j),
        condExp_sub
          (Integrable.of_finite : Integrable (degreeMartingale (H N) (m N) (j + 1))
            (uniformOrderingMeasure (Fin N)))
          (Integrable.of_finite : Integrable (degreeMartingale (H N) (m N) j)
            (uniformOrderingMeasure (Fin N)))
          (orderingFiltration (Fin N) j),
        hmg.2 j (j + 1) (Nat.le_succ j)] with σ h1 h2 h3
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply] at h1 h2 h3 ⊢
      rw [h1, h2, h3, hself, sub_self, mul_zero]
  have hξ_step : ∀ᶠ N : ℕ in atTop, ∀ j < m N, ∀ σ : VertexOrdering (Fin N),
      |ξ N j σ| ≤ C * Real.sqrt (2 * C) / Real.sqrt (t N * N) := by
    filter_upwards [ht_pos, hmax, hσ_bds] with
      N ⟨ht0, ht12, hmN, hN1⟩ hmaxN ⟨hσ0, hσ_lb, _, _⟩ j hj σ
    have hσ_ne : σ₁ N ≠ 0 := hσ0.ne'
    have hN_pos : (0 : ℝ) < N := by positivity
    have hdiff : |degreeMartingale (H N) (m N) (j + 1) σ -
        degreeMartingale (H N) (m N) j σ| ≤ C * t N ^ (k - 1) * (N : ℝ) ^ (r - 1) := by
      have hsub := degreeMartingale_succ_sub (H N) (m N) j σ
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), Fintype.card_fin] at hsub
      rw [hsub, abs_mul]
      have hjN : ((j + 1 : ℕ) : ℝ) / N ≤ t N :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) hN_pos.le
      have h1mj : 0 < 1 - ((j + 1 : ℕ) : ℝ) / N := by linarith
      have hcoeff_nn : 0 ≤ t N ^ (k - 1) * (1 - t N) / (1 - ((j + 1 : ℕ) : ℝ) / N) :=
        div_nonneg (mul_nonneg (by positivity) (by linarith)) h1mj.le
      have hcoeff_le : t N ^ (k - 1) * (1 - t N) / (1 - ((j + 1 : ℕ) : ℝ) / N) ≤ t N ^ (k - 1) :=
        (div_le_iff₀ h1mj).mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have hinc := (H N).abs_centeredIncrement_one_le (by omega : 1 ≤ r) hrk (Nat.succ_pos j)
        (by rw [Fintype.card_fin]; exact (Nat.succ_le_of_lt hj).trans hmN) σ
      rw [Fintype.card_fin] at hinc
      have hinc' : |(H N).centeredIncrement 1 (j + 1) σ| ≤ C * (N : ℝ) ^ (r - 1) :=
        hinc.trans ((mul_le_mul_of_nonneg_left hmaxN (by positivity)).trans_eq (mul_comm _ _))
      rw [abs_of_nonneg hcoeff_nn]
      exact (mul_le_mul hcoeff_le hinc' (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hσ_lb' : t N ^ (k - 1) * (N : ℝ) ^ (r - 1) * Real.sqrt (t N * N) / Real.sqrt (2 * C) ≤
        σ₁ N := by
      have hden_pos : 0 < Real.sqrt (2 * C) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ hden_pos]
      refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hσ0.le hden_pos.le) ?_
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        ← pow_mul, ← pow_mul, show (k - 1) * 2 = 2 * k - 2 by omega,
        show (r - 1) * 2 = 2 * r - 2 by omega]
      have htk : t N ^ (2 * k - 2) * t N = t N ^ (2 * k - 1) := by
        rw [← pow_succ, show 2 * k - 2 + 1 = 2 * k - 1 by omega]
      have hNr : (N : ℝ) ^ (2 * r - 2) * N = (N : ℝ) ^ (2 * r - 1) := by
        rw [← pow_succ, show 2 * r - 2 + 1 = 2 * r - 1 by omega]
      calc t N ^ (2 * k - 2) * (N : ℝ) ^ (2 * r - 2) * (t N * N)
          = (t N ^ (2 * k - 2) * t N) * ((N : ℝ) ^ (2 * r - 2) * N) := by ring
        _ = t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by rw [htk, hNr]
        _ ≤ σ₁ N ^ 2 * (2 * C) := (div_le_iff₀ (by positivity : 0 < 2 * C)).mp hσ_lb
    have hnum_pos : 0 < t N ^ (k - 1) * (N : ℝ) ^ (r - 1) * Real.sqrt (t N * N) := by positivity
    dsimp only [ξ]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hσ_ne), abs_div, abs_of_pos hσ0]
    calc |degreeMartingale (H N) (m N) (j + 1) σ - degreeMartingale (H N) (m N) j σ| / σ₁ N
        ≤ (C * t N ^ (k - 1) * (N : ℝ) ^ (r - 1)) /
            (t N ^ (k - 1) * (N : ℝ) ^ (r - 1) * Real.sqrt (t N * N) / Real.sqrt (2 * C)) :=
          div_le_div₀ (by positivity) hdiff (div_pos hnum_pos (by positivity)) hσ_lb'
      _ = C * Real.sqrt (2 * C) / Real.sqrt (t N * N) := by
          have ht_ne : t N ^ (k - 1) ≠ 0 := (pow_pos ht0 _).ne'
          have hN_ne : (N : ℝ) ^ (r - 1) ≠ 0 := (pow_pos hN_pos _).ne'
          have hs_ne : Real.sqrt (t N * N) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
          have hc_ne : Real.sqrt (2 * C) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
          field_simp [ht_ne, hN_ne, hs_ne, hc_ne]
  have hξ_lind : IsUncondLindebergArray ξ m (fun N ↦ uniformOrderingMeasure (Fin N)) := by
    rw [isUncondLindebergArray_iff]
    intro ε hε
    have hbound_ev : ∀ᶠ N : ℕ in atTop, C * Real.sqrt (2 * C) / Real.sqrt (t N * N) ≤ ε := by
      filter_upwards [tendsto_atTop.mp (Real.tendsto_sqrt_atTop.comp htN_top)
        (C * Real.sqrt (2 * C) / ε), ht_pos] with N hN ⟨ht0, _, _, hN1⟩
      exact (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
        ((div_le_iff₀ hε).mp hN |>.trans_eq (mul_comm _ _))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hξ_step, hbound_ev] with N hstep hbd
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hemp : {σ : VertexOrdering (Fin N) | ε < |ξ N j σ|} = ∅ := by
      ext σ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (hstep j (Finset.mem_range.mp hj) σ).trans hbd
    rw [hemp, setIntegral_empty]
  have hξ_qv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ (uniformOrderingMeasure (Fin N)).real
        {σ | ε ≤ |rowPredictableQuadVar ξ (fun N ↦ orderingFiltration (Fin N)) m
          (fun N ↦ uniformOrderingMeasure (Fin N)) N σ - 1|}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨c, hc, hqv⟩ := degreeQuadVar_close hr hrk hC (by positivity : 0 < ε / (4 * C))
    have hexp_zero : Tendsto (fun N : ℕ ↦ 4 * (N : ℝ) ^ 2 * Real.exp (-c * t N * N))
        atTop (𝓝 0) := by
      have hneg : Tendsto (fun N : ℕ ↦ -(c / 2) * (t N * N)) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (htN_top.const_mul_atTop (half_pos hc))).congr
          fun N ↦ by dsimp only [Function.comp_apply, t]; ring
      have hzero : Tendsto (fun N : ℕ ↦ 4 * Real.exp (-(c / 2) * (t N * N))) atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_apply] using
          (Real.tendsto_exp_atBot.comp hneg).const_mul 4
      refine squeeze_zero' (.of_forall fun N ↦ by positivity) ?_ hzero
      filter_upwards [hlog_c (c / 2) (half_pos hc), ht_pos] with N hlog ⟨_, _, _, hN1⟩
      have hN_pos : (0 : ℝ) < N := by positivity
      have hsq : (N : ℝ) ^ 2 = Real.exp (2 * Real.log N) := by
        rw [show (2 : ℝ) * Real.log N = ((2 : ℕ) : ℝ) * Real.log N by norm_num,
          Real.exp_nat_mul, Real.exp_log hN_pos]
      rw [hsq, mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hexp_zero
    filter_upwards [ht_pos, hmax, hσ_bds] with
      N ⟨ht0, ht12, _, hN1⟩ hmaxN ⟨hσ0, hσ_lb, _, hσ_sq⟩
    have hσ_ne : σ₁ N ≠ 0 := hσ0.ne'
    have hqvN := hqv (H N) hmaxN (by simpa only [Fintype.card_fin] using ht12)
    simp only [Fintype.card_fin] at hqvN
    refine (measureReal_mono fun σ hσ ↦ ?_).trans hqvN
    have hV_eq : rowPredictableQuadVar ξ (fun N ↦ orderingFiltration (Fin N)) m
        (fun N ↦ uniformOrderingMeasure (Fin N)) N σ =
        (H N).degreeQuadVar (m N) σ / σ₁ N ^ 2 := by
      rw [rowPredictableQuadVar_def, degreeQuadVar_eq_predictableQuadVariation_degreeProcess,
        predictableQuadVariation_def, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfn : (fun ω' ↦ ξ N j ω' ^ 2) = ((σ₁ N)⁻¹ ^ 2) •
          fun ω' ↦ ‖degreeMartingale (H N) (m N) (j + 1) ω' -
            degreeMartingale (H N) (m N) j ω'‖ ^ 2 := by
        ext ω'; dsimp only [ξ]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hσ_ne), div_eq_inv_mul, mul_pow]
        simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      have hsm := condExp_smul ((σ₁ N)⁻¹ ^ 2)
        (fun ω' ↦ ‖degreeMartingale (H N) (m N) (j + 1) ω' -
          degreeMartingale (H N) (m N) j ω'‖ ^ 2)
        (orderingFiltration (Fin N) j) (μ := uniformOrderingMeasure (Fin N))
      rw [hfn, eq_of_ae_eq_uniformOrderingMeasure hsm σ, Pi.smul_apply, smul_eq_mul,
        inv_pow, inv_mul_eq_div]
    rw [Set.mem_ofPred_eq, hV_eq, div_sub_one (sq_pos_of_pos hσ0).ne',
      abs_div, abs_of_pos (sq_pos_of_pos hσ0), le_div_iff₀ (sq_pos_of_pos hσ0)] at hσ
    rw [Set.mem_ofPred_eq, ← hσ_sq]
    have hpos_tN : 0 < t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by positivity
    calc ε / (4 * C) * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)
        = (ε / 2) * (t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) / (2 * C)) := by ring
      _ ≤ (ε / 2) * σ₁ N ^ 2 := mul_le_mul_of_nonneg_left hσ_lb (by positivity)
      _ < ε * σ₁ N ^ 2 := by nlinarith [sq_pos_of_pos hσ0]
      _ ≤ |(H N).degreeQuadVar (m N) σ - σ₁ N ^ 2| := hσ
  have hsum_clt : TendstoInDistribution (fun N σ ↦ ∑ j ∈ Finset.range (m N), ξ N j σ)
      atTop (id : ℝ → ℝ) (fun N ↦ uniformOrderingMeasure (Fin N)) (gaussianReal 0 1) :=
    hξ_mda.tendstoInDistribution_sum_of_uncondLindeberg (v := 1) (by simpa using hξ_qv)
      hξ_lind HasLaw.id
  let W : (N : ℕ) → VertexOrdering (Fin N) → ℝ := fun N σ ↦
    if σ₁ N = 0 then 0
    else ((H N).uniformDev (m N) (orderingPrefix σ (m N) : Set (Fin N)) -
      (H N).degreeProcess (m N) σ) / σ₁ N
  have hW_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦
      (uniformOrderingMeasure (Fin N)).real {σ | ε ≤ ‖W N σ‖}) atTop (𝓝 0) := by
    intro ε hε
    have hα_lb : ∃ c₀ > 0, ∀ᶠ N : ℕ in atTop,
        c₀ * t N ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) ≤ ε * σ₁ N := by
      refine ⟨ε / Real.sqrt (2 * C), by positivity, ?_⟩
      filter_upwards [ht_pos, hσ_bds] with N ⟨ht0, _, _, hN1⟩ ⟨hσ0, hσ_lb, _, _⟩
      have h1 : t N ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) / Real.sqrt (2 * C) ≤
          σ₁ N := by
        refine le_of_pow_le_pow_left₀ two_ne_zero hσ0.le ?_
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity),
          rpow_half_sub_sq ht0.le (by omega : 1 ≤ k),
          rpow_half_sub_sq (by positivity : (0 : ℝ) ≤ N) (by omega : 1 ≤ r)]
        exact hσ_lb
      calc ε / Real.sqrt (2 * C) * t N ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2)
          = ε * (t N ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) /
              Real.sqrt (2 * C)) := by ring
        _ ≤ ε * σ₁ N := mul_le_mul_of_nonneg_left h1 hε.le
    obtain ⟨ω, hω_top, hω_ev⟩ := approximation_tail_bound hr hrk hC H hmax m ht_lb ht_ub
      (fun N ↦ ε * σ₁ N) hα_lb (hσ_o.const_mul_left ε)
    have hneg : Tendsto (fun N : ℕ ↦ -ω N * (ε ^ 2 / (2 * C))) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp
        (hω_top.atTop_mul_const (by positivity : 0 < ε ^ 2 / (2 * C)))).congr fun N ↦ by
        dsimp only [Function.comp_apply]; ring
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
      (Real.tendsto_exp_atBot.comp hneg)
    filter_upwards [hω_ev, ht_pos, hσ_bds, tendsto_atTop.mp hω_top 0] with
      N hbd ⟨ht0, _, _, hN1⟩ ⟨hσ0, hσ_lb, _, _⟩ hω0
    have hσ_ne : σ₁ N ≠ 0 := hσ0.ne'
    have hsub : {σ | ε ≤ ‖W N σ‖} ⊆ {σ | ε * σ₁ N ≤
        |(H N).uniformDev (m N) (orderingPrefix σ (m N) : Set (Fin N)) -
          (H N).degreeProcess (m N) σ|} := fun σ hσ ↦ by
      dsimp only [Set.mem_ofPred_eq, Real.norm_eq_abs, W] at hσ
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hσ_ne), abs_div, abs_of_pos hσ0,
        le_div_iff₀ hσ0] at hσ
      exact hσ
    refine (measureReal_mono hsub).trans (hbd.trans (Real.exp_le_exp.mpr ?_))
    have hden_pos : 0 < t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by positivity
    dsimp only
    rw [neg_mul, neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ hden_pos]
    calc ω N * (ε ^ 2 / (2 * C)) * (t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1))
        = ω N * ε ^ 2 * (t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) / (2 * C)) := by ring
      _ ≤ ω N * ε ^ 2 * σ₁ N ^ 2 :=
          mul_le_mul_of_nonneg_left hσ_lb (mul_nonneg hω0 (sq_nonneg _))
      _ = ω N * (ε * σ₁ N) ^ 2 := by ring
  have hadd := hsum_clt.add_of_tendstoInMeasure_zero (fun _ ↦ Measurable.of_discrete.aemeasurable)
    hW_prob
  refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, aemeasurable_id, hadd.tendsto.congr' ?_⟩
  filter_upwards [hσ_bds] with N ⟨hσ0, _, _, _⟩
  have hσ_ne : σ₁ N ≠ 0 := hσ0.ne'
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.coe_mk]
  congr 1; ext σ
  have hsum_eq : ∑ j ∈ Finset.range (m N), ξ N j σ = (H N).degreeProcess (m N) σ / σ₁ N := by
    dsimp only [ξ]
    simp_rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hσ_ne)]
    rw [← Finset.sum_div, Finset.sum_range_sub (fun j ↦ degreeMartingale (H N) (m N) j σ),
      degreeMartingale_self, degreeMartingale_zero, sub_zero]
  dsimp only [W]
  rw [hsum_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hσ_ne)]
  change (H N).degreeProcess (m N) σ / σ₁ N +
      ((H N).uniformDev (m N) ↑(orderingPrefix σ (m N)) - (H N).degreeProcess (m N) σ) / σ₁ N =
    (H N).uniformDev (m N) ↑(orderingPrefix σ (m N)) / σ₁ N
  field_simp [hσ_ne]; ring

/-- **Theorem 1.5 (`\label{thm:clt}`, `irreg.tex:532–539`)**: central limit theorem for the
normalized uniform-subset deviation `D^{H_N}(B_m)` under `uniformSubsetMeasure`, indexed over
`{N : ℕ // m N ≤ N}` along `Filter.comap Subtype.val atTop`. -/
theorem uniformDev_clt {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ)
    (ht_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2) :
    let _ : ∀ N : {N : ℕ // m N ≤ N},
        IsProbabilityMeasure (uniformSubsetMeasure (Fin N.1) (m N.1)) :=
      fun N ↦ isProbabilityMeasure_uniformSubsetMeasure (by simpa only [Fintype.card_fin] using N.2)
    TendstoInDistribution
      (fun (N : {N : ℕ // m N ≤ N}) (B : Set (Fin N.1)) ↦
        (H N.1).uniformDev (m N.1) B /
          (Real.sqrt (1 - (m N.1 : ℝ) / N.1) * ((m N.1 : ℝ) / N.1) ^ ((k : ℝ) - 1 / 2) *
            Real.sqrt (H N.1).degreeVariance * Real.sqrt N.1))
      (Filter.comap Subtype.val atTop) (id : ℝ → ℝ)
      (fun N ↦ uniformSubsetMeasure (Fin N.1) (m N.1)) (gaussianReal 0 1) := by
  intro _
  let _ : ∀ N : {N : ℕ // m N ≤ N}, MeasurableSingletonClass (Set (Fin N.1)) :=
    fun _ ↦ measurableSingletonClass_set_um
  have hord := uniformDev_clt_ordering hr hrk hC H hmax hvar m ht_lb ht_ub
  refine ⟨fun N ↦ Measurable.aemeasurable (fun _ _ ↦ (Set.toFinite _).measurableSet),
    aemeasurable_id, ?_⟩
  have hcomp := hord.tendsto.comp
    (Filter.tendsto_comap : Tendsto (Subtype.val : {N : ℕ // m N ≤ N} → ℕ)
      (Filter.comap Subtype.val atTop) atTop)
  refine hcomp.congr fun N ↦ ProbabilityMeasure.toMeasure_injective ?_
  simp only [ProbabilityMeasure.coe_mk]
  have hmeas : Measurable (fun B : Set (Fin N.1) ↦ (H N.1).uniformDev (m N.1) B /
      (Real.sqrt (1 - (m N.1 : ℝ) / N.1) * ((m N.1 : ℝ) / N.1) ^ ((k : ℝ) - 1 / 2) *
        Real.sqrt (H N.1).degreeVariance * Real.sqrt N.1)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [← map_orderingPrefix_uniformOrderingMeasure (by simpa only [Fintype.card_fin] using N.2),
    Measure.map_map hmeas Measurable.of_discrete]
  rfl

/-- **`ℕ`-indexed form of Theorem 1.5 (`\label{thm:clt}`)**: when `m N ≤ N` holds for all `N`,
`D^{H_N}(B_m) / σ₁` converges in distribution along `atTop : Filter ℕ`. -/
theorem uniformDev_clt_nat {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ) (hm_le : ∀ N : ℕ, m N ≤ N)
    (ht_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2) :
    let _ : ∀ N : ℕ, IsProbabilityMeasure (uniformSubsetMeasure (Fin N) (m N)) :=
      fun N ↦ isProbabilityMeasure_uniformSubsetMeasure (by simp [hm_le N])
    TendstoInDistribution
      (fun (N : ℕ) (B : Set (Fin N)) ↦
        (H N).uniformDev (m N) B /
          (Real.sqrt (1 - (m N : ℝ) / N) * ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) *
            Real.sqrt (H N).degreeVariance * Real.sqrt N))
      atTop (id : ℝ → ℝ) (fun N ↦ uniformSubsetMeasure (Fin N) (m N)) (gaussianReal 0 1) := by
  intro _
  have hsub := uniformDev_clt hr hrk hC H hmax hvar m ht_lb ht_ub
  refine ⟨fun N ↦ by
      let _ : MeasurableSingletonClass (Set (Fin N)) := measurableSingletonClass_set_um
      exact Measurable.aemeasurable (fun _ _ ↦ (Set.toFinite _).measurableSet),
    aemeasurable_id, ?_⟩
  have htend : Tendsto (fun N : ℕ ↦ (⟨N, hm_le N⟩ : {n : ℕ // m n ≤ n}))
      atTop (Filter.comap Subtype.val atTop) :=
    Filter.tendsto_comap_iff.mpr tendsto_id
  exact (hsub.tendsto.comp htend).congr fun N ↦ ProbabilityMeasure.toMeasure_injective rfl

end ThmCLT

/-! ### 4. Joint Non-Vacuity Witness for `thm:main` and `thm:clt` -/

section Witness

private noncomputable def halfCliqueGraph (N : ℕ) : WeightedUniformHypergraph 2 (Fin N) :=
  WeightedUniformHypergraph.ofUniform
    ⟨(Finset.univ.filter fun x : Fin N ↦ x.val < N / 2).powersetCard 2, fun _ he ↦
      (Finset.mem_powersetCard.mp he).2⟩

private lemma halfClique_filter_card (N : ℕ) :
    #(Finset.univ.filter fun y : Fin N ↦ y.val < N / 2) = N / 2 :=
  (Finset.card_bij
    (fun (j : Fin (N / 2)) _ ↦ (⟨j.val, j.isLt.trans_le (Nat.div_le_self N 2)⟩ : Fin N))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h))
    (fun y hy ↦ ⟨⟨y.val, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm.trans
    (by simp)

private lemma halfCliqueGraph_maxSetDegree (N : ℕ) :
    (halfCliqueGraph N).maxSetDegree 2 ≤ 1 := by
  refine ((halfCliqueGraph N).maxSetDegree_le_iff zero_le_one).mpr fun R hR ↦ ?_
  rw [(halfCliqueGraph N).setDegree_eq_weight_of_card_eq hR, halfCliqueGraph]
  classical
  rw [WeightedUniformHypergraph.ofUniform_weight_eq_ite]
  split_ifs <;> norm_num

private lemma halfCliqueGraph_degree_of_lt {N : ℕ} {x : Fin N} (hx : x.val < N / 2) :
    (halfCliqueGraph N).degree x = ((N / 2 : ℕ) : ℝ) - 1 := by
  let A : Finset (Fin N) := Finset.univ.filter fun y : Fin N ↦ y.val < N / 2
  have hxA : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  rw [WeightedUniformHypergraph.degree_def, halfCliqueGraph,
    WeightedUniformHypergraph.ofUniform_setDegree]
  have hbij : (A.erase x).card = ((A.powersetCard 2).filter ({x} ⊆ ·)).card := by
    refine Finset.card_bij (fun y _ ↦ {x, y}) (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ hEq ↦ ?_)
      (fun e he ↦ ?_)
    · have hy' := Finset.mem_erase.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hxA, Finset.singleton_subset_iff.mpr hy'.2⟩,
          Finset.card_pair hy'.1.symm⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x _)⟩
    · have hne₁ : y₁ ≠ x := (Finset.mem_erase.mp hy₁).1
      have hne₂ : y₂ ≠ x := (Finset.mem_erase.mp hy₂).1
      have hm : y₁ ∈ ({x, y₂} : Finset (Fin N)) := hEq ▸ Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hm with h | h
      · exact absurd h hne₁
      · exact Finset.mem_singleton.mp h
    · have he' := Finset.mem_filter.mp he
      have hc := (Finset.mem_powersetCard.mp he'.1).2
      have hxs : x ∈ e := he'.2 (Finset.mem_singleton_self x)
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hxs, hc])
      have hy_er : y ∈ e.erase x := hy ▸ Finset.mem_singleton_self y
      refine ⟨y, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy_er).1,
        (Finset.mem_powersetCard.mp he'.1).1 (Finset.mem_erase.mp hy_er).2⟩, ?_⟩
      rw [← Finset.insert_erase hxs, hy]
  change ((#((A.powersetCard 2).filter ({x} ⊆ ·)) : ℕ) : ℝ) = _
  rw [← hbij, Finset.card_erase_of_mem hxA, halfClique_filter_card]
  rcases Nat.eq_zero_or_pos (N / 2) with h0 | hp
  · omega
  · rw [Nat.cast_sub hp, Nat.cast_one]

private lemma halfCliqueGraph_degree_of_ge {N : ℕ} {x : Fin N} (hx : N / 2 ≤ x.val) :
    (halfCliqueGraph N).degree x = 0 := by
  rw [WeightedUniformHypergraph.degree_def, halfCliqueGraph,
    WeightedUniformHypergraph.ofUniform_setDegree]
  have hemp : ((Finset.univ.filter fun y : Fin N ↦ y.val < N / 2).powersetCard 2).filter
      ({x} ⊆ ·) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro e he hxe
    have hlt := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp he).1
      (hxe (Finset.mem_singleton_self x)))).2
    omega
  rw [hemp, Finset.card_empty, Nat.cast_zero]

private lemma halfCliqueGraph_degreeVariance_ge {N : ℕ} (hN : 6 ≤ N) :
    (N : ℝ) ^ (2 * 2 - 2) / 96 ≤ (halfCliqueGraph N).degreeVariance := by
  let A : Finset (Fin N) := Finset.univ.filter fun x : Fin N ↦ x.val < N / 2
  let B : Finset (Fin N) := Finset.univ.filter fun x : Fin N ↦ N / 2 ≤ x.val
  have hA_card : #A = N / 2 := halfClique_filter_card N
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hA hB ↦ by
    have h1 := (Finset.mem_filter.mp hA).2
    have h2 := (Finset.mem_filter.mp hB).2
    omega
  have hunion : A ∪ B = Finset.univ := by
    ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact lt_or_ge x.val (N / 2)
  have hB_card : #B = N - N / 2 := by
    have h := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, hA_card, Finset.card_univ, Fintype.card_fin] at h
    omega
  have hsum : ∑ x : Fin N, ((halfCliqueGraph N).degree x - (halfCliqueGraph N).avgDegree) ^ 2 =
      ((N / 2 : ℕ) : ℝ) * (((N / 2 : ℕ) : ℝ) - 1 - (halfCliqueGraph N).avgDegree) ^ 2 +
        ((N - N / 2 : ℕ) : ℝ) * ((halfCliqueGraph N).avgDegree) ^ 2 := by
    have hsumA : ∑ x ∈ A, ((halfCliqueGraph N).degree x - (halfCliqueGraph N).avgDegree) ^ 2 =
        ((N / 2 : ℕ) : ℝ) * (((N / 2 : ℕ) : ℝ) - 1 - (halfCliqueGraph N).avgDegree) ^ 2 := by
      rw [Finset.sum_congr rfl (fun x hx ↦ by
        rw [halfCliqueGraph_degree_of_lt (Finset.mem_filter.mp hx).2]),
        Finset.sum_const, hA_card, nsmul_eq_mul]
    have hsumB : ∑ x ∈ B, ((halfCliqueGraph N).degree x - (halfCliqueGraph N).avgDegree) ^ 2 =
        ((N - N / 2 : ℕ) : ℝ) * ((halfCliqueGraph N).avgDegree) ^ 2 := by
      rw [Finset.sum_congr rfl (fun x hx ↦ by
        rw [halfCliqueGraph_degree_of_ge (Finset.mem_filter.mp hx).2, zero_sub, neg_sq]),
        Finset.sum_const, hB_card, nsmul_eq_mul]
    rw [← hunion, Finset.sum_union hdisj, hsumA, hsumB]
  have hAB_le : ((N / 2 : ℕ) : ℝ) ≤ ((N - N / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N / 2 ≤ N - N / 2)
  have hsq_half : (((N / 2 : ℕ) : ℝ) - 1) ^ 2 / 2 ≤
      (((N / 2 : ℕ) : ℝ) - 1 - (halfCliqueGraph N).avgDegree) ^ 2 +
        ((halfCliqueGraph N).avgDegree) ^ 2 := by
    nlinarith [sq_nonneg ((((N / 2 : ℕ) : ℝ) - 1) - 2 * (halfCliqueGraph N).avgDegree)]
  have hsum_lb : ((N / 2 : ℕ) : ℝ) * ((((N / 2 : ℕ) : ℝ) - 1) ^ 2 / 2) ≤
      ∑ x : Fin N, ((halfCliqueGraph N).degree x - (halfCliqueGraph N).avgDegree) ^ 2 := by
    rw [hsum]
    have h1 := mul_le_mul_of_nonneg_left hsq_half (Nat.cast_nonneg (N / 2))
    rw [mul_add] at h1; exact h1.trans (by gcongr)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hh_lb : (N : ℝ) / 3 ≤ ((N / 2 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : N ≤ (N / 2) * 3)
  have hh1_lb : (N : ℝ) / 4 ≤ ((N / 2 : ℕ) : ℝ) - 1 := by
    rw [div_le_iff₀ (by norm_num), sub_mul, one_mul, le_sub_iff_add_le]
    exact_mod_cast (by omega : N + 4 ≤ (N / 2) * 4)
  rw [(halfCliqueGraph N).degreeVariance_def, Fintype.card_fin, le_div_iff₀ hN_pos]
  calc (N : ℝ) ^ (2 * 2 - 2) / 96 * N = (N : ℝ) / 3 * (((N : ℝ) / 4) ^ 2 / 2) := by ring
    _ ≤ ((N / 2 : ℕ) : ℝ) * ((((N / 2 : ℕ) : ℝ) - 1) ^ 2 / 2) := by gcongr
    _ ≤ _ := hsum_lb

private lemma rpow_quarter_eventually (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, c ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
  simpa only [Function.comp_apply] using
    tendsto_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop) c

/-- **Joint non-vacuity witness**: the irregular $2$-uniform half-clique sequence
`halfCliqueGraph` on `Fin N` with `m N = N / 3`, `a N = N ^ (7 / 4 : ℝ)`, `k = r = 2`, and
`C = 96` simultaneously satisfies all hypotheses and conclusions of `uniformDev_tail`,
`uniformDev_clt`, and `uniformDev_clt_nat`. -/
theorem uniformDev_tail_nonvacuous_witness :
    ∃ (H : ∀ N : ℕ, WeightedUniformHypergraph 2 (Fin N)) (m : ℕ → ℕ) (hm_le : ∀ N : ℕ, m N ≤ N)
      (a : ℕ → ℝ),
      (∀ N ≥ 6, 0 < (H N).degreeVariance) ∧
      (∀ᶠ N : ℕ in atTop, (H N).maxSetDegree 2 ≤ (96 : ℝ)) ∧
      (∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * 2 - 2) / (96 : ℝ) ≤ (H N).degreeVariance) ∧
      ((fun N : ℕ ↦ (Real.log N / N) ^ (((2 : ℝ) - 1) / ((2 : ℝ) - 1))) =o[atTop]
        fun N ↦ (m N : ℝ) / N) ∧
      (∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2) ∧
      (∀ᶠ N : ℕ in atTop, 0 < a N) ∧
      ((fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((2 : ℝ) - 1 / 2) * (N : ℝ) ^ ((2 : ℝ) - 1 / 2) *
        Real.sqrt (Real.log N)) =o[atTop] a) ∧
      (a =o[atTop] fun N : ℕ ↦
        ((m N : ℝ) / N) ^ ((2 : ℝ) - 1 / 2 + ((2 : ℝ) - 1) / (2 * ((2 : ℝ) - 1))) *
          (N : ℝ) ^ 2) ∧
      (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
        ∀ᶠ N : ℕ in atTop,
          (uniformSubsetMeasure (Fin N) (m N)).real
            {B : Set (Fin N) | a N ≤ (H N).uniformDev (m N) B} =
            Real.exp (-(1 + o N) * (a N) ^ 2 / (2 * (1 - (m N : ℝ) / N) *
              ((m N : ℝ) / N) ^ (2 * 2 - 1) * (H N).degreeVariance * N))) ∧
      (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
        ∀ᶠ N : ℕ in atTop,
          (uniformSubsetMeasure (Fin N) (m N)).real
            {B : Set (Fin N) | (H N).uniformDev (m N) B ≤ -a N} =
            Real.exp (-(1 + o N) * (a N) ^ 2 / (2 * (1 - (m N : ℝ) / N) *
              ((m N : ℝ) / N) ^ (2 * 2 - 1) * (H N).degreeVariance * N))) ∧
      (let _ : ∀ N : ℕ, IsProbabilityMeasure (uniformSubsetMeasure (Fin N) (m N)) :=
        fun N ↦ isProbabilityMeasure_uniformSubsetMeasure
          (by simpa only [Fintype.card_fin] using hm_le N);
      TendstoInDistribution
        (fun (N : ℕ) (B : Set (Fin N)) ↦
          (H N).uniformDev (m N) B /
            (Real.sqrt (1 - (m N : ℝ) / N) * ((m N : ℝ) / N) ^ ((2 : ℝ) - 1 / 2) *
              Real.sqrt (H N).degreeVariance * Real.sqrt N))
        atTop (id : ℝ → ℝ) (fun N ↦ uniformSubsetMeasure (Fin N) (m N)) (gaussianReal 0 1)) := by
  let H := halfCliqueGraph
  let m : ℕ → ℕ := fun N ↦ N / 3
  let a : ℕ → ℝ := fun N ↦ (N : ℝ) ^ (7 / 4 : ℝ)
  have hvar_pos : ∀ N ≥ 6, 0 < (H N).degreeVariance := fun N hN ↦
    lt_of_lt_of_le (by positivity) (halfCliqueGraph_degreeVariance_ge hN)
  have hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree 2 ≤ (96 : ℝ) :=
    Eventually.of_forall fun N ↦ (halfCliqueGraph_maxSetDegree N).trans (by norm_num)
  have hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * 2 - 2) / (96 : ℝ) ≤ (H N).degreeVariance :=
    (eventually_ge_atTop 6).mono fun N hN ↦ halfCliqueGraph_degreeVariance_ge hN
  have ht_lb_16 : ∀ N : ℕ, 3 ≤ N → (1 / 6 : ℝ) ≤ (m N : ℝ) / N := fun N hN ↦ by
    rw [le_div_iff₀ (by positivity), one_div_mul_eq_div, div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : N ≤ (N / 3) * 6)
  have ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2 :=
    Eventually.of_forall fun N ↦ by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp [m]
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < N), one_div_mul_eq_div,
          le_div_iff₀ (by norm_num)]
        exact_mod_cast (by omega : (N / 3) * 2 ≤ N)
  have hrpow_log : ∀ (p : ℝ), 0 < p → ∀ (N : ℕ), 1 ≤ N →
      Real.log (N : ℝ) ≤ (1 / p) * (N : ℝ) ^ p := fun p hp N _ ↦ by
    have h1 : Real.log ((N : ℝ) ^ p) ≤ (N : ℝ) ^ p :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity) p)).trans (by linarith)
    rw [Real.log_rpow (by positivity)] at h1
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀' hp]; exact h1
  have ht_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((2 : ℝ) - 1) / ((2 : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N := by
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    filter_upwards [eventually_ge_atTop 3,
      tendsto_atTop.mp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        (12 / δ)] with N hN3 hsqrt
    dsimp only [Function.comp_apply] at hsqrt
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hlog_sqrt : Real.log (N : ℝ) ≤ 2 * Real.sqrt N := by
      simpa [Real.sqrt_eq_rpow] using hrpow_log (1 / 2) (by norm_num) N (by omega)
    rw [show (((2 : ℝ) - 1) / ((2 : ℝ) - 1)) = 1 by norm_num, Real.rpow_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlog_nn hN_pos.le),
      abs_of_nonneg (by positivity)]
    calc Real.log (N : ℝ) / N ≤ (2 * Real.sqrt N) / N :=
          div_le_div_of_nonneg_right hlog_sqrt hN_pos.le
      _ = 2 / Real.sqrt N := by
          rw [div_eq_div_iff hN_pos.ne' (Real.sqrt_ne_zero'.mpr hN_pos)]
          calc 2 * Real.sqrt N * Real.sqrt N = 2 * (Real.sqrt N * Real.sqrt N) := by ring
            _ = 2 * N := by rw [Real.mul_self_sqrt hN_pos.le]
      _ ≤ 2 / (12 / δ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt
      _ = δ * (1 / 6) := by field_simp [hδ.ne']; ring
      _ ≤ δ * ((m N : ℝ) / N) := mul_le_mul_of_nonneg_left (ht_lb_16 N hN3) hδ.le
  have ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N :=
    (eventually_ge_atTop 1).mono fun N _ ↦ Real.rpow_pos_of_pos (by positivity) _
  have ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((2 : ℝ) - 1 / 2) * (N : ℝ) ^ ((2 : ℝ) - 1 / 2) *
      Real.sqrt (Real.log N)) =o[atTop] a := by
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    filter_upwards [eventually_ge_atTop 3, ht_ub, rpow_quarter_eventually (4 / δ ^ 2)] with
      N hN3 ht12 hN14_ge
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hlog_le : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      simpa using hrpow_log (1 / 4) (by norm_num) N (by omega)
    have hsqrt_le : Real.sqrt (Real.log N) ≤ δ * (N : ℝ) ^ (1 / 4 : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      calc Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := hlog_le
        _ = (δ ^ 2 * (4 / δ ^ 2)) * (N : ℝ) ^ (1 / 4 : ℝ) := by field_simp [hδ.ne']
        _ ≤ (δ ^ 2 * (N : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) := by gcongr
        _ = (δ * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by ring
    have ht_le1 : ((m N : ℝ) / N) ^ ((2 : ℝ) - 1 / 2) ≤ 1 :=
      Real.rpow_le_one (by positivity) (ht12.trans (by norm_num)) (by norm_num)
    have hpow_eq : (N : ℝ) ^ ((2 : ℝ) - 1 / 2) * (N : ℝ) ^ (1 / 4 : ℝ) = a N := by
      dsimp only [a]; rw [← Real.rpow_add hN_pos, show (2 : ℝ) - 1 / 2 + 1 / 4 = 7 / 4 by norm_num]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
      abs_of_nonneg (by dsimp only [a]; positivity)]
    calc ((m N : ℝ) / N) ^ ((2 : ℝ) - 1 / 2) * (N : ℝ) ^ ((2 : ℝ) - 1 / 2) *
          Real.sqrt (Real.log N)
        ≤ 1 * (N : ℝ) ^ ((2 : ℝ) - 1 / 2) * (δ * (N : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
      _ = δ * ((N : ℝ) ^ ((2 : ℝ) - 1 / 2) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = δ * a N := by rw [hpow_eq]
  have ha_ub : a =o[atTop] fun N : ℕ ↦
      ((m N : ℝ) / N) ^ ((2 : ℝ) - 1 / 2 + ((2 : ℝ) - 1) / (2 * ((2 : ℝ) - 1))) *
        (N : ℝ) ^ 2 := by
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    filter_upwards [eventually_ge_atTop 3, rpow_quarter_eventually (36 / δ)] with N hN3 hN14_ge
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    rw [show (2 : ℝ) - 1 / 2 + ((2 : ℝ) - 1) / (2 * ((2 : ℝ) - 1)) = 2 by norm_num, Real.rpow_two,
      Real.norm_eq_abs, abs_of_nonneg (by dsimp only [a]; positivity),
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h136 : (1 / 36 : ℝ) ≤ ((m N : ℝ) / N) ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num) (ht_lb_16 N hN3) 2; linarith
    have ha_eq : (N : ℝ) ^ 2 = a N * (N : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp only [a]
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos,
        show (7 / 4 : ℝ) + 1 / 4 = ((2 : ℕ) : ℝ) by norm_num]
    calc a N ≤ a N * ((δ / 36) * (N : ℝ) ^ (1 / 4 : ℝ)) := by
          refine le_mul_of_one_le_right (by dsimp only [a]; positivity) ?_
          rw [← div_le_iff₀' (by positivity : 0 < δ / 36)]
          simpa only [one_div, inv_div, div_div, mul_comm] using hN14_ge
      _ = δ * (1 / 36) * (a N * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ ≤ δ * ((m N : ℝ) / N) ^ 2 * (N : ℝ) ^ 2 := by rw [← ha_eq]; gcongr
      _ = δ * (((m N : ℝ) / N) ^ 2 * (N : ℝ) ^ 2) := by ring
  obtain ⟨ht_u, ht_l⟩ := uniformDev_tail (k := 2) (r := 2) le_rfl le_rfl (C := 96)
    (by norm_num) H hmax hvar m ht_lb ht_ub a ha_pos ha_lb ha_ub
  have hclt := uniformDev_clt_nat (k := 2) (r := 2) le_rfl le_rfl (C := 96)
    (by norm_num) H hmax hvar m (fun N ↦ Nat.div_le_self N 3) ht_lb ht_ub
  exact ⟨H, m, fun N ↦ Nat.div_le_self N 3, a, hvar_pos, hmax, hvar, ht_lb, ht_ub, ha_pos,
    ha_lb, ha_ub, ht_u, ht_l, hclt⟩

end Witness

end Papers.arxiv_2012_09280
