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

public import Papers.arxiv_2012_09280.ArithmeticHypergraphs
public import Papers.arxiv_2012_09280.BinomialDeviations
public import Papers.arxiv_2012_09280.SidonHypergraph
public import Papers.arxiv_2012_09280.UniformMain

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications to Arithmetic Progressions and Sidon Equations (`cor:3APnonreg`, `sec:appl`)

Formalization of Corollary 1.3 (`\label{cor:3APnonreg}`, `\label{eq:3APnonregp}`) and Section 9
(`\label{sec:appl}`) of Griffiths–Koch–Secco (`arXiv:2012.09280`) under standard Lean axioms:

1. **Increasing $k$-term arithmetic progressions (`sec:kap`)**:
   - Uniform model (`thm:kAPnonregm`): `apHypergraph_uniformDev_tail`,
     `apHypergraph_uniformDev_tail_upper`, `apHypergraph_uniformDev_tail_lower`, together with the
     regularity boundary `apHypergraph_two_uniformDev_eq_zero` showing why $k \ge 3$ is sharp.
   - Binomial model (`thm:kAPnonregp`): `apHypergraph_bernoulliDev_tail`,
     `apHypergraph_bernoulliDev_tail_upper`, `apHypergraph_bernoulliDev_tail_lower`.
   - $3$-AP specialization (`cor:3APnonreg`, `eq:3APnonregp`): `threeAP_bernoulliDev_tail`,
     `threeAP_bernoulliDev_tail_upper`, `threeAP_bernoulliDev_tail_lower`.
2. **Sidon equation $x + y = z + w$ (`sec:sidon`)**:
   - Uniform model (`thm:sidon_m`): `sidonHypergraph_uniformDev_tail`,
     `sidonHypergraph_uniformDev_tail_upper`, `sidonHypergraph_uniformDev_tail_lower`.
   - Binomial model (`thm:sidon_p`): `sidonHypergraph_bernoulliDev_tail`,
     `sidonHypergraph_bernoulliDev_tail_upper`, `sidonHypergraph_bernoulliDev_tail_lower`.
3. **Joint non-vacuity witness**: `applications_nonvacuous_witness` instantiating all five
   headline application theorems on explicit sequences.

## Main declarations

- `Papers.«arxiv-2012.09280».apHypergraph_two_uniformDev_eq_zero`
- `Papers.«arxiv-2012.09280».apHypergraph_uniformDev_tail`
- `Papers.«arxiv-2012.09280».apHypergraph_uniformDev_tail_upper`
- `Papers.«arxiv-2012.09280».apHypergraph_uniformDev_tail_lower`
- `Papers.«arxiv-2012.09280».apHypergraph_bernoulliDev_tail`
- `Papers.«arxiv-2012.09280».apHypergraph_bernoulliDev_tail_upper`
- `Papers.«arxiv-2012.09280».apHypergraph_bernoulliDev_tail_lower`
- `Papers.«arxiv-2012.09280».threeAP_bernoulliDev_tail`
- `Papers.«arxiv-2012.09280».threeAP_bernoulliDev_tail_upper`
- `Papers.«arxiv-2012.09280».threeAP_bernoulliDev_tail_lower`
- `Papers.«arxiv-2012.09280».sidonHypergraph_uniformDev_tail`
- `Papers.«arxiv-2012.09280».sidonHypergraph_uniformDev_tail_upper`
- `Papers.«arxiv-2012.09280».sidonHypergraph_uniformDev_tail_lower`
- `Papers.«arxiv-2012.09280».sidonHypergraph_bernoulliDev_tail`
- `Papers.«arxiv-2012.09280».sidonHypergraph_bernoulliDev_tail_upper`
- `Papers.«arxiv-2012.09280».sidonHypergraph_bernoulliDev_tail_lower`
- `Papers.«arxiv-2012.09280».applications_nonvacuous_witness`

## Source correspondence

`irreg.tex`:
- Sec. 1 (`\label{cor:3APnonreg}`, `\label{eq:3APnonregp}`, lines 513–522):
  `threeAP_bernoulliDev_tail`, `threeAP_bernoulliDev_tail_upper`,
  `threeAP_bernoulliDev_tail_lower`.
- Sec. 9.1 (`\label{thm:kAPnonregm}`, lines 1362–1372): `apHypergraph_uniformDev_tail`,
  `apHypergraph_uniformDev_tail_upper`, `apHypergraph_uniformDev_tail_lower`.
- Sec. 9.1 (`\label{thm:kAPnonregp}`, lines 1384–1393): `apHypergraph_bernoulliDev_tail`,
  `apHypergraph_bernoulliDev_tail_upper`, `apHypergraph_bernoulliDev_tail_lower`.
- Sec. 9.2 (`\label{thm:sidon_m}`, lines 1451–1460): `sidonHypergraph_uniformDev_tail`,
  `sidonHypergraph_uniformDev_tail_upper`, `sidonHypergraph_uniformDev_tail_lower`.
- Sec. 9.2 (`\label{thm:sidon_p}`, lines 1465–1474): `sidonHypergraph_bernoulliDev_tail`,
  `sidonHypergraph_bernoulliDev_tail_upper`, `sidonHypergraph_bernoulliDev_tail_lower`.
-/

public section

namespace Papers.arxiv_2012_09280

open Filter MeasureTheory ProbabilityTheory TauCeti Asymptotics
open scoped ENNReal Finset NNReal Topology

/-! ### 1. Asymptotic and Rate-Rewriting Helpers -/

section Helpers

private lemma ht_lb_of_a_bounds {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) (m : ℕ → ℕ)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) *
      Real.sqrt (Real.log N)) =o[atTop] a)
    (ha_ub : a =o[atTop] fun N : ℕ ↦
      ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) *
        (N : ℝ) ^ r) :
    (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N := by
  have hk2 : 2 ≤ k := hr.trans hrk
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  set p : ℝ := ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))
  set q : ℝ := 2 * ((r : ℝ) - 1) / ((k : ℝ) - 1)
  have hp_pos : 0 < p := by positivity
  have hq_pos : 0 < q := by positivity
  have hpq : p * q = 1 := by dsimp only [p, q]; field_simp [hr1.ne', hk1.ne']
  have hhalf_q : (1 / 2 : ℝ) * q = ((r : ℝ) - 1) / ((k : ℝ) - 1) := by
    dsimp only [q]; field_simp [hk1.ne']
  have ht_pos : ∀ᶠ N : ℕ in atTop, 0 < (m N : ℝ) / N := by
    filter_upwards [ha_pos, Asymptotics.isLittleO_iff.mp ha_ub one_pos] with N ha0 hub
    have ht_nn : 0 ≤ (m N : ℝ) / N := by positivity
    refine lt_of_le_of_ne ht_nn fun h0 ↦ ?_
    have hα_pos : 0 < (k : ℝ) - 1 / 2 + p := by linarith
    rw [← h0, Real.zero_rpow hα_pos.ne', zero_mul, norm_zero, mul_zero,
      Real.norm_eq_abs, abs_of_pos ha0] at hub
    linarith
  have htrans := ha_lb.trans ha_ub
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hδ_pos : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  have hlog_pos : ∀ᶠ N : ℕ in atTop, 0 < Real.log (N : ℝ) :=
    (eventually_ge_atTop 2).mono fun N hN ↦ Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  filter_upwards [Asymptotics.isLittleO_iff.mp htrans hδ_pos, ht_pos, hlog_pos,
    eventually_ge_atTop 1] with N hN ht0 hlog0 hN1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlN_pos : 0 < Real.log (N : ℝ) / N := div_pos hlog0 hN_pos
  have hL_nn : 0 ≤ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) *
      Real.sqrt (Real.log N) := by positivity
  have hR_nn : 0 ≤ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2 + p) * (N : ℝ) ^ r := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hL_nn, Real.norm_eq_abs, abs_of_nonneg hR_nn] at hN
  have hsplit_t : ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2 + p) =
      ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * ((m N : ℝ) / N) ^ p := Real.rpow_add ht0 _ _
  have hsplit_N : (N : ℝ) ^ r = (N : ℝ) ^ ((r : ℝ) - 1 / 2) * (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hN_pos]; congr 1; ring
  have hfac_pos : 0 < ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) := by
    positivity
  rw [hsplit_t, hsplit_N, show ε ^ p * (((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) *
      ((m N : ℝ) / N) ^ p * ((N : ℝ) ^ ((r : ℝ) - 1 / 2) * (N : ℝ) ^ (1 / 2 : ℝ))) =
      (((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2)) *
        (ε ^ p * ((m N : ℝ) / N) ^ p * (N : ℝ) ^ (1 / 2 : ℝ)) by ring] at hN
  have hcancel : Real.sqrt (Real.log N) ≤
      ε ^ p * ((m N : ℝ) / N) ^ p * (N : ℝ) ^ (1 / 2 : ℝ) :=
    le_of_mul_le_mul_left hN hfac_pos
  have hdiv : (Real.log (N : ℝ) / N) ^ (1 / 2 : ℝ) ≤ (ε * ((m N : ℝ) / N)) ^ p := by
    rw [Real.div_rpow hlog0.le hN_pos.le, ← Real.sqrt_eq_rpow (Real.log N),
      Real.mul_rpow hε.le ht0.le]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)).mpr hcancel
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hlN_pos.le _) hdiv hq_pos.le
  rw [← Real.rpow_mul hlN_pos.le, hhalf_q, ← Real.rpow_mul (by positivity), hpq,
    Real.rpow_one] at hpow
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlN_pos.le _),
    Real.norm_eq_abs, abs_of_pos ht0]
  exact hpow

private lemma tendsto_err_of_mul_factor {o r : ℕ → ℝ} {c : ℝ}
    (ho : Tendsto o atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 c)) :
    Tendsto (fun N ↦ (1 + o N) * r N - c) atTop (𝓝 0) := by
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).add ho).mul hr).sub_const c
  simpa using h

private lemma gammaAP_pos {k : ℕ} (hk : 3 ≤ k) : 0 < gammaAP k := by
  have hk2 : 2 ≤ k := by omega
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hrel := gammaAP_eq_of_thetaAP hk2
  have hsq : 0 < (1 / (2 * ((k : ℝ) - 1))) ^ 2 := by positivity
  have hlhs : 0 < ((k : ℝ) / (2 * ((k : ℝ) - 1))) ^ 2 + thetaAP k := by
    have := thetaAP_pos hk; positivity
  nlinarith

private lemma isLittleO_div_of_tendsto_one {f g w : ℕ → ℝ} (hfg : f =o[atTop] g)
    (hw : Tendsto w atTop (𝓝 1)) : f =o[atTop] fun N ↦ g N / w N := by
  rw [Asymptotics.isLittleO_iff] at hfg ⊢
  intro c hc
  filter_upwards [hfg (by positivity : 0 < c / 2),
    hw.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))] with
    N hN hwN
  rw [Real.norm_eq_abs (g N / w N), abs_div, abs_of_pos (by linarith [hwN.1] : 0 < w N)]
  have h1 : |g N| / 2 ≤ |g N| / w N :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by linarith [hwN.1]) hwN.2
  calc ‖f N‖ ≤ c / 2 * ‖g N‖ := hN
    _ = c * (|g N| / 2) := by rw [Real.norm_eq_abs]; ring
    _ ≤ c * (|g N| / w N) := mul_le_mul_of_nonneg_left h1 hc.le

private lemma isLittleO_div_left_of_tendsto_one {f g w : ℕ → ℝ} (hfg : f =o[atTop] g)
    (hw : Tendsto w atTop (𝓝 1)) : (fun N ↦ f N / w N) =o[atTop] g := by
  rw [Asymptotics.isLittleO_iff] at hfg ⊢
  intro c hc
  filter_upwards [hfg (by positivity : 0 < c / 2),
    hw.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with N hN hwN
  rw [Real.norm_eq_abs (f N / w N), abs_div, abs_of_pos (by linarith : 0 < w N)]
  calc |f N| / w N ≤ |f N| / (1 / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hwN
    _ = 2 * ‖f N‖ := by rw [Real.norm_eq_abs]; ring
    _ ≤ 2 * (c / 2 * ‖g N‖) := mul_le_mul_of_nonneg_left hN (by norm_num)
    _ = c * ‖g N‖ := by ring

end Helpers

/-! ### 2. Arithmetic Progressions: Uniform Model (`thm:kAPnonregm`) and $k = 2$ Regularity -/

section ArithmeticUniform

/-- For $k = 2$, the hypergraph $\mathcal{H}^2$ of increasing $2$-APs is the complete $2$-uniform
hypergraph, so its uniform subset deviation vanishes identically on every $m$-element subset. -/
theorem apHypergraph_two_uniformDev_eq_zero {N m : ℕ} (hm : m ≤ N) {B : Set (Fin N)}
    (hB : B.ncard = m) : (apHypergraph 2 N).uniformDev m B = 0 := by
  classical
  have hedges :
      (apUniformHypergraph 2 N).edges = (Finset.univ : Finset (Fin N)).powersetCard 2 := by
    ext e
    rw [mem_apUniformHypergraph_edges_iff (by norm_num), Finset.mem_powersetCard]
    constructor
    · rintro ⟨a, d, hd, hbd, he⟩
      refine ⟨Finset.subset_univ e, ?_⟩
      have hcard : e = {⟨a, by omega⟩, ⟨a + d, by omega⟩} := by
        ext x; rw [he x]
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨j, hj, hx⟩; have : j = 0 ∨ j = 1 := by omega
          rcases this with rfl | rfl <;> [left; right] <;> omega
        · rintro (h | h) <;> [exact ⟨0, by omega, by omega⟩; exact ⟨1, by omega, by omega⟩]
      rw [hcard, Finset.card_pair]
      intro hEq; have := Fin.ext_iff.mp hEq; dsimp at this; omega
    · rintro ⟨_, hcard⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      obtain ⟨x, y, hxy, hEq⟩ : ∃ x y : Fin N, x < y ∧ ({u, v} : Finset (Fin N)) = {x, y} := by
        rcases lt_or_gt_of_ne huv with h | h
        · exact ⟨u, v, h, rfl⟩
        · exact ⟨v, u, h, Finset.pair_comm u v⟩
      rw [hEq]
      have hlt : x.1 < y.1 := hxy
      refine ⟨x.1, y.1 - x.1, by omega, by have := y.isLt; omega, fun z ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      constructor
      · rintro (h | h) <;> [exact ⟨0, by omega, by omega⟩; exact ⟨1, by omega, by omega⟩]
      · rintro ⟨j, hj, hz⟩; have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl <;> [left; right] <;> omega
  let B₀ : Finset (Fin N) := B.toFinite.toFinset
  have hB₀_coe : (B₀ : Set (Fin N)) = B := by ext x; simp [B₀]
  have hB₀_card : #B₀ = m := by rw [← Set.ncard_coe_finset, hB₀_coe, hB]
  have hind : (apHypergraph 2 N).inducedCount B = (m.choose 2 : ℝ) := by
    rw [← hB₀_coe, WeightedUniformHypergraph.inducedCount_def, apHypergraph_def]
    have hterm : ∀ e : Finset (Fin N),
        ({T : Set (Fin N) | (e : Set (Fin N)) ⊆ T}).indicator
          (fun _ ↦ (WeightedUniformHypergraph.ofUniform (apUniformHypergraph 2 N)).weight e)
          (B₀ : Set (Fin N)) =
        if e ∈ B₀.powersetCard 2 then (1 : ℝ) else 0 := fun e ↦ by
      rw [WeightedUniformHypergraph.ofUniform_weight_eq_ite, hedges]
      by_cases hsub : e ⊆ B₀
      · have hcoe : (e : Set (Fin N)) ⊆ (B₀ : Set (Fin N)) := Finset.coe_subset.mpr hsub
        rw [Set.indicator_of_mem hcoe]
        by_cases h2 : #e = 2 <;> simp [Finset.mem_powersetCard, hsub, h2]
      · have hcoe : ¬ ((e : Set (Fin N)) ⊆ (B₀ : Set (Fin N))) := by
          simpa [Finset.coe_subset] using hsub
        rw [Set.indicator_of_notMem hcoe]
        simp [Finset.mem_powersetCard, hsub]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.card_powersetCard, hB₀_card]
  have hmean : (apHypergraph 2 N).uniformMean m = (m.choose 2 : ℝ) := by
    rw [(apHypergraph 2 N).uniformMean_eq (by simpa using hm), Fintype.card_fin,
      apHypergraph_def, WeightedUniformHypergraph.ofUniform_edgeWeightSum, hedges,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    by_cases hN2 : 2 ≤ N
    · have hNdf : (N.descFactorial 2 : ℝ) = 2 * (N.choose 2 : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N 2
      have hmdf : (m.descFactorial 2 : ℝ) = 2 * (m.choose 2 : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m 2
      have hNne : (N.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hN2).ne'
      rw [hNdf, hmdf]; field_simp [hNne]
    · have hm2 : m < 2 := by omega
      rw [Nat.choose_eq_zero_of_lt (by omega : N < 2), Nat.choose_eq_zero_of_lt hm2]; simp
  rw [WeightedUniformHypergraph.uniformDev_def, hind, hmean, sub_self]

private lemma apHypergraph_uniform_params {k : ℕ} (hk : 3 ≤ k) :
    let C : ℝ := max (k.choose 2 : ℝ) (2 / thetaAP k)
    0 < C ∧
    (∀ᶠ N : ℕ in atTop, (apHypergraph k N).maxSetDegree 2 ≤ C) ∧
    (∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * 2 - 2) / C ≤ (apHypergraph k N).degreeVariance) := by
  intro C
  have hθ : 0 < thetaAP k := thetaAP_pos hk
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨hC_pos, Eventually.of_forall fun N ↦
    (apHypergraph_maxSetDegree_two_le (by omega) N).trans (le_max_left _ _), ?_⟩
  filter_upwards [(degreeVariance_apHypergraph_div_tendsto hk).eventually
    (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), eventually_ge_atTop 1] with N hdiv hN1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1 := (le_div_iff₀ (by positivity : 0 < thetaAP k * (N : ℝ) ^ 2)).mp hdiv
  have hinv : 1 / C ≤ thetaAP k / 2 := by
    rw [div_le_div_iff₀ hC_pos (by norm_num)]
    have h2 : 2 / thetaAP k ≤ C := le_max_right _ _
    have h3 := (div_le_iff₀ hθ).mp h2
    linarith
  have hle : (N : ℝ) ^ 2 / C ≤ (1 / 2) * (thetaAP k * (N : ℝ) ^ 2) := by
    calc (N : ℝ) ^ 2 / C = (1 / C) * (N : ℝ) ^ 2 := by ring
      _ ≤ (thetaAP k / 2) * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = (1 / 2) * (thetaAP k * (N : ℝ) ^ 2) := by ring
  simpa only [show 2 * 2 - 2 = 2 by norm_num] using hle.trans h1

private lemma apHypergraph_uniform_rewrite {k : ℕ} (hk : 3 ≤ k) (m : ℕ → ℕ) (a : ℕ → ℝ)
    {P : ℕ → ℝ} {o : ℕ → ℝ} (ho : Tendsto o atTop (𝓝 0))
    (heq : ∀ᶠ N : ℕ in atTop,
      P N = Real.exp (-(1 + o N) * (a N) ^ 2 / (2 * (1 - (m N : ℝ) / N) *
        ((m N : ℝ) / N) ^ (2 * k - 1) * (apHypergraph k N).degreeVariance * N))) :
    ∃ o' : ℕ → ℝ, Tendsto o' atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        P N = Real.exp (-(1 + o' N) * (a N) ^ 2 / (2 * thetaAP k * (1 - (m N : ℝ) / N) *
          ((m N : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ 3)) := by
  have hθ : 0 < thetaAP k := thetaAP_pos hk
  let r : ℕ → ℝ := fun N ↦ thetaAP k * (N : ℝ) ^ 2 / (apHypergraph k N).degreeVariance
  have hr : Tendsto r atTop (𝓝 1) := by
    have h := (degreeVariance_apHypergraph_div_tendsto hk).inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr fun N ↦ by dsimp only [r]; rw [inv_div]
  refine ⟨fun N ↦ (1 + o N) * r N - 1, tendsto_err_of_mul_factor ho hr, ?_⟩
  filter_upwards [heq, (degreeVariance_apHypergraph_div_tendsto hk).eventually
    (Ioi_mem_nhds zero_lt_one), eventually_ge_atTop 1] with N hN hvar hN1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hfac_ne : thetaAP k * (N : ℝ) ^ 2 ≠ 0 := by positivity
  have hsimp : -(1 + ((1 + o N) * r N - 1)) =
      -(1 + o N) * (thetaAP k * (N : ℝ) ^ 2) / (apHypergraph k N).degreeVariance := by
    dsimp only [r]; ring
  rw [hN]; congr 1
  rw [hsimp, div_mul_eq_mul_div, div_div,
    show -(1 + o N) * (thetaAP k * (N : ℝ) ^ 2) * (a N) ^ 2 =
      (-(1 + o N) * (a N) ^ 2) * (thetaAP k * (N : ℝ) ^ 2) by ring,
    show (apHypergraph k N).degreeVariance * (2 * thetaAP k * (1 - (m N : ℝ) / N) *
        ((m N : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ 3) =
      (2 * (1 - (m N : ℝ) / N) * ((m N : ℝ) / N) ^ (2 * k - 1) *
        (apHypergraph k N).degreeVariance * N) * (thetaAP k * (N : ℝ) ^ 2) by ring,
    mul_div_mul_right _ _ hfac_ne]

/-- Moderate deviations (upper and lower tails) for increasing $k$-APs ($k \ge 3$) in the uniform
random subset model $B_m$. -/
theorem apHypergraph_uniformDev_tail {k : ℕ} (hk : 3 ≤ k) (m : ℕ → ℕ)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ (3 / 2 : ℝ) *
      Real.sqrt (Real.log N)) =o[atTop] a)
    (ha_ub : a =o[atTop] fun N : ℕ ↦
      ((m N : ℝ) / N) ^ (3 * (k : ℝ) / 2 - 1) * (N : ℝ) ^ 2) :
    (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformSubsetMeasure (Fin N) (m N)).real
          {B : Set (Fin N) | a N ≤ (apHypergraph k N).uniformDev (m N) B} =
          Real.exp (-(1 + o N) * (a N) ^ 2 / (2 * thetaAP k * (1 - (m N : ℝ) / N) *
            ((m N : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ 3))) ∧
    (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformSubsetMeasure (Fin N) (m N)).real
          {B : Set (Fin N) | (apHypergraph k N).uniformDev (m N) B ≤ -a N} =
          Real.exp (-(1 + o N) * (a N) ^ 2 / (2 * thetaAP k * (1 - (m N : ℝ) / N) *
            ((m N : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ 3))) := by
  have ha_lb' : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) *
      (N : ℝ) ^ (((2 : ℕ) : ℝ) - 1 / 2) * Real.sqrt (Real.log N)) =o[atTop] a := by
    convert ha_lb using 2; norm_num
  have ha_ub' : a =o[atTop] fun N : ℕ ↦
      ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * (((2 : ℕ) : ℝ) - 1))) *
        (N : ℝ) ^ (2 : ℕ) := by
    convert ha_ub using 2; ring
  have ht_lb := ht_lb_of_a_bounds (k := k) (r := 2) le_rfl (by omega) m a ha_pos ha_lb' ha_ub'
  obtain ⟨hC, hmax, hvar⟩ := apHypergraph_uniform_params hk
  obtain ⟨⟨o₁, ho₁, h₁⟩, ⟨o₂, ho₂, h₂⟩⟩ := uniformDev_tail (r := 2) le_rfl (by omega) hC
    (apHypergraph k) hmax hvar m ht_lb ht_ub a ha_pos ha_lb' ha_ub'
  exact ⟨apHypergraph_uniform_rewrite hk m a ho₁ h₁, apHypergraph_uniform_rewrite hk m a ho₂ h₂⟩

/-- Upper-tail moderate deviations for increasing $k$-APs ($k \ge 3$) in the uniform random
subset model $B_m$. -/
theorem apHypergraph_uniformDev_tail_upper {k : ℕ} (hk : 3 ≤ k) (m : ℕ → ℕ)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ (3 / 2 : ℝ) *
      Real.sqrt (Real.log N)) =o[atTop] a)
    (ha_ub : a =o[atTop] fun N : ℕ ↦
      ((m N : ℝ) / N) ^ (3 * (k : ℝ) / 2 - 1) * (N : ℝ) ^ 2) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformSubsetMeasure (Fin N) (m N)).real
          {B : Set (Fin N) | a N ≤ (apHypergraph k N).uniformDev (m N) B} =
          Real.exp (-(1 + o N) * (a N) ^ 2 / (2 * thetaAP k * (1 - (m N : ℝ) / N) *
            ((m N : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ 3)) :=
  (apHypergraph_uniformDev_tail hk m ht_ub a ha_pos ha_lb ha_ub).1

/-- Lower-tail moderate deviations for increasing $k$-APs ($k \ge 3$) in the uniform random
subset model $B_m$. -/
theorem apHypergraph_uniformDev_tail_lower {k : ℕ} (hk : 3 ≤ k) (m : ℕ → ℕ)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ (3 / 2 : ℝ) *
      Real.sqrt (Real.log N)) =o[atTop] a)
    (ha_ub : a =o[atTop] fun N : ℕ ↦
      ((m N : ℝ) / N) ^ (3 * (k : ℝ) / 2 - 1) * (N : ℝ) ^ 2) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformSubsetMeasure (Fin N) (m N)).real
          {B : Set (Fin N) | (apHypergraph k N).uniformDev (m N) B ≤ -a N} =
          Real.exp (-(1 + o N) * (a N) ^ 2 / (2 * thetaAP k * (1 - (m N : ℝ) / N) *
            ((m N : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ 3)) :=
  (apHypergraph_uniformDev_tail hk m ht_ub a ha_pos ha_lb ha_ub).2

end ArithmeticUniform

/-! ### 3. Arithmetic Progressions: Binomial Model (`thm:kAPnonregp`, `cor:3APnonreg`) -/

section ArithmeticBinomial

private lemma apHypergraph_bernoulli_rewrite {k : ℕ} (hk : 3 ≤ k) (p : ℕ → unitInterval)
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) {P : ℕ → ℝ} {o : ℕ → ℝ} (ho : Tendsto o atTop (𝓝 0))
    (heq : ∀ᶠ N : ℕ in atTop,
      P N = Real.exp (-(1 + o N) * (δ N) ^ 2 * (p N : ℝ) *
        (apHypergraph k N).edgeWeightSum ^ 2 /
        (2 * (1 - (p N : ℝ)) *
          ((apHypergraph k N).avgDegree ^ 2 + (apHypergraph k N).degreeVariance) * N))) :
    ∃ o' : ℕ → ℝ, Tendsto o' atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        P N = Real.exp (-(1 + o' N) * (δ N) ^ 2 * (p N : ℝ) * N /
          (2 * gammaAP k * (1 - (p N : ℝ)))) := by
  have hk2 : 2 ≤ k := by omega
  have hγ : 0 < gammaAP k := gammaAP_pos hk
  obtain ⟨c, hc, hpc⟩ := hp_ub
  let q : ℕ → ℝ := fun N ↦
    (((apHypergraph k N).avgDegree ^ 2 + (apHypergraph k N).degreeVariance) /
      (apHypergraph k N).edgeWeightSum ^ 2) * (N : ℝ) ^ 2
  have hq : Tendsto q atTop (𝓝 (gammaAP k)) :=
    avgDegree_sq_add_variance_div_edgeWeightSum_sq_tendsto hk2
  let r : ℕ → ℝ := fun N ↦ gammaAP k / q N
  have hr : Tendsto r atTop (𝓝 1) := by
    have h := (hq.inv₀ hγ.ne').const_mul (gammaAP k)
    rw [mul_inv_cancel₀ hγ.ne'] at h
    exact h.congr fun N ↦ by dsimp only [r]; rw [div_eq_mul_inv]
  have he_pos : ∀ᶠ N : ℕ in atTop, 0 < (apHypergraph k N).edgeWeightSum := by
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hlim_pos : 0 < 1 / (2 * ((k : ℝ) - 1)) := by positivity
    filter_upwards [(edgeWeightSum_apHypergraph_tendsto hk2).eventually (Ioi_mem_nhds hlim_pos),
      eventually_ge_atTop 1] with N he hN1
    exact (div_pos_iff_of_pos_right (by positivity : 0 < (N : ℝ) ^ 2)).mp he
  refine ⟨fun N ↦ (1 + o N) * r N - 1, tendsto_err_of_mul_factor ho hr, ?_⟩
  filter_upwards [heq, hq.eventually (Ioi_mem_nhds hγ), he_pos, hpc, eventually_ge_atTop 1] with
    N hN hq0 he0 hpN hN1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1p : (1 : ℝ) - (p N : ℝ) ≠ 0 := by linarith
  have hds_pos : 0 < (apHypergraph k N).avgDegree ^ 2 + (apHypergraph k N).degreeVariance := by
    dsimp only [q] at hq0
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos he0)).mp
      ((mul_pos_iff_of_pos_right (pow_pos hN_pos 2)).mp hq0)
  rw [hN]; congr 1; dsimp only [r, q]
  field_simp [hγ.ne', hds_pos.ne', he0.ne', hN_pos.ne', h1p]; ring

/-- Moderate deviations (upper and lower tails) for increasing $k$-APs ($k \ge 3$) in the
binomial random subset model $B_p$. -/
theorem apHypergraph_bernoulliDev_tail {k : ℕ} (hk : 3 ≤ k) (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N : ℕ ↦ (p N : ℝ) ^ ((k : ℝ) / 2 - 1)) :
    (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | δ N * (p N : ℝ) ^ k * (apHypergraph k N).edgeWeightSum ≤
            (apHypergraph k N).bernoulliDev (p N) B} =
          Real.exp (-(1 + o N) * (δ N) ^ 2 * (p N : ℝ) * N /
            (2 * gammaAP k * (1 - (p N : ℝ))))) ∧
    (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | (apHypergraph k N).bernoulliDev (p N) B ≤
            -(δ N * (p N : ℝ) ^ k * (apHypergraph k N).edgeWeightSum)} =
          Real.exp (-(1 + o N) * (δ N) ^ 2 * (p N : ℝ) * N /
            (2 * gammaAP k * (1 - (p N : ℝ))))) := by
  have hδ_ub' : δ =o[atTop] fun N : ℕ ↦
      (p N : ℝ) ^ (((k : ℝ) - (2 : ℕ)) / (2 * (((2 : ℕ) : ℝ) - 1))) := by
    convert hδ_ub using 2; ring
  obtain ⟨hC, hmax, hvar⟩ := apHypergraph_uniform_params hk
  obtain ⟨⟨o₁, ho₁, h₁⟩, ⟨o₂, ho₂, h₂⟩⟩ := bernoulliDev_tail (r := 2) le_rfl (by omega) hC
    (apHypergraph k) hmax hvar p hp_pos hp_ub δ hδ_pos hδ_lb hδ_ub'
  exact ⟨apHypergraph_bernoulli_rewrite hk p hp_ub δ ho₁ h₁,
    apHypergraph_bernoulli_rewrite hk p hp_ub δ ho₂ h₂⟩

/-- Upper-tail moderate deviations for increasing $k$-APs ($k \ge 3$) in the binomial random
subset model $B_p$. -/
theorem apHypergraph_bernoulliDev_tail_upper {k : ℕ} (hk : 3 ≤ k) (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N : ℕ ↦ (p N : ℝ) ^ ((k : ℝ) / 2 - 1)) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | δ N * (p N : ℝ) ^ k * (apHypergraph k N).edgeWeightSum ≤
            (apHypergraph k N).bernoulliDev (p N) B} =
          Real.exp (-(1 + o N) * (δ N) ^ 2 * (p N : ℝ) * N /
            (2 * gammaAP k * (1 - (p N : ℝ)))) :=
  (apHypergraph_bernoulliDev_tail hk p hp_pos hp_ub δ hδ_pos hδ_lb hδ_ub).1

/-- Lower-tail moderate deviations for increasing $k$-APs ($k \ge 3$) in the binomial random
subset model $B_p$. -/
theorem apHypergraph_bernoulliDev_tail_lower {k : ℕ} (hk : 3 ≤ k) (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N : ℕ ↦ (p N : ℝ) ^ ((k : ℝ) / 2 - 1)) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | (apHypergraph k N).bernoulliDev (p N) B ≤
            -(δ N * (p N : ℝ) ^ k * (apHypergraph k N).edgeWeightSum)} =
          Real.exp (-(1 + o N) * (δ N) ^ 2 * (p N : ℝ) * N /
            (2 * gammaAP k * (1 - (p N : ℝ)))) :=
  (apHypergraph_bernoulliDev_tail hk p hp_pos hp_ub δ hδ_pos hδ_lb hδ_ub).2

private lemma threeAP_rescaled_delta (p : ℕ → unitInterval) (δ : ℕ → ℝ)
    (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N : ℕ ↦ (p N : ℝ) ^ (1 / 2 : ℝ)) :
    let w : ℕ → ℝ := fun N ↦ (apHypergraph 3 N).edgeWeightSum / ((N : ℝ) ^ 2 / 4)
    let δ' : ℕ → ℝ := fun N ↦ δ N / w N
    (∀ᶠ N : ℕ in atTop, 0 < δ' N) ∧
    ((fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ') ∧
    (δ' =o[atTop] fun N : ℕ ↦ (p N : ℝ) ^ (((3 : ℕ) : ℝ) / 2 - 1)) ∧
    (∀ᶠ N : ℕ in atTop, δ' N * (p N : ℝ) ^ 3 * (apHypergraph 3 N).edgeWeightSum =
      δ N * (p N : ℝ) ^ 3 * (N : ℝ) ^ 2 / 4) := by
  intro w δ'
  have hw : Tendsto w atTop (𝓝 1) := edgeWeightSum_apHypergraph_three_tendsto
  refine ⟨?_, isLittleO_div_of_tendsto_one hδ_lb hw, ?_, ?_⟩
  · filter_upwards [hδ_pos, hw.eventually (Ioi_mem_nhds zero_lt_one)] with N hδ0 hw0
    exact div_pos hδ0 hw0
  · convert isLittleO_div_left_of_tendsto_one hδ_ub hw using 2; norm_num
  · filter_upwards [hw.eventually (Ioi_mem_nhds zero_lt_one), eventually_ge_atTop 1] with N hw0 hN1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have he_pos : 0 < (apHypergraph 3 N).edgeWeightSum :=
      (div_pos_iff_of_pos_right (by positivity : 0 < (N : ℝ) ^ 2 / 4)).mp hw0
    dsimp only [δ', w]; field_simp [he_pos.ne', hN_pos.ne']

private lemma threeAP_bernoulli_rewrite (p : ℕ → unitInterval)
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) {P : ℕ → ℝ} {o : ℕ → ℝ} (ho : Tendsto o atTop (𝓝 0))
    (heq : ∀ᶠ N : ℕ in atTop,
      P N = Real.exp (-(1 + o N) *
        (δ N / ((apHypergraph 3 N).edgeWeightSum / ((N : ℝ) ^ 2 / 4))) ^ 2 *
        (p N : ℝ) * N / (2 * gammaAP 3 * (1 - (p N : ℝ))))) :
    ∃ o' : ℕ → ℝ, Tendsto o' atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        P N = Real.exp (-(3 + o' N) * (δ N) ^ 2 * (p N : ℝ) * N / (56 * (1 - (p N : ℝ)))) := by
  obtain ⟨c, hc, hpc⟩ := hp_ub
  let w : ℕ → ℝ := fun N ↦ (apHypergraph 3 N).edgeWeightSum / ((N : ℝ) ^ 2 / 4)
  have hw : Tendsto w atTop (𝓝 1) := edgeWeightSum_apHypergraph_three_tendsto
  let r : ℕ → ℝ := fun N ↦ 3 / (w N) ^ 2
  have hr : Tendsto r atTop (𝓝 3) := by
    have h := ((hw.pow 2).inv₀ (by norm_num)).const_mul 3
    rw [one_pow, inv_one, mul_one] at h
    exact h.congr fun N ↦ by dsimp only [r]; rw [div_eq_mul_inv]
  refine ⟨fun N ↦ (1 + o N) * r N - 3, tendsto_err_of_mul_factor ho hr, ?_⟩
  filter_upwards [heq, hw.eventually (Ioi_mem_nhds zero_lt_one), hpc,
    eventually_ge_atTop 1] with N hN hw0 hpN hN1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1p : (1 : ℝ) - (p N : ℝ) ≠ 0 := by linarith
  have he_pos : 0 < (apHypergraph 3 N).edgeWeightSum :=
    (div_pos_iff_of_pos_right (by positivity : 0 < (N : ℝ) ^ 2 / 4)).mp hw0
  rw [hN, gammaAP_three]; congr 1; dsimp only [r, w]
  field_simp [he_pos.ne', hN_pos.ne', h1p]; ring

/-- Moderate deviations (upper and lower tails) for $3$-term arithmetic progressions in the
binomial random subset model $B_p$, with explicit threshold $\delta_N p^3 N^2 / 4$ and rate
constant $3 / 56$. -/
theorem threeAP_bernoulliDev_tail (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N : ℕ ↦ (p N : ℝ) ^ (1 / 2 : ℝ)) :
    (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | δ N * (p N : ℝ) ^ 3 * (N : ℝ) ^ 2 / 4 ≤
            (apHypergraph 3 N).bernoulliDev (p N) B} =
          Real.exp (-(3 + o N) * (δ N) ^ 2 * (p N : ℝ) * N / (56 * (1 - (p N : ℝ))))) ∧
    (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | (apHypergraph 3 N).bernoulliDev (p N) B ≤
            -(δ N * (p N : ℝ) ^ 3 * (N : ℝ) ^ 2 / 4)} =
          Real.exp (-(3 + o N) * (δ N) ^ 2 * (p N : ℝ) * N / (56 * (1 - (p N : ℝ))))) := by
  let δ' : ℕ → ℝ := fun N ↦ δ N / ((apHypergraph 3 N).edgeWeightSum / ((N : ℝ) ^ 2 / 4))
  obtain ⟨hδ'_pos, hδ'_lb, hδ'_ub, hthresh⟩ := threeAP_rescaled_delta p δ hδ_pos hδ_lb hδ_ub
  obtain ⟨⟨o₁, ho₁, h₁⟩, ⟨o₂, ho₂, h₂⟩⟩ := apHypergraph_bernoulliDev_tail (k := 3) le_rfl p
    hp_pos hp_ub δ' hδ'_pos hδ'_lb hδ'_ub
  refine ⟨threeAP_bernoulli_rewrite p hp_ub δ ho₁ ?_,
    threeAP_bernoulli_rewrite p hp_ub δ ho₂ ?_⟩
  · filter_upwards [h₁, hthresh] with N hN htN; rwa [← htN]
  · filter_upwards [h₂, hthresh] with N hN htN; rwa [← htN]

/-- Upper-tail moderate deviations for $3$-term arithmetic progressions in the binomial random
subset model $B_p$, with explicit threshold $\delta_N p^3 N^2 / 4$ and rate constant $3 / 56$. -/
theorem threeAP_bernoulliDev_tail_upper (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N : ℕ ↦ (p N : ℝ) ^ (1 / 2 : ℝ)) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | δ N * (p N : ℝ) ^ 3 * (N : ℝ) ^ 2 / 4 ≤
            (apHypergraph 3 N).bernoulliDev (p N) B} =
          Real.exp (-(3 + o N) * (δ N) ^ 2 * (p N : ℝ) * N / (56 * (1 - (p N : ℝ)))) :=
  (threeAP_bernoulliDev_tail p hp_pos hp_ub δ hδ_pos hδ_lb hδ_ub).1

/-- Lower-tail moderate deviations for $3$-term arithmetic progressions in the binomial random
subset model $B_p$, with explicit threshold $-\delta_N p^3 N^2 / 4$ and rate constant $3 / 56$. -/
theorem threeAP_bernoulliDev_tail_lower (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N : ℕ ↦ (p N : ℝ) ^ (1 / 2 : ℝ)) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | (apHypergraph 3 N).bernoulliDev (p N) B ≤
            -(δ N * (p N : ℝ) ^ 3 * (N : ℝ) ^ 2 / 4)} =
          Real.exp (-(3 + o N) * (δ N) ^ 2 * (p N : ℝ) * N / (56 * (1 - (p N : ℝ)))) :=
  (threeAP_bernoulliDev_tail p hp_pos hp_ub δ hδ_pos hδ_lb hδ_ub).2

end ArithmeticBinomial

/-! ### 4. Sidon Equation Hypergraph (`thm:sidon_m`, `thm:sidon_p`) -/

section SidonApplications

private lemma sidonHypergraph_params :
    (∀ᶠ N : ℕ in atTop, (sidonHypergraph N).maxSetDegree 3 ≤ (1440 : ℝ)) ∧
    (∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * 3 - 2) / (1440 : ℝ) ≤
      (sidonHypergraph N).degreeVariance) := by
  refine ⟨Eventually.of_forall fun N ↦
    (sidonHypergraph_maxSetDegree_three_le N).trans (by norm_num), ?_⟩
  filter_upwards [degreeVariance_sidonHypergraph_tendsto.eventually
    (Ici_mem_nhds (by norm_num : (1 / 1440 : ℝ) < 1 / 720)), eventually_ge_atTop 1] with N hN hN1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1 := (le_div_iff₀ (pow_pos hN_pos 4)).mp hN
  simpa only [show 2 * 3 - 2 = 4 by norm_num] using (by linarith : (N : ℝ) ^ 4 / 1440 ≤ _)

private lemma sidonHypergraph_uniform_rewrite (m : ℕ → ℕ) (a : ℕ → ℝ)
    {P : ℕ → ℝ} {o : ℕ → ℝ} (ho : Tendsto o atTop (𝓝 0))
    (heq : ∀ᶠ N : ℕ in atTop,
      P N = Real.exp (-(1 + o N) * (a N) ^ 2 / (2 * (1 - (m N : ℝ) / N) *
        ((m N : ℝ) / N) ^ (2 * 4 - 1) * (sidonHypergraph N).degreeVariance * N))) :
    ∃ o' : ℕ → ℝ, Tendsto o' atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        P N = Real.exp (-(360 + o' N) * (a N) ^ 2 /
          ((1 - (m N : ℝ) / N) * ((m N : ℝ) / N) ^ 7 * (N : ℝ) ^ 5)) := by
  let r : ℕ → ℝ := fun N ↦ (N : ℝ) ^ 4 / (2 * (sidonHypergraph N).degreeVariance)
  have hr : Tendsto r atTop (𝓝 360) := by
    have h := (degreeVariance_sidonHypergraph_tendsto.const_mul 2).inv₀ (by norm_num)
    rw [show (2 * (1 / 720 : ℝ))⁻¹ = 360 by norm_num] at h
    exact h.congr fun N ↦ by dsimp only [r]; rw [← mul_div_assoc, inv_div]
  refine ⟨fun N ↦ (1 + o N) * r N - 360, tendsto_err_of_mul_factor ho hr, ?_⟩
  filter_upwards [heq, eventually_ge_atTop 1] with N hN hN1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN4_ne : (N : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 hN_pos.ne'
  have hsimp : -(360 + ((1 + o N) * r N - 360)) =
      -(1 + o N) * (N : ℝ) ^ 4 / (2 * (sidonHypergraph N).degreeVariance) := by
    dsimp only [r]; ring
  rw [hN]; congr 1
  rw [hsimp, div_mul_eq_mul_div, div_div,
    show -(1 + o N) * (N : ℝ) ^ 4 * (a N) ^ 2 = (-(1 + o N) * (a N) ^ 2) * (N : ℝ) ^ 4 by ring,
    show 2 * (sidonHypergraph N).degreeVariance *
        ((1 - (m N : ℝ) / N) * ((m N : ℝ) / N) ^ 7 * (N : ℝ) ^ 5) =
      (2 * (1 - (m N : ℝ) / N) * ((m N : ℝ) / N) ^ (2 * 4 - 1) *
        (sidonHypergraph N).degreeVariance * N) * (N : ℝ) ^ 4 by norm_num; ring,
    mul_div_mul_right _ _ hN4_ne]

/-- Moderate deviations (upper and lower tails) for pairwise distinct solutions of the Sidon
equation $x + y = z + w$ in the uniform random subset model $B_m$. -/
theorem sidonHypergraph_uniformDev_tail (m : ℕ → ℕ)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ (7 / 2 : ℝ) * (N : ℝ) ^ (5 / 2 : ℝ) *
      Real.sqrt (Real.log N)) =o[atTop] a)
    (ha_ub : a =o[atTop] fun N : ℕ ↦ ((m N : ℝ) / N) ^ (17 / 4 : ℝ) * (N : ℝ) ^ 3) :
    (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformSubsetMeasure (Fin N) (m N)).real
          {B : Set (Fin N) | a N ≤ (sidonHypergraph N).uniformDev (m N) B} =
          Real.exp (-(360 + o N) * (a N) ^ 2 /
            ((1 - (m N : ℝ) / N) * ((m N : ℝ) / N) ^ 7 * (N : ℝ) ^ 5))) ∧
    (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformSubsetMeasure (Fin N) (m N)).real
          {B : Set (Fin N) | (sidonHypergraph N).uniformDev (m N) B ≤ -a N} =
          Real.exp (-(360 + o N) * (a N) ^ 2 /
            ((1 - (m N : ℝ) / N) * ((m N : ℝ) / N) ^ 7 * (N : ℝ) ^ 5))) := by
  have ha_lb' : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ (((4 : ℕ) : ℝ) - 1 / 2) *
      (N : ℝ) ^ (((3 : ℕ) : ℝ) - 1 / 2) * Real.sqrt (Real.log N)) =o[atTop] a := by
    convert ha_lb using 2; norm_num
  have ha_ub' : a =o[atTop] fun N : ℕ ↦
      ((m N : ℝ) / N) ^ (((4 : ℕ) : ℝ) - 1 / 2 + (((4 : ℕ) : ℝ) - 1) /
        (2 * (((3 : ℕ) : ℝ) - 1))) * (N : ℝ) ^ (3 : ℕ) := by
    convert ha_ub using 2; norm_num
  have ht_lb := ht_lb_of_a_bounds (k := 4) (r := 3) (by norm_num) (by norm_num) m a ha_pos
    ha_lb' ha_ub'
  obtain ⟨hmax, hvar⟩ := sidonHypergraph_params
  obtain ⟨⟨o₁, ho₁, h₁⟩, ⟨o₂, ho₂, h₂⟩⟩ := uniformDev_tail (k := 4) (r := 3) (by norm_num)
    (by norm_num) (C := 1440) (by norm_num) sidonHypergraph hmax hvar m ht_lb ht_ub a ha_pos
    ha_lb' ha_ub'
  exact ⟨sidonHypergraph_uniform_rewrite m a ho₁ h₁, sidonHypergraph_uniform_rewrite m a ho₂ h₂⟩

/-- Upper-tail moderate deviations for pairwise distinct solutions of the Sidon equation
$x + y = z + w$ in the uniform random subset model $B_m$. -/
theorem sidonHypergraph_uniformDev_tail_upper (m : ℕ → ℕ)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ (7 / 2 : ℝ) * (N : ℝ) ^ (5 / 2 : ℝ) *
      Real.sqrt (Real.log N)) =o[atTop] a)
    (ha_ub : a =o[atTop] fun N : ℕ ↦ ((m N : ℝ) / N) ^ (17 / 4 : ℝ) * (N : ℝ) ^ 3) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformSubsetMeasure (Fin N) (m N)).real
          {B : Set (Fin N) | a N ≤ (sidonHypergraph N).uniformDev (m N) B} =
          Real.exp (-(360 + o N) * (a N) ^ 2 /
            ((1 - (m N : ℝ) / N) * ((m N : ℝ) / N) ^ 7 * (N : ℝ) ^ 5)) :=
  (sidonHypergraph_uniformDev_tail m ht_ub a ha_pos ha_lb ha_ub).1

/-- Lower-tail moderate deviations for pairwise distinct solutions of the Sidon equation
$x + y = z + w$ in the uniform random subset model $B_m$. -/
theorem sidonHypergraph_uniformDev_tail_lower (m : ℕ → ℕ)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ (7 / 2 : ℝ) * (N : ℝ) ^ (5 / 2 : ℝ) *
      Real.sqrt (Real.log N)) =o[atTop] a)
    (ha_ub : a =o[atTop] fun N : ℕ ↦ ((m N : ℝ) / N) ^ (17 / 4 : ℝ) * (N : ℝ) ^ 3) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformSubsetMeasure (Fin N) (m N)).real
          {B : Set (Fin N) | (sidonHypergraph N).uniformDev (m N) B ≤ -a N} =
          Real.exp (-(360 + o N) * (a N) ^ 2 /
            ((1 - (m N : ℝ) / N) * ((m N : ℝ) / N) ^ 7 * (N : ℝ) ^ 5)) :=
  (sidonHypergraph_uniformDev_tail m ht_ub a ha_pos ha_lb ha_ub).2

private lemma sidonHypergraph_bernoulli_rewrite (p : ℕ → unitInterval)
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) {P : ℕ → ℝ} {o : ℕ → ℝ} (ho : Tendsto o atTop (𝓝 0))
    (heq : ∀ᶠ N : ℕ in atTop,
      P N = Real.exp (-(1 + o N) * (δ N) ^ 2 * (p N : ℝ) *
        (sidonHypergraph N).edgeWeightSum ^ 2 /
        (2 * (1 - (p N : ℝ)) *
          ((sidonHypergraph N).avgDegree ^ 2 + (sidonHypergraph N).degreeVariance) * N))) :
    ∃ o' : ℕ → ℝ, Tendsto o' atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        P N = Real.exp (-(5 + o' N) * (δ N) ^ 2 * (p N : ℝ) * N / (162 * (1 - (p N : ℝ)))) := by
  obtain ⟨c, hc, hpc⟩ := hp_ub
  let q : ℕ → ℝ := fun N ↦
    (((sidonHypergraph N).avgDegree ^ 2 + (sidonHypergraph N).degreeVariance) /
      (sidonHypergraph N).edgeWeightSum ^ 2) * (N : ℝ) ^ 2
  have hq : Tendsto q atTop (𝓝 (81 / 5)) :=
    avgDegree_sq_add_variance_div_edgeWeightSum_sq_sidon_tendsto
  let r : ℕ → ℝ := fun N ↦ 81 / q N
  have hr : Tendsto r atTop (𝓝 5) := by
    have h := (hq.inv₀ (by norm_num)).const_mul 81
    rw [show (81 : ℝ) * (81 / 5)⁻¹ = 5 by norm_num] at h
    exact h.congr fun N ↦ by dsimp only [r]; rw [div_eq_mul_inv]
  have he_pos : ∀ᶠ N : ℕ in atTop, 0 < (sidonHypergraph N).edgeWeightSum := by
    filter_upwards [edgeWeightSum_sidonHypergraph_tendsto.eventually
      (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 12)), eventually_ge_atTop 1] with N he hN1
    exact (div_pos_iff_of_pos_right (pow_pos (Nat.cast_pos.mpr hN1) 3)).mp he
  refine ⟨fun N ↦ (1 + o N) * r N - 5, tendsto_err_of_mul_factor ho hr, ?_⟩
  filter_upwards [heq, hq.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 81 / 5)), he_pos,
    hpc, eventually_ge_atTop 1] with N hN hq0 he0 hpN hN1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1p : (1 : ℝ) - (p N : ℝ) ≠ 0 := by linarith
  have hds_pos : 0 < (sidonHypergraph N).avgDegree ^ 2 + (sidonHypergraph N).degreeVariance := by
    dsimp only [q] at hq0
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos he0)).mp
      ((mul_pos_iff_of_pos_right (pow_pos hN_pos 2)).mp hq0)
  rw [hN]; congr 1; dsimp only [r, q]
  field_simp [hds_pos.ne', he0.ne', hN_pos.ne', h1p]; ring

/-- Moderate deviations (upper and lower tails) for pairwise distinct solutions of the Sidon
equation $x + y = z + w$ in the binomial random subset model $B_p$. -/
theorem sidonHypergraph_bernoulliDev_tail (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N : ℕ ↦ (p N : ℝ) ^ (1 / 4 : ℝ)) :
    (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | δ N * (p N : ℝ) ^ 4 * (sidonHypergraph N).edgeWeightSum ≤
            (sidonHypergraph N).bernoulliDev (p N) B} =
          Real.exp (-(5 + o N) * (δ N) ^ 2 * (p N : ℝ) * N / (162 * (1 - (p N : ℝ))))) ∧
    (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | (sidonHypergraph N).bernoulliDev (p N) B ≤
            -(δ N * (p N : ℝ) ^ 4 * (sidonHypergraph N).edgeWeightSum)} =
          Real.exp (-(5 + o N) * (δ N) ^ 2 * (p N : ℝ) * N / (162 * (1 - (p N : ℝ))))) := by
  have hδ_ub' : δ =o[atTop] fun N : ℕ ↦
      (p N : ℝ) ^ ((((4 : ℕ) : ℝ) - (3 : ℕ)) / (2 * (((3 : ℕ) : ℝ) - 1))) := by
    convert hδ_ub using 2; norm_num
  obtain ⟨hmax, hvar⟩ := sidonHypergraph_params
  obtain ⟨⟨o₁, ho₁, h₁⟩, ⟨o₂, ho₂, h₂⟩⟩ := bernoulliDev_tail (k := 4) (r := 3) (by norm_num)
    (by norm_num) (C := 1440) (by norm_num) sidonHypergraph hmax hvar p hp_pos hp_ub δ hδ_pos
    hδ_lb hδ_ub'
  exact ⟨sidonHypergraph_bernoulli_rewrite p hp_ub δ ho₁ h₁,
    sidonHypergraph_bernoulli_rewrite p hp_ub δ ho₂ h₂⟩

/-- Upper-tail moderate deviations for pairwise distinct solutions of the Sidon equation
$x + y = z + w$ in the binomial random subset model $B_p$. -/
theorem sidonHypergraph_bernoulliDev_tail_upper (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N : ℕ ↦ (p N : ℝ) ^ (1 / 4 : ℝ)) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | δ N * (p N : ℝ) ^ 4 * (sidonHypergraph N).edgeWeightSum ≤
            (sidonHypergraph N).bernoulliDev (p N) B} =
          Real.exp (-(5 + o N) * (δ N) ^ 2 * (p N : ℝ) * N / (162 * (1 - (p N : ℝ)))) :=
  (sidonHypergraph_bernoulliDev_tail p hp_pos hp_ub δ hδ_pos hδ_lb hδ_ub).1

/-- Lower-tail moderate deviations for pairwise distinct solutions of the Sidon equation
$x + y = z + w$ in the binomial random subset model $B_p$. -/
theorem sidonHypergraph_bernoulliDev_tail_lower (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N : ℕ ↦ (p N : ℝ) ^ (1 / 4 : ℝ)) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | (sidonHypergraph N).bernoulliDev (p N) B ≤
            -(δ N * (p N : ℝ) ^ 4 * (sidonHypergraph N).edgeWeightSum)} =
          Real.exp (-(5 + o N) * (δ N) ^ 2 * (p N : ℝ) * N / (162 * (1 - (p N : ℝ)))) :=
  (sidonHypergraph_bernoulliDev_tail p hp_pos hp_ub δ hδ_pos hδ_lb hδ_ub).2

end SidonApplications

/-! ### 5. Joint Non-Vacuity Witness for All Five Application Theorems -/

section Witness

private lemma eventually_rpow_quarter_ge (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, c ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
  simpa only [Function.comp_apply] using
    tendsto_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop) c

private lemma isLittleO_rpow_neg_quarter_const {c : ℝ} (hc : 0 < c) :
    (fun N : ℕ ↦ (N : ℝ) ^ (-1 / 4 : ℝ)) =o[atTop] fun _ ↦ c := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, eventually_rpow_quarter_ge (1 / (ε * c))] with N hN1 hN14
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hpos : 0 < (N : ℝ) ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos hN_pos _
  rw [Real.norm_eq_abs, abs_of_pos hpos, Real.norm_eq_abs, abs_of_pos hc]
  have hmul : (N : ℝ) ^ (-1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hN_pos]; norm_num
  have h1 : 1 ≤ ε * c * (N : ℝ) ^ (1 / 4 : ℝ) := (div_le_iff₀' (by positivity)).mp hN14
  have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
  rw [mul_one, show (N : ℝ) ^ (-1 / 4 : ℝ) * (ε * c * (N : ℝ) ^ (1 / 4 : ℝ)) =
    ε * c * ((N : ℝ) ^ (-1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) by ring, hmul, mul_one] at h2
  exact h2

private lemma isLittleO_sqrt_log_rpow_quarter :
    (fun N : ℕ ↦ Real.sqrt (Real.log (N : ℝ))) =o[atTop] fun N ↦ (N : ℝ) ^ (1 / 4 : ℝ) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, eventually_rpow_quarter_ge (4 / ε ^ 2)] with N hN1 hN14
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN14_pos : 0 < (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hN_pos _
  have hlog_le : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : Real.log ((N : ℝ) ^ (1 / 4 : ℝ)) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
      (Real.log_le_sub_one_of_pos hN14_pos).trans (by linarith)
    rw [Real.log_rpow hN_pos] at h1; linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, abs_of_pos hN14_pos]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := sq _
  calc Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := hlog_le
    _ = ε ^ 2 * (4 / ε ^ 2) * (N : ℝ) ^ (1 / 4 : ℝ) := by field_simp [hε.ne']
    _ ≤ ε ^ 2 * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by gcongr
    _ = (ε * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by rw [mul_pow, hsq]; ring

private lemma div_three_bounds :
    ∀ᶠ N : ℕ in atTop, (1 / 6 : ℝ) ≤ ((N / 3 : ℕ) : ℝ) / N ∧ ((N / 3 : ℕ) : ℝ) / N ≤ 1 / 2 := by
  filter_upwards [eventually_ge_atTop 6] with N hN
  have hN_pos : (0 : ℝ) < N := by positivity
  have hmul_le : ((N / 3 : ℕ) : ℝ) * 3 ≤ N := by exact_mod_cast Nat.div_mul_le_self N 3
  have hlt_add : (N : ℝ) < ((N / 3 : ℕ) : ℝ) * 3 + 3 := by
    exact_mod_cast Nat.lt_div_mul_add (by norm_num : 0 < 3)
  have hN6 : (6 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨(le_div_iff₀ hN_pos).mpr (by linarith), (div_le_iff₀ hN_pos).mpr (by linarith)⟩

private lemma isLittleO_uniform_lb {α β : ℝ} (hα : 0 ≤ α) :
    (fun N : ℕ ↦ (((N / 3 : ℕ) : ℝ) / N) ^ α * (N : ℝ) ^ β * Real.sqrt (Real.log N)) =o[atTop]
      fun N ↦ (N : ℝ) ^ (β + 1 / 4) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Asymptotics.isLittleO_iff.mp isLittleO_sqrt_log_rpow_quarter hε,
    div_three_bounds, eventually_ge_atTop 1] with N hlog hbd hN1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have ht_le1 : (((N / 3 : ℕ) : ℝ) / N) ^ α ≤ 1 :=
    Real.rpow_le_one (by positivity) (hbd.2.trans (by norm_num)) hα
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hN_pos _)]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hN_pos _)] at hlog
  calc (((N / 3 : ℕ) : ℝ) / N) ^ α * (N : ℝ) ^ β * Real.sqrt (Real.log N)
      ≤ 1 * (N : ℝ) ^ β * (ε * (N : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
    _ = ε * ((N : ℝ) ^ β * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ = ε * (N : ℝ) ^ (β + 1 / 4) := by rw [← Real.rpow_add hN_pos]

private lemma isLittleO_uniform_ub {α : ℝ} (d : ℕ) :
    (fun N : ℕ ↦ (N : ℝ) ^ ((d : ℝ) - 1 / 4)) =o[atTop]
      fun N ↦ (((N / 3 : ℕ) : ℝ) / N) ^ α * (N : ℝ) ^ d := by
  let c₀ : ℝ := min ((1 / 6 : ℝ) ^ α) ((1 / 2 : ℝ) ^ α)
  have hc₀ : 0 < c₀ := lt_min (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by norm_num) _)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Asymptotics.isLittleO_iff.mp (isLittleO_rpow_neg_quarter_const hc₀) hε,
    div_three_bounds, eventually_ge_atTop 1] with N hq hbd hN1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hc_le : c₀ ≤ (((N / 3 : ℕ) : ℝ) / N) ^ α := by
    rcases le_or_gt 0 α with hα | hα
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) hbd.1 hα)
    · exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos (by linarith [hbd.1]) hbd.2 hα.le)
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hN_pos _),
    Real.norm_eq_abs, abs_of_pos hc₀] at hq
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hN_pos _),
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsplit : (N : ℝ) ^ ((d : ℝ) - 1 / 4) = (N : ℝ) ^ (-1 / 4 : ℝ) * (N : ℝ) ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hN_pos]; congr 1; ring
  calc (N : ℝ) ^ ((d : ℝ) - 1 / 4) = (N : ℝ) ^ (-1 / 4 : ℝ) * (N : ℝ) ^ d := hsplit
    _ ≤ (ε * c₀) * (N : ℝ) ^ d := mul_le_mul_of_nonneg_right hq (by positivity)
    _ ≤ ε * (((N / 3 : ℕ) : ℝ) / N) ^ α * (N : ℝ) ^ d := by gcongr
    _ = ε * ((((N / 3 : ℕ) : ℝ) / N) ^ α * (N : ℝ) ^ d) := by ring

/-- **Joint non-vacuity witness**: explicit sequences `m N = N / 3`, `p N = 1 / 3`,
`a_ap N = N ^ (7 / 4 : ℝ)`, `a_sidon N = N ^ (11 / 4 : ℝ)`, and `δ N = N ^ (-1 / 4 : ℝ)`
simultaneously satisfy all hypotheses and conclusions of all five headline application theorems
(`apHypergraph_uniformDev_tail` for $k = 3$, `apHypergraph_bernoulliDev_tail` for $k = 3$,
`threeAP_bernoulliDev_tail`, `sidonHypergraph_uniformDev_tail`, and
`sidonHypergraph_bernoulliDev_tail`). -/
theorem applications_nonvacuous_witness :
    let m : ℕ → ℕ := fun N ↦ N / 3
    let p : ℕ → unitInterval := fun _ ↦ ⟨1 / 3, by norm_num, by norm_num⟩
    let aAP : ℕ → ℝ := fun N ↦ (N : ℝ) ^ (7 / 4 : ℝ)
    let aSidon : ℕ → ℝ := fun N ↦ (N : ℝ) ^ (11 / 4 : ℝ)
    let δ : ℕ → ℝ := fun N ↦ (N : ℝ) ^ (-1 / 4 : ℝ)
    ((∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformSubsetMeasure (Fin N) (m N)).real
          {B : Set (Fin N) | aAP N ≤ (apHypergraph 3 N).uniformDev (m N) B} =
          Real.exp (-(1 + o N) * (aAP N) ^ 2 / (2 * thetaAP 3 * (1 - (m N : ℝ) / N) *
            ((m N : ℝ) / N) ^ (2 * 3 - 1) * (N : ℝ) ^ 3))) ∧
     (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformSubsetMeasure (Fin N) (m N)).real
          {B : Set (Fin N) | (apHypergraph 3 N).uniformDev (m N) B ≤ -aAP N} =
          Real.exp (-(1 + o N) * (aAP N) ^ 2 / (2 * thetaAP 3 * (1 - (m N : ℝ) / N) *
            ((m N : ℝ) / N) ^ (2 * 3 - 1) * (N : ℝ) ^ 3)))) ∧
    ((∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | δ N * (p N : ℝ) ^ 3 * (apHypergraph 3 N).edgeWeightSum ≤
            (apHypergraph 3 N).bernoulliDev (p N) B} =
          Real.exp (-(1 + o N) * (δ N) ^ 2 * (p N : ℝ) * N /
            (2 * gammaAP 3 * (1 - (p N : ℝ))))) ∧
     (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | (apHypergraph 3 N).bernoulliDev (p N) B ≤
            -(δ N * (p N : ℝ) ^ 3 * (apHypergraph 3 N).edgeWeightSum)} =
          Real.exp (-(1 + o N) * (δ N) ^ 2 * (p N : ℝ) * N /
            (2 * gammaAP 3 * (1 - (p N : ℝ)))))) ∧
    ((∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | δ N * (p N : ℝ) ^ 3 * (N : ℝ) ^ 2 / 4 ≤
            (apHypergraph 3 N).bernoulliDev (p N) B} =
          Real.exp (-(3 + o N) * (δ N) ^ 2 * (p N : ℝ) * N / (56 * (1 - (p N : ℝ))))) ∧
     (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | (apHypergraph 3 N).bernoulliDev (p N) B ≤
            -(δ N * (p N : ℝ) ^ 3 * (N : ℝ) ^ 2 / 4)} =
          Real.exp (-(3 + o N) * (δ N) ^ 2 * (p N : ℝ) * N / (56 * (1 - (p N : ℝ)))))) ∧
    ((∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformSubsetMeasure (Fin N) (m N)).real
          {B : Set (Fin N) | aSidon N ≤ (sidonHypergraph N).uniformDev (m N) B} =
          Real.exp (-(360 + o N) * (aSidon N) ^ 2 /
            ((1 - (m N : ℝ) / N) * ((m N : ℝ) / N) ^ 7 * (N : ℝ) ^ 5))) ∧
     (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformSubsetMeasure (Fin N) (m N)).real
          {B : Set (Fin N) | (sidonHypergraph N).uniformDev (m N) B ≤ -aSidon N} =
          Real.exp (-(360 + o N) * (aSidon N) ^ 2 /
            ((1 - (m N : ℝ) / N) * ((m N : ℝ) / N) ^ 7 * (N : ℝ) ^ 5)))) ∧
    ((∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | δ N * (p N : ℝ) ^ 4 * (sidonHypergraph N).edgeWeightSum ≤
            (sidonHypergraph N).bernoulliDev (p N) B} =
          Real.exp (-(5 + o N) * (δ N) ^ 2 * (p N : ℝ) * N / (162 * (1 - (p N : ℝ))))) ∧
     (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | (sidonHypergraph N).bernoulliDev (p N) B ≤
            -(δ N * (p N : ℝ) ^ 4 * (sidonHypergraph N).edgeWeightSum)} =
          Real.exp (-(5 + o N) * (δ N) ^ 2 * (p N : ℝ) * N / (162 * (1 - (p N : ℝ)))))) := by
  intro m p aAP aSidon δ
  have ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2 :=
    div_three_bounds.mono fun _ h ↦ h.2
  have hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ) := Eventually.of_forall fun _ ↦ by norm_num
  have hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c :=
    ⟨1 / 3, by norm_num, Eventually.of_forall fun _ ↦ le_rfl⟩
  have haAP_pos : ∀ᶠ N : ℕ in atTop, 0 < aAP N :=
    (eventually_ge_atTop 1).mono fun N _ ↦ Real.rpow_pos_of_pos (by positivity) _
  have haSidon_pos : ∀ᶠ N : ℕ in atTop, 0 < aSidon N :=
    (eventually_ge_atTop 1).mono fun N _ ↦ Real.rpow_pos_of_pos (by positivity) _
  have hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N :=
    (eventually_ge_atTop 1).mono fun N _ ↦ Real.rpow_pos_of_pos (by positivity) _
  have haAP_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ (((3 : ℕ) : ℝ) - 1 / 2) *
      (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log N)) =o[atTop] aAP := by
    dsimp only [m, aAP]
    convert isLittleO_uniform_lb (α := ((3 : ℕ) : ℝ) - 1 / 2) (β := 3 / 2) (by norm_num)
      using 2; norm_num
  have haAP_ub : aAP =o[atTop] fun N : ℕ ↦
      ((m N : ℝ) / N) ^ (3 * ((3 : ℕ) : ℝ) / 2 - 1) * (N : ℝ) ^ 2 := by
    dsimp only [m, aAP]
    convert isLittleO_uniform_ub (α := 3 * ((3 : ℕ) : ℝ) / 2 - 1) 2 using 2; norm_num
  have haSidon_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ (7 / 2 : ℝ) * (N : ℝ) ^ (5 / 2 : ℝ) *
      Real.sqrt (Real.log N)) =o[atTop] aSidon := by
    dsimp only [m, aSidon]
    convert isLittleO_uniform_lb (α := 7 / 2) (β := 5 / 2) (by norm_num) using 2; norm_num
  have haSidon_ub : aSidon =o[atTop] fun N : ℕ ↦
      ((m N : ℝ) / N) ^ (17 / 4 : ℝ) * (N : ℝ) ^ 3 := by
    dsimp only [m, aSidon]
    convert isLittleO_uniform_ub (α := 17 / 4) 3 using 2; norm_num
  have hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Asymptotics.isLittleO_iff.mp isLittleO_sqrt_log_rpow_quarter
      (by positivity : 0 < ε / Real.sqrt 3), eventually_ge_atTop 1] with N hlog hN1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hδ0 : 0 < δ N := Real.rpow_pos_of_pos hN_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, abs_of_pos hδ0]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hN_pos _)] at hlog
    have h1 : Real.sqrt (Real.log (N : ℝ) / ((p N : ℝ) * N)) =
        Real.sqrt 3 * (Real.sqrt (Real.log (N : ℝ)) / Real.sqrt (N : ℝ)) := by
      have hpN : (p N : ℝ) * N = N / 3 := by dsimp only [p]; ring
      rw [hpN, show Real.log (N : ℝ) / (N / 3) = 3 * (Real.log (N : ℝ) / N) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_div' _ hN_pos.le]
    have h2 : (N : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (N : ℝ) = δ N := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hN_pos]; dsimp only [δ]; norm_num
    rw [h1]
    calc Real.sqrt 3 * (Real.sqrt (Real.log (N : ℝ)) / Real.sqrt (N : ℝ))
        ≤ Real.sqrt 3 * (ε / Real.sqrt 3 * (N : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (N : ℝ)) := by
          gcongr
      _ = ε * ((N : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (N : ℝ)) := by
          have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hs3]
      _ = ε * δ N := by rw [h2]
  have hδ_ub_ap : δ =o[atTop] fun N : ℕ ↦ (p N : ℝ) ^ (((3 : ℕ) : ℝ) / 2 - 1) := by
    dsimp only [δ, p]
    exact isLittleO_rpow_neg_quarter_const (Real.rpow_pos_of_pos (by norm_num) _)
  have hδ_ub_3 : δ =o[atTop] fun N : ℕ ↦ (p N : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp only [δ, p]
    exact isLittleO_rpow_neg_quarter_const (Real.rpow_pos_of_pos (by norm_num) _)
  have hδ_ub_sidon : δ =o[atTop] fun N : ℕ ↦ (p N : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp only [δ, p]
    exact isLittleO_rpow_neg_quarter_const (Real.rpow_pos_of_pos (by norm_num) _)
  exact ⟨apHypergraph_uniformDev_tail (k := 3) le_rfl m ht_ub aAP haAP_pos haAP_lb haAP_ub,
    apHypergraph_bernoulliDev_tail (k := 3) le_rfl p hp_pos hp_ub δ hδ_pos hδ_lb hδ_ub_ap,
    threeAP_bernoulliDev_tail p hp_pos hp_ub δ hδ_pos hδ_lb hδ_ub_3,
    sidonHypergraph_uniformDev_tail m ht_ub aSidon haSidon_pos haSidon_lb haSidon_ub,
    sidonHypergraph_bernoulliDev_tail p hp_pos hp_ub δ hδ_pos hδ_lb hδ_ub_sidon⟩

end Witness

end Papers.arxiv_2012_09280
