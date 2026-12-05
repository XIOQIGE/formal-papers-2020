module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robi Bhattacharjee, Michal Moshkovitz,
   "No-substitution k-means Clustering with Adversarial Order", arXiv:2012.14512,
   https://arxiv.org/abs/2012.14512. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14512.AlphaKSeq
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for Online No-Substitution k-Means Clustering

This module formalizes Section 5 (`main.tex:603-646`) and the lower-bound theorem from Section 1.2
(`main.tex:207-208`) of Robi Bhattacharjee and Michal Moshkovitz,
*No-substitution k-means Clustering with Adversarial Order* (`arXiv:2012.14512`):

- **Lemma `lem:seq_requirement`** (`main.tex:629-639`):
  - `streaming_expected_centers_ge`: repaired general-dimension statement for
    $(\sqrt{n\alpha / 2}, k)$-sequences in any real inner product space.
  - `streaming_expected_centers_ge_dim_one`: exact $1$-dimensional statement with the literal
    factor $\frac{1}{2}\sqrt{n\alpha}$ in `EuclideanSpace ℝ (Fin 1)`.
  (See `Papers.arxiv_2012_14512.SeqReqCounterexample` for the explicit $\mathbb{R}^3$
  counterexample `counterexample_lem_seq_requirement` showing why the literal factor
  $\frac{1}{2}\sqrt{n\alpha}$ fails for $d \ge 2$.)
- **Theorem `thm:lower_bound`** (`thm_lower_bound`, `main.tex:643-645`): exact literal constant
  $\frac{1}{2}\sqrt{n\alpha}$ holds in all dimensions (since the extracted subsequence length
  satisfies $r \le n / 2$, whence $\sqrt{r\alpha / 2} \le \frac{1}{2}\sqrt{n\alpha}$).
- **Asymptotic Lower Bound** (`lower_bound_asymptotic`, `main.tex:207-208`).
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2012_14512

/-! ### Prefix Cost Lower Bound and Repaired Lemma `lem:seq_requirement` -/

section SeqRequirement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Helper: integrability of the number of selected centers `(alg.selectedCenters ω l).card`
for any `Nodup` stream `l`. -/
private theorem integrable_card_selectedCenters (alg : OnlineClusteringAlg E) {l : List E}
    (hl : l.Nodup) :
    Integrable (fun ω : alg.Ω ↦ ((alg.selectedCenters ω l).card : ℝ)) alg.μ := by
  classical
  have hEq : (fun ω : alg.Ω ↦ ((alg.selectedCenters ω l).card : ℝ)) =
      fun ω ↦ ∑ t : Fin l.length,
        if alg.select ω (l.take (t.val + 1)) = true then (1 : ℝ) else 0 := by
    ext ω
    rw [alg.card_selectedCenters_eq_of_nodup ω hl, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  rw [hEq]
  have hsum : ∀ s : Finset (Fin l.length),
      Integrable (fun ω : alg.Ω ↦ ∑ t ∈ s,
        if alg.select ω (l.take (t.val + 1)) = true then (1 : ℝ) else 0) alg.μ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a s ha ih =>
      have hterm : Integrable (fun ω : alg.Ω ↦
          if alg.select ω (l.take (a.val + 1)) = true then (1 : ℝ) else 0) alg.μ := by
        have hind : (fun ω : alg.Ω ↦
            if alg.select ω (l.take (a.val + 1)) = true then (1 : ℝ) else 0) =
            Set.indicator {ω | alg.select ω (l.take (a.val + 1)) = true} (fun _ ↦ (1 : ℝ)) := by
          ext ω; simp [Set.indicator_apply]
        rw [hind]
        exact (integrable_const (1 : ℝ)).indicator
          (alg.measurable_select _ (MeasurableSet.singleton true))
      have heq' : (fun ω : alg.Ω ↦ ∑ t ∈ insert a s,
          if alg.select ω (l.take (t.val + 1)) = true then (1 : ℝ) else 0) =
          (fun ω ↦ (if alg.select ω (l.take (a.val + 1)) = true then (1 : ℝ) else 0) +
            ∑ t ∈ s, if alg.select ω (l.take (t.val + 1)) = true then (1 : ℝ) else 0) := by
        ext ω; exact Finset.sum_insert ha
      rw [heq']
      exact hterm.add ih
  exact hsum Finset.univ

omit [InnerProductSpace ℝ E] in
/-- Helper: given any real inner product space `E`, `2 ≤ k`, `0 < α`, and a sequence
`x : Fin n → E` such that at every step `0 < m.val`,
`α * optKMeansCost k (listToFinset ((List.ofFn x).take (m + 1))) < seqMinDist x m ^ 2`,
any `α`-approximation online no-substitution streaming algorithm selects at least `0.9 * n`
centers in expectation on `List.ofFn x`. -/
private theorem streaming_expected_centers_ge_of_opt_lt {k n : ℕ} {α : ℝ}
    {x : Fin n → E} (hinj : Function.Injective x)
    (hopt_lt : ∀ m : Fin n, 0 < m.val →
      α * optKMeansCost k (listToFinset ((List.ofFn x).take (m.val + 1))) <
        seqMinDist x m ^ 2)
    (alg : OnlineClusteringAlg E) (happrox : IsAlphaApproxAlg alg k α) :
    (9 / 10 : ℝ) * (n : ℝ) ≤
      ∫ ω, ((alg.selectedCenters ω (List.ofFn x)).card : ℝ) ∂alg.μ := by
  classical
  let l : List E := List.ofFn x
  have hlen : l.length = n := List.length_ofFn
  have hnodup : l.Nodup := (List.nodup_ofFn).2 hinj
  -- For each `m : Fin n`, show `alg.μ {ω | alg.select ω (l.take (m + 1)) = true} ≥ 9 / 10`.
  have hstep_prob : ∀ m : Fin n,
      (9 / 10 : ℝ≥0∞) ≤ alg.μ {ω | alg.select ω (l.take (m.val + 1)) = true} := by
    intro m
    let lm : List E := l.take (m.val + 1)
    have hlm_len : lm.length = m.val + 1 := by
      simp only [lm, List.length_take, hlen]
      omega
    have hlm_ne : lm ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [hlm_len, List.length_nil] at this
      omega
    have hlm_nodup : lm.Nodup := hnodup.take
    have happ := isAlphaApproxAlg_iff.1 happrox lm hlm_ne hlm_nodup
    refine happ.trans (measure_mono ?_)
    intro ω hω
    rcases hω with ⟨hne, hcost⟩
    change alg.select ω lm = true
    by_contra hnot
    have hfalse : alg.select ω lm = false := by cases h : alg.select ω lm <;> simp_all
    rcases eq_or_lt_of_le (Nat.zero_le m.val) with hm0 | hm_pos
    · -- At `m = 0`, `lm` has length `1`, so `alg.select ω lm = false` leaves `selectedCenters = ∅`.
      obtain ⟨c, hc⟩ := hne
      rcases (alg.mem_selectedCenters_iff ω lm c).1 hc with ⟨t, ht_sel, _⟩
      have ht0 : t.val = 0 := by omega
      have htake : lm.take (t.val + 1) = lm := by
        rw [ht0, List.take_of_length_le (by omega)]
      rw [htake, hfalse] at ht_sel
      exact Bool.noConfusion ht_sel
    · -- For `m > 0`, every selected center in `alg.selectedCenters ω lm` is `x i` with `i < m`.
      have hxm_mem : x m ∈ listToFinset lm := by
        rw [mem_listToFinset_iff]
        have hm_lt : m.val < lm.length := by omega
        have hget : lm[m.val]'hm_lt = x m := by
          simp [lm, l]
        rw [← hget]
        exact List.getElem_mem hm_lt
      have hall_earlier : ∀ c ∈ alg.selectedCenters ω lm,
          seqMinDist x m ^ 2 ≤ dist (x m) c ^ 2 := by
        intro c hc
        rcases (alg.mem_selectedCenters_iff ω lm c).1 hc with ⟨t, ht_sel, rfl⟩
        have ht_ne_m : t.val ≠ m.val := by
          intro htm
          have htake : lm.take (t.val + 1) = lm := by
            rw [htm, List.take_of_length_le (by omega)]
          rw [htake, hfalse] at ht_sel
          exact Bool.noConfusion ht_sel
        have ht_lt_m : t.val < m.val := by omega
        have hget : lm[t] = x ⟨t.val, lt_trans ht_lt_m m.isLt⟩ := by
          simp [lm, l]
        rw [hget, dist_comm]
        exact pow_le_pow_left₀ (seqMinDist_nonneg x m)
          (seqMinDist_le x (i := ⟨t.val, lt_trans ht_lt_m m.isLt⟩) (j := m) ht_lt_m) 2
      obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := exists_mem_eq_sInf_dist_sq hne (x m)
      have hcost_ge :
          seqMinDist x m ^ 2 ≤ centersCost (listToFinset lm) (alg.selectedCenters ω lm) := by
        rw [centersCost_eq_sum]
        have hsingle : sInf ((fun c ↦ dist (x m) c ^ 2) '' (alg.selectedCenters ω lm : Set E)) ≤
            ∑ y ∈ listToFinset lm,
              sInf ((fun c ↦ dist y c ^ 2) '' (alg.selectedCenters ω lm : Set E)) := by
          apply Finset.single_le_sum
            (f := fun y ↦ sInf ((fun c ↦ dist y c ^ 2) '' (alg.selectedCenters ω lm : Set E)))
          · intro y _
            exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _
          · exact hxm_mem
        rw [← hc₀_eq] at hsingle
        exact (hall_earlier c₀ hc₀_mem).trans hsingle
      have hlt := hopt_lt m hm_pos
      linarith
  -- Expand `(alg.selectedCenters ω l).card` as a sum of measurable indicators over `Fin n`.
  have hcard_eq : ∀ ω : alg.Ω,
      ((alg.selectedCenters ω l).card : ℝ) =
        ∑ m : Fin n, if alg.select ω (l.take (m.val + 1)) = true then (1 : ℝ) else 0 := by
    intro ω
    rw [alg.card_selectedCenters_eq_of_nodup ω hnodup, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_equiv (finCongr hlen) (fun _ ↦ by simp) fun t _ ↦ ?_
    simp only [finCongr_apply, Fin.val_cast]
    split_ifs <;> simp
  change (9 / 10 : ℝ) * (n : ℝ) ≤ ∫ ω, ((alg.selectedCenters ω l).card : ℝ) ∂alg.μ
  simp_rw [hcard_eq]
  have hint_m : ∀ m : Fin n,
      Integrable (fun ω : alg.Ω ↦
        if alg.select ω (l.take (m.val + 1)) = true then (1 : ℝ) else 0) alg.μ := by
    intro m
    have hind : (fun ω : alg.Ω ↦
        if alg.select ω (l.take (m.val + 1)) = true then (1 : ℝ) else 0) =
        Set.indicator {ω | alg.select ω (l.take (m.val + 1)) = true} (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [Set.indicator_apply]
    rw [hind]
    exact (integrable_const (1 : ℝ)).indicator
      (alg.measurable_select (l.take (m.val + 1)) (MeasurableSet.singleton true))
  have hint_sum : ∀ s : Finset (Fin n),
      Integrable (fun ω : alg.Ω ↦ ∑ m ∈ s,
        if alg.select ω (l.take (m.val + 1)) = true then (1 : ℝ) else 0) alg.μ ∧
      ∫ ω, (∑ m ∈ s, if alg.select ω (l.take (m.val + 1)) = true then (1 : ℝ) else 0) ∂alg.μ =
        ∑ m ∈ s, ∫ ω, (if alg.select ω (l.take (m.val + 1)) = true then (1 : ℝ) else 0) ∂alg.μ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a s ha ih =>
      have heq' : (fun ω : alg.Ω ↦ ∑ m ∈ insert a s,
          if alg.select ω (l.take (m.val + 1)) = true then (1 : ℝ) else 0) =
          (fun ω ↦ (if alg.select ω (l.take (a.val + 1)) = true then (1 : ℝ) else 0) +
            ∑ m ∈ s, if alg.select ω (l.take (m.val + 1)) = true then (1 : ℝ) else 0) := by
        ext ω; exact Finset.sum_insert ha
      rw [heq', Finset.sum_insert ha]
      exact ⟨(hint_m a).add ih.1, by rw [integral_add (hint_m a) ih.1, ih.2]⟩
  rw [(hint_sum Finset.univ).2]
  calc (9 / 10 : ℝ) * (n : ℝ)
      = ∑ _m : Fin n, (9 / 10 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ m : Fin n,
          ∫ ω, (if alg.select ω (l.take (m.val + 1)) = true then (1 : ℝ) else 0) ∂alg.μ := by
        apply Finset.sum_le_sum
        intro m _
        have hind : (fun ω : alg.Ω ↦
            if alg.select ω (l.take (m.val + 1)) = true then (1 : ℝ) else 0) =
            Set.indicator {ω | alg.select ω (l.take (m.val + 1)) = true} (fun _ ↦ (1 : ℝ)) := by
          ext ω
          simp [Set.indicator_apply]
        have hmeas : MeasurableSet {ω : alg.Ω | alg.select ω (l.take (m.val + 1)) = true} :=
          alg.measurable_select (l.take (m.val + 1)) (MeasurableSet.singleton true)
        rw [hind, integral_indicator_const _ hmeas, smul_eq_mul, mul_one, Measure.real]
        have hmeas_ne : alg.μ {ω | alg.select ω (l.take (m.val + 1)) = true} ≠ ⊤ :=
          measure_ne_top _ _
        have htr := ENNReal.toReal_mono hmeas_ne (hstep_prob m)
        have h910R : (9 / 10 : ℝ≥0∞).toReal = (9 / 10 : ℝ) := by
          rw [ENNReal.toReal_div]
          norm_num
        linarith

/-- Helper: building a `k`-clustering of `listToFinset ((List.ofFn x).take (m + 1))` by placing
`x m` in its own singleton cluster and using an optimal `(k - 1)`-partition `P` of `seqPrefix x m`
for the remaining `k - 1` clusters. -/
private theorem optKMeansCost_take_le_sum_oneMeansCost {k n : ℕ} (hk : 2 ≤ k)
    {x : Fin n → E} (hinj : Function.Injective x) (m : Fin n)
    (P : KPartition (k - 1) (seqPrefix x m)) :
    optKMeansCost k (listToFinset ((List.ofFn x).take (m.val + 1))) ≤
      ∑ r : Fin (k - 1), oneMeansCost (P.clusters r) := by
  classical
  let Xm := listToFinset ((List.ofFn x).take (m.val + 1))
  have hXm_eq : ∀ y : E, y ∈ Xm ↔ y = x m ∨ y ∈ seqPrefix x m := by
    intro y
    rw [mem_listToFinset_iff, mem_seqPrefix_iff]
    constructor
    · intro hy
      rcases List.mem_iff_getElem.1 hy with ⟨idx, hidx, hget⟩
      have hidx_le : idx < m.val + 1 := by
        have hlen : ((List.ofFn x).take (m.val + 1)).length = m.val + 1 := by
          simp only [List.length_take, List.length_ofFn]
          omega
        omega
      have hxget : x ⟨idx, by omega⟩ = y := by
        simpa [List.getElem_take] using hget
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hidx_le) with rfl | hlt
      · exact Or.inl hxget.symm
      · exact Or.inr ⟨⟨idx, by omega⟩, hlt, hxget⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · have hlen : m.val < ((List.ofFn x).take (m.val + 1)).length := by
          simp only [List.length_take, List.length_ofFn]
          omega
        have hget : ((List.ofFn x).take (m.val + 1))[m.val]'hlen = x m := by simp
        rw [← hget]
        exact List.getElem_mem hlen
      · have hlen : i.val < ((List.ofFn x).take (m.val + 1)).length := by
          simp only [List.length_take, List.length_ofFn]
          omega
        have hget : ((List.ofFn x).take (m.val + 1))[i.val]'hlen = x i := by simp
        rw [← hget]
        exact List.getElem_mem hlen
  have hxm_not_pref : x m ∉ seqPrefix x m := by
    rw [mem_seqPrefix_iff]
    rintro ⟨i, hi, hxi⟩
    exact absurd (hinj hxi) (Fin.ne_of_lt hi)
  let Cl : KClustering k Xm :=
    { clusters := fun i ↦ if h : i.val < k - 1 then P.clusters ⟨i.val, h⟩ else {x m}
      centers := fun i ↦ if h : i.val < k - 1 then clusterMean (P.clusters ⟨i.val, h⟩) else x m
      pairwise_disjoint := fun i j hij ↦ by
        dsimp only
        by_cases hi : i.val < k - 1 <;> by_cases hj : j.val < k - 1
        · simp only [hi, hj, ↓reduceDIte]
          exact P.pairwise_disjoint fun heq ↦
            hij (Fin.ext (congrArg (Fin.val : Fin (k - 1) → ℕ) heq))
        · simp only [hi, hj, ↓reduceDIte, Finset.disjoint_singleton_right]
          exact fun hmem ↦ hxm_not_pref (P.cluster_subset _ hmem)
        · simp only [hi, hj, ↓reduceDIte, Finset.disjoint_singleton_left]
          exact fun hmem ↦ hxm_not_pref (P.cluster_subset _ hmem)
        · exact absurd (Fin.ext (by omega)) hij
      mem_iff := fun y ↦ by
        rw [hXm_eq]
        constructor
        · rintro (rfl | hy)
          · exact ⟨⟨k - 1, by omega⟩, by simp⟩
          · obtain ⟨r, hr⟩ := (P.mem_iff y).1 hy
            refine ⟨⟨r.val, by omega⟩, ?_⟩
            simp [r.isLt, hr]
        · rintro ⟨i, hi⟩
          by_cases h : i.val < k - 1
          · simp only [h, ↓reduceDIte] at hi
            exact Or.inr (P.cluster_subset _ hi)
          · simp only [h, ↓reduceDIte, Finset.mem_singleton] at hi
            exact Or.inl hi }
  have hcost : clusteringCost Cl = ∑ r : Fin (k - 1), oneMeansCost (P.clusters r) := by
    rw [clusteringCost_eq_sum]
    have hsplit : ∑ i : Fin k, pointCost (Cl.clusters i) (Cl.centers i) =
        (∑ r : Fin (k - 1),
            pointCost (Cl.clusters ⟨r.val, by omega⟩) (Cl.centers ⟨r.val, by omega⟩)) +
          pointCost (Cl.clusters ⟨k - 1, by omega⟩) (Cl.centers ⟨k - 1, by omega⟩) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      let e : Fin k ≃ Fin ((k - 1) + 1) := finCongr hk_eq
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc]
      rfl
    rw [hsplit]
    have hlast : pointCost (Cl.clusters ⟨k - 1, by omega⟩) (Cl.centers ⟨k - 1, by omega⟩) = 0 := by
      simp [Cl]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Cl, r.isLt, oneMeansCost_eq_pointCost]
  exact hcost ▸ optKMeansCost_le Cl

/-- **Repaired Lemma `lem:seq_requirement` (all dimensions)** (`main.tex:629-639`):
if `x : Fin n → E` is a `(√(n * α / 2), k)`-sequence (`2 ≤ k`, `0 < α`) in any real inner product
space `E`, then every `α`-approximation online no-substitution streaming algorithm selects at least
`0.9 * n` centers in expectation on `List.ofFn x`. -/
theorem streaming_expected_centers_ge {k n : ℕ} {α : ℝ} (hk : 2 ≤ k) (hα : 0 < α)
    {x : Fin n → E} (hx : IsAlphaKSeq (Real.sqrt ((n : ℝ) * α / 2)) k x)
    (alg : OnlineClusteringAlg E) (happrox : IsAlphaApproxAlg alg k α) :
    (9 / 10 : ℝ) * (n : ℝ) ≤
      ∫ ω, ((alg.selectedCenters ω (List.ofFn x)).card : ℝ) ∂alg.μ := by
  have hinj : Function.Injective x := hx.injective (Real.sqrt_nonneg _)
  apply streaming_expected_centers_ge_of_opt_lt hinj _ alg happrox
  intro m hm_pos
  obtain ⟨P, hP⟩ := exists_opt_kPartition (by omega : 0 < k - 1) (seqPrefix x m)
  set D := ellDiam (k - 1) (seqPrefix x m)
  have hD_nonneg : 0 ≤ D := ellDiam_nonneg _ _
  have hcost_le : optKMeansCost k (listToFinset ((List.ofFn x).take (m.val + 1))) ≤
      (m.val : ℝ) / 2 * D ^ 2 := by
    calc optKMeansCost k (listToFinset ((List.ofFn x).take (m.val + 1)))
        ≤ ∑ r : Fin (k - 1), oneMeansCost (P.clusters r) :=
          optKMeansCost_take_le_sum_oneMeansCost hk hinj m P
      _ ≤ ∑ r : Fin (k - 1), ((P.clusters r).card : ℝ) / 2 * D ^ 2 := by
          apply Finset.sum_le_sum
          intro r _
          have hd_le : Metric.diam (P.clusters r : Set E) ≤ D := by
            rw [← hP]
            exact diam_cluster_le_partitionDiam P r
          have hsq : Metric.diam (P.clusters r : Set E) ^ 2 ≤ D ^ 2 :=
            pow_le_pow_left₀ Metric.diam_nonneg hd_le 2
          exact (oneMeansCost_le_card_div_two_mul_diam_sq (P.clusters r)).trans
            (mul_le_mul_of_nonneg_left hsq (by positivity))
      _ = ((∑ r : Fin (k - 1), (P.clusters r).card : ℕ) : ℝ) / 2 * D ^ 2 := by
          push_cast
          rw [← Finset.sum_mul, ← Finset.sum_div]
      _ = ((seqPrefix x m).card : ℝ) / 2 * D ^ 2 := by rw [P.sum_card]
      _ ≤ (m.val : ℝ) / 2 * D ^ 2 := by
          have hc : ((seqPrefix x m).card : ℝ) ≤ (m.val : ℝ) := by
            exact_mod_cast card_seqPrefix_le x m
          have hhalf : 0 ≤ D ^ 2 / 2 := by positivity
          nlinarith
  have hstrict : Real.sqrt ((n : ℝ) * α / 2) * D < seqMinDist x m :=
    mul_ellDiam_lt_seqMinDist hx hm_pos
  have hsq_lt : ((n : ℝ) * α / 2) * D ^ 2 < seqMinDist x m ^ 2 := by
    have h0 : 0 ≤ Real.sqrt ((n : ℝ) * α / 2) * D := mul_nonneg (Real.sqrt_nonneg _) hD_nonneg
    have hpow : (Real.sqrt ((n : ℝ) * α / 2) * D) ^ 2 < seqMinDist x m ^ 2 :=
      pow_lt_pow_left₀ hstrict h0 two_ne_zero
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hpow
    exact hpow
  have hm_le_n : (m.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt m.isLt
  calc α * optKMeansCost k (listToFinset ((List.ofFn x).take (m.val + 1)))
      ≤ α * ((m.val : ℝ) / 2 * D ^ 2) := mul_le_mul_of_nonneg_left hcost_le hα.le
    _ = ((m.val : ℝ) * α / 2) * D ^ 2 := by ring
    _ ≤ ((n : ℝ) * α / 2) * D ^ 2 := by
        have : (m.val : ℝ) * α / 2 ≤ (n : ℝ) * α / 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right this (sq_nonneg D)
    _ < seqMinDist x m ^ 2 := hsq_lt

/-- **Exact 1D Lemma `lem:seq_requirement`** (`main.tex:629-639`):
in `EuclideanSpace ℝ (Fin 1)`, the literal factor `(1 / 2) * √(n * α)` suffices for every
`α`-approximation online streaming algorithm to select at least `0.9 * n` centers in expectation.
-/
theorem streaming_expected_centers_ge_dim_one {k n : ℕ} {α : ℝ} (hk : 2 ≤ k) (hα : 0 < α)
    {x : Fin n → EuclideanSpace ℝ (Fin 1)}
    (hx : IsAlphaKSeq ((1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * α)) k x)
    (alg : OnlineClusteringAlg (EuclideanSpace ℝ (Fin 1)))
    (happrox : IsAlphaApproxAlg alg k α) :
    (9 / 10 : ℝ) * (n : ℝ) ≤
      ∫ ω, ((alg.selectedCenters ω (List.ofFn x)).card : ℝ) ∂alg.μ := by
  have hinj : Function.Injective x := hx.injective (by positivity)
  apply streaming_expected_centers_ge_of_opt_lt hinj _ alg happrox
  intro m hm_pos
  obtain ⟨P, hP⟩ := exists_opt_kPartition (by omega : 0 < k - 1) (seqPrefix x m)
  set D := ellDiam (k - 1) (seqPrefix x m)
  have hD_nonneg : 0 ≤ D := ellDiam_nonneg _ _
  have hcost_le : optKMeansCost k (listToFinset ((List.ofFn x).take (m.val + 1))) ≤
      (m.val : ℝ) / 4 * D ^ 2 := by
    calc optKMeansCost k (listToFinset ((List.ofFn x).take (m.val + 1)))
        ≤ ∑ r : Fin (k - 1), oneMeansCost (P.clusters r) :=
          optKMeansCost_take_le_sum_oneMeansCost hk hinj m P
      _ ≤ ∑ r : Fin (k - 1), ((P.clusters r).card : ℝ) / 4 * D ^ 2 := by
          apply Finset.sum_le_sum
          intro r _
          have hd_le : Metric.diam (P.clusters r : Set (EuclideanSpace ℝ (Fin 1))) ≤ D := by
            rw [← hP]
            exact diam_cluster_le_partitionDiam P r
          have hsq : Metric.diam (P.clusters r : Set (EuclideanSpace ℝ (Fin 1))) ^ 2 ≤ D ^ 2 :=
            pow_le_pow_left₀ Metric.diam_nonneg hd_le 2
          exact (oneMeansCost_le_card_div_four_mul_diam_sq_dim_one (P.clusters r)).trans
            (mul_le_mul_of_nonneg_left hsq (by positivity))
      _ = ((∑ r : Fin (k - 1), (P.clusters r).card : ℕ) : ℝ) / 4 * D ^ 2 := by
          push_cast
          rw [← Finset.sum_mul, ← Finset.sum_div]
      _ = ((seqPrefix x m).card : ℝ) / 4 * D ^ 2 := by rw [P.sum_card]
      _ ≤ (m.val : ℝ) / 4 * D ^ 2 := by
          have hc : ((seqPrefix x m).card : ℝ) ≤ (m.val : ℝ) := by
            exact_mod_cast card_seqPrefix_le x m
          have hq : 0 ≤ D ^ 2 / 4 := by positivity
          nlinarith
  have hstrict : ((1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * α)) * D < seqMinDist x m :=
    mul_ellDiam_lt_seqMinDist hx hm_pos
  have hsq_lt : ((n : ℝ) * α / 4) * D ^ 2 < seqMinDist x m ^ 2 := by
    have h0 : 0 ≤ ((1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * α)) * D := by positivity
    have hpow : (((1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * α)) * D) ^ 2 < seqMinDist x m ^ 2 :=
      pow_lt_pow_left₀ hstrict h0 two_ne_zero
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hpow
    linarith
  have hm_le_n : (m.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt m.isLt
  calc α * optKMeansCost k (listToFinset ((List.ofFn x).take (m.val + 1)))
      ≤ α * ((m.val : ℝ) / 4 * D ^ 2) := mul_le_mul_of_nonneg_left hcost_le hα.le
    _ = ((m.val : ℝ) * α / 4) * D ^ 2 := by ring
    _ ≤ ((n : ℝ) * α / 4) * D ^ 2 := by
        have : (m.val : ℝ) * α / 4 ≤ (n : ℝ) * α / 4 := by nlinarith
        exact mul_le_mul_of_nonneg_right this (sq_nonneg D)
    _ < seqMinDist x m ^ 2 := hsq_lt

/-! ### Theorem `thm:lower_bound` (Exact Literal Constant, `main.tex:643-645`) -/

/-- **Theorem `thm:lower_bound`** (`main.tex:643-645`):
for any finite dataset `X` in a real inner product space `E`, `2 ≤ k`, and `1 ≤ α` with
`16 < X.card * α` (so `2 < (1 / 2) * √(n * α)`), there exists an ordering `ord` of `X` such that
every `α`-approximation online no-substitution streaming algorithm selects at least
`0.9 * ⌊OC_k(X) / (k * ⌈log_2 ((1 / 2) * √(n * α))⌉)⌋` points in expectation.

Even though Lemma `lem:seq_requirement` requires factor `√(r * α / 2)` on a sequence of length `r`
in dimensions `d ≥ 2`, the extracted subsequence has length `r ≤ n / 2`, so
`√(r * α / 2) ≤ (1 / 2) * √(n * α)`, recovering the exact literal theorem statement. -/
theorem thm_lower_bound {k : ℕ} {α : ℝ} (hk : 2 ≤ k) (hα : 1 ≤ α)
    (X : Finset E) (hbig : 16 < (X.card : ℝ) * α) :
    ∃ ord : List E, ord.Nodup ∧ listToFinset ord = X ∧
      ∀ alg : OnlineClusteringAlg E, IsAlphaApproxAlg alg k α →
        (9 / 10 : ℝ) *
          (Nat.floor ((onlineCenterMeasure k X : ℝ) /
            ((k : ℝ) *
              (Nat.ceil (Real.logb 2 ((1 / 2 : ℝ) * Real.sqrt ((X.card : ℝ) * α))) : ℝ))) : ℝ) ≤
          ∫ ω, ((alg.selectedCenters ω ord).card : ℝ) ∂alg.μ := by
  classical
  let β : ℝ := (1 / 2 : ℝ) * Real.sqrt ((X.card : ℝ) * α)
  have hβ_gt_two : 2 < β := by
    have h4 : (4 : ℝ) < Real.sqrt ((X.card : ℝ) * α) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    change 2 < (1 / 2 : ℝ) * Real.sqrt ((X.card : ℝ) * α)
    linarith
  obtain ⟨seq, hseq_mem, hseq_is⟩ := exists_max_two_k_seq k X
  obtain ⟨r, sub, hsub_mono, hr_eq, hsub_seq⟩ :=
    exists_beta_subseq_ceil (by norm_num : (1 : ℝ) < 2) hβ_gt_two hk hseq_is
  let y : Fin r → E := seq ∘ sub
  have hy_inj : Function.Injective y := hsub_seq.injective (by linarith)
  have hy_mem : ∀ j : Fin r, y j ∈ X := fun j ↦ hseq_mem (sub j)
  -- `r ≤ X.card / 2`, hence `√(r * α / 2) ≤ β`.
  have hr_le_half : (r : ℝ) ≤ (X.card : ℝ) / 2 := by
    rw [hr_eq]
    have hlog_gt1 : 1 < Real.logb 2 β := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ < Real.logb 2 β := Real.logb_lt_logb (by norm_num) (by norm_num) hβ_gt_two
    have hceil_ge2 : (2 : ℝ) ≤ (Nat.ceil (Real.logb 2 β) : ℝ) := by
      have : (1 : ℝ) < (Nat.ceil (Real.logb 2 β) : ℝ) := lt_of_lt_of_le hlog_gt1 (Nat.le_ceil _)
      have : 1 < Nat.ceil (Real.logb 2 β) := by exact_mod_cast this
      exact_mod_cast (show 2 ≤ Nat.ceil (Real.logb 2 β) by omega)
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hoc_le : (onlineCenterMeasure k X : ℝ) ≤ (X.card : ℝ) := by
      exact_mod_cast onlineCenterMeasure_le_card k X
    have hden_ge4 : (4 : ℝ) ≤ (k : ℝ) * (Nat.ceil (Real.logb 2 β) : ℝ) := by nlinarith
    calc (Nat.floor ((onlineCenterMeasure k X : ℝ) /
            ((k : ℝ) * (Nat.ceil (Real.logb 2 β) : ℝ))) : ℝ)
        ≤ (onlineCenterMeasure k X : ℝ) / ((k : ℝ) * (Nat.ceil (Real.logb 2 β) : ℝ)) :=
          Nat.floor_le (by positivity)
      _ ≤ (X.card : ℝ) / 4 := by
          calc (onlineCenterMeasure k X : ℝ) / ((k : ℝ) * (Nat.ceil (Real.logb 2 β) : ℝ))
              ≤ (X.card : ℝ) / ((k : ℝ) * (Nat.ceil (Real.logb 2 β) : ℝ)) :=
                div_le_div_of_nonneg_right hoc_le (by positivity)
            _ ≤ (X.card : ℝ) / 4 :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hden_ge4
      _ ≤ (X.card : ℝ) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) X.card]
  have hsqrt_le_β : Real.sqrt ((r : ℝ) * α / 2) ≤ β := by
    have h1 : (r : ℝ) * α / 2 ≤ ((X.card : ℝ) * α) / 4 := by nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt (((X.card : ℝ) * α) / 4) = β := by
      rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      change Real.sqrt ((X.card : ℝ) * α) / 2 = (1 / 2 : ℝ) * Real.sqrt ((X.card : ℝ) * α)
      ring
    linarith
  have hy_repaired : IsAlphaKSeq (Real.sqrt ((r : ℝ) * α / 2)) k y :=
    hsub_seq.mono_factor hsqrt_le_β
  -- Build the full ordering `ord = List.ofFn y ++ rem`, where `rem` lists `X \ image y`.
  let prefixList : List E := List.ofFn y
  let remSet : Finset E := X \ Finset.univ.image y
  let remList : List E := remSet.toList
  let ord : List E := prefixList ++ remList
  have hpref_nodup : prefixList.Nodup := (List.nodup_ofFn).2 hy_inj
  have hrem_nodup : remList.Nodup := Finset.nodup_toList remSet
  have hdisj_lists : ∀ a ∈ prefixList, ∀ b ∈ remList, a ≠ b := by
    intro a ha b hb hab
    subst hab
    rw [List.mem_ofFn] at ha
    rcases ha with ⟨j, rfl⟩
    have hmem : y j ∈ remSet := Finset.mem_toList.1 hb
    exact (Finset.mem_sdiff.1 hmem).2 (Finset.mem_image_of_mem y (Finset.mem_univ j))
  have hord_nodup : ord.Nodup := List.nodup_append.2 ⟨hpref_nodup, hrem_nodup, hdisj_lists⟩
  have hord_set : listToFinset ord = X := by
    ext u
    rw [mem_listToFinset_iff]
    simp only [ord, List.mem_append, prefixList, List.mem_ofFn, remList, Finset.mem_toList, remSet,
      Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨j, rfl⟩ | ⟨huX, _⟩)
      · exact hy_mem j
      · exact huX
    · intro huX
      by_cases hex : ∃ j : Fin r, y j = u
      · exact Or.inl hex
      · exact Or.inr ⟨huX, hex⟩
  refine ⟨ord, hord_nodup, hord_set, ?_⟩
  intro alg happrox
  rw [← hr_eq]
  have hpref_bound := streaming_expected_centers_ge hk (by linarith) hy_repaired alg happrox
  -- Since `prefixList` is a prefix of `ord`, `selectedCenters` is monotone.
  have hcard_mono : ∀ ω : alg.Ω,
      ((alg.selectedCenters ω prefixList).card : ℝ) ≤
        ((alg.selectedCenters ω ord).card : ℝ) := by
    intro ω
    have hsub_fin : alg.selectedCenters ω prefixList ⊆ alg.selectedCenters ω ord := by
      intro c hc
      rcases (alg.mem_selectedCenters_iff ω prefixList c).1 hc with ⟨t, hsel, rfl⟩
      rw [alg.mem_selectedCenters_iff]
      have ht_lt : t.val < ord.length := lt_of_lt_of_le t.isLt (by simp [ord])
      refine ⟨⟨t.val, ht_lt⟩, ?_, ?_⟩
      · have htake : ord.take (t.val + 1) = prefixList.take (t.val + 1) :=
          List.take_append_of_le_length t.isLt
        rwa [htake]
      · exact List.getElem_append_left t.isLt
    exact_mod_cast Finset.card_le_card hsub_fin
  have hint_pref := integrable_card_selectedCenters alg hpref_nodup
  have hint_ord := integrable_card_selectedCenters alg hord_nodup
  exact hpref_bound.trans (integral_mono hint_pref hint_ord hcard_mono)

/-- **Asymptotic Lower Bound Theorem** (`main.tex:207-208`):
there is a universal constant `c > 0` (namely `c = 1 / 40`) such that for any nonempty finite set
`X`, `2 ≤ k`, and `1 ≤ α` with `2 ≤ X.card * α`, there exists an ordering `ord` of `X` on which
every `α`-approximation online no-substitution streaming algorithm selects at least
`c * OC_k(X) / (k * log_2 (n * α))` points in expectation. -/
theorem lower_bound_asymptotic {k : ℕ} {α : ℝ} (hk : 2 ≤ k) (hα : 1 ≤ α)
    (X : Finset E) (hX : X.Nonempty) (hna : 2 ≤ (X.card : ℝ) * α) :
    ∃ ord : List E, ord.Nodup ∧ listToFinset ord = X ∧
      ∀ alg : OnlineClusteringAlg E, IsAlphaApproxAlg alg k α →
        (1 / 40 : ℝ) * ((onlineCenterMeasure k X : ℝ) /
          ((k : ℝ) * Real.logb 2 ((X.card : ℝ) * α))) ≤
          ∫ ω, ((alg.selectedCenters ω ord).card : ℝ) ∂alg.μ := by
  classical
  have hlog_ge1 : 1 ≤ Real.logb 2 ((X.card : ℝ) * α) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hna
  have hden_pos : 0 < (k : ℝ) * Real.logb 2 ((X.card : ℝ) * α) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    positivity
  -- Any nonempty ordering already forces `≥ 9 / 10` expected centers (from the first point!).
  have hge_point9 : ∀ (ord : List E), ord.Nodup → ord ≠ [] →
      ∀ alg : OnlineClusteringAlg E, IsAlphaApproxAlg alg k α →
        (9 / 10 : ℝ) ≤ ∫ ω, ((alg.selectedCenters ω ord).card : ℝ) ∂alg.μ := by
    intro ord hnodup hne alg happrox
    let x0 : Fin 1 → E := fun _ ↦ ord[0]'(List.length_pos_of_ne_nil hne)
    have hx0_inj : Function.Injective x0 := fun a b _ ↦ Subsingleton.elim a b
    have hpref_bound : (9 / 10 : ℝ) ≤
        ∫ ω, ((alg.selectedCenters ω (List.ofFn x0)).card : ℝ) ∂alg.μ := by
      simpa using streaming_expected_centers_ge_of_opt_lt hx0_inj
        (fun m hm ↦ by omega) alg happrox
    have hofFn_eq : List.ofFn x0 = ord.take 1 := by
      cases ord with
      | nil => exact absurd rfl hne
      | cons a tl => simp [x0]
    have hmono : ∀ ω : alg.Ω,
        ((alg.selectedCenters ω (List.ofFn x0)).card : ℝ) ≤
          ((alg.selectedCenters ω ord).card : ℝ) := by
      intro ω
      have hsub : alg.selectedCenters ω (List.ofFn x0) ⊆ alg.selectedCenters ω ord := by
        intro c hc
        rcases (alg.mem_selectedCenters_iff ω (List.ofFn x0) c).1 hc with ⟨t, hsel, rfl⟩
        have hlen1 : (List.ofFn x0).length = 1 := List.length_ofFn
        have ht0 : t.val = 0 := by omega
        rw [alg.mem_selectedCenters_iff]
        refine ⟨⟨0, List.length_pos_of_ne_nil hne⟩, ?_, ?_⟩
        · have h1 : (List.ofFn x0).take (t.val + 1) = ord.take 1 := by
            rw [ht0, hofFn_eq, List.take_take, Nat.min_self]
          rw [h1] at hsel
          exact hsel
        · simp [x0, ht0]
      exact_mod_cast Finset.card_le_card hsub
    have hint1 := integrable_card_selectedCenters alg ((List.nodup_ofFn).2 hx0_inj)
    have hint2 := integrable_card_selectedCenters alg hnodup
    exact hpref_bound.trans (integral_mono hint1 hint2 hmono)
  by_cases hbig : 16 < (X.card : ℝ) * α
  · obtain ⟨ord, hnodup, hset, hlb⟩ := thm_lower_bound hk hα X hbig
    refine ⟨ord, hnodup, hset, fun alg happrox ↦ ?_⟩
    have hne : ord ≠ [] := by
      intro h
      rw [h] at hset
      have : X = ∅ := by
        rw [← hset]
        ext y
        simp [mem_listToFinset_iff]
      exact hX.ne_empty this
    have h1 := hlb alg happrox
    have h2 := hge_point9 ord hnodup hne alg happrox
    set q : ℝ := (onlineCenterMeasure k X : ℝ) /
      ((k : ℝ) * (Nat.ceil (Real.logb 2 ((1 / 2 : ℝ) * Real.sqrt ((X.card : ℝ) * α))) : ℝ))
    have hlog_le : Real.logb 2 ((1 / 2 : ℝ) * Real.sqrt ((X.card : ℝ) * α)) ≤
        Real.logb 2 ((X.card : ℝ) * α) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      have hna1 : 1 ≤ (X.card : ℝ) * α := by linarith
      have hsqrt_le : Real.sqrt ((X.card : ℝ) * α) ≤ (X.card : ℝ) * α := by
        have := Real.sqrt_le_sqrt (show (X.card : ℝ) * α ≤ ((X.card : ℝ) * α) ^ 2 by nlinarith)
        rwa [Real.sqrt_sq (by positivity)] at this
      linarith
    have hceil_le : (Nat.ceil (Real.logb 2 ((1 / 2 : ℝ) * Real.sqrt ((X.card : ℝ) * α))) : ℝ) ≤
        2 * Real.logb 2 ((X.card : ℝ) * α) := by
      have hβ2 : 2 < (1 / 2 : ℝ) * Real.sqrt ((X.card : ℝ) * α) := by
        have h4 : (4 : ℝ) < Real.sqrt ((X.card : ℝ) * α) := by
          rw [Real.lt_sqrt (by norm_num)]
          linarith
        linarith
      have hlog_pos : 0 ≤ Real.logb 2 ((1 / 2 : ℝ) * Real.sqrt ((X.card : ℝ) * α)) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      have hlt := Nat.ceil_lt_add_one hlog_pos
      linarith
    have hratio : (onlineCenterMeasure k X : ℝ) / ((k : ℝ) * Real.logb 2 ((X.card : ℝ) * α)) ≤
        2 * q := by
      have hceil_pos :
          0 < (Nat.ceil (Real.logb 2 ((1 / 2 : ℝ) * Real.sqrt ((X.card : ℝ) * α))) : ℝ) := by
        have hβ2 : 2 < (1 / 2 : ℝ) * Real.sqrt ((X.card : ℝ) * α) := by
          have h4 : (4 : ℝ) < Real.sqrt ((X.card : ℝ) * α) := by
            rw [Real.lt_sqrt (by norm_num)]
            linarith
          linarith
        have h1' : 1 < Real.logb 2 ((1 / 2 : ℝ) * Real.sqrt ((X.card : ℝ) * α)) := by
          calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
            _ < Real.logb 2 ((1 / 2 : ℝ) * Real.sqrt ((X.card : ℝ) * α)) :=
              Real.logb_lt_logb (by norm_num) (by norm_num) hβ2
        exact lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hden_le : (k : ℝ) *
          (Nat.ceil (Real.logb 2 ((1 / 2 : ℝ) * Real.sqrt ((X.card : ℝ) * α))) : ℝ) ≤
          2 * ((k : ℝ) * Real.logb 2 ((X.card : ℝ) * α)) := by nlinarith
      have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg (onlineCenterMeasure k X))
        (mul_pos hk_pos hceil_pos) hden_le
      have hsimp :
          (onlineCenterMeasure k X : ℝ) / (2 * ((k : ℝ) * Real.logb 2 ((X.card : ℝ) * α))) =
          ((onlineCenterMeasure k X : ℝ) / ((k : ℝ) * Real.logb 2 ((X.card : ℝ) * α))) / 2 := by
        ring
      linarith
    by_cases hq1 : 1 ≤ q
    · have hfl : q / 2 ≤ (Nat.floor q : ℝ) := by
        have hlt := Nat.lt_floor_add_one q
        have h1' : 1 ≤ (Nat.floor q : ℝ) := by
          exact_mod_cast ((Nat.one_le_floor_iff q).2 hq1)
        linarith
      linarith
    · push Not at hq1
      linarith
  · -- Small regime `X.card * α ≤ 16`: since `α ≥ 1`, `OC_k(X) ≤ X.card ≤ 16`, so the first point's
    -- `9 / 10` bound already dominates `(1 / 40) * (16 / (2 * 1)) = 1 / 5`.
    refine ⟨X.toList, Finset.nodup_toList X, ?_, fun alg happrox ↦ ?_⟩
    · ext y
      rw [mem_listToFinset_iff, Finset.mem_toList]
    · have hne : X.toList ≠ [] := by
        intro h
        obtain ⟨u, hu⟩ := hX
        have : u ∈ X.toList := Finset.mem_toList.2 hu
        rw [h] at this
        simp at this
      have h2 := hge_point9 X.toList (Finset.nodup_toList X) hne alg happrox
      have hoc_le : (onlineCenterMeasure k X : ℝ) ≤ 16 := by
        have h1 : (onlineCenterMeasure k X : ℝ) ≤ (X.card : ℝ) := by
          exact_mod_cast onlineCenterMeasure_le_card k X
        have h2' : (X.card : ℝ) ≤ (X.card : ℝ) * α :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) hα
        linarith
      have hden_ge2 : (2 : ℝ) ≤ (k : ℝ) * Real.logb 2 ((X.card : ℝ) * α) := by
        have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      have hquot : (onlineCenterMeasure k X : ℝ) /
          ((k : ℝ) * Real.logb 2 ((X.card : ℝ) * α)) ≤ 8 := by
        rw [div_le_iff₀ hden_pos]
        linarith
      linarith

end SeqRequirement

end Papers.arxiv_2012_14512
