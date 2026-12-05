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

public import Papers.arxiv_2012_14512.Algorithm
public import Papers.arxiv_2012_14512.AlphaKSeq
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Center Complexity Analysis and Main Theorem

This module formalizes Section 4.2 (`main.tex:521-602`) and the combined Main Theorem
(`thm:main_theorem`, `main.tex:188-194`) of Robi Bhattacharjee and Michal Moshkovitz,
*No-substitution k-means Clustering with Adversarial Order* (`arXiv:2012.14512`):

- Construction of the auxiliary sets $P_t, Q_t$, radius $r_t$, and graph $G$ (`algRadius`,
  `algQ`, `algDiAdj`, `algGraph`, `main.tex:533-539`).
- **Lemma `lem:seq_construct`** (`indepSet_is_two_k_seq`, `main.tex:548-556`).
- **Lemma `lem:degree`** (`card_merge_union_Q_le`, `algOutDeg_le`, `main.tex:558-576`).
- **Turán's theorem** (`turan_indep_set`, `main.tex:580-587`), proved via the Caro–Wei inequality
  and Cauchy–Schwarz.
- **Lemma `lem:turan`** (`exists_indepSet_ge_inv_sizes`, `main.tex:590-597`).
- **Theorem `thm:center_complexity`** (`alg_expected_centers_le`, `main.tex:525-527, 599-602`).
- **Theorem `thm:main_theorem`** (`main_theorem`, `main.tex:188-194`).
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2012_14512

/-! ### Turán's Theorem (`main.tex:580-587`) -/

/-- **Caro–Wei inequality** (proved by strong induction on the number of vertices, selecting a
minimum-degree vertex and removing its closed neighborhood): every finite simple graph `H` on a
`Finset` `S` has an independent subset `I ⊆ S` with
`∑ v ∈ S, 1 / (deg_S(v) + 1) ≤ I.card`. -/
private theorem exists_indepSet_ge_caroWei_on {V : Type*} (H : SimpleGraph V)
    [DecidableRel H.Adj] :
    ∀ S : Finset V,
      ∃ I : Finset V, I ⊆ S ∧ H.IsIndepSet (I : Set V) ∧
        ∑ v ∈ S, (1 : ℝ) / (((S.filter fun u ↦ H.Adj v u).card : ℝ) + 1) ≤ (I.card : ℝ) := by
  classical
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨∅, Finset.Subset.refl _, by simp [SimpleGraph.IsIndepSet], by simp⟩
    · -- Pick `v₀ ∈ S` minimizing `deg_S(v) = (S.filter (H.Adj v)).card`.
      obtain ⟨v₀, hv₀S, hv₀_min⟩ :=
        Finset.exists_min_image S (fun v ↦ (S.filter fun u ↦ H.Adj v u).card) hSne
      let N : Finset V := insert v₀ (S.filter fun u ↦ H.Adj v₀ u)
      let S' : Finset V := S \ N
      have hN_sub : N ⊆ S := by
        intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu'
        · exact hv₀S
        · exact (Finset.mem_filter.1 hu').1
      have hv₀_not_filt : v₀ ∉ S.filter fun u ↦ H.Adj v₀ u := by
        intro hmem
        exact H.loopless.irrefl v₀ (Finset.mem_filter.1 hmem).2
      have hN_card : N.card = (S.filter fun u ↦ H.Adj v₀ u).card + 1 :=
        Finset.card_insert_of_notMem hv₀_not_filt
      have hS'_lt : S'.card < m := by
        rw [← hcard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset, fun heq ↦ ?_⟩
        have : v₀ ∈ S' := heq.symm ▸ hv₀S
        exact (Finset.mem_sdiff.1 this).2 (Finset.mem_insert_self v₀ _)
      obtain ⟨I', hI'_sub, hI'_indep, hI'_sum⟩ := ih S'.card hS'_lt S' rfl
      have hv₀_not_I' : v₀ ∉ I' := fun h ↦
        (Finset.mem_sdiff.1 (hI'_sub h)).2 (Finset.mem_insert_self v₀ _)
      refine ⟨insert v₀ I', Finset.insert_subset hv₀S (hI'_sub.trans Finset.sdiff_subset), ?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · exact absurd rfl hab
        · intro hadj
          exact (Finset.mem_sdiff.1 (hI'_sub hb')).2
            (Finset.mem_insert_of_mem
              (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 (hI'_sub hb')).1, hadj⟩))
        · intro hadj
          exact (Finset.mem_sdiff.1 (hI'_sub ha')).2
            (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 (hI'_sub ha')).1,
              (H.adj_comm _ _).1 hadj⟩))
        · exact hI'_indep ha' hb' hab
      · rw [Finset.card_insert_of_notMem hv₀_not_I', Nat.cast_add, Nat.cast_one]
        have hpart : S = N ∪ S' := (Finset.union_sdiff_of_subset hN_sub).symm
        have hdisj : Disjoint N S' := Finset.disjoint_sdiff
        have hsplit : ∑ v ∈ S, (1 : ℝ) / (((S.filter fun u ↦ H.Adj v u).card : ℝ) + 1) =
            (∑ v ∈ N, (1 : ℝ) / (((S.filter fun u ↦ H.Adj v u).card : ℝ) + 1)) +
              ∑ v ∈ S', (1 : ℝ) / (((S.filter fun u ↦ H.Adj v u).card : ℝ) + 1) := by
          rw [← Finset.sum_union hdisj, ← hpart]
        have hN_sum : ∑ v ∈ N, (1 : ℝ) / (((S.filter fun u ↦ H.Adj v u).card : ℝ) + 1) ≤ 1 := by
          have hterm : ∀ v ∈ N,
              (1 : ℝ) / (((S.filter fun u ↦ H.Adj v u).card : ℝ) + 1) ≤
                (1 : ℝ) / (((S.filter fun u ↦ H.Adj v₀ u).card : ℝ) + 1) := by
            intro v hv
            have hle : (S.filter fun u ↦ H.Adj v₀ u).card ≤ (S.filter fun u ↦ H.Adj v u).card :=
              hv₀_min v (hN_sub hv)
            have hleR : ((S.filter fun u ↦ H.Adj v₀ u).card : ℝ) + 1 ≤
                ((S.filter fun u ↦ H.Adj v u).card : ℝ) + 1 := by
              have : ((S.filter fun u ↦ H.Adj v₀ u).card : ℝ) ≤
                  ((S.filter fun u ↦ H.Adj v u).card : ℝ) := by exact_mod_cast hle
              linarith
            have hpos0 : (0 : ℝ) < ((S.filter fun u ↦ H.Adj v₀ u).card : ℝ) + 1 :=
              add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
            exact one_div_le_one_div_of_le hpos0 hleR
          calc ∑ v ∈ N, (1 : ℝ) / (((S.filter fun u ↦ H.Adj v u).card : ℝ) + 1)
              ≤ ∑ _v ∈ N, (1 : ℝ) / (((S.filter fun u ↦ H.Adj v₀ u).card : ℝ) + 1) :=
                Finset.sum_le_sum hterm
            _ = (N.card : ℝ) * ((1 : ℝ) / (((S.filter fun u ↦ H.Adj v₀ u).card : ℝ) + 1)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = 1 := by
                rw [hN_card, Nat.cast_add, Nat.cast_one]
                have hpos : (0 : ℝ) < ((S.filter fun u ↦ H.Adj v₀ u).card : ℝ) + 1 :=
                  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
                rw [mul_one_div, div_self hpos.ne']
        have hS'_sum_le :
            ∑ v ∈ S', (1 : ℝ) / (((S.filter fun u ↦ H.Adj v u).card : ℝ) + 1) ≤
              ∑ v ∈ S', (1 : ℝ) / (((S'.filter fun u ↦ H.Adj v u).card : ℝ) + 1) := by
          apply Finset.sum_le_sum
          intro v _
          have hsub_f : S'.filter (fun u ↦ H.Adj v u) ⊆ S.filter (fun u ↦ H.Adj v u) :=
            Finset.filter_subset_filter _ Finset.sdiff_subset
          have hle : ((S'.filter fun u ↦ H.Adj v u).card : ℝ) + 1 ≤
              ((S.filter fun u ↦ H.Adj v u).card : ℝ) + 1 := by
            have : (S'.filter fun u ↦ H.Adj v u).card ≤ (S.filter fun u ↦ H.Adj v u).card :=
              Finset.card_le_card hsub_f
            have : ((S'.filter fun u ↦ H.Adj v u).card : ℝ) ≤
                ((S.filter fun u ↦ H.Adj v u).card : ℝ) := by exact_mod_cast this
            linarith
          have hpos' : (0 : ℝ) < ((S'.filter fun u ↦ H.Adj v u).card : ℝ) + 1 :=
            add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
          exact one_div_le_one_div_of_le hpos' hle
        linarith

/-- **Turán's theorem (average-degree form)** (`main.tex:580-587`):
every undirected simple graph `H` on a nonempty finite vertex set `V` with average degree
`Δ = (∑ v, H.degree v) / |V|` has an independent set `I` of size at least `|V| / (Δ + 1)`. -/
theorem turan_indep_set {V : Type*} [Fintype V] [Nonempty V] (H : SimpleGraph V)
    [DecidableRel H.Adj] :
    ∃ I : Finset V, H.IsIndepSet (I : Set V) ∧
      (Fintype.card V : ℝ) /
        ((∑ v : V, (H.degree v : ℝ)) / (Fintype.card V : ℝ) + 1) ≤ (I.card : ℝ) := by
  classical
  obtain ⟨I, _, hI_indep, hcw⟩ := exists_indepSet_ge_caroWei_on H Finset.univ
  have hcw' : ∑ v : V, (1 : ℝ) / ((H.degree v : ℝ) + 1) ≤ (I.card : ℝ) := by
    have hdeg_eq : ∀ v : V, (Finset.univ.filter fun u : V ↦ H.Adj v u).card = H.degree v := by
      intro v
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
      congr 1
      ext u
      simp
    simpa [hdeg_eq] using hcw
  refine ⟨I, hI_indep, ?_⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hden_pos : (0 : ℝ) < ∑ v : V, ((H.degree v : ℝ) + 1) := by
    apply Finset.sum_pos
    · intro v _
      linarith [Nat.cast_nonneg (α := ℝ) (H.degree v)]
    · exact Finset.univ_nonempty
  -- By Cauchy–Schwarz, `|V|^2 ≤ (∑ (d_v + 1)) * (∑ 1 / (d_v + 1))`.
  have hcs :
      (∑ v : V, Real.sqrt ((H.degree v : ℝ) + 1) * (1 / Real.sqrt ((H.degree v : ℝ) + 1))) ^ 2 ≤
        (∑ v : V, Real.sqrt ((H.degree v : ℝ) + 1) ^ 2) *
          (∑ v : V, (1 / Real.sqrt ((H.degree v : ℝ) + 1)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hlhs :
      ∑ v : V, Real.sqrt ((H.degree v : ℝ) + 1) * (1 / Real.sqrt ((H.degree v : ℝ) + 1)) =
        (Fintype.card V : ℝ) := by
    have h1 : ∀ v : V,
        Real.sqrt ((H.degree v : ℝ) + 1) * (1 / Real.sqrt ((H.degree v : ℝ) + 1)) = 1 := by
      intro v
      have hp : 0 < Real.sqrt ((H.degree v : ℝ) + 1) :=
        Real.sqrt_pos.2 (by linarith [Nat.cast_nonneg (α := ℝ) (H.degree v)])
      field_simp [hp.ne']
    simp_rw [h1]
    simp
  have hrhs1 : ∑ v : V, Real.sqrt ((H.degree v : ℝ) + 1) ^ 2 =
      ∑ v : V, ((H.degree v : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun v _ ↦ Real.sq_sqrt ?_
    linarith [Nat.cast_nonneg (α := ℝ) (H.degree v)]
  have hrhs2 : ∑ v : V, (1 / Real.sqrt ((H.degree v : ℝ) + 1)) ^ 2 =
      ∑ v : V, (1 : ℝ) / ((H.degree v : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (H.degree v)])]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have havg_eq :
      (Fintype.card V : ℝ) / ((∑ v : V, (H.degree v : ℝ)) / (Fintype.card V : ℝ) + 1) =
        (Fintype.card V : ℝ) ^ 2 / ∑ v : V, ((H.degree v : ℝ) + 1) := by
    have hsum_add : ∑ v : V, ((H.degree v : ℝ) + 1) =
        (∑ v : V, (H.degree v : ℝ)) + (Fintype.card V : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hsum_add]
    field_simp [hcard_pos.ne']
  rw [havg_eq]
  exact ((div_le_iff₀ hden_pos).2 (by linarith)).trans hcw'

/-- Harmonic sum bound: `∑ i : Fin n, 1 / (i.val + 1) ≤ Real.log n + 1` for all `n ≥ 1`. -/
private theorem harmonic_sum_le_log_add_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin n, (1 : ℝ) / ((i.val : ℝ) + 1) ≤ Real.log (n : ℝ) + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simp
    · rw [Fin.sum_univ_castSucc]
      have hih := ih hm_pos
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
      have hm1R : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      -- `1 / (m + 1) ≤ Real.log (m + 1) - Real.log m`, from `1 - x⁻¹ ≤ log x` at `x = (m + 1) / m`.
      have hstep : (1 : ℝ) / ((m : ℝ) + 1) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hx : 0 < ((m : ℝ) + 1) / (m : ℝ) := div_pos hm1R hmR
        have hlog := Real.one_sub_inv_le_log_of_pos hx
        have hinv : 1 - (((m : ℝ) + 1) / (m : ℝ))⁻¹ = 1 / ((m : ℝ) + 1) := by
          field_simp [hmR.ne', hm1R.ne']
          ring
        rw [hinv, Real.log_div hm1R.ne' hmR.ne'] at hlog
        simpa [Nat.cast_add, Nat.cast_one] using hlog
      simp only [Fin.val_last, Fin.val_castSucc]
      linarith

/-! ### Auxiliary Sets $P_t, r_t, Q_t$ and Graph $G$ (`main.tex:533-539`) -/

section CenterComplexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Distance $r_t = d(x_t, c_t^{v_t + 1})$ from `x t` to the closest unmerged center at time `t`,
or `0` when all clusters are merged (`v_t + 1 = k`) (`main.tex:535`). -/
noncomputable def algRadius {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) : ℝ :=
  if hv : (mergeIdx A x t).val + 1 < k then
    dist (x t) ((algClustering A x t).centers ⟨(mergeIdx A x t).val + 1, hv⟩)
  else 0

/-- The set $Q_t$ of points $y \in \{x_0, \dots, x_t\} \setminus P_t$ satisfying
$d(y, c_t(y)) \ge \frac{1}{5} r_t$ (`main.tex:536`). -/
noncomputable def algQ {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) : Finset E := by
  classical
  exact (streamPrefix x t \ mergeCluster A x t).filter fun y ↦
    (1 / 5 : ℝ) * algRadius A x t ≤ dist y (algMergedCenter A x t y)

/-- Membership in `algQ`. -/
theorem mem_algQ_iff {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) (y : E) :
    y ∈ algQ A x t ↔
      y ∈ streamPrefix x t ∧ y ∉ mergeCluster A x t ∧
        (1 / 5 : ℝ) * algRadius A x t ≤ dist y (algMergedCenter A x t y) := by
  classical
  simp [algQ, and_assoc]

/-- Directed adjacency relation of the auxiliary graph $G$ (`main.tex:539`):
`j` has a directed edge to `i` iff `i < j` and `x i ∈ P_j ∪ Q_j`. -/
def algDiAdj {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (j i : Fin n) : Prop :=
  i.val < j.val ∧ (x i ∈ mergeCluster A x j ∨ x i ∈ algQ A x j)

/-- Characterization of `algDiAdj`. -/
theorem algDiAdj_iff {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (j i : Fin n) :
    algDiAdj A x j i ↔ i.val < j.val ∧ (x i ∈ mergeCluster A x j ∨ x i ∈ algQ A x j) := by
  rfl

/-- Underlying undirected simple graph of $G$ (`main.tex:539, 596`). -/
def algGraph {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) : SimpleGraph (Fin n) where
  Adj u v := algDiAdj A x u v ∨ algDiAdj A x v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | h <;> exact lt_irrefl _ (algDiAdj_iff A x u u |>.1 h).1⟩

/-- Out-degree of vertex `t` in the directed graph $G$. -/
noncomputable def algOutDeg {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ algDiAdj A x t i).card

/-- When `v_t + 1 < k`, the next center index `v_t + 1` violates `mergeCond`, so
`100 * clusteringCost < 4 * algSize * algRadius ^ 2` and in particular `0 < algRadius`. -/
private theorem hundred_cost_lt_four_size_radius_sq {k n : ℕ} {α : ℝ}
    (A : OfflineApproxAlg E k α) (x : Fin n → E) (t : Fin n)
    (hv : (mergeIdx A x t).val + 1 < k) :
    100 * clusteringCost (algClustering A x t) <
      4 * (algSize A x t : ℝ) * algRadius A x t ^ 2 := by
  classical
  set Ct := algClustering A x t
  set vt := mergeIdx A x t
  let nxt : Fin k := ⟨vt.val + 1, hv⟩
  have hr_eq : algRadius A x t = dist (x t) (Ct.centers nxt) := by
    simp [algRadius, hv, Ct, vt, nxt]
  have hnot_cond : ¬ mergeCond A x t nxt := by
    intro hcond
    have hle := le_mergeIdx_of_mergeCond A x t hcond
    change vt.val + 1 ≤ vt.val at hle
    omega
  rw [mergeCond_iff, not_le] at hnot_cond
  have hsum_le :
      ∑ j ∈ Finset.univ.filter (· ≤ nxt),
        ((Ct.clusters j).card : ℝ) * dist (Ct.centers j) (Ct.centers nxt) ^ 2 ≤
          4 * (algSize A x t : ℝ) * algRadius A x t ^ 2 := by
    -- Split `j ≤ nxt` into `j = nxt` (dist = 0) and `j ≤ vt`.
    have hfilt : Finset.univ.filter (· ≤ nxt) = insert nxt (Finset.univ.filter (· ≤ vt)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff, nxt, vt]
      omega
    have hnotmem : nxt ∉ Finset.univ.filter (· ≤ vt) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, nxt, vt]
      omega
    rw [hfilt, Finset.sum_insert hnotmem, dist_self, zero_pow two_ne_zero, mul_zero, zero_add]
    have hterm : ∀ j ∈ Finset.univ.filter (· ≤ vt),
        ((Ct.clusters j).card : ℝ) * dist (Ct.centers j) (Ct.centers nxt) ^ 2 ≤
          ((Ct.clusters j).card : ℝ) * (4 * algRadius A x t ^ 2) := by
      intro j hj
      have hjle : j ≤ vt := (Finset.mem_filter.1 hj).2
      have hjnxt : j ≤ nxt := le_trans hjle (Fin.le_def.2 (Nat.le_succ _))
      have hd_j : dist (Ct.centers j) (x t) ≤ algRadius A x t := by
        rw [hr_eq, dist_comm (x t)]
        exact algClustering_dist_mono A x t hjnxt
      have htri : dist (Ct.centers j) (Ct.centers nxt) ≤ 2 * algRadius A x t := by
        calc dist (Ct.centers j) (Ct.centers nxt)
            ≤ dist (Ct.centers j) (x t) + dist (x t) (Ct.centers nxt) := dist_triangle _ _ _
          _ ≤ algRadius A x t + algRadius A x t := by rw [← hr_eq]; linarith
          _ = 2 * algRadius A x t := by ring
      have hsq : dist (Ct.centers j) (Ct.centers nxt) ^ 2 ≤ 4 * algRadius A x t ^ 2 := by
        have hr0 : 0 ≤ algRadius A x t := hr_eq ▸ dist_nonneg
        nlinarith [dist_nonneg (x := Ct.centers j) (y := Ct.centers nxt)]
      exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    calc ∑ j ∈ Finset.univ.filter (· ≤ vt),
            ((Ct.clusters j).card : ℝ) * dist (Ct.centers j) (Ct.centers nxt) ^ 2
        ≤ ∑ j ∈ Finset.univ.filter (· ≤ vt),
            ((Ct.clusters j).card : ℝ) * (4 * algRadius A x t ^ 2) := Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.univ.filter (· ≤ vt), ((Ct.clusters j).card : ℝ)) *
            (4 * algRadius A x t ^ 2) := (Finset.sum_mul _ _ _).symm
      _ = 4 * (algSize A x t : ℝ) * algRadius A x t ^ 2 := by
          rw [algSize_eq_sum]
          push_cast
          ring
  exact lt_of_lt_of_le hnot_cond hsum_le

/-- **Lemma `lem:seq_construct`** (`main.tex:548-556`):
if `I : Finset (Fin n)` is an independent set in `algGraph A x` (with `x` injective and `2 ≤ k`),
then listing `x` along the strictly increasing order of `I` produces a `(2, k)`-sequence. -/
theorem indepSet_is_two_k_seq {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    {x : Fin n → E} (hk : 2 ≤ k) {I : Finset (Fin n)}
    (hI : (algGraph A x).IsIndepSet (I : Set (Fin n))) :
    IsAlphaKSeq 2 k (x ∘ (I.orderEmbOfFin rfl)) := by
  classical
  let emb : Fin I.card ↪o Fin n := I.orderEmbOfFin rfl
  rw [isAlphaKSeq_iff]
  intro s hs a has
  set t : Fin n := emb s
  set Is : Finset E := seqPrefix (x ∘ emb) s
  set Ct := algClustering A x t
  set vt := mergeIdx A x t
  -- Every `u ∈ Is` is of the form `x (emb b)` with `b < s`, hence `u ∈ streamPrefix x t` and
  -- `u ∉ mergeCluster A x t` and `u ∉ algQ A x t`.
  have hIs_props : ∀ u ∈ Is,
      u ∈ streamPrefix x t ∧ u ∉ mergeCluster A x t ∧ u ∉ algQ A x t := by
    intro u hu
    rw [mem_seqPrefix_iff] at hu
    rcases hu with ⟨b, hbs, rfl⟩
    have hlt : (emb b).val < t.val := emb.strictMono hbs
    have hbI : emb b ∈ I := I.orderEmbOfFin_mem rfl b
    have hsI : t ∈ I := I.orderEmbOfFin_mem rfl s
    have hne : t ≠ emb b := Fin.ne_of_gt hlt
    have hnadj : ¬ (algGraph A x).Adj t (emb b) := hI hsI hbI hne
    have hndi : ¬ algDiAdj A x t (emb b) := fun h ↦ hnadj (Or.inl h)
    rw [algDiAdj_iff] at hndi
    have hnotP : x (emb b) ∉ mergeCluster A x t := fun hP ↦ hndi ⟨hlt, Or.inl hP⟩
    have hnotQ : x (emb b) ∉ algQ A x t := fun hQ ↦ hndi ⟨hlt, Or.inr hQ⟩
    exact ⟨(mem_streamPrefix_iff x t _).2 ⟨emb b, le_of_lt hlt, rfl⟩, hnotP, hnotQ⟩
  -- Since `a < s`, `x (emb a) ∈ Is`, so `Is` is nonempty and `vt.val + 1 < k`.
  have hxa_Is : x (emb a) ∈ Is := (mem_seqPrefix_iff (x ∘ emb) s _).2 ⟨a, has, rfl⟩
  have hIs_ne : Is.Nonempty := ⟨x (emb a), hxa_Is⟩
  have hvt_lt : vt.val + 1 < k := by
    by_contra hge
    have hvt_eq : vt.val = k - 1 := by omega
    have ⟨hpref, hnotP, _⟩ := hIs_props (x (emb a)) hxa_Is
    obtain ⟨m, hm⟩ := (Ct.mem_iff (x (emb a))).1 hpref
    have hm_le : m ≤ vt := Fin.le_def.2 (by omega)
    exact hnotP ((mem_mergeCluster_iff A x t _).2 ⟨m, hm_le, hm⟩)
  -- `0 < algRadius A x t`.
  have hrad_pos : 0 < algRadius A x t := by
    have hlt := hundred_cost_lt_four_size_radius_sq A x t hvt_lt
    have hcost0 : 0 ≤ clusteringCost Ct := clusteringCost_nonneg Ct
    have hpos_sq : 0 < 4 * (algSize A x t : ℝ) * algRadius A x t ^ 2 := by linarith
    have hr0 : 0 ≤ algRadius A x t := by
      simp only [algRadius, show (mergeIdx A x t).val + 1 < k from hvt_lt, ↓reduceDIte]
      exact dist_nonneg
    rcases eq_or_lt_of_le hr0 with heq | hpos
    · rw [← heq] at hpos_sq
      norm_num at hpos_sq
    · exact hpos
  -- Every `u ∈ Is` lies in some cluster `Ct.clusters m` with `vt < m` and satisfies
  -- `dist u (algMergedCenter A x t u) < (1 / 5) * algRadius A x t`.
  have hu_lt : ∀ u ∈ Is, dist u (algMergedCenter A x t u) < (1 / 5 : ℝ) * algRadius A x t := by
    intro u hu
    obtain ⟨hpref, hnotP, hnotQ⟩ := hIs_props u hu
    by_contra hge
    exact hnotQ ((mem_algQ_iff A x t u).2 ⟨hpref, hnotP, not_lt.1 hge⟩)
  -- Take `M = max_{u ∈ Is} dist u (algMergedCenter A x t u) < (1 / 5) * algRadius A x t`.
  obtain ⟨u_max, hu_max_mem, hu_max⟩ :=
    Finset.exists_max_image Is (fun u ↦ dist u (algMergedCenter A x t u)) hIs_ne
  set M := dist u_max (algMergedCenter A x t u_max)
  have hM_nonneg : 0 ≤ M := dist_nonneg
  have hM_lt : M < (1 / 5 : ℝ) * algRadius A x t := hu_lt u_max hu_max_mem
  -- Cover `Is` by the `k - 1` sets `C_cov r = Is ∩ Ct.clusters ⟨r.val + 1, ...⟩` (wait: `vt ≥ 0`,
  -- so every `m > vt` has `m.val ≥ 1`, hence `m.val - 1 < k - 1`!).
  let cov (r : Fin (k - 1)) : Finset E :=
    Is.filter fun u ↦ u ∈ Ct.clusters ⟨r.val + 1, by omega⟩
  have hcov : ∀ u ∈ Is, ∃ r : Fin (k - 1), u ∈ cov r := by
    intro u hu
    obtain ⟨hpref, hnotP, _⟩ := hIs_props u hu
    obtain ⟨m, hm⟩ := (Ct.mem_iff u).1 hpref
    have hm_gt : vt < m := by
      by_contra hle
      exact hnotP ((mem_mergeCluster_iff A x t u).2 ⟨m, not_lt.1 hle, hm⟩)
    have hm_pos : 0 < m.val := Nat.zero_lt_of_lt hm_gt
    refine ⟨⟨m.val - 1, by omega⟩, Finset.mem_filter.2 ⟨hu, ?_⟩⟩
    have hm_eq : (⟨m.val - 1 + 1, by omega⟩ : Fin k) = m := Fin.ext (by dsimp only; omega)
    rwa [hm_eq]
  have hcov_diam : ∀ r : Fin (k - 1), Metric.diam (cov r : Set E) ≤ 2 * M := by
    intro r
    apply Metric.diam_le_of_forall_dist_le (by linarith)
    intro u hu v hv
    have hu_mem := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
    have hv_mem := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
    let m : Fin k := ⟨r.val + 1, by omega⟩
    have hm_gt : vt < m := by
      by_contra hle
      exact (hIs_props u hu_mem.1).2.1
        ((mem_mergeCluster_iff A x t u).2 ⟨m, not_lt.1 hle, hu_mem.2⟩)
    have hcu : algMergedCenter A x t u = Ct.centers m := algMergedCenter_of_gt A x t hm_gt hu_mem.2
    have hcv : algMergedCenter A x t v = Ct.centers m := algMergedCenter_of_gt A x t hm_gt hv_mem.2
    have hdu : dist u (Ct.centers m) ≤ M := hcu ▸ hu_max u hu_mem.1
    have hdv : dist v (Ct.centers m) ≤ M := hcv ▸ hu_max v hv_mem.1
    calc dist u v ≤ dist u (Ct.centers m) + dist (Ct.centers m) v := dist_triangle _ _ _
      _ = dist u (Ct.centers m) + dist v (Ct.centers m) := by rw [dist_comm (Ct.centers m)]
      _ ≤ M + M := by linarith
      _ = 2 * M := by ring
  have hdiam_le : ellDiam (k - 1) Is ≤ 2 * M := ellDiam_le_of_cover (by linarith) cov hcov hcov_diam
  -- Lower bound `dist (x (emb a)) (x t) ≥ algRadius A x t - M`.
  obtain ⟨ha_pref, ha_notP, _⟩ := hIs_props (x (emb a)) hxa_Is
  obtain ⟨ma, hma⟩ := (Ct.mem_iff (x (emb a))).1 ha_pref
  have hma_gt : vt < ma := by
    by_contra hle
    exact ha_notP ((mem_mergeCluster_iff A x t _).2 ⟨ma, not_lt.1 hle, hma⟩)
  have hma_ge_nxt : (⟨vt.val + 1, hvt_lt⟩ : Fin k) ≤ ma := Fin.le_def.2 hma_gt
  have hr_le_cma : algRadius A x t ≤ dist (x t) (Ct.centers ma) := by
    simp only [algRadius, show (mergeIdx A x t).val + 1 < k from hvt_lt, ↓reduceDIte]
    rw [dist_comm (x t), dist_comm (x t)]
    exact algClustering_dist_mono A x t hma_ge_nxt
  have hda_cma : dist (x (emb a)) (Ct.centers ma) ≤ M := by
    rw [← algMergedCenter_of_gt A x t hma_gt hma]
    exact hu_max (x (emb a)) hxa_Is
  have hdist_ge : algRadius A x t - M ≤ dist (x (emb a)) (x t) := by
    have htri : dist (x t) (Ct.centers ma) ≤
        dist (x t) (x (emb a)) + dist (x (emb a)) (Ct.centers ma) :=
      dist_triangle _ _ _
    rw [dist_comm (x t) (x (emb a))] at htri
    linarith
  change 2 * ellDiam (k - 1) Is < dist (x (emb a)) (x t)
  linarith

/-- **Lemma `lem:degree`** (`main.tex:558-576`):
for every time step `t`, `|Q_t| ≤ s_t - 1`, `|P_t ∪ Q_t| ≤ 2 * s_t - 1`, and the out-degree
`algOutDeg A x t` of vertex `t` in `G` is at most `2 * s_t - 1`. -/
theorem card_algQ_le {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) : (algQ A x t).card ≤ algSize A x t - 1 := by
  classical
  have hs_pos : 0 < algSize A x t := algSize_pos A x t
  by_cases hv : (mergeIdx A x t).val + 1 < k
  · by_contra hgt
    have hQ_ge : algSize A x t ≤ (algQ A x t).card := by omega
    have hlt := hundred_cost_lt_four_size_radius_sq A x t hv
    set Ct := algClustering A x t
    -- Every `y ∈ algQ A x t` lies outside `mergeCluster A x t`, so `algMergedCenter` is its
    -- original cluster center in `Ct`, contributing at least `(1/25) * r_t^2` to the cost.
    have hcost_ge : (algSize A x t : ℝ) * algRadius A x t ^ 2 / 25 ≤ clusteringCost Ct := by
      have hQ_sub : algQ A x t ⊆ streamPrefix x t := by
        intro y hy
        exact ((mem_algQ_iff A x t y).1 hy).1
      have hcost_eq : clusteringCost Ct =
          ∑ y ∈ streamPrefix x t,
            ∑ j : Fin k, if y ∈ Ct.clusters j then dist y (Ct.centers j) ^ 2 else 0 := by
        rw [clusteringCost_eq_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [pointCost_eq_sum]
        symm
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext y
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨Ct.cluster_subset j h, h⟩⟩
      have hpoint : ∀ y ∈ algQ A x t,
          algRadius A x t ^ 2 / 25 ≤
            ∑ j : Fin k, if y ∈ Ct.clusters j then dist y (Ct.centers j) ^ 2 else 0 := by
        intro y hy
        obtain ⟨hpref, hnotP, hdist⟩ := (mem_algQ_iff A x t y).1 hy
        obtain ⟨m, hm⟩ := (Ct.mem_iff y).1 hpref
        have hm_gt : mergeIdx A x t < m := by
          by_contra hle
          exact hnotP ((mem_mergeCluster_iff A x t y).2 ⟨m, not_lt.1 hle, hm⟩)
        have hmc : algMergedCenter A x t y = Ct.centers m := algMergedCenter_of_gt A x t hm_gt hm
        rw [hmc] at hdist
        have hsq : algRadius A x t ^ 2 / 25 ≤ dist y (Ct.centers m) ^ 2 := by
          have hr0 : 0 ≤ algRadius A x t := by
            simp only [algRadius, hv, ↓reduceDIte]
            exact dist_nonneg
          nlinarith [dist_nonneg (x := y) (y := Ct.centers m)]
        have hsingle : dist y (Ct.centers m) ^ 2 ≤
            ∑ j : Fin k, if y ∈ Ct.clusters j then dist y (Ct.centers j) ^ 2 else 0 := by
          have := Finset.single_le_sum
            (f := fun j : Fin k ↦ if y ∈ Ct.clusters j then dist y (Ct.centers j) ^ 2 else 0)
            (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ m)
          simpa [hm] using this
        exact hsq.trans hsingle
      rw [hcost_eq]
      calc (algSize A x t : ℝ) * algRadius A x t ^ 2 / 25
          ≤ ((algQ A x t).card : ℝ) * (algRadius A x t ^ 2 / 25) := by
            have hQ_geR : (algSize A x t : ℝ) ≤ ((algQ A x t).card : ℝ) := by exact_mod_cast hQ_ge
            have hrad_sq : 0 ≤ algRadius A x t ^ 2 / 25 := by positivity
            have : (algSize A x t : ℝ) * algRadius A x t ^ 2 / 25 =
                (algSize A x t : ℝ) * (algRadius A x t ^ 2 / 25) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right hQ_geR hrad_sq
        _ = ∑ _y ∈ algQ A x t, (algRadius A x t ^ 2 / 25) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ algQ A x t,
              ∑ j : Fin k, if y ∈ Ct.clusters j then dist y (Ct.centers j) ^ 2 else 0 :=
            Finset.sum_le_sum hpoint
        _ ≤ ∑ y ∈ streamPrefix x t,
              ∑ j : Fin k, if y ∈ Ct.clusters j then dist y (Ct.centers j) ^ 2 else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun _ _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    linarith
  · -- When `v_t + 1 = k`, `mergeCluster A x t = streamPrefix x t`, so `algQ A x t = ∅`.
    have hQ_emp : algQ A x t = ∅ := by
      ext y
      simp only [Finset.notMem_empty, iff_false]
      intro hy
      obtain ⟨hpref, hnotP, _⟩ := (mem_algQ_iff A x t y).1 hy
      obtain ⟨m, hm⟩ := ((algClustering A x t).mem_iff y).1 hpref
      have hm_le : m ≤ mergeIdx A x t := Fin.le_def.2 (by omega)
      exact hnotP ((mem_mergeCluster_iff A x t y).2 ⟨m, hm_le, hm⟩)
    simp [hQ_emp]

/-- **Lemma `lem:degree` (union form)** (`main.tex:559`):
`|P_t ∪ Q_t| ≤ 2 * s_t - 1`. -/
theorem card_merge_union_Q_le {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) [DecidableEq E] :
    (mergeCluster A x t ∪ algQ A x t).card ≤ 2 * algSize A x t - 1 := by
  classical
  have hQ := card_algQ_le A x t
  have hs_pos := algSize_pos A x t
  have hle : (mergeCluster A x t ∪ algQ A x t).card ≤
      (mergeCluster A x t).card + (algQ A x t).card := Finset.card_union_le _ _
  have hsize_eq : (mergeCluster A x t).card = algSize A x t := by
    rw [algSize_eq_sum]
    have hbi : mergeCluster A x t =
        (Finset.univ.filter (· ≤ mergeIdx A x t)).biUnion (algClustering A x t).clusters := by
      ext y
      simp only [mem_mergeCluster_iff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and]
    rw [hbi, Finset.card_biUnion]
    intro a _ b _ hab
    exact (algClustering A x t).pairwise_disjoint hab
  omega

/-- **Lemma `lem:degree` (out-degree form)** (`main.tex:559`):
for an injective stream `x`, vertex `t` has out-degree at most `2 * s_t - 1` in `G`. -/
theorem algOutDeg_le {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    {x : Fin n → E} (hx : Function.Injective x) (t : Fin n) :
    algOutDeg A x t ≤ 2 * algSize A x t - 1 := by
  classical
  have hsub : (Finset.univ.filter fun i : Fin n ↦ algDiAdj A x t i).image x ⊆
      mergeCluster A x t ∪ algQ A x t := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨i, hi, rfl⟩
    have hadj := (algDiAdj_iff A x t i).1 (Finset.mem_filter.1 hi).2
    rcases hadj.2 with hP | hQ
    · exact Finset.mem_union_left _ hP
    · exact Finset.mem_union_right _ hQ
  calc algOutDeg A x t
      = ((Finset.univ.filter fun i : Fin n ↦ algDiAdj A x t i).image x).card := by
        unfold algOutDeg
        exact (Finset.card_image_of_injective _ hx).symm
    _ ≤ (mergeCluster A x t ∪ algQ A x t).card := Finset.card_le_card hsub
    _ ≤ 2 * algSize A x t - 1 := card_merge_union_Q_le A x t

/-- **Lemma `lem:turan`** (`main.tex:590-597`):
for any injective stream `x : Fin n → E` (`1 ≤ n`), `algGraph A x` has an independent set `I`
of size at least `(1 / (8 * (Real.log n + 1))) * ∑ t, 1 / algSize A x t`. -/
theorem exists_indepSet_ge_inv_sizes {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    {x : Fin n → E} (hx : Function.Injective x) (hn : 1 ≤ n) :
    ∃ I : Finset (Fin n), (algGraph A x).IsIndepSet (I : Set (Fin n)) ∧
      (1 / (8 * (Real.log (n : ℝ) + 1))) * ∑ t : Fin n, (1 : ℝ) / (algSize A x t : ℝ) ≤
        (I.card : ℝ) := by
  classical
  set G := algGraph A x
  obtain ⟨I, hI_indep, hI_card⟩ := G.exists_isNIndepSet_indepNum
  refine ⟨I, hI_indep, ?_⟩
  rw [hI_card]
  have hα_pos : (0 : ℝ) < (G.indepNum : ℝ) := by
    have h1 : 1 ≤ G.indepNum := by
      have hsing : G.IsIndepSet (({⟨0, hn⟩} : Finset (Fin n)) : Set (Fin n)) := by
        simp [SimpleGraph.IsIndepSet]
      simpa using hsing.card_le_indepNum
    exact_mod_cast (Nat.pos_of_ne_zero (by omega) : 0 < G.indepNum)
  -- Sort vertices by nondecreasing out-degree `d t = algOutDeg A x t`.
  let d : Fin n → ℕ := algOutDeg A x
  let σ : Equiv.Perm (Fin n) := Tuple.sort d
  have hd_mono : Monotone (d ∘ σ) := Tuple.monotone_sort d
  -- Key claim: for every `m : Fin n`, `1 / (d (σ m) + 1) ≤ 2 * G.indepNum / (m.val + 1)`.
  have hpoint : ∀ m : Fin n,
      (1 : ℝ) / ((d (σ m) : ℝ) + 1) ≤ 2 * (G.indepNum : ℝ) / ((m.val : ℝ) + 1) := by
    intro m
    let Um : Finset (Fin n) := (Finset.univ.filter fun r : Fin n ↦ r.val ≤ m.val).image σ
    have hUm_card : Um.card = m.val + 1 := by
      rw [Finset.card_image_of_injective _ σ.injective]
      have hfilt : (Finset.univ.filter fun r : Fin n ↦ r.val ≤ m.val) =
          (Finset.range (m.val + 1)).attach.image
            fun a ↦ (⟨a.val, lt_of_lt_of_le (Finset.mem_range.1 a.2) m.isLt⟩ : Fin n) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Fin.ext_iff]
        constructor
        · intro hr
          exact ⟨⟨r.val, Finset.mem_range.2 (Nat.lt_succ_of_le hr)⟩, rfl⟩
        · rintro ⟨⟨a, ha⟩, rfl⟩
          exact Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      rw [hfilt, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Subtype.ext (congrArg Fin.val hab)
    have hUm_ne : Nonempty Um :=
      ⟨⟨σ m, Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩⟩⟩
    let Hm : SimpleGraph Um := G.induce (Um : Set (Fin n))
    -- Bound `∑ u : Um, Hm.degree u ≤ 2 * Um.card * d (σ m)`.
    have hdeg_sum : ∑ u : Um, (Hm.degree u : ℝ) ≤ 2 * (Um.card : ℝ) * (d (σ m) : ℝ) := by
      -- For each `u, v : Um`, `Hm.Adj u v ↔ algDiAdj A x u.1 v.1 ∨ algDiAdj A x v.1 u.1`.
      have hsum_nat : ∑ u : Um, Hm.degree u ≤ 2 * Um.card * d (σ m) := by
        have hdeg_eq : ∀ u : Um, Hm.degree u =
            (Finset.univ.filter fun v : Um ↦
              algDiAdj A x u.val v.val ∨ algDiAdj A x v.val u.val).card := by
          intro u
          rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
          congr 1
          ext v
          simp [Hm, G, algGraph]
        have hsplit : ∀ u : Um, Hm.degree u ≤
            (Finset.univ.filter fun v : Um ↦ algDiAdj A x u.val v.val).card +
              (Finset.univ.filter fun v : Um ↦ algDiAdj A x v.val u.val).card := by
          intro u
          rw [hdeg_eq u]
          calc (Finset.univ.filter fun v : Um ↦
                  algDiAdj A x u.val v.val ∨ algDiAdj A x v.val u.val).card
              = ((Finset.univ.filter fun v : Um ↦ algDiAdj A x u.val v.val) ∪
                  (Finset.univ.filter fun v : Um ↦ algDiAdj A x v.val u.val)).card := by
                congr 1; ext v; simp
            _ ≤ _ := Finset.card_union_le _ _
        have hswap :
            ∑ u : Um, (Finset.univ.filter fun v : Um ↦ algDiAdj A x v.val u.val).card =
              ∑ u : Um, (Finset.univ.filter fun v : Um ↦ algDiAdj A x u.val v.val).card := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
        have hout_le : ∀ u : Um,
            (Finset.univ.filter fun v : Um ↦ algDiAdj A x u.val v.val).card ≤ d (σ m) := by
          intro u
          have h1 : (Finset.univ.filter fun v : Um ↦ algDiAdj A x u.val v.val).card ≤ d u.val := by
            have hsub : (Finset.univ.filter fun v : Um ↦ algDiAdj A x u.val v.val).map
                ⟨Subtype.val, Subtype.val_injective⟩ ⊆
                Finset.univ.filter fun i : Fin n ↦ algDiAdj A x u.val i := by
              intro i hi
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Function.Embedding.coeFn_mk] at hi ⊢
              rcases hi with ⟨v, hv, rfl⟩
              exact hv
            calc (Finset.univ.filter fun v : Um ↦ algDiAdj A x u.val v.val).card
                = ((Finset.univ.filter fun v : Um ↦ algDiAdj A x u.val v.val).map
                    ⟨Subtype.val, Subtype.val_injective⟩).card := (Finset.card_map _).symm
              _ ≤ (Finset.univ.filter fun i : Fin n ↦ algDiAdj A x u.val i).card :=
                  Finset.card_le_card hsub
          have h2 : d u.val ≤ d (σ m) := by
            rcases Finset.mem_image.1 u.property with ⟨r, hr, hru⟩
            have hrm : r ≤ m := Fin.le_def.2 (Finset.mem_filter.1 hr).2
            rw [← hru]
            exact hd_mono hrm
          exact h1.trans h2
        calc ∑ u : Um, Hm.degree u
            ≤ ∑ u : Um, ((Finset.univ.filter fun v : Um ↦ algDiAdj A x u.val v.val).card +
                (Finset.univ.filter fun v : Um ↦ algDiAdj A x v.val u.val).card) :=
              Finset.sum_le_sum fun u _ ↦ hsplit u
          _ = 2 * ∑ u : Um, (Finset.univ.filter fun v : Um ↦ algDiAdj A x u.val v.val).card := by
              rw [Finset.sum_add_distrib, hswap, two_mul]
          _ ≤ 2 * ∑ _u : Um, d (σ m) :=
              Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun u _ ↦ hout_le u)
          _ = 2 * Um.card * d (σ m) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_assoc]
      exact_mod_cast hsum_nat
    -- Apply Turán's theorem to `Hm`.
    obtain ⟨Im, hIm_indep, hIm_card⟩ := turan_indep_set Hm
    -- Lift `Im` to an independent set of `G` of the same cardinality.
    have hIm_le_indep : Im.card ≤ G.indepNum := by
      let Im' : Finset (Fin n) := Im.map ⟨Subtype.val, Subtype.val_injective⟩
      have hIm'_indep : G.IsIndepSet (Im' : Set (Fin n)) := by
        intro a ha b hb hab
        simp only [Im', Finset.coe_map, Set.mem_image, Finset.mem_coe,
          Function.Embedding.coeFn_mk] at ha hb
        rcases ha with ⟨ua, hua, rfl⟩
        rcases hb with ⟨ub, hub, rfl⟩
        have hne_u : ua ≠ ub := fun h ↦ hab (congrArg Subtype.val h)
        exact hIm_indep hua hub hne_u
      simpa [Im'] using hIm'_indep.card_le_indepNum
    have hcard_Um : (Fintype.card Um : ℝ) = (m.val : ℝ) + 1 := by
      rw [Fintype.card_coe, hUm_card]
      push_cast
      rfl
    have havg_le : (∑ u : Um, (Hm.degree u : ℝ)) / (Fintype.card Um : ℝ) ≤ 2 * (d (σ m) : ℝ) := by
      have hm1_pos : (0 : ℝ) < (Fintype.card Um : ℝ) := by rw [hcard_Um]; positivity
      rw [div_le_iff₀ hm1_pos]
      have hcast_eq : (Um.card : ℝ) = (Fintype.card Um : ℝ) := by rw [Fintype.card_coe]
      rw [hcast_eq] at hdeg_sum
      linarith
    have hbound : ((m.val : ℝ) + 1) / (2 * (d (σ m) : ℝ) + 1) ≤ (G.indepNum : ℝ) := by
      have hden1 : (0 : ℝ) < (∑ u : Um, (Hm.degree u : ℝ)) / (Fintype.card Um : ℝ) + 1 := by
        have : 0 ≤ (∑ u : Um, (Hm.degree u : ℝ)) / (Fintype.card Um : ℝ) :=
          div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith
      calc ((m.val : ℝ) + 1) / (2 * (d (σ m) : ℝ) + 1)
          = (Fintype.card Um : ℝ) / (2 * (d (σ m) : ℝ) + 1) := by rw [hcard_Um]
        _ ≤ (Fintype.card Um : ℝ) /
              ((∑ u : Um, (Hm.degree u : ℝ)) / (Fintype.card Um : ℝ) + 1) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden1 (by linarith)
        _ ≤ (Im.card : ℝ) := hIm_card
        _ ≤ (G.indepNum : ℝ) := by exact_mod_cast hIm_le_indep
    have hmul : (m.val : ℝ) + 1 ≤ (G.indepNum : ℝ) * (2 * (d (σ m) : ℝ) + 1) :=
      (div_le_iff₀ (by positivity)).1 hbound
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- Sum `1 / (d t + 1)` over all `t : Fin n` and substitute `d t + 1 ≤ 2 * algSize A x t`.
  have hsum_deg : ∑ t : Fin n, (1 : ℝ) / ((d t : ℝ) + 1) ≤
      2 * (G.indepNum : ℝ) * (Real.log (n : ℝ) + 1) := by
    calc ∑ t : Fin n, (1 : ℝ) / ((d t : ℝ) + 1)
        = ∑ m : Fin n, (1 : ℝ) / ((d (σ m) : ℝ) + 1) :=
          (Equiv.sum_comp σ (fun t : Fin n ↦ (1 : ℝ) / ((d t : ℝ) + 1))).symm
      _ ≤ ∑ m : Fin n, 2 * (G.indepNum : ℝ) / ((m.val : ℝ) + 1) :=
          Finset.sum_le_sum fun m _ ↦ hpoint m
      _ = 2 * (G.indepNum : ℝ) * ∑ m : Fin n, (1 : ℝ) / ((m.val : ℝ) + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ 2 * (G.indepNum : ℝ) * (Real.log (n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_log_add_one hn) (by positivity)
  have hsum_size : ∑ t : Fin n, (1 : ℝ) / (algSize A x t : ℝ) ≤
      2 * ∑ t : Fin n, (1 : ℝ) / ((d t : ℝ) + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    have hdeg := algOutDeg_le A hx t
    have hs_pos : 0 < algSize A x t := algSize_pos A x t
    have hdeg_add : d t + 1 ≤ 2 * algSize A x t := by
      change algOutDeg A x t + 1 ≤ 2 * algSize A x t
      omega
    have hdeg_addR : (d t : ℝ) + 1 ≤ 2 * (algSize A x t : ℝ) := by exact_mod_cast hdeg_add
    have hsR : (0 : ℝ) < (algSize A x t : ℝ) := Nat.cast_pos.2 hs_pos
    rw [mul_one_div, div_le_div_iff₀ hsR (by positivity)]
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) + 1 := by
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    linarith
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- Expected size of `algOutput x b` under `algMeasure A x hk` equals `∑ t, algProb A x t`. -/
theorem integral_card_algOutput {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    {x : Fin n → E} (hx : Function.Injective x) (hk : 1 ≤ k) :
    ∫ b, ((algOutput x b).card : ℝ) ∂(algMeasure A x hk) = ∑ t : Fin n, algProb A x t := by
  classical
  have hcard_eq : ∀ b : Fin n → Bool,
      ((algOutput x b).card : ℝ) = ∑ t : Fin n, (if b t = true then (1 : ℝ) else 0) := by
    intro b
    have hout : algOutput x b = (Finset.univ.filter fun t : Fin n ↦ b t = true).image x := by
      ext y
      simp only [mem_algOutput_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hout, Finset.card_image_of_injective _ hx, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hcard_eq]
  have hint_sum : ∀ s : Finset (Fin n),
      ∫ b, (∑ t ∈ s, if b t = true then (1 : ℝ) else 0) ∂(algMeasure A x hk) =
        ∑ t ∈ s, ∫ b, (if b t = true then (1 : ℝ) else 0) ∂(algMeasure A x hk) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have heq' : (fun b : Fin n → Bool ↦ ∑ t ∈ insert a s, if b t = true then (1 : ℝ) else 0) =
          (fun b ↦ (if b a = true then (1 : ℝ) else 0) +
            ∑ t ∈ s, if b t = true then (1 : ℝ) else 0) := by
        ext b; exact Finset.sum_insert ha
      rw [heq', Finset.sum_insert ha, integral_add Integrable.of_finite Integrable.of_finite, ih]
  rw [hint_sum Finset.univ]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hind : (fun b : Fin n → Bool ↦ if b t = true then (1 : ℝ) else 0) =
      Set.indicator {b : Fin n → Bool | b t = true} (fun _ ↦ (1 : ℝ)) := by
    ext b
    simp [Set.indicator_apply]
  rw [hind, integral_indicator_const _ .of_discrete, smul_eq_mul, mul_one]
  rw [Measure.real, algMeasure_coord_true A x hk t,
    ENNReal.toReal_ofReal (algProb_nonneg A x hk t)]

/-- **Theorem `thm:center_complexity`** (`main.tex:525-527, 599-602`):
for any `k ≥ 2`, `n ≥ 1`, injective stream `x : Fin n → E`, and offline `α`-approximation
algorithm `A`, the expected number of centers chosen by Algorithm 1 satisfies
`𝔼[|C|] ≤ 160 * k * log k * OC_k(X) * (log n + 1)`. -/
theorem alg_expected_centers_le {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    {x : Fin n → E} (hx : Function.Injective x) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∫ b, ((algOutput x b).card : ℝ) ∂(algMeasure A x (by omega)) ≤
      160 * (k : ℝ) * Real.log (k : ℝ) *
        (onlineCenterMeasure k (streamDataset x) : ℝ) * (Real.log (n : ℝ) + 1) := by
  have hk1 : 1 ≤ k := by omega
  rw [integral_card_algOutput A hx hk1]
  obtain ⟨I, hI_indep, hI_bound⟩ := exists_indepSet_ge_inv_sizes A hx hn
  have hI_seq := indepSet_is_two_k_seq A hk hI_indep
  have hI_le_oc : I.card ≤ onlineCenterMeasure k (streamDataset x) := by
    apply length_le_onlineCenterMeasure (x := x ∘ (I.orderEmbOfFin rfl)) _ hI_seq
    intro j
    exact (mem_streamDataset_iff x _).2 ⟨(I.orderEmbOfFin rfl) j, rfl⟩
  have hI_le_ocR : (I.card : ℝ) ≤ (onlineCenterMeasure k (streamDataset x) : ℝ) := by
    exact_mod_cast hI_le_oc
  have hlogn_pos : 0 < Real.log (n : ℝ) + 1 := by
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    linarith
  have hsum_inv_le : ∑ t : Fin n, (1 : ℝ) / (algSize A x t : ℝ) ≤
      8 * (onlineCenterMeasure k (streamDataset x) : ℝ) * (Real.log (n : ℝ) + 1) := by
    have h1 := hI_bound.trans hI_le_ocR
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)] at h1
    linarith
  have hklog_nonneg : 0 ≤ 20 * (k : ℝ) * Real.log (k : ℝ) := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk_ge1
    positivity
  calc ∑ t : Fin n, algProb A x t
      ≤ ∑ t : Fin n, 20 * (k : ℝ) * Real.log (k : ℝ) / (algSize A x t : ℝ) :=
        Finset.sum_le_sum fun t _ ↦ algProb_le_ratio A x t
    _ = 20 * (k : ℝ) * Real.log (k : ℝ) * ∑ t : Fin n, (1 : ℝ) / (algSize A x t : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
    _ ≤ 20 * (k : ℝ) * Real.log (k : ℝ) *
          (8 * (onlineCenterMeasure k (streamDataset x) : ℝ) * (Real.log (n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hsum_inv_le hklog_nonneg
    _ = 160 * (k : ℝ) * Real.log (k : ℝ) *
          (onlineCenterMeasure k (streamDataset x) : ℝ) * (Real.log (n : ℝ) + 1) := by ring

/-- **Theorem `thm:main_theorem`** (`main.tex:188-194`):
for any offline `α`-approximation algorithm `A` (`1 ≤ α`), `2 ≤ k`, and nonempty finite dataset
presented in arbitrary order as an injective stream `x : Fin n → E` (`1 ≤ n`), Algorithm 1 returns
a random set of centers `S = algOutput x b` satisfying:
1. With probability at least `0.9`, `S` is nonempty and
   `centersCost (streamDataset x) S ≤ 1358 * α * k ^ 3 * optKMeansCost k (streamDataset x)`.
2. `𝔼[|S|] ≤ 160 * OC_k(X) * k * log k * (log n + 1)`. -/
theorem main_theorem {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    {x : Fin n → E} (hx : Function.Injective x) (hk : 2 ≤ k) (hn : 1 ≤ n) (hα : 1 ≤ α) :
    (9 / 10 : ℝ≥0∞) ≤
      algMeasure A x (by omega)
        {b | (algOutput x b).Nonempty ∧
          centersCost (streamDataset x) (algOutput x b) ≤
            1358 * α * (k : ℝ) ^ 3 * optKMeansCost k (streamDataset x)} ∧
    ∫ b, ((algOutput x b).card : ℝ) ∂(algMeasure A x (by omega)) ≤
      160 * (onlineCenterMeasure k (streamDataset x) : ℝ) * (k : ℝ) * Real.log (k : ℝ) *
        (Real.log (n : ℝ) + 1) := by
  refine ⟨alg_approx_guarantee A hx hk hn hα, ?_⟩
  have h := alg_expected_centers_le A hx hk hn
  linarith

end CenterComplexity

end Papers.arxiv_2012_14512
