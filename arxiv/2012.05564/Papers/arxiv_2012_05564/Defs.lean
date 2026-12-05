module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucian-Ionut Gavrila, Alexandru Popa, "A
   novel algorithm for clearing financial obligations between companies -- an application within
   the Romanian Ministry of Economy", arXiv:2012.05564, https://arxiv.org/abs/2012.05564.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05564.Circuits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definition 1 (Netting Problem), Settlement Semantics, and Conservation Laws

This module formalizes Definition 1 (Netting Problem, `main.tex:157-163`), single-circuit and
sequential settlement, total netted amount, exact weight conservation, active-sequence pruning,
and optimality specifications for `arXiv:2012.05564`.

## Main definitions

- `SimpleCircuit.minWeight`, `settleWeight`, `nettedAmount`: single-circuit settlement
  (`main.tex:158`).
- `settleSeqWeight`, `totalNettedAmount`, `IsActiveSeq`, `posEdgeCount`: sequential settlement of
  an ordered list of circuits (`main.tex:160`).
- `IsOptimalNettingSeq`, `IsOptimalBoundedNettingSeq`, `IsOptimalNettingSeqFrom`: optimality
  specifications for the unrestricted, length-bounded, and pool-restricted netting problems.

## Main results

- `totalNettedAmount_eq_sub_sum`: exact telescoping conservation law relating total netted amount
  to the drop in total graph edge weight.
- `exists_active_subseq`, `IsActiveSeq.nodup_edgeFinset`, `IsActiveSeq.length_le_posEdgeCount`:
  any settlement sequence on nonnegative weights reduces to a duplicate-free active sublist of
  length at most the number of positive-weight edges.
- `negative_weight_breaks_monotonicity`: witness demonstrating why Definition 1 requires the
  paper's §2.2 nonnegativity assumption (`main.tex:245`).
-/

public section

namespace Papers.arxiv_2012_05564

section NettingOperations

variable {V : Type*} {G : Digraph V}

/-- The minimum edge weight `x = min_{e ∈ c} w(e)` along a simple circuit `c` (`main.tex:158`). -/
noncomputable def SimpleCircuit.minWeight [DecidableEq V] (c : SimpleCircuit G)
    (w : V → V → ℝ) : ℝ :=
  (c.edgeFinset.image (fun e ↦ w e.1 e.2)).min' (c.edgeFinset_nonempty.image _)

/-- The minimum weight of `c` is at most the weight of every edge in `c`. -/
theorem SimpleCircuit.minWeight_le [DecidableEq V] (c : SimpleCircuit G) (w : V → V → ℝ)
    {u v : V} (h : (u, v) ∈ c.edges) : c.minWeight w ≤ w u v :=
  Finset.min'_le _ _ (Finset.mem_image.2 ⟨(u, v), (c.mem_edgeFinset_iff _).2 h, rfl⟩)

/-- If every edge in `c` has weight at least `a`, then `a ≤ c.minWeight w`. -/
theorem SimpleCircuit.le_minWeight [DecidableEq V] (c : SimpleCircuit G) (w : V → V → ℝ) {a : ℝ}
    (h : ∀ u v, (u, v) ∈ c.edges → a ≤ w u v) : a ≤ c.minWeight w := by
  refine Finset.le_min' _ _ _ ?_
  intro y hy
  rcases Finset.mem_image.1 hy with ⟨⟨u, v⟩, huv, rfl⟩
  exact h u v ((c.mem_edgeFinset_iff _).1 huv)

/-- Some edge of `c` attains `c.minWeight w`. -/
theorem SimpleCircuit.exists_mem_edges_eq_minWeight [DecidableEq V] (c : SimpleCircuit G)
    (w : V → V → ℝ) : ∃ u v : V, (u, v) ∈ c.edges ∧ w u v = c.minWeight w := by
  have hmem := Finset.min'_mem (c.edgeFinset.image (fun e ↦ w e.1 e.2))
    (c.edgeFinset_nonempty.image _)
  rcases Finset.mem_image.1 hmem with ⟨⟨u, v⟩, huv, heq⟩
  exact ⟨u, v, (c.mem_edgeFinset_iff _).1 huv, heq⟩

/-- On nonnegative edge weights, `c.minWeight w` is nonnegative. -/
theorem SimpleCircuit.minWeight_nonneg [DecidableEq V] (c : SimpleCircuit G) {w : V → V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) : 0 ≤ c.minWeight w :=
  c.le_minWeight w (fun _ _ h ↦ hw _ _ (c.adj_of_mem_edges h))

/-- `c.minWeight w` is strictly positive iff every edge in `c` has strictly positive weight. -/
theorem SimpleCircuit.minWeight_pos_iff [DecidableEq V] (c : SimpleCircuit G) (w : V → V → ℝ) :
    0 < c.minWeight w ↔ ∀ u v, (u, v) ∈ c.edges → 0 < w u v := by
  constructor
  · intro h u v huv
    exact lt_of_lt_of_le h (c.minWeight_le w huv)
  · intro h
    obtain ⟨u, v, huv, heq⟩ := c.exists_mem_edges_eq_minWeight w
    rw [← heq]
    exact h u v huv

/-- Two circuits with identical edge sets have identical minimum edge weight. -/
theorem SimpleCircuit.minWeight_congr_edges [DecidableEq V] {c₁ c₂ : SimpleCircuit G}
    (w : V → V → ℝ) (h : c₁.edgeFinset = c₂.edgeFinset) :
    c₁.minWeight w = c₂.minWeight w := by
  simp only [SimpleCircuit.minWeight, h]

/-- `c.minWeight` depends only on the weights of edges of `G`. -/
theorem SimpleCircuit.minWeight_congr_weight [DecidableEq V] (c : SimpleCircuit G)
    {w₁ w₂ : V → V → ℝ} (h : ∀ u v, G.Adj u v → w₁ u v = w₂ u v) :
    c.minWeight w₁ = c.minWeight w₂ := by
  apply le_antisymm
  · exact c.le_minWeight w₂ (fun u v huv ↦ by
      rw [← h u v (c.adj_of_mem_edges huv)]
      exact c.minWeight_le w₁ huv)
  · exact c.le_minWeight w₁ (fun u v huv ↦ by
      rw [h u v (c.adj_of_mem_edges huv)]
      exact c.minWeight_le w₂ huv)

/-- Monotonicity of `c.minWeight` in the edge weight function. -/
@[gcongr]
theorem SimpleCircuit.minWeight_mono [DecidableEq V] (c : SimpleCircuit G) {w₁ w₂ : V → V → ℝ}
    (h : ∀ u v, G.Adj u v → w₁ u v ≤ w₂ u v) : c.minWeight w₁ ≤ c.minWeight w₂ :=
  c.le_minWeight w₂
    (fun u v huv ↦ le_trans (c.minWeight_le w₁ huv) (h u v (c.adj_of_mem_edges huv)))

/-- Weight function obtained by settling a single simple circuit `c` (`main.tex:158`):
every edge in `c` has its weight decreased by `c.minWeight w`; all other edges are unchanged. -/
noncomputable def settleWeight [DecidableEq V] (w : V → V → ℝ) (c : SimpleCircuit G)
    (u v : V) : ℝ :=
  if (u, v) ∈ c.edges then w u v - c.minWeight w else w u v

/-- Settling decreases edges belonging to `c` by `c.minWeight w`. -/
theorem settleWeight_of_mem [DecidableEq V] (w : V → V → ℝ) (c : SimpleCircuit G) {u v : V}
    (h : (u, v) ∈ c.edges) : settleWeight w c u v = w u v - c.minWeight w := by
  simp [settleWeight, h]

/-- Settling leaves edges outside `c` unchanged. -/
theorem settleWeight_of_notMem [DecidableEq V] (w : V → V → ℝ) (c : SimpleCircuit G) {u v : V}
    (h : (u, v) ∉ c.edges) : settleWeight w c u v = w u v := by
  simp [settleWeight, h]

/-- Settling preserves nonnegativity of edge weights on `G`. -/
theorem settleWeight_nonneg [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) (c : SimpleCircuit G) :
    ∀ u v, G.Adj u v → 0 ≤ settleWeight w c u v := by
  intro u v huv
  by_cases hmem : (u, v) ∈ c.edges
  · rw [settleWeight_of_mem _ _ hmem]
    linarith [c.minWeight_le w hmem]
  · rw [settleWeight_of_notMem _ _ hmem]
    exact hw u v huv

/-- Settling a circuit on nonnegative weights never increases any edge weight. -/
theorem settleWeight_le [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) (c : SimpleCircuit G) (u v : V) :
    settleWeight w c u v ≤ w u v := by
  by_cases hmem : (u, v) ∈ c.edges
  · rw [settleWeight_of_mem _ _ hmem]
    linarith [c.minWeight_nonneg hw]
  · rw [settleWeight_of_notMem _ _ hmem]

/-- Settling a circuit whose minimum weight is `0` leaves all edge weights unchanged. -/
theorem settleWeight_eq_self_of_minWeight_eq_zero [DecidableEq V] {w : V → V → ℝ}
    {c : SimpleCircuit G} (h : c.minWeight w = 0) : settleWeight w c = w := by
  funext u v
  unfold settleWeight
  split_ifs <;> simp [h]

/-- After settling `c`, at least one edge of `c` has remaining weight `0`. -/
theorem exists_mem_edges_settleWeight_eq_zero [DecidableEq V] (w : V → V → ℝ)
    (c : SimpleCircuit G) : ∃ u v : V, (u, v) ∈ c.edges ∧ settleWeight w c u v = 0 := by
  obtain ⟨u, v, huv, heq⟩ := c.exists_mem_edges_eq_minWeight w
  exact ⟨u, v, huv, by rw [settleWeight_of_mem _ _ huv, heq, sub_self]⟩

/-- Immediately after settling `c` on nonnegative weights, `c` has minimum weight `0`. -/
theorem minWeight_settleWeight_self [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) (c : SimpleCircuit G) :
    c.minWeight (settleWeight w c) = 0 := by
  apply le_antisymm
  · obtain ⟨u, v, huv, h0⟩ := exists_mem_edges_settleWeight_eq_zero w c
    calc c.minWeight (settleWeight w c) ≤ settleWeight w c u v := c.minWeight_le _ huv
      _ = 0 := h0
  · exact c.minWeight_nonneg (settleWeight_nonneg hw c)

/-- Two circuits with identical edge sets produce identical post-settlement weights. -/
theorem settleWeight_congr_edges [DecidableEq V] (w : V → V → ℝ) {c₁ c₂ : SimpleCircuit G}
    (h : c₁.edgeFinset = c₂.edgeFinset) : settleWeight w c₁ = settleWeight w c₂ := by
  funext u v
  have hmem : (u, v) ∈ c₁.edges ↔ (u, v) ∈ c₂.edges := by
    rw [← c₁.mem_edgeFinset_iff, ← c₂.mem_edgeFinset_iff, h]
  unfold settleWeight
  rw [c₁.minWeight_congr_edges w h]
  by_cases hv : (u, v) ∈ c₁.edges
  · have hv₂ : (u, v) ∈ c₂.edges := hmem.1 hv
    simp [hv, hv₂]
  · have hv₂ : (u, v) ∉ c₂.edges := fun h' ↦ hv (hmem.2 h')
    simp [hv, hv₂]

/-- Settling edge-disjoint circuits preserves the other circuit's minimum edge weight. -/
theorem minWeight_settleWeight_of_disjoint [DecidableEq V] (w : V → V → ℝ)
    {c₁ c₂ : SimpleCircuit G} (hd : Disjoint c₁.edgeFinset c₂.edgeFinset) :
    c₂.minWeight (settleWeight w c₁) = c₂.minWeight w := by
  have heq : ∀ u v, (u, v) ∈ c₂.edges → settleWeight w c₁ u v = w u v := by
    intro u v huv
    have hnot : (u, v) ∉ c₁.edges := fun h1 ↦
      Finset.disjoint_left.1 hd ((c₁.mem_edgeFinset_iff _).2 h1) ((c₂.mem_edgeFinset_iff _).2 huv)
    exact settleWeight_of_notMem w c₁ hnot
  apply le_antisymm
  · exact c₂.le_minWeight w (fun u v huv ↦ by
      rw [← heq u v huv]
      exact c₂.minWeight_le _ huv)
  · exact c₂.le_minWeight (settleWeight w c₁) (fun u v huv ↦ by
      rw [heq u v huv]
      exact c₂.minWeight_le _ huv)

/-- Settling two edge-disjoint circuits commutes. -/
theorem settleWeight_comm_of_disjoint [DecidableEq V] (w : V → V → ℝ)
    {c₁ c₂ : SimpleCircuit G} (hd : Disjoint c₁.edgeFinset c₂.edgeFinset) :
    settleWeight (settleWeight w c₁) c₂ = settleWeight (settleWeight w c₂) c₁ := by
  funext u v
  have hm₂ : c₂.minWeight (settleWeight w c₁) = c₂.minWeight w :=
    minWeight_settleWeight_of_disjoint w hd
  have hm₁ : c₁.minWeight (settleWeight w c₂) = c₁.minWeight w :=
    minWeight_settleWeight_of_disjoint w hd.symm
  by_cases h1 : (u, v) ∈ c₁.edges
  · have h2 : (u, v) ∉ c₂.edges := fun h ↦
      Finset.disjoint_left.1 hd ((c₁.mem_edgeFinset_iff _).2 h1) ((c₂.mem_edgeFinset_iff _).2 h)
    rw [settleWeight_of_notMem _ _ h2, settleWeight_of_mem _ _ h1,
      settleWeight_of_mem _ _ h1, settleWeight_of_notMem _ _ h2, hm₁]
  · by_cases h2 : (u, v) ∈ c₂.edges
    · rw [settleWeight_of_mem _ _ h2, settleWeight_of_notMem _ _ h1,
        settleWeight_of_notMem _ _ h1, settleWeight_of_mem _ _ h2, hm₂]
    · rw [settleWeight_of_notMem _ _ h2, settleWeight_of_notMem _ _ h1,
        settleWeight_of_notMem _ _ h1, settleWeight_of_notMem _ _ h2]

/-- Total netted amount generated by settling a single simple circuit `c` (`main.tex:158, 313`):
`c.length * c.minWeight w` (the sum of decreases across all edges of `c`). -/
noncomputable def nettedAmount [DecidableEq V] (w : V → V → ℝ) (c : SimpleCircuit G) : ℝ :=
  (c.length : ℝ) * c.minWeight w

/-- Formula expanding `nettedAmount` as circuit length times minimum edge weight. -/
theorem nettedAmount_eq [DecidableEq V] (w : V → V → ℝ) (c : SimpleCircuit G) :
    nettedAmount w c = (c.length : ℝ) * c.minWeight w := by
  rfl

/-- Nonnegativity of `nettedAmount` on nonnegative weights. -/
theorem nettedAmount_nonneg [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) (c : SimpleCircuit G) :
    0 ≤ nettedAmount w c := by
  rw [nettedAmount]
  exact mul_nonneg (Nat.cast_nonneg _) (c.minWeight_nonneg hw)

/-- Two circuits with identical edge sets generate the same netted amount. -/
theorem nettedAmount_congr_edges [DecidableEq V] (w : V → V → ℝ) {c₁ c₂ : SimpleCircuit G}
    (h : c₁.edgeFinset = c₂.edgeFinset) : nettedAmount w c₁ = nettedAmount w c₂ := by
  have hlen : c₁.length = c₂.length := by
    rw [← c₁.card_edgeFinset, ← c₂.card_edgeFinset, h]
  rw [nettedAmount, nettedAmount, hlen, c₁.minWeight_congr_edges w h]

/-- Settling a circuit edge-disjoint from `c₂` leaves `nettedAmount` of `c₂` unchanged. -/
theorem nettedAmount_settleWeight_of_disjoint [DecidableEq V] (w : V → V → ℝ)
    {c₁ c₂ : SimpleCircuit G} (hd : Disjoint c₁.edgeFinset c₂.edgeFinset) :
    nettedAmount (settleWeight w c₁) c₂ = nettedAmount w c₂ := by
  rw [nettedAmount, nettedAmount, minWeight_settleWeight_of_disjoint w hd]

/-- Single-step exact weight conservation: settling `c` reduces the total edge weight of `G` by
precisely `nettedAmount w c`. -/
theorem nettedAmount_eq_sub_sum [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (w : V → V → ℝ) (c : SimpleCircuit G) :
    nettedAmount w c =
      (∑ e ∈ graphEdgeFinset G, w e.1 e.2) -
        (∑ e ∈ graphEdgeFinset G, settleWeight w c e.1 e.2) := by
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ e ∈ graphEdgeFinset G,
      w e.1 e.2 - settleWeight w c e.1 e.2 =
        if e ∈ c.edgeFinset then c.minWeight w else 0 := by
    intro e _
    by_cases hmem : e ∈ c.edgeFinset
    · rw [ite_eq_left_iff.2 (fun h' ↦ absurd hmem h'),
        settleWeight_of_mem _ _ ((c.mem_edgeFinset_iff _).1 hmem)]
      ring
    · rw [ite_eq_right_iff.2 (fun h' ↦ absurd h' hmem),
        settleWeight_of_notMem _ _ (fun h ↦ hmem ((c.mem_edgeFinset_iff _).2 h)), sub_self]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 c.edgeFinset_subset_graphEdgeFinset, Finset.sum_const,
    c.card_edgeFinset, nsmul_eq_mul, nettedAmount]

/-- Edge weight function remaining after sequentially settling an ordered list of circuits
(`main.tex:160`). -/
noncomputable def settleSeqWeight [DecidableEq V] (w : V → V → ℝ) :
    List (SimpleCircuit G) → (V → V → ℝ)
  | [] => w
  | c :: cs => settleSeqWeight (settleWeight w c) cs

/-- Total netted amount generated by sequentially settling an ordered list of circuits
(`main.tex:160`). -/
noncomputable def totalNettedAmount [DecidableEq V] (w : V → V → ℝ) :
    List (SimpleCircuit G) → ℝ
  | [] => 0
  | c :: cs => nettedAmount w c + totalNettedAmount (settleWeight w c) cs

@[simp]
theorem settleSeqWeight_nil [DecidableEq V] (w : V → V → ℝ) :
    settleSeqWeight w ([] : List (SimpleCircuit G)) = w := by
  rfl

@[simp]
theorem settleSeqWeight_cons [DecidableEq V] (w : V → V → ℝ) (c : SimpleCircuit G)
    (cs : List (SimpleCircuit G)) :
    settleSeqWeight w (c :: cs) = settleSeqWeight (settleWeight w c) cs := by
  rfl

@[simp]
theorem totalNettedAmount_nil [DecidableEq V] (w : V → V → ℝ) :
    totalNettedAmount w ([] : List (SimpleCircuit G)) = 0 := by
  rfl

@[simp]
theorem totalNettedAmount_cons [DecidableEq V] (w : V → V → ℝ) (c : SimpleCircuit G)
    (cs : List (SimpleCircuit G)) :
    totalNettedAmount w (c :: cs) =
      nettedAmount w c + totalNettedAmount (settleWeight w c) cs := by
  rfl

/-- Sequential settlement composes over list concatenation. -/
theorem settleSeqWeight_append [DecidableEq V] (w : V → V → ℝ)
    (s₁ s₂ : List (SimpleCircuit G)) :
    settleSeqWeight w (s₁ ++ s₂) = settleSeqWeight (settleSeqWeight w s₁) s₂ := by
  induction s₁ generalizing w with
  | nil => rfl
  | cons c cs ih => exact ih (settleWeight w c)

/-- Total netted amount is additive over list concatenation. -/
theorem totalNettedAmount_append [DecidableEq V] (w : V → V → ℝ)
    (s₁ s₂ : List (SimpleCircuit G)) :
    totalNettedAmount w (s₁ ++ s₂) =
      totalNettedAmount w s₁ + totalNettedAmount (settleSeqWeight w s₁) s₂ := by
  induction s₁ generalizing w with
  | nil => simp
  | cons c cs ih =>
    simp only [List.cons_append, totalNettedAmount_cons, settleSeqWeight_cons]
    rw [ih (settleWeight w c), add_assoc]

/-- Sequential settlement preserves nonnegativity of edge weights on `G`. -/
theorem settleSeqWeight_nonneg [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) (seq : List (SimpleCircuit G)) :
    ∀ u v, G.Adj u v → 0 ≤ settleSeqWeight w seq u v := by
  induction seq generalizing w with
  | nil => exact hw
  | cons c cs ih => exact ih (settleWeight_nonneg hw c)

/-- Sequential settlement on nonnegative weights never increases any edge weight. -/
theorem settleSeqWeight_le [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) (seq : List (SimpleCircuit G)) (u v : V) :
    settleSeqWeight w seq u v ≤ w u v := by
  induction seq generalizing w with
  | nil => exact le_rfl
  | cons c cs ih =>
    exact le_trans (ih (settleWeight_nonneg hw c)) (settleWeight_le hw c u v)

/-- Sequential settlement leaves edges outside all circuits in `seq` unchanged. -/
theorem settleSeqWeight_of_forall_notMem [DecidableEq V] (w : V → V → ℝ)
    (seq : List (SimpleCircuit G)) {u v : V} (h : ∀ c ∈ seq, (u, v) ∉ c.edges) :
    settleSeqWeight w seq u v = w u v := by
  induction seq generalizing w with
  | nil => rfl
  | cons c cs ih =>
    rw [settleSeqWeight_cons, ih _ (fun c' hc' ↦ h c' (List.mem_cons_of_mem c hc')),
      settleWeight_of_notMem _ _ (h c List.mem_cons_self)]

/-- Total netted amount is nonnegative on nonnegative edge weights. -/
theorem totalNettedAmount_nonneg [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) (seq : List (SimpleCircuit G)) :
    0 ≤ totalNettedAmount w seq := by
  induction seq generalizing w with
  | nil => exact le_rfl
  | cons c cs ih =>
    exact add_nonneg (nettedAmount_nonneg hw c) (ih (settleWeight_nonneg hw c))

/-- Exact telescoping conservation law: the total netted amount of any sequence `seq` equals the
exact drop in total edge weight across `G`. -/
theorem totalNettedAmount_eq_sub_sum [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (w : V → V → ℝ) (seq : List (SimpleCircuit G)) :
    totalNettedAmount w seq =
      (∑ e ∈ graphEdgeFinset G, w e.1 e.2) -
        (∑ e ∈ graphEdgeFinset G, settleSeqWeight w seq e.1 e.2) := by
  induction seq generalizing w with
  | nil => simp
  | cons c cs ih =>
    rw [totalNettedAmount_cons, settleSeqWeight_cons, nettedAmount_eq_sub_sum w c,
      ih (settleWeight w c)]
    ring

/-- On nonnegative weights, any settlement sequence nets at most the total initial edge weight. -/
theorem totalNettedAmount_le_sum_weights [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {w : V → V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) (seq : List (SimpleCircuit G)) :
    totalNettedAmount w seq ≤ ∑ e ∈ graphEdgeFinset G, w e.1 e.2 := by
  rw [totalNettedAmount_eq_sub_sum w seq]
  have hnonneg : 0 ≤ ∑ e ∈ graphEdgeFinset G, settleSeqWeight w seq e.1 e.2 :=
    Finset.sum_nonneg (fun e he ↦
      settleSeqWeight_nonneg hw seq e.1 e.2 ((mem_graphEdgeFinset_iff G e).1 he))
  linarith

/-- `totalNettedAmount` depends only on the edge weights of `G`. -/
theorem totalNettedAmount_congr_weight [DecidableEq V] {w₁ w₂ : V → V → ℝ}
    (h : ∀ u v, G.Adj u v → w₁ u v = w₂ u v) (seq : List (SimpleCircuit G)) :
    totalNettedAmount w₁ seq = totalNettedAmount w₂ seq := by
  induction seq generalizing w₁ w₂ with
  | nil => rfl
  | cons c cs ih =>
    have hm : c.minWeight w₁ = c.minWeight w₂ := c.minWeight_congr_weight h
    have hstep : ∀ u v, G.Adj u v → settleWeight w₁ c u v = settleWeight w₂ c u v := by
      intro u v huv
      unfold settleWeight
      rw [h u v huv, hm]
    simp only [totalNettedAmount_cons, nettedAmount, hm, ih hstep]

/-! ### Active settlement sequences, deduplication, and positive-edge depletion -/

/-- A settlement sequence is *active* if every circuit in the sequence has strictly positive
minimum edge weight at the step when it is settled. -/
def IsActiveSeq [DecidableEq V] (w : V → V → ℝ) : List (SimpleCircuit G) → Prop
  | [] => True
  | c :: cs => 0 < c.minWeight w ∧ IsActiveSeq (settleWeight w c) cs

/-- The empty settlement sequence is always active. -/
@[simp]
theorem isActiveSeq_nil [DecidableEq V] (w : V → V → ℝ) :
    IsActiveSeq w ([] : List (SimpleCircuit G)) := by
  trivial

/-- Cons characterization of `IsActiveSeq`. -/
theorem isActiveSeq_cons_iff [DecidableEq V] (w : V → V → ℝ) (c : SimpleCircuit G)
    (cs : List (SimpleCircuit G)) :
    IsActiveSeq w (c :: cs) ↔ 0 < c.minWeight w ∧ IsActiveSeq (settleWeight w c) cs := by
  rfl

/-- The number of strictly positive-weight edges of `G` under weight function `w`. -/
noncomputable def posEdgeCount [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) : ℕ :=
  ((graphEdgeFinset G).filter (fun e ↦ 0 < w e.1 e.2)).card

/-- Settling an active circuit strictly decreases `posEdgeCount`. -/
theorem posEdgeCount_settleWeight_lt [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {w : V → V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) {c : SimpleCircuit G}
    (hpos : 0 < c.minWeight w) :
    posEdgeCount G (settleWeight w c) < posEdgeCount G w := by
  unfold posEdgeCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨u, v, huv, h0⟩ := exists_mem_edges_settleWeight_eq_zero w c
    refine ⟨(u, v), ?_, ?_⟩
    · rw [Finset.mem_filter, mem_graphEdgeFinset_iff]
      exact ⟨c.adj_of_mem_edges huv, lt_of_lt_of_le hpos (c.minWeight_le w huv)⟩
    · rw [Finset.mem_filter]
      intro h
      linarith [h.2, h0]
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨he.1, lt_of_lt_of_le he.2 (settleWeight_le hw c e.1 e.2)⟩

/-- An active sequence on nonnegative weights has length at most `posEdgeCount G w`. -/
theorem IsActiveSeq.length_le_posEdgeCount [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {w : V → V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) {seq : List (SimpleCircuit G)}
    (ha : IsActiveSeq w seq) : seq.length ≤ posEdgeCount G w := by
  induction seq generalizing w with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    have hlt := posEdgeCount_settleWeight_lt hw ha.1
    have hle := ih (settleWeight_nonneg hw c) ha.2
    simp only [List.length_cons]
    omega

/-- In an active sequence on nonnegative weights, no two circuits share the same edge set. -/
theorem IsActiveSeq.nodup_edgeFinset [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) {seq : List (SimpleCircuit G)}
    (ha : IsActiveSeq w seq) : (seq.map SimpleCircuit.edgeFinset).Nodup := by
  induction seq generalizing w with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (settleWeight_nonneg hw c) ha.2⟩
    intro hmem
    rcases List.mem_map.1 hmem with ⟨c', hc', heq⟩
    obtain ⟨u, v, huv, h0⟩ := exists_mem_edges_settleWeight_eq_zero w c
    have huv' : (u, v) ∈ c'.edges :=
      (c'.mem_edgeFinset_iff _).1 (heq ▸ (c.mem_edgeFinset_iff _).2 huv)
    have hstay : ∀ {w' : V → V → ℝ} (l : List (SimpleCircuit G)),
        (∀ x y, G.Adj x y → 0 ≤ w' x y) → w' u v = 0 → IsActiveSeq w' l → c' ∉ l := by
      intro w' l
      induction l generalizing w' with
      | nil => simp
      | cons d ds ihd =>
        intro hw' h0' had hmem'
        rcases List.mem_cons.1 hmem' with rfl | hds
        · have hle : c'.minWeight w' ≤ w' u v := c'.minWeight_le w' huv'
          linarith [had.1]
        · have h0'' : settleWeight w' d u v = 0 := by
            apply le_antisymm
            · exact le_trans (settleWeight_le hw' d u v) (le_of_eq h0')
            · exact settleWeight_nonneg hw' d u v (c.adj_of_mem_edges huv)
          exact ihd (settleWeight_nonneg hw' d) h0'' had.2 hds
    exact hstay cs (settleWeight_nonneg hw c) h0 ha.2 hc'

/-- An active sequence on nonnegative weights has no duplicate circuits. -/
theorem IsActiveSeq.nodup [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) {seq : List (SimpleCircuit G)}
    (ha : IsActiveSeq w seq) : seq.Nodup :=
  List.Nodup.of_map SimpleCircuit.edgeFinset (ha.nodup_edgeFinset hw)

/-- Any settlement sequence on nonnegative weights can be pruned to an active sublist achieving
the exact same final weights and total netted amount. -/
theorem exists_active_subseq [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) (seq : List (SimpleCircuit G)) :
    ∃ seq' : List (SimpleCircuit G), List.Sublist seq' seq ∧ IsActiveSeq w seq' ∧
      settleSeqWeight w seq' = settleSeqWeight w seq ∧
      totalNettedAmount w seq' = totalNettedAmount w seq := by
  induction seq generalizing w with
  | nil => exact ⟨[], .slnil, trivial, rfl, rfl⟩
  | cons c cs ih =>
    have hnn := c.minWeight_nonneg hw
    rcases lt_or_eq_of_le hnn with hpos | hzero
    · obtain ⟨cs', hsub, hact, hwt, htot⟩ := ih (settleWeight_nonneg hw c)
      exact ⟨c :: cs', List.Sublist.cons_cons c hsub, ⟨hpos, hact⟩, hwt, by
        simp [htot]⟩
    · have hzero' : c.minWeight w = 0 := hzero.symm
      have hsw : settleWeight w c = w := settleWeight_eq_self_of_minWeight_eq_zero hzero'
      obtain ⟨cs', hsub, hact, hwt, htot⟩ := ih hw
      refine ⟨cs', List.Sublist.cons c hsub, hact, ?_, ?_⟩
      · simpa [hsw] using hwt
      · simp [nettedAmount, hzero', hsw, htot]

/-- Replacing every circuit in a settlement sequence by another circuit with the same edge set
preserves both final edge weights and total netted amount. -/
theorem totalNettedAmount_congr_edgeFinset [DecidableEq V] (w : V → V → ℝ)
    {s₁ s₂ : List (SimpleCircuit G)}
    (h : List.Forall₂ (fun c₁ c₂ ↦ c₁.edgeFinset = c₂.edgeFinset) s₁ s₂) :
    settleSeqWeight w s₁ = settleSeqWeight w s₂ ∧
      totalNettedAmount w s₁ = totalNettedAmount w s₂ := by
  induction h generalizing w with
  | nil => exact ⟨rfl, rfl⟩
  | @cons c₁ c₂ cs₁ cs₂ hc _ ih =>
    have hsw := settleWeight_congr_edges w hc
    have hna := nettedAmount_congr_edges w hc
    obtain ⟨h1, h2⟩ := ih (settleWeight w c₁)
    constructor
    · simp only [settleSeqWeight_cons, ← hsw]
      exact h1
    · simp only [totalNettedAmount_cons, hna, ← hsw, h2]

/-! ### Optimality specifications for the Netting Problem (`main.tex:157-163`) -/

/-- A sequence `seq` is optimal for the unrestricted Netting Problem on `(G, w)` (`main.tex:160`)
if no finite sequence of simple circuits achieves a larger total netted amount. -/
def IsOptimalNettingSeq [DecidableEq V] (G : Digraph V) (w : V → V → ℝ)
    (seq : List (SimpleCircuit G)) : Prop :=
  ∀ σ : List (SimpleCircuit G), totalNettedAmount w σ ≤ totalNettedAmount w seq

/-- Characterization of unrestricted netting optimality. -/
theorem isOptimalNettingSeq_iff [DecidableEq V] (G : Digraph V) (w : V → V → ℝ)
    (seq : List (SimpleCircuit G)) :
    IsOptimalNettingSeq G w seq ↔
      ∀ σ : List (SimpleCircuit G), totalNettedAmount w σ ≤ totalNettedAmount w seq := by
  rfl

/-- A sequence `seq` is optimal for the length-bounded Netting Problem (`main.tex:309`) with
maximum circuit length `L` if every circuit in `seq` has length `≤ L` and no sequence of
circuits of length `≤ L` achieves a larger total netted amount. -/
def IsOptimalBoundedNettingSeq [DecidableEq V] (G : Digraph V) (w : V → V → ℝ) (L : ℕ)
    (seq : List (SimpleCircuit G)) : Prop :=
  (∀ c ∈ seq, c.length ≤ L) ∧
    ∀ σ : List (SimpleCircuit G), (∀ c ∈ σ, c.length ≤ L) →
      totalNettedAmount w σ ≤ totalNettedAmount w seq

/-- Characterization of length-bounded netting optimality. -/
theorem isOptimalBoundedNettingSeq_iff [DecidableEq V] (G : Digraph V) (w : V → V → ℝ) (L : ℕ)
    (seq : List (SimpleCircuit G)) :
    IsOptimalBoundedNettingSeq G w L seq ↔
      (∀ c ∈ seq, c.length ≤ L) ∧
        ∀ σ : List (SimpleCircuit G), (∀ c ∈ σ, c.length ≤ L) →
          totalNettedAmount w σ ≤ totalNettedAmount w seq := by
  rfl

/-- A sequence `seq` is optimal relative to a circuit pool `pool` (`main.tex:318`) if every circuit
in `seq` belongs to `pool` and no sequence of circuits from `pool` achieves a larger total netted
amount. -/
def IsOptimalNettingSeqFrom [DecidableEq V] (G : Digraph V) (w : V → V → ℝ)
    (pool : List (SimpleCircuit G)) (seq : List (SimpleCircuit G)) : Prop :=
  (∀ c ∈ seq, c ∈ pool) ∧
    ∀ σ : List (SimpleCircuit G), (∀ c ∈ σ, c ∈ pool) →
      totalNettedAmount w σ ≤ totalNettedAmount w seq

/-- Characterization of pool-restricted netting optimality. -/
theorem isOptimalNettingSeqFrom_iff [DecidableEq V] (G : Digraph V) (w : V → V → ℝ)
    (pool : List (SimpleCircuit G)) (seq : List (SimpleCircuit G)) :
    IsOptimalNettingSeqFrom G w pool seq ↔
      (∀ c ∈ seq, c ∈ pool) ∧
        ∀ σ : List (SimpleCircuit G), (∀ c ∈ σ, c ∈ pool) →
          totalNettedAmount w σ ≤ totalNettedAmount w seq := by
  rfl

/-- Witness for why Definition 1 (`main.tex:158`) requires the paper's §2.2 nonnegativity
assumption (`main.tex:245`): with a negative edge weight on a 2-cycle, settling yields a negative
netted amount and increases the opposite edge weight. -/
theorem negative_weight_breaks_monotonicity :
    let G : Digraph (Fin 2) := ⟨fun u v ↦ u ≠ v⟩
    let w : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = 0 ∧ v = 1 then -1 else 1
    let c : SimpleCircuit G :=
      SimpleCircuit.ofCycleList (s := (0 : Fin 2)) (rest := [1]) (by decide) (by
        simp [G])
    nettedAmount w c < 0 ∧ w 1 0 < settleWeight w c 1 0 := by
  intro G w c
  have he : c.edges = [(0, 1), (1, 0)] := by
    rw [SimpleCircuit.edges_eq_zip, SimpleCircuit.vertices_ofCycleList]
    rfl
  have hmin : c.minWeight w = -1 := by
    apply le_antisymm
    · calc c.minWeight w ≤ w 0 1 := c.minWeight_le w (by simp [he])
        _ = -1 := by simp [w]
    · refine c.le_minWeight w ?_
      intro u v huv
      rw [he] at huv
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [w]
  have hlen : c.length = 2 := by
    rw [SimpleCircuit.length_ofCycleList]
    rfl
  constructor
  · rw [nettedAmount, hlen, hmin]
    norm_num
  · rw [settleWeight_of_mem _ _ (by simp [he]), hmin]
    simp [w]

end NettingOperations

end Papers.arxiv_2012_05564
