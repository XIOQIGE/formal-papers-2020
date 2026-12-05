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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2012_05564.Johnson
public import Papers.arxiv_2012_05564.Tarjan
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Phase 4: Circuit Settlement Order Optimization and End-to-End 4-Phase Pipeline

This module formalizes Section 2.3 (Algorithm 4, `main.tex:311-351`) and the complete four-phase
netting pipeline (`main.tex:131-137, 318`) of `arXiv:2012.05564`. Worked examples and Phase 4
counterexamples live in `Papers.arxiv_2012_05564.Examples`.

## Main definitions

- `circuitIntersectionGraph`: undirected simple graph on `SimpleCircuit G` connecting distinct-edge
  circuits that share at least one directed edge (`main.tex:315`).
- `interMinWeight`, `extMinWeight`: minimum edge weights on the shared and external parts of two
  intersecting circuits (`main.tex:315-317`).
- `optFrom`: literal single-root invocation `OptimizationAlgorithm(v)` (`main.tex:318, 326`).
- `optimizeNetting`: repaired multi-root exhaustive backtracking optimizer (`main.tex:318-343`).
- `runNettingPipeline`: end-to-end 4-phase netting pipeline (Digraph → repaired Tarjan SCCs →
  repaired length-bounded Johnson circuits → repaired multi-root backtracking optimization).

## Main results

- `minWeight_settleWeight_eq_min_inter_ext`, `minWeight_settleWeight_eq_zero_of_minWeight_eq_inter`:
  exact single-step circuit-intersection reduction law (`main.tex:317`).
- `optimizeNetting_optimal`: repaired multi-root Algorithm 4 returns an active optimal settlement
  sequence over any circuit pool (`IsOptimalNettingSeqFrom`).
- `runNettingPipeline_optimal_bounded`, `runNettingPipeline_optimal_unrestricted`: global
  optimality of the full 4-phase pipeline for both length-bounded (`main.tex:309`) and unrestricted
  (`main.tex:157-163`) Netting Problems.
- `bounded_netting_strictly_suboptimal_witness`: sharpness separation proving that length bound
  `L` can strictly lose netting volume compared to the unrestricted problem.
-/

public section

namespace Papers.arxiv_2012_05564

open Cslib.Algorithms.Lean.DFS

/-! ### Circuit intersection graph and single-step reduction formula (`main.tex:315-317`) -/

section CircuitIntersection

variable {V : Type*} {G : Digraph V}

/-- The undirected circuit intersection graph (`main.tex:315`): vertices are simple circuits of `G`,
and two circuits are adjacent iff they have distinct edge sets with nonempty intersection. -/
def circuitIntersectionGraph [DecidableEq V] (G : Digraph V) : SimpleGraph (SimpleCircuit G) where
  Adj c₁ c₂ := c₁.edgeFinset ≠ c₂.edgeFinset ∧ (c₁.edgeFinset ∩ c₂.edgeFinset).Nonempty
  symm := ⟨fun c₁ c₂ h ↦ ⟨h.1.symm, Finset.inter_comm c₁.edgeFinset c₂.edgeFinset ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Characterization of adjacency in `circuitIntersectionGraph`. -/
theorem circuitIntersectionGraph_adj_iff [DecidableEq V] (c₁ c₂ : SimpleCircuit G) :
    (circuitIntersectionGraph G).Adj c₁ c₂ ↔
      c₁.edgeFinset ≠ c₂.edgeFinset ∧ (c₁.edgeFinset ∩ c₂.edgeFinset).Nonempty := by
  rfl

/-- Two simple circuits with distinct edge sets cannot have one edge set contained in the other,
so `c₂.edgeFinset \ c₁.edgeFinset` is nonempty. -/
theorem sdiff_edgeFinset_nonempty_of_ne [DecidableEq V] {c₁ c₂ : SimpleCircuit G}
    (hne : c₁.edgeFinset ≠ c₂.edgeFinset) : (c₂.edgeFinset \ c₁.edgeFinset).Nonempty := by
  rw [Finset.sdiff_nonempty]
  intro hsub
  exact hne (SimpleCircuit.edgeFinset_eq_of_subset hsub).symm

/-- Weight of the intersection edge between intersecting circuits `c₁` and `c₂` (`main.tex:315`):
the minimum edge weight over `c₁.edgeFinset ∩ c₂.edgeFinset`. -/
noncomputable def interMinWeight [DecidableEq V] (w : V → V → ℝ) (c₁ c₂ : SimpleCircuit G)
    (h : (c₁.edgeFinset ∩ c₂.edgeFinset).Nonempty) : ℝ :=
  (c₁.edgeFinset ∩ c₂.edgeFinset).inf' h (fun e ↦ w e.1 e.2)

/-- Minimum edge weight of `c₂` outside its intersection with `c₁` (`main.tex:317`). -/
noncomputable def extMinWeight [DecidableEq V] (w : V → V → ℝ) (c₂ c₁ : SimpleCircuit G)
    (h : (c₂.edgeFinset \ c₁.edgeFinset).Nonempty) : ℝ :=
  (c₂.edgeFinset \ c₁.edgeFinset).inf' h (fun e ↦ w e.1 e.2)

/-- **Single-step intersection reduction law (`main.tex:317`)**: after settling `c₁`, the remaining
minimum edge weight of an intersecting distinct-edge circuit `c₂` equals the minimum of the
reduced intersection weight `interMinWeight w c₁ c₂ - c₁.minWeight w` and the external minimum
weight `extMinWeight w c₂ c₁`. -/
theorem minWeight_settleWeight_eq_min_inter_ext [DecidableEq V] (w : V → V → ℝ)
    (c₁ c₂ : SimpleCircuit G) (hinter : (c₁.edgeFinset ∩ c₂.edgeFinset).Nonempty)
    (hne : c₁.edgeFinset ≠ c₂.edgeFinset) :
    c₂.minWeight (settleWeight w c₁) =
      min (interMinWeight w c₁ c₂ hinter - c₁.minWeight w)
        (extMinWeight w c₂ c₁ (sdiff_edgeFinset_nonempty_of_ne hne)) := by
  set hext := sdiff_edgeFinset_nonempty_of_ne hne
  apply le_antisymm
  · rw [le_min_iff]
    constructor
    · rw [le_sub_iff_add_le]
      unfold interMinWeight
      obtain ⟨e, he_in, he_eq⟩ := Finset.exists_mem_eq_inf' hinter (fun e : V × V ↦ w e.1 e.2)
      rw [Finset.mem_inter] at he_in
      have he₁ : e ∈ c₁.edges := (c₁.mem_edgeFinset_iff _).1 he_in.1
      have he₂ : e ∈ c₂.edges := (c₂.mem_edgeFinset_iff _).1 he_in.2
      have hle : c₂.minWeight (settleWeight w c₁) ≤ settleWeight w c₁ e.1 e.2 :=
        c₂.minWeight_le _ he₂
      rw [settleWeight_of_mem _ _ he₁, ← he_eq] at hle
      linarith
    · unfold extMinWeight
      obtain ⟨e, he_sd, he_eq⟩ := Finset.exists_mem_eq_inf' hext (fun e : V × V ↦ w e.1 e.2)
      rw [Finset.mem_sdiff] at he_sd
      have he₂ : e ∈ c₂.edges := (c₂.mem_edgeFinset_iff _).1 he_sd.1
      have he₁ : e ∉ c₁.edges := fun h ↦ he_sd.2 ((c₁.mem_edgeFinset_iff _).2 h)
      have hle : c₂.minWeight (settleWeight w c₁) ≤ settleWeight w c₁ e.1 e.2 :=
        c₂.minWeight_le _ he₂
      rw [settleWeight_of_notMem _ _ he₁, ← he_eq] at hle
      exact hle
  · refine c₂.le_minWeight (settleWeight w c₁) ?_
    intro u v huv
    by_cases h1 : (u, v) ∈ c₁.edges
    · rw [settleWeight_of_mem _ _ h1]
      have hmem : (u, v) ∈ c₁.edgeFinset ∩ c₂.edgeFinset :=
        Finset.mem_inter.2 ⟨(c₁.mem_edgeFinset_iff _).2 h1, (c₂.mem_edgeFinset_iff _).2 huv⟩
      have hle : interMinWeight w c₁ c₂ hinter ≤ w u v :=
        Finset.inf'_le (f := fun e : V × V ↦ w e.1 e.2) hmem
      exact le_trans (min_le_left _ _) (sub_le_sub_right hle _)
    · rw [settleWeight_of_notMem _ _ h1]
      have hmem : (u, v) ∈ c₂.edgeFinset \ c₁.edgeFinset :=
        Finset.mem_sdiff.2 ⟨(c₂.mem_edgeFinset_iff _).2 huv,
          fun h ↦ h1 ((c₁.mem_edgeFinset_iff _).1 h)⟩
      have hle : extMinWeight w c₂ c₁ hext ≤ w u v :=
        Finset.inf'_le (f := fun e : V × V ↦ w e.1 e.2) hmem
      exact le_trans (min_le_right _ _) hle

/-- **Intersection depletion corollary (`main.tex:317`)**: on nonnegative weights, if settling `c₁`
consumes the entire minimum weight of its intersection with `c₂` (i.e., `c₁.minWeight w` equals
`interMinWeight w c₁ c₂`), then `c₂` drops to zero (`c₂.minWeight (settleWeight w c₁) = 0`). -/
theorem minWeight_settleWeight_eq_zero_of_minWeight_eq_inter [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) (c₁ c₂ : SimpleCircuit G)
    (hinter : (c₁.edgeFinset ∩ c₂.edgeFinset).Nonempty) (hne : c₁.edgeFinset ≠ c₂.edgeFinset)
    (heq : c₁.minWeight w = interMinWeight w c₁ c₂ hinter) :
    c₂.minWeight (settleWeight w c₁) = 0 := by
  rw [minWeight_settleWeight_eq_min_inter_ext w c₁ c₂ hinter hne, heq, sub_self, min_eq_left]
  refine Finset.le_inf' (sdiff_edgeFinset_nonempty_of_ne hne) _ ?_
  intro e he
  have he₂ : e ∈ c₂.edges := (c₂.mem_edgeFinset_iff _).1 (Finset.mem_sdiff.1 he).1
  exact hw e.1 e.2 (c₂.adj_of_mem_edges he₂)

/-- Numerical specialization stated in `main.tex:317`: when the intersection minimum is `200` and
`c₁` settles `150` per edge, `c₂`'s new minimum per edge is `min 50 (extMinWeight w c₂ c₁ _)`. -/
theorem minWeight_settleWeight_example_200_150 [DecidableEq V] (w : V → V → ℝ)
    (c₁ c₂ : SimpleCircuit G) (hinter : (c₁.edgeFinset ∩ c₂.edgeFinset).Nonempty)
    (hne : c₁.edgeFinset ≠ c₂.edgeFinset)
    (h200 : interMinWeight w c₁ c₂ hinter = 200) (h150 : c₁.minWeight w = 150) :
    c₂.minWeight (settleWeight w c₁) =
      min 50 (extMinWeight w c₂ c₁ (sdiff_edgeFinset_nonempty_of_ne hne)) := by
  rw [minWeight_settleWeight_eq_min_inter_ext w c₁ c₂ hinter hne, h200, h150]
  norm_num

end CircuitIntersection

/-! ### Phase 4: Backtracking settlement order optimizer (Algorithm 4, `main.tex:318-343`) -/

section OptimizationAlgorithm

variable {V : Type*} {G : Digraph V}

/-- Select whichever of `s₁`, `s₂` yields the larger `totalNettedAmount` under weight `w`
(breaking ties in favor of `s₁`). -/
noncomputable def betterSeq [DecidableEq V] (w : V → V → ℝ)
    (s₁ s₂ : List (SimpleCircuit G)) : List (SimpleCircuit G) :=
  @ite _ (totalNettedAmount w s₂ ≤ totalNettedAmount w s₁) (Classical.propDecidable _) s₁ s₂

private theorem totalNettedAmount_betterSeq_left [DecidableEq V] (w : V → V → ℝ)
    (s₁ s₂ : List (SimpleCircuit G)) :
    totalNettedAmount w s₁ ≤ totalNettedAmount w (betterSeq w s₁ s₂) := by
  unfold betterSeq
  split_ifs with h
  · exact le_rfl
  · linarith

private theorem totalNettedAmount_betterSeq_right [DecidableEq V] (w : V → V → ℝ)
    (s₁ s₂ : List (SimpleCircuit G)) :
    totalNettedAmount w s₂ ≤ totalNettedAmount w (betterSeq w s₁ s₂) := by
  unfold betterSeq
  split_ifs with h
  · exact h
  · exact le_rfl

private theorem betterSeq_eq_left_or_right [DecidableEq V] (w : V → V → ℝ)
    (s₁ s₂ : List (SimpleCircuit G)) :
    betterSeq w s₁ s₂ = s₁ ∨ betterSeq w s₁ s₂ = s₂ := by
  unfold betterSeq
  split_ifs <;> simp

/-- Fuel-indexed recursive backtracking core of Algorithm 4 (`main.tex:322-343`): explores every
active starting circuit `v` in `pool`, settles `v`, prunes all circuits whose updated minimum edge
weight is no longer strictly positive (guaranteed to exclude `v`, strictly decreasing pool size),
and recursively optimizes the remaining active pool. -/
noncomputable def optimizePoolAux [DecidableEq V] :
    ℕ → (V → V → ℝ) → List (SimpleCircuit G) → List (SimpleCircuit G)
  | 0, _, _ => []
  | fuel + 1, w, pool =>
    let active := pool.filter (fun c ↦ @decide (0 < c.minWeight w) (Classical.propDecidable _))
    active.foldl (fun best v ↦
      let w' := settleWeight w v
      let rem := active.filter (fun c ↦ @decide (0 < c.minWeight w') (Classical.propDecidable _))
      let cand := v :: optimizePoolAux fuel w' rem
      betterSeq w best cand) []

/-- Literal single-root Algorithm 4 call (`OptimizationAlgorithm(v)` from `main.tex:318, 326`):
commits to settling the chosen starting circuit `v` first, then runs exhaustive backtracking on
the remaining active circuits in `pool`. -/
noncomputable def optFrom [DecidableEq V] (w : V → V → ℝ) (v : SimpleCircuit G)
    (pool : List (SimpleCircuit G)) : List (SimpleCircuit G) :=
  @ite _ (0 < v.minWeight w) (Classical.propDecidable _)
    (let w' := settleWeight w v
     let rem := pool.filter (fun c ↦ @decide (0 < c.minWeight w') (Classical.propDecidable _))
     v :: optimizePoolAux pool.length w' rem)
    []

/-- If settling `v` leaves no circuit in `pool` with strictly positive minimum weight, then
single-root `optFrom w v pool` terminates immediately with `[v]`. -/
theorem optFrom_eq_singleton_of_forall_not_pos [DecidableEq V] (w : V → V → ℝ)
    (v : SimpleCircuit G) (pool : List (SimpleCircuit G)) (hv : 0 < v.minWeight w)
    (hnil : ∀ c ∈ pool, ¬ (0 < c.minWeight (settleWeight w v))) :
    optFrom w v pool = [v] := by
  classical
  unfold optFrom
  rw [ite_eq_left_iff.2 (fun h ↦ absurd hv h)]
  have hrem : pool.filter (fun c ↦ decide (0 < c.minWeight (settleWeight w v))) = [] :=
    List.filter_eq_nil_iff.2 (fun c hc ↦ by simpa using hnil c hc)
  dsimp only
  rw [hrem]
  cases pool.length <;> simp [optimizePoolAux]

/-- Repaired multi-root Algorithm 4 (`main.tex:318-343`): tries every active circuit in `pool` as
the initial settlement root and returns a globally optimal active settlement order over `pool`. -/
noncomputable def optimizeNetting [DecidableEq V] (w : V → V → ℝ)
    (pool : List (SimpleCircuit G)) : List (SimpleCircuit G) :=
  optimizePoolAux pool.length w pool

/-- Every circuit appearing in an active sequence on nonnegative weights must already have
strictly positive minimum weight under the initial weight function `w`. -/
private theorem pos_minWeight_of_mem_isActiveSeq [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) {seq : List (SimpleCircuit G)}
    (hact : IsActiveSeq w seq) : ∀ c ∈ seq, 0 < c.minWeight w := by
  induction seq generalizing w with
  | nil => simp
  | cons d ds ih =>
    rw [isActiveSeq_cons_iff] at hact
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hds
    · exact hact.1
    · have hpos' : 0 < c.minWeight (settleWeight w d) :=
        ih (settleWeight_nonneg hw d) hact.2 c hds
      exact lt_of_lt_of_le hpos' (c.minWeight_mono (fun u v _ ↦ settleWeight_le hw d u v))

/-- Full inductive specification of `optimizePoolAux`: whenever `fuel ≥ pool.length` and `w` is
nonnegative on `G`, `optimizePoolAux fuel w pool` returns an active sequence of circuits in `pool`
maximizing `totalNettedAmount` over all sequences drawn from `pool`. -/
private theorem optimizePoolAux_spec [DecidableEq V] :
    ∀ (fuel : ℕ) (w : V → V → ℝ) (pool : List (SimpleCircuit G)),
      (∀ u v, G.Adj u v → 0 ≤ w u v) →
      pool.length ≤ fuel →
      let seq := optimizePoolAux fuel w pool
      IsActiveSeq w seq ∧
        (∀ c ∈ seq, c ∈ pool) ∧
        ∀ σ : List (SimpleCircuit G), (∀ c ∈ σ, c ∈ pool) →
          totalNettedAmount w σ ≤ totalNettedAmount w seq
  | 0, w, pool, hw, hlen => by
    have hnil : pool = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    refine ⟨isActiveSeq_nil w, by simp [optimizePoolAux], ?_⟩
    intro σ hσ
    cases σ with
    | nil => simp [optimizePoolAux]
    | cons c cs => exact absurd (hσ c List.mem_cons_self) List.not_mem_nil
  | fuel + 1, w, pool, hw, hlen => by
    classical
    unfold optimizePoolAux
    dsimp only
    set active := pool.filter (fun c ↦ decide (0 < c.minWeight w))
    set step : List (SimpleCircuit G) → SimpleCircuit G → List (SimpleCircuit G) :=
      fun best v ↦
        let w' := settleWeight w v
        let rem := active.filter (fun c ↦ decide (0 < c.minWeight w'))
        let cand := v :: optimizePoolAux fuel w' rem
        betterSeq w best cand
    have hactive_sub : ∀ c ∈ active, c ∈ pool ∧ 0 < c.minWeight w := by
      intro c hc
      simpa [active] using hc
    have hactive_len : active.length ≤ fuel + 1 :=
      le_trans (List.length_filter_le _ _) hlen
    have hcand_props : ∀ v ∈ active,
        let w' := settleWeight w v
        let rem := active.filter (fun c ↦ decide (0 < c.minWeight w'))
        let cand := v :: optimizePoolAux fuel w' rem
        IsActiveSeq w cand ∧
          (∀ c ∈ cand, c ∈ pool) ∧
          ∀ tail : List (SimpleCircuit G), (∀ c ∈ tail, c ∈ rem) →
            totalNettedAmount w (v :: tail) ≤ totalNettedAmount w cand := by
      intro v hv
      have hv_pos : 0 < v.minWeight w := (hactive_sub v hv).2
      have hv_pool : v ∈ pool := (hactive_sub v hv).1
      set w' := settleWeight w v
      set rem := active.filter (fun c ↦ decide (0 < c.minWeight w'))
      have hv_not_rem : ¬ (decide (0 < v.minWeight w') = true) := by
        simp [w', minWeight_settleWeight_self hw v]
      have hrem_lt : rem.length < active.length :=
        List.length_filter_lt_length_iff_exists.2 ⟨v, hv, by simpa using hv_not_rem⟩
      have hrem_le : rem.length ≤ fuel := by omega
      obtain ⟨hact_sub, hmem_sub, hopt_sub⟩ :=
        optimizePoolAux_spec fuel w' rem (settleWeight_nonneg hw v) hrem_le
      refine ⟨(isActiveSeq_cons_iff w v _).2 ⟨hv_pos, hact_sub⟩, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hsub
        · exact hv_pool
        · exact (hactive_sub c (List.mem_filter.1 (hmem_sub c hsub)).1).1
      · intro tail htail
        simp only [totalNettedAmount_cons]
        exact add_le_add le_rfl (hopt_sub tail htail)
    have hfold : ∀ (l : List (SimpleCircuit G)) (init : List (SimpleCircuit G)),
        (∀ v ∈ l, v ∈ active) →
        IsActiveSeq w init →
        (∀ c ∈ init, c ∈ pool) →
        let res := l.foldl step init
        IsActiveSeq w res ∧
          (∀ c ∈ res, c ∈ pool) ∧
          totalNettedAmount w init ≤ totalNettedAmount w res ∧
          ∀ v ∈ l,
            totalNettedAmount w
              (v :: optimizePoolAux fuel (settleWeight w v)
                (active.filter (fun c ↦ decide (0 < c.minWeight (settleWeight w v))))) ≤
            totalNettedAmount w res := by
      intro l
      induction l with
      | nil =>
        intro init _ hact hmem
        exact ⟨hact, hmem, le_rfl, by simp⟩
      | cons v tl ih =>
        intro init hl hact hmem
        rw [List.foldl_cons]
        have hv : v ∈ active := hl v List.mem_cons_self
        obtain ⟨hact_c, hmem_c, _⟩ := hcand_props v hv
        set cand := v :: optimizePoolAux fuel (settleWeight w v)
          (active.filter (fun c ↦ decide (0 < c.minWeight (settleWeight w v))))
        have hstep_act : IsActiveSeq w (step init v) := by
          rcases betterSeq_eq_left_or_right w init cand with h | h
          · rw [show step init v = init from h]; exact hact
          · rw [show step init v = cand from h]; exact hact_c
        have hstep_mem : ∀ c ∈ step init v, c ∈ pool := by
          rcases betterSeq_eq_left_or_right w init cand with h | h
          · rw [show step init v = init from h]; exact hmem
          · rw [show step init v = cand from h]; exact hmem_c
        obtain ⟨hact_r, hmem_r, hle_r, hall_r⟩ :=
          ih (step init v) (fun x hx ↦ hl x (List.mem_cons_of_mem v hx)) hstep_act hstep_mem
        refine ⟨hact_r, hmem_r,
          le_trans (totalNettedAmount_betterSeq_left w init cand) hle_r, ?_⟩
        intro u hu
        rcases List.mem_cons.1 hu with rfl | htl
        · exact le_trans (totalNettedAmount_betterSeq_right w init cand) hle_r
        · exact hall_r u htl
    obtain ⟨hact_seq, hmem_seq, _, hall_seq⟩ :=
      hfold active [] (fun _ h ↦ h) (isActiveSeq_nil w) (by simp)
    refine ⟨hact_seq, hmem_seq, ?_⟩
    intro σ hσ
    obtain ⟨σ', hsub', hact', _, htot'⟩ := exists_active_subseq hw σ
    rw [← htot']
    cases σ' with
    | nil =>
      rw [totalNettedAmount_nil]
      exact totalNettedAmount_nonneg hw _
    | cons v tail =>
      rw [isActiveSeq_cons_iff] at hact'
      have hv_pool : v ∈ pool := hσ v (hsub'.subset List.mem_cons_self)
      have hv_act : v ∈ active := by
        simp [active, hv_pool, hact'.1]
      have htail_rem : ∀ c ∈ tail,
          c ∈ active.filter (fun d ↦ decide (0 < d.minWeight (settleWeight w v))) := by
        intro c hc
        have hc_pool : c ∈ pool := hσ c (hsub'.subset (List.mem_cons_of_mem v hc))
        have hc_pos' : 0 < c.minWeight (settleWeight w v) :=
          pos_minWeight_of_mem_isActiveSeq (settleWeight_nonneg hw v) hact'.2 c hc
        have hc_pos : 0 < c.minWeight w :=
          lt_of_lt_of_le hc_pos' (c.minWeight_mono (fun x y _ ↦ settleWeight_le hw v x y))
        simp [active, hc_pool, hc_pos, hc_pos']
      have hle_cand := (hcand_props v hv_act).2.2 tail htail_rem
      exact le_trans hle_cand (hall_seq v hv_act)

/-- Repaired Algorithm 4 (`optimizeNetting`) always emits an active settlement sequence on
nonnegative edge weights. -/
theorem optimizeNetting_isActiveSeq [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) (pool : List (SimpleCircuit G)) :
    IsActiveSeq w (optimizeNetting w pool) :=
  (optimizePoolAux_spec pool.length w pool hw le_rfl).1

/-- **Optimality of repaired Algorithm 4 (`main.tex:318-343`)**: on nonnegative edge weights,
`optimizeNetting w pool` returns an optimal settlement sequence over `pool`. -/
theorem optimizeNetting_optimal [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) (pool : List (SimpleCircuit G)) :
    IsOptimalNettingSeqFrom G w pool (optimizeNetting w pool) := by
  have hspec := optimizePoolAux_spec pool.length w pool hw le_rfl
  exact (isOptimalNettingSeqFrom_iff G w pool _).2 ⟨hspec.2.1, hspec.2.2⟩

/-- Exact characterization of the literal single-root `optFrom w v pool`: it achieves at least the
total netted amount of every settlement sequence drawn from `pool` that starts with `v`, and equals
the maximum among all such sequences (when `0 < v.minWeight w`). -/
theorem optFrom_optimal_among_head [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) (v : SimpleCircuit G) (pool : List (SimpleCircuit G))
    (tail : List (SimpleCircuit G)) (htail : ∀ c ∈ tail, c ∈ pool) :
    totalNettedAmount w (v :: tail) ≤
      if 0 < v.minWeight w then totalNettedAmount w (optFrom w v pool)
      else totalNettedAmount w tail := by
  classical
  by_cases hv : 0 < v.minWeight w
  · rw [ite_eq_left_iff.2 (fun h ↦ absurd hv h)]
    unfold optFrom
    rw [ite_eq_left_iff.2 (fun h ↦ absurd hv h)]
    dsimp only
    simp only [totalNettedAmount_cons]
    set w' := settleWeight w v
    set rem := pool.filter (fun c ↦ decide (0 < c.minWeight w'))
    obtain ⟨tail', hsub', hact', _, htot'⟩ := exists_active_subseq (settleWeight_nonneg hw v) tail
    rw [← htot']
    have htail'_rem : ∀ c ∈ tail', c ∈ rem := by
      intro c hc
      have hc_pool : c ∈ pool := htail c (hsub'.subset hc)
      have hc_pos' : 0 < c.minWeight w' :=
        pos_minWeight_of_mem_isActiveSeq (settleWeight_nonneg hw v) hact' c hc
      simp [rem, hc_pool, hc_pos']
    have hspec := optimizePoolAux_spec pool.length w' rem (settleWeight_nonneg hw v)
      (List.length_filter_le _ _)
    exact add_le_add le_rfl (hspec.2.2 tail' htail'_rem)
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hv)]
    have h0 : v.minWeight w = 0 := le_antisymm (not_lt.1 hv) (v.minWeight_nonneg hw)
    rw [totalNettedAmount_cons, nettedAmount_eq, h0, mul_zero, zero_add,
      settleWeight_eq_self_of_minWeight_eq_zero h0]

end OptimizationAlgorithm

/-! ### End-to-End 4-Phase Netting Pipeline (`main.tex:131-137, 318`) -/

section EndToEndPipeline

/-- **End-to-end 4-phase netting pipeline (`main.tex:131-137, 318`)**:
1. Represent invoices as a weighted digraph `(G, w)` over vertex list `vs`.
2. Partition `G` into strongly connected components via repaired Tarjan (`tarjan`).
3. Enumerate canonical elementary circuits of length `≤ maxLen` inside each SCC via repaired
   length-bounded Johnson (`johnsonSimpleCircuits`).
4. Compute an optimal settlement order per SCC via repaired multi-root Algorithm 4
   (`optimizeNetting`), and concatenate the per-SCC sequences. -/
noncomputable def runNettingPipeline {V : Type*} [LinearOrder V] (G : Digraph V)
    [DecidableRel G.Adj] (vs : List V) (w : V → V → ℝ) (maxLen : ℕ) : List (SimpleCircuit G) :=
  (tarjan (digraphAdjList G vs) vs).flatMap (fun comp ↦
    optimizeNetting w (johnsonSimpleCircuits G comp maxLen))

private theorem isActiveSeq_congr_on_edges {V : Type*} [DecidableEq V] {G : Digraph V}
    {w₁ w₂ : V → V → ℝ} (seq : List (SimpleCircuit G))
    (h : ∀ c ∈ seq, ∀ u v, (u, v) ∈ c.edges → w₁ u v = w₂ u v) :
    IsActiveSeq w₁ seq ↔ IsActiveSeq w₂ seq := by
  induction seq generalizing w₁ w₂ with
  | nil => simp [isActiveSeq_nil]
  | cons c cs ih =>
    have hmc : c.minWeight w₁ = c.minWeight w₂ := by
      apply le_antisymm
      · exact c.le_minWeight w₂ (fun u v huv ↦ by
          rw [← h c List.mem_cons_self u v huv]; exact c.minWeight_le w₁ huv)
      · exact c.le_minWeight w₁ (fun u v huv ↦ by
          rw [h c List.mem_cons_self u v huv]; exact c.minWeight_le w₂ huv)
    have hnext : ∀ d ∈ cs, ∀ u v, (u, v) ∈ d.edges →
        settleWeight w₁ c u v = settleWeight w₂ c u v := by
      intro d hd u v huv
      by_cases hmem : (u, v) ∈ c.edges
      · rw [settleWeight_of_mem _ _ hmem, settleWeight_of_mem _ _ hmem,
          h c List.mem_cons_self u v hmem, hmc]
      · rw [settleWeight_of_notMem _ _ hmem, settleWeight_of_notMem _ _ hmem,
          h d (List.mem_cons_of_mem c hd) u v huv]
    simp only [isActiveSeq_cons_iff, hmc, ih hnext]

private theorem isActiveSeq_append_of_disjoint {V : Type*} [DecidableEq V] {G : Digraph V}
    {w : V → V → ℝ} {s₁ s₂ : List (SimpleCircuit G)}
    (h₁ : IsActiveSeq w s₁) (h₂ : IsActiveSeq w s₂)
    (hdisj : ∀ c₁ ∈ s₁, ∀ c₂ ∈ s₂, Disjoint c₁.edgeFinset c₂.edgeFinset) :
    IsActiveSeq w (s₁ ++ s₂) := by
  have happ : ∀ (a b : List (SimpleCircuit G)) (w0 : V → V → ℝ),
      IsActiveSeq w0 a → IsActiveSeq (settleSeqWeight w0 a) b → IsActiveSeq w0 (a ++ b) := by
    intro a
    induction a with
    | nil =>
      intro b w0 _ hb
      simpa [settleSeqWeight_nil] using hb
    | cons c cs ih =>
      intro b w0 ha hb
      rw [isActiveSeq_cons_iff] at ha
      rw [List.cons_append, isActiveSeq_cons_iff]
      rw [settleSeqWeight_cons] at hb
      exact ⟨ha.1, ih b (settleWeight w0 c) ha.2 hb⟩
  refine happ s₁ s₂ w h₁ ?_
  refine (isActiveSeq_congr_on_edges s₂ ?_).2 h₂
  intro c₂ hc₂ u v huv
  refine settleSeqWeight_of_forall_notMem w s₁ ?_
  intro c₁ hc₁ hmem₁
  exact Finset.disjoint_left.1 (hdisj c₁ hc₁ c₂ hc₂)
    ((c₁.mem_edgeFinset_iff _).2 hmem₁) ((c₂.mem_edgeFinset_iff _).2 huv)

/-- Every sequence emitted by `runNettingPipeline` is active (hence duplicate-free and of length
at most `posEdgeCount G w`). -/
theorem runNettingPipeline_isActiveSeq {V : Type*} [LinearOrder V] (G : Digraph V)
    [DecidableRel G.Adj] {vs : List V} (hvs : ∀ v, v ∈ vs)
    {w : V → V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) (maxLen : ℕ) :
    IsActiveSeq w (runNettingPipeline G vs w maxLen) := by
  unfold runNettingPipeline
  set comps := tarjan (digraphAdjList G vs) vs
  have hcond : IsSCCCondensation (digraphAdjList G vs) comps :=
    isSCCCondensation_tarjan_digraph G hvs
  have hadj : ∀ u v, Edge (digraphAdjList G vs) u v ↔ G.Adj u v := edge_digraphAdjList_iff G hvs
  have hpw : comps.Pairwise List.Disjoint := (List.nodup_flatten.1 hcond.nodup_flatten).2
  set perComp : List V → List (SimpleCircuit G) :=
    fun comp ↦ optimizeNetting w (johnsonSimpleCircuits G comp maxLen)
  have hper_act : ∀ comp ∈ comps, IsActiveSeq w (perComp comp) :=
    fun comp _ ↦ optimizeNetting_isActiveSeq hw _
  have hper_mem : ∀ comp ∈ comps, ∀ c ∈ perComp comp, c.start ∈ comp := by
    intro comp hcomp c hc
    have hpool := (isOptimalNettingSeqFrom_iff G w _ _).1
      (optimizeNetting_optimal hw (johnsonSimpleCircuits G comp maxLen))
    exact ((johnsonSimpleCircuits_scc_complete G hadj hcond hcomp maxLen).1 c (hpool.1 c hc)).1
  have hnot_sc : ∀ {c₁ c₂ : List V} {u v : V}, c₁ ∈ comps → c₂ ∈ comps → c₁.Disjoint c₂ →
      u ∈ c₁ → v ∈ c₂ → ¬ DigraphStronglyConnected G u v := by
    intro c₁ c₂ u v hc₁ hc₂ hdisj hu hv hsc
    have hsc_c : StronglyConnected (digraphAdjList G vs) u v :=
      (digraphStronglyConnected_iff_cslib G hvs u v).1 hsc
    obtain ⟨c₃, hc₃, hu₃, hv₃⟩ := (hcond.same_comp_iff u v).2 hsc_c
    have hnd_flat := List.nodup_flatten.1 hcond.nodup_flatten
    have hidx : ∀ {a b : List V} {x : V}, a ∈ comps → b ∈ comps → x ∈ a → x ∈ b → a = b := by
      intro a b x ha hb hxa hxb
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
      by_contra hab
      have hij : i ≠ j := fun h ↦ hab (by subst h; rfl)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (List.pairwise_iff_getElem.1 hnd_flat.2) i j hi hj hlt hxa hxb
      · exact (List.pairwise_iff_getElem.1 hnd_flat.2) j i hj hi hgt hxb hxa
    have h13 : c₁ = c₃ := hidx hc₁ hc₃ hu hu₃
    have h23 : c₂ = c₃ := hidx hc₂ hc₃ hv hv₃
    exact hdisj hu ((h13.trans h23.symm) ▸ hu)
  have haux : ∀ l : List (List V), (∀ x ∈ l, x ∈ comps) → l.Pairwise List.Disjoint →
      IsActiveSeq w (l.flatMap perComp) := by
    intro l
    induction l with
    | nil => intro _ _; exact isActiveSeq_nil w
    | cons comp rest ih =>
      intro hsub hpw_l
      rcases List.pairwise_cons.1 hpw_l with ⟨hdisj_head, hpw_rest⟩
      rw [List.flatMap_cons]
      refine isActiveSeq_append_of_disjoint
        (hper_act comp (hsub comp List.mem_cons_self))
        (ih (fun x hx ↦ hsub x (List.mem_cons_of_mem comp hx)) hpw_rest) ?_
      intro c₁ hc₁ c₂ hc₂
      obtain ⟨comp₂, hcomp₂, hc₂'⟩ := List.mem_flatMap.1 hc₂
      exact SimpleCircuit.disjoint_edgeFinset_of_not_sc
        (hnot_sc (hsub comp List.mem_cons_self) (hsub comp₂ (List.mem_cons_of_mem comp hcomp₂))
          (hdisj_head comp₂ hcomp₂)
          (hper_mem comp (hsub comp List.mem_cons_self) c₁ hc₁)
          (hper_mem comp₂ (hsub comp₂ (List.mem_cons_of_mem comp hcomp₂)) c₂ hc₂'))
  exact haux comps (fun _ h ↦ h) hpw

/-- **Global Optimality of the 4-Phase Pipeline for Length-Bounded Netting (`main.tex:131-137, 309,
318`)**: on any finite directed graph with exhaustive vertex listing `vs` and nonnegative edge
weights `w`, `runNettingPipeline G vs w maxLen` produces a globally optimal length-`≤ maxLen`
settlement sequence. -/
theorem runNettingPipeline_optimal_bounded {V : Type*} [LinearOrder V] (G : Digraph V)
    [DecidableRel G.Adj] {vs : List V} (hvs : ∀ v, v ∈ vs)
    {w : V → V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) (maxLen : ℕ) :
    IsOptimalBoundedNettingSeq G w maxLen (runNettingPipeline G vs w maxLen) := by
  unfold runNettingPipeline
  set comps := tarjan (digraphAdjList G vs) vs
  have hcond : IsSCCCondensation (digraphAdjList G vs) comps :=
    isSCCCondensation_tarjan_digraph G hvs
  have hadj : ∀ u v, Edge (digraphAdjList G vs) u v ↔ G.Adj u v := edge_digraphAdjList_iff G hvs
  refine isOptimalBoundedNettingSeq_flatMap_sccs hadj hcond w maxLen
    (fun comp ↦ optimizeNetting w (johnsonSimpleCircuits G comp maxLen)) ?_ ?_ ?_
  · intro comp hcomp c hc
    have hopt := (isOptimalNettingSeqFrom_iff G w _ _).1
      (optimizeNetting_optimal hw (johnsonSimpleCircuits G comp maxLen))
    exact ((johnsonSimpleCircuits_scc_complete G hadj hcond hcomp maxLen).1 c (hopt.1 c hc)).1
  · intro comp hcomp c hc
    have hopt := (isOptimalNettingSeqFrom_iff G w _ _).1
      (optimizeNetting_optimal hw (johnsonSimpleCircuits G comp maxLen))
    exact ((johnsonSimpleCircuits_scc_complete G hadj hcond hcomp maxLen).1 c (hopt.1 c hc)).2
  · intro comp hcomp σ hσ_comp hσ_len
    -- Replace each circuit in `σ` by its canonical rotation in `johnsonSimpleCircuits`.
    have hex : ∀ c ∈ σ,
        ∃ c' ∈ johnsonSimpleCircuits G comp maxLen, c'.edgeFinset = c.edgeFinset :=
      fun c hc ↦ (johnsonSimpleCircuits_scc_complete G hadj hcond hcomp maxLen).2 c
        (hσ_comp c hc) (hσ_len c hc)
    have hlist : ∀ l : List (SimpleCircuit G),
        (∀ c ∈ l, ∃ c' ∈ johnsonSimpleCircuits G comp maxLen, c'.edgeFinset = c.edgeFinset) →
        ∃ l' : List (SimpleCircuit G),
          (∀ c' ∈ l', c' ∈ johnsonSimpleCircuits G comp maxLen) ∧
          List.Forall₂ (fun c₁ c₂ ↦ c₁.edgeFinset = c₂.edgeFinset) l l' := by
      intro l
      induction l with
      | nil => intro _; exact ⟨[], by simp, List.Forall₂.nil⟩
      | cons c cs ih =>
        intro hl
        obtain ⟨c', hc'_mem, hc'_eq⟩ := hl c List.mem_cons_self
        obtain ⟨cs', hcs'_mem, hcs'_f2⟩ := ih (fun d hd ↦ hl d (List.mem_cons_of_mem c hd))
        refine ⟨c' :: cs', ?_, List.Forall₂.cons hc'_eq.symm hcs'_f2⟩
        intro d hd
        rcases List.mem_cons.1 hd with rfl | hmem
        · exact hc'_mem
        · exact hcs'_mem d hmem
    obtain ⟨σ', hσ'_pool, hf2⟩ := hlist σ hex
    rw [(totalNettedAmount_congr_edgeFinset w hf2).2]
    exact ((isOptimalNettingSeqFrom_iff G w _ _).1
      (optimizeNetting_optimal hw (johnsonSimpleCircuits G comp maxLen))).2 σ' hσ'_pool

/-- **Global Optimality of the 4-Phase Pipeline for the Unrestricted Netting Problem
(`main.tex:157-163, 318`)**: when `maxLen = Fintype.card V` (so no simple circuit is pruned by the
length cutoff), `runNettingPipeline G vs w (Fintype.card V)` solves Definition 1 globally. -/
theorem runNettingPipeline_optimal_unrestricted {V : Type*} [Fintype V] [LinearOrder V]
    (G : Digraph V) [DecidableRel G.Adj] {vs : List V} (hvs : ∀ v, v ∈ vs)
    {w : V → V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) :
    IsOptimalNettingSeq G w (runNettingPipeline G vs w (Fintype.card V)) := by
  have hbdd := runNettingPipeline_optimal_bounded G hvs hw (Fintype.card V)
  rw [isOptimalBoundedNettingSeq_iff] at hbdd
  rw [isOptimalNettingSeq_iff]
  intro σ
  exact hbdd.2 σ (fun c _ ↦ c.length_le_card)

/-- **Length-Bound Sharpness Witness (`main.tex:309`)**: for every `L ≥ 2`, on the directed
`(L + 1)`-cycle with unit edge weights, length-bounded netting with cutoff `L` nets `0`, whereas
unrestricted netting (`maxLen = L + 1`) nets `L + 1 > 0`. -/
theorem bounded_netting_strictly_suboptimal_witness (L : ℕ) (hL : 2 ≤ L) :
    let G : Digraph (Fin (L + 1)) := ⟨fun u v ↦ v.val = (u.val + 1) % (L + 1)⟩
    let w : Fin (L + 1) → Fin (L + 1) → ℝ := fun _ _ ↦ 1
    let vs : List (Fin (L + 1)) := List.finRange (L + 1)
    totalNettedAmount w (runNettingPipeline G vs w L) = 0 ∧
      totalNettedAmount w (runNettingPipeline G vs w (L + 1)) = (L + 1 : ℝ) := by
  intro G w vs
  have hvs : ∀ v : Fin (L + 1), v ∈ vs := List.mem_finRange
  have hw : ∀ u v : Fin (L + 1), G.Adj u v → 0 ≤ w u v := fun _ _ _ ↦ by norm_num [w]
  have hlen_eq : ∀ c : SimpleCircuit G, c.length = L + 1 := by
    intro c
    have hstep : ∀ k : ℕ, (hk : k < c.vertices.length) →
        (c.vertices[k]'hk).val = (c.start.val + k) % (L + 1) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : c.vertices[0]'hk = c.start := by
          have hhd := c.vertices_head?
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hk] at hhd
          exact Option.some.inj hhd
        rw [h0, add_zero, Nat.mod_eq_of_lt c.start.isLt]
      | succ j ih =>
        intro hk
        have hj : j < c.vertices.length := Nat.lt_of_succ_lt hk
        have hadj : G.Adj (c.vertices[j]'hj) (c.vertices[j + 1]'hk) :=
          (List.isChain_iff_getElem.1 c.isChain_vertices) j hk
        have heq : (c.vertices[j + 1]'hk).val = ((c.vertices[j]'hj).val + 1) % (L + 1) := hadj
        rw [heq, ih hj, Nat.mod_add_mod, add_assoc]
    have hlast_lt : c.length < c.vertices.length := by rw [c.length_vertices]; omega
    have hlast : c.vertices[c.length]'hlast_lt = c.start := by
      have hgl := c.vertices_getLast?
      rw [List.getLast?_eq_getElem?, c.length_vertices] at hgl
      simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hlast_lt] at hgl
      exact Option.some.inj hgl
    have hmod := hstep c.length hlast_lt
    rw [hlast] at hmod
    have hle : c.length ≤ L + 1 := by
      have hc := c.length_le_card
      simpa using hc
    have hpos : 0 < c.length := c.length_pos
    have hlt_start : c.start.val < L + 1 := c.start.isLt
    by_contra hne
    have hlt_len : c.length < L + 1 := lt_of_le_of_ne hle hne
    by_cases hsum : c.start.val + c.length < L + 1
    · rw [Nat.mod_eq_of_lt hsum] at hmod
      omega
    · have hlt2 : c.start.val + c.length - (L + 1) < L + 1 := by omega
      have hmod2 : (c.start.val + c.length) % (L + 1) = c.start.val + c.length - (L + 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
      rw [hmod2] at hmod
      omega
  have hfr_ne : List.finRange (L + 1) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
  have hfr_cons : List.finRange (L + 1) = (0 : Fin (L + 1)) :: (List.finRange (L + 1)).tail := by
    cases h : List.finRange (L + 1) with
    | nil => exact absurd h hfr_ne
    | cons a tl =>
      have ha : a = 0 := by
        have h0 : (List.finRange (L + 1))[0]'(by simp) = 0 := by simp
        simpa [h] using h0
      subst ha
      rfl
  have hnd_fr : ((0 : Fin (L + 1)) :: (List.finRange (L + 1)).tail).Nodup := by
    rw [← hfr_cons]
    exact List.nodup_finRange (L + 1)
  have hch_fr : (((0 : Fin (L + 1)) :: (List.finRange (L + 1)).tail) ++ [0]).IsChain G.Adj := by
    rw [← hfr_cons, List.isChain_iff_getElem]
    intro i hi
    have hlen_app : (List.finRange (L + 1) ++ [(0 : Fin (L + 1))]).length = L + 2 := by simp
    have hi_lt : i < L + 1 := by omega
    have hget_i : (List.finRange (L + 1) ++ [(0 : Fin (L + 1))])[i]'(Nat.lt_of_succ_lt hi) =
        ⟨i, hi_lt⟩ := by
      rw [List.getElem_append_left (by simp [hi_lt]), List.getElem_finRange]
      rfl
    by_cases hi_last : i + 1 < L + 1
    · have hget_next : (List.finRange (L + 1) ++ [(0 : Fin (L + 1))])[i + 1]'hi =
          ⟨i + 1, hi_last⟩ := by
        rw [List.getElem_append_left (by simp [hi_last]), List.getElem_finRange]
        rfl
      rw [hget_i, hget_next]
      change i + 1 = (i + 1) % (L + 1)
      exact (Nat.mod_eq_of_lt hi_last).symm
    · have hi_eq : i = L := by omega
      have hget_next : (List.finRange (L + 1) ++ [(0 : Fin (L + 1))])[i + 1]'hi = 0 := by
        rw [List.getElem_append_right (by simp [hi_eq])]
        simp [hi_eq]
      rw [hget_i, hget_next]
      change 0 = (i + 1) % (L + 1)
      simp [hi_eq]
  let c₀ : SimpleCircuit G := SimpleCircuit.ofCycleList hnd_fr hch_fr
  have hlen_c0 : c₀.length = L + 1 := hlen_eq c₀
  have hmin_c0 : c₀.minWeight w = 1 := by
    apply le_antisymm
    · obtain ⟨u, v, huv, _⟩ := c₀.exists_mem_edges_eq_minWeight w
      exact c₀.minWeight_le w huv
    · exact c₀.le_minWeight w (fun _ _ _ ↦ le_rfl)
  have hnet_c0 : nettedAmount w c₀ = (L + 1 : ℝ) := by
    rw [nettedAmount_eq, hlen_c0, hmin_c0, mul_one]
    push_cast
    rfl
  constructor
  · have hoptL := runNettingPipeline_optimal_bounded G hvs hw L
    rw [isOptimalBoundedNettingSeq_iff] at hoptL
    have hnil : runNettingPipeline G vs w L = [] := by
      cases h : runNettingPipeline G vs w L with
      | nil => rfl
      | cons c cs =>
        have hle := hoptL.1 c (by simp [h])
        have heq := hlen_eq c
        omega
    rw [hnil, totalNettedAmount_nil]
  · have hoptU := runNettingPipeline_optimal_unrestricted G hvs hw
    rw [Fintype.card_fin] at hoptU
    rw [isOptimalNettingSeq_iff] at hoptU
    apply le_antisymm
    · have hsum := totalNettedAmount_le_sum_weights hw (runNettingPipeline G vs w (L + 1))
      have hcard : (graphEdgeFinset G).card = L + 1 := by
        have heq : graphEdgeFinset G =
            Finset.univ.image (fun u : Fin (L + 1) ↦
              (u, (⟨(u.val + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩ : Fin (L + 1)))) := by
          ext ⟨u, v⟩
          simp only [mem_graphEdgeFinset_iff, Finset.mem_image, Finset.mem_univ, true_and,
            Prod.mk.injEq]
          constructor
          · intro huv
            exact ⟨u, rfl, Fin.ext huv.symm⟩
          · rintro ⟨u', rfl, rfl⟩
            rfl
        rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1),
          Finset.card_univ, Fintype.card_fin]
      calc totalNettedAmount w (runNettingPipeline G vs w (L + 1))
          ≤ ∑ e ∈ graphEdgeFinset G, w e.1 e.2 := hsum
        _ = (L + 1 : ℝ) := by
          simp only [w, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
          push_cast
          rfl
    · calc (L + 1 : ℝ) = totalNettedAmount w [c₀] := by simp [hnet_c0]
        _ ≤ totalNettedAmount w (runNettingPipeline G vs w (L + 1)) := hoptU [c₀]

end EndToEndPipeline

end Papers.arxiv_2012_05564
