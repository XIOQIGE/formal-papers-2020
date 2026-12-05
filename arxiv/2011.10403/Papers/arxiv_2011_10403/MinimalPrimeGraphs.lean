module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Florez, Jonathan Higgins, Kyle Huang,
   Thomas Michael Keller, Dawei Shen, "Minimal Prime Graphs of Finite Solvable Groups",
   arXiv:2011.10403v1, https://arxiv.org/abs/2011.10403v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10403.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Minimal Prime Graphs, Complete Bridge Graphs, and Induced 5-Cycles

This module formalizes the core structural theory of minimal prime graphs (`IsMPG`, $\mathcal{G}$),
minimally connected prime graphs (`IsMCPG`, $\hat{\mathcal{G}}$), possibly disconnected minimal
prime graphs (`IsPDMPG`, $\tilde{\mathcal{G}}$), and maximal triangle-free `3`-colorable graphs
(`IsMaxTriFreeThreeColorable`, $\mathcal{H}$) from Florez, Higgins, Huang, Keller, and Shen,
*Minimal Prime Graphs of Solvable Groups* (`arXiv:2011.10403`):

1. **Section 2**: Complete bridge graphs $B_{m,n}$ have `2`-colorable complements, are MCPGs iff
   $m \ge n > 1$ or $(m, n) \in \{(1, 1), (2, 1)\}$, and form the exact set difference
   $\hat{\mathcal{G}} \setminus \mathcal{G}$; MCPGs are minimal connected solvable prime graphs
   and arise from `⊤` by single-edge deletions.
2. **Section 8 (structural core)**: Complementation identifies PDMPGs with maximal triangle-free
   `3`-colorable graphs on $\ge 2$ vertices, disconnected graphs with triangle-free complements
   with complements of complete bipartite graphs, and MPGs with complements of maximal
   triangle-free `3`-colorable graphs of chromatic number `3`.
3. **Induced 5-cycle**: Every MPG contains an induced `5`-cycle (`cycleGraph 5 ↪g G`), hence has at
   least `5` vertices, and `cycleGraph 5` itself is an MPG.

## Source correspondence

- `Graph_Theory.tex` (`arXiv:2011.10403`):
  - Section 2 (`\label{2-complete graphs are MCPG}`, L254–273): `isMCPG_completeBridgeGraph_iff`.
  - Section 2 (`\label{MPGs are MPCGs}`, L339–345): `IsMPG.isMCPG`, `exists_isMCPG_not_isMPG`.
  - Section 2 (`\label{2-complete graphs are the set difference}`, L349–359):
    `isMCPGBridge_of_isMCPG_not_isMPG`, `isMCPG_and_not_isMPG_iff_isMCPGBridge`.
  - Section 2 (`\label{Minimality of MCPGs}`, L369–380): `eq_of_le_of_isMCPG`.
  - Section 2 (`\label{Edge removal}`, L381–386): `exists_edgeRemoval_seq_from_top_of_isMCPG`.
  - Section 8 (`\label{non-MPG PDMPG are disconnected with 2 complete components}`, L999–1006):
    `not_connected_and_compl_cliqueFree_three_iff`.
  - Section 8 (`\label{Counting link to maximal triangle-free, 3-colorable graphs}`, L1035–1037):
    `pdmpgEquivMaxTriFreeThreeColorable`.
  - Section 8 (L1040–1055): `isMPG_compl_of_isMaxTriFreeThreeColorable_chromaticNumber_three`,
    `chromaticNumber_compl_eq_three_of_isMPG`,
    `isMPG_iff_compl_isMaxTriFreeThreeColorable_and_chromaticNumber_three`.
  - Section 1 / `[2015_REU_Paper]` Lemma 4.1 (L214): `exists_induced_cycleGraph_five_of_isMPG`.

## Formalization notes

In Section 2 (`\label{Minimality of MCPGs}`, L370), the statement writes "satisfies (i), (ii), or
(iii)" where the conjunction "(i), (ii), and (iii)" is intended by the proof and surrounding
poset-minimality remark; `eq_of_le_of_isMCPG` formalizes the conjunction form.
-/

public section

namespace Papers.arxiv_2011_10403

open SimpleGraph

/-! ### 1. Complete Bridge Graphs and the MCPG/MPG Set Difference (Section 2) -/

section BridgeAndDifference

/-- Every complete bridge graph $B_{m,n}$ has a `2`-colorable complement. -/
theorem colorable_two_compl_completeBridgeGraph (m n : ℕ) :
    (completeBridgeGraph m n)ᶜ.Colorable 2 := by
  refine ⟨Coloring.mk (fun x ↦ match x with | .inl _ => 0 | .inr _ => 1) fun {x y} hxy ↦ ?_⟩
  rw [compl_adj] at hxy
  cases x <;> cases y <;> simp_all

private theorem connected_completeBridgeGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (completeBridgeGraph m n).Connected := by
  let p : Fin m ⊕ Fin n := .inl ⟨0, hm⟩
  have hpq : (completeBridgeGraph m n).Adj p (.inr ⟨0, hn⟩) :=
    (completeBridgeGraph_adj_inl_inr m n _ _).mpr ⟨rfl, rfl⟩
  have hreach : ∀ x : Fin m ⊕ Fin n, (completeBridgeGraph m n).Reachable x p := by
    rintro (i | j)
    · by_cases hi : i = ⟨0, hm⟩
      · exact hi ▸ Reachable.refl _
      · exact ((completeBridgeGraph_adj_inl_inl m n i ⟨0, hm⟩).mpr hi).reachable
    · by_cases hj : j = ⟨0, hn⟩
      · exact hj ▸ hpq.symm.reachable
      · exact (((completeBridgeGraph_adj_inr_inr m n j ⟨0, hn⟩).mpr hj).reachable).trans
          hpq.symm.reachable
  exact { preconnected := fun x y ↦ (hreach x).trans (hreach y).symm, nonempty := ⟨p⟩ }

private theorem not_connected_sum_of_no_cross {α β : Type*} {G : SimpleGraph (α ⊕ β)}
    (a : α) (b : β) (hno : ∀ i : α, ∀ j : β, ¬ G.Adj (.inl i) (.inr j)) :
    ¬ G.Connected := by
  have hstep : ∀ {x y : α ⊕ β}, G.Adj x y → x.isLeft → y.isLeft := by
    rintro (i | _) (j | j) hxy hx
    · rfl
    · exact (hno i j hxy).elim
    · simp at hx
    · simp at hx
  have hwalk : ∀ {x y : α ⊕ β}, G.Walk x y → x.isLeft → y.isLeft := by
    intro x y w
    induction w with
    | nil => exact id
    | cons hadj _ ih => exact fun hx ↦ ih (hstep hadj hx)
  intro hconn
  obtain ⟨w⟩ := hconn (.inl a) (.inr b)
  exact Bool.false_ne_true (hwalk w rfl)

private theorem not_connected_deleteEdges_bridge {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ ((completeBridgeGraph m n).deleteEdges {s(.inl ⟨0, hm⟩, .inr ⟨0, hn⟩)}).Connected :=
  not_connected_sum_of_no_cross ⟨0, hm⟩ ⟨0, hn⟩ fun i j hxy ↦ by
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hxy
    obtain ⟨hi, hj⟩ := (completeBridgeGraph_adj_inl_inr m n i j).mp hxy.1
    exact hxy.2 (by rw [show i = ⟨0, hm⟩ from Fin.ext hi, show j = ⟨0, hn⟩ from Fin.ext hj])

/-- For `m ≥ n ≥ 1`, the complete bridge graph $B_{m,n}$ is an MCPG if and only if $m \ge n > 1$
or $(m, n) \in \{(1, 1), (2, 1)\}$. -/
theorem isMCPG_completeBridgeGraph_iff {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    IsMCPG (completeBridgeGraph m n) ↔ (1 < n ∧ n ≤ m) ∨ (n = 1 ∧ (m = 1 ∨ m = 2)) := by
  have hm : 1 ≤ m := le_trans hn hnm
  rw [isMCPG_iff]
  constructor
  · rintro ⟨_, _, _, _, hmin⟩
    by_contra hbad
    have hn1 : n = 1 := by omega
    have hm3 : 3 ≤ m := by omega
    let u : Fin m ⊕ Fin n := .inl ⟨0, by omega⟩
    let v : Fin m ⊕ Fin n := .inl ⟨1, by omega⟩
    let w : Fin m ⊕ Fin n := .inl ⟨2, by omega⟩
    let H := (completeBridgeGraph m n).deleteEdges {s(u, v)}
    have huv : (completeBridgeGraph m n).Adj u v := by simp [u, v, Fin.ext_iff]
    have hHconn : H.Connected := by
      have hw_u : H.Adj w u := by simp [H, u, v, w, Fin.ext_iff]
      have hu_r : H.Adj u (.inr ⟨0, hn⟩) := by simp [H, u, v]
      have hreach : ∀ x : Fin m ⊕ Fin n, H.Reachable x w := by
        rintro (i | j)
        · by_cases hi0 : i.val = 0
          · exact (show (.inl i : Fin m ⊕ Fin n) = u from congrArg _ (Fin.ext hi0)) ▸
              hw_u.symm.reachable
          · by_cases hi2 : i.val = 2
            · exact (show (.inl i : Fin m ⊕ Fin n) = w from congrArg _ (Fin.ext hi2)) ▸
                Reachable.refl _
            · exact (deleteEdges_adj.mpr ⟨by simp [w, Fin.ext_iff, hi2],
                by simp [u, w, Fin.ext_iff, hi0]⟩ : H.Adj (.inl i) w).reachable
        · exact (Fin.ext (by omega) : j = ⟨0, hn⟩) ▸ hu_r.symm.reachable.trans hw_u.symm.reachable
      exact { preconnected := fun x y ↦ (hreach x).trans (hreach y).symm, nonempty := ⟨w⟩ }
    have hHcol2 : Hᶜ.Colorable 2 := by
      let col : Fin m ⊕ Fin n → Fin 2 := fun x ↦
        match x with | .inl i => if i.val = 0 then 1 else 0 | .inr _ => 1
      refine ⟨Coloring.mk col fun {x y} hxy ↦ ?_⟩
      rw [compl_adj] at hxy
      rcases x with i | i <;> rcases y with j | j
      · by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
        · exact (hxy.1 (congrArg Sum.inl (Fin.ext (hi.trans hj.symm)))).elim
        · simp [col, hi, hj]
        · simp [col, hi, hj]
        · exact (hxy.2 (deleteEdges_adj.mpr ⟨(completeBridgeGraph_adj_inl_inl m n i j).mpr
            fun hij ↦ hxy.1 (congrArg Sum.inl hij), by simp [u, Fin.ext_iff, hi, hj]⟩)).elim
      · by_cases hi : i.val = 0
        · exact (hxy.2 (by simp [H, u, v, hi, show j.val = 0 by omega])).elim
        · simp [col, hi]
      · by_cases hj : j.val = 0
        · exact (hxy.2 (by simp [H, u, v, hj, show i.val = 0 by omega])).elim
        · simp [col, hj]
      · exact (hxy.1 (congrArg Sum.inr (Fin.ext (by omega)))).elim
    exact hmin u v huv ⟨hHconn, cliqueFree_three_of_colorable_two hHcol2,
      colorable_three_of_colorable_two hHcol2⟩
  · intro hcase
    have hcol2 := colorable_two_compl_completeBridgeGraph m n
    refine ⟨by simp; omega, connected_completeBridgeGraph hm hn,
      cliqueFree_three_of_colorable_two hcol2, colorable_three_of_colorable_two hcol2, ?_⟩
    intro u v huv ⟨hconn, hcf, _⟩
    have hnoTri := cliqueFree_three_iff_no_triangle.mp hcf
    have hdel : ((completeBridgeGraph m n).deleteEdges {s(u, v)})ᶜ.Adj u v :=
      ⟨(completeBridgeGraph m n).ne_of_adj huv, fun h ↦ (deleteEdges_adj.mp h).2 rfl⟩
    have hnot : ∀ a b : Fin m ⊕ Fin n, a ≠ b → ¬ (completeBridgeGraph m n).Adj a b →
        ((completeBridgeGraph m n).deleteEdges {s(u, v)})ᶜ.Adj a b :=
      fun _ _ hne hna ↦ ⟨hne, fun h ↦ hna (deleteEdges_adj.mp h).1⟩
    rcases u with i | i <;> rcases v with j | j
    · have hij : i ≠ j := (completeBridgeGraph_adj_inl_inl m n i j).mp huv
      rcases hcase with ⟨hn1, _⟩ | ⟨rfl, rfl | rfl⟩
      · exact hnoTri _ _ (.inr ⟨1, hn1⟩) hdel
          (hnot _ _ (by simp) (by simp)) (hnot _ _ (by simp) (by simp))
      · exact hij (Subsingleton.elim i j)
      · have hpair : s((Sum.inl i : Fin 2 ⊕ Fin 1), .inl j) =
            s(.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩) := by
          fin_cases i <;> fin_cases j <;> simp_all [Sym2.eq_swap]
        rw [hpair] at hconn
        obtain ⟨p⟩ := hconn (.inl ⟨1, by omega⟩) (.inl ⟨0, by omega⟩)
        cases p with
        | @cons _ y _ hadj _ =>
          rcases y with k | k
          · fin_cases k <;> simp at hadj
          · simp at hadj
    · obtain ⟨hi, hj⟩ := (completeBridgeGraph_adj_inl_inr m n i j).mp huv
      rw [show i = ⟨0, hm⟩ from Fin.ext hi, show j = ⟨0, hn⟩ from Fin.ext hj] at hconn
      exact not_connected_deleteEdges_bridge hm hn hconn
    · obtain ⟨hj, hi⟩ := (completeBridgeGraph_adj_inr_inl m n i j).mp huv
      rw [show i = ⟨0, hn⟩ from Fin.ext hi, show j = ⟨0, hm⟩ from Fin.ext hj,
        Sym2.eq_swap] at hconn
      exact not_connected_deleteEdges_bridge hm hn hconn
    · have hij : i ≠ j := (completeBridgeGraph_adj_inr_inr m n i j).mp huv
      have hm1 : 1 < m := by
        rcases hcase with ⟨hn1, hle⟩ | ⟨rfl, _⟩
        · omega
        · exact (hij (Subsingleton.elim i j)).elim
      exact hnoTri _ _ (.inl ⟨1, hm1⟩) hdel
        (hnot _ _ (by simp) (by simp)) (hnot _ _ (by simp) (by simp))

/-- Every graph in the complete-bridge class $\mathcal{C}$ (`IsMCPGBridge`) is an MCPG. -/
theorem isMCPG_of_isMCPGBridge {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : IsMCPGBridge G) : IsMCPG G := by
  obtain ⟨m, n, hmn, ⟨e⟩⟩ := (isMCPGBridge_iff G).mp h
  exact (iso_isMCPG_iff e).mpr ((isMCPG_completeBridgeGraph_iff (by omega) (by omega)).mpr hmn)

/-- No complete bridge graph $B_{m,n}$ with $m, n \ge 1$ is a minimal prime graph. -/
theorem not_isMPG_completeBridgeGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ IsMPG (completeBridgeGraph m n) := by
  intro hMPG
  obtain ⟨_, _, _, _, hmin⟩ := (isMPG_iff _).mp hMPG
  let u : Fin m ⊕ Fin n := .inl ⟨0, hm⟩
  let v : Fin m ⊕ Fin n := .inr ⟨0, hn⟩
  have huv : (completeBridgeGraph m n).Adj u v :=
    (completeBridgeGraph_adj_inl_inr m n _ _).mpr ⟨rfl, rfl⟩
  have hcol2 : ((completeBridgeGraph m n).deleteEdges {s(u, v)})ᶜ.Colorable 2 := by
    refine ⟨Coloring.mk (fun x ↦ match x with | .inl _ => 0 | .inr _ => 1) ?_⟩
    rintro (i | i) (j | j) hxy <;> rw [compl_adj] at hxy <;> simp_all [u, v]
  exact hmin u v huv ⟨cliqueFree_three_of_colorable_two hcol2,
    colorable_three_of_colorable_two hcol2⟩

/-- No graph in the complete-bridge class $\mathcal{C}$ (`IsMCPGBridge`) is an MPG. -/
theorem not_isMPG_of_isMCPGBridge {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : IsMCPGBridge G) : ¬ IsMPG G := by
  obtain ⟨m, n, hmn, ⟨e⟩⟩ := (isMCPGBridge_iff G).mp h
  exact fun hMPG ↦ not_isMPG_completeBridgeGraph (by omega) (by omega) ((iso_isMPG_iff e).mp hMPG)

/-- Every minimal prime graph is a minimally connected prime graph
($\mathcal{G} \subseteq \hat{\mathcal{G}}$). -/
theorem IsMPG.isMCPG {V : Type*} [Fintype V] {G : SimpleGraph V} (h : IsMPG G) : IsMCPG G := by
  obtain ⟨hcard, hconn, hcf, hcol, hmin⟩ := (isMPG_iff G).mp h
  exact (isMCPG_iff G).mpr ⟨hcard, hconn, hcf, hcol, fun u v huv hbad ↦ hmin u v huv hbad.2⟩

/-- The `2`-vertex complete graph $B_{1,1}$ is an MCPG that is not an MPG, witnessing
$\mathcal{G} \subsetneq \hat{\mathcal{G}}$. -/
theorem exists_isMCPG_not_isMPG :
    ∃ G : SimpleGraph (Fin 1 ⊕ Fin 1), IsMCPG G ∧ ¬ IsMPG G :=
  ⟨completeBridgeGraph 1 1,
    (isMCPG_completeBridgeGraph_iff le_rfl le_rfl).mpr (Or.inr ⟨rfl, Or.inl rfl⟩),
    not_isMPG_completeBridgeGraph le_rfl le_rfl⟩

/-- The complete bridge graph $B_{3,3}$ is an MCPG that is not an MPG. -/
theorem isMCPG_and_not_isMPG_completeBridgeGraph_three_three :
    IsMCPG (completeBridgeGraph 3 3) ∧ ¬ IsMPG (completeBridgeGraph 3 3) :=
  ⟨(isMCPG_completeBridgeGraph_iff (by omega) le_rfl).mpr (Or.inl ⟨by omega, le_rfl⟩),
    not_isMPG_completeBridgeGraph (by omega) (by omega)⟩

private def partitionEquivSum {V : Type*} [DecidableEq V] {S T : Finset V}
    (hdisj : Disjoint S T) (hcov : ∀ x : V, x ∈ S ∨ x ∈ T) :
    V ≃ {x // x ∈ S} ⊕ {y // y ∈ T} where
  toFun x := if hx : x ∈ S then .inl ⟨x, hx⟩ else .inr ⟨x, (hcov x).resolve_left hx⟩
  invFun s := match s with | .inl x => x.val | .inr y => y.val
  left_inv x := by dsimp only; split_ifs <;> rfl
  right_inv s := by
    cases s with
    | inl x => simp [x.prop]
    | inr y => simp [Finset.disjoint_right.mp hdisj y.prop]

private theorem nonempty_iso_completeBridgeGraph_of_partition {V : Type*}
    {G : SimpleGraph V} {S T : Finset V} {p q : V}
    (hdisj : Disjoint S T) (hcov : ∀ x : V, x ∈ S ∨ x ∈ T)
    (hp : p ∈ S) (hq : q ∈ T)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y)
    (hcross : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y ↔ x = p ∧ y = q) :
    Nonempty (G ≃g completeBridgeGraph S.card T.card) := by
  classical
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨p, hp⟩
  have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨q, hq⟩
  let eS : {x // x ∈ S} ≃ Fin S.card :=
    S.equivFin.trans (Equiv.swap (S.equivFin ⟨p, hp⟩) ⟨0, hSpos⟩)
  let eT : {y // y ∈ T} ≃ Fin T.card :=
    T.equivFin.trans (Equiv.swap (T.equivFin ⟨q, hq⟩) ⟨0, hTpos⟩)
  have heS0 : ∀ x : {x // x ∈ S}, (eS x).val = 0 ↔ x.val = p := fun x ↦ by
    have h0 : eS ⟨p, hp⟩ = ⟨0, hSpos⟩ := by simp [eS]
    change (eS x).val = (⟨0, hSpos⟩ : Fin S.card).val ↔ x.val = p
    rw [← Fin.ext_iff, ← h0, eS.injective.eq_iff, Subtype.ext_iff]
  have heT0 : ∀ y : {y // y ∈ T}, (eT y).val = 0 ↔ y.val = q := fun y ↦ by
    have h0 : eT ⟨q, hq⟩ = ⟨0, hTpos⟩ := by simp [eT]
    change (eT y).val = (⟨0, hTpos⟩ : Fin T.card).val ↔ y.val = q
    rw [← Fin.ext_iff, ← h0, eT.injective.eq_iff, Subtype.ext_iff]
  let e : V ≃ Fin S.card ⊕ Fin T.card :=
    (partitionEquivSum hdisj hcov).trans (Equiv.sumCongr eS eT)
  refine ⟨⟨e, fun {x y} ↦ ?_⟩⟩
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simp only [e, partitionEquivSum, Equiv.trans_apply, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte,
      Equiv.sumCongr_apply, Sum.map_inl, completeBridgeGraph_adj_inl_inl, ne_eq,
      eS.injective.eq_iff, Subtype.ext_iff]
    exact ⟨fun hne ↦ hS x hx y hy hne, fun hadj ↦ G.ne_of_adj hadj⟩
  · have hyT : y ∈ T := (hcov y).resolve_left hy
    simp only [e, partitionEquivSum, Equiv.trans_apply, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, completeBridgeGraph_adj_inl_inr, heS0, heT0,
      hcross x hx y hyT]
  · have hxT : x ∈ T := (hcov x).resolve_left hx
    simp only [e, partitionEquivSum, Equiv.trans_apply, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte,
      Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, completeBridgeGraph_adj_inr_inl, heS0, heT0]
    rw [G.adj_comm, hcross y hy x hxT]
  · have hxT : x ∈ T := (hcov x).resolve_left hx
    have hyT : y ∈ T := (hcov y).resolve_left hy
    simp only [e, partitionEquivSum, Equiv.trans_apply, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte,
      Equiv.sumCongr_apply, Sum.map_inr, completeBridgeGraph_adj_inr_inr, ne_eq,
      eT.injective.eq_iff, Subtype.ext_iff]
    exact ⟨fun hne ↦ hT x hxT y hyT hne, fun hadj ↦ G.ne_of_adj hadj⟩

/-- Every graph in $\hat{\mathcal{G}} \setminus \mathcal{G}$ belongs to the complete-bridge class
$\mathcal{C}$. -/
theorem isMCPGBridge_of_isMCPG_not_isMPG {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsMCPG G) (hnot : ¬ IsMPG G) : IsMCPGBridge G := by
  classical
  obtain ⟨hcard, hconn, hcf, hcol, hmin⟩ := (isMCPG_iff G).mp hG
  have hnoTri := cliqueFree_three_iff_no_triangle.mp hcf
  have hordered : ∀ {p q : V}, G.Adj p q → ¬ (G.deleteEdges {s(p, q)}).Connected →
      (Finset.univ.filter fun x ↦ (G.deleteEdges {s(p, q)}).Reachable q x).card ≤
      (Finset.univ.filter fun x ↦ (G.deleteEdges {s(p, q)}).Reachable p x).card →
      IsMCPGBridge G := by
    intro p q hpq hdisc hcard_le
    let H := G.deleteEdges {s(p, q)}
    let S₁ : Finset V := Finset.univ.filter fun x ↦ H.Reachable p x
    let S₂ : Finset V := Finset.univ.filter fun x ↦ H.Reachable q x
    have hcov : ∀ x : V, x ∈ S₁ ∨ x ∈ S₂ := by
      have hwalk : ∀ {a b : V}, G.Walk a b → (H.Reachable p a ∨ H.Reachable q a) →
          (H.Reachable p b ∨ H.Reachable q b) := by
        intro a b w
        induction w with
        | nil => exact id
        | @cons a c b hac _ ih =>
          intro ha; apply ih
          by_cases he : s(a, c) = s(p, q)
          · rw [Sym2.eq_iff] at he
            rcases he with ⟨_, hc⟩ | ⟨_, hc⟩
            · rw [hc]; exact Or.inr (Reachable.refl q)
            · rw [hc]; exact Or.inl (Reachable.refl p)
          · have hacH : H.Adj a c := deleteEdges_adj.mpr ⟨hac, by simpa using he⟩
            exact ha.imp (·.trans hacH.reachable) (·.trans hacH.reachable)
      intro x; obtain ⟨w⟩ := hconn p x; simpa [S₁, S₂] using hwalk w (Or.inl (Reachable.refl p))
    have hnotpq : ¬ H.Reachable p q := by
      intro hpqH; apply hdisc
      have hreach : ∀ x : V, H.Reachable p x := fun x ↦
        (hcov x).elim (fun h ↦ (Finset.mem_filter.mp h).2)
          (fun h ↦ hpqH.trans (Finset.mem_filter.mp h).2)
      exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨p⟩ }
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      hnotpq ((Finset.mem_filter.mp hx1).2.trans (Finset.mem_filter.mp hx2).2.symm)
    have hp1 : p ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl _⟩
    have hq2 : q ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl _⟩
    have hcross : ∀ x ∈ S₁, ∀ y ∈ S₂, G.Adj x y ↔ x = p ∧ y = q := by
      intro x hx y hy
      refine ⟨fun hxy ↦ ?_, fun ⟨hx', hy'⟩ ↦ hx' ▸ hy' ▸ hpq⟩
      by_cases he : s(x, y) = s(p, q)
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨hxp, hyq⟩ | ⟨hxq, _⟩
        · exact ⟨hxp, hyq⟩
        · exact (Finset.disjoint_left.mp hdisj hx (hxq ▸ hq2)).elim
      · have hxyH : H.Adj x y := deleteEdges_adj.mpr ⟨hxy, by simpa using he⟩
        exact (hnotpq (((Finset.mem_filter.mp hx).2.trans hxyH.reachable).trans
          (Finset.mem_filter.mp hy).2.symm)).elim
    have hS₁pos : 1 ≤ S₁.card := Finset.one_le_card.mpr ⟨p, hp1⟩
    have hS₂pos : 1 ≤ S₂.card := Finset.one_le_card.mpr ⟨q, hq2⟩
    by_cases hgt : 1 < S₂.card
    · have hS₁ : ∀ x ∈ S₁, ∀ y ∈ S₁, x ≠ y → G.Adj x y := fun x hx y hy hxy ↦ by
        by_contra hnadj; obtain ⟨z, hz, hzq⟩ := Finset.exists_mem_ne hgt q
        exact hnoTri x y z ⟨hxy, hnadj⟩
          ⟨fun h ↦ Finset.disjoint_left.mp hdisj hy (h ▸ hz),
            fun h ↦ hzq ((hcross y hy z hz).mp h).2⟩
          ⟨fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hz),
            fun h ↦ hzq ((hcross x hx z hz).mp h).2⟩
      have hS₂ : ∀ x ∈ S₂, ∀ y ∈ S₂, x ≠ y → G.Adj x y := fun x hx y hy hxy ↦ by
        by_contra hnadj
        obtain ⟨z, hz, hzp⟩ := Finset.exists_mem_ne (lt_of_lt_of_le hgt hcard_le) p
        exact hnoTri x y z ⟨hxy, hnadj⟩
          ⟨fun h ↦ Finset.disjoint_right.mp hdisj hy (h ▸ hz),
            fun h ↦ hzp ((hcross z hz y hy).mp h.symm).1⟩
          ⟨fun h ↦ Finset.disjoint_right.mp hdisj hx (h ▸ hz),
            fun h ↦ hzp ((hcross z hz x hx).mp h.symm).1⟩
      exact (isMCPGBridge_iff G).mpr ⟨S₁.card, S₂.card, Or.inl ⟨hgt, hcard_le⟩,
        nonempty_iso_completeBridgeGraph_of_partition hdisj hcov hp1 hq2 hS₁ hS₂ hcross⟩
    · have hS₂card1 : S₂.card = 1 := by omega
      have hS₂eq : S₂ = {q} := by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hS₂card1
        have hqz : q = z := Finset.mem_singleton.mp (hz ▸ hq2)
        rw [hz, hqz]
      have hS₁erase : ∀ x ∈ S₁.erase p, ∀ y ∈ S₁.erase p, x ≠ y → G.Adj x y :=
        fun x hx y hy hxy ↦ by
          by_contra hnadj
          obtain ⟨hxp, hx1⟩ := Finset.mem_erase.mp hx
          obtain ⟨hyp, hy1⟩ := Finset.mem_erase.mp hy
          exact hnoTri x y q ⟨hxy, hnadj⟩
            ⟨fun h ↦ Finset.disjoint_left.mp hdisj hy1 (h ▸ hq2),
              fun h ↦ hyp ((hcross y hy1 q hq2).mp h).1⟩
            ⟨fun h ↦ Finset.disjoint_left.mp hdisj hx1 (h ▸ hq2),
              fun h ↦ hxp ((hcross x hx1 q hq2).mp h).1⟩
      by_cases hall : ∀ x ∈ S₁, x ≠ p → G.Adj p x
      · have hS₁ : ∀ x ∈ S₁, ∀ y ∈ S₁, x ≠ y → G.Adj x y := fun x hx y hy hxy ↦ by
          by_cases hxp : x = p
          · exact hxp ▸ hall y hy (hxp ▸ hxy).symm
          · by_cases hyp : y = p
            · exact hyp ▸ (hall x hx hxp).symm
            · exact hS₁erase x (Finset.mem_erase.mpr ⟨hxp, hx⟩) y
                (Finset.mem_erase.mpr ⟨hyp, hy⟩) hxy
        have hS₂ : ∀ x ∈ S₂, ∀ y ∈ S₂, x ≠ y → G.Adj x y := fun x hx y hy hxy ↦ by
          rw [hS₂eq, Finset.mem_singleton] at hx hy; exact (hxy (hx.trans hy.symm)).elim
        obtain ⟨e⟩ := nonempty_iso_completeBridgeGraph_of_partition hdisj hcov hp1 hq2
          hS₁ hS₂ hcross
        rw [hS₂card1] at e
        have hmn := (isMCPG_completeBridgeGraph_iff le_rfl hS₁pos).mp ((iso_isMCPG_iff e).mp hG)
        exact (isMCPGBridge_iff G).mpr ⟨S₁.card, 1, hmn, ⟨e⟩⟩
      · push Not at hall
        obtain ⟨b, hb1, hbp, hnb⟩ := hall
        obtain ⟨w⟩ := (Finset.mem_filter.mp hb1).2
        have hex_a : ∃ a ∈ S₁.erase p, G.Adj p a := by
          cases w with
          | nil => exact (hbp rfl).elim
          | @cons _ a _ hpa _ =>
            exact ⟨a, Finset.mem_erase.mpr ⟨(H.ne_of_adj hpa).symm,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa.reachable⟩⟩, (deleteEdges_adj.mp hpa).1⟩
        obtain ⟨a, haE, hpa⟩ := hex_a
        have haq : a ≠ q := fun h ↦
          Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp haE).2 (h ▸ hq2)
        have hmemE : ∀ z : V, ¬ (z = p ∨ z = q) → z ∈ S₁.erase p := fun z hz ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hz (Or.inl h),
            (hcov z).resolve_right fun h2 ↦ hz (Or.inr (Finset.mem_singleton.mp (hS₂eq ▸ h2)))⟩
        have huniq : ∀ x ∈ S₁.erase p, G.Adj p x → x = a := fun x hxE hpx ↦ by
          by_contra hxa
          let G' := G.deleteEdges {s(p, a)}
          have hpx' : G'.Adj p x := deleteEdges_adj.mpr ⟨hpx, by
            simp [hxa, (Finset.mem_erase.mp haE).1.symm]⟩
          have hqp' : G'.Adj q p := deleteEdges_adj.mpr ⟨hpq.symm, by
            simp [(G.ne_of_adj hpq).symm, haq.symm]⟩
          have hG'conn : G'.Connected := by
            have hreach : ∀ z : V, G'.Reachable z x := fun z ↦ by
              by_cases hzp : z = p
              · exact hzp ▸ hpx'.reachable
              · by_cases hzq : z = q
                · exact hzq ▸ hqp'.reachable.trans hpx'.reachable
                · by_cases hzx : z = x
                  · exact hzx ▸ Reachable.refl _
                  · exact (deleteEdges_adj.mpr ⟨hS₁erase z (hmemE z (by tauto)) x hxE hzx, by
                      simp [hzp, (Finset.mem_erase.mp hxE).1]⟩).reachable
            exact { preconnected := fun u v ↦ (hreach u).trans (hreach v).symm, nonempty := ⟨x⟩ }
          have hG'col2 : (G')ᶜ.Colorable 2 := by
            refine ⟨Coloring.mk (fun z ↦ if z = p ∨ z = q then (0 : Fin 2) else 1) ?_⟩
            intro u v huv
            rw [compl_adj] at huv
            by_cases hu : u = p ∨ u = q <;> by_cases hv : v = p ∨ v = q
            · exfalso; apply huv.2
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact (huv.1 rfl).elim | exact hqp'.symm | exact hqp'
            · simp [hu, hv]
            · simp [hu, hv]
            · exfalso; apply huv.2
              exact deleteEdges_adj.mpr ⟨hS₁erase u (hmemE u hu) v (hmemE v hv) huv.1, by
                simp [show u ≠ p from fun h ↦ hu (Or.inl h),
                  show v ≠ p from fun h ↦ hv (Or.inl h)]⟩
          exact hmin p a hpa ⟨hG'conn, cliqueFree_three_of_colorable_two hG'col2,
            colorable_three_of_colorable_two hG'col2⟩
        let S' : Finset V := S₁.erase p
        let T' : Finset V := {p, q}
        have hdisj' : Disjoint S' T' := Finset.disjoint_left.mpr fun x hxS hxT ↦ by
          obtain ⟨hxp, hx1⟩ := Finset.mem_erase.mp hxS
          rcases Finset.mem_insert.mp hxT with rfl | hxq
          · exact hxp rfl
          · exact Finset.disjoint_left.mp hdisj hx1 (Finset.mem_singleton.mp hxq ▸ hq2)
        have hcov' : ∀ x : V, x ∈ S' ∨ x ∈ T' := fun x ↦ by
          by_cases hx : x = p ∨ x = q
          · exact Or.inr (by rcases hx with rfl | rfl <;> simp [T'])
          · exact Or.inl (hmemE x hx)
        have hT' : ∀ x ∈ T', ∀ y ∈ T', x ≠ y → G.Adj x y := fun x hx y hy hxy ↦ by
          simp only [T', Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            first | exact (hxy rfl).elim | exact hpq | exact hpq.symm
        have hcross' : ∀ x ∈ S', ∀ y ∈ T', G.Adj x y ↔ x = a ∧ y = p := fun x hx y hy ↦ by
          simp only [T', Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy' | hy'
          · rw [hy']; exact ⟨fun h ↦ ⟨huniq x hx h.symm, rfl⟩, fun ⟨hx', _⟩ ↦ hx' ▸ hpa.symm⟩
          · rw [hy']; refine ⟨fun h ↦ ?_, fun ⟨_, hqp⟩ ↦ (G.ne_of_adj hpq hqp.symm).elim⟩
            obtain ⟨hxp', hx1⟩ := Finset.mem_erase.mp hx
            exact (hxp' ((hcross x hx1 q hq2).mp h).1).elim
        have hT'card : T'.card = 2 := Finset.card_pair (G.ne_of_adj hpq)
        have hS'card : 2 ≤ S'.card := by
          have hab : a ≠ b := fun h ↦ hnb (h ▸ hpa)
          calc 2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
            _ ≤ S'.card := Finset.card_le_card fun x hx ↦ by
                rcases Finset.mem_insert.mp hx with rfl | hxb
                · exact haE
                · exact Finset.mem_singleton.mp hxb ▸ Finset.mem_erase.mpr ⟨hbp, hb1⟩
        exact (isMCPGBridge_iff G).mpr ⟨S'.card, T'.card, Or.inl ⟨by omega, by omega⟩,
          nonempty_iso_completeBridgeGraph_of_partition hdisj' hcov' haE
            (Finset.mem_insert_self p {q}) hS₁erase hT' hcross'⟩
  rw [isMPG_iff] at hnot; push Not at hnot
  obtain ⟨p, q, hpq, hcf', hcol'⟩ := hnot hcard hconn hcf hcol
  have hdisc : ¬ (G.deleteEdges {s(p, q)}).Connected := fun hc ↦ hmin p q hpq ⟨hc, hcf', hcol'⟩
  by_cases hle :
      (Finset.univ.filter fun x ↦ (G.deleteEdges {s(p, q)}).Reachable q x).card ≤
      (Finset.univ.filter fun x ↦ (G.deleteEdges {s(p, q)}).Reachable p x).card
  · exact hordered hpq hdisc hle
  · have hdisc' : ¬ (G.deleteEdges {s(q, p)}).Connected := by rwa [Sym2.eq_swap]
    have hle' :
        (Finset.univ.filter fun x ↦ (G.deleteEdges {s(q, p)}).Reachable p x).card ≤
        (Finset.univ.filter fun x ↦ (G.deleteEdges {s(q, p)}).Reachable q x).card := by
      rw [Sym2.eq_swap]; omega
    exact hordered hpq.symm hdisc' hle'

/-- Exact set-difference characterization: `G` is an MCPG but not an MPG if and only if `G` is in
the complete-bridge class $\mathcal{C}$. -/
theorem isMCPG_and_not_isMPG_iff_isMCPGBridge {V : Type*} [Fintype V] {G : SimpleGraph V} :
    (IsMCPG G ∧ ¬ IsMPG G) ↔ IsMCPGBridge G :=
  ⟨fun ⟨h1, h2⟩ ↦ isMCPGBridge_of_isMCPG_not_isMPG h1 h2,
    fun h ↦ ⟨isMCPG_of_isMCPGBridge h, not_isMPG_of_isMCPGBridge h⟩⟩

/-- Every MCPG is minimal in the poset of connected solvable prime graphs on the same vertex
set. -/
theorem eq_of_le_of_isMCPG {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hG : IsMCPG G) (hle : H ≤ G) (hconn : H.Connected)
    (hcf : Hᶜ.CliqueFree 3) (hcol : Hᶜ.Colorable 3) : H = G := by
  obtain ⟨_, _, _, _, hmin⟩ := (isMCPG_iff G).mp hG
  by_contra hne
  have hnotle : ¬ G ≤ H := fun hGH ↦ hne (le_antisymm hle hGH)
  rw [SimpleGraph.le_iff_adj] at hnotle; push Not at hnotle
  obtain ⟨u, v, huvG, huvH⟩ := hnotle
  have hHle : H ≤ G.deleteEdges {s(u, v)} := fun x y hxy ↦ by
    rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨hle hxy, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact huvH hxy
    · exact huvH hxy.symm
  have hconn' : (G.deleteEdges {s(u, v)}).Connected :=
    { preconnected := fun x y ↦ (hconn x y).mono hHle, nonempty := hconn.nonempty }
  have hcle : (G.deleteEdges {s(u, v)})ᶜ ≤ Hᶜ := compl_le_compl hHle
  exact hmin u v huvG ⟨hconn', cliqueFree_of_le hcle hcf, colorable_of_le hcle hcol⟩

/-- Every connected solvable prime graph on at least two vertices contains an MCPG spanning
subgraph. -/
theorem exists_le_isMCPG_of_connected_prime {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (hconn : G.Connected) (hp : IsSolvablePrimeGraph G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ IsMCPG H := by
  classical
  let edges : SimpleGraph V → Finset (Sym2 V) := fun K ↦ Finset.univ.filter (· ∈ K.edgeSet)
  let F : Finset (SimpleGraph V) :=
    Finset.univ.filter fun K : SimpleGraph V ↦
      K ≤ G ∧ K.Connected ∧ Kᶜ.CliqueFree 3 ∧ Kᶜ.Colorable 3
  have hGmem : G ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hconn, (isSolvablePrimeGraph_iff G).mp hp⟩
  obtain ⟨H, hHmem, hHmin⟩ := Finset.exists_min_image F (fun K ↦ (edges K).card) ⟨G, hGmem⟩
  obtain ⟨_, hHG, hHconn, hHcf, hHcol⟩ := Finset.mem_filter.mp hHmem
  refine ⟨H, hHG, (isMCPG_iff H).mpr ⟨hcard, hHconn, hHcf, hHcol, ?_⟩⟩
  intro u v huv ⟨hconn', hcf', hcol'⟩
  let H' := H.deleteEdges {s(u, v)}
  have hH'mem : H' ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (deleteEdges_le _).trans hHG, hconn', hcf', hcol'⟩
  have hssub : edges H' ⊂ edges H :=
    (Finset.ssubset_iff_of_subset fun e he ↦ by
      simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact edgeSet_mono (deleteEdges_le _) he).mpr
      ⟨s(u, v), by simp [edges, H.mem_edgeSet.mpr huv], by simp [edges, H']⟩
  exact Nat.not_lt_of_ge (hHmin H' hH'mem) (Finset.card_lt_card hssub)

/-- Every MCPG `G` can be obtained from the complete graph `⊤` by deleting edges one by one while
staying inside connected solvable prime graphs at every intermediate step. -/
theorem exists_edgeRemoval_seq_from_top_of_isMCPG {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsMCPG G) :
    ∃ (k : ℕ) (seq : Fin (k + 1) → SimpleGraph V),
      seq 0 = ⊤ ∧
      seq ⟨k, by omega⟩ = G ∧
      (∀ i : Fin (k + 1), (seq i).Connected ∧ IsSolvablePrimeGraph (seq i)) ∧
      ∀ i : Fin k, ∃ u v : V,
        (seq i.castSucc).Adj u v ∧
        seq i.succ = (seq i.castSucc).deleteEdges {s(u, v)} := by
  classical
  let edges : SimpleGraph V → Finset (Sym2 V) := fun K ↦ Finset.univ.filter (· ∈ K.edgeSet)
  have hconn : G.Connected := hG.connected
  have hp : IsSolvablePrimeGraph G := hG.isSolvablePrimeGraph
  have haux : ∀ (k : ℕ) (H : SimpleGraph V), G ≤ H → (edges H \ edges G).card = k →
      ∃ seq : Fin (k + 1) → SimpleGraph V,
        seq 0 = H ∧ seq ⟨k, by omega⟩ = G ∧
        (∀ i : Fin (k + 1), (seq i).Connected ∧ IsSolvablePrimeGraph (seq i)) ∧
        ∀ i : Fin k, ∃ u v : V, (seq i.castSucc).Adj u v ∧
          seq i.succ = (seq i.castSucc).deleteEdges {s(u, v)} := by
    intro k
    induction k with
    | zero =>
      intro H hGH hcard0
      have hemp : edges H \ edges G = ∅ := Finset.card_eq_zero.mp hcard0
      have hHG : H ≤ G := fun u v huv ↦ by
        by_contra hnot
        have hmem : s(u, v) ∈ edges H \ edges G := by
          simp [edges, H.mem_edgeSet.mpr huv, G.mem_edgeSet, hnot]
        exact Finset.notMem_empty _ (hemp ▸ hmem)
      have heq : H = G := le_antisymm hHG hGH
      subst heq
      exact ⟨fun _ ↦ H, rfl, rfl, fun _ ↦ ⟨hconn, hp⟩, fun i ↦ i.elim0⟩
    | succ k ih =>
      intro H hGH hcard
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (edges H \ edges G).card)
      induction e using Sym2.ind with | _ u v =>
      obtain ⟨heH, heG⟩ := Finset.mem_sdiff.mp he
      have huvH : H.Adj u v := H.mem_edgeSet.mp (Finset.mem_filter.mp heH).2
      have huvG : ¬ G.Adj u v := fun h ↦ heG (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      let H' := H.deleteEdges {s(u, v)}
      have hGH' : G ≤ H' := fun x y hxy ↦ by
        rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        refine ⟨hGH hxy, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact huvG hxy
        · exact huvG hxy.symm
      have hsdiff : edges H' \ edges G = (edges H \ edges G).erase s(u, v) := by
        ext f
        simp only [edges, H', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_univ, true_and, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        tauto
      have hcard' : (edges H' \ edges G).card = k := by
        rw [hsdiff, Finset.card_erase_of_mem he, hcard]; omega
      obtain ⟨seq', h0', hk', hinv', hstep'⟩ := ih H' hGH' hcard'
      have hHconn : H.Connected :=
        { preconnected := fun x y ↦ (hconn x y).mono hGH, nonempty := hconn.nonempty }
      refine ⟨Fin.cons H seq', rfl, ?_, fun i ↦ Fin.cases ⟨hHconn, hp.mono hGH⟩ hinv' i,
        fun i ↦ Fin.cases ⟨u, v, huvH, by simp [h0', H']⟩ (fun j ↦ by
          simpa [Fin.cons_succ] using hstep' j) i⟩
      exact (Fin.cons_succ (α := fun _ ↦ SimpleGraph V) H seq' ⟨k, Nat.lt_succ_self k⟩).trans hk'
  exact ⟨(edges ⊤ \ edges G).card, haux _ ⊤ le_top rfl⟩

end BridgeAndDifference

/-! ### 2. PDMPGs, Maximal Triangle-Free 3-Colorable Graphs, and Chromatic Number (Section 8) -/

section SectionEightCore

/-- On a vertex type of cardinality at least `2`, `G` is a PDMPG if and only if its complement
`Gᶜ` is a maximal triangle-free, `3`-colorable graph. -/
theorem isPDMPG_iff_compl_isMaxTriFreeThreeColorable {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : 2 ≤ Fintype.card V) :
    IsPDMPG G ↔ IsMaxTriFreeThreeColorable Gᶜ := by
  rw [isPDMPG_iff, isMaxTriFreeThreeColorable_iff]
  refine ⟨fun ⟨_, hcf, hcol, hmin⟩ ↦ ⟨hcf, hcol, fun u v hne hnadj hbad ↦ ?_⟩,
    fun ⟨hcf, hcol, hmax⟩ ↦ ⟨hcard, hcf, hcol, fun u v huv hbad ↦ ?_⟩⟩
  · have huv : G.Adj u v := by by_contra hna; exact hnadj ⟨hne, hna⟩
    rw [← compl_deleteEdges_singleton] at hbad
    exact hmin u v huv hbad
  · rw [compl_deleteEdges_singleton] at hbad
    exact hmax u v (G.ne_of_adj huv) (fun h ↦ h.2 huv) hbad

/-- Graph complementation yields an equivalence between PDMPGs and maximal triangle-free,
`3`-colorable graphs on any finite vertex type with at least `2` vertices. -/
def pdmpgEquivMaxTriFreeThreeColorable (V : Type*) [Fintype V] (hcard : 2 ≤ Fintype.card V) :
    {G : SimpleGraph V // IsPDMPG G} ≃ {H : SimpleGraph V // IsMaxTriFreeThreeColorable H} where
  toFun G := ⟨G.1ᶜ, (isPDMPG_iff_compl_isMaxTriFreeThreeColorable hcard).mp G.2⟩
  invFun H := ⟨H.1ᶜ, (isPDMPG_iff_compl_isMaxTriFreeThreeColorable hcard).mpr (by simpa using H.2)⟩
  left_inv G := Subtype.ext (compl_compl G.1)
  right_inv H := Subtype.ext (compl_compl H.1)

/-- Forward evaluation of `pdmpgEquivMaxTriFreeThreeColorable`. -/
@[simp]
theorem pdmpgEquivMaxTriFreeThreeColorable_apply {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) (G : {G : SimpleGraph V // IsPDMPG G}) :
    (pdmpgEquivMaxTriFreeThreeColorable V hcard G).1 = G.1ᶜ := by
  rfl

/-- Inverse evaluation of `pdmpgEquivMaxTriFreeThreeColorable`. -/
@[simp]
theorem pdmpgEquivMaxTriFreeThreeColorable_symm_apply {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) (H : {H : SimpleGraph V // IsMaxTriFreeThreeColorable H}) :
    ((pdmpgEquivMaxTriFreeThreeColorable V hcard).symm H).1 = H.1ᶜ := by
  rfl

/-- For a finite graph `G` on at least `2` vertices whose complement is triangle-free, `G` is
disconnected if and only if `Gᶜ` is isomorphic to a complete bipartite graph $K_{a,b}$ with
$a, b \ge 1$. -/
theorem not_connected_and_compl_cliqueFree_three_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : 2 ≤ Fintype.card V) (hcf : Gᶜ.CliqueFree 3) :
    ¬ G.Connected ↔
      ∃ (a b : ℕ), 1 ≤ a ∧ 1 ≤ b ∧ Nonempty (Gᶜ ≃g completeBipartiteGraph (Fin a) (Fin b)) := by
  classical
  constructor
  · intro hdisc
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hnotpre : ¬ G.Preconnected := fun hpre ↦ hdisc ⟨hpre⟩
    rw [Preconnected] at hnotpre; push Not at hnotpre
    obtain ⟨u₀, v₀, hnotr⟩ := hnotpre
    let S₁ : Finset V := Finset.univ.filter (G.Reachable u₀)
    let S₂ : Finset V := Finset.univ.filter (fun x ↦ ¬ G.Reachable u₀ x)
    have hu₀ : u₀ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl _⟩
    have hv₀ : v₀ ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotr⟩
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    have hcov : ∀ x : V, x ∈ S₁ ∨ x ∈ S₂ := fun x ↦ by
      by_cases hx : G.Reachable u₀ x
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    have hcross : ∀ x ∈ S₁, ∀ y ∈ S₂, Gᶜ.Adj x y := fun x hx y hy ↦
      ⟨fun hxy ↦ (Finset.mem_filter.mp hy).2 (hxy ▸ (Finset.mem_filter.mp hx).2),
        fun hadj ↦ (Finset.mem_filter.mp hy).2 ((Finset.mem_filter.mp hx).2.trans hadj.reachable)⟩
    have hnoTri := cliqueFree_three_iff_no_triangle.mp hcf
    have hind₁ : ∀ x ∈ S₁, ∀ y ∈ S₁, ¬ Gᶜ.Adj x y := fun x hx y hy hxy ↦
      hnoTri x y v₀ hxy (hcross y hy v₀ hv₀) (hcross x hx v₀ hv₀)
    have hind₂ : ∀ x ∈ S₂, ∀ y ∈ S₂, ¬ Gᶜ.Adj x y := fun x hx y hy hxy ↦
      hnoTri x y u₀ hxy (hcross u₀ hu₀ y hy).symm (hcross u₀ hu₀ x hx).symm
    let e : V ≃ Fin S₁.card ⊕ Fin S₂.card :=
      (partitionEquivSum hdisj hcov).trans (Equiv.sumCongr S₁.equivFin S₂.equivFin)
    refine ⟨S₁.card, S₂.card, Finset.one_le_card.mpr ⟨u₀, hu₀⟩, Finset.one_le_card.mpr ⟨v₀, hv₀⟩,
      ⟨⟨e, fun {x y} ↦ ?_⟩⟩⟩
    by_cases hx : x ∈ S₁ <;> by_cases hy : y ∈ S₁
    · simp [e, partitionEquivSum, hx, hy, hind₁ x hx y hy]
    · simp [e, partitionEquivSum, hx, hy, hcross x hx y ((hcov y).resolve_left hy)]
    · simp [e, partitionEquivSum, hx, hy, (hcross y hy x ((hcov x).resolve_left hx)).symm]
    · simp [e, partitionEquivSum, hx, hy,
        hind₂ x ((hcov x).resolve_left hx) y ((hcov y).resolve_left hy)]
  · rintro ⟨a, b, ha, hb, ⟨e⟩⟩ hconn
    have ec : G ≃g (completeBipartiteGraph (Fin a) (Fin b))ᶜ := by
      simpa using SimpleGraph.Iso.compl e
    exact not_connected_sum_of_no_cross (G := (completeBipartiteGraph (Fin a) (Fin b))ᶜ)
      ⟨0, ha⟩ ⟨0, hb⟩ (fun i j h ↦ h.2 (by simp)) (ec.connected_iff.mp hconn)

/-- The complement of a maximal triangle-free, `3`-colorable graph with chromatic number `3` is a
minimal prime graph. -/
theorem isMPG_compl_of_isMaxTriFreeThreeColorable_chromaticNumber_three {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hH : IsMaxTriFreeThreeColorable H) (hchi : H.chromaticNumber = 3) :
    IsMPG Hᶜ := by
  have hle3 : (3 : ℕ∞) ≤ Fintype.card V := hchi ▸ H.chromaticNumber_le_card
  have hcard3 : 3 ≤ Fintype.card V := by exact_mod_cast hle3
  have hcard : 2 ≤ Fintype.card V := by omega
  rw [isMPG_iff_isPDMPG_and_connected]
  refine ⟨(isPDMPG_iff_compl_isMaxTriFreeThreeColorable hcard).mpr (by simpa using hH), ?_⟩
  by_contra hdisc
  have hcf : (Hᶜ)ᶜ.CliqueFree 3 := by simpa using (isMaxTriFreeThreeColorable_iff H).mp hH |>.1
  obtain ⟨a, b, ha, hb, ⟨e⟩⟩ :=
    (not_connected_and_compl_cliqueFree_three_iff hcard hcf).mp hdisc
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have e' : H ≃g completeBipartiteGraph (Fin a) (Fin b) := by simpa using e
  have h2 : H.chromaticNumber = 2 := by
    rw [chromaticNumber_congr e', CompleteBipartiteGraph.chromaticNumber]
  rw [hchi] at h2
  exact absurd h2 (by decide)

/-- The complement of every minimal prime graph is not `2`-colorable. -/
theorem not_colorable_two_compl_of_isMPG {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsMPG G) : ¬ Gᶜ.Colorable 2 := by
  classical
  rintro ⟨c⟩
  obtain ⟨hcard, hconn, _, _, hmin⟩ := (isMPG_iff G).mp hG
  by_cases hcross : ∃ u v : V, G.Adj u v ∧ c u ≠ c v
  · obtain ⟨u, v, huv, hcne⟩ := hcross
    have hcol2 : (G.deleteEdges {s(u, v)})ᶜ.Colorable 2 := by
      rw [compl_deleteEdges_singleton]
      refine ⟨Coloring.mk c fun {x y} hxy ↦ ?_⟩
      rcases hxy with hG' | hE
      · exact c.valid hG'
      · rw [edge_adj] at hE
        rcases hE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcne
        · exact hcne.symm
    exact hmin u v huv ⟨cliqueFree_three_of_colorable_two hcol2,
      colorable_three_of_colorable_two hcol2⟩
  · push Not at hcross
    have hwalk : ∀ {x y : V}, G.Walk x y → c x = c y := by
      intro x y w
      induction w with
      | nil => rfl
      | cons hadj _ ih => exact (hcross _ _ hadj).trans ih
    have hGcompl : ∀ x y : V, ¬ Gᶜ.Adj x y := fun x y hxy ↦
      c.valid hxy (let ⟨w⟩ := hconn x y; hwalk w)
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv_ne⟩ := exists_pair_ne V
    have huv : G.Adj u v := by by_contra hna; exact hGcompl u v ⟨huv_ne, hna⟩
    have hcol2 : (G.deleteEdges {s(u, v)})ᶜ.Colorable 2 := by
      rw [compl_deleteEdges_singleton]
      refine ⟨Coloring.mk (fun x ↦ if x = u then (0 : Fin 2) else 1) fun {x y} hxy ↦ ?_⟩
      rcases hxy with hG' | hE
      · exact (hGcompl x y hG').elim
      · rw [edge_adj] at hE
        rcases hE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [huv_ne.symm]
    exact hmin u v huv ⟨cliqueFree_three_of_colorable_two hcol2,
      colorable_three_of_colorable_two hcol2⟩

/-- The complement of every minimal prime graph has chromatic number `3`. -/
theorem chromaticNumber_compl_eq_three_of_isMPG {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsMPG G) : Gᶜ.chromaticNumber = 3 :=
  (chromaticNumber_eq_iff_colorable_not_colorable (n := 2)).mpr
    ⟨(isSolvablePrimeGraph_iff G).mp hG.isSolvablePrimeGraph |>.2,
      not_colorable_two_compl_of_isMPG hG⟩

/-- A finite simple graph `G` is a minimal prime graph if and only if `Gᶜ` is a maximal
triangle-free, `3`-colorable graph with chromatic number `3`. -/
theorem isMPG_iff_compl_isMaxTriFreeThreeColorable_and_chromaticNumber_three {V : Type*}
    [Fintype V] {G : SimpleGraph V} :
    IsMPG G ↔ IsMaxTriFreeThreeColorable Gᶜ ∧ Gᶜ.chromaticNumber = 3 :=
  ⟨fun hG ↦ ⟨(isPDMPG_iff_compl_isMaxTriFreeThreeColorable hG.two_le_card).mp
      ((isMPG_iff_isPDMPG_and_connected G).mp hG).1, chromaticNumber_compl_eq_three_of_isMPG hG⟩,
    fun ⟨hmax, hchi⟩ ↦ by
      simpa using isMPG_compl_of_isMaxTriFreeThreeColorable_chromaticNumber_three hmax hchi⟩

end SectionEightCore

/-! ### 3. Induced 5-Cycles in Minimal Prime Graphs and the $C_5$ Witness -/

section InducedFiveCycle

private def cycleGraphFiveIsoCompl : cycleGraph 5 ≃g (cycleGraph 5)ᶜ where
  toEquiv :=
    { toFun := fun i ↦ 2 * i
      invFun := fun i ↦ 3 * i
      left_inv := by decide
      right_inv := by decide }
  map_rel_iff' := by decide

private def cyclicWalk {V : Type*} {H : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ k : ℕ, H.Adj (v k) (v (k + 1))) (k : ℕ) : (d : ℕ) → H.Walk (v k) (v (k + d))
  | 0 => Walk.nil
  | d + 1 => (cyclicWalk v hadj k d).concat (hadj (k + d))

private theorem cyclicWalk_length {V : Type*} {H : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ k : ℕ, H.Adj (v k) (v (k + 1))) (k d : ℕ) :
    (cyclicWalk v hadj k d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [cyclicWalk, ih]

/-- Every minimal prime graph contains an induced `5`-cycle. -/
theorem exists_induced_cycleGraph_five_of_isMPG {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsMPG G) : Nonempty (cycleGraph 5 ↪g G) := by
  classical
  have hH : IsMaxTriFreeThreeColorable Gᶜ :=
    (isMPG_iff_compl_isMaxTriFreeThreeColorable_and_chromaticNumber_three).mp hG |>.1
  have hnot2 : ¬ Gᶜ.Colorable 2 := not_colorable_two_compl_of_isMPG hG
  obtain ⟨hcf, ⟨c⟩, hmax⟩ := (isMaxTriFreeThreeColorable_iff Gᶜ).mp hH
  have hnoTri := cliqueFree_three_iff_no_triangle.mp hcf
  have hex : ∃ L : ℕ, Odd L ∧ ∃ (v : V) (p : Gᶜ.Walk v v), p.length = L := by
    by_contra hnone
    push Not at hnone
    have heven : ∀ (v : V) (p : Gᶜ.Walk v v), Even p.length := fun v p ↦
      Nat.not_odd_iff_even.mp fun hodd ↦ hnone p.length hodd v p rfl
    let rep : Gᶜ.ConnectedComponent → V := fun c ↦ (Quot.exists_rep c).choose
    have hrep : ∀ c : Gᶜ.ConnectedComponent, Gᶜ.connectedComponentMk (rep c) = c :=
      fun c ↦ (Quot.exists_rep c).choose_spec
    let w : ∀ v : V, Gᶜ.Walk (rep (Gᶜ.connectedComponentMk v)) v :=
      fun v ↦ (ConnectedComponent.exact (hrep (Gᶜ.connectedComponentMk v))).some
    refine hnot2 ⟨Coloring.mk (fun v ↦ ⟨(w v).length % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
    intro u v huv
    have hr : rep (Gᶜ.connectedComponentMk u) = rep (Gᶜ.connectedComponentMk v) :=
      congrArg rep (ConnectedComponent.sound huv.reachable)
    obtain ⟨k, hk⟩ := heven (rep (Gᶜ.connectedComponentMk u))
      ((w u).append (Walk.cons huv ((w v).reverse.copy rfl hr.symm)))
    simp only [Walk.length_append, Walk.length_cons, Walk.length_copy, Walk.length_reverse] at hk
    intro hcol
    have hmod : (w u).length % 2 = (w v).length % 2 := congrArg Fin.val hcol
    omega
  let L : ℕ := Nat.find hex
  have hL_spec := Nat.find_spec hex
  have hL_odd : Odd L := hL_spec.1
  obtain ⟨v₀, p, hp_len⟩ := hL_spec.2
  change p.length = L at hp_len
  have hL_min : ∀ {m : ℕ}, m < L → Odd m → ∀ {u : V} (q : Gᶜ.Walk u u), q.length ≠ m :=
    fun hm hmodd _ q hq ↦ Nat.find_min hex hm ⟨hmodd, _, q, hq⟩
  have hL_pos : 0 < L := by obtain ⟨r, hr⟩ := hL_odd; omega
  let v : ℕ → V := fun k ↦ p.getVert (k % L)
  have hv_mod : ∀ k : ℕ, v (k + L) = v k := fun k ↦ by simp [v, Nat.add_mod_right]
  have hvL : p.getVert L = p.getVert 0 := by rw [← hp_len, p.getVert_length, p.getVert_zero]
  have hadj : ∀ k : ℕ, Gᶜ.Adj (v k) (v (k + 1)) := by
    intro k
    have hr : k % L < L := Nat.mod_lt k hL_pos
    have hstep : Gᶜ.Adj (p.getVert (k % L)) (p.getVert (k % L + 1)) :=
      p.adj_getVert_succ (by omega)
    by_cases hlast : k % L + 1 = L
    · have hmod : (k + 1) % L = 0 := by
        rw [← Nat.dvd_iff_mod_eq_zero]
        refine ⟨k / L + 1, ?_⟩
        rw [Nat.mul_add_one]; have := Nat.div_add_mod k L; omega
      simpa [v, hmod, hlast, hvL] using hstep
    · have hmod : (k + 1) % L = k % L + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega)]
      simpa [v, hmod] using hstep
  have hL5 : 5 ≤ L := by
    obtain ⟨r, hr⟩ := hL_odd; by_contra hlt
    rcases (by omega : L = 1 ∨ L = 3) with h1 | h3
    · have h0 := hadj 0; rw [show v 1 = v 0 by simp [v, h1]] at h0; exact Gᶜ.ne_of_adj h0 rfl
    · have h20 : Gᶜ.Adj (v 2) (v 0) := by simpa [show v 3 = v 0 by simp [v, h3]] using hadj 2
      exact hnoTri _ _ _ (hadj 0) (hadj 1) h20.symm
  have hinj : ∀ {i j : ℕ}, i < L → j < L → v i = v j → i = j := by
    intro i j hi hj heq; by_contra hne
    suffices haux : ∀ {a b : ℕ}, a < b → b < L → v a = v b → False by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact haux hlt hj heq
      · exact haux hgt hi heq.symm
    intro a b hab hbL hvab
    by_cases hpar : Odd (b - a)
    · have hEnd : v (a + (b - a)) = v a := by rw [Nat.add_sub_cancel' (le_of_lt hab), hvab]
      exact hL_min (by omega) hpar ((cyclicWalk v hadj a (b - a)).copy rfl hEnd)
        (by simp [cyclicWalk_length])
    · have hpar2 : Odd (L - (b - a)) := by
        obtain ⟨k1, hk1⟩ := Nat.not_odd_iff_even.mp hpar
        obtain ⟨k2, hk2⟩ := hL_odd; exact ⟨k2 - k1, by omega⟩
      have hEnd : v (b + (L - (b - a))) = v b := by
        rw [show b + (L - (b - a)) = a + L by omega, hv_mod, hvab]
      exact hL_min (by omega) hpar2 ((cyclicWalk v hadj b (L - (b - a))).copy rfl hEnd)
        (by simp [cyclicWalk_length])
  have hnochord : ∀ {k d : ℕ}, 2 ≤ d → d + 2 ≤ L → ¬ Gᶜ.Adj (v k) (v (k + d)) := by
    intro k d hd1 hd2 hkd
    by_cases hpar : Even d
    · exact hL_min (by omega) hpar.add_one ((cyclicWalk v hadj k d).concat hkd.symm)
        (by simp [cyclicWalk_length])
    · have hodd : Odd (L - d + 1) := by
        obtain ⟨k1, hk1⟩ := Nat.not_even_iff_odd.mp hpar
        obtain ⟨k2, hk2⟩ := hL_odd; exact ⟨k2 - k1, by omega⟩
      have hEnd : v (k + d + (L - d)) = v k := by rw [show k + d + (L - d) = k + L by omega, hv_mod]
      exact hL_min (by omega) hodd
        (Walk.cons hkd ((cyclicWalk v hadj (k + d) (L - d)).copy rfl hEnd))
        (by simp [cyclicWalk_length])
  by_cases hL5eq : L = 5
  · have hstep5 : ∀ i j : Fin 5, (cycleGraph 5).Adj i j →
        j.val = (i.val + 1) % 5 ∨ i.val = (j.val + 1) % 5 := by decide
    have hchord5 : ∀ i j : Fin 5, i ≠ j → ¬ (cycleGraph 5).Adj i j →
        (2 ≤ j.val - i.val ∧ j.val - i.val + 2 ≤ 5 ∧ i.val ≤ j.val) ∨
        (2 ≤ i.val - j.val ∧ i.val - j.val + 2 ≤ 5 ∧ j.val ≤ i.val) := by decide
    have hadj5 : ∀ i j : Fin 5, (cycleGraph 5).Adj i j ↔ Gᶜ.Adj (v i.val) (v j.val) := by
      intro i j; constructor
      · intro hcyc
        rcases hstep5 i j hcyc with h | h
        · simpa [v, hL5eq, h] using hadj i.val
        · simpa [v, hL5eq, h] using (hadj j.val).symm
      · intro hij; by_contra hnc
        have hne : i ≠ j := fun h ↦ by subst h; exact Gᶜ.ne_of_adj hij rfl
        rcases hchord5 i j hne hnc with ⟨h1, h2, hle⟩ | ⟨h1, h2, hle⟩
        · exact hnochord h1 (by omega) (by rwa [Nat.add_sub_cancel' hle])
        · exact hnochord h1 (by omega) (by rw [Nat.add_sub_cancel' hle]; exact hij.symm)
    let g : (cycleGraph 5)ᶜ ↪g G :=
      { toFun := fun i ↦ v i.val
        inj' := fun i j hij ↦ Fin.ext (hinj (by omega) (by omega) hij)
        map_rel_iff' := fun {i j} ↦ by
          change G.Adj (v i.val) (v j.val) ↔ (cycleGraph 5)ᶜ.Adj i j
          rw [compl_adj, hadj5 i j, compl_adj]
          refine ⟨fun h ↦ ⟨fun heq ↦ G.ne_of_adj h (congrArg (fun x : Fin 5 ↦ v x.val) heq),
            fun hc ↦ hc.2 h⟩, fun ⟨hne, hnc⟩ ↦ ?_⟩
          by_contra hna
          exact hnc ⟨fun hv ↦ hne (Fin.ext (hinj (by omega) (by omega) hv)), hna⟩ }
    exact ⟨cycleGraphFiveIsoCompl.toEmbedding.trans g⟩
  · exfalso
    have hL7 : 7 ≤ L := by obtain ⟨r, hr⟩ := hL_odd; omega
    have hnoCommon : ∀ {d : ℕ}, 3 ≤ d → d + 3 ≤ L →
        ∀ w : V, ¬ (Gᶜ.Adj (v 0) w ∧ Gᶜ.Adj (v d) w) := by
      intro d hd1 hd2 w ⟨hw1, hw2⟩
      by_cases hpar : Odd d
      · have hodd : Odd (d + 2) := by obtain ⟨r, hr⟩ := hpar; exact ⟨r + 1, by omega⟩
        exact hL_min (by omega) hodd
          ((((cyclicWalk v hadj 0 d).copy rfl (by simp)).concat hw2).concat hw1.symm)
          (by simp [cyclicWalk_length])
      · have hodd : Odd (L - d + 2) := by
          obtain ⟨k1, hk1⟩ := Nat.not_odd_iff_even.mp hpar
          obtain ⟨k2, hk2⟩ := hL_odd; exact ⟨k2 - k1 + 1, by omega⟩
        have hEnd : v (d + (L - d)) = v 0 := by rw [show d + (L - d) = 0 + L by omega, hv_mod]
        exact hL_min (by omega) hodd
          (Walk.cons hw1 (Walk.cons hw2.symm ((cyclicWalk v hadj d (L - d)).copy rfl hEnd)))
          (by simp [cyclicWalk_length])
    have hcol_eq : ∀ {d : ℕ}, 3 ≤ d → d + 3 ≤ L → c (v 0) = c (v d) := by
      intro d hd1 hd2; by_contra hne_col
      have hne_v : v 0 ≠ v d := fun h ↦ hne_col (congrArg c h)
      have hnadj : ¬ Gᶜ.Adj (v 0) (v d) := by
        simpa using hnochord (k := 0) (d := d) (by omega) (by omega)
      have hcf' : (Gᶜ ⊔ SimpleGraph.edge (v 0) (v d)).CliqueFree 3 :=
        (cliqueFree_three_sup_edge_iff hcf hne_v).mpr (hnoCommon hd1 hd2)
      have hcol' : (Gᶜ ⊔ SimpleGraph.edge (v 0) (v d)).Colorable 3 := by
        refine ⟨Coloring.mk c fun {x y} hxy ↦ ?_⟩
        rcases hxy with hG' | hE
        · exact c.valid hG'
        · rw [edge_adj] at hE
          rcases hE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne_col
          · exact Ne.symm hne_col
      exact hmax (v 0) (v d) hne_v hnadj ⟨hcf', hcol'⟩
    exact c.valid (hadj 3)
      ((hcol_eq (d := 3) (by omega) (by omega)).symm.trans (hcol_eq (d := 4) (by omega) (by omega)))

/-- Every minimal prime graph has at least `5` vertices. -/
theorem five_le_card_of_isMPG {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : IsMPG G) :
    5 ≤ Fintype.card V := by
  obtain ⟨f⟩ := exists_induced_cycleGraph_five_of_isMPG hG
  simpa using Fintype.card_le_of_injective f f.injective

/-- The `5`-cycle `cycleGraph 5` is a minimal prime graph. -/
theorem isMPG_cycleGraph_five : IsMPG (cycleGraph 5) := by
  rw [isMPG_iff_compl_isMaxTriFreeThreeColorable_and_chromaticNumber_three]
  have hcf : (cycleGraph 5).CliqueFree 3 := by
    rw [cliqueFree_three_iff_no_triangle]; decide
  have hcomm : ∀ u v : Fin 5, u ≠ v → ¬ (cycleGraph 5).Adj u v →
      ∃ w : Fin 5, (cycleGraph 5).Adj u w ∧ (cycleGraph 5).Adj v w := by decide
  have hmax : IsMaxTriFreeThreeColorable (cycleGraph 5) := by
    rw [isMaxTriFreeThreeColorable_iff]
    refine ⟨hcf, ⟨Coloring.mk (fun | 0 | 2 => 0 | 1 | 3 => 1 | 4 => 2) (by decide)⟩,
      fun u v hne hnadj ⟨hcf', _⟩ ↦ ?_⟩
    obtain ⟨w, hw⟩ := hcomm u v hne hnadj
    exact (cliqueFree_three_sup_edge_iff hcf hne).mp hcf' w hw
  have hchi : (cycleGraph 5).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd 5 (by omega) ⟨2, rfl⟩
  exact ⟨(iso_isMaxTriFreeThreeColorable_iff cycleGraphFiveIsoCompl).mp hmax,
    (chromaticNumber_congr cycleGraphFiveIsoCompl.symm).trans hchi⟩

end InducedFiveCycle

end Papers.arxiv_2011_10403
