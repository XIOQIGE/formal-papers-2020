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

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2011_10403.MinimalPrimeGraphs

import Mathlib.Tactic.FinCases

/-!
# Diameter Bounds and Classification for Minimal Prime Graphs

This module formalizes Section 4 of Florez, Higgins, Huang, Keller, and Shen, *Minimal Prime
Graphs of Solvable Groups* (`arXiv:2011.10403`), using Mathlib's extended diameter
`SimpleGraph.ediam : ℕ∞` (assigning `⊤` to disconnected graphs, matching the paper's convention)
and natural-number diameter `SimpleGraph.diam : ℕ`.

## Main declarations

- Isomorphism invariance of diameter: `iso_ediam_eq`, `iso_diam_eq`.
- Complete bridge diameters: `ediam_completeBridgeGraph_one_one`,
  `ediam_completeBridgeGraph_two_one`, `ediam_completeBridgeGraph_of_two_le`,
  `ediam_le_three_of_isMCPGBridge`, `diam_completeBridgeGraph_one_one`,
  `diam_completeBridgeGraph_two_one`, `diam_completeBridgeGraph_of_two_le`,
  `diam_le_three_of_isMCPGBridge`.
- Elementary proof of the diameter-`3` bound for connected graphs with triangle-free complements
  and MCPGs (proved directly without invoking Lucido's group-theoretic theorem):
  `ediam_le_three_of_connected_compl_cliqueFree_three`, `ediam_le_three_of_isMCPG`,
  `diam_le_three_of_isMCPG`.
- Diameter `3` implies `2`-colorable complement, so every MPG has diameter `2`:
  `colorable_two_compl_of_ediam_eq_three`, `ediam_eq_two_of_isMPG`, `diam_eq_two_of_isMPG`.
- Monotonicity under edge deletion and characterization of diameter-`3` solvable prime graphs:
  `ediam_le_ediam_deleteEdges`, `forall_isMCPG_le_isMCPGBridge_of_ediam_eq_three`,
  `HasDiameterThreeCliqueBipartition`, `hasDiameterThreeCliqueBipartition_def`,
  `hasDiameterThreeCliqueBipartition_iff`, `iso_hasDiameterThreeCliqueBipartition_iff`,
  `ediam_eq_three_iff_of_connected_prime`, `diameter_classification`.

## Source correspondence

- `Graph_Theory.tex` (`arXiv:2011.10403`), Section 4:
  - Proposition 4.1 (`\label{MCPG diameter}`, L563–578): `ediam_completeBridgeGraph_one_one`,
    `ediam_completeBridgeGraph_two_one`, `ediam_completeBridgeGraph_of_two_le`,
    `ediam_le_three_of_isMCPGBridge`.
  - Lemma 4.2 (`\label{MCPG diameter upper-bound}`, L582–589):
    `ediam_le_three_of_connected_compl_cliqueFree_three`, `ediam_le_three_of_isMCPG`.
  - Theorem 4.3 (`\label{diameter 3 implies 2-colorable}`, L591–623):
    `colorable_two_compl_of_ediam_eq_three`.
  - Corollary 4.4 (`\label{MPGs have diameter 2}`, L624–629): `ediam_eq_two_of_isMPG`.
  - Lemma 4.5 (`\label{edge removal doesn't decrease diameter}`, L631–636):
    `ediam_le_ediam_deleteEdges`.
  - Lemma 4.6 (`\label{Characterization of prime graphs w/ diameter 3}`, L637–644):
    `forall_isMCPG_le_isMCPGBridge_of_ediam_eq_three`, `ediam_eq_three_iff_of_connected_prime`.
  - Theorem 4.7 (`\label{classifying graphs by their diameter}`, L648–663):
    `diameter_classification`.

## Formalization notes

In Section 4, Lemma 4.6 (`\label{Characterization of prime graphs w/ diameter 3}`, L638) and
Theorem 4.7 (iii) (`\label{classifying graphs by their diameter}`, L653) state an equivalence
between $\mathrm{diam}(\Gamma) = 3$ and every MCPG spanning subgraph belonging to $\mathcal{C}$,
whereas only the forward implication holds in general (the four-vertex graph obtained from
$B_{2,2}$ by adjoining one edge between a non-bridge vertex of one $K_2$ and the bridge vertex
of the other $K_2$ has diameter $2$ while still having only copies of $B_{2,2}$ as its MCPG
spanning subgraphs).
`forall_isMCPG_le_isMCPGBridge_of_ediam_eq_three` formalizes the valid forward implication, and
`ediam_eq_three_iff_of_connected_prime` together with `diameter_classification` give the sharp
bi-implication via `HasDiameterThreeCliqueBipartition`.
-/

public section

namespace Papers.arxiv_2011_10403

open SimpleGraph

/-! ### 1. Isomorphism Invariance and Complete Bridge Graph Diameters -/

section BridgeDiameters

/-- Graph isomorphisms preserve the extended diameter `SimpleGraph.ediam`. -/
theorem iso_ediam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.ediam = H.ediam := by
  refine le_antisymm ?_ ?_
  · rw [ediam_def]
    refine iSup_le fun p ↦ ?_
    rw [← e.edist_eq p.1 p.2]
    exact edist_le_ediam
  · rw [ediam_def]
    refine iSup_le fun q ↦ ?_
    rw [← e.symm.edist_eq q.1 q.2]
    exact edist_le_ediam

/-- Graph isomorphisms preserve the natural-number diameter `SimpleGraph.diam`. -/
theorem iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.diam = H.diam :=
  congrArg ENat.toNat (iso_ediam_eq e)

/-- The complete bridge graph $B_{1,1}$ is isomorphic to $K_2$ and has extended diameter `1`. -/
theorem ediam_completeBridgeGraph_one_one : (completeBridgeGraph 1 1).ediam = 1 := by
  have htop : completeBridgeGraph 1 1 = ⊤ := by
    ext x y
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> simp
  rw [htop]
  exact ediam_top

/-- The complete bridge graph $B_{1,1}$ has natural-number diameter `1`. -/
theorem diam_completeBridgeGraph_one_one : (completeBridgeGraph 1 1).diam = 1 := by
  rw [diam, ediam_completeBridgeGraph_one_one, ENat.toNat_one]

/-- The complete bridge graph $B_{2,1}$ is a path of three vertices and has extended
diameter `2`. -/
theorem ediam_completeBridgeGraph_two_one : (completeBridgeGraph 2 1).ediam = 2 := by
  let p : Fin 2 ⊕ Fin 1 := .inl ⟨0, by omega⟩
  let u : Fin 2 ⊕ Fin 1 := .inl ⟨1, by omega⟩
  let q : Fin 2 ⊕ Fin 1 := .inr ⟨0, by omega⟩
  refine le_antisymm ?_ ?_
  · have hecc : (completeBridgeGraph 2 1).eccent p ≤ 1 := by
      rw [eccent_le_one_iff]
      intro v hne
      rcases v with j | j
      · have hj : ⟨0, by omega⟩ ≠ j := fun h ↦ hne (congrArg Sum.inl h)
        exact (completeBridgeGraph_adj_inl_inl 2 1 _ _).mpr hj
      · have hj : j.val = 0 := by omega
        exact (completeBridgeGraph_adj_inl_inr 2 1 _ _).mpr ⟨rfl, hj⟩
    calc (completeBridgeGraph 2 1).ediam
        ≤ 2 * (completeBridgeGraph 2 1).eccent p := ediam_le_two_mul_eccent p
      _ ≤ 2 * 1 := by gcongr
      _ = 2 := mul_one 2
  · have hdist : (completeBridgeGraph 2 1).edist u q = 2 := by
      rw [edist_eq_two_iff]
      refine ⟨by simp, ?_, p, ?_⟩
      · intro hadj
        have h := (completeBridgeGraph_adj_inl_inr 2 1 _ _).mp hadj
        dsimp [u] at h
        omega
      · rw [mem_commonNeighbors]
        exact ⟨(completeBridgeGraph_adj_inl_inl 2 1 _ _).mpr (by decide),
          (completeBridgeGraph_adj_inr_inl 2 1 _ _).mpr ⟨rfl, rfl⟩⟩
    rw [← hdist]
    exact edist_le_ediam

/-- The complete bridge graph $B_{2,1}$ has natural-number diameter `2`. -/
theorem diam_completeBridgeGraph_two_one : (completeBridgeGraph 2 1).diam = 2 := by
  rw [diam, ediam_completeBridgeGraph_two_one]
  rfl

/-- Every complete bridge graph $B_{m,n}$ with $m \ge n \ge 2$ has extended diameter `3`. -/
theorem ediam_completeBridgeGraph_of_two_le {m n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    (completeBridgeGraph m n).ediam = 3 := by
  have hm : 2 ≤ m := le_trans hn hnm
  let p : Fin m ⊕ Fin n := .inl ⟨0, by omega⟩
  let q : Fin m ⊕ Fin n := .inr ⟨0, by omega⟩
  have hpq : (completeBridgeGraph m n).edist p q ≤ 1 := by
    have hadj : (completeBridgeGraph m n).Adj p q :=
      (completeBridgeGraph_adj_inl_inr m n _ _).mpr ⟨rfl, rfl⟩
    exact (edist_eq_one_iff_adj.mpr hadj).le
  have hqp : (completeBridgeGraph m n).edist q p ≤ 1 := by
    rwa [edist_comm]
  have hleft : ∀ i : Fin m, (completeBridgeGraph m n).edist (.inl i) p ≤ 1 := fun i ↦ by
    rw [edist_le_one_iff_adj_or_eq]
    by_cases hi : i = ⟨0, by omega⟩
    · exact Or.inr (congrArg Sum.inl hi)
    · exact Or.inl ((completeBridgeGraph_adj_inl_inl m n i _).mpr hi)
  have hright : ∀ j : Fin n, (completeBridgeGraph m n).edist q (.inr j) ≤ 1 := fun j ↦ by
    rw [edist_le_one_iff_adj_or_eq]
    by_cases hj : j = ⟨0, by omega⟩
    · exact Or.inr (congrArg Sum.inr hj).symm
    · exact Or.inl ((completeBridgeGraph_adj_inr_inr m n _ j).mpr (Ne.symm hj))
  refine le_antisymm ?_ ?_
  · rw [ediam_le_iff]
    intro x y
    rcases x with i | i <;> rcases y with j | j
    · refine le_trans (edist_le_one_iff_adj_or_eq.mpr ?_) (by decide)
      by_cases hij : i = j
      · exact Or.inr (congrArg Sum.inl hij)
      · exact Or.inl ((completeBridgeGraph_adj_inl_inl m n i j).mpr hij)
    · calc (completeBridgeGraph m n).edist (.inl i) (.inr j)
          ≤ (completeBridgeGraph m n).edist (.inl i) p +
              (completeBridgeGraph m n).edist p (.inr j) := SimpleGraph.edist_triangle
        _ ≤ (completeBridgeGraph m n).edist (.inl i) p +
              ((completeBridgeGraph m n).edist p q +
                (completeBridgeGraph m n).edist q (.inr j)) :=
            add_le_add_right SimpleGraph.edist_triangle _
        _ ≤ 1 + (1 + 1) := add_le_add (hleft i) (add_le_add hpq (hright j))
        _ = 3 := by decide
    · rw [edist_comm]
      calc (completeBridgeGraph m n).edist (.inl j) (.inr i)
          ≤ (completeBridgeGraph m n).edist (.inl j) p +
              (completeBridgeGraph m n).edist p (.inr i) := SimpleGraph.edist_triangle
        _ ≤ (completeBridgeGraph m n).edist (.inl j) p +
              ((completeBridgeGraph m n).edist p q +
                (completeBridgeGraph m n).edist q (.inr i)) :=
            add_le_add_right SimpleGraph.edist_triangle _
        _ ≤ 1 + (1 + 1) := add_le_add (hleft j) (add_le_add hpq (hright i))
        _ = 3 := by decide
    · refine le_trans (edist_le_one_iff_adj_or_eq.mpr ?_) (by decide)
      by_cases hij : i = j
      · exact Or.inr (congrArg Sum.inr hij)
      · exact Or.inl ((completeBridgeGraph_adj_inr_inr m n i j).mpr hij)
  · let u : Fin m ⊕ Fin n := .inl ⟨1, by omega⟩
    let v : Fin m ⊕ Fin n := .inr ⟨1, by omega⟩
    have hgt : 2 < (completeBridgeGraph m n).edist u v := by
      rw [two_lt_edist_iff]
      refine ⟨by simp, ?_, ?_⟩
      · intro hadj
        have h := (completeBridgeGraph_adj_inl_inr m n _ _).mp hadj
        dsimp [u] at h
        omega
      · ext w
        simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
        intro huw hvw
        rcases w with k | k
        · have h := (completeBridgeGraph_adj_inr_inl m n _ _).mp hvw
          dsimp [v] at h
          omega
        · have h := (completeBridgeGraph_adj_inl_inr m n _ _).mp huw
          dsimp [u] at h
          omega
    have hle3 : 3 ≤ (completeBridgeGraph m n).edist u v := Order.add_one_le_of_lt hgt
    exact le_trans hle3 edist_le_ediam

/-- Every complete bridge graph $B_{m,n}$ with $m \ge n \ge 2$ has natural-number diameter `3`. -/
theorem diam_completeBridgeGraph_of_two_le {m n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    (completeBridgeGraph m n).diam = 3 := by
  rw [diam, ediam_completeBridgeGraph_of_two_le hn hnm]
  rfl

/-- Every graph in the MCPG complete-bridge class $\mathcal{C}$ has extended diameter at
most `3`. -/
theorem ediam_le_three_of_isMCPGBridge {V : Type*} {G : SimpleGraph V} (hG : IsMCPGBridge G) :
    G.ediam ≤ 3 := by
  obtain ⟨m, n, hmn, ⟨e⟩⟩ := (isMCPGBridge_iff G).mp hG
  rw [iso_ediam_eq e]
  rcases hmn with ⟨hn, hnm⟩ | ⟨rfl, rfl | rfl⟩
  · rw [ediam_completeBridgeGraph_of_two_le hn hnm]
  · rw [ediam_completeBridgeGraph_one_one]
    decide
  · rw [ediam_completeBridgeGraph_two_one]
    decide

/-- Every graph in the MCPG complete-bridge class $\mathcal{C}$ has natural-number diameter at
most `3`. -/
theorem diam_le_three_of_isMCPGBridge {V : Type*} {G : SimpleGraph V} (hG : IsMCPGBridge G) :
    G.diam ≤ 3 :=
  ENat.toNat_le_of_le_natCast (ediam_le_three_of_isMCPGBridge hG)

end BridgeDiameters

/-! ### 2. Diameter Upper Bound and Two-Colorability at Diameter Three -/

section DiameterBoundAndColoring

private lemma not_adj_of_length_eq_dist {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {i j : ℕ} (hij : i + 2 ≤ j)
    (hj : j ≤ p.length) : ¬ G.Adj (p.getVert i) (p.getVert j) := by
  intro hadj
  let q : G.Walk u v := (p.take i).append (Walk.cons hadj (p.drop j))
  have hle : G.dist u v ≤ q.length := dist_le q
  have hq : q.length = (i ⊓ p.length) + (1 + (p.length - j)) := by
    simp only [q, Walk.length_append, Walk.length_cons, Walk.take_length, Walk.drop_length]
    omega
  have hlt : q.length < p.length := by
    rw [hq, Nat.min_eq_left (by omega)]
    omega
  omega

/-- Every connected graph whose complement is triangle-free has extended diameter at most `3`. -/
theorem ediam_le_three_of_connected_compl_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hcf : Gᶜ.CliqueFree 3) : G.ediam ≤ 3 := by
  rw [ediam_le_iff]
  intro u v
  by_contra! hgt
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist u v
  have hdist_eq : (G.dist u v : ℕ∞) = G.edist u v := (hconn u v).coe_dist_eq_edist
  have h4 : 4 ≤ p.length := by
    have h3 : (3 : ℕ∞) < G.dist u v := by rwa [hdist_eq]
    have h3' : 3 < G.dist u v := ENat.natCast_lt_natCast.mp h3
    omega
  let x := p.getVert 0
  let y := p.getVert 2
  let z := p.getVert 4
  have h0m : (0 : ℕ) ∈ {k | k ≤ p.length} := Nat.zero_le _
  have h2m : (2 : ℕ) ∈ {k | k ≤ p.length} := by change 2 ≤ p.length; omega
  have h4m : (4 : ℕ) ∈ {k | k ≤ p.length} := by change 4 ≤ p.length; omega
  have hxy_ne : x ≠ y := fun h ↦ by
    have heq := hp_path.getVert_injOn h0m h2m h
    omega
  have hyz_ne : y ≠ z := fun h ↦ by
    have heq := hp_path.getVert_injOn h2m h4m h
    omega
  have hxz_ne : x ≠ z := fun h ↦ by
    have heq := hp_path.getVert_injOn h0m h4m h
    omega
  have hxy : Gᶜ.Adj x y :=
    ⟨hxy_ne, not_adj_of_length_eq_dist p hp_len (by omega) (by omega)⟩
  have hyz : Gᶜ.Adj y z :=
    ⟨hyz_ne, not_adj_of_length_eq_dist p hp_len (by omega) (by omega)⟩
  have hxz : Gᶜ.Adj x z :=
    ⟨hxz_ne, not_adj_of_length_eq_dist p hp_len (by omega) (by omega)⟩
  exact (cliqueFree_three_iff_no_triangle.mp hcf) x y z hxy hyz hxz

/-- Every minimally connected prime graph (MCPG) has extended diameter at most `3`. -/
theorem ediam_le_three_of_isMCPG {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : IsMCPG G) :
    G.ediam ≤ 3 :=
  ediam_le_three_of_connected_compl_cliqueFree_three hG.connected
    ((isSolvablePrimeGraph_iff G).mp hG.isSolvablePrimeGraph).1

/-- Every minimally connected prime graph (MCPG) has natural-number diameter at most `3`. -/
theorem diam_le_three_of_isMCPG {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : IsMCPG G) :
    G.diam ≤ 3 :=
  ENat.toNat_le_of_le_natCast (ediam_le_three_of_isMCPG hG)

/-- If `G` is a finite graph whose complement is triangle-free and `G.ediam = 3`, then `Gᶜ` is
`2`-colorable. -/
theorem colorable_two_compl_of_ediam_eq_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcf : Gᶜ.CliqueFree 3) (hdiam : G.ediam = 3) : Gᶜ.Colorable 2 := by
  classical
  have hnt : Nontrivial V := nontrivial_of_ediam_ne_zero (by rw [hdiam]; decide)
  have hne : Nonempty V := inferInstance
  obtain ⟨a, b, hab⟩ := G.exists_edist_eq_ediam_of_finite
  rw [hdiam] at hab
  have h2 : 2 < G.edist a b := by rw [hab]; decide
  obtain ⟨hab_ne, hab_nadj, hcomm⟩ := two_lt_edist_iff.mp h2
  have hnoTri := cliqueFree_three_iff_no_triangle.mp hcf
  have hbc_of_not_ac : ∀ v : V, ¬ Gᶜ.Adj a v → Gᶜ.Adj b v := by
    intro v hnav
    by_cases hva : v = a
    · subst hva
      exact ⟨hab_ne.symm, fun h ↦ hab_nadj h.symm⟩
    · have havG : G.Adj a v := by
        by_contra hna
        exact hnav ⟨Ne.symm hva, hna⟩
      have hvb_ne : v ≠ b := fun h ↦ hab_nadj (h ▸ havG)
      have hbv_nadj : ¬ G.Adj b v := by
        intro hbv
        have hmem : v ∈ G.commonNeighbors a b := by
          rw [mem_commonNeighbors]
          exact ⟨havG, hbv⟩
        rw [hcomm] at hmem
        exact hmem
      exact ⟨Ne.symm hvb_ne, hbv_nadj⟩
  refine ⟨Coloring.mk (fun v ↦ if Gᶜ.Adj a v then (1 : Fin 2) else 0) ?_⟩
  intro u v huv
  by_cases hau : Gᶜ.Adj a u <;> by_cases hav : Gᶜ.Adj a v
  · exact (hnoTri a u v hau huv hav).elim
  · simp [hau, hav]
  · simp [hau, hav]
  · exact (hnoTri b u v (hbc_of_not_ac u hau) huv (hbc_of_not_ac v hav)).elim

/-- Every minimal prime graph (MPG) has extended diameter `2`. -/
theorem ediam_eq_two_of_isMPG {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : IsMPG G) :
    G.ediam = 2 := by
  have hle3 : G.ediam ≤ 3 := ediam_le_three_of_isMCPG hG.isMCPG
  have hcard : 2 ≤ Fintype.card V := hG.two_le_card
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card V)
  have hnot2 : ¬ Gᶜ.Colorable 2 := not_colorable_two_compl_of_isMPG hG
  have hne0 : G.ediam ≠ 0 := ediam_ne_zero
  have hne1 : G.ediam ≠ 1 := by
    intro h1
    have htop : G = ⊤ := ediam_eq_one.mp h1
    apply hnot2
    refine ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩
    intro u v huv
    rw [htop] at huv
    exact (huv.2 (top_adj u v |>.mpr huv.1)).elim
  have hne3 : G.ediam ≠ 3 := fun h3 ↦
    hnot2 (colorable_two_compl_of_ediam_eq_three
      ((isSolvablePrimeGraph_iff G).mp hG.isSolvablePrimeGraph).1 h3)
  have hne_top : G.ediam ≠ ⊤ := ne_top_of_le_ne_top (by decide) hle3
  have hd : G.diam ≤ 3 := ENat.toNat_le_of_le_natCast hle3
  have hcast : (G.diam : ℕ∞) = G.ediam := ENat.natCast_toNat hne_top
  have hd_eq : G.diam = 2 := by
    have hd0 : G.diam ≠ 0 := fun h ↦ hne0 (by rw [← hcast, h]; rfl)
    have hd1 : G.diam ≠ 1 := fun h ↦ hne1 (by rw [← hcast, h]; rfl)
    have hd3 : G.diam ≠ 3 := fun h ↦ hne3 (by rw [← hcast, h]; rfl)
    omega
  rw [← hcast, hd_eq]
  rfl

/-- Every minimal prime graph (MPG) has natural-number diameter `2`. -/
theorem diam_eq_two_of_isMPG {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : IsMPG G) :
    G.diam = 2 := by
  rw [diam, ediam_eq_two_of_isMPG hG]
  rfl

/-- Deleting an edge cannot decrease the extended diameter of a graph. -/
theorem ediam_le_ediam_deleteEdges {V : Type*} (G : SimpleGraph V) (u v : V) :
    G.ediam ≤ (G.deleteEdges {s(u, v)}).ediam :=
  SimpleGraph.ediam_anti (deleteEdges_le _)

end DiameterBoundAndColoring

/-! ### 3. Diameter Three Characterization and Solvable Prime Graph Classification -/

section Classification

/-- If a finite graph `G` has extended diameter `3`, then every MCPG spanning subgraph of `G`
belongs to the complete-bridge class $\mathcal{C}$. -/
theorem forall_isMCPG_le_isMCPGBridge_of_ediam_eq_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hdiam : G.ediam = 3) :
    ∀ H : SimpleGraph V, H ≤ G → IsMCPG H → IsMCPGBridge H := by
  intro H hHG hH
  by_contra hnotC
  have hMPG : IsMPG H := by
    by_contra hnotMPG
    exact hnotC (isMCPGBridge_of_isMCPG_not_isMPG hH hnotMPG)
  have hHdiam : H.ediam = 2 := ediam_eq_two_of_isMPG hMPG
  have hle : G.ediam ≤ H.ediam := ediam_anti hHG
  rw [hdiam, hHdiam] at hle
  exact absurd hle (by decide)

/-- A graph `G` admits a *diameter-`3` clique bipartition* if its vertices split into two disjoint
cliques `A` and `B`, each containing a vertex having no `G`-neighbors in the opposite clique. -/
def HasDiameterThreeCliqueBipartition {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (A B : Set V), A ∪ B = Set.univ ∧ Disjoint A B ∧ G.IsClique A ∧ G.IsClique B ∧
    (∃ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧ (∃ b ∈ B, ∀ a ∈ A, ¬ G.Adj a b)

/-- Definitional expansion of `HasDiameterThreeCliqueBipartition`. -/
theorem hasDiameterThreeCliqueBipartition_def {V : Type*} (G : SimpleGraph V) :
    HasDiameterThreeCliqueBipartition G =
      (∃ (A B : Set V), A ∪ B = Set.univ ∧ Disjoint A B ∧ G.IsClique A ∧ G.IsClique B ∧
        (∃ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧ (∃ b ∈ B, ∀ a ∈ A, ¬ G.Adj a b)) := by
  rfl

/-- Characterization of `HasDiameterThreeCliqueBipartition`. -/
@[simp]
theorem hasDiameterThreeCliqueBipartition_iff {V : Type*} (G : SimpleGraph V) :
    HasDiameterThreeCliqueBipartition G ↔
      ∃ (A B : Set V), A ∪ B = Set.univ ∧ Disjoint A B ∧ G.IsClique A ∧ G.IsClique B ∧
        (∃ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧ (∃ b ∈ B, ∀ a ∈ A, ¬ G.Adj a b) := by
  rfl

private lemma hasDiameterThreeCliqueBipartition_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (hG : HasDiameterThreeCliqueBipartition G) :
    HasDiameterThreeCliqueBipartition H := by
  rcases hG with ⟨A, B, huniv, hdisj, hA, hB, ⟨a, ha, ha_no⟩, ⟨b, hb, hb_no⟩⟩
  refine ⟨e '' A, e '' B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Set.image_union, huniv, Set.image_univ_of_surjective e.surjective]
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    exact Set.disjoint_left.mp hdisj hx (e.injective heq ▸ hy)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact e.map_adj_iff.mpr (hA hx hy (fun h ↦ hne (congrArg e h)))
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact e.map_adj_iff.mpr (hB hx hy (fun h ↦ hne (congrArg e h)))
  · refine ⟨e a, ⟨a, ha, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hadj
    exact ha_no y hy (e.map_adj_iff.mp hadj)
  · refine ⟨e b, ⟨b, hb, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ hadj
    exact hb_no x hx (e.map_adj_iff.mp hadj)

/-- Graph isomorphisms preserve `HasDiameterThreeCliqueBipartition`. -/
theorem iso_hasDiameterThreeCliqueBipartition_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    HasDiameterThreeCliqueBipartition G ↔ HasDiameterThreeCliqueBipartition H :=
  ⟨hasDiameterThreeCliqueBipartition_of_iso e, hasDiameterThreeCliqueBipartition_of_iso e.symm⟩

/-- A connected solvable prime graph has extended diameter `3` if and only if it admits a
diameter-`3` clique bipartition. -/
theorem ediam_eq_three_iff_of_connected_prime {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hp : IsSolvablePrimeGraph G) :
    G.ediam = 3 ↔ HasDiameterThreeCliqueBipartition G := by
  constructor
  · intro hdiam
    have hcf : Gᶜ.CliqueFree 3 := ((isSolvablePrimeGraph_iff G).mp hp).1
    obtain ⟨c⟩ := colorable_two_compl_of_ediam_eq_three hcf hdiam
    have : Nonempty V := hconn.nonempty
    obtain ⟨a₀, b₀, hab⟩ := G.exists_edist_eq_ediam_of_finite
    rw [hdiam] at hab
    have h2 : 2 < G.edist a₀ b₀ := by rw [hab]; decide
    obtain ⟨hab_ne, hab_nadj, hcomm⟩ := two_lt_edist_iff.mp h2
    let c' : Gᶜ.Coloring (Fin 2) :=
      if h0 : c a₀ = 0 then c
      else Coloring.mk (fun v ↦ if c v = 0 then 1 else 0) fun {x y} hxy ↦ by
        have hne := c.valid hxy
        have hx := (c x).isLt
        have hy := (c y).isLt
        split_ifs <;> omega
    have ha0 : c' a₀ = 0 := by
      dsimp [c']
      split_ifs with h0
      · exact h0
      · change (if c a₀ = 0 then (1 : Fin 2) else 0) = 0
        simp [h0]
    have hb0 : c' b₀ = 1 := by
      have hne : c' a₀ ≠ c' b₀ := c'.valid ⟨hab_ne, hab_nadj⟩
      have hb_lt := (c' b₀).isLt
      omega
    let A : Set V := {v | c' v = 0}
    let B : Set V := {v | c' v = 1}
    refine ⟨A, B, ?_, ?_, ?_, ?_, ⟨a₀, ha0, ?_⟩, ⟨b₀, hb0, ?_⟩⟩
    · ext v
      simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hv := (c' v).isLt
      omega
    · rw [Set.disjoint_left]
      intro v hvA hvB
      change c' v = 0 at hvA
      change c' v = 1 at hvB
      omega
    · intro x hx y hy hxy
      change c' x = 0 at hx
      change c' y = 0 at hy
      by_contra hnadj
      exact c'.valid ⟨hxy, hnadj⟩ (hx.trans hy.symm)
    · intro x hx y hy hxy
      change c' x = 1 at hx
      change c' y = 1 at hy
      by_contra hnadj
      exact c'.valid ⟨hxy, hnadj⟩ (hx.trans hy.symm)
    · intro b hb hadj
      change c' b = 1 at hb
      by_cases hbb0 : b = b₀
      · exact hab_nadj (hbb0 ▸ hadj)
      · have hbb0_adj : G.Adj b b₀ := by
          by_contra hnadj
          exact c'.valid ⟨hbb0, hnadj⟩ (hb.trans hb0.symm)
        have hmem : b ∈ G.commonNeighbors a₀ b₀ := by
          rw [mem_commonNeighbors]
          exact ⟨hadj, hbb0_adj.symm⟩
        rw [hcomm] at hmem
        exact hmem
    · intro a ha hadj
      change c' a = 0 at ha
      by_cases haa0 : a = a₀
      · exact hab_nadj (haa0 ▸ hadj)
      · have haa0_adj : G.Adj a₀ a := by
          by_contra hnadj
          exact c'.valid ⟨Ne.symm haa0, hnadj⟩ (ha0.trans ha.symm)
        have hmem : a ∈ G.commonNeighbors a₀ b₀ := by
          rw [mem_commonNeighbors]
          exact ⟨haa0_adj, hadj.symm⟩
        rw [hcomm] at hmem
        exact hmem
  · rintro ⟨A, B, huniv, hdisj, _, _, ⟨a₀, ha₀, ha₀_no⟩, ⟨b₀, hb₀, hb₀_no⟩⟩
    have hle3 : G.ediam ≤ 3 :=
      ediam_le_three_of_connected_compl_cliqueFree_three hconn
        ((isSolvablePrimeGraph_iff G).mp hp).1
    have hne_ab : a₀ ≠ b₀ := fun h ↦ Set.disjoint_left.mp hdisj ha₀ (h ▸ hb₀)
    have hnadj_ab : ¬ G.Adj a₀ b₀ := ha₀_no b₀ hb₀
    have hcomm : G.commonNeighbors a₀ b₀ = ∅ := by
      ext w
      simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
      intro haw hbw
      have hw : w ∈ A ∪ B := huniv.symm ▸ Set.mem_univ w
      rcases hw with hwA | hwB
      · exact hb₀_no w hwA hbw.symm
      · exact ha₀_no w hwB haw
    have hgt : 2 < G.edist a₀ b₀ := two_lt_edist_iff.mpr ⟨hne_ab, hnadj_ab, hcomm⟩
    have hge3 : 3 ≤ G.ediam := le_trans (Order.add_one_le_of_lt hgt) edist_le_ediam
    exact le_antisymm hle3 hge3

/-- Classification of finite solvable prime graphs on at least two vertices by connectivity and
diameter. -/
theorem diameter_classification {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (hp : IsSolvablePrimeGraph G) :
    (¬ G.Connected ↔ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      Nonempty (Gᶜ ≃g completeBipartiteGraph (Fin a) (Fin b))) ∧
    (G.ediam = 1 ↔ G = ⊤) ∧
    (G.ediam = 3 ↔ G.Connected ∧ HasDiameterThreeCliqueBipartition G) ∧
    (G.Connected ∧ G ≠ ⊤ ∧ G.ediam ≠ 3 → G.ediam = 2) := by
  have hcf : Gᶜ.CliqueFree 3 := ((isSolvablePrimeGraph_iff G).mp hp).1
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card V)
  have hne : Nonempty V := inferInstance
  refine ⟨not_connected_and_compl_cliqueFree_three_iff hcard hcf, ediam_eq_one, ?_, ?_⟩
  · constructor
    · intro h3
      have hconn : G.Connected :=
        G.connected_of_ediam_ne_top (by rw [h3]; decide)
      exact ⟨hconn, (ediam_eq_three_iff_of_connected_prime hconn hp).mp h3⟩
    · rintro ⟨hconn, hbip⟩
      exact (ediam_eq_three_iff_of_connected_prime hconn hp).mpr hbip
  · rintro ⟨hconn, hne_top, hne3⟩
    have hle3 : G.ediam ≤ 3 := ediam_le_three_of_connected_compl_cliqueFree_three hconn hcf
    have hne0 : G.ediam ≠ 0 := ediam_ne_zero
    have hne1 : G.ediam ≠ 1 := fun h1 ↦ hne_top (ediam_eq_one.mp h1)
    have hne_top_ed : G.ediam ≠ ⊤ := ne_top_of_le_ne_top (by decide) hle3
    have hcast : (G.diam : ℕ∞) = G.ediam := ENat.natCast_toNat hne_top_ed
    have hd : G.diam ≤ 3 := ENat.toNat_le_of_le_natCast hle3
    have hd_eq : G.diam = 2 := by
      have hd0 : G.diam ≠ 0 := fun h ↦ hne0 (by rw [← hcast, h]; rfl)
      have hd1 : G.diam ≠ 1 := fun h ↦ hne1 (by rw [← hcast, h]; rfl)
      have hd3 : G.diam ≠ 3 := fun h ↦ hne3 (by rw [← hcast, h]; rfl)
      omega
    rw [← hcast, hd_eq]
    rfl

end Classification

end Papers.arxiv_2011_10403
