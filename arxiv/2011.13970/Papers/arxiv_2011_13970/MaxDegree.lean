module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Alex Alochukwu, "Wiener
   index in graphs with given minimum degree and maximum degree", arXiv:2011.13970,
   https://arxiv.org/abs/2011.13970, DOI: https://doi.org/10.46298/dmtcs.6956. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.WeightedDistance
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum-Degree Bounds on Mean Distance and Wiener Index

This module formalizes under standard Lean axioms the introductory path extremality result,
the weighted mean-distance path bound, and the upper bound on the mean distance and Wiener index
of finite connected graphs in terms of order $n$, minimum degree $\delta \ge 3$, and maximum
degree $\Delta$. The sharpness family $G_{n, \Delta, \delta}$ and lower bound are formalized in
`Papers.arxiv_2011_13970.MaxDegreeSharpness`.

## Main declarations

* **Path extremality and weighted mean-distance bounds**:
  `Papers.arxiv_2011_13970.prop1_meanDist_le`,
  `Papers.arxiv_2011_13970.prop1_meanDist_eq_iff`,
  `Papers.arxiv_2011_13970.lemma1_weightedMeanDist_le`,
  `Papers.arxiv_2011_13970.lemma1_weightedMeanDist_eq_iff`.
* **Maximum-degree upper bounds**:
  `Papers.arxiv_2011_13970.theo1_maxDegree_meanDist_le`,
  `Papers.arxiv_2011_13970.theo1_maxDegree_wienerIndex_le`.

## Source correspondence

Corresponds to Sections 1, 3, and 4 (upper bound) of `7375_Final_updated.tex`:
* **Section 1** (path maximality of mean distance): `prop1_meanDist_le`, `prop1_meanDist_eq_iff`.
* **Section 3** (weighted mean-distance bound and equality): `lemma1_weightedMeanDist_le`,
  `lemma1_weightedMeanDist_eq_iff`.
* **Section 4** (upper bound for general connected graphs): `theo1_maxDegree_meanDist_le`,
  `theo1_maxDegree_wienerIndex_le`.

## Formalization Notes

* In Section 3 (`lemma1_weightedMeanDist_eq_iff`), the source statement characterizes equality as
  "if and only if $G$ is a path and $c(v) = k$ for every $v \in V$", omitting the necessary
  total-weight equality $\sum_{v \in V} c(v) = N$ and non-degeneracy $1 < \sum_{v \in V} c(v)$.
  Both are included in `lemma1_weightedMeanDist_eq_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2011_13970

/-! ### 1. Path Extremality and Weighted Mean-Distance Bounds -/

section IntroAndWeighted

/-- Upper bound on the mean distance of a finite connected simple graph in terms of order `|V|`:
`G.meanDist ≤ (|V| + 1) / 3`. -/
theorem prop1_meanDist_le {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    G.meanDist ≤ (Fintype.card V + 1 : ℝ) / 3 :=
  hG.meanDist_le_card_add_one_div_three

/-- Equality characterization for the mean-distance upper bound on finite connected graphs with
`|V| ≥ 2`: `G.meanDist = (|V| + 1) / 3` holds if and only if `G` is isomorphic to
`SimpleGraph.pathGraph |V|`. -/
theorem prop1_meanDist_eq_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.meanDist = (Fintype.card V + 1 : ℝ) / 3 ↔
      Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)) :=
  hG.meanDist_eq_card_add_one_div_three_iff hcard

/-- Weighted mean-distance upper bound for a finite connected graph with vertex weights `c v ≥ k`
and total weight `∑ v, c v ≤ N`, where `k, N` are positive integers with `k ∣ N`. -/
theorem lemma1_weightedMeanDist_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {k N : ℕ} (hk : 0 < k) (hN : 0 < N) (hdvd : k ∣ N)
    {c : V → ℝ} (hc_ge : ∀ v : V, (k : ℝ) ≤ c v) (hsum_le : ∑ v : V, c v ≤ (N : ℝ)) :
    G.weightedMeanDist c ≤
      ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1) * (((N : ℝ) + (k : ℝ)) / (3 * (k : ℝ))) :=
  hG.weightedMeanDist_le hk hN hdvd hc_ge hsum_le

/-- Repaired equality characterization for the weighted mean-distance upper bound: assuming
`1 < ∑ v, c v`, equality holds if and only if `G ≃g SimpleGraph.pathGraph |V|`, every weight
equals `k`, and the total weight equals `N`. -/
theorem lemma1_weightedMeanDist_eq_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {k N : ℕ} (hk : 0 < k) (hN : 0 < N) (hdvd : k ∣ N)
    {c : V → ℝ} (hc_ge : ∀ v : V, (k : ℝ) ≤ c v) (hsum_le : ∑ v : V, c v ≤ (N : ℝ))
    (hsum_gt : 1 < ∑ v : V, c v) :
    G.weightedMeanDist c =
        ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1) * (((N : ℝ) + (k : ℝ)) / (3 * (k : ℝ))) ↔
      Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)) ∧
        (∀ v : V, c v = (k : ℝ)) ∧ ∑ v : V, c v = (N : ℝ) :=
  hG.weightedMeanDist_eq_iff hk hN hdvd hc_ge hsum_le hsum_gt

end IntroAndWeighted

/-! ### 2. Maximum-Degree Upper Bound via 2-Packing and Spanning Tree -/

section UpperBound

private noncomputable def distPower {V : Type*} (G : SimpleGraph V) (r : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v ≤ r
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [SimpleGraph.edist_comm]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

private lemma distPower_mono {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (r : ℕ) :
    distPower G₁ r ≤ distPower G₂ r :=
  fun _ _ ⟨hne, h⟩ ↦ ⟨hne, (SimpleGraph.edist_anti hle).trans h⟩

private def starGraphAt {V : Type*} (G : SimpleGraph V) (v₀ : V) : SimpleGraph V where
  Adj u v := (u = v₀ ∧ G.Adj v₀ v) ∨ (v = v₀ ∧ G.Adj v₀ u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hadj⟩ | ⟨rfl, hadj⟩ <;> exact hadj.ne rfl⟩

private lemma starGraphAt_le {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    starGraphAt G v₀ ≤ G :=
  fun _ _ h ↦ h.elim (fun ⟨rfl, hadj⟩ ↦ hadj) (fun ⟨rfl, hadj⟩ ↦ hadj.symm)

private lemma isAcyclic_starGraphAt {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    (starGraphAt G v₀).IsAcyclic := by
  intro v c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have h01 := c.adj_getVert_succ (i := 0) (by omega)
  have h12 := c.adj_getVert_succ (i := 1) (by omega)
  have h23 := c.adj_getVert_succ (i := 2) (by omega)
  have hmem : ∀ u w, (starGraphAt G v₀).Adj u w → u = v₀ ∨ w = v₀ := fun _ _ h ↦ by
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
  rcases hmem _ _ h01 with h0 | h1
  · have h2 : c.getVert 2 = v₀ := (hmem _ _ h12).resolve_left fun h ↦ h01.ne (h0.trans h.symm)
    rcases eq_or_lt_of_le hlen with hlen3 | hlen4
    · have h3ne : c.getVert 3 ≠ v₀ := fun h3 ↦ h23.ne (h2.trans h3.symm)
      have h3eq : c.getVert 3 = c.getVert 0 := by
        rw [hlen3, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      exact h3ne (h3eq.trans h0)
    · have hinj := hc.getVert_injOn (by simp; omega : 2 ∈ {i | 1 ≤ i ∧ i ≤ c.length})
        (by simp; omega : c.length ∈ {i | 1 ≤ i ∧ i ≤ c.length})
        (by rw [h2, SimpleGraph.Walk.getVert_length, ← SimpleGraph.Walk.getVert_zero c]
            exact h0.symm)
      omega
  · have h3 : c.getVert 3 = v₀ := (hmem _ _ h23).resolve_left fun h ↦ h12.ne (h1.trans h.symm)
    have hinj := hc.getVert_injOn (by simp; omega : 1 ∈ {i | 1 ≤ i ∧ i ≤ c.length})
      (by simp; omega : 3 ∈ {i | 1 ≤ i ∧ i ≤ c.length}) (h1.trans h3.symm)
    omega

private lemma walk_stay_in_left_of_disjoint_support {V : Type*} {G₁ G₂ : SimpleGraph V}
    {S₁ S₂ : Set V} (hdisj : Disjoint S₁ S₂)
    (h₁ : ∀ u v, G₁.Adj u v → u ∈ S₁ ∧ v ∈ S₁)
    (h₂ : ∀ u v, G₂.Adj u v → u ∈ S₂ ∧ v ∈ S₂)
    {u v : V} (p : (G₁ ⊔ G₂).Walk u v) (hu : u ∈ S₁) :
    (∀ e ∈ p.edges, e ∈ G₁.edgeSet) ∧ v ∈ S₁ := by
  induction p with
  | nil => exact ⟨by simp, hu⟩
  | @cons x y z hxy q ih =>
    have hxy₁ : G₁.Adj x y :=
      hxy.elim id fun h2 ↦ False.elim (Set.disjoint_left.mp hdisj hu (h₂ x y h2).1)
    obtain ⟨hq, hz⟩ := ih (h₁ x y hxy₁).2
    refine ⟨fun e he ↦ ?_, hz⟩
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    exact he.elim (fun h ↦ h ▸ hxy₁) (hq e)

private lemma isAcyclic_sup_of_disjoint_support {V : Type*} {G₁ G₂ : SimpleGraph V}
    {S₁ S₂ : Set V} (hdisj : Disjoint S₁ S₂)
    (h₁ : ∀ u v, G₁.Adj u v → u ∈ S₁ ∧ v ∈ S₁)
    (h₂ : ∀ u v, G₂.Adj u v → u ∈ S₂ ∧ v ∈ S₂)
    (ha₁ : G₁.IsAcyclic) (ha₂ : G₂.IsAcyclic) : (G₁ ⊔ G₂).IsAcyclic := by
  intro v c hc
  rcases c.adj_snd hc.not_nil with h1 | h2
  · obtain ⟨hedges, -⟩ := walk_stay_in_left_of_disjoint_support hdisj h₁ h₂ c (h₁ _ _ h1).1
    exact ha₁ (c.transfer G₁ hedges) (hc.transfer hedges)
  · have hedges_sup : ∀ e ∈ c.edges, e ∈ (G₂ ⊔ G₁).edgeSet := fun e he ↦ by
      have h := c.edges_subset_edgeSet he
      rw [SimpleGraph.edgeSet_sup, Set.mem_union] at h ⊢; exact h.symm
    let c' := c.transfer (G₂ ⊔ G₁) hedges_sup
    obtain ⟨hedges, -⟩ := walk_stay_in_left_of_disjoint_support hdisj.symm h₂ h₁ c' (h₂ _ _ h2).1
    exact ha₂ (c'.transfer G₂ hedges) ((hc.transfer hedges_sup).transfer hedges)

private def closedNbhFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) : Finset V :=
  insert a (G.neighborFinset a)

private def starUnion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  A.biUnion (closedNbhFinset G)

private structure IsValidPacking {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) (A : Finset V) (T₂ : SimpleGraph V) :
    Prop where
  mem_v1 : v₁ ∈ A
  packing : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 3 ≤ G.dist a b
  le_G : T₂ ≤ G
  acyclic : T₂.IsAcyclic
  stars : ∀ a ∈ A, ∀ w : V, G.Adj a w → T₂.Adj a w
  supp : ∀ u v : V, T₂.Adj u v → u ∈ starUnion G A ∧ v ∈ starUnion G A
  conn_union : (T₂.induce (starUnion G A : Set V)).Connected
  conn_power : ((distPower T₂ 3).induce (A : Set V)).Connected

private lemma isValidPacking_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (v₁ : V) :
    IsValidPacking G v₁ {v₁} (starGraphAt G v₁) where
  mem_v1 := Finset.mem_singleton_self v₁
  packing _ ha _ hb hne := by
    rw [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hne
  le_G := starGraphAt_le G v₁
  acyclic := isAcyclic_starGraphAt G v₁
  stars _ ha _ haw := by rw [Finset.mem_singleton] at ha; subst ha; exact Or.inl ⟨rfl, haw⟩
  supp _ _ huv := by
    have hmem : ∀ x, (x = v₁ ∨ G.Adj v₁ x) → x ∈ starUnion G {v₁} := fun x hx ↦ by
      simpa [starUnion, closedNbhFinset] using hx
    rcases huv with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact ⟨hmem _ (Or.inl rfl), hmem _ (Or.inr h)⟩
    · exact ⟨hmem _ (Or.inr h), hmem _ (Or.inl rfl)⟩
  conn_union := by
    refine SimpleGraph.connected_iff _ |>.mpr ⟨fun x y ↦ ?_,
      ⟨⟨v₁, by simp [starUnion, closedNbhFinset]⟩⟩⟩
    have hto : ∀ z : (starUnion G {v₁} : Set V),
        ((starGraphAt G v₁).induce (starUnion G {v₁} : Set V)).Reachable z
          ⟨v₁, by simp [starUnion, closedNbhFinset]⟩ := fun z ↦ by
      have hz := z.2
      simp only [Finset.mem_coe, starUnion, Finset.singleton_biUnion, closedNbhFinset,
        Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hz
      rcases hz with hzv | hadj
      · obtain rfl : z = ⟨v₁, by simp [starUnion, closedNbhFinset]⟩ := Subtype.ext hzv
        exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, hadj⟩)
    exact (hto x).trans (hto y).symm
  conn_power := by
    refine SimpleGraph.connected_iff _ |>.mpr ⟨fun x y ↦ ?_, ⟨⟨v₁, by simp⟩⟩⟩
    obtain rfl : x = y := Subtype.ext (by
      have hx := x.2; have hy := y.2
      simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy; exact hx.trans hy.symm)
    exact SimpleGraph.Reachable.refl _

private lemma dist_take_of_length_eq_dist {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i := by
  have hsub := SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
  rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hi] at hsub; exact hsub.symm

private lemma dist_drop_of_length_eq_dist {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v) (i : ℕ) :
    G.dist (p.getVert i) v = p.length - i := by
  have hsub := SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_drop i)
  rw [SimpleGraph.Walk.drop_length] at hsub; exact hsub.symm

private lemma isValidPacking_insert_step {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {v₁ : V}
    {A : Finset V} {T₂ : SimpleGraph V} (hpack : IsValidPacking G v₁ A T₂)
    {u₀ : V} (hu₀ : ∀ b ∈ A, 3 ≤ G.dist u₀ b) :
    ∃ x ∉ A, ∃ T₂', IsValidPacking G v₁ (insert x A) T₂' := by
  obtain ⟨b₀, hb₀, hb₀_min⟩ := A.exists_min_image (fun b ↦ G.dist b u₀) ⟨v₁, hpack.mem_v1⟩
  have hdist_b₀ : 3 ≤ G.dist b₀ u₀ := by rw [G.dist_comm]; exact hu₀ b₀ hb₀
  obtain ⟨p, -, hp_len⟩ := hG.exists_path_of_dist b₀ u₀
  have hp3 : 3 ≤ p.length := by omega
  let w₁ : V := p.getVert 1; let w₂ : V := p.getVert 2; let x : V := p.getVert 3
  have hw₁_adj : G.Adj b₀ w₁ := by simpa [w₁] using p.adj_getVert_succ (i := 0) (by omega)
  have hw₁₂_adj : G.Adj w₁ w₂ := p.adj_getVert_succ (i := 1) (by omega)
  have hw₂x_adj : G.Adj w₂ x := p.adj_getVert_succ (i := 2) (by omega)
  have hdist_xu₀ : G.dist x u₀ = G.dist b₀ u₀ - 3 := by
    simpa [x, hp_len] using dist_drop_of_length_eq_dist p hp_len 3
  have hdist_bx : ∀ b ∈ A, 3 ≤ G.dist b x := fun b hb ↦ by
    have := hG.dist_triangle (u := b) (v := x) (w := u₀); have := hb₀_min b hb; omega
  have hx_not_mem : x ∉ A := fun hxA ↦ by
    have h3 := hdist_bx x hxA; rw [SimpleGraph.dist_self] at h3; omega
  have hdisj_star : Disjoint (starUnion G A : Set V) (closedNbhFinset G x : Set V) := by
    rw [Set.disjoint_iff_forall_ne]
    rintro y hy _ hz rfl
    simp only [Finset.mem_coe, starUnion, Finset.mem_biUnion, closedNbhFinset, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset] at hy hz
    have hyx1 : G.dist y x ≤ 1 := hz.elim (fun h ↦ by simp [h])
      fun h ↦ (SimpleGraph.dist_le h.symm.toWalk).trans (by simp)
    rcases hy with ⟨b, hb, rfl | hby⟩
    · have := hdist_bx y hb; omega
    · have := SimpleGraph.dist_eq_one_iff_adj.mpr hby
      have := hG.dist_triangle (u := b) (v := y) (w := x); have := hdist_bx b hb; omega
  let Tx := starGraphAt G x; let T₁₂ := T₂ ⊔ Tx
  have hsupp_Tx : ∀ u v, Tx.Adj u v →
      u ∈ (closedNbhFinset G x : Set V) ∧ v ∈ (closedNbhFinset G x : Set V) := fun u v huv ↦ by
    have hmem : ∀ z, (z = x ∨ G.Adj x z) → z ∈ (closedNbhFinset G x : Set V) := fun z hz ↦ by
      simpa [closedNbhFinset, SimpleGraph.mem_neighborFinset] using hz
    rcases huv with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact ⟨hmem _ (Or.inl rfl), hmem _ (Or.inr h)⟩
    · exact ⟨hmem _ (Or.inr h), hmem _ (Or.inl rfl)⟩
  have hacyc_12 := isAcyclic_sup_of_disjoint_support hdisj_star hpack.supp hsupp_Tx hpack.acyclic
    (isAcyclic_starGraphAt G x)
  have hw₁_mem : w₁ ∈ (starUnion G A : Set V) :=
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨b₀, hb₀, by simp [closedNbhFinset, hw₁_adj]⟩)
  have hw₂_mem : w₂ ∈ (closedNbhFinset G x : Set V) := by simp [closedNbhFinset, hw₂x_adj.symm]
  have hnreach : ¬ T₁₂.Reachable w₁ w₂ := fun ⟨q⟩ ↦
    Set.disjoint_left.mp hdisj_star
      (walk_stay_in_left_of_disjoint_support hdisj_star hpack.supp hsupp_Tx q hw₁_mem).2 hw₂_mem
  let T₂' : SimpleGraph V := T₁₂ ⊔ SimpleGraph.edge w₁ w₂
  have hle_T₂ : T₂ ≤ T₂' := le_sup_left.trans le_sup_left
  have hle_Tx : Tx ≤ T₂' := le_sup_right.trans le_sup_left
  have hbridge : T₂'.Adj w₁ w₂ := by
    right; rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hw₁₂_adj.ne⟩
  have hstar_ins : starUnion G (insert x A) = closedNbhFinset G x ∪ starUnion G A := by
    simp [starUnion, Finset.biUnion_insert]
  refine ⟨x, hx_not_mem, T₂',
    { mem_v1 := Finset.mem_insert_of_mem hpack.mem_v1
      packing := fun a ha b hb hab ↦ ?_
      le_G := ?_
      acyclic := hacyc_12.sup_edge_of_not_reachable hnreach
      stars := fun a ha w haw ↦ ?_
      supp := fun u v huv ↦ ?_
      conn_union := ?_
      conn_power := ?_ }⟩
  · rcases Finset.mem_insert.mp ha with rfl | haA <;>
      rcases Finset.mem_insert.mp hb with rfl | hbA
    · exact absurd rfl hab
    · rw [G.dist_comm]; exact hdist_bx b hbA
    · exact hdist_bx a haA
    · exact hpack.packing a haA b hbA hab
  · refine sup_le (sup_le hpack.le_G (starGraphAt_le G x)) fun u v huv ↦ ?_
    rw [SimpleGraph.edge_adj] at huv
    rcases huv.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hw₁₂_adj; exact hw₁₂_adj.symm]
  · rcases Finset.mem_insert.mp ha with rfl | haA
    · exact hle_Tx (Or.inl ⟨rfl, haw⟩)
    · exact hle_T₂ (hpack.stars a haA w haw)
  · have hw₁_in : w₁ ∈ starUnion G (insert x A) := hstar_ins ▸ Finset.mem_union_right _ hw₁_mem
    have hw₂_in : w₂ ∈ starUnion G (insert x A) := hstar_ins ▸ Finset.mem_union_left _ hw₂_mem
    rcases huv with (h | h) | h
    · obtain ⟨hu, hv⟩ := hpack.supp u v h
      exact ⟨hstar_ins ▸ Finset.mem_union_right _ hu, hstar_ins ▸ Finset.mem_union_right _ hv⟩
    · obtain ⟨hu, hv⟩ := hsupp_Tx u v h
      exact ⟨hstar_ins ▸ Finset.mem_union_left _ hu, hstar_ins ▸ Finset.mem_union_left _ hv⟩
    · rw [SimpleGraph.edge_adj] at h
      rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨hw₁_in, hw₂_in⟩; exact ⟨hw₂_in, hw₁_in⟩]
  · let S' : Set V := starUnion G (insert x A)
    have hw₁_s : w₁ ∈ S' := by
      dsimp [S']; rw [Finset.mem_coe, hstar_ins]; exact Finset.mem_union_right _ hw₁_mem
    have hw₂_s : w₂ ∈ S' := by
      dsimp [S']; rw [Finset.mem_coe, hstar_ins]; exact Finset.mem_union_left _ hw₂_mem
    have hx_s : x ∈ S' := by
      dsimp [S']; rw [Finset.mem_coe, hstar_ins]
      exact Finset.mem_union_left _ (by simp [closedNbhFinset])
    let w₁' : S' := ⟨w₁, hw₁_s⟩; let w₂' : S' := ⟨w₂, hw₂_s⟩; let x' : S' := ⟨x, hx_s⟩
    have hw₁₂' : (T₂'.induce S').Adj w₁' w₂' := hbridge
    have hto : ∀ z : S', (T₂'.induce S').Reachable z w₁' := fun z ↦ by
      have hz : z.1 ∈ starUnion G (insert x A) := z.2; rw [hstar_ins, Finset.mem_union] at hz
      rcases hz with hz_x | hz_A
      · have hx_w₂ : (T₂'.induce S').Reachable x' w₂' :=
          SimpleGraph.Adj.reachable (hle_Tx (Or.inl ⟨rfl, hw₂x_adj.symm⟩))
        have hz_x' : (T₂'.induce S').Reachable z x' := by
          simp only [closedNbhFinset, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hz_x
          rcases hz_x with hzx | hxz
          · obtain rfl : z = x' := Subtype.ext hzx; exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable (hle_Tx (Or.inr ⟨rfl, hxz⟩))
        exact hz_x'.trans (hx_w₂.trans hw₁₂'.reachable.symm)
      · let hf : (T₂.induce (starUnion G A : Set V)) →g (T₂'.induce S') :=
          ⟨fun a ↦ ⟨a.1, by
            dsimp [S']; rw [Finset.mem_coe, hstar_ins]; exact Finset.mem_union_right _ a.2⟩,
            fun h ↦ hle_T₂ h⟩
        exact (hpack.conn_union ⟨z.1, hz_A⟩ ⟨w₁, hw₁_mem⟩).map hf
    exact SimpleGraph.connected_iff _ |>.mpr ⟨fun a b ↦ (hto a).trans (hto b).symm, ⟨w₁'⟩⟩
  · let A' : Set V := (insert x A : Finset V)
    let b₀' : A' := ⟨b₀, Finset.mem_insert_of_mem hb₀⟩
    let x' : A' := ⟨x, Finset.mem_insert_self x A⟩
    have hed : T₂'.edist b₀ x ≤ 3 :=
      (SimpleGraph.Walk.cons (hle_T₂ (hpack.stars b₀ hb₀ w₁ hw₁_adj)) (SimpleGraph.Walk.cons hbridge
        (SimpleGraph.Walk.cons (hle_Tx (Or.inr ⟨rfl, hw₂x_adj.symm⟩))
          SimpleGraph.Walk.nil))).edist_le
    have hb₀x_ne : b₀ ≠ x := fun h ↦ hx_not_mem (h ▸ hb₀)
    have hpow : ((distPower T₂' 3).induce A').Adj b₀' x' := ⟨hb₀x_ne, hed⟩
    let hf : ((distPower T₂ 3).induce (A : Set V)) →g ((distPower T₂' 3).induce A') :=
      ⟨fun a ↦ ⟨a.1, Finset.mem_insert_of_mem a.2⟩, fun h ↦ distPower_mono hle_T₂ 3 h⟩
    have hto : ∀ a : A', ((distPower T₂' 3).induce A').Reachable a b₀' := fun a ↦ by
      have ha := a.2; simp only [A', Finset.mem_coe, Finset.mem_insert] at ha
      rcases ha with hax | haA
      · obtain rfl : a = x' := Subtype.ext hax; exact hpow.reachable.symm
      · exact (hpack.conn_power ⟨a.1, haA⟩ ⟨b₀, hb₀⟩).map hf
    exact SimpleGraph.connected_iff _ |>.mpr ⟨fun a b ↦ (hto a).trans (hto b).symm, ⟨b₀'⟩⟩

private lemma exists_maximal_packing {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (v₁ : V) :
    ∃ (A : Finset V) (T₂ : SimpleGraph V),
      IsValidPacking G v₁ A T₂ ∧ ∀ u : V, ∃ a ∈ A, G.dist u a ≤ 2 := by
  classical
  let validSets : Finset (Finset V) := Finset.univ.filter (fun A ↦ ∃ T₂, IsValidPacking G v₁ A T₂)
  obtain ⟨A, hA_mem, hA_max⟩ := validSets.exists_max_image Finset.card
    ⟨{v₁}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, starGraphAt G v₁, isValidPacking_singleton v₁⟩⟩
  obtain ⟨T₂, hpack⟩ := (Finset.mem_filter.mp hA_mem).2
  refine ⟨A, T₂, hpack, ?_⟩
  by_contra hcov; push Not at hcov; obtain ⟨u₀, hu₀⟩ := hcov
  obtain ⟨x, hx_not, T₂', hpack'⟩ :=
    isValidPacking_insert_step hG hpack fun b hb ↦ Nat.succ_le_of_lt (hu₀ b hb)
  have hcard_le := hA_max (insert x A) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, T₂', hpack'⟩)
  rw [Finset.card_insert_of_notMem hx_not] at hcard_le; omega

private lemma exists_spanningTree_of_packing {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (v₁ : V)
    {A : Finset V} {T₂ : SimpleGraph V} (hpack : IsValidPacking G v₁ A T₂)
    (hcov : ∀ u : V, ∃ a ∈ A, G.dist u a ≤ 2) :
    ∃ T : SimpleGraph V, T₂ ≤ T ∧ T ≤ G ∧ T.IsTree ∧ ∀ u : V, ∃ a ∈ A, T.dist u a ≤ 2 := by
  classical
  have hleaf : ∀ u : V, u ∉ starUnion G A → ∃ w ∈ starUnion G A, G.Adj u w := fun u hu ↦ by
    obtain ⟨a, haA, hdist⟩ := hcov u
    have hua : u ≠ a := fun h ↦ hu (Finset.mem_biUnion.mpr ⟨a, haA, by simp [closedNbhFinset, h]⟩)
    have hnadj : ¬ G.Adj u a := fun hadj ↦
      hu (Finset.mem_biUnion.mpr ⟨a, haA, by simp [closedNbhFinset, hadj.symm]⟩)
    have h1lt : 1 < G.dist u a := hG.one_lt_dist_of_ne_of_not_adj hua hnadj
    have hedist2 : G.edist u a = 2 := by
      rw [← (hG u a).coe_dist_eq_edist, show G.dist u a = 2 by omega]; rfl
    obtain ⟨w, hw⟩ := (SimpleGraph.edist_eq_two_iff.mp hedist2).2.2
    rw [SimpleGraph.mem_commonNeighbors] at hw
    exact ⟨w, Finset.mem_biUnion.mpr ⟨a, haA, by simp [closedNbhFinset, hw.2]⟩, hw.1⟩
  let φ : V → V := fun u ↦ if hu : u ∉ starUnion G A then (hleaf u hu).choose else v₁
  have hφ_mem : ∀ {u}, u ∉ starUnion G A → φ u ∈ starUnion G A := fun {u} hu ↦ by
    dsimp only [φ]; split_ifs; exact (hleaf u hu).choose_spec.1
  have hφ_adj : ∀ {u}, u ∉ starUnion G A → G.Adj u (φ u) := fun {u} hu ↦ by
    dsimp only [φ]; split_ifs; exact (hleaf u hu).choose_spec.2
  let T : SimpleGraph V :=
    { Adj := fun u v ↦
        T₂.Adj u v ∨ (u ∉ starUnion G A ∧ v = φ u) ∨ (v ∉ starUnion G A ∧ u = φ v)
      symm := ⟨fun _ _ h ↦ by rcases h with h | h | h <;> tauto⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with h | ⟨hu, heq⟩ | ⟨hu, heq⟩
        · exact h.ne rfl
        · exact hu (heq ▸ hφ_mem hu)
        · exact hu (heq ▸ hφ_mem hu)⟩ }
  have hT₂_T : T₂ ≤ T := fun _ _ h ↦ Or.inl h
  have hT_G : T ≤ G := fun _ _ h ↦ by
    rcases h with h | ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact hpack.le_G h
    · exact hφ_adj hu
    · exact (hφ_adj hv).symm
  have hv₁_star : v₁ ∈ starUnion G A :=
    Finset.mem_biUnion.mpr ⟨v₁, hpack.mem_v1, Finset.mem_insert_self _ _⟩
  have hreach_v1 : ∀ w ∈ starUnion G A, T.Reachable w v₁ := fun w hw ↦
    (hpack.conn_union ⟨w, hw⟩ ⟨v₁, hv₁_star⟩).map ⟨Subtype.val, fun h ↦ hT₂_T h⟩
  have hT_conn : T.Connected := by
    refine SimpleGraph.connected_iff _ |>.mpr ⟨fun u v ↦ ?_, ⟨v₁⟩⟩
    have hto : ∀ z : V, T.Reachable z v₁ := fun z ↦ by
      by_cases hz : z ∈ starUnion G A
      · exact hreach_v1 z hz
      · exact (SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨hz, rfl⟩))).trans
          (hreach_v1 (φ z) (hφ_mem hz))
    exact (hto u).trans (hto v).symm
  have hT_acyc : T.IsAcyclic := fun v c hc ↦ by
    by_cases hex : ∃ u ∈ c.support, u ∉ starUnion G A
    · obtain ⟨u, hu_supp, hu_not⟩ := hex
      let c' := c.rotate u hu_supp; have hc' : c'.IsCycle := hc.rotate hu_supp
      have huniq : ∀ w, T.Adj u w → w = φ u := fun w hadj ↦ by
        rcases hadj with h | ⟨_, rfl⟩ | ⟨hw_not, heq⟩
        · exact False.elim (hu_not (hpack.supp u w h).1)
        · rfl
        · exact False.elim (hu_not (heq ▸ hφ_mem hw_not))
      exact hc'.snd_ne_penultimate ((huniq _ (c'.adj_snd hc'.not_nil)).trans
        (huniq _ (c'.adj_penultimate hc'.not_nil).symm).symm)
    · push Not at hex
      have hedges : ∀ e ∈ c.edges, e ∈ T₂.edgeSet := fun e he ↦ by
        induction e using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.Walk.mk_mem_edges_iff_exists] at he
          rcases he with ⟨i, hi, heq⟩; rw [← heq, SimpleGraph.mem_edgeSet]
          rcases c.adj_getVert_succ hi with h | ⟨hx', _⟩ | ⟨hy', _⟩
          · exact h
          · exact False.elim (hx' (hex _ (c.getVert_mem_support i)))
          · exact False.elim (hy' (hex _ (c.getVert_mem_support (i + 1))))
      exact hpack.acyclic (c.transfer T₂ hedges) (hc.transfer hedges)
  refine ⟨T, hT₂_T, hT_G, ⟨hT_conn, hT_acyc⟩, fun u ↦ ?_⟩
  by_cases hu : u ∈ starUnion G A
  · simp only [starUnion, Finset.mem_biUnion, closedNbhFinset, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset] at hu
    obtain ⟨a, haA, hua | hau⟩ := hu
    · exact ⟨a, haA, by rw [hua]; simp⟩
    · exact ⟨a, haA,
        (SimpleGraph.dist_le (hT₂_T (hpack.stars a haA u hau)).symm.toWalk).trans (by simp)⟩
  · have hφ := hφ_mem hu
    simp only [starUnion, Finset.mem_biUnion, closedNbhFinset, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset] at hφ
    obtain ⟨a, haA, hφa | haφ⟩ := hφ
    · exact ⟨a, haA, (SimpleGraph.dist_le
        (show T.Adj u a from Or.inr (Or.inl ⟨hu, hφa.symm⟩)).toWalk).trans (by simp)⟩
    · have h1 : T.Adj u (φ u) := Or.inr (Or.inl ⟨hu, rfl⟩)
      have h2 : T.Adj (φ u) a := (hT₂_T (hpack.stars a haA (φ u) haφ)).symm
      exact ⟨a, haA, (SimpleGraph.dist_le (h1.toWalk.append h2.toWalk)).trans (by simp)⟩

private lemma exists_equiv_monotone_nat {α : Type*} :
    ∀ (m : ℕ) (B : Finset α), B.card = m → ∀ (g : α → ℕ),
      ∃ e : Fin m ≃ B, ∀ i j : Fin m, i ≤ j → g (e i).1 ≤ g (e j).1
  | 0, B, hm, _ => by
    have hB : B = ∅ := Finset.card_eq_zero.mp hm; subst hB
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) (∅ : Finset α), fun i ↦ Fin.elim0 i⟩
  | m + 1, B, hm, g => by
    classical
    obtain ⟨aMax, haMax, hmax⟩ := B.exists_max_image g (Finset.card_pos.mp (by omega))
    let B' := B.erase aMax
    have hm' : B'.card = m := by rw [Finset.card_erase_of_mem haMax, hm]; omega
    obtain ⟨e', he'⟩ := exists_equiv_monotone_nat m B' hm' g
    let f : Fin (m + 1) → B := fun i ↦
      if hi : i.val < m then ⟨(e' ⟨i.val, hi⟩).1, Finset.mem_of_mem_erase (e' ⟨i.val, hi⟩).2⟩
      else ⟨aMax, haMax⟩
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      dsimp only [f] at hij
      by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · simp only [hi, hj, ↓reduceDIte] at hij
        have heq_val : (e' ⟨i.val, hi⟩).1 = (e' ⟨j.val, hj⟩).1 := congrArg (Subtype.val : B → α) hij
        ext; exact congrArg (Fin.val : Fin m → ℕ) (e'.injective (Subtype.ext heq_val))
      · simp only [hi, hj, ↓reduceDIte] at hij
        have hmem : (e' ⟨i.val, hi⟩).1 ∈ B.erase aMax := (e' ⟨i.val, hi⟩).2
        have hval : (e' ⟨i.val, hi⟩).1 = aMax := congrArg (Subtype.val : B → α) hij
        rw [hval] at hmem; exact False.elim (Finset.notMem_erase aMax B hmem)
      · simp only [hi, hj, ↓reduceDIte] at hij
        have hmem : (e' ⟨j.val, hj⟩).1 ∈ B.erase aMax := (e' ⟨j.val, hj⟩).2
        have hval : aMax = (e' ⟨j.val, hj⟩).1 := congrArg (Subtype.val : B → α) hij
        rw [← hval] at hmem; exact False.elim (Finset.notMem_erase aMax B hmem)
      · ext; omega
    let e := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hm]⟩)
    refine ⟨e, fun i j hij ↦ ?_⟩
    change g (f i).1 ≤ g (f j).1; dsimp only [f]
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [hi, hj, ↓reduceDIte]; exact he' ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · simp only [hi, hj, ↓reduceDIte]; exact hmax _ (Finset.mem_of_mem_erase (e' ⟨i.val, hi⟩).2)
    · exfalso; have hle : i.val ≤ j.val := hij; omega
    · simp only [hi, hj, ↓reduceDIte]; exact le_rfl

private lemma sum_fin_rev_cast (m : ℕ) :
    ∑ i : Fin m, ((m - 1 - i.val : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ r ih =>
    have heq : ∑ i : Fin (r + 1), ((r + 1 - 1 - i.val : ℕ) : ℝ) =
        ∑ i : Fin (r + 1), (i.val : ℝ) :=
      (Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by
        simp only [Fin.revPerm_apply, Fin.val_rev]; congr 1; omega).symm
    have hrec : ∑ i : Fin r, ((i.castSucc : Fin (r + 1)).val : ℝ) =
        ∑ i : Fin r, ((r - 1 - i.val : ℕ) : ℝ) :=
      (Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by
        simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc]; congr 1
        have := i.isLt; omega).symm
    rw [heq, Fin.sum_univ_castSucc, hrec, ih]; simp only [Fin.val_last]; push_cast; ring

private lemma sum_dist_v1_le {A : Type*} [Fintype A] [DecidableEq A] {H : SimpleGraph A}
    (hH : H.Connected) (v₁ : A) {M N_r : ℝ} (hM : 1 ≤ M)
    {c : A → ℝ} (hc_ge : ∀ a : A, M ≤ c a)
    (hsum_rem : ∑ a ∈ Finset.univ.erase v₁, c a ≤ N_r - M)
    (hcard_mul : M * (Fintype.card A : ℝ) ≤ N_r) :
    ∑ a ∈ Finset.univ.erase v₁, c a * (H.dist v₁ a : ℝ) ≤ N_r * (N_r - 1) / (2 * M) := by
  have hM0 : 0 < M := by linarith
  have hk_pos : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨v₁⟩
  have hN_ge_M : M ≤ N_r := by
    have h1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hk_pos
    nlinarith
  by_cases hcard1 : Fintype.card A = 1
  · have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hB : (Finset.univ : Finset A).erase v₁ = ∅ := by ext a; simp [Subsingleton.elim a v₁]
    rw [hB, Finset.sum_empty]
    have hN1 : 0 ≤ N_r - 1 := by linarith
    have hN0 : 0 ≤ N_r := by linarith
    positivity
  · let B : Finset A := Finset.univ.erase v₁; let m : ℕ := Fintype.card A - 1
    have hm1 : 1 ≤ m := by omega
    have hBm : B.card = m := by simp [B, m]
    obtain ⟨e, he_mono⟩ := exists_equiv_monotone_nat m B hBm (fun a ↦ H.dist v₁ a)
    have hdist_le : ∀ i : Fin m, H.dist v₁ (e i).1 ≤ i.val + 1 := fun i ↦ by
      set d := H.dist v₁ (e i).1
      by_cases hd0 : d ≤ 1
      · omega
      · obtain ⟨q, -, hq_len⟩ := hH.exists_path_of_dist v₁ (e i).1
        have hd_pos : 2 ≤ d := by omega
        let gFun : Fin (d - 1) → Fin m := fun r ↦
          have hy_dist : H.dist v₁ (q.getVert (r.val + 1)) = r.val + 1 :=
            dist_take_of_length_eq_dist q hq_len (by omega)
          have hy_ne : q.getVert (r.val + 1) ≠ v₁ := fun hy ↦ by
            rw [hy, SimpleGraph.dist_self] at hy_dist; omega
          e.symm ⟨q.getVert (r.val + 1), Finset.mem_erase.mpr ⟨hy_ne, Finset.mem_univ _⟩⟩
        have hg_lt : ∀ r : Fin (d - 1), (gFun r).val < i.val := fun r ↦ by
          by_contra hij; push Not at hij
          have hmono := he_mono i (gFun r) hij
          have hy_dist : H.dist v₁ (q.getVert (r.val + 1)) = r.val + 1 :=
            dist_take_of_length_eq_dist q hq_len (by omega)
          have heq_y : (e (gFun r)).1 = q.getVert (r.val + 1) := by
            dsimp only [gFun]; rw [Equiv.apply_symm_apply]
          rw [heq_y, hy_dist] at hmono; have := r.isLt; omega
        let g : Fin (d - 1) → Fin i.val := fun r ↦ ⟨(gFun r).val, hg_lt r⟩
        have hg_inj : Function.Injective g := fun r₁ r₂ hrr ↦ by
          have hg_eq : gFun r₁ = gFun r₂ := Fin.ext (congrArg (Fin.val : Fin i.val → ℕ) hrr)
          have hy_eq : (e (gFun r₁)).1 = (e (gFun r₂)).1 := congrArg Subtype.val (congrArg e hg_eq)
          dsimp only [gFun] at hy_eq; simp only [Equiv.apply_symm_apply] at hy_eq
          have hd1 := dist_take_of_length_eq_dist q hq_len (i := r₁.val + 1) (by omega)
          have hd2' := dist_take_of_length_eq_dist q hq_len (i := r₂.val + 1) (by omega)
          rw [hy_eq, hd2'] at hd1; ext; omega
        have hcard_le := Fintype.card_le_of_injective g hg_inj
        simp only [Fintype.card_fin] at hcard_le; omega
    have hsum1 : ∑ a ∈ B, c a * (H.dist v₁ a : ℝ) ≤
        ∑ i : Fin m, c (e i).1 * ((i.val : ℝ) + 1) := by
      rw [← Finset.sum_coe_sort B (fun a ↦ c a * (H.dist v₁ a : ℝ)),
        ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (by linarith [hc_ge (e i).1])
      exact_mod_cast hdist_le i
    have hS_eq : ∑ i : Fin m, c (e i).1 = ∑ a ∈ B, c a := by
      rw [← Finset.sum_coe_sort B c]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    have hsplit : ∑ i : Fin m, c (e i).1 * ((i.val : ℝ) + 1) =
        (m : ℝ) * (∑ i : Fin m, c (e i).1) -
          ∑ i : Fin m, ((m - 1 - i.val : ℕ) : ℝ) * c (e i).1 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.val + 1 ≤ m := i.isLt
      have hsub : ((m - 1 - i.val : ℕ) : ℝ) = (m : ℝ) - ((i.val : ℝ) + 1) := by
        zify [hm1, show i.val ≤ m - 1 by omega]; ring
      rw [hsub]; ring
    have htail_ge : M * ((m : ℝ) * ((m : ℝ) - 1) / 2) ≤
        ∑ i : Fin m, ((m - 1 - i.val : ℕ) : ℝ) * c (e i).1 := by
      rw [← sum_fin_rev_cast, mul_comm, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hc_ge (e i).1) (Nat.cast_nonneg _)
    have hm_le : (m : ℝ) * (∑ i : Fin m, c (e i).1) ≤ (m : ℝ) * (N_r - M) := by
      rw [hS_eq]; exact mul_le_mul_of_nonneg_left hsum_rem (Nat.cast_nonneg m)
    have hk_eq : (Fintype.card A : ℝ) = (m : ℝ) + 1 := by
      exact_mod_cast (show Fintype.card A = m + 1 by omega)
    rw [hk_eq] at hcard_mul
    have hgap : N_r * (N_r - M) / (2 * M) -
        ((m : ℝ) * (N_r - M) - M * ((m : ℝ) * ((m : ℝ) - 1) / 2)) =
        (N_r - M * ((m : ℝ) + 1)) * (N_r - M * ((m : ℝ) + 1) + M) / (2 * M) := by
      field_simp; ring
    have ht : 0 ≤ N_r - M * ((m : ℝ) + 1) := by linarith
    have hgap_nonneg :
        0 ≤ (N_r - M * ((m : ℝ) + 1)) * (N_r - M * ((m : ℝ) + 1) + M) / (2 * M) := by positivity
    have hle_M : ∑ a ∈ B, c a * (H.dist v₁ a : ℝ) ≤ N_r * (N_r - M) / (2 * M) := by linarith
    have hN0 : 0 ≤ N_r := by linarith
    exact hle_M.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hN0)
      (by linarith))

private lemma weightedMeanDist_c'_le {A : Type*} [Fintype A] {H : SimpleGraph A}
    (hH : H.Connected) {δ_nat N_nat : ℕ} (hδ : 3 ≤ δ_nat) (hN_ge : δ_nat + 1 ≤ N_nat)
    {c' : A → ℝ} (hc'_ge : ∀ a : A, ((δ_nat : ℝ) + 1) ≤ c' a)
    (hsum_c' : ∑ a : A, c' a = (N_nat : ℝ)) :
    H.weightedMeanDist c' ≤
      ((N_nat : ℝ) + (δ_nat : ℝ) + 1) / (3 * ((δ_nat : ℝ) + 1)) := by
  let m : ℕ := δ_nat + 1; let C : ℕ := ((N_nat + δ_nat) / m) * m
  have hm_pos : 0 < m := by omega
  have hC_ge : N_nat ≤ C := by
    have hmod : (N_nat + δ_nat) % m ≤ δ_nat := Nat.lt_succ_iff.mp (Nat.mod_lt _ hm_pos)
    have hdiv : C + (N_nat + δ_nat) % m = N_nat + δ_nat := by
      dsimp only [C]; rw [mul_comm]; exact Nat.div_add_mod _ _
    omega
  have hC_le : C ≤ N_nat + δ_nat := Nat.div_mul_le_self _ _
  have hbound := hH.weightedMeanDist_le hm_pos (by omega : 0 < C) (dvd_mul_left m _)
    (fun a ↦ by simp only [m, Nat.cast_add, Nat.cast_one]; exact hc'_ge a)
    (by rw [hsum_c']; exact_mod_cast hC_ge)
  have hC_r4 : (4 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (by omega : 4 ≤ C)
  have hm_r4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
  have hC1 : 0 < (C : ℝ) - 1 := by linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hmid :
      ((C : ℝ) - (m : ℝ)) / ((C : ℝ) - 1) * (((C : ℝ) + (m : ℝ)) / (3 * (m : ℝ))) ≤
        ((C : ℝ) + 1) / (3 * (m : ℝ)) := by
    have hdiff : ((C : ℝ) + 1) / (3 * (m : ℝ)) -
        ((C : ℝ) - (m : ℝ)) / ((C : ℝ) - 1) * (((C : ℝ) + (m : ℝ)) / (3 * (m : ℝ))) =
        ((m : ℝ) ^ 2 - 1) / (3 * (m : ℝ) * ((C : ℝ) - 1)) := by field_simp; ring
    have hnum : 0 ≤ (m : ℝ) ^ 2 - 1 := by nlinarith
    have hden : 0 < 3 * (m : ℝ) * ((C : ℝ) - 1) := by positivity
    linarith [div_nonneg hnum hden.le]
  have hC_r : (C : ℝ) ≤ (N_nat : ℝ) + (δ_nat : ℝ) := by exact_mod_cast hC_le
  have hm_eq : (m : ℝ) = (δ_nat : ℝ) + 1 := by simp [m]
  refine hbound.trans (hmid.trans ?_)
  rw [hm_eq]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma sum_fiber_prod_eq {V : Type*} [Fintype V] [DecidableEq V] (uA : V → V)
    (f : V → V → ℝ) :
    let c : V → ℝ := fun v ↦ ((Finset.univ.filter (fun u ↦ uA u = v)).card : ℝ)
    ∑ u : V, ∑ v : V, c u * c v * f u v = ∑ x : V, ∑ y : V, f (uA x) (uA y) := by
  intro c
  have step1 : ∀ x : V, ∑ y : V, f (uA x) (uA y) = ∑ v : V, c v * f (uA x) v := fun x ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := uA) (fun _ _ ↦ Finset.mem_univ _) (fun y ↦ f (uA x) (uA y))]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2],
        Finset.sum_const, nsmul_eq_mul]
  have step2 : ∀ v : V, ∑ x : V, f (uA x) v = ∑ u : V, c u * f u v := fun v ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := uA) (fun _ _ ↦ Finset.mem_univ _) (fun x ↦ f (uA x) v)]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
        Finset.sum_const, nsmul_eq_mul]
  calc ∑ u : V, ∑ v : V, c u * c v * f u v
      = ∑ v : V, c v * (∑ u : V, c u * f u v) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
    _ = ∑ v : V, c v * (∑ x : V, f (uA x) v) := Finset.sum_congr rfl fun v _ ↦ by rw [step2 v]
    _ = ∑ x : V, ∑ v : V, c v * f (uA x) v := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ x : V, ∑ y : V, f (uA x) (uA y) := Finset.sum_congr rfl fun x _ ↦ (step1 x).symm

private lemma sum_dist_shift_v1 {A : Type*} [Fintype A] [DecidableEq A] {H : SimpleGraph A}
    (v₁A : A) (d : ℝ) (cA c' : A → ℝ) (hcA : ∀ a : A, cA a = c' a + if a = v₁A then d else 0) :
    ∑ a : A, ∑ b : A, cA a * cA b * (H.dist a b : ℝ) =
      (∑ a : A, ∑ b : A, c' a * c' b * (H.dist a b : ℝ)) +
        2 * d * ∑ a ∈ Finset.univ.erase v₁A, cA a * (H.dist v₁A a : ℝ) := by
  have hc'_eq : ∀ a ∈ Finset.univ.erase v₁A, c' a = cA a := fun a ha ↦ by
    have h := hcA a; simp only [(Finset.mem_erase.mp ha).1, ↓reduceIte, add_zero] at h
    exact h.symm
  have hterm : ∀ a b : A,
      cA a * cA b * (H.dist a b : ℝ) - c' a * c' b * (H.dist a b : ℝ) =
      (if a = v₁A then d * c' b * (H.dist a b : ℝ) else 0) +
      (if b = v₁A then c' a * d * (H.dist a b : ℝ) else 0) +
      (if a = v₁A ∧ b = v₁A then d * d * (H.dist a b : ℝ) else 0) := fun a b ↦ by
    rw [hcA a, hcA b]; by_cases ha : a = v₁A <;> by_cases hb : b = v₁A <;> simp [ha, hb] <;> ring
  have hs1 : ∑ a : A, ∑ b : A, (if a = v₁A then d * c' b * (H.dist a b : ℝ) else 0) =
      d * ∑ b ∈ Finset.univ.erase v₁A, cA b * (H.dist v₁A b : ℝ) := by
    rw [Finset.sum_eq_single v₁A (fun a _ ha ↦ by simp [ha]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₁A)]
    simp only [↓reduceIte, SimpleGraph.dist_self, Nat.cast_zero, mul_zero, zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb ↦ by rw [hc'_eq b hb]; ring
  have hs2 : ∑ a : A, ∑ b : A, (if b = v₁A then c' a * d * (H.dist a b : ℝ) else 0) =
      d * ∑ a ∈ Finset.univ.erase v₁A, cA a * (H.dist v₁A a : ℝ) := by
    have hinner : ∀ a : A, ∑ b : A, (if b = v₁A then c' a * d * (H.dist a b : ℝ) else 0) =
        c' a * d * (H.dist a v₁A : ℝ) := fun a ↦ by
      rw [Finset.sum_eq_single v₁A (fun b _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    simp_rw [hinner]; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₁A)]
    simp only [SimpleGraph.dist_self, Nat.cast_zero, mul_zero, zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha ↦ by rw [hc'_eq a ha, H.dist_comm]; ring
  have hs3 : ∑ a : A, ∑ b : A,
      (if a = v₁A ∧ b = v₁A then d * d * (H.dist a b : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
      split_ifs with h <;> [rw [h.1, h.2, SimpleGraph.dist_self]; rfl]; simp
  have hdiff : ∑ a : A, ∑ b : A, cA a * cA b * (H.dist a b : ℝ) -
      ∑ a : A, ∑ b : A, c' a * c' b * (H.dist a b : ℝ) =
      2 * d * ∑ a ∈ Finset.univ.erase v₁A, cA a * (H.dist v₁A a : ℝ) := by
    rw [← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib, hterm, Finset.sum_add_distrib]
    linarith [hs1, hs2, hs3]
  linarith

/-- Upper bound on the mean distance of a finite connected simple graph in terms of order `n`,
minimum degree `δ ≥ 3`, and maximum degree `Δ`:
`G.meanDist ≤ N * (N - 1) / (n * (n - 1)) * ((n + 2 * Δ) / (δ + 1)) + 4`, where `N = n - Δ + δ`.
-/
theorem theo1_maxDegree_meanDist_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hδ : 3 ≤ G.minDegree) :
    let n : ℝ := Fintype.card V
    let δ : ℝ := G.minDegree
    let Δ : ℝ := G.maxDegree
    let N : ℝ := n - Δ + δ
    G.meanDist ≤ N * (N - 1) / (n * (n - 1)) * ((n + 2 * Δ) / (δ + 1)) + 4 := by
  classical
  intro n δ Δ N
  have hne : Nonempty V := hG.nonempty
  have hΔ_lt : G.maxDegree < Fintype.card V := G.maxDegree_lt_card_verts
  have hδ_le_Δ : G.minDegree ≤ G.maxDegree := G.minDegree_le_maxDegree
  have hn_ge4 : 4 ≤ Fintype.card V := by omega
  have hn_r4 : (4 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn_ge4
  have hδ_r3 : (3 : ℝ) ≤ δ := by dsimp only [δ]; exact_mod_cast hδ
  have hδ_le_Δ_r : δ ≤ Δ := by dsimp only [δ, Δ]; exact_mod_cast hδ_le_Δ
  have hΔ_lt_n_r : Δ + 1 ≤ n := by dsimp only [Δ, n]; exact_mod_cast hΔ_lt
  have hden_n_pos : 0 < n * (n - 1) := by nlinarith
  obtain ⟨v₁, hv₁_eq⟩ := G.exists_maximal_degree_vertex
  have hv₁_deg : G.degree v₁ = G.maxDegree := hv₁_eq.symm
  obtain ⟨A, T₂, hpack, hcov⟩ := exists_maximal_packing hG v₁
  obtain ⟨T, hT₂_T, hT_G, hT_tree, hT_cov⟩ := exists_spanningTree_of_packing hG v₁ hpack hcov
  have hG_le_T : G.meanDist ≤ T.meanDist := by
    rw [← SimpleGraph.weightedMeanDist_const_one, ← SimpleGraph.weightedMeanDist_const_one]
    exact SimpleGraph.weightedMeanDist_le_of_le hT_G hT_tree.connected
      (fun _ ↦ by norm_num) (Or.inr (by simp; linarith))
  let hA_ne : A.Nonempty := ⟨v₁, hpack.mem_v1⟩
  let uA : V → V := fun u ↦ (A.exists_min_image (fun a ↦ T.dist u a) hA_ne).choose
  have huA_mem : ∀ u, uA u ∈ A := fun u ↦
    (A.exists_min_image (fun a ↦ T.dist u a) hA_ne).choose_spec.1
  have huA_min : ∀ u, ∀ a ∈ A, T.dist u (uA u) ≤ T.dist u a := fun u ↦
    (A.exists_min_image (fun a ↦ T.dist u a) hA_ne).choose_spec.2
  have huA_le2 : ∀ u, T.dist u (uA u) ≤ 2 := fun u ↦ by
    obtain ⟨a, haA, hda⟩ := hT_cov u; exact (huA_min u a haA).trans hda
  have huA_star : ∀ a ∈ A, ∀ u ∈ closedNbhFinset G a, uA u = a := fun a haA u hu ↦ by
    have hua1 : T.dist u a ≤ 1 := by
      simp only [closedNbhFinset, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hu
      rcases hu with rfl | hau
      · simp
      · exact (SimpleGraph.dist_le (hT₂_T (hpack.stars a haA u hau)).symm.toWalk).trans (by simp)
    by_contra hne_a
    have h3 := hpack.packing a haA (uA u) (huA_mem u) (Ne.symm hne_a)
    have htriG := hG.dist_triangle (u := a) (v := u) (w := uA u)
    have huaG : G.dist a u ≤ 1 := by
      simp only [closedNbhFinset, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hu
      rcases hu with rfl | hau
      · simp
      · exact (SimpleGraph.dist_le hau.toWalk).trans (by simp)
    have hleT : G.dist u (uA u) ≤ T.dist u (uA u) := (hT_tree.connected u (uA u)).dist_anti hT_G
    have hmin := huA_min u a haA; omega
  let cNat : V → ℕ := fun v ↦ (Finset.univ.filter (fun u ↦ uA u = v)).card
  let c : V → ℝ := fun v ↦ (cNat v : ℝ)
  have hc_sum_nat : ∑ v : V, cNat v = Fintype.card V := by
    simpa [cNat] using (Finset.card_eq_sum_card_fiberwise (f := uA) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
  have hc_sum : ∑ v : V, c v = n := by dsimp only [c, n]; exact_mod_cast hc_sum_nat
  have hc_zero_off : ∀ v ∉ A, c v = 0 := fun v hvA ↦ by
    have hfilt : Finset.univ.filter (fun u ↦ uA u = v) = ∅ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; rintro rfl; exact hvA (huA_mem u)
    simp [c, cNat, hfilt]
  have hc_ge_deg : ∀ a ∈ A, G.degree a + 1 ≤ cNat a := fun a haA ↦ by
    have hsub : closedNbhFinset G a ⊆ Finset.univ.filter (fun u ↦ uA u = a) := fun u hu ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA_star a haA u hu⟩
    have hcard_nbh : (closedNbhFinset G a).card = G.degree a + 1 := by
      rw [closedNbhFinset, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self a),
        SimpleGraph.card_neighborFinset_eq_degree]
    exact hcard_nbh ▸ Finset.card_le_card hsub
  have hT_le_c : T.meanDist ≤ T.weightedMeanDist c + 4 := by
    rw [SimpleGraph.meanDist_def, SimpleGraph.weightedMeanDist_eq_sum_univ_div, hc_sum]
    have hfib := sum_fiber_prod_eq uA (fun u v ↦ (T.dist u v : ℝ))
    have hoff_eq : ∑ p ∈ (Finset.univ : Finset V).offDiag, (T.dist (uA p.1) (uA p.2) : ℝ) =
        ∑ x : V, ∑ y : V, (T.dist (uA x) (uA y) : ℝ) := by
      rw [show (Finset.univ : Finset V).offDiag =
          ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
            (fun p ↦ p.1 ≠ p.2) by ext p; simp,
        Finset.univ_product_univ, Finset.sum_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
        by_cases hxy : x = y <;> simp [hxy]
    have hterm_le : ∀ p : V × V, (T.dist p.1 p.2 : ℝ) ≤
        (T.dist (uA p.1) (uA p.2) : ℝ) + 4 := fun p ↦ by
      have h1 := hT_tree.connected.dist_triangle (u := p.1) (v := uA p.1) (w := p.2)
      have h2 := hT_tree.connected.dist_triangle (u := uA p.1) (v := uA p.2) (w := p.2)
      have h3 := huA_le2 p.1; have h4 := huA_le2 p.2
      rw [T.dist_comm (u := uA p.2) (v := p.2)] at h2
      exact_mod_cast (show T.dist p.1 p.2 ≤ T.dist (uA p.1) (uA p.2) + 4 by omega)
    have hcard_off : ((Finset.univ : Finset V).offDiag.card : ℝ) = n * (n - 1) := by
      rw [Finset.offDiag_card, Finset.card_univ, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
      dsimp only [n]; ring
    have hsum_le : ∑ p ∈ (Finset.univ : Finset V).offDiag, (T.dist p.1 p.2 : ℝ) ≤
        (∑ u : V, ∑ v : V, c u * c v * (T.dist u v : ℝ)) + 4 * (n * (n - 1)) := by
      calc ∑ p ∈ (Finset.univ : Finset V).offDiag, (T.dist p.1 p.2 : ℝ)
          ≤ ∑ p ∈ (Finset.univ : Finset V).offDiag, ((T.dist (uA p.1) (uA p.2) : ℝ) + 4) :=
              Finset.sum_le_sum fun p _ ↦ hterm_le p
        _ = (∑ p ∈ (Finset.univ : Finset V).offDiag, (T.dist (uA p.1) (uA p.2) : ℝ)) +
              4 * ((Finset.univ : Finset V).offDiag.card : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = (∑ u : V, ∑ v : V, c u * c v * (T.dist u v : ℝ)) + 4 * (n * (n - 1)) := by
              rw [hoff_eq, ← hfib, hcard_off]
    have hn0 : n ≠ 0 := by linarith
    have hn1 : n - 1 ≠ 0 := by linarith
    rw [div_le_iff₀ hden_n_pos]
    calc ∑ p ∈ (Finset.univ : Finset V).offDiag, (T.dist p.1 p.2 : ℝ)
        ≤ (∑ u : V, ∑ v : V, c u * c v * (T.dist u v : ℝ)) + 4 * (n * (n - 1)) := hsum_le
      _ = ((∑ u : V, ∑ v : V, c u * c v * (T.dist u v : ℝ)) / (n * (n - 1)) + 4) *
            (n * (n - 1)) := by field_simp
  let H : SimpleGraph A := (distPower T 3).induce (A : Set V)
  let fH : (distPower T₂ 3).induce (A : Set V) →g H := ⟨id, fun h ↦ distPower_mono hT₂_T 3 h⟩
  have hH : H.Connected := SimpleGraph.connected_iff _ |>.mpr
    ⟨fun u v ↦ (hpack.conn_power u v).map fH, ⟨⟨v₁, hpack.mem_v1⟩⟩⟩
  let cA : A → ℝ := fun a ↦ c a.1
  have hcA_sum : ∑ a : A, cA a = n := by
    rw [← hc_sum]; change ∑ a : A, c a.1 = ∑ v : V, c v; rw [Finset.sum_coe_sort A c]
    exact Finset.sum_subset (Finset.subset_univ A) fun v _ hvA ↦ hc_zero_off v hvA
  have hT_le_H : T.weightedMeanDist c ≤ 3 * H.weightedMeanDist cA := by
    rw [SimpleGraph.weightedMeanDist_eq_sum_univ_div,
      SimpleGraph.weightedMeanDist_eq_sum_univ_div, hc_sum, hcA_sum]
    have hdist_3 : ∀ a b : A, T.dist a.1 b.1 ≤ 3 * H.dist a b := fun a b ↦ by
      obtain ⟨w, hw⟩ := hH.exists_walk_length_eq_dist a b; rw [← hw]; clear hw
      induction w with
      | nil => simp
      | @cons x y z hxy _ ih =>
        have hadj : T.edist x.1 y.1 ≤ 3 := hxy.2
        have hTxy : T.dist x.1 y.1 ≤ 3 := by
          rw [← (hT_tree.connected x.1 y.1).coe_dist_eq_edist] at hadj; exact_mod_cast hadj
        have := hT_tree.connected.dist_triangle (u := x.1) (v := y.1) (w := z.1)
        simp only [SimpleGraph.Walk.length_cons]; omega
    have hsum_V_A : ∑ u : V, ∑ v : V, c u * c v * (T.dist u v : ℝ) =
        ∑ a : A, ∑ b : A, cA a * cA b * (T.dist a.1 b.1 : ℝ) := by
      have h1 : ∀ u : V, ∑ v : V, c u * c v * (T.dist u v : ℝ) =
          ∑ b : A, c u * cA b * (T.dist u b.1 : ℝ) := fun u ↦ by
        change _ = ∑ b : A, c u * c b.1 * (T.dist u b.1 : ℝ)
        rw [Finset.sum_coe_sort A (fun v ↦ c u * c v * (T.dist u v : ℝ))]
        exact (Finset.sum_subset (Finset.subset_univ A) fun v _ hvA ↦ by
          simp [hc_zero_off v hvA]).symm
      simp_rw [h1]; rw [Finset.sum_comm]
      have h2 : ∀ b : A, ∑ u : V, c u * cA b * (T.dist u b.1 : ℝ) =
          ∑ a : A, cA a * cA b * (T.dist a.1 b.1 : ℝ) := fun b ↦ by
        change _ = ∑ a : A, c a.1 * cA b * (T.dist a.1 b.1 : ℝ)
        rw [Finset.sum_coe_sort A (fun u ↦ c u * cA b * (T.dist u b.1 : ℝ))]
        exact (Finset.sum_subset (Finset.subset_univ A) fun u _ huA ↦ by
          simp [hc_zero_off u huA]).symm
      simp_rw [h2]; exact Finset.sum_comm
    have hsum_le : ∑ u : V, ∑ v : V, c u * c v * (T.dist u v : ℝ) ≤
        3 * ∑ a : A, ∑ b : A, cA a * cA b * (H.dist a b : ℝ) := by
      rw [hsum_V_A, Finset.mul_sum]; refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ ↦ ?_
      have hc0 : 0 ≤ cA a * cA b := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hd : (T.dist a.1 b.1 : ℝ) ≤ 3 * (H.dist a b : ℝ) := by exact_mod_cast hdist_3 a b
      nlinarith
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hsum_le hden_n_pos.le
  let v₁A : A := ⟨v₁, hpack.mem_v1⟩
  let c' : A → ℝ := fun a ↦ if a = v₁A then cA a - (Δ - δ) else cA a
  have hcA_v1 : Δ + 1 ≤ cA v₁A := by
    have h := hc_ge_deg v₁ hpack.mem_v1; rw [hv₁_deg] at h; dsimp only [Δ, cA, c]; exact_mod_cast h
  have hcA_ge : ∀ a : A, δ + 1 ≤ cA a := fun a ↦ by
    have h := (Nat.succ_le_succ (G.minDegree_le_degree a.1)).trans (hc_ge_deg a.1 a.2)
    dsimp only [δ, cA, c]; exact_mod_cast h
  have hc'_ge : ∀ a : A, δ + 1 ≤ c' a := fun a ↦ by
    dsimp only [c']; split_ifs with ha <;> [subst ha; exact hcA_ge a]; linarith [hcA_v1]
  have hc'_sum : ∑ a : A, c' a = N := by
    have hsplit := Finset.add_sum_erase Finset.univ c' (Finset.mem_univ v₁A)
    have hsplitA := Finset.add_sum_erase Finset.univ cA (Finset.mem_univ v₁A)
    have hrest : ∑ a ∈ Finset.univ.erase v₁A, c' a = ∑ a ∈ Finset.univ.erase v₁A, cA a :=
      Finset.sum_congr rfl fun a ha ↦ by
        dsimp only [c']; split_ifs with h <;> [exact absurd h (Finset.mem_erase.mp ha).1; rfl]
    have hv1' : c' v₁A = cA v₁A - (Δ - δ) := by dsimp only [c']; simp
    rw [← hsplit, hrest, hv1']; linarith [hsplitA, hcA_sum]
  have hN_nat_eq : ((Fintype.card V - G.maxDegree + G.minDegree : ℕ) : ℝ) = N := by
    rw [Nat.cast_add, Nat.cast_sub hΔ_lt.le]
  have hk_mul_nat : (G.minDegree + 1) * Fintype.card A ≤
      Fintype.card V - G.maxDegree + G.minDegree := by
    have hsum_nat : ∑ a : A, cNat a.1 = Fintype.card V := by
      have hsub : ∑ v ∈ A, cNat v = ∑ v : V, cNat v :=
        Finset.sum_subset (Finset.subset_univ A) fun v _ hvA ↦ by
          have h0 : c v = 0 := hc_zero_off v hvA; dsimp only [c] at h0; exact_mod_cast h0
      rw [Finset.sum_coe_sort A cNat, hsub, hc_sum_nat]
    have hsplit := Finset.add_sum_erase Finset.univ (fun a : A ↦ cNat a.1) (Finset.mem_univ v₁A)
    have h1 : G.maxDegree + 1 ≤ cNat v₁A := hv₁_deg ▸ hc_ge_deg v₁ hpack.mem_v1
    have h2 : (Fintype.card A - 1) * (G.minDegree + 1) ≤
        ∑ a ∈ Finset.univ.erase v₁A, cNat a.1 := by
      calc (Fintype.card A - 1) * (G.minDegree + 1)
          = ∑ _a ∈ Finset.univ.erase v₁A, (G.minDegree + 1) := by simp [Finset.card_erase_of_mem]
        _ ≤ ∑ a ∈ Finset.univ.erase v₁A, cNat a.1 := Finset.sum_le_sum fun a _ ↦
              (Nat.succ_le_succ (G.minDegree_le_degree a.1)).trans (hc_ge_deg a.1 a.2)
    have hcard_pos : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨v₁A⟩
    have hmul : (G.minDegree + 1) * Fintype.card A =
        (G.minDegree + 1) + (Fintype.card A - 1) * (G.minDegree + 1) := by zify [hcard_pos]; ring
    omega
  have hk_mul_r : (δ + 1) * (Fintype.card A : ℝ) ≤ N := by
    have h : (((G.minDegree + 1) * Fintype.card A : ℕ) : ℝ) ≤
        ((Fintype.card V - G.maxDegree + G.minDegree : ℕ) : ℝ) := by exact_mod_cast hk_mul_nat
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hN_nat_eq] at h; exact h
  have hsum_rem : ∑ a ∈ Finset.univ.erase v₁A, cA a ≤ N - (δ + 1) := by
    have hsplit := Finset.add_sum_erase Finset.univ cA (Finset.mem_univ v₁A); linarith
  have hv1_bound := sum_dist_v1_le hH v₁A (by linarith) hcA_ge hsum_rem hk_mul_r
  have hc'_bound : H.weightedMeanDist c' ≤ (N + δ + 1) / (3 * (δ + 1)) := by
    have h := weightedMeanDist_c'_le hH hδ
      (by omega : G.minDegree + 1 ≤ Fintype.card V - G.maxDegree + G.minDegree)
      hc'_ge (hc'_sum.trans hN_nat_eq.symm)
    rwa [hN_nat_eq] at h
  have hW_rel := sum_dist_shift_v1 (H := H) v₁A (Δ - δ) cA c' fun a ↦ by
    dsimp only [c']; split_ifs <;> ring
  have hN_den_pos : 0 < N * (N - 1) := by nlinarith
  have hH_rel : H.weightedMeanDist cA =
      N * (N - 1) / (n * (n - 1)) * H.weightedMeanDist c' +
        2 * (Δ - δ) / (n * (n - 1)) *
          ∑ a ∈ Finset.univ.erase v₁A, cA a * (H.dist v₁A a : ℝ) := by
    have hN0 : N ≠ 0 := by linarith
    have hN1 : N - 1 ≠ 0 := by linarith
    have hn0 : n ≠ 0 := by linarith
    have hn1 : n - 1 ≠ 0 := by linarith
    rw [SimpleGraph.weightedMeanDist_eq_sum_univ_div,
      SimpleGraph.weightedMeanDist_eq_sum_univ_div, hcA_sum, hc'_sum, hW_rel]
    field_simp
  have hH_bound : H.weightedMeanDist cA ≤
      N * (N - 1) / (n * (n - 1)) * ((n + 2 * Δ) / (3 * (δ + 1))) := by
    rw [hH_rel]
    have h1 : N * (N - 1) / (n * (n - 1)) * H.weightedMeanDist c' ≤
        N * (N - 1) / (n * (n - 1)) * ((N + δ + 1) / (3 * (δ + 1))) :=
      mul_le_mul_of_nonneg_left hc'_bound (div_nonneg hN_den_pos.le hden_n_pos.le)
    have h2 : 2 * (Δ - δ) / (n * (n - 1)) *
          ∑ a ∈ Finset.univ.erase v₁A, cA a * (H.dist v₁A a : ℝ) ≤
        2 * (Δ - δ) / (n * (n - 1)) * (N * (N - 1) / (2 * (δ + 1))) :=
      mul_le_mul_of_nonneg_left hv1_bound
        (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hδ_le_Δ_r)) hden_n_pos.le)
    have h3 : N * (N - 1) / (n * (n - 1)) * ((N + δ + 1) / (3 * (δ + 1))) +
        2 * (Δ - δ) / (n * (n - 1)) * (N * (N - 1) / (2 * (δ + 1))) =
        N * (N - 1) / (n * (n - 1)) * ((N + δ + 1 + 3 * (Δ - δ)) / (3 * (δ + 1))) := by
      have hδ1 : δ + 1 ≠ 0 := by linarith
      have hn0 : n * (n - 1) ≠ 0 := hden_n_pos.ne'; field_simp
    have h5 : N * (N - 1) / (n * (n - 1)) * ((N + δ + 1 + 3 * (Δ - δ)) / (3 * (δ + 1))) ≤
        N * (N - 1) / (n * (n - 1)) * ((n + 2 * Δ) / (3 * (δ + 1))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by dsimp only [N]; linarith)
        (by positivity)) (div_nonneg hN_den_pos.le hden_n_pos.le)
    linarith
  have h3H : 3 * H.weightedMeanDist cA ≤
      N * (N - 1) / (n * (n - 1)) * ((n + 2 * Δ) / (δ + 1)) := by
    have heq : 3 * (N * (N - 1) / (n * (n - 1)) * ((n + 2 * Δ) / (3 * (δ + 1)))) =
        N * (N - 1) / (n * (n - 1)) * ((n + 2 * Δ) / (δ + 1)) := by
      have hδ1 : δ + 1 ≠ 0 := by linarith
      field_simp
    linarith [mul_le_mul_of_nonneg_left hH_bound (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

/-- Upper bound on the unweighted Wiener index `W(G) = G.weightedWienerIndex (fun _ ↦ 1)` in
terms of order `n`, minimum degree `δ ≥ 3`, and maximum degree `Δ`:
`W(G) ≤ (N * (N - 1) / 2) * ((n + 2 * Δ) / (δ + 1)) + 2 * n * (n - 1)`, where `N = n - Δ + δ`.
-/
theorem theo1_maxDegree_wienerIndex_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hδ : 3 ≤ G.minDegree) :
    let n : ℝ := Fintype.card V
    let δ : ℝ := G.minDegree
    let Δ : ℝ := G.maxDegree
    let N : ℝ := n - Δ + δ
    G.weightedWienerIndex (fun _ ↦ 1) ≤
      (N * (N - 1) / 2) * ((n + 2 * Δ) / (δ + 1)) + 2 * n * (n - 1) := by
  intro n δ Δ N
  have hne : Nonempty V := hG.nonempty
  have hmin_lt : G.minDegree < Fintype.card V := G.minDegree_lt_card
  have hn_r4 : (4 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast (by omega : 4 ≤ Fintype.card V)
  have hden_pos : 0 < n * (n - 1) / 2 := by nlinarith
  have hmean := theo1_maxDegree_meanDist_le hG hδ
  dsimp only at hmean
  rw [← SimpleGraph.weightedMeanDist_const_one, SimpleGraph.weightedMeanDist_def] at hmean
  rw [show ∑ _v : V, (1 : ℝ) = n by simp [n]] at hmean
  have hmul := (div_le_iff₀ hden_pos).mp hmean
  refine hmul.trans_eq ?_
  dsimp only [n, δ, Δ, N] at hmul ⊢
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := by dsimp only [n] at hn_r4; linarith
  have hn1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by dsimp only [n] at hn_r4; linarith
  field_simp; ring

end UpperBound

end Papers.arxiv_2011_13970
