module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Kim, "On $k$-rainbow domination in
   middle graphs", arXiv:2011.08635 (v1), https://arxiv.org/abs/2011.08635v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2011_08635.Defs
public import Papers.arxiv_2011_08635.SpecialTrees

/-!
# General Bounds for Middle k-Rainbow Domination (`arXiv:2011.08635v1`, Section 2)

This module formalizes the order/size, extremal characterization, and edge-perturbation bounds of
Section 2 of Kijung Kim's paper *"On $k$-rainbow domination in middle graphs"*
(`arXiv:2011.08635v1`) inside `namespace Papers.arxiv_2011_08635` (vertex deletion is in
`Papers.arxiv_2011_08635.VertexDeletion`):

- Observation (`prop:lower-bound`): $\gamma_{rk}^\star(G) \ge k$ whenever $|V(G)| + |E(G)| \ge k$.
- Proposition (`prop:3rain`): for finite graphs of order $n \ge 2$, $\gamma_{r3}^\star(G) = 3$
  iff $G \cong \overline{K_3}$ or $G \cong P_2$.
- Theorem (`thm:add-edge12`): edge-addition and edge-deletion sensitivity bounds
  $\gamma_{rk}^\star(G) - k \le \gamma_{rk}^\star(G + e) \le \gamma_{rk}^\star(G) + 1$ and
  $\gamma_{rk}^\star(G) - 1 \le \gamma_{rk}^\star(G - e) \le \gamma_{rk}^\star(G) + k$.

## Main declarations

- `Papers.arxiv_2011_08635.le_middleRainbowDomNumber_of_le_card_add_card_edgeSet`
- `Papers.arxiv_2011_08635.middleRainbowDomNumber_three_eq_three_iff`
- `Papers.arxiv_2011_08635.middleRainbowDomNumber_sup_edge_bounds`
- `Papers.arxiv_2011_08635.middleRainbowDomNumber_deleteEdges_bounds`

## Source correspondence

- `main.tex` (`arXiv:2011.08635v1`), Section 2 (lines 219–245,
  283–313).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_08635

open SimpleGraph Finset

/-! ### 1. Order-Plus-Size Lower Bound (`obs:lower-bound`) -/

section LowerBound

/-- Observation (`prop:lower-bound`): if `|V(G)| + |E(G)| ≥ k`, then
`middleRainbowDomNumber G k ≥ k`. -/
theorem le_middleRainbowDomNumber_of_le_card_add_card_edgeSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {k : ℕ}
    (hk : k ≤ Fintype.card V + Fintype.card G.edgeSet) :
    k ≤ middleRainbowDomNumber G k := by
  rw [middleRainbowDomNumber_eq_rainbowDomNumber_middleGraph]
  apply G.middleGraph.le_rainbowDomNumber_of_le_card
  rwa [Fintype.card_sum]

end LowerBound

section Helpers

private def isoOfEq {V : Type*} {G H : SimpleGraph V} (h : G = H) : G ≃g H where
  toEquiv := Equiv.refl V
  map_rel_iff' := by subst h; simp

private lemma sym2_eq_of_mem {V : Type*} {a b : V} (hab : a ≠ b) {s : Sym2 V}
    (ha : a ∈ s) (hb : b ∈ s) : s = s(a, b) := by
  induction s using Sym2.ind with | _ x y =>
  simp only [Sym2.mem_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hab

end Helpers

/-! ### 2. Characterization of Graphs with `γ_{r3}^⋆(G) = 3` (`prop:3rain`) -/

section CharThree

private noncomputable def pathTwoIsoStar {V : Type*} [Fintype V] [DecidableEq V] (r : V)
    (hV : Fintype.card V = 2) : starGraph r ≃g pathGraph 2 := by
  have h1 : ∃ x : V, x ≠ r := by
    have hlt : 1 < Fintype.card V := by omega
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hlt
    by_cases ha : a = r
    · exact ⟨b, ha ▸ hab.symm⟩
    · exact ⟨a, ha⟩
  let s : V := Classical.choose h1
  have hsr : s ≠ r := Classical.choose_spec h1
  have hcov : ∀ v : V, v = r ∨ v = s := fun v ↦ by
    by_contra hnot
    push Not at hnot
    have hcard : ({r, s, v} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hsr.symm, hnot.1.symm]),
        Finset.card_pair hnot.2.symm]
    have hle := Finset.card_le_univ ({r, s, v} : Finset V)
    rw [hcard, hV] at hle
    omega
  refine
    { toFun := fun v ↦ if v = r then 0 else 1
      invFun := fun i ↦ if i = 0 then r else s
      left_inv := fun v ↦ by
        rcases hcov v with rfl | rfl
        · simp
        · simp [hsr]
      right_inv := fun i ↦ by
        fin_cases i
        · simp
        · simp [hsr]
      map_rel_iff' := fun {u w} ↦ by
        rcases hcov u with rfl | rfl <;> rcases hcov w with rfl | rfl <;>
          simp [starGraph_adj, pathGraph_adj, hsr, hsr.symm] }

/-- Proposition (`prop:3rain`): for every finite simple graph `G` of order `n ≥ 2`,
`middleRainbowDomNumber G 3 = 3` if and only if `G ≃g (⊥ : SimpleGraph (Fin 3))` or
`G ≃g pathGraph 2`. -/
theorem middleRainbowDomNumber_three_eq_three_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hV : 2 ≤ Fintype.card V) :
    middleRainbowDomNumber G 3 = 3 ↔
      Nonempty (G ≃g (⊥ : SimpleGraph (Fin 3))) ∨ Nonempty (G ≃g pathGraph 2) := by
  classical
  constructor
  · intro h3
    obtain ⟨f, hf, hw⟩ := exists_isMiddleRainbowDomFun_weight_eq G 3
    rw [h3] at hw
    have hm := (isMiddleRainbowDomFun_iff_middleGraph G 3 f).mp hf
    by_cases he3 : ∃ e₀ : G.edgeSet, (f (Sum.inr e₀)).card = 3
    · obtain ⟨e₀, he₀⟩ := he3
      have hother_zero : ∀ x : V ⊕ G.edgeSet, x ≠ Sum.inr e₀ → (f x).card = 0 := by
        intro x hx
        by_contra hne0
        have hpos : 0 < (f x).card := Nat.pos_of_ne_zero hne0
        have hsum_ge : (f (Sum.inr e₀)).card + (f x).card ≤ middleRainbowDomWeight f := by
          rw [middleRainbowDomWeight_def]
          have hsub : ({Sum.inr e₀, x} : Finset (V ⊕ G.edgeSet)) ⊆ Finset.univ :=
            Finset.subset_univ _
          calc
            (f (Sum.inr e₀)).card + (f x).card
                = ∑ y ∈ ({Sum.inr e₀, x} : Finset (V ⊕ G.edgeSet)), (f y).card := by
                    rw [Finset.sum_pair hx.symm]
            _ ≤ ∑ y : V ⊕ G.edgeSet, (f y).card :=
                Finset.sum_le_sum_of_subset hsub
        omega
      have hv_all_mem : ∀ v : V, v ∈ (e₀ : Sym2 V) := fun v ↦ by
        have hfv : f (Sum.inl v) = ∅ :=
          Finset.card_eq_zero.mp (hother_zero (Sum.inl v) (by simp))
        obtain ⟨x, hx, hcx⟩ := hm (Sum.inl v) hfv 0
        cases x with
        | inl u => exact False.elim ((middleGraph_adj_inl_inl _ _ _).mp hx)
        | inr e =>
          have heq : e = e₀ := by
            by_contra hne
            have h0 := hother_zero (Sum.inr e) (by simp [hne])
            rw [Finset.card_eq_zero] at h0
            rw [h0] at hcx
            exact Finset.notMem_empty 0 hcx
          subst heq
          exact (middleGraph_adj_inl_inr _ _ _).mp hx
      rcases e₀ with ⟨s, hs⟩
      induction s using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := G.mem_edgeSet.mp hs
      have hne : a ≠ b := G.ne_of_adj hab
      have hcov : ∀ v : V, v = a ∨ v = b := fun v ↦ by
        simpa [Sym2.mem_iff] using hv_all_mem v
      have hcard2 : Fintype.card V = 2 := by
        have huniv : (Finset.univ : Finset V) = {a, b} := by
          ext v; simp [hcov v]
        rw [← Finset.card_univ, huniv, Finset.card_pair hne]
      have hGtop : G = starGraph a := by
        ext x y
        rw [starGraph_adj]
        rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl <;>
          simp [hab, hab.symm, hne, hne.symm]
      exact Or.inr ⟨(isoOfEq hGtop).trans (pathTwoIsoStar a hcard2)⟩
    · push Not at he3
      have hne_vert : ∀ v : V, f (Sum.inl v) ≠ ∅ := fun v hv ↦ by
        let Ev : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)
        have hcov : (Finset.univ : Finset (Fin 3)) ⊆ Ev.biUnion fun e ↦ f (Sum.inr e) := by
          intro c _
          obtain ⟨x, hx, hcx⟩ := hm (Sum.inl v) hv c
          cases x with
          | inl u => exact False.elim ((middleGraph_adj_inl_inl _ _ _).mp hx)
          | inr e =>
            exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (middleGraph_adj_inl_inr _ _ _).mp hx⟩, hcx⟩
        have hsum_Ev : 3 ≤ ∑ e ∈ Ev, (f (Sum.inr e)).card := by
          calc
            3 = (Finset.univ : Finset (Fin 3)).card := (Finset.card_fin 3).symm
            _ ≤ (Ev.biUnion fun e ↦ f (Sum.inr e)).card := Finset.card_le_card hcov
            _ ≤ ∑ e ∈ Ev, (f (Sum.inr e)).card := Finset.card_biUnion_le
        have hle_tot : ∑ e ∈ Ev, (f (Sum.inr e)).card ≤ middleRainbowDomWeight f := by
          rw [middleRainbowDomWeight_eq_add]
          have hsub : ∑ e ∈ Ev, (f (Sum.inr e)).card ≤
              ∑ e : G.edgeSet, (f (Sum.inr e)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          omega
        have hvert0 : ∑ w : V, (f (Sum.inl w)).card = 0 := by
          rw [middleRainbowDomWeight_eq_add] at hw
          have : ∑ e ∈ Ev, (f (Sum.inr e)).card ≤ ∑ e : G.edgeSet, (f (Sum.inr e)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          omega
        have houtside0 : ∑ e ∈ Finset.univ \ Ev, (f (Sum.inr e)).card = 0 := by
          rw [middleRainbowDomWeight_eq_add] at hw
          have hsp := Finset.sum_sdiff (s₁ := Ev) (s₂ := (Finset.univ : Finset G.edgeSet))
            (Finset.subset_univ Ev) (f := fun e ↦ (f (Sum.inr e)).card)
          omega
        have hall_w0 : ∀ w : V, f (Sum.inl w) = ∅ := fun w ↦ by
          rw [← Finset.card_eq_zero]
          have hle := Finset.single_le_sum (fun x _ ↦ Nat.zero_le ((f (Sum.inl x)).card))
            (Finset.mem_univ w)
          omega
        have hall_out0 : ∀ e : G.edgeSet, e ∉ Ev → f (Sum.inr e) = ∅ := fun e he ↦ by
          rw [← Finset.card_eq_zero]
          have hmem : e ∈ Finset.univ \ Ev := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he⟩
          have hle := Finset.single_le_sum (fun x _ ↦ Nat.zero_le ((f (Sum.inr x)).card)) hmem
          omega
        obtain ⟨x₁, hx₁, hcx₁⟩ := hm (Sum.inl v) hv 0
        cases x₁ with
        | inl u => exact False.elim ((middleGraph_adj_inl_inl _ _ _).mp hx₁)
        | inr e₁ =>
          have hve₁ : v ∈ (e₁ : Sym2 V) := (middleGraph_adj_inl_inr _ _ _).mp hx₁
          let u₁ : V := Sym2.Mem.other hve₁
          have he₁_eq : s(v, u₁) = e₁.1 := Sym2.other_spec hve₁
          have hadj_vu₁ : G.Adj v u₁ := G.mem_edgeSet.mp (he₁_eq.symm ▸ e₁.2)
          have hne_vu₁ : v ≠ u₁ := G.ne_of_adj hadj_vu₁
          have hsub_e₁ : Finset.univ ⊆ f (Sum.inr e₁) := fun c _ ↦ by
            obtain ⟨y, hy, hcy⟩ := hm (Sum.inl u₁) (hall_w0 u₁) c
            cases y with
            | inl w => exact False.elim ((middleGraph_adj_inl_inl _ _ _).mp hy)
            | inr e' =>
              have hu₁_e' : u₁ ∈ (e' : Sym2 V) := (middleGraph_adj_inl_inr _ _ _).mp hy
              have he'_Ev : e' ∈ Ev := by
                by_contra hnot
                have h0 := hall_out0 e' hnot
                rw [h0] at hcy
                exact Finset.notMem_empty c hcy
              have hv_e' : v ∈ (e' : Sym2 V) := (Finset.mem_filter.mp he'_Ev).2
              have heq_e' : e' = e₁ := Subtype.ext <| by
                rw [← he₁_eq]
                exact sym2_eq_of_mem hne_vu₁ hv_e' hu₁_e'
              rwa [heq_e'] at hcy
          have hcard3 : (f (Sum.inr e₁)).card = 3 :=
            le_antisymm (by simpa using Finset.card_le_univ (f (Sum.inr e₁)))
              (by simpa using Finset.card_le_card hsub_e₁)
          have hlt := he3 e₁
          omega
      have hcard_le3 : Fintype.card V ≤ 3 := by
        have hsum_v : Fintype.card V ≤ ∑ v : V, (f (Sum.inl v)).card := by
          calc
            Fintype.card V = ∑ _v : V, 1 := by simp
            _ ≤ ∑ v : V, (f (Sum.inl v)).card := Finset.sum_le_sum fun v _ ↦
                Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (hne_vert v))
        rw [middleRainbowDomWeight_eq_add] at hw
        omega
      rcases eq_or_lt_of_le hcard_le3 with hcard3 | hcard2
      · have hsum_v_ge : 3 ≤ ∑ v : V, (f (Sum.inl v)).card := by
          calc
            3 = Fintype.card V := hcard3.symm
            _ = ∑ _v : V, 1 := by simp
            _ ≤ ∑ v : V, (f (Sum.inl v)).card := Finset.sum_le_sum fun v _ ↦
                Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (hne_vert v))
        rw [middleRainbowDomWeight_eq_add] at hw
        have he0 : ∀ e : G.edgeSet, f (Sum.inr e) = ∅ := fun e ↦ by
          rw [← Finset.card_eq_zero]
          have hle := Finset.single_le_sum (fun x _ ↦ Nat.zero_le ((f (Sum.inr x)).card))
            (Finset.mem_univ e)
          omega
        have hv1 : ∀ v : V, (f (Sum.inl v)).card = 1 := fun v ↦ by
          have hpos : 1 ≤ (f (Sum.inl v)).card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (hne_vert v))
          by_contra hne1
          have hge2 : 2 ≤ (f (Sum.inl v)).card := by omega
          have hsum_ge4 : 4 ≤ ∑ w : V, (f (Sum.inl w)).card := by
            rw [← Finset.add_sum_erase Finset.univ (fun w ↦ (f (Sum.inl w)).card)
              (Finset.mem_univ v)]
            have hrest : 2 ≤ ∑ w ∈ Finset.univ.erase v, (f (Sum.inl w)).card := by
              calc
                2 = (Finset.univ.erase v : Finset V).card := by
                    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard3]
                _ = ∑ _w ∈ Finset.univ.erase v, 1 := by simp
                _ ≤ _ := Finset.sum_le_sum fun w _ ↦
                    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (hne_vert w))
            omega
          omega
        have hno_edge : ∀ e : G.edgeSet, False := fun e ↦ by
          rcases e with ⟨s, hs⟩
          induction s using Sym2.ind with | _ a b =>
          let e' : G.edgeSet := ⟨s(a, b), hs⟩
          have hcov : (Finset.univ : Finset (Fin 3)) ⊆ f (Sum.inl a) ∪ f (Sum.inl b) := by
            intro c _
            obtain ⟨x, hx, hcx⟩ := hm (Sum.inr e') (he0 e') c
            cases x with
            | inl w =>
              have hwab : w = a ∨ w = b := by
                simpa [e', Sym2.mem_iff] using (middleGraph_adj_inr_inl _ _ _).mp hx
              rcases hwab with rfl | rfl
              · exact Finset.mem_union_left _ hcx
              · exact Finset.mem_union_right _ hcx
            | inr e'' =>
              rw [he0 e''] at hcx
              exact False.elim (Finset.notMem_empty c hcx)
          have h3le := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
          rw [hv1 a, hv1 b, Finset.card_fin] at h3le
          omega
        have hbot : G = ⊥ := by
          ext a b
          simp only [bot_adj, iff_false]
          intro hab
          exact hno_edge ⟨s(a, b), hab⟩
        subst hbot
        obtain ⟨eqv⟩ : Nonempty (V ≃ Fin 3) :=
          ⟨Fintype.equivFinOfCardEq (by simp [hcard3])⟩
        exact Or.inl ⟨⟨eqv, by intro a b; simp⟩⟩
      · have hcard2' : Fintype.card V = 2 := by omega
        by_cases hadj : ∃ u w : V, G.Adj u w
        · obtain ⟨u, w, huw⟩ := hadj
          have hne : u ≠ w := G.ne_of_adj huw
          have huniv : (Finset.univ : Finset V) = {u, w} := by
            refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
            rw [Finset.card_pair hne, Finset.card_univ, hcard2']
          have hcov : ∀ v : V, v = u ∨ v = w := fun v ↦ by
            have : v ∈ ({u, w} : Finset V) := huniv ▸ Finset.mem_univ v
            simpa using this
          have hGstar : G = starGraph u := by
            ext x y
            rw [starGraph_adj]
            rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl <;>
              simp [huw, huw.symm, hne, hne.symm]
          exact Or.inr ⟨(isoOfEq hGstar).trans (pathTwoIsoStar u hcard2')⟩
        · push Not at hadj
          have hbot : G = ⊥ := by ext a b; simp [hadj a b]
          subst hbot
          have h2 : middleRainbowDomNumber (⊥ : SimpleGraph V) 3 = 2 := by
            simp [hcard2']
          omega
  · intro h
    rcases h with hbot | hpath
    · obtain ⟨e⟩ := hbot
      rw [Iso.middleRainbowDomNumber_eq e]
      simp
    · obtain ⟨e⟩ := hpath
      rw [Iso.middleRainbowDomNumber_eq e]
      have hiso : pathGraph 2 ≃g starGraph (0 : Fin 2) :=
        (pathTwoIsoStar (0 : Fin 2) (by simp)).symm
      rw [Iso.middleRainbowDomNumber_eq hiso,
        middleRainbowDomNumber_starGraph (0 : Fin 2) (by decide)]
      simp

end CharThree

/-! ### 3. Edge-Addition and Edge-Deletion Bounds (`thm:add-edge12`) -/

section EdgePerturbation

/-- Edge addition (`thm:add-edge12`(i)): for any non-adjacent pair `u ≠ v` in `G`, letting
`G' = G ⊔ fromEdgeSet {s(u, v)}`, we have
`γ_{rk}^\star(G) - k ≤ γ_{rk}^\star(G') ≤ γ_{rk}^\star(G) + 1`. -/
theorem middleRainbowDomNumber_sup_edge_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (k : ℕ)
    [Fintype (G ⊔ fromEdgeSet {s(u, v)}).edgeSet] :
    middleRainbowDomNumber G k - k ≤
        middleRainbowDomNumber (G ⊔ fromEdgeSet {s(u, v)}) k ∧
      middleRainbowDomNumber (G ⊔ fromEdgeSet {s(u, v)}) k ≤
        middleRainbowDomNumber G k + 1 := by
  classical
  let G' := G ⊔ fromEdgeSet {s(u, v)}
  have hG_le : G ≤ G' := le_sup_left
  have hs_mem : s(u, v) ∈ G'.edgeSet := by
    rw [mem_edgeSet]
    exact Or.inr ⟨rfl, hne⟩
  let e₀ : G'.edgeSet := ⟨s(u, v), hs_mem⟩
  let liftE : G.edgeSet → G'.edgeSet := fun e ↦ ⟨e.1, edgeSet_mono hG_le e.2⟩
  have hlift_inj : Function.Injective liftE := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : G'.edgeSet → Sym2 V) h)
  have h_ne_e₀ : ∀ e : G.edgeSet, liftE e ≠ e₀ := fun e heq ↦ by
    have hval : e.1 = s(u, v) := congrArg (Subtype.val : G'.edgeSet → Sym2 V) heq
    have hadj : G.Adj u v := G.mem_edgeSet.mp (hval ▸ e.2)
    exact hnadj hadj
  have h_mem_or : ∀ e : G'.edgeSet, e = e₀ ∨ ∃ e' : G.edgeSet, liftE e' = e := fun e ↦ by
    by_cases he : e = e₀
    · exact Or.inl he
    · refine Or.inr ⟨⟨e.1, ?_⟩, rfl⟩
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with | _ a b =>
      rw [mem_edgeSet] at hs ⊢
      rcases hs with hG | hF
      · exact hG
      · exfalso
        exact he (Subtype.ext hF.1)
  let unliftE : ∀ e : G'.edgeSet, e ≠ e₀ → G.edgeSet := fun e hne' ↦
    ⟨e.1, by
      rcases h_mem_or e with rfl | ⟨e', he'⟩
      · exact absurd rfl hne'
      · exact he' ▸ e'.2⟩
  have hlift_unlift : ∀ (e : G'.edgeSet) (h : e ≠ e₀), liftE (unliftE e h) = e := fun _ _ ↦
    Subtype.ext rfl
  have hunlift_lift : ∀ (e : G.edgeSet) (h : liftE e ≠ e₀), unliftE (liftE e) h = e := fun _ _ ↦
    Subtype.ext rfl
  have hsum_split : ∀ (φ : G'.edgeSet → ℕ),
      ∑ e : G'.edgeSet, φ e = φ e₀ + ∑ e : G.edgeSet, φ (liftE e) := fun φ ↦ by
    rw [← Finset.add_sum_erase Finset.univ φ (Finset.mem_univ e₀),
      ← Finset.sum_coe_sort (Finset.univ.erase e₀)]
    congr 1
    let eqv : G.edgeSet ≃ (Finset.univ.erase e₀ : Finset G'.edgeSet) :=
      { toFun := fun e ↦ ⟨liftE e, Finset.mem_erase.mpr ⟨h_ne_e₀ e, Finset.mem_univ _⟩⟩
        invFun := fun e ↦ unliftE e.1 (Finset.mem_erase.mp e.2).1
        left_inv := fun e ↦ Subtype.ext rfl
        right_inv := fun e ↦ Subtype.ext rfl }
    exact (Fintype.sum_equiv eqv (fun e ↦ φ (liftE e)) (fun e ↦ φ e.1) fun _ ↦ rfl).symm
  constructor
  · by_cases hk : k = 0
    · subst hk; simp
    · obtain ⟨f, hf, hw⟩ := exists_isMiddleRainbowDomFun_weight_eq G' k
      by_cases hfe₀ : f (Sum.inr e₀) = ∅
      · let g : V ⊕ G.edgeSet → Finset (Fin k) := fun
          | Sum.inl w => f (Sum.inl w)
          | Sum.inr e => f (Sum.inr (liftE e))
        have hg : IsMiddleRainbowDomFun G k g := by
          rw [isMiddleRainbowDomFun_iff]
          refine ⟨fun w hgw c ↦ ?_, fun e hge c ↦ ?_⟩
          · obtain ⟨x, hx, hcx⟩ :=
              ((isMiddleRainbowDomFun_iff_middleGraph G' k f).mp hf) (Sum.inl w) hgw c
            cases x with
            | inl z => exact False.elim ((middleGraph_adj_inl_inl _ _ _).mp hx)
            | inr e' =>
              have hne' : e' ≠ e₀ := by
                intro heq
                rw [heq, hfe₀] at hcx
                exact Finset.notMem_empty c hcx
              refine ⟨unliftE e' hne', (middleGraph_adj_inl_inr _ _ _).mp hx, hcx⟩
          · rcases ((isMiddleRainbowDomFun_iff_middleGraph G' k f).mp hf) (Sum.inr (liftE e))
                hge c with ⟨x, hx, hcx⟩
            cases x with
            | inl z => exact Or.inl ⟨z, (middleGraph_adj_inr_inl _ _ _).mp hx, hcx⟩
            | inr e' =>
              have hne' : e' ≠ e₀ := by
                intro heq
                rw [heq, hfe₀] at hcx
                exact Finset.notMem_empty c hcx
              obtain ⟨hne_ee', z, hz₁, hz₂⟩ := (middleGraph_adj_inr_inr _ _ _).mp hx
              exact Or.inr ⟨unliftE e' hne', fun heq ↦ hne_ee' (by
                have := congrArg liftE heq
                rw [hlift_unlift e' hne'] at this
                exact this.symm), ⟨z, hz₁, hz₂⟩, hcx⟩
        have hwg : middleRainbowDomWeight g = middleRainbowDomWeight f := by
          rw [middleRainbowDomWeight_eq_add, middleRainbowDomWeight_eq_add, hsum_split]
          have h0 : (f (Sum.inr e₀)).card = 0 := Finset.card_eq_zero.mpr hfe₀
          have he_sum : ∑ e : G.edgeSet, (g (Sum.inr e)).card =
              ∑ e : G.edgeSet, (f (Sum.inr (liftE e))).card := rfl
          rw [h0, zero_add, he_sum]
        have hle := (middleRainbowDomNumber_le_of_isMiddleRainbowDomFun hg).trans_eq hwg
        rw [hw] at hle
        dsimp only [G'] at hle
        omega
      · let g : V ⊕ G.edgeSet → Finset (Fin k) := fun
          | Sum.inl w => if w = u ∨ w = v then f (Sum.inl w) ∪ f (Sum.inr e₀) else f (Sum.inl w)
          | Sum.inr e => f (Sum.inr (liftE e))
        have hg : IsMiddleRainbowDomFun G k g := by
          rw [isMiddleRainbowDomFun_iff]
          refine ⟨fun w hgw c ↦ ?_, fun e hge c ↦ ?_⟩
          · have hfw0 : f (Sum.inl w) = ∅ := by
              by_cases hw : w = u ∨ w = v
              · simp only [g, hw, ↓reduceIte, Finset.union_eq_empty] at hgw
                exact hgw.1
              · simp only [g, hw, ↓reduceIte] at hgw
                exact hgw
            have hnot_uv : ¬ (w = u ∨ w = v) := by
              intro hw
              simp [g, hw, hfe₀] at hgw
            obtain ⟨x, hx, hcx⟩ :=
              ((isMiddleRainbowDomFun_iff_middleGraph G' k f).mp hf) (Sum.inl w) hfw0 c
            cases x with
            | inl z => exact False.elim ((middleGraph_adj_inl_inl _ _ _).mp hx)
            | inr e' =>
              have hwe' : w ∈ (e' : Sym2 V) := (middleGraph_adj_inl_inr _ _ _).mp hx
              have hne' : e' ≠ e₀ := by
                intro heq
                rw [heq] at hwe'
                exact hnot_uv (by simpa [e₀, Sym2.mem_iff] using hwe')
              exact ⟨unliftE e' hne', hwe', hcx⟩
          · rcases ((isMiddleRainbowDomFun_iff_middleGraph G' k f).mp hf) (Sum.inr (liftE e))
                hge c with ⟨x, hx, hcx⟩
            cases x with
            | inl z =>
              refine Or.inl ⟨z, (middleGraph_adj_inr_inl _ _ _).mp hx, ?_⟩
              by_cases hz : z = u ∨ z = v <;> simp [g, hz, hcx]
            | inr e' =>
              obtain ⟨hne_ee', z, hz₁, hz₂⟩ := (middleGraph_adj_inr_inr _ _ _).mp hx
              by_cases he' : e' = e₀
              · subst he'
                have hz_uv : z = u ∨ z = v := by simpa [e₀, Sym2.mem_iff] using hz₂
                exact Or.inl ⟨z, hz₁, by simp [g, hz_uv, hcx]⟩
              · exact Or.inr ⟨unliftE e' he', fun heq ↦ hne_ee' (by
                  have := congrArg liftE heq
                  rw [hlift_unlift e' he'] at this
                  exact this.symm), ⟨z, hz₁, hz₂⟩, hcx⟩
        have hwg : middleRainbowDomWeight g ≤
            middleRainbowDomWeight f + (f (Sum.inr e₀)).card := by
          rw [middleRainbowDomWeight_eq_add, middleRainbowDomWeight_eq_add, hsum_split]
          have hv_le : ∑ w : V, (g (Sum.inl w)).card ≤
              ∑ w : V, (f (Sum.inl w)).card + 2 * (f (Sum.inr e₀)).card := by
            have hadd : ∑ w : V, (g (Sum.inl w)).card ≤
                ∑ w : V, ((f (Sum.inl w)).card +
                  if w = u ∨ w = v then (f (Sum.inr e₀)).card else 0) := by
              refine Finset.sum_le_sum fun w _ ↦ ?_
              by_cases hwuv : w = u ∨ w = v
              · simp only [g, hwuv, ↓reduceIte]
                exact Finset.card_union_le _ _
              · simp [g, hwuv]
            have hconst : ∑ w : V, (if w = u ∨ w = v then (f (Sum.inr e₀)).card else 0) =
                2 * (f (Sum.inr e₀)).card := by
              rw [← Finset.sum_filter (p := fun w : V ↦ w = u ∨ w = v)]
              have hfilt : (Finset.univ.filter fun w : V ↦ w = u ∨ w = v) = {u, v} := by
                ext w; simp
              rw [hfilt, Finset.sum_pair hne]
              omega
            rw [Finset.sum_add_distrib, hconst] at hadd
            exact hadd
          have he_eq : ∑ e : G.edgeSet, (g (Sum.inr e)).card =
              ∑ e : G.edgeSet, (f (Sum.inr (liftE e))).card := rfl
          omega
        have hcard_le : (f (Sum.inr e₀)).card ≤ k := by
          simpa using (f (Sum.inr e₀)).card_le_univ
        have hle := (middleRainbowDomNumber_le_of_isMiddleRainbowDomFun hg).trans hwg
        rw [hw] at hle
        dsimp only [G'] at hle
        omega
  · by_cases hk : k = 0
    · subst hk; simp
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      obtain ⟨f, hf, hw⟩ := exists_isMiddleRainbowDomFun_weight_eq G k
      let c₀ : Fin k := ⟨0, hkpos⟩
      let g : V ⊕ G'.edgeSet → Finset (Fin k) := fun
        | Sum.inl w => f (Sum.inl w)
        | Sum.inr e => if h : e = e₀ then {c₀} else f (Sum.inr (unliftE e h))
      have hg : IsMiddleRainbowDomFun G' k g := by
        rw [isMiddleRainbowDomFun_iff]
        refine ⟨fun w hgw c ↦ ?_, fun e hge c ↦ ?_⟩
        · obtain ⟨e', hwe', hce'⟩ := (isMiddleRainbowDomFun_iff G k f).mp hf |>.1 w hgw c
          refine ⟨liftE e', hwe', ?_⟩
          simp [g, h_ne_e₀ e', hunlift_lift, hce']
        · by_cases he : e = e₀
          · subst he
            simp only [g, ↓reduceDIte] at hge
            exact absurd hge (Finset.singleton_ne_empty c₀)
          · simp only [g, he, ↓reduceDIte] at hge
            rcases (isMiddleRainbowDomFun_iff G k f).mp hf |>.2 (unliftE e he) hge c with
              ⟨w, hwe, hcw⟩ | ⟨e', hne', ⟨w, hwe, hwe'⟩, hce'⟩
            · exact Or.inl ⟨w, hwe, hcw⟩
            · refine Or.inr ⟨liftE e', fun heq ↦ hne' (by
                have := congrArg (fun x : G'.edgeSet ↦ x.1) heq
                exact Subtype.ext this), ⟨w, hwe, hwe'⟩, ?_⟩
              simp [g, h_ne_e₀ e', hunlift_lift, hce']
      have hwg : middleRainbowDomWeight g = middleRainbowDomWeight f + 1 := by
        rw [middleRainbowDomWeight_eq_add, middleRainbowDomWeight_eq_add, hsum_split]
        have hv_eq : ∑ w : V, (g (Sum.inl w)).card = ∑ w : V, (f (Sum.inl w)).card := rfl
        have he₀ : (g (Sum.inr e₀)).card = 1 := by simp [g]
        have hrest : ∑ e : G.edgeSet, (g (Sum.inr (liftE e))).card =
            ∑ e : G.edgeSet, (f (Sum.inr e)).card := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          simp [g, h_ne_e₀ e, hunlift_lift]
        rw [hv_eq, he₀, hrest]
        omega
      exact (middleRainbowDomNumber_le_of_isMiddleRainbowDomFun hg).trans_eq
        (hwg.trans (congrArg (· + 1) hw))

/-- Edge deletion (`thm:add-edge12`(ii)): for any edge `e : G.edgeSet`, letting
`G' = G.deleteEdges {(e : Sym2 V)}`, we have
`γ_{rk}^\star(G) - 1 ≤ γ_{rk}^\star(G') ≤ γ_{rk}^\star(G) + k`. -/
theorem middleRainbowDomNumber_deleteEdges_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (e : G.edgeSet) (k : ℕ)
    [Fintype (G.deleteEdges {(e : Sym2 V)}).edgeSet] :
    middleRainbowDomNumber G k - 1 ≤
        middleRainbowDomNumber (G.deleteEdges {(e : Sym2 V)}) k ∧
      middleRainbowDomNumber (G.deleteEdges {(e : Sym2 V)}) k ≤
        middleRainbowDomNumber G k + k := by
  classical
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := G.mem_edgeSet.mp hs
  have hne : u ≠ v := G.ne_of_adj huv
  let H := G.deleteEdges {s(u, v)}
  have hnadj : ¬ H.Adj u v := by simp [H, deleteEdges_adj]
  have hsup : H ⊔ fromEdgeSet {s(u, v)} = G := by
    ext a b
    simp only [sup_adj, H, deleteEdges_adj, Set.mem_singleton_iff, fromEdgeSet_adj]
    constructor
    · rintro (⟨hab, _⟩ | ⟨hsab, habne⟩)
      · exact hab
      · rw [Sym2.eq_iff] at hsab
        rcases hsab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv
        · exact huv.symm
    · intro hab
      by_cases hsab : s(a, b) = s(u, v)
      · exact Or.inr ⟨hsab, G.ne_of_adj hab⟩
      · exact Or.inl ⟨hab, hsab⟩
  have hbounds := middleRainbowDomNumber_sup_edge_bounds H hne hnadj k
  have heq : middleRainbowDomNumber (H ⊔ fromEdgeSet {s(u, v)}) k =
      middleRainbowDomNumber G k := by
    refine Iso.middleRainbowDomNumber_eq ?_ k
    exact isoOfEq hsup
  rw [heq] at hbounds
  have hH : middleRainbowDomNumber H k =
      middleRainbowDomNumber (G.deleteEdges {((⟨s(u, v), hs⟩ : G.edgeSet) : Sym2 V)}) k :=
    Iso.middleRainbowDomNumber_eq (isoOfEq rfl) k
  rw [hH] at hbounds
  omega

end EdgePerturbation

end Papers.arxiv_2011_08635

end
