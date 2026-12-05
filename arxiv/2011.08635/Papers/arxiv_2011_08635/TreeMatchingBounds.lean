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

public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2011_08635.Defs

import PaperLib.Combinatorics.Caterpillar.Basic
import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Lower and Upper Matching-Number Bounds for Trees (`arXiv:2011.08635v1`, Section 4)

This module formalizes Section 4 of Kijung Kim's paper *"On $k$-rainbow domination in middle
graphs"* (`arXiv:2011.08635v1`) inside `namespace Papers.arxiv_2011_08635`:

- Theorem (`thm:simple-upper`): $\gamma_{r3}^\star(G) \le |V(G)| + \alpha'(G)$ for every finite
  simple graph $G$ (and in particular every finite tree $T$).
- Lemma (`lem:sum`): for any path $u - v - w$ with $\deg_G(v) = 2$, $\deg_G(w) = 1$, and
  $u \ne w$, every middle $3$-rainbow dominating function $f$ satisfies
  $|f(uv)| + |f(v)| + |f(vw)| + |f(w)| \ge 3$.
- Theorem (`thm:trees`): $5 \alpha'(T) \le 2 \gamma_{r3}^\star(T)$
  (i.e., $\gamma_{r3}^\star(T) \ge \frac{5\alpha'(T)}{2}$) for every finite tree $T$.

## Main declarations

- `Papers.arxiv_2011_08635.middleRainbowDomNumber_three_le_card_add_matchingNumber`
- `Papers.arxiv_2011_08635.three_le_card_path_end_of_isMiddleRainbowDomFun`
- `Papers.arxiv_2011_08635.five_mul_matchingNumber_le_two_mul_middleRainbowDomNumber_of_isTree`

## Source correspondence

- `main.tex` (`arXiv:2011.08635v1`), Section 4 (lines 882–1130).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_08635

open SimpleGraph Finset

section SharedHelpers

private lemma edgeVert_eq_inr {V : Type*} (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    edgeVert G h = Sum.inr ⟨s(u, v), h⟩ := by
  have hadj_u : G.middleGraph.Adj (Sum.inl u) (edgeVert G h) :=
    (middleGraph_adj_inl_edgeVert G u h).mpr (Or.inl rfl)
  cases hev : edgeVert G h with
  | inl z =>
    rw [hev] at hadj_u
    exact False.elim ((middleGraph_adj_inl_inl G u z).mp hadj_u)
  | inr e =>
    refine congrArg Sum.inr (Subtype.ext (Sym2.ext fun x ↦ ?_))
    rw [← middleGraph_adj_inl_inr G x e, ← hev, middleGraph_adj_inl_edgeVert, Sym2.mem_iff]

end SharedHelpers

/-! ### 1. Upper Bound in Terms of Order and Matching Number (`thm:simple-upper`) -/

section SimpleUpper

/-- Upper bound in terms of order and matching number (`thm:simple-upper`): for every finite
simple graph $G$ (and in particular every tree $T$),
$\gamma_{r3}^\star(G) \le |V(G)| + \alpha'(G)$. -/
theorem middleRainbowDomNumber_three_le_card_add_matchingNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    middleRainbowDomNumber G 3 ≤ Fintype.card V + G.matchingNumber := by
  classical
  set k := G.matchingNumber
  obtain ⟨uMap, vMap, hu_inj, hv_inj, huv_ne, hadj⟩ :=
    cliqueUnion_two_isContained_iff.mp G.cliqueUnion_two_isContained_matchingNumber
  let S : Finset V := Finset.univ.image uMap ∪ Finset.univ.image vMap
  have hdisj_S : Disjoint (Finset.univ.image uMap) (Finset.univ.image vMap) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, -, hEq⟩
    exact huv_ne i j hEq.symm
  have hS_card : S.card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj_S, Finset.card_image_of_injective _ hu_inj,
      Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
    omega
  have h2k_le : 2 * k ≤ Fintype.card V := hS_card.symm.trans_le (Finset.card_le_univ S)
  let U : Finset V := Finset.univ \ S
  have hU_card : U.card = Fintype.card V - 2 * k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS_card]
  let eMap : Fin k → G.edgeSet := fun i ↦ ⟨s(uMap i, vMap i), hadj i⟩
  have heMap_inj : Function.Injective eMap := fun i j hij ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hu_inj h1
    · exact absurd h1 (huv_ne i j)
  let ME : Finset G.edgeSet := Finset.univ.image eMap
  have hME_card : ME.card = k := by
    rw [Finset.card_image_of_injective _ heMap_inj, Finset.card_univ, Fintype.card_fin]
  have hedge_sat : ∀ {a b : V}, G.Adj a b → a ∈ S ∨ b ∈ S := by
    intro a b hab
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨haS, hbS⟩
    have ha_u : ∀ i, uMap i ≠ a := fun i h ↦
      haS (Finset.mem_union_left _ (h ▸ Finset.mem_image_of_mem uMap (Finset.mem_univ i)))
    have ha_v : ∀ i, vMap i ≠ a := fun i h ↦
      haS (Finset.mem_union_right _ (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ i)))
    have hb_u : ∀ i, uMap i ≠ b := fun i h ↦
      hbS (Finset.mem_union_left _ (h ▸ Finset.mem_image_of_mem uMap (Finset.mem_univ i)))
    have hb_v : ∀ i, vMap i ≠ b := fun i h ↦
      hbS (Finset.mem_union_right _ (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ i)))
    let u' : Fin (k + 1) → V := Fin.lastCases a uMap
    let v' : Fin (k + 1) → V := Fin.lastCases b vMap
    have hu'_inj : Function.Injective u' := fun i j hij ↦ by
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j => exact absurd (by simpa [u'] using hij.symm) (ha_u j)
      | cast i =>
        induction j using Fin.lastCases with
        | last => exact absurd (by simpa [u'] using hij) (ha_u i)
        | cast j => exact congrArg Fin.castSucc (hu_inj (by simpa [u'] using hij))
    have hv'_inj : Function.Injective v' := fun i j hij ↦ by
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j => exact absurd (by simpa [v'] using hij.symm) (hb_v j)
      | cast i =>
        induction j using Fin.lastCases with
        | last => exact absurd (by simpa [v'] using hij) (hb_v i)
        | cast j => exact congrArg Fin.castSucc (hv_inj (by simpa [v'] using hij))
    have huv'_ne : ∀ i j, u' i ≠ v' j := fun i j ↦ by
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => simpa [u', v'] using hab.ne
        | cast j => simpa [u', v'] using (ha_v j).symm
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa [u', v'] using hb_u i
        | cast j => simpa [u', v'] using huv_ne i j
    have hadj' : ∀ i, G.Adj (u' i) (v' i) := fun i ↦ by
      induction i using Fin.lastCases with
      | last => simpa [u', v'] using hab
      | cast i => simpa [u', v'] using hadj i
    have hle : k + 1 ≤ k := le_matchingNumber_iff.mpr
      (cliqueUnion_two_isContained_iff.mpr ⟨u', v', hu'_inj, hv'_inj, huv'_ne, hadj'⟩)
    omega
  have hmem_S : ∀ {w : V}, w ∈ S → ∃ i : Fin k, w ∈ (eMap i : Sym2 V) := fun hw ↦ by
    rcases Finset.mem_union.mp hw with hw | hw <;> rcases Finset.mem_image.mp hw with ⟨i, -, rfl⟩
    · exact ⟨i, Sym2.mem_mk_left _ _⟩
    · exact ⟨i, Sym2.mem_mk_right _ _⟩
  let g : V ⊕ G.edgeSet → Finset (Fin 3) := fun
    | Sum.inl v => if v ∈ U then {0} else ∅
    | Sum.inr e => if e ∈ ME then Finset.univ else ∅
  have hg : IsMiddleRainbowDomFun G 3 g := by
    rw [isMiddleRainbowDomFun_iff]
    refine ⟨fun v hv c ↦ ?_, fun e he c ↦ ?_⟩
    · have hvU : v ∉ U := fun hmem ↦ by simp [g, hmem] at hv
      have hvS : v ∈ S := by
        by_contra hnot
        exact hvU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
      obtain ⟨i, hvi⟩ := hmem_S hvS
      have hiME : eMap i ∈ ME := Finset.mem_image_of_mem eMap (Finset.mem_univ i)
      exact ⟨eMap i, hvi, by simp [g, hiME]⟩
    · have heME : e ∉ ME := fun hmem ↦ by
        simp only [g, hmem, ↓reduceIte] at he
        exact Finset.univ_nonempty.ne_empty he
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with | _ a b =>
      rcases hedge_sat hs with haS | hbS
      · obtain ⟨i, hai⟩ := hmem_S haS
        have hiME : eMap i ∈ ME := Finset.mem_image_of_mem eMap (Finset.mem_univ i)
        exact Or.inr ⟨eMap i, fun hEq ↦ heME (hEq ▸ hiME),
          ⟨a, Sym2.mem_mk_left a b, hai⟩, by simp [g, hiME]⟩
      · obtain ⟨i, hbi⟩ := hmem_S hbS
        have hiME : eMap i ∈ ME := Finset.mem_image_of_mem eMap (Finset.mem_univ i)
        exact Or.inr ⟨eMap i, fun hEq ↦ heME (hEq ▸ hiME),
          ⟨b, Sym2.mem_mk_right a b, hbi⟩, by simp [g, hiME]⟩
  have hw : middleRainbowDomWeight g = Fintype.card V + k := by
    rw [middleRainbowDomWeight_eq_add]
    have hv_sum : ∑ v : V, (g (Sum.inl v)).card = U.card := by
      calc
        ∑ v : V, (g (Sum.inl v)).card = ∑ v : V, (if v ∈ U then 1 else 0) :=
          Finset.sum_congr rfl fun v _ ↦ by by_cases h : v ∈ U <;> simp [g, h]
        _ = (Finset.univ.filter (· ∈ U)).card := (Finset.card_filter _ _).symm
        _ = U.card := by congr 1; ext v; simp
    have he_sum : ∑ e : G.edgeSet, (g (Sum.inr e)).card = 3 * ME.card := by
      calc
        ∑ e : G.edgeSet, (g (Sum.inr e)).card = ∑ e : G.edgeSet, (if e ∈ ME then 3 else 0) :=
          Finset.sum_congr rfl fun e _ ↦ by by_cases h : e ∈ ME <;> simp [g, h]
        _ = ∑ _e ∈ ME, 3 := by rw [← Finset.sum_filter]; congr 1; ext e; simp
        _ = 3 * ME.card := by rw [Finset.sum_const, smul_eq_mul]; omega
    rw [hv_sum, he_sum, hU_card, hME_card]
    omega
  exact (middleRainbowDomNumber_le_of_isMiddleRainbowDomFun hg).trans_eq hw

end SimpleUpper

/-! ### 2. Local Path-End Weight Bound (`lem:sum`) -/

section PathEndLemma

/-- Local path-end weight bound (`lem:sum`): if $u, v, w$ form a path $u - v - w$ in a graph $G$
with $\deg_G(v) = 2$ and $\deg_G(w) = 1$ (and $u \ne w$), then for every middle $3$-rainbow
dominating function $f$ on $G$, $|f(uv)| + |f(v)| + |f(vw)| + |f(w)| \ge 3$. -/
theorem three_le_card_path_end_of_isMiddleRainbowDomFun {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : u ≠ w)
    (hdegv : G.degree v = 2) (hdegw : G.degree w = 1)
    {f : V ⊕ G.edgeSet → Finset (Fin 3)} (hf : IsMiddleRainbowDomFun G 3 f) :
    3 ≤ (f (edgeVert G huv)).card + (f (Sum.inl v)).card +
        (f (edgeVert G hvw)).card + (f (Sum.inl w)).card := by
  classical
  have hw_leaf : G.IsLeaf w := isLeaf_iff_degree_eq_one.mpr hdegw
  have hw_inc : ∀ e : G.edgeSet, w ∈ (e : Sym2 V) → Sum.inr e = edgeVert G hvw := by
    rintro ⟨s, hs⟩ hw_mem
    induction s using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := hs
    simp only [Sym2.mem_iff] at hw_mem
    rcases hw_mem with hwa | hwb
    · subst a
      have hbv : b = v := hw_leaf.eq_of_adj hab hvw.symm
      subst b
      exact (edgeVert_eq_inr G hab).symm.trans (edgeVert_symm G hvw)
    · subst b
      have hav : a = v := hw_leaf.eq_of_adj hab.symm hvw.symm
      subst a
      exact (edgeVert_eq_inr G hvw).symm
  have hv_nbr : ∀ x : V, G.Adj v x → x = u ∨ x = w := by
    have hsub : ({u, w} : Finset V) ⊆ G.neighborFinset v := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzu | hzw
      · subst z; exact (G.mem_neighborFinset v u).mpr huv.symm
      · subst z; exact (G.mem_neighborFinset v w).mpr hvw
    have heq : ({u, w} : Finset V) = G.neighborFinset v :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [G.card_neighborFinset_eq_degree, hdegv, Finset.card_pair huw])
    intro x hvx
    have hx_mem : x ∈ ({u, w} : Finset V) := heq.symm ▸ (G.mem_neighborFinset v x).mpr hvx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx_mem
  have hv_inc : ∀ e : G.edgeSet, v ∈ (e : Sym2 V) →
      Sum.inr e = edgeVert G huv ∨ Sum.inr e = edgeVert G hvw := by
    rintro ⟨s, hs⟩ hv_mem
    induction s using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := hs
    simp only [Sym2.mem_iff] at hv_mem
    rcases hv_mem with hva | hvb
    · subst a
      rcases hv_nbr b hab with hbu | hbw
      · subst b; exact Or.inl ((edgeVert_eq_inr G hab).symm.trans (edgeVert_symm G huv))
      · subst b; exact Or.inr (edgeVert_eq_inr G hvw).symm
    · subst b
      rcases hv_nbr a hab.symm with hau | haw
      · subst a; exact Or.inl (edgeVert_eq_inr G huv).symm
      · subst a; exact Or.inr ((edgeVert_eq_inr G hab).symm.trans (edgeVert_symm G hvw))
  rcases (isMiddleRainbowDomFun_iff G 3 f).mp hf with ⟨hf_vert, hf_edge⟩
  by_cases hw0 : f (Sum.inl w) = ∅
  · have huniv : (Finset.univ : Finset (Fin 3)) ⊆ f (edgeVert G hvw) := fun c _ ↦ by
      obtain ⟨e, hwe, hce⟩ := hf_vert w hw0 c
      rwa [← hw_inc e hwe]
    have h3 : 3 ≤ (f (edgeVert G hvw)).card := by simpa using Finset.card_le_card huniv
    omega
  · by_cases hvw0 : f (edgeVert G hvw) = ∅
    · have hvw0_inr : f (Sum.inr ⟨s(v, w), hvw⟩) = ∅ := by rwa [← edgeVert_eq_inr G hvw]
      have huniv : (Finset.univ : Finset (Fin 3)) ⊆
          f (edgeVert G huv) ∪ f (Sum.inl v) ∪ f (Sum.inl w) := by
        intro c _
        rcases hf_edge ⟨s(v, w), hvw⟩ hvw0_inr c with
          ⟨z, hz, hcz⟩ | ⟨e', hne, ⟨z, hz, hze'⟩, hce'⟩
        · simp only [Sym2.mem_iff] at hz
          rcases hz with hzv | hzw
          · subst z; exact Finset.mem_union_left _ (Finset.mem_union_right _ hcz)
          · subst z; exact Finset.mem_union_right _ hcz
        · simp only [Sym2.mem_iff] at hz
          rcases hz with hzv | hzw
          · subst z
            rcases hv_inc e' hze' with heq | heq
            · rw [heq] at hce'
              exact Finset.mem_union_left _ (Finset.mem_union_left _ hce')
            · rw [edgeVert_eq_inr G hvw] at heq
              exact absurd (Sum.inr.inj heq) hne
          · subst z
            have heq := hw_inc e' hze'
            rw [edgeVert_eq_inr G hvw] at heq
            exact absurd (Sum.inr.inj heq) hne
      have hcard : 3 ≤ (f (edgeVert G huv) ∪ f (Sum.inl v) ∪ f (Sum.inl w)).card := by
        simpa using Finset.card_le_card huniv
      have hsub1 := Finset.card_union_le (f (edgeVert G huv) ∪ f (Sum.inl v)) (f (Sum.inl w))
      have hsub2 := Finset.card_union_le (f (edgeVert G huv)) (f (Sum.inl v))
      omega
    · by_cases hv0 : f (Sum.inl v) = ∅
      · have huniv : (Finset.univ : Finset (Fin 3)) ⊆
            f (edgeVert G huv) ∪ f (edgeVert G hvw) := fun c _ ↦ by
          obtain ⟨e, hve, hce⟩ := hf_vert v hv0 c
          rcases hv_inc e hve with heq | heq <;> rw [heq] at hce
          · exact Finset.mem_union_left _ hce
          · exact Finset.mem_union_right _ hce
        have hcard : 3 ≤ (f (edgeVert G huv) ∪ f (edgeVert G hvw)).card := by
          simpa using Finset.card_le_card huniv
        have hsub := Finset.card_union_le (f (edgeVert G huv)) (f (edgeVert G hvw))
        omega
      · have h1 := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hw0)
        have h2 := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hvw0)
        have h3 := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hv0)
        omega

end PathEndLemma

/-! ### 3. Matching-Number Lower Bound for Trees (`thm:trees`) -/

section TreeLowerBound

private lemma sub_vertexLength_lt_of_mem_childrenFinset {V : Type*} [Fintype V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) {r u c : V}
    (hc_mem : c ∈ hT.childrenFinset r u) :
    Fintype.card V - T.vertexLength r c < Fintype.card V - T.vertexLength r u := by
  classical
  have hc : hT.IsChild r u c := hT.mem_childrenFinset_iff.mp hc_mem
  have hlen : T.vertexLength r c = T.vertexLength r u + 1 := hc.vertexLength_eq
  have hbdd : T.vertexLength r c + 1 ≤ Fintype.card V := by
    rw [← hT.card_ancestorFinset r c]
    exact Finset.card_le_univ _
  omega

private noncomputable def treeIsFree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (r u : V) : Bool :=
  decide (∀ c : {c // c ∈ hT.childrenFinset r u}, treeIsFree hT r c.1 = false)
termination_by Fintype.card V - T.vertexLength r u
decreasing_by
  all_goals exact sub_vertexLength_lt_of_mem_childrenFinset hT (Subtype.prop _)

private lemma treeIsFree_eq_true_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (r u : V) :
    treeIsFree hT r u = true ↔
      ∀ c ∈ hT.childrenFinset r u, treeIsFree hT r c = false := by
  rw [treeIsFree, decide_eq_true_eq, Subtype.forall]

private lemma treeIsFree_eq_false_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (r u : V) :
    treeIsFree hT r u = false ↔
      ∃ c ∈ hT.childrenFinset r u, treeIsFree hT r c = true := by
  rw [Bool.eq_false_iff, Ne, treeIsFree_eq_true_iff]
  push Not
  simp

private noncomputable def sectorFinset {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u : V) : Finset V := by
  classical exact Finset.univ.filter (· ∈ hT.sector r u)

private lemma mem_sectorFinset_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r u x : V} :
    x ∈ sectorFinset hT r u ↔ x ∈ hT.sector r u := by
  classical simp [sectorFinset]

private lemma sectorFinset_root {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    sectorFinset hT r r = Finset.univ := by
  ext x; rw [mem_sectorFinset_iff, hT.sector_root]; simp

private lemma sum_sectorFinset {V : Type*} [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (r u : V) (φ : V → ℕ) :
    ∑ x ∈ sectorFinset hT r u, φ x =
      φ u + ∑ c ∈ hT.childrenFinset r u, ∑ x ∈ sectorFinset hT r c, φ x := by
  classical
  have heq : sectorFinset hT r u =
      insert u ((hT.childrenFinset r u).biUnion (sectorFinset hT r)) := by
    ext x
    simp only [mem_sectorFinset_iff, Finset.mem_insert, Finset.mem_biUnion,
      hT.mem_childrenFinset_iff]
    have hsec := Set.ext_iff.mp (hT.sector_eq_insert_biUnion_children r u) x
    simpa only [Set.mem_insert_iff, Set.mem_iUnion, hT.mem_children_iff, exists_prop] using hsec
  have hnot_mem : u ∉ (hT.childrenFinset r u).biUnion (sectorFinset hT r) := by
    simp only [Finset.mem_biUnion, hT.mem_childrenFinset_iff, mem_sectorFinset_iff]
    rintro ⟨c, hc, huc⟩
    exact hT.notMem_sector_of_isChild hc huc
  have hdisj :
      ((hT.childrenFinset r u : Set V)).PairwiseDisjoint (sectorFinset hT r) := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (sectorFinset hT r c₁) (sectorFinset hT r c₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_sectorFinset_iff] at hx₁ hx₂
    exact Set.disjoint_left.mp
      (hT.disjoint_sector_of_isChild_ne
        (hT.mem_childrenFinset_iff.mp (Finset.mem_coe.mp hc₁))
        (hT.mem_childrenFinset_iff.mp (Finset.mem_coe.mp hc₂)) hne) hx₁ hx₂
  rw [heq, Finset.sum_insert hnot_mem, Finset.sum_biUnion hdisj]

private noncomputable def parentEdgeEquiv {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) : {v : V // v ≠ r} ≃ T.edgeSet := by
  classical
  let toFun : {v : V // v ≠ r} → T.edgeSet := fun v ↦
    ⟨s(hT.treeParent r v.1, v.1), hT.adj_treeParent v.2⟩
  have hinj : Function.Injective toFun := by
    rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hEq
    have hval : s(hT.treeParent r v₁, v₁) = s(hT.treeParent r v₂, v₂) :=
      congrArg Subtype.val hEq
    rcases Sym2.eq_iff.mp hval with ⟨_, hvv⟩ | ⟨hp1, hp2⟩
    · exact Subtype.ext hvv
    · exfalso
      have hlen1 := hT.vertexLength_treeParent_add_one hv₁
      have hlen2 := hT.vertexLength_treeParent_add_one hv₂
      rw [hp1] at hlen1
      rw [← hp2] at hlen2
      omega
  have hsurj : Function.Surjective toFun := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hs with hc | hc
    · refine ⟨⟨b, hc.ne_root⟩, Subtype.ext ?_⟩
      simp [toFun, hT.isAncestor_treeParent_of_isChild hc]
    · refine ⟨⟨a, hc.ne_root⟩, Subtype.ext ?_⟩
      simp [toFun, hT.isAncestor_treeParent_of_isChild hc, Sym2.eq_swap]
  exact Equiv.ofBijective toFun ⟨hinj, hsurj⟩

private noncomputable def parentEdgeWeight {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (f : V ⊕ T.edgeSet → Finset (Fin 3)) (u : V) : ℕ := by
  classical exact if hu : u = r then 0 else (f (edgeVert T (hT.adj_treeParent hu))).card

private lemma parentEdgeWeight_root {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (f : V ⊕ T.edgeSet → Finset (Fin 3)) :
    parentEdgeWeight hT r f r = 0 := by
  classical simp [parentEdgeWeight]

private lemma parentEdgeWeight_of_isChild {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r u c : V} (hc : hT.IsChild r u c)
    (f : V ⊕ T.edgeSet → Finset (Fin 3)) :
    parentEdgeWeight hT r f c = (f (edgeVert T hc.adj)).card := by
  classical
  have hne : c ≠ r := hc.ne_root
  have heq : edgeVert T (hT.adj_treeParent hne) = edgeVert T hc.adj := by
    rw [edgeVert_inj_iff, hT.isAncestor_treeParent_of_isChild hc]
  simp [parentEdgeWeight, hne, heq]

private lemma sum_parentEdgeWeight_eq_sum_edges {V : Type*} [Fintype V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (f : V ⊕ T.edgeSet → Finset (Fin 3)) :
    ∑ u : V, parentEdgeWeight hT r f u = ∑ e : T.edgeSet, (f (Sum.inr e)).card := by
  classical
  have hsplit :
      ∑ u : V, parentEdgeWeight hT r f u =
        parentEdgeWeight hT r f r + ∑ u ∈ Finset.univ.erase r, parentEdgeWeight hT r f u :=
    (Finset.add_sum_erase Finset.univ (parentEdgeWeight hT r f) (Finset.mem_univ r)).symm
  rw [hsplit, parentEdgeWeight_root, zero_add]
  have hsub :
      ∑ u ∈ Finset.univ.erase r, parentEdgeWeight hT r f u =
        ∑ v : {v : V // v ≠ r}, (f (Sum.inr (parentEdgeEquiv hT r v))).card := by
    let eSub : {v : V // v ≠ r} ≃ {v : V // v ∈ Finset.univ.erase r} :=
      { toFun := fun v ↦ ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ v.1⟩⟩
        invFun := fun v ↦ ⟨v.1, (Finset.mem_erase.mp v.2).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Finset.sum_coe_sort (Finset.univ.erase r)]
    refine (Fintype.sum_equiv eSub.symm
      (fun u : {v : V // v ∈ Finset.univ.erase r} ↦ parentEdgeWeight hT r f u.1)
      (fun v : {v : V // v ≠ r} ↦ (f (Sum.inr (parentEdgeEquiv hT r v))).card) fun u ↦ ?_)
    have hu : u.1 ≠ r := (Finset.mem_erase.mp u.2).1
    have hev : Sum.inr (parentEdgeEquiv hT r (eSub.symm u)) =
        edgeVert T (hT.adj_treeParent hu) := by
      rw [edgeVert_eq_inr]
      simp [eSub, parentEdgeEquiv, Equiv.ofBijective]
    simp [parentEdgeWeight, hu, hev]
  rw [hsub]
  exact Fintype.sum_equiv (parentEdgeEquiv hT r) _ (fun e ↦ (f (Sum.inr e)).card) fun _ ↦ rfl

private lemma mem_edge_parent_or_child {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (r w : V) (e : T.edgeSet) (hw : w ∈ (e : Sym2 V)) :
    (∃ hw_ne : w ≠ r, Sum.inr e = edgeVert T (hT.adj_treeParent hw_ne)) ∨
      ∃ d : {d // d ∈ hT.childrenFinset r w},
        Sum.inr e = edgeVert T (hT.mem_childrenFinset_iff.mp d.2).adj := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  have hab : T.Adj a b := hs
  simp only [Sym2.mem_iff] at hw
  have hstep : ∀ z : V, (hz : T.Adj w z) → Sum.inr ⟨s(a, b), hs⟩ = edgeVert T hz →
      (∃ hw_ne : w ≠ r, Sum.inr ⟨s(a, b), hs⟩ = edgeVert T (hT.adj_treeParent hw_ne)) ∨
        ∃ d : {d // d ∈ hT.childrenFinset r w},
          Sum.inr ⟨s(a, b), hs⟩ = edgeVert T (hT.mem_childrenFinset_iff.mp d.2).adj := by
    intro z hz heq
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hz with hchild | hup
    · exact Or.inr ⟨⟨z, hT.mem_childrenFinset_iff.mpr hchild⟩, heq⟩
    · refine Or.inl ⟨hup.ne_root, heq.trans ?_⟩
      rw [edgeVert_inj_iff, hT.isAncestor_treeParent_of_isChild hup]
      exact Sym2.eq_swap
  rcases hw with hwa | hwb
  · subst a
    exact hstep b hab (edgeVert_eq_inr T hab).symm
  · subst b
    exact hstep a hab.symm ((edgeVert_eq_inr T hab).symm.trans (edgeVert_symm T hab).symm)

private noncomputable def childCov {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (r u : V) (f : V ⊕ T.edgeSet → Finset (Fin 3)) : Finset (Fin 3) :=
  f (Sum.inl u) ∪
    (hT.childrenFinset r u).attach.biUnion fun c ↦
      f (edgeVert T (hT.mem_childrenFinset_iff.mp c.2).adj)

private noncomputable def treeBonus {V : Type*} [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (r : V) (f : V ⊕ T.edgeSet → Finset (Fin 3))
    (u : V) : ℕ :=
  if treeIsFree hT r u then
    if parentEdgeWeight hT r f u = 0 ∧ (childCov hT r u f).card ≤ 1 then 2 else 3
  else 0

private lemma three_le_parent_add_children_of_inl_empty {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (r u : V) {f : V ⊕ T.edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun T 3 f) (hu0 : f (Sum.inl u) = ∅) :
    3 ≤ parentEdgeWeight hT r f u +
      ∑ c ∈ hT.childrenFinset r u, parentEdgeWeight hT r f c := by
  classical
  let B₁ : Finset (Fin 3) :=
    if hu : u = r then ∅ else f (edgeVert T (hT.adj_treeParent hu))
  let B₂ : Finset (Fin 3) :=
    (hT.childrenFinset r u).attach.biUnion fun c ↦
      f (edgeVert T (hT.mem_childrenFinset_iff.mp c.2).adj)
  have huniv : (Finset.univ : Finset (Fin 3)) ⊆ B₁ ∪ B₂ := by
    intro col _
    obtain ⟨e, hue, hcol⟩ := (isMiddleRainbowDomFun_iff T 3 f).mp hf |>.1 u hu0 col
    rcases mem_edge_parent_or_child hT r u e hue with ⟨hu_ne, heq⟩ | ⟨d, heq⟩
    · rw [heq] at hcol
      exact Finset.mem_union_left _ (by simpa [B₁, hu_ne] using hcol)
    · rw [heq] at hcol
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨d, Finset.mem_attach _ d, hcol⟩)
  have hB₁ : B₁.card = parentEdgeWeight hT r f u := by
    by_cases hu : u = r <;> simp [B₁, parentEdgeWeight, hu]
  have hB₂ : B₂.card ≤ ∑ c ∈ hT.childrenFinset r u, parentEdgeWeight hT r f c := by
    calc
      B₂.card ≤ ∑ c ∈ (hT.childrenFinset r u).attach,
          (f (edgeVert T (hT.mem_childrenFinset_iff.mp c.2).adj)).card :=
        Finset.card_biUnion_le
      _ = ∑ c ∈ (hT.childrenFinset r u).attach, parentEdgeWeight hT r f c.1 :=
        Finset.sum_congr rfl fun c _ ↦
          (parentEdgeWeight_of_isChild hT (hT.mem_childrenFinset_iff.mp c.2) f).symm
      _ = ∑ c ∈ hT.childrenFinset r u, parentEdgeWeight hT r f c := Finset.sum_attach _ _
  have hcard : 3 ≤ (B₁ ∪ B₂).card := by simpa using Finset.card_le_card huniv
  have hunion := Finset.card_union_le B₁ B₂
  omega

private lemma three_le_of_child_parentEdgeWeight_zero {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (r u : V) {c₀ : V}
    (hc₀_mem : c₀ ∈ hT.childrenFinset r u) {f : V ⊕ T.edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun T 3 f) (hc₀_zero : parentEdgeWeight hT r f c₀ = 0) :
    3 ≤ (f (Sum.inl u)).card + (childCov hT r c₀ f).card + parentEdgeWeight hT r f u +
      ∑ c ∈ (hT.childrenFinset r u).erase c₀, parentEdgeWeight hT r f c := by
  classical
  have hc₀ : hT.IsChild r u c₀ := hT.mem_childrenFinset_iff.mp hc₀_mem
  let e₀ : T.edgeSet := ⟨s(u, c₀), hc₀.adj⟩
  have hf_ec₀ : f (Sum.inr e₀) = ∅ := by
    rw [parentEdgeWeight_of_isChild hT hc₀ f, edgeVert_eq_inr, Finset.card_eq_zero] at hc₀_zero
    exact hc₀_zero
  let A₃ : Finset (Fin 3) :=
    if hu : u = r then ∅ else f (edgeVert T (hT.adj_treeParent hu))
  let A₄ : Finset (Fin 3) :=
    ((hT.childrenFinset r u).erase c₀).attach.biUnion fun c ↦
      f (edgeVert T (hT.mem_childrenFinset_iff.mp (Finset.mem_of_mem_erase c.2)).adj)
  have huniv : (Finset.univ : Finset (Fin 3)) ⊆
      f (Sum.inl u) ∪ childCov hT r c₀ f ∪ A₃ ∪ A₄ := by
    intro col _
    rcases (isMiddleRainbowDomFun_iff T 3 f).mp hf |>.2 e₀ hf_ec₀ col with
      ⟨z, hz, hcol⟩ | ⟨e', hne, ⟨z, hz, hze'⟩, hcol⟩
    · simp only [e₀, Sym2.mem_iff] at hz
      rcases hz with hzu | hzc
      · subst z
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hcol))
      · subst z
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_union_left _ hcol)))
    · simp only [e₀, Sym2.mem_iff] at hz
      rcases hz with hzu | hzc
      · subst z
        rcases mem_edge_parent_or_child hT r u e' hze' with ⟨hu_ne, heq⟩ | ⟨d, heq⟩
        · rw [heq] at hcol
          exact Finset.mem_union_left _
            (Finset.mem_union_right _ (by simpa [A₃, hu_ne] using hcol))
        · have hdc₀ : d.1 ≠ c₀ := fun hd ↦ by
            apply hne; apply Sum.inr.inj; rw [heq, edgeVert_eq_inr]
            exact congrArg Sum.inr (Subtype.ext (by simp [e₀, hd]))
          have hd_er : d.1 ∈ (hT.childrenFinset r u).erase c₀ :=
            Finset.mem_erase.mpr ⟨hdc₀, d.2⟩
          rw [heq] at hcol
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨⟨d.1, hd_er⟩, Finset.mem_attach _ _, hcol⟩)
      · subst z
        rcases mem_edge_parent_or_child hT r c₀ e' hze' with ⟨hc₀_ne, heq⟩ | ⟨d, heq⟩
        · exfalso
          apply hne; apply Sum.inr.inj; rw [heq, edgeVert_eq_inr]
          exact congrArg Sum.inr (Subtype.ext
            (by simp [e₀, hT.isAncestor_treeParent_of_isChild hc₀]))
        · rw [heq] at hcol
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨d, Finset.mem_attach _ d, hcol⟩))))
  have hA₃ : A₃.card = parentEdgeWeight hT r f u := by
    by_cases hu : u = r <;> simp [A₃, parentEdgeWeight, hu]
  have hA₄ : A₄.card ≤ ∑ c ∈ (hT.childrenFinset r u).erase c₀, parentEdgeWeight hT r f c := by
    calc
      A₄.card ≤ ∑ c ∈ ((hT.childrenFinset r u).erase c₀).attach,
          (f (edgeVert T
            (hT.mem_childrenFinset_iff.mp (Finset.mem_of_mem_erase c.2)).adj)).card :=
        Finset.card_biUnion_le
      _ = ∑ c ∈ ((hT.childrenFinset r u).erase c₀).attach, parentEdgeWeight hT r f c.1 :=
        Finset.sum_congr rfl fun c _ ↦
          (parentEdgeWeight_of_isChild hT
            (hT.mem_childrenFinset_iff.mp (Finset.mem_of_mem_erase c.2)) f).symm
      _ = ∑ c ∈ (hT.childrenFinset r u).erase c₀, parentEdgeWeight hT r f c :=
        Finset.sum_attach _ _
  have hcard : 3 ≤ (f (Sum.inl u) ∪ childCov hT r c₀ f ∪ A₃ ∪ A₄).card := by
    simpa using Finset.card_le_card huniv
  have hu1 := Finset.card_union_le (f (Sum.inl u) ∪ childCov hT r c₀ f ∪ A₃) A₄
  have hu2 := Finset.card_union_le (f (Sum.inl u) ∪ childCov hT r c₀ f) A₃
  have hu3 := Finset.card_union_le (f (Sum.inl u)) (childCov hT r c₀ f)
  omega

private lemma five_mul_sectorCount_le_two_mul_swp {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (r : V)
    {f : V ⊕ T.edgeSet → Finset (Fin 3)} (hf : IsMiddleRainbowDomFun T 3 f) (u : V) :
    5 * (∑ x ∈ sectorFinset hT r u, if treeIsFree hT r x then 0 else 1) +
      parentEdgeWeight hT r f u + (if u = r then 0 else treeBonus hT r f u) ≤
      2 * (∑ x ∈ sectorFinset hT r u, ((f (Sum.inl x)).card + parentEdgeWeight hT r f x)) := by
  let SC : V → ℕ := fun v ↦ ∑ x ∈ sectorFinset hT r v, if treeIsFree hT r x then 0 else 1
  let SWP : V → ℕ := fun v ↦
    ∑ x ∈ sectorFinset hT r v, ((f (Sum.inl x)).card + parentEdgeWeight hT r f x)
  change 5 * SC u + parentEdgeWeight hT r f u + (if u = r then 0 else treeBonus hT r f u) ≤
    2 * SWP u
  have hSC_eq : SC u = (if treeIsFree hT r u then 0 else 1) +
      ∑ c ∈ hT.childrenFinset r u, SC c :=
    sum_sectorFinset hT r u (fun x ↦ if treeIsFree hT r x then 0 else 1)
  have hSWP_eq : SWP u = ((f (Sum.inl u)).card + parentEdgeWeight hT r f u) +
      ∑ c ∈ hT.childrenFinset r u, SWP c :=
    sum_sectorFinset hT r u (fun x ↦ (f (Sum.inl x)).card + parentEdgeWeight hT r f x)
  have hchild_ih : ∀ c ∈ hT.childrenFinset r u,
      5 * SC c + parentEdgeWeight hT r f c + treeBonus hT r f c ≤ 2 * SWP c := by
    intro c hc_mem
    have hc : hT.IsChild r u c := hT.mem_childrenFinset_iff.mp hc_mem
    simpa only [SC, SWP, hc.ne_root, ↓reduceIte] using
      five_mul_sectorCount_le_two_mul_swp hT r hf c
  have hsum_ih := Finset.sum_le_sum hchild_ih
  have hsum_split :
      ∑ c ∈ hT.childrenFinset r u,
          (5 * SC c + parentEdgeWeight hT r f c + treeBonus hT r f c) =
        5 * (∑ c ∈ hT.childrenFinset r u, SC c) +
          ∑ c ∈ hT.childrenFinset r u,
            (parentEdgeWeight hT r f c + treeBonus hT r f c) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by omega
  have h2sum : ∑ c ∈ hT.childrenFinset r u, 2 * SWP c =
      2 * ∑ c ∈ hT.childrenFinset r u, SWP c := (Finset.mul_sum _ _ _).symm
  cases hfree : treeIsFree hT r u with
  | true =>
    by_cases hur : u = r
    · have hbon_rhs : (if u = r then 0 else treeBonus hT r f u) = 0 := by simp [hur]
      rw [hSC_eq, hSWP_eq, hfree, hbon_rhs]
      simp only [↓reduceIte, zero_add]
      omega
    · have hc_bonus_zero : ∀ c ∈ hT.childrenFinset r u, treeBonus hT r f c = 0 := fun c hc ↦ by
        simp [treeBonus, (treeIsFree_eq_true_iff hT r u).mp hfree c hc]
      have hsum_p :
          ∑ c ∈ hT.childrenFinset r u, (parentEdgeWeight hT r f c + treeBonus hT r f c) =
            ∑ c ∈ hT.childrenFinset r u, parentEdgeWeight hT r f c :=
        Finset.sum_congr rfl fun c hc ↦ by rw [hc_bonus_zero c hc, add_zero]
      have hexcess : treeBonus hT r f u ≤
          2 * (f (Sum.inl u)).card + parentEdgeWeight hT r f u +
            ∑ c ∈ hT.childrenFinset r u, parentEdgeWeight hT r f c := by
        have hbon_le : treeBonus hT r f u ≤ 3 := by
          simp only [treeBonus, hfree, ↓reduceIte]; split_ifs <;> omega
        by_cases hu0 : f (Sum.inl u) = ∅
        · have h3 := three_le_parent_add_children_of_inl_empty hT r u hf hu0
          omega
        · by_cases hu2 : 2 ≤ (f (Sum.inl u)).card
          · omega
          · have hu1 : (f (Sum.inl u)).card = 1 := by
              have hpos := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hu0)
              omega
            by_cases hp0 : parentEdgeWeight hT r f u = 0
            · by_cases hsum0 : ∑ c ∈ hT.childrenFinset r u, parentEdgeWeight hT r f c = 0
              · have hall0 := Finset.sum_eq_zero_iff.mp hsum0
                have hbi0 : ((hT.childrenFinset r u).attach.biUnion fun c ↦
                    f (edgeVert T (hT.mem_childrenFinset_iff.mp c.2).adj)) = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]
                  intro col hmem
                  rcases Finset.mem_biUnion.mp hmem with ⟨c, -, hcol⟩
                  have hc0 := hall0 c.1 c.2
                  rw [parentEdgeWeight_of_isChild hT (hT.mem_childrenFinset_iff.mp c.2) f,
                    Finset.card_eq_zero] at hc0
                  exact Finset.notMem_empty col (hc0 ▸ hcol)
                have hcov1 : (childCov hT r u f).card ≤ 1 := by simp [childCov, hbi0, hu1]
                have hbon2 : treeBonus hT r f u = 2 := by simp [treeBonus, hfree, hp0, hcov1]
                omega
              · omega
            · omega
      have hbon_rhs : (if u = r then 0 else treeBonus hT r f u) = treeBonus hT r f u := by
        simp [hur]
      rw [hSC_eq, hSWP_eq, hfree, hbon_rhs]
      simp only [↓reduceIte, zero_add]
      omega
  | false =>
    obtain ⟨c₀, hc₀_mem, hc₀_free⟩ := (treeIsFree_eq_false_iff hT r u).mp hfree
    have hbon_u : treeBonus hT r f u = 0 := by simp [treeBonus, hfree]
    have hbon_c₀ : 2 ≤ treeBonus hT r f c₀ := by
      simp only [treeBonus, hc₀_free, ↓reduceIte]; split_ifs <;> omega
    have hexcess : 5 ≤ 2 * (f (Sum.inl u)).card + parentEdgeWeight hT r f u +
        ∑ c ∈ hT.childrenFinset r u,
          (parentEdgeWeight hT r f c + treeBonus hT r f c) := by
      by_cases hu0 : f (Sum.inl u) = ∅
      · have h3 := three_le_parent_add_children_of_inl_empty hT r u hf hu0
        have hsplit_cb :
            ∑ c ∈ hT.childrenFinset r u,
                (parentEdgeWeight hT r f c + treeBonus hT r f c) =
              (∑ c ∈ hT.childrenFinset r u, parentEdgeWeight hT r f c) +
                ∑ c ∈ hT.childrenFinset r u, treeBonus hT r f c := Finset.sum_add_distrib
        have hbon_sum : 2 ≤ ∑ c ∈ hT.childrenFinset r u, treeBonus hT r f c :=
          hbon_c₀.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hc₀_mem)
        omega
      · have hsingle := Finset.single_le_sum
            (f := fun c ↦ parentEdgeWeight hT r f c + treeBonus hT r f c)
            (fun _ _ ↦ Nat.zero_le _) hc₀_mem
        by_cases hu2 : 2 ≤ (f (Sum.inl u)).card
        · omega
        · have hu1 : (f (Sum.inl u)).card = 1 := by
            have hpos := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hu0)
            omega
          by_cases hpc₀ : parentEdgeWeight hT r f c₀ = 0
          · by_cases hcov_c₀ : (childCov hT r c₀ f).card ≤ 1
            · have h3 := three_le_of_child_parentEdgeWeight_zero hT r u hc₀_mem hf hpc₀
              have herase := Finset.add_sum_erase (hT.childrenFinset r u)
                (fun c ↦ parentEdgeWeight hT r f c + treeBonus hT r f c) hc₀_mem
              have herase_p :
                  ∑ c ∈ (hT.childrenFinset r u).erase c₀, parentEdgeWeight hT r f c ≤
                    ∑ c ∈ (hT.childrenFinset r u).erase c₀,
                      (parentEdgeWeight hT r f c + treeBonus hT r f c) :=
                Finset.sum_le_sum fun _ _ ↦ Nat.le_add_right _ _
              omega
            · have hbon3 : treeBonus hT r f c₀ = 3 := by
                simp [treeBonus, hc₀_free, hpc₀, hcov_c₀]
              omega
          · omega
    have hgoal_rhs : (if u = r then 0 else treeBonus hT r f u) = 0 := by
      split_ifs <;> simp [hbon_u]
    rw [hSC_eq, hSWP_eq, hfree, hgoal_rhs]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    omega
termination_by Fintype.card V - T.vertexLength r u
decreasing_by
  exact sub_vertexLength_lt_of_mem_childrenFinset hT hc_mem

/-- Matching-number lower bound for trees (`thm:trees`): for every finite tree $T$,
$5 \alpha'(T) \le 2 \gamma_{r3}^\star(T)$
(i.e., $\gamma_{r3}^\star(T) \ge \frac{5\alpha'(T)}{2}$). -/
theorem five_mul_matchingNumber_le_two_mul_middleRainbowDomNumber_of_isTree {V : Type*}
    [Fintype V] {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) :
    5 * T.matchingNumber ≤ 2 * middleRainbowDomNumber T 3 := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  obtain ⟨f, hf, hw⟩ := exists_isMiddleRainbowDomFun_weight_eq T 3
  let S : Finset V := Finset.univ.filter fun x ↦ treeIsFree hT r x = false
  have hcov : T.IsVertexCover (S : Set V) := by
    intro x y hxy
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hxy with hchild | hchild
    · by_cases hy : treeIsFree hT r y = false
      · exact Or.inr hy
      · exact Or.inl ((treeIsFree_eq_false_iff hT r x).mpr
          ⟨y, hT.mem_childrenFinset_iff.mpr hchild, Bool.eq_true_of_not_eq_false hy⟩)
    · by_cases hx : treeIsFree hT r x = false
      · exact Or.inl hx
      · exact Or.inr ((treeIsFree_eq_false_iff hT r y).mpr
          ⟨x, hT.mem_childrenFinset_iff.mpr hchild, Bool.eq_true_of_not_eq_false hx⟩)
  have hmatch_le : T.matchingNumber ≤ S.card := by
    obtain ⟨uMap, vMap, hu_inj, hv_inj, huv_ne, hadj⟩ :=
      cliqueUnion_two_isContained_iff.mp T.cliqueUnion_two_isContained_matchingNumber
    let pick : Fin T.matchingNumber → S := fun i ↦
      if hui : uMap i ∈ S then ⟨uMap i, hui⟩
      else ⟨vMap i, Finset.mem_coe.mp ((hcov (hadj i)).resolve_left (by simpa using hui))⟩
    have hpick_inj : Function.Injective pick := fun i j hij ↦ by
      have hval : (pick i).1 = (pick j).1 := congrArg Subtype.val hij
      dsimp only [pick] at hval
      by_cases hui : uMap i ∈ S <;> by_cases huj : uMap j ∈ S <;>
        simp only [hui, huj, ↓reduceDIte] at hval
      · exact hu_inj hval
      · exact absurd hval (huv_ne i j)
      · exact absurd hval.symm (huv_ne j i)
      · exact hv_inj hval
    simpa using Fintype.card_le_of_injective pick hpick_inj
  have hS_eq :
      S.card = ∑ x ∈ sectorFinset hT r r, if treeIsFree hT r x then 0 else 1 := by
    rw [sectorFinset_root, Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases treeIsFree hT r x <;> rfl
  have hswp_eq :
      ∑ x ∈ sectorFinset hT r r, ((f (Sum.inl x)).card + parentEdgeWeight hT r f x) =
        middleRainbowDomWeight f := by
    rw [sectorFinset_root, Finset.sum_add_distrib, sum_parentEdgeWeight_eq_sum_edges hT r f,
      middleRainbowDomWeight_eq_add]
  have hmain := five_mul_sectorCount_le_two_mul_swp hT r hf r
  simp only [← hS_eq, parentEdgeWeight_root, ↓reduceIte, add_zero, hswp_eq, hw] at hmain
  omega

end TreeLowerBound

end Papers.arxiv_2011_08635

end
