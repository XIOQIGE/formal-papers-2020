module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Łuczak, Joanna Polcyn, Christian
   Reiher, "On the Ramsey–Turán density of triangles", arXiv:2001.11474v2,
   https://arxiv.org/abs/2001.11474, DOI: https://doi.org/10.1007/s00493-021-4340-0. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.Andrasfai.Basic
public import PaperLib.Combinatorics.RamseyTuran.Defs
import PaperLib.Combinatorics.RamseyTuran.QuadraticBound
import PaperLib.Combinatorics.RamseyTuran.Symmetrization
import Papers.arxiv_2001_11474.StrengthenedAndrasfai

/-!
# Edge Bounds for Triangle-Free Graphs with Three Maximum Independent Sets

Formalization of Lemma 3.4 (including Claim 3.5, Claim 3.6, and Eq. (3.3)) and Lemma 3.7
(including Eqs. (3.4) and (3.5) and Claim 3.8) in Subsection 3.2 ("Blow-ups of Wagner graphs")
of Tomasz Łuczak, Joanna Polcyn, and Christian Reiher, *On the Ramsey–Turán density of triangles*
(`arXiv:2001.11474v2`, `main.tex`, lines 1368–1622).

Given an `n`-vertex triangle-free graph `G` with independence number `α(G) = s` containing three
independent `s`-sets `A, B, C`, this module establishes the Wagner quadratic edge bound
`e(G) ≤ 3n^2 - 15ns + 20s^2` (`g_3(n, s)`) in two complementary structural regimes:
1. When `A` is disjoint from `B` and `C` and `|B ∩ C| ≤ n - 2s`, triple generalised Zykov
   symmetrisation produces `(3s - n)`-cores `A' ⊆ B ∩ C`, `B' ⊆ A`, `C' ⊆ A \ B'` completely
   joined to `A, B, C` whose deletion leaves a `(4n - 9s)`-vertex residual graph controlled by the
   strengthened Andrásfai pentagon inequality of Subsection 3.1.
2. When `A` and `B` are disjoint with opposite `(3s - n)`-cores `A' ⊆ B` and `B' ⊆ A` and `C`
   intersects both `A` and `B`, iterative single-vertex Zykov symmetrisation towards `C` reduces
   to `V(G) = A ∪ B ∪ C ∪ {q : N(q) = C}`, from which `(A \ C) ∪ {q : N(q) = C}` yields an
   independent `s`-set reducing back to the first regime.

## Main declarations

* `Papers.arxiv_2001_11474.card_edgeFinset_induce_compl_add_sum_degree`: exact vertex-subset
  deletion edge identity `e(G - S) + ∑_{x ∈ S} deg_G(x) = e(G) + e(G[S])`.
* `Papers.arxiv_2001_11474.exists_triple_cores_of_disjoint_three_indepSets`: Claim 3.5, triple
  generalised Zykov symmetrisation producing cores `A' ⊆ B ∩ C`, `B' ⊆ A`, `C' ⊆ A \ B'` of size
  `3s - n` completely joined to `A`, `B`, `C`.
* `Papers.arxiv_2001_11474.card_edgeFinset_induce_compl_triple_cores_le`: Claim 3.6 and
  Eq. (3.3), strengthened pentagon bound `e(G^*) ≤ 5n^2 - 24ns + 29s^2` on the
  `(4n - 9s)`-vertex residual graph `H - (A' ∪ B' ∪ C')`.
* `Papers.arxiv_2001_11474.card_edgeFinset_le_wagner_of_disjoint_three_indepSets`: Lemma 3.4,
  `e(G) ≤ 3n^2 - 15ns + 20s^2` when `A` is disjoint from `B, C` and `|B ∩ C| ≤ n - 2s`.
* `Papers.arxiv_2001_11474.exists_symmetrized_or_le_wagner_of_notMem_core`: Claim 3.8,
  single-vertex Zykov symmetrisation step for a vertex outside `A ∪ B ∪ C ∪ {q : N(q) = C}`.
* `Papers.arxiv_2001_11474.card_edgeFinset_le_wagner_of_inter_three_indepSets`: Lemma 3.7,
  `e(G) ≤ 3n^2 - 15ns + 20s^2` when `A, B` carry opposite `(3s - n)`-cores and `C` meets both `A`
  and `B`.
* `Papers.arxiv_2001_11474.exists_fin_eight_wagner_three_sets_witnesses`: concrete joint
  non-vacuity and sharpness witnesses on the `8`-vertex cubic Wagner graph `andrasfaiGraph 3` at
  `s = 3` attaining `e(Γ_3) = 12 = 3 · 8^2 - 15 · 8 · 3 + 20 · 3^2`.

## Source correspondence

* Lemma 3.4 (`main.tex` lines 1368–1508) —
  `Papers.arxiv_2001_11474.card_edgeFinset_le_wagner_of_disjoint_three_indepSets`.
* Claim 3.5 (`main.tex` lines 1390–1437) —
  `Papers.arxiv_2001_11474.exists_triple_cores_of_disjoint_three_indepSets`.
* Claim 3.6 & Eq. (3.3) (`main.tex` lines 1443–1492) —
  `Papers.arxiv_2001_11474.card_edgeFinset_induce_compl_triple_cores_le`.
* Lemma 3.7 & Eqs. (3.4)–(3.5) (`main.tex` lines 1513–1622) —
  `Papers.arxiv_2001_11474.card_edgeFinset_le_wagner_of_inter_three_indepSets`.
* Claim 3.8 (`main.tex` lines 1560–1596) —
  `Papers.arxiv_2001_11474.exists_symmetrized_or_le_wagner_of_notMem_core`.
-/

@[expose] public section

namespace Papers.arxiv_2001_11474

open Finset SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Shared Deletion and Core Helpers -/

section Helpers

/-- Deleting a finite vertex set `S` from a finite simple graph `G` satisfies the exact degree-edge
accounting identity `e(G - S) + ∑_{x ∈ S} deg_G(x) = e(G) + e(G[S])`. -/
theorem card_edgeFinset_induce_compl_add_sum_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce ((Sᶜ : Finset V) : Set V)).Adj]
    [DecidableRel (G.induce (S : Set V)).Adj] :
    (G.induce ((Sᶜ : Finset V) : Set V)).edgeFinset.card + ∑ x ∈ S, G.degree x =
      G.edgeFinset.card + (G.induce (S : Set V)).edgeFinset.card := by
  classical
  let G₀ := G.genZykovSymm ((∅ : Finset V) : Set V) (S : Set V)
  have hG₀_eq : G₀ = G.isolateSet (S : Set V) := by
    dsimp [G₀]; rw [Finset.coe_empty, G.genZykovSymm_empty_left]
  let emb : Sym2 ↥((Sᶜ : Finset V) : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hmap : G₀.edgeFinset = (G.induce ((Sᶜ : Finset V) : Set V)).edgeFinset.map emb := by
    ext e
    induction e using Sym2.ind with | _ u v =>
      simp only [mem_edgeFinset, Finset.mem_map, hG₀_eq]
      refine ⟨fun ⟨hu, hv, hadj⟩ ↦
        ⟨s(⟨u, Finset.mem_compl.mpr hu⟩, ⟨v, Finset.mem_compl.mpr hv⟩), hadj, rfl⟩, ?_⟩
      rintro ⟨e', he', heq⟩
      induction e' using Sym2.ind with | _ x y =>
        dsimp [emb] at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Finset.mem_compl.mp x.2, Finset.mem_compl.mp y.2, he'⟩
        · exact ⟨Finset.mem_compl.mp y.2, Finset.mem_compl.mp x.2, G.adj_symm he'⟩
  have hiso_card : G₀.edgeFinset.card =
      (G.induce ((Sᶜ : Finset V) : Set V)).edgeFinset.card := by
    rw [hmap, Finset.card_map]
  have hid := card_edgeFinset_genZykovSymm_add_sum_degree (G := G) (Finset.disjoint_empty_left S)
  rw [Finset.card_empty, mul_zero, add_zero] at hid
  -- Unify `DecidableRel` instances on `edgeFinset.card` via `Subsingleton.elim`.
  convert hiso_card ▸ hid

/-- In a finite triangle-free graph `G` with `α(G) ≤ s`, any vertex `y` adjacent to every vertex of
an `s`-element set `X` has neighbor finset equal to `X`. -/
theorem neighborFinset_eq_of_forall_adj_of_indepNum_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} {X : Finset V} {y : V}
    (hcf : G.CliqueFree 3) (hind : G.indepNum ≤ s) (hX_card : X.card = s)
    (hadj : ∀ x ∈ X, G.Adj y x) :
    G.neighborFinset y = X := by
  classical
  have hsub : X ⊆ G.neighborFinset y := fun x hx ↦ (G.mem_neighborFinset y x).mpr (hadj x hx)
  have hle : (G.neighborFinset y).card ≤ X.card := by
    rw [G.card_neighborFinset_eq_degree y, hX_card]
    exact (hcf.degree_le_indepNum y).trans hind
  exact (Finset.eq_of_subset_of_card_le hsub hle).symm

private lemma card_edgeFinset_le_wagner_of_not_strict_wagner {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hcf : G.CliqueFree 3) (hind : G.indepNum ≤ s)
    (hnot : ¬ (3 * Fintype.card V < 8 * s ∧ 5 * s < 2 * Fintype.card V)) :
    (G.edgeFinset.card : ℤ) ≤
      3 * (Fintype.card V : ℤ) ^ 2 - 15 * Fintype.card V * s + 20 * (s : ℤ) ^ 2 := by
  have hnot_Ioo : (s : ℝ) ∉ Set.Ioo ((3 : ℝ) / (3 * 3 - 1 : ℝ) * Fintype.card V)
      (((3 : ℝ) - 1) / (3 * 3 - 4 : ℝ) * Fintype.card V) := by
    rintro ⟨hlo, hhi⟩
    have h1 : 3 * Fintype.card V < 8 * s := by
      exact_mod_cast (by push_cast; linarith : (3 * Fintype.card V : ℝ) < (8 * s : ℕ))
    have h2 : 5 * s < 2 * Fintype.card V := by
      exact_mod_cast (by push_cast; linarith : (5 * s : ℝ) < (2 * Fintype.card V : ℕ))
    exact hnot ⟨h1, h2⟩
  have hrt := ramseyTuranNumber_three_le_andrasfaiQuad_of_notMem_Ioo
    (k := 3) (by omega) hnot_Ioo
  rw [andrasfaiQuad_three] at hrt
  exact (Int.ofNat_le.mpr (card_edgeFinset_le_ramseyTuranNumber hcf hind)).trans hrt

private lemma isIndepSet_genZykovSymm_of_disjoint_left {V : Type*}
    {G : SimpleGraph V} {X Y Z : Set V}
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hZ : G.IsIndepSet Z) :
    (G.genZykovSymm X Y).IsIndepSet Z := by
  intro u hu v hv huv hadj
  rw [genZykovSymm_adj_of_disjoint hXY] at hadj
  rcases hadj with ⟨_, _, hadjG⟩ | ⟨huX, _⟩ | ⟨_, hvX⟩
  · exact hZ hu hv huv hadjG
  · exact Set.disjoint_left.mp hXZ huX hu
  · exact Set.disjoint_left.mp hXZ hvX hv

private lemma adj_genZykovSymm_preserve_core {V : Type*}
    {G : SimpleGraph V} {X Y P Q : Set V}
    (hXY : Disjoint X Y)
    (hK : ∀ p ∈ P, ∀ q ∈ Q, G.Adj p q)
    (hPY : Disjoint P Y)
    (hQ : ∀ q ∈ Q, q ∈ Y → P ⊆ X) :
    ∀ p ∈ P, ∀ q ∈ Q, (G.genZykovSymm X Y).Adj p q := by
  intro p hp q hq
  rw [genZykovSymm_adj_of_disjoint hXY]
  by_cases hqY : q ∈ Y
  · exact Or.inr (Or.inl ⟨hQ q hq hqY hp, hqY⟩)
  · exact Or.inl ⟨Set.disjoint_left.mp hPY hp, hqY, hK p hp q hq⟩

private lemma unmatched_subset_card_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} {s : ℕ} {X Y : Finset V}
    (h3s : Fintype.card V ≤ 3 * s) (h2s : 2 * s ≤ Fintype.card V)
    (hXY : Disjoint X Y) (hX_card : X.card = s) (hY_card : Y.card = s)
    {M : G.Subgraph}
    (hMB : M.IsBipartiteMatchingBetween ((X : Set V) ∪ (Y : Set V))ᶜ (Y : Set V)) :
    ∃ D : Finset V, D ⊆ Y ∧ (D : Set V) ⊆ (Y : Set V) \ M.verts ∧
      D.card = 3 * s - Fintype.card V := by
  classical
  have hcompl_ncard : (((X : Set V) ∪ (Y : Set V))ᶜ).ncard = Fintype.card V - 2 * s := by
    have hcoe : (((X : Set V) ∪ (Y : Set V))ᶜ) = (((X ∪ Y)ᶜ : Finset V) : Set V) := by simp
    rw [hcoe, Set.ncard_coe_finset, Finset.card_compl, Finset.card_union_of_disjoint hXY,
      hX_card, hY_card]
    omega
  have hM_le : (M.verts ∩ (Y : Set V)).ncard ≤ Fintype.card V - 2 * s := by
    rw [hMB.ncard_verts_inter_right]
    exact hMB.ncard_edgeSet_le_left.trans_eq hcompl_ncard
  let Y_unm : Finset V := Y.filter fun y ↦ y ∉ M.verts
  let Y_mat : Finset V := Y.filter fun y ↦ y ∈ M.verts
  have hpart : Y_mat.card + Y_unm.card = s := by
    simpa [Y_mat, Y_unm, hY_card] using
      Finset.card_filter_add_card_filter_not (s := Y) (· ∈ M.verts)
  have hmat_card : Y_mat.card = (M.verts ∩ (Y : Set V)).ncard := by
    rw [← Set.ncard_coe_finset Y_mat]
    congr 1; ext y; simp [Y_mat, and_comm]
  have hunm_ge : 3 * s - Fintype.card V ≤ Y_unm.card := by omega
  obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq hunm_ge
  refine ⟨D, hD_sub.trans (Finset.filter_subset _ Y), fun y hy ↦ ?_, hD_card⟩
  have hy' := Finset.mem_filter.mp (hD_sub hy)
  exact ⟨hy'.1, hy'.2⟩

end Helpers

/-! ### 2. Three Independent Sets with One Disjoint from the Other Two -/

section DisjointThreeSets

/-- Triple Zykov symmetrisation for three independent `s`-sets `A, B, C` with `A` disjoint from
`B` and `C` and `|B ∩ C| ≤ n - 2s` when `n ≤ 3s`: there exist a triangle-free graph `H` on `V`
with `α(H) = s`, `e(G) ≤ e(H)`, in which `A, B, C` remain independent, and subsets `A' ⊆ B ∩ C`,
`B' ⊆ A`, `C' ⊆ A \ B'` of size `3s - n` completely joined in `H` to `A`, `B`, `C` respectively. -/
theorem exists_triple_cores_of_disjoint_three_indepSets {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} {A B C : Finset V}
    (h3s : Fintype.card V ≤ 3 * s)
    (hcf : G.CliqueFree 3) (hind : G.indepNum = s)
    (hA_ind : G.IsIndepSet (A : Set V)) (hB_ind : G.IsIndepSet (B : Set V))
    (hC_ind : G.IsIndepSet (C : Set V))
    (hA_card : A.card = s) (hB_card : B.card = s) (hC_card : C.card = s)
    (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : (((B : Set V) ∩ (C : Set V)).ncard : ℤ) ≤ Fintype.card V - 2 * (s : ℤ)) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj) (A' B' C' : Finset V),
      H.CliqueFree 3 ∧
      H.indepNum = s ∧
      G.edgeFinset.card ≤ H.edgeFinset.card ∧
      H.IsIndepSet (A : Set V) ∧ H.IsIndepSet (B : Set V) ∧ H.IsIndepSet (C : Set V) ∧
      A' ⊆ B ∧ (A' : Set V) ⊆ (C : Set V) ∧ B' ⊆ A ∧ C' ⊆ A ∧ Disjoint B' C' ∧
      A'.card = 3 * s - Fintype.card V ∧
      B'.card = 3 * s - Fintype.card V ∧
      C'.card = 3 * s - Fintype.card V ∧
      (∀ a' ∈ A', ∀ a ∈ A, H.Adj a' a) ∧
      (∀ b' ∈ B', ∀ b ∈ B, H.Adj b' b) ∧
      (∀ c' ∈ C', ∀ c ∈ C, H.Adj c' c) := by
  classical
  have h2s : 2 * s ≤ Fintype.card V := by
    have hle := Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint hAB, hA_card, hB_card] at hle
    omega
  have hBC_card : (B ∩ C).card ≤ Fintype.card V - 2 * s := by
    have hcoe : ((B : Set V) ∩ (C : Set V)).ncard = (B ∩ C).card := by
      rw [← Finset.coe_inter, Set.ncard_coe_finset]
    omega
  -- Step 1: Maximum matching from `(B ∪ A)ᶜ` to `A` in `G`; symmetrise `(B, B')`.
  have hdisj_BA_A : Disjoint (((B : Set V) ∪ (A : Set V))ᶜ) (A : Set V) :=
    Set.disjoint_left.mpr fun _ hx ha ↦ hx (Or.inr ha)
  obtain ⟨M_B, hM_B⟩ := exists_isMaxBipartiteMatchingBetween G hdisj_BA_A
  obtain ⟨B', hB'A, hB'_unm, hB'_card⟩ :=
    unmatched_subset_card_eq h3s h2s hAB.symm hB_card hA_card hM_B.isBipartiteMatchingBetween
  have hBB' : Disjoint B B' := hAB.symm.mono_right hB'A
  have hBB'_coe : Disjoint (B : Set V) (B' : Set V) := Finset.disjoint_coe.mpr hBB'
  let G₁ : SimpleGraph V := G.genZykovSymm (B : Set V) (B' : Set V)
  have hG₁_cf : G₁.CliqueFree 3 := hcf.genZykovSymm_three hBB'_coe hB_ind
  have hG₁_ind : G₁.indepNum = s := by
    rw [indepNum_genZykovSymm_eq_of_union hAB.symm hB_ind hA_ind
      (hB_card.trans hind.symm) (hA_card.trans hind.symm) hM_B hB'_unm, hind]
  have hG₁_edges : G.edgeFinset.card ≤ G₁.edgeFinset.card := by
    convert card_edgeFinset_le_genZykovSymm hBB' fun v _ ↦
      (hcf.degree_le_indepNum v).trans (hind.trans hB_card.symm).le
  have hB₁ : G₁.IsIndepSet (B : Set V) := hB_ind.genZykovSymm_left hBB'_coe
  have hA₁ : G₁.IsIndepSet (A : Set V) :=
    isIndepSet_genZykovSymm_of_disjoint_left hBB'_coe (Finset.disjoint_coe.mpr hAB.symm) hA_ind
  have hC₁ : G₁.IsIndepSet (C : Set V) := by
    have hdisj_CB' : Disjoint (C : Set V) (B' : Set V) :=
      Finset.disjoint_coe.mpr (hAC.symm.mono_right hB'A)
    intro u hu v hv huv hadj
    rw [genZykovSymm_adj_of_disjoint hBB'_coe] at hadj
    rcases hadj with ⟨_, _, hadjG⟩ | ⟨_, hvB'⟩ | ⟨huB', _⟩
    · exact hC_ind hu hv huv hadjG
    · exact Set.disjoint_left.mp hdisj_CB' hv hvB'
    · exact Set.disjoint_left.mp hdisj_CB' hu huB'
  have hK_B₁ : ∀ b' ∈ B', ∀ b ∈ B, G₁.Adj b' b := fun b' hb' b hb ↦
    (genZykovSymm_adj_of_disjoint hBB'_coe).mpr (Or.inr (Or.inr ⟨hb', hb⟩))
  -- Step 2: `B'` is matchable into `B \ C ⊆ (C ∪ A)ᶜ` in `G₁`; choose `M_C` saturating `B'`.
  have hBsdiffC_card : 3 * s - Fintype.card V ≤ (B \ C).card := by
    have h := Finset.card_sdiff_add_card_inter B C
    omega
  have hdisj_B'_BsC : Disjoint (B' : Set V) ((B \ C : Finset V) : Set V) :=
    Finset.disjoint_coe.mpr ((hAB.mono_left hB'A).mono_right sdiff_le)
  have hm_B' : G₁.IsMatchableInto (B' : Set V) ((B \ C : Finset V) : Set V) := by
    refine isMatchableInto_of_ncard_le_of_forall_adj hdisj_B'_BsC ?_ fun b' hb' b hb ↦
      hK_B₁ b' hb' b (Finset.mem_sdiff.mp hb).1
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset, hB'_card]
    exact hBsdiffC_card
  have hBsC_sub : ((B \ C : Finset V) : Set V) ⊆ ((C : Set V) ∪ (A : Set V))ᶜ := by
    intro b hb
    obtain ⟨hbB, hbC⟩ := Finset.mem_sdiff.mp hb
    rintro (hC | hA)
    · exact hbC hC
    · exact Finset.disjoint_left.mp hAB hA hbB
  have hdisj_CA_A : Disjoint (((C : Set V) ∪ (A : Set V))ᶜ) (A : Set V) :=
    Set.disjoint_left.mpr fun _ hx ha ↦ hx (Or.inr ha)
  have hm_B'_compl : G₁.IsMatchableInto (B' : Set V) (((C : Set V) ∪ (A : Set V))ᶜ) :=
    hm_B'.mono_right hBsC_sub (Set.disjoint_left.mpr fun x hx h ↦ h (Or.inr (hB'A hx)))
  obtain ⟨M_C, hM_C, hB'_MC⟩ := exists_isMaxBipartiteMatchingBetween_subset_verts
    hdisj_CA_A.symm (Finset.coe_subset.mpr hB'A) hm_B'_compl
  have hM_C' : M_C.IsMaxBipartiteMatchingBetween (((C : Set V) ∪ (A : Set V))ᶜ) (A : Set V) :=
    hM_C.symm
  obtain ⟨C', hC'A, hC'_unm, hC'_card⟩ :=
    unmatched_subset_card_eq h3s h2s hAC.symm hC_card hA_card hM_C'.isBipartiteMatchingBetween
  have hB'C' : Disjoint B' C' :=
    Finset.disjoint_left.mpr fun x hxB' hxC' ↦ (hC'_unm hxC').2 (hB'_MC hxB')
  have hCC' : Disjoint C C' := hAC.symm.mono_right hC'A
  have hCC'_coe : Disjoint (C : Set V) (C' : Set V) := Finset.disjoint_coe.mpr hCC'
  let G₂ : SimpleGraph V := G₁.genZykovSymm (C : Set V) (C' : Set V)
  have hG₂_cf : G₂.CliqueFree 3 := hG₁_cf.genZykovSymm_three hCC'_coe hC₁
  have hG₂_ind : G₂.indepNum = s := by
    rw [indepNum_genZykovSymm_eq_of_union hAC.symm hC₁ hA₁
      (hC_card.trans hG₁_ind.symm) (hA_card.trans hG₁_ind.symm) hM_C' hC'_unm, hG₁_ind]
  have hG₂_edges : G₁.edgeFinset.card ≤ G₂.edgeFinset.card := by
    convert card_edgeFinset_le_genZykovSymm hCC' fun v _ ↦
      (hG₁_cf.degree_le_indepNum v).trans (hG₁_ind.trans hC_card.symm).le
  have hC₂ : G₂.IsIndepSet (C : Set V) := hC₁.genZykovSymm_left hCC'_coe
  have hA₂ : G₂.IsIndepSet (A : Set V) :=
    isIndepSet_genZykovSymm_of_disjoint_left hCC'_coe (Finset.disjoint_coe.mpr hAC.symm) hA₁
  have hB₂ : G₂.IsIndepSet (B : Set V) := by
    have hdisj_BC' : Disjoint (B : Set V) (C' : Set V) :=
      Finset.disjoint_coe.mpr (hAB.symm.mono_right hC'A)
    intro u hu v hv huv hadj
    rw [genZykovSymm_adj_of_disjoint hCC'_coe] at hadj
    rcases hadj with ⟨_, _, hadj₁⟩ | ⟨_, hvC'⟩ | ⟨huC', _⟩
    · exact hB₁ hu hv huv hadj₁
    · exact Set.disjoint_left.mp hdisj_BC' hv hvC'
    · exact Set.disjoint_left.mp hdisj_BC' hu huC'
  have hK_C₂ : ∀ c' ∈ C', ∀ c ∈ C, G₂.Adj c' c := fun c' hc' c hc ↦
    (genZykovSymm_adj_of_disjoint hCC'_coe).mpr (Or.inr (Or.inr ⟨hc', hc⟩))
  have hK_B₂ : ∀ b' ∈ B', ∀ b ∈ B, G₂.Adj b' b :=
    adj_genZykovSymm_preserve_core hCC'_coe hK_B₁ (Finset.disjoint_coe.mpr hB'C')
      fun b hb hbC' ↦ False.elim (Finset.disjoint_left.mp hAB (hC'A hbC') hb)
  -- Step 3: Maximum matching from `(A ∪ B)ᶜ` to `B` in `G₂`; symmetrise `(A, A')`.
  have hdisj_AB_B : Disjoint (((A : Set V) ∪ (B : Set V))ᶜ) (B : Set V) :=
    Set.disjoint_left.mpr fun _ hx hb ↦ hx (Or.inr hb)
  obtain ⟨M_A, hM_A⟩ := exists_isMaxBipartiteMatchingBetween G₂ hdisj_AB_B
  obtain ⟨A', hA'B, hA'_unm, hA'_card⟩ :=
    unmatched_subset_card_eq h3s h2s hAB hA_card hB_card hM_A.isBipartiteMatchingBetween
  have hAA' : Disjoint A A' := hAB.mono_right hA'B
  have hAA'_coe : Disjoint (A : Set V) (A' : Set V) := Finset.disjoint_coe.mpr hAA'
  let G₃ : SimpleGraph V := G₂.genZykovSymm (A : Set V) (A' : Set V)
  have hG₃_cf : G₃.CliqueFree 3 := hG₂_cf.genZykovSymm_three hAA'_coe hA₂
  have hG₃_ind : G₃.indepNum = s := by
    rw [indepNum_genZykovSymm_eq_of_union hAB hA₂ hB₂
      (hA_card.trans hG₂_ind.symm) (hB_card.trans hG₂_ind.symm) hM_A hA'_unm, hG₂_ind]
  have hG₃_edges : G₂.edgeFinset.card ≤ G₃.edgeFinset.card := by
    convert card_edgeFinset_le_genZykovSymm hAA' fun v _ ↦
      (hG₂_cf.degree_le_indepNum v).trans (hG₂_ind.trans hA_card.symm).le
  have hA₃ : G₃.IsIndepSet (A : Set V) := hA₂.genZykovSymm_left hAA'_coe
  have hB₃ : G₃.IsIndepSet (B : Set V) :=
    isIndepSet_genZykovSymm_of_disjoint_left hAA'_coe (Finset.disjoint_coe.mpr hAB) hB₂
  have hC₃ : G₃.IsIndepSet (C : Set V) :=
    isIndepSet_genZykovSymm_of_disjoint_left hAA'_coe (Finset.disjoint_coe.mpr hAC) hC₂
  have hK_A₃ : ∀ a' ∈ A', ∀ a ∈ A, G₃.Adj a' a := fun a' ha' a ha ↦
    (genZykovSymm_adj_of_disjoint hAA'_coe).mpr (Or.inr (Or.inr ⟨ha', ha⟩))
  have hK_B₃ : ∀ b' ∈ B', ∀ b ∈ B, G₃.Adj b' b :=
    adj_genZykovSymm_preserve_core hAA'_coe hK_B₂
      (Finset.disjoint_coe.mpr (hAA'.mono_left hB'A))
      fun _ _ _ ↦ Finset.coe_subset.mpr hB'A
  have hK_C₃ : ∀ c' ∈ C', ∀ c ∈ C, G₃.Adj c' c :=
    adj_genZykovSymm_preserve_core hAA'_coe hK_C₂
      (Finset.disjoint_coe.mpr (hAA'.mono_left hC'A))
      fun _ _ _ ↦ Finset.coe_subset.mpr hC'A
  -- `C ∪ A'` is independent in `G₃`, forcing `A' ⊆ C`.
  have hCA'_ind : G₃.IsIndepSet (((C ∪ A' : Finset V) : Set V)) := by
    intro u hu v hv huv hadj
    rw [Finset.coe_union, Set.mem_union] at hu hv
    rcases hu with huC | huA'
    · rcases hv with hvC | hvA'
      · exact hC₃ huC hvC huv hadj
      · have huA : u ∈ (A : Set V) := by
          rw [← G₂.neighborSet_genZykovSymm_of_mem_right hAA'_coe hvA']
          exact G₃.adj_symm hadj
        exact Finset.disjoint_left.mp hAC huA huC
    · rcases hv with hvC | hvA'
      · have hvA : v ∈ (A : Set V) := by
          rw [← G₂.neighborSet_genZykovSymm_of_mem_right hAA'_coe huA']
          exact hadj
        exact Finset.disjoint_left.mp hAC hvA hvC
      · exact (G₂.isIndepSet_genZykovSymm_right hAA'_coe) huA' hvA' huv hadj
  have hA'C : (A' : Set V) ⊆ (C : Set V) := by
    have hle_ind : (C ∪ A').card ≤ s := hG₃_ind ▸ hCA'_ind.card_le_indepNum
    have heq : C = C ∪ A' :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left (hC_card ▸ hle_ind)
    intro x hx
    have hx' : x ∈ C ∪ A' := Finset.mem_union_right C hx
    rwa [← heq] at hx'
  exact ⟨G₃, inferInstance, A', B', C', hG₃_cf, hG₃_ind,
    hG₁_edges.trans (hG₂_edges.trans hG₃_edges),
    hA₃, hB₃, hC₃, hA'B, hA'C, hB'A, hC'A, hB'C', hA'_card, hB'_card, hC'_card,
    hK_A₃, hK_B₃, hK_C₃⟩

private lemma degree_induce_le_sub_of_subset_del {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {U K : Finset V} {x : ↥(U : Set V)}
    [DecidableRel (H.induce (U : Set V)).Adj]
    (hKU : Disjoint K U) (hadj : ∀ k ∈ K, H.Adj k x.1) :
    (H.induce (U : Set V)).degree x + K.card ≤ H.degree x.1 := by
  classical
  let embU : ↥(U : Set V) ↪ V := Function.Embedding.subtype _
  let N_U : Finset V := ((H.induce (U : Set V)).neighborFinset x).map embU
  have hNU_card : N_U.card = (H.induce (U : Set V)).degree x := by
    rw [Finset.card_map, card_neighborFinset_eq_degree]
  have hdisj : Disjoint N_U K := by
    rw [Finset.disjoint_left]
    intro v hv hk
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.disjoint_left.mp hKU hk y.2
  have hsub : N_U ∪ K ⊆ H.neighborFinset x.1 := by
    intro v hv
    rw [Finset.mem_union] at hv
    rw [mem_neighborFinset]
    rcases hv with hvU | hvK
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hvU
      exact ((H.induce (U : Set V)).mem_neighborFinset x y).mp hy
    · exact H.adj_symm (hadj v hvK)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hNU_card, H.card_neighborFinset_eq_degree] at hle
  exact hle

/-- Residual strengthened-pentagon bound on `H - (A' ∪ B' ∪ C')`: under the triple-core
configuration in the strict Wagner regime `3n < 8s` and `5s < 2n`, the `(4n - 9s)`-vertex induced
subgraph on `(A' ∪ B' ∪ C')ᶜ` satisfies the strengthened Andrásfai pentagon hypotheses with
`s* = n - 2s`, `A* = B \ A'`, and `Q* = C \ B`, yielding `e(G*) ≤ 5n^2 - 24ns + 29s^2`. -/
theorem card_edgeFinset_induce_compl_triple_cores_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {s : ℕ} {A B C A' B' C' : Finset V}
    (hlo : 3 * Fintype.card V < 8 * s) (hhi : 5 * s < 2 * Fintype.card V)
    (hcf : H.CliqueFree 3) (hind : H.indepNum = s)
    (hA_ind : H.IsIndepSet (A : Set V)) (hB_ind : H.IsIndepSet (B : Set V))
    (hA_card : A.card = s) (hB_card : B.card = s) (hC_card : C.card = s)
    (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : (B ∩ C).card ≤ Fintype.card V - 2 * s)
    (hA'B : A' ⊆ B) (hB'A : B' ⊆ A) (hC'A : C' ⊆ A) (hB'C' : Disjoint B' C')
    (hA'_card : A'.card = 3 * s - Fintype.card V)
    (hB'_card : B'.card = 3 * s - Fintype.card V)
    (hC'_card : C'.card = 3 * s - Fintype.card V)
    (hK_A : ∀ a' ∈ A', ∀ a ∈ A, H.Adj a' a)
    (hK_B : ∀ b' ∈ B', ∀ b ∈ B, H.Adj b' b)
    (hK_C : ∀ c' ∈ C', ∀ c ∈ C, H.Adj c' c) :
    ((H.induce (((A' ∪ B' ∪ C')ᶜ : Finset V) : Set V)).edgeFinset.card : ℤ) ≤
      5 * (Fintype.card V : ℤ) ^ 2 - 24 * Fintype.card V * s + 29 * (s : ℤ) ^ 2 := by
  classical
  set n : ℕ := Fintype.card V
  set S_del : Finset V := A' ∪ B' ∪ C'
  set U : Finset V := S_delᶜ
  let W : Type _ := ↥(U : Set V)
  let G_star : SimpleGraph W := H.induce (U : Set V)
  set n_star : ℕ := 4 * n - 9 * s
  set s_star : ℕ := n - 2 * s
  have hA'_BC : Disjoint A' (B' ∪ C') := by
    rw [Finset.disjoint_union_right]
    exact ⟨(hAB.mono_left hB'A).symm.mono_left hA'B, (hAB.mono_left hC'A).symm.mono_left hA'B⟩
  have hS_del_card : S_del.card = 3 * (3 * s - n) := by
    dsimp [S_del]
    rw [Finset.union_assoc, Finset.card_union_of_disjoint hA'_BC,
      Finset.card_union_of_disjoint hB'C', hA'_card, hB'_card, hC'_card]
    omega
  have hW_card : Fintype.card W = n_star := by
    dsimp [W]
    rw [Fintype.card_coe, Finset.card_compl, hS_del_card]
    dsimp [n, n_star]; omega
  have h3s_star : Fintype.card W ≤ 3 * s_star := by rw [hW_card]; omega
  have h2s_star : 2 * s_star ≤ Fintype.card W := by rw [hW_card]; omega
  have hG_star_cf : G_star.CliqueFree 3 := cliqueFree_comap Subtype.val hcf
  -- Define `A* = B \ A'` and `Q* = C \ B` inside `W`.
  have hBA'_sub_U : B \ A' ⊆ U := by
    intro x hx
    obtain ⟨hxB, hxA'⟩ := Finset.mem_sdiff.mp hx
    rw [Finset.mem_compl, Finset.mem_union, Finset.mem_union]
    push Not
    exact ⟨⟨hxA', fun h ↦ Finset.disjoint_left.mp hAB (hB'A h) hxB⟩,
      fun h ↦ Finset.disjoint_left.mp hAB (hC'A h) hxB⟩
  have hCB_sub_U : C \ B ⊆ U := by
    intro x hx
    obtain ⟨hxC, hxB⟩ := Finset.mem_sdiff.mp hx
    rw [Finset.mem_compl, Finset.mem_union, Finset.mem_union]
    push Not
    exact ⟨⟨fun h ↦ hxB (hA'B h), fun h ↦ Finset.disjoint_left.mp hAC (hB'A h) hxC⟩,
      fun h ↦ Finset.disjoint_left.mp hAC (hC'A h) hxC⟩
  let A_star : Finset W := (B \ A').subtype (· ∈ (U : Set V))
  let Q_star : Finset W := (C \ B).subtype (· ∈ (U : Set V))
  have hA_star_card : A_star.card = s_star := by
    rw [Finset.card_subtype,
      Finset.filter_true_of_mem fun x hx ↦ Finset.mem_coe.mpr (hBA'_sub_U hx),
      Finset.card_sdiff_of_subset hA'B, hB_card, hA'_card]
    omega
  have hA_star_ind : G_star.IsIndepSet (A_star : Set W) := by
    intro x hx y hy hne hadj
    exact hB_ind (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hx)).1
      (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hy)).1 (fun h ↦ hne (Subtype.ext h)) hadj
  -- Check `α(G* - A*) ≤ s*` via `J ∪ B'`.
  have hN_B' : ∀ b' ∈ B', H.neighborFinset b' = B := fun b' hb' ↦
    neighborFinset_eq_of_forall_adj_of_indepNum_le hcf hind.le hB_card (hK_B b' hb')
  have hN_C' : ∀ c' ∈ C', H.neighborFinset c' = C := fun c' hc' ↦
    neighborFinset_eq_of_forall_adj_of_indepNum_le hcf hind.le hC_card (hK_C c' hc')
  have hGA_star_indep : (G_star.induce (A_star : Set W)ᶜ).indepNum ≤ s_star := by
    obtain ⟨J₀, hJ₀_ind, hJ₀_card⟩ :=
      (G_star.induce (A_star : Set W)ᶜ).exists_isNIndepSet_indepNum
    rw [← hJ₀_card]
    let emb : ↥((A_star : Set W)ᶜ) ↪ V :=
      ⟨fun z ↦ z.1.1, fun z₁ z₂ h ↦ Subtype.ext (Subtype.ext h)⟩
    let J : Finset V := J₀.map emb
    have hJ_not_B : ∀ v ∈ J, v ∉ B := by
      intro v hv hvB
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hv
      have hzU : z.1.1 ∈ U := z.1.2
      have hznotA' : z.1.1 ∉ A' := fun h ↦
        (Finset.mem_compl.mp hzU) (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      exact z.2 (Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr ⟨hvB, hznotA'⟩))
    have hJB'_disj : Disjoint J B' := by
      rw [Finset.disjoint_left]
      intro v hv hvB'
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hv
      exact (Finset.mem_compl.mp z.1.2)
        (Finset.mem_union_left _ (Finset.mem_union_right _ hvB'))
    have hJB'_ind : H.IsIndepSet (((J ∪ B' : Finset V) : Set V)) := by
      intro u hu v hv huv hadj
      rw [Finset.coe_union, Set.mem_union] at hu hv
      rcases hu with huJ | huB'
      · rcases hv with hvJ | hvB'
        · obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_map.mp huJ
          obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_map.mp hvJ
          exact hJ₀_ind hz₁ hz₂ (fun h ↦ huv (congrArg emb h)) hadj
        · have huB : u ∈ B := hN_B' v hvB' ▸ (H.mem_neighborFinset v u).mpr (H.adj_symm hadj)
          exact hJ_not_B u huJ huB
      · rcases hv with hvJ | hvB'
        · have hvB : v ∈ B := hN_B' u huB' ▸ (H.mem_neighborFinset u v).mpr hadj
          exact hJ_not_B v hvJ hvB
        · exact hA_ind (hB'A huB') (hB'A hvB') huv hadj
    have hle_s : (J ∪ B').card ≤ s := hind ▸ hJB'_ind.card_le_indepNum
    rw [Finset.card_union_of_disjoint hJB'_disj, Finset.card_map, hB'_card] at hle_s
    omega
  -- Show `Z* ⊆ (A ∪ B ∪ C)ᶜ`.
  have hZ_star_not_ABC : ∀ x : W, s_star < G_star.degree x → x.1 ∉ A ∪ B ∪ C := by
    intro x hdeg hxABC
    have hdeg_H : H.degree x.1 ≤ s := hind ▸ hcf.degree_le_indepNum x.1
    have hdeg' : s_star < (H.induce (U : Set V)).degree x := by
      convert hdeg
    rw [Finset.mem_union, Finset.mem_union] at hxABC
    rcases hxABC with (hxA | hxB) | hxC
    · have hAU : Disjoint A' U :=
        disjoint_compl_right.mono_left
          (Finset.subset_union_left.trans Finset.subset_union_left)
      have h := degree_induce_le_sub_of_subset_del hAU fun a' ha' ↦ hK_A a' ha' x.1 hxA
      rw [hA'_card] at h; dsimp [s_star] at hdeg'; omega
    · have hBU : Disjoint B' U :=
        disjoint_compl_right.mono_left
          (Finset.subset_union_right.trans Finset.subset_union_left)
      have h := degree_induce_le_sub_of_subset_del hBU fun b' hb' ↦ hK_B b' hb' x.1 hxB
      rw [hB'_card] at h; dsimp [s_star] at hdeg'; omega
    · have hCU : Disjoint C' U :=
        disjoint_compl_right.mono_left Finset.subset_union_right
      have h := degree_induce_le_sub_of_subset_del hCU fun c' hc' ↦ hK_C c' hc' x.1 hxC
      rw [hC'_card] at h; dsimp [s_star] at hdeg'; omega
  have hQ_star_sub : (Q_star : Set W) ⊆
      ((A_star : Set W) ∪ {x : W | x ∉ A_star ∧ s_star < G_star.degree x})ᶜ := by
    intro x hx
    obtain ⟨hxC, hxnotB⟩ := Finset.mem_sdiff.mp (Finset.mem_subtype.mp hx)
    rintro (hxA_star | ⟨_, hdeg⟩)
    · exact hxnotB (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hxA_star)).1
    · exact hZ_star_not_ABC x hdeg (Finset.mem_union_right _ hxC)
  have hQ_star_card : 3 * s_star - Fintype.card W ≤ Q_star.card := by
    rw [hW_card, Finset.card_subtype,
      Finset.filter_true_of_mem fun x hx ↦ Finset.mem_coe.mpr (hCB_sub_U hx)]
    have h := Finset.card_sdiff_add_card_inter C B
    rw [Finset.inter_comm] at h
    omega
  -- Verify matchability of every independent `Z' ⊆ Z*` into `(A* ∪ Z' ∪ Q*)ᶜ`.
  have hmatch : ∀ Z' : Set W, Z' ⊆ {x : W | x ∉ A_star ∧ s_star < G_star.degree x} →
      G_star.IsIndepSet Z' →
      G_star.IsMatchableInto Z' ((A_star : Set W) ∪ Z' ∪ (Q_star : Set W))ᶜ := by
    intro Z' hZ'_sub hZ'_ind
    let embW : W ↪ V := Function.Embedding.subtype _
    let Z'_fin : Finset V := Z'.toFinset.map embW
    have hmem_Z'_fin : ∀ z ∈ Z', z.1 ∈ Z'_fin := fun z hz ↦
      Finset.mem_map.mpr ⟨z, Set.mem_toFinset.mpr hz, rfl⟩
    have hZ'_not_ABC : ∀ v ∈ Z'_fin, v ∉ A ∪ B ∪ C := by
      intro v hv
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hv
      exact hZ_star_not_ABC z (hZ'_sub (Set.mem_toFinset.mp hz)).2
    have hAZ'_disj : Disjoint A Z'_fin :=
      Finset.disjoint_right.mpr fun v hv hA ↦
        hZ'_not_ABC v hv (Finset.mem_union_left _ (Finset.mem_union_left _ hA))
    have hZ'_H_ind : H.IsIndepSet (Z'_fin : Set V) := by
      intro u hu v hv hne hadj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
      exact hZ'_ind (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy)
        (fun h ↦ hne (congrArg embW h)) hadj
    have hm_H := hA_ind.isMatchableInto_of_card_eq_indepNum hAZ'_disj hZ'_H_ind
      (hA_card.trans hind.symm)
    obtain ⟨_, f, hf_A, hf_inj, hf_adj⟩ := isMatchableInto_iff_exists_injOn.mp hm_H
    have hf_U : ∀ z ∈ Z', f z.1 ∈ U := by
      intro z hz
      have hz_fin : z.1 ∈ Z'_fin := hmem_Z'_fin z hz
      have hfzA : f z.1 ∈ A := hf_A hz_fin
      have hadj : H.Adj z.1 (f z.1) := hf_adj z.1 hz_fin
      have hz_not : z.1 ∉ A ∪ B ∪ C := hZ'_not_ABC z.1 hz_fin
      rw [Finset.mem_compl, Finset.mem_union, Finset.mem_union]
      push Not
      refine ⟨⟨fun hA' ↦ Finset.disjoint_left.mp hAB hfzA (hA'B hA'), fun hB' ↦ ?_⟩, fun hC' ↦ ?_⟩
      · have hzB : z.1 ∈ B :=
          hN_B' (f z.1) hB' ▸ (H.mem_neighborFinset (f z.1) z.1).mpr (H.adj_symm hadj)
        exact hz_not (Finset.mem_union_left _ (Finset.mem_union_right _ hzB))
      · have hzC : z.1 ∈ C :=
          hN_C' (f z.1) hC' ▸ (H.mem_neighborFinset (f z.1) z.1).mpr (H.adj_symm hadj)
        exact hz_not (Finset.mem_union_right _ hzC)
    let g : W → W := fun z ↦ if hz : z ∈ Z' then ⟨f z.1, hf_U z hz⟩ else z
    have hg_val : ∀ {z : W}, z ∈ Z' → (g z).1 = f z.1 := fun hz ↦ by simp [g, hz]
    have hg_compl : ∀ z ∈ Z', g z ∈ ((A_star : Set W) ∪ Z' ∪ (Q_star : Set W))ᶜ := by
      intro z hz
      have hfzA : f z.1 ∈ A := hf_A (hmem_Z'_fin z hz)
      have hgz_val : (g z).1 = f z.1 := hg_val hz
      rintro ((hA_s | hZ') | hQ_s)
      · have hB_mem : (g z).1 ∈ B := (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hA_s)).1
        exact Finset.disjoint_left.mp hAB hfzA (hgz_val ▸ hB_mem)
      · exact hZ'_not_ABC (g z).1 (hmem_Z'_fin (g z) hZ')
          (Finset.mem_union_left _ (Finset.mem_union_left _ (hgz_val ▸ hfzA)))
      · have hC_mem : (g z).1 ∈ C := (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hQ_s)).1
        exact Finset.disjoint_left.mp hAC hfzA (hgz_val ▸ hC_mem)
    have hdisj_Z'_compl : Disjoint Z' (((A_star : Set W) ∪ Z' ∪ (Q_star : Set W))ᶜ) :=
      Set.disjoint_left.mpr fun z hz hc ↦ hc (Or.inl (Or.inr hz))
    refine isMatchableInto_iff_exists_injOn.mpr ⟨hdisj_Z'_compl, g, hg_compl, ?_, ?_⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      have hval : f z₁.1 = f z₂.1 := by
        rw [← hg_val hz₁, ← hg_val hz₂, heq]
      exact Subtype.ext (hf_inj (hmem_Z'_fin z₁ hz₁) (hmem_Z'_fin z₂ hz₂) hval)
    · intro z hz
      change H.Adj z.1 (g z).1
      rw [hg_val hz]
      exact hf_adj z.1 (hmem_Z'_fin z hz)
  have hbound := card_edgeFinset_le_andrasfaiQuad_two_of_isMatchableInto
    h3s_star h2s_star hG_star_cf hA_star_ind hA_star_card hGA_star_indep hQ_star_sub
    hQ_star_card hmatch
  have hbound' : ((H.induce ((U : Finset V) : Set V)).edgeFinset.card : ℤ) ≤
      andrasfaiQuad 2 (Fintype.card W) s_star := by
    convert hbound
  rw [hW_card, andrasfaiQuad_two] at hbound'
  have hn_star_Z : (n_star : ℤ) = 4 * (n : ℤ) - 9 * s := by dsimp [n_star]; omega
  have hs_star_Z : (s_star : ℤ) = (n : ℤ) - 2 * s := by dsimp [s_star]; omega
  rw [hn_star_Z, hs_star_Z] at hbound'
  linarith

/-- Edge-count bound for three maximum independent sets with one disjoint from the other two: if
`G` is a triangle-free graph on `n = Fintype.card V` vertices with `α(G) = s` containing three
independent `s`-sets `A, B, C` such that `A ∩ B = ∅`, `A ∩ C = ∅`, and `|B ∩ C| ≤ n - 2s`, then
`e(G) ≤ 3n^2 - 15ns + 20s^2`. -/
theorem card_edgeFinset_le_wagner_of_disjoint_three_indepSets {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} {A B C : Finset V}
    (hcf : G.CliqueFree 3) (hind : G.indepNum = s)
    (hA_ind : G.IsIndepSet (A : Set V)) (hB_ind : G.IsIndepSet (B : Set V))
    (hC_ind : G.IsIndepSet (C : Set V))
    (hA_card : A.card = s) (hB_card : B.card = s) (hC_card : C.card = s)
    (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : (((B : Set V) ∩ (C : Set V)).ncard : ℤ) ≤ Fintype.card V - 2 * (s : ℤ)) :
    (G.edgeFinset.card : ℤ) ≤
      3 * (Fintype.card V : ℤ) ^ 2 - 15 * Fintype.card V * s + 20 * (s : ℤ) ^ 2 := by
  by_cases hstrict : 3 * Fintype.card V < 8 * s ∧ 5 * s < 2 * Fintype.card V
  · rcases hstrict with ⟨hlo, hhi⟩
    classical
    have h3s : Fintype.card V ≤ 3 * s := by omega
    obtain ⟨H, _, A', B', C', hH_cf, hH_ind, hGH_edges, hHA, hHB, _, hA'B, _,
        hB'A, hC'A, hB'C', hA'_card, hB'_card, hC'_card, hK_A, hK_B, hK_C⟩ :=
      exists_triple_cores_of_disjoint_three_indepSets h3s hcf hind hA_ind hB_ind hC_ind
        hA_card hB_card hC_card hAB hAC hBC
    have hBC_card : (B ∩ C).card ≤ Fintype.card V - 2 * s := by
      have hcoe : ((B : Set V) ∩ (C : Set V)).ncard = (B ∩ C).card := by
        rw [← Finset.coe_inter, Set.ncard_coe_finset]
      omega
    have hres := card_edgeFinset_induce_compl_triple_cores_le hlo hhi hH_cf hH_ind hHA hHB
      hA_card hB_card hC_card hAB hAC hBC_card hA'B hB'A hC'A hB'C'
      hA'_card hB'_card hC'_card hK_A hK_B hK_C
    set S_del : Finset V := A' ∪ B' ∪ C'
    have hA'_BC : Disjoint A' (B' ∪ C') := by
      rw [Finset.disjoint_union_right]
      exact ⟨(hAB.mono_left hB'A).symm.mono_left hA'B, (hAB.mono_left hC'A).symm.mono_left hA'B⟩
    have hN_A' : ∀ a' ∈ A', H.neighborFinset a' = A := fun a' ha' ↦
      neighborFinset_eq_of_forall_adj_of_indepNum_le hH_cf hH_ind.le hA_card (hK_A a' ha')
    have hN_B' : ∀ b' ∈ B', H.neighborFinset b' = B := fun b' hb' ↦
      neighborFinset_eq_of_forall_adj_of_indepNum_le hH_cf hH_ind.le hB_card (hK_B b' hb')
    have hN_C' : ∀ c' ∈ C', H.neighborFinset c' = C := fun c' hc' ↦
      neighborFinset_eq_of_forall_adj_of_indepNum_le hH_cf hH_ind.le hC_card (hK_C c' hc')
    have hdeg_sum : ∑ x ∈ S_del, H.degree x = 3 * s * (3 * s - Fintype.card V) := by
      have hdeg_eq : ∀ x ∈ S_del, H.degree x = s := by
        intro x hx
        rw [← H.card_neighborFinset_eq_degree]
        rcases Finset.mem_union.mp hx with hxAB' | hxC'
        · rcases Finset.mem_union.mp hxAB' with hxA' | hxB'
          · rw [hN_A' x hxA', hA_card]
          · rw [hN_B' x hxB', hB_card]
        · rw [hN_C' x hxC', hC_card]
      have hS_card : S_del.card = 3 * (3 * s - Fintype.card V) := by
        dsimp [S_del]
        rw [Finset.union_assoc, Finset.card_union_of_disjoint hA'_BC,
          Finset.card_union_of_disjoint hB'C', hA'_card, hB'_card, hC'_card]
        omega
      rw [Finset.sum_congr rfl hdeg_eq, Finset.sum_const, hS_card, smul_eq_mul]
      ring
    -- Inside `S_del`, `A'` and `B' ∪ C'` form a complete bipartite graph of size `2(3s - n)^2`.
    have hind_S_del :
        2 * (H.induce (S_del : Set V)).edgeFinset.card =
          4 * (3 * s - Fintype.card V) ^ 2 := by
      rw [← (H.induce (S_del : Set V)).sum_degrees_eq_twice_card_edges]
      have hdeg_in : ∀ x : ↥(S_del : Set V),
          (H.induce (S_del : Set V)).degree x =
            if x.1 ∈ A' then 2 * (3 * s - Fintype.card V) else 3 * s - Fintype.card V := by
        intro x
        rw [← card_neighborFinset_eq_degree]
        split_ifs with hxA'
        · have heq : (H.induce (S_del : Set V)).neighborFinset x =
              (B' ∪ C').subtype (· ∈ (S_del : Set V)) := by
            ext y
            simp only [mem_neighborFinset, induce_adj, Finset.mem_subtype, Finset.mem_union]
            refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
            · have hyA : y.1 ∈ A := hN_A' x.1 hxA' ▸ (H.mem_neighborFinset x.1 y.1).mpr hy
              rcases Finset.mem_union.mp y.2 with hyAB' | hyC'
              · rcases Finset.mem_union.mp hyAB' with hyA' | hyB'
                · exact False.elim (Finset.disjoint_left.mp hAB hyA (hA'B hyA'))
                · exact Or.inl hyB'
              · exact Or.inr hyC'
            · rcases hy with hyB' | hyC'
              · exact hK_A x.1 hxA' y.1 (hB'A hyB')
              · exact hK_A x.1 hxA' y.1 (hC'A hyC')
          rw [heq, Finset.card_subtype, Finset.filter_true_of_mem]
          · rw [Finset.card_union_of_disjoint hB'C', hB'_card, hC'_card]; omega
          · intro v hv
            rw [Finset.mem_coe]
            rcases Finset.mem_union.mp hv with hvB' | hvC'
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hvB')
            · exact Finset.mem_union_right _ hvC'
        · have hxBC : x.1 ∈ B' ∪ C' := by
            rcases Finset.mem_union.mp x.2 with hxAB' | hxC'
            · rcases Finset.mem_union.mp hxAB' with h1 | h2
              · exact False.elim (hxA' h1)
              · exact Finset.mem_union_left _ h2
            · exact Finset.mem_union_right _ hxC'
          have hxA_mem : x.1 ∈ A :=
            (Finset.mem_union.mp hxBC).elim (fun h ↦ hB'A h) (fun h ↦ hC'A h)
          have heq : (H.induce (S_del : Set V)).neighborFinset x =
              A'.subtype (· ∈ (S_del : Set V)) := by
            ext y
            simp only [mem_neighborFinset, induce_adj, Finset.mem_subtype]
            refine ⟨fun hy ↦ ?_, fun hy ↦ H.adj_symm (hK_A y.1 hy x.1 hxA_mem)⟩
            rcases Finset.mem_union.mp y.2 with hyAB' | hyC'
            · rcases Finset.mem_union.mp hyAB' with hyA' | hyB'
              · exact hyA'
              · exact False.elim (hHA hxA_mem (hB'A hyB') hy.ne hy)
            · exact False.elim (hHA hxA_mem (hC'A hyC') hy.ne hy)
          rw [heq, Finset.card_subtype, Finset.filter_true_of_mem, hA'_card]
          intro v hv
          exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
      simp_rw [hdeg_in]
      have hsum_coe : (∑ x : ↥(S_del : Set V),
          if x.1 ∈ A' then 2 * (3 * s - Fintype.card V) else 3 * s - Fintype.card V) =
          ∑ v ∈ S_del,
            if v ∈ A' then 2 * (3 * s - Fintype.card V) else 3 * s - Fintype.card V :=
        Finset.sum_coe_sort S_del
          (fun v ↦ if v ∈ A' then 2 * (3 * s - Fintype.card V) else 3 * s - Fintype.card V)
      rw [hsum_coe]
      have hS_eq : S_del = A' ∪ (B' ∪ C') := Finset.union_assoc A' B' C'
      rw [hS_eq, Finset.sum_union hA'_BC]
      have h1 : (∑ v ∈ A',
          if v ∈ A' then 2 * (3 * s - Fintype.card V) else 3 * s - Fintype.card V) =
          A'.card * (2 * (3 * s - Fintype.card V)) := by
        rw [Finset.sum_congr (g := fun _ ↦ 2 * (3 * s - Fintype.card V)) rfl
            fun v hv ↦ by simp [hv], Finset.sum_const, smul_eq_mul]
      have h2 : (∑ v ∈ B' ∪ C',
          if v ∈ A' then 2 * (3 * s - Fintype.card V) else 3 * s - Fintype.card V) =
          (B' ∪ C').card * (3 * s - Fintype.card V) := by
        rw [Finset.sum_congr (g := fun _ ↦ 3 * s - Fintype.card V) rfl
            fun v hv ↦ by simp [Finset.disjoint_right.mp hA'_BC hv],
          Finset.sum_const, smul_eq_mul]
      rw [h1, h2, Finset.card_union_of_disjoint hB'C', hA'_card, hB'_card, hC'_card]
      ring
    have hid := card_edgeFinset_induce_compl_add_sum_degree H S_del
    rw [hdeg_sum] at hid
    have hH_bound : (H.edgeFinset.card : ℤ) ≤
        3 * (Fintype.card V : ℤ) ^ 2 - 15 * Fintype.card V * s + 20 * (s : ℤ) ^ 2 := by
      have hidZ : ((H.induce ((S_delᶜ : Finset V) : Set V)).edgeFinset.card : ℤ) +
          3 * (s : ℤ) * (3 * (s : ℤ) - Fintype.card V) =
          (H.edgeFinset.card : ℤ) + 2 * (3 * (s : ℤ) - Fintype.card V) ^ 2 := by
        have hmul : 2 * ((H.induce (S_del : Set V)).edgeFinset.card : ℤ) =
            4 * (3 * (s : ℤ) - Fintype.card V) ^ 2 := by
          have := congrArg (Nat.cast (R := ℤ)) hind_S_del
          push_cast [Nat.cast_sub h3s] at this
          exact this
        have hid' := congrArg (Nat.cast (R := ℤ)) hid
        push_cast [Nat.cast_sub h3s] at hid'
        linarith
      linarith
    exact (Int.ofNat_le.mpr hGH_edges).trans hH_bound
  · exact card_edgeFinset_le_wagner_of_not_strict_wagner hcf hind.le hstrict

end DisjointThreeSets

/-! ### 3. Three Independent Sets with Intersecting Third Set -/

section InterThreeSets

private lemma card_inter_ge_core_of_inter_nonempty {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {s : ℕ} {X C X' : Finset V}
    (hcf : G.CliqueFree 3) (hind : G.indepNum = s)
    (hC_ind : G.IsIndepSet (C : Set V)) (hX'_ind : G.IsIndepSet (X' : Set V))
    (hX_card : X.card = s) (hC_card : C.card = s)
    (hK_X : ∀ x' ∈ X', ∀ x ∈ X, G.Adj x' x)
    (hXC_ne : (X ∩ C).Nonempty) :
    Disjoint C X' ∧ X'.card ≤ (X ∩ C).card := by
  cases nonempty_fintype V
  classical
  obtain ⟨x₀, hx₀⟩ := hXC_ne
  obtain ⟨hx₀X, hx₀C⟩ := Finset.mem_inter.mp hx₀
  have hdisj_CX' : Disjoint C X' := by
    rw [Finset.disjoint_left]
    intro c hc hx'
    have hadj : G.Adj c x₀ := hK_X c hx' x₀ hx₀X
    exact hC_ind hc hx₀C hadj.ne hadj
  have hN_X' : ∀ x' ∈ X', G.neighborFinset x' = X := fun x' hx' ↦
    neighborFinset_eq_of_forall_adj_of_indepNum_le hcf hind.le hX_card (hK_X x' hx')
  have hCX'_ind : G.IsIndepSet ((((C \ X) ∪ X' : Finset V) : Set V)) := by
    intro u hu v hv huv hadj
    rw [Finset.coe_union, Set.mem_union] at hu hv
    rcases hu with huC | huX'
    · rcases hv with hvC | hvX'
      · exact hC_ind (Finset.mem_sdiff.mp huC).1 (Finset.mem_sdiff.mp hvC).1 huv hadj
      · have huX : u ∈ X := hN_X' v hvX' ▸ (G.mem_neighborFinset v u).mpr (G.adj_symm hadj)
        exact (Finset.mem_sdiff.mp huC).2 huX
    · rcases hv with hvC | hvX'
      · have hvX : v ∈ X := hN_X' u huX' ▸ (G.mem_neighborFinset u v).mpr hadj
        exact (Finset.mem_sdiff.mp hvC).2 hvX
      · exact hX'_ind huX' hvX' huv hadj
  have hdisj_sdiff : Disjoint (C \ X) X' := hdisj_CX'.mono_left sdiff_le
  have hle_s : ((C \ X) ∪ X').card ≤ s := hind ▸ hCX'_ind.card_le_indepNum
  rw [Finset.card_union_of_disjoint hdisj_sdiff] at hle_s
  have hC_split := Finset.card_sdiff_add_card_inter C X
  rw [Finset.inter_comm, hC_card] at hC_split
  exact ⟨hdisj_CX', by omega⟩

private lemma disjoint_abc_core {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B C : Finset V}
    (hA_ind : G.IsIndepSet (A : Set V)) (hB_ind : G.IsIndepSet (B : Set V))
    (hCA_ne : (A ∩ C).Nonempty) (hCB_ne : (B ∩ C).Nonempty) :
    Disjoint (A ∪ B ∪ C) (Finset.univ.filter fun q : V ↦ G.neighborFinset q = C) := by
  obtain ⟨a₀, ha₀⟩ := hCA_ne
  obtain ⟨b₀, hb₀⟩ := hCB_ne
  obtain ⟨ha₀A, ha₀C⟩ := Finset.mem_inter.mp ha₀
  obtain ⟨hb₀B, hb₀C⟩ := Finset.mem_inter.mp hb₀
  rw [Finset.disjoint_right]
  intro q hq hqABC
  have hNq : G.neighborFinset q = C := (Finset.mem_filter.mp hq).2
  rcases Finset.mem_union.mp hqABC with hqAB | hqC
  · rcases Finset.mem_union.mp hqAB with hqA | hqB
    · have hadj : G.Adj q a₀ := (G.mem_neighborFinset q a₀).mp (hNq ▸ ha₀C)
      exact hA_ind hqA ha₀A hadj.ne hadj
    · have hadj : G.Adj q b₀ := (G.mem_neighborFinset q b₀).mp (hNq ▸ hb₀C)
      exact hB_ind hqB hb₀B hadj.ne hadj
  · exact (G.notMem_neighborFinset_self q) (hNq ▸ hqC)

/-- Single-vertex Zykov symmetrisation step for a vertex `q` outside `A ∪ B ∪ C` whose neighbor set
differs from `C` in the strict Wagner regime `3n < 8s`: either `G' = G.genZykovSymm C {q}` preserves
all hypotheses with `α(G') = s`, `e(G) ≤ e(G')`, and strictly larger `{v : N(v) = C}`, or `G`
already satisfies `e(G) ≤ 3n^2 - 15ns + 20s^2`. -/
theorem exists_symmetrized_or_le_wagner_of_notMem_core {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} {A B C A' B' : Finset V} {q : V}
    (hlo : 3 * Fintype.card V < 8 * s)
    (hcf : G.CliqueFree 3) (hind : G.indepNum = s)
    (hAB : Disjoint A B)
    (hA_ind : G.IsIndepSet (A : Set V)) (hB_ind : G.IsIndepSet (B : Set V))
    (hC_ind : G.IsIndepSet (C : Set V))
    (hA_card : A.card = s) (hB_card : B.card = s) (hC_card : C.card = s)
    (hA'B : A' ⊆ B) (hB'A : B' ⊆ A)
    (hA'_card : A'.card = 3 * s - Fintype.card V)
    (hB'_card : B'.card = 3 * s - Fintype.card V)
    (hK_A : ∀ a' ∈ A', ∀ a ∈ A, G.Adj a' a)
    (hK_B : ∀ b' ∈ B', ∀ b ∈ B, G.Adj b' b)
    (hCA_ne : (A ∩ C).Nonempty) (hCB_ne : (B ∩ C).Nonempty)
    (hq_not_ABC : q ∉ A ∪ B ∪ C)
    (hq_not_Q : G.neighborFinset q ≠ C) :
    ((G.edgeFinset.card : ℤ) ≤
      3 * (Fintype.card V : ℤ) ^ 2 - 15 * Fintype.card V * s + 20 * (s : ℤ) ^ 2) ∨
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      G'.CliqueFree 3 ∧
      G'.indepNum = s ∧
      G.edgeFinset.card ≤ G'.edgeFinset.card ∧
      G'.IsIndepSet (A : Set V) ∧ G'.IsIndepSet (B : Set V) ∧ G'.IsIndepSet (C : Set V) ∧
      (∀ a' ∈ A', ∀ a ∈ A, G'.Adj a' a) ∧
      (∀ b' ∈ B', ∀ b ∈ B, G'.Adj b' b) ∧
      (Finset.univ.filter fun v : V ↦ G.neighborFinset v = C).card <
        (Finset.univ.filter fun v : V ↦ G'.neighborFinset v = C).card := by
  classical
  have hqA : q ∉ A := fun h ↦ hq_not_ABC (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hqB : q ∉ B := fun h ↦ hq_not_ABC (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hqC : q ∉ C := fun h ↦ hq_not_ABC (Finset.mem_union_right _ h)
  have hdisj_Cq : Disjoint C ({q} : Finset V) := Finset.disjoint_singleton_right.mpr hqC
  have hdisj_Cq_coe : Disjoint (C : Set V) (({q} : Finset V) : Set V) :=
    Finset.disjoint_coe.mpr hdisj_Cq
  let G' : SimpleGraph V := G.genZykovSymm (C : Set V) (({q} : Finset V) : Set V)
  have hG'_cf : G'.CliqueFree 3 := hcf.genZykovSymm_three hdisj_Cq_coe hC_ind
  have hG'_edges : G.edgeFinset.card ≤ G'.edgeFinset.card := by
    convert card_edgeFinset_le_genZykovSymm hdisj_Cq fun v _ ↦
      (hcf.degree_le_indepNum v).trans (hind.trans hC_card.symm).le
  have hA' : G'.IsIndepSet (A : Set V) := by
    intro u hu v hv huv hadj
    rw [genZykovSymm_adj_of_disjoint hdisj_Cq_coe] at hadj
    rcases hadj with ⟨_, _, hadjG⟩ | ⟨_, hvq⟩ | ⟨huq, _⟩
    · exact hA_ind hu hv huv hadjG
    · exact hqA (Finset.mem_singleton.mp hvq ▸ hv)
    · exact hqA (Finset.mem_singleton.mp huq ▸ hu)
  have hB' : G'.IsIndepSet (B : Set V) := by
    intro u hu v hv huv hadj
    rw [genZykovSymm_adj_of_disjoint hdisj_Cq_coe] at hadj
    rcases hadj with ⟨_, _, hadjG⟩ | ⟨_, hvq⟩ | ⟨huq, _⟩
    · exact hB_ind hu hv huv hadjG
    · exact hqB (Finset.mem_singleton.mp hvq ▸ hv)
    · exact hqB (Finset.mem_singleton.mp huq ▸ hu)
  have hC' : G'.IsIndepSet (C : Set V) := hC_ind.genZykovSymm_left hdisj_Cq_coe
  have hK_A' : ∀ a' ∈ A', ∀ a ∈ A, G'.Adj a' a := fun a' ha' a ha ↦
    (genZykovSymm_adj_of_disjoint hdisj_Cq_coe).mpr
      (Or.inl ⟨Finset.mem_singleton.not.mpr fun h ↦ hqB (h ▸ hA'B ha'),
        Finset.mem_singleton.not.mpr fun h ↦ hqA (h ▸ ha), hK_A a' ha' a ha⟩)
  have hK_B' : ∀ b' ∈ B', ∀ b ∈ B, G'.Adj b' b := fun b' hb' b hb ↦
    (genZykovSymm_adj_of_disjoint hdisj_Cq_coe).mpr
      (Or.inl ⟨Finset.mem_singleton.not.mpr fun h ↦ hqA (h ▸ hB'A hb'),
        Finset.mem_singleton.not.mpr fun h ↦ hqB (h ▸ hb), hK_B b' hb' b hb⟩)
  -- Compare `G'.indepNum` with `s`.
  have hs_le_G' : s ≤ G'.indepNum := hC_card ▸ hC'.card_le_indepNum
  rcases eq_or_lt_of_le hs_le_G' with hG'_eq | hG'_gt
  · refine Or.inr ⟨G', inferInstance, hG'_cf, hG'_eq.symm, hG'_edges, hA', hB', hC',
      hK_A', hK_B', ?_⟩
    set Q_G : Finset V := Finset.univ.filter fun v : V ↦ G.neighborFinset v = C
    set Q_G' : Finset V := Finset.univ.filter fun v : V ↦ G'.neighborFinset v = C
    have hdisj_Q := disjoint_abc_core hA_ind hB_ind hCA_ne hCB_ne
    have hq_not_QG : q ∉ Q_G := fun h ↦ hq_not_Q (Finset.mem_filter.mp h).2
    have hq_mem_QG' : q ∈ Q_G' := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ q, ?_⟩
      simpa using G.neighborFinset_genZykovSymm_of_mem_right hdisj_Cq (Finset.mem_singleton_self q)
    have hQG_sub : insert q Q_G ⊆ Q_G' := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huQ
      · exact hq_mem_QG'
      · have hu_ne_q : u ≠ q := fun h ↦ hq_not_QG (h ▸ huQ)
        have hu_not_C : u ∉ C := fun hc ↦
          Finset.disjoint_right.mp hdisj_Q huQ (Finset.mem_union_right _ hc)
        have hNu : G.neighborFinset u = C := (Finset.mem_filter.mp huQ).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ u, ?_⟩
        ext v
        rw [mem_neighborFinset, genZykovSymm_adj_of_disjoint hdisj_Cq_coe]
        simp only [Finset.mem_coe, Finset.mem_singleton]
        refine ⟨?_, fun hvC ↦ Or.inl ⟨hu_ne_q, fun hvq ↦ hqC (hvq ▸ hvC),
          (G.mem_neighborFinset u v).mp (hNu ▸ hvC)⟩⟩
        rintro (⟨_, _, hadjG⟩ | ⟨huC, _⟩ | ⟨huq, _⟩)
        · exact hNu ▸ (G.mem_neighborFinset u v).mpr hadjG
        · exact False.elim (hu_not_C huC)
        · exact False.elim (hu_ne_q huq)
    exact (Finset.card_lt_card
      ⟨Finset.subset_insert q Q_G, fun h ↦ hq_not_QG (h (Finset.mem_insert_self q Q_G))⟩).trans_le
      (Finset.card_le_card hQG_sub)
  · -- `G'.indepNum > s`: extract `D` independent in `G` of size `s` disjoint from `C`.
    obtain ⟨I₀, hI₀, hI₀_card⟩ := G'.exists_isNIndepSet_indepNum
    have hs1 : s + 1 ≤ I₀.card := by omega
    obtain ⟨D', hD'_sub, hD'_card⟩ := Finset.exists_subset_card_eq hs1
    have hD'_ind : G'.IsIndepSet (D' : Set V) := hI₀.mono (Finset.coe_subset.mpr hD'_sub)
    have hqD' : q ∈ D' := by
      by_contra hqD'
      have hdisj_D'q : Disjoint (D' : Set V) (({q} : Finset V) : Set V) := by
        rw [Finset.coe_singleton, Set.disjoint_singleton_right, Finset.mem_coe]; exact hqD'
      have hD'_G : G.IsIndepSet (D' : Set V) := hD'_ind.of_genZykovSymm_of_disjoint_right hdisj_D'q
      have hle : D'.card ≤ s := hind ▸ hD'_G.card_le_indepNum
      omega
    let D : Finset V := D'.erase q
    have hD_card : D.card = s := by rw [Finset.card_erase_of_mem hqD', hD'_card]; omega
    have hD_disj_q : Disjoint (D : Set V) (({q} : Finset V) : Set V) := by
      rw [Finset.coe_singleton, Set.disjoint_singleton_right, Finset.mem_coe]
      exact Finset.notMem_erase q D'
    have hD_G' : G'.IsIndepSet (D : Set V) :=
      hD'_ind.mono (Finset.coe_subset.mpr (Finset.erase_subset q D'))
    have hD_G : G.IsIndepSet (D : Set V) :=
      hD_G'.of_genZykovSymm_of_disjoint_right hD_disj_q
    have hCD : Disjoint C D := by
      rw [Finset.disjoint_left]
      intro c hc hd
      have hd_ne : c ≠ q := fun h ↦ hqC (h ▸ hc)
      have hadj : G'.Adj c q :=
        (genZykovSymm_adj_of_disjoint hdisj_Cq_coe).mpr
          (Or.inr (Or.inl ⟨hc, Finset.mem_singleton_self q⟩))
      exact hD'_ind (Finset.mem_of_mem_erase hd) hqD' hd_ne hadj
    obtain ⟨hCA'_disj, hAC_ge⟩ := card_inter_ge_core_of_inter_nonempty hcf hind hC_ind
      (hB_ind.mono (Finset.coe_subset.mpr hA'B)) hA_card hC_card hK_A hCA_ne
    obtain ⟨hCB'_disj, hBC_ge⟩ := card_inter_ge_core_of_inter_nonempty hcf hind hC_ind
      (hA_ind.mono (Finset.coe_subset.mpr hB'A)) hB_card hC_card hK_B hCB_ne
    -- `|A'| + |B'| + |C| + |D| = 8s - 2n > n`, so `D` meets `A' ∪ B'`.
    have hA'B'_disj : Disjoint A' B' := (hAB.mono_left hB'A).symm.mono_left hA'B
    have hmeet_D : ((A' ∪ B') ∩ D).Nonempty := by
      by_contra hnot_ne
      rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hnot_ne
      have hC_A'B' : Disjoint C (A' ∪ B') := Finset.disjoint_union_right.mpr ⟨hCA'_disj, hCB'_disj⟩
      have hCu_D : Disjoint (C ∪ (A' ∪ B')) D := Finset.disjoint_union_left.mpr ⟨hCD, hnot_ne⟩
      have hcard_u := Finset.card_le_univ ((C ∪ (A' ∪ B')) ∪ D)
      rw [Finset.card_union_of_disjoint hCu_D, Finset.card_union_of_disjoint hC_A'B',
        Finset.card_union_of_disjoint hA'B'_disj, hC_card, hA'_card, hB'_card, hD_card] at hcard_u
      omega
    obtain ⟨v, hv⟩ := hmeet_D
    obtain ⟨hvAB', hvD⟩ := Finset.mem_inter.mp hv
    rcases Finset.mem_union.mp hvAB' with hvA' | hvB'
    · have hAD : Disjoint A D := by
        rw [Finset.disjoint_left]
        intro a ha haD
        have hadj : G.Adj v a := hK_A v hvA' a ha
        exact hD_G hvD haD hadj.ne hadj
      have hBD_le : (((B : Set V) ∩ (D : Set V)).ncard : ℤ) ≤ Fintype.card V - 2 * (s : ℤ) := by
        have hsub : B ∩ D ⊆ B \ C := fun x hx ↦
          Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1,
            Finset.disjoint_right.mp hCD (Finset.mem_inter.mp hx).2⟩
        have hle1 : (B ∩ D).card ≤ (B \ C).card := Finset.card_le_card hsub
        have hB_sp := Finset.card_sdiff_add_card_inter B C
        have hcoe : ((B : Set V) ∩ (D : Set V)).ncard = (B ∩ D).card := by
          rw [← Finset.coe_inter, Set.ncard_coe_finset]
        rw [hcoe]; rw [hA'_card] at hAC_ge; rw [hB'_card] at hBC_ge; omega
      exact Or.inl (card_edgeFinset_le_wagner_of_disjoint_three_indepSets hcf hind
        hA_ind hB_ind hD_G hA_card hB_card hD_card hAB hAD hBD_le)
    · have hBD : Disjoint B D := by
        rw [Finset.disjoint_left]
        intro b hb hbD
        have hadj : G.Adj v b := hK_B v hvB' b hb
        exact hD_G hvD hbD hadj.ne hadj
      have hAD_le : (((A : Set V) ∩ (D : Set V)).ncard : ℤ) ≤ Fintype.card V - 2 * (s : ℤ) := by
        have hsub : A ∩ D ⊆ A \ C := fun x hx ↦
          Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1,
            Finset.disjoint_right.mp hCD (Finset.mem_inter.mp hx).2⟩
        have hle1 : (A ∩ D).card ≤ (A \ C).card := Finset.card_le_card hsub
        have hA_sp := Finset.card_sdiff_add_card_inter A C
        have hcoe : ((A : Set V) ∩ (D : Set V)).ncard = (A ∩ D).card := by
          rw [← Finset.coe_inter, Set.ncard_coe_finset]
        rw [hcoe]; rw [hA'_card] at hAC_ge; omega
      exact Or.inl (card_edgeFinset_le_wagner_of_disjoint_three_indepSets hcf hind
        hB_ind hA_ind hD_G hB_card hA_card hD_card hAB.symm hBD hAD_le)

/-- Edge-count bound for three maximum independent sets when the third meets both of the first two:
if `G` is a triangle-free graph on `n = Fintype.card V` vertices with `α(G) = s`, containing two
disjoint independent `s`-sets `A, B` with cores `A' ⊆ B`, `B' ⊆ A` of size `3s - n` completely
joined to `A` and `B`, and a third independent `s`-set `C` intersecting both `A` and `B`, then
`e(G) ≤ 3n^2 - 15ns + 20s^2`. -/
theorem card_edgeFinset_le_wagner_of_inter_three_indepSets {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} {A B C A' B' : Finset V}
    (hcf : G.CliqueFree 3) (hind : G.indepNum = s)
    (hAB : Disjoint A B)
    (hA_ind : G.IsIndepSet (A : Set V)) (hB_ind : G.IsIndepSet (B : Set V))
    (hC_ind : G.IsIndepSet (C : Set V))
    (hA_card : A.card = s) (hB_card : B.card = s) (hC_card : C.card = s)
    (hA'B : A' ⊆ B) (hB'A : B' ⊆ A)
    (hA'_card : (A'.card : ℤ) = 3 * (s : ℤ) - Fintype.card V)
    (hB'_card : (B'.card : ℤ) = 3 * (s : ℤ) - Fintype.card V)
    (hK_A : ∀ a' ∈ A', ∀ a ∈ A, G.Adj a' a)
    (hK_B : ∀ b' ∈ B', ∀ b ∈ B, G.Adj b' b)
    (hCA_ne : ((A : Set V) ∩ (C : Set V)).Nonempty)
    (hCB_ne : ((B : Set V) ∩ (C : Set V)).Nonempty) :
    (G.edgeFinset.card : ℤ) ≤
      3 * (Fintype.card V : ℤ) ^ 2 - 15 * Fintype.card V * s + 20 * (s : ℤ) ^ 2 := by
  by_cases hstrict : 3 * Fintype.card V < 8 * s ∧ 5 * s < 2 * Fintype.card V
  · rcases hstrict with ⟨hlo, _⟩
    classical
    have hA'_nat : A'.card = 3 * s - Fintype.card V := by omega
    have hB'_nat : B'.card = 3 * s - Fintype.card V := by omega
    have hCA_fin : (A ∩ C).Nonempty := by
      obtain ⟨x, hxA, hxC⟩ := hCA_ne; exact ⟨x, Finset.mem_inter.mpr ⟨hxA, hxC⟩⟩
    have hCB_fin : (B ∩ C).Nonempty := by
      obtain ⟨x, hxB, hxC⟩ := hCB_ne; exact ⟨x, Finset.mem_inter.mpr ⟨hxB, hxC⟩⟩
    suffices ∀ k : ℕ, ∀ (G₀ : SimpleGraph V) [DecidableRel G₀.Adj],
        G₀.CliqueFree 3 → G₀.indepNum = s →
        G₀.IsIndepSet (A : Set V) → G₀.IsIndepSet (B : Set V) → G₀.IsIndepSet (C : Set V) →
        (∀ a' ∈ A', ∀ a ∈ A, G₀.Adj a' a) → (∀ b' ∈ B', ∀ b ∈ B, G₀.Adj b' b) →
        Fintype.card V - (Finset.univ.filter fun v : V ↦ G₀.neighborFinset v = C).card ≤ k →
        (G₀.edgeFinset.card : ℤ) ≤
          3 * (Fintype.card V : ℤ) ^ 2 - 15 * Fintype.card V * s + 20 * (s : ℤ) ^ 2 by
      exact this (Fintype.card V - (Finset.univ.filter fun v : V ↦ G.neighborFinset v = C).card)
        G hcf hind hA_ind hB_ind hC_ind hK_A hK_B le_rfl
    intro k
    induction k with
    | zero =>
      intro G₀ _ hcf₀ hind₀ hA₀ hB₀ hC₀ hKA₀ hKB₀ hk0
      let Q : Finset V := Finset.univ.filter fun v : V ↦ G₀.neighborFinset v = C
      have hQ_eq : (Finset.univ.filter fun v : V ↦ G₀.neighborFinset v = C).card = Q.card := rfl
      have hQ_univ : Q.card = Fintype.card V := by
        have hle := Finset.card_le_univ Q
        rw [hQ_eq] at hk0
        omega
      have hdisj_Q := disjoint_abc_core hA₀ hB₀ hCA_fin hCB_fin
      obtain ⟨x₀, hx₀⟩ := hCA_fin
      have hx₀Q : x₀ ∈ Q := by
        have heq := Finset.eq_univ_of_card Q hQ_univ
        rw [heq]; exact Finset.mem_univ x₀
      exact False.elim (Finset.disjoint_right.mp hdisj_Q hx₀Q
        (Finset.mem_union_right _ (Finset.mem_inter.mp hx₀).2))
    | succ k ih =>
      intro G₀ _ hcf₀ hind₀ hA₀ hB₀ hC₀ hKA₀ hKB₀ hk
      let Q : Finset V := Finset.univ.filter fun v : V ↦ G₀.neighborFinset v = C
      have hQ_eq : (Finset.univ.filter fun v : V ↦ G₀.neighborFinset v = C).card = Q.card := rfl
      by_cases huniv : A ∪ B ∪ C ∪ Q = Finset.univ
      · -- `V = A ∪ B ∪ C ∪ Q`: construct `E = (A \ C) ∪ Q` of size `s`.
        have hdisj_Q := disjoint_abc_core hA₀ hB₀ hCA_fin hCB_fin
        obtain ⟨_, hAC_ge⟩ := card_inter_ge_core_of_inter_nonempty hcf₀ hind₀ hC₀
          (hB₀.mono (Finset.coe_subset.mpr hA'B)) hA_card hC_card hKA₀ hCA_fin
        obtain ⟨_, hBC_ge⟩ := card_inter_ge_core_of_inter_nonempty hcf₀ hind₀ hC₀
          (hA₀.mono (Finset.coe_subset.mpr hB'A)) hB_card hC_card hKB₀ hCB_fin
        let E : Finset V := (A \ C) ∪ Q
        have hdisj_AC_Q : Disjoint (A \ C) Q :=
          hdisj_Q.mono_left
            (sdiff_le.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        have hE_ind : G₀.IsIndepSet (E : Set V) := by
          intro u hu v hv huv hadj
          rw [Finset.coe_union, Set.mem_union] at hu hv
          rcases hu with huA | huQ
          · rcases hv with hvA | hvQ
            · exact hA₀ (Finset.mem_sdiff.mp huA).1 (Finset.mem_sdiff.mp hvA).1 huv hadj
            · have hNv : G₀.neighborFinset v = C := (Finset.mem_filter.mp hvQ).2
              exact (Finset.mem_sdiff.mp huA).2
                (hNv ▸ (G₀.mem_neighborFinset v u).mpr (G₀.adj_symm hadj))
          · rcases hv with hvA | hvQ
            · have hNu : G₀.neighborFinset u = C := (Finset.mem_filter.mp huQ).2
              exact (Finset.mem_sdiff.mp hvA).2 (hNu ▸ (G₀.mem_neighborFinset u v).mpr hadj)
            · have hNu : G₀.neighborFinset u = C := (Finset.mem_filter.mp huQ).2
              exact Finset.disjoint_right.mp hdisj_Q hvQ
                (Finset.mem_union_right _ (hNu ▸ (G₀.mem_neighborFinset u v).mpr hadj))
        have hE_le : E.card ≤ s := hind₀ ▸ hE_ind.card_le_indepNum
        have hE_card_eq : E.card = (A \ C).card + Q.card :=
          Finset.card_union_of_disjoint hdisj_AC_Q
        have hA_sp := Finset.card_sdiff_add_card_inter A C
        have hQ_le_AC : Q.card ≤ (A ∩ C).card := by omega
        -- Compute `#(A ∪ B ∪ C) = 3s - #(A ∩ C) - #(B ∩ C)`.
        have hABC_card : (A ∪ B ∪ C).card + (A ∩ C).card + (B ∩ C).card = 3 * s := by
          have h1 := Finset.card_union_add_card_inter (A ∪ B) C
          have h2 : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := Finset.union_inter_distrib_right A B C
          have h3 : Disjoint (A ∩ C) (B ∩ C) :=
            (hAB.mono_left Finset.inter_subset_left).mono_right Finset.inter_subset_left
          rw [h2, Finset.card_union_of_disjoint h3, Finset.card_union_of_disjoint hAB,
            hA_card, hB_card, hC_card] at h1
          omega
        have huniv_card : (A ∪ B ∪ C).card + Q.card = Fintype.card V := by
          rw [← Finset.card_union_of_disjoint hdisj_Q, huniv, Finset.card_univ]
        have hQ_eq_AC : Q.card = (A ∩ C).card := by
          rw [hA'_nat] at hAC_ge; rw [hB'_nat] at hBC_ge; omega
        have hE_card : E.card = s := by omega
        have hBE : Disjoint B E := by
          rw [Finset.disjoint_union_right]
          exact ⟨hAB.symm.mono_right sdiff_le,
            hdisj_Q.mono_left (Finset.subset_union_right.trans Finset.subset_union_left)⟩
        have hAE_le : (((A : Set V) ∩ (E : Set V)).ncard : ℤ) ≤ Fintype.card V - 2 * (s : ℤ) := by
          have hAE_eq : A ∩ E = A \ C := by
            ext x
            simp only [E, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
            refine ⟨?_, fun ⟨hxA, hxC⟩ ↦ ⟨hxA, Or.inl ⟨hxA, hxC⟩⟩⟩
            rintro ⟨hxA, ⟨_, hxC⟩ | hxQ⟩
            · exact ⟨hxA, hxC⟩
            · exact False.elim (Finset.disjoint_right.mp hdisj_Q hxQ
                (Finset.mem_union_left _ (Finset.mem_union_left _ hxA)))
          have hcoe : ((A : Set V) ∩ (E : Set V)).ncard = (A \ C).card := by
            rw [← Finset.coe_inter, Set.ncard_coe_finset, hAE_eq]
          rw [hcoe]; rw [hA'_nat] at hAC_ge; omega
        exact card_edgeFinset_le_wagner_of_disjoint_three_indepSets hcf₀ hind₀
          hB₀ hA₀ hE_ind hB_card hA_card hE_card hAB.symm hBE hAE_le
      · -- Pick `q ∉ A ∪ B ∪ C ∪ Q` and apply `exists_symmetrized_or_le_wagner_of_notMem_core`.
        have hne_compl : ((A ∪ B ∪ C ∪ Q)ᶜ : Finset V).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          apply huniv
          ext x
          simp only [Finset.mem_univ, iff_true]
          by_contra hx
          exact Finset.notMem_empty x (hemp ▸ Finset.mem_compl.mpr hx)
        obtain ⟨q, hq⟩ := hne_compl
        rw [Finset.mem_compl, Finset.mem_union] at hq
        push Not at hq
        obtain ⟨hq_not_ABC, hq_not_Q⟩ := hq
        have hq_N : G₀.neighborFinset q ≠ C := fun h ↦
          hq_not_Q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩)
        rcases exists_symmetrized_or_le_wagner_of_notMem_core hlo hcf₀ hind₀ hAB hA₀ hB₀ hC₀
            hA_card hB_card hC_card hA'B hB'A hA'_nat hB'_nat hKA₀ hKB₀ hCA_fin hCB_fin
            hq_not_ABC hq_N with hdone |
          ⟨G₁, _, hcf₁, hind₁, hedges₁, hA₁, hB₁, hC₁, hKA₁, hKB₁, hQ_lt⟩
        · exact hdone
        · have hQ₁_le : (Finset.univ.filter fun v : V ↦ G₁.neighborFinset v = C).card ≤
              Fintype.card V := Finset.card_le_univ _
          have hk₁ : Fintype.card V -
              (Finset.univ.filter fun v : V ↦ G₁.neighborFinset v = C).card ≤ k := by
            rw [hQ_eq] at hk hQ_lt; omega
          exact (Int.ofNat_le.mpr hedges₁).trans
            (ih G₁ hcf₁ hind₁ hA₁ hB₁ hC₁ hKA₁ hKB₁ hk₁)
  · exact card_edgeFinset_le_wagner_of_not_strict_wagner hcf hind.le hstrict

end InterThreeSets

/-! ### 4. Joint Non-Vacuity and Sharpness Witnesses on the Wagner Graph -/

section Witnesses

/-- Concrete joint non-vacuity and sharpness witnesses on the `8`-vertex cubic Wagner graph
`andrasfaiGraph 3` at `s = 3` (`3s - n = 1 > 0`, `e(Γ_3) = 12 = 3 · 8^2 - 15 · 8 · 3 + 20 · 3^2`)
simultaneously satisfying every hypothesis of both three-independent-set edge-bound lemmas with
exact equality. -/
theorem exists_fin_eight_wagner_three_sets_witnesses :
    let G := andrasfaiGraph 3
    ∃ A B C₁ C₂ A' B' : Finset (Fin 8),
      G.CliqueFree 3 ∧
      G.indepNum = 3 ∧
      Disjoint A B ∧ Disjoint A C₁ ∧
      G.IsIndepSet (A : Set (Fin 8)) ∧ G.IsIndepSet (B : Set (Fin 8)) ∧
      G.IsIndepSet (C₁ : Set (Fin 8)) ∧ G.IsIndepSet (C₂ : Set (Fin 8)) ∧
      A.card = 3 ∧ B.card = 3 ∧ C₁.card = 3 ∧ C₂.card = 3 ∧
      (((B : Set (Fin 8)) ∩ (C₁ : Set (Fin 8))).ncard : ℤ) ≤
        Fintype.card (Fin 8) - 2 * (3 : ℤ) ∧
      A' ⊆ B ∧ B' ⊆ A ∧
      (A'.card : ℤ) = 3 * (3 : ℤ) - Fintype.card (Fin 8) ∧
      (B'.card : ℤ) = 3 * (3 : ℤ) - Fintype.card (Fin 8) ∧
      (∀ a' ∈ A', ∀ a ∈ A, G.Adj a' a) ∧
      (∀ b' ∈ B', ∀ b ∈ B, G.Adj b' b) ∧
      ((A : Set (Fin 8)) ∩ (C₂ : Set (Fin 8))).Nonempty ∧
      ((B : Set (Fin 8)) ∩ (C₂ : Set (Fin 8))).Nonempty ∧
      (G.edgeFinset.card : ℤ) =
        3 * (Fintype.card (Fin 8) : ℤ) ^ 2 - 15 * Fintype.card (Fin 8) * 3 + 20 * (3 : ℤ) ^ 2 := by
  dsimp only
  let A : Finset (Fin 8) := {0, 1, 2}
  let B : Finset (Fin 8) := {3, 4, 5}
  let C₁ : Finset (Fin 8) := {5, 6, 7}
  let C₂ : Finset (Fin 8) := {1, 2, 3}
  let A' : Finset (Fin 8) := {5}
  let B' : Finset (Fin 8) := {0}
  have hcf : (andrasfaiGraph 3).CliqueFree 3 := cliqueFree_three_andrasfaiGraph 3
  have hind : (andrasfaiGraph 3).indepNum = 3 := indepNum_andrasfaiGraph (by omega : 1 ≤ 3)
  have hBC₁ : ((B : Set (Fin 8)) ∩ (C₁ : Set (Fin 8))).ncard = 1 := by
    rw [← Finset.coe_inter, Set.ncard_coe_finset]
    decide
  have hedges : (andrasfaiGraph 3).edgeFinset.card = 12 := by decide
  refine ⟨A, B, C₁, C₂, A', B', hcf, hind, by decide, by decide, ?_, ?_, ?_, ?_,
    by decide, by decide, by decide, by decide, ?_, by decide, by decide,
    by rw [Fintype.card_fin]; decide, by rw [Fintype.card_fin]; decide,
    by decide, by decide, ⟨1, by decide, by decide⟩, ⟨3, by decide, by decide⟩,
    by rw [hedges, Fintype.card_fin]; norm_num⟩
  · intro x hx y hy _ hadj; revert x y; decide
  · intro x hx y hy _ hadj; revert x y; decide
  · intro x hx y hy _ hadj; revert x y; decide
  · intro x hx y hy _ hadj; revert x y; decide
  · rw [hBC₁, Fintype.card_fin]; norm_num

end Witnesses

end Papers.arxiv_2001_11474
