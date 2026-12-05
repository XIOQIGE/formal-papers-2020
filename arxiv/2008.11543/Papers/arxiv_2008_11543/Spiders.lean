module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi B. Boppana, Joel Brewster Lewis, "The
   tree search game for two players", arXiv:2008.11543, https://arxiv.org/abs/2008.11543.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_11543.Limbs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Spiders, Path and Spider Limb Formulas, and the Four-Term Limb Inequality

This module formalizes, under standard Lean axioms, rooted-parent tree and limb-counting helpers,
spider trees, concrete leg-indexed spider graphs $S_{\lambda_1, \dots, \lambda_d}$, limb
characterizations of paths and three-legged spiders, the exact limb-number formula for spiders, the
uniqueness of $S_{2, 2, 2}$ from $(\ell_1, \ell_2, \ell_3) = (3, 3, 0)$, and the sharp
characterization of the four-term odd-versus-even limb inequality
$\ell_2(T) + \ell_4(T) \le \ell_1(T) + \ell_3(T)$ across all finite trees.

## Main declarations

- `Papers.arxiv_2008_11543.parentSubtree`, `Papers.arxiv_2008_11543.isTree_of_parent_depth`,
  `Papers.arxiv_2008_11543.limbNumber_of_parent_depth`,
  `Papers.arxiv_2008_11543.sum_internalNodes_degree_sub_two`: rooted-parent subtrees, tree
  criterion from a depth-decreasing parent map, limb-counting formula over non-root vertices, and
  internal-vertex excess-degree sum identity.
- `Papers.arxiv_2008_11543.IsSpider`, `Papers.arxiv_2008_11543.IsSpider.head`,
  `Papers.arxiv_2008_11543.SpiderVert`, `Papers.arxiv_2008_11543.spiderGraph`,
  `Papers.arxiv_2008_11543.isTree_spiderGraph`,
  `Papers.arxiv_2008_11543.isSpider_spiderGraph`,
  `Papers.arxiv_2008_11543.spiderGraphPermIso`,
  `Papers.arxiv_2008_11543.IsSpider.exists_iso_spiderGraph`,
  `Papers.arxiv_2008_11543.isSpider_iff_exists_iso_spiderGraph`: abstract spider predicate,
  unique high-degree head, concrete spider $S_{\lambda_1, \dots, \lambda_d}$, leg-permutation
  invariance, and structural classification of finite spiders.
- `Papers.arxiv_2008_11543.nonempty_iso_pathGraph_of_limbNumber_one_eq_two`,
  `Papers.arxiv_2008_11543.limbNumber_pathGraph`,
  `Papers.arxiv_2008_11543.limbNumber_of_iso_pathGraph`,
  `Papers.arxiv_2008_11543.isSpider_of_limbNumber_one_eq_three`,
  `Papers.arxiv_2008_11543.limbNumber_spiderGraph_fin_sum`,
  `Papers.arxiv_2008_11543.limbNumber_spiderGraph`,
  `Papers.arxiv_2008_11543.limbNumber_spiderGraph_two_two_two`,
  `Papers.arxiv_2008_11543.nonempty_iso_spiderGraph_two_two_two`,
  `Papers.arxiv_2008_11543.limbNumber_eq_three_three_zero_iff`: characterizations of paths and
  three-legged spiders from leaf counts, exact limb-number formulas for paths and spiders, and
  characterization of $S_{2, 2, 2}$ via $(\ell_1, \ell_2, \ell_3) = (3, 3, 0)$.
- `Papers.arxiv_2008_11543.limbNumber_spiderGraph_two_two_one`,
  `Papers.arxiv_2008_11543.limbNumber_spiderGraph_two_two_one_lt`,
  `Papers.arxiv_2008_11543.limbNumber_two_add_four_le_one_add_three`,
  `Papers.arxiv_2008_11543.limbNumber_two_add_four_gt_one_add_three_iff`: limb numbers of
  $S_{2, 2, 1}$ and the sharp characterization of the inequality
  $\ell_2(T) + \ell_4(T) \le \ell_1(T) + \ell_3(T)$ across all finite trees.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2008.11543`):
- Section 2, spiders (lines 438–456): `IsSpider`, `IsSpider.head`, `SpiderVert`, `spiderGraph`,
  `isTree_spiderGraph`, `isSpider_spiderGraph`, `spiderGraphPermIso`,
  `IsSpider.exists_iso_spiderGraph`, and `isSpider_iff_exists_iso_spiderGraph`.
- Section 2, Lemma 2.2(a)–(e) (, lines 461–529) and Figure 5:
  `nonempty_iso_pathGraph_of_limbNumber_one_eq_two`, `limbNumber_pathGraph`,
  `limbNumber_of_iso_pathGraph`, `isSpider_of_limbNumber_one_eq_three`,
  `limbNumber_spiderGraph_fin_sum`, `limbNumber_spiderGraph`, `limbNumber_spiderGraph_two_two_two`,
  `nonempty_iso_spiderGraph_two_two_two`, and `limbNumber_eq_three_three_zero_iff`.
- Section 2, Lemma 2.1(g) ((g), lines 152–170 and 300–435) and Figure 1:
  `limbNumber_spiderGraph_two_two_one`,
  `limbNumber_spiderGraph_two_two_one_lt`, `limbNumber_two_add_four_le_one_add_three`, and
  `limbNumber_two_add_four_gt_one_add_three_iff`.
-/

public section

namespace Papers.arxiv_2008_11543

/-! ### 1. Rooted-Parent Tree and Limb-Counting Helpers -/

section RootedParentHelpers

/-- The rooted-parent subtree at `v` under a parent map `parent`, consisting of all vertices
reaching `v` under finitely many iterations of `parent`. -/
@[expose] def parentSubtree {V : Type*} (parent : V → V) (v : V) : Set V :=
  {z : V | ∃ k : ℕ, parent^[k] z = v}

/-- Definitional unfolding of `parentSubtree`. -/
theorem parentSubtree_def {V : Type*} (parent : V → V) (v : V) :
    parentSubtree parent v = {z : V | ∃ k : ℕ, parent^[k] z = v} :=
  rfl

/-- Membership in `parentSubtree parent v` holds iff some iterate of `parent` maps `z` to `v`. -/
@[simp, grind =]
theorem mem_parentSubtree_iff {V : Type*} {parent : V → V} {v z : V} :
    z ∈ parentSubtree parent v ↔ ∃ k : ℕ, parent^[k] z = v :=
  Iff.rfl

private lemma self_mem_parentSubtree {V : Type*} (parent : V → V) (v : V) :
    v ∈ parentSubtree parent v :=
  ⟨0, rfl⟩

/-- Any fixed point `r` of `parent` is fixed by every iterate `parent^[k]`. -/
theorem iterate_parent_root {V : Type*} {parent : V → V} {r : V} (hr : parent r = r)
    (k : ℕ) : parent^[k] r = r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hr]

private lemma depth_le_of_mem_parentSubtree {V : Type*} {parent : V → V} {depth : V → ℕ} {r : V}
    (hr : parent r = r) (hdepth : ∀ v, v ≠ r → depth (parent v) < depth v) {v : V} (hv : v ≠ r) :
    ∀ {z : V}, z ∈ parentSubtree parent v → depth v ≤ depth z := by
  rintro z ⟨k, hk⟩
  induction k generalizing z with
  | zero =>
    change z = v at hk
    rw [hk]
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    have hzr : z ≠ r := fun h ↦ by
      rw [h, hr, iterate_parent_root hr k] at hk
      exact hv hk.symm
    exact (ih hk).trans (hdepth z hzr).le

private lemma eq_parent_and_eq_of_adj_boundary {V : Type*} {G : SimpleGraph V}
    {parent : V → V} {r : V}
    (hadj : ∀ u v, G.Adj u v ↔ (v ≠ r ∧ u = parent v) ∨ (u ≠ r ∧ v = parent u))
    {v x y : V} (hx : x ∉ parentSubtree parent v) (hy : y ∈ parentSubtree parent v)
    (hxy : G.Adj x y) : x = parent v ∧ y = v := by
  obtain ⟨k, hk⟩ := hy
  rcases (hadj x y).mp hxy with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · cases k with
    | zero =>
      change y = v at hk
      exact ⟨congrArg parent hk, hk⟩
    | succ m =>
      rw [Function.iterate_succ_apply] at hk
      exact (hx ⟨m, hk⟩).elim
  · exact (hx ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩).elim

/-- Sufficient condition for `G.IsTree` from a root `r`, a parent map `parent` fixing `r`, and a
strictly decreasing `ℕ`-valued depth function on non-root vertices characterizing adjacency in
`G`. -/
theorem isTree_of_parent_depth {V : Type*} {G : SimpleGraph V} (r : V) (parent : V → V)
    (depth : V → ℕ) (hr : parent r = r) (hdepth : ∀ v, v ≠ r → depth (parent v) < depth v)
    (hadj : ∀ u v, G.Adj u v ↔ (v ≠ r ∧ u = parent v) ∨ (u ≠ r ∧ v = parent u)) :
    G.IsTree := by
  have hreach_aux : ∀ n : ℕ, ∀ v : V, depth v ≤ n → G.Reachable r v := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases hvr : v = r
      · rw [hvr]
      · have := hdepth v hvr
        omega
    | succ n ih =>
      intro v hv
      by_cases hvr : v = r
      · rw [hvr]
      · have hlt := hdepth v hvr
        exact (ih (parent v) (by omega)).trans
          ((hadj (parent v) v).mpr (Or.inl ⟨hvr, rfl⟩)).reachable
  refine ⟨(SimpleGraph.connected_iff_exists_forall_reachable G).mpr
      ⟨r, fun v ↦ hreach_aux (depth v) v le_rfl⟩,
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
  have hbr : ∀ v : V, v ≠ r → G.IsBridge s(parent v, v) := fun v hv ↦ by
    rw [SimpleGraph.isBridge_iff]
    rintro ⟨w⟩
    have hp_not : parent v ∉ parentSubtree parent v := fun hp ↦ by
      have := depth_le_of_mem_parentSubtree hr hdepth hv hp
      have := hdepth v hv
      omega
    obtain ⟨d, -, hd₁, hd₂⟩ := w.exists_boundary_dart (parentSubtree parent v)ᶜ hp_not
      (fun h ↦ h (self_mem_parentSubtree parent v))
    have hadj_del := SimpleGraph.deleteEdges_adj.mp d.adj
    obtain ⟨hfst, hsnd⟩ :=
      eq_parent_and_eq_of_adj_boundary hadj hd₁ (Classical.not_not.mp hd₂) hadj_del.1
    exact hadj_del.2 (by simp [hfst, hsnd])
  rcases (hadj a b).mp hab with ⟨hb, rfl⟩ | ⟨ha, rfl⟩
  · exact hbr b hb
  · rw [Sym2.eq_swap]
    exact hbr a ha

private lemma bridgeReachSet_eq_parentSubtree {V : Type*} {G : SimpleGraph V} {r : V}
    {parent : V → V} {depth : V → ℕ} (hr : parent r = r)
    (hdepth : ∀ v, v ≠ r → depth (parent v) < depth v)
    (hadj : ∀ u v, G.Adj u v ↔ (v ≠ r ∧ u = parent v) ∨ (u ≠ r ∧ v = parent u))
    {v : V} (hv : v ≠ r) : G.bridgeReachSet v (parent v) = parentSubtree parent v := by
  ext z
  constructor
  · intro hz
    obtain ⟨w⟩ := SimpleGraph.mem_bridgeReachSet.mp hz
    by_contra hz_not
    obtain ⟨d, -, hd₁, hd₂⟩ :=
      w.exists_boundary_dart (parentSubtree parent v) (self_mem_parentSubtree parent v) hz_not
    have hadj_del := SimpleGraph.deleteEdges_adj.mp d.adj
    obtain ⟨hsnd, hfst⟩ := eq_parent_and_eq_of_adj_boundary hadj hd₂ hd₁ hadj_del.1.symm
    exact hadj_del.2 (by simp [hfst, hsnd])
  · rintro ⟨k, hk⟩
    refine SimpleGraph.mem_bridgeReachSet.mpr ?_
    induction k generalizing z with
    | zero =>
      change z = v at hk
      rw [hk]
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      have hzr : z ≠ r := fun h ↦ by
        rw [h, hr, iterate_parent_root hr k] at hk
        exact hv hk.symm
      have hle := depth_le_of_mem_parentSubtree hr hdepth hv ⟨k, hk⟩
      have hlt_z := hdepth z hzr
      have hlt_v := hdepth v hv
      have hne_edge : s(parent z, z) ≠ s(v, parent v) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨_, h₂⟩ | ⟨_, h₂⟩ <;> subst h₂ <;> omega
      have hpz_adj : G.Adj (parent z) z := (hadj (parent z) z).mpr (Or.inl ⟨hzr, rfl⟩)
      exact (ih (parent z) hk).trans
        (SimpleGraph.deleteEdges_adj.mpr ⟨hpz_adj, hne_edge⟩).reachable

private lemma limbNumber_eq_card_filter_directed {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (k : ℤ) :
    limbNumber T k =
      (Finset.univ.filter fun p : Σ x : V, T.neighborSet x ↦
        ((T.bridgeReachSet p.2.1 p.1).ncard : ℤ) = k).card := by
  let e : (Σ x : V, T.neighborSet x) ≃ (Σ x : V, (T.induce ({x}ᶜ : Set V)).ConnectedComponent) :=
    Equiv.sigmaCongrRight fun x ↦ TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT x
  have himg : e '' {p : Σ x : V, T.neighborSet x |
      ((T.bridgeReachSet p.2.1 p.1).ncard : ℤ) = k} = limbSet T k := by
    ext q
    constructor
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      rw [mem_limbSet_iff]
      change (Nat.card (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT x y) : ℤ) = k
      rwa [natCard_neighborSetEquivConnectedComponentCompl hT x y]
    · intro hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      rcases q with ⟨x, C⟩
      rw [mem_limbSet_iff] at hq
      simp only [Set.mem_ofPred_eq, e, Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply]
      have hcard := natCard_neighborSetEquivConnectedComponentCompl hT x
        ((TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT x).symm C)
      rw [Equiv.apply_symm_apply] at hcard
      exact hcard.symm ▸ hq
  rw [limbNumber_def, ← himg, Set.ncard_image_of_injective _ e.injective, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp

/-- Formula for $\ell_k(G)$ in a finite tree `G` presented via a root `r`, parent map `parent`,
and strictly decreasing depth function `depth`, summing downward and upward subtree-order
indicators over all non-root vertices. -/
theorem limbNumber_of_parent_depth {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (r : V) (parent : V → V) (depth : V → ℕ) (hr : parent r = r)
    (hdepth : ∀ v, v ≠ r → depth (parent v) < depth v)
    (hadj : ∀ u v, G.Adj u v ↔ (v ≠ r ∧ u = parent v) ∨ (u ≠ r ∧ v = parent u)) (k : ℤ) :
    limbNumber G k =
      (∑ v : {v : V // v ≠ r}, if ((parentSubtree parent v.1).ncard : ℤ) = k then 1 else 0) +
      (∑ v : {v : V // v ≠ r},
        if (Fintype.card V : ℤ) - ((parentSubtree parent v.1).ncard : ℤ) = k then 1 else 0) := by
  classical
  have hT : G.IsTree := isTree_of_parent_depth r parent depth hr hdepth hadj
  rw [limbNumber_eq_card_filter_directed hT k]
  have hp_adj : ∀ v : {v : V // v ≠ r}, G.Adj (parent v.1) v.1 := fun v ↦
    (hadj (parent v.1) v.1).mpr (Or.inl ⟨v.2, rfl⟩)
  let Φ : {v : V // v ≠ r} ⊕ {v : V // v ≠ r} → Σ x : V, G.neighborSet x
    | .inl v => ⟨parent v.1, ⟨v.1, hp_adj v⟩⟩
    | .inr v => ⟨v.1, ⟨parent v.1, (hp_adj v).symm⟩⟩
  have hbij : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rintro (v₁ | v₁) (v₂ | v₂) hEq
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun p : Σ x, G.neighborSet x ↦ p.2.1) hEq))
      · have h₁ : parent v₁.1 = v₂.1 := congrArg Sigma.fst hEq
        have h₂ : v₁.1 = parent v₂.1 := congrArg (fun p : Σ x, G.neighborSet x ↦ p.2.1) hEq
        have hd₁ := hdepth v₁.1 v₁.2
        have hd₂ := hdepth v₂.1 v₂.2
        rw [h₁] at hd₁
        rw [← h₂] at hd₂
        omega
      · have h₁ : v₁.1 = parent v₂.1 := congrArg Sigma.fst hEq
        have h₂ : parent v₁.1 = v₂.1 := congrArg (fun p : Σ x, G.neighborSet x ↦ p.2.1) hEq
        have hd₁ := hdepth v₁.1 v₁.2
        have hd₂ := hdepth v₂.1 v₂.2
        rw [h₂] at hd₁
        rw [← h₁] at hd₂
        omega
      · exact congrArg Sum.inr (Subtype.ext (congrArg Sigma.fst hEq))
    · rintro ⟨x, ⟨y, hxy⟩⟩
      rcases (hadj x y).mp hxy with ⟨hy, rfl⟩ | ⟨hx, rfl⟩
      · exact ⟨.inl ⟨y, hy⟩, rfl⟩
      · exact ⟨.inr ⟨x, hx⟩, rfl⟩
  let eqv := Equiv.ofBijective Φ hbij
  rw [Finset.card_filter, ← eqv.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    change (if ((G.bridgeReachSet v.1 (parent v.1)).ncard : ℤ) = k then 1 else 0) = _
    rw [bridgeReachSet_eq_parentSubtree hr hdepth hadj v.2]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    change (if ((G.bridgeReachSet (parent v.1) v.1).ncard : ℤ) = k then 1 else 0) = _
    have hswap := hT.ncard_bridgeReachSet_add_swap (hp_adj v)
    rw [bridgeReachSet_eq_parentSubtree hr hdepth hadj v.2] at hswap
    rw [show ((G.bridgeReachSet (parent v.1) v.1).ncard : ℤ) =
        (Fintype.card V : ℤ) - ((parentSubtree parent v.1).ncard : ℤ) by omega]

private lemma sum_fin_get_eq_map_sum {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  simp_rw [List.get_eq_getElem, Fin.sum_univ_fun_getElem]

private lemma sum_fin_get_eq_sum (l : List ℕ) : (∑ i : Fin l.length, l.get i) = l.sum := by
  simp_rw [List.get_eq_getElem, Fin.sum_univ_getElem]

end RootedParentHelpers

/-! ### 2. Abstract and Concrete Spiders -/

section Spiders

/-- A simple graph `T` is a *spider* if it is a tree with a unique vertex (its *head*) whose
neighbor set has cardinality strictly greater than `2`. -/
@[expose] def IsSpider {V : Type*} (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∃! h : V, 2 < (T.neighborSet h).ncard

/-- Definitional unfolding of `IsSpider`. -/
theorem isSpider_def {V : Type*} (T : SimpleGraph V) :
    IsSpider T ↔ T.IsTree ∧ ∃! h : V, 2 < (T.neighborSet h).ncard :=
  Iff.rfl

/-- Every spider is a tree. -/
theorem IsSpider.isTree {V : Type*} {T : SimpleGraph V} (hS : IsSpider T) : T.IsTree :=
  hS.1

private lemma Iso.ncard_neighborSet_eq {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁}
    {T₂ : SimpleGraph V₂} (e : T₁ ≃g T₂) (v : V₁) :
    (T₂.neighborSet (e v)).ncard = (T₁.neighborSet v).ncard := by
  have himg : T₂.neighborSet (e v) = e '' T₁.neighborSet v := by
    ext w
    exact ⟨fun hw ↦ ⟨e.symm w, e.map_rel_iff.mp (by simpa using hw), e.apply_symm_apply w⟩,
      fun ⟨u, hu, heq⟩ ↦ heq ▸ e.map_rel_iff.mpr hu⟩
  rw [himg, Set.ncard_image_of_injective _ e.injective]

private lemma Iso.isSpider_imp {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (f : T₁ ≃g T₂) (hS : IsSpider T₁) : IsSpider T₂ := by
  rcases hS with ⟨hT, h, hh, huniq⟩
  refine ⟨f.isTree_iff.mp hT, f h, ?_, fun w hw ↦ ?_⟩
  · change 2 < (T₂.neighborSet (f h)).ncard
    rwa [ncard_neighborSet_eq f h]
  · change 2 < (T₂.neighborSet w).ncard at hw
    have hw' : 2 < (T₁.neighborSet (f.symm w)).ncard := by
      simpa [ncard_neighborSet_eq f.symm w] using hw
    exact (f.apply_symm_apply w).symm.trans (congrArg f (huniq (f.symm w) hw'))

namespace Iso

/-- Graph isomorphism preserves the spider property `IsSpider`. -/
theorem isSpider_iff {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (e : T₁ ≃g T₂) : IsSpider T₁ ↔ IsSpider T₂ :=
  ⟨isSpider_imp e, isSpider_imp e.symm⟩

end Iso

/-- The unique head vertex of degree greater than `2` in a spider `T`. -/
noncomputable def IsSpider.head {V : Type*} {T : SimpleGraph V} (hS : IsSpider T) : V :=
  hS.2.choose

/-- The head of a spider has strictly more than `2` neighbors. -/
theorem IsSpider.two_lt_ncard_neighborSet_head {V : Type*} {T : SimpleGraph V}
    (hS : IsSpider T) : 2 < (T.neighborSet hS.head).ncard :=
  hS.2.choose_spec.1

/-- Any vertex of a spider with strictly more than `2` neighbors equals `hS.head`. -/
theorem IsSpider.eq_head_of_two_lt_ncard_neighborSet {V : Type*} {T : SimpleGraph V}
    (hS : IsSpider T) {v : V} (hv : 2 < (T.neighborSet v).ncard) : v = hS.head :=
  hS.2.choose_spec.2 v hv

/-- Every vertex distinct from the head of a spider has at most `2` neighbors. -/
theorem IsSpider.ncard_neighborSet_le_two_of_ne_head {V : Type*} {T : SimpleGraph V}
    (hS : IsSpider T) {v : V} (hv : v ≠ hS.head) : (T.neighborSet v).ncard ≤ 2 := by
  by_contra hgt
  exact hv (hS.eq_head_of_two_lt_ncard_neighborSet (by omega))

/-- Vertex carrier of the concrete spider $S_{\lambda_1, \dots, \lambda_d}$ with leg-length list
`legs`: `none` is the head, and `some ⟨i, j⟩` is the `j`-th vertex along leg `i`. -/
abbrev SpiderVert (legs : List ℕ) : Type := Option (Σ i : Fin legs.length, Fin (legs.get i))

/-- The number of vertices of `SpiderVert legs` is `1 + legs.sum`. -/
theorem card_spiderVert (legs : List ℕ) : Fintype.card (SpiderVert legs) = 1 + legs.sum := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  rw [sum_fin_get_eq_sum, add_comm]

/-- The concrete spider graph $S_{\lambda_1, \dots, \lambda_d}$ on `SpiderVert legs`, joining the
head `none` to the `0`-th vertex of each leg and joining consecutive vertices within each leg. -/
@[expose] def spiderGraph (legs : List ℕ) : SimpleGraph (SpiderVert legs) where
  Adj
    | none, none => False
    | none, some p => (p.2 : ℕ) = 0
    | some p, none => (p.2 : ℕ) = 0
    | some p₁, some p₂ =>
        p₁.1 = p₂.1 ∧ ((p₁.2 : ℕ) + 1 = (p₂.2 : ℕ) ∨ (p₂.2 : ℕ) + 1 = (p₁.2 : ℕ))
  symm := ⟨fun x y h ↦ by
    rcases x with _ | p₁ <;> rcases y with _ | p₂
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (_ | ⟨i, j⟩) <;> simp⟩

/-- Definitional adjacency characterization of `spiderGraph`. -/
theorem spiderGraph_def (legs : List ℕ) (u v : SpiderVert legs) :
    (spiderGraph legs).Adj u v ↔
      match u, v with
      | none, none => False
      | none, some p => (p.2 : ℕ) = 0
      | some p, none => (p.2 : ℕ) = 0
      | some p₁, some p₂ =>
          p₁.1 = p₂.1 ∧ ((p₁.2 : ℕ) + 1 = (p₂.2 : ℕ) ∨ (p₂.2 : ℕ) + 1 = (p₁.2 : ℕ)) :=
  Iff.rfl

/-- The head `none` of `spiderGraph legs` is not adjacent to itself. -/
theorem spiderGraph_adj_none_none (legs : List ℕ) : ¬(spiderGraph legs).Adj none none :=
  id

/-- The head `none` of `spiderGraph legs` is adjacent to `some p` iff `p` is the `0`-th vertex of
its leg. -/
@[simp, grind =]
theorem spiderGraph_adj_none_some (legs : List ℕ) (p : Σ i : Fin legs.length, Fin (legs.get i)) :
    (spiderGraph legs).Adj none (some p) ↔ (p.2 : ℕ) = 0 :=
  Iff.rfl

/-- A leg vertex `some p` of `spiderGraph legs` is adjacent to the head `none` iff `p` is the
`0`-th vertex of its leg. -/
@[simp, grind =]
theorem spiderGraph_adj_some_none (legs : List ℕ) (p : Σ i : Fin legs.length, Fin (legs.get i)) :
    (spiderGraph legs).Adj (some p) none ↔ (p.2 : ℕ) = 0 :=
  Iff.rfl

/-- Two leg vertices `some p₁` and `some p₂` of `spiderGraph legs` are adjacent iff they lie on the
same leg at consecutive positions. -/
@[simp, grind =]
theorem spiderGraph_adj_some_some (legs : List ℕ)
    (p₁ p₂ : Σ i : Fin legs.length, Fin (legs.get i)) :
    (spiderGraph legs).Adj (some p₁) (some p₂) ↔
      p₁.1 = p₂.1 ∧ ((p₁.2 : ℕ) + 1 = (p₂.2 : ℕ) ∨ (p₂.2 : ℕ) + 1 = (p₁.2 : ℕ)) :=
  Iff.rfl

/-- Decidability of adjacency in `spiderGraph legs`. -/
instance instDecidableRelSpiderGraphAdj (legs : List ℕ) :
    DecidableRel (spiderGraph legs).Adj := fun u v ↦ by
  cases u with
  | none => cases v with
    | none => exact instDecidableFalse
    | some p => exact inferInstanceAs (Decidable ((p.2 : ℕ) = 0))
  | some p₁ => cases v with
    | none => exact inferInstanceAs (Decidable ((p₁.2 : ℕ) = 0))
    | some p₂ => exact inferInstanceAs
        (Decidable (p₁.1 = p₂.1 ∧ ((p₁.2 : ℕ) + 1 = (p₂.2 : ℕ) ∨ (p₂.2 : ℕ) + 1 = (p₁.2 : ℕ))))

private def spiderParent (legs : List ℕ) : SpiderVert legs → SpiderVert legs
  | none => none
  | some ⟨i, j⟩ => if (j : ℕ) = 0 then none else some ⟨i, ⟨(j : ℕ) - 1, by omega⟩⟩

private def spiderDepth (legs : List ℕ) : SpiderVert legs → ℕ
  | none => 0
  | some ⟨_, j⟩ => (j : ℕ) + 1

private lemma spiderDepth_parent_lt (legs : List ℕ) (v : SpiderVert legs) (hv : v ≠ none) :
    spiderDepth legs (spiderParent legs v) < spiderDepth legs v := by
  rcases v with _ | ⟨i, j⟩
  · exact (hv rfl).elim
  · dsimp [spiderParent, spiderDepth]
    split_ifs
    · simp
    · dsimp
      omega

private lemma spiderGraph_adj_iff_parent (legs : List ℕ) (u v : SpiderVert legs) :
    (spiderGraph legs).Adj u v ↔
      (v ≠ none ∧ u = spiderParent legs v) ∨ (u ≠ none ∧ v = spiderParent legs u) := by
  rcases u with _ | ⟨i₁, j₁⟩ <;> rcases v with _ | ⟨i₂, j₂⟩
  · simp [spiderParent]
  · dsimp [spiderParent]
    split_ifs with hj <;> simp [hj]
  · dsimp [spiderParent]
    split_ifs with hj <;> simp [hj]
  · simp only [spiderGraph_adj_some_some, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
      spiderParent]
    constructor
    · rintro ⟨rfl, h₁ | h₂⟩
      · left
        have hj₂ : (j₂ : ℕ) ≠ 0 := by omega
        simp only [hj₂, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq, true_and, heq_eq_eq]
        exact Fin.ext (by dsimp; omega)
      · right
        have hj₁ : (j₁ : ℕ) ≠ 0 := by omega
        simp only [hj₁, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq, true_and, heq_eq_eq]
        exact Fin.ext (by dsimp; omega)
    · rintro (h | h)
      · by_cases hj : (j₂ : ℕ) = 0
        · simp [hj] at h
        · simp only [hj, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at h
          obtain ⟨rfl, hj_eq⟩ := h
          have hval : (j₁ : ℕ) = (j₂ : ℕ) - 1 := congrArg Fin.val (eq_of_heq hj_eq)
          exact ⟨rfl, Or.inl (by omega)⟩
      · by_cases hj : (j₁ : ℕ) = 0
        · simp [hj] at h
        · simp only [hj, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at h
          obtain ⟨h_i, hj_eq⟩ := h
          subst h_i
          have hval : (j₂ : ℕ) = (j₁ : ℕ) - 1 := congrArg Fin.val (eq_of_heq hj_eq)
          exact ⟨rfl, Or.inr (by omega)⟩

/-- For every leg-length list `legs`, `spiderGraph legs` is a tree. -/
theorem isTree_spiderGraph (legs : List ℕ) : (spiderGraph legs).IsTree :=
  isTree_of_parent_depth none (spiderParent legs) (spiderDepth legs) rfl
    (spiderDepth_parent_lt legs) (spiderGraph_adj_iff_parent legs)

private lemma ncard_neighborSet_spiderGraph_none {legs : List ℕ} (hpos : ∀ l ∈ legs, 0 < l) :
    ((spiderGraph legs).neighborSet none).ncard = legs.length := by
  let f : Fin legs.length → SpiderVert legs := fun i ↦
    some ⟨i, ⟨0, hpos (legs.get i) (legs.get_mem i)⟩⟩
  have himg : (spiderGraph legs).neighborSet none = Set.range f := by
    ext (_ | ⟨i, j⟩)
    · simp [f]
    · simp only [SimpleGraph.mem_neighborSet, spiderGraph_adj_none_some, Set.mem_range, f,
        Option.some.injEq, Sigma.mk.injEq]
      exact ⟨fun hj ↦ ⟨i, rfl, heq_of_eq (Fin.ext hj.symm)⟩,
        fun ⟨_, rfl, hj⟩ ↦ (congrArg Fin.val (eq_of_heq hj)).symm⟩
  have hinj : Function.Injective f := fun _ _ h ↦ congrArg Sigma.fst (Option.some.inj h)
  rw [himg, Set.ncard_range_of_injective hinj, Nat.card_fin]

private lemma ncard_neighborSet_spiderGraph_some_le_two (legs : List ℕ)
    (p : Σ i : Fin legs.length, Fin (legs.get i)) :
    ((spiderGraph legs).neighborSet (some p)).ncard ≤ 2 := by
  rcases p with ⟨i, j⟩
  let g : (spiderGraph legs).neighborSet (some ⟨i, j⟩) → Bool := fun w ↦
    match w.1 with | none => false | some ⟨_, q⟩ => decide ((j : ℕ) < (q : ℕ))
  have hinj : Function.Injective g := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hg
    apply Subtype.ext
    rcases w₁ with _ | ⟨i₁, j₁⟩ <;> rcases w₂ with _ | ⟨i₂, j₂⟩
    · rfl
    · simp only [SimpleGraph.mem_neighborSet, spiderGraph_adj_some_none,
        spiderGraph_adj_some_some] at hw₁ hw₂
      obtain ⟨rfl, _⟩ := hw₂
      have hj₂ : (j : ℕ) < (j₂ : ℕ) := by omega
      simp [g, hj₂] at hg
    · simp only [SimpleGraph.mem_neighborSet, spiderGraph_adj_some_none,
        spiderGraph_adj_some_some] at hw₁ hw₂
      obtain ⟨rfl, _⟩ := hw₁
      have hj₁ : (j : ℕ) < (j₁ : ℕ) := by omega
      simp [g, hj₁] at hg
    · simp only [SimpleGraph.mem_neighborSet, spiderGraph_adj_some_some] at hw₁ hw₂
      obtain ⟨rfl, hs₁⟩ := hw₁
      obtain ⟨hi₂, hs₂⟩ := hw₂
      subst hi₂
      change (j : ℕ) + 1 = (j₁ : ℕ) ∨ (j₁ : ℕ) + 1 = (j : ℕ) at hs₁
      change (j : ℕ) + 1 = (j₂ : ℕ) ∨ (j₂ : ℕ) + 1 = (j : ℕ) at hs₂
      dsimp [g] at hg
      have hiff : ((j : ℕ) < (j₁ : ℕ)) ↔ ((j : ℕ) < (j₂ : ℕ)) := decide_eq_decide.mp hg
      have hj : j₁ = j₂ := Fin.ext (by omega)
      subst hj
      rfl
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective g hinj).trans (by simp)

/-- For any list `legs` of more than `2` positive integers, `spiderGraph legs` is a spider. -/
theorem isSpider_spiderGraph {legs : List ℕ} (hd : 2 < legs.length)
    (hpos : ∀ l ∈ legs, 0 < l) : IsSpider (spiderGraph legs) := by
  refine ⟨isTree_spiderGraph legs, none, ?_, ?_⟩
  · change 2 < ((spiderGraph legs).neighborSet none).ncard
    rwa [ncard_neighborSet_spiderGraph_none hpos]
  · rintro (_ | p) hp
    · rfl
    · change 2 < ((spiderGraph legs).neighborSet (some p)).ncard at hp
      have := ncard_neighborSet_spiderGraph_some_le_two legs p
      omega

private lemma exists_finEquiv_of_perm {α : Type*} {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i, l₂.get (σ i) = l₁.get i := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun i ↦ i.elim0⟩
  | cons x _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨{
      toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
      invFun := Fin.cases 0 (fun i ↦ (σ.symm i).succ)
      left_inv := Fin.cases rfl (fun i ↦ by simp)
      right_inv := Fin.cases rfl (fun i ↦ by simp) }, Fin.cases rfl (fun i ↦ by simpa using hσ i)⟩
  | swap x y l =>
    let τ : Fin (l.length + 2) ≃ Fin (l.length + 2) := Equiv.swap 0 1
    refine ⟨τ, Fin.cases (by simp [τ]) (Fin.cases (by simp [τ]) fun i ↦ ?_)⟩
    have h0 : i.succ.succ ≠ (0 : Fin (l.length + 2)) := Fin.succ_ne_zero _
    have h1 : i.succ.succ ≠ (1 : Fin (l.length + 2)) :=
      fun h ↦ Fin.succ_ne_zero i (Fin.succ_inj.mp h)
    simp [τ, Equiv.swap_apply_of_ne_of_ne h0 h1]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, h₁⟩ := ih₁
    obtain ⟨σ₂, h₂⟩ := ih₂
    exact ⟨σ₁.trans σ₂, fun i ↦ (h₂ (σ₁ i)).trans (h₁ i)⟩

/-- Graph isomorphism between concrete spiders whose leg-length lists are permutations of each
other. -/
noncomputable def spiderGraphPermIso {legs₁ legs₂ : List ℕ} (hp : legs₁.Perm legs₂) :
    spiderGraph legs₁ ≃g spiderGraph legs₂ := by
  let σ := (exists_finEquiv_of_perm hp).choose
  have hσ : ∀ i, legs₂.get (σ i) = legs₁.get i := (exists_finEquiv_of_perm hp).choose_spec
  let fSigma : (Σ i : Fin legs₁.length, Fin (legs₁.get i)) ≃
      (Σ i : Fin legs₂.length, Fin (legs₂.get i)) :=
    { toFun := fun ⟨i, j⟩ ↦ ⟨σ i, j.cast (hσ i).symm⟩
      invFun := fun ⟨i, j⟩ ↦ ⟨σ.symm i, j.cast (by rw [← hσ (σ.symm i), σ.apply_symm_apply])⟩
      left_inv := fun ⟨i, j⟩ ↦ Sigma.ext (σ.symm_apply_apply i)
        ((Fin.heq_ext_iff (congrArg legs₁.get (σ.symm_apply_apply i))).mpr rfl)
      right_inv := fun ⟨i, j⟩ ↦ Sigma.ext (σ.apply_symm_apply i)
        ((Fin.heq_ext_iff (congrArg legs₂.get (σ.apply_symm_apply i))).mpr rfl) }
  refine { toEquiv := fSigma.optionCongr, map_rel_iff' := ?_ }
  rintro (_ | ⟨i₁, j₁⟩) (_ | ⟨i₂, j₂⟩) <;> simp [fSigma, σ.injective.eq_iff]

/-- Every finite spider `T` is isomorphic to `spiderGraph legs` for a positive leg-length list
`legs` whose length equals the neighbor-set cardinality of `hS.head`. -/
theorem IsSpider.exists_iso_spiderGraph {V : Type*} [Finite V] {T : SimpleGraph V}
    (hS : IsSpider T) :
    ∃ legs : List ℕ, legs.length = (T.neighborSet hS.head).ncard ∧
      (∀ l ∈ legs, 0 < l) ∧ Nonempty (T ≃g spiderGraph legs) := by
  classical
  cases nonempty_fintype V
  let h := hS.head
  have hT : T.IsTree := hS.isTree
  let H := T.induce ({h}ᶜ : Set V)
  have hdeg_H : ∀ v : ({h}ᶜ : Set V), H.degree v ≤ 2 := fun v ↦ by
    have hsub : H.degree v ≤ T.degree v.1 :=
      ((SimpleGraph.Embedding.induce (G := T) ({h}ᶜ : Set V)).toHom.toCopy
        (SimpleGraph.Embedding.induce (G := T) ({h}ᶜ : Set V)).injective).degree_le v
    have hv_le : T.degree v.1 ≤ 2 := by
      rw [← SimpleGraph.ncard_neighborSet]
      exact hS.ncard_neighborSet_le_two_of_ne_head v.2
    exact hsub.trans hv_le
  obtain ⟨eComp, hpaths⟩ := TauCeti.IsTree.exists_equiv_pathGraph_components hT h rfl hdeg_H
  have hlen_pos : ∀ i : Fin (T.degree h), 0 < Nat.card ↥(eComp i).supp := fun i ↦ by
    have : Nonempty ↥(eComp i).supp := (eComp i).nonempty_supp.to_subtype
    exact Nat.card_pos
  let legs : List ℕ := List.ofFn (fun i : Fin (T.degree h) ↦ Nat.card ↥(eComp i).supp)
  have hlegs_len : legs.length = T.degree h := List.length_ofFn
  have hlegs_pos : ∀ l ∈ legs, 0 < l := fun l hl ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact hlen_pos i
  let eNb := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT h
  let attach : ∀ i : Fin (T.degree h), ↥(eComp i).supp := fun i ↦
    let w := eNb.symm (eComp i)
    ⟨⟨w.1, w.2.ne'⟩, by
      have hw_eq : eNb w = eComp i := eNb.apply_symm_apply (eComp i)
      rw [← hw_eq, TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply,
        SimpleGraph.ConnectedComponent.mem_supp_iff]⟩
  have hattach_iff : ∀ (i : Fin (T.degree h)) (x : ↥(eComp i).supp),
      T.Adj h x.1.1 ↔ x = attach i := by
    intro i x
    constructor
    · intro hhx
      have hx_eq : eNb ⟨x.1.1, hhx⟩ = eComp i := by
        rw [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply]
        exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp x.2
      have hsymm : (⟨x.1.1, hhx⟩ : ↥(T.neighborSet h)) = eNb.symm (eComp i) :=
        (eNb.symm_apply_apply ⟨x.1.1, hhx⟩).symm.trans (congrArg eNb.symm hx_eq)
      have hval : x.1.1 = (eNb.symm (eComp i)).1 := congrArg Subtype.val hsymm
      exact Subtype.ext (Subtype.ext hval)
    · rintro rfl
      exact (eNb.symm (eComp i)).2
  have hdeg_attach : ∀ i : Fin (T.degree h), (eComp i).toSimpleGraph.degree (attach i) ≤ 1 := by
    intro i
    let x := attach i
    have hnb_le : (T.neighborSet x.1.1).ncard ≤ 2 := hS.ncard_neighborSet_le_two_of_ne_head x.1.2
    let emb : ↥((eComp i).toSimpleGraph.neighborSet x) → ↥(T.neighborSet x.1.1) :=
      fun y ↦ ⟨y.1.1.1, y.2⟩
    have hemb_inj : Function.Injective emb := fun y₁ y₂ hy ↦ by
      have hval : (emb y₁).1 = (emb y₂).1 := congrArg Subtype.val hy
      exact Subtype.ext (Subtype.ext (Subtype.ext hval))
    have hh_mem : h ∈ T.neighborSet x.1.1 := ((hattach_iff i x).mpr rfl).symm
    have hh_not_range : (⟨h, hh_mem⟩ : ↥(T.neighborSet x.1.1)) ∉ Set.range emb := by
      rintro ⟨y, hy⟩
      exact y.1.1.2 (congrArg Subtype.val hy)
    have hcard_ins := Set.ncard_le_ncard
      (Set.subset_univ (insert (⟨h, hh_mem⟩ : ↥(T.neighborSet x.1.1)) (Set.range emb)))
      (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem hh_not_range (Set.toFinite _),
      Set.ncard_range_of_injective hemb_inj, Set.ncard_univ,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hcard_ins
    rw [← SimpleGraph.ncard_neighborSet]
    exact Nat.le_of_succ_le_succ (hcard_ins.trans hnb_le)
  have hex_iso : ∀ i : Fin (T.degree h),
      ∃ φ : (eComp i).toSimpleGraph ≃g SimpleGraph.pathGraph (Nat.card ↥(eComp i).supp),
        (φ (attach i) : ℕ) = 0 := by
    intro i
    obtain ⟨φ₀⟩ := hpaths i
    by_cases hm : (φ₀ (attach i) : ℕ) = 0
    · exact ⟨φ₀, hm⟩
    · refine ⟨φ₀.trans (TauCeti.pathGraphRevIso (Nat.card ↥(eComp i).supp)), ?_⟩
      have hdeg_m :
          (SimpleGraph.pathGraph (Nat.card ↥(eComp i).supp)).degree (φ₀ (attach i)) ≤ 1 := by
        rw [φ₀.degree_eq (attach i)]
        exact hdeg_attach i
      have hm_last : (φ₀ (attach i) : ℕ) = Nat.card ↥(eComp i).supp - 1 := by
        by_contra hne_last
        let m := φ₀ (attach i)
        have hm_lt : (m : ℕ) + 1 < Nat.card ↥(eComp i).supp := by
          have := m.2
          omega
        let a : Fin (Nat.card ↥(eComp i).supp) := ⟨(m : ℕ) - 1, by omega⟩
        let b : Fin (Nat.card ↥(eComp i).supp) := ⟨(m : ℕ) + 1, hm_lt⟩
        have hab : a ≠ b := fun heq ↦ by
          have hval : (a : ℕ) = (b : ℕ) := congrArg Fin.val heq
          dsimp [a, b] at hval
          omega
        have ha_adj : (SimpleGraph.pathGraph (Nat.card ↥(eComp i).supp)).Adj m a :=
          SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp [a]; omega))
        have hb_adj : (SimpleGraph.pathGraph (Nat.card ↥(eComp i).supp)).Adj m b :=
          SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
        have hpair : ({a, b} : Finset (Fin (Nat.card ↥(eComp i).supp))) ⊆
            (SimpleGraph.pathGraph (Nat.card ↥(eComp i).supp)).neighborFinset m := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha_adj
          · rw [Finset.mem_singleton.mp hz]
            exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hb_adj
        have h2 : 2 ≤ (SimpleGraph.pathGraph (Nat.card ↥(eComp i).supp)).degree m := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair hab]
          exact Finset.card_le_card hpair
        change (SimpleGraph.pathGraph (Nat.card ↥(eComp i).supp)).degree m ≤ 1 at hdeg_m
        omega
      change (TauCeti.pathGraphRevIso (Nat.card ↥(eComp i).supp) (φ₀ (attach i)) : ℕ) = 0
      rw [TauCeti.pathGraphRevIso_apply, Fin.val_rev, hm_last]
      have := hlen_pos i
      omega
  let φ : ∀ i : Fin (T.degree h),
      (eComp i).toSimpleGraph ≃g SimpleGraph.pathGraph (Nat.card ↥(eComp i).supp) :=
    fun i ↦ (hex_iso i).choose
  have hφ_zero : ∀ i : Fin (T.degree h), (φ i (attach i) : ℕ) = 0 :=
    fun i ↦ (hex_iso i).choose_spec
  let idxCast : Fin legs.length ≃ Fin (T.degree h) := finCongr hlegs_len
  have hget_eq : ∀ i : Fin legs.length, legs.get i = Nat.card ↥(eComp (idxCast i)).supp :=
    fun i ↦ List.get_ofFn _ i
  let ψ : SpiderVert legs → V
    | none => h
    | some ⟨i, j⟩ => (((φ (idxCast i)).symm (j.cast (hget_eq i))).1).1
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨?_, ?_⟩
    · rintro (_ | ⟨i₁, j₁⟩) (_ | ⟨i₂, j₂⟩) hEq
      · rfl
      · exact ((((φ (idxCast i₂)).symm (j₂.cast (hget_eq i₂))).1).2 hEq.symm).elim
      · exact ((((φ (idxCast i₁)).symm (j₁.cast (hget_eq i₁))).1).2 hEq).elim
      · let y₁ := (φ (idxCast i₁)).symm (j₁.cast (hget_eq i₁))
        let y₂ := (φ (idxCast i₂)).symm (j₂.cast (hget_eq i₂))
        have hy_sub : y₁.1 = y₂.1 := Subtype.ext hEq
        have hcomp_eq : eComp (idxCast i₁) = eComp (idxCast i₂) :=
          SimpleGraph.ConnectedComponent.eq_of_common_vertex y₁.2 (hy_sub ▸ y₂.2)
        have hi_eq : i₁ = i₂ := idxCast.injective (eComp.injective hcomp_eq)
        subst hi_eq
        have hj_cast : j₁.cast (hget_eq i₁) = j₂.cast (hget_eq i₁) :=
          (φ (idxCast i₁)).symm.injective (Subtype.ext hy_sub)
        have hval_eq : (j₁ : ℕ) = (j₂ : ℕ) := by simpa using congrArg Fin.val hj_cast
        have hj_eq : j₁ = j₂ := Fin.ext hval_eq
        subst hj_eq
        rfl
    · intro v
      by_cases hvh : v = h
      · exact ⟨none, hvh.symm⟩
      · let v' : ({h}ᶜ : Set V) := ⟨v, hvh⟩
        let i := idxCast.symm (eComp.symm (H.connectedComponentMk v'))
        have hi_eq : idxCast i = eComp.symm (H.connectedComponentMk v') :=
          idxCast.apply_symm_apply _
        have hv_mem : v' ∈ (eComp (idxCast i)).supp := by
          rw [hi_eq, eComp.apply_symm_apply, SimpleGraph.ConnectedComponent.mem_supp_iff]
        let j' := φ (idxCast i) ⟨v', hv_mem⟩
        refine ⟨some ⟨i, j'.cast (hget_eq i).symm⟩, ?_⟩
        dsimp [ψ, j']
        exact congrArg (fun u : ↥(eComp (idxCast i)).supp ↦ u.1.1)
          ((φ (idxCast i)).symm_apply_apply ⟨v', hv_mem⟩)
  let isoRev : spiderGraph legs ≃g T :=
    { toEquiv := Equiv.ofBijective ψ hψ_bij
      map_rel_iff' := by
        rintro (_ | ⟨i₁, j₁⟩) (_ | ⟨i₂, j₂⟩)
        · simp [ψ]
        · change T.Adj h (((φ (idxCast i₂)).symm (j₂.cast (hget_eq i₂))).1).1 ↔ (j₂ : ℕ) = 0
          rw [hattach_iff (idxCast i₂)]
          refine ⟨fun h_att ↦ ?_, fun hj₂ ↦ ?_⟩
          · have h_ap := congrArg (fun z ↦ (φ (idxCast i₂) z : ℕ)) h_att
            simpa [(φ (idxCast i₂)).apply_symm_apply, hφ_zero] using h_ap
          · apply (φ (idxCast i₂)).injective
            rw [(φ (idxCast i₂)).apply_symm_apply]
            exact Fin.ext (hj₂.trans (hφ_zero (idxCast i₂)).symm)
        · change T.Adj (((φ (idxCast i₁)).symm (j₁.cast (hget_eq i₁))).1).1 h ↔ (j₁ : ℕ) = 0
          rw [T.adj_comm, hattach_iff (idxCast i₁)]
          refine ⟨fun h_att ↦ ?_, fun hj₁ ↦ ?_⟩
          · have h_ap := congrArg (fun z ↦ (φ (idxCast i₁) z : ℕ)) h_att
            simpa [(φ (idxCast i₁)).apply_symm_apply, hφ_zero] using h_ap
          · apply (φ (idxCast i₁)).injective
            rw [(φ (idxCast i₁)).apply_symm_apply]
            exact Fin.ext (hj₁.trans (hφ_zero (idxCast i₁)).symm)
        · let y₁ := (φ (idxCast i₁)).symm (j₁.cast (hget_eq i₁))
          let y₂ := (φ (idxCast i₂)).symm (j₂.cast (hget_eq i₂))
          change T.Adj y₁.1.1 y₂.1.1 ↔
            i₁ = i₂ ∧ ((j₁ : ℕ) + 1 = (j₂ : ℕ) ∨ (j₂ : ℕ) + 1 = (j₁ : ℕ))
          by_cases hi : i₁ = i₂
          · subst hi
            have hadj_comp : T.Adj y₁.1.1 y₂.1.1 ↔ (eComp (idxCast i₁)).toSimpleGraph.Adj y₁ y₂ :=
              Iff.rfl
            rw [hadj_comp, ← (φ (idxCast i₁)).map_rel_iff,
              (φ (idxCast i₁)).apply_symm_apply, (φ (idxCast i₁)).apply_symm_apply]
            simp [SimpleGraph.pathGraph_adj]
          · simp only [hi, false_and, iff_false]
            intro hadj_T
            have hmem₂ : y₂.1 ∈ (eComp (idxCast i₁)).supp :=
              (eComp (idxCast i₁)).mem_supp_of_adj_mem_supp y₁.2 hadj_T
            have hcomp_eq : eComp (idxCast i₁) = eComp (idxCast i₂) :=
              SimpleGraph.ConnectedComponent.eq_of_common_vertex hmem₂ y₂.2
            exact hi (idxCast.injective (eComp.injective hcomp_eq)) }
  exact ⟨legs, hlegs_len.trans (SimpleGraph.ncard_neighborSet T h).symm, hlegs_pos, ⟨isoRev.symm⟩⟩

/-- Structural characterization of finite spiders: a finite simple graph `T` satisfies `IsSpider T`
if and only if it is isomorphic to `spiderGraph legs` for some list `legs` of more than `2`
positive integers. -/
theorem isSpider_iff_exists_iso_spiderGraph {V : Type*} [Finite V] {T : SimpleGraph V} :
    IsSpider T ↔ ∃ legs : List ℕ, 2 < legs.length ∧ (∀ l ∈ legs, 0 < l) ∧
      Nonempty (T ≃g spiderGraph legs) := by
  refine ⟨fun hS ↦ ?_, fun ⟨legs, hd, hpos, ⟨e⟩⟩ ↦ (Iso.isSpider_iff e).mpr
    (isSpider_spiderGraph hd hpos)⟩
  obtain ⟨legs, hlen, hpos, hiso⟩ := hS.exists_iso_spiderGraph
  exact ⟨legs, hlen ▸ hS.two_lt_ncard_neighborSet_head, hpos, hiso⟩

end Spiders

/-! ### 3. Path and Spider Limb Formulas and Three-Leaf Characterizations -/

section PathAndSpiderLimbs

/-- In a finite tree `T` on at least `2` vertices, the excess degrees `T.degree v - 2` summed over
all internal vertices `T.internalNodes` equal `limbNumber T 1 - 2`. -/
theorem sum_internalNodes_degree_sub_two {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    (∑ v ∈ T.internalNodes, (T.degree v - 2)) = limbNumber T 1 - 2 := by
  classical
  have hdisj : Disjoint T.leaves T.internalNodes :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      (SimpleGraph.mem_internalNodes_iff.mp h₂) (SimpleGraph.mem_leaves_iff.mp h₁)
  have hunion : T.leaves ∪ T.internalNodes = Finset.univ := by ext v; simp [em]
  have hsum_deg : ∑ v : V, T.degree v =
      (∑ v ∈ T.leaves, T.degree v) + ∑ v ∈ T.internalNodes, T.degree v := by
    rw [← Finset.sum_union hdisj, hunion]
  have hleaves_sum : ∑ v ∈ T.leaves, T.degree v = T.leaves.card := by
    rw [Finset.sum_congr rfl (fun v hv ↦ SimpleGraph.mem_leaves_iff.mp hv), Finset.sum_const,
      smul_eq_mul, mul_one]
  have hint_sum : ∑ v ∈ T.internalNodes, T.degree v =
      2 * T.internalNodes.card + ∑ v ∈ T.internalNodes, (T.degree v - 2) := by
    have hsplit : ∀ v ∈ T.internalNodes, T.degree v = 2 + (T.degree v - 2) := fun v hv ↦ by
      have := (hT.mem_internalNodes_iff_two_le_degree hn).mp hv
      omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have := T.sum_degrees_eq_twice_card_edges
  have := hT.card_edgeFinset
  have := T.card_leaves_add_card_internalNodes
  have := limbNumber_one_eq_card_leaves hT
  have := two_le_limbNumber_one hT (by omega)
  omega

/-- Every finite tree `T` satisfying $\ell_1(T) = 2$ is isomorphic to the path graph of the same
order. -/
theorem nonempty_iso_pathGraph_of_limbNumber_one_eq_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hℓ : limbNumber T 1 = 2) :
    Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
  classical
  have hn : 2 ≤ Fintype.card V := by
    by_contra hlt
    have := limbNumber_eq_zero_of_card_le T (k := 1) (by omega)
    omega
  have hsum := sum_internalNodes_degree_sub_two hT hn
  rw [hℓ] at hsum
  refine hT.nonempty_iso_pathGraph_of_degree_le_two fun v ↦ ?_
  by_cases hv : v ∈ T.internalNodes
  · have := Finset.single_le_sum (f := fun x ↦ T.degree x - 2) (fun _ _ ↦ Nat.zero_le _) hv
    omega
  · rw [SimpleGraph.mem_internalNodes_iff, not_not] at hv
    omega

/-- For $1 \le k \le n - 1$, the path graph `SimpleGraph.pathGraph n` has $\ell_k(P_n) = 2$. -/
theorem limbNumber_pathGraph {n : ℕ} {k : ℤ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ (n : ℤ) - 1) :
    limbNumber (SimpleGraph.pathGraph n) k = 2 := by
  have hn : 2 ≤ n := by omega
  let r : Fin n := ⟨0, by omega⟩
  let parent : Fin n → Fin n := fun v ↦ if (v : ℕ) = 0 then r else ⟨(v : ℕ) - 1, by omega⟩
  let depth : Fin n → ℕ := fun v ↦ (v : ℕ)
  have hr : parent r = r := by simp [parent, r]
  have hdepth : ∀ v : Fin n, v ≠ r → depth (parent v) < depth v := fun v hv ↦ by
    have hv0 : (v : ℕ) ≠ 0 := fun h ↦ hv (Fin.ext h)
    simp only [parent, hv0, ↓reduceIte, depth]
    omega
  have hadj : ∀ u v : Fin n, (SimpleGraph.pathGraph n).Adj u v ↔
      (v ≠ r ∧ u = parent v) ∨ (u ≠ r ∧ v = parent u) := by
    intro u v
    rw [SimpleGraph.pathGraph_adj]
    constructor
    · rintro (h | h)
      · have hv0 : (v : ℕ) ≠ 0 := by omega
        exact Or.inl ⟨fun hr_eq ↦ by simp [r, hr_eq] at h,
          by simp only [parent, hv0, ↓reduceIte]; exact Fin.ext (by dsimp; omega)⟩
      · have hu0 : (u : ℕ) ≠ 0 := by omega
        exact Or.inr ⟨fun hr_eq ↦ by simp [r, hr_eq] at h,
          by simp only [parent, hu0, ↓reduceIte]; exact Fin.ext (by dsimp; omega)⟩
    · rintro (⟨hv, rfl⟩ | ⟨hu, rfl⟩)
      · have hv0 : (v : ℕ) ≠ 0 := fun h ↦ hv (Fin.ext h)
        refine Or.inl ?_
        change (if (v : ℕ) = 0 then r else ⟨(v : ℕ) - 1, by omega⟩).1 + 1 = (v : ℕ)
        rw [ite_eq_right_iff.mpr fun h ↦ (hv0 h).elim]
        dsimp
        omega
      · have hu0 : (u : ℕ) ≠ 0 := fun h ↦ hu (Fin.ext h)
        refine Or.inr ?_
        change (if (u : ℕ) = 0 then r else ⟨(u : ℕ) - 1, by omega⟩).1 + 1 = (u : ℕ)
        rw [ite_eq_right_iff.mpr fun h ↦ (hu0 h).elim]
        dsimp
        omega
  have hsub_card : ∀ v : {v : Fin n // v ≠ r},
      (parentSubtree parent v.1).ncard = n - (v.1 : ℕ) := by
    rintro ⟨v, hv⟩
    have hv_eq : parentSubtree parent v = {z : Fin n | (v : ℕ) ≤ (z : ℕ)} := by
      ext z
      refine ⟨depth_le_of_mem_parentSubtree hr hdepth hv, fun hle ↦ ⟨(z : ℕ) - (v : ℕ), ?_⟩⟩
      change (v : ℕ) ≤ (z : ℕ) at hle
      have hiter : ∀ m : ℕ, ∀ x : Fin n, m ≤ (x : ℕ) → (parent^[m] x : ℕ) = (x : ℕ) - m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          intro x hx
          rw [Function.iterate_succ_apply']
          have hval := ih x (by omega)
          have hne : (parent^[m] x : ℕ) ≠ 0 := by omega
          change (if (parent^[m] x : ℕ) = 0 then r else ⟨(parent^[m] x : ℕ) - 1, _⟩).1 = _
          rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
          dsimp
          omega
      exact Fin.ext (by rw [hiter ((z : ℕ) - (v : ℕ)) z (by omega)]; omega)
    rw [hv_eq]
    let emb : Fin (n - (v : ℕ)) → {z : Fin n | (v : ℕ) ≤ (z : ℕ)} :=
      fun t ↦ ⟨⟨(v : ℕ) + (t : ℕ), by omega⟩, by change (v : ℕ) ≤ (v : ℕ) + (t : ℕ); omega⟩
    have hbij : Function.Bijective emb :=
      ⟨fun t₁ t₂ h ↦ Fin.ext (by
          have := congrArg (fun x : {z : Fin n // (v : ℕ) ≤ (z : ℕ)} ↦ (x.1 : ℕ)) h
          dsimp [emb] at this
          omega),
       fun ⟨z, hz⟩ ↦ ⟨⟨(z : ℕ) - (v : ℕ), by omega⟩, Subtype.ext (Fin.ext (by
          change (v : ℕ) ≤ (z : ℕ) at hz
          dsimp [emb]
          omega))⟩⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective emb hbij), Nat.card_fin]
  rw [limbNumber_of_parent_depth r parent depth hr hdepth hadj k]
  simp_rw [hsub_card, Fintype.card_fin]
  let kNat : ℕ := k.toNat
  have hkNat : (kNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
  let v₁ : {v : Fin n // v ≠ r} :=
    ⟨⟨n - kNat, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp [r] at this; omega⟩
  let v₂ : {v : Fin n // v ≠ r} :=
    ⟨⟨kNat, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp [r] at this; omega⟩
  have hsum₁ : (∑ v : {v : Fin n // v ≠ r},
      if ((n - (v.1 : ℕ) : ℕ) : ℤ) = k then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single v₁]
    · split_ifs with h
      · rfl
      · dsimp [v₁] at h
        omega
    · intro v _ hne
      split_ifs with heq
      · exfalso
        exact hne <| Subtype.ext <| Fin.ext <| by have := v.1.2; dsimp [v₁]; omega
      · rfl
    · simp
  have hsum₂ : (∑ v : {v : Fin n // v ≠ r},
      if (n : ℤ) - ((n - (v.1 : ℕ) : ℕ) : ℤ) = k then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single v₂]
    · split_ifs with h
      · rfl
      · dsimp [v₂] at h
        omega
    · intro v _ hne
      split_ifs with heq
      · exfalso
        exact hne <| Subtype.ext <| Fin.ext <| by have := v.1.2; dsimp [v₂]; omega
      · rfl
    · simp
  omega

/-- Any graph `T` isomorphic to `SimpleGraph.pathGraph n` satisfies $\ell_k(T) = 2$ for
$1 \le k \le n - 1$. -/
theorem limbNumber_of_iso_pathGraph {V : Type*} {T : SimpleGraph V} {n : ℕ}
    (e : T ≃g SimpleGraph.pathGraph n) {k : ℤ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ (n : ℤ) - 1) :
    limbNumber T k = 2 :=
  (Iso.limbNumber_eq e k).trans (limbNumber_pathGraph hk₁ hk₂)

/-- Every finite tree `T` satisfying $\ell_1(T) = 3$ is a spider with `3` legs. -/
theorem isSpider_of_limbNumber_one_eq_three {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hℓ : limbNumber T 1 = 3) :
    IsSpider T ∧ ∃ legs : List ℕ, legs.length = 3 ∧ (∀ l ∈ legs, 0 < l) ∧
      Nonempty (T ≃g spiderGraph legs) := by
  classical
  cases nonempty_fintype V
  have hn : 2 ≤ Fintype.card V := by
    by_contra hlt
    have := limbNumber_eq_zero_of_card_le T (k := 1) (by omega)
    omega
  have hsum := sum_internalNodes_degree_sub_two hT hn
  rw [hℓ] at hsum
  have hex_pos : ∃ h ∈ T.internalNodes, 0 < T.degree h - 2 := by
    by_contra hnone
    push Not at hnone
    have := Finset.sum_eq_zero (s := T.internalNodes) (f := fun v ↦ T.degree v - 2)
      fun v hv ↦ Nat.eq_zero_of_le_zero (hnone v hv)
    omega
  obtain ⟨h, hh_mem, hh_pos⟩ := hex_pos
  have hh_rest : ∑ v ∈ T.internalNodes.erase h, (T.degree v - 2) + (T.degree h - 2) = 1 := by
    rwa [Finset.sum_erase_add _ _ hh_mem]
  have hh_deg : T.degree h = 3 := by omega
  have herase_zero : ∀ v ∈ T.internalNodes.erase h, T.degree v - 2 = 0 :=
    Finset.sum_eq_zero_iff.mp (by omega : ∑ v ∈ T.internalNodes.erase h, (T.degree v - 2) = 0)
  have hS : IsSpider T := by
    refine ⟨hT, h, ?_, fun v hv ↦ ?_⟩
    · change 2 < (T.neighborSet h).ncard
      rw [SimpleGraph.ncard_neighborSet, hh_deg]
      omega
    · change 2 < (T.neighborSet v).ncard at hv
      rw [SimpleGraph.ncard_neighborSet] at hv
      by_contra hvh
      have := herase_zero v (Finset.mem_erase.mpr
        ⟨hvh, SimpleGraph.mem_internalNodes_iff.mpr (by omega)⟩)
      omega
  have hhead_eq : hS.head = h :=
    (hS.eq_head_of_two_lt_ncard_neighborSet (by rw [SimpleGraph.ncard_neighborSet]; omega)).symm
  obtain ⟨legs, hlen, hpos, hiso⟩ := hS.exists_iso_spiderGraph
  rw [hhead_eq, SimpleGraph.ncard_neighborSet, hh_deg] at hlen
  exact ⟨hS, legs, hlen, hpos, hiso⟩

private lemma ncard_parentSubtree_spiderGraph (legs : List ℕ)
    (p : Σ i : Fin legs.length, Fin (legs.get i)) :
    (parentSubtree (spiderParent legs) (some p)).ncard = legs.get p.1 - (p.2 : ℕ) := by
  rcases p with ⟨i, j⟩
  have hset : parentSubtree (spiderParent legs) (some ⟨i, j⟩) =
      (fun t : Fin (legs.get i - (j : ℕ)) ↦
        (some ⟨i, ⟨(j : ℕ) + (t : ℕ), by omega⟩⟩ : SpiderVert legs)) '' Set.univ := by
    ext z
    constructor
    · intro hz
      have hle : spiderDepth legs (some ⟨i, j⟩) ≤ spiderDepth legs z :=
        depth_le_of_mem_parentSubtree rfl (spiderDepth_parent_lt legs) (by simp) hz
      rcases z with _ | ⟨i', j'⟩
      · simp [spiderDepth] at hle
      · dsimp [spiderDepth] at hle
        obtain ⟨k, hk⟩ := hz
        have hiter : ∀ m : ℕ, ∀ q : Fin (legs.get i'), m ≤ (q : ℕ) →
            (spiderParent legs)^[m] (some ⟨i', q⟩) = some ⟨i', ⟨(q : ℕ) - m, by omega⟩⟩ := by
          intro m
          induction m with
          | zero => intro q _; simp
          | succ m ih =>
            intro q hq
            rw [Function.iterate_succ_apply', ih q (by omega)]
            dsimp [spiderParent]
            have hne0 : (q : ℕ) - m ≠ 0 := by omega
            simp only [hne0, ↓reduceIte, Option.some.injEq]
            exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
        have hkm : k ≤ (j' : ℕ) := by
          by_contra hgt
          have h_none : (spiderParent legs)^[(j' : ℕ) + 1] (some ⟨i', j'⟩) = none := by
            rw [Function.iterate_succ_apply', hiter (j' : ℕ) j' le_rfl]
            simp [spiderParent]
          have h_rem : (spiderParent legs)^[k] (some ⟨i', j'⟩) =
              (spiderParent legs)^[k - ((j' : ℕ) + 1)]
                ((spiderParent legs)^[(j' : ℕ) + 1] (some ⟨i', j'⟩)) := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
          have hroot : ∀ s : ℕ, (spiderParent legs)^[s] none = none :=
            iterate_parent_root (parent := spiderParent legs) (r := none) rfl
          rw [h_none, hroot] at h_rem
          rw [h_rem] at hk
          simp at hk
        rw [hiter k j' hkm] at hk
        simp only [Option.some.injEq, Sigma.mk.injEq] at hk
        obtain ⟨rfl, _⟩ := hk
        exact ⟨⟨(j' : ℕ) - (j : ℕ), by omega⟩, Set.mem_univ _,
          congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega))))⟩
    · rintro ⟨t, -, rfl⟩
      refine ⟨(t : ℕ), ?_⟩
      have hiter : ∀ m : ℕ, (hm : (j : ℕ) + m < legs.get i) →
          (spiderParent legs)^[m] (some ⟨i, ⟨(j : ℕ) + m, hm⟩⟩) = some ⟨i, j⟩ := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          rw [Function.iterate_succ_apply]
          have hp_step : spiderParent legs (some ⟨i, ⟨(j : ℕ) + (m + 1), hm⟩⟩) =
              some ⟨i, ⟨(j : ℕ) + m, by omega⟩⟩ := by
            simp [spiderParent]
          rw [hp_step]
          exact ih (by omega)
      exact hiter (t : ℕ) (by omega)
  have hinj : Function.Injective (fun t : Fin (legs.get i - (j : ℕ)) ↦
      (some ⟨i, ⟨(j : ℕ) + (t : ℕ), by omega⟩⟩ : SpiderVert legs)) := fun _ _ h ↦ by
    simp only [Option.some.injEq, Sigma.mk.injEq, true_and, heq_eq_eq, Fin.ext_iff] at h
    exact Fin.ext (by omega)
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]

/-- `Fin legs.length` sum formula for the limb numbers $\ell_k(S_{\lambda_1, \dots, \lambda_d})$
of `spiderGraph legs` when $1 \le k \le \sum_i \lambda_i$. -/
theorem limbNumber_spiderGraph_fin_sum {legs : List ℕ} {k : ℤ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ (legs.sum : ℤ)) :
    limbNumber (spiderGraph legs) k =
      (∑ i : Fin legs.length, if k ≤ (legs.get i : ℤ) then 1 else 0) +
      (∑ i : Fin legs.length,
        if (Fintype.card (SpiderVert legs) : ℤ) - (legs.get i : ℤ) ≤ k then 1 else 0) := by
  rw [limbNumber_of_parent_depth none (spiderParent legs) (spiderDepth legs) rfl
    (spiderDepth_parent_lt legs) (spiderGraph_adj_iff_parent legs) k]
  let eqvNonRoot : (Σ i : Fin legs.length, Fin (legs.get i)) ≃
      {v : SpiderVert legs // v ≠ none} :=
    { toFun := fun p ↦ ⟨some p, by simp⟩
      invFun := fun ⟨v, hv⟩ ↦ Option.get v (Option.isSome_iff_ne_none.mpr hv)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨v, hv⟩ ↦ by cases v with | none => exact (hv rfl).elim | some _ => rfl }
  rw [← eqvNonRoot.sum_comp, ← eqvNonRoot.sum_comp, Fintype.sum_sigma, Fintype.sum_sigma]
  simp_rw [card_spiderVert]
  let kNat : ℕ := k.toNat
  have hkNat : (kNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [eqvNonRoot, Equiv.coe_fn_mk, ncard_parentSubtree_spiderGraph]
    set L := legs.get i
    split_ifs with hle
    · let j₀ : Fin L := ⟨L - kNat, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · split_ifs with h
        · rfl
        · dsimp [j₀] at h
          omega
      · intro j _ hne
        split_ifs with heq
        · exfalso
          exact hne <| Fin.ext <| by have := j.2; change (j : ℕ) = L - kNat; omega
        · rfl
      · simp
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with heq
      · omega
      · rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [eqvNonRoot, Equiv.coe_fn_mk, ncard_parentSubtree_spiderGraph]
    set L := legs.get i
    split_ifs with hle
    · let mNat : ℕ := (k - (1 + (legs.sum : ℤ) - (L : ℤ))).toNat
      have hmNat : (mNat : ℤ) = k - (1 + (legs.sum : ℤ) - (L : ℤ)) :=
        Int.toNat_of_nonneg (by omega)
      let j₀ : Fin L := ⟨mNat, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · split_ifs with h
        · rfl
        · dsimp [j₀] at h
          omega
      · intro j _ hne
        split_ifs with heq
        · exfalso
          exact hne <| Fin.ext <| by have := j.2; change (j : ℕ) = mNat; omega
        · rfl
      · simp
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with heq
      · have := j.2
        omega
      · rfl

/-- List-sum formula for the limb numbers $\ell_k(S_{\lambda_1, \dots, \lambda_d})$ of
`spiderGraph legs` when $1 \le k \le \sum_i \lambda_i$. -/
theorem limbNumber_spiderGraph {legs : List ℕ} {k : ℤ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ (legs.sum : ℤ)) :
    limbNumber (spiderGraph legs) k =
      (legs.map (fun l : ℕ ↦ if k ≤ (l : ℤ) then 1 else 0)).sum +
      (legs.map (fun l : ℕ ↦ if (1 + (legs.sum : ℤ)) - (l : ℤ) ≤ k then 1 else 0)).sum := by
  rw [limbNumber_spiderGraph_fin_sum hk₁ hk₂, card_spiderVert]
  have hc : ((1 + legs.sum : ℕ) : ℤ) = 1 + (legs.sum : ℤ) := by omega
  rw [hc, sum_fin_get_eq_map_sum legs (fun l : ℕ ↦ if k ≤ (l : ℤ) then (1 : ℕ) else 0),
    sum_fin_get_eq_map_sum legs (fun l : ℕ ↦ if (1 + (legs.sum : ℤ)) - (l : ℤ) ≤ k then 1 else 0)]

/-- Explicit limb numbers $(\ell_1, \ell_2, \ell_3, \ell_4, \ell_5, \ell_6) = (3, 3, 0, 0, 3, 3)$
for the symmetric three-legged spider `spiderGraph [2, 2, 2]`. -/
theorem limbNumber_spiderGraph_two_two_two :
    limbNumber (spiderGraph [2, 2, 2]) 1 = 3 ∧
    limbNumber (spiderGraph [2, 2, 2]) 2 = 3 ∧
    limbNumber (spiderGraph [2, 2, 2]) 3 = 0 ∧
    limbNumber (spiderGraph [2, 2, 2]) 4 = 0 ∧
    limbNumber (spiderGraph [2, 2, 2]) 5 = 3 ∧
    limbNumber (spiderGraph [2, 2, 2]) 6 = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [limbNumber_spiderGraph (by decide) (by decide)]; decide

/-- Every finite tree `T` satisfying $\ell_1(T) = 3$, $\ell_2(T) = 3$, and $\ell_3(T) = 0$ is
isomorphic to `spiderGraph [2, 2, 2]`. -/
theorem nonempty_iso_spiderGraph_two_two_two {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (h1 : limbNumber T 1 = 3) (h2 : limbNumber T 2 = 3)
    (h3 : limbNumber T 3 = 0) : Nonempty (T ≃g spiderGraph [2, 2, 2]) := by
  obtain ⟨-, legs, hlen, hpos, ⟨e⟩⟩ := isSpider_of_limbNumber_one_eq_three hT h1
  rcases legs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
  have ha : 0 < a := hpos a (by simp)
  have hb : 0 < b := hpos b (by simp)
  have hc : 0 < c := hpos c (by simp)
  have hs2 : limbNumber (spiderGraph [a, b, c]) 2 = 3 := (Iso.limbNumber_eq e 2).symm.trans h2
  have hs3 : limbNumber (spiderGraph [a, b, c]) 3 = 0 := (Iso.limbNumber_eq e 3).symm.trans h3
  rw [limbNumber_spiderGraph (by omega) (by simp; omega)] at hs2 hs3
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs2 hs3
  have ha_cases : a = 1 ∨ a = 2 := by
    by_cases h : (3 : ℤ) ≤ (a : ℤ)
    · simp [h] at hs3
    · omega
  have hb_cases : b = 1 ∨ b = 2 := by
    by_cases h : (3 : ℤ) ≤ (b : ℤ)
    · simp [h] at hs3
    · omega
  have hc_cases : c = 1 ∨ c = 2 := by
    by_cases h : (3 : ℤ) ≤ (c : ℤ)
    · simp [h] at hs3
    · omega
  rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl <;>
    rcases hc_cases with rfl | rfl
  · norm_num at hs2
  · norm_num at hs2
  · norm_num at hs2
  · norm_num at hs2
  · norm_num at hs2
  · norm_num at hs2
  · norm_num at hs2
  · exact ⟨e⟩

/-- A finite tree `T` satisfies $\ell_1(T) = 3$, $\ell_2(T) = 3$, and $\ell_3(T) = 0$ if and only
if `T` is isomorphic to `spiderGraph [2, 2, 2]`. -/
theorem limbNumber_eq_three_three_zero_iff {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    limbNumber T 1 = 3 ∧ limbNumber T 2 = 3 ∧ limbNumber T 3 = 0 ↔
      Nonempty (T ≃g spiderGraph [2, 2, 2]) := by
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ nonempty_iso_spiderGraph_two_two_two hT h1 h2 h3, fun ⟨e⟩ ↦ ?_⟩
  rw [Iso.limbNumber_eq e 1, Iso.limbNumber_eq e 2, Iso.limbNumber_eq e 3]
  obtain ⟨h1, h2, h3, -⟩ := limbNumber_spiderGraph_two_two_two
  exact ⟨h1, h2, h3⟩

end PathAndSpiderLimbs

/-! ### 4. Four-Term Odd-versus-Even Limb Inequality and Its Unique Counterexample -/

section FourTermLimbInequality

/-- Explicit limb numbers $(\ell_1, \ell_2, \ell_3, \ell_4, \ell_5) = (3, 2, 0, 2, 3)$ for the
six-vertex spider `spiderGraph [2, 2, 1]`. -/
theorem limbNumber_spiderGraph_two_two_one :
    limbNumber (spiderGraph [2, 2, 1]) 1 = 3 ∧
    limbNumber (spiderGraph [2, 2, 1]) 2 = 2 ∧
    limbNumber (spiderGraph [2, 2, 1]) 3 = 0 ∧
    limbNumber (spiderGraph [2, 2, 1]) 4 = 2 ∧
    limbNumber (spiderGraph [2, 2, 1]) 5 = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [limbNumber_spiderGraph (by decide) (by decide)]; decide

/-- The spider `spiderGraph [2, 2, 1]` violates $\ell_2 + \ell_4 \le \ell_1 + \ell_3$, satisfying
$\ell_1 + \ell_3 = 3 < 4 = \ell_2 + \ell_4$. -/
theorem limbNumber_spiderGraph_two_two_one_lt :
    limbNumber (spiderGraph [2, 2, 1]) 1 + limbNumber (spiderGraph [2, 2, 1]) 3 <
      limbNumber (spiderGraph [2, 2, 1]) 2 + limbNumber (spiderGraph [2, 2, 1]) 4 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := limbNumber_spiderGraph_two_two_one
  omega

/-- Every finite tree `T` not isomorphic to `spiderGraph [2, 2, 1]` satisfies
$\ell_2(T) + \ell_4(T) \le \ell_1(T) + \ell_3(T)$. -/
theorem limbNumber_two_add_four_le_one_add_three {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hne : ¬Nonempty (T ≃g spiderGraph [2, 2, 1])) :
    limbNumber T 2 + limbNumber T 4 ≤ limbNumber T 1 + limbNumber T 3 := by
  cases nonempty_fintype V
  by_cases hn4 : Fintype.card V ≤ 4
  · have := limbNumber_eq_zero_of_card_le T (k := 4) (by omega)
    have := limbNumber_le_limbNumber_one hT 2
    omega
  by_cases hn5 : Fintype.card V = 5
  · have h41 : limbNumber T 4 = limbNumber T 1 := by
      have h := limbNumber_sub hT 4
      rw [hn5] at h
      simpa using h
    have h23 : limbNumber T 2 = limbNumber T 3 := by
      have h := limbNumber_sub hT 2
      rw [hn5] at h
      simpa using h
    omega
  by_cases hn6 : Fintype.card V = 6
  · have hge2 : 2 ≤ limbNumber T 1 := two_le_limbNumber_one hT (by omega)
    by_cases hℓ2 : limbNumber T 1 = 2
    · obtain ⟨e⟩ := nonempty_iso_pathGraph_of_limbNumber_one_eq_two hT hℓ2
      rw [hn6] at e
      have := limbNumber_of_iso_pathGraph e (k := 1) (by decide) (by decide)
      have := limbNumber_of_iso_pathGraph e (k := 2) (by decide) (by decide)
      have := limbNumber_of_iso_pathGraph e (k := 3) (by decide) (by decide)
      have := limbNumber_of_iso_pathGraph e (k := 4) (by decide) (by decide)
      omega
    by_cases hℓ3 : limbNumber T 1 = 3
    · obtain ⟨-, legs, hlen, hpos, ⟨e⟩⟩ := isSpider_of_limbNumber_one_eq_three hT hℓ3
      rcases legs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
      have ha : 0 < a := hpos a (by simp)
      have hb : 0 < b := hpos b (by simp)
      have hc : 0 < c := hpos c (by simp)
      have hcard_eq : Fintype.card V = 1 + (a + b + c) := by
        have hc_iso := Fintype.card_congr e.toEquiv
        rw [card_spiderVert] at hc_iso
        simpa [Nat.add_assoc] using hc_iso
      have hsum5 : a + b + c = 5 := by omega
      by_cases hle2 : a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2
      · have hcases : (a = 2 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 2) ∨
            (a = 1 ∧ b = 2 ∧ c = 2) := by omega
        have hperm : ([a, b, c] : List ℕ).Perm [2, 2, 1] := by
          rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
        exact (hne ⟨e.trans (spiderGraphPermIso hperm)⟩).elim
      · have hcases3 : (a = 3 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 3 ∧ c = 1) ∨
            (a = 1 ∧ b = 1 ∧ c = 3) := by omega
        have hperm3 : ([a, b, c] : List ℕ).Perm [3, 1, 1] := by
          rcases hcases3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
        let e3 := e.trans (spiderGraphPermIso hperm3)
        rw [Iso.limbNumber_eq e3 1, Iso.limbNumber_eq e3 2, Iso.limbNumber_eq e3 3,
          Iso.limbNumber_eq e3 4,
          limbNumber_spiderGraph (by decide) (by decide),
          limbNumber_spiderGraph (by decide) (by decide),
          limbNumber_spiderGraph (by decide) (by decide),
          limbNumber_spiderGraph (by decide) (by decide)]
        decide
    · have hsum := sum_Ico_limbNumber hT
      rw [hn6, show Finset.Ico (1 : ℕ) 6 = {1, 2, 3, 4, 5} by decide] at hsum
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
        Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Nat.cast_one,
        Nat.cast_ofNat] at hsum
      have h51 : limbNumber T 5 = limbNumber T 1 := by
        have h := limbNumber_sub hT 5
        rw [hn6] at h
        simpa using h
      omega
  by_cases hn7 : Fintype.card V = 7
  · have h43 : limbNumber T 4 = limbNumber T 3 := by
      have h := limbNumber_sub hT 4
      rw [hn7] at h
      simpa using h
    have := limbNumber_le_limbNumber_one hT 2
    omega
  · exact limbNumber_two_add_four_le_one_add_three_of_eight_le hT (by omega)

/-- Sharp characterization of the strict inequality $\ell_1(T) + \ell_3(T) < \ell_2(T) + \ell_4(T)$
on finite trees: it holds if and only if `T` is isomorphic to `spiderGraph [2, 2, 1]`. -/
theorem limbNumber_two_add_four_gt_one_add_three_iff {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    limbNumber T 1 + limbNumber T 3 < limbNumber T 2 + limbNumber T 4 ↔
      Nonempty (T ≃g spiderGraph [2, 2, 1]) := by
  refine ⟨fun hlt ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · by_contra hne
    have := limbNumber_two_add_four_le_one_add_three hT hne
    omega
  · rw [Iso.limbNumber_eq e 1, Iso.limbNumber_eq e 2, Iso.limbNumber_eq e 3, Iso.limbNumber_eq e 4]
    exact limbNumber_spiderGraph_two_two_one_lt

end FourTermLimbInequality

end Papers.arxiv_2008_11543
