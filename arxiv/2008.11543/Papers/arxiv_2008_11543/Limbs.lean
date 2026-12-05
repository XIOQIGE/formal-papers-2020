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

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Nat
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Limb Sets, Limb Numbers, and Odd-vs-Even Limb Bounds on Finite Trees

This module formalizes, under standard Lean axioms, the background tree notation, star and path
tree basics, limb sets $L_k(T)$, limb numbers $\ell_k(T)$, their fundamental identities and
inequalities, and the general odd-order versus even-order limb inequality for finite trees.

## Main declarations

- `Papers.arxiv_2008_11543.starTree`, `Papers.arxiv_2008_11543.isTree_starTree`,
  `Papers.arxiv_2008_11543.isTree_pathGraph`, `Papers.arxiv_2008_11543.starGraphIsoStarTree`,
  `Papers.arxiv_2008_11543.nonempty_iso_pathGraph_of_card_le_three`,
  `Papers.arxiv_2008_11543.pathGraphOneIsoStarTree`,
  `Papers.arxiv_2008_11543.pathGraphTwoIsoStarTree`,
  `Papers.arxiv_2008_11543.pathGraphThreeIsoStarTree`: canonical star graph $S_n$ on `Fin n`,
  isomorphism from `SimpleGraph.starGraph r`, and uniqueness of trees on at most three vertices.
- `Papers.arxiv_2008_11543.IsLeafVertex`, `Papers.arxiv_2008_11543.limbSet`,
  `Papers.arxiv_2008_11543.limbNumber`, `Papers.arxiv_2008_11543.Iso.limbSetEquiv`,
  `Papers.arxiv_2008_11543.Iso.limbNumber_eq`,
  `Papers.arxiv_2008_11543.isTree_toSimpleGraph_compl`,
  `Papers.arxiv_2008_11543.tsum_card_connectedComponent_compl`,
  `Papers.arxiv_2008_11543.natCard_connectedComponent_compl_eq_ncard_neighborSet`,
  `Papers.arxiv_2008_11543.sum_tsum_comp_eq_sum_limbNumber`,
  `Papers.arxiv_2008_11543.tsum_comp_eq_tsum_neighborSet`: leaf predicate, limb sets $L_k(T)$ and
  limb numbers $\ell_k(T)$, out-of-range vanishing, isomorphism invariance, and double-sum
  reindexing identities.
- `Papers.arxiv_2008_11543.limbNumber_one_eq_ncard_leaves`,
  `Papers.arxiv_2008_11543.two_le_limbNumber_one`,
  `Papers.arxiv_2008_11543.limbNumber_sub`,
  `Papers.arxiv_2008_11543.tsum_limbNumber`,
  `Papers.arxiv_2008_11543.tsum_mul_limbNumber`,
  `Papers.arxiv_2008_11543.limbNumber_le_limbNumber_one`: leaf count, leaf lower bound,
  complementary symmetry $\ell_k(T) = \ell_{n - k}(T)$, first-moment and second-moment summation
  identities, and the leaf-domination bound $\ell_k(T) \le \ell_1(T)$.
- `Papers.arxiv_2008_11543.sum_even_limbNumber_le_sum_odd`,
  `Papers.arxiv_2008_11543.limbNumber_two_add_four_le_one_add_three_of_eight_le`: general
  odd-versus-even limb inequality $\sum_{i=1}^k \ell_{2i}(T) \le \sum_{i=1}^k \ell_{2i-1}(T)$ for
  trees of order $n \ge 4k$, and its $k = 2$ specialization for $n \ge 8$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2008.11543`):
- Section 2 (, lines 100–128): leaf degree characterization, vertex-deletion
  components, star and path trees $S_n, P_n$, small-order tree uniqueness ($n \le 3$), limb sets
  $L_k(T)$, and limb numbers $\ell_k(T)$.
- Lemma 2.1(a)–(f) (, lines 130–299) and Figure 2:
  `limbNumber_one_eq_ncard_leaves`, `limbNumber_one_eq_card_leaves`, `two_le_limbNumber_one`,
  `limbNumber_sub`, `summable_limbNumber`, `sum_Ico_limbNumber`, `tsum_limbNumber`,
  `summable_mul_limbNumber`, `sum_Ico_mul_limbNumber`, `tsum_mul_limbNumber`, and
  `limbNumber_le_limbNumber_one`.
- Proof of Lemma 2.1(g) for $n \ge 8$ (lines 394–433, Figure 4 ) and
  Section 6.6 (lines 1973–1980): `sum_even_limbNumber_le_sum_odd` and
  `limbNumber_two_add_four_le_one_add_three_of_eight_le`.
-/

public section

namespace Papers.arxiv_2008_11543

/-! ### 1. Star and Path Tree Basics -/

section StarAndPath

/-- The canonical star graph $S_n$ on `Fin n` centered at vertex `0` (when $n > 0$). -/
@[expose] def starTree (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u _ ↦ (u : ℕ) = 0

/-- Definitional unfolding of `starTree`. -/
theorem starTree_def (n : ℕ) :
    starTree n = SimpleGraph.fromRel fun u _ : Fin n ↦ (u : ℕ) = 0 :=
  rfl

/-- Two vertices in `starTree n` are adjacent iff they are distinct and one of them has index
`0`. -/
@[simp, grind =]
theorem starTree_adj {n : ℕ} {u v : Fin n} :
    (starTree n).Adj u v ↔ u ≠ v ∧ ((u : ℕ) = 0 ∨ (v : ℕ) = 0) := by
  simp [starTree, SimpleGraph.fromRel]

/-- Decidability of adjacency in `starTree n`. -/
instance instDecidableRelStarTreeAdj (n : ℕ) : DecidableRel (starTree n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ starTree_adj

/-- For positive `n`, `starTree n` coincides with `SimpleGraph.starGraph` centered at `0`. -/
theorem starTree_eq_starGraph {n : ℕ} (hn : 0 < n) :
    starTree n = SimpleGraph.starGraph (⟨0, hn⟩ : Fin n) := by
  ext u v
  simp [Fin.ext_iff]

/-- Every `starTree n` on a positive number of vertices is a tree. -/
theorem isTree_starTree {n : ℕ} (hn : 0 < n) : (starTree n).IsTree := by
  rw [starTree_eq_starGraph hn]
  exact SimpleGraph.isTree_starGraph _

/-- Every `SimpleGraph.pathGraph n` on a positive number of vertices is a tree. -/
theorem isTree_pathGraph {n : ℕ} (hn : 0 < n) : (SimpleGraph.pathGraph n).IsTree :=
  SimpleGraph.isTree_pathGraph.mpr hn.ne'

private noncomputable def starCenterEquivFin {V : Type*} [Fintype V] (r : V) :
    V ≃ Fin (Fintype.card V) := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hzero : Fintype.card {i : Fin (Fintype.card V) // (i : ℕ) = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨⟨0, hpos⟩, rfl⟩, fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext hi)⟩
  have hcard : Fintype.card {x : V // x ≠ r} =
      Fintype.card {i : Fin (Fintype.card V) // (i : ℕ) ≠ 0} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_subtype_compl, Fintype.card_fin, hzero]
  let eSub : {x : V // x ≠ r} ≃ {i : Fin (Fintype.card V) // (i : ℕ) ≠ 0} :=
    Fintype.equivOfCardEq hcard
  exact
    { toFun := fun x ↦ if hx : x = r then ⟨0, hpos⟩ else (eSub ⟨x, hx⟩).1
      invFun := fun i ↦ if hi : (i : ℕ) = 0 then r else (eSub.symm ⟨i, hi⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x = r
        · simp [hx]
        · simp [hx, (eSub ⟨x, hx⟩).2]
      right_inv := fun i ↦ by
        by_cases hi : (i : ℕ) = 0
        · simp only [hi, ↓reduceDIte]
          exact Fin.ext hi.symm
        · simp [hi, (eSub.symm ⟨i, hi⟩).2] }

private lemma starCenterEquivFin_val_eq_zero_iff {V : Type*} [Fintype V] (r : V) (x : V) :
    (starCenterEquivFin r x : ℕ) = 0 ↔ x = r := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  constructor
  · intro hx
    have heq : starCenterEquivFin r x = ⟨0, hpos⟩ := Fin.ext hx
    have hinv := congrArg (starCenterEquivFin r).symm heq
    rw [Equiv.symm_apply_apply] at hinv
    have hr : starCenterEquivFin r r = ⟨0, hpos⟩ := by
      simp [starCenterEquivFin]
    exact hinv.trans ((starCenterEquivFin r).symm_apply_eq.mpr hr.symm)
  · rintro rfl
    simp [starCenterEquivFin]

/-- Graph isomorphism between `SimpleGraph.starGraph r` on a finite type `V` and `starTree` of the
same cardinality, sending the center `r` to vertex `0`. -/
noncomputable def starGraphIsoStarTree {V : Type*} [Fintype V] (r : V) :
    SimpleGraph.starGraph r ≃g starTree (Fintype.card V) where
  toEquiv := starCenterEquivFin r
  map_rel_iff' := by
    intro x y
    rw [starTree_adj, SimpleGraph.starGraph_adj, (starCenterEquivFin r).injective.ne_iff,
      starCenterEquivFin_val_eq_zero_iff, starCenterEquivFin_val_eq_zero_iff]

/-- `starGraphIsoStarTree r` sends the center `r` to vertex `0`. -/
@[simp]
theorem starGraphIsoStarTree_apply_center {V : Type*} [Fintype V] (r : V) :
    starGraphIsoStarTree r r = ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ := by
  ext
  exact (starCenterEquivFin_val_eq_zero_iff r r).mpr rfl

/-- Every finite tree on at most three vertices is isomorphic to the path graph of the same
order. -/
theorem nonempty_iso_pathGraph_of_card_le_three {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : Fintype.card V ≤ 3) :
    Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
  classical
  refine hT.nonempty_iso_pathGraph_of_degree_le_two fun x ↦ ?_
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  have hlt : T.degree x < Fintype.card V := T.degree_lt_card_verts x
  omega

/-- Isomorphism between the 1-vertex path graph and the 1-vertex star tree. -/
def pathGraphOneIsoStarTree : SimpleGraph.pathGraph 1 ≃g starTree 1 where
  toEquiv := Equiv.refl (Fin 1)
  map_rel_iff' := by
    intro u v
    fin_cases u; fin_cases v; simp

/-- Isomorphism between the 2-vertex path graph and the 2-vertex star tree. -/
def pathGraphTwoIsoStarTree : SimpleGraph.pathGraph 2 ≃g starTree 2 where
  toEquiv := Equiv.refl (Fin 2)
  map_rel_iff' := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph_adj]

/-- Isomorphism between the 3-vertex path graph and the 3-vertex star tree, swapping the path
center `1` with the star center `0`. -/
def pathGraphThreeIsoStarTree : SimpleGraph.pathGraph 3 ≃g starTree 3 where
  toEquiv := Equiv.swap (0 : Fin 3) (1 : Fin 3)
  map_rel_iff' := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide

end StarAndPath

/-! ### 2. Leaves, Limb Sets, and Limb Numbers -/

section LimbDefinitions

/-- A vertex `v` of a simple graph `T` is a *leaf* if its neighbor set has cardinality `1`. -/
@[expose] def IsLeafVertex {V : Type*} (T : SimpleGraph V) (v : V) : Prop :=
  (T.neighborSet v).ncard = 1

/-- Definitional characterization of `IsLeafVertex`. -/
theorem isLeafVertex_def {V : Type*} (T : SimpleGraph V) (v : V) :
    IsLeafVertex T v ↔ (T.neighborSet v).ncard = 1 :=
  Iff.rfl

/-- On a finite vertex type with decidable adjacency, `IsLeafVertex T v` holds iff `T.degree v = 1`.
-/
theorem isLeafVertex_iff_degree_eq_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {v : V} :
    IsLeafVertex T v ↔ T.degree v = 1 := by
  rw [isLeafVertex_def, SimpleGraph.ncard_neighborSet]

/-- `IsLeafVertex T v` holds iff `v` has a unique adjacent vertex. -/
theorem isLeafVertex_iff_existsUnique_adj {V : Type*} {T : SimpleGraph V} {v : V} :
    IsLeafVertex T v ↔ ∃! w : V, T.Adj v w := by
  rw [isLeafVertex_def, Set.ncard_eq_one]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨w, hvw, huniq⟩ ↦ ⟨w, ?_⟩⟩
  · have hmem : ∀ z : V, T.Adj v z ↔ z = w := fun z ↦ by
      simpa [Set.ext_iff] using congrFun (congrArg Membership.mem hw) z
    exact ⟨w, (hmem w).mpr rfl, fun z hz ↦ (hmem z).mp hz⟩
  · ext z
    exact ⟨fun hz ↦ huniq z hz, fun hzw ↦ hzw ▸ hvw⟩

/-- The *limb set* $L_k(T)$ of pairs `(v, C)` where `v` is a vertex of `T` and `C` is a connected
component of `T.induce {v}ᶜ` of order `k`. -/
@[expose] def limbSet {V : Type*} (T : SimpleGraph V) (k : ℤ) :
    Set (Σ v : V, (T.induce ({v}ᶜ : Set V)).ConnectedComponent) :=
  {p | (Nat.card p.2 : ℤ) = k}

/-- The *limb number* $\ell_k(T) = |L_k(T)|$, defined as the natural cardinality of `limbSet T k`.
-/
@[expose] noncomputable def limbNumber {V : Type*} (T : SimpleGraph V) (k : ℤ) : ℕ :=
  (limbSet T k).ncard

/-- Definitional unfolding of `limbSet`. -/
theorem limbSet_def {V : Type*} (T : SimpleGraph V) (k : ℤ) :
    limbSet T k = {p | (Nat.card p.2 : ℤ) = k} :=
  rfl

/-- Definitional unfolding of `limbNumber`. -/
theorem limbNumber_def {V : Type*} (T : SimpleGraph V) (k : ℤ) :
    limbNumber T k = (limbSet T k).ncard :=
  rfl

/-- Membership in `limbSet T k` holds iff the component order equals `k`. -/
@[simp, grind =]
theorem mem_limbSet_iff {V : Type*} {T : SimpleGraph V} {k : ℤ}
    {p : Σ v : V, (T.induce ({v}ᶜ : Set V)).ConnectedComponent} :
    p ∈ limbSet T k ↔ (Nat.card p.2 : ℤ) = k :=
  Iff.rfl

/-- The support cardinality `p.2.supp.ncard` of any vertex-deletion component coincides with
`Nat.card p.2`. -/
theorem ncard_supp_eq_natCard_snd {V : Type*} {T : SimpleGraph V}
    (p : Σ v : V, (T.induce ({v}ᶜ : Set V)).ConnectedComponent) :
    p.2.supp.ncard = Nat.card p.2 :=
  p.2.ncard_supp

private lemma limbSet_zero_infinite_of_nonempty {V : Type*} {T : SimpleGraph V}
    (hne : (limbSet T 0).Nonempty) : (limbSet T 0).Infinite := by
  intro hfin
  obtain ⟨⟨v₀, C₀⟩, hC₀⟩ := hne
  rw [mem_limbSet_iff, Nat.cast_eq_zero] at hC₀
  dsimp only at hC₀
  have hne_C₀ : Nonempty C₀ := C₀.connected_toSimpleGraph.nonempty
  have hinf_C₀ : Infinite C₀ :=
    (Nat.card_eq_zero.mp hC₀).resolve_left (not_isEmpty_of_nonempty C₀)
  let S : Set V := Sigma.fst '' limbSet T 0
  have hS_fin : S.Finite := hfin.image Sigma.fst
  have hmem_S_of_inf : ∀ {w : V} (C : (T.induce ({w}ᶜ : Set V)).ConnectedComponent),
      Infinite C → w ∈ S := fun {w} C hC ↦
    ⟨⟨w, C⟩, mem_limbSet_iff.mpr
      (by dsimp only; rw [Nat.card_eq_zero.mpr (Or.inr hC), Nat.cast_zero]), rfl⟩
  let U : Set V := (fun x : C₀ ↦ x.1.1) '' Set.univ
  have hinj_U : Function.Injective (fun x : C₀ ↦ x.1.1) := fun _ _ h ↦
    Subtype.ext (Subtype.ext h)
  have hU_inf : U.Infinite := Set.infinite_univ.image hinj_U.injOn
  obtain ⟨x₀, hx₀U, hx₀S⟩ := (hU_inf.sdiff hS_fin).nonempty
  obtain ⟨c₀, -, rfl⟩ := hx₀U
  let H : SimpleGraph C₀ := C₀.toSimpleGraph
  have hH_conn : H.Connected := C₀.connected_toSimpleGraph
  let K := H.induce ({c₀}ᶜ : Set C₀)
  have hK_fin : ∀ D : K.ConnectedComponent, Finite D := by
    intro D
    by_contra hD_inf
    rw [not_finite_iff_infinite] at hD_inf
    obtain ⟨y₀, hy₀⟩ := D.nonempty_supp
    let homK : K →g T.induce ({c₀.1.1}ᶜ : Set V) :=
      ⟨fun u ↦ ⟨u.1.1.1, fun h ↦ u.2 (hinj_U h)⟩, fun h ↦ h⟩
    let g : D → ({c₀.1.1}ᶜ : Set V) := fun z ↦ homK z.1
    have hg_inj : Function.Injective g := fun a b h ↦ by
      have hval : (g a).1 = (g b).1 := congrArg (Subtype.val (p := (· ∈ ({c₀.1.1}ᶜ : Set V)))) h
      exact Subtype.ext (Subtype.ext (hinj_U hval))
    let C' := (T.induce ({c₀.1.1}ᶜ : Set V)).connectedComponentMk (g ⟨y₀, hy₀⟩)
    let g' : D → C' := fun z ↦ by
      refine ⟨g z, ?_⟩
      change g z ∈ C'.supp
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      obtain ⟨p⟩ := D.reachable_of_mem_supp z.2 hy₀
      exact SimpleGraph.ConnectedComponent.sound ⟨p.map homK⟩
    have hg'_inj : Function.Injective g' := fun a b h ↦ hg_inj (congrArg Subtype.val h)
    exact hx₀S (hmem_S_of_inf C' (Infinite.of_injective g' hg'_inj))
  have hcompl_inf : Infinite ({c₀}ᶜ : Set C₀) :=
    (Set.finite_singleton c₀).infinite_compl.to_subtype
  have hKC_inf : Infinite K.ConnectedComponent := by
    by_contra hKC_fin
    rw [not_infinite_iff_finite] at hKC_fin
    have : Finite (Σ D : K.ConnectedComponent, D) := Finite.instSigma
    have : Finite ({c₀}ᶜ : Set C₀) :=
      Finite.of_equiv _ K.verticesEquivSigmaConnectedComponent.symm
    exact hcompl_inf.false
  let hit : {z : ({c₀}ᶜ : Set C₀) // z.1.1.1 ∈ S} → K.ConnectedComponent :=
    fun z ↦ K.connectedComponentMk z.1
  have hsub_fin : Finite {z : ({c₀}ᶜ : Set C₀) // z.1.1.1 ∈ S} := by
    refine hS_fin.to_subtype.of_injective (fun z ↦ (⟨z.1.1.1.1, z.2⟩ : S)) fun a b h ↦ ?_
    have hval : a.1.1.1.1 = b.1.1.1.1 := congrArg (Subtype.val (p := (· ∈ S))) h
    exact Subtype.ext (Subtype.ext (hinj_U hval))
  have hnot_surj : ¬Function.Surjective hit := fun hsurj ↦ by
    have : Finite K.ConnectedComponent := Finite.of_surjective hit hsurj
    exact hKC_inf.false
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : K.ConnectedComponent, ∀ z ∈ D₀.supp, z.1.1.1 ∉ S := by
    by_contra hall
    push Not at hall
    exact hnot_surj fun D ↦ by
      obtain ⟨z, hzD, hzS⟩ := hall D
      exact ⟨⟨z, hzS⟩, hzD⟩
  obtain ⟨u₀, hu₀D⟩ := D₀.nonempty_supp
  have hu₀S : u₀.1.1.1 ∉ S := hD₀ u₀ hu₀D
  let w₀ : V := u₀.1.1.1
  have hc₀w : c₀.1.1 ≠ w₀ := fun h ↦ u₀.2 (hinj_U h.symm)
  let C_big := (T.induce ({w₀}ᶜ : Set V)).connectedComponentMk ⟨c₀.1.1, hc₀w⟩
  have hzw_ne : ∀ {D : K.ConnectedComponent}, D ≠ D₀ → ∀ {z : ({c₀}ᶜ : Set C₀)},
      z ∈ D.supp → z.1.1.1 ≠ w₀ := fun {D} hDne {z} hz h ↦
    hDne (SimpleGraph.ConnectedComponent.eq_of_common_vertex
      (Subtype.ext (hinj_U h) ▸ hz) hu₀D)
  have hmem_big : ∀ (D : {D : K.ConnectedComponent // D ≠ D₀}),
      (⟨(D.1.nonempty_supp.some).1.1.1, hzw_ne D.2 D.1.nonempty_supp.some_mem⟩ :
        ({w₀}ᶜ : Set V)) ∈ C_big := by
    rintro ⟨D, hDne⟩
    change _ ∈ C_big.supp
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    refine SimpleGraph.ConnectedComponent.sound (SimpleGraph.Reachable.symm ?_)
    obtain ⟨y, hy⟩ := D.nonempty_supp
    obtain ⟨p⟩ := hH_conn y.1 c₀
    have hy_in : y.1 ∈ Subtype.val '' D.supp := ⟨y, hy, rfl⟩
    have hc₀_out : c₀ ∉ Subtype.val '' D.supp := by rintro ⟨z, -, hz⟩; exact z.2 hz
    obtain ⟨d, -, hd₁, hd₂⟩ := p.exists_boundary_dart (Subtype.val '' D.supp) hy_in hc₀_out
    obtain ⟨b', hb_supp, hb_eq⟩ := hd₁
    have hd₂_eq : d.snd = c₀ := by
      by_contra hne
      let d₂' : ({c₀}ᶜ : Set C₀) := ⟨d.snd, hne⟩
      have hadj_K : K.Adj b' d₂' := by change H.Adj b'.1 d.snd; rw [hb_eq]; exact d.adj
      exact hd₂ ⟨d₂', D.mem_supp_of_adj_mem_supp hb_supp hadj_K, rfl⟩
    let b₀ : C₀ := b'.1
    have hbr : H.Adj c₀ b₀ := by
      rw [← hd₂_eq, show b₀ = d.fst from hb_eq]
      exact d.adj.symm
    have hstep : (T.induce ({w₀}ᶜ : Set V)).Adj ⟨c₀.1.1, hc₀w⟩
        ⟨b'.1.1.1, hzw_ne hDne hb_supp⟩ := hbr
    let hom : D.toSimpleGraph →g T.induce ({w₀}ᶜ : Set V) :=
      ⟨fun z ↦ ⟨z.1.1.1.1, hzw_ne hDne z.2⟩, fun h ↦ h⟩
    exact hstep.reachable.trans
      ((D.reachable_toSimpleGraph hb_supp D.nonempty_supp.some_mem).map hom)
  have hrest_inf : Infinite {D : K.ConnectedComponent // D ≠ D₀} :=
    (Set.finite_singleton D₀).infinite_compl.to_subtype
  let emb : {D : K.ConnectedComponent // D ≠ D₀} → C_big := fun D ↦
    ⟨⟨(D.1.nonempty_supp.some).1.1.1, hzw_ne D.2 D.1.nonempty_supp.some_mem⟩, hmem_big D⟩
  have hemb_inj : Function.Injective emb := fun D₁ D₂ h ↦ by
    have hz_eq : D₁.1.nonempty_supp.some = D₂.1.nonempty_supp.some :=
      Subtype.ext (hinj_U (congrArg (fun x : C_big ↦ x.1.1) h))
    exact Subtype.ext (SimpleGraph.ConnectedComponent.eq_of_common_vertex
      D₁.1.nonempty_supp.some_mem (hz_eq ▸ D₂.1.nonempty_supp.some_mem))
  exact hu₀S (hmem_S_of_inf C_big (Infinite.of_injective emb hemb_inj))

/-- For any simple graph `T` and `k ≤ 0`, the limb number $\ell_k(T)$ vanishes. -/
theorem limbNumber_eq_zero_of_le_zero {V : Type*} (T : SimpleGraph V) {k : ℤ} (hk : k ≤ 0) :
    limbNumber T k = 0 := by
  rcases lt_or_eq_of_le hk with hlt | rfl
  · have hemp : limbSet T k = ∅ := by
      ext p
      simp only [mem_limbSet_iff, Set.mem_empty_iff_false, iff_false]
      omega
    simp [limbNumber_def, hemp]
  · rcases (limbSet T 0).eq_empty_or_nonempty with hemp | hne
    · simp [limbNumber_def, hemp]
    · exact (limbSet_zero_infinite_of_nonempty hne).ncard

private lemma ncard_compl_singleton {V : Type*} [Fintype V] (v : V) :
    ({v}ᶜ : Set V).ncard = Fintype.card V - 1 := by
  have h := Set.ncard_add_ncard_compl ({v} : Set V)
  rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at h
  omega

/-- For any finite simple graph `T` and `k ≥ Fintype.card V`, the limb number $\ell_k(T)$
vanishes. -/
theorem limbNumber_eq_zero_of_card_le {V : Type*} [Fintype V] (T : SimpleGraph V) {k : ℤ}
    (hk : (Fintype.card V : ℤ) ≤ k) :
    limbNumber T k = 0 := by
  have hemp : limbSet T k = ∅ := by
    ext ⟨v, C⟩
    simp only [mem_limbSet_iff, Set.mem_empty_iff_false, iff_false]
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have hsub : Subtype.val '' C.supp ⊆ ({v}ᶜ : Set V) := by rintro _ ⟨u, -, rfl⟩; exact u.2
    have hle₁ : Nat.card C ≤ Fintype.card V - 1 := by
      rw [← ncard_compl_singleton v, ← SimpleGraph.ConnectedComponent.ncard_supp,
        ← Set.ncard_image_of_injective C.supp Subtype.val_injective]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  simp [limbNumber_def, hemp]

namespace Iso

/-- Graph isomorphism preserves leaf vertices. -/
@[simp]
theorem isLeafVertex_iff {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (e : T₁ ≃g T₂) {v : V₁} :
    IsLeafVertex T₂ (e v) ↔ IsLeafVertex T₁ v := by
  have himg : T₂.neighborSet (e v) = e '' T₁.neighborSet v := by
    ext w
    constructor
    · intro hw
      exact ⟨e.symm w, e.map_rel_iff.mp (by simpa using hw), e.apply_symm_apply w⟩
    · rintro ⟨u, hu, rfl⟩
      exact e.map_rel_iff.mpr hu
  rw [isLeafVertex_def, isLeafVertex_def, himg, Set.ncard_image_of_injective _ e.injective]

private def induceComplIso {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (e : T₁ ≃g T₂) (v : V₁) :
    T₁.induce ({v}ᶜ : Set V₁) ≃g T₂.induce ({e v}ᶜ : Set V₂) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.1, fun h ↦ x.2 (e.injective h)⟩
      invFun := fun y ↦
        ⟨e.symm y.1, fun h ↦ y.2 ((e.apply_symm_apply y.1).symm.trans (congrArg e h))⟩
      left_inv := fun x ↦ Subtype.ext (e.left_inv x.1)
      right_inv := fun y ↦ Subtype.ext (e.right_inv y.1) }
  map_rel_iff' := e.map_rel_iff

/-- Bijection between `limbSet T₁ k` and `limbSet T₂ k` induced by a graph isomorphism
`e : T₁ ≃g T₂`. -/
def limbSetEquiv {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (e : T₁ ≃g T₂) (k : ℤ) :
    limbSet T₁ k ≃ limbSet T₂ k where
  toFun p :=
    ⟨⟨e p.1.1, (induceComplIso e p.1.1).connectedComponentEquiv p.1.2⟩, by
      rw [mem_limbSet_iff]
      dsimp only
      have hcard : Nat.card ((induceComplIso e p.1.1).connectedComponentEquiv p.1.2) =
          Nat.card p.1.2 := by
        rw [← SimpleGraph.ConnectedComponent.ncard_supp,
          ← SimpleGraph.ConnectedComponent.ncard_supp, ← Nat.card_coe_set_eq,
          ← Nat.card_coe_set_eq]
        exact (Nat.card_congr (p.1.2.isoEquivSupp (induceComplIso e p.1.1))).symm
      rw [hcard]
      exact p.2⟩
  invFun q :=
    ⟨⟨e.symm q.1.1, (induceComplIso e.symm q.1.1).connectedComponentEquiv q.1.2⟩, by
      rw [mem_limbSet_iff]
      dsimp only
      have hcard : Nat.card ((induceComplIso e.symm q.1.1).connectedComponentEquiv q.1.2) =
          Nat.card q.1.2 := by
        rw [← SimpleGraph.ConnectedComponent.ncard_supp,
          ← SimpleGraph.ConnectedComponent.ncard_supp, ← Nat.card_coe_set_eq,
          ← Nat.card_coe_set_eq]
        exact (Nat.card_congr (q.1.2.isoEquivSupp (induceComplIso e.symm q.1.1))).symm
      rw [hcard]
      exact q.2⟩
  left_inv := by
    rintro ⟨⟨v, C⟩, hvC⟩
    apply Subtype.ext
    dsimp only
    revert hvC
    refine C.ind fun x _ ↦ ?_
    refine Sigma.ext (e.symm_apply_apply v) ?_
    rw [SimpleGraph.Iso.connectedComponentEquiv_apply,
      SimpleGraph.Iso.connectedComponentEquiv_apply,
      SimpleGraph.ConnectedComponent.map_mk, SimpleGraph.ConnectedComponent.map_mk]
    have hrec : ∀ {u w : V₁} (huw : u = w) (y : ({u}ᶜ : Set V₁)) (z : ({w}ᶜ : Set V₁)),
        y.1 = z.1 → HEq ((T₁.induce ({u}ᶜ : Set V₁)).connectedComponentMk y)
          ((T₁.induce ({w}ᶜ : Set V₁)).connectedComponentMk z) := by
      rintro u _ rfl y z hyz
      exact heq_of_eq (congrArg _ (Subtype.ext hyz))
    exact hrec (e.symm_apply_apply v) _ x (e.symm_apply_apply x.1)
  right_inv := by
    rintro ⟨⟨w, C⟩, hwC⟩
    apply Subtype.ext
    dsimp only
    revert hwC
    refine C.ind fun y _ ↦ ?_
    refine Sigma.ext (e.apply_symm_apply w) ?_
    rw [SimpleGraph.Iso.connectedComponentEquiv_apply,
      SimpleGraph.Iso.connectedComponentEquiv_apply,
      SimpleGraph.ConnectedComponent.map_mk, SimpleGraph.ConnectedComponent.map_mk]
    have hrec : ∀ {u z : V₂} (huz : u = z) (x₁ : ({u}ᶜ : Set V₂)) (x₂ : ({z}ᶜ : Set V₂)),
        x₁.1 = x₂.1 → HEq ((T₂.induce ({u}ᶜ : Set V₂)).connectedComponentMk x₁)
          ((T₂.induce ({z}ᶜ : Set V₂)).connectedComponentMk x₂) := by
      rintro u _ rfl x₁ x₂ hx
      exact heq_of_eq (congrArg _ (Subtype.ext hx))
    exact hrec (e.apply_symm_apply w) _ y (e.apply_symm_apply y.1)

/-- Graph isomorphism preserves all limb numbers $\ell_k(T)$. -/
theorem limbNumber_eq {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (e : T₁ ≃g T₂) (k : ℤ) :
    limbNumber T₁ k = limbNumber T₂ k := by
  rw [limbNumber_def, limbNumber_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (limbSetEquiv e k)

end Iso

/-- Every connected component of `T.induce {v}ᶜ` in a tree `T` is itself a tree. -/
theorem isTree_toSimpleGraph_compl {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v : V)
    (C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent) :
    C.toSimpleGraph.IsTree :=
  (hT.isAcyclic.induce ({v}ᶜ : Set V)).isTree_connectedComponent C

/-- For any finite simple graph `T` and vertex `v`, the orders of the connected components of
`T.induce {v}ᶜ` sum to `Fintype.card V - 1`. -/
theorem tsum_card_connectedComponent_compl {V : Type*} [Fintype V] (T : SimpleGraph V) (v : V) :
    (∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent, Nat.card C) = Fintype.card V - 1 := by
  classical
  rw [tsum_fintype]
  simp_rw [← SimpleGraph.ConnectedComponent.ncard_supp]
  rw [(T.induce ({v}ᶜ : Set V)).sum_connectedComponent_ncard_supp, Nat.card_coe_set_eq,
    ncard_compl_singleton]

/-- In a tree `T`, the number of connected components of `T.induce {v}ᶜ` equals the number of
neighbors of `v`. -/
theorem natCard_connectedComponent_compl_eq_ncard_neighborSet {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) :
    Nat.card (T.induce ({v}ᶜ : Set V)).ConnectedComponent = (T.neighborSet v).ncard := by
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_congr (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT v)).symm

/-- Double-sum reindexing identity grouping vertex-deletion components of a finite simple graph by
their order $k \in \{1, \dots, |V| - 1\}$. -/
theorem sum_tsum_comp_eq_sum_limbNumber {V : Type*} [Fintype V] (T : SimpleGraph V)
    {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (f : ℕ → M) :
    (∑ v : V, ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent, f (Nat.card C)) =
      ∑ k ∈ Finset.Ico 1 (Fintype.card V), limbNumber T (k : ℤ) • f k := by
  classical
  let P := Σ v : V, (T.induce ({v}ᶜ : Set V)).ConnectedComponent
  have hmem_Ico : ∀ p : P, Nat.card p.2 ∈ Finset.Ico 1 (Fintype.card V) := by
    rintro ⟨v, C⟩
    rw [Finset.mem_Ico]
    dsimp only
    have hpos_C : 1 ≤ Nat.card C := by
      have : Nonempty C := C.connected_toSimpleGraph.nonempty
      exact Nat.card_pos
    have hpos_V : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have hsub : Subtype.val '' C.supp ⊆ ({v}ᶜ : Set V) := by rintro _ ⟨u, -, rfl⟩; exact u.2
    have hle : Nat.card C ≤ Fintype.card V - 1 := by
      rw [← ncard_compl_singleton v, ← SimpleGraph.ConnectedComponent.ncard_supp,
        ← Set.ncard_image_of_injective C.supp Subtype.val_injective]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  simp_rw [tsum_fintype]
  have hsig : (∑ v : V, ∑ C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent, f (Nat.card C)) =
      ∑ p : P, f (Nat.card p.2) :=
    (Fintype.sum_sigma (f := fun p : P ↦ f (Nat.card p.2))).symm
  rw [hsig]
  change ∑ p ∈ (Finset.univ : Finset P), f (Nat.card p.2) = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : P ↦ Nat.card p.2)
    (fun p _ ↦ hmem_Ico p)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∑ p ∈ Finset.univ.filter (fun p : P ↦ Nat.card p.2 = k), f (Nat.card p.2) =
      (Finset.univ.filter (fun p : P ↦ Nat.card p.2 = k)).card • f k := by
    rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const]
  rw [hcongr]
  have hcard : (Finset.univ.filter (fun p : P ↦ Nat.card p.2 = k)).card = limbNumber T (k : ℤ) := by
    rw [limbNumber_def, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.cast_inj.symm
  rw [hcard]

/-- Real-valued specialization of `sum_tsum_comp_eq_sum_limbNumber`. -/
theorem sum_tsum_comp_eq_sum_limbNumber_real {V : Type*} [Fintype V] (T : SimpleGraph V)
    (f : ℕ → ℝ) :
    (∑ v : V, ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent, f (Nat.card C)) =
      ∑ k ∈ Finset.Ico 1 (Fintype.card V), (limbNumber T (k : ℤ) : ℝ) * f k := by
  rw [sum_tsum_comp_eq_sum_limbNumber T f]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nsmul_eq_mul]

/-- The order of the connected component of `T.induce {v}ᶜ` associated to a neighbor `w` of `v` in
a tree `T` equals `(T.bridgeReachSet w.1 v).ncard`. -/
theorem natCard_neighborSetEquivConnectedComponentCompl {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) (w : T.neighborSet v) :
    Nat.card (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT v w) =
      (T.bridgeReachSet w.1 v).ncard := by
  rw [← SimpleGraph.ConnectedComponent.ncard_supp,
    ← Set.ncard_image_of_injective _ Subtype.val_injective,
    hT.image_val_supp_neighborSetEquivConnectedComponentCompl v w]

/-- Neighbor-indexed rewrite of the sum over connected components of `T.induce {v}ᶜ` in a tree
`T`. -/
theorem tsum_comp_eq_tsum_neighborSet {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) (f : ℕ → ℝ) :
    (∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent, f (Nat.card C)) =
      ∑' w : T.neighborSet v, f (T.bridgeReachSet w.1 v).ncard := by
  rw [← (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT v).tsum_eq]
  refine tsum_congr fun w ↦ ?_
  rw [natCard_neighborSetEquivConnectedComponentCompl hT v w]

end LimbDefinitions

/-! ### 3. Fundamental Properties of Limb Numbers -/

section LimbProperties

private noncomputable def sigmaNeighborSetEquivCompl {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) :
    (Σ v : V, T.neighborSet v) ≃ (Σ v : V, (T.induce ({v}ᶜ : Set V)).ConnectedComponent) :=
  Equiv.sigmaCongrRight fun v ↦ TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT v

private lemma limbNumber_eq_ncard_sigmaNeighborSet {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (k : ℤ) :
    limbNumber T k =
      {p : Σ v : V, T.neighborSet v | ((T.bridgeReachSet p.2.1 p.1).ncard : ℤ) = k}.ncard := by
  let e := sigmaNeighborSetEquivCompl hT
  have himg : e '' {p : Σ v : V, T.neighborSet v |
      ((T.bridgeReachSet p.2.1 p.1).ncard : ℤ) = k} = limbSet T k := by
    ext q
    constructor
    · rintro ⟨⟨v, w⟩, hvw, rfl⟩
      simp only [e, sigmaNeighborSetEquivCompl, Equiv.sigmaCongrRight_apply, mem_limbSet_iff,
        natCard_neighborSetEquivConnectedComponentCompl hT v w]
      exact hvw
    · intro hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      rcases q with ⟨v, C⟩
      simp only [mem_limbSet_iff] at hq
      simp only [Set.mem_ofPred_eq, e, sigmaNeighborSetEquivCompl]
      have hcard := natCard_neighborSetEquivConnectedComponentCompl hT v
        ((TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT v).symm C)
      rw [Equiv.apply_symm_apply] at hcard
      exact hcard.symm ▸ hq
  rw [limbNumber_def, ← himg, Set.ncard_image_of_injective _ e.injective]

private lemma ncard_bridgeReachSet_eq_one_iff_isLeaf {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {v w : V} (hvw : T.Adj v w) :
    (T.bridgeReachSet w v).ncard = 1 ↔ IsLeafVertex T w := by
  constructor
  · intro hcard
    obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hcard
    have hw_mem : w ∈ T.bridgeReachSet w v := T.self_mem_bridgeReachSet w v
    rw [hu, Set.mem_singleton_iff] at hw_mem
    subst hw_mem
    rw [isLeafVertex_iff_existsUnique_adj]
    refine ⟨v, hvw.symm, fun z hwz ↦ ?_⟩
    by_contra hzv
    have hne_edge : s(w, z) ≠ s(w, v) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨h₁, -⟩
      · exact hzv h
      · exact hvw.ne h₁.symm
    have hz_mem : z ∈ T.bridgeReachSet w v :=
      (hwz.mem_bridgeReachSet_iff hne_edge).mp (T.self_mem_bridgeReachSet w v)
    rw [hu, Set.mem_singleton_iff] at hz_mem
    exact hwz.ne hz_mem.symm
  · intro hleaf
    obtain ⟨u, hwu, huniq⟩ := isLeafVertex_iff_existsUnique_adj.mp hleaf
    have huv : v = u := huniq v hvw.symm
    subst huv
    have hdiff : T.neighborSet w \ {v} = ∅ := by
      ext z
      simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]
      exact huniq z
    have hbr := hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hvw.symm
    rw [hdiff] at hbr
    simp [hbr]

/-- In a tree `T`, the first limb number $\ell_1(T)$ equals the natural cardinality of the set of
leaves of `T`. -/
theorem limbNumber_one_eq_ncard_leaves {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) :
    limbNumber T 1 = {v : V | IsLeafVertex T v}.ncard := by
  rw [limbNumber_eq_ncard_sigmaNeighborSet hT 1, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  let S : Set (Σ v : V, T.neighborSet v) :=
    {p | ((T.bridgeReachSet p.2.1 p.1).ncard : ℤ) = 1}
  refine Nat.card_congr (Equiv.ofBijective
    (fun p : S ↦ (⟨p.1.2.1, ?_⟩ : {v : V // IsLeafVertex T v})) ⟨?_, ?_⟩)
  · rcases p with ⟨⟨v, u, hvu⟩, hp⟩
    simp only [S, Set.mem_ofPred_eq, Nat.cast_eq_one] at hp
    exact (ncard_bridgeReachSet_eq_one_iff_isLeaf hT hvu).mp hp
  · rintro ⟨⟨v₁, w₁, h₁⟩, hp₁⟩ ⟨⟨v₂, w₂, h₂⟩, hp₂⟩ hw_eq
    have hw_val : w₁ = w₂ := congrArg Subtype.val hw_eq
    subst hw_val
    simp only [Set.mem_ofPred_eq, Nat.cast_eq_one] at hp₁
    have hleaf := (ncard_bridgeReachSet_eq_one_iff_isLeaf hT h₁).mp hp₁
    obtain ⟨_, -, huniq⟩ := isLeafVertex_iff_existsUnique_adj.mp hleaf
    have hv₁₂ : v₁ = v₂ := (huniq v₁ h₁.symm).trans (huniq v₂ h₂.symm).symm
    subst hv₁₂
    rfl
  · rintro ⟨w, hw⟩
    obtain ⟨v, hwv, -⟩ := isLeafVertex_iff_existsUnique_adj.mp hw
    refine ⟨⟨⟨v, w, hwv.symm⟩, ?_⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, Nat.cast_eq_one]
    exact (ncard_bridgeReachSet_eq_one_iff_isLeaf hT hwv.symm).mpr hw

/-- In a finite tree `T` with decidable adjacency, $\ell_1(T)$ equals `T.leaves.card`. -/
theorem limbNumber_one_eq_card_leaves {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    limbNumber T 1 = T.leaves.card := by
  rw [limbNumber_one_eq_ncard_leaves hT, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp [isLeafVertex_iff_degree_eq_one]

/-- Every finite tree on more than one vertex satisfies $\ell_1(T) \ge 2$. -/
theorem two_le_limbNumber_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 1 < Fintype.card V) :
    2 ≤ limbNumber T 1 := by
  classical
  rw [limbNumber_one_eq_card_leaves hT]
  exact hT.two_le_card_leaves hn

/-- Complementary symmetry of limb numbers: for every finite tree `T` and integer `k`,
$\ell_k(T) = \ell_{|V| - k}(T)$. -/
theorem limbNumber_sub {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (k : ℤ) :
    limbNumber T k = limbNumber T ((Fintype.card V : ℤ) - k) := by
  rw [limbNumber_eq_ncard_sigmaNeighborSet hT k,
    limbNumber_eq_ncard_sigmaNeighborSet hT ((Fintype.card V : ℤ) - k)]
  let swap : (Σ v : V, T.neighborSet v) ≃ (Σ v : V, T.neighborSet v) :=
    { toFun := fun p ↦ ⟨p.2.1, p.1, p.2.2.symm⟩
      invFun := fun p ↦ ⟨p.2.1, p.1, p.2.2.symm⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have himg : swap '' {p : Σ v : V, T.neighborSet v |
      ((T.bridgeReachSet p.2.1 p.1).ncard : ℤ) = k} =
      {p : Σ v : V, T.neighborSet v |
        ((T.bridgeReachSet p.2.1 p.1).ncard : ℤ) = (Fintype.card V : ℤ) - k} := by
    ext ⟨w, v, hwv⟩
    constructor
    · rintro ⟨⟨v', w', hv'w'⟩, hp, hswap⟩
      simp only [swap, Equiv.coe_fn_mk, Sigma.mk.injEq] at hswap
      obtain ⟨rfl, hw_eq⟩ := hswap
      have hv_eq : v' = v := congrArg Subtype.val (eq_of_heq hw_eq)
      subst hv_eq
      simp only [Set.mem_ofPred_eq] at hp ⊢
      have hsum := hT.ncard_bridgeReachSet_add_swap hv'w'
      omega
    · intro hq
      refine ⟨⟨v, w, hwv.symm⟩, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq] at hq ⊢
      have hsum := hT.ncard_bridgeReachSet_add_swap hwv
      omega
  rw [← himg, Set.ncard_image_of_injective _ swap.injective]

private def limbSupportFinset (n : ℕ) : Finset ℤ :=
  (Finset.Ico 1 n).map Nat.castEmbedding

private lemma limbNumber_eq_zero_of_notMem_support {V : Type*} [Fintype V] (T : SimpleGraph V)
    {k : ℤ} (hk : k ∉ limbSupportFinset (Fintype.card V)) :
    limbNumber T k = 0 := by
  by_cases hle : k ≤ 0
  · exact limbNumber_eq_zero_of_le_zero T hle
  · refine limbNumber_eq_zero_of_card_le T ?_
    by_contra hlt
    apply hk
    simp only [limbSupportFinset, Finset.mem_map, Finset.mem_Ico, Nat.castEmbedding_apply]
    exact ⟨k.toNat, ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩

/-- For any finite simple graph `T`, `limbNumber T : ℤ → ℕ` is summable. -/
theorem summable_limbNumber {V : Type*} [Finite V] (T : SimpleGraph V) :
    Summable (limbNumber T) := by
  cases nonempty_fintype V
  exact summable_of_ne_finset_zero (s := limbSupportFinset (Fintype.card V)) fun _ hk ↦
    limbNumber_eq_zero_of_notMem_support T hk

/-- In a finite tree `T`, the sum of $\ell_k(T)$ over $1 \le k < |V|$ equals $2(|V| - 1)$. -/
theorem sum_Ico_limbNumber {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    (∑ k ∈ Finset.Ico 1 (Fintype.card V), limbNumber T (k : ℤ)) = 2 * (Fintype.card V - 1) := by
  classical
  have hre := sum_tsum_comp_eq_sum_limbNumber T (fun _ : ℕ ↦ (1 : ℕ))
  simp only [smul_eq_mul, mul_one] at hre
  rw [← hre]
  have hdeg : ∀ v : V,
      (∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent, (1 : ℕ)) = T.degree v := by
    intro v
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Fintype.card_eq_nat_card, natCard_connectedComponent_compl_eq_ncard_neighborSet hT v,
      SimpleGraph.ncard_neighborSet]
  simp_rw [hdeg]
  rw [T.sum_degrees_eq_twice_card_edges]
  have hedge := hT.card_edgeFinset
  omega

/-- In a finite tree `T`, $\sum_{k \in \mathbb{Z}} \ell_k(T) = 2(|V| - 1)$. -/
theorem tsum_limbNumber {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    (∑' k : ℤ, limbNumber T k) = 2 * (Fintype.card V - 1) := by
  rw [tsum_eq_sum (s := limbSupportFinset (Fintype.card V)) fun _ hk ↦
    limbNumber_eq_zero_of_notMem_support T hk]
  simp only [limbSupportFinset, Finset.sum_map, Nat.castEmbedding_apply]
  exact sum_Ico_limbNumber hT

/-- For any finite simple graph `T`, `fun k : ℤ ↦ k * (limbNumber T k : ℤ)` is summable. -/
theorem summable_mul_limbNumber {V : Type*} [Finite V] (T : SimpleGraph V) :
    Summable (fun k : ℤ ↦ k * (limbNumber T k : ℤ)) := by
  cases nonempty_fintype V
  exact summable_of_ne_finset_zero (s := limbSupportFinset (Fintype.card V)) fun k hk ↦ by
    simp [limbNumber_eq_zero_of_notMem_support T hk]

/-- In a finite tree `T`, $\sum_{k=1}^{|V|-1} k\,\ell_k(T) = |V|(|V| - 1)$. -/
theorem sum_Ico_mul_limbNumber {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    (∑ k ∈ Finset.Ico 1 (Fintype.card V), k * limbNumber T (k : ℤ)) =
      Fintype.card V * (Fintype.card V - 1) := by
  set n := Fintype.card V
  have hdouble : 2 * ∑ k ∈ Finset.Ico 1 n, k * limbNumber T (k : ℤ) =
      n * ∑ k ∈ Finset.Ico 1 n, limbNumber T (k : ℤ) := by
    have hrefl : (∑ k ∈ Finset.Ico 1 n, k * limbNumber T (k : ℤ)) =
        ∑ k ∈ Finset.Ico 1 n, (n - k) * limbNumber T (k : ℤ) := by
      refine Finset.sum_bij (fun k _ ↦ n - k) (fun k hk ↦ ?_) (fun a ha b hb hab ↦ ?_)
        (fun b hb ↦ ?_) (fun k hk ↦ ?_)
      · rw [Finset.mem_Ico] at hk ⊢; omega
      · rw [Finset.mem_Ico] at ha hb; omega
      · rw [Finset.mem_Ico] at hb
        exact ⟨n - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [Finset.mem_Ico] at hk
        have hcast : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
        rw [hcast, ← limbNumber_sub hT (k : ℤ)]
        congr 1; omega
    rw [two_mul]
    conv_rhs => rw [Finset.mul_sum]
    conv_lhs => rhs; rw [hrefl]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    rw [← Nat.add_mul, Nat.add_sub_of_le hk.2.le]
  rw [sum_Ico_limbNumber hT] at hdouble
  exact Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two (by rw [hdouble]; ring)

/-- In a finite tree `T`, $\sum_{k \in \mathbb{Z}} k\,\ell_k(T) = |V|(|V| - 1)$. -/
theorem tsum_mul_limbNumber {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    (∑' k : ℤ, k * (limbNumber T k : ℤ)) =
      (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  rw [tsum_eq_sum (s := limbSupportFinset (Fintype.card V)) fun k hk ↦ by
    simp [limbNumber_eq_zero_of_notMem_support T hk]]
  simp only [limbSupportFinset, Finset.sum_map, Nat.castEmbedding_apply]
  have hnat := congrArg (Nat.cast (R := ℤ)) (sum_Ico_mul_limbNumber hT)
  push_cast at hnat
  rw [hnat, Nat.cast_sub hpos, Nat.cast_one]

private lemma reachable_deleteEdges_of_walk_avoid {V : Type*} {T : SimpleGraph V}
    {x₁ y₁ x₂ y₂ : V} (hy₁ : y₁ ∉ T.bridgeReachSet y₂ x₂)
    {a b : V} (q : (T.deleteEdges {s(y₂, x₂)}).Walk a b) (ha : a ∈ T.bridgeReachSet y₂ x₂) :
    (T.deleteEdges {s(y₁, x₁)}).Reachable a b := by
  induction q with
  | nil => exact .rfl
  | @cons a c b hac q' ih =>
    have hc : c ∈ T.bridgeReachSet y₂ x₂ :=
      SimpleGraph.mem_bridgeReachSet.mpr
        ((SimpleGraph.mem_bridgeReachSet.mp ha).trans hac.reachable)
    have hne : s(a, c) ≠ s(y₁, x₁) := by
      intro heq
      rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left y₁ x₁) with rfl | rfl
      · exact hy₁ ha
      · exact hy₁ hc
    have hadj : (T.deleteEdges {s(y₁, x₁)}).Adj a c :=
      SimpleGraph.deleteEdges_adj.mpr ⟨SimpleGraph.deleteEdges_le _ hac, hne⟩
    exact hadj.reachable.trans (ih hc)

private lemma bridgeReachSet_ssubset_or_disjoint {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {x₁ y₁ x₂ y₂ : V} (h₁ : T.Adj x₁ y₁) (h₂ : T.Adj x₂ y₂)
    (he : s(x₁, y₁) ≠ s(x₂, y₂)) (hx₁ : x₁ ∉ T.bridgeReachSet y₂ x₂) :
    T.bridgeReachSet y₂ x₂ ⊂ T.bridgeReachSet y₁ x₁ ∨
      Disjoint (T.bridgeReachSet y₁ x₁) (T.bridgeReachSet y₂ x₂) := by
  have he' : s(x₁, y₁) ≠ s(y₂, x₂) := by rw [Sym2.eq_swap (a := y₂)]; exact he
  have hy₁ : y₁ ∉ T.bridgeReachSet y₂ x₂ := fun hy₁ ↦
    hx₁ ((h₁.mem_bridgeReachSet_iff he').mpr hy₁)
  by_cases hy₂ : y₂ ∈ T.bridgeReachSet y₁ x₁
  · refine Or.inl (LE.le.ssubset_of_ne (fun z hz ↦ ?_) (fun heq ↦ ?_))
    · obtain ⟨q⟩ := SimpleGraph.mem_bridgeReachSet.mp hz
      exact SimpleGraph.mem_bridgeReachSet.mpr ((SimpleGraph.mem_bridgeReachSet.mp hy₂).trans
        (reachable_deleteEdges_of_walk_avoid (x₁ := x₁) hy₁ q
          (T.self_mem_bridgeReachSet y₂ x₂)))
    · have he'' : s(x₂, y₂) ≠ s(y₁, x₁) := by rw [Sym2.eq_swap (a := y₁)]; exact he.symm
      have hx₂ : x₂ ∈ T.bridgeReachSet y₁ x₁ := (h₂.mem_bridgeReachSet_iff he'').mpr hy₂
      exact (hT.isBridge_of_adj h₂).notMem_bridgeReachSet_swap (heq ▸ hx₂)
  · refine Or.inr (Set.disjoint_right.mpr fun z hz hz₁ ↦ hy₂ ?_)
    obtain ⟨q⟩ := SimpleGraph.mem_bridgeReachSet.mp hz
    have hr := reachable_deleteEdges_of_walk_avoid (x₁ := x₁) hy₁ q
      (T.self_mem_bridgeReachSet y₂ x₂)
    exact SimpleGraph.mem_bridgeReachSet.mpr
      ((SimpleGraph.mem_bridgeReachSet.mp hz₁).trans hr.symm)

private lemma disjoint_bridgeReachSet_of_ncard_eq_le_half {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} (hk : 2 * k ≤ Fintype.card V)
    {p₁ p₂ : Σ v : V, T.neighborSet v} (hne : p₁ ≠ p₂)
    (hc₁ : (T.bridgeReachSet p₁.2.1 p₁.1).ncard = k)
    (hc₂ : (T.bridgeReachSet p₂.2.1 p₂.1).ncard = k) :
    Disjoint (T.bridgeReachSet p₁.2.1 p₁.1) (T.bridgeReachSet p₂.2.1 p₂.1) := by
  rcases p₁ with ⟨v₁, w₁, h₁⟩
  rcases p₂ with ⟨v₂, w₂, h₂⟩
  dsimp only at hc₁ hc₂ ⊢
  by_cases hv : v₁ = v₂
  · subst hv
    exact hT.pairwise_disjoint_bridgeReachSet_neighborSet v₁
      (fun h ↦ hne (Sigma.ext rfl (heq_of_eq h)))
  · by_cases he : s(v₁, w₁) = s(v₂, w₂)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
      · exact (hv rfl).elim
      · exact (hT.isBridge_of_adj h₁).disjoint_bridgeReachSet.symm
    · by_cases hv₁ : v₁ ∉ T.bridgeReachSet w₂ v₂
      · rcases bridgeReachSet_ssubset_or_disjoint hT h₁ h₂ he hv₁ with hss | hdisj
        · have hlt := Set.ncard_lt_ncard hss (Set.toFinite _); omega
        · exact hdisj
      · push Not at hv₁
        by_cases hv₂ : v₂ ∉ T.bridgeReachSet w₁ v₁
        · rcases bridgeReachSet_ssubset_or_disjoint hT h₂ h₁ (Ne.symm he) hv₂ with hss | hdisj
          · have hlt := Set.ncard_lt_ncard hss (Set.toFinite _); omega
          · exact hdisj.symm
        · push Not at hv₂
          have he_swap : s(w₁, v₁) ≠ s(w₂, v₂) := by
            rwa [Sym2.eq_swap (a := w₁), Sym2.eq_swap (a := w₂)]
          have hw₁_in : w₁ ∈ T.bridgeReachSet w₂ v₂ :=
            (h₁.mem_bridgeReachSet_iff (by rw [Sym2.eq_swap (a := w₂)]; exact he)).mp hv₁
          have hw₁_not : w₁ ∉ T.bridgeReachSet v₂ w₂ :=
            Set.disjoint_right.mp (hT.isBridge_of_adj h₂).disjoint_bridgeReachSet hw₁_in
          have hv₂_not : v₂ ∉ T.bridgeReachSet v₁ w₁ :=
            Set.disjoint_right.mp (hT.isBridge_of_adj h₁).disjoint_bridgeReachSet hv₂
          rcases bridgeReachSet_ssubset_or_disjoint hT h₁.symm h₂.symm he_swap hw₁_not with
              hss | hdisj_compl
          · exact (hv₂_not (hss.subset (T.self_mem_bridgeReachSet v₂ w₂))).elim
          · have hunion : T.bridgeReachSet w₁ v₁ ∪ T.bridgeReachSet w₂ v₂ = Set.univ := by
              ext z
              simp only [Set.mem_union, Set.mem_univ, iff_true]
              by_contra hnot
              push Not at hnot
              have hz₁ : z ∈ T.bridgeReachSet v₁ w₁ :=
                (hT.connected.preconnected.mem_bridgeReachSet_or_swap v₁ w₁ z).resolve_right
                  hnot.1
              have hz₂ : z ∈ T.bridgeReachSet v₂ w₂ :=
                (hT.connected.preconnected.mem_bridgeReachSet_or_swap v₂ w₂ z).resolve_right
                  hnot.2
              exact Set.disjoint_left.mp hdisj_compl hz₁ hz₂
            have hcard_u := Set.ncard_union_add_ncard_inter
              (T.bridgeReachSet w₁ v₁) (T.bridgeReachSet w₂ v₂) (Set.toFinite _) (Set.toFinite _)
            rw [hunion, Set.ncard_univ, Nat.card_eq_fintype_card, hc₁, hc₂] at hcard_u
            have hinter_zero : (T.bridgeReachSet w₁ v₁ ∩ T.bridgeReachSet w₂ v₂).ncard = 0 := by
              omega
            exact Set.disjoint_iff_inter_eq_empty.mpr
              ((Set.ncard_eq_zero (Set.toFinite _)).mp hinter_zero)

private lemma exists_leaf_in_bridgeReachSet_of_two_le {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {v w : V} (hvw : T.Adj v w)
    (hk : 2 ≤ (T.bridgeReachSet w v).ncard) :
    ∃ u ∈ T.bridgeReachSet w v, u ≠ w ∧ IsLeafVertex T u := by
  classical
  cases nonempty_fintype V
  let B := T.bridgeReachSet w v
  have hB_tree : (T.induce B).IsTree := hT.isTree_induce_bridgeReachSet w v
  have hcard_B : 2 ≤ Fintype.card B := by
    rwa [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp hcard_B
  obtain ⟨u₁, u₂, hu_ne, hd₁, hd₂⟩ := hB_tree.exists_ne_and_degree_eq_one
  have hex : ∃ u : B, u.1 ≠ w ∧ (T.induce B).degree u = 1 := by
    by_cases h₁ : u₁.1 = w
    · exact ⟨u₂, fun h₂ ↦ hu_ne (Subtype.ext (h₁.trans h₂.symm)), hd₂⟩
    · exact ⟨u₁, h₁, hd₁⟩
  obtain ⟨u, huw, hdeg_u⟩ := hex
  refine ⟨u.1, u.2, huw, ?_⟩
  have hnb : T.neighborSet u.1 = Subtype.val '' (T.induce B).neighborSet u := by
    ext z
    constructor
    · intro huz
      have hne_edge : s(u.1, z) ≠ s(w, v) := by
        intro heq
        rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left u.1 z) with h_uw | h_uv
        · exact huw h_uw
        · have hvB : v ∈ B := by simpa [B, h_uv] using u.2
          exact (hT.isBridge_of_adj hvw).notMem_bridgeReachSet_swap hvB
      have hzB : z ∈ B := (huz.mem_bridgeReachSet_iff hne_edge).mp u.2
      exact ⟨⟨z, hzB⟩, huz, rfl⟩
    · rintro ⟨⟨z, _⟩, huz, rfl⟩
      exact huz
  rw [isLeafVertex_def, hnb, Set.ncard_image_of_injective _ Subtype.val_injective,
    SimpleGraph.ncard_neighborSet]
  exact hdeg_u

private lemma limbNumber_le_limbNumber_one_of_two_le_of_le_half {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} (hk₂ : 2 ≤ k) (hkn : 2 * k ≤ Fintype.card V) :
    limbNumber T (k : ℤ) ≤ limbNumber T 1 := by
  rw [limbNumber_eq_ncard_sigmaNeighborSet hT (k : ℤ), limbNumber_one_eq_ncard_leaves hT,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  let S : Set (Σ v : V, T.neighborSet v) :=
    {p | ((T.bridgeReachSet p.2.1 p.1).ncard : ℤ) = (k : ℤ)}
  have hex : ∀ p : S, ∃ u ∈ T.bridgeReachSet p.1.2.1 p.1.1, u ≠ p.1.2.1 ∧ IsLeafVertex T u := by
    rintro ⟨⟨v, w, hvw⟩, hp⟩
    dsimp only at hp ⊢
    simp only [S, Set.mem_ofPred_eq, Nat.cast_inj] at hp
    exact exists_leaf_in_bridgeReachSet_of_two_le hT hvw (by omega)
  let φ : S → {u : V // IsLeafVertex T u} := fun p ↦
    ⟨Classical.choose (hex p), (Classical.choose_spec (hex p)).2.2⟩
  refine Nat.card_le_card_of_injective φ fun p₁ p₂ hφ ↦ ?_
  by_contra hne
  have hne' : p₁.1 ≠ p₂.1 := fun h ↦ hne (Subtype.ext h)
  have hc₁ : (T.bridgeReachSet p₁.1.2.1 p₁.1.1).ncard = k := by simpa [S] using p₁.2
  have hc₂ : (T.bridgeReachSet p₂.1.2.1 p₂.1.1).ncard = k := by simpa [S] using p₂.2
  have hdisj := disjoint_bridgeReachSet_of_ncard_eq_le_half hT hkn hne' hc₁ hc₂
  have hm₁ : (φ p₁).1 ∈ T.bridgeReachSet p₁.1.2.1 p₁.1.1 :=
    (Classical.choose_spec (hex p₁)).1
  have hm₂ : (φ p₂).1 ∈ T.bridgeReachSet p₂.1.2.1 p₂.1.1 :=
    (Classical.choose_spec (hex p₂)).1
  rw [hφ] at hm₁
  exact Set.disjoint_left.mp hdisj hm₁ hm₂

/-- Leaf-domination bound: in every finite tree `T`, $\ell_k(T) \le \ell_1(T)$ for all $k \in
\mathbb{Z}$. -/
theorem limbNumber_le_limbNumber_one {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (k : ℤ) :
    limbNumber T k ≤ limbNumber T 1 := by
  cases nonempty_fintype V
  have aux : ∀ m : ℤ, 2 * m ≤ (Fintype.card V : ℤ) → limbNumber T m ≤ limbNumber T 1 := by
    intro m hm
    by_cases hm₀ : m ≤ 0
    · rw [limbNumber_eq_zero_of_le_zero T hm₀]
      exact Nat.zero_le _
    · by_cases hm₁ : m = 1
      · subst hm₁; exact le_rfl
      · have hm₂ : 2 ≤ m.toNat := by omega
        have hcast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
        rw [← hcast]
        exact limbNumber_le_limbNumber_one_of_two_le_of_le_half hT hm₂ (by omega)
  by_cases hk : 2 * k ≤ (Fintype.card V : ℤ)
  · exact aux k hk
  · rw [limbNumber_sub hT k]
    exact aux ((Fintype.card V : ℤ) - k) (by omega)

end LimbProperties

/-! ### 4. General Odd-versus-Even Limb Inequality -/

section OddEvenLimbBound

private lemma sum_ncard_bridgeReachSet_erase_neighborFinset {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableEq V] [DecidableRel T.Adj] (hT : T.IsTree)
    {v w : V} (hvw : T.Adj v w) :
    1 + ∑ z ∈ (T.neighborFinset w).erase v, (T.bridgeReachSet z w).ncard =
      (T.bridgeReachSet w v).ncard := by
  classical
  let f : V → Finset V := fun z ↦ (T.bridgeReachSet z w).toFinset
  have hdisj : Set.PairwiseDisjoint (((T.neighborFinset w).erase v : Finset V) : Set V) f := by
    intro z₁ hz₁ z₂ hz₂ hne
    rw [Function.onFun, ← Finset.disjoint_coe]
    have h₁ : T.Adj w z₁ := (SimpleGraph.mem_neighborFinset T w z₁).mp (Finset.mem_of_mem_erase hz₁)
    have h₂ : T.Adj w z₂ := (SimpleGraph.mem_neighborFinset T w z₂).mp (Finset.mem_of_mem_erase hz₂)
    have hd := hT.pairwise_disjoint_bridgeReachSet_neighborSet w
      (i := ⟨z₁, h₁⟩) (j := ⟨z₂, h₂⟩) (fun h ↦ hne (congrArg Subtype.val h))
    simpa [f] using hd
  have hnot_mem : w ∉ ((T.neighborFinset w).erase v).biUnion f := by
    intro hmem
    simp only [Finset.mem_biUnion, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
      Set.mem_toFinset, f] at hmem
    obtain ⟨z, ⟨_, hwz⟩, hw_in⟩ := hmem
    exact (hT.isBridge_of_adj hwz).notMem_bridgeReachSet_swap hw_in
  have hbi : insert w (((T.neighborFinset w).erase v).biUnion f) =
      (T.bridgeReachSet w v).toFinset := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset, Set.mem_toFinset, f]
    have h := (Set.ext_iff.mp (hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hvw.symm)
      u).symm
    simpa [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_sdiff, SimpleGraph.mem_neighborSet,
      Set.mem_singleton_iff, and_comm] using h
  have hcard := congrArg Finset.card hbi
  rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_biUnion hdisj,
    ← Set.ncard_eq_toFinset_card'] at hcard
  rw [← hcard, add_comm 1]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp [f, Set.ncard_eq_toFinset_card']

private lemma exists_odd_sublimb_of_even_ncard {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {v w : V} (hvw : T.Adj v w) {i : ℕ} (hi : 1 ≤ i)
    (hcard : (T.bridgeReachSet w v).ncard = 2 * i) :
    ∃ z : T.neighborSet w, z.1 ≠ v ∧ Odd (T.bridgeReachSet z.1 w).ncard ∧
      (T.bridgeReachSet z.1 w).ncard ≤ 2 * i - 1 := by
  classical
  cases nonempty_fintype V
  have hsum := sum_ncard_bridgeReachSet_erase_neighborFinset hT hvw
  have hsum_eq : ∑ z ∈ (T.neighborFinset w).erase v, (T.bridgeReachSet z w).ncard = 2 * i - 1 := by
    omega
  have hodd_sum : Odd (∑ z ∈ (T.neighborFinset w).erase v, (T.bridgeReachSet z w).ncard) := by
    rw [hsum_eq]
    exact ⟨i - 1, by omega⟩
  have hex : ∃ z ∈ (T.neighborFinset w).erase v, Odd (T.bridgeReachSet z w).ncard := by
    by_contra hnone
    push Not at hnone
    have heven : Even (∑ z ∈ (T.neighborFinset w).erase v, (T.bridgeReachSet z w).ncard) :=
      Finset.even_sum _ fun z hz ↦ hnone z hz
    exact (Nat.not_even_iff_odd.mpr hodd_sum) heven
  obtain ⟨z, hz, hodd_z⟩ := hex
  have hzv : z ≠ v := (Finset.mem_erase.mp hz).1
  have hwz : T.Adj w z := (SimpleGraph.mem_neighborFinset T w z).mp (Finset.mem_of_mem_erase hz)
  have hle : (T.bridgeReachSet z w).ncard ≤ 2 * i - 1 := by
    rw [← hsum_eq]
    exact Finset.single_le_sum (f := fun z ↦ (T.bridgeReachSet z w).ncard)
      (fun _ _ ↦ Nat.zero_le _) hz
  exact ⟨⟨z, hwz⟩, hzv, hodd_z, hle⟩

/-- General odd-versus-even limb inequality: for every finite tree `T` of order $|V| \ge 4k$,
$\sum_{i=1}^k \ell_{2i}(T) \le \sum_{i=1}^k \ell_{2i - 1}(T)$. -/
theorem sum_even_limbNumber_le_sum_odd {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hn : 4 * k ≤ Fintype.card V) :
    (∑ i ∈ Finset.Icc 1 k, limbNumber T (2 * (i : ℤ))) ≤
      ∑ i ∈ Finset.Icc 1 k, limbNumber T (2 * (i : ℤ) - 1) := by
  classical
  cases k with
  | zero => simp
  | succ k' =>
    set k := k' + 1
    let D := Σ v : V, T.neighborSet v
    let fib : ℕ → Finset D := fun m ↦
      Finset.univ.filter fun d : D ↦ (T.bridgeReachSet d.2.1 d.1).ncard = m
    have hcard_fib : ∀ m : ℕ, (fib m).card = limbNumber T (m : ℤ) := by
      intro m
      rw [limbNumber_eq_ncard_sigmaNeighborSet hT (m : ℤ), ← Set.ncard_coe_finset]
      congr 1
      ext d
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, fib]
      exact Nat.cast_inj.symm
    let E : Finset D := (Finset.Icc 1 k).biUnion fun i ↦ fib (2 * i)
    let O : Finset D := (Finset.Icc 1 k).biUnion fun i ↦ fib (2 * i - 1)
    have hdisj_E : (Finset.Icc 1 k : Set ℕ).PairwiseDisjoint (fun i ↦ fib (2 * i)) := by
      intro i _ j _ hne
      refine Finset.disjoint_left.mpr fun d h₁ h₂ ↦ hne ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fib] at h₁ h₂
      omega
    have hdisj_O : (Finset.Icc 1 k : Set ℕ).PairwiseDisjoint (fun i ↦ fib (2 * i - 1)) := by
      intro i hi j hj hne
      refine Finset.disjoint_left.mpr fun d h₁ h₂ ↦ hne ?_
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fib] at h₁ h₂
      omega
    have hE_card : E.card = ∑ i ∈ Finset.Icc 1 k, limbNumber T (2 * (i : ℤ)) := by
      rw [Finset.card_biUnion hdisj_E]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcard_fib]
      push_cast; rfl
    have hO_card : O.card = ∑ i ∈ Finset.Icc 1 k, limbNumber T (2 * (i : ℤ) - 1) := by
      rw [Finset.card_biUnion hdisj_O]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [hcard_fib]
      congr 1; omega
    rw [← hE_card, ← hO_card]
    have hex_phi : ∀ d : E, ∃ z : T.neighborSet d.1.2.1,
        (⟨d.1.2.1, z⟩ : D) ∈ O := by
      rintro ⟨⟨v, w, hvw⟩, hdE⟩
      simp only [E, Finset.mem_biUnion, Finset.mem_Icc, fib, Finset.mem_filter,
        Finset.mem_univ, true_and] at hdE
      obtain ⟨i, ⟨hi₁, hik⟩, hcard⟩ := hdE
      obtain ⟨z, -, ⟨m, hm⟩, hle⟩ := exists_odd_sublimb_of_even_ncard hT hvw hi₁ hcard
      refine ⟨z, ?_⟩
      simp only [O, Finset.mem_biUnion, Finset.mem_Icc, fib, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨m + 1, ⟨by omega, by omega⟩, by omega⟩
    let φ : E → O := fun d ↦ ⟨⟨d.1.2.1, Classical.choose (hex_phi d)⟩,
      Classical.choose_spec (hex_phi d)⟩
    have hinj : Function.Injective φ := by
      intro d₁ d₂ hφ
      by_contra hne
      rcases d₁ with ⟨⟨v₁, w₁, h₁⟩, hd₁⟩
      rcases d₂ with ⟨⟨v₂, w₂, h₂⟩, hd₂⟩
      have hw_eq : w₁ = w₂ := congrArg Sigma.fst (congrArg Subtype.val hφ)
      subst hw_eq
      have hv_ne : v₁ ≠ v₂ := fun hv ↦ by subst hv; exact hne rfl
      simp only [E, Finset.mem_biUnion, Finset.mem_Icc, fib, Finset.mem_filter,
        Finset.mem_univ, true_and] at hd₁ hd₂
      obtain ⟨i₁, ⟨-, hi₁k⟩, hc₁⟩ := hd₁
      obtain ⟨i₂, ⟨-, hi₂k⟩, hc₂⟩ := hd₂
      have hdisj_v : Disjoint (T.bridgeReachSet v₁ w₁) (T.bridgeReachSet v₂ w₁) :=
        hT.pairwise_disjoint_bridgeReachSet_neighborSet w₁
          (i := ⟨v₁, h₁.symm⟩) (j := ⟨v₂, h₂.symm⟩) (fun h ↦ hv_ne (congrArg Subtype.val h))
      have hsub_compl : T.bridgeReachSet v₁ w₁ ∪ T.bridgeReachSet v₂ w₁ ⊆ ({w₁}ᶜ : Set V) := by
        rintro u (hu | hu) hw
        · exact (hT.isBridge_of_adj h₁.symm).notMem_bridgeReachSet_swap (hw ▸ hu)
        · exact (hT.isBridge_of_adj h₂.symm).notMem_bridgeReachSet_swap (hw ▸ hu)
      have hle_compl : (T.bridgeReachSet v₁ w₁).ncard + (T.bridgeReachSet v₂ w₁).ncard ≤
          Fintype.card V - 1 := by
        rw [← ncard_compl_singleton w₁,
          ← Set.ncard_union_eq hdisj_v (Set.toFinite _) (Set.toFinite _)]
        exact Set.ncard_le_ncard hsub_compl (Set.toFinite _)
      have hs₁ := hT.ncard_bridgeReachSet_add_swap h₁
      have hs₂ := hT.ncard_bridgeReachSet_add_swap h₂
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w₁⟩
      omega
    simpa using Fintype.card_le_of_injective φ hinj

/-- Specialization of `sum_even_limbNumber_le_sum_odd` at $k = 2$: every finite tree `T` of order
$|V| \ge 8$ satisfies $\ell_2(T) + \ell_4(T) \le \ell_1(T) + \ell_3(T)$. -/
theorem limbNumber_two_add_four_le_one_add_three_of_eight_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 8 ≤ Fintype.card V) :
    limbNumber T 2 + limbNumber T 4 ≤ limbNumber T 1 + limbNumber T 3 := by
  have h := sum_even_limbNumber_le_sum_odd hT (k := 2) (by omega)
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hIcc, Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at h
  norm_num at h
  exact h

end OddEvenLimbBound

end Papers.arxiv_2008_11543
