module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Aires, "Saturation Numbers for Minors",
   arXiv:2012.03155v1, https://arxiv.org/abs/2012.03155v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03155.Basic

import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapChord
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSurgery
import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Maximal 3-Connected Planar Graphs and Stellar Face Subdivision

This module establishes the planar-map ingredients used in the $K_{3,3}$-minor saturation theorem,
completely under standard Lean axioms (zero megatheorems):

1. **Edge count of edge-maximal 3-connected planar graphs**
   (`ncard_edgeSet_eq_three_mul_sub_six_of_maximal_isWagnerPlanar`): every finite `3`-connected
   edge-maximal Wagner-planar graph satisfies $|E| + 6 = 3 |V|$.
2. **Attaching a $K_3$ along an edge** (`attachK3`) and **stellar face subdivision**
   (`exists_vertex_attachK3_sup_edge_isWagnerPlanar`): for every edge `xy` of a finite
   `3`-connected Wagner-planar graph `G`, attaching a vertex adjacent to `x`, `y`, and a third
   vertex `w` on an incident face yields a Wagner-planar graph.
-/

namespace Papers.arxiv_2012_03155

open SimpleGraph

public section

variable {V : Type*}

private def planarMapToRotation {G : SimpleGraph V} (M : PlanarMap G) : PlanarRotation G where
  rot := M.rot
  fst_rot := M.rot_fst
  sameCycle_of_fst_eq := M.sameCycle_of_fst_eq
  euler_eq_two := by
    have hsymm : G.dartSymmPerm = dartRev G := Equiv.ext fun _ ↦ rfl
    simpa [hsymm] using M.euler_eq_two

private lemma isWagnerPlanar_of_planarMap [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (hconn : G.Connected) (hne : Nonempty G.Dart) :
    G.IsWagnerPlanar :=
  (planarMapToRotation M).isWagnerPlanar hconn hne

private lemma isVertexConnected_two_of_three [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) : G.IsVertexConnected 2 := by
  let _ := Fintype.ofFinite V
  obtain ⟨hcard, hpair⟩ := (isVertexConnected_three_iff_pair G).mp h3
  refine (isVertexConnected_two_iff_card G).mpr ⟨by omega, fun v ↦ ?_⟩
  have hpair_eq : ({v, v} : Set V)ᶜ = ({v} : Set V)ᶜ := by simp
  rw [← hpair_eq]
  exact hpair v v

private lemma connected_of_isVertexConnected_two [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) : G.Connected := by
  let _ := Fintype.ofFinite V
  have hcard : 3 ≤ Fintype.card V := (isVertexConnected_two_iff_card G).mp h2 |>.1
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hpre : (G.induce (∅ : Set V)ᶜ).Preconnected :=
    (isVertexConnected_iff.mp h2).2 (by simp)
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := hpre ⟨u, by simp⟩ ⟨v, by simp⟩
  exact ⟨p.map (Embedding.induce _).toHom⟩

private lemma addEdgeGraph_eq_sup_edge (G : SimpleGraph V) (u w : V) :
    addEdgeGraph G u w = G ⊔ SimpleGraph.edge u w := by
  ext a b
  rw [addEdgeGraph_adj, sup_adj, SimpleGraph.edge_adj]
  tauto

private lemma card_dart_eq_twice_ncard_edgeSet [Finite V] (G : SimpleGraph V)
    [Fintype G.Dart] :
    Fintype.card G.Dart = 2 * G.edgeSet.ncard := by
  classical
  let _ := Fintype.ofFinite V
  have h1 : Fintype.card G.Dart = ∑ v : V, G.degree v := by
    have hdeg : ∀ v : V, G.degree v = Fintype.card {w : V // w ∈ G.neighborFinset v} := fun v ↦ by
      rw [SimpleGraph.degree, Fintype.card_coe]
    simp_rw [hdeg, ← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun d ↦ ⟨d.fst, ⟨d.snd, (mem_neighborFinset G d.fst d.snd).mpr d.adj⟩⟩
        invFun := fun p ↦ ⟨(p.1, p.2.1), (mem_neighborFinset G p.1 p.2.1).mp p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [h1, SimpleGraph.sum_degrees_eq_twice_card_edges, ← SimpleGraph.coe_edgeFinset,
    Set.ncard_coe_finset]

/-- Every finite `3`-vertex-connected edge-maximal Wagner-planar graph satisfies
`|E(G)| + 6 = 3 * |V|`. -/
theorem ncard_edgeSet_eq_three_mul_sub_six_of_maximal_isWagnerPlanar [Fintype V]
    {G : SimpleGraph V} (h3 : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar)
    (hmax : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ¬ (G ⊔ SimpleGraph.edge u v).IsWagnerPlanar) :
    G.edgeSet.ncard + 6 = 3 * Fintype.card V := by
  classical
  have h2 : G.IsVertexConnected 2 := isVertexConnected_two_of_three h3
  have hconn : G.Connected := connected_of_isVertexConnected_two h2
  obtain ⟨M⟩ := hplan.exists_planarMap_of_isVertexConnected_three h3
  have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
    obtain ⟨w, _, hvw⟩ := h2.exists_adj_compl_of_two v v
    exact ⟨w, hvw⟩
  -- Every face of `M` has period `3`.
  have hface3 : ∀ d : G.Dart, (M.facePerm ^ 3) d = d := by
    intro d₀
    by_contra hne3
    obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 d₀
    have hm4 : 4 ≤ m := by
      by_contra hlt
      have hm_eq : m = 3 := by omega
      exact hne3 (hm_eq ▸ hper)
    let d₁ := M.facePerm d₀
    let d₂ := (M.facePerm ^ 2) d₀
    let d₃ := (M.facePerm ^ 3) d₀
    have hne02 : d₀.fst ≠ d₂.fst := fun heq ↦ by
      have hEq : (⟨0, by omega⟩ : Fin m) = ⟨2, by omega⟩ :=
        hc_inj (by simpa [d₂] using heq)
      have : (0 : ℕ) = 2 := congrArg Fin.val hEq
      omega
    have hne13 : d₁.fst ≠ d₃.fst := fun heq ↦ by
      have hEq : (⟨1, by omega⟩ : Fin m) = ⟨3, by omega⟩ :=
        hc_inj (by simpa [d₁, d₃] using heq)
      have : (1 : ℕ) = 3 := congrArg Fin.val hEq
      omega
    have hpair : ∃ a b : G.Dart, M.SameFace a b ∧ a.fst ≠ b.fst ∧ ¬ G.Adj a.fst b.fst := by
      by_cases h02 : G.Adj d₀.fst d₂.fst
      · have hn13 : ¬ G.Adj d₁.fst d₃.fst := M.not_adj_of_face_quad h2 hne3 h02
        refine ⟨d₁, d₃, ⟨2, ?_⟩, hne13, hn13⟩
        dsimp only [d₁, d₃]
        rw [zpow_ofNat, ← Equiv.Perm.mul_apply, ← pow_succ]
      · exact ⟨d₀, d₂, ⟨2, rfl⟩, hne02, h02⟩
    obtain ⟨a, b, hface, hne, hnadj⟩ := hpair
    let G₁ := addEdgeGraph G a.fst b.fst
    let M₁ := M.addChord hface hne hnadj
    have hconn₁ : G₁.Connected := hconn.mono (le_addEdgeGraph G a.fst b.fst)
    have hne₁ : Nonempty G₁.Dart := ⟨⟨(a.fst, b.fst), addEdgeGraph_adj_of_ne G hne⟩⟩
    have hplan₁ : G₁.IsWagnerPlanar := isWagnerPlanar_of_planarMap M₁ hconn₁ hne₁
    dsimp only [G₁] at hplan₁
    rw [addEdgeGraph_eq_sup_edge] at hplan₁
    exact hmax hne hnadj hplan₁
  let P := planarMapToRotation M
  have heuler := P.euler_formula hnoiso
  have hface_eq : TauCeti.orbitCount P.facePerm = TauCeti.orbitCount M.facePerm := by
    have hsymm : G.dartSymmPerm = dartRev G := Equiv.ext fun _ ↦ rfl
    have hfp : P.facePerm = dartRev G * M.rot := Equiv.ext fun d ↦ by
      rw [PlanarRotation.facePerm_apply, Equiv.Perm.mul_apply, dartRev_apply]; rfl
    rw [hfp, PlanarMap.facePerm_def, hsymm]
    exact TauCeti.orbitCount_mul_comm (dartRev G) M.rot
  -- Count darts via orbits of `M.facePerm`, each of size `3`.
  have hdart_count : 3 * TauCeti.orbitCount M.facePerm = 2 * G.edgeSet.ncard := by
    let _ := M.finite_dart
    let _ := Fintype.ofFinite G.Dart
    rw [← card_dart_eq_twice_ncard_edgeSet G]
    let q : G.Dart → Quotient (Equiv.Perm.SameCycle.setoid M.facePerm) := Quotient.mk _
    have hsum : ∑ c : Quotient (Equiv.Perm.SameCycle.setoid M.facePerm),
        (Finset.univ.filter fun d : G.Dart ↦ q d = c).card = Fintype.card G.Dart := by
      rw [← Finset.card_biUnion]
      · congr 1; ext d; simp [q]
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_filter]
        intro d _ h1 h2; exact hne (h1.symm.trans h2)
    have hfiber : ∀ c : Quotient (Equiv.Perm.SameCycle.setoid M.facePerm),
        (Finset.univ.filter fun d : G.Dart ↦ q d = c).card = 3 := by
      intro c
      induction c using Quotient.ind with
      | _ d₀ =>
        obtain ⟨m, hm3, _, hdist, _, _, hsame⟩ := M.exists_faceCycle_enum h2 d₀
        have hm_eq : m = 3 := by
          have hm_le : m ≤ 3 := by
            by_contra hlt
            have hpow : (M.facePerm ^ 3) d₀ = (M.facePerm ^ 0) d₀ := by
              rw [pow_zero, Equiv.Perm.coe_one, id_eq]; exact hface3 d₀
            have := hdist 3 0 (by omega) (by omega) hpow
            omega
          omega
        subst hm_eq
        have hbij : (Finset.univ : Finset (Fin 3)).card =
            (Finset.univ.filter fun d : G.Dart ↦ q d = Quotient.mk _ d₀).card := by
          refine Finset.card_bij (fun i _ ↦ (M.facePerm ^ i.1) d₀) ?_ ?_ ?_
          · intro i _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, q]
            apply Quotient.sound
            exact ((hsame _).mpr ⟨i, rfl⟩).symm
          · intro i _ j _ hij
            exact Fin.ext (hdist i.1 j.1 i.2 j.2 hij)
          · intro d hd
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, q] at hd
            have hsc : M.SameFace d₀ d := (Quotient.exact hd).symm
            obtain ⟨i, hi⟩ := (hsame d).mp hsc
            exact ⟨i, Finset.mem_univ i, hi⟩
        rw [← hbij, Finset.card_univ, Fintype.card_fin]
    have htot : ∑ _c : Quotient (Equiv.Perm.SameCycle.setoid M.facePerm), 3 =
        Fintype.card G.Dart := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun c _ ↦ (hfiber c).symm
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at htot
    have horb : TauCeti.orbitCount M.facePerm =
        Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid M.facePerm)) := by
      rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    rw [horb, mul_comm]
    exact htot
  omega

/-! ### Attaching a $K_3$ Along an Edge and Stellar Face Subdivision -/

/-- Graph on `Option V` obtained from `G` by attaching a new vertex `none` adjacent exclusively
to `some x` and `some y`. -/
def attachK3 (G : SimpleGraph V) (x y : V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | some u, some v => G.Adj u v
    | none, some v => v = x ∨ v = y
    | some u, none => u = x ∨ u = y
    | none, none => False
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | u) h
    · exact h
    · exact G.loopless.irrefl u h⟩

/-- Definitional expansion of `attachK3`. -/
theorem attachK3_def (G : SimpleGraph V) (x y : V) :
    attachK3 G x y = SimpleGraph.mk
      (fun a b : Option V ↦ match a, b with
        | some u, some v => G.Adj u v
        | none, some v => v = x ∨ v = y
        | some u, none => u = x ∨ u = y
        | none, none => False)
      ⟨by rintro (_ | u) (_ | v) h <;> first | exact h | exact h.symm⟩
      ⟨by rintro (_ | u) h <;> first | exact h | exact G.loopless.irrefl u h⟩ := by rfl

/-- Adjacency between old vertices in `attachK3 G x y`. -/
@[simp] theorem attachK3_adj_some_some {G : SimpleGraph V} {x y u v : V} :
    (attachK3 G x y).Adj (some u) (some v) ↔ G.Adj u v := by rfl

/-- Adjacency from the attached vertex `none` in `attachK3 G x y`. -/
@[simp] theorem attachK3_adj_none_some {G : SimpleGraph V} {x y v : V} :
    (attachK3 G x y).Adj none (some v) ↔ v = x ∨ v = y := by rfl

/-- Adjacency to the attached vertex `none` in `attachK3 G x y`. -/
@[simp] theorem attachK3_adj_some_none {G : SimpleGraph V} {x y u : V} :
    (attachK3 G x y).Adj (some u) none ↔ u = x ∨ u = y := by rfl

/-- The attached vertex `none` is never adjacent to itself in `attachK3 G x y`. -/
theorem attachK3_adj_none_none {G : SimpleGraph V} {x y : V} :
    ¬ (attachK3 G x y).Adj none none := by
  intro h; exact h

/-- **Stellar face subdivision**: for every edge `xy` of a finite `3`-vertex-connected
Wagner-planar graph `G`, there exists a third vertex `w ∉ {x, y}` such that attaching `none`
adjacent to `{some x, some y, some w}` yields a Wagner-planar graph. -/
theorem exists_vertex_attachK3_sup_edge_isWagnerPlanar [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar) {x y : V} (hxy : G.Adj x y) :
    ∃ w : V, w ≠ x ∧ w ≠ y ∧
      ((attachK3 G x y) ⊔ SimpleGraph.edge none (some w)).IsWagnerPlanar := by
  classical
  let _ := Fintype.ofFinite V
  have h2 : G.IsVertexConnected 2 := isVertexConnected_two_of_three h3
  have hconn : G.Connected := connected_of_isVertexConnected_two h2
  obtain ⟨M⟩ := hplan.exists_planarMap_of_isVertexConnected_three h3
  let d₁ : G.Dart := ⟨(x, y), hxy⟩
  obtain ⟨m, hm3, _, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 d₁
  let d₂ : G.Dart := M.facePerm d₁
  let d₃ : G.Dart := (M.facePerm ^ 2) d₁
  have hd₂_fst : d₂.fst = y := M.facePerm_fst d₁
  let w : V := d₃.fst
  have hwx : w ≠ x := fun heq ↦ by
    have hEq : (⟨2, by omega⟩ : Fin m) = ⟨0, by omega⟩ :=
      hc_inj (by simpa [w, d₃, d₁] using heq)
    have : (2 : ℕ) = 0 := congrArg Fin.val hEq
    omega
  have hwy : w ≠ y := fun heq ↦ by
    have hEq : (⟨2, by omega⟩ : Fin m) = ⟨1, by omega⟩ :=
      hc_inj (by
        change ((M.facePerm ^ 2) d₁).fst = ((M.facePerm ^ 1) d₁).fst
        rw [pow_one]
        exact heq.trans hd₂_fst.symm)
    have : (2 : ℕ) = 1 := congrArg Fin.val hEq
    omega
  refine ⟨w, hwx, hwy, ?_⟩
  -- Step 1: Attach leaf `none` to `some x` inside the face of `d₁`.
  let G₁ := addLeafGraph G x
  let M₁ : PlanarMap G₁ := M.addLeaf d₁
  let e₁ := dartEquivAddLeaf G x
  let t₁ : G₁.Dart := e₁ (Sum.inr true)
  let d₂' : G₁.Dart := e₁ (Sum.inl d₂)
  let d₃' : G₁.Dart := e₁ (Sum.inl d₃)
  have ht₁_fst : t₁.fst = none := by
    dsimp only [t₁, e₁]; rw [dartEquivAddLeaf_true]
  have hd₂'_fst : d₂'.fst = some y := by
    dsimp only [d₂', e₁]; rw [dartEquivAddLeaf_inl]; exact congrArg some hd₂_fst
  have hd₃'_fst : d₃'.fst = some w := by
    dsimp only [d₃', e₁]; rw [dartEquivAddLeaf_inl]
  have hface₁₂ : M₁.SameFace t₁ d₂' :=
    M.addLeaf_sameFace_of_sameFace d₁ d₂ ⟨1, by simp [d₂]⟩
  have hne₁₂ : t₁.fst ≠ d₂'.fst := by rw [ht₁_fst, hd₂'_fst]; simp
  have hnadj₁₂ : ¬ G₁.Adj t₁.fst d₂'.fst := by
    rw [ht₁_fst, hd₂'_fst]
    intro h
    have hyx : y = x := h
    exact hxy.ne hyx.symm
  -- Step 2: Add chord `(none, some y)` between `t₁` and `d₂'`.
  let G₂ := addEdgeGraph G₁ t₁.fst d₂'.fst
  let M₂ : PlanarMap G₂ := M₁.addChord hface₁₂ hne₁₂ hnadj₁₂
  let e₂ := dartEquivAddEdge G₁ hne₁₂ hnadj₁₂
  let f₂ : G₂.Dart := e₂ (Sum.inr false)
  let d₃'' : G₂.Dart := e₂ (Sum.inl d₃')
  have hf₂_fst : f₂.fst = none := by
    dsimp only [f₂, e₂]; rw [dartEquivAddEdge_false]; exact ht₁_fst
  have hd₃''_fst : d₃''.fst = some w := by
    dsimp only [d₃'', e₂]; rw [dartEquivAddEdge_inl]; exact hd₃'_fst
  have hM₂_step1 : M₂.facePerm f₂ = e₂ (Sum.inl d₂') :=
    M₁.addChord_facePerm_false hface₁₂ hne₁₂ hnadj₁₂
  have hM₁_d₂' : M₁.facePerm d₂' = d₃' := by
    have hfd2 : M.facePerm d₂ = d₃ := by
      dsimp only [d₃, d₂]; rw [sq, Equiv.Perm.mul_apply]
    have hd₃_ne_d₁ : M.facePerm d₂ ≠ d₁ := by
      intro heq
      have hfst : (M.facePerm d₂).fst = d₁.fst := congrArg (fun d ↦ d.fst) heq
      rw [hfd2] at hfst
      exact hwx hfst
    have h := M.addLeaf_facePerm_inl_of_ne hd₃_ne_d₁
    simpa only [M₁, d₂', d₃', e₁, hfd2] using h
  have hM₂_step2 : M₂.facePerm (e₂ (Sum.inl d₂')) = d₃'' := by
    have hpow := M₁.addChord_pow_facePerm_false_arc hface₁₂ hne₁₂ hnadj₁₂ (m := 1)
      (fun i hi1 hi2 ↦ by
        have hi : i = 1 := by omega
        subst hi
        rw [pow_one, hM₁_d₂']
        refine ⟨?_, ?_⟩
        · intro heq
          have := congrArg (fun d ↦ d.fst) heq
          rw [hd₃'_fst, ht₁_fst] at this; cases this
        · intro heq
          have := congrArg (fun d ↦ d.fst) heq
          rw [hd₃'_fst, hd₂'_fst] at this
          exact hwy (Option.some.inj this))
      1 le_rfl
    have h2' : (M₂.facePerm ^ 2) f₂ = M₂.facePerm (M₂.facePerm f₂) := by
      rw [sq, Equiv.Perm.mul_apply]
    rw [h2', hM₂_step1] at hpow
    simpa only [pow_one, hM₁_d₂', d₃'', e₂] using hpow
  have hface₂₃ : M₂.SameFace f₂ d₃'' :=
    ⟨2, by rw [zpow_ofNat, sq, Equiv.Perm.mul_apply, hM₂_step1, hM₂_step2]⟩
  have hne₂₃ : f₂.fst ≠ d₃''.fst := by rw [hf₂_fst, hd₃''_fst]; simp
  have hnadj₂₃ : ¬ G₂.Adj f₂.fst d₃''.fst := by
    rw [hf₂_fst, hd₃''_fst, addEdgeGraph_adj, ht₁_fst, hd₂'_fst]
    rintro (h1 | ⟨_, ⟨_, h2⟩ | ⟨h2, _⟩⟩)
    · exact hwx h1
    · exact hwy (Option.some.inj h2)
    · cases h2
  -- Step 3: Add chord `(none, some w)` between `f₂` and `d₃''`.
  let G₃ := addEdgeGraph G₂ f₂.fst d₃''.fst
  let M₃ : PlanarMap G₃ := M₂.addChord hface₂₃ hne₂₃ hnadj₂₃
  have hG₃_eq : G₃ = (attachK3 G x y) ⊔ SimpleGraph.edge none (some w) := by
    ext a b
    dsimp only [G₃, G₂, G₁]
    rw [addEdgeGraph_adj, addEdgeGraph_adj, hf₂_fst, hd₃''_fst, ht₁_fst, hd₂'_fst,
      sup_adj, SimpleGraph.edge_adj]
    cases a <;> cases b
    · simp only [attachK3_adj_none_none, false_or, ne_eq, not_true_eq_false, false_and, or_false]
      exact iff_of_false ((addLeafGraph G x).loopless.irrefl none) (by simp)
    · rename_i v
      change ((v = x ∨ none ≠ some v ∧ (none = none ∧ some v = some y ∨
        none = some y ∧ some v = none)) ∨ none ≠ some v ∧
        (none = none ∧ some v = some w ∨ none = some w ∧ some v = none)) ↔ _
      simp [attachK3_adj_none_some]
    · rename_i u
      change ((u = x ∨ some u ≠ none ∧ (some u = none ∧ none = some y ∨
        some u = some y ∧ none = none)) ∨ some u ≠ none ∧
        (some u = none ∧ none = some w ∨ some u = some w ∧ none = none)) ↔ _
      simp [attachK3_adj_some_none]
    · rename_i u v
      change ((G.Adj u v ∨ some u ≠ some v ∧ (some u = none ∧ some v = some y ∨
        some u = some y ∧ some v = none)) ∨ some u ≠ some v ∧
        (some u = none ∧ some v = some w ∨ some u = some w ∧ some v = none)) ↔ _
      simp [attachK3_adj_some_some]
  have hconn₃ : G₃.Connected := by
    rw [hG₃_eq]
    have hneO : Nonempty (Option V) := ⟨none⟩
    have hlift : ∀ {u v : V}, G.Reachable u v →
        ((attachK3 G x y) ⊔ SimpleGraph.edge none (some w)).Reachable (some u) (some v) := by
      intro u v hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => exact .refl _
      | @cons u₁ u₂ _ h12 _ ih =>
        have hstep : ((attachK3 G x y) ⊔ SimpleGraph.edge none (some w)).Adj
            (some u₁) (some u₂) := Or.inl h12
        exact hstep.reachable.trans ih
    have hto_x : ∀ a : Option V,
        ((attachK3 G x y) ⊔ SimpleGraph.edge none (some w)).Reachable a (some x) := by
      rintro (_ | v)
      · have hnx : ((attachK3 G x y) ⊔ SimpleGraph.edge none (some w)).Adj none (some x) :=
          Or.inl (Or.inl rfl)
        exact hnx.reachable
      · exact hlift (hconn v x)
    exact ⟨fun a b ↦ (hto_x a).trans (hto_x b).symm⟩
  have hne₃ : Nonempty G₃.Dart := ⟨⟨(f₂.fst, d₃''.fst), addEdgeGraph_adj_of_ne G₂ hne₂₃⟩⟩
  rw [← hG₃_eq]
  exact isWagnerPlanar_of_planarMap M₃ hconn₃ hne₃

end

end Papers.arxiv_2012_03155
