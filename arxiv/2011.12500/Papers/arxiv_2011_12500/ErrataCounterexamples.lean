module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Sheng, "Solving the r-pseudoforest
   Deletion Problem in Time Independent of r", arXiv:2011.12500 (v1),
   https://arxiv.org/abs/2011.12500. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12500.Algorithm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2011.12500v1`

This module constructs concrete reduced multigraph instances and proves formal refutations of the
statement discrepancies identified in Bin Sheng's preprint *Solving the $r$-pseudoforest Deletion
Problem in Time Independent of $r$* (`arXiv:2011.12500v1`):

1. **Lemma 3, Statement 2 (line 305)**: the preprint states
   `2m ≥ 3n + (2r + 1)t₁ + (2(r + 2)/3 + 1)t'₁ + (r + 2)t₂ + (2(r + 2)/3 + 1)t'₂`.
   Each of the four component-class coefficients exceeds the true excess over `3n` on genuine
   reduced instances:
   * `errata_lemma3_part2_t1`: `starRLoopGraph 1 3` (`r = 1, k = 1, n = 4, m = 6, t₁ = 3`) has
     `2m = 12 < 21 = 3n + 3t₁`.
   * `errata_lemma3_part2_t1_prime`: `finMultigraph heavyOneEnds`
     (`r = 4, k = 1, n = 4, m = 9, t'₁ = 3`) has `2m = 18 < 27 = 3n + 5t'₁`.
   * `errata_lemma3_part2_t2`: `finMultigraph rPlusOneEnds`
     (`r = 1, k = 1, n = 5, m = 8, t₂ = 2`) has `2m = 16 < 21 = 3n + 3t₂`.
   * `errata_lemma3_part2_t2_prime`: `finMultigraph heavyTwoEnds`
     (`r = 4, k = 1, n = 5, m = 12, t'₂ = 2`) has `2m = 24 < 25 = 3n + 5t'₂`.
2. **Lemma 4 (line 375) and Equation `(4)` (line 391)**:
   `errata_lemma5_and_ineq3` shows that on the reduced instance `(starRLoopGraph 26 51, 26, 1)`
   (`n = 52 > 51k`), `X = {none}` is a valid `26`-pseudoforest deletion set of size `1`, yet
   `X ∩ S = ∅` and `∑ v ∈ V(G) \ S, (d(v) - 260) < ∑ v ∈ X, (d(v) - 260)` for every
   top-`10` degree subset `S`.
3. **Algorithm 1 Step 4 (lines 440–442) and Theorem 1 (lines 445–447)**:
   `errata_algorithm1_step4` shows that on the reduced yes-instance `(starRLoopGraph 26 51, 26, 1)`
   (`n = 52 > 51k`), every top-`10` degree vertex `u ∈ S` fails `(G - u, 26, 0)`, refuting
   Algorithm 1 Step 4 and invalidating the preprint's proof of Theorem 1.

## Main declarations

* `Papers.«arxiv-2011.12500».starRLoopGraph`: parametric star of `N` vertices each carrying `r`
  self-loops around a central vertex `none`.
* `Papers.«arxiv-2011.12500».finMultigraph`: explicit finite multigraph on `Fin n` determined by
  an edge-endpoint table `Fin m → Fin n × Fin n`.
* `Papers.«arxiv-2011.12500».errata_lemma3_part2_t1`,
  `Papers.«arxiv-2011.12500».errata_lemma3_part2_t1_prime`,
  `Papers.«arxiv-2011.12500».errata_lemma3_part2_t2`,
  `Papers.«arxiv-2011.12500».errata_lemma3_part2_t2_prime`: refutations of all four excess terms
  in Lemma 3, Statement 2.
* `Papers.«arxiv-2011.12500».errata_lemma5_and_ineq3`: joint refutation of Lemma 4 and Equation
  `(4)` for `r = 26, k = 1`.
* `Papers.«arxiv-2011.12500».errata_algorithm1_step4`: refutation of Algorithm 1 Step 4
  (invalidating the preprint's proof of Theorem 1) for `r = 26, k = 1`.

## Source correspondence

Source file: `r-pseudoforest_deletion.tex` (`arXiv:2011.12500v1`):

* Section 3, Lemma 3 Statement 2 (line 305): `errata_lemma3_part2_t1`,
  `errata_lemma3_part2_t1_prime`, `errata_lemma3_part2_t2`, `errata_lemma3_part2_t2_prime`.
* Section 3, Lemma 4 (line 375) and Equation `(4)` (line 391):
  `errata_lemma5_and_ineq3`.
* Section 3, Algorithm 1 Step 4 (lines 440–442) and Theorem 1 (lines 445–447):
  `errata_algorithm1_step4`.
-/

@[expose] public section

open Set
open scoped Graph

namespace Papers.arxiv_2011_12500

section StarRLoopFamily

/-- Parametric multigraph on `Option (Fin N)` consisting of a center vertex `none` joined by one
non-loop edge `Sum.inl i` to each satellite `some i`, together with `r` self-loops
`Sum.inr (i, j)` at each satellite `some i`. -/
def starRLoopGraph (r N : ℕ) : Graph (Option (Fin N)) (Fin N ⊕ (Fin N × Fin r)) where
  vertexSet := Set.univ
  IsLink e x y := match e with
    | Sum.inl i => (x = none ∧ y = some i) ∨ (x = some i ∧ y = none)
    | Sum.inr (i, _) => x = some i ∧ y = some i
  isLink_symm e _ := by
    cases e with
    | inl _ => exact ⟨fun _ _ h ↦ by tauto⟩
    | inr _ => exact ⟨fun _ _ h ↦ by tauto⟩
  eq_or_eq_of_isLink_of_isLink e := by
    cases e with
    | inl _ =>
      rintro x y x' y' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    | inr _ =>
      rintro x y x' y' ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      exact Or.inl rfl
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp]
private theorem vertexSet_starRLoopGraph (r N : ℕ) :
    V(starRLoopGraph r N) = Set.univ :=
  rfl

@[simp]
private theorem starRLoopGraph_isLink (r N : ℕ) (e : Fin N ⊕ (Fin N × Fin r))
    (x y : Option (Fin N)) :
    (starRLoopGraph r N).IsLink e x y ↔
      match e with
      | Sum.inl i => (x = none ∧ y = some i) ∨ (x = some i ∧ y = none)
      | Sum.inr (i, _) => x = some i ∧ y = some i :=
  Iff.rfl

private theorem edgeSet_starRLoopGraph (r N : ℕ) :
    E(starRLoopGraph r N) = Set.univ := by
  ext e
  simp only [mem_univ, iff_true]
  cases e with
  | inl i => exact Graph.IsLink.edge_mem (G := starRLoopGraph r N) (Or.inl ⟨rfl, rfl⟩)
  | inr ij => exact Graph.IsLink.edge_mem (G := starRLoopGraph r N) ⟨rfl, rfl⟩

private instance instFiniteVertexStarRLoop (r N : ℕ) : Finite V(starRLoopGraph r N) := by
  rw [vertexSet_starRLoopGraph]
  exact Set.finite_univ.to_subtype

private instance instFiniteEdgeStarRLoop (r N : ℕ) : Finite E(starRLoopGraph r N) := by
  rw [edgeSet_starRLoopGraph]
  exact Set.finite_univ.to_subtype

private theorem ncard_vertexSet_starRLoopGraph (r N : ℕ) :
    V(starRLoopGraph r N).ncard = N + 1 := by
  rw [vertexSet_starRLoopGraph, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_fin]

private theorem ncard_edgeSet_starRLoopGraph (r N : ℕ) :
    E(starRLoopGraph r N).ncard = N + N * r := by
  rw [edgeSet_starRLoopGraph, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem ncard_set_eq_fintype_card {α γ : Type*} [Fintype α] {S : Set γ}
    (φ : α ≃ S) : S.ncard = Fintype.card α := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr φ, Nat.card_eq_fintype_card]

private theorem loopSet_starRLoopGraph_none (r N : ℕ) :
    (starRLoopGraph r N).loopSet none = ∅ := by
  ext e
  rw [Graph.mem_loopSet, ← Graph.isLink_self_iff, starRLoopGraph_isLink]
  cases e with
  | inl _ => simp
  | inr _ => simp

private theorem loopSet_starRLoopGraph_some_ncard (r N : ℕ) (i : Fin N) :
    ((starRLoopGraph r N).loopSet (some i)).ncard = r := by
  let φ : Fin r ≃ (starRLoopGraph r N).loopSet (some i) :=
    { toFun := fun j ↦ ⟨Sum.inr (i, j), by
        rw [Graph.mem_loopSet, ← Graph.isLink_self_iff, starRLoopGraph_isLink]
        exact ⟨rfl, rfl⟩⟩
      invFun := fun e ↦ match e with
        | ⟨Sum.inl _, h⟩ => False.elim (by
          rw [Graph.mem_loopSet, ← Graph.isLink_self_iff, starRLoopGraph_isLink] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Option.some_ne_none _ h1
          · exact Option.some_ne_none _ h2)
        | ⟨Sum.inr (_, j), _⟩ => j
      left_inv := fun _ ↦ rfl
      right_inv := fun e ↦ by
        rcases e with ⟨e, h⟩
        cases e with
        | inl _ =>
          rw [Graph.mem_loopSet, ← Graph.isLink_self_iff, starRLoopGraph_isLink] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact False.elim (Option.some_ne_none _ h1)
          · exact False.elim (Option.some_ne_none _ h2)
        | inr i'j =>
          rcases i'j with ⟨i', j⟩
          rw [Graph.mem_loopSet, ← Graph.isLink_self_iff, starRLoopGraph_isLink] at h
          obtain rfl : i' = i := Option.some.inj h.1.symm
          rfl }
  simpa using ncard_set_eq_fintype_card φ

private theorem degree_starRLoopGraph_none (r N : ℕ) :
    (starRLoopGraph r N).degree none = N := by
  let G := starRLoopGraph r N
  let φ : Fin N ≃ G.incidenceSet none :=
    { toFun := fun i ↦ ⟨Sum.inl i, (G.mem_incidenceSet none _).mpr ⟨some i, Or.inl ⟨rfl, rfl⟩⟩⟩
      invFun := fun e ↦ match e with
        | ⟨Sum.inl i, _⟩ => i
        | ⟨Sum.inr _, h⟩ => False.elim (by
          obtain ⟨y, hy⟩ := (G.mem_incidenceSet none _).mp h
          exact Option.some_ne_none _ hy.1.symm)
      left_inv := fun _ ↦ rfl
      right_inv := fun e ↦ by
        rcases e with ⟨e, h⟩
        cases e with
        | inl _ => rfl
        | inr _ =>
          obtain ⟨y, hy⟩ := (G.mem_incidenceSet none _).mp h
          exact False.elim (Option.some_ne_none _ hy.1.symm) }
  have hinc : (G.incidenceSet none).ncard = N := by
    simpa using ncard_set_eq_fintype_card φ
  rw [G.degree_eq_ncard_add_ncard (G.finite_incidenceSet none),
    loopSet_starRLoopGraph_none, ncard_empty, add_zero, hinc]

private theorem incidenceSet_starRLoopGraph_some_ncard (r N : ℕ) (i : Fin N) :
    ((starRLoopGraph r N).incidenceSet (some i)).ncard = 1 + r := by
  let G := starRLoopGraph r N
  let φ : Unit ⊕ Fin r ≃ G.incidenceSet (some i) :=
    { toFun := fun s ↦ match s with
        | Sum.inl () => ⟨Sum.inl i, (G.mem_incidenceSet (some i) _).mpr
            ⟨none, Or.inr ⟨rfl, rfl⟩⟩⟩
        | Sum.inr j => ⟨Sum.inr (i, j), (G.mem_incidenceSet (some i) _).mpr
            ⟨some i, ⟨rfl, rfl⟩⟩⟩
      invFun := fun e ↦ match e with
        | ⟨Sum.inl _, _⟩ => Sum.inl ()
        | ⟨Sum.inr (_, j), _⟩ => Sum.inr j
      left_inv := fun s ↦ by rcases s with ⟨⟩ | j <;> rfl
      right_inv := fun e ↦ by
        rcases e with ⟨e, h⟩
        cases e with
        | inl i' =>
          obtain ⟨y, hy⟩ := (G.mem_incidenceSet (some i) _).mp h
          rw [starRLoopGraph_isLink] at hy
          rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact False.elim (Option.some_ne_none _ h1)
          · obtain rfl : i' = i := Option.some.inj h1.symm
            rfl
        | inr i'j =>
          rcases i'j with ⟨i', j⟩
          obtain ⟨y, hy⟩ := (G.mem_incidenceSet (some i) _).mp h
          rw [starRLoopGraph_isLink] at hy
          obtain rfl : i' = i := Option.some.inj hy.1.symm
          rfl }
  simpa using ncard_set_eq_fintype_card φ

private theorem degree_starRLoopGraph_some (r N : ℕ) (i : Fin N) :
    (starRLoopGraph r N).degree (some i) = 2 * r + 1 := by
  let G := starRLoopGraph r N
  have hinc := incidenceSet_starRLoopGraph_some_ncard r N i
  have hloop := loopSet_starRLoopGraph_some_ncard r N i
  rw [G.degree_eq_ncard_add_ncard (G.finite_incidenceSet (some i))]
  change (G.incidenceSet (some i)).ncard + (G.loopSet (some i)).ncard = 2 * r + 1
  rw [hinc, hloop]
  omega

private theorem edgeMultiplicity_starRLoopGraph_le (r N : ℕ) (u v : Option (Fin N)) :
    (starRLoopGraph r N).edgeMultiplicity u v ≤ r + 2 := by
  let G := starRLoopGraph r N
  rw [G.edgeMultiplicity_def]
  rcases u with _ | i <;> rcases v with _ | j
  · have hempty : G.linkEdgeSet none none = ∅ := by
      ext e
      rw [G.mem_linkEdgeSet_iff, starRLoopGraph_isLink]
      cases e with
      | inl _ => simp
      | inr _ => simp
    rw [hempty, ncard_empty]
    omega
  · have hsub : G.linkEdgeSet none (some j) ⊆ {Sum.inl j} := by
      intro e he
      rw [G.mem_linkEdgeSet_iff, starRLoopGraph_isLink] at he
      cases e with
      | inl i' =>
        rcases he with ⟨_, h2⟩ | ⟨h1, _⟩
        · obtain rfl : i' = j := Option.some.inj h2.symm
          exact mem_singleton _
        · exact False.elim (Option.some_ne_none _ h1.symm)
      | inr _ => exact False.elim (Option.some_ne_none _ he.1.symm)
    have hle := (ncard_le_ncard hsub (finite_singleton _)).trans_eq (ncard_singleton _)
    omega
  · have hsub : G.linkEdgeSet (some i) none ⊆ {Sum.inl i} := by
      intro e he
      rw [G.mem_linkEdgeSet_iff, starRLoopGraph_isLink] at he
      cases e with
      | inl i' =>
        rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact False.elim (Option.some_ne_none _ h1)
        · obtain rfl : i' = i := Option.some.inj h1.symm
          exact mem_singleton _
      | inr _ => exact False.elim (Option.some_ne_none _ he.2.symm)
    have hle := (ncard_le_ncard hsub (finite_singleton _)).trans_eq (ncard_singleton _)
    omega
  · by_cases hij : i = j
    · subst hij
      have hsub : G.linkEdgeSet (some i) (some i) ⊆ G.loopSet (some i) := fun e he ↦
        (G.mem_loopSet (some i) e).mpr ((G.mem_linkEdgeSet_iff (some i) (some i) e).mp he)
      have hle := ncard_le_ncard hsub (G.finite_loopSet (some i))
      rw [loopSet_starRLoopGraph_some_ncard] at hle
      omega
    · have hempty : G.linkEdgeSet (some i) (some j) = ∅ := by
        ext e
        rw [G.mem_linkEdgeSet_iff, starRLoopGraph_isLink]
        cases e with
        | inl _ => simp
        | inr _ =>
          simp only [mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2⟩
          exact hij ((Option.some.inj h1).trans (Option.some.inj h2).symm)
      rw [hempty, ncard_empty]
      omega

private theorem connected_starRLoopGraph (r N : ℕ) : (starRLoopGraph r N).Connected := by
  have hreach : ∀ v ∈ V(starRLoopGraph r N), (starRLoopGraph r N).Reachable none v := by
    intro v _
    cases v with
    | none => exact Graph.Reachable.refl (Set.mem_univ none)
    | some i =>
      exact Graph.IsLink.reachable (G := starRLoopGraph r N) (e := Sum.inl i) (Or.inl ⟨rfl, rfl⟩)
  exact Graph.connected_iff_forall_reachable.mpr
    ⟨⟨none, Set.mem_univ _⟩, fun x y hx hy ↦ (hreach x hx).symm.trans (hreach y hy)⟩

private theorem isReduced_starRLoopGraph {r N : ℕ} (hr : 1 ≤ r) (hN : 3 ≤ N) :
    IsReduced (starRLoopGraph r N) r 1 := by
  let G := starRLoopGraph r N
  refine ⟨fun C ↦ ?_, fun v _ ↦ ?_, fun u _ v _ ↦ edgeMultiplicity_starRLoopGraph_le r N u v,
    fun v _ ↦ ?_, fun v _ hdeg2 ↦ ?_, by omega⟩
  · have hCeq : C.1 = G :=
      (connected_starRLoopGraph r N).ext_of_isClosedSubgraph
        C.property.isClosedSubgraph C.property.nonempty
    rw [hCeq]
    intro hps
    have hle := ncard_edgeSet_le_of_isRPseudoforest (connected_starRLoopGraph r N) hps
    rw [ncard_edgeSet_starRLoopGraph, ncard_vertexSet_starRLoopGraph] at hle
    have hle' : N + N * r ≤ N + r := by omega
    nlinarith
  · cases v with
    | none =>
      rw [loopSet_starRLoopGraph_none, ncard_empty]
      omega
    | some i =>
      rw [loopSet_starRLoopGraph_some_ncard]
  · cases v with
    | none =>
      rw [degree_starRLoopGraph_none]
      omega
    | some i =>
      rw [degree_starRLoopGraph_some]
      omega
  · cases v with
    | none =>
      rw [degree_starRLoopGraph_none] at hdeg2
      omega
    | some i =>
      rw [degree_starRLoopGraph_some] at hdeg2
      omega

private theorem walk_starRLoop_deleteVerts_none {r N : ℕ} {i : Fin N}
    {a b : Option (Fin N)} (p : ((starRLoopGraph r N).deleteVerts {none}).Walk a b)
    (ha : a = some i) : b = some i := by
  induction p with
  | nil => exact ha
  | @cons u v w e huv pvw ih =>
    subst ha
    rw [Graph.deleteVerts_isLink, starRLoopGraph_isLink] at huv
    rcases huv with ⟨huvG, _, hvn⟩
    cases e with
    | inl _ =>
      rcases huvG with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact False.elim (Option.some_ne_none _ h1)
      · exact False.elim (hvn h2)
    | inr _ =>
      obtain ⟨h1, rfl⟩ := huvG
      exact ih h1.symm

private theorem deleteVerts_none_starRLoop_component_spec (r N : ℕ) (i : Fin N) :
    let F := (starRLoopGraph r N).deleteVerts {none}
    have hiF : some i ∈ V(F) := by
      rw [Graph.vertexSet_deleteVerts]
      exact ⟨Set.mem_univ _, Option.some_ne_none i⟩
    let C := F.connectedComponentOf (some i) hiF
    V(C.1) = {some i} ∧
      E(C.1) = Set.range (fun j : Fin r ↦ (Sum.inr (i, j) : Fin N ⊕ (Fin N × Fin r))) ∧
      IsRLoop r C.1 := by
  intro F hiF C
  have hVC : V(C.1) = {some i} := by
    ext x
    rw [F.mem_vertexSet_connectedComponentOf_iff hiF, mem_singleton_iff]
    refine ⟨fun hreach ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
      exact walk_starRLoop_deleteVerts_none p rfl
    · subst hx
      exact Graph.Reachable.refl hiF
  have hEC : E(C.1) = Set.range (fun j : Fin r ↦ (Sum.inr (i, j) : Fin N ⊕ (Fin N × Fin r))) := by
    ext e
    simp only [mem_range]
    constructor
    · intro he
      obtain ⟨x, y, hxy⟩ := C.1.exists_isLink_of_mem_edgeSet he
      have hx : x = some i := by simpa [hVC] using hxy.left_mem
      have hy : y = some i := by simpa [hVC] using hxy.right_mem
      subst x y
      have hxyF := hxy.mono C.property.le
      rw [Graph.deleteVerts_isLink, starRLoopGraph_isLink] at hxyF
      cases e with
      | inl _ =>
        rcases hxyF.1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact False.elim (Option.some_ne_none _ h1)
        · exact False.elim (Option.some_ne_none _ h2)
      | inr i'j =>
        rcases i'j with ⟨i', j⟩
        obtain ⟨h1, _⟩ := hxyF.1
        exact ⟨j, by rw [Option.some.inj h1.symm]⟩
    · rintro ⟨j, rfl⟩
      have hlinkF : F.IsLink (Sum.inr (i, j)) (some i) (some i) :=
        (Graph.deleteVerts_isLink _ _).mpr
          ⟨⟨rfl, rfl⟩, Option.some_ne_none i, Option.some_ne_none i⟩
      have hiC : some i ∈ V(C.1) := F.mem_vertexSet_connectedComponentOf_self hiF
      exact ((C.property.isClosedSubgraph.isLink_congr hiC).mpr hlinkF).edge_mem
  have hVCfin : Finite V(C.1) := by rw [hVC]; exact (finite_singleton _).to_subtype
  have hECfin : Finite E(C.1) := by
    rw [hEC]
    exact (Set.finite_range _).to_subtype
  have hVcard : V(C.1).ncard = 1 := by rw [hVC, ncard_singleton]
  have hEcard : E(C.1).ncard = r := by
    rw [hEC]
    let φ : Fin r ≃ Set.range (fun j : Fin r ↦ (Sum.inr (i, j) : Fin N ⊕ (Fin N × Fin r))) :=
      { toFun := fun j ↦ ⟨Sum.inr (i, j), ⟨j, rfl⟩⟩
        invFun := fun e ↦ match e with
          | ⟨Sum.inl _, h⟩ => False.elim (by rcases h with ⟨_, hc⟩; contradiction)
          | ⟨Sum.inr (_, j), _⟩ => j
        left_inv := fun _ ↦ rfl
        right_inv := fun e ↦ by
          rcases e with ⟨e, j, rfl⟩
          rfl }
    simpa using ncard_set_eq_fintype_card φ
  have hps : IsRPseudoforest r C.1 := by
    rw [connected_isRPseudoforest_iff_ncard_edgeSet_add_one_le C.property.connected, hVcard, hEcard]
    omega
  exact ⟨hVC, hEC, C.property.connected, hps, hVcard, hEcard⟩

private theorem isRPseudoforestDeletionSet_starRLoop_none (r N : ℕ) :
    IsRPseudoforestDeletionSet (starRLoopGraph r N) r 1 {none} := by
  refine isRPseudoforestDeletionSet_mk (fun _ _ ↦ Set.mem_univ _) (finite_singleton none)
    (by simp) fun C ↦ ?_
  obtain ⟨v, hvC⟩ := C.property.nonempty
  have hvF := C.property.le.vertexSet_mono hvC
  rw [Graph.vertexSet_deleteVerts] at hvF
  rcases v with _ | i
  · exact False.elim (hvF.2 rfl)
  · have hiF : some i ∈ V((starRLoopGraph r N).deleteVerts {none}) := by
      rw [Graph.vertexSet_deleteVerts]
      exact hvF
    have hspec := deleteVerts_none_starRLoop_component_spec r N i
    have hCeq : C = ((starRLoopGraph r N).deleteVerts {none}).connectedComponentOf (some i) hiF :=
      Graph.ConnectedComponent.eq_of_mem_of_mem hvC
        (((starRLoopGraph r N).deleteVerts {none}).mem_vertexSet_connectedComponentOf_self hiF)
    rw [hCeq]
    exact (connected_isRPseudoforest_iff_isAlmostRForest
      (((starRLoopGraph r N).deleteVerts {none}).connectedComponentOf
        (some i) hiF).property.connected).mp hspec.2.2.2.1

private noncomputable def chooseStarSatellite {r N : ℕ}
    (C : ((starRLoopGraph r N).deleteVerts {none}).ConnectedComponent) : Fin N := by
  classical
  exact if h : ∃ i : Fin N, some i ∈ V(C.1) then h.choose
  else False.elim (by
    obtain ⟨v, hv⟩ := C.property.nonempty
    have hvF := C.property.le.vertexSet_mono hv
    rw [Graph.vertexSet_deleteVerts] at hvF
    rcases v with _ | i
    · exact hvF.2 rfl
    · exact h ⟨i, hv⟩)

private theorem some_chooseStarSatellite_mem {r N : ℕ}
    (C : ((starRLoopGraph r N).deleteVerts {none}).ConnectedComponent) :
    some (chooseStarSatellite C) ∈ V(C.1) := by
  unfold chooseStarSatellite
  split_ifs with h
  · exact h.choose_spec
  · exact False.elim (by
      obtain ⟨v, hv⟩ := C.property.nonempty
      have hvF := C.property.le.vertexSet_mono hv
      rw [Graph.vertexSet_deleteVerts] at hvF
      rcases v with _ | i
      · exact hvF.2 rfl
      · exact h ⟨i, hv⟩)

private theorem rLoopCount_deleteVerts_none_starRLoop (r N : ℕ) :
    rLoopCount ((starRLoopGraph r N).deleteVerts {none}) r = N := by
  let F := (starRLoopGraph r N).deleteVerts {none}
  have hVFfin : Finite V(F) := by rw [Graph.vertexSet_deleteVerts]; infer_instance
  cases nonempty_fintype F.ConnectedComponent
  have hall : ∀ C : F.ConnectedComponent, IsRLoop r C.1 := by
    intro C
    obtain ⟨v, hvC⟩ := C.property.nonempty
    have hvF := C.property.le.vertexSet_mono hvC
    rw [Graph.vertexSet_deleteVerts] at hvF
    rcases v with _ | i
    · exact False.elim (hvF.2 rfl)
    · have hiF : some i ∈ V(F) := by
        rw [Graph.vertexSet_deleteVerts]
        exact hvF
      have hCeq : C = F.connectedComponentOf (some i) hiF :=
        Graph.ConnectedComponent.eq_of_mem_of_mem hvC
          (F.mem_vertexSet_connectedComponentOf_self hiF)
      rw [hCeq]
      exact (deleteVerts_none_starRLoop_component_spec r N i).2.2
  have huniv : {C : F.ConnectedComponent | IsRLoop r C.1} = Set.univ := by
    ext C
    simp [hall C]
  have hiF : ∀ i : Fin N, some i ∈ V(F) := fun i ↦ by
    rw [Graph.vertexSet_deleteVerts]
    exact ⟨Set.mem_univ _, Option.some_ne_none i⟩
  let φ : Fin N ≃ F.ConnectedComponent :=
    { toFun := fun i ↦ F.connectedComponentOf (some i) (hiF i)
      invFun := fun C ↦ chooseStarSatellite C
      left_inv := fun i ↦ by
        have hmem := some_chooseStarSatellite_mem (F.connectedComponentOf (some i) (hiF i))
        have hVC := (deleteVerts_none_starRLoop_component_spec r N i).1
        change some (chooseStarSatellite (F.connectedComponentOf (some i) (hiF i))) ∈
          V((F.connectedComponentOf (some i) (hiF i)).1) at hmem
        rw [hVC, mem_singleton_iff] at hmem
        exact Option.some.inj hmem
      right_inv := fun C ↦ by
        have hmem := some_chooseStarSatellite_mem C
        exact (Graph.ConnectedComponent.eq_of_mem_of_mem hmem
          (F.mem_vertexSet_connectedComponentOf_self (hiF (chooseStarSatellite C)))).symm }
  rw [rLoopCount_def, huniv]
  simpa using ncard_set_eq_fintype_card (φ.trans (Equiv.Set.univ F.ConnectedComponent).symm)

private theorem not_mem_topDegreeSubset_none {r N q : ℕ}
    (hqN : q ≤ N) (hlt : N < 2 * r + 1) {S : Set (Option (Fin N))}
    (hS : IsTopDegreeSubset (starRLoopGraph r N) q S) :
    none ∉ S := by
  intro hnone
  have hScard : S.ncard = q := by
    rw [hS.2.2.1, ncard_vertexSet_starRLoopGraph]
    omega
  have hnot_all : ¬ (Set.range (some : Fin N → Option (Fin N)) ⊆ S \ {none}) := by
    intro hsub
    have hle := Set.ncard_le_ncard hsub (hS.2.1.subset Set.sdiff_subset)
    have hdiff := Set.ncard_sdiff_singleton_add_one hnone hS.2.1
    have hrange : (Set.range (some : Fin N → Option (Fin N))).ncard = N := by
      let φ : Fin N ≃ Set.range (some : Fin N → Option (Fin N)) :=
        { toFun := fun i ↦ ⟨some i, ⟨i, rfl⟩⟩
          invFun := fun x ↦ match x with
            | ⟨none, h⟩ => False.elim (by rcases h with ⟨_, hc⟩; contradiction)
            | ⟨some i, _⟩ => i
          left_inv := fun _ ↦ rfl
          right_inv := fun x ↦ by rcases x with ⟨x, i, rfl⟩; rfl }
      simpa using ncard_set_eq_fintype_card φ
    omega
  rw [Set.not_subset] at hnot_all
  obtain ⟨v, ⟨i, rfl⟩, hvnot⟩ := hnot_all
  have hsiS : some i ∉ S := fun h ↦ hvnot ⟨h, Option.some_ne_none i⟩
  have hdeg := hS.2.2.2 none hnone (some i) ⟨Set.mem_univ _, hsiS⟩
  rw [degree_starRLoopGraph_none, degree_starRLoopGraph_some] at hdeg
  omega

private theorem not_isYesInstance_deleteVerts_some_zero {r N : ℕ} (hr : 1 ≤ r) (hN : 3 ≤ N)
    (i₀ : Fin N) :
    ¬ IsYesInstance ((starRLoopGraph r N).deleteVerts {some i₀}) r 0 := by
  let G := starRLoopGraph r N
  let H := G.deleteVerts {some i₀}
  have hVHfin : Finite V(H) := by rw [Graph.vertexSet_deleteVerts]; infer_instance
  have hEHfin : Finite E(H) :=
    (Set.toFinite E(G)).subset Graph.deleteVerts_le.edgeSet_mono
  have hnone_not : none ∉ ({some i₀} : Set (Option (Fin N))) :=
    fun h ↦ Option.some_ne_none i₀ h.symm
  have hnoneH : none ∈ V(H) := by
    rw [Graph.vertexSet_deleteVerts]
    exact ⟨Set.mem_univ _, hnone_not⟩
  have hreach : ∀ v ∈ V(H), H.Reachable none v := by
    intro v hv
    rw [Graph.vertexSet_deleteVerts] at hv
    cases v with
    | none => exact Graph.Reachable.refl hnoneH
    | some i =>
      have hlinkG : G.IsLink (Sum.inl i) none (some i) :=
        (starRLoopGraph_isLink r N (Sum.inl i) none (some i)).mpr (Or.inl ⟨rfl, rfl⟩)
      exact Graph.IsLink.reachable (G := H) (e := Sum.inl i)
        ((G.deleteVerts_isLink {some i₀}).mpr ⟨hlinkG, hnone_not, hv.2⟩)
  have hHconn : H.Connected :=
    Graph.connected_iff_forall_reachable.mpr
      ⟨⟨none, hnoneH⟩, fun x y hx hy ↦ (hreach x hx).symm.trans (hreach y hy)⟩
  have hVcard : V(H).ncard = N := by
    have hstep : (V(G) \ {some i₀}).ncard + 1 = V(G).ncard :=
      Set.ncard_sdiff_singleton_add_one (Set.mem_univ (some i₀)) (Set.toFinite V(G))
    rw [← Graph.vertexSet_deleteVerts G {some i₀}] at hstep
    change V(H).ncard + 1 = V(G).ncard at hstep
    rw [ncard_vertexSet_starRLoopGraph] at hstep
    omega
  have hEcard : E(H).ncard + (1 + r) ≥ N + N * r := by
    have hsub : E(G) ⊆ E(H) ∪ G.incidenceSet (some i₀) := by
      intro e _
      cases e with
      | inl i =>
        have hlinkG : G.IsLink (Sum.inl i) none (some i) :=
          (starRLoopGraph_isLink r N (Sum.inl i) none (some i)).mpr (Or.inl ⟨rfl, rfl⟩)
        by_cases hi : i = i₀
        · subst hi
          exact Or.inr ((G.mem_incidenceSet (some i) _).mpr ⟨none, hlinkG.symm⟩)
        · exact Or.inl ((G.deleteVerts_isLink {some i₀}).mpr
            ⟨hlinkG, hnone_not, fun h ↦ hi (Option.some.inj h)⟩).edge_mem
      | inr ij =>
        rcases ij with ⟨i, j⟩
        have hlinkG : G.IsLink (Sum.inr (i, j)) (some i) (some i) :=
          (starRLoopGraph_isLink r N (Sum.inr (i, j)) (some i) (some i)).mpr ⟨rfl, rfl⟩
        by_cases hi : i = i₀
        · subst hi
          exact Or.inr ((G.mem_incidenceSet (some i) _).mpr ⟨some i, hlinkG⟩)
        · exact Or.inl ((G.deleteVerts_isLink {some i₀}).mpr
            ⟨hlinkG, fun h ↦ hi (Option.some.inj h), fun h ↦ hi (Option.some.inj h)⟩).edge_mem
    have h1 := Set.ncard_le_ncard hsub ((Set.toFinite E(H)).union (G.finite_incidenceSet (some i₀)))
    have h2 := Set.ncard_union_le E(H) (G.incidenceSet (some i₀))
    have hinc := incidenceSet_starRLoopGraph_some_ncard r N i₀
    rw [ncard_edgeSet_starRLoopGraph] at h1
    change (G.incidenceSet (some i₀)).ncard = 1 + r at hinc
    omega
  have hnot_ps : ¬ IsRPseudoforest r H := by
    intro hps
    have hle := (connected_isRPseudoforest_iff_ncard_edgeSet_add_one_le hHconn).mp hps
    rw [hVcard] at hle
    nlinarith
  rintro ⟨X, hX⟩
  have hcard0 : X.ncard = 0 := by
    have := hX.ncard_le
    omega
  have hXempty : X = ∅ := (ncard_eq_zero hX.finite).mp hcard0
  have hHX : H.deleteVerts X = H := by simp [hXempty]
  exact hnot_ps (hHX ▸ hX.isRPseudoforest)

end StarRLoopFamily

section FiniteMultigraphHelper

/-- Explicit finite multigraph on `Fin n` with `Fin m` edges given by endpoint pairs. -/
def finMultigraph {n m : ℕ} (ends : Fin m → Fin n × Fin n) : Graph (Fin n) (Fin m) where
  vertexSet := Set.univ
  IsLink e x y := (x = (ends e).1 ∧ y = (ends e).2) ∨ (x = (ends e).2 ∧ y = (ends e).1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by tauto⟩
  eq_or_eq_of_isLink_of_isLink _ := by
    rintro x y x' y' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp]
private theorem finMultigraph_isLink {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (e : Fin m) (x y : Fin n) :
    (finMultigraph ends).IsLink e x y ↔
      (x = (ends e).1 ∧ y = (ends e).2) ∨ (x = (ends e).2 ∧ y = (ends e).1) :=
  Iff.rfl

private instance instDecidableFinMultigraphIsLink {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (e : Fin m) (x y : Fin n) : Decidable ((finMultigraph ends).IsLink e x y) := by
  rw [finMultigraph_isLink]
  infer_instance

private theorem vertexSet_finMultigraph {n m : ℕ} (ends : Fin m → Fin n × Fin n) :
    V(finMultigraph ends) = Set.univ :=
  rfl

private theorem edgeSet_finMultigraph {n m : ℕ} (ends : Fin m → Fin n × Fin n) :
    E(finMultigraph ends) = Set.univ := by
  ext e
  simp only [mem_univ, iff_true]
  exact Graph.IsLink.edge_mem (G := finMultigraph ends) (Or.inl ⟨rfl, rfl⟩)

private instance instFiniteVertexFinMultigraph {n m : ℕ} (ends : Fin m → Fin n × Fin n) :
    Finite V(finMultigraph ends) := by
  rw [vertexSet_finMultigraph]
  exact Set.finite_univ.to_subtype

private instance instFiniteEdgeFinMultigraph {n m : ℕ} (ends : Fin m → Fin n × Fin n) :
    Finite E(finMultigraph ends) := by
  rw [edgeSet_finMultigraph]
  exact Set.finite_univ.to_subtype

private theorem ncard_vertexSet_finMultigraph {n m : ℕ} (ends : Fin m → Fin n × Fin n) :
    V(finMultigraph ends).ncard = n := by
  rw [vertexSet_finMultigraph, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem ncard_edgeSet_finMultigraph {n m : ℕ} (ends : Fin m → Fin n × Fin n) :
    E(finMultigraph ends).ncard = m := by
  rw [edgeSet_finMultigraph, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem finMultigraph_loopSet_ncard {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (v : Fin n) :
    ((finMultigraph ends).loopSet v).ncard =
      (Finset.univ.filter (fun e : Fin m ↦ (ends e).1 = v ∧ (ends e).2 = v)).card := by
  have hcoe : ((Finset.univ.filter (fun e : Fin m ↦
      (ends e).1 = v ∧ (ends e).2 = v) : Finset (Fin m)) : Set (Fin m)) =
      (finMultigraph ends).loopSet v := by
    ext e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Graph.mem_loopSet, ← Graph.isLink_self_iff, finMultigraph_isLink]
    tauto
  rw [← hcoe, Set.ncard_coe_finset]

private theorem finMultigraph_linkEdgeSet_ncard {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (u v : Fin n) :
    ((finMultigraph ends).linkEdgeSet u v).ncard =
      (Finset.univ.filter (fun e : Fin m ↦
        ((ends e).1 = u ∧ (ends e).2 = v) ∨ ((ends e).1 = v ∧ (ends e).2 = u))).card := by
  have hcoe : ((Finset.univ.filter (fun e : Fin m ↦
      ((ends e).1 = u ∧ (ends e).2 = v) ∨ ((ends e).1 = v ∧ (ends e).2 = u)) :
      Finset (Fin m)) : Set (Fin m)) =
      (finMultigraph ends).linkEdgeSet u v := by
    ext e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Graph.mem_linkEdgeSet_iff, finMultigraph_isLink]
    tauto
  rw [← hcoe, Set.ncard_coe_finset]

private theorem finMultigraph_degree_eq {n m : ℕ} (ends : Fin m → Fin n × Fin n) (v : Fin n) :
    (finMultigraph ends).degree v =
      (Finset.univ.filter (fun e : Fin m ↦ (ends e).1 = v ∨ (ends e).2 = v)).card +
      (Finset.univ.filter (fun e : Fin m ↦ (ends e).1 = v ∧ (ends e).2 = v)).card := by
  have hcoe : ((Finset.univ.filter (fun e : Fin m ↦
      (ends e).1 = v ∨ (ends e).2 = v) : Finset (Fin m)) : Set (Fin m)) =
      (finMultigraph ends).incidenceSet v := by
    ext e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Graph.mem_incidenceSet, Graph.Inc, finMultigraph_isLink]
    constructor
    · rintro (h | h)
      · exact ⟨(ends e).2, Or.inl ⟨h.symm, rfl⟩⟩
      · exact ⟨(ends e).1, Or.inr ⟨h.symm, rfl⟩⟩
    · rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  rw [(finMultigraph ends).degree_eq_ncard_add_ncard
    ((finMultigraph ends).finite_incidenceSet v), ← hcoe, Set.ncard_coe_finset,
    finMultigraph_loopSet_ncard]

private theorem finMultigraph_edgeSet_component_eq {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    {X : Set (Fin n)} (C : ((finMultigraph ends).deleteVerts X).ConnectedComponent)
    (E₀ : Finset (Fin m))
    (hmem : ∀ e : Fin m,
      e ∈ E₀ ↔ ((ends e).1 ∈ V(C.1) ∧ (ends e).2 ∈ V(C.1))) :
    E(C.1) = (E₀ : Set (Fin m)) := by
  let F := (finMultigraph ends).deleteVerts X
  ext e
  rw [Finset.mem_coe, hmem e]
  constructor
  · intro he
    obtain ⟨x, y, hxy⟩ := C.1.exists_isLink_of_mem_edgeSet he
    have hxC := hxy.left_mem
    have hyC := hxy.right_mem
    have hxyG := (hxy.mono C.property.le).mono Graph.deleteVerts_le
    rw [finMultigraph_isLink] at hxyG
    rcases hxyG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hxC, hyC⟩
    · exact ⟨hyC, hxC⟩
  · rintro ⟨h1, h2⟩
    have h1F := C.property.le.vertexSet_mono h1
    have h2F := C.property.le.vertexSet_mono h2
    rw [Graph.vertexSet_deleteVerts] at h1F h2F
    have hlinkF : F.IsLink e (ends e).1 (ends e).2 :=
      (Graph.deleteVerts_isLink _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, h1F.2, h2F.2⟩
    exact ((C.property.isClosedSubgraph.isLink_congr h1).mpr hlinkF).edge_mem

private theorem reachable_mono {α β : Type*} {G H : Graph α β} (h : G ≤ H) {x y : α}
    (hxy : G.Reachable x y) : H.Reachable x y := by
  have hr := (Graph.Hom.ofLE h).map_reachable hxy
  rwa [Graph.Hom.ofLE_vertexFun, Graph.Hom.ofLE_vertexFun] at hr

private theorem isReduced_finMultigraph_of_star {n m r : ℕ} (hn : 1 ≤ n) (hm : n + r ≤ m)
    (ends : Fin m → Fin n × Fin n)
    (hstep : ∀ v : Fin n, v.1 ≠ 0 →
      ∃ e : Fin m, ((ends e).1 = v ∧ (ends e).2.1 = 0) ∨ ((ends e).1.1 = 0 ∧ (ends e).2 = v))
    (hloop : ∀ v : Fin n,
      (Finset.univ.filter (fun e : Fin m ↦ (ends e).1 = v ∧ (ends e).2 = v)).card ≤ r)
    (hmult : ∀ u v : Fin n,
      (Finset.univ.filter (fun e : Fin m ↦
        ((ends e).1 = u ∧ (ends e).2 = v) ∨ ((ends e).1 = v ∧ (ends e).2 = u))).card ≤ r + 2)
    (hdeg : ∀ v : Fin n,
      3 ≤ (Finset.univ.filter (fun e : Fin m ↦ (ends e).1 = v ∨ (ends e).2 = v)).card +
        (Finset.univ.filter (fun e : Fin m ↦ (ends e).1 = v ∧ (ends e).2 = v)).card) :
    IsReduced (finMultigraph ends) r 1 := by
  let G := finMultigraph ends
  let v₀ : Fin n := ⟨0, hn⟩
  have hreach : ∀ v ∈ V(G), G.Reachable v₀ v := by
    intro v _
    by_cases hv : v.1 = 0
    · obtain rfl : v = v₀ := Fin.ext hv
      exact Graph.Reachable.refl (Set.mem_univ v₀)
    · obtain ⟨e, ⟨rfl, h0⟩ | ⟨h0, rfl⟩⟩ := hstep v hv
      · have h0' : (ends e).2 = v₀ := Fin.ext h0
        rw [← h0']
        exact Graph.IsLink.reachable (G := G) (e := e) (Or.inr ⟨rfl, rfl⟩)
      · have h0' : (ends e).1 = v₀ := Fin.ext h0
        rw [← h0']
        exact Graph.IsLink.reachable (G := G) (e := e) (Or.inl ⟨rfl, rfl⟩)
  have hconn : G.Connected :=
    Graph.connected_iff_forall_reachable.mpr
      ⟨⟨v₀, Set.mem_univ _⟩, fun x y hx hy ↦ (hreach x hx).symm.trans (hreach y hy)⟩
  refine ⟨fun C ↦ ?_, fun v _ ↦ ?_, fun u _ v _ ↦ ?_, fun v _ ↦ ?_, fun v _ hdeg2 ↦ ?_,
    by omega⟩
  · have hCeq : C.1 = G :=
      hconn.ext_of_isClosedSubgraph C.property.isClosedSubgraph C.property.nonempty
    rw [hCeq]
    intro hps
    have hle := ncard_edgeSet_le_of_isRPseudoforest hconn hps
    rw [ncard_edgeSet_finMultigraph, ncard_vertexSet_finMultigraph] at hle
    omega
  · rw [finMultigraph_loopSet_ncard]
    exact hloop v
  · rw [G.edgeMultiplicity_def, finMultigraph_linkEdgeSet_ncard]
    exact hmult u v
  · rw [finMultigraph_degree_eq]
    have := hdeg v
    omega
  · change (finMultigraph ends).degree v = 2 at hdeg2
    rw [finMultigraph_degree_eq] at hdeg2
    have := hdeg v
    omega

private theorem finMultigraph_del0_walk_closed {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (v₀ : Fin n) (S : Fin n → Prop)
    (hSedge : ∀ e : Fin m,
      (ends e).1 = v₀ ∨ (ends e).2 = v₀ ∨ (S (ends e).1 ↔ S (ends e).2))
    {a b : Fin n} (p : ((finMultigraph ends).deleteVerts ({v₀} : Set (Fin n))).Walk a b)
    (ha : S a) : S b := by
  induction p with
  | nil => exact ha
  | @cons u v w e huv pvw ih =>
    rw [Graph.deleteVerts_isLink, finMultigraph_isLink] at huv
    rcases huv with ⟨huvG, hu0, hv0⟩
    rcases hSedge e with h1 | h2 | hiff
    · rcases huvG with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact False.elim (hu0 h1)
      · exact False.elim (hv0 h1)
    · rcases huvG with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact False.elim (hv0 h2)
      · exact False.elim (hu0 h2)
    · rcases huvG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih (hiff.mp ha)
      · exact ih (hiff.mpr ha)

private theorem finMultigraph_two_comp_spec {m : ℕ} (ends : Fin m → Fin 5 × Fin 5)
    (h12 : ∀ e : Fin m,
      (ends e).1 = 0 ∨ (ends e).2 = 0 ∨
      (((ends e).1 = 1 ∨ (ends e).1 = 2) ↔ ((ends e).2 = 1 ∨ (ends e).2 = 2)))
    (h34 : ∀ e : Fin m,
      (ends e).1 = 0 ∨ (ends e).2 = 0 ∨
      (((ends e).1 = 3 ∨ (ends e).1 = 4) ↔ ((ends e).2 = 3 ∨ (ends e).2 = 4)))
    {e0 e1 : Fin m}
    (he0 : (finMultigraph ends).IsLink e0 1 2)
    (he1 : (finMultigraph ends).IsLink e1 3 4) :
    let F := (finMultigraph ends).deleteVerts ({0} : Set (Fin 5))
    ∃ φ : Fin 2 ≃ F.ConnectedComponent,
      V((φ 0).1) = ({1, 2} : Set (Fin 5)) ∧ V((φ 1).1) = ({3, 4} : Set (Fin 5)) := by
  classical
  intro F
  have h1F : (1 : Fin 5) ∈ V(F) := by
    rw [Graph.vertexSet_deleteVerts]
    exact ⟨Set.mem_univ _, by decide⟩
  have h3F : (3 : Fin 5) ∈ V(F) := by
    rw [Graph.vertexSet_deleteVerts]
    exact ⟨Set.mem_univ _, by decide⟩
  have he0F : F.IsLink e0 1 2 :=
    (Graph.deleteVerts_isLink _ _).mpr ⟨he0, by decide, by decide⟩
  have he1F : F.IsLink e1 3 4 :=
    (Graph.deleteVerts_isLink _ _).mpr ⟨he1, by decide, by decide⟩
  have hnot12_of_3 : ¬ ((1 : Fin 5) ∈ V((F.connectedComponentOf 3 h3F).1) ∨
      (2 : Fin 5) ∈ V((F.connectedComponentOf 3 h3F).1)) := by
    intro h
    rcases h with h | h <;> rw [F.mem_vertexSet_connectedComponentOf_iff h3F] at h <;>
      obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp h <;>
      have h34' := finMultigraph_del0_walk_closed ends 0 (fun x ↦ x = 3 ∨ x = 4) h34 p (Or.inl rfl)
    · rcases h34' with hc | hc <;> revert hc <;> decide
    · rcases h34' with hc | hc <;> revert hc <;> decide
  let φ : Fin 2 ≃ F.ConnectedComponent :=
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => F.connectedComponentOf 1 h1F
        | ⟨1, _⟩ => F.connectedComponentOf 3 h3F
      invFun := fun C ↦ if (1 : Fin 5) ∈ V(C.1) ∨ (2 : Fin 5) ∈ V(C.1) then 0 else 1
      left_inv := fun i ↦ by
        fin_cases i <;> dsimp only
        · split_ifs with h
          · rfl
          · exact False.elim (h (Or.inl (F.mem_vertexSet_connectedComponentOf_self h1F)))
        · split_ifs
          rfl
      right_inv := fun C ↦ by
        dsimp only
        obtain ⟨v, hvC⟩ := C.property.nonempty
        have hvF := C.property.le.vertexSet_mono hvC
        rw [Graph.vertexSet_deleteVerts] at hvF
        have hv0 : v ≠ 0 := hvF.2
        fin_cases v
        · exact False.elim (hv0 rfl)
        · have h1C : (1 : Fin 5) ∈ V(C.1) := hvC
          split_ifs with h
          · exact Graph.ConnectedComponent.eq_of_mem_of_mem
              (F.mem_vertexSet_connectedComponentOf_self h1F) h1C
          · exact False.elim (h (Or.inl h1C))
        · have h2C : (2 : Fin 5) ∈ V(C.1) := hvC
          have h2C1 : (2 : Fin 5) ∈ V((F.connectedComponentOf 1 h1F).1) :=
            (F.mem_vertexSet_connectedComponentOf_iff h1F).mpr he0F.reachable
          split_ifs with h
          · exact Graph.ConnectedComponent.eq_of_mem_of_mem h2C1 h2C
          · exact False.elim (h (Or.inr h2C))
        · have h3C : (3 : Fin 5) ∈ V(C.1) := hvC
          have hCeq : C = F.connectedComponentOf 3 h3F :=
            Graph.ConnectedComponent.eq_of_mem_of_mem h3C
              (F.mem_vertexSet_connectedComponentOf_self h3F)
          subst hCeq
          split_ifs
          rfl
        · have h4C : (4 : Fin 5) ∈ V(C.1) := hvC
          have h4C3 : (4 : Fin 5) ∈ V((F.connectedComponentOf 3 h3F).1) :=
            (F.mem_vertexSet_connectedComponentOf_iff h3F).mpr he1F.reachable
          have hCeq : C = F.connectedComponentOf 3 h3F :=
            Graph.ConnectedComponent.eq_of_mem_of_mem h4C h4C3
          subst hCeq
          split_ifs
          rfl }
  have hV0 : V((φ 0).1) = ({1, 2} : Set (Fin 5)) := by
    ext x
    change x ∈ V((F.connectedComponentOf 1 h1F).1) ↔ x = 1 ∨ x = 2
    rw [F.mem_vertexSet_connectedComponentOf_iff h1F]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp h
      exact finMultigraph_del0_walk_closed ends 0 (fun z ↦ z = 1 ∨ z = 2) h12 p (Or.inl rfl)
    · rcases h with rfl | rfl
      · exact Graph.Reachable.refl h1F
      · exact he0F.reachable
  have hV1 : V((φ 1).1) = ({3, 4} : Set (Fin 5)) := by
    ext x
    change x ∈ V((F.connectedComponentOf 3 h3F).1) ↔ x = 3 ∨ x = 4
    rw [F.mem_vertexSet_connectedComponentOf_iff h3F]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp h
      exact finMultigraph_del0_walk_closed ends 0 (fun z ↦ z = 3 ∨ z = 4) h34 p (Or.inl rfl)
    · rcases h with rfl | rfl
      · exact Graph.Reachable.refl h3F
      · exact he1F.reachable
  exact ⟨φ, hV0, hV1⟩

private theorem finMultigraph_pair_comp_card_spec {m : ℕ} (ends : Fin m → Fin 5 × Fin 5)
    (C : ((finMultigraph ends).deleteVerts ({0} : Set (Fin 5))).ConnectedComponent)
    {u w : Fin 5} (huw : u ≠ w) (hVC : V(C.1) = ({u, w} : Set (Fin 5)))
    (E₀ : Finset (Fin m)) (kE : ℕ) (hE0card : E₀.card = kE)
    (hmem : ∀ e : Fin m, e ∈ E₀ ↔ ((ends e).1 ∈ V(C.1) ∧ (ends e).2 ∈ V(C.1)))
    (r : ℕ) (hps_le : kE ≤ r + 1) :
    IsRPseudoforest r C.1 ∧ V(C.1).ncard = 2 ∧ E(C.1).ncard = kE := by
  let F := (finMultigraph ends).deleteVerts ({0} : Set (Fin 5))
  have hVFfin : Finite V(F) := by rw [Graph.vertexSet_deleteVerts]; infer_instance
  have hEFfin : Finite E(F) :=
    (Set.toFinite E(finMultigraph ends)).subset Graph.deleteVerts_le.edgeSet_mono
  have hEC := finMultigraph_edgeSet_component_eq ends C E₀ hmem
  have hVCfin : Finite V(C.1) := by rw [hVC]; exact (Set.toFinite _).to_subtype
  have hECfin : Finite E(C.1) := by rw [hEC]; exact (Set.toFinite _).to_subtype
  have hVcard : V(C.1).ncard = 2 := by rw [hVC, Set.ncard_pair huw]
  have hEcard : E(C.1).ncard = kE := by rw [hEC, Set.ncard_coe_finset, hE0card]
  have hps : IsRPseudoforest r C.1 := by
    rw [connected_isRPseudoforest_iff_ncard_edgeSet_add_one_le C.property.connected,
      hVcard, hEcard]
    omega
  exact ⟨hps, hVcard, hEcard⟩

private theorem finMultigraph_two_comp_forall_and_ncard {α β : Type*}
    (F : Graph α β) [Finite V(F)] (φ : Fin 2 ≃ F.ConnectedComponent)
    (P : Graph α β → Prop) (h0 : P (φ 0).1) (h1 : P (φ 1).1) :
    (∀ C : F.ConnectedComponent, P C.1) ∧
      Set.ncard {C : F.ConnectedComponent | P C.1} = 2 := by
  have hall : ∀ C : F.ConnectedComponent, P C.1 := by
    intro C
    have hi : φ (φ.symm C) = C := φ.apply_symm_apply C
    rcases hsymm : φ.symm C with ⟨val, hlt⟩
    rw [hsymm] at hi
    rcases val with _ | _ | _
    · rw [← hi]
      exact h0
    · rw [← hi]
      exact h1
    · omega
  refine ⟨hall, ?_⟩
  cases nonempty_fintype F.ConnectedComponent
  have huniv : {C : F.ConnectedComponent | P C.1} = Set.univ := by
    ext C
    simp [hall C]
  rw [huniv]
  simpa using ncard_set_eq_fintype_card (φ.trans (Equiv.Set.univ F.ConnectedComponent).symm)

end FiniteMultigraphHelper

section Lemma3Counterexamples

/-- Edge-endpoint table for the `t'₁` counterexample graph on `Fin 4` (`r = 4, k = 1`). -/
def heavyOneEnds : Fin 9 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (1, 1)
  | ⟨4, _⟩ => (1, 1)
  | ⟨5, _⟩ => (2, 2)
  | ⟨6, _⟩ => (2, 2)
  | ⟨7, _⟩ => (3, 3)
  | ⟨8, _⟩ => (3, 3)

/-- Edge-endpoint table for the `t₂` counterexample graph on `Fin 5` (`r = 1, k = 1`). -/
def rPlusOneEnds : Fin 8 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (1, 2)
  | ⟨1, _⟩ => (1, 2)
  | ⟨2, _⟩ => (0, 1)
  | ⟨3, _⟩ => (0, 2)
  | ⟨4, _⟩ => (3, 4)
  | ⟨5, _⟩ => (3, 4)
  | ⟨6, _⟩ => (0, 3)
  | ⟨7, _⟩ => (0, 4)

/-- Edge-endpoint table for the `t'₂` counterexample graph on `Fin 5` (`r = 4, k = 1`). -/
def heavyTwoEnds : Fin 12 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (1, 2)
  | ⟨1, _⟩ => (1, 2)
  | ⟨2, _⟩ => (1, 2)
  | ⟨3, _⟩ => (1, 2)
  | ⟨4, _⟩ => (3, 4)
  | ⟨5, _⟩ => (3, 4)
  | ⟨6, _⟩ => (3, 4)
  | ⟨7, _⟩ => (3, 4)
  | ⟨8, _⟩ => (0, 1)
  | ⟨9, _⟩ => (0, 2)
  | ⟨10, _⟩ => (0, 3)
  | ⟨11, _⟩ => (0, 4)

private theorem isReduced_heavyOne :
    IsReduced (finMultigraph heavyOneEnds) 4 1 :=
  isReduced_finMultigraph_of_star (by omega) (by omega) heavyOneEnds
    (by decide) (by decide) (by decide) (by decide)

private theorem heavyOne_deleteVerts_zero_spec :
    let G := finMultigraph heavyOneEnds
    let F := G.deleteVerts ({0} : Set (Fin 4))
    IsRPseudoforest 4 F ∧ heavyOneVertexCount F 4 = 3 := by
  classical
  intro G F
  have hVFfin : Finite V(F) := by rw [Graph.vertexSet_deleteVerts]; infer_instance
  have hEFfin : Finite E(F) :=
    (Set.toFinite E(G)).subset Graph.deleteVerts_le.edgeSet_mono
  have hwalk_all : ∀ e : Fin 9, (heavyOneEnds e).1 = 0 ∨ (heavyOneEnds e).2 = 0 ∨
      (heavyOneEnds e).1 = (heavyOneEnds e).2 := by
    decide
  have hcomp_spec : ∀ C : F.ConnectedComponent, IsHeavyOneVertexComp 4 C.1 := by
    intro C
    obtain ⟨v, hvC⟩ := C.property.nonempty
    have hvF := C.property.le.vertexSet_mono hvC
    rw [Graph.vertexSet_deleteVerts] at hvF
    have hVC : V(C.1) = {v} := by
      ext x
      rw [mem_singleton_iff]
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hvC⟩
      have hreach : F.Reachable v x :=
        reachable_mono C.property.le (C.property.connected.reachable hvC hx)
      obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
      exact finMultigraph_del0_walk_closed heavyOneEnds 0 (fun z ↦ z = v)
        (fun e ↦ (hwalk_all e).imp_right (Or.imp_right fun h ↦ by rw [h])) p rfl
    have hVCfin : Finite V(C.1) := by rw [hVC]; exact (finite_singleton _).to_subtype
    have hECfin : Finite E(C.1) := (Set.toFinite E(F)).subset C.property.le.edgeSet_mono
    have hVcard : V(C.1).ncard = 1 := by rw [hVC, ncard_singleton]
    have hEcard : E(C.1).ncard = 2 := by
      have hv0 : v ≠ 0 := hvF.2
      fin_cases v
      · exact False.elim (hv0 rfl)
      · have hEC := finMultigraph_edgeSet_component_eq heavyOneEnds C ({3, 4} : Finset (Fin 9))
          (fun e ↦ by rw [hVC]; fin_cases e <;> decide)
        rw [hEC, Set.ncard_coe_finset]
        decide
      · have hEC := finMultigraph_edgeSet_component_eq heavyOneEnds C ({5, 6} : Finset (Fin 9))
          (fun e ↦ by rw [hVC]; fin_cases e <;> decide)
        rw [hEC, Set.ncard_coe_finset]
        decide
      · have hEC := finMultigraph_edgeSet_component_eq heavyOneEnds C ({7, 8} : Finset (Fin 9))
          (fun e ↦ by rw [hVC]; fin_cases e <;> decide)
        rw [hEC, Set.ncard_coe_finset]
        decide
    have hpsC : IsRPseudoforest 4 C.1 := by
      rw [connected_isRPseudoforest_iff_ncard_edgeSet_add_one_le C.property.connected,
        hVcard, hEcard]
      omega
    exact ⟨C.property.connected, hpsC, hVcard, by omega, by omega⟩
  refine ⟨fun C ↦ (connected_isRPseudoforest_iff_isAlmostRForest C.property.connected).mp
    (hcomp_spec C).2.1, ?_⟩
  cases nonempty_fintype F.ConnectedComponent
  have huniv : {C : F.ConnectedComponent | IsHeavyOneVertexComp 4 C.1} = Set.univ := by
    ext C
    simp [hcomp_spec C]
  have h1F : (1 : Fin 4) ∈ V(F) := by
    rw [Graph.vertexSet_deleteVerts]
    exact ⟨Set.mem_univ _, by decide⟩
  have h2F : (2 : Fin 4) ∈ V(F) := by
    rw [Graph.vertexSet_deleteVerts]
    exact ⟨Set.mem_univ _, by decide⟩
  have h3F : (3 : Fin 4) ∈ V(F) := by
    rw [Graph.vertexSet_deleteVerts]
    exact ⟨Set.mem_univ _, by decide⟩
  have hnot_mem : ∀ {u w : Fin 4} (hw : w ∈ V(F)), w ≠ u →
      u ∉ V((F.connectedComponentOf w hw).1) := by
    intro u w hw hwu hmem
    rw [F.mem_vertexSet_connectedComponentOf_iff hw] at hmem
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hmem
    exact hwu (finMultigraph_del0_walk_closed heavyOneEnds 0 (fun z ↦ z = w)
      (fun e ↦ (hwalk_all e).imp_right (Or.imp_right fun h ↦ by rw [h])) p rfl).symm
  let φ : Fin 3 ≃ F.ConnectedComponent :=
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => F.connectedComponentOf 1 h1F
        | ⟨1, _⟩ => F.connectedComponentOf 2 h2F
        | ⟨2, _⟩ => F.connectedComponentOf 3 h3F
      invFun := fun C ↦
        if (1 : Fin 4) ∈ V(C.1) then 0 else if (2 : Fin 4) ∈ V(C.1) then 1 else 2
      left_inv := fun i ↦ by
        fin_cases i <;> dsimp only
        · have h1 := F.mem_vertexSet_connectedComponentOf_self h1F
          simp only [h1, ↓reduceIte]
          rfl
        · have h1 := hnot_mem (u := 1) h2F (by decide)
          have h2 := F.mem_vertexSet_connectedComponentOf_self h2F
          simp only [h1, h2, ↓reduceIte]
          rfl
        · have h1 := hnot_mem (u := 1) h3F (by decide)
          have h2 := hnot_mem (u := 2) h3F (by decide)
          simp only [h1, h2, ↓reduceIte]
          rfl
      right_inv := fun C ↦ by
        dsimp only
        obtain ⟨v, hvC⟩ := C.property.nonempty
        have hvF := C.property.le.vertexSet_mono hvC
        rw [Graph.vertexSet_deleteVerts] at hvF
        have hv0 : v ≠ 0 := hvF.2
        fin_cases v
        · exact False.elim (hv0 rfl)
        · have h1C : (1 : Fin 4) ∈ V(C.1) := hvC
          simp only [h1C, ↓reduceIte]
          exact Graph.ConnectedComponent.eq_of_mem_of_mem
            (F.mem_vertexSet_connectedComponentOf_self h1F) h1C
        · have h2C : (2 : Fin 4) ∈ V(C.1) := hvC
          have hCeq : C = F.connectedComponentOf 2 h2F :=
            Graph.ConnectedComponent.eq_of_mem_of_mem h2C
              (F.mem_vertexSet_connectedComponentOf_self h2F)
          subst hCeq
          have h1 := hnot_mem (u := 1) h2F (by decide)
          have h2 := F.mem_vertexSet_connectedComponentOf_self h2F
          simp only [h1, h2, ↓reduceIte]
        · have h3C : (3 : Fin 4) ∈ V(C.1) := hvC
          have hCeq : C = F.connectedComponentOf 3 h3F :=
            Graph.ConnectedComponent.eq_of_mem_of_mem h3C
              (F.mem_vertexSet_connectedComponentOf_self h3F)
          subst hCeq
          have h1 := hnot_mem (u := 1) h3F (by decide)
          have h2 := hnot_mem (u := 2) h3F (by decide)
          simp only [h1, h2, ↓reduceIte] }
  rw [heavyOneVertexCount_def, huniv]
  simpa using ncard_set_eq_fintype_card (φ.trans (Equiv.Set.univ F.ConnectedComponent).symm)

private theorem isReduced_rPlusOne :
    IsReduced (finMultigraph rPlusOneEnds) 1 1 :=
  isReduced_finMultigraph_of_star (by omega) (by omega) rPlusOneEnds
    (by decide) (by decide) (by decide) (by decide)

private theorem rPlusOne_deleteVerts_zero_spec :
    let G := finMultigraph rPlusOneEnds
    let F := G.deleteVerts ({0} : Set (Fin 5))
    IsRPseudoforest 1 F ∧ rPlusOneEdgeCount F 1 = 2 := by
  intro G F
  have hVFfin : Finite V(F) := by rw [Graph.vertexSet_deleteVerts]; infer_instance
  obtain ⟨φ, hV0, hV1⟩ := finMultigraph_two_comp_spec rPlusOneEnds
    (by decide) (by decide) (e0 := 0) (e1 := 4) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
  have hC0 : IsRPlusOneEdge 1 (φ 0).1 := by
    obtain ⟨hps, hVcard, hEcard⟩ := finMultigraph_pair_comp_card_spec rPlusOneEnds (φ 0)
      (by decide) hV0 ({0, 1} : Finset (Fin 8)) 2 (by decide)
      (fun e ↦ by rw [hV0]; fin_cases e <;> decide) 1 (by omega)
    exact ⟨(φ 0).property.connected, hps, hVcard, hEcard⟩
  have hC1 : IsRPlusOneEdge 1 (φ 1).1 := by
    obtain ⟨hps, hVcard, hEcard⟩ := finMultigraph_pair_comp_card_spec rPlusOneEnds (φ 1)
      (by decide) hV1 ({4, 5} : Finset (Fin 8)) 2 (by decide)
      (fun e ↦ by rw [hV1]; fin_cases e <;> decide) 1 (by omega)
    exact ⟨(φ 1).property.connected, hps, hVcard, hEcard⟩
  obtain ⟨hall, hcard⟩ :=
    finMultigraph_two_comp_forall_and_ncard F φ (IsRPlusOneEdge 1) hC0 hC1
  refine ⟨fun C ↦ (connected_isRPseudoforest_iff_isAlmostRForest C.property.connected).mp
    (hall C).2.1, ?_⟩
  rw [rPlusOneEdgeCount_def]
  exact hcard

private theorem isReduced_heavyTwo :
    IsReduced (finMultigraph heavyTwoEnds) 4 1 :=
  isReduced_finMultigraph_of_star (by omega) (by omega) heavyTwoEnds
    (by decide) (by decide) (by decide) (by decide)

private theorem heavyTwo_deleteVerts_zero_spec :
    let G := finMultigraph heavyTwoEnds
    let F := G.deleteVerts ({0} : Set (Fin 5))
    IsRPseudoforest 4 F ∧ heavyTwoVertexCount F 4 = 2 := by
  intro G F
  have hVFfin : Finite V(F) := by rw [Graph.vertexSet_deleteVerts]; infer_instance
  obtain ⟨φ, hV0, hV1⟩ := finMultigraph_two_comp_spec heavyTwoEnds
    (by decide) (by decide) (e0 := 0) (e1 := 4) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
  have hC0 : IsHeavyTwoVertexComp 4 (φ 0).1 := by
    obtain ⟨hps, hVcard, hEcard⟩ := finMultigraph_pair_comp_card_spec heavyTwoEnds (φ 0)
      (by decide) hV0 ({0, 1, 2, 3} : Finset (Fin 12)) 4 (by decide)
      (fun e ↦ by rw [hV0]; fin_cases e <;> decide) 4 (by omega)
    exact ⟨(φ 0).property.connected, hps, hVcard, by omega, by omega⟩
  have hC1 : IsHeavyTwoVertexComp 4 (φ 1).1 := by
    obtain ⟨hps, hVcard, hEcard⟩ := finMultigraph_pair_comp_card_spec heavyTwoEnds (φ 1)
      (by decide) hV1 ({4, 5, 6, 7} : Finset (Fin 12)) 4 (by decide)
      (fun e ↦ by rw [hV1]; fin_cases e <;> decide) 4 (by omega)
    exact ⟨(φ 1).property.connected, hps, hVcard, by omega, by omega⟩
  obtain ⟨hall, hcard⟩ :=
    finMultigraph_two_comp_forall_and_ncard F φ (IsHeavyTwoVertexComp 4) hC0 hC1
  refine ⟨fun C ↦ (connected_isRPseudoforest_iff_isAlmostRForest C.property.connected).mp
    (hall C).2.1, ?_⟩
  rw [heavyTwoVertexCount_def]
  exact hcard

/-- **Counterexample to Lemma 3 Statement 2 (`t₁` term, `arXiv:2011.12500v1`, line 305)**:
on the reduced instance `(starRLoopGraph 1 3, 1, 1)` (`n = 4, m = 6`) with deletion set
`X = {none}` leaving three `1`-loops (`t₁ = 3`), `2m = 12 < 21 = 3n + 3t₁`. -/
theorem errata_lemma3_part2_t1 :
    let G := starRLoopGraph 1 3
    let X : Set (Option (Fin 3)) := {none}
    IsReduced G 1 1 ∧ X ⊆ V(G) ∧ IsRPseudoforest 1 (G.deleteVerts X) ∧
      ¬ (2 * (E(G).ncard : ℝ) ≥
        3 * (V(G).ncard : ℝ) +
        (2 * ((1 : ℕ) : ℝ) + 1) * (rLoopCount (G.deleteVerts X) 1 : ℝ) +
        (2 * (((1 : ℕ) : ℝ) + 2) / 3 + 1) * (heavyOneVertexCount (G.deleteVerts X) 1 : ℝ) +
        (((1 : ℕ) : ℝ) + 2) * (rPlusOneEdgeCount (G.deleteVerts X) 1 : ℝ) +
        (2 * (((1 : ℕ) : ℝ) + 2) / 3 + 1) * (heavyTwoVertexCount (G.deleteVerts X) 1 : ℝ)) := by
  intro G X
  refine ⟨isReduced_starRLoopGraph le_rfl le_rfl, fun _ _ ↦ Set.mem_univ _,
    (isRPseudoforestDeletionSet_starRLoop_none 1 3).isRPseudoforest, ?_⟩
  have hV : (V(G).ncard : ℝ) = 4 := by
    rw [ncard_vertexSet_starRLoopGraph]
    norm_num
  have hE : (E(G).ncard : ℝ) = 6 := by
    rw [ncard_edgeSet_starRLoopGraph]
    norm_num
  have ht1 : (rLoopCount (G.deleteVerts X) 1 : ℝ) = 3 := by
    rw [rLoopCount_deleteVerts_none_starRLoop]
    norm_num
  have ht1' : (0 : ℝ) ≤ heavyOneVertexCount (G.deleteVerts X) 1 := Nat.cast_nonneg _
  have ht2 : (0 : ℝ) ≤ rPlusOneEdgeCount (G.deleteVerts X) 1 := Nat.cast_nonneg _
  have ht2' : (0 : ℝ) ≤ heavyTwoVertexCount (G.deleteVerts X) 1 := Nat.cast_nonneg _
  rw [hV, hE, ht1]
  linarith

/-- **Counterexample to Lemma 3 Statement 2 (`t'₁` term, `arXiv:2011.12500v1`, line 305)**:
on the reduced instance `(finMultigraph heavyOneEnds, 4, 1)` (`n = 4, m = 9`) with deletion set
`X = {0}` leaving three heavy `1`-vertex components (`t'₁ = 3`), `2m = 18 < 27 = 3n + 5t'₁`. -/
theorem errata_lemma3_part2_t1_prime :
    let G := finMultigraph heavyOneEnds
    let X : Set (Fin 4) := {0}
    IsReduced G 4 1 ∧ X ⊆ V(G) ∧ IsRPseudoforest 4 (G.deleteVerts X) ∧
      ¬ (2 * (E(G).ncard : ℝ) ≥
        3 * (V(G).ncard : ℝ) +
        (2 * ((4 : ℕ) : ℝ) + 1) * (rLoopCount (G.deleteVerts X) 4 : ℝ) +
        (2 * (((4 : ℕ) : ℝ) + 2) / 3 + 1) * (heavyOneVertexCount (G.deleteVerts X) 4 : ℝ) +
        (((4 : ℕ) : ℝ) + 2) * (rPlusOneEdgeCount (G.deleteVerts X) 4 : ℝ) +
        (2 * (((4 : ℕ) : ℝ) + 2) / 3 + 1) * (heavyTwoVertexCount (G.deleteVerts X) 4 : ℝ)) := by
  intro G X
  obtain ⟨hF, ht1'⟩ := heavyOne_deleteVerts_zero_spec
  refine ⟨isReduced_heavyOne, fun _ _ ↦ Set.mem_univ _, hF, ?_⟩
  have hV : (V(G).ncard : ℝ) = 4 := by
    rw [ncard_vertexSet_finMultigraph]
    norm_num
  have hE : (E(G).ncard : ℝ) = 9 := by
    rw [ncard_edgeSet_finMultigraph]
    norm_num
  have ht1'R : (heavyOneVertexCount (G.deleteVerts X) 4 : ℝ) = 3 := by
    rw [ht1']
    norm_num
  have ht1 : (0 : ℝ) ≤ rLoopCount (G.deleteVerts X) 4 := Nat.cast_nonneg _
  have ht2 : (0 : ℝ) ≤ rPlusOneEdgeCount (G.deleteVerts X) 4 := Nat.cast_nonneg _
  have ht2' : (0 : ℝ) ≤ heavyTwoVertexCount (G.deleteVerts X) 4 := Nat.cast_nonneg _
  rw [hV, hE, ht1'R]
  linarith

/-- **Counterexample to Lemma 3 Statement 2 (`t₂` term, `arXiv:2011.12500v1`, line 305)**:
on the reduced instance `(finMultigraph rPlusOneEnds, 1, 1)` (`n = 5, m = 8`) with deletion set
`X = {0}` leaving two `2`-edges (`t₂ = 2`), `2m = 16 < 21 = 3n + 3t₂`. -/
theorem errata_lemma3_part2_t2 :
    let G := finMultigraph rPlusOneEnds
    let X : Set (Fin 5) := {0}
    IsReduced G 1 1 ∧ X ⊆ V(G) ∧ IsRPseudoforest 1 (G.deleteVerts X) ∧
      ¬ (2 * (E(G).ncard : ℝ) ≥
        3 * (V(G).ncard : ℝ) +
        (2 * ((1 : ℕ) : ℝ) + 1) * (rLoopCount (G.deleteVerts X) 1 : ℝ) +
        (2 * (((1 : ℕ) : ℝ) + 2) / 3 + 1) * (heavyOneVertexCount (G.deleteVerts X) 1 : ℝ) +
        (((1 : ℕ) : ℝ) + 2) * (rPlusOneEdgeCount (G.deleteVerts X) 1 : ℝ) +
        (2 * (((1 : ℕ) : ℝ) + 2) / 3 + 1) * (heavyTwoVertexCount (G.deleteVerts X) 1 : ℝ)) := by
  intro G X
  obtain ⟨hF, ht2⟩ := rPlusOne_deleteVerts_zero_spec
  refine ⟨isReduced_rPlusOne, fun _ _ ↦ Set.mem_univ _, hF, ?_⟩
  have hV : (V(G).ncard : ℝ) = 5 := by
    rw [ncard_vertexSet_finMultigraph]
    norm_num
  have hE : (E(G).ncard : ℝ) = 8 := by
    rw [ncard_edgeSet_finMultigraph]
    norm_num
  have ht2R : (rPlusOneEdgeCount (G.deleteVerts X) 1 : ℝ) = 2 := by
    rw [ht2]
    norm_num
  have ht1 : (0 : ℝ) ≤ rLoopCount (G.deleteVerts X) 1 := Nat.cast_nonneg _
  have ht1' : (0 : ℝ) ≤ heavyOneVertexCount (G.deleteVerts X) 1 := Nat.cast_nonneg _
  have ht2' : (0 : ℝ) ≤ heavyTwoVertexCount (G.deleteVerts X) 1 := Nat.cast_nonneg _
  rw [hV, hE, ht2R]
  linarith

/-- **Counterexample to Lemma 3 Statement 2 (`t'₂` term, `arXiv:2011.12500v1`, line 305)**:
on the reduced instance `(finMultigraph heavyTwoEnds, 4, 1)` (`n = 5, m = 12`) with deletion set
`X = {0}` leaving two heavy `2`-vertex components (`t'₂ = 2`), `2m = 24 < 25 = 3n + 5t'₂`. -/
theorem errata_lemma3_part2_t2_prime :
    let G := finMultigraph heavyTwoEnds
    let X : Set (Fin 5) := {0}
    IsReduced G 4 1 ∧ X ⊆ V(G) ∧ IsRPseudoforest 4 (G.deleteVerts X) ∧
      ¬ (2 * (E(G).ncard : ℝ) ≥
        3 * (V(G).ncard : ℝ) +
        (2 * ((4 : ℕ) : ℝ) + 1) * (rLoopCount (G.deleteVerts X) 4 : ℝ) +
        (2 * (((4 : ℕ) : ℝ) + 2) / 3 + 1) * (heavyOneVertexCount (G.deleteVerts X) 4 : ℝ) +
        (((4 : ℕ) : ℝ) + 2) * (rPlusOneEdgeCount (G.deleteVerts X) 4 : ℝ) +
        (2 * (((4 : ℕ) : ℝ) + 2) / 3 + 1) * (heavyTwoVertexCount (G.deleteVerts X) 4 : ℝ)) := by
  intro G X
  obtain ⟨hF, ht2'⟩ := heavyTwo_deleteVerts_zero_spec
  refine ⟨isReduced_heavyTwo, fun _ _ ↦ Set.mem_univ _, hF, ?_⟩
  have hV : (V(G).ncard : ℝ) = 5 := by
    rw [ncard_vertexSet_finMultigraph]
    norm_num
  have hE : (E(G).ncard : ℝ) = 12 := by
    rw [ncard_edgeSet_finMultigraph]
    norm_num
  have ht2'R : (heavyTwoVertexCount (G.deleteVerts X) 4 : ℝ) = 2 := by
    rw [ht2']
    norm_num
  have ht1 : (0 : ℝ) ≤ rLoopCount (G.deleteVerts X) 4 := Nat.cast_nonneg _
  have ht1' : (0 : ℝ) ≤ heavyOneVertexCount (G.deleteVerts X) 4 := Nat.cast_nonneg _
  have ht2 : (0 : ℝ) ≤ rPlusOneEdgeCount (G.deleteVerts X) 4 := Nat.cast_nonneg _
  rw [hV, hE, ht2'R]
  linarith

end Lemma3Counterexamples

section Lemma5AndAlgorithmCounterexamples

/-- **Counterexample to Lemma 4 (line 375) and Equation `(4)`
(line 391) of `arXiv:2011.12500v1`**:
on the reduced instance `(starRLoopGraph 26 51, 26, 1)` (`n = 52 > 51 * 1`), `X = {none}` is a
valid `26`-pseudoforest deletion set of size `1`, yet for every top-`10` degree subset `S`,
`X ∩ S = ∅` (refuting Lemma 4) and `∑ v ∈ V(G) \ S, (d(v) - 260) < ∑ v ∈ X, (d(v) - 260)`
(refuting Equation `(4)` for `c = 10r = 260`). -/
theorem errata_lemma5_and_ineq3 :
    let G := starRLoopGraph 26 51
    let X : Set (Option (Fin 51)) := {none}
    IsReduced G 26 1 ∧
      51 * 1 < V(G).ncard ∧
      IsRPseudoforestDeletionSet G 26 1 X ∧
      ∀ S : Finset (Option (Fin 51)),
        IsTopDegreeSubset G (10 * 1) (S : Set (Option (Fin 51))) →
          (X ∩ (S : Set (Option (Fin 51))) = ∅) ∧
          ¬ (∑ v ∈ Finset.univ \ S, ((G.degree v : ℝ) - 10 * 26) ≥
            ∑ v ∈ ({none} : Finset (Option (Fin 51))), ((G.degree v : ℝ) - 10 * 26)) := by
  intro G X
  have hred : IsReduced G 26 1 := isReduced_starRLoopGraph (by omega) (by omega)
  have hV51 : 51 * 1 < V(G).ncard := by
    rw [ncard_vertexSet_starRLoopGraph]
    omega
  have hX : IsRPseudoforestDeletionSet G 26 1 X :=
    isRPseudoforestDeletionSet_starRLoop_none 26 51
  refine ⟨hred, hV51, hX, fun S hS ↦ ?_⟩
  have hnoneS : none ∉ (S : Set (Option (Fin 51))) :=
    not_mem_topDegreeSubset_none (by omega) (by omega) hS
  have hinter : X ∩ (S : Set (Option (Fin 51))) = ∅ := by
    ext x
    simp only [X, mem_inter_iff, mem_singleton_iff, Finset.mem_coe, mem_empty_iff_false,
      iff_false, not_and]
    rintro rfl
    exact hnoneS
  refine ⟨hinter, ?_⟩
  have hdeg_le : ∀ v ∈ Finset.univ \ S, ((G.degree v : ℝ) - 10 * 26) ≤ -207 := by
    intro v _
    cases v with
    | none =>
      rw [degree_starRLoopGraph_none]
      norm_num
    | some i =>
      rw [degree_starRLoopGraph_some]
      norm_num
  have hsum_le : ∑ v ∈ Finset.univ \ S, ((G.degree v : ℝ) - 10 * 26) ≤
      ∑ _v ∈ Finset.univ \ S, (-207 : ℝ) :=
    Finset.sum_le_sum hdeg_le
  have hScard : S.card = 10 := by
    rw [← Set.ncard_coe_finset, hS.2.2.1, ncard_vertexSet_starRLoopGraph]
    omega
  have hdiff_card : (Finset.univ \ S).card = 42 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin, hScard]
  rw [Finset.sum_const, hdiff_card, nsmul_eq_mul] at hsum_le
  have hmul : ((42 : ℕ) : ℝ) * (-207 : ℝ) = -8694 := by norm_num
  rw [hmul] at hsum_le
  have hrhs : ∑ v ∈ ({none} : Finset (Option (Fin 51))), ((G.degree v : ℝ) - 10 * 26) = -209 := by
    rw [Finset.sum_singleton, degree_starRLoopGraph_none]
    norm_num
  linarith

/-- **Counterexample to Algorithm 1 Step 4 (lines 440–442, invalidating the preprint's proof of
Theorem 1 at lines 445–447) of `arXiv:2011.12500v1`**:
on the reduced yes-instance `(starRLoopGraph 26 51, 26, 1)` (`n = 52 > 51 * 1`),
`IsYesInstance G 26 1` holds, yet for every top-`10` degree subset `S` and every vertex `u ∈ S`,
`(G.deleteVerts {u}, 26, 0)` is a no-instance, so every recursive branch explored by Step 4 of
Algorithm 1 fails. -/
theorem errata_algorithm1_step4 :
    let G := starRLoopGraph 26 51
    IsReduced G 26 1 ∧
      51 * 1 < V(G).ncard ∧
      IsYesInstance G 26 1 ∧
      ∀ S : Finset (Option (Fin 51)),
        IsTopDegreeSubset G (10 * 1) (S : Set (Option (Fin 51))) →
          ∀ u ∈ S, ¬ IsYesInstance (G.deleteVerts {u}) 26 0 := by
  intro G
  refine ⟨isReduced_starRLoopGraph (by omega) (by omega),
    by rw [ncard_vertexSet_starRLoopGraph]; omega,
    isYesInstance_of_deletionSet (isRPseudoforestDeletionSet_starRLoop_none 26 51),
    fun S hS u huS ↦ ?_⟩
  have hnoneS : none ∉ (S : Set (Option (Fin 51))) :=
    not_mem_topDegreeSubset_none (by omega) (by omega) hS
  cases u with
  | none => exact False.elim (hnoneS huS)
  | some i => exact not_isYesInstance_deleteVerts_some_zero (by omega) (by omega) i

end Lemma5AndAlgorithmCounterexamples

end Papers.arxiv_2011_12500
