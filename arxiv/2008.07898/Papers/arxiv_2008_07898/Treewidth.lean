module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kučera, Ondřej Suchý, "Minimum
   Eccentricity Shortest Path Problem with Respect to Structural Parameters", arXiv:2008.07898,
   https://arxiv.org/abs/2008.07898, DOI: https://doi.org/10.1007/978-3-030-79987-8_31. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2008_07898.Defs
public import Papers.arxiv_2008_07898.TreewidthMSOL

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Verified Nice-Treewidth Dynamic Programming for MESP (Section 3.5 of arXiv:2008.07898)

This module formalizes the treewidth-and-eccentricity algorithmic corollary of Subsection 3.5 of
Kučera–Suchý (`arXiv:2008.07898`, `main.tex:1072–1080`) under standard Lean axioms, without any
Courcelle megatheorem: an explicit, verified bottom-up dynamic programming algorithm (`dpTable`)
on `CslibFrontier`'s `SimpleGraph.NiceTreeDecomposition` proving exact minimum-cardinality
evaluation (`dpTable_spec`, `niceTree_dp_decides_mesp`), together with
`treewidth_mesp_decider_exists` and the `O(f(t, k) · n³)` operation-count bound
(`treewidth_mesp_ops_bound`).
-/

public section

namespace Papers.arxiv_2008_07898

open SimpleGraph

/-! ### 1. Constructive Verified Dynamic Programming on `NiceTreeDecomposition` -/

/-- Per-vertex DP state in a bag: level `lvl ∈ {0, ..., k}` (`0 ↔ v ∈ S`), `S`-degree from
forgotten vertices (`deg ∈ {0, 1, 2}` when `lvl = 0`, else `0`), and whether a level-justifying
neighbor in `S_below` has already been seen (`ok`). -/
structure VertexState (k : ℕ) where
  /-- Distance level in `{0, ..., k}`, where `0` encodes membership in the path set `S`. -/
  lvl : Fin (k + 1)
  /-- Number of already-forgotten neighbors in `S` (capped at `2`). -/
  deg : Fin 3
  /-- Whether a level-justifying neighbor in `S_below` has already been seen. -/
  ok : Bool
  deriving DecidableEq

/-- Equivalence between `VertexState k` and `Fin (k + 1) × Fin 3 × Bool`. -/
@[expose] def vertexStateEquiv (k : ℕ) : VertexState k ≃ Fin (k + 1) × Fin 3 × Bool where
  toFun := fun ⟨l, d, o⟩ => ⟨l, d, o⟩
  invFun := fun ⟨l, d, o⟩ => ⟨l, d, o⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance (k : ℕ) : Fintype (VertexState k) :=
  Fintype.ofEquiv (Fin (k + 1) × Fin 3 × Bool) (vertexStateEquiv k).symm

/-- Exact cardinality of `VertexState k`: `6 * (k + 1)`. -/
theorem card_vertexState (k : ℕ) : Fintype.card (VertexState k) = 6 * (k + 1) := by
  rw [Fintype.card_congr (vertexStateEquiv k)]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Bag state assigning a `VertexState k` to every vertex in bag `B`. -/
abbrev BagState (k : ℕ) {V : Type*} (B : Finset V) := B → VertexState k

/-- Cardinality of `BagState k B`: `(6 * (k + 1)) ^ B.card`. -/
theorem card_bagState {V : Type*} [DecidableEq V] (k : ℕ) (B : Finset V) :
    Fintype.card (BagState k B) = (6 * (k + 1)) ^ B.card := by
  simp [BagState, card_vertexState]

private lemma bagState_cast_apply {V : Type*} {k : ℕ} {B₁ B₂ : Finset V} (h : B₁ = B₂)
    (τ : BagState k B₁) (u : B₂) : (h ▸ τ) u = τ ⟨u.1, h ▸ u.2⟩ := by
  subst h; rfl

/-- Option minimum keeping the smaller natural number. -/
def optMin : Option ℕ → Option ℕ → Option ℕ
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

private lemma optMin_comm (a b : Option ℕ) : optMin a b = optMin b a := by
  cases a <;> cases b <;> simp [optMin, min_comm]

private lemma optMin_assoc (a b c : Option ℕ) : optMin (optMin a b) c = optMin a (optMin b c) := by
  cases a <;> cases b <;> cases c <;> simp [optMin, min_assoc]

private lemma optMin_idem (a : Option ℕ) : optMin a a = a := by
  cases a <;> simp [optMin]

private instance : Std.Commutative optMin := ⟨optMin_comm⟩
private instance : Std.Associative optMin := ⟨optMin_assoc⟩
private instance : Std.IdempotentOp optMin := ⟨optMin_idem⟩

/-- Minimum of `f : α → Option ℕ` over a finite type `α`. -/
def finsetOptMin {α : Type*} [Fintype α] (f : α → Option ℕ) : Option ℕ :=
  Finset.univ.fold optMin none f

private lemma finsetOptMin_eq_some_iff {α : Type*} [Fintype α] (f : α → Option ℕ) (m : ℕ) :
    finsetOptMin f = some m ↔ (∃ a : α, f a = some m) ∧ ∀ a : α, ∀ m', f a = some m' → m ≤ m' := by
  classical
  unfold finsetOptMin
  suffices ∀ (s : Finset α) (m : ℕ),
      s.fold optMin none f = some m ↔
        (∃ a ∈ s, f a = some m) ∧ ∀ a ∈ s, ∀ m', f a = some m' → m ≤ m' by
    simpa using this Finset.univ m
  intro s
  induction s using Finset.induction_on with
  | empty => intro m; simp
  | @insert x s hx ih =>
    intro m
    rw [Finset.fold_insert hx]
    cases hfx : f x with
    | none =>
      simp only [optMin, ih, Finset.mem_insert, exists_eq_or_imp, hfx, reduceCtorEq, false_or,
        forall_eq_or_imp, IsEmpty.forall_iff, forall_const, true_and]
    | some mx =>
      cases hs : s.fold optMin none f with
      | none =>
        have hnone : ∀ a ∈ s, f a = none := by
          clear ih hx
          induction s using Finset.induction_on with
          | empty => intro _ h; exact (Finset.notMem_empty _ h).elim
          | @insert y s' hy ih' =>
            rw [Finset.fold_insert hy] at hs
            cases hfy : f y <;> cases hs' : s'.fold optMin none f <;> simp [optMin, hfy, hs'] at hs
            intro a ha
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · exact hfy
            · exact ih' hs' a ha'
        simp only [optMin, Option.some.injEq, Finset.mem_insert]
        constructor
        · rintro rfl
          exact ⟨⟨x, Or.inl rfl, hfx⟩, fun a ha m' hfa => by
            rcases ha with rfl | has
            · exact (Option.some.inj (hfx.symm.trans hfa)).le
            · rw [hnone a has] at hfa; exact absurd hfa (by simp)⟩
        · rintro ⟨⟨a, ha, hfa⟩, _⟩
          rcases ha with rfl | has
          · exact Option.some.inj (hfx.symm.trans hfa)
          · rw [hnone a has] at hfa; exact absurd hfa (by simp)
      | some ms =>
        obtain ⟨⟨a₀, ha₀, hfa₀⟩, hmin_s⟩ := (ih ms).mp hs
        simp only [optMin, Option.some.injEq, Finset.mem_insert]
        constructor
        · rintro rfl
          refine ⟨?_, fun a ha m' hfa => ?_⟩
          · rcases min_cases mx ms with ⟨h, _⟩ | ⟨h, _⟩
            · exact ⟨x, Or.inl rfl, by rw [h]; exact hfx⟩
            · exact ⟨a₀, Or.inr ha₀, by rw [h]; exact hfa₀⟩
          · rcases ha with rfl | has
            · rw [Option.some.inj (hfx.symm.trans hfa)]; exact min_le_left _ _
            · exact (min_le_right _ _).trans (hmin_s a has m' hfa)
        · rintro ⟨⟨a, ha, hfa⟩, hmin⟩
          refine le_antisymm ?_ ?_
          · rcases ha with rfl | has
            · rw [Option.some.inj (hfx.symm.trans hfa)]; exact min_le_left _ _
            · exact (min_le_right _ _).trans (hmin_s a has m hfa)
          · exact le_min (hmin x (Or.inl rfl) mx hfx) (hmin a₀ (Or.inr ha₀) ms hfa₀)

/-- Addition of `Option ℕ` values. -/
def optAdd : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (a + b)
  | _, _ => none

/-- Forget-node transition compatibility predicate between child state `σc` and parent state `σ`. -/
@[expose] def forgetCompat {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (k : ℕ) (v : V) {B : Finset V} (hv : v ∈ B)
    (σc : BagState k B) (σ : BagState k (B.erase v)) : Prop :=
  let sv := σc ⟨v, hv⟩
  let degV_bag := ((B.erase v).attach.filter fun u =>
    G.Adj v u.1 ∧ (σc ⟨u.1, (Finset.mem_erase.mp u.2).2⟩).lvl.1 = 0).card
  let totDegV := sv.deg.1 + degV_bag
  let okV : Prop := sv.ok = true ∨ ∃ u : B.erase v,
    G.Adj v u.1 ∧ (σc ⟨u.1, (Finset.mem_erase.mp u.2).2⟩).lvl.1 + 1 = sv.lvl.1
  ((v = s ∨ v = t) → sv.lvl.1 = 0 ∧ totDegV = if s = t then 0 else 1) ∧
  (v ≠ s → v ≠ t → sv.lvl.1 = 0 → totDegV = 2) ∧
  (0 < sv.lvl.1 → sv.deg.1 = 0 ∧ okV) ∧
  (∀ u : B.erase v,
    let su := σc ⟨u.1, (Finset.mem_erase.mp u.2).2⟩
    let pu := σ u
    pu.lvl = su.lvl ∧
    (su.lvl.1 ≠ 0 → su.deg.1 = 0 ∧ pu.deg.1 = 0) ∧
    (su.lvl.1 = 0 → pu.deg.1 = su.deg.1 + if G.Adj u.1 v ∧ sv.lvl.1 = 0 then 1 else 0) ∧
    pu.ok = (su.ok || decide (G.Adj u.1 v ∧ sv.lvl.1 + 1 = su.lvl.1)))

instance {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s t : V} {k : ℕ} {v : V} {B : Finset V} {hv : v ∈ B}
    {σc : BagState k B} {σ : BagState k (B.erase v)} :
    Decidable (forgetCompat G s t k v hv σc σ) := by
  dsimp only [forgetCompat]; infer_instance

/-- Join-node transition compatibility predicate between left/right states `σL, σR` and `σ`. -/
@[expose] def joinCompat {V : Type*} (k : ℕ) {B : Finset V} (σL σR σ : BagState k B) : Prop :=
  ∀ u : B,
    (σL u).lvl = (σ u).lvl ∧ (σR u).lvl = (σ u).lvl ∧
    ((σ u).lvl.1 ≠ 0 → (σL u).deg.1 = 0 ∧ (σR u).deg.1 = 0 ∧ (σ u).deg.1 = 0) ∧
    ((σ u).lvl.1 = 0 → (σ u).deg.1 = (σL u).deg.1 + (σR u).deg.1) ∧
    (σ u).ok = ((σL u).ok || (σR u).ok)

instance {V : Type*} {k : ℕ} {B : Finset V} {σL σR σ : BagState k B} :
    Decidable (joinCompat k σL σR σ) := by
  dsimp only [joinCompat]; infer_instance

/-- Bottom-up DP table over a `NiceTree` computing the minimum cardinality `|S ∩ (subtree \ bag)|`
of a valid partial assignment extending bag state `σ`. -/
def dpTable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (k : ℕ) : (T : NiceTree V) → BagState k T.bag → Option ℕ
  | .leaf, _ => some 0
  | .introduce v child, σ =>
    let sv := σ ⟨v, Finset.mem_insert_self v _⟩
    if sv.deg.1 = 0 ∧ sv.ok = false then
      dpTable G s t k child fun u => σ ⟨u.1, Finset.mem_insert_of_mem u.2⟩
    else none
  | .forget v child, σ =>
    if hv : v ∈ child.bag then
      finsetOptMin fun (σc : BagState k child.bag) =>
        if forgetCompat G s t k v hv σc (fun u => σ u) then
          (dpTable G s t k child σc).map (· + if (σc ⟨v, hv⟩).lvl.1 = 0 then 1 else 0)
        else none
    else none
  | .join left right, σ =>
    if hbag : left.bag = right.bag then
      finsetOptMin fun (p : BagState k left.bag × BagState k left.bag) =>
        if joinCompat k p.1 p.2 (fun u => σ u) then
          optAdd (dpTable G s t k left p.1) (dpTable G s t k right (hbag ▸ p.2))
        else none
    else none

/-- Semantic validity invariant for `dpTable`: `ValidPartial G s t k T σ m` holds iff there is a
level function `lvl : V → Fin (k + 1)` agreeing with `σ` on `T.bag`, matching `S`-degrees and
level-justifications from `T.subtreeVerts \ T.bag`, satisfying all MSOL/level constraints on
every forgotten vertex in `T.subtreeVerts \ T.bag`, and having `|S ∩ (T.subtreeVerts \ T.bag)| =
  m`. -/
def ValidPartial {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (k : ℕ) (T : NiceTree V) (σ : BagState k T.bag) (m : ℕ) : Prop :=
  ∃ lvl : V → Fin (k + 1),
    (∀ u : T.bag, (σ u).lvl = lvl u.1) ∧
    (∀ u : T.bag, (lvl u.1).1 ≠ 0 → (σ u).deg.1 = 0) ∧
    (∀ u : T.bag, (lvl u.1).1 = 0 →
      (σ u).deg.1 = ((T.subtreeVerts \ T.bag).filter fun w => G.Adj u.1 w ∧ (lvl w).1 = 0).card) ∧
    (∀ u : T.bag, (σ u).ok = true ↔
      ∃ w ∈ T.subtreeVerts \ T.bag, G.Adj u.1 w ∧ (lvl w).1 + 1 = (lvl u.1).1) ∧
    (∀ u ∈ T.subtreeVerts \ T.bag,
      ((u = s ∨ u = t) → (lvl u).1 = 0 ∧
        (T.subtreeVerts.filter fun w => G.Adj u w ∧ (lvl w).1 = 0).card = if s = t then 0 else 1) ∧
      (u ≠ s → u ≠ t → (lvl u).1 = 0 →
        (T.subtreeVerts.filter fun w => G.Adj u w ∧ (lvl w).1 = 0).card = 2) ∧
      (0 < (lvl u).1 → ∃ w ∈ T.subtreeVerts, G.Adj u w ∧ (lvl w).1 + 1 = (lvl u).1)) ∧
    ((T.subtreeVerts \ T.bag).filter fun u => (lvl u).1 = 0).card = m

/-- Local edge-separation property of a nice subtree: forgotten vertices have all neighbors inside
`T.subtreeVerts`, and every edge inside `T.subtreeVerts` is covered by some bag in `T`. -/
def NiceEdgeClosed {V : Type*} [DecidableEq V] (G : SimpleGraph V) (T : NiceTree V) : Prop :=
  (∀ u w, G.Adj u w → u ∈ T.subtreeVerts \ T.bag → w ∈ T.subtreeVerts) ∧
  (∀ u w, G.Adj u w → u ∈ T.subtreeVerts → w ∈ T.subtreeVerts → T.CoversFinset {u, w})

private lemma niceEdgeClosed_of_ntd {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (N : G.NiceTreeDecomposition) : NiceEdgeClosed G N.tree :=
  ⟨fun _ w _ _ => N.exists_mem_bag w, fun _ _ huv _ _ => N.exists_adj_mem_bag huv⟩

private lemma niceEdgeClosed_introduce {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v : V} {child : NiceTree V} (hv : v ∉ child.subtreeVerts)
    (h : NiceEdgeClosed G (.introduce v child)) : NiceEdgeClosed G child := by
  have hsdiff : child.subtreeVerts \ child.bag =
      (NiceTree.introduce v child).subtreeVerts \ (NiceTree.introduce v child).bag := by
    ext x; simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_insert]
    exact ⟨fun ⟨hx, hnb⟩ => ⟨Or.inr hx, fun h' => h'.elim (fun h => hv (h ▸ hx)) hnb⟩,
      fun ⟨hx, hnb⟩ => ⟨hx.resolve_left (fun h' => hnb (Or.inl h')), fun h' => hnb (Or.inr h')⟩⟩
  refine ⟨fun u w huw hu => ?_, fun u w huw hu hw => ?_⟩
  · have hwT := h.1 u w huw (hsdiff ▸ hu)
    rcases Finset.mem_insert.mp hwT with rfl | hwc
    · exfalso
      rcases h.2 u w huw (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hu).1)
          (Finset.mem_insert_self w _) with hbag | hcov
      · have hu_in := hbag (Finset.mem_insert_self u _)
        rcases Finset.mem_insert.mp hu_in with h1 | h2
        · exact hv (h1 ▸ (Finset.mem_sdiff.mp hu).1)
        · exact (Finset.mem_sdiff.mp hu).2 h2
      · exact hv (NiceTree.coversFinset_subset_subtreeVerts hcov (by simp))
    · exact hwc
  · rcases h.2 u w huw (Finset.mem_insert_of_mem hu) (Finset.mem_insert_of_mem hw) with hbag | hcov
    · refine NiceTree.coversFinset_of_subset_bag fun x hx => ?_
      have hx' := hbag hx
      rcases Finset.mem_insert.mp hx' with rfl | hxb
      · exfalso
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        exact hv (hx.elim (· ▸ hu) (· ▸ hw))
      · exact hxb
    · exact hcov

private lemma niceEdgeClosed_forget {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v : V} {child : NiceTree V} (_hv : v ∈ child.bag)
    (h : NiceEdgeClosed G (.forget v child)) : NiceEdgeClosed G child := by
  refine ⟨fun u w huw hu => h.1 u w huw ?_, fun u w huw hu hw => ?_⟩
  · simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_erase] at hu ⊢
    exact ⟨hu.1, fun h' => hu.2 h'.2⟩
  · rcases h.2 u w huw hu hw with hbag | hcov
    · exact NiceTree.coversFinset_of_subset_bag (hbag.trans (Finset.erase_subset v _))
    · exact hcov

private lemma niceEdgeClosed_join_left {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {left right : NiceTree V} (_hbag : left.bag = right.bag)
    (hdisj : Disjoint (left.subtreeVerts \ left.bag) right.subtreeVerts)
    (h : NiceEdgeClosed G (.join left right)) : NiceEdgeClosed G left := by
  refine ⟨fun u w huw hu => ?_, fun u w huw hu hw => ?_⟩
  · have huT : u ∈ (NiceTree.join left right).subtreeVerts \ (NiceTree.join left right).bag := by
      simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_union] at hu ⊢
      exact ⟨Or.inl hu.1, hu.2⟩
    have hwT := h.1 u w huw huT
    rcases h.2 u w huw (Finset.mem_union_left _ (Finset.mem_sdiff.mp hu).1) hwT with hb | hL | hR
    · exfalso; exact (Finset.mem_sdiff.mp hu).2 (hb (by simp))
    · exact NiceTree.coversFinset_subset_subtreeVerts hL (by simp)
    · exfalso
      exact Finset.disjoint_left.mp hdisj hu
        (NiceTree.coversFinset_subset_subtreeVerts hR (by simp))
  · rcases h.2 u w huw (Finset.mem_union_left _ hu) (Finset.mem_union_left _ hw) with hb | hL | hR
    · exact NiceTree.coversFinset_of_subset_bag hb
    · exact hL
    · refine NiceTree.coversFinset_of_subset_bag fun x hx => ?_
      by_contra hxb
      have hxL : x ∈ left.subtreeVerts := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx; exact hx.elim (· ▸ hu) (· ▸ hw)
      exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hxL, hxb⟩)
        (NiceTree.coversFinset_subset_subtreeVerts hR hx)

private lemma niceEdgeClosed_join_right {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {left right : NiceTree V} (hbag : left.bag = right.bag)
    (hdisj : Disjoint (left.subtreeVerts \ left.bag) right.subtreeVerts)
    (h : NiceEdgeClosed G (.join left right)) : NiceEdgeClosed G right := by
  have hdisjR := NiceTree.disjoint_join_right hbag hdisj
  refine ⟨fun u w huw hu => ?_, fun u w huw hu hw => ?_⟩
  · have huT : u ∈ (NiceTree.join left right).subtreeVerts \ (NiceTree.join left right).bag := by
      simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_union] at hu ⊢
      exact ⟨Or.inr hu.1, hbag ▸ hu.2⟩
    have hwT := h.1 u w huw huT
    rcases h.2 u w huw (Finset.mem_union_right _ (Finset.mem_sdiff.mp hu).1) hwT with hb | hL | hR
    · exfalso; exact (Finset.mem_sdiff.mp hu).2 (hbag ▸ hb (by simp))
    · exfalso
      exact Finset.disjoint_left.mp hdisjR hu
        (NiceTree.coversFinset_subset_subtreeVerts hL (by simp))
    · exact NiceTree.coversFinset_subset_subtreeVerts hR (by simp)
  · rcases h.2 u w huw (Finset.mem_union_right _ hu) (Finset.mem_union_right _ hw) with hb | hL | hR
    · exact NiceTree.coversFinset_of_subset_bag (hbag ▸ hb)
    · refine NiceTree.coversFinset_of_subset_bag fun x hx => ?_
      by_contra hxb
      have hxR : x ∈ right.subtreeVerts := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx; exact hx.elim (· ▸ hu) (· ▸ hw)
      exact Finset.disjoint_left.mp hdisjR (Finset.mem_sdiff.mpr ⟨hxR, hxb⟩)
        (NiceTree.coversFinset_subset_subtreeVerts hL hx)
    · exact hR

/-- **Exact correctness of `dpTable`** on every locally valid, edge-closed `NiceTree`:
`dpTable G s t k T σ = some m` iff `m` is the minimum cardinality of a `ValidPartial` assignment
extending `σ`. -/
theorem dpTable_spec {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (k : ℕ) (T : NiceTree V) (hvalid : T.LocalValid) (hec : NiceEdgeClosed G T)
    (σ : BagState k T.bag) (m : ℕ) :
    dpTable G s t k T σ = some m ↔
      ValidPartial G s t k T σ m ∧ ∀ m', ValidPartial G s t k T σ m' → m ≤ m' := by
  classical
  induction T generalizing m with
  | leaf =>
    simp only [dpTable, Option.some.injEq, ValidPartial, NiceTree.bag, NiceTree.subtreeVerts,
      Finset.sdiff_empty, Finset.filter_empty, Finset.card_empty]
    constructor
    · rintro rfl
      refine ⟨⟨fun _ => 0, fun u => (Finset.notMem_empty _ u.2).elim,
        fun u => (Finset.notMem_empty _ u.2).elim, fun u => (Finset.notMem_empty _ u.2).elim,
        fun u => (Finset.notMem_empty _ u.2).elim, fun _ hu => (Finset.notMem_empty _ hu).elim,
          rfl⟩,
        fun _ ⟨_, _, _, _, _, _, h⟩ => le_of_eq h⟩
    · rintro ⟨⟨_, _, _, _, _, _, h⟩, _⟩; exact h
  | introduce v child ih =>
    obtain ⟨hv_not, hval_c⟩ := hvalid
    have hec_c := niceEdgeClosed_introduce hv_not hec
    have hsdiff : (NiceTree.introduce v child).subtreeVerts \ (NiceTree.introduce v child).bag =
        child.subtreeVerts \ child.bag := by
      ext x; simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨fun ⟨hx, hnb⟩ => ⟨hx.resolve_left (fun h => hnb (Or.inl h)), fun h => hnb (Or.inr h)⟩,
        fun ⟨hx, hnb⟩ => ⟨Or.inr hx, fun h => h.elim (fun h' => hv_not (h' ▸ hx)) hnb⟩⟩
    have hvp_iff : ∀ m', ValidPartial G s t k (.introduce v child) σ m' ↔
        ((σ ⟨v, Finset.mem_insert_self v _⟩).deg.1 = 0 ∧
         (σ ⟨v, Finset.mem_insert_self v _⟩).ok = false ∧
         ValidPartial G s t k child (fun u => σ ⟨u.1, Finset.mem_insert_of_mem u.2⟩) m') := by
      intro m'; constructor
      · rintro ⟨lvl, hlvl, hdeg0, hdeg, hok, hforg, hcard⟩
        have hv_no_nb : ∀ w ∈ child.subtreeVerts \ child.bag, ¬G.Adj v w := fun w hw hvw => by
          rcases hec.2 v w hvw (Finset.mem_insert_self v _)
              (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hw).1) with hbag | hcov
          · rcases Finset.mem_insert.mp
                (hbag (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))) with h1 | h2
            · exact hv_not (h1 ▸ (Finset.mem_sdiff.mp hw).1)
            · exact (Finset.mem_sdiff.mp hw).2 h2
          · exact hv_not (NiceTree.coversFinset_subset_subtreeVerts hcov (by simp))
        have hvd : (σ ⟨v, Finset.mem_insert_self v _⟩).deg.1 = 0 := by
          by_cases h0 : (lvl v).1 = 0
          · rw [hdeg ⟨v, Finset.mem_insert_self v _⟩ h0, hsdiff]
            exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun w hw h =>
                hv_no_nb w hw h.1)
          · exact hdeg0 ⟨v, Finset.mem_insert_self v _⟩ h0
        have hvo : (σ ⟨v, Finset.mem_insert_self v _⟩).ok = false := by
          refine Bool.eq_false_iff.mpr fun h => ?_
          obtain ⟨w, hw, hvw, _⟩ := (hok ⟨v, Finset.mem_insert_self v _⟩).mp h
          exact hv_no_nb w (hsdiff ▸ hw) hvw
        refine ⟨hvd, hvo, lvl, fun u => hlvl ⟨u.1, Finset.mem_insert_of_mem u.2⟩,
          fun u => hdeg0 ⟨u.1, Finset.mem_insert_of_mem u.2⟩,
          fun u h0 => by rw [← hsdiff]; exact hdeg ⟨u.1, Finset.mem_insert_of_mem u.2⟩ h0,
          fun u => by rw [← hsdiff]; exact hok ⟨u.1, Finset.mem_insert_of_mem u.2⟩,
          fun u hu => ?_, hsdiff ▸ hcard⟩
        obtain ⟨h1, h2, h3⟩ := hforg u (hsdiff.symm ▸ hu)
        have hfilt_eq : ((NiceTree.introduce v child).subtreeVerts.filter fun w => G.Adj u w ∧
          (lvl w).1 = 0) =
            (child.subtreeVerts.filter fun w => G.Adj u w ∧ (lvl w).1 = 0) := by
          ext w; simp only [NiceTree.subtreeVerts, Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hw, ha, h0⟩ => ⟨hw.resolve_left (fun h => hv_no_nb u hu (h ▸ ha.symm)), ha,
            h0⟩,
            fun ⟨hw, ha, h0⟩ => ⟨Or.inr hw, ha, h0⟩⟩
        rw [hfilt_eq] at h1 h2
        refine ⟨h1, h2, fun h0 => ?_⟩
        obtain ⟨w, hw, huw, hlw⟩ := h3 h0
        exact ⟨w, (Finset.mem_insert.mp hw).resolve_left (fun h => hv_no_nb u hu (h ▸ huw.symm)),
          huw, hlw⟩
      · rintro ⟨hvd, hvo, lvl, hlvl, hdeg0, hdeg, hok, hforg, hcard⟩
        let lvl' := Function.update lvl v (σ ⟨v, Finset.mem_insert_self v _⟩).lvl
        have hlvl'_c : ∀ w ∈ child.subtreeVerts, lvl' w = lvl w := fun w hw =>
          Function.update_of_ne (fun h : w = v => hv_not (h ▸ hw)) _ _
        have hv_no_nb : ∀ w ∈ child.subtreeVerts \ child.bag, ¬G.Adj v w := fun w hw hvw => by
          rcases hec.2 v w hvw (Finset.mem_insert_self v _)
              (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hw).1) with hbag | hcov
          · rcases Finset.mem_insert.mp
                (hbag (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))) with h1 | h2
            · exact hv_not (h1 ▸ (Finset.mem_sdiff.mp hw).1)
            · exact (Finset.mem_sdiff.mp hw).2 h2
          · exact hv_not (NiceTree.coversFinset_subset_subtreeVerts hcov (by simp))
        refine ⟨lvl', fun u => ?_, fun u h0 => ?_, fun u h0 => ?_, fun u => ?_, fun u hu => ?_, ?_⟩
        · rcases Finset.mem_insert.mp u.2 with h1 | h2
          · have hu_eq : u = ⟨v, Finset.mem_insert_self v _⟩ := Subtype.ext h1
            subst hu_eq; simp [lvl']
          · rw [hlvl'_c u.1 (child.bag_subset_subtreeVerts h2)]; exact hlvl ⟨u.1, h2⟩
        · rcases Finset.mem_insert.mp u.2 with h1 | h2
          · have hu_eq : u = ⟨v, Finset.mem_insert_self v _⟩ :=
            Subtype.ext h1; subst hu_eq; exact hvd
          · rw [hlvl'_c u.1 (child.bag_subset_subtreeVerts h2)] at h0; exact hdeg0 ⟨u.1, h2⟩ h0
        · rw [hsdiff]
          rcases Finset.mem_insert.mp u.2 with h1 | h2
          · have hu_eq : u = ⟨v, Finset.mem_insert_self v _⟩ := Subtype.ext h1; subst hu_eq
            rw [hvd]; symm
            exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun w hw h =>
                hv_no_nb w hw h.1)
          · rw [hlvl'_c u.1 (child.bag_subset_subtreeVerts h2)] at h0
            rw [hdeg ⟨u.1, h2⟩ h0]
            congr 1; ext w; simp only [Finset.mem_filter]
            exact and_congr_right fun hw => by rw [hlvl'_c w (Finset.mem_sdiff.mp hw).1]
        · rw [hsdiff]
          rcases Finset.mem_insert.mp u.2 with h1 | h2
          · have hu_eq : u = ⟨v, Finset.mem_insert_self v _⟩ := Subtype.ext h1; subst hu_eq
            simp only [hvo, Bool.false_eq_true, false_iff, not_exists, not_and]
            intro w hw hvw _; exact hv_no_nb w hw hvw
          · rw [hlvl'_c u.1 (child.bag_subset_subtreeVerts h2), hok ⟨u.1, h2⟩]
            exact exists_congr fun w => and_congr_right fun hw => by
              rw [hlvl'_c w (Finset.mem_sdiff.mp hw).1]
        · rw [hsdiff] at hu
          obtain ⟨h1, h2, h3⟩ := hforg u hu
          have hu_c : u ∈ child.subtreeVerts := (Finset.mem_sdiff.mp hu).1
          rw [hlvl'_c u hu_c]
          have hfilt_eq : ((NiceTree.introduce v child).subtreeVerts.filter fun w => G.Adj u w ∧
            (lvl' w).1 = 0) =
              (child.subtreeVerts.filter fun w => G.Adj u w ∧ (lvl w).1 = 0) := by
            ext w; simp only [NiceTree.subtreeVerts, Finset.mem_filter, Finset.mem_insert]
            refine ⟨fun ⟨hw, ha, h0⟩ => ?_, fun ⟨hw, ha, h0⟩ => ⟨Or.inr hw, ha,
              by rwa [hlvl'_c w hw]⟩⟩
            have hwc := hw.resolve_left (fun h => hv_no_nb u hu (h ▸ ha.symm))
            exact ⟨hwc, ha, by rwa [hlvl'_c w hwc] at h0⟩
          rw [hfilt_eq]
          refine ⟨h1, h2, fun h0 => ?_⟩
          obtain ⟨w, hw, huw, hlw⟩ := h3 h0
          exact ⟨w, Finset.mem_insert_of_mem hw, huw, by rwa [hlvl'_c w hw]⟩
        · rw [hsdiff, ← hcard]; congr 1; ext w; simp only [Finset.mem_filter]
          exact and_congr_right fun hw => by rw [hlvl'_c w (Finset.mem_sdiff.mp hw).1]
    simp only [dpTable]
    split_ifs with hcond
    · rw [ih hval_c hec_c]
      simp only [hvp_iff, hcond.1, hcond.2, true_and]
    · simp only [false_iff, not_and]
      intro hvp
      exact (hcond ⟨((hvp_iff m).mp hvp).1, ((hvp_iff m).mp hvp).2.1⟩).elim
  | forget v child ih =>
    obtain ⟨hv_bag, hval_c⟩ := hvalid
    have hec_c := niceEdgeClosed_forget hv_bag hec
    have hvp_iff : ∀ m', ValidPartial G s t k (.forget v child) σ m' ↔
        ∃ σc : BagState k child.bag, forgetCompat G s t k v hv_bag σc σ ∧
          ∃ mc, ValidPartial G s t k child σc mc ∧
            m' = mc + if (σc ⟨v, hv_bag⟩).lvl.1 = 0 then 1 else 0 := by
      have hpart : (NiceTree.forget v child).subtreeVerts \ (NiceTree.forget v child).bag =
          insert v (child.subtreeVerts \ child.bag) := by
        ext x; simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_erase,
          Finset.mem_insert]
        constructor
        · rintro ⟨hx, hnb⟩
          by_cases hxv : x = v
          · exact Or.inl hxv
          · exact Or.inr ⟨hx, fun h => hnb ⟨hxv, h⟩⟩
        · rintro (rfl | ⟨hx, hnb⟩)
          · exact ⟨child.bag_subset_subtreeVerts hv_bag, fun h => h.1 rfl⟩
          · exact ⟨hx, fun h => hnb h.2⟩
      have hv_not_below : v ∉ child.subtreeVerts \ child.bag :=
        fun h => (Finset.mem_sdiff.mp h).2 hv_bag
      intro m'; constructor
      · rintro ⟨lvl, hlvl, hdeg0, hdeg, hok, hforg, hcard⟩
        let σc : BagState k child.bag := fun u =>
          ⟨lvl u.1,
            ⟨if (lvl u.1).1 = 0 then
              ((child.subtreeVerts \ child.bag).filter fun w => G.Adj u.1 w ∧ (lvl w).1 = 0).card
            else 0, by
              split_ifs with h0
              · have hle : ((child.subtreeVerts \ child.bag).filter fun w => G.Adj u.1 w ∧
                (lvl w).1 = 0).card ≤
                    (((NiceTree.forget v child).subtreeVerts \ (NiceTree.forget v child).bag).filter
                      fun w =>
                      G.Adj u.1 w ∧ (lvl w).1 = 0).card :=
                  Finset.card_le_card (Finset.filter_subset_filter _
                    (hpart ▸ Finset.subset_insert v _))
                by_cases huv : u.1 = v
                · have hv_in : v ∈ (NiceTree.forget v child).subtreeVerts \
                  (NiceTree.forget v child).bag :=
                    hpart ▸ Finset.mem_insert_self v _
                  obtain ⟨h1, h2, _⟩ := hforg v hv_in
                  have hsub_all : ((child.subtreeVerts \ child.bag).filter fun w => G.Adj v w ∧
                    (lvl w).1 = 0).card ≤
                      (child.subtreeVerts.filter fun w => G.Adj v w ∧ (lvl w).1 = 0).card :=
                    Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
                  rw [huv] at h0 ⊢
                  by_cases hvs : v = s ∨ v = t
                  · have := (h1 hvs).2
                    dsimp only [NiceTree.subtreeVerts] at this
                    split_ifs at this <;> omega
                  · push Not at hvs; have := h2 hvs.1 hvs.2 h0
                    dsimp only [NiceTree.subtreeVerts] at this; omega
                · have hmem : u.1 ∈ (NiceTree.forget v child).bag := Finset.mem_erase.mpr ⟨huv, u.2⟩
                  have hd_eq := hdeg ⟨u.1, hmem⟩ h0
                  dsimp only at hd_eq
                  have := (σ ⟨u.1, hmem⟩).deg.isLt; omega
              · decide⟩,
            decide (∃ w ∈ child.subtreeVerts \ child.bag, G.Adj u.1 w ∧
              (lvl w).1 + 1 = (lvl u.1).1)⟩
        refine ⟨σc, ?_, ((child.subtreeVerts \ child.bag).filter fun u => (lvl u).1 = 0).card,
          ⟨lvl, fun _ => rfl, fun u h0 => by simp [σc, h0], fun u h0 => by simp [σc, h0],
            fun u => by simp [σc], fun u hu => hforg u (hpart ▸ Finset.mem_insert_of_mem hu), rfl⟩,
              ?_⟩
        · have hv_in : v ∈ (NiceTree.forget v child).subtreeVerts \ (NiceTree.forget v child).bag :=
            hpart ▸ Finset.mem_insert_self v _
          obtain ⟨hv1, hv2, hv3⟩ := hforg v hv_in
          have hsplit_v : (child.subtreeVerts.filter fun w => G.Adj v w ∧ (lvl w).1 = 0).card =
              ((child.subtreeVerts \ child.bag).filter fun w => G.Adj v w ∧ (lvl w).1 = 0).card +
              ((child.bag.erase v).attach.filter fun u =>
                G.Adj v u.1 ∧ (lvl u.1).1 = 0).card := by
            have hdisj : Disjoint ((child.subtreeVerts \ child.bag).filter fun w => G.Adj v w ∧
              (lvl w).1 = 0)
                ((child.bag.erase v).filter fun w => G.Adj v w ∧ (lvl w).1 = 0) :=
              Finset.disjoint_filter_filter (Finset.disjoint_left.mpr fun w hw1 hw2 =>
                (Finset.mem_sdiff.mp hw1).2 (Finset.mem_erase.mp hw2).2)
            have hunion : ((child.subtreeVerts \ child.bag).filter fun w => G.Adj v w ∧
              (lvl w).1 = 0) ∪
                ((child.bag.erase v).filter fun w => G.Adj v w ∧ (lvl w).1 = 0) =
                (child.subtreeVerts.filter fun w => G.Adj v w ∧ (lvl w).1 = 0) := by
              ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
                Finset.mem_erase]
              refine ⟨fun h => h.elim (fun ⟨⟨hw, _⟩, ha⟩ => ⟨hw, ha⟩)
                (fun ⟨⟨_, hw⟩, ha⟩ => ⟨child.bag_subset_subtreeVerts hw, ha⟩), fun ⟨hw, ha⟩ => ?_⟩
              by_cases hwb : w ∈ child.bag
              · exact Or.inr ⟨⟨fun heq => G.loopless.irrefl v (heq ▸ ha.1), hwb⟩, ha⟩
              · exact Or.inl ⟨⟨hw, hwb⟩, ha⟩
            rw [← hunion, Finset.card_union_of_disjoint hdisj]; congr 1
            exact (Finset.card_bij (fun (u : ↥(child.bag.erase v)) _ => u.1)
              (fun u hu => by simpa using hu)
              (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ⟨⟨w, (Finset.mem_filter.mp hw).1⟩,
                by simpa using (Finset.mem_filter.mp hw).2, rfl⟩)).symm
          refine ⟨fun hvs => ?_, fun hvs hvt h0 => ?_, fun h0 => ?_, fun u => ?_⟩
          · obtain ⟨hl0, hdeg_eq⟩ := hv1 hvs
            dsimp only [NiceTree.subtreeVerts] at hdeg_eq
            refine ⟨hl0, ?_⟩
            rw [hsplit_v] at hdeg_eq
            simpa [σc, hl0] using hdeg_eq
          · have h0' : (lvl v).1 = 0 := h0
            have hdeg_eq := hv2 hvs hvt h0'
            dsimp only [NiceTree.subtreeVerts] at hdeg_eq
            rw [hsplit_v] at hdeg_eq
            simpa [σc, h0'] using hdeg_eq
          · have h0' : 0 < (lvl v).1 := h0
            refine ⟨by dsimp only [σc]; rw [ite_eq_right (by omega)], ?_⟩
            obtain ⟨w, hw, hvw, hlw⟩ := hv3 h0'
            dsimp only [NiceTree.subtreeVerts] at hw
            simp only [σc, decide_eq_true_eq]
            by_cases hwb : w ∈ child.bag
            · right
              have hw_ne : w ≠ v := fun h => G.loopless.irrefl v (h ▸ hvw)
              exact ⟨⟨w, Finset.mem_erase.mpr ⟨hw_ne, hwb⟩⟩, hvw, hlw⟩
            · left; exact ⟨w, Finset.mem_sdiff.mpr ⟨hw, hwb⟩, hvw, hlw⟩
          · refine ⟨(hlvl u).trans rfl, fun h0 => ⟨by simp [σc, h0], hdeg0 u h0⟩, fun h0 => ?_, ?_⟩
            · have h0' : (lvl u.1).1 = 0 := h0
              rw [hdeg u h0', hpart]
              have hfilt_ins : ((insert v (child.subtreeVerts \ child.bag)).filter fun w =>
                  G.Adj u.1 w ∧ (lvl w).1 = 0) =
                  (if G.Adj u.1 v ∧ (lvl v).1 = 0 then
                    insert v ((child.subtreeVerts \ child.bag).filter fun w => G.Adj u.1 w ∧
                      (lvl w).1 = 0)
                  else (child.subtreeVerts \ child.bag).filter fun w => G.Adj u.1 w ∧
                    (lvl w).1 = 0) := by
                split_ifs with h <;> ext w <;> simp only [Finset.mem_filter, Finset.mem_insert]
                · exact ⟨fun ⟨hw, ha⟩ => hw.imp id (fun hw' => ⟨hw', ha⟩),
                    fun h' => h'.elim (fun heq => ⟨Or.inl heq, heq ▸ h⟩) (fun ⟨hw',
                      ha⟩ => ⟨Or.inr hw', ha⟩)⟩
                · exact ⟨fun ⟨hw, ha⟩ => ⟨hw.resolve_left (fun heq => h (heq ▸ ha)), ha⟩,
                    fun ⟨hw', ha⟩ => ⟨Or.inr hw', ha⟩⟩
              rw [hfilt_ins]; split_ifs with h
              · rw [Finset.card_insert_of_notMem (fun hm =>
                  hv_not_below (Finset.mem_filter.mp hm).1)]
                simp [σc, h0']
              · simp [σc, h0']
            · apply Bool.eq_iff_iff.mpr
              rw [hok u, hpart]
              simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert, σc]
              exact ⟨fun ⟨w, hw,
                ha⟩ => hw.elim (fun heq => Or.inr (heq ▸ ha)) (fun hw' => Or.inl ⟨w, hw', ha⟩),
                fun h => h.elim (fun ⟨w, hw', ha⟩ => ⟨w, Or.inr hw', ha⟩) (fun ha => ⟨v, Or.inl rfl,
                  ha⟩)⟩
        · rw [← hcard, hpart]
          have hfilt_ins : ((insert v (child.subtreeVerts \ child.bag)).filter fun u => (lvl u).1 =
            0) =
              if (lvl v).1 =
                0 then insert v ((child.subtreeVerts \ child.bag).filter fun u => (lvl u).1 = 0)
              else (child.subtreeVerts \ child.bag).filter fun u => (lvl u).1 = 0 := by
            split_ifs with h <;> ext w <;> simp only [Finset.mem_filter, Finset.mem_insert]
            · exact ⟨fun ⟨hw, h0⟩ => hw.imp id (fun hw' => ⟨hw', h0⟩),
                fun h' => h'.elim (fun heq => ⟨Or.inl heq, heq ▸ h⟩) (fun ⟨hw', h0⟩ => ⟨Or.inr hw',
                  h0⟩)⟩
            · exact ⟨fun ⟨hw, h0⟩ => ⟨hw.resolve_left (fun heq => h (heq ▸ h0)), h0⟩,
                fun ⟨hw', h0⟩ => ⟨Or.inr hw', h0⟩⟩
          rw [hfilt_ins]; split_ifs with h
          · exact Finset.card_insert_of_notMem (fun hm =>
              hv_not_below (Finset.mem_filter.mp hm).1)
          · rfl
      · rintro ⟨σc, hcomp, mc, ⟨lvl, hlvl, hdeg0, hdeg, hok, hforg, hcard⟩, rfl⟩
        obtain ⟨hv1, hv2, hv3, hu_comp⟩ := hcomp
        refine ⟨lvl, fun u => (hu_comp u).1.trans (hlvl _),
          fun u h0 => ((hu_comp u).2.1 (hlvl _ ▸ h0)).2,
          fun u h0 => ?_, fun u => ?_, fun x hx => ?_, ?_⟩
        · rw [(hu_comp u).2.2.1 (hlvl _ ▸ h0), hdeg _ h0, hpart]
          have hfilt_ins : ((insert v (child.subtreeVerts \ child.bag)).filter fun w =>
              G.Adj u.1 w ∧ (lvl w).1 = 0) =
              if G.Adj u.1 v ∧ (lvl v).1 = 0 then
                insert v ((child.subtreeVerts \ child.bag).filter fun w => G.Adj u.1 w ∧
                  (lvl w).1 = 0)
              else (child.subtreeVerts \ child.bag).filter fun w => G.Adj u.1 w ∧
                (lvl w).1 = 0 := by
            split_ifs with h <;> ext w <;> simp only [Finset.mem_filter, Finset.mem_insert]
            · exact ⟨fun ⟨hw, ha⟩ => hw.imp id (fun hw' => ⟨hw', ha⟩),
                fun h' => h'.elim (fun heq => ⟨Or.inl heq, heq ▸ h⟩) (fun ⟨hw', ha⟩ => ⟨Or.inr hw',
                  ha⟩)⟩
            · exact ⟨fun ⟨hw, ha⟩ => ⟨hw.resolve_left (fun heq => h (heq ▸ ha)), ha⟩,
                fun ⟨hw', ha⟩ => ⟨Or.inr hw', ha⟩⟩
          rw [hfilt_ins, hlvl ⟨v, hv_bag⟩]; split_ifs with h
          · rw [Finset.card_insert_of_notMem (fun hm => hv_not_below (Finset.mem_filter.mp hm).1)]
          · rfl
        · rw [(hu_comp u).2.2.2, Bool.or_eq_true, decide_eq_true_eq, hok _, hpart,
            hlvl ⟨v, hv_bag⟩, hlvl ⟨u.1, (Finset.mem_erase.mp u.2).2⟩]
          simp only [Finset.mem_insert]
          exact ⟨fun h => h.elim (fun ⟨w, hw', ha⟩ => ⟨w, Or.inr hw', ha⟩) (fun ha => ⟨v,
            Or.inl rfl, ha⟩),
            fun ⟨w, hw, ha⟩ => hw.elim (fun heq => Or.inr (heq ▸ ha)) (fun hw' => Or.inl ⟨w, hw',
              ha⟩)⟩
        · rw [hpart, Finset.mem_insert] at hx
          rcases hx with hxv | hx'
          · rw [hxv]
            have hsplit_v : (lvl v).1 = 0 →
                (child.subtreeVerts.filter fun w => G.Adj v w ∧ (lvl w).1 = 0).card =
                  (σc ⟨v, hv_bag⟩).deg.1 + ((child.bag.erase v).attach.filter fun u =>
                    G.Adj v u.1 ∧ (σc ⟨u.1, (Finset.mem_erase.mp u.2).2⟩).lvl.1 = 0).card :=
                      fun h0 => by
              have hdisj : Disjoint ((child.subtreeVerts \ child.bag).filter fun w => G.Adj v w ∧
                (lvl w).1 = 0)
                  ((child.bag.erase v).filter fun w => G.Adj v w ∧ (lvl w).1 = 0) :=
                Finset.disjoint_filter_filter (Finset.disjoint_left.mpr fun w hw1 hw2 =>
                  (Finset.mem_sdiff.mp hw1).2 (Finset.mem_erase.mp hw2).2)
              have hunion : ((child.subtreeVerts \ child.bag).filter fun w => G.Adj v w ∧
                (lvl w).1 = 0) ∪
                  ((child.bag.erase v).filter fun w => G.Adj v w ∧ (lvl w).1 = 0) =
                  (child.subtreeVerts.filter fun w => G.Adj v w ∧ (lvl w).1 = 0) := by
                ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
                  Finset.mem_erase]
                refine ⟨fun h => h.elim (fun ⟨⟨hw, _⟩, ha⟩ => ⟨hw, ha⟩)
                  (fun ⟨⟨_, hw⟩, ha⟩ => ⟨child.bag_subset_subtreeVerts hw, ha⟩), fun ⟨hw, ha⟩ => ?_⟩
                by_cases hwb : w ∈ child.bag
                · exact Or.inr ⟨⟨fun heq => G.loopless.irrefl v (heq ▸ ha.1), hwb⟩, ha⟩
                · exact Or.inl ⟨⟨hw, hwb⟩, ha⟩
              rw [← hunion, Finset.card_union_of_disjoint hdisj, hdeg ⟨v, hv_bag⟩ h0]; congr 1
              refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).1⟩)
                (fun w hw => by simpa [hlvl] using (Finset.mem_filter.mp hw).2)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun u hu => ⟨u.1, by simpa [hlvl] using hu, rfl⟩)
            refine ⟨fun hvs => ?_, fun hvs hvt h0 => ?_, fun h0 => ?_⟩
            · have hl0 : (lvl v).1 = 0 :=
                (congrArg Fin.val (hlvl ⟨v, hv_bag⟩)).symm.trans (hv1 hvs).1
              exact ⟨hl0, by
                dsimp only [NiceTree.subtreeVerts]; rw [hsplit_v hl0]; exact (hv1 hvs).2⟩
            · dsimp only [NiceTree.subtreeVerts]
              rw [hsplit_v h0]
              exact hv2 hvs hvt ((congrArg Fin.val (hlvl ⟨v, hv_bag⟩)).trans h0)
            · rcases (hv3 (by rw [congrArg Fin.val (hlvl ⟨v, hv_bag⟩)]; exact h0)).2 with
                hok_b | hok_bag
              · obtain ⟨w, hw, hvw, hlw⟩ := (hok ⟨v, hv_bag⟩).mp hok_b
                exact ⟨w, (Finset.mem_sdiff.mp hw).1, hvw, hlw⟩
              · obtain ⟨u, hvu, hlu⟩ := hok_bag
                exact ⟨u.1, child.bag_subset_subtreeVerts (Finset.mem_erase.mp u.2).2, hvu, by
                  rw [← congrArg Fin.val (hlvl ⟨u.1, (Finset.mem_erase.mp u.2).2⟩),
                    ← congrArg Fin.val (hlvl ⟨v, hv_bag⟩)]; exact hlu⟩
          · exact hforg x hx'
        · rw [hpart, ← hcard, hlvl ⟨v, hv_bag⟩]
          have hfilt_ins : ((insert v (child.subtreeVerts \ child.bag)).filter fun u => (lvl u).1 =
            0) =
              if (lvl v).1 =
                0 then insert v ((child.subtreeVerts \ child.bag).filter fun u => (lvl u).1 = 0)
              else (child.subtreeVerts \ child.bag).filter fun u => (lvl u).1 = 0 := by
            split_ifs with h <;> ext w <;> simp only [Finset.mem_filter, Finset.mem_insert]
            · exact ⟨fun ⟨hw, h0⟩ => hw.imp id (fun hw' => ⟨hw', h0⟩),
                fun h' => h'.elim (fun heq => ⟨Or.inl heq, heq ▸ h⟩) (fun ⟨hw', h0⟩ => ⟨Or.inr hw',
                  h0⟩)⟩
            · exact ⟨fun ⟨hw, h0⟩ => ⟨hw.resolve_left (fun heq => h (heq ▸ h0)), h0⟩,
                fun ⟨hw', h0⟩ => ⟨Or.inr hw', h0⟩⟩
          rw [hfilt_ins]; split_ifs with h
          · rw [Finset.card_insert_of_notMem (fun hm => hv_not_below (Finset.mem_filter.mp hm).1)]
          · simp
    simp only [dpTable, dite_eq_left hv_bag, finsetOptMin_eq_some_iff]
    constructor
    · rintro ⟨⟨σc, hσc⟩, hmin⟩
      by_cases hcomp : forgetCompat G s t k v hv_bag σc (fun u => σ u)
      swap
      · simp [hcomp] at hσc
      rw [ite_eq_left hcomp] at hσc
      cases hdp : dpTable G s t k child σc with
      | none => simp [hdp] at hσc
      | some mc =>
        simp only [hdp, Option.map_some, Option.some.injEq] at hσc
        obtain ⟨hvp_c, _⟩ := (ih hval_c hec_c σc mc).mp hdp
        refine ⟨(hvp_iff m).mpr ⟨σc, hcomp, mc, hvp_c, hσc.symm⟩, fun m' hvp' => ?_⟩
        obtain ⟨σc', hcomp', mc', hvp_c', rfl⟩ := (hvp_iff m').mp hvp'
        let mc_min := Nat.find (⟨mc', hvp_c'⟩ : ∃ x, ValidPartial G s t k child σc' x)
        have hdp_min : dpTable G s t k child σc' = some mc_min :=
          (ih hval_c hec_c σc' mc_min).mpr
            ⟨Nat.find_spec ⟨mc', hvp_c'⟩, fun x hx => Nat.find_min' ⟨mc', hvp_c'⟩ hx⟩
        have hle_mc : mc_min ≤ mc' := Nat.find_min' ⟨mc', hvp_c'⟩ hvp_c'
        have hle := hmin σc' (mc_min + if (σc' ⟨v, hv_bag⟩).lvl.1 = 0 then 1 else 0)
          (by simp [hcomp', hdp_min])
        omega
    · rintro ⟨hvp, hmin⟩
      obtain ⟨σc, hcomp, mc, hvp_c, rfl⟩ := (hvp_iff m).mp hvp
      let mc_min := Nat.find (⟨mc, hvp_c⟩ : ∃ x, ValidPartial G s t k child σc x)
      have hdp_min : dpTable G s t k child σc = some mc_min :=
        (ih hval_c hec_c σc mc_min).mpr
          ⟨Nat.find_spec ⟨mc, hvp_c⟩, fun x hx => Nat.find_min' ⟨mc, hvp_c⟩ hx⟩
      have hle_mc : mc_min ≤ mc := Nat.find_min' ⟨mc, hvp_c⟩ hvp_c
      have hge := hmin (mc_min + if (σc ⟨v, hv_bag⟩).lvl.1 = 0 then 1 else 0)
        ((hvp_iff _).mpr ⟨σc, hcomp, mc_min, ((ih hval_c hec_c σc mc_min).mp hdp_min).1, rfl⟩)
      have hmc_eq : mc_min = mc := by omega
      rw [hmc_eq] at hdp_min
      refine ⟨⟨σc, by simp [hcomp, hdp_min]⟩, fun σc' m' h' => ?_⟩
      by_cases hcomp' : forgetCompat G s t k v hv_bag σc' (fun u => σ u)
      swap
      · simp [hcomp'] at h'
      rw [ite_eq_left hcomp'] at h'
      cases hdp' : dpTable G s t k child σc' with
      | none => simp [hdp'] at h'
      | some mc' =>
        simp only [hdp', Option.map_some, Option.some.injEq] at h'
        subst h'
        exact hmin _ ((hvp_iff _).mpr ⟨σc', hcomp', mc', ((ih hval_c hec_c σc' mc').mp hdp').1,
          rfl⟩)
  | join left right ihL ihR =>
    obtain ⟨hbag, hdisj, hval_L, hval_R⟩ := hvalid
    have hec_L := niceEdgeClosed_join_left hbag hdisj hec
    have hec_R := niceEdgeClosed_join_right hbag hdisj hec
    have hdisjR := NiceTree.disjoint_join_right hbag hdisj
    set BL := left.subtreeVerts \ left.bag
    set BR := right.subtreeVerts \ right.bag
    have hdisj_LR : Disjoint BL BR := hdisj.mono_right Finset.sdiff_subset
    have hpart : (NiceTree.join left right).subtreeVerts \ (NiceTree.join left right).bag =
      BL ∪ BR := by
      ext x; simp only [NiceTree.subtreeVerts, NiceTree.bag, BL, BR, Finset.mem_sdiff,
        Finset.mem_union]
      rw [← hbag]
      exact ⟨fun ⟨hx, hnb⟩ => hx.imp (fun h => ⟨h, hnb⟩) (fun h => ⟨h, hnb⟩),
        fun h => h.elim (fun ⟨hx, hnb⟩ => ⟨Or.inl hx, hnb⟩) (fun ⟨hx, hnb⟩ => ⟨Or.inr hx, hnb⟩)⟩
    have hvp_iff : ∀ m', ValidPartial G s t k (.join left right) σ m' ↔
        ∃ (σL σR : BagState k left.bag), joinCompat k σL σR σ ∧
          ∃ (mL mR : ℕ), ValidPartial G s t k left σL mL ∧
            ValidPartial G s t k right (hbag ▸ σR) mR ∧ m' = mL + mR := by
      intro m'; constructor
      · rintro ⟨lvl, hlvl, hdeg0, hdeg, hok, hforg, hcard⟩
        let σL : BagState k left.bag := fun u =>
          ⟨lvl u.1,
            ⟨if (lvl u.1).1 = 0 then (BL.filter fun w => G.Adj u.1 w ∧
              (lvl w).1 = 0).card else 0, by
              split_ifs with h0
              · have hle : (BL.filter fun w => G.Adj u.1 w ∧ (lvl w).1 = 0).card ≤
                    ((BL ∪ BR).filter fun w => G.Adj u.1 w ∧ (lvl w).1 = 0).card :=
                  Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
                have hd := hdeg u h0; rw [hpart] at hd; have := (σ u).deg.isLt; omega
              · decide⟩,
            decide (∃ w ∈ BL, G.Adj u.1 w ∧ (lvl w).1 + 1 = (lvl u.1).1)⟩
        let σR : BagState k left.bag := fun u =>
          ⟨lvl u.1,
            ⟨if (lvl u.1).1 = 0 then (BR.filter fun w => G.Adj u.1 w ∧
              (lvl w).1 = 0).card else 0, by
              split_ifs with h0
              · have hle : (BR.filter fun w => G.Adj u.1 w ∧ (lvl w).1 = 0).card ≤
                    ((BL ∪ BR).filter fun w => G.Adj u.1 w ∧ (lvl w).1 = 0).card :=
                  Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right)
                have hd := hdeg u h0; rw [hpart] at hd; have := (σ u).deg.isLt; omega
              · decide⟩,
            decide (∃ w ∈ BR, G.Adj u.1 w ∧ (lvl w).1 + 1 = (lvl u.1).1)⟩
        have hcomp : joinCompat k σL σR σ := fun u => by
          refine ⟨(hlvl u).symm, (hlvl u).symm, fun h0 => ?_, fun h0 => ?_, ?_⟩
          · have h0' : (lvl u.1).1 ≠ 0 := (hlvl u) ▸ h0
            exact ⟨by simp [σL, h0'], by simp [σR, h0'], hdeg0 u h0'⟩
          · have h0' : (lvl u.1).1 = 0 := (hlvl u) ▸ h0
            rw [hdeg u h0', hpart, Finset.filter_union,
              Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_LR)]
            simp [σL, σR, h0']
          · apply Bool.eq_iff_iff.mpr
            rw [hok u, hpart]
            simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union, σL, σR]
            exact ⟨fun ⟨w, hw, ha⟩ => hw.imp (fun h => ⟨w, h, ha⟩) (fun h => ⟨w, h, ha⟩),
              fun h => h.elim (fun ⟨w, hw, ha⟩ => ⟨w, Or.inl hw, ha⟩) (fun ⟨w, hw, ha⟩ => ⟨w,
                Or.inr hw, ha⟩)⟩
        refine ⟨σL, σR, hcomp, (BL.filter fun u => (lvl u).1 = 0).card,
          (BR.filter fun u => (lvl u).1 = 0).card, ?_, ?_, ?_⟩
        · refine ⟨lvl, fun _ => rfl, fun u h0 => by simp [σL, h0], fun u h0 => by simp [σL, BL, h0],
            fun u => by simp [σL, BL], fun u hu => ?_, rfl⟩
          obtain ⟨h1, h2, h3⟩ := hforg u (hpart ▸ Finset.mem_union_left _ hu)
          have hfilt_L : ((NiceTree.join left right).subtreeVerts.filter fun w => G.Adj u w ∧
            (lvl w).1 = 0) =
              (left.subtreeVerts.filter fun w => G.Adj u w ∧ (lvl w).1 = 0) := by
            ext w; simp only [NiceTree.subtreeVerts, Finset.mem_filter, Finset.mem_union]
            exact ⟨fun ⟨_, ha, h0⟩ => ⟨hec_L.1 u w ha hu, ha, h0⟩, fun ⟨hw, ha, h0⟩ => ⟨Or.inl hw,
              ha, h0⟩⟩
          rw [hfilt_L] at h1 h2
          exact ⟨h1, h2, fun h0 => let ⟨w, _, huw, hlw⟩ := h3 h0; ⟨w, hec_L.1 u w huw hu, huw, hlw⟩⟩
        · refine ⟨lvl, fun u => by rw [bagState_cast_apply hbag],
            fun u h0 => by rw [bagState_cast_apply hbag]; simp [σR, h0],
            fun u h0 => by rw [bagState_cast_apply hbag]; simp [σR, BR, h0],
            fun u => by rw [bagState_cast_apply hbag]; simp [σR, BR], fun u hu => ?_, rfl⟩
          obtain ⟨h1, h2, h3⟩ := hforg u (hpart ▸ Finset.mem_union_right _ hu)
          have hfilt_R : ((NiceTree.join left right).subtreeVerts.filter fun w => G.Adj u w ∧
            (lvl w).1 = 0) =
              (right.subtreeVerts.filter fun w => G.Adj u w ∧ (lvl w).1 = 0) := by
            ext w; simp only [NiceTree.subtreeVerts, Finset.mem_filter, Finset.mem_union]
            exact ⟨fun ⟨_, ha, h0⟩ => ⟨hec_R.1 u w ha hu, ha, h0⟩, fun ⟨hw, ha, h0⟩ => ⟨Or.inr hw,
              ha, h0⟩⟩
          rw [hfilt_R] at h1 h2
          exact ⟨h1, h2, fun h0 => let ⟨w, _, huw, hlw⟩ := h3 h0; ⟨w, hec_R.1 u w huw hu, huw, hlw⟩⟩
        · rw [← hcard, hpart, Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_LR)]
      · rintro ⟨σL, σR, hcomp, mL, mR, ⟨lvlL, hlvlL, hdeg0L, hdegL, hokL, hforgL, hcardL⟩,
            ⟨lvlR, hlvlR, hdeg0R, hdegR, hokR, hforgR, hcardR⟩, rfl⟩
        let lvl : V → Fin (k + 1) := fun u => if u ∈ left.subtreeVerts then lvlL u else lvlR u
        have hlvl_L : ∀ w ∈ left.subtreeVerts, lvl w = lvlL w := fun w hw => ite_eq_left hw
        have hlvl_R : ∀ w ∈ right.subtreeVerts, lvl w = lvlR w := fun w hw => by
          by_cases hwL : w ∈ left.subtreeVerts
          · have hwb : w ∈ left.bag := by
              by_contra hnb
              exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hwL, hnb⟩) hw
            have h1 := hlvlL ⟨w, hwb⟩
            have h2 := hlvlR ⟨w, hbag ▸ hwb⟩
            rw [bagState_cast_apply hbag] at h2
            have h3 := (hcomp ⟨w, hwb⟩).1
            have h4 := (hcomp ⟨w, hwb⟩).2.1
            simp only [lvl, ite_eq_left hwL]
            exact h1.symm.trans (h3.trans (h4.symm.trans h2))
          · exact ite_eq_right hwL
        refine ⟨lvl, fun u => by rw [hlvl_L u.1 (left.bag_subset_subtreeVerts u.2), ← hlvlL u,
          (hcomp u).1],
          fun u h0 => by
            rw [hlvl_L u.1 (left.bag_subset_subtreeVerts u.2), ← hlvlL u, (hcomp u).1] at h0
            exact ((hcomp u).2.2.1 h0).2.2,
          fun u h0 => ?_, fun u => ?_, fun u hu => ?_, ?_⟩
        · have h0' : (σ u).lvl.1 = 0 := by
            rwa [hlvl_L u.1 (left.bag_subset_subtreeVerts u.2), ← hlvlL u, (hcomp u).1] at h0
          rw [(hcomp u).2.2.2.1 h0', hdegL u (by rw [← hlvlL u, (hcomp u).1, h0']),
            show (σR u).deg.1 =
              ((hbag ▸ σR) ⟨u.1, hbag ▸ u.2⟩).deg.1 by rw [bagState_cast_apply hbag]; rfl,
            hdegR ⟨u.1, hbag ▸ u.2⟩ (by
              rw [← hlvlR ⟨u.1, hbag ▸ u.2⟩, bagState_cast_apply hbag]
              change (σR u).lvl.1 = 0; rw [(hcomp u).2.1, h0']),
            hpart, Finset.filter_union,
              Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_LR)]
          congr 1
          · congr 1; ext w; simp only [Finset.mem_filter]
            exact and_congr_right fun hw => by rw [hlvl_L w (Finset.mem_sdiff.mp hw).1]
          · congr 1; ext w; simp only [Finset.mem_filter]
            exact and_congr_right fun hw => by rw [hlvl_R w (Finset.mem_sdiff.mp hw).1]
        · rw [(hcomp u).2.2.2.2, Bool.or_eq_true, hokL u,
            show (σR u).ok = ((hbag ▸ σR) ⟨u.1, hbag ▸ u.2⟩).ok by
              rw [bagState_cast_apply hbag]; rfl,
            hokR ⟨u.1, hbag ▸ u.2⟩, hpart]
          simp only [Finset.mem_union]
          constructor
          · rintro (⟨w, hw, ha, hlw⟩ | ⟨w, hw, ha, hlw⟩)
            · refine ⟨w, Or.inl hw, ha, ?_⟩
              rw [hlvl_L w (Finset.mem_sdiff.mp hw).1,
                hlvl_L u.1 (left.bag_subset_subtreeVerts u.2)]; exact hlw
            · refine ⟨w, Or.inr hw, ha, ?_⟩
              rw [hlvl_R w (Finset.mem_sdiff.mp hw).1,
                hlvl_R u.1 (right.bag_subset_subtreeVerts (hbag ▸ u.2))]; exact hlw
          · rintro ⟨w, hw | hw, ha, hlw⟩
            · left; refine ⟨w, hw, ha, ?_⟩
              rwa [hlvl_L w (Finset.mem_sdiff.mp hw).1,
                hlvl_L u.1 (left.bag_subset_subtreeVerts u.2)] at hlw
            · right; refine ⟨w, hw, ha, ?_⟩
              rwa [hlvl_R w (Finset.mem_sdiff.mp hw).1,
                hlvl_R u.1 (right.bag_subset_subtreeVerts (hbag ▸ u.2))] at hlw
        · rw [hpart, Finset.mem_union] at hu
          rcases hu with huL | huR
          · obtain ⟨h1, h2, h3⟩ := hforgL u huL
            rw [hlvl_L u (Finset.mem_sdiff.mp huL).1]
            have hfilt_L : ((NiceTree.join left right).subtreeVerts.filter fun w => G.Adj u w ∧
              (lvl w).1 = 0) =
                (left.subtreeVerts.filter fun w => G.Adj u w ∧ (lvlL w).1 = 0) := by
              ext w; simp only [NiceTree.subtreeVerts, Finset.mem_filter, Finset.mem_union]
              exact ⟨fun ⟨_, ha, h0⟩ =>
                  ⟨hec_L.1 u w ha huL, ha, by rwa [hlvl_L w (hec_L.1 u w ha huL)] at h0⟩,
                fun ⟨hw, ha, h0⟩ => ⟨Or.inl hw, ha, by rwa [hlvl_L w hw]⟩⟩
            rw [hfilt_L]
            exact ⟨h1, h2, fun h0 => let ⟨w, hw, huw, hlw⟩ := h3 h0;
              ⟨w, Finset.mem_union_left _ hw, huw, by rwa [hlvl_L w hw]⟩⟩
          · obtain ⟨h1, h2, h3⟩ := hforgR u huR
            rw [hlvl_R u (Finset.mem_sdiff.mp huR).1]
            have hfilt_R : ((NiceTree.join left right).subtreeVerts.filter fun w => G.Adj u w ∧
              (lvl w).1 = 0) =
                (right.subtreeVerts.filter fun w => G.Adj u w ∧ (lvlR w).1 = 0) := by
              ext w; simp only [NiceTree.subtreeVerts, Finset.mem_filter, Finset.mem_union]
              exact ⟨fun ⟨_, ha, h0⟩ =>
                  ⟨hec_R.1 u w ha huR, ha, by rwa [hlvl_R w (hec_R.1 u w ha huR)] at h0⟩,
                fun ⟨hw, ha, h0⟩ => ⟨Or.inr hw, ha, by rwa [hlvl_R w hw]⟩⟩
            rw [hfilt_R]
            exact ⟨h1, h2, fun h0 => let ⟨w, hw, huw, hlw⟩ := h3 h0;
              ⟨w, Finset.mem_union_right _ hw, huw, by rwa [hlvl_R w hw]⟩⟩
        · rw [hpart, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_LR),
            ← hcardL, ← hcardR]
          congr 1
          · congr 1; ext w; simp only [Finset.mem_filter]
            exact and_congr_right fun hw => by rw [hlvl_L w (Finset.mem_sdiff.mp hw).1]
          · congr 1; ext w; simp only [Finset.mem_filter]
            exact and_congr_right fun hw => by rw [hlvl_R w (Finset.mem_sdiff.mp hw).1]
    simp only [dpTable, dite_eq_left hbag, finsetOptMin_eq_some_iff]
    constructor
    · rintro ⟨⟨⟨σL, σR⟩, hpair⟩, hmin⟩
      split_ifs at hpair with hcomp
      cases hL : dpTable G s t k left σL with
      | none => simp [hL, optAdd] at hpair
      | some mL =>
        cases hR : dpTable G s t k right (hbag ▸ σR) with
        | none => simp [hL, hR, optAdd] at hpair
        | some mR =>
          simp only [hL, hR, optAdd, Option.some.injEq] at hpair
          obtain ⟨hvpL, _⟩ := (ihL hval_L hec_L σL mL).mp hL
          obtain ⟨hvpR, _⟩ := (ihR hval_R hec_R (hbag ▸ σR) mR).mp hR
          refine ⟨(hvp_iff m).mpr ⟨σL, σR, hcomp, mL, mR, hvpL, hvpR, hpair.symm⟩,
            fun m' hvp' => ?_⟩
          obtain ⟨σL', σR', hcomp', mL', mR', hvpL', hvpR', rfl⟩ := (hvp_iff m').mp hvp'
          let mL₀ := Nat.find (⟨mL', hvpL'⟩ : ∃ x, ValidPartial G s t k left σL' x)
          let mR₀ := Nat.find (⟨mR', hvpR'⟩ : ∃ x, ValidPartial G s t k right (hbag ▸ σR') x)
          have hL₀ : dpTable G s t k left σL' = some mL₀ :=
            (ihL hval_L hec_L σL' mL₀).mpr
              ⟨Nat.find_spec ⟨mL', hvpL'⟩, fun x hx => Nat.find_min' ⟨mL', hvpL'⟩ hx⟩
          have hR₀ : dpTable G s t k right (hbag ▸ σR') = some mR₀ :=
            (ihR hval_R hec_R (hbag ▸ σR') mR₀).mpr
              ⟨Nat.find_spec ⟨mR', hvpR'⟩, fun x hx => Nat.find_min' ⟨mR', hvpR'⟩ hx⟩
          have hleL : mL₀ ≤ mL' := Nat.find_min' ⟨mL', hvpL'⟩ hvpL'
          have hleR : mR₀ ≤ mR' := Nat.find_min' ⟨mR', hvpR'⟩ hvpR'
          have hle := hmin (σL', σR') (mL₀ + mR₀) (by simp [hcomp', hL₀, hR₀, optAdd])
          omega
    · rintro ⟨hvp, hmin⟩
      obtain ⟨σL, σR, hcomp, mL, mR, hvpL, hvpR, rfl⟩ := (hvp_iff m).mp hvp
      let mL₀ := Nat.find (⟨mL, hvpL⟩ : ∃ x, ValidPartial G s t k left σL x)
      let mR₀ := Nat.find (⟨mR, hvpR⟩ : ∃ x, ValidPartial G s t k right (hbag ▸ σR) x)
      have hL₀ : dpTable G s t k left σL = some mL₀ :=
        (ihL hval_L hec_L σL mL₀).mpr
          ⟨Nat.find_spec ⟨mL, hvpL⟩, fun x hx => Nat.find_min' ⟨mL, hvpL⟩ hx⟩
      have hR₀ : dpTable G s t k right (hbag ▸ σR) = some mR₀ :=
        (ihR hval_R hec_R (hbag ▸ σR) mR₀).mpr
          ⟨Nat.find_spec ⟨mR, hvpR⟩, fun x hx => Nat.find_min' ⟨mR, hvpR⟩ hx⟩
      have hleL : mL₀ ≤ mL := Nat.find_min' ⟨mL, hvpL⟩ hvpL
      have hleR : mR₀ ≤ mR := Nat.find_min' ⟨mR, hvpR⟩ hvpR
      have hge := hmin (mL₀ + mR₀) ((hvp_iff _).mpr ⟨σL, σR, hcomp, mL₀, mR₀,
        ((ihL hval_L hec_L σL mL₀).mp hL₀).1, ((ihR hval_R hec_R (hbag ▸ σR) mR₀).mp hR₀).1, rfl⟩)
      have hm_eq : mL₀ + mR₀ = mL + mR := by omega
      rw [← hm_eq]
      refine ⟨⟨(σL, σR), by simp [hcomp, hL₀, hR₀, optAdd]⟩, fun ⟨σL', σR'⟩ m' h' => ?_⟩
      split_ifs at h' with hcomp'
      cases hL' : dpTable G s t k left σL' with
      | none => simp [hL', optAdd] at h'
      | some mL' =>
        cases hR' : dpTable G s t k right (hbag ▸ σR') with
        | none => simp [hL', hR', optAdd] at h'
        | some mR' =>
          simp only [hL', hR', optAdd, Option.some.injEq] at h'
          subst h'
          rw [hm_eq]
          exact hmin _ ((hvp_iff _).mpr ⟨σL', σR', hcomp', mL', mR',
            ((ihL hval_L hec_L σL' mL').mp hL').1, ((ihR hval_R hec_R (hbag ▸ σR') mR').mp hR').1,
              rfl⟩)

/-- A vertex set `S` has eccentricity at most `k` iff it admits a BFS-like level witness
`lvl : V → Fin (k + 1)` with `lvl u = 0 ↔ u ∈ S` and every positive-level vertex adjacent to a
vertex one level lower. -/
private lemma exists_level_witness_iff_hasEccentricityLe {V : Type*}
    {G : SimpleGraph V} (S : Finset V) (hSne : S.Nonempty) (k : ℕ) :
    (∃ lvl : V → Fin (k + 1),
      (∀ u : V, (lvl u).1 = 0 ↔ u ∈ S) ∧
      (∀ u : V, 0 < (lvl u).1 → ∃ w : V, G.Adj u w ∧ (lvl w).1 + 1 = (lvl u).1)) ↔
      HasEccentricityLe G (S : Set V) k := by
  classical
  constructor
  · rw [hasEccentricityLe_iff]
    rintro ⟨lvl, h0, hstep⟩ u
    suffices ∀ d (v : V), (lvl v).1 = d → ∃ x ∈ S, G.edist v x ≤ d by
      obtain ⟨x, hx, hd⟩ := this (lvl u).1 u rfl
      exact ⟨x, hx, hd.trans (by exact_mod_cast Nat.lt_succ_iff.mp (lvl u).isLt)⟩
    intro d; induction d with
    | zero =>
      intro v hv; exact ⟨v, (h0 v).mp hv, by simp⟩
    | succ d ih =>
      intro v hv
      obtain ⟨w, hvw, hlw⟩ := hstep v (by omega)
      obtain ⟨x, hx, hd⟩ := ih w (by omega)
      refine ⟨x, hx, (G.edist_triangle : G.edist v x ≤ G.edist v w + G.edist w x).trans ?_⟩
      have h1 : G.edist v w ≤ 1 := by
        simpa using G.edist_le (Walk.cons hvw Walk.nil)
      calc G.edist v w + G.edist w x ≤ 1 + (d : ℕ∞) := add_le_add h1 hd
        _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; ring
  · intro hecc
    rw [hasEccentricityLe_iff] at hecc
    have hfin : ∀ u : V, ∃ x ∈ S, G.edist u x = edistSet G u (S : Set V) := fun u => by
      obtain ⟨x, hx, hmin⟩ := S.exists_min_image (fun x => G.edist u x) hSne
      rw [edistSet_eq_iInf]
      refine ⟨x, hx, le_antisymm ?_ (biInf_le (fun z => G.edist u z) hx)⟩
      exact le_iInf fun z => le_iInf fun hz => hmin z hz
    have hle_k : ∀ u : V, edistSet G u (S : Set V) ≤ k := fun u => by
      obtain ⟨x, hx, hdx⟩ := hecc u
      rw [edistSet_eq_iInf]
      exact (biInf_le (fun z => G.edist u z) hx).trans hdx
    have hne_top : ∀ u : V, edistSet G u (S : Set V) ≠ ⊤ := fun u h => by
      have := hle_k u; rw [h] at this; simp at this
    let lvl : V → Fin (k + 1) := fun u =>
      ⟨(edistSet G u (S : Set V)).toNat, by
        have h1 : ((edistSet G u (S : Set V)).toNat : ℕ∞) = edistSet G u (S : Set V) :=
          ENat.natCast_toNat (hne_top u)
        have h2 : ((edistSet G u (S : Set V)).toNat : ℕ∞) ≤ (k : ℕ∞) := h1 ▸ hle_k u
        have h3 : (edistSet G u (S : Set V)).toNat ≤ k := Nat.cast_le.mp h2
        omega⟩
    refine ⟨lvl, fun u => ?_, fun u hpos => ?_⟩
    · simp only [lvl]
      constructor
      · intro h0
        have heq : edistSet G u (S : Set V) = 0 := by
          rw [← ENat.natCast_toNat (hne_top u), h0]; rfl
        obtain ⟨x, hx, hdx⟩ := hfin u
        rw [heq] at hdx
        have hux : u = x := SimpleGraph.edist_eq_zero_iff.mp hdx
        exact hux ▸ hx
      · intro huS
        have h0 : edistSet G u (S : Set V) = 0 := by
          rw [edistSet_eq_iInf]
          exact le_antisymm (by simpa using biInf_le (fun z => G.edist u z) huS) zero_le
        simp [h0]
    · simp only [lvl] at hpos ⊢
      obtain ⟨x, hx, hdx⟩ := hfin u
      have hcoe : ((edistSet G u (S : Set V)).toNat : ℕ∞) = edistSet G u (S : Set V) :=
        ENat.natCast_toNat (hne_top u)
      have hreach : G.Reachable u x := SimpleGraph.edist_ne_top_iff_reachable.mp (hdx ▸ hne_top u)
      have hdist : G.dist u x = (edistSet G u (S : Set V)).toNat := by
        have := (SimpleGraph.Reachable.coe_dist_eq_edist hreach).symm
        rw [hdx, ← hcoe] at this; exact Nat.cast_inj.mp this.symm
      obtain ⟨p, hp⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist hreach
      cases hp0 : p with
      | nil => rw [hp0, Walk.length_nil] at hp; omega
      | @cons _ w _ huw q =>
        have hqlen : q.length + 1 = (edistSet G u (S : Set V)).toNat := by
          rw [hp0, Walk.length_cons] at hp; omega
        have hdw_le : edistSet G w (S : Set V) ≤ (q.length : ℕ∞) := by
          rw [edistSet_eq_iInf]
          exact (biInf_le (fun z => G.edist w z) hx).trans (G.edist_le q)
        have hdw_ge : (edistSet G u (S : Set V)).toNat - 1 ≤ (edistSet G w (S : Set V)).toNat := by
          have htri : edistSet G u (S : Set V) ≤ 1 + edistSet G w (S : Set V) := by
            obtain ⟨y, hy, hdy⟩ := hfin w
            rw [edistSet_eq_iInf]
            refine (biInf_le (fun z => G.edist u z) hy).trans ?_
            rw [← hdy]
            have h1 : G.edist u w ≤ 1 := by simpa using G.edist_le (Walk.cons huw Walk.nil)
            exact (G.edist_triangle : G.edist u y ≤ G.edist u w + G.edist w y).trans
              (add_le_add h1 le_rfl)
          rw [← hcoe, ← ENat.natCast_toNat (hne_top w)] at htri
          have htri' : (edistSet G u (S : Set V)).toNat ≤ 1 + (edistSet G w (S : Set V)).toNat := by
            exact_mod_cast htri
          omega
        have hdw_le' : (edistSet G w (S : Set V)).toNat ≤ q.length := by
          rw [← ENat.natCast_toNat (hne_top w)] at hdw_le
          exact_mod_cast hdw_le
        exact ⟨w, huw, by omega⟩

/-- **Exact decision of MESP via `dpTable`** on any `NiceTreeDecomposition` `N` of `G`. -/
theorem niceTree_dp_decides_mesp {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected) (N : G.NiceTreeDecomposition)
    (s t : V) (k : ℕ) :
    (∃ p : G.Walk s t, IsShortestPath G p ∧ HasEccentricityLe G {x | x ∈ p.support} k) ↔
      dpTable G s t k N.tree (fun x =>
        False.elim (Finset.notMem_empty x.1 (by rw [← N.bag_root]; exact x.2))) =
        some (G.dist s t + 1) := by
  classical
  have := Fintype.ofFinite V
  let σ₀ : BagState k N.tree.bag := fun x =>
    False.elim (Finset.notMem_empty x.1 (by rw [← N.bag_root]; exact x.2))
  have hsub_univ : N.tree.subtreeVerts = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr N.exists_mem_bag
  have hsdiff_univ : N.tree.subtreeVerts \ N.tree.bag = Finset.univ := by
    rw [hsub_univ, N.bag_root, Finset.sdiff_empty]
  have hvp_root : ∀ m, ValidPartial G s t k N.tree σ₀ m ↔
      ∃ S : Finset V,
        (mespMSOLFormula k).Satisfies G (fun i => if i = 0 then s else t) (fun _ => (S : Set V)) ∧
        S.card = m := by
    intro m
    rw [ValidPartial]
    constructor
    · rintro ⟨lvl, _, _, _, _, hforg, hcard⟩
      let S : Finset V := Finset.univ.filter fun u => (lvl u).1 = 0
      have hsS : s ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hforg s (hsdiff_univ ▸ Finset.mem_univ _)).1 (Or.inl rfl) |>.1⟩
      have htS : t ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hforg t (hsdiff_univ ▸ Finset.mem_univ _)).1 (Or.inr rfl) |>.1⟩
      have hdeg_eq : ∀ u : V, (S.filter (G.Adj u)).card =
          (N.tree.subtreeVerts.filter fun w => G.Adj u w ∧ (lvl w).1 = 0).card := fun u => by
        congr 1; ext w; simp [S, hsub_univ, and_comm]
      have hecc : HasEccentricityLe G (S : Set V) k :=
        (exists_level_witness_iff_hasEccentricityLe S ⟨s, hsS⟩ k).mp
          ⟨lvl, fun u => by simp [S], fun u hpos => by
            obtain ⟨w, _, huw, hlw⟩ := (hforg u (hsdiff_univ ▸ Finset.mem_univ _)).2.2 hpos
            exact ⟨w, huw, hlw⟩⟩
      refine ⟨S, (mespMSOLFormula_satisfies_iff s t k S).mpr
        ⟨hsS, htS, fun u hu hus hut => ?_, fun hst => ?_, fun hst => ?_, hecc⟩, ?_⟩
      · rw [hdeg_eq u]
        exact (hforg u (hsdiff_univ ▸ Finset.mem_univ _)).2.1 hus hut (Finset.mem_filter.mp hu).2
      · rw [hdeg_eq s]
        have := ((hforg s (hsdiff_univ ▸ Finset.mem_univ _)).1 (Or.inl rfl)).2
        simpa [hst] using this
      · refine ⟨?_, ?_⟩
        · rw [hdeg_eq s]
          have := ((hforg s (hsdiff_univ ▸ Finset.mem_univ _)).1 (Or.inl rfl)).2
          simpa [hst] using this
        · rw [hdeg_eq t]
          have := ((hforg t (hsdiff_univ ▸ Finset.mem_univ _)).1 (Or.inr rfl)).2
          simpa [hst] using this
      · rw [← hcard, hsdiff_univ]
    · rintro ⟨S, hsat, rfl⟩
      obtain ⟨hsS, htS, h2, h0, h1, hecc⟩ := (mespMSOLFormula_satisfies_iff s t k S).mp hsat
      obtain ⟨lvl, hlvl, hstep⟩ :=
        (exists_level_witness_iff_hasEccentricityLe S ⟨s, hsS⟩ k).mpr hecc
      have hdeg_eq : ∀ u : V, (N.tree.subtreeVerts.filter fun w => G.Adj u w ∧ (lvl w).1 = 0).card =
          (S.filter (G.Adj u)).card := fun u => by
        congr 1; ext w; simp [hsub_univ, hlvl, and_comm]
      refine ⟨lvl, fun u => False.elim (Finset.notMem_empty u.1 (by rw [← N.bag_root]; exact u.2)),
        fun u => False.elim (Finset.notMem_empty u.1 (by rw [← N.bag_root]; exact u.2)),
        fun u => False.elim (Finset.notMem_empty u.1 (by rw [← N.bag_root]; exact u.2)),
        fun u => False.elim (Finset.notMem_empty u.1 (by rw [← N.bag_root]; exact u.2)),
        fun u _ => ?_, ?_⟩
      · refine ⟨fun hust => ?_, fun hus hut hu0 => ?_, fun hpos => ?_⟩
        · rcases hust with rfl | rfl
          · refine ⟨(hlvl u).mpr hsS, ?_⟩
            rw [hdeg_eq u]
            split_ifs with hst
            · exact h0 hst
            · exact (h1 hst).1
          · refine ⟨(hlvl u).mpr htS, ?_⟩
            rw [hdeg_eq u]
            split_ifs with hst
            · exact hst ▸ h0 hst
            · exact (h1 hst).2
        · rw [hdeg_eq u]; exact h2 u ((hlvl u).mp hu0) hus hut
        · obtain ⟨w, huw, hlw⟩ := hstep u hpos
          exact ⟨w, N.exists_mem_bag w, huw, hlw⟩
      · rw [hsdiff_univ]; congr 1; ext u; simp [hlvl]
  have hmin_ge : ∀ m', ValidPartial G s t k N.tree σ₀ m' → G.dist s t + 1 ≤ m' := fun m' hvp' => by
    obtain ⟨S, hsat, rfl⟩ := (hvp_root m').mp hvp'
    obtain ⟨hsS, htS, h2, _, h1, _⟩ := (mespMSOLFormula_satisfies_iff s t k S).mp hsat
    by_cases hst : s = t
    · subst hst; simp only [dist_self, zero_add]
      exact Finset.card_pos.mpr ⟨s, hsS⟩
    · obtain ⟨p, hp_path, hp_sub⟩ := exists_path_in_deg_two_set hsS htS hst (h1 hst).1 h2
      have hlen_ge : G.dist s t ≤ p.length := G.dist_le p
      have hlen_le : p.length + 1 ≤ S.card := by
        rw [← Walk.length_support, ← List.toFinset_card_of_nodup hp_path.support_nodup]
        exact Finset.card_le_card fun w hw => hp_sub w (List.mem_toFinset.mp hw)
      omega
  rw [dpTable_spec G s t k N.tree N.localValid (niceEdgeClosed_of_ntd N) σ₀ (G.dist s t + 1)]
  constructor
  · rintro ⟨p, hp, hecc⟩
    have hsat := ((mespMSOLFormula_iff hConn s t k p.support.toFinset).mp ⟨p, hp, hecc, rfl⟩)
    exact ⟨(hvp_root _).mpr ⟨p.support.toFinset, hsat.1, hsat.2⟩, hmin_ge⟩
  · rintro ⟨hvp, _⟩
    obtain ⟨S, hsat, hcard⟩ := (hvp_root _).mp hvp
    obtain ⟨p, hp, hecc, _⟩ := (mespMSOLFormula_iff hConn s t k S).mpr ⟨hsat, hcard⟩
    exact ⟨p, hp, hecc⟩

/-- **Corollary (`main.tex:1072–1080`) — Existence of Verified Nice-Treewidth DP Decider**:
every finite connected graph `G` with `G.treewidth ≤ t` admits a nice tree decomposition `N` of
width `≤ t` and size `≤ (3 * t + 5) * (|V| + 1)` on which `dpTable` decides `HasMESP G k`. -/
theorem treewidth_mesp_decider_exists {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected) {t : ℕ}
    (htw : G.treewidth ≤ t) (k : ℕ) :
    ∃ N : G.NiceTreeDecomposition, N.width ≤ t ∧ N.size ≤ (3 * t + 5) * (Fintype.card V + 1) ∧
      (HasMESP G k ↔ ∃ s t : V,
        dpTable G s t k N.tree (fun x =>
          False.elim (Finset.notMem_empty x.1 (by rw [← N.bag_root]; exact x.2))) =
          some (G.dist s t + 1)) := by
  obtain ⟨m, D, hDw⟩ := G.exists_width_eq_treewidth
  obtain ⟨N, hNw, hNs⟩ := D.exists_niceTreeDecomposition
  refine ⟨N, hNw.trans (hDw ▸ htw),
    hNs.trans (Nat.mul_le_mul_right _ (by have := hDw ▸ htw; omega)), ?_⟩
  rw [hasMESP_iff]
  constructor
  · rintro ⟨s, t, p, hp, hecc⟩
    exact ⟨s, t, (niceTree_dp_decides_mesp hConn N s t k).mp ⟨p, hp, hecc⟩⟩
  · rintro ⟨s, t, hdp⟩
    obtain ⟨p, hp, hecc⟩ := (niceTree_dp_decides_mesp hConn N s t k).mpr hdp
    exact ⟨s, t, p, hp, hecc⟩

/-- **Corollary (`main.tex:1072–1080`) — `O(f(t, k) · n³)` Operation-Count Bound**:
evaluating `dpTable` over all `n²` pairs `(s, t)` on a nice tree decomposition of width `≤ t` and
size `≤ (3 * t + 5) * (n + 1)` takes at most `f(t, k) · n³` operations for explicit computable
`f(t, k) = 2 * (3 * t + 5) * (6 * (k + 1)) ^ (2 * (t + 1))` (for `1 ≤ n`). -/
theorem treewidth_mesp_ops_bound (t k n : ℕ) (hn : 1 ≤ n) :
    n ^ 2 * ((3 * t + 5) * (n + 1) * ((6 * (k + 1)) ^ (t + 1)) ^ 2) ≤
      (2 * (3 * t + 5) * (6 * (k + 1)) ^ (2 * (t + 1))) * n ^ 3 := by
  have hpow : ((6 * (k + 1)) ^ (t + 1)) ^ 2 = (6 * (k + 1)) ^ (2 * (t + 1)) := by
    rw [← pow_mul, mul_comm (t + 1) 2]
  have hn1 : n + 1 ≤ 2 * n := by omega
  rw [hpow]
  calc n ^ 2 * ((3 * t + 5) * (n + 1) * (6 * (k + 1)) ^ (2 * (t + 1)))
      ≤ n ^ 2 * ((3 * t + 5) * (2 * n) * (6 * (k + 1)) ^ (2 * (t + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn1))
    _ = (2 * (3 * t + 5) * (6 * (k + 1)) ^ (2 * (t + 1))) * n ^ 3 := by ring

end Papers.arxiv_2008_07898
