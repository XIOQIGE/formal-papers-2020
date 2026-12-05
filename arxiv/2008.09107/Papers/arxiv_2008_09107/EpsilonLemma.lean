module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Greedoids from flames",
   arXiv:2008.09107 (v1), https://arxiv.org/abs/2008.09107v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2008_09107.Polygammoid

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Fractional Polygammoid Augmentation Lemma

Formalization of the fractional coloop/polygammoid augmentation lemma in Section 4 of Attila Joó's
paper *Greedoids from flames* (`arXiv:2008.09107v1`):
* `epsilon_lemma_forall_le`: uniform `ε'`-interval characterization of
  `polygammoid (y + Assignment.single e ε') r v` for all `0 ≤ ε' ≤ ε` when
  `flowConn y r u < flowConn x r u` for some `u ≠ r`.
* `epsilon_lemma`: exact statement of the fractional augmentation lemma at `ε' = ε`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2008.09107v1`), Section 4
(, lines 363–392).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2008_09107

open Finset TauCeti TauCeti.ArrowSubgraph

/-! ### 1. Contraction Cut and Flow-Lifting Helpers -/

section ContractionFlowHelpers

private lemma expandContractCut_singleton_none {V : Type*} [DecidableEq V] (U : Finset V) :
    expandContractCut ({none} : Finset (Option {v : V // v ∉ U})) = U := by
  ext z
  simp [mem_expandContractCut]

private lemma sum_univ_split_finset {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V)
    (g : V → ℝ) :
    (∑ u : V, g u) =
      (∑ x : {v : V // v ∈ U}, g x.1) + (∑ y : {v : V // v ∉ U}, g y.1) := by
  rw [← sum_add_sum_compl U g,
    sum_subtype U (fun _ ↦ Iff.rfl) g,
    sum_subtype Uᶜ (fun _ ↦ mem_compl) g]

private lemma cutInSum_contractAssignment {V : Type*} {Q : V → V → Type*} [Fintype V]
    [DecidableEq V] [∀ a b, Fintype (Q a b)] (U : Finset V) (c : Assignment Q ℝ)
    {W' : Finset (Option {v : V // v ∉ U})} (hnone : none ∈ W') :
    cutInSum (contractAssignment U c) W' = cutInSum c (expandContractCut W') := by
  rw [cutInSum_def, cutInSum_def, arrowSum_eq_sum_ite, arrowSum_eq_sum_ite]
  rw [Fintype.sum_option,
    sum_eq_zero (fun b _ ↦ sum_eq_zero fun e _ ↦ ((isEmpty_contractHom_none U b).false e).elim),
    zero_add]
  rw [sum_univ_split_finset U]
  have hzero :
      (∑ x : {v : V // v ∈ U}, ∑ w : V, ∑ f : Q x.1 w,
        if x.1 ∈ (expandContractCut W')ᶜ ∧ w ∈ expandContractCut W' then c f else 0) = 0 :=
    sum_eq_zero fun x _ ↦ sum_eq_zero fun w _ ↦ sum_eq_zero fun f _ ↦ by
      have hx : x.1 ∈ expandContractCut W' := subset_expandContractCut W' x.2
      simp [hx]
  rw [hzero, zero_add]
  refine sum_congr rfl fun x _ ↦ ?_
  have hx_mem : x.1 ∈ (expandContractCut W')ᶜ ↔ some x ∈ W'ᶜ := by
    simp [mem_expandContractCut, x.2]
  rw [Fintype.sum_option,
    ← Equiv.sum_comp (contractHomSomeNoneEquiv (Q := Q) U x).symm,
    Fintype.sum_sigma,
    sum_univ_split_finset U]
  congr 1
  · refine sum_congr rfl fun w _ ↦ sum_congr rfl fun f _ ↦ ?_
    have hw_mem : w.1 ∈ expandContractCut W' := subset_expandContractCut W' w.2
    simp [hx_mem, hnone, hw_mem]
  · refine sum_congr rfl fun y _ ↦ ?_
    rw [← Equiv.sum_comp (contractHomSomeSomeEquiv (Q := Q) U x y).symm]
    refine sum_congr rfl fun f _ ↦ ?_
    have hy_mem : y.1 ∈ expandContractCut W' ↔ some y ∈ W' := by
      simp [mem_expandContractCut, y.2]
    simp [hx_mem, hy_mem]

private lemma inSum_contractAssignment_none {V : Type*} {Q : V → V → Type*} [Fintype V]
    [DecidableEq V] [∀ a b, Fintype (Q a b)] (U : Finset V) (c : Assignment Q ℝ) :
    inSum (contractAssignment U c) none = cutInSum c U := by
  rw [← cutInSum_singleton_eq_inSum none (fun e ↦ ((isEmpty_contractHom_none U none).false e).elim),
    cutInSum_contractAssignment U c (mem_singleton_self none),
    expandContractCut_singleton_none]

private lemma cutInSum_single {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ a b, Fintype (Q a b)] {w v : V} (e : Q w v) (δ : ℝ) (W : Finset V) :
    cutInSum (Assignment.single e δ) W = if w ∉ W ∧ v ∈ W then δ else 0 := by
  classical
  rw [cutInSum_def, arrowSum_eq_sum_ite]
  have h1 : ∀ u : V, u ≠ w →
      (∑ b : V, ∑ f : Q u b, if u ∈ Wᶜ ∧ b ∈ W then Assignment.single e δ f else 0) = 0 :=
    fun u hu ↦ sum_eq_zero fun b _ ↦ sum_eq_zero fun f _ ↦ by
      have hne : (⟨u, b, f⟩ : Σ x y, Q x y) ≠ ⟨w, v, e⟩ := fun h ↦ hu (congrArg Sigma.fst h)
      simp [Assignment.single_apply_of_ne e δ hne]
  rw [Fintype.sum_eq_single w h1]
  have h2 : ∀ b : V, b ≠ v →
      (∑ f : Q w b, if w ∈ Wᶜ ∧ b ∈ W then Assignment.single e δ f else 0) = 0 :=
    fun b hb ↦ sum_eq_zero fun f _ ↦ by
      have hne : (⟨w, b, f⟩ : Σ x y, Q x y) ≠ ⟨w, v, e⟩ :=
        fun h ↦ hb (congrArg (fun p : Σ x y, Q x y ↦ p.2.1) h)
      simp [Assignment.single_apply_of_ne e δ hne]
  rw [Fintype.sum_eq_single v h2, Fintype.sum_eq_single e]
  · simp
  · intro f hf
    have hne : (⟨w, v, f⟩ : Σ x y, Q x y) ≠ ⟨w, v, e⟩ := fun h ↦ by
      cases h
      exact hf rfl
    simp [Assignment.single_apply_of_ne e δ hne]

private def liftContractAssignment {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    (U : Finset V) (p : Assignment (ContractHom (Q := Q) U) ℝ) : Assignment Q ℝ :=
  fun a b f ↦
    if ha : a ∈ U then 0
    else if hb : b ∈ U then p (ContractHom.enter (x := ⟨a, ha⟩) hb f)
    else p (ContractHom.inner (x := ⟨a, ha⟩) (y := ⟨b, hb⟩) f)

private lemma liftContractAssignment_of_mem {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {U : Finset V} (p : Assignment (ContractHom (Q := Q) U) ℝ) {a b : V} (ha : a ∈ U)
    (f : Q a b) :
    liftContractAssignment U p f = 0 := by
  simp [liftContractAssignment, ha]

private lemma liftContractAssignment_enter {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {U : Finset V} (p : Assignment (ContractHom (Q := Q) U) ℝ) {a b : V} (ha : a ∉ U)
    (hb : b ∈ U) (f : Q a b) :
    liftContractAssignment U p f = p (ContractHom.enter (x := ⟨a, ha⟩) hb f) := by
  simp [liftContractAssignment, ha, hb]

private lemma liftContractAssignment_inner {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {U : Finset V} (p : Assignment (ContractHom (Q := Q) U) ℝ) {a b : V} (ha : a ∉ U)
    (hb : b ∉ U) (f : Q a b) :
    liftContractAssignment U p f = p (ContractHom.inner (x := ⟨a, ha⟩) (y := ⟨b, hb⟩) f) := by
  simp [liftContractAssignment, ha, hb]

private lemma liftContractAssignment_nonneg {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {U : Finset V} {p : Assignment (ContractHom (Q := Q) U) ℝ} (hp : 0 ≤ p) :
    0 ≤ liftContractAssignment U p := fun a b f ↦ by
  change (0 : ℝ) ≤ liftContractAssignment U p f
  dsimp only [liftContractAssignment]
  split_ifs with ha hb
  · exact le_rfl
  · exact hp (some ⟨a, ha⟩) none (ContractHom.enter hb f)
  · exact hp (some ⟨a, ha⟩) (some ⟨b, hb⟩) (ContractHom.inner f)

private lemma liftContractAssignment_le {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {U : Finset V} {p : Assignment (ContractHom (Q := Q) U) ℝ} {c : Assignment Q ℝ}
    (hc : 0 ≤ c) (hle : p ≤ contractAssignment U c) :
    liftContractAssignment U p ≤ c := fun a b f ↦ by
  dsimp only [liftContractAssignment]
  split_ifs with ha hb
  · exact hc a b f
  · simpa using hle (some ⟨a, ha⟩) none (ContractHom.enter hb f)
  · simpa using hle (some ⟨a, ha⟩) (some ⟨b, hb⟩) (ContractHom.inner f)

private lemma inSum_liftContractAssignment_notMem {V : Type*} {Q : V → V → Type*} [Fintype V]
    [DecidableEq V] [∀ a b, Fintype (Q a b)] {U : Finset V}
    (p : Assignment (ContractHom (Q := Q) U) ℝ) {z : V} (hz : z ∉ U) :
    inSum (liftContractAssignment U p) z = inSum p (some ⟨z, hz⟩) := by
  rw [inSum_def, inSum_def, Fintype.sum_option,
    sum_eq_zero (fun e _ ↦ ((isEmpty_contractHom_none U _).false e).elim), zero_add,
    sum_univ_split_finset U]
  have hzero :
      (∑ a : {a : V // a ∈ U}, ∑ f : Q a.1 z, liftContractAssignment U p f) = 0 :=
    sum_eq_zero fun a _ ↦ sum_eq_zero fun f _ ↦ liftContractAssignment_of_mem p a.2 f
  rw [hzero, zero_add]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← Equiv.sum_comp (contractHomSomeSomeEquiv (Q := Q) U a ⟨z, hz⟩).symm]
  refine sum_congr rfl fun f _ ↦ ?_
  simp [liftContractAssignment_inner p a.2 hz f]

private lemma outSum_liftContractAssignment_notMem {V : Type*} {Q : V → V → Type*} [Fintype V]
    [DecidableEq V] [∀ a b, Fintype (Q a b)] {U : Finset V}
    (p : Assignment (ContractHom (Q := Q) U) ℝ) {z : V} (hz : z ∉ U) :
    outSum (liftContractAssignment U p) z = outSum p (some ⟨z, hz⟩) := by
  rw [outSum_def, outSum_def, Fintype.sum_option,
    ← Equiv.sum_comp (contractHomSomeNoneEquiv (Q := Q) U ⟨z, hz⟩).symm,
    Fintype.sum_sigma,
    sum_univ_split_finset U]
  congr 1
  · refine sum_congr rfl fun b _ ↦ sum_congr rfl fun f _ ↦ ?_
    simp [liftContractAssignment_enter p hz b.2 f]
  · refine sum_congr rfl fun b _ ↦ ?_
    rw [← Equiv.sum_comp (contractHomSomeSomeEquiv (Q := Q) U ⟨z, hz⟩ b).symm]
    refine sum_congr rfl fun f _ ↦ ?_
    simp [liftContractAssignment_inner p hz b.2 f]

private lemma outSum_liftContractAssignment_mem {V : Type*} {Q : V → V → Type*} [Fintype V]
    [DecidableEq V] [∀ a b, Fintype (Q a b)] {U : Finset V}
    (p : Assignment (ContractHom (Q := Q) U) ℝ) {z : V} (hz : z ∈ U) :
    outSum (liftContractAssignment U p) z = 0 := by
  rw [outSum_def]
  exact sum_eq_zero fun b _ ↦ sum_eq_zero fun f _ ↦ liftContractAssignment_of_mem p hz f

end ContractionFlowHelpers

/-! ### 2. Path Splitting at the Last Cut-Entering Arrow -/

section PathSplitting

private structure EnterSplit {V : Type*} (Q : V → V → Type*) (U : Finset V) (s t : V) where
  tail : V
  head : V
  tail_notMem : tail ∉ U
  head_mem : head ∈ U
  enterArrow : Q tail head
  pre : ArrowWalk Q s tail
  suf : ArrowWalk Q head t

private def splitAtLastEnter {V : Type*} {Q : V → V → Type*} [DecidableEq V] {U : Finset V}
    {s : V} (hs : s ∉ U) : ∀ {t : V}, t ∈ U → ArrowWalk Q s t → EnterSplit Q U s t
  | _, ht, @Quiver.Path.nil _ .(_) _ => (hs ht).elim
  | _, ht, @Quiver.Path.cons _ .(_) _ x _ q a =>
    if hx : x ∈ U then
      let res := splitAtLastEnter hs hx q
      ⟨res.tail, res.head, res.tail_notMem, res.head_mem, res.enterArrow, res.pre, res.suf.cons a⟩
    else
      ⟨x, _, hx, ht, a, q, ArrowWalk.nil _⟩

private lemma splitAtLastEnter_cons_of_mem {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {U : Finset V} {s x t : V} (hs : s ∉ U) (ht : t ∈ U) (q : ArrowWalk Q s x) (a : Q x t)
    (hx : x ∈ U) :
    splitAtLastEnter hs ht (q.cons a) =
      let res := splitAtLastEnter hs hx q
      ⟨res.tail, res.head, res.tail_notMem, res.head_mem, res.enterArrow, res.pre,
        res.suf.cons a⟩ := by
  conv_lhs => unfold splitAtLastEnter
  simp [hx]

private lemma splitAtLastEnter_cons_of_notMem {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {U : Finset V} {s x t : V} (hs : s ∉ U) (ht : t ∈ U) (q : ArrowWalk Q s x) (a : Q x t)
    (hx : x ∉ U) :
    splitAtLastEnter hs ht (q.cons a) = ⟨x, t, hx, ht, a, q, ArrowWalk.nil t⟩ := by
  conv_lhs => unfold splitAtLastEnter
  simp [hx]

private lemma splitAtLastEnter_comp {V : Type*} {Q : V → V → Type*} [DecidableEq V] {U : Finset V}
    {s : V} (hs : s ∉ U) : ∀ {t : V} (ht : t ∈ U) (w : ArrowWalk Q s t),
    let res := splitAtLastEnter hs ht w
    w = (res.pre.cons res.enterArrow).comp res.suf
  | _, ht, @Quiver.Path.nil _ .(_) _ => (hs ht).elim
  | _, ht, @Quiver.Path.cons _ .(_) _ x _ q a => by
    dsimp only
    by_cases hx : x ∈ U
    · rw [splitAtLastEnter_cons_of_mem hs ht q a hx]
      exact congrArg (fun p ↦ p.cons a) (splitAtLastEnter_comp hs hx q)
    · rw [splitAtLastEnter_cons_of_notMem hs ht q a hx]
      rfl

private lemma splitAtLastEnter_suf_vertices {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {U : Finset V} {s : V} (hs : s ∉ U) : ∀ {t : V} (ht : t ∈ U) (w : ArrowWalk Q s t),
    ∀ z ∈ (splitAtLastEnter hs ht w).suf.vertices, z ∈ U
  | _, ht, @Quiver.Path.nil _ .(_) _ => (hs ht).elim
  | _, ht, @Quiver.Path.cons _ .(_) _ x _ q a => by
    intro z hz
    by_cases hx : x ∈ U
    · rw [splitAtLastEnter_cons_of_mem hs ht q a hx] at hz
      dsimp only at hz
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hz
      exact hz.elim (splitAtLastEnter_suf_vertices hs hx q z) (fun hzt ↦ hzt ▸ ht)
    · rw [splitAtLastEnter_cons_of_notMem hs ht q a hx] at hz
      dsimp only at hz
      rw [ArrowWalk.vertices_nil, List.mem_singleton] at hz
      exact hz ▸ ht

private lemma target_mem_vertices {V : Type*} {Q : V → V → Type*} :
    ∀ {s t : V} (w : ArrowWalk Q s t), t ∈ w.vertices
  | _, _, @Quiver.Path.nil _ .(_) _ => by simp
  | _, _, @Quiver.Path.cons _ .(_) _ _ _ _ _ => by
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
    exact Or.inr rfl

private lemma target_mem_vertices_of_mem_arrows {V : Type*} {Q : V → V → Type*}
    {s t a b : V} (w : ArrowWalk Q s t) {f : Q a b} (hmem : ⟨a, b, f⟩ ∈ w.arrows) :
    b ∈ w.vertices := by
  rw [ArrowWalk.vertices_eq_cons_map_target_arrows]
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨a, b, f⟩, hmem, rfl⟩)

private noncomputable def enterAssign_of_walk {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {U : Finset V} {r v : V} (hrU : r ∉ U) (hvU : v ∈ U)
    (p : WeightedWalk Q ℝ) : Assignment Q ℝ :=
  if h : p.source = r ∧ p.target = v then
    let w : ArrowWalk Q r v := h.1 ▸ h.2 ▸ p.walk
    Assignment.single (splitAtLastEnter hrU hvU w).enterArrow p.weight
  else 0

private lemma enterAssign_of_walk_eq {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {U : Finset V} {r v : V} (hrU : r ∉ U) (hvU : v ∈ U)
    (w : ArrowWalk Q r v) (wt : ℝ) :
    enterAssign_of_walk hrU hvU ⟨r, v, w, wt⟩ =
      Assignment.single (splitAtLastEnter hrU hvU w).enterArrow wt := by
  unfold enterAssign_of_walk
  split_ifs with h
  · rfl
  · exact (h ⟨rfl, rfl⟩).elim

private def sufWalk_of_walk {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {U : Finset V} {r v : V} (hrU : r ∉ U) (hvU : v ∈ U)
    (p : WeightedWalk Q ℝ) : WeightedWalk Q ℝ :=
  if h : p.source = r ∧ p.target = v then
    let w : ArrowWalk Q r v := h.1 ▸ h.2 ▸ p.walk
    let res := splitAtLastEnter hrU hvU w
    ⟨res.head, v, res.suf, p.weight⟩
  else ⟨v, v, ArrowWalk.nil v, 0⟩

private lemma sufWalk_of_walk_eq {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {U : Finset V} {r v : V} (hrU : r ∉ U) (hvU : v ∈ U)
    (w : ArrowWalk Q r v) (wt : ℝ) :
    sufWalk_of_walk hrU hvU ⟨r, v, w, wt⟩ =
      ⟨(splitAtLastEnter hrU hvU w).head, v, (splitAtLastEnter hrU hvU w).suf, wt⟩ := by
  unfold sufWalk_of_walk
  split_ifs with h
  · rfl
  · exact (h ⟨rfl, rfl⟩).elim

private lemma enterAssign_and_sufWalk_props {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {U : Finset V} {r v : V} (hrU : r ∉ U) (hvU : v ∈ U)
    {p : WeightedWalk Q ℝ} (hp : p.walk.IsPath) (hw : 0 ≤ p.weight)
    (hsrc : p.source = r) (htar : p.target = v) :
    let q_ent := enterAssign_of_walk hrU hvU p
    let p_suf := sufWalk_of_walk hrU hvU p
    0 ≤ q_ent ∧
    0 ≤ p_suf.assignment ∧
    q_ent + p_suf.assignment ≤ p.assignment ∧
    (∀ a b (f : Q a b), a ∈ U → q_ent f = 0) ∧
    (∀ a b (f : Q a b), b ∉ U → q_ent f = 0) ∧
    (∀ a b (f : Q a b), (a ∉ U ∨ b ∉ U) → p_suf.assignment f = 0) ∧
    p_suf.walk.IsPath ∧
    p_suf.target = v ∧
    p_suf.weight = p.weight ∧
    (∀ [Fintype V] [∀ a b, Fintype (Q a b)] (z : V),
      inSum q_ent z = if p_suf.source = z then p.weight else 0) ∧
    (∀ a (f : Q a v), q_ent f + p_suf.assignment f = p.assignment f) := by
  classical
  rcases p with ⟨s, t, w, wt⟩
  dsimp only at hsrc htar hp hw ⊢
  subst s t
  rw [enterAssign_of_walk_eq, sufWalk_of_walk_eq]
  rcases hres : splitAtLastEnter hrU hvU w with ⟨x₀, y₀, hx₀, hy₀, a₀, pre, suf⟩
  dsimp only
  have hcomp : w = (pre.cons a₀).comp suf := by
    have hc := splitAtLastEnter_comp hrU hvU w
    dsimp only at hc
    rwa [hres] at hc
  have hsuf_vert : ∀ z ∈ suf.vertices, z ∈ U := by
    intro z hz
    have hv := splitAtLastEnter_suf_vertices hrU hvU w z
    rw [hres] at hv
    exact hv hz
  have hdecomp :
      walkAssignment w wt =
        walkAssignment pre wt + Assignment.single a₀ wt + walkAssignment suf wt := by
    rw [hcomp, walkAssignment_comp, walkAssignment_cons]
  have hsuf_path : suf.IsPath := by
    rw [hcomp] at hp
    exact hp.of_comp_right
  have hpre_zero_at_v : ∀ a (f : Q a v), walkAssignment pre wt f = 0 := by
    intro a f
    refine walkAssignment_eq_zero_of_notMem pre wt fun hmem ↦ ?_
    have hv_pre : v ∈ pre.vertices := target_mem_vertices_of_mem_arrows pre hmem
    have hv_suf : v ∈ suf.vertices := target_mem_vertices suf
    have hnodup : w.vertices.Nodup := (ArrowWalk.isPath_def w).mp hp
    rw [hcomp, ArrowWalk.vertices_comp, ArrowWalk.vertices_cons, List.concat_eq_append,
      List.dropLast_concat, List.nodup_append] at hnodup
    exact hnodup.2.2 v hv_pre v hv_suf rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hsuf_path, rfl, rfl, ?_, ?_⟩
  · intro a b f
    change (0 : ℝ) ≤ Assignment.single a₀ wt f
    by_cases h : (⟨a, b, f⟩ : Σ x y, Q x y) = ⟨x₀, y₀, a₀⟩
    · cases h; simp [hw]
    · simp [Assignment.single_apply_of_ne a₀ wt h]
  · rw [WeightedWalk.assignment_def]
    exact walkAssignment_nonneg suf hw
  · intro a b f
    rw [WeightedWalk.assignment_def, WeightedWalk.assignment_def, hdecomp]
    simp only [Pi.add_apply]
    have h0 : 0 ≤ walkAssignment pre wt f := walkAssignment_nonneg pre hw a b f
    linarith
  · intro a b f ha
    have hne : (⟨a, b, f⟩ : Σ x y, Q x y) ≠ ⟨x₀, y₀, a₀⟩ := fun h ↦ by
      have ha' : a = x₀ := congrArg Sigma.fst h
      exact hx₀ (ha' ▸ ha)
    exact Assignment.single_apply_of_ne a₀ wt hne
  · intro a b f hb
    have hne : (⟨a, b, f⟩ : Σ x y, Q x y) ≠ ⟨x₀, y₀, a₀⟩ := fun h ↦ by
      have hb' : b = y₀ := congrArg (fun q : Σ x y, Q x y ↦ q.2.1) h
      exact hb (hb' ▸ hy₀)
    exact Assignment.single_apply_of_ne a₀ wt hne
  · intro a b f hab
    rw [WeightedWalk.assignment_def]
    refine walkAssignment_eq_zero_of_notMem suf wt fun hmem ↦ ?_
    rcases hab with ha | hb
    · exact ha (hsuf_vert a (ArrowWalk.source_mem_vertices_of_mem_arrows suf hmem))
    · exact hb (hsuf_vert b (target_mem_vertices_of_mem_arrows suf hmem))
  · intro _ _ z
    rw [inSum_def]
    by_cases hyz : y₀ = z
    · subst hyz
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      rw [Fintype.sum_eq_single x₀ fun a ha ↦ sum_eq_zero fun f _ ↦ by
        have hne : (⟨a, y₀, f⟩ : Σ x y, Q x y) ≠ ⟨x₀, y₀, a₀⟩ := fun h ↦ ha (congrArg Sigma.fst h)
        exact Assignment.single_apply_of_ne a₀ wt hne]
      rw [Fintype.sum_eq_single a₀ fun f hf ↦ by
        have hne : (⟨x₀, y₀, f⟩ : Σ x y, Q x y) ≠ ⟨x₀, y₀, a₀⟩ := fun h ↦ by
          cases h; exact hf rfl
        exact Assignment.single_apply_of_ne a₀ wt hne]
      exact Assignment.single_apply_self a₀ wt
    · rw [ite_eq_right_iff.mpr fun h ↦ (hyz h).elim]
      refine sum_eq_zero fun a _ ↦ sum_eq_zero fun f _ ↦ ?_
      have hne : (⟨a, z, f⟩ : Σ x y, Q x y) ≠ ⟨x₀, y₀, a₀⟩ :=
        fun h ↦ hyz (congrArg (fun q : Σ x y, Q x y ↦ q.2.1) h).symm
      exact Assignment.single_apply_of_ne a₀ wt hne
  · intro a f
    rw [WeightedWalk.assignment_def, WeightedWalk.assignment_def, hdecomp]
    simp only [Pi.add_apply, hpre_zero_at_v a f, zero_add]

end PathSplitting

/-! ### 3. Fractional Polygammoid Augmentation Lemma -/

section EpsilonLemma

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V]
  [∀ a b, Fintype (Q a b)] [∀ a b, DecidableEq (Q a b)]

/-- Uniform version of the fractional polygammoid augmentation lemma: when
`flowConn y r u < flowConn x r u` for `u ≠ r` (`0 ≤ y`), there exist an arrow `e : Q w v`
(`v ≠ r`) and `ε > 0` with `ε ≤ x e - y e` such that for every `0 ≤ ε' ≤ ε`,
`polygammoid (y + Assignment.single e ε') r v` consists of `s + Pi.single ⟨w, e⟩ δ` for
`s ∈ polygammoid y r v` and `0 ≤ δ ≤ ε'`. Note `0 ≤ x` is not required for `x`. -/
theorem epsilon_lemma_forall_le {x y : Assignment Q ℝ} (hy : 0 ≤ y)
    {r u : V} (hu : u ≠ r) (hlt : flowConn y r u < flowConn x r u) :
    ∃ (w v : V) (e : Q w v) (ε : ℝ),
      v ≠ r ∧ 0 < ε ∧ ε ≤ x e - y e ∧
      ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε →
        polygammoid (y + Assignment.single e ε') r v =
          {s' | ∃ s ∈ polygammoid y r v, ∃ δ : ℝ,
            0 ≤ δ ∧ δ ≤ ε' ∧ s' = s + Pi.single ⟨w, e⟩ δ} := by
  let U := maxTightSetFlow hy hu
  have htight := isTightSetFlow_maxTightSetFlow hy hu
  change u ∈ U ∧ r ∉ U ∧ cutInSum y U = flowConn y r u ∧
    (∀ W : Finset V, U ⊆ W → r ∉ W → W ≠ U → cutInSum y U < cutInSum y W) at htight
  obtain ⟨huU, hrU, hcutU, hstrict⟩ := htight
  have hcut_lt : cutInSum y U < cutInSum x U :=
    hcutU.trans_lt (hlt.trans_le (flowConn_le_cutInSum x huU hrU))
  obtain ⟨w, hwU, v, hvU, e, hyxe⟩ : ∃ w ∉ U, ∃ v ∈ U, ∃ e : Q w v, y e < x e := by
    by_contra! hle
    have hcut_le : cutInSum x U ≤ cutInSum y U := by
      rw [cutInSum_def, cutInSum_def, arrowSum_eq_sum_ite, arrowSum_eq_sum_ite]
      refine sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ sum_le_sum fun f _ ↦ ?_
      split_ifs with hab
      · exact hle a (mem_compl.mp hab.1) b hab.2 f
      · exact le_rfl
    exact not_le_of_gt hcut_lt hcut_le
  have hvr : v ≠ r := fun h ↦ hrU (h ▸ hvU)
  let strictCuts : Finset (Finset V) := univ.filter fun W ↦ U ⊆ W ∧ r ∉ W ∧ W ≠ U
  let ε : ℝ :=
    if hne : strictCuts.Nonempty then
      min (x e - y e) (strictCuts.inf' hne fun W ↦ cutInSum y W - cutInSum y U)
    else x e - y e
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with hne
    · refine lt_min (sub_pos.mpr hyxe) ((lt_inf'_iff hne).mpr fun W hW ↦ ?_)
      obtain ⟨_, hUW, hrW, hneU⟩ := mem_filter.mp hW
      exact sub_pos.mpr (hstrict W hUW hrW hneU)
    · exact sub_pos.mpr hyxe
  have hε_le_xy : ε ≤ x e - y e := by
    dsimp only [ε]
    split_ifs with hne
    · exact min_le_left _ _
    · exact le_rfl
  have hε_le_cut : ∀ W : Finset V, U ⊆ W → r ∉ W → W ≠ U → ε ≤ cutInSum y W - cutInSum y U := by
    intro W hUW hrW hneU
    have hmem : W ∈ strictCuts := mem_filter.mpr ⟨mem_univ W, hUW, hrW, hneU⟩
    have hne : strictCuts.Nonempty := ⟨W, hmem⟩
    simp only [ε, hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (inf'_le _ hmem)
  refine ⟨w, v, e, ε, hvr, hε_pos, hε_le_xy, fun ε' hε'0 hε'ε ↦ ?_⟩
  ext t
  constructor
  · exact mem_polygammoid_add_single_imp hy hvr e hε'0
  · rintro ⟨s, hs, δ, hδ0, hδε', rfl⟩
    let yε := y + Assignment.single e ε'
    have hyε0 : 0 ≤ yε := add_nonneg hy fun a b f ↦ by
      change (0 : ℝ) ≤ Assignment.single e ε' f
      by_cases h : (⟨a, b, f⟩ : Σ x' y', Q x' y') = ⟨w, v, e⟩
      · cases h; simp [hε'0]
      · simp [Assignment.single_apply_of_ne e ε' h]
    let c' := contractAssignment U yε
    have hc'0 : 0 ≤ c' := contractAssignment_nonneg U hyε0
    let r' : Option {z : V // z ∉ U} := some ⟨r, hrU⟩
    have hnone_ne : (none : Option {z : V // z ∉ U}) ≠ r' := by simp [r']
    have hin_c' : inSum c' none = cutInSum y U + ε' := by
      rw [inSum_contractAssignment_none, cutInSum_add, cutInSum_single]
      simp [hwU, hvU]
    have hfc_c' : flowConn c' r' none = inSum c' none := by
      refine le_antisymm (flowConn_le_inSum hc'0 r' none) ?_
      obtain ⟨W', hnoneW', hr'W', hW'⟩ := exists_cutInSum_eq_flowConn c' hnone_ne
      rw [← hW', cutInSum_contractAssignment U yε hnoneW', hin_c']
      let W := expandContractCut W'
      have hUW : U ⊆ W := subset_expandContractCut W'
      have hrW : r ∉ W := notMem_expandContractCut_of_notMem hrU hr'W'
      by_cases hWU : W = U
      · change cutInSum y U + ε' ≤ cutInSum yε W
        rw [hWU, cutInSum_add, cutInSum_single]
        simp [hwU, hvU]
      · have hle1 : ε' ≤ cutInSum y W - cutInSum y U := hε'ε.trans (hε_le_cut W hUW hrW hWU)
        have hle2 : cutInSum y W ≤ cutInSum yε W :=
          cutInSum_mono (fun a b f ↦ le_add_of_nonneg_right (by
            by_cases h : (⟨a, b, f⟩ : Σ x' y', Q x' y') = ⟨w, v, e⟩
            · cases h; simp [hε'0]
            · simp [Assignment.single_apply_of_ne e ε' h])) W
        linarith
    obtain ⟨p_c, hp_c, hp_cle, hp_amt⟩ := exists_isDirectedFlow_eq_flowConn hc'0 r' none
    have hin_pc : inRestriction none p_c = inRestriction none c' := by
      have hsum_eq : inSum p_c none = inSum c' none := by
        rw [inSum_eq_flowAmount_of_isDirectedFlow hp_c, hp_amt, hfc_c']
      rw [inSum_def, inSum_def] at hsum_eq
      have hterm := (sum_eq_sum_iff_of_le fun a _ ↦
        sum_le_sum fun f _ ↦ hp_cle a none f).mp hsum_eq
      funext ⟨a, f⟩
      rw [inRestriction_apply, inRestriction_apply]
      exact (sum_eq_sum_iff_of_le fun f' _ ↦ hp_cle a none f').mp (hterm a (mem_univ a))
        f (mem_univ f)
    have hc'_mem : inRestriction none c' ∈ polygammoid c' r' none :=
      mem_polygammoid_iff.mpr ⟨p_c, hp_c, hp_cle, hin_pc⟩
    obtain ⟨q₀, hq₀, hq₀y, hq₀s⟩ := mem_polygammoid_iff.mp hs
    obtain ⟨D, hq_flow, hq_le_q₀, -, hq_in⟩ := hq₀.pathDecomposition
    have hq_y : D.pathAssignment ≤ y := hq_le_q₀.trans hq₀y
    have hq_s : inRestriction v D.pathAssignment = s := hq_in.trans hq₀s
    let L_ent : List (Assignment Q ℝ) := D.paths.map (enterAssign_of_walk hrU hvU)
    let L_suf : List (WeightedWalk Q ℝ) := D.paths.map (sufWalk_of_walk hrU hvU)
    let q_enter : Assignment Q ℝ := L_ent.sum + Assignment.single e δ
    let q_int : Assignment Q ℝ := (L_suf.map WeightedWalk.assignment).sum
    have hp_props := fun {p : WeightedWalk Q ℝ} (hp : p ∈ D.paths) ↦
      enterAssign_and_sufWalk_props hrU hvU (D.isPath_walk p hp)
        (D.weight_pos_of_mem_paths p hp).le
        (hq₀.source_eq_of_mem_paths D hp)
        (hq₀.target_eq_of_mem_paths D hp)
    have hLent_nonneg : 0 ≤ L_ent.sum :=
      List.sum_nonneg fun a ha ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        exact (hp_props hp).1
    have hq_int_nonneg : 0 ≤ q_int :=
      List.sum_nonneg fun a ha ↦ by
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp ha
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq'
        exact (hp_props hp).2.1
    have hsum_le_path : L_ent.sum + q_int ≤ D.pathAssignment := by
      intro a b f
      rw [D.pathAssignment_def]
      simp only [L_ent, q_int, L_suf, Pi.add_apply, Pi.list_sum_apply, List.map_map,
        Function.comp_def, ← List.sum_map_add]
      refine List.sum_le_sum fun p hp ↦ ?_
      exact (hp_props hp).2.2.1 a b f
    have hq_enter_nonneg : 0 ≤ q_enter :=
      add_nonneg hLent_nonneg fun a b f ↦ by
        change (0 : ℝ) ≤ Assignment.single e δ f
        by_cases h : (⟨a, b, f⟩ : Σ x' y', Q x' y') = ⟨w, v, e⟩
        · cases h; simp [hδ0]
        · simp [Assignment.single_apply_of_ne e δ h]
    have hq_enter_le : q_enter ≤ yε := fun a b f ↦ by
      simp only [q_enter, yε, Pi.add_apply]
      refine add_le_add ?_ ?_
      · have h1 : L_ent.sum f + q_int f ≤ D.pathAssignment f := hsum_le_path a b f
        have h2 : (0 : ℝ) ≤ q_int f := hq_int_nonneg a b f
        have h3 : D.pathAssignment f ≤ y f := hq_y a b f
        linarith
      · by_cases h : (⟨a, b, f⟩ : Σ x' y', Q x' y') = ⟨w, v, e⟩
        · cases h; simp [hδε']
        · simp [Assignment.single_apply_of_ne e _ h]
    let g_want : (Σ a : Option {z : V // z ∉ U}, ContractHom (Q := Q) U a none) → ℝ :=
      fun ⟨a, f⟩ ↦
        match a, f with
        | some _, .enter _ f₀ => q_enter f₀
    have hg0 : 0 ≤ g_want := fun ⟨a, f⟩ ↦ by
      change (0 : ℝ) ≤ g_want ⟨a, f⟩
      cases f with
      | enter _ f₀ => exact hq_enter_nonneg _ _ f₀
    have hgle : g_want ≤ inRestriction none c' := fun ⟨a, f⟩ ↦ by
      cases f with
      | enter _ f₀ =>
        rw [inRestriction_apply]
        dsimp only [c', g_want]
        rw [contractAssignment_enter]
        exact hq_enter_le _ _ f₀
    obtain ⟨p'_c, hp'_c, hp'_cle, hp'_res⟩ :=
      mem_polygammoid_iff.mp (polygammoid_down_closed hc'_mem hg0 hgle)
    let p' : Assignment Q ℝ := liftContractAssignment U p'_c
    let z_new : Assignment Q ℝ := p' + q_int
    have hp'0 : 0 ≤ p' := liftContractAssignment_nonneg hp'_c.nonneg
    have hp'_le_yε : p' ≤ yε := liftContractAssignment_le hyε0 hp'_cle
    have hp'_enter_eq : ∀ {a b : V} (ha : a ∉ U) (hb : b ∈ U) (f : Q a b),
        p' f = q_enter f := by
      intro a b ha hb f
      dsimp only [p']
      rw [liftContractAssignment_enter p'_c ha hb f]
      have h := congrFun hp'_res ⟨some ⟨a, ha⟩, ContractHom.enter hb f⟩
      simpa [inRestriction_apply, g_want] using h
    have hq_enter_tail_mem : ∀ {a b : V} (ha : a ∈ U) (f : Q a b), q_enter f = 0 := by
      intro a b ha f
      simp only [q_enter, L_ent, Pi.add_apply, Pi.list_sum_apply, List.map_map, Function.comp_def]
      have h1 : (D.paths.map fun x ↦ enterAssign_of_walk hrU hvU x f).sum = 0 :=
        List.sum_eq_zero fun val hval ↦ by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hval
          exact (hp_props hp).2.2.2.1 a b f ha
      have hne : (⟨a, b, f⟩ : Σ x' y', Q x' y') ≠ ⟨w, v, e⟩ := fun h ↦ by
        have ha' : a = w := congrArg Sigma.fst h
        exact hwU (ha' ▸ ha)
      rw [h1, Assignment.single_apply_of_ne e δ hne, add_zero]
    have hq_int_outside : ∀ {a b : V} (hab : a ∉ U ∨ b ∉ U) (f : Q a b), q_int f = 0 := by
      intro a b hab f
      simp only [q_int, L_suf, Pi.list_sum_apply, List.map_map, Function.comp_def]
      refine List.sum_eq_zero fun val hval ↦ ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hval
      exact (hp_props hp).2.2.2.2.2.1 a b f hab
    have hz_le : z_new ≤ yε := fun a b f ↦ by
      dsimp only [z_new, p', Pi.add_apply]
      by_cases ha : a ∈ U
      · rw [liftContractAssignment_of_mem p'_c ha f, zero_add]
        have h1 : L_ent.sum f + q_int f ≤ D.pathAssignment f := hsum_le_path a b f
        have h2 : (0 : ℝ) ≤ L_ent.sum f := hLent_nonneg a b f
        have h3 : D.pathAssignment f ≤ y f := hq_y a b f
        have h4 : (0 : ℝ) ≤ Assignment.single e ε' f := by
          by_cases h : (⟨a, b, f⟩ : Σ x' y', Q x' y') = ⟨w, v, e⟩
          · cases h; simp [hε'0]
          · simp [Assignment.single_apply_of_ne e ε' h]
        dsimp only [yε, Pi.add_apply]
        linarith
      · rw [hq_int_outside (Or.inl ha) f, add_zero]
        exact hp'_le_yε a b f
    have hin_qint_notMem : ∀ {z : V}, z ∉ U → inSum q_int z = 0 := fun {z} hz ↦ by
      rw [inSum_def]
      exact sum_eq_zero fun a _ ↦ sum_eq_zero fun f _ ↦ hq_int_outside (Or.inr hz) f
    have hout_qint_notMem : ∀ {z : V}, z ∉ U → outSum q_int z = 0 := fun {z} hz ↦ by
      rw [outSum_def]
      exact sum_eq_zero fun b _ ↦ sum_eq_zero fun f _ ↦ hq_int_outside (Or.inl hz) f
    have hin_root : inSum z_new r = 0 := by
      rw [inSum_add, hin_qint_notMem hrU, add_zero,
        inSum_liftContractAssignment_notMem p'_c hrU]
      exact hp'_c.inSum_root
    have hout_sink : outSum z_new v = 0 := by
      rw [outSum_add, outSum_liftContractAssignment_mem p'_c hvU, zero_add, outSum_def]
      refine sum_eq_zero fun b _ ↦ sum_eq_zero fun f _ ↦ ?_
      simp only [q_int, L_suf, Pi.list_sum_apply, List.map_map, Function.comp_def]
      refine List.sum_eq_zero fun val hval ↦ ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hval
      have hpath_suf : (sufWalk_of_walk hrU hvU p).walk.IsPath :=
        (hp_props hp).2.2.2.2.2.2.1
      have htar_suf : (sufWalk_of_walk hrU hvU p).target = v :=
        (hp_props hp).2.2.2.2.2.2.2.1
      rcases hsuf : sufWalk_of_walk hrU hvU p with ⟨s₁, t₁, w₁, wt₁⟩
      rw [hsuf] at hpath_suf htar_suf
      dsimp only at hpath_suf htar_suf
      subst t₁
      rw [WeightedWalk.assignment_def]
      exact walkAssignment_eq_zero_of_notMem w₁ wt₁ fun hmem ↦
        hpath_suf.fst_ne_of_mem_arrows hmem rfl
    have hconserve : ∀ z : V, z ≠ r → z ≠ v → inSum z_new z = outSum z_new z := by
      intro z hzr hzv
      by_cases hzU : z ∈ U
      · rw [inSum_add, outSum_add, outSum_liftContractAssignment_mem p'_c hzU, zero_add]
        have hin_p'_eq : inSum p' z = inSum q_enter z := by
          rw [inSum_def, inSum_def]
          refine sum_congr rfl fun a _ ↦ sum_congr rfl fun f _ ↦ ?_
          by_cases haU : a ∈ U
          · dsimp only [p']
            rw [liftContractAssignment_of_mem p'_c haU f, hq_enter_tail_mem haU f]
          · exact hp'_enter_eq haU hzU f
        have hin_single_z : inSum (Assignment.single e δ) z = 0 := by
          rw [inSum_def]
          refine sum_eq_zero fun a _ ↦ sum_eq_zero fun f _ ↦ ?_
          have hne : (⟨a, z, f⟩ : Σ x' y', Q x' y') ≠ ⟨w, v, e⟩ :=
            fun h ↦ hzv (congrArg (fun q : Σ x' y', Q x' y' ↦ q.2.1) h)
          exact Assignment.single_apply_of_ne e δ hne
        have hin_qenter_z :
            inSum q_enter z =
              ((L_suf.filter fun q' ↦ q'.source = z).map WeightedWalk.weight).sum := by
          rw [inSum_add, hin_single_z, add_zero]
          have hind : ∀ (ps : List (WeightedWalk Q ℝ)), (∀ p ∈ ps, p ∈ D.paths) →
              inSum (ps.map (enterAssign_of_walk hrU hvU)).sum z =
                (((ps.map (sufWalk_of_walk hrU hvU)).filter fun q' ↦ q'.source = z).map
                  WeightedWalk.weight).sum := by
            intro ps hsub
            induction ps with
            | nil => simp
            | cons p ps ih =>
              have hp_in : p ∈ D.paths := hsub p List.mem_cons_self
              have hps_in : ∀ q' ∈ ps, q' ∈ D.paths :=
                fun q' hq' ↦ hsub q' (List.mem_cons_of_mem _ hq')
              have hin_p := (hp_props hp_in).2.2.2.2.2.2.2.2.2.1 z
              have hwt_p := (hp_props hp_in).2.2.2.2.2.2.2.2.1
              simp only [List.map_cons, List.sum_cons, inSum_add, ih hps_in, List.filter_cons]
              by_cases hsz : (sufWalk_of_walk hrU hvU p).source = z
              · simp [hsz, hin_p, hwt_p]
              · simp [hsz, hin_p]
          exact hind D.paths fun _ h ↦ h
        have hexc_qint := WeightedWalk.excessAt_sum_map_assignment L_suf z
        have htar_nil : (L_suf.filter fun q' ↦ q'.target = z) = [] :=
          List.filter_eq_nil_iff.mpr fun q' hq' ↦ by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq'
            have ht := (hp_props hp).2.2.2.2.2.2.2.1
            simp [ht, hzv.symm]
        rw [htar_nil] at hexc_qint
        simp only [List.map_nil, List.sum_nil, zero_sub] at hexc_qint
        rw [excessAt_eq_inSum_sub_outSum] at hexc_qint
        change inSum p' z + inSum q_int z = outSum q_int z
        linarith [hin_p'_eq, hin_qenter_z, hexc_qint]
      · rw [inSum_add, outSum_add, hin_qint_notMem hzU, hout_qint_notMem hzU, add_zero, add_zero,
          inSum_liftContractAssignment_notMem p'_c hzU,
          outSum_liftContractAssignment_notMem p'_c hzU]
        have hne_r : (some ⟨z, hzU⟩ : Option {x : V // x ∉ U}) ≠ r' :=
          fun h ↦ hzr (Subtype.ext_iff.mp (Option.some.inj h))
        exact hp'_c.conserve hne_r (by simp)
    refine mem_polygammoid_iff.mpr
      ⟨z_new, isDirectedFlow_iff.mpr ⟨add_nonneg hp'0 hq_int_nonneg, hconserve, hin_root,
        hout_sink⟩, hz_le, funext fun ⟨a, f⟩ ↦ ?_⟩
    rw [inRestriction_apply, Pi.add_apply]
    have hp'_eq_qenter : p' f = q_enter f := by
      by_cases haU : a ∈ U
      · dsimp only [p']
        rw [liftContractAssignment_of_mem p'_c haU f, hq_enter_tail_mem haU f]
      · exact hp'_enter_eq haU hvU f
    change p' f + q_int f =
      s ⟨a, f⟩ + Pi.single (M := fun _ : Σ u : V, Q u v ↦ ℝ) ⟨w, e⟩ δ ⟨a, f⟩
    rw [hp'_eq_qenter]
    have hsingle_eq :
        Assignment.single e δ f =
          Pi.single (M := fun _ : Σ u : V, Q u v ↦ ℝ) ⟨w, e⟩ δ ⟨a, f⟩ := by
      have h := congrFun (inRestriction_single e δ) ⟨a, f⟩
      simpa only [inRestriction_apply] using h
    dsimp only [q_enter, Pi.add_apply]
    rw [hsingle_eq, add_right_comm]
    congr 1
    have hs_eq : s ⟨a, f⟩ = D.pathAssignment f := by
      rw [← hq_s, inRestriction_apply]
    rw [hs_eq, D.pathAssignment_def]
    simp only [L_ent, q_int, L_suf, Pi.list_sum_apply, List.map_map, Function.comp_def,
      ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
    exact (hp_props hp).2.2.2.2.2.2.2.2.2.2 a f

/-- Fractional polygammoid augmentation lemma: if `flowConn y r u < flowConn x r u` for `u ≠ r`
(`0 ≤ y`), there exist an arrow `e : Q w v` (`v ≠ r`) and `ε > 0` with `ε ≤ x e - y e` such that
`polygammoid (y + Assignment.single e ε) r v` equals
`{s + Pi.single ⟨w, e⟩ δ | s ∈ polygammoid y r v ∧ 0 ≤ δ ≤ ε}`. -/
theorem epsilon_lemma {x y : Assignment Q ℝ} (hy : 0 ≤ y)
    {r u : V} (hu : u ≠ r) (hlt : flowConn y r u < flowConn x r u) :
    ∃ (w v : V) (e : Q w v) (ε : ℝ),
      v ≠ r ∧ 0 < ε ∧ ε ≤ x e - y e ∧
      polygammoid (y + Assignment.single e ε) r v =
        {s' | ∃ s ∈ polygammoid y r v, ∃ δ : ℝ,
          0 ≤ δ ∧ δ ≤ ε ∧ s' = s + Pi.single ⟨w, e⟩ δ} := by
  obtain ⟨w, v, e, ε, hvr, hε, hεxy, hunif⟩ := epsilon_lemma_forall_le hy hu hlt
  exact ⟨w, v, e, ε, hvr, hε, hεxy, hunif ε hε.le le_rfl⟩

end EpsilonLemma

end Papers.arxiv_2008_09107
