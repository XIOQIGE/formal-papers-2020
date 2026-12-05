module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Dey, Suman Kalyan Maity, Sourav
   Medya, Arlei Silva, "Network Robustness via Global k-cores", arXiv:2012.10036,
   https://arxiv.org/abs/2012.10036. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10036.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Forest Leaf-Peeling Dynamic Program for TMCV (`arXiv:2012.10036`, Theorem 4)

Formalizes the structural characterization of TMCV on forests (`D(G) ≤ 1`) and proves exact
optimality (`forestDP_eq_opt`) of the executable bottom-up leaf-peeling dynamic program `forestDP`:

- **Forest characterization (`mem_affectedVertices_iff_of_degeneracy_le_one`)**: when
  `G.degeneracy ≤ 1` (equivalently `G.IsAcyclic`), a vertex `v` is affected by deleting `B` if and
  only if `v ∉ B`, `0 < G.degree v`, and every neighbor of `v` belongs to `B`.
- **Leaf-peeling DP (`forestDP`)**: encodes `Option ℕ` values as `0` (`none`, infeasible) and
  `k + 1` (`some k`, feasible with `k` affected strict descendants), maintaining for each unpeeled
  vertex `u` three length-`(n + 1)` vectors `(del, allChDel, hasAliveCh)` over deletion budgets
  `0, ..., n`. Each peeling step folds a leaf `u` (remaining degree `≤ 1`) into its unique
  remaining neighbor `p` or merges a finished tree component into `compAcc`.
- **Exact optimality (`forestDP_eq_opt`)**: for every `x : TMCVInstance` with `x.degeneracy ≤ 1`,
  `forestDP x = x.opt`.
-/

public section

namespace Papers.arxiv_2012_10036

open Finset SimpleGraph Cslib.Complexity

section ForestCharacterization

variable {V : Type*}

/-- Every vertex in a graph of degeneracy at most `1` has coreness at most `1`. -/
theorem coreness_le_one_of_degeneracy_le_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : G.degeneracy ≤ 1) (v : V) :
    coreness G v ≤ 1 := by
  have hle : coreness G v ≤ G.degeneracy := by
    rw [degeneracy_eq_sup_coreness]
    exact Finset.le_sup (f := coreness G) (Finset.mem_univ v)
  exact hle.trans hdeg

/-- In a graph of degeneracy at most `1`, a vertex has coreness `1` iff its degree is positive. -/
theorem coreness_eq_one_iff_of_degeneracy_le_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : G.degeneracy ≤ 1) (v : V) :
    coreness G v = 1 ↔ 0 < G.degree v := by
  have hle1 := coreness_le_one_of_degeneracy_le_one hdeg v
  constructor
  · intro hc
    have := coreness_le_degree G v
    omega
  · intro hpos
    rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at hpos
    obtain ⟨w, hw⟩ := hpos
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    have hsub : ({v, w} : Finset V) ⊆ kCoreVerts G 1 := by
      refine subset_kCoreVerts_of_minDegree fun u hu => ?_
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self w), hadj⟩⟩
      · rw [Finset.mem_singleton.mp hu']
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
          ⟨Finset.mem_insert_self v {w}, hadj.symm⟩⟩
    have hge1 : 1 ≤ coreness G v :=
      (mem_kCoreVerts_iff_le_coreness G v 1).mp (hsub (Finset.mem_insert_self v {w}))
    omega

/-- **Exact characterization of affected vertices in forests (`D(G) ≤ 1`)**: deleting `B` affects
`v` iff `v` survives, has at least one neighbor in `G`, and every neighbor of `v` lies in `B`. -/
theorem mem_affectedVertices_iff_of_degeneracy_le_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : G.degeneracy ≤ 1) (B : Finset V) (v : V) :
    v ∈ affectedVertices G B ↔ v ∉ B ∧ 0 < G.degree v ∧ ∀ w : V, G.Adj v w → w ∈ B := by
  have hdel_deg : (deleteGraph G B).degeneracy ≤ 1 := by
    let emb : deleteGraph G B ↪g G :=
      { toFun := Subtype.val
        inj' := Subtype.val_injective
        map_rel_iff' := Iff.rfl }
    exact (SimpleGraph.degeneracy_le_of_embedding emb).trans hdeg
  rw [mem_affectedVertices_iff]
  constructor
  · rintro ⟨hvB, hlt⟩
    have hcG : coreness G v ≤ 1 := coreness_le_one_of_degeneracy_le_one hdeg v
    have hcG1 : coreness G v = 1 := by omega
    have hcDel0 : coreness (deleteGraph G B) ⟨v, hvB⟩ = 0 := by omega
    refine ⟨hvB, (coreness_eq_one_iff_of_degeneracy_le_one hdeg v).mp hcG1, ?_⟩
    intro w hadj
    by_contra hwB
    have hposDel : 0 < (deleteGraph G B).degree ⟨v, hvB⟩ := by
      rw [← (deleteGraph G B).card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨⟨w, hwB⟩,
        ((deleteGraph G B).mem_neighborFinset ⟨v, hvB⟩ ⟨w, hwB⟩).mpr hadj⟩
    have hcDel1 := (coreness_eq_one_iff_of_degeneracy_le_one hdel_deg ⟨v, hvB⟩).mpr hposDel
    omega
  · rintro ⟨hvB, hpos, hall⟩
    refine ⟨hvB, ?_⟩
    have hcG1 : coreness G v = 1 :=
      (coreness_eq_one_iff_of_degeneracy_le_one hdeg v).mpr hpos
    have hdeg0 : (deleteGraph G B).degree ⟨v, hvB⟩ = 0 := by
      rw [← (deleteGraph G B).card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hadj : G.Adj v w.1 := ((deleteGraph G B).mem_neighborFinset ⟨v, hvB⟩ w).mp hw
      exact w.2 (hall w.1 hadj)
    have hcDel0 : coreness (deleteGraph G B) ⟨v, hvB⟩ = 0 := by
      have hle := coreness_le_degree (deleteGraph G B) ⟨v, hvB⟩
      omega
    omega

end ForestCharacterization

/-! ### Executable Forest Leaf-Peeling Dynamic Program -/

section ExecutableForestDP

/-- DP table entry for a single unpeeled vertex: `(del, allChDel, hasAliveCh)`, where each list
has length `n + 1` and stores `0` for infeasible (`none`) or `val + 1` for feasible (`some val`). -/
abbrev DPNodeTable := List ℕ × (List ℕ × List ℕ)

/-- Peeling DP state `(rem, (tbl, compAcc))`. -/
abbrev DPState := List ℕ × (List DPNodeTable × List ℕ)

/-- Capped optional addition on `Option ℕ` encoded as `0 ↦ none`, `k + 1 ↦ some k`. -/
@[expose] def dpOptAdd (cap a b : ℕ) : ℕ :=
  if a == 0 || b == 0 then 0 else min cap (a + b - 1)

/-- Capped optional increment on `Option ℕ` encoded as `0 ↦ none`, `k + 1 ↦ some k`. -/
@[expose] def dpOptAdd1 (cap a : ℕ) : ℕ :=
  if a == 0 then 0 else min cap (a + 1)

/-- Pointwise maximum of two DP vectors of length `n + 1`. -/
@[expose] def dpMaxVec (n : ℕ) (f g : List ℕ) : List ℕ :=
  (List.range (n + 1)).map fun c => max (f.getD c 0) (g.getD c 0)

/-- Optional `+ 1` applied to every entry of a DP vector of length `n + 1`. -/
@[expose] def dpAdd1Vec (n : ℕ) (f : List ℕ) : List ℕ :=
  (List.range (n + 1)).map fun c => dpOptAdd1 (n + 1) (f.getD c 0)

/-- Capped max-plus convolution of two DP vectors of length `n + 1`. -/
@[expose] def dpConv (n : ℕ) (f g : List ℕ) : List ℕ :=
  (List.range (n + 1)).map fun c =>
    ((List.range (c + 1)).map fun i => dpOptAdd (n + 1) (f.getD i 0) (g.getD (c - i) 0)).foldl max 0

/-- Initial empty-subtree DP table for vertex `u`: `del[1] = some 0` if `u ∈ Γ`, `allChDel[0] =
some 0`, and `hasAliveCh = none`. -/
@[expose] def dpInitNode (n : ℕ) (isCand : Bool) : DPNodeTable :=
  let del := (List.range (n + 1)).map fun c => if isCand && (c == 1) then 1 else 0
  let allCh := (List.range (n + 1)).map fun c => if c == 0 then 1 else 0
  let hasAl := (List.range (n + 1)).map fun _ => 0
  (del, (allCh, hasAl))

/-- Default all-infeasible DP node table of length `n + 1`. -/
@[expose] def dpZeroNode (n : ℕ) : DPNodeTable :=
  let z := (List.range (n + 1)).map fun _ => 0
  (z, (z, z))

/-- Fold peeled child table `uTbl` into parent table `pTbl`. -/
@[expose] def dpFoldChild (n : ℕ) (pTbl uTbl : DPNodeTable) : DPNodeTable :=
  let bestWhenPDel := dpMaxVec n uTbl.1 (dpMaxVec n (dpAdd1Vec n uTbl.2.1) uTbl.2.2)
  let uAlive := dpMaxVec n uTbl.2.1 uTbl.2.2
  let uAny := dpMaxVec n uTbl.1 uAlive
  let newDel := dpConv n pTbl.1 bestWhenPDel
  let newAllCh := dpConv n pTbl.2.1 uTbl.1
  let newHasAl := dpMaxVec n (dpConv n pTbl.2.2 uAny) (dpConv n pTbl.2.1 uAlive)
  (newDel, (newAllCh, newHasAl))

/-- Collapse a finished component root `rTbl` into a single component DP vector. -/
@[expose] def dpFinishComp (n : ℕ) (hasEdge : Bool) (rTbl : DPNodeTable) : List ℕ :=
  let mid := if hasEdge then dpAdd1Vec n rTbl.2.1 else rTbl.2.1
  dpMaxVec n rTbl.1 (dpMaxVec n mid rTbl.2.2)

/-- Initial leaf-peeling DP state for a TMCV instance `x`. -/
@[expose] def forestDPInit (x : TMCVInstance) : DPState :=
  let V := x.graph.distinctVertices
  let n := V.length
  let rem := List.range n
  let tbl := (List.range n).map fun u => dpInitNode n (decide (V.getD u 0 ∈ x.candidates))
  let compAcc := (List.range (n + 1)).map fun c => if c == 0 then 1 else 0
  (rem, (tbl, compAcc))

/-- One peeling step of the forest DP: picks the first vertex `u ∈ rem` with remaining degree `≤ 1`
(no-op if none exists) and folds `u` into its unique remaining neighbor `p` or into `compAcc`. -/
@[expose] def forestDPStep (x : TMCVInstance) (st : DPState) : DPState :=
  let V := x.graph.distinctVertices
  let n := V.length
  let rem := st.1
  let tbl := st.2.1
  let compAcc := st.2.2
  let leaves := rem.filter fun u =>
    decide ((rem.filter fun w => x.graph.adjBool (V.getD u 0) (V.getD w 0)).length ≤ 1)
  if leaves.isEmpty then st
  else
    let u := leaves.headD 0
    let rem' := rem.filter fun w => !(w == u)
    let nbrs := rem'.filter fun w => x.graph.adjBool (V.getD u 0) (V.getD w 0)
    let uTbl := tbl.getD u (dpZeroNode n)
    if nbrs.isEmpty then
      let hasEdge := !(V.filter fun w => x.graph.adjBool (V.getD u 0) w).isEmpty
      let comp := dpFinishComp n hasEdge uTbl
      (rem', (tbl, dpConv n compAcc comp))
    else
      let p := nbrs.headD 0
      let pTbl := tbl.getD p (dpZeroNode n)
      let newP := dpFoldChild n pTbl uTbl
      let tbl' := (List.range n).map fun i => if i == p then newP else tbl.getD i (dpZeroNode n)
      (rem', (tbl', compAcc))

/-- Executable leaf-peeling dynamic program computing the exact optimal TMCV objective on any
forest (`D(G) ≤ 1`). -/
@[expose] def forestDP (x : TMCVInstance) : ℕ :=
  let n := x.graph.distinctVertices.length
  let finalSt := (forestDPStep x)^[n] (forestDPInit x)
  let compAcc := finalSt.2.2
  let bestPlusOne :=
    (((List.range (n + 1)).filter fun c => decide (c ≤ x.budget)).map fun c =>
      compAcc.getD c 0).foldl max 0
  bestPlusOne - 1

end ExecutableForestDP

/-! ### Algebraic Combinator Semantics (`MatchesVec`) -/

section MatchesVec

private lemma foldl_max_ge_init (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact (le_max_left a x).trans (ih (max a x))

private lemma le_foldl_max_of_mem {l : List ℕ} {a x : ℕ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact (le_max_right a x).trans (foldl_max_ge_init ys (max a x))
    · exact ih hmem

private lemma foldl_max_le {l : List ℕ} {a b : ℕ} (ha : a ≤ b) (hl : ∀ x ∈ l, x ≤ b) :
    l.foldl max a ≤ b := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (max_le ha (hl x List.mem_cons_self)) (fun y hy => hl y (List.mem_cons_of_mem x hy))

private lemma getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {c : ℕ} (hc : c < n) :
    ((List.range n).map f).getD c d = f c := by
  rw [List.getD_eq_getElem _ _ (by simp [hc]), List.getElem_map, List.getElem_range]

private lemma exists_eq_foldl_max_zero {l : List ℕ} (hpos : l.foldl max 0 ≠ 0) :
    ∃ x ∈ l, x = l.foldl max 0 := by
  have haux : ∀ (xs : List ℕ) (a : ℕ), xs.foldl max a = a ∨ ∃ x ∈ xs, x = xs.foldl max a := by
    intro xs
    induction xs with
    | nil => intro a; exact Or.inl rfl
    | cons y ys ih =>
      intro a
      rcases ih (max a y) with h1 | ⟨x, hx, h2⟩
      · rcases le_total a y with hle | hle
        · rw [max_eq_right hle] at h1
          exact Or.inr ⟨y, List.mem_cons_self, by rw [List.foldl_cons, max_eq_right hle, h1]⟩
        · rw [max_eq_left hle] at h1
          exact Or.inl (by rw [List.foldl_cons, max_eq_left hle, h1])
      · exact Or.inr ⟨x, List.mem_cons_of_mem y hx, h2⟩
  rcases haux l 0 with h0 | ⟨x, hx, heq⟩
  · exact absurd h0 hpos
  · exact ⟨x, hx, heq⟩

/-- Semantic specification for an encoded DP vector `vec` over vertex subset `S : Finset (Fin n)`:
`vec[c]` equals `0` iff no `c`-element subset `B ⊆ S` satisfies `ok B`, and otherwise equals
`max { score B | B ⊆ S, |B| = c, ok B } + 1`. -/
private def MatchesVec {n : ℕ} (vec : List ℕ) (S : Finset (Fin n))
    (ok : Finset (Fin n) → Prop) (score : Finset (Fin n) → ℕ) : Prop :=
  vec.length = n + 1 ∧
  ∀ c ≤ n,
    (∀ B ⊆ S, B.card = c → ok B → score B + 1 ≤ vec.getD c 0) ∧
    (vec.getD c 0 ≠ 0 → ∃ B ⊆ S, B.card = c ∧ ok B ∧ score B + 1 = vec.getD c 0)

private lemma matchesVec_dpMaxVec {n : ℕ} {f g : List ℕ} {S : Finset (Fin n)}
    {ok₁ ok₂ : Finset (Fin n) → Prop} {sc : Finset (Fin n) → ℕ}
    (hf : MatchesVec f S ok₁ sc) (hg : MatchesVec g S ok₂ sc) :
    MatchesVec (dpMaxVec n f g) S (fun B => ok₁ B ∨ ok₂ B) sc := by
  refine ⟨by simp [dpMaxVec], fun c hc => ?_⟩
  have hget : (dpMaxVec n f g).getD c 0 = max (f.getD c 0) (g.getD c 0) :=
    getD_map_range (n + 1) _ 0 (by omega)
  rw [hget]
  constructor
  · intro B hBS hBc hok
    rcases hok with h1 | h2
    · exact ((hf.2 c hc).1 B hBS hBc h1).trans (le_max_left _ _)
    · exact ((hg.2 c hc).1 B hBS hBc h2).trans (le_max_right _ _)
  · intro hne
    rcases le_total (f.getD c 0) (g.getD c 0) with hle | hle
    · rw [max_eq_right hle] at hne ⊢
      obtain ⟨B, hBS, hBc, hok, heq⟩ := (hg.2 c hc).2 hne
      exact ⟨B, hBS, hBc, Or.inr hok, heq⟩
    · rw [max_eq_left hle] at hne ⊢
      obtain ⟨B, hBS, hBc, hok, heq⟩ := (hf.2 c hc).2 hne
      exact ⟨B, hBS, hBc, Or.inl hok, heq⟩

private lemma matchesVec_dpAdd1Vec {n : ℕ} {f : List ℕ} {S : Finset (Fin n)}
    {ok : Finset (Fin n) → Prop} {sc : Finset (Fin n) → ℕ}
    (hf : MatchesVec f S ok sc) (hcap : ∀ B ⊆ S, ok B → sc B + 1 ≤ n) :
    MatchesVec (dpAdd1Vec n f) S ok (fun B => sc B + 1) := by
  refine ⟨by simp [dpAdd1Vec], fun c hc => ?_⟩
  have hget : (dpAdd1Vec n f).getD c 0 = dpOptAdd1 (n + 1) (f.getD c 0) :=
    getD_map_range (n + 1) _ 0 (by omega)
  rw [hget]
  constructor
  · intro B hBS hBc hok
    have hle := (hf.2 c hc).1 B hBS hBc hok
    have hne : f.getD c 0 ≠ 0 := by omega
    have hbf : (f.getD c 0 == 0) = false := beq_false_of_ne hne
    simp only [dpOptAdd1, hbf, Bool.false_eq_true, ↓reduceIte]
    have hsc := hcap B hBS hok
    exact le_min (by omega) (by omega)
  · intro hne
    by_cases hf0 : f.getD c 0 = 0
    · rw [hf0] at hne; simp [dpOptAdd1] at hne
    · have hbf : (f.getD c 0 == 0) = false := beq_false_of_ne hf0
      simp only [dpOptAdd1, hbf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨B, hBS, hBc, hok, heq⟩ := (hf.2 c hc).2 hf0
      have hsc := hcap B hBS hok
      refine ⟨B, hBS, hBc, hok, ?_⟩
      omega

private lemma matchesVec_dpConv {n : ℕ} {f g : List ℕ} {S₁ S₂ : Finset (Fin n)}
    {ok₁ ok₂ : Finset (Fin n) → Prop} {sc₁ sc₂ : Finset (Fin n) → ℕ}
    (hdisj : Disjoint S₁ S₂)
    (hf : MatchesVec f S₁ ok₁ sc₁) (hg : MatchesVec g S₂ ok₂ sc₂)
    (hcap : ∀ B₁ ⊆ S₁, ∀ B₂ ⊆ S₂, ok₁ B₁ → ok₂ B₂ → sc₁ B₁ + sc₂ B₂ ≤ n) :
    MatchesVec (dpConv n f g) (S₁ ∪ S₂)
      (fun B => ok₁ (B ∩ S₁) ∧ ok₂ (B ∩ S₂))
      (fun B => sc₁ (B ∩ S₁) + sc₂ (B ∩ S₂)) := by
  refine ⟨by simp [dpConv], fun c hc => ?_⟩
  have hget : (dpConv n f g).getD c 0 =
      ((List.range (c + 1)).map fun i =>
        dpOptAdd (n + 1) (f.getD i 0) (g.getD (c - i) 0)).foldl max 0 :=
    getD_map_range (n + 1) _ 0 (by omega)
  rw [hget]
  constructor
  · intro B hBS hBc ⟨hok1, hok2⟩
    let B₁ := B ∩ S₁
    let B₂ := B ∩ S₂
    have hpart : B₁ ∪ B₂ = B := by
      ext v; simp only [B₁, B₂, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv
        rcases Finset.mem_union.mp (hBS hv) with h1 | h2
        · exact Or.inl ⟨hv, h1⟩
        · exact Or.inr ⟨hv, h2⟩
    have hdB : Disjoint B₁ B₂ := hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard : B₁.card + B₂.card = c := by
      rw [← Finset.card_union_of_disjoint hdB, hpart, hBc]
    have hi_le : B₁.card ≤ c := by omega
    have hj_eq : B₂.card = c - B₁.card := by omega
    have h1 := (hf.2 B₁.card (by omega)).1 B₁ Finset.inter_subset_right rfl hok1
    have h2 := (hg.2 (c - B₁.card) (by omega)).1 B₂ Finset.inter_subset_right hj_eq hok2
    have hne1 : f.getD B₁.card 0 ≠ 0 := by omega
    have hne2 : g.getD (c - B₁.card) 0 ≠ 0 := by omega
    have hsc := hcap B₁ Finset.inter_subset_right B₂ Finset.inter_subset_right hok1 hok2
    have hmem : dpOptAdd (n + 1) (f.getD B₁.card 0) (g.getD (c - B₁.card) 0) ∈
        (List.range (c + 1)).map fun i => dpOptAdd (n + 1) (f.getD i 0) (g.getD (c - i) 0) :=
      List.mem_map.mpr ⟨B₁.card, List.mem_range.mpr (by omega), rfl⟩
    have hopt : sc₁ B₁ + sc₂ B₂ + 1 ≤
        dpOptAdd (n + 1) (f.getD B₁.card 0) (g.getD (c - B₁.card) 0) := by
      simp only [dpOptAdd, beq_false_of_ne hne1, beq_false_of_ne hne2, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte]
      exact le_min (by omega) (by omega)
    exact hopt.trans (le_foldl_max_of_mem hmem)
  · intro hne
    obtain ⟨val, hval_mem, hval_eq⟩ := exists_eq_foldl_max_zero hne
    rcases List.mem_map.mp hval_mem with ⟨i, hi_rng, hval_def⟩
    have hi : i ≤ c := Nat.lt_succ_iff.mp (List.mem_range.mp hi_rng)
    have hval_ne : dpOptAdd (n + 1) (f.getD i 0) (g.getD (c - i) 0) ≠ 0 := by
      rw [hval_def, hval_eq]; exact hne
    have hf_ne : f.getD i 0 ≠ 0 := by
      intro h0; rw [h0] at hval_ne; simp [dpOptAdd] at hval_ne
    have hg_ne : g.getD (c - i) 0 ≠ 0 := by
      intro h0; rw [h0] at hval_ne; simp [dpOptAdd] at hval_ne
    obtain ⟨B₁, hB₁S, hB₁c, hok1, heq1⟩ := (hf.2 i (by omega)).2 hf_ne
    obtain ⟨B₂, hB₂S, hB₂c, hok2, heq2⟩ := (hg.2 (c - i) (by omega)).2 hg_ne
    have hsc := hcap B₁ hB₁S B₂ hB₂S hok1 hok2
    let B := B₁ ∪ B₂
    have hdB : Disjoint B₁ B₂ := hdisj.mono hB₁S hB₂S
    have hB1 : B ∩ S₁ = B₁ := by
      ext v; simp only [B, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hv1⟩
        · exact h1
        · exact absurd hv1 (Finset.disjoint_right.mp hdisj (hB₂S h2))
      · intro hv; exact ⟨Or.inl hv, hB₁S hv⟩
    have hB2 : B ∩ S₂ = B₂ := by
      ext v; simp only [B, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hv2⟩
        · exact absurd hv2 (Finset.disjoint_left.mp hdisj (hB₁S h1))
        · exact h2
      · intro hv; exact ⟨Or.inr hv, hB₂S hv⟩
    refine ⟨B, Finset.union_subset_union hB₁S hB₂S, ?_, ⟨hB1 ▸ hok1, hB2 ▸ hok2⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdB, hB₁c, hB₂c]; omega
    · dsimp only
      rw [hB1, hB2, ← hval_eq, ← hval_def]
      simp only [dpOptAdd, beq_false_of_ne hf_ne, beq_false_of_ne hg_ne, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte]
      omega

private lemma matchesVec_congr {n : ℕ} {f : List ℕ} {S : Finset (Fin n)}
    {ok₁ ok₂ : Finset (Fin n) → Prop} {sc₁ sc₂ : Finset (Fin n) → ℕ}
    (hf : MatchesVec f S ok₁ sc₁)
    (hok : ∀ B ⊆ S, ok₁ B ↔ ok₂ B)
    (hsc : ∀ B ⊆ S, ok₁ B → sc₁ B = sc₂ B) :
    MatchesVec f S ok₂ sc₂ := by
  refine ⟨hf.1, fun c hc => ⟨?_, ?_⟩⟩
  · intro B hBS hBc h2
    have h1 := (hok B hBS).mpr h2
    rw [← hsc B hBS h1]
    exact (hf.2 c hc).1 B hBS hBc h1
  · intro hne
    obtain ⟨B, hBS, hBc, h1, heq⟩ := (hf.2 c hc).2 hne
    exact ⟨B, hBS, hBc, (hok B hBS).mp h1, hsc B hBS h1 ▸ heq⟩

end MatchesVec

/-! ### Peeling Invariant and Exact Optimality on Forests -/

section ForestDPCorrectness

private def finVert (G : Cslib.Complexity.Graph) (u : Fin G.distinctVertices.length) :
    {w : ℕ // w ∈ G.vertices} :=
  ⟨G.distinctVertices.getD u.1 0,
    Graph.mem_distinctVertices.mp (by
      rw [List.getD_eq_getElem _ _ u.2]; exact List.getElem_mem u.2)⟩

private def finVertEquiv (G : Cslib.Complexity.Graph) :
    Fin G.distinctVertices.length ≃ {w : ℕ // w ∈ G.vertices} where
  toFun := finVert G
  invFun v :=
    ⟨G.distinctVertices.idxOf v.1,
      List.idxOf_lt_length_iff.mpr (Graph.mem_distinctVertices.mpr v.2)⟩
  left_inv u := by
    apply Fin.ext
    dsimp only [finVert]
    rw [List.getD_eq_getElem _ _ u.2]
    exact List.Nodup.idxOf_getElem G.nodup_distinctVertices u.1 u.2
  right_inv v := by
    apply Subtype.ext
    dsimp only [finVert]
    have hlt : G.distinctVertices.idxOf v.1 < G.distinctVertices.length :=
      List.idxOf_lt_length_iff.mpr (Graph.mem_distinctVertices.mpr v.2)
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]

private def idxAdj (G : Cslib.Complexity.Graph) (u v : Fin G.distinctVertices.length) : Prop :=
  G.induced.Adj (finVert G u) (finVert G v)

private instance instDecidableIdxAdj (G : Cslib.Complexity.Graph) : DecidableRel (idxAdj G) :=
  fun u v => inferInstanceAs (Decidable (G.induced.Adj (finVert G u) (finVert G v)))

private lemma idxAdj_iff_adjBool (G : Cslib.Complexity.Graph)
    (u v : Fin G.distinctVertices.length) :
    idxAdj G u v ↔
      G.adjBool (G.distinctVertices.getD u.1 0) (G.distinctVertices.getD v.1 0) = true := by
  simp only [idxAdj, finVert, Graph.induced_adj, Graph.adjBool_eq_true_iff]

private lemma idxAdj_symm {G : Cslib.Complexity.Graph} {u v : Fin G.distinctVertices.length}
    (h : idxAdj G u v) : idxAdj G v u := h.symm

private lemma idxAdj_irrefl (G : Cslib.Complexity.Graph) (u : Fin G.distinctVertices.length) :
    ¬idxAdj G u u := G.induced.irrefl

/-- Number of vertices in `T \ B` with positive degree in `G` and all neighbors inside `B`. -/
private def forestScore (G : Cslib.Complexity.Graph)
    (T B : Finset (Fin G.distinctVertices.length)) : ℕ :=
  (T.filter fun v => v ∉ B ∧ (∃ w, idxAdj G v w) ∧ ∀ w, idxAdj G v w → w ∈ B).card

private lemma forestScore_le_card (G : Cslib.Complexity.Graph)
    (T B : Finset (Fin G.distinctVertices.length)) :
    forestScore G T B ≤ T.card :=
  Finset.card_filter_le _ _

private lemma forestScore_union {G : Cslib.Complexity.Graph}
    {T₁ T₂ B : Finset (Fin G.distinctVertices.length)} (hdisj : Disjoint T₁ T₂) :
    forestScore G (T₁ ∪ T₂) B = forestScore G T₁ B + forestScore G T₂ B := by
  unfold forestScore
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

private lemma forestScore_congr_B {G : Cslib.Complexity.Graph}
    {T B₁ B₂ : Finset (Fin G.distinctVertices.length)}
    (hclosed : ∀ v ∈ T, ∀ w, idxAdj G v w → (w ∈ B₁ ↔ w ∈ B₂))
    (hself : ∀ v ∈ T, v ∈ B₁ ↔ v ∈ B₂) :
    forestScore G T B₁ = forestScore G T B₂ := by
  unfold forestScore
  congr 1
  ext v
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hvT, hv1, hex, hall⟩
    exact ⟨hvT, fun h2 => hv1 ((hself v hvT).mpr h2), hex,
      fun w hadj => (hclosed v hvT w hadj).mp (hall w hadj)⟩
  · rintro ⟨hvT, hv2, hex, hall⟩
    exact ⟨hvT, fun h1 => hv2 ((hself v hvT).mp h1), hex,
      fun w hadj => (hclosed v hvT w hadj).mpr (hall w hadj)⟩

/-- Peeling invariant holding after `t` steps (`0 ≤ t ≤ n`) of `forestDPStep x`. -/
private structure PeelingInv (x : TMCVInstance) (t : ℕ) (st : DPState) : Prop where
  rem_nodup : st.1.Nodup
  rem_lt : ∀ u ∈ st.1, u < x.graph.distinctVertices.length
  rem_len : st.1.length = x.graph.distinctVertices.length - t
  tbl_len : st.2.1.length = x.graph.distinctVertices.length
  exists_partition :
    ∃ (D : Finset (Fin x.graph.distinctVertices.length))
      (T : Fin x.graph.distinctVertices.length → Finset (Fin x.graph.distinctVertices.length)),
      let n := x.graph.distinctVertices.length
      let R : Finset (Fin n) := Finset.univ.filter fun u => u.1 ∈ st.1
      let Γ : Finset (Fin n) := Finset.univ.filter fun u =>
        x.graph.distinctVertices.getD u.1 0 ∈ x.candidates
      -- Partition properties
      (∀ u ∈ R, u ∈ T u) ∧
      (∀ u ∈ R, Disjoint D (T u)) ∧
      (∀ u₁ ∈ R, ∀ u₂ ∈ R, u₁ ≠ u₂ → Disjoint (T u₁) (T u₂)) ∧
      (∀ v : Fin n, v ∈ D ∨ ∃ u ∈ R, v ∈ T u) ∧
      -- Closure properties (no edges leaving `D` or leaving strict descendants `T u \ {u}`)
      (∀ v ∈ D, ∀ w, idxAdj x.graph v w → w ∈ D) ∧
      (∀ u ∈ R, ∀ v ∈ (T u).erase u, ∀ w, idxAdj x.graph v w → w ∈ T u) ∧
      -- DP table correctness
      MatchesVec st.2.2 D (fun B => B ⊆ Γ) (fun B => forestScore x.graph D B) ∧
      (∀ u ∈ R,
        let entry := st.2.1.getD u.1 (dpZeroNode n)
        let T' := (T u).erase u
        MatchesVec entry.1 (T u) (fun B => B ⊆ Γ ∧ u ∈ B) (fun B => forestScore x.graph T' B) ∧
        MatchesVec entry.2.1 (T u)
          (fun B => B ⊆ Γ ∧ u ∉ B ∧ ∀ w ∈ T', idxAdj x.graph u w → w ∈ B)
          (fun B => forestScore x.graph T' B) ∧
        MatchesVec entry.2.2 (T u)
          (fun B => B ⊆ Γ ∧ u ∉ B ∧ ∃ w ∈ T', idxAdj x.graph u w ∧ w ∉ B)
          (fun B => forestScore x.graph T' B))

private lemma matchesVec_zero_only {n : ℕ} {v : List ℕ} {S : Finset (Fin n)}
    {ok : Finset (Fin n) → Prop} {sc : Finset (Fin n) → ℕ}
    (hlen : v.length = n + 1) (hget : ∀ c ≤ n, v.getD c 0 = if c == 0 then 1 else 0)
    (hok0 : ok ∅) (honly : ∀ B ⊆ S, ok B → B = ∅) (hsc0 : sc ∅ = 0) :
    MatchesVec v S ok sc := by
  refine ⟨hlen, fun c hc => ?_⟩
  rw [hget c hc]
  constructor
  · intro B hBS hBc hok
    have hBe := honly B hBS hok; subst hBe
    have hc0 : c = 0 := by simpa using hBc.symm
    rw [hc0, hsc0]; simp
  · intro hne
    by_cases hc0 : c = 0
    · subst hc0; exact ⟨∅, Finset.empty_subset _, rfl, hok0, by simp [hsc0]⟩
    · simp [beq_false_of_ne hc0] at hne

private lemma peelingInv_init (x : TMCVInstance) : PeelingInv x 0 (forestDPInit x) := by
  refine ⟨List.nodup_range, fun u hu => List.mem_range.mp hu, by simp [forestDPInit],
    by simp [forestDPInit], ?_⟩
  refine ⟨∅, fun u => {u}, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u _; exact Finset.mem_singleton_self u
  · intro u _; exact Finset.disjoint_empty_left _
  · intro u₁ _ u₂ _ hne; exact Finset.disjoint_singleton.mpr hne
  · intro v; exact Or.inr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, List.mem_range.mpr v.2⟩,
      Finset.mem_singleton_self v⟩
  · intro v hv; exact absurd hv (Finset.notMem_empty v)
  · intro u _ v hv; simp at hv
  · exact matchesVec_zero_only (by simp [forestDPInit])
      (fun c hc => getD_map_range (x.graph.distinctVertices.length + 1) _ 0 (by omega))
      (Finset.empty_subset _) (fun B hB _ => Finset.subset_empty.mp hB) (by simp [forestScore])
  · intro u _
    have hentry : (forestDPInit x).2.1.getD u.1 (dpZeroNode x.graph.distinctVertices.length) =
        dpInitNode x.graph.distinctVertices.length
          (decide (x.graph.distinctVertices.getD u.1 0 ∈ x.candidates)) :=
      getD_map_range x.graph.distinctVertices.length _ _ u.2
    rw [hentry]
    have hT' : ({u} : Finset (Fin x.graph.distinctVertices.length)).erase u = ∅ := by simp
    rw [hT']
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨by simp [dpInitNode], fun c hc => ?_⟩
      have hget : (dpInitNode x.graph.distinctVertices.length
            (decide (x.graph.distinctVertices.getD u.1 0 ∈ x.candidates))).1.getD c 0 =
          if decide (x.graph.distinctVertices.getD u.1 0 ∈ x.candidates) && (c == 1) then
            1 else 0 :=
        getD_map_range (x.graph.distinctVertices.length + 1) _ 0 (by omega)
      rw [hget]
      constructor
      · intro B hBu hBc ⟨hBΓ, huB⟩
        have hBeq : B = {u} := Finset.Subset.antisymm hBu (Finset.singleton_subset_iff.mpr huB)
        subst hBeq
        have hc1 : c = 1 := by simpa using hBc.symm
        have huΓ : x.graph.distinctVertices.getD u.1 0 ∈ x.candidates :=
          (Finset.mem_filter.mp (hBΓ huB)).2
        dsimp only; rw [hc1, decide_eq_true huΓ]; simp [forestScore]
      · intro hne
        by_cases hcond : x.graph.distinctVertices.getD u.1 0 ∈ x.candidates ∧ c = 1
        · rcases hcond with ⟨huΓ, rfl⟩
          refine ⟨{u}, Finset.Subset.refl _, by simp, ⟨?_, Finset.mem_singleton_self u⟩, ?_⟩
          · intro w hw; rw [Finset.mem_singleton.mp hw]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, huΓ⟩
          · dsimp only; rw [decide_eq_true huΓ]; simp [forestScore]
        · have hbf : (decide (x.graph.distinctVertices.getD u.1 0 ∈ x.candidates) &&
              (c == 1)) = false := by
            cases h1 : decide (x.graph.distinctVertices.getD u.1 0 ∈ x.candidates) <;>
              cases h2 : (c == 1) <;> simp_all
          rw [hbf] at hne; simp at hne
    · exact matchesVec_zero_only (by simp [dpInitNode])
        (fun c hc => getD_map_range (x.graph.distinctVertices.length + 1) _ 0 (by omega))
        ⟨Finset.empty_subset _, Finset.notMem_empty u, fun _ hw => by simp at hw⟩
        (fun B hBu ⟨_, huB, _⟩ => by
          ext w; simp only [Finset.notMem_empty, iff_false]
          intro hw; exact huB (Finset.mem_singleton.mp (hBu hw) ▸ hw))
        (by simp [forestScore])
    · refine ⟨by simp [dpInitNode], fun c hc => ?_⟩
      dsimp only [dpInitNode]
      rw [getD_map_range (x.graph.distinctVertices.length + 1) (fun _ => 0) 0 (by omega)]
      exact ⟨fun _ _ _ ⟨_, _, w, hw, _⟩ => by simp at hw, fun h => absurd rfl h⟩

private lemma peelingInv_step {x : TMCVInstance} (hdeg : x.degeneracy ≤ 1)
    {t : ℕ} {st : DPState} (ht : t < x.graph.distinctVertices.length) (hinv : PeelingInv x t st) :
    PeelingInv x (t + 1) (forestDPStep x st) := by
  set V := x.graph.distinctVertices
  set n := V.length
  have hn_eq : n = x.graph.distinctVertices.length := rfl
  set rem := st.1
  set tbl := st.2.1
  set compAcc := st.2.2
  let R : Finset (Fin n) := Finset.univ.filter fun u => u.1 ∈ rem
  let Γ : Finset (Fin n) := Finset.univ.filter fun u => V.getD u.1 0 ∈ x.candidates
  have hrem_ne : rem ≠ [] := by
    intro h0; have hlen : rem.length = n - t := hinv.rem_len
    rw [h0] at hlen; simp at hlen; omega
  have hR_ne : R.Nonempty := by
    cases hr : rem with
    | nil => exact absurd hr hrem_ne
    | cons a as =>
      have ha_rem : a ∈ rem := by rw [hr]; exact List.mem_cons_self
      have ha : a < n := hinv.rem_lt a ha_rem
      exact ⟨⟨a, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_rem⟩⟩
  have hsubdeg : x.graph.induced.IsSubgraphDegenerate 1 := by
    rw [TMCVInstance.degeneracy_eq] at hdeg
    exact (SimpleGraph.degeneracy_le_iff_of_finite (G := x.graph.induced)).mp hdeg
  let Rvert : Finset {w : ℕ // w ∈ x.graph.vertices} := R.image (finVert x.graph)
  have hRvert_ne : Rvert.Nonempty := hR_ne.image _
  obtain ⟨⟨v0, hv0⟩, hdeg0⟩ :=
    (SimpleGraph.isSubgraphDegenerate_iff_forall_induce.mp hsubdeg) Rvert hRvert_ne
  obtain ⟨u0, hu0R, hu0eq⟩ := Finset.mem_image.mp hv0
  have hu0_leaf :
      (rem.filter fun w => x.graph.adjBool (V.getD u0.1 0) (V.getD w 0)).length ≤ 1 := by
    let flt := rem.filter fun w => x.graph.adjBool (V.getD u0.1 0) (V.getD w 0)
    have hnd : flt.Nodup := hinv.rem_nodup.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg0
    have hcard_le : flt.toFinset.card ≤
        ((x.graph.induced.induce (Rvert : Set _)).neighborFinset ⟨v0, hv0⟩).card := by
      refine Finset.card_le_card_of_injOn
        (fun w : ℕ =>
          if hw : w ∈ flt then
            have hwrem : w ∈ rem := (List.mem_filter.mp hw).1
            have hwlt : w < n := hinv.rem_lt w hwrem
            (⟨finVert x.graph ⟨w, hwlt⟩,
              Finset.mem_image.mpr ⟨(⟨w, hwlt⟩ : Fin n),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwrem⟩, rfl⟩⟩ :
              (Rvert : Set _))
          else (⟨v0, hv0⟩ : (Rvert : Set _)))
        (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ hEq => ?_)
      · have hw' : w ∈ flt := List.mem_toFinset.mp hw
        simp only [hw', ↓reduceDIte]
        have hwrem : w ∈ rem := (List.mem_filter.mp hw').1
        have hwlt : w < n := hinv.rem_lt w hwrem
        have hadjB : x.graph.adjBool (V.getD u0.1 0) (V.getD w 0) = true :=
          (List.mem_filter.mp hw').2
        refine Finset.mem_coe.mpr
          ((SimpleGraph.mem_neighborFinset (x.graph.induced.induce (Rvert : Set _))
            ⟨v0, hv0⟩ _).mpr ?_)
        change x.graph.induced.Adj v0 (finVert x.graph ⟨w, hwlt⟩)
        rw [← hu0eq]
        exact (idxAdj_iff_adjBool x.graph u0 ⟨w, hwlt⟩).mpr hadjB
      · have hw1 : w₁ ∈ flt := List.mem_toFinset.mp hw₁
        have hw2 : w₂ ∈ flt := List.mem_toFinset.mp hw₂
        simp only [hw1, hw2, ↓reduceDIte] at hEq
        have h1 : finVert x.graph ⟨w₁, hinv.rem_lt w₁ (List.mem_filter.mp hw1).1⟩ =
            finVert x.graph ⟨w₂, hinv.rem_lt w₂ (List.mem_filter.mp hw2).1⟩ :=
          congrArg Subtype.val hEq
        exact congrArg Fin.val ((finVertEquiv x.graph).injective h1)
    exact hcard_le.trans hdeg0
  let leaves := rem.filter fun u =>
    decide ((rem.filter fun w => x.graph.adjBool (V.getD u 0) (V.getD w 0)).length ≤ 1)
  have hu0_leaves : u0.1 ∈ leaves :=
    List.mem_filter.mpr ⟨(Finset.mem_filter.mp hu0R).2, decide_eq_true hu0_leaf⟩
  have hleaves_ne : leaves.isEmpty = false := by
    cases hl : leaves with
    | nil => exact absurd (hl ▸ hu0_leaves) List.not_mem_nil
    | cons _ _ => rfl
  let uVal := leaves.headD 0
  have huVal_leaves : uVal ∈ leaves := by
    cases hl : leaves with
    | nil => simp [hl] at hleaves_ne
    | cons a as => simp [uVal, hl]
  have huVal_rem : uVal ∈ rem := (List.mem_filter.mp huVal_leaves).1
  have huVal_deg : (rem.filter fun w => x.graph.adjBool (V.getD uVal 0) (V.getD w 0)).length ≤ 1 :=
    of_decide_eq_true (List.mem_filter.mp huVal_leaves).2
  have huVal_lt : uVal < n := hinv.rem_lt uVal huVal_rem
  let u : Fin n := ⟨uVal, huVal_lt⟩
  have huR : u ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huVal_rem⟩
  let rem' := rem.filter fun w => !(w == uVal)
  have hrem'_nodup : rem'.Nodup := hinv.rem_nodup.filter _
  have hrem'_lt : ∀ w ∈ rem', w < n := fun w hw => hinv.rem_lt w (List.mem_filter.mp hw).1
  have hrem'_len : rem'.length = n - (t + 1) := by
    rw [← List.toFinset_card_of_nodup hrem'_nodup]
    have hfin : rem'.toFinset = rem.toFinset.erase uVal := by
      ext w
      simp only [rem', List.mem_toFinset, List.mem_filter, Bool.not_eq_true',
        beq_eq_false_iff_ne, Finset.mem_erase]
      tauto
    have hlen_rem : rem.length = n - t := hinv.rem_len
    rw [hfin, Finset.card_erase_of_mem (List.mem_toFinset.mpr huVal_rem),
      List.toFinset_card_of_nodup hinv.rem_nodup, hlen_rem]
    omega
  let R' : Finset (Fin n) := Finset.univ.filter fun w => w.1 ∈ rem'
  have hR'_eq : R' = R.erase u := by
    ext w
    simp only [R', R, rem', Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter,
      Bool.not_eq_true', beq_eq_false_iff_ne, Finset.mem_erase, ne_eq, Fin.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  have hmem_R' : ∀ r : Fin n, r ∈ R' ↔ r ≠ u ∧ r ∈ R := fun r => by
    rw [hR'_eq, Finset.mem_erase]
  let nbrs := rem'.filter fun w => x.graph.adjBool (V.getD uVal 0) (V.getD w 0)
  have hnbrs_eq : nbrs = rem.filter fun w => x.graph.adjBool (V.getD uVal 0) (V.getD w 0) := by
    simp only [nbrs, rem', List.filter_filter]
    congr 1
    funext w
    by_cases hwu : w = uVal
    · rw [hwu]
      have hfalse : x.graph.adjBool (V.getD uVal 0) (V.getD uVal 0) = false := by
        cases h' : x.graph.adjBool (V.getD uVal 0) (V.getD uVal 0) with
        | false => rfl
        | true => exact absurd ((idxAdj_iff_adjBool x.graph u u).mpr h') (idxAdj_irrefl x.graph u)
      rw [hfalse]
      simp
    · simp [beq_false_of_ne hwu]
  have hnbrs_len : nbrs.length ≤ 1 := hnbrs_eq ▸ huVal_deg
  obtain ⟨D, T, hTu_self, hDT_disj, hTT_disj, hcover, hD_closed, hT_closed, hcompAcc, htbl⟩ :=
    hinv.exists_partition
  have hstep_eq : forestDPStep x st =
      if nbrs.isEmpty then
        let hasEdge := !(V.filter fun w => x.graph.adjBool (V.getD uVal 0) w).isEmpty
        let comp := dpFinishComp n hasEdge (tbl.getD uVal (dpZeroNode n))
        (rem', (tbl, dpConv n compAcc comp))
      else
        let p := nbrs.headD 0
        let newP := dpFoldChild n (tbl.getD p (dpZeroNode n)) (tbl.getD uVal (dpZeroNode n))
        let tbl' := (List.range n).map fun i => if i == p then newP else tbl.getD i (dpZeroNode n)
        (rem', (tbl', compAcc)) := by
    simp only [forestDPStep]
    change (if leaves.isEmpty then st else _) = _
    rw [hleaves_ne]
    rfl
  rw [hstep_eq]
  -- Helper: every neighbor of `u` outside `T u` lies in `R'`.
  have hu_nbr_outside : ∀ w : Fin n, idxAdj x.graph u w → w ∉ T u → w ∈ R' := by
    intro w hadj hwTu
    rcases hcover w with hwD | ⟨r, hrR, hwr⟩
    · exact absurd (hD_closed w hwD u hadj.symm)
        (Finset.disjoint_right.mp (hDT_disj u huR) (hTu_self u huR))
    · have hru : r ≠ u := fun h => hwTu (h ▸ hwr)
      by_cases hwr_eq : w = r
      · subst hwr_eq
        rw [hR'_eq]; exact Finset.mem_erase.mpr ⟨hru, hrR⟩
      · have hw_erase : w ∈ (T r).erase r := Finset.mem_erase.mpr ⟨hwr_eq, hwr⟩
        have huTr : u ∈ T r := hT_closed r hrR w hw_erase u hadj.symm
        exact absurd huTr (Finset.disjoint_left.mp (hTT_disj u huR r hrR hru.symm) (hTu_self u huR))
  -- Split on whether `nbrs.isEmpty`.
  by_cases hnbrs_empty : nbrs.isEmpty = true
  · -- Case 1: `u` has no remaining neighbors in `R'`, so `T u` is a finished component.
    simp only [hnbrs_empty, ↓reduceIte]
    have hu_no_outside : ∀ w : Fin n, idxAdj x.graph u w → w ∈ T u := by
      intro w hadj
      by_contra hwTu
      have hwR' := hu_nbr_outside w hadj hwTu
      have hwnbr : w.1 ∈ nbrs := List.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hwR').2, (idxAdj_iff_adjBool x.graph u w).mp hadj⟩
      cases hn : nbrs with
      | nil => exact List.not_mem_nil (hn ▸ hwnbr)
      | cons _ _ => simp [hn] at hnbrs_empty
    have hTu_closed : ∀ v ∈ T u, ∀ w, idxAdj x.graph v w → w ∈ T u := by
      intro v hv w hadj
      by_cases hvu : v = u
      · exact hu_no_outside w (hvu ▸ hadj)
      · exact hT_closed u huR v (Finset.mem_erase.mpr ⟨hvu, hv⟩) w hadj
    let hasEdge := !(V.filter fun w => x.graph.adjBool (V.getD uVal 0) w).isEmpty
    have hhasEdge_iff : hasEdge = true ↔ ∃ w : Fin n, idxAdj x.graph u w := by
      simp only [hasEdge, Bool.not_eq_true', List.isEmpty_eq_false_iff]
      constructor
      · intro hne
        obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
        rcases List.mem_filter.mp hw with ⟨hwV, hadjB⟩
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hwV
        refine ⟨⟨i, hi⟩, (idxAdj_iff_adjBool x.graph u ⟨i, hi⟩).mpr ?_⟩
        rw [List.getD_eq_getElem _ _ hi, hget]; exact hadjB
      · rintro ⟨w, hadj⟩ hnil
        have hwV : V.getD w.1 0 ∈ V := by
          rw [List.getD_eq_getElem _ _ w.2]; exact List.getElem_mem w.2
        have hmem : V.getD w.1 0 ∈ V.filter fun z => x.graph.adjBool (V.getD uVal 0) z :=
          List.mem_filter.mpr ⟨hwV, (idxAdj_iff_adjBool x.graph u w).mp hadj⟩
        rw [hnil] at hmem; exact List.not_mem_nil hmem
    let uTbl := tbl.getD uVal (dpZeroNode n)
    rcases htbl u huR with ⟨hdel, hallCh, hhasAl⟩
    -- Show `dpFinishComp n hasEdge uTbl` matches `forestScore x.graph (T u)` on `T u`.
    have hcomp_matches : MatchesVec (dpFinishComp n hasEdge uTbl) (T u) (fun B => B ⊆ Γ)
        (fun B => forestScore x.graph (T u) B) := by
      unfold dpFinishComp
      have hsc_u : ∀ B ⊆ T u,
          forestScore x.graph (T u) B =
            forestScore x.graph ((T u).erase u) B +
              if u ∉ B ∧ (∃ w, idxAdj x.graph u w) ∧ ∀ w, idxAdj x.graph u w → w ∈ B then 1
              else 0 := by
        intro B _
        have hpart : T u = insert u ((T u).erase u) := (Finset.insert_erase (hTu_self u huR)).symm
        conv_lhs => rw [hpart]
        unfold forestScore
        rw [Finset.filter_insert]
        split_ifs <;> simp [Finset.card_insert_of_notMem]
      have hdel' : MatchesVec uTbl.1 (T u) (fun B => B ⊆ Γ ∧ u ∈ B)
          (fun B => forestScore x.graph (T u) B) :=
        matchesVec_congr hdel (fun _ _ => Iff.rfl) fun B hB h => by
          rcases h with ⟨_, huB⟩
          rw [hsc_u B hB]; simp [huB]
      have hhasAl' : MatchesVec uTbl.2.2 (T u)
          (fun B => B ⊆ Γ ∧ u ∉ B ∧ ∃ w ∈ (T u).erase u, idxAdj x.graph u w ∧ w ∉ B)
          (fun B => forestScore x.graph (T u) B) :=
        matchesVec_congr hhasAl (fun _ _ => Iff.rfl) fun B hB h => by
          rcases h with ⟨_, _, w, _, hadj, hwB⟩
          rw [hsc_u B hB]
          have hno : ¬(u ∉ B ∧ (∃ z, idxAdj x.graph u z) ∧ ∀ z, idxAdj x.graph u z → z ∈ B) :=
            fun h => hwB (h.2.2 w hadj)
          simp [hno]
      have hmid' : MatchesVec (if hasEdge then dpAdd1Vec n uTbl.2.1 else uTbl.2.1) (T u)
          (fun B => B ⊆ Γ ∧ u ∉ B ∧ ∀ w ∈ (T u).erase u, idxAdj x.graph u w → w ∈ B)
          (fun B => forestScore x.graph (T u) B) := by
        by_cases he : hasEdge = true
        · simp only [he, ↓reduceIte]
          have hex := hhasEdge_iff.mp he
          refine matchesVec_congr (matchesVec_dpAdd1Vec hallCh ?_) (fun _ _ => Iff.rfl) ?_
          · intro B _ _
            have hle := forestScore_le_card x.graph ((T u).erase u) B
            have hc : ((T u).erase u).card + 1 ≤ n := by
              rw [Finset.card_erase_of_mem (hTu_self u huR)]
              have := Finset.card_le_univ (T u)
              rw [Fintype.card_fin] at this
              have hpos : 1 ≤ (T u).card := Finset.card_pos.mpr ⟨u, hTu_self u huR⟩
              omega
            omega
          · intro B hB h
            rcases h with ⟨_, huB, hall⟩
            rw [hsc_u B hB]
            have hallG : ∀ w, idxAdj x.graph u w → w ∈ B := fun w hadj =>
              hall w (Finset.mem_erase.mpr ⟨fun h => idxAdj_irrefl x.graph u (h ▸ hadj),
                hu_no_outside w hadj⟩) hadj
            split_ifs with h'
            · rfl
            · exact absurd ⟨huB, hex, hallG⟩ h'
        · simp only [he]
          have hno : ¬∃ w, idxAdj x.graph u w := fun h => he (hhasEdge_iff.mpr h)
          refine matchesVec_congr hallCh (fun _ _ => Iff.rfl) fun B hB _ => ?_
          rw [hsc_u B hB]; simp [hno]
      have hcomb := matchesVec_dpMaxVec hdel' (matchesVec_dpMaxVec hmid' hhasAl')
      refine matchesVec_congr hcomb (fun B _ => ?_) (fun _ _ _ => rfl)
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hBΓ
        by_cases huB : u ∈ B
        · exact Or.inl ⟨hBΓ, huB⟩
        · by_cases hall : ∀ w ∈ (T u).erase u, idxAdj x.graph u w → w ∈ B
          · exact Or.inr (Or.inl ⟨hBΓ, huB, hall⟩)
          · push Not at hall
            exact Or.inr (Or.inr ⟨hBΓ, huB, hall⟩)
    -- Merge `T u` into `D` via `dpConv`.
    have hD'_matches : MatchesVec (dpConv n compAcc (dpFinishComp n hasEdge uTbl)) (D ∪ T u)
        (fun B => B ⊆ Γ) (fun B => forestScore x.graph (D ∪ T u) B) := by
      have hconv := matchesVec_dpConv (hDT_disj u huR) hcompAcc hcomp_matches ?_
      · refine matchesVec_congr hconv (fun B hB => ?_) (fun B hB _ => ?_)
        · constructor
          · rintro ⟨h1, h2⟩ v hv
            rcases Finset.mem_union.mp (hB hv) with hvD | hvT
            · exact h1 (Finset.mem_inter.mpr ⟨hv, hvD⟩)
            · exact h2 (Finset.mem_inter.mpr ⟨hv, hvT⟩)
          · intro hBΓ
            exact ⟨Finset.inter_subset_left.trans hBΓ, Finset.inter_subset_left.trans hBΓ⟩
        · rw [forestScore_union (hDT_disj u huR)]
          congr 1
          · exact forestScore_congr_B
              (fun v hvD w hadj => by
                have hwD := hD_closed v hvD w hadj
                simp [hwD])
              (fun v hvD => by simp [hvD])
          · exact forestScore_congr_B
              (fun v hvT w hadj => by
                have hwT := hTu_closed v hvT w hadj
                simp [hwT])
              (fun v hvT => by simp [hvT])
      · intro B₁ _ B₂ _ _ _
        have h1 := forestScore_le_card x.graph D B₁
        have h2 := forestScore_le_card x.graph (T u) B₂
        have h3 : (D ∪ T u).card ≤ n := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (D ∪ T u)
        rw [Finset.card_union_of_disjoint (hDT_disj u huR)] at h3
        omega
    refine ⟨hrem'_nodup, hrem'_lt, hrem'_len, hinv.tbl_len, D ∪ T u, T, ?_, ?_, ?_, ?_, ?_, ?_,
      hD'_matches, ?_⟩
    · intro r hr; exact hTu_self r ((hmem_R' r).mp hr).2
    · intro r hr
      rcases (hmem_R' r).mp hr with ⟨hru, hrR⟩
      exact Finset.disjoint_union_left.mpr ⟨hDT_disj r hrR, hTT_disj u huR r hrR hru.symm⟩
    · intro r₁ hr₁ r₂ hr₂ hne
      exact hTT_disj r₁ ((hmem_R' r₁).mp hr₁).2 r₂ ((hmem_R' r₂).mp hr₂).2 hne
    · intro v
      rcases hcover v with hvD | ⟨r, hrR, hvr⟩
      · exact Or.inl (Finset.mem_union_left _ hvD)
      · by_cases hru : r = u
        · exact Or.inl (Finset.mem_union_right _ (hru ▸ hvr))
        · exact Or.inr ⟨r, (hmem_R' r).mpr ⟨hru, hrR⟩, hvr⟩
    · intro v hv w hadj
      rcases Finset.mem_union.mp hv with hvD | hvT
      · exact Finset.mem_union_left _ (hD_closed v hvD w hadj)
      · exact Finset.mem_union_right _ (hTu_closed v hvT w hadj)
    · intro r hr v hv w hadj
      exact hT_closed r ((hmem_R' r).mp hr).2 v hv w hadj
    · intro r hr
      exact htbl r ((hmem_R' r).mp hr).2
  · -- Case 2: `u` has a unique remaining neighbor `p ∈ R'`; fold `T u` into `T p`.
    have hnbrs_false : nbrs.isEmpty = false := by
      cases h : nbrs.isEmpty with
      | true => exact absurd h hnbrs_empty
      | false => rfl
    simp only [hnbrs_false, Bool.false_eq_true, ↓reduceIte]
    let pVal := nbrs.headD 0
    have hpVal_nbr : pVal ∈ nbrs := by
      cases hn : nbrs with
      | nil => simp [hn] at hnbrs_false
      | cons a as => simp [pVal, hn]
    have hpVal_rem' : pVal ∈ rem' := (List.mem_filter.mp hpVal_nbr).1
    have hpVal_lt : pVal < n := hrem'_lt pVal hpVal_rem'
    let p : Fin n := ⟨pVal, hpVal_lt⟩
    have hpR' : p ∈ R' := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpVal_rem'⟩
    have hpu : p ≠ u := (Finset.mem_erase.mp (hR'_eq ▸ hpR')).1
    have hpR : p ∈ R := (Finset.mem_erase.mp (hR'_eq ▸ hpR')).2
    have hadj_up : idxAdj x.graph u p :=
      (idxAdj_iff_adjBool x.graph u p).mpr (List.mem_filter.mp hpVal_nbr).2
    have hnbrs_unique : ∀ w ∈ R', idxAdj x.graph u w → w = p := by
      intro w hwR' hadj
      have hw_nbr : w.1 ∈ nbrs := List.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hwR').2, (idxAdj_iff_adjBool x.graph u w).mp hadj⟩
      cases hn : nbrs with
      | nil => exact absurd (hn ▸ hw_nbr) List.not_mem_nil
      | cons a as =>
        have has0 : as = [] := by
          have hlen1 : (a :: as).length ≤ 1 := hn ▸ hnbrs_len
          cases as with
          | nil => rfl
          | cons b bs => simp at hlen1
        subst has0
        have hw_eq : w.1 = a := List.mem_singleton.mp (hn ▸ hw_nbr)
        have hp_eq : pVal = a := by simp [pVal, hn]
        exact Fin.ext (hw_eq.trans hp_eq.symm)
    have hu_nbrs_in : ∀ w : Fin n, idxAdj x.graph u w → w = p ∨ w ∈ (T u).erase u := by
      intro w hadj
      by_cases hwTu : w ∈ T u
      · exact Or.inr (Finset.mem_erase.mpr ⟨fun h => idxAdj_irrefl x.graph u (h ▸ hadj), hwTu⟩)
      · exact Or.inl (hnbrs_unique w (hu_nbr_outside w hadj hwTu) hadj)
    have hdisj_pu : Disjoint (T p) (T u) := hTT_disj p hpR u huR hpu
    let T' : Fin n → Finset (Fin n) := fun r => if r = p then T p ∪ T u else T r
    have hTp'_erase : (T' p).erase p = (T p).erase p ∪ T u := by
      ext v
      simp only [T', ↓reduceIte, Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hvp, hv1 | hv2⟩
        · exact Or.inl ⟨hvp, hv1⟩
        · exact Or.inr hv2
      · rintro (⟨hvp, hv1⟩ | hv2)
        · exact ⟨hvp, Or.inl hv1⟩
        · exact ⟨fun h => Finset.disjoint_left.mp hdisj_pu (h ▸ hTu_self p hpR) hv2, Or.inr hv2⟩
    have hdisj_erase : Disjoint ((T p).erase p) (T u) :=
      hdisj_pu.mono_left (Finset.erase_subset _ _)
    let uTbl := tbl.getD uVal (dpZeroNode n)
    let pTbl := tbl.getD pVal (dpZeroNode n)
    rcases htbl u huR with ⟨hu_del, hu_all, hu_al⟩
    rcases htbl p hpR with ⟨hp_del, hp_all, hp_al⟩
    -- Helper: for `v ∈ (T p).erase p` or `v ∈ (T u).erase u`, all neighbors lie in `T p` or `T u`.
    have hsc_p_eq : ∀ B : Finset (Fin n),
        forestScore x.graph ((T p).erase p) (B ∩ T p) =
        forestScore x.graph ((T p).erase p) B := fun B =>
      forestScore_congr_B
        (fun v hv w hadj => by have := hT_closed p hpR v hv w hadj; simp [this])
        (fun v hv => by have := Finset.erase_subset p (T p) hv; simp [this])
    have hsc_u_eq : ∀ B : Finset (Fin n),
        forestScore x.graph ((T u).erase u) (B ∩ T u) =
        forestScore x.graph ((T u).erase u) B := fun B =>
      forestScore_congr_B
        (fun v hv w hadj => by have := hT_closed u huR v hv w hadj; simp [this])
        (fun v hv => by have := Finset.erase_subset u (T u) hv; simp [this])
    have hsc_Tu_pDel : ∀ B : Finset (Fin n), p ∈ B →
        forestScore x.graph (T u) B =
          forestScore x.graph ((T u).erase u) (B ∩ T u) +
            if u ∉ B ∩ T u ∧ ∀ w ∈ (T u).erase u, idxAdj x.graph u w → w ∈ B ∩ T u then 1
            else 0 := by
      intro B hpB
      have hpart : T u = insert u ((T u).erase u) := (Finset.insert_erase (hTu_self u huR)).symm
      conv_lhs => rw [hpart]
      unfold forestScore
      rw [Finset.filter_insert]
      have hiff : (u ∉ B ∧ (∃ w, idxAdj x.graph u w) ∧ ∀ w, idxAdj x.graph u w → w ∈ B) ↔
          (u ∉ B ∩ T u ∧ ∀ w ∈ (T u).erase u, idxAdj x.graph u w → w ∈ B ∩ T u) := by
        constructor
        · rintro ⟨huB, _, hall⟩
          exact ⟨fun h => huB (Finset.mem_inter.mp h).1, fun w hw hadj =>
            Finset.mem_inter.mpr ⟨hall w hadj, Finset.erase_subset u (T u) hw⟩⟩
        · rintro ⟨huB, hall⟩
          refine ⟨fun h => huB (Finset.mem_inter.mpr ⟨h, hTu_self u huR⟩), ⟨p, hadj_up⟩, ?_⟩
          intro w hadj
          rcases hu_nbrs_in w hadj with rfl | hw
          · exact hpB
          · exact (Finset.mem_inter.mp (hall w hw hadj)).1
      have hbody : forestScore x.graph ((T u).erase u) B =
          forestScore x.graph ((T u).erase u) (B ∩ T u) := (hsc_u_eq B).symm
      unfold forestScore at hbody
      split_ifs with h1 h2 h3
      · rw [Finset.card_insert_of_notMem (by simp), hbody]
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h3) h1
      · rw [hbody]; simp
    have hsc_Tu_pAlive : ∀ B : Finset (Fin n), p ∉ B →
        forestScore x.graph (T u) B = forestScore x.graph ((T u).erase u) (B ∩ T u) := by
      intro B hpB
      have hpart : T u = insert u ((T u).erase u) := (Finset.insert_erase (hTu_self u huR)).symm
      conv_lhs => rw [hpart]
      unfold forestScore
      rw [Finset.filter_insert]
      have hno : ¬(u ∉ B ∧ (∃ w, idxAdj x.graph u w) ∧ ∀ w, idxAdj x.graph u w → w ∈ B) :=
        fun h => hpB (h.2.2 p hadj_up)
      simp only [hno, ↓reduceIte]
      exact (hsc_u_eq B).symm
    -- Verify the 3 folded tables for `p`!
    let newP := dpFoldChild n pTbl uTbl
    have hbestPDel : MatchesVec (dpMaxVec n uTbl.1 (dpMaxVec n (dpAdd1Vec n uTbl.2.1) uTbl.2.2))
        (T u) (fun B => B ⊆ Γ)
        (fun B => forestScore x.graph ((T u).erase u) B +
          if u ∉ B ∧ ∀ w ∈ (T u).erase u, idxAdj x.graph u w → w ∈ B then 1 else 0) := by
      have h1 : MatchesVec uTbl.1 (T u) (fun B => B ⊆ Γ ∧ u ∈ B)
          (fun B => forestScore x.graph ((T u).erase u) B +
            if u ∉ B ∧ ∀ w ∈ (T u).erase u, idxAdj x.graph u w → w ∈ B then 1 else 0) :=
        matchesVec_congr hu_del (fun _ _ => Iff.rfl) fun B _ ⟨_, huB⟩ => by simp [huB]
      have h2_add1 : MatchesVec (dpAdd1Vec n uTbl.2.1) (T u)
          (fun B => B ⊆ Γ ∧ u ∉ B ∧ ∀ w ∈ (T u).erase u, idxAdj x.graph u w → w ∈ B)
          (fun B => forestScore x.graph ((T u).erase u) B + 1) := by
        refine matchesVec_dpAdd1Vec hu_all fun B _ _ => ?_
        have hle := forestScore_le_card x.graph ((T u).erase u) B
        have hc : ((T u).erase u).card + 1 ≤ n := by
          rw [Finset.card_erase_of_mem (hTu_self u huR)]
          have h1 := Finset.card_le_univ (T u); rw [Fintype.card_fin] at h1
          have hpos : 1 ≤ (T u).card := Finset.card_pos.mpr ⟨u, hTu_self u huR⟩
          omega
        omega
      have h2 : MatchesVec (dpAdd1Vec n uTbl.2.1) (T u)
          (fun B => B ⊆ Γ ∧ u ∉ B ∧ ∀ w ∈ (T u).erase u, idxAdj x.graph u w → w ∈ B)
          (fun B => forestScore x.graph ((T u).erase u) B +
            if u ∉ B ∧ ∀ w ∈ (T u).erase u, idxAdj x.graph u w → w ∈ B then 1 else 0) :=
        matchesVec_congr h2_add1 (fun _ _ => Iff.rfl) fun B _ h => by
          rcases h with ⟨_, huB, hall⟩
          split_ifs with h'
          · rfl
          · exact absurd ⟨huB, hall⟩ h'
      have h3 : MatchesVec uTbl.2.2 (T u)
          (fun B => B ⊆ Γ ∧ u ∉ B ∧ ∃ w ∈ (T u).erase u, idxAdj x.graph u w ∧ w ∉ B)
          (fun B => forestScore x.graph ((T u).erase u) B +
            if u ∉ B ∧ ∀ w ∈ (T u).erase u, idxAdj x.graph u w → w ∈ B then 1 else 0) :=
        matchesVec_congr hu_al (fun _ _ => Iff.rfl) fun B _ h => by
          rcases h with ⟨_, _, w, hw, hadj, hwB⟩
          have hno : ¬(u ∉ B ∧ ∀ z ∈ (T u).erase u, idxAdj x.graph u z → z ∈ B) :=
            fun h => hwB (h.2 w hw hadj)
          simp only [hno, ↓reduceIte, add_zero]
      refine matchesVec_congr (matchesVec_dpMaxVec h1 (matchesVec_dpMaxVec h2 h3))
        (fun B _ => ?_) (fun _ _ _ => rfl)
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hBΓ
        by_cases huB : u ∈ B
        · exact Or.inl ⟨hBΓ, huB⟩
        · by_cases hall : ∀ w ∈ (T u).erase u, idxAdj x.graph u w → w ∈ B
          · exact Or.inr (Or.inl ⟨hBΓ, huB, hall⟩)
          · push Not at hall
            exact Or.inr (Or.inr ⟨hBΓ, huB, hall⟩)
    have huAlive : MatchesVec (dpMaxVec n uTbl.2.1 uTbl.2.2) (T u) (fun B => B ⊆ Γ ∧ u ∉ B)
        (fun B => forestScore x.graph ((T u).erase u) B) := by
      refine matchesVec_congr (matchesVec_dpMaxVec hu_all hu_al) (fun B _ => ?_) (fun _ _ _ => rfl)
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hall : ∀ w ∈ (T u).erase u, idxAdj x.graph u w → w ∈ B
        · exact Or.inl ⟨h1, h2, hall⟩
        · push Not at hall; exact Or.inr ⟨h1, h2, hall⟩
    have huAny : MatchesVec (dpMaxVec n uTbl.1 (dpMaxVec n uTbl.2.1 uTbl.2.2)) (T u)
        (fun B => B ⊆ Γ) (fun B => forestScore x.graph ((T u).erase u) B) := by
      refine matchesVec_congr (matchesVec_dpMaxVec hu_del huAlive)
        (fun B _ => ?_) (fun _ _ _ => rfl)
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases huB : u ∈ B
        · exact Or.inl ⟨h, huB⟩
        · exact Or.inr ⟨h, huB⟩
    have hcap_base : ∀ B₁ ⊆ T p, ∀ B₂ ⊆ T u,
        forestScore x.graph ((T p).erase p) B₁ +
          forestScore x.graph ((T u).erase u) B₂ + 1 ≤ n := by
      intro B₁ _ B₂ _
      have h1 := forestScore_le_card x.graph ((T p).erase p) B₁
      have h2 := forestScore_le_card x.graph ((T u).erase u) B₂
      have hc1 : ((T p).erase p).card + 1 = (T p).card :=
        Finset.card_erase_add_one (hTu_self p hpR)
      have hc2 : ((T u).erase u).card + 1 = (T u).card :=
        Finset.card_erase_add_one (hTu_self u huR)
      have htot : (T p).card + (T u).card ≤ n := by
        rw [← Finset.card_union_of_disjoint hdisj_pu]
        simpa [Fintype.card_fin] using Finset.card_le_univ (T p ∪ T u)
      omega
    have hnew_del : MatchesVec newP.1 (T p ∪ T u) (fun B => B ⊆ Γ ∧ p ∈ B)
        (fun B => forestScore x.graph ((T p).erase p ∪ T u) B) := by
      have hconv := matchesVec_dpConv hdisj_pu hp_del hbestPDel (fun B₁ hB₁ B₂ hB₂ _ _ => by
        have h := hcap_base B₁ hB₁ B₂ hB₂
        split_ifs <;> omega)
      refine matchesVec_congr hconv (fun B hB => ?_) (fun B hB ⟨⟨_, hpB⟩, _⟩ => ?_)
      · constructor
        · rintro ⟨⟨h1, hpB⟩, h2⟩
          refine ⟨fun v hv => ?_, (Finset.mem_inter.mp hpB).1⟩
          rcases Finset.mem_union.mp (hB hv) with hv1 | hv2
          · exact h1 (Finset.mem_inter.mpr ⟨hv, hv1⟩)
          · exact h2 (Finset.mem_inter.mpr ⟨hv, hv2⟩)
        · rintro ⟨hBΓ, hpB⟩
          exact ⟨⟨Finset.inter_subset_left.trans hBΓ, Finset.mem_inter.mpr ⟨hpB, hTu_self p hpR⟩⟩,
            Finset.inter_subset_left.trans hBΓ⟩
      · rw [forestScore_union hdisj_erase, hsc_p_eq B, hsc_Tu_pDel B (Finset.mem_inter.mp hpB).1]
    have hp_no_Tu_other : ∀ w ∈ T u, idxAdj x.graph p w → w = u := by
      intro w hwTu hadj
      by_contra hwu
      have hpTu : p ∈ T u := hT_closed u huR w (Finset.mem_erase.mpr ⟨hwu, hwTu⟩) p hadj.symm
      exact Finset.disjoint_left.mp hdisj_pu (hTu_self p hpR) hpTu
    have hnew_all : MatchesVec newP.2.1 (T p ∪ T u)
        (fun B => B ⊆ Γ ∧ p ∉ B ∧ ∀ w ∈ (T p).erase p ∪ T u, idxAdj x.graph p w → w ∈ B)
        (fun B => forestScore x.graph ((T p).erase p ∪ T u) B) := by
      have hconv := matchesVec_dpConv hdisj_pu hp_all hu_del (fun B₁ hB₁ B₂ hB₂ _ _ => by
        have h := hcap_base B₁ hB₁ B₂ hB₂; omega)
      refine matchesVec_congr hconv (fun B hB => ?_) (fun B _ h => ?_)
      · constructor
        · rintro ⟨⟨h1, hpB, hall⟩, ⟨h2, huB⟩⟩
          refine ⟨fun v hv => ?_, fun h => hpB (Finset.mem_inter.mpr ⟨h, hTu_self p hpR⟩), ?_⟩
          · rcases Finset.mem_union.mp (hB hv) with hv1 | hv2
            · exact h1 (Finset.mem_inter.mpr ⟨hv, hv1⟩)
            · exact h2 (Finset.mem_inter.mpr ⟨hv, hv2⟩)
          · intro w hw hadj
            rcases Finset.mem_union.mp hw with hw1 | hw2
            · exact (Finset.mem_inter.mp (hall w hw1 hadj)).1
            · rw [hp_no_Tu_other w hw2 hadj]; exact (Finset.mem_inter.mp huB).1
        · rintro ⟨hBΓ, hpB, hall⟩
          refine ⟨⟨Finset.inter_subset_left.trans hBΓ, fun h => hpB (Finset.mem_inter.mp h).1,
            fun w hw hadj => Finset.mem_inter.mpr
              ⟨hall w (Finset.mem_union_left _ hw) hadj, Finset.erase_subset p (T p) hw⟩⟩,
            ⟨Finset.inter_subset_left.trans hBΓ, Finset.mem_inter.mpr
              ⟨hall u (Finset.mem_union_right _ (hTu_self u huR)) hadj_up.symm, hTu_self u huR⟩⟩⟩
      · rcases h with ⟨⟨_, hpB, _⟩, _⟩
        have hpB' : p ∉ B := fun h => hpB (Finset.mem_inter.mpr ⟨h, hTu_self p hpR⟩)
        rw [forestScore_union hdisj_erase, hsc_p_eq B, hsc_Tu_pAlive B hpB']
    have hnew_al : MatchesVec newP.2.2 (T p ∪ T u)
        (fun B => B ⊆ Γ ∧ p ∉ B ∧ ∃ w ∈ (T p).erase p ∪ T u, idxAdj x.graph p w ∧ w ∉ B)
        (fun B => forestScore x.graph ((T p).erase p ∪ T u) B) := by
      have hconv1 := matchesVec_dpConv hdisj_pu hp_al huAny (fun B₁ hB₁ B₂ hB₂ _ _ => by
        have h := hcap_base B₁ hB₁ B₂ hB₂; omega)
      have hconv2 := matchesVec_dpConv hdisj_pu hp_all huAlive (fun B₁ hB₁ B₂ hB₂ _ _ => by
        have h := hcap_base B₁ hB₁ B₂ hB₂; omega)
      have hcomb := matchesVec_dpMaxVec hconv1 hconv2
      refine matchesVec_congr hcomb (fun B hB => ?_) (fun B _ h => ?_)
      · constructor
        · rintro (⟨⟨h1, hpB, w, hw, hadj, hwB⟩, h2⟩ | ⟨⟨h1, hpB, _⟩, ⟨h2, huB⟩⟩)
          · refine ⟨fun v hv => ?_, fun h => hpB (Finset.mem_inter.mpr ⟨h, hTu_self p hpR⟩),
              w, Finset.mem_union_left _ hw, hadj,
              fun h => hwB (Finset.mem_inter.mpr ⟨h, Finset.erase_subset p (T p) hw⟩)⟩
            rcases Finset.mem_union.mp (hB hv) with hv1 | hv2
            · exact h1 (Finset.mem_inter.mpr ⟨hv, hv1⟩)
            · exact h2 (Finset.mem_inter.mpr ⟨hv, hv2⟩)
          · refine ⟨fun v hv => ?_, fun h => hpB (Finset.mem_inter.mpr ⟨h, hTu_self p hpR⟩),
              u, Finset.mem_union_right _ (hTu_self u huR), hadj_up.symm,
              fun h => huB (Finset.mem_inter.mpr ⟨h, hTu_self u huR⟩)⟩
            rcases Finset.mem_union.mp (hB hv) with hv1 | hv2
            · exact h1 (Finset.mem_inter.mpr ⟨hv, hv1⟩)
            · exact h2 (Finset.mem_inter.mpr ⟨hv, hv2⟩)
        · rintro ⟨hBΓ, hpB, w, hw, hadj, hwB⟩
          by_cases hexOld : ∃ z ∈ (T p).erase p, idxAdj x.graph p z ∧ z ∉ B
          · obtain ⟨z, hz, hadjz, hzB⟩ := hexOld
            exact Or.inl ⟨⟨Finset.inter_subset_left.trans hBΓ,
              fun h => hpB (Finset.mem_inter.mp h).1,
              z, hz, hadjz, fun h => hzB (Finset.mem_inter.mp h).1⟩,
              Finset.inter_subset_left.trans hBΓ⟩
          · push Not at hexOld
            have hwTu : w ∈ T u := by
              rcases Finset.mem_union.mp hw with hw1 | hw2
              · exact absurd (hexOld w hw1 hadj) hwB
              · exact hw2
            have hwu : w = u := hp_no_Tu_other w hwTu hadj
            subst hwu
            exact Or.inr ⟨⟨Finset.inter_subset_left.trans hBΓ,
              fun h => hpB (Finset.mem_inter.mp h).1,
              fun z hz hadjz => Finset.mem_inter.mpr ⟨hexOld z hz hadjz,
                Finset.erase_subset p (T p) hz⟩⟩,
              ⟨Finset.inter_subset_left.trans hBΓ, fun h => hwB (Finset.mem_inter.mp h).1⟩⟩
      · have hpB' : p ∉ B := by
          rcases h with ⟨⟨_, hpB, _⟩, _⟩ | ⟨⟨_, hpB, _⟩, _⟩
          · exact fun h' => hpB (Finset.mem_inter.mpr ⟨h', hTu_self p hpR⟩)
          · exact fun h' => hpB (Finset.mem_inter.mpr ⟨h', hTu_self p hpR⟩)
        rw [forestScore_union hdisj_erase, hsc_p_eq B, hsc_Tu_pAlive B hpB']
    let tbl' := (List.range n).map fun i => if i == pVal then newP else tbl.getD i (dpZeroNode n)
    refine ⟨hrem'_nodup, hrem'_lt, hrem'_len, by simp [hn_eq], D, T', ?_, ?_, ?_, ?_, hD_closed, ?_,
      hcompAcc, ?_⟩
    · intro r hr
      simp only [T']
      split_ifs with hrp
      · subst hrp; exact Finset.mem_union_left _ (hTu_self p hpR)
      · exact hTu_self r ((hmem_R' r).mp hr).2
    · intro r hr
      simp only [T']
      split_ifs with hrp
      · subst hrp; exact Finset.disjoint_union_right.mpr ⟨hDT_disj p hpR, hDT_disj u huR⟩
      · exact hDT_disj r ((hmem_R' r).mp hr).2
    · intro r₁ hr₁ r₂ hr₂ hne
      have hr₁' := (hmem_R' r₁).mp hr₁
      have hr₂' := (hmem_R' r₂).mp hr₂
      simp only [T']
      split_ifs with h1 h2 h3
      · exact absurd (h1.trans h2.symm) hne
      · subst h1
        exact Finset.disjoint_union_left.mpr ⟨hTT_disj p hr₁'.2 r₂ hr₂'.2 hne,
          hTT_disj u huR r₂ hr₂'.2 hr₂'.1.symm⟩
      · subst h3
        exact Finset.disjoint_union_right.mpr ⟨hTT_disj r₁ hr₁'.2 p hr₂'.2 hne,
          hTT_disj r₁ hr₁'.2 u huR hr₁'.1⟩
      · exact hTT_disj r₁ hr₁'.2 r₂ hr₂'.2 hne
    · intro v
      rcases hcover v with hvD | ⟨r, hrR, hvr⟩
      · exact Or.inl hvD
      · by_cases hru : r = u
        · subst hru
          exact Or.inr ⟨p, hpR', by simp [T', hvr]⟩
        · refine Or.inr ⟨r, (hmem_R' r).mpr ⟨hru, hrR⟩, ?_⟩
          simp only [T']
          split_ifs with hrp
          · subst hrp; exact Finset.mem_union_left _ hvr
          · exact hvr
    · intro r hr v hv w hadj
      by_cases hrp : r = p
      · subst hrp
        rw [hTp'_erase] at hv
        simp only [T', ↓reduceIte]
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · exact Finset.mem_union_left _ (hT_closed p hpR v hv1 w hadj)
        · by_cases hvu : v = u
          · subst hvu
            rcases hu_nbrs_in w hadj with rfl | hw
            · exact Finset.mem_union_left _ (hTu_self p hpR)
            · exact Finset.mem_union_right _ (Finset.erase_subset u (T u) hw)
          · exact Finset.mem_union_right _
              (hT_closed u huR v (Finset.mem_erase.mpr ⟨hvu, hv2⟩) w hadj)
      · simp only [T', hrp, ↓reduceIte] at hv ⊢
        exact hT_closed r ((hmem_R' r).mp hr).2 v hv w hadj
    · intro r hr
      have hget : tbl'.getD r.1 (dpZeroNode n) =
          if r.1 == pVal then newP else tbl.getD r.1 (dpZeroNode n) :=
        getD_map_range n _ (dpZeroNode n) r.2
      rw [hget]
      by_cases hrp : r = p
      · subst hrp
        have hpval_beq : (p.1 == pVal) = true := beq_self_eq_true pVal
        simp only [hpval_beq, ↓reduceIte]
        rw [hTp'_erase]
        simp only [T', ↓reduceIte]
        exact ⟨hnew_del, hnew_all, hnew_al⟩
      · have hneVal : (r.1 == pVal) = false := beq_false_of_ne (fun h => hrp (Fin.ext h))
        simp only [hneVal, Bool.false_eq_true, ↓reduceIte, T', hrp]
        exact htbl r ((hmem_R' r).mp hr).2

/-- **Exact optimality of `forestDP` on all forests (`D(G) ≤ 1`)**: for every TMCV instance `x`
with degeneracy at most `1`, `forestDP x = x.opt`. -/
theorem forestDP_eq_opt {x : TMCVInstance} (hdeg : x.degeneracy ≤ 1) :
    forestDP x = x.opt := by
  let n := x.graph.distinctVertices.length
  have hinv_iter : ∀ t ≤ n, PeelingInv x t ((forestDPStep x)^[t] (forestDPInit x)) := by
    intro t ht
    induction t with
    | zero => exact peelingInv_init x
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact peelingInv_step hdeg (by omega) (ih (by omega))
  have hfin := hinv_iter n le_rfl
  obtain ⟨D, T, _, _, _, hcover, _, _, hcompAcc, _⟩ := hfin.exists_partition
  have hrem0 : ((forestDPStep x)^[n] (forestDPInit x)).1 = [] :=
    List.eq_nil_of_length_eq_zero (by rw [hfin.rem_len]; omega)
  have hD_univ : D = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    rcases hcover v with hvD | ⟨u, huR, _⟩
    · exact hvD
    · exfalso
      have := (Finset.mem_filter.mp huR).2
      rw [hrem0] at this
      exact List.not_mem_nil this
  rw [hD_univ] at hcompAcc
  -- Bridge `forestScore x.graph Finset.univ B` to `tmcvObj x.graph.induced B_vert`.
  have hdegG : x.graph.induced.degeneracy ≤ 1 := by rwa [TMCVInstance.degeneracy_eq] at hdeg
  let eqv := finVertEquiv x.graph
  let Γ : Finset (Fin n) := Finset.univ.filter fun u =>
    x.graph.distinctVertices.getD u.1 0 ∈ x.candidates
  have hscore_eq : ∀ B : Finset (Fin n),
      forestScore x.graph Finset.univ B = tmcvObj x.graph.induced (B.image eqv) := by
    intro B
    rw [tmcvObj_eq_card_affectedVertices, forestScore]
    refine Finset.card_bij (fun u _ => eqv u) (fun u hu => ?_)
      (fun _ _ _ _ h => eqv.injective h) (fun v hv => ?_)
    · rcases Finset.mem_filter.mp hu with ⟨_, huB, ⟨w, hadj⟩, hall⟩
      rw [mem_affectedVertices_iff_of_degeneracy_le_one hdegG]
      refine ⟨fun h => ?_, ?_, ?_⟩
      · rcases Finset.mem_image.mp h with ⟨u', hu'B, hEq⟩
        exact huB (eqv.injective hEq ▸ hu'B)
      · rw [← x.graph.induced.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨eqv w, (x.graph.induced.mem_neighborFinset _ _).mpr hadj⟩
      · intro z hadjz
        have hpre : idxAdj x.graph u (eqv.symm z) := by
          change x.graph.induced.Adj (eqv u) (eqv (eqv.symm z))
          rwa [eqv.apply_symm_apply]
        exact Finset.mem_image.mpr ⟨eqv.symm z, hall _ hpre, eqv.apply_symm_apply z⟩
    · rw [mem_affectedVertices_iff_of_degeneracy_le_one hdegG] at hv
      rcases hv with ⟨hvB, hpos, hall⟩
      refine ⟨eqv.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩,
        eqv.apply_symm_apply v⟩
      · intro h; exact hvB (Finset.mem_image.mpr ⟨eqv.symm v, h, eqv.apply_symm_apply v⟩)
      · rw [← x.graph.induced.card_neighborFinset_eq_degree, Finset.card_pos] at hpos
        obtain ⟨z, hz⟩ := hpos
        refine ⟨eqv.symm z, ?_⟩
        change x.graph.induced.Adj (eqv (eqv.symm v)) (eqv (eqv.symm z))
        rw [eqv.apply_symm_apply, eqv.apply_symm_apply]
        exact (x.graph.induced.mem_neighborFinset v z).mp hz
      · intro w hadjw
        have hadjv : x.graph.induced.Adj v (eqv w) := by
          have : x.graph.induced.Adj (eqv (eqv.symm v)) (eqv w) := hadjw
          rwa [eqv.apply_symm_apply] at this
        rcases Finset.mem_image.mp (hall (eqv w) hadjv) with ⟨w', hw'B, hEq⟩
        exact eqv.injective hEq ▸ hw'B
  have hcand_iff : ∀ B : Finset (Fin n), B ⊆ Γ ↔ B.image eqv ⊆ x.candFinset := by
    intro B
    constructor
    · intro hB v hv
      rcases Finset.mem_image.mp hv with ⟨u, huB, rfl⟩
      rw [TMCVInstance.mem_candFinset]
      exact (Finset.mem_filter.mp (hB huB)).2
    · intro hB u hu
      have h1 := (TMCVInstance.mem_candFinset x (eqv u)).mp
        (hB (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1⟩
  -- Compare `forestDP x` and `x.opt` from both sides.
  let compAcc := ((forestDPStep x)^[n] (forestDPInit x)).2.2
  let vals := ((List.range (n + 1)).filter fun c => decide (c ≤ x.budget)).map fun c =>
    compAcc.getD c 0
  have hDP_def : forestDP x = vals.foldl max 0 - 1 := rfl
  have hge1 : 1 ≤ vals.foldl max 0 := by
    have h0 : forestScore x.graph Finset.univ ∅ + 1 ≤ compAcc.getD 0 0 :=
      (hcompAcc.2 0 (Nat.zero_le n)).1 ∅ (Finset.subset_univ _) rfl (Finset.empty_subset _)
    have hmem : compAcc.getD 0 0 ∈ vals :=
      List.mem_map.mpr ⟨0, List.mem_filter.mpr
        ⟨List.mem_range.mpr (Nat.succ_pos n), decide_eq_true (Nat.zero_le _)⟩, rfl⟩
    have hle := le_foldl_max_of_mem (a := 0) hmem
    omega
  apply le_antisymm
  · rw [hDP_def]
    have hne : vals.foldl max 0 ≠ 0 := by omega
    obtain ⟨v, hv_mem, hv_eq⟩ := exists_eq_foldl_max_zero hne
    rcases List.mem_map.mp hv_mem with ⟨c, hc_flt, hvc⟩
    rcases List.mem_filter.mp hc_flt with ⟨hc_rng, hc_bud⟩
    have hc_le_n : c ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hc_rng)
    have hc_le_b : c ≤ x.budget := of_decide_eq_true hc_bud
    have hcomp_ne : compAcc.getD c 0 ≠ 0 := by rw [hvc, hv_eq]; exact hne
    obtain ⟨B, _, hBc, hBΓ, hsc⟩ := (hcompAcc.2 c hc_le_n).2 hcomp_ne
    dsimp only at hsc
    rw [TMCVInstance.opt_eq, ← hv_eq, ← hvc, ← hsc, Nat.add_sub_cancel, hscore_eq B]
    exact tmcvObj_le_tmcvOpt x.graph.induced ((hcand_iff B).mp hBΓ)
      (by rw [Finset.card_image_of_injective _ eqv.injective, hBc]; exact hc_le_b)
  · rw [TMCVInstance.opt_eq, hDP_def]
    obtain ⟨Bvert, hBΓ, hBb, hEq⟩ :=
      exists_tmcvObj_eq_tmcvOpt x.graph.induced x.candFinset x.budget
    let B : Finset (Fin n) := Bvert.image eqv.symm
    have hBimg : B.image eqv = Bvert := by
      ext v; simp only [B, Finset.mem_image]
      constructor
      · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw
      · intro hv; exact ⟨eqv.symm v, ⟨v, hv, rfl⟩, eqv.apply_symm_apply v⟩
    have hBc_le_n : B.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ B
    have hBc_le_b : B.card ≤ x.budget := by
      rwa [← Finset.card_image_of_injective B eqv.injective, hBimg]
    have h1 : forestScore x.graph Finset.univ B + 1 ≤ compAcc.getD B.card 0 :=
      (hcompAcc.2 B.card hBc_le_n).1 B (Finset.subset_univ B) rfl
        ((hcand_iff B).mpr (hBimg ▸ hBΓ))
    have hmem : compAcc.getD B.card 0 ∈ vals :=
      List.mem_map.mpr ⟨B.card, List.mem_filter.mpr
        ⟨List.mem_range.mpr (by omega), decide_eq_true hBc_le_b⟩, rfl⟩
    have hle := le_foldl_max_of_mem (a := 0) hmem
    rw [← hEq, ← hBimg, ← hscore_eq B]
    omega

/-- Length and entry bound for a DP vector of capacity `n`. -/
@[expose] def DPVecBounded (n : ℕ) (v : List ℕ) : Prop := v.length = n + 1 ∧ ∀ a ∈ v, a ≤ n + 1

/-- Componentwise `DPVecBounded` for a 3-vector DP node table. -/
@[expose] def DPNodeBounded (n : ℕ) (e : DPNodeTable) : Prop :=
  DPVecBounded n e.1 ∧ DPVecBounded n e.2.1 ∧ DPVecBounded n e.2.2

/-- Unconditional size bound preserved by `forestDPInit` and `forestDPStep`. -/
@[expose] def DPStateBounded (n : ℕ) (st : DPState) : Prop :=
  st.1.length ≤ n ∧ (∀ u ∈ st.1, u ≤ n) ∧
  st.2.1.length = n ∧ (∀ e ∈ st.2.1, DPNodeBounded n e) ∧ DPVecBounded n st.2.2

private lemma dpVecBounded_dpMaxVec {n : ℕ} {f g : List ℕ}
    (hf : DPVecBounded n f) (hg : DPVecBounded n g) : DPVecBounded n (dpMaxVec n f g) := by
  refine ⟨by simp [dpMaxVec], fun a ha => ?_⟩
  rcases List.mem_map.mp ha with ⟨c, _, rfl⟩
  have hget : ∀ {v : List ℕ}, DPVecBounded n v → v.getD c 0 ≤ n + 1 := fun {v} hv => by
    by_cases hc : c < v.length
    · rw [List.getD_eq_getElem _ _ hc]; exact hv.2 _ (List.getElem_mem hc)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hc)]; exact Nat.zero_le _
  exact max_le (hget hf) (hget hg)

private lemma dpVecBounded_dpConv {n : ℕ} (f g : List ℕ) : DPVecBounded n (dpConv n f g) := by
  refine ⟨by simp [dpConv], fun a ha => ?_⟩
  rcases List.mem_map.mp ha with ⟨c, _, rfl⟩
  refine foldl_max_le (Nat.zero_le _) fun z hz => ?_
  rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
  unfold dpOptAdd; split_ifs <;> [exact Nat.zero_le _; exact Nat.min_le_left _ _]

/-- `forestDPInit x` unconditionally satisfies `DPStateBounded`. -/
theorem dpStateBounded_init (x : TMCVInstance) :
    DPStateBounded x.graph.distinctVertices.length (forestDPInit x) := by
  refine ⟨by simp [forestDPInit], fun u hu => ?_, by simp [forestDPInit], fun e he => ?_,
    ⟨by simp [forestDPInit], fun a ha => ?_⟩⟩
  · simp only [forestDPInit, List.mem_range] at hu; omega
  · simp only [forestDPInit, List.mem_map] at he; rcases he with ⟨u, _, rfl⟩
    refine ⟨⟨by simp [dpInitNode], fun a ha => ?_⟩, ⟨by simp [dpInitNode], fun a ha => ?_⟩,
      ⟨by simp [dpInitNode], fun a ha => ?_⟩⟩
    · rcases List.mem_map.mp ha with ⟨c, _, rfl⟩; split_ifs <;> omega
    · rcases List.mem_map.mp ha with ⟨c, _, rfl⟩; split_ifs <;> omega
    · rcases List.mem_map.mp ha with ⟨c, _, rfl⟩; omega
  · simp only [forestDPInit, List.mem_map] at ha; rcases ha with ⟨c, _, rfl⟩; split_ifs <;> omega

/-- `forestDPStep x` unconditionally preserves `DPStateBounded`. -/
theorem dpStateBounded_step (x : TMCVInstance) {st : DPState}
    (h : DPStateBounded x.graph.distinctVertices.length st) :
    DPStateBounded x.graph.distinctVertices.length (forestDPStep x st) := by
  unfold forestDPStep; dsimp only; split_ifs
  · exact h
  · exact ⟨(List.length_filter_le _ _).trans h.1, fun w hw => h.2.1 w (List.mem_filter.mp hw).1,
      h.2.2.1, h.2.2.2.1, dpVecBounded_dpConv _ _⟩
  · refine ⟨(List.length_filter_le _ _).trans h.1, fun w hw => h.2.1 w (List.mem_filter.mp hw).1,
      by simp, fun e he => ?_, h.2.2.2.2⟩
    rcases List.mem_map.mp he with ⟨i, _, rfl⟩
    split_ifs
    · exact ⟨dpVecBounded_dpConv _ _, dpVecBounded_dpConv _ _,
        dpVecBounded_dpMaxVec (dpVecBounded_dpConv _ _) (dpVecBounded_dpConv _ _)⟩
    · by_cases hi : i < st.2.1.length
      · rw [List.getD_eq_getElem _ _ hi]; exact h.2.2.2.1 _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
        have hz : DPVecBounded x.graph.distinctVertices.length
            ((List.range (x.graph.distinctVertices.length + 1)).map fun _ => 0) :=
          ⟨by simp, fun a ha => by rcases List.mem_map.mp ha with ⟨_, _, rfl⟩; omega⟩
        exact ⟨hz, hz, hz⟩

end ForestDPCorrectness

end Papers.arxiv_2012_10036
