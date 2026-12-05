module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarsho Sannyasi, "Improved Approximation
   Algorithms for Weighted Edge Coloring of Graphs", arXiv:2012.15056,
   https://arxiv.org/abs/2012.15056. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2012_15056.BinPacking

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Online Weighted Edge Coloring (Algorithms 1 & 2, Lemma 4, Theorem 1, Corollary 2)

This module formalizes Section 3 of Debarsho Sannyasi, *"Improved Approximation Algorithms for
Weighted Edge Coloring of Graphs"* (`arXiv:2012.15056`):

- **Algorithms 1 & 2** (`main.tex:188-219`): deterministic irrevocable online weighted edge
  coloring algorithms for undirected loopless multigraphs using NEXT-FIT (`onlineNextFitRun`,
  `onlineNextFitColoring`) and HARMONIC₁₂ (`onlineHarmonic12Run`, `onlineHarmonic12Coloring`),
  selecting the least-numbered color empty for both endpoints whenever a new open color is needed.
- **Lemma 4** (`\label{l2}`, `main.tex:247-255`): at any arrival instant, every vertex has at most
  `2m - 1` closed colors under Algorithm 1 (`lemma_onlineNextFit_closed_bound`), and at most
  `(391 / 231) * m ≤ 1.693 * m` closed colors under Algorithm 2
  (`lemma_onlineHarmonic12_closed_bound`).
- **Theorem 1** (`\label{main1}`, `main.tex:259-282`): Algorithm 1 properly colors any edge
  arrival stream using at most `4m + 2t` colors (indeed `4m - 1 + 2t` for `m ≥ 1`), and
  Algorithm 2 properly colors any edge arrival stream using at most
  `(782 / 231) * m + 24t ≤ 1.693 * 2m + 24t` colors.
- **Corollary 2** (`main.tex:284-287`): whenever `t = o(m)`, the asymptotic competitive ratio is
  at most `1.693 * 2 = 3.386 < 3.39` for Algorithm 2 and `4` for Algorithm 1.
-/

public section

namespace Papers.arxiv_2012_15056

open scoped BigOperators

universe u v

/-! ### Least unused natural color selection -/

private theorem exists_notMem_finset (s : Finset ℕ) : ∃ c : ℕ, c ∉ s := by
  by_contra hall
  push Not at hall
  have hsub : Finset.range (s.card + 1) ⊆ s := fun c _ ↦ hall c
  have hle := Finset.card_le_card hsub
  simp at hle

/-- The least natural number not in a finite set `s : Finset ℕ`. -/
noncomputable def leastNotIn (s : Finset ℕ) : ℕ := by
  classical
  exact Nat.find (exists_notMem_finset s)

/-- `leastNotIn s` is not an element of `s`. -/
theorem leastNotIn_notMem (s : Finset ℕ) : leastNotIn s ∉ s := by
  classical
  exact Nat.find_spec (exists_notMem_finset s)

/-- Any `c ∉ s` is at least `leastNotIn s`. -/
theorem leastNotIn_le_of_notMem {s : Finset ℕ} {c : ℕ} (hc : c ∉ s) :
    leastNotIn s ≤ c := by
  classical
  exact Nat.find_min' (exists_notMem_finset s) hc

/-- Pigeonhole upper bound: `leastNotIn s ≤ s.card`. -/
theorem leastNotIn_le_card (s : Finset ℕ) : leastNotIn s ≤ s.card := by
  by_contra hgt
  push Not at hgt
  have hsub : Finset.range (s.card + 1) ⊆ s := by
    intro c hc
    rw [Finset.mem_range] at hc
    by_contra hnot
    have := leastNotIn_le_of_notMem hnot
    omega
  have hle := Finset.card_le_card hsub
  simp at hle

/-- Lower bound: if `Finset.range k ⊆ s`, then `k ≤ leastNotIn s`. -/
theorem le_leastNotIn_of_range_subset {s : Finset ℕ} {k : ℕ} (hk : Finset.range k ⊆ s) :
    k ≤ leastNotIn s := by
  by_contra hlt
  push Not at hlt
  exact leastNotIn_notMem s (hk (Finset.mem_range.2 hlt))

/-- Exact value on a contiguous range: `leastNotIn (Finset.range k) = k`. -/
theorem leastNotIn_range (k : ℕ) : leastNotIn (Finset.range k) = k :=
  le_antisymm (by simpa using leastNotIn_le_card (Finset.range k))
    (le_leastNotIn_of_range_subset (Finset.Subset.refl _))

/-! ### Parameterized online edge-coloring state machine (Algorithms 1 & 2) -/

/-- State of the online weighted edge-coloring algorithm parameterized by an item-class type `κ`
(`Unit` for Algorithm 1 / NEXT-FIT; `Fin 12` for Algorithm 2 / HARMONIC₁₂). -/
@[ext]
structure OnlineState (V : Type u) (E : Type v) (κ : Type*) where
  /-- Irrevocable color assigned to each edge that has arrived (`none` before arrival). -/
  colorOf : E → Option ℕ
  /-- Current open color for unordered endpoint pair `p` and item class `i`. -/
  openColor : Sym2 V → κ → Option ℕ
  /-- Set of all non-empty (open or closed) colors at vertex `v`. -/
  usedColors : V → Finset ℕ
  /-- Set of permanently closed colors at vertex `v`. -/
  closedColors : V → Finset ℕ
  /-- Current total weight of edges colored `c` incident to vertex `v`. -/
  load : V → ℕ → ℝ

/-- Initial empty state before any edges arrive. -/
def OnlineState.empty (V : Type u) (E : Type v) (κ : Type*) : OnlineState V E κ where
  colorOf _ := none
  openColor _ _ := none
  usedColors _ := ∅
  closedColors _ := ∅
  load _ _ := 0

/-- Initial empty state has no assigned edge colors. -/
@[simp] theorem OnlineState.empty_colorOf (V : Type u) (E : Type v) (κ : Type*) (e : E) :
    (OnlineState.empty V E κ).colorOf e = none := by
  simp [OnlineState.empty]

/-- Initial empty state has no open colors. -/
@[simp] theorem OnlineState.empty_openColor (V : Type u) (E : Type v) (κ : Type*)
    (p : Sym2 V) (i : κ) : (OnlineState.empty V E κ).openColor p i = none := by
  simp [OnlineState.empty]

/-- Initial empty state has no used colors at any vertex. -/
@[simp] theorem OnlineState.empty_usedColors (V : Type u) (E : Type v) (κ : Type*) (v : V) :
    (OnlineState.empty V E κ).usedColors v = ∅ := by
  simp [OnlineState.empty]

/-- Initial empty state has no closed colors at any vertex. -/
@[simp] theorem OnlineState.empty_closedColors (V : Type u) (E : Type v) (κ : Type*) (v : V) :
    (OnlineState.empty V E κ).closedColors v = ∅ := by
  simp [OnlineState.empty]

/-- Initial empty state has load `0` everywhere. -/
@[simp] theorem OnlineState.empty_load (V : Type u) (E : Type v) (κ : Type*) (v : V) (c : ℕ) :
    (OnlineState.empty V E κ).load v c = 0 := by
  simp [OnlineState.empty]

/-- Status of palette color `c` at vertex `v` in state `st` (Definition 2, `main.tex:172-177`). -/
noncomputable def OnlineState.status {V : Type u} {E : Type v} {κ : Type*}
    (st : OnlineState V E κ) (v : V) (c : ℕ) : ColorStatus := by
  classical
  exact if c ∈ st.closedColors v then ColorStatus.closed
    else if c ∈ st.usedColors v then ColorStatus.openColor
    else ColorStatus.empty

/-- Union of non-empty colors at the two endpoints of an unordered pair `p : Sym2 V`. -/
def unionUsed {V : Type u} {E : Type v} {κ : Type*}
    (st : OnlineState V E κ) (p : Sym2 V) : Finset ℕ :=
  Sym2.lift ⟨fun u v ↦ st.usedColors u ∪ st.usedColors v,
    fun _ _ ↦ Finset.union_comm _ _⟩ p

/-- `unionUsed` on a concrete pair `s(u, v)` is the union of used colors at `u` and `v`. -/
theorem unionUsed_mk {V : Type u} {E : Type v} {κ : Type*}
    (st : OnlineState V E κ) (u v : V) :
    unionUsed st s(u, v) = st.usedColors u ∪ st.usedColors v := by
  simp [unionUsed]

/-- Membership in `unionUsed st p` holds iff `c` is used at some endpoint of `p`. -/
theorem mem_unionUsed_iff {V : Type u} {E : Type v} {κ : Type*}
    (st : OnlineState V E κ) {p : Sym2 V} {c : ℕ} :
    c ∈ unionUsed st p ↔ ∃ v ∈ p, c ∈ st.usedColors v := by
  induction p using Sym2.ind with
  | _ u v =>
    rw [unionUsed_mk, Finset.mem_union]
    simp only [Sym2.mem_iff]
    constructor
    · rintro (hu | hv)
      · exact ⟨u, Or.inl rfl, hu⟩
      · exact ⟨v, Or.inr rfl, hv⟩
    · rintro ⟨w, rfl | rfl, hw⟩
      · exact Or.inl hw
      · exact Or.inr hw

/-- One online step processing the arrival of edge `e` in multigraph `G` with weight `w e` and
class `cls (w e)`: uses the current open color if it fits at both endpoints, otherwise closes it
(if present) and assigns the least color empty for both endpoints. -/
noncomputable def onlineStep {V : Type u} {E : Type v} {κ : Type*}
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (cls : ℝ → κ)
    (st : OnlineState V E κ) (e : E) : OnlineState V E κ := by
  classical
  let p := G.ends e
  let x := w e
  let i := cls x
  exact match st.openColor p i with
  | some c =>
    if ∀ v ∈ p, st.load v c + x ≤ 1 then
      { colorOf := fun e' ↦ if e' = e then some c else st.colorOf e'
        openColor := st.openColor
        usedColors := st.usedColors
        closedColors := st.closedColors
        load := fun v c' ↦ if v ∈ p ∧ c' = c then st.load v c' + x else st.load v c' }
    else
      let c' := leastNotIn (unionUsed st p)
      { colorOf := fun e' ↦ if e' = e then some c' else st.colorOf e'
        openColor := fun p' i' ↦ if p' = p ∧ i' = i then some c' else st.openColor p' i'
        usedColors := fun v ↦ if v ∈ p then insert c' (st.usedColors v) else st.usedColors v
        closedColors := fun v ↦ if v ∈ p then insert c (st.closedColors v) else st.closedColors v
        load := fun v c'' ↦ if v ∈ p ∧ c'' = c' then x else st.load v c'' }
  | none =>
    let c' := leastNotIn (unionUsed st p)
    { colorOf := fun e' ↦ if e' = e then some c' else st.colorOf e'
      openColor := fun p' i' ↦ if p' = p ∧ i' = i then some c' else st.openColor p' i'
      usedColors := fun v ↦ if v ∈ p then insert c' (st.usedColors v) else st.usedColors v
      closedColors := st.closedColors
      load := fun v c'' ↦ if v ∈ p ∧ c'' = c' then x else st.load v c'' }

/-- Equation lemma for `onlineStep` when no open color exists for `(G.ends e, cls (w e))`. -/
theorem onlineStep_of_openColor_none {V : Type u} {E : Type v} {κ : Type*}
    [DecidableEq V] [DecidableEq E] [DecidableEq κ]
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (cls : ℝ → κ)
    (st : OnlineState V E κ) (e : E)
    (hopen : st.openColor (G.ends e) (cls (w e)) = none) :
    let c' := leastNotIn (unionUsed st (G.ends e))
    onlineStep G w cls st e =
      { colorOf := fun e' ↦ if e' = e then some c' else st.colorOf e'
        openColor := fun p' i' ↦
          if p' = G.ends e ∧ i' = cls (w e) then some c' else st.openColor p' i'
        usedColors := fun v ↦
          if v ∈ G.ends e then insert c' (st.usedColors v) else st.usedColors v
        closedColors := st.closedColors
        load := fun v c'' ↦ if v ∈ G.ends e ∧ c'' = c' then w e else st.load v c'' } := by
  classical
  dsimp only
  ext x <;> simp only [onlineStep, hopen] <;> split_ifs <;> rfl

/-- Equation lemma for `onlineStep` when the open color `c` accommodates edge `e`. -/
theorem onlineStep_of_openColor_some_fit {V : Type u} {E : Type v} {κ : Type*}
    [DecidableEq V] [DecidableEq E]
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (cls : ℝ → κ)
    (st : OnlineState V E κ) (e : E) {c : ℕ}
    (hopen : st.openColor (G.ends e) (cls (w e)) = some c)
    (hfit : ∀ v ∈ G.ends e, st.load v c + w e ≤ 1) :
    onlineStep G w cls st e =
      { colorOf := fun e' ↦ if e' = e then some c else st.colorOf e'
        openColor := st.openColor
        usedColors := st.usedColors
        closedColors := st.closedColors
        load := fun v c' ↦
          if v ∈ G.ends e ∧ c' = c then st.load v c' + w e else st.load v c' } := by
  classical
  have hfit' : (∀ v ∈ G.ends e, st.load v c + w e ≤ 1) ↔ True := iff_true_intro hfit
  ext x <;> simp only [onlineStep, hopen, hfit', ↓reduceIte] <;> split_ifs <;> rfl

/-- Equation lemma for `onlineStep` when the open color `c` cannot accommodate `e` and is closed. -/
theorem onlineStep_of_openColor_some_nofit {V : Type u} {E : Type v} {κ : Type*}
    [DecidableEq V] [DecidableEq E] [DecidableEq κ]
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (cls : ℝ → κ)
    (st : OnlineState V E κ) (e : E) {c : ℕ}
    (hopen : st.openColor (G.ends e) (cls (w e)) = some c)
    (hnofit : ¬ ∀ v ∈ G.ends e, st.load v c + w e ≤ 1) :
    let c' := leastNotIn (unionUsed st (G.ends e))
    onlineStep G w cls st e =
      { colorOf := fun e' ↦ if e' = e then some c' else st.colorOf e'
        openColor := fun p' i' ↦
          if p' = G.ends e ∧ i' = cls (w e) then some c' else st.openColor p' i'
        usedColors := fun v ↦
          if v ∈ G.ends e then insert c' (st.usedColors v) else st.usedColors v
        closedColors := fun v ↦
          if v ∈ G.ends e then insert c (st.closedColors v) else st.closedColors v
        load := fun v c'' ↦ if v ∈ G.ends e ∧ c'' = c' then w e else st.load v c'' } := by
  classical
  dsimp only
  ext x <;> simp only [onlineStep, hopen, hnofit, ↓reduceIte] <;> split_ifs <;> rfl

/-- Run the online algorithm on an arrival list `arr : List E`. -/
noncomputable def onlineRun {V : Type u} {E : Type v} {κ : Type*}
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (cls : ℝ → κ)
    (arr : List E) : OnlineState V E κ :=
  arr.foldl (onlineStep G w cls) (OnlineState.empty V E κ)

/-- Running `onlineRun` on the empty arrival list yields `OnlineState.empty`. -/
@[simp] theorem onlineRun_nil {V : Type u} {E : Type v} {κ : Type*}
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (cls : ℝ → κ) :
    onlineRun G w cls [] = OnlineState.empty V E κ := by
  simp [onlineRun]

/-- Total edge coloring extracted from `onlineRun` (defaulting unarrived edges to `0`). -/
noncomputable def onlineColoring {V : Type u} {E : Type v} {κ : Type*}
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (cls : ℝ → κ)
    (arr : List E) (e : E) : ℕ :=
  ((onlineRun G w cls arr).colorOf e).getD 0

/-- **Algorithm 1** (`main.tex:188-201`): online weighted edge coloring using NEXT-FIT. -/
noncomputable abbrev onlineNextFitRun {V : Type u} {E : Type v}
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (arr : List E) :
    OnlineState V E Unit :=
  onlineRun G w (fun _ ↦ ()) arr

/-- Color assignment produced by Algorithm 1 (NEXT-FIT). -/
noncomputable abbrev onlineNextFitColoring {V : Type u} {E : Type v}
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (arr : List E) : E → ℕ :=
  onlineColoring G w (fun _ ↦ ()) arr

/-- **Algorithm 2** (`main.tex:206-219`): online weighted edge coloring using HARMONIC₁₂. -/
noncomputable abbrev onlineHarmonic12Run {V : Type u} {E : Type v}
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (arr : List E) :
    OnlineState V E (Fin 12) :=
  onlineRun G w harmonicClass arr

/-- Color assignment produced by Algorithm 2 (HARMONIC₁₂). -/
noncomputable abbrev onlineHarmonic12Coloring {V : Type u} {E : Type v}
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (arr : List E) : E → ℕ :=
  onlineColoring G w harmonicClass arr

/-- `onlineRun` on an appended arrival list continues from the prefix state. -/
theorem onlineRun_append {V : Type u} {E : Type v} {κ : Type*}
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (cls : ℝ → κ)
    (arr₁ arr₂ : List E) :
    onlineRun G w cls (arr₁ ++ arr₂) =
      arr₂.foldl (onlineStep G w cls) (onlineRun G w cls arr₁) := by
  simp [onlineRun, List.foldl_append]

/-- Single-edge append unfolding of `onlineRun`. -/
theorem onlineRun_append_singleton {V : Type u} {E : Type v} {κ : Type*}
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (cls : ℝ → κ)
    (arr : List E) (e : E) :
    onlineRun G w cls (arr ++ [e]) = onlineStep G w cls (onlineRun G w cls arr) e := by
  simp [onlineRun_append]

/-- **Irrevocability**: once an edge `e` has arrived in a duplicate-free prefix `arr₁`, no
subsequent distinct arrivals `arr₂` ever modify `colorOf e`. -/
theorem onlineRun_colorOf_append {V : Type u} {E : Type v} {κ : Type*}
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (cls : ℝ → κ)
    {arr₁ arr₂ : List E} {e : E} (hnot : e ∉ arr₂) :
    (onlineRun G w cls (arr₁ ++ arr₂)).colorOf e = (onlineRun G w cls arr₁).colorOf e := by
  classical
  induction arr₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [← List.append_assoc, onlineRun_append_singleton]
    have hea : e ≠ a := fun h ↦ hnot (by simp [h])
    have hnotl : e ∉ l := fun h ↦ hnot (by simp [h])
    set st := onlineRun G w cls (arr₁ ++ l)
    have hstep : (onlineStep G w cls st a).colorOf e = st.colorOf e := by
      cases hopen : st.openColor (G.ends a) (cls (w a)) with
      | none =>
        rw [onlineStep_of_openColor_none G w cls st a hopen]
        simp [hea]
      | some c =>
        by_cases hfit : ∀ v ∈ G.ends a, st.load v c + w a ≤ 1
        · rw [onlineStep_of_openColor_some_fit G w cls st a hopen hfit]
          simp [hea]
        · rw [onlineStep_of_openColor_some_nofit G w cls st a hopen hfit]
          simp [hea]
    rw [hstep, ih hnotl]

/-- Extract `onlineColoring` value when `colorOf e = some c`. -/
theorem onlineColoring_of_colorOf_eq_some {V : Type u} {E : Type v} {κ : Type*}
    {G : Combinatorics.Multigraph V E} {w : E → ℝ} {cls : ℝ → κ}
    {arr : List E} {e : E} {c : ℕ} (h : (onlineRun G w cls arr).colorOf e = some c) :
    onlineColoring G w cls arr e = c := by
  simp [onlineColoring, h]

/-! ### Pair-class weight streams and core algorithm invariant -/

/-- Weights of edges in `arr` having endpoint pair `p` and item class `i`. -/
noncomputable def pairClassWeights {V : Type u} {E : Type v} {κ : Type*}
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (cls : ℝ → κ)
    (arr : List E) (p : Sym2 V) (i : κ) : List ℝ := by
  classical
  exact (arr.filter fun e ↦ G.ends e = p ∧ cls (w e) = i).map w

private theorem pairClassWeights_nil {V : Type u} {E : Type v} {κ : Type*}
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (cls : ℝ → κ)
    (p : Sym2 V) (i : κ) :
    pairClassWeights G w cls [] p i = [] := by
  classical
  simp [pairClassWeights]

private theorem pairClassWeights_append_singleton {V : Type u} {E : Type v} {κ : Type*}
    [DecidableEq V] [DecidableEq κ]
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (cls : ℝ → κ)
    (arr : List E) (e : E) (p : Sym2 V) (i : κ) :
    pairClassWeights G w cls (arr ++ [e]) p i =
      if G.ends e = p ∧ cls (w e) = i then pairClassWeights G w cls arr p i ++ [w e]
      else pairClassWeights G w cls arr p i := by
  classical
  simp only [pairClassWeights, List.filter_append, List.filter_cons, List.filter_nil,
    decide_eq_true_eq]
  split_ifs <;> simp

/-- Core inductive invariant of `onlineRun` on a duplicate-free arrival list `arr`. -/
private structure OnlineInv {V : Type u} {E : Type v} {κ : Type*} [Fintype V] [Fintype κ]
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (cls : ℝ → κ)
    (arr : List E) (st : OnlineState V E κ) : Prop where
  closed_sub : ∀ v, st.closedColors v ⊆ st.usedColors v
  colorOf_iff : ∀ e, (st.colorOf e).isSome ↔ e ∈ arr
  colorOf_mem_used : ∀ e c, st.colorOf e = some c → ∀ v, G.Inc e v → c ∈ st.usedColors v
  load_eq : ∀ v c,
    st.load v c =
      by classical exact ((arr.filter fun e ↦ G.Inc e v ∧ st.colorOf e = some c).map w).sum
  load_le : ∀ v c, st.load v c ≤ 1
  load_zero : ∀ v c, c ∉ st.usedColors v → st.load v c = 0
  open_isSome : ∀ p i, (st.openColor p i).isSome ↔ pairClassWeights G w cls arr p i ≠ []
  open_spec : ∀ p i c, st.openColor p i = some c → ∀ v ∈ p,
    c ∈ st.usedColors v ∧ c ∉ st.closedColors v ∧
      some (st.load v c) = nextFitHeadSum (pairClassWeights G w cls arr p i)
  open_unique : ∀ p₁ p₂ i₁ i₂ c, st.openColor p₁ i₁ = some c → st.openColor p₂ i₂ = some c →
    (∃ v, v ∈ p₁ ∧ v ∈ p₂) → p₁ = p₂ ∧ i₁ = i₂
  closed_card : ∀ v,
    (st.closedColors v).card =
      by classical
         exact ∑ u ∈ Finset.univ.filter (fun u ↦ G.Adj v u),
           ∑ i : κ, nextFitClosedCount (pairClassWeights G w cls arr s(v, u) i)
  open_card : ∀ v,
    (st.usedColors v \ st.closedColors v).card =
      by classical
         exact ∑ u ∈ Finset.univ.filter (fun u ↦ G.Adj v u),
           ∑ i : κ, nextFitOpenCount (pairClassWeights G w cls arr s(v, u) i)

private theorem onlineInv_empty {V : Type u} {E : Type v} {κ : Type*} [Fintype V] [Fintype κ]
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (cls : ℝ → κ) :
    OnlineInv G w cls [] (OnlineState.empty V E κ) := by
  classical
  refine
    { closed_sub := fun _ ↦ Finset.empty_subset _
      colorOf_iff := fun _ ↦ by simp
      colorOf_mem_used := fun _ _ h ↦ by simp at h
      load_eq := fun _ _ ↦ by simp
      load_le := fun _ _ ↦ by simp
      load_zero := fun _ _ _ ↦ by simp
      open_isSome := fun p i ↦ by simp [pairClassWeights_nil]
      open_spec := fun _ _ _ h ↦ by simp at h
      open_unique := fun _ _ _ _ _ h ↦ by simp at h
      closed_card := fun _ ↦ by simp [pairClassWeights_nil]
      open_card := fun _ ↦ by simp [pairClassWeights_nil] }

private theorem filter_colorOf_update_eq {V : Type u} {E : Type v} {κ : Type*}
    [DecidableEq E]
    (G : Combinatorics.Multigraph V E) (arr : List E) (st : OnlineState V E κ)
    {e : E} (he : e ∉ arr) (c₀ : ℕ) (v : V) (c : ℕ) :
    (by classical exact arr.filter (fun e' ↦
        G.Inc e' v ∧ (if e' = e then some c₀ else st.colorOf e') = some c)) =
    (by classical exact arr.filter (fun e' ↦ G.Inc e' v ∧ st.colorOf e' = some c)) := by
  classical
  apply List.filter_congr
  intro e' he'
  have hne : e' ≠ e := fun h ↦ he (h ▸ he')
  simp [hne]

private theorem sum_pairClassWeights_append_singleton_add_one {V : Type u} {E : Type v}
    {κ : Type*} [Fintype V] [Fintype κ]
    {G : Combinatorics.Multigraph V E} [DecidableRel G.Adj]
    (w : E → ℝ) (cls : ℝ → κ) (arr : List E) (e : E) (v u₀ : V)
    (hadj₀ : G.Adj v u₀) (hsu₀ : s(v, u₀) = G.ends e)
    (f : List ℝ → ℕ)
    (hstep : f (pairClassWeights G w cls arr s(v, u₀) (cls (w e)) ++ [w e]) =
      f (pairClassWeights G w cls arr s(v, u₀) (cls (w e))) + 1) :
    (∑ u ∈ Finset.univ.filter (fun u ↦ G.Adj v u),
      ∑ i : κ, f (pairClassWeights G w cls (arr ++ [e]) s(v, u) i)) =
    (∑ u ∈ Finset.univ.filter (fun u ↦ G.Adj v u),
      ∑ i : κ, f (pairClassWeights G w cls arr s(v, u) i)) + 1 := by
  classical
  have hu₀_mem : u₀ ∈ Finset.univ.filter (fun u ↦ G.Adj v u) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj₀⟩
  rw [← Finset.add_sum_erase _ _ hu₀_mem, ← Finset.add_sum_erase _ _ hu₀_mem]
  have hrest :
      ∑ u ∈ (Finset.univ.filter (fun u ↦ G.Adj v u)).erase u₀,
        ∑ i : κ, f (pairClassWeights G w cls (arr ++ [e]) s(v, u) i) =
      ∑ u ∈ (Finset.univ.filter (fun u ↦ G.Adj v u)).erase u₀,
        ∑ i : κ, f (pairClassWeights G w cls arr s(v, u) i) := by
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : u ≠ u₀ := (Finset.mem_erase.1 hu).1
    rw [pairClassWeights_append_singleton]
    have hne_p : G.ends e ≠ s(v, u) := fun heq ↦ by
      rcases Sym2.eq_iff.1 (hsu₀.trans heq) with ⟨_, hu'⟩ | ⟨_, hu₀v⟩
      · exact hne hu'.symm
      · exact hadj₀.ne hu₀v.symm
    simp [hne_p]
  rw [hrest]
  have hi₀ :
      (∑ i : κ, f (pairClassWeights G w cls (arr ++ [e]) s(v, u₀) i)) =
      (∑ i : κ, f (pairClassWeights G w cls arr s(v, u₀) i)) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (cls (w e))),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (cls (w e)))]
    have hrest_i :
        ∑ i ∈ Finset.univ.erase (cls (w e)),
          f (pairClassWeights G w cls (arr ++ [e]) s(v, u₀) i) =
        ∑ i ∈ Finset.univ.erase (cls (w e)),
          f (pairClassWeights G w cls arr s(v, u₀) i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne_i : cls (w e) ≠ i := (Finset.mem_erase.1 hi).1.symm
      rw [pairClassWeights_append_singleton]
      simp [hne_i]
    rw [hrest_i, pairClassWeights_append_singleton]
    have hpeq : G.ends e = s(v, u₀) := hsu₀.symm
    simp only [hpeq, and_self, ↓reduceIte, hstep]
    omega
  rw [hi₀]
  omega

private theorem onlineInv_step {V : Type u} {E : Type v} {κ : Type*} [Fintype V] [Fintype κ]
    {G : Combinatorics.Multigraph V E} (hloop : G.IsLoopless)
    {w : E → ℝ} (hw : IsUnitEdgeWeight w) (cls : ℝ → κ)
    {arr : List E} {st : OnlineState V E κ} (hinv : OnlineInv G w cls arr st)
    {e : E} (he : e ∉ arr) :
    OnlineInv G w cls (arr ++ [e]) (onlineStep G w cls st e) := by
  classical
  rcases G.exists_isLink e with ⟨a, b, hab⟩
  have hab_ne : a ≠ b := hloop.ne_of_isLink hab
  have hp_eq : G.ends e = s(a, b) := hab.ends_eq
  have hadj_ab : G.Adj a b := G.adj_iff.2 ⟨hab_ne, e, hp_eq⟩
  have hadj_ba : G.Adj b a := hadj_ab.symm
  have hwe : IsUnitWeight (w e) := hw.apply e
  have hother : ∀ v ∈ G.ends e, ∃ u : V, G.Adj v u ∧ s(v, u) = G.ends e := by
    intro v hv
    rw [hp_eq, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨b, hadj_ab, hp_eq.symm⟩
    · exact ⟨a, hadj_ba, by rw [Sym2.eq_swap]; exact hp_eq.symm⟩
  cases hopen : st.openColor (G.ends e) (cls (w e)) with
  | none =>
    set c' := leastNotIn (unionUsed st (G.ends e))
    have hc'_not : ∀ v ∈ G.ends e, c' ∉ st.usedColors v := fun v hv hmem ↦
      leastNotIn_notMem (unionUsed st (G.ends e)) ((mem_unionUsed_iff st).2 ⟨v, hv, hmem⟩)
    have hpcw_nil : pairClassWeights G w cls arr (G.ends e) (cls (w e)) = [] := by
      by_contra hne
      have := (hinv.open_isSome (G.ends e) (cls (w e))).2 hne
      simp [hopen] at this
    rw [onlineStep_of_openColor_none G w cls st e hopen]
    refine
      { closed_sub := fun v ↦ by
          dsimp only
          split_ifs
          · exact (hinv.closed_sub v).trans (Finset.subset_insert _ _)
          · exact hinv.closed_sub v
        colorOf_iff := fun e' ↦ by
          dsimp only
          by_cases h : e' = e
          · subst h; simp
          · simp [h, hinv.colorOf_iff e']
        colorOf_mem_used := fun e' c hc v hv ↦ by
          dsimp only at hc ⊢
          by_cases h : e' = e
          · subst e'
            simp only [↓reduceIte, Option.some.injEq] at hc
            subst hc
            have hvp : v ∈ G.ends e := G.inc_iff.1 hv
            simp [hvp]
          · simp only [h, ↓reduceIte] at hc
            have hmem := hinv.colorOf_mem_used e' c hc v hv
            split_ifs
            · exact Finset.mem_insert_of_mem hmem
            · exact hmem
        load_eq := fun v c ↦ by
          dsimp only
          rw [List.filter_append, List.map_append, List.sum_append]
          have hpref' : ((arr.filter fun e' ↦
              G.Inc e' v ∧ (if e' = e then some c' else st.colorOf e') = some c).map w).sum =
              st.load v c := by
            rw [hinv.load_eq v c]
            congr 2
            exact filter_colorOf_update_eq G arr st he c' v c
          rw [hpref']
          simp only [List.filter_cons, List.filter_nil, Combinatorics.Multigraph.inc_iff,
            decide_eq_true_eq]
          by_cases hvc : v ∈ G.ends e ∧ c = c'
          · rcases hvc with ⟨hvp, rfl⟩
            have hzero := hinv.load_zero v c' (hc'_not v hvp)
            simp [c', hvp, hzero]
          · have hnot : ¬(v ∈ G.ends e ∧ c' = c) := fun ⟨hvp, heq⟩ ↦ hvc ⟨hvp, heq.symm⟩
            simp [c', hvc, hnot]
        load_le := fun v c ↦ by
          dsimp only
          split_ifs
          · exact hwe.le_one
          · exact hinv.load_le v c
        load_zero := fun v c hnot ↦ by
          dsimp only at hnot ⊢
          by_cases hvp : v ∈ G.ends e
          · simp only [hvp, ↓reduceIte, Finset.mem_insert, not_or] at hnot
            simp only [hvp, true_and, hnot.1, ↓reduceIte]
            exact hinv.load_zero v c hnot.2
          · simp only [hvp, ↓reduceIte] at hnot
            simp only [hvp, false_and, ↓reduceIte]
            exact hinv.load_zero v c hnot
        open_isSome := fun p' i' ↦ by
          dsimp only
          rw [pairClassWeights_append_singleton]
          by_cases hpi : p' = G.ends e ∧ i' = cls (w e)
          · rcases hpi with ⟨rfl, rfl⟩
            simp
          · have hpi' : ¬(G.ends e = p' ∧ cls (w e) = i') := fun h ↦
              hpi ⟨h.1.symm, h.2.symm⟩
            simp [hpi, hpi', hinv.open_isSome p' i']
        open_spec := fun p' i' c hc v hv ↦ by
          dsimp only at hc ⊢
          rw [pairClassWeights_append_singleton]
          by_cases hpi : p' = G.ends e ∧ i' = cls (w e)
          · rcases hpi with ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte, Option.some.injEq] at hc
            subst hc
            refine ⟨by simp [hv], fun hcl ↦ hc'_not v hv (hinv.closed_sub v hcl), ?_⟩
            simp [hv, hpcw_nil]
          · have hpi' : ¬(G.ends e = p' ∧ cls (w e) = i') := fun h ↦
              hpi ⟨h.1.symm, h.2.symm⟩
            simp only [hpi, ↓reduceIte] at hc
            simp only [hpi', ↓reduceIte]
            rcases hinv.open_spec p' i' c hc v hv with ⟨hused, hnotcl, hload⟩
            have hcc' : v ∈ G.ends e → c ≠ c' := fun hvp heq ↦ hc'_not v hvp (heq ▸ hused)
            refine ⟨?_, hnotcl, ?_⟩
            · split_ifs
              · exact Finset.mem_insert_of_mem hused
              · exact hused
            · split_ifs with hvc
              · exfalso; exact hcc' hvc.1 hvc.2
              · exact hload
        open_unique := fun p₁ p₂ i₁ i₂ c h₁ h₂ ⟨v, hv₁, hv₂⟩ ↦ by
          dsimp only at h₁ h₂
          by_cases hp₁ : p₁ = G.ends e ∧ i₁ = cls (w e) <;>
            by_cases hp₂ : p₂ = G.ends e ∧ i₂ = cls (w e)
          · exact ⟨hp₁.1.trans hp₂.1.symm, hp₁.2.trans hp₂.2.symm⟩
          · simp only [hp₁] at h₁
            simp only [hp₂, ↓reduceIte] at h₂
            have hceq : c' = c := Option.some.inj h₁
            subst hceq
            have hused := (hinv.open_spec p₂ i₂ c' h₂ v hv₂).1
            exact (hc'_not v (hp₁.1 ▸ hv₁) hused).elim
          · simp only [hp₁, ↓reduceIte] at h₁
            simp only [hp₂] at h₂
            have hceq : c' = c := Option.some.inj h₂
            subst hceq
            have hused := (hinv.open_spec p₁ i₁ c' h₁ v hv₁).1
            exact (hc'_not v (hp₂.1 ▸ hv₂) hused).elim
          · simp only [hp₁, ↓reduceIte] at h₁
            simp only [hp₂, ↓reduceIte] at h₂
            exact hinv.open_unique p₁ p₂ i₁ i₂ c h₁ h₂ ⟨v, hv₁, hv₂⟩
        closed_card := fun v ↦ by
          dsimp only
          rw [hinv.closed_card v]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pairClassWeights_append_singleton]
          split_ifs with hpi
          · rcases hpi with ⟨hpu, rfl⟩
            have hnil' : pairClassWeights G w cls arr s(v, u) (cls (w e)) = [] := by
              simpa [hpu] using hpcw_nil
            rw [hnil']
            simp
          · rfl
        open_card := fun v ↦ by
          dsimp only
          by_cases hvp : v ∈ G.ends e
          · rcases hother v hvp with ⟨u₀, hadj₀, hsu₀⟩
            have hnotcl : c' ∉ st.closedColors v := fun hcl ↦
              hc'_not v hvp (hinv.closed_sub v hcl)
            have hnotdiff : c' ∉ st.usedColors v \ st.closedColors v := fun h ↦
              hc'_not v hvp (Finset.mem_sdiff.1 h).1
            have hsdiff : insert c' (st.usedColors v) \ st.closedColors v =
                insert c' (st.usedColors v \ st.closedColors v) := by
              ext z
              simp only [Finset.mem_sdiff, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hz, hnc⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hz, hnc⟩
              · rintro (rfl | ⟨hz, hnc⟩)
                · exact ⟨Or.inl rfl, hnotcl⟩
                · exact ⟨Or.inr hz, hnc⟩
            simp only [hvp, ↓reduceIte]
            rw [hsdiff, Finset.card_insert_of_notMem hnotdiff, hinv.open_card v]
            have hstep :
                nextFitOpenCount (pairClassWeights G w cls arr s(v, u₀) (cls (w e)) ++ [w e]) =
                  nextFitOpenCount (pairClassWeights G w cls arr s(v, u₀) (cls (w e))) + 1 := by
              have hnil' : pairClassWeights G w cls arr s(v, u₀) (cls (w e)) = [] := by
                simpa [hsu₀] using hpcw_nil
              rw [hnil', nextFitOpenCount_append_singleton, nextFitOpenCount_nil]
            exact (sum_pairClassWeights_append_singleton_add_one w cls arr e v u₀ hadj₀ hsu₀
              nextFitOpenCount hstep).symm
          · simp only [hvp, ↓reduceIte, hinv.open_card v]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [pairClassWeights_append_singleton]
            have hne_p : G.ends e ≠ s(v, u) := fun heq ↦
              hvp (by rw [heq]; exact Sym2.mem_mk_left v u)
            simp [hne_p] }
  | some c =>
    have hpcw_ne : pairClassWeights G w cls arr (G.ends e) (cls (w e)) ≠ [] :=
      (hinv.open_isSome _ _).1 (by simp [hopen])
    have hc_spec := hinv.open_spec (G.ends e) (cls (w e)) c hopen
    have ha_mem : a ∈ G.ends e := hab.left_mem
    have hload_same : ∀ v₁ ∈ G.ends e, ∀ v₂ ∈ G.ends e, st.load v₁ c = st.load v₂ c := by
      intro v₁ hv₁ v₂ hv₂
      exact Option.some.inj ((hc_spec v₁ hv₁).2.2.trans (hc_spec v₂ hv₂).2.2.symm)
    set s : ℝ := st.load a c
    have hs_head : nextFitHeadSum (pairClassWeights G w cls arr (G.ends e) (cls (w e))) = some s :=
      (hc_spec a ha_mem).2.2.symm
    have hs_load : ∀ v ∈ G.ends e, st.load v c = s := fun v hv ↦ hload_same v hv a ha_mem
    by_cases hfit : ∀ v ∈ G.ends e, st.load v c + w e ≤ 1
    · have hs_fit : s + w e ≤ 1 := by simpa [hs_load a ha_mem] using hfit a ha_mem
      rw [onlineStep_of_openColor_some_fit G w cls st e hopen hfit]
      refine
        { closed_sub := hinv.closed_sub
          colorOf_iff := fun e' ↦ by
            dsimp only
            by_cases h : e' = e
            · subst h; simp
            · simp [h, hinv.colorOf_iff e']
          colorOf_mem_used := fun e' c₁ hc₁ v hv ↦ by
            dsimp only at hc₁ ⊢
            by_cases h : e' = e
            · subst h
              simp only [↓reduceIte, Option.some.injEq] at hc₁
              subst hc₁
              exact (hc_spec v (G.inc_iff.1 hv)).1
            · simp only [h, ↓reduceIte] at hc₁
              exact hinv.colorOf_mem_used e' c₁ hc₁ v hv
          load_eq := fun v c₁ ↦ by
            dsimp only
            rw [List.filter_append, List.map_append, List.sum_append]
            have hpref' : ((arr.filter fun e' ↦
                G.Inc e' v ∧ (if e' = e then some c else st.colorOf e') = some c₁).map w).sum =
                st.load v c₁ := by
              rw [hinv.load_eq v c₁]
              congr 2
              exact filter_colorOf_update_eq G arr st he c v c₁
            rw [hpref']
            simp only [List.filter_cons, List.filter_nil, Combinatorics.Multigraph.inc_iff]
            by_cases hvc : v ∈ G.ends e ∧ c₁ = c
            · rcases hvc with ⟨hvp, rfl⟩
              simp [hvp]
            · simp only [hvc, ↓reduceIte, decide_eq_true_eq]
              have hnot : ¬(v ∈ G.ends e ∧ c = c₁) := by
                rintro ⟨hvp, rfl⟩
                exact hvc ⟨hvp, rfl⟩
              simp [hnot]
          load_le := fun v c₁ ↦ by
            dsimp only
            split_ifs with hvc
            · exact hvc.2 ▸ hfit v hvc.1
            · exact hinv.load_le v c₁
          load_zero := fun v c₁ hnot ↦ by
            dsimp only
            split_ifs with hvc
            · exfalso
              exact hnot (hvc.2 ▸ (hc_spec v hvc.1).1)
            · exact hinv.load_zero v c₁ hnot
          open_isSome := fun p' i' ↦ by
            dsimp only
            rw [pairClassWeights_append_singleton]
            by_cases hpi : G.ends e = p' ∧ cls (w e) = i'
            · rcases hpi with ⟨rfl, rfl⟩
              simp [hopen]
            · simp [hpi, hinv.open_isSome p' i']
          open_spec := fun p' i' c₁ hc₁ v hv ↦ by
            dsimp only
            rcases hinv.open_spec p' i' c₁ hc₁ v hv with ⟨hused, hnotcl, hload⟩
            refine ⟨hused, hnotcl, ?_⟩
            rw [pairClassWeights_append_singleton]
            by_cases hpi : G.ends e = p' ∧ cls (w e) = i'
            · rcases hpi with ⟨rfl, rfl⟩
              have hceq : c₁ = c := Option.some.inj (hc₁.symm.trans hopen)
              subst hceq
              simp only [and_self, ↓reduceIte, hv, nextFitHeadSum_append_singleton, hs_head,
                hs_fit, hs_load v hv]
            · simp only [hpi, ↓reduceIte]
              split_ifs with hvc
              · exfalso
                rcases hvc with ⟨hvp, rfl⟩
                exact hpi (hinv.open_unique (G.ends e) p' (cls (w e)) i' c₁ hopen hc₁ ⟨v, hvp, hv⟩)
              · exact hload
          open_unique := hinv.open_unique
          closed_card := fun v ↦ by
            dsimp only
            rw [hinv.closed_card v]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [pairClassWeights_append_singleton]
            split_ifs with hpi
            · rcases hpi with ⟨hpeq, hieq⟩
              rw [nextFitClosedCount_append_singleton]
              have hs' : nextFitHeadSum (pairClassWeights G w cls arr s(v, u) i) = some s := by
                simpa [hpeq, hieq] using hs_head
              rw [hs']
              simp [hs_fit]
            · rfl
          open_card := fun v ↦ by
            dsimp only
            rw [hinv.open_card v]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [pairClassWeights_append_singleton]
            split_ifs with hpi
            · rcases hpi with ⟨hpeq, hieq⟩
              rw [nextFitOpenCount_append_singleton]
              have hne' : pairClassWeights G w cls arr s(v, u) i ≠ [] := by
                simpa [hpeq, hieq] using hpcw_ne
              exact nextFitOpenCount_of_ne_nil hne'
            · rfl }
    · have hs_nofit : ¬ (s + w e ≤ 1) := by
        intro hle
        apply hfit
        intro v hv
        rwa [hs_load v hv]
      set c' := leastNotIn (unionUsed st (G.ends e))
      have hc'_not : ∀ v ∈ G.ends e, c' ∉ st.usedColors v := fun v hv hmem ↦
        leastNotIn_notMem (unionUsed st (G.ends e)) ((mem_unionUsed_iff st).2 ⟨v, hv, hmem⟩)
      have hc'_ne_c : c' ≠ c := fun heq ↦ hc'_not a ha_mem (heq ▸ (hc_spec a ha_mem).1)
      rw [onlineStep_of_openColor_some_nofit G w cls st e hopen hfit]
      refine
        { closed_sub := fun v ↦ by
            dsimp only
            split_ifs with hvp
            · intro z hz
              rcases Finset.mem_insert.1 hz with rfl | hcl
              · exact Finset.mem_insert_of_mem (hc_spec v hvp).1
              · exact Finset.mem_insert_of_mem (hinv.closed_sub v hcl)
            · exact hinv.closed_sub v
          colorOf_iff := fun e' ↦ by
            dsimp only
            by_cases h : e' = e
            · subst h; simp
            · simp [h, hinv.colorOf_iff e']
          colorOf_mem_used := fun e' c₁ hc₁ v hv ↦ by
            dsimp only at hc₁ ⊢
            by_cases h : e' = e
            · subst e'
              simp only [↓reduceIte, Option.some.injEq] at hc₁
              subst hc₁
              have hvp : v ∈ G.ends e := G.inc_iff.1 hv
              simp [hvp]
            · simp only [h, ↓reduceIte] at hc₁
              have hmem := hinv.colorOf_mem_used e' c₁ hc₁ v hv
              split_ifs
              · exact Finset.mem_insert_of_mem hmem
              · exact hmem
          load_eq := fun v c₁ ↦ by
            dsimp only
            rw [List.filter_append, List.map_append, List.sum_append]
            have hpref' : ((arr.filter fun e' ↦
                G.Inc e' v ∧ (if e' = e then some c' else st.colorOf e') = some c₁).map w).sum =
                st.load v c₁ := by
              rw [hinv.load_eq v c₁]
              congr 2
              exact filter_colorOf_update_eq G arr st he c' v c₁
            rw [hpref']
            simp only [List.filter_cons, List.filter_nil, Combinatorics.Multigraph.inc_iff,
              decide_eq_true_eq]
            by_cases hvc : v ∈ G.ends e ∧ c₁ = c'
            · rcases hvc with ⟨hvp, rfl⟩
              have hzero := hinv.load_zero v c' (hc'_not v hvp)
              simp [c', hvp, hzero]
            · have hnot : ¬(v ∈ G.ends e ∧ c' = c₁) := fun ⟨hvp, heq⟩ ↦ hvc ⟨hvp, heq.symm⟩
              simp [c', hvc, hnot]
          load_le := fun v c₁ ↦ by
            dsimp only
            split_ifs
            · exact hwe.le_one
            · exact hinv.load_le v c₁
          load_zero := fun v c₁ hnot ↦ by
            dsimp only at hnot ⊢
            by_cases hvp : v ∈ G.ends e
            · simp only [hvp, ↓reduceIte, Finset.mem_insert, not_or] at hnot
              simp only [hvp, true_and, hnot.1, ↓reduceIte]
              exact hinv.load_zero v c₁ hnot.2
            · simp only [hvp, ↓reduceIte] at hnot
              simp only [hvp, false_and, ↓reduceIte]
              exact hinv.load_zero v c₁ hnot
          open_isSome := fun p' i' ↦ by
            dsimp only
            rw [pairClassWeights_append_singleton]
            by_cases hpi : p' = G.ends e ∧ i' = cls (w e)
            · rcases hpi with ⟨rfl, rfl⟩
              simp
            · have hpi' : ¬(G.ends e = p' ∧ cls (w e) = i') := fun h ↦
                hpi ⟨h.1.symm, h.2.symm⟩
              simp [hpi, hpi', hinv.open_isSome p' i']
          open_spec := fun p' i' c₁ hc₁ v hv ↦ by
            dsimp only at hc₁ ⊢
            rw [pairClassWeights_append_singleton]
            by_cases hpi : p' = G.ends e ∧ i' = cls (w e)
            · rcases hpi with ⟨rfl, rfl⟩
              simp only [and_self, ↓reduceIte, Option.some.injEq] at hc₁
              subst hc₁
              refine ⟨by simp [hv], ?_, ?_⟩
              · simp only [hv, ↓reduceIte, Finset.mem_insert, not_or]
                exact ⟨hc'_ne_c, fun hcl ↦ hc'_not v hv (hinv.closed_sub v hcl)⟩
              · simp only [hv, and_self, ↓reduceIte, nextFitHeadSum_append_singleton, hs_head,
                  hs_nofit]
            · have hpi' : ¬(G.ends e = p' ∧ cls (w e) = i') := fun h ↦
                hpi ⟨h.1.symm, h.2.symm⟩
              simp only [hpi, ↓reduceIte] at hc₁
              simp only [hpi', ↓reduceIte]
              rcases hinv.open_spec p' i' c₁ hc₁ v hv with ⟨hused, hnotcl, hload⟩
              have hc₁_ne_c : v ∈ G.ends e → c₁ ≠ c := fun hvp heq ↦ by
                have huniq := hinv.open_unique p' (G.ends e) i' (cls (w e)) c (heq ▸ hc₁) hopen
                  ⟨v, hv, hvp⟩
                exact hpi huniq
              have hc₁_ne_c' : v ∈ G.ends e → c₁ ≠ c' := fun hvp heq ↦ hc'_not v hvp (heq ▸ hused)
              refine ⟨?_, ?_, ?_⟩
              · split_ifs
                · exact Finset.mem_insert_of_mem hused
                · exact hused
              · split_ifs with hvp
                · simp only [Finset.mem_insert, not_or]
                  exact ⟨hc₁_ne_c hvp, hnotcl⟩
                · exact hnotcl
              · split_ifs with hvc
                · exfalso; exact hc₁_ne_c' hvc.1 hvc.2
                · exact hload
          open_unique := fun p₁ p₂ i₁ i₂ c₁ h₁ h₂ ⟨v, hv₁, hv₂⟩ ↦ by
            dsimp only at h₁ h₂
            by_cases hp₁ : p₁ = G.ends e ∧ i₁ = cls (w e) <;>
              by_cases hp₂ : p₂ = G.ends e ∧ i₂ = cls (w e)
            · exact ⟨hp₁.1.trans hp₂.1.symm, hp₁.2.trans hp₂.2.symm⟩
            · simp only [hp₁] at h₁
              simp only [hp₂, ↓reduceIte] at h₂
              have hceq : c' = c₁ := Option.some.inj h₁
              subst hceq
              have hused := (hinv.open_spec p₂ i₂ c' h₂ v hv₂).1
              exact (hc'_not v (hp₁.1 ▸ hv₁) hused).elim
            · simp only [hp₁, ↓reduceIte] at h₁
              simp only [hp₂] at h₂
              have hceq : c' = c₁ := Option.some.inj h₂
              subst hceq
              have hused := (hinv.open_spec p₁ i₁ c' h₁ v hv₁).1
              exact (hc'_not v (hp₂.1 ▸ hv₂) hused).elim
            · simp only [hp₁, ↓reduceIte] at h₁
              simp only [hp₂, ↓reduceIte] at h₂
              exact hinv.open_unique p₁ p₂ i₁ i₂ c₁ h₁ h₂ ⟨v, hv₁, hv₂⟩
          closed_card := fun v ↦ by
            dsimp only
            by_cases hvp : v ∈ G.ends e
            · rcases hother v hvp with ⟨u₀, hadj₀, hsu₀⟩
              have hnotcl : c ∉ st.closedColors v := (hc_spec v hvp).2.1
              simp only [hvp, ↓reduceIte, Finset.card_insert_of_notMem hnotcl, hinv.closed_card v]
              have hstep :
                  nextFitClosedCount (pairClassWeights G w cls arr s(v, u₀) (cls (w e)) ++ [w e]) =
                    nextFitClosedCount (pairClassWeights G w cls arr s(v, u₀) (cls (w e))) + 1 := by
                rw [nextFitClosedCount_append_singleton]
                have hs' : nextFitHeadSum (pairClassWeights G w cls arr s(v, u₀) (cls (w e))) =
                    some s := by
                  simpa [hsu₀] using hs_head
                rw [hs']
                simp only [hs_nofit, ↓reduceIte]
              exact (sum_pairClassWeights_append_singleton_add_one w cls arr e v u₀ hadj₀ hsu₀
                nextFitClosedCount hstep).symm
            · simp only [hvp, ↓reduceIte, hinv.closed_card v]
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              rw [pairClassWeights_append_singleton]
              have hne_p : G.ends e ≠ s(v, u) := fun heq ↦
                hvp (by rw [heq]; exact Sym2.mem_mk_left v u)
              simp [hne_p]
          open_card := fun v ↦ by
            dsimp only
            by_cases hvp : v ∈ G.ends e
            · simp only [hvp, ↓reduceIte]
              have hc_mem_diff : c ∈ st.usedColors v \ st.closedColors v :=
                Finset.mem_sdiff.2 ⟨(hc_spec v hvp).1, (hc_spec v hvp).2.1⟩
              have hc'_not_diff : c' ∉ st.usedColors v \ st.closedColors v := fun h ↦
                hc'_not v hvp (Finset.mem_sdiff.1 h).1
              have hsdiff : insert c' (st.usedColors v) \ insert c (st.closedColors v) =
                  insert c' ((st.usedColors v \ st.closedColors v).erase c) := by
                ext z
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro ⟨rfl | hz, hnc⟩
                  · exact Or.inl rfl
                  · push Not at hnc
                    exact Or.inr ⟨hnc.1, hz, hnc.2⟩
                · rintro (rfl | ⟨hne, hz, hnc⟩)
                  · refine ⟨Or.inl rfl, ?_⟩
                    push Not
                    exact ⟨hc'_ne_c, fun hcl ↦ hc'_not v hvp (hinv.closed_sub v hcl)⟩
                  · refine ⟨Or.inr hz, ?_⟩
                    push Not
                    exact ⟨hne, hnc⟩
              have hc'_not_erase : c' ∉ (st.usedColors v \ st.closedColors v).erase c := fun h ↦
                hc'_not_diff (Finset.mem_erase.1 h).2
              rw [hsdiff, Finset.card_insert_of_notMem hc'_not_erase,
                Finset.card_erase_of_mem hc_mem_diff,
                Nat.sub_add_cancel (Finset.card_pos.2 ⟨c, hc_mem_diff⟩), hinv.open_card v]
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              rw [pairClassWeights_append_singleton]
              split_ifs with hpi
              · rcases hpi with ⟨hpeq, hieq⟩
                rw [nextFitOpenCount_append_singleton]
                have hne' : pairClassWeights G w cls arr s(v, u) i ≠ [] := by
                  simpa [hpeq, hieq] using hpcw_ne
                exact nextFitOpenCount_of_ne_nil hne'
              · rfl
            · simp only [hvp, ↓reduceIte, hinv.open_card v]
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              rw [pairClassWeights_append_singleton]
              have hne_p : G.ends e ≠ s(v, u) := fun heq ↦
                hvp (by rw [heq]; exact Sym2.mem_mk_left v u)
              simp [hne_p] }

private theorem onlineInv_run {V : Type u} {E : Type v} {κ : Type*} [Fintype V] [Fintype κ]
    {G : Combinatorics.Multigraph V E} (hloop : G.IsLoopless)
    {w : E → ℝ} (hw : IsUnitEdgeWeight w) (cls : ℝ → κ)
    {arr : List E} (hnd : arr.Nodup) :
    OnlineInv G w cls arr (onlineRun G w cls arr) := by
  induction arr using List.reverseRecOn with
  | nil => exact onlineInv_empty G w cls
  | append_singleton l e ih =>
    rw [onlineRun_append_singleton]
    have hnd_l : l.Nodup := (List.nodup_append.1 hnd).1
    have he_not : e ∉ l := fun h ↦ (List.nodup_append.1 hnd).2.2 e h e List.mem_cons_self rfl
    exact onlineInv_step hloop hw cls (ih hnd_l) he_not

/-! ### Helper linking a vertex's incident arrival stream to a typed packing -/

private noncomputable def incidentTypedStream {V : Type u} {E : Type v}
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (v : V) (arr : List E) : List (V × ℝ) := by
  classical
  exact (arr.filter fun e ↦ v ∈ G.ends e).map fun e ↦
    let u : V := if h : ∃ u, G.ends e = s(v, u) then h.choose else v
    (u, w e)

private theorem incidentTypedStream_filter_eq {V : Type u} {E : Type v} [DecidableEq V]
    {G : Combinatorics.Multigraph V E} (w : E → ℝ) (v u : V)
    (arr : List E) (hvu : v ≠ u) :
    ((incidentTypedStream G w v arr).filter fun p ↦ p.1 = u).map Prod.snd =
      (arr.filter fun e ↦ G.ends e = s(v, u)).map w := by
  classical
  induction arr with
  | nil => simp [incidentTypedStream]
  | cons e tl ih =>
    simp only [incidentTypedStream, List.filter_cons, decide_eq_true_eq] at ih ⊢
    by_cases hinc : v ∈ G.ends e
    · have hex : ∃ u', G.ends e = s(v, u') := by
        rcases (G.inc_iff_exists_isLink).1 (G.inc_iff.2 hinc) with ⟨u', hu'⟩
        exact ⟨u', hu'.ends_eq⟩
      have hch : G.ends e = s(v, hex.choose) := hex.choose_spec
      have heq_iff : hex.choose = u ↔ G.ends e = s(v, u) := by
        constructor
        · rintro rfl; exact hch
        · intro heu
          have hs : s(v, hex.choose) = s(v, u) := hch.symm.trans heu
          rcases Sym2.eq_iff.1 hs with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact (hvu h1).elim
      have hval : (if h : ∃ u, G.ends e = s(v, u) then h.choose else v) = hex.choose :=
        dite_eq_left hex
      simp only [hinc, ↓reduceIte, List.map_cons, List.filter_cons, decide_eq_true_eq]
      rw [hval]
      split_ifs with hcu hge hge
      · simp only [List.map_cons, ih]
      · exact (hge (heq_iff.1 hcu)).elim
      · exact (hcu (heq_iff.2 hge)).elim
      · exact ih
    · have hne : G.ends e ≠ s(v, u) := fun h ↦ hinc (by rw [h]; exact Sym2.mem_mk_left v u)
      simp only [hinc, hne, ↓reduceIte, ih]

private theorem incidentTypedStream_types_mem {V : Type u} {E : Type v} [Fintype V]
    {G : Combinatorics.Multigraph V E} [DecidableRel G.Adj] (hloop : G.IsLoopless) (w : E → ℝ)
    (v : V) (arr : List E) :
    ∀ p ∈ incidentTypedStream G w v arr, p.1 ∈ Finset.univ.filter (fun u ↦ G.Adj v u) := by
  classical
  intro p hp
  simp only [incidentTypedStream, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
  rcases hp with ⟨e, ⟨_, hinc⟩, rfl⟩
  have hex : ∃ u', G.ends e = s(v, u') := by
    rcases (G.inc_iff_exists_isLink).1 (G.inc_iff.2 hinc) with ⟨u', hu'⟩
    exact ⟨u', hu'.ends_eq⟩
  have hch : G.ends e = s(v, hex.choose) := hex.choose_spec
  have hlink : G.IsLink e v hex.choose := G.isLink_iff.2 hch
  have hne : v ≠ hex.choose := hloop.ne_of_isLink hlink
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, dite_eq_left hex]
  exact G.adj_iff.2 ⟨hne, e, hch⟩

private theorem incidentTypedStream_canPack {V : Type u} {E : Type v} [Fintype E]
    {G : Combinatorics.Multigraph V E} {w : E → ℝ} (hw : IsUnitEdgeWeight w) {m : ℕ}
    (hm : HasVertexBinBound G w m) (v : V) {arr : List E} (hnd : arr.Nodup) :
    ∃ Q : List (List ℝ),
      IsRealPacking ((incidentTypedStream G w v arr).map Prod.snd) Q ∧ Q.length = m := by
  classical
  have hmap : (incidentTypedStream G w v arr).map Prod.snd =
      (arr.filter fun e ↦ v ∈ G.ends e).map w := by
    simp [incidentTypedStream, List.map_map, Function.comp_def]
  rw [hmap]
  set s : Finset E := (arr.filter fun e ↦ v ∈ G.ends e).toFinset
  have hsub : s ⊆ incidentEdges G v := by
    intro e he
    rw [List.mem_toFinset, List.mem_filter] at he
    exact (mem_incidentEdges G).2 (G.inc_iff.2 (of_decide_eq_true he.2))
  have hpack_s : CanPackInBins s w m :=
    (hm.at_vertex v).mono_subset hsub (fun e _ ↦ (hw.apply e).nonneg)
  rcases hpack_s.exists_isRealPacking with ⟨Q, hQ, hQlen⟩
  have hperm_list : (s.toList).Perm (arr.filter fun e ↦ v ∈ G.ends e) := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList s) (hnd.filter _)]
    intro e
    simp [s]
  refine ⟨Q, ⟨hQ.perm.trans (hperm_list.map w), hQ.sum_le⟩, hQlen⟩

/-! ### Lemma 4 (`\label{l2}`, `main.tex:247-255`) -/

/-- **Lemma 4 (NEXT-FIT)** (`\label{l2}`, `main.tex:247-255`): at any instant during Algorithm 1,
every vertex `v` has at most `2m - 1` closed colors. -/
theorem lemma_onlineNextFit_closed_bound {V : Type u} {E : Type v} [Finite V] [Fintype E]
    {G : Combinatorics.Multigraph V E} (hloop : G.IsLoopless)
    {w : E → ℝ} (hw : IsUnitEdgeWeight w) {m : ℕ} (hm : HasVertexBinBound G w m)
    {arr : List E} (hnd : arr.Nodup) (v : V) :
    ((onlineNextFitRun G w arr).closedColors v).card ≤ 2 * m - 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hinv := onlineInv_run hloop hw (fun _ : ℝ ↦ ()) hnd
  rw [onlineNextFitRun, hinv.closed_card v]
  set S : Finset V := Finset.univ.filter (fun u ↦ G.Adj v u)
  set l : List (V × ℝ) := incidentTypedStream G w v arr
  have hclosed_eq :
      (∑ u ∈ S, ∑ _i : Unit,
        nextFitClosedCount (pairClassWeights G w (fun _ ↦ ()) arr s(v, u) ())) =
      typedNextFitClosedCount S l := by
    rw [typedNextFitClosedCount_eq_sum]
    simp only [Fintype.sum_unique]
    apply Finset.sum_congr rfl
    intro u hu
    have hvu : v ≠ u := (Finset.mem_filter.1 hu).2.ne
    have hfilt := incidentTypedStream_filter_eq (G := G) w v u arr hvu
    have hpcw : pairClassWeights G w (fun _ ↦ ()) arr s(v, u) () =
        (arr.filter fun e ↦ G.ends e = s(v, u)).map w := by
      simp [pairClassWeights]
    rw [hpcw, ← hfilt]
  rw [hclosed_eq]
  rcases incidentTypedStream_canPack hw hm v hnd with ⟨Q, hQ, hQlen⟩
  have hl_unit : IsUnitWeightList (l.map Prod.snd) := IsUnitWeightList.of_forall fun x hx ↦ by
    simp only [l, incidentTypedStream, List.map_map, Function.comp_def, List.mem_map] at hx
    rcases hx with ⟨e, _, rfl⟩
    exact hw.apply e
  exact lemma_typedNextFit_closed_bound (incidentTypedStream_types_mem hloop w v arr)
    hl_unit hQ (le_of_eq hQlen)

/-- **Lemma 4 (HARMONIC₁₂ analogue)** (`main.tex:243, 281`): at any instant during Algorithm 2,
every vertex `v` has at most `(391 / 231) * m ≤ 1.693 * m` closed colors. -/
theorem lemma_onlineHarmonic12_closed_bound {V : Type u} {E : Type v} [Finite V] [Fintype E]
    {G : Combinatorics.Multigraph V E} (hloop : G.IsLoopless)
    {w : E → ℝ} (hw : IsUnitEdgeWeight w) {m : ℕ} (hm : HasVertexBinBound G w m)
    {arr : List E} (hnd : arr.Nodup) (v : V) :
    (((onlineHarmonic12Run G w arr).closedColors v).card : ℝ) ≤ (391 : ℝ) / 231 * (m : ℝ) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hinv := onlineInv_run hloop hw harmonicClass hnd
  rw [onlineHarmonic12Run, hinv.closed_card v]
  set S : Finset V := Finset.univ.filter (fun u ↦ G.Adj v u)
  set l : List (V × ℝ) := incidentTypedStream G w v arr
  have hclosed_eq :
      (∑ u ∈ S, ∑ c : Fin 12,
        nextFitClosedCount (pairClassWeights G w harmonicClass arr s(v, u) c)) =
      typedHarmonic12ClosedCount S l := by
    rw [typedHarmonic12ClosedCount_eq_sum]
    apply Finset.sum_congr rfl
    intro u hu
    have hvu : v ≠ u := (Finset.mem_filter.1 hu).2.ne
    have hfilt := incidentTypedStream_filter_eq (G := G) w v u arr hvu
    apply Finset.sum_congr rfl
    intro c _
    have hpcw : pairClassWeights G w harmonicClass arr s(v, u) c =
        ((arr.filter fun e ↦ G.ends e = s(v, u)).map w).filter (fun x ↦ harmonicClass x = c) := by
      simp only [pairClassWeights, List.filter_map, List.filter_filter]
      congr 2
      ext e
      simp [and_comm]
    rw [hpcw, ← hfilt]
  rw [hclosed_eq]
  rcases incidentTypedStream_canPack hw hm v hnd with ⟨Q, hQ, hQlen⟩
  have hl_unit : IsUnitWeightList (l.map Prod.snd) := IsUnitWeightList.of_forall fun x hx ↦ by
    simp only [l, incidentTypedStream, List.map_map, Function.comp_def, List.mem_map] at hx
    rcases hx with ⟨e, _, rfl⟩
    exact hw.apply e
  exact (corollary_typedHarmonic12_bound (incidentTypedStream_types_mem hloop w v arr)
    (le_refl S.card) hl_unit hQ (le_of_eq hQlen)).1

/-! ### Open-color counts and Theorem 1 (`\label{main1}`, `main.tex:259-282`) -/

private theorem onlineRun_used_card_le {V : Type u} {E : Type v} {κ : Type*}
    [Fintype V] [Fintype κ]
    {G : Combinatorics.Multigraph V E} (hloop : G.IsLoopless)
    {w : E → ℝ} (hw : IsUnitEdgeWeight w) (cls : ℝ → κ) {t : ℕ} (ht : HasMaxSimpleDegree G t)
    {arr : List E} (hnd : arr.Nodup) (v : V) :
    ((onlineRun G w cls arr).usedColors v).card ≤
      ((onlineRun G w cls arr).closedColors v).card + Fintype.card κ * t := by
  classical
  have hinv := onlineInv_run hloop hw cls hnd
  have hpart := Finset.card_sdiff_add_card_eq_card (hinv.closed_sub v)
  have hopen : ((onlineRun G w cls arr).usedColors v \
      (onlineRun G w cls arr).closedColors v).card ≤ Fintype.card κ * t := by
    rw [hinv.open_card v]
    calc
      ∑ u ∈ Finset.univ.filter (fun u ↦ G.Adj v u),
          ∑ i : κ, nextFitOpenCount (pairClassWeights G w cls arr s(v, u) i)
        ≤ ∑ _u ∈ Finset.univ.filter (fun u ↦ G.Adj v u), Fintype.card κ := by
          apply Finset.sum_le_sum
          intro u _
          calc
            ∑ i : κ, nextFitOpenCount (pairClassWeights G w cls arr s(v, u) i)
              ≤ ∑ _i : κ, 1 := by
                apply Finset.sum_le_sum
                intro i _
                exact nextFitOpenCount_le_one _
            _ = Fintype.card κ := by simp
      _ = (Finset.univ.filter (fun u ↦ G.Adj v u)).card * Fintype.card κ := by simp
      _ ≤ t * Fintype.card κ := Nat.mul_le_mul_right _ ((hasMaxSimpleDegree_iff G).1 ht v)
      _ = Fintype.card κ * t := Nat.mul_comm _ _
  omega

/-- Bound every color in `usedColors v` directly when every prefix satisfies
`(usedColors v).card ≤ B`. -/
private theorem onlineRun_usedColors_le {V : Type u} {E : Type v} {κ : Type*}
    {G : Combinatorics.Multigraph V E} (w : E → ℝ) (cls : ℝ → κ) {B : ℕ}
    {arr : List E}
    (hB : ∀ pref : List E, pref <+: arr → ∀ v : V,
      ((onlineRun G w cls pref).usedColors v).card ≤ B) :
    ∀ v c, c ∈ (onlineRun G w cls arr).usedColors v → c + 2 ≤ 2 * B := by
  classical
  induction arr using List.reverseRecOn with
  | nil =>
    intro v c hc
    simp at hc
  | append_singleton l e₀ ih =>
    have hB_l : ∀ pref, pref <+: l → ∀ v, ((onlineRun G w cls pref).usedColors v).card ≤ B :=
      fun pref hp ↦ hB pref (hp.trans (List.prefix_append l [e₀]))
    have hB_now : ∀ v, ((onlineRun G w cls (l ++ [e₀])).usedColors v).card ≤ B :=
      hB (l ++ [e₀]) (List.prefix_refl _)
    have hih := ih hB_l
    intro z c hc
    rw [onlineRun_append_singleton] at hc
    set st := onlineRun G w cls l
    rcases G.exists_isLink e₀ with ⟨u, v, huv⟩
    have hp : G.ends e₀ = s(u, v) := huv.ends_eq
    have hu_mem : u ∈ G.ends e₀ := huv.left_mem
    have hv_mem : v ∈ G.ends e₀ := huv.right_mem
    cases hopen : st.openColor (G.ends e₀) (cls (w e₀)) with
    | none =>
      have hstep := onlineStep_of_openColor_none G w cls st e₀ hopen
      dsimp only at hstep
      rw [hstep] at hc
      dsimp only at hc
      split_ifs at hc with hz
      · rcases Finset.mem_insert.1 hc with rfl | hold
        · have hnot_u : leastNotIn (unionUsed st (G.ends e₀)) ∉ st.usedColors u := fun h ↦
            leastNotIn_notMem _ ((mem_unionUsed_iff st).2 ⟨u, hu_mem, h⟩)
          have hnot_v : leastNotIn (unionUsed st (G.ends e₀)) ∉ st.usedColors v := fun h ↦
            leastNotIn_notMem _ ((mem_unionUsed_iff st).2 ⟨v, hv_mem, h⟩)
          have hcard_u : (st.usedColors u).card + 1 ≤ B := by
            have h1 := hB_now u
            rw [onlineRun_append_singleton, hstep] at h1
            simp only [hu_mem, ↓reduceIte] at h1
            rwa [Finset.card_insert_of_notMem hnot_u] at h1
          have hcard_v : (st.usedColors v).card + 1 ≤ B := by
            have h1 := hB_now v
            rw [onlineRun_append_singleton, hstep] at h1
            simp only [hv_mem, ↓reduceIte] at h1
            rwa [Finset.card_insert_of_notMem hnot_v] at h1
          have hle : leastNotIn (unionUsed st (G.ends e₀)) ≤
              (st.usedColors u).card + (st.usedColors v).card := by
            calc
              leastNotIn (unionUsed st (G.ends e₀))
                ≤ (unionUsed st (G.ends e₀)).card := leastNotIn_le_card _
              _ = (st.usedColors u ∪ st.usedColors v).card := by rw [hp, unionUsed_mk]
              _ ≤ (st.usedColors u).card + (st.usedColors v).card := Finset.card_union_le _ _
          omega
        · exact hih z c hold
      · exact hih z c hc
    | some c₀ =>
      by_cases hfit : ∀ x ∈ G.ends e₀, st.load x c₀ + w e₀ ≤ 1
      · rw [onlineStep_of_openColor_some_fit G w cls st e₀ hopen hfit] at hc
        exact hih z c hc
      · have hstep := onlineStep_of_openColor_some_nofit G w cls st e₀ hopen hfit
        dsimp only at hstep
        rw [hstep] at hc
        dsimp only at hc
        split_ifs at hc with hz
        · rcases Finset.mem_insert.1 hc with rfl | hold
          · have hnot_u : leastNotIn (unionUsed st (G.ends e₀)) ∉ st.usedColors u := fun h ↦
              leastNotIn_notMem _ ((mem_unionUsed_iff st).2 ⟨u, hu_mem, h⟩)
            have hnot_v : leastNotIn (unionUsed st (G.ends e₀)) ∉ st.usedColors v := fun h ↦
              leastNotIn_notMem _ ((mem_unionUsed_iff st).2 ⟨v, hv_mem, h⟩)
            have hcard_u : (st.usedColors u).card + 1 ≤ B := by
              have h1 := hB_now u
              rw [onlineRun_append_singleton, hstep] at h1
              simp only [hu_mem, ↓reduceIte] at h1
              rwa [Finset.card_insert_of_notMem hnot_u] at h1
            have hcard_v : (st.usedColors v).card + 1 ≤ B := by
              have h1 := hB_now v
              rw [onlineRun_append_singleton, hstep] at h1
              simp only [hv_mem, ↓reduceIte] at h1
              rwa [Finset.card_insert_of_notMem hnot_v] at h1
            have hle : leastNotIn (unionUsed st (G.ends e₀)) ≤
                (st.usedColors u).card + (st.usedColors v).card := by
              calc
                leastNotIn (unionUsed st (G.ends e₀))
                  ≤ (unionUsed st (G.ends e₀)).card := leastNotIn_le_card _
                _ = (st.usedColors u ∪ st.usedColors v).card := by rw [hp, unionUsed_mk]
                _ ≤ (st.usedColors u).card + (st.usedColors v).card := Finset.card_union_le _ _
            omega
          · exact hih z c hold
        · exact hih z c hc

private theorem onlineRun_isProperWeightedColoring {V : Type u} {E : Type v} {κ : Type*}
    [Finite V] [Fintype E] [Finite κ]
    {G : Combinatorics.Multigraph V E} (hloop : G.IsLoopless)
    {w : E → ℝ} (hw : IsUnitEdgeWeight w) (cls : ℝ → κ)
    {arr : List E} (hnd : arr.Nodup) (hfull : ∀ e : E, e ∈ arr) :
    IsProperWeightedColoring G w (onlineColoring G w cls arr) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype κ := Fintype.ofFinite κ
  have hinv := onlineInv_run hloop hw cls hnd
  rw [isProperWeightedColoring_iff]
  intro v c
  have hload := hinv.load_le v c
  rw [hinv.load_eq v c] at hload
  have hfilt_perm :
      ((incidentEdges G v).filter (fun e ↦ onlineColoring G w cls arr e = c)).toList.Perm
        (arr.filter fun e ↦ G.Inc e v ∧ (onlineRun G w cls arr).colorOf e = some c) := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (hnd.filter _)]
    intro e
    simp only [Finset.mem_toList, Finset.mem_filter, mem_incidentEdges, List.mem_filter,
      decide_eq_true_eq, hfull e, true_and]
    have hsome : ((onlineRun G w cls arr).colorOf e).isSome := (hinv.colorOf_iff e).2 (hfull e)
    rcases Option.isSome_iff_exists.1 hsome with ⟨c₀, hc₀⟩
    simp [onlineColoring, hc₀]
  have hsum :
      ∑ e ∈ (incidentEdges G v).filter (fun e ↦ onlineColoring G w cls arr e = c), w e =
        ((arr.filter fun e ↦
          G.Inc e v ∧ (onlineRun G w cls arr).colorOf e = some c).map w).sum := by
    rw [← (hfilt_perm.map w).sum_eq]
    have h : (((incidentEdges G v).filter
        (fun e ↦ onlineColoring G w cls arr e = c)).toList : Multiset E) =
        ((incidentEdges G v).filter (fun e ↦ onlineColoring G w cls arr e = c)).val :=
      Finset.coe_toList _
    rw [Finset.sum_eq_multiset_sum, ← h, Multiset.map_coe, Multiset.sum_coe]
  rw [hsum]
  exact hload

/-- **Theorem 1 (NEXT-FIT part)** (`\label{main1}`, `main.tex:259-282`): for any finite loopless
undirected multigraph `G` with unit edge weights, vertex bin bound `m`, and max simple degree `t`,
Algorithm 1 produces an irrevocable proper weighted edge coloring on any complete edge arrival
stream using at most `4m + 2t` colors (in fact every edge color satisfies `col e + 2 ≤ 4m + 2t`,
so at most `4m - 1 + 2t` colors are used whenever `1 ≤ m`). -/
theorem theorem_onlineNextFit_coloring {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    {G : Combinatorics.Multigraph V E} (hloop : G.IsLoopless)
    {w : E → ℝ} (hw : IsUnitEdgeWeight w) {m t : ℕ}
    (hm : HasVertexBinBound G w m) (ht : HasMaxSimpleDegree G t)
    {arr : List E} (hnd : arr.Nodup) (hfull : ∀ e : E, e ∈ arr) :
    IsProperWeightedColoring G w (onlineNextFitColoring G w arr) ∧
      ∀ e : E, onlineNextFitColoring G w arr e + 2 ≤ 2 * (2 * m - 1 + t) := by
  classical
  refine ⟨onlineRun_isProperWeightedColoring hloop hw (fun _ ↦ ()) hnd hfull, fun e ↦ ?_⟩
  have hinv := onlineInv_run hloop hw (fun _ : ℝ ↦ ()) hnd
  have hB : ∀ pref : List E, pref <+: arr → ∀ v : V,
      ((onlineRun G w (fun _ ↦ ()) pref).usedColors v).card ≤ 2 * m - 1 + t := by
    intro pref hpref v
    have hnd_p : pref.Nodup := hnd.sublist hpref.sublist
    have hused := onlineRun_used_card_le hloop hw (fun _ : ℝ ↦ ()) ht hnd_p v
    have hcl := lemma_onlineNextFit_closed_bound hloop hw hm hnd_p v
    simp only [Fintype.card_unit, one_mul] at hused
    exact hused.trans (Nat.add_le_add_right hcl t)
  have hsome : ((onlineRun G w (fun _ ↦ ()) arr).colorOf e).isSome :=
    (hinv.colorOf_iff e).2 (hfull e)
  rcases Option.isSome_iff_exists.1 hsome with ⟨c, hc⟩
  rcases G.exists_isLink e with ⟨u, _, huv⟩
  have hmem := hinv.colorOf_mem_used e c hc u (G.inc_iff.2 huv.left_mem)
  have hbound := onlineRun_usedColors_le (G := G) w (fun _ ↦ ()) hB u c hmem
  simpa [onlineNextFitColoring, onlineColoring, hc] using hbound

/-- Explicit `< 4 * m + 2 * t` palette corollary of Theorem 1 (NEXT-FIT). -/
theorem theorem_onlineNextFit_palette {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    {G : Combinatorics.Multigraph V E} (hloop : G.IsLoopless)
    {w : E → ℝ} (hw : IsUnitEdgeWeight w) {m t : ℕ}
    (hm : HasVertexBinBound G w m) (ht : HasMaxSimpleDegree G t)
    {arr : List E} (hnd : arr.Nodup) (hfull : ∀ e : E, e ∈ arr) :
    IsProperWeightedColoring G w (onlineNextFitColoring G w arr) ∧
      ∀ e : E, onlineNextFitColoring G w arr e < 4 * m + 2 * t := by
  rcases theorem_onlineNextFit_coloring hloop hw hm ht hnd hfull with ⟨hprop, hcol⟩
  refine ⟨hprop, fun e ↦ ?_⟩
  have h := hcol e
  omega

/-- **Theorem 1 (HARMONIC₁₂ part)** (`\label{main1}`, `main.tex:259-282`): for any finite loopless
undirected multigraph `G` with unit edge weights, vertex bin bound `m`, and max simple degree `t`,
Algorithm 2 produces an irrevocable proper weighted edge coloring on any complete edge arrival
stream where every edge color `c` satisfies
`(c : ℝ) + 1 ≤ (782 / 231) * m + 24 * t ≤ 1.693 * 2 * m + 24 * t`. -/
theorem theorem_onlineHarmonic12_coloring {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    {G : Combinatorics.Multigraph V E} (hloop : G.IsLoopless)
    {w : E → ℝ} (hw : IsUnitEdgeWeight w) {m t : ℕ}
    (hm : HasVertexBinBound G w m) (ht : HasMaxSimpleDegree G t)
    {arr : List E} (hnd : arr.Nodup) (hfull : ∀ e : E, e ∈ arr) :
    IsProperWeightedColoring G w (onlineHarmonic12Coloring G w arr) ∧
      ∀ e : E,
        ((onlineHarmonic12Coloring G w arr e : ℝ) + 1) ≤
          (782 : ℝ) / 231 * (m : ℝ) + 24 * (t : ℝ) := by
  classical
  refine ⟨onlineRun_isProperWeightedColoring hloop hw harmonicClass hnd hfull, fun e ↦ ?_⟩
  have hinv := onlineInv_run hloop hw harmonicClass hnd
  let B : ℕ := Nat.floor ((391 : ℝ) / 231 * (m : ℝ)) + 12 * t
  have hB : ∀ pref : List E, pref <+: arr → ∀ v : V,
      ((onlineRun G w harmonicClass pref).usedColors v).card ≤ B := by
    intro pref hpref v
    have hnd_p : pref.Nodup := hnd.sublist hpref.sublist
    have hused := onlineRun_used_card_le hloop hw harmonicClass ht hnd_p v
    have hcl_real := lemma_onlineHarmonic12_closed_bound hloop hw hm hnd_p v
    have hcl_nat : ((onlineHarmonic12Run G w pref).closedColors v).card ≤
        Nat.floor ((391 : ℝ) / 231 * (m : ℝ)) :=
      Nat.le_floor hcl_real
    simp only [Fintype.card_fin] at hused
    exact hused.trans (Nat.add_le_add_right hcl_nat (12 * t))
  have hsome : ((onlineRun G w harmonicClass arr).colorOf e).isSome :=
    (hinv.colorOf_iff e).2 (hfull e)
  rcases Option.isSome_iff_exists.1 hsome with ⟨c, hc⟩
  rcases G.exists_isLink e with ⟨u, _, huv⟩
  have hmem := hinv.colorOf_mem_used e c hc u (G.inc_iff.2 huv.left_mem)
  have hbound := onlineRun_usedColors_le (G := G) w harmonicClass hB u c hmem
  have hcol_eq : onlineHarmonic12Coloring G w arr e = c := by
    simp [onlineHarmonic12Coloring, onlineColoring, hc]
  rw [hcol_eq]
  have hfl : (Nat.floor ((391 : ℝ) / 231 * (m : ℝ)) : ℝ) ≤ (391 : ℝ) / 231 * (m : ℝ) :=
    Nat.floor_le (by positivity)
  have hbound_real : (c : ℝ) + 2 ≤ 2 * (B : ℝ) := by
    exact_mod_cast hbound
  have hB_real : (B : ℝ) ≤ (391 : ℝ) / 231 * (m : ℝ) + 12 * (t : ℝ) := by
    simp only [B, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  linarith

/-- Decimal `1.693 * 2 * m + 24 * t` palette corollary of Theorem 1 (HARMONIC₁₂, `main.tex:260`). -/
theorem theorem_onlineHarmonic12_palette {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    {G : Combinatorics.Multigraph V E} (hloop : G.IsLoopless)
    {w : E → ℝ} (hw : IsUnitEdgeWeight w) {m t : ℕ}
    (hm : HasVertexBinBound G w m) (ht : HasMaxSimpleDegree G t)
    {arr : List E} (hnd : arr.Nodup) (hfull : ∀ e : E, e ∈ arr) :
    IsProperWeightedColoring G w (onlineHarmonic12Coloring G w arr) ∧
      ∀ e : E,
        ((onlineHarmonic12Coloring G w arr e : ℝ) + 1) ≤
          (1693 : ℝ) / 1000 * (2 * (m : ℝ)) + 24 * (t : ℝ) := by
  rcases theorem_onlineHarmonic12_coloring hloop hw hm ht hnd hfull with ⟨hprop, hcol⟩
  refine ⟨hprop, fun e ↦ ?_⟩
  have h := hcol e
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-! ### Corollary 2: Asymptotic competitive ratio when `t = o(m)` (`main.tex:284-287`) -/

/-- **Corollary 2** (`main.tex:284-287`): if `t(k) = o(m(k))` (i.e., `t(k) / m(k) → 0` with
`0 < m(k)`), then the normalized color-bound ratios converge to `1.693 * 2 < 3.39` for
HARMONIC₁₂ (and to `4` for NEXT-FIT), so eventually the HARMONIC₁₂ ratio is strictly below
`3.39` (improving on Correa–Goemans's `5`). -/
theorem corollary_asymptotic_competitive_ratio {m t : ℕ → ℕ}
    (hm_pos : ∀ k, 0 < m k)
    (ht_o : Filter.Tendsto (fun k ↦ (t k : ℝ) / (m k : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto
        (fun k ↦ ((1693 : ℝ) / 1000 * (2 * (m k : ℝ)) + 24 * (t k : ℝ)) / (m k : ℝ))
        Filter.atTop (nhds ((1693 : ℝ) / 1000 * 2)) ∧
      Filter.Tendsto
        (fun k ↦ (4 * (m k : ℝ) + 2 * (t k : ℝ)) / (m k : ℝ))
        Filter.atTop (nhds 4) ∧
      (∀ᶠ k in Filter.atTop,
        ((1693 : ℝ) / 1000 * (2 * (m k : ℝ)) + 24 * (t k : ℝ)) / (m k : ℝ) < (339 : ℝ) / 100) := by
  have hhm :
      (fun k ↦ ((1693 : ℝ) / 1000 * (2 * (m k : ℝ)) + 24 * (t k : ℝ)) / (m k : ℝ)) =
      (fun k ↦ (1693 : ℝ) / 1000 * 2 + 24 * ((t k : ℝ) / (m k : ℝ))) := by
    ext k
    have hne : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (hm_pos k))
    field_simp
  have hnf :
      (fun k ↦ (4 * (m k : ℝ) + 2 * (t k : ℝ)) / (m k : ℝ)) =
      (fun k ↦ 4 + 2 * ((t k : ℝ) / (m k : ℝ))) := by
    ext k
    have hne : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (hm_pos k))
    field_simp
  have ht1 : Filter.Tendsto
      (fun k ↦ ((1693 : ℝ) / 1000 * (2 * (m k : ℝ)) + 24 * (t k : ℝ)) / (m k : ℝ))
      Filter.atTop (nhds ((1693 : ℝ) / 1000 * 2)) := by
    rw [hhm]
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul ht_o))
  have ht2 : Filter.Tendsto
      (fun k ↦ (4 * (m k : ℝ) + 2 * (t k : ℝ)) / (m k : ℝ))
      Filter.atTop (nhds 4) := by
    rw [hnf]
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul ht_o))
  have hev : ∀ᶠ k in Filter.atTop,
      ((1693 : ℝ) / 1000 * (2 * (m k : ℝ)) + 24 * (t k : ℝ)) / (m k : ℝ) < (339 : ℝ) / 100 :=
    ht1.eventually (gt_mem_nhds (by norm_num))
  exact ⟨ht1, ht2, hev⟩

end Papers.arxiv_2012_15056
