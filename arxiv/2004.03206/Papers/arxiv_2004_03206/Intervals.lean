module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Barth, Dorothea Wagner, "Zipping
   Segment Trees", arXiv:2004.03206, https://arxiv.org/abs/2004.03206, DOI:
   https://doi.org/10.4230/LIPIcs.SEA.2020.25. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2004_03206.Defs
public import Papers.arxiv_2004_03206.RangeAnnotate
public import Papers.arxiv_2004_03206.Unzip
public import Papers.arxiv_2004_03206.Zip

import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith

/-!
# General Interval Borders, Dynamic Zipping Segment Trees, and Numeric Annotations

This module formalizes:
* **Appendix A (`main.tex:1034-1055`)**: the 4-way border tie-breaking order
  (`openUpper < closedLower < closedUpper < openLower`) and query descent rule supporting
  arbitrary combinations of open/closed and shared interval endpoints.
* **Sections 2.2 & 3 (`main.tex:480-810`)**: full dynamic set-valued zipping segment trees
  (`SetZipSegTree`) supporting `insertSegment`, `deleteSegment`, `moveSegment`, and exact-once
  `stabbingQuery` under the weak segment tree property.
* **Appendix B (`main.tex:1057-1076`)**: numeric / vector-valued zipping segment trees
  (`NumericZipSegTree`) over any `AddCommGroup M` (including `ℝ` and `Fin k → ℝ`) with
  `-1 · d` cancellation-based deletion and `aggregateQuery`.
* Concrete non-degenerate joint non-vacuity witnesses for both variants.
-/

public section

namespace Papers.arxiv_2004_03206

open ZipSegTree

/-! ## Section 1: Appendix A — General Interval Borders -/

section GeneralBorders

/-- Four interval-border types ordered per Appendix A (`main.tex:1050-1052`):
`openUpper` (`k)`) < `closedLower` (`[k`) < `closedUpper` (`k]`) < `openLower` (`(k`). -/
inductive BorderKind where
  | openUpper : BorderKind
  | closedLower : BorderKind
  | closedUpper : BorderKind
  | openLower : BorderKind

/-- Canonical numeric rank of a `BorderKind` matching `main.tex:1050-1052`. -/
@[expose] def BorderKind.rank : BorderKind → Fin 4
  | .openUpper => 0
  | .closedLower => 1
  | .closedUpper => 2
  | .openLower => 3

/-- Injectivity of `BorderKind.rank`. -/
theorem BorderKind.rank_injective : Function.Injective BorderKind.rank := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- Total linear order on `BorderKind` (`openUpper < closedLower < closedUpper < openLower`). -/
instance instLinearOrderBorderKind : LinearOrder BorderKind :=
  LinearOrder.lift' BorderKind.rank BorderKind.rank_injective

/-- Strict comparison on `BorderKind` reduces to rank comparison. -/
theorem BorderKind.lt_iff {a b : BorderKind} : a < b ↔ a.rank < b.rank := Iff.rfl

/-- Whether a stabbing query for value `k` descends left at a node with the same numeric
value `k` and border kind `b` (`main.tex:1052-1053`: left on `k]` and `(k`, right on `[k`
and `k)`). -/
@[expose] def BorderKind.queryGoesLeft : BorderKind → Bool
  | .openUpper => false
  | .closedLower => false
  | .closedUpper => true
  | .openLower => true

/-- Border key storing a numeric coordinate `val`, border kind `kind`, and unique segment
identifier `id` to break ties among coinciding borders (`main.tex:1034-1055`). -/
@[ext] structure BorderKey (α ι : Type*) where
  /-- Numeric border coordinate. -/
  val : α
  /-- Open/closed and lower/upper classification. -/
  kind : BorderKind
  /-- Unique segment identifier for tie-breaking shared borders. -/
  id : ι

/-- Lexicographic key embedding into `α ×ₗ BorderKind ×ₗ ι`. -/
@[expose] def BorderKey.asLex {α ι : Type*} (b : BorderKey α ι) :
    α ×ₗ (BorderKind ×ₗ ι) :=
  toLex (b.val, toLex (b.kind, b.id))

/-- Injectivity of `BorderKey.asLex`. -/
theorem BorderKey.asLex_injective {α ι : Type*} :
    Function.Injective (BorderKey.asLex (α := α) (ι := ι)) := by
  intro a b h
  have h1 : a.val = b.val := congrArg (fun p => (ofLex p).1) h
  have h23 := congrArg (fun p => (ofLex p).2) h
  have h2 : a.kind = b.kind := congrArg (fun p => (ofLex p).1) h23
  have h3 : a.id = b.id := congrArg (fun p => (ofLex p).2) h23
  exact BorderKey.ext h1 h2 h3

/-- Total lexicographic `LinearOrder` on `BorderKey α ι` (first by `val`, then by
`BorderKind`, then by `id`). -/
instance instLinearOrderBorderKey {α ι : Type*} [LinearOrder α] [LinearOrder ι] :
    LinearOrder (BorderKey α ι) :=
  LinearOrder.lift' BorderKey.asLex BorderKey.asLex_injective

/-- Explicit lexicographic strict-order characterization on `BorderKey α ι`. -/
theorem BorderKey.lt_iff {α ι : Type*} [LinearOrder α] [LinearOrder ι]
    {a b : BorderKey α ι} :
    a < b ↔ a.val < b.val ∨
      (a.val = b.val ∧ (a.kind < b.kind ∨ (a.kind = b.kind ∧ a.id < b.id))) := by
  change BorderKey.asLex a < BorderKey.asLex b ↔ _
  simp only [BorderKey.asLex, Prod.Lex.lt_iff, ofLex_toLex]

/-- Explicit lexicographic non-strict order characterization on `BorderKey α ι`. -/
theorem BorderKey.le_iff {α ι : Type*} [LinearOrder α] [LinearOrder ι]
    {a b : BorderKey α ι} :
    a ≤ b ↔ a.val < b.val ∨
      (a.val = b.val ∧ (a.kind < b.kind ∨ (a.kind = b.kind ∧ a.id ≤ b.id))) := by
  rw [le_iff_lt_or_eq, BorderKey.lt_iff]
  constructor
  · rintro ((h | ⟨hv, hk | ⟨hke, hi⟩⟩) | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨hv, Or.inl hk⟩
    · exact Or.inr ⟨hv, Or.inr ⟨hke, le_of_lt hi⟩⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩
  · rintro (h | ⟨hv, hk | ⟨hke, hi⟩⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨hv, Or.inl hk⟩)
    · rcases eq_or_lt_of_le hi with heq | hlt
      · exact Or.inr (BorderKey.ext hv hke heq)
      · exact Or.inl (Or.inr ⟨hv, Or.inr ⟨hke, hlt⟩⟩)

/-- A general interval with endpoints `lo`, `hi` and independent open/closed flags
(`main.tex:1034-1055`). -/
@[ext] structure GenInterval (α : Type*) where
  /-- Lower endpoint. -/
  lo : α
  /-- Upper endpoint. -/
  hi : α
  /-- `true` if the lower endpoint is closed (`[lo`), `false` if open (`(lo`). -/
  loClosed : Bool
  /-- `true` if the upper endpoint is closed (`hi]`), `false` if open (`hi)`). -/
  hiClosed : Bool
  deriving DecidableEq

namespace GenInterval

variable {α : Type*} [LinearOrder α]

/-- Canonical `Mathlib` set semantics (`Set.Icc`, `Set.Ico`, `Set.Ioc`, `Set.Ioo`). -/
@[expose] def toSet (I : GenInterval α) : Set α :=
  match I.loClosed, I.hiClosed with
  | true, true => Set.Icc I.lo I.hi
  | true, false => Set.Ico I.lo I.hi
  | false, true => Set.Ioc I.lo I.hi
  | false, false => Set.Ioo I.lo I.hi

/-- Membership predicate for `I.toSet`. -/
theorem mem_toSet_iff {I : GenInterval α} {q : α} :
    q ∈ I.toSet ↔
      (if I.loClosed then I.lo ≤ q else I.lo < q) ∧
      (if I.hiClosed then q ≤ I.hi else q < I.hi) := by
  cases hl : I.loClosed <;> cases hh : I.hiClosed <;> simp [toSet, hl, hh]

/-- Computable decidability of membership in `I.toSet`. -/
instance instDecidableMemToSet (I : GenInterval α) (q : α) : Decidable (q ∈ I.toSet) :=
  decidable_of_iff _ mem_toSet_iff.symm

/-- Lower border kind (`closedLower` for `[`, `openLower` for `(`). -/
@[expose] def lowerKind (I : GenInterval α) : BorderKind :=
  if I.loClosed then .closedLower else .openLower

/-- Upper border kind (`closedUpper` for `]`, `openUpper` for `)`). -/
@[expose] def upperKind (I : GenInterval α) : BorderKind :=
  if I.hiClosed then .closedUpper else .openUpper

/-- Lower border key associated with interval `I` and identifier `id`. -/
@[expose] def lowerKey {ι : Type*} (I : GenInterval α) (id : ι) : BorderKey α ι :=
  ⟨I.lo, I.lowerKind, id⟩

/-- Upper border key associated with interval `I` and identifier `id`. -/
@[expose] def upperKey {ι : Type*} (I : GenInterval α) (id : ι) : BorderKey α ι :=
  ⟨I.hi, I.upperKind, id⟩

/-- Well-formedness (non-degeneracy) of interval bounds: `lo ≤ hi` for closed `[lo, hi]`,
and `lo < hi` whenever either endpoint is open. -/
@[expose] def NonemptyOrder (I : GenInterval α) : Prop :=
  if I.loClosed ∧ I.hiClosed then I.lo ≤ I.hi else I.lo < I.hi

/-- `I.NonemptyOrder` holds iff `I.lowerKey id < I.upperKey id` in the Appendix A border
order (`main.tex:1050-1052`). -/
theorem lowerKey_lt_upperKey_iff {ι : Type*} [LinearOrder ι] (I : GenInterval α) (id : ι) :
    I.lowerKey id < I.upperKey id ↔ I.NonemptyOrder := by
  rw [BorderKey.lt_iff]
  rcases I with ⟨lo, hi, lc, hc⟩
  cases lc <;> cases hc
  · -- (lo, hi)
    simp only [lowerKey, upperKey, lowerKind, upperKind, NonemptyOrder,
      Bool.false_eq_true, ↓reduceIte, and_false, lt_irrefl, or_false]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact h
      · exact absurd h (by rw [BorderKind.lt_iff]; decide)
    · intro h; exact Or.inl h
  · -- (lo, hi]
    simp only [lowerKey, upperKey, lowerKind, upperKind, NonemptyOrder,
      Bool.false_eq_true, ↓reduceIte, false_and, lt_irrefl, and_false, or_false]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact h
      · exact absurd h (by rw [BorderKind.lt_iff]; decide)
    · intro h; exact Or.inl h
  · -- [lo, hi)
    simp only [lowerKey, upperKey, lowerKind, upperKind, NonemptyOrder,
      Bool.false_eq_true, ↓reduceIte, and_false, lt_irrefl, or_false]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact h
      · exact absurd h (by rw [BorderKind.lt_iff]; decide)
    · intro h; exact Or.inl h
  · -- [lo, hi]
    simp only [lowerKey, upperKey, lowerKind, upperKind, NonemptyOrder,
      ↓reduceIte, and_self, lt_irrefl, and_false, or_false]
    have hlt : BorderKind.closedLower < BorderKind.closedUpper := by
      rw [BorderKind.lt_iff]; decide
    constructor
    · rintro (h | ⟨heq, _⟩)
      · exact le_of_lt h
      · exact le_of_eq heq
    · intro h
      rcases eq_or_lt_of_le h with heq | hlt'
      · exact Or.inr ⟨heq, hlt⟩
      · exact Or.inl hlt'

end GenInterval

/-- Appendix A stabbing-query descent rule (`main.tex:1052-1053`): descend left on `b` iff
`q < b.val` or (`q = b.val` and `b.kind` is `closedUpper` (`k]`) or `openLower` (`(k`)). -/
@[expose] def queryCut {α ι : Type*} [LinearOrder α] (q : α) (b : BorderKey α ι) : Bool :=
  decide (q < b.val ∨ (q = b.val ∧ b.kind.queryGoesLeft = true))

/-- `queryCut q` is a valid Dedekind cut on `BorderKey α ι`. -/
theorem isCut_queryCut {α ι : Type*} [LinearOrder α] [LinearOrder ι] (q : α) :
    IsCut (queryCut (ι := ι) q) := by
  intro x y hxy hx
  simp only [queryCut, decide_eq_true_eq] at hx ⊢
  rw [BorderKey.le_iff] at hxy
  rcases hx with hqx | ⟨rfl, hxk⟩
  · rcases hxy with hlt | ⟨heq, _⟩
    · exact Or.inl (lt_trans hqx hlt)
    · exact Or.inl (heq ▸ hqx)
  · rcases hxy with hlt | ⟨heq, hk | ⟨hke, _⟩⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      cases hx' : x.kind <;> cases hy' : y.kind <;>
        simp only [hx', hy', BorderKind.queryGoesLeft] at hxk hk ⊢ <;>
        first | exact Bool.noConfusion hxk | exact absurd hk (by rw [BorderKind.lt_iff]; decide)
    · exact Or.inr ⟨heq, hke ▸ hxk⟩

/-- **Appendix A Correctness Theorem (`main.tex:1050-1055`)**: for any general interval `I`
(any combination of open/closed borders) and any query point `q`, the Appendix A query path
for `q` lands strictly between `I.lowerKey id` and `I.upperKey id` if and only if `q ∈ I.toSet`. -/
theorem queryCut_between_iff {α ι : Type*} [LinearOrder α] (I : GenInterval α) (id : ι) (q : α) :
    queryCut q (I.lowerKey id) = false ∧ queryCut q (I.upperKey id) = true ↔ q ∈ I.toSet := by
  rw [GenInterval.mem_toSet_iff]
  rcases I with ⟨lo, hi, lc, hc⟩
  cases lc <;> cases hc <;>
    simp only [queryCut, GenInterval.lowerKey, GenInterval.upperKey, GenInterval.lowerKind,
      GenInterval.upperKind, Bool.false_eq_true, ↓reduceIte, BorderKind.queryGoesLeft,
      decide_eq_false_iff_not, decide_eq_true_eq, and_false, and_true, or_false]
  · -- (lo, hi)
    constructor
    · rintro ⟨h1, h2⟩
      push Not at h1
      exact ⟨lt_of_le_of_ne h1.1 (Ne.symm h1.2), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by push Not; exact ⟨le_of_lt h1, ne_of_gt h1⟩, h2⟩
  · -- (lo, hi]
    constructor
    · rintro ⟨h1, h2⟩
      push Not at h1
      exact ⟨lt_of_le_of_ne h1.1 (Ne.symm h1.2), h2.elim le_of_lt le_of_eq⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by push Not; exact ⟨le_of_lt h1, ne_of_gt h1⟩, lt_or_eq_of_le h2⟩
  · -- [lo, hi)
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_not_gt h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨not_lt_of_ge h1, h2⟩
  · -- [lo, hi]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_not_gt h1, h2.elim le_of_lt le_of_eq⟩
    · rintro ⟨h1, h2⟩
      exact ⟨not_lt_of_ge h1, lt_or_eq_of_le h2⟩

/-- Appendix A worked example (`main.tex:1043-1048`): for `I₁ = [a, b)` and `I₂ = [b, c]`
with `b < c`, the query for `b` lands outside `I₁` and inside `I₂`. -/
theorem appendixA_shared_border_example {α ι : Type*} [LinearOrder α] {a b c : α}
    (hbc : b < c) (id₁ id₂ : ι) :
    let I₁ : GenInterval α := ⟨a, b, true, false⟩
    let I₂ : GenInterval α := ⟨b, c, true, true⟩
    ¬ (queryCut b (I₁.lowerKey id₁) = false ∧ queryCut b (I₁.upperKey id₁) = true) ∧
      (queryCut b (I₂.lowerKey id₂) = false ∧ queryCut b (I₂.upperKey id₂) = true) := by
  dsimp only
  rw [queryCut_between_iff, queryCut_between_iff,
    GenInterval.mem_toSet_iff, GenInterval.mem_toSet_iff]
  simp [le_of_lt hbc]

end GeneralBorders

private theorem cutLeft_eq_cutRight_of_ne {K : Type*} [LinearOrder K] {k x : K} (hne : x ≠ k) :
    cutLeft k x = cutRight k x := by
  simp only [cutLeft, cutRight]
  by_cases h : k < x
  · simp [h, le_of_lt h]
  · have hnotle : ¬ k ≤ x := fun hle => h (lt_of_le_of_ne hle hne.symm)
    simp [h, hnotle]

/-! ## Section 2: Full Dynamic Set-Valued Zipping Segment Tree -/

section SetZipSegTreeSection

/-- An interval tagged with a unique identifier `id : ι`. -/
@[ext] structure IdSegment (α ι : Type*) where
  /-- Unique segment identifier. -/
  id : ι
  /-- Underlying general interval. -/
  interval : GenInterval α
  deriving DecidableEq

/-- Lower border key of an identified segment. -/
@[expose] def IdSegment.lowerKey {α ι : Type*} (s : IdSegment α ι) :
    BorderKey α ι :=
  s.interval.lowerKey s.id

/-- Upper border key of an identified segment. -/
@[expose] def IdSegment.upperKey {α ι : Type*} (s : IdSegment α ι) :
    BorderKey α ι :=
  s.interval.upperKey s.id

/-- Set of all lower and upper border keys of a finite family of segments. -/
@[expose] def segmentBorderKeys {α ι : Type*} [LinearOrder α] [LinearOrder ι]
    (segs : Finset (IdSegment α ι)) : Finset (BorderKey α ι) :=
  segs.biUnion (fun s => {s.lowerKey, s.upperKey})

/-- Full dynamic set-valued zipping segment tree state (`main.tex:480-810`). -/
@[ext] structure SetZipSegTree (α ι : Type*) where
  /-- Currently stored identified intervals. -/
  segments : Finset (IdSegment α ι)
  /-- Underlying edge-annotated zip tree over general interval border keys. -/
  tree : ZipSegTree (BorderKey α ι) (Finset ι)

/-- Complete invariant for a dynamic set-valued zipping segment tree:
valid nonempty intervals with unique IDs, `BSTOrdered`, `ZipRankValid`, `PathDisjoint`,
exact border-key set, bounded annotation domain, and exact cut-level stabbing semantics
(implying the exact-once weak segment tree property for every query point). -/
@[expose] def ValidSetZST {α ι : Type*} [LinearOrder α] [LinearOrder ι]
    (s : SetZipSegTree α ι) : Prop :=
  (∀ seg ∈ s.segments, seg.interval.NonemptyOrder) ∧
  (∀ s₁ ∈ s.segments, ∀ s₂ ∈ s.segments, s₁.id = s₂.id → s₁ = s₂) ∧
  s.tree.BSTOrdered ∧
  s.tree.ZipRankValid ∧
  s.tree.PathDisjoint ∧
  s.tree.keys = segmentBorderKeys s.segments ∧
  s.tree.subtreeAnns ⊆ s.segments.image IdSegment.id ∧
  (∀ c : BorderKey α ι → Bool, IsCut c →
    querySet c s.tree =
      (s.segments.filter (fun seg => c seg.lowerKey = false ∧ c seg.upperKey = true)).image
        IdSegment.id)

namespace SetZipSegTree

variable {α ι : Type*} [LinearOrder α] [LinearOrder ι]

/-- Empty set-valued zipping segment tree. -/
@[expose] def empty : SetZipSegTree α ι := ⟨∅, .nil⟩

/-- Insert a new segment `seg` with border node ranks `rLo`, `rHi` (`main.tex:666-672`). -/
@[expose] def insertSegment (seg : IdSegment α ι) (rLo rHi : ℕ)
    (s : SetZipSegTree α ι) : SetZipSegTree α ι :=
  let t1 := insertNodeAlg ∅ (· ∪ ·) seg.lowerKey rLo s.tree
  let t2 := insertNodeAlg ∅ (· ∪ ·) seg.upperKey rHi t1
  let t3 := annotateRangeAlg (· ∪ ·) seg.lowerKey seg.upperKey {seg.id} t2
  ⟨insert seg s.segments, t3⟩

/-- Delete an existing segment `seg` (`main.tex:702-706`): calls `deleteItem seg.id` and
then removes both border nodes via `deleteNodeAlg` (Algorithm 2). -/
@[expose] def deleteSegment (seg : IdSegment α ι)
    (s : SetZipSegTree α ι) : SetZipSegTree α ι :=
  let t1 := deleteItem seg.id s.tree
  let t2 := (deleteNodeAlg ∅ (· ∪ ·) seg.lowerKey t1).1
  let t3 := (deleteNodeAlg ∅ (· ∪ ·) seg.upperKey t2).1
  ⟨s.segments.erase seg, t3⟩

/-- Move an interval (`main.tex:967-968`): delete `oldSeg` and re-insert `newSeg`. -/
@[expose] def moveSegment (oldSeg newSeg : IdSegment α ι) (rLo rHi : ℕ)
    (s : SetZipSegTree α ι) : SetZipSegTree α ι :=
  insertSegment newSeg rLo rHi (deleteSegment oldSeg s)

/-- Stabbing query for point `q : α` (`main.tex:358-359`, `485-490`, `1052-1055`). -/
@[expose] def stabbingQuery (q : α) (s : SetZipSegTree α ι) : Finset ι :=
  querySet (queryCut q) s.tree

/-- The empty zipping segment tree is valid. -/
theorem valid_empty : ValidSetZST (empty : SetZipSegTree α ι) := by
  refine ⟨by simp [empty], by simp [empty], trivial, trivial, trivial, ?_, ?_, ?_⟩
  · simp [empty, segmentBorderKeys]
  · simp [empty]
  · intro c _; simp [empty]

/-- **Stabbing Query Correctness & Exact-Once Weak Segment Tree Property (`main.tex:485-490`,
`1050-1055`)**: for any valid `SetZipSegTree` and any query point `q : α`:
1. `stabbingQuery q s` returns the exact set of IDs of stored intervals containing `q`;
2. every stored interval containing `q` appears on **exactly one** edge along `q`'s search path;
3. every identifier not belonging to a stored interval containing `q` appears on **zero** edges
   along `q`'s search path. -/
theorem stabbingQuery_correct {s : SetZipSegTree α ι} (hs : ValidSetZST s) (q : α) :
    stabbingQuery q s =
      (s.segments.filter (fun seg => q ∈ seg.interval.toSet)).image IdSegment.id ∧
    (∀ seg ∈ s.segments, q ∈ seg.interval.toSet →
      queryCount seg.id (queryCut q) s.tree = 1) ∧
    (∀ i, i ∉ stabbingQuery q s → queryCount i (queryCut q) s.tree = 0) := by
  rcases hs with ⟨_, _, _, _, hpd, _, _, hcut⟩
  have hq : stabbingQuery q s =
      (s.segments.filter (fun seg => q ∈ seg.interval.toSet)).image IdSegment.id := by
    rw [stabbingQuery, hcut (queryCut q) (isCut_queryCut q)]
    congr 1
    ext seg
    simp only [Finset.mem_filter, IdSegment.lowerKey, IdSegment.upperKey, queryCut_between_iff]
  refine ⟨hq, ?_, ?_⟩
  · intro seg hseg hqseg
    rw [hpd.queryCount_eq_one_iff]
    change seg.id ∈ stabbingQuery q s
    rw [hq]
    exact Finset.mem_image.mpr ⟨seg, Finset.mem_filter.mpr ⟨hseg, hqseg⟩, rfl⟩
  · intro i hi
    exact (queryCount_eq_zero_iff i (queryCut q)).mpr hi

private theorem borderKey_notMem_of_id_fresh {segs : Finset (IdSegment α ι)}
    {k : BorderKey α ι} (hfresh : ∀ seg ∈ segs, seg.id ≠ k.id) :
    k ∉ segmentBorderKeys segs := by
  intro hmem
  simp only [segmentBorderKeys, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with ⟨seg, hseg, heq | heq⟩
  · exact hfresh seg hseg (congrArg BorderKey.id heq).symm
  · exact hfresh seg hseg (congrArg BorderKey.id heq).symm

/-- **Segment Insertion Correctness (`main.tex:662-698`)**: inserting a valid segment with a
fresh ID preserves `ValidSetZST`. -/
theorem insertSegment_valid {s : SetZipSegTree α ι} (hs : ValidSetZST s)
    {seg : IdSegment α ι} (hne : seg.interval.NonemptyOrder)
    (hfresh : ∀ seg' ∈ s.segments, seg'.id ≠ seg.id) (rLo rHi : ℕ) :
    ValidSetZST (insertSegment seg rLo rHi s) := by
  rcases hs with ⟨hnonempty, huniq, ho, hz, hpd, hkeys, hsub, hcut⟩
  have hlt : seg.lowerKey < seg.upperKey :=
    (GenInterval.lowerKey_lt_upperKey_iff seg.interval seg.id).mpr hne
  have hlo_not : seg.lowerKey ∉ s.tree.keys := by
    rw [hkeys]
    exact borderKey_notMem_of_id_fresh hfresh
  have hhi_not0 : seg.upperKey ∉ s.tree.keys := by
    rw [hkeys]
    exact borderKey_notMem_of_id_fresh hfresh
  let t1 := insertNodeAlg ∅ (· ∪ ·) seg.lowerKey rLo s.tree
  have ho1 : t1.BSTOrdered := bstOrdered_insertNodeAlg ∅ (· ∪ ·) seg.lowerKey rLo ho hlo_not
  have hz1 : t1.ZipRankValid := zipRankValid_insertNodeAlg ∅ (· ∪ ·) seg.lowerKey rLo hz hlo_not
  have hpd1 := pathDisjoint_insertNodeAlg seg.lowerKey rLo hlo_not hpd
  have hkeys1 : t1.keys = insert seg.lowerKey s.tree.keys :=
    keys_insertNodeAlg ∅ (· ∪ ·) seg.lowerKey rLo hlo_not
  have hhi_not1 : seg.upperKey ∉ t1.keys := by
    rw [hkeys1, Finset.mem_insert]
    rintro (heq | hmem)
    · exact ne_of_gt hlt heq
    · exact hhi_not0 hmem
  let t2 := insertNodeAlg ∅ (· ∪ ·) seg.upperKey rHi t1
  have ho2 : t2.BSTOrdered := bstOrdered_insertNodeAlg ∅ (· ∪ ·) seg.upperKey rHi ho1 hhi_not1
  have hz2 : t2.ZipRankValid := zipRankValid_insertNodeAlg ∅ (· ∪ ·) seg.upperKey rHi hz1 hhi_not1
  have hpd2 := pathDisjoint_insertNodeAlg seg.upperKey rHi hhi_not1 hpd1.1
  have hkeys2 : t2.keys = insert seg.upperKey (insert seg.lowerKey s.tree.keys) := by
    rw [keys_insertNodeAlg ∅ (· ∪ ·) seg.upperKey rHi hhi_not1, hkeys1]
  have hid_not2 : seg.id ∉ subtreeAnns t2 := by
    intro hmem
    have h1 := hsub (hpd1.2 (hpd2.2 hmem))
    rcases Finset.mem_image.mp h1 with ⟨seg', hseg', heq⟩
    exact hfresh seg' hseg' heq
  have hpd3 := pathDisjoint_annotateRangeAlg seg.lowerKey seg.upperKey seg.id hpd2.1 hid_not2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [insertSegment]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hne
    · exact hnonempty x hx
  · dsimp only [insertSegment]
    intro s₁ hs₁ s₂ hs₂ hid
    rcases Finset.mem_insert.mp hs₁ with rfl | h1 <;>
      rcases Finset.mem_insert.mp hs₂ with rfl | h2
    · rfl
    · exact (hfresh s₂ h2 hid.symm).elim
    · exact (hfresh s₁ h1 hid).elim
    · exact huniq s₁ h1 s₂ h2 hid
  · exact bstOrdered_annotateRangeAlg (· ∪ ·) seg.lowerKey seg.upperKey {seg.id} ho2
  · exact zipRankValid_annotateRangeAlg (· ∪ ·) seg.lowerKey seg.upperKey {seg.id} hz2
  · exact hpd3.1
  · dsimp only [insertSegment]
    rw [keys_annotateRangeAlg, hkeys2, hkeys]
    ext k
    simp only [segmentBorderKeys, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | ⟨a, ha, hka⟩)
      · exact ⟨seg, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨seg, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨a, Or.inr ha, hka⟩
    · rintro ⟨a, rfl | ha, rfl | rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨a, ha, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨a, ha, Or.inr rfl⟩)
  · dsimp only [insertSegment]
    intro x hx
    rcases Finset.mem_insert.mp (hpd3.2 hx) with rfl | hx'
    · exact Finset.mem_image.mpr ⟨seg, Finset.mem_insert_self _ _, rfl⟩
    · have := hsub (hpd1.2 (hpd2.2 hx'))
      rcases Finset.mem_image.mp this with ⟨seg', hseg', rfl⟩
      exact Finset.mem_image.mpr ⟨seg', Finset.mem_insert_of_mem hseg', rfl⟩
  · intro c hc
    dsimp only [insertSegment]
    have hq1 : querySet c t1 = querySet c s.tree :=
      queryFold_insertNodeAlg (∅ : Finset ι) (· ∪ ·) Finset.union_assoc Finset.empty_union
        seg.lowerKey rLo hlo_not hc
    have hq2 : querySet c t2 = querySet c t1 :=
      queryFold_insertNodeAlg (∅ : Finset ι) (· ∪ ·) Finset.union_assoc Finset.empty_union
        seg.upperKey rHi hhi_not1 hc
    have hlo_in2 : seg.lowerKey ∈ t2.keys := by rw [hkeys2]; simp
    have hhi_in2 : seg.upperKey ∈ t2.keys := by rw [hkeys2]; simp
    have hq3 : querySet c (annotateRangeAlg (· ∪ ·) seg.lowerKey seg.upperKey {seg.id} t2) =
        if c seg.lowerKey = false ∧ c seg.upperKey = true then {seg.id} ∪ querySet c t2
        else querySet c t2 :=
      queryFold_annotateRangeAlg (∅ : Finset ι) (· ∪ ·) Finset.union_assoc Finset.union_comm
        hlt {seg.id} ho2 hlo_in2 hhi_in2 hc
    rw [hq3, hq2, hq1, hcut c hc]
    by_cases hcab : c seg.lowerKey = false ∧ c seg.upperKey = true
    · simp only [hcab, and_self, ↓reduceIte, Finset.filter_insert, Finset.image_insert,
        Finset.singleton_union]
    · simp only [hcab, ↓reduceIte, Finset.filter_insert]

/-- **Segment Deletion Correctness (`main.tex:700-810`)**: deleting an active segment via
`deleteItem` followed by two Algorithm 2 (`deleteNodeAlg`) calls preserves `ValidSetZST`. -/
theorem deleteSegment_valid {s : SetZipSegTree α ι} (hs : ValidSetZST s)
    {seg : IdSegment α ι} (hseg : seg ∈ s.segments) :
    ValidSetZST (deleteSegment seg s) := by
  rcases hs with ⟨hnonempty, huniq, ho, hz, hpd, hkeys, hsub, hcut⟩
  let t1 := deleteItem seg.id s.tree
  have ho1 : t1.BSTOrdered := (bstOrdered_mapAnn _ s.tree).mpr ho
  have hz1 : t1.ZipRankValid := (zipRankValid_mapAnn _ s.tree).mpr hz
  have hpd1 : t1.PathDisjoint := pathDisjoint_deleteItem seg.id hpd
  have hkeys1 : t1.keys = s.tree.keys := keys_mapAnn _ s.tree
  have hcut1 : ∀ c : BorderKey α ι → Bool, IsCut c →
      querySet c t1 =
        ((s.segments.erase seg).filter
          (fun seg' => c seg'.lowerKey = false ∧ c seg'.upperKey = true)).image IdSegment.id := by
    intro c hc
    rw [querySet_deleteItem, hcut c hc]
    ext i
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hne, seg', ⟨hs', hcb⟩, rfl⟩
      exact ⟨seg', ⟨⟨fun heq => hne (congrArg IdSegment.id heq), hs'⟩, hcb⟩, rfl⟩
    · rintro ⟨seg', ⟨⟨hne, hs'⟩, hcb⟩, rfl⟩
      exact ⟨fun hid => hne (huniq seg' hs' seg hseg hid), seg', ⟨hs', hcb⟩, rfl⟩
  have hleft1 : leftmostAnn (∅ : Finset ι) (· ∪ ·) t1 = ∅ := by
    change querySet (fun _ => true) t1 = ∅
    rw [hcut1 (fun _ => true) isCut_const_true]
    simp
  have hready1 : DeleteReady ∅ (· ∪ ·) seg.lowerKey t1 := by
    refine deleteReady_set_of_querySet_eq ho1 hpd1 seg.lowerKey ?_
    rw [hcut1 _ (isCut_cutLeft _), hcut1 _ (isCut_cutRight _)]
    congr 1
    ext seg'
    simp only [Finset.mem_filter, Finset.mem_erase]
    refine ⟨?_, ?_⟩ <;> rintro ⟨⟨hne, hs'⟩, h1, h2⟩
    · have hidne : seg'.id ≠ seg.id := fun hid => hne (huniq seg' hs' seg hseg hid)
      have hne1 : seg'.lowerKey ≠ seg.lowerKey := fun h => hidne (congrArg BorderKey.id h)
      have hne2 : seg'.upperKey ≠ seg.lowerKey := fun h => hidne (congrArg BorderKey.id h)
      rw [cutLeft_eq_cutRight_of_ne hne1] at h1
      rw [cutLeft_eq_cutRight_of_ne hne2] at h2
      exact ⟨⟨hne, hs'⟩, h1, h2⟩
    · have hidne : seg'.id ≠ seg.id := fun hid => hne (huniq seg' hs' seg hseg hid)
      have hne1 : seg'.lowerKey ≠ seg.lowerKey := fun h => hidne (congrArg BorderKey.id h)
      have hne2 : seg'.upperKey ≠ seg.lowerKey := fun h => hidne (congrArg BorderKey.id h)
      rw [← cutLeft_eq_cutRight_of_ne hne1] at h1
      rw [← cutLeft_eq_cutRight_of_ne hne2] at h2
      exact ⟨⟨hne, hs'⟩, h1, h2⟩
  let res2 := deleteNodeAlg ∅ (· ∪ ·) seg.lowerKey t1
  have hsnd2 : res2.2 = ∅ :=
    deleteNodeAlg_snd_eq_of_leftmostAnn (∅ : Finset ι) (· ∪ ·) Finset.union_empty
      seg.lowerKey hleft1
  have ho2 : res2.1.BSTOrdered := bstOrdered_deleteNodeAlg ∅ (· ∪ ·) seg.lowerKey ho1
  have hz2 : res2.1.ZipRankValid := zipRankValid_deleteNodeAlg ∅ (· ∪ ·) seg.lowerKey ho1 hz1
  have hpd2 := pathDisjoint_deleteNodeAlg seg.lowerKey hpd1
  have hcut2 : ∀ c : BorderKey α ι → Bool, IsCut c →
      querySet c res2.1 =
        ((s.segments.erase seg).filter
          (fun seg' => c seg'.lowerKey = false ∧ c seg'.upperKey = true)).image IdSegment.id := by
    intro c hc
    have hq := queryFold_deleteNodeAlg ∅ (· ∪ ·) Finset.union_assoc Finset.empty_union
      seg.lowerKey ho1 hready1 hc
    change res2.2 ∪ querySet c res2.1 = querySet c t1 at hq
    rw [hsnd2, Finset.empty_union] at hq
    rw [hq, hcut1 c hc]
  have hleft2 : leftmostAnn (∅ : Finset ι) (· ∪ ·) res2.1 = ∅ := by
    change querySet (fun _ => true) res2.1 = ∅
    rw [hcut2 (fun _ => true) isCut_const_true]
    simp
  have hready2 : DeleteReady ∅ (· ∪ ·) seg.upperKey res2.1 := by
    refine deleteReady_set_of_querySet_eq ho2 hpd2.1 seg.upperKey ?_
    rw [hcut2 _ (isCut_cutLeft _), hcut2 _ (isCut_cutRight _)]
    congr 1
    ext seg'
    simp only [Finset.mem_filter, Finset.mem_erase]
    refine ⟨?_, ?_⟩ <;> rintro ⟨⟨hne, hs'⟩, h1, h2⟩
    · have hidne : seg'.id ≠ seg.id := fun hid => hne (huniq seg' hs' seg hseg hid)
      have hne1 : seg'.lowerKey ≠ seg.upperKey := fun h => hidne (congrArg BorderKey.id h)
      have hne2 : seg'.upperKey ≠ seg.upperKey := fun h => hidne (congrArg BorderKey.id h)
      rw [cutLeft_eq_cutRight_of_ne hne1] at h1
      rw [cutLeft_eq_cutRight_of_ne hne2] at h2
      exact ⟨⟨hne, hs'⟩, h1, h2⟩
    · have hidne : seg'.id ≠ seg.id := fun hid => hne (huniq seg' hs' seg hseg hid)
      have hne1 : seg'.lowerKey ≠ seg.upperKey := fun h => hidne (congrArg BorderKey.id h)
      have hne2 : seg'.upperKey ≠ seg.upperKey := fun h => hidne (congrArg BorderKey.id h)
      rw [← cutLeft_eq_cutRight_of_ne hne1] at h1
      rw [← cutLeft_eq_cutRight_of_ne hne2] at h2
      exact ⟨⟨hne, hs'⟩, h1, h2⟩
  let res3 := deleteNodeAlg ∅ (· ∪ ·) seg.upperKey res2.1
  have hsnd3 : res3.2 = ∅ :=
    deleteNodeAlg_snd_eq_of_leftmostAnn (∅ : Finset ι) (· ∪ ·) Finset.union_empty
      seg.upperKey hleft2
  have hpd3 := pathDisjoint_deleteNodeAlg seg.upperKey hpd2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; exact hnonempty x (Finset.mem_of_mem_erase hx)
  · intro s₁ hs₁ s₂ hs₂ hid
    exact huniq s₁ (Finset.mem_of_mem_erase hs₁) s₂ (Finset.mem_of_mem_erase hs₂) hid
  · exact bstOrdered_deleteNodeAlg ∅ (· ∪ ·) seg.upperKey ho2
  · exact zipRankValid_deleteNodeAlg ∅ (· ∪ ·) seg.upperKey ho2 hz2
  · exact hpd3.1
  · dsimp only [deleteSegment]
    rw [keys_deleteNodeAlg ∅ (· ∪ ·) seg.upperKey ho2,
      keys_deleteNodeAlg ∅ (· ∪ ·) seg.lowerKey ho1, hkeys1, hkeys]
    ext k
    simp only [Finset.mem_erase, segmentBorderKeys, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hhi, hlo, seg', hs', hk⟩
      have hne : seg' ≠ seg := by
        rintro rfl
        rcases hk with rfl | rfl
        · exact hlo rfl
        · exact hhi rfl
      exact ⟨seg', ⟨hne, hs'⟩, hk⟩
    · rintro ⟨seg', ⟨hne, hs'⟩, hk⟩
      have hidne : seg'.id ≠ seg.id := fun hid => hne (huniq seg' hs' seg hseg hid)
      refine ⟨?_, ?_, seg', hs', hk⟩
      · rcases hk with rfl | rfl <;> exact fun h => hidne (congrArg BorderKey.id h)
      · rcases hk with rfl | rfl <;> exact fun h => hidne (congrArg BorderKey.id h)
  · dsimp only [deleteSegment]
    intro x hx
    have hx2 : x ∈ subtreeAnns res2.1 := hpd3.2.2 (Finset.mem_union_right _ hx)
    have hx1 : x ∈ subtreeAnns t1 := hpd2.2.2 (Finset.mem_union_right _ hx2)
    rw [subtreeAnns_deleteItem] at hx1
    rcases Finset.mem_erase.mp hx1 with ⟨hne, hx0⟩
    rcases Finset.mem_image.mp (hsub hx0) with ⟨seg', hs', rfl⟩
    exact Finset.mem_image.mpr
      ⟨seg', Finset.mem_erase.mpr ⟨fun heq => hne (congrArg IdSegment.id heq), hs'⟩, rfl⟩
  · intro c hc
    dsimp only [deleteSegment]
    have hq := queryFold_deleteNodeAlg ∅ (· ∪ ·) Finset.union_assoc Finset.empty_union
      seg.upperKey ho2 hready2 hc
    change res3.2 ∪ querySet c res3.1 = querySet c res2.1 at hq
    rw [hsnd3, Finset.empty_union] at hq
    rw [hq, hcut2 c hc]

/-- **Segment Move Correctness (`main.tex:967-968`)**: deleting `oldSeg` and inserting
`newSeg` (which may reuse `oldSeg.id` or use a fresh ID) preserves `ValidSetZST`. -/
theorem moveSegment_valid {s : SetZipSegTree α ι} (hs : ValidSetZST s)
    {oldSeg newSeg : IdSegment α ι} (hold : oldSeg ∈ s.segments)
    (hne : newSeg.interval.NonemptyOrder)
    (hfresh : ∀ seg' ∈ s.segments.erase oldSeg, seg'.id ≠ newSeg.id) (rLo rHi : ℕ) :
    ValidSetZST (moveSegment oldSeg newSeg rLo rHi s) :=
  insertSegment_valid (deleteSegment_valid hs hold) hne hfresh rLo rHi

end SetZipSegTree

end SetZipSegTreeSection

/-! ## Section 3: Appendix B — Numeric / Vector-Valued Zipping Segment Trees -/

section NumericZipSegTreeSection

/-- A weighted general interval with unique identifier `id : ι` and additive weight `weight : M`
(Appendix B, `main.tex:1057-1076`). -/
@[ext] structure WeightedSegment (α ι M : Type*) where
  /-- Unique segment identifier. -/
  id : ι
  /-- Underlying general interval. -/
  interval : GenInterval α
  /-- Weight (e.g., real scalar or vector `Fin k → ℝ`). -/
  weight : M
  deriving DecidableEq

/-- Lower border key of a weighted segment. -/
@[expose] def WeightedSegment.lowerKey {α ι M : Type*}
    (s : WeightedSegment α ι M) : BorderKey α ι :=
  s.interval.lowerKey s.id

/-- Upper border key of a weighted segment. -/
@[expose] def WeightedSegment.upperKey {α ι M : Type*}
    (s : WeightedSegment α ι M) : BorderKey α ι :=
  s.interval.upperKey s.id

/-- Set of all border keys of a finite family of weighted segments. -/
@[expose] def weightedBorderKeys {α ι M : Type*} [LinearOrder α] [LinearOrder ι]
    (segs : Finset (WeightedSegment α ι M)) : Finset (BorderKey α ι) :=
  segs.biUnion (fun s => {s.lowerKey, s.upperKey})

/-- Dynamic numeric / vector-valued zipping segment tree over an abelian group `M`
(Appendix B, `main.tex:1057-1076`). -/
@[ext] structure NumericZipSegTree (α ι M : Type*) where
  /-- Currently stored weighted intervals. -/
  segments : Finset (WeightedSegment α ι M)
  /-- Underlying edge-annotated zip tree with weights in `M`. -/
  tree : ZipSegTree (BorderKey α ι) M

/-- Complete invariant for a numeric / vector-valued zipping segment tree (Appendix B). -/
@[expose] def ValidNumericZST {α ι M : Type*} [LinearOrder α] [LinearOrder ι] [AddCommGroup M]
    (s : NumericZipSegTree α ι M) : Prop :=
  (∀ seg ∈ s.segments, seg.interval.NonemptyOrder) ∧
  (∀ s₁ ∈ s.segments, ∀ s₂ ∈ s.segments, s₁.id = s₂.id → s₁ = s₂) ∧
  s.tree.BSTOrdered ∧
  s.tree.ZipRankValid ∧
  s.tree.keys = weightedBorderKeys s.segments ∧
  (∀ c : BorderKey α ι → Bool, IsCut c →
    querySum c s.tree =
      ∑ seg ∈ s.segments.filter (fun seg => c seg.lowerKey = false ∧ c seg.upperKey = true),
        seg.weight)

namespace NumericZipSegTree

variable {α ι M : Type*} [LinearOrder α] [LinearOrder ι] [AddCommGroup M]

/-- Empty numeric zipping segment tree. -/
@[expose] def empty : NumericZipSegTree α ι M := ⟨∅, .nil⟩

/-- Insert a weighted segment `seg` with border node ranks `rLo`, `rHi` (`main.tex:1065-1067`). -/
@[expose] def insertWeightedSegment [DecidableEq M] (seg : WeightedSegment α ι M) (rLo rHi : ℕ)
    (s : NumericZipSegTree α ι M) : NumericZipSegTree α ι M :=
  let t1 := insertNodeAlg 0 (· + ·) seg.lowerKey rLo s.tree
  let t2 := insertNodeAlg 0 (· + ·) seg.upperKey rHi t1
  let t3 := annotateRangeAlg (· + ·) seg.lowerKey seg.upperKey seg.weight t2
  ⟨insert seg s.segments, t3⟩

/-- Delete an existing weighted segment `seg` via Appendix B cancellation (`main.tex:1071-1076`):
first annotate the path between `seg.lowerKey` and `seg.upperKey` with `-seg.weight` to cancel
the segment's contribution on all paths, then zip out both border nodes. -/
@[expose] def deleteWeightedSegment [DecidableEq M] (seg : WeightedSegment α ι M)
    (s : NumericZipSegTree α ι M) : NumericZipSegTree α ι M :=
  let t1 := annotateRangeAlg (· + ·) seg.lowerKey seg.upperKey (-seg.weight) s.tree
  let t2 := (deleteNodeAlg 0 (· + ·) seg.lowerKey t1).1
  let t3 := (deleteNodeAlg 0 (· + ·) seg.upperKey t2).1
  ⟨s.segments.erase seg, t3⟩

/-- Aggregate stabbing query returning the summed weights of all intervals containing `q`
(Appendix B, `main.tex:1060-1062`). -/
@[expose] def aggregateQuery (q : α) (s : NumericZipSegTree α ι M) : M :=
  querySum (queryCut q) s.tree

/-- The empty numeric zipping segment tree is valid. -/
theorem valid_empty : ValidNumericZST (empty : NumericZipSegTree α ι M) := by
  refine ⟨by simp [empty], by simp [empty], trivial, trivial, ?_, ?_⟩
  · simp [empty, weightedBorderKeys]
  · intro c _; simp [empty, querySum]

/-- **Appendix B Aggregate Query Correctness (`main.tex:1059-1067`)**: `aggregateQuery q s`
returns the exact sum of weights of all active intervals containing `q`. -/
theorem aggregateQuery_correct {s : NumericZipSegTree α ι M} (hs : ValidNumericZST s) (q : α) :
    aggregateQuery q s =
      ∑ seg ∈ s.segments.filter (fun seg => q ∈ seg.interval.toSet), seg.weight := by
  rcases hs with ⟨_, _, _, _, _, hcut⟩
  rw [aggregateQuery, hcut (queryCut q) (isCut_queryCut q)]
  congr 1
  ext seg
  simp only [Finset.mem_filter, WeightedSegment.lowerKey, WeightedSegment.upperKey,
    queryCut_between_iff]

omit [AddCommGroup M] in
private theorem weightedBorderKey_notMem_of_id_fresh {segs : Finset (WeightedSegment α ι M)}
    {k : BorderKey α ι} (hfresh : ∀ seg ∈ segs, seg.id ≠ k.id) :
    k ∉ weightedBorderKeys segs := by
  intro hmem
  simp only [weightedBorderKeys, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton] at hmem
  rcases hmem with ⟨seg, hseg, heq | heq⟩
  · exact hfresh seg hseg (congrArg BorderKey.id heq).symm
  · exact hfresh seg hseg (congrArg BorderKey.id heq).symm

/-- **Appendix B Weighted Insertion Correctness (`main.tex:1065-1067`)**: inserting a weighted
segment preserves `ValidNumericZST`. -/
theorem insertWeightedSegment_valid [DecidableEq M] {s : NumericZipSegTree α ι M}
    (hs : ValidNumericZST s) {seg : WeightedSegment α ι M}
    (hne : seg.interval.NonemptyOrder)
    (hfresh : ∀ seg' ∈ s.segments, seg'.id ≠ seg.id) (rLo rHi : ℕ) :
    ValidNumericZST (insertWeightedSegment seg rLo rHi s) := by
  rcases hs with ⟨hnonempty, huniq, ho, hz, hkeys, hcut⟩
  have hlt : seg.lowerKey < seg.upperKey :=
    (GenInterval.lowerKey_lt_upperKey_iff seg.interval seg.id).mpr hne
  have hseg_not : seg ∉ s.segments := fun hm => hfresh seg hm rfl
  have hlo_not : seg.lowerKey ∉ s.tree.keys := by
    rw [hkeys]; exact weightedBorderKey_notMem_of_id_fresh hfresh
  have hhi_not0 : seg.upperKey ∉ s.tree.keys := by
    rw [hkeys]; exact weightedBorderKey_notMem_of_id_fresh hfresh
  let t1 := insertNodeAlg 0 (· + ·) seg.lowerKey rLo s.tree
  have ho1 : t1.BSTOrdered := bstOrdered_insertNodeAlg 0 (· + ·) seg.lowerKey rLo ho hlo_not
  have hz1 : t1.ZipRankValid := zipRankValid_insertNodeAlg 0 (· + ·) seg.lowerKey rLo hz hlo_not
  have hkeys1 : t1.keys = insert seg.lowerKey s.tree.keys :=
    keys_insertNodeAlg 0 (· + ·) seg.lowerKey rLo hlo_not
  have hhi_not1 : seg.upperKey ∉ t1.keys := by
    rw [hkeys1, Finset.mem_insert]
    rintro (heq | hmem)
    · exact ne_of_gt hlt heq
    · exact hhi_not0 hmem
  let t2 := insertNodeAlg 0 (· + ·) seg.upperKey rHi t1
  have ho2 : t2.BSTOrdered := bstOrdered_insertNodeAlg 0 (· + ·) seg.upperKey rHi ho1 hhi_not1
  have hz2 : t2.ZipRankValid := zipRankValid_insertNodeAlg 0 (· + ·) seg.upperKey rHi hz1 hhi_not1
  have hkeys2 : t2.keys = insert seg.upperKey (insert seg.lowerKey s.tree.keys) := by
    rw [keys_insertNodeAlg 0 (· + ·) seg.upperKey rHi hhi_not1, hkeys1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [insertWeightedSegment]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hne
    · exact hnonempty x hx
  · dsimp only [insertWeightedSegment]
    intro s₁ hs₁ s₂ hs₂ hid
    rcases Finset.mem_insert.mp hs₁ with rfl | h1 <;>
      rcases Finset.mem_insert.mp hs₂ with rfl | h2
    · rfl
    · exact (hfresh s₂ h2 hid.symm).elim
    · exact (hfresh s₁ h1 hid).elim
    · exact huniq s₁ h1 s₂ h2 hid
  · exact bstOrdered_annotateRangeAlg (· + ·) seg.lowerKey seg.upperKey seg.weight ho2
  · exact zipRankValid_annotateRangeAlg (· + ·) seg.lowerKey seg.upperKey seg.weight hz2
  · dsimp only [insertWeightedSegment]
    rw [keys_annotateRangeAlg, hkeys2, hkeys]
    ext k
    simp only [weightedBorderKeys, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | ⟨a, ha, hka⟩)
      · exact ⟨seg, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨seg, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨a, Or.inr ha, hka⟩
    · rintro ⟨a, rfl | ha, rfl | rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨a, ha, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨a, ha, Or.inr rfl⟩)
  · intro c hc
    dsimp only [insertWeightedSegment]
    have hq1 : querySum c t1 = querySum c s.tree :=
      queryFold_insertNodeAlg 0 (· + ·) add_assoc zero_add seg.lowerKey rLo hlo_not hc
    have hq2 : querySum c t2 = querySum c t1 :=
      queryFold_insertNodeAlg 0 (· + ·) add_assoc zero_add seg.upperKey rHi hhi_not1 hc
    have hlo_in2 : seg.lowerKey ∈ t2.keys := by rw [hkeys2]; simp
    have hhi_in2 : seg.upperKey ∈ t2.keys := by rw [hkeys2]; simp
    have hq3 : querySum c (annotateRangeAlg (· + ·) seg.lowerKey seg.upperKey seg.weight t2) =
        if c seg.lowerKey = false ∧ c seg.upperKey = true then seg.weight + querySum c t2
        else querySum c t2 :=
      queryFold_annotateRangeAlg 0 (· + ·) add_assoc add_comm
        hlt seg.weight ho2 hlo_in2 hhi_in2 hc
    rw [hq3, hq2, hq1, hcut c hc]
    by_cases hcab : c seg.lowerKey = false ∧ c seg.upperKey = true
    · have hnotf : seg ∉ s.segments.filter
          (fun x => c x.lowerKey = false ∧ c x.upperKey = true) :=
        fun hm => hseg_not (Finset.mem_filter.mp hm).1
      simp only [hcab, and_self, ↓reduceIte, Finset.filter_insert,
        Finset.sum_insert hnotf]
    · simp only [hcab, ↓reduceIte, Finset.filter_insert]

/-- **Appendix B Cancellation-Based Deletion Correctness (`main.tex:1069-1076`)**:
annotating `(seg.lowerKey, seg.upperKey)` with `-seg.weight` cancels the segment's contribution
across all queries even after arbitrary interleaved tree restructurings, establishes
`DeleteReady` at both borders, and preserves `ValidNumericZST`. -/
theorem deleteWeightedSegment_valid [DecidableEq M] {s : NumericZipSegTree α ι M}
    (hs : ValidNumericZST s) {seg : WeightedSegment α ι M} (hseg : seg ∈ s.segments) :
    ValidNumericZST (deleteWeightedSegment seg s) := by
  rcases hs with ⟨hnonempty, huniq, ho, hz, hkeys, hcut⟩
  have hlt : seg.lowerKey < seg.upperKey :=
    (GenInterval.lowerKey_lt_upperKey_iff seg.interval seg.id).mpr (hnonempty seg hseg)
  have hlo_in : seg.lowerKey ∈ s.tree.keys := by
    rw [hkeys]
    exact Finset.mem_biUnion.mpr ⟨seg, hseg, by simp⟩
  have hhi_in : seg.upperKey ∈ s.tree.keys := by
    rw [hkeys]
    exact Finset.mem_biUnion.mpr ⟨seg, hseg, by simp⟩
  let t1 := annotateRangeAlg (· + ·) seg.lowerKey seg.upperKey (-seg.weight) s.tree
  have ho1 : t1.BSTOrdered :=
    bstOrdered_annotateRangeAlg (· + ·) seg.lowerKey seg.upperKey (-seg.weight) ho
  have hz1 : t1.ZipRankValid :=
    zipRankValid_annotateRangeAlg (· + ·) seg.lowerKey seg.upperKey (-seg.weight) hz
  have hkeys1 : t1.keys = s.tree.keys := keys_annotateRangeAlg _ _ _ _ s.tree
  have hcut1 : ∀ c : BorderKey α ι → Bool, IsCut c →
      querySum c t1 =
        ∑ seg' ∈ (s.segments.erase seg).filter
          (fun seg' => c seg'.lowerKey = false ∧ c seg'.upperKey = true), seg'.weight := by
    intro c hc
    have hq := queryFold_annotateRangeAlg 0 (· + ·) add_assoc add_comm
      hlt (-seg.weight) ho hlo_in hhi_in hc
    change querySum c t1 =
      if c seg.lowerKey = false ∧ c seg.upperKey = true then -seg.weight + querySum c s.tree
      else querySum c s.tree at hq
    rw [hq, hcut c hc]
    by_cases hcab : c seg.lowerKey = false ∧ c seg.upperKey = true
    · have hmemf : seg ∈ s.segments.filter
          (fun seg' => c seg'.lowerKey = false ∧ c seg'.upperKey = true) :=
        Finset.mem_filter.mpr ⟨hseg, hcab⟩
      have hfilt : (s.segments.erase seg).filter
            (fun seg' => c seg'.lowerKey = false ∧ c seg'.upperKey = true) =
          (s.segments.filter
            (fun seg' => c seg'.lowerKey = false ∧ c seg'.upperKey = true)).erase seg := by
        ext x; simp [and_assoc]
      simp only [hcab, and_self, ↓reduceIte]
      rw [hfilt, ← Finset.add_sum_erase _ _ hmemf, neg_add_cancel_left]
    · have hfilt : (s.segments.erase seg).filter
            (fun seg' => c seg'.lowerKey = false ∧ c seg'.upperKey = true) =
          s.segments.filter
            (fun seg' => c seg'.lowerKey = false ∧ c seg'.upperKey = true) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hx⟩, hcx⟩; exact ⟨hx, hcx⟩
        · rintro ⟨hx, hcx⟩
          refine ⟨⟨?_, hx⟩, hcx⟩
          rintro rfl
          exact hcab hcx
      simp only [hcab, ↓reduceIte, hfilt]
  have hleft1 : leftmostAnn (0 : M) (· + ·) t1 = 0 := by
    change querySum (fun _ => true) t1 = 0
    rw [hcut1 (fun _ => true) isCut_const_true]
    simp
  have hready1 : DeleteReady 0 (· + ·) seg.lowerKey t1 := by
    refine deleteReady_add_of_querySum_eq ho1 seg.lowerKey ?_
    rw [hcut1 _ (isCut_cutLeft _), hcut1 _ (isCut_cutRight _)]
    congr 1
    ext seg'
    simp only [Finset.mem_filter, Finset.mem_erase]
    refine ⟨?_, ?_⟩ <;> rintro ⟨⟨hne, hs'⟩, h1, h2⟩
    · have hidne : seg'.id ≠ seg.id := fun hid => hne (huniq seg' hs' seg hseg hid)
      have hne1 : seg'.lowerKey ≠ seg.lowerKey := fun h => hidne (congrArg BorderKey.id h)
      have hne2 : seg'.upperKey ≠ seg.lowerKey := fun h => hidne (congrArg BorderKey.id h)
      rw [cutLeft_eq_cutRight_of_ne hne1] at h1
      rw [cutLeft_eq_cutRight_of_ne hne2] at h2
      exact ⟨⟨hne, hs'⟩, h1, h2⟩
    · have hidne : seg'.id ≠ seg.id := fun hid => hne (huniq seg' hs' seg hseg hid)
      have hne1 : seg'.lowerKey ≠ seg.lowerKey := fun h => hidne (congrArg BorderKey.id h)
      have hne2 : seg'.upperKey ≠ seg.lowerKey := fun h => hidne (congrArg BorderKey.id h)
      rw [← cutLeft_eq_cutRight_of_ne hne1] at h1
      rw [← cutLeft_eq_cutRight_of_ne hne2] at h2
      exact ⟨⟨hne, hs'⟩, h1, h2⟩
  let res2 := deleteNodeAlg 0 (· + ·) seg.lowerKey t1
  have hsnd2 : res2.2 = 0 :=
    deleteNodeAlg_snd_eq_of_leftmostAnn (0 : M) (· + ·) add_zero seg.lowerKey hleft1
  have ho2 : res2.1.BSTOrdered := bstOrdered_deleteNodeAlg 0 (· + ·) seg.lowerKey ho1
  have hz2 : res2.1.ZipRankValid := zipRankValid_deleteNodeAlg 0 (· + ·) seg.lowerKey ho1 hz1
  have hcut2 : ∀ c : BorderKey α ι → Bool, IsCut c →
      querySum c res2.1 =
        ∑ seg' ∈ (s.segments.erase seg).filter
          (fun seg' => c seg'.lowerKey = false ∧ c seg'.upperKey = true), seg'.weight := by
    intro c hc
    have hq := queryFold_deleteNodeAlg 0 (· + ·) add_assoc zero_add seg.lowerKey ho1 hready1 hc
    change res2.2 + querySum c res2.1 = querySum c t1 at hq
    rw [hsnd2, zero_add] at hq
    rw [hq, hcut1 c hc]
  have hleft2 : leftmostAnn (0 : M) (· + ·) res2.1 = 0 := by
    change querySum (fun _ => true) res2.1 = 0
    rw [hcut2 (fun _ => true) isCut_const_true]
    simp
  have hready2 : DeleteReady 0 (· + ·) seg.upperKey res2.1 := by
    refine deleteReady_add_of_querySum_eq ho2 seg.upperKey ?_
    rw [hcut2 _ (isCut_cutLeft _), hcut2 _ (isCut_cutRight _)]
    congr 1
    ext seg'
    simp only [Finset.mem_filter, Finset.mem_erase]
    refine ⟨?_, ?_⟩ <;> rintro ⟨⟨hne, hs'⟩, h1, h2⟩
    · have hidne : seg'.id ≠ seg.id := fun hid => hne (huniq seg' hs' seg hseg hid)
      have hne1 : seg'.lowerKey ≠ seg.upperKey := fun h => hidne (congrArg BorderKey.id h)
      have hne2 : seg'.upperKey ≠ seg.upperKey := fun h => hidne (congrArg BorderKey.id h)
      rw [cutLeft_eq_cutRight_of_ne hne1] at h1
      rw [cutLeft_eq_cutRight_of_ne hne2] at h2
      exact ⟨⟨hne, hs'⟩, h1, h2⟩
    · have hidne : seg'.id ≠ seg.id := fun hid => hne (huniq seg' hs' seg hseg hid)
      have hne1 : seg'.lowerKey ≠ seg.upperKey := fun h => hidne (congrArg BorderKey.id h)
      have hne2 : seg'.upperKey ≠ seg.upperKey := fun h => hidne (congrArg BorderKey.id h)
      rw [← cutLeft_eq_cutRight_of_ne hne1] at h1
      rw [← cutLeft_eq_cutRight_of_ne hne2] at h2
      exact ⟨⟨hne, hs'⟩, h1, h2⟩
  let res3 := deleteNodeAlg 0 (· + ·) seg.upperKey res2.1
  have hsnd3 : res3.2 = 0 :=
    deleteNodeAlg_snd_eq_of_leftmostAnn (0 : M) (· + ·) add_zero seg.upperKey hleft2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; exact hnonempty x (Finset.mem_of_mem_erase hx)
  · intro s₁ hs₁ s₂ hs₂ hid
    exact huniq s₁ (Finset.mem_of_mem_erase hs₁) s₂ (Finset.mem_of_mem_erase hs₂) hid
  · exact bstOrdered_deleteNodeAlg 0 (· + ·) seg.upperKey ho2
  · exact zipRankValid_deleteNodeAlg 0 (· + ·) seg.upperKey ho2 hz2
  · dsimp only [deleteWeightedSegment]
    rw [keys_deleteNodeAlg 0 (· + ·) seg.upperKey ho2,
      keys_deleteNodeAlg 0 (· + ·) seg.lowerKey ho1, hkeys1, hkeys]
    ext k
    simp only [Finset.mem_erase, weightedBorderKeys, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hhi, hlo, seg', hs', hk⟩
      have hne : seg' ≠ seg := by
        rintro rfl
        rcases hk with rfl | rfl
        · exact hlo rfl
        · exact hhi rfl
      exact ⟨seg', ⟨hne, hs'⟩, hk⟩
    · rintro ⟨seg', ⟨hne, hs'⟩, hk⟩
      have hidne : seg'.id ≠ seg.id := fun hid => hne (huniq seg' hs' seg hseg hid)
      refine ⟨?_, ?_, seg', hs', hk⟩
      · rcases hk with rfl | rfl <;> exact fun h => hidne (congrArg BorderKey.id h)
      · rcases hk with rfl | rfl <;> exact fun h => hidne (congrArg BorderKey.id h)
  · intro c hc
    dsimp only [deleteWeightedSegment]
    have hq := queryFold_deleteNodeAlg 0 (· + ·) add_assoc zero_add seg.upperKey ho2 hready2 hc
    change res3.2 + querySum c res3.1 = querySum c res2.1 at hq
    rw [hsnd3, zero_add] at hq
    rw [hq, hcut2 c hc]

end NumericZipSegTree

end NumericZipSegTreeSection

/-! ## Section 4: Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for `SetZipSegTree`: constructs a valid 3-segment tree with
overlapping half-open, closed, and shared-border intervals (`[1, 4)`, `[4, 7]`, `(2, 6]`),
verifies `ValidSetZST`, tests stabbing queries at the shared border `q = 4` (returning `{1, 2}`
and excluding `0`), deletes segment `0`, and confirms `ValidSetZST` is preserved. -/
theorem setZipSegTree_nonvacuity_witness :
    let seg0 : IdSegment ℤ ℕ := ⟨0, ⟨1, 4, true, false⟩⟩
    let seg1 : IdSegment ℤ ℕ := ⟨1, ⟨4, 7, true, true⟩⟩
    let seg2 : IdSegment ℤ ℕ := ⟨2, ⟨2, 6, false, true⟩⟩
    let s1 := SetZipSegTree.insertSegment seg0 1 3 SetZipSegTree.empty
    let s2 := SetZipSegTree.insertSegment seg1 2 0 s1
    let s3 := SetZipSegTree.insertSegment seg2 4 2 s2
    let s4 := SetZipSegTree.deleteSegment seg0 s3
    ValidSetZST s3 ∧ ValidSetZST s4 ∧
    SetZipSegTree.stabbingQuery 4 s3 = {1, 2} ∧
    SetZipSegTree.stabbingQuery 3 s3 = {0, 2} ∧
    SetZipSegTree.stabbingQuery 3 s4 = {2} := by
  dsimp only
  let seg0 : IdSegment ℤ ℕ := ⟨0, ⟨1, 4, true, false⟩⟩
  let seg1 : IdSegment ℤ ℕ := ⟨1, ⟨4, 7, true, true⟩⟩
  let seg2 : IdSegment ℤ ℕ := ⟨2, ⟨2, 6, false, true⟩⟩
  have h1 : ValidSetZST (SetZipSegTree.insertSegment seg0 1 3 SetZipSegTree.empty) :=
    SetZipSegTree.insertSegment_valid SetZipSegTree.valid_empty
      (by simp [seg0, GenInterval.NonemptyOrder]) (by simp [SetZipSegTree.empty]) 1 3
  have h2 : ValidSetZST (SetZipSegTree.insertSegment seg1 2 0
      (SetZipSegTree.insertSegment seg0 1 3 SetZipSegTree.empty)) :=
    SetZipSegTree.insertSegment_valid h1
      (by simp [seg1, GenInterval.NonemptyOrder])
      (by
        intro x hx
        simp only [SetZipSegTree.insertSegment, SetZipSegTree.empty, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hx
        subst hx
        decide)
      2 0
  have h3 : ValidSetZST (SetZipSegTree.insertSegment seg2 4 2
      (SetZipSegTree.insertSegment seg1 2 0
        (SetZipSegTree.insertSegment seg0 1 3 SetZipSegTree.empty))) :=
    SetZipSegTree.insertSegment_valid h2
      (by simp [seg2, GenInterval.NonemptyOrder])
      (by
        intro x hx
        simp only [SetZipSegTree.insertSegment, SetZipSegTree.empty, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hx
        rcases hx with rfl | rfl <;> decide)
      4 2
  have hmem0 : seg0 ∈ (SetZipSegTree.insertSegment seg2 4 2
      (SetZipSegTree.insertSegment seg1 2 0
        (SetZipSegTree.insertSegment seg0 1 3 SetZipSegTree.empty))).segments := by
    simp [SetZipSegTree.insertSegment]
  have h4 : ValidSetZST (SetZipSegTree.deleteSegment seg0
      (SetZipSegTree.insertSegment seg2 4 2
        (SetZipSegTree.insertSegment seg1 2 0
          (SetZipSegTree.insertSegment seg0 1 3 SetZipSegTree.empty)))) :=
    SetZipSegTree.deleteSegment_valid h3 hmem0
  refine ⟨h3, h4, ?_, ?_, ?_⟩
  · rw [(SetZipSegTree.stabbingQuery_correct h3 4).1]
    have hfilt : (SetZipSegTree.insertSegment seg2 4 2
        (SetZipSegTree.insertSegment seg1 2 0
          (SetZipSegTree.insertSegment seg0 1 3 SetZipSegTree.empty))).segments.filter
        (fun seg => (4 : ℤ) ∈ seg.interval.toSet) = {seg2, seg1} := by
      ext x
      simp only [SetZipSegTree.insertSegment, SetZipSegTree.empty, Finset.mem_filter,
        Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · simp [seg0, GenInterval.mem_toSet_iff] at hx
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simp [seg2, GenInterval.mem_toSet_iff]⟩
        · exact ⟨Or.inr (Or.inl rfl), by simp [seg1, GenInterval.mem_toSet_iff]⟩
    rw [hfilt]
    ext i
    simp [seg1, seg2]
    omega
  · rw [(SetZipSegTree.stabbingQuery_correct h3 3).1]
    have hfilt : (SetZipSegTree.insertSegment seg2 4 2
        (SetZipSegTree.insertSegment seg1 2 0
          (SetZipSegTree.insertSegment seg0 1 3 SetZipSegTree.empty))).segments.filter
        (fun seg => (3 : ℤ) ∈ seg.interval.toSet) = {seg2, seg0} := by
      ext x
      simp only [SetZipSegTree.insertSegment, SetZipSegTree.empty, Finset.mem_filter,
        Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx⟩
        · exact Or.inl rfl
        · simp [seg1, GenInterval.mem_toSet_iff] at hx
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simp [seg2, GenInterval.mem_toSet_iff]⟩
        · exact ⟨Or.inr (Or.inr rfl), by simp [seg0, GenInterval.mem_toSet_iff]⟩
    rw [hfilt]
    ext i
    simp [seg0, seg2]
    omega
  · rw [(SetZipSegTree.stabbingQuery_correct h4 3).1]
    have hfilt : (SetZipSegTree.deleteSegment seg0
        (SetZipSegTree.insertSegment seg2 4 2
          (SetZipSegTree.insertSegment seg1 2 0
            (SetZipSegTree.insertSegment seg0 1 3 SetZipSegTree.empty)))).segments.filter
        (fun seg => (3 : ℤ) ∈ seg.interval.toSet) = {seg2} := by
      ext x
      simp only [SetZipSegTree.deleteSegment, SetZipSegTree.insertSegment, SetZipSegTree.empty,
        Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, Finset.notMem_empty, or_false,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hne, rfl | rfl | rfl⟩, hx⟩
        · rfl
        · simp [seg1, GenInterval.mem_toSet_iff] at hx
        · exact (hne rfl).elim
      · rintro rfl
        refine ⟨⟨?_, Or.inl rfl⟩, by simp [seg2, GenInterval.mem_toSet_iff]⟩
        intro h; exact absurd (congrArg IdSegment.id h) (by decide)
    rw [hfilt]
    simp [seg2]

/-- Joint non-vacuity witness for Appendix B `NumericZipSegTree` with 2D vector weights
`ℤ × ℤ`: inserts two overlapping weighted segments `[1, 5]` (weight `(3, 10)`) and
`[3, 7)` (weight `(5, -2)`), verifies aggregate query `(8, 8)` at `q = 4`, deletes the first
segment via `-d` cancellation, and verifies aggregate query `(5, -2)` at `q = 4`. -/
theorem numericZipSegTree_nonvacuity_witness :
    let w0 : ℤ × ℤ := (3, 10)
    let w1 : ℤ × ℤ := (5, -2)
    let seg0 : WeightedSegment ℤ ℕ (ℤ × ℤ) := ⟨0, ⟨1, 5, true, true⟩, w0⟩
    let seg1 : WeightedSegment ℤ ℕ (ℤ × ℤ) := ⟨1, ⟨3, 7, true, false⟩, w1⟩
    let s1 := NumericZipSegTree.insertWeightedSegment seg0 2 0 NumericZipSegTree.empty
    let s2 := NumericZipSegTree.insertWeightedSegment seg1 3 1 s1
    let s3 := NumericZipSegTree.deleteWeightedSegment seg0 s2
    ValidNumericZST s2 ∧ ValidNumericZST s3 ∧
    NumericZipSegTree.aggregateQuery 4 s2 = (8, 8) ∧
    NumericZipSegTree.aggregateQuery 4 s3 = (5, -2) := by
  dsimp only
  let w0 : ℤ × ℤ := (3, 10)
  let w1 : ℤ × ℤ := (5, -2)
  let seg0 : WeightedSegment ℤ ℕ (ℤ × ℤ) := ⟨0, ⟨1, 5, true, true⟩, w0⟩
  let seg1 : WeightedSegment ℤ ℕ (ℤ × ℤ) := ⟨1, ⟨3, 7, true, false⟩, w1⟩
  have h1 : ValidNumericZST
      (NumericZipSegTree.insertWeightedSegment seg0 2 0 NumericZipSegTree.empty) :=
    NumericZipSegTree.insertWeightedSegment_valid NumericZipSegTree.valid_empty
      (by simp [seg0, GenInterval.NonemptyOrder]) (by simp [NumericZipSegTree.empty]) 2 0
  have h2 : ValidNumericZST (NumericZipSegTree.insertWeightedSegment seg1 3 1
      (NumericZipSegTree.insertWeightedSegment seg0 2 0 NumericZipSegTree.empty)) :=
    NumericZipSegTree.insertWeightedSegment_valid h1
      (by simp [seg1, GenInterval.NonemptyOrder])
      (by
        intro x hx
        simp only [NumericZipSegTree.insertWeightedSegment, NumericZipSegTree.empty,
          Finset.mem_insert, Finset.notMem_empty, or_false] at hx
        subst hx
        decide)
      3 1
  have hmem0 : seg0 ∈ (NumericZipSegTree.insertWeightedSegment seg1 3 1
      (NumericZipSegTree.insertWeightedSegment seg0 2 0 NumericZipSegTree.empty)).segments := by
    simp [NumericZipSegTree.insertWeightedSegment]
  have h3 : ValidNumericZST (NumericZipSegTree.deleteWeightedSegment seg0
      (NumericZipSegTree.insertWeightedSegment seg1 3 1
        (NumericZipSegTree.insertWeightedSegment seg0 2 0 NumericZipSegTree.empty))) :=
    NumericZipSegTree.deleteWeightedSegment_valid h2 hmem0
  have hq2 := NumericZipSegTree.aggregateQuery_correct h2 4
  have hq3 := NumericZipSegTree.aggregateQuery_correct h3 4
  have hne : seg1 ≠ seg0 := by intro h; exact absurd (congrArg WeightedSegment.id h) (by decide)
  have hfilt2 : (NumericZipSegTree.insertWeightedSegment seg1 3 1
      (NumericZipSegTree.insertWeightedSegment seg0 2 0 NumericZipSegTree.empty)).segments.filter
      (fun seg => (4 : ℤ) ∈ seg.interval.toSet) = {seg1, seg0} := by
    ext x
    simp only [NumericZipSegTree.insertWeightedSegment, NumericZipSegTree.empty, Finset.mem_filter,
      Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
    constructor
    · rintro ⟨h, _⟩; exact h
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by simp [seg1, GenInterval.mem_toSet_iff]⟩
      · exact ⟨Or.inr rfl, by simp [seg0, GenInterval.mem_toSet_iff]⟩
  have hfilt3 : (NumericZipSegTree.deleteWeightedSegment seg0
      (NumericZipSegTree.insertWeightedSegment seg1 3 1
        (NumericZipSegTree.insertWeightedSegment seg0 2 0 NumericZipSegTree.empty))).segments.filter
      (fun seg => (4 : ℤ) ∈ seg.interval.toSet) = {seg1} := by
    ext x
    simp only [NumericZipSegTree.deleteWeightedSegment, NumericZipSegTree.insertWeightedSegment,
      NumericZipSegTree.empty, Finset.mem_filter, Finset.mem_erase, Finset.mem_insert,
      Finset.notMem_empty, or_false, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hne0, rfl | rfl⟩, _⟩
      · rfl
      · exact (hne0 rfl).elim
    · rintro rfl
      exact ⟨⟨hne, Or.inl rfl⟩, by simp [seg1, GenInterval.mem_toSet_iff]⟩
  rw [hfilt2, Finset.sum_pair hne] at hq2
  rw [hfilt3, Finset.sum_singleton] at hq3
  refine ⟨h2, h3, ?_, ?_⟩
  · rw [hq2]; simp [seg0, seg1, w0, w1]
  · rw [hq3]

end Papers.arxiv_2004_03206
