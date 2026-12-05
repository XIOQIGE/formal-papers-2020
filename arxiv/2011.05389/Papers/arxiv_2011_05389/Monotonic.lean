module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dana Fisman, Hadar Frenkel, Sandra Zilles,
   "On the Complexity of Symbolic Finite-State Automata", arXiv:2011.05389,
   https://arxiv.org/abs/2011.05389. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05389.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Order.WithBot

/-!
# Monotonic Boolean Algebras, Linear DNF, and Canonical Interval Representations

This module formalizes monotonic effective Boolean algebras and formula-level results over
monotonic algebras from `arXiv:2011.05389`:

- `IntervalAtom` and `MonotonicAlgebra` (§3, `main.tex:244-255`), with a strict upper sentinel
  `d_sup = ⊤` (`∀ d, emb d < ⊤`) plus the counterexample (`literal_monotonic_neg_not_disj`)
  showing why including `d_sup` in the concrete alphabet `D` breaks negation-as-disjunction of
  half-open intervals.
- Canonical strictly-separated interval lists (`IsCanonicalIntervals`), insertion/union,
  two-pointer intersection, complementation, NNF, DNF, and canonical formula representations
  (`main.tex:609-615`).
- Lemma `obsrv:basic_monotonic` (`main.tex:346-352`), Lemma `lemma:dnf_monotonic`
  (`main.tex:365-395`), Lemma `lem:conjunction-in-monotonic` (`main.tex:569-581`), and canonical
  uniqueness (`denote_eq_iff_toCanonicalIntervals_eq`).
-/

public section

namespace Papers.arxiv_2011_05389

/-! ### Counterexample for the Literal Top-Element Inclusion (`d_sup ∈ D`) -/

/-- Counterexample showing why `d_sup` must be a strict upper sentinel rather than an element of
the concrete alphabet `D` (`main.tex:249-251, 350-351`): if `⊤ ∈ D` and atomic predicates are
half-open intervals `{d : D | x ≤ d ∧ d < y}` (plus `⊥`, `⊤`), then for any `a < b` in `D`,
the complement `{d : D | a ≤ d ∧ d < b}ᶜ` cannot be written as any finite union of atomic
predicates. -/
theorem literal_monotonic_neg_not_disj {D : Type*} [LinearOrder D] [OrderTop D]
    {a b : D} (hab : a < b) (L : List (Set D))
    (hL : ∀ s ∈ L, s = ∅ ∨ s = Set.univ ∨ ∃ x y : D, s = {d : D | x ≤ d ∧ d < y}) :
    {d : D | a ≤ d ∧ d < b}ᶜ ≠ ⋃ s ∈ L, s := by
  intro heq
  have htop : (⊤ : D) ∈ ({d : D | a ≤ d ∧ d < b}ᶜ : Set D) := by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_lt]
    intro _
    exact le_top
  rw [heq, Set.mem_iUnion₂] at htop
  obtain ⟨s, hsL, htops⟩ := htop
  rcases hL s hsL with rfl | rfl | ⟨x, y, rfl⟩
  · exact Set.notMem_empty _ htops
  · have ha : a ∈ (⋃ s ∈ L, s) := Set.mem_iUnion₂.mpr ⟨Set.univ, hsL, Set.mem_univ a⟩
    rw [← heq] at ha
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_lt] at ha
    exact not_lt.mpr (ha le_rfl) hab
  · exact not_lt.mpr le_top htops.2

/-- Concrete instantiation of `literal_monotonic_neg_not_disj` on `WithTop ℕ` (`ℕ ∪ {∞}`). -/
theorem nat_withTop_literal_counterexample (L : List (Set (WithTop ℕ)))
    (hL : ∀ s ∈ L, s = ∅ ∨ s = Set.univ ∨
      ∃ x y : WithTop ℕ, s = {d : WithTop ℕ | x ≤ d ∧ d < y}) :
    {d : WithTop ℕ | (0 : WithTop ℕ) ≤ d ∧ d < (100 : WithTop ℕ)}ᶜ ≠ ⋃ s ∈ L, s :=
  literal_monotonic_neg_not_disj (by decide : (0 : WithTop ℕ) < (100 : WithTop ℕ)) L hL

/-! ### Half-Open Interval Atoms and Monotonic Algebras -/

/-- A proper half-open interval `[lo, hi)` with `lo < hi` in an endpoint order `E`
(Example 1, `main.tex:177`; §3, `main.tex:251`). -/
@[ext]
structure IntervalAtom (E : Type*) [LT E] where
  /-- Lower endpoint `a`. -/
  lo : E
  /-- Upper endpoint `b`. -/
  hi : E
  /-- Strict ordering `a < b`. -/
  lt : lo < hi

instance {E : Type*} [LT E] [DecidableEq E] : DecidableEq (IntervalAtom E) :=
  fun I J ↦
    if h1 : I.lo = J.lo then
      if h2 : I.hi = J.hi then
        isTrue (IntervalAtom.ext h1 h2)
      else
        isFalse (fun h ↦ h2 (congrArg IntervalAtom.hi h))
    else
      isFalse (fun h ↦ h1 (congrArg IntervalAtom.lo h))

/-- A monotonic Boolean algebra over concrete alphabet `D` with endpoint linear order `E`
(`d_inf = ⊥`, `d_sup = ⊤`, `⊥ ≤ emb d < ⊤`, and every proper interval `[a, b)` inhabited;
§3, `main.tex:244-252, 579`). -/
structure MonotonicAlgebra (D : Type*) (E : Type*) [LinearOrder E] [OrderBot E] [OrderTop E] where
  /-- Order-inducing embedding of concrete letters into the endpoint order. -/
  emb : D → E
  /-- Injectivity of the embedding (inducing a total order on `D`). -/
  emb_injective : Function.Injective emb
  /-- Every concrete letter lies strictly below the upper sentinel `d_sup = ⊤`. -/
  emb_lt_top : ∀ d : D, emb d < ⊤
  /-- Every proper interval `[a, b)` with `a < b` contains a concrete letter (`main.tex:579`). -/
  exists_mem_Ico : ∀ a b : E, a < b → ∃ d : D, a ≤ emb d ∧ emb d < b

namespace MonotonicAlgebra

variable {D E : Type*} [LinearOrder E] [OrderBot E] [OrderTop E]

/-- Semantics `⟦[a, b)⟧ = {d ∈ D | a ≤ emb d < b}` of an atomic interval predicate. -/
def intervalDenote (M : MonotonicAlgebra D E) (I : IntervalAtom E) : Set D :=
  {d : D | I.lo ≤ M.emb d ∧ M.emb d < I.hi}

/-- Membership characterization for `intervalDenote`. -/
@[simp]
theorem mem_intervalDenote (M : MonotonicAlgebra D E) (I : IntervalAtom E) (d : D) :
    d ∈ M.intervalDenote I ↔ I.lo ≤ M.emb d ∧ M.emb d < I.hi :=
  Iff.rfl

/-- Every proper atomic interval predicate is satisfiable (`main.tex:579`). -/
theorem intervalDenote_nonempty (M : MonotonicAlgebra D E) (I : IntervalAtom E) :
    (M.intervalDenote I).Nonempty :=
  M.exists_mem_Ico I.lo I.hi I.lt

/-- Decidable concrete membership in an atomic interval predicate. -/
def decMemInterval (M : MonotonicAlgebra D E) (d : D) (I : IntervalAtom E) :
    Decidable (d ∈ M.intervalDenote I) :=
  inferInstanceAs (Decidable (I.lo ≤ M.emb d ∧ M.emb d < I.hi))

/-- Two atomic intervals have the same denotation iff they have identical endpoints. -/
theorem intervalDenote_eq_iff (M : MonotonicAlgebra D E) (I J : IntervalAtom E) :
    M.intervalDenote I = M.intervalDenote J ↔ I = J := by
  constructor
  · intro heq
    have hlo : I.lo = J.lo := by
      rcases lt_trichotomy I.lo J.lo with h | h | h
      · obtain ⟨d, hd1, hd2⟩ := M.exists_mem_Ico I.lo (min I.hi J.lo) (lt_min I.lt h)
        have hI : d ∈ M.intervalDenote I := ⟨hd1, lt_of_lt_of_le hd2 (min_le_left _ _)⟩
        rw [heq] at hI
        exact absurd (lt_of_lt_of_le hd2 (min_le_right _ _)) (not_lt.mpr hI.1)
      · exact h
      · obtain ⟨d, hd1, hd2⟩ := M.exists_mem_Ico J.lo (min J.hi I.lo) (lt_min J.lt h)
        have hJ : d ∈ M.intervalDenote J := ⟨hd1, lt_of_lt_of_le hd2 (min_le_left _ _)⟩
        rw [← heq] at hJ
        exact absurd (lt_of_lt_of_le hd2 (min_le_right _ _)) (not_lt.mpr hJ.1)
    have hhi : I.hi = J.hi := by
      rcases lt_trichotomy I.hi J.hi with h | h | h
      · obtain ⟨d, hd1, hd2⟩ := M.exists_mem_Ico I.hi J.hi h
        have hJ : d ∈ M.intervalDenote J := ⟨le_trans (le_of_lt (hlo ▸ I.lt)) hd1, hd2⟩
        rw [← heq] at hJ
        exact absurd hJ.2 (not_lt.mpr hd1)
      · exact h
      · obtain ⟨d, hd1, hd2⟩ := M.exists_mem_Ico J.hi I.hi h
        have hI : d ∈ M.intervalDenote I := ⟨le_trans (le_of_lt (hlo.symm ▸ J.lt)) hd1, hd2⟩
        rw [heq] at hI
        exact absurd hI.2 (not_lt.mpr hd1)
    exact IntervalAtom.ext hlo hhi
  · rintro rfl
    rfl

end MonotonicAlgebra

/-! ### Canonical Strictly-Separated Interval Lists -/

section IntervalListOps

variable {E : Type*} [LinearOrder E]

/-- A list of atomic intervals is canonical if consecutive intervals are strictly separated
(`I.hi < J.lo`), ensuring maximal merged intervals sorted in strictly increasing order. -/
def IsCanonicalIntervals (L : List (IntervalAtom E)) : Prop :=
  L.Pairwise (fun I J ↦ I.hi < J.lo)

/-- The empty interval list is canonical. -/
@[simp]
theorem isCanonicalIntervals_nil : IsCanonicalIntervals ([] : List (IntervalAtom E)) :=
  List.Pairwise.nil

/-- Every singleton interval list is canonical. -/
@[simp]
theorem isCanonicalIntervals_singleton (I : IntervalAtom E) : IsCanonicalIntervals [I] :=
  List.pairwise_singleton _ _

/-- Characterization of `IsCanonicalIntervals`. -/
theorem isCanonicalIntervals_iff {L : List (IntervalAtom E)} :
    IsCanonicalIntervals L ↔ L.Pairwise (fun I J ↦ I.hi < J.lo) :=
  Iff.rfl

/-- Every interval in a canonical list following `I` starts strictly after `I.hi`. -/
theorem isCanonicalIntervals_cons_iff {I : IntervalAtom E} {L : List (IntervalAtom E)} :
    IsCanonicalIntervals (I :: L) ↔
      (∀ J ∈ L, I.hi < J.lo) ∧ IsCanonicalIntervals L :=
  List.pairwise_cons

/-- Insert one interval into a canonical list, merging any overlapping or adjacent intervals. -/
@[expose] def insertInterval (I : IntervalAtom E) :
    List (IntervalAtom E) → List (IntervalAtom E)
  | [] => [I]
  | J :: rest =>
    if I.hi < J.lo then
      I :: J :: rest
    else if J.hi < I.lo then
      J :: insertInterval I rest
    else
      let hK : min I.lo J.lo < max I.hi J.hi :=
        lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le I.lt (le_max_left _ _))
      insertInterval ⟨min I.lo J.lo, max I.hi J.hi, hK⟩ rest

/-- `insertInterval` increases list length by at most `1`. -/
theorem length_insertInterval_le (I : IntervalAtom E) (L : List (IntervalAtom E)) :
    (insertInterval I L).length ≤ L.length + 1 := by
  induction L generalizing I with
  | nil => simp [insertInterval]
  | cons J rest ih =>
    unfold insertInterval
    split_ifs
    · simp
    · simp only [List.length_cons]
      have := ih I
      omega
    · have := ih ⟨min I.lo J.lo, max I.hi J.hi,
        lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le I.lt (le_max_left _ _))⟩
      simp only [List.length_cons]
      omega

/-- Every interval produced by `insertInterval I L` starts strictly above `a` when `I` and all
elements of `L` do. -/
private theorem insertInterval_lo_gt {a : E} (I : IntervalAtom E) (L : List (IntervalAtom E))
    (hI : a < I.lo) (hL : ∀ J ∈ L, a < J.lo) :
    ∀ K ∈ insertInterval I L, a < K.lo := by
  induction L generalizing I with
  | nil =>
    intro K hK
    simp only [insertInterval, List.mem_singleton] at hK
    subst hK
    exact hI
  | cons J rest ih =>
    have hJ : a < J.lo := hL J (by simp)
    have hrest : ∀ K ∈ rest, a < K.lo := fun K hK ↦ hL K (List.mem_cons_of_mem J hK)
    unfold insertInterval
    split_ifs
    · intro K hK
      rcases List.mem_cons.mp hK with rfl | hK'
      · exact hI
      · exact hL K hK'
    · intro K hK
      rcases List.mem_cons.mp hK with rfl | hK'
      · exact hJ
      · exact ih I hI hrest K hK'
    · intro K hK
      exact ih _ (lt_min hI hJ) hrest K hK

/-- `insertInterval` preserves canonicality (`IsCanonicalIntervals`). -/
theorem isCanonicalIntervals_insertInterval (I : IntervalAtom E) {L : List (IntervalAtom E)}
    (hL : IsCanonicalIntervals L) : IsCanonicalIntervals (insertInterval I L) := by
  induction L generalizing I with
  | nil => exact List.pairwise_singleton _ _
  | cons J rest ih =>
    obtain ⟨hJrest, hrest⟩ := isCanonicalIntervals_cons_iff.mp hL
    unfold insertInterval
    split_ifs with h1 h2
    · refine isCanonicalIntervals_cons_iff.mpr ⟨?_, hL⟩
      intro K hK
      rcases List.mem_cons.mp hK with rfl | hK'
      · exact h1
      · exact lt_trans h1 (lt_trans J.lt (hJrest K hK'))
    · refine isCanonicalIntervals_cons_iff.mpr ⟨?_, ih I hrest⟩
      exact insertInterval_lo_gt I rest h2 hJrest
    · exact ih _ hrest

/-- `insertInterval` on the empty list produces a singleton. -/
@[simp] theorem insertInterval_nil (I : IntervalAtom E) : insertInterval I [] = [I] := by rfl

/-- When `I.hi < J.lo`, `insertInterval` prepends `I` without merging. -/
theorem insertInterval_cons_of_lt {I J : IntervalAtom E} (rest : List (IntervalAtom E))
    (h : I.hi < J.lo) : insertInterval I (J :: rest) = I :: J :: rest := by
  simp [insertInterval, h]

/-- When `J.hi < I.lo`, `insertInterval` keeps `J` and recurses into the tail. -/
theorem insertInterval_cons_of_gt {I J : IntervalAtom E} (rest : List (IntervalAtom E))
    (h : J.hi < I.lo) : insertInterval I (J :: rest) = J :: insertInterval I rest := by
  have h1 : ¬ I.hi < J.lo := not_lt.mpr (le_of_lt (lt_trans J.lt (lt_trans h I.lt)))
  simp [insertInterval, h1, h]

/-- Canonical union of two interval lists. -/
@[expose] def unionIntervals (L₁ L₂ : List (IntervalAtom E)) : List (IntervalAtom E) :=
  L₁.foldr insertInterval L₂

/-- Length of `unionIntervals` is at most the sum of the lengths. -/
theorem length_unionIntervals_le (L₁ L₂ : List (IntervalAtom E)) :
    (unionIntervals L₁ L₂).length ≤ L₁.length + L₂.length := by
  induction L₁ with
  | nil => simp [unionIntervals]
  | cons I rest ih =>
    simp only [unionIntervals, List.foldr_cons, List.length_cons] at ih ⊢
    have h := length_insertInterval_le I (rest.foldr insertInterval L₂)
    omega

/-- `unionIntervals` preserves canonicality when the second list is canonical. -/
theorem isCanonicalIntervals_unionIntervals (L₁ : List (IntervalAtom E))
    {L₂ : List (IntervalAtom E)} (hL₂ : IsCanonicalIntervals L₂) :
    IsCanonicalIntervals (unionIntervals L₁ L₂) := by
  induction L₁ with
  | nil => exact hL₂
  | cons I rest ih => exact isCanonicalIntervals_insertInterval I ih

/-- Two-pointer intersection of two canonical interval lists. -/
@[expose] def interIntervals :
    List (IntervalAtom E) → List (IntervalAtom E) → List (IntervalAtom E)
  | [], _ => []
  | _ :: _, [] => []
  | I :: t₁, J :: t₂ =>
    let tail :=
      if I.hi ≤ J.hi then interIntervals t₁ (J :: t₂)
      else interIntervals (I :: t₁) t₂
    if h : max I.lo J.lo < min I.hi J.hi then
      ⟨max I.lo J.lo, min I.hi J.hi, h⟩ :: tail
    else
      tail
termination_by L₁ L₂ => L₁.length + L₂.length

/-- Length bound for `interIntervals`: at most `L₁.length + L₂.length - 1`. -/
theorem length_interIntervals_le_pred (L₁ L₂ : List (IntervalAtom E)) :
    (interIntervals L₁ L₂).length ≤ L₁.length + L₂.length - 1 := by
  match L₁, L₂ with
  | [], _ => simp [interIntervals]
  | _ :: _, [] => simp [interIntervals]
  | I :: t₁, J :: t₂ =>
    unfold interIntervals
    split_ifs with hle _ _
    · cases t₁ with
      | nil => simp [interIntervals]
      | cons I' t₁' =>
        have ih := length_interIntervals_le_pred (I' :: t₁') (J :: t₂)
        simp only [List.length_cons] at ih ⊢
        omega
    · cases t₁ with
      | nil => simp [interIntervals]
      | cons I' t₁' =>
        have ih := length_interIntervals_le_pred (I' :: t₁') (J :: t₂)
        simp only [List.length_cons] at ih ⊢
        omega
    · cases t₂ with
      | nil => simp [interIntervals]
      | cons J' t₂' =>
        have ih := length_interIntervals_le_pred (I :: t₁) (J' :: t₂')
        simp only [List.length_cons] at ih ⊢
        omega
    · cases t₂ with
      | nil => simp [interIntervals]
      | cons J' t₂' =>
        have ih := length_interIntervals_le_pred (I :: t₁) (J' :: t₂')
        simp only [List.length_cons] at ih ⊢
        omega
termination_by L₁.length + L₂.length

/-- Length bound `≤ L₁.length + L₂.length` for `interIntervals`. -/
theorem length_interIntervals_le (L₁ L₂ : List (IntervalAtom E)) :
    (interIntervals L₁ L₂).length ≤ L₁.length + L₂.length :=
  le_trans (length_interIntervals_le_pred L₁ L₂) (Nat.sub_le _ _)

/-- Every interval emitted by `interIntervals L₁ L₂` starts strictly above `a` when all intervals
in `L₁` do. -/
private theorem interIntervals_lo_gt_left {a : E} (L₁ L₂ : List (IntervalAtom E))
    (h₁ : ∀ I ∈ L₁, a < I.lo) :
    ∀ K ∈ interIntervals L₁ L₂, a < K.lo := by
  match L₁, L₂ with
  | [], _ =>
    intro K hK
    simp [interIntervals] at hK
  | _ :: _, [] =>
    intro K hK
    simp [interIntervals] at hK
  | I :: t₁, J :: t₂ =>
    have hI : a < I.lo := h₁ I (by simp)
    have ht₁ : ∀ I' ∈ t₁, a < I'.lo := fun I' hI' ↦ h₁ I' (List.mem_cons_of_mem I hI')
    unfold interIntervals
    intro K hK
    split_ifs at hK with hle _ _
    · rcases List.mem_cons.mp hK with rfl | hK'
      · exact lt_of_lt_of_le hI (le_max_left _ _)
      · exact interIntervals_lo_gt_left t₁ (J :: t₂) ht₁ K hK'
    · exact interIntervals_lo_gt_left t₁ (J :: t₂) ht₁ K hK
    · rcases List.mem_cons.mp hK with rfl | hK'
      · exact lt_of_lt_of_le hI (le_max_left _ _)
      · exact interIntervals_lo_gt_left (I :: t₁) t₂ h₁ K hK'
    · exact interIntervals_lo_gt_left (I :: t₁) t₂ h₁ K hK
termination_by L₁.length + L₂.length

/-- Symmetric lower-bound lemma for `interIntervals` from the second list. -/
private theorem interIntervals_lo_gt_right {a : E} (L₁ L₂ : List (IntervalAtom E))
    (h₂ : ∀ J ∈ L₂, a < J.lo) :
    ∀ K ∈ interIntervals L₁ L₂, a < K.lo := by
  match L₁, L₂ with
  | [], _ =>
    intro K hK
    simp [interIntervals] at hK
  | _ :: _, [] =>
    intro K hK
    simp [interIntervals] at hK
  | I :: t₁, J :: t₂ =>
    have hJ : a < J.lo := h₂ J (by simp)
    have ht₂ : ∀ J' ∈ t₂, a < J'.lo := fun J' hJ' ↦ h₂ J' (List.mem_cons_of_mem J hJ')
    unfold interIntervals
    intro K hK
    split_ifs at hK with hle _ _
    · rcases List.mem_cons.mp hK with rfl | hK'
      · exact lt_of_lt_of_le hJ (le_max_right _ _)
      · exact interIntervals_lo_gt_right t₁ (J :: t₂) h₂ K hK'
    · exact interIntervals_lo_gt_right t₁ (J :: t₂) h₂ K hK
    · rcases List.mem_cons.mp hK with rfl | hK'
      · exact lt_of_lt_of_le hJ (le_max_right _ _)
      · exact interIntervals_lo_gt_right (I :: t₁) t₂ ht₂ K hK'
    · exact interIntervals_lo_gt_right (I :: t₁) t₂ ht₂ K hK
termination_by L₁.length + L₂.length

/-- `interIntervals` preserves canonicality. -/
theorem isCanonicalIntervals_interIntervals {L₁ L₂ : List (IntervalAtom E)}
    (h₁ : IsCanonicalIntervals L₁) (h₂ : IsCanonicalIntervals L₂) :
    IsCanonicalIntervals (interIntervals L₁ L₂) := by
  match L₁, L₂ with
  | [], _ =>
    simp only [interIntervals]
    exact List.Pairwise.nil
  | _ :: _, [] =>
    simp only [interIntervals]
    exact List.Pairwise.nil
  | I :: t₁, J :: t₂ =>
    obtain ⟨hIt₁, ht₁⟩ := isCanonicalIntervals_cons_iff.mp h₁
    obtain ⟨hJt₂, ht₂⟩ := isCanonicalIntervals_cons_iff.mp h₂
    unfold interIntervals
    split_ifs with hle _ _
    · refine isCanonicalIntervals_cons_iff.mpr ⟨?_, isCanonicalIntervals_interIntervals ht₁ h₂⟩
      intro K hK
      have hgt := interIntervals_lo_gt_left t₁ (J :: t₂) hIt₁ K hK
      exact lt_of_le_of_lt (min_le_left _ _) hgt
    · exact isCanonicalIntervals_interIntervals ht₁ h₂
    · refine isCanonicalIntervals_cons_iff.mpr ⟨?_, isCanonicalIntervals_interIntervals h₁ ht₂⟩
      intro K hK
      have hgt := interIntervals_lo_gt_right (I :: t₁) t₂ hJt₂ K hK
      exact lt_of_le_of_lt (min_le_right _ _) hgt
    · exact isCanonicalIntervals_interIntervals h₁ ht₂
termination_by L₁.length + L₂.length

/-- Helper for taking the complement of a canonical interval list starting from endpoint `cur`. -/
@[expose] def complIntervalsFrom [OrderTop E] (cur : E) :
    List (IntervalAtom E) → List (IntervalAtom E)
  | [] => if h : cur < ⊤ then [⟨cur, ⊤, h⟩] else []
  | I :: rest =>
    if h : cur < I.lo then
      ⟨cur, I.lo, h⟩ :: complIntervalsFrom I.hi rest
    else
      complIntervalsFrom I.hi rest

/-- `complIntervalsFrom` emits at most `L.length + 1` intervals. -/
theorem length_complIntervalsFrom_le [OrderTop E] (cur : E) (L : List (IntervalAtom E)) :
    (complIntervalsFrom cur L).length ≤ L.length + 1 := by
  induction L generalizing cur with
  | nil =>
    unfold complIntervalsFrom
    split_ifs <;> simp
  | cons I rest ih =>
    unfold complIntervalsFrom
    split_ifs
    · simp only [List.length_cons]
      have := ih I.hi
      omega
    · have := ih I.hi
      simp only [List.length_cons]
      omega

/-- Strict lower bound on left endpoints produced by `complIntervalsFrom` on canonical lists. -/
private theorem complIntervalsFrom_lo_gt [OrderTop E] {a : E} (cur : E)
    {L : List (IntervalAtom E)}
    (hL : IsCanonicalIntervals L) (hacur : a < cur) (hcur : ∀ I ∈ L, cur ≤ I.lo) :
    ∀ K ∈ complIntervalsFrom cur L, a < K.lo := by
  induction L generalizing cur with
  | nil =>
    intro K hK
    unfold complIntervalsFrom at hK
    split_ifs at hK
    · simp only [List.mem_singleton] at hK
      subst hK
      exact hacur
    · simp at hK
  | cons I rest ih =>
    obtain ⟨hIrest, hrest⟩ := isCanonicalIntervals_cons_iff.mp hL
    have hI : cur ≤ I.lo := hcur I (by simp)
    have haIhi : a < I.hi := lt_trans hacur (lt_of_le_of_lt hI I.lt)
    have hIrest_le : ∀ J ∈ rest, I.hi ≤ J.lo := fun J hJ ↦ le_of_lt (hIrest J hJ)
    unfold complIntervalsFrom
    split_ifs
    · intro K hK
      rcases List.mem_cons.mp hK with rfl | hK'
      · exact hacur
      · exact ih I.hi hrest haIhi hIrest_le K hK'
    · intro K hK
      exact ih I.hi hrest haIhi hIrest_le K hK

/-- `complIntervalsFrom` preserves canonicality when `cur ≤ I.lo` for all `I ∈ L`. -/
theorem isCanonicalIntervals_complIntervalsFrom [OrderTop E] (cur : E)
    {L : List (IntervalAtom E)}
    (hL : IsCanonicalIntervals L) (hcur : ∀ I ∈ L, cur ≤ I.lo) :
    IsCanonicalIntervals (complIntervalsFrom cur L) := by
  induction L generalizing cur with
  | nil =>
    unfold complIntervalsFrom
    split_ifs
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
  | cons I rest ih =>
    obtain ⟨hIrest, hrest⟩ := isCanonicalIntervals_cons_iff.mp hL
    have hIrest_le : ∀ J ∈ rest, I.hi ≤ J.lo := fun J hJ ↦ le_of_lt (hIrest J hJ)
    unfold complIntervalsFrom
    split_ifs
    · refine isCanonicalIntervals_cons_iff.mpr ⟨?_, ih I.hi hrest hIrest_le⟩
      exact complIntervalsFrom_lo_gt I.hi hrest I.lt hIrest_le
    · exact ih I.hi hrest hIrest_le

/-- Canonical complement of a canonical interval list (`main.tex:600-607`). -/
@[expose] def complIntervals [OrderBot E] [OrderTop E] (L : List (IntervalAtom E)) :
    List (IntervalAtom E) :=
  complIntervalsFrom ⊥ L

/-- `complIntervals L` has at most `L.length + 1` intervals (`main.tex:604-605`). -/
theorem length_complIntervals_le [OrderBot E] [OrderTop E] (L : List (IntervalAtom E)) :
    (complIntervals L).length ≤ L.length + 1 :=
  length_complIntervalsFrom_le ⊥ L

/-- `complIntervals` produces a canonical interval list. -/
theorem isCanonicalIntervals_complIntervals [OrderBot E] [OrderTop E]
    {L : List (IntervalAtom E)} (hL : IsCanonicalIntervals L) :
    IsCanonicalIntervals (complIntervals L) :=
  isCanonicalIntervals_complIntervalsFrom ⊥ hL (fun _ _ ↦ bot_le)

end IntervalListOps

section IntervalSemantics

variable {D E : Type*} [LinearOrder E] [OrderBot E] [OrderTop E]

/-- Denotation of a list of atomic intervals as the union of their denotations. -/
def denoteIntervals (M : MonotonicAlgebra D E) (L : List (IntervalAtom E)) : Set D :=
  {d : D | ∃ I ∈ L, d ∈ M.intervalDenote I}

@[simp]
theorem mem_denoteIntervals (M : MonotonicAlgebra D E) (L : List (IntervalAtom E)) (d : D) :
    d ∈ denoteIntervals M L ↔ ∃ I ∈ L, d ∈ M.intervalDenote I :=
  Iff.rfl

/-- `insertInterval` computes the exact semantic union with `I`. -/
theorem mem_denoteIntervals_insertInterval (M : MonotonicAlgebra D E) (I : IntervalAtom E)
    (L : List (IntervalAtom E)) (d : D) :
    d ∈ denoteIntervals M (insertInterval I L) ↔
      d ∈ M.intervalDenote I ∨ d ∈ denoteIntervals M L := by
  induction L generalizing I with
  | nil => simp [insertInterval, denoteIntervals]
  | cons J rest ih =>
    unfold insertInterval
    split_ifs with h1 h2
    · simp only [mem_denoteIntervals, List.mem_cons, exists_eq_or_imp]
    · have ihI := ih I
      simp only [mem_denoteIntervals, List.mem_cons, exists_eq_or_imp] at ihI ⊢
      rw [ihI]
      exact or_left_comm
    · rw [ih]
      simp only [mem_denoteIntervals, List.mem_cons, exists_eq_or_imp]
      have hnot1 : J.lo ≤ I.hi := not_lt.mp h1
      have hnot2 : I.lo ≤ J.hi := not_lt.mp h2
      have hmerge :
          d ∈ M.intervalDenote ⟨min I.lo J.lo, max I.hi J.hi,
            lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le I.lt (le_max_left _ _))⟩ ↔
          d ∈ M.intervalDenote I ∨ d ∈ M.intervalDenote J := by
        simp only [MonotonicAlgebra.mem_intervalDenote, min_le_iff, lt_max_iff]
        constructor
        · rintro ⟨hlo | hlo, hhi | hhi⟩
          · exact Or.inl ⟨hlo, hhi⟩
          · rcases lt_or_ge (M.emb d) I.hi with hd | hd
            · exact Or.inl ⟨hlo, hd⟩
            · exact Or.inr ⟨le_trans hnot1 hd, hhi⟩
          · rcases lt_or_ge (M.emb d) J.hi with hd | hd
            · exact Or.inr ⟨hlo, hd⟩
            · exact Or.inl ⟨le_trans hnot2 hd, hhi⟩
          · exact Or.inr ⟨hlo, hhi⟩
        · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
          · exact ⟨Or.inl hlo, Or.inl hhi⟩
          · exact ⟨Or.inr hlo, Or.inr hhi⟩
      rw [hmerge, or_assoc]

/-- `unionIntervals` computes the exact semantic union. -/
theorem mem_denoteIntervals_unionIntervals (M : MonotonicAlgebra D E)
    (L₁ L₂ : List (IntervalAtom E)) (d : D) :
    d ∈ denoteIntervals M (unionIntervals L₁ L₂) ↔
      d ∈ denoteIntervals M L₁ ∨ d ∈ denoteIntervals M L₂ := by
  induction L₁ with
  | nil => simp [unionIntervals, denoteIntervals]
  | cons I rest ih =>
    simp only [unionIntervals, List.foldr_cons] at ih ⊢
    rw [mem_denoteIntervals_insertInterval, ih]
    simp only [mem_denoteIntervals, List.mem_cons, exists_eq_or_imp]
    exact or_assoc.symm

/-- `interIntervals` computes the exact semantic intersection of two canonical interval lists. -/
theorem mem_denoteIntervals_interIntervals (M : MonotonicAlgebra D E)
    {L₁ L₂ : List (IntervalAtom E)}
    (h₁ : IsCanonicalIntervals L₁) (h₂ : IsCanonicalIntervals L₂) (d : D) :
    d ∈ denoteIntervals M (interIntervals L₁ L₂) ↔
      d ∈ denoteIntervals M L₁ ∧ d ∈ denoteIntervals M L₂ := by
  match L₁, L₂ with
  | [], _ => simp [interIntervals, denoteIntervals]
  | _ :: _, [] => simp [interIntervals, denoteIntervals]
  | I :: t₁, J :: t₂ =>
    obtain ⟨hIt₁, ht₁⟩ := isCanonicalIntervals_cons_iff.mp h₁
    obtain ⟨hJt₂, ht₂⟩ := isCanonicalIntervals_cons_iff.mp h₂
    have hIJ : ∀ hlt : max I.lo J.lo < min I.hi J.hi,
        d ∈ M.intervalDenote ⟨max I.lo J.lo, min I.hi J.hi, hlt⟩ ↔
          d ∈ M.intervalDenote I ∧ d ∈ M.intervalDenote J := by
      intro _
      simp only [MonotonicAlgebra.mem_intervalDenote, max_le_iff, lt_min_iff]
      tauto
    have hIJ_empty : ¬ (max I.lo J.lo < min I.hi J.hi) →
        ¬ (d ∈ M.intervalDenote I ∧ d ∈ M.intervalDenote J) := by
      intro hnot ⟨hdI, hdJ⟩
      have hlt : max I.lo J.lo < min I.hi J.hi :=
        lt_of_le_of_lt (max_le hdI.1 hdJ.1) (lt_min hdI.2 hdJ.2)
      exact hnot hlt
    unfold interIntervals
    split_ifs with hle hlt1 hlt2
    · have ih := mem_denoteIntervals_interIntervals M ht₁ h₂ d
      simp only [mem_denoteIntervals, List.mem_cons, exists_eq_or_imp] at ih ⊢
      rw [hIJ hlt1, ih]
      constructor
      · rintro (⟨hI, hJ⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inl hI, Or.inl hJ⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨hI | ht1', hJ | ht2'⟩
        · exact Or.inl ⟨hI, hJ⟩
        · exfalso
          obtain ⟨J', hJ', hdJ'⟩ := ht2'
          have := lt_trans hI.2 (lt_of_le_of_lt hle (hJt₂ J' hJ'))
          exact not_lt.mpr hdJ'.1 this
        · exact Or.inr ⟨ht1', Or.inl hJ⟩
        · exact Or.inr ⟨ht1', Or.inr ht2'⟩
    · have ih := mem_denoteIntervals_interIntervals M ht₁ h₂ d
      rw [ih]
      simp only [mem_denoteIntervals, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ⟨ht1', h2'⟩
        exact ⟨Or.inr ht1', h2'⟩
      · rintro ⟨hI | ht1', hJ | ht2'⟩
        · exact absurd ⟨hI, hJ⟩ (hIJ_empty hlt1)
        · exfalso
          obtain ⟨J', hJ', hdJ'⟩ := ht2'
          have := lt_trans hI.2 (lt_of_le_of_lt hle (hJt₂ J' hJ'))
          exact not_lt.mpr hdJ'.1 this
        · exact ⟨ht1', Or.inl hJ⟩
        · exact ⟨ht1', Or.inr ht2'⟩
    · have hgt : J.hi < I.hi := not_le.mp hle
      have ih := mem_denoteIntervals_interIntervals M h₁ ht₂ d
      simp only [mem_denoteIntervals, List.mem_cons, exists_eq_or_imp] at ih ⊢
      rw [hIJ hlt2, ih]
      constructor
      · rintro (⟨hI, hJ⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inl hI, Or.inl hJ⟩
        · exact ⟨h1, Or.inr h2⟩
      · rintro ⟨hI | ht1', hJ | ht2'⟩
        · exact Or.inl ⟨hI, hJ⟩
        · exact Or.inr ⟨Or.inl hI, ht2'⟩
        · exfalso
          obtain ⟨I', hI', hdI'⟩ := ht1'
          have := lt_trans hJ.2 (lt_trans hgt (hIt₁ I' hI'))
          exact not_lt.mpr hdI'.1 this
        · exact Or.inr ⟨Or.inr ht1', ht2'⟩
    · have hgt : J.hi < I.hi := not_le.mp hle
      have ih := mem_denoteIntervals_interIntervals M h₁ ht₂ d
      rw [ih]
      simp only [mem_denoteIntervals, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ⟨h1', ht2'⟩
        exact ⟨h1', Or.inr ht2'⟩
      · rintro ⟨hI | ht1', hJ | ht2'⟩
        · exact absurd ⟨hI, hJ⟩ (hIJ_empty hlt2)
        · exact ⟨Or.inl hI, ht2'⟩
        · exfalso
          obtain ⟨I', hI', hdI'⟩ := ht1'
          have := lt_trans hJ.2 (lt_trans hgt (hIt₁ I' hI'))
          exact not_lt.mpr hdI'.1 this
        · exact ⟨Or.inr ht1', ht2'⟩
termination_by L₁.length + L₂.length

/-- Semantics of `complIntervalsFrom`: elements with `cur ≤ emb d` not in `L`. -/
theorem mem_denoteIntervals_complIntervalsFrom (M : MonotonicAlgebra D E)
    (cur : E) {L : List (IntervalAtom E)}
    (hL : IsCanonicalIntervals L) (hcur : ∀ I ∈ L, cur ≤ I.lo) (d : D) :
    d ∈ denoteIntervals M (complIntervalsFrom cur L) ↔
      cur ≤ M.emb d ∧ d ∉ denoteIntervals M L := by
  induction L generalizing cur with
  | nil =>
    unfold complIntervalsFrom
    split_ifs with hlt
    · simp only [denoteIntervals, List.mem_singleton, exists_eq_left,
        MonotonicAlgebra.mem_intervalDenote, List.not_mem_nil, false_and, exists_false,
        not_false_eq_true, and_true, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, M.emb_lt_top d⟩⟩
    · have htop : cur = ⊤ := eq_top_iff.mpr (not_lt.mp hlt)
      subst htop
      simp only [denoteIntervals, List.not_mem_nil, false_and, exists_false, not_false_eq_true,
        and_true, Set.mem_ofPred_eq, false_iff, not_le]
      exact M.emb_lt_top d
  | cons I rest ih =>
    obtain ⟨hIrest, hrest⟩ := isCanonicalIntervals_cons_iff.mp hL
    have hI : cur ≤ I.lo := hcur I (by simp)
    have hIrest_le : ∀ J ∈ rest, I.hi ≤ J.lo := fun J hJ ↦ le_of_lt (hIrest J hJ)
    have ih' := ih I.hi hrest hIrest_le
    unfold complIntervalsFrom
    split_ifs with hlt
    · simp only [mem_denoteIntervals, List.mem_cons, exists_eq_or_imp, not_or] at ih' ⊢
      rw [ih']
      simp only [MonotonicAlgebra.mem_intervalDenote]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · refine ⟨h1, fun hI' ↦ not_lt.mpr hI'.1 h2, ?_⟩
          rintro ⟨J, hJ, hdJ⟩
          have := lt_trans h2 (lt_trans I.lt (hIrest J hJ))
          exact not_lt.mpr hdJ.1 this
        · exact ⟨le_trans hI (le_trans (le_of_lt I.lt) h1),
            fun hI' ↦ not_lt.mpr h1 hI'.2, h2⟩
      · rintro ⟨h1, hnotI, hnotrest⟩
        rcases lt_or_ge (M.emb d) I.lo with hd | hd
        · exact Or.inl ⟨h1, hd⟩
        · have hge : I.hi ≤ M.emb d := by
            by_contra hlt'
            exact hnotI ⟨hd, not_le.mp hlt'⟩
          exact Or.inr ⟨hge, hnotrest⟩
    · have hcur_eq : cur = I.lo := le_antisymm hI (not_lt.mp hlt)
      rw [ih']
      simp only [mem_denoteIntervals, List.mem_cons, exists_eq_or_imp, not_or,
        MonotonicAlgebra.mem_intervalDenote]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨le_trans hI (le_trans (le_of_lt I.lt) h1), fun hI' ↦ not_lt.mpr h1 hI'.2, h2⟩
      · rintro ⟨h1, hnotI, hnotrest⟩
        have hge : I.hi ≤ M.emb d := by
          by_contra hlt'
          exact hnotI ⟨hcur_eq ▸ h1, not_le.mp hlt'⟩
        exact ⟨hge, hnotrest⟩

/-- Semantics of `complIntervals`: exact complement of `denoteIntervals M L`. -/
theorem mem_denoteIntervals_complIntervals (M : MonotonicAlgebra D E)
    {L : List (IntervalAtom E)} (hL : IsCanonicalIntervals L) (d : D) :
    d ∈ denoteIntervals M (complIntervals L) ↔ d ∉ denoteIntervals M L := by
  rw [complIntervals, mem_denoteIntervals_complIntervalsFrom M ⊥ hL (fun _ _ ↦ bot_le) d]
  simp

/-- Canonical uniqueness theorem (`main.tex:613-615`): two canonical lists of intervals over a
monotonic algebra have the same denotation if and only if they are identical. -/
theorem canonicalIntervals_unique (M : MonotonicAlgebra D E)
    {L₁ L₂ : List (IntervalAtom E)}
    (h₁ : IsCanonicalIntervals L₁) (h₂ : IsCanonicalIntervals L₂)
    (heq : denoteIntervals M L₁ = denoteIntervals M L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons J t₂ =>
      exfalso
      obtain ⟨d, hd⟩ := M.intervalDenote_nonempty J
      have hmem : d ∈ denoteIntervals M (J :: t₂) := ⟨J, by simp, hd⟩
      rw [← heq] at hmem
      simp [denoteIntervals] at hmem
  | cons I t₁ ih =>
    cases L₂ with
    | nil =>
      exfalso
      obtain ⟨d, hd⟩ := M.intervalDenote_nonempty I
      have hmem : d ∈ denoteIntervals M (I :: t₁) := ⟨I, by simp, hd⟩
      rw [heq] at hmem
      simp [denoteIntervals] at hmem
    | cons J t₂ =>
      obtain ⟨hIt₁, ht₁⟩ := isCanonicalIntervals_cons_iff.mp h₁
      obtain ⟨hJt₂, ht₂⟩ := isCanonicalIntervals_cons_iff.mp h₂
      have hlo : I.lo = J.lo := by
        rcases lt_trichotomy I.lo J.lo with h | h | h
        · obtain ⟨d, hd1, hd2⟩ := M.exists_mem_Ico I.lo (min I.hi J.lo) (lt_min I.lt h)
          have hmem : d ∈ denoteIntervals M (I :: t₁) :=
            ⟨I, by simp, hd1, lt_of_lt_of_le hd2 (min_le_left _ _)⟩
          rw [heq] at hmem
          obtain ⟨K, hK, hdK⟩ := hmem
          have hJle : J.lo ≤ K.lo := by
            rcases List.mem_cons.mp hK with rfl | hK'
            · exact le_rfl
            · exact le_of_lt (lt_trans J.lt (hJt₂ K hK'))
          exact absurd (lt_of_lt_of_le hd2 (min_le_right _ _)) (not_lt.mpr (le_trans hJle hdK.1))
        · exact h
        · obtain ⟨d, hd1, hd2⟩ := M.exists_mem_Ico J.lo (min J.hi I.lo) (lt_min J.lt h)
          have hmem : d ∈ denoteIntervals M (J :: t₂) :=
            ⟨J, by simp, hd1, lt_of_lt_of_le hd2 (min_le_left _ _)⟩
          rw [← heq] at hmem
          obtain ⟨K, hK, hdK⟩ := hmem
          have hIle : I.lo ≤ K.lo := by
            rcases List.mem_cons.mp hK with rfl | hK'
            · exact le_rfl
            · exact le_of_lt (lt_trans I.lt (hIt₁ K hK'))
          exact absurd (lt_of_lt_of_le hd2 (min_le_right _ _)) (not_lt.mpr (le_trans hIle hdK.1))
      have hhi : I.hi = J.hi := by
        rcases lt_trichotomy I.hi J.hi with h | h | h
        · exfalso
          cases t₁ with
          | nil =>
            obtain ⟨d, hd1, hd2⟩ := M.exists_mem_Ico I.hi J.hi h
            have hmem : d ∈ denoteIntervals M (J :: t₂) :=
              ⟨J, by simp, le_trans (le_of_lt (hlo ▸ I.lt)) hd1, hd2⟩
            rw [← heq] at hmem
            obtain ⟨K, hK, hdK⟩ := hmem
            simp only [List.mem_singleton] at hK
            subst hK
            exact not_lt.mpr hd1 hdK.2
          | cons I₂ t₁' =>
            have hIhiI₂ : I.hi < I₂.lo := hIt₁ I₂ (by simp)
            obtain ⟨d, hd1, hd2⟩ := M.exists_mem_Ico I.hi (min J.hi I₂.lo) (lt_min h hIhiI₂)
            have hmem : d ∈ denoteIntervals M (J :: t₂) :=
              ⟨J, by simp, le_trans (le_of_lt (hlo ▸ I.lt)) hd1,
                lt_of_lt_of_le hd2 (min_le_left _ _)⟩
            rw [← heq] at hmem
            obtain ⟨K, hK, hdK⟩ := hmem
            rcases List.mem_cons.mp hK with rfl | hK'
            · exact not_lt.mpr hd1 hdK.2
            · have hI₂le : I₂.lo ≤ K.lo := by
                rcases List.mem_cons.mp hK' with rfl | hK''
                · exact le_rfl
                · have hI₂rest := (isCanonicalIntervals_cons_iff.mp ht₁).1 K hK''
                  exact le_of_lt (lt_trans I₂.lt hI₂rest)
              exact not_lt.mpr (le_trans hI₂le hdK.1) (lt_of_lt_of_le hd2 (min_le_right _ _))
        · exact h
        · exfalso
          cases t₂ with
          | nil =>
            obtain ⟨d, hd1, hd2⟩ := M.exists_mem_Ico J.hi I.hi h
            have hmem : d ∈ denoteIntervals M (I :: t₁) :=
              ⟨I, by simp, le_trans (le_of_lt (hlo.symm ▸ J.lt)) hd1, hd2⟩
            rw [heq] at hmem
            obtain ⟨K, hK, hdK⟩ := hmem
            simp only [List.mem_singleton] at hK
            subst hK
            exact not_lt.mpr hd1 hdK.2
          | cons J₂ t₂' =>
            have hJhiJ₂ : J.hi < J₂.lo := hJt₂ J₂ (by simp)
            obtain ⟨d, hd1, hd2⟩ := M.exists_mem_Ico J.hi (min I.hi J₂.lo) (lt_min h hJhiJ₂)
            have hmem : d ∈ denoteIntervals M (I :: t₁) :=
              ⟨I, by simp, le_trans (le_of_lt (hlo.symm ▸ J.lt)) hd1,
                lt_of_lt_of_le hd2 (min_le_left _ _)⟩
            rw [heq] at hmem
            obtain ⟨K, hK, hdK⟩ := hmem
            rcases List.mem_cons.mp hK with rfl | hK'
            · exact not_lt.mpr hd1 hdK.2
            · have hJ₂le : J₂.lo ≤ K.lo := by
                rcases List.mem_cons.mp hK' with rfl | hK''
                · exact le_rfl
                · have hJ₂rest := (isCanonicalIntervals_cons_iff.mp ht₂).1 K hK''
                  exact le_of_lt (lt_trans J₂.lt hJ₂rest)
              exact not_lt.mpr (le_trans hJ₂le hdK.1) (lt_of_lt_of_le hd2 (min_le_right _ _))
      have hIJ : I = J := IntervalAtom.ext hlo hhi
      subst hIJ
      have htail : denoteIntervals M t₁ = denoteIntervals M t₂ := by
        ext d
        constructor
        · intro hd
          obtain ⟨K, hK, hdK⟩ := hd
          have hmem : d ∈ denoteIntervals M (I :: t₁) := ⟨K, List.mem_cons_of_mem I hK, hdK⟩
          rw [heq] at hmem
          obtain ⟨K', hK', hdK'⟩ := hmem
          rcases List.mem_cons.mp hK' with rfl | hK''
          · exact absurd (lt_trans hdK'.2 (hIt₁ K hK)) (not_lt.mpr hdK.1)
          · exact ⟨K', hK'', hdK'⟩
        · intro hd
          obtain ⟨K, hK, hdK⟩ := hd
          have hmem : d ∈ denoteIntervals M (I :: t₂) := ⟨K, List.mem_cons_of_mem I hK, hdK⟩
          rw [← heq] at hmem
          obtain ⟨K', hK', hdK'⟩ := hmem
          rcases List.mem_cons.mp hK' with rfl | hK''
          · exact absurd (lt_trans hdK'.2 (hJt₂ K hK)) (not_lt.mpr hdK.1)
          · exact ⟨K', hK'', hdK'⟩
      exact congrArg (I :: ·) (ih ht₁ ht₂ htail)

end IntervalSemantics

/-! ### Negation, NNF, DNF, and Lemmas `obsrv:basic_monotonic`, `lemma:dnf_monotonic`,
`lem:conjunction-in-monotonic` -/

section MonotonicFormulas

variable {D E : Type*} [LinearOrder E] [OrderBot E] [OrderTop E]

/-- Negation of a single atomic interval as at most two strictly separated intervals. -/
@[expose] def negInterval (I : IntervalAtom E) : List (IntervalAtom E) :=
  complIntervals [I]

/-- `negInterval I` has at most `2` atomic intervals (`main.tex:351`). -/
theorem length_negInterval_le_two (I : IntervalAtom E) : (negInterval I).length ≤ 2 :=
  length_complIntervals_le [I]

/-- `negInterval I` is canonical. -/
theorem isCanonicalIntervals_negInterval (I : IntervalAtom E) :
    IsCanonicalIntervals (negInterval I) :=
  isCanonicalIntervals_complIntervals (List.pairwise_singleton _ _)

/-- Semantics of `negInterval I` is the complement of `M.intervalDenote I`. -/
theorem mem_denoteIntervals_negInterval (M : MonotonicAlgebra D E) (I : IntervalAtom E) (d : D) :
    d ∈ denoteIntervals M (negInterval I) ↔ d ∉ M.intervalDenote I := by
  rw [negInterval, mem_denoteIntervals_complIntervals M (List.pairwise_singleton _ _)]
  simp [denoteIntervals]

/-- Every monotonic algebra satisfies `HasDisjointBasicNegation` (each negated interval is a
disjoint union of at most two atomic intervals). -/
def MonotonicAlgebra.hasDisjointBasicNegation (M : MonotonicAlgebra D E) :
    BoolFormula.HasDisjointBasicNegation M.intervalDenote where
  negParts I := (negInterval I).map BoolFormula.atom
  parts_basic I φ hφ := by
    obtain ⟨J, _, rfl⟩ := List.mem_map.mp hφ
    exact .atomic (.atom J)
  parts_pairwise_disjoint I := by
    have hcan := isCanonicalIntervals_negInterval I
    rw [List.pairwise_map]
    refine hcan.imp ?_
    intro J₁ J₂ hlt
    rw [Set.disjoint_left]
    intro d hd1 hd2
    simp only [BoolFormula.denote_atom, MonotonicAlgebra.mem_intervalDenote] at hd1 hd2
    exact not_lt.mpr hd2.1 (lt_trans hd1.2 hlt)
  denote_parts I d := by
    rw [Set.mem_compl_iff, ← mem_denoteIntervals_negInterval M I d]
    simp [denoteIntervals]

/-- Negation-free formulas over atomic predicates. -/
def IsNegFree {Atom : Type*} : BoolFormula Atom → Prop
  | .bot => True
  | .top => True
  | .atom _ => True
  | .not _ => False
  | .and φ ψ => IsNegFree φ ∧ IsNegFree ψ
  | .or φ ψ => IsNegFree φ ∧ IsNegFree ψ

@[simp] theorem isNegFree_bot {Atom : Type*} : IsNegFree (.bot : BoolFormula Atom) := by trivial
@[simp] theorem isNegFree_top {Atom : Type*} : IsNegFree (.top : BoolFormula Atom) := by trivial
@[simp] theorem isNegFree_atom {Atom : Type*} (a : Atom) : IsNegFree (.atom a) := by trivial
@[simp] theorem isNegFree_not {Atom : Type*} (φ : BoolFormula Atom) :
    IsNegFree (.not φ) ↔ False := Iff.rfl
@[simp] theorem isNegFree_and {Atom : Type*} (φ ψ : BoolFormula Atom) :
    IsNegFree (.and φ ψ) ↔ IsNegFree φ ∧ IsNegFree ψ := Iff.rfl
@[simp] theorem isNegFree_or {Atom : Type*} (φ ψ : BoolFormula Atom) :
    IsNegFree (.or φ ψ) ↔ IsNegFree φ ∧ IsNegFree ψ := Iff.rfl

/-- Number of atomic leaves (`bot`, `top`, `atom`) in a formula. -/
def leafCount {Atom : Type*} : BoolFormula Atom → ℕ
  | .bot => 1
  | .top => 1
  | .atom _ => 1
  | .not φ => leafCount φ
  | .and φ ψ => leafCount φ + leafCount ψ
  | .or φ ψ => leafCount φ + leafCount ψ

/-- For a negation-free formula, `size φ = 2 * leafCount φ - 1`. -/
theorem size_eq_two_mul_leafCount_sub_one {Atom : Type*} {φ : BoolFormula Atom}
    (h : IsNegFree φ) : φ.size = 2 * leafCount φ - 1 := by
  induction φ with
  | bot => simp [leafCount]
  | top => simp [leafCount]
  | atom _ => simp [leafCount]
  | not _ => exact False.elim h
  | and φ ψ ih₁ ih₂ =>
    have h1 := ih₁ h.1
    have h2 := ih₂ h.2
    have hp1 : 0 < φ.size := φ.size_pos
    have hp2 : 0 < ψ.size := ψ.size_pos
    simp only [BoolFormula.size_and, leafCount] at h1 h2 hp1 hp2 ⊢
    omega
  | or φ ψ ih₁ ih₂ =>
    have h1 := ih₁ h.1
    have h2 := ih₂ h.2
    have hp1 : 0 < φ.size := φ.size_pos
    have hp2 : 0 < ψ.size := ψ.size_pos
    simp only [BoolFormula.size_or, leafCount] at h1 h2 hp1 hp2 ⊢
    omega

/-- Convert a formula over a monotonic algebra to negation-free NNF by pushing negations inward
and replacing each negated interval with `negInterval` (`main.tex:372-375`). -/
@[expose] def toNNF (pos : Bool) : BoolFormula (IntervalAtom E) → BoolFormula (IntervalAtom E)
  | .bot => if pos then .bot else .top
  | .top => if pos then .top else .bot
  | .atom I => if pos then .atom I else BoolFormula.disjList ((negInterval I).map BoolFormula.atom)
  | .not φ => toNNF (!pos) φ
  | .and φ ψ =>
    if pos then .and (toNNF true φ) (toNNF true ψ)
    else .or (toNNF false φ) (toNNF false ψ)
  | .or φ ψ =>
    if pos then .or (toNNF true φ) (toNNF true ψ)
    else .and (toNNF false φ) (toNNF false ψ)

omit [OrderBot E] [OrderTop E] in
/-- Helper: `disjList` of atoms is negation-free. -/
private theorem isNegFree_disjList_atoms (L : List (IntervalAtom E)) :
    IsNegFree (BoolFormula.disjList (L.map BoolFormula.atom)) := by
  induction L with
  | nil => simp
  | cons I rest ih =>
    cases rest with
    | nil => simp
    | cons J tail => exact ⟨by simp, ih⟩

/-- `toNNF` always outputs a negation-free formula. -/
theorem isNegFree_toNNF (pos : Bool) (φ : BoolFormula (IntervalAtom E)) :
    IsNegFree (toNNF pos φ) := by
  induction φ generalizing pos with
  | bot => cases pos <;> simp [toNNF]
  | top => cases pos <;> simp [toNNF]
  | atom I =>
    cases pos
    · exact isNegFree_disjList_atoms (negInterval I)
    · simp [toNNF]
  | not φ ih => exact ih (!pos)
  | and φ ψ ih₁ ih₂ =>
    cases pos
    · exact ⟨ih₁ false, ih₂ false⟩
    · exact ⟨ih₁ true, ih₂ true⟩
  | or φ ψ ih₁ ih₂ =>
    cases pos
    · exact ⟨ih₁ false, ih₂ false⟩
    · exact ⟨ih₁ true, ih₂ true⟩

/-- Semantics of `toNNF`: positive polarity preserves denotation, negative polarity complements. -/
theorem denote_toNNF (M : MonotonicAlgebra D E) (pos : Bool)
    (φ : BoolFormula (IntervalAtom E)) :
    (toNNF pos φ).denote M.intervalDenote =
      if pos then φ.denote M.intervalDenote else (φ.denote M.intervalDenote)ᶜ := by
  induction φ generalizing pos with
  | bot => cases pos <;> simp [toNNF]
  | top => cases pos <;> simp [toNNF]
  | atom I =>
    cases pos
    · ext d
      simp only [toNNF, Bool.false_eq_true, ↓reduceIte, BoolFormula.mem_denote_disjList,
        List.mem_map, BoolFormula.denote_atom, Set.mem_compl_iff]
      rw [← mem_denoteIntervals_negInterval M I d]
      simp only [mem_denoteIntervals]
      constructor
      · rintro ⟨_, ⟨J, hJ, rfl⟩, hd⟩
        simp only [BoolFormula.denote_atom] at hd
        exact ⟨J, hJ, hd⟩
      · rintro ⟨J, hJ, hd⟩
        exact ⟨.atom J, ⟨J, hJ, rfl⟩, by simpa using hd⟩
    · simp [toNNF]
  | not φ ih =>
    cases pos <;> simp [toNNF, ih]
  | and φ ψ ih₁ ih₂ =>
    cases pos
    · simp [toNNF, ih₁ false, ih₂ false]
    · simp [toNNF, ih₁ true, ih₂ true]
  | or φ ψ ih₁ ih₂ =>
    cases pos
    · simp [toNNF, ih₁ false, ih₂ false]
    · simp [toNNF, ih₁ true, ih₂ true]

/-- Leaf-count bound for `toNNF`: `leafCount (toNNF true φ) ≤ φ.size` and
`leafCount (toNNF false φ) ≤ φ.size + 1`. -/
theorem leafCount_toNNF_le (pos : Bool) (φ : BoolFormula (IntervalAtom E)) :
    leafCount (toNNF pos φ) ≤ if pos then φ.size else φ.size + 1 := by
  induction φ generalizing pos with
  | bot => cases pos <;> simp [toNNF, leafCount]
  | top => cases pos <;> simp [toNNF, leafCount]
  | atom I =>
    cases pos
    · simp only [toNNF, Bool.false_eq_true, ↓reduceIte, BoolFormula.size_atom]
      have hlen := length_negInterval_le_two I
      have hlc : ∀ L : List (IntervalAtom E),
          leafCount (BoolFormula.disjList (L.map BoolFormula.atom)) = max 1 L.length := by
        intro L
        induction L with
        | nil => simp [leafCount]
        | cons J rest ihr =>
          cases rest with
          | nil => simp [leafCount]
          | cons K tail =>
            simp only [List.map_cons, BoolFormula.disjList_cons_cons, leafCount,
              List.length_cons] at ihr ⊢
            omega
      rw [hlc]
      omega
    · simp [toNNF, leafCount]
  | not φ ih =>
    cases pos
    · have := ih true
      simp only [toNNF, Bool.not_false, Bool.false_eq_true, BoolFormula.size_not,
        ↓reduceIte] at this ⊢
      omega
    · have := ih false
      simp only [toNNF, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        BoolFormula.size_not] at this ⊢
      omega
  | and φ ψ ih₁ ih₂ =>
    cases pos
    · have h1 := ih₁ false
      have h2 := ih₂ false
      simp only [toNNF, Bool.false_eq_true, ↓reduceIte, leafCount,
        BoolFormula.size_and] at h1 h2 ⊢
      omega
    · have h1 := ih₁ true
      have h2 := ih₂ true
      simp only [toNNF, ↓reduceIte, leafCount, BoolFormula.size_and] at h1 h2 ⊢
      omega
  | or φ ψ ih₁ ih₂ =>
    cases pos
    · have h1 := ih₁ false
      have h2 := ih₂ false
      simp only [toNNF, Bool.false_eq_true, ↓reduceIte, leafCount,
        BoolFormula.size_or] at h1 h2 ⊢
      omega
    · have h1 := ih₁ true
      have h2 := ih₂ true
      simp only [toNNF, ↓reduceIte, leafCount, BoolFormula.size_or] at h1 h2 ⊢
      omega

/-- Exact size bound from the proof of Lemma `lemma:dnf_monotonic` (`main.tex:374`):
`|toNNF true φ| ≤ 2 * |φ|`. -/
theorem size_toNNF_true_le (φ : BoolFormula (IntervalAtom E)) :
    (toNNF true φ).size ≤ 2 * φ.size := by
  have h1 := size_eq_two_mul_leafCount_sub_one (isNegFree_toNNF true φ)
  have h2 := leafCount_toNNF_le true φ
  simp only [↓reduceIte] at h2
  omega

/-- Convert a negation-free monotonic formula recursively to its canonical interval list
(`main.tex:375-393`). -/
@[expose] def nnfToCanonical : BoolFormula (IntervalAtom E) → List (IntervalAtom E)
  | .bot => []
  | .top => if h : (⊥ : E) < ⊤ then [⟨⊥, ⊤, h⟩] else []
  | .atom I => [I]
  | .not _ => []
  | .or φ ψ => unionIntervals (nnfToCanonical φ) (nnfToCanonical ψ)
  | .and φ ψ => interIntervals (nnfToCanonical φ) (nnfToCanonical ψ)

/-- `nnfToCanonical` always outputs a canonical interval list. -/
theorem isCanonicalIntervals_nnfToCanonical (φ : BoolFormula (IntervalAtom E)) :
    IsCanonicalIntervals (nnfToCanonical φ) := by
  induction φ with
  | bot => exact List.Pairwise.nil
  | top =>
    unfold nnfToCanonical
    split_ifs
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
  | atom _ => exact List.pairwise_singleton _ _
  | not _ => exact List.Pairwise.nil
  | or _ _ _ ih₂ => exact isCanonicalIntervals_unionIntervals _ ih₂
  | and _ _ ih₁ ih₂ => exact isCanonicalIntervals_interIntervals ih₁ ih₂

/-- Length of `nnfToCanonical φ` is at most `leafCount φ`. -/
theorem length_nnfToCanonical_le_leafCount (φ : BoolFormula (IntervalAtom E)) :
    (nnfToCanonical φ).length ≤ leafCount φ := by
  induction φ with
  | bot => simp [nnfToCanonical, leafCount]
  | top =>
    unfold nnfToCanonical
    split_ifs <;> simp [leafCount]
  | atom _ => simp [nnfToCanonical, leafCount]
  | not _ => simp [nnfToCanonical]
  | or φ ψ ih₁ ih₂ =>
    have h := length_unionIntervals_le (nnfToCanonical φ) (nnfToCanonical ψ)
    simp only [nnfToCanonical, leafCount]
    omega
  | and φ ψ ih₁ ih₂ =>
    have h := length_interIntervals_le (nnfToCanonical φ) (nnfToCanonical ψ)
    simp only [nnfToCanonical, leafCount]
    omega

/-- Semantics of `nnfToCanonical` on negation-free formulas. -/
theorem denoteIntervals_nnfToCanonical (M : MonotonicAlgebra D E)
    {φ : BoolFormula (IntervalAtom E)} (h : IsNegFree φ) :
    denoteIntervals M (nnfToCanonical φ) = φ.denote M.intervalDenote := by
  induction φ with
  | bot => ext d; simp [nnfToCanonical, denoteIntervals]
  | top =>
    ext d
    unfold nnfToCanonical
    split_ifs with hlt
    · simp only [denoteIntervals, List.mem_singleton, exists_eq_left,
        MonotonicAlgebra.mem_intervalDenote, BoolFormula.denote_top, Set.mem_univ, iff_true,
        Set.mem_ofPred_eq]
      exact ⟨bot_le, M.emb_lt_top d⟩
    · exfalso
      exact hlt (lt_of_le_of_lt bot_le (M.emb_lt_top d))
  | atom I => ext d; simp [nnfToCanonical, denoteIntervals]
  | not _ => exact False.elim h
  | or φ ψ ih₁ ih₂ =>
    ext d
    simp only [nnfToCanonical, mem_denoteIntervals_unionIntervals, ih₁ h.1, ih₂ h.2,
      BoolFormula.denote_or, Set.mem_union]
  | and φ ψ ih₁ ih₂ =>
    ext d
    simp only [nnfToCanonical,
      mem_denoteIntervals_interIntervals M (isCanonicalIntervals_nnfToCanonical φ)
        (isCanonicalIntervals_nnfToCanonical ψ),
      ih₁ h.1, ih₂ h.2, BoolFormula.denote_and, Set.mem_inter_iff]

/-- Canonical sorted list of disjoint intervals representing an arbitrary monotonic formula
(Definition, `main.tex:609-615`). -/
@[expose] def toCanonicalIntervals (φ : BoolFormula (IntervalAtom E)) : List (IntervalAtom E) :=
  nnfToCanonical (toNNF true φ)

/-- Canonical simplified DNF formula representing an arbitrary monotonic formula
(Definition, `main.tex:609-615`). -/
@[expose] def canonicalFormula (φ : BoolFormula (IntervalAtom E)) : BoolFormula (IntervalAtom E) :=
  BoolFormula.disjList ((toCanonicalIntervals φ).map BoolFormula.atom)

/-- `toCanonicalIntervals φ` is canonical. -/
theorem isCanonicalIntervals_toCanonicalIntervals (φ : BoolFormula (IntervalAtom E)) :
    IsCanonicalIntervals (toCanonicalIntervals φ) :=
  isCanonicalIntervals_nnfToCanonical (toNNF true φ)

/-- `toCanonicalIntervals φ` has exact semantics equal to `φ`. -/
theorem denoteIntervals_toCanonicalIntervals (M : MonotonicAlgebra D E)
    (φ : BoolFormula (IntervalAtom E)) :
    denoteIntervals M (toCanonicalIntervals φ) = φ.denote M.intervalDenote := by
  rw [toCanonicalIntervals, denoteIntervals_nnfToCanonical M (isNegFree_toNNF true φ),
    denote_toNNF]
  simp

/-- `canonicalFormula φ` is semantically equivalent to `φ`. -/
theorem denote_canonicalFormula (M : MonotonicAlgebra D E) (φ : BoolFormula (IntervalAtom E)) :
    (canonicalFormula φ).denote M.intervalDenote = φ.denote M.intervalDenote := by
  ext d
  rw [canonicalFormula, BoolFormula.mem_denote_disjList,
    ← denoteIntervals_toCanonicalIntervals M φ, mem_denoteIntervals]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨I, hI, rfl⟩, hd⟩
    simp only [BoolFormula.denote_atom] at hd
    exact ⟨I, hI, hd⟩
  · rintro ⟨I, hI, hd⟩
    exact ⟨.atom I, ⟨I, hI, rfl⟩, by simpa using hd⟩

/-- `canonicalFormula φ` is in DNF. -/
theorem isDNF_canonicalFormula (φ : BoolFormula (IntervalAtom E)) :
    (canonicalFormula φ).IsDNF := by
  refine BoolFormula.isDNF_disjList ?_
  intro ψ hψ
  obtain ⟨I, _, rfl⟩ := List.mem_map.mp hψ
  exact .basic (.atomic (.atom I))

/-- Number of intervals in `toCanonicalIntervals φ` is at most `φ.size`. -/
theorem length_toCanonicalIntervals_le (φ : BoolFormula (IntervalAtom E)) :
    (toCanonicalIntervals φ).length ≤ φ.size := by
  calc (toCanonicalIntervals φ).length
      ≤ leafCount (toNNF true φ) := length_nnfToCanonical_le_leafCount _
    _ ≤ φ.size := by simpa using leafCount_toNNF_le true φ

/-- `canonicalFormula φ` equals the disjunction of `toCanonicalIntervals φ`. -/
theorem canonicalFormula_eq_disjList (φ : BoolFormula (IntervalAtom E)) :
    canonicalFormula φ = BoolFormula.disjList ((toCanonicalIntervals φ).map BoolFormula.atom) := by
  rfl

/-- Parse-tree size of `canonicalFormula φ` is at most `2 * φ.size`. -/
theorem size_canonicalFormula_le (φ : BoolFormula (IntervalAtom E)) :
    (canonicalFormula φ).size ≤ 2 * φ.size := by
  have hat : ∀ ψ ∈ (toCanonicalIntervals φ).map BoolFormula.atom, ψ.IsAtomic := by
    intro ψ hψ
    obtain ⟨I, _, rfl⟩ := List.mem_map.mp hψ
    exact .atom I
  rw [canonicalFormula, BoolFormula.size_disjList_atomic hat]
  simp only [List.map_eq_nil_iff, List.length_map]
  have hlen := length_toCanonicalIntervals_le φ
  have hpos := φ.size_pos
  split_ifs <;> omega

/-- Effective Boolean algebra induced by a monotonic algebra `M`, using `toCanonicalIntervals`
for computable satisfiability testing (`main.tex:577-579`). -/
def MonotonicAlgebra.toEBA (M : MonotonicAlgebra D E) :
    EffectiveBooleanAlgebra D (BoolFormula (IntervalAtom E)) :=
  BoolFormula.toEffectiveBooleanAlgebra M.intervalDenote M.decMemInterval
    (fun φ ↦
      if h : (toCanonicalIntervals φ).isEmpty then
        isFalse (by
          rw [← denoteIntervals_toCanonicalIntervals M φ]
          have hnil : toCanonicalIntervals φ = [] := List.isEmpty_iff.mp h
          rw [hnil]
          rintro ⟨d, I, hI, _⟩
          simp at hI)
      else
        isTrue (by
          rw [← denoteIntervals_toCanonicalIntervals M φ]
          cases hlist : toCanonicalIntervals φ with
          | nil => simp [hlist] at h
          | cons I rest =>
            obtain ⟨d, hd⟩ := M.intervalDenote_nonempty I
            exact ⟨d, I, by simp, hd⟩))

@[simp] theorem MonotonicAlgebra.toEBA_denote (M : MonotonicAlgebra D E)
    (φ : BoolFormula (IntervalAtom E)) :
    M.toEBA.denote φ = φ.denote M.intervalDenote := by simp [MonotonicAlgebra.toEBA]

@[simp] theorem MonotonicAlgebra.toEBA_bot (M : MonotonicAlgebra D E) :
    M.toEBA.bot = .bot := by simp [MonotonicAlgebra.toEBA]

@[simp] theorem MonotonicAlgebra.toEBA_top (M : MonotonicAlgebra D E) :
    M.toEBA.top = .top := by simp [MonotonicAlgebra.toEBA]

@[simp] theorem MonotonicAlgebra.toEBA_or (M : MonotonicAlgebra D E)
    (φ ψ : BoolFormula (IntervalAtom E)) :
    M.toEBA.or φ ψ = .or φ ψ := by simp [MonotonicAlgebra.toEBA]

@[simp] theorem MonotonicAlgebra.toEBA_and (M : MonotonicAlgebra D E)
    (φ ψ : BoolFormula (IntervalAtom E)) :
    M.toEBA.and φ ψ = .and φ ψ := by simp [MonotonicAlgebra.toEBA]

@[simp] theorem MonotonicAlgebra.toEBA_not (M : MonotonicAlgebra D E)
    (φ : BoolFormula (IntervalAtom E)) :
    M.toEBA.not φ = .not φ := by simp [MonotonicAlgebra.toEBA]

/-- Lemma `obsrv:basic_monotonic` (`main.tex:346-352`), Part 1: the conjunction of two atomic
predicates over a monotonic algebra is semantically equivalent to a single atomic predicate. -/
theorem obsrv_basic_monotonic_and (M : MonotonicAlgebra D E)
    {φ₁ φ₂ : BoolFormula (IntervalAtom E)} (h₁ : φ₁.IsAtomic) (h₂ : φ₂.IsAtomic) :
    ∃ χ : BoolFormula (IntervalAtom E), χ.IsAtomic ∧
      χ.denote M.intervalDenote = (BoolFormula.and φ₁ φ₂).denote M.intervalDenote := by
  cases h₁ with
  | bot => exact ⟨.bot, .bot, by simp⟩
  | top => exact ⟨φ₂, h₂, by simp⟩
  | atom I =>
    cases h₂ with
    | bot => exact ⟨.bot, .bot, by simp⟩
    | top => exact ⟨.atom I, .atom I, by simp⟩
    | atom J =>
      by_cases hlt : max I.lo J.lo < min I.hi J.hi
      · refine ⟨.atom ⟨max I.lo J.lo, min I.hi J.hi, hlt⟩, .atom _, ?_⟩
        ext d
        simp [MonotonicAlgebra.mem_intervalDenote, max_le_iff, lt_min_iff]
        tauto
      · refine ⟨.bot, .bot, ?_⟩
        ext d
        simp only [BoolFormula.denote_bot, BoolFormula.denote_and, BoolFormula.denote_atom,
          Set.mem_empty_iff_false, Set.mem_inter_iff, MonotonicAlgebra.mem_intervalDenote,
          false_iff]
        rintro ⟨⟨hdI1, hdI2⟩, ⟨hdJ1, hdJ2⟩⟩
        exact hlt (lt_of_le_of_lt (max_le hdI1 hdJ1) (lt_min hdI2 hdJ2))

/-- Lemma `obsrv:basic_monotonic` (`main.tex:346-352`), Part 2: inductively, any basic formula
(conjunction of atomic predicates) over a monotonic algebra is equivalent to an atomic predicate. -/
theorem obsrv_basic_monotonic_basic (M : MonotonicAlgebra D E)
    {φ : BoolFormula (IntervalAtom E)} (h : φ.IsBasic) :
    ∃ χ : BoolFormula (IntervalAtom E), χ.IsAtomic ∧
      χ.denote M.intervalDenote = φ.denote M.intervalDenote := by
  induction h with
  | atomic ha => exact ⟨_, ha, rfl⟩
  | and _ _ ih₁ ih₂ =>
    obtain ⟨χ₁, hχ₁, heq₁⟩ := ih₁
    obtain ⟨χ₂, hχ₂, heq₂⟩ := ih₂
    obtain ⟨χ, hχ, heq⟩ := obsrv_basic_monotonic_and M hχ₁ hχ₂
    refine ⟨χ, hχ, ?_⟩
    rw [heq, BoolFormula.denote_and, heq₁, heq₂, BoolFormula.denote_and]

/-- Lemma `obsrv:basic_monotonic` (`main.tex:346-352`), Part 3: the negation of an atomic predicate
over a monotonic algebra is equivalent to a disjunction of at most `2` atomic predicates. -/
theorem obsrv_basic_monotonic_not (M : MonotonicAlgebra D E)
    {φ : BoolFormula (IntervalAtom E)} (h : φ.IsAtomic) :
    ∃ L : List (BoolFormula (IntervalAtom E)),
      L.length ≤ 2 ∧ (∀ χ ∈ L, χ.IsAtomic) ∧
      (BoolFormula.disjList L).denote M.intervalDenote =
        (BoolFormula.not φ).denote M.intervalDenote := by
  cases h with
  | bot => exact ⟨[.top], by simp, by simp [BoolFormula.IsAtomic.top], by simp⟩
  | top => exact ⟨[.bot], by simp, by simp [BoolFormula.IsAtomic.bot], by simp⟩
  | atom I =>
    refine ⟨(negInterval I).map BoolFormula.atom, ?_, ?_, ?_⟩
    · simpa using length_negInterval_le_two I
    · intro χ hχ
      obtain ⟨J, _, rfl⟩ := List.mem_map.mp hχ
      exact .atom J
    · ext d
      rw [BoolFormula.mem_denote_disjList, BoolFormula.denote_not, BoolFormula.denote_atom,
        Set.mem_compl_iff, ← mem_denoteIntervals_negInterval M I d, mem_denoteIntervals]
      simp only [List.mem_map]
      constructor
      · rintro ⟨_, ⟨J, hJ, rfl⟩, hd⟩
        simp only [BoolFormula.denote_atom] at hd
        exact ⟨J, hJ, hd⟩
      · rintro ⟨J, hJ, hd⟩
        exact ⟨.atom J, ⟨J, hJ, rfl⟩, by simpa using hd⟩

/-- Lemma `lemma:dnf_monotonic` (`main.tex:365-395`): every general formula `ψ` over a monotonic
algebra has an equivalent DNF formula `ψ_d` of size linear in `|ψ|` (`|ψ_d| ≤ 2 * |ψ|`, with at
most `|ψ|` disjoint atomic intervals). -/
theorem lemma_dnf_monotonic (M : MonotonicAlgebra D E) (ψ : BoolFormula (IntervalAtom E)) :
    ∃ ψd : BoolFormula (IntervalAtom E),
      ψd.IsDNF ∧ ψd.denote M.intervalDenote = ψ.denote M.intervalDenote ∧
      ψd.size ≤ 2 * ψ.size :=
  ⟨canonicalFormula ψ, isDNF_canonicalFormula ψ, denote_canonicalFormula M ψ,
    size_canonicalFormula_le ψ⟩

/-- Canonical uniqueness of monotonic predicate representations (`main.tex:609-615`): two formulas
have the same semantics iff they have identical canonical interval lists. -/
theorem denote_eq_iff_toCanonicalIntervals_eq (M : MonotonicAlgebra D E)
    (φ₁ φ₂ : BoolFormula (IntervalAtom E)) :
    φ₁.denote M.intervalDenote = φ₂.denote M.intervalDenote ↔
      toCanonicalIntervals φ₁ = toCanonicalIntervals φ₂ := by
  constructor
  · intro heq
    apply canonicalIntervals_unique M (isCanonicalIntervals_toCanonicalIntervals φ₁)
      (isCanonicalIntervals_toCanonicalIntervals φ₂)
    rw [denoteIntervals_toCanonicalIntervals, denoteIntervals_toCanonicalIntervals, heq]
  · intro heq
    rw [← denoteIntervals_toCanonicalIntervals M φ₁, ← denoteIntervals_toCanonicalIntervals M φ₂,
      heq]

/-- Two formulas over a monotonic algebra have the same semantics iff their canonical DNF formulas
are syntactically identical. -/
theorem denote_eq_iff_canonicalFormula_eq (M : MonotonicAlgebra D E)
    (φ₁ φ₂ : BoolFormula (IntervalAtom E)) :
    φ₁.denote M.intervalDenote = φ₂.denote M.intervalDenote ↔
      canonicalFormula φ₁ = canonicalFormula φ₂ := by
  constructor
  · intro heq
    rw [canonicalFormula, canonicalFormula,
      (denote_eq_iff_toCanonicalIntervals_eq M φ₁ φ₂).mp heq]
  · intro heq
    rw [← denote_canonicalFormula M φ₁, ← denote_canonicalFormula M φ₂, heq]

/-- Lemma `lem:conjunction-in-monotonic` (`main.tex:569-581`), Part 1: the canonical DNF of
`ψ₁ ∧ ψ₂` over a monotonic algebra has at most `|ψ₁| + |ψ₂|` intervals and parse-tree size at
most `2 * (|ψ₁| + |ψ₂|)` (linear in `|ψ₁| + |ψ₂|`). -/
theorem lem_conjunction_in_monotonic_size (M : MonotonicAlgebra D E)
    (ψ₁ ψ₂ : BoolFormula (IntervalAtom E)) :
    ∃ ψd : BoolFormula (IntervalAtom E),
      ψd.IsDNF ∧
      ψd.denote M.intervalDenote = (BoolFormula.and ψ₁ ψ₂).denote M.intervalDenote ∧
      ψd.size ≤ 2 * (ψ₁.size + ψ₂.size) := by
  let L := interIntervals (toCanonicalIntervals ψ₁) (toCanonicalIntervals ψ₂)
  refine ⟨BoolFormula.disjList (L.map BoolFormula.atom), ?_, ?_, ?_⟩
  · refine BoolFormula.isDNF_disjList ?_
    intro χ hχ
    obtain ⟨I, _, rfl⟩ := List.mem_map.mp hχ
    exact .basic (.atomic (.atom I))
  · ext d
    rw [BoolFormula.mem_denote_disjList, BoolFormula.denote_and, Set.mem_inter_iff,
      ← denoteIntervals_toCanonicalIntervals M ψ₁, ← denoteIntervals_toCanonicalIntervals M ψ₂,
      ← mem_denoteIntervals_interIntervals M (isCanonicalIntervals_toCanonicalIntervals ψ₁)
        (isCanonicalIntervals_toCanonicalIntervals ψ₂)]
    simp only [mem_denoteIntervals, List.mem_map, L]
    constructor
    · rintro ⟨_, ⟨I, hI, rfl⟩, hd⟩
      simp only [BoolFormula.denote_atom] at hd
      exact ⟨I, hI, hd⟩
    · rintro ⟨I, hI, hd⟩
      exact ⟨.atom I, ⟨I, hI, rfl⟩, by simpa using hd⟩
  · have hat : ∀ χ ∈ L.map BoolFormula.atom, χ.IsAtomic := by
      intro χ hχ
      obtain ⟨I, _, rfl⟩ := List.mem_map.mp hχ
      exact .atom I
    rw [BoolFormula.size_disjList_atomic hat]
    simp only [List.map_eq_nil_iff, List.length_map]
    have hlen : L.length ≤ ψ₁.size + ψ₂.size :=
      le_trans (length_interIntervals_le _ _)
        (Nat.add_le_add (length_toCanonicalIntervals_le ψ₁) (length_toCanonicalIntervals_le ψ₂))
    have hp1 := ψ₁.size_pos
    split_ifs <;> omega

/-- Number of atomic interval satisfiability checks needed on a canonical DNF list. -/
def satCheckCount {E : Type*} [LT E] (L : List (IntervalAtom E)) : ℕ :=
  L.length

/-- Lemma `lem:conjunction-in-monotonic` (`main.tex:569-581`), Part 2: satisfiability of any
monotonic formula `ψ` is decided by checking whether its canonical DNF list is nonempty, using
at most `|ψ|` atomic interval checks (`satCheckCount ≤ |ψ|`, linear in `|ψ|`). -/
theorem lem_conjunction_in_monotonic_sat (M : MonotonicAlgebra D E)
    (ψ : BoolFormula (IntervalAtom E)) :
    ((ψ.denote M.intervalDenote).Nonempty ↔ toCanonicalIntervals ψ ≠ []) ∧
      satCheckCount (toCanonicalIntervals ψ) ≤ ψ.size := by
  refine ⟨?_, length_toCanonicalIntervals_le ψ⟩
  rw [← denoteIntervals_toCanonicalIntervals M ψ]
  cases h : toCanonicalIntervals ψ with
  | nil => simp [denoteIntervals]
  | cons I rest =>
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
    obtain ⟨d, hd⟩ := M.intervalDenote_nonempty I
    exact ⟨d, I, by simp, hd⟩

end MonotonicFormulas

end Papers.arxiv_2011_05389
