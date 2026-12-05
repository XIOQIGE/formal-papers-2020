module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Liu, "The combinatorial equivalence of a
   computability theoretic question", arXiv:2012.13588, https://arxiv.org/abs/2012.13588.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Lattice.Nat
public import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.Primrec.List
import TauCeti.Data.Nat.BitIndices

/-!
# Variable Words, Combinatorial Colorings, and Relative Computability

This module formalizes finite and infinite variable words over a finite alphabet, variable-word
evaluation, prefix evaluation bridges, computable variable normalization, the concrete binary
variable-word example, the combinatorial coloring problems $\mathrm{VWI}(d, k)$,
$\mathrm{VW}(d, k)$, and $\mathrm{OVW}(d, k)$, and oracle-relative computability of solutions, all
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_13588.SetLt`: strict elementwise precedence $P_0 < P_1$ on sets of naturals.
* `Papers.arxiv_2012_13588.VarSym`, `Papers.arxiv_2012_13588.FinVarWord`,
  `Papers.arxiv_2012_13588.InfVarWord`: variable symbols, finite words, and infinite words.
* `Papers.arxiv_2012_13588.varPosFin`, `Papers.arxiv_2012_13588.varOccursFin`,
  `Papers.arxiv_2012_13588.occurringVarsFin`, `Papers.arxiv_2012_13588.firstOccFin`,
  `Papers.arxiv_2012_13588.IsVarOrderedFin`, `Papers.arxiv_2012_13588.IsNVarWord`,
  `Papers.arxiv_2012_13588.sortedVarsFin`, `Papers.arxiv_2012_13588.evalFin`: finite variable
  positions, first occurrences, $n$-variable words, and evaluation.
* `Papers.arxiv_2012_13588.varPosInf`, `Papers.arxiv_2012_13588.varOccursInf`,
  `Papers.arxiv_2012_13588.firstOccInf`, `Papers.arxiv_2012_13588.IsVarOrderedInf`,
  `Papers.arxiv_2012_13588.IsOmegaVarWord`, `Papers.arxiv_2012_13588.IsStrictOmegaVarWord`,
  `Papers.arxiv_2012_13588.evalInf`, `Papers.arxiv_2012_13588.normalizeInfVarWord`: infinite
  variable words, $\omega$-variable words, evaluation, prefix bridges, and variable normalization.
* `Papers.arxiv_2012_13588.exampleWord`: concrete verification of the binary variable-word
  example and its evaluation at $[1, 0]$.
* `Papers.arxiv_2012_13588.TreeColoring`, `Papers.arxiv_2012_13588.IsMonoInf`,
  `Papers.arxiv_2012_13588.IsVwiSolution`, `Papers.arxiv_2012_13588.IsVwSolution`,
  `Papers.arxiv_2012_13588.IsOvwSolution`: colorings $c : d^{<\omega} \to k$ and solutions.
* `Papers.arxiv_2012_13588.coloringOracle`, `Papers.arxiv_2012_13588.IsComputableFromColoring`,
  `Papers.arxiv_2012_13588.EveryVwiAdmitsComputableSolution`,
  `Papers.arxiv_2012_13588.EveryVwAdmitsComputableSolution`,
  `Papers.arxiv_2012_13588.EveryOvwAdmitsComputableSolution`: oracle representation and
  computability-theoretic problem statements.

## Source correspondence

* Notation ($P_0 < P_1$): `SetLt` (`combequiv2.tex`, lines 313–317).
* Section 2, Definition 2.1: `VarSym`, `FinVarWord`,
  `InfVarWord`, `varPosFin`, `firstOccFin`, `IsNVarWord`, `evalFin`, `varPosInf`, `firstOccInf`,
  `IsOmegaVarWord`, `evalInf`, `IsOmegaVarWord.evalInf_eq_evalFin_map_range`.
* Section 2, Example 2.2 (lines 382–406): `exampleWord` and `evalInf_exampleWord_one_zero`.
* Section 2, Definition 2.3: `TreeColoring`, `IsMonoInf`, `IsVwiSolution`,
  `IsVwSolution`, `IsOvwSolution`.
* Section 2, Question 2.4: `EveryVwiAdmitsComputableSolution 2 2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13588

/-! ### Set precedence -/

/-- Strict elementwise precedence on sets of natural numbers: every element of `P₀` is strictly
less than every element of `P₁`. -/
def SetLt (P₀ P₁ : Set ℕ) : Prop := ∀ x ∈ P₀, ∀ y ∈ P₁, x < y

theorem setLt_def (P₀ P₁ : Set ℕ) : SetLt P₀ P₁ ↔ ∀ x ∈ P₀, ∀ y ∈ P₁, x < y := by rfl

theorem setLt_intro {P₀ P₁ : Set ℕ} (h : ∀ x ∈ P₀, ∀ y ∈ P₁, x < y) : SetLt P₀ P₁ := h

theorem SetLt.lt {P₀ P₁ : Set ℕ} (h : SetLt P₀ P₁) {x y : ℕ} (hx : x ∈ P₀) (hy : y ∈ P₁) :
    x < y := h x hx y hy

@[simp] theorem setLt_empty_left (P : Set ℕ) : SetLt ∅ P := fun _ hx => False.elim hx
@[simp] theorem setLt_empty_right (P : Set ℕ) : SetLt P ∅ := fun _ _ _ hy => False.elim hy

theorem SetLt.mono {P₀ P₀' P₁ P₁' : Set ℕ} (h₀ : P₀' ⊆ P₀) (h₁ : P₁' ⊆ P₁)
    (h : SetLt P₀ P₁) : SetLt P₀' P₁' := fun x hx y hy => h x (h₀ hx) y (h₁ hy)

theorem SetLt.trans_of_nonempty {P₀ P₁ P₂ : Set ℕ} (h₁ : P₁.Nonempty)
    (h₀₁ : SetLt P₀ P₁) (h₁₂ : SetLt P₁ P₂) : SetLt P₀ P₂ :=
  let ⟨z, hz⟩ := h₁; fun x hx y hy => (h₀₁ x hx z hz).trans (h₁₂ z hz y hy)

theorem SetLt.finite_left_of_nonempty {P₀ P₁ : Set ℕ} (h₁ : P₁.Nonempty)
    (h : SetLt P₀ P₁) : P₀.Finite :=
  let ⟨y, hy⟩ := h₁; (Set.finite_lt_nat y).subset fun x hx => h x hx y hy

/-! ### Variable symbols and finite variable words -/

/-- Symbols of a variable word over alphabet size `d`: `Sum.inl a` is a constant letter `a : Fin d`,
and `Sum.inr m` is the variable $x_m$. -/
abbrev VarSym (d : ℕ) : Type := Fin d ⊕ ℕ

/-- A finite variable word over alphabet size `d`. -/
abbrev FinVarWord (d : ℕ) : Type := List (VarSym d)

/-- An infinite variable word over alphabet size `d`. -/
abbrev InfVarWord (d : ℕ) : Type := ℕ → VarSym d

/-- The set $P_{x_m}(v)$ of coordinate positions at which variable $x_m$ appears in `v`. -/
def varPosFin {d : ℕ} (v : FinVarWord d) (m : ℕ) : Set ℕ :=
  {t : ℕ | ∃ h : t < v.length, v[t] = Sum.inr m}

theorem varPosFin_def {d : ℕ} (v : FinVarWord d) (m : ℕ) :
    varPosFin v m = {t : ℕ | ∃ h : t < v.length, v[t] = Sum.inr m} := by rfl

@[simp] theorem mem_varPosFin {d : ℕ} {v : FinVarWord d} {m t : ℕ} :
    t ∈ varPosFin v m ↔ ∃ h : t < v.length, v[t] = Sum.inr m := by rfl

theorem varPosFin_intro {d : ℕ} {v : FinVarWord d} {m t : ℕ} (ht : t < v.length)
    (hvt : v[t] = Sum.inr m) : t ∈ varPosFin v m := ⟨ht, hvt⟩

theorem varPosFin_lt_length {d : ℕ} {v : FinVarWord d} {m t : ℕ} (h : t ∈ varPosFin v m) :
    t < v.length := h.1

theorem varPosFin_getElem {d : ℕ} {v : FinVarWord d} {m t : ℕ} (h : t ∈ varPosFin v m) :
    v[t]'(varPosFin_lt_length h) = Sum.inr m := h.2

@[simp] theorem varPosFin_nil {d : ℕ} (m : ℕ) : varPosFin ([] : FinVarWord d) m = ∅ := by ext; simp

theorem varPosFin_finite {d : ℕ} (v : FinVarWord d) (m : ℕ) : (varPosFin v m).Finite :=
  (Set.finite_lt_nat v.length).subset fun _ ⟨ht, _⟩ => ht

/-- Predicate stating that variable $x_m$ occurs at least once in `v`. -/
def varOccursFin {d : ℕ} (v : FinVarWord d) (m : ℕ) : Prop := (varPosFin v m).Nonempty

theorem varOccursFin_def {d : ℕ} (v : FinVarWord d) (m : ℕ) :
    varOccursFin v m ↔ (varPosFin v m).Nonempty := by rfl

theorem varOccursFin_intro {d : ℕ} {v : FinVarWord d} {m t : ℕ} (ht : t < v.length)
    (hvt : v[t] = Sum.inr m) : varOccursFin v m := ⟨t, ht, hvt⟩

theorem varOccursFin_exists {d : ℕ} {v : FinVarWord d} {m : ℕ} (h : varOccursFin v m) :
    ∃ t : ℕ, ∃ ht : t < v.length, v[t]'ht = Sum.inr m := h

@[simp] theorem varOccursFin_iff_mem {d : ℕ} {v : FinVarWord d} {m : ℕ} :
    varOccursFin v m ↔ Sum.inr m ∈ v := by
  rw [varOccursFin_def, Set.Nonempty, List.mem_iff_getElem]; rfl

instance instDecidablePredVarOccursFin {d : ℕ} (v : FinVarWord d) :
    DecidablePred (varOccursFin v) :=
  fun _ => decidable_of_iff (Sum.inr _ ∈ v) varOccursFin_iff_mem.symm

theorem not_varOccursFin_nil {d : ℕ} (m : ℕ) : ¬ varOccursFin ([] : FinVarWord d) m := by
  simp

private def extractVarIndex {d : ℕ} : VarSym d → Option ℕ
  | Sum.inl _ => none
  | Sum.inr m => some m

private theorem primrec_extractVarIndex {d : ℕ} : Primrec (extractVarIndex (d := d)) :=
  (Primrec.sumCasesOn Primrec.id (Primrec.const none).to₂
    (Primrec.option_some.comp Primrec.snd).to₂).of_eq fun s => by cases s <;> rfl

/-- The finite set of variable indices $m$ such that $x_m$ occurs in `v`. -/
def occurringVarsFin {d : ℕ} (v : FinVarWord d) : Finset ℕ := (v.filterMap extractVarIndex).toFinset

theorem occurringVarsFin_def {d : ℕ} (v : FinVarWord d) :
    occurringVarsFin v =
      (v.filterMap fun | Sum.inl _ => none | Sum.inr m => some m).toFinset := by rfl

@[simp] theorem mem_occurringVarsFin {d : ℕ} {v : FinVarWord d} {m : ℕ} :
    m ∈ occurringVarsFin v ↔ varOccursFin v m := by
  simp only [occurringVarsFin, List.mem_toFinset, List.mem_filterMap, varOccursFin_iff_mem]
  refine ⟨fun ⟨a, ha, h⟩ => ?_, fun hm => ⟨Sum.inr m, hm, rfl⟩⟩
  cases a with
  | inl _ => simp [extractVarIndex] at h
  | inr k => simp only [extractVarIndex, Option.some.injEq] at h; exact h ▸ ha

@[simp] theorem occurringVarsFin_nil {d : ℕ} : occurringVarsFin ([] : FinVarWord d) = ∅ := by
  simp [occurringVarsFin]

/-- Coordinate index of the first occurrence of $x_m$ in `v`, or `v.length` if absent. -/
def firstOccFin {d : ℕ} (v : FinVarWord d) (m : ℕ) : ℕ := v.idxOf (Sum.inr m)

theorem firstOccFin_def {d : ℕ} (v : FinVarWord d) (m : ℕ) :
    firstOccFin v m = v.idxOf (Sum.inr m) := by rfl

@[simp] theorem firstOccFin_nil {d : ℕ} (m : ℕ) : firstOccFin ([] : FinVarWord d) m = 0 := by
  simp [firstOccFin]

theorem firstOccFin_le_length {d : ℕ} (v : FinVarWord d) (m : ℕ) :
    firstOccFin v m ≤ v.length := List.idxOf_le_length

theorem firstOccFin_lt_length {d : ℕ} {v : FinVarWord d} {m : ℕ} (h : varOccursFin v m) :
    firstOccFin v m < v.length := List.idxOf_lt_length_of_mem (varOccursFin_iff_mem.mp h)

@[simp] theorem firstOccFin_lt_length_iff {d : ℕ} {v : FinVarWord d} {m : ℕ} :
    firstOccFin v m < v.length ↔ varOccursFin v m := by
  rw [firstOccFin_def, List.idxOf_lt_length_iff, varOccursFin_iff_mem]

theorem getElem_firstOccFin {d : ℕ} {v : FinVarWord d} {m : ℕ} (h : varOccursFin v m) :
    v[firstOccFin v m]'(firstOccFin_lt_length h) = Sum.inr m :=
  List.getElem_idxOf (firstOccFin_lt_length h)

theorem firstOccFin_mem_varPosFin {d : ℕ} {v : FinVarWord d} {m : ℕ} (h : varOccursFin v m) :
    firstOccFin v m ∈ varPosFin v m := ⟨firstOccFin_lt_length h, getElem_firstOccFin h⟩

theorem firstOccFin_le_of_mem_varPosFin {d : ℕ} {v : FinVarWord d} {m t : ℕ}
    (ht : t ∈ varPosFin v m) : firstOccFin v m ≤ t := by
  obtain ⟨hlt, heq⟩ := ht
  have hmem : Sum.inr m ∈ v := heq ▸ List.getElem_mem hlt
  have htake : Sum.inr m ∈ v.take (t + 1) := List.mem_take_iff_getElem.mpr ⟨t, by omega, heq⟩
  exact Nat.lt_succ_iff.mp ((List.mem_take_iff_idxOf_lt hmem).mp htake)

theorem firstOccFin_eq_sInf {d : ℕ} {v : FinVarWord d} {m : ℕ} (h : varOccursFin v m) :
    firstOccFin v m = sInf (varPosFin v m) :=
  le_antisymm (le_csInf h fun _ => firstOccFin_le_of_mem_varPosFin)
    (Nat.sInf_le (firstOccFin_mem_varPosFin h))

theorem firstOccFin_eq_length_of_not_occurs {d : ℕ} {v : FinVarWord d} {m : ℕ}
    (h : ¬ varOccursFin v m) : firstOccFin v m = v.length :=
  List.idxOf_of_notMem (mt varOccursFin_iff_mem.mpr h)

theorem firstOccFin_injOn {d : ℕ} (v : FinVarWord d) :
    {m : ℕ | varOccursFin v m}.InjOn (firstOccFin v) := fun _ hm₁ _ hm₂ heq => by
  have hsub : v[firstOccFin v _]'(firstOccFin_lt_length hm₁) =
      v[firstOccFin v _]'(firstOccFin_lt_length hm₂) := by simp [heq]
  exact Sum.inr.inj ((getElem_firstOccFin hm₁).symm.trans (hsub.trans (getElem_firstOccFin hm₂)))

/-- First-occurrence ordering on a finite variable word. -/
def IsVarOrderedFin {d : ℕ} (v : FinVarWord d) : Prop :=
  ∀ m₁ m₂, varOccursFin v m₁ → varOccursFin v m₂ → m₁ < m₂ →
    firstOccFin v m₁ < firstOccFin v m₂

theorem isVarOrderedFin_def {d : ℕ} (v : FinVarWord d) :
    IsVarOrderedFin v ↔ ∀ m₁ m₂, varOccursFin v m₁ → varOccursFin v m₂ → m₁ < m₂ →
      firstOccFin v m₁ < firstOccFin v m₂ := by rfl

theorem isVarOrderedFin_intro {d : ℕ} {v : FinVarWord d}
    (h : ∀ m₁ m₂, varOccursFin v m₁ → varOccursFin v m₂ → m₁ < m₂ →
      firstOccFin v m₁ < firstOccFin v m₂) : IsVarOrderedFin v := h

theorem IsVarOrderedFin.lt {d : ℕ} {v : FinVarWord d} (hv : IsVarOrderedFin v)
    {m₁ m₂ : ℕ} (h₁ : varOccursFin v m₁) (h₂ : varOccursFin v m₂) (hlt : m₁ < m₂) :
    firstOccFin v m₁ < firstOccFin v m₂ := hv m₁ m₂ h₁ h₂ hlt

@[simp] theorem isVarOrderedFin_nil {d : ℕ} : IsVarOrderedFin ([] : FinVarWord d) :=
  fun _ _ h => False.elim (not_varOccursFin_nil _ h)

instance instDecidablePredIsVarOrderedFin {d : ℕ} :
    DecidablePred (IsVarOrderedFin (d := d)) := fun v =>
  decidable_of_iff
    (∀ m₁ ∈ occurringVarsFin v, ∀ m₂ ∈ occurringVarsFin v, m₁ < m₂ →
      firstOccFin v m₁ < firstOccFin v m₂)
    (by
      rw [isVarOrderedFin_def]
      exact ⟨fun h m₁ m₂ h₁ h₂ hlt => h m₁ (mem_occurringVarsFin.mpr h₁)
        (m₂) (mem_occurringVarsFin.mpr h₂) hlt,
        fun h m₁ h₁ m₂ h₂ hlt => h m₁ m₂ (mem_occurringVarsFin.mp h₁)
          (mem_occurringVarsFin.mp h₂) hlt⟩)

/-- An $n$-variable word over `d` has exactly $n$ occurring variables in first-occurrence order. -/
def IsNVarWord (d n : ℕ) (v : FinVarWord d) : Prop :=
  (occurringVarsFin v).card = n ∧ IsVarOrderedFin v

theorem isNVarWord_def (d n : ℕ) (v : FinVarWord d) :
    IsNVarWord d n v ↔ (occurringVarsFin v).card = n ∧ IsVarOrderedFin v := by rfl

theorem isNVarWord_intro {d n : ℕ} {v : FinVarWord d}
    (hcard : (occurringVarsFin v).card = n) (hord : IsVarOrderedFin v) :
    IsNVarWord d n v := ⟨hcard, hord⟩

theorem IsNVarWord.card {d n : ℕ} {v : FinVarWord d} (hv : IsNVarWord d n v) :
    (occurringVarsFin v).card = n := hv.1

theorem IsNVarWord.isVarOrderedFin {d n : ℕ} {v : FinVarWord d} (hv : IsNVarWord d n v) :
    IsVarOrderedFin v := hv.2

instance instDecidablePredIsNVarWord (d n : ℕ) : DecidablePred (IsNVarWord d n) := fun v =>
  decidable_of_iff ((occurringVarsFin v).card = n ∧ IsVarOrderedFin v) (isNVarWord_def d n v).symm

/-- Strictly increasing list $m_0 < \dots < m_{n - 1}$ of variable indices occurring in `v`. -/
def sortedVarsFin {d : ℕ} (v : FinVarWord d) : List ℕ := (occurringVarsFin v).sort (· ≤ ·)

theorem sortedVarsFin_def {d : ℕ} (v : FinVarWord d) :
    sortedVarsFin v = (occurringVarsFin v).sort (· ≤ ·) := by rfl

@[simp] theorem sortedVarsFin_nil {d : ℕ} : sortedVarsFin ([] : FinVarWord d) = [] := by
  simp [sortedVarsFin]

@[simp] theorem length_sortedVarsFin {d : ℕ} (v : FinVarWord d) :
    (sortedVarsFin v).length = (occurringVarsFin v).card := Finset.length_sort _

@[simp] theorem mem_sortedVarsFin {d : ℕ} {v : FinVarWord d} {m : ℕ} :
    m ∈ sortedVarsFin v ↔ varOccursFin v m := by
  rw [sortedVarsFin_def, Finset.mem_sort, mem_occurringVarsFin]

theorem sortedVarsFin_pairwise_lt {d : ℕ} (v : FinVarWord d) :
    List.Pairwise (· < ·) (sortedVarsFin v) := (Finset.sortedLT_sort (occurringVarsFin v)).pairwise

theorem sortedVarsFin_nodup {d : ℕ} (v : FinVarWord d) : (sortedVarsFin v).Nodup :=
  Finset.sort_nodup _ _

theorem sortedVarsFin_of_occurringVarsFin_eq_range {d n : ℕ} {v : FinVarWord d}
    (hv : occurringVarsFin v = Finset.range n) : sortedVarsFin v = List.range n := by
  rw [sortedVarsFin_def, hv, Finset.sort_range]

theorem idxOf_sortedVarsFin_of_occurringVarsFin_eq_range {d n m : ℕ} {v : FinVarWord d}
    (hv : occurringVarsFin v = Finset.range n) (hm : m < n) :
    (sortedVarsFin v).idxOf m = m := by
  rw [sortedVarsFin_of_occurringVarsFin_eq_range hv]
  have h := List.nodup_range.idxOf_getElem m (by simpa using hm)
  simpa using h

theorem idxOf_sortedVarsFin_eq_card_filter_lt {d : ℕ} {v : FinVarWord d} {m : ℕ}
    (hm : varOccursFin v m) :
    (sortedVarsFin v).idxOf m = ((occurringVarsFin v).filter (· < m)).card := by
  have hi : (sortedVarsFin v).idxOf m < (sortedVarsFin v).length :=
    List.idxOf_lt_length_of_mem (mem_sortedVarsFin.mpr hm)
  have htake : ((sortedVarsFin v).take ((sortedVarsFin v).idxOf m)).toFinset =
      (occurringVarsFin v).filter (· < m) := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_filter, mem_occurringVarsFin, ← mem_sortedVarsFin]
    constructor
    · intro hx
      have hxl : x ∈ sortedVarsFin v := List.mem_of_mem_take hx
      have hj := List.idxOf_lt_length_of_mem hxl
      refine ⟨hxl, ?_⟩
      simpa [List.getElem_idxOf hj, List.getElem_idxOf hi] using
        List.pairwise_iff_getElem.mp (sortedVarsFin_pairwise_lt v) _ _ hj hi
          ((List.mem_take_iff_idxOf_lt hxl).mp hx)
    · rintro ⟨hxl, hxm⟩
      have hj := List.idxOf_lt_length_of_mem hxl
      rw [List.mem_take_iff_idxOf_lt hxl]
      by_contra! hle
      rcases hle.eq_or_lt with heq | hgt
      · have h12 : (sortedVarsFin v)[(sortedVarsFin v).idxOf x]'hj =
            (sortedVarsFin v)[(sortedVarsFin v).idxOf m]'hi := by simp [heq]
        exact hxm.ne ((List.getElem_idxOf hj).symm.trans (h12.trans (List.getElem_idxOf hi)))
      · have hp := List.pairwise_iff_getElem.mp (sortedVarsFin_pairwise_lt v) _ _ hi hj hgt
        simp only [List.getElem_idxOf] at hp; exact (hxm.trans hp).false
  rw [← htake, List.toFinset_card_of_nodup ((sortedVarsFin_nodup v).take),
    List.length_take_of_le hi.le]

theorem primrec_sortedVarsFin {d : ℕ} : Primrec (sortedVarsFin (d := d)) := by
  have hextr : Primrec fun v : FinVarWord d => v.filterMap extractVarIndex :=
    Primrec.listFilterMap Primrec.id (primrec_extractVarIndex.comp Primrec.snd).to₂
  refine (Primrec.nat_bitIndices.comp
    (Primrec.equivBitIndices_symm_toFinset.comp hextr)).of_eq fun v => ?_
  exact ((Finset.sortedLT_sort (occurringVarsFin v)).eq_of_mem_iff
    Nat.bitIndices_sorted fun x => by simp [occurringVarsFin]).symm

/-! ### Evaluation of finite variable words -/

/-- Truncation length for evaluating a finite variable word `v` on an input tuple of length `k`. -/
def truncLenFin {d : ℕ} (v : FinVarWord d) (k : ℕ) : ℕ :=
  match (sortedVarsFin v)[k]? with
  | some mEnd => firstOccFin v mEnd
  | none => v.length

theorem truncLenFin_def {d : ℕ} (v : FinVarWord d) (k : ℕ) :
    truncLenFin v k =
      match (sortedVarsFin v)[k]? with
      | some mEnd => firstOccFin v mEnd
      | none => v.length := by rfl

theorem truncLenFin_le_length {d : ℕ} (v : FinVarWord d) (k : ℕ) :
    truncLenFin v k ≤ v.length := by
  rw [truncLenFin_def]; cases (sortedVarsFin v)[k]? with
  | none => exact le_rfl
  | some mEnd => exact firstOccFin_le_length v mEnd

theorem truncLenFin_of_card_le {d : ℕ} {v : FinVarWord d} {k : ℕ}
    (hk : (occurringVarsFin v).card ≤ k) : truncLenFin v k = v.length := by
  have hnone : (sortedVarsFin v)[k]? = none := List.getElem?_eq_none (by simpa using hk)
  simp [truncLenFin_def, hnone]

theorem truncLenFin_of_lt_card {d : ℕ} {v : FinVarWord d} {k : ℕ}
    (hk : k < (occurringVarsFin v).card) :
    truncLenFin v k = firstOccFin v ((sortedVarsFin v)[k]'(by simpa using hk)) := by
  have hlt : k < (sortedVarsFin v).length := by simpa using hk
  simp [truncLenFin_def, List.getElem?_eq_getElem hlt]

private def substSymFin {d : ℕ} (v : FinVarWord d) (a : List (Fin d)) : VarSym d → Option (Fin d)
  | Sum.inl c => some c
  | Sum.inr m => a[(sortedVarsFin v).idxOf m]?

/-- Evaluation $v(\vec{a})$ of a finite variable word `v` at $\vec{a} \in d^{\hat{n}}$. -/
def evalFin {d : ℕ} (v : FinVarWord d) (a : List (Fin d)) : List (Fin d) :=
  (v.take (truncLenFin v a.length)).filterMap (substSymFin v a)

theorem evalFin_def {d : ℕ} (v : FinVarWord d) (a : List (Fin d)) :
    evalFin v a =
      (v.take (match (sortedVarsFin v)[a.length]? with
        | some mEnd => firstOccFin v mEnd
        | none => v.length)).filterMap fun
        | Sum.inl c => some c
        | Sum.inr m => a[(sortedVarsFin v).idxOf m]? := by
  rw [evalFin, truncLenFin_def]
  exact List.filterMap_congr fun s _ => by cases s <;> rfl

@[simp] theorem evalFin_nil {d : ℕ} (a : List (Fin d)) : evalFin ([] : FinVarWord d) a = [] := by
  simp [evalFin_def]

theorem primrec₂_evalFin {d : ℕ} : Primrec₂ (evalFin (d := d)) := by
  have htrunc : Primrec fun p : FinVarWord d × List (Fin d) => truncLenFin p.1 p.2.length := by
    have hget : Primrec fun p : FinVarWord d × List (Fin d) => (sortedVarsFin p.1)[p.2.length]? :=
      Primrec.list_getElem?.comp (primrec_sortedVarsFin.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd)
    have hsome : Primrec₂ fun (p : FinVarWord d × List (Fin d)) (mEnd : ℕ) =>
        firstOccFin p.1 mEnd := by
      have h1 : Primrec₂ fun (p : FinVarWord d × List (Fin d)) (mEnd : ℕ) =>
          @List.idxOf (Fin d ⊕ ℕ) instBEqOfDecidableEq (Sum.inr mEnd) p.1 :=
        (Primrec.list_idxOf.comp (Primrec.sumInr.comp Primrec.snd)
          (Primrec.fst.comp Primrec.fst)).to₂
      refine h1.of_eq fun p mEnd => ?_
      have hbeq : (instBEqOfDecidableEq : BEq (Fin d ⊕ ℕ)) = Sum.instBEq := by
        ext x y; exact Bool.eq_iff_iff.mpr
          ((@beq_iff_eq _ instBEqOfDecidableEq _ x y).trans (@beq_iff_eq _ Sum.instBEq _ x y).symm)
      rw [firstOccFin, hbeq]
    exact (Primrec.option_casesOn hget (Primrec.list_length.comp Primrec.fst) hsome).of_eq
      fun p => by simp only [truncLenFin_def]; cases (sortedVarsFin p.1)[p.2.length]? <;> rfl
  have htake : Primrec fun p : FinVarWord d × List (Fin d) =>
      p.1.take (truncLenFin p.1 p.2.length) := Primrec.list_take.comp htrunc Primrec.fst
  have hstep : Primrec₂ fun (p : FinVarWord d × List (Fin d)) (s : VarSym d) =>
      substSymFin p.1 p.2 s := by
    have hinl : Primrec₂ fun (_ : (FinVarWord d × List (Fin d)) × VarSym d) (c : Fin d) =>
        some c := (Primrec.option_some.comp Primrec.snd).to₂
    have hinr : Primrec₂ fun (q : (FinVarWord d × List (Fin d)) × VarSym d) (m : ℕ) =>
        q.1.2[(sortedVarsFin q.1.1).idxOf m]? :=
      (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.list_idxOf.comp Primrec.snd
          (primrec_sortedVarsFin.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))).to₂
    exact (Primrec.sumCasesOn Primrec.snd hinl hinr).to₂.of_eq fun _ s => by cases s <;> rfl
  exact (Primrec.listFilterMap htake hstep).to₂

private theorem length_filterMap_of_forall_mem {α β : Type*} {l : List α} {f : α → Option β}
    (hf : ∀ x ∈ l, (f x).isSome) : (l.filterMap f).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hf x List.mem_cons_self)
    rw [List.filterMap_cons_some hy, List.length_cons, List.length_cons,
      ih fun z hz => hf z (List.mem_cons_of_mem _ hz)]

private theorem getElem?_filterMap_of_forall_mem {α β : Type*} {l : List α} {f : α → Option β}
    (hf : ∀ x ∈ l, (f x).isSome) (t : ℕ) (ht : t < l.length) :
    (l.filterMap f)[t]? = f (l[t]'ht) := by
  induction l generalizing t with
  | nil => simp at ht
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hf x List.mem_cons_self)
    rw [List.filterMap_cons_some hy]
    cases t with
    | zero => exact hy.symm
    | succ t' =>
      exact ih (fun z hz => hf z (List.mem_cons_of_mem _ hz)) t' (Nat.lt_of_succ_lt_succ ht)

theorem IsVarOrderedFin.idxOf_sortedVarsFin_lt {d : ℕ} {v : FinVarWord d}
    (hv : IsVarOrderedFin v) {k t m : ℕ} (ht : t < truncLenFin v k)
    (hvm : v[t]'(ht.trans_le (truncLenFin_le_length v k)) = Sum.inr m) :
    (sortedVarsFin v).idxOf m < k := by
  have hm_pos : t ∈ varPosFin v m := ⟨ht.trans_le (truncLenFin_le_length v k), hvm⟩
  have hm_occ : varOccursFin v m := ⟨t, hm_pos⟩
  have hi_lt : (sortedVarsFin v).idxOf m < (sortedVarsFin v).length :=
    List.idxOf_lt_length_of_mem (mem_sortedVarsFin.mpr hm_occ)
  by_contra! hle
  have hk_lt : k < (sortedVarsFin v).length := hle.trans_lt hi_lt
  rw [truncLenFin_of_lt_card (by simpa using hk_lt)] at ht
  have hmEnd_occ : varOccursFin v ((sortedVarsFin v)[k]'hk_lt) :=
    mem_sortedVarsFin.mp (List.getElem_mem hk_lt)
  have hfirst_m : firstOccFin v m ≤ t := firstOccFin_le_of_mem_varPosFin hm_pos
  rcases hle.eq_or_lt with heq | hlt
  · have hmEnd_eq : (sortedVarsFin v)[k]'hk_lt = m := by simp [heq, List.getElem_idxOf hi_lt]
    rw [hmEnd_eq] at ht; exact (ht.trans_le hfirst_m).false
  · have hmEnd_lt_m : (sortedVarsFin v)[k]'hk_lt < m := by
      simpa [List.getElem_idxOf hi_lt] using
        List.pairwise_iff_getElem.mp (sortedVarsFin_pairwise_lt v) _ _ hk_lt hi_lt hlt
    exact ((hv _ m hmEnd_occ hm_occ hmEnd_lt_m).trans_le hfirst_m).not_gt ht

private theorem IsVarOrderedFin.substSymFin_isSome {d : ℕ} {v : FinVarWord d}
    (hv : IsVarOrderedFin v) (a : List (Fin d)) :
    ∀ x ∈ v.take (truncLenFin v a.length), (substSymFin v a x).isSome := by
  intro x hx
  cases x with
  | inl _ => rfl
  | inr m =>
    obtain ⟨t, ht, hxt⟩ := List.mem_take_iff_getElem.mp hx
    simp [substSymFin,
      List.getElem?_eq_getElem (hv.idxOf_sortedVarsFin_lt (ht.trans_le (Nat.min_le_left _ _)) hxt)]

/-- Length of `evalFin v a` for any first-occurrence ordered finite variable word `v`. -/
theorem IsVarOrderedFin.length_evalFin {d : ℕ} {v : FinVarWord d}
    (hv : IsVarOrderedFin v) (a : List (Fin d)) :
    (evalFin v a).length = truncLenFin v a.length := by
  rw [evalFin, length_filterMap_of_forall_mem (hv.substSymFin_isSome a),
    List.length_take_of_le (truncLenFin_le_length v a.length)]

theorem IsVarOrderedFin.length_evalFin_eq_match {d : ℕ} {v : FinVarWord d}
    (hv : IsVarOrderedFin v) (a : List (Fin d)) :
    (evalFin v a).length =
      match (sortedVarsFin v)[a.length]? with
      | some mEnd => firstOccFin v mEnd
      | none => v.length := by
  rw [hv.length_evalFin, truncLenFin_def]

private theorem IsVarOrderedFin.getElem?_evalFin {d : ℕ} {v : FinVarWord d}
    (hv : IsVarOrderedFin v) (a : List (Fin d)) {t : ℕ}
    (ht : t < truncLenFin v a.length) :
    (evalFin v a)[t]? = substSymFin v a (v[t]'(ht.trans_le (truncLenFin_le_length v a.length))) :=
  by
  have ht' : t < (v.take (truncLenFin v a.length)).length := by
    rwa [List.length_take_of_le (truncLenFin_le_length v a.length)]
  rw [evalFin, getElem?_filterMap_of_forall_mem (hv.substSymFin_isSome a) t ht']
  simp

theorem IsVarOrderedFin.getElem_evalFin_of_inl {d : ℕ} {v : FinVarWord d}
    (hv : IsVarOrderedFin v) (a : List (Fin d)) {t : ℕ}
    (ht : t < (evalFin v a).length) {c : Fin d}
    (hvt : v[t]'((hv.length_evalFin a ▸ ht).trans_le (truncLenFin_le_length v a.length)) =
      Sum.inl c) :
    (evalFin v a)[t]'ht = c := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem ht, hv.getElem?_evalFin a (hv.length_evalFin a ▸ ht)]
  simp [substSymFin, hvt]

theorem IsVarOrderedFin.getElem_evalFin_of_inr {d : ℕ} {v : FinVarWord d}
    (hv : IsVarOrderedFin v) (a : List (Fin d)) {t m : ℕ}
    (ht : t < (evalFin v a).length)
    (hvt : v[t]'((hv.length_evalFin a ▸ ht).trans_le (truncLenFin_le_length v a.length)) =
      Sum.inr m) :
    (evalFin v a)[t]'ht =
      a[(sortedVarsFin v).idxOf m]'(hv.idxOf_sortedVarsFin_lt (hv.length_evalFin a ▸ ht) hvt) := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem ht, hv.getElem?_evalFin a (hv.length_evalFin a ▸ ht)]
  simp [substSymFin, hvt,
    List.getElem?_eq_getElem (hv.idxOf_sortedVarsFin_lt (hv.length_evalFin a ▸ ht) hvt)]

/-- When `v` is an $n$-variable word and `n ≤ a.length`, `evalFin v a` has length `v.length`. -/
theorem IsNVarWord.length_evalFin {d n : ℕ} {v : FinVarWord d}
    (hv : IsNVarWord d n v) {a : List (Fin d)} (ha : n ≤ a.length) :
    (evalFin v a).length = v.length := by
  rw [hv.2.length_evalFin, truncLenFin_of_card_le (hv.1 ▸ ha)]

/-- Extra entries of `a` beyond the first `n` variables do not affect `evalFin v a`. -/
theorem IsNVarWord.evalFin_eq_evalFin_take {d n : ℕ} {v : FinVarWord d}
    (hv : IsNVarWord d n v) {a : List (Fin d)} (ha : n ≤ a.length) :
    evalFin v a = evalFin v (a.take n) := by
  have hcard : (occurringVarsFin v).card ≤ (a.take n).length := by
    rw [hv.1, List.length_take_of_le ha]
  rw [evalFin, evalFin, truncLenFin_of_card_le (hv.1 ▸ ha), truncLenFin_of_card_le hcard,
    List.take_length]
  refine List.filterMap_congr fun s hs => ?_
  cases s with
  | inl _ => rfl
  | inr m =>
    have hidx_lt : (sortedVarsFin v).idxOf m < n := by
      simpa [hv.1] using List.idxOf_lt_length_of_mem
        (mem_sortedVarsFin.mpr (varOccursFin_iff_mem.mpr hs))
    simp [substSymFin, List.getElem?_take_of_lt hidx_lt]

/-- Coordinate formula for `(evalFin v a)[t]` when `IsNVarWord d n v` and `n ≤ a.length`. -/
theorem IsNVarWord.getElem_evalFin {d n : ℕ} {v : FinVarWord d}
    (hv : IsNVarWord d n v) {a : List (Fin d)} (ha : n ≤ a.length)
    {t : ℕ} (ht : t < v.length) :
    (evalFin v a)[t]'(by rwa [hv.length_evalFin ha]) =
      match hvt : v[t]'ht with
      | Sum.inl c => c
      | Sum.inr m =>
        a[(sortedVarsFin v).idxOf m]'(by
          have hlt := List.idxOf_lt_length_of_mem (mem_sortedVarsFin.mpr ⟨t, ht, hvt⟩)
          rw [length_sortedVarsFin, hv.1] at hlt; exact hlt.trans_le ha) := by
  have ht_eval : t < (evalFin v a).length := by rwa [hv.length_evalFin ha]
  split
  · next c hvt => exact hv.2.getElem_evalFin_of_inl a ht_eval hvt
  · next m hvt => exact hv.2.getElem_evalFin_of_inr a ht_eval hvt

theorem IsNVarWord.getElem_evalFin_of_inl {d n : ℕ} {v : FinVarWord d}
    (hv : IsNVarWord d n v) {a : List (Fin d)} (ha : n ≤ a.length)
    {t : ℕ} (ht : t < v.length) {c : Fin d} (hvt : v[t]'ht = Sum.inl c) :
    (evalFin v a)[t]'(by rwa [hv.length_evalFin ha]) = c :=
  hv.2.getElem_evalFin_of_inl a (by rwa [hv.length_evalFin ha]) hvt

theorem IsNVarWord.getElem_evalFin_of_inr_range {d n : ℕ} {v : FinVarWord d}
    (hv : IsNVarWord d n v) (hrange : occurringVarsFin v = Finset.range n)
    {a : List (Fin d)} (ha : n ≤ a.length) {t m : ℕ} (ht : t < v.length)
    (hvt : v[t]'ht = Sum.inr m) :
    (evalFin v a)[t]'(by rwa [hv.length_evalFin ha]) =
      a[m]'(by
        have hm : m ∈ occurringVarsFin v := mem_occurringVarsFin.mpr ⟨t, ht, hvt⟩
        rw [hrange, Finset.mem_range] at hm; exact hm.trans_le ha) := by
  have hm : m < n := by
    simpa [hrange] using (mem_occurringVarsFin.mpr ⟨t, ht, hvt⟩ : m ∈ occurringVarsFin v)
  have ht_eval : t < (evalFin v a).length := by rwa [hv.length_evalFin ha]
  rw [hv.2.getElem_evalFin_of_inr a ht_eval hvt]
  congr 1; exact idxOf_sortedVarsFin_of_occurringVarsFin_eq_range hrange hm

theorem IsNVarWord.getElem_evalFin_of_inr {d n : ℕ} {v : FinVarWord d}
    (hv : IsNVarWord d n v) {a : List (Fin d)} (ha : n ≤ a.length)
    {t m : ℕ} (ht : t < v.length) (hvt : v[t]'ht = Sum.inr m) :
    (evalFin v a)[t]'(by rwa [hv.length_evalFin ha]) =
      a[(sortedVarsFin v).idxOf m]'(by
        have hm_mem : m ∈ sortedVarsFin v := mem_sortedVarsFin.mpr ⟨t, ht, hvt⟩
        have hlen : (sortedVarsFin v).length = n := by
          rw [length_sortedVarsFin]; exact hv.1
        exact (List.idxOf_lt_length_of_mem hm_mem).trans_le (hlen.symm ▸ ha)) :=
  hv.2.getElem_evalFin_of_inr a (by rwa [hv.length_evalFin ha]) hvt

/-! ### Infinite variable words and prefix evaluation bridge -/

/-- The set $P_{x_m}(v)$ of coordinate positions at which variable $x_m$ appears in `v`. -/
def varPosInf {d : ℕ} (v : InfVarWord d) (m : ℕ) : Set ℕ := {t : ℕ | v t = Sum.inr m}

theorem varPosInf_def {d : ℕ} (v : InfVarWord d) (m : ℕ) :
    varPosInf v m = {t : ℕ | v t = Sum.inr m} := by rfl

@[simp] theorem mem_varPosInf {d : ℕ} {v : InfVarWord d} {m t : ℕ} :
    t ∈ varPosInf v m ↔ v t = Sum.inr m := by rfl

/-- Predicate stating that variable $x_m$ occurs at least once in `v`. -/
def varOccursInf {d : ℕ} (v : InfVarWord d) (m : ℕ) : Prop := (varPosInf v m).Nonempty

theorem varOccursInf_def {d : ℕ} (v : InfVarWord d) (m : ℕ) :
    varOccursInf v m ↔ (varPosInf v m).Nonempty := by rfl

theorem varOccursInf_nonempty {d : ℕ} {v : InfVarWord d} {m : ℕ}
    (h : varOccursInf v m) : (varPosInf v m).Nonempty := h

theorem varOccursInf_of_mem {d : ℕ} {v : InfVarWord d} {m t : ℕ} (ht : t ∈ varPosInf v m) :
    varOccursInf v m := ⟨t, ht⟩

theorem varOccursInf_iff_exists {d : ℕ} {v : InfVarWord d} {m : ℕ} :
    varOccursInf v m ↔ ∃ t, v t = Sum.inr m := by rfl

/-- The coordinate index $\min P_{x_m}(v)$ of the first occurrence of variable $x_m$ in `v`. -/
noncomputable def firstOccInf {d : ℕ} (v : InfVarWord d) (m : ℕ) : ℕ := sInf (varPosInf v m)

theorem firstOccInf_def {d : ℕ} (v : InfVarWord d) (m : ℕ) :
    firstOccInf v m = sInf (varPosInf v m) := by rfl

theorem firstOccInf_mem {d : ℕ} {v : InfVarWord d} {m : ℕ} (h : varOccursInf v m) :
    firstOccInf v m ∈ varPosInf v m := Nat.sInf_mem h

theorem apply_firstOccInf {d : ℕ} {v : InfVarWord d} {m : ℕ} (h : varOccursInf v m) :
    v (firstOccInf v m) = Sum.inr m := firstOccInf_mem h

theorem firstOccInf_le {d : ℕ} {v : InfVarWord d} {m t : ℕ} (ht : v t = Sum.inr m) :
    firstOccInf v m ≤ t := Nat.sInf_le ht

theorem le_firstOccInf {d : ℕ} {v : InfVarWord d} {m k : ℕ} (h : varOccursInf v m)
    (hk : ∀ t ∈ varPosInf v m, k ≤ t) : k ≤ firstOccInf v m :=
  le_csInf h hk

theorem firstOccInf_congr_varPosInf {d : ℕ} {v₁ v₂ : InfVarWord d} {m₁ m₂ : ℕ}
    (h : varPosInf v₁ m₁ = varPosInf v₂ m₂) : firstOccInf v₁ m₁ = firstOccInf v₂ m₂ := by
  simp only [firstOccInf_def, h]

theorem ne_of_lt_firstOccInf {d : ℕ} {v : InfVarWord d} {m t : ℕ}
    (ht : t < firstOccInf v m) : v t ≠ Sum.inr m := fun h => ht.not_ge (firstOccInf_le h)

theorem firstOccInf_eq_iff {d : ℕ} {v : InfVarWord d} {m t : ℕ} (h : varOccursInf v m) :
    firstOccInf v m = t ↔ v t = Sum.inr m ∧ ∀ s < t, v s ≠ Sum.inr m := by
  refine ⟨?_, fun ⟨ht, hmin⟩ => le_antisymm (firstOccInf_le ht) ?_⟩
  · rintro rfl; exact ⟨apply_firstOccInf h, fun _ hs => ne_of_lt_firstOccInf hs⟩
  · by_contra! hlt; exact hmin _ hlt (apply_firstOccInf h)

theorem firstOccInf_injOn {d : ℕ} (v : InfVarWord d) :
    {m : ℕ | varOccursInf v m}.InjOn (firstOccInf v) := fun _ hm₁ _ hm₂ heq => by
  have h₁ := apply_firstOccInf hm₁
  rw [heq, apply_firstOccInf hm₂] at h₁; exact (Sum.inr.inj h₁).symm

/-- First-occurrence ordering on an infinite variable word. -/
def IsVarOrderedInf {d : ℕ} (v : InfVarWord d) : Prop :=
  ∀ m₁ m₂, varOccursInf v m₁ → varOccursInf v m₂ → m₁ < m₂ →
    firstOccInf v m₁ < firstOccInf v m₂

theorem isVarOrderedInf_def {d : ℕ} (v : InfVarWord d) :
    IsVarOrderedInf v ↔ ∀ m₁ m₂, varOccursInf v m₁ → varOccursInf v m₂ → m₁ < m₂ →
      firstOccInf v m₁ < firstOccInf v m₂ := by rfl

/-- An $\omega$-variable word over `d` has infinitely many occurring variables in strictly
increasing first-occurrence order. -/
def IsOmegaVarWord (d : ℕ) (v : InfVarWord d) : Prop :=
  {m : ℕ | varOccursInf v m}.Infinite ∧ IsVarOrderedInf v

theorem isOmegaVarWord_def (d : ℕ) (v : InfVarWord d) :
    IsOmegaVarWord d v ↔ {m : ℕ | varOccursInf v m}.Infinite ∧ IsVarOrderedInf v := by rfl

/-- A strict $\omega$-variable word over `d` has all variables occurring in strict first-occurrence
order. -/
def IsStrictOmegaVarWord (d : ℕ) (v : InfVarWord d) : Prop :=
  (∀ m, varOccursInf v m) ∧ ∀ m₁ m₂, m₁ < m₂ → firstOccInf v m₁ < firstOccInf v m₂

theorem isStrictOmegaVarWord_def (d : ℕ) (v : InfVarWord d) :
    IsStrictOmegaVarWord d v ↔
      (∀ m, varOccursInf v m) ∧ ∀ m₁ m₂, m₁ < m₂ → firstOccInf v m₁ < firstOccInf v m₂ := by rfl

theorem isStrictOmegaVarWord_intro {d : ℕ} {v : InfVarWord d}
    (hocc : ∀ m, varOccursInf v m)
    (hmono : ∀ m₁ m₂, m₁ < m₂ → firstOccInf v m₁ < firstOccInf v m₂) :
    IsStrictOmegaVarWord d v := ⟨hocc, hmono⟩

theorem IsStrictOmegaVarWord.varOccursInf_all {d : ℕ} {v : InfVarWord d}
    (hv : IsStrictOmegaVarWord d v) (m : ℕ) : varOccursInf v m := hv.1 m

theorem IsStrictOmegaVarWord.strictMono_firstOccInf {d : ℕ} {v : InfVarWord d}
    (hv : IsStrictOmegaVarWord d v) : StrictMono (firstOccInf v) := hv.2

theorem IsStrictOmegaVarWord.id_le_firstOccInf {d : ℕ} {v : InfVarWord d}
    (hv : IsStrictOmegaVarWord d v) (m : ℕ) : m ≤ firstOccInf v m :=
  hv.strictMono_firstOccInf.id_le m

theorem IsStrictOmegaVarWord.isVarOrderedInf {d : ℕ} {v : InfVarWord d}
    (hv : IsStrictOmegaVarWord d v) : IsVarOrderedInf v := fun m₁ m₂ _ _ hlt => hv.2 m₁ m₂ hlt

theorem IsStrictOmegaVarWord.isOmegaVarWord {d : ℕ} {v : InfVarWord d}
    (hv : IsStrictOmegaVarWord d v) : IsOmegaVarWord d v := by
  refine ⟨?_, hv.isVarOrderedInf⟩
  have huniv : {m : ℕ | varOccursInf v m} = Set.univ := Set.eq_univ_of_forall hv.1
  rw [huniv]; exact Set.infinite_univ

@[simp] theorem IsStrictOmegaVarWord.nth_varOccursInf {d : ℕ} {v : InfVarWord d}
    (hv : IsStrictOmegaVarWord d v) (k : ℕ) : Nat.nth (varOccursInf v) k = k :=
  Nat.nth_of_forall fun m _ => hv.1 m

theorem varOccursFin_map_range_iff {d : ℕ} (v : InfVarWord d) (M m : ℕ) :
    varOccursFin ((List.range M).map v) m ↔ ∃ t < M, v t = Sum.inr m := by simp

theorem firstOccFin_map_range_eq_firstOccInf {d : ℕ} {v : InfVarWord d} {M m : ℕ}
    (h : varOccursFin ((List.range M).map v) m) :
    firstOccFin ((List.range M).map v) m = firstOccInf v m := by
  obtain ⟨t, htM, hvt⟩ := (varOccursFin_map_range_iff v M m).mp h
  have hle : firstOccInf v m < M := (firstOccInf_le hvt).trans_lt htM
  refine le_antisymm (firstOccFin_le_of_mem_varPosFin
    ⟨by simpa using hle, by simp [apply_firstOccInf ⟨t, hvt⟩]⟩) ?_
  obtain ⟨hflen, hfget⟩ := firstOccFin_mem_varPosFin h
  simp only [List.length_map, List.length_range] at hflen
  simp only [List.getElem_map, List.getElem_range] at hfget
  exact firstOccInf_le hfget

theorem IsVarOrderedInf.isVarOrderedFin_map_range {d : ℕ} {v : InfVarWord d}
    (hv : IsVarOrderedInf v) (M : ℕ) : IsVarOrderedFin ((List.range M).map v) := by
  intro m₁ m₂ hm₁ hm₂ hlt
  obtain ⟨t₁, _, hv₁⟩ := (varOccursFin_map_range_iff v M m₁).mp hm₁
  obtain ⟨t₂, _, hv₂⟩ := (varOccursFin_map_range_iff v M m₂).mp hm₂
  rw [firstOccFin_map_range_eq_firstOccInf hm₁, firstOccFin_map_range_eq_firstOccInf hm₂]
  exact hv m₁ m₂ ⟨t₁, hv₁⟩ ⟨t₂, hv₂⟩ hlt

private noncomputable def substSymInf {d : ℕ} (v : InfVarWord d) (a : List (Fin d)) :
    VarSym d → Option (Fin d)
  | Sum.inl c => some c
  | Sum.inr m =>
    let _ : DecidablePred (varOccursInf v) := Classical.decPred _
    a[Nat.count (varOccursInf v) m]?

/-- Evaluation $v(\vec{a})$ of an infinite variable word `v` at $\vec{a} \in d^{\hat{n}}$. -/
noncomputable def evalInf {d : ℕ} (v : InfVarWord d) (a : List (Fin d)) : List (Fin d) :=
  ((List.range (firstOccInf v (Nat.nth (varOccursInf v) a.length))).map v).filterMap
    (substSymInf v a)

theorem evalInf_def {d : ℕ} (v : InfVarWord d) (a : List (Fin d)) :
    evalInf v a =
      let _ : DecidablePred (varOccursInf v) := Classical.decPred _
      ((List.range (firstOccInf v (Nat.nth (varOccursInf v) a.length))).map v).filterMap fun
        | Sum.inl c => some c
        | Sum.inr m => a[Nat.count (varOccursInf v) m]? := by
  rw [evalInf]
  exact List.filterMap_congr fun s _ => by cases s <;> rfl

theorem IsOmegaVarWord.count_lt_of_lt_firstOccInf_nth {d : ℕ} {v : InfVarWord d}
    (hv : IsOmegaVarWord d v) [DecidablePred (varOccursInf v)] {k t m : ℕ}
    (ht : t < firstOccInf v (Nat.nth (varOccursInf v) k)) (hvt : v t = Sum.inr m) :
    Nat.count (varOccursInf v) m < k := by
  have hm_occ : varOccursInf v m := ⟨t, hvt⟩
  have hfirst_m : firstOccInf v m ≤ t := firstOccInf_le hvt
  have hk_occ : varOccursInf v (Nat.nth (varOccursInf v) k) := Nat.nth_mem_of_infinite hv.1 k
  by_contra! hle
  rcases hle.eq_or_lt with heq | hlt
  · have hm_eq : Nat.nth (varOccursInf v) k = m := by rw [heq, Nat.nth_count hm_occ]
    rw [hm_eq] at ht; exact (ht.trans_le hfirst_m).false
  · have hm_gt : Nat.nth (varOccursInf v) k < m := by
      have := (Nat.nth_lt_nth hv.1).mpr hlt; rwa [Nat.nth_count hm_occ] at this
    exact ((hv.2 _ _ hk_occ hm_occ hm_gt).trans_le hfirst_m).not_gt ht

private theorem IsOmegaVarWord.substSymInf_isSome {d : ℕ} {v : InfVarWord d}
    (hv : IsOmegaVarWord d v) (a : List (Fin d)) :
    ∀ x ∈ (List.range (firstOccInf v (Nat.nth (varOccursInf v) a.length))).map v,
      (substSymInf v a x).isSome := by
  classical
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at ht
  cases hvt : v t with
  | inl _ => rfl
  | inr m =>
    have hlt := @IsOmegaVarWord.count_lt_of_lt_firstOccInf_nth d v hv (Classical.decPred _)
      a.length t m ht hvt
    simp [substSymInf, List.getElem?_eq_getElem hlt]

/-- Length of `evalInf v a` on an $\omega$-variable word `v`. -/
theorem IsOmegaVarWord.length_evalInf {d : ℕ} {v : InfVarWord d}
    (hv : IsOmegaVarWord d v) (a : List (Fin d)) :
    (evalInf v a).length = firstOccInf v (Nat.nth (varOccursInf v) a.length) := by
  rw [evalInf, length_filterMap_of_forall_mem (hv.substSymInf_isSome a),
    List.length_map, List.length_range]

private theorem IsOmegaVarWord.getElem?_evalInf {d : ℕ} {v : InfVarWord d}
    (hv : IsOmegaVarWord d v) (a : List (Fin d)) {t : ℕ}
    (ht : t < firstOccInf v (Nat.nth (varOccursInf v) a.length)) :
    (evalInf v a)[t]? = substSymInf v a (v t) := by
  have ht' : t < ((List.range (firstOccInf v (Nat.nth (varOccursInf v) a.length))).map v).length :=
    by simpa using ht
  rw [evalInf, getElem?_filterMap_of_forall_mem (hv.substSymInf_isSome a) t ht']
  simp

theorem IsOmegaVarWord.getElem_evalInf_of_inl {d : ℕ} {v : InfVarWord d}
    (hv : IsOmegaVarWord d v) (a : List (Fin d)) {t : ℕ}
    (ht : t < (evalInf v a).length) {c : Fin d} (hvt : v t = Sum.inl c) :
    (evalInf v a)[t]'ht = c := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem ht, hv.getElem?_evalInf a (hv.length_evalInf a ▸ ht)]
  simp [substSymInf, hvt]

theorem IsOmegaVarWord.getElem_evalInf_of_inr {d : ℕ} {v : InfVarWord d}
    (hv : IsOmegaVarWord d v) [DecidablePred (varOccursInf v)] (a : List (Fin d))
    {t m : ℕ} (ht : t < (evalInf v a).length) (hvt : v t = Sum.inr m) :
    (evalInf v a)[t]'ht =
      a[Nat.count (varOccursInf v) m]'(
        hv.count_lt_of_lt_firstOccInf_nth (hv.length_evalInf a ▸ ht) hvt) := by
  have hc_eq : @Nat.count (varOccursInf v) (Classical.decPred _) m =
      Nat.count (varOccursInf v) m := by
    have hsub : (Classical.decPred (varOccursInf v)) = ‹DecidablePred (varOccursInf v)› :=
      Subsingleton.elim _ _
    rw [hsub]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem ht, hv.getElem?_evalInf a (hv.length_evalInf a ▸ ht)]
  simp [substSymInf, hvt, hc_eq, List.getElem?_eq_getElem
    (hv.count_lt_of_lt_firstOccInf_nth (hv.length_evalInf a ▸ ht) hvt)]

@[simp] theorem IsStrictOmegaVarWord.length_evalInf {d : ℕ} {v : InfVarWord d}
    (hv : IsStrictOmegaVarWord d v) (a : List (Fin d)) :
    (evalInf v a).length = firstOccInf v a.length := by
  rw [hv.isOmegaVarWord.length_evalInf, hv.nth_varOccursInf]

theorem IsStrictOmegaVarWord.lt_of_lt_firstOccInf {d : ℕ} {v : InfVarWord d}
    (hv : IsStrictOmegaVarWord d v) {k t m : ℕ}
    (ht : t < firstOccInf v k) (hvt : v t = Sum.inr m) : m < k := by
  by_contra! hle
  exact (ht.trans_le ((hv.strictMono_firstOccInf.monotone hle).trans (firstOccInf_le hvt))).false

theorem IsStrictOmegaVarWord.getElem_evalInf_of_inl {d : ℕ} {v : InfVarWord d}
    (hv : IsStrictOmegaVarWord d v) (a : List (Fin d)) {t : ℕ}
    (ht : t < (evalInf v a).length) {c : Fin d} (hvt : v t = Sum.inl c) :
    (evalInf v a)[t]'ht = c :=
  hv.isOmegaVarWord.getElem_evalInf_of_inl a ht hvt

theorem IsStrictOmegaVarWord.getElem_evalInf_of_inr {d : ℕ} {v : InfVarWord d}
    (hv : IsStrictOmegaVarWord d v) (a : List (Fin d)) {t m : ℕ}
    (ht : t < (evalInf v a).length) (hvt : v t = Sum.inr m) :
    (evalInf v a)[t]'ht =
      a[m]'(hv.lt_of_lt_firstOccInf (hv.length_evalInf a ▸ ht) hvt) := by
  classical
  rw [hv.isOmegaVarWord.getElem_evalInf_of_inr a ht hvt]
  congr 1; exact Nat.count_of_forall fun j _ => hv.1 j

/-- **Prefix evaluation bridge.** On an $\omega$-variable word `v`, once `M` strictly exceeds the
first occurrence of the `a.length`-th occurring variable, `evalInf v a` equals
`evalFin ((List.range M).map v) a`. -/
theorem IsOmegaVarWord.evalInf_eq_evalFin_map_range {d : ℕ} {v : InfVarWord d}
    (hv : IsOmegaVarWord d v) (a : List (Fin d)) {M : ℕ}
    (hM : firstOccInf v (Nat.nth (varOccursInf v) a.length) < M) :
    evalInf v a = evalFin ((List.range M).map v) a := by
  classical
  let u := (List.range M).map v
  let mEnd := Nat.nth (varOccursInf v) a.length
  have hmEnd_occ : varOccursInf v mEnd := Nat.nth_mem_of_infinite hv.1 a.length
  have hu_ord : IsVarOrderedFin u := hv.2.isVarOrderedFin_map_range M
  have hiff_le : ∀ m ≤ mEnd, varOccursFin u m ↔ varOccursInf v m := fun m hm => by
    rw [varOccursFin_map_range_iff]
    refine ⟨fun ⟨t, _, hvt⟩ => ⟨t, hvt⟩, fun hocc => ?_⟩
    rcases hm.eq_or_lt with rfl | hlt
    · exact ⟨firstOccInf v mEnd, hM, apply_firstOccInf hmEnd_occ⟩
    · exact ⟨firstOccInf v m, (hv.2 m mEnd hocc hmEnd_occ hlt).trans hM, apply_firstOccInf hocc⟩
  have hidx_eq : ∀ m ≤ mEnd, varOccursFin u m →
      (sortedVarsFin u).idxOf m = Nat.count (varOccursInf v) m := fun m hm hmu => by
    rw [idxOf_sortedVarsFin_eq_card_filter_lt hmu]
    have hfilt : (occurringVarsFin u).filter (· < m) =
        (Finset.range m).filter (varOccursInf v) := by
      ext x; simp only [Finset.mem_filter, mem_occurringVarsFin, Finset.mem_range]
      exact ⟨fun ⟨hx, hxm⟩ => ⟨hxm, (hiff_le x (by omega)).mp hx⟩,
        fun ⟨hxm, hx⟩ => ⟨(hiff_le x (by omega)).mpr hx, hxm⟩⟩
    rw [hfilt, ← Nat.count_eq_card_filter_range]
  have hmEnd_u : varOccursFin u mEnd := (hiff_le mEnd le_rfl).mpr hmEnd_occ
  have hmEnd_idx : (sortedVarsFin u).idxOf mEnd = a.length := by
    rw [hidx_eq mEnd le_rfl hmEnd_u, Nat.count_nth_of_infinite hv.1 a.length]
  have hidx_lt : (sortedVarsFin u).idxOf mEnd < (sortedVarsFin u).length :=
    List.idxOf_lt_length_of_mem (mem_sortedVarsFin.mpr hmEnd_u)
  have hget_mEnd : (sortedVarsFin u)[a.length]? = some mEnd := by
    rw [List.getElem?_eq_getElem (hmEnd_idx ▸ hidx_lt)]
    congr 1; simpa [hmEnd_idx] using List.getElem_idxOf hidx_lt
  have htrunc : truncLenFin u a.length = firstOccInf v mEnd := by
    rw [truncLenFin_def, hget_mEnd]; exact firstOccFin_map_range_eq_firstOccInf hmEnd_u
  apply List.ext_getElem
  · rw [hv.length_evalInf, hu_ord.length_evalFin, htrunc]
  · intro t ht₁ ht₂
    have htL : t < firstOccInf v mEnd := hv.length_evalInf a ▸ ht₁
    have hut : u[t]'(by simpa [u] using htL.trans hM) = v t := by simp [u]
    cases hvt : v t with
    | inl c =>
      rw [hv.getElem_evalInf_of_inl a ht₁ hvt,
        hu_ord.getElem_evalFin_of_inl a ht₂ (hut.trans hvt)]
    | inr m =>
      have hm_lt : m < mEnd := by
        have := (Nat.nth_lt_nth hv.1).mpr (hv.count_lt_of_lt_firstOccInf_nth htL hvt)
        rwa [Nat.nth_count ⟨t, hvt⟩] at this
      rw [hv.getElem_evalInf_of_inr a ht₁ hvt,
        hu_ord.getElem_evalFin_of_inr a ht₂ (hut.trans hvt)]
      congr 1; exact (hidx_eq m hm_lt.le ((hiff_le m hm_lt.le).mpr ⟨t, hvt⟩)).symm

/-- Specialization of the prefix evaluation bridge to strict $\omega$-variable words. -/
theorem IsStrictOmegaVarWord.evalInf_eq_evalFin_map_range {d : ℕ} {v : InfVarWord d}
    (hv : IsStrictOmegaVarWord d v) (a : List (Fin d)) {M : ℕ}
    (hM : firstOccInf v a.length < M) :
    evalInf v a = evalFin ((List.range M).map v) a := by
  refine hv.isOmegaVarWord.evalInf_eq_evalFin_map_range a ?_
  rw [hv.nth_varOccursInf]; exact hM

/-! ### Computable variable normalization -/

private def countSmallerVarsFin {d : ℕ} (u : FinVarWord d) (m : ℕ) : ℕ :=
  ((occurringVarsFin u).filter (· < m)).card

private theorem countSmallerVarsFin_eq_length_filter {d : ℕ} (u : FinVarWord d) (m : ℕ) :
    countSmallerVarsFin u m =
      ((List.range m).filter (fun j => decide (Sum.inr j ∈ u))).length := by
  have heq : (occurringVarsFin u).filter (· < m) =
      ((List.range m).filter (fun j => decide (Sum.inr j ∈ u))).toFinset := by
    ext j; simp [and_comm]
  rw [countSmallerVarsFin, heq, List.toFinset_card_of_nodup (List.nodup_range.filter _)]

private theorem primrec₂_countSmallerVarsFin {d : ℕ} :
    Primrec₂ (countSmallerVarsFin (d := d)) := by
  have hmem : PrimrecRel fun (j : ℕ) (u : FinVarWord d) => Sum.inr j ∈ u := by
    have hrel : PrimrecRel fun (s : VarSym d) (j : ℕ) => s = Sum.inr j :=
      Primrec.eq.comp Primrec.fst (Primrec.sumInr.comp Primrec.snd)
    exact (hrel.exists_mem_list.comp Primrec.snd Primrec.fst).primrecRel.of_eq fun j u => by simp
  have hfilt : Primrec fun p : FinVarWord d × ℕ =>
      (List.range p.2).filter (fun j => Sum.inr j ∈ p.1) :=
    hmem.listFilter.comp (Primrec.list_range.comp Primrec.snd) Primrec.fst
  exact (Primrec.list_length.comp hfilt).to₂.of_eq fun u m =>
    (countSmallerVarsFin_eq_length_filter u m).symm

/-- Computable variable-index normalization of an infinite variable word `v`. -/
def normalizeInfVarWord {d : ℕ} (v : InfVarWord d) : InfVarWord d :=
  fun t =>
    match v t with
    | Sum.inl c => Sum.inl c
    | Sum.inr m => Sum.inr (countSmallerVarsFin ((List.range (t + 1)).map v) m)

theorem normalizeInfVarWord_def {d : ℕ} (v : InfVarWord d) (t : ℕ) :
    normalizeInfVarWord v t =
      match v t with
      | Sum.inl c => Sum.inl c
      | Sum.inr m =>
        Sum.inr (((occurringVarsFin ((List.range (t + 1)).map v)).filter (· < m)).card) := by rfl

theorem IsVarOrderedInf.normalizeInfVarWord_apply_of_inr {d : ℕ} {v : InfVarWord d}
    (hv : IsVarOrderedInf v) [DecidablePred (varOccursInf v)] {t m : ℕ}
    (hvt : v t = Sum.inr m) :
    normalizeInfVarWord v t = Sum.inr (Nat.count (varOccursInf v) m) := by
  simp only [normalizeInfVarWord, hvt, countSmallerVarsFin, Sum.inr.injEq]
  have hm_occ : varOccursInf v m := ⟨t, hvt⟩
  have hfirst_m : firstOccInf v m ≤ t := firstOccInf_le hvt
  have hset : (occurringVarsFin ((List.range (t + 1)).map v)).filter (· < m) =
      (Finset.range m).filter (varOccursInf v) := by
    ext j; simp only [Finset.mem_filter, mem_occurringVarsFin,
      varOccursFin_map_range_iff, Finset.mem_range]
    exact ⟨fun ⟨⟨s, _, hvs⟩, hjm⟩ => ⟨hjm, ⟨s, hvs⟩⟩, fun ⟨hjm, hj_occ⟩ =>
      ⟨⟨firstOccInf v j, (hv j m hj_occ hm_occ hjm).trans_le (by omega),
        apply_firstOccInf hj_occ⟩, hjm⟩⟩
  rw [hset, ← Nat.count_eq_card_filter_range]

theorem IsOmegaVarWord.varPosInf_normalizeInfVarWord {d : ℕ} {v : InfVarWord d}
    (hv : IsOmegaVarWord d v) (k : ℕ) :
    varPosInf (normalizeInfVarWord v) k = varPosInf v (Nat.nth (varOccursInf v) k) := by
  classical
  ext t; simp only [mem_varPosInf]
  cases hvt : v t with
  | inl c => simp [normalizeInfVarWord, hvt]
  | inr m =>
    rw [hv.2.normalizeInfVarWord_apply_of_inr hvt, Sum.inr.injEq, Sum.inr.injEq]
    exact ⟨fun h => by rw [← h, Nat.nth_count ⟨t, hvt⟩],
      fun h => by rw [h, Nat.count_nth_of_infinite hv.1 k]⟩

theorem IsOmegaVarWord.firstOccInf_normalizeInfVarWord {d : ℕ} {v : InfVarWord d}
    (hv : IsOmegaVarWord d v) (k : ℕ) :
    firstOccInf (normalizeInfVarWord v) k = firstOccInf v (Nat.nth (varOccursInf v) k) := by
  rw [firstOccInf_def, firstOccInf_def, hv.varPosInf_normalizeInfVarWord]

theorem IsOmegaVarWord.isStrictOmegaVarWord_normalizeInfVarWord {d : ℕ} {v : InfVarWord d}
    (hv : IsOmegaVarWord d v) : IsStrictOmegaVarWord d (normalizeInfVarWord v) := by
  refine ⟨fun k => ?_, fun k₁ k₂ hlt => ?_⟩
  · rw [varOccursInf_def, hv.varPosInf_normalizeInfVarWord]
    exact Nat.nth_mem_of_infinite hv.1 k
  · rw [hv.firstOccInf_normalizeInfVarWord, hv.firstOccInf_normalizeInfVarWord]
    exact hv.2 _ _ (Nat.nth_mem_of_infinite hv.1 k₁)
      (Nat.nth_mem_of_infinite hv.1 k₂) ((Nat.nth_lt_nth hv.1).mpr hlt)

theorem IsOmegaVarWord.evalInf_normalizeInfVarWord {d : ℕ} {v : InfVarWord d}
    (hv : IsOmegaVarWord d v) (a : List (Fin d)) :
    evalInf (normalizeInfVarWord v) a = evalInf v a := by
  classical
  have hstrict := hv.isStrictOmegaVarWord_normalizeInfVarWord
  apply List.ext_getElem
  · rw [hstrict.length_evalInf, hv.firstOccInf_normalizeInfVarWord, hv.length_evalInf]
  · intro t ht₁ ht₂
    cases hvt : v t with
    | inl c =>
      have hnt : normalizeInfVarWord v t = Sum.inl c := by simp [normalizeInfVarWord, hvt]
      rw [hstrict.getElem_evalInf_of_inl a ht₁ hnt, hv.getElem_evalInf_of_inl a ht₂ hvt]
    | inr m =>
      rw [hstrict.getElem_evalInf_of_inr a ht₁ (hv.2.normalizeInfVarWord_apply_of_inr hvt),
        hv.getElem_evalInf_of_inr a ht₂ hvt]

/-- Variable normalization preserves oracle-relative computability. -/
theorem computableIn_normalizeInfVarWord {d : ℕ} {O : Set (ℕ →. ℕ)} {v : InfVarWord d}
    (hv : ComputableIn O v) : ComputableIn O (normalizeInfVarWord v) := by
  have hpref : ComputableIn O (fun t : ℕ => (List.range (t + 1)).map v) :=
    (ComputableIn₂.list_range_map (f := fun (_ : Unit) t => v t)
      (hv.comp ComputableIn.snd)).comp
      ((ComputableIn.const ()).pair (ComputableIn.succ.comp ComputableIn.id))
  have hstep : Primrec fun p : FinVarWord d × VarSym d =>
      match p.2 with
      | Sum.inl c => (Sum.inl c : VarSym d)
      | Sum.inr m => Sum.inr (countSmallerVarsFin p.1 m) :=
    (Primrec.sumCasesOn Primrec.snd (Primrec.sumInl.comp Primrec.snd).to₂
      (Primrec.sumInr.comp
        (primrec₂_countSmallerVarsFin.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂).of_eq
      fun p => by cases p.2 <;> rfl
  exact RecursiveIn.of_eq (hstep.computableIn.comp (hpref.pair hv)) fun _ => rfl

/-- For a strict $\omega$-variable word computable in `O`, `firstOccInf v` is computable in `O`. -/
theorem IsStrictOmegaVarWord.computableIn_firstOccInf {d : ℕ} {O : Set (ℕ →. ℕ)}
    {v : InfVarWord d} (hv : IsStrictOmegaVarWord d v) (hvc : ComputableIn O v) :
    ComputableIn O (firstOccInf v) := by
  let test : ℕ → ℕ → ℕ := fun m t => if v t = Sum.inr m then 0 else 1
  have htest_prim : Primrec fun q : VarSym d × ℕ => if q.1 = Sum.inr q.2 then (0 : ℕ) else 1 :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.sumInr.comp Primrec.snd))
      (Primrec.const 0) (Primrec.const 1)
  have htest_comp : ComputableIn₂ O test :=
    htest_prim.computableIn.comp ((hvc.comp ComputableIn.snd).pair ComputableIn.fst)
  refine RecursiveIn.iff_nat.mpr
    ((ComputableIn₂.iff_nat.1 htest_comp).rfind.of_eq_tot fun m => ?_)
  apply Nat.mem_rfind.2
  refine ⟨?_, fun {s} hs => ?_⟩
  · simp [test, apply_firstOccInf (hv.1 m)]
  · simp [test, ne_of_lt_firstOccInf hs]

/-- For a strict $\omega$-variable word computable in `O`, `evalInf v` is computable in `O`. -/
theorem IsStrictOmegaVarWord.computableIn_evalInf {d : ℕ} {O : Set (ℕ →. ℕ)}
    {v : InfVarWord d} (hv : IsStrictOmegaVarWord d v) (hvc : ComputableIn O v) :
    ComputableIn O (evalInf v) := by
  have hM : ComputableIn O (fun a : List (Fin d) => firstOccInf v a.length + 1) :=
    ComputableIn.succ.comp
      ((hv.computableIn_firstOccInf hvc).comp Primrec.list_length.computableIn)
  have hpref : ComputableIn O (fun a : List (Fin d) =>
      (List.range (firstOccInf v a.length + 1)).map v) :=
    (ComputableIn₂.list_range_map (f := fun (_ : Unit) t => v t)
      (hvc.comp ComputableIn.snd)).comp ((ComputableIn.const ()).pair hM)
  refine RecursiveIn.of_eq
    (primrec₂_evalFin.computableIn.comp (hpref.pair ComputableIn.id)) fun a => ?_
  exact congrArg Part.some (hv.evalInf_eq_evalFin_map_range a (Nat.lt_succ_self _)).symm

/-! ### Concrete verification of the binary variable-word example -/

private def examplePrefix : FinVarWord 2 :=
  [Sum.inl 0, Sum.inl 1, Sum.inl 1, Sum.inr 0, Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inl 1,
   Sum.inr 1, Sum.inr 0, Sum.inr 0, Sum.inr 1, Sum.inr 1, Sum.inl 0, Sum.inl 0, Sum.inr 2,
   Sum.inr 2]

/-- Infinite binary variable word extending
$0, 1, 1, x_0, x_0, 0, 1, 1, x_1, x_0, x_0, x_1, x_1, 0, 0, x_2, x_2$ by placing $x_{k + 3}$ at
coordinate $17 + k$. -/
def exampleWord : InfVarWord 2 :=
  fun t =>
    if h : t < 17 then examplePrefix[t]'(by simpa [examplePrefix] using h) else Sum.inr (t - 14)

theorem exampleWord_def (t : ℕ) :
    exampleWord t =
      if h : t < 17 then
        ([Sum.inl 0, Sum.inl 1, Sum.inl 1, Sum.inr 0, Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inl 1,
          Sum.inr 1, Sum.inr 0, Sum.inr 0, Sum.inr 1, Sum.inr 1, Sum.inl 0, Sum.inl 0, Sum.inr 2,
          Sum.inr 2] : FinVarWord 2)[t]'(by simpa using h)
      else Sum.inr (t - 14) := by rfl

theorem subset_varPosInf_exampleWord_zero :
    ({3, 4, 9, 10} : Set ℕ) ⊆ varPosInf exampleWord 0 := by
  intro t ht; rw [mem_varPosInf]; rcases ht with rfl | rfl | rfl | rfl <;> decide

theorem subset_varPosInf_exampleWord_one :
    ({8, 11, 12} : Set ℕ) ⊆ varPosInf exampleWord 1 := by
  intro t ht; rw [mem_varPosInf]; rcases ht with rfl | rfl | rfl <;> decide

theorem varOccursInf_exampleWord (m : ℕ) : varOccursInf exampleWord m := by
  match m with
  | 0 => exact ⟨3, by rw [mem_varPosInf]; decide⟩
  | 1 => exact ⟨8, by rw [mem_varPosInf]; decide⟩
  | 2 => exact ⟨15, by rw [mem_varPosInf]; decide⟩
  | k + 3 =>
    refine ⟨k + 17, ?_⟩
    have h : ¬ k + 17 < 17 := by omega
    rw [mem_varPosInf, exampleWord, dite_eq_right h, show k + 17 - 14 = k + 3 by omega]

theorem firstOccInf_exampleWord_zero : firstOccInf exampleWord 0 = 3 := by
  rw [firstOccInf_eq_iff (varOccursInf_exampleWord 0)]
  exact ⟨by decide, fun s hs =>
    (by decide : ∀ x ∈ List.range 3, exampleWord x ≠ Sum.inr 0) s (List.mem_range.mpr hs)⟩

theorem firstOccInf_exampleWord_one : firstOccInf exampleWord 1 = 8 := by
  rw [firstOccInf_eq_iff (varOccursInf_exampleWord 1)]
  exact ⟨by decide, fun s hs =>
    (by decide : ∀ x ∈ List.range 8, exampleWord x ≠ Sum.inr 1) s (List.mem_range.mpr hs)⟩

theorem firstOccInf_exampleWord_two : firstOccInf exampleWord 2 = 15 := by
  rw [firstOccInf_eq_iff (varOccursInf_exampleWord 2)]
  exact ⟨by decide, fun s hs =>
    (by decide : ∀ x ∈ List.range 15, exampleWord x ≠ Sum.inr 2) s (List.mem_range.mpr hs)⟩

private theorem firstOccInf_exampleWord_add_three (k : ℕ) :
    firstOccInf exampleWord (k + 3) = k + 17 := by
  rw [firstOccInf_eq_iff (varOccursInf_exampleWord (k + 3))]
  refine ⟨by
      have h : ¬ k + 17 < 17 := by omega
      rw [exampleWord, dite_eq_right h, show k + 17 - 14 = k + 3 by omega],
    fun s hs => ?_⟩
  by_cases hs17 : s < 17
  · have hmem : examplePrefix[s]'(by simpa [examplePrefix] using hs17) ∈ examplePrefix :=
      List.getElem_mem _
    rw [exampleWord, dite_eq_left hs17]
    intro heq; rw [heq] at hmem; simp [examplePrefix] at hmem
  · rw [exampleWord, dite_eq_right hs17, ne_eq, Sum.inr.injEq]; omega

theorem isStrictOmegaVarWord_exampleWord : IsStrictOmegaVarWord 2 exampleWord := by
  refine ⟨varOccursInf_exampleWord, strictMono_nat_of_lt_succ fun m => ?_⟩
  match m with
  | 0 => simp [firstOccInf_exampleWord_zero, firstOccInf_exampleWord_one]
  | 1 => simp [firstOccInf_exampleWord_one, firstOccInf_exampleWord_two]
  | 2 => simp [firstOccInf_exampleWord_two, firstOccInf_exampleWord_add_three 0]
  | k + 3 =>
    rw [firstOccInf_exampleWord_add_three k,
      show k + 3 + 1 = (k + 1) + 3 by omega, firstOccInf_exampleWord_add_three (k + 1)]
    omega

theorem evalInf_exampleWord_one_zero :
    evalInf exampleWord [1, 0] = [0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0] := by
  have hM : firstOccInf exampleWord ([1, 0] : List (Fin 2)).length < 17 := by
    simp [firstOccInf_exampleWord_two]
  have hmap : (List.range 17).map exampleWord = examplePrefix := by decide
  have hocc : occurringVarsFin examplePrefix = Finset.range 3 := by
    ext m; simp only [mem_occurringVarsFin, varOccursFin_iff_mem, Finset.mem_range]
    refine ⟨fun hm => by simp [examplePrefix] at hm; omega, fun hm => ?_⟩
    match m with
    | 0 | 1 | 2 => decide
    | _ + 3 => omega
  have hsort : sortedVarsFin examplePrefix = [0, 1, 2] :=
    sortedVarsFin_of_occurringVarsFin_eq_range hocc
  rw [isStrictOmegaVarWord_exampleWord.evalInf_eq_evalFin_map_range [1, 0] hM,
    hmap, evalFin_def, hsort]
  decide

/-! ### Variable-word coloring problems: VWI, VW, OVW -/

/-- A $k$-coloring of the finite $d$-ary tree $d^{<\omega}$. -/
abbrev TreeColoring (d k : ℕ) : Type := List (Fin d) → Fin k

/-- Monochromaticity of an infinite variable word `v` for `c : TreeColoring d k`: all evaluations
$v(\vec{a})$ for $\vec{a} \in d^{<\omega}$ receive the same color. (In the source text the domain
is once printed typographically as $2^{<\omega}$ and elsewhere explicitly as $d^{<\omega}$.) -/
def IsMonoInf {d k : ℕ} (c : TreeColoring d k) (v : InfVarWord d) : Prop :=
  ∀ a b : List (Fin d), c (evalInf v a) = c (evalInf v b)

theorem isMonoInf_def {d k : ℕ} (c : TreeColoring d k) (v : InfVarWord d) :
    IsMonoInf c v ↔ ∀ a b : List (Fin d), c (evalInf v a) = c (evalInf v b) := by rfl

theorem isMonoInf_intro {d k : ℕ} {c : TreeColoring d k} {v : InfVarWord d}
    (h : ∀ a b : List (Fin d), c (evalInf v a) = c (evalInf v b)) : IsMonoInf c v := h

theorem IsMonoInf.eq {d k : ℕ} {c : TreeColoring d k} {v : InfVarWord d}
    (h : IsMonoInf c v) (a b : List (Fin d)) : c (evalInf v a) = c (evalInf v b) := h a b

theorem isMonoInf_iff_exists_color {d k : ℕ} (_hk : 0 < k) (c : TreeColoring d k)
    (v : InfVarWord d) :
    IsMonoInf c v ↔ ∃ col : Fin k, ∀ a : List (Fin d), c (evalInf v a) = col :=
  ⟨fun h => ⟨c (evalInf v []), fun a => h a []⟩, fun ⟨_, hcol⟩ a b => by rw [hcol a, hcol b]⟩

/-- A $\mathrm{VWI}(d, k)$-solution to `c` is a monochromatic $\omega$-variable word over `d`. -/
def IsVwiSolution {d k : ℕ} (c : TreeColoring d k) (v : InfVarWord d) : Prop :=
  IsOmegaVarWord d v ∧ IsMonoInf c v

theorem isVwiSolution_def {d k : ℕ} (c : TreeColoring d k) (v : InfVarWord d) :
    IsVwiSolution c v ↔ IsOmegaVarWord d v ∧ IsMonoInf c v := by rfl

/-- A $\mathrm{VW}(d, k)$-solution to `c` is a $\mathrm{VWI}(d, k)$-solution in which each variable
appears only finitely many times. -/
def IsVwSolution {d k : ℕ} (c : TreeColoring d k) (v : InfVarWord d) : Prop :=
  IsVwiSolution c v ∧ ∀ m, (varPosInf v m).Finite

theorem isVwSolution_def {d k : ℕ} (c : TreeColoring d k) (v : InfVarWord d) :
    IsVwSolution c v ↔ IsVwiSolution c v ∧ ∀ m, (varPosInf v m).Finite := by rfl

/-- An $\mathrm{OVW}(d, k)$-solution to `c` is a $\mathrm{VWI}(d, k)$-solution in which all
occurrences of $x_{m_1}$ strictly precede all occurrences of $x_{m_2}$ whenever both occur and
$m_1 < m_2$. -/
def IsOvwSolution {d k : ℕ} (c : TreeColoring d k) (v : InfVarWord d) : Prop :=
  IsVwiSolution c v ∧
    ∀ m₁ m₂, varOccursInf v m₁ → varOccursInf v m₂ → m₁ < m₂ →
      SetLt (varPosInf v m₁) (varPosInf v m₂)

theorem isOvwSolution_def {d k : ℕ} (c : TreeColoring d k) (v : InfVarWord d) :
    IsOvwSolution c v ↔
      IsVwiSolution c v ∧
        ∀ m₁ m₂, varOccursInf v m₁ → varOccursInf v m₂ → m₁ < m₂ →
          SetLt (varPosInf v m₁) (varPosInf v m₂) := by rfl

/-- On a strict $\omega$-variable word, `IsOvwSolution` is equivalent to adjacent precedence
$P_{x_m}(v) < P_{x_{m + 1}}(v)$ for all $m$. -/
theorem IsStrictOmegaVarWord.isOvwSolution_iff_forall_succ {d k : ℕ}
    {c : TreeColoring d k} {v : InfVarWord d} (hv : IsStrictOmegaVarWord d v) :
    IsOvwSolution c v ↔
      IsVwiSolution c v ∧ ∀ m, SetLt (varPosInf v m) (varPosInf v (m + 1)) := by
  refine and_congr_right fun _ =>
    ⟨fun h m => h m (m + 1) (hv.1 m) (hv.1 (m + 1)) (by omega), fun h m₁ m₂ _ _ hlt => ?_⟩
  have hstep : ∀ r, SetLt (varPosInf v m₁) (varPosInf v (m₁ + r + 1)) := by
    intro r; induction r with
    | zero => simpa using h m₁
    | succ r ih => exact ih.trans_of_nonempty (hv.1 (m₁ + r + 1)) (h (m₁ + r + 1))
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  simpa [Nat.add_assoc] using hstep r

theorem IsVwSolution.isVwiSolution {d k : ℕ} {c : TreeColoring d k} {v : InfVarWord d}
    (h : IsVwSolution c v) : IsVwiSolution c v := h.1

theorem IsOvwSolution.isVwSolution {d k : ℕ} {c : TreeColoring d k} {v : InfVarWord d}
    (h : IsOvwSolution c v) : IsVwSolution c v := by
  refine ⟨h.1, fun m => ?_⟩
  by_cases hm : varOccursInf v m
  · obtain ⟨m₂, hm₂_occ, hm_lt⟩ := h.1.1.1.exists_gt m
    exact (h.2 m m₂ hm hm₂_occ hm_lt).finite_left_of_nonempty hm₂_occ
  · simp [Set.not_nonempty_iff_eq_empty.mp hm]

theorem IsOvwSolution.isVwiSolution {d k : ℕ} {c : TreeColoring d k} {v : InfVarWord d}
    (h : IsOvwSolution c v) : IsVwiSolution c v := h.isVwSolution.isVwiSolution

theorem IsVwiSolution.isOmegaVarWord {d k : ℕ} {c : TreeColoring d k} {v : InfVarWord d}
    (h : IsVwiSolution c v) : IsOmegaVarWord d v := h.1

theorem IsVwiSolution.isMonoInf {d k : ℕ} {c : TreeColoring d k} {v : InfVarWord d}
    (h : IsVwiSolution c v) : IsMonoInf c v := h.2

theorem isVwiSolution_intro {d k : ℕ} {c : TreeColoring d k} {v : InfVarWord d}
    (hv : IsOmegaVarWord d v) (hmono : IsMonoInf c v) : IsVwiSolution c v :=
  ⟨hv, hmono⟩

theorem IsVwSolution.finite_varPosInf {d k : ℕ} {c : TreeColoring d k} {v : InfVarWord d}
    (h : IsVwSolution c v) : ∀ m, (varPosInf v m).Finite := h.2

theorem isVwSolution_intro {d k : ℕ} {c : TreeColoring d k} {v : InfVarWord d}
    (hv : IsVwiSolution c v) (hfin : ∀ m, (varPosInf v m).Finite) : IsVwSolution c v :=
  ⟨hv, hfin⟩

theorem IsOvwSolution.setLt {d k : ℕ} {c : TreeColoring d k} {v : InfVarWord d}
    (h : IsOvwSolution c v) {m₁ m₂ : ℕ} (h₁ : varOccursInf v m₁) (h₂ : varOccursInf v m₂)
    (hlt : m₁ < m₂) : SetLt (varPosInf v m₁) (varPosInf v m₂) :=
  h.2 m₁ m₂ h₁ h₂ hlt

theorem isOvwSolution_intro {d k : ℕ} {c : TreeColoring d k} {v : InfVarWord d}
    (hv : IsVwiSolution c v)
    (hord : ∀ m₁ m₂, varOccursInf v m₁ → varOccursInf v m₂ → m₁ < m₂ →
      SetLt (varPosInf v m₁) (varPosInf v m₂)) : IsOvwSolution c v :=
  ⟨hv, hord⟩

theorem IsVwiSolution.normalizeInfVarWord {d k : ℕ} {c : TreeColoring d k} {v : InfVarWord d}
    (h : IsVwiSolution c v) : IsVwiSolution c (normalizeInfVarWord v) := by
  refine ⟨h.1.isStrictOmegaVarWord_normalizeInfVarWord.isOmegaVarWord, fun a b => ?_⟩
  rw [h.1.evalInf_normalizeInfVarWord a, h.1.evalInf_normalizeInfVarWord b]; exact h.2 a b

theorem IsVwSolution.normalizeInfVarWord {d k : ℕ} {c : TreeColoring d k} {v : InfVarWord d}
    (h : IsVwSolution c v) : IsVwSolution c (normalizeInfVarWord v) :=
  ⟨h.1.normalizeInfVarWord, fun m => by rw [h.1.1.varPosInf_normalizeInfVarWord m]; exact h.2 _⟩

theorem IsOvwSolution.normalizeInfVarWord {d k : ℕ} {c : TreeColoring d k} {v : InfVarWord d}
    (h : IsOvwSolution c v) : IsOvwSolution c (normalizeInfVarWord v) := by
  refine ⟨h.1.normalizeInfVarWord, fun m₁ m₂ _ _ hlt => ?_⟩
  rw [h.1.1.varPosInf_normalizeInfVarWord m₁, h.1.1.varPosInf_normalizeInfVarWord m₂]
  exact h.2 _ _ (Nat.nth_mem_of_infinite h.1.1.1 m₁)
    (Nat.nth_mem_of_infinite h.1.1.1 m₂) ((Nat.nth_lt_nth h.1.1.1).mpr hlt)

/-! ### Oracle representation and relative computability of solutions -/

/-- Partial-function oracle encoding `c : TreeColoring d k` via Gödel encodings. -/
def coloringOracle {d k : ℕ} (c : TreeColoring d k) : ℕ →. ℕ :=
  fun n => Part.bind (Encodable.decode (α := List (Fin d)) n) fun a =>
    Part.some (Encodable.encode (c a))

theorem coloringOracle_def {d k : ℕ} (c : TreeColoring d k) (n : ℕ) :
    coloringOracle c n =
      Part.bind (Encodable.decode (α := List (Fin d)) n) fun a =>
        Part.some (Encodable.encode (c a)) := by rfl

/-- `c` is computable in `O` iff `coloringOracle c` is recursive in `O`. -/
theorem coloringOracle_recursiveIn_iff {d k : ℕ} {O : Set (ℕ →. ℕ)} (c : TreeColoring d k) :
    ComputableIn O c ↔ Nat.RecursiveIn O (coloringOracle c) := by
  unfold ComputableIn RecursiveIn coloringOracle
  exact ⟨fun h => h.of_eq fun n => by simp, fun h => h.of_eq fun n => by simp⟩

theorem computableIn_self_coloringOracle {d k : ℕ} (c : TreeColoring d k) :
    ComputableIn {coloringOracle c} c :=
  (coloringOracle_recursiveIn_iff c).mpr (Nat.RecursiveIn.oracle _ rfl)

theorem ComputableIn.of_coloringOracle {d k : ℕ} {α β : Type*} [Primcodable α] [Primcodable β]
    {O : Set (ℕ →. ℕ)} {c : TreeColoring d k} {f : α → β}
    (hc : ComputableIn O c) (hf : ComputableIn {coloringOracle c} f) :
    ComputableIn O f :=
  Nat.RecursiveIn.subst hf fun _ hg =>
    Set.mem_singleton_iff.mp hg ▸ (coloringOracle_recursiveIn_iff c).mp hc

/-- Predicate stating that an infinite variable word `v` is computable relative to `c`. -/
def IsComputableFromColoring {d k : ℕ} (c : TreeColoring d k) (v : InfVarWord d) : Prop :=
  ComputableIn {coloringOracle c} v

theorem isComputableFromColoring_def {d k : ℕ} (c : TreeColoring d k) (v : InfVarWord d) :
    IsComputableFromColoring c v ↔ ComputableIn {coloringOracle c} v := by rfl

theorem isComputableFromColoring_of_computableIn {d k : ℕ} {c : TreeColoring d k}
    {v : InfVarWord d} (h : ComputableIn {coloringOracle c} v) :
    IsComputableFromColoring c v := h

theorem IsComputableFromColoring.computableIn {d k : ℕ} {O : Set (ℕ →. ℕ)}
    {c : TreeColoring d k} {v : InfVarWord d}
    (hc : ComputableIn O c) (hv : IsComputableFromColoring c v) :
    ComputableIn O v := ComputableIn.of_coloringOracle hc hv

/-- Computability-theoretic formulation of $\mathrm{VWI}(d, k)$. -/
def EveryVwiAdmitsComputableSolution (d k : ℕ) : Prop :=
  ∀ c : TreeColoring d k, ∃ v : InfVarWord d, IsVwiSolution c v ∧ IsComputableFromColoring c v

theorem everyVwiAdmitsComputableSolution_def (d k : ℕ) :
    EveryVwiAdmitsComputableSolution d k ↔
      ∀ c : TreeColoring d k, ∃ v : InfVarWord d,
        IsVwiSolution c v ∧ IsComputableFromColoring c v := by rfl

/-- Computability-theoretic formulation of $\mathrm{VW}(d, k)$. -/
def EveryVwAdmitsComputableSolution (d k : ℕ) : Prop :=
  ∀ c : TreeColoring d k, ∃ v : InfVarWord d, IsVwSolution c v ∧ IsComputableFromColoring c v

theorem everyVwAdmitsComputableSolution_def (d k : ℕ) :
    EveryVwAdmitsComputableSolution d k ↔
      ∀ c : TreeColoring d k, ∃ v : InfVarWord d,
        IsVwSolution c v ∧ IsComputableFromColoring c v := by rfl

/-- Computability-theoretic formulation of $\mathrm{OVW}(d, k)$. -/
def EveryOvwAdmitsComputableSolution (d k : ℕ) : Prop :=
  ∀ c : TreeColoring d k, ∃ v : InfVarWord d, IsOvwSolution c v ∧ IsComputableFromColoring c v

theorem everyOvwAdmitsComputableSolution_def (d k : ℕ) :
    EveryOvwAdmitsComputableSolution d k ↔
      ∀ c : TreeColoring d k, ∃ v : InfVarWord d,
        IsOvwSolution c v ∧ IsComputableFromColoring c v := by rfl

theorem EveryOvwAdmitsComputableSolution.everyVwAdmitsComputableSolution {d k : ℕ}
    (h : EveryOvwAdmitsComputableSolution d k) : EveryVwAdmitsComputableSolution d k :=
  fun c => let ⟨v, hv, hc⟩ := h c; ⟨v, hv.isVwSolution, hc⟩

theorem EveryVwAdmitsComputableSolution.everyVwiAdmitsComputableSolution {d k : ℕ}
    (h : EveryVwAdmitsComputableSolution d k) : EveryVwiAdmitsComputableSolution d k :=
  fun c => let ⟨v, hv, hc⟩ := h c; ⟨v, hv.isVwiSolution, hc⟩

end Papers.arxiv_2012_13588
