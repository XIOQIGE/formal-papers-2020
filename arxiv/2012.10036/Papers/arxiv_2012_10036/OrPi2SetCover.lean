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

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Foundations.Data.List.ListsUpTo
public import Papers.arxiv_2012_10036.CircuitNorm

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Pairing

/-!
# Color-Coded Bracket Reduction from `OrPi2` to Unweighted `SetCover`

Constructs the color-coded bracket `SetCover` instance (`orPi2ToSetCover`, `wcs2ToSetCover`) from
a disjunction of `Π_{2, c}` formulas and proves exact correctness (`orPi2ToSetCover_mem_iff`).
-/

public section

namespace Papers.arxiv_2012_10036

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean.Unbounded
open Turing.MultiTapeTM

/-! ### Color-Coded Bracket Reduction from `OrPi2` to `SetCover` -/

section OrPi2ToSetCover

/-- Tag `0`: selector color-class ground element. -/
@[expose] def eSel : ℕ := 0
/-- Tag `1`: color-class ground element for index tuple `aIdx`. -/
@[expose] def eColor (aIdx : ℕ) : ℕ := 6 * aIdx + 1
/-- Tag `2`: lower-consistency element `s_{A[p]} ≤ vals[p]` at threshold `t`. -/
@[expose] def eGe (aIdx p t : ℕ) : ℕ := 6 * Nat.pair aIdx (Nat.pair p t) + 2
/-- Tag `3`: upper-consistency element `vals[p] ≤ s_{A[p]}` at threshold `t`. -/
@[expose] def eLe (aIdx p t : ℕ) : ℕ := 6 * Nat.pair aIdx (Nat.pair p t) + 3
/-- Tag `4`: strict-order element `s_a < s_{a+1}` at threshold `t`. -/
@[expose] def eLt (a t : ℕ) : ℕ := 6 * Nat.pair a t + 4
/-- Tag `5`: clause element for branch `α`, clause `i`. -/
@[expose] def eClause (α i : ℕ) : ℕ := 6 * Nat.pair α i + 5

private lemma eColor_injective : Function.Injective eColor := fun a b h => by
  simp only [eColor] at h; omega

private lemma eGe_injective {a1 p1 t1 a2 p2 t2 : ℕ} (h : eGe a1 p1 t1 = eGe a2 p2 t2) :
    a1 = a2 ∧ p1 = p2 ∧ t1 = t2 := by
  simp only [eGe] at h
  have h1 : Nat.pair a1 (Nat.pair p1 t1) = Nat.pair a2 (Nat.pair p2 t2) := by omega
  have h2 := Nat.pair_eq_pair.mp h1
  have h3 := Nat.pair_eq_pair.mp h2.2
  exact ⟨h2.1, h3.1, h3.2⟩

private lemma eLe_injective {a1 p1 t1 a2 p2 t2 : ℕ} (h : eLe a1 p1 t1 = eLe a2 p2 t2) :
    a1 = a2 ∧ p1 = p2 ∧ t1 = t2 := by
  simp only [eLe] at h
  have h1 : Nat.pair a1 (Nat.pair p1 t1) = Nat.pair a2 (Nat.pair p2 t2) := by omega
  have h2 := Nat.pair_eq_pair.mp h1
  have h3 := Nat.pair_eq_pair.mp h2.2
  exact ⟨h2.1, h3.1, h3.2⟩

private lemma eLt_injective {a1 t1 a2 t2 : ℕ} (h : eLt a1 t1 = eLt a2 t2) :
    a1 = a2 ∧ t1 = t2 := by
  simp only [eLt] at h
  exact Nat.pair_eq_pair.mp (by omega)

private lemma eClause_injective {α1 i1 α2 i2 : ℕ} (h : eClause α1 i1 = eClause α2 i2) :
    α1 = α2 ∧ i1 = i2 := by
  simp only [eClause] at h
  exact Nat.pair_eq_pair.mp (by omega)

/-- Check whether a single literal `(v, pol)` is witnessed by the index-value bracket `(A, vals)`
for weight `k ≥ 1`. -/
@[expose] def litWitnessed (k : ℕ) (A vals : List ℕ) (l : Lit) : Bool :=
  if l.2 then
    (List.range A.length).any fun p => decide (vals.getD p 0 = l.1)
  else
    (List.range A.length).any (fun p => decide (A.getD p 0 = 0 ∧ l.1 < vals.getD p 0)) ||
    (List.range A.length).any (fun p => decide (A.getD p 0 + 1 = k ∧ vals.getD p 0 < l.1)) ||
    (List.range A.length).any fun p =>
      (List.range A.length).any fun q =>
        decide (A.getD p 0 + 1 = A.getD q 0 ∧ vals.getD p 0 < l.1 ∧ l.1 < vals.getD q 0)

/-- Check whether every literal in term `T` is witnessed by `(A, vals)`. -/
@[expose] def termWitnessed (k : ℕ) (A vals : List ℕ) (T : Term) : Bool :=
  T.all (litWitnessed k A vals)

/-- Check whether some term in clause `cl` is witnessed by `(A, vals)`. -/
@[expose] def clauseWitnessed (k : ℕ) (A vals : List ℕ) (cl : Clause) : Bool :=
  cl.any (termWitnessed k A vals)

/-- Soundness of `litWitnessed` when `vals` matches a strictly increasing sequence `s : ℕ → ℕ`
of length `k`. -/
private lemma evalLit_of_litWitnessed {k : ℕ} {s : ℕ → ℕ}
    (hs_mono : StrictMonoOn s (Set.Iio k))
    {A vals : List ℕ} (hA : ∀ p < A.length, A.getD p 0 < k)
    (hvals : ∀ p < A.length, vals.getD p 0 = s (A.getD p 0))
    {l : Lit} (hw : litWitnessed k A vals l = true) :
    evalLit (fun i => decide (∃ a < k, s a = i)) l = true := by
  unfold litWitnessed at hw
  cases hpol : l.2 with
  | true =>
    simp only [hpol, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hw
    obtain ⟨p, hp, hpv⟩ := hw
    rw [evalLit_eq_true, hpol, decide_eq_true_eq]
    exact ⟨A.getD p 0, hA p hp, (hvals p hp).symm.trans hpv⟩
  | false =>
    simp only [hpol, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, List.any_eq_true,
      List.mem_range, decide_eq_true_eq] at hw
    rw [evalLit_eq_true, hpol, decide_eq_false_iff_not]
    simp only [not_exists, not_and]
    intro a ha hsa
    rcases hw with (⟨p, hp, hA0, hlt⟩ | ⟨p, hp, hAk, hlt⟩) | ⟨p, hp, q, hq, hApq, hlt1, hlt2⟩
    · rw [hvals p hp, hA0, ← hsa] at hlt
      have h0le : s 0 ≤ s a := by
        rcases Nat.eq_zero_or_pos a with rfl | hpos
        · exact le_rfl
        · exact (hs_mono (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr ha) hpos).le
      omega
    · rw [hvals p hp, ← hsa] at hlt
      have hle : s a ≤ s (A.getD p 0) := by
        rcases eq_or_lt_of_le (show a ≤ A.getD p 0 by omega) with hEq | hlt'
        · rw [hEq]
        · exact (hs_mono (Set.mem_Iio.mpr ha) (Set.mem_Iio.mpr (hA p hp)) hlt').le
      omega
    · rw [hvals p hp, ← hsa] at hlt1
      rw [hvals q hq, ← hsa] at hlt2
      rcases le_or_gt a (A.getD p 0) with hle | hgt
      · have : s a ≤ s (A.getD p 0) := by
          rcases eq_or_lt_of_le hle with hEq | hlt'
          · rw [hEq]
          · exact (hs_mono (Set.mem_Iio.mpr ha) (Set.mem_Iio.mpr (hA p hp)) hlt').le
        omega
      · have hqle : A.getD q 0 ≤ a := by omega
        have : s (A.getD q 0) ≤ s a := by
          rcases eq_or_lt_of_le hqle with hEq | hlt'
          · rw [hEq]
          · exact (hs_mono (Set.mem_Iio.mpr (hA q hq)) (Set.mem_Iio.mpr ha) hlt').le
        omega

/-- Completeness of `termWitnessed`: any satisfied term of length `≤ c` is witnessed by some
index list `A` of length `≤ 2 * c` over `List.range k` and `vals = A.map s`. -/
private lemma exists_bracket_termWitnessed {k c : ℕ} (hk : 1 ≤ k) {s : ℕ → ℕ}
    {T : Term} (hTlen : T.length ≤ c)
    (hTeval : evalTerm (fun i => decide (∃ a < k, s a = i)) T = true) :
    ∃ A : List ℕ, A.length ≤ 2 * c ∧ (∀ a ∈ A, a < k) ∧
      termWitnessed k A (A.map s) T = true := by
  -- For a single satisfied literal, find a witnessing index list of length ≤ 2.
  have hlit : ∀ l : Lit, evalLit (fun i => decide (∃ a < k, s a = i)) l = true →
      ∃ A : List ℕ, A.length ≤ 2 ∧ (∀ a ∈ A, a < k) ∧
        litWitnessed k A (A.map s) l = true := by
    intro l hev
    cases hpol : l.2 with
    | true =>
      rw [evalLit_eq_true, hpol, decide_eq_true_eq] at hev
      obtain ⟨a, ha, hsa⟩ := hev
      refine ⟨[a], by simp, by simpa using ha, ?_⟩
      simp [litWitnessed, hpol, hsa]
    | false =>
      rw [evalLit_eq_true, hpol, decide_eq_false_iff_not] at hev
      simp only [not_exists, not_and] at hev
      by_cases h0 : l.1 < s 0
      · refine ⟨[0], by simp, by simp; omega, ?_⟩
        simp [litWitnessed, hpol, h0]
      · by_cases hlast : s (k - 1) < l.1
        · refine ⟨[k - 1], by simp, by intro a ha; simp at ha; omega, ?_⟩
          simp only [litWitnessed, hpol, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
            List.any_eq_true, List.mem_range, decide_eq_true_eq]
          exact Or.inl (Or.inr ⟨0, by simp, by simp; omega, by simpa using hlast⟩)
        · -- `s 0 ≤ l.1 ≤ s (k - 1)` and `l.1 ≠ s a` for all `a < k`:
          -- pick the largest `a < k` with `s a < l.1`.
          have hs0lt : s 0 < l.1 := lt_of_le_of_ne (Nat.le_of_not_lt h0) (hev 0 (by omega))
          let S : Finset ℕ := (Finset.range k).filter fun a => s a < l.1
          have hSne : S.Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs0lt⟩⟩
          let a := S.max' hSne
          have haS : a ∈ S := Finset.max'_mem S hSne
          have hak : a < k := Finset.mem_range.mp (Finset.mem_filter.mp haS).1
          have hsal : s a < l.1 := (Finset.mem_filter.mp haS).2
          have ha1k : a + 1 < k := by
            by_contra hge
            have haeq : a = k - 1 := by omega
            rw [haeq] at hsal
            exact hlast hsal
          have hsa1l : l.1 < s (a + 1) := by
            have hnot : ¬ s (a + 1) < l.1 := fun hlt => by
              have hle := Finset.le_max' S (a + 1)
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha1k, hlt⟩)
              omega
            exact lt_of_le_of_ne (Nat.le_of_not_lt hnot) (Ne.symm (hev (a + 1) ha1k))
          refine ⟨[a, a + 1], by simp, by
            intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> omega, ?_⟩
          simp only [litWitnessed, hpol, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
            List.any_eq_true, List.mem_range, decide_eq_true_eq]
          refine Or.inr ⟨0, by simp, 1, by simp, by simp, by simpa using hsal, by simpa using hsa1l⟩
  -- Monotonicity of `litWitnessed` under sublist/subset of `A` when `vals = A.map s`.
  have hmono : ∀ {A B : List ℕ} {l : Lit}, (∀ a ∈ A, a ∈ B) →
      litWitnessed k A (A.map s) l = true → litWitnessed k B (B.map s) l = true := by
    intro A B l hsub hw
    have hex : ∀ p < A.length, ∃ p' < B.length, B.getD p' 0 = A.getD p 0 := by
      intro p hp
      have hmem : A[p] ∈ B := hsub A[p] (List.getElem_mem hp)
      obtain ⟨p', hp', hEq⟩ := List.getElem_of_mem hmem
      exact ⟨p', hp', by simp [hp, hp', hEq]⟩
    have hmapD : ∀ (L : List ℕ) (p : ℕ), p < L.length → (L.map s).getD p 0 = s (L.getD p 0) := by
      intro L p hp
      simp [hp]
    unfold litWitnessed at hw ⊢
    cases hpol : l.2 with
    | true =>
      simp only [hpol, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hw ⊢
      obtain ⟨p, hp, hv⟩ := hw
      obtain ⟨p', hp', hEq⟩ := hex p hp
      refine ⟨p', hp', ?_⟩
      rw [hmapD B p' hp', hEq, ← hmapD A p hp]
      exact hv
    | false =>
      simp only [hpol, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, List.any_eq_true,
        List.mem_range, decide_eq_true_eq] at hw ⊢
      rcases hw with (⟨p, hp, h1, h2⟩ | ⟨p, hp, h1, h2⟩) | ⟨p, hp, q, hq, h1, h2, h3⟩
      · obtain ⟨p', hp', hEq⟩ := hex p hp
        refine Or.inl (Or.inl ⟨p', hp', by rw [hEq]; exact h1, ?_⟩)
        rw [hmapD B p' hp', hEq, ← hmapD A p hp]; exact h2
      · obtain ⟨p', hp', hEq⟩ := hex p hp
        refine Or.inl (Or.inr ⟨p', hp', by rw [hEq]; exact h1, ?_⟩)
        rw [hmapD B p' hp', hEq, ← hmapD A p hp]; exact h2
      · obtain ⟨p', hp', hEqp⟩ := hex p hp
        obtain ⟨q', hq', hEqq⟩ := hex q hq
        refine Or.inr ⟨p', hp', q', hq', by rw [hEqp, hEqq]; exact h1, ?_, ?_⟩
        · rw [hmapD B p' hp', hEqp, ← hmapD A p hp]; exact h2
        · rw [hmapD B q' hq', hEqq, ← hmapD A q hq]; exact h3
  -- Induct on `T` to concatenate witnessing lists of length ≤ 2.
  have hbuild : ∀ (L : Term), evalTerm (fun i => decide (∃ a < k, s a = i)) L = true →
      ∃ A : List ℕ, A.length ≤ 2 * L.length ∧ (∀ a ∈ A, a < k) ∧
        termWitnessed k A (A.map s) L = true := by
    intro L hL
    induction L with
    | nil => exact ⟨[], by simp, by simp, by simp [termWitnessed]⟩
    | cons l rest ih =>
      simp only [evalTerm_cons, Bool.and_eq_true] at hL
      obtain ⟨A₁, hA₁len, hA₁k, hA₁w⟩ := hlit l hL.1
      obtain ⟨A₂, hA₂len, hA₂k, hA₂w⟩ := ih hL.2
      refine ⟨A₁ ++ A₂, by simp only [List.length_append, List.length_cons]; omega,
        fun a ha => (List.mem_append.mp ha).elim (hA₁k a) (hA₂k a), ?_⟩
      simp only [termWitnessed, List.all_cons, Bool.and_eq_true]
      refine ⟨hmono (fun a ha => List.mem_append_left A₂ ha) hA₁w, ?_⟩
      rw [termWitnessed, List.all_eq_true] at hA₂w
      rw [List.all_eq_true]
      exact fun l' hl' => hmono (fun a ha => List.mem_append_right A₁ ha) (hA₂w l' hl')
  obtain ⟨A, hAlen, hAk, hAw⟩ := hbuild T hTeval
  exact ⟨A, hAlen.trans (Nat.mul_le_mul_left 2 hTlen), hAk, hAw⟩

/-- Ground universe of the color-coded bracket Set Cover instance for `1 ≤ k ≤ n`. -/
@[expose] def scGround (c n k : ℕ) (F : OrPi2) : List ℕ :=
  let idxLists := (List.range k).listsUpTo (2 * c)
  [eSel] ++
    (List.range idxLists.length).map eColor ++
    (List.range idxLists.length).flatMap (fun aIdx =>
      (List.range (idxLists.getD aIdx []).length).flatMap fun p =>
        (List.range n).flatMap fun t => [eGe aIdx p t, eLe aIdx p t]) ++
    (List.range (k - 1)).flatMap (fun a => (List.range n).map fun t => eLt a t) ++
    (List.range F.length).flatMap fun α =>
      (List.range (F.getD α []).length).map fun i => eClause α i

/-- Selector set `E_α` for outer branch `α < F.length`. -/
@[expose] def selectorSet (F : OrPi2) (α : ℕ) : List ℕ :=
  eSel :: (List.range F.length).flatMap fun α' =>
    if α' == α then []
    else (List.range (F.getD α' []).length).map fun i => eClause α' i

/-- Bracket set `S(aIdx, vals)` for `A = idxLists[aIdx]` and value list `vals`. -/
@[expose] def bracketSet (c n k : ℕ) (F : OrPi2) (aIdx : ℕ) (vals : List ℕ) : List ℕ :=
  let idxLists := (List.range k).listsUpTo (2 * c)
  let A := idxLists.getD aIdx []
  [eColor aIdx] ++
    (List.range A.length).flatMap (fun p =>
      (List.range n).flatMap fun t =>
        (if t ≤ vals.getD p 0 then [eGe aIdx p t] else []) ++
        (if vals.getD p 0 ≤ t then [eLe aIdx p t] else [])) ++
    (if A.length == 1 then
      let a := A.getD 0 0
      let s := vals.getD 0 0
      (List.range idxLists.length).flatMap (fun aIdx' =>
        (List.range (idxLists.getD aIdx' []).length).flatMap fun p =>
          if (idxLists.getD aIdx' []).getD p 0 == a then
            (List.range n).flatMap fun t =>
              (if s < t then [eGe aIdx' p t] else []) ++
              (if t < s then [eLe aIdx' p t] else [])
          else []) ++
      (List.range n).flatMap fun t =>
        (if a + 1 < k ∧ s < t then [eLt a t] else []) ++
        (if 0 < a ∧ t < s then [eLt (a - 1) t] else [])
    else []) ++
    (List.range F.length).flatMap fun α =>
      (List.range (F.getD α []).length).flatMap fun i =>
        if clauseWitnessed k A vals ((F.getD α []).getD i []) then [eClause α i] else []

/-- Candidate sets of the color-coded bracket Set Cover instance for `1 ≤ k ≤ n`. -/
@[expose] def scSets (c n k : ℕ) (F : OrPi2) : List (List ℕ) :=
  let idxLists := (List.range k).listsUpTo (2 * c)
  let allVals := (List.range n).listsUpTo (2 * c)
  (List.range F.length).map (selectorSet F) ++
    (List.range idxLists.length).flatMap fun aIdx =>
      let A := idxLists.getD aIdx []
      (allVals.filter fun vals => vals.length == A.length).map fun vals =>
        bracketSet c n k F aIdx vals

/-- The reduction from `(n, F, k)` (with term width `≤ c`) to unweighted `SetCover`. -/
@[expose] def orPi2ToSetCover (c n k : ℕ) (F : OrPi2) : SetSystem × ℕ :=
  if n < k then (⟨[0], []⟩, 0)
  else if k == 0 then
    if evalOrPi2 (fun _ => false) F then (⟨[], []⟩, 0) else (⟨[0], []⟩, 0)
  else
    let idxLists := (List.range k).listsUpTo (2 * c)
    (⟨scGround c n k F, scSets c n k F⟩, 1 + idxLists.length)

/-- Complete polynomial-time fpt-reduction from `WCS 2 d` to `SetCover`. -/
@[expose] def wcs2ToSetCover (d : ℕ) (x : WCSInstance 2 d) : SetSystem × ℕ :=
  let n := x.circuit.toCircuit.1
  let gates := x.circuit.toCircuit.2.code.1
  let o := x.circuit.toCircuit.2.code.2.getD 0 0
  let F := toOrPi2 d n gates o true
  orPi2ToSetCover (2 ^ d) n x.weight F

/-! #### Helper lemmas for correctness of `orPi2ToSetCover` -/

private lemma eSel_mem_selectorSet (F : OrPi2) (α : ℕ) : eSel ∈ selectorSet F α :=
  List.mem_cons_self

private lemma eColor_notMem_selectorSet (F : OrPi2) (α aIdx : ℕ) :
    eColor aIdx ∉ selectorSet F α := by
  simp only [selectorSet, List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and]
  refine ⟨by simp [eColor, eSel], fun α' _ h => ?_⟩
  split_ifs at h
  · simp at h
  · obtain ⟨i, -, heq⟩ := List.mem_map.mp h
    simp only [eColor, eClause] at heq; omega

private lemma eSel_notMem_bracketSet (c n k : ℕ) (F : OrPi2) (aIdx : ℕ) (vals : List ℕ) :
    eSel ∉ bracketSet c n k F aIdx vals := by
  simp only [bracketSet, List.mem_append, List.mem_singleton, List.mem_flatMap, not_or]
  refine ⟨⟨⟨by simp [eSel, eColor], ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨p, -, t, -, h | h⟩ <;> split_ifs at h <;> simp [eSel, eGe, eLe] at h
  · split_ifs
    · intro h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨aIdx', -, h⟩ := List.mem_flatMap.mp h
        obtain ⟨p, -, h⟩ := List.mem_flatMap.mp h
        split_ifs at h
        · obtain ⟨t, -, h⟩ := List.mem_flatMap.mp h
          rcases List.mem_append.mp h with h | h <;> split_ifs at h <;>
            simp [eSel, eGe, eLe] at h
        · simp at h
      · obtain ⟨t, -, h⟩ := List.mem_flatMap.mp h
        rcases List.mem_append.mp h with h | h <;> split_ifs at h <;>
          simp [eSel, eLt] at h
    · simp
  · rintro ⟨α, -, i, -, h⟩
    split_ifs at h <;> simp [eSel, eClause] at h

private lemma eColor_mem_bracketSet_iff (c n k : ℕ) (F : OrPi2) (aIdx aIdx' : ℕ)
    (vals : List ℕ) : eColor aIdx' ∈ bracketSet c n k F aIdx vals ↔ aIdx' = aIdx := by
  constructor
  · intro h
    simp only [bracketSet, List.mem_append, List.mem_singleton, List.mem_flatMap] at h
    rcases h with ((heq | ⟨p, -, t, -, h | h⟩) | h) | ⟨α, -, i, -, h⟩
    · exact eColor_injective heq
    · split_ifs at h <;> simp [eColor, eGe] at h; omega
    · split_ifs at h <;> simp [eColor, eLe] at h; omega
    · split_ifs at h
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨aIdx'', -, h⟩ := List.mem_flatMap.mp h
          obtain ⟨p, -, h⟩ := List.mem_flatMap.mp h
          split_ifs at h
          · obtain ⟨t, -, h⟩ := List.mem_flatMap.mp h
            rcases List.mem_append.mp h with h | h <;> split_ifs at h <;>
              simp [eColor, eGe, eLe] at h <;> omega
          · simp at h
        · obtain ⟨t, -, h⟩ := List.mem_flatMap.mp h
          rcases List.mem_append.mp h with h | h <;> split_ifs at h <;>
            simp [eColor, eLt] at h <;> omega
      · simp at h
    · split_ifs at h <;> simp [eColor, eClause] at h; omega
  · rintro rfl
    simp [bracketSet]

private lemma eLt_notMem_selectorSet (F : OrPi2) (α a t : ℕ) :
    eLt a t ∉ selectorSet F α := by
  simp only [selectorSet, List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and]
  refine ⟨by simp [eLt, eSel], fun α' _ h => ?_⟩
  split_ifs at h
  · simp at h
  · obtain ⟨i, -, heq⟩ := List.mem_map.mp h
    simp only [eLt, eClause] at heq; omega

private lemma eGe_notMem_selectorSet (F : OrPi2) (α aIdx p t : ℕ) :
    eGe aIdx p t ∉ selectorSet F α := by
  simp only [selectorSet, List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and]
  refine ⟨by simp [eGe, eSel], fun α' _ h => ?_⟩
  split_ifs at h
  · simp at h
  · obtain ⟨i, -, heq⟩ := List.mem_map.mp h
    simp only [eGe, eClause] at heq; omega

private lemma eLe_notMem_selectorSet (F : OrPi2) (α aIdx p t : ℕ) :
    eLe aIdx p t ∉ selectorSet F α := by
  simp only [selectorSet, List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and]
  refine ⟨by simp [eLe, eSel], fun α' _ h => ?_⟩
  split_ifs at h
  · simp at h
  · obtain ⟨i, -, heq⟩ := List.mem_map.mp h
    simp only [eLe, eClause] at heq; omega

private lemma eClause_mem_selectorSet_iff (F : OrPi2) (α α' i : ℕ) :
    eClause α' i ∈ selectorSet F α ↔ α' < F.length ∧ α' ≠ α ∧ i < (F.getD α' []).length := by
  simp only [selectorSet, List.mem_cons, List.mem_flatMap, List.mem_range]
  constructor
  · rintro (heq | ⟨β, hβ, h⟩)
    · simp [eClause, eSel] at heq
    · split_ifs at h with hβα
      · simp at h
      · obtain ⟨j, hj, heq⟩ := List.mem_map.mp h
        obtain ⟨rfl, rfl⟩ := eClause_injective heq.symm
        exact ⟨hβ, by simpa using hβα, List.mem_range.mp hj⟩
  · rintro ⟨hα', hne, hi⟩
    refine Or.inr ⟨α', hα', ?_⟩
    simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, List.mem_map,
      List.mem_range]
    exact ⟨i, hi, rfl⟩

private lemma eClause_mem_bracketSet_iff (c n k : ℕ) (F : OrPi2) (aIdx : ℕ) (vals : List ℕ)
    (α i : ℕ) :
    eClause α i ∈ bracketSet c n k F aIdx vals ↔
      α < F.length ∧ i < (F.getD α []).length ∧
        clauseWitnessed k (((List.range k).listsUpTo (2 * c)).getD aIdx []) vals
          ((F.getD α []).getD i []) = true := by
  simp only [bracketSet, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range]
  constructor
  · rintro (((heq | ⟨p, -, t, -, h | h⟩) | h) | ⟨β, hβ, j, hj, h⟩)
    · simp only [eClause, eColor] at heq; omega
    · split_ifs at h <;> simp [eClause, eGe] at h; omega
    · split_ifs at h <;> simp [eClause, eLe] at h; omega
    · split_ifs at h
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨aIdx', -, h⟩ := List.mem_flatMap.mp h
          obtain ⟨p, -, h⟩ := List.mem_flatMap.mp h
          split_ifs at h
          · obtain ⟨t, -, h⟩ := List.mem_flatMap.mp h
            rcases List.mem_append.mp h with h | h <;> split_ifs at h <;>
              simp [eClause, eGe, eLe] at h <;> omega
          · simp at h
        · obtain ⟨t, -, h⟩ := List.mem_flatMap.mp h
          rcases List.mem_append.mp h with h | h <;> split_ifs at h <;>
            simp [eClause, eLt] at h <;> omega
      · simp at h
    · split_ifs at h with hcw
      · simp only [List.mem_singleton] at h
        obtain ⟨rfl, rfl⟩ := eClause_injective h.symm
        exact ⟨hβ, hj, hcw⟩
      · simp at h
  · rintro ⟨hα, hi, hcw⟩
    refine Or.inr ⟨α, hα, i, hi, ?_⟩
    simp only [hcw, ↓reduceIte, List.mem_singleton]

private lemma eLt_mem_bracketSet_imp {c n k : ℕ} {F : OrPi2} {aIdx : ℕ} {vals : List ℕ}
    {a t : ℕ} (h : eLt a t ∈ bracketSet c n k F aIdx vals) :
    let A := ((List.range k).listsUpTo (2 * c)).getD aIdx []
    A.length = 1 ∧
      ((A.getD 0 0 = a ∧ vals.getD 0 0 < t) ∨
       (A.getD 0 0 = a + 1 ∧ t < vals.getD 0 0)) := by
  simp only [bracketSet, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range] at h
  rcases h with (((heq | ⟨p, -, t', -, h | h⟩) | h) | ⟨β, -, j, -, h⟩)
  · simp only [eLt, eColor] at heq; omega
  · split_ifs at h <;> simp [eLt, eGe] at h; omega
  · split_ifs at h <;> simp [eLt, eLe] at h; omega
  · split_ifs at h with hlen1
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨aIdx', -, h⟩ := List.mem_flatMap.mp h
        obtain ⟨p, -, h⟩ := List.mem_flatMap.mp h
        split_ifs at h
        · obtain ⟨t', -, h⟩ := List.mem_flatMap.mp h
          rcases List.mem_append.mp h with h | h <;> split_ifs at h <;>
            simp [eLt, eGe, eLe] at h <;> omega
        · simp at h
      · obtain ⟨t', -, h⟩ := List.mem_flatMap.mp h
        refine ⟨beq_iff_eq.mp hlen1, ?_⟩
        rcases List.mem_append.mp h with h | h
        · split_ifs at h with hcond
          · simp only [List.mem_singleton] at h
            obtain ⟨rfl, rfl⟩ := eLt_injective h.symm
            exact Or.inl ⟨rfl, hcond.2⟩
          · simp at h
        · split_ifs at h with hcond
          · simp only [List.mem_singleton] at h
            obtain ⟨rfl, rfl⟩ := eLt_injective h.symm
            exact Or.inr ⟨by omega, hcond.2⟩
          · simp at h
    · simp at h
  · split_ifs at h <;> simp [eLt, eClause] at h; omega

private lemma eGe_mem_bracketSet_imp {c n k : ℕ} {F : OrPi2} {aIdx bIdx p t : ℕ}
    {vals : List ℕ} (h : eGe bIdx p t ∈ bracketSet c n k F aIdx vals) :
    let idxLists := (List.range k).listsUpTo (2 * c)
    let A := idxLists.getD aIdx []
    (aIdx = bIdx ∧ t ≤ vals.getD p 0) ∨
      (A.length = 1 ∧ (idxLists.getD bIdx []).getD p 0 = A.getD 0 0 ∧ vals.getD 0 0 < t) := by
  simp only [bracketSet, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range] at h
  rcases h with (((heq | ⟨p', -, t', -, h | h⟩) | h) | ⟨β, -, j, -, h⟩)
  · simp only [eGe, eColor] at heq; omega
  · split_ifs at h with hle
    · simp only [List.mem_singleton] at h
      obtain ⟨rfl, rfl, rfl⟩ := eGe_injective h.symm
      exact Or.inl ⟨rfl, hle⟩
    · simp at h
  · split_ifs at h <;> simp [eGe, eLe] at h; omega
  · split_ifs at h with hlen1
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨aIdx', -, h⟩ := List.mem_flatMap.mp h
        obtain ⟨p', -, h⟩ := List.mem_flatMap.mp h
        split_ifs at h with haeq
        · obtain ⟨t', -, h⟩ := List.mem_flatMap.mp h
          rcases List.mem_append.mp h with h | h
          · split_ifs at h with hlt
            · simp only [List.mem_singleton] at h
              obtain ⟨rfl, rfl, rfl⟩ := eGe_injective h.symm
              exact Or.inr ⟨beq_iff_eq.mp hlen1, beq_iff_eq.mp haeq, hlt⟩
            · simp at h
          · split_ifs at h <;> simp [eGe, eLe] at h; omega
        · simp at h
      · obtain ⟨t', -, h⟩ := List.mem_flatMap.mp h
        rcases List.mem_append.mp h with h | h <;> split_ifs at h <;>
          simp [eGe, eLt] at h <;> omega
    · simp at h
  · split_ifs at h <;> simp [eGe, eClause] at h; omega

private lemma eLe_mem_bracketSet_imp {c n k : ℕ} {F : OrPi2} {aIdx bIdx p t : ℕ}
    {vals : List ℕ} (h : eLe bIdx p t ∈ bracketSet c n k F aIdx vals) :
    let idxLists := (List.range k).listsUpTo (2 * c)
    let A := idxLists.getD aIdx []
    (aIdx = bIdx ∧ vals.getD p 0 ≤ t) ∨
      (A.length = 1 ∧ (idxLists.getD bIdx []).getD p 0 = A.getD 0 0 ∧ t < vals.getD 0 0) := by
  simp only [bracketSet, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range] at h
  rcases h with (((heq | ⟨p', -, t', -, h | h⟩) | h) | ⟨β, -, j, -, h⟩)
  · simp only [eLe, eColor] at heq; omega
  · split_ifs at h <;> simp [eLe, eGe] at h; omega
  · split_ifs at h with hle
    · simp only [List.mem_singleton] at h
      obtain ⟨rfl, rfl, rfl⟩ := eLe_injective h.symm
      exact Or.inl ⟨rfl, hle⟩
    · simp at h
  · split_ifs at h with hlen1
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨aIdx', -, h⟩ := List.mem_flatMap.mp h
        obtain ⟨p', -, h⟩ := List.mem_flatMap.mp h
        split_ifs at h with haeq
        · obtain ⟨t', -, h⟩ := List.mem_flatMap.mp h
          rcases List.mem_append.mp h with h | h
          · split_ifs at h <;> simp [eLe, eGe] at h; omega
          · split_ifs at h with hlt
            · simp only [List.mem_singleton] at h
              obtain ⟨rfl, rfl, rfl⟩ := eLe_injective h.symm
              exact Or.inr ⟨beq_iff_eq.mp hlen1, beq_iff_eq.mp haeq, hlt⟩
            · simp at h
        · simp at h
      · obtain ⟨t', -, h⟩ := List.mem_flatMap.mp h
        rcases List.mem_append.mp h with h | h <;> split_ifs at h <;>
          simp [eLe, eLt] at h <;> omega
    · simp at h
  · split_ifs at h <;> simp [eLe, eClause] at h; omega

private lemma orPi2ToSetCover_mp_pos {c n k : ℕ} (hc : 1 ≤ c) (hk1 : 1 ≤ k) {F : OrPi2}
    (hcov : ((⟨scGround c n k F, scSets c n k F⟩ : SetSystem),
      1 + ((List.range k).listsUpTo (2 * c)).length) ∈ SetCover) :
    ∃ x : BitString n, BitString.weight x = k ∧
      evalOrPi2 (fun i => if h : i < n then x ⟨i, h⟩ else false) F = true := by
  classical
  set idxLists := (List.range k).listsUpTo (2 * c)
  set allVals := (List.range n).listsUpTo (2 * c)
  have hidx_nd : idxLists.Nodup := List.nodup_listsUpTo List.nodup_range _
  -- Locate every singleton `[a]` (`a < k`) uniquely inside `idxLists`.
  have hsing_mem : ∀ a < k, [a] ∈ idxLists := fun a ha =>
    List.mem_listsUpTo.mpr ⟨by simp; omega, by simpa using ha⟩
  -- Every element of `scSets c n k F` is either a selector set or a bracket set.
  have hset_shape : ∀ i : Fin (scSets c n k F).length,
      (∃ α < F.length, (scSets c n k F)[i] = selectorSet F α) ∨
      (∃ aIdx < idxLists.length, ∃ vals ∈ allVals,
  vals.length = (idxLists.getD aIdx []).length ∧
  (scSets c n k F)[i] = bracketSet c n k F aIdx vals) := by
    intro i
    have hmem := List.getElem_mem i.isLt
    simp only [scSets, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      List.mem_filter, beq_iff_eq] at hmem
    rcases hmem with ⟨α, hα, hEq⟩ | ⟨aIdx, haIdx, vals, ⟨hvals, hlen⟩, hEq⟩
    · exact Or.inl ⟨α, hα, hEq.symm⟩
    · exact Or.inr ⟨aIdx, haIdx, vals, hvals, hlen, hEq.symm⟩
  rcases hcov with ⟨C, hCcov, hCcard⟩
  -- Tag each element of `C` with its unique color class in `Fin (1 + idxLists.length)`.
  have hsel_cov : ∃ i ∈ C, eSel ∈ (scSets c n k F)[i] :=
    hCcov eSel (by simp [scGround])
  have hcol_cov : ∀ aIdx < idxLists.length, ∃ i ∈ C, eColor aIdx ∈ (scSets c n k F)[i] :=
    fun aIdx haIdx => hCcov (eColor aIdx) (by
      simp only [scGround, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨aIdx, haIdx, rfl⟩))))
  -- Each set in `scSets` covers at most one of `{eSel} ∪ {eColor aIdx}`:
  -- define the map `tag : Fin (scSets ...).length → Fin (1 + idxLists.length)`.
  let tag : Fin (scSets c n k F).length → Fin (1 + idxLists.length) := fun i =>
    if h : ∃ aIdx < idxLists.length, eColor aIdx ∈ (scSets c n k F)[i] then
      ⟨1 + h.choose, by have := h.choose_spec.1; omega⟩
    else ⟨0, by omega⟩
  have htag_surj : ∀ j : Fin (1 + idxLists.length), ∃ i ∈ C, tag i = j := by
    intro ⟨j, hj⟩
    cases j with
    | zero =>
      obtain ⟨i, hiC, hisel⟩ := hsel_cov
      refine ⟨i, hiC, ?_⟩
      have hno : ¬ ∃ aIdx < idxLists.length, eColor aIdx ∈ (scSets c n k F)[i] := by
        rcases hset_shape i with ⟨α, _, hEq⟩ | ⟨aIdx, _, vals, _, _, hEq⟩
        · rw [hEq]; rintro ⟨aIdx, -, hcol⟩; exact eColor_notMem_selectorSet F α aIdx hcol
        · rw [hEq] at hisel; exact absurd hisel (eSel_notMem_bracketSet c n k F aIdx vals)
      simp only [tag, hno, ↓reduceDIte]
    | succ aIdx =>
      have haIdx : aIdx < idxLists.length := by omega
      obtain ⟨i, hiC, hicol⟩ := hcol_cov aIdx haIdx
      refine ⟨i, hiC, ?_⟩
      have hex : ∃ a < idxLists.length, eColor a ∈ (scSets c n k F)[i] := ⟨aIdx, haIdx, hicol⟩
      simp only [tag, hex, ↓reduceDIte, Fin.mk.injEq]
      rcases hset_shape i with ⟨α, _, hEq⟩ | ⟨bIdx, _, vals, _, _, hEq⟩
      · rw [hEq] at hicol; exact absurd hicol (eColor_notMem_selectorSet F α aIdx)
      · have h1 : eColor hex.choose ∈ bracketSet c n k F bIdx vals := hEq ▸ hex.choose_spec.2
        have h2 : eColor aIdx ∈ bracketSet c n k F bIdx vals := hEq ▸ hicol
        rw [eColor_mem_bracketSet_iff] at h1 h2
        omega
  -- Since `C.card ≤ 1 + idxLists.length` and `tag` maps `C` surjectively onto `Fin (1 +
  -- idxLists.length)`,
  -- `tag` is injective on `C`!
  have hCeq : C.card = 1 + idxLists.length := by
    have hge : 1 + idxLists.length ≤ C.card := by
      have := Finset.card_le_card_of_surjOn (t := Finset.univ) tag (fun j _ => by
        obtain ⟨i, hiC, hti⟩ := htag_surj j; exact ⟨i, hiC, hti⟩)
      simpa using this
    omega
  have htag_inj : Set.InjOn tag C := by
    have himg : C.image tag = Finset.univ := by
      ext j; simp only [Finset.mem_image, Finset.mem_univ, iff_true]; exact htag_surj j
    have hcard_eq : (C.image tag).card = C.card := by
      rw [himg, Finset.card_univ, Fintype.card_fin, hCeq]
    exact Finset.injOn_of_card_image_eq hcard_eq
  -- Extract the unique chosen selector `α*` and unique chosen bracket `(aIdx, vals_aIdx)`.
  obtain ⟨iSel, hiSelC, hiSel_mem⟩ := hsel_cov
  have hiSel_tag : tag iSel = ⟨0, by omega⟩ := by
    have hno : ¬ ∃ aIdx < idxLists.length, eColor aIdx ∈ (scSets c n k F)[iSel] := by
      rcases hset_shape iSel with ⟨α, _, hEq⟩ | ⟨aIdx, _, vals, _, _, hEq⟩
      · rw [hEq]; rintro ⟨aIdx, -, hc'⟩; exact eColor_notMem_selectorSet F α aIdx hc'
      · rw [hEq] at hiSel_mem
        exact absurd hiSel_mem (eSel_notMem_bracketSet c n k F aIdx vals)
    simp only [tag, hno, ↓reduceDIte]
  obtain ⟨αStar, hαStar_lt, hiSel_eq⟩ :
      ∃ α < F.length, (scSets c n k F)[iSel] = selectorSet F α := by
    rcases hset_shape iSel with h | ⟨aIdx, _, vals, _, _, hEq⟩
    · exact h
    · rw [hEq] at hiSel_mem; exact absurd hiSel_mem (eSel_notMem_bracketSet c n k F aIdx vals)
  have h_only_sel : ∀ i ∈ C, (∃ α < F.length, (scSets c n k F)[i] = selectorSet F α) →
      i = iSel := by
    intro i hiC ⟨α, _, hEq⟩
    have hti : tag i = ⟨0, by omega⟩ := by
      have hno : ¬ ∃ aIdx < idxLists.length, eColor aIdx ∈ (scSets c n k F)[i] := by
        rw [hEq]; rintro ⟨aIdx, -, hc'⟩; exact eColor_notMem_selectorSet F α aIdx hc'
      simp only [tag, hno, ↓reduceDIte]
    exact htag_inj hiC hiSelC (hti.trans hiSel_tag.symm)
  -- For each `aIdx < idxLists.length`, extract the unique chosen `vals` from `C`.
  have hchoose_br : ∀ aIdx < idxLists.length,
      ∃ (i : Fin (scSets c n k F).length) (vals : List ℕ),
        i ∈ C ∧ vals ∈ allVals ∧ vals.length = (idxLists.getD aIdx []).length ∧
        (scSets c n k F)[i] = bracketSet c n k F aIdx vals ∧
        ∀ i' ∈ C, ∀ vals', (scSets c n k F)[i'] = bracketSet c n k F aIdx vals' → i' = i := by
    intro aIdx haIdx
    obtain ⟨i, hiC, hicol⟩ := hcol_cov aIdx haIdx
    rcases hset_shape i with ⟨α, _, hEq⟩ | ⟨bIdx, _, vals, hvals, hlen, hEq⟩
    · rw [hEq] at hicol; exact absurd hicol (eColor_notMem_selectorSet F α aIdx)
    · have hba : aIdx = bIdx :=
      (eColor_mem_bracketSet_iff c n k F bIdx aIdx vals).mp (hEq ▸ hicol)
      subst hba
      refine ⟨i, vals, hiC, hvals, hlen, hEq, fun i' hi'C vals' hEq' => ?_⟩
      have hti : tag i = ⟨1 + aIdx, by omega⟩ := by
        have hex : ∃ a < idxLists.length, eColor a ∈ (scSets c n k F)[i] :=
          ⟨aIdx, haIdx, hicol⟩
        simp only [tag, hex, ↓reduceDIte, Fin.mk.injEq]
        have h1 : eColor hex.choose ∈ bracketSet c n k F aIdx vals := hEq ▸ hex.choose_spec.2
        rw [eColor_mem_bracketSet_iff] at h1; omega
      have hti' : tag i' = ⟨1 + aIdx, by omega⟩ := by
        have hicol' : eColor aIdx ∈ (scSets c n k F)[i'] := by
          rw [hEq', eColor_mem_bracketSet_iff]
        have hex : ∃ a < idxLists.length, eColor a ∈ (scSets c n k F)[i'] :=
          ⟨aIdx, haIdx, hicol'⟩
        simp only [tag, hex, ↓reduceDIte, Fin.mk.injEq]
        have h1 : eColor hex.choose ∈ bracketSet c n k F aIdx vals' :=
          hEq' ▸ hex.choose_spec.2
        rw [eColor_mem_bracketSet_iff] at h1; omega
      exact htag_inj hi'C hiC (hti'.trans hti.symm)
  -- Extract chosen value list `chosenVals aIdx` for each `aIdx < idxLists.length`.
  let chosenI (aIdx : ℕ) : Option (Fin (scSets c n k F).length) :=
    if h : aIdx < idxLists.length then some (hchoose_br aIdx h).choose else none
  let chosenVals (aIdx : ℕ) : List ℕ :=
    if h : aIdx < idxLists.length then (hchoose_br aIdx h).choose_spec.choose else []
  have hchosen_spec : ∀ (aIdx : ℕ) (h : aIdx < idxLists.length),
      ∃ i ∈ C, chosenVals aIdx ∈ allVals ∧
        (chosenVals aIdx).length = (idxLists.getD aIdx []).length ∧
        (scSets c n k F)[i] = bracketSet c n k F aIdx (chosenVals aIdx) ∧
        ∀ i' ∈ C, ∀ vals', (scSets c n k F)[i'] = bracketSet c n k F aIdx vals' → i' = i := by
    intro aIdx h
    have hsp := (hchoose_br aIdx h).choose_spec.choose_spec
    refine ⟨(hchoose_br aIdx h).choose, hsp.1, ?_, ?_, ?_, hsp.2.2.2.2⟩
    all_goals simp only [chosenVals, h, ↓reduceDIte]
    · exact hsp.2.1
    · exact hsp.2.2.1
    · exact hsp.2.2.2.1
  have hchosen_unique : ∀ i ∈ C, ∀ aIdx < idxLists.length, ∀ vals,
      (scSets c n k F)[i] = bracketSet c n k F aIdx vals →
      (scSets c n k F)[i] = bracketSet c n k F aIdx (chosenVals aIdx) := by
    intro i hiC aIdx haIdx vals hEq
    obtain ⟨i₀, _, _, _, hEq₀, huniq⟩ := hchosen_spec aIdx haIdx
    rw [huniq i hiC vals hEq, hEq₀]
  -- Extract the singleton index `sIdx a < idxLists.length` for each `a < k`.
  have hsIdx_ex : ∀ a < k, ∃ aIdx < idxLists.length, idxLists.getD aIdx [] = [a] := by
    intro a ha
    obtain ⟨aIdx, haIdx, hEq⟩ := List.getElem_of_mem (hsing_mem a ha)
    exact ⟨aIdx, haIdx, by simp [haIdx, hEq]⟩
  let sIdx (a : ℕ) : ℕ := if h : a < k then (hsIdx_ex a h).choose else 0
  have hsIdx_lt : ∀ a < k, sIdx a < idxLists.length := fun a ha => by
    simp only [sIdx, ha, ↓reduceDIte]; exact (hsIdx_ex a ha).choose_spec.1
  have hsIdx_eq : ∀ a < k, idxLists.getD (sIdx a) [] = [a] := fun a ha => by
    simp only [sIdx, ha, ↓reduceDIte]; exact (hsIdx_ex a ha).choose_spec.2
  have hidx_eq_sIdx : ∀ aIdx < idxLists.length, ∀ a < k,
      idxLists.getD aIdx [] = [a] → aIdx = sIdx a := by
    intro aIdx haIdx a ha hEq
    have h1 : idxLists[aIdx] = [a] := by simpa [List.getD_eq_getElem, haIdx] using hEq
    have h2 : idxLists[sIdx a]'(hsIdx_lt a ha) = [a] := by
      simpa [List.getD_eq_getElem, hsIdx_lt a ha] using hsIdx_eq a ha
    exact (List.Nodup.getElem_inj_iff hidx_nd).mp (h1.trans h2.symm)
  have hlist_eq_sing : ∀ {L : List ℕ} {v : ℕ}, L.length = 1 → L.getD 0 0 = v → L = [v] := by
    rintro (_ | ⟨x, _ | ⟨y, t⟩⟩) v h1 h2 <;> simp_all
  -- Define `s : ℕ → ℕ` from the chosen singleton brackets.
  let s (a : ℕ) : ℕ := (chosenVals (sIdx a)).getD 0 0
  have hs_lt_n : ∀ a < k, s a < n := by
    intro a ha
    obtain ⟨_, _, hvals, hlen, -, -⟩ := hchosen_spec (sIdx a) (hsIdx_lt a ha)
    rw [hsIdx_eq a ha] at hlen
    have h0 : 0 < (chosenVals (sIdx a)).length := by simp at hlen; omega
    have hmem : (chosenVals (sIdx a))[0] ∈ chosenVals (sIdx a) := List.getElem_mem h0
    have hrange := (List.mem_listsUpTo.mp hvals).2 _ hmem
    simpa [s, List.getD_eq_getElem, h0] using List.mem_range.mp hrange
  -- Prove `s a < s (a + 1)` for all `a + 1 < k` using `eLt a (s a)`!
  have hs_succ : ∀ a, a + 1 < k → s a < s (a + 1) := by
    intro a ha1
    have ha : a < k := by omega
    have ht : s a < n := hs_lt_n a ha
    have hmemG : eLt a (s a) ∈ scGround c n k F := by
      simp only [scGround, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨a, by omega, s a, ht, rfl⟩)
    obtain ⟨i, hiC, hi_cov⟩ := hCcov (eLt a (s a)) hmemG
    rcases hset_shape i with ⟨α, _, hEq⟩ | ⟨bIdx, hbIdx, vals, _, _, hEq⟩
    · rw [hEq] at hi_cov; exact absurd hi_cov (eLt_notMem_selectorSet F α a (s a))
    · have hEq' := hchosen_unique i hiC bIdx hbIdx vals hEq
      have hlt_imp := eLt_mem_bracketSet_imp (hEq' ▸ hi_cov)
      rcases hlt_imp with ⟨hlen1, ⟨hA0, hlt⟩ | ⟨hA0, hlt⟩⟩
      · have hAeq : idxLists.getD bIdx [] = [a] := hlist_eq_sing hlen1 hA0
        have hbEq : bIdx = sIdx a := hidx_eq_sIdx bIdx hbIdx a ha hAeq
        rw [hbEq] at hlt
        exact absurd hlt (lt_irrefl _)
      · have hAeq : idxLists.getD bIdx [] = [a + 1] := hlist_eq_sing hlen1 hA0
        have hbEq : bIdx = sIdx (a + 1) := hidx_eq_sIdx bIdx hbIdx (a + 1) ha1 hAeq
        rw [hbEq] at hlt
        exact hlt
  have hs_mono : StrictMonoOn s (Set.Iio k) := by
    intro a ha b hb hab
    simp only [Set.mem_Iio] at ha hb
    have hstep : ∀ d, a + d + 1 < k → s a < s (a + d + 1) := by
      intro d
      induction d with
      | zero => intro h; exact hs_succ a h
      | succ d ih =>
        intro h
        exact (ih (by omega)).trans (hs_succ (a + d + 1) h)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    exact hstep d hb
  -- Prove `chosenVals aIdx` matches `s` at every position `p` using `eGe` and `eLe`!
  have hA_lt_k : ∀ aIdx < idxLists.length, ∀ p < (idxLists.getD aIdx []).length,
      (idxLists.getD aIdx []).getD p 0 < k := by
    intro aIdx haIdx p hp
    have hA_mem : idxLists.getD aIdx [] ∈ idxLists := by
      rw [List.getD_eq_getElem _ _ haIdx]; exact List.getElem_mem haIdx
    have hp_mem : (idxLists.getD aIdx [])[p] ∈ idxLists.getD aIdx [] := List.getElem_mem hp
    have hr := List.mem_range.mp ((List.mem_listsUpTo.mp hA_mem).2 _ hp_mem)
    rwa [List.getD_eq_getElem _ _ hp]
  have hchosen_eq_s : ∀ aIdx < idxLists.length, ∀ p < (idxLists.getD aIdx []).length,
      (chosenVals aIdx).getD p 0 = s ((idxLists.getD aIdx []).getD p 0) := by
    intro aIdx haIdx p hp
    set a := (idxLists.getD aIdx []).getD p 0
    have hak : a < k := hA_lt_k aIdx haIdx p hp
    apply le_antisymm
    · -- Show `(chosenVals aIdx).getD p 0 ≤ s a` using `eLe aIdx p (s a)`:
      have ht : s a < n := hs_lt_n a hak
      have hmemG : eLe aIdx p (s a) ∈ scGround c n k F := by
        simp only [scGround, List.mem_append, List.mem_flatMap, List.mem_range]
        exact Or.inl (Or.inl (Or.inr ⟨aIdx, haIdx, p, hp, s a, ht, by simp⟩))
      obtain ⟨i, hiC, hi_cov⟩ := hCcov (eLe aIdx p (s a)) hmemG
      rcases hset_shape i with ⟨α, _, hEq⟩ | ⟨bIdx, hbIdx, vals, _, _, hEq⟩
      · rw [hEq] at hi_cov; exact absurd hi_cov (eLe_notMem_selectorSet F α aIdx p (s a))
      · have hEq' := hchosen_unique i hiC bIdx hbIdx vals hEq
        rcases eLe_mem_bracketSet_imp (hEq' ▸ hi_cov) with ⟨rfl, hle⟩ | ⟨hlen1, hA0, hlt⟩
        · exact hle
        · have hBeq : idxLists.getD bIdx [] = [a] := hlist_eq_sing hlen1 hA0.symm
          have hbEq : bIdx = sIdx a := hidx_eq_sIdx bIdx hbIdx a hak hBeq
          rw [hbEq] at hlt
          exact absurd hlt (lt_irrefl _)
    · -- Show `s a ≤ (chosenVals aIdx).getD p 0` using `eGe aIdx p (s a)`:
      have ht : s a < n := hs_lt_n a hak
      have hmemG : eGe aIdx p (s a) ∈ scGround c n k F := by
        simp only [scGround, List.mem_append, List.mem_flatMap, List.mem_range]
        exact Or.inl (Or.inl (Or.inr ⟨aIdx, haIdx, p, hp, s a, ht, by simp⟩))
      obtain ⟨i, hiC, hi_cov⟩ := hCcov (eGe aIdx p (s a)) hmemG
      rcases hset_shape i with ⟨α, _, hEq⟩ | ⟨bIdx, hbIdx, vals, _, _, hEq⟩
      · rw [hEq] at hi_cov; exact absurd hi_cov (eGe_notMem_selectorSet F α aIdx p (s a))
      · have hEq' := hchosen_unique i hiC bIdx hbIdx vals hEq
        rcases eGe_mem_bracketSet_imp (hEq' ▸ hi_cov) with ⟨rfl, hle⟩ | ⟨hlen1, hA0, hlt⟩
        · exact hle
        · have hBeq : idxLists.getD bIdx [] = [a] := hlist_eq_sing hlen1 hA0.symm
          have hbEq : bIdx = sIdx a := hidx_eq_sIdx bIdx hbIdx a hak hBeq
          rw [hbEq] at hlt
          exact absurd hlt (lt_irrefl _)
  -- Construct the weight-`k` BitString `x` and verify `evalPi2` on branch `αStar`!
  let x : BitString n := fun i => decide (∃ a < k, s a = i.1)
  have hx_wt : BitString.weight x = k := by
    have himg : (Finset.univ.filter fun i : Fin n => x i = true).map Fin.valEmbedding =
        (Finset.range k).image s := by
      ext v
      simp only [x, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_image, Finset.mem_range, decide_eq_true_eq]
      exact ⟨fun ⟨i, ⟨a, ha, hsa⟩, hv⟩ => ⟨a, ha, hsa.trans hv⟩,
        fun ⟨a, ha, hsa⟩ => ⟨⟨s a, hs_lt_n a ha⟩, ⟨a, ha, rfl⟩, hsa⟩⟩
    rw [BitString.weight, ← Finset.card_map Fin.valEmbedding, himg,
      Finset.card_image_of_injOn (Finset.coe_range k ▸ hs_mono.injOn), Finset.card_range]
  have hx_fn : (fun i => if h : i < n then x ⟨i, h⟩ else false) =
      (fun i => decide (∃ a < k, s a = i)) := by
    funext i
    by_cases hi : i < n
    · simp [x, hi]
    · simp only [hi, ↓reduceDIte]
      symm
      simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro a ha hsa; have := hs_lt_n a ha; omega
  refine ⟨x, hx_wt, ?_⟩
  rw [hx_fn, evalOrPi2_eq_true]
  refine ⟨F[αStar], List.getElem_mem hαStar_lt, ?_⟩
  rw [evalPi2_eq_true]
  intro cl hcl
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl
  have hj' : j < (F.getD αStar []).length := by
    simpa [List.getD_eq_getElem, hαStar_lt] using hj
  have hmemG : eClause αStar j ∈ scGround c n k F := by
    simp only [scGround, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    exact Or.inr ⟨αStar, hαStar_lt, j, hj', rfl⟩
  obtain ⟨i, hiC, hi_cov⟩ := hCcov (eClause αStar j) hmemG
  rcases hset_shape i with ⟨α, hα, hEq⟩ | ⟨aIdx, haIdx, vals, _, _, hEq⟩
  · have hi_eq : i = iSel := h_only_sel i hiC ⟨α, hα, hEq⟩
    rw [hi_eq, hiSel_eq, eClause_mem_selectorSet_iff] at hi_cov
    exact absurd rfl hi_cov.2.1
  · have hEq' := hchosen_unique i hiC aIdx haIdx vals hEq
    have hcw := ((eClause_mem_bracketSet_iff c n k F aIdx (chosenVals aIdx) αStar j).mp
      (hEq' ▸ hi_cov)).2.2
    have hcl_eq : (F.getD αStar []).getD j [] = F[αStar][j] := by
      simp [hαStar_lt, hj]
    rw [hcl_eq, clauseWitnessed, List.any_eq_true] at hcw
    obtain ⟨T, hT, hTw⟩ := hcw
    rw [evalClause_eq_true]
    refine ⟨T, hT, ?_⟩
    rw [evalTerm_eq_true]
    intro l hl
    exact evalLit_of_litWitnessed hs_mono (hA_lt_k aIdx haIdx) (hchosen_eq_s aIdx haIdx)
      (List.all_eq_true.mp hTw l hl)

private lemma orPi2ToSetCover_mpr_pos {c n k : ℕ} (hc : 1 ≤ c) (hk1 : 1 ≤ k) {F : OrPi2}
    (hwidth : ∀ p ∈ F, ∀ cl ∈ p, ∀ t ∈ cl, t.length ≤ c)
    (hsat : ∃ x : BitString n, BitString.weight x = k ∧
      evalOrPi2 (fun i => if h : i < n then x ⟨i, h⟩ else false) F = true) :
    ((⟨scGround c n k F, scSets c n k F⟩ : SetSystem),
      1 + ((List.range k).listsUpTo (2 * c)).length) ∈ SetCover := by
  classical
  set idxLists := (List.range k).listsUpTo (2 * c)
  set allVals := (List.range n).listsUpTo (2 * c)
  have hsing_mem : ∀ a < k, [a] ∈ idxLists := fun a ha =>
    List.mem_listsUpTo.mpr ⟨by simp; omega, by simpa using ha⟩
  rcases hsat with ⟨x, hx_wt, hxF⟩
  -- Extract the strictly increasing enumeration `s 0 < ... < s (k - 1) < n` of the ones of `x`.
  let T1 : Finset ℕ := (Finset.univ.filter fun i : Fin n => x i = true).image Fin.val
  have hT1_card : T1.card = k := by
    rw [Finset.card_image_of_injective _ Fin.val_injective]; exact hx_wt
  let eT1 := T1.orderEmbOfFin hT1_card
  let s : ℕ → ℕ := fun a => if h : a < k then eT1 ⟨a, h⟩ else 0
  have hs_mono : StrictMonoOn s (Set.Iio k) := by
    intro a ha b hb hab
    simp only [Set.mem_Iio] at ha hb
    simp only [s, ha, hb, ↓reduceDIte]
    exact eT1.strictMono (Fin.mk_lt_mk.mpr hab)
  have hs_lt_n : ∀ a < k, s a < n := by
    intro a ha
    simp only [s, ha, ↓reduceDIte]
    have hmem : (eT1 ⟨a, ha⟩ : ℕ) ∈ T1 := Finset.orderEmbOfFin_mem T1 hT1_card _
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    exact hi ▸ i.isLt
  have hx_eq_s : (fun i => if h : i < n then x ⟨i, h⟩ else false) =
      (fun i => decide (∃ a < k, s a = i)) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    by_cases hi : i < n
    · simp only [hi, ↓reduceDIte, decide_eq_true_eq]
      constructor
      · intro hxi
        have hmem : i ∈ T1 := Finset.mem_image.mpr
          ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩, rfl⟩
        have hrange : i ∈ Set.range (T1.orderEmbOfFin hT1_card) := by
          rw [Finset.range_orderEmbOfFin]; exact hmem
        obtain ⟨⟨a, ha⟩, hsa⟩ := hrange
        exact ⟨a, ha, by simp only [s, ha, ↓reduceDIte]; exact hsa⟩
      · rintro ⟨a, ha, hsa⟩
        have hmem : s a ∈ T1 := by
          simp only [s, ha, ↓reduceDIte]
          exact Finset.orderEmbOfFin_mem T1 hT1_card _
        rw [hsa] at hmem
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
        have hj' : j = ⟨i, hi⟩ := Fin.ext hji
        exact hj' ▸ (Finset.mem_filter.mp hj).2
    · simp only [hi, ↓reduceDIte, Bool.false_eq_true, decide_eq_true_eq, false_iff,
        not_exists, not_and]
      intro a ha hsa; have := hs_lt_n a ha; omega
  rw [hx_eq_s, evalOrPi2_eq_true] at hxF
  obtain ⟨pStar, hpStar_mem, hpStar_ev⟩ := hxF
  obtain ⟨αStar, hαStar_lt, rfl⟩ := List.getElem_of_mem hpStar_mem
  -- Locate the index in `scSets` of `selectorSet F αStar` and each true bracket `bracketSet
  -- ... aIdx (A.map s)`.
  have hsel_in : selectorSet F αStar ∈ scSets c n k F := by
    simp only [scSets, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl ⟨αStar, hαStar_lt, rfl⟩
  have hbr_in : ∀ aIdx < idxLists.length,
      bracketSet c n k F aIdx ((idxLists.getD aIdx []).map s) ∈ scSets c n k F := by
    intro aIdx haIdx
    have hA_mem : idxLists.getD aIdx [] ∈ idxLists := by
      rw [List.getD_eq_getElem _ _ haIdx]; exact List.getElem_mem haIdx
    have hA_len : (idxLists.getD aIdx []).length ≤ 2 * c := (List.mem_listsUpTo.mp hA_mem).1
    have hvals_mem : (idxLists.getD aIdx []).map s ∈ allVals := by
      refine List.mem_listsUpTo.mpr ⟨by simpa using hA_len, fun v hv => ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      have ha_lt := List.mem_range.mp ((List.mem_listsUpTo.mp hA_mem).2 a ha)
      exact List.mem_range.mpr (hs_lt_n a ha_lt)
    simp only [scSets, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_filter, beq_iff_eq]
    exact Or.inr ⟨aIdx, haIdx, (idxLists.getD aIdx []).map s,
      ⟨hvals_mem, by simp [idxLists]⟩, rfl⟩
  -- Build the cover finset `C` of size `≤ 1 + idxLists.length`.
  obtain ⟨iSel, hiSel_lt, hiSel_eq⟩ := List.getElem_of_mem hsel_in
  choose fBrIdx hfBr_lt hfBr_eq' using
    fun j : Fin idxLists.length => List.getElem_of_mem (hbr_in j.1 j.2)
  let fBr : Fin idxLists.length → Fin (scSets c n k F).length :=
    fun j => ⟨fBrIdx j, hfBr_lt j⟩
  have hfBr_eq : ∀ j : Fin idxLists.length,
      (scSets c n k F)[fBr j] = bracketSet c n k F j.1 ((idxLists.getD j.1 []).map s) :=
    fun j => hfBr_eq' j
  let C : Finset (Fin (scSets c n k F).length) :=
    insert ⟨iSel, hiSel_lt⟩ (Finset.univ.image fBr)
  have hCcard : C.card ≤ 1 + idxLists.length := by
    calc C.card ≤ 1 + (Finset.univ.image fBr).card :=
      Finset.card_insert_le _ _ |>.trans (by omega)
      _ ≤ 1 + (Finset.univ : Finset (Fin idxLists.length)).card := by
          have := Finset.card_image_le (f := fBr) (s := Finset.univ); omega
      _ = 1 + idxLists.length := by simp
  refine ⟨C, fun u hu => ?_, hCcard⟩
  simp only [scGround, List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap,
    List.mem_range] at hu
  rcases hu with (((rfl | ⟨aIdx, haIdx, rfl⟩) | ⟨aIdx, haIdx, p, hp, t, ht, hu⟩) |
      ⟨a, ha, t, ht, rfl⟩) | ⟨α, hα, i, hi, rfl⟩
  · exact ⟨⟨iSel, hiSel_lt⟩, Finset.mem_insert_self _ _,
    hiSel_eq ▸ eSel_mem_selectorSet F αStar⟩
  · refine ⟨fBr ⟨aIdx, haIdx⟩,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem fBr (Finset.mem_univ _)), ?_⟩
    dsimp only
    rw [hfBr_eq, eColor_mem_bracketSet_iff]
  · have hA_mem : idxLists.getD aIdx [] ∈ idxLists := by
      rw [List.getD_eq_getElem _ _ haIdx]; exact List.getElem_mem haIdx
    set a := (idxLists.getD aIdx []).getD p 0
    have hak : a < k := by
      dsimp only [a]
      rw [List.getD_eq_getElem _ _ hp]
      exact List.mem_range.mp ((List.mem_listsUpTo.mp hA_mem).2 _ (List.getElem_mem hp))
    have hvalp : ((idxLists.getD aIdx []).map s).getD p 0 = s a := by
      have hp' : p < ((idxLists.getD aIdx []).map s).length := by rw [List.length_map]; exact hp
      rw [List.getD_eq_getElem _ _ hp', List.getElem_map]
      dsimp only [a]
      rw [List.getD_eq_getElem _ _ hp]
    obtain ⟨aSing, haSing, hSingEq⟩ := List.getElem_of_mem (hsing_mem a hak)
    have hSingD : ((List.range k).listsUpTo (2 * c)).getD aSing [] = [a] := by
      change idxLists.getD aSing [] = [a]
      rw [List.getD_eq_getElem _ _ haSing, hSingEq]
    have hSingMap : (idxLists.getD aSing []).map s = [s a] := by
      have : idxLists.getD aSing [] = [a] := hSingD
      rw [this]; rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · by_cases hle : t ≤ s a
      · refine ⟨fBr ⟨aIdx, haIdx⟩,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem fBr (Finset.mem_univ _)), ?_⟩
        dsimp only; rw [hfBr_eq]
        simp only [bracketSet, List.mem_append, List.mem_flatMap, List.mem_range]
        exact Or.inl (Or.inl (Or.inr ⟨p, hp, t, ht,
          Or.inl (by simp only [hvalp, hle, ↓reduceIte, List.mem_singleton])⟩))
      · refine ⟨fBr ⟨aSing, haSing⟩,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem fBr (Finset.mem_univ _)), ?_⟩
        dsimp only; rw [hfBr_eq]
        simp only [bracketSet, hSingD, hSingMap, List.length_singleton, beq_self_eq_true,
          ↓reduceIte, List.getD_cons_zero, List.mem_append, List.mem_flatMap, List.mem_range]
        refine Or.inl (Or.inr (Or.inl ⟨aIdx, haIdx, p, hp, ?_⟩))
        have hlt : s a < t := Nat.lt_of_not_ge hle
        simp only [a, idxLists, beq_self_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_range]
        exact ⟨t, ht, List.mem_append_left _
          (by simp only [show s (((List.range k).listsUpTo (2 * c) |>.getD aIdx []).getD p 0) =
            s a from rfl, hlt, ↓reduceIte, List.mem_singleton])⟩
    · by_cases hle : s a ≤ t
      · refine ⟨fBr ⟨aIdx, haIdx⟩,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem fBr (Finset.mem_univ _)), ?_⟩
        dsimp only; rw [hfBr_eq]
        simp only [bracketSet, List.mem_append, List.mem_flatMap, List.mem_range]
        exact Or.inl (Or.inl (Or.inr ⟨p, hp, t, ht,
          Or.inr (by simp only [hvalp, hle, ↓reduceIte, List.mem_singleton])⟩))
      · refine ⟨fBr ⟨aSing, haSing⟩,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem fBr (Finset.mem_univ _)), ?_⟩
        dsimp only; rw [hfBr_eq]
        simp only [bracketSet, hSingD, hSingMap, List.length_singleton, beq_self_eq_true,
          ↓reduceIte, List.getD_cons_zero, List.mem_append, List.mem_flatMap, List.mem_range]
        refine Or.inl (Or.inr (Or.inl ⟨aIdx, haIdx, p, hp, ?_⟩))
        have hlt : t < s a := Nat.lt_of_not_ge hle
        simp only [a, idxLists, beq_self_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_range]
        exact ⟨t, ht, List.mem_append_right _
          (by simp only [show s (((List.range k).listsUpTo (2 * c) |>.getD aIdx []).getD p 0) =
            s a from rfl, hlt, ↓reduceIte, List.mem_singleton])⟩
  · -- `eLt a t` with `a < k - 1`, `t < n`
    have hak : a < k := by omega
    have ha1k : a + 1 < k := by omega
    have hlt_s : s a < s (a + 1) :=
      hs_mono (Set.mem_Iio.mpr hak) (Set.mem_Iio.mpr ha1k) (by omega)
    by_cases hts : s a < t
    · obtain ⟨aSing, haSing, hSingEq⟩ := List.getElem_of_mem (hsing_mem a hak)
      have hSingD : ((List.range k).listsUpTo (2 * c)).getD aSing [] = [a] := by
        change idxLists.getD aSing [] = [a]
        rw [List.getD_eq_getElem _ _ haSing, hSingEq]
      have hSingMap : (idxLists.getD aSing []).map s = [s a] := by
        have : idxLists.getD aSing [] = [a] := hSingD
        rw [this]; rfl
      refine ⟨fBr ⟨aSing, haSing⟩,
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem fBr (Finset.mem_univ _)), ?_⟩
      dsimp only; rw [hfBr_eq]
      simp only [bracketSet, hSingD, hSingMap, List.length_singleton, beq_self_eq_true, ↓reduceIte,
        List.getD_cons_zero, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl (Or.inr (Or.inr ⟨t, ht, Or.inl (by simp [ha1k, hts])⟩))
    · obtain ⟨aSing, haSing, hSingEq⟩ := List.getElem_of_mem (hsing_mem (a + 1) ha1k)
      have hSingD : ((List.range k).listsUpTo (2 * c)).getD aSing [] = [a + 1] := by
        change idxLists.getD aSing [] = [a + 1]
        rw [List.getD_eq_getElem _ _ haSing, hSingEq]
      have hSingMap : (idxLists.getD aSing []).map s = [s (a + 1)] := by
        have : idxLists.getD aSing [] = [a + 1] := hSingD
        rw [this]; rfl
      refine ⟨fBr ⟨aSing, haSing⟩,
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem fBr (Finset.mem_univ _)), ?_⟩
      dsimp only; rw [hfBr_eq]
      simp only [bracketSet, hSingD, hSingMap, List.length_singleton, beq_self_eq_true, ↓reduceIte,
        List.getD_cons_zero, List.mem_append, List.mem_flatMap, List.mem_range]
      have hts1 : t < s (a + 1) := by omega
      exact Or.inl (Or.inr (Or.inr ⟨t, ht, Or.inr (by simp [hts1])⟩))
  · -- `eClause α i`
    by_cases hαeq : α = αStar
    · subst hαeq
      have hi_lt : i < F[α].length := by simpa [List.getD_eq_getElem, hα] using hi
      have hcl_ev := (evalPi2_eq_true _ _).mp hpStar_ev F[α][i] (List.getElem_mem hi_lt)
      rw [evalClause_eq_true] at hcl_ev
      obtain ⟨T, hT, hTev⟩ := hcl_ev
      have hTlen : T.length ≤ c :=
        hwidth F[α] (List.getElem_mem hα) F[α][i] (List.getElem_mem hi_lt) T hT
      obtain ⟨A, hAlen, hAk, hAw⟩ := exists_bracket_termWitnessed hk1 hTlen hTev
      have hA_in : A ∈ idxLists := List.mem_listsUpTo.mpr
        ⟨hAlen, fun a ha => List.mem_range.mpr (hAk a ha)⟩
      obtain ⟨aIdx, haIdx, hAeq⟩ := List.getElem_of_mem hA_in
      have hAd : idxLists.getD aIdx [] = A := by rw [List.getD_eq_getElem _ _ haIdx, hAeq]
      refine ⟨fBr ⟨aIdx, haIdx⟩,
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem fBr (Finset.mem_univ _)), ?_⟩
      dsimp only; rw [hfBr_eq, eClause_mem_bracketSet_iff]
      refine ⟨hα, hi, ?_⟩
      rw [hAd, show (F.getD α []).getD i [] = F[α][i] by simp [hα, hi_lt],
        clauseWitnessed, List.any_eq_true]
      exact ⟨T, hT, hAw⟩
    · refine ⟨⟨iSel, hiSel_lt⟩, Finset.mem_insert_self _ _, ?_⟩
      simp only [Fin.getElem_fin]
      rw [hiSel_eq, eClause_mem_selectorSet_iff]
      exact ⟨hα, hαeq, hi⟩

/-- Correctness of `orPi2ToSetCover` for any `OrPi2` formula `F` of term width `≤ c`
(`1 ≤ c`): membership in `SetCover` holds iff `F` has a weight-`k` satisfying assignment. -/
theorem orPi2ToSetCover_mem_iff {c n k : ℕ} (hc : 1 ≤ c) {F : OrPi2}
    (hwidth : ∀ p ∈ F, ∀ cl ∈ p, ∀ t ∈ cl, t.length ≤ c) :
    orPi2ToSetCover c n k F ∈ SetCover ↔
      ∃ x : BitString n, BitString.weight x = k ∧
        evalOrPi2 (fun i => if h : i < n then x ⟨i, h⟩ else false) F = true := by
  classical
  unfold orPi2ToSetCover
  by_cases hnk : n < k
  · simp only [hnk, ↓reduceIte]
    constructor
    · rintro ⟨C, hC, _⟩
      obtain ⟨i, -, hi⟩ := hC 0 (by simp)
      exact Fin.elim0 i
    · rintro ⟨x, hx, _⟩
      have := BitString.weight_le_length x
      omega
  · simp only [hnk, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hev : evalOrPi2 (fun _ => false) F = true
      · simp only [hev, ↓reduceIte]
        constructor
        · intro _
          refine ⟨fun _ => false, by simp [BitString.weight], ?_⟩
          have hf : (fun i => if h : i < n then (fun _ : Fin n => false) ⟨i, h⟩ else false) =
              fun _ => false := by funext i; split_ifs <;> rfl
          rw [hf]; exact hev
        · intro _
          exact ⟨∅, fun u hu => by simp at hu, le_rfl⟩
      · rw [Bool.eq_false_iff.mpr hev]
        simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨C, hC, _⟩
          obtain ⟨i, -, hi⟩ := hC 0 (by simp)
          exact Fin.elim0 i
        · rintro ⟨x, hx, hxF⟩
          have hxf : ∀ i : Fin n, x i = false := by
            intro i
            by_contra hne
            have ht : x i = true := by cases h : x i <;> simp_all
            have hpos : 0 < BitString.weight x :=
              Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩⟩
            omega
          have hf : (fun i => if h : i < n then x ⟨i, h⟩ else false) = fun _ => false := by
            funext i; split_ifs with h <;> [exact hxf ⟨i, h⟩; rfl]
          rw [hf] at hxF
          exact (hev hxF).elim
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      simp only [beq_eq_false_iff_ne.mpr hk0, Bool.false_eq_true, ↓reduceIte]
      exact ⟨orPi2ToSetCover_mp_pos hc hk1, orPi2ToSetCover_mpr_pos hc hk1 hwidth⟩

/-- Budget bound on `wcs2ToSetCover`: the target set-cover size is bounded purely as a function
of `d` and `x.weight`. -/
theorem wcs2ToSetCover_snd_le (d : ℕ) (x : WCSInstance 2 d) :
    (wcs2ToSetCover d x).2 ≤ 1 + ((List.range x.weight).listsUpTo (2 * 2 ^ d)).length := by
  simp only [wcs2ToSetCover, orPi2ToSetCover]
  split_ifs <;> simp

/-- `wcs2ToSetCover` evaluates via `orPi2ToSetCover` on the normalized `OrPi2` formula. -/
theorem wcs2ToSetCover_eq_orPi2 (d : ℕ) (x : WCSInstance 2 d) :
    wcs2ToSetCover d x =
      orPi2ToSetCover (2 ^ d) x.circuit.toCircuit.1 x.weight
        (toOrPi2 d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
          (x.circuit.toCircuit.2.code.2.getD 0 0) true) := rfl

/-- Branch-level characterization of `wcs2ToSetCover` using `min n k` in the main branch so
polynomial-time computability keeps the weight unary-bounded by `n`. -/
theorem wcs2ToSetCover_eq_branches (d : ℕ) (x : WCSInstance 2 d) :
    (if decide (x.circuit.toCircuit.1 < x.weight) = true then ((⟨[0], []⟩ : SetSystem), 0)
      else if (x.weight == 0) = true then
        if evalOrPi2 (fun _ => false)
            (toOrPi2 d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
              (x.circuit.toCircuit.2.code.2.getD 0 0) true) = true then
          ((⟨[], []⟩ : SetSystem), 0)
        else ((⟨[0], []⟩ : SetSystem), 0)
      else
        (⟨scGround (2 ^ d) x.circuit.toCircuit.1 (min x.circuit.toCircuit.1 x.weight)
            (toOrPi2 d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
              (x.circuit.toCircuit.2.code.2.getD 0 0) true),
          scSets (2 ^ d) x.circuit.toCircuit.1 (min x.circuit.toCircuit.1 x.weight)
            (toOrPi2 d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
              (x.circuit.toCircuit.2.code.2.getD 0 0) true)⟩,
          1 + ((List.range (min x.circuit.toCircuit.1 x.weight)).listsUpTo (2 * 2 ^ d)).length)) =
      wcs2ToSetCover d x := by
  simp only [wcs2ToSetCover, orPi2ToSetCover, decide_eq_true_eq]
  by_cases h1 : x.circuit.toCircuit.1 < x.weight
  · simp [h1]
  · have hmin : min x.circuit.toCircuit.1 x.weight = x.weight :=
      Nat.min_eq_right (Nat.le_of_not_lt h1)
    simp [h1, hmin]

end OrPi2ToSetCover

end Papers.arxiv_2012_10036
