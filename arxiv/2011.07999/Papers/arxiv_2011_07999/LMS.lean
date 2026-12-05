module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Díaz-Domínguez, Gonzalo Navarro, "A
   grammar compressor for collections of reads with applications to the construction of the
   BWT", arXiv:2011.07999, https://arxiv.org/abs/2011.07999. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Lex
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.Order.WithBot
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Find

/-!
# Induced Suffix Sorting (ISS), LMS Substrings, and Prefix-Free Descriptions

This module formalizes Definitions 1–3 ("Induced suffix sorting", `main.tex:106-118`) and
Lemma 2 (`\label{lem:rank}`, `main.tex:138-144`) of Diego Díaz-Domínguez and Gonzalo Navarro,
*A grammar compressor for collections of reads with applications to the construction of the BWT*
(`arXiv:2011.07999`).

## Main definitions

* `isSTypeList`, `isSType`, `isLType`: S-type and L-type classification of positions in a string
  (Definition 1, `main.tex:106-108`, following Nong–Zhang–Chan 2009).
* `isLMS`: LMS-type positions (`isSType T i ∧ isLType T (i - 1)`, Definition 2, `main.tex:110-112`).
* `slice`, `IsLMSSubstringRange`, `IsLMSSubstring`: LMS substrings (Definition 3,
  `main.tex:114-116`).
* `typeDescription`, `HasUniqueTrailingLS`: binary L/S descriptions (`L ↦ true`, `S/LMS ↦ false`)
  whose `LS` (`true, false`) pattern occurs only as the length-2 suffix (`main.tex:143`).
* `lmsKey`, `lmsLt`: the Nong–Zhang–Chan lexicographical ordering on LMS-substring suffixes
  (where a proper prefix receives a strictly greater rank than the longer string extending it,
  `main.tex:118`).

## Main results

* `drop_lt_drop_of_isLType_of_isSType`: every L-type suffix starting with character `c ≠ T[n - 1]`
  is strictly smaller than every S-type suffix starting with `c`.
* `isPrefixFree_lmsSuffixDescriptions`: the set of binary descriptions of all suffixes of length
  `> 1` of LMS substrings is prefix-free (`InformationTheory.IsPrefixFree`, `main.tex:143`).
* `phrase_lmsLt_iff_drop_lt` and `lemma_rank`: Lemma 2 (`\label{lem:rank}`, `main.tex:138-140`),
  proving that distinct suffixes of length `> 1` of LMS substrings determine the exact
  lexicographical order of the full suffixes they prefix.
* `source_literal_sType_typo_witness`: witnesses the typographical slip `$T[i] < T[i]$` in
  `main.tex:107` versus the standard Nong–Zhang–Chan definition.
-/

public section

namespace Papers.arxiv_2011_07999

section SliceAPI

variable {α : Type*}

/-- Closed substring `T[i..j]` (0-based, inclusive). -/
def slice (T : List α) (i j : ℕ) : List α :=
  (T.drop i).take (j + 1 - i)

/-- Length of `slice T i j` when `i ≤ j < T.length`. -/
theorem length_slice {T : List α} {i j : ℕ} (hij : i ≤ j) (hj : j < T.length) :
    (slice T i j).length = j + 1 - i := by
  simp only [slice, List.length_take, List.length_drop]
  omega

/-- Element access in `slice T i j`. -/
theorem getElem_slice {T : List α} {i j k : ℕ} (hk : k < (slice T i j).length) :
    (slice T i j)[k] = T[i + k]'(by
      simp only [slice, List.length_take, List.length_drop] at hk; omega) := by
  simp only [slice, List.getElem_take, List.getElem_drop]

/-- `slice T p j` is a prefix of `T.drop p`. -/
theorem slice_prefix_drop (T : List α) (p j : ℕ) : slice T p j <+: T.drop p :=
  List.take_prefix _ _

/-- Every element of `slice T i j` belongs to `T`. -/
theorem mem_of_mem_slice {T : List α} {i j : ℕ} {x : α} (hx : x ∈ slice T i j) : x ∈ T :=
  List.mem_of_mem_drop (List.mem_of_mem_take hx)

/-- `slice T i (T.length - 1)` equals the full suffix `T.drop i`. -/
theorem slice_eq_drop_of_last {T : List α} {i : ℕ} (hT : 0 < T.length) (hi : i ≤ T.length - 1) :
    slice T i (T.length - 1) = T.drop i := by
  refine List.take_of_length_le ?_
  simp only [List.length_drop]
  omega

/-- Concatenating `slice T i j` with `T.drop (j + 1)` recovers `T.drop i`. -/
theorem slice_append_drop {T : List α} {i j : ℕ} (hij : i ≤ j) :
    slice T i j ++ T.drop (j + 1) = T.drop i := by
  have h := List.take_append_drop (j + 1 - i) (T.drop i)
  rw [List.drop_drop] at h
  have hadd : i + (j + 1 - i) = j + 1 := by omega
  rw [hadd] at h
  exact h

/-- Padding key `u.map WithTop.some ++ [⊤]` implementing the Nong–Zhang–Chan (2009) LMS-substring
ordering (`main.tex:118`): strings are compared lexicographically, except that when one string is a
proper prefix of another, the shorter string receives the strictly greater rank. -/
def lmsKey (u : List α) : List (WithTop α) :=
  u.map WithTop.some ++ [⊤]

/-- Length of `lmsKey u` is `u.length + 1`. -/
@[simp] theorem length_lmsKey (u : List α) : (lmsKey u).length = u.length + 1 := by
  simp [lmsKey]

/-- `lmsKey` is injective. -/
theorem lmsKey_injective : Function.Injective (lmsKey (α := α)) := by
  intro u v h
  have h1 := List.append_inj_left' h rfl
  exact List.map_injective_iff.mpr WithTop.coe_injective h1

/-- Dichotomy for distinct lists `u ≠ v`: either one is a proper prefix of the other, or they
first differ at some index `k < min u.length v.length`. -/
theorem ne_list_trichotomy {u v : List α} (hne : u ≠ v) :
    (u <+: v ∧ u.length < v.length) ∨
      (v <+: u ∧ v.length < u.length) ∨
      ∃ (k : ℕ) (hu : k < u.length) (hv : k < v.length),
        (∀ (t : ℕ) (_ht : t < k), u[t]'(by omega) = v[t]'(by omega)) ∧
        u[k]'hu ≠ v[k]'hv := by
  classical
  by_cases hex : ∃ k, ∃ (hu : k < u.length) (hv : k < v.length), u[k]'hu ≠ v[k]'hv
  · right; right
    let k := Nat.find hex
    obtain ⟨hu, hv, hk⟩ := Nat.find_spec hex
    refine ⟨k, hu, hv, fun t ht => ?_, hk⟩
    by_contra hneq
    exact Nat.find_min hex ht ⟨by omega, by omega, hneq⟩
  · push Not at hex
    rcases lt_trichotomy u.length v.length with hlt | heq | hgt
    · left
      refine ⟨List.prefix_iff_getElem?.mpr fun i hi => ?_, hlt⟩
      rw [List.getElem?_eq_getElem (by omega), hex i hi (by omega)]
    · exfalso
      exact hne (List.ext_getElem heq fun i hi1 hi2 => hex i hi1 hi2)
    · right; left
      refine ⟨List.prefix_iff_getElem?.mpr fun i hi => ?_, hgt⟩
      rw [List.getElem?_eq_getElem (by omega), (hex i (by omega) hi).symm]

end SliceAPI

section LAndSTypes

variable {α : Type*} [LinearOrder α]

/-- Computes the list of S-type booleans (`true` = S-type, `false` = L-type) for every position of
`T` according to Nong–Zhang–Chan (2009) (Definition 1, `main.tex:106-108`): the last symbol is
S-type by default, and for `i + 1 < T.length`, `T[i]` is S-type iff `T[i] < T[i + 1]` or
`T[i] = T[i + 1]` and `T[i + 1]` is S-type. -/
def isSTypeList : List α → List Bool
  | [] => []
  | [_] => [true]
  | a :: b :: rest =>
    let tail := isSTypeList (b :: rest)
    (if a < b then true else if b < a then false else tail.head!) :: tail

/-- `isSTypeList T` has the same length as `T`. -/
@[simp] theorem length_isSTypeList (T : List α) : (isSTypeList T).length = T.length := by
  induction T with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp only [isSTypeList, List.length_cons]
      exact congrArg Nat.succ ih

/-- Position `i` of `T` is S-type (Definition 1, `main.tex:106-108`). -/
def isSType (T : List α) (i : ℕ) : Prop :=
  (isSTypeList T)[i]? = some true

/-- Position `i` of `T` is L-type (Definition 1, `main.tex:106-108`). -/
def isLType (T : List α) (i : ℕ) : Prop :=
  (isSTypeList T)[i]? = some false

instance instDecidableIsSType (T : List α) (i : ℕ) : Decidable (isSType T i) :=
  inferInstanceAs (Decidable ((isSTypeList T)[i]? = some true))

instance instDecidableIsLType (T : List α) (i : ℕ) : Decidable (isLType T i) :=
  inferInstanceAs (Decidable ((isSTypeList T)[i]? = some false))

/-- `isSType T i` implies `i < T.length`. -/
theorem lt_length_of_isSType {T : List α} {i : ℕ} (h : isSType T i) : i < T.length := by
  have := (List.getElem?_eq_some_iff.mp h).1
  rwa [length_isSTypeList] at this

/-- `isLType T i` implies `i < T.length`. -/
theorem lt_length_of_isLType {T : List α} {i : ℕ} (h : isLType T i) : i < T.length := by
  have := (List.getElem?_eq_some_iff.mp h).1
  rwa [length_isSTypeList] at this

/-- Every in-bounds position of `T` is L-type iff it is not S-type. -/
theorem isLType_iff_not_isSType {T : List α} {i : ℕ} (hi : i < T.length) :
    isLType T i ↔ ¬isSType T i := by
  have hlen : i < (isSTypeList T).length := by rwa [length_isSTypeList]
  simp only [isLType, isSType, List.getElem?_eq_getElem hlen, Option.some.injEq]
  cases (isSTypeList T)[i] <;> simp

/-- Every in-bounds position of `T` is S-type iff it is not L-type. -/
theorem isSType_iff_not_isLType {T : List α} {i : ℕ} (hi : i < T.length) :
    isSType T i ↔ ¬isLType T i := by
  rw [isLType_iff_not_isSType hi, not_not]

/-- Helper: head of `isSTypeList (b :: rest)` equals `(isSTypeList (b :: rest))[0]`. -/
private theorem head!_isSTypeList_cons (b : α) (rest : List α) :
    (isSTypeList (b :: rest)).head! =
      (isSTypeList (b :: rest))[0]'(by simp) := by
  cases rest with
  | nil => rfl
  | cons c rest' => rfl

/-- The last position of any nonempty string is S-type (Definition 1, `main.tex:107`). -/
theorem isSType_last {T : List α} (hT : 0 < T.length) : isSType T (T.length - 1) := by
  induction T with
  | nil => simp at hT
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      have hlen : (a :: b :: rest').length - 1 = (b :: rest').length - 1 + 1 := by simp
      rw [isSType, hlen, isSTypeList, List.getElem?_cons_succ]
      exact ih (by simp)

/-- The last position of a string is never L-type. -/
theorem not_isLType_last {T : List α} (hT : 0 < T.length) : ¬isLType T (T.length - 1) :=
  (isSType_iff_not_isLType (by omega)).mp (isSType_last hT)

/-- `isSTypeList` agrees at index `i + 1` with `isSTypeList` of the tail. -/
private theorem getElem?_isSTypeList_cons_succ (a : α) (rest : List α) (i : ℕ) :
    (isSTypeList (a :: rest))[i + 1]? = (isSTypeList rest)[i]? := by
  cases rest with
  | nil => simp [isSTypeList]
  | cons b rest' => rfl

/-- Recursive characterization of S-type positions (`main.tex:107`, Nong–Zhang–Chan 2009):
for `i + 1 < T.length`, `T[i]` is S-type iff `T[i] < T[i + 1]` or `T[i] = T[i + 1]` and
`T[i + 1]` is S-type. -/
theorem isSType_iff_of_lt {T : List α} {i : ℕ} (hi : i + 1 < T.length) :
    isSType T i ↔ T[i] < T[i + 1] ∨ (T[i] = T[i + 1] ∧ isSType T (i + 1)) := by
  induction T generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases rest with
    | nil => simp at hi
    | cons b rest' =>
      cases i with
      | zero =>
        simp only [isSType, isSTypeList, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.getElem_cons_zero, List.getElem_cons_succ, Option.some.injEq]
        rw [head!_isSTypeList_cons]
        have h0 : (isSTypeList (b :: rest'))[0]? = some ((isSTypeList (b :: rest'))[0]'(by simp)) :=
          List.getElem?_eq_getElem (by simp)
        rw [h0, Option.some.injEq]
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · simp [hlt]
        · simp
        · simp [not_lt_of_gt hgt, hgt, ne_of_gt hgt]
      | succ j =>
        have hj : j + 1 < (b :: rest').length := by simpa using hi
        have hrec := ih hj
        simpa only [isSType, getElem?_isSTypeList_cons_succ, List.getElem_cons_succ] using hrec

/-- Recursive characterization of L-type positions (`main.tex:107`, Nong–Zhang–Chan 2009):
for `i + 1 < T.length`, `T[i]` is L-type iff `T[i + 1] < T[i]` or `T[i] = T[i + 1]` and
`T[i + 1]` is L-type. -/
theorem isLType_iff_of_lt {T : List α} {i : ℕ} (hi : i + 1 < T.length) :
    isLType T i ↔ T[i + 1] < T[i] ∨ (T[i] = T[i + 1] ∧ isLType T (i + 1)) := by
  rw [isLType_iff_not_isSType (by omega), isSType_iff_of_lt hi,
    isLType_iff_not_isSType (by omega)]
  rcases lt_trichotomy T[i] T[i + 1] with hlt | heq | hgt
  · simp [hlt, not_lt_of_gt hlt, ne_of_lt hlt]
  · simp [heq]
  · simp [hgt, not_lt_of_gt hgt, ne_of_gt hgt]

/-- An L-type position has `i + 1 < T.length`. -/
theorem succ_lt_length_of_isLType {T : List α} {i : ℕ} (h : isLType T i) :
    i + 1 < T.length := by
  have hi : i < T.length := lt_length_of_isLType h
  by_contra hge
  have heq : i = T.length - 1 := by omega
  subst heq
  exact not_isLType_last (by omega) h

/-- Witness for the typographical slip in `main.tex:107`, where `$T[i] < T[i]$` was printed in place
of `$T[i] < T[i + 1]$`: on `T = [1, 2, 0]` (`$ = 0 < a = 1 < b = 2`), position `0` is S-type in
Nong–Zhang–Chan (2009), whereas the literal condition `T[i] < T[i] ∨ (T[i] = T[i + 1] ∧ ...)` is
false at `i = 0`. -/
theorem source_literal_sType_typo_witness :
    let T : List ℕ := [1, 2, 0]
    isSType T 0 ∧ ¬(T[0] < T[0] ∨ (T[0] = T[1] ∧ isSType T 1)) := by
  refine ⟨?_, ?_⟩
  · decide
  · simp

/-- From any L-type position `i`, the maximal run of characters equal to `T[i]` exits to a strictly
smaller character. -/
theorem exists_lt_of_isLType {T : List α} {i : ℕ} (hL : isLType T i) :
    ∃ (k : ℕ) (_hk : 1 ≤ k) (hlt : i + k < T.length),
      (∀ (t : ℕ) (_ht : t < k), T[i + t]'(by omega) = T[i]'(lt_length_of_isLType hL)) ∧
      T[i + k]'hlt < T[i]'(lt_length_of_isLType hL) := by
  suffices ∀ (d i : ℕ), T.length - 1 - i = d → (hLi : isLType T i) →
      ∃ (k : ℕ) (_hk : 1 ≤ k) (hlt : i + k < T.length),
        (∀ (t : ℕ) (_ht : t < k), T[i + t]'(by omega) = T[i]'(lt_length_of_isLType hLi)) ∧
        T[i + k]'hlt < T[i]'(lt_length_of_isLType hLi) from
    this (T.length - 1 - i) i rfl hL
  intro d
  induction d with
  | zero =>
    intro i hd hLi
    have : i + 1 < T.length := succ_lt_length_of_isLType hLi
    omega
  | succ d ih =>
    intro i hd hLi
    have hi1 : i + 1 < T.length := succ_lt_length_of_isLType hLi
    rcases (isLType_iff_of_lt hi1).mp hLi with hgt | ⟨heq, hL1⟩
    · refine ⟨1, le_rfl, hi1, fun t ht => ?_, hgt⟩
      have : t = 0 := by omega
      subst this; rfl
    · obtain ⟨k, _hk, hlt, hrun, hexit⟩ := ih (i + 1) (by omega) hL1
      refine ⟨k + 1, by omega, by omega, fun t ht => ?_, ?_⟩
      · cases t with
        | zero => rfl
        | succ t' =>
          have h1 := hrun t' (by omega)
          simpa only [Nat.add_assoc, Nat.add_comm 1 t', heq] using h1
      · simpa only [Nat.add_assoc, Nat.add_comm 1 k, heq] using hexit

/-- From any S-type position `i` whose character differs from the final character `T[T.length - 1]`,
the maximal run of characters equal to `T[i]` exits to a strictly greater character. -/
theorem exists_gt_of_isSType_of_ne_last {T : List α} {i : ℕ} (hS : isSType T i)
    (hne : T[i]'(lt_length_of_isSType hS) ≠
      T[T.length - 1]'(by have := lt_length_of_isSType hS; omega)) :
    ∃ (k : ℕ) (_hk : 1 ≤ k) (hlt : i + k < T.length),
      (∀ (t : ℕ) (_ht : t < k), T[i + t]'(by omega) = T[i]'(lt_length_of_isSType hS)) ∧
      T[i]'(lt_length_of_isSType hS) < T[i + k]'hlt := by
  suffices ∀ (d i : ℕ), T.length - 1 - i = d → (hSi : isSType T i) →
      T[i]'(lt_length_of_isSType hSi) ≠
        T[T.length - 1]'(by have := lt_length_of_isSType hSi; omega) →
      ∃ (k : ℕ) (_hk : 1 ≤ k) (hlt : i + k < T.length),
        (∀ (t : ℕ) (_ht : t < k), T[i + t]'(by omega) = T[i]'(lt_length_of_isSType hSi)) ∧
        T[i]'(lt_length_of_isSType hSi) < T[i + k]'hlt from
    this (T.length - 1 - i) i rfl hS hne
  intro d
  induction d with
  | zero =>
    intro i hd hSi hnei
    have hi' : i < T.length := lt_length_of_isSType hSi
    have heq : i = T.length - 1 := by omega
    subst heq
    exact absurd rfl hnei
  | succ d ih =>
    intro i hd hSi hnei
    have hi' : i < T.length := lt_length_of_isSType hSi
    have hi1 : i + 1 < T.length := by omega
    rcases (isSType_iff_of_lt hi1).mp hSi with hlt | ⟨heq, hS1⟩
    · refine ⟨1, le_rfl, hi1, fun t ht => ?_, hlt⟩
      have : t = 0 := by omega
      subst this; rfl
    · have hne1 : T[i + 1]'hi1 ≠ T[T.length - 1]'(by omega) := by rwa [← heq]
      obtain ⟨k, _hk, hlt, hrun, hexit⟩ := ih (i + 1) (by omega) hS1 hne1
      refine ⟨k + 1, by omega, by omega, fun t ht => ?_, ?_⟩
      · cases t with
        | zero => rfl
        | succ t' =>
          have h1 := hrun t' (by omega)
          simpa only [Nat.add_assoc, Nat.add_comm 1 t', heq] using h1
      · simpa only [Nat.add_assoc, Nat.add_comm 1 k, heq] using hexit

/-- Comparing two lists that agree up to a strict first mismatch. -/
theorem list_lt_of_first_diff {u v : List α} {k : ℕ} (hu : k < u.length)
    (hv : k < v.length) (heq : ∀ (t : ℕ) (_ht : t < k), u[t]'(by omega) = v[t]'(by omega))
    (hlt : u[k] < v[k]) : u < v := by
  induction k generalizing u v with
  | zero =>
    cases u with
    | nil => simp at hu
    | cons a u' =>
      cases v with
      | nil => simp at hv
      | cons b v' =>
        exact List.Lex.rel hlt
  | succ k ih =>
    cases u with
    | nil => simp at hu
    | cons a u' =>
      cases v with
      | nil => simp at hv
      | cons b v' =>
        have hab : a = b := heq 0 (Nat.zero_lt_succ k)
        subst hab
        refine List.Lex.cons ?_
        refine ih (by simpa using hu) (by simpa using hv) (fun t ht => ?_) (by simpa using hlt)
        exact heq (t + 1) (Nat.succ_lt_succ ht)

/-- **Fundamental L-vs-S suffix inequality**: if `T[p₁] = T[p₂] ≠ T[T.length - 1]` with `p₁`
L-type and `p₂` S-type, then `T.drop p₁ < T.drop p₂`. -/
theorem drop_lt_drop_of_isLType_of_isSType {T : List α} {p₁ p₂ : ℕ}
    (hL : isLType T p₁) (hS : isSType T p₂)
    (heq : T[p₁]'(lt_length_of_isLType hL) = T[p₂]'(lt_length_of_isSType hS))
    (hne : T[p₁]'(lt_length_of_isLType hL) ≠
      T[T.length - 1]'(by have := lt_length_of_isLType hL; omega)) :
    T.drop p₁ < T.drop p₂ := by
  obtain ⟨k₁, _hk₁, hlt₁, hrun₁, hexit₁⟩ := exists_lt_of_isLType hL
  obtain ⟨k₂, _hk₂, hlt₂, hrun₂, hexit₂⟩ :=
    exists_gt_of_isSType_of_ne_last hS (by rw [← heq]; exact hne)
  let k := min k₁ k₂
  refine list_lt_of_first_diff (k := k) (by simp; omega) (by simp; omega) (fun t ht => ?_) ?_
  · simp only [List.getElem_drop]
    rw [hrun₁ t (by omega), hrun₂ t (by omega), heq]
  · simp only [List.getElem_drop]
    rcases lt_trichotomy k₁ k₂ with h12 | h12 | h21
    · have hk : k = k₁ := Nat.min_eq_left h12.le
      simp only [hk]
      rw [hrun₂ k₁ h12, ← heq]
      exact hexit₁
    · have hk : k = k₁ := by simp [k, h12]
      have hk' : k = k₂ := by simp [k, h12]
      calc T[p₁ + k]'(by omega)
          = T[p₁ + k₁]'hlt₁ := by simp only [hk]
        _ < T[p₁]'(lt_length_of_isLType hL) := hexit₁
        _ = T[p₂]'(lt_length_of_isSType hS) := heq
        _ < T[p₂ + k₂]'hlt₂ := hexit₂
        _ = T[p₂ + k]'(by omega) := by simp only [hk']
    · have hk : k = k₂ := Nat.min_eq_right h21.le
      simp only [hk]
      rw [hrun₁ k₂ h21, heq]
      exact hexit₂

/-- A string has a unique final symbol if its last character occurs nowhere earlier. -/
structure HasUniqueLast (T : List α) : Prop where
  /-- The string is nonempty. -/
  nonempty : 0 < T.length
  /-- Every character before the last differs from the last character. -/
  ne_last : ∀ (i : ℕ) (hi : i + 1 < T.length), T[i] ≠ T[T.length - 1]

/-- Suffix characterization of S-type positions under `HasUniqueLast`: for `i + 1 < T.length`,
`T[i]` is S-type iff `T.drop i < T.drop (i + 1)`. -/
theorem isSType_iff_drop_lt_drop {T : List α} (huniq : HasUniqueLast T) {i : ℕ}
    (hi : i + 1 < T.length) : isSType T i ↔ T.drop i < T.drop (i + 1) := by
  suffices ∀ (d i : ℕ), T.length - 1 - i = d → (hi : i + 1 < T.length) →
      (isSType T i ↔ T.drop i < T.drop (i + 1)) from
    this (T.length - 1 - i) i rfl hi
  intro d
  induction d with
  | zero => intro i hd hi; omega
  | succ d ih =>
    intro i hd hi
    rw [isSType_iff_of_lt hi]
    rcases lt_trichotomy T[i] T[i + 1] with hlt | heq | hgt
    · simp only [hlt, true_or, true_iff]
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi]
      exact List.Lex.rel hlt
    · have hi2 : i + 2 < T.length := by
        by_contra hge
        have hlast : i + 1 = T.length - 1 := by omega
        exact huniq.ne_last i hi (by simpa [hlast] using heq)
      simp only [heq, lt_irrefl, false_or, true_and]
      have hdrop_iff : T.drop i < T.drop (i + 1) ↔ T.drop (i + 1) < T.drop (i + 2) := by
        conv_lhs =>
          rw [List.drop_eq_getElem_cons (by omega)]
        conv_lhs =>
          rhs
          rw [List.drop_eq_getElem_cons hi]
        rw [heq]
        exact List.lex_cons_iff
      rw [hdrop_iff]
      exact ih (i + 1) (by omega) hi2
    · simp only [not_lt_of_gt hgt, ne_of_gt hgt, false_and, or_false, false_iff]
      have hrev : T.drop (i + 1) < T.drop i := by
        conv_lhs => rw [List.drop_eq_getElem_cons hi]
        conv_rhs => rw [List.drop_eq_getElem_cons (by omega : i < T.length)]
        exact List.Lex.rel hgt
      exact lt_asymm hrev

end LAndSTypes

section LMSSubstrings

variable {α : Type*} [LinearOrder α]

/-- Position `i` of `T` is LMS-type (Left-Most S-type, Definition 2, `main.tex:110-112`):
`T[i]` is S-type and `T[i - 1]` is L-type. -/
structure IsLMS (T : List α) (i : ℕ) : Prop where
  /-- An LMS position is strictly positive (has a predecessor). -/
  pos : 0 < i
  /-- An LMS position lies inside `T`. -/
  lt_length : i < T.length
  /-- Position `i` is S-type. -/
  sType : isSType T i
  /-- The preceding position `i - 1` is L-type. -/
  pred_lType : isLType T (i - 1)

/-- Characterization of `IsLMS` as a conjunction of its defining conditions. -/
theorem isLMS_iff {T : List α} {i : ℕ} :
    IsLMS T i ↔ 0 < i ∧ i < T.length ∧ isSType T i ∧ isLType T (i - 1) :=
  ⟨fun h => ⟨h.pos, h.lt_length, h.sType, h.pred_lType⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

instance instDecidableIsLMS (T : List α) (i : ℕ) : Decidable (IsLMS T i) :=
  decidable_of_iff _ isLMS_iff.symm

/-- At any LMS position `i`, `T[i] < T[i - 1]`. -/
theorem IsLMS.lt_pred {T : List α} {i : ℕ} (h : IsLMS T i) :
    T[i]'h.lt_length < T[i - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) h.lt_length) := by
  have hi1 : (i - 1) + 1 < T.length := by have := h.pos; have := h.lt_length; omega
  rcases (isLType_iff_of_lt hi1).mp h.pred_lType with hlt | ⟨_, hL'⟩
  · simpa [Nat.sub_add_cancel h.pos] using hlt
  · have hL'' : isLType T i := by simpa [Nat.sub_add_cancel h.pos] using hL'
    exact absurd h.sType ((isLType_iff_not_isSType h.lt_length).mp hL'')

/-- Two consecutive LMS positions `i < j` satisfy `i + 2 ≤ j` (so any case-(i) LMS substring has
length at least `3`). -/
theorem two_le_sub_of_lms_lt {T : List α} {i j : ℕ} (hij : i < j)
    (hi : IsLMS T i) (hj : IsLMS T j) : i + 2 ≤ j := by
  by_contra hlt
  have heq : j - 1 = i := by omega
  have hL : isLType T i := heq ▸ hj.pred_lType
  exact ((isLType_iff_not_isSType hi.lt_length).mp hL) hi.sType

/-- Index range `(i, j)` of an LMS substring of `T` (Definition 3, `main.tex:114-116`):
either (i) `i < j` are consecutive LMS positions with no LMS strictly between them, or
(ii) `i = j = T.length - 1` (the final sentinel itself). -/
def IsLMSSubstringRange (T : List α) (i j : ℕ) : Prop :=
  (i < j ∧ IsLMS T i ∧ IsLMS T j ∧ ∀ k, i < k → k < j → ¬IsLMS T k) ∨
    (0 < T.length ∧ i = T.length - 1 ∧ j = T.length - 1)

/-- `F` is an LMS substring of `T` (Definition 3, `main.tex:114-116`). -/
def IsLMSSubstring (T F : List α) : Prop :=
  ∃ i j, IsLMSSubstringRange T i j ∧ F = slice T i j

end LMSSubstrings

section PrefixFreeDescriptions

variable {α : Type*} [LinearOrder α]

/-- Binary L/S description of the closed slice `T[p..j]` (`main.tex:143`):
`true` (`1`) for L-type and `false` (`0`) for S-type (including LMS-type). -/
def typeDescription (T : List α) (p j : ℕ) : List Bool :=
  (((isSTypeList T).drop p).take (j + 1 - p)).map (!·)

/-- Length of `typeDescription T p j` when `p ≤ j < T.length`. -/
theorem length_typeDescription {T : List α} {p j : ℕ} (hpj : p ≤ j) (hj : j < T.length) :
    (typeDescription T p j).length = j + 1 - p := by
  simp only [typeDescription, List.length_map, List.length_take, List.length_drop,
    length_isSTypeList]
  omega

/-- Element `t` of `typeDescription T p j` is `true` iff `p + t` is L-type. -/
theorem getElem_typeDescription_eq_true_iff {T : List α} {p j t : ℕ}
    (ht : t < (typeDescription T p j).length) :
    (typeDescription T p j)[t] = true ↔ isLType T (p + t) := by
  have hlen : p + t < T.length := by
    simp only [typeDescription, List.length_map, List.length_take, List.length_drop,
      length_isSTypeList] at ht
    omega
  have hlen' : p + t < (isSTypeList T).length := by rwa [length_isSTypeList]
  simp only [typeDescription, List.getElem_map, List.getElem_take, List.getElem_drop,
    Bool.not_eq_true', isLType, List.getElem?_eq_getElem hlen', Option.some.injEq]

/-- Element `t` of `typeDescription T p j` is `false` iff `p + t` is S-type. -/
theorem getElem_typeDescription_eq_false_iff {T : List α} {p j t : ℕ}
    (ht : t < (typeDescription T p j).length) :
    (typeDescription T p j)[t] = false ↔ isSType T (p + t) := by
  have hlen : p + t < T.length := by
    simp only [typeDescription, List.length_map, List.length_take, List.length_drop,
      length_isSTypeList] at ht
    omega
  have hlen' : p + t < (isSTypeList T).length := by rwa [length_isSTypeList]
  simp only [typeDescription, List.getElem_map, List.getElem_take, List.getElem_drop,
    Bool.not_eq_false', isSType, List.getElem?_eq_getElem hlen', Option.some.injEq]

/-- A binary string `d` has the pattern `LS = [true, false]` (`10`) exclusively as its length-2
suffix (`main.tex:143`). -/
structure HasUniqueTrailingLS (d : List Bool) : Prop where
  /-- Length is at least 2. -/
  two_le : 2 ≤ d.length
  /-- Second-to-last bit is `true` (`1`, L-type). -/
  penult_true : d[d.length - 2]'(by omega) = true
  /-- Last bit is `false` (`0`, S-type). -/
  last_false : d[d.length - 1]'(by omega) = false
  /-- No earlier adjacent `true, false` pair occurs. -/
  no_earlier : ∀ (t : ℕ) (ht : t + 2 < d.length),
    ¬(d[t]'(by omega) = true ∧ d[t + 1]'(by omega) = false)

/-- **Prefix-freeness of unique-trailing-`10` descriptions (`main.tex:143`)**: any set `U` of binary
strings satisfying `HasUniqueTrailingLS` is prefix-free (`InformationTheory.IsPrefixFree U`). -/
theorem isPrefixFree_of_hasUniqueTrailingLS {U : Set (List Bool)}
    (hU : ∀ d ∈ U, HasUniqueTrailingLS d) : InformationTheory.IsPrefixFree U := by
  intro u hu v hv huv
  have hu' := hU u hu
  have hv' := hU v hv
  have hu2 := hu'.two_le
  by_contra hne
  have hlt : u.length < v.length := by
    rcases huv.length_le.eq_or_lt with heq | hlt
    · exact absurd (List.IsPrefix.eq_of_length huv heq) hne
    · exact hlt
  have hidx : u.length - 2 + 2 < v.length := by omega
  have hvL : v[u.length - 2]'(by omega) = true := by
    rw [← List.IsPrefix.getElem huv (by omega)]
    exact hu'.penult_true
  have hvS : v[u.length - 2 + 1]'(by omega) = false := by
    have h1 : u.length - 2 + 1 = u.length - 1 := by omega
    simp only [h1]
    rw [← List.IsPrefix.getElem huv (by omega)]
    exact hu'.last_false
  exact hv'.no_earlier (u.length - 2) hidx ⟨hvL, hvS⟩

/-- Every segment `T[p..j]` of length `≥ 2` (`p < j`) ending at an LMS position `j` with no
strictly internal LMS positions has a description satisfying `HasUniqueTrailingLS`. -/
theorem hasUniqueTrailingLS_typeDescription {T : List α} {p j : ℕ}
    (hpj : p < j) (hj : IsLMS T j) (hno : ∀ k, p < k → k < j → ¬IsLMS T k) :
    HasUniqueTrailingLS (typeDescription T p j) := by
  have hjlt : j < T.length := hj.lt_length
  have hlen : (typeDescription T p j).length = j + 1 - p :=
    length_typeDescription hpj.le hjlt
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [getElem_typeDescription_eq_true_iff]
    have hidx : p + ((typeDescription T p j).length - 2) = j - 1 := by omega
    rw [hidx]; exact hj.pred_lType
  · rw [getElem_typeDescription_eq_false_iff]
    have hidx : p + ((typeDescription T p j).length - 1) = j := by omega
    rw [hidx]; exact hj.sType
  · intro t ht ⟨hL, hS⟩
    rw [getElem_typeDescription_eq_true_iff] at hL
    rw [getElem_typeDescription_eq_false_iff] at hS
    have hk1 : p < p + (t + 1) := by omega
    have hk2 : p + (t + 1) < j := by omega
    have hprev : p + (t + 1) - 1 = p + t := by omega
    exact hno (p + (t + 1)) hk1 hk2 ⟨by omega, by omega, hS, hprev ▸ hL⟩

/-- **Proof core of Lemma 2 (`main.tex:143`)**: the set of binary descriptions of all suffixes of
length `> 1` of LMS substrings of `T` is prefix-free (`InformationTheory.IsPrefixFree`). -/
theorem isPrefixFree_lmsSuffixDescriptions (T : List α) :
    InformationTheory.IsPrefixFree
      { d : List Bool | ∃ i j p, IsLMSSubstringRange T i j ∧ i ≤ p ∧ p < j ∧
        d = typeDescription T p j } := by
  refine isPrefixFree_of_hasUniqueTrailingLS ?_
  rintro d ⟨i, j, p, hrange, hip, hpj, rfl⟩
  rcases hrange with ⟨_, _, hj, hno⟩ | ⟨_, hi, hj⟩
  · exact hasUniqueTrailingLS_typeDescription hpj hj (fun k hk1 hk2 => hno k (by omega) hk2)
  · omega

/-- If two segments `T[p₁..j₁]` and `T[p₂..j₂]` of length `≥ 2` both end at LMS positions and have
identical character slices, then their binary descriptions are identical. -/
theorem typeDescription_eq_of_slice_eq {T : List α} {p₁ j₁ p₂ j₂ : ℕ}
    (hpj₁ : p₁ < j₁) (hj₁ : IsLMS T j₁)
    (hpj₂ : p₂ < j₂) (hj₂ : IsLMS T j₂)
    (hslice : slice T p₁ j₁ = slice T p₂ j₂) :
    typeDescription T p₁ j₁ = typeDescription T p₂ j₂ := by
  have hj1lt : j₁ < T.length := hj₁.lt_length
  have hj2lt : j₂ < T.length := hj₂.lt_length
  have hlen_s : j₁ + 1 - p₁ = j₂ + 1 - p₂ := by
    have := congrArg List.length hslice
    rwa [length_slice hpj₁.le hj1lt, length_slice hpj₂.le hj2lt] at this
  have hlen₁ := length_typeDescription hpj₁.le hj1lt
  have hlen₂ := length_typeDescription hpj₂.le hj2lt
  have hchar : ∀ (t : ℕ) (ht : t < j₁ + 1 - p₁),
      T[p₁ + t]'(by omega) = T[p₂ + t]'(by omega) := by
    intro t ht
    have h1 : t < (slice T p₁ j₁).length := by rw [length_slice hpj₁.le hj1lt]; exact ht
    have h2 : t < (slice T p₂ j₂).length := by rw [length_slice hpj₂.le hj2lt]; omega
    have hg := congrArg (fun l => l[t]?) hslice
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq,
      getElem_slice, getElem_slice] at hg
    exact hg
  have hback : ∀ (d : ℕ) (t : ℕ), (j₁ + 1 - p₁) - 1 - t = d → (ht : t < j₁ + 1 - p₁) →
      (typeDescription T p₁ j₁)[t]'(by omega) = (typeDescription T p₂ j₂)[t]'(by omega) := by
    intro d
    induction d with
    | zero =>
      intro t hd ht
      have ht1 : p₁ + t = j₁ := by omega
      have ht2 : p₂ + t = j₂ := by omega
      have h1 : (typeDescription T p₁ j₁)[t]'(by omega) = false := by
        rw [getElem_typeDescription_eq_false_iff, ht1]; exact hj₁.sType
      have h2 : (typeDescription T p₂ j₂)[t]'(by omega) = false := by
        rw [getElem_typeDescription_eq_false_iff, ht2]; exact hj₂.sType
      rw [h1, h2]
    | succ d ih =>
      intro t hd ht
      have ht1 : t + 1 < j₁ + 1 - p₁ := by omega
      have hnext := ih (t + 1) (by omega) ht1
      have hc0 := hchar t ht
      have hc1 := hchar (t + 1) ht1
      have hp1_lt : p₁ + t + 1 < T.length := by omega
      have hp2_lt : p₂ + t + 1 < T.length := by omega
      rw [Bool.eq_iff_iff]
      simp only [getElem_typeDescription_eq_true_iff]
      rw [isLType_iff_of_lt hp1_lt, isLType_iff_of_lt hp2_lt]
      have hnext_L : isLType T (p₁ + (t + 1)) ↔ isLType T (p₂ + (t + 1)) := by
        have h1 : t + 1 < (typeDescription T p₁ j₁).length := by omega
        have h2 : t + 1 < (typeDescription T p₂ j₂).length := by omega
        rw [← getElem_typeDescription_eq_true_iff h1, ← getElem_typeDescription_eq_true_iff h2,
          hnext]
      simp only [Nat.add_assoc] at hc1 hnext_L ⊢
      rw [hc0, hc1, hnext_L]
  refine List.ext_getElem (by omega) fun t h1 h2 => ?_
  exact hback ((j₁ + 1 - p₁) - 1 - t) t rfl (by omega)

end PrefixFreeDescriptions

section LMSOrderAndRankLemma

variable {α : Type*} [LinearOrder α]

/-- The Nong–Zhang–Chan (2009) strict ordering on LMS-substring suffixes (`main.tex:118`). -/
def lmsLt (u v : List α) : Prop :=
  lmsKey u < lmsKey v

/-- Equivalence between `lmsLt` and lexicographic comparison of `lmsKey`. -/
theorem lmsLt_iff_lmsKey_lt {u v : List α} : lmsLt u v ↔ lmsKey u < lmsKey v :=
  Iff.rfl

instance instDecidableLmsLt (u v : List α) : Decidable (lmsLt u v) :=
  inferInstanceAs (Decidable (lmsKey u < lmsKey v))

/-- `lmsLt` is irreflexive. -/
theorem lmsLt_irrefl (u : List α) : ¬lmsLt u u :=
  lt_irrefl _

/-- `lmsLt` is transitive. -/
theorem lmsLt_trans {u v w : List α} (h1 : lmsLt u v) (h2 : lmsLt v w) : lmsLt u w :=
  lt_trans h1 h2

/-- `lmsLt` is asymmetric. -/
theorem lmsLt_asymm {u v : List α} (h : lmsLt u v) : ¬lmsLt v u :=
  lt_asymm h

/-- `lmsLt` is trichotomous. -/
theorem lmsLt_trichotomy (u v : List α) : lmsLt u v ∨ u = v ∨ lmsLt v u := by
  rcases lt_trichotomy (lmsKey u) (lmsKey v) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (lmsKey_injective h))
  · exact Or.inr (Or.inr h)

omit [LinearOrder α] in
/-- Element access on `lmsKey u` for indices `< u.length`. -/
private theorem getElem_lmsKey_lt {u : List α} {k : ℕ} (hk : k < u.length) :
    (lmsKey u)[k]'(by simp; omega) = WithTop.some u[k] := by
  simp [lmsKey, List.getElem_append_left, hk]

omit [LinearOrder α] in
/-- Final element of `lmsKey u` is `⊤`. -/
private theorem getElem_lmsKey_last (u : List α) :
    (lmsKey u)[u.length]'(by simp) = ⊤ := by
  simp [lmsKey]

/-- If `u` is a proper prefix of `v`, then `lmsLt v u` (the shorter string gets the greater rank,
matching `main.tex:118`). -/
theorem lmsLt_of_proper_prefix {u v : List α} (hpre : u <+: v) (hne : u ≠ v) :
    lmsLt v u := by
  have hlt : u.length < v.length := by
    rcases hpre.length_le.eq_or_lt with heq | hlt
    · exact absurd (List.IsPrefix.eq_of_length hpre heq) hne
    · exact hlt
  refine list_lt_of_first_diff (k := u.length) (by simp; omega) (by simp) (fun t ht => ?_) ?_
  · rw [getElem_lmsKey_lt (by omega), getElem_lmsKey_lt ht, List.IsPrefix.getElem hpre ht]
  · rw [getElem_lmsKey_lt hlt, getElem_lmsKey_last]
    exact WithTop.coe_lt_top _

/-- If `u` and `v` agree before index `k < min u.length v.length` and `u[k] < v[k]`, then
`lmsLt u v`. -/
theorem lmsLt_of_first_diff {u v : List α} {k : ℕ} (hu : k < u.length) (hv : k < v.length)
    (heq : ∀ (t : ℕ) (_ht : t < k), u[t]'(by omega) = v[t]'(by omega))
    (hlt : u[k] < v[k]) : lmsLt u v := by
  refine list_lt_of_first_diff (k := k) (by simp; omega) (by simp; omega) (fun t ht => ?_) ?_
  · rw [getElem_lmsKey_lt (by omega), getElem_lmsKey_lt (by omega), heq t ht]
  · rw [getElem_lmsKey_lt hu, getElem_lmsKey_lt hv]
    exact WithTop.coe_lt_coe.mpr hlt

/-- Prepending one matching character preserves strict suffix order. -/
private theorem drop_lt_of_eq_of_drop_succ_lt {T : List α} {a b : ℕ}
    (ha : a < T.length) (hb : b < T.length)
    (heq : T[a]'ha = T[b]'hb) (hnext : T.drop (a + 1) < T.drop (b + 1)) :
    T.drop a < T.drop b := by
  rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb, heq]
  exact List.Lex.cons hnext

/-- Helper: when segment `T[p₁..j₁]` has no internal LMS and is a proper prefix of segment
`T[p₂..j₂]` which has no internal LMS, and `T[p₁..j₁]` has length `≥ 2` and ends at an LMS
position `j₁` with `T[j₁] ≠ T[T.length - 1]`, the suffix at `p₂` is strictly smaller than the
suffix at `p₁`. -/
private theorem drop_lt_of_proper_prefix_lms {T : List α} {p₁ j₁ p₂ j₂ : ℕ}
    (hpj₁ : p₁ < j₁) (hj₁ : IsLMS T j₁)
    (hpj₂ : p₂ ≤ j₂) (hj₂ : j₂ < T.length)
    (hno₂ : ∀ k, p₂ < k → k < j₂ → ¬IsLMS T k)
    (hpre : slice T p₁ j₁ <+: slice T p₂ j₂)
    (hlen_lt : (slice T p₁ j₁).length < (slice T p₂ j₂).length)
    (hne_last : T[j₁]'hj₁.lt_length ≠ T[T.length - 1]'(by have := hj₁.lt_length; omega)) :
    T.drop p₂ < T.drop p₁ := by
  have hj1lt : j₁ < T.length := hj₁.lt_length
  have hl1 : (slice T p₁ j₁).length = j₁ + 1 - p₁ := length_slice hpj₁.le hj1lt
  have hl2 : (slice T p₂ j₂).length = j₂ + 1 - p₂ := length_slice hpj₂ hj₂
  set m := j₁ - p₁ with hm_def
  have hm_pos : 1 ≤ m := by omega
  have hmatch : ∀ (t : ℕ) (ht : t ≤ m), T[p₂ + t]'(by omega) = T[p₁ + t]'(by omega) := by
    intro t ht
    have ht1 : t < (slice T p₁ j₁).length := by omega
    have h := List.IsPrefix.getElem hpre ht1
    rw [getElem_slice, getElem_slice] at h
    exact h.symm
  have hgt_pred : T[p₂ + m]'(by omega) < T[p₂ + (m - 1)]'(by omega) := by
    rw [hmatch m le_rfl, hmatch (m - 1) (by omega)]
    have h1 : p₁ + m = j₁ := by omega
    have h2 : p₁ + (m - 1) = j₁ - 1 := by omega
    simp only [h1, h2]
    exact hj₁.lt_pred
  have hL_pred : isLType T (p₂ + (m - 1)) := by
    rw [isLType_iff_of_lt (by omega)]
    left
    have : p₂ + (m - 1) + 1 = p₂ + m := by omega
    simpa only [this] using hgt_pred
  have hL_p2m : isLType T (p₂ + m) := by
    rw [isLType_iff_not_isSType (by omega)]
    intro hS_p2m
    have hprev : p₂ + m - 1 = p₂ + (m - 1) := by omega
    exact hno₂ (p₂ + m) (by omega) (by omega) ⟨by omega, by omega, hS_p2m, hprev ▸ hL_pred⟩
  have hS_p1m : isSType T (p₁ + m) := by
    have : p₁ + m = j₁ := by omega
    rw [this]; exact hj₁.sType
  have hdrop_m : T.drop (p₂ + m) < T.drop (p₁ + m) := by
    refine drop_lt_drop_of_isLType_of_isSType hL_p2m hS_p1m (hmatch m le_rfl) ?_
    rw [hmatch m le_rfl]
    have : p₁ + m = j₁ := by omega
    simpa only [this] using hne_last
  have hprep : ∀ (r : ℕ) (hr : r ≤ m), T.drop (p₂ + (m - r)) < T.drop (p₁ + (m - r)) := by
    intro r
    induction r with
    | zero => intro _; simpa using hdrop_m
    | succ r ih =>
      intro hr
      have hstep := ih (by omega)
      have h1 : p₂ + (m - (r + 1)) + 1 = p₂ + (m - r) := by omega
      have h2 : p₁ + (m - (r + 1)) + 1 = p₁ + (m - r) := by omega
      refine drop_lt_of_eq_of_drop_succ_lt (by omega) (by omega)
        (hmatch (m - (r + 1)) (by omega)) ?_
      rw [h1, h2]
      exact hstep
  simpa using hprep m le_rfl

/-- **General LMS-segment order theorem** (combining Lemma 2 and Lemma 3's prefix-exclusion for
suffix phrases): for any two distinct segments `u₁ = slice T p₁ j₁` and `u₂ = slice T p₂ j₂`
having no strictly internal LMS positions, if whenever one is a proper prefix of the other the
shorter segment has length `≥ 2`, ends at an LMS position, and its final character differs from
`T[T.length - 1]`, then `lmsLt u₁ u₂ ↔ T.drop p₁ < T.drop p₂`. -/
theorem phrase_lmsLt_iff_drop_lt {T : List α} {p₁ j₁ p₂ j₂ : ℕ}
    (hpj₁ : p₁ ≤ j₁) (hj₁ : j₁ < T.length)
    (hpj₂ : p₂ ≤ j₂) (hj₂ : j₂ < T.length)
    (hno₁ : ∀ k, p₁ < k → k < j₁ → ¬IsLMS T k)
    (hno₂ : ∀ k, p₂ < k → k < j₂ → ¬IsLMS T k)
    (hne : slice T p₁ j₁ ≠ slice T p₂ j₂)
    (hpre₁ : slice T p₁ j₁ <+: slice T p₂ j₂ →
      p₁ < j₁ ∧ IsLMS T j₁ ∧ T[j₁]'hj₁ ≠ T[T.length - 1]'(by omega))
    (hpre₂ : slice T p₂ j₂ <+: slice T p₁ j₁ →
      p₂ < j₂ ∧ IsLMS T j₂ ∧ T[j₂]'hj₂ ≠ T[T.length - 1]'(by omega)) :
    lmsLt (slice T p₁ j₁) (slice T p₂ j₂) ↔ T.drop p₁ < T.drop p₂ := by
  rcases ne_list_trichotomy hne with ⟨hpre, hlen⟩ | ⟨hpre, hlen⟩ | ⟨k, hu, hv, heq, hk⟩
  · obtain ⟨hp1, hlms1, hne1⟩ := hpre₁ hpre
    have h1 : lmsLt (slice T p₂ j₂) (slice T p₁ j₁) := lmsLt_of_proper_prefix hpre hne
    have h2 : T.drop p₂ < T.drop p₁ :=
      drop_lt_of_proper_prefix_lms hp1 hlms1 hpj₂ hj₂ hno₂ hpre hlen hne1
    exact ⟨fun h => absurd h (lmsLt_asymm h1), fun h => absurd (lt_trans h h2) (lt_irrefl _)⟩
  · obtain ⟨hp2, hlms2, hne2⟩ := hpre₂ hpre
    have h1 : lmsLt (slice T p₁ j₁) (slice T p₂ j₂) := lmsLt_of_proper_prefix hpre hne.symm
    have h2 : T.drop p₁ < T.drop p₂ :=
      drop_lt_of_proper_prefix_lms hp2 hlms2 hpj₁ hj₁ hno₁ hpre hlen hne2
    exact ⟨fun _ => h2, fun _ => h1⟩
  · have hlen₁ := length_slice hpj₁ hj₁
    have hlen₂ := length_slice hpj₂ hj₂
    have heq' : ∀ (t : ℕ) (_ht : t < k), T[p₁ + t]'(by omega) = T[p₂ + t]'(by omega) := by
      intro t ht
      have h := heq t ht
      rw [getElem_slice, getElem_slice] at h
      exact h
    have hk' : T[p₁ + k]'(by omega) ≠ T[p₂ + k]'(by omega) := by
      rw [getElem_slice, getElem_slice] at hk
      exact hk
    rcases lt_or_gt_of_ne hk' with hlt | hgt
    · have h1 : lmsLt (slice T p₁ j₁) (slice T p₂ j₂) :=
        lmsLt_of_first_diff hu hv heq (by rw [getElem_slice, getElem_slice]; exact hlt)
      have h2 : T.drop p₁ < T.drop p₂ := by
        refine list_lt_of_first_diff (k := k) (by simp; omega) (by simp; omega) (fun t ht => ?_) ?_
        · simp only [List.getElem_drop]; exact heq' t ht
        · simp only [List.getElem_drop]; exact hlt
      exact ⟨fun _ => h2, fun _ => h1⟩
    · have h1 : lmsLt (slice T p₂ j₂) (slice T p₁ j₁) :=
        lmsLt_of_first_diff hv hu (fun t ht => (heq t ht).symm)
          (by rw [getElem_slice, getElem_slice]; exact hgt)
      have h2 : T.drop p₂ < T.drop p₁ := by
        refine list_lt_of_first_diff (k := k) (by simp; omega) (by simp; omega) (fun t ht => ?_) ?_
        · simp only [List.getElem_drop]; exact (heq' t ht).symm
        · simp only [List.getElem_drop]; exact hgt
      exact ⟨fun h => absurd h (lmsLt_asymm h1), fun h => absurd (lt_trans h h2) (lt_irrefl _)⟩

/-- **Lemma 2 (`\label{lem:rank}`, `main.tex:138-140`)**: for any string `T` with a unique final
symbol (`HasUniqueLast T`, which holds in particular for sentinel-terminated texts and every
subsequent iteration `T^i` of `LMSg`), any two distinct suffixes `slice T p₁ j₁` and
`slice T p₂ j₂` of LMS substrings `T[i₁..j₁]` and `T[i₂..j₂]` of length `> 1` (`p₁ < j₁`,
`p₂ < j₂`) determine the exact lexicographical order of the suffixes `T.drop p₁` and `T.drop p₂`:
`lmsLt (slice T p₁ j₁) (slice T p₂ j₂) ↔ T.drop p₁ < T.drop p₂`. -/
theorem lemma_rank {T : List α} (huniq : HasUniqueLast T)
    {i₁ j₁ p₁ i₂ j₂ p₂ : ℕ}
    (hr₁ : IsLMSSubstringRange T i₁ j₁) (hi₁ : i₁ ≤ p₁) (hp₁ : p₁ < j₁)
    (hr₂ : IsLMSSubstringRange T i₂ j₂) (hi₂ : i₂ ≤ p₂) (hp₂ : p₂ < j₂)
    (hne : slice T p₁ j₁ ≠ slice T p₂ j₂) :
    lmsLt (slice T p₁ j₁) (slice T p₂ j₂) ↔ T.drop p₁ < T.drop p₂ := by
  rcases hr₁ with ⟨_, _, hj₁, hno₁⟩ | ⟨_, h1, h2⟩
  · rcases hr₂ with ⟨_, _, hj₂, hno₂⟩ | ⟨_, h3, h4⟩
    · have hj1lt := hj₁.lt_length
      have hj2lt := hj₂.lt_length
      refine phrase_lmsLt_iff_drop_lt hp₁.le hj1lt hp₂.le hj2lt
        (fun k hk1 hk2 => hno₁ k (by omega) hk2)
        (fun k hk1 hk2 => hno₂ k (by omega) hk2) hne ?_ ?_
      · intro hpre
        refine ⟨hp₁, hj₁, ?_⟩
        by_contra heq
        have hj1_last : j₁ = T.length - 1 := by
          by_contra hne_idx
          exact huniq.ne_last j₁ (by omega) heq
        have hlen := hpre.length_le
        rw [length_slice hp₁.le hj1lt, length_slice hp₂.le hj2lt] at hlen
        have hlt_len : j₁ + 1 - p₁ < j₂ + 1 - p₂ := by
          rcases hlen.eq_or_lt with hlen_eq | hlt
          · exact absurd (List.IsPrefix.eq_of_length hpre
              (by rw [length_slice hp₁.le hj1lt, length_slice hp₂.le hj2lt]; exact hlen_eq)) hne
          · exact hlt
        have hg := List.IsPrefix.getElem hpre (i := j₁ - p₁)
          (by rw [length_slice hp₁.le hj1lt]; omega)
        rw [getElem_slice, getElem_slice] at hg
        have hidx1 : p₁ + (j₁ - p₁) = T.length - 1 := by omega
        have hidx2 : p₂ + (j₁ - p₁) + 1 < T.length := by omega
        exact huniq.ne_last (p₂ + (j₁ - p₁)) hidx2 (by simpa [hidx1] using hg.symm)
      · intro hpre
        refine ⟨hp₂, hj₂, ?_⟩
        by_contra heq
        have hj2_last : j₂ = T.length - 1 := by
          by_contra hne_idx
          exact huniq.ne_last j₂ (by omega) heq
        have hlen := hpre.length_le
        rw [length_slice hp₁.le hj1lt, length_slice hp₂.le hj2lt] at hlen
        have hlt_len : j₂ + 1 - p₂ < j₁ + 1 - p₁ := by
          rcases hlen.eq_or_lt with hlen_eq | hlt
          · exact absurd (List.IsPrefix.eq_of_length hpre
              (by rw [length_slice hp₁.le hj1lt, length_slice hp₂.le hj2lt]; exact hlen_eq))
              hne.symm
          · exact hlt
        have hg := List.IsPrefix.getElem hpre (i := j₂ - p₂)
          (by rw [length_slice hp₂.le hj2lt]; omega)
        rw [getElem_slice, getElem_slice] at hg
        have hidx2 : p₂ + (j₂ - p₂) = T.length - 1 := by omega
        have hidx1 : p₁ + (j₂ - p₂) + 1 < T.length := by omega
        exact huniq.ne_last (p₁ + (j₂ - p₂)) hidx1 (by simpa [hidx2] using hg.symm)
    · omega
  · omega

end LMSOrderAndRankLemma

/-- Concrete non-degenerate joint witness for `lemma_rank` and `isPrefixFree_lmsSuffixDescriptions`
where one LMS substring `[2, 3, 2]` is a proper prefix of another LMS substring `[2, 3, 2, 1]`. -/
theorem witness_lemma_rank_proper_prefix :
    let T : List ℕ := [3, 3, 2, 3, 2, 4, 2, 3, 2, 1, 3, 0]
    HasUniqueLast T ∧
      IsLMSSubstringRange T 2 4 ∧
      IsLMSSubstringRange T 6 9 ∧
      slice T 2 4 <+: slice T 6 9 ∧
      slice T 2 4 ≠ slice T 6 9 ∧
      (lmsLt (slice T 2 4) (slice T 6 9) ↔ T.drop 2 < T.drop 6) ∧
      T.drop 6 < T.drop 2 := by
  intro T
  have huniq : HasUniqueLast T := by
    refine ⟨by simp [T], fun i hi => ?_⟩
    simp only [T, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | omega | (simp [T])
  have hr1 : IsLMSSubstringRange T 2 4 := by
    left
    refine ⟨by omega, by decide, by decide, fun k hk1 hk2 => ?_⟩
    have hk : k = 3 := by omega
    subst hk; decide
  have hr2 : IsLMSSubstringRange T 6 9 := by
    left
    refine ⟨by omega, by decide, by decide, fun k hk1 hk2 => ?_⟩
    have hk : k = 7 ∨ k = 8 := by omega
    rcases hk with rfl | rfl <;> decide
  have hpre : slice T 2 4 <+: slice T 6 9 := by decide
  have hne : slice T 2 4 ≠ slice T 6 9 := by decide
  have hrank := lemma_rank huniq hr1 le_rfl (by omega) hr2 le_rfl (by omega) hne
  have hlt : T.drop 6 < T.drop 2 := by decide
  exact ⟨huniq, hr1, hr2, hpre, hne, hrank, hlt⟩

end Papers.arxiv_2011_07999
