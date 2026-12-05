module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. C. Hillyard, Yunlu Liaozheng, Sai
   Vineeth K. R, "Huskysort", arXiv:2012.00866, https://arxiv.org/abs/2012.00866. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Lex

/-!
# Huskysort: Core Structures and Coding Algorithms

Shared core definitions and Algorithms 2–3 from R. C. Hillyard, Yunlu Liaozheng, and
Sai Vineeth K. R, *Huskysort* (`arXiv:2012.00866`).

## Main definitions

* `Papers.arxiv_2012_00866.Coding`: Java `Coding` class (`main.tex:613-620`) bundling the array
  of 64-bit signed Husky codes (`Int64`, matching Java `long`) and the `perfect` flag.
* `Papers.arxiv_2012_00866.HuskyCoder`: General Husky encoder (Algorithm 2, `main.tex:466-476`).
* `Papers.arxiv_2012_00866.CharSeqCoder`: Character-sequence Husky encoder with per-element
  length perfection check (Algorithm 3, `main.tex:478-491`).
* `Papers.arxiv_2012_00866.seqLt`, `Papers.arxiv_2012_00866.seqLe`,
  `Papers.arxiv_2012_00866.ValidCodeUnits`: Lexicographic ordering and non-NUL `w`-bit code-unit
  validity for character sequences.
* `Papers.arxiv_2012_00866.IsStableBy`: Stability predicate for sorting routines with respect to
  a key projection (`main.tex:312, 379, 666`).
-/

public section

namespace Papers.arxiv_2012_00866

/-! ### Coding and General Husky Coders (Algorithm 2) -/

/-- Bundle of 64-bit signed Husky codes (`long[]`) and perfection flag (`main.tex:613-620`). -/
@[ext]
structure Coding where
  /-- Array of 64-bit signed Husky codes (Java `long[]`). -/
  longs : Array Int64
  /-- Whether the encoding is certified inversion-free on the input array. -/
  perfect : Bool
  deriving Repr, DecidableEq

/-- A general Husky coder assigning a 64-bit signed integer code (`Int64`) to each element and
reporting whether the encoding is globally perfect (Algorithm 2, `main.tex:466-476`). -/
@[ext]
structure HuskyCoder (α : Type*) where
  /-- The 64-bit Husky encoding function `x.huskyCode()`. -/
  encode : α → Int64
  /-- Constant-time perfection flag `perfect()`. -/
  perfect : Bool

/-- A `HuskyCoder` is sound when `perfect = true` certifies strict order preservation on `α`
(`main.tex:382-385`). -/
def HuskyCoder.IsSound {α : Type*} [LinearOrder α] (c : HuskyCoder α) : Prop :=
  c.perfect = true → ∀ x y : α, x < y → c.encode x < c.encode y

/-- Characterization of `HuskyCoder.IsSound`. -/
theorem HuskyCoder.isSound_iff {α : Type*} [LinearOrder α] (c : HuskyCoder α) :
    c.IsSound ↔ (c.perfect = true → ∀ x y : α, x < y → c.encode x < c.encode y) := by
  rfl

/-- Soundness of a perfect `HuskyCoder` yields strict monotonicity of `encode`. -/
theorem HuskyCoder.encode_lt_of_lt {α : Type*} [LinearOrder α] {c : HuskyCoder α}
    (hsound : c.IsSound) (hperf : c.perfect = true) {x y : α} (hxy : x < y) :
    c.encode x < c.encode y :=
  hsound hperf x y hxy

/-- Algorithm 2 (`huskyEncode`, `main.tex:466-476`, Java listing `main.tex:603-607`):
encodes every element of `xs` to a 64-bit signed integer and returns `Coding(result, perfect)`. -/
def HuskyCoder.huskyEncode {α : Type*} (c : HuskyCoder α) (xs : Array α) : Coding :=
  ⟨xs.map c.encode, c.perfect⟩

/-- The encoded `longs` array produced by Algorithm 2 is `xs.map c.encode`. -/
@[simp]
theorem HuskyCoder.huskyEncode_longs {α : Type*} (c : HuskyCoder α) (xs : Array α) :
    (c.huskyEncode xs).longs = xs.map c.encode := by
  rfl

/-- The perfection flag produced by Algorithm 2 is `c.perfect`. -/
@[simp]
theorem HuskyCoder.huskyEncode_perfect {α : Type*} (c : HuskyCoder α) (xs : Array α) :
    (c.huskyEncode xs).perfect = c.perfect := by
  rfl

/-- Exact length equality `(c.huskyEncode xs).longs.size = xs.size` (`O(N)` extra space,
`main.tex:469, 663-664`). -/
theorem HuskyCoder.huskyEncode_size {α : Type*} (c : HuskyCoder α) (xs : Array α) :
    (c.huskyEncode xs).longs.size = xs.size := by
  simp

/-! ### Character-Sequence Coders (Algorithm 3) -/

/-- A character-sequence Husky coder with length-dependent perfection predicate
(Algorithm 3, `main.tex:478-491`). Character sequences are represented as lists of code units
ordered lexicographically. -/
@[ext]
structure CharSeqCoder where
  /-- The 64-bit Husky encoding function on code-unit sequences. -/
  encode : List Nat → Int64
  /-- Length-based perfection test `perfectForLength(x.length())`. -/
  perfectForLength : Nat → Bool

/-- Algorithm 3 (`huskyEncode` for character sequences, `main.tex:478-491`):
encodes every sequence in `xs` while tracking whether every sequence has a perfect length. -/
def CharSeqCoder.huskyEncodeSeq (c : CharSeqCoder) (xs : Array (List Nat)) : Coding :=
  let isPerfect := xs.foldl (fun acc s ↦ if acc then c.perfectForLength s.length else false) true
  ⟨xs.map c.encode, isPerfect⟩

/-- The encoded array returned by Algorithm 3 is `xs.map c.encode`. -/
@[simp]
theorem CharSeqCoder.huskyEncodeSeq_longs (c : CharSeqCoder) (xs : Array (List Nat)) :
    (c.huskyEncodeSeq xs).longs = xs.map c.encode := by
  rfl

/-- Exact length equality for Algorithm 3 (`O(N)` extra space, `main.tex:482, 663-664`). -/
theorem CharSeqCoder.huskyEncodeSeq_size (c : CharSeqCoder) (xs : Array (List Nat)) :
    (c.huskyEncodeSeq xs).longs.size = xs.size := by
  simp

private theorem foldl_and_perfectForLength (p : List Nat → Bool) :
    ∀ (l : List (List Nat)) (init : Bool),
      l.foldl (fun acc s ↦ if acc then p s else false) init =
        (init && l.all p)
  | [], init => by simp
  | x :: xs, init => by
      cases init with
      | false =>
          simpa using foldl_and_perfectForLength p xs false
      | true =>
          simpa using foldl_and_perfectForLength p xs (p x)

/-- Exact loop invariant of Algorithm 3 (`main.tex:481-488`): the returned `perfect` flag is
`true` if and only if every input sequence satisfies `c.perfectForLength s.length = true`. -/
theorem CharSeqCoder.huskyEncodeSeq_perfect_iff (c : CharSeqCoder) (xs : Array (List Nat)) :
    (c.huskyEncodeSeq xs).perfect = true ↔
      ∀ s ∈ xs.toList, c.perfectForLength s.length = true := by
  unfold CharSeqCoder.huskyEncodeSeq
  rw [← Array.foldl_toList, foldl_and_perfectForLength]
  simp only [Bool.true_and, List.all_eq_true]

/-- Strict lexicographic order on code-unit sequences (`List Nat`). -/
abbrev seqLt (s t : List Nat) : Prop := List.Lex (· < ·) s t

/-- Weak lexicographic order on code-unit sequences (`List Nat`). -/
abbrev seqLe (s t : List Nat) : Prop := s = t ∨ seqLt s t

/-- Predicate asserting that every character code in `s` is nonzero and strictly below `2 ^ w`,
reserving `0` for right-padding in Algorithm 4 (`stringToLong`). -/
def ValidCodeUnits (w : Nat) (s : List Nat) : Prop :=
  ∀ c ∈ s, 1 ≤ c ∧ c < 2 ^ w

/-- Characterization of `ValidCodeUnits`. -/
theorem validCodeUnits_iff (w : Nat) (s : List Nat) :
    ValidCodeUnits w s ↔ ∀ c ∈ s, 1 ≤ c ∧ c < 2 ^ w := by
  rfl

/-- A `CharSeqCoder` is sound on a domain `P : List Nat → Prop` when any two sequences in `P`
passing `perfectForLength` are strictly ordered by `encode` (`main.tex:382-387, 478-491`). -/
def CharSeqCoder.IsSoundOn (c : CharSeqCoder) (P : List Nat → Prop) : Prop :=
  ∀ s t, P s → P t →
    c.perfectForLength s.length = true → c.perfectForLength t.length = true →
    seqLt s t → c.encode s < c.encode t

/-- Characterization of `CharSeqCoder.IsSoundOn`. -/
theorem CharSeqCoder.isSoundOn_iff (c : CharSeqCoder) (P : List Nat → Prop) :
    c.IsSoundOn P ↔
      ∀ s t, P s → P t →
        c.perfectForLength s.length = true → c.perfectForLength t.length = true →
        seqLt s t → c.encode s < c.encode t := by
  rfl

/-- When a `CharSeqCoder` is sound on `P` and Algorithm 3 returns `perfect = true` on `xs`,
`c.encode` is strictly order-preserving on all elements of `xs` satisfying `P`. -/
theorem CharSeqCoder.encode_lt_of_perfect {c : CharSeqCoder} {P : List Nat → Prop}
    (hsound : c.IsSoundOn P) {xs : Array (List Nat)}
    (hP : ∀ s ∈ xs.toList, P s) (hperf : (c.huskyEncodeSeq xs).perfect = true)
    {s t : List Nat} (hs : s ∈ xs.toList) (ht : t ∈ xs.toList) (hst : seqLt s t) :
    c.encode s < c.encode t := by
  have hall := (c.huskyEncodeSeq_perfect_iff xs).mp hperf
  exact hsound s t (hP s hs) (hP t ht) (hall s hs) (hall t ht) hst

/-! ### Stability Predicate -/

/-- Stability of a list sorting routine `sort` with respect to a key projection `key : α → β`:
for every key value `k`, elements having key `k` retain their exact original relative order
(`main.tex:312, 379, 666`). -/
def IsStableBy {α β : Type*} [DecidableEq β] (key : α → β) (sort : List α → List α) : Prop :=
  ∀ (xs : List α) (k : β),
    (sort xs).filter (fun x ↦ decide (key x = k)) =
      xs.filter (fun x ↦ decide (key x = k))

/-- Characterization of `IsStableBy`. -/
theorem isStableBy_iff {α β : Type*} [DecidableEq β] (key : α → β) (sort : List α → List α) :
    IsStableBy key sort ↔
      ∀ (xs : List α) (k : β),
        (sort xs).filter (fun x ↦ decide (key x = k)) =
          xs.filter (fun x ↦ decide (key x = k)) := by
  rfl

end Papers.arxiv_2012_00866
