module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Trahtman, "Precise estimation on the
   order of local testability of deterministic finite automaton", arXiv:2011.06253,
   https://arxiv.org/abs/2011.06253. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Free
public import Mathlib.Computability.Language
import Mathlib.Data.List.TakeDrop

/-!
# Words, Local Equivalence, `k`-Testable Languages/Semigroups, and Trahtman's Identities

This module contains the word-combinatorial and algebraic definitions from Section 2 of
A. N. Trahtman, *"Precise estimation on the order of local testability of deterministic finite
automaton"* (`arXiv:2011.06253`, LNCS 1436, 1998):

* Conversions between `FreeSemigroup α` and nonempty `List α` (`freeWordToList`, `freeWordOfList`).
* Prefix `wordPrefix`, suffix `wordSuffix`, factor sets `wordFactors`, and `k`-local equivalence
  `LocallyEquiv`.
* `k`-testable and locally testable languages (`IsKTestableLanguage`, `IsLocallyTestableLanguage`)
  and semigroups (`IsKTestableSemigroup`, `IsLocallyTestableSemigroup`).
* Semigroup powers (`powSucc`, `mulList`, `listProd`, `InSemigroupPower`) and Trahtman's basis of
  identities `SatisfiesAlpha`, `SatisfiesAlphaAll`, `SatisfiesBeta`, and `SatisfiesXYX`
  (equations `(1)` and `(2)`).
-/

public section

universe u v

namespace Papers.arxiv_2011_06253

/-! ## Words, Prefixes, Suffixes, and Factors -/

/-- Convert an element of the free semigroup `α⁺` to its underlying nonempty list of symbols. -/
def freeWordToList {α : Type*} (w : FreeSemigroup α) : List α :=
  w.head :: w.tail

/-- Construct an element of the free semigroup `α⁺` from a nonempty list of symbols. -/
def freeWordOfList {α : Type*} : (l : List α) → l ≠ [] → FreeSemigroup α
  | a :: l, _ => ⟨a, l⟩
  | [], h => absurd rfl h

@[simp]
theorem freeWordToList_ne_nil {α : Type*} (w : FreeSemigroup α) : freeWordToList w ≠ [] := by
  exact List.cons_ne_nil _ _

@[simp]
theorem freeWordToList_length {α : Type*} (w : FreeSemigroup α) :
    (freeWordToList w).length = w.length := by
  rfl

@[simp]
theorem freeWordToList_of {α : Type*} (a : α) :
    freeWordToList (FreeSemigroup.of a) = [a] := by
  rfl

@[simp]
theorem freeWordToList_mul {α : Type*} (u v : FreeSemigroup α) :
    freeWordToList (u * v) = freeWordToList u ++ freeWordToList v := by
  rfl

@[simp]
theorem freeWordToList_ofList {α : Type*} (l : List α) (hl : l ≠ []) :
    freeWordToList (freeWordOfList l hl) = l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl

@[simp]
theorem freeWordOfList_toList {α : Type*} (w : FreeSemigroup α) :
    freeWordOfList (freeWordToList w) (freeWordToList_ne_nil w) = w := by
  rfl

theorem freeWordToList_injective {α : Type*} :
    Function.Injective (freeWordToList (α := α)) := by
  intro u v h
  cases u
  cases v
  simpa [freeWordToList] using h

/-- Prefix `i_k(w)` of length `k` of a word `w` (or `w` itself if `|w| < k`). -/
def wordPrefix {α : Type*} (k : ℕ) (w : List α) : List α :=
  w.take k

/-- Suffix `t_k(w)` of length `k` of a word `w` (or `w` itself if `|w| < k`). -/
def wordSuffix {α : Type*} (k : ℕ) (w : List α) : List α :=
  w.drop (w.length - k)

/-- The set `F_k(w)` of contiguous factors of length `k` of a word `w`. -/
def wordFactors {α : Type*} (k : ℕ) (w : List α) : Set (List α) :=
  { f | f.length = k ∧ f <:+: w }

theorem wordPrefix_eq_take {α : Type*} (k : ℕ) (w : List α) : wordPrefix k w = w.take k := by
  rfl

theorem wordSuffix_eq_drop {α : Type*} (k : ℕ) (w : List α) :
    wordSuffix k w = w.drop (w.length - k) := by
  rfl

@[simp]
theorem wordPrefix_zero {α : Type*} (w : List α) : wordPrefix 0 w = [] := by
  exact List.take_zero

@[simp]
theorem wordSuffix_zero {α : Type*} (w : List α) : wordSuffix 0 w = [] := by
  simp [wordSuffix]

theorem wordPrefix_eq_self {α : Type*} {k : ℕ} {w : List α} (h : w.length ≤ k) :
    wordPrefix k w = w := by
  exact List.take_of_length_le h

theorem wordSuffix_eq_self {α : Type*} {k : ℕ} {w : List α} (h : w.length ≤ k) :
    wordSuffix k w = w := by
  simp [wordSuffix, Nat.sub_eq_zero_of_le h]

theorem mem_wordFactors_iff {α : Type*} {k : ℕ} {w f : List α} :
    f ∈ wordFactors k w ↔ f.length = k ∧ f <:+: w := by
  rfl

theorem wordFactors_eq_empty_of_lt {α : Type*} {k : ℕ} {w : List α} (h : w.length < k) :
    wordFactors k w = ∅ := by
  ext f
  simp only [mem_wordFactors_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hlen hinfix
  have := hinfix.length_le
  omega

theorem wordFactors_nonempty_of_le {α : Type*} {k : ℕ} {w : List α} (h : k ≤ w.length) :
    (wordFactors k w).Nonempty :=
  ⟨w.take k, List.length_take_of_le h, (List.take_prefix k w).isInfix⟩

/-- Two nonempty words `u, v` are `k`-locally equivalent if they share the same prefix of length
`k - 1`, suffix of length `k - 1`, and set of factors of length `k`. -/
def LocallyEquiv {α : Type*} (k : ℕ) (u v : List α) : Prop :=
  wordPrefix (k - 1) u = wordPrefix (k - 1) v ∧
  wordSuffix (k - 1) u = wordSuffix (k - 1) v ∧
  wordFactors k u = wordFactors k v

theorem locallyEquiv_iff {α : Type*} {k : ℕ} {u v : List α} :
    LocallyEquiv k u v ↔
      wordPrefix (k - 1) u = wordPrefix (k - 1) v ∧
      wordSuffix (k - 1) u = wordSuffix (k - 1) v ∧
      wordFactors k u = wordFactors k v := by
  rfl

theorem locallyEquiv_refl {α : Type*} (k : ℕ) (u : List α) : LocallyEquiv k u u := by
  exact ⟨rfl, rfl, rfl⟩

theorem locallyEquiv_symm {α : Type*} {k : ℕ} {u v : List α} (h : LocallyEquiv k u v) :
    LocallyEquiv k v u := by
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem locallyEquiv_trans {α : Type*} {k : ℕ} {u v w : List α}
    (h1 : LocallyEquiv k u v) (h2 : LocallyEquiv k v w) : LocallyEquiv k u w := by
  exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem locallyEquiv_eq_of_lt {α : Type*} {k : ℕ} {u v : List α}
    (h : LocallyEquiv k u v) (hu : u.length < k) : u = v := by
  have hv : v.length < k := by
    by_contra hge
    push Not at hge
    have hne := wordFactors_nonempty_of_le hge
    rw [← h.2.2, wordFactors_eq_empty_of_lt hu] at hne
    exact Set.not_nonempty_empty hne
  have h1 := h.1
  rw [wordPrefix_eq_self (by omega), wordPrefix_eq_self (by omega)] at h1
  exact h1

/-- `LocallyEquiv` is monotone: `k₂`-local equivalence implies `k₁`-local equivalence for
`1 ≤ k₁ ≤ k₂`. -/
theorem locallyEquiv_of_le {α : Type*} {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂)
    {u v : List α} (h : LocallyEquiv k₂ u v) : LocallyEquiv k₁ u v := by
  by_cases hu : u.length < k₂
  · rw [locallyEquiv_eq_of_lt h hu]
    exact locallyEquiv_refl k₁ v
  · push Not at hu
    have hv : k₂ ≤ v.length := by
      by_contra hlt
      push Not at hlt
      have hne := wordFactors_nonempty_of_le hu
      rw [h.2.2, wordFactors_eq_empty_of_lt hlt] at hne
      exact Set.not_nonempty_empty hne
    refine ⟨?_, ?_, ?_⟩
    · have h1 := congrArg (List.take (k₁ - 1)) h.1
      simpa [wordPrefix, List.take_take, Nat.min_eq_left (by omega : k₁ - 1 ≤ k₂ - 1)] using h1
    · have h2 := congrArg (fun l : List α => l.drop (l.length - (k₁ - 1))) h.2.1
      simp only [wordSuffix, List.drop_drop] at h2 ⊢
      have hsu : u.length - (k₂ - 1) + ((u.drop (u.length - (k₂ - 1))).length - (k₁ - 1)) =
          u.length - (k₁ - 1) := by
        simp only [List.length_drop]; omega
      have hsv : v.length - (k₂ - 1) + ((v.drop (v.length - (k₂ - 1))).length - (k₁ - 1)) =
          v.length - (k₁ - 1) := by
        simp only [List.length_drop]; omega
      rwa [hsu, hsv] at h2
    · ext f
      simp only [mem_wordFactors_iff]
      constructor
      · rintro ⟨hlen, l₁, l₂, heq⟩
        have hlen_sum : l₁.length + f.length + l₂.length = u.length := by
          rw [← heq]; simp only [List.length_append]
        have hsub : ∃ g, g.length = k₂ ∧ f <:+: g ∧ g <:+: u := by
          let a := min l₁.length (k₂ - k₁)
          let b := k₂ - k₁ - a
          let pre := l₁.drop (l₁.length - a)
          let suf := l₂.take b
          refine ⟨pre ++ f ++ suf, ?_, ⟨pre, suf, rfl⟩, ?_⟩
          · simp only [pre, suf, List.length_append, List.length_drop, List.length_take]
            omega
          · refine ⟨l₁.take (l₁.length - a), l₂.drop b, ?_⟩
            have hl₁ : l₁.take (l₁.length - a) ++ pre = l₁ := List.take_append_drop _ _
            have hl₂ : suf ++ l₂.drop b = l₂ := List.take_append_drop _ _
            calc
              l₁.take (l₁.length - a) ++ (pre ++ f ++ suf) ++ l₂.drop b
                  = (l₁.take (l₁.length - a) ++ pre) ++ f ++ (suf ++ l₂.drop b) := by
                    simp [List.append_assoc]
              _ = l₁ ++ f ++ l₂ := by rw [hl₁, hl₂]
              _ = u := heq
        obtain ⟨g, hglen, hfg, hgu⟩ := hsub
        have hgv : g ∈ wordFactors k₂ v := by
          rw [← h.2.2]
          exact ⟨hglen, hgu⟩
        exact ⟨hlen, hfg.trans hgv.2⟩
      · rintro ⟨hlen, l₁, l₂, heq⟩
        have hlen_sum : l₁.length + f.length + l₂.length = v.length := by
          rw [← heq]; simp only [List.length_append]
        have hsub : ∃ g, g.length = k₂ ∧ f <:+: g ∧ g <:+: v := by
          let a := min l₁.length (k₂ - k₁)
          let b := k₂ - k₁ - a
          let pre := l₁.drop (l₁.length - a)
          let suf := l₂.take b
          refine ⟨pre ++ f ++ suf, ?_, ⟨pre, suf, rfl⟩, ?_⟩
          · simp only [pre, suf, List.length_append, List.length_drop, List.length_take]
            omega
          · refine ⟨l₁.take (l₁.length - a), l₂.drop b, ?_⟩
            have hl₁ : l₁.take (l₁.length - a) ++ pre = l₁ := List.take_append_drop _ _
            have hl₂ : suf ++ l₂.drop b = l₂ := List.take_append_drop _ _
            calc
              l₁.take (l₁.length - a) ++ (pre ++ f ++ suf) ++ l₂.drop b
                  = (l₁.take (l₁.length - a) ++ pre) ++ f ++ (suf ++ l₂.drop b) := by
                    simp [List.append_assoc]
              _ = l₁ ++ f ++ l₂ := by rw [hl₁, hl₂]
              _ = v := heq
        obtain ⟨g, hglen, hfg, hgv⟩ := hsub
        have hgu : g ∈ wordFactors k₂ u := by
          rw [h.2.2]
          exact ⟨hglen, hgv⟩
        exact ⟨hlen, hfg.trans hgu.2⟩

private theorem wordFactors_append_left {α : Type*} {k : ℕ} (hk : 1 ≤ k) (a b : List α) :
    wordFactors k (a ++ b) = wordFactors k (a ++ b.take (k - 1)) ∪ wordFactors k b := by
  ext f
  simp only [Set.mem_union, mem_wordFactors_iff]
  constructor
  · rintro ⟨hlen, l₁, l₂, heq⟩
    by_cases h1 : a.length ≤ l₁.length
    · right
      refine ⟨hlen, l₁.drop a.length, l₂, ?_⟩
      have hdrop := congrArg (List.drop a.length) heq
      rw [List.drop_left, List.append_assoc, List.drop_append_of_le_length h1,
        ← List.append_assoc] at hdrop
      exact hdrop
    · left
      push Not at h1
      refine ⟨hlen, l₁, (a ++ b.take (k - 1)).drop (l₁.length + k), ?_⟩
      have htake_eq : (a ++ b).take (l₁.length + k) = l₁ ++ f := by
        rw [← heq, List.take_left' (by simp [hlen])]
      have htake_ab : (a ++ b.take (k - 1)).take (l₁.length + k) =
          (a ++ b).take (l₁.length + k) := by
        rw [List.take_append, List.take_append, List.take_take,
          Nat.min_eq_left (by omega : l₁.length + k - a.length ≤ k - 1)]
      rw [← htake_eq, ← htake_ab, List.take_append_drop]
  · rintro (⟨hlen, hf⟩ | ⟨hlen, hf⟩)
    · refine ⟨hlen, hf.trans ?_⟩
      exact ⟨[], b.drop (k - 1), by simp [List.append_assoc, List.take_append_drop]⟩
    · exact ⟨hlen, hf.trans (List.suffix_append a b).isInfix⟩

private theorem wordFactors_append_right {α : Type*} {k : ℕ} (hk : 1 ≤ k) (a b : List α)
    (ha : k ≤ a.length) :
    wordFactors k (a ++ b) =
      wordFactors k a ∪ wordFactors k (a.drop (a.length - (k - 1)) ++ b) := by
  ext f
  simp only [Set.mem_union, mem_wordFactors_iff]
  constructor
  · rintro ⟨hlen, l₁, l₂, heq⟩
    by_cases h1 : l₁.length + k ≤ a.length
    · left
      refine ⟨hlen, l₁, (a.drop (l₁.length + k)), ?_⟩
      have htake : (a ++ b).take (l₁.length + k) = l₁ ++ f := by
        rw [← heq, List.take_left' (by simp [hlen])]
      rw [List.take_append_of_le_length h1] at htake
      rw [← htake, List.take_append_drop]
    · right
      push Not at h1
      have hge : a.length - (k - 1) ≤ l₁.length := by omega
      refine ⟨hlen, l₁.drop (a.length - (k - 1)), l₂, ?_⟩
      have hdrop := congrArg (List.drop (a.length - (k - 1))) heq
      rw [List.drop_append_of_le_length (Nat.sub_le _ _), List.append_assoc,
        List.drop_append_of_le_length hge, ← List.append_assoc] at hdrop
      exact hdrop
  · rintro (⟨hlen, hf⟩ | ⟨hlen, hf⟩)
    · exact ⟨hlen, hf.trans (List.prefix_append a b).isInfix⟩
    · refine ⟨hlen, hf.trans ?_⟩
      refine ⟨a.take (a.length - (k - 1)), [], ?_⟩
      rw [List.append_nil, ← List.append_assoc, List.take_append_drop]

/-- `LocallyEquiv k` is a two-sided congruence on words (for `k ≥ 1`). -/
theorem locallyEquiv_congr_append {α : Type*} {k : ℕ} (hk : 1 ≤ k)
    {u v : List α} (h : LocallyEquiv k u v) (x y : List α) :
    LocallyEquiv k (x ++ u ++ y) (x ++ v ++ y) := by
  by_cases hu : u.length < k
  · rw [locallyEquiv_eq_of_lt h hu]
    exact locallyEquiv_refl k _
  · push Not at hu
    have hv : k ≤ v.length := by
      by_contra hlt
      push Not at hlt
      have hne := wordFactors_nonempty_of_le hu
      rw [h.2.2, wordFactors_eq_empty_of_lt hlt] at hne
      exact Set.not_nonempty_empty hne
    refine ⟨?_, ?_, ?_⟩
    · simp only [wordPrefix, List.append_assoc, List.take_append]
      congr 1
      have hsub1 : k - 1 - x.length - u.length = 0 := by omega
      have hsub2 : k - 1 - x.length - v.length = 0 := by omega
      rw [hsub1, hsub2, List.take_zero, List.append_nil, List.append_nil]
      have h1 := congrArg (List.take (k - 1 - x.length)) h.1
      simpa [wordPrefix, List.take_take, Nat.min_eq_left (Nat.sub_le (k - 1) x.length)] using h1
    · simp only [wordSuffix, List.length_append]
      by_cases hy : k - 1 ≤ y.length
      · rw [List.drop_append (l₁ := x ++ u) (l₂ := y),
          List.drop_append (l₁ := x ++ v) (l₂ := y)]
        have hxu : (x ++ u).length ≤ x.length + u.length + y.length - (k - 1) := by
          simp only [List.length_append]; omega
        have hxv : (x ++ v).length ≤ x.length + v.length + y.length - (k - 1) := by
          simp only [List.length_append]; omega
        rw [List.drop_eq_nil_of_le hxu, List.drop_eq_nil_of_le hxv,
          List.nil_append, List.nil_append]
        congr 1
        simp only [List.length_append]
        omega
      · push Not at hy
        rw [List.drop_append (l₁ := x ++ u) (l₂ := y),
          List.drop_append (l₁ := x ++ v) (l₂ := y)]
        have heq1 : x.length + u.length + y.length - (k - 1) - (x ++ u).length = 0 := by
          simp only [List.length_append]; omega
        have heq2 : x.length + v.length + y.length - (k - 1) - (x ++ v).length = 0 := by
          simp only [List.length_append]; omega
        rw [heq1, heq2, List.drop_zero]
        congr 1
        rw [List.drop_append (l₁ := x) (l₂ := u), List.drop_append (l₁ := x) (l₂ := v)]
        have hle1 : x.length ≤ x.length + u.length + y.length - (k - 1) := by omega
        have hle2 : x.length ≤ x.length + v.length + y.length - (k - 1) := by omega
        rw [List.drop_eq_nil_of_le hle1, List.drop_eq_nil_of_le hle2,
          List.nil_append, List.nil_append]
        have h2 := congrArg (fun l : List α => l.drop (l.length - (k - 1 - y.length))) h.2.1
        simp only [wordSuffix, List.drop_drop, List.length_drop] at h2
        have hsu : u.length - (k - 1) + (u.length - (u.length - (k - 1)) - (k - 1 - y.length)) =
            x.length + u.length + y.length - (k - 1) - x.length := by omega
        have hsv : v.length - (k - 1) + (v.length - (v.length - (k - 1)) - (k - 1 - y.length)) =
            x.length + v.length + y.length - (k - 1) - x.length := by omega
        rwa [hsu, hsv] at h2
    · rw [List.append_assoc, List.append_assoc,
        wordFactors_append_left hk x (u ++ y),
        wordFactors_append_left hk x (v ++ y),
        List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
        wordFactors_append_right hk u y hu, wordFactors_append_right hk v y hv]
      have hpref : u.take (k - 1) = v.take (k - 1) := h.1
      have hsuf : u.drop (u.length - (k - 1)) = v.drop (v.length - (k - 1)) := h.2.1
      rw [hpref, hsuf, h.2.2]

/-! ## `k`-Testable Languages and Semigroups -/

/-- A language `L` over `α` is `k`-testable (`k ≥ 1`) if for all nonempty words `u, v ∈ α⁺`
sharing the same `(k - 1)`-prefix, `(k - 1)`-suffix, and `k`-factor set, `u ∈ L ↔ v ∈ L`. -/
def IsKTestableLanguage {α : Type*} (k : ℕ) (L : Language α) : Prop :=
  1 ≤ k ∧ ∀ u v : FreeSemigroup α,
    LocallyEquiv k (freeWordToList u) (freeWordToList v) →
      (freeWordToList u ∈ L ↔ freeWordToList v ∈ L)

theorem isKTestableLanguage_iff {α : Type*} {k : ℕ} {L : Language α} :
    IsKTestableLanguage k L ↔
      1 ≤ k ∧ ∀ u v : FreeSemigroup α,
        LocallyEquiv k (freeWordToList u) (freeWordToList v) →
          (freeWordToList u ∈ L ↔ freeWordToList v ∈ L) := by
  rfl

/-- A language is locally testable if it is `k`-testable for some positive integer `k`. -/
def IsLocallyTestableLanguage {α : Type*} (L : Language α) : Prop :=
  ∃ k, IsKTestableLanguage k L

theorem isLocallyTestableLanguage_iff {α : Type*} {L : Language α} :
    IsLocallyTestableLanguage L ↔ ∃ k, IsKTestableLanguage k L := by
  rfl

theorem IsKTestableLanguage.mono {α : Type*} {k₁ k₂ : ℕ} {L : Language α}
    (h : IsKTestableLanguage k₁ L) (hle : k₁ ≤ k₂) : IsKTestableLanguage k₂ L := by
  exact ⟨le_trans h.1 hle, fun u v heq => h.2 u v (locallyEquiv_of_le h.1 hle heq)⟩

/-- A semigroup `S` is `k`-testable (`k ≥ 1`) if there is an alphabet `α` and a surjective
semigroup morphism `φ : α⁺ →ₙ* S` identifying any two words in `α⁺` with the same `(k - 1)`-prefix,
`(k - 1)`-suffix, and `k`-factor set. -/
def IsKTestableSemigroup (k : ℕ) (S : Type u) [Semigroup S] : Prop :=
  1 ≤ k ∧ ∃ (α : Type u) (φ : FreeSemigroup α →ₙ* S), Function.Surjective φ ∧
    ∀ u v : FreeSemigroup α,
      LocallyEquiv k (freeWordToList u) (freeWordToList v) → φ u = φ v

theorem isKTestableSemigroup_iff {k : ℕ} {S : Type u} [Semigroup S] :
    IsKTestableSemigroup k S ↔
      1 ≤ k ∧ ∃ (α : Type u) (φ : FreeSemigroup α →ₙ* S), Function.Surjective φ ∧
        ∀ u v : FreeSemigroup α,
          LocallyEquiv k (freeWordToList u) (freeWordToList v) → φ u = φ v := by
  rfl

/-- A semigroup is locally testable if it is `k`-testable for some `k ≥ 1`. -/
def IsLocallyTestableSemigroup (S : Type u) [Semigroup S] : Prop :=
  ∃ k, IsKTestableSemigroup k S

theorem isLocallyTestableSemigroup_iff {S : Type u} [Semigroup S] :
    IsLocallyTestableSemigroup S ↔ ∃ k, IsKTestableSemigroup k S := by
  rfl

theorem IsKTestableSemigroup.mono {k₁ k₂ : ℕ} {S : Type u} [Semigroup S]
    (h : IsKTestableSemigroup k₁ S) (hle : k₁ ≤ k₂) : IsKTestableSemigroup k₂ S := by
  rcases h with ⟨hk₁, α, φ, hsurj, hloc⟩
  exact ⟨le_trans hk₁ hle, α, φ, hsurj, fun u v heq => hloc u v (locallyEquiv_of_le hk₁ hle heq)⟩

/-! ## Trahtman's Identities `α_r` and `β` -/

/-- Positive semigroup power `powSucc x n = x^{n+1}`. -/
def powSucc {S : Type*} [Semigroup S] (x : S) : ℕ → S
  | 0 => x
  | n + 1 => powSucc x n * x

@[simp]
theorem powSucc_zero {S : Type*} [Semigroup S] (x : S) : powSucc x 0 = x := by
  rfl

@[simp]
theorem powSucc_succ {S : Type*} [Semigroup S] (x : S) (n : ℕ) :
    powSucc x (n + 1) = powSucc x n * x := by
  rfl

theorem powSucc_add {S : Type*} [Semigroup S] (x : S) (m n : ℕ) :
    powSucc x m * powSucc x n = powSucc x (m + n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [powSucc_succ, ← mul_assoc, ih]
    rfl

theorem map_powSucc {S T : Type*} [Semigroup S] [Semigroup T] (f : S →ₙ* T) (x : S) (n : ℕ) :
    f (powSucc x n) = powSucc (f x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [powSucc_succ, map_mul, ih]

/-- Left-associated multiplication of an element `x` by a list `l` of elements of a semigroup. -/
def mulList {S : Type*} [Semigroup S] (x : S) (l : List S) : S :=
  l.foldl (· * ·) x

@[simp]
theorem mulList_nil {S : Type*} [Semigroup S] (x : S) : mulList x [] = x := by
  rfl

@[simp]
theorem mulList_cons {S : Type*} [Semigroup S] (x a : S) (l : List S) :
    mulList x (a :: l) = mulList (x * a) l := by
  rfl

theorem mulList_append {S : Type*} [Semigroup S] (x : S) (l₁ l₂ : List S) :
    mulList x (l₁ ++ l₂) = mulList (mulList x l₁) l₂ := by
  exact List.foldl_append

theorem mul_mulList {S : Type*} [Semigroup S] (a b : S) (l : List S) :
    a * mulList b l = mulList (a * b) l := by
  induction l generalizing a b with
  | nil => rfl
  | cons c l ih =>
    simp only [mulList_cons]
    rw [ih a (b * c), mul_assoc]

theorem map_mulList {S T : Type*} [Semigroup S] [Semigroup T] (f : S →ₙ* T) (x : S) (l : List S) :
    f (mulList x l) = mulList (f x) (l.map f) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp [mulList_cons, map_mul, ih]

/-- Product of a nonempty list of elements in a semigroup. -/
def listProd {S : Type*} [Semigroup S] : (l : List S) → l ≠ [] → S
  | a :: l, _ => mulList a l
  | [], h => absurd rfl h

@[simp]
theorem listProd_singleton {S : Type*} [Semigroup S] (a : S) :
    listProd [a] (List.cons_ne_nil _ _) = a := by
  rfl

theorem listProd_cons_eq_mulList {S : Type*} [Semigroup S] (a : S) (l : List S) :
    listProd (a :: l) (List.cons_ne_nil _ _) = mulList a l := by
  rfl

theorem listProd_cons_cons {S : Type*} [Semigroup S] (a b : S) (l : List S) :
    listProd (a :: b :: l) (List.cons_ne_nil _ _) =
      a * listProd (b :: l) (List.cons_ne_nil _ _) := by
  simp [listProd, mulList_cons, mul_mulList]

theorem listProd_append {S : Type*} [Semigroup S] (l₁ l₂ : List S) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    listProd (l₁ ++ l₂) (List.append_ne_nil_of_left_ne_nil h₁ l₂) =
      listProd l₁ h₁ * listProd l₂ h₂ := by
  cases l₁ with
  | nil => exact absurd rfl h₁
  | cons a t₁ =>
    cases l₂ with
    | nil => exact absurd rfl h₂
    | cons b t₂ =>
      simp only [List.cons_append, listProd, mulList_append, mulList_cons, mul_mulList]

theorem mulList_eq_mul_listProd {S : Type*} [Semigroup S] (x : S) (l : List S) (hl : l ≠ []) :
    mulList x l = x * listProd l hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => simp [listProd, mulList_cons, mul_mulList]

theorem map_listProd {S T : Type*} [Semigroup S] [Semigroup T] (f : S →ₙ* T)
    (l : List S) (hl : l ≠ []) :
    f (listProd l hl) = listProd (l.map f) (by simpa using hl) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    change f (mulList a t) = mulList (f a) (t.map f)
    exact map_mulList f a t

theorem listProd_congr {S : Type*} [Semigroup S] {l₁ l₂ : List S} (h : l₁ = l₂)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : listProd l₁ h₁ = listProd l₂ h₂ := by
  subst h; rfl

/-- Membership in the ideal power `S^m`: elements expressible as a product of at least `m`
elements of `S`. -/
def InSemigroupPower (S : Type*) [Semigroup S] (m : ℕ) (x : S) : Prop :=
  ∃ (l : List S) (hl : l ≠ []), m ≤ l.length ∧ listProd l hl = x

theorem inSemigroupPower_iff {S : Type*} [Semigroup S] {m : ℕ} {x : S} :
    InSemigroupPower S m x ↔ ∃ (l : List S) (hl : l ≠ []), m ≤ l.length ∧ listProd l hl = x := by
  rfl

theorem inSemigroupPower_iff_exact {S : Type*} [Semigroup S] {m : ℕ} (hm : 1 ≤ m) {x : S} :
    InSemigroupPower S m x ↔ ∃ (l : List S) (hl : l ≠ []), l.length = m ∧ listProd l hl = x := by
  constructor
  · rintro ⟨l, hl, hlen, rfl⟩
    have hdrop_ne : l.drop (m - 1) ≠ [] := by
      intro hd
      have := congrArg List.length hd
      simp only [List.length_drop, List.length_nil] at this
      omega
    refine ⟨l.take (m - 1) ++ [listProd (l.drop (m - 1)) hdrop_ne], by simp, ?_, ?_⟩
    · simp only [List.length_append, List.length_take, List.length_singleton]
      omega
    · by_cases htake_nil : l.take (m - 1) = []
      · have hm1 : m - 1 = 0 := by
          have := congrArg List.length htake_nil
          simp only [List.length_take, List.length_nil] at this
          omega
        have heq_list : l.take (m - 1) ++ [listProd (l.drop (m - 1)) hdrop_ne] =
            [listProd (l.drop (m - 1)) hdrop_ne] := by rw [htake_nil, List.nil_append]
        rw [listProd_congr heq_list _ (List.cons_ne_nil _ _), listProd_singleton]
        exact listProd_congr (by simp [hm1]) hdrop_ne hl
      · rw [listProd_append _ _ htake_nil (List.cons_ne_nil _ _), listProd_singleton,
          ← listProd_append _ _ htake_nil hdrop_ne]
        exact listProd_congr (List.take_append_drop _ _) _ hl
  · rintro ⟨l, hl, hlen, hprod⟩
    exact ⟨l, hl, le_of_eq hlen.symm, hprod⟩

/-- Identity `α_r` for `k`-testability (equation `(1)` of Trahtman):
`(x₁ ⋯ x_r)^{m+1} x₁ ⋯ x_p = (x₁ ⋯ x_r)^{m+2} x₁ ⋯ x_p`, where `p = (k - 1) % r` and
`m = (k - 1) / r`. -/
def SatisfiesAlpha (k r : ℕ) (S : Type*) [Semigroup S] : Prop :=
  ∀ (xs : List S) (hxs : xs ≠ []), xs.length = r →
    let w := listProd xs hxs
    let m := (k - 1) / r
    let p := (k - 1) % r
    mulList (powSucc w m) (xs.take p) = mulList (powSucc w (m + 1)) (xs.take p)

theorem satisfiesAlpha_iff {k r : ℕ} {S : Type*} [Semigroup S] :
    SatisfiesAlpha k r S ↔
      ∀ (xs : List S) (hxs : xs ≠ []), xs.length = r →
        let w := listProd xs hxs
        let m := (k - 1) / r
        let p := (k - 1) % r
        mulList (powSucc w m) (xs.take p) = mulList (powSucc w (m + 1)) (xs.take p) := by
  rfl

/-- All identities `α_r` for `1 ≤ r ≤ k`. -/
def SatisfiesAlphaAll (k : ℕ) (S : Type*) [Semigroup S] : Prop :=
  ∀ r, 1 ≤ r → r ≤ k → SatisfiesAlpha k r S

theorem satisfiesAlphaAll_iff {k : ℕ} {S : Type*} [Semigroup S] :
    SatisfiesAlphaAll k S ↔ ∀ r, 1 ≤ r → r ≤ k → SatisfiesAlpha k r S := by
  rfl

/-- Helper evaluating `x y x z x` when `xs` is nonempty with product `x`, and `y * z` when
`xs = []` (the `k = 1` case of identity `β`). -/
def betaTerm {S : Type*} [Semigroup S] : List S → S → S → S
  | [], y, z => y * z
  | a :: as, y, z =>
    let x := mulList a as
    x * y * x * z * x

@[simp]
theorem betaTerm_nil {S : Type*} [Semigroup S] (y z : S) : betaTerm [] y z = y * z := by
  rfl

@[simp]
theorem betaTerm_cons {S : Type*} [Semigroup S] (a : S) (as : List S) (y z : S) :
    betaTerm (a :: as) y z = mulList a as * y * mulList a as * z * mulList a as := by
  rfl

/-- Identity `β` for `k`-testability (equation `(2)` of Trahtman):
`x₁ ⋯ x_{k-1} y x₁ ⋯ x_{k-1} z x₁ ⋯ x_{k-1} = x₁ ⋯ x_{k-1} z x₁ ⋯ x_{k-1} y x₁ ⋯ x_{k-1}`
(for `k = 1`, commutativity `y * z = z * y`). -/
def SatisfiesBeta (k : ℕ) (S : Type*) [Semigroup S] : Prop :=
  ∀ (xs : List S), xs.length = k - 1 → ∀ y z : S, betaTerm xs y z = betaTerm xs z y

theorem satisfiesBeta_iff {k : ℕ} {S : Type*} [Semigroup S] :
    SatisfiesBeta k S ↔
      ∀ (xs : List S), xs.length = k - 1 → ∀ y z : S, betaTerm xs y z = betaTerm xs z y := by
  rfl

/-- Helper evaluating `x y x = x y x y x` for `k ≥ 2`, or `y = y * y` for `k = 1`.
This is the `α_k` identity used as a hypothesis in Lemmas 3.7, 3.8, and 4.1. -/
def SatisfiesXYX (k : ℕ) (S : Type*) [Semigroup S] : Prop :=
  match k with
  | 0 => True
  | 1 => ∀ y : S, y = y * y
  | k' + 2 => ∀ x : S, InSemigroupPower S (k' + 1) x → ∀ y : S, x * y * x = x * y * x * y * x

theorem satisfiesXYX_one_iff {S : Type*} [Semigroup S] :
    SatisfiesXYX 1 S ↔ ∀ y : S, y = y * y := by
  rfl

theorem satisfiesXYX_add_two_iff {k' : ℕ} {S : Type*} [Semigroup S] :
    SatisfiesXYX (k' + 2) S ↔
      ∀ x : S, InSemigroupPower S (k' + 1) x → ∀ y : S, x * y * x = x * y * x * y * x := by
  rfl

theorem satisfiesXYX_of_satisfiesAlpha {k : ℕ} (hk : 1 ≤ k) {S : Type*} [Semigroup S]
    (h : SatisfiesAlpha k k S) : SatisfiesXYX k S := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      intro y
      have h1 := h [y] (List.cons_ne_nil _ _) rfl
      simpa [powSucc, mulList] using h1
    | succ k'' =>
      intro x hx y
      obtain ⟨l, hl, hlen, rfl⟩ := (inSemigroupPower_iff_exact (by omega)).mp hx
      have hxs_ne : l ++ [y] ≠ [] := by simp
      have hxs_len : (l ++ [y]).length = k'' + 2 := by simp [hlen]
      have hα := h (l ++ [y]) hxs_ne hxs_len
      have hdiv : (k'' + 1) / (k'' + 2) = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : (k'' + 1) % (k'' + 2) = k'' + 1 := Nat.mod_eq_of_lt (by omega)
      have htake : (l ++ [y]).take (k'' + 1) = l := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      simp only [Nat.add_sub_cancel, hdiv, hmod, htake, powSucc] at hα
      rw [listProd_append l [y] hl (List.cons_ne_nil _ _), listProd_singleton,
        mulList_eq_mul_listProd _ l hl, mulList_eq_mul_listProd _ l hl] at hα
      simpa [mul_assoc] using hα

theorem satisfiesBeta_iff_xyxzx {k : ℕ} (hk : 2 ≤ k) {S : Type*} [Semigroup S] :
    SatisfiesBeta k S ↔
      ∀ x : S, InSemigroupPower S (k - 1) x → ∀ y z : S,
        x * y * x * z * x = x * z * x * y * x := by
  constructor
  · intro h x hx y z
    obtain ⟨l, hl, hlen, rfl⟩ := (inSemigroupPower_iff_exact (by omega)).mp hx
    cases l with
    | nil => exact absurd rfl hl
    | cons a as => exact h (a :: as) hlen y z
  · intro h xs hlen y z
    cases xs with
    | nil => simp at hlen; omega
    | cons a as =>
      exact h (mulList a as) ⟨a :: as, List.cons_ne_nil _ _, by omega, rfl⟩ y z

end Papers.arxiv_2011_06253
