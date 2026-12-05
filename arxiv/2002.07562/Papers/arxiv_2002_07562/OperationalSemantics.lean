module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rance Cleaveland, "Better Automata through
   Process Algebra", arXiv:2002.07562, https://arxiv.org/abs/2002.07562. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2002_07562.Automata

import Cslib.Computability.Languages.KleeneAlgorithm

/-!
# Structural Operational Semantics for Regular Expressions and Kleene's Theorem
(`arXiv:2002.07562`, Sections 3, 4.1–4.2, and Appendix A)

This module formalizes the small-step Structural Operational Semantics (SOS) for regular
expressions from Sections 4.1–4.2 and Appendix A of Rance Cleaveland, *Better Automata through
Process Algebra* (`arXiv:2002.07562`), together with the state-count bound, the NFA construction
$M_r$, its language equivalence $\mathcal{L}(r) = \mathcal{L}(M_r)$, and Kleene's Theorem
(Section 3).

## Main definitions

- `Papers.arxiv_2002_07562.AcceptsEmpty`: acceptance predicate $r \surd$
  (Definition 4.1, , Appendix A).
- `Papers.arxiv_2002_07562.Derives`: transition relation $r \xrightarrow{a} r'$
  (Definition 4.2, , Appendix A) and its `Cslib.LTS` view `regexLTS`.
- `Papers.arxiv_2002_07562.regexSize`: structural size $|r|$ of a regular expression
  (Definition 4.5).
- `Papers.arxiv_2002_07562.Reachable`, `Papers.arxiv_2002_07562.reachableSet`: reachability
  set $RS(r)$ (Definition 4.6).
- `Papers.arxiv_2002_07562.sosNFA`: the finite NFA $M_r$ on state space $RS(r)$
  (Definition 4.8, ).

## Main results

- `Papers.arxiv_2002_07562.acceptsEmpty_iff_nil_mem`: Lemma 4.3,
  $r \surd \iff \varepsilon \in \mathcal{L}(r)$.
- `Papers.arxiv_2002_07562.cons_mem_matches'_iff_exists_derives`: Lemma 4.4, $aw \in
  \mathcal{L}(r) \iff \exists r', r \xrightarrow{a} r'
  \land w \in \mathcal{L}(r')$.
- `Papers.arxiv_2002_07562.reachableSet_finite`,
  `Papers.arxiv_2002_07562.ncard_reachableSet_le`: Theorem 4.7,
  $|RS(r)| \le |r| + 1$.
- `Papers.arxiv_2002_07562.language_sosNFA`: Theorem 4.9 (`main.tex:613-615`),
  $\mathcal{L}(M_r) = \mathcal{L}(r)$.
- `Papers.arxiv_2002_07562.kleene_theorem`: Kleene's Theorem (Section 3, `main.tex:307-309`),
  combining the SOS NFA construction + subset construction with Kleene's algorithm in `Cslib`.
-/

public section

namespace Papers.arxiv_2002_07562

open Cslib.Automata Cslib.Automata.Acceptor
open scoped Computability

universe u v

/-! ### Section 4.1 & Appendix A: Acceptance Predicate $\surd$ and Transition Relation
$\xrightarrow{a}$ -/

/-- Acceptance predicate $r \surd$ on regular expressions (Definition 4.1, ,
`main.tex:359-368`, and Appendix A, `main.tex:847-862`). -/
inductive AcceptsEmpty {α : Type u} : RegularExpression α → Prop where
  /-- $\varepsilon \surd$. -/
  | epsilon : AcceptsEmpty 1
  /-- $r^* \surd$ for every regular expression $r$. -/
  | star (r : RegularExpression α) : AcceptsEmpty r.star
  /-- If $r_1 \surd$, then $(r_1 + r_2) \surd$. -/
  | plus_left {r₁ r₂ : RegularExpression α} : AcceptsEmpty r₁ → AcceptsEmpty (r₁ + r₂)
  /-- If $r_2 \surd$, then $(r_1 + r_2) \surd$. -/
  | plus_right {r₁ r₂ : RegularExpression α} : AcceptsEmpty r₂ → AcceptsEmpty (r₁ + r₂)
  /-- If $r_1 \surd$ and $r_2 \surd$, then $(r_1 \cdot r_2) \surd$. -/
  | comp {r₁ r₂ : RegularExpression α} :
      AcceptsEmpty r₁ → AcceptsEmpty r₂ → AcceptsEmpty (r₁ * r₂)

/-- $\emptyset$ does not satisfy $\surd$. -/
@[simp]
theorem not_acceptsEmpty_zero {α : Type u} : ¬AcceptsEmpty (0 : RegularExpression α) := by
  intro h
  cases h

/-- $\varepsilon$ satisfies $\surd$. -/
@[simp]
theorem acceptsEmpty_one {α : Type u} : AcceptsEmpty (1 : RegularExpression α) :=
  AcceptsEmpty.epsilon

/-- A single alphabet symbol $a$ does not satisfy $\surd$. -/
@[simp]
theorem not_acceptsEmpty_char {α : Type u} (a : α) : ¬AcceptsEmpty (.char a) := by
  intro h
  cases h

/-- Inversion characterization of $(r_1 + r_2) \surd$. -/
theorem acceptsEmpty_add_iff {α : Type u} {r₁ r₂ : RegularExpression α} :
    AcceptsEmpty (r₁ + r₂) ↔ AcceptsEmpty r₁ ∨ AcceptsEmpty r₂ := by
  constructor
  · intro h
    cases h with
    | plus_left h₁ => exact Or.inl h₁
    | plus_right h₂ => exact Or.inr h₂
  · rintro (h₁ | h₂)
    · exact AcceptsEmpty.plus_left h₁
    · exact AcceptsEmpty.plus_right h₂

/-- Inversion characterization of $(r_1 \cdot r_2) \surd$. -/
theorem acceptsEmpty_mul_iff {α : Type u} {r₁ r₂ : RegularExpression α} :
    AcceptsEmpty (r₁ * r₂) ↔ AcceptsEmpty r₁ ∧ AcceptsEmpty r₂ := by
  constructor
  · intro h
    cases h with
    | comp h₁ h₂ => exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact AcceptsEmpty.comp h₁ h₂

/-- Every Kleene star expression satisfies $\surd$. -/
@[simp]
theorem acceptsEmpty_star {α : Type u} (r : RegularExpression α) : AcceptsEmpty r.star :=
  AcceptsEmpty.star r

/-- `AcceptsEmpty` coincides with `Mathlib`'s boolean `RegularExpression.matchEpsilon`. -/
theorem acceptsEmpty_iff_matchEpsilon {α : Type u} (r : RegularExpression α) :
    AcceptsEmpty r ↔ r.matchEpsilon = true := by
  induction r with
  | zero =>
    simp only [RegularExpression.zero_def, not_acceptsEmpty_zero, RegularExpression.matchEpsilon,
      Bool.false_eq_true]
  | epsilon =>
    simp only [RegularExpression.one_def, acceptsEmpty_one, RegularExpression.matchEpsilon]
  | char a =>
    simp only [not_acceptsEmpty_char, RegularExpression.matchEpsilon, Bool.false_eq_true]
  | plus r₁ r₂ ih₁ ih₂ =>
    simp only [RegularExpression.plus_def, acceptsEmpty_add_iff, RegularExpression.matchEpsilon,
      Bool.or_eq_true, ih₁, ih₂]
  | comp r₁ r₂ ih₁ ih₂ =>
    simp only [RegularExpression.comp_def, acceptsEmpty_mul_iff, RegularExpression.matchEpsilon,
      Bool.and_eq_true, ih₁, ih₂]
  | star r' _ =>
    simp only [acceptsEmpty_star, RegularExpression.matchEpsilon]

/-- `AcceptsEmpty` is computable and decidable via `RegularExpression.matchEpsilon`. -/
instance instDecidablePredAcceptsEmpty {α : Type u} :
    DecidablePred (AcceptsEmpty (α := α)) :=
  fun r ↦ decidable_of_iff (r.matchEpsilon = true) (acceptsEmpty_iff_matchEpsilon r).symm

/-- Small-step SOS transition relation $r \xrightarrow{a} r'$ on regular expressions
(Definition 4.2, , `main.tex:382-392`, and Appendix A, `main.tex:864-880`).
-/
inductive Derives {α : Type u} :
    RegularExpression α → α → RegularExpression α → Prop where
  /-- $a \xrightarrow{a} \varepsilon$. -/
  | char (a : α) : Derives (.char a) a 1
  /-- If $r_1 \xrightarrow{a} r_1'$, then $r_1 + r_2 \xrightarrow{a} r_1'$. -/
  | plus_left {r₁ r₂ : RegularExpression α} {a : α} {r₁' : RegularExpression α} :
      Derives r₁ a r₁' → Derives (r₁ + r₂) a r₁'
  /-- If $r_2 \xrightarrow{a} r_2'$, then $r_1 + r_2 \xrightarrow{a} r_2'$. -/
  | plus_right {r₁ r₂ : RegularExpression α} {a : α} {r₂' : RegularExpression α} :
      Derives r₂ a r₂' → Derives (r₁ + r₂) a r₂'
  /-- If $r_1 \xrightarrow{a} r_1'$, then $r_1 \cdot r_2 \xrightarrow{a} r_1' \cdot r_2$. -/
  | comp_left {r₁ r₂ : RegularExpression α} {a : α} {r₁' : RegularExpression α} :
      Derives r₁ a r₁' → Derives (r₁ * r₂) a (r₁' * r₂)
  /-- If $r_1 \surd$ and $r_2 \xrightarrow{a} r_2'$, then $r_1 \cdot r_2 \xrightarrow{a} r_2'$. -/
  | comp_right {r₁ r₂ : RegularExpression α} {a : α} {r₂' : RegularExpression α} :
      AcceptsEmpty r₁ → Derives r₂ a r₂' → Derives (r₁ * r₂) a r₂'
  /-- If $r' \xrightarrow{a} r''$, then $(r')^* \xrightarrow{a} r'' \cdot (r')^*$. -/
  | star {r : RegularExpression α} {a : α} {r' : RegularExpression α} :
      Derives r a r' → Derives r.star a (r' * r.star)

/-- The labelled transition system on `RegularExpression α` generated by `Derives`. -/
def regexLTS (α : Type u) : Cslib.LTS (RegularExpression α) α where
  Tr := Derives

/-- Transitions in `regexLTS` are given by `Derives`. -/
theorem regexLTS_tr_iff {α : Type u} {r r' : RegularExpression α} {a : α} :
    (regexLTS α).Tr r a r' ↔ Derives r a r' := by
  exact Iff.rfl

/-- $\emptyset$ has no outgoing SOS transitions. -/
@[simp]
theorem not_derives_zero {α : Type u} (a : α) (r' : RegularExpression α) :
    ¬Derives (0 : RegularExpression α) a r' := by
  intro h
  cases h

/-- $\varepsilon$ has no outgoing SOS transitions. -/
@[simp]
theorem not_derives_one {α : Type u} (a : α) (r' : RegularExpression α) :
    ¬Derives (1 : RegularExpression α) a r' := by
  intro h
  cases h

/-- Inversion characterization of $a \xrightarrow{b} r'$. -/
theorem derives_char_iff {α : Type u} (a b : α) (r' : RegularExpression α) :
    Derives (.char a) b r' ↔ a = b ∧ r' = 1 := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact Derives.char a

/-- Inversion characterization of $(r_1 + r_2) \xrightarrow{a} r'$. -/
theorem derives_add_iff {α : Type u} {r₁ r₂ : RegularExpression α} {a : α}
    {r' : RegularExpression α} :
    Derives (r₁ + r₂) a r' ↔ Derives r₁ a r' ∨ Derives r₂ a r' := by
  constructor
  · intro h
    cases h with
    | plus_left h₁ => exact Or.inl h₁
    | plus_right h₂ => exact Or.inr h₂
  · rintro (h₁ | h₂)
    · exact Derives.plus_left h₁
    · exact Derives.plus_right h₂

/-- Inversion characterization of $(r_1 \cdot r_2) \xrightarrow{a} r'$. -/
theorem derives_mul_iff {α : Type u} {r₁ r₂ : RegularExpression α} {a : α}
    {r' : RegularExpression α} :
    Derives (r₁ * r₂) a r' ↔
      (∃ r₁', Derives r₁ a r₁' ∧ r' = r₁' * r₂) ∨ (AcceptsEmpty r₁ ∧ Derives r₂ a r') := by
  constructor
  · intro h
    cases h with
    | comp_left h₁ => exact Or.inl ⟨_, h₁, rfl⟩
    | comp_right h₁ h₂ => exact Or.inr ⟨h₁, h₂⟩
  · rintro (⟨r₁', h₁, rfl⟩ | ⟨h₁, h₂⟩)
    · exact Derives.comp_left h₁
    · exact Derives.comp_right h₁ h₂

/-- Inversion characterization of $r^* \xrightarrow{a} r'$. -/
theorem derives_star_iff {α : Type u} {r : RegularExpression α} {a : α}
    {r' : RegularExpression α} :
    Derives r.star a r' ↔ ∃ r'', Derives r a r'' ∧ r' = r'' * r.star := by
  constructor
  · intro h
    cases h with
    | star h' => exact ⟨_, h', rfl⟩
  · rintro ⟨r'', h', rfl⟩
    exact Derives.star h'

/-- Lemma 4.3 (, `main.tex:421-424`): for every regular expression $r$,
$r \surd$ holds if and only if $\varepsilon \in \mathcal{L}(r)$. -/
theorem acceptsEmpty_iff_nil_mem {α : Type u} (r : RegularExpression α) :
    AcceptsEmpty r ↔ [] ∈ r.matches' := by
  induction r with
  | zero =>
    simp only [RegularExpression.zero_def, not_acceptsEmpty_zero, RegularExpression.matches'_zero,
      Language.notMem_zero]
  | epsilon =>
    simp only [RegularExpression.one_def, acceptsEmpty_one, RegularExpression.matches'_epsilon,
      Language.mem_one]
  | char a =>
    simp only [not_acceptsEmpty_char, RegularExpression.matches'_char, Language.mem_singleton,
      reduceCtorEq]
  | plus r₁ r₂ ih₁ ih₂ =>
    simp only [RegularExpression.plus_def, acceptsEmpty_add_iff, RegularExpression.matches'_add,
      Language.mem_add, ih₁, ih₂]
  | comp r₁ r₂ ih₁ ih₂ =>
    rw [RegularExpression.comp_def, acceptsEmpty_mul_iff, RegularExpression.matches'_mul,
      Language.mem_mul, ih₁, ih₂]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨[], h₁, [], h₂, rfl⟩
    · rintro ⟨w₁, h₁, w₂, h₂, hcat⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hcat
      exact ⟨h₁, h₂⟩
  | star r' _ =>
    simp only [acceptsEmpty_star, RegularExpression.matches'_star, Language.nil_mem_kstar]

/-- Lemma 4.4 (, `main.tex:449-454`): for every regular expression $r$,
symbol $a \in \Sigma$, and word $w \in \Sigma^*$, $a w \in \mathcal{L}(r)$ if and only if there
exists $r' \in \mathcal{R}(\Sigma)$ such that $r \xrightarrow{a} r'$ and
$w \in \mathcal{L}(r')$. -/
theorem cons_mem_matches'_iff_exists_derives {α : Type u} (r : RegularExpression α)
    (a : α) (w : List α) :
    a :: w ∈ r.matches' ↔ ∃ r', Derives r a r' ∧ w ∈ r'.matches' := by
  induction r generalizing w with
  | zero =>
    simp only [RegularExpression.zero_def, RegularExpression.matches'_zero, Language.notMem_zero,
      not_derives_zero, false_and, exists_false]
  | epsilon =>
    simp only [RegularExpression.one_def, RegularExpression.matches'_epsilon, Language.mem_one,
      List.cons_ne_nil, not_derives_one, false_and, exists_false]
  | char b =>
    simp only [RegularExpression.matches'_char, Language.mem_singleton, List.cons.injEq,
      derives_char_iff]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨1, ⟨rfl, rfl⟩, Language.nil_mem_one⟩
    · rintro ⟨r', ⟨rfl, rfl⟩, hw⟩
      rw [RegularExpression.matches'_epsilon, Language.mem_one] at hw
      exact ⟨rfl, hw⟩
  | plus r₁ r₂ ih₁ ih₂ =>
    simp only [RegularExpression.plus_def, RegularExpression.matches'_add, Language.mem_add,
      ih₁, ih₂, derives_add_iff, or_and_right, exists_or]
  | comp r₁ r₂ ih₁ ih₂ =>
    rw [RegularExpression.comp_def, RegularExpression.matches'_mul, Language.mem_mul]
    constructor
    · rintro ⟨w₁, hw₁, w₂, hw₂, hcat⟩
      cases w₁ with
      | nil =>
        simp only [List.nil_append] at hcat
        rw [hcat] at hw₂
        obtain ⟨r₂', hder, hw'⟩ := (ih₂ w).mp hw₂
        have heps : AcceptsEmpty r₁ := (acceptsEmpty_iff_nil_mem r₁).mpr hw₁
        exact ⟨r₂', Derives.comp_right heps hder, hw'⟩
      | cons b w₁' =>
        simp only [List.cons_append, List.cons.injEq] at hcat
        obtain ⟨rfl, rfl⟩ := hcat
        obtain ⟨r₁', hder, hw₁'⟩ := (ih₁ w₁').mp hw₁
        refine ⟨r₁' * r₂, Derives.comp_left hder, ?_⟩
        rw [RegularExpression.matches'_mul]
        exact Language.append_mem_mul hw₁' hw₂
    · rintro ⟨r', hder, hw'⟩
      rcases derives_mul_iff.mp hder with ⟨r₁', h₁, rfl⟩ | ⟨heps, h₂⟩
      · rw [RegularExpression.matches'_mul, Language.mem_mul] at hw'
        obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hw'
        exact ⟨a :: w₁, (ih₁ w₁).mpr ⟨r₁', h₁, hw₁⟩, w₂, hw₂, rfl⟩
      · exact ⟨[], (acceptsEmpty_iff_nil_mem r₁).mp heps, a :: w, (ih₂ w).mpr ⟨r', h₂, hw'⟩, rfl⟩
  | star r' ih =>
    rw [RegularExpression.matches'_star]
    constructor
    · intro h
      rw [Language.mem_kstar_iff_exists_nonempty] at h
      obtain ⟨S, hflat, hS⟩ := h
      cases S with
      | nil => cases hflat
      | cons w₁ S' =>
        have hw₁_info := hS w₁ List.mem_cons_self
        cases w₁ with
        | nil => exact absurd rfl hw₁_info.2
        | cons b w₁' =>
          simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hflat
          obtain ⟨rfl, rfl⟩ := hflat
          obtain ⟨r'', hder, hw₁'⟩ := (ih w₁').mp hw₁_info.1
          refine ⟨r'' * r'.star, Derives.star hder, ?_⟩
          rw [RegularExpression.matches'_mul, RegularExpression.matches'_star]
          refine Language.append_mem_mul hw₁' ?_
          exact Language.join_mem_kstar fun y hy ↦ (hS y (List.mem_cons_of_mem _ hy)).1
    · rintro ⟨r_next, hder, hw⟩
      obtain ⟨r'', hder', rfl⟩ := derives_star_iff.mp hder
      rw [RegularExpression.matches'_mul, RegularExpression.matches'_star, Language.mem_mul] at hw
      obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hw
      have haw₁ : a :: w₁ ∈ r'.matches' := (ih w₁).mpr ⟨r'', hder', hw₁⟩
      obtain ⟨S, rfl, hS⟩ := hw₂
      exact ⟨(a :: w₁) :: S, rfl, List.forall_mem_cons.mpr ⟨haw₁, hS⟩⟩

/-- Multistep trace characterization of $\mathcal{L}(r)$ (`main.tex:512-514`):
$w \in \mathcal{L}(r)$ iff there is a multistep SOS derivation from $r$ to some $r'$ with
$r' \surd$. -/
theorem mem_matches'_iff_exists_mTr_acceptsEmpty {α : Type u} (r : RegularExpression α)
    (w : List α) :
    w ∈ r.matches' ↔ ∃ r', (regexLTS α).MTr r w r' ∧ AcceptsEmpty r' := by
  induction w generalizing r with
  | nil =>
    simp only [Cslib.LTS.MTr.nil_iff, exists_eq_left', acceptsEmpty_iff_nil_mem]
  | cons a w' ih =>
    rw [cons_mem_matches'_iff_exists_derives]
    simp only [ih, Cslib.LTS.MTr.cons_iff]
    constructor
    · rintro ⟨r₁, hder, r', hmtr, hacc⟩
      exact ⟨r', ⟨r₁, hder, hmtr⟩, hacc⟩
    · rintro ⟨r', ⟨r₁, hder, hmtr⟩, hacc⟩
      exact ⟨r₁, hder, r', hmtr, hacc⟩

/-! ### Section 4.2: Size $|r|$, Reachability Set $RS(r)$, State Bound, and NFA $M_r$ -/

/-- Structural size $|r|$ of a regular expression $r \in \mathcal{R}(\Sigma)$
(Definition 4.5, `main.tex:530-547`). -/
def regexSize {α : Type u} : RegularExpression α → ℕ
  | 0 => 1
  | 1 => 1
  | .char _ => 1
  | .plus r₁ r₂ => regexSize r₁ + regexSize r₂ + 1
  | .comp r₁ r₂ => regexSize r₁ + regexSize r₂ + 1
  | .star r' => regexSize r' + 1

@[simp]
theorem regexSize_zero {α : Type u} : regexSize (0 : RegularExpression α) = 1 := by
  rfl

@[simp]
theorem regexSize_one {α : Type u} : regexSize (1 : RegularExpression α) = 1 := by
  rfl

@[simp]
theorem regexSize_char {α : Type u} (a : α) : regexSize (.char a) = 1 := by
  rfl

@[simp]
theorem regexSize_add {α : Type u} (r₁ r₂ : RegularExpression α) :
    regexSize (r₁ + r₂) = regexSize r₁ + regexSize r₂ + 1 := by
  rfl

@[simp]
theorem regexSize_mul {α : Type u} (r₁ r₂ : RegularExpression α) :
    regexSize (r₁ * r₂) = regexSize r₁ + regexSize r₂ + 1 := by
  rfl

@[simp]
theorem regexSize_star {α : Type u} (r : RegularExpression α) :
    regexSize r.star = regexSize r + 1 := by
  rfl

/-- Every regular expression has strictly positive size. -/
theorem regexSize_pos {α : Type u} (r : RegularExpression α) : 0 < regexSize r := by
  cases r <;> simp only [RegularExpression.zero_def, RegularExpression.one_def,
    RegularExpression.plus_def, RegularExpression.comp_def, regexSize_zero, regexSize_one,
    regexSize_char, regexSize_add, regexSize_mul, regexSize_star] <;> lia

/-- Inductive reachability relation $r' \in RS(r)$ (Definition 4.6, `main.tex:552-560`). -/
inductive Reachable {α : Type u} (r : RegularExpression α) : RegularExpression α → Prop where
  /-- $r \in RS(r)$. -/
  | refl : Reachable r r
  /-- If $r_1 \in RS(r)$ and $r_1 \xrightarrow{a} r_2$, then $r_2 \in RS(r)$. -/
  | step {r₁ r₂ : RegularExpression α} {a : α} :
      Reachable r r₁ → Derives r₁ a r₂ → Reachable r r₂

/-- The reachability set $RS(r) \subseteq \mathcal{R}(\Sigma)$ of regular expressions reachable
from $r$ (Definition 4.6, `main.tex:552-560`). -/
def reachableSet {α : Type u} (r : RegularExpression α) : Set (RegularExpression α) :=
  {r' | Reachable r r'}

/-- Membership in `reachableSet r` coincides with `Reachable r`. -/
theorem mem_reachableSet_iff {α : Type u} {r r' : RegularExpression α} :
    r' ∈ reachableSet r ↔ Reachable r r' := by
  exact Iff.rfl

/-- Every regular expression belongs to its own reachability set. -/
theorem mem_reachableSet_self {α : Type u} (r : RegularExpression α) : r ∈ reachableSet r :=
  Reachable.refl

/-- `reachableSet r` is closed under single SOS transitions. -/
theorem mem_reachableSet_step {α : Type u} {r r₁ r₂ : RegularExpression α} {a : α}
    (h₁ : r₁ ∈ reachableSet r) (h₂ : Derives r₁ a r₂) :
    r₂ ∈ reachableSet r :=
  Reachable.step h₁ h₂

/-- Membership in `reachableSet r` is equivalent to `Cslib.LTS.CanReach` in `regexLTS`. -/
theorem mem_reachableSet_iff_canReach {α : Type u} {r r' : RegularExpression α} :
    r' ∈ reachableSet r ↔ (regexLTS α).CanReach r r' := by
  constructor
  · intro h
    induction h with
    | refl => exact Cslib.LTS.CanReach.refl (regexLTS α) r
    | @step r₁ r₂ a _ hder ih =>
      obtain ⟨w, hmtr⟩ := ih
      exact ⟨w ++ [a], hmtr.stepR (regexLTS α) hder⟩
  · rintro ⟨w, hmtr⟩
    suffices ∀ {s w t}, (regexLTS α).MTr s w t → Reachable r s → Reachable r t from
      this hmtr Reachable.refl
    intro s w t hst
    induction hst with
    | refl => exact id
    | stepL htr _ ih => exact fun hs ↦ ih (Reachable.step hs htr)

/-- Strict ($\ge 1$-step) reachability from `r`, used to prove Theorem 4.7 cleanly by induction
with the stronger invariant $|RS^+(r)| \le |r|$. -/
private inductive StrictReachable {α : Type u} (r : RegularExpression α) :
    RegularExpression α → Prop where
  | single {a : α} {r' : RegularExpression α} : Derives r a r' → StrictReachable r r'
  | step {r₁ r₂ : RegularExpression α} {a : α} :
      StrictReachable r r₁ → Derives r₁ a r₂ → StrictReachable r r₂

private def strictReachableSet {α : Type u} (r : RegularExpression α) :
    Set (RegularExpression α) :=
  {r' | StrictReachable r r'}

private theorem strictReachable_subset_reachable {α : Type u} (r : RegularExpression α) :
    strictReachableSet r ⊆ reachableSet r := by
  intro r' h
  induction h with
  | single hder => exact Reachable.step Reachable.refl hder
  | step _ hder ih => exact Reachable.step ih hder

private theorem reachableSet_eq_insert_strict {α : Type u} (r : RegularExpression α) :
    reachableSet r = insert r (strictReachableSet r) := by
  ext r'
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | step _ hder ih =>
      rcases ih with rfl | hstrict
      · exact Or.inr (StrictReachable.single hder)
      · exact Or.inr (StrictReachable.step hstrict hder)
  · rintro (rfl | hstrict)
    · exact Reachable.refl
    · exact strictReachable_subset_reachable r hstrict

private theorem strictReachableSet_finite_and_ncard_le {α : Type u} (r : RegularExpression α) :
    (strictReachableSet r).Finite ∧ (strictReachableSet r).ncard ≤ regexSize r := by
  induction r with
  | zero =>
    have hempty : strictReachableSet (0 : RegularExpression α) = ∅ := by
      ext r'
      simp only [Set.mem_empty_iff_false, iff_false]
      intro h
      induction h with
      | single hder => exact not_derives_zero _ _ hder
      | step _ _ ih => exact ih
    rw [RegularExpression.zero_def, hempty, regexSize_zero]
    exact ⟨Set.finite_empty, by simp only [Set.ncard_empty, Nat.zero_le]⟩
  | epsilon =>
    have hempty : strictReachableSet (1 : RegularExpression α) = ∅ := by
      ext r'
      simp only [Set.mem_empty_iff_false, iff_false]
      intro h
      induction h with
      | single hder => exact not_derives_one _ _ hder
      | step _ _ ih => exact ih
    rw [RegularExpression.one_def, hempty, regexSize_one]
    exact ⟨Set.finite_empty, by simp only [Set.ncard_empty, Nat.zero_le]⟩
  | char a =>
    have hsub : strictReachableSet (.char a) ⊆ {(1 : RegularExpression α)} := by
      intro r' h
      induction h with
      | single hder =>
        exact (derives_char_iff a _ _).mp hder |>.2
      | step _ hder ih =>
        rw [Set.mem_singleton_iff] at ih
        subst ih
        exact False.elim (not_derives_one _ _ hder)
    have hfin : (strictReachableSet (.char a)).Finite := (Set.finite_singleton 1).subset hsub
    refine ⟨hfin, ?_⟩
    calc (strictReachableSet (.char a)).ncard
        ≤ ({(1 : RegularExpression α)} : Set _).ncard :=
          Set.ncard_le_ncard hsub (Set.finite_singleton 1)
      _ = 1 := Set.ncard_singleton 1
      _ = regexSize (.char a) := rfl
  | plus r₁ r₂ ih₁ ih₂ =>
    have hsub : strictReachableSet (r₁ + r₂) ⊆ strictReachableSet r₁ ∪ strictReachableSet r₂ := by
      intro r' h
      induction h with
      | single hder =>
        rcases derives_add_iff.mp hder with h₁ | h₂
        · exact Or.inl (StrictReachable.single h₁)
        · exact Or.inr (StrictReachable.single h₂)
      | step _ hder ih =>
        rcases ih with h₁ | h₂
        · exact Or.inl (StrictReachable.step h₁ hder)
        · exact Or.inr (StrictReachable.step h₂ hder)
    have hunion_fin : (strictReachableSet r₁ ∪ strictReachableSet r₂).Finite :=
      ih₁.1.union ih₂.1
    refine ⟨hunion_fin.subset hsub, ?_⟩
    rw [RegularExpression.plus_def, regexSize_add]
    calc (strictReachableSet (r₁ + r₂)).ncard
        ≤ (strictReachableSet r₁ ∪ strictReachableSet r₂).ncard :=
          Set.ncard_le_ncard hsub hunion_fin
      _ ≤ (strictReachableSet r₁).ncard + (strictReachableSet r₂).ncard :=
          Set.ncard_union_le _ _
      _ ≤ regexSize r₁ + regexSize r₂ := Nat.add_le_add ih₁.2 ih₂.2
      _ ≤ regexSize r₁ + regexSize r₂ + 1 := Nat.le_succ _
  | comp r₁ r₂ ih₁ ih₂ =>
    let lhs := (fun s : RegularExpression α ↦ s * r₂) '' strictReachableSet r₁
    have hsub : strictReachableSet (r₁ * r₂) ⊆ lhs ∪ strictReachableSet r₂ := by
      intro r' h
      induction h with
      | single hder =>
        rcases derives_mul_iff.mp hder with ⟨r₁', h₁, rfl⟩ | ⟨_, h₂⟩
        · exact Or.inl ⟨r₁', StrictReachable.single h₁, rfl⟩
        · exact Or.inr (StrictReachable.single h₂)
      | step _ hder ih =>
        rcases ih with ⟨s, hs, rfl⟩ | h₂
        · rcases derives_mul_iff.mp hder with ⟨s', hs', rfl⟩ | ⟨_, h₂⟩
          · exact Or.inl ⟨s', StrictReachable.step hs hs', rfl⟩
          · exact Or.inr (StrictReachable.single h₂)
        · exact Or.inr (StrictReachable.step h₂ hder)
    have hlhs_fin : lhs.Finite := ih₁.1.image _
    have hunion_fin : (lhs ∪ strictReachableSet r₂).Finite := hlhs_fin.union ih₂.1
    refine ⟨hunion_fin.subset hsub, ?_⟩
    rw [RegularExpression.comp_def, regexSize_mul]
    calc (strictReachableSet (r₁ * r₂)).ncard
        ≤ (lhs ∪ strictReachableSet r₂).ncard := Set.ncard_le_ncard hsub hunion_fin
      _ ≤ lhs.ncard + (strictReachableSet r₂).ncard := Set.ncard_union_le _ _
      _ ≤ (strictReachableSet r₁).ncard + (strictReachableSet r₂).ncard :=
          Nat.add_le_add_right (Set.ncard_image_le ih₁.1) _
      _ ≤ regexSize r₁ + regexSize r₂ := Nat.add_le_add ih₁.2 ih₂.2
      _ ≤ regexSize r₁ + regexSize r₂ + 1 := Nat.le_succ _
  | star r' ih =>
    let img := (fun s : RegularExpression α ↦ s * r'.star) '' strictReachableSet r'
    have hsub : strictReachableSet r'.star ⊆ img := by
      intro s hs
      induction hs with
      | single hder =>
        obtain ⟨r'', hder', rfl⟩ := derives_star_iff.mp hder
        exact ⟨r'', StrictReachable.single hder', rfl⟩
      | step _ hder ihs =>
        obtain ⟨t, ht, rfl⟩ := ihs
        rcases derives_mul_iff.mp hder with ⟨t', ht', rfl⟩ | ⟨_, h₂⟩
        · exact ⟨t', StrictReachable.step ht ht', rfl⟩
        · obtain ⟨r'', hder', rfl⟩ := derives_star_iff.mp h₂
          exact ⟨r'', StrictReachable.single hder', rfl⟩
    have himg_fin : img.Finite := ih.1.image _
    refine ⟨himg_fin.subset hsub, ?_⟩
    rw [regexSize_star]
    calc (strictReachableSet r'.star).ncard
        ≤ img.ncard := Set.ncard_le_ncard hsub himg_fin
      _ ≤ (strictReachableSet r').ncard := Set.ncard_image_le ih.1
      _ ≤ regexSize r' := ih.2
      _ ≤ regexSize r' + 1 := Nat.le_succ _

/-- Theorem 4.7 (, `main.tex:570-572`), finiteness part:
for every regular expression $r \in \mathcal{R}(\Sigma)$, $RS(r)$ is finite. -/
theorem reachableSet_finite {α : Type u} (r : RegularExpression α) :
    (reachableSet r).Finite := by
  rw [reachableSet_eq_insert_strict]
  exact (strictReachableSet_finite_and_ncard_le r).1.insert r

/-- Theorem 4.7 (, `main.tex:570-572`):
for every regular expression $r \in \mathcal{R}(\Sigma)$, $|RS(r)| \le |r| + 1$. -/
theorem ncard_reachableSet_le {α : Type u} (r : RegularExpression α) :
    (reachableSet r).ncard ≤ regexSize r + 1 := by
  rw [reachableSet_eq_insert_strict]
  calc (insert r (strictReachableSet r)).ncard
      ≤ (strictReachableSet r).ncard + 1 := Set.ncard_insert_le r _
    _ ≤ regexSize r + 1 := Nat.add_le_add_right (strictReachableSet_finite_and_ncard_le r).2 1

/-- The subtype of states reachable from $r$ is finite. -/
instance instFiniteReachableSet {α : Type u} (r : RegularExpression α) :
    Finite (reachableSet r) :=
  (reachableSet_finite r).to_subtype

/-- The subtype of states reachable from $r$ is nonempty (inhabited by $r$ itself). -/
instance instNonemptyReachableSet {α : Type u} (r : RegularExpression α) :
    Nonempty (reachableSet r) :=
  ⟨⟨r, Reachable.refl⟩⟩

/-- Cardinality version of Theorem 4.7 on the state subtype
`reachableSet r`. -/
theorem natCard_reachableSet_le {α : Type u} (r : RegularExpression α) :
    Nat.card (reachableSet r) ≤ regexSize r + 1 := by
  rw [Nat.card_coe_set_eq]
  exact ncard_reachableSet_le r

/-- The SOS NFA $M_r = (RS(r), \Sigma, \delta, r, F)$ constructed from a regular expression $r$
(Definition 4.8, , `main.tex:600-609`). -/
def sosNFA {α : Type u} (r : RegularExpression α) : NA.FinAcc (reachableSet r) α where
  Tr q₁ a q₂ := Derives q₁.1 a q₂.1
  start := {⟨r, mem_reachableSet_self r⟩}
  accept := {q | AcceptsEmpty q.1}

/-- The initial state of $M_r$ is the singleton $\{r\}$. -/
@[simp]
theorem sosNFA_start {α : Type u} (r : RegularExpression α) :
    (sosNFA r).start = {⟨r, mem_reachableSet_self r⟩} := by
  rfl

/-- Transitions in $M_r$ are given by `Derives`. -/
@[simp]
theorem sosNFA_tr_iff {α : Type u} (r : RegularExpression α)
    (q₁ q₂ : reachableSet r) (a : α) :
    (sosNFA r).Tr q₁ a q₂ ↔ Derives q₁.1 a q₂.1 := by
  exact Iff.rfl

/-- Accepting states of $M_r$ are reachable expressions satisfying `AcceptsEmpty`. -/
@[simp]
theorem sosNFA_accept_iff {α : Type u} (r : RegularExpression α) (q : reachableSet r) :
    q ∈ (sosNFA r).accept ↔ AcceptsEmpty q.1 := by
  exact Iff.rfl

/-- Acceptance from any reachable state $q \in RS(r)$ in $M_r$ matches $\mathcal{L}(q)$. -/
theorem nfaAcceptsFrom_sosNFA_iff {α : Type u} (r : RegularExpression α)
    (q : reachableSet r) (w : List α) :
    nfaAcceptsFrom (sosNFA r) q w ↔ w ∈ q.1.matches' := by
  induction w generalizing q with
  | nil =>
    simp only [nfaAcceptsFrom_nil, sosNFA_accept_iff, acceptsEmpty_iff_nil_mem]
  | cons a w' ih =>
    rw [nfaAcceptsFrom_cons, cons_mem_matches'_iff_exists_derives]
    constructor
    · rintro ⟨q', htr, hrest⟩
      exact ⟨q'.1, (sosNFA_tr_iff r q q' a).mp htr, (ih q').mp hrest⟩
    · rintro ⟨r', hder, hw'⟩
      let q' : reachableSet r := ⟨r', mem_reachableSet_step q.2 hder⟩
      exact ⟨q', (sosNFA_tr_iff r q q' a).mpr hder, (ih q').mpr hw'⟩

/-- Theorem 4.9 (`main.tex:613-615`): for every regular expression $r \in \mathcal{R}(\Sigma)$,
$\mathcal{L}(M_r) = \mathcal{L}(r)$. -/
theorem language_sosNFA {α : Type u} (r : RegularExpression α) :
    language (sosNFA r) = r.matches' := by
  rw [language_eq_nfaAcceptsFrom (sosNFA r) (sosNFA_start r)]
  ext w
  exact nfaAcceptsFrom_sosNFA_iff r ⟨r, mem_reachableSet_self r⟩ w

/-- Symmetric orientation of Theorem 4.9 (`main.tex:613-615`): $\mathcal{L}(r) = \mathcal{L}(M_r)$.
-/
theorem matches'_eq_language_sosNFA {α : Type u} (r : RegularExpression α) :
    r.matches' = language (sosNFA r) :=
  (language_sosNFA r).symm

/-! ### Section 3: Kleene's Theorem -/

/-- Forward direction of Kleene's Theorem via the paper's SOS NFA $M_r$ and subset construction
$D(M_r)$ (Section 3, `main.tex:307-311`). -/
theorem regularExpression_to_dfa {α : Type u} (r : RegularExpression α) :
    ∃ (Q : Type u) (_ : Finite Q) (_ : Nonempty Q) (M : DA.FinAcc Q α),
      language M = r.matches' :=
  ⟨Set (reachableSet r), inferInstance, inferInstance, subsetDFA (sosNFA r),
    (subsetDFA_language (sosNFA r)).trans (language_sosNFA r)⟩

/-- Backward direction of Kleene's Theorem (Section 3, `main.tex:307-311`): every language
accepted by a finite DFA is regular, via Kleene's algorithm
(`Cslib.Automata.NA.FinAcc.nfa_eq_regex`). -/
theorem dfa_language_isRegular {α : Type u} {Q : Type v} [Finite α] [Finite Q]
    (M : DA.FinAcc Q α) :
    IsRegularLanguage (language M) := by
  obtain ⟨r, hr⟩ := NA.FinAcc.nfa_eq_regex M.toNAFinAcc
  rw [DA.FinAcc.toNAFinAcc_language_eq] at hr
  exact isRegularLanguage_iff.mpr ⟨r, hr.symm⟩

/-- Kleene's Theorem (Section 3, `main.tex:307-309`): over a finite alphabet $\Sigma$, a language
$L \subseteq \Sigma^*$ is regular if and only if there exists a finite (nonempty) DFA $M$ such
that $\mathcal{L}(M) = L$. -/
theorem kleene_theorem {α : Type u} [Finite α] (L : Language α) :
    IsRegularLanguage L ↔
      ∃ (Q : Type u) (_ : Finite Q) (_ : Nonempty Q) (M : DA.FinAcc Q α),
        language M = L := by
  constructor
  · intro h
    obtain ⟨r, rfl⟩ := isRegularLanguage_iff.mp h
    exact regularExpression_to_dfa r
  · rintro ⟨_, _, _, M, rfl⟩
    exact dfa_language_isRegular M

end Papers.arxiv_2002_07562
