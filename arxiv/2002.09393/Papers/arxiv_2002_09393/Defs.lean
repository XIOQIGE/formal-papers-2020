module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Bojańczyk, Edon Kelmendi, Rafał
   Stefański, Georg Zetzsche, "Extensions of $\omega$-Regular Languages", arXiv:2002.09393,
   https://arxiv.org/abs/2002.09393. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.LanguageHom
public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Computability.Languages.OmegaRegularLanguage
public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.Computability.RE
public import Mathlib.Data.Fintype.Basic

import Cslib.Foundations.Data.OmegaSequence.Flatten
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for "Extensions of ω-Regular Languages"

Words of length `≤ ω`, infinite concatenation of finite-word sequences, neutral letters, the
benchmark languages `U`, `U_strict`, `P`, and `U'`, full trios, the arithmetic hierarchy, and loop
representations, corresponding to Sections 1, 2, 3, and 5 of Bojańczyk, Kelmendi, Stefański, and
Zetzsche (`arXiv:2002.09393`).

## Main definitions

* `WordLeOmega`, `LangLeOmega`, `prefixConcat`, `concatSeq`, `concatInL`: words of length `≤ ω`
  and concatenation of `ℕ`-indexed finite-word sequences.
* `HasNeutralLetter`: neutral-letter stability for `ω`-languages, with full block-insertion and
  finite-insertion invariance lemmas.
* `langU`, `langUStrict`, `langP`, `langU'`: benchmark languages from Examples 1.2, 1.3, and 1.5.
* `InArithmeticHierarchy`, `IsFullTrio`, `IsBooleanClosed`, `IsFullTrioLeOmega`,
  `IsBooleanClosedLeOmega`, `homLeOmega`, `loopRep`, `markedLoopRep`: full-trio and
  arithmetic-hierarchy notions for Sections 2 and 5.
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib

/-! ### Words of length `≤ ω` and infinite concatenation -/

/-- Words of length at most `ω` over an alphabet `α`: either a finite word (`List α`) or an
infinite `ω`-word (`ωSequence α`). -/
inductive WordLeOmega (α : Type*) where
  /-- A finite word. -/
  | fin (w : List α)
  /-- An infinite `ω`-word. -/
  | inf (u : ωSequence α)

/-- Languages of words of length at most `ω`. -/
abbrev LangLeOmega (α : Type*) := Set (WordLeOmega α)

/-- The finite-word part of a language of words of length `≤ ω`. -/
def LangLeOmega.finPart {α : Type*} (L : LangLeOmega α) : Language α :=
  {w : List α | WordLeOmega.fin w ∈ L}

/-- The `ω`-word part of a language of words of length `≤ ω`. -/
def LangLeOmega.infPart {α : Type*} (L : LangLeOmega α) : ωLanguage α :=
  ωLanguage.ofSet {u : ωSequence α | WordLeOmega.inf u ∈ L}

/-- A language of words of length `≤ ω` is regular iff its finite part is regular and its
`ω`-word part is `ω`-regular (`main.tex` Section 5). -/
def LangLeOmega.IsRegular {α : Type} (L : LangLeOmega α) : Prop :=
  L.finPart.IsRegular ∧ L.infPart.IsRegular

/-- Regularity of a language of words of length `≤ ω` in terms of its finite and infinite parts. -/
theorem LangLeOmega.isRegular_iff {α : Type} (L : LangLeOmega α) :
    L.IsRegular ↔ L.finPart.IsRegular ∧ L.infPart.IsRegular :=
  Iff.rfl

/-- Concatenation of the first `N` finite words in a sequence `w : ℕ → List α`. -/
def prefixConcat {α : Type*} (w : ℕ → List α) (N : ℕ) : List α :=
  (List.range N).flatMap w

/-- `prefixConcat` at `0` is the empty word. -/
@[simp]
theorem prefixConcat_zero {α : Type*} (w : ℕ → List α) : prefixConcat w 0 = [] := by
  simp [prefixConcat]

/-- `prefixConcat` at `N + 1` appends `w N`. -/
@[simp]
theorem prefixConcat_succ {α : Type*} (w : ℕ → List α) (N : ℕ) :
    prefixConcat w (N + 1) = prefixConcat w N ++ w N := by
  simp [prefixConcat, List.range_succ]

/-- `prefixConcat` is monotone with respect to list prefixes. -/
theorem prefixConcat_isPrefix {α : Type*} (w : ℕ → List α) {M N : ℕ} (h : M ≤ N) :
    prefixConcat w M <+: prefixConcat w N := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih =>
    rw [prefixConcat_succ]
    exact ih.trans (List.prefix_append _ _)

/-- Length of `prefixConcat` is monotone. -/
theorem length_prefixConcat_mono {α : Type*} (w : ℕ → List α) {M N : ℕ} (h : M ≤ N) :
    (prefixConcat w M).length ≤ (prefixConcat w N).length :=
  (prefixConcat_isPrefix w h).length_le

/-- Characters at valid indices of `prefixConcat w M` agree with `prefixConcat w N` for `M ≤ N`. -/
theorem getElem_prefixConcat_of_le {α : Type*} (w : ℕ → List α) {M N i : ℕ} (h : M ≤ N)
    (hi : i < (prefixConcat w M).length) :
    (prefixConcat w N)[i]'(lt_of_lt_of_le hi (length_prefixConcat_mono w h)) =
      (prefixConcat w M)[i] :=
  ((prefixConcat_isPrefix w h).getElem hi).symm

/-- A sequence of finite words has infinitely many nonempty entries. -/
def HasInfNonempty {α : Type*} (w : ℕ → List α) : Prop :=
  ∀ k : ℕ, ∃ n ≥ k, w n ≠ []

/-- Semantic characterization of `HasInfNonempty`. -/
theorem hasInfNonempty_iff {α : Type*} (w : ℕ → List α) :
    HasInfNonempty w ↔ ∀ k : ℕ, ∃ n ≥ k, w n ≠ [] :=
  Iff.rfl

/-- Equivalence between `HasInfNonempty` and `∃ᶠ n in Filter.atTop, w n ≠ []`. -/
theorem hasInfNonempty_iff_frequently {α : Type*} (w : ℕ → List α) :
    HasInfNonempty w ↔ ∃ᶠ n in Filter.atTop, w n ≠ [] := by
  simp [HasInfNonempty, Filter.frequently_atTop]

/-- If `w` has infinitely many nonempty entries, then `(prefixConcat w N).length` is unbounded. -/
theorem exists_lt_length_prefixConcat {α : Type*} {w : ℕ → List α} (hw : HasInfNonempty w)
    (i : ℕ) : ∃ N : ℕ, i < (prefixConcat w N).length := by
  induction i with
  | zero =>
    obtain ⟨n, _, hn⟩ := hw 0
    refine ⟨n + 1, ?_⟩
    rw [prefixConcat_succ, List.length_append]
    have hpos : 0 < (w n).length := List.length_pos_of_ne_nil hn
    omega
  | succ i ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨n, hnN, hn⟩ := hw N
    refine ⟨n + 1, ?_⟩
    rw [prefixConcat_succ, List.length_append]
    have hle := length_prefixConcat_mono w hnN
    have hpos : 0 < (w n).length := List.length_pos_of_ne_nil hn
    omega

/-- Concatenation of a sequence `w : ℕ → List α` of finite words into a word of length `≤ ω`. -/
noncomputable def concatSeq {α : Type*} (w : ℕ → List α) : WordLeOmega α := by
  classical
  by_cases hw : HasInfNonempty w
  · exact .inf ⟨fun i ↦
      (prefixConcat w (Nat.find (exists_lt_length_prefixConcat hw i)))[i]'(
        Nat.find_spec (exists_lt_length_prefixConcat hw i))⟩
  · have hfin : ∃ N : ℕ, ∀ n ≥ N, w n = [] := by
      simpa [HasInfNonempty] using hw
    exact .fin (prefixConcat w (Nat.find hfin))

/-- If `w n = []` for all `n ≥ N`, then `prefixConcat w M = prefixConcat w N` for `M ≥ N`. -/
theorem prefixConcat_eq_of_forall_nil {α : Type*} {w : ℕ → List α} {N M : ℕ}
    (hN : ∀ n ≥ N, w n = []) (hNM : N ≤ M) :
    prefixConcat w M = prefixConcat w N := by
  induction hNM with
  | refl => rfl
  | @step m hNm ih =>
    rw [prefixConcat_succ, ih, hN m hNm, List.append_nil]

/-- Characterization of `concatSeq w = .inf u`. -/
theorem concatSeq_eq_inf_iff {α : Type*} {w : ℕ → List α} {u : ωSequence α} :
    concatSeq w = .inf u ↔
      HasInfNonempty w ∧
        ∀ (N i : ℕ) (hi : i < (prefixConcat w N).length), u i = (prefixConcat w N)[i] := by
  classical
  unfold concatSeq
  split_ifs with hw
  · constructor
    · intro h
      have hu : u = ⟨fun i ↦ (prefixConcat w (Nat.find (exists_lt_length_prefixConcat hw i)))[i]'(
          Nat.find_spec (exists_lt_length_prefixConcat hw i))⟩ := by
        cases h; rfl
      refine ⟨hw, fun N i hi ↦ ?_⟩
      rw [hu]
      simp only [ωSequence.get_fun]
      set M := Nat.find (exists_lt_length_prefixConcat hw i)
      have hM : i < (prefixConcat w M).length := Nat.find_spec (exists_lt_length_prefixConcat hw i)
      rcases le_total M N with hMN | hNM
      · exact (getElem_prefixConcat_of_le w hMN hM).symm
      · exact getElem_prefixConcat_of_le w hNM hi
    · rintro ⟨_, hval⟩
      congr 1
      apply ωSequence.ext
      intro i
      simp only [ωSequence.get_fun]
      exact (hval _ i (Nat.find_spec (exists_lt_length_prefixConcat hw i))).symm
  · constructor
    · intro h; cases h
    · rintro ⟨hinf, _⟩; exact False.elim (hw hinf)

/-- Characterization of `concatSeq w = .fin s`. -/
theorem concatSeq_eq_fin_iff {α : Type*} {w : ℕ → List α} {s : List α} :
    concatSeq w = .fin s ↔ ∃ N : ℕ, (∀ n ≥ N, w n = []) ∧ prefixConcat w N = s := by
  classical
  unfold concatSeq
  split_ifs with hw
  · constructor
    · intro h; cases h
    · rintro ⟨N, hN, _⟩
      obtain ⟨n, hn, hne⟩ := hw N
      exact False.elim (hne (hN n hn))
  · have hfin : ∃ N : ℕ, ∀ n ≥ N, w n = [] := by
      simpa [HasInfNonempty] using hw
    constructor
    · intro h
      cases h
      exact ⟨Nat.find hfin, Nat.find_spec hfin, rfl⟩
    · rintro ⟨N, hN, rfl⟩
      dsimp only
      congr 1
      have hM : ∀ n ≥ Nat.find hfin, w n = [] := Nat.find_spec hfin
      rcases le_total (Nat.find hfin) N with hMN | hNM
      · exact (prefixConcat_eq_of_forall_nil hM hMN).symm
      · exact prefixConcat_eq_of_forall_nil hN hNM

/-- Extract the `ω`-word from `concatSeq w` when `HasInfNonempty w`. -/
theorem exists_concatSeq_eq_inf {α : Type*} {w : ℕ → List α} (hw : HasInfNonempty w) :
    ∃ u : ωSequence α, concatSeq w = .inf u := by
  classical
  unfold concatSeq
  simp only [hw, ↓reduceDIte]
  exact ⟨_, rfl⟩

/-- Regrouping a sequence `w : ℕ → List α` along a strictly increasing `f` with `f 0 = 0`. -/
def groupSeq {α : Type*} (w : ℕ → List α) (f : ℕ → ℕ) (m : ℕ) : List α :=
  (List.range' (f m) (f (m + 1) - f m)).flatMap w

/-- Evaluation of `groupSeq` at index `m`. -/
theorem groupSeq_apply {α : Type*} (w : ℕ → List α) (f : ℕ → ℕ) (m : ℕ) :
    groupSeq w f m = (List.range' (f m) (f (m + 1) - f m)).flatMap w := by
  simp [groupSeq]

private theorem range_eq_range_append_range' {a b : ℕ} (h : a ≤ b) :
    List.range b = List.range a ++ List.range' a (b - a) := by
  rw [List.range_eq_range', List.range_eq_range']
  have hb : b = a + (b - a) := (Nat.add_sub_of_le h).symm
  conv_lhs => rw [hb]
  simpa using (List.range'_append (s := 0) (m := a) (n := b - a) (step := 1)).symm

/-- `prefixConcat` of a regrouped sequence equals `prefixConcat` at `f M`. -/
theorem prefixConcat_groupSeq {α : Type*} (w : ℕ → List α) {f : ℕ → ℕ}
    (hf : StrictMono f) (hf0 : f 0 = 0) (M : ℕ) :
    prefixConcat (groupSeq w f) M = prefixConcat w (f M) := by
  induction M with
  | zero => simp [hf0]
  | succ M ih =>
    rw [prefixConcat_succ, ih, groupSeq]
    have hle : f M ≤ f (M + 1) := (hf (Nat.lt_succ_self M)).le
    have hrange := range_eq_range_append_range' hle
    simp [prefixConcat, hrange, List.flatMap_append]

/-- Regrouping preserves `HasInfNonempty`. -/
theorem hasInfNonempty_groupSeq_iff {α : Type*} (w : ℕ → List α) {f : ℕ → ℕ}
    (hf : StrictMono f) (hf0 : f 0 = 0) :
    HasInfNonempty (groupSeq w f) ↔ HasInfNonempty w := by
  constructor
  · intro h k
    obtain ⟨m, hm, hne⟩ := h k
    have hmem : ∃ n ∈ List.range' (f m) (f (m + 1) - f m), w n ≠ [] := by
      by_contra hall
      push Not at hall
      apply hne
      simp only [groupSeq, List.flatMap_eq_nil_iff]
      exact hall
    obtain ⟨n, hn, hwn⟩ := hmem
    rw [List.mem_range'] at hn
    obtain ⟨j, _, rfl⟩ := hn
    simp only [one_mul] at hwn
    have hfm : k ≤ f m := le_trans hm (hf.id_le m)
    exact ⟨f m + j, by omega, hwn⟩
  · intro h k
    obtain ⟨n, hn, hwn⟩ := h (f k)
    have hex : ∃ m : ℕ, n < f (m + 1) := ⟨n, lt_of_le_of_lt (hf.id_le n) (hf (Nat.lt_succ_self n))⟩
    classical
    have hlt : n < f (Nat.find hex + 1) := Nat.find_spec hex
    have hle : f (Nat.find hex) ≤ n := by
      cases hm : Nat.find hex with
      | zero => rw [hf0]; exact Nat.zero_le n
      | succ m' =>
        by_contra hlt'
        push Not at hlt'
        exact Nat.find_min hex (by rw [hm]; exact Nat.lt_succ_self m') hlt'
    have hkm : k ≤ Nat.find hex := by
      by_contra hmk
      push Not at hmk
      have hfm1 : f (Nat.find hex + 1) ≤ f k := hf.monotone hmk
      omega
    refine ⟨Nat.find hex, hkm, ?_⟩
    intro hnil
    rw [groupSeq, List.flatMap_eq_nil_iff] at hnil
    have hmem : n ∈ List.range' (f (Nat.find hex)) (f (Nat.find hex + 1) - f (Nat.find hex)) := by
      rw [List.mem_range']
      exact ⟨n - f (Nat.find hex), by omega, by simp [Nat.add_sub_of_le hle]⟩
    exact hwn (hnil n hmem)

/-- Regrouping a sequence along a strictly increasing `f` with `f 0 = 0` preserves `concatSeq`. -/
theorem concatSeq_groupSeq {α : Type*} (w : ℕ → List α) {f : ℕ → ℕ}
    (hf : StrictMono f) (hf0 : f 0 = 0) :
    concatSeq (groupSeq w f) = concatSeq w := by
  cases h : concatSeq w with
  | inf u =>
    rw [concatSeq_eq_inf_iff] at h ⊢
    refine ⟨(hasInfNonempty_groupSeq_iff w hf hf0).2 h.1, fun M i hi ↦ ?_⟩
    have hi' : i < (prefixConcat w (f M)).length := by
      rwa [← prefixConcat_groupSeq w hf hf0 M]
    have h1 := h.2 (f M) i hi'
    have h2 : (prefixConcat (groupSeq w f) M)[i]'hi = (prefixConcat w (f M))[i]'hi' := by
      congr 1
      exact prefixConcat_groupSeq w hf hf0 M
    rw [h2, h1]
  | fin s =>
    rw [concatSeq_eq_fin_iff] at h ⊢
    obtain ⟨N, hN, rfl⟩ := h
    refine ⟨N, fun m hm ↦ ?_, ?_⟩
    · rw [groupSeq, List.flatMap_eq_nil_iff]
      intro n hn
      rw [List.mem_range'] at hn
      obtain ⟨j, _, rfl⟩ := hn
      have hfm : N ≤ f m := le_trans hm (hf.id_le m)
      exact hN _ (by omega)
    · rw [prefixConcat_groupSeq w hf hf0 N]
      exact prefixConcat_eq_of_forall_nil hN (hf.id_le N)

/-- For a sequence of all-nonempty lists, `concatSeq` agrees with `Cslib.ωSequence.flatten`. -/
theorem concatSeq_eq_inf_flatten {α : Type*} [Inhabited α] (w : ωSequence (List α))
    (hne : ∀ n, w n ≠ []) :
    concatSeq w = .inf w.flatten := by
  have htake_succ : ∀ (s : ωSequence (List α)) (N : ℕ), s.take (N + 1) = s.take N ++ [s N] := by
    intro s N
    induction N generalizing s with
    | zero => simp [ωSequence.take]
    | succ N ih =>
      simp only [ωSequence.take, List.cons_append]
      congr 1
      exact ih s.tail
  have hpref : ∀ N, prefixConcat w N = (w.take N).flatten := by
    intro N
    induction N with
    | zero => simp [ωSequence.take]
    | succ N ih =>
      rw [prefixConcat_succ, ih, htake_succ, List.flatten_append, List.flatten_singleton]
  rw [concatSeq_eq_inf_iff]
  refine ⟨fun k ↦ ⟨k, le_rfl, hne k⟩, fun N i hi ↦ ?_⟩
  have hpos : ∀ k, 0 < (w k).length := fun k ↦ List.length_pos_of_ne_nil (hne k)
  have htake : (w.take N).flatten = w.flatten.take (w.cumLen N) :=
    ωSequence.flatten_take hpos N
  have hpref' : prefixConcat w N = w.flatten.take (w.cumLen N) := (hpref N).trans htake
  have hlen : (w.flatten.take (w.cumLen N)).length = w.cumLen N := by simp
  have hil : i < w.cumLen N := by
    rw [← hlen, ← hpref']; exact hi
  have hget : (prefixConcat w N)[i]'hi = (w.flatten.take (w.cumLen N))[i]'(by rwa [hlen]) := by
    congr 1
  rw [hget]
  simp

/-- Concatenating `fun n ↦ [u n]` recovers `.inf u`. -/
theorem concatSeq_singleton {α : Type*} (u : ωSequence α) :
    concatSeq (fun n ↦ [u n]) = .inf u := by
  rw [concatSeq_eq_inf_iff]
  have hpref : ∀ N, prefixConcat (fun n ↦ [u n]) N = List.ofFn (fun j : Fin N ↦ u j) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [prefixConcat_succ, ih, List.ofFn_succ', List.concat_eq_append]
      rfl
  refine ⟨fun k ↦ ⟨k, le_rfl, List.cons_ne_nil _ _⟩, fun N i hi ↦ ?_⟩
  have hlen : (prefixConcat (fun n ↦ [u n]) N).length = N := by
    rw [hpref N, List.length_ofFn]
  have hiN : i < N := by rwa [hlen] at hi
  have hget : (prefixConcat (fun n ↦ [u n]) N)[i]'hi =
      (List.ofFn (fun j : Fin N ↦ u j))[i]'(by simpa using hiN) := by
    congr 1
    exact hpref N
  rw [hget, List.getElem_ofFn]

/-- Prepending a finite word `a` to a sequence `w : ℕ → List α`. -/
def prependWord {α : Type*} (a : List α) (w : ℕ → List α) : ℕ → List α
  | 0 => a
  | n + 1 => w n

/-- Value of `prependWord a w` at `0`. -/
@[simp]
theorem prependWord_zero {α : Type*} (a : List α) (w : ℕ → List α) :
    prependWord a w 0 = a := by
  simp [prependWord]

/-- Value of `prependWord a w` at `n + 1`. -/
@[simp]
theorem prependWord_succ {α : Type*} (a : List α) (w : ℕ → List α) (n : ℕ) :
    prependWord a w (n + 1) = w n := by
  simp [prependWord]

/-- `prefixConcat` of `prependWord a w` at `N + 1` is `a ++ prefixConcat w N`. -/
theorem prefixConcat_prependWord {α : Type*} (a : List α) (w : ℕ → List α) (N : ℕ) :
    prefixConcat (prependWord a w) (N + 1) = a ++ prefixConcat w N := by
  induction N with
  | zero => simp [prefixConcat, prependWord]
  | succ N ih =>
    rw [prefixConcat_succ, ih, prefixConcat_succ, List.append_assoc]
    rfl

/-- `concatSeq` of `prependWord a w` prepends `a` to `concatSeq w`. -/
theorem concatSeq_prependWord_inf {α : Type*} (a : List α) {w : ℕ → List α} {u : ωSequence α}
    (hw : concatSeq w = .inf u) :
    concatSeq (prependWord a w) = .inf (a ++ω u) := by
  rw [concatSeq_eq_inf_iff] at hw ⊢
  refine ⟨fun k ↦ ?_, fun N i hi ↦ ?_⟩
  · obtain ⟨n, hn, hne⟩ := hw.1 k
    exact ⟨n + 1, by omega, hne⟩
  · cases N with
    | zero => simp at hi
    | succ N =>
      have hlen : (prefixConcat (prependWord a w) (N + 1)).length =
          a.length + (prefixConcat w N).length := by
        rw [prefixConcat_prependWord, List.length_append]
      have hget : (prefixConcat (prependWord a w) (N + 1))[i]'hi =
          (a ++ prefixConcat w N)[i]'(by rw [List.length_append, ← hlen]; exact hi) := by
        congr 1
        exact prefixConcat_prependWord a w N
      rw [hget]
      by_cases hia : i < a.length
      · rw [List.getElem_append_left hia]
        exact ωSequence.get_append_left i a u hia
      · push Not at hia
        have hiw : i - a.length < (prefixConcat w N).length := by omega
        rw [List.getElem_append_right hia, ← hw.2 N (i - a.length) hiw]
        exact ωSequence.get_append_right' hia

/-- Membership of the concatenation of `w : ℕ → List α` in an `ω`-language `L : ωLanguage α`.
Evaluates to `False` if only finitely many `w n` are nonempty. -/
def concatInL {α : Type*} (L : ωLanguage α) (w : ℕ → List α) : Prop :=
  ∃ u : ωSequence α, concatSeq w = .inf u ∧ u ∈ L

/-- Semantic characterization of `concatInL`. -/
theorem concatInL_iff {α : Type*} {L : ωLanguage α} {w : ℕ → List α} :
    concatInL L w ↔ ∃ u : ωSequence α, concatSeq w = .inf u ∧ u ∈ L :=
  Iff.rfl

/-- Characterization of `concatInL` when `concatSeq w = .inf u`. -/
theorem concatInL_iff_of_eq_inf {α : Type*} {L : ωLanguage α} {w : ℕ → List α}
    {u : ωSequence α} (hw : concatSeq w = .inf u) :
    concatInL L w ↔ u ∈ L := by
  constructor
  · rintro ⟨u', hu', hmem⟩
    rw [hw] at hu'
    cases hu'
    exact hmem
  · intro hmem
    exact ⟨u, hw, hmem⟩

/-- If `concatSeq w` is finite, `concatInL L w` is false. -/
theorem not_concatInL_of_eq_fin {α : Type*} {L : ωLanguage α} {w : ℕ → List α}
    {s : List α} (hw : concatSeq w = .fin s) :
    ¬ concatInL L w := by
  rintro ⟨u, hu, _⟩
  rw [hw] at hu
  cases hu

/-- `concatInL` is invariant under regrouping along any strictly increasing `f` with `f 0 = 0`. -/
theorem concatInL_groupSeq {α : Type*} (L : ωLanguage α) (w : ℕ → List α) {f : ℕ → ℕ}
    (hf : StrictMono f) (hf0 : f 0 = 0) :
    concatInL L (groupSeq w f) ↔ concatInL L w := by
  simp [concatInL, concatSeq_groupSeq w hf hf0]

/-! ### Neutral letters (`main.tex` Section 1, lines 178–182) -/

/-- A letter `e : α` is a neutral letter of `L : ωLanguage α` if inserting/deleting `e`
between infinitely many nonempty words does not change membership in `L`. -/
def HasNeutralLetter {α : Type*} (L : ωLanguage α) (e : α) : Prop :=
  ∀ w : ℕ → List α, HasInfNonempty w →
    (concatInL L (fun n ↦ w n ++ [e]) ↔ concatInL L w)

/-- Semantic characterization of `HasNeutralLetter`. -/
theorem hasNeutralLetter_iff {α : Type*} (L : ωLanguage α) (e : α) :
    HasNeutralLetter L e ↔
      ∀ w : ℕ → List α, HasInfNonempty w →
        (concatInL L (fun n ↦ w n ++ [e]) ↔ concatInL L w) :=
  Iff.rfl

/-- Prepending a single neutral letter `e` preserves membership in `L`. -/
theorem HasNeutralLetter.cons_iff {α : Type*} {L : ωLanguage α} {e : α}
    (he : HasNeutralLetter L e) (u : ωSequence α) :
    ωSequence.cons e u ∈ L ↔ u ∈ L := by
  let w₁ : ℕ → List α := prependWord [] (fun n ↦ [u n])
  let w₂ : ℕ → List α := prependWord [e, u 0] (fun n ↦ [u (n + 1)])
  have hinf₁ : HasInfNonempty w₁ := fun k ↦ ⟨k + 1, by omega, List.cons_ne_nil _ _⟩
  have hinf₂ : HasInfNonempty w₂ := fun k ↦ ⟨k + 1, by omega, List.cons_ne_nil _ _⟩
  have hseq₁ : concatSeq w₁ = .inf u := by
    have h := concatSeq_prependWord_inf [] (concatSeq_singleton u)
    simpa [w₁] using h
  have hseq₂ : concatSeq w₂ = .inf (ωSequence.cons e u) := by
    have h := concatSeq_prependWord_inf [e, u 0] (concatSeq_singleton u.tail)
    have heq : [e, u 0] ++ω u.tail = ωSequence.cons e u := by
      apply ωSequence.ext; intro n
      cases n with
      | zero =>
        rw [ωSequence.get_append_left (h := by simp)]
        rfl
      | succ n =>
        cases n with
        | zero =>
          rw [ωSequence.get_append_left (h := by simp)]
          rfl
        | succ n =>
          have hge : ([e, u 0] : List α).length ≤ n + 2 := by simp
          rw [ωSequence.get_append_right' hge]
          simp [ωSequence.get_tail, ωSequence.get_succ_cons]
    simpa [w₂, heq] using h
  have hsame : concatSeq (fun n ↦ w₁ n ++ [e]) = concatSeq (fun n ↦ w₂ n ++ [e]) := by
    have h1 : ∀ N, prefixConcat (fun n ↦ w₁ n ++ [e]) (N + 2) =
        prefixConcat (fun n ↦ w₂ n ++ [e]) (N + 1) := by
      intro N
      induction N with
      | zero =>
        rw [prefixConcat_succ, prefixConcat_succ, prefixConcat_zero, prefixConcat_succ,
          prefixConcat_zero]
        simp [w₁, w₂]
      | succ N ih =>
        rw [prefixConcat_succ, ih, prefixConcat_succ]
        simp [w₁, w₂]
    have hinf1' : HasInfNonempty (fun n ↦ w₁ n ++ [e]) :=
      fun k ↦ ⟨k, le_rfl, List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)⟩
    obtain ⟨v, hv⟩ := exists_concatSeq_eq_inf hinf1'
    rw [hv]
    symm
    rw [concatSeq_eq_inf_iff] at hv ⊢
    refine ⟨fun k ↦ ⟨k, le_rfl, List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)⟩,
      fun N i hi ↦ ?_⟩
    cases N with
    | zero => simp at hi
    | succ N =>
      have hi' : i < (prefixConcat (fun n ↦ w₁ n ++ [e]) (N + 2)).length := by
        rwa [h1 N]
      have hget : (prefixConcat (fun n ↦ w₂ n ++ [e]) (N + 1))[i]'hi =
          (prefixConcat (fun n ↦ w₁ n ++ [e]) (N + 2))[i]'hi' := by
        congr 1; exact (h1 N).symm
      rw [hget]
      exact hv.2 (N + 2) i hi'
  have h₁ := he w₁ hinf₁
  have h₂ := he w₂ hinf₂
  rw [concatInL_iff_of_eq_inf hseq₁] at h₁
  rw [concatInL_iff_of_eq_inf hseq₂] at h₂
  have h12 : concatInL L (fun n ↦ w₁ n ++ [e]) ↔ concatInL L (fun n ↦ w₂ n ++ [e]) := by
    simp [concatInL, hsame]
  exact h₂.symm.trans (h12.symm.trans h₁)

/-- Prepending any finite number of neutral letters preserves membership in `L`. -/
theorem HasNeutralLetter.replicate_append_iff {α : Type*} {L : ωLanguage α} {e : α}
    (he : HasNeutralLetter L e) (k : ℕ) (u : ωSequence α) :
    (List.replicate k e ++ω u) ∈ L ↔ u ∈ L := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcons : List.replicate (k + 1) e ++ω u = ωSequence.cons e (List.replicate k e ++ω u) := by
      rw [List.replicate_succ, ωSequence.cons_append_ωSequence]
    rw [hcons, he.cons_iff, ih]

/-- Inserting arbitrary finite blocks `List.replicate (k n) e` after each word `w n` preserves
membership in `L` whenever infinitely many `w n` are nonempty. -/
theorem HasNeutralLetter.insert_blocks_iff {α : Type*} {L : ωLanguage α} {e : α}
    (he : HasNeutralLetter L e) {w : ℕ → List α} (hw : HasInfNonempty w) (k : ℕ → ℕ) :
    concatInL L (fun n ↦ w n ++ List.replicate (k n) e) ↔ concatInL L w := by
  classical
  let f : ℕ → ℕ := Nat.rec 0 (fun n acc ↦ acc + (k n + 1))
  have hf_succ : ∀ n, f (n + 1) = f n + (k n + 1) := fun _ ↦ rfl
  have hf_mono : StrictMono f := strictMono_nat_of_lt_succ (fun n ↦ by rw [hf_succ]; omega)
  have hf0 : f 0 = 0 := rfl
  let s : ℕ → List α := fun j ↦
    @dite _ (∃ n, f n = j) (Classical.propDecidable _) (fun h ↦ w (Classical.choose h)) (fun _ ↦ [])
  have hgroup_s : groupSeq s f = w := by
    funext m
    rw [groupSeq, hf_succ, Nat.add_sub_cancel_left, List.range'_succ]
    have h0 : s (f m) = w m := by
      have hex : ∃ n, f n = f m := ⟨m, rfl⟩
      simp only [s, hex, ↓reduceDIte]
      congr 1
      exact hf_mono.injective (Classical.choose_spec hex)
    have hrest : (List.range' (f m + 1) (k m)).flatMap s = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro j hj
      rw [List.mem_range'] at hj
      obtain ⟨r, hr, rfl⟩ := hj
      have hno : ¬ ∃ n, f n = f m + 1 + r := by
        rintro ⟨n, hn⟩
        rcases lt_trichotomy n m with hlt | rfl | hgt
        · have := hf_mono hlt; omega
        · omega
        · have hge : f (m + 1) ≤ f n := hf_mono.monotone hgt
          rw [hf_succ] at hge; omega
      simp [s, hno]
    simp [h0, hrest]
  have hgroup_se : groupSeq (fun j ↦ s j ++ [e]) f =
      fun m ↦ w m ++ List.replicate (k m + 1) e := by
    funext m
    rw [groupSeq, hf_succ, Nat.add_sub_cancel_left, List.range'_succ]
    have h0 : s (f m) = w m := by
      have hex : ∃ n, f n = f m := ⟨m, rfl⟩
      simp only [s, hex, ↓reduceDIte]
      congr 1
      exact hf_mono.injective (Classical.choose_spec hex)
    have hrest : (List.range' (f m + 1) (k m)).flatMap (fun j ↦ s j ++ [e]) =
        List.replicate (k m) e := by
      have hmap : ∀ r < k m, s (f m + 1 + r) = [] := by
        intro r hr
        have hno : ¬ ∃ n, f n = f m + 1 + r := by
          rintro ⟨n, hn⟩
          rcases lt_trichotomy n m with hlt | rfl | hgt
          · have := hf_mono hlt; omega
          · omega
          · have hge : f (m + 1) ≤ f n := hf_mono.monotone hgt
            rw [hf_succ] at hge; omega
        simp [s, hno]
      have hgen : ∀ (a len : ℕ), (∀ r < len, s (a + r) = []) →
          (List.range' a len).flatMap (fun j ↦ s j ++ [e]) = List.replicate len e := by
        intro a len
        induction len generalizing a with
        | zero => intro _; simp
        | succ len ih =>
          intro hall
          rw [List.range'_succ, List.flatMap_cons, List.replicate_succ]
          have hfirst : s a = [] := by simpa using hall 0 (Nat.zero_lt_succ len)
          rw [hfirst, List.nil_append, List.singleton_append]
          congr 1
          exact ih (a + 1) (fun r hr ↦ by
            have := hall (r + 1) (Nat.succ_lt_succ hr)
            simpa [Nat.add_assoc, Nat.add_comm 1 r] using this)
      exact hgen (f m + 1) (k m) hmap
    rw [List.flatMap_cons, h0, hrest, List.append_assoc, List.singleton_append,
      ← List.replicate_succ]
  have hs_inf : HasInfNonempty s := by
    rw [← hasInfNonempty_groupSeq_iff s hf_mono hf0, hgroup_s]
    exact hw
  have hstep1 : concatInL L (fun n ↦ w n ++ List.replicate (k n + 1) e) ↔ concatInL L w := by
    rw [← hgroup_se, ← hgroup_s, concatInL_groupSeq L _ hf_mono hf0,
      concatInL_groupSeq L _ hf_mono hf0]
    exact he s hs_inf
  have hw'_inf : HasInfNonempty (fun n ↦ w n ++ List.replicate (k n) e) := by
    intro m
    obtain ⟨n, hn, hne⟩ := hw m
    exact ⟨n, hn, List.append_ne_nil_of_left_ne_nil hne _⟩
  have hstep2 : concatInL L (fun n ↦ w n ++ List.replicate (k n + 1) e) ↔
      concatInL L (fun n ↦ w n ++ List.replicate (k n) e) := by
    have heq : (fun n ↦ (w n ++ List.replicate (k n) e) ++ [e]) =
        (fun n ↦ w n ++ List.replicate (k n + 1) e) := by
      funext n
      rw [List.append_assoc, List.replicate_succ']
    rw [← heq]
    exact he (fun n ↦ w n ++ List.replicate (k n) e) hw'_inf
  exact hstep2.symm.trans hstep1

/-- Inserting a leading block `e^{k₀}` and arbitrary blocks `e^{k n}` after each `w n` preserves
membership in `L` whenever infinitely many `w n` are nonempty. -/
theorem HasNeutralLetter.insert_leading_and_blocks_iff {α : Type*} {L : ωLanguage α} {e : α}
    (he : HasNeutralLetter L e) (k₀ : ℕ) {w : ℕ → List α} (hw : HasInfNonempty w) (k : ℕ → ℕ) :
    concatInL L (prependWord (List.replicate k₀ e) (fun n ↦ w n ++ List.replicate (k n) e)) ↔
      concatInL L w := by
  have hw'_inf : HasInfNonempty (fun n ↦ w n ++ List.replicate (k n) e) := by
    intro m
    obtain ⟨n, hn, hne⟩ := hw m
    exact ⟨n, hn, List.append_ne_nil_of_left_ne_nil hne _⟩
  obtain ⟨u', hu'⟩ := exists_concatSeq_eq_inf hw'_inf
  have hpre := concatSeq_prependWord_inf (List.replicate k₀ e) hu'
  rw [concatInL_iff_of_eq_inf hpre, he.replicate_append_iff k₀ u',
    ← concatInL_iff_of_eq_inf hu']
  exact he.insert_blocks_iff hw k

/-- Footnote in `main.tex` (Section 1): a neutral letter is stable under inserting or deleting a
single copy of `e` at any finite position `p : ℕ`. -/
theorem HasNeutralLetter.insert_at_iff {α : Type*} {L : ωLanguage α} {e : α}
    (he : HasNeutralLetter L e) (u : ωSequence α) (p : ℕ) :
    (u.take p ++ω ωSequence.cons e (u.drop p)) ∈ L ↔ u ∈ L := by
  let w : ℕ → List α := prependWord (u.take p) (fun n ↦ [u (p + n)])
  let k : ℕ → ℕ := fun n ↦ if n = 0 then 1 else 0
  have hw_inf : HasInfNonempty w := fun m ↦ ⟨m + 1, by omega, List.cons_ne_nil _ _⟩
  have hdrop : concatSeq (fun n ↦ [u (p + n)]) = .inf (u.drop p) := by
    have h := concatSeq_singleton (u.drop p)
    simpa [ωSequence.get_drop] using h
  have hw_eq : concatSeq w = .inf u := by
    have h := concatSeq_prependWord_inf (u.take p) hdrop
    have ht : u.take p ++ω u.drop p = u := by
      apply ωSequence.ext; intro n
      by_cases hn : n < p
      · rw [ωSequence.get_append_left (h := by simpa using hn)]
        simp
      · push Not at hn
        rw [ωSequence.get_append_right' (by simpa using hn)]
        simp [ωSequence.get_drop, Nat.add_sub_of_le hn]
    simpa [w, ht] using h
  have hw'_eq : concatSeq (fun n ↦ w n ++ List.replicate (k n) e) =
      .inf (u.take p ++ω ωSequence.cons e (u.drop p)) := by
    have hfn : (fun n ↦ w n ++ List.replicate (k n) e) =
        prependWord (u.take p ++ [e]) (fun n ↦ [u (p + n)]) := by
      funext n
      cases n <;> simp [w, k, prependWord]
    rw [hfn]
    have h := concatSeq_prependWord_inf (u.take p ++ [e]) hdrop
    have heq : (u.take p ++ [e]) ++ω u.drop p = u.take p ++ω ωSequence.cons e (u.drop p) := by
      rw [ωSequence.append_append_ωSequence, ωSequence.singleton_append_ωSequence]
    simpa [heq] using h
  have hmain := he.insert_blocks_iff hw_inf k
  rw [concatInL_iff_of_eq_inf hw'_eq, concatInL_iff_of_eq_inf hw_eq] at hmain
  exact hmain

/-! ### Benchmark languages `U`, `U_strict`, `P`, and `U'` (Examples 1.2, 1.3, 1.5) -/

/-- The language `U ⊆ Bool^ω` of `ω`-words with `true`-labelled (`a`-labelled) intervals of
unbounded length (`main.tex` Example 1.2 and Section 4). -/
def langU : ωLanguage Bool :=
  ωLanguage.ofSet {u : ωSequence Bool | ∀ N : ℕ, ∃ l : ℕ, ∀ j < N, u (l + j) = true}

/-- Membership characterization for `langU`. -/
theorem mem_langU_iff {u : ωSequence Bool} :
    u ∈ langU ↔ ∀ N : ℕ, ∃ l : ℕ, ∀ j < N, u (l + j) = true :=
  Iff.rfl

/-- `u ∈ langU` implies arbitrarily long `true`-intervals starting past any threshold `M`. -/
theorem mem_langU_iff_forall_ge {u : ωSequence Bool} :
    u ∈ langU ↔ ∀ M N : ℕ, ∃ l ≥ M, ∀ j < N, u (l + j) = true := by
  constructor
  · intro hu M N
    obtain ⟨l, hl⟩ := hu (M + N)
    by_cases hM : M ≤ l
    · exact ⟨l, hM, fun j hj ↦ hl j (by omega)⟩
    · refine ⟨M, le_rfl, fun j hj ↦ ?_⟩
      have heq : M + j = l + ((M - l) + j) := by omega
      rw [heq]
      exact hl _ (by omega)
  · intro h N
    obtain ⟨l, _, hl⟩ := h 0 N
    exact ⟨l, hl⟩

/-- The strict variant `U_strict ⊆ Bool^ω` requiring infinitely many `false` (`b`) positions in
addition to unbounded `true`-blocks (`main.tex` Example 1.2 formula `{a^{k₁} b a^{k₂} ⋯}`). -/
def langUStrict : ωLanguage Bool :=
  ωLanguage.ofSet {u : ωSequence Bool |
    (∀ N : ℕ, ∃ l : ℕ, ∀ j < N, u (l + j) = true) ∧
    (∀ M : ℕ, ∃ m ≥ M, u m = false)}

/-- `langUStrict` is the intersection of `langU` with words having infinitely many `false`s. -/
theorem mem_langUStrict_iff {u : ωSequence Bool} :
    u ∈ langUStrict ↔ u ∈ langU ∧ ∀ M : ℕ, ∃ m ≥ M, u m = false :=
  Iff.rfl

/-- The all-`true` word belongs to `langU`. -/
theorem const_true_mem_langU : ωSequence.const true ∈ langU :=
  fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩

/-- The all-`true` word does not belong to `langUStrict`. -/
theorem const_true_notMem_langUStrict : ωSequence.const true ∉ langUStrict := by
  rintro ⟨_, hb⟩
  obtain ⟨m, _, hm⟩ := hb 0
  exact Bool.noConfusion hm

/-- The language `P ⊆ Bool^ω` of ultimately periodic words `w v^ω` with `v ≠ []`
(`main.tex` Example 1.3). -/
def langP : ωLanguage Bool :=
  ωLanguage.ofSet {u : ωSequence Bool |
    ∃ (w v : List Bool) (_ : v ≠ []),
      ∃ t : ωSequence Bool, concatSeq (fun _ ↦ v) = .inf t ∧ u = w ++ω t}

/-- Explicit arithmetic characterization of ultimately periodic words `u ∈ langP`. -/
theorem mem_langP_iff {u : ωSequence Bool} :
    u ∈ langP ↔ ∃ (m p : ℕ), 0 < p ∧ ∀ n ≥ m, u (n + p) = u n := by
  constructor
  · rintro ⟨w, v, hv, t, ht, rfl⟩
    have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
    refine ⟨w.length, v.length, hvpos, fun n hn ↦ ?_⟩
    rw [ωSequence.get_append_right' (by omega), ωSequence.get_append_right' hn]
    have hsub : n + v.length - w.length = (n - w.length) + v.length := by omega
    rw [hsub]
    have hfn : prependWord v (fun _ ↦ v) = fun _ ↦ v := by
      funext k; cases k <;> rfl
    have hvt : v ++ω t = t := by
      have ht' := concatSeq_prependWord_inf v ht
      rw [hfn, ht] at ht'
      exact (WordLeOmega.inf.inj ht').symm
    have hge : v.length ≤ (n - w.length) + v.length := Nat.le_add_left _ _
    have h := ωSequence.get_append_right' (xl := v) (xs := t) hge
    rw [hvt] at h
    simpa [Nat.add_sub_cancel] using h
  · rintro ⟨m, p, hp, hper⟩
    let w : List Bool := u.take m
    let v : List Bool := u.extract m (m + p)
    have hvlen : v.length = p := by
      simp [v, ωSequence.extract]
    have hvne : v ≠ [] := by
      intro h; rw [h] at hvlen; simp at hvlen; omega
    have hinf : HasInfNonempty (fun _ : ℕ ↦ v) := fun k ↦ ⟨k, le_rfl, hvne⟩
    obtain ⟨t, ht⟩ := exists_concatSeq_eq_inf hinf
    refine ⟨w, v, hvne, t, ht, ?_⟩
    have hper_mul : ∀ q r : ℕ, u (m + q * p + r) = u (m + r) := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        have heq : m + (q + 1) * p + r = (m + q * p + r) + p := by
          rw [Nat.add_mul, one_mul]; omega
        rw [heq, hper _ (by omega), ih]
    have ht_get : ∀ k : ℕ, t k = u (m + k % p) := by
      intro k
      rw [concatSeq_eq_inf_iff] at ht
      have hpref : ∀ N, prefixConcat (fun _ : ℕ ↦ v) N = (List.replicate N v).flatten := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [prefixConcat_succ, ih, List.replicate_succ', List.flatten_concat]
      have hlen : (prefixConcat (fun _ : ℕ ↦ v) (k / p + 1)).length = (k / p + 1) * p := by
        rw [hpref, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, hvlen]
      have hklt : k < (prefixConcat (fun _ : ℕ ↦ v) (k / p + 1)).length := by
        rw [hlen, Nat.add_mul, one_mul]
        have hdm : p * (k / p) + k % p = k := Nat.div_add_mod k p
        have hml : k % p < p := Nat.mod_lt k hp
        rw [Nat.mul_comm] at hdm
        omega
      rw [ht.2 (k / p + 1) k hklt]
      have hrep : ∀ (N j : ℕ) (hj : j < (prefixConcat (fun _ : ℕ ↦ v) N).length),
          (prefixConcat (fun _ : ℕ ↦ v) N)[j]'hj =
            v[j % p]'(by rw [hvlen]; exact Nat.mod_lt j hp) := by
        intro N
        induction N with
        | zero => intro j hj; simp at hj
        | succ N ih =>
          intro j hj
          have hlenN : (prefixConcat (fun _ : ℕ ↦ v) N).length = N * p := by
            rw [hpref, List.length_flatten, List.map_replicate, List.sum_replicate,
              smul_eq_mul, hvlen]
          have hsucc : (prefixConcat (fun _ : ℕ ↦ v) (N + 1))[j]'hj =
              (prefixConcat (fun _ : ℕ ↦ v) N ++ v)[j]'(by rw [← prefixConcat_succ]; exact hj) := by
            congr 1; exact prefixConcat_succ _ N
          rw [hsucc]
          by_cases hjN : j < (prefixConcat (fun _ : ℕ ↦ v) N).length
          · rw [List.getElem_append_left hjN]
            exact ih j hjN
          · push Not at hjN
            rw [List.getElem_append_right hjN]
            have hmod : j - (prefixConcat (fun _ : ℕ ↦ v) N).length = j % p := by
              rw [hlenN] at hjN ⊢
              have hjlt : j < (N + 1) * p := by
                rw [prefixConcat_succ, List.length_append, hlenN, hvlen] at hj
                rw [Nat.add_mul, one_mul]; exact hj
              have hdiv : j = N * p + (j - N * p) := by omega
              have hlt' : j - N * p < p := by
                rw [Nat.add_mul, one_mul] at hjlt; omega
              conv_rhs => rw [hdiv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt']
            congr 1
      rw [hrep (k / p + 1) k hklt]
      simp [v, ωSequence.extract]
    apply ωSequence.ext; intro n
    by_cases hn : n < m
    · rw [ωSequence.get_append_left (h := by simpa [w] using hn)]
      simp [w]
    · push Not at hn
      rw [ωSequence.get_append_right' (by simpa [w] using hn)]
      have hwlen : w.length = m := by simp [w]
      rw [hwlen, ht_get]
      have hdiv := Nat.div_add_mod (n - m) p
      have heq : n = m + (n - m) / p * p + (n - m) % p := by
        rw [Nat.mul_comm]; omega
      conv_lhs => rw [heq]
      exact hper_mul _ _

/-- The language `U' ⊆ (Option Bool)^ω` of words whose neutral-letter (`none`) erasure belongs to
`langU` (`main.tex` Example 1.5). -/
def langU' : ωLanguage (Option Bool) :=
  ωLanguage.ofSet {u : ωSequence (Option Bool) |
    concatInL langU (fun n ↦ match u n with | some b => [b] | none => [])}

/-- Membership characterization of `langU'`. -/
theorem mem_langU'_iff (u : ωSequence (Option Bool)) :
    u ∈ langU' ↔ concatInL langU (fun n ↦ match u n with | some b => [b] | none => []) := by rfl

/-- `none` is a neutral letter of `langU'`. -/
theorem hasNeutralLetter_langU' : HasNeutralLetter langU' none := by
  intro w hw
  have hmap : ∀ (v : ℕ → List (Option Bool)),
      concatSeq (fun n ↦ (v n).reduceOption) =
        match concatSeq v with
        | .fin s => .fin s.reduceOption
        | .inf u => concatSeq (fun n ↦ match u n with | some b => [b] | none => []) := by
    intro v
    cases hv : concatSeq v with
    | fin s =>
      rw [concatSeq_eq_fin_iff] at hv ⊢
      obtain ⟨N, hN, rfl⟩ := hv
      have hpref_red : ∀ M, prefixConcat (fun n ↦ (v n).reduceOption) M =
          (prefixConcat v M).reduceOption := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [prefixConcat_succ, prefixConcat_succ, ih, List.reduceOption_append]
      exact ⟨N, fun n hn ↦ by simp [hN n hn], hpref_red N⟩
    | inf u =>
      have hpref_red : ∀ N, prefixConcat (fun n ↦ (v n).reduceOption) N =
          (prefixConcat v N).reduceOption := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [prefixConcat_succ, prefixConcat_succ, ih, List.reduceOption_append]
      have htake_succ : ∀ (s : ωSequence (Option Bool)) (M : ℕ),
          s.take (M + 1) = s.take M ++ [s M] := by
        intro s M
        induction M generalizing s with
        | zero => simp [ωSequence.take]
        | succ M ih =>
          simp only [ωSequence.take, List.cons_append]
          congr 1; exact ih s.tail
      have hpref_u : ∀ M, prefixConcat (fun n ↦ match u n with | some b => [b] | none => []) M =
          (u.take M).reduceOption := by
        intro M
        induction M with
        | zero => simp [ωSequence.take]
        | succ M ih =>
          rw [prefixConcat_succ, ih, htake_succ u M, List.reduceOption_append]
          cases u M <;> simp
      have hpref_eq : ∀ N, prefixConcat v N = u.take (prefixConcat v N).length := by
        intro N
        rw [concatSeq_eq_inf_iff] at hv
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          rw [← hv.2 N i hi1]
          simp
      have hinf_iff : HasInfNonempty (fun n ↦ (v n).reduceOption) ↔
          HasInfNonempty (fun n ↦ match u n with | some b => [b] | none => []) := by
        rw [concatSeq_eq_inf_iff] at hv
        constructor
        · intro h k
          obtain ⟨N, hN⟩ := exists_lt_length_prefixConcat hv.1 k
          obtain ⟨n, hn, hne⟩ := h N
          have hmem : ∃ b, some b ∈ v n := by
            cases hr : (v n).reduceOption with
            | nil => exact False.elim (hne hr)
            | cons b bs =>
              have : b ∈ (v n).reduceOption := by rw [hr]; simp
              exact ⟨b, List.reduceOption_mem_iff.1 this⟩
          obtain ⟨b, hb⟩ := hmem
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hb
          have hlt : (prefixConcat v n).length + j < (prefixConcat v (n + 1)).length := by
            rw [prefixConcat_succ, List.length_append]; omega
          have huget : u ((prefixConcat v n).length + j) = some b := by
            rw [hv.2 (n + 1) _ hlt]
            have h1 : (prefixConcat v (n + 1))[(prefixConcat v n).length + j]'hlt =
                (prefixConcat v n ++ v n)[(prefixConcat v n).length + j]'(by
                  rw [← prefixConcat_succ]; exact hlt) := by
              congr 1; exact prefixConcat_succ v n
            rw [h1, List.getElem_append_right (Nat.le_add_right _ _)]
            simpa using hget
          have hge : k ≤ (prefixConcat v n).length + j := by
            have := length_prefixConcat_mono v hn
            omega
          exact ⟨(prefixConcat v n).length + j, hge, by simp [huget]⟩
        · intro h k
          obtain ⟨m, hm, hne⟩ := h (prefixConcat v k).length
          obtain ⟨N, hN⟩ := exists_lt_length_prefixConcat hv.1 m
          have hkn : k ≤ N := by
            by_contra hlt
            push Not at hlt
            have := length_prefixConcat_mono v (le_of_lt hlt)
            omega
          have hmem : ∃ b, u m = some b := by
            cases hu : u m with
            | none => simp [hu] at hne
            | some b => exact ⟨b, rfl⟩
          obtain ⟨b, hb⟩ := hmem
          have hsplit : prefixConcat v N = prefixConcat v k ++
              (List.range' k (N - k)).flatMap v := by
            have hr := range_eq_range_append_range' hkn
            simp [prefixConcat, hr, List.flatMap_append]
          have hmget : (prefixConcat v N)[m]'hN = some b := by
            rw [← hv.2 N m hN, hb]
          have hmem_rest : some b ∈ (List.range' k (N - k)).flatMap v := by
            have hget' : (prefixConcat v k ++ (List.range' k (N - k)).flatMap v)[m]'(by
                rw [← hsplit]; exact hN) = some b := by
              simpa [hsplit] using hmget
            rw [List.getElem_append_right hm] at hget'
            rw [← hget']
            exact List.getElem_mem _
          rw [List.mem_flatMap] at hmem_rest
          obtain ⟨n, hn, hbn⟩ := hmem_rest
          rw [List.mem_range'] at hn
          obtain ⟨r, _, rfl⟩ := hn
          simp only [one_mul] at hbn
          refine ⟨k + r, Nat.le_add_right _ _, ?_⟩
          intro hnil
          have : b ∈ (v (k + r)).reduceOption := List.reduceOption_mem_iff.2 hbn
          simp [hnil] at this
      by_cases hinf : HasInfNonempty (fun n ↦ (v n).reduceOption)
      · obtain ⟨z, hz⟩ := exists_concatSeq_eq_inf hinf
        rw [hz]
        symm
        rw [concatSeq_eq_inf_iff] at hz ⊢
        refine ⟨hinf_iff.1 hinf, fun M i hi ↦ ?_⟩
        rw [concatSeq_eq_inf_iff] at hv
        obtain ⟨N, hN⟩ := exists_lt_length_prefixConcat hv.1 M
        have hsub : u.take M <+: prefixConcat v N := by
          rw [hpref_eq N]
          have hle : M ≤ (prefixConcat v N).length := le_of_lt hN
          refine ⟨u.extract M (prefixConcat v N).length, ?_⟩
          apply List.ext_getElem
          · simp [ωSequence.extract]; omega
          · intro j hj1 hj2
            by_cases hjm : j < M
            · rw [List.getElem_append_left (by simpa using hjm)]
              simp
            · push Not at hjm
              rw [List.getElem_append_right (by simpa using hjm)]
              simp [ωSequence.extract, Nat.add_sub_of_le hjm]
        have hred_pre : (u.take M).reduceOption <+: (prefixConcat v N).reduceOption := by
          obtain ⟨rest, hrest⟩ := hsub
          refine ⟨rest.reduceOption, ?_⟩
          rw [← List.reduceOption_append, hrest]
        have hiN : i < (prefixConcat (fun n ↦ (v n).reduceOption) N).length := by
          rw [hpref_red N]
          exact lt_of_lt_of_le (by rwa [← hpref_u M]) hred_pre.length_le
        rw [hz.2 N i hiN]
        have hget1 : (prefixConcat (fun n ↦ (v n).reduceOption) N)[i]'hiN =
            ((prefixConcat v N).reduceOption)[i]'(by rw [← hpref_red N]; exact hiN) := by
          congr 1; exact hpref_red N
        have hget2 :
            (prefixConcat (fun n ↦ match u n with | some b => [b] | none => []) M)[i]'hi =
              ((u.take M).reduceOption)[i]'(by rw [← hpref_u M]; exact hi) := by
          congr 1; exact hpref_u M
        rw [hget1, hget2]
        exact (hred_pre.getElem _).symm
      · have hinf' : ¬ HasInfNonempty (fun n ↦ match u n with | some b => [b] | none => []) :=
          fun h ↦ hinf (hinf_iff.2 h)
        have hfin1 : ∃ N, ∀ n ≥ N, (v n).reduceOption = [] := by
          simpa [HasInfNonempty] using hinf
        have hfin2 : ∃ M, ∀ m ≥ M, (match u m with | some b => [b] | none => []) = [] := by
          simpa [HasInfNonempty] using hinf'
        obtain ⟨N, hN⟩ := hfin1
        obtain ⟨M, hM⟩ := hfin2
        rw [concatSeq_eq_inf_iff] at hv
        obtain ⟨N', hN'⟩ := exists_lt_length_prefixConcat hv.1 M
        let K := max N N'
        have hMK : M ≤ (prefixConcat v K).length :=
          le_trans (le_of_lt hN') (length_prefixConcat_mono v (le_max_right _ _))
        have hred_eq : (prefixConcat v K).reduceOption = (u.take M).reduceOption := by
          rw [hpref_eq K]
          have htk : u.take (prefixConcat v K).length =
              u.take M ++ u.extract M (prefixConcat v K).length := by
            apply List.ext_getElem
            · simp [ωSequence.extract]; omega
            · intro j hj1 hj2
              by_cases hjm : j < M
              · rw [List.getElem_append_left (by simpa using hjm)]
                simp
              · push Not at hjm
                rw [List.getElem_append_right (by simpa using hjm)]
                simp [ωSequence.extract, Nat.add_sub_of_le hjm]
          rw [htk, List.reduceOption_append]
          have hnil : (u.extract M (prefixConcat v K).length).reduceOption = [] := by
            rw [List.eq_nil_iff_forall_not_mem]
            intro b hb
            have hmem := List.reduceOption_mem_iff.1 hb
            obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
            have hmj := hM (M + j) (Nat.le_add_right _ _)
            have hget' : u (M + j) = some b := by simpa [ωSequence.extract] using hget
            rw [hget'] at hmj
            simp at hmj
          rw [hnil, List.append_nil]
        have h1 : concatSeq (fun n ↦ (v n).reduceOption) =
            .fin ((prefixConcat v K).reduceOption) := by
          rw [concatSeq_eq_fin_iff]
          exact ⟨K, fun n hn ↦ hN n (le_trans (le_max_left _ _) hn), hpref_red K⟩
        have h2 : concatSeq (fun n ↦ match u n with | some b => [b] | none => []) =
            .fin ((u.take M).reduceOption) := by
          rw [concatSeq_eq_fin_iff]
          exact ⟨M, hM, hpref_u M⟩
        dsimp only
        rw [h1, h2, hred_eq]
  have h1 := hmap (fun n ↦ w n ++ [none])
  have h2 := hmap w
  have heq : (fun n ↦ (w n ++ [none]).reduceOption) = (fun n ↦ (w n).reduceOption) := by
    funext n; simp [List.reduceOption_append]
  rw [heq] at h1
  obtain ⟨u₁, hu₁⟩ := exists_concatSeq_eq_inf
    (fun k ↦ ⟨k, le_rfl, List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)⟩ :
      HasInfNonempty (fun n ↦ w n ++ [none]))
  obtain ⟨u₂, hu₂⟩ := exists_concatSeq_eq_inf hw
  rw [concatInL_iff_of_eq_inf hu₁, concatInL_iff_of_eq_inf hu₂]
  rw [hu₁] at h1
  rw [hu₂] at h2
  dsimp only at h1 h2
  simp only [langU', ωLanguage.mem_def, Set.mem_ofPred_eq, concatInL]
  rw [← h1, h2]

/-! ### Full trios, arithmetic hierarchy, and loop representations (Sections 2 & 5) -/

/-- The arithmetic hierarchy of finite-word languages (`main.tex` Section 2): the least class of
languages over finite alphabets containing all recursively enumerable languages and closed under
complementation and homomorphic images. -/
inductive InArithmeticHierarchy :
    {α : Type} → [Fintype α] → [Primcodable α] → Language α → Prop where
  /-- Every recursively enumerable language belongs to the arithmetic hierarchy. -/
  | of_re {α : Type} [Fintype α] [Primcodable α] {L : Language α} (hL : REPred (· ∈ L)) :
      InArithmeticHierarchy L
  /-- Closure under complementation. -/
  | compl {α : Type} [Fintype α] [Primcodable α] {L : Language α}
      (hL : InArithmeticHierarchy L) :
      InArithmeticHierarchy Lᶜ
  /-- Closure under homomorphic images. -/
  | image {α β : Type} [Fintype α] [Primcodable α] [Fintype β] [Primcodable β]
      (h : Language.Hom α β) {L : Language α} (hL : InArithmeticHierarchy L) :
      InArithmeticHierarchy (L.image h)

/-- A class `ℒ` of finite-word languages over finite alphabets is a full trio (`main.tex`
Theorem 2.1) if it is closed under homomorphic images, inverse homomorphic images, and
intersections with regular languages. -/
structure IsFullTrio (ℒ : ∀ (α : Type) [Finite α], Set (Language α)) : Prop where
  /-- Closed under images under monoid homomorphisms. -/
  image : ∀ {α β : Type} [Finite α] [Finite β] (h : Language.Hom α β) {L : Language α},
    L ∈ ℒ α → L.image h ∈ ℒ β
  /-- Closed under inverse images under monoid homomorphisms. -/
  preimage : ∀ {α β : Type} [Finite α] [Finite β] (h : Language.Hom α β) {L : Language β},
    L ∈ ℒ β → L.preimage h ∈ ℒ α
  /-- Closed under intersections with regular languages. -/
  inter_reg : ∀ {α : Type} [Finite α] {L R : Language α},
    L ∈ ℒ α → R.IsRegular → L ⊓ R ∈ ℒ α

/-- A class `ℒ` of finite-word languages is Boolean-closed if it is closed under union and
complementation. -/
structure IsBooleanClosed (ℒ : ∀ (α : Type) [Finite α], Set (Language α)) : Prop where
  /-- Closed under binary union. -/
  union : ∀ {α : Type} [Finite α] {L₁ L₂ : Language α},
    L₁ ∈ ℒ α → L₂ ∈ ℒ α → L₁ + L₂ ∈ ℒ α
  /-- Closed under complementation. -/
  compl : ∀ {α : Type} [Finite α] {L : Language α},
    L ∈ ℒ α → Lᶜ ∈ ℒ α

/-- A homomorphism `α^{≤ ω} → β^{≤ ω}` induced by a letter map `f : α → List β`
(`main.tex` Section 5). -/
noncomputable def homLeOmega {α β : Type*} (f : α → List β) : WordLeOmega α → WordLeOmega β
  | .fin w => .fin (w.flatMap f)
  | .inf u => concatSeq (fun n ↦ f (u n))

/-- Image of a `LangLeOmega α` under `homLeOmega f`. -/
noncomputable def LangLeOmega.image {α β : Type*} (f : α → List β) (L : LangLeOmega α) :
    LangLeOmega β :=
  homLeOmega f '' L

/-- Preimage of a `LangLeOmega β` under `homLeOmega f`. -/
noncomputable def LangLeOmega.preimage {α β : Type*} (f : α → List β) (L : LangLeOmega β) :
    LangLeOmega α :=
  homLeOmega f ⁻¹' L

/-- A class `ℒ` of languages of words of length `≤ ω` is a full trio (`main.tex` Theorem 5.1)
if it is closed under homomorphic images, inverse homomorphic images, and intersections with
regular languages of length `≤ ω`. -/
structure IsFullTrioLeOmega (ℒ : ∀ (α : Type) [Finite α], Set (LangLeOmega α)) : Prop where
  /-- Closed under images under `homLeOmega`. -/
  image : ∀ {α β : Type} [Finite α] [Finite β] (f : α → List β) {L : LangLeOmega α},
    L ∈ ℒ α → L.image f ∈ ℒ β
  /-- Closed under inverse images under `homLeOmega`. -/
  preimage : ∀ {α β : Type} [Finite α] [Finite β] (f : α → List β) {L : LangLeOmega β},
    L ∈ ℒ β → L.preimage f ∈ ℒ α
  /-- Closed under intersections with regular languages of words of length `≤ ω`. -/
  inter_reg : ∀ {α : Type} [Finite α] {L R : LangLeOmega α},
    L ∈ ℒ α → R.IsRegular → L ∩ R ∈ ℒ α

/-- A class `ℒ` of languages of words of length `≤ ω` is Boolean-closed if it is closed under
union and complementation. -/
structure IsBooleanClosedLeOmega (ℒ : ∀ (α : Type) [Finite α], Set (LangLeOmega α)) : Prop where
  /-- Closed under binary union. -/
  union : ∀ {α : Type} [Finite α] {L₁ L₂ : LangLeOmega α},
    L₁ ∈ ℒ α → L₂ ∈ ℒ α → L₁ ∪ L₂ ∈ ℒ α
  /-- Closed under complementation. -/
  compl : ∀ {α : Type} [Finite α] {L : LangLeOmega α},
    L ∈ ℒ α → Lᶜ ∈ ℒ α

/-- The loop representation `{w v^ω : w ∈ α^*, v ∈ L}` of a finite-word language `L : Language α`
in `WordLeOmega α` (`main.tex` Theorem 5.1). Note that `v = []` gives `w []^ω = .fin w`, while
`v ≠ []` gives `.inf (w ++ω v^ω)`. -/
def loopRep {α : Type*} (L : Language α) : LangLeOmega α :=
  {x : WordLeOmega α | ∃ (w v : List α), v ∈ L ∧
    match concatSeq (fun _ ↦ v) with
    | .fin _ => x = .fin w
    | .inf t => x = .inf (w ++ω t)}

/-- The separator-marked loop representation `{w (# v)^ω : w ∈ (Option α)^*, v ∈ L}` over
`Option α` where `none` serves as the separator `#`. Always a pure `ω`-language since
`none :: v.map some` is nonempty even when `v = []`. -/
def markedLoopRep {α : Type*} (L : Language α) : ωLanguage (Option α) :=
  ωLanguage.ofSet {u : ωSequence (Option α) |
    ∃ (w : List (Option α)) (v : List α), v ∈ L ∧
      ∃ t : ωSequence (Option α), concatSeq (fun _ ↦ none :: v.map some) = .inf t ∧
        u = w ++ω t}

/-- Membership in `LangLeOmega.finPart`. -/
@[simp] theorem LangLeOmega.mem_finPart {α : Type*} (L : LangLeOmega α) (w : List α) :
    w ∈ L.finPart ↔ WordLeOmega.fin w ∈ L := by rfl

/-- Membership in `LangLeOmega.infPart`. -/
@[simp] theorem LangLeOmega.mem_infPart {α : Type*} (L : LangLeOmega α) (u : ωSequence α) :
    u ∈ L.infPart ↔ WordLeOmega.inf u ∈ L := by rfl

/-- Evaluation of `homLeOmega` on a finite word. -/
@[simp] theorem homLeOmega_fin {α β : Type*} (f : α → List β) (w : List α) :
    homLeOmega f (.fin w) = .fin (w.flatMap f) := by rfl

/-- Evaluation of `homLeOmega` on an infinite `ω`-word. -/
@[simp] theorem homLeOmega_inf {α β : Type*} (f : α → List β) (u : ωSequence α) :
    homLeOmega f (.inf u) = concatSeq (fun n ↦ f (u n)) := by rfl

/-- Membership in `LangLeOmega.image`. -/
theorem LangLeOmega.mem_image_iff {α β : Type*} (f : α → List β) (L : LangLeOmega α)
    (y : WordLeOmega β) :
    y ∈ L.image f ↔ ∃ x ∈ L, homLeOmega f x = y := by rfl

/-- Membership in `LangLeOmega.preimage`. -/
@[simp] theorem LangLeOmega.mem_preimage {α β : Type*} (f : α → List β) (L : LangLeOmega β)
    (x : WordLeOmega α) :
    x ∈ L.preimage f ↔ homLeOmega f x ∈ L := by rfl

/-- Membership in `loopRep`. -/
theorem mem_loopRep_iff {α : Type*} (L : Language α) (x : WordLeOmega α) :
    x ∈ loopRep L ↔ ∃ (w v : List α), v ∈ L ∧
      match concatSeq (fun _ ↦ v) with
      | .fin _ => x = .fin w
      | .inf t => x = .inf (w ++ω t) := by rfl

/-- Membership in `markedLoopRep`. -/
theorem mem_markedLoopRep_iff {α : Type*} (L : Language α) (u : ωSequence (Option α)) :
    u ∈ markedLoopRep L ↔
      ∃ (w : List (Option α)) (v : List α), v ∈ L ∧
        ∃ t : ωSequence (Option α), concatSeq (fun _ ↦ none :: v.map some) = .inf t ∧
          u = w ++ω t := by rfl

end Papers.arxiv_2002_09393
