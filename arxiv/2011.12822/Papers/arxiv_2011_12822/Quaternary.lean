module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarosław Grytczuk, Szymon Stankiewicz,
   "Square-free reducts of words", arXiv:2011.12822, https://arxiv.org/abs/2011.12822v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Words.SquareReduction

import Mathlib.Tactic.FinCases

/-!
# Quaternary Words: Exact Reduct Counts and Run-Expansion Squares

Formalization of the exact reduct-count construction and run-expansion square lemma in Section 2.2
("Words over four letters") of *Square-free reducts of words* (`arXiv:2011.12822v1`) by Jarosław
Grytczuk and Szymon Stankiewicz.

Over a four-letter alphabet `Fin 4` (`0 = a`, `1 = b`, `2 = x`, `3 = y`), we construct:
1. The words `wordS i = F W_0 F W_1 ... F W_{i-1}` (for `i ≥ 1`, and shifted `wordSFrom s i`)
   from `wordF = xabaxababx` and strictly growing square-free prefixes `wordW j` over `{a, b, y}`
   starting and ending with `y`, proving `r(wordS i) = i + 1` and infinitely many quaternary words
   with `r(W) = k` for every `k ≥ 1`.
2. The run-expansion square characterization `lemma_form_of_squares` on arbitrary alphabets.

## Main declarations

- `Papers.arxiv_2011_12822.wordF`, `wordQ`, `wordP`, `wordM`, `wInf`, `yIndex`, `wordW`,
  `wordSFrom`, `wordS`: quaternary generator words, infinite `{a, b, y}`-word, prefix indices,
  and concatenated words `S_i`.
- `Papers.arxiv_2011_12822.eq_reducts_wordSFrom`, `eq_reducts_S`,
  `squareReductCount_wordSFrom`, `squareReductCount_S`, `theorem_four_letters_k`,
  `theorem_four_letters_k_infinite`: exact characterization of `squareReducts (wordS i)`,
  `r(wordS i) = i + 1`, realizability of every positive reduct count over `Fin 4`, and infinitude
  of witnesses.
- `Papers.arxiv_2011_12822.lemma_form_of_squares`: every nonempty square infix of a positive
  run expansion of a square-free word is a power of a single letter.

## Source correspondence

- `main.tex`:
  - Section 2.2 (`lines 220–245`, exact reduct counts): `wordF`, `wordQ`, `wordP`, `wordM`,
    `wInf`, `yIndex`, `wordW`, `wordS`, `eq_reducts_wordSFrom`, `eq_reducts_S`,
    `squareReductCount_wordSFrom`, `squareReductCount_S`, `theorem_four_letters_k`.
  - Section 2.2 (`line 247`, infinitely many words per `k`): `wordSFrom`,
    `theorem_four_letters_k_infinite`.
  - Section 2.2 (`lines 251–257`, run-expansion squares): `lemma_form_of_squares`.

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2011_12822

section GeneratorsAndPrefixSequence

/-- Quaternary generator `F = xabaxababx` over `Fin 4` (`0=a, 1=b, 2=x, 3=y`). -/
def wordF : List (Fin 4) := [2, 0, 1, 0, 2, 0, 1, 0, 1, 2]
/-- Quaternary reduct `Q = xabaxabx` over `Fin 4`. -/
def wordQ : List (Fin 4) := [2, 0, 1, 0, 2, 0, 1, 2]
/-- Quaternary reduct `P = xabx` over `Fin 4`. -/
def wordP : List (Fin 4) := [2, 0, 1, 2]
/-- Quaternary intermediate word `M = xababx` over `Fin 4`. -/
def wordM : List (Fin 4) := [2, 0, 1, 0, 1, 2]

/-- Definitional unfolding of `wordF`. -/
lemma wordF_def : wordF = [2, 0, 1, 0, 2, 0, 1, 0, 1, 2] := rfl
/-- Definitional unfolding of `wordQ`. -/
lemma wordQ_def : wordQ = [2, 0, 1, 0, 2, 0, 1, 2] := rfl
/-- Definitional unfolding of `wordP`. -/
lemma wordP_def : wordP = [2, 0, 1, 2] := rfl
/-- Definitional unfolding of `wordM`. -/
lemma wordM_def : wordM = [2, 0, 1, 0, 1, 2] := rfl

/-- Infinite square-free word over `{0, 1, 3} ⊂ Fin 4` obtained by recoding
`List.ternarySquareFreeInf` (`0 ↦ 3`, `1 ↦ 0`, `2 ↦ 1`). -/
def wInf (n : ℕ) : Fin 4 :=
  match List.ternarySquareFreeInf n with
  | 0 => 3
  | 1 => 0
  | 2 => 1

/-- Definitional unfolding of `wInf`. -/
lemma wInf_def (n : ℕ) :
    wInf n = match List.ternarySquareFreeInf n with | 0 => 3 | 1 => 0 | 2 => 1 := rfl

private def recode34 : Fin 3 → Fin 4
  | 0 => 3
  | 1 => 0
  | 2 => 1

private lemma recode34_injective : Function.Injective recode34 := by decide

/-- `wInf` is square-free as a right-infinite word over `Fin 4`. -/
theorem isSquareFree_wInf : InfiniteWord.IsSquareFree wInf :=
  List.isSquareFree_ternarySquareFreeInf.comp_of_injective recode34_injective

/-- `wInf` begins with `3` (`y`). -/
@[simp, grind =]
theorem wInf_zero : wInf 0 = 3 := by
  have h0 : List.ternarySquareFreeInf 0 = 0 := by
    rw [List.ternarySquareFreeInf_def, List.thueMorseFalsePos_zero]
    dsimp only
    have h1 : TauCeti.thueMorse (0 + 1) = true := TauCeti.thueMorse_one
    have h2 : TauCeti.thueMorse (0 + 2) = true := by
      rw [show (0 + 2 : ℕ) = 2 * 1 from rfl, TauCeti.thueMorse_two_mul, TauCeti.thueMorse_one]
    simp [h1, h2]
  simp [wInf_def, h0]

private lemma recode34_ne_two (t : Fin 3) :
    (match t with | 0 => (3 : Fin 4) | 1 => 0 | 2 => 1) ≠ 2 := by
  fin_cases t <;> decide

/-- `wInf` never takes the value `2` (`x`). -/
theorem wInf_ne_two (n : ℕ) : wInf n ≠ 2 := by
  rw [wInf_def]
  exact recode34_ne_two (List.ternarySquareFreeInf n)

/-- Adjacent letters of `wInf` are always distinct. -/
theorem wInf_ne_succ (n : ℕ) : wInf n ≠ wInf (n + 1) := by
  intro heq
  have h1 : InfiniteWord.infSlice wInf n 1 = InfiniteWord.infSlice wInf (n + 1) 1 := by
    simp [heq]
  exact isSquareFree_wInf n 1 Nat.zero_lt_one h1

private lemma from2_to2_eq_self (x : Fin 4) (hx2 : x ≠ 2) (hx3 : x ≠ 3) :
    (match (match x with | 0 => (0 : Fin 2) | 1 => 1 | 2 => 0 | 3 => 0) with
      | 0 => (0 : Fin 4) | 1 => 1) = x := by
  fin_cases x <;> simp_all

/-- In every length-`4` block `{k + 1, k + 2, k + 3, k + 4}`, `wInf` takes value `3` at least
once. -/
theorem exists_wInf_eq_three_block (k : ℕ) :
    wInf (k + 1) = 3 ∨ wInf (k + 2) = 3 ∨ wInf (k + 3) = 3 ∨ wInf (k + 4) = 3 := by
  by_contra! h; rcases h with ⟨h1, h2, h3, h4⟩
  let u : List (Fin 4) := List.infSlice wInf (k + 1) 4
  have husf : u.IsSquareFree :=
    ((InfiniteWord.isSquareFree_iff_forall_infPrefix.mp isSquareFree_wInf) (k + 5)).of_infix
      (List.infSlice_infix_infPrefix wInf (k + 1) 4)
  let to2 : Fin 4 → Fin 2 | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0
  let from2 : Fin 2 → Fin 4 | 0 => 0 | 1 => 1
  have hu2_map : (u.map to2).map from2 = u := by
    rw [List.map_map]; refine List.map_congr_left (fun a ha ↦ ?_) |>.trans (List.map_id u)
    rw [List.mem_infSlice] at ha; rcases ha with ⟨j, hj4, rfl⟩
    have hjv : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    refine from2_to2_eq_self _ (wInf_ne_two _) ?_
    rcases hjv with rfl | rfl | rfl | rfl <;> simpa [Nat.add_assoc]
  have hu2_sf : (u.map to2).IsSquareFree := by
    rw [← hu2_map] at husf; exact husf.of_map
  have hle3 := List.length_le_three_of_isSquareFree_fin_two hu2_sf
  simp [u] at hle3

/-- Sequence of indices `yIndex i` where `wInf (yIndex i) = 3`, with `yIndex 0 = 0` and
`yIndex (i + 1)` the first index in `{yIndex i + 1, ..., yIndex i + 4}` taking value `3`. -/
def yIndex : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let p := yIndex i
    if wInf (p + 1) = 3 then p + 1
    else if wInf (p + 2) = 3 then p + 2
    else if wInf (p + 3) = 3 then p + 3
    else p + 4

/-- Definitional unfolding of `yIndex` at `0`. -/
@[simp, grind =] lemma yIndex_zero : yIndex 0 = 0 := rfl

/-- Definitional unfolding of `yIndex` at `i + 1`. -/
lemma yIndex_succ (i : ℕ) :
    yIndex (i + 1) =
      let p := yIndex i
      if wInf (p + 1) = 3 then p + 1
      else if wInf (p + 2) = 3 then p + 2
      else if wInf (p + 3) = 3 then p + 3
      else p + 4 := rfl

/-- At every `yIndex i`, `wInf` equals `3`. -/
@[simp]
theorem wInf_yIndex (i : ℕ) : wInf (yIndex i) = 3 := by
  induction i with
  | zero => simp
  | succ i _ =>
    rw [yIndex_succ]; dsimp only
    split_ifs with h1 h2 h3
    · exact h1
    · exact h2
    · exact h3
    · rcases exists_wInf_eq_three_block (yIndex i) with h | h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact absurd h h3
      · exact h

/-- Consecutive `yIndex` values differ by at least `2` and at most `4`. -/
theorem two_add_yIndex_le_succ (i : ℕ) : yIndex i + 2 ≤ yIndex (i + 1) := by
  have hne : wInf (yIndex i + 1) ≠ 3 := fun heq ↦
    wInf_ne_succ (yIndex i) ((wInf_yIndex i).trans heq.symm)
  rw [yIndex_succ]; dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  split_ifs <;> omega

/-- Strict monotonicity of `yIndex` at successors. -/
theorem yIndex_lt_succ (i : ℕ) : yIndex i < yIndex (i + 1) := by
  have := two_add_yIndex_le_succ i; omega

/-- Strict monotonicity of `yIndex`. -/
theorem yIndex_strictMono : StrictMono yIndex :=
  strictMono_nat_of_lt_succ yIndex_lt_succ

/-- Successive `yIndex` values increase by at most `4`. -/
theorem yIndex_succ_le_add_four (i : ℕ) : yIndex (i + 1) ≤ yIndex i + 4 := by
  rw [yIndex_succ]; dsimp only; split_ifs <;> omega

/-- No index strictly between `yIndex i` and `yIndex (i + 1)` takes value `3` in `wInf`. -/
theorem wInf_ne_three_between {i k : ℕ} (hk1 : yIndex i < k) (hk2 : k < yIndex (i + 1)) :
    wInf k ≠ 3 := by
  rw [yIndex_succ] at hk2; dsimp only at hk2
  split_ifs at hk2 with h1 h2 h3
  · omega
  · obtain rfl : k = yIndex i + 1 := by omega
    exact h1
  · rcases (by omega : k = yIndex i + 1 ∨ k = yIndex i + 2) with rfl | rfl <;> assumption
  · rcases (by omega : k = yIndex i + 1 ∨ k = yIndex i + 2 ∨ k = yIndex i + 3) with
      rfl | rfl | rfl <;> assumption

/-- Sequence `wordW i` of strictly growing square-free prefixes of `wInf` starting and ending
with `3`. -/
def wordW (i : ℕ) : List (Fin 4) := List.infPrefix wInf (yIndex i + 1)

/-- Definitional unfolding of `wordW`. -/
lemma wordW_def (i : ℕ) : wordW i = List.infPrefix wInf (yIndex i + 1) := rfl

/-- Length of `wordW i`. -/
@[simp, grind =] lemma length_wordW (i : ℕ) : (wordW i).length = yIndex i + 1 := by
  simp [wordW_def]

/-- `wordW i` is nonempty. -/
lemma wordW_ne_nil (i : ℕ) : wordW i ≠ [] := List.ne_nil_of_length_pos (by simp)

/-- `wordW i` is square-free. -/
theorem isSquareFree_wordW (i : ℕ) : (wordW i).IsSquareFree :=
  (InfiniteWord.isSquareFree_iff_forall_infPrefix.mp isSquareFree_wInf) (yIndex i + 1)

/-- `wordW i` does not contain `2` (`x`). -/
theorem two_not_mem_wordW (i : ℕ) : (2 : Fin 4) ∉ wordW i := by
  rw [wordW_def, List.mem_infPrefix]; rintro ⟨j, _, hj⟩; exact wInf_ne_two j hj

/-- `wordW i` starts with `3`. -/
@[simp] theorem head?_wordW (i : ℕ) : (wordW i).head? = some 3 := by
  rw [wordW_def, show yIndex i + 1 = 1 + yIndex i by omega, List.infPrefix_add, List.infPrefix_one,
    List.singleton_append, List.head?_cons, wInf_zero]

/-- `wordW i` ends with `3`. -/
@[simp] theorem getLast?_wordW (i : ℕ) : (wordW i).getLast? = some 3 := by
  rw [List.getLast?_eq_getElem?]; simp [wordW_def, wInf_yIndex]

/-- `wordW a` is a prefix of `wordW b` whenever `a ≤ b`. -/
theorem wordW_isPrefix_of_le {a b : ℕ} (hab : a ≤ b) : wordW a <+: wordW b :=
  List.infPrefix_prefix_of_le (Nat.add_le_add_right (yIndex_strictMono.monotone hab) 1)

/-- `wordW` has strictly increasing lengths. -/
theorem length_wordW_lt_of_lt {a b : ℕ} (hab : a < b) : (wordW a).length < (wordW b).length := by
  simpa using yIndex_strictMono hab

/-- Shifted sequence `wordSFrom s i = F W_s F W_{s+1} ... F W_{s+i-1}`. -/
def wordSFrom (s i : ℕ) : List (Fin 4) :=
  (List.range i).flatMap fun j ↦ wordF ++ wordW (s + j)

/-- Unshifted sequence `wordS i = wordSFrom 0 i = F W_0 F W_1 ... F W_{i-1}`. -/
def wordS (i : ℕ) : List (Fin 4) := wordSFrom 0 i

/-- Definitional unfolding of `wordSFrom`. -/
lemma wordSFrom_def (s i : ℕ) :
    wordSFrom s i = (List.range i).flatMap fun j ↦ wordF ++ wordW (s + j) := rfl

/-- Definitional unfolding of `wordS`. -/
lemma wordS_def (i : ℕ) : wordS i = wordSFrom 0 i := rfl

/-- `wordSFrom s 0` is empty. -/
@[simp] lemma wordSFrom_zero (s : ℕ) : wordSFrom s 0 = [] := rfl

/-- Appending one block `wordF ++ wordW (s + i)` to `wordSFrom s i`. -/
lemma wordSFrom_succ (s i : ℕ) :
    wordSFrom s (i + 1) = wordSFrom s i ++ wordF ++ wordW (s + i) := by
  simp [wordSFrom_def, List.range_succ, List.append_assoc]

/-- Base block `wordSFrom s 1 = wordF ++ wordW s`. -/
lemma wordSFrom_one (s : ℕ) : wordSFrom s 1 = wordF ++ wordW s := by
  simp [wordSFrom_def]

end GeneratorsAndPrefixSequence

section ExactReductsOfS

private def genWord : Fin 4 → List (Fin 4)
  | 0 => wordP | 1 => wordQ | 2 => wordM | 3 => wordF

private lemma genWord_ne_nil (g : Fin 4) : genWord g ≠ [] := by fin_cases g <;> decide
private lemma head?_genWord (g : Fin 4) : (genWord g).head? = some 2 := by fin_cases g <;> decide
private lemma getLast?_genWord (g : Fin 4) : (genWord g).getLast? = some 2 := by
  fin_cases g <;> decide
private lemma three_not_mem_genWord (g : Fin 4) : (3 : Fin 4) ∉ genWord g := by
  fin_cases g <;> decide
private lemma two_mem_genWord (g : Fin 4) : (2 : Fin 4) ∈ genWord g := by fin_cases g <;> decide

private lemma mem_of_getLast?_eq_some {α : Type*} {l : List α} {a : α}
    (h : l.getLast? = some a) : a ∈ l := by
  obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.mp h; rw [ht]; simp

private lemma genWord_second_ne_three (g : Fin 4) {t : List (Fin 4)}
    (ht : genWord g = [2] ++ t) : t.head? ≠ some 3 := by
  have h : ∀ a : Fin 4, ((genWord a).drop 1).head? ≠ some 3 := by decide
  have ht_eq : t = (genWord g).drop 1 := by simpa using congrArg (List.drop 1) ht.symm
  rw [ht_eq]; exact h g

private lemma genWord_penult_ne_three (g : Fin 4) {l : List (Fin 4)}
    (hl : genWord g = l ++ [2]) : l.getLast? ≠ some 3 := by
  have h : ∀ a : Fin 4, (genWord a).dropLast.getLast? ≠ some 3 := by decide
  have hl_eq : l = (genWord g).dropLast := by simpa using congrArg List.dropLast hl.symm
  rw [hl_eq]; exact h g

private lemma squareStep_genWord_aux :
    ∀ g : Fin 4, ∀ w' ∈ (genWord g).squareStepList,
      ∃ g' : Fin 4, w' = genWord g' ∧ ((g = 2 ∧ g' = 0) ∨ (g = 3 ∧ (g' = 1 ∨ g' = 2))) := by
  intro g; fin_cases g <;> decide

private lemma squareStep_genWord {g : Fin 4} {w' : List (Fin 4)}
    (h : List.SquareStep (genWord g) w') :
    ∃ g' : Fin 4, w' = genWord g' ∧ ((g = 2 ∧ g' = 0) ∨ (g = 3 ∧ (g' = 1 ∨ g' = 2))) :=
  squareStep_genWord_aux g w' (List.mem_squareStepList_iff.mpr h)

/-- Extract a prefix relation from `a ++ b = c ++ d` when `a.length ≤ c.length`. -/
lemma prefix_of_append_eq {α : Type*} {a b c d : List α}
    (h : a ++ b = c ++ d) (hlen : a.length ≤ c.length) : a <+: c := by
  have ht := congrArg (List.take a.length) h
  rw [List.take_left, List.take_append_of_le_length hlen] at ht
  have hd := List.take_append_drop a.length c; rw [← ht] at hd; exact ⟨c.drop a.length, hd⟩

private def genWordMatchOk : Bool :=
  (List.finRange 4).all fun a ↦ (List.finRange 4).all fun b ↦
    (List.range 11).all fun i ↦ (List.range 11).all fun j ↦
      let c := (genWord a).drop i
      if i ≤ (genWord a).length ∧ j ≤ (genWord b).length ∧ c = (genWord b).take j ∧
          2 ≤ c.length ∧ c.head? = some 2 ∧ c.getLast? = some 2 then
        decide (c = genWord b ∧ ((a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
          (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) ∨ (a = 3 ∧ b = 2)))
      else true

private lemma genWordMatchOk_eq_true : genWordMatchOk = true := by decide

private lemma genWord_match_pair (g₁ g₂ : Fin 4) (core : List (Fin 4))
    (hsuf : core <:+ genWord g₁) (hpref : core <+: genWord g₂)
    (hlen : 2 ≤ core.length) (hh : core.head? = some 2) (hl : core.getLast? = some 2) :
    core = genWord g₂ ∧ ((g₁ = 0 ∧ g₂ = 0) ∨ (g₁ = 1 ∧ g₂ = 1) ∨ (g₁ = 1 ∧ g₂ = 0) ∨
      (g₁ = 2 ∧ g₂ = 2) ∨ (g₁ = 3 ∧ g₂ = 3) ∨ (g₁ = 3 ∧ g₂ = 2)) := by
  rcases hsuf with ⟨l, hl_eq⟩; rcases hpref with ⟨r, hr_eq⟩
  have hdrop : core = (genWord g₁).drop l.length := by rw [← hl_eq, List.drop_left]
  have htake : core = (genWord g₂).take core.length := by
    simpa [List.take_left] using congrArg (List.take core.length) hr_eq
  have hle1 : l.length ≤ (genWord g₁).length := by
    have := congrArg List.length hl_eq; simp only [List.length_append] at this; omega
  have hle2 : core.length ≤ (genWord g₂).length := by
    have := congrArg List.length hr_eq; simp only [List.length_append] at this; omega
  have hlen1 : (genWord g₁).length ≤ 10 := by fin_cases g₁ <;> decide
  have hlen2 : (genWord g₂).length ≤ 10 := by fin_cases g₂ <;> decide
  have hok := genWordMatchOk_eq_true; simp only [genWordMatchOk, List.all_eq_true] at hok
  have hstep := hok g₁ (List.mem_finRange g₁) g₂ (List.mem_finRange g₂)
    l.length (List.mem_range.mpr (by omega)) core.length (List.mem_range.mpr (by omega))
  split_ifs at hstep with hcond
  · rw [decide_eq_true_eq] at hstep; rwa [← hdrop] at hstep
  · exact absurd ⟨hle1, hle2, hdrop.symm.trans htake, hdrop ▸ hlen, hdrop ▸ hh, hdrop ▸ hl⟩ hcond

private lemma wordF_reduces_wordM : List.SquareReduces wordF wordM :=
  .single (List.mem_squareStepList_iff.mp (by decide))
private lemma wordM_reduces_wordP : List.SquareReduces wordM wordP :=
  .single (List.mem_squareStepList_iff.mp (by decide))
private lemma wordF_reduces_wordP : List.SquareReduces wordF wordP :=
  wordF_reduces_wordM.trans wordM_reduces_wordP
private lemma wordF_reduces_wordQ : List.SquareReduces wordF wordQ :=
  .single (List.mem_squareStepList_iff.mp (by decide))

private def evalState (gs : List (Fin 4 × ℕ)) : List (Fin 4) :=
  gs.flatMap fun p ↦ genWord p.1 ++ wordW p.2

@[simp] private lemma evalState_nil : evalState [] = [] := rfl
private lemma evalState_cons (p : Fin 4 × ℕ) (gs : List (Fin 4 × ℕ)) :
    evalState (p :: gs) = genWord p.1 ++ wordW p.2 ++ evalState gs := by
  simp [evalState, List.append_assoc]
private lemma evalState_append (gs₁ gs₂ : List (Fin 4 × ℕ)) :
    evalState (gs₁ ++ gs₂) = evalState gs₁ ++ evalState gs₂ := by simp [evalState]
private lemma head?_evalState {gs : List (Fin 4 × ℕ)} (h : gs ≠ []) :
    (evalState gs).head? = some 2 := by
  rcases List.exists_cons_of_ne_nil h with ⟨p, rest, rfl⟩
  rw [evalState_cons, List.append_assoc,
    List.head?_append_of_ne_nil _ (genWord_ne_nil p.1), head?_genWord]
private lemma wordSFrom_eq_evalState (s i : ℕ) :
    wordSFrom s i = evalState ((List.range i).map fun j ↦ (3, s + j)) := by
  simp [wordSFrom_def, evalState, List.flatMap_map, genWord]
private def GoodIdx (gs : List (Fin 4 × ℕ)) : Prop := gs ≠ [] ∧ (gs.map Prod.snd).Pairwise (· < ·)
private lemma goodIdx_range (s : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    GoodIdx ((List.range i).map fun j ↦ (3, s + j)) := by
  refine ⟨by simp [Nat.ne_of_gt hi], ?_⟩; rw [List.map_map]
  exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h ↦ by
    simp only [Function.comp_def]; omega)

private lemma infix_append_of_head?_eq {α : Type*} {a : α} {A B u y v : List α}
    (ha : a ∉ y) (hB : B.head? = some a) (heq : A ++ B = u ++ y ++ v) :
    (∃ v', A = u ++ y ++ v' ∧ v = v' ++ B) ∨ (∃ u', B = u' ++ y ++ v ∧ u = A ++ u') := by
  rcases List.append_eq_append_iff.mp heq with ⟨a', huy, hB'⟩ | ⟨v', hA, hv⟩
  · rcases List.append_eq_append_iff.mp huy with ⟨d, _, ha'⟩ | ⟨c', hu_eq, ha'⟩
    · rcases eq_or_ne a' [] with rfl | ha'_ne
      · simp only [List.append_nil] at huy; simp only [List.nil_append] at hB'
        exact Or.inl ⟨[], by simp [huy], hB'.symm⟩
      · exfalso; have hhd : a'.head? = some a := by
          have := hB; rwa [hB', List.head?_append_of_ne_nil _ ha'_ne] at this
        exact ha (ha' ▸ List.mem_append_right d (List.mem_of_mem_head? hhd))
    · rw [ha', List.append_assoc] at hB'
      exact Or.inr ⟨c', by simpa [List.append_assoc] using hB', hu_eq⟩
  · exact Or.inl ⟨v', hA, hv⟩

private lemma infix_append_of_getLast?_eq {α : Type*} {a : α} {A B u y v : List α}
    (ha : a ∉ y) (hA : A.getLast? = some a) (heq : A ++ B = u ++ y ++ v) :
    (∃ v', A = u ++ y ++ v' ∧ v = v' ++ B) ∨ (∃ u', B = u' ++ y ++ v ∧ u = A ++ u') := by
  rw [List.append_assoc] at heq
  rcases List.append_eq_append_iff.mp heq with ⟨b', hu_eq, hB'⟩ | ⟨c', hA_eq, hy⟩
  · exact Or.inr ⟨b', by rwa [← List.append_assoc] at hB', hu_eq⟩
  · rcases List.append_eq_append_iff.mp hy with ⟨d, hc', hv⟩ | ⟨d, hyd, hB⟩
    · exact Or.inl ⟨d, by rw [hA_eq, hc', List.append_assoc], hv⟩
    · rcases eq_or_ne c' [] with rfl | hc'_ne
      · simp only [List.append_nil] at hA_eq; simp only [List.nil_append] at hyd
        exact Or.inr ⟨[], by simpa [hyd] using hB, by simp [hA_eq]⟩
      · exfalso; have hlast : c'.getLast? = some a := by
          have := hA; rwa [hA_eq, List.getLast?_append_of_ne_nil _ hc'_ne] at this
        exact ha (hyd ▸ List.mem_append_left d (mem_of_getLast?_eq_some hlast))

private lemma split_append_singleton {α : Type*} {c : α} {A B L R : List α}
    (heq : A ++ B = L ++ [c] ++ R) :
    (∃ gR, A = L ++ [c] ++ gR ∧ R = gR ++ B) ∨ (∃ u', B = u' ++ [c] ++ R ∧ L = A ++ u') := by
  rcases List.append_eq_append_iff.mp heq with ⟨a', hLc, hB⟩ | ⟨gR, hA, hR⟩
  · rcases eq_or_ne a' [] with rfl | ha'_ne
    · simp only [List.append_nil] at hLc; simp only [List.nil_append] at hB
      exact Or.inl ⟨[], by simp [hLc], hB.symm⟩
    · rcases List.append_eq_append_iff.mp hLc with ⟨d, rfl, ha'⟩ | ⟨d, hu, ha'⟩
      · have hlen := congrArg List.length ha'; have hpos := List.length_pos_of_ne_nil ha'_ne
        simp only [List.length_singleton, List.length_append] at hlen
        obtain rfl : d = [] := List.length_eq_zero_iff.mp (by omega)
        simp only [List.nil_append] at ha'; subst ha'; exact Or.inr ⟨[], by simp [hB], by simp⟩
      · exact Or.inr ⟨d, by rw [hB, ha', List.append_assoc], hu⟩
  · exact Or.inl ⟨gR, hA, hR⟩

/-- Concatenate a list of word pairs `(p.1, p.2)` sequentially. -/
def evalPairs (ps : List (List (Fin 4) × List (Fin 4))) : List (Fin 4) :=
  ps.flatMap fun p ↦ p.1 ++ p.2

/-- Definitional unfolding of `evalPairs`. -/
lemma evalPairs_def (ps : List (List (Fin 4) × List (Fin 4))) :
    evalPairs ps = ps.flatMap fun p ↦ p.1 ++ p.2 := rfl

/-- Definitional unfolding of `evalPairs` on `[]`. -/
@[simp] lemma evalPairs_nil : evalPairs [] = [] := rfl

/-- Definitional unfolding of `evalPairs` on `p :: ps`. -/
lemma evalPairs_cons (p : List (Fin 4) × List (Fin 4))
    (ps : List (List (Fin 4) × List (Fin 4))) :
    evalPairs (p :: ps) = p.1 ++ p.2 ++ evalPairs ps := by
  simp [evalPairs, List.append_assoc]

private lemma head?_evalPairs {ps : List (List (Fin 4) × List (Fin 4))}
    (h : ps ≠ []) (hp : ∀ p ∈ ps, p.1.head? = some 2) :
    (evalPairs ps).head? = some 2 := by
  rcases List.exists_cons_of_ne_nil h with ⟨p, rest, rfl⟩
  have hhd := hp p (by simp)
  have hne : p.1 ≠ [] := List.ne_nil_of_mem (List.mem_of_mem_head? hhd)
  rw [evalPairs_cons, List.append_assoc, List.head?_append_of_ne_nil _ hne, hhd]

/-- Locate a factor `y` not containing `3` inside `evalPairs ps` when every right component starts
and ends with `3`. -/
lemma split_evalPairs_of_three_not_mem {y : List (Fin 4)} (hy_ne : y ≠ [])
    (hy3 : (3 : Fin 4) ∉ y) :
    ∀ (ps : List (List (Fin 4) × List (Fin 4)))
      (_hp : ∀ p ∈ ps, p.2.head? = some 3 ∧ p.2.getLast? = some 3)
      {u v : List (Fin 4)}, evalPairs ps = u ++ y ++ v →
      ∃ ps₁ p ps₂, ps = ps₁ ++ p :: ps₂ ∧
        ((∃ u' v', p.1 = u' ++ y ++ v' ∧ u = evalPairs ps₁ ++ u' ∧ v = v' ++ p.2 ++ evalPairs ps₂) ∨
         (∃ u' v', p.2 = u' ++ y ++ v' ∧ u = evalPairs ps₁ ++ p.1 ++ u' ∧ v = v' ++ evalPairs ps₂))
  | [], _, u, v, heq => by
    have hlen := congrArg List.length heq; have hpos := List.length_pos_of_ne_nil hy_ne
    simp at hlen; omega
  | p :: rest, hp, u, v, heq => by
    have hp₀ := hp p (by simp)
    have hp_rest : ∀ q ∈ rest, q.2.head? = some 3 ∧ q.2.getLast? = some 3 :=
      fun q hq ↦ hp q (by simp [hq])
    rw [evalPairs_cons, List.append_assoc] at heq
    have hne₂ : p.2 ≠ [] := List.ne_nil_of_mem (List.mem_of_mem_head? hp₀.1)
    rcases infix_append_of_head?_eq hy3
        (by rw [List.head?_append_of_ne_nil _ hne₂, hp₀.1]) heq with
      ⟨v', h1, hv⟩ | ⟨u', hmid, rfl⟩
    · exact ⟨[], p, rest, rfl, Or.inl ⟨u, v', h1, by simp, by simpa [List.append_assoc] using hv⟩⟩
    · rcases infix_append_of_getLast?_eq hy3 hp₀.2 hmid with ⟨v', h2, hv⟩ | ⟨u'', hrest, hu'⟩
      · exact ⟨[], p, rest, rfl, Or.inr ⟨u', v', h2, by simp, hv⟩⟩
      · obtain ⟨ps₁, q, ps₂, hps, hc⟩ :=
          split_evalPairs_of_three_not_mem hy_ne hy3 rest hp_rest hrest
        refine ⟨p :: ps₁, q, ps₂, by simp [hps], ?_⟩
        rcases hc with ⟨u₀, v₀, h1, rfl, rfl⟩ | ⟨u₀, v₀, h2, rfl, rfl⟩
        · exact Or.inl ⟨u₀, v₀, h1, by simp [evalPairs_cons, hu', List.append_assoc], rfl⟩
        · exact Or.inr ⟨u₀, v₀, h2, by simp [evalPairs_cons, hu', List.append_assoc], rfl⟩

/-- Locate a factor `y` not containing `2` inside `evalPairs ps` when every left component starts
and ends with `2`. -/
lemma split_evalPairs_of_two_not_mem {y : List (Fin 4)} (hy_ne : y ≠ [])
    (hy2 : (2 : Fin 4) ∉ y) :
    ∀ (ps : List (List (Fin 4) × List (Fin 4)))
      (_hp : ∀ p ∈ ps, p.1.head? = some 2 ∧ p.1.getLast? = some 2)
      {u v : List (Fin 4)}, evalPairs ps = u ++ y ++ v →
      ∃ ps₁ p ps₂, ps = ps₁ ++ p :: ps₂ ∧
        ((∃ u' v', p.1 = u' ++ y ++ v' ∧ u = evalPairs ps₁ ++ u' ∧ v = v' ++ p.2 ++ evalPairs ps₂) ∨
         (∃ u' v', p.2 = u' ++ y ++ v' ∧ u = evalPairs ps₁ ++ p.1 ++ u' ∧ v = v' ++ evalPairs ps₂))
  | [], _, u, v, heq => by
    have hlen := congrArg List.length heq; have hpos := List.length_pos_of_ne_nil hy_ne
    simp at hlen; omega
  | p :: rest, hp, u, v, heq => by
    have hp₀ := hp p (by simp)
    have hp_rest : ∀ q ∈ rest, q.1.head? = some 2 ∧ q.1.getLast? = some 2 :=
      fun q hq ↦ hp q (by simp [hq])
    rw [evalPairs_cons, List.append_assoc] at heq
    rcases infix_append_of_getLast?_eq hy2 hp₀.2 heq with ⟨v', h1, hv⟩ | ⟨u', hmid, rfl⟩
    · exact ⟨[], p, rest, rfl, Or.inl ⟨u, v', h1, by simp, by simpa [List.append_assoc] using hv⟩⟩
    · rcases eq_or_ne rest [] with rfl | hrest_ne
      · simp only [evalPairs_nil, List.append_nil] at hmid
        exact ⟨[], p, [], rfl, Or.inr ⟨u', v, hmid, by simp, by simp⟩⟩
      · rcases infix_append_of_head?_eq hy2
            (head?_evalPairs hrest_ne fun q hq ↦ (hp_rest q hq).1) hmid with
          ⟨v', h2, hv⟩ | ⟨u'', hrest, hu'⟩
        · exact ⟨[], p, rest, rfl, Or.inr ⟨u', v', h2, by simp, hv⟩⟩
        · obtain ⟨ps₁, q, ps₂, hps, hc⟩ :=
            split_evalPairs_of_two_not_mem hy_ne hy2 rest hp_rest hrest
          refine ⟨p :: ps₁, q, ps₂, by simp [hps], ?_⟩
          rcases hc with ⟨u₀, v₀, h1, rfl, rfl⟩ | ⟨u₀, v₀, h2, rfl, rfl⟩
          · exact Or.inl ⟨u₀, v₀, h1, by simp [evalPairs_cons, hu', List.append_assoc], rfl⟩
          · exact Or.inr ⟨u₀, v₀, h2, by simp [evalPairs_cons, hu', List.append_assoc], rfl⟩

private lemma evalState_eq_evalPairs (gs : List (Fin 4 × ℕ)) :
    evalState gs = evalPairs (gs.map fun p ↦ (genWord p.1, wordW p.2)) := by
  simp [evalState, evalPairs, List.flatMap_map]

private lemma split_evalState_of_not_mem {y : List (Fin 4)} (hy_ne : y ≠ [])
    (hy : (2 : Fin 4) ∉ y ∨ (3 : Fin 4) ∉ y) (gs : List (Fin 4 × ℕ)) {u v : List (Fin 4)}
    (heq : evalState gs = u ++ y ++ v) :
    ∃ gs₁ p gs₂, gs = gs₁ ++ p :: gs₂ ∧
      ((∃ u' v', genWord p.1 = u' ++ y ++ v' ∧
          u = evalState gs₁ ++ u' ∧ v = v' ++ wordW p.2 ++ evalState gs₂) ∨
       (∃ u' v', wordW p.2 = u' ++ y ++ v' ∧
          u = evalState gs₁ ++ genWord p.1 ++ u' ∧ v = v' ++ evalState gs₂)) := by
  rw [evalState_eq_evalPairs] at heq
  obtain ⟨ps₁, q, ps₂, hps, hc⟩ := hy.elim
    (fun h2 ↦ split_evalPairs_of_two_not_mem hy_ne h2 _ (fun q hq ↦ by
      rw [List.mem_map] at hq; rcases hq with ⟨a, _, rfl⟩
      exact ⟨head?_genWord a.1, getLast?_genWord a.1⟩) heq)
    (fun h3 ↦ split_evalPairs_of_three_not_mem hy_ne h3 _ (fun q hq ↦ by
      rw [List.mem_map] at hq; rcases hq with ⟨a, _, rfl⟩
      exact ⟨head?_wordW a.2, getLast?_wordW a.2⟩) heq)
  obtain ⟨gs₁, gsRest, rfl, h1, h2⟩ := List.map_eq_append_iff.mp hps
  obtain ⟨p, gs₂, rfl, rfl, hps₂⟩ := List.map_eq_cons_iff.mp h2
  refine ⟨gs₁, p, gs₂, rfl, ?_⟩
  rcases hc with ⟨u', v', hg, rfl, rfl⟩ | ⟨u', v', hW, rfl, rfl⟩
  · exact Or.inl ⟨u', v', hg, by simp [evalState_eq_evalPairs, h1],
      by simp [evalState_eq_evalPairs, hps₂]⟩
  · exact Or.inr ⟨u', v', hW, by simp [evalState_eq_evalPairs, h1],
      by simp [evalState_eq_evalPairs, hps₂]⟩

private lemma split_evalState_at_two :
    ∀ (gs : List (Fin 4 × ℕ)) {L R : List (Fin 4)}, evalState gs = L ++ [2] ++ R →
      ∃ gs₁ p gs₂ gL gR, gs = gs₁ ++ p :: gs₂ ∧ genWord p.1 = gL ++ [2] ++ gR ∧
        L = evalState gs₁ ++ gL ∧ R = gR ++ wordW p.2 ++ evalState gs₂
  | [], L, R, heq => by have := congrArg List.length heq; simp at this
  | p :: rest, L, R, heq => by
    rw [evalState_cons, List.append_assoc] at heq
    rcases split_append_singleton heq with ⟨gR, hgen, hR⟩ | ⟨u', hmid, rfl⟩
    · exact ⟨[], p, rest, L, gR, rfl, hgen, by simp, by simpa [List.append_assoc] using hR⟩
    · rcases split_append_singleton hmid with ⟨_, hW, _⟩ | ⟨_, hrest, rfl⟩
      · exact absurd (hW ▸ by simp) (two_not_mem_wordW p.2)
      · obtain ⟨gs₁, q, gs₂, gL, gR, hgs, hgen, rfl, rfl⟩ := split_evalState_at_two rest hrest
        exact ⟨p :: gs₁, q, gs₂, gL, gR, by simp [hgs], hgen,
          by simp [evalState_cons, List.append_assoc], rfl⟩

private lemma eq_of_wordW_eq {a b : ℕ} (h : wordW a = wordW b) : a = b := by
  have hlen := congrArg List.length h; simp only [length_wordW] at hlen
  exact yIndex_strictMono.injective (by omega)

/-- Prefix equality when neither left part contains `c` and both right parts begin with `c`. -/
lemma eq_of_append_head?_eq {c : Fin 4} {A B C D : List (Fin 4)}
    (hA : c ∉ A) (hC : c ∉ C) (hB : B.head? = some c) (hD : D.head? = some c)
    (heq : A ++ B = C ++ D) : A = C := by
  rcases List.append_eq_append_iff.mp heq with ⟨d, rfl, hd⟩ | ⟨d, rfl, hd⟩ <;>
  · rcases eq_or_ne d [] with rfl | hne
    · simp
    · exfalso; have h1 := congrArg List.head? hd
      first
      | (rw [hB, List.head?_append_of_ne_nil _ hne] at h1
         exact hC (List.mem_append_right _ (List.mem_of_mem_head? h1.symm)))
      | (rw [hD, List.head?_append_of_ne_nil _ hne] at h1
         exact hA (List.mem_append_right _ (List.mem_of_mem_head? h1.symm)))

private lemma loc_two_wordW_two {gs : List (Fin 4 × ℕ)} {a : ℕ} {A B : List (Fin 4)}
    (heq : evalState gs = A ++ ([2] ++ wordW a ++ [2]) ++ B) :
    ∃ gs₁ p gs₂, gs = gs₁ ++ p :: gs₂ ∧ p.2 = a ∧
      A.length + 1 = (evalState gs₁ ++ genWord p.1).length := by
  obtain ⟨gs₁, p, gs₂, gL, gR, hgs, hgen, hA, hR⟩ :=
    split_evalState_at_two gs (by simpa [List.append_assoc] using heq)
  have hgR : gR = [] := by
    by_contra hgR_ne
    have hhd : (wordW a ++ [2] ++ B).head? = gR.head? := by
      rw [List.append_assoc, show [2] ++ B = 2 :: B by rfl, hR, List.append_assoc,
        List.head?_append_of_ne_nil _ hgR_ne]
    have hhd3 : (wordW a ++ [2] ++ B).head? = some 3 := by
      rw [List.append_assoc, List.head?_append_of_ne_nil _ (wordW_ne_nil a), head?_wordW]
    exact three_not_mem_genWord p.1
      (hgen ▸ List.mem_append_right _ (List.mem_of_mem_head? (hhd.symm.trans hhd3)))
  subst hgR; simp only [List.nil_append, List.append_nil] at hgen hR
  have hgs₂_ne : gs₂ ≠ [] := fun hnil ↦ by
    subst hnil; simp only [evalState_nil, List.append_nil] at hR
    exact two_not_mem_wordW p.2 (hR ▸ by simp)
  have hW_eq := eq_of_append_head?_eq (two_not_mem_wordW a) (two_not_mem_wordW p.2)
    (rfl : (2 :: B).head? = some 2) (head?_evalState hgs₂_ne) hR
  refine ⟨gs₁, p, gs₂, hgs, (eq_of_wordW_eq hW_eq).symm, ?_⟩
  rw [hA, hgen]; simp [List.length_append, Nat.add_assoc]

private lemma not_two_disjoint_wordW {gs : List (Fin 4 × ℕ)} (hgood : GoodIdx gs)
    {a : ℕ} {A M B : List (Fin 4)}
    (heq : evalState gs = A ++ ([2] ++ wordW a ++ [2]) ++ M ++ ([2] ++ wordW a ++ [2]) ++ B) :
    False := by
  obtain ⟨gs₁, p₁, gs₂, hgs1, hp1, hlen1⟩ :=
    loc_two_wordW_two (by simpa [List.append_assoc] using heq)
  obtain ⟨gs₁', p₂, gs₂', hgs2, hp2, hlen2⟩ :=
    loc_two_wordW_two (A := A ++ ([2] ++ wordW a ++ [2]) ++ M) (B := B)
      (by simpa [List.append_assoc] using heq)
  have hidx_eq : gs₁.length = gs₁'.length := hgood.2.nodup.getElem_inj_iff.mp
    ((by simp [hgs1, hp1] : (gs.map Prod.snd)[gs₁.length]'(by rw [hgs1]; simp) = a).trans
     (by simp [hgs2, hp2] : (gs.map Prod.snd)[gs₁'.length]'(by rw [hgs2]; simp) = a).symm)
  obtain ⟨h1, h2⟩ := List.append_inj (hgs1.symm.trans hgs2) hidx_eq
  rcases (⟨h1, (List.cons.inj h2).1⟩ : gs₁ = gs₁' ∧ p₁ = p₂) with ⟨rfl, rfl⟩
  rw [← hlen1] at hlen2; simp only [List.length_append, List.length_cons, List.length_nil] at hlen2
  omega

private lemma split_first_two {x : List (Fin 4)} (hx : (2 : Fin 4) ∈ x) :
    ∃ xL rest, x = xL ++ [2] ++ rest ∧ (2 : Fin 4) ∉ xL := by
  induction x with
  | nil => simp at hx
  | cons a t ih =>
    by_cases ha : a = 2
    · subst ha; exact ⟨[], t, rfl, by simp⟩
    · rcases List.mem_cons.mp hx with rfl | ht
      · exact absurd rfl ha
      · obtain ⟨xL, rest, hteq, hxL⟩ := ih ht
        exact ⟨a :: xL, rest, by simp [hteq], by simp [Ne.symm ha, hxL]⟩

private lemma split_first_last_two {x : List (Fin 4)} (hx : (2 : Fin 4) ∈ x) :
    ∃ xL core xR, x = xL ++ core ++ xR ∧ (2 : Fin 4) ∉ xL ∧ (2 : Fin 4) ∉ xR ∧
      core.head? = some 2 ∧ core.getLast? = some 2 := by
  obtain ⟨xL, rest, rfl, hxL⟩ := split_first_two hx
  obtain ⟨rR, rC, hrev, hrR⟩ := split_first_two (by simp : (2 : Fin 4) ∈ ([2] ++ rest).reverse)
  have hfwd : 2 :: rest = (rC.reverse ++ [2]) ++ rR.reverse := by
    simpa [List.append_assoc] using congrArg List.reverse hrev
  have hhead : (rC.reverse ++ [2]).head? = some 2 := by
    have h1 := congrArg List.head? hfwd
    rw [List.head?_cons, List.head?_append_of_ne_nil _ (by simp)] at h1; exact h1.symm
  refine ⟨xL, rC.reverse ++ [2], rR.reverse, ?_, hxL, by simpa using hrR, hhead, by simp⟩
  rw [List.append_assoc, show [2] ++ rest = 2 :: rest by rfl, hfwd]; simp only [List.append_assoc]

private lemma list_cons_inj_tail {α : Type*} {a : α} {l₁ l₂ : List α} (h : a :: l₁ = a :: l₂) :
    l₁ = l₂ := (List.cons.inj h).2

private lemma exists_step_of_squareStep_evalState {gs : List (Fin 4 × ℕ)} (hgood : GoodIdx gs)
    {w' : List (Fin 4)} (hstep : List.SquareStep (evalState gs) w') :
    (∃ gs₁ p gs₂ g', gs = gs₁ ++ p :: gs₂ ∧ w' = evalState (gs₁ ++ (g', p.2) :: gs₂) ∧
        ((p.1 = 2 ∧ g' = 0) ∨ (p.1 = 3 ∧ (g' = 1 ∨ g' = 2)))) ∨
    (∃ gs₁ p₁ p₂ gs₂, gs = gs₁ ++ p₁ :: p₂ :: gs₂ ∧
        w' = evalState (gs₁ ++ (p₁.1, p₂.2) :: gs₂) ∧
        ((p₁.1 = 0 ∧ p₂.1 = 0) ∨ (p₁.1 = 1 ∧ p₂.1 = 1) ∨ (p₁.1 = 1 ∧ p₂.1 = 0) ∨
         (p₁.1 = 2 ∧ p₂.1 = 2) ∨ (p₁.1 = 3 ∧ p₂.1 = 3) ∨ (p₁.1 = 3 ∧ p₂.1 = 2))) := by
  rcases hstep with ⟨u, x, v, hx_ne, hweq, rfl⟩
  have hxx_ne : x ++ x ≠ [] := List.append_ne_nil_of_left_ne_nil hx_ne x
  by_cases h23 : (2 : Fin 4) ∈ x ∧ (3 : Fin 4) ∈ x
  · rcases h23 with ⟨hx2, hx3⟩
    obtain ⟨xL, core, xR, rfl, hxL2, hxR2, hcore_h, hcore_l⟩ := split_first_last_two hx2
    have hcore_ne : core ≠ [] := List.ne_nil_of_mem (List.mem_of_mem_head? hcore_h)
    obtain ⟨coreTail, hcore_eq⟩ := List.head?_eq_some_iff.mp hcore_h
    have heq2 : evalState gs = (u ++ xL) ++ [2] ++ (coreTail ++ (xR ++ xL) ++ core ++ xR ++ v) := by
      have := hweq
      conv_rhs at this => rw [show u ++ (xL ++ core ++ xR) ++ (xL ++ core ++ xR) ++ v =
        (u ++ xL) ++ core ++ (xR ++ xL) ++ core ++ xR ++ v by simp [List.append_assoc]]
      rw [this, hcore_eq]; simp [List.append_assoc]
    obtain ⟨gs₁, p₁, gsRest, gL₁, gR₁, hgs1, hgen1, huL, htail1⟩ := split_evalState_at_two gs heq2
    have hcoreTail_le : coreTail.length ≤ gR₁.length := by
      by_contra! hgt
      have htail1a : gR₁ ++ (wordW p₁.2 ++ evalState gsRest) =
          coreTail ++ ((xR ++ xL) ++ core ++ xR ++ v) := by
        simpa [List.append_assoc] using htail1.symm
      obtain ⟨restCore, hcoreTail_split⟩ := prefix_of_append_eq htail1a hgt.le
      have hrestCore_ne : restCore ≠ [] := fun hnil ↦ by
        rw [hnil, List.append_nil] at hcoreTail_split
        have := congrArg List.length hcoreTail_split; omega
      have htail2 : restCore ++ ((xR ++ xL) ++ core ++ xR ++ v) = wordW p₁.2 ++ evalState gsRest :=
        List.append_cancel_left (by rw [← List.append_assoc, hcoreTail_split]; exact htail1a.symm)
      have hrestCore_last : restCore.getLast? = some 2 := by
        have hcl : (([2] ++ gR₁) ++ restCore).getLast? = some 2 := by
          simpa [hcoreTail_split, ← hcore_eq, List.append_assoc] using hcore_l
        rwa [List.getLast?_append_of_ne_nil _ hrestCore_ne] at hcl
      obtain ⟨_, hrcInit⟩ := List.getLast?_eq_some_iff.mp hrestCore_last
      have hW_lt : (wordW p₁.2).length < restCore.length := by
        by_contra! hle
        exact two_not_mem_wordW p₁.2 ((prefix_of_append_eq htail2 hle).subset (hrcInit ▸ by simp))
      have hgsRest_ne : gsRest ≠ [] := fun hnil ↦ by
        subst hnil; simp only [evalState_nil, List.append_nil] at htail2
        have := congrArg List.length htail2; simp only [List.length_append] at this; omega
      have htake_W : restCore.take ((wordW p₁.2).length + 1) = wordW p₁.2 ++ [2] := by
        have h1 := congrArg (List.take ((wordW p₁.2).length + 1)) htail2
        rw [List.take_append_of_le_length hW_lt, List.take_append,
          List.take_of_length_le (Nat.le_succ (wordW p₁.2).length), Nat.add_sub_cancel_left] at h1
        have hhd := head?_evalState hgsRest_ne
        rcases List.exists_cons_of_ne_nil (List.ne_nil_of_mem (List.mem_of_mem_head? hhd)) with
          ⟨e, es, hes⟩
        rw [hes, List.head?_cons, Option.some.injEq] at hhd; subst hhd; simpa [hes] using h1
      have hlast_gR : ([2] ++ gR₁).getLast? = some 2 := by
        cases gR₁ with
        | nil => simp
        | cons _ _ =>
          have hgl := getLast?_genWord p₁.1
          rwa [hgen1, List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp)] at hgl
      obtain ⟨init2, hinit2⟩ := List.getLast?_eq_some_iff.mp hlast_gR
      have hcore_eq_full : init2 ++ ([2] ++ wordW p₁.2 ++ [2]) ++
          restCore.drop ((wordW p₁.2).length + 1) = core := by
        calc init2 ++ ([2] ++ wordW p₁.2 ++ [2]) ++ restCore.drop ((wordW p₁.2).length + 1)
            = (init2 ++ [2]) ++ (restCore.take ((wordW p₁.2).length + 1) ++
                restCore.drop ((wordW p₁.2).length + 1)) := by
              rw [htake_W]; simp [List.append_assoc]
          _ = [2] ++ gR₁ ++ restCore := by rw [← hinit2, List.take_append_drop]
          _ = core := by rw [hcore_eq, ← hcoreTail_split]; simp
      exact not_two_disjoint_wordW hgood (a := p₁.2) (A := u ++ xL ++ init2)
        (M := restCore.drop ((wordW p₁.2).length + 1) ++ xR ++ xL ++ init2)
        (B := restCore.drop ((wordW p₁.2).length + 1) ++ xR ++ v)
        (by rw [hweq]; simp only [← hcore_eq_full, List.append_assoc])
    obtain ⟨gR₁', hgR₁'⟩ :=
      prefix_of_append_eq (by simpa [List.append_assoc] using htail1) hcoreTail_le
    obtain ⟨gR₁', rfl⟩ : ∃ gR₁', gR₁ = coreTail ++ gR₁' := ⟨gR₁', hgR₁'.symm⟩
    have hcore_gen1 : genWord p₁.1 = gL₁ ++ core ++ gR₁' := by
      rw [hgen1, hcore_eq]; simp [List.append_assoc]
    have htail1' : (xR ++ xL) ++ (core ++ xR ++ v) = gR₁' ++ (wordW p₁.2 ++ evalState gsRest) := by
      simpa [List.append_assoc] using List.append_cancel_left (by
        simpa [List.append_assoc] using htail1 :
        coreTail ++ ((xR ++ xL) ++ core ++ xR ++ v) =
          coreTail ++ (gR₁' ++ wordW p₁.2 ++ evalState gsRest))
    have hx3_mid : (3 : Fin 4) ∈ xR ++ xL := by
      have hnot_core : (3 : Fin 4) ∉ core := fun h ↦
        three_not_mem_genWord p₁.1 (hcore_gen1 ▸ by simp [h])
      simp only [List.mem_append] at hx3 ⊢; tauto
    have hgR₁'_empty : gR₁' = [] := by
      by_contra hgR₁'_ne
      have hgR₁'_last : gR₁'.getLast? = some 2 := by
        have hgl := getLast?_genWord p₁.1
        rwa [hcore_gen1, List.getLast?_append_of_ne_nil _ hgR₁'_ne] at hgl
      have hlt : gR₁'.length < (xR ++ xL).length := by
        by_contra! hle
        exact three_not_mem_genWord p₁.1
          (hcore_gen1 ▸ by simp [(prefix_of_append_eq htail1' hle).subset hx3_mid])
      have h2_mem_xRL := (prefix_of_append_eq htail1'.symm hlt.le).subset
        (mem_of_getLast?_eq_some hgR₁'_last)
      simp only [List.mem_append] at h2_mem_xRL
      rcases h2_mem_xRL with h | h <;> [exact hxR2 h; exact hxL2 h]
    subst hgR₁'_empty; simp only [List.nil_append, List.append_nil] at hcore_gen1 htail1'
    have hgsRest_ne : gsRest ≠ [] := fun hnil ↦ by
      subst hnil; simp only [evalState_nil, List.append_nil] at htail1'
      exact two_not_mem_wordW p₁.2 (htail1' ▸ by simp [List.mem_of_mem_head? hcore_h])
    rcases List.exists_cons_of_ne_nil hgsRest_ne with ⟨p₂, gs₂, rfl⟩
    rw [evalState_cons] at htail1'
    have hhd_c : (core ++ xR ++ v).head? = some 2 := by
      rw [List.append_assoc, List.head?_append_of_ne_nil _ hcore_ne, hcore_h]
    have hhd_g : (genWord p₂.1 ++ wordW p₂.2 ++ evalState gs₂).head? = some 2 := by
      rw [List.append_assoc, List.head?_append_of_ne_nil _ (genWord_ne_nil p₂.1), head?_genWord]
    have hxRL_eq : xR ++ xL = wordW p₁.2 := eq_of_append_head?_eq
      (by simp only [List.mem_append, not_or]; exact ⟨hxR2, hxL2⟩) (two_not_mem_wordW p₁.2)
      hhd_c hhd_g (by simpa [List.append_assoc] using htail1')
    have hcore_tail2 : core ++ (xR ++ v) = genWord p₂.1 ++ (wordW p₂.2 ++ evalState gs₂) := by
      have hmid : (xR ++ xL) ++ (core ++ (xR ++ v)) =
          wordW p₁.2 ++ (genWord p₂.1 ++ (wordW p₂.2 ++ evalState gs₂)) := by
        simpa [List.append_assoc] using htail1'
      rw [hxRL_eq] at hmid; exact List.append_cancel_left hmid
    have hcore_le2 : core.length ≤ (genWord p₂.1).length := by
      by_contra! hgt
      obtain ⟨s, hs⟩ := prefix_of_append_eq hcore_tail2.symm hgt.le
      have hs_ne : s ≠ [] := fun hnil ↦ by
        rw [hnil, List.append_nil] at hs; have := congrArg List.length hs; omega
      have h1 : s ++ (xR ++ v) = wordW p₂.2 ++ evalState gs₂ :=
        List.append_cancel_left (by rwa [← hs, List.append_assoc] at hcore_tail2)
      have hhead_s : s.head? = some 3 := by
        have h2 := congrArg List.head? h1
        rwa [List.head?_append_of_ne_nil _ hs_ne,
          List.head?_append_of_ne_nil _ (wordW_ne_nil p₂.2), head?_wordW] at h2
      exact three_not_mem_genWord p₁.1
        (hcore_gen1 ▸ by rw [← hs]; simp [List.mem_append, List.mem_of_mem_head? hhead_s])
    have hcore_pref2 : core <+: genWord p₂.1 := prefix_of_append_eq hcore_tail2 hcore_le2
    have hcore_ge2 : 2 ≤ core.length := by
      by_contra! hlt
      obtain ⟨c₀, hc₀⟩ := List.length_eq_one_iff.mp
        (by have := List.length_pos_of_ne_nil hcore_ne; omega : core.length = 1)
      subst hc₀; simp only [List.head?_singleton, Option.some.injEq] at hcore_h; subst hcore_h
      have hg_len : ∀ g : Fin 4, 4 ≤ (genWord g).length := by decide
      have hg1_len := hg_len p₁.1; have hg2_len := hg_len p₂.1
      rcases eq_or_ne xR [] with rfl | hxR_ne
      · simp only [List.nil_append] at hxRL_eq
        have hxL_ne : xL ≠ [] := by rw [hxRL_eq]; exact wordW_ne_nil p₁.2
        have hxL_last : xL.getLast? = some 3 := by rw [hxRL_eq, getLast?_wordW]
        have hgL1_ne : gL₁ ≠ [] := fun hnil ↦ by
          rw [hnil, List.nil_append] at hcore_gen1
          have := congrArg List.length hcore_gen1; simp at this; omega
        have hlast_g : gL₁.getLast? = some 3 := by
          rcases List.append_eq_append_iff.mp huL with ⟨d, _, h⟩ | ⟨d, _, h⟩
          · have h1 := congrArg List.getLast? h
            rw [List.getLast?_append_of_ne_nil _ hgL1_ne, hxL_last] at h1; exact h1.symm
          · have h1 := congrArg List.getLast? h
            rw [List.getLast?_append_of_ne_nil _ hxL_ne, hxL_last] at h1; exact h1
        exact genWord_penult_ne_three p₁.1 (hl := hcore_gen1) hlast_g
      · have hxR_head : xR.head? = some 3 := by
          have := congrArg List.head? hxRL_eq
          rw [List.head?_append_of_ne_nil _ hxR_ne, head?_wordW] at this; exact this
        rcases hcore_pref2 with ⟨t, ht⟩
        have ht_ne : t ≠ [] := fun hnil ↦ by
          rw [hnil, List.append_nil] at ht; have := congrArg List.length ht; simp at this; omega
        have heq_t : xR ++ v = t ++ wordW p₂.2 ++ evalState gs₂ := by
          rw [← ht, List.singleton_append] at hcore_tail2
          simpa [List.append_assoc] using list_cons_inj_tail hcore_tail2
        have hhead_t : t.head? = some 3 := by
          have h1 := congrArg List.head? heq_t
          rw [List.head?_append_of_ne_nil _ hxR_ne, hxR_head,
            List.append_assoc, List.head?_append_of_ne_nil _ ht_ne] at h1; exact h1.symm
        exact genWord_second_ne_three p₂.1 (ht := ht.symm) hhead_t
    obtain ⟨hcore_eq2, hpairs⟩ :=
      genWord_match_pair p₁.1 p₂.1 core ⟨gL₁, hcore_gen1.symm⟩ hcore_pref2 hcore_ge2 hcore_h hcore_l
    rw [hcore_eq2] at hcore_tail2
    have hRv : xR ++ v = wordW p₂.2 ++ evalState gs₂ := by
      simpa [List.append_assoc] using List.append_cancel_left hcore_tail2
    refine Or.inr ⟨gs₁, p₁, p₂, gs₂, hgs1, ?_, hpairs⟩
    rw [show u ++ (xL ++ core ++ xR) ++ v = (u ++ xL) ++ core ++ (xR ++ v) by
        simp [List.append_assoc],
      huL, hRv]; simp [evalState_append, evalState_cons, ← hcore_gen1, List.append_assoc]
  · have hnot23 : (2 : Fin 4) ∉ x ∨ (3 : Fin 4) ∉ x := by tauto
    obtain ⟨gs₁, p, gs₂, hgs, hcase⟩ := split_evalState_of_not_mem hxx_ne
      (by simpa [List.mem_append] using hnot23) gs (by simpa [List.append_assoc] using hweq)
    rcases hcase with ⟨u', v', hgen, rfl, rfl⟩ | ⟨u', v', hW, _, _⟩
    · obtain ⟨g', hg', htrans⟩ :=
        squareStep_genWord ⟨u', x, v', hx_ne, by simpa [List.append_assoc] using hgen, rfl⟩
      exact Or.inl ⟨gs₁, p, gs₂, g', hgs, by simp [evalState_append, evalState_cons, ← hg',
        List.append_assoc], htrans⟩
    · exact absurd ⟨u', v', by simpa [List.append_assoc] using hW.symm⟩
        (isSquareFree_wordW p.2 x hx_ne)

private def StateInv (s last : ℕ) (gs : List (Fin 4 × ℕ)) : Prop :=
  GoodIdx gs ∧ (∀ p ∈ gs, s ≤ p.2) ∧ gs.getLast?.map Prod.snd = some last

private lemma stateInv_range (s : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    StateInv s (s + i - 1) ((List.range i).map fun j ↦ (3, s + j)) := by
  refine ⟨goodIdx_range s hi, fun p hp ↦ ?_, ?_⟩
  · rw [List.mem_map] at hp; rcases hp with ⟨j, _, rfl⟩; omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat]; simp

private lemma goodIdx_replace_tag {gs₁ gs₂ : List (Fin 4 × ℕ)} {p : Fin 4 × ℕ} {g' : Fin 4}
    (hgood : GoodIdx (gs₁ ++ p :: gs₂)) : GoodIdx (gs₁ ++ (g', p.2) :: gs₂) :=
  ⟨by simp, by simpa [List.map_append] using hgood.2⟩

private lemma goodIdx_merge_pair {gs₁ gs₂ : List (Fin 4 × ℕ)} {p₁ p₂ : Fin 4 × ℕ}
    (hgood : GoodIdx (gs₁ ++ p₁ :: p₂ :: gs₂)) : GoodIdx (gs₁ ++ (p₁.1, p₂.2) :: gs₂) := by
  refine ⟨by simp, ?_⟩
  have hpw := hgood.2; simp only [List.map_append, List.map_cons, List.pairwise_append] at hpw ⊢
  refine ⟨hpw.1, (List.pairwise_cons.mp hpw.2.1).2, fun a ha b hb ↦ ?_⟩
  rcases List.mem_cons.mp hb with rfl | hb'
  · exact hpw.2.2 a ha p₂.2 (by simp)
  · exact hpw.2.2 a ha b (by simp [hb'])

private lemma stateInv_step {s last : ℕ} {gs : List (Fin 4 × ℕ)} (hinv : StateInv s last gs)
    {w' : List (Fin 4)} (hstep : List.SquareStep (evalState gs) w') :
    ∃ gs', StateInv s last gs' ∧ w' = evalState gs' := by
  rcases exists_step_of_squareStep_evalState hinv.1 hstep with
    ⟨gs₁, p, gs₂, g', rfl, rfl, _⟩ | ⟨gs₁, p₁, p₂, gs₂, rfl, rfl, _⟩
  · refine ⟨gs₁ ++ (g', p.2) :: gs₂, ⟨goodIdx_replace_tag hinv.1, fun q hq ↦ ?_, ?_⟩, rfl⟩
    · simp only [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq <;> [exact hinv.2.1 q (by simp [hq]);
        exact hinv.2.1 p (by simp); exact hinv.2.1 q (by simp [hq])]
    · cases gs₂ with
      | nil => simpa using hinv.2.2
      | cons _ _ => simpa [List.getLast?_append_of_ne_nil] using hinv.2.2
  · refine ⟨gs₁ ++ (p₁.1, p₂.2) :: gs₂, ⟨goodIdx_merge_pair hinv.1, fun q hq ↦ ?_, ?_⟩, rfl⟩
    · simp only [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq <;> [exact hinv.2.1 q (by simp [hq]);
        exact hinv.2.1 p₂ (by simp); exact hinv.2.1 q (by simp [hq])]
    · cases gs₂ with
      | nil => simpa using hinv.2.2
      | cons _ _ => simpa [List.getLast?_append_of_ne_nil] using hinv.2.2

private lemma stateInv_reduces {s last : ℕ} {gs : List (Fin 4 × ℕ)} (hinv : StateInv s last gs)
    {r : List (Fin 4)} (hred : (evalState gs).SquareReduces r) :
    ∃ gs', StateInv s last gs' ∧ r = evalState gs' := by
  induction hred with
  | refl => exact ⟨gs, hinv, rfl⟩
  | tail _ hs ih => rcases ih with ⟨gs', hinv', rfl⟩; exact stateInv_step hinv' hs

private lemma not_exists_step_of_pq_pair (g : Fin 4) (hg : g = 0 ∨ g = 1) (k : ℕ) :
    (evalState [(g, k)]).IsSquareFree := by
  rw [← not_not (a := (evalState [(g, k)]).IsSquareFree),
    List.not_isSquareFree_iff_exists_squareStep]
  rintro ⟨w', hw'⟩
  rcases exists_step_of_squareStep_evalState ⟨by simp, by simp⟩ hw' with
    ⟨gs₁, p, gs₂, g', hgs, _, htrans⟩ | ⟨gs₁, p₁, p₂, gs₂, hgs, _, _⟩
  · have hlen := congrArg List.length hgs
    simp only [List.length_cons, List.length_nil, List.length_append] at hlen
    obtain rfl : gs₁ = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [List.nil_append, List.cons.injEq] at hgs
    rcases hgs with ⟨rfl, _⟩; rcases hg with rfl | rfl <;> simp at htrans
  · have hlen := congrArg List.length hgs
    simp only [List.length_cons, List.length_nil, List.length_append] at hlen; omega

private lemma isSquareFree_wordP_wordW (k : ℕ) : (wordP ++ wordW k).IsSquareFree := by
  simpa [evalState, genWord] using not_exists_step_of_pq_pair 0 (Or.inl rfl) k

private lemma isSquareFree_wordQ_wordW (k : ℕ) : (wordQ ++ wordW k).IsSquareFree := by
  simpa [evalState, genWord] using not_exists_step_of_pq_pair 1 (Or.inr rfl) k

private lemma isSquareFree_wordP_wordW_wordQ_wordW {j k : ℕ} (hjk : j < k) :
    (wordP ++ wordW j ++ wordQ ++ wordW k).IsSquareFree := by
  rw [← not_not (a := (wordP ++ wordW j ++ wordQ ++ wordW k).IsSquareFree),
    List.not_isSquareFree_iff_exists_squareStep]
  rintro ⟨w', hw'⟩
  have hw'' : List.SquareStep (evalState [(0, j), (1, k)]) w' := by
    simpa [evalState, genWord, List.append_assoc] using hw'
  rcases exists_step_of_squareStep_evalState ⟨by simp, by simp [hjk]⟩ hw'' with
    ⟨gs₁, p, gs₂, g', hgs, _, htrans⟩ | ⟨gs₁, p₁, p₂, gs₂, hgs, _, hpairs⟩
  · have hmem : p ∈ [(0, j), (1, k)] := hgs ▸ by simp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> simp at htrans
  · have hlen := congrArg List.length hgs
    simp only [List.length_cons, List.length_nil, List.length_append] at hlen
    obtain rfl : gs₁ = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [List.nil_append, List.cons.injEq] at hgs
    rcases hgs with ⟨rfl, rfl, _⟩; simp at hpairs

private lemma squareReduces_wordW_merge {g : Fin 4} {a b : ℕ} (hab : a ≤ b) :
    List.SquareReduces (genWord g ++ wordW a ++ genWord g ++ wordW b) (genWord g ++ wordW b) := by
  obtain ⟨Y, hY⟩ := wordW_isPrefix_of_le hab; rw [← hY]
  exact .single ⟨[], genWord g ++ wordW a, Y,
    List.append_ne_nil_of_left_ne_nil (genWord_ne_nil g) _,
    by simp [List.append_assoc], by simp [List.append_assoc]⟩

private lemma wordSFrom_reduces_core (s : ℕ) : ∀ i : ℕ, 1 ≤ i →
    List.SquareReduces (wordSFrom s i) (wordP ++ wordW (s + i - 1)) ∧
    List.SquareReduces (wordSFrom s i) (wordQ ++ wordW (s + i - 1)) ∧
    ∀ j, s ≤ j → j < s + i - 1 →
      List.SquareReduces (wordSFrom s i) (wordP ++ wordW j ++ wordQ ++ wordW (s + i - 1)) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    rw [wordSFrom_one]
    exact ⟨wordF_reduces_wordP.append_right _, wordF_reduces_wordQ.append_right _,
      fun _ _ _ ↦ by omega⟩
  | succ i hi ih =>
    rcases ih with ⟨ihP, ihQ, ihPQ⟩
    have hsi : s + (i + 1) - 1 = s + i := by omega
    have hsi_prev : s + i - 1 < s + i := by omega
    rw [hsi, wordSFrom_succ, List.append_assoc (wordSFrom s i) wordF (wordW (s + i))]
    have hm0 : List.SquareReduces (wordP ++ wordW (s + i - 1) ++ wordP ++ wordW (s + i))
        (wordP ++ wordW (s + i)) := by
      simpa [genWord, List.append_assoc] using squareReduces_wordW_merge (g := 0) hsi_prev.le
    have hm1 : List.SquareReduces (wordQ ++ wordW (s + i - 1) ++ wordQ ++ wordW (s + i))
        (wordQ ++ wordW (s + i)) := by
      simpa [genWord, List.append_assoc] using squareReduces_wordW_merge (g := 1) hsi_prev.le
    refine ⟨(ihP.append (wordF_reduces_wordP.append_right _)).trans
        (by simpa [List.append_assoc] using hm0),
      (ihQ.append (wordF_reduces_wordQ.append_right _)).trans
        (by simpa [List.append_assoc] using hm1),
      fun j hj1 hj2 ↦ ?_⟩
    by_cases hlast : j = s + i - 1
    · subst hlast
      simpa [List.append_assoc] using ihP.append (wordF_reduces_wordQ.append_right (wordW (s + i)))
    · have h1 := (ihPQ j hj1 (by omega)).append (wordF_reduces_wordQ.append_right (wordW (s + i)))
      exact h1.trans (by simpa [List.append_assoc] using hm1.append_left (wordP ++ wordW j))

private lemma squareFree_evalState_shape {s last : ℕ} {gs : List (Fin 4 × ℕ)}
    (hinv : StateInv s last gs) (hsf : (evalState gs).IsSquareFree) :
    gs = [(0, last)] ∨ gs = [(1, last)] ∨ ∃ j, s ≤ j ∧ j < last ∧ gs = [(0, j), (1, last)] := by
  have htags : ∀ p ∈ gs, p.1 = 0 ∨ p.1 = 1 := by
    intro p hp; rcases List.append_of_mem hp with ⟨gs₁, gs₂, hgs⟩; by_contra! hnot
    have hp23 : p.1 = 2 ∨ p.1 = 3 := by omega
    obtain ⟨g', hg'⟩ : ∃ g' : Fin 4, List.SquareStep (genWord p.1) (genWord g') := by
      rcases hp23 with h2 | h3
      · rw [h2]; exact ⟨0, List.mem_squareStepList_iff.mp (by decide)⟩
      · rw [h3]; exact ⟨1, List.mem_squareStepList_iff.mp (by decide)⟩
    have hstep_full : List.SquareStep (evalState gs) (evalState (gs₁ ++ (g', p.2) :: gs₂)) := by
      rw [hgs, evalState_append, evalState_cons, evalState_append, evalState_cons]
      simpa [List.append_assoc] using (hg'.append_right (wordW p.2 ++ evalState gs₂)).append_left _
    exact List.not_isSquareFree_of_squareStep hstep_full hsf
  have hbad_pair : ∀ gs₁ p₁ p₂ gs₂, gs = gs₁ ++ p₁ :: p₂ :: gs₂ → p₁.1 = 0 ∧ p₂.1 = 1 := by
    intro gs₁ p₁ p₂ gs₂ hgs
    have hp1 := htags p₁ (hgs ▸ by simp); have hp2 := htags p₂ (hgs ▸ by simp)
    have hlt : p₁.2 < p₂.2 := by
      have hpw := hinv.1.2
      rw [hgs, List.map_append, List.map_cons, List.map_cons, List.pairwise_append] at hpw
      exact (List.pairwise_cons.mp hpw.2.1).1 p₂.2 (by simp)
    obtain ⟨Y, hY⟩ := wordW_isPrefix_of_le hlt.le
    by_contra! hnot
    rcases hp1 with h10 | h11 <;> rcases hp2 with h20 | h21
    · exact hsf (wordP ++ wordW p₁.2) (by simp [wordP]) ⟨evalState gs₁, Y ++ evalState gs₂, by
        rw [hgs, evalState_append, evalState_cons, evalState_cons, h10, h20]
        simp only [genWord, ← hY, List.append_assoc]⟩
    · exact hnot h10 h21
    · have hQ_split : wordQ = [2, 0, 1, 0] ++ wordP := rfl
      exact hsf (wordP ++ wordW p₁.2) (by simp [wordP])
        ⟨evalState gs₁ ++ [2, 0, 1, 0], Y ++ evalState gs₂, by
          rw [hgs, evalState_append, evalState_cons, evalState_cons, h11, h20]
          simp only [genWord, hQ_split, ← hY, List.append_assoc]⟩
    · exact hsf (wordQ ++ wordW p₁.2) (by simp [wordQ]) ⟨evalState gs₁, Y ++ evalState gs₂, by
        rw [hgs, evalState_append, evalState_cons, evalState_cons, h11, h21]
        simp only [genWord, ← hY, List.append_assoc]⟩
  rcases List.exists_cons_of_ne_nil hinv.1.1 with ⟨p₀, rest, rfl⟩
  cases rest with
  | nil =>
    have hlast : p₀.2 = last := by simpa using hinv.2.2
    rcases htags p₀ (by simp) with h0 | h1
    · exact Or.inl (by simp [Prod.ext_iff, h0, hlast])
    · exact Or.inr (Or.inl (by simp [Prod.ext_iff, h1, hlast]))
  | cons p₁ rest' =>
    cases rest' with
    | nil =>
      have hp01 := hbad_pair [] p₀ p₁ [] rfl
      have hlast : p₁.2 = last := by simpa using hinv.2.2
      have hpw := hinv.1.2; simp only [List.map_cons, List.pairwise_cons, List.mem_cons] at hpw
      exact Or.inr (Or.inr ⟨p₀.2, hinv.2.1 p₀ (by simp),
        hlast ▸ hpw.1 p₁.2 (Or.inl rfl), by simp [Prod.ext_iff, hp01.1, hp01.2, hlast]⟩)
    | cons p₂ rest'' =>
      exact absurd ((hbad_pair [] p₀ p₁ (p₂ :: rest'') rfl).2.symm.trans
        (hbad_pair [p₀] p₁ p₂ rest'' rfl).1) (by decide)

/-- Exact characterization of the square-free reducts of `wordSFrom s i` for `1 ≤ i`. -/
theorem eq_reducts_wordSFrom (s : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    (wordSFrom s i).squareReducts =
      {wordP ++ wordW (s + i - 1), wordQ ++ wordW (s + i - 1)} ∪
        {w | ∃ j, s ≤ j ∧ j < s + i - 1 ∧
          w = wordP ++ wordW j ++ wordQ ++ wordW (s + i - 1)} := by
  ext w
  rw [List.mem_squareReducts_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hred, hsf⟩
    rw [wordSFrom_eq_evalState] at hred
    obtain ⟨gs, hinv, rfl⟩ := stateInv_reduces (stateInv_range s hi) hred
    rcases squareFree_evalState_shape hinv hsf with rfl | rfl | ⟨j, hj1, hj2, rfl⟩
    · exact Or.inl (Or.inl (by simp [evalState, genWord]))
    · exact Or.inl (Or.inr (by simp [evalState, genWord]))
    · exact Or.inr ⟨j, hj1, hj2, by simp [evalState, genWord, List.append_assoc]⟩
  · obtain ⟨hP, hQ, hPQ⟩ := wordSFrom_reduces_core s i hi
    rintro ((rfl | rfl) | ⟨j, hj1, hj2, rfl⟩)
    · exact ⟨hP, isSquareFree_wordP_wordW _⟩
    · exact ⟨hQ, isSquareFree_wordQ_wordW _⟩
    · exact ⟨hPQ j hj1 hj2, isSquareFree_wordP_wordW_wordQ_wordW hj2⟩

/-- Exact characterization of the square-free reducts of `wordS i` for `1 ≤ i`. -/
theorem eq_reducts_S {i : ℕ} (hi : 1 ≤ i) :
    (wordS i).squareReducts =
      {wordP ++ wordW (i - 1), wordQ ++ wordW (i - 1)} ∪
        {w | ∃ j < i - 1, w = wordP ++ wordW j ++ wordQ ++ wordW (i - 1)} := by
  simpa [wordS_def, Nat.zero_add] using eq_reducts_wordSFrom 0 hi

/-- Exact number of distinct square-free reducts of `wordSFrom s i`: `r(wordSFrom s i) = i + 1`
for every `1 ≤ i`. -/
theorem squareReductCount_wordSFrom (s : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    (wordSFrom s i).squareReductCount = i + 1 := by
  rw [List.squareReductCount_def, eq_reducts_wordSFrom s hi]
  let last := s + i - 1
  let f : ℕ → List (Fin 4) := fun j ↦ wordP ++ wordW j ++ wordQ ++ wordW last
  have hf_inj : Set.InjOn f (Finset.Ico s last : Set ℕ) := fun j₁ _ j₂ _ heq ↦
    eq_of_wordW_eq (List.append_cancel_left
      (List.append_cancel_right (List.append_cancel_right heq)))
  have hset_eq :
      {w | ∃ j, s ≤ j ∧ j < last ∧ w = wordP ++ wordW j ++ wordQ ++ wordW last} =
        f '' (Finset.Ico s last : Set ℕ) := by
    ext w; simp only [f, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_Ico]
    exact ⟨fun ⟨j, h1, h2, h3⟩ ↦ ⟨j, ⟨h1, h2⟩, h3.symm⟩,
      fun ⟨j, ⟨h1, h2⟩, h3⟩ ↦ ⟨j, h1, h2, h3.symm⟩⟩
  rw [hset_eq]
  have hPQ_ne : wordP ++ wordW last ≠ wordQ ++ wordW last := fun h ↦ by
    have := congrArg List.length h; simp [wordP, wordQ] at this
  have hnot_mem : ∀ X : List (Fin 4), X.length ≤ 8 →
      X ++ wordW last ∉ f '' (Finset.Ico s last : Set ℕ) := by
    intro X hX ⟨j, _, hj⟩
    have := congrArg List.length hj
    simp only [f, List.length_append, wordP, wordQ, List.length_cons, List.length_nil] at this
    omega
  have hP_notin := hnot_mem wordP (by decide)
  have hQ_notin := hnot_mem wordQ (by decide)
  have hdisj : Disjoint {wordP ++ wordW last, wordQ ++ wordW last}
      (f '' (Finset.Ico s last : Set ℕ)) := by
    rw [Set.disjoint_left]; intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> assumption
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) ((Finset.finite_toSet _).image f),
    Set.ncard_pair hPQ_ne, hf_inj.ncard_image, Set.ncard_coe_finset, Nat.card_Ico]
  omega

/-- Exact number of distinct square-free reducts of `wordS i`: `r(wordS i) = i + 1`
for every `1 ≤ i`. -/
theorem squareReductCount_S {i : ℕ} (hi : 1 ≤ i) :
    (wordS i).squareReductCount = i + 1 :=
  squareReductCount_wordSFrom 0 hi

/-- For every integer `k ≥ 1`, there exists a word over `Fin 4` with exactly `k` distinct
square-free reducts. -/
theorem theorem_four_letters_k (k : ℕ) (hk : 1 ≤ k) :
    ∃ W : List (Fin 4), W.squareReductCount = k := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · exact ⟨[0], List.squareReductCount_eq_one_of_isSquareFree (List.isSquareFree_singleton 0)⟩
  · exact ⟨wordS (k - 1), by rw [squareReductCount_S (by omega)]; omega⟩

/-- For every integer `k ≥ 1`, there exist infinitely many words over `Fin 4` with exactly `k`
distinct square-free reducts. -/
theorem theorem_four_letters_k_infinite (k : ℕ) (hk : 1 ≤ k) :
    Set.Infinite {W : List (Fin 4) | W.squareReductCount = k} := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · refine Set.infinite_of_injective_forall_mem (f := fun n ↦ List.infPrefix wInf (n + 1))
      (fun _ _ hab ↦ by have := congrArg List.length hab; simp only [List.length_infPrefix,
        Nat.add_right_cancel_iff] at this; exact this)
      (fun n ↦ List.squareReductCount_eq_one_of_isSquareFree
        ((InfiniteWord.isSquareFree_iff_forall_infPrefix.mp isSquareFree_wInf) (n + 1)))
  · have hstep_len : ∀ m : ℕ, 1 ≤ m → ∀ s : ℕ,
        (wordSFrom s m).length < (wordSFrom (s + 1) m).length := by
      intro m hm s; induction m, hm using Nat.le_induction with
      | base =>
        rw [wordSFrom_one, wordSFrom_one, List.length_append, List.length_append,
          length_wordW, length_wordW]
        have := yIndex_strictMono (by omega : s < s + 1); omega
      | succ m hm ih =>
        rw [wordSFrom_succ, wordSFrom_succ, List.length_append, List.length_append,
          List.length_append, List.length_append, length_wordW, length_wordW]
        have := yIndex_strictMono (by omega : s + m < s + 1 + m); omega
    refine Set.infinite_of_injective_forall_mem (f := fun s ↦ wordSFrom s (k - 1))
      (fun _ _ hab ↦ (strictMono_nat_of_lt_succ (hstep_len (k - 1) (by omega))).injective
        (congrArg List.length hab))
      (fun s ↦ by rw [Set.mem_ofPred_eq, squareReductCount_wordSFrom s (by omega)]; omega)

end ExactReductsOfS

section FormOfSquares

/-- Every nonempty square `u ++ u` appearing as an infix of a positive run expansion of a
square-free word `w` is a positive repetition `List.replicate m w[i]` of a single letter `w[i]`. -/
theorem lemma_form_of_squares {α : Type*} {w : List α} (hw : w.IsSquareFree)
    {ρ : Fin w.length → ℕ} (hρ : ∀ i, 1 ≤ ρ i) {u : List α} (hu : u ≠ [])
    (hsq : u ++ u <:+: List.expandRuns w ρ) :
    ∃ i : Fin w.length, ∃ m : ℕ, 0 < m ∧ u = List.replicate m w[i] :=
  List.isSquare_of_infix_expandRuns hw hρ hu hsq

end FormOfSquares

end Papers.arxiv_2011_12822
