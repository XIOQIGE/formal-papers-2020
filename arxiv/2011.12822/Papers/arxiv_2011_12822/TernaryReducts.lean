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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FinCases

/-!
# Ternary Words with Many and Exponentially Many Square-Free Reducts

Formalization of Section 2.1 of *Square-free reducts of words* (`arXiv:2011.12822v1`) by
Jarosław Grytczuk and Szymon Stankiewicz, establishing the existence of ternary words over `Fin 3`
with arbitrarily many square-free reducts and an exponential lower bound on the extremal reduct
count `List.maxSquareReductCount 3 n`.

## Main declarations

- **Generators and morphisms**: `wordA`, `wordB`, `wordC`, `wordD`, `phi`, `phiAlt`, `psi`, `mu`.
- **Square-free and injective morphisms**: `phi_isSquareFree`, `phiAlt_isSquareFree`,
  `phi_expand_injective`, `phiAlt_expand_injective`, `mu_isSquareFree`, `mu_expand_injective`,
  `lemma_morphism_phi`.
- **Reduction witnesses**: `lemma_D_reduces_to_A_B` (`wordD.SquareReduces wordA` and
  `wordD.SquareReduces wordB`).
- **Doubling inequality and unbounded ternary reducts**: `inequality_psi_reducts`,
  `theorem_ternary`.
- **Ternary square-free growth and exponential reduct lower bound**: `lemma_shur`,
  `not_theorem_ternary_exponential_literal`, `not_theorem_ternary_exponential_literal_pos`,
  `theorem_ternary_exponential`, `theorem_ternary_exponential_eventually`.

## Source correspondence

- `main.tex`:
  - Section 2.1 (`lines 112–123`, `Lemma Morphism phi`): `wordA`, `wordB`, `wordC`, `phi`,
    `phiAlt`, `phi_isSquareFree`, `phiAlt_isSquareFree`, `phi_expand_injective`,
    `phiAlt_expand_injective`, `lemma_morphism_phi`.
  - `lines 125–171` (`Lemma D reduces to A,B`): `wordD`, `lemma_D_reduces_to_A_B`.
  - `lines 175–197` (`Theorem Ternary`, `Eq. (2.1)`): `psi`, `inequality_psi_reducts`,
    `theorem_ternary`.
  - `lines 201–203` (`Lemma Shur`): `lemma_shur`.
  - `lines 207–214` (`Theorem Ternary Exponential`): `mu`, `mu_isSquareFree`,
    `mu_expand_injective`, `not_theorem_ternary_exponential_literal`,
    `not_theorem_ternary_exponential_literal_pos`, `theorem_ternary_exponential`,
    `theorem_ternary_exponential_eventually`.

## Formalization Notes

- In `main.tex` (`lines 207–212`, `Theorem Ternary Exponential`),
  the literal statement claims `∃ α > 1` with `f_3(n) ≥ α ^ n` without a multiplicative constant
  `c > 0` or lower threshold `N ≤ n`; this fails at `n = 1` (where `f_3(1) = 1 < α ^ 1`),
  verified in `not_theorem_ternary_exponential_literal` and
  `not_theorem_ternary_exponential_literal_pos`. In addition, the proof (`line 211`) writes
  `W_m = (CDDD)^m` of length at most `36m` (whereas `|CDDD| = 126`) and asserts without an
  explicit coding that reducing each `DDD` yields at least `c^m` square-free words over
  `{A, B, C}` containing `m` copies of `C`. Encoding ternary square-free words via the
  `12`-uniform square-free morphism `mu` (using `4` copies of `CDDD` per letter, total length
  `504m`) repairs the construction, establishing both `c * α ^ n ≤ maxSquareReductCount 3 n`
  for all `n : ℕ` (`theorem_ternary_exponential`) and `α ^ n ≤ maxSquareReductCount 3 n` for all
  `n ≥ 1512` (`theorem_ternary_exponential_eventually`).
-/

@[expose] public section

namespace Papers.arxiv_2011_12822

section GeneratorsAndMorphisms

/-- First `18`-letter ternary generator block `A = abacabcbacabacbabc` over `Fin 3`. -/
def wordA : List (Fin 3) :=
  [0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2]
/-- Definitional unfolding of `wordA`. -/
lemma wordA_def :
    wordA = [0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2] := rfl

/-- Second `18`-letter ternary generator block `B = abacabcbacbcacbabc` over `Fin 3`. -/
def wordB : List (Fin 3) :=
  [0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2]
/-- Definitional unfolding of `wordB`. -/
lemma wordB_def :
    wordB = [0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2] := rfl

/-- Third `18`-letter ternary generator block `C = abacbcacbacabcbabc` over `Fin 3`. -/
def wordC : List (Fin 3) :=
  [0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2]
/-- Definitional unfolding of `wordC`. -/
lemma wordC_def :
    wordC = [0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2] := rfl

/-- The `36`-letter ternary word `D = abacabcbabcbabacabacacbcacbabcbababc` over `Fin 3` reducing
to both `wordA` and `wordB`. -/
def wordD : List (Fin 3) :=
  [0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 1, 0, 1, 0, 2, 0, 1,
   0, 2, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 1, 0, 1, 2]
/-- Definitional unfolding of `wordD`. -/
lemma wordD_def : wordD =
    [0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 1, 0, 1, 0, 2, 0, 1,
     0, 2, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 1, 0, 1, 2] := rfl

/-- The `18`-uniform ternary morphism `φ` mapping `0 ↦ wordA`, `1 ↦ wordB`, `2 ↦ wordC`. -/
def phi : WordMorphism (Fin 3) :=
  ⟨fun a ↦ match a with | 0 => wordA | 1 => wordB | 2 => wordC⟩
/-- Definitional unfolding of `phi`. -/
lemma phi_def :
    phi = ⟨fun a ↦ match a with | 0 => wordA | 1 => wordB | 2 => wordC⟩ := rfl
/-- Letter image characterization of `phi`. -/
lemma phi_mapLetter (a : Fin 3) :
    phi.mapLetter a = match a with | 0 => wordA | 1 => wordB | 2 => wordC := rfl
@[simp, grind =] lemma phi_mapLetter_zero : phi.mapLetter 0 = wordA := rfl
@[simp, grind =] lemma phi_mapLetter_one : phi.mapLetter 1 = wordB := rfl
@[simp, grind =] lemma phi_mapLetter_two : phi.mapLetter 2 = wordC := rfl

/-- The swapped `18`-uniform ternary morphism `φ'` mapping `0 ↦ wordB`, `1 ↦ wordA`,
`2 ↦ wordC`. -/
def phiAlt : WordMorphism (Fin 3) := ⟨fun a ↦ phi.mapLetter (Equiv.swap 0 1 a)⟩
/-- Definitional unfolding of `phiAlt`. -/
lemma phiAlt_def : phiAlt = ⟨fun a ↦ phi.mapLetter (Equiv.swap 0 1 a)⟩ := rfl
/-- Letter image characterization of `phiAlt`. -/
lemma phiAlt_mapLetter (a : Fin 3) :
    phiAlt.mapLetter a = phi.mapLetter (Equiv.swap 0 1 a) := rfl
@[simp, grind =] lemma phiAlt_mapLetter_zero : phiAlt.mapLetter 0 = wordB := rfl
@[simp, grind =] lemma phiAlt_mapLetter_one : phiAlt.mapLetter 1 = wordA := rfl
@[simp, grind =] lemma phiAlt_mapLetter_two : phiAlt.mapLetter 2 = wordC := rfl

/-- Expanding along `phiAlt` agrees with swapping `0` and `1` first and expanding along `phi`. -/
lemma phiAlt_expand_eq (w : List (Fin 3)) :
    phiAlt.expand w = phi.expand (w.map (Equiv.swap 0 1)) := by
  simp only [WordMorphism.expand_def, phiAlt_def, List.flatMap_map]

/-- The doubling morphism `ψ` mapping `0 ↦ wordD`, `1 ↦ wordD`, `2 ↦ wordC`. -/
def psi : WordMorphism (Fin 3) :=
  ⟨fun a ↦ match a with | 0 => wordD | 1 => wordD | 2 => wordC⟩
/-- Definitional unfolding of `psi`. -/
lemma psi_def :
    psi = ⟨fun a ↦ match a with | 0 => wordD | 1 => wordD | 2 => wordC⟩ := rfl
/-- Letter image characterization of `psi`. -/
lemma psi_mapLetter (a : Fin 3) :
    psi.mapLetter a = match a with | 0 => wordD | 1 => wordD | 2 => wordC := rfl
@[simp, grind =] lemma psi_mapLetter_zero : psi.mapLetter 0 = wordD := rfl
@[simp, grind =] lemma psi_mapLetter_one : psi.mapLetter 1 = wordD := rfl
@[simp, grind =] lemma psi_mapLetter_two : psi.mapLetter 2 = wordC := rfl

/-- Auxiliary `12`-uniform ternary morphism `μ` encoding each ternary letter as a word with four
`2` (`c`) markers separated by nonempty binary square-free words over `{0, 1}`. -/
def mu : WordMorphism (Fin 3) :=
  ⟨fun a ↦ match a with
    | 0 => [2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 0, 1]
    | 1 => [2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1]
    | 2 => [2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1]⟩
/-- Definitional unfolding of `mu`. -/
lemma mu_def : mu = ⟨fun a ↦ match a with
    | 0 => [2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 0, 1]
    | 1 => [2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1]
    | 2 => [2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1]⟩ := rfl
/-- Letter image characterization of `mu`. -/
lemma mu_mapLetter (a : Fin 3) : mu.mapLetter a = match a with
    | 0 => [2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 0, 1]
    | 1 => [2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1]
    | 2 => [2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1] := rfl
@[simp, grind =] lemma mu_mapLetter_zero :
    mu.mapLetter 0 = [2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 0, 1] := rfl
@[simp, grind =] lemma mu_mapLetter_one :
    mu.mapLetter 1 = [2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1] := rfl
@[simp, grind =] lemma mu_mapLetter_two :
    mu.mapLetter 2 = [2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1] := rfl

end GeneratorsAndMorphisms

section UniformMorphismSquareFree

private def listPrefixEq : ℕ → List (Fin 3) → List (Fin 3) → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => false
  | _ + 1, _ :: _, [] => false
  | k + 1, x :: xs, y :: ys => decide (x = y) && listPrefixEq k xs ys

private lemma listPrefixEq_eq_true_iff : ∀ (k : ℕ) (xs ys : List (Fin 3)),
    listPrefixEq k xs ys = true ↔ k ≤ xs.length ∧ k ≤ ys.length ∧ xs.take k = ys.take k
  | 0, _, _ => by simp [listPrefixEq]
  | _ + 1, [], _ => by simp [listPrefixEq]
  | _ + 1, _ :: _, [] => by simp [listPrefixEq]
  | k + 1, x :: xs, y :: ys => by
    simp only [listPrefixEq, Bool.and_eq_true, decide_eq_true_eq,
      listPrefixEq_eq_true_iff k xs ys, List.length_cons, List.take_succ_cons, List.cons.injEq]
    exact ⟨fun ⟨rfl, hx, hy, ht⟩ ↦ ⟨by omega, by omega, rfl, ht⟩,
      fun ⟨hx, hy, rfl, ht⟩ ↦ ⟨rfl, by omega, by omega, ht⟩⟩

private def hasPrefixSquareGo (xs : List (Fin 3)) :
    ℕ → List (Fin 3) → List (Fin 3) → Bool
  | l, y :: ys, _ :: _ :: fast =>
      listPrefixEq l xs (y :: ys) || hasPrefixSquareGo xs (l + 1) ys fast
  | _, _, _ => false

private lemma hasPrefixSquareGo_eq_true_iff (xs : List (Fin 3)) :
    ∀ (fast ys : List (Fin 3)) (l : ℕ), 0 < l → ys = xs.drop l → fast = xs.drop (2 * (l - 1)) →
      (hasPrefixSquareGo xs l ys fast = true ↔
        ∃ m : ℕ, l ≤ m ∧ 2 * m ≤ xs.length ∧ xs.take m = (xs.drop m).take m)
  | [], _, l, _, _, hfast => by
    have hlen : xs.length ≤ 2 * (l - 1) := by
      have := congrArg List.length hfast
      simp only [List.length_nil, List.length_drop] at this; omega
    simp only [hasPrefixSquareGo, Bool.false_eq_true, false_iff, not_exists, not_and]; omega
  | [_], _, l, _, _, hfast => by
    have hlen : xs.length - 2 * (l - 1) ≤ 1 := by
      have := congrArg List.length hfast
      simp only [List.length_cons, List.length_nil, List.length_drop] at this; omega
    simp only [hasPrefixSquareGo, Bool.false_eq_true, false_iff, not_exists, not_and]; omega
  | _ :: _ :: _, [], l, _, hys, _ => by
    have hlen : xs.length ≤ l := by
      have := congrArg List.length hys
      simp only [List.length_nil, List.length_drop] at this; omega
    simp only [hasPrefixSquareGo, Bool.false_eq_true, false_iff, not_exists, not_and]; omega
  | a₁ :: a₂ :: fast', y :: ys', l, hl, hys, hfast => by
    have h2l : 2 * l ≤ xs.length := by
      have := congrArg List.length hfast
      simp only [List.length_cons, List.length_drop] at this; omega
    have hys' : ys' = xs.drop (l + 1) := by
      have h1 : (y :: ys').drop 1 = ys' := rfl; rw [← h1, hys, List.drop_drop]
    have hfast' : fast' = xs.drop (2 * (l + 1 - 1)) := by
      have h1 : (a₁ :: a₂ :: fast').drop 2 = fast' := rfl
      rw [← h1, hfast, List.drop_drop]; congr 1; omega
    have ih := hasPrefixSquareGo_eq_true_iff xs fast' ys' (l + 1) (by omega) hys' hfast'
    simp only [hasPrefixSquareGo, Bool.or_eq_true, ih, listPrefixEq_eq_true_iff]
    constructor
    · rintro (⟨_, _, ht⟩ | ⟨m, hm, hm2, ht⟩)
      · exact ⟨l, le_rfl, h2l, by rwa [← hys]⟩
      · exact ⟨m, by omega, hm2, ht⟩
    · rintro ⟨m, hm, hm2, ht⟩
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact Or.inl ⟨by omega, by rw [hys, List.length_drop]; omega, by rwa [hys]⟩
      · exact Or.inr ⟨m, hlt, hm2, ht⟩

private def hasSquareBool : List (Fin 3) → Bool
  | [] => false
  | x :: xs => hasPrefixSquareGo (x :: xs) 1 xs (x :: xs) || hasSquareBool xs

private lemma hasSquareBool_eq_false_iff :
    ∀ w : List (Fin 3), hasSquareBool w = false ↔ w.IsSquareFree
  | [] => by simp [hasSquareBool]
  | x :: xs => by
    have ih := hasSquareBool_eq_false_iff xs
    simp only [hasSquareBool, Bool.or_eq_false_iff, ih]
    rw [← Bool.not_eq_true,
      hasPrefixSquareGo_eq_true_iff (x :: xs) (x :: xs) xs 1 Nat.zero_lt_one rfl rfl,
      List.isSquareFree_iff_forall_indices (w := x :: xs)]
    constructor
    · rintro ⟨h0, hxs⟩ i hi l _ hl_pos hbound heq
      cases i with
      | zero =>
        simp only [List.drop_zero, Nat.zero_add] at heq hbound
        exact h0 ⟨l, hl_pos, hbound, heq⟩
      | succ i' =>
        simp only [List.length_cons] at hi hbound
        rw [List.drop_succ_cons, show i' + 1 + l = i' + l + 1 by omega,
          List.drop_succ_cons] at heq
        exact (List.isSquareFree_iff_forall_indices.mp hxs) i' (by omega) l
          (by omega) hl_pos (by omega) heq
    · intro hw
      refine ⟨fun ⟨m, hm_pos, hm2, htake⟩ ↦ hw 0 (by simp) m (by omega) hm_pos
          (by simpa using hm2) (by simpa using htake), ?_⟩
      rw [List.isSquareFree_iff_forall_indices]
      intro i hi l _ hl_pos hbound heq
      refine hw (i + 1) (by simp only [List.length_cons]; omega) l
        (by simp only [List.length_cons]; omega) hl_pos
        (by simp only [List.length_cons]; omega) ?_
      simpa only [List.drop_succ_cons, show i + 1 + l = i + l + 1 by omega] using heq

private def wordsOfLenAux : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | n + 1 =>
    (wordsOfLenAux n).flatMap fun w ↦ ([0, 1, 2] : List (Fin 3)).map fun c ↦ c :: w

private lemma mem_wordsOfLenAux_iff :
    ∀ {n : ℕ} {w : List (Fin 3)}, w ∈ wordsOfLenAux n ↔ w.length = n
  | 0, w => by simp [wordsOfLenAux, List.length_eq_zero_iff]
  | n + 1, w => by
    simp only [wordsOfLenAux, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨u, hu, c, _, rfl⟩
      rw [List.length_cons, (mem_wordsOfLenAux_iff (n := n) (w := u)).mp hu]
    · intro hw
      rcases w with _ | ⟨c, u⟩
      · simp at hw
      · refine ⟨u, (mem_wordsOfLenAux_iff (n := n) (w := u)).mpr (by simpa using hw), c, ?_, rfl⟩
        fin_cases c <;> simp

private def sfWordsLe4 : List (List (Fin 3)) :=
  ([1, 2, 3, 4].flatMap wordsOfLenAux).filter fun w ↦ !hasSquareBool w

private lemma mem_sfWordsLe4_iff {w : List (Fin 3)} :
    w ∈ sfWordsLe4 ↔ 1 ≤ w.length ∧ w.length ≤ 4 ∧ w.IsSquareFree := by
  simp only [sfWordsLe4, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, Bool.not_eq_true', mem_wordsOfLenAux_iff, hasSquareBool_eq_false_iff]
  constructor
  · rintro ⟨⟨k, hk, hlen⟩, hsf⟩
    rcases hk with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega, hsf⟩
  · rintro ⟨h1, h4, hsf⟩
    refine ⟨⟨w.length, ?_, rfl⟩, hsf⟩
    interval_cases w.length <;> simp

private lemma length_expand_uniform (m : WordMorphism (Fin 3)) (B : ℕ)
    (hB : ∀ a : Fin 3, (m.mapLetter a).length = B) :
    ∀ v : List (Fin 3), (m.expand v).length = B * v.length
  | [] => by simp
  | a :: t => by
    rw [WordMorphism.expand_cons, List.length_append, hB a,
      length_expand_uniform m B hB t, List.length_cons, Nat.mul_succ, Nat.add_comm]

private lemma expand_take_mul (m : WordMorphism (Fin 3)) (B : ℕ)
    (hB : ∀ a : Fin 3, (m.mapLetter a).length = B) (v : List (Fin 3)) {n : ℕ}
    (hn : n ≤ v.length) : (m.expand v).take (B * n) = m.expand (v.take n) := by
  conv_lhs => rw [← List.take_append_drop n v, WordMorphism.expand_append]
  rw [List.take_left' (by rw [length_expand_uniform m B hB, List.length_take_of_le hn])]

private lemma expand_drop_mul (m : WordMorphism (Fin 3)) (B : ℕ)
    (hB : ∀ a : Fin 3, (m.mapLetter a).length = B) (v : List (Fin 3)) {k : ℕ}
    (hk : k ≤ v.length) : (m.expand v).drop (B * k) = m.expand (v.drop k) := by
  conv_lhs => rw [← List.take_append_drop k v, WordMorphism.expand_append]
  rw [List.drop_left' (by rw [length_expand_uniform m B hB, List.length_take_of_le hk])]

private lemma expand_block_slice (m : WordMorphism (Fin 3)) (B : ℕ)
    (hB : ∀ a : Fin 3, (m.mapLetter a).length = B) (v : List (Fin 3)) {k : ℕ}
    (hk : k < v.length) : ((m.expand v).drop (B * k)).take B = m.mapLetter v[k] := by
  rw [expand_drop_mul m B hB v hk.le, List.drop_eq_getElem_cons hk,
    WordMorphism.expand_cons, List.take_left' (hB _)]

private lemma lt_mul_of_lt_of_lt {B k r n : ℕ} (hk : k < n) (hr : r < B) :
    B * k + r < B * n := by
  calc B * k + r < B * k + B := Nat.add_lt_add_left hr _
    _ = B * (k + 1) := (Nat.mul_succ B k).symm
    _ ≤ B * n := Nat.mul_le_mul_left B hk

private lemma getElem_expand_uniform (m : WordMorphism (Fin 3)) (B : ℕ)
    (hB : ∀ a : Fin 3, (m.mapLetter a).length = B) (v : List (Fin 3)) {k r : ℕ}
    (hk : k < v.length) (hr : r < B) :
    (m.expand v)[B * k + r]'(by
      rw [length_expand_uniform m B hB]
      exact lt_mul_of_lt_of_lt hk hr) =
      (m.mapLetter v[k])[r]'(by rw [hB]; exact hr) := by
  have h1 := congrArg (·[r]?) (expand_block_slice m B hB v hk)
  have hlt1 : B * k + r < (m.expand v).length := by
    rw [length_expand_uniform m B hB]
    exact lt_mul_of_lt_of_lt hk hr
  have hlt2 : r < (m.mapLetter v[k]).length := by rw [hB]; exact hr
  rw [List.getElem?_take, ite_eq_left_iff.mpr (fun h ↦ absurd hr h), List.getElem?_drop,
    List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at h1
  exact Option.some.inj h1

private lemma uniform_expand_injective (m : WordMorphism (Fin 3)) (B : ℕ)
    (hB_pos : 0 < B) (hB : ∀ a : Fin 3, (m.mapLetter a).length = B)
    (hinj : Function.Injective m.mapLetter) : Function.Injective m.expand := by
  intro u v huv
  have hlen_mul : B * u.length = B * v.length := by
    rw [← length_expand_uniform m B hB u, ← length_expand_uniform m B hB v, huv]
  have hlen : u.length = v.length := Nat.eq_of_mul_eq_mul_left hB_pos hlen_mul
  refine List.ext_getElem hlen fun k hk _ ↦ hinj ?_
  have hblk := congrArg (fun l ↦ (l.drop (B * k)).take B) huv
  rwa [expand_block_slice m B hB u hk, expand_block_slice m B hB v (hlen ▸ hk)] at hblk

private lemma uniform_isSquareFree (m : WordMorphism (Fin 3)) (B K : ℕ)
    (hB_pos : 0 < B) (hK_pos : 0 < K) (hKB : K ≤ B)
    (hBK : B + K - 1 ≤ (3 * B + 1) / 2 + 1)
    (hB : ∀ a : Fin 3, (m.mapLetter a).length = B)
    (hinj : Function.Injective m.mapLetter)
    (hsf4 : ∀ u ∈ sfWordsLe4, (m.expand u).IsSquareFree)
    (hsync : ∀ (a b c : Fin 3) (off : ℕ), 1 ≤ off → off < B →
      ((m.mapLetter a ++ m.mapLetter b).drop off).take K ≠ (m.mapLetter c).take K)
    (hsuf_or_pref : ∀ (r : ℕ), 1 ≤ r → r < B →
      (∀ x y : Fin 3, (m.mapLetter x).drop r = (m.mapLetter y).drop r → x = y) ∨
      (∀ x y : Fin 3, (m.mapLetter x).take r = (m.mapLetter y).take r → x = y)) :
    m.IsSquareFree := by
  intro v hv
  rw [List.isSquareFree_iff_forall_indices]
  intro i hi l _ hl_pos hbound heq
  set w := m.expand v
  have hlen_w : w.length = B * v.length := length_expand_uniform m B hB v
  let k := i / B
  let r := i % B
  have hik : i = B * k + r := (Nat.div_add_mod i B).symm
  have hr : r < B := Nat.mod_lt i hB_pos
  have hk : k < v.length := Nat.div_lt_of_lt_mul (by rwa [← hlen_w])
  by_cases hl_small : l ≤ (3 * B + 1) / 2
  · let m₀ := min 4 (v.length - k)
    let subV := (v.drop k).take m₀
    have hm₀_pos : 1 ≤ m₀ := by omega
    have hm₀_le4 : m₀ ≤ 4 := min_le_left 4 (v.length - k)
    have hsubV_len : subV.length = m₀ := by
      simp only [subV, List.length_take, List.length_drop]; omega
    have hsubV_sf : subV.IsSquareFree :=
      hv.of_infix ((List.take_prefix m₀ _).isInfix.trans (List.drop_suffix k v).isInfix)
    have hsf_sub : (m.expand subV).IsSquareFree :=
      hsf4 subV (mem_sfWordsLe4_iff.mpr ⟨by omega, by omega, hsubV_sf⟩)
    have hslice_sub : (w.drop (B * k)).take (B * m₀) = m.expand subV := by
      rw [expand_drop_mul m B hB v hk.le,
        expand_take_mul m B hB (v.drop k) (by simp only [List.length_drop]; omega)]
    have h4B : r + 2 * l ≤ 4 * B := by omega
    have hrem : r + 2 * l ≤ B * (v.length - k) := by
      have h1 : B * k + (r + 2 * l) ≤ B * v.length := by omega
      rw [Nat.mul_sub_left_distrib]
      have hkk : B * k ≤ B * v.length := Nat.mul_le_mul_left B hk.le
      omega
    have hbound_sub : r + 2 * l ≤ B * m₀ := by
      rcases min_cases 4 (v.length - k) with ⟨hm4, _⟩ | ⟨hmr, _⟩
      · change r + 2 * l ≤ B * (min 4 (v.length - k))
        rw [hm4, Nat.mul_comm B 4]; exact h4B
      · change r + 2 * l ≤ B * (min 4 (v.length - k))
        rw [hmr]; exact hrem
    have hkm₀ : k + m₀ ≤ v.length := by omega
    have hBk_m₀ : B * k + B * m₀ ≤ B * v.length := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left B hkm₀
    have hlen_slice : ((w.drop (B * k)).take (B * m₀)).length = B * m₀ :=
      List.length_take_of_le (by rw [List.length_drop, hlen_w]; omega)
    rw [← hslice_sub, List.isSquareFree_iff_forall_indices] at hsf_sub
    have heq_sub : (((w.drop (B * k)).take (B * m₀)).drop r).take l =
        (((w.drop (B * k)).take (B * m₀)).drop (r + l)).take l := by
      rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega),
        List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega),
        show B * k + r = i by omega, show B * k + (r + l) = i + l by omega, heq]
    exact hsf_sub r (by omega) l (by omega) hl_pos (by omega) heq_sub
  · have hl_big : (3 * B + 1) / 2 + 1 ≤ l := by omega
    have hKl : K ≤ l := by omega
    have hB2l : B < 2 * l := by omega
    obtain ⟨n, hkn, hnv, hin, hnl⟩ :
        ∃ n : ℕ, k ≤ n ∧ n < v.length ∧ i ≤ B * n ∧ B * n + K ≤ i + l := by
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · exact ⟨k, le_rfl, hk, by omega, by omega⟩
      · have hBk1_lt : B * (k + 1) < B * v.length := by
          rw [Nat.mul_succ]
          have h1 : B * k + r + 2 * l ≤ B * v.length := by omega
          omega
        have hk1 : k + 1 < v.length := Nat.lt_of_mul_lt_mul_left hBk1_lt
        refine ⟨k + 1, by omega, hk1, ?_, ?_⟩
        · rw [Nat.mul_succ]; omega
        · rw [Nat.mul_succ]; omega
    have hbm_eq : (m.mapLetter v[n]).take K = (w.drop (B * n + l)).take K := by
      have hblk := congrArg (List.take K) (expand_block_slice m B hB v hnv)
      rw [List.take_take, Nat.min_eq_left hKB] at hblk
      have h1 : (((w.drop i).take l).drop (B * n - i)).take K = (m.mapLetter v[n]).take K := by
        rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega),
          show i + (B * n - i) = B * n by omega]; exact hblk
      have h2 : (((w.drop (i + l)).take l).drop (B * n - i)).take K =
          (w.drop (B * n + l)).take K := by
        rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega),
          show i + l + (B * n - i) = B * n + l by omega]
      rw [← h1, heq, h2]
    let n' := (B * n + l) / B
    let off := (B * n + l) % B
    have hn'_eq : B * n + l = B * n' + off := (Nat.div_add_mod _ B).symm
    have hoff_lt : off < B := Nat.mod_lt _ hB_pos
    have hnl_bound : B * n' + off + K ≤ B * v.length := by omega
    have hn'_lt : n' < v.length :=
      Nat.lt_of_mul_lt_mul_left (by omega : B * n' < B * v.length)
    have hoff0 : off = 0 := by
      by_contra hoff_ne
      have hoff_pos : 1 ≤ off := Nat.pos_of_ne_zero hoff_ne
      let a_next : Fin 3 := if h : n' + 1 < v.length then v[n' + 1] else 0
      have hslice2 : (w.drop (B * n + l)).take K =
          ((m.mapLetter v[n'] ++ m.mapLetter a_next).drop off).take K := by
        refine List.ext_getElem ?_ fun j hj _ ↦ ?_
        · simp only [List.length_take, List.length_drop, hlen_w, List.length_append, hB]
          omega
        · rw [List.length_take, List.length_drop, hlen_w] at hj
          have hjK : j < K := by omega
          rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
          by_cases hjoff : off + j < B
          · have hidx : w[B * n + l + j]'(by rw [hlen_w]; omega) =
                w[B * n' + (off + j)]'(by
                  rw [hlen_w]; exact lt_mul_of_lt_of_lt hn'_lt hjoff) := by
              congr 1; omega
            rw [hidx, getElem_expand_uniform m B hB v hn'_lt hjoff,
              List.getElem_append_left (by rw [hB]; exact hjoff)]
          · have hB_le : B ≤ off + j := by omega
            have hn'1_mul : B * (n' + 1) < B * v.length := by
              rw [Nat.mul_succ]; omega
            have hn'1 : n' + 1 < v.length := Nat.lt_of_mul_lt_mul_left hn'1_mul
            have hoffj : off + j - B < B := by omega
            have hidx : w[B * n + l + j]'(by rw [hlen_w]; omega) =
                w[B * (n' + 1) + (off + j - B)]'(by
                  rw [hlen_w]; exact lt_mul_of_lt_of_lt hn'1 hoffj) := by
              congr 1; rw [Nat.mul_succ]; omega
            rw [hidx, getElem_expand_uniform m B hB v hn'1 hoffj,
              List.getElem_append_right (by rw [hB]; exact hB_le)]
            simp only [a_next, hn'1, ↓reduceDIte, hB v[n']]
      rw [hslice2] at hbm_eq
      exact hsync v[n'] a_next v[n] off hoff_pos hoff_lt hbm_eq.symm
    have hnn' : n < n' := Nat.lt_of_mul_lt_mul_left (by omega : B * n < B * n')
    let d := n' - n
    have hd_pos : 0 < d := by omega
    have hl_div : l = B * d := by
      rw [Nat.mul_sub_left_distrib]
      have hBn : B * n ≤ B * n' := Nat.mul_le_mul_left B hnn'.le
      omega
    have hkd_mul : B * (k + 2 * d) ≤ B * v.length := by
      rw [Nat.mul_add, Nat.mul_left_comm]
      have h1 : B * k + 2 * l ≤ i + 2 * l := by omega
      omega
    have hkd : k + 2 * d ≤ v.length := Nat.le_of_mul_le_mul_left hkd_mul hB_pos
    have hblk_eq : ∀ (j : ℕ) (hj : j < d), i ≤ B * (k + j) →
        v[k + j]'(by have := hj; have := hkd; omega) =
          v[k + d + j]'(by have := hj; have := hkd; omega) := fun j hj hij ↦ by
      have hkj1 : B * (k + j) + B ≤ B * (k + d) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left B (by omega)
      have hBk_l : B * (k + d) = B * k + l := by rw [Nat.mul_add, ← hl_div]
      have hδ : B * (k + j) - i + B ≤ l := by omega
      have hmin : min B (l - (B * (k + j) - i)) = B := Nat.min_eq_left (by have := hδ; omega)
      have hidx_eq : i + l + (B * (k + j) - i) = B * (k + d + j) := by
        calc i + l + (B * (k + j) - i)
            = i + (B * (k + j) - i) + l := by omega
          _ = B * (k + j) + B * d := by rw [Nat.add_sub_cancel' hij, hl_div]
          _ = B * (k + d + j) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
      have hblk : (((w.drop i).take l).drop (B * (k + j) - i)).take B =
          (((w.drop (i + l)).take l).drop (B * (k + j) - i)).take B := by rw [heq]
      rw [List.drop_take, List.take_take, List.drop_drop, hmin,
        List.drop_take, List.take_take, List.drop_drop, hmin,
        show i + (B * (k + j) - i) = B * (k + j) by omega, hidx_eq,
        expand_block_slice m B hB v (by have := hj; have := hkd; omega),
        expand_block_slice m B hB v (by have := hj; have := hkd; omega)] at hblk
      exact hinj hblk
    have hcontra_at : ∀ (k₀ : ℕ) (hk₀ : k₀ + 2 * d ≤ v.length),
        (∀ (j : ℕ) (hj : j < d),
          v[k₀ + j]'(by have := hj; have := hk₀; omega) =
            v[k₀ + d + j]'(by have := hj; have := hk₀; omega)) → False :=
      fun k₀ hk₀ hveq ↦ by
      have hv_eq : (v.drop k₀).take d = (v.drop (k₀ + d)).take d := by
        refine List.ext_getElem (by simp only [List.length_take, List.length_drop]; omega)
          fun j hj _ ↦ ?_
        simp only [List.length_take, List.length_drop] at hj
        rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
        exact hveq j (by omega)
      exact hv ((v.drop k₀).take d) (List.ne_nil_of_length_pos (by simp; omega)) (by
        have hsplit : (v.drop k₀).take (2 * d) =
            ((v.drop k₀).take (2 * d)).take d ++ ((v.drop k₀).take (2 * d)).drop d :=
          (List.take_append_drop d _).symm
        rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop,
          show 2 * d - d = d by omega, ← hv_eq] at hsplit
        exact hsplit ▸ (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix)
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · refine hcontra_at k hkd fun j hj ↦ hblk_eq j hj ?_
      rw [hik, hr0, Nat.add_zero]
      exact Nat.mul_le_mul_left B (Nat.le_add_right k j)
    · have hk2d_lt : k + 2 * d < v.length := by
        refine Nat.lt_of_mul_lt_mul_left (a := B) ?_
        rw [Nat.mul_add, Nat.mul_left_comm]
        have h1 : B * k + r + 2 * l ≤ B * v.length := by omega
        omega
      have hkd_lt : k + d < v.length := by have := hk2d_lt; have := hd_pos; omega
      have hmid : ∀ (j : ℕ), 1 ≤ j → ∀ (hjd : j < d),
          v[k + j]'(by have := hjd; have := hk2d_lt; omega) =
            v[k + d + j]'(by have := hjd; have := hk2d_lt; omega) := fun j hj1 hjd ↦ by
        refine hblk_eq j hjd ?_
        have h1 : B * (k + 1) ≤ B * (k + j) := Nat.mul_le_mul_left B (by omega)
        rw [Nat.mul_succ] at h1; omega
      rcases hsuf_or_pref r hr_pos hr with hsuf | hpref
      · have hdrop_eq : (m.mapLetter v[k]).drop r = (m.mapLetter v[k + d]).drop r := by
          refine List.ext_getElem (by simp [hB]) fun s hs _ ↦ ?_
          rw [List.length_drop, hB] at hs
          have hsl : s < l := by omega
          have hpt := congrArg (·[s]?) heq
          have hidx1 : i + s < w.length := by rw [hlen_w]; omega
          have hidx2 : i + l + s < w.length := by rw [hlen_w]; omega
          simp only [List.getElem?_take, hsl, ↓reduceIte, List.getElem?_drop,
            List.getElem?_eq_getElem hidx1, List.getElem?_eq_getElem hidx2] at hpt
          have hidx1' : B * k + (r + s) < w.length := by
            rw [hlen_w]; exact lt_mul_of_lt_of_lt hk (by omega)
          have hidx2' : B * (k + d) + (r + s) < w.length := by
            rw [hlen_w]; exact lt_mul_of_lt_of_lt hkd_lt (by omega)
          have hL : w[i + s]'hidx1 = (m.mapLetter v[k])[r + s]'(by rw [hB]; omega) := by
            have hidx : w[i + s]'hidx1 = w[B * k + (r + s)]'hidx1' := by congr 1; omega
            rw [hidx, getElem_expand_uniform m B hB v hk (by omega)]
          have hR : w[i + l + s]'hidx2 =
              (m.mapLetter v[k + d])[r + s]'(by rw [hB]; omega) := by
            have hidx : w[i + l + s]'hidx2 = w[B * (k + d) + (r + s)]'hidx2' := by
              congr 1; rw [hik, hl_div, Nat.mul_add]; omega
            rw [hidx, getElem_expand_uniform m B hB v hkd_lt (by omega)]
          rw [List.getElem_drop, List.getElem_drop, ← hL, ← hR]
          exact Option.some.inj hpt
        have hvk : v[k] = v[k + d]'hkd_lt := hsuf _ _ hdrop_eq
        refine hcontra_at k hkd fun j hj ↦ ?_
        cases j with
        | zero => simpa using hvk
        | succ j' => exact hmid (j' + 1) (by omega) hj
      · have htake_eq : (m.mapLetter v[k + d]).take r =
            (m.mapLetter v[k + 2 * d]).take r := by
          refine List.ext_getElem (by simp [hB]) fun s hs _ ↦ ?_
          rw [List.length_take, hB, Nat.min_eq_left hr.le] at hs
          have hBd : B ≤ B * d := Nat.le_mul_of_pos_right B hd_pos
          have hrBd : r ≤ B * d := hr.le.trans hBd
          have hsl : B * d - r + s < l := by omega
          have hpt := congrArg (·[B * d - r + s]?) heq
          have hidx1 : i + (B * d - r + s) < w.length := by rw [hlen_w]; omega
          have hidx2 : i + l + (B * d - r + s) < w.length := by rw [hlen_w]; omega
          simp only [List.getElem?_take, hsl, ↓reduceIte, List.getElem?_drop,
            List.getElem?_eq_getElem hidx1, List.getElem?_eq_getElem hidx2] at hpt
          have hidx1' : B * (k + d) + s < w.length := by
            rw [hlen_w]; exact lt_mul_of_lt_of_lt hkd_lt (by have := hr; omega)
          have hidx2' : B * (k + 2 * d) + s < w.length := by
            rw [hlen_w]; exact lt_mul_of_lt_of_lt hk2d_lt (by have := hr; omega)
          have hL : w[i + (B * d - r + s)]'hidx1 =
              (m.mapLetter v[k + d])[s]'(by rw [hB]; omega) := by
            have hidx : w[i + (B * d - r + s)]'hidx1 = w[B * (k + d) + s]'hidx1' := by
              congr 1; rw [hik, Nat.mul_add]; omega
            rw [hidx, getElem_expand_uniform m B hB v hkd_lt (by have := hr; omega)]
          have hR : w[i + l + (B * d - r + s)]'hidx2 =
              (m.mapLetter v[k + 2 * d])[s]'(by rw [hB]; omega) := by
            have hidx : w[i + l + (B * d - r + s)]'hidx2 = w[B * (k + 2 * d) + s]'hidx2' := by
              congr 1; rw [hik, hl_div, Nat.mul_add, Nat.mul_left_comm]; omega
            rw [hidx, getElem_expand_uniform m B hB v hk2d_lt (by have := hr; omega)]
          rw [List.getElem_take, List.getElem_take, ← hL, ← hR]
          exact Option.some.inj hpt
        have hvkd : v[k + d]'hkd_lt = v[k + 2 * d]'hk2d_lt := hpref _ _ htake_eq
        refine hcontra_at (k + 1) (by have := hk2d_lt; omega) fun j hj ↦ ?_
        by_cases hj1 : j + 1 < d
        · have h1 := hmid (j + 1) (by omega) hj1
          simpa only [show k + 1 + j = k + (j + 1) by omega,
            show k + 1 + d + j = k + d + (j + 1) by omega] using h1
        · have hjd : j + 1 = d := by omega
          simpa only [show k + 1 + j = k + d by omega,
            show k + 1 + d + j = k + 2 * d by omega] using hvkd

private lemma phi_sf4 : ∀ u ∈ sfWordsLe4, hasSquareBool (phi.expand u) = false := by decide
private lemma phi_sync : ∀ (a b c : Fin 3) (off : Fin 18), 1 ≤ off.1 →
    ((phi.mapLetter a ++ phi.mapLetter b).drop off.1).take 6 ≠ (phi.mapLetter c).take 6 := by
  decide
private lemma phi_suf_or_pref : ∀ (r : Fin 18), 1 ≤ r.1 →
    (∀ x y : Fin 3, (phi.mapLetter x).drop r.1 = (phi.mapLetter y).drop r.1 → x = y) ∨
    (∀ x y : Fin 3, (phi.mapLetter x).take r.1 = (phi.mapLetter y).take r.1 → x = y) := by
  decide
private lemma phi_mapLetter_inj_dec : ∀ x y : Fin 3, phi.mapLetter x = phi.mapLetter y → x = y := by
  decide
private lemma phi_mapLetter_len_dec : ∀ a : Fin 3, (phi.mapLetter a).length = 18 := by decide

/-- The `18`-uniform morphism `phi` preserves square-freeness. -/
theorem phi_isSquareFree : phi.IsSquareFree := by
  refine uniform_isSquareFree phi 18 6 (by decide) (by decide) (by decide) (by decide)
    phi_mapLetter_len_dec (fun x y h ↦ phi_mapLetter_inj_dec x y h)
    (fun u hu ↦ (hasSquareBool_eq_false_iff _).mp (phi_sf4 u hu))
    (fun a b c off h1 h2 ↦ phi_sync a b c ⟨off, h2⟩ h1)
    (fun r h1 h2 ↦ phi_suf_or_pref ⟨r, h2⟩ h1)

/-- Expanding words under `phi` is injective. -/
theorem phi_expand_injective : Function.Injective phi.expand :=
  uniform_expand_injective phi 18 (by decide) phi_mapLetter_len_dec
    (fun x y h ↦ phi_mapLetter_inj_dec x y h)

/-- The swapped `18`-uniform morphism `phiAlt` preserves square-freeness. -/
theorem phiAlt_isSquareFree : phiAlt.IsSquareFree := fun w hw ↦ by
  rw [phiAlt_expand_eq]
  exact phi_isSquareFree _ (hw.map_of_injective (Equiv.swap (0 : Fin 3) 1).injective)

/-- Expanding words under `phiAlt` is injective. -/
theorem phiAlt_expand_injective : Function.Injective phiAlt.expand := by
  have heq : phiAlt.expand = phi.expand ∘ List.map (Equiv.swap 0 1) :=
    funext phiAlt_expand_eq
  rw [heq]
  exact phi_expand_injective.comp (List.map_injective_iff.mpr (Equiv.swap (0 : Fin 3) 1).injective)

/-- Combined square-freeness and injectivity of both `phi` and `phiAlt`. -/
theorem lemma_morphism_phi :
    phi.IsSquareFree ∧ phiAlt.IsSquareFree ∧
      Function.Injective phi.expand ∧ Function.Injective phiAlt.expand :=
  ⟨phi_isSquareFree, phiAlt_isSquareFree, phi_expand_injective, phiAlt_expand_injective⟩

private lemma mu_sf4 : ∀ u ∈ sfWordsLe4, hasSquareBool (mu.expand u) = false := by decide
private lemma mu_sync : ∀ (a b c : Fin 3) (off : Fin 12), 1 ≤ off.1 →
    ((mu.mapLetter a ++ mu.mapLetter b).drop off.1).take 7 ≠ (mu.mapLetter c).take 7 := by
  decide
private lemma mu_suf_or_pref : ∀ (r : Fin 12), 1 ≤ r.1 →
    (∀ x y : Fin 3, (mu.mapLetter x).drop r.1 = (mu.mapLetter y).drop r.1 → x = y) ∨
    (∀ x y : Fin 3, (mu.mapLetter x).take r.1 = (mu.mapLetter y).take r.1 → x = y) := by
  decide
private lemma mu_mapLetter_inj_dec : ∀ x y : Fin 3, mu.mapLetter x = mu.mapLetter y → x = y := by
  decide
private lemma mu_mapLetter_len_dec : ∀ a : Fin 3, (mu.mapLetter a).length = 12 := by decide

/-- The auxiliary `12`-uniform morphism `mu` preserves square-freeness. -/
theorem mu_isSquareFree : mu.IsSquareFree := by
  refine uniform_isSquareFree mu 12 7 (by decide) (by decide) (by decide) (by decide)
    mu_mapLetter_len_dec (fun x y h ↦ mu_mapLetter_inj_dec x y h)
    (fun u hu ↦ (hasSquareBool_eq_false_iff _).mp (mu_sf4 u hu))
    (fun a b c off h1 h2 ↦ mu_sync a b c ⟨off, h2⟩ h1)
    (fun r h1 h2 ↦ mu_suf_or_pref ⟨r, h2⟩ h1)

/-- Expanding words under `mu` is injective. -/
theorem mu_expand_injective : Function.Injective mu.expand :=
  uniform_expand_injective mu 12 (by decide) mu_mapLetter_len_dec
    (fun x y h ↦ mu_mapLetter_inj_dec x y h)

end UniformMorphismSquareFree

section WordDReductions

private def checkReductionSeq : List (Fin 3) → List (ℕ × ℕ) → List (Fin 3) → Bool
  | w, [], target => decide (w = target)
  | w, (i, l) :: rest, target =>
      decide (0 < l ∧ i + 2 * l ≤ w.length ∧ (w.drop i).take l = (w.drop (i + l)).take l) &&
        checkReductionSeq (w.take (i + l) ++ w.drop (i + 2 * l)) rest target

private lemma squareStep_of_drop_take_eq {α : Type*} {w : List α} {i l : ℕ}
    (hl : 0 < l) (hlen : i + 2 * l ≤ w.length)
    (heq : (w.drop i).take l = (w.drop (i + l)).take l) :
    List.SquareStep w (w.take (i + l) ++ w.drop (i + 2 * l)) := by
  have hi : i ≤ w.length := by omega
  have hil : i + l ≤ w.length := by omega
  have htake_add : ∀ m : ℕ, m ≤ w.length → ∀ k : ℕ,
      w.take (m + k) = w.take m ++ (w.drop m).take k := fun m hm k ↦ by
    conv_lhs => rw [← List.take_append_drop m w]
    rw [List.take_append, List.length_take_of_le hm, Nat.add_sub_cancel_left,
      List.take_take, Nat.min_eq_right (Nat.le_add_right m k)]
  let u := w.take i
  let x := (w.drop i).take l
  let v := w.drop (i + 2 * l)
  have hx_len : x.length = l := List.length_take_of_le (by rw [List.length_drop]; omega)
  have htake1 : w.take (i + l) = u ++ x := htake_add i hi l
  have htake2 : w.take (i + 2 * l) = u ++ x ++ x := by
    rw [show i + 2 * l = (i + l) + l by omega, htake_add (i + l) hil l, htake1, ← heq]
  refine ⟨u, x, v, List.ne_nil_of_length_pos (by omega), ?_, ?_⟩
  · conv_lhs => rw [← List.take_append_drop (i + 2 * l) w, htake2]
  · rw [← htake1]

private lemma checkReductionSeq_sound : ∀ (steps : List (ℕ × ℕ)) (w target : List (Fin 3)),
    checkReductionSeq w steps target = true → w.SquareReduces target
  | [], w, target, h => by
    simp only [checkReductionSeq, decide_eq_true_eq] at h; rw [h]
  | (i, l) :: rest, w, target, h => by
    simp only [checkReductionSeq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hl, hlen, heq⟩, hrest⟩
    exact (List.SquareReduces.single (squareStep_of_drop_take_eq hl hlen heq)).trans
      (checkReductionSeq_sound rest _ target hrest)

/-- The `36`-letter generator `wordD` square-reduces to `wordA`. -/
theorem wordD_squareReduces_wordA : wordD.SquareReduces wordA :=
  checkReductionSeq_sound [(11, 2), (28, 2), (4, 4), (13, 4), (12, 2), (13, 4)] wordD wordA
    (by decide)

/-- The `36`-letter generator `wordD` square-reduces to `wordB`. -/
theorem wordD_squareReduces_wordB : wordD.SquareReduces wordB :=
  checkReductionSeq_sound [(11, 2), (28, 2), (4, 4), (7, 4), (8, 2), (13, 4)] wordD wordB
    (by decide)

/-- The `36`-letter word `wordD` reduces by square reductions to both `wordA` and `wordB`. -/
theorem lemma_D_reduces_to_A_B :
    wordD.SquareReduces wordA ∧ wordD.SquareReduces wordB :=
  ⟨wordD_squareReduces_wordA, wordD_squareReduces_wordB⟩

end WordDReductions

section ArbitrarilyManyTernaryReducts

private lemma psi_squareReduces_phi (a : Fin 3) :
    (psi.mapLetter a).SquareReduces (phi.mapLetter a) := by
  fin_cases a
  · exact wordD_squareReduces_wordA
  · exact wordD_squareReduces_wordB
  · exact .refl wordC

private lemma psi_squareReduces_phiAlt (a : Fin 3) :
    (psi.mapLetter a).SquareReduces (phiAlt.mapLetter a) := by
  fin_cases a
  · exact wordD_squareReduces_wordB
  · exact wordD_squareReduces_wordA
  · exact .refl wordC

private lemma take_18_phi_expand_of_head {R : List (Fin 3)} (hR : R.head? = some 0) :
    (phi.expand R).take 18 = wordA := by
  rcases R with _ | ⟨x, t⟩
  · simp at hR
  · simp only [List.head?_cons, Option.some.injEq] at hR; subst hR
    rw [WordMorphism.expand_cons, phi_mapLetter_zero,
      List.take_left' (by decide : wordA.length = 18)]

private lemma take_18_phiAlt_expand_of_head {R : List (Fin 3)} (hR : R.head? = some 0) :
    (phiAlt.expand R).take 18 = wordB := by
  rcases R with _ | ⟨x, t⟩
  · simp at hR
  · simp only [List.head?_cons, Option.some.injEq] at hR; subst hR
    rw [WordMorphism.expand_cons, phiAlt_mapLetter_zero,
      List.take_left' (by decide : wordB.length = 18)]

/-- For every ternary word `S` beginning with `0`, `2 * S.squareReductCount ≤
(psi.expand S).squareReductCount`. -/
theorem inequality_psi_reducts {S : List (Fin 3)} (hS : S.head? = some 0) :
    2 * S.squareReductCount ≤ (psi.expand S).squareReductCount := by
  have hpsi_phi : (psi.expand S).SquareReduces (phi.expand S) :=
    List.SquareReduces.wordMorphism_expand_of_forall psi phi S fun a _ ↦ psi_squareReduces_phi a
  have hpsi_alt : (psi.expand S).SquareReduces (phiAlt.expand S) :=
    List.SquareReduces.wordMorphism_expand_of_forall psi phiAlt S fun a _ ↦
      psi_squareReduces_phiAlt a
  let Aset : Set (List (Fin 3)) := phi.expand '' S.squareReducts
  let Bset : Set (List (Fin 3)) := phiAlt.expand '' S.squareReducts
  have hA_sub : Aset ⊆ (psi.expand S).squareReducts := by
    rintro _ ⟨R, hR, rfl⟩
    rw [List.mem_squareReducts_iff] at hR ⊢
    exact ⟨hpsi_phi.trans (hR.1.wordMorphism_expand phi), phi_isSquareFree R hR.2⟩
  have hB_sub : Bset ⊆ (psi.expand S).squareReducts := by
    rintro _ ⟨R, hR, rfl⟩
    rw [List.mem_squareReducts_iff] at hR ⊢
    exact ⟨hpsi_alt.trans (hR.1.wordMorphism_expand phiAlt), phiAlt_isSquareFree R hR.2⟩
  have hAB_disj : Disjoint Aset Bset := by
    rw [Set.disjoint_left]
    rintro w ⟨R₁, hR₁, rfl⟩ ⟨R₂, hR₂, heq⟩
    rw [List.mem_squareReducts_iff] at hR₁ hR₂
    have h1 := take_18_phi_expand_of_head (hR₁.1.head?.trans hS)
    have h2 := take_18_phiAlt_expand_of_head (hR₂.1.head?.trans hS)
    have hAB : wordA ≠ wordB := by decide
    exact hAB (h1.symm.trans ((congrArg (List.take 18) heq).symm.trans h2))
  have hA_fin : Aset.Finite := (S.squareReducts_finite).image phi.expand
  have hB_fin : Bset.Finite := (S.squareReducts_finite).image phiAlt.expand
  have hA_card : Aset.ncard = S.squareReductCount :=
    Set.ncard_image_of_injective S.squareReducts phi_expand_injective
  have hB_card : Bset.ncard = S.squareReductCount :=
    Set.ncard_image_of_injective S.squareReducts phiAlt_expand_injective
  have hunion : (Aset ∪ Bset).ncard = 2 * S.squareReductCount := by
    rw [Set.ncard_union_eq hAB_disj hA_fin hB_fin, hA_card, hB_card]; omega
  rw [← hunion, List.squareReductCount_def]
  exact Set.ncard_le_ncard (Set.union_subset hA_sub hB_sub) (psi.expand S).squareReducts_finite

private lemma head?_psi_expand {w : List (Fin 3)} (hw : w.head? = some 0) :
    (psi.expand w).head? = some 0 := by
  rcases w with _ | ⟨x, t⟩
  · simp at hw
  · simp only [List.head?_cons, Option.some.injEq] at hw; subst hw
    rw [WordMorphism.expand_cons, psi_mapLetter_zero]
    exact List.head?_append_of_ne_nil _ (by decide : wordD ≠ [])

private lemma head?_psi_iterWord (n : ℕ) : (psi.iterWord 0 n).head? = some 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [WordMorphism.iterWord_succ]; exact head?_psi_expand ih

private lemma two_pow_le_squareReductCount_psi_iterWord (n : ℕ) :
    2 ^ n ≤ (psi.iterWord 0 n).squareReductCount := by
  induction n with
  | zero =>
    rw [pow_zero, WordMorphism.iterWord_zero,
      List.squareReductCount_eq_one_of_isSquareFree (List.isSquareFree_singleton 0)]
  | succ n ih =>
    rw [pow_succ', WordMorphism.iterWord_succ]
    exact (Nat.mul_le_mul_left 2 ih).trans (inequality_psi_reducts (head?_psi_iterWord n))

/-- For every integer `k ≥ 1`, there exists a finite ternary word over `Fin 3` having at least `k`
distinct square-free reducts. -/
theorem theorem_ternary : ∀ k : ℕ, 1 ≤ k → ∃ W : List (Fin 3), k ≤ W.squareReductCount := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨psi.iterWord 0 (m + 1), ?_⟩
  exact (Nat.lt_two_pow_self (n := m + 1)).le.trans
    (two_pow_le_squareReductCount_psi_iterWord (m + 1))

end ArbitrarilyManyTernaryReducts

section TernaryExponentialLowerBound

private lemma ternarySquareFreeCount_ge_1032 (n : ℕ) :
    (1.032 : ℝ) ^ n ≤ (List.ternarySquareFreeCount n : ℝ) := by
  match n with
  | 0 => rw [List.ternarySquareFreeCount_zero]; norm_num
  | 1 => rw [List.ternarySquareFreeCount_one]; norm_num
  | 2 => rw [List.ternarySquareFreeCount_two]; norm_num
  | n + 3 =>
    have hlow := List.ternarySquareFreeCount_lower_bound (by omega : 3 ≤ n + 3)
    have hpos : (0 : ℝ) ≤ (1.032 : ℝ) ^ (n + 3) := by positivity
    linarith

/-- Shur/Brandenburg exponential lower bound: there exists a constant `c > 1` such that
`c ^ n ≤ List.ternarySquareFreeCount n` for every `n : ℕ`. -/
theorem lemma_shur :
    ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, c ^ n ≤ (List.ternarySquareFreeCount n : ℝ) :=
  ⟨1.032, by norm_num, ternarySquareFreeCount_ge_1032⟩

private lemma ddd_reduces_wordA : (wordD ++ wordD ++ wordD).SquareReduces wordA :=
  have h3 : (wordD ++ wordD ++ wordD).SquareReduces (wordA ++ wordA ++ wordA) :=
    (wordD_squareReduces_wordA.append wordD_squareReduces_wordA).append wordD_squareReduces_wordA
  have h2 : (wordA ++ wordA ++ wordA).SquareReduces (wordA ++ wordA) :=
    List.SquareReduces.single ⟨[], wordA, wordA, by decide, rfl, rfl⟩
  have h1 : (wordA ++ wordA).SquareReduces wordA :=
    List.SquareReduces.single ⟨[], wordA, [], by decide, by simp, by simp⟩
  (h3.trans h2).trans h1

private lemma ddd_reduces_wordB : (wordD ++ wordD ++ wordD).SquareReduces wordB :=
  have h3 : (wordD ++ wordD ++ wordD).SquareReduces (wordB ++ wordB ++ wordB) :=
    (wordD_squareReduces_wordB.append wordD_squareReduces_wordB).append wordD_squareReduces_wordB
  have h2 : (wordB ++ wordB ++ wordB).SquareReduces (wordB ++ wordB) :=
    List.SquareReduces.single ⟨[], wordB, wordB, by decide, rfl, rfl⟩
  have h1 : (wordB ++ wordB).SquareReduces wordB :=
    List.SquareReduces.single ⟨[], wordB, [], by decide, by simp, by simp⟩
  (h3.trans h2).trans h1

private lemma ddd_reduces_wordAB :
    (wordD ++ wordD ++ wordD).SquareReduces (wordA ++ wordB) :=
  have h3 : (wordD ++ wordD ++ wordD).SquareReduces (wordA ++ wordB ++ wordB) :=
    (wordD_squareReduces_wordA.append wordD_squareReduces_wordB).append wordD_squareReduces_wordB
  have h2 : (wordA ++ wordB ++ wordB).SquareReduces (wordA ++ wordB) :=
    List.SquareReduces.single ⟨wordA, wordB, [], by decide,
      by simp [List.append_assoc], by simp⟩
  h3.trans h2

private lemma ddd_reduces_wordBA :
    (wordD ++ wordD ++ wordD).SquareReduces (wordB ++ wordA) :=
  have h3 : (wordD ++ wordD ++ wordD).SquareReduces (wordB ++ wordA ++ wordA) :=
    (wordD_squareReduces_wordB.append wordD_squareReduces_wordA).append wordD_squareReduces_wordA
  have h2 : (wordB ++ wordA ++ wordA).SquareReduces (wordB ++ wordA) :=
    List.SquareReduces.single ⟨wordB, wordA, [], by decide,
      by simp [List.append_assoc], by simp⟩
  h3.trans h2

private lemma ddd_reduces_wordABA :
    (wordD ++ wordD ++ wordD).SquareReduces (wordA ++ wordB ++ wordA) :=
  (wordD_squareReduces_wordA.append wordD_squareReduces_wordB).append wordD_squareReduces_wordA

private lemma ddd_reduces_wordBAB :
    (wordD ++ wordD ++ wordD).SquareReduces (wordB ++ wordA ++ wordB) :=
  (wordD_squareReduces_wordB.append wordD_squareReduces_wordA).append wordD_squareReduces_wordB

private def cdddBlock : List (Fin 3) := wordC ++ wordD ++ wordD ++ wordD

private lemma length_wordC : wordC.length = 18 := by decide
private lemma length_wordD : wordD.length = 36 := by decide

private lemma length_cdddBlock : cdddBlock.length = 126 := by
  simp only [cdddBlock, List.length_append, length_wordC, length_wordD]

private lemma cdddBlock_four_reduces_phi_mu (a : Fin 3) :
    (cdddBlock ++ cdddBlock ++ cdddBlock ++ cdddBlock).SquareReduces
      (phi.expand (mu.mapLetter a)) := by
  have hcddd : ∀ u : List (Fin 3), (wordD ++ wordD ++ wordD).SquareReduces u →
      cdddBlock.SquareReduces (wordC ++ u) := fun u hu ↦ by
    simpa only [cdddBlock, List.append_assoc] using hu.append_left wordC
  fin_cases a
  · change (cdddBlock ++ cdddBlock ++ cdddBlock ++ cdddBlock).SquareReduces
      (phi.expand (mu.mapLetter 0))
    have h0 : phi.expand (mu.mapLetter 0) =
        (wordC ++ wordA) ++ (wordC ++ wordB) ++ (wordC ++ (wordA ++ wordB ++ wordA)) ++
          (wordC ++ (wordB ++ wordA ++ wordB)) := by
      simp only [mu_mapLetter_zero, WordMorphism.expand_cons, WordMorphism.expand_nil,
        phi_mapLetter_zero, phi_mapLetter_one, phi_mapLetter_two, List.append_nil,
        List.append_assoc]
    rw [h0]
    exact ((hcddd _ ddd_reduces_wordA).append (hcddd _ ddd_reduces_wordB)).append
      (hcddd _ ddd_reduces_wordABA) |>.append (hcddd _ ddd_reduces_wordBAB)
  · change (cdddBlock ++ cdddBlock ++ cdddBlock ++ cdddBlock).SquareReduces
      (phi.expand (mu.mapLetter 1))
    have h1 : phi.expand (mu.mapLetter 1) =
        (wordC ++ (wordB ++ wordA)) ++ (wordC ++ wordB) ++ (wordC ++ (wordA ++ wordB)) ++
          (wordC ++ (wordB ++ wordA ++ wordB)) := by
      simp only [mu_mapLetter_one, WordMorphism.expand_cons, WordMorphism.expand_nil,
        phi_mapLetter_zero, phi_mapLetter_one, phi_mapLetter_two, List.append_nil,
        List.append_assoc]
    rw [h1]
    exact ((hcddd _ ddd_reduces_wordBA).append (hcddd _ ddd_reduces_wordB)).append
      (hcddd _ ddd_reduces_wordAB) |>.append (hcddd _ ddd_reduces_wordBAB)
  · change (cdddBlock ++ cdddBlock ++ cdddBlock ++ cdddBlock).SquareReduces
      (phi.expand (mu.mapLetter 2))
    have h2 : phi.expand (mu.mapLetter 2) =
        (wordC ++ (wordA ++ wordB ++ wordA)) ++ (wordC ++ wordB) ++ (wordC ++ wordA) ++
          (wordC ++ (wordB ++ wordA ++ wordB)) := by
      simp only [mu_mapLetter_two, WordMorphism.expand_cons, WordMorphism.expand_nil,
        phi_mapLetter_zero, phi_mapLetter_one, phi_mapLetter_two, List.append_nil,
        List.append_assoc]
    rw [h2]
    exact ((hcddd _ ddd_reduces_wordABA).append (hcddd _ ddd_reduces_wordB)).append
      (hcddd _ ddd_reduces_wordA) |>.append (hcddd _ ddd_reduces_wordBAB)

private def cdddChain (m : ℕ) : List (Fin 3) :=
  (List.replicate (4 * m) cdddBlock).flatten

private lemma length_cdddChain (m : ℕ) : (cdddChain m).length = 504 * m := by
  simp only [cdddChain, List.length_flatten, List.map_replicate, List.sum_replicate,
    length_cdddBlock, smul_eq_mul]
  omega

private lemma cdddChain_succ (m : ℕ) :
    cdddChain (m + 1) = (cdddBlock ++ cdddBlock ++ cdddBlock ++ cdddBlock) ++ cdddChain m := by
  have hrep : 4 * (m + 1) = 4 + 4 * m := by omega
  simp only [cdddChain, hrep, List.replicate_add, List.flatten_append, List.replicate_succ,
    List.replicate_zero, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private lemma cdddChain_reduces_phi_mu :
    ∀ v : List (Fin 3), (cdddChain v.length).SquareReduces ((phi.comp mu).expand v)
  | [] => by simp [cdddChain]
  | a :: t => by
    rw [List.length_cons, cdddChain_succ, WordMorphism.expand_cons,
      WordMorphism.comp_mapLetter]
    exact (cdddBlock_four_reduces_phi_mu a).append (cdddChain_reduces_phi_mu t)

private lemma ternarySquareFreeCount_le_max_504 (m : ℕ) :
    List.ternarySquareFreeCount m ≤ List.maxSquareReductCount 3 (504 * m) := by
  have hcomp_sf : (phi.comp mu).IsSquareFree := phi_isSquareFree.comp mu_isSquareFree
  have hcomp_inj : Function.Injective (phi.comp mu).expand := by
    have heq : (phi.comp mu).expand = phi.expand ∘ mu.expand :=
      funext (WordMorphism.expand_comp phi mu)
    rw [heq]; exact phi_expand_injective.comp mu_expand_injective
  have hcnt : List.ternarySquareFreeCount m ≤ (cdddChain m).squareReductCount := by
    rw [List.ternarySquareFreeCount_def, ← Set.ncard_coe_finset]
    refine List.le_squareReductCount_of_injOn (phi.comp mu).expand ?_ hcomp_inj.injOn
    intro v hv
    rw [Finset.mem_coe, List.mem_ternarySquareFreeWords_iff] at hv
    rw [List.mem_squareReducts_iff]
    exact ⟨hv.1 ▸ cdddChain_reduces_phi_mu v, hcomp_sf v hv.2⟩
  exact hcnt.trans (List.squareReductCount_le_maxSquareReductCount (length_cdddChain m))

private lemma ternarySquareFreeCount_div_504_le (n : ℕ) :
    List.ternarySquareFreeCount (n / 504) ≤ List.maxSquareReductCount 3 n :=
  (ternarySquareFreeCount_le_max_504 (n / 504)).trans
    (List.maxSquareReductCount_mono (by decide : 0 < 3) (Nat.mul_div_le n 504))

private lemma rpow_504_pow_eq (n : ℕ) :
    ((1.032 : ℝ) ^ ((1 : ℝ) / 504)) ^ n ≤ (1.032 : ℝ) * (1.032 : ℝ) ^ (n / 504) := by
  let α : ℝ := (1.032 : ℝ) ^ ((1 : ℝ) / 504)
  have h1_lt : 1 < α := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hn_le : n ≤ 504 * (n / 504 + 1) := by omega
  have hpow504 : α ^ 504 = (1.032 : ℝ) := by
    dsimp only [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc α ^ n ≤ α ^ (504 * (n / 504 + 1)) := pow_le_pow_right₀ h1_lt.le hn_le
    _ = (α ^ 504) ^ (n / 504 + 1) := pow_mul α 504 (n / 504 + 1)
    _ = (1.032 : ℝ) ^ (n / 504 + 1) := by rw [hpow504]
    _ = (1.032 : ℝ) * (1.032 : ℝ) ^ (n / 504) := by rw [pow_succ']

/-- Literal refutation of the unadjusted exponential statement `∀ n : ℕ, α ^ n ≤ f_3(n)`, which
fails at `n = 1` because `List.maxSquareReductCount 3 1 = 1 < α`. -/
theorem not_theorem_ternary_exponential_literal :
    ¬ ∃ α : ℝ, 1 < α ∧ ∀ n : ℕ, α ^ n ≤ (List.maxSquareReductCount 3 n : ℝ) := by
  rintro ⟨α, hα, h⟩
  have h1 := h 1
  rw [pow_one, List.maxSquareReductCount_one (by decide : 0 < 3), Nat.cast_one] at h1
  linarith

/-- Literal refutation over positive lengths `∀ n : ℕ, 1 ≤ n → α ^ n ≤ f_3(n)`, which still
fails at `n = 1` because `List.maxSquareReductCount 3 1 = 1 < α`. -/
theorem not_theorem_ternary_exponential_literal_pos :
    ¬ ∃ α : ℝ, 1 < α ∧ ∀ n : ℕ, 1 ≤ n → α ^ n ≤ (List.maxSquareReductCount 3 n : ℝ) := by
  rintro ⟨α, hα, h⟩
  have h1 := h 1 le_rfl
  rw [pow_one, List.maxSquareReductCount_one (by decide : 0 < 3), Nat.cast_one] at h1
  linarith

/-- Repaired global exponential lower bound for ternary square-free reduct counts: there exist
constants `α > 1` and `c > 0` such that `c * α ^ n ≤ List.maxSquareReductCount 3 n` for all
`n : ℕ`. -/
theorem theorem_ternary_exponential :
    ∃ α : ℝ, 1 < α ∧ ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, c * α ^ n ≤ (List.maxSquareReductCount 3 n : ℝ) := by
  refine ⟨(1.032 : ℝ) ^ ((1 : ℝ) / 504), Real.one_lt_rpow (by norm_num) (by norm_num),
    (1.032 : ℝ)⁻¹, by norm_num, fun n ↦ ?_⟩
  have hstep1 : (1.032 : ℝ)⁻¹ * ((1.032 : ℝ) ^ ((1 : ℝ) / 504)) ^ n ≤
      (1.032 : ℝ) ^ (n / 504) := by
    have h1 := mul_le_mul_of_nonneg_left (rpow_504_pow_eq n) (by norm_num : (0 : ℝ) ≤ (1.032 : ℝ)⁻¹)
    calc (1.032 : ℝ)⁻¹ * ((1.032 : ℝ) ^ ((1 : ℝ) / 504)) ^ n
        ≤ (1.032 : ℝ)⁻¹ * (1.032 * (1.032 : ℝ) ^ (n / 504)) := h1
      _ = (1.032 : ℝ) ^ (n / 504) := by ring
  have htsf := ternarySquareFreeCount_ge_1032 (n / 504)
  have hmax : (List.ternarySquareFreeCount (n / 504) : ℝ) ≤
      (List.maxSquareReductCount 3 n : ℝ) := by
    exact_mod_cast ternarySquareFreeCount_div_504_le n
  exact hstep1.trans (htsf.trans hmax)

/-- Repaired asymptotic exponential lower bound for ternary square-free reduct counts: there
exist `α > 1` and `N : ℕ` (`N = 1512`) such that `α ^ n ≤ List.maxSquareReductCount 3 n` for
all `n ≥ N`. -/
theorem theorem_ternary_exponential_eventually :
    ∃ α : ℝ, 1 < α ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → α ^ n ≤ (List.maxSquareReductCount 3 n : ℝ) := by
  refine ⟨(1.032 : ℝ) ^ ((1 : ℝ) / 504), Real.one_lt_rpow (by norm_num) (by norm_num),
    1512, fun n hn ↦ ?_⟩
  have hm3 : 3 ≤ n / 504 := by omega
  have hlow := List.ternarySquareFreeCount_lower_bound hm3
  have hpos : (0 : ℝ) ≤ (1.032 : ℝ) ^ (n / 504) := by positivity
  have hmax : (List.ternarySquareFreeCount (n / 504) : ℝ) ≤
      (List.maxSquareReductCount 3 n : ℝ) := by
    exact_mod_cast ternarySquareFreeCount_div_504_le n
  exact (rpow_504_pow_eq n).trans (by linarith)

end TernaryExponentialLowerBound

end Papers.arxiv_2011_12822
