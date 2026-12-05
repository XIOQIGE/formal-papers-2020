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

/-!
# Connected Components of Ternary Square-Reduction Graphs and Open Problems

Formalization of Section 2.3 (*Kinship of words*) and Section 3 (*Discussion*) of
*Square-free reducts of words* (`arXiv:2011.12822v1`) by Jarosław Grytczuk and Szymon Stankiewicz.

We prove that the undirected square-reduction graph $\mathcal{G}_3$ on nonempty finite words over
the ternary alphabet `Fin 3` has only finitely many connected components (in fact at most `249`,
the number of nonempty ternary square-free words of length at most `8`). The proof constructs a
computable checker for explicit reduction paths `S_i ⇝ X_i` and `S_i ⇝ Y_i` (`1 ≤ i ≤ 5`) where
`Y_i.length < X_i.length`, verifies that every square-free ternary word of length `9` contains some
`X_i` up to alphabet permutation, and uses length induction to connect every nonempty ternary word
to a square-free word of length at most `8`.

In the second part, we verify rows 1–4 (and the word lengths of rows 5–6) of Table 1 of the paper,
establish alphabet-size monotonicity of `List.maxSquareReductDist` and
`List.maxSquareReductOutDeg`, prove a linear lower bound `n / 2 ≤ List.maxSquareReductDist k n` for
`k ≥ 3` implying positivity of any normalized limit in `List.MaxSquareReductDistLimitConjecture`,
and verify partial boundary cases of `List.MaxSquareReductOutDegConjecture` (`k ≤ 1 ∨ n ≤ 1`) and
`List.SquareReductGraphFiniteComponentsConjecture` (`2 ≤ k ≤ 3`).

## Main declarations

- `Papers.arxiv_2011_12822.reduceStepAt`, `Papers.arxiv_2011_12822.checkReductionSeq`,
  `Papers.arxiv_2011_12822.squareReduces_of_checkReductionSeq`: computable verification and
  soundness of explicit `(index, halfLength)` square-reduction step sequences.
- `Papers.arxiv_2011_12822.X1` .. `X5`, `Y1` .. `Y5`, `S1` .. `S5`: the fifteen witness words,
  together with reduction proofs `S1_reduces_X1` .. `S5_reduces_Y5`.
- `Papers.arxiv_2011_12822.exists_infix_perm_X_of_length_nine`: every length-`9` ternary
  square-free word contains `X_i.map σ` for some `i ∈ {1..5}` and `σ : Equiv.Perm (Fin 3)`.
- `Papers.arxiv_2011_12822.reachable_le_eight_squareReductGraph_three`,
  `Papers.arxiv_2011_12822.theorem_number_of_components`,
  `Papers.arxiv_2011_12822.card_connectedComponent_squareReductGraph_three_le`: every nonempty
  ternary word connects in `List.squareReductGraph 3` to a square-free word of length `≤ 8`, so
  `List.squareReductGraph 3` has finitely many (at most `249`) connected components.
- `Papers.arxiv_2011_12822.table_reducts_row1` .. `table_reducts_row4`,
  `Papers.arxiv_2011_12822.row5_length`, `Papers.arxiv_2011_12822.row6_length`: verification
  of Table 1 words and reduct counts (`2, 3, 4, 5`).
- `Papers.arxiv_2011_12822.maxSquareReductDist_mono_left`,
  `Papers.arxiv_2011_12822.half_le_maxSquareReductDist_of_three_le`,
  `Papers.arxiv_2011_12822.limit_ge_half_of_maxSquareReductDistLimitConjecture`,
  `Papers.arxiv_2011_12822.maxSquareReductOutDeg_mono_left`,
  `Papers.arxiv_2011_12822.maxSquareReductOutDeg_le_self_of_le_one`,
  `Papers.arxiv_2011_12822.conjecture_number_of_components_le_three`: monotonicity and partial
  results toward the Section 3 open conjectures (`List.TernaryReductMissingCountProblem80`,
  `List.TernaryReductMissingValuesConjecture`, `List.MaxSquareReductDistLimitConjecture`,
  `List.MaxSquareReductOutDegConjecture`, and `List.SquareReductGraphFiniteComponentsConjecture`).

## Source correspondence

- `main.tex`:
  - Section 2.3 (`lines 273–306`, `Theorem Number of Components`): `X1` .. `X5`, `Y1` .. `Y5`,
    `S1` .. `S5`, `exists_infix_perm_X_of_length_nine`,
    `reachable_le_eight_squareReductGraph_three`, `theorem_number_of_components`,
    `card_connectedComponent_squareReductGraph_three_le`.
  - Section 3 (`lines 308–369`, `Table Reducts` and open conjectures): `table_reducts_row1` ..
    `table_reducts_row4`, `row5_length`, `row6_length`, `maxSquareReductDist_mono_left`,
    `half_le_maxSquareReductDist_of_three_le`,
    `limit_ge_half_of_maxSquareReductDistLimitConjecture`, `maxSquareReductOutDeg_mono_left`,
    `maxSquareReductOutDeg_le_self_of_le_one`, `conjecture_number_of_components_le_three`.

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2011_12822

section ReductionPathChecker

/-- Apply a single candidate square-reduction step `(i, l)` to `w`, deleting the second half of a
square factor of half-length `l > 0` beginning at index `i`. -/
def reduceStepAt {α : Type*} [DecidableEq α] (w : List α) (p : ℕ × ℕ) : Option (List α) :=
  let (i, l) := p
  if 0 < l ∧ i + 2 * l ≤ w.length ∧ (w.drop i).take l = (w.drop (i + l)).take l then
    some (w.take (i + l) ++ w.drop (i + 2 * l))
  else none

/-- Definitional unfolding of `reduceStepAt`. -/
lemma reduceStepAt_def {α : Type*} [DecidableEq α] (w : List α) (p : ℕ × ℕ) :
    reduceStepAt w p =
      let (i, l) := p
      if 0 < l ∧ i + 2 * l ≤ w.length ∧ (w.drop i).take l = (w.drop (i + l)).take l then
        some (w.take (i + l) ++ w.drop (i + 2 * l))
      else none := rfl

private lemma take_add_eq_take_append_drop_take {α : Type*} (w : List α) {i l : ℕ}
    (hi : i ≤ w.length) : w.take (i + l) = w.take i ++ (w.drop i).take l := by
  conv_lhs => rw [← List.take_append_drop i w]
  rw [List.take_append, List.length_take_of_le hi, Nat.add_sub_cancel_left,
    List.take_take, Nat.min_eq_right (Nat.le_add_right i l)]

/-- Soundness of `reduceStepAt`: returning `some w'` certifies `w.SquareStep w'`. -/
theorem squareStep_of_reduceStepAt {α : Type*} [DecidableEq α] {w w' : List α} {p : ℕ × ℕ}
    (h : reduceStepAt w p = some w') : w.SquareStep w' := by
  rcases p with ⟨i, l⟩
  rw [reduceStepAt_def] at h
  dsimp only at h
  split_ifs at h with hcond
  cases h
  rcases hcond with ⟨hl, hlen, heq⟩
  let u := w.take i
  let x := (w.drop i).take l
  let v := w.drop (i + 2 * l)
  have hx_len : x.length = l := List.length_take_of_le (by rw [List.length_drop]; omega)
  have htake1 : w.take (i + l) = u ++ x := take_add_eq_take_append_drop_take w (by omega)
  have htake2 : w.take (i + 2 * l) = u ++ x ++ x := by
    rw [show i + 2 * l = (i + l) + l by omega,
      take_add_eq_take_append_drop_take w (by omega), htake1, ← heq]
  refine ⟨u, x, v, List.ne_nil_of_length_pos (by omega), ?_, ?_⟩
  · conv_lhs => rw [← List.take_append_drop (i + 2 * l) w, htake2]
  · rw [← htake1]

/-- Check whether `seq` encodes a valid sequence of `(index, halfLength)` square reductions from
`src` to `dst`. -/
def checkReductionSeq {α : Type*} [DecidableEq α] :
    List α → List (ℕ × ℕ) → List α → Bool
  | src, [], dst => decide (src = dst)
  | src, p :: rest, dst =>
    match reduceStepAt src p with
    | some nxt => checkReductionSeq nxt rest dst
    | none => false

/-- Definitional unfolding of `checkReductionSeq`. -/
lemma checkReductionSeq_def {α : Type*} [DecidableEq α] (src : List α)
    (seq : List (ℕ × ℕ)) (dst : List α) :
    checkReductionSeq src seq dst =
      match seq with
      | [] => decide (src = dst)
      | p :: rest =>
        match reduceStepAt src p with
        | some nxt => checkReductionSeq nxt rest dst
        | none => false := by
  cases seq <;> rfl

/-- Soundness of `checkReductionSeq`: returning `true` certifies `src.SquareReduces dst`. -/
theorem squareReduces_of_checkReductionSeq {α : Type*} [DecidableEq α] :
    ∀ {src dst : List α} (seq : List (ℕ × ℕ)),
      checkReductionSeq src seq dst = true → src.SquareReduces dst
  | src, dst, [], h => by
    rw [checkReductionSeq_def] at h
    obtain rfl : src = dst := decide_eq_true_eq.mp h
    exact .refl src
  | src, dst, p :: rest, h => by
    rw [checkReductionSeq_def] at h
    cases hstep : reduceStepAt src p with
    | none => simp [hstep] at h
    | some nxt =>
      simp only [hstep] at h
      exact (List.SquareReduces.single (squareStep_of_reduceStepAt hstep)).trans
        (squareReduces_of_checkReductionSeq rest h)

end ReductionPathChecker

section WitnessWordsAndBridges

/-- The ternary word `X₁ = abcabac` (`Fin 3` encoding `a = 0, b = 1, c = 2`). -/
def X1 : List (Fin 3) := [0, 1, 2, 0, 1, 0, 2]
/-- The ternary word `X₂ = abcacba`. -/
def X2 : List (Fin 3) := [0, 1, 2, 0, 2, 1, 0]
/-- The ternary word `X₃ = abcbabc`. -/
def X3 : List (Fin 3) := [0, 1, 2, 1, 0, 1, 2]
/-- The ternary word `X₄ = abcbacab`. -/
def X4 : List (Fin 3) := [0, 1, 2, 1, 0, 2, 0, 1]
/-- The ternary word `X₅ = abcbacb`. -/
def X5 : List (Fin 3) := [0, 1, 2, 1, 0, 2, 1]

/-- Definitional unfolding of `X1`. -/
lemma X1_def : X1 = [0, 1, 2, 0, 1, 0, 2] := rfl
/-- Definitional unfolding of `X2`. -/
lemma X2_def : X2 = [0, 1, 2, 0, 2, 1, 0] := rfl
/-- Definitional unfolding of `X3`. -/
lemma X3_def : X3 = [0, 1, 2, 1, 0, 1, 2] := rfl
/-- Definitional unfolding of `X4`. -/
lemma X4_def : X4 = [0, 1, 2, 1, 0, 2, 0, 1] := rfl
/-- Definitional unfolding of `X5`. -/
lemma X5_def : X5 = [0, 1, 2, 1, 0, 2, 1] := rfl

/-- The ternary word `Y₁ = abcbac`, strictly shorter than `X₁`. -/
def Y1 : List (Fin 3) := [0, 1, 2, 1, 0, 2]
/-- The ternary word `Y₂ = abcba`, strictly shorter than `X₂`. -/
def Y2 : List (Fin 3) := [0, 1, 2, 1, 0]
/-- The ternary word `Y₃ = abc`, strictly shorter than `X₃`. -/
def Y3 : List (Fin 3) := [0, 1, 2]
/-- The ternary word `Y₄ = abcab`, strictly shorter than `X₄`. -/
def Y4 : List (Fin 3) := [0, 1, 2, 0, 1]
/-- The ternary word `Y₅ = abcacb`, strictly shorter than `X₅`. -/
def Y5 : List (Fin 3) := [0, 1, 2, 0, 2, 1]

/-- Definitional unfolding of `Y1`. -/
lemma Y1_def : Y1 = [0, 1, 2, 1, 0, 2] := rfl
/-- Definitional unfolding of `Y2`. -/
lemma Y2_def : Y2 = [0, 1, 2, 1, 0] := rfl
/-- Definitional unfolding of `Y3`. -/
lemma Y3_def : Y3 = [0, 1, 2] := rfl
/-- Definitional unfolding of `Y4`. -/
lemma Y4_def : Y4 = [0, 1, 2, 0, 1] := rfl
/-- Definitional unfolding of `Y5`. -/
lemma Y5_def : Y5 = [0, 1, 2, 0, 2, 1] := rfl

/-- The common ancestor word `S₁` of length `42` reducing to both `X₁` and `Y₁`. -/
def S1 : List (Fin 3) :=
  [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 2, 0, 1, 0, 2, 0, 1,
   2, 1, 0, 2, 0, 1, 2, 0, 1, 0, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 2]
/-- The common ancestor word `S₂` of length `40` reducing to both `X₂` and `Y₂`. -/
def S2 : List (Fin 3) :=
  [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 2, 0,
   1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 0, 2, 1, 2, 1, 0, 1, 2, 1, 0]
/-- The common ancestor word `S₃` of length `28` reducing to both `X₃` and `Y₃`. -/
def S3 : List (Fin 3) :=
  [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 1, 2]
/-- The common ancestor word `S₄` of length `43` reducing to both `X₄` and `Y₄`. -/
def S4 : List (Fin 3) :=
  [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 2, 0, 1, 0, 2, 0, 1, 2,
   1, 0, 2, 0, 1, 2, 0, 1, 0, 2, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1]
/-- The common ancestor word `S₅` of length `41` reducing to both `X₅` and `Y₅`. -/
def S5 : List (Fin 3) :=
  [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1,
   2, 1, 0, 2, 1, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 1, 2, 1]

/-- Definitional unfolding of `S1`. -/
lemma S1_def : S1 =
    [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 2, 0, 1, 0, 2, 0, 1,
     2, 1, 0, 2, 0, 1, 2, 0, 1, 0, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 2] := rfl
/-- Definitional unfolding of `S2`. -/
lemma S2_def : S2 =
    [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 2, 0,
     1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 0, 2, 1, 2, 1, 0, 1, 2, 1, 0] := rfl
/-- Definitional unfolding of `S3`. -/
lemma S3_def : S3 =
    [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 1, 2] := rfl
/-- Definitional unfolding of `S4`. -/
lemma S4_def : S4 =
    [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 2, 0, 1, 0, 2, 0, 1, 2,
     1, 0, 2, 0, 1, 2, 0, 1, 0, 2, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1] := rfl
/-- Definitional unfolding of `S5`. -/
lemma S5_def : S5 =
    [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1,
     2, 1, 0, 2, 1, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 1, 2, 1] := rfl

/-- `S₁` square-reduces to `X₁`. -/
theorem S1_reduces_X1 : S1.SquareReduces X1 :=
  squareReduces_of_checkReductionSeq
    [(12, 2), (36, 2), (0, 4), (10, 6), (7, 7), (4, 8), (2, 4), (1, 2)] (by decide)

/-- `S₁` square-reduces to `Y₁`. -/
theorem S1_reduces_Y1 : S1.SquareReduces Y1 :=
  squareReduces_of_checkReductionSeq
    [(5, 2), (5, 4), (7, 4), (6, 2), (4, 3), (0, 4), (7, 8), (5, 3), (3, 4), (4, 2)] (by decide)

/-- `S₂` square-reduces to `X₂`. -/
theorem S2_reduces_X2 : S2.SquareReduces X2 :=
  squareReduces_of_checkReductionSeq
    [(0, 4), (1, 2), (26, 4), (8, 8), (3, 6), (0, 7), (4, 2)] (by decide)

/-- `S₂` square-reduces to `Y₂`. -/
theorem S2_reduces_Y2 : S2.SquareReduces Y2 :=
  squareReduces_of_checkReductionSeq
    [(25, 3), (23, 4), (24, 2), (21, 3), (9, 6), (6, 4), (5, 2), (0, 7), (0, 4)] (by decide)

/-- `S₃` square-reduces to `X₃`. -/
theorem S3_reduces_X3 : S3.SquareReduces X3 :=
  squareReduces_of_checkReductionSeq [(6, 4), (9, 4), (8, 2), (0, 9), (5, 2)] (by decide)

/-- `S₃` square-reduces to `Y₃`. -/
theorem S3_reduces_Y3 : S3.SquareReduces Y3 :=
  squareReduces_of_checkReductionSeq [(6, 4), (9, 4), (8, 2), (0, 9), (0, 4), (1, 2)] (by decide)

/-- `S₄` square-reduces to `X₄`. -/
theorem S4_reduces_X4 : S4.SquareReduces X4 :=
  squareReduces_of_checkReductionSeq
    [(5, 2), (22, 3), (5, 4), (7, 4), (6, 2), (4, 3), (0, 4), (3, 4), (5, 4), (2, 5)] (by decide)

/-- `S₄` square-reduces to `Y₄`. -/
theorem S4_reduces_Y4 : S4.SquareReduces Y4 :=
  squareReduces_of_checkReductionSeq
    [(0, 4), (1, 2), (1, 4), (21, 4), (20, 2), (19, 3), (6, 6), (4, 7), (3, 4), (2, 2)] (by decide)

/-- `S₅` square-reduces to `X₅`. -/
theorem S5_reduces_X5 : S5.SquareReduces X5 :=
  squareReduces_of_checkReductionSeq
    [(0, 4), (5, 6), (2, 4), (1, 2), (0, 3), (8, 6), (6, 3), (4, 4), (5, 2)] (by decide)

/-- `S₅` square-reduces to `Y₅`. -/
theorem S5_reduces_Y5 : S5.SquareReduces Y5 :=
  squareReduces_of_checkReductionSeq
    [(0, 4), (1, 2), (21, 6), (8, 8), (3, 6), (0, 7), (4, 2)] (by decide)

/-- Every replacement word `Y_i` is strictly shorter than `X_i` (`1 ≤ i ≤ 5`). -/
theorem length_Y_lt_X :
    Y1.length < X1.length ∧ Y2.length < X2.length ∧ Y3.length < X3.length ∧
      Y4.length < X4.length ∧ Y5.length < X5.length := by decide

/-- Each witness factor `X ∈ [X1, X2, X3, X4, X5]` admits a common nonempty ancestor `S` reducing
to both `X` and a strictly shorter nonempty word `Y`. -/
theorem exists_bridge_of_mem_X {X : List (Fin 3)} (hX : X ∈ [X1, X2, X3, X4, X5]) :
    ∃ S Y : List (Fin 3),
      S ≠ [] ∧ Y ≠ [] ∧ S.SquareReduces X ∧ S.SquareReduces Y ∧ Y.length < X.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | rfl | rfl | rfl
  · exact ⟨S1, Y1, by decide, by decide, S1_reduces_X1, S1_reduces_Y1, length_Y_lt_X.1⟩
  · exact ⟨S2, Y2, by decide, by decide, S2_reduces_X2, S2_reduces_Y2, length_Y_lt_X.2.1⟩
  · exact ⟨S3, Y3, by decide, by decide, S3_reduces_X3, S3_reduces_Y3, length_Y_lt_X.2.2.1⟩
  · exact ⟨S4, Y4, by decide, by decide, S4_reduces_X4, S4_reduces_Y4, length_Y_lt_X.2.2.2.1⟩
  · exact ⟨S5, Y5, by decide, by decide, S5_reduces_X5, S5_reduces_Y5, length_Y_lt_X.2.2.2.2⟩

end WitnessWordsAndBridges

section FinitenessOfComponents

private def permOfPairFun (a b : Fin 3) : Fin 3 → Fin 3
  | 0 => a
  | 1 => b
  | 2 => -(a + b)

private def permOfPairInvFun (a b x : Fin 3) : Fin 3 :=
  if x = a then 0 else if x = b then 1 else 2

private lemma permOfPair_left_inv :
    ∀ a b : Fin 3, a ≠ b → ∀ i : Fin 3, permOfPairInvFun a b (permOfPairFun a b i) = i := by
  decide

private lemma permOfPair_right_inv :
    ∀ a b : Fin 3, a ≠ b → ∀ x : Fin 3, permOfPairFun a b (permOfPairInvFun a b x) = x := by
  decide

private def permOfNe {a b : Fin 3} (hab : a ≠ b) : Equiv.Perm (Fin 3) :=
  ⟨permOfPairFun a b, permOfPairInvFun a b, permOfPair_left_inv a b hab,
    permOfPair_right_inv a b hab⟩

private lemma permOfNe_zero {a b : Fin 3} (hab : a ≠ b) : permOfNe hab 0 = a := rfl
private lemma permOfNe_one {a b : Fin 3} (hab : a ≠ b) : permOfNe hab 1 = b := rfl

private def allPermsFin3 : List (Equiv.Perm (Fin 3)) :=
  [permOfNe (by decide : (0 : Fin 3) ≠ 1), permOfNe (by decide : (1 : Fin 3) ≠ 0),
   permOfNe (by decide : (0 : Fin 3) ≠ 2), permOfNe (by decide : (2 : Fin 3) ≠ 0),
   permOfNe (by decide : (1 : Fin 3) ≠ 2), permOfNe (by decide : (2 : Fin 3) ≠ 1)]

private def hasInfixBool {α : Type*} [DecidableEq α] (sub w : List α) : Bool :=
  (List.range (w.length + 1)).any fun i ↦ (w.drop i).take sub.length == sub

private lemma isInfix_of_hasInfixBool {α : Type*} [DecidableEq α] {sub w : List α}
    (h : hasInfixBool sub w = true) : sub <:+: w := by
  simp only [hasInfixBool, List.any_eq_true, beq_iff_eq] at h
  rcases h with ⟨i, _, hi⟩
  exact hi ▸ (List.take_prefix sub.length (w.drop i)).isInfix.trans (List.drop_suffix i w).isInfix

private lemma sfWords01List_nine_has_X_infix :
    (List.sfWords01List 9).all (fun u ↦
      ([X1, X2, X3, X4, X5] : List (List (Fin 3))).any fun X ↦
        allPermsFin3.any fun σ ↦ hasInfixBool (X.map σ) u) = true := by
  decide

/-- Every ternary square-free word of length `9` contains one of `X₁..X₅` as a contiguous factor
up to a permutation of `Fin 3`. -/
theorem exists_infix_perm_X_of_length_nine {w : List (Fin 3)}
    (hlen : w.length = 9) (hsf : w.IsSquareFree) :
    ∃ X ∈ [X1, X2, X3, X4, X5], ∃ σ : Equiv.Perm (Fin 3), X.map σ <:+: w := by
  rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hlen
  · simp at hlen
  · have hab : a ≠ b := by
      intro heq
      subst heq
      exact hsf [a] (List.cons_ne_nil a []) ⟨[], t, rfl⟩
    let τ := permOfNe hab
    let u := (a :: b :: t).map τ.symm
    have hu_len : u.length = 9 := by simpa [u] using hlen
    have hu_sf : u.IsSquareFree := hsf.map_of_injective τ.symm.injective
    have hu_take : u.take 2 = [0, 1] := by
      simp only [u, List.map_cons, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
      exact ⟨by rw [← permOfNe_zero hab, τ.symm_apply_apply],
        by rw [← permOfNe_one hab, τ.symm_apply_apply]⟩
    have hu_mem : u ∈ List.sfWords01List 9 :=
      List.mem_toFinset.mp ((List.mem_ternarySquareFreeWords01_iff (by decide)).mpr
        ⟨List.mem_ternarySquareFreeWords_iff.mpr ⟨hu_len, hu_sf⟩, hu_take⟩)
    have hall := List.all_eq_true.mp sfWords01List_nine_has_X_infix u hu_mem
    simp only [List.any_eq_true] at hall
    rcases hall with ⟨X, hX, σ', _, hbool⟩
    have hinf : X.map σ' <:+: u := isInfix_of_hasInfixBool hbool
    refine ⟨X, hX, τ * σ', ?_⟩
    have hmap := hinf.map τ
    rw [List.map_map] at hmap
    simpa only [u, List.map_map, Equiv.self_comp_symm, List.map_id, Equiv.Perm.coe_mul] using hmap

/-- Every nonempty finite word over `Fin 3` is connected in `List.squareReductGraph 3` to a
square-free word of length at most `8`. -/
theorem reachable_le_eight_squareReductGraph_three (w : {w : List (Fin 3) // w ≠ []}) :
    ∃ r : {r : List (Fin 3) // r ≠ []},
      r.1.IsSquareFree ∧ r.1.length ≤ 8 ∧ (List.squareReductGraph 3).Reachable w r := by
  have haux : ∀ n : ℕ, ∀ v : {w : List (Fin 3) // w ≠ []}, v.1.length ≤ n →
      ∃ r : {r : List (Fin 3) // r ≠ []},
        r.1.IsSquareFree ∧ r.1.length ≤ 8 ∧ (List.squareReductGraph 3).Reachable v r := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v hvn
      obtain ⟨r₀, hr₀_red, hr₀_sf⟩ := List.exists_squareReduces_isSquareFree v.1
      have hr₀_ne : r₀ ≠ [] := fun hnil ↦ by
        have hhd := hr₀_red.head?
        rw [hnil, List.head?_nil] at hhd
        exact v.2 (List.head?_eq_none_iff.mp hhd.symm)
      have hreach_r₀ : (List.squareReductGraph 3).Reachable v ⟨r₀, hr₀_ne⟩ :=
        List.squareReductGraph_reachable_of_squareReduces v.2 hr₀_ne hr₀_red
      by_cases hle8 : r₀.length ≤ 8
      · exact ⟨⟨r₀, hr₀_ne⟩, hr₀_sf, hle8, hreach_r₀⟩
      · have h9 : 9 ≤ r₀.length := by omega
        have hp_len : (r₀.take 9).length = 9 := List.length_take_of_le h9
        have hp_sf : (r₀.take 9).IsSquareFree :=
          hr₀_sf.of_infix (List.take_prefix 9 r₀).isInfix
        obtain ⟨X, hX, σ, hinf_p⟩ := exists_infix_perm_X_of_length_nine hp_len hp_sf
        have hinf : X.map σ <:+: r₀ := hinf_p.trans (List.take_prefix 9 r₀).isInfix
        rcases hinf with ⟨A, B, hAB⟩
        obtain ⟨S, Y, hS_ne, hY_ne, hSX, hSY, hYX⟩ := exists_bridge_of_mem_X hX
        let r₁ := A ++ S.map σ ++ B
        let r₂ := A ++ Y.map σ ++ B
        have hr₁_ne : r₁ ≠ [] := fun hnil ↦
          hS_ne (List.map_eq_nil_iff.mp
            ((List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hnil).1).2))
        have hr₂_ne : r₂ ≠ [] := fun hnil ↦
          hY_ne (List.map_eq_nil_iff.mp
            ((List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hnil).1).2))
        have hr₁_r₀ : r₁.SquareReduces r₀ := by
          rw [← hAB]
          exact ((hSX.map σ).append_left A).append_right B
        have hr₁_r₂ : r₁.SquareReduces r₂ :=
          ((hSY.map σ).append_left A).append_right B
        have hreach_r₂ : (List.squareReductGraph 3).Reachable v ⟨r₂, hr₂_ne⟩ :=
          hreach_r₀.trans
            ((List.squareReductGraph_reachable_of_squareReduces hr₁_ne hr₀_ne hr₁_r₀).symm.trans
              (List.squareReductGraph_reachable_of_squareReduces hr₁_ne hr₂_ne hr₁_r₂))
        have hr₂_lt : r₂.length < v.1.length := by
          have hr₀_len : r₀.length ≤ v.1.length := hr₀_red.length_le
          have hlen_r₀ : r₀.length = A.length + X.length + B.length := by
            rw [← hAB]; simp [List.length_append, Nat.add_assoc]
          have hlen_r₂ : r₂.length = A.length + Y.length + B.length := by
            simp [r₂, List.length_append, Nat.add_assoc]
          omega
        obtain ⟨r, hr_sf, hr_len, hr_reach⟩ :=
          ih r₂.length (lt_of_lt_of_le hr₂_lt hvn) ⟨r₂, hr₂_ne⟩ le_rfl
        exact ⟨r, hr_sf, hr_len, hreach_r₂.trans hr_reach⟩
  exact haux w.1.length w le_rfl

private def ternarySFUpToEight : Finset (List (Fin 3)) :=
  (Finset.Icc 1 8).biUnion List.ternarySquareFreeWords

private lemma ne_nil_of_mem_ternarySFUpToEight {w : List (Fin 3)}
    (hw : w ∈ ternarySFUpToEight) : w ≠ [] := by
  simp only [ternarySFUpToEight, Finset.mem_biUnion, Finset.mem_Icc,
    List.mem_ternarySquareFreeWords_iff] at hw
  rcases hw with ⟨m, ⟨hm1, _⟩, hlen, _⟩
  exact List.ne_nil_of_length_pos (by omega)

private lemma card_ternarySFUpToEight_le : ternarySFUpToEight.card ≤ 249 := by
  refine Finset.card_biUnion_le.trans ?_
  have hsum : ∑ n ∈ Finset.Icc 1 8, List.ternarySquareFreeCount n = 249 := by
    rw [show Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
      List.ternarySquareFreeCount_one, List.ternarySquareFreeCount_two,
      List.ternarySquareFreeCount_three, List.ternarySquareFreeCount_four,
      List.ternarySquareFreeCount_five, List.ternarySquareFreeCount_six,
      List.ternarySquareFreeCount_seven, List.ternarySquareFreeCount_eight]
    decide
  simpa only [List.ternarySquareFreeCount_def] using hsum.le

private lemma surjective_ternarySFUpToEight_to_components :
    Function.Surjective (fun r : ternarySFUpToEight ↦
      (List.squareReductGraph 3).connectedComponentMk
        ⟨r.1, ne_nil_of_mem_ternarySFUpToEight r.2⟩) := by
  intro c
  obtain ⟨w, hw⟩ := c.exists_rep
  obtain ⟨r, hr_sf, hr_len, hreach⟩ := reachable_le_eight_squareReductGraph_three w
  have hr_mem : r.1 ∈ ternarySFUpToEight := by
    simp only [ternarySFUpToEight, Finset.mem_biUnion, Finset.mem_Icc,
      List.mem_ternarySquareFreeWords_iff]
    exact ⟨r.1.length, ⟨List.length_pos_of_ne_nil r.2, hr_len⟩, rfl, hr_sf⟩
  refine ⟨⟨r.1, hr_mem⟩, ?_⟩
  rw [← hw]
  exact Quot.sound hreach.symm

/-- The undirected ternary square-reduction graph `List.squareReductGraph 3` has finitely many
connected components. -/
theorem theorem_number_of_components : Finite (List.squareReductGraph 3).ConnectedComponent :=
  Finite.of_surjective _ surjective_ternarySFUpToEight_to_components

/-- The number of connected components of `List.squareReductGraph 3` is at most `249` (the
number of nonempty ternary square-free words of length at most `8`). -/
theorem card_connectedComponent_squareReductGraph_three_le :
    Nat.card (List.squareReductGraph 3).ConnectedComponent ≤ 249 := by
  have hle := Nat.card_le_card_of_surjective _ surjective_ternarySFUpToEight_to_components
  have hcard : Nat.card ↥ternarySFUpToEight = ternarySFUpToEight.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (hle.trans_eq hcard).trans card_ternarySFUpToEight_le

end FinitenessOfComponents

section SectionThreeTableAndConjectures

/-- Table 1, row 1 ternary word `abcbabcbc` (`length = 9`, `squareReductCount = 2`). -/
def tableRow1 : List (Fin 3) := [0, 1, 2, 1, 0, 1, 2, 1, 2]
/-- Table 1, row 2 ternary word `abcbabcbcacbcabcb` (`length = 17`, `squareReductCount = 3`). -/
def tableRow2 : List (Fin 3) :=
  [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1]
/-- Table 1, row 3 ternary word `abcbabcbcacbca` (`length = 14`, `squareReductCount = 4`). -/
def tableRow3 : List (Fin 3) := [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0]
/-- Table 1, row 4 ternary word `abcbabcbcacbcabacbcabcb`
(`length = 23`, `squareReductCount = 5`). -/
def tableRow4 : List (Fin 3) :=
  [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1]
/-- Table 1, row 5 ternary word (`length = 54`, reported `79` reducts). -/
def tableRow5 : List (Fin 3) :=
  [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 1,
   2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 2]
/-- Table 1, row 6 ternary word (`length = 49`, reported `81` reducts). -/
def tableRow6 : List (Fin 3) :=
  [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2,
   0, 1, 2, 0, 1, 0, 2, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0]

/-- Definitional unfolding of `tableRow1`. -/
lemma tableRow1_def : tableRow1 = [0, 1, 2, 1, 0, 1, 2, 1, 2] := rfl
/-- Definitional unfolding of `tableRow2`. -/
lemma tableRow2_def : tableRow2 =
    [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1] := rfl
/-- Definitional unfolding of `tableRow3`. -/
lemma tableRow3_def : tableRow3 = [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0] := rfl
/-- Definitional unfolding of `tableRow4`. -/
lemma tableRow4_def : tableRow4 =
    [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1] := rfl
/-- Definitional unfolding of `tableRow5`. -/
lemma tableRow5_def : tableRow5 =
    [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 1,
     2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 2] := rfl
/-- Definitional unfolding of `tableRow6`. -/
lemma tableRow6_def : tableRow6 =
    [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2,
     0, 1, 2, 0, 1, 0, 2, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0] := rfl

private lemma squareReductFinset_of_isSquareFree {w : List (Fin 3)} (hw : w.IsSquareFree) :
    w.squareReductFinset = {w} := by
  rw [List.squareReductFinset_def, ite_eq_left_iff.mpr fun h ↦ absurd hw h]

private lemma squareReductFinset_of_step {w : List (Fin 3)} {s : Finset (List (Fin 3))}
    (hn : ¬ w.IsSquareFree) (hstep : w.squareStepFinset = s) :
    w.squareReductFinset = s.biUnion List.squareReductFinset := by
  rw [List.squareReductFinset_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn, hstep]

private def r2_0 : List (Fin 3) := [0, 1, 2, 1]
private def r2_1 : List (Fin 3) := [0, 1, 2, 0, 1, 2, 1]
private def r2_2 : List (Fin 3) := [0, 1, 2, 1, 0, 1, 2, 1]
private def r2_3 : List (Fin 3) := [0, 1, 2, 1, 2, 0, 1, 2, 1]
private def r2_4 : List (Fin 3) := [0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1]
private def r2_5 : List (Fin 3) := [0, 1, 2, 1, 0, 1, 2, 0, 1, 2, 1]
private def r2_6 : List (Fin 3) := [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 1, 2, 1]
private def r2_7 : List (Fin 3) := [0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1]
private def r2_8 : List (Fin 3) := [0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1]

private lemma srf_r2_0 : r2_0.squareReductFinset = {r2_0} :=
  squareReductFinset_of_isSquareFree (by decide)
private lemma srf_r2_1 : r2_1.squareReductFinset = {r2_0} := by
  rw [squareReductFinset_of_step (by decide) (by decide : r2_1.squareStepFinset = {r2_0}),
    Finset.singleton_biUnion, srf_r2_0]
private lemma srf_r2_2 : r2_2.squareReductFinset = {r2_0} := by
  rw [squareReductFinset_of_step (by decide) (by decide : r2_2.squareStepFinset = {r2_0}),
    Finset.singleton_biUnion, srf_r2_0]
private lemma srf_r2_3 : r2_3.squareReductFinset = {r2_0} := by
  rw [squareReductFinset_of_step (by decide) (by decide : r2_3.squareStepFinset = {r2_1}),
    Finset.singleton_biUnion, srf_r2_1]
private lemma srf_r2_4 : r2_4.squareReductFinset = {r2_4} :=
  squareReductFinset_of_isSquareFree (by decide)
private lemma srf_r2_5 : r2_5.squareReductFinset = {r2_0} := by
  rw [squareReductFinset_of_step (by decide) (by decide : r2_5.squareStepFinset = {r2_2}),
    Finset.singleton_biUnion, srf_r2_2]
private lemma srf_r2_6 : r2_6.squareReductFinset = {r2_0} := by
  rw [squareReductFinset_of_step (by decide) (by decide : r2_6.squareStepFinset = {r2_5, r2_3}),
    Finset.biUnion_insert, Finset.singleton_biUnion, srf_r2_5, srf_r2_3]; decide
private lemma srf_r2_7 : r2_7.squareReductFinset = {r2_4, r2_0} := by
  rw [squareReductFinset_of_step (by decide) (by decide : r2_7.squareStepFinset = {r2_4, r2_3}),
    Finset.biUnion_insert, Finset.singleton_biUnion, srf_r2_4, srf_r2_3]; decide
private lemma srf_r2_8 : r2_8.squareReductFinset = {r2_8} :=
  squareReductFinset_of_isSquareFree (by decide)
private lemma srf_tableRow2 : tableRow2.squareReductFinset = {r2_8, r2_0, r2_4} := by
  rw [squareReductFinset_of_step (by decide)
      (by decide : tableRow2.squareStepFinset = {r2_8, r2_6, r2_7}),
    Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
    srf_r2_8, srf_r2_6, srf_r2_7]; decide

private def r3_0 : List (Fin 3) := [0, 1, 2, 0]
private def r3_1 : List (Fin 3) := [0, 1, 2, 1, 2, 0]
private def r3_2 : List (Fin 3) := [0, 1, 2, 0, 2, 1, 2, 0]
private def r3_3 : List (Fin 3) := [0, 1, 2, 1, 0, 1, 2, 0]
private def r3_4 : List (Fin 3) := [0, 1, 2, 1, 0, 1, 2, 1, 2, 0]
private def r3_5 : List (Fin 3) := [0, 1, 2, 1, 2, 0, 2, 1, 2, 0]
private def r3_6 : List (Fin 3) := [0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0]

private lemma srf_r3_0 : r3_0.squareReductFinset = {r3_0} :=
  squareReductFinset_of_isSquareFree (by decide)
private lemma srf_r3_1 : r3_1.squareReductFinset = {r3_0} := by
  rw [squareReductFinset_of_step (by decide) (by decide : r3_1.squareStepFinset = {r3_0}),
    Finset.singleton_biUnion, srf_r3_0]
private lemma srf_r3_2 : r3_2.squareReductFinset = {r3_2} :=
  squareReductFinset_of_isSquareFree (by decide)
private lemma srf_r3_3 : r3_3.squareReductFinset = {r3_3} :=
  squareReductFinset_of_isSquareFree (by decide)
private lemma srf_r3_4 : r3_4.squareReductFinset = {r3_3, r3_0} := by
  rw [squareReductFinset_of_step (by decide) (by decide : r3_4.squareStepFinset = {r3_3, r3_1}),
    Finset.biUnion_insert, Finset.singleton_biUnion, srf_r3_3, srf_r3_1]; decide
private lemma srf_r3_5 : r3_5.squareReductFinset = {r3_2, r3_0} := by
  rw [squareReductFinset_of_step (by decide) (by decide : r3_5.squareStepFinset = {r3_2, r3_1}),
    Finset.biUnion_insert, Finset.singleton_biUnion, srf_r3_2, srf_r3_1]; decide
private lemma srf_r3_6 : r3_6.squareReductFinset = {r3_6} :=
  squareReductFinset_of_isSquareFree (by decide)
private lemma srf_tableRow3 : tableRow3.squareReductFinset = {r3_6, r3_3, r3_0, r3_2} := by
  rw [squareReductFinset_of_step (by decide)
      (by decide : tableRow3.squareStepFinset = {r3_6, r3_4, r3_5}),
    Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
    srf_r3_6, srf_r3_4, srf_r3_5]; decide

private def r4_0 : List (Fin 3) := [0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1]
private def r4_1 : List (Fin 3) := [0, 1, 2, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1]
private def r4_2 : List (Fin 3) := [0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1]
private def r4_3 : List (Fin 3) := [0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1]
private def r4_4 : List (Fin 3) := [0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1]
private def r4_5 : List (Fin 3) := [0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1]
private def r4_6 : List (Fin 3) := [0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1]

private lemma srf_r4_0 : r4_0.squareReductFinset = {r4_0} :=
  squareReductFinset_of_isSquareFree (by decide)
private lemma srf_r4_1 : r4_1.squareReductFinset = {r4_0} := by
  rw [squareReductFinset_of_step (by decide) (by decide : r4_1.squareStepFinset = {r4_0}),
    Finset.singleton_biUnion, srf_r4_0]
private lemma srf_r4_2 : r4_2.squareReductFinset = {r2_4} := by
  rw [squareReductFinset_of_step (by decide) (by decide : r4_2.squareStepFinset = {r2_4}),
    Finset.singleton_biUnion, srf_r2_4]
private lemma srf_r4_3 : r4_3.squareReductFinset = {r4_3} :=
  squareReductFinset_of_isSquareFree (by decide)
private lemma srf_r4_4 : r4_4.squareReductFinset = {r4_3, r4_0} := by
  rw [squareReductFinset_of_step (by decide) (by decide : r4_4.squareStepFinset = {r4_3, r4_1}),
    Finset.biUnion_insert, Finset.singleton_biUnion, srf_r4_3, srf_r4_1]; decide
private lemma srf_r4_5 : r4_5.squareReductFinset = {r2_4, r4_0, r2_0} := by
  rw [squareReductFinset_of_step (by decide)
      (by decide : r4_5.squareStepFinset = {r4_2, r4_1, r2_7}),
    Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
    srf_r4_2, srf_r4_1, srf_r2_7]; decide
private lemma srf_r4_6 : r4_6.squareReductFinset = {r2_8} := by
  rw [squareReductFinset_of_step (by decide) (by decide : r4_6.squareStepFinset = {r2_8}),
    Finset.singleton_biUnion, srf_r2_8]
private lemma srf_tableRow4 : tableRow4.squareReductFinset = {r2_8, r4_3, r4_0, r2_0, r2_4} := by
  rw [squareReductFinset_of_step (by decide)
      (by decide : tableRow4.squareStepFinset = {r4_6, r4_4, tableRow2, r4_5}),
    Finset.biUnion_insert, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
    srf_r4_6, srf_r4_4, srf_tableRow2, srf_r4_5]; decide

/-- Table 1, row 1: `tableRow1` has length `9` and `2` distinct square-free reducts. -/
theorem table_reducts_row1 : tableRow1.length = 9 ∧ tableRow1.squareReductCount = 2 :=
  ⟨by decide, List.squareReductCount_abcbabcbc⟩

/-- Table 1, row 2: `tableRow2` has length `17` and `3` distinct square-free reducts. -/
theorem table_reducts_row2 : tableRow2.length = 17 ∧ tableRow2.squareReductCount = 3 := by
  refine ⟨by decide, ?_⟩
  rw [← List.card_squareReductFinset, srf_tableRow2]
  decide

/-- Table 1, row 3: `tableRow3` has length `14` and `4` distinct square-free reducts. -/
theorem table_reducts_row3 : tableRow3.length = 14 ∧ tableRow3.squareReductCount = 4 := by
  refine ⟨by decide, ?_⟩
  rw [← List.card_squareReductFinset, srf_tableRow3]
  decide

/-- Table 1, row 4: `tableRow4` has length `23` and `5` distinct square-free reducts. -/
theorem table_reducts_row4 : tableRow4.length = 23 ∧ tableRow4.squareReductCount = 5 := by
  refine ⟨by decide, ?_⟩
  rw [← List.card_squareReductFinset, srf_tableRow4]
  decide

/-- Table 1, row 5: `tableRow5` has length `54`. -/
theorem row5_length : tableRow5.length = 54 := by decide

/-- Table 1, row 6: `tableRow6` has length `49`. -/
theorem row6_length : tableRow6.length = 49 := by decide

/-- Every integer `1 ≤ m ≤ 5` is realized as `w.squareReductCount` for some ternary word `w`,
hence does not lie in the missing-value set of `List.TernaryReductMissingValuesConjecture`. -/
theorem not_mem_missingValues_of_le_five {m : ℕ} (hm1 : 1 ≤ m) (hm5 : m ≤ 5) :
    m ∉ {k : ℕ | 0 < k ∧ ¬ ∃ w : List (Fin 3), w.squareReductCount = k} := by
  simp only [Set.mem_ofPred_eq, not_and, not_not]
  intro _
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with rfl | rfl | rfl | rfl | rfl
  · exact ⟨[0], List.squareReductCount_eq_one_of_isSquareFree (List.isSquareFree_singleton 0)⟩
  · exact ⟨tableRow1, table_reducts_row1.2⟩
  · exact ⟨tableRow2, table_reducts_row2.2⟩
  · exact ⟨tableRow3, table_reducts_row3.2⟩
  · exact ⟨tableRow4, table_reducts_row4.2⟩

/-- Increasing alphabet size never decreases `List.maxSquareReductDist`. -/
theorem maxSquareReductDist_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (n : ℕ) :
    List.maxSquareReductDist k₁ n ≤ List.maxSquareReductDist k₂ n := by
  refine Finset.sup_le fun w hw ↦ ?_
  rw [List.mem_wordsOfLength] at hw
  rw [← List.squareReductDist_map_of_injective (Fin.castLE_injective hk) w]
  exact List.squareReductDist_le_maxSquareReductDist (by simp [hw])

/-- Increasing alphabet size never decreases `List.maxSquareReductOutDeg`. -/
theorem maxSquareReductOutDeg_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (n : ℕ) :
    List.maxSquareReductOutDeg k₁ n ≤ List.maxSquareReductOutDeg k₂ n := by
  refine Finset.sup_le fun w hw ↦ ?_
  rw [List.mem_wordsOfLength] at hw
  rw [← List.squareReductOutDeg_map_of_injective (Fin.castLE_injective hk) w]
  exact List.squareReductOutDeg_le_maxSquareReductOutDeg (by simp [hw])

/-- Partial verification of `List.SquareReductGraphFiniteComponentsConjecture`: the undirected
square-reduction graph `List.squareReductGraph k` has finitely many connected components for
`2 ≤ k ≤ 3`. -/
theorem conjecture_number_of_components_le_three (k : ℕ) (hk2 : 2 ≤ k) (hk3 : k ≤ 3) :
    Finite (List.squareReductGraph k).ConnectedComponent := by
  rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
  · exact List.finite_connectedComponent_squareReductGraph_two
  · exact theorem_number_of_components

/-- Boundary verification of `List.MaxSquareReductOutDegConjecture`: when `k ≤ 1` or `n ≤ 1`,
every word of length `n` over `Fin k` has out-degree at most `n` in the square-reduction
digraph. -/
theorem maxSquareReductOutDeg_le_self_of_le_one (k n : ℕ) (h : k ≤ 1 ∨ n ≤ 1) :
    List.maxSquareReductOutDeg k n ≤ n := by
  rcases h with hk | hn
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · refine Finset.sup_le fun w hw ↦ ?_
      rw [List.mem_wordsOfLength] at hw
      cases n with
      | zero =>
        obtain rfl : w = [] := List.length_eq_zero_iff.mp hw
        simp [List.squareReductOutDeg_eq_zero_iff.mpr List.isSquareFree_nil]
      | succ m => exact Fin.elim0 (w[0]'(by omega))
    · refine Finset.sup_le fun w hw ↦ ?_
      rw [List.mem_wordsOfLength] at hw
      have hsub : w.squareStepFinset ⊆
          (Finset.range n).image (fun m ↦ List.replicate m (0 : Fin 1)) := by
        intro w' hw'
        rw [List.mem_squareStepFinset_iff] at hw'
        refine Finset.mem_image.mpr
          ⟨w'.length, Finset.mem_range.mpr (hw'.length_lt.trans_eq hw), ?_⟩
        exact (List.eq_replicate_iff.mpr ⟨rfl, fun x _ ↦ Subsingleton.elim x (0 : Fin 1)⟩).symm
      rw [List.squareReductOutDeg_eq_card_squareStepFinset]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_range n))
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · simp
    · simp

private lemma infix_replicate_iff {α : Type*} {k : ℕ} {a : α} {l : List α} :
    List.replicate k a <:+: l ↔ ∃ i : ℕ, i + k ≤ l.length ∧ ∀ j < k, l[i + j]? = some a := by
  constructor
  · rintro ⟨L, R, rfl⟩
    refine ⟨L.length, by simp, fun j hj ↦ ?_⟩
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right L.length j),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [hj]),
      List.getElem?_eq_getElem (by simp [hj]), List.getElem_replicate]
  · rintro ⟨i, hik, hj⟩
    refine ⟨l.take i, l.drop (i + k), List.ext_getElem (by simp; omega) fun m hm _ ↦ ?_⟩
    have hm_len : m < l.length := by simp at hm; omega
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hm, ← List.getElem?_eq_getElem hm_len]
    by_cases h1 : m < i
    · rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
        List.getElem?_take_of_lt h1]
    · by_cases h2 : m < i + k
      · have hmk : m - i < k := by omega
        have hlen_ti : (l.take i).length = i := List.length_take_of_le (by omega)
        rw [List.append_assoc, List.getElem?_append_right (by simp; omega), hlen_ti,
          List.getElem?_append_left (by simp [hmk]), List.getElem?_eq_getElem (by simp [hmk]),
          List.getElem_replicate]
        have hpt := hj (m - i) hmk
        rw [show i + (m - i) = m by omega] at hpt
        exact hpt.symm
      · have hlen_tir : (l.take i ++ List.replicate k a).length = i + k := by
          simp [List.length_take_of_le (by omega : i ≤ l.length)]
        rw [List.getElem?_append_right (by rw [hlen_tir]; omega), hlen_tir, List.getElem?_drop]
        congr 1; omega

private lemma replicate_le_two_of_infix_expandRuns {u : List (Fin 3)}
    (hu : u.IsChain (· ≠ ·)) {ρ : Fin u.length → ℕ} (hρ1 : ∀ i, 1 ≤ ρ i)
    (hρ2 : ∀ i, ρ i ≤ 2) {k : ℕ} {a : Fin 3}
    (hinf : List.replicate k a <:+: List.expandRuns u ρ) : k ≤ 2 := by
  induction u generalizing k with
  | nil =>
    rw [List.expandRuns_nil] at hinf
    have := hinf.length_le
    simp at this
    omega
  | cons b t ih =>
    rw [List.expandRuns_cons] at hinf
    cases t with
    | nil =>
      rw [List.expandRuns_nil, List.append_nil] at hinf
      have := hinf.length_le
      have hb := hρ2 0
      simp only [List.length_replicate] at this
      omega
    | cons c t' =>
      rcases List.isChain_cons_cons.mp hu with ⟨hbc, hct⟩
      by_contra! hk
      obtain ⟨i, hik, hget⟩ := infix_replicate_iff.mp hinf
      by_cases hi1 : i + k ≤ ρ 0
      · have := hρ2 0; omega
      · by_cases hi2 : ρ 0 ≤ i
        · have hsub : List.replicate k a <:+:
              List.expandRuns (c :: t') (fun t ↦ ρ t.succ) := by
            refine infix_replicate_iff.mpr ⟨i - ρ 0, by simp at hik ⊢; omega, fun j hj ↦ ?_⟩
            have hpt := hget j hj
            rw [List.getElem?_append_right (by simp; omega), List.length_replicate] at hpt
            rwa [show i - ρ 0 + j = i + j - ρ 0 by omega]
          exact absurd (ih hct (fun t ↦ hρ1 t.succ) (fun t ↦ hρ2 t.succ) hsub) (by omega)
        · have hi_lt : i < ρ 0 := by omega
          have hi_gt : ρ 0 < i + k := by omega
          have ha_eq_b : a = b := by
            have hpt := hget 0 (by omega)
            rw [Nat.add_zero, List.getElem?_append_left (by simp [hi_lt]),
              List.getElem?_eq_getElem (by simp [hi_lt]), List.getElem_replicate] at hpt
            exact (Option.some.inj hpt).symm
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (hρ1 ⟨1, by simp⟩)
          have htail : List.expandRuns (c :: t') (fun t ↦ ρ t.succ) =
              c :: (List.replicate m c ++ List.expandRuns t' (fun t ↦ ρ t.succ.succ)) := by
            rw [List.expandRuns_cons, show ρ (Fin.succ 0) = m + 1 from hm,
              List.replicate_succ, List.cons_append]
          have ha_eq_c : a = c := by
            have hpt := hget (ρ 0 - i) (by omega)
            rw [show i + (ρ 0 - i) = ρ 0 by omega,
              List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
              htail, List.getElem?_cons_zero] at hpt
            exact (Option.some.inj hpt).symm
          exact hbc (ha_eq_b.symm.trans ha_eq_c)

private lemma squareReduces_replicate_le_two {u : List (Fin 3)} (hu : u.IsSquareFree)
    {ρ : Fin u.length → ℕ} (hρ1 : ∀ i, 1 ≤ ρ i) (hρ2 : ∀ i, ρ i ≤ 2)
    {z : List (Fin 3)} (hred : (List.expandRuns u ρ).SquareReduces z) :
    ∀ k : ℕ, ∀ a : Fin 3, List.replicate k a <:+: z → k ≤ 2 := by
  induction hred with
  | refl => exact fun _ _ h ↦ replicate_le_two_of_infix_expandRuns hu.isChain_ne hρ1 hρ2 h
  | @tail z₁ z₂ hred₁ hstep ih =>
    intro k b hinf
    obtain ⟨ρ₁, hρ₁, rfl⟩ := List.exists_expandRuns_of_squareReduces_expandRuns hu hρ1 hred₁
    rcases hstep with ⟨s, x, t, hx, hz₁, rfl⟩
    have hsq : x ++ x <:+: List.expandRuns u ρ₁ :=
      ⟨s, t, by rw [hz₁]; simp [List.append_assoc]⟩
    obtain ⟨i, m, hm, rfl⟩ := List.isSquare_of_infix_expandRuns hu hρ₁ hx hsq
    have hm1 : m = 1 := by
      have h2m : List.replicate (2 * m) u[i] <:+: List.expandRuns u ρ₁ := by
        rw [show 2 * m = m + m by omega, List.replicate_add]
        exact hsq
      have hle := ih (2 * m) u[i] h2m
      omega
    subst hm1
    simp only [List.replicate_one] at hz₁ hinf
    obtain ⟨p, hp, hget⟩ := infix_replicate_iff.mp hinf
    by_cases h1 : p + k ≤ s.length
    · refine ih k b (infix_replicate_iff.mpr ⟨p, ?_, fun j hj ↦ ?_⟩)
      · rw [hz₁]; simp only [List.length_append, List.length_singleton] at hp ⊢; omega
      · have hpt := hget j hj
        have hlen_lt : p + j < s.length := by omega
        rw [List.append_assoc, List.getElem?_append_left hlen_lt] at hpt
        rw [hz₁, List.append_assoc, List.append_assoc, List.getElem?_append_left hlen_lt]
        exact hpt
    · by_cases h2 : s.length + 1 ≤ p
      · refine ih k b (infix_replicate_iff.mpr ⟨p + 1, ?_, fun j hj ↦ ?_⟩)
        · rw [hz₁]; simp only [List.length_append, List.length_singleton] at hp ⊢; omega
        · have hpt := hget j hj
          have hge1 : s.length + 1 ≤ p + j := by omega
          have hge2 : (s ++ [u[i], u[i]]).length ≤ p + 1 + j := by
            simp only [List.length_append, List.length_cons, List.length_nil]; omega
          rw [show s ++ [u[i]] ++ t = (s ++ [u[i]]) ++ t from rfl,
            List.getElem?_append_right (by simpa [List.length_append] using hge1)] at hpt
          rw [hz₁, show s ++ [u[i]] ++ [u[i]] ++ t = (s ++ [u[i], u[i]]) ++ t by
              simp [List.append_assoc],
            List.getElem?_append_right hge2]
          simpa [List.length_append, show p + 1 + j - (s.length + 2) = p + j - (s.length + 1) by
            omega] using hpt
      · have hp_le : p ≤ s.length := by omega
        have hk_gt : s.length < p + k := by omega
        have hb_eq : b = u[i] := by
          have hpt := hget (s.length - p) (by omega)
          rw [show p + (s.length - p) = s.length by omega, List.append_assoc,
            List.getElem?_append_right le_rfl, Nat.sub_self, List.cons_append,
            List.getElem?_cons_zero] at hpt
          exact (Option.some.inj hpt).symm
        subst hb_eq
        have hle : k + 1 ≤ 2 := by
          refine ih (k + 1) u[i] (infix_replicate_iff.mpr ⟨p, ?_, fun j hj ↦ ?_⟩)
          · rw [hz₁]
            simp only [List.length_append, List.length_cons, List.length_nil] at hp ⊢
            omega
          · by_cases hj1 : p + j < s.length
            · have hpt := hget j (by omega)
              rw [List.append_assoc, List.getElem?_append_left hj1] at hpt
              rw [hz₁, List.append_assoc, List.append_assoc, List.getElem?_append_left hj1]
              exact hpt
            · by_cases hj2 : p + j = s.length
              · rw [hj2, hz₁, show s ++ [u[i]] ++ [u[i]] ++ t = s ++ ([u[i], u[i]] ++ t) by
                    simp [List.append_assoc],
                  List.getElem?_append_right le_rfl, Nat.sub_self, List.cons_append,
                  List.getElem?_cons_zero]
              · by_cases hj3 : p + j = s.length + 1
                · rw [hj3, hz₁, show s ++ [u[i]] ++ [u[i]] ++ t =
                      (s ++ [u[i]]) ++ ([u[i]] ++ t) by simp [List.append_assoc],
                    List.getElem?_append_right (by simp),
                    show s.length + 1 - (s ++ [u[i]]).length = 0 by simp,
                    List.cons_append, List.getElem?_cons_zero]
                · have hge2 : s.length + 2 ≤ p + j := by omega
                  have hj_pos : 1 ≤ j := by omega
                  have hpt := hget (j - 1) (by omega)
                  rw [show s ++ [u[i]] ++ t = (s ++ [u[i]]) ++ t from rfl,
                    List.getElem?_append_right (by simp; omega)] at hpt
                  rw [hz₁, show s ++ [u[i]] ++ [u[i]] ++ t = (s ++ [u[i], u[i]]) ++ t by
                      simp [List.append_assoc],
                    List.getElem?_append_right (by
                      simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
                  simpa [List.length_append, show p + j - (s.length + 2) =
                    p + (j - 1) - (s.length + 1) by omega] using hpt
        omega

private lemma length_le_add_dist_expandRuns {u : List (Fin 3)} (hu : u.IsSquareFree)
    {ρ : Fin u.length → ℕ} (hρ1 : ∀ i, 1 ≤ ρ i) (hρ2 : ∀ i, ρ i ≤ 2) :
    ∀ (d : ℕ) {z r : List (Fin 3)}, (List.expandRuns u ρ).SquareReduces z →
      List.SquareReducesIn d z r → z.length ≤ r.length + d
  | 0, _, _, _, h => by rw [List.squareReducesIn_zero_iff.mp h]; omega
  | d + 1, z, r, hz, h => by
    rw [List.squareReducesIn_succ_iff] at h
    rcases h with ⟨z', hstep, hrest⟩
    have hz' : (List.expandRuns u ρ).SquareReduces z' := hz.trans (.single hstep)
    have ih := length_le_add_dist_expandRuns hu hρ1 hρ2 d hz' hrest
    obtain ⟨ρ₁, hρ₁, hz_eq⟩ := List.exists_expandRuns_of_squareReduces_expandRuns hu hρ1 hz
    rcases hstep with ⟨s, x, t, hx, hzs, rfl⟩
    have hsq : x ++ x <:+: List.expandRuns u ρ₁ :=
      ⟨s, t, by rw [← hz_eq, hzs]; simp [List.append_assoc]⟩
    obtain ⟨i, m, hm, rfl⟩ := List.isSquare_of_infix_expandRuns hu hρ₁ hx hsq
    have h2m : List.replicate (2 * m) u[i] <:+: z := by
      rw [hz_eq, show 2 * m = m + m by omega, List.replicate_add]
      exact hsq
    have hm_le := squareReduces_replicate_le_two hu hρ1 hρ2 hz (2 * m) u[i] h2m
    have hm1 : m = 1 := by omega
    subst hm1
    rw [hzs]
    simp only [List.length_append, List.length_replicate] at ih ⊢
    omega

private lemma length_expandRuns {α : Type*} (c : List α) (ρ : Fin c.length → ℕ) :
    (List.expandRuns c ρ).length = ∑ i : Fin c.length, ρ i := by
  induction c with
  | nil => simp
  | cons a t ih =>
    rw [List.expandRuns_cons, List.length_append, List.length_replicate, ih]
    exact (Fin.sum_univ_succ ρ).symm

/-- For every alphabet size `k ≥ 3` and length `n : ℕ`, at least `n / 2` steps are required in the
worst case: `n / 2 ≤ List.maxSquareReductDist k n`. -/
theorem half_le_maxSquareReductDist_of_three_le {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    n / 2 ≤ List.maxSquareReductDist k n := by
  refine le_trans ?_ (maxSquareReductDist_mono_left hk n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let m := (n + 1) / 2
    let u := List.infPrefix List.ternarySquareFreeInf m
    have hu_len : u.length = m := List.length_infPrefix _ _
    have hu_sf : u.IsSquareFree :=
      InfiniteWord.isSquareFree_iff_forall_infPrefix.mp List.isSquareFree_ternarySquareFreeInf m
    let ρ : Fin u.length → ℕ := fun i ↦ if i.1 < n - m then 2 else 1
    have hρ1 : ∀ i, 1 ≤ ρ i := fun i ↦ by dsimp [ρ]; split_ifs <;> omega
    have hρ2 : ∀ i, ρ i ≤ 2 := fun i ↦ by dsimp [ρ]; split_ifs <;> omega
    let w := List.expandRuns u ρ
    have hw_len : w.length = n := by
      have hsum : (∑ i : Fin u.length, ρ i) = (∑ i : Fin u.length, 1) +
          ∑ i : Fin u.length, if i.1 < n - m then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [ρ]; split_ifs <;> omega
      have hcard_lt : (∑ i : Fin u.length, if i.1 < n - m then 1 else 0) = n - m := by
        rw [← Finset.card_filter]
        have hbij : Finset.filter (fun i : Fin u.length ↦ i.1 < n - m) Finset.univ =
            Finset.image (fun j : Fin (n - m) ↦ ⟨j.1, by omega⟩) Finset.univ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, by rintro ⟨j, rfl⟩; exact j.2⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ by
          simpa [Fin.ext_iff] using h), Finset.card_fin]
      rw [length_expandRuns, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, hcard_lt, hu_len]
      omega
    obtain ⟨r, hr_sf, hr_red⟩ := w.squareReductDist_spec
    have hr_mem : r ∈ w.squareReducts := ⟨hr_red.to_squareReduces, hr_sf⟩
    rw [List.squareReducts_expandRuns_eq_singleton hu_sf hρ1, Set.mem_singleton_iff] at hr_mem
    subst hr_mem
    have hdist_le := length_le_add_dist_expandRuns hu_sf hρ1 hρ2 w.squareReductDist (.refl w) hr_red
    rw [hw_len, hu_len] at hdist_le
    have hm_le : n / 2 ≤ w.squareReductDist := by omega
    exact hm_le.trans (List.squareReductDist_le_maxSquareReductDist hw_len)

/-- Partial verification of the normalized-limit positivity remark on
`List.MaxSquareReductDistLimitConjecture`: for every `k ≥ 3`, any limit `L` of
`(List.maxSquareReductDist k n : ℝ) / n` as `n → ∞` satisfies `1 / 2 ≤ L` (in particular
`0 < L`). -/
theorem limit_ge_half_of_maxSquareReductDistLimitConjecture {k : ℕ} (hk : 3 ≤ k) {L : ℝ}
    (hL : Filter.Tendsto (fun n : ℕ ↦ (List.maxSquareReductDist k n : ℝ) / n)
      Filter.atTop (nhds L)) : (1 / 2 : ℝ) ≤ L := by
  have hge_half : ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 : ℝ) ≤
      (List.maxSquareReductDist k (2 * n) : ℝ) / (2 * n) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnat := half_le_maxSquareReductDist_of_three_le hk (2 * n)
    rw [Nat.mul_div_right _ (by decide)] at hnat
    have hreal : (n : ℝ) ≤ (List.maxSquareReductDist k (2 * n) : ℝ) := by exact_mod_cast hnat
    have hpos : (0 : ℝ) < 2 * n := by positivity
    rw [le_div_iff₀ hpos]
    linarith
  have hsub : Filter.Tendsto (fun n : ℕ ↦ (List.maxSquareReductDist k (2 * n) : ℝ) / (2 * n))
      Filter.atTop (nhds L) := by
    have h2n : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      exact ⟨b, fun n hn ↦ by omega⟩
    simpa only [Function.comp_def, Nat.cast_mul, Nat.cast_ofNat] using hL.comp h2n
  exact ge_of_tendsto hsub hge_half

end SectionThreeTableAndConjectures

end Papers.arxiv_2011_12822
