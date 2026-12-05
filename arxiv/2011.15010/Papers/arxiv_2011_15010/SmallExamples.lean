module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengcheng Yang, "A Problem of Erd\"{o}s
   Concerning Lattice Cubes", arXiv:2011.15010, https://arxiv.org/abs/2011.15010. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_15010.SmallCubes
public import Papers.arxiv_2011_15010.OddMiddleTrials
public import Papers.arxiv_2011_15010.OddMiddleLowerBound

/-!
# Exact Values, Uniqueness, and Non-Uniqueness at Small Odd Middle Cases

This module formalizes the exact small-$k$ extremal values, uniqueness at $(k, n) = (3, 7)$, and
non-uniqueness witnesses at $(k, n) = (2, 5)$ and $(4, 9)$ from Section 3.2, together with the
two-dimensional complementary asymptotic bound from Section 4 of Chengcheng Yang's preprint
*A Problem of Erd\"{o}s Concerning Lattice Cubes* (`arXiv:2011.15010`), in Lean with standard
axioms:

1. At $(k, n) = (2, 5)$, an explicit $5 \times 5$ $\{0, 1\}$-matrix `fiveAltMatrix` with $13$ ones
   and no $2 \times 2$ zero minor that is not row-and-column equivalent to `trial1Matrix 2`.
2. At $(k, n) = (3, 7)$, the exact value $\alpha(3, 7) = 16$ and uniqueness of the extremal matrix
   `trial2OddMatrix 3` up to row and column permutations.
3. At $(k, n) = (4, 9)$, the exact value $\alpha(4, 9) = 20$ and an explicit $9 \times 9$
   $\{0, 1\}$-matrix `nineAltMatrix` with $20$ ones and no $4 \times 4$ zero minor that is not
   row-and-column equivalent to `trial2EvenMatrix 4`.
4. At $(k, n) = (5, 11)$, the exact value $\alpha(5, 11) = 23$.
5. For the two-dimensional grid problem, the complementary asymptotic
   $n^2 - \alpha(2, n) = O(n^{3/2})$ as $n \to \infty$.

## Main declarations

* `Papers.arxiv_2011_15010.RowColEquiv.card_rowSum_eq`: invariance of the row-sum multiplicity
  under row and column permutations.
* `Papers.arxiv_2011_15010.fiveAltMatrix`, `hasNoZeroMinor_fiveAltMatrix`,
  `exists_non_rowColEquiv_two_five`: alternative $5 \times 5$ extremal matrix with $13$ ones and
  non-uniqueness at $(k, n) = (2, 5)$.
* `Papers.arxiv_2011_15010.alpha_three_seven`,
  `rowColEquiv_trial2OddMatrix_three_of_onesCount_eq`: exact value $\alpha(3, 7) = 16$ and
  uniqueness up to row and column permutations.
* `Papers.arxiv_2011_15010.alpha_four_nine`, `nineAltMatrix`, `hasNoZeroMinor_nineAltMatrix`,
  `exists_non_rowColEquiv_four_nine_twenty`, `exists_non_rowColEquiv_four_nine`: exact value
  $\alpha(4, 9) = 20$ and non-uniqueness of extremal $9 \times 9$ matrices.
* `Papers.arxiv_2011_15010.alpha_five_eleven`: exact value $\alpha(5, 11) = 23$.
* `Papers.arxiv_2011_15010.sq_sub_alpha_two_isBigO`: asymptotic bound
  $n^2 - \alpha(2, n) = O(n^{3/2})$.

## Source correspondence

* `part2.tex` (lines 15, 17, 19, 29, 238): exact table values
  $\alpha(3, 7) = 16$, $\alpha(4, 9) = 20$, and $\alpha(5, 11) = 23$.
* `part2.tex` (lines 31--51): two non-equivalent $5 \times 5$
  matrices attaining $\alpha(2, 5) = 13$ (`trial1Matrix 2` and `fiveAltMatrix`).
* `part2.tex` (lines 198--210): $\alpha(3, 7) = 16$ and uniqueness
  of `trial2OddMatrix 3` up to row and column permutations.
* `part2.tex` (lines 211--236): $\alpha(4, 9) = 20$ and two
  non-equivalent $9 \times 9$ extremal matrices (`trial2EvenMatrix 4` and `nineAltMatrix`).
* `conclusion.tex` (line 43): two-dimensional complementary
  asymptotic $n^2 - \alpha(2, n) = O(n^{3/2})$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_15010

open scoped Finset Asymptotics

/-! ## Row-Sum Multiplicity Invariant -/

/-- Row-and-column equivalence preserves the number of rows having any prescribed row sum `c`. -/
theorem RowColEquiv.card_rowSum_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ}
    (h : RowColEquiv A B) (c : ℕ) :
    #(Finset.univ.filter (fun i : Fin n ↦ rowSum A i = c)) =
      #(Finset.univ.filter (fun i : Fin n ↦ rowSum B i = c)) := by
  rcases h with ⟨σ, τ, rfl⟩
  symm
  refine Finset.card_nbij' σ σ.symm ?_ ?_ (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      rowSum_submatrix_perm] at hi ⊢
    exact hi
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      rowSum_submatrix_perm, Equiv.apply_symm_apply] at hi ⊢
    exact hi

/-! ## Non-Uniqueness at $(k, n) = (2, 5)$ -/

section CaseTwoFive

/-- Alternative $5 \times 5$ $\{0, 1\}$-matrix attaining $\alpha(2, 5) = 13$, with row supports
$\{0, 1\}$, $\{2, 3\}$, $\{0, 3, 4\}$, $\{1, 2, 4\}$, and $\{0, 2, 4\}$. -/
@[expose] def fiveAltMatrix : Matrix (Fin 5) (Fin 5) ℕ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then if j.1 = 0 ∨ j.1 = 1 then 1 else 0
    else if i.1 = 1 then if j.1 = 2 ∨ j.1 = 3 then 1 else 0
    else if i.1 = 2 then if j.1 = 0 ∨ j.1 = 3 ∨ j.1 = 4 then 1 else 0
    else if i.1 = 3 then if j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 4 then 1 else 0
    else if j.1 = 0 ∨ j.1 = 2 ∨ j.1 = 4 then 1 else 0

/-- Definitional unfolding of `fiveAltMatrix`. -/
lemma fiveAltMatrix_def :
    fiveAltMatrix = Matrix.of fun i j : Fin 5 ↦
      if i.1 = 0 then if j.1 = 0 ∨ j.1 = 1 then 1 else 0
      else if i.1 = 1 then if j.1 = 2 ∨ j.1 = 3 then 1 else 0
      else if i.1 = 2 then if j.1 = 0 ∨ j.1 = 3 ∨ j.1 = 4 then 1 else 0
      else if i.1 = 3 then if j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 4 then 1 else 0
      else if j.1 = 0 ∨ j.1 = 2 ∨ j.1 = 4 then 1 else 0 := rfl

/-- Entrywise formula for `fiveAltMatrix`. -/
@[simp, grind =]
lemma fiveAltMatrix_apply (i j : Fin 5) :
    fiveAltMatrix i j =
      if i.1 = 0 then if j.1 = 0 ∨ j.1 = 1 then 1 else 0
      else if i.1 = 1 then if j.1 = 2 ∨ j.1 = 3 then 1 else 0
      else if i.1 = 2 then if j.1 = 0 ∨ j.1 = 3 ∨ j.1 = 4 then 1 else 0
      else if i.1 = 3 then if j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 4 then 1 else 0
      else if j.1 = 0 ∨ j.1 = 2 ∨ j.1 = 4 then 1 else 0 := rfl

/-- `fiveAltMatrix` is a $\{0, 1\}$-matrix. -/
theorem isZeroOneMatrix_fiveAltMatrix : IsZeroOneMatrix fiveAltMatrix := by
  intro i j; rw [fiveAltMatrix_apply]; split_ifs <;> simp

/-- `fiveAltMatrix` has exactly $13$ ones. -/
@[simp]
theorem onesCount_fiveAltMatrix : onesCount fiveAltMatrix = 13 := by decide

private lemma fiveAltMatrix_nonnull_cols_ge :
    ∀ R ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 5)),
      4 ≤ #(Finset.univ.filter (fun j : Fin 5 ↦ ∃ i ∈ R, fiveAltMatrix i j ≠ 0)) := by
  decide

/-- `fiveAltMatrix` has no $2 \times 2$ all-zero minor. -/
theorem hasNoZeroMinor_fiveAltMatrix : HasNoZeroMinor 2 fiveAltMatrix := by
  rw [hasNoZeroMinor_iff_card_nonnull_cols (by omega) (by omega)]
  intro R hR
  exact fiveAltMatrix_nonnull_cols_ge R
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ R, hR⟩)

private lemma card_rowSum_eq_one_fiveAltMatrix :
    #(Finset.univ.filter (fun i : Fin 5 ↦ rowSum fiveAltMatrix i = 1)) = 0 := by decide

/-- `trial1Matrix 2` and `fiveAltMatrix` are not row-and-column equivalent. -/
theorem not_rowColEquiv_trial1Matrix_two_fiveAltMatrix :
    ¬ RowColEquiv (trial1Matrix 2) fiveAltMatrix := by
  intro h
  have hc := h.card_rowSum_eq 1
  rw [card_rowSum_eq_one_trial1Matrix_two, card_rowSum_eq_one_fiveAltMatrix] at hc
  omega

/-- Non-uniqueness of $5 \times 5$ extremal $\{0, 1\}$-matrices with no $2 \times 2$ zero minor
attaining $\alpha(2, 5) = 13$. -/
theorem exists_non_rowColEquiv_two_five :
    ∃ A₁ A₂ : Matrix (Fin 5) (Fin 5) ℕ,
      IsZeroOneMatrix A₁ ∧ IsZeroOneMatrix A₂ ∧
      HasNoZeroMinor 2 A₁ ∧ HasNoZeroMinor 2 A₂ ∧
      onesCount A₁ = alpha 2 5 ∧ onesCount A₂ = alpha 2 5 ∧
      ¬ RowColEquiv A₁ A₂ :=
  ⟨trial1Matrix 2, fiveAltMatrix,
    isZeroOneMatrix_trial1Matrix 2, isZeroOneMatrix_fiveAltMatrix,
    hasNoZeroMinor_trial1Matrix (by omega), hasNoZeroMinor_fiveAltMatrix,
    by rw [onesCount_trial1Matrix (by omega), alpha_two_five],
    by rw [onesCount_fiveAltMatrix, alpha_two_five],
    not_rowColEquiv_trial1Matrix_two_fiveAltMatrix⟩

end CaseTwoFive

/-! ## Exact Value and Extremal Uniqueness at $(k, n) = (3, 7)$ -/

section CaseThreeSeven

/-- Exact extremal value $\alpha(3, 7) = 16$. -/
theorem alpha_three_seven : alpha 3 7 = 16 :=
  le_antisymm alpha_three_seven_le sixteen_le_alpha_three_seven

private lemma sum_triple_pos_of_zero_rows {B : Matrix (Fin 7) (Fin 7) ℕ}
    (hB : HasNoZeroMinor 3 B) {r₀ r₁ r : Fin 7}
    (hr₀₁ : r₀ ≠ r₁) (hr₀ : r₀ ≠ r) (hr₁ : r₁ ≠ r)
    {c₁ c₂ c₃ : Fin 7} (hc₁₂ : c₁ ≠ c₂) (hc₁₃ : c₁ ≠ c₃) (hc₂₃ : c₂ ≠ c₃)
    (hz₀ : B r₀ c₁ = 0 ∧ B r₀ c₂ = 0 ∧ B r₀ c₃ = 0)
    (hz₁ : B r₁ c₁ = 0 ∧ B r₁ c₂ = 0 ∧ B r₁ c₃ = 0) :
    1 ≤ B r c₁ + B r c₂ + B r c₃ := by
  have hR : #({r₀, r₁, r} : Finset (Fin 7)) = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hr₀₁, hr₀]), Finset.card_pair hr₁]
  have hC : #({c₁, c₂, c₃} : Finset (Fin 7)) = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hc₁₂, hc₁₃]), Finset.card_pair hc₂₃]
  obtain ⟨i, hi, j, hj, hij⟩ := hB {r₀, r₁, r} {c₁, c₂, c₃} hR hC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl
  · rcases hj with rfl | rfl | rfl <;> simp [hz₀] at hij
  · rcases hj with rfl | rfl | rfl <;> simp [hz₁] at hij
  · rcases hj with rfl | rfl | rfl <;> omega

private lemma sum_quad_ge_two_of_zero_rows {B : Matrix (Fin 7) (Fin 7) ℕ}
    (hB : HasNoZeroMinor 3 B) {r₀ r₁ r : Fin 7}
    (hr₀₁ : r₀ ≠ r₁) (hr₀ : r₀ ≠ r) (hr₁ : r₁ ≠ r)
    {c₁ c₂ c₃ c₄ : Fin 7} (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h14 : c₁ ≠ c₄)
    (h23 : c₂ ≠ c₃) (h24 : c₂ ≠ c₄) (h34 : c₃ ≠ c₄)
    (hz₀ : B r₀ c₁ = 0 ∧ B r₀ c₂ = 0 ∧ B r₀ c₃ = 0 ∧ B r₀ c₄ = 0)
    (hz₁ : B r₁ c₁ = 0 ∧ B r₁ c₂ = 0 ∧ B r₁ c₃ = 0 ∧ B r₁ c₄ = 0) :
    2 ≤ B r c₁ + B r c₂ + B r c₃ + B r c₄ := by
  have h1 := sum_triple_pos_of_zero_rows hB hr₀₁ hr₀ hr₁ h12 h13 h23
    ⟨hz₀.1, hz₀.2.1, hz₀.2.2.1⟩ ⟨hz₁.1, hz₁.2.1, hz₁.2.2.1⟩
  have h2 := sum_triple_pos_of_zero_rows hB hr₀₁ hr₀ hr₁ h12 h14 h24
    ⟨hz₀.1, hz₀.2.1, hz₀.2.2.2⟩ ⟨hz₁.1, hz₁.2.1, hz₁.2.2.2⟩
  have h3 := sum_triple_pos_of_zero_rows hB hr₀₁ hr₀ hr₁ h13 h14 h34
    ⟨hz₀.1, hz₀.2.2.1, hz₀.2.2.2⟩ ⟨hz₁.1, hz₁.2.2.1, hz₁.2.2.2⟩
  have h4 := sum_triple_pos_of_zero_rows hB hr₀₁ hr₀ hr₁ h23 h24 h34
    ⟨hz₀.2.1, hz₀.2.2.1, hz₀.2.2.2⟩ ⟨hz₁.2.1, hz₁.2.2.1, hz₁.2.2.2⟩
  omega

private def codeRowVal (w : Bool × Bool × Bool) (j : Fin 7) : ℕ :=
  if j.1 = 1 then (if w.1 then 0 else 1)
  else if j.1 = 2 then (if w.1 then 1 else 0)
  else if j.1 = 3 then (if w.2.1 then 0 else 1)
  else if j.1 = 4 then (if w.2.1 then 1 else 0)
  else if j.1 = 5 then (if w.2.2 then 0 else 1)
  else if j.1 = 6 then (if w.2.2 then 1 else 0)
  else 0

private def bVec (B : Matrix (Fin 7) (Fin 7) ℕ) (r : Fin 7) : Bool × Bool × Bool :=
  (B r 2 == 1, B r 4 == 1, B r 6 == 1)

private lemma fin7_cases (j : Fin 7) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
  revert j; decide

private lemma eq_codeRowVal_of_pair_sums {B : Matrix (Fin 7) (Fin 7) ℕ} {r : Fin 7}
    (h0 : B r 0 = 0) (h12 : B r 1 + B r 2 = 1) (h34 : B r 3 + B r 4 = 1)
    (h56 : B r 5 + B r 6 = 1) (j : Fin 7) :
    B r j = codeRowVal (bVec B r) j := by
  rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [codeRowVal, bVec, beq_iff_eq] <;> split_ifs <;> omega

private def distGeTwo (w₁ w₂ : Bool × Bool × Bool) : Bool :=
  (!(w₁.2.1 == w₂.2.1 && w₁.2.2 == w₂.2.2)) &&
  (!(w₁.1 == w₂.1 && w₁.2.2 == w₂.2.2)) &&
  (!(w₁.1 == w₂.1 && w₁.2.1 == w₂.2.1))

private def xor3 (a b : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (Bool.xor a.1 b.1, Bool.xor a.2.1 b.2.1, Bool.xor a.2.2 b.2.2)

private lemma beq_xor_left (a b c : Bool) : (Bool.xor a b == Bool.xor a c) = (b == c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma bool_xor_u1 (a b c : Bool) :
    Bool.xor a (Bool.xor a (Bool.xor b c)) = Bool.xor (Bool.xor a b) (Bool.xor a c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma bool_xor_u2 (a b c : Bool) :
    Bool.xor b (Bool.xor a (Bool.xor b c)) = Bool.xor a c := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma bool_xor_u3 (a b c : Bool) :
    Bool.xor c (Bool.xor a (Bool.xor b c)) = Bool.xor a b := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma distGeTwo_xor3_left (a b c : Bool × Bool × Bool) :
    distGeTwo (xor3 a b) (xor3 a c) = distGeTwo b c := by
  simp [distGeTwo, xor3, beq_xor_left]

private lemma distGeTwo_origin_xor3 (a b : Bool × Bool × Bool) :
    distGeTwo (false, false, false) (xor3 a b) = distGeTwo a b := by
  have h := distGeTwo_xor3_left a a b
  have ha : xor3 a a = (false, false, false) := by
    rcases a with ⟨a1, a2, a3⟩; simp [xor3]
  rwa [ha] at h

private def colPermOfBits (u : Bool × Bool × Bool) : Equiv.Perm (Fin 7) :=
  (if u.1 then Equiv.swap 1 2 else Equiv.refl _) *
  (if u.2.1 then Equiv.swap 3 4 else Equiv.refl _) *
  (if u.2.2 then Equiv.swap 5 6 else Equiv.refl _)

private lemma colPermOfBits_val : ∀ (u : Bool × Bool × Bool) (j : Fin 7),
    (colPermOfBits u j).1 =
      if j.1 = 1 then (if u.1 then 2 else 1)
      else if j.1 = 2 then (if u.1 then 1 else 2)
      else if j.1 = 3 then (if u.2.1 then 4 else 3)
      else if j.1 = 4 then (if u.2.1 then 3 else 4)
      else if j.1 = 5 then (if u.2.2 then 6 else 5)
      else if j.1 = 6 then (if u.2.2 then 5 else 6)
      else 0 := by
  decide

private lemma colPermOfBits_top_iff : ∀ (u : Bool × Bool × Bool) (j : Fin 7),
    ((colPermOfBits u j).1 = 0 ↔ j.1 = 0) ∧
    (((colPermOfBits u j).1 = 1 ∨ (colPermOfBits u j).1 = 2) ↔ (j.1 = 1 ∨ j.1 = 2)) ∧
    (((colPermOfBits u j).1 = 3 ∨ (colPermOfBits u j).1 = 4) ↔ (j.1 = 3 ∨ j.1 = 4)) ∧
    (((colPermOfBits u j).1 = 5 ∨ (colPermOfBits u j).1 = 6) ↔ (j.1 = 5 ∨ j.1 = 6)) := by
  decide

private lemma codeRowVal_colPermOfBits (w u : Bool × Bool × Bool) (j : Fin 7) :
    codeRowVal w (colPermOfBits u j) = codeRowVal (xor3 w u) j := by
  rcases w with ⟨w1, w2, w3⟩
  rcases u with ⟨u1, u2, u3⟩
  rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [codeRowVal, colPermOfBits_val, xor3]
  · rfl
  · cases w1 <;> cases u1 <;> rfl
  · cases w1 <;> cases u1 <;> rfl
  · cases w2 <;> cases u2 <;> rfl
  · cases w2 <;> cases u2 <;> rfl
  · cases w3 <;> cases u3 <;> rfl
  · cases w3 <;> cases u3 <;> rfl

private def botRowPerm (k : Fin 6) : Equiv.Perm (Fin 7) :=
  if k.1 = 0 then Equiv.refl _
  else if k.1 = 1 then Equiv.swap 4 5
  else if k.1 = 2 then Equiv.swap 4 6
  else if k.1 = 3 then Equiv.swap 5 6
  else if k.1 = 4 then (Equiv.swap 4 5).trans (Equiv.swap 5 6)
  else (Equiv.swap 4 6).trans (Equiv.swap 5 6)

private lemma botRowPerm_top : ∀ k : Fin 6,
    botRowPerm k 0 = 0 ∧ botRowPerm k 1 = 1 ∧ botRowPerm k 2 = 2 ∧ botRowPerm k 3 = 3 ∧
    4 ≤ (botRowPerm k 4).1 ∧ 4 ≤ (botRowPerm k 5).1 ∧ 4 ≤ (botRowPerm k 6).1 := by
  decide

private lemma exists_botRowPerm_of_distGeTwo :
    ∀ p : (Bool × Bool × Bool) × (Bool × Bool × Bool),
      distGeTwo (false, false, false) p.1 = true →
      distGeTwo (false, false, false) p.2 = true →
      distGeTwo p.1 p.2 = true →
      let f : Fin 7 → Bool × Bool × Bool :=
        fun r ↦ if r = 4 then xor3 p.1 p.2 else if r = 5 then p.2 else p.1
      ∃ k : Fin 6,
        f (botRowPerm k 4) = (false, true, true) ∧
        f (botRowPerm k 5) = (true, false, true) ∧
        f (botRowPerm k 6) = (true, true, false) := by
  decide

private lemma codeRowVal_zero_triple_23 : ∀ w : Bool × Bool × Bool,
    codeRowVal w 0 = 0 ∧
    codeRowVal w (if w.2.1 then 3 else 4) = 0 ∧
    codeRowVal w (if w.2.2 then 5 else 6) = 0 := by
  decide

private lemma codeRowVal_zero_triple_13 : ∀ w : Bool × Bool × Bool,
    codeRowVal w 0 = 0 ∧
    codeRowVal w (if w.1 then 1 else 2) = 0 ∧
    codeRowVal w (if w.2.2 then 5 else 6) = 0 := by
  decide

private lemma codeRowVal_zero_triple_12 : ∀ w : Bool × Bool × Bool,
    codeRowVal w 0 = 0 ∧
    codeRowVal w (if w.1 then 1 else 2) = 0 ∧
    codeRowVal w (if w.2.1 then 3 else 4) = 0 := by
  decide

private lemma trial2OddMatrix_three_bot_eq (j : Fin 7) :
    codeRowVal (false, true, true) j = trial2OddMatrix 3 4 j ∧
    codeRowVal (true, false, true) j = trial2OddMatrix 3 5 j ∧
    codeRowVal (true, true, false) j = trial2OddMatrix 3 6 j := by
  rw [trial2OddMatrix_three_apply 4 j, trial2OddMatrix_three_apply 5 j,
    trial2OddMatrix_three_apply 6 j]
  revert j; decide

/-- Extremal uniqueness at $(k, n) = (3, 7)$: every $7 \times 7$ $\{0, 1\}$-matrix with no
$3 \times 3$ all-zero minor and $16$ ones is row-and-column equivalent to `trial2OddMatrix 3`. -/
theorem rowColEquiv_trial2OddMatrix_three_of_onesCount_eq
    {A : Matrix (Fin 7) (Fin 7) ℕ} (h01 : IsZeroOneMatrix A)
    (hA : HasNoZeroMinor 3 A) (hcnt : onesCount A = 16) :
    RowColEquiv A (trial2OddMatrix 3) := by
  obtain ⟨B, hAB, hB0, hB1, hB2, hB3, hBsum⟩ :=
    eq_canonical_blocks_of_onesCount_eq_sixteen h01 hA hcnt
  have hB : HasNoZeroMinor 3 B := hAB.hasNoZeroMinor hA
  have hrow_code : ∀ r : Fin 7, 4 ≤ r.1 → ∀ j : Fin 7, B r j = codeRowVal (bVec B r) j := by
    intro r hr4
    have hr0 : (0 : Fin 7) ≠ r := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hr1 : (1 : Fin 7) ≠ r := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hr2 : (2 : Fin 7) ≠ r := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hr3 : (3 : Fin 7) ≠ r := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hq1 := sum_quad_ge_two_of_zero_rows hB (by decide) hr0 hr1
      (c₁ := 3) (c₂ := 4) (c₃ := 5) (c₄ := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [hB0]) (by simp [hB1])
    have hq2 := sum_quad_ge_two_of_zero_rows hB (by decide) hr0 hr2
      (c₁ := 1) (c₂ := 2) (c₃ := 5) (c₄ := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [hB0]) (by simp [hB2])
    have hq3 := sum_quad_ge_two_of_zero_rows hB (by decide) hr0 hr3
      (c₁ := 1) (c₂ := 2) (c₃ := 3) (c₄ := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [hB0]) (by simp [hB3])
    have hsum := hBsum r hr4
    rw [rowSum_def, Fin.sum_univ_seven] at hsum
    exact eq_codeRowVal_of_pair_sums (by omega) (by omega) (by omega) (by omega)
  have hdist : ∀ {r s : Fin 7}, 4 ≤ r.1 → 4 ≤ s.1 → r ≠ s →
      distGeTwo (bVec B r) (bVec B s) = true := by
    intro r s hr4 hs4 hrs
    have hr := hrow_code r hr4
    have hs := hrow_code s hs4
    let w₁ := bVec B r
    let w₂ := bVec B s
    change distGeTwo w₁ w₂ = true
    have hn23 : ¬ (w₁.2.1 = w₂.2.1 ∧ w₁.2.2 = w₂.2.2) := by
      rintro ⟨he2, he3⟩
      let c₂ : Fin 7 := if w₁.2.1 then 3 else 4
      let c₃ : Fin 7 := if w₁.2.2 then 5 else 6
      have hr1 : (1 : Fin 7) ≠ r := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      have hs1 : (1 : Fin 7) ≠ s := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      have hc02 : (0 : Fin 7) ≠ c₂ := by dsimp [c₂]; split_ifs <;> decide
      have hc03 : (0 : Fin 7) ≠ c₃ := by dsimp [c₃]; split_ifs <;> decide
      have hc23 : c₂ ≠ c₃ := by dsimp [c₂, c₃]; split_ifs <;> decide
      have hz1 : B 1 0 = 0 ∧ B 1 c₂ = 0 ∧ B 1 c₃ = 0 := by
        dsimp [c₂, c₃]; split_ifs <;> simp [hB1]
      have hzr : B r 0 = 0 ∧ B r c₂ = 0 ∧ B r c₃ = 0 := by
        rw [hr 0, hr c₂, hr c₃]; exact codeRowVal_zero_triple_23 w₁
      have hzs : B s 0 = 0 ∧ B s c₂ = 0 ∧ B s c₃ = 0 := by
        rw [hs 0, hs c₂, hs c₃]; dsimp [c₂, c₃]; rw [he2, he3]
        exact codeRowVal_zero_triple_23 w₂
      have hpos := sum_triple_pos_of_zero_rows hB hr1 hs1 hrs hc02 hc03 hc23 hz1 hzr
      omega
    have hn13 : ¬ (w₁.1 = w₂.1 ∧ w₁.2.2 = w₂.2.2) := by
      rintro ⟨he1, he3⟩
      let c₁ : Fin 7 := if w₁.1 then 1 else 2
      let c₃ : Fin 7 := if w₁.2.2 then 5 else 6
      have hr2 : (2 : Fin 7) ≠ r := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      have hs2 : (2 : Fin 7) ≠ s := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      have hc01 : (0 : Fin 7) ≠ c₁ := by dsimp [c₁]; split_ifs <;> decide
      have hc03 : (0 : Fin 7) ≠ c₃ := by dsimp [c₃]; split_ifs <;> decide
      have hc13 : c₁ ≠ c₃ := by dsimp [c₁, c₃]; split_ifs <;> decide
      have hz2 : B 2 0 = 0 ∧ B 2 c₁ = 0 ∧ B 2 c₃ = 0 := by
        dsimp [c₁, c₃]; split_ifs <;> simp [hB2]
      have hzr : B r 0 = 0 ∧ B r c₁ = 0 ∧ B r c₃ = 0 := by
        rw [hr 0, hr c₁, hr c₃]; exact codeRowVal_zero_triple_13 w₁
      have hzs : B s 0 = 0 ∧ B s c₁ = 0 ∧ B s c₃ = 0 := by
        rw [hs 0, hs c₁, hs c₃]; dsimp [c₁, c₃]; rw [he1, he3]
        exact codeRowVal_zero_triple_13 w₂
      have hpos := sum_triple_pos_of_zero_rows hB hr2 hs2 hrs hc01 hc03 hc13 hz2 hzr
      omega
    have hn12 : ¬ (w₁.1 = w₂.1 ∧ w₁.2.1 = w₂.2.1) := by
      rintro ⟨he1, he2⟩
      let c₁ : Fin 7 := if w₁.1 then 1 else 2
      let c₂ : Fin 7 := if w₁.2.1 then 3 else 4
      have hr3 : (3 : Fin 7) ≠ r := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      have hs3 : (3 : Fin 7) ≠ s := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      have hc01 : (0 : Fin 7) ≠ c₁ := by dsimp [c₁]; split_ifs <;> decide
      have hc02 : (0 : Fin 7) ≠ c₂ := by dsimp [c₂]; split_ifs <;> decide
      have hc12 : c₁ ≠ c₂ := by dsimp [c₁, c₂]; split_ifs <;> decide
      have hz3 : B 3 0 = 0 ∧ B 3 c₁ = 0 ∧ B 3 c₂ = 0 := by
        dsimp [c₁, c₂]; split_ifs <;> simp [hB3]
      have hzr : B r 0 = 0 ∧ B r c₁ = 0 ∧ B r c₂ = 0 := by
        rw [hr 0, hr c₁, hr c₂]; exact codeRowVal_zero_triple_12 w₁
      have hzs : B s 0 = 0 ∧ B s c₁ = 0 ∧ B s c₂ = 0 := by
        rw [hs 0, hs c₁, hs c₂]; dsimp [c₁, c₂]; rw [he1, he2]
        exact codeRowVal_zero_triple_12 w₂
      have hpos := sum_triple_pos_of_zero_rows hB hr3 hs3 hrs hc01 hc02 hc12 hz3 hzr
      omega
    simp only [distGeTwo, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne]
    exact ⟨⟨not_and_or.mp hn23, not_and_or.mp hn13⟩, not_and_or.mp hn12⟩
  let w₄ := bVec B 4
  let w₅ := bVec B 5
  let w₆ := bVec B 6
  let x₅ := xor3 w₄ w₅
  let x₆ := xor3 w₄ w₆
  let u := xor3 w₄ (xor3 w₅ w₆)
  have hd45 : distGeTwo (false, false, false) x₅ = true := by
    rw [distGeTwo_origin_xor3]; exact hdist (by decide) (by decide) (by decide)
  have hd46 : distGeTwo (false, false, false) x₆ = true := by
    rw [distGeTwo_origin_xor3]; exact hdist (by decide) (by decide) (by decide)
  have hd56 : distGeTwo x₅ x₆ = true := by
    rw [distGeTwo_xor3_left]; exact hdist (by decide) (by decide) (by decide)
  obtain ⟨k, hk4, hk5, hk6⟩ := exists_botRowPerm_of_distGeTwo (x₅, x₆) hd45 hd46 hd56
  let f : Fin 7 → Bool × Bool × Bool :=
    fun r ↦ if r = 4 then xor3 x₅ x₆ else if r = 5 then x₆ else x₅
  have hf_eq : ∀ r : Fin 7, 4 ≤ r.1 → xor3 (bVec B r) u = f r := by
    intro r hr4
    rcases fin7_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      try (dsimp at hr4; omega)
    · change xor3 w₄ u = xor3 x₅ x₆
      dsimp [u, x₅, x₆, xor3]
      rw [bool_xor_u1, bool_xor_u1, bool_xor_u1]
    · change xor3 w₅ u = x₆
      dsimp [u, x₆, xor3]
      rw [bool_xor_u2, bool_xor_u2, bool_xor_u2]
    · change xor3 w₆ u = x₅
      dsimp [u, x₅, xor3]
      rw [bool_xor_u3, bool_xor_u3, bool_xor_u3]
  have htop_k := botRowPerm_top k
  have hsub_eq : B.submatrix (botRowPerm k) (colPermOfBits u) = trial2OddMatrix 3 := by
    ext i j
    change B (botRowPerm k i) (colPermOfBits u j) = trial2OddMatrix 3 i j
    have htc := colPermOfBits_top_iff u j
    rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [htop_k.1, hB0, trial2OddMatrix_three_apply]
      rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [htc.1]
    · rw [htop_k.2.1, hB1, trial2OddMatrix_three_apply]
      rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [htc.2.1]
    · rw [htop_k.2.2.1, hB2, trial2OddMatrix_three_apply]
      rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [htc.2.2.1]
    · rw [htop_k.2.2.2.1, hB3, trial2OddMatrix_three_apply]
      rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [htc.2.2.2]
    · exact (hrow_code _ htop_k.2.2.2.2.1 _).trans <|
        (codeRowVal_colPermOfBits _ u j).trans <|
        (congrArg (fun w ↦ codeRowVal w j) ((hf_eq _ htop_k.2.2.2.2.1).trans hk4)).trans
          (trial2OddMatrix_three_bot_eq j).1
    · exact (hrow_code _ htop_k.2.2.2.2.2.1 _).trans <|
        (codeRowVal_colPermOfBits _ u j).trans <|
        (congrArg (fun w ↦ codeRowVal w j) ((hf_eq _ htop_k.2.2.2.2.2.1).trans hk5)).trans
          (trial2OddMatrix_three_bot_eq j).2.1
    · exact (hrow_code _ htop_k.2.2.2.2.2.2 _).trans <|
        (codeRowVal_colPermOfBits _ u j).trans <|
        (congrArg (fun w ↦ codeRowVal w j) ((hf_eq _ htop_k.2.2.2.2.2.2).trans hk6)).trans
          (trial2OddMatrix_three_bot_eq j).2.2
  exact hAB.trans ⟨botRowPerm k, colPermOfBits u, hsub_eq.symm⟩

end CaseThreeSeven

/-! ## Exact Value and Non-Uniqueness at $(k, n) = (4, 9)$ -/

section CaseFourNine

/-- Exact extremal value $\alpha(4, 9) = 20$. -/
theorem alpha_four_nine : alpha 4 9 = 20 :=
  le_antisymm alpha_four_nine_le twenty_le_alpha_four_nine

/-- Alternative $9 \times 9$ $\{0, 1\}$-matrix with $20$ ones and no $4 \times 4$ zero minor, with
row supports $\{0\}$, $\{1, 2\}$, $\{2, 3\}$, $\{4, 5\}$, $\{5, 6\}$, $\{7, 8\}$, $\{2, 4, 7\}$,
$\{3, 6, 7\}$, and $\{1, 5, 8\}$. -/
@[expose] def nineAltMatrix : Matrix (Fin 9) (Fin 9) ℕ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then if j.1 = 0 then 1 else 0
    else if i.1 = 1 then if j.1 = 1 ∨ j.1 = 2 then 1 else 0
    else if i.1 = 2 then if j.1 = 2 ∨ j.1 = 3 then 1 else 0
    else if i.1 = 3 then if j.1 = 4 ∨ j.1 = 5 then 1 else 0
    else if i.1 = 4 then if j.1 = 5 ∨ j.1 = 6 then 1 else 0
    else if i.1 = 5 then if j.1 = 7 ∨ j.1 = 8 then 1 else 0
    else if i.1 = 6 then if j.1 = 2 ∨ j.1 = 4 ∨ j.1 = 7 then 1 else 0
    else if i.1 = 7 then if j.1 = 3 ∨ j.1 = 6 ∨ j.1 = 7 then 1 else 0
    else if j.1 = 1 ∨ j.1 = 5 ∨ j.1 = 8 then 1 else 0

/-- Definitional unfolding of `nineAltMatrix`. -/
lemma nineAltMatrix_def :
    nineAltMatrix = Matrix.of fun i j : Fin 9 ↦
      if i.1 = 0 then if j.1 = 0 then 1 else 0
      else if i.1 = 1 then if j.1 = 1 ∨ j.1 = 2 then 1 else 0
      else if i.1 = 2 then if j.1 = 2 ∨ j.1 = 3 then 1 else 0
      else if i.1 = 3 then if j.1 = 4 ∨ j.1 = 5 then 1 else 0
      else if i.1 = 4 then if j.1 = 5 ∨ j.1 = 6 then 1 else 0
      else if i.1 = 5 then if j.1 = 7 ∨ j.1 = 8 then 1 else 0
      else if i.1 = 6 then if j.1 = 2 ∨ j.1 = 4 ∨ j.1 = 7 then 1 else 0
      else if i.1 = 7 then if j.1 = 3 ∨ j.1 = 6 ∨ j.1 = 7 then 1 else 0
      else if j.1 = 1 ∨ j.1 = 5 ∨ j.1 = 8 then 1 else 0 := rfl

/-- Entrywise formula for `nineAltMatrix`. -/
@[simp, grind =]
lemma nineAltMatrix_apply (i j : Fin 9) :
    nineAltMatrix i j =
      if i.1 = 0 then if j.1 = 0 then 1 else 0
      else if i.1 = 1 then if j.1 = 1 ∨ j.1 = 2 then 1 else 0
      else if i.1 = 2 then if j.1 = 2 ∨ j.1 = 3 then 1 else 0
      else if i.1 = 3 then if j.1 = 4 ∨ j.1 = 5 then 1 else 0
      else if i.1 = 4 then if j.1 = 5 ∨ j.1 = 6 then 1 else 0
      else if i.1 = 5 then if j.1 = 7 ∨ j.1 = 8 then 1 else 0
      else if i.1 = 6 then if j.1 = 2 ∨ j.1 = 4 ∨ j.1 = 7 then 1 else 0
      else if i.1 = 7 then if j.1 = 3 ∨ j.1 = 6 ∨ j.1 = 7 then 1 else 0
      else if j.1 = 1 ∨ j.1 = 5 ∨ j.1 = 8 then 1 else 0 := rfl

/-- `nineAltMatrix` is a $\{0, 1\}$-matrix. -/
theorem isZeroOneMatrix_nineAltMatrix : IsZeroOneMatrix nineAltMatrix := by
  intro i j; rw [nineAltMatrix_apply]; split_ifs <;> simp

/-- `nineAltMatrix` has exactly $20$ ones. -/
@[simp]
theorem onesCount_nineAltMatrix : onesCount nineAltMatrix = 20 := by decide

private def nineAltBool (i j : Fin 9) : Bool :=
  if i.1 = 0 then j.1 == 0
  else if i.1 = 1 then j.1 == 1 || j.1 == 2
  else if i.1 = 2 then j.1 == 2 || j.1 == 3
  else if i.1 = 3 then j.1 == 4 || j.1 == 5
  else if i.1 = 4 then j.1 == 5 || j.1 == 6
  else if i.1 = 5 then j.1 == 7 || j.1 == 8
  else if i.1 = 6 then j.1 == 2 || j.1 == 4 || j.1 == 7
  else if i.1 = 7 then j.1 == 3 || j.1 == 6 || j.1 == 7
  else j.1 == 1 || j.1 == 5 || j.1 == 8

private lemma nineAltBool_eq : ∀ p : Fin 9 × Fin 9,
    nineAltBool p.1 p.2 = true ↔ nineAltMatrix p.1 p.2 ≠ 0 := by decide

private def rowList4 : List (Fin 9 × Fin 9 × Fin 9 × Fin 9) :=
  let r := List.finRange 9
  r.flatMap fun a ↦
    (r.filter (a < ·)).flatMap fun b ↦
      (r.filter (b < ·)).flatMap fun c ↦
        (r.filter (c < ·)).map fun d ↦ (a, b, c, d)

private lemma mem_rowList4 {a b c d : Fin 9} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (a, b, c, d) ∈ rowList4 := by
  simp [rowList4, hab, hbc, hcd]

private def checkRow4 (q : Fin 9 × Fin 9 × Fin 9 × Fin 9) : Bool :=
  6 ≤ ((List.finRange 9).countP fun j ↦
    nineAltBool q.1 j || nineAltBool q.2.1 j || nineAltBool q.2.2.1 j || nineAltBool q.2.2.2 j)

private lemma rowList4_all_ok : rowList4.all checkRow4 = true := by decide

/-- `nineAltMatrix` has no $4 \times 4$ all-zero minor. -/
theorem hasNoZeroMinor_nineAltMatrix : HasNoZeroMinor 4 nineAltMatrix := by
  rw [hasNoZeroMinor_iff_card_nonnull_cols (by omega) (by omega)]
  intro R hR
  let f : Fin 4 ↪o Fin 9 := Finset.orderEmbOfFin R hR
  have hmem : (f 0, f 1, f 2, f 3) ∈ rowList4 :=
    mem_rowList4 (f.strictMono (by decide)) (f.strictMono (by decide))
      (f.strictMono (by decide))
  have hchk := List.all_eq_true.mp rowList4_all_ok _ hmem
  simp only [checkRow4, decide_eq_true_eq, List.countP_eq_length_filter] at hchk
  let L := (List.finRange 9).filter fun j ↦
    nineAltBool (f 0) j || nineAltBool (f 1) j || nineAltBool (f 2) j || nineAltBool (f 3) j
  have hnodup : L.Nodup := (List.nodup_finRange 9).filter _
  have hsub : L.toFinset ⊆
      Finset.univ.filter (fun j : Fin 9 ↦ ∃ i ∈ R, nineAltMatrix i j ≠ 0) := by
    intro j hj
    rw [List.mem_toFinset, List.mem_filter] at hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    simp only [Bool.or_eq_true] at hj
    rcases hj.2 with ((h0 | h1) | h2) | h3
    · exact ⟨f 0, Finset.orderEmbOfFin_mem R hR 0, (nineAltBool_eq (f 0, j)).mp h0⟩
    · exact ⟨f 1, Finset.orderEmbOfFin_mem R hR 1, (nineAltBool_eq (f 1, j)).mp h1⟩
    · exact ⟨f 2, Finset.orderEmbOfFin_mem R hR 2, (nineAltBool_eq (f 2, j)).mp h2⟩
    · exact ⟨f 3, Finset.orderEmbOfFin_mem R hR 3, (nineAltBool_eq (f 3, j)).mp h3⟩
  exact hchk.trans ((List.toFinset_card_of_nodup hnodup).symm.trans_le (Finset.card_le_card hsub))

private lemma card_rowSum_eq_one_nineAltMatrix :
    #(Finset.univ.filter (fun i : Fin 9 ↦ rowSum nineAltMatrix i = 1)) = 1 := by decide

/-- `trial2EvenMatrix 4` and `nineAltMatrix` are not row-and-column equivalent. -/
theorem not_rowColEquiv_trial2EvenMatrix_four_nineAltMatrix :
    ¬ RowColEquiv (trial2EvenMatrix 4) nineAltMatrix := by
  intro h
  have hc := h.card_rowSum_eq 1
  rw [card_rowSum_eq_one_trial2EvenMatrix_four, card_rowSum_eq_one_nineAltMatrix] at hc
  omega

/-- Non-uniqueness of $9 \times 9$ $\{0, 1\}$-matrices with $20$ ones and no $4 \times 4$ zero
minor. -/
theorem exists_non_rowColEquiv_four_nine_twenty :
    ∃ A₁ A₂ : Matrix (Fin 9) (Fin 9) ℕ,
      IsZeroOneMatrix A₁ ∧ IsZeroOneMatrix A₂ ∧
      HasNoZeroMinor 4 A₁ ∧ HasNoZeroMinor 4 A₂ ∧
      onesCount A₁ = 20 ∧ onesCount A₂ = 20 ∧
      ¬ RowColEquiv A₁ A₂ :=
  ⟨trial2EvenMatrix 4, nineAltMatrix,
    isZeroOneMatrix_trial2EvenMatrix 4, isZeroOneMatrix_nineAltMatrix,
    hasNoZeroMinor_trial2EvenMatrix (by omega) ⟨2, rfl⟩, hasNoZeroMinor_nineAltMatrix,
    by simpa using onesCount_trial2EvenMatrix (k := 4) (by omega) ⟨2, rfl⟩,
    onesCount_nineAltMatrix,
    not_rowColEquiv_trial2EvenMatrix_four_nineAltMatrix⟩

/-- Non-uniqueness of $9 \times 9$ extremal $\{0, 1\}$-matrices with no $4 \times 4$ zero minor
attaining $\alpha(4, 9) = 20$. -/
theorem exists_non_rowColEquiv_four_nine :
    ∃ A₁ A₂ : Matrix (Fin 9) (Fin 9) ℕ,
      IsZeroOneMatrix A₁ ∧ IsZeroOneMatrix A₂ ∧
      HasNoZeroMinor 4 A₁ ∧ HasNoZeroMinor 4 A₂ ∧
      onesCount A₁ = alpha 4 9 ∧ onesCount A₂ = alpha 4 9 ∧
      ¬ RowColEquiv A₁ A₂ := by
  rw [alpha_four_nine]
  exact exists_non_rowColEquiv_four_nine_twenty

end CaseFourNine

/-! ## Exact Value at $(k, n) = (5, 11)$ -/

/-- Exact extremal value $\alpha(5, 11) = 23$. -/
theorem alpha_five_eleven : alpha 5 11 = 23 := by
  refine le_antisymm ?_ twenty_three_le_alpha_five_eleven
  simpa using alpha_odd_mid_le_seven_mul_odd (k := 5) (by omega) ⟨2, rfl⟩

/-! ## Two-Dimensional Complementary Asymptotic -/

/-- Two-dimensional complementary asymptotic bound: $n^2 - \alpha(2, n) = O(n^{3/2})$ as
$n \to \infty$. -/
theorem sq_sub_alpha_two_isBigO :
    (fun n : ℕ ↦ ((n ^ 2 - alpha 2 n : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 2)) :=
  gridOrder2D_isBigO.congr'
    (Filter.eventually_atTop.mpr
      ⟨2, fun _ hn ↦ congrArg Nat.cast (gridOrder2D_eq_sq_sub_alpha_two hn)⟩)
    Filter.EventuallyEq.rfl

end Papers.arxiv_2011_15010
