module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rui Xiong, "Schur Polynomials through Lindström Gessel Viennot Lemma", arXiv:2003.09215 (v1),
https://arxiv.org/abs/2003.09215v1. Original paper copyright (c) 2020 Rui Xiong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2003_09215.LatticeGraph
public import PaperLib.LinearAlgebra.Determinant.VandermondeDividedDiff

/-!
# Newton Interpolation Formula via the Lattice Graph (`arXiv:2003.09215`)

Formalization of Section 5 (Remarks, *Newton interpolation formula*, lines 306–335) of Rui Xiong,
*Schur Polynomials through Lindström Gessel Viennot Lemma* (`arXiv:2003.09215v1`,
`SchurPolynomialsThroughLGVLemma.tex`).

## Main declarations

* `newtonPolyFactors`: prefix Newton basis product `∏ r ∈ Finset.Icc (1 : ℤ) k, (x 0 - x r)`.
* `latticePathWeightSum_mainWeight_row_zero`: row-0 path-weight evaluation `e((1, 0), (k + 1, 0))`.
* `latticePathWeightSum_newton_cut`: for `1 ≤ n` and `x_k = 0` (`k ≥ n + 1`), cutting paths
  from `(1, 0)` to `(n + 1, n)` along `y = 0 → 1` yields
  `x_0^n = ∑_{k=0}^n e((k + 1, 1), (n + 1, n)) * ∏_{r=1}^k (x_0 - x_r)`.
* `latticePathWeightSum_newton_inverse_step`: divided-difference recurrence along the inverse
  diagram (`lines 326–335`).
* `latticePathWeightSum_mainWeight_zero_fst`: vanishing `e((0, j), v) = 0` for `0 < v.1`
  (covering `i = 0` in the `0 ≤ i, j ≤ n` grid).
* `latticePathWeightSum_mainWeight_eq_completeHomog`: inductive identification of
  `e((n + 1 - a, j), (n + 1, n))` (`a ≤ n`, `0 ≤ j ≤ n`) with
  `Finset.completeHomog (Finset.Icc j (n - a + j)) x a`.
* `latticePathWeightSum_mainWeight_eq_dividedDiffEval`,
  `latticePathWeightSum_mainWeight_eq_dividedDiffEval_of_zero_le`,
  `latticePathWeightSum_mainWeight_row_zero_eq_dividedDiffEval`: Lagrange divided-difference
  identifications for `1 ≤ j ≤ a ≤ n` (distinct `x_1, …, x_n`) and `0 ≤ j ≤ a ≤ n` including
  `j = 0` (`e((i, 0), (n + 1, n)) = f[x_0, …, x_{i-1}]` for distinct `x_0, …, x_n`,
  `1 ≤ i ≤ n + 1`).
* `newton_dividedDiff_expansion`: combined Newton divided-difference interpolation formula for
  `x_0^n` on nodes `x_1, …, x_n`.
* `newton_diamond_heart_square_witnesses`, `newtonInterpolation_witness_fin_two`: concrete
  witnesses for `♥`, `♦`, `□` (`lines 333–334`) and the `n = 2` Newton expansion over `ℚ`.

## Source correspondence

* Section 5 (`Newton interpolation formula`, lines 306–335): `newtonPolyFactors`,
  `latticePathWeightSum_mainWeight_row_zero`, `latticePathWeightSum_newton_cut`,
  `latticePathWeightSum_newton_inverse_step`, `latticePathWeightSum_mainWeight_zero_fst`,
  `latticePathWeightSum_mainWeight_eq_completeHomog`,
  `latticePathWeightSum_mainWeight_eq_dividedDiffEval`,
  `latticePathWeightSum_mainWeight_eq_dividedDiffEval_of_zero_le`,
  `latticePathWeightSum_mainWeight_row_zero_eq_dividedDiffEval`,
  `newton_dividedDiff_expansion`, `newton_diamond_heart_square_witnesses`,
  `newtonInterpolation_witness_fin_two`.

## Formalization Notes

* In `SchurPolynomialsThroughLGVLemma.tex` (`arXiv:2003.09215v1`),
  lines 309 and 317 write target `(n, n)` and `a_i = (i, 1)` instead of `(n + 1, n)` and
  `a_k = (k + 1, 1)`, and line 334 writes `x_2^2` instead of `x_2^n` in
  `\diamondsuit = (x_2^n - x_3^n) / (x_2 - x_3)`.
* Line 326 states divided-difference correspondence for all `0 ≤ i, j ≤ n`: this holds for
  `1 ≤ i ≤ n + 1, 0 ≤ j ≤ n` with `i + j ≤ n + 1` (and via `completeHomog` on all
  `1 ≤ i ≤ n + 1, 0 ≤ j ≤ n`), whereas at `i = 0` (`latticePathWeightSum_mainWeight_zero_fst`)
  every outgoing east edge has weight `x_j - x_{0+j} = 0` so `e((0, j), (n + 1, n)) = 0`, and for
  `i + j > n + 1` the interval `Icc j (i + j - 1)` enters the zero tail `x_{n+1} = x_{n+2} = … = 0`
  (requiring confluent / `completeHomog` divided differences once `i + j ≥ n + 3`).
-/

@[expose] public section

namespace Papers.arxiv_2003_09215

open Finset

section NewtonInterpolation

/-- Prefix Newton basis product `∏ r ∈ Finset.Icc (1 : ℤ) k, (x 0 - x r)` for `k : ℕ`. -/
def newtonPolyFactors {R : Type*} [CommRing R] (x : ℤ → R) (k : ℕ) : R :=
  ∏ r ∈ Finset.Icc (1 : ℤ) k, (x 0 - x r)

theorem newtonPolyFactors_def {R : Type*} [CommRing R] (x : ℤ → R) (k : ℕ) :
    newtonPolyFactors x k = ∏ r ∈ Finset.Icc (1 : ℤ) k, (x 0 - x r) := rfl

@[simp, grind =]
theorem newtonPolyFactors_zero {R : Type*} [CommRing R] (x : ℤ → R) :
    newtonPolyFactors x 0 = 1 := by
  simp [newtonPolyFactors_def]

/-- On row `y = 0`, the total path weight from `(1, 0)` to `((k : ℤ) + 1, 0)` under `mainWeight x`
equals the `k`-th Newton basis factor `∏ r ∈ Finset.Icc (1 : ℤ) k, (x 0 - x r)`. -/
theorem latticePathWeightSum_mainWeight_row_zero {R : Type*} [CommRing R] (x : ℤ → R) (k : ℕ) :
    latticePathWeightSum (mainWeight x) (1, 0) ((k : ℤ) + 1, 0) = newtonPolyFactors x k := by
  rw [latticePathWeightSum_mainWeight_one_zero x (by omega) le_rfl, newtonPolyFactors_def]
  congr 1
  ext r
  simp only [Finset.mem_Icc]
  omega

/-- **Newton interpolation formula via lattice path cut (`lines 309–316`)**:
for `n ≥ 1`, when `x_k = 0` for all `k ≥ n + 1`, cutting all paths from `(1, 0)` to `(n + 1, n)`
along `y = 1/2` (vertical edges `(k + 1, 0) → (k + 1, 1)` for `0 ≤ k ≤ n`) yields
`x_0^n = ∑ k ∈ Finset.range (n + 1), e((k + 1, 1), (n + 1, n)) * ∏ r ∈ Icc 1 k, (x 0 - x r)`. -/
theorem latticePathWeightSum_newton_cut {R : Type*} [CommRing R] (x : ℤ → R) {n : ℕ}
    (hn : 1 ≤ n) (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0) :
    x 0 ^ n =
      ∑ k ∈ Finset.range (n + 1),
        latticePathWeightSum (mainWeight x) ((k : ℤ) + 1, 1) ((n : ℤ) + 1, (n : ℤ)) *
          newtonPolyFactors x k := by
  have hlhs :
      latticePathWeightSum (mainWeight x) (1, 0) ((n : ℤ) + 1, (n : ℤ)) = x 0 ^ n :=
    latticePathWeightSum_mainWeight_one_t_nat_eq_pow x n (by omega) hx
  have hpos : (0 : ℤ) < (n : ℤ) := by omega
  rw [← hlhs, latticePathWeightSum_eq_sum_cut_row (mainWeight x) (1, 0) ((n : ℤ) + 1, (n : ℤ))
    (k := 0) le_rfl hpos]
  refine Finset.sum_bij (fun c _ ↦ (c - 1).toNat) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_Icc] at hc
    rw [Finset.mem_range]
    omega
  · intro c₁ hc₁ c₂ hc₂ h
    simp only [Finset.mem_Icc] at hc₁ hc₂
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨(k : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro c hc
    simp only [Finset.mem_Icc] at hc
    have hc_eq : (((c - 1).toNat : ℤ) + 1) = c := by omega
    rw [hc_eq, show (0 : ℤ) + 1 = 1 from rfl,
      show mainWeight x (c, 0) (c, 1) = 1 from by
        rw [show (1 : ℤ) = 0 + 1 from rfl, mainWeight_up],
      mul_one, mul_comm, ← latticePathWeightSum_mainWeight_row_zero x (c - 1).toNat, hc_eq]

/-- **Divided-difference recurrence along the inverse diagram (`lines 326–335`)**:
for any `i, j : ℤ` with `(i, j) ≠ (n + 1, n)`, the path sum `e((i, j), (n + 1, n))` satisfies
`e((i, j), (n + 1, n)) = (x_j - x_{i + j}) * e((i + 1, j), (n + 1, n)) + e((i, j + 1), (n + 1, n))`.
-/
theorem latticePathWeightSum_newton_inverse_step {R : Type*} [CommRing R] (x : ℤ → R) (n : ℕ)
    {i j : ℤ} (hne : (i, j) ≠ ((n : ℤ) + 1, (n : ℤ))) :
    latticePathWeightSum (mainWeight x) (i, j) ((n : ℤ) + 1, (n : ℤ)) =
      (x j - x (i + j)) * latticePathWeightSum (mainWeight x) (i + 1, j) ((n : ℤ) + 1, (n : ℤ)) +
        latticePathWeightSum (mainWeight x) (i, j + 1) ((n : ℤ) + 1, (n : ℤ)) := by
  rw [latticePathWeightSum_rec_source (mainWeight x) hne, mainWeight_right, mainWeight_up,
    one_mul]

private lemma completeHomog_Icc_tail_zero {R : Type*} [CommRing R] (x : ℤ → R) (n : ℕ)
    (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0) (a m : ℕ) :
    Finset.completeHomog (Finset.Icc (n : ℤ) ((n : ℤ) + m)) x a = x n ^ a := by
  induction m generalizing a with
  | zero =>
    have hs : Finset.Icc (n : ℤ) ((n : ℤ) + (0 : ℕ)) = {(n : ℤ)} := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_singleton, Nat.cast_zero, add_zero]; omega
    rw [hs, Finset.completeHomog_singleton]
  | succ m ih =>
    cases a with
    | zero => simp
    | succ a =>
      have hins :
          insert ((n : ℤ) + ((m + 1 : ℕ) : ℤ)) (Finset.Icc (n : ℤ) ((n : ℤ) + m)) =
            Finset.Icc (n : ℤ) ((n : ℤ) + ((m + 1 : ℕ) : ℤ)) := by
        ext z; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot : ((n : ℤ) + ((m + 1 : ℕ) : ℤ)) ∉ Finset.Icc (n : ℤ) ((n : ℤ) + m) := by
        simp only [Finset.mem_Icc]; omega
      rw [← hins, Finset.completeHomog_insert_succ hnot x a,
        hx _ (by omega), zero_mul, add_zero, ih (a + 1)]

/-- On column `i = 0`, every horizontal arc `(0, k) → (1, k)` carries `mainWeight x (0, k) (1, k) =
x k - x (0 + k) = 0`, so `e((0, j), v) = 0` for every `j : ℤ` and `v` with `0 < v.1`. -/
theorem latticePathWeightSum_mainWeight_zero_fst {R : Type*} [CommRing R] (x : ℤ → R)
    (j : ℤ) {v : ℤ × ℤ} (hv : (0 : ℤ) < v.1) :
    latticePathWeightSum (mainWeight x) (0, j) v = 0 := by
  by_cases hj : v.2 < j
  · exact latticePathWeightSum_eq_zero_of_snd_lt (mainWeight x) hj
  · push Not at hj
    suffices hrec : ∀ (k : ℕ) (j : ℤ), j ≤ v.2 → (v.2 - j).toNat = k →
        latticePathWeightSum (mainWeight x) (0, j) v = 0 from
      hrec (v.2 - j).toNat j hj rfl
    intro k
    induction k with
    | zero =>
      intro j hj hk
      have hjv : j = v.2 := by omega
      have hne : (0, j) ≠ v := fun h ↦ by have := congrArg Prod.fst h; omega
      rw [latticePathWeightSum_rec_source (mainWeight x) hne, mainWeight_right, mainWeight_up,
        zero_add, sub_self, zero_mul, one_mul, zero_add]
      exact latticePathWeightSum_eq_zero_of_snd_lt (mainWeight x) (by dsimp; omega)
    | succ k ih =>
      intro j hj hk
      have hne : (0, j) ≠ v := fun h ↦ by have := congrArg Prod.fst h; omega
      rw [latticePathWeightSum_rec_source (mainWeight x) hne, mainWeight_right, mainWeight_up,
        zero_add, sub_self, zero_mul, one_mul, zero_add]
      exact ih (j + 1) (by omega) (by omega)

/-- **Inductive complete-homogeneous evaluation of `e((i, j), (n + 1, n))` (`lines 326–327`)**:
when `x_k = 0` for all `k ≥ n + 1`, for every `a, j : ℕ` with `a ≤ n` and `j ≤ n`,
`e((n + 1 - a, j), (n + 1, n)) = Finset.completeHomog (Finset.Icc j (n - a + j)) x a`. -/
theorem latticePathWeightSum_mainWeight_eq_completeHomog {R : Type*} [CommRing R] (x : ℤ → R)
    (n : ℕ) (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0) :
    ∀ (a j : ℕ), a ≤ n → j ≤ n →
      latticePathWeightSum (mainWeight x) ((n : ℤ) + 1 - a, (j : ℤ))
          ((n : ℤ) + 1, (n : ℤ)) =
        Finset.completeHomog (Finset.Icc (j : ℤ) ((n : ℤ) - a + j)) x a := by
  intro a
  induction a with
  | zero =>
    intro j _ hjn
    have hi : ((n : ℤ) + 1 - (0 : ℕ)) = (n : ℤ) + 1 := by simp
    rw [hi, Finset.completeHomog_zero]
    suffices hrec : ∀ (k j : ℕ), j + k = n →
        latticePathWeightSum (mainWeight x) ((n : ℤ) + 1, (j : ℤ))
          ((n : ℤ) + 1, (n : ℤ)) = 1 from
      hrec (n - j) j (by omega)
    intro k
    induction k with
    | zero =>
      intro j hjk
      rw [show j = n by omega]
      simp
    | succ k ih =>
      intro j hjk
      have hne : ((n : ℤ) + 1, (j : ℤ)) ≠ ((n : ℤ) + 1, (n : ℤ)) := fun h ↦ by
        have := congrArg Prod.snd h; omega
      rw [latticePathWeightSum_rec_source (mainWeight x) hne, mainWeight_right, mainWeight_up,
        one_mul, latticePathWeightSum_eq_zero_of_fst_lt (mainWeight x) (by dsimp; omega),
        mul_zero, zero_add]
      have hsucc : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hsucc]
      exact ih (j + 1) (by omega)
  | succ a iha =>
    intro j ha hjn
    suffices hrec : ∀ (k j : ℕ), j + k = n → j ≤ n →
        latticePathWeightSum (mainWeight x) ((n : ℤ) + 1 - ((a + 1 : ℕ) : ℤ), (j : ℤ))
            ((n : ℤ) + 1, (n : ℤ)) =
          Finset.completeHomog (Finset.Icc (j : ℤ) ((n : ℤ) - ((a + 1 : ℕ) : ℤ) + j)) x
            (a + 1) from
      hrec (n - j) j (by omega) hjn
    intro k
    induction k with
    | zero =>
      intro j hjk _
      have hjn_eq : j = n := by omega
      rw [hjn_eq]
      have hne : ((n : ℤ) + 1 - ((a + 1 : ℕ) : ℤ), (n : ℤ)) ≠ ((n : ℤ) + 1, (n : ℤ)) :=
        fun h ↦ by have := congrArg Prod.fst h; omega
      rw [latticePathWeightSum_newton_inverse_step x n hne]
      have hfst : ((n : ℤ) + 1 - ((a + 1 : ℕ) : ℤ) + 1) = (n : ℤ) + 1 - (a : ℤ) := by
        push_cast; ring
      have hzero :
          latticePathWeightSum (mainWeight x)
            ((n : ℤ) + 1 - ((a + 1 : ℕ) : ℤ), (n : ℤ) + 1) ((n : ℤ) + 1, (n : ℤ)) = 0 :=
        latticePathWeightSum_eq_zero_of_snd_lt (mainWeight x) (by dsimp; omega)
      rw [hfst, hzero, add_zero, iha n (by omega) le_rfl]
      have hsum_ge : (n : ℤ) + 1 ≤ ((n : ℤ) + 1 - ((a + 1 : ℕ) : ℤ)) + (n : ℤ) := by omega
      rw [hx _ hsum_ge, sub_zero]
      have htail₁ :
          Finset.Icc (n : ℤ) ((n : ℤ) - (a : ℤ) + n) =
            Finset.Icc (n : ℤ) ((n : ℤ) + ((n - a : ℕ) : ℤ)) := by
        ext z; simp only [Finset.mem_Icc]; omega
      have htail₂ :
          Finset.Icc (n : ℤ) ((n : ℤ) - ((a + 1 : ℕ) : ℤ) + n) =
            Finset.Icc (n : ℤ) ((n : ℤ) + ((n - (a + 1) : ℕ) : ℤ)) := by
        ext z; simp only [Finset.mem_Icc]; omega
      rw [htail₁, htail₂, completeHomog_Icc_tail_zero x n hx a (n - a),
        completeHomog_Icc_tail_zero x n hx (a + 1) (n - (a + 1)), mul_comm, pow_succ]
    | succ k ihk =>
      intro j hjk hjn'
      have hne :
          ((n : ℤ) + 1 - ((a + 1 : ℕ) : ℤ), (j : ℤ)) ≠ ((n : ℤ) + 1, (n : ℤ)) :=
        fun h ↦ by have := congrArg Prod.fst h; omega
      rw [latticePathWeightSum_newton_inverse_step x n hne]
      have hfst : ((n : ℤ) + 1 - ((a + 1 : ℕ) : ℤ) + 1) = (n : ℤ) + 1 - (a : ℤ) := by
        push_cast; ring
      have hsnd : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hfst, hsnd, iha j (by omega) hjn', ihk (j + 1) (by omega) (by omega)]
      have hmid_eq : (n : ℤ) + 1 - ((a + 1 : ℕ) : ℤ) + j = (n : ℤ) - a + j := by
        push_cast; ring
      have hrhs_eq : (n : ℤ) - ((a + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ) = (n : ℤ) - a + j := by
        push_cast; ring
      rw [hmid_eq, hrhs_eq]
      have hins1 :
          insert (j : ℤ) (Finset.Icc (((j + 1 : ℕ) : ℤ)) ((n : ℤ) - a + j)) =
            Finset.Icc (j : ℤ) ((n : ℤ) - a + j) := by
        ext z; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot1 : (j : ℤ) ∉ Finset.Icc (((j + 1 : ℕ) : ℤ)) ((n : ℤ) - a + j) := by
        simp only [Finset.mem_Icc]; omega
      have hins2 :
          insert ((n : ℤ) - a + j) (Finset.Icc (j : ℤ) ((n : ℤ) - ((a + 1 : ℕ) : ℤ) + j)) =
            Finset.Icc (j : ℤ) ((n : ℤ) - a + j) := by
        ext z; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 :
          ((n : ℤ) - a + j) ∉ Finset.Icc (j : ℤ) ((n : ℤ) - ((a + 1 : ℕ) : ℤ) + j) := by
        simp only [Finset.mem_Icc]; omega
      have heq1 := Finset.completeHomog_insert_succ hnot1 x a
      rw [hins1] at heq1
      have heq2 := Finset.completeHomog_insert_succ hnot2 x a
      rw [hins2] at heq2
      calc
        (x (j : ℤ) - x ((n : ℤ) - a + j)) *
            Finset.completeHomog (Finset.Icc (j : ℤ) ((n : ℤ) - a + j)) x a +
            Finset.completeHomog (Finset.Icc ((j + 1 : ℕ) : ℤ) ((n : ℤ) - a + j)) x (a + 1)
            = (Finset.completeHomog (Finset.Icc ((j + 1 : ℕ) : ℤ) ((n : ℤ) - a + j)) x (a + 1) +
                x (j : ℤ) * Finset.completeHomog (Finset.Icc (j : ℤ) ((n : ℤ) - a + j)) x a) -
              x ((n : ℤ) - a + j) *
                Finset.completeHomog (Finset.Icc (j : ℤ) ((n : ℤ) - a + j)) x a := by ring
        _ = (Finset.completeHomog (Finset.Icc (j : ℤ) ((n : ℤ) - ((a + 1 : ℕ) : ℤ) + j)) x
                (a + 1) +
              x ((n : ℤ) - a + j) *
                Finset.completeHomog (Finset.Icc (j : ℤ) ((n : ℤ) - a + j)) x a) -
            x ((n : ℤ) - a + j) *
              Finset.completeHomog (Finset.Icc (j : ℤ) ((n : ℤ) - a + j)) x a := by
            rw [← heq1, heq2]
        _ = Finset.completeHomog (Finset.Icc (j : ℤ) ((n : ℤ) - ((a + 1 : ℕ) : ℤ) + j)) x
              (a + 1) := by ring

/-- **Lagrange divided-difference identification (`lines 326–335`)**: over a field `K`, for
pairwise distinct nodes `x_1, …, x_n` (`x_k = 0` for `k ≥ n + 1`), every lattice path weight sum
`e((n + 1 - a, j), (n + 1, n))` (`a ≤ n`, `1 ≤ j ≤ n`, `j ≤ a`) equals the Lagrange divided
difference `Finset.dividedDiffEval (Finset.Icc j (n - a + j)) x (fun t ↦ t ^ n)`. -/
theorem latticePathWeightSum_mainWeight_eq_dividedDiffEval {K : Type*} [Field K] (x : ℤ → K)
    (n : ℕ) (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0)
    (hinj : Set.InjOn x (Finset.Icc (1 : ℤ) n : Set ℤ))
    {a j : ℕ} (ha : a ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) (hja : j ≤ a) :
    latticePathWeightSum (mainWeight x) ((n : ℤ) + 1 - a, (j : ℤ))
        ((n : ℤ) + 1, (n : ℤ)) =
      Finset.dividedDiffEval (Finset.Icc (j : ℤ) ((n : ℤ) - a + j)) x (fun t ↦ t ^ n) := by
  let s : Finset ℤ := Finset.Icc (j : ℤ) ((n : ℤ) - a + j)
  have hs_sub : (s : Set ℤ) ⊆ (Finset.Icc (1 : ℤ) n : Set ℤ) := by
    intro z hz
    simp only [s, Finset.mem_coe, Finset.mem_Icc] at hz ⊢
    omega
  have hs_card : s.card = n + 1 - a := by
    have hcard_z : (s.card : ℤ) = (n + 1 - a : ℕ) := by
      dsimp only [s]
      rw [Int.card_Icc]
      omega
    exact Int.ofNat.inj hcard_z
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  rw [latticePathWeightSum_mainWeight_eq_completeHomog x n hx a j ha hjn,
    Finset.dividedDiffEval_pow hs_ne (hinj.mono hs_sub) n]
  have hdeg : ((n : ℤ) - (s.card : ℤ) + 1) = (a : ℤ) := by
    rw [hs_card]
    omega
  rw [hdeg, Finset.extCompleteHomog_ofNat]

/-- **Lagrange divided-difference identification including row `j = 0`**: when `x_0, x_1, …, x_n`
are pairwise distinct (`x_k = 0` for `k ≥ n + 1`),
`e((n + 1 - a, j), (n + 1, n)) = dividedDiffEval (Icc j (n - a + j)) x (fun t ↦ t ^ n)`
for every `a, j : ℕ` with `j ≤ a ≤ n`. -/
theorem latticePathWeightSum_mainWeight_eq_dividedDiffEval_of_zero_le {K : Type*} [Field K]
    (x : ℤ → K) (n : ℕ) (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0)
    (hinj : Set.InjOn x (Finset.Icc (0 : ℤ) n : Set ℤ))
    {a j : ℕ} (ha : a ≤ n) (hjn : j ≤ n) (hja : j ≤ a) :
    latticePathWeightSum (mainWeight x) ((n : ℤ) + 1 - a, (j : ℤ))
        ((n : ℤ) + 1, (n : ℤ)) =
      Finset.dividedDiffEval (Finset.Icc (j : ℤ) ((n : ℤ) - a + j)) x (fun t ↦ t ^ n) := by
  let s : Finset ℤ := Finset.Icc (j : ℤ) ((n : ℤ) - a + j)
  have hs_sub : (s : Set ℤ) ⊆ (Finset.Icc (0 : ℤ) n : Set ℤ) := by
    intro z hz
    simp only [s, Finset.mem_coe, Finset.mem_Icc] at hz ⊢
    omega
  have hs_card : s.card = n + 1 - a := by
    have hcard_z : (s.card : ℤ) = (n + 1 - a : ℕ) := by
      dsimp only [s]
      rw [Int.card_Icc]
      omega
    exact Int.ofNat.inj hcard_z
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  rw [latticePathWeightSum_mainWeight_eq_completeHomog x n hx a j ha hjn,
    Finset.dividedDiffEval_pow hs_ne (hinj.mono hs_sub) n]
  have hdeg : ((n : ℤ) - (s.card : ℤ) + 1) = (a : ℤ) := by
    rw [hs_card]
    omega
  rw [hdeg, Finset.extCompleteHomog_ofNat]

/-- **Row `j = 0` divided-difference formula**: for `1 ≤ i ≤ n + 1` and distinct nodes
`x_0, …, x_n` (`x_k = 0` for `k ≥ n + 1`),
`e((i, 0), (n + 1, n)) = f[x_0, …, x_{i-1}]` for `f(t) = t ^ n`. -/
theorem latticePathWeightSum_mainWeight_row_zero_eq_dividedDiffEval {K : Type*} [Field K]
    (x : ℤ → K) (n : ℕ) (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0)
    (hinj : Set.InjOn x (Finset.Icc (0 : ℤ) n : Set ℤ)) {i : ℕ} (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) :
    latticePathWeightSum (mainWeight x) ((i : ℤ), 0) ((n : ℤ) + 1, (n : ℤ)) =
      Finset.dividedDiffEval (Finset.Icc (0 : ℤ) ((i : ℤ) - 1)) x (fun t ↦ t ^ n) := by
  have hdd := latticePathWeightSum_mainWeight_eq_dividedDiffEval_of_zero_le x n hx hinj
    (a := n + 1 - i) (j := 0) (by omega) (Nat.zero_le n) (Nat.zero_le _)
  have hi_eq : (n : ℤ) + 1 - ((n + 1 - i : ℕ) : ℤ) = (i : ℤ) := by omega
  have htop_eq : (n : ℤ) - ((n + 1 - i : ℕ) : ℤ) + 0 = (i : ℤ) - 1 := by omega
  rw [hi_eq, Nat.cast_zero, htop_eq] at hdd
  exact hdd

/-- **Newton interpolation formula in divided-difference form (`lines 309–335`)**:
for `n ≥ 1`, pairwise distinct nodes `x_1, …, x_n` (`x_k = 0` for `k ≥ n + 1`), and any `x 0`,
`x 0 ^ n = ∑_{k=0}^{n-1} f[x_1, …, x_{k+1}] * ∏_{r=1}^k (x_0 - x_r) + ∏_{r=1}^n (x_0 - x_r)`
where `f(t) = t ^ n`. -/
theorem newton_dividedDiff_expansion {K : Type*} [Field K] (x : ℤ → K) {n : ℕ}
    (hn : 1 ≤ n) (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0)
    (hinj : Set.InjOn x (Finset.Icc (1 : ℤ) n : Set ℤ)) :
    x 0 ^ n =
      (∑ k ∈ Finset.range n,
        Finset.dividedDiffEval (Finset.Icc (1 : ℤ) ((k : ℤ) + 1)) x (fun t ↦ t ^ n) *
          newtonPolyFactors x k) +
        newtonPolyFactors x n := by
  rw [latticePathWeightSum_newton_cut x hn hx, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hdd := latticePathWeightSum_mainWeight_eq_dividedDiffEval x n hx hinj
      (a := n - k) (j := 1) (by omega) le_rfl hn (by omega)
    have hpt : ((n : ℤ) + 1 - ((n - k : ℕ) : ℤ)) = (k : ℤ) + 1 := by omega
    have htop : (n : ℤ) - ((n - k : ℕ) : ℤ) + 1 = (k : ℤ) + 1 := by omega
    simp only [Nat.cast_one] at hdd
    rw [hpt, htop] at hdd
    rw [hdd]
  · have hlast := latticePathWeightSum_mainWeight_eq_completeHomog x n hx 0 1
      (Nat.zero_le n) hn
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Finset.completeHomog_zero] at hlast
    rw [hlast, one_mul]

/-- Concrete verification of the `♥`, `♦`, and `□` divided-difference equations on lines 333–334
of `arXiv:2003.09215v1` (with the corrected `x_2^n` numerator in `♦`):
`♥ * (x_1 - x_2) + x_2^n = x_1^n`, `♦ * (x_2 - x_3) + x_3^n = x_2^n`, and
`□ * (x_1 - x_3) + ♦ = ♥`. -/
theorem newton_diamond_heart_square_witnesses {K : Type*} [Field K] (x₁ x₂ x₃ : K) (n : ℕ)
    (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) (h13 : x₁ ≠ x₃) :
    let heart : K := (x₁ ^ n - x₂ ^ n) / (x₁ - x₂)
    let diamond : K := (x₂ ^ n - x₃ ^ n) / (x₂ - x₃)
    let square : K := (heart - diamond) / (x₁ - x₃)
    heart * (x₁ - x₂) + x₂ ^ n = x₁ ^ n ∧
      diamond * (x₂ - x₃) + x₃ ^ n = x₂ ^ n ∧
      square * (x₁ - x₃) + diamond = heart := by
  dsimp only
  have h12' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr h12
  have h23' : x₂ - x₃ ≠ 0 := sub_ne_zero.mpr h23
  have h13' : x₁ - x₃ ≠ 0 := sub_ne_zero.mpr h13
  refine ⟨?_, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ h12', sub_add_cancel]
  · rw [div_mul_cancel₀ _ h23', sub_add_cancel]
  · rw [div_mul_cancel₀ _ h13', sub_add_cancel]

/-- Concrete non-vacuity witness on `n = 2` over `ℚ` for `newton_dividedDiff_expansion` with
nodes `x₁ = 1`, `x₂ = 2` and `x₀ = 3`, verifying the divided-difference terms `1` and `3`,
basis factors `1`, `2`, and `2`, and nonzero total `3^2 = 1 * 1 + 3 * 2 + 2 = 9`. -/
theorem newtonInterpolation_witness_fin_two :
    let x : ℤ → ℚ := fun k ↦ if k = 0 then 3 else if k = 1 then 1 else if k = 2 then 2 else 0
    (Finset.dividedDiffEval (Finset.Icc (1 : ℤ) 1) x (fun t ↦ t ^ 2) = 1 ∧
      Finset.dividedDiffEval (Finset.Icc (1 : ℤ) 2) x (fun t ↦ t ^ 2) = 3 ∧
      newtonPolyFactors x 2 = 2 ∧
      x 0 ^ 2 =
        (∑ k ∈ Finset.range 2,
          Finset.dividedDiffEval (Finset.Icc (1 : ℤ) ((k : ℤ) + 1)) x (fun t ↦ t ^ 2) *
            newtonPolyFactors x k) +
          newtonPolyFactors x 2) ∧
      x 0 ^ 2 = (9 : ℚ) := by
  intro x
  have hx : ∀ k : ℤ, (2 : ℤ) + 1 ≤ k → x k = 0 := fun k hk ↦ by
    dsimp [x]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega)]
  have hinj : Set.InjOn x (Finset.Icc (1 : ℤ) 2 : Set ℤ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    rcases (by omega : a = 1 ∨ a = 2) with rfl | rfl <;>
      rcases (by omega : b = 1 ∨ b = 2) with rfl | rfl <;>
      first | rfl | (dsimp [x] at hab; norm_num at hab)
  have hexp := newton_dividedDiff_expansion x (n := 2) (by omega) hx hinj
  have hd1 : Finset.dividedDiffEval (Finset.Icc (1 : ℤ) 1) x (fun t ↦ t ^ 2) = 1 := by
    rw [show Finset.Icc (1 : ℤ) 1 = {(1 : ℤ)} by decide, Finset.dividedDiffEval_singleton]
    dsimp [x]; norm_num
  have hd2 : Finset.dividedDiffEval (Finset.Icc (1 : ℤ) 2) x (fun t ↦ t ^ 2) = 3 := by
    rw [Finset.dividedDiffEval_def, show Finset.Icc (1 : ℤ) 2 = {1, 2} by decide]
    rw [Finset.sum_pair (by decide), show ({1, 2} : Finset ℤ).erase 1 = {2} by decide,
      show ({1, 2} : Finset ℤ).erase 2 = {1} by decide,
      Finset.prod_singleton, Finset.prod_singleton]
    dsimp [x]; norm_num
  have hfac : newtonPolyFactors x 2 = 2 := by
    rw [newtonPolyFactors_def, Nat.cast_ofNat, show Finset.Icc (1 : ℤ) 2 = {1, 2} by decide,
      Finset.prod_pair (by decide)]
    dsimp [x]; norm_num
  have hval : x 0 ^ 2 = (9 : ℚ) := by dsimp [x]; norm_num
  exact ⟨⟨hd1, hd2, hfac, hexp⟩, hval⟩

end NewtonInterpolation

end Papers.arxiv_2003_09215
