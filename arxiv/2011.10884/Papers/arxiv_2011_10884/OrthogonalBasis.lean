/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Fasondini, Sheehan Olver, Yuan Xu,
   "Orthogonal Polynomials on Planar Cubic Curves", arXiv:2011.10884v1,
   https://arxiv.org/abs/2011.10884v1, DOI: https://doi.org/10.1007/s10208-021-09540-w. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10884.CurveMeasure

/-!
# Explicit Orthogonal Polynomial Bases on Planar Cubic Curves

Formalizes Section 2.2 (Theorem 2.2) of Fasondini, Olver, and Xu,
*Orthogonal polynomials on planar cubic curves*
(`paper_OPs_cubic.tex`, lines 389–542). Fourier partial sums and
`L²` convergence (Theorem 2.3, Corollary 2.4) appear in
`Papers.«arxiv-2011.10884».FourierSeries`.

## Main declarations

- **Orthogonal polynomial basis on a cubic curve** (Theorem 2.2):
  `orthSpaceDim`, `curveOrthBasis`, `curveOrthNormSq`, `curveInner_curveOrthBasis_eq`,
  `curveOrthSubspace`, `curveOrthSubspace_zero_eq`,
  `isCompl_polySubspace_curveOrthSubspace_one`, `isCompl_polySubspace_curveOrthSubspace`,
  `polySubspace_eq_span_curveOrthBasis`, `mem_polySubspace_iff_mem_iSup_curveOrthSubspace`,
  `curveInner_eq_zero_of_mem_polySubspace_of_mem_curveOrthSubspace`,
  `eq_sum_curveOrthBasis_of_mem_polySubspace`.

## Source correspondence

- `paper_OPs_cubic.tex` §2.2 (Theorem 2.2): `orthSpaceDim`, `curveOrthBasis`,
  `curveOrthNormSq`, `curveInner_curveOrthBasis_eq`, `curveOrthSubspace_zero_eq`,
  `isCompl_polySubspace_curveOrthSubspace_one`, `isCompl_polySubspace_curveOrthSubspace`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial

namespace Papers.arxiv_2011_10884

private lemma evenPart_smul_real_ob (φ : ℝ[X]) (c : ℝ) (f : CoordinateRing φ) :
    evenPart φ (c • f) = C c * evenPart φ f := by
  rw [← LinearMap.restrictScalars_apply ℝ, map_smul, LinearMap.restrictScalars_apply,
    Algebra.smul_def, Polynomial.algebraMap_eq]

private lemma oddPart_smul_real_ob (φ : ℝ[X]) (c : ℝ) (f : CoordinateRing φ) :
    oddPart φ (c • f) = C c * oddPart φ f := by
  rw [← LinearMap.restrictScalars_apply ℝ, map_smul, LinearMap.restrictScalars_apply,
    Algebra.smul_def, Polynomial.algebraMap_eq]

private lemma algebraMap_C_mul_ob (φ : ℝ[X]) (c : ℝ) (r : ℝ[X]) :
    algebraMap ℝ[X] (CoordinateRing φ) (C c * r) =
      c • algebraMap ℝ[X] (CoordinateRing φ) r := by
  rw [map_mul, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply ℝ ℝ[X] (CoordinateRing φ), ← Algebra.smul_def]

/-! ### Section 1: Explicit Orthogonal Polynomial Basis on a Cubic Curve (`thm:OPbasis`) -/

section OrthogonalBasisConstruction

/-- Dimension of the `n`-th orthogonal polynomial space `V_n`: `1` at `n = 0`, `2` at `n = 1`,
and `3` for `n ≥ 2` (`prop:dimVn`, `thm:OPbasis`). -/
def orthSpaceDim : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | _ + 2 => 3

/-- Definitional unfolding of `orthSpaceDim`. -/
theorem orthSpaceDim_def (n : ℕ) :
    orthSpaceDim n = match n with | 0 => 1 | 1 => 2 | _ + 2 => 3 := rfl

/-- `orthSpaceDim 0 = 1`. -/
@[simp] theorem orthSpaceDim_zero : orthSpaceDim 0 = 1 := rfl

/-- `orthSpaceDim 1 = 2`. -/
@[simp] theorem orthSpaceDim_one : orthSpaceDim 1 = 2 := rfl

/-- `orthSpaceDim (n + 2) = 3`. -/
@[simp] theorem orthSpaceDim_add_two (n : ℕ) : orthSpaceDim (n + 2) = 3 := rfl

/-- Every orthogonal subspace `V_n` has positive dimension. -/
instance instNeZeroOrthSpaceDim (n : ℕ) : NeZero (orthSpaceDim n) :=
  ⟨by rcases n with _ | _ | n <;> simp⟩

/-- `orthSpaceDim n = 3` whenever `2 ≤ n`. -/
theorem orthSpaceDim_of_two_le {n : ℕ} (hn : 2 ≤ n) : orthSpaceDim n = 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Explicit orthogonal basis elements `Y_{n, i}` on `y² = φ(x)` constructed from univariate
orthogonal polynomial families `p` (for `w`) and `q` (for `φ w`) (`thm:OPbasis`). -/
def curveOrthBasis (φ : ℝ[X]) (p q : ℕ → ℝ[X]) :
    (n : ℕ) → Fin (orthSpaceDim n) → CoordinateRing φ
  | 0 => ![algebraMap ℝ[X] (CoordinateRing φ) (p 0)]
  | 1 => ![algebraMap ℝ[X] (CoordinateRing φ) (p 1),
      algebraMap ℝ[X] (CoordinateRing φ) (q 0) * y φ]
  | n + 2 =>
      let m := (n + 2) / 2
      if Even (n + 2) then
        ![algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m)),
          algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m - 1)),
          algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m - 2)) * y φ]
      else
        ![algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m + 1)),
          algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m)) * y φ,
          algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m - 1)) * y φ]

/-- Definitional unfolding of `curveOrthBasis` at `n + 2`. -/
@[simp] theorem curveOrthBasis_add_two (φ : ℝ[X]) (p q : ℕ → ℝ[X]) (n : ℕ) :
    curveOrthBasis φ p q (n + 2) =
      let m := (n + 2) / 2
      if Even (n + 2) then
        ![algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m)),
          algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m - 1)),
          algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m - 2)) * y φ]
      else
        ![algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m + 1)),
          algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m)) * y φ,
          algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m - 1)) * y φ] := rfl

/-- Squared norms `H_{n, i}` of `curveOrthBasis φ p q n i` under `curveInner φ μ`
(`thm:OPbasis`). -/
def curveOrthNormSq (hp hq : ℕ → ℝ) : (n : ℕ) → Fin (orthSpaceDim n) → ℝ
  | 0 => ![2 * hp 0]
  | 1 => ![2 * hp 1, 2 * hq 0]
  | n + 2 =>
      let m := (n + 2) / 2
      if Even (n + 2) then
        ![2 * hp (3 * m), 2 * hp (3 * m - 1), 2 * hq (3 * m - 2)]
      else
        ![2 * hp (3 * m + 1), 2 * hq (3 * m), 2 * hq (3 * m - 1)]

/-- Definitional unfolding of `curveOrthNormSq` at `n + 2`. -/
@[simp] theorem curveOrthNormSq_add_two (hp hq : ℕ → ℝ) (n : ℕ) :
    curveOrthNormSq hp hq (n + 2) =
      let m := (n + 2) / 2
      if Even (n + 2) then
        ![2 * hp (3 * m), 2 * hp (3 * m - 1), 2 * hq (3 * m - 2)]
      else
        ![2 * hp (3 * m + 1), 2 * hq (3 * m), 2 * hq (3 * m - 1)] := rfl

/-- `Y_0 = algebraMap (p 0)`. -/
@[simp] theorem curveOrthBasis_zero (φ : ℝ[X]) (p q : ℕ → ℝ[X]) (i : Fin 1) :
    curveOrthBasis φ p q 0 i = algebraMap ℝ[X] (CoordinateRing φ) (p 0) := by
  fin_cases i; rfl

/-- When `p 0 = 1`, `Y_0 = 1` (`thm:OPbasis`, line 398). -/
theorem curveOrthBasis_zero_of_p_zero_eq_one (φ : ℝ[X]) {p : ℕ → ℝ[X]} (hp0 : p 0 = 1)
    (q : ℕ → ℝ[X]) (i : Fin 1) : curveOrthBasis φ p q 0 i = 1 := by
  rw [curveOrthBasis_zero, hp0, map_one]

/-- `Y_{1, 1} = p_1(w; x)` (0-indexed `(1, 0)`). -/
@[simp] theorem curveOrthBasis_one_zero (φ : ℝ[X]) (p q : ℕ → ℝ[X]) :
    curveOrthBasis φ p q 1 0 = algebraMap ℝ[X] (CoordinateRing φ) (p 1) := rfl

/-- `Y_{1, 2} = y * q_0(φ w; x)` (0-indexed `(1, 1)`). -/
@[simp] theorem curveOrthBasis_one_one (φ : ℝ[X]) (p q : ℕ → ℝ[X]) :
    curveOrthBasis φ p q 1 1 = algebraMap ℝ[X] (CoordinateRing φ) (q 0) * y φ := rfl

/-- When `q 0 = 1`, `Y_{1, 2} = y` (`thm:OPbasis`, line 398). -/
theorem curveOrthBasis_one_one_of_q_zero_eq_one (φ : ℝ[X]) (p : ℕ → ℝ[X]) {q : ℕ → ℝ[X]}
    (hq0 : q 0 = 1) : curveOrthBasis φ p q 1 1 = y φ := by
  rw [curveOrthBasis_one_one, hq0, map_one, one_mul]

private lemma curveOrthBasis_of_two_le (φ : ℝ[X]) (p q : ℕ → ℝ[X]) {n : ℕ} (hn : 2 ≤ n) :
    curveOrthBasis φ p q n =
      fun i : Fin (orthSpaceDim n) ↦
        (let m := n / 2
        if Even n then
          ![algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m)),
            algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m - 1)),
            algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m - 2)) * y φ]
        else
          ![algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m + 1)),
            algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m)) * y φ,
            algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m - 1)) * y φ])
          (i.cast (orthSpaceDim_of_two_le hn)) := by
  obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  ext i; revert hn i; rw [hk]; intro hn i; rfl

/-- Even degree `n = 2m` (`1 ≤ m`) basis triple `(p_{3m}(w), p_{3m-1}(w), y p_{3m-2}(φ w))`. -/
theorem curveOrthBasis_even (φ : ℝ[X]) (p q : ℕ → ℝ[X]) {m : ℕ} (hm : 1 ≤ m) :
    curveOrthBasis φ p q (2 * m) =
      fun i : Fin (orthSpaceDim (2 * m)) ↦
        ![algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m)),
          algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m - 1)),
          algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m - 2)) * y φ]
          (i.cast (orthSpaceDim_of_two_le (by omega))) := by
  ext i
  rw [curveOrthBasis_of_two_le φ p q (by omega)]
  have hev : Even (2 * m) := even_two_mul m
  dsimp only; simp only [hev, ↓reduceIte, Nat.mul_div_right m zero_lt_two]

/-- Odd degree `n = 2m + 1` (`1 ≤ m`) basis triple
`(p_{3m+1}(w), y p_{3m}(φ w), y p_{3m-1}(φ w))`. -/
theorem curveOrthBasis_odd (φ : ℝ[X]) (p q : ℕ → ℝ[X]) {m : ℕ} (hm : 1 ≤ m) :
    curveOrthBasis φ p q (2 * m + 1) =
      fun i : Fin (orthSpaceDim (2 * m + 1)) ↦
        ![algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m + 1)),
          algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m)) * y φ,
          algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m - 1)) * y φ]
          (i.cast (orthSpaceDim_of_two_le (by omega))) := by
  ext i
  rw [curveOrthBasis_of_two_le φ p q (by omega)]
  have hodd : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
  dsimp only; simp only [hodd, ↓reduceIte, show (2 * m + 1) / 2 = m by omega]

/-- `H_0 = 2 h_0(w)`. -/
@[simp] theorem curveOrthNormSq_zero (hp hq : ℕ → ℝ) (i : Fin 1) :
    curveOrthNormSq hp hq 0 i = 2 * hp 0 := by fin_cases i; rfl

/-- `H_{1, 1} = 2 h_1(w)`. -/
@[simp] theorem curveOrthNormSq_one_zero (hp hq : ℕ → ℝ) :
    curveOrthNormSq hp hq 1 0 = 2 * hp 1 := rfl

/-- `H_{1, 2} = 2 h_0(φ w)`. -/
@[simp] theorem curveOrthNormSq_one_one (hp hq : ℕ → ℝ) :
    curveOrthNormSq hp hq 1 1 = 2 * hq 0 := rfl

private lemma curveOrthNormSq_of_two_le (hp hq : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    curveOrthNormSq hp hq n =
      fun i : Fin (orthSpaceDim n) ↦
        (let m := n / 2
        if Even n then
          ![2 * hp (3 * m), 2 * hp (3 * m - 1), 2 * hq (3 * m - 2)]
        else
          ![2 * hp (3 * m + 1), 2 * hq (3 * m), 2 * hq (3 * m - 1)])
          (i.cast (orthSpaceDim_of_two_le hn)) := by
  obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  ext i; revert hn i; rw [hk]; intro hn i; rfl

/-- Even-degree squared norms `(2 h_{3m}(w), 2 h_{3m-1}(w), 2 h_{3m-2}(φ w))` for `1 ≤ m`. -/
theorem curveOrthNormSq_even (hp hq : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    curveOrthNormSq hp hq (2 * m) =
      fun i : Fin (orthSpaceDim (2 * m)) ↦
        ![2 * hp (3 * m), 2 * hp (3 * m - 1), 2 * hq (3 * m - 2)]
          (i.cast (orthSpaceDim_of_two_le (by omega))) := by
  ext i
  rw [curveOrthNormSq_of_two_le hp hq (by omega)]
  have hev : Even (2 * m) := even_two_mul m
  dsimp only; simp only [hev, ↓reduceIte, Nat.mul_div_right m zero_lt_two]

/-- Odd-degree squared norms `(2 h_{3m+1}(w), 2 h_{3m}(φ w), 2 h_{3m-1}(φ w))` for `1 ≤ m`. -/
theorem curveOrthNormSq_odd (hp hq : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    curveOrthNormSq hp hq (2 * m + 1) =
      fun i : Fin (orthSpaceDim (2 * m + 1)) ↦
        ![2 * hp (3 * m + 1), 2 * hq (3 * m), 2 * hq (3 * m - 1)]
          (i.cast (orthSpaceDim_of_two_le (by omega))) := by
  ext i
  rw [curveOrthNormSq_of_two_le hp hq (by omega)]
  have hodd : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
  dsimp only; simp only [hodd, ↓reduceIte, show (2 * m + 1) / 2 = m by omega]

/-- Every squared norm `curveOrthNormSq hp hq n i` is strictly positive. -/
theorem curveOrthNormSq_pos {μ : Measure ℝ} {φ : ℝ[X]} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (n : ℕ) (i : Fin (orthSpaceDim n)) : 0 < curveOrthNormSq hp hq n i := by
  rcases n with _ | _ | n
  · fin_cases i; exact mul_pos two_pos (hOp.normSq_pos 0)
  · fin_cases i
    · exact mul_pos two_pos (hOp.normSq_pos 1)
    · exact mul_pos two_pos (hOq.normSq_pos 0)
  · rw [curveOrthNormSq_add_two]
    dsimp only
    by_cases hev : Even (n + 2) <;> simp only [hev, ↓reduceIte] <;> fin_cases i <;>
      exact mul_pos two_pos (by first | exact hOp.normSq_pos _ | exact hOq.normSq_pos _)

/-- Every squared norm `curveOrthNormSq hp hq n i` is nonzero. -/
theorem curveOrthNormSq_ne_zero {μ : Measure ℝ} {φ : ℝ[X]} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (n : ℕ) (i : Fin (orthSpaceDim n)) : curveOrthNormSq hp hq n i ≠ 0 :=
  (curveOrthNormSq_pos hOp hOq n i).ne'

/-- Classification of each basis element `curveOrthBasis φ p q n i` as either an even polynomial
`p_k(w)` or an odd product `y q_k(φ w)` with distinct `(parity, index)` keys. -/
private inductive BasisKey
  | even (k : ℕ)
  | odd (k : ℕ)
deriving DecidableEq

private def basisKey : (n : ℕ) → Fin (orthSpaceDim n) → BasisKey
  | 0, _ => .even 0
  | 1, ⟨0, _⟩ => .even 1
  | 1, ⟨1, _⟩ => .odd 0
  | n + 2, i =>
      let m := (n + 2) / 2
      if Even (n + 2) then
        match i with
        | ⟨0, _⟩ => .even (3 * m)
        | ⟨1, _⟩ => .even (3 * m - 1)
        | ⟨2, _⟩ => .odd (3 * m - 2)
      else
        match i with
        | ⟨0, _⟩ => .even (3 * m + 1)
        | ⟨1, _⟩ => .odd (3 * m)
        | ⟨2, _⟩ => .odd (3 * m - 1)

private lemma curveOrthBasis_eq_of_basisKey (φ : ℝ[X]) (p q : ℕ → ℝ[X]) (n : ℕ)
    (i : Fin (orthSpaceDim n)) :
    curveOrthBasis φ p q n i =
      match basisKey n i with
      | .even k => algebraMap ℝ[X] (CoordinateRing φ) (p k)
      | .odd k => algebraMap ℝ[X] (CoordinateRing φ) (q k) * y φ := by
  rcases n with _ | _ | n
  · fin_cases i; rfl
  · fin_cases i <;> rfl
  · dsimp only [curveOrthBasis, basisKey]
    by_cases hev : Even (n + 2) <;> simp only [hev, ↓reduceIte] <;> fin_cases i <;> rfl

private lemma curveOrthNormSq_eq_of_basisKey (hp hq : ℕ → ℝ) (n : ℕ)
    (i : Fin (orthSpaceDim n)) :
    curveOrthNormSq hp hq n i =
      match basisKey n i with
      | .even k => 2 * hp k
      | .odd k => 2 * hq k := by
  rcases n with _ | _ | n
  · fin_cases i; rfl
  · fin_cases i <;> rfl
  · dsimp only [curveOrthNormSq, basisKey]
    by_cases hev : Even (n + 2) <;> simp only [hev, ↓reduceIte] <;> fin_cases i <;> rfl

private lemma basisKey_injective :
    ∀ {n n' : ℕ} {i : Fin (orthSpaceDim n)} {i' : Fin (orthSpaceDim n')},
      basisKey n i = basisKey n' i' → n = n' ∧ (i : ℕ) = (i' : ℕ) := by
  have hcode : ∀ (n : ℕ) (i : Fin (orthSpaceDim n)),
      match basisKey n i with
      | .even k => (n = 0 ∧ (i : ℕ) = 0 ∧ k = 0) ∨ (n = 1 ∧ (i : ℕ) = 0 ∧ k = 1) ∨
          (∃ m, 1 ≤ m ∧ n = 2 * m ∧
            (((i : ℕ) = 0 ∧ k = 3 * m) ∨ ((i : ℕ) = 1 ∧ k = 3 * m - 1))) ∨
          (∃ m, 1 ≤ m ∧ n = 2 * m + 1 ∧ (i : ℕ) = 0 ∧ k = 3 * m + 1)
      | .odd k => (n = 1 ∧ (i : ℕ) = 1 ∧ k = 0) ∨
          (∃ m, 1 ≤ m ∧ n = 2 * m ∧ (i : ℕ) = 2 ∧ k = 3 * m - 2) ∨
          (∃ m, 1 ≤ m ∧ n = 2 * m + 1 ∧
            (((i : ℕ) = 1 ∧ k = 3 * m) ∨ ((i : ℕ) = 2 ∧ k = 3 * m - 1))) := by
    intro n i
    rcases n with _ | _ | n
    · fin_cases i; exact Or.inl ⟨rfl, rfl, rfl⟩
    · fin_cases i
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl, rfl⟩
    · dsimp only [basisKey]
      by_cases hev : Even (n + 2)
      · simp only [hev, ↓reduceIte]
        obtain ⟨m, hm⟩ := hev
        have hm1 : 1 ≤ m := by omega
        have hdiv : (n + 2) / 2 = m := by omega
        fin_cases i <;> simp only [hdiv]
        · exact Or.inr (Or.inr (Or.inl ⟨m, hm1, by omega, Or.inl ⟨trivial, rfl⟩⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨m, hm1, by omega, Or.inr ⟨trivial, rfl⟩⟩))
        · exact Or.inr (Or.inl ⟨m, hm1, by omega, trivial, rfl⟩)
      · simp only [hev, ↓reduceIte]
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
        have hm1 : 1 ≤ m := by omega
        have hdiv : (n + 2) / 2 = m := by omega
        fin_cases i <;> simp only [hdiv]
        · exact Or.inr (Or.inr (Or.inr ⟨m, hm1, by omega, trivial, rfl⟩))
        · exact Or.inr (Or.inr ⟨m, hm1, by omega, Or.inl ⟨trivial, rfl⟩⟩)
        · exact Or.inr (Or.inr ⟨m, hm1, by omega, Or.inr ⟨trivial, rfl⟩⟩)
  intro n n' i i' heq
  have h1 := hcode n i; have h2 := hcode n' i'
  cases hk1 : basisKey n i <;> rw [hk1] at h1 heq <;> rw [← heq] at h2
  · rcases h1 with ⟨rfl, hi, rfl⟩ | ⟨rfl, hi, rfl⟩ |
        ⟨m, hm, rfl, ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩ | ⟨m, hm, rfl, hi, rfl⟩ <;>
      rcases h2 with ⟨rfl, hi', hk⟩ | ⟨rfl, hi', hk⟩ |
        ⟨m', hm', rfl, ⟨hi', hk⟩ | ⟨hi', hk⟩⟩ | ⟨m', hm', rfl, hi', hk⟩ <;>
      first | exact ⟨rfl, by omega⟩ | omega
  · rcases h1 with ⟨rfl, hi, rfl⟩ | ⟨m, hm, rfl, hi, rfl⟩ |
        ⟨m, hm, rfl, ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩ <;>
      rcases h2 with ⟨rfl, hi', hk⟩ | ⟨m', hm', rfl, hi', hk⟩ |
        ⟨m', hm', rfl, ⟨hi', hk⟩ | ⟨hi', hk⟩⟩ <;>
      first | exact ⟨rfl, by omega⟩ | omega

/-- **Theorem `thm:OPbasis` (orthogonality and squared norms)**:
For all `(n, i)` and `(n', i')`,
`⟨Y_{n, i}, Y_{n', i'}⟩_{γ, w} = δ_{(n, i), (n', i')} H_{n, i}`. -/
theorem curveInner_curveOrthBasis_eq {φ : ℝ[X]} {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0)
    (n n' : ℕ) (i : Fin (orthSpaceDim n)) (i' : Fin (orthSpaceDim n')) :
    curveInner φ μ (curveOrthBasis φ p q n i) (curveOrthBasis φ p q n' i') =
      if n = n' ∧ (i : ℕ) = (i' : ℕ) then curveOrthNormSq hp hq n i else 0 := by
  rw [curveOrthBasis_eq_of_basisKey φ p q n i, curveOrthBasis_eq_of_basisKey φ p q n' i',
    curveOrthNormSq_eq_of_basisKey hp hq n i]
  cases hk1 : basisKey n i with
  | even k =>
    cases hk2 : basisKey n' i' with
    | even k' =>
      rw [curveInner_algebraMap_eq, hOp.integral_mul_eq k k']
      by_cases heq : k = k'
      · subst heq
        obtain ⟨rfl, hi⟩ := basisKey_injective (hk1.trans hk2.symm)
        simp [hi]
      · have hne : ¬ (n = n' ∧ (i : ℕ) = (i' : ℕ)) := by
          rintro ⟨rfl, hi⟩
          have hfin : i = i' := Fin.ext hi
          subst hfin; rw [hk1] at hk2; exact heq (BasisKey.even.inj hk2)
        simp only [heq, hne, ↓reduceIte, mul_zero]
    | odd k' =>
      rw [curveInner_algebraMap_mul_y_eq_zero]
      have hne : ¬ (n = n' ∧ (i : ℕ) = (i' : ℕ)) := by
        rintro ⟨rfl, hi⟩
        have hfin : i = i' := Fin.ext hi
        subst hfin; rw [hk1] at hk2; cases hk2
      simp only [hne, ↓reduceIte]
  | odd k =>
    cases hk2 : basisKey n' i' with
    | even k' =>
      rw [curveInner_comm, curveInner_algebraMap_mul_y_eq_zero]
      have hne : ¬ (n = n' ∧ (i : ℕ) = (i' : ℕ)) := by
        rintro ⟨rfl, hi⟩
        have hfin : i = i' := Fin.ext hi
        subst hfin; rw [hk1] at hk2; cases hk2
      simp only [hne, ↓reduceIte]
    | odd k' =>
      rw [curveInner_algebraMap_mul_y_eq hsupp, hOq.integral_mul_eq k k']
      by_cases heq : k = k'
      · subst heq
        obtain ⟨rfl, hi⟩ := basisKey_injective (hk1.trans hk2.symm)
        simp [hi]
      · have hne : ¬ (n = n' ∧ (i : ℕ) = (i' : ℕ)) := by
          rintro ⟨rfl, hi⟩
          have hfin : i = i' := Fin.ext hi
          subst hfin; rw [hk1] at hk2; exact heq (BasisKey.odd.inj hk2)
        simp only [heq, hne, ↓reduceIte, mul_zero]

/-- The degree-`n` orthogonal polynomial subspace `V_n = span {Y_{n, i}}` in `CoordinateRing φ`. -/
def curveOrthSubspace (φ : ℝ[X]) (p q : ℕ → ℝ[X]) (n : ℕ) : Submodule ℝ (CoordinateRing φ) :=
  Submodule.span ℝ (Set.range (curveOrthBasis φ p q n))

/-- Definitional unfolding of `curveOrthSubspace`. -/
theorem curveOrthSubspace_def (φ : ℝ[X]) (p q : ℕ → ℝ[X]) (n : ℕ) :
    curveOrthSubspace φ p q n = Submodule.span ℝ (Set.range (curveOrthBasis φ p q n)) := rfl

/-- Every basis element `curveOrthBasis φ p q n i` belongs to `polySubspace φ n`. -/
theorem curveOrthBasis_mem_polySubspace {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (n : ℕ) (i : Fin (orthSpaceDim n)) :
    curveOrthBasis φ p q n i ∈ polySubspace φ n := by
  have hlc : IsUnit φ.leadingCoeff :=
    (Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdeg)).isUnit
  rw [mem_polySubspace_iff hdeg hlc, curveOrthBasis_eq_of_basisKey]
  have hbound : match basisKey n i with
      | .even k => k < xBound n
      | .odd k => k < yBound n := by
    rcases n with _ | _ | n
    · fin_cases i; simp [basisKey, xBound_zero]
    · fin_cases i <;> simp [basisKey, xBound_one, yBound_one]
    · dsimp only [basisKey]
      by_cases hev : Even (n + 2)
      · simp only [hev, ↓reduceIte]
        obtain ⟨m, hm⟩ := hev
        have hn_eq : n + 2 = 2 * m := by omega
        fin_cases i <;> simp only [hn_eq, xBound_even, yBound_even] <;> omega
      · simp only [hev, ↓reduceIte]
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
        have hn_eq : n + 2 = 2 * m + 1 := by omega
        fin_cases i <;> simp only [hn_eq, xBound_odd, yBound_odd] <;> omega
  cases hk : basisKey n i with
  | even k =>
    rw [hk] at hbound
    rw [evenPart_algebraMap, oddPart_algebraMap, mem_degreeLT, mem_degreeLT]
    exact ⟨(hOp.degree_eq k).trans_lt (WithBot.coe_lt_coe.mpr hbound), by simp⟩
  | odd k =>
    rw [hk] at hbound
    rw [evenPart_algebraMap_mul_y, oddPart_algebraMap_mul_y, mem_degreeLT, mem_degreeLT]
    exact ⟨by simp, (hOq.degree_eq k).trans_lt (WithBot.coe_lt_coe.mpr hbound)⟩

/-- `curveOrthSubspace φ p q n ≤ polySubspace φ n`. -/
theorem curveOrthSubspace_le_polySubspace {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq) (n : ℕ) :
    curveOrthSubspace φ p q n ≤ polySubspace φ n := by
  rw [curveOrthSubspace_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact curveOrthBasis_mem_polySubspace hdeg hOp hOq n i

/-- **Theorem `thm:OPbasis` (`n = 0`)**: `V_0 = Π_0(γ)` and `dim V_0 = 1`. -/
theorem curveOrthSubspace_zero_eq {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq) :
    curveOrthSubspace φ p q 0 = polySubspace φ 0 ∧
      Module.finrank ℝ (curveOrthSubspace φ p q 0) = 1 := by
  have hlc : IsUnit φ.leadingCoeff :=
    (Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdeg)).isUnit
  have heq : curveOrthSubspace φ p q 0 = polySubspace φ 0 := by
    refine le_antisymm (curveOrthSubspace_le_polySubspace hdeg hOp hOq 0) fun f hf ↦ ?_
    have hmem := (mem_polySubspace_iff hdeg hlc 0 f).mp hf
    rw [xBound_zero, yBound_zero, mem_degreeLT, mem_degreeLT] at hmem
    have ho0 : oddPart φ f = 0 := by
      by_contra hne
      rw [degree_eq_natDegree hne] at hmem
      exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hmem.2)
    have he_deg : (evenPart φ f).natDegree ≤ 0 := by
      by_cases he0 : evenPart φ f = 0
      · simp [he0]
      · rw [degree_eq_natDegree he0] at hmem
        have hlt : (evenPart φ f).natDegree < 1 := WithBot.coe_lt_coe.mp hmem.1
        omega
    have hp0_deg : (p 0).natDegree = 0 := hOp.natDegree_eq 0
    have hp0_c : (p 0).coeff 0 ≠ 0 := by
      have h := hOp.leadingCoeff_ne_zero 0; rwa [leadingCoeff, hp0_deg] at h
    have h0 : curveOrthBasis φ p q 0 0 = algebraMap ℝ[X] (CoordinateRing φ) (p 0) :=
      curveOrthBasis_zero φ p q 0
    have hf_eq : f = ((evenPart φ f).coeff 0 / (p 0).coeff 0) • curveOrthBasis φ p q 0 0 := by
      have hp0_eq : p 0 = C ((p 0).coeff 0) := eq_C_of_natDegree_le_zero hp0_deg.le
      conv_lhs =>
        rw [← evenPart_add_oddPart_mul_y φ f, ho0, map_zero, zero_mul, add_zero,
          eq_C_of_natDegree_le_zero he_deg]
      rw [h0, ← algebraMap_C_mul_ob]
      nth_rw 2 [hp0_eq]
      rw [← C_mul, div_mul_cancel₀ _ hp0_c]
    rw [hf_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  exact ⟨heq, by rw [heq, finrank_polySubspace_zero hdeg]⟩

private lemma sum_fin_orthSpaceDim_two {α : Type*} [AddCommMonoid α]
    (g : Fin (orthSpaceDim 1) → α) :
    ∑ i : Fin (orthSpaceDim 1), g i = g 0 + g 1 := by
  change ∑ i : Fin 2, g (i.cast orthSpaceDim_one.symm) =
    g ((0 : Fin 2).cast orthSpaceDim_one.symm) + g ((1 : Fin 2).cast orthSpaceDim_one.symm)
  exact Fin.sum_univ_two (fun i : Fin 2 ↦ g (i.cast orthSpaceDim_one.symm))

/-- **Theorem `thm:OPbasis` (`n = 1`)**: `{Y_{1, 1}, Y_{1, 2}}` is linearly independent,
`V_1` is a direct complement of `Π_0(γ)` in `Π_1(γ)`, and `dim V_1 = 2`. -/
theorem isCompl_polySubspace_curveOrthSubspace_one {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq) :
    LinearIndependent ℝ (curveOrthBasis φ p q 1) ∧
      Disjoint (polySubspace φ 0) (curveOrthSubspace φ p q 1) ∧
      polySubspace φ 0 ⊔ curveOrthSubspace φ p q 1 = polySubspace φ 1 ∧
      Module.finrank ℝ (curveOrthSubspace φ p q 1) = 2 := by
  have hlc : IsUnit φ.leadingCoeff :=
    (Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdeg)).isUnit
  have hp1_deg : (p 1).natDegree = 1 := hOp.natDegree_eq 1
  have hp1_lc : (p 1).leadingCoeff ≠ 0 := hOp.leadingCoeff_ne_zero 1
  have hq0_deg : (q 0).natDegree = 0 := hOq.natDegree_eq 0
  have hq0_lc : (q 0).leadingCoeff ≠ 0 := hOq.leadingCoeff_ne_zero 0
  have hvan : ∀ (c₀ c₁ : ℝ) (g : CoordinateRing φ), g ∈ polySubspace φ 0 →
      c₀ • curveOrthBasis φ p q 1 0 + c₁ • curveOrthBasis φ p q 1 1 = g → c₀ = 0 ∧ c₁ = 0 := by
    intro c₀ c₁ g hg heq
    have hg' := (mem_polySubspace_iff hdeg hlc 0 g).mp hg
    rw [xBound_zero, yBound_zero, mem_degreeLT, mem_degreeLT] at hg'
    have hod := congrArg (oddPart φ) heq
    rw [map_add, oddPart_smul_real_ob, oddPart_smul_real_ob, curveOrthBasis_one_zero,
      curveOrthBasis_one_one, oddPart_algebraMap, oddPart_algebraMap_mul_y, mul_zero,
      zero_add] at hod
    have hod_zero : oddPart φ g = 0 := by
      by_contra hne; rw [degree_eq_natDegree hne] at hg'
      exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hg'.2)
    rw [hod_zero] at hod
    have hc₁ : c₁ = 0 := by
      have h0 := congrArg (fun r : ℝ[X] ↦ r.coeff 0) hod
      simp only [coeff_C_mul, coeff_zero] at h0
      have hq0_c : (q 0).coeff 0 ≠ 0 := by rwa [leadingCoeff, hq0_deg] at hq0_lc
      exact (mul_eq_zero.mp h0).resolve_right hq0_c
    have hev := congrArg (evenPart φ) heq
    rw [hc₁, zero_smul, add_zero, evenPart_smul_real_ob, curveOrthBasis_one_zero,
      evenPart_algebraMap] at hev
    have hc₀ : c₀ = 0 := by
      have h1 := congrArg (fun r : ℝ[X] ↦ r.coeff 1) hev
      simp only [coeff_C_mul] at h1
      have hg_c1 : (evenPart φ g).coeff 1 = 0 :=
        (degree_lt_iff_coeff_zero _ _).mp hg'.1 1 le_rfl
      rw [hg_c1, show (p 1).coeff 1 = (p 1).leadingCoeff by rw [leadingCoeff, hp1_deg]] at h1
      exact (mul_eq_zero.mp h1).resolve_right hp1_lc
    exact ⟨hc₀, hc₁⟩
  have hli : LinearIndependent ℝ (curveOrthBasis φ p q 1) :=
    Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      rw [sum_fin_orthSpaceDim_two] at hc
      obtain ⟨h0, h1⟩ := hvan (c 0) (c 1) 0 (zero_mem _) hc
      fin_cases i <;> assumption
  have hdisj : Disjoint (polySubspace φ 0) (curveOrthSubspace φ p q 1) :=
    Submodule.disjoint_def.mpr fun g hg0 hg1 ↦ by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hg1
      rw [sum_fin_orthSpaceDim_two] at hc
      obtain ⟨h0, h1⟩ := hvan (c 0) (c 1) g hg0 hc
      rw [← hc, h0, h1, zero_smul, zero_smul, add_zero]
  have hsup : polySubspace φ 0 ⊔ curveOrthSubspace φ p q 1 = polySubspace φ 1 := by
    refine le_antisymm (sup_le (polySubspace_mono φ zero_le_one)
      (curveOrthSubspace_le_polySubspace hdeg hOp hOq 1)) fun f hf ↦ ?_
    have hf' := (mem_polySubspace_iff hdeg hlc 1 f).mp hf
    rw [xBound_one, yBound_one, mem_degreeLT, mem_degreeLT] at hf'
    let c₀ : ℝ := (evenPart φ f).coeff 1 / (p 1).leadingCoeff
    let c₁ : ℝ := (oddPart φ f).coeff 0 / (q 0).leadingCoeff
    let g : CoordinateRing φ :=
      f - (c₀ • curveOrthBasis φ p q 1 0 + c₁ • curveOrthBasis φ p q 1 1)
    have hg_mem : g ∈ polySubspace φ 0 := by
      rw [mem_polySubspace_iff hdeg hlc 0 g, xBound_zero, yBound_zero, mem_degreeLT, mem_degreeLT]
      have hge : evenPart φ g = evenPart φ f - C c₀ * p 1 := by
        dsimp only [g]
        rw [map_sub, map_add, evenPart_smul_real_ob, evenPart_smul_real_ob,
          curveOrthBasis_one_zero, curveOrthBasis_one_one, evenPart_algebraMap,
          evenPart_algebraMap_mul_y, mul_zero, add_zero]
      have hgo : oddPart φ g = oddPart φ f - C c₁ * q 0 := by
        dsimp only [g]
        rw [map_sub, map_add, oddPart_smul_real_ob, oddPart_smul_real_ob,
          curveOrthBasis_one_zero, curveOrthBasis_one_one, oddPart_algebraMap,
          oddPart_algebraMap_mul_y, mul_zero, zero_add]
      refine ⟨?_, ?_⟩
      · rw [hge, degree_lt_iff_coeff_zero]; intro d hd
        simp only [coeff_sub, coeff_C_mul]
        rcases eq_or_lt_of_le hd with rfl | hgt
        · rw [show (p 1).coeff 1 = (p 1).leadingCoeff by rw [leadingCoeff, hp1_deg],
            div_mul_cancel₀ _ hp1_lc, sub_self]
        · rw [(degree_lt_iff_coeff_zero _ _).mp hf'.1 d (by omega),
            coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
      · rw [hgo, degree_lt_iff_coeff_zero]; intro d hd
        simp only [coeff_sub, coeff_C_mul]
        rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hpos_d
        · rw [show (q 0).coeff 0 = (q 0).leadingCoeff by rw [leadingCoeff, hq0_deg],
            div_mul_cancel₀ _ hq0_lc, sub_self]
        · rw [(degree_lt_iff_coeff_zero _ _).mp hf'.2 d (by omega),
            coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
    have hf_split : f = g + (c₀ • curveOrthBasis φ p q 1 0 + c₁ • curveOrthBasis φ p q 1 1) := by
      dsimp only [g]; abel
    rw [hf_split]
    exact Submodule.add_mem_sup hg_mem (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
  have hfin : Module.finrank ℝ (curveOrthSubspace φ p q 1) = 2 := by
    rw [curveOrthSubspace_def, finrank_span_eq_card hli, Fintype.card_fin, orthSpaceDim_one]
  exact ⟨hli, hdisj, hsup, hfin⟩

/-- **Theorem `thm:OPbasis` (`n ≥ 2`)**: for `2 ≤ n`, `curveOrthBasis φ p q n` is linearly
independent, `V_n` is a direct complement of `Π_{n-1}(γ)` in `Π_n(γ)`, and `dim V_n = 3`. -/
theorem isCompl_polySubspace_curveOrthSubspace {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    {n : ℕ} (hn : 2 ≤ n) :
    LinearIndependent ℝ (curveOrthBasis φ p q n) ∧
      Disjoint (polySubspace φ (n - 1)) (curveOrthSubspace φ p q n) ∧
      polySubspace φ (n - 1) ⊔ curveOrthSubspace φ p q n = polySubspace φ n ∧
      Module.finrank ℝ (curveOrthSubspace φ p q n) = 3 := by
  have hlc : IsUnit φ.leadingCoeff :=
    (Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdeg)).isUnit
  have hp_lc : ∀ k, IsUnit (p k).leadingCoeff :=
    fun k ↦ (hOp.leadingCoeff_ne_zero k).isUnit
  have hq_lc : ∀ k, IsUnit (q k).leadingCoeff :=
    fun k ↦ (hOq.leadingCoeff_ne_zero k).isUnit
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have h0 := isCompl_polySubspace_span_even_deg hdeg hlc hm
      (hOp.natDegree_eq (3 * m - 1)) (hp_lc (3 * m - 1))
      (hOq.natDegree_eq (3 * m - 2)) (hq_lc (3 * m - 2))
      (hOp.natDegree_eq (3 * m)) (hp_lc (3 * m))
    let w : Fin 3 → CoordinateRing φ :=
      ![algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m)),
        algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m - 1)),
        algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m - 2)) * y φ]
    have hperm : w =
        ![algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m - 1)),
          algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m - 2)) * y φ,
          algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m))] ∘ ![2, 0, 1] := by
      ext i; fin_cases i <;> rfl
    have hbij : Function.Bijective (![2, 0, 1] : Fin 3 → Fin 3) :=
      ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all,
       fun i ↦ by fin_cases i <;> [exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨0, rfl⟩]⟩
    have hw_li : LinearIndependent ℝ w := hperm ▸ h0.1.comp _ hbij.injective
    have hw_range : Set.range w = Set.range
        ![algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m - 1)),
          algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m - 2)) * y φ,
          algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m))] := by
      rw [hperm, Set.range_comp, hbij.surjective.range_eq, Set.image_univ]
    have hcast_eq : curveOrthBasis φ p q (2 * m) =
        w ∘ Fin.cast (orthSpaceDim_of_two_le (by omega)) := curveOrthBasis_even φ p q hm
    have hcast_bij : Function.Bijective
        (Fin.cast (orthSpaceDim_of_two_le (by omega) : orthSpaceDim (2 * m) = 3)) :=
      ⟨fun _ _ hab ↦ Fin.ext (congrArg (fun x : Fin 3 ↦ x.val) hab),
       fun b : Fin 3 ↦ ⟨b.cast (orthSpaceDim_of_two_le (by omega)).symm, Fin.ext rfl⟩⟩
    have hli : LinearIndependent ℝ (curveOrthBasis φ p q (2 * m)) :=
      hcast_eq ▸ hw_li.comp _ hcast_bij.injective
    have hrange_eq : Set.range (curveOrthBasis φ p q (2 * m)) = Set.range w := by
      rw [hcast_eq, Set.range_comp, hcast_bij.surjective.range_eq, Set.image_univ]
    have hdisj : Disjoint (polySubspace φ (2 * m - 1)) (curveOrthSubspace φ p q (2 * m)) := by
      rw [curveOrthSubspace_def, hrange_eq, hw_range]; exact h0.2.1
    have hsup : polySubspace φ (2 * m - 1) ⊔ curveOrthSubspace φ p q (2 * m) =
        polySubspace φ (2 * m) := by
      rw [curveOrthSubspace_def, hrange_eq, hw_range]; exact h0.2.2
    exact ⟨hli, hdisj, hsup, finrank_eq_of_isCompl_polySubspace hdeg (by omega) hdisj hsup⟩
  · have hm : 1 ≤ m := by omega
    have h0 := isCompl_polySubspace_span_odd_deg hdeg hlc hm
      (hOq.natDegree_eq (3 * m - 1)) (hq_lc (3 * m - 1))
      (hOq.natDegree_eq (3 * m)) (hq_lc (3 * m))
      (hOp.natDegree_eq (3 * m + 1)) (hp_lc (3 * m + 1))
    let w : Fin 3 → CoordinateRing φ :=
      ![algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m + 1)),
        algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m)) * y φ,
        algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m - 1)) * y φ]
    have hperm : w =
        ![algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m - 1)) * y φ,
          algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m)) * y φ,
          algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m + 1))] ∘ ![2, 1, 0] := by
      ext i; fin_cases i <;> rfl
    have hbij : Function.Bijective (![2, 1, 0] : Fin 3 → Fin 3) :=
      ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all,
       fun i ↦ by fin_cases i <;> [exact ⟨2, rfl⟩; exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]⟩
    have hw_li : LinearIndependent ℝ w := hperm ▸ h0.1.comp _ hbij.injective
    have hw_range : Set.range w = Set.range
        ![algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m - 1)) * y φ,
          algebraMap ℝ[X] (CoordinateRing φ) (q (3 * m)) * y φ,
          algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m + 1))] := by
      rw [hperm, Set.range_comp, hbij.surjective.range_eq, Set.image_univ]
    have hcast_eq : curveOrthBasis φ p q (2 * m + 1) =
        w ∘ Fin.cast (orthSpaceDim_of_two_le (by omega)) := curveOrthBasis_odd φ p q hm
    have hcast_bij : Function.Bijective
        (Fin.cast (orthSpaceDim_of_two_le (by omega) : orthSpaceDim (2 * m + 1) = 3)) :=
      ⟨fun _ _ hab ↦ Fin.ext (congrArg (fun x : Fin 3 ↦ x.val) hab),
       fun b : Fin 3 ↦ ⟨b.cast (orthSpaceDim_of_two_le (by omega)).symm, Fin.ext rfl⟩⟩
    have hli : LinearIndependent ℝ (curveOrthBasis φ p q (2 * m + 1)) :=
      hcast_eq ▸ hw_li.comp _ hcast_bij.injective
    have hrange_eq : Set.range (curveOrthBasis φ p q (2 * m + 1)) = Set.range w := by
      rw [hcast_eq, Set.range_comp, hcast_bij.surjective.range_eq, Set.image_univ]
    have hdisj : Disjoint (polySubspace φ (2 * m)) (curveOrthSubspace φ p q (2 * m + 1)) := by
      rw [curveOrthSubspace_def, hrange_eq, hw_range]
      exact h0.2.1
    have hsup : polySubspace φ (2 * m) ⊔ curveOrthSubspace φ p q (2 * m + 1) =
        polySubspace φ (2 * m + 1) := by
      rw [curveOrthSubspace_def, hrange_eq, hw_range]
      exact h0.2.2
    have hfin : Module.finrank ℝ (curveOrthSubspace φ p q (2 * m + 1)) = 3 := by
      rw [curveOrthSubspace_def, finrank_span_eq_card hli, Fintype.card_fin,
        orthSpaceDim_of_two_le (by omega)]
    exact ⟨hli, hdisj, hsup, hfin⟩

/-- `polySubspace φ n` is spanned by `{Y_{k, i} | k ≤ n}`. -/
theorem polySubspace_eq_span_curveOrthBasis {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq) (n : ℕ) :
    polySubspace φ n =
      Submodule.span ℝ
        {z | ∃ k ≤ n, ∃ i : Fin (orthSpaceDim k), z = curveOrthBasis φ p q k i} := by
  induction n with
  | zero =>
    rw [← (curveOrthSubspace_zero_eq hdeg hOp hOq).1, curveOrthSubspace_def]
    refine congrArg (Submodule.span ℝ) (Set.ext fun z ↦ ?_)
    simp only [Set.mem_range, Set.mem_ofPred_eq, Nat.le_zero]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨0, rfl, i, hi.symm⟩, fun ⟨k, hk, i, hi⟩ ↦ by subst hk; exact ⟨i, hi.symm⟩⟩
  | succ n ih =>
    have hstep : polySubspace φ n ⊔ curveOrthSubspace φ p q (n + 1) = polySubspace φ (n + 1) := by
      rcases n with _ | n
      · exact (isCompl_polySubspace_curveOrthSubspace_one hdeg hOp hOq).2.2.1
      · exact (isCompl_polySubspace_curveOrthSubspace hdeg hOp hOq (n := n + 1 + 1)
          (by omega)).2.2.1
    rw [← hstep, ih, curveOrthSubspace_def, ← Submodule.span_union]
    refine congrArg (Submodule.span ℝ) (Set.ext fun z ↦ ?_)
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_range, Nat.le_succ_iff]
    constructor
    · rintro (⟨k, hk, i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨k, Or.inl hk, i, rfl⟩
      · exact ⟨n + 1, Or.inr rfl, i, rfl⟩
    · rintro ⟨k, hk | rfl, i, rfl⟩
      · exact Or.inl ⟨k, hk, i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩

/-- Decomposition `Π_n(γ) = ⨁_{k=0}^n V_k`. -/
theorem mem_polySubspace_iff_mem_iSup_curveOrthSubspace {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq) (n : ℕ) :
    polySubspace φ n = ⨆ k ∈ Finset.range (n + 1), curveOrthSubspace φ p q k := by
  induction n with
  | zero =>
    rw [Finset.range_one, Finset.iSup_singleton, (curveOrthSubspace_zero_eq hdeg hOp hOq).1]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.iSup_insert, sup_comm, ← ih]
    rcases n with _ | n
    · exact (isCompl_polySubspace_curveOrthSubspace_one hdeg hOp hOq).2.2.1.symm
    · exact (isCompl_polySubspace_curveOrthSubspace hdeg hOp hOq (n := n + 1 + 1)
        (by omega)).2.2.1.symm

/-- Orthogonality of `V_n` (`curveOrthSubspace φ p q n`) to `Π_m(γ)` whenever `m < n`. -/
theorem curveInner_eq_zero_of_mem_polySubspace_of_mem_curveOrthSubspace {φ : ℝ[X]}
    (hdeg : φ.natDegree = 3) {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {m n : ℕ} (hmn : m < n)
    {g f : CoordinateRing φ} (hg : g ∈ polySubspace φ m) (hf : f ∈ curveOrthSubspace φ p q n) :
    curveInner φ μ g f = 0 := by
  have horth_basis : ∀ (k : ℕ) (hk : k ≤ m) (j : Fin (orthSpaceDim k)),
      curveInner φ μ (curveOrthBasis φ p q k j) f = 0 := by
    intro k hk j
    rw [curveOrthSubspace_def] at hf
    induction hf using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨i, rfl⟩ := hz
      have hne : ¬ (k = n ∧ (j : ℕ) = (i : ℕ)) := fun h ↦ by omega
      rw [curveInner_curveOrthBasis_eq hOp hOq hsupp k n j i]
      simp only [hne, ↓reduceIte]
    | zero => simp
    | add u v _ _ hu hv => rw [curveInner_add_right hOp.hasFiniteMoments hsupp, hu, hv, add_zero]
    | smul c u _ hu => rw [curveInner_smul_right, hu, mul_zero]
  rw [polySubspace_eq_span_curveOrthBasis hdeg hOp hOq m] at hg
  induction hg using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨k, hk, j, rfl⟩ := hz
    exact horth_basis k hk j
  | zero => simp
  | add a b _ _ ha hb => rw [curveInner_add_left hOp.hasFiniteMoments hsupp, ha, hb, add_zero]
  | smul c a _ ha => rw [curveInner_smul_left, ha, mul_zero]

/-- Explicit orthogonal basis expansion of any `f ∈ polySubspace φ n`. -/
theorem eq_sum_curveOrthBasis_of_mem_polySubspace {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {n : ℕ} {f : CoordinateRing φ}
    (hf : f ∈ polySubspace φ n) :
    f = ∑ k ∈ Finset.range (n + 1), ∑ i : Fin (orthSpaceDim k),
      (curveInner φ μ f (curveOrthBasis φ p q k i) / curveOrthNormSq hp hq k i) •
        curveOrthBasis φ p q k i := by
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  let P : CoordinateRing φ := ∑ k ∈ Finset.range (n + 1), ∑ i : Fin (orthSpaceDim k),
    (curveInner φ μ f (curveOrthBasis φ p q k i) / curveOrthNormSq hp hq k i) •
      curveOrthBasis φ p q k i
  have hP_mem : P ∈ polySubspace φ n := by
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    exact polySubspace_mono φ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      (curveOrthBasis_mem_polySubspace hdeg hOp hOq k i)
  have horth_basis : ∀ (k' : ℕ) (hk' : k' ∈ Finset.range (n + 1))
      (i' : Fin (orthSpaceDim k')), curveInner φ μ (f - P) (curveOrthBasis φ p q k' i') = 0 := by
    intro k' hk' i'
    rw [curveInner_sub_left hOp.hasFiniteMoments hsupp,
      curveInner_sum_left hOp.hasFiniteMoments hsupp]
    have hsum : ∑ k ∈ Finset.range (n + 1),
        curveInner φ μ (∑ i : Fin (orthSpaceDim k),
          (curveInner φ μ f (curveOrthBasis φ p q k i) / curveOrthNormSq hp hq k i) •
            curveOrthBasis φ p q k i) (curveOrthBasis φ p q k' i') =
        curveInner φ μ f (curveOrthBasis φ p q k' i') := by
      rw [Finset.sum_eq_single k' (fun k _ hkk' ↦ by
          rw [curveInner_sum_left hOp.hasFiniteMoments hsupp]
          exact Finset.sum_eq_zero fun i _ ↦ by
            have hne : ¬ (k = k' ∧ (i : ℕ) = (i' : ℕ)) := fun h ↦ hkk' h.1
            rw [curveInner_smul_left, curveInner_curveOrthBasis_eq hOp hOq hsupp k k' i i']
            simp only [hne, ↓reduceIte, mul_zero])
        (fun hnot ↦ absurd hk' hnot)]
      rw [curveInner_sum_left hOp.hasFiniteMoments hsupp,
        Finset.sum_eq_single i' (fun i _ hii' ↦ by
          have hne : ¬ (k' = k' ∧ (i : ℕ) = (i' : ℕ)) := fun h ↦ hii' (Fin.ext h.2)
          rw [curveInner_smul_left, curveInner_curveOrthBasis_eq hOp hOq hsupp k' k' i i',
            ite_eq_right hne, mul_zero])
        (fun hnot ↦ absurd (Finset.mem_univ i') hnot)]
      rw [curveInner_smul_left, curveInner_curveOrthBasis_eq hOp hOq hsupp k' k' i' i',
        ite_eq_left ⟨rfl, rfl⟩]
      exact div_mul_cancel₀ _ (curveOrthNormSq_ne_zero hOp hOq k' i')
    rw [hsum, sub_self]
  have horth_sub : ∀ g ∈ polySubspace φ n, curveInner φ μ (f - P) g = 0 := by
    intro g hg
    rw [polySubspace_eq_span_curveOrthBasis hdeg hOp hOq n] at hg
    induction hg using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨k, hk, i', rfl⟩ := hz
      exact horth_basis k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) i'
    | zero => simp
    | add a b _ _ ha hb => rw [curveInner_add_right hOp.hasFiniteMoments hsupp, ha, hb, add_zero]
    | smul c a _ ha => rw [curveInner_smul_right, ha, mul_zero]
  by_contra hne
  have hdiff_ne : f - P ≠ 0 := sub_ne_zero.mpr hne
  have hpos := curveInner_self_pos hφ_ne hOp.hasFiniteMoments hsupp
    (fun _ hq ↦ hOp.integral_sq_pos hq) hdiff_ne
  linarith [horth_sub (f - P) (Submodule.sub_mem _ hf hP_mem)]

end OrthogonalBasisConstruction

end Papers.arxiv_2011_10884
