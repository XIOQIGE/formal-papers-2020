module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Kalpa Madhawa, "Octonionic Quadratic
   Equations", arXiv:2012.15746 (v1), https://arxiv.org/abs/2012.15746. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Real Cubic and Coupled Algebraic Systems for Octonionic Quadratics

This module formalizes the preliminary real algebraic results for solving monic left octonionic
quadratic equations:
1. Existence and uniqueness of a positive real root for the depressed resolvent cubic
   $y^3 + 2By^2 + (B^2 - 4E)y - D^2 = 0$ when $D \neq 0$ and $B < 0 \implies B^2 < 4E$.
2. Complete characterization, cardinality bound ($\le 2$), and existence of solutions $(T, N)$
   with $T \in \mathbb{R}$ and $N \ge 0$ to the coupled real system
   $N^2 - (B + T^2)N + E = 0$ and $T^3 + (B - 2N)T + D = 0$ when $E \ge 0$ and
   $B < 0 \implies B^2 < 4E$.

## Main declarations
- `Papers.arxiv_2012_15746.cubicPolyVal`: evaluation of the depressed resolvent cubic polynomial.
- `Papers.arxiv_2012_15746.lemma_2_1`: existence and uniqueness of a positive real root of the
  resolvent cubic.
- `Papers.arxiv_2012_15746.uniquePosCubicRoot`: the unique positive root of the resolvent cubic.
- `Papers.arxiv_2012_15746.IsRealSystemSol`: predicate for a real solution $(T, N)$ with
  $N \ge 0$ to the coupled system.
- `Papers.arxiv_2012_15746.realSystemFormulaSol`: three-branch closed-form characterization of
  solutions $(T, N)$.
- `Papers.arxiv_2012_15746.lemma_2_2_iff`: equivalence between `IsRealSystemSol` and
  `realSystemFormulaSol`.
- `Papers.arxiv_2012_15746.lemma_2_2_at_most_two`: finiteness and cardinality bound ($\le 2$) on
  the solution set.
- `Papers.arxiv_2012_15746.lemma_2_2_exists`: existence of at least one real solution with
  $N \ge 0$.

## Source correspondence
- `main.tex` (`arXiv:2012.15746v1`), Section 2:
  - `\label{prop:1}` -> `lemma_2_1`
  - `\label{prop:2}` -> `lemma_2_2_iff`, `lemma_2_2_at_most_two`, `lemma_2_2_exists`

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2012_15746

/-- Evaluation of the depressed resolvent cubic polynomial
$y^3 + 2By^2 + (B^2 - 4E)y - D^2$ at a real number $y$. -/
def cubicPolyVal (B E D y : ℝ) : ℝ :=
  y ^ 3 + 2 * B * y ^ 2 + (B ^ 2 - 4 * E) * y - D ^ 2

/-- Unfolding identity for `cubicPolyVal`. -/
theorem cubicPolyVal_def (B E D y : ℝ) :
    cubicPolyVal B E D y = y ^ 3 + 2 * B * y ^ 2 + (B ^ 2 - 4 * E) * y - D ^ 2 :=
  rfl

/-- Simplification rule expanding `cubicPolyVal`. -/
@[simp]
theorem cubicPolyVal_apply (B E D y : ℝ) :
    cubicPolyVal B E D y = y ^ 3 + 2 * B * y ^ 2 + (B ^ 2 - 4 * E) * y - D ^ 2 :=
  rfl

/-- Under $D \neq 0$ and $B < 0 \implies B^2 < 4E$, the resolvent cubic
$y^3 + 2By^2 + (B^2 - 4E)y - D^2 = 0$ has a unique positive real root. -/
theorem lemma_2_1 {B E D : ℝ} (hD : D ≠ 0) (hBE : B < 0 → B ^ 2 < 4 * E) :
    ∃! y : ℝ, 0 < y ∧ cubicPolyVal B E D y = 0 := by
  have hex : ∃ y : ℝ, 0 < y ∧ cubicPolyVal B E D y = 0 := by
    let R : ℝ := 1 + 2 * |B| + |B ^ 2 - 4 * E| + D ^ 2
    have hB_abs : 0 ≤ |B| := abs_nonneg B
    have hBE_abs : 0 ≤ |B ^ 2 - 4 * E| := abs_nonneg (B ^ 2 - 4 * E)
    have hD_sq : 0 ≤ D ^ 2 := sq_nonneg D
    have hR1 : 1 ≤ R := by linarith
    have hR0 : 0 ≤ R := by linarith
    have hf0 : cubicPolyVal B E D 0 < 0 := by
      simp only [cubicPolyVal_apply]
      have hD2 : 0 < D ^ 2 := sq_pos_of_ne_zero hD
      linarith
    have hfR : 0 < cubicPolyVal B E D R := by
      simp only [cubicPolyVal_apply]
      have h1 : 0 ≤ (|B| + B) * R ^ 2 :=
        mul_nonneg (by linarith [neg_abs_le B]) (sq_nonneg R)
      have h2 : |B ^ 2 - 4 * E| * R ≤ |B ^ 2 - 4 * E| * R ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hBE_abs
      have h3 : 0 ≤ (|B ^ 2 - 4 * E| + (B ^ 2 - 4 * E)) * R :=
        mul_nonneg (by linarith [neg_abs_le (B ^ 2 - 4 * E)]) hR0
      have h4 : D ^ 2 ≤ D ^ 2 * R ^ 2 :=
        le_mul_of_one_le_right hD_sq (by nlinarith)
      have hR_cub :
          R ^ 3 = R ^ 2 + 2 * |B| * R ^ 2 + |B ^ 2 - 4 * E| * R ^ 2 + D ^ 2 * R ^ 2 := by
        ring
      nlinarith
    have hcont : Continuous (fun y ↦ cubicPolyVal B E D y) := by
      simp only [cubicPolyVal_apply]
      fun_prop
    obtain ⟨y, hy_mem, hy_eq⟩ :=
      intermediate_value_Icc hR0 hcont.continuousOn ⟨le_of_lt hf0, le_of_lt hfR⟩
    refine ⟨y, lt_of_le_of_ne hy_mem.1 (fun hy0 ↦ ?_), hy_eq⟩
    rw [← hy0] at hy_eq
    linarith
  obtain ⟨y₁, hy₁_pos, hy₁_eq⟩ := hex
  refine ⟨y₁, ⟨hy₁_pos, hy₁_eq⟩, fun y₂ ⟨hy₂_pos, hy₂_eq⟩ ↦ ?_⟩
  have hD2 : 0 < D ^ 2 := sq_pos_of_ne_zero hD
  have hquad : 0 < (y₁ + B) ^ 2 - 4 * E := by
    have hmul : y₁ * ((y₁ + B) ^ 2 - 4 * E) = D ^ 2 := by
      simp only [cubicPolyVal_apply] at hy₁_eq
      linarith
    by_contra! hle
    have hnonpos : y₁ * ((y₁ + B) ^ 2 - 4 * E) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hy₁_pos) hle
    linarith
  have hlin : 0 < y₁ + 2 * B := by
    by_cases hB : B < 0
    · have hlt : B ^ 2 < (y₁ + B) ^ 2 := by linarith [hBE hB]
      have hmul : 0 < y₁ * (y₁ + 2 * B) := by nlinarith
      by_contra! hle
      have hnonpos : y₁ * (y₁ + 2 * B) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hy₁_pos) hle
      linarith
    · push Not at hB
      linarith
  have hdiff :
      cubicPolyVal B E D y₂ - cubicPolyVal B E D y₁ =
        (y₂ - y₁) * (y₂ ^ 2 + (y₁ + 2 * B) * y₂ + ((y₁ + B) ^ 2 - 4 * E)) := by
    simp only [cubicPolyVal_apply]
    ring
  have hfac_pos : 0 < y₂ ^ 2 + (y₁ + 2 * B) * y₂ + ((y₁ + B) ^ 2 - 4 * E) := by
    have hy₂_sq : 0 ≤ y₂ ^ 2 := sq_nonneg y₂
    have hmid : 0 < (y₁ + 2 * B) * y₂ := mul_pos hlin hy₂_pos
    linarith
  have hprod_zero :
      (y₂ - y₁) * (y₂ ^ 2 + (y₁ + 2 * B) * y₂ + ((y₁ + B) ^ 2 - 4 * E)) = 0 := by
    linarith
  rcases mul_eq_zero.mp hprod_zero with hsub | hfac_zero
  · linarith
  · linarith

/-- The unique positive real root of the depressed resolvent cubic
$y^3 + 2By^2 + (B^2 - 4E)y - D^2 = 0$. -/
noncomputable def uniquePosCubicRoot (B E D : ℝ) : ℝ :=
  Classical.epsilon (fun y ↦ 0 < y ∧ cubicPolyVal B E D y = 0)

/-- Unfolding identity for `uniquePosCubicRoot`. -/
theorem uniquePosCubicRoot_def (B E D : ℝ) :
    uniquePosCubicRoot B E D =
      Classical.epsilon (fun y ↦ 0 < y ∧ cubicPolyVal B E D y = 0) :=
  rfl

/-- Positivity of `uniquePosCubicRoot` under $D \neq 0$ and $B < 0 \implies B^2 < 4E$. -/
theorem uniquePosCubicRoot_pos {B E D : ℝ} (hD : D ≠ 0)
    (hBE : B < 0 → B ^ 2 < 4 * E) :
    0 < uniquePosCubicRoot B E D := by
  obtain ⟨y, hy, _⟩ := lemma_2_1 hD hBE
  exact (Classical.epsilon_spec (p := fun y ↦ 0 < y ∧ cubicPolyVal B E D y = 0) ⟨y, hy⟩).1

/-- Root property of `uniquePosCubicRoot` under $D \neq 0$ and $B < 0 \implies B^2 < 4E$. -/
theorem cubicPolyVal_uniquePosCubicRoot {B E D : ℝ} (hD : D ≠ 0)
    (hBE : B < 0 → B ^ 2 < 4 * E) :
    cubicPolyVal B E D (uniquePosCubicRoot B E D) = 0 := by
  obtain ⟨y, hy, _⟩ := lemma_2_1 hD hBE
  exact (Classical.epsilon_spec (p := fun y ↦ 0 < y ∧ cubicPolyVal B E D y = 0) ⟨y, hy⟩).2

/-- Uniqueness characterization of `uniquePosCubicRoot`: any positive root of the resolvent
cubic equals `uniquePosCubicRoot B E D`. -/
theorem eq_uniquePosCubicRoot {B E D y : ℝ} (hD : D ≠ 0)
    (hBE : B < 0 → B ^ 2 < 4 * E) (hy_pos : 0 < y)
    (hy_root : cubicPolyVal B E D y = 0) :
    y = uniquePosCubicRoot B E D :=
  (lemma_2_1 hD hBE).unique ⟨hy_pos, hy_root⟩
    ⟨uniquePosCubicRoot_pos hD hBE, cubicPolyVal_uniquePosCubicRoot hD hBE⟩

/-- Predicate expressing that $(T, N) \in \mathbb{R}^2$ with $N \ge 0$ solves the coupled
real algebraic system $N^2 - (B + T^2)N + E = 0$ and $T^3 + (B - 2N)T + D = 0$. -/
def IsRealSystemSol (B E D T N : ℝ) : Prop :=
  0 ≤ N ∧ N ^ 2 - (B + T ^ 2) * N + E = 0 ∧ T ^ 3 + (B - 2 * N) * T + D = 0

/-- Unfolding equivalence for `IsRealSystemSol`. -/
theorem isRealSystemSol_def (B E D T N : ℝ) :
    IsRealSystemSol B E D T N ↔
      0 ≤ N ∧ N ^ 2 - (B + T ^ 2) * N + E = 0 ∧ T ^ 3 + (B - 2 * N) * T + D = 0 :=
  Iff.rfl

/-- Simplification equivalence for `IsRealSystemSol`. -/
@[simp, grind =]
theorem isRealSystemSol_iff (B E D T N : ℝ) :
    IsRealSystemSol B E D T N ↔
      0 ≤ N ∧ N ^ 2 - (B + T ^ 2) * N + E = 0 ∧ T ^ 3 + (B - 2 * N) * T + D = 0 :=
  Iff.rfl

/-- Three-branch closed-form characterization of solutions $(T, N)$ to the coupled real
system for parameters $(B, E, D)$. -/
def realSystemFormulaSol (B E D T N : ℝ) : Prop :=
  (D = 0 ∧ B ^ 2 ≥ 4 * E ∧ T = 0 ∧
    (N = (B + √(B ^ 2 - 4 * E)) / 2 ∨ N = (B - √(B ^ 2 - 4 * E)) / 2)) ∨
  (D = 0 ∧ B ^ 2 < 4 * E ∧
    (T = √(2 * √E - B) ∨ T = -√(2 * √E - B)) ∧ N = √E) ∨
  (D ≠ 0 ∧
    (T = √(uniquePosCubicRoot B E D) ∨ T = -√(uniquePosCubicRoot B E D)) ∧
    N = (T ^ 3 + B * T + D) / (2 * T))

/-- Unfolding equivalence for `realSystemFormulaSol`. -/
theorem realSystemFormulaSol_def (B E D T N : ℝ) :
    realSystemFormulaSol B E D T N ↔
      (D = 0 ∧ B ^ 2 ≥ 4 * E ∧ T = 0 ∧
        (N = (B + √(B ^ 2 - 4 * E)) / 2 ∨ N = (B - √(B ^ 2 - 4 * E)) / 2)) ∨
      (D = 0 ∧ B ^ 2 < 4 * E ∧
        (T = √(2 * √E - B) ∨ T = -√(2 * √E - B)) ∧ N = √E) ∨
      (D ≠ 0 ∧
        (T = √(uniquePosCubicRoot B E D) ∨ T = -√(uniquePosCubicRoot B E D)) ∧
        N = (T ^ 3 + B * T + D) / (2 * T)) :=
  Iff.rfl

private lemma realSystemSol_iff_case1 {B E D : ℝ} (hE : 0 ≤ E)
    (hBE : B < 0 → B ^ 2 < 4 * E) (hD : D = 0) (hdisc : 4 * E ≤ B ^ 2) (T N : ℝ) :
    IsRealSystemSol B E D T N ↔
      T = 0 ∧ (N = (B + √(B ^ 2 - 4 * E)) / 2 ∨ N = (B - √(B ^ 2 - 4 * E)) / 2) := by
  have hB_nonneg : 0 ≤ B := by
    by_contra! hB
    linarith [hBE hB]
  have hs_sq : √(B ^ 2 - 4 * E) ^ 2 = B ^ 2 - 4 * E := Real.sq_sqrt (by linarith)
  have hs_nonneg : 0 ≤ √(B ^ 2 - 4 * E) := Real.sqrt_nonneg _
  constructor
  · rintro ⟨hN, eq1, eq2⟩
    have hT : T = 0 := by
      by_contra hT
      have hfac : T * (T ^ 2 + B - 2 * N) = 0 := by
        calc
          T * (T ^ 2 + B - 2 * N) = T ^ 3 + (B - 2 * N) * T + D := by rw [hD]; ring
          _ = 0 := eq2
      have h2N : B + T ^ 2 = 2 * N := by
        rcases mul_eq_zero.mp hfac with rfl | h
        · exact absurd rfl hT
        · linarith
      have hNE : N ^ 2 = E := by
        rw [h2N] at eq1
        linarith
      have hN_eq : N = √E := by
        rw [← Real.sqrt_sq hN, hNE]
      have hT2_pos : 0 < T ^ 2 := sq_pos_of_ne_zero hT
      have hB_lt : B < 2 * √E := by linarith
      have hE_sq : √E ^ 2 = E := Real.sq_sqrt hE
      have hB2_lt : B ^ 2 < 4 * E := by nlinarith
      linarith
    rcases hT with rfl
    have hprod :
        (2 * N - B - √(B ^ 2 - 4 * E)) * (2 * N - B + √(B ^ 2 - 4 * E)) = 0 := by
      calc
        (2 * N - B - √(B ^ 2 - 4 * E)) * (2 * N - B + √(B ^ 2 - 4 * E))
            = 4 * (N ^ 2 - (B + 0 ^ 2) * N + E) - (√(B ^ 2 - 4 * E) ^ 2 - (B ^ 2 - 4 * E)) := by
          ring
        _ = 0 := by rw [eq1, hs_sq]; ring
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact ⟨rfl, Or.inl (by linarith)⟩
    · exact ⟨rfl, Or.inr (by linarith)⟩
  · rintro ⟨rfl, hN_or⟩
    have hs_le : √(B ^ 2 - 4 * E) ≤ B := by
      by_contra! hlt
      nlinarith
    rcases hN_or with rfl | rfl
    · refine ⟨by linarith, ?_, by rw [hD]; ring⟩
      calc
        ((B + √(B ^ 2 - 4 * E)) / 2) ^ 2 -
            (B + 0 ^ 2) * ((B + √(B ^ 2 - 4 * E)) / 2) + E
            = (√(B ^ 2 - 4 * E) ^ 2 - (B ^ 2 - 4 * E)) / 4 := by ring
        _ = 0 := by rw [hs_sq, sub_self, zero_div]
    · refine ⟨by linarith, ?_, by rw [hD]; ring⟩
      calc
        ((B - √(B ^ 2 - 4 * E)) / 2) ^ 2 -
            (B + 0 ^ 2) * ((B - √(B ^ 2 - 4 * E)) / 2) + E
            = (√(B ^ 2 - 4 * E) ^ 2 - (B ^ 2 - 4 * E)) / 4 := by ring
        _ = 0 := by rw [hs_sq, sub_self, zero_div]

private lemma realSystemSol_iff_case2 {B E D : ℝ} (hE : 0 ≤ E)
    (hD : D = 0) (hdisc : B ^ 2 < 4 * E) (T N : ℝ) :
    IsRealSystemSol B E D T N ↔
      (T = √(2 * √E - B) ∨ T = -√(2 * √E - B)) ∧ N = √E := by
  have hE_sq : √E ^ 2 = E := Real.sq_sqrt hE
  have hE_nonneg : 0 ≤ √E := Real.sqrt_nonneg E
  have hrad_pos : 0 < 2 * √E - B := by
    by_cases hB : B < 0
    · linarith
    · push Not at hB
      by_contra! hle
      nlinarith
  have ht_sq : √(2 * √E - B) ^ 2 = 2 * √E - B := Real.sq_sqrt (le_of_lt hrad_pos)
  constructor
  · rintro ⟨hN, eq1, eq2⟩
    have hT : T ≠ 0 := by
      rintro rfl
      have hpos : 0 < (2 * N - B) ^ 2 + (4 * E - B ^ 2) := by
        nlinarith [sq_nonneg (2 * N - B)]
      have hzero :
          (2 * N - B) ^ 2 + (4 * E - B ^ 2) = 4 * (N ^ 2 - (B + 0 ^ 2) * N + E) := by
        ring
      linarith
    have hfac : T * (T ^ 2 + B - 2 * N) = 0 := by
      calc
        T * (T ^ 2 + B - 2 * N) = T ^ 3 + (B - 2 * N) * T + D := by rw [hD]; ring
        _ = 0 := eq2
    have h2N : B + T ^ 2 = 2 * N := by
      rcases mul_eq_zero.mp hfac with rfl | h
      · exact absurd rfl hT
      · linarith
    have hNE : N ^ 2 = E := by
      rw [h2N] at eq1
      linarith
    have hN_eq : N = √E := by
      rw [← Real.sqrt_sq hN, hNE]
    have hT_prod : (T - √(2 * √E - B)) * (T + √(2 * √E - B)) = 0 := by
      calc
        (T - √(2 * √E - B)) * (T + √(2 * √E - B))
            = (B + T ^ 2 - 2 * N) + 2 * (N - √E) - (√(2 * √E - B) ^ 2 - (2 * √E - B)) := by
          ring
        _ = 0 := by rw [h2N, hN_eq, ht_sq]; ring
    rcases mul_eq_zero.mp hT_prod with h1 | h2
    · exact ⟨Or.inl (by linarith), hN_eq⟩
    · exact ⟨Or.inr (by linarith), hN_eq⟩
  · rintro ⟨hT_or, rfl⟩
    have hT_sq : T ^ 2 = 2 * √E - B := by
      rcases hT_or with rfl | rfl
      · exact ht_sq
      · rw [neg_sq, ht_sq]
    refine ⟨hE_nonneg, ?_, ?_⟩
    · calc
        √E ^ 2 - (B + T ^ 2) * √E + E
            = (E - √E ^ 2) - (T ^ 2 - (2 * √E - B)) * √E := by ring
        _ = 0 := by rw [hE_sq, hT_sq, sub_self, sub_self, zero_mul, sub_zero]
    · calc
        T ^ 3 + (B - 2 * √E) * T + D
            = T * (T ^ 2 - (2 * √E - B)) + D := by ring
        _ = 0 := by rw [hT_sq, hD, sub_self, mul_zero, add_zero]

private lemma realSystemSol_iff_case3 {B E D : ℝ} (hE : 0 ≤ E)
    (hBE : B < 0 → B ^ 2 < 4 * E) (hD : D ≠ 0) (T N : ℝ) :
    IsRealSystemSol B E D T N ↔
      (T = √(uniquePosCubicRoot B E D) ∨ T = -√(uniquePosCubicRoot B E D)) ∧
        N = (T ^ 3 + B * T + D) / (2 * T) := by
  let z := uniquePosCubicRoot B E D
  have hz_pos : 0 < z := uniquePosCubicRoot_pos hD hBE
  have hz_root : cubicPolyVal B E D z = 0 := cubicPolyVal_uniquePosCubicRoot hD hBE
  have ht_sq : √z ^ 2 = z := Real.sq_sqrt (le_of_lt hz_pos)
  constructor
  · rintro ⟨_, eq1, eq2⟩
    have hT : T ≠ 0 := by
      rintro rfl
      apply hD
      linear_combination eq2
    have h2NT : 2 * N * T = T ^ 3 + B * T + D := by linarith
    have hN_eq : N = (T ^ 3 + B * T + D) / (2 * T) :=
      eq_div_of_mul_eq (by positivity) (by linarith : N * (2 * T) = T ^ 3 + B * T + D)
    have hpoly : cubicPolyVal B E D (T ^ 2) = 0 := by
      have h1 : (2 * N * T) ^ 2 - 2 * T * (B + T ^ 2) * (2 * N * T) + 4 * T ^ 2 * E = 0 := by
        calc
          (2 * N * T) ^ 2 - 2 * T * (B + T ^ 2) * (2 * N * T) + 4 * T ^ 2 * E
              = 4 * T ^ 2 * (N ^ 2 - (B + T ^ 2) * N + E) := by ring
          _ = 0 := by rw [eq1]; ring
      rw [h2NT] at h1
      simp only [cubicPolyVal_apply]
      linarith
    have hT2_eq : T ^ 2 = z := eq_uniquePosCubicRoot hD hBE (sq_pos_of_ne_zero hT) hpoly
    have hT_prod : (T - √z) * (T + √z) = 0 := by
      calc
        (T - √z) * (T + √z) = (T ^ 2 - z) - (√z ^ 2 - z) := by ring
        _ = 0 := by rw [hT2_eq, ht_sq]; ring
    rcases mul_eq_zero.mp hT_prod with h1 | h2
    · exact ⟨Or.inl (by linarith), hN_eq⟩
    · exact ⟨Or.inr (by linarith), hN_eq⟩
  · rintro ⟨hT_or, rfl⟩
    have hT2_eq : T ^ 2 = z := by
      rcases hT_or with rfl | rfl
      · exact ht_sq
      · rw [neg_sq, ht_sq]
    have hT_pos2 : 0 < T ^ 2 := by
      rw [hT2_eq]
      exact hz_pos
    have hT : T ≠ 0 := by
      rintro rfl
      norm_num at hT_pos2
    have h2NT : 2 * ((T ^ 3 + B * T + D) / (2 * T)) * T = T ^ 3 + B * T + D := by
      field_simp
    have eq2 : T ^ 3 + (B - 2 * ((T ^ 3 + B * T + D) / (2 * T))) * T + D = 0 := by
      linarith
    have eq1 :
        ((T ^ 3 + B * T + D) / (2 * T)) ^ 2 -
          (B + T ^ 2) * ((T ^ 3 + B * T + D) / (2 * T)) + E = 0 := by
      have h4 :
          4 * T ^ 2 *
            (((T ^ 3 + B * T + D) / (2 * T)) ^ 2 -
              (B + T ^ 2) * ((T ^ 3 + B * T + D) / (2 * T)) + E) = 0 := by
        have hid :
            4 * T ^ 2 *
              (((T ^ 3 + B * T + D) / (2 * T)) ^ 2 -
                (B + T ^ 2) * ((T ^ 3 + B * T + D) / (2 * T)) + E) =
              -cubicPolyVal B E D (T ^ 2) := by
          simp only [cubicPolyVal_apply]
          field_simp
          ring
        rw [hid, hT2_eq, hz_root, neg_zero]
      rcases mul_eq_zero.mp h4 with h4T | hres
      · exact absurd (by nlinarith : T = 0) hT
      · exact hres
    have hBz_pos : 0 < B + z := by
      by_cases hB : B < 0
      · have hD2 : 0 < D ^ 2 := sq_pos_of_ne_zero hD
        have hBE_lt : B ^ 2 < 4 * E := hBE hB
        have hz_cub : z * ((z + B) ^ 2 - 4 * E) = D ^ 2 := by
          simp only [cubicPolyVal_apply] at hz_root
          linarith
        have hmul : z ^ 2 * (z + 2 * B) = D ^ 2 + z * (4 * E - B ^ 2) := by linarith
        have hrhs : 0 < D ^ 2 + z * (4 * E - B ^ 2) := by nlinarith
        have hz2B : 0 < z + 2 * B := by
          by_contra! hle
          have hnonpos : z ^ 2 * (z + 2 * B) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) hle
          linarith
        linarith
      · push Not at hB
        linarith
    have hN_nonneg : 0 ≤ (T ^ 3 + B * T + D) / (2 * T) := by
      set Nval := (T ^ 3 + B * T + D) / (2 * T)
      have hprod : Nval * (B + z) = Nval ^ 2 + E := by
        rw [← hT2_eq]
        linarith
      have hrhs : 0 ≤ Nval ^ 2 + E := add_nonneg (sq_nonneg Nval) hE
      by_contra! hlt
      have hneg : Nval * (B + z) < 0 := mul_neg_of_neg_of_pos hlt hBz_pos
      linarith
    exact ⟨hN_nonneg, eq1, eq2⟩

/-- Closed-form equivalence for solutions $(T, N) \in \mathbb{R}^2$ with $N \ge 0$ to the
coupled real system under $E \ge 0$ and $B < 0 \implies B^2 < 4E$. -/
theorem lemma_2_2_iff {B E D : ℝ} (hE : 0 ≤ E) (hBE : B < 0 → B ^ 2 < 4 * E) (T N : ℝ) :
    IsRealSystemSol B E D T N ↔ realSystemFormulaSol B E D T N := by
  by_cases hD : D = 0
  · by_cases hdisc : 4 * E ≤ B ^ 2
    · rw [realSystemSol_iff_case1 hE hBE hD hdisc, realSystemFormulaSol_def]
      constructor
      · rintro ⟨hT, hN⟩
        exact Or.inl ⟨hD, hdisc, hT, hN⟩
      · rintro (⟨_, _, hT, hN⟩ | ⟨_, hlt, _⟩ | ⟨hne, _⟩)
        · exact ⟨hT, hN⟩
        · linarith
        · exact absurd hD hne
    · push Not at hdisc
      rw [realSystemSol_iff_case2 hE hD hdisc, realSystemFormulaSol_def]
      constructor
      · rintro ⟨hT, hN⟩
        exact Or.inr (Or.inl ⟨hD, hdisc, hT, hN⟩)
      · rintro (⟨_, hge, _⟩ | ⟨_, _, hT, hN⟩ | ⟨hne, _⟩)
        · linarith
        · exact ⟨hT, hN⟩
        · exact absurd hD hne
  · rw [realSystemSol_iff_case3 hE hBE hD, realSystemFormulaSol_def]
    constructor
    · rintro ⟨hT, hN⟩
      exact Or.inr (Or.inr ⟨hD, hT, hN⟩)
    · rintro (⟨hzero, _⟩ | ⟨hzero, _⟩ | ⟨_, hT, hN⟩)
      · exact absurd hzero hD
      · exact absurd hzero hD
      · exact ⟨hT, hN⟩

/-- Under $E \ge 0$ and $B < 0 \implies B^2 < 4E$, the coupled real system has at most two
solutions $(T, N) \in \mathbb{R}^2$ satisfying $N \ge 0$. -/
theorem lemma_2_2_at_most_two {B E D : ℝ} (hE : 0 ≤ E) (hBE : B < 0 → B ^ 2 < 4 * E) :
    ∃ S : Finset (ℝ × ℝ), S.card ≤ 2 ∧ ∀ T N : ℝ, IsRealSystemSol B E D T N ↔ (T, N) ∈ S := by
  classical
  by_cases hD : D = 0
  · by_cases hdisc : 4 * E ≤ B ^ 2
    · let s := √(B ^ 2 - 4 * E)
      refine ⟨{(0, (B + s) / 2), (0, (B - s) / 2)}, Finset.card_le_two, fun T N ↦ ?_⟩
      rw [realSystemSol_iff_case1 hE hBE hD hdisc]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, s]
      tauto
    · push Not at hdisc
      let t := √(2 * √E - B)
      refine ⟨{(t, √E), (-t, √E)}, Finset.card_le_two, fun T N ↦ ?_⟩
      rw [realSystemSol_iff_case2 hE hD hdisc]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, t]
      tauto
  · let t := √(uniquePosCubicRoot B E D)
    refine ⟨{(t, (t ^ 3 + B * t + D) / (2 * t)),
        (-t, ((-t) ^ 3 + B * (-t) + D) / (2 * (-t)))}, Finset.card_le_two, fun T N ↦ ?_⟩
    · rw [realSystemSol_iff_case3 hE hBE hD]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, t]
      constructor
      · rintro ⟨rfl | rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr rfl, rfl⟩

/-- Under $E \ge 0$ and $B < 0 \implies B^2 < 4E$, the coupled real system admits at least one
solution $(T, N) \in \mathbb{R}^2$ satisfying $N \ge 0$. -/
theorem lemma_2_2_exists {B E D : ℝ} (hE : 0 ≤ E) (hBE : B < 0 → B ^ 2 < 4 * E) :
    ∃ T N : ℝ, IsRealSystemSol B E D T N := by
  by_cases hD : D = 0
  · by_cases hdisc : 4 * E ≤ B ^ 2
    · refine ⟨0, (B + √(B ^ 2 - 4 * E)) / 2, ?_⟩
      rw [realSystemSol_iff_case1 hE hBE hD hdisc]
      exact ⟨rfl, Or.inl rfl⟩
    · push Not at hdisc
      refine ⟨√(2 * √E - B), √E, ?_⟩
      rw [realSystemSol_iff_case2 hE hD hdisc]
      exact ⟨Or.inl rfl, rfl⟩
  · let t := √(uniquePosCubicRoot B E D)
    refine ⟨t, (t ^ 3 + B * t + D) / (2 * t), ?_⟩
    rw [realSystemSol_iff_case3 hE hBE hD]
    exact ⟨Or.inl rfl, rfl⟩

end Papers.arxiv_2012_15746
