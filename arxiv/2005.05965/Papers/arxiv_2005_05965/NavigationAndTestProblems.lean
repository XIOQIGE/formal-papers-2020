module

/- Source paper attribution (adapted work):
Title: Continuation Method with the Trusty Time-stepping Scheme for Linearly Constrained
  Optimization with Noisy Data
Authors: Xin-long Luo, Jia-hui Lv, Geng Sun
Source: arXiv:2005.05965v3, https://arxiv.org/abs/2005.05965
License / Dedication: CC0 1.0 Universal (Public Domain Dedication),
  https://creativecommons.org/publicdomain/zero/1.0/
Legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 4(b) of CC0 1.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Visual-Inertial Navigation Localization and Test Problems (`arXiv:2005.05965v3`)

Lean 4 formalization of Section 4.2 (the visual-inertial navigation localization problem under
horizontal flight and pinhole camera measurements) and Appendix A (Examples 1–10) of Xin-long Luo,
Jia-hui Lv, and Geng Sun, *Continuation Method with the Trusty Time-stepping Scheme for Linearly
Constrained Optimization with Noisy Data* (`arXiv:2005.05965v3`,
<https://arxiv.org/abs/2005.05965>).

## Main declarations

- **Visual-inertial navigation problem**: `Papers.arxiv_2005_05965.navObj`,
  `Papers.arxiv_2005_05965.navBlockB`, `Papers.arxiv_2005_05965.navBlockC`,
  `Papers.arxiv_2005_05965.navMatrix`,
  `Papers.arxiv_2005_05965.navRhs`, `Papers.arxiv_2005_05965.navMatrix_mulVec_eq_iff`,
  `Papers.arxiv_2005_05965.NavFramePair`, `Papers.arxiv_2005_05965.navHeightDiff`,
  `Papers.arxiv_2005_05965.navDeltaH`, `Papers.arxiv_2005_05965.navPinholeProj`,
  `Papers.arxiv_2005_05965.navNoisyPinholeProj`,
  `Papers.arxiv_2005_05965.navNoisyPinholeProj_zero_error`,
  `Papers.arxiv_2005_05965.navPinholeProj_mul_heightDiff`,
  `Papers.arxiv_2005_05965.navFrameXp0`, `Papers.arxiv_2005_05965.navFrameYp0`,
  `Papers.arxiv_2005_05965.navFrameXp1`, `Papers.arxiv_2005_05965.navFrameYp1`,
  `Papers.arxiv_2005_05965.navTrueState`, `Papers.arxiv_2005_05965.navRelScaleVec`,
  `Papers.arxiv_2005_05965.navTrueState_mulVec_eq_navRhs`,
  `Papers.arxiv_2005_05965.navMatrix_mulVec_relScale_eq_zero`,
  `Papers.arxiv_2005_05965.navRelScaleVec_ne_zero`,
  `Papers.arxiv_2005_05965.rank_navMatrix_lt_of_deltaH_eq_zero`,
  `Papers.arxiv_2005_05965.navTrj1`,
  `Papers.arxiv_2005_05965.navTrj2`, `Papers.arxiv_2005_05965.navTrj3`,
  `Papers.arxiv_2005_05965.navBenchmarkLandmarks`, `Papers.arxiv_2005_05965.navBenchmarkPair`,
  `Papers.arxiv_2005_05965.rank_navBenchmarkPair_trj1_lt`,
  `Papers.arxiv_2005_05965.rank_navBenchmarkPair_trj2_lt`,
  `Papers.arxiv_2005_05965.rank_navBenchmarkPair_trj3_lt`.
- **Appendix A test problems (Examples 1–10)**: `Papers.arxiv_2005_05965.testEx1Obj`–
  `Papers.arxiv_2005_05965.testEx10Obj`, `Papers.arxiv_2005_05965.testEx1Matrix`–
  `Papers.arxiv_2005_05965.testEx10Matrix`, `Papers.arxiv_2005_05965.testEx1Rhs`–
  `Papers.arxiv_2005_05965.testEx10Rhs`, `Papers.arxiv_2005_05965.testEx1Init`–
  `Papers.arxiv_2005_05965.testEx10Init`, full row-rank theorems
  (`Function.Injective (testExKMatrix ...)ᵀ.mulVec`), initial-point feasibility/infeasibility
  theorems (including both the `m ≥ 2` / `q ≥ 2` infeasible regime matching `(2, 2, 0, ..., 0)`
  and `(1.5, 0, 0, ..., 0)` and the minimal `m = 1` / `q = 1` feasible case for Examples 7–8),
  and `Papers.arxiv_2005_05965.testEx1Opt` with global optimality for Example 1.

## Source correspondence

`arXiv:2005.05965v3` (`ptctr_bold.tex`):

- Section 4.2 (Eqs. (82)–(93)):
  `navObj`, `navBlockB`, `navBlockC`, `navMatrix`, `navRhs`, `NavFramePair`, `navHeightDiff`,
  `navDeltaH`, `navPinholeProj`, `navNoisyPinholeProj`, `navTrj1`–`navTrj3`,
  `navBenchmarkLandmarks`, true-state consistency, and rank deficiency for `Δh = 0`.
- Appendix A (Examples 1–10): `testEx1*`–`testEx10*`, full row rank, initial-point feasibility
  and infeasibility (with Examples 7 and 8 proved infeasible for `m ≥ 2` / `n ≥ 4` and
  `q ≥ 2` / `n ≥ 6`, respectively, and feasible at `m = 1` / `q = 1`), and Example 1 global
  minimizer `testEx1Opt`.
-/

@[expose] public section

namespace Papers.arxiv_2005_05965

open Matrix
/-! ### Private Helpers -/

section PrivateHelpers

private lemma transpose_mulVec_injective_of_pivot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (col : Fin m → ℕ) (hcol : ∀ i : Fin m, col i < n) (a : ℝ) (ha : a ≠ 0)
    (hpivot : ∀ i i' : Fin m, A i' ⟨col i, hcol i⟩ = if i'.1 = i.1 then a else 0) :
    Function.Injective Aᵀ.mulVec := by
  intro u v huv
  ext i
  have hi := congrFun huv ⟨col i, hcol i⟩
  have hsum : ∀ w : Fin m → ℝ, (∑ i' : Fin m, A i' ⟨col i, hcol i⟩ * w i') = a * w i := by
    intro w
    have hsub : ∀ i' : Fin m, A i' ⟨col i, hcol i⟩ * w i' = if i' = i then a * w i' else 0 := by
      intro i'
      rw [hpivot i i']
      by_cases h : i' = i
      · subst h; simp
      · have hv : i'.1 ≠ i.1 := fun heq ↦ h (Fin.ext heq)
        simp [h, hv]
    simp only [hsub, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hi
  rw [hsum u, hsum v] at hi
  exact mul_left_cancel₀ ha hi

private lemma sum_two_indices {k : ℕ} (f : Fin k → ℝ) (i0 i1 : ℕ) (hi0 : i0 < k) (hi1 : i1 < k)
    (hne : i0 ≠ i1) (a b : ℝ) (g : Fin k → ℝ)
    (hg : ∀ i : Fin k, g i = if i.1 = i0 then a else if i.1 = i1 then b else 0) :
    (∑ i : Fin k, g i * f i) = a * f ⟨i0, hi0⟩ + b * f ⟨i1, hi1⟩ := by
  have hsub : ∀ i : Fin k, g i * f i =
      (if i = ⟨i0, hi0⟩ then a * f i else 0) + (if i = ⟨i1, hi1⟩ then b * f i else 0) := by
    intro i; rw [hg i]
    by_cases h0 : i.1 = i0
    · obtain rfl : i = ⟨i0, hi0⟩ := Fin.ext h0; simp [Fin.ext_iff, hne]
    · by_cases h1 : i.1 = i1
      · obtain rfl : i = ⟨i1, hi1⟩ := Fin.ext h1; simp [Fin.ext_iff, h0]
      · simp [Fin.ext_iff, h0, h1]
  simp only [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sum_three_indices {k : ℕ} (f : Fin k → ℝ) (i0 i1 i2 : ℕ)
    (hi0 : i0 < k) (hi1 : i1 < k) (hi2 : i2 < k)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) (a b c : ℝ) (g : Fin k → ℝ)
    (hg : ∀ i : Fin k,
      g i = if i.1 = i0 then a else if i.1 = i1 then b else if i.1 = i2 then c else 0) :
    (∑ i : Fin k, g i * f i) = a * f ⟨i0, hi0⟩ + b * f ⟨i1, hi1⟩ + c * f ⟨i2, hi2⟩ := by
  have hsub : ∀ i : Fin k, g i * f i =
      (if i = ⟨i0, hi0⟩ then a * f i else 0) +
        ((if i = ⟨i1, hi1⟩ then b * f i else 0) + (if i = ⟨i2, hi2⟩ then c * f i else 0)) := by
    intro i; rw [hg i]
    by_cases h0 : i.1 = i0
    · obtain rfl : i = ⟨i0, hi0⟩ := Fin.ext h0; simp [Fin.ext_iff, h01, h02]
    · by_cases h1 : i.1 = i1
      · obtain rfl : i = ⟨i1, hi1⟩ := Fin.ext h1; simp [Fin.ext_iff, h0, h12]
      · by_cases h2 : i.1 = i2
        · obtain rfl : i = ⟨i2, hi2⟩ := Fin.ext h2; simp [Fin.ext_iff, h0, h1]
        · simp [Fin.ext_iff, h0, h1, h2]
  simp only [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private lemma block2x3_transpose_mulVec_injective {q : ℕ}
    (A : Matrix (Fin (2 * q)) (Fin (3 * q)) ℝ)
    (hcol0 : ∀ b : Fin q, ∀ i' : Fin (2 * q), A i' ⟨3 * b.1, by omega⟩ =
      if i'.1 = 2 * b.1 then 1 else if i'.1 = 2 * b.1 + 1 then 2 else 0)
    (hcol1 : ∀ b : Fin q, ∀ i' : Fin (2 * q), A i' ⟨3 * b.1 + 1, by omega⟩ =
      if i'.1 = 2 * b.1 then 2 else if i'.1 = 2 * b.1 + 1 then -1 else 0) :
    Function.Injective Aᵀ.mulVec := by
  intro u v huv
  have hpair : ∀ b : Fin q,
      u ⟨2 * b.1, by omega⟩ = v ⟨2 * b.1, by omega⟩ ∧
        u ⟨2 * b.1 + 1, by omega⟩ = v ⟨2 * b.1 + 1, by omega⟩ := by
    intro b
    have h0 := congrFun huv ⟨3 * b.1, by omega⟩
    have h1 := congrFun huv ⟨3 * b.1 + 1, by omega⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at h0 h1
    rw [sum_two_indices u (2 * b.1) (2 * b.1 + 1) (by omega) (by omega) (by omega)
        1 2 _ (hcol0 b),
      sum_two_indices v (2 * b.1) (2 * b.1 + 1) (by omega) (by omega) (by omega)
        1 2 _ (hcol0 b)] at h0
    rw [sum_two_indices u (2 * b.1) (2 * b.1 + 1) (by omega) (by omega) (by omega)
        2 (-1) _ (hcol1 b),
      sum_two_indices v (2 * b.1) (2 * b.1 + 1) (by omega) (by omega) (by omega)
        2 (-1) _ (hcol1 b)] at h1
    constructor <;> linarith
  ext i
  have hb : i.1 / 2 < q := by omega
  rcases Nat.mod_two_eq_zero_or_one i.1 with hmod | hmod
  · rw [show i = ⟨2 * (i.1 / 2), by omega⟩ from Fin.ext (by dsimp; omega)]
    exact (hpair ⟨i.1 / 2, hb⟩).1
  · rw [show i = ⟨2 * (i.1 / 2) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact (hpair ⟨i.1 / 2, hb⟩).2

private lemma mulVec_eq_add_pair_of_block1x2 {m : ℕ} (A : Matrix (Fin m) (Fin (2 * m)) ℝ)
    (a b : ℝ) (hA : ∀ i : Fin m, ∀ j : Fin (2 * m),
      A i j = if j.1 = 2 * i.1 then a else if j.1 = 2 * i.1 + 1 then b else 0)
    (x : Fin (2 * m) → ℝ) (i : Fin m) :
    (A *ᵥ x) i = a * x ⟨2 * i.1, by omega⟩ + b * x ⟨2 * i.1 + 1, by omega⟩ :=
  sum_two_indices x (2 * i.1) (2 * i.1 + 1) (by omega) (by omega) (by omega) a b _ (hA i)

private lemma mulVec_eq_add_triple_of_block1x3 {m n : ℕ} (hn : n = 3 * m)
    (A : Matrix (Fin m) (Fin n) ℝ) (a b c : ℝ) (hA : ∀ i : Fin m, ∀ j : Fin n,
      A i j = if j.1 = 3 * i.1 then a else if j.1 = 3 * i.1 + 1 then b
        else if j.1 = 3 * i.1 + 2 then c else 0)
    (x : Fin n → ℝ) (i : Fin m) :
    (A *ᵥ x) i =
      a * x ⟨3 * i.1, by omega⟩ + b * x ⟨3 * i.1 + 1, by omega⟩ +
        c * x ⟨3 * i.1 + 2, by omega⟩ :=
  sum_three_indices x (3 * i.1) (3 * i.1 + 1) (3 * i.1 + 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) a b c _ (hA i)

private lemma mulVec_eq_pair2x3 {q : ℕ} (A : Matrix (Fin (2 * q)) (Fin (3 * q)) ℝ)
    (hrow0 : ∀ r : Fin q, ∀ j : Fin (3 * q), A ⟨2 * r.1, by omega⟩ j =
      if j.1 = 3 * r.1 then 1 else if j.1 = 3 * r.1 + 1 then 2
      else if j.1 = 3 * r.1 + 2 then 1 else 0)
    (hrow1 : ∀ r : Fin q, ∀ j : Fin (3 * q), A ⟨2 * r.1 + 1, by omega⟩ j =
      if j.1 = 3 * r.1 then 2 else if j.1 = 3 * r.1 + 1 then -1
      else if j.1 = 3 * r.1 + 2 then -3 else 0)
    (x : Fin (3 * q) → ℝ) (r : Fin q) :
    (A *ᵥ x) ⟨2 * r.1, by omega⟩ =
        x ⟨3 * r.1, by omega⟩ + 2 * x ⟨3 * r.1 + 1, by omega⟩ + x ⟨3 * r.1 + 2, by omega⟩ ∧
      (A *ᵥ x) ⟨2 * r.1 + 1, by omega⟩ =
        2 * x ⟨3 * r.1, by omega⟩ - x ⟨3 * r.1 + 1, by omega⟩ - 3 * x ⟨3 * r.1 + 2, by omega⟩ := by
  constructor
  · simpa [Matrix.mulVec, dotProduct] using sum_three_indices x (3 * r.1) (3 * r.1 + 1)
      (3 * r.1 + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      1 2 1 _ (hrow0 r)
  · have h := sum_three_indices x (3 * r.1) (3 * r.1 + 1) (3 * r.1 + 2) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) 2 (-1) (-3) _ (hrow1 r)
    simpa [Matrix.mulVec, dotProduct] using h.trans (by ring)

end PrivateHelpers
/-! ### Visual-Inertial Navigation Localization (Section 4.2) -/

section Navigation

/-- Squared IMU horizontal-distance residual objective at frame `(xk, yk)` with `distHor`. -/
noncomputable def navObj (xk yk distHor : ℝ) (w : EuclideanSpace ℝ (Fin 17)) : ℝ :=
  (Real.sqrt ((w 0 - xk) ^ 2 + (w 1 - yk) ^ 2) - distHor) ^ 2
theorem navObj_def (xk yk distHor : ℝ) (w : EuclideanSpace ℝ (Fin 17)) : navObj xk yk distHor w =
    (Real.sqrt ((w 0 - xk) ^ 2 + (w 1 - yk) ^ 2) - distHor) ^ 2 := rfl
@[simp, grind =]
theorem navObj_apply (xk yk distHor : ℝ) (w : EuclideanSpace ℝ (Fin 17)) : navObj xk yk distHor w =
    (Real.sqrt ((w.ofLp 0 - xk) ^ 2 + (w.ofLp 1 - yk) ^ 2) - distHor) ^ 2 := rfl

/-- The `4 × 2` camera-position coupling block `B` in the five-landmark linear system. -/
def navBlockB : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦
  if i.1 = 2 ∧ j.1 = 0 then 1 else if i.1 = 3 ∧ j.1 = 1 then 1 else 0
theorem navBlockB_def : navBlockB = Matrix.of fun i j ↦
    if i.1 = 2 ∧ j.1 = 0 then 1 else if i.1 = 3 ∧ j.1 = 1 then 1 else 0 := rfl
@[simp, grind =]
theorem navBlockB_apply (i : Fin 4) (j : Fin 2) : navBlockB i j =
    if i.1 = 2 ∧ j.1 = 0 then 1 else if i.1 = 3 ∧ j.1 = 1 then 1 else 0 := rfl

/-- The `4 × 3` landmark block `C_n` for focal length `fc` and image coordinates
`(xp0, yp0)` at frame `k` and `(xp1, yp1)` at frame `k + 1`. -/
noncomputable def navBlockC (fc xp0 yp0 xp1 yp1 : ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then if j.1 = 0 then 1 else if j.1 = 2 then xp0 / fc else 0
    else if i.1 = 1 then if j.1 = 1 then 1 else if j.1 = 2 then yp0 / fc else 0
    else if i.1 = 2 then if j.1 = 0 then -1 else if j.1 = 2 then -(xp1 / fc) else 0
    else if j.1 = 1 then -1 else if j.1 = 2 then -(yp1 / fc) else 0
theorem navBlockC_def (fc xp0 yp0 xp1 yp1 : ℝ) :
    navBlockC fc xp0 yp0 xp1 yp1 = Matrix.of fun i j ↦
      if i.1 = 0 then if j.1 = 0 then 1 else if j.1 = 2 then xp0 / fc else 0
      else if i.1 = 1 then if j.1 = 1 then 1 else if j.1 = 2 then yp0 / fc else 0
      else if i.1 = 2 then if j.1 = 0 then -1 else if j.1 = 2 then -(xp1 / fc) else 0
      else if j.1 = 1 then -1 else if j.1 = 2 then -(yp1 / fc) else 0 := rfl
@[simp, grind =]
theorem navBlockC_apply (fc xp0 yp0 xp1 yp1 : ℝ) (i : Fin 4) (j : Fin 3) :
    navBlockC fc xp0 yp0 xp1 yp1 i j =
      if i.1 = 0 then if j.1 = 0 then 1 else if j.1 = 2 then xp0 / fc else 0
      else if i.1 = 1 then if j.1 = 1 then 1 else if j.1 = 2 then yp0 / fc else 0
      else if i.1 = 2 then if j.1 = 0 then -1 else if j.1 = 2 then -(xp1 / fc) else 0
      else if j.1 = 1 then -1 else if j.1 = 2 then -(yp1 / fc) else 0 := rfl

/-- The `20 × 17` block constraint matrix `A_{k+1}` built from five landmarks. -/
noncomputable def navMatrix (fc : ℝ) (xp0 yp0 xp1 yp1 : Fin 5 → ℝ) :
    Matrix (Fin 20) (Fin 17) ℝ :=
  Matrix.of fun i j ↦
    let r : Fin 5 := ⟨i.1 / 4, by omega⟩
    let ri : Fin 4 := ⟨i.1 % 4, by omega⟩
    if hj : j.1 < 2 then navBlockB ri ⟨j.1, hj⟩
    else if r = ⟨(j.1 - 2) / 3, by omega⟩ then
      navBlockC fc (xp0 r) (yp0 r) (xp1 r) (yp1 r) ri ⟨(j.1 - 2) % 3, by omega⟩
    else 0
theorem navMatrix_def (fc : ℝ) (xp0 yp0 xp1 yp1 : Fin 5 → ℝ) :
    navMatrix fc xp0 yp0 xp1 yp1 = Matrix.of fun i j ↦
      let r : Fin 5 := ⟨i.1 / 4, by omega⟩
      let ri : Fin 4 := ⟨i.1 % 4, by omega⟩
      if hj : j.1 < 2 then navBlockB ri ⟨j.1, hj⟩
      else if r = ⟨(j.1 - 2) / 3, by omega⟩ then
        navBlockC fc (xp0 r) (yp0 r) (xp1 r) (yp1 r) ri ⟨(j.1 - 2) % 3, by omega⟩
      else 0 := rfl
@[simp, grind =]
theorem navMatrix_apply (fc : ℝ) (xp0 yp0 xp1 yp1 : Fin 5 → ℝ) (i : Fin 20) (j : Fin 17) :
    navMatrix fc xp0 yp0 xp1 yp1 i j =
      if hj : j.1 < 2 then navBlockB ⟨i.1 % 4, by omega⟩ ⟨j.1, hj⟩
      else if (⟨i.1 / 4, by omega⟩ : Fin 5) = ⟨(j.1 - 2) / 3, by omega⟩ then
        navBlockC fc (xp0 ⟨i.1 / 4, by omega⟩) (yp0 ⟨i.1 / 4, by omega⟩)
          (xp1 ⟨i.1 / 4, by omega⟩) (yp1 ⟨i.1 / 4, by omega⟩)
          ⟨i.1 % 4, by omega⟩ ⟨(j.1 - 2) % 3, by omega⟩
      else 0 := rfl

/-- The `20`-dimensional right-hand side vector `b_{k+1}` of the five-landmark linear system. -/
noncomputable def navRhs (xk yk Δh fc : ℝ) (xp1 yp1 : Fin 5 → ℝ) :
    EuclideanSpace ℝ (Fin 20) :=
  WithLp.toLp 2 fun i ↦
    let r : Fin 5 := ⟨i.1 / 4, by omega⟩
    if i.1 % 4 = 0 then xk else if i.1 % 4 = 1 then yk
    else if i.1 % 4 = 2 then (Δh / fc) * xp1 r else (Δh / fc) * yp1 r
theorem navRhs_def (xk yk Δh fc : ℝ) (xp1 yp1 : Fin 5 → ℝ) :
    navRhs xk yk Δh fc xp1 yp1 = WithLp.toLp 2 fun i ↦
      let r : Fin 5 := ⟨i.1 / 4, by omega⟩
      if i.1 % 4 = 0 then xk else if i.1 % 4 = 1 then yk
      else if i.1 % 4 = 2 then (Δh / fc) * xp1 r else (Δh / fc) * yp1 r := rfl
@[simp, grind =]
theorem navRhs_apply (xk yk Δh fc : ℝ) (xp1 yp1 : Fin 5 → ℝ) (i : Fin 20) :
    (navRhs xk yk Δh fc xp1 yp1).ofLp i =
      if i.1 % 4 = 0 then xk else if i.1 % 4 = 1 then yk
      else if i.1 % 4 = 2 then (Δh / fc) * xp1 ⟨i.1 / 4, by omega⟩
      else (Δh / fc) * yp1 ⟨i.1 / 4, by omega⟩ := rfl

private lemma navMatrix_entry_cases (fc : ℝ) (xp0 yp0 xp1 yp1 : Fin 5 → ℝ)
    (r : Fin 5) {k : ℕ} (hk : k < 4) (j : Fin 17) :
    navMatrix fc xp0 yp0 xp1 yp1 ⟨4 * r.1 + k, by omega⟩ j =
      if j.1 = 0 then navBlockB ⟨k, hk⟩ 0
      else if j.1 = 1 then navBlockB ⟨k, hk⟩ 1
      else if j.1 = 2 + 3 * r.1 then navBlockC fc (xp0 r) (yp0 r) (xp1 r) (yp1 r) ⟨k, hk⟩ 0
      else if j.1 = 3 + 3 * r.1 then navBlockC fc (xp0 r) (yp0 r) (xp1 r) (yp1 r) ⟨k, hk⟩ 1
      else if j.1 = 4 + 3 * r.1 then navBlockC fc (xp0 r) (yp0 r) (xp1 r) (yp1 r) ⟨k, hk⟩ 2
      else 0 := by
  have hm : (4 * r.1 + k) % 4 = k := by omega
  have hd : (⟨(4 * r.1 + k) / 4, by omega⟩ : Fin 5) = r := Fin.ext (by dsimp; omega)
  rw [navMatrix_apply]; dsimp only
  by_cases hj : j.1 < 2
  · simp only [hj, dite_true]
    rw [show (⟨(4 * r.1 + k) % 4, by omega⟩ : Fin 4) = ⟨k, hk⟩ from Fin.ext hm]
    rcases (show j.1 = 0 ∨ j.1 = 1 by omega) with hj0 | hj0
    · rw [show (⟨j.1, hj⟩ : Fin 2) = 0 from Fin.ext hj0]; simp [hj0]
    · rw [show (⟨j.1, hj⟩ : Fin 2) = 1 from Fin.ext hj0]; simp [hj0]
  · simp only [hj, dite_false, hd]
    by_cases hrc : r = ⟨(j.1 - 2) / 3, by omega⟩
    · have hrc' : (j.1 - 2) / 3 = r.1 := (congrArg Fin.val hrc).symm
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hrc hc,
        show (⟨(4 * r.1 + k) % 4, by omega⟩ : Fin 4) = ⟨k, hk⟩ from Fin.ext hm]
      rcases (show (j.1 - 2) % 3 = 0 ∨ (j.1 - 2) % 3 = 1 ∨ (j.1 - 2) % 3 = 2 by omega) with
        h | h | h
      · rw [show (⟨(j.1 - 2) % 3, by omega⟩ : Fin 3) = 0 from Fin.ext h]
        simp [show j.1 = 2 + 3 * r.1 by omega, show 2 + 3 * r.1 ≠ 1 by omega]
      · rw [show (⟨(j.1 - 2) % 3, by omega⟩ : Fin 3) = 1 from Fin.ext h]
        simp [show j.1 = 3 + 3 * r.1 by omega, show 3 + 3 * r.1 ≠ 1 by omega]
      · rw [show (⟨(j.1 - 2) % 3, by omega⟩ : Fin 3) = 2 from Fin.ext h]
        simp [show j.1 = 4 + 3 * r.1 by omega, show 4 + 3 * r.1 ≠ 1 by omega]
    · have hrc' : (j.1 - 2) / 3 ≠ r.1 := fun heq ↦ hrc (Fin.ext heq.symm)
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hrc]
      simp [show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega, show j.1 ≠ 2 + 3 * r.1 by omega,
        show j.1 ≠ 3 + 3 * r.1 by omega, show j.1 ≠ 4 + 3 * r.1 by omega]

private lemma navMatrix_row0_mulVec (fc : ℝ) (xp0 yp0 xp1 yp1 : Fin 5 → ℝ)
    (w : Fin 17 → ℝ) (r : Fin 5) :
    (navMatrix fc xp0 yp0 xp1 yp1 *ᵥ w) ⟨4 * r.1, by omega⟩ =
      w ⟨2 + 3 * r.1, by omega⟩ + (xp0 r / fc) * w ⟨4 + 3 * r.1, by omega⟩ := by
  have hs := sum_two_indices w (2 + 3 * r.1) (4 + 3 * r.1) (by omega) (by omega) (by omega)
    1 (xp0 r / fc) (navMatrix fc xp0 yp0 xp1 yp1 ⟨4 * r.1, by omega⟩) fun j ↦ by
      rw [show (⟨4 * r.1, by omega⟩ : Fin 20) = ⟨4 * r.1 + 0, by omega⟩ from rfl,
        navMatrix_entry_cases _ _ _ _ _ r (by omega) j]
      simp only [navBlockB_apply, navBlockC_apply]
      by_cases h2 : j.1 = 2 + 3 * r.1
      · simp [h2, show 2 + 3 * r.1 ≠ 1 by omega]
      · by_cases h4 : j.1 = 4 + 3 * r.1
        · simp [h4, show 4 + 3 * r.1 ≠ 1 by omega]
        · simp [h2, h4]
  simpa [Matrix.mulVec, dotProduct] using hs

private lemma navMatrix_row1_mulVec (fc : ℝ) (xp0 yp0 xp1 yp1 : Fin 5 → ℝ)
    (w : Fin 17 → ℝ) (r : Fin 5) :
    (navMatrix fc xp0 yp0 xp1 yp1 *ᵥ w) ⟨4 * r.1 + 1, by omega⟩ =
      w ⟨3 + 3 * r.1, by omega⟩ + (yp0 r / fc) * w ⟨4 + 3 * r.1, by omega⟩ := by
  have hs := sum_two_indices w (3 + 3 * r.1) (4 + 3 * r.1) (by omega) (by omega) (by omega)
    1 (yp0 r / fc) (navMatrix fc xp0 yp0 xp1 yp1 ⟨4 * r.1 + 1, by omega⟩) fun j ↦ by
      rw [navMatrix_entry_cases _ _ _ _ _ r (by omega) j]
      simp only [navBlockB_apply, navBlockC_apply]
      by_cases h3 : j.1 = 3 + 3 * r.1
      · simp [h3, show 3 + 3 * r.1 ≠ 1 by omega]
      · by_cases h4 : j.1 = 4 + 3 * r.1
        · simp [h4, show 4 + 3 * r.1 ≠ 1 by omega]
        · simp [h3, h4]
  simpa [Matrix.mulVec, dotProduct] using hs

private lemma navMatrix_row2_mulVec (fc : ℝ) (xp0 yp0 xp1 yp1 : Fin 5 → ℝ)
    (w : Fin 17 → ℝ) (r : Fin 5) :
    (navMatrix fc xp0 yp0 xp1 yp1 *ᵥ w) ⟨4 * r.1 + 2, by omega⟩ =
      w 0 - w ⟨2 + 3 * r.1, by omega⟩ - (xp1 r / fc) * w ⟨4 + 3 * r.1, by omega⟩ := by
  have hs := sum_three_indices w 0 (2 + 3 * r.1) (4 + 3 * r.1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    1 (-1) (-(xp1 r / fc)) (navMatrix fc xp0 yp0 xp1 yp1 ⟨4 * r.1 + 2, by omega⟩) fun j ↦ by
      rw [navMatrix_entry_cases _ _ _ _ _ r (by omega) j]
      simp only [navBlockB_apply, navBlockC_apply]
      by_cases h0 : j.1 = 0
      · simp [h0]
      · by_cases h2 : j.1 = 2 + 3 * r.1
        · simp [h2, show 2 + 3 * r.1 ≠ 1 by omega]
        · by_cases h4 : j.1 = 4 + 3 * r.1
          · simp [h4, show 4 + 3 * r.1 ≠ 1 by omega]
          · simp [h0, h2, h4]
  have h0 : (⟨0, by omega⟩ : Fin 17) = 0 := rfl
  rw [h0] at hs
  simpa [Matrix.mulVec, dotProduct] using hs.trans (by ring)

private lemma navMatrix_row3_mulVec (fc : ℝ) (xp0 yp0 xp1 yp1 : Fin 5 → ℝ)
    (w : Fin 17 → ℝ) (r : Fin 5) :
    (navMatrix fc xp0 yp0 xp1 yp1 *ᵥ w) ⟨4 * r.1 + 3, by omega⟩ =
      w 1 - w ⟨3 + 3 * r.1, by omega⟩ - (yp1 r / fc) * w ⟨4 + 3 * r.1, by omega⟩ := by
  have hs := sum_three_indices w 1 (3 + 3 * r.1) (4 + 3 * r.1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    1 (-1) (-(yp1 r / fc)) (navMatrix fc xp0 yp0 xp1 yp1 ⟨4 * r.1 + 3, by omega⟩) fun j ↦ by
      rw [navMatrix_entry_cases _ _ _ _ _ r (by omega) j]
      simp only [navBlockB_apply, navBlockC_apply]
      by_cases h1 : j.1 = 1
      · simp [h1]
      · by_cases h3 : j.1 = 3 + 3 * r.1
        · simp [h3, show 3 + 3 * r.1 ≠ 1 by omega]
        · by_cases h4 : j.1 = 4 + 3 * r.1
          · simp [h4, show 4 + 3 * r.1 ≠ 1 by omega]
          · simp [h1, h3, h4]
  have h1 : (⟨1, by omega⟩ : Fin 17) = 1 := rfl
  rw [h1] at hs
  simpa [Matrix.mulVec, dotProduct] using hs.trans (by ring)

/-- Row-by-row equivalence for the `20 × 17` visual-inertial navigation constraint system,
expressing `navMatrix *ᵥ w = b` as the four scalar equations per landmark `r : Fin 5`. -/
theorem navMatrix_mulVec_eq_iff (fc : ℝ) (xp0 yp0 xp1 yp1 : Fin 5 → ℝ)
    (w : Fin 17 → ℝ) (b : Fin 20 → ℝ) :
    navMatrix fc xp0 yp0 xp1 yp1 *ᵥ w = b ↔
      ∀ r : Fin 5,
        w ⟨2 + 3 * r.1, by omega⟩ + (xp0 r / fc) * w ⟨4 + 3 * r.1, by omega⟩ =
            b ⟨4 * r.1, by omega⟩ ∧
          w ⟨3 + 3 * r.1, by omega⟩ + (yp0 r / fc) * w ⟨4 + 3 * r.1, by omega⟩ =
            b ⟨4 * r.1 + 1, by omega⟩ ∧
          w 0 - w ⟨2 + 3 * r.1, by omega⟩ - (xp1 r / fc) * w ⟨4 + 3 * r.1, by omega⟩ =
            b ⟨4 * r.1 + 2, by omega⟩ ∧
          w 1 - w ⟨3 + 3 * r.1, by omega⟩ - (yp1 r / fc) * w ⟨4 + 3 * r.1, by omega⟩ =
            b ⟨4 * r.1 + 3, by omega⟩ := by
  constructor
  · intro h r
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [navMatrix_row0_mulVec] using congrFun h ⟨4 * r.1, by omega⟩
    · simpa [navMatrix_row1_mulVec] using congrFun h ⟨4 * r.1 + 1, by omega⟩
    · simpa [navMatrix_row2_mulVec] using congrFun h ⟨4 * r.1 + 2, by omega⟩
    · simpa [navMatrix_row3_mulVec] using congrFun h ⟨4 * r.1 + 3, by omega⟩
  · intro h
    ext i
    have hr : i.1 / 4 < 5 := by omega
    obtain ⟨h0, h1, h2, h3⟩ := h ⟨i.1 / 4, hr⟩
    have hmod : i.1 % 4 = 0 ∨ i.1 % 4 = 1 ∨ i.1 % 4 = 2 ∨ i.1 % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm
    · have hi : i = ⟨4 * (⟨i.1 / 4, hr⟩ : Fin 5).1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi, navMatrix_row0_mulVec]; exact h0
    · have hi : i = ⟨4 * (⟨i.1 / 4, hr⟩ : Fin 5).1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi, navMatrix_row1_mulVec]; exact h1
    · have hi : i = ⟨4 * (⟨i.1 / 4, hr⟩ : Fin 5).1 + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi, navMatrix_row2_mulVec]; exact h2
    · have hi : i = ⟨4 * (⟨i.1 / 4, hr⟩ : Fin 5).1 + 3, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi, navMatrix_row3_mulVec]; exact h3

/-- Camera positions at frames `k` and `k + 1`, focal length `fc`, and five landmarks. -/
@[ext]
structure NavFramePair where
  /-- Camera world x-coordinate at frame `k`. -/
  xk : ℝ
  /-- Camera world y-coordinate at frame `k`. -/
  yk : ℝ
  /-- Camera world z-coordinate (altitude) at frame `k`. -/
  zk : ℝ
  /-- Camera world x-coordinate at frame `k + 1`. -/
  xk1 : ℝ
  /-- Camera world y-coordinate at frame `k + 1`. -/
  yk1 : ℝ
  /-- Camera world z-coordinate (altitude) at frame `k + 1`. -/
  zk1 : ℝ
  /-- Camera focal length `f_c`. -/
  fc : ℝ
  /-- Five world-coordinate landmarks `(x_{ln}, y_{ln}, z_{ln})`. -/
  landmarks : Fin 5 → ℝ × ℝ × ℝ

/-- Vertical altitude difference `h_n^k = z_k - z_{ln}` between camera and landmark. -/
def navHeightDiff (zk zl : ℝ) : ℝ := zk - zl
theorem navHeightDiff_def (zk zl : ℝ) : navHeightDiff zk zl = zk - zl := rfl
@[simp, grind =]
theorem navHeightDiff_apply (zk zl : ℝ) : navHeightDiff zk zl = zk - zl := rfl

/-- Camera altitude change `Δh_k^{k+1} = z_{k+1} - z_k` between consecutive frames. -/
def navDeltaH (P : NavFramePair) : ℝ := P.zk1 - P.zk
theorem navDeltaH_def (P : NavFramePair) : navDeltaH P = P.zk1 - P.zk := rfl
@[simp, grind =]
theorem navDeltaH_apply (P : NavFramePair) : navDeltaH P = P.zk1 - P.zk := rfl

/-- Ideal pinhole camera image coordinate `(x_{pn}^k, y_{pn}^k)`. -/
noncomputable def navPinholeProj (xk yk zk xl yl zl fc : ℝ) : ℝ × ℝ :=
  (((xk - xl) / navHeightDiff zk zl) * fc, ((yk - yl) / navHeightDiff zk zl) * fc)
theorem navPinholeProj_def (xk yk zk xl yl zl fc : ℝ) :
    navPinholeProj xk yk zk xl yl zl fc =
      (((xk - xl) / navHeightDiff zk zl) * fc, ((yk - yl) / navHeightDiff zk zl) * fc) := rfl
@[simp, grind =]
theorem navPinholeProj_apply (xk yk zk xl yl zl fc : ℝ) :
    navPinholeProj xk yk zk xl yl zl fc =
      (((xk - xl) / (zk - zl)) * fc, ((yk - yl) / (zk - zl)) * fc) := rfl

/-- Noisy pinhole camera image coordinate `(x_{pn}^k(ε_θ), y_{pn}^k(ε_θ))`. -/
noncomputable def navNoisyPinholeProj (xk yk zk xl yl zl fc epsTheta : ℝ) : ℝ × ℝ :=
  (fc * Real.tan (Real.arctan ((xk - xl) / navHeightDiff zk zl) + epsTheta),
    fc * Real.tan (Real.arctan ((yk - yl) / navHeightDiff zk zl) + epsTheta))
theorem navNoisyPinholeProj_def (xk yk zk xl yl zl fc epsTheta : ℝ) :
    navNoisyPinholeProj xk yk zk xl yl zl fc epsTheta =
      (fc * Real.tan (Real.arctan ((xk - xl) / navHeightDiff zk zl) + epsTheta),
        fc * Real.tan (Real.arctan ((yk - yl) / navHeightDiff zk zl) + epsTheta)) := rfl
@[simp, grind =]
theorem navNoisyPinholeProj_apply (xk yk zk xl yl zl fc epsTheta : ℝ) :
    navNoisyPinholeProj xk yk zk xl yl zl fc epsTheta =
      (fc * Real.tan (Real.arctan ((xk - xl) / (zk - zl)) + epsTheta),
        fc * Real.tan (Real.arctan ((yk - yl) / (zk - zl)) + epsTheta)) := rfl

/-- When the angular measurement error `ε_θ` vanishes, the noisy pinhole projection agrees
exactly with the ideal pinhole projection. -/
theorem navNoisyPinholeProj_zero_error (xk yk zk xl yl zl fc : ℝ) :
    navNoisyPinholeProj xk yk zk xl yl zl fc 0 = navPinholeProj xk yk zk xl yl zl fc := by
  simp [navNoisyPinholeProj, navPinholeProj, Real.tan_arctan, mul_comm]

/-- When `h_n^k = z_k - z_{ln} ≠ 0`, multiplying the ideal pinhole projection by `h_n^k`
recovers `(x_k - x_{ln}) f_c` and `(y_k - y_{ln}) f_c`. -/
theorem navPinholeProj_mul_heightDiff (xk yk zk xl yl zl fc : ℝ)
    (hh : navHeightDiff zk zl ≠ 0) :
    (navPinholeProj xk yk zk xl yl zl fc).1 * navHeightDiff zk zl = (xk - xl) * fc ∧
      (navPinholeProj xk yk zk xl yl zl fc).2 * navHeightDiff zk zl = (yk - yl) * fc := by
  simp only [navPinholeProj_apply, navHeightDiff_apply]
  have hdz : zk - zl ≠ 0 := hh
  constructor <;> field_simp

/-- Frame `k` pinhole x-coordinate of landmark `r`. -/
noncomputable def navFrameXp0 (P : NavFramePair) (r : Fin 5) : ℝ :=
  (navPinholeProj P.xk P.yk P.zk (P.landmarks r).1 (P.landmarks r).2.1
    (P.landmarks r).2.2 P.fc).1
theorem navFrameXp0_def (P : NavFramePair) (r : Fin 5) : navFrameXp0 P r =
    (navPinholeProj P.xk P.yk P.zk (P.landmarks r).1 (P.landmarks r).2.1
      (P.landmarks r).2.2 P.fc).1 := rfl
@[simp, grind =]
theorem navFrameXp0_apply (P : NavFramePair) (r : Fin 5) :
    navFrameXp0 P r = ((P.xk - (P.landmarks r).1) / (P.zk - (P.landmarks r).2.2)) * P.fc := rfl

/-- Frame `k` pinhole y-coordinate of landmark `r`. -/
noncomputable def navFrameYp0 (P : NavFramePair) (r : Fin 5) : ℝ :=
  (navPinholeProj P.xk P.yk P.zk (P.landmarks r).1 (P.landmarks r).2.1
    (P.landmarks r).2.2 P.fc).2
theorem navFrameYp0_def (P : NavFramePair) (r : Fin 5) : navFrameYp0 P r =
    (navPinholeProj P.xk P.yk P.zk (P.landmarks r).1 (P.landmarks r).2.1
      (P.landmarks r).2.2 P.fc).2 := rfl
@[simp, grind =]
theorem navFrameYp0_apply (P : NavFramePair) (r : Fin 5) :
    navFrameYp0 P r = ((P.yk - (P.landmarks r).2.1) / (P.zk - (P.landmarks r).2.2)) * P.fc := rfl

/-- Frame `k + 1` pinhole x-coordinate of landmark `r`. -/
noncomputable def navFrameXp1 (P : NavFramePair) (r : Fin 5) : ℝ :=
  (navPinholeProj P.xk1 P.yk1 P.zk1 (P.landmarks r).1 (P.landmarks r).2.1
    (P.landmarks r).2.2 P.fc).1
theorem navFrameXp1_def (P : NavFramePair) (r : Fin 5) : navFrameXp1 P r =
    (navPinholeProj P.xk1 P.yk1 P.zk1 (P.landmarks r).1 (P.landmarks r).2.1
      (P.landmarks r).2.2 P.fc).1 := rfl
@[simp, grind =]
theorem navFrameXp1_apply (P : NavFramePair) (r : Fin 5) :
    navFrameXp1 P r =
      ((P.xk1 - (P.landmarks r).1) / (P.zk1 - (P.landmarks r).2.2)) * P.fc := rfl

/-- Frame `k + 1` pinhole y-coordinate of landmark `r`. -/
noncomputable def navFrameYp1 (P : NavFramePair) (r : Fin 5) : ℝ :=
  (navPinholeProj P.xk1 P.yk1 P.zk1 (P.landmarks r).1 (P.landmarks r).2.1
    (P.landmarks r).2.2 P.fc).2
theorem navFrameYp1_def (P : NavFramePair) (r : Fin 5) : navFrameYp1 P r =
    (navPinholeProj P.xk1 P.yk1 P.zk1 (P.landmarks r).1 (P.landmarks r).2.1
      (P.landmarks r).2.2 P.fc).2 := rfl
@[simp, grind =]
theorem navFrameYp1_apply (P : NavFramePair) (r : Fin 5) :
    navFrameYp1 P r =
      ((P.yk1 - (P.landmarks r).2.1) / (P.zk1 - (P.landmarks r).2.2)) * P.fc := rfl

/-- True `17`-dimensional state vector `[x_{k+1}, y_{k+1}, x_{l1}, y_{l1}, h_1^k, ...]`. -/
def navTrueState (P : NavFramePair) : EuclideanSpace ℝ (Fin 17) :=
  WithLp.toLp 2 fun j ↦
    if j.1 = 0 then P.xk1 else if j.1 = 1 then P.yk1
    else
      let r : Fin 5 := ⟨(j.1 - 2) / 3, by omega⟩
      if (j.1 - 2) % 3 = 0 then (P.landmarks r).1
      else if (j.1 - 2) % 3 = 1 then (P.landmarks r).2.1
      else navHeightDiff P.zk (P.landmarks r).2.2
theorem navTrueState_def (P : NavFramePair) : navTrueState P = WithLp.toLp 2 fun j ↦
    if j.1 = 0 then P.xk1 else if j.1 = 1 then P.yk1
    else
      let r : Fin 5 := ⟨(j.1 - 2) / 3, by omega⟩
      if (j.1 - 2) % 3 = 0 then (P.landmarks r).1
      else if (j.1 - 2) % 3 = 1 then (P.landmarks r).2.1
      else navHeightDiff P.zk (P.landmarks r).2.2 := rfl
@[simp, grind =]
theorem navTrueState_apply (P : NavFramePair) (j : Fin 17) : (navTrueState P).ofLp j =
    if j.1 = 0 then P.xk1 else if j.1 = 1 then P.yk1
    else if (j.1 - 2) % 3 = 0 then (P.landmarks ⟨(j.1 - 2) / 3, by omega⟩).1
    else if (j.1 - 2) % 3 = 1 then (P.landmarks ⟨(j.1 - 2) / 3, by omega⟩).2.1
    else P.zk - (P.landmarks ⟨(j.1 - 2) / 3, by omega⟩).2.2 := rfl

/-- Relative-scale null vector
`[x_{k+1} - x_k, y_{k+1} - y_k, x_{l1} - x_k, y_{l1} - y_k, h_1^k, ..., h_5^k]`. -/
def navRelScaleVec (P : NavFramePair) : EuclideanSpace ℝ (Fin 17) :=
  WithLp.toLp 2 fun j ↦
    if j.1 = 0 then P.xk1 - P.xk else if j.1 = 1 then P.yk1 - P.yk
    else
      let r : Fin 5 := ⟨(j.1 - 2) / 3, by omega⟩
      if (j.1 - 2) % 3 = 0 then (P.landmarks r).1 - P.xk
      else if (j.1 - 2) % 3 = 1 then (P.landmarks r).2.1 - P.yk
      else navHeightDiff P.zk (P.landmarks r).2.2
theorem navRelScaleVec_def (P : NavFramePair) : navRelScaleVec P = WithLp.toLp 2 fun j ↦
    if j.1 = 0 then P.xk1 - P.xk else if j.1 = 1 then P.yk1 - P.yk
    else
      let r : Fin 5 := ⟨(j.1 - 2) / 3, by omega⟩
      if (j.1 - 2) % 3 = 0 then (P.landmarks r).1 - P.xk
      else if (j.1 - 2) % 3 = 1 then (P.landmarks r).2.1 - P.yk
      else navHeightDiff P.zk (P.landmarks r).2.2 := rfl
@[simp, grind =]
theorem navRelScaleVec_apply (P : NavFramePair) (j : Fin 17) : (navRelScaleVec P).ofLp j =
    if j.1 = 0 then P.xk1 - P.xk else if j.1 = 1 then P.yk1 - P.yk
    else if (j.1 - 2) % 3 = 0 then (P.landmarks ⟨(j.1 - 2) / 3, by omega⟩).1 - P.xk
    else if (j.1 - 2) % 3 = 1 then (P.landmarks ⟨(j.1 - 2) / 3, by omega⟩).2.1 - P.yk
    else P.zk - (P.landmarks ⟨(j.1 - 2) / 3, by omega⟩).2.2 := rfl

private lemma navTrueState_block (P : NavFramePair) (r : Fin 5) :
    (navTrueState P).ofLp 0 = P.xk1 ∧ (navTrueState P).ofLp 1 = P.yk1 ∧
      (navTrueState P).ofLp ⟨2 + 3 * r.1, by omega⟩ = (P.landmarks r).1 ∧
      (navTrueState P).ofLp ⟨3 + 3 * r.1, by omega⟩ = (P.landmarks r).2.1 ∧
      (navTrueState P).ofLp ⟨4 + 3 * r.1, by omega⟩ = P.zk - (P.landmarks r).2.2 := by
  simp only [navTrueState_apply, Fin.val_zero, Fin.val_one]
  have hdiv3 : (⟨(3 + 3 * r.1 - 2) / 3, by omega⟩ : Fin 5) = r := Fin.ext (by dsimp; omega)
  have hdiv4 : (⟨(4 + 3 * r.1 - 2) / 3, by omega⟩ : Fin 5) = r := Fin.ext (by dsimp; omega)
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp [hdiv3, hdiv4]

private lemma navRelScaleVec_block (P : NavFramePair) (r : Fin 5) :
    (navRelScaleVec P).ofLp 0 = P.xk1 - P.xk ∧
      (navRelScaleVec P).ofLp 1 = P.yk1 - P.yk ∧
      (navRelScaleVec P).ofLp ⟨2 + 3 * r.1, by omega⟩ = (P.landmarks r).1 - P.xk ∧
      (navRelScaleVec P).ofLp ⟨3 + 3 * r.1, by omega⟩ = (P.landmarks r).2.1 - P.yk ∧
      (navRelScaleVec P).ofLp ⟨4 + 3 * r.1, by omega⟩ = P.zk - (P.landmarks r).2.2 := by
  simp only [navRelScaleVec_apply, Fin.val_zero, Fin.val_one]
  have hdiv3 : (⟨(3 + 3 * r.1 - 2) / 3, by omega⟩ : Fin 5) = r := Fin.ext (by dsimp; omega)
  have hdiv4 : (⟨(4 + 3 * r.1 - 2) / 3, by omega⟩ : Fin 5) = r := Fin.ext (by dsimp; omega)
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp [hdiv3, hdiv4]

private lemma navRhs_block (xk yk Δh fc : ℝ) (xp1 yp1 : Fin 5 → ℝ) (r : Fin 5) :
    (navRhs xk yk Δh fc xp1 yp1).ofLp ⟨4 * r.1, by omega⟩ = xk ∧
      (navRhs xk yk Δh fc xp1 yp1).ofLp ⟨4 * r.1 + 1, by omega⟩ = yk ∧
      (navRhs xk yk Δh fc xp1 yp1).ofLp ⟨4 * r.1 + 2, by omega⟩ = (Δh / fc) * xp1 r ∧
      (navRhs xk yk Δh fc xp1 yp1).ofLp ⟨4 * r.1 + 3, by omega⟩ = (Δh / fc) * yp1 r := by
  simp only [navRhs_apply]
  have hr2 : (⟨(4 * r.1 + 2) / 4, by omega⟩ : Fin 5) = r := Fin.ext (by dsimp; omega)
  have hr3 : (⟨(4 * r.1 + 3) / 4, by omega⟩ : Fin 5) = r := Fin.ext (by dsimp; omega)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp [hr2, hr3]

/-- When `fc ≠ 0` and all five landmarks lie at altitudes distinct from both `z_k` and `z_{k+1}`,
the true state vector `navTrueState P` satisfies `navMatrix *ᵥ w_true = navRhs`. -/
theorem navTrueState_mulVec_eq_navRhs (P : NavFramePair) (hfc : P.fc ≠ 0)
    (hzk : ∀ r : Fin 5, P.zk ≠ (P.landmarks r).2.2)
    (hzk1 : ∀ r : Fin 5, P.zk1 ≠ (P.landmarks r).2.2) :
    navMatrix P.fc (navFrameXp0 P) (navFrameYp0 P) (navFrameXp1 P) (navFrameYp1 P) *ᵥ
        (navTrueState P).ofLp =
      (navRhs P.xk P.yk (navDeltaH P) P.fc (navFrameXp1 P) (navFrameYp1 P)).ofLp := by
  rw [navMatrix_mulVec_eq_iff]
  intro r
  have hz0 : P.zk - (P.landmarks r).2.2 ≠ 0 := sub_ne_zero.mpr (hzk r)
  have hz1 : P.zk1 - (P.landmarks r).2.2 ≠ 0 := sub_ne_zero.mpr (hzk1 r)
  obtain ⟨wt0, wt1, wtx, wty, wth⟩ := navTrueState_block P r
  obtain ⟨rb0, rb1, rb2, rb3⟩ :=
    navRhs_block P.xk P.yk (navDeltaH P) P.fc (navFrameXp1 P) (navFrameYp1 P) r
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [wtx, wth, rb0, navFrameXp0_apply]; field_simp; ring
  · rw [wty, wth, rb1, navFrameYp0_apply]; field_simp; ring
  · rw [wt0, wtx, wth, rb2, navFrameXp1_apply, navDeltaH_apply]; field_simp; ring
  · rw [wt1, wty, wth, rb3, navFrameYp1_apply, navDeltaH_apply]; field_simp; ring

/-- When `Δh = 0` (`z_{k+1} = z_k`), `fc ≠ 0`, and `∀ r, z_k ≠ z_{lr}`, the relative-scale
vector `navRelScaleVec P` lies in the kernel of `navMatrix`. -/
theorem navMatrix_mulVec_relScale_eq_zero (P : NavFramePair) (hΔh : navDeltaH P = 0)
    (hfc : P.fc ≠ 0) (hzk : ∀ r : Fin 5, P.zk ≠ (P.landmarks r).2.2) :
    navMatrix P.fc (navFrameXp0 P) (navFrameYp0 P) (navFrameXp1 P) (navFrameYp1 P) *ᵥ
        (navRelScaleVec P).ofLp = 0 := by
  have hzk_eq : P.zk1 = P.zk := sub_eq_zero.mp hΔh
  rw [navMatrix_mulVec_eq_iff]
  intro r
  have hz0 : P.zk - (P.landmarks r).2.2 ≠ 0 := sub_ne_zero.mpr (hzk r)
  obtain ⟨vs0, vs1, vsx, vsy, vsh⟩ := navRelScaleVec_block P r
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [vsx, vsh, navFrameXp0_apply]; simp only [Pi.zero_apply]; field_simp; ring
  · rw [vsy, vsh, navFrameYp0_apply]; simp only [Pi.zero_apply]; field_simp; ring
  · rw [vs0, vsx, vsh, navFrameXp1_apply, hzk_eq]; simp only [Pi.zero_apply]; field_simp; ring
  · rw [vs1, vsy, vsh, navFrameYp1_apply, hzk_eq]; simp only [Pi.zero_apply]; field_simp; ring

/-- The relative-scale vector `navRelScaleVec P` is nonzero when `z_k ≠ z_{lr}` for all `r`. -/
theorem navRelScaleVec_ne_zero (P : NavFramePair)
    (hzk : ∀ r : Fin 5, P.zk ≠ (P.landmarks r).2.2) : navRelScaleVec P ≠ 0 := by
  intro hzero
  have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin 17) ↦ v.ofLp 4) hzero
  have hcoord : (navRelScaleVec P).ofLp 4 = P.zk - (P.landmarks 0).2.2 :=
    (navRelScaleVec_block P 0).2.2.2.2
  rw [hcoord, WithLp.ofLp_zero] at h4
  exact hzk 0 (sub_eq_zero.mp h4)

/-- Rank deficiency of the five-landmark constraint matrix under zero altitude change (`Δh = 0`):
when `fc ≠ 0` and `∀ r, z_k ≠ z_{lr}`, `(navMatrix ...).rank < 17`. -/
theorem rank_navMatrix_lt_of_deltaH_eq_zero (P : NavFramePair) (hΔh : navDeltaH P = 0)
    (hfc : P.fc ≠ 0) (hzk : ∀ r : Fin 5, P.zk ≠ (P.landmarks r).2.2) :
    (navMatrix P.fc (navFrameXp0 P) (navFrameYp0 P) (navFrameXp1 P) (navFrameYp1 P)).rank < 17 := by
  set A := navMatrix P.fc (navFrameXp0 P) (navFrameYp0 P) (navFrameXp1 P) (navFrameYp1 P)
  have hker : (navRelScaleVec P).ofLp ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact navMatrix_mulVec_relScale_eq_zero P hΔh hfc hzk
  have hne : (navRelScaleVec P).ofLp ≠ 0 :=
    fun h0 ↦ navRelScaleVec_ne_zero P hzk (WithLp.ofLp_injective 2 h0)
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker A.mulVecLin) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨(navRelScaleVec P).ofLp, hker⟩, fun h0 ↦ hne (congrArg Subtype.val h0)⟩
  have hdim := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  change A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 17 at hdim
  omega

/-- Benchmark trajectory 1 at frame `k`: `(0, 117.5 k, 1200)`. -/
noncomputable def navTrj1 (k : ℕ) : ℝ × ℝ × ℝ := (0, (235 / 2 : ℝ) * (k : ℝ), 1200)
theorem navTrj1_def (k : ℕ) : navTrj1 k = (0, (235 / 2 : ℝ) * (k : ℝ), 1200) := rfl
@[simp, grind =]
theorem navTrj1_apply (k : ℕ) : navTrj1 k = (0, (235 / 2 : ℝ) * (k : ℝ), 1200) := rfl

/-- Benchmark trajectory 2 at frame `k` (heading change at `k = 1800`, altitude `1200`). -/
noncomputable def navTrj2 (k : ℕ) : ℝ × ℝ × ℝ :=
  let d : ℝ := (235 / 2 : ℝ) * (k : ℝ)
  let d1800 : ℝ := (235 / 2 : ℝ) * 1800
  if k ≤ 1800 then ((1 / 2 : ℝ) * d, (Real.sqrt 3 / 2) * d, 1200)
  else ((1 / 2 : ℝ) * d1800, (Real.sqrt 3 / 2) * d1800 + d, 1200)
theorem navTrj2_def (k : ℕ) : navTrj2 k =
    let d : ℝ := (235 / 2 : ℝ) * (k : ℝ)
    let d1800 : ℝ := (235 / 2 : ℝ) * 1800
    if k ≤ 1800 then ((1 / 2 : ℝ) * d, (Real.sqrt 3 / 2) * d, 1200)
    else ((1 / 2 : ℝ) * d1800, (Real.sqrt 3 / 2) * d1800 + d, 1200) := rfl
@[simp, grind =]
theorem navTrj2_apply (k : ℕ) : navTrj2 k =
    if k ≤ 1800 then
      ((1 / 2 : ℝ) * ((235 / 2 : ℝ) * (k : ℝ)), (Real.sqrt 3 / 2) * ((235 / 2 : ℝ) * (k : ℝ)), 1200)
    else
      ((1 / 2 : ℝ) * ((235 / 2 : ℝ) * 1800),
        (Real.sqrt 3 / 2) * ((235 / 2 : ℝ) * 1800) + (235 / 2 : ℝ) * (k : ℝ), 1200) := rfl

/-- Benchmark trajectory 3 at frame `k`: `((1/2) d_k, (√3/2) d_k, 1200)` with `d_k = 117.5 k`. -/
noncomputable def navTrj3 (k : ℕ) : ℝ × ℝ × ℝ :=
  let d : ℝ := (235 / 2 : ℝ) * (k : ℝ)
  ((1 / 2 : ℝ) * d, (Real.sqrt 3 / 2) * d, 1200)
theorem navTrj3_def (k : ℕ) : navTrj3 k =
    let d : ℝ := (235 / 2 : ℝ) * (k : ℝ)
    ((1 / 2 : ℝ) * d, (Real.sqrt 3 / 2) * d, 1200) := rfl
@[simp, grind =]
theorem navTrj3_apply (k : ℕ) : navTrj3 k =
    ((1 / 2 : ℝ) * ((235 / 2 : ℝ) * (k : ℝ)),
      (Real.sqrt 3 / 2) * ((235 / 2 : ℝ) * (k : ℝ)), 1200) := rfl

/-- Benchmark landmark `(x_{ln}, y_{ln}, z_{ln})_k` among `N` landmarks from `(xk, yk)`. -/
noncomputable def navBenchmarkLandmarks (N : ℕ) (xk yk : ℝ) (r : Fin N) : ℝ × ℝ × ℝ :=
  (xk + (235 / 4 : ℝ) * ((r.1 : ℝ) + 1) / (N : ℝ),
    yk + (235 / 4 : ℝ) * ((r.1 : ℝ) + 1) / (N : ℝ), 40 * ((r.1 : ℝ) + 1) / (N : ℝ))
theorem navBenchmarkLandmarks_def (N : ℕ) (xk yk : ℝ) (r : Fin N) :
    navBenchmarkLandmarks N xk yk r =
      (xk + (235 / 4 : ℝ) * ((r.1 : ℝ) + 1) / (N : ℝ),
        yk + (235 / 4 : ℝ) * ((r.1 : ℝ) + 1) / (N : ℝ), 40 * ((r.1 : ℝ) + 1) / (N : ℝ)) := rfl
@[simp, grind =]
theorem navBenchmarkLandmarks_apply (N : ℕ) (xk yk : ℝ) (r : Fin N) :
    navBenchmarkLandmarks N xk yk r =
      (xk + (235 / 4 : ℝ) * ((r.1 : ℝ) + 1) / (N : ℝ),
        yk + (235 / 4 : ℝ) * ((r.1 : ℝ) + 1) / (N : ℝ), 40 * ((r.1 : ℝ) + 1) / (N : ℝ)) := rfl

/-- Frame pair at step `k` along `trj` with five benchmark landmarks and `fc = 24 / 1000`. -/
noncomputable def navBenchmarkPair (trj : ℕ → ℝ × ℝ × ℝ) (k : ℕ) : NavFramePair :=
  ⟨(trj k).1, (trj k).2.1, (trj k).2.2, (trj (k + 1)).1, (trj (k + 1)).2.1, (trj (k + 1)).2.2,
    24 / 1000, navBenchmarkLandmarks 5 (trj k).1 (trj k).2.1⟩
theorem navBenchmarkPair_def (trj : ℕ → ℝ × ℝ × ℝ) (k : ℕ) : navBenchmarkPair trj k =
    { xk := (trj k).1, yk := (trj k).2.1, zk := (trj k).2.2,
      xk1 := (trj (k + 1)).1, yk1 := (trj (k + 1)).2.1, zk1 := (trj (k + 1)).2.2,
      fc := 24 / 1000, landmarks := navBenchmarkLandmarks 5 (trj k).1 (trj k).2.1 } := rfl
@[simp, grind =]
theorem navBenchmarkPair_fc (trj : ℕ → ℝ × ℝ × ℝ) (k : ℕ) :
    (navBenchmarkPair trj k).fc = 24 / 1000 := rfl

private lemma rank_navBenchmarkPair_lt_of_const_alt (trj : ℕ → ℝ × ℝ × ℝ)
    (halt : ∀ m : ℕ, (trj m).2.2 = 1200) (k : ℕ) :
    navDeltaH (navBenchmarkPair trj k) = 0 ∧
      (∀ r : Fin 5, navHeightDiff (navBenchmarkPair trj k).zk
        ((navBenchmarkPair trj k).landmarks r).2.2 ≠ 0) ∧
      (navMatrix (navBenchmarkPair trj k).fc
        (navFrameXp0 (navBenchmarkPair trj k)) (navFrameYp0 (navBenchmarkPair trj k))
        (navFrameXp1 (navBenchmarkPair trj k)) (navFrameYp1 (navBenchmarkPair trj k))).rank <
        17 := by
  have hΔh : navDeltaH (navBenchmarkPair trj k) = 0 := by
    simp [navDeltaH, navBenchmarkPair, halt k, halt (k + 1)]
  have hzk : ∀ r : Fin 5, (navBenchmarkPair trj k).zk ≠
      ((navBenchmarkPair trj k).landmarks r).2.2 := by
    intro r
    have hlt : (r.1 : ℝ) < 5 := by exact_mod_cast r.2
    simp only [navBenchmarkPair, halt k, navBenchmarkLandmarks_apply]
    linarith
  have hheight : ∀ r : Fin 5, navHeightDiff (navBenchmarkPair trj k).zk
      ((navBenchmarkPair trj k).landmarks r).2.2 ≠ 0 := fun r ↦ sub_ne_zero.mpr (hzk r)
  have hfc : (navBenchmarkPair trj k).fc ≠ 0 := by norm_num
  exact ⟨hΔh, hheight, rank_navMatrix_lt_of_deltaH_eq_zero _ hΔh hfc hzk⟩

/-- Along benchmark trajectory 1 (for every `k`, including `1 ≤ k ≤ 7200`), `Δh = 0`,
`h_r^k ≠ 0`, and `rank < 17`. -/
theorem rank_navBenchmarkPair_trj1_lt (k : ℕ) :
    navDeltaH (navBenchmarkPair navTrj1 k) = 0 ∧
      (∀ r : Fin 5, navHeightDiff (navBenchmarkPair navTrj1 k).zk
        ((navBenchmarkPair navTrj1 k).landmarks r).2.2 ≠ 0) ∧
      (navMatrix (navBenchmarkPair navTrj1 k).fc
        (navFrameXp0 (navBenchmarkPair navTrj1 k)) (navFrameYp0 (navBenchmarkPair navTrj1 k))
        (navFrameXp1 (navBenchmarkPair navTrj1 k))
        (navFrameYp1 (navBenchmarkPair navTrj1 k))).rank < 17 :=
  rank_navBenchmarkPair_lt_of_const_alt navTrj1 (fun _ ↦ rfl) k

/-- Along benchmark trajectory 2 (for every `k`, including `1 ≤ k ≤ 7200`), `Δh = 0`,
`h_r^k ≠ 0`, and `rank < 17`. -/
theorem rank_navBenchmarkPair_trj2_lt (k : ℕ) :
    navDeltaH (navBenchmarkPair navTrj2 k) = 0 ∧
      (∀ r : Fin 5, navHeightDiff (navBenchmarkPair navTrj2 k).zk
        ((navBenchmarkPair navTrj2 k).landmarks r).2.2 ≠ 0) ∧
      (navMatrix (navBenchmarkPair navTrj2 k).fc
        (navFrameXp0 (navBenchmarkPair navTrj2 k)) (navFrameYp0 (navBenchmarkPair navTrj2 k))
        (navFrameXp1 (navBenchmarkPair navTrj2 k))
        (navFrameYp1 (navBenchmarkPair navTrj2 k))).rank < 17 :=
  rank_navBenchmarkPair_lt_of_const_alt navTrj2
    (fun m ↦ by dsimp [navTrj2]; split_ifs <;> rfl) k

/-- Along benchmark trajectory 3 (for every `k`, including `1 ≤ k ≤ 7200`), `Δh = 0`,
`h_r^k ≠ 0`, and `rank < 17`. -/
theorem rank_navBenchmarkPair_trj3_lt (k : ℕ) :
    navDeltaH (navBenchmarkPair navTrj3 k) = 0 ∧
      (∀ r : Fin 5, navHeightDiff (navBenchmarkPair navTrj3 k).zk
        ((navBenchmarkPair navTrj3 k).landmarks r).2.2 ≠ 0) ∧
      (navMatrix (navBenchmarkPair navTrj3 k).fc
        (navFrameXp0 (navBenchmarkPair navTrj3 k)) (navFrameYp0 (navBenchmarkPair navTrj3 k))
        (navFrameXp1 (navBenchmarkPair navTrj3 k))
        (navFrameYp1 (navBenchmarkPair navTrj3 k))).rank < 17 :=
  rank_navBenchmarkPair_lt_of_const_alt navTrj3 (fun _ ↦ rfl) k

end Navigation
/-! ### Appendix A Test Problems (Examples 1–10) -/

section TestProblems
/-! #### Example 1 -/

/-- Objective function of Example 1 in dimension `n = 2 * m`. -/
def testEx1Obj (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) : ℝ :=
  ∑ k : Fin m, (x ⟨2 * k.1, by omega⟩ ^ 2 + 10 * x ⟨2 * k.1 + 1, by omega⟩ ^ 2)
theorem testEx1Obj_def (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) : testEx1Obj m x =
    ∑ k : Fin m, (x ⟨2 * k.1, by omega⟩ ^ 2 + 10 * x ⟨2 * k.1 + 1, by omega⟩ ^ 2) := rfl
@[simp, grind =]
theorem testEx1Obj_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) : testEx1Obj m x =
    ∑ k : Fin m, (x.ofLp ⟨2 * k.1, by omega⟩ ^ 2 + 10 * x.ofLp ⟨2 * k.1 + 1, by omega⟩ ^ 2) := rfl

/-- Constraint matrix of Example 1 (`x_{2i} + x_{2i+1} = 4`). -/
def testEx1Matrix (m : ℕ) : Matrix (Fin m) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j ↦ if j.1 = 2 * i.1 ∨ j.1 = 2 * i.1 + 1 then 1 else 0
theorem testEx1Matrix_def (m : ℕ) : testEx1Matrix m =
    Matrix.of fun i j ↦ if j.1 = 2 * i.1 ∨ j.1 = 2 * i.1 + 1 then 1 else 0 := rfl
@[simp, grind =]
theorem testEx1Matrix_apply (m : ℕ) (i : Fin m) (j : Fin (2 * m)) :
    testEx1Matrix m i j = if j.1 = 2 * i.1 ∨ j.1 = 2 * i.1 + 1 then 1 else 0 := rfl

/-- Right-hand side vector of Example 1 (`4` in every coordinate). -/
def testEx1Rhs (m : ℕ) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun _ ↦ 4
theorem testEx1Rhs_def (m : ℕ) : testEx1Rhs m = WithLp.toLp 2 fun _ : Fin m ↦ 4 := rfl
@[simp, grind =]
theorem testEx1Rhs_apply (m : ℕ) (i : Fin m) : (testEx1Rhs m).ofLp i = 4 := rfl

/-- Initial point of Example 1 (`2` in every coordinate). -/
def testEx1Init (m : ℕ) : EuclideanSpace ℝ (Fin (2 * m)) := WithLp.toLp 2 fun _ ↦ 2
theorem testEx1Init_def (m : ℕ) : testEx1Init m = WithLp.toLp 2 fun _ : Fin (2 * m) ↦ 2 := rfl
@[simp, grind =]
theorem testEx1Init_apply (m : ℕ) (j : Fin (2 * m)) : (testEx1Init m).ofLp j = 2 := rfl

/-- Global minimizer `(40/11, 4/11, ..., 40/11, 4/11)` of Example 1. -/
noncomputable def testEx1Opt (m : ℕ) : EuclideanSpace ℝ (Fin (2 * m)) :=
  WithLp.toLp 2 fun j ↦ if j.1 % 2 = 0 then 40 / 11 else 4 / 11
theorem testEx1Opt_def (m : ℕ) : testEx1Opt m =
    WithLp.toLp 2 fun j : Fin (2 * m) ↦ if j.1 % 2 = 0 then 40 / 11 else 4 / 11 := rfl
@[simp, grind =]
theorem testEx1Opt_apply (m : ℕ) (j : Fin (2 * m)) :
    (testEx1Opt m).ofLp j = if j.1 % 2 = 0 then 40 / 11 else 4 / 11 := rfl

/-- The constraint matrix of Example 1 has full row rank for every `m`. -/
theorem testEx1Matrix_transpose_mulVec_injective (m : ℕ) :
    Function.Injective (testEx1Matrix m)ᵀ.mulVec :=
  transpose_mulVec_injective_of_pivot (testEx1Matrix m) (fun i ↦ 2 * i.1) (fun i ↦ by omega) 1
    one_ne_zero (fun i i' ↦ by simp only [testEx1Matrix_apply]; split_ifs <;> first | rfl | omega)

/-- The initial point of Example 1 is feasible for every `m`. -/
theorem testEx1Init_feasible (m : ℕ) :
    testEx1Matrix m *ᵥ (testEx1Init m).ofLp = (testEx1Rhs m).ofLp := by
  ext i
  rw [mulVec_eq_add_pair_of_block1x2 (testEx1Matrix m) 1 1 (fun i' j' ↦ by
    simp only [testEx1Matrix_apply]; split_ifs <;> first | rfl | omega)]
  norm_num

/-- The optimal point `testEx1Opt m` is feasible for Example 1. -/
theorem testEx1Opt_feasible (m : ℕ) :
    testEx1Matrix m *ᵥ (testEx1Opt m).ofLp = (testEx1Rhs m).ofLp := by
  ext i
  rw [mulVec_eq_add_pair_of_block1x2 (testEx1Matrix m) 1 1 (fun i' j' ↦ by
    simp only [testEx1Matrix_apply]; split_ifs <;> first | rfl | omega)]
  have h0 : (2 * i.1) % 2 = 0 := by omega
  have h1 : (2 * i.1 + 1) % 2 ≠ 0 := by omega
  simp only [testEx1Opt_apply, testEx1Rhs_apply, h0, h1, ite_true, ite_false]
  norm_num

/-- Optimal objective value of Example 1 at `testEx1Opt m`. -/
theorem testEx1Obj_testEx1Opt (m : ℕ) : testEx1Obj m (testEx1Opt m) = (m : ℝ) * (160 / 11) := by
  simp only [testEx1Obj_apply, testEx1Opt_apply]
  have hterm : ∀ k : Fin m,
      ((if (2 * k.1) % 2 = 0 then (40 / 11 : ℝ) else 4 / 11) ^ 2 +
        10 * (if (2 * k.1 + 1) % 2 = 0 then (40 / 11 : ℝ) else 4 / 11) ^ 2) = 160 / 11 := by
    intro k
    have h0 : (2 * k.1) % 2 = 0 := by omega
    have h1 : (2 * k.1 + 1) % 2 ≠ 0 := by omega
    simp only [h0, h1, ite_true, ite_false]; norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma testEx1_feasible_pair {m : ℕ} {x : EuclideanSpace ℝ (Fin (2 * m))}
    (hx : testEx1Matrix m *ᵥ x.ofLp = (testEx1Rhs m).ofLp) (k : Fin m) :
    x.ofLp ⟨2 * k.1, by omega⟩ + x.ofLp ⟨2 * k.1 + 1, by omega⟩ = 4 := by
  have hk := congrFun hx k
  rw [mulVec_eq_add_pair_of_block1x2 (testEx1Matrix m) 1 1 (fun i' j' ↦ by
    simp only [testEx1Matrix_apply]; split_ifs <;> first | rfl | omega)] at hk
  simpa using hk

/-- Global optimality lower bound for Example 1. -/
theorem testEx1Obj_le_of_feasible (m : ℕ) {x : EuclideanSpace ℝ (Fin (2 * m))}
    (hx : testEx1Matrix m *ᵥ x.ofLp = (testEx1Rhs m).ofLp) :
    testEx1Obj m (testEx1Opt m) ≤ testEx1Obj m x := by
  rw [testEx1Obj_testEx1Opt]
  have hge : ∀ k : Fin m, (160 / 11 : ℝ) ≤
      x.ofLp ⟨2 * k.1, by omega⟩ ^ 2 + 10 * x.ofLp ⟨2 * k.1 + 1, by omega⟩ ^ 2 := fun k ↦ by
    have hk := testEx1_feasible_pair hx k
    nlinarith [sq_nonneg (x.ofLp ⟨2 * k.1 + 1, by omega⟩ - 4 / 11)]
  calc
    (m : ℝ) * (160 / 11) = ∑ _k : Fin m, (160 / 11 : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ testEx1Obj m x := Finset.sum_le_sum fun k _ ↦ hge k

/-- Uniqueness of the global minimizer `testEx1Opt m` among feasible points of Example 1. -/
theorem testEx1Obj_eq_opt_iff (m : ℕ) {x : EuclideanSpace ℝ (Fin (2 * m))}
    (hx : testEx1Matrix m *ᵥ x.ofLp = (testEx1Rhs m).ofLp) :
    testEx1Obj m x = (m : ℝ) * (160 / 11) ↔ x = testEx1Opt m := by
  constructor
  · intro heq
    have hdiff : (∑ k : Fin m, 11 * (x.ofLp ⟨2 * k.1 + 1, by omega⟩ - 4 / 11) ^ 2) = 0 := by
      have hid : ∀ k : Fin m,
          11 * (x.ofLp ⟨2 * k.1 + 1, by omega⟩ - 4 / 11) ^ 2 =
            (x.ofLp ⟨2 * k.1, by omega⟩ ^ 2 + 10 * x.ofLp ⟨2 * k.1 + 1, by omega⟩ ^ 2) -
              160 / 11 := fun k ↦ by
        have hu : x.ofLp ⟨2 * k.1, by omega⟩ = 4 - x.ofLp ⟨2 * k.1 + 1, by omega⟩ := by
          linarith [testEx1_feasible_pair hx k]
        rw [hu]; ring
      simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      change testEx1Obj m x - (m : ℝ) * (160 / 11) = 0; linarith
    have hterm : ∀ k : Fin m, x.ofLp ⟨2 * k.1 + 1, by omega⟩ = 4 / 11 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by positivity).mp hdiff
      intro k; have hk := hall k (Finset.mem_univ k); nlinarith
    apply WithLp.ofLp_injective 2
    ext j
    have hk : j.1 / 2 < m := by omega
    rcases Nat.mod_two_eq_zero_or_one j.1 with hm | hm
    · rw [show j = ⟨2 * (j.1 / 2), by omega⟩ from Fin.ext (by dsimp; omega)]
      have hsum := testEx1_feasible_pair hx ⟨j.1 / 2, hk⟩
      have hodd := hterm ⟨j.1 / 2, hk⟩
      simp only [testEx1Opt_apply, show (2 * (j.1 / 2)) % 2 = 0 by omega, ite_true]; linarith
    · rw [show j = ⟨2 * (j.1 / 2) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      simp only [testEx1Opt_apply, show (2 * (j.1 / 2) + 1) % 2 ≠ 0 by omega, ite_false]
      exact hterm ⟨j.1 / 2, hk⟩
  · rintro rfl; exact testEx1Obj_testEx1Opt m
/-! #### Example 2 -/

/-- Objective function of Example 2 in dimension `n = 6 * q`. -/
def testEx2Obj (q : ℕ) (x : EuclideanSpace ℝ (Fin (6 * q))) : ℝ :=
  (∑ k : Fin (3 * q),
    ((x ⟨2 * k.1, by omega⟩ - 2) ^ 2 + 2 * (x ⟨2 * k.1 + 1, by omega⟩ - 1) ^ 4)) - 5
theorem testEx2Obj_def (q : ℕ) (x : EuclideanSpace ℝ (Fin (6 * q))) : testEx2Obj q x =
    (∑ k : Fin (3 * q),
      ((x ⟨2 * k.1, by omega⟩ - 2) ^ 2 + 2 * (x ⟨2 * k.1 + 1, by omega⟩ - 1) ^ 4)) - 5 := rfl
@[simp, grind =]
theorem testEx2Obj_apply (q : ℕ) (x : EuclideanSpace ℝ (Fin (6 * q))) : testEx2Obj q x =
    (∑ k : Fin (3 * q), ((x.ofLp ⟨2 * k.1, by omega⟩ - 2) ^ 2 +
      2 * (x.ofLp ⟨2 * k.1 + 1, by omega⟩ - 1) ^ 4)) - 5 := rfl

/-- Constraint matrix of Example 2 (`x_{3i} + 4 x_{3i+1} + 2 x_{3i+2} = 3`). -/
def testEx2Matrix (q : ℕ) : Matrix (Fin (2 * q)) (Fin (6 * q)) ℝ :=
  Matrix.of fun i j ↦ if j.1 = 3 * i.1 then 1 else if j.1 = 3 * i.1 + 1 then 4
    else if j.1 = 3 * i.1 + 2 then 2 else 0
theorem testEx2Matrix_def (q : ℕ) : testEx2Matrix q = Matrix.of fun i j ↦
    if j.1 = 3 * i.1 then 1 else if j.1 = 3 * i.1 + 1 then 4
    else if j.1 = 3 * i.1 + 2 then 2 else 0 := rfl
@[simp, grind =]
theorem testEx2Matrix_apply (q : ℕ) (i : Fin (2 * q)) (j : Fin (6 * q)) : testEx2Matrix q i j =
    if j.1 = 3 * i.1 then 1 else if j.1 = 3 * i.1 + 1 then 4
    else if j.1 = 3 * i.1 + 2 then 2 else 0 := rfl

/-- Right-hand side vector of Example 2 (`3` in every coordinate). -/
def testEx2Rhs (q : ℕ) : EuclideanSpace ℝ (Fin (2 * q)) := WithLp.toLp 2 fun _ ↦ 3
theorem testEx2Rhs_def (q : ℕ) : testEx2Rhs q = WithLp.toLp 2 fun _ : Fin (2 * q) ↦ 3 := rfl
@[simp, grind =]
theorem testEx2Rhs_apply (q : ℕ) (i : Fin (2 * q)) : (testEx2Rhs q).ofLp i = 3 := rfl

/-- Initial point of Example 2: `(-0.5, 1.5, 1, 0, ..., 0)`. -/
noncomputable def testEx2Init (q : ℕ) : EuclideanSpace ℝ (Fin (6 * q)) :=
  WithLp.toLp 2 fun j ↦
    if j.1 = 0 then -1 / 2 else if j.1 = 1 then 3 / 2 else if j.1 = 2 then 1 else 0
theorem testEx2Init_def (q : ℕ) : testEx2Init q = WithLp.toLp 2 fun j : Fin (6 * q) ↦
    if j.1 = 0 then -1 / 2 else if j.1 = 1 then 3 / 2 else if j.1 = 2 then 1 else 0 := rfl
@[simp, grind =]
theorem testEx2Init_apply (q : ℕ) (j : Fin (6 * q)) : (testEx2Init q).ofLp j =
    if j.1 = 0 then -1 / 2 else if j.1 = 1 then 3 / 2 else if j.1 = 2 then 1 else 0 := rfl

/-- The constraint matrix of Example 2 has full row rank for every `q`. -/
theorem testEx2Matrix_transpose_mulVec_injective (q : ℕ) :
    Function.Injective (testEx2Matrix q)ᵀ.mulVec :=
  transpose_mulVec_injective_of_pivot (testEx2Matrix q) (fun i ↦ 3 * i.1) (fun i ↦ by omega) 1
    one_ne_zero (fun i i' ↦ by simp only [testEx2Matrix_apply]; split_ifs <;> first | rfl | omega)

/-- The initial point of Example 2 is infeasible whenever `q ≥ 1`. -/
theorem testEx2Init_infeasible {q : ℕ} (hq : 1 ≤ q) :
    testEx2Matrix q *ᵥ (testEx2Init q).ofLp ≠ (testEx2Rhs q).ofLp := by
  intro h
  have h0 := congrFun h ⟨0, by omega⟩
  rw [mulVec_eq_add_triple_of_block1x3 (by omega) (testEx2Matrix q) 1 4 2 (fun _ _ ↦ rfl)] at h0
  norm_num at h0
/-! #### Example 3 -/

/-- Objective function of Example 3 in dimension `n = 3 * q`. -/
def testEx3Obj (q : ℕ) (x : EuclideanSpace ℝ (Fin (3 * q))) : ℝ := ∑ k : Fin (3 * q), x k ^ 2
theorem testEx3Obj_def (q : ℕ) (x : EuclideanSpace ℝ (Fin (3 * q))) :
    testEx3Obj q x = ∑ k : Fin (3 * q), x k ^ 2 := rfl
@[simp, grind =]
theorem testEx3Obj_apply (q : ℕ) (x : EuclideanSpace ℝ (Fin (3 * q))) :
    testEx3Obj q x = ∑ k : Fin (3 * q), x.ofLp k ^ 2 := rfl

/-- Constraint matrix of Example 3 (`x_{3i} + 2 x_{3i+1} + x_{3i+2} = 1`,
`2 x_{3i} - x_{3i+1} - 3 x_{3i+2} = 4`). -/
def testEx3Matrix (q : ℕ) : Matrix (Fin (2 * q)) (Fin (3 * q)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 % 2 = 0 then
      if j.1 = 3 * (i.1 / 2) then 1 else if j.1 = 3 * (i.1 / 2) + 1 then 2
      else if j.1 = 3 * (i.1 / 2) + 2 then 1 else 0
    else
      if j.1 = 3 * (i.1 / 2) then 2 else if j.1 = 3 * (i.1 / 2) + 1 then -1
      else if j.1 = 3 * (i.1 / 2) + 2 then -3 else 0
theorem testEx3Matrix_def (q : ℕ) : testEx3Matrix q = Matrix.of fun i j ↦
    if i.1 % 2 = 0 then
      if j.1 = 3 * (i.1 / 2) then 1 else if j.1 = 3 * (i.1 / 2) + 1 then 2
      else if j.1 = 3 * (i.1 / 2) + 2 then 1 else 0
    else
      if j.1 = 3 * (i.1 / 2) then 2 else if j.1 = 3 * (i.1 / 2) + 1 then -1
      else if j.1 = 3 * (i.1 / 2) + 2 then -3 else 0 := rfl
@[simp, grind =]
theorem testEx3Matrix_apply (q : ℕ) (i : Fin (2 * q)) (j : Fin (3 * q)) : testEx3Matrix q i j =
    if i.1 % 2 = 0 then
      if j.1 = 3 * (i.1 / 2) then 1 else if j.1 = 3 * (i.1 / 2) + 1 then 2
      else if j.1 = 3 * (i.1 / 2) + 2 then 1 else 0
    else
      if j.1 = 3 * (i.1 / 2) then 2 else if j.1 = 3 * (i.1 / 2) + 1 then -1
      else if j.1 = 3 * (i.1 / 2) + 2 then -3 else 0 := rfl

/-- Right-hand side vector of Example 3 (`(1, 4, 1, 4, ...)`). -/
def testEx3Rhs (q : ℕ) : EuclideanSpace ℝ (Fin (2 * q)) :=
  WithLp.toLp 2 fun i ↦ if i.1 % 2 = 0 then 1 else 4
theorem testEx3Rhs_def (q : ℕ) :
    testEx3Rhs q = WithLp.toLp 2 fun i : Fin (2 * q) ↦ if i.1 % 2 = 0 then 1 else 4 := rfl
@[simp, grind =]
theorem testEx3Rhs_apply (q : ℕ) (i : Fin (2 * q)) :
    (testEx3Rhs q).ofLp i = if i.1 % 2 = 0 then 1 else 4 := rfl

/-- Initial point of Example 3: `(1, 0.5, -1, 1, 0.5, -1, ...)`. -/
noncomputable def testEx3Init (q : ℕ) : EuclideanSpace ℝ (Fin (3 * q)) :=
  WithLp.toLp 2 fun j ↦ if j.1 % 3 = 0 then 1 else if j.1 % 3 = 1 then 1 / 2 else -1
theorem testEx3Init_def (q : ℕ) : testEx3Init q = WithLp.toLp 2 fun j : Fin (3 * q) ↦
    if j.1 % 3 = 0 then 1 else if j.1 % 3 = 1 then 1 / 2 else -1 := rfl
@[simp, grind =]
theorem testEx3Init_apply (q : ℕ) (j : Fin (3 * q)) : (testEx3Init q).ofLp j =
    if j.1 % 3 = 0 then 1 else if j.1 % 3 = 1 then 1 / 2 else -1 := rfl

/-- The constraint matrix of Example 3 has full row rank for every `q`. -/
theorem testEx3Matrix_transpose_mulVec_injective (q : ℕ) :
    Function.Injective (testEx3Matrix q)ᵀ.mulVec :=
  block2x3_transpose_mulVec_injective (testEx3Matrix q)
    (fun b i' ↦ by simp only [testEx3Matrix_apply]; split_ifs <;> first | rfl | omega)
    (fun b i' ↦ by simp only [testEx3Matrix_apply]; split_ifs <;> first | rfl | omega)

/-- The initial point of Example 3 is infeasible whenever `q ≥ 1`. -/
theorem testEx3Init_infeasible {q : ℕ} (hq : 1 ≤ q) :
    testEx3Matrix q *ᵥ (testEx3Init q).ofLp ≠ (testEx3Rhs q).ofLp := by
  intro h
  have hpair := mulVec_eq_pair2x3 (testEx3Matrix q)
    (fun r _ ↦ by simp only [testEx3Matrix_apply, show (2 * r.1) % 2 = 0 by omega,
      show (2 * r.1) / 2 = r.1 by omega, ite_true])
    (fun r _ ↦ by simp only [testEx3Matrix_apply, show (2 * r.1 + 1) % 2 ≠ 0 by omega,
      show (2 * r.1 + 1) / 2 = r.1 by omega, ite_false])
    (testEx3Init q).ofLp ⟨0, by omega⟩
  have h1 := congrFun h ⟨1, by omega⟩
  rw [show (testEx3Matrix q *ᵥ (testEx3Init q).ofLp) ⟨1, by omega⟩ =
      2 * (testEx3Init q).ofLp ⟨0, by omega⟩ - (testEx3Init q).ofLp ⟨1, by omega⟩ -
        3 * (testEx3Init q).ofLp ⟨2, by omega⟩ by simpa using hpair.2] at h1
  norm_num at h1
/-! #### Example 4 -/

/-- Objective function of Example 4 in dimension `n = 2 * m`. -/
def testEx4Obj (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) : ℝ :=
  (∑ k : Fin m, (x ⟨2 * k.1, by omega⟩ ^ 2 + x ⟨2 * k.1 + 1, by omega⟩ ^ 6)) - 1
theorem testEx4Obj_def (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) : testEx4Obj m x =
    (∑ k : Fin m, (x ⟨2 * k.1, by omega⟩ ^ 2 + x ⟨2 * k.1 + 1, by omega⟩ ^ 6)) - 1 := rfl
@[simp, grind =]
theorem testEx4Obj_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) : testEx4Obj m x =
    (∑ k : Fin m, (x.ofLp ⟨2 * k.1, by omega⟩ ^ 2 + x.ofLp ⟨2 * k.1 + 1, by omega⟩ ^ 6)) - 1 := rfl

/-- Constraint matrix of Example 4 (`x_{2i} + x_{2i+1} = 1`). -/
def testEx4Matrix (m : ℕ) : Matrix (Fin m) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j ↦ if j.1 = 2 * i.1 ∨ j.1 = 2 * i.1 + 1 then 1 else 0
theorem testEx4Matrix_def (m : ℕ) : testEx4Matrix m =
    Matrix.of fun i j ↦ if j.1 = 2 * i.1 ∨ j.1 = 2 * i.1 + 1 then 1 else 0 := rfl
@[simp, grind =]
theorem testEx4Matrix_apply (m : ℕ) (i : Fin m) (j : Fin (2 * m)) :
    testEx4Matrix m i j = if j.1 = 2 * i.1 ∨ j.1 = 2 * i.1 + 1 then 1 else 0 := rfl

/-- Right-hand side vector of Example 4 (`1` in every coordinate). -/
def testEx4Rhs (m : ℕ) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun _ ↦ 1
theorem testEx4Rhs_def (m : ℕ) : testEx4Rhs m = WithLp.toLp 2 fun _ : Fin m ↦ 1 := rfl
@[simp, grind =]
theorem testEx4Rhs_apply (m : ℕ) (i : Fin m) : (testEx4Rhs m).ofLp i = 1 := rfl

/-- Initial point of Example 4 (`1` in every coordinate). -/
def testEx4Init (m : ℕ) : EuclideanSpace ℝ (Fin (2 * m)) := WithLp.toLp 2 fun _ ↦ 1
theorem testEx4Init_def (m : ℕ) : testEx4Init m = WithLp.toLp 2 fun _ : Fin (2 * m) ↦ 1 := rfl
@[simp, grind =]
theorem testEx4Init_apply (m : ℕ) (j : Fin (2 * m)) : (testEx4Init m).ofLp j = 1 := rfl

/-- The constraint matrix of Example 4 has full row rank for every `m`. -/
theorem testEx4Matrix_transpose_mulVec_injective (m : ℕ) :
    Function.Injective (testEx4Matrix m)ᵀ.mulVec :=
  transpose_mulVec_injective_of_pivot (testEx4Matrix m) (fun i ↦ 2 * i.1) (fun i ↦ by omega) 1
    one_ne_zero (fun i i' ↦ by simp only [testEx4Matrix_apply]; split_ifs <;> first | rfl | omega)

/-- The initial point of Example 4 is infeasible whenever `m ≥ 1`. -/
theorem testEx4Init_infeasible {m : ℕ} (hm : 1 ≤ m) :
    testEx4Matrix m *ᵥ (testEx4Init m).ofLp ≠ (testEx4Rhs m).ofLp := by
  intro h
  have h0 := congrFun h ⟨0, by omega⟩
  rw [mulVec_eq_add_pair_of_block1x2 (testEx4Matrix m) 1 1 (fun i' j' ↦ by
    simp only [testEx4Matrix_apply]; split_ifs <;> first | rfl | omega)] at h0
  norm_num at h0
/-! #### Example 5 -/

/-- Objective function of Example 5 in dimension `n = 2 * m`. -/
def testEx5Obj (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) : ℝ :=
  (∑ k : Fin m, ((x ⟨2 * k.1, by omega⟩ - 2) ^ 4 + 2 * (x ⟨2 * k.1 + 1, by omega⟩ - 1) ^ 6)) - 5
theorem testEx5Obj_def (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) : testEx5Obj m x =
    (∑ k : Fin m,
      ((x ⟨2 * k.1, by omega⟩ - 2) ^ 4 + 2 * (x ⟨2 * k.1 + 1, by omega⟩ - 1) ^ 6)) - 5 := rfl
@[simp, grind =]
theorem testEx5Obj_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) : testEx5Obj m x =
    (∑ k : Fin m, ((x.ofLp ⟨2 * k.1, by omega⟩ - 2) ^ 4 +
      2 * (x.ofLp ⟨2 * k.1 + 1, by omega⟩ - 1) ^ 6)) - 5 := rfl

/-- Constraint matrix of Example 5 (`x_{2i} + 4 x_{2i+1} = 3`). -/
def testEx5Matrix (m : ℕ) : Matrix (Fin m) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j ↦ if j.1 = 2 * i.1 then 1 else if j.1 = 2 * i.1 + 1 then 4 else 0
theorem testEx5Matrix_def (m : ℕ) : testEx5Matrix m =
    Matrix.of fun i j ↦ if j.1 = 2 * i.1 then 1 else if j.1 = 2 * i.1 + 1 then 4 else 0 := rfl
@[simp, grind =]
theorem testEx5Matrix_apply (m : ℕ) (i : Fin m) (j : Fin (2 * m)) : testEx5Matrix m i j =
    if j.1 = 2 * i.1 then 1 else if j.1 = 2 * i.1 + 1 then 4 else 0 := rfl

/-- Right-hand side vector of Example 5 (`3` in every coordinate). -/
def testEx5Rhs (m : ℕ) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun _ ↦ 3
theorem testEx5Rhs_def (m : ℕ) : testEx5Rhs m = WithLp.toLp 2 fun _ : Fin m ↦ 3 := rfl
@[simp, grind =]
theorem testEx5Rhs_apply (m : ℕ) (i : Fin m) : (testEx5Rhs m).ofLp i = 3 := rfl

/-- Initial point of Example 5: `(-1, 1, -1, 1, ...)`. -/
def testEx5Init (m : ℕ) : EuclideanSpace ℝ (Fin (2 * m)) :=
  WithLp.toLp 2 fun j ↦ if j.1 % 2 = 0 then -1 else 1
theorem testEx5Init_def (m : ℕ) :
    testEx5Init m = WithLp.toLp 2 fun j : Fin (2 * m) ↦ if j.1 % 2 = 0 then -1 else 1 := rfl
@[simp, grind =]
theorem testEx5Init_apply (m : ℕ) (j : Fin (2 * m)) :
    (testEx5Init m).ofLp j = if j.1 % 2 = 0 then -1 else 1 := rfl

/-- The constraint matrix of Example 5 has full row rank for every `m`. -/
theorem testEx5Matrix_transpose_mulVec_injective (m : ℕ) :
    Function.Injective (testEx5Matrix m)ᵀ.mulVec :=
  transpose_mulVec_injective_of_pivot (testEx5Matrix m) (fun i ↦ 2 * i.1) (fun i ↦ by omega) 1
    one_ne_zero (fun i i' ↦ by simp only [testEx5Matrix_apply]; split_ifs <;> first | rfl | omega)

/-- The initial point of Example 5 is feasible for every `m`. -/
theorem testEx5Init_feasible (m : ℕ) :
    testEx5Matrix m *ᵥ (testEx5Init m).ofLp = (testEx5Rhs m).ofLp := by
  ext i
  rw [mulVec_eq_add_pair_of_block1x2 (testEx5Matrix m) 1 4 (fun _ _ ↦ rfl)]
  have h0 : (2 * i.1) % 2 = 0 := by omega
  have h1 : (2 * i.1 + 1) % 2 ≠ 0 := by omega
  simp only [testEx5Init_apply, testEx5Rhs_apply, h0, h1, ite_true, ite_false]
  norm_num

/-! #### Example 6 -/

/-- Objective function of Example 6 in dimension `n = 3 * q`. -/
def testEx6Obj (q : ℕ) (x : EuclideanSpace ℝ (Fin (3 * q))) : ℝ :=
  ∑ k : Fin q,
    (x ⟨3 * k.1, by omega⟩ ^ 2 + x ⟨3 * k.1 + 1, by omega⟩ ^ 4 + x ⟨3 * k.1 + 2, by omega⟩ ^ 6)
theorem testEx6Obj_def (q : ℕ) (x : EuclideanSpace ℝ (Fin (3 * q))) : testEx6Obj q x =
    ∑ k : Fin q, (x ⟨3 * k.1, by omega⟩ ^ 2 +
      x ⟨3 * k.1 + 1, by omega⟩ ^ 4 + x ⟨3 * k.1 + 2, by omega⟩ ^ 6) := rfl
@[simp, grind =]
theorem testEx6Obj_apply (q : ℕ) (x : EuclideanSpace ℝ (Fin (3 * q))) : testEx6Obj q x =
    ∑ k : Fin q, (x.ofLp ⟨3 * k.1, by omega⟩ ^ 2 +
      x.ofLp ⟨3 * k.1 + 1, by omega⟩ ^ 4 + x.ofLp ⟨3 * k.1 + 2, by omega⟩ ^ 6) := rfl

/-- Constraint matrix of Example 6 (identical to Example 3). -/
def testEx6Matrix (q : ℕ) : Matrix (Fin (2 * q)) (Fin (3 * q)) ℝ := testEx3Matrix q
theorem testEx6Matrix_def (q : ℕ) : testEx6Matrix q = testEx3Matrix q := rfl
@[simp, grind =]
theorem testEx6Matrix_apply (q : ℕ) (i : Fin (2 * q)) (j : Fin (3 * q)) : testEx6Matrix q i j =
    if i.1 % 2 = 0 then
      if j.1 = 3 * (i.1 / 2) then 1 else if j.1 = 3 * (i.1 / 2) + 1 then 2
      else if j.1 = 3 * (i.1 / 2) + 2 then 1 else 0
    else
      if j.1 = 3 * (i.1 / 2) then 2 else if j.1 = 3 * (i.1 / 2) + 1 then -1
      else if j.1 = 3 * (i.1 / 2) + 2 then -3 else 0 := rfl

/-- Right-hand side vector of Example 6 (`(1, 4, 1, 4, ...)`). -/
def testEx6Rhs (q : ℕ) : EuclideanSpace ℝ (Fin (2 * q)) := testEx3Rhs q
theorem testEx6Rhs_def (q : ℕ) : testEx6Rhs q = testEx3Rhs q := rfl
@[simp, grind =]
theorem testEx6Rhs_apply (q : ℕ) (i : Fin (2 * q)) :
    (testEx6Rhs q).ofLp i = if i.1 % 2 = 0 then 1 else 4 := rfl

/-- Initial point of Example 6: `(2, 0, ..., 0)`. -/
def testEx6Init (q : ℕ) : EuclideanSpace ℝ (Fin (3 * q)) :=
  WithLp.toLp 2 fun j ↦ if j.1 = 0 then 2 else 0
theorem testEx6Init_def (q : ℕ) :
    testEx6Init q = WithLp.toLp 2 fun j : Fin (3 * q) ↦ if j.1 = 0 then 2 else 0 := rfl
@[simp, grind =]
theorem testEx6Init_apply (q : ℕ) (j : Fin (3 * q)) :
    (testEx6Init q).ofLp j = if j.1 = 0 then 2 else 0 := rfl

/-- The constraint matrix of Example 6 has full row rank for every `q`. -/
theorem testEx6Matrix_transpose_mulVec_injective (q : ℕ) :
    Function.Injective (testEx6Matrix q)ᵀ.mulVec := testEx3Matrix_transpose_mulVec_injective q

/-- The initial point of Example 6 is infeasible whenever `q ≥ 1`. -/
theorem testEx6Init_infeasible {q : ℕ} (hq : 1 ≤ q) :
    testEx6Matrix q *ᵥ (testEx6Init q).ofLp ≠ (testEx6Rhs q).ofLp := by
  intro h
  have hpair := mulVec_eq_pair2x3 (testEx6Matrix q)
    (fun r _ ↦ by simp only [testEx6Matrix_apply, show (2 * r.1) % 2 = 0 by omega,
      show (2 * r.1) / 2 = r.1 by omega, ite_true])
    (fun r _ ↦ by simp only [testEx6Matrix_apply, show (2 * r.1 + 1) % 2 ≠ 0 by omega,
      show (2 * r.1 + 1) / 2 = r.1 by omega, ite_false])
    (testEx6Init q).ofLp ⟨0, by omega⟩
  have h0 := congrFun h ⟨0, by omega⟩
  rw [show (testEx6Matrix q *ᵥ (testEx6Init q).ofLp) ⟨0, by omega⟩ =
      (testEx6Init q).ofLp ⟨0, by omega⟩ + 2 * (testEx6Init q).ofLp ⟨1, by omega⟩ +
        (testEx6Init q).ofLp ⟨2, by omega⟩ by simpa using hpair.1] at h0
  norm_num at h0

/-! #### Example 7 -/

/-- Objective function of Example 7 in dimension `n = 2 * m`. -/
def testEx7Obj (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) : ℝ :=
  ∑ k : Fin m, (x ⟨2 * k.1, by omega⟩ ^ 4 + 3 * x ⟨2 * k.1 + 1, by omega⟩ ^ 2)
theorem testEx7Obj_def (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) : testEx7Obj m x =
    ∑ k : Fin m, (x ⟨2 * k.1, by omega⟩ ^ 4 + 3 * x ⟨2 * k.1 + 1, by omega⟩ ^ 2) := rfl
@[simp, grind =]
theorem testEx7Obj_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) : testEx7Obj m x =
    ∑ k : Fin m, (x.ofLp ⟨2 * k.1, by omega⟩ ^ 4 + 3 * x.ofLp ⟨2 * k.1 + 1, by omega⟩ ^ 2) := rfl

/-- Constraint matrix of Example 7 (`x_{2i} + x_{2i+1} = 4`). -/
def testEx7Matrix (m : ℕ) : Matrix (Fin m) (Fin (2 * m)) ℝ := testEx1Matrix m
theorem testEx7Matrix_def (m : ℕ) : testEx7Matrix m = testEx1Matrix m := rfl
@[simp, grind =]
theorem testEx7Matrix_apply (m : ℕ) (i : Fin m) (j : Fin (2 * m)) :
    testEx7Matrix m i j = if j.1 = 2 * i.1 ∨ j.1 = 2 * i.1 + 1 then 1 else 0 := rfl

/-- Right-hand side vector of Example 7 (`4` in every coordinate). -/
def testEx7Rhs (m : ℕ) : EuclideanSpace ℝ (Fin m) := testEx1Rhs m
theorem testEx7Rhs_def (m : ℕ) : testEx7Rhs m = testEx1Rhs m := rfl
@[simp, grind =]
theorem testEx7Rhs_apply (m : ℕ) (i : Fin m) : (testEx7Rhs m).ofLp i = 4 := rfl

/-- Initial point of Example 7: `(2, 2, 0, ..., 0)`. -/
def testEx7Init (m : ℕ) : EuclideanSpace ℝ (Fin (2 * m)) :=
  WithLp.toLp 2 fun j ↦ if j.1 < 2 then 2 else 0
theorem testEx7Init_def (m : ℕ) :
    testEx7Init m = WithLp.toLp 2 fun j : Fin (2 * m) ↦ if j.1 < 2 then 2 else 0 := rfl
@[simp, grind =]
theorem testEx7Init_apply (m : ℕ) (j : Fin (2 * m)) :
    (testEx7Init m).ofLp j = if j.1 < 2 then 2 else 0 := rfl

/-- The constraint matrix of Example 7 has full row rank for every `m`. -/
theorem testEx7Matrix_transpose_mulVec_injective (m : ℕ) :
    Function.Injective (testEx7Matrix m)ᵀ.mulVec := testEx1Matrix_transpose_mulVec_injective m

/-- At `m = 1` (`n = 2`), the initial point `(2, 2)` of Example 7 is feasible. -/
theorem testEx7Init_feasible_one :
    testEx7Matrix 1 *ᵥ (testEx7Init 1).ofLp = (testEx7Rhs 1).ofLp := by
  ext i
  rw [mulVec_eq_add_pair_of_block1x2 (testEx7Matrix 1) 1 1 (fun i' j' ↦ by
    simp only [testEx7Matrix_apply]; split_ifs <;> first | rfl | omega)]
  have hi : i.1 = 0 := Nat.lt_one_iff.mp i.2
  simp only [testEx7Init_apply, testEx7Rhs_apply, hi]
  norm_num

/-- For `m ≥ 2` (`n ≥ 4`), the initial point `(2, 2, 0, ..., 0)` of Example 7 is infeasible. -/
theorem testEx7Init_infeasible {m : ℕ} (hm : 2 ≤ m) :
    testEx7Matrix m *ᵥ (testEx7Init m).ofLp ≠ (testEx7Rhs m).ofLp := by
  intro h
  have h1 := congrFun h ⟨1, by omega⟩
  rw [mulVec_eq_add_pair_of_block1x2 (testEx7Matrix m) 1 1 (fun i' j' ↦ by
    simp only [testEx7Matrix_apply]; split_ifs <;> first | rfl | omega)] at h1
  norm_num at h1

/-! #### Example 8 -/

/-- Objective function of Example 8 in dimension `n = 3 * q`. -/
def testEx8Obj (q : ℕ) (x : EuclideanSpace ℝ (Fin (3 * q))) : ℝ := ∑ k : Fin q,
  (x ⟨3 * k.1, by omega⟩ ^ 2 + x ⟨3 * k.1, by omega⟩ ^ 2 * x ⟨3 * k.1 + 2, by omega⟩ ^ 2 +
    2 * x ⟨3 * k.1, by omega⟩ * x ⟨3 * k.1 + 1, by omega⟩ + x ⟨3 * k.1 + 1, by omega⟩ ^ 4 +
    8 * x ⟨3 * k.1 + 1, by omega⟩)
theorem testEx8Obj_def (q : ℕ) (x : EuclideanSpace ℝ (Fin (3 * q))) : testEx8Obj q x =
    ∑ k : Fin q, (x ⟨3 * k.1, by omega⟩ ^ 2 +
      x ⟨3 * k.1, by omega⟩ ^ 2 * x ⟨3 * k.1 + 2, by omega⟩ ^ 2 +
      2 * x ⟨3 * k.1, by omega⟩ * x ⟨3 * k.1 + 1, by omega⟩ +
      x ⟨3 * k.1 + 1, by omega⟩ ^ 4 + 8 * x ⟨3 * k.1 + 1, by omega⟩) := rfl
@[simp, grind =]
theorem testEx8Obj_apply (q : ℕ) (x : EuclideanSpace ℝ (Fin (3 * q))) : testEx8Obj q x =
    ∑ k : Fin q, (x.ofLp ⟨3 * k.1, by omega⟩ ^ 2 +
      x.ofLp ⟨3 * k.1, by omega⟩ ^ 2 * x.ofLp ⟨3 * k.1 + 2, by omega⟩ ^ 2 +
      2 * x.ofLp ⟨3 * k.1, by omega⟩ * x.ofLp ⟨3 * k.1 + 1, by omega⟩ +
      x.ofLp ⟨3 * k.1 + 1, by omega⟩ ^ 4 + 8 * x.ofLp ⟨3 * k.1 + 1, by omega⟩) := rfl

/-- Constraint matrix of Example 8 (`2 x_{3i} + 5 x_{3i+1} + x_{3i+2} = 3`). -/
def testEx8Matrix (q : ℕ) : Matrix (Fin q) (Fin (3 * q)) ℝ :=
  Matrix.of fun i j ↦ if j.1 = 3 * i.1 then 2 else if j.1 = 3 * i.1 + 1 then 5
    else if j.1 = 3 * i.1 + 2 then 1 else 0
theorem testEx8Matrix_def (q : ℕ) : testEx8Matrix q = Matrix.of fun i j ↦
    if j.1 = 3 * i.1 then 2 else if j.1 = 3 * i.1 + 1 then 5
    else if j.1 = 3 * i.1 + 2 then 1 else 0 := rfl
@[simp, grind =]
theorem testEx8Matrix_apply (q : ℕ) (i : Fin q) (j : Fin (3 * q)) : testEx8Matrix q i j =
    if j.1 = 3 * i.1 then 2 else if j.1 = 3 * i.1 + 1 then 5
    else if j.1 = 3 * i.1 + 2 then 1 else 0 := rfl

/-- Right-hand side vector of Example 8 (`3` in every coordinate). -/
def testEx8Rhs (q : ℕ) : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 fun _ ↦ 3
theorem testEx8Rhs_def (q : ℕ) : testEx8Rhs q = WithLp.toLp 2 fun _ : Fin q ↦ 3 := rfl
@[simp, grind =]
theorem testEx8Rhs_apply (q : ℕ) (i : Fin q) : (testEx8Rhs q).ofLp i = 3 := rfl

/-- Initial point of Example 8: `(1.5, 0, ..., 0)`. -/
noncomputable def testEx8Init (q : ℕ) : EuclideanSpace ℝ (Fin (3 * q)) :=
  WithLp.toLp 2 fun j ↦ if j.1 = 0 then 3 / 2 else 0
theorem testEx8Init_def (q : ℕ) :
    testEx8Init q = WithLp.toLp 2 fun j : Fin (3 * q) ↦ if j.1 = 0 then 3 / 2 else 0 := rfl
@[simp, grind =]
theorem testEx8Init_apply (q : ℕ) (j : Fin (3 * q)) :
    (testEx8Init q).ofLp j = if j.1 = 0 then 3 / 2 else 0 := rfl

/-- The constraint matrix of Example 8 has full row rank for every `q`. -/
theorem testEx8Matrix_transpose_mulVec_injective (q : ℕ) :
    Function.Injective (testEx8Matrix q)ᵀ.mulVec :=
  transpose_mulVec_injective_of_pivot (testEx8Matrix q) (fun i ↦ 3 * i.1 + 2)
    (fun i ↦ by omega) 1 one_ne_zero
    (fun i i' ↦ by simp only [testEx8Matrix_apply]; split_ifs <;> first | rfl | omega)

/-- At `q = 1` (`n = 3`), the initial point `(1.5, 0, 0)` of Example 8 is feasible. -/
theorem testEx8Init_feasible_one :
    testEx8Matrix 1 *ᵥ (testEx8Init 1).ofLp = (testEx8Rhs 1).ofLp := by
  ext i
  rw [mulVec_eq_add_triple_of_block1x3 rfl (testEx8Matrix 1) 2 5 1 (fun _ _ ↦ rfl)]
  have hi : i.1 = 0 := Nat.lt_one_iff.mp i.2
  simp only [testEx8Init_apply, testEx8Rhs_apply, hi]
  norm_num

/-- For `q ≥ 2` (`n ≥ 6`), the initial point `(1.5, 0, ..., 0)` of Example 8 is infeasible. -/
theorem testEx8Init_infeasible {q : ℕ} (hq : 2 ≤ q) :
    testEx8Matrix q *ᵥ (testEx8Init q).ofLp ≠ (testEx8Rhs q).ofLp := by
  intro h
  have h1 := congrFun h ⟨1, by omega⟩
  rw [mulVec_eq_add_triple_of_block1x3 rfl (testEx8Matrix q) 2 5 1 (fun _ _ ↦ rfl)] at h1
  norm_num at h1

/-! #### Example 9 -/

/-- Objective function of Example 9 in dimension `n = 2 * m`. -/
def testEx9Obj (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) : ℝ :=
  ∑ k : Fin m, (x ⟨2 * k.1, by omega⟩ ^ 4 + 10 * x ⟨2 * k.1 + 1, by omega⟩ ^ 6)
theorem testEx9Obj_def (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) : testEx9Obj m x =
    ∑ k : Fin m, (x ⟨2 * k.1, by omega⟩ ^ 4 + 10 * x ⟨2 * k.1 + 1, by omega⟩ ^ 6) := rfl
@[simp, grind =]
theorem testEx9Obj_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) : testEx9Obj m x =
    ∑ k : Fin m,
      (x.ofLp ⟨2 * k.1, by omega⟩ ^ 4 + 10 * x.ofLp ⟨2 * k.1 + 1, by omega⟩ ^ 6) := rfl

/-- Constraint matrix of Example 9 (`x_{2i} + x_{2i+1} = 4`). -/
def testEx9Matrix (m : ℕ) : Matrix (Fin m) (Fin (2 * m)) ℝ := testEx1Matrix m
theorem testEx9Matrix_def (m : ℕ) : testEx9Matrix m = testEx1Matrix m := rfl
@[simp, grind =]
theorem testEx9Matrix_apply (m : ℕ) (i : Fin m) (j : Fin (2 * m)) :
    testEx9Matrix m i j = if j.1 = 2 * i.1 ∨ j.1 = 2 * i.1 + 1 then 1 else 0 := rfl

/-- Right-hand side vector of Example 9 (`4` in every coordinate). -/
def testEx9Rhs (m : ℕ) : EuclideanSpace ℝ (Fin m) := testEx1Rhs m
theorem testEx9Rhs_def (m : ℕ) : testEx9Rhs m = testEx1Rhs m := rfl
@[simp, grind =]
theorem testEx9Rhs_apply (m : ℕ) (i : Fin m) : (testEx9Rhs m).ofLp i = 4 := rfl

/-- Initial point of Example 9 (`2` in every coordinate). -/
def testEx9Init (m : ℕ) : EuclideanSpace ℝ (Fin (2 * m)) := testEx1Init m
theorem testEx9Init_def (m : ℕ) : testEx9Init m = testEx1Init m := rfl
@[simp, grind =]
theorem testEx9Init_apply (m : ℕ) (j : Fin (2 * m)) : (testEx9Init m).ofLp j = 2 := rfl

/-- The constraint matrix of Example 9 has full row rank for every `m`. -/
theorem testEx9Matrix_transpose_mulVec_injective (m : ℕ) :
    Function.Injective (testEx9Matrix m)ᵀ.mulVec := testEx1Matrix_transpose_mulVec_injective m

/-- The initial point of Example 9 is feasible for every `m`. -/
theorem testEx9Init_feasible (m : ℕ) :
    testEx9Matrix m *ᵥ (testEx9Init m).ofLp = (testEx9Rhs m).ofLp := testEx1Init_feasible m

/-! #### Example 10 -/

/-- Objective function of Example 10 in dimension `n = 3 * q`. -/
def testEx10Obj (q : ℕ) (x : EuclideanSpace ℝ (Fin (3 * q))) : ℝ :=
  ∑ k : Fin q,
    (x ⟨3 * k.1, by omega⟩ ^ 8 + x ⟨3 * k.1 + 1, by omega⟩ ^ 6 + x ⟨3 * k.1 + 2, by omega⟩ ^ 2)
theorem testEx10Obj_def (q : ℕ) (x : EuclideanSpace ℝ (Fin (3 * q))) : testEx10Obj q x =
    ∑ k : Fin q, (x ⟨3 * k.1, by omega⟩ ^ 8 +
      x ⟨3 * k.1 + 1, by omega⟩ ^ 6 + x ⟨3 * k.1 + 2, by omega⟩ ^ 2) := rfl
@[simp, grind =]
theorem testEx10Obj_apply (q : ℕ) (x : EuclideanSpace ℝ (Fin (3 * q))) : testEx10Obj q x =
    ∑ k : Fin q, (x.ofLp ⟨3 * k.1, by omega⟩ ^ 8 +
      x.ofLp ⟨3 * k.1 + 1, by omega⟩ ^ 6 + x.ofLp ⟨3 * k.1 + 2, by omega⟩ ^ 2) := rfl

/-- Constraint matrix of Example 10 (`x_{3i} + 2 x_{3i+1} + 2 x_{3i+2} = 1`). -/
def testEx10Matrix (q : ℕ) : Matrix (Fin q) (Fin (3 * q)) ℝ :=
  Matrix.of fun i j ↦ if j.1 = 3 * i.1 then 1 else if j.1 = 3 * i.1 + 1 then 2
    else if j.1 = 3 * i.1 + 2 then 2 else 0
theorem testEx10Matrix_def (q : ℕ) : testEx10Matrix q = Matrix.of fun i j ↦
    if j.1 = 3 * i.1 then 1 else if j.1 = 3 * i.1 + 1 then 2
    else if j.1 = 3 * i.1 + 2 then 2 else 0 := rfl
@[simp, grind =]
theorem testEx10Matrix_apply (q : ℕ) (i : Fin q) (j : Fin (3 * q)) : testEx10Matrix q i j =
    if j.1 = 3 * i.1 then 1 else if j.1 = 3 * i.1 + 1 then 2
    else if j.1 = 3 * i.1 + 2 then 2 else 0 := rfl

/-- Right-hand side vector of Example 10 (`1` in every coordinate). -/
def testEx10Rhs (q : ℕ) : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 fun _ ↦ 1
theorem testEx10Rhs_def (q : ℕ) : testEx10Rhs q = WithLp.toLp 2 fun _ : Fin q ↦ 1 := rfl
@[simp, grind =]
theorem testEx10Rhs_apply (q : ℕ) (i : Fin q) : (testEx10Rhs q).ofLp i = 1 := rfl

/-- Initial point of Example 10: `(1, 0, 0, 1, 0, 0, ...)`. -/
def testEx10Init (q : ℕ) : EuclideanSpace ℝ (Fin (3 * q)) :=
  WithLp.toLp 2 fun j ↦ if j.1 % 3 = 0 then 1 else 0
theorem testEx10Init_def (q : ℕ) :
    testEx10Init q = WithLp.toLp 2 fun j : Fin (3 * q) ↦ if j.1 % 3 = 0 then 1 else 0 := rfl
@[simp, grind =]
theorem testEx10Init_apply (q : ℕ) (j : Fin (3 * q)) :
    (testEx10Init q).ofLp j = if j.1 % 3 = 0 then 1 else 0 := rfl

/-- The constraint matrix of Example 10 has full row rank for every `q`. -/
theorem testEx10Matrix_transpose_mulVec_injective (q : ℕ) :
    Function.Injective (testEx10Matrix q)ᵀ.mulVec :=
  transpose_mulVec_injective_of_pivot (testEx10Matrix q) (fun i ↦ 3 * i.1) (fun i ↦ by omega) 1
    one_ne_zero (fun i i' ↦ by simp only [testEx10Matrix_apply]; split_ifs <;> first | rfl | omega)

/-- The initial point of Example 10 is feasible for every `q`. -/
theorem testEx10Init_feasible (q : ℕ) :
    testEx10Matrix q *ᵥ (testEx10Init q).ofLp = (testEx10Rhs q).ofLp := by
  ext i
  rw [mulVec_eq_add_triple_of_block1x3 rfl (testEx10Matrix q) 1 2 2 (fun _ _ ↦ rfl)]
  have h0 : (3 * i.1) % 3 = 0 := by omega
  have h1 : (3 * i.1 + 1) % 3 ≠ 0 := by omega
  have h2 : (3 * i.1 + 2) % 3 ≠ 0 := by omega
  simp only [testEx10Init_apply, testEx10Rhs_apply, h0, h1, h2, ite_true, ite_false]
  norm_num

end TestProblems

end Papers.arxiv_2005_05965
