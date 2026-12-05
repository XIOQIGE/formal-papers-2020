module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamideh Sadat Fazael Ardakani, Sajad Daei,
   Farzan Haddadi, "Multi-weight Nuclear Norm Minimization for Low-rank Matrix Recovery in
   Presence of Subspace Prior Information", arXiv:2005.10878 (v2),
   https://arxiv.org/abs/2005.10878, DOI: https://doi.org/10.1109/TSP.2022.3169896. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_10878.PrincipalBases

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# QR Factorization and Spectral Norm of Multi-Weight Matrices (Appendix A-A)

This module formalizes the block-QR factorization of the subspace-weighting operators
`Q_{\widetilde{\mathcal{U}}_{r'}}` and `Q_{\widetilde{\mathcal{V}}_{r'}}` from Appendix A-A
(`multiweight_main.tex`, `arXiv:2005.10878v2`, Eqs. (27)–(34)), including the exact repaired
orthogonal factor `orthFactorO`, the block upper-triangular factor `upperFactorL`, low-rank
coordinate compression, and spectral norm identities under standard Lean axioms.

## Main declarations

- **Weight splitting and diagonal factor**:
  `Papers.arxiv_2005_10878.splitWeights1`, `Papers.arxiv_2005_10878.splitWeights2`,
  `Papers.arxiv_2005_10878.combineWeights`, `Papers.arxiv_2005_10878.deltaDiag`,
  `Papers.arxiv_2005_10878.diagL12Entry`, `Papers.arxiv_2005_10878.diagL22Entry`.
- **Adapted-basis representation and QR factors**:
  `Papers.arxiv_2005_10878.qMiddleMatrix`,
  `Papers.arxiv_2005_10878.multiWeightMatrix_eq_conj_qMiddle` (Eq. (27)),
  `Papers.arxiv_2005_10878.orthFactorO`, `Papers.arxiv_2005_10878.orthFactorOPaper`,
  `Papers.arxiv_2005_10878.orthFactorO_transpose_mul_self`,
  `Papers.arxiv_2005_10878.orthFactorO_mul_transpose_self`,
  `Papers.arxiv_2005_10878.not_orthogonal_orthFactorOPaper_fin_two`,
  `Papers.arxiv_2005_10878.upperFactorL` (Eq. (30)),
  `Papers.arxiv_2005_10878.orthFactorO_mul_upperFactorL`,
  `Papers.arxiv_2005_10878.multiWeightMatrix_eq_qr`,
  `Papers.arxiv_2005_10878.multiWeightMatrix_eq_qr_transpose`,
  `Papers.arxiv_2005_10878.multiWeightMatrix_mul_mul_eq_qr` (Eq. (33)).
- **Top-left block compression (Eq. (34)) and spectral norm (Eq. (31))**:
  `Papers.arxiv_2005_10878.topLeftBlock`, `Papers.arxiv_2005_10878.topLeftBlockEmbed`,
  `Papers.arxiv_2005_10878.basis_conj_lowRank_eq_topLeftBlockEmbed`,
  `Papers.arxiv_2005_10878.upperFactorL_mul_topLeftBlockEmbed_mul_transpose`,
  `Papers.arxiv_2005_10878.upperFactorL_mul_basis_conj_lowRank_mul_transpose`,
  `Papers.arxiv_2005_10878.multiWeightMatrix_mul_lowRank_mul_eq`,
  `Papers.arxiv_2005_10878.l2_opNorm_mul_left_of_orthogonal`,
  `Papers.arxiv_2005_10878.l2_opNorm_mul_right_of_orthogonal`,
  `Papers.arxiv_2005_10878.l2_opNorm_multiWeightMatrix_le_one`,
  `Papers.arxiv_2005_10878.l2_opNorm_multiWeightMatrix_eq_one`,
  `Papers.arxiv_2005_10878.l2_opNorm_multiWeightMatrix_lt_one_fin_one`,
  `Papers.arxiv_2005_10878.l2_opNorm_upperFactorL_le_one`,
  `Papers.arxiv_2005_10878.l2_opNorm_upperFactorL_eq_one`.

## Source correspondence

- `multiweight_main.tex` (`arXiv:2005.10878v2`):
  - Appendix A-A (Eqs. (27)–(34), L595–744).

## Formalization notes

- In Eq. (28) (`multiweight_main.tex`, L618–634), the `(2, 1)` block of `O_L` is printed with a
  `-` sign, making `O_L` symmetric rather than orthogonal
  (`not_orthogonal_orthFactorOPaper_fin_two`); the repaired `orthFactorO` uses `+` in block
  `(2, 1)` and falls back to the identity on zero-`\Delta_L` pairs.
- In Eq. (31) (`multiweight_main.tex`, L697–699), `\|Q\| = \|L\| = 1` requires `r' < n` (or
  weights attaining `1`): when `r' = n` and `\lambda = 0`, `Q = 0`
  (`l2_opNorm_multiWeightMatrix_lt_one_fin_one`).
-/

public section

noncomputable section

namespace Papers.arxiv_2005_10878

open Matrix Submodule
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Weight Splitting and Diagonal Factors -/

section WeightSplitting

/-- First `r` weights `\Lambda_1 \in \mathbb{R}^r` of a weight vector `lam : Fin r' → ℝ`
(`multiweight_main.tex`, L611–614). -/
def splitWeights1 {r r' : ℕ} (hr : r ≤ r') (lam : Fin r' → ℝ) : Fin r → ℝ :=
  fun i ↦ lam ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩

theorem splitWeights1_def {r r' : ℕ} (hr : r ≤ r') (lam : Fin r' → ℝ) :
    splitWeights1 hr lam = fun i ↦ lam ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ := by rfl

@[simp]
theorem splitWeights1_apply {r r' : ℕ} (hr : r ≤ r') (lam : Fin r' → ℝ) (i : Fin r) :
    splitWeights1 hr lam i = lam ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ := by rfl

/-- Remaining `r' - r` weights `\Lambda_2 \in \mathbb{R}^{r' - r}` of `lam : Fin r' → ℝ`
(`multiweight_main.tex`, L611–614). -/
def splitWeights2 (r : ℕ) {r' : ℕ} (lam : Fin r' → ℝ) : Fin (r' - r) → ℝ :=
  fun k ↦ lam ⟨r + k.1, by omega⟩

theorem splitWeights2_def (r : ℕ) {r' : ℕ} (lam : Fin r' → ℝ) :
    splitWeights2 r lam = fun k ↦ lam ⟨r + k.1, by omega⟩ := by rfl

@[simp]
theorem splitWeights2_apply (r : ℕ) {r' : ℕ} (lam : Fin r' → ℝ) (k : Fin (r' - r)) :
    splitWeights2 r lam k = lam ⟨r + k.1, by omega⟩ := by rfl

/-- Concatenation `[\Lambda_1, \Lambda_2] : Fin r' → ℝ` of principal and auxiliary weight vectors
(`multiweight_main.tex`, L611–614). -/
def combineWeights {r r' : ℕ} (lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) : Fin r' → ℝ :=
  fun j ↦ if hj : j.1 < r then lam1 ⟨j.1, hj⟩ else lam2 ⟨j.1 - r, by omega⟩

theorem combineWeights_def {r r' : ℕ} (lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) :
    combineWeights lam1 lam2 =
      fun j ↦ if hj : j.1 < r then lam1 ⟨j.1, hj⟩ else lam2 ⟨j.1 - r, by omega⟩ := by rfl

@[simp]
theorem combineWeights_apply {r r' : ℕ} (lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ)
    (j : Fin r') :
    combineWeights lam1 lam2 j =
      if hj : j.1 < r then lam1 ⟨j.1, hj⟩ else lam2 ⟨j.1 - r, by omega⟩ := by rfl

@[simp]
theorem combineWeights_splitWeights {r r' : ℕ} (hr : r ≤ r') (lam : Fin r' → ℝ) :
    combineWeights (splitWeights1 hr lam) (splitWeights2 r lam) = lam := by
  ext j
  simp only [combineWeights_apply, splitWeights1_apply, splitWeights2_apply]
  split_ifs with hj
  · rfl
  · congr 1
    ext
    dsimp
    omega

@[simp]
theorem splitWeights1_combineWeights {r r' : ℕ} (hr : r ≤ r')
    (lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) :
    splitWeights1 hr (combineWeights lam1 lam2) = lam1 := by
  ext i
  simp [i.2]

@[simp]
theorem splitWeights2_combineWeights {r r' : ℕ}
    (lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) :
    splitWeights2 r (combineWeights lam1 lam2) = lam2 := by
  ext k
  have hk : ¬ (r + k.1 < r) := by omega
  simp only [splitWeights2_apply, combineWeights_apply, hk, ↓reduceDIte]
  congr 1
  ext
  dsimp
  omega

/-- Diagonal entries `\Delta_L(i) := \sqrt{\lambda_1(i)^2 \cos^2 \theta(i) + \sin^2 \theta(i)}` of
`\Delta_L` (`multiweight_main.tex`, L636, L716). -/
def deltaDiag {r : ℕ} (θ lam1 : Fin r → ℝ) (i : Fin r) : ℝ :=
  Real.sqrt (lam1 i ^ 2 * Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2)

theorem deltaDiag_def {r : ℕ} (θ lam1 : Fin r → ℝ) (i : Fin r) :
    deltaDiag θ lam1 i = Real.sqrt (lam1 i ^ 2 * Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2) := by rfl

theorem deltaDiag_nonneg {r : ℕ} (θ lam1 : Fin r → ℝ) (i : Fin r) : 0 ≤ deltaDiag θ lam1 i :=
  Real.sqrt_nonneg _

theorem deltaDiag_sq {r : ℕ} (θ lam1 : Fin r → ℝ) (i : Fin r) :
    deltaDiag θ lam1 i ^ 2 = lam1 i ^ 2 * Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem deltaDiag_eq_zero_iff {r : ℕ} {θ lam1 : Fin r → ℝ} {i : Fin r} :
    deltaDiag θ lam1 i = 0 ↔ lam1 i = 0 ∧ Real.sin (θ i) = 0 := by
  rw [deltaDiag_def, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h
    have hs2 : Real.sin (θ i) ^ 2 = 0 := by
      nlinarith [sq_nonneg (lam1 i * Real.cos (θ i)), sq_nonneg (Real.sin (θ i))]
    have hs : Real.sin (θ i) = 0 := sq_eq_zero_iff.mp hs2
    have hc2 : Real.cos (θ i) ^ 2 = 1 := by linarith [Real.cos_sq_add_sin_sq (θ i)]
    have ha2 : lam1 i ^ 2 = 0 := by nlinarith
    exact ⟨sq_eq_zero_iff.mp ha2, hs⟩
  · rintro ⟨ha, hs⟩
    simp [ha, hs]

theorem deltaDiag_le_one {r : ℕ} {θ lam1 : Fin r → ℝ} {i : Fin r}
    (hlam : lam1 i ∈ Set.Icc 0 1) : deltaDiag θ lam1 i ≤ 1 := by
  rw [deltaDiag_def, Real.sqrt_le_one]
  have ha2 : lam1 i ^ 2 ≤ 1 := by nlinarith [hlam.1, hlam.2]
  nlinarith [Real.cos_sq_add_sin_sq (θ i), sq_nonneg (Real.cos (θ i))]

end WeightSplitting

/-! ### 2. Adapted-Basis Matrix and QR Factorization (Appendix A-A, Eqs. (27)–(30)) -/

section QRFactorization

/-- Symmetric block matrix inside Eq. (27) (`multiweight_main.tex`, L595–609) representing
`Q_{\widetilde{\mathcal{U}}_{r'}}` in the adapted basis `B`. -/
def qMiddleMatrix (n r r' : ℕ) (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hi1 : i.1 < r then
      if j.1 = i.1 then
        lam1 ⟨i.1, hi1⟩ * Real.cos (θ ⟨i.1, hi1⟩) ^ 2 + Real.sin (θ ⟨i.1, hi1⟩) ^ 2
      else if j.1 = r + i.1 then
        (1 - lam1 ⟨i.1, hi1⟩) * Real.sin (θ ⟨i.1, hi1⟩) * Real.cos (θ ⟨i.1, hi1⟩)
      else 0
    else if hi2 : i.1 < 2 * r then
      if j.1 = i.1 - r then
        (1 - lam1 ⟨i.1 - r, by omega⟩) * Real.sin (θ ⟨i.1 - r, by omega⟩) *
          Real.cos (θ ⟨i.1 - r, by omega⟩)
      else if j.1 = i.1 then
        lam1 ⟨i.1 - r, by omega⟩ * Real.sin (θ ⟨i.1 - r, by omega⟩) ^ 2 +
          Real.cos (θ ⟨i.1 - r, by omega⟩) ^ 2
      else 0
    else if hi3 : i.1 < r + r' then
      if j.1 = i.1 then lam2 ⟨i.1 - 2 * r, by omega⟩ else 0
    else
      if j.1 = i.1 then 1 else 0

theorem qMiddleMatrix_def (n r r' : ℕ) (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) :
    qMiddleMatrix n r r' θ lam1 lam2 =
      Matrix.of fun i j ↦
        if hi1 : i.1 < r then
          if j.1 = i.1 then
            lam1 ⟨i.1, hi1⟩ * Real.cos (θ ⟨i.1, hi1⟩) ^ 2 + Real.sin (θ ⟨i.1, hi1⟩) ^ 2
          else if j.1 = r + i.1 then
            (1 - lam1 ⟨i.1, hi1⟩) * Real.sin (θ ⟨i.1, hi1⟩) * Real.cos (θ ⟨i.1, hi1⟩)
          else 0
        else if hi2 : i.1 < 2 * r then
          if j.1 = i.1 - r then
            (1 - lam1 ⟨i.1 - r, by omega⟩) * Real.sin (θ ⟨i.1 - r, by omega⟩) *
              Real.cos (θ ⟨i.1 - r, by omega⟩)
          else if j.1 = i.1 then
            lam1 ⟨i.1 - r, by omega⟩ * Real.sin (θ ⟨i.1 - r, by omega⟩) ^ 2 +
              Real.cos (θ ⟨i.1 - r, by omega⟩) ^ 2
          else 0
        else if hi3 : i.1 < r + r' then
          if j.1 = i.1 then lam2 ⟨i.1 - 2 * r, by omega⟩ else 0
        else
          if j.1 = i.1 then 1 else 0 := by rfl

@[simp]
theorem qMiddleMatrix_apply (n r r' : ℕ) (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ)
    (i j : Fin n) :
    qMiddleMatrix n r r' θ lam1 lam2 i j =
      if hi1 : i.1 < r then
        if j.1 = i.1 then
          lam1 ⟨i.1, hi1⟩ * Real.cos (θ ⟨i.1, hi1⟩) ^ 2 + Real.sin (θ ⟨i.1, hi1⟩) ^ 2
        else if j.1 = r + i.1 then
          (1 - lam1 ⟨i.1, hi1⟩) * Real.sin (θ ⟨i.1, hi1⟩) * Real.cos (θ ⟨i.1, hi1⟩)
        else 0
      else if hi2 : i.1 < 2 * r then
        if j.1 = i.1 - r then
          (1 - lam1 ⟨i.1 - r, by omega⟩) * Real.sin (θ ⟨i.1 - r, by omega⟩) *
            Real.cos (θ ⟨i.1 - r, by omega⟩)
        else if j.1 = i.1 then
          lam1 ⟨i.1 - r, by omega⟩ * Real.sin (θ ⟨i.1 - r, by omega⟩) ^ 2 +
            Real.cos (θ ⟨i.1 - r, by omega⟩) ^ 2
        else 0
      else if hi3 : i.1 < r + r' then
        if j.1 = i.1 then lam2 ⟨i.1 - 2 * r, by omega⟩ else 0
      else
        if j.1 = i.1 then 1 else 0 := by rfl

private lemma sum_priorCoordMatrix_eq_single {n r r' : ℕ} (θ : Fin r → ℝ) (i : Fin n)
    (k₀ : Fin r') (hk₀ : ∀ k : Fin r', k ≠ k₀ → priorCoordMatrix n r r' θ i k = 0)
    (f : Fin r' → ℝ) :
    ∑ k : Fin r', priorCoordMatrix n r r' θ i k * f k =
      priorCoordMatrix n r r' θ i k₀ * f k₀ := by
  refine Finset.sum_eq_single k₀ (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k₀) h)
  rw [hk₀ k hk, zero_mul]

private lemma priorCoordMatrix_qMiddle_eq {n r r' : ℕ} (hr : r ≤ r')
    (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) :
    priorCoordMatrix n r r' θ * Matrix.diagonal (combineWeights lam1 lam2) *
        (priorCoordMatrix n r r' θ)ᵀ +
      (1 - priorCoordMatrix n r r' θ * (priorCoordMatrix n r r' θ)ᵀ) =
      qMiddleMatrix n r r' θ lam1 lam2 := by
  ext i j
  have h1 : (priorCoordMatrix n r r' θ * Matrix.diagonal (combineWeights lam1 lam2) *
        (priorCoordMatrix n r r' θ)ᵀ) i j =
      ∑ k : Fin r', priorCoordMatrix n r r' θ i k *
        (combineWeights lam1 lam2 k * priorCoordMatrix n r r' θ j k) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, mul_assoc]
  have h2 : (priorCoordMatrix n r r' θ * (priorCoordMatrix n r r' θ)ᵀ) i j =
      ∑ k : Fin r', priorCoordMatrix n r r' θ i k * priorCoordMatrix n r r' θ j k := by
    rw [Matrix.mul_apply]; rfl
  rw [Matrix.add_apply, Matrix.sub_apply, h1, h2, qMiddleMatrix_apply]
  by_cases hi1 : i.1 < r
  · have hri : r + i.1 ≠ i.1 := by omega
    let k₀ : Fin r' := ⟨i.1, Nat.lt_of_lt_of_le hi1 hr⟩
    have hk₀ : ∀ k : Fin r', k ≠ k₀ → priorCoordMatrix n r r' θ i k = 0 := fun k hk ↦ by
      have hkv : k.1 ≠ i.1 := fun heq ↦ hk (Fin.ext heq)
      simp only [priorCoordMatrix_apply]; split_ifs <;> first | rfl | omega
    rw [sum_priorCoordMatrix_eq_single θ i k₀ hk₀, sum_priorCoordMatrix_eq_single θ i k₀ hk₀]
    have hPik : priorCoordMatrix n r r' θ i k₀ = Real.cos (θ ⟨i.1, hi1⟩) := by
      simp [priorCoordMatrix_apply, k₀, hi1]
    have hcw : combineWeights lam1 lam2 k₀ = lam1 ⟨i.1, hi1⟩ := by
      simp [combineWeights_apply, k₀, hi1]
    rw [hPik, hcw]
    by_cases hij : j = i
    · subst hij
      rw [Matrix.one_apply_eq, hPik]
      simp only [hi1, ↓reduceDIte, ↓reduceIte]
      linear_combination -Real.cos_sq_add_sin_sq (θ ⟨j.1, hi1⟩)
    · have hji_v : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h)
      rw [Matrix.one_apply_ne (Ne.symm hij)]
      by_cases hjr : j.1 = r + i.1
      · have hr0 : r ≠ 0 := by omega
        have hPjk : priorCoordMatrix n r r' θ j k₀ = -Real.sin (θ ⟨i.1, hi1⟩) := by
          simp [priorCoordMatrix_apply, k₀, hi1, hjr, hr0]
        rw [hPjk]
        simp only [hi1, ↓reduceDIte, hjr, hri, ↓reduceIte]
        ring
      · have hPjk : priorCoordMatrix n r r' θ j k₀ = 0 := by
          simp [priorCoordMatrix_apply, k₀, hi1, hji_v, hjr]
        rw [hPjk]
        simp [hi1, hji_v, hjr]
  · by_cases hi2 : i.1 < 2 * r
    · have hr0 : r ≠ 0 := by omega
      let k₀ : Fin r' := ⟨i.1 - r, by omega⟩
      have hk₀ : ∀ k : Fin r', k ≠ k₀ → priorCoordMatrix n r r' θ i k = 0 := fun k hk ↦ by
        have hkv : k.1 ≠ i.1 - r := fun heq ↦ hk (Fin.ext heq)
        simp only [priorCoordMatrix_apply]; split_ifs <;> first | rfl | omega
      rw [sum_priorCoordMatrix_eq_single θ i k₀ hk₀, sum_priorCoordMatrix_eq_single θ i k₀ hk₀]
      have hk₀_lt : k₀.1 < r := by dsimp [k₀]; omega
      have hPik : priorCoordMatrix n r r' θ i k₀ = -Real.sin (θ ⟨i.1 - r, by omega⟩) := by
        have hne : i.1 ≠ i.1 - r := by omega
        have heq : r + (i.1 - r) = i.1 := by omega
        simp [priorCoordMatrix_apply, k₀, hk₀_lt, hne, heq]
      have hcw : combineWeights lam1 lam2 k₀ = lam1 ⟨i.1 - r, by omega⟩ := by
        simp [combineWeights_apply, k₀, hk₀_lt]
      rw [hPik, hcw]
      by_cases hij : j = i
      · subst hij
        have hne : j.1 ≠ j.1 - r := by omega
        rw [Matrix.one_apply_eq, hPik]
        simp only [hi1, hi2, ↓reduceDIte, hne, ↓reduceIte]
        linear_combination -Real.cos_sq_add_sin_sq (θ ⟨j.1 - r, by omega⟩)
      · have hji_v : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h)
        rw [Matrix.one_apply_ne (Ne.symm hij)]
        by_cases hjr : j.1 = i.1 - r
        · have hPjk : priorCoordMatrix n r r' θ j k₀ = Real.cos (θ ⟨i.1 - r, by omega⟩) := by
            simp [priorCoordMatrix_apply, k₀, hk₀_lt, hjr]
          rw [hPjk]
          simp only [hi1, hi2, ↓reduceDIte, hjr, ↓reduceIte]
          ring
        · have hne2 : j.1 ≠ r + (i.1 - r) := by omega
          have hPjk : priorCoordMatrix n r r' θ j k₀ = 0 := by
            simp [priorCoordMatrix_apply, k₀, hk₀_lt, hjr, hne2]
          rw [hPjk]
          simp [hi1, hi2, hjr, hji_v]
    · by_cases hi3 : i.1 < r + r'
      · let k₀ : Fin r' := ⟨i.1 - r, by omega⟩
        have hk₀ : ∀ k : Fin r', k ≠ k₀ → priorCoordMatrix n r r' θ i k = 0 := fun k hk ↦ by
          have hkv : k.1 ≠ i.1 - r := fun heq ↦ hk (Fin.ext heq)
          simp only [priorCoordMatrix_apply]; split_ifs <;> first | rfl | omega
        rw [sum_priorCoordMatrix_eq_single θ i k₀ hk₀, sum_priorCoordMatrix_eq_single θ i k₀ hk₀]
        have hk₀_nlt : ¬ (k₀.1 < r) := by dsimp [k₀]; omega
        have hPik : priorCoordMatrix n r r' θ i k₀ = -1 := by
          have heq : r + (i.1 - r) = i.1 := by omega
          simp [priorCoordMatrix_apply, k₀, hk₀_nlt, heq]
        have hidx : (⟨i.1 - r - r, by omega⟩ : Fin (r' - r)) = ⟨i.1 - 2 * r, by omega⟩ := by
          ext; dsimp; omega
        have hcw : combineWeights lam1 lam2 k₀ = lam2 ⟨i.1 - 2 * r, by omega⟩ := by
          simp [combineWeights_apply, k₀, hk₀_nlt, hidx]
        rw [hPik, hcw]
        by_cases hij : j = i
        · subst hij
          rw [Matrix.one_apply_eq, hPik]
          simp only [hi1, hi2, hi3, ↓reduceDIte, ↓reduceIte]
          ring
        · have hji_v : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h)
          have hne2 : j.1 ≠ r + (i.1 - r) := by omega
          have hPjk : priorCoordMatrix n r r' θ j k₀ = 0 := by
            simp [priorCoordMatrix_apply, k₀, hk₀_nlt, hne2]
          rw [Matrix.one_apply_ne (Ne.symm hij), hPjk]
          simp [hi1, hi2, hi3, hji_v]
      · have hPik : ∀ k : Fin r', priorCoordMatrix n r r' θ i k = 0 := fun k ↦ by
          simp only [priorCoordMatrix_apply]; split_ifs <;> first | rfl | omega
        simp only [hPik, zero_mul, Finset.sum_const_zero, sub_zero, zero_add]
        by_cases hij : j = i
        · subst hij
          rw [Matrix.one_apply_eq]
          simp [hi1, hi2, hi3]
        · have hji_v : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h)
          rw [Matrix.one_apply_ne (Ne.symm hij)]
          simp [hi1, hi2, hi3, hji_v]

/-- **Eq. (27)** (Appendix A-A, `multiweight_main.tex`, L595–614): when `B` is orthogonal and
`U_prior = B * priorCoordMatrix n r r' θ`, `multiWeightMatrix U_prior lam` equals
`B * qMiddleMatrix n r r' θ (splitWeights1 hr lam) (splitWeights2 r lam) * Bᵀ`. -/
theorem multiWeightMatrix_eq_conj_qMiddle {n r r' : ℕ} (hr : r ≤ r') (hrr' : r + r' ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hBtB : Bᵀ * B = 1)
    {U_prior : Matrix (Fin n) (Fin r') ℝ} {θ : Fin r → ℝ}
    (hUp : U_prior = B * priorCoordMatrix n r r' θ) (lam : Fin r' → ℝ) :
    multiWeightMatrix U_prior lam =
      B * qMiddleMatrix n r r' θ (splitWeights1 hr lam) (splitWeights2 r lam) * Bᵀ := by
  have hBBt : B * Bᵀ = 1 := mul_eq_one_comm.mp hBtB
  set P := priorCoordMatrix n r r' θ
  have hP_orth : P.IsOrthonormalCols := isOrthonormalCols_priorCoordMatrix hrr' θ
  have hUp_orth : U_prior.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, hUp, Matrix.transpose_mul]
    calc (Pᵀ * Bᵀ) * (B * P) = Pᵀ * (Bᵀ * B) * P := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBtB, Matrix.mul_one, Matrix.isOrthonormalCols_iff.mp hP_orth]
  conv_lhs =>
    rw [multiWeightMatrix_eq_of_isOrthonormalCols hUp_orth,
      ← combineWeights_splitWeights hr lam, hUp]
  rw [← priorCoordMatrix_qMiddle_eq hr]
  calc
    (B * P) * Matrix.diagonal (combineWeights (splitWeights1 hr lam) (splitWeights2 r lam)) *
          (B * P)ᵀ +
        (1 - (B * P) * (B * P)ᵀ)
        = B * (P * Matrix.diagonal (combineWeights (splitWeights1 hr lam) (splitWeights2 r lam)) *
            Pᵀ) * Bᵀ +
          (B * 1 * Bᵀ - B * (P * Pᵀ) * Bᵀ) := by
          rw [Matrix.transpose_mul, Matrix.mul_one, hBBt]
          simp only [Matrix.mul_assoc]
    _ = B * (P * Matrix.diagonal (combineWeights (splitWeights1 hr lam) (splitWeights2 r lam)) *
            Pᵀ + (1 - P * Pᵀ)) * Bᵀ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_assoc]

/-- Cosine-weighted diagonal entry `(\lambda_1(k) \cos^2 \theta(k) + \sin^2 \theta(k)) /
\Delta_L(k)` of `orthFactorO` (Eq. (28), `multiweight_main.tex`, L621, L630). -/
def orthDiagEntry {r : ℕ} (θ lam1 : Fin r → ℝ) (k : Fin r) : ℝ :=
  (lam1 k * Real.cos (θ k) ^ 2 + Real.sin (θ k) ^ 2) / deltaDiag θ lam1 k

theorem orthDiagEntry_def {r : ℕ} (θ lam1 : Fin r → ℝ) (k : Fin r) :
    orthDiagEntry θ lam1 k =
      (lam1 k * Real.cos (θ k) ^ 2 + Real.sin (θ k) ^ 2) / deltaDiag θ lam1 k := by rfl

/-- Cross-block entry `(1 - \lambda_1(k)) \sin \theta(k) \cos \theta(k) / \Delta_L(k)` of
`orthFactorO` (Eq. (28), `multiweight_main.tex`, L622, L629). -/
def orthOffEntry {r : ℕ} (θ lam1 : Fin r → ℝ) (k : Fin r) : ℝ :=
  (1 - lam1 k) * Real.sin (θ k) * Real.cos (θ k) / deltaDiag θ lam1 k

theorem orthOffEntry_def {r : ℕ} (θ lam1 : Fin r → ℝ) (k : Fin r) :
    orthOffEntry θ lam1 k =
      (1 - lam1 k) * Real.sin (θ k) * Real.cos (θ k) / deltaDiag θ lam1 k := by rfl

/-- Repaired orthogonal factor `O_L` (Eq. (28), `multiweight_main.tex`, L618–634, changing the
sign of block `(2, 1)` to `+` and falling back to the identity on zero-`\Delta_L` pairs). -/
def orthFactorO (n r : ℕ) (θ lam1 : Fin r → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hi1 : i.1 < r then
      let k : Fin r := ⟨i.1, hi1⟩
      if deltaDiag θ lam1 k = 0 then if j.1 = i.1 then 1 else 0
      else if j.1 = i.1 then orthDiagEntry θ lam1 k
      else if j.1 = r + i.1 then -orthOffEntry θ lam1 k
      else 0
    else if hi2 : i.1 < 2 * r then
      let k : Fin r := ⟨i.1 - r, by omega⟩
      if deltaDiag θ lam1 k = 0 then if j.1 = i.1 then 1 else 0
      else if j.1 = i.1 - r then orthOffEntry θ lam1 k
      else if j.1 = i.1 then orthDiagEntry θ lam1 k
      else 0
    else
      if j.1 = i.1 then 1 else 0

theorem orthFactorO_def (n r : ℕ) (θ lam1 : Fin r → ℝ) :
    orthFactorO n r θ lam1 =
      Matrix.of fun i j ↦
        if hi1 : i.1 < r then
          let k : Fin r := ⟨i.1, hi1⟩
          if deltaDiag θ lam1 k = 0 then if j.1 = i.1 then 1 else 0
          else if j.1 = i.1 then orthDiagEntry θ lam1 k
          else if j.1 = r + i.1 then -orthOffEntry θ lam1 k
          else 0
        else if hi2 : i.1 < 2 * r then
          let k : Fin r := ⟨i.1 - r, by omega⟩
          if deltaDiag θ lam1 k = 0 then if j.1 = i.1 then 1 else 0
          else if j.1 = i.1 - r then orthOffEntry θ lam1 k
          else if j.1 = i.1 then orthDiagEntry θ lam1 k
          else 0
        else
          if j.1 = i.1 then 1 else 0 := by rfl

@[simp]
theorem orthFactorO_apply (n r : ℕ) (θ lam1 : Fin r → ℝ) (i j : Fin n) :
    orthFactorO n r θ lam1 i j =
      if hi1 : i.1 < r then
        let k : Fin r := ⟨i.1, hi1⟩
        if deltaDiag θ lam1 k = 0 then if j.1 = i.1 then 1 else 0
        else if j.1 = i.1 then orthDiagEntry θ lam1 k
        else if j.1 = r + i.1 then -orthOffEntry θ lam1 k
        else 0
      else if hi2 : i.1 < 2 * r then
        let k : Fin r := ⟨i.1 - r, by omega⟩
        if deltaDiag θ lam1 k = 0 then if j.1 = i.1 then 1 else 0
        else if j.1 = i.1 - r then orthOffEntry θ lam1 k
        else if j.1 = i.1 then orthDiagEntry θ lam1 k
        else 0
      else
        if j.1 = i.1 then 1 else 0 := by rfl

/-- Literal symmetric matrix `O_L` printed in Eq. (28) (`multiweight_main.tex`, L618–634), with
`-` in both `(1, 2)` and `(2, 1)` off-diagonal blocks. -/
def orthFactorOPaper (n r : ℕ) (θ lam1 : Fin r → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hi1 : i.1 < r then
      let k : Fin r := ⟨i.1, hi1⟩
      if j.1 = i.1 then orthDiagEntry θ lam1 k
      else if j.1 = r + i.1 then -orthOffEntry θ lam1 k
      else 0
    else if hi2 : i.1 < 2 * r then
      let k : Fin r := ⟨i.1 - r, by omega⟩
      if j.1 = i.1 - r then -orthOffEntry θ lam1 k
      else if j.1 = i.1 then orthDiagEntry θ lam1 k
      else 0
    else
      if j.1 = i.1 then 1 else 0

theorem orthFactorOPaper_def (n r : ℕ) (θ lam1 : Fin r → ℝ) :
    orthFactorOPaper n r θ lam1 =
      Matrix.of fun i j ↦
        if hi1 : i.1 < r then
          let k : Fin r := ⟨i.1, hi1⟩
          if j.1 = i.1 then orthDiagEntry θ lam1 k
          else if j.1 = r + i.1 then -orthOffEntry θ lam1 k
          else 0
        else if hi2 : i.1 < 2 * r then
          let k : Fin r := ⟨i.1 - r, by omega⟩
          if j.1 = i.1 - r then -orthOffEntry θ lam1 k
          else if j.1 = i.1 then orthDiagEntry θ lam1 k
          else 0
        else
          if j.1 = i.1 then 1 else 0 := by rfl

private lemma orthFactorO_unit_sq {r : ℕ} (θ lam1 : Fin r → ℝ) (k : Fin r)
    (hΔ : deltaDiag θ lam1 k ≠ 0) :
    ((lam1 k * Real.cos (θ k) ^ 2 + Real.sin (θ k) ^ 2) / deltaDiag θ lam1 k) ^ 2 +
      ((1 - lam1 k) * Real.sin (θ k) * Real.cos (θ k) / deltaDiag θ lam1 k) ^ 2 = 1 := by
  have hsq := deltaDiag_sq θ lam1 k
  have hcs := Real.cos_sq_add_sin_sq (θ k)
  field_simp [hΔ]
  rw [hsq]
  linear_combination (lam1 k ^ 2 * Real.cos (θ k) ^ 2 + Real.sin (θ k) ^ 2) * hcs

private lemma sum_univ_pair_of_eq_zero {n : ℕ} (x₁ x₂ : Fin n) (hne : x₁ ≠ x₂)
    (g : Fin n → ℝ) (hg : ∀ x : Fin n, x ≠ x₁ → x ≠ x₂ → g x = 0) :
    ∑ x : Fin n, g x = g x₁ + g x₂ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x₂⟩),
    Finset.sum_eq_zero, add_zero]
  intro x hx
  rcases Finset.mem_erase.mp hx with ⟨hx2, hx1⟩
  exact hg x (Finset.mem_erase.mp hx1).1 hx2

private lemma orthFactorO_eq_zero_of_ne {n r : ℕ} (θ lam1 : Fin r → ℝ) {x j : Fin n}
    (h1 : x.1 ≠ j.1) (h2 : x.1 < r → j.1 ≠ r + x.1)
    (h3 : ¬ x.1 < r → x.1 < 2 * r → j.1 ≠ x.1 - r) :
    orthFactorO n r θ lam1 x j = 0 := by
  rw [orthFactorO_apply]
  by_cases hx1 : x.1 < r
  · simp only [hx1, ↓reduceDIte]
    by_cases hΔ : deltaDiag θ lam1 ⟨x.1, hx1⟩ = 0
    · simp [hΔ, h1.symm]
    · simp [hΔ, h1.symm, h2 hx1]
  · simp only [hx1, ↓reduceDIte]
    by_cases hx2 : x.1 < 2 * r
    · simp only [hx2, ↓reduceDIte]
      by_cases hΔ : deltaDiag θ lam1 ⟨x.1 - r, by omega⟩ = 0
      · simp [hΔ, h1.symm]
      · simp [hΔ, h1.symm, h3 hx1 hx2]
    · simp [hx2, h1.symm]

/-- Under `2 * r ≤ n`, the repaired factor `orthFactorO n r θ lam1` satisfies `Oᵀ * O = 1`. -/
theorem orthFactorO_transpose_mul_self {n r : ℕ} (h2r : 2 * r ≤ n) (θ lam1 : Fin r → ℝ) :
    (orthFactorO n r θ lam1)ᵀ * orthFactorO n r θ lam1 = 1 := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hj1 : j₁.1 < r
  · have hr0 : r ≠ 0 := by omega
    let x₁ : Fin n := j₁
    let x₂ : Fin n := ⟨r + j₁.1, by omega⟩
    have hne : x₁ ≠ x₂ := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [x₁, x₂] at hv; omega
    rw [sum_univ_pair_of_eq_zero x₁ x₂ hne _ (fun x hx1 hx2 ↦ by
      have h1 : x.1 ≠ j₁.1 := fun h ↦ hx1 (Fin.ext h)
      have h2 : x.1 ≠ r + j₁.1 := fun h ↦ hx2 (Fin.ext h)
      have hO : orthFactorO n r θ lam1 x j₁ = 0 :=
        orthFactorO_eq_zero_of_ne θ lam1 h1 (fun _ ↦ by omega) (fun _ _ ↦ by omega)
      rw [Matrix.transpose_apply, hO, zero_mul])]
    have hx2_nlt : ¬ (r + j₁.1 < r) := by omega
    have hx2_lt : r + j₁.1 < 2 * r := by omega
    have hx2_sub : r + j₁.1 - r = j₁.1 := by omega
    have hx2_ne : ¬ (j₁.1 = r + j₁.1) := by omega
    simp only [Matrix.transpose_apply, orthFactorO_apply, orthDiagEntry_def, orthOffEntry_def,
      x₁, x₂, hj1, hx2_nlt, hx2_lt, ↓reduceDIte, hx2_sub, hx2_ne, ↓reduceIte]
    by_cases hΔ : deltaDiag θ lam1 ⟨j₁.1, hj1⟩ = 0
    · by_cases h12 : j₁ = j₂
      · subst h12; simp [hΔ]
      · have h12_v : j₂.1 ≠ j₁.1 := fun h ↦ h12 (Fin.ext h.symm)
        simp [hΔ, h12, h12_v]
    · by_cases h12 : j₁ = j₂
      · subst h12
        simp only [hΔ, ↓reduceIte]
        linear_combination orthFactorO_unit_sq θ lam1 ⟨j₁.1, hj1⟩ hΔ
      · have h12_v : j₂.1 ≠ j₁.1 := fun h ↦ h12 (Fin.ext h.symm)
        by_cases h22 : j₂.1 = r + j₁.1
        · have hne3 : ¬ (r + j₁.1 = j₁.1) := by omega
          simp only [hΔ, h12, ↓reduceIte, h22, hne3]; ring
        · simp [hΔ, h12, h12_v, h22]
  · by_cases hj2_lt : j₁.1 < 2 * r
    · have hr0 : r ≠ 0 := by omega
      let x₁ : Fin n := ⟨j₁.1 - r, by omega⟩
      let x₂ : Fin n := j₁
      have hne : x₁ ≠ x₂ := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [x₁, x₂] at hv; omega
      rw [sum_univ_pair_of_eq_zero x₁ x₂ hne _ (fun x hx1 hx2 ↦ by
        have h1 : x.1 ≠ j₁.1 - r := fun h ↦ hx1 (Fin.ext h)
        have h2 : x.1 ≠ j₁.1 := fun h ↦ hx2 (Fin.ext h)
        have hO : orthFactorO n r θ lam1 x j₁ = 0 :=
          orthFactorO_eq_zero_of_ne θ lam1 h2 (fun _ ↦ by omega) (fun _ _ ↦ by omega)
        rw [Matrix.transpose_apply, hO, zero_mul])]
      have hx1_lt : j₁.1 - r < r := by omega
      have hx1_ne : ¬ (j₁.1 = j₁.1 - r) := by omega
      have hx1_add : r + (j₁.1 - r) = j₁.1 := by omega
      simp only [Matrix.transpose_apply, orthFactorO_apply, orthDiagEntry_def, orthOffEntry_def,
        x₁, x₂, hx1_lt, hj1, hj2_lt, ↓reduceDIte, hx1_ne, hx1_add, ↓reduceIte]
      by_cases hΔ : deltaDiag θ lam1 ⟨j₁.1 - r, by omega⟩ = 0
      · by_cases h12 : j₁ = j₂
        · subst h12; simp [hΔ, hx1_ne]
        · have h12_v : j₂.1 ≠ j₁.1 := fun h ↦ h12 (Fin.ext h.symm)
          simp [hΔ, h12, h12_v]
      · by_cases h12 : j₁ = j₂
        · subst h12
          simp only [hΔ, ↓reduceIte, hx1_ne]
          linear_combination orthFactorO_unit_sq θ lam1 ⟨j₁.1 - r, by omega⟩ hΔ
        · have h12_v : j₂.1 ≠ j₁.1 := fun h ↦ h12 (Fin.ext h.symm)
          by_cases h22 : j₂.1 = j₁.1 - r
          · simp only [hΔ, h12, ↓reduceIte, h22]; ring
          · simp [hΔ, h12, h12_v, h22]
    · rw [Finset.sum_eq_single j₁]
      · simp only [Matrix.transpose_apply, orthFactorO_apply, hj1, hj2_lt, ↓reduceDIte, ↓reduceIte]
        by_cases h12 : j₁ = j₂
        · subst h12; simp
        · have hv1 : j₂.1 ≠ j₁.1 := fun h ↦ h12 (Fin.ext h.symm)
          simp [h12, hv1]
      · intro x _ hx
        have hxv : x.1 ≠ j₁.1 := fun h ↦ hx (Fin.ext h)
        have hO : orthFactorO n r θ lam1 x j₁ = 0 :=
          orthFactorO_eq_zero_of_ne θ lam1 hxv (fun _ ↦ by omega) (fun _ _ ↦ by omega)
        rw [Matrix.transpose_apply, hO, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j₁) h

/-- Under `2 * r ≤ n`, the repaired factor `orthFactorO n r θ lam1` satisfies `O * Oᵀ = 1`. -/
theorem orthFactorO_mul_transpose_self {n r : ℕ} (h2r : 2 * r ≤ n) (θ lam1 : Fin r → ℝ) :
    orthFactorO n r θ lam1 * (orthFactorO n r θ lam1)ᵀ = 1 :=
  mul_eq_one_comm.mp (orthFactorO_transpose_mul_self h2r θ lam1)

/-- **Counterexample to the symmetric `O_L` formula in Eq. (28) (`multiweight_main.tex`,
L618–634)**: at `n = 2`, `r = 1`, `\lambda_1(0) = 1 / 2 \in [0, 1]`, and
`\theta(0) = \pi / 4 \in [0, \pi / 2]`, the literal matrix `orthFactorOPaper` fails to satisfy
`O_L^\top O_L = I_2`. -/
theorem not_orthogonal_orthFactorOPaper_fin_two :
    let θ : Fin 1 → ℝ := fun _ ↦ Real.pi / 4
    let lam1 : Fin 1 → ℝ := fun _ ↦ 1 / 2
    θ 0 ∈ Set.Icc 0 (Real.pi / 2) ∧ lam1 0 ∈ Set.Icc 0 1 ∧
      (orthFactorOPaper 2 1 θ lam1)ᵀ * orthFactorOPaper 2 1 θ lam1 ≠ 1 := by
  intro θ lam1
  refine ⟨⟨by dsimp [θ]; positivity, by dsimp [θ]; linarith [Real.pi_pos]⟩,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  intro hEq
  have h01 := congr_fun (congr_fun hEq 0) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h01
  have hc : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hs : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hΔ_pos : 0 < deltaDiag θ lam1 0 := by
    rw [deltaDiag_def]
    refine Real.sqrt_pos.mpr ?_
    dsimp [θ, lam1]; rw [hc, hs]; nlinarith [hsq2]
  have hp00 : orthFactorOPaper 2 1 θ lam1 0 0 =
      (lam1 0 * Real.cos (θ 0) ^ 2 + Real.sin (θ 0) ^ 2) / deltaDiag θ lam1 0 := by
    rw [orthFactorOPaper_def]; simp [orthDiagEntry_def]
  have hp01 : orthFactorOPaper 2 1 θ lam1 0 1 =
      -(1 - lam1 0) * Real.sin (θ 0) * Real.cos (θ 0) / deltaDiag θ lam1 0 := by
    rw [orthFactorOPaper_def]; simp [orthOffEntry_def]; ring
  have hp10 : orthFactorOPaper 2 1 θ lam1 1 0 =
      -(1 - lam1 0) * Real.sin (θ 0) * Real.cos (θ 0) / deltaDiag θ lam1 0 := by
    rw [orthFactorOPaper_def]; simp [orthOffEntry_def]; ring
  have hp11 : orthFactorOPaper 2 1 θ lam1 1 1 =
      (lam1 0 * Real.cos (θ 0) ^ 2 + Real.sin (θ 0) ^ 2) / deltaDiag θ lam1 0 := by
    rw [orthFactorOPaper_def]; simp [orthDiagEntry_def]
  rw [Matrix.transpose_apply, Matrix.transpose_apply, hp00, hp01, hp10, hp11] at h01
  simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte] at h01
  have ha : 0 < (lam1 0 * Real.cos (θ 0) ^ 2 + Real.sin (θ 0) ^ 2) / deltaDiag θ lam1 0 := by
    refine div_pos ?_ hΔ_pos
    dsimp [θ, lam1]; rw [hc, hs]; nlinarith [hsq2]
  have hb : -(1 - lam1 0) * Real.sin (θ 0) * Real.cos (θ 0) / deltaDiag θ lam1 0 < 0 := by
    refine div_neg_of_neg_of_pos ?_ hΔ_pos
    dsimp [θ, lam1]; rw [hc, hs]; nlinarith [hsq2]
  linarith [mul_neg_of_pos_of_neg ha hb]

/-- Guarded diagonal entry `((1 - \lambda_1(i)^2) \sin \theta(i) \cos \theta(i)) / \Delta_L(i)` of
block `L_{12}` in Eq. (30) (`multiweight_main.tex`, L688). -/
def diagL12Entry {r : ℕ} (θ lam1 : Fin r → ℝ) (i : Fin r) : ℝ :=
  if deltaDiag θ lam1 i = 0 then 0
  else (1 - lam1 i ^ 2) * Real.sin (θ i) * Real.cos (θ i) / deltaDiag θ lam1 i

theorem diagL12Entry_def {r : ℕ} (θ lam1 : Fin r → ℝ) (i : Fin r) :
    diagL12Entry θ lam1 i =
      if deltaDiag θ lam1 i = 0 then 0
      else (1 - lam1 i ^ 2) * Real.sin (θ i) * Real.cos (θ i) / deltaDiag θ lam1 i := by rfl

/-- Guarded diagonal entry `\lambda_1(i) / \Delta_L(i)` (equal to `1` when `\Delta_L(i) = 0`) of
block `L_{22}` in Eq. (30) (`multiweight_main.tex`, L689). -/
def diagL22Entry {r : ℕ} (θ lam1 : Fin r → ℝ) (i : Fin r) : ℝ :=
  if deltaDiag θ lam1 i = 0 then 1 else lam1 i / deltaDiag θ lam1 i

theorem diagL22Entry_def {r : ℕ} (θ lam1 : Fin r → ℝ) (i : Fin r) :
    diagL22Entry θ lam1 i =
      if deltaDiag θ lam1 i = 0 then 1 else lam1 i / deltaDiag θ lam1 i := by rfl

theorem diagL22Entry_mem_Icc {r : ℕ} {θ lam1 : Fin r → ℝ} {i : Fin r}
    (hlam : lam1 i ∈ Set.Icc 0 1) : diagL22Entry θ lam1 i ∈ Set.Icc 0 1 := by
  rw [diagL22Entry_def]
  split_ifs with hΔ
  · exact ⟨zero_le_one, le_rfl⟩
  · have hpos : 0 < deltaDiag θ lam1 i :=
      lt_of_le_of_ne (deltaDiag_nonneg θ lam1 i) (Ne.symm hΔ)
    refine ⟨div_nonneg hlam.1 hpos.le, (div_le_one hpos).mpr ?_⟩
    have hsq := deltaDiag_sq θ lam1 i
    have hcs := Real.cos_sq_add_sin_sq (θ i)
    have ha_le : lam1 i ^ 2 ≤ deltaDiag θ lam1 i ^ 2 := by
      rw [hsq]
      have h1 : 0 ≤ (1 - lam1 i ^ 2) * Real.sin (θ i) ^ 2 :=
        mul_nonneg (by nlinarith [hlam.1, hlam.2]) (sq_nonneg _)
      nlinarith
    nlinarith [deltaDiag_nonneg θ lam1 i, hlam.1]

/-- Block upper-triangular matrix `L` in Eq. (30) (`multiweight_main.tex`, L680–693; also
instantiating `R` in Eq. (32), L701–714, on row parameters). -/
def upperFactorL (n r r' : ℕ) (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hi1 : i.1 < r then
      if j.1 = i.1 then deltaDiag θ lam1 ⟨i.1, hi1⟩
      else if j.1 = r + i.1 then diagL12Entry θ lam1 ⟨i.1, hi1⟩
      else 0
    else if hi2 : i.1 < 2 * r then
      if j.1 = i.1 then diagL22Entry θ lam1 ⟨i.1 - r, by omega⟩ else 0
    else if hi3 : i.1 < r + r' then
      if j.1 = i.1 then lam2 ⟨i.1 - 2 * r, by omega⟩ else 0
    else
      if j.1 = i.1 then 1 else 0

theorem upperFactorL_def (n r r' : ℕ) (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) :
    upperFactorL n r r' θ lam1 lam2 =
      Matrix.of fun i j ↦
        if hi1 : i.1 < r then
          if j.1 = i.1 then deltaDiag θ lam1 ⟨i.1, hi1⟩
          else if j.1 = r + i.1 then diagL12Entry θ lam1 ⟨i.1, hi1⟩
          else 0
        else if hi2 : i.1 < 2 * r then
          if j.1 = i.1 then diagL22Entry θ lam1 ⟨i.1 - r, by omega⟩ else 0
        else if hi3 : i.1 < r + r' then
          if j.1 = i.1 then lam2 ⟨i.1 - 2 * r, by omega⟩ else 0
        else
          if j.1 = i.1 then 1 else 0 := by rfl

@[simp]
theorem upperFactorL_apply (n r r' : ℕ) (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ)
    (i j : Fin n) :
    upperFactorL n r r' θ lam1 lam2 i j =
      if hi1 : i.1 < r then
        if j.1 = i.1 then deltaDiag θ lam1 ⟨i.1, hi1⟩
        else if j.1 = r + i.1 then diagL12Entry θ lam1 ⟨i.1, hi1⟩
        else 0
      else if hi2 : i.1 < 2 * r then
        if j.1 = i.1 then diagL22Entry θ lam1 ⟨i.1 - r, by omega⟩ else 0
      else if hi3 : i.1 < r + r' then
        if j.1 = i.1 then lam2 ⟨i.1 - 2 * r, by omega⟩ else 0
      else
        if j.1 = i.1 then 1 else 0 := by rfl

/-- **Exact QR block product** (Eq. (29), `multiweight_main.tex`, L637–677): under `2 * r ≤ n`,
`orthFactorO n r θ lam1 * upperFactorL n r r' θ lam1 lam2 = qMiddleMatrix n r r' θ lam1 lam2`. -/
theorem orthFactorO_mul_upperFactorL {n r r' : ℕ} (h2r : 2 * r ≤ n)
    (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) :
    orthFactorO n r θ lam1 * upperFactorL n r r' θ lam1 lam2 =
      qMiddleMatrix n r r' θ lam1 lam2 := by
  ext i j
  rw [Matrix.mul_apply, qMiddleMatrix_apply]
  by_cases hi1 : i.1 < r
  · have hr0 : r ≠ 0 := by omega
    let x₁ : Fin n := i
    let x₂ : Fin n := ⟨r + i.1, by omega⟩
    have hne : x₁ ≠ x₂ := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [x₁, x₂] at hv; omega
    rw [sum_univ_pair_of_eq_zero x₁ x₂ hne _ (fun x hx1 hx2 ↦ by
      have h1 : x.1 ≠ i.1 := fun h ↦ hx1 (Fin.ext h)
      have h2 : x.1 ≠ r + i.1 := fun h ↦ hx2 (Fin.ext h)
      have hO : orthFactorO n r θ lam1 i x = 0 :=
        orthFactorO_eq_zero_of_ne θ lam1 (fun h ↦ h1 h.symm) (fun _ ↦ h2)
          (fun hi _ ↦ absurd hi1 hi)
      rw [hO, zero_mul])]
    have hx2_nlt : ¬ (r + i.1 < r) := by omega
    have hx2_lt : r + i.1 < 2 * r := by omega
    have hk_eq : (⟨r + i.1 - r, by omega⟩ : Fin r) = ⟨i.1, hi1⟩ := by ext; dsimp; omega
    have hne_idx : r + i.1 ≠ i.1 := by omega
    have hne_idx' : i.1 ≠ r + i.1 := by omega
    simp only [orthFactorO_apply, upperFactorL_apply, orthDiagEntry_def, orthOffEntry_def,
      x₁, x₂, hi1, hx2_nlt, hx2_lt, ↓reduceDIte, hk_eq, diagL12Entry_def, diagL22Entry_def,
      hne_idx, ↓reduceIte]
    by_cases hΔ : deltaDiag θ lam1 ⟨i.1, hi1⟩ = 0
    · rcases deltaDiag_eq_zero_iff.mp hΔ with ⟨ha, hs⟩
      by_cases hji : j.1 = i.1
      · simp [hΔ, hji, ha, hs]
      · by_cases hjr : j.1 = r + i.1
        · simp [hΔ, hjr, ha, hs]
        · simp [hΔ, hji, hjr]
    · have hsq := deltaDiag_sq θ lam1 ⟨i.1, hi1⟩
      have hcs := Real.cos_sq_add_sin_sq (θ ⟨i.1, hi1⟩)
      by_cases hji : j.1 = i.1
      · simp only [hΔ, hji, hne_idx', ↓reduceIte, mul_zero, add_zero]
        field_simp [hΔ]
      · by_cases hjr : j.1 = r + i.1
        · simp only [hΔ, hjr, hne_idx, ↓reduceIte]
          field_simp [hΔ]
          linear_combination -((1 - lam1 ⟨i.1, hi1⟩) * Real.sin (θ ⟨i.1, hi1⟩) *
            Real.cos (θ ⟨i.1, hi1⟩)) * hsq +
            (1 - lam1 ⟨i.1, hi1⟩) * lam1 ⟨i.1, hi1⟩ * Real.sin (θ ⟨i.1, hi1⟩) *
              Real.cos (θ ⟨i.1, hi1⟩) * hcs
        · simp [hji, hjr]
  · by_cases hi2 : i.1 < 2 * r
    · have hr0 : r ≠ 0 := by omega
      let x₁ : Fin n := ⟨i.1 - r, by omega⟩
      let x₂ : Fin n := i
      have hne : x₁ ≠ x₂ := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [x₁, x₂] at hv; omega
      rw [sum_univ_pair_of_eq_zero x₁ x₂ hne _ (fun x hx1 hx2 ↦ by
        have h1 : x.1 ≠ i.1 - r := fun h ↦ hx1 (Fin.ext h)
        have h2 : x.1 ≠ i.1 := fun h ↦ hx2 (Fin.ext h)
        have hO : orthFactorO n r θ lam1 i x = 0 :=
          orthFactorO_eq_zero_of_ne θ lam1 (fun h ↦ h2 h.symm) (fun hi ↦ absurd hi hi1)
            (fun _ _ ↦ h1)
        rw [hO, zero_mul])]
      have hx1_lt : i.1 - r < r := by omega
      have hx1_ne : i.1 - r ≠ i.1 := by omega
      have hx1_ne' : i.1 ≠ i.1 - r := by omega
      have hx1_add : r + (i.1 - r) = i.1 := by omega
      simp only [orthFactorO_apply, upperFactorL_apply, orthDiagEntry_def, orthOffEntry_def,
        x₁, x₂, hi1, hi2, hx1_lt, ↓reduceDIte, hx1_ne, hx1_ne', hx1_add, diagL12Entry_def,
        diagL22Entry_def, ↓reduceIte]
      by_cases hΔ : deltaDiag θ lam1 ⟨i.1 - r, by omega⟩ = 0
      · rcases deltaDiag_eq_zero_iff.mp hΔ with ⟨ha, hs⟩
        have hc2 : Real.cos (θ ⟨i.1 - r, by omega⟩) ^ 2 = 1 := by
          have hcs := Real.cos_sq_add_sin_sq (θ ⟨i.1 - r, by omega⟩)
          rw [hs] at hcs
          linarith
        by_cases hjr : j.1 = i.1 - r
        · simp [hΔ, hjr, hx1_ne, ha, hs]
        · by_cases hji : j.1 = i.1
          · simp [hΔ, hji, hx1_ne', ha, hs, hc2]
          · simp [hΔ, hjr, hji]
      · have hsq := deltaDiag_sq θ lam1 ⟨i.1 - r, by omega⟩
        have hcs := Real.cos_sq_add_sin_sq (θ ⟨i.1 - r, by omega⟩)
        by_cases hjr : j.1 = i.1 - r
        · simp only [hΔ, hjr, hx1_ne, ↓reduceIte, mul_zero, add_zero]
          field_simp [hΔ]
        · by_cases hji : j.1 = i.1
          · simp only [hΔ, hji, hx1_ne', ↓reduceIte]
            field_simp [hΔ]
            have hpoly :
                (1 - lam1 ⟨i.1 - r, by omega⟩) * Real.sin (θ ⟨i.1 - r, by omega⟩) *
                  Real.cos (θ ⟨i.1 - r, by omega⟩) *
                  ((1 - lam1 ⟨i.1 - r, by omega⟩ ^ 2) * Real.sin (θ ⟨i.1 - r, by omega⟩) *
                    Real.cos (θ ⟨i.1 - r, by omega⟩)) +
                (lam1 ⟨i.1 - r, by omega⟩ * Real.cos (θ ⟨i.1 - r, by omega⟩) ^ 2 +
                  Real.sin (θ ⟨i.1 - r, by omega⟩) ^ 2) *
                  lam1 ⟨i.1 - r, by omega⟩ =
                (lam1 ⟨i.1 - r, by omega⟩ * Real.sin (θ ⟨i.1 - r, by omega⟩) ^ 2 +
                  Real.cos (θ ⟨i.1 - r, by omega⟩) ^ 2) *
                  deltaDiag θ lam1 ⟨i.1 - r, by omega⟩ ^ 2 := by
              rw [hsq]
              linear_combination
                -(lam1 ⟨i.1 - r, by omega⟩ ^ 2 * Real.cos (θ ⟨i.1 - r, by omega⟩) ^ 2 +
                  lam1 ⟨i.1 - r, by omega⟩ * Real.sin (θ ⟨i.1 - r, by omega⟩) ^ 2) * hcs
            linarith
          · simp [hjr, hji]
    · simp only [hi1, hi2, ↓reduceDIte]
      rw [Finset.sum_eq_single i]
      · simp only [orthFactorO_apply, upperFactorL_apply, hi1, hi2, ↓reduceDIte, ↓reduceIte,
          one_mul]
      · intro x _ hx
        have hxv : x.1 ≠ i.1 := fun h ↦ hx (Fin.ext h)
        have hO : orthFactorO n r θ lam1 i x = 0 :=
          orthFactorO_eq_zero_of_ne θ lam1 (fun h ↦ hxv h.symm) (fun hi ↦ absurd hi hi1)
            (fun _ hi ↦ absurd hi hi2)
        rw [hO, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h

/-- Every multi-weight matrix `multiWeightMatrix U_prior w` is symmetric. -/
theorem multiWeightMatrix_transpose {n r' : ℕ} (U_prior : Matrix (Fin n) (Fin r') ℝ)
    (w : Fin r' → ℝ) :
    (multiWeightMatrix U_prior w)ᵀ = multiWeightMatrix U_prior w := by
  rw [multiWeightMatrix_def, subspaceOrthProjMatrix_def, Matrix.transpose_add,
    Matrix.transpose_sub, Matrix.transpose_one, subspaceProjMatrix_transpose,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- **QR factorization of `Q_U`** (Eq. (29), `multiweight_main.tex`, L676): when `Bᵀ * B = 1` and
`U_prior = B * priorCoordMatrix n r r' θ`, `multiWeightMatrix U_prior lam` factors as
`B * orthFactorO * upperFactorL * Bᵀ`. -/
theorem multiWeightMatrix_eq_qr {n r r' : ℕ} (hr : r ≤ r') (hrr' : r + r' ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hBtB : Bᵀ * B = 1)
    {U_prior : Matrix (Fin n) (Fin r') ℝ} {θ : Fin r → ℝ}
    (hUp : U_prior = B * priorCoordMatrix n r r' θ) (lam : Fin r' → ℝ) :
    multiWeightMatrix U_prior lam =
      B * orthFactorO n r θ (splitWeights1 hr lam) *
        upperFactorL n r r' θ (splitWeights1 hr lam) (splitWeights2 r lam) * Bᵀ := by
  rw [multiWeightMatrix_eq_conj_qMiddle hr hrr' hBtB hUp lam,
    ← orthFactorO_mul_upperFactorL (by omega : 2 * r ≤ n)]
  simp only [Matrix.mul_assoc]

/-- **Symmetric transpose QR factorization of `Q_V`** (Eqs. (32)–(33), `multiweight_main.tex`,
L701–718): `multiWeightMatrix U_prior lam = B * (upperFactorL ...)ᵀ * (orthFactorO ...)ᵀ * Bᵀ`. -/
theorem multiWeightMatrix_eq_qr_transpose {n r r' : ℕ} (hr : r ≤ r') (hrr' : r + r' ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hBtB : Bᵀ * B = 1)
    {U_prior : Matrix (Fin n) (Fin r') ℝ} {θ : Fin r → ℝ}
    (hUp : U_prior = B * priorCoordMatrix n r r' θ) (lam : Fin r' → ℝ) :
    multiWeightMatrix U_prior lam =
      B * (upperFactorL n r r' θ (splitWeights1 hr lam) (splitWeights2 r lam))ᵀ *
        (orthFactorO n r θ (splitWeights1 hr lam))ᵀ * Bᵀ := by
  have h := congr_arg Matrix.transpose (multiWeightMatrix_eq_qr hr hrr' hBtB hUp lam)
  rw [multiWeightMatrix_transpose] at h
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using h

/-- **Eq. (33)** (Appendix A-A, `multiweight_main.tex`, L717–729): for any
`H : Matrix (Fin n) (Fin n) ℝ`,
`Q_U * H * Q_V = B_L * O_L * L * (B_Lᵀ * H * B_R) * Rᵀ * O_Rᵀ * B_Rᵀ`. -/
theorem multiWeightMatrix_mul_mul_eq_qr {n r r' : ℕ} (hr : r ≤ r') (hrr' : r + r' ≤ n)
    {B_L B_R : Matrix (Fin n) (Fin n) ℝ} (hBL : B_Lᵀ * B_L = 1) (hBR : B_Rᵀ * B_R = 1)
    {U_prior V_prior : Matrix (Fin n) (Fin r') ℝ} {θ_u θ_v : Fin r → ℝ}
    (hUp : U_prior = B_L * priorCoordMatrix n r r' θ_u)
    (hVp : V_prior = B_R * priorCoordMatrix n r r' θ_v)
    (lam gam : Fin r' → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    multiWeightMatrix U_prior lam * H * multiWeightMatrix V_prior gam =
      B_L * orthFactorO n r θ_u (splitWeights1 hr lam) *
        upperFactorL n r r' θ_u (splitWeights1 hr lam) (splitWeights2 r lam) *
        (B_Lᵀ * H * B_R) *
        (upperFactorL n r r' θ_v (splitWeights1 hr gam) (splitWeights2 r gam))ᵀ *
        (orthFactorO n r θ_v (splitWeights1 hr gam))ᵀ * B_Rᵀ := by
  rw [multiWeightMatrix_eq_qr hr hrr' hBL hUp lam,
    multiWeightMatrix_eq_qr_transpose hr hrr' hBR hVp gam]
  simp only [Matrix.mul_assoc]

end QRFactorization

/-! ### 3. Top-Left Block Compression (Eq. (34)) and Spectral Norm (Eq. (31)) -/

section TopLeftAndSpectralNorm

/-- Leading `r × r` subblock of an `n × n` matrix (Eq. (34), `multiweight_main.tex`, L735–743). -/
def topLeftBlock {n : ℕ} (r : ℕ) (hr : r ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ M ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩

theorem topLeftBlock_def {n : ℕ} (r : ℕ) (hr : r ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    topLeftBlock r hr M =
      Matrix.of fun i j ↦ M ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ :=
  by rfl

@[simp]
theorem topLeftBlock_apply {n : ℕ} (r : ℕ) (hr : r ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin r) :
    topLeftBlock r hr M i j =
      M ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ := by rfl

/-- Embedding of an `r × r` matrix into the top-left `r × r` block of an `n × n` zero-padded
matrix (Eq. (34), `multiweight_main.tex`, L735–743). -/
def topLeftBlockEmbed {n r : ℕ} (M11 : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < r then
      if hj : j.1 < r then M11 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else 0

theorem topLeftBlockEmbed_def {n r : ℕ} (M11 : Matrix (Fin r) (Fin r) ℝ) :
    topLeftBlockEmbed (n := n) M11 =
      Matrix.of fun i j ↦
        if hi : i.1 < r then
          if hj : j.1 < r then M11 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
        else 0 := by rfl

@[simp]
theorem topLeftBlockEmbed_apply {n r : ℕ} (M11 : Matrix (Fin r) (Fin r) ℝ) (i j : Fin n) :
    topLeftBlockEmbed (n := n) M11 i j =
      if hi : i.1 < r then
        if hj : j.1 < r then M11 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else 0 := by rfl

private lemma toEuclideanLin_mul_apply {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x :=
  (DFunLike.congr_fun (Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) A B) x).symm

private lemma toEuclideanLin_one_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  change (Matrix.toLpLin 2 2 (1 : Matrix (Fin n) (Fin n) ℝ)) x = x
  rw [Matrix.toLpLin_one, LinearMap.id_apply]

private lemma transpose_basis_mul_eq_zero_of_colSubspace_le {n r : ℕ} (hr : r ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : Bᵀ * B = 1) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : colSubspace A ≤ colSubspace (basisBlock1 r hr B)) {i : Fin n} (hi : r ≤ i.1)
    (j : Fin n) : (Bᵀ * A) i j = 0 := by
  let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hmemA : A.toEuclideanLin e ∈ colSubspace A := by
    rw [colSubspace_def]
    exact LinearMap.mem_range_self _ e
  have hmem := hA hmemA
  rw [colSubspace_def, LinearMap.mem_range] at hmem
  rcases hmem with ⟨c, hc⟩
  have hL : (Bᵀ.toEuclideanLin (A.toEuclideanLin e)).ofLp i = (Bᵀ * A) i j := by
    rw [toEuclideanLin_mul_apply]
    change ((Bᵀ * A).toLpLin 2 2 e).ofLp i = (Bᵀ * A) i j
    rw [Matrix.toLpLin_apply]
    simp [e, Matrix.mulVec_single]
  have hR : (Bᵀ.toEuclideanLin ((basisBlock1 r hr B).toEuclideanLin c)).ofLp i = 0 := by
    rw [toEuclideanLin_mul_apply]
    have hzero : ∀ k : Fin r, (Bᵀ * basisBlock1 r hr B) i k = 0 := fun k ↦ by
      have hmul : (Bᵀ * basisBlock1 r hr B) i k = (Bᵀ * B) i ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩ := by
        simp [Matrix.mul_apply]
      rw [hmul, hB, Matrix.one_apply_ne]
      intro heq
      have hv := congr_arg Fin.val heq
      dsimp at hv
      omega
    change ((Bᵀ * basisBlock1 r hr B).toLpLin 2 2 c).ofLp i = 0
    rw [Matrix.toLpLin_apply]
    simp [Matrix.mulVec, dotProduct, hzero]
  rw [← hL, ← hc, hR]

/-- **Eq. (34) (coordinate compression)** (Appendix A-A, `multiweight_main.tex`, L734–738): if
`colSubspace X_r ≤ colSubspace (basisBlock1 r hrL B_L)` and
`rowSubspace X_r ≤ colSubspace (basisBlock1 r hrR B_R)` with orthogonal `B_L, B_R`, then
`B_Lᵀ * X_r * B_R` vanishes outside its top-left `r × r` block. -/
theorem basis_conj_lowRank_eq_topLeftBlockEmbed {n r : ℕ} {hrL hrR : r ≤ n}
    {B_L B_R : Matrix (Fin n) (Fin n) ℝ} (hBL : B_Lᵀ * B_L = 1) (hBR : B_Rᵀ * B_R = 1)
    {X_r : Matrix (Fin n) (Fin n) ℝ}
    (hcol : colSubspace X_r ≤ colSubspace (basisBlock1 r hrL B_L))
    (hrow : rowSubspace X_r ≤ colSubspace (basisBlock1 r hrR B_R)) :
    B_Lᵀ * X_r * B_R = topLeftBlockEmbed (topLeftBlock r hrL (B_Lᵀ * X_r * B_R)) := by
  have hrow' : colSubspace X_rᵀ ≤ colSubspace (basisBlock1 r hrR B_R) := by
    simpa only [colSubspace_def, ← rowSubspace_def] using hrow
  ext i j
  rw [topLeftBlockEmbed_apply]
  by_cases hi : i.1 < r
  · by_cases hj : j.1 < r
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceDIte]
      have hXrR : ∀ a : Fin n, (X_r * B_R) a j = 0 := fun a ↦ by
        have hT := transpose_basis_mul_eq_zero_of_colSubspace_le hrR hBR hrow'
          (by omega : r ≤ j.1) a
        simpa only [← Matrix.transpose_apply (X_r * B_R), Matrix.transpose_mul] using hT
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun a _ ↦ by rw [hXrR a, mul_zero]
  · simp only [hi, ↓reduceDIte]
    have hLXr : ∀ b : Fin n, (B_Lᵀ * X_r) i b = 0 := fun b ↦
      transpose_basis_mul_eq_zero_of_colSubspace_le hrL hBL hcol (by omega : r ≤ i.1) b
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun b _ ↦ by rw [hLXr b, zero_mul]

/-- Multiplication on the left by `L` and on the right by `Rᵀ` compresses a top-left `r × r`
embedded matrix to
`Matrix.diagonal (deltaDiag θ_u lam1) * M11 * Matrix.diagonal (deltaDiag θ_v gam1)`. -/
theorem upperFactorL_mul_topLeftBlockEmbed_mul_transpose {n r r'_u r'_v : ℕ}
    (θ_u : Fin r → ℝ) (θ_v : Fin r → ℝ) (lam1 : Fin r → ℝ) (lam2 : Fin (r'_u - r) → ℝ)
    (gam1 : Fin r → ℝ) (gam2 : Fin (r'_v - r) → ℝ) (M11 : Matrix (Fin r) (Fin r) ℝ) :
    upperFactorL n r r'_u θ_u lam1 lam2 * topLeftBlockEmbed M11 *
        (upperFactorL n r r'_v θ_v gam1 gam2)ᵀ =
      topLeftBlockEmbed (Matrix.diagonal (deltaDiag θ_u lam1) * M11 *
        Matrix.diagonal (deltaDiag θ_v gam1)) := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply, topLeftBlockEmbed_apply]
  have hrow_zero : ∀ x : Fin n, x.1 < r → ¬ i.1 < r →
      upperFactorL n r r'_u θ_u lam1 lam2 i x = 0 := fun x hx hi ↦ by
    rw [upperFactorL_apply]; split_ifs <;> first | rfl | omega
  have hcol_zero : ∀ y : Fin n, y.1 < r → ¬ j.1 < r →
      upperFactorL n r r'_v θ_v gam1 gam2 j y = 0 := fun y hy hj ↦ by
    rw [upperFactorL_apply]; split_ifs <;> first | rfl | omega
  by_cases hi : i.1 < r
  · by_cases hj : j.1 < r
    · simp only [hi, hj, ↓reduceDIte]
      have hdiag : (Matrix.diagonal (deltaDiag θ_u lam1) * M11 *
            Matrix.diagonal (deltaDiag θ_v gam1)) ⟨i.1, hi⟩ ⟨j.1, hj⟩ =
          deltaDiag θ_u lam1 ⟨i.1, hi⟩ * M11 ⟨i.1, hi⟩ ⟨j.1, hj⟩ *
            deltaDiag θ_v gam1 ⟨j.1, hj⟩ := by
        simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
      have hLii : upperFactorL n r r'_u θ_u lam1 lam2 i i = deltaDiag θ_u lam1 ⟨i.1, hi⟩ := by
        rw [upperFactorL_apply]; simp [hi]
      have hRjj : upperFactorL n r r'_v θ_v gam1 gam2 j j = deltaDiag θ_v gam1 ⟨j.1, hj⟩ := by
        rw [upperFactorL_apply]; simp [hj]
      rw [hdiag, Finset.sum_eq_single i]
      · rw [hLii, Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [Matrix.transpose_apply, hRjj, topLeftBlockEmbed_apply]
          simp [hi, hj, mul_assoc]
        · intro y _ hy
          by_cases hyr : y.1 < r
          · have hyj : ¬ (y.1 = j.1) := fun h ↦ hy (Fin.ext h)
            have hyjr : ¬ (y.1 = r + j.1) := by omega
            have hL0 : upperFactorL n r r'_v θ_v gam1 gam2 j y = 0 := by
              rw [upperFactorL_apply]; simp [hj, hyj, hyjr]
            rw [Matrix.transpose_apply, hL0, mul_zero]
          · simp [topLeftBlockEmbed_apply, hyr]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro x _ hx
        by_cases hxr : x.1 < r
        · have hxi : ¬ (x.1 = i.1) := fun h ↦ hx (Fin.ext h)
          have hxir : ¬ (x.1 = r + i.1) := by omega
          have hL0 : upperFactorL n r r'_u θ_u lam1 lam2 i x = 0 := by
            rw [upperFactorL_apply]; simp [hi, hxi, hxir]
          rw [hL0, zero_mul]
        · have hzero : (topLeftBlockEmbed (n := n) M11 *
              (upperFactorL n r r'_v θ_v gam1 gam2)ᵀ) x j = 0 := by
            rw [Matrix.mul_apply]
            exact Finset.sum_eq_zero fun y _ ↦ by simp [topLeftBlockEmbed_apply, hxr]
          rw [hzero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [hi, hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hzero : (topLeftBlockEmbed (n := n) M11 *
          (upperFactorL n r r'_v θ_v gam1 gam2)ᵀ) x j = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hy : y.1 < r
        · rw [Matrix.transpose_apply, hcol_zero y hy hj, mul_zero]
        · simp [topLeftBlockEmbed_apply, hy]
      rw [hzero, mul_zero]
  · simp only [hi, ↓reduceDIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x.1 < r
    · rw [hrow_zero x hx hi, zero_mul]
    · have hzero : (topLeftBlockEmbed (n := n) M11 *
          (upperFactorL n r r'_v θ_v gam1 gam2)ᵀ) x j = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun y _ ↦ by simp [topLeftBlockEmbed_apply, hx]
      rw [hzero, mul_zero]

/-- **Eq. (34) (inner compression)** (Appendix A-A, `multiweight_main.tex`, L738–743): under the
subspace inclusions `colSubspace X_r ≤ colSubspace (basisBlock1 r hrL B_L)` and
`rowSubspace X_r ≤ colSubspace (basisBlock1 r hrR B_R)`,
`L * (B_Lᵀ * X_r * B_R) * Rᵀ = topLeftBlockEmbed (diag(Δ_L) * X̄_{r,11} * diag(Δ_R))`. -/
theorem upperFactorL_mul_basis_conj_lowRank_mul_transpose {n r r' : ℕ} (hr : r ≤ r')
    {hrL hrR : r ≤ n} {B_L B_R : Matrix (Fin n) (Fin n) ℝ}
    (hBL : B_Lᵀ * B_L = 1) (hBR : B_Rᵀ * B_R = 1) {X_r : Matrix (Fin n) (Fin n) ℝ}
    (hcol : colSubspace X_r ≤ colSubspace (basisBlock1 r hrL B_L))
    (hrow : rowSubspace X_r ≤ colSubspace (basisBlock1 r hrR B_R))
    (θ_u θ_v : Fin r → ℝ) (lam gam : Fin r' → ℝ) :
    upperFactorL n r r' θ_u (splitWeights1 hr lam) (splitWeights2 r lam) * (B_Lᵀ * X_r * B_R) *
        (upperFactorL n r r' θ_v (splitWeights1 hr gam) (splitWeights2 r gam))ᵀ =
      topLeftBlockEmbed
        (Matrix.diagonal (deltaDiag θ_u (splitWeights1 hr lam)) *
          topLeftBlock r hrL (B_Lᵀ * X_r * B_R) *
          Matrix.diagonal (deltaDiag θ_v (splitWeights1 hr gam))) := by
  conv_lhs => rw [basis_conj_lowRank_eq_topLeftBlockEmbed hBL hBR hcol hrow]
  exact upperFactorL_mul_topLeftBlockEmbed_mul_transpose (n := n) θ_u θ_v
    (splitWeights1 hr lam) (splitWeights2 r lam) (splitWeights1 hr gam) (splitWeights2 r gam)
    (topLeftBlock r hrL (B_Lᵀ * X_r * B_R))

/-- **Eq. (34)** (Appendix A-A, `multiweight_main.tex`, L731–744): full QR compression of
`Q_U * X_r * Q_V` into the top-left `r × r` block `L_{11} * X̄_{r,11} * R_{11}`. -/
theorem multiWeightMatrix_mul_lowRank_mul_eq {n r r' : ℕ} (hr : r ≤ r') (hrr' : r + r' ≤ n)
    {hrL hrR : r ≤ n} {B_L B_R : Matrix (Fin n) (Fin n) ℝ}
    (hBL : B_Lᵀ * B_L = 1) (hBR : B_Rᵀ * B_R = 1)
    {U_prior V_prior : Matrix (Fin n) (Fin r') ℝ} {θ_u θ_v : Fin r → ℝ}
    (hUp : U_prior = B_L * priorCoordMatrix n r r' θ_u)
    (hVp : V_prior = B_R * priorCoordMatrix n r r' θ_v)
    {X_r : Matrix (Fin n) (Fin n) ℝ}
    (hcol : colSubspace X_r ≤ colSubspace (basisBlock1 r hrL B_L))
    (hrow : rowSubspace X_r ≤ colSubspace (basisBlock1 r hrR B_R))
    (lam gam : Fin r' → ℝ) :
    multiWeightMatrix U_prior lam * X_r * multiWeightMatrix V_prior gam =
      B_L * orthFactorO n r θ_u (splitWeights1 hr lam) *
        topLeftBlockEmbed
          (Matrix.diagonal (deltaDiag θ_u (splitWeights1 hr lam)) *
            topLeftBlock r hrL (B_Lᵀ * X_r * B_R) *
            Matrix.diagonal (deltaDiag θ_v (splitWeights1 hr gam))) *
        (orthFactorO n r θ_v (splitWeights1 hr gam))ᵀ * B_Rᵀ := by
  rw [multiWeightMatrix_mul_mul_eq_qr hr hrr' hBL hBR hUp hVp lam gam X_r]
  have hmid := upperFactorL_mul_basis_conj_lowRank_mul_transpose hr hBL hBR hcol hrow θ_u θ_v
    lam gam
  simpa only [Matrix.mul_assoc] using
    congr_arg (fun Z ↦ B_L * orthFactorO n r θ_u (splitWeights1 hr lam) * Z *
      (orthFactorO n r θ_v (splitWeights1 hr gam))ᵀ * B_Rᵀ) hmid

/-- Left multiplication by an orthogonal matrix preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_mul_left_of_orthogonal {n m : ℕ} {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : Oᵀ * O = 1) (A : Matrix (Fin n) (Fin m) ℝ) :
    ‖O * A‖ = ‖A‖ := by
  have hOnorm : ‖O‖ ≤ 1 := by
    have hsq : ‖O‖ * ‖O‖ ≤ 1 := by
      have h1 := Matrix.l2_opNorm_conjTranspose_mul_self O
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hO] at h1
      exact h1 ▸ (Matrix.l2_opNorm_one_le : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1)
    nlinarith [norm_nonneg O]
  have hOtnorm : ‖Oᵀ‖ ≤ 1 := by
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  refine le_antisymm ?_ ?_
  · calc ‖O * A‖ ≤ ‖O‖ * ‖A‖ := Matrix.l2_opNorm_mul O A
      _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right hOnorm (norm_nonneg A)
      _ = ‖A‖ := one_mul _
  · calc ‖A‖ = ‖Oᵀ * (O * A)‖ := by rw [← Matrix.mul_assoc, hO, Matrix.one_mul]
      _ ≤ ‖Oᵀ‖ * ‖O * A‖ := Matrix.l2_opNorm_mul Oᵀ (O * A)
      _ ≤ 1 * ‖O * A‖ := mul_le_mul_of_nonneg_right hOtnorm (norm_nonneg _)
      _ = ‖O * A‖ := one_mul _

/-- Right multiplication by an orthogonal matrix preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_mul_right_of_orthogonal {m n : ℕ} {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : Oᵀ * O = 1) (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A * O‖ = ‖A‖ := by
  have hOOt : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  calc ‖A * O‖ = ‖(A * O)ᴴ‖ := (Matrix.l2_opNorm_conjTranspose (A * O)).symm
    _ = ‖Oᵀ * Aᴴ‖ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
    _ = ‖Aᴴ‖ := l2_opNorm_mul_left_of_orthogonal (by simpa using hOOt) Aᴴ
    _ = ‖A‖ := Matrix.l2_opNorm_conjTranspose A

/-- **Eq. (31) (upper bound)** (Appendix A-A, `multiweight_main.tex`, L697–699): for any
orthonormal-column prior basis `U_prior` and weights `lam j ∈ [0, 1]`,
`‖multiWeightMatrix U_prior lam‖ ≤ 1`. -/
theorem l2_opNorm_multiWeightMatrix_le_one {n r' : ℕ} {U_prior : Matrix (Fin n) (Fin r') ℝ}
    (hU : U_prior.IsOrthonormalCols) {lam : Fin r' → ℝ} (hlam : ∀ j, lam j ∈ Set.Icc 0 1) :
    ‖multiWeightMatrix U_prior lam‖ ≤ 1 := by
  set Q := multiWeightMatrix U_prior lam
  have hQ_eq := multiWeightMatrix_eq_of_isOrthonormalCols hU lam
  change Q = U_prior * Matrix.diagonal lam * U_priorᵀ + (1 - U_prior * U_priorᵀ) at hQ_eq
  have hUtU : U_priorᵀ * U_prior = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hP_sym : (1 - U_prior * U_priorᵀ)ᵀ = 1 - U_prior * U_priorᵀ := by
    simp [Matrix.transpose_sub, Matrix.transpose_mul]
  have hPU : (1 - U_prior * U_priorᵀ) * U_prior = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hUtU, Matrix.mul_one, sub_self]
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  let y : EuclideanSpace ℝ (Fin r') := U_priorᵀ.toEuclideanLin x
  let z : EuclideanSpace ℝ (Fin n) := (1 - U_prior * U_priorᵀ).toEuclideanLin x
  have hinner_orth : ∀ w : EuclideanSpace ℝ (Fin r'),
      ⟪U_prior.toEuclideanLin w, z⟫_ℝ = 0 := fun w ↦ by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial] at hP_sym
    calc ⟪U_prior.toEuclideanLin w, z⟫_ℝ
        = ⟪(1 - U_prior * U_priorᵀ).toEuclideanLin.adjoint (U_prior.toEuclideanLin w), x⟫_ℝ :=
          (LinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪(1 - U_prior * U_priorᵀ).toEuclideanLin (U_prior.toEuclideanLin w), x⟫_ℝ := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hP_sym]
      _ = ⟪((1 - U_prior * U_priorᵀ) * U_prior).toEuclideanLin w, x⟫_ℝ := by
          rw [toEuclideanLin_mul_apply]
      _ = 0 := by rw [hPU, map_zero, LinearMap.zero_apply, inner_zero_left]
  have hU_iso : ∀ w : EuclideanSpace ℝ (Fin r'), ‖U_prior.toEuclideanLin w‖ ^ 2 = ‖w‖ ^ 2 :=
    fun w ↦ by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      calc ⟪U_prior.toEuclideanLin w, U_prior.toEuclideanLin w⟫_ℝ
          = ⟪U_prior.toEuclideanLin.adjoint (U_prior.toEuclideanLin w), w⟫_ℝ :=
            (LinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪(U_priorᵀ * U_prior).toEuclideanLin w, w⟫_ℝ := by
            rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              Matrix.conjTranspose_eq_transpose_of_trivial, toEuclideanLin_mul_apply]
        _ = ⟪w, w⟫_ℝ := by rw [hUtU, toEuclideanLin_one_apply]
  have hx_split : U_prior.toEuclideanLin y + z = x := by
    have hUy : U_prior.toEuclideanLin y = (U_prior * U_priorᵀ).toEuclideanLin x :=
      toEuclideanLin_mul_apply U_prior U_priorᵀ x
    change U_prior.toEuclideanLin y + (1 - U_prior * U_priorᵀ).toEuclideanLin x = x
    rw [hUy, ← LinearMap.add_apply, ← map_add, add_sub_cancel, toEuclideanLin_one_apply]
  have hQx : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q) x =
      U_prior.toEuclideanLin ((Matrix.diagonal lam).toEuclideanLin y) + z := by
    change Q.toEuclideanLin x = _
    rw [hQ_eq, map_add, LinearMap.add_apply]
    congr 1
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hpyth_x : ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
    calc ‖x‖ ^ 2 = ‖U_prior.toEuclideanLin y + z‖ ^ 2 := by rw [hx_split]
      _ = ‖U_prior.toEuclideanLin y‖ ^ 2 + ‖z‖ ^ 2 := by
          rw [norm_add_sq_real, hinner_orth y, mul_zero, add_zero]
      _ = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by rw [hU_iso y]
  have hpyth_Q : ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q) x‖ ^ 2 =
      ‖(Matrix.diagonal lam).toEuclideanLin y‖ ^ 2 + ‖z‖ ^ 2 := by
    calc ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q) x‖ ^ 2
        = ‖U_prior.toEuclideanLin ((Matrix.diagonal lam).toEuclideanLin y) + z‖ ^ 2 := by
          rw [hQx]
      _ = ‖U_prior.toEuclideanLin ((Matrix.diagonal lam).toEuclideanLin y)‖ ^ 2 + ‖z‖ ^ 2 := by
          rw [norm_add_sq_real, hinner_orth _, mul_zero, add_zero]
      _ = ‖(Matrix.diagonal lam).toEuclideanLin y‖ ^ 2 + ‖z‖ ^ 2 := by rw [hU_iso]
  have hdiag_le : ‖(Matrix.diagonal lam).toEuclideanLin y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hmul : ((Matrix.diagonal lam).toEuclideanLin y).ofLp j = lam j * y.ofLp j := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [hmul, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    have hl2 : lam j ^ 2 ≤ 1 := by nlinarith [(hlam j).1, (hlam j).2]
    nlinarith [sq_nonneg (y.ofLp j)]
  linarith

/-- **Eq. (31) (exact equality under `r' < n`)** (Appendix A-A, `multiweight_main.tex`,
L697–699): when `r' < n`, `(colSubspace U_prior)ᗮ` is nontrivial, yielding
`‖multiWeightMatrix U_prior lam‖ = 1`. -/
theorem l2_opNorm_multiWeightMatrix_eq_one {n r' : ℕ} {U_prior : Matrix (Fin n) (Fin r') ℝ}
    (hU : U_prior.IsOrthonormalCols) {lam : Fin r' → ℝ} (hlam : ∀ j, lam j ∈ Set.Icc 0 1)
    (hr'n : r' < n) :
    ‖multiWeightMatrix U_prior lam‖ = 1 := by
  refine le_antisymm (l2_opNorm_multiWeightMatrix_le_one hU hlam) ?_
  have hfr_le : Module.finrank ℝ (colSubspace U_prior) ≤ r' := by
    rw [colSubspace_def]
    exact (LinearMap.finrank_range_le U_prior.toEuclideanLin).trans (by simp)
  have hadd := Submodule.finrank_add_finrank_orthogonal (colSubspace U_prior)
  have hfin_n : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hpos : 0 < Module.finrank ℝ (colSubspace U_prior)ᗮ := by omega
  have hne_bot : (colSubspace U_prior)ᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    omega
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hu_mem : u ∈ (colSubspace U_prior)ᗮ := Submodule.smul_mem _ _ hv_mem
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have hUtu : U_priorᵀ.toEuclideanLin u = 0 := by
    ext j
    have hcol_mem : WithLp.toLp 2 (fun i ↦ U_prior i j) ∈ colSubspace U_prior := by
      rw [colSubspace_eq_span_cols]
      exact Submodule.subset_span ⟨j, rfl⟩
    have hinner : ⟪WithLp.toLp 2 (fun i ↦ U_prior i j), u⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hcol_mem hu_mem
    have hcomp : (U_priorᵀ.toEuclideanLin u).ofLp j =
        ⟪WithLp.toLp 2 (fun i ↦ U_prior i j), u⟫_ℝ := by
      rw [PiLp.inner_apply]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
    simp [hcomp, hinner]
  have hQu :
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (multiWeightMatrix U_prior lam)) u = u := by
    have horth_u : (subspaceOrthProjMatrix (colSubspace U_prior)).toEuclideanLin u = u := by
      rw [subspaceOrthProjMatrix_def, map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply,
        ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_subspaceProjMatrix,
        ContinuousLinearMap.coe_coe, (Submodule.starProjection_apply_eq_zero_iff _).mpr hu_mem,
        sub_zero]
    change (multiWeightMatrix U_prior lam).toEuclideanLin u = u
    rw [multiWeightMatrix_def, map_add, LinearMap.add_apply, horth_u]
    have hfirst : (U_prior * Matrix.diagonal lam * U_priorᵀ).toEuclideanLin u = 0 := by
      rw [← toEuclideanLin_mul_apply, hUtu, map_zero]
    rw [hfirst, zero_add]
  calc (1 : ℝ) = ‖u‖ := hu_norm.symm
    _ = ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (multiWeightMatrix U_prior lam)) u‖ := by
        rw [hQu]
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (multiWeightMatrix U_prior lam)‖ * ‖u‖ :=
        ContinuousLinearMap.le_opNorm _ u
    _ = ‖multiWeightMatrix U_prior lam‖ := by
        rw [Matrix.cstar_norm_def, hu_norm, mul_one]

/-- **Sharpness counterexample for Eq. (31) when `r' = n`**: at `n = r' = 1`, `U_prior = 1`,
and `lam = fun _ ↦ 0`, `‖multiWeightMatrix U_prior lam‖ = 0 < 1`. -/
theorem l2_opNorm_multiWeightMatrix_lt_one_fin_one :
    let U_prior : Matrix (Fin 1) (Fin 1) ℝ := 1
    let lam : Fin 1 → ℝ := fun _ ↦ 0
    U_prior.IsOrthonormalCols ∧ (∀ j, lam j ∈ Set.Icc 0 1) ∧
      ‖multiWeightMatrix U_prior lam‖ = 0 ∧ ‖multiWeightMatrix U_prior lam‖ < 1 := by
  intro U_prior lam
  have hU : U_prior.IsOrthonormalCols := Matrix.isOrthonormalCols_one
  have hQ : multiWeightMatrix U_prior lam = 0 := by
    rw [multiWeightMatrix_eq_of_isOrthonormalCols hU]
    ext i j
    simp [U_prior, lam]
  refine ⟨hU, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp [hQ], by simp [hQ]⟩

/-- **Eq. (31) for `L` (upper bound)** (Appendix A-A, `multiweight_main.tex`, L697–699): under
`r ≤ r'`, `r + r' ≤ n`, and weights in `[0, 1]`, `‖upperFactorL n r r' θ lam1 lam2‖ ≤ 1`. -/
theorem l2_opNorm_upperFactorL_le_one {n r r' : ℕ} (hr : r ≤ r') (hrr' : r + r' ≤ n)
    (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ)
    (hlam1 : ∀ i, lam1 i ∈ Set.Icc 0 1) (hlam2 : ∀ k, lam2 k ∈ Set.Icc 0 1) :
    ‖upperFactorL n r r' θ lam1 lam2‖ ≤ 1 := by
  set U_prior := priorCoordMatrix n r r' θ
  set lam := combineWeights lam1 lam2
  have hU_orth : U_prior.IsOrthonormalCols := isOrthonormalCols_priorCoordMatrix hrr' θ
  have hlam : ∀ j, lam j ∈ Set.Icc 0 1 := fun j ↦ by
    simp only [lam, combineWeights_apply]
    split_ifs with hj
    · exact hlam1 ⟨j.1, hj⟩
    · exact hlam2 ⟨j.1 - r, by omega⟩
  have hqr := multiWeightMatrix_eq_qr hr hrr' (B := (1 : Matrix (Fin n) (Fin n) ℝ))
    (U_prior := U_prior) (θ := θ) (by simp) (by rw [Matrix.one_mul]) lam
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, lam,
    splitWeights1_combineWeights hr lam1 lam2, splitWeights2_combineWeights lam1 lam2] at hqr
  have hnorm_eq : ‖upperFactorL n r r' θ lam1 lam2‖ = ‖multiWeightMatrix U_prior lam‖ := by
    rw [hqr]
    exact (l2_opNorm_mul_left_of_orthogonal
      (orthFactorO_transpose_mul_self (by omega : 2 * r ≤ n) θ lam1) _).symm
  rw [hnorm_eq]
  exact l2_opNorm_multiWeightMatrix_le_one hU_orth hlam

/-- **Eq. (31) for `L` (exact equality under `r' < n`)** (Appendix A-A, `multiweight_main.tex`,
L697–699): under `r ≤ r'`, `r + r' ≤ n`, `r' < n`, and weights in `[0, 1]`,
`‖upperFactorL n r r' θ lam1 lam2‖ = 1`. -/
theorem l2_opNorm_upperFactorL_eq_one {n r r' : ℕ} (hr : r ≤ r') (hrr' : r + r' ≤ n)
    (hr'n : r' < n) (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ)
    (hlam1 : ∀ i, lam1 i ∈ Set.Icc 0 1) (hlam2 : ∀ k, lam2 k ∈ Set.Icc 0 1) :
    ‖upperFactorL n r r' θ lam1 lam2‖ = 1 := by
  set U_prior := priorCoordMatrix n r r' θ
  set lam := combineWeights lam1 lam2
  have hU_orth : U_prior.IsOrthonormalCols := isOrthonormalCols_priorCoordMatrix hrr' θ
  have hlam : ∀ j, lam j ∈ Set.Icc 0 1 := fun j ↦ by
    simp only [lam, combineWeights_apply]
    split_ifs with hj
    · exact hlam1 ⟨j.1, hj⟩
    · exact hlam2 ⟨j.1 - r, by omega⟩
  have hqr := multiWeightMatrix_eq_qr hr hrr' (B := (1 : Matrix (Fin n) (Fin n) ℝ))
    (U_prior := U_prior) (θ := θ) (by simp) (by rw [Matrix.one_mul]) lam
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, lam,
    splitWeights1_combineWeights hr lam1 lam2, splitWeights2_combineWeights lam1 lam2] at hqr
  have hnorm_eq : ‖upperFactorL n r r' θ lam1 lam2‖ = ‖multiWeightMatrix U_prior lam‖ := by
    rw [hqr]
    exact (l2_opNorm_mul_left_of_orthogonal
      (orthFactorO_transpose_mul_self (by omega : 2 * r ≤ n) θ lam1) _).symm
  rw [hnorm_eq]
  exact l2_opNorm_multiWeightMatrix_eq_one hU_orth hlam hr'n

end TopLeftAndSpectralNorm

end Papers.arxiv_2005_10878

end
