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

public import Papers.arxiv_2005_10878.WeightFactorization

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Norm Bounds for Sub-Blocks of `L` and Eftekhari Constants

This module formalizes the block decompositions of `upperFactorL` used in Appendix C
(Eqs. (65), (67)–(68)), the operator norm identities of Lemma 2 (Appendix A-A, Eqs. (35)–(37);
Appendix D, Eqs. (74)–(75)), counterexamples for two printed typographical slips (Lemma 2 L750
sign and Eq. (16) `(1 - a)^2` vs `(1 - a^2)^2`), and angle-monotonicity and pointwise comparison
inequalities for Eftekhari's single-weight constants (Theorem 1 vs Theorem 2, `arXiv:2005.10878v2`),
all under standard Lean axioms.

## Main declarations

- **Sub-blocks and `n × n` splits of `upperFactorL` (Eqs. (30), (65), (67)–(68))**:
  `Papers.arxiv_2005_10878.upperBlockL11`, `Papers.arxiv_2005_10878.upperBlockL12`,
  `Papers.arxiv_2005_10878.upperBlockL22`, `Papers.arxiv_2005_10878.upperBlockL11_12`,
  `Papers.arxiv_2005_10878.upperBlockL22Lam2Diff`,
  `Papers.arxiv_2005_10878.upperFactorLTopRows`,
  `Papers.arxiv_2005_10878.upperFactorLLowerDiag`,
  `Papers.arxiv_2005_10878.upperFactorLHeadI`,
  `Papers.arxiv_2005_10878.upperFactorLPrime`,
  `Papers.arxiv_2005_10878.upperFactorL_eq_topRows_add_lowerDiag`,
  `Papers.arxiv_2005_10878.upperFactorL_sub_headI_eq_prime`,
  `Papers.arxiv_2005_10878.l2_opNorm_upperFactorLLowerDiag_le_one`,
  `Papers.arxiv_2005_10878.l2_opNorm_upperFactorLHeadI_le_one`.
- **Lemma 2 (Eqs. (35)–(37)) spectral norm identities and discrepancy witnesses**:
  `Papers.arxiv_2005_10878.l2_opNorm_upperBlockL11`,
  `Papers.arxiv_2005_10878.l2_opNorm_upperBlockL12`,
  `Papers.arxiv_2005_10878.l2_opNorm_one_sub_upperBlockL22`,
  `Papers.arxiv_2005_10878.l2_opNorm_one_sub_upperBlockL22_of_mem_Icc`,
  `Papers.arxiv_2005_10878.one_sub_L22_paper_sign_neg`,
  `Papers.arxiv_2005_10878.l2_opNorm_upperBlockL11_12`,
  `Papers.arxiv_2005_10878.l2_opNorm_upperFactorLTopRows`,
  `Papers.arxiv_2005_10878.l2_opNorm_upperFactorLPrime_sq`,
  `Papers.arxiv_2005_10878.l2_opNorm_upperFactorLPrime`,
  `Papers.arxiv_2005_10878.l2_opNorm_upperFactorLPrime_sq_ne_d1Paper`,
  `Papers.arxiv_2005_10878.l2_opNorm_upperBlockL22Lam2Diff`.
- **Eftekhari angle monotonicity and pointwise domination**:
  `Papers.arxiv_2005_10878.alpha3Term_nonneg`,
  `Papers.arxiv_2005_10878.eftekhariAlpha2Term_nonneg`,
  `Papers.arxiv_2005_10878.d1Term_nonneg`,
  `Papers.arxiv_2005_10878.alpha3Term_mono_angle`,
  `Papers.arxiv_2005_10878.eftekhariAlpha2Term_mono_angle`,
  `Papers.arxiv_2005_10878.d1Term_le_eftekhariAlpha2Term_sq`.

## Source correspondence

- `multiweight_main.tex` (`arXiv:2005.10878v2`):
  - Appendix A-A, Lemma 2 (Eqs. (35)–(37), L745–762); Appendix C (Eq. (65), L1015–1053;
    Eqs. (67)–(68), L1063–1106); Appendix D (`Proof of Lemma 2`, Eqs. (74)–(75), L1178–1211);
    and Theorem 1 vs Theorem 2 parameters (Eq. (12), L305–310; Eqs. (14)–(17), L343–348).

## Formalization notes

- In Lemma 2 (`multiweight_main.tex`, L750) and Appendix D (Eq. (75), L1191), the formula for
  `\|I_r - L_{22}\|` prints `(\lambda_1(i) - \Delta_L(i)) / \Delta_L(i)` instead of
  `1 - \lambda_1(i) / \Delta_L(i)` (equivalently `|1 - \lambda_1(i) / \Delta_L(i)|`), giving a
  negative value when `\lambda_1(i) \in [0, 1]` and `\sin \theta_u(i) \ne 0`
  (`one_sub_L22_paper_sign_neg`).
- In Eq. (16) (`multiweight_main.tex`, L346–347) and Appendix D (Eq. (75), L1210), the second
  numerator prints `(1 - a(i))^2` instead of `(1 - a(i)^2)^2`, which differs from the true
  squared spectral norm `\|L'\|^2` (`l2_opNorm_upperFactorLPrime_sq_ne_d1Paper`).
-/

public section

noncomputable section

namespace Papers.arxiv_2005_10878

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### 1. Sub-Blocks and Algebraic Splits of `upperFactorL` -/

section SubblocksAndSplits

/-- Top-left `r × r` diagonal block `L_{11} = \mathrm{diag}(\Delta_L)` of `upperFactorL`
(Eq. (30), `multiweight_main.tex`, L680–693). -/
def upperBlockL11 (r : ℕ) (θ lam1 : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal (deltaDiag θ lam1)

theorem upperBlockL11_def (r : ℕ) (θ lam1 : Fin r → ℝ) :
    upperBlockL11 r θ lam1 = Matrix.diagonal (deltaDiag θ lam1) := by rfl

@[simp]
theorem upperBlockL11_apply (r : ℕ) (θ lam1 : Fin r → ℝ) (i j : Fin r) :
    upperBlockL11 r θ lam1 i j = if i = j then deltaDiag θ lam1 i else 0 := by
  simp [upperBlockL11_def, Matrix.diagonal_apply]

/-- Super-diagonal `r × r` diagonal block `L_{12}` of `upperFactorL` (Eq. (30),
`multiweight_main.tex`, L680–693). -/
def upperBlockL12 (r : ℕ) (θ lam1 : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal (diagL12Entry θ lam1)

theorem upperBlockL12_def (r : ℕ) (θ lam1 : Fin r → ℝ) :
    upperBlockL12 r θ lam1 = Matrix.diagonal (diagL12Entry θ lam1) := by rfl

@[simp]
theorem upperBlockL12_apply (r : ℕ) (θ lam1 : Fin r → ℝ) (i j : Fin r) :
    upperBlockL12 r θ lam1 i j = if i = j then diagL12Entry θ lam1 i else 0 := by
  simp [upperBlockL12_def, Matrix.diagonal_apply]

/-- Middle-diagonal `r × r` block `L_{22} = \mathrm{diag}(\lambda_1 / \Delta_L)` of
`upperFactorL` (Eq. (30), `multiweight_main.tex`, L680–693). -/
def upperBlockL22 (r : ℕ) (θ lam1 : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal (diagL22Entry θ lam1)

theorem upperBlockL22_def (r : ℕ) (θ lam1 : Fin r → ℝ) :
    upperBlockL22 r θ lam1 = Matrix.diagonal (diagL22Entry θ lam1) := by rfl

@[simp]
theorem upperBlockL22_apply (r : ℕ) (θ lam1 : Fin r → ℝ) (i j : Fin r) :
    upperBlockL22 r θ lam1 i j = if i = j then diagL22Entry θ lam1 i else 0 := by
  simp [upperBlockL22_def, Matrix.diagonal_apply]

/-- Horizontal `r × 2r` block `[L_{11}  L_{12}]` appearing in Eq. (35) and Eq. (65)
(`multiweight_main.tex`, L751, L1050). -/
def upperBlockL11_12 (r : ℕ) (θ lam1 : Fin r → ℝ) : Matrix (Fin r) (Fin (2 * r)) ℝ :=
  Matrix.of fun i j ↦ if j.1 = i.1 then deltaDiag θ lam1 i
    else if j.1 = r + i.1 then diagL12Entry θ lam1 i else 0

theorem upperBlockL11_12_def (r : ℕ) (θ lam1 : Fin r → ℝ) :
    upperBlockL11_12 r θ lam1 = Matrix.of fun i j ↦ if j.1 = i.1 then deltaDiag θ lam1 i
      else if j.1 = r + i.1 then diagL12Entry θ lam1 i else 0 := by rfl

@[simp]
theorem upperBlockL11_12_apply (r : ℕ) (θ lam1 : Fin r → ℝ) (i : Fin r) (j : Fin (2 * r)) :
    upperBlockL11_12 r θ lam1 i j = if j.1 = i.1 then deltaDiag θ lam1 i
      else if j.1 = r + i.1 then diagL12Entry θ lam1 i else 0 := by rfl

/-- Block diagonal `r' × r'` matrix `(I_r - L_{22}) \oplus (I_{r'-r} - \Lambda_2)`
from Lemma 2 (Eq. (37), `multiweight_main.tex`, L753–758). -/
def upperBlockL22Lam2Diff (r r' : ℕ) (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) :
    Matrix (Fin r') (Fin r') ℝ :=
  Matrix.diagonal fun j : Fin r' ↦
    if hj : j.1 < r then 1 - diagL22Entry θ lam1 ⟨j.1, hj⟩ else 1 - lam2 ⟨j.1 - r, by omega⟩

theorem upperBlockL22Lam2Diff_def (r r' : ℕ) (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) :
    upperBlockL22Lam2Diff r r' θ lam1 lam2 = Matrix.diagonal fun j : Fin r' ↦
      if hj : j.1 < r then 1 - diagL22Entry θ lam1 ⟨j.1, hj⟩
      else 1 - lam2 ⟨j.1 - r, by omega⟩ := by rfl

@[simp]
theorem upperBlockL22Lam2Diff_apply (r r' : ℕ) (θ lam1 : Fin r → ℝ)
    (lam2 : Fin (r' - r) → ℝ) (i j : Fin r') :
    upperBlockL22Lam2Diff r r' θ lam1 lam2 i j = if i = j then
        if hj : i.1 < r then 1 - diagL22Entry θ lam1 ⟨i.1, hj⟩ else 1 - lam2 ⟨i.1 - r, by omega⟩
      else 0 := by
  simp [upperBlockL22Lam2Diff_def, Matrix.diagonal_apply]

/-- Embedded `n × n` top-rows operator `[[L_{11}, L_{12}, 0], [0, 0, 0]]` used in the
polarization split Eq. (65) (Appendix C, `multiweight_main.tex`, L1020–1024). -/
def upperFactorLTopRows (n r _r' : ℕ) (θ lam1 : Fin r → ℝ) (_lam2 : Fin (_r' - r) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if hi1 : i.1 < r then
    if j.1 = i.1 then deltaDiag θ lam1 ⟨i.1, hi1⟩
    else if j.1 = r + i.1 then diagL12Entry θ lam1 ⟨i.1, hi1⟩ else 0 else 0

theorem upperFactorLTopRows_def (n r r' : ℕ) (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) :
    upperFactorLTopRows n r r' θ lam1 lam2 = Matrix.of fun i j ↦ if hi1 : i.1 < r then
      if j.1 = i.1 then deltaDiag θ lam1 ⟨i.1, hi1⟩
      else if j.1 = r + i.1 then diagL12Entry θ lam1 ⟨i.1, hi1⟩ else 0 else 0 := by rfl

@[simp]
theorem upperFactorLTopRows_apply (n r r' : ℕ) (θ lam1 : Fin r → ℝ)
    (lam2 : Fin (r' - r) → ℝ) (i j : Fin n) :
    upperFactorLTopRows n r r' θ lam1 lam2 i j = if hi1 : i.1 < r then
      if j.1 = i.1 then deltaDiag θ lam1 ⟨i.1, hi1⟩
      else if j.1 = r + i.1 then diagL12Entry θ lam1 ⟨i.1, hi1⟩ else 0 else 0 := by rfl

/-- Embedded `n × n` lower-diagonal operator `\mathrm{diag}(0_r, L_{22}, \Lambda_2, I_{n-r-r'})`
used in the polarization split Eq. (65) (Appendix C, `multiweight_main.tex`, L1018, L1043). -/
def upperFactorLLowerDiag (n r r' : ℕ) (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦
    if _hi1 : i.1 < r then 0
    else if hi2 : i.1 < 2 * r then diagL22Entry θ lam1 ⟨i.1 - r, by omega⟩
    else if hi3 : i.1 < r + r' then lam2 ⟨i.1 - 2 * r, by omega⟩ else 1

theorem upperFactorLLowerDiag_def (n r r' : ℕ) (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) :
    upperFactorLLowerDiag n r r' θ lam1 lam2 = Matrix.diagonal fun i : Fin n ↦
      if _hi1 : i.1 < r then 0
      else if hi2 : i.1 < 2 * r then diagL22Entry θ lam1 ⟨i.1 - r, by omega⟩
      else if hi3 : i.1 < r + r' then lam2 ⟨i.1 - 2 * r, by omega⟩ else 1 := by rfl

@[simp]
theorem upperFactorLLowerDiag_apply (n r r' : ℕ) (θ lam1 : Fin r → ℝ)
    (lam2 : Fin (r' - r) → ℝ) (i j : Fin n) :
    upperFactorLLowerDiag n r r' θ lam1 lam2 i j = if i = j then
      if _hi1 : i.1 < r then 0
      else if hi2 : i.1 < 2 * r then diagL22Entry θ lam1 ⟨i.1 - r, by omega⟩
      else if hi3 : i.1 < r + r' then lam2 ⟨i.1 - 2 * r, by omega⟩ else 1 else 0 := by
  simp [upperFactorLLowerDiag_def, Matrix.diagonal_apply]

/-- Embedded `n × n` head-identity operator `\mathrm{diag}(L_{11}, I_{n-r})` used in
Eq. (68) (Appendix C, `multiweight_main.tex`, L1084–1087, L1095–1098). -/
def upperFactorLHeadI (n r : ℕ) (θ lam1 : Fin r → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if hi1 : i.1 < r then deltaDiag θ lam1 ⟨i.1, hi1⟩ else 1

theorem upperFactorLHeadI_def (n r : ℕ) (θ lam1 : Fin r → ℝ) :
    upperFactorLHeadI n r θ lam1 = Matrix.diagonal fun i : Fin n ↦
      if hi1 : i.1 < r then deltaDiag θ lam1 ⟨i.1, hi1⟩ else 1 := by rfl

@[simp]
theorem upperFactorLHeadI_apply (n r : ℕ) (θ lam1 : Fin r → ℝ) (i j : Fin n) :
    upperFactorLHeadI n r θ lam1 i j = if i = j then
      if hi1 : i.1 < r then deltaDiag θ lam1 ⟨i.1, hi1⟩ else 1 else 0 := by
  simp [upperFactorLHeadI_def, Matrix.diagonal_apply]

/-- Embedded `n × n` residual operator `L' = L - \mathrm{diag}(L_{11}, I_{n-r})` defined in
Eq. (67) (Appendix C, `multiweight_main.tex`, L1063–1070). -/
def upperFactorLPrime (n r r' : ℕ) (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hi1 : i.1 < r then if j.1 = r + i.1 then diagL12Entry θ lam1 ⟨i.1, hi1⟩ else 0
    else if hi2 : i.1 < 2 * r then
      if j.1 = i.1 then diagL22Entry θ lam1 ⟨i.1 - r, by omega⟩ - 1 else 0
    else if hi3 : i.1 < r + r' then
      if j.1 = i.1 then lam2 ⟨i.1 - 2 * r, by omega⟩ - 1 else 0
    else 0

theorem upperFactorLPrime_def (n r r' : ℕ) (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) :
    upperFactorLPrime n r r' θ lam1 lam2 = Matrix.of fun i j ↦
      if hi1 : i.1 < r then if j.1 = r + i.1 then diagL12Entry θ lam1 ⟨i.1, hi1⟩ else 0
      else if hi2 : i.1 < 2 * r then
        if j.1 = i.1 then diagL22Entry θ lam1 ⟨i.1 - r, by omega⟩ - 1 else 0
      else if hi3 : i.1 < r + r' then
        if j.1 = i.1 then lam2 ⟨i.1 - 2 * r, by omega⟩ - 1 else 0
      else 0 := by rfl

@[simp]
theorem upperFactorLPrime_apply (n r r' : ℕ) (θ lam1 : Fin r → ℝ)
    (lam2 : Fin (r' - r) → ℝ) (i j : Fin n) :
    upperFactorLPrime n r r' θ lam1 lam2 i j =
      if hi1 : i.1 < r then if j.1 = r + i.1 then diagL12Entry θ lam1 ⟨i.1, hi1⟩ else 0
      else if hi2 : i.1 < 2 * r then
        if j.1 = i.1 then diagL22Entry θ lam1 ⟨i.1 - r, by omega⟩ - 1 else 0
      else if hi3 : i.1 < r + r' then
        if j.1 = i.1 then lam2 ⟨i.1 - 2 * r, by omega⟩ - 1 else 0
      else 0 := by rfl

/-- Exact additive decomposition `L = L_{\mathrm{top}} + \mathrm{diag}(0_r, L_{22}, \Lambda_2,
I_{n-r-r'})` used in Eq. (65) (Appendix C, `multiweight_main.tex`, L1017–1025). -/
theorem upperFactorL_eq_topRows_add_lowerDiag (n r r' : ℕ) (θ lam1 : Fin r → ℝ)
    (lam2 : Fin (r' - r) → ℝ) :
    upperFactorL n r r' θ lam1 lam2 =
      upperFactorLTopRows n r r' θ lam1 lam2 + upperFactorLLowerDiag n r r' θ lam1 lam2 := by
  ext i j
  simp only [Matrix.add_apply, upperFactorL_apply, upperFactorLTopRows_apply,
    upperFactorLLowerDiag_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; split_ifs <;> ring
  · have hji : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm)
    simp only [hij, hji, ↓reduceIte]; split_ifs <;> ring

/-- Exact residual identity `L - \mathrm{diag}(L_{11}, I_{n-r}) = L'` used in Eqs. (67)–(68)
(Appendix C, `multiweight_main.tex`, L1064–1070, L1084–1092). -/
theorem upperFactorL_sub_headI_eq_prime (n r r' : ℕ) (θ lam1 : Fin r → ℝ)
    (lam2 : Fin (r' - r) → ℝ) :
    upperFactorL n r r' θ lam1 lam2 - upperFactorLHeadI n r θ lam1 =
      upperFactorLPrime n r r' θ lam1 lam2 := by
  ext i j
  simp only [Matrix.sub_apply, upperFactorL_apply, upperFactorLHeadI_apply,
    upperFactorLPrime_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi1 : i.1 < r
    · have hr0 : r ≠ 0 := by omega
      simp [hi1, hr0]
    · simp [hi1]; split_ifs <;> ring
  · have hji : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm)
    simp only [hij, hji, ↓reduceIte]; split_ifs <;> ring

private lemma l2_opNorm_diagonal {k : ℕ} (d : Fin k → ℝ) :
    ‖Matrix.diagonal d‖ = finMaxNonneg (fun i ↦ |d i|) := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (finMaxNonneg_nonneg _)]
    intro i; rw [Real.norm_eq_abs]; exact le_finMaxNonneg (fun i ↦ |d i|) i
  · rw [finMaxNonneg_le_iff]
    refine ⟨norm_nonneg d, fun i ↦ ?_⟩
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm d i

/-- Operator norm bound `\|\mathrm{diag}(0_r, L_{22}, \Lambda_2, I_{n-r-r'})\| \le 1` for weights
in `[0, 1]` (Eq. (65), Appendix C, `multiweight_main.tex`, L1051–1052). -/
theorem l2_opNorm_upperFactorLLowerDiag_le_one {n r r' : ℕ} (θ lam1 : Fin r → ℝ)
    (lam2 : Fin (r' - r) → ℝ) (hlam1 : ∀ i, lam1 i ∈ Set.Icc 0 1)
    (hlam2 : ∀ k, lam2 k ∈ Set.Icc 0 1) :
    ‖upperFactorLLowerDiag n r r' θ lam1 lam2‖ ≤ 1 := by
  rw [upperFactorLLowerDiag_def, l2_opNorm_diagonal, finMaxNonneg_le_iff]
  refine ⟨zero_le_one, fun i ↦ ?_⟩
  split_ifs with hi1 hi2 hi3
  · simp
  · have hmem := diagL22Entry_mem_Icc (θ := θ) (hlam1 ⟨i.1 - r, by omega⟩)
    rw [abs_of_nonneg hmem.1]; exact hmem.2
  · have hmem := hlam2 ⟨i.1 - 2 * r, by omega⟩
    rw [abs_of_nonneg hmem.1]; exact hmem.2
  · norm_num

/-- Operator norm bound `\|\mathrm{diag}(L_{11}, I_{n-r})\| \le 1` for weights in `[0, 1]`
(Eq. (68), Appendix C, `multiweight_main.tex`, L1103–1105). -/
theorem l2_opNorm_upperFactorLHeadI_le_one {n r : ℕ} (θ lam1 : Fin r → ℝ)
    (hlam1 : ∀ i, lam1 i ∈ Set.Icc 0 1) :
    ‖upperFactorLHeadI n r θ lam1‖ ≤ 1 := by
  rw [upperFactorLHeadI_def, l2_opNorm_diagonal, finMaxNonneg_le_iff]
  refine ⟨zero_le_one, fun i ↦ ?_⟩
  split_ifs with hi1
  · rw [abs_of_nonneg (deltaDiag_nonneg θ lam1 ⟨i.1, hi1⟩)]
    exact deltaDiag_le_one (hlam1 _)
  · norm_num

end SubblocksAndSplits

/-! ### 2. Lemma 2 (Eqs. (35)–(37)) Spectral Norm Identities and Discrepancy Witnesses -/

section Lemma2SpectralNorms

private lemma finMaxNonneg_sq {k : ℕ} {f : Fin k → ℝ} (hf : ∀ i, 0 ≤ f i) :
    finMaxNonneg (fun i ↦ f i ^ 2) = finMaxNonneg f ^ 2 := by
  refine le_antisymm ?_ ?_
  · rw [finMaxNonneg_le_iff]
    exact ⟨sq_nonneg _, fun i ↦ pow_le_pow_left₀ (hf i) (le_finMaxNonneg f i) 2⟩
  · have hsqrt : finMaxNonneg f ≤ Real.sqrt (finMaxNonneg (fun i ↦ f i ^ 2)) := by
      rw [finMaxNonneg_le_iff]
      refine ⟨Real.sqrt_nonneg _, fun i ↦ ?_⟩
      calc f i = Real.sqrt (f i ^ 2) := (Real.sqrt_sq (hf i)).symm
        _ ≤ Real.sqrt (finMaxNonneg (fun i ↦ f i ^ 2)) :=
          Real.sqrt_le_sqrt (le_finMaxNonneg (fun i ↦ f i ^ 2) i)
    calc finMaxNonneg f ^ 2
        ≤ Real.sqrt (finMaxNonneg (fun i ↦ f i ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (finMaxNonneg_nonneg f) hsqrt 2
      _ = finMaxNonneg (fun i ↦ f i ^ 2) := Real.sq_sqrt (finMaxNonneg_nonneg _)

private lemma sum_univ_pair_of_eq_zero {n : ℕ} (x₁ x₂ : Fin n) (hne : x₁ ≠ x₂)
    (g : Fin n → ℝ) (hg : ∀ x : Fin n, x ≠ x₁ → x ≠ x₂ → g x = 0) :
    ∑ x : Fin n, g x = g x₁ + g x₂ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x₂⟩),
    Finset.sum_eq_zero, add_zero]
  intro x hx
  rcases Finset.mem_erase.mp hx with ⟨hx2, hx1⟩
  exact hg x (Finset.mem_erase.mp hx1).1 hx2

private lemma l2_opNorm_sq_eq_l2_opNorm_mul_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ‖A * Aᵀ‖ := by
  have h1 : A * Aᵀ = (Aᴴ)ᴴ * Aᴴ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [h1, Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.l2_opNorm_conjTranspose, sq]

private lemma l2_opNorm_sq_eq_l2_opNorm_transpose_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ‖Aᵀ * A‖ := by
  have h1 : Aᵀ * A = Aᴴ * A := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [h1, Matrix.l2_opNorm_conjTranspose_mul_self, sq]

/-- Nonnegativity of `alpha3Term w θ` for all real weights and angles. -/
theorem alpha3Term_nonneg (w θ : ℝ) : 0 ≤ alpha3Term w θ := by
  rw [alpha3Term_def]; split_ifs <;> first | exact le_rfl | exact Real.sqrt_nonneg _

/-- Nonnegativity of `eftekhariAlpha2Term w θ` for all real weights and angles. -/
theorem eftekhariAlpha2Term_nonneg (w θ : ℝ) : 0 ≤ eftekhariAlpha2Term w θ := by
  rw [eftekhariAlpha2Term_def]; split_ifs <;> first | exact le_rfl | exact Real.sqrt_nonneg _

/-- Nonnegativity of `d1Term a θ` for all real weights and angles. -/
theorem d1Term_nonneg (a θ : ℝ) : 0 ≤ d1Term a θ := by
  rw [d1Term_def]; split_ifs <;> first | exact le_rfl | positivity

private lemma deltaDiag_sq_add_diagL12Entry_sq {r : ℕ} (θ lam1 : Fin r → ℝ) (i : Fin r) :
    deltaDiag θ lam1 i ^ 2 + diagL12Entry θ lam1 i ^ 2 = alpha3Term (lam1 i) (θ i) ^ 2 := by
  rw [diagL12Entry_def, alpha3Term_def]
  have hsq := deltaDiag_sq θ lam1 i
  by_cases hΔ : deltaDiag θ lam1 i = 0
  · have hden : lam1 i ^ 2 * Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2 = 0 := by
      rw [← hsq, hΔ]; norm_num
    simp [hΔ, hden]
  · have hden_ne : lam1 i ^ 2 * Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2 ≠ 0 := by
      rw [← hsq]; exact pow_ne_zero 2 hΔ
    have hden_pos : 0 < lam1 i ^ 2 * Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2 := by
      rw [← hsq]; exact sq_pos_of_ne_zero hΔ
    have hnum_nn : 0 ≤ lam1 i ^ 4 * Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2 := by positivity
    simp only [hΔ, hden_ne, ↓reduceIte]
    simp only [div_pow, mul_pow, hsq, Real.sq_sqrt (div_nonneg hnum_nn hden_pos.le)]
    have hcs := Real.cos_sq_add_sin_sq (θ i)
    field_simp [hden_ne]
    linear_combination (lam1 i ^ 4 * Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2) * hcs

private lemma diagL12Entry_sq_add_diagL22Entry_sub_one_sq {r : ℕ} (θ lam1 : Fin r → ℝ)
    (i : Fin r) :
    diagL12Entry θ lam1 i ^ 2 + (diagL22Entry θ lam1 i - 1) ^ 2 = d1Term (lam1 i) (θ i) := by
  rw [diagL12Entry_def, diagL22Entry_def, d1Term_def]
  have hsq := deltaDiag_sq θ lam1 i
  by_cases hΔ : deltaDiag θ lam1 i = 0
  · have hden : lam1 i ^ 2 * Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2 = 0 := by
      rw [← hsq, hΔ]; norm_num
    simp [hΔ, hden]
  · have hden_ne : lam1 i ^ 2 * Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2 ≠ 0 := by
      rw [← hsq]; exact pow_ne_zero 2 hΔ
    simp only [hΔ, hden_ne, ↓reduceIte, ← deltaDiag_def θ lam1 i]
    field_simp [hΔ, hden_ne]
    rw [hsq]
    ring

/-- **Lemma 2, part 1** (Appendix A-A, `multiweight_main.tex`, L748; Appendix D, L1188):
`\|L_{11}\| = \max_i \Delta_L(i)`. -/
theorem l2_opNorm_upperBlockL11 (r : ℕ) (θ lam1 : Fin r → ℝ) :
    ‖upperBlockL11 r θ lam1‖ = finMaxNonneg (deltaDiag θ lam1) := by
  rw [upperBlockL11_def, l2_opNorm_diagonal]
  congr 1; ext i; exact abs_of_nonneg (deltaDiag_nonneg θ lam1 i)

/-- **Lemma 2, part 2** (Appendix A-A, `multiweight_main.tex`, L749; Appendix D, L1189):
`\|L_{12}\| = \max_i |L_{12}(i)|`. -/
theorem l2_opNorm_upperBlockL12 (r : ℕ) (θ lam1 : Fin r → ℝ) :
    ‖upperBlockL12 r θ lam1‖ = finMaxNonneg (fun i ↦ |diagL12Entry θ lam1 i|) := by
  rw [upperBlockL12_def, l2_opNorm_diagonal]

/-- Explicit square-root form of `|diagL12Entry θ lam1 i|` matching Lemma 2 (Appendix A-A,
`multiweight_main.tex`, L749). -/
theorem abs_diagL12Entry_eq_sqrt {r : ℕ} (θ lam1 : Fin r → ℝ) (i : Fin r) :
    |diagL12Entry θ lam1 i| =
      Real.sqrt (((1 - lam1 i ^ 2) ^ 2 * Real.cos (θ i) ^ 2 * Real.sin (θ i) ^ 2) /
        (lam1 i ^ 2 * Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2)) := by
  rw [diagL12Entry_def]
  by_cases hΔ : deltaDiag θ lam1 i = 0
  · rcases deltaDiag_eq_zero_iff.mp hΔ with ⟨ha, hs⟩; simp [hΔ, ha, hs]
  · simp only [hΔ, ↓reduceIte]
    rw [← Real.sqrt_sq_eq_abs, ← deltaDiag_sq θ lam1 i]; congr 1; ring

/-- **Lemma 2, part 3 (general absolute-value form)** (Appendix A-A, `multiweight_main.tex`, L750;
Appendix D, L1191): `\|I_r - L_{22}\| = \max_i |1 - \lambda_1(i) / \Delta_L(i)|`. -/
theorem l2_opNorm_one_sub_upperBlockL22 (r : ℕ) (θ lam1 : Fin r → ℝ) :
    ‖1 - upperBlockL22 r θ lam1‖ = finMaxNonneg (fun i ↦ |1 - diagL22Entry θ lam1 i|) := by
  have hdiag : (1 : Matrix (Fin r) (Fin r) ℝ) - upperBlockL22 r θ lam1 =
      Matrix.diagonal (fun i ↦ 1 - diagL22Entry θ lam1 i) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, upperBlockL22_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [hdiag, l2_opNorm_diagonal]

/-- **Lemma 2, part 3 (weights in `[0, 1]`)**: when `\lambda_1(i) \in [0, 1]`,
`\|I_r - L_{22}\| = \max_i (1 - L_{22}(i))`. -/
theorem l2_opNorm_one_sub_upperBlockL22_of_mem_Icc (r : ℕ) (θ lam1 : Fin r → ℝ)
    (hlam1 : ∀ i, lam1 i ∈ Set.Icc 0 1) :
    ‖1 - upperBlockL22 r θ lam1‖ = finMaxNonneg (fun i ↦ 1 - diagL22Entry θ lam1 i) := by
  rw [l2_opNorm_one_sub_upperBlockL22]
  congr 1; ext i; exact abs_of_nonneg (sub_nonneg.mpr (diagL22Entry_mem_Icc (hlam1 i)).2)

/-- **Counterexample to the printed sign in Lemma 2 (`multiweight_main.tex`, L750; Appendix D,
L1191)**: at `r = 1`, `\theta = \pi / 4`, and `\lambda_1 = 1 / 2`, the printed ratio
`(\lambda_1(0) - \Delta_L(0)) / \Delta_L(0)` is strictly negative and strictly less than
`\|I_1 - L_{22}\|`. -/
theorem one_sub_L22_paper_sign_neg :
    let θ : Fin 1 → ℝ := fun _ ↦ Real.pi / 4
    let lam1 : Fin 1 → ℝ := fun _ ↦ 1 / 2
    θ 0 ∈ Set.Icc 0 (Real.pi / 2) ∧ lam1 0 ∈ Set.Icc 0 1 ∧
      (lam1 0 - deltaDiag θ lam1 0) / deltaDiag θ lam1 0 < 0 ∧
      (lam1 0 - deltaDiag θ lam1 0) / deltaDiag θ lam1 0 <
        ‖1 - upperBlockL22 1 θ lam1‖ := by
  intro θ lam1
  have hc : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hs : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hΔsq : deltaDiag θ lam1 0 ^ 2 = 5 / 8 := by
    rw [deltaDiag_sq]; dsimp [θ, lam1]; rw [hc, hs]; nlinarith [hsq2]
  have hΔpos : 0 < deltaDiag θ lam1 0 := by
    rw [deltaDiag_def]
    exact Real.sqrt_pos.mpr (by dsimp [θ, lam1]; rw [hc, hs]; nlinarith [hsq2])
  have hlam0 : lam1 0 = 1 / 2 := rfl
  have hlt : lam1 0 < deltaDiag θ lam1 0 := by
    by_contra hle; push Not at hle; rw [hlam0] at hle; nlinarith [hΔsq, hΔpos]
  have hneg : (lam1 0 - deltaDiag θ lam1 0) / deltaDiag θ lam1 0 < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hlt) hΔpos
  refine ⟨⟨by dsimp [θ]; positivity, by dsimp [θ]; linarith [Real.pi_pos]⟩,
    ⟨by norm_num, by norm_num⟩, hneg, hneg.trans_le (norm_nonneg _)⟩

/-- **Lemma 2, part 4 (Eq. (35), `multiweight_main.tex`, L751; Appendix D, L1199–1203)**:
`\|[L_{11}  L_{12}]\| = \max_i \alpha_3(\lambda_1(i), \theta(i))`. -/
theorem l2_opNorm_upperBlockL11_12 (r : ℕ) (θ lam1 : Fin r → ℝ) :
    ‖upperBlockL11_12 r θ lam1‖ = finMaxNonneg (fun i ↦ alpha3Term (lam1 i) (θ i)) := by
  have hprod : upperBlockL11_12 r θ lam1 * (upperBlockL11_12 r θ lam1)ᵀ =
      Matrix.diagonal (fun i ↦ alpha3Term (lam1 i) (θ i) ^ 2) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have hr0 : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    let x₁ : Fin (2 * r) := ⟨i.1, by omega⟩
    let x₂ : Fin (2 * r) := ⟨r + i.1, by omega⟩
    have hne : x₁ ≠ x₂ := fun h ↦ by
      have hv := congr_arg Fin.val h; dsimp [x₁, x₂] at hv; omega
    rw [sum_univ_pair_of_eq_zero x₁ x₂ hne _ (fun k hk1 hk2 ↦ by
      have hk1' : k.1 ≠ i.1 := fun h ↦ hk1 (Fin.ext h)
      have hk2' : k.1 ≠ r + i.1 := fun h ↦ hk2 (Fin.ext h)
      simp [upperBlockL11_12_apply, hk1', hk2'])]
    have hx2_ne : (r + i.1 = i.1) = False := eq_false (by omega)
    dsimp [x₁, x₂]
    simp only [upperBlockL11_12_apply, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp only [hx2_ne, ↓reduceIte, ← sq]
      exact deltaDiag_sq_add_diagL12Entry_sq θ lam1 i
    · have hij_v : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      have hij_r1 : i.1 ≠ r + j.1 := by omega
      have hij_r2 : r + i.1 ≠ j.1 := by omega
      simp [hij, hij_v, hij_r1, hij_r2]
  have hsq : ‖upperBlockL11_12 r θ lam1‖ ^ 2 =
      finMaxNonneg (fun i ↦ alpha3Term (lam1 i) (θ i)) ^ 2 := by
    rw [l2_opNorm_sq_eq_l2_opNorm_mul_transpose, hprod, l2_opNorm_diagonal,
      ← finMaxNonneg_sq (fun i ↦ alpha3Term_nonneg (lam1 i) (θ i))]
    congr 1; ext i; exact abs_of_nonneg (sq_nonneg _)
  exact (sq_eq_sq₀ (norm_nonneg _) (finMaxNonneg_nonneg _)).mp hsq

/-- **Spectral norm of the embedded `n × n` top-rows block `[[L_{11}, L_{12}, 0], [0, 0, 0]]`**
(Eq. (65), Appendix C, `multiweight_main.tex`, L1050). Under `2 * r \le n` (in particular whenever
`r \le r'` and `r + r' \le n`), `\|L_{\mathrm{top}}\| = \max_i \alpha_3(\lambda_1(i), \theta(i))`.
-/
theorem l2_opNorm_upperFactorLTopRows {n r r' : ℕ} (h2r : 2 * r ≤ n)
    (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) :
    ‖upperFactorLTopRows n r r' θ lam1 lam2‖ =
      finMaxNonneg (fun i ↦ alpha3Term (lam1 i) (θ i)) := by
  let d : Fin n → ℝ := fun i ↦
    if hi : i.1 < r then alpha3Term (lam1 ⟨i.1, hi⟩) (θ ⟨i.1, hi⟩) ^ 2 else 0
  have hprod : upperFactorLTopRows n r r' θ lam1 lam2 *
      (upperFactorLTopRows n r r' θ lam1 lam2)ᵀ = Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hi : i.1 < r
    · let x₁ : Fin n := i
      let x₂ : Fin n := ⟨r + i.1, by omega⟩
      have hne : x₁ ≠ x₂ := fun h ↦ by
        have hv := congr_arg Fin.val h; dsimp [x₁, x₂] at hv; omega
      rw [sum_univ_pair_of_eq_zero x₁ x₂ hne _ (fun k hk1 hk2 ↦ by
        have hk1' : k.1 ≠ i.1 := fun h ↦ hk1 (Fin.ext h)
        have hk2' : k.1 ≠ r + i.1 := fun h ↦ hk2 (Fin.ext h)
        simp [upperFactorLTopRows_apply, hi, hk1', hk2'])]
      have hx2_ne : (r + i.1 = i.1) = False := eq_false (by omega)
      dsimp [x₁, x₂]
      simp only [upperFactorLTopRows_apply, hi, ↓reduceDIte, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [d, hi, ↓reduceDIte, hx2_ne, ↓reduceIte, ← sq]
        exact deltaDiag_sq_add_diagL12Entry_sq θ lam1 ⟨i.1, hi⟩
      · have hij_v : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        by_cases hj : j.1 < r
        · have hij_r1 : i.1 ≠ r + j.1 := by omega
          have hij_r2 : r + i.1 ≠ j.1 := by omega
          simp [hij, hj, hij_v, hij_r1, hij_r2]
        · simp [hij, hj]
    · simp only [d, hi, ↓reduceDIte, ite_self]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [upperFactorLTopRows_apply, hi]
  have hmax : finMaxNonneg (fun i ↦ |d i|) =
      finMaxNonneg (fun i : Fin r ↦ alpha3Term (lam1 i) (θ i) ^ 2) := by
    refine le_antisymm ?_ ?_
    · rw [finMaxNonneg_le_iff]
      refine ⟨finMaxNonneg_nonneg _, fun i ↦ ?_⟩
      dsimp [d]; split_ifs with hi
      · rw [abs_of_nonneg (sq_nonneg _)]
        exact le_finMaxNonneg (fun k : Fin r ↦ alpha3Term (lam1 k) (θ k) ^ 2) ⟨i.1, hi⟩
      · simp [finMaxNonneg_nonneg]
    · rw [finMaxNonneg_le_iff]
      refine ⟨finMaxNonneg_nonneg _, fun k ↦ ?_⟩
      let i : Fin n := ⟨k.1, by omega⟩
      have hi : d i = alpha3Term (lam1 k) (θ k) ^ 2 := by simp [d, i, k.isLt]
      calc alpha3Term (lam1 k) (θ k) ^ 2 = |d i| := by rw [hi, abs_of_nonneg (sq_nonneg _)]
        _ ≤ finMaxNonneg (fun j ↦ |d j|) := le_finMaxNonneg (fun j ↦ |d j|) i
  have hsq : ‖upperFactorLTopRows n r r' θ lam1 lam2‖ ^ 2 =
      finMaxNonneg (fun i ↦ alpha3Term (lam1 i) (θ i)) ^ 2 := by
    rw [l2_opNorm_sq_eq_l2_opNorm_mul_transpose, hprod, l2_opNorm_diagonal, hmax,
      finMaxNonneg_sq (fun i ↦ alpha3Term_nonneg (lam1 i) (θ i))]
  exact (sq_eq_sq₀ (norm_nonneg _) (finMaxNonneg_nonneg _)).mp hsq

/-- **Lemma 2, part 5 (Eq. (36), squared form)** (`multiweight_main.tex`, L752; Appendix D,
L1204–1210): under `r \le r'` and `r + r' \le n`,
`\|L'\|^2 = \max(d_1(\theta, \lambda_1), d_2(\lambda_2))`. -/
theorem l2_opNorm_upperFactorLPrime_sq {n r r' : ℕ} (hr : r ≤ r') (hrr' : r + r' ≤ n)
    (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) :
    ‖upperFactorLPrime n r r' θ lam1 lam2‖ ^ 2 = dMax θ lam1 lam2 := by
  have h2r : 2 * r ≤ n := by omega
  let d : Fin n → ℝ := fun j ↦
    if _hj1 : j.1 < r then 0
    else if hj2 : j.1 < 2 * r then d1Term (lam1 ⟨j.1 - r, by omega⟩) (θ ⟨j.1 - r, by omega⟩)
    else if hj3 : j.1 < r + r' then (lam2 ⟨j.1 - 2 * r, by omega⟩ - 1) ^ 2
    else 0
  have hprod : (upperFactorLPrime n r r' θ lam1 lam2)ᵀ *
      upperFactorLPrime n r r' θ lam1 lam2 = Matrix.diagonal d := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hj1 : j₁.1 < r
    · have hz : ∀ i : Fin n, upperFactorLPrime n r r' θ lam1 lam2 i j₁ = 0 := fun i ↦ by
        rw [upperFactorLPrime_apply]; split_ifs <;> first | rfl | (exfalso; omega)
      simp only [d, hj1, ↓reduceDIte, ite_self]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [Matrix.transpose_apply, hz i, zero_mul]
    · by_cases hj2 : j₁.1 < 2 * r
      · let x₁ : Fin n := ⟨j₁.1 - r, by omega⟩
        let x₂ : Fin n := j₁
        have hne : x₁ ≠ x₂ := fun h ↦ by
          have hv := congr_arg Fin.val h; dsimp [x₁, x₂] at hv; omega
        rw [sum_univ_pair_of_eq_zero x₁ x₂ hne _ (fun i hi1 hi2 ↦ by
          have hi1' : i.1 ≠ j₁.1 - r := fun h ↦ hi1 (Fin.ext h)
          have hi2' : i.1 ≠ j₁.1 := fun h ↦ hi2 (Fin.ext h)
          have hL0 : upperFactorLPrime n r r' θ lam1 lam2 i j₁ = 0 := by
            rw [upperFactorLPrime_apply]; split_ifs <;> first | rfl | (exfalso; omega)
          rw [Matrix.transpose_apply, hL0, zero_mul])]
        have hx1_lt : x₁.1 < r := by dsimp [x₁]; omega
        have hx1_eq : (j₁.1 = r + x₁.1) = True := eq_true (by dsimp [x₁]; omega)
        rw [Matrix.transpose_apply, Matrix.transpose_apply]
        by_cases h12 : j₁ = j₂
        · subst h12
          have hself : upperFactorLPrime n r r' θ lam1 lam2 x₁ j₁ =
              diagL12Entry θ lam1 ⟨j₁.1 - r, by omega⟩ := by
            simp only [upperFactorLPrime_apply, hx1_lt, hx1_eq, ↓reduceDIte, ↓reduceIte]; rfl
          have hdiag2 : upperFactorLPrime n r r' θ lam1 lam2 x₂ j₁ =
              diagL22Entry θ lam1 ⟨j₁.1 - r, by omega⟩ - 1 := by
            simp only [upperFactorLPrime_apply, x₂, hj1, hj2, ↓reduceDIte, ↓reduceIte]
          rw [hself, hdiag2, ← sq, ← sq]
          simp only [d, hj1, hj2, ↓reduceDIte, ↓reduceIte]
          exact diagL12Entry_sq_add_diagL22Entry_sub_one_sq θ lam1 ⟨j₁.1 - r, by omega⟩
        · have h12_v : (j₂.1 = j₁.1) = False := eq_false fun h ↦ h12 (Fin.ext h.symm)
          have hne1 : (j₂.1 = r + x₁.1) = False := eq_false (by dsimp [x₁]; omega)
          have hL1 : upperFactorLPrime n r r' θ lam1 lam2 x₁ j₂ = 0 := by
            simp only [upperFactorLPrime_apply, hx1_lt, hne1, ↓reduceDIte, ↓reduceIte]
          have hL2 : upperFactorLPrime n r r' θ lam1 lam2 x₂ j₂ = 0 := by
            simp only [upperFactorLPrime_apply, x₂, hj1, hj2, h12_v, ↓reduceDIte, ↓reduceIte]
          rw [hL1, hL2]; simp [h12]
      · by_cases hj3 : j₁.1 < r + r'
        · rw [Finset.sum_eq_single j₁]
          · have hself : upperFactorLPrime n r r' θ lam1 lam2 j₁ j₁ =
                lam2 ⟨j₁.1 - 2 * r, by omega⟩ - 1 := by
              simp only [upperFactorLPrime_apply, hj1, hj2, hj3, ↓reduceDIte, ↓reduceIte]
            by_cases h12 : j₁ = j₂
            · subst h12; rw [Matrix.transpose_apply, hself]; simp [d, hj1, hj2, hj3, sq]
            · have h12_v : (j₂.1 = j₁.1) = False := eq_false fun h ↦ h12 (Fin.ext h.symm)
              have hL2 : upperFactorLPrime n r r' θ lam1 lam2 j₁ j₂ = 0 := by
                simp only [upperFactorLPrime_apply, hj1, hj2, hj3, h12_v, ↓reduceDIte, ↓reduceIte]
              rw [Matrix.transpose_apply, hL2, mul_zero]; simp [h12]
          · intro i _ hij
            have hij_v : i.1 ≠ j₁.1 := fun h ↦ hij (Fin.ext h)
            have hL0 : upperFactorLPrime n r r' θ lam1 lam2 i j₁ = 0 := by
              rw [upperFactorLPrime_apply]; split_ifs <;> first | rfl | (exfalso; omega)
            rw [Matrix.transpose_apply, hL0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ j₁) h
        · have hz : ∀ i : Fin n, upperFactorLPrime n r r' θ lam1 lam2 i j₁ = 0 := fun i ↦ by
            rw [upperFactorLPrime_apply]; split_ifs <;> first | rfl | (exfalso; omega)
          simp only [d, hj1, hj2, hj3, ↓reduceDIte, ite_self]
          exact Finset.sum_eq_zero fun i _ ↦ by rw [Matrix.transpose_apply, hz i, zero_mul]
  have hmax : finMaxNonneg (fun j ↦ |d j|) = dMax θ lam1 lam2 := by
    rw [dMax_def, d1_def, d2_def]
    refine le_antisymm ?_ ?_
    · rw [finMaxNonneg_le_iff]
      refine ⟨le_max_of_le_left (finMaxNonneg_nonneg _), fun j ↦ ?_⟩
      dsimp [d]; split_ifs with hj1 hj2 hj3
      · simp [finMaxNonneg_nonneg]
      · rw [abs_of_nonneg (d1Term_nonneg _ _)]
        exact le_max_of_le_left
          (le_finMaxNonneg (fun k ↦ d1Term (lam1 k) (θ k)) ⟨j.1 - r, by omega⟩)
      · rw [abs_of_nonneg (sq_nonneg _)]
        exact le_max_of_le_right
          (le_finMaxNonneg (fun m ↦ (lam2 m - 1) ^ 2) ⟨j.1 - 2 * r, by omega⟩)
      · simp [finMaxNonneg_nonneg]
    · rw [max_le_iff]
      refine ⟨finMaxNonneg_le_iff.mpr ⟨finMaxNonneg_nonneg _, fun k ↦ ?_⟩,
        finMaxNonneg_le_iff.mpr ⟨finMaxNonneg_nonneg _, fun m ↦ ?_⟩⟩
      · let j : Fin n := ⟨r + k.1, by omega⟩
        have hj_eq : d j = d1Term (lam1 k) (θ k) := by
          simp [d, j, (by dsimp [j]; omega : ¬ (j.1 < r)), (by dsimp [j]; omega : j.1 < 2 * r)]
        calc d1Term (lam1 k) (θ k) = |d j| := by rw [hj_eq, abs_of_nonneg (d1Term_nonneg _ _)]
          _ ≤ finMaxNonneg (fun j' ↦ |d j'|) := le_finMaxNonneg (fun j' ↦ |d j'|) j
      · let j : Fin n := ⟨2 * r + m.1, by omega⟩
        have hj_eq : d j = (lam2 m - 1) ^ 2 := by
          simp [d, j, (by dsimp [j]; omega : ¬ (j.1 < r)),
            (by dsimp [j]; omega : ¬ (j.1 < 2 * r)), (by dsimp [j]; omega : j.1 < r + r')]
        calc (lam2 m - 1) ^ 2 = |d j| := by rw [hj_eq, abs_of_nonneg (sq_nonneg _)]
          _ ≤ finMaxNonneg (fun j' ↦ |d j'|) := le_finMaxNonneg (fun j' ↦ |d j'|) j
  rw [l2_opNorm_sq_eq_l2_opNorm_transpose_mul, hprod, l2_opNorm_diagonal, hmax]

/-- **Lemma 2, part 5 (Eq. (36), norm form)**: under `r \le r'` and `r + r' \le n`,
`\|L'\| = \sqrt{\max(d_1(\theta, \lambda_1), d_2(\lambda_2))}`. -/
theorem l2_opNorm_upperFactorLPrime {n r r' : ℕ} (hr : r ≤ r') (hrr' : r + r' ≤ n)
    (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ) :
    ‖upperFactorLPrime n r r' θ lam1 lam2‖ = Real.sqrt (dMax θ lam1 lam2) := by
  rw [← l2_opNorm_upperFactorLPrime_sq hr hrr' θ lam1 lam2]
  exact (Real.sqrt_sq (norm_nonneg _)).symm

/-- **Counterexample to the `(1 - a)^2` numerator in Eq. (16) (`multiweight_main.tex`, L346–347;
Appendix D, L1210)**: at `n = 2`, `r = r' = 1`, `\theta = \pi / 4`, and `\lambda_1 = 1 / 2`,
`\|L'\|^2 \ne d_{1,\mathrm{paper}}(\theta, \lambda_1)`. -/
theorem l2_opNorm_upperFactorLPrime_sq_ne_d1Paper :
    let θ : Fin 1 → ℝ := fun _ ↦ Real.pi / 4
    let lam1 : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let lam2 : Fin (1 - 1) → ℝ := fun k ↦ Fin.elim0 k
    θ 0 ∈ Set.Icc 0 (Real.pi / 2) ∧ lam1 0 ∈ Set.Icc 0 1 ∧
      d1Paper θ lam1 < ‖upperFactorLPrime 2 1 1 θ lam1 lam2‖ ^ 2 ∧
      ‖upperFactorLPrime 2 1 1 θ lam1 lam2‖ ^ 2 ≠ d1Paper θ lam1 := by
  intro θ lam1 lam2
  have hsq : ‖upperFactorLPrime 2 1 1 θ lam1 lam2‖ ^ 2 = dMax θ lam1 lam2 :=
    l2_opNorm_upperFactorLPrime_sq (n := 2) le_rfl (by omega) θ lam1 lam2
  have hd2_zero : d2 lam2 = 0 := by
    rw [d2_def]; change finMaxNonneg (fun k : Fin 0 ↦ (lam2 k - 1) ^ 2) = 0
    exact finMaxNonneg_zero_rank _
  have hdMax_eq : dMax θ lam1 lam2 = d1Term (1 / 2) (Real.pi / 4) := by
    rw [dMax_def, hd2_zero, d1_def, max_eq_left (finMaxNonneg_nonneg _)]
    refine le_antisymm (finMaxNonneg_le_iff.mpr ⟨d1Term_nonneg _ _, fun i ↦ by fin_cases i; rfl⟩)
      (le_finMaxNonneg (fun i ↦ d1Term (lam1 i) (θ i)) 0)
  have hd1Paper_eq : d1Paper θ lam1 = d1TermPaper (1 / 2) (Real.pi / 4) := by
    rw [d1Paper_def]
    refine le_antisymm (finMaxNonneg_le_iff.mpr ⟨by rw [d1TermPaper_def]; positivity,
      fun i ↦ by fin_cases i; rfl⟩) (le_finMaxNonneg (fun i ↦ d1TermPaper (lam1 i) (θ i)) 0)
  have hlt : d1TermPaper (1 / 2) (Real.pi / 4) < d1Term (1 / 2) (Real.pi / 4) := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hc : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by rw [Real.cos_pi_div_four]; nlinarith [hsq2]
    have hs : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by rw [Real.sin_pi_div_four]; nlinarith [hsq2]
    rw [d1TermPaper_def, d1Term_def]; simp only [hc, hs]
    have hden : (1 / 2 : ℝ) ^ 2 * (1 / 2) + 1 / 2 ≠ 0 := by norm_num
    simp only [hden, ↓reduceIte]; norm_num
  have hstrict : d1Paper θ lam1 < ‖upperFactorLPrime 2 1 1 θ lam1 lam2‖ ^ 2 := by
    rw [hsq, hdMax_eq, hd1Paper_eq]; exact hlt
  refine ⟨⟨by dsimp [θ]; positivity, by dsimp [θ]; linarith [Real.pi_pos]⟩,
    ⟨by norm_num, by norm_num⟩, hstrict, hstrict.ne'⟩

/-- **Lemma 2, part 6** (Eq. (37), `multiweight_main.tex`, L753–758; Appendix D, L1192–1198):
under `r \le r'` and weights `\lambda_1, \lambda_2 \in [0, 1]`,
`\|(I_r - L_{22}) \oplus (I_{r'-r} - \Lambda_2)\| =
\max(\max_i (1 - L_{22}(i)), \max_k (1 - \Lambda_2(k)))`. -/
theorem l2_opNorm_upperBlockL22Lam2Diff {r r' : ℕ} (hr : r ≤ r')
    (θ lam1 : Fin r → ℝ) (lam2 : Fin (r' - r) → ℝ)
    (hlam1 : ∀ i, lam1 i ∈ Set.Icc 0 1) (hlam2 : ∀ k, lam2 k ∈ Set.Icc 0 1) :
    ‖upperBlockL22Lam2Diff r r' θ lam1 lam2‖ =
      max (finMaxNonneg (fun i ↦ 1 - diagL22Entry θ lam1 i))
        (finMaxNonneg (fun k ↦ 1 - lam2 k)) := by
  let d : Fin r' → ℝ := fun j ↦
    if hj : j.1 < r then 1 - diagL22Entry θ lam1 ⟨j.1, hj⟩
    else 1 - lam2 ⟨j.1 - r, by omega⟩
  rw [upperBlockL22Lam2Diff_def, l2_opNorm_diagonal]
  have hd_nn : ∀ j, 0 ≤ d j := fun j ↦ by
    dsimp [d]; split_ifs with hj
    · exact sub_nonneg.mpr (diagL22Entry_mem_Icc (hlam1 ⟨j.1, hj⟩)).2
    · exact sub_nonneg.mpr (hlam2 ⟨j.1 - r, by omega⟩).2
  have habs : finMaxNonneg (fun j ↦ |d j|) = finMaxNonneg d := by
    congr 1; ext j; exact abs_of_nonneg (hd_nn j)
  rw [habs]
  refine le_antisymm ?_ ?_
  · rw [finMaxNonneg_le_iff]
    refine ⟨le_max_of_le_left (finMaxNonneg_nonneg _), fun j ↦ ?_⟩
    dsimp [d]; split_ifs with hj
    · exact le_max_of_le_left
        (le_finMaxNonneg (fun i ↦ 1 - diagL22Entry θ lam1 i) ⟨j.1, hj⟩)
    · exact le_max_of_le_right (le_finMaxNonneg (fun k ↦ 1 - lam2 k) ⟨j.1 - r, by omega⟩)
  · rw [max_le_iff]
    refine ⟨finMaxNonneg_le_iff.mpr ⟨finMaxNonneg_nonneg _, fun i ↦ ?_⟩,
      finMaxNonneg_le_iff.mpr ⟨finMaxNonneg_nonneg _, fun k ↦ ?_⟩⟩
    · let j : Fin r' := ⟨i.1, Nat.lt_of_lt_of_le i.isLt hr⟩
      have hj_eq : d j = 1 - diagL22Entry θ lam1 i := by simp [d, j, i.isLt]
      rw [← hj_eq]; exact le_finMaxNonneg d j
    · let j : Fin r' := ⟨r + k.1, by omega⟩
      have hj_eq : d j = 1 - lam2 k := by simp [d, j, (by dsimp [j]; omega : ¬ (j.1 < r))]
      rw [← hj_eq]; exact le_finMaxNonneg d j

end Lemma2SpectralNorms

/-! ### 3. Eftekhari Angle Monotonicity and Pointwise Bounds -/

section EftekhariAngleBounds

private lemma sin_sq_le_sin_sq_of_nonneg_le_pi_div_two {θ₁ θ₂ : ℝ}
    (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂) (hpi : θ₂ ≤ Real.pi / 2) :
    Real.sin θ₁ ^ 2 ≤ Real.sin θ₂ ^ 2 := by
  have hs0 : 0 ≤ Real.sin θ₁ :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (h12.trans (hpi.trans (by linarith [Real.pi_pos])))
  have hs12 : Real.sin θ₁ ≤ Real.sin θ₂ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hpi h12
  exact pow_le_pow_left₀ hs0 hs12 2

private lemma trig_weighted_eq (c s a : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    a * c ^ 2 + s ^ 2 = a + (1 - a) * s ^ 2 := by
  linear_combination a * hcs

private lemma quadWeightDenom_le_of_angle_le {w θ₁ θ₂ : ℝ} (hw : w ∈ Set.Icc 0 1)
    (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂) (hpi : θ₂ ≤ Real.pi / 2) :
    w ^ 2 * Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 ≤
      w ^ 2 * Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2 := by
  have hs12 := sin_sq_le_sin_sq_of_nonneg_le_pi_div_two h0 h12 hpi
  have hw2 : w ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
  rw [trig_weighted_eq _ _ _ (Real.cos_sq_add_sin_sq θ₁),
    trig_weighted_eq _ _ _ (Real.cos_sq_add_sin_sq θ₂)]
  nlinarith [hw2, hs12]

/-- Angle monotonicity of `alpha3Term w θ` on `[0, \pi / 2]` when `w \in [0, 1]`
(Eqs. (12), (14), `multiweight_main.tex`, L306–307, L343–344). -/
theorem alpha3Term_mono_angle {w θ₁ θ₂ : ℝ} (hw : w ∈ Set.Icc 0 1)
    (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂) (hpi : θ₂ ≤ Real.pi / 2) :
    alpha3Term w θ₁ ≤ alpha3Term w θ₂ := by
  rw [alpha3Term_def, alpha3Term_def]
  set D₁ := w ^ 2 * Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2
  set D₂ := w ^ 2 * Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2
  set N₁ := w ^ 4 * Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2
  set N₂ := w ^ 4 * Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2
  by_cases hD1 : D₁ = 0
  · simp only [hD1, ↓reduceIte]; split_ifs <;> first | exact le_rfl | exact Real.sqrt_nonneg _
  · have hD1_pos : 0 < D₁ := lt_of_le_of_ne (by positivity) (Ne.symm hD1)
    have hD2_pos : 0 < D₂ := hD1_pos.trans_le (quadWeightDenom_le_of_angle_le hw h0 h12 hpi)
    simp only [hD1, hD2_pos.ne', ↓reduceIte]
    refine Real.sqrt_le_sqrt ((div_le_div_iff₀ hD1_pos hD2_pos).mpr ?_)
    have hs12 := sin_sq_le_sin_sq_of_nonneg_le_pi_div_two h0 h12 hpi
    have hw2 : w ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
    have hD1_eq : D₁ = w ^ 2 + (1 - w ^ 2) * Real.sin θ₁ ^ 2 :=
      trig_weighted_eq _ _ _ (Real.cos_sq_add_sin_sq θ₁)
    have hD2_eq : D₂ = w ^ 2 + (1 - w ^ 2) * Real.sin θ₂ ^ 2 :=
      trig_weighted_eq _ _ _ (Real.cos_sq_add_sin_sq θ₂)
    have hN1_eq : N₁ = w ^ 4 + (1 - w ^ 4) * Real.sin θ₁ ^ 2 :=
      trig_weighted_eq _ _ _ (Real.cos_sq_add_sin_sq θ₁)
    have hN2_eq : N₂ = w ^ 4 + (1 - w ^ 4) * Real.sin θ₂ ^ 2 :=
      trig_weighted_eq _ _ _ (Real.cos_sq_add_sin_sq θ₂)
    have hdiff : N₂ * D₁ - N₁ * D₂ =
        w ^ 2 * (1 - w ^ 2) * (Real.sin θ₂ ^ 2 - Real.sin θ₁ ^ 2) := by
      rw [hN1_eq, hN2_eq, hD1_eq, hD2_eq]; ring
    have hnn : 0 ≤ w ^ 2 * (1 - w ^ 2) * (Real.sin θ₂ ^ 2 - Real.sin θ₁ ^ 2) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hw2)) (sub_nonneg.mpr hs12)
    linarith

/-- Angle monotonicity of `eftekhariAlpha2Term w θ` on `[0, \pi / 2]` when `w \in [0, 1]`
(Eq. (12), `multiweight_main.tex`, L308–310). -/
theorem eftekhariAlpha2Term_mono_angle {w θ₁ θ₂ : ℝ} (hw : w ∈ Set.Icc 0 1)
    (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂) (hpi : θ₂ ≤ Real.pi / 2) :
    eftekhariAlpha2Term w θ₁ ≤ eftekhariAlpha2Term w θ₂ := by
  rw [eftekhariAlpha2Term_def, eftekhariAlpha2Term_def]
  set D₁ := w ^ 2 * Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2
  set D₂ := w ^ 2 * Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2
  by_cases hD1 : D₁ = 0
  · simp only [hD1, ↓reduceIte]; split_ifs <;> first | exact le_rfl | exact Real.sqrt_nonneg _
  · have hD1_pos : 0 < D₁ := lt_of_le_of_ne (by positivity) (Ne.symm hD1)
    have hD2_pos : 0 < D₂ := hD1_pos.trans_le (quadWeightDenom_le_of_angle_le hw h0 h12 hpi)
    simp only [hD1, hD2_pos.ne', ↓reduceIte]
    refine Real.sqrt_le_sqrt ((div_le_div_iff₀ hD1_pos hD2_pos).mpr ?_)
    have hs12 := sin_sq_le_sin_sq_of_nonneg_le_pi_div_two h0 h12 hpi
    have hw2 : w ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
    have hD1_eq : D₁ = w ^ 2 + (1 - w ^ 2) * Real.sin θ₁ ^ 2 :=
      trig_weighted_eq _ _ _ (Real.cos_sq_add_sin_sq θ₁)
    have hD2_eq : D₂ = w ^ 2 + (1 - w ^ 2) * Real.sin θ₂ ^ 2 :=
      trig_weighted_eq _ _ _ (Real.cos_sq_add_sin_sq θ₂)
    have hdiff : 2 * (1 - w ^ 2) * Real.sin θ₂ ^ 2 * D₁ -
          2 * (1 - w ^ 2) * Real.sin θ₁ ^ 2 * D₂ =
        2 * w ^ 2 * (1 - w ^ 2) * (Real.sin θ₂ ^ 2 - Real.sin θ₁ ^ 2) := by
      rw [hD1_eq, hD2_eq]; ring
    have hnn : 0 ≤ 2 * w ^ 2 * (1 - w ^ 2) * (Real.sin θ₂ ^ 2 - Real.sin θ₁ ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sub_nonneg.mpr hw2))
        (sub_nonneg.mpr hs12)
    linarith

/-- Pointwise comparison `d_1(a, \theta) \le \alpha_{2,\mathrm{Eftekhari}}(a, \theta)^2` for
any weight `a \in [0, 1]` and angle `\theta` (Eqs. (12), (16), `multiweight_main.tex`,
L309, L346–347). -/
theorem d1Term_le_eftekhariAlpha2Term_sq {a : ℝ} (ha : a ∈ Set.Icc 0 1) (θ : ℝ) :
    d1Term a θ ≤ eftekhariAlpha2Term a θ ^ 2 := by
  rw [d1Term_def, eftekhariAlpha2Term_def]
  set D := a ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2
  by_cases hD : D = 0
  · simp [hD]
  · have hD_pos : 0 < D := lt_of_le_of_ne (by positivity) (Ne.symm hD)
    have ha2_le : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
    have h1ma2_nn : 0 ≤ 1 - a ^ 2 := sub_nonneg.mpr ha2_le
    have hD_eq : D = a ^ 2 + (1 - a ^ 2) * Real.sin θ ^ 2 :=
      trig_weighted_eq _ _ _ (Real.cos_sq_add_sin_sq θ)
    have ha_le_sqrt : a ≤ Real.sqrt D := by
      calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha.1).symm
        _ ≤ Real.sqrt D :=
          Real.sqrt_le_sqrt (by nlinarith [mul_nonneg h1ma2_nn (sq_nonneg (Real.sin θ))])
    have hterm1 : (Real.sqrt D - a) ^ 2 ≤ (1 - a ^ 2) * Real.sin θ ^ 2 := by
      have hsq_D : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
      nlinarith [mul_nonneg (mul_nonneg zero_le_two ha.1) (sub_nonneg.mpr ha_le_sqrt)]
    have hcos_le : Real.cos θ ^ 2 ≤ 1 := by
      linarith [sq_nonneg (Real.sin θ), Real.cos_sq_add_sin_sq θ]
    have hterm2 : (1 - a ^ 2) ^ 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2 ≤
        (1 - a ^ 2) * Real.sin θ ^ 2 := by
      have h1ma2_le : 1 - a ^ 2 ≤ 1 := by linarith [sq_nonneg a]
      have hprod_le : (1 - a ^ 2) ^ 2 * Real.cos θ ^ 2 ≤ 1 - a ^ 2 := by
        nlinarith [sq_nonneg (1 - a ^ 2)]
      exact mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)
    have hsD_ne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
    have hsq1 : (a / Real.sqrt D - 1) ^ 2 = (Real.sqrt D - a) ^ 2 / D := by
      field_simp [hsD_ne]; rw [Real.sq_sqrt hD_pos.le]; ring
    simp only [hD, ↓reduceIte]
    rw [Real.sq_sqrt (div_nonneg (by positivity) hD_pos.le), hsq1, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hD_pos.le

end EftekhariAngleBounds

end Papers.arxiv_2005_10878

end
