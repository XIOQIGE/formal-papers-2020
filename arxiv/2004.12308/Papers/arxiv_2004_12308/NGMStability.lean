module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenzhen Lu, Yongguang Yu, YangQuan Chen,
   Guojian Ren, Conghui Xu, Shuhui Wang, Zhe Yin, "A fractional-order SEIHDR model for COVID-19
   with inter-city networked coupling effects", arXiv:2004.12308 (v1),
   https://arxiv.org/abs/2004.12308. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.MatignonStability
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2004_12308.Model

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Next-Generation Matrix and Basic Reproduction Number

Formalizes Section 3.2 (Theorem 3.2) of the networked fractional-order SEIHDR epidemic model,
defining the disease-free transmission block $F_1$, diagonal transition blocks $V_{10}, V_{20},
V_{21}, V_{30}, V_{31}(t)$, the reduced $(E, I)$ next-generation matrix, the basic reproduction
number $R_0$, and the $2n \times 2n$ and $3n \times 3n$ block NGM decompositions $(F, V)$,
together with exact spectral-radius equivalence and counterexamples for singular hospitalization
exit rates and column-stacked $V$ transposes.

## Main declarations

* `Papers.arxiv_2004_12308.dfeInfectionMatrix`, `Papers.arxiv_2004_12308.ngmV10`,
  `Papers.arxiv_2004_12308.ngmV20`, `Papers.arxiv_2004_12308.ngmV21`,
  `Papers.arxiv_2004_12308.ngmV30`, `Papers.arxiv_2004_12308.ngmV31`: disease-free
  transmission and transition block matrices.
* `Papers.arxiv_2004_12308.ngmMatrix`, `Papers.arxiv_2004_12308.ngmMatrix_eq_dfe_mul`,
  `Papers.arxiv_2004_12308.basicReproductionNumber`: reduced $(E, I)$ next-generation matrix and
  basic reproduction number $R_0$.
* `Papers.arxiv_2004_12308.ngmF2`, `Papers.arxiv_2004_12308.ngmV2`,
  `Papers.arxiv_2004_12308.ngmF3`, `Papers.arxiv_2004_12308.ngmV3`: block NGM matrices and
  spectral-radius identities (`ngm2_realSpectralRadius_eq`, `ngm3_realSpectralRadius_eq`).
* `Papers.arxiv_2004_12308.ngm3_singular_at_zero_hosp_rate`,
  `Papers.arxiv_2004_12308.not_paper_V_transpose_def`: singularity and transpose-interpretation
  witnesses for the $3n \times 3n$ block matrix $V$.

## Source correspondence

* `ND_luzhenzhen-submitted_version.tex` (`arXiv:2004.12308v1`):
  - Theorem 3.2 (lines 251–267): `ngmMatrix`, `ngmMatrix_eq_dfe_mul`, `basicReproductionNumber`,
    `ngm2_realSpectralRadius_eq`, `ngm3_realSpectralRadius_eq`, `ngm3_singular_at_zero_hosp_rate`,
    `not_paper_V_transpose_def`.

## Formalization notes

* Line 265 writes $V = (V_1, V_2, V_3)$ with $V_1 = (V_{10}, 0, 0)$, $V_2 = (V_{20}, V_{21}, 0)$,
  $V_3 = (0, V_{30}, V_{31})$; interpreting $(V_1, V_2, V_3)$ as columns transposes the true
  block lower-triangular transition matrix and violates $F V^{-1}$ spectral-radius agreement
  (`not_paper_V_transpose_def`).
* When $\lambda_k(t) + \kappa_k(t) = 0$ for some city $k$, `ngmV3` is singular (zero determinant
  and non-invertible, `ngm3_singular_at_zero_hosp_rate`), whereas `ngmV2` and `ngmMatrix` remain
  valid and recover $R_0$.
-/

public section

namespace Papers.arxiv_2004_12308

noncomputable section

open Matrix
open scoped NNReal ENNReal

/-! ### 1. Block Matrices and Next-Generation Matrix -/

section BlockMatricesAndNGM

variable {n : ℕ}

/-- Disease-free transmission block $F_1 = (\beta_{kj} S_0(k) / N_k)_{k,j}$. -/
def dfeInfectionMatrix (p : SEIHDRParams n) (S₀ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k j ↦ p.β k j * S₀ k / p.N k

lemma dfeInfectionMatrix_def (p : SEIHDRParams n) (S₀ : Fin n → ℝ) :
    dfeInfectionMatrix p S₀ = Matrix.of fun k j ↦ p.β k j * S₀ k / p.N k := by rfl

@[simp]
lemma dfeInfectionMatrix_apply (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (k j : Fin n) :
    dfeInfectionMatrix p S₀ k j = p.β k j * S₀ k / p.N k := by rfl

/-- Diagonal transition block $V_{10} = \mathrm{diag}(\mu_{1k} + r_k)$. -/
def ngmV10 (p : SEIHDRParams n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun k ↦ p.μ₁ k + p.r k

lemma ngmV10_def (p : SEIHDRParams n) :
    ngmV10 p = Matrix.diagonal fun k ↦ p.μ₁ k + p.r k := by rfl

@[simp]
lemma ngmV10_apply (p : SEIHDRParams n) (k j : Fin n) :
    ngmV10 p k j = if k = j then p.μ₁ k + p.r k else 0 := by
  exact Matrix.diagonal_apply _ k j

/-- Diagonal transition block $V_{20} = \mathrm{diag}(-r_k)$. -/
def ngmV20 (p : SEIHDRParams n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun k ↦ -p.r k

lemma ngmV20_def (p : SEIHDRParams n) :
    ngmV20 p = Matrix.diagonal fun k ↦ -p.r k := by rfl

@[simp]
lemma ngmV20_apply (p : SEIHDRParams n) (k j : Fin n) :
    ngmV20 p k j = if k = j then -p.r k else 0 := by
  exact Matrix.diagonal_apply _ k j

/-- Diagonal transition block $V_{21} = \mathrm{diag}(\delta_k + \mu_{2k})$. -/
def ngmV21 (p : SEIHDRParams n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun k ↦ p.δ k + p.μ₂ k

lemma ngmV21_def (p : SEIHDRParams n) :
    ngmV21 p = Matrix.diagonal fun k ↦ p.δ k + p.μ₂ k := by rfl

@[simp]
lemma ngmV21_apply (p : SEIHDRParams n) (k j : Fin n) :
    ngmV21 p k j = if k = j then p.δ k + p.μ₂ k else 0 := by
  exact Matrix.diagonal_apply _ k j

/-- Diagonal transition block $V_{30} = \mathrm{diag}(-\delta_k)$. -/
def ngmV30 (p : SEIHDRParams n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun k ↦ -p.δ k

lemma ngmV30_def (p : SEIHDRParams n) :
    ngmV30 p = Matrix.diagonal fun k ↦ -p.δ k := by rfl

@[simp]
lemma ngmV30_apply (p : SEIHDRParams n) (k j : Fin n) :
    ngmV30 p k j = if k = j then -p.δ k else 0 := by
  exact Matrix.diagonal_apply _ k j

/-- Diagonal time-dependent hospitalization exit block $V_{31}(t) = \mathrm{diag}(\lambda_k(t) +
\kappa_k(t))$. -/
def ngmV31 (p : SEIHDRParams n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun k ↦ p.lam k t + p.κ k t

lemma ngmV31_def (p : SEIHDRParams n) (t : ℝ) :
    ngmV31 p t = Matrix.diagonal fun k ↦ p.lam k t + p.κ k t := by rfl

@[simp]
lemma ngmV31_apply (p : SEIHDRParams n) (t : ℝ) (k j : Fin n) :
    ngmV31 p t k j = if k = j then p.lam k t + p.κ k t else 0 := by
  exact Matrix.diagonal_apply _ k j

/-- Reduced $(E, I)$ next-generation matrix
$K_{kj} = \frac{\beta_{kj} S_0(k)}{N_k}
\frac{\delta_j + \mu_{2j} + r_j}{(\delta_j + \mu_{2j})(\mu_{1j} + r_j)}$. -/
def ngmMatrix (p : SEIHDRParams n) (S₀ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k j ↦
    (p.β k j * S₀ k / p.N k) * (p.δ j + p.μ₂ j + p.r j) /
      ((p.δ j + p.μ₂ j) * (p.μ₁ j + p.r j))

lemma ngmMatrix_def (p : SEIHDRParams n) (S₀ : Fin n → ℝ) :
    ngmMatrix p S₀ = Matrix.of fun k j ↦
      (p.β k j * S₀ k / p.N k) * (p.δ j + p.μ₂ j + p.r j) /
        ((p.δ j + p.μ₂ j) * (p.μ₁ j + p.r j)) := by rfl

@[simp]
lemma ngmMatrix_apply (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (k j : Fin n) :
    ngmMatrix p S₀ k j =
      (p.β k j * S₀ k / p.N k) * (p.δ j + p.μ₂ j + p.r j) /
        ((p.δ j + p.μ₂ j) * (p.μ₁ j + p.r j)) := by rfl

lemma ngmMatrix_nonneg {p : SEIHDRParams n} (hp : IsValidSEIHDRParams p)
    {S₀ : Fin n → ℝ} (hS₀ : ∀ k, 0 ≤ S₀ k) (k j : Fin n) :
    0 ≤ ngmMatrix p S₀ k j := by
  rw [ngmMatrix_apply]
  have h1 : 0 ≤ p.β k j * S₀ k / p.N k :=
    div_nonneg (mul_nonneg (hp.hβ_nonneg k j) (hS₀ k)) (hp.hN_pos k).le
  have h2 : 0 ≤ p.δ j + p.μ₂ j + p.r j := by
    linarith [hp.hδ_pos j, hp.hμ₂_pos j, hp.hr_pos j]
  have h3 : 0 < (p.δ j + p.μ₂ j) * (p.μ₁ j + p.r j) :=
    mul_pos (add_pos (hp.hδ_pos j) (hp.hμ₂_pos j)) (add_pos (hp.hμ₁_pos j) (hp.hr_pos j))
  exact div_nonneg (mul_nonneg h1 h2) h3.le

private lemma isUnit_diagonal_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) : IsUnit (Matrix.diagonal d) :=
  Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr (hd i))

private lemma inv_diagonal_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun i ↦ (d i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hd i)]
  · simp [hij]

theorem ngmMatrix_eq_dfe_mul {p : SEIHDRParams n} (hp : IsValidSEIHDRParams p)
    (S₀ : Fin n → ℝ) :
    ngmMatrix p S₀ =
      dfeInfectionMatrix p S₀ * (ngmV21 p - ngmV20 p) * (ngmV21 p * ngmV10 p)⁻¹ := by
  have hdiag : ∀ k, (p.δ k + p.μ₂ k) * (p.μ₁ k + p.r k) ≠ 0 := fun k ↦
    (mul_pos (add_pos (hp.hδ_pos k) (hp.hμ₂_pos k))
      (add_pos (hp.hμ₁_pos k) (hp.hr_pos k))).ne'
  have hV21_10 : ngmV21 p * ngmV10 p =
      Matrix.diagonal fun k ↦ (p.δ k + p.μ₂ k) * (p.μ₁ k + p.r k) := by
    rw [ngmV21_def, ngmV10_def, Matrix.diagonal_mul_diagonal]
  have hdiff : ngmV21 p - ngmV20 p = Matrix.diagonal fun k ↦ p.δ k + p.μ₂ k + p.r k := by
    rw [ngmV21_def, ngmV20_def]
    ext k j
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  rw [hV21_10, inv_diagonal_of_ne_zero hdiag, hdiff, Matrix.mul_assoc]
  have hprod :
      Matrix.diagonal (fun k ↦ p.δ k + p.μ₂ k + p.r k) *
          Matrix.diagonal (fun k ↦ ((p.δ k + p.μ₂ k) * (p.μ₁ k + p.r k))⁻¹) =
        Matrix.diagonal fun k ↦
          (p.δ k + p.μ₂ k + p.r k) / ((p.δ k + p.μ₂ k) * (p.μ₁ k + p.r k)) := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [div_eq_mul_inv]
  rw [hprod]
  ext k j
  simp [ngmMatrix_apply, dfeInfectionMatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  ring

/-- Basic reproduction number $R_0 = \rho(K)$ of the networked SEIHDR system. -/
def basicReproductionNumber (p : SEIHDRParams n) (S₀ : Fin n → ℝ) : ℝ :=
  (ngmMatrix p S₀).realSpectralRadius

lemma basicReproductionNumber_def (p : SEIHDRParams n) (S₀ : Fin n → ℝ) :
    basicReproductionNumber p S₀ = (ngmMatrix p S₀).realSpectralRadius := by rfl

theorem basicReproductionNumber_nonneg (p : SEIHDRParams n) (S₀ : Fin n → ℝ) :
    0 ≤ basicReproductionNumber p S₀ := by
  rw [basicReproductionNumber_def]
  exact Matrix.realSpectralRadius_nonneg _

/-- $2n \times 2n$ new-infection matrix $F_{(2)}$ on the $(E, I)$ compartments. -/
def ngmF2 (p : SEIHDRParams n) (S₀ : Fin n → ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (dfeInfectionMatrix p S₀) (dfeInfectionMatrix p S₀) 0 0

lemma ngmF2_def (p : SEIHDRParams n) (S₀ : Fin n → ℝ) :
    ngmF2 p S₀ = Matrix.fromBlocks (dfeInfectionMatrix p S₀) (dfeInfectionMatrix p S₀) 0 0 := by
  rfl

@[simp]
lemma ngmF2_apply (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (i j : Fin n ⊕ Fin n) :
    ngmF2 p S₀ i j = match i, j with
      | Sum.inl k, Sum.inl m => dfeInfectionMatrix p S₀ k m
      | Sum.inl k, Sum.inr m => dfeInfectionMatrix p S₀ k m
      | Sum.inr _, _ => 0 := by
  cases i <;> cases j <;> rfl

/-- $2n \times 2n$ transition matrix $V_{(2)}$ on the $(E, I)$ compartments. -/
def ngmV2 (p : SEIHDRParams n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (ngmV10 p) 0 (ngmV20 p) (ngmV21 p)

lemma ngmV2_def (p : SEIHDRParams n) :
    ngmV2 p = Matrix.fromBlocks (ngmV10 p) 0 (ngmV20 p) (ngmV21 p) := by rfl

@[simp]
lemma ngmV2_apply (p : SEIHDRParams n) (i j : Fin n ⊕ Fin n) :
    ngmV2 p i j = match i, j with
      | Sum.inl k, Sum.inl m => ngmV10 p k m
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr k, Sum.inl m => ngmV20 p k m
      | Sum.inr k, Sum.inr m => ngmV21 p k m := by
  cases i <;> cases j <;> rfl

/-- $3n \times 3n$ new-infection matrix $F$ on the $(E, I, H)$ compartments. -/
def ngmF3 (p : SEIHDRParams n) (S₀ : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n ⊕ Fin n) (Fin n ⊕ Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (dfeInfectionMatrix p S₀)
    (Matrix.fromCols (dfeInfectionMatrix p S₀) 0) 0 0

lemma ngmF3_def (p : SEIHDRParams n) (S₀ : Fin n → ℝ) :
    ngmF3 p S₀ = Matrix.fromBlocks (dfeInfectionMatrix p S₀)
      (Matrix.fromCols (dfeInfectionMatrix p S₀) 0) 0 0 := by rfl

@[simp]
lemma ngmF3_apply (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (i j : Fin n ⊕ Fin n ⊕ Fin n) :
    ngmF3 p S₀ i j = match i, j with
      | Sum.inl k, Sum.inl m => dfeInfectionMatrix p S₀ k m
      | Sum.inl k, Sum.inr (Sum.inl m) => dfeInfectionMatrix p S₀ k m
      | _, _ => 0 := by
  rcases i with k | (k | k) <;> rcases j with m | (m | m) <;> rfl

/-- $3n \times 3n$ transition matrix $V$ on the $(E, I, H)$ compartments
(block lower triangular). -/
def ngmV3 (p : SEIHDRParams n) (t : ℝ) :
    Matrix (Fin n ⊕ Fin n ⊕ Fin n) (Fin n ⊕ Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (ngmV10 p) 0 (Matrix.fromRows (ngmV20 p) 0)
    (Matrix.fromBlocks (ngmV21 p) 0 (ngmV30 p) (ngmV31 p t))

lemma ngmV3_def (p : SEIHDRParams n) (t : ℝ) :
    ngmV3 p t = Matrix.fromBlocks (ngmV10 p) 0 (Matrix.fromRows (ngmV20 p) 0)
      (Matrix.fromBlocks (ngmV21 p) 0 (ngmV30 p) (ngmV31 p t)) := by rfl

@[simp]
lemma ngmV3_apply (p : SEIHDRParams n) (t : ℝ) (i j : Fin n ⊕ Fin n ⊕ Fin n) :
    ngmV3 p t i j = match i, j with
      | Sum.inl k, Sum.inl m => ngmV10 p k m
      | Sum.inr (Sum.inl k), Sum.inl m => ngmV20 p k m
      | Sum.inr (Sum.inl k), Sum.inr (Sum.inl m) => ngmV21 p k m
      | Sum.inr (Sum.inr k), Sum.inr (Sum.inl m) => ngmV30 p k m
      | Sum.inr (Sum.inr k), Sum.inr (Sum.inr m) => ngmV31 p t k m
      | _, _ => 0 := by
  rcases i with k | (k | k) <;> rcases j with m | (m | m) <;> rfl

private lemma realSpectralRadius_fromBlocks_zero_bottom
    {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) :
    (Matrix.fromBlocks A B (0 : Matrix β α ℝ) (0 : Matrix β β ℝ)).realSpectralRadius =
      A.realSpectralRadius := by
  classical
  let M : Matrix (α ⊕ β) (α ⊕ β) ℝ := Matrix.fromBlocks A B 0 0
  let Mc : Matrix (α ⊕ β) (α ⊕ β) ℂ := M.map Complex.ofRealHom
  let Ac : Matrix α α ℂ := A.map Complex.ofRealHom
  let Bc : Matrix α β ℂ := B.map Complex.ofRealHom
  have hMc_eq : Mc = Matrix.fromBlocks Ac Bc 0 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Mc, M, Ac, Bc]
  have hleft : spectralRadius ℂ Mc ≤ spectralRadius ℂ Ac := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz ↦ ?_
    by_cases hz0 : z = 0
    · simp [hz0]
    · obtain ⟨v, hv_ne, hv_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
      rw [hMc_eq] at hv_eig
      let v₁ : α → ℂ := fun i ↦ v (Sum.inl i)
      let v₂ : β → ℂ := fun i ↦ v (Sum.inr i)
      have hv_split : v = Sum.elim v₁ v₂ := by
        ext x; cases x <;> rfl
      rw [hv_split, Matrix.fromBlocks_mulVec] at hv_eig
      have hv₂_zero : v₂ = 0 := by
        ext j
        have h := congrFun hv_eig (Sum.inr j)
        simp only [Matrix.zero_mulVec, add_zero, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hz0
      have hv₁_ne : v₁ ≠ 0 := by
        intro h0
        apply hv_ne
        rw [hv_split, h0, hv₂_zero]
        ext x; cases x <;> rfl
      have hv₁_eig : Ac *ᵥ v₁ = z • v₁ := by
        ext i
        have h := congrFun hv_eig (Sum.inl i)
        simpa [v₁, hv₂_zero] using h
      have hz_mem : z ∈ spectrum ℂ Ac :=
        Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v₁, hv₁_ne, hv₁_eig⟩
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂_of_le z hz_mem le_rfl
  have hright : spectralRadius ℂ Ac ≤ spectralRadius ℂ Mc := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz ↦ ?_
    obtain ⟨v₁, hv₁_ne, hv₁_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
    let v : α ⊕ β → ℂ := Sum.elim v₁ 0
    have hv_ne : v ≠ 0 := by
      intro h0
      apply hv₁_ne
      ext i
      exact congrFun h0 (Sum.inl i)
    have hv_eig : Mc *ᵥ v = z • v := by
      rw [hMc_eq]
      change Matrix.fromBlocks Ac Bc 0 0 *ᵥ Sum.elim v₁ 0 = z • Sum.elim v₁ 0
      rw [Matrix.fromBlocks_mulVec]
      ext x
      rcases x with i | j
      · simpa using congrFun hv₁_eig i
      · simp
    have hz_mem : z ∈ spectrum ℂ Mc :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hv_eig⟩
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le z hz_mem le_rfl
  rw [Matrix.realSpectralRadius_def, Matrix.realSpectralRadius_def]
  exact congrArg ENNReal.toReal (le_antisymm hleft hright)

private lemma ngmV2_isUnit {p : SEIHDRParams n} (hp : IsValidSEIHDRParams p) :
    IsUnit (ngmV10 p) ∧ IsUnit (ngmV21 p) :=
  ⟨isUnit_diagonal_of_ne_zero fun k ↦ (add_pos (hp.hμ₁_pos k) (hp.hr_pos k)).ne',
    isUnit_diagonal_of_ne_zero fun k ↦ (add_pos (hp.hδ_pos k) (hp.hμ₂_pos k)).ne'⟩

private lemma ngm_inv_comb {p : SEIHDRParams n} (hp : IsValidSEIHDRParams p) :
    (ngmV10 p)⁻¹ + (-(ngmV21 p)⁻¹ * ngmV20 p * (ngmV10 p)⁻¹) =
      (ngmV21 p - ngmV20 p) * (ngmV21 p * ngmV10 p)⁻¹ := by
  have hV10_ne : ∀ k, p.μ₁ k + p.r k ≠ 0 := fun k ↦ (add_pos (hp.hμ₁_pos k) (hp.hr_pos k)).ne'
  have hV21_ne : ∀ k, p.δ k + p.μ₂ k ≠ 0 := fun k ↦ (add_pos (hp.hδ_pos k) (hp.hμ₂_pos k)).ne'
  have hV21_10_ne : ∀ k, (p.δ k + p.μ₂ k) * (p.μ₁ k + p.r k) ≠ 0 := fun k ↦
    mul_ne_zero (hV21_ne k) (hV10_ne k)
  rw [ngmV10_def, ngmV20_def, ngmV21_def, Matrix.diagonal_mul_diagonal,
    inv_diagonal_of_ne_zero hV10_ne, inv_diagonal_of_ne_zero hV21_ne,
    inv_diagonal_of_ne_zero hV21_10_ne]
  ext k j
  by_cases hkj : k = j
  · subst hkj
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, ↓reduceIte, mul_ite, mul_zero, Finset.mem_univ, Finset.sum_ite_eq']
    field_simp [hV10_ne k, hV21_ne k]
    ring
  · simp [hkj]

theorem ngm2_inv_eq {p : SEIHDRParams n} (hp : IsValidSEIHDRParams p) :
    (ngmV2 p)⁻¹ = Matrix.fromBlocks (ngmV10 p)⁻¹ 0
      (-(ngmV21 p)⁻¹ * ngmV20 p * (ngmV10 p)⁻¹) (ngmV21 p)⁻¹ := by
  have ⟨h1, h2⟩ := ngmV2_isUnit hp
  rw [ngmV2_def, Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff _ _ _ ⟨fun _ ↦ h2, fun _ ↦ h1⟩]
  simp

theorem ngm2_realSpectralRadius_eq {p : SEIHDRParams n} (hp : IsValidSEIHDRParams p)
    (S₀ : Fin n → ℝ) :
    (ngmF2 p S₀ * (ngmV2 p)⁻¹).realSpectralRadius = basicReproductionNumber p S₀ := by
  rw [ngm2_inv_eq hp, ngmF2_def, Matrix.fromBlocks_multiply]
  have h11 :
      dfeInfectionMatrix p S₀ * (ngmV10 p)⁻¹ +
          dfeInfectionMatrix p S₀ * (-(ngmV21 p)⁻¹ * ngmV20 p * (ngmV10 p)⁻¹) =
        ngmMatrix p S₀ := by
    rw [ngmMatrix_eq_dfe_mul hp S₀, ← Matrix.mul_add, ngm_inv_comb hp, Matrix.mul_assoc]
  simp only [Matrix.zero_mul, add_zero, h11]
  rw [realSpectralRadius_fromBlocks_zero_bottom, basicReproductionNumber_def]

theorem ngm3_isUnit {p : SEIHDRParams n} (hp : IsValidSEIHDRParams p) {t : ℝ}
    (hH : ∀ k, 0 < p.lam k t + p.κ k t) :
    IsUnit (ngmV3 p t) := by
  have ⟨h1, h2⟩ := ngmV2_isUnit hp
  have h3 : IsUnit (ngmV31 p t) := isUnit_diagonal_of_ne_zero fun k ↦ (hH k).ne'
  have hIH : IsUnit (Matrix.fromBlocks (ngmV21 p) 0 (ngmV30 p) (ngmV31 p t)) := by
    refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
    rw [Matrix.det_fromBlocks_zero₁₂, IsUnit.mul_iff]
    exact ⟨(Matrix.isUnit_iff_isUnit_det _).mp h2, (Matrix.isUnit_iff_isUnit_det _).mp h3⟩
  rw [ngmV3_def]
  refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
  rw [Matrix.det_fromBlocks_zero₁₂, IsUnit.mul_iff]
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mp h1, (Matrix.isUnit_iff_isUnit_det _).mp hIH⟩

theorem ngm3_inv_eq {p : SEIHDRParams n} (hp : IsValidSEIHDRParams p) {t : ℝ}
    (hH : ∀ k, 0 < p.lam k t + p.κ k t) :
    let V_IH_inv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      Matrix.fromBlocks (ngmV21 p)⁻¹ 0
        (-(ngmV31 p t)⁻¹ * ngmV30 p * (ngmV21 p)⁻¹) (ngmV31 p t)⁻¹
    (ngmV3 p t)⁻¹ =
      Matrix.fromBlocks (ngmV10 p)⁻¹ 0
        (-(V_IH_inv * Matrix.fromRows (ngmV20 p) 0 * (ngmV10 p)⁻¹)) V_IH_inv := by
  intro V_IH_inv
  have ⟨h1, h2⟩ := ngmV2_isUnit hp
  have h3 : IsUnit (ngmV31 p t) := isUnit_diagonal_of_ne_zero fun k ↦ (hH k).ne'
  have hIH_inv : (Matrix.fromBlocks (ngmV21 p) 0 (ngmV30 p) (ngmV31 p t))⁻¹ = V_IH_inv := by
    rw [Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff _ _ _ ⟨fun _ ↦ h3, fun _ ↦ h2⟩]
    simp [V_IH_inv]
  have hIH : IsUnit (Matrix.fromBlocks (ngmV21 p) 0 (ngmV30 p) (ngmV31 p t)) := by
    refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
    rw [Matrix.det_fromBlocks_zero₁₂, IsUnit.mul_iff]
    exact ⟨(Matrix.isUnit_iff_isUnit_det _).mp h2, (Matrix.isUnit_iff_isUnit_det _).mp h3⟩
  rw [ngmV3_def, Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff _ _ _ ⟨fun _ ↦ hIH, fun _ ↦ h1⟩,
    hIH_inv]

theorem ngm3_realSpectralRadius_eq {p : SEIHDRParams n} (hp : IsValidSEIHDRParams p)
    (S₀ : Fin n → ℝ) {t : ℝ} (hH : ∀ k, 0 < p.lam k t + p.κ k t) :
    (ngmF3 p S₀ * (ngmV3 p t)⁻¹).realSpectralRadius = basicReproductionNumber p S₀ := by
  rw [ngm3_inv_eq hp hH, ngmF3_def, Matrix.fromBlocks_multiply]
  let V_IH_inv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (ngmV21 p)⁻¹ 0
      (-(ngmV31 p t)⁻¹ * ngmV30 p * (ngmV21 p)⁻¹) (ngmV31 p t)⁻¹
  have hcols_rows :
      Matrix.fromCols (dfeInfectionMatrix p S₀) (0 : Matrix (Fin n) (Fin n) ℝ) *
          -(V_IH_inv * Matrix.fromRows (ngmV20 p) (0 : Matrix (Fin n) (Fin n) ℝ) *
            (ngmV10 p)⁻¹) =
        dfeInfectionMatrix p S₀ * (-(ngmV21 p)⁻¹ * ngmV20 p * (ngmV10 p)⁻¹) := by
    ext k j
    simp only [V_IH_inv, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.fromBlocks_apply₁₁,
      Fintype.sum_sum_type, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, mul_zero]
  have htop_left :
      dfeInfectionMatrix p S₀ * (ngmV10 p)⁻¹ +
          Matrix.fromCols (dfeInfectionMatrix p S₀) (0 : Matrix (Fin n) (Fin n) ℝ) *
            -(V_IH_inv * Matrix.fromRows (ngmV20 p) (0 : Matrix (Fin n) (Fin n) ℝ) *
              (ngmV10 p)⁻¹) =
        ngmMatrix p S₀ := by
    rw [hcols_rows, ngmMatrix_eq_dfe_mul hp S₀, ← Matrix.mul_add, ngm_inv_comb hp, Matrix.mul_assoc]
  simp only [Matrix.zero_mul, add_zero]
  change (Matrix.fromBlocks (dfeInfectionMatrix p S₀ * (ngmV10 p)⁻¹ +
      Matrix.fromCols (dfeInfectionMatrix p S₀) (0 : Matrix (Fin n) (Fin n) ℝ) *
        -(V_IH_inv * Matrix.fromRows (ngmV20 p) (0 : Matrix (Fin n) (Fin n) ℝ) * (ngmV10 p)⁻¹))
      _ 0 0).realSpectralRadius = _
  rw [htop_left, realSpectralRadius_fromBlocks_zero_bottom, basicReproductionNumber_def]

/-- Whenever $\lambda_k(t) + \kappa_k(t) = 0$ for some city $k$, the $3n \times 3n$ next-generation
transition matrix `ngmV3 p t` is singular ($\det V = 0$ and `¬ IsUnit V`). -/
theorem ngm3_singular_at_zero_hosp_rate (p : SEIHDRParams n) {t : ℝ} {k : Fin n}
    (hk : p.lam k t + p.κ k t = 0) :
    (ngmV3 p t).det = 0 ∧ ¬ IsUnit (ngmV3 p t) := by
  have hV31_det : (ngmV31 p t).det = 0 := by
    rw [ngmV31_def, Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ k) hk
  have hdet : (ngmV3 p t).det = 0 := by
    rw [ngmV3_def, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂, hV31_det,
      mul_zero, mul_zero]
  have hnu : ¬ IsUnit (ngmV3 p t) := by
    intro hu
    have hdu := (Matrix.isUnit_iff_isUnit_det (ngmV3 p t)).mp hu
    rw [hdet] at hdu
    exact not_isUnit_zero hdu
  exact ⟨hdet, hnu⟩

private lemma isValid_oneCity_const (β₀ μ₁₀ μ₂₀ r₀ δ₀ l₀ k₀ M₁₀ M₂₀ : ℝ)
    (hβ : 0 ≤ β₀) (hμ₁ : 0 < μ₁₀) (hμ₂ : 0 < μ₂₀) (hr : 0 < r₀) (hδ : 0 < δ₀)
    (hl : 0 ≤ l₀) (hk : 0 ≤ k₀) (hM₁ : 0 < M₁₀) (hM₂ : 0 < M₂₀)
    (hlM : l₀ ≤ M₁₀) (hkM : k₀ ≤ M₂₀) :
    IsValidSEIHDRParams (n := 1)
      { α := 1 / 2, β := Matrix.of fun _ _ ↦ β₀, N := fun _ ↦ 1,
        μ₁ := fun _ ↦ μ₁₀, μ₂ := fun _ ↦ μ₂₀, r := fun _ ↦ r₀, δ := fun _ ↦ δ₀,
        lam := fun _ _ ↦ l₀, κ := fun _ _ ↦ k₀, M₁ := fun _ ↦ M₁₀, M₂ := fun _ ↦ M₂₀ } :=
  { hα_pos := by norm_num
    hα_le := by norm_num
    hβ_nonneg := fun _ _ ↦ hβ
    hN_pos := fun _ ↦ zero_lt_one
    hμ₁_pos := fun _ ↦ hμ₁
    hμ₂_pos := fun _ ↦ hμ₂
    hr_pos := fun _ ↦ hr
    hδ_pos := fun _ ↦ hδ
    hM₁_pos := fun _ ↦ hM₁
    hM₂_pos := fun _ ↦ hM₂
    hlam_cont := fun _ ↦ continuous_const
    hκ_cont := fun _ ↦ continuous_const
    hlam_nonneg := fun _ _ _ ↦ hl
    hκ_nonneg := fun _ _ _ ↦ hk
    hlam_bound := fun _ _ _ ↦ by rw [abs_of_nonneg hl]; exact hlM
    hκ_bound := fun _ _ _ ↦ by rw [abs_of_nonneg hk]; exact hkM }

/-- Explicit $1$-city parameter witness where $\lambda_0(0) + \kappa_0(0) = 0$ makes `ngmV3`
singular (`det = 0` and non-invertible), while `ngmMatrix` and `ngmV2` remain nonsingular with
$R_0 > 0$. -/
theorem exists_valid_ngm3_singular_at_zero_hosp_rate :
    ∃ (p : SEIHDRParams 1) (S₀ : Fin 1 → ℝ),
      IsValidSEIHDRParams p ∧
        (ngmV3 p 0).det = 0 ∧ ¬ IsUnit (ngmV3 p 0) ∧
        0 < basicReproductionNumber p S₀ ∧
        (ngmF2 p S₀ * (ngmV2 p)⁻¹).realSpectralRadius = basicReproductionNumber p S₀ := by
  let p : SEIHDRParams 1 :=
    { α := 1 / 2, β := Matrix.of fun _ _ ↦ 1, N := fun _ ↦ 1,
      μ₁ := fun _ ↦ 1, μ₂ := fun _ ↦ 1, r := fun _ ↦ 1, δ := fun _ ↦ 1,
      lam := fun _ _ ↦ 0, κ := fun _ _ ↦ 0, M₁ := fun _ ↦ 1, M₂ := fun _ ↦ 1 }
  have hp : IsValidSEIHDRParams p :=
    isValid_oneCity_const 1 1 1 1 1 0 0 1 1 zero_le_one zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one le_rfl le_rfl zero_lt_one zero_lt_one zero_le_one zero_le_one
  let S₀ : Fin 1 → ℝ := fun _ ↦ 1
  obtain ⟨hdet, hnu⟩ := ngm3_singular_at_zero_hosp_rate p (t := 0) (k := 0) (by simp [p])
  have hR0 : basicReproductionNumber p S₀ = 3 / 4 := by
    rw [basicReproductionNumber_def]
    refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
      (ngmMatrix_nonneg hp (fun _ ↦ zero_le_one)) (v := fun _ ↦ 1) (fun _ ↦ zero_lt_one) ?_
    ext k
    simp [ngmMatrix_apply, p, Matrix.mulVec, dotProduct]
    norm_num
  exact ⟨p, S₀, hp, hdet, hnu, by linarith, ngm2_realSpectralRadius_eq hp S₀⟩

/-- Interpreting line 265's $V = (V_1, V_2, V_3)$ as block columns instead of block rows
transposes `ngmV3` and fails agreement with `ngmMatrix` and `basicReproductionNumber`. -/
theorem not_paper_V_transpose_def :
    ∃ (p : SEIHDRParams 1) (S₀ : Fin 1 → ℝ),
      IsValidSEIHDRParams p ∧
        ngmF3 p S₀ * ((ngmV3 p 0)ᵀ)⁻¹ ≠ ngmF3 p S₀ * (ngmV3 p 0)⁻¹ ∧
        (ngmF3 p S₀ * ((ngmV3 p 0)ᵀ)⁻¹).realSpectralRadius ≠ basicReproductionNumber p S₀ := by
  let p : SEIHDRParams 1 :=
    { α := 1 / 2, β := Matrix.of fun _ _ ↦ 1, N := fun _ ↦ 1,
      μ₁ := fun _ ↦ 1, μ₂ := fun _ ↦ 1, r := fun _ ↦ 1, δ := fun _ ↦ 1,
      lam := fun _ _ ↦ 1, κ := fun _ _ ↦ 1, M₁ := fun _ ↦ 2, M₂ := fun _ ↦ 2 }
  have hp : IsValidSEIHDRParams p :=
    isValid_oneCity_const 1 1 1 1 1 1 1 2 2 zero_le_one zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one zero_le_one zero_le_one zero_lt_two zero_lt_two one_le_two one_le_two
  let S₀ : Fin 1 → ℝ := fun _ ↦ 1
  have hH : ∀ k : Fin 1, 0 < p.lam k 0 + p.κ k 0 := fun _ ↦ by norm_num [p]
  have hVt_inv : ((ngmV3 p 0)ᵀ)⁻¹ = ((ngmV3 p 0)⁻¹)ᵀ := by
    rw [Matrix.transpose_nonsing_inv]
  have hR0 : basicReproductionNumber p S₀ = 3 / 4 := by
    rw [basicReproductionNumber_def]
    refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
      (ngmMatrix_nonneg hp (fun _ ↦ zero_le_one)) (v := fun _ ↦ 1) (fun _ ↦ zero_lt_one) ?_
    ext k
    simp [ngmMatrix_apply, p, Matrix.mulVec, dotProduct]
    norm_num
  have hprod_t :
      (ngmF3 p S₀ * ((ngmV3 p 0)ᵀ)⁻¹) =
        Matrix.fromBlocks
          (Matrix.of fun _ _ : Fin 1 ↦ (1 / 2 : ℝ))
          (Matrix.fromCols
            (Matrix.of fun _ _ : Fin 1 ↦ (3 / 4 : ℝ))
            (Matrix.of fun _ _ : Fin 1 ↦ (3 / 8 : ℝ)))
          0 0 := by
    rw [hVt_inv, ngm3_inv_eq hp hH]
    have hV10_inv : (ngmV10 p)⁻¹ = Matrix.diagonal (fun _ ↦ (1 / 2 : ℝ)) := by
      rw [ngmV10_def, inv_diagonal_of_ne_zero (fun _ ↦ by norm_num [p])]
      ext k j; simp [p]; norm_num
    have hV21_inv : (ngmV21 p)⁻¹ = Matrix.diagonal (fun _ ↦ (1 / 2 : ℝ)) := by
      rw [ngmV21_def, inv_diagonal_of_ne_zero (fun _ ↦ by norm_num [p])]
      ext k j; simp [p]; norm_num
    have hV31_inv : (ngmV31 p 0)⁻¹ = Matrix.diagonal (fun _ ↦ (1 / 2 : ℝ)) := by
      rw [ngmV31_def, inv_diagonal_of_ne_zero (fun _ ↦ by norm_num [p])]
      ext k j; simp [p]; norm_num
    rw [hV10_inv, hV21_inv, hV31_inv]
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.eq_zero i, Fin.eq_zero j, p, S₀] <;>
      norm_num
  have hρ_t : (ngmF3 p S₀ * ((ngmV3 p 0)ᵀ)⁻¹).realSpectralRadius = 1 / 2 := by
    rw [hprod_t, realSpectralRadius_fromBlocks_zero_bottom]
    refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
      (fun _ _ ↦ by norm_num) (v := fun _ ↦ 1) (fun _ ↦ zero_lt_one) ?_
    ext k
    simp [Matrix.mulVec, dotProduct]
  have hne_ρ :
      (ngmF3 p S₀ * ((ngmV3 p 0)ᵀ)⁻¹).realSpectralRadius ≠ basicReproductionNumber p S₀ := by
    rw [hρ_t, hR0]
    norm_num
  have hne_mat : ngmF3 p S₀ * ((ngmV3 p 0)ᵀ)⁻¹ ≠ ngmF3 p S₀ * (ngmV3 p 0)⁻¹ := by
    intro h
    apply hne_ρ
    rw [h, ngm3_realSpectralRadius_eq hp S₀ hH]
  exact ⟨p, S₀, hp, hne_mat, hne_ρ⟩

end BlockMatricesAndNGM

end

end Papers.arxiv_2004_12308

end
