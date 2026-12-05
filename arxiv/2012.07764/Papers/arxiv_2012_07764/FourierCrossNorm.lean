module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Guigues, "Concerning Iterative
   Graph Normalization and Maximum Weight Independent Sets", arXiv:2012.07764 (v1),
   https://arxiv.org/abs/2012.07764. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.Fourier.ZMod
public import Papers.arxiv_2012_07764.CrossNorm

/-!
# Matrix Cross Normalization in the Fourier Domain

Formalization of the Fourier-domain reformulation of matrix cross normalization for
`arXiv:2012.07764v1`, proved under standard Lean axioms.

## Main declarations
* `gammaKernel`, `hadamardMulMat`, `conv2D`, `realConv2D`, `crossSum_eq_realConv2D`:
  the cross-neighborhood kernel `Γ`, entrywise Hadamard matrix product, 2D circular convolution
  on `ZMod n × ZMod n`, and `crossSum A = realConv2D (gammaKernel n) A`.
* `dft2`, `dft2_conv2D`, `dft2_hadamardMulMat`, `dft2_gammaKernel`,
  `no_dft2_scaling_both_unit_factors`: 2D DFT via `ZMod.dft`, convolution and Hadamard-product
  identities, explicit spectrum of `Γ`, and impossibility of a nonzero scalar DFT scaling
  eliminating both prefactors simultaneously for `2 ≤ n`.
* `normDft2`, `normDft2_hadamardMulMat`, `normDft2_conv2D`, `unitaryDft2`,
  `unitaryDft2_hadamardMulMat_conv2D`: normalized and unitary 2D DFTs and unitary cancellation
  across convolution-Hadamard composition.
* `crossMul_eq_self_iff_dft2`, `crossMul_eq_self_iff_normDft2`,
  `crossMul_eq_self_iff_unitaryDft2`, `crossNorm_eq_self_iff_crossMul_eq_self`,
  `crossNorm_eq_self_iff_dft2`, `crossNorm_eq_self_iff_normDft2`,
  `crossNorm_eq_self_iff_unitaryDft2`: spectral fixed-point
  equivalences for cross normalization.

## Source correspondence
* `IterativeGraphNormalization.tex` §8.3 (L1712--1745): 2D circular convolution form of the
  cross-neighborhood sum `A 1 1^t + 1 1^t A - A = Γ * A` (`L1715--1730`) and spectral
  fixed-point equivalences via the 2D discrete Fourier transform (`L1731--1744`).

## Formalization Notes
* §8.3 (`L1733--1738`): writing `F` for a uniform scalar scaling `c • dft2` (`c ≠ 0`), the two
  single-step laws `F(K * X) = F(K) ⊙ F(X)` and `F(X ⊙ Y) = F(X) * F(Y)` cannot both hold with
  unit prefactors when `2 ≤ n` (`no_dft2_scaling_both_unit_factors`). Explicitly, `dft2` carries
  `((n : ℂ) ^ 2)⁻¹` on Hadamard products (`dft2_hadamardMulMat`), `normDft2` has unit prefactor
  on Hadamard products while retaining `dft2 Γ` in `normDft2_conv2D`, and `unitaryDft2` cancels
  the reciprocal `n` and `n⁻¹` factors across `unitaryDft2_hadamardMulMat_conv2D`.
-/

namespace Papers.arxiv_2012_07764

public section

open SimpleGraph Matrix

section GammaKernelAndConv2D

/-- Cross-neighborhood kernel `Γ` on `ZMod n × ZMod n`, equal to `1` on row or column `0`. -/
def gammaKernel (n : ℕ) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∨ j = 0 then 1 else 0

theorem gammaKernel_def (n : ℕ) :
    gammaKernel n = Matrix.of fun i j ↦ if i = 0 ∨ j = 0 then 1 else 0 := by rfl

@[simp]
theorem gammaKernel_apply (n : ℕ) (i j : ZMod n) :
    gammaKernel n i j = if i = 0 ∨ j = 0 then 1 else 0 := by rfl

/-- Entrywise (Hadamard) product of two matrices with matching index types. -/
def hadamardMulMat {ι₁ ι₂ R : Type*} [Mul R] (A B : Matrix ι₁ ι₂ R) : Matrix ι₁ ι₂ R :=
  Matrix.of fun i j ↦ A i j * B i j

theorem hadamardMulMat_def {ι₁ ι₂ R : Type*} [Mul R] (A B : Matrix ι₁ ι₂ R) :
    hadamardMulMat A B = Matrix.of fun i j ↦ A i j * B i j := by rfl

@[simp]
theorem hadamardMulMat_apply {ι₁ ι₂ R : Type*} [Mul R] (A B : Matrix ι₁ ι₂ R) (i : ι₁)
    (j : ι₂) :
    hadamardMulMat A B i j = A i j * B i j := by rfl

private lemma hadamardMulMat_smul_right {α ι₁ ι₂ R : Type*} [Mul R] [SMul α R]
    [SMulCommClass α R R] (c : α) (A B : Matrix ι₁ ι₂ R) :
    hadamardMulMat A (c • B) = c • hadamardMulMat A B := by ext i j; simp [mul_smul_comm]

private lemma map_ofReal_hadamardMulMat {ι₁ ι₂ : Type*} (A B : Matrix ι₁ ι₂ ℝ) :
    (hadamardMulMat A B).map Complex.ofReal =
      hadamardMulMat (A.map Complex.ofReal) (B.map Complex.ofReal) := by ext i j; simp

/-- Two-dimensional circular convolution on `ZMod n × ZMod n` with complex entries. -/
def conv2D {n : ℕ} [NeZero n] (K A : Matrix (ZMod n) (ZMod n) ℂ) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun i j ↦ ∑ u : ZMod n, ∑ v : ZMod n, K u v * A (i - u) (j - v)

theorem conv2D_def {n : ℕ} [NeZero n] (K A : Matrix (ZMod n) (ZMod n) ℂ) :
    conv2D K A =
      Matrix.of fun i j ↦ ∑ u : ZMod n, ∑ v : ZMod n, K u v * A (i - u) (j - v) := by rfl

@[simp]
theorem conv2D_apply {n : ℕ} [NeZero n] (K A : Matrix (ZMod n) (ZMod n) ℂ) (i j : ZMod n) :
    conv2D K A i j = ∑ u : ZMod n, ∑ v : ZMod n, K u v * A (i - u) (j - v) := by rfl

private lemma conv2D_smul_left {n : ℕ} [NeZero n] (c : ℂ) (K A : Matrix (ZMod n) (ZMod n) ℂ) :
    conv2D (c • K) A = c • conv2D K A := by ext i j; simp [Finset.mul_sum, mul_assoc]

private lemma conv2D_smul_right {n : ℕ} [NeZero n] (c : ℂ) (K A : Matrix (ZMod n) (ZMod n) ℂ) :
    conv2D K (c • A) = c • conv2D K A := by ext i j; simp [Finset.mul_sum, mul_left_comm]

/-- Two-dimensional circular convolution on `ZMod n × ZMod n` with real entries. -/
def realConv2D {n : ℕ} [NeZero n] (K A : Matrix (ZMod n) (ZMod n) ℝ) :
    Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.of fun i j ↦ ∑ u : ZMod n, ∑ v : ZMod n, K u v * A (i - u) (j - v)

theorem realConv2D_def {n : ℕ} [NeZero n] (K A : Matrix (ZMod n) (ZMod n) ℝ) :
    realConv2D K A =
      Matrix.of fun i j ↦ ∑ u : ZMod n, ∑ v : ZMod n, K u v * A (i - u) (j - v) := by rfl

@[simp]
theorem realConv2D_apply {n : ℕ} [NeZero n] (K A : Matrix (ZMod n) (ZMod n) ℝ) (i j : ZMod n) :
    realConv2D K A i j = ∑ u : ZMod n, ∑ v : ZMod n, K u v * A (i - u) (j - v) := by rfl

private lemma map_ofReal_realConv2D {n : ℕ} [NeZero n] (K A : Matrix (ZMod n) (ZMod n) ℝ) :
    (realConv2D K A).map Complex.ofReal =
      conv2D (K.map Complex.ofReal) (A.map Complex.ofReal) := by
  ext i j; simp [Complex.ofReal_sum]

/-- The cross-neighborhood sum equals the 2D circular convolution of `gammaKernel n` with `A`. -/
theorem crossSum_eq_realConv2D {n : ℕ} [NeZero n] (A : Matrix (ZMod n) (ZMod n) ℝ) :
    crossSum A = realConv2D (gammaKernel n) A := by
  ext i j; rw [crossSum_apply, realConv2D_apply]
  have hrow (u : ZMod n) :
      (∑ v : ZMod n, gammaKernel n u v * A (i - u) (j - v)) =
        if u = 0 then ∑ k : ZMod n, A i k else A (i - u) j := by
    by_cases hu : u = 0
    · subst hu; simpa [gammaKernel_apply] using Fintype.sum_equiv (Equiv.subLeft j) _ _
        fun _ ↦ rfl
    · rw [Finset.sum_eq_single 0] <;> simp +contextual [gammaKernel_apply, hu]
  simp_rw [hrow]
  conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod n))]
  have hcol :
      ∑ u ∈ Finset.univ.erase (0 : ZMod n), A (i - u) j = (∑ k : ZMod n, A k j) - A i j := by
    have hsum : ∑ u : ZMod n, A (i - u) j = ∑ k : ZMod n, A k j :=
      Fintype.sum_equiv (Equiv.subLeft i) _ _ fun _ ↦ rfl
    rw [← hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod n)), sub_zero]
    ring
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    Finset.sum_congr rfl fun u hu ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h (Finset.ne_of_mem_erase hu),
    hcol, add_sub_assoc]

end GammaKernelAndConv2D

section TwoDimDFT

/-- Two-dimensional discrete Fourier transform on `ZMod n × ZMod n`. -/
noncomputable def dft2 {n : ℕ} [NeZero n] (X : Matrix (ZMod n) (ZMod n) ℂ) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun k₁ k₂ ↦ ZMod.dft (fun i ↦ ZMod.dft (X i) k₂) k₁

theorem dft2_def {n : ℕ} [NeZero n] (X : Matrix (ZMod n) (ZMod n) ℂ) :
    dft2 X = Matrix.of fun k₁ k₂ ↦ ZMod.dft (fun i ↦ ZMod.dft (X i) k₂) k₁ := by rfl

@[simp]
theorem dft2_apply {n : ℕ} [NeZero n] (X : Matrix (ZMod n) (ZMod n) ℂ) (k₁ k₂ : ZMod n) :
    dft2 X k₁ k₂ = ZMod.dft (fun i ↦ ZMod.dft (X i) k₂) k₁ := by rfl

private lemma dft2_eq_sum {n : ℕ} [NeZero n] (X : Matrix (ZMod n) (ZMod n) ℂ) (k₁ k₂ : ZMod n) :
    dft2 X k₁ k₂ =
      ∑ i : ZMod n, ∑ j : ZMod n, ZMod.stdAddChar (-(i * k₁ + j * k₂)) * X i j := by
  rw [dft2_apply, ZMod.dft_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, ZMod.dft_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, ← mul_assoc, neg_add, AddChar.map_add_eq_mul]

private lemma dft2_smul {n : ℕ} [NeZero n] (c : ℂ) (X : Matrix (ZMod n) (ZMod n) ℂ) :
    dft2 (c • X) = c • dft2 X := by
  ext k₁ k₂
  have hfun : (fun i ↦ ZMod.dft ((c • X) i) k₂) = c • fun i ↦ ZMod.dft (X i) k₂ := by
    ext i; change ZMod.dft (c • X i) k₂ = c * ZMod.dft (X i) k₂
    rw [ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul]
  rw [dft2_apply, hfun, ZMod.dft.map_smul, Pi.smul_apply, Matrix.smul_apply, dft2_apply]

/-- `dft2` is injective on `Matrix (ZMod n) (ZMod n) ℂ`. -/
theorem dft2_injective {n : ℕ} [NeZero n] : Function.Injective (dft2 (n := n)) := by
  intro X Y h; ext i j
  have h1 : ∀ k₂, (fun i' ↦ ZMod.dft (X i') k₂) = (fun i' ↦ ZMod.dft (Y i') k₂) := fun k₂ ↦
    ZMod.dft.injective (funext fun k₁ ↦ by
      have hk := congrFun (congrFun h k₁) k₂; simpa only [dft2_apply] using hk)
  exact congrFun (ZMod.dft.injective (funext fun k₂ ↦ congrFun (h1 k₂) i)) j

private lemma smul_dft2_injective {n : ℕ} [NeZero n] {c : ℂ} (hc : c ≠ 0) :
    Function.Injective fun X : Matrix (ZMod n) (ZMod n) ℂ ↦ c • dft2 X := by
  intro X Y h; apply dft2_injective; ext k₁ k₂
  exact mul_left_cancel₀ hc (congrFun (congrFun h k₁) k₂)

private lemma dft2_dft2 {n : ℕ} [NeZero n] (X : Matrix (ZMod n) (ZMod n) ℂ) :
    dft2 (dft2 X) = Matrix.of fun i j ↦ (n : ℂ) ^ 2 * X (-i) (-j) := by
  ext i j; rw [dft2_apply, Matrix.of_apply]
  have hrow (k₁ : ZMod n) :
      dft2 X k₁ = ZMod.dft (fun b ↦ ZMod.dft (fun a ↦ X a b) k₁) := by
    ext k₂; rw [dft2_apply, ZMod.dft_apply, ZMod.dft_apply]
    simp_rw [smul_eq_mul, ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; ring
  have hinner (k₁ : ZMod n) :
      ZMod.dft (dft2 X k₁) j = (n : ℂ) * ZMod.dft (fun a ↦ X a (-j)) k₁ := by
    rw [hrow k₁, ZMod.dft_dft]; dsimp only; rw [smul_eq_mul]
  simp_rw [hinner]; rw [ZMod.dft_const_mul, ZMod.dft_dft]; dsimp only; rw [smul_eq_mul]; ring

/-- 2D circular convolution theorem: `dft2` transforms circular convolution into entrywise
Hadamard multiplication with unit prefactor. -/
theorem dft2_conv2D {n : ℕ} [NeZero n] (K X : Matrix (ZMod n) (ZMod n) ℂ) :
    dft2 (conv2D K X) = hadamardMulMat (dft2 K) (dft2 X) := by
  ext k₁ k₂; rw [dft2_apply, hadamardMulMat_apply, dft2_apply, dft2_apply]
  have hrow (i : ZMod n) :
      ZMod.dft (conv2D K X i) k₂ =
        ZMod.cyclicConv (fun u ↦ ZMod.dft (K u) k₂) (fun a ↦ ZMod.dft (X a) k₂) i := by
    have hfun : conv2D K X i = ∑ u : ZMod n, ZMod.cyclicConv (K u) (X (i - u)) := by
      ext j; rw [conv2D_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun u _ ↦ (ZMod.cyclicConv_apply _ _ _).symm
    rw [hfun, map_sum, Finset.sum_apply, ZMod.cyclicConv_apply]
    exact Finset.sum_congr rfl fun u _ ↦ ZMod.dft_cyclicConv_apply (K u) (X (i - u)) k₂
  rw [show (fun i ↦ ZMod.dft (conv2D K X i) k₂) = _ from funext hrow, ZMod.dft_cyclicConv_apply]

/-- 2D dual convolution theorem: `dft2` transforms Hadamard multiplication into 2D circular
convolution scaled by `((n : ℂ) ^ 2)⁻¹`. -/
theorem dft2_hadamardMulMat {n : ℕ} [NeZero n] (X Y : Matrix (ZMod n) (ZMod n) ℂ) :
    dft2 (hadamardMulMat X Y) = ((n : ℂ) ^ 2)⁻¹ • conv2D (dft2 X) (dft2 Y) := by
  have hn2 : (n : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hdft :
      dft2 (conv2D (dft2 X) (dft2 Y)) = dft2 ((n : ℂ) ^ 2 • dft2 (hadamardMulMat X Y)) := by
    rw [dft2_conv2D, dft2_dft2, dft2_dft2, dft2_smul, dft2_dft2]
    ext i j
    simp only [hadamardMulMat_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [dft2_injective hdft, smul_smul, inv_mul_cancel₀ hn2, one_smul]

/-- Explicit 2D discrete Fourier transform of the cross-neighborhood kernel `Γ`. -/
theorem dft2_gammaKernel {n : ℕ} [NeZero n] (k₁ k₂ : ZMod n) :
    dft2 ((gammaKernel n).map Complex.ofReal) k₁ k₂ =
      (if k₁ = 0 then (n : ℂ) else 0) + (if k₂ = 0 then (n : ℂ) else 0) - 1 := by
  have hchar (k : ZMod n) :
      ∑ t : ZMod n, ZMod.stdAddChar (-(t * k)) = if k = 0 then (n : ℂ) else 0 := by
    by_cases hk : k = 0
    · simp [hk]
    · simpa [hk, mul_comm, neg_mul] using
        AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n (neg_ne_zero.mpr hk))
  have hrow (i : ZMod n) :
      ZMod.dft (((gammaKernel n).map Complex.ofReal) i) k₂ =
        1 + if i = 0 then (if k₂ = 0 then (n : ℂ) else 0) - 1 else 0 := by
    rw [ZMod.dft_apply]
    by_cases hi : i = 0
    · subst hi; simp [gammaKernel_apply, hchar k₂]
    · rw [Finset.sum_eq_single 0] <;> simp +contextual [gammaKernel_apply, hi]
  rw [dft2_apply]
  simp_rw [hrow, ZMod.dft_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_one]
  have h0 : ∑ i : ZMod n, ZMod.stdAddChar (-(i * k₁)) *
      (if i = 0 then (if k₂ = 0 then (n : ℂ) else 0) - 1 else 0) =
      (if k₂ = 0 then (n : ℂ) else 0) - 1 := by
    rw [Finset.sum_eq_single 0] <;> simp +contextual
  rw [hchar k₁, h0, add_sub_assoc]

private def deltaMat (n : ℕ) : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

private lemma dft2_deltaMat {n : ℕ} [NeZero n] :
    dft2 (deltaMat n) = Matrix.of fun _ _ ↦ 1 := by
  ext k₁ k₂; rw [dft2_eq_sum, Matrix.of_apply]
  have hinner (i : ZMod n) :
      (∑ j : ZMod n, ZMod.stdAddChar (-(i * k₁ + j * k₂)) * deltaMat n i j) =
        if i = 0 then 1 else 0 := by by_cases hi : i = 0 <;> simp [deltaMat, hi]
  simp_rw [hinner]; simp

private lemma conv2D_deltaMat_deltaMat {n : ℕ} [NeZero n] :
    conv2D (deltaMat n) (deltaMat n) = deltaMat n := by
  ext i j; rw [conv2D_apply]
  have hinner (u : ZMod n) :
      (∑ v : ZMod n, deltaMat n u v * deltaMat n (i - u) (j - v)) =
        if u = 0 then deltaMat n i j else 0 := by
    by_cases hu : u = 0
    · subst hu; rw [Finset.sum_eq_single 0] <;> simp +contextual [deltaMat]
    · simp [deltaMat, hu]
  simp_rw [hinner]; simp

private lemma hadamardMulMat_deltaMat_deltaMat {n : ℕ} :
    hadamardMulMat (deltaMat n) (deltaMat n) = deltaMat n := by
  ext i j; simp only [hadamardMulMat_apply, deltaMat, Matrix.of_apply]; split_ifs <;> simp

/-- For `2 ≤ n`, no nonzero scalar scaling `c • dft2` satisfies both 2D Fourier
convolution-product laws simultaneously with unit prefactors. -/
theorem no_dft2_scaling_both_unit_factors {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ¬ ∃ c : ℂ, c ≠ 0 ∧
      (∀ K X : Matrix (ZMod n) (ZMod n) ℂ,
        c • dft2 (conv2D K X) = hadamardMulMat (c • dft2 K) (c • dft2 X)) ∧
      (∀ X Y : Matrix (ZMod n) (ZMod n) ℂ,
        c • dft2 (hadamardMulMat X Y) = conv2D (c • dft2 X) (c • dft2 Y)) := by
  rintro ⟨c, hc0, hconv, hhad⟩
  have hc1 := congrFun (congrFun (hconv (deltaMat n) (deltaMat n)) 0) 0
  have hc2 := congrFun (congrFun (hhad (deltaMat n) (deltaMat n)) 0) 0
  rw [conv2D_deltaMat_deltaMat] at hc1; rw [hadamardMulMat_deltaMat_deltaMat] at hc2
  simp only [dft2_deltaMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
    hadamardMulMat_apply, conv2D_apply, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul] at hc1 hc2
  have hmul : c * (c - 1) = 0 := by linear_combination -hc1
  have hc_one : c = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc0)
  rw [hc_one] at hc2
  have hnat : (n : ℂ) ^ 2 = 1 := by linear_combination -hc2
  have hnsq : n ^ 2 = 1 := by exact_mod_cast hnat
  nlinarith

/-- Normalized 2D DFT `((n : ℂ) ^ 2)⁻¹ • dft2 X`, turning Hadamard multiplication into 2D
circular convolution with unit prefactor. -/
noncomputable def normDft2 {n : ℕ} [NeZero n] (X : Matrix (ZMod n) (ZMod n) ℂ) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  ((n : ℂ) ^ 2)⁻¹ • dft2 X

theorem normDft2_def {n : ℕ} [NeZero n] (X : Matrix (ZMod n) (ZMod n) ℂ) :
    normDft2 X = ((n : ℂ) ^ 2)⁻¹ • dft2 X := by rfl

@[simp]
theorem normDft2_apply {n : ℕ} [NeZero n] (X : Matrix (ZMod n) (ZMod n) ℂ) (k₁ k₂ : ZMod n) :
    normDft2 X k₁ k₂ = ((n : ℂ) ^ 2)⁻¹ * dft2 X k₁ k₂ := by rfl

/-- `normDft2` turns entrywise Hadamard multiplication into 2D circular convolution with unit
prefactor. -/
theorem normDft2_hadamardMulMat {n : ℕ} [NeZero n] (X Y : Matrix (ZMod n) (ZMod n) ℂ) :
    normDft2 (hadamardMulMat X Y) = conv2D (normDft2 X) (normDft2 Y) := by
  rw [normDft2_def, dft2_hadamardMulMat, normDft2_def, normDft2_def, conv2D_smul_left,
    conv2D_smul_right, smul_smul]

/-- `normDft2` turns `conv2D K X` into the Hadamard product of `dft2 K` with `normDft2 X`. -/
theorem normDft2_conv2D {n : ℕ} [NeZero n] (K X : Matrix (ZMod n) (ZMod n) ℂ) :
    normDft2 (conv2D K X) = hadamardMulMat (dft2 K) (normDft2 X) := by
  rw [normDft2_def, dft2_conv2D, normDft2_def, hadamardMulMat_smul_right]

/-- Unitary 2D DFT `(n : ℂ)⁻¹ • dft2 X`, canceling reciprocal scaling factors across
composition. -/
noncomputable def unitaryDft2 {n : ℕ} [NeZero n] (X : Matrix (ZMod n) (ZMod n) ℂ) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  (n : ℂ)⁻¹ • dft2 X

theorem unitaryDft2_def {n : ℕ} [NeZero n] (X : Matrix (ZMod n) (ZMod n) ℂ) :
    unitaryDft2 X = (n : ℂ)⁻¹ • dft2 X := by rfl

@[simp]
theorem unitaryDft2_apply {n : ℕ} [NeZero n] (X : Matrix (ZMod n) (ZMod n) ℂ) (k₁ k₂ : ZMod n) :
    unitaryDft2 X k₁ k₂ = (n : ℂ)⁻¹ * dft2 X k₁ k₂ := by rfl

theorem unitaryDft2_conv2D {n : ℕ} [NeZero n] (K X : Matrix (ZMod n) (ZMod n) ℂ) :
    unitaryDft2 (conv2D K X) = (n : ℂ) • hadamardMulMat (unitaryDft2 K) (unitaryDft2 X) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [unitaryDft2_def, dft2_conv2D, unitaryDft2_def, unitaryDft2_def]
  ext k₁ k₂; simp only [Matrix.smul_apply, hadamardMulMat_apply, smul_eq_mul]; field_simp

theorem unitaryDft2_hadamardMulMat {n : ℕ} [NeZero n] (X Y : Matrix (ZMod n) (ZMod n) ℂ) :
    unitaryDft2 (hadamardMulMat X Y) = (n : ℂ)⁻¹ • conv2D (unitaryDft2 X) (unitaryDft2 Y) := by
  rw [unitaryDft2_def, dft2_hadamardMulMat, unitaryDft2_def, unitaryDft2_def, conv2D_smul_left,
    conv2D_smul_right, smul_smul, smul_smul, smul_smul]; ring_nf

/-- Unitary cancellation across the composite operation `X ⊙ (K * Y)`. -/
theorem unitaryDft2_hadamardMulMat_conv2D {n : ℕ} [NeZero n]
    (X K Y : Matrix (ZMod n) (ZMod n) ℂ) :
    unitaryDft2 (hadamardMulMat X (conv2D K Y)) =
      conv2D (unitaryDft2 X) (hadamardMulMat (unitaryDft2 K) (unitaryDft2 Y)) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [unitaryDft2_hadamardMulMat, unitaryDft2_conv2D, conv2D_smul_right, smul_smul,
    inv_mul_cancel₀ hn, one_smul]

end TwoDimDFT

section FourierFixedPoints

private lemma crossMul_eq_self_iff_complex {n : ℕ} [NeZero n] (X : Matrix (ZMod n) (ZMod n) ℝ) :
    hadamardMulMat X (crossSum X) = X ↔
      hadamardMulMat (X.map Complex.ofReal)
        (conv2D ((gammaKernel n).map Complex.ofReal) (X.map Complex.ofReal)) =
        X.map Complex.ofReal := by
  rw [← map_ofReal_realConv2D, ← crossSum_eq_realConv2D, ← map_ofReal_hadamardMulMat]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by
    ext i j; exact Complex.ofReal_inj.mp (congrFun (congrFun h i) j)⟩

/-- Spectral characterization of `X ⊙ (crossSum X) = X` under `dft2`. -/
theorem crossMul_eq_self_iff_dft2 {n : ℕ} [NeZero n] (X : Matrix (ZMod n) (ZMod n) ℝ) :
    let Xc := X.map Complex.ofReal; let Γc := (gammaKernel n).map Complex.ofReal
    hadamardMulMat X (crossSum X) = X ↔
      conv2D (dft2 Xc) (hadamardMulMat (dft2 Γc) (dft2 Xc)) = (n : ℂ) ^ 2 • dft2 Xc := by
  intro Xc Γc
  have hn2 : (n : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n))
  rw [crossMul_eq_self_iff_complex X, ← dft2_injective.eq_iff, dft2_hadamardMulMat, dft2_conv2D]
  exact ⟨fun h ↦ by
    have hsmul := congrArg (((n : ℂ) ^ 2) • ·) h
    rwa [smul_smul, mul_inv_cancel₀ hn2, one_smul] at hsmul,
    fun h ↦ by rw [h, smul_smul, inv_mul_cancel₀ hn2, one_smul]⟩

/-- Spectral characterization of `X ⊙ (crossSum X) = X` under `normDft2`. -/
theorem crossMul_eq_self_iff_normDft2 {n : ℕ} [NeZero n] (X : Matrix (ZMod n) (ZMod n) ℝ) :
    let Xc := X.map Complex.ofReal; let Γc := (gammaKernel n).map Complex.ofReal
    hadamardMulMat X (crossSum X) = X ↔
      conv2D (normDft2 Xc) (hadamardMulMat (dft2 Γc) (normDft2 Xc)) = normDft2 Xc := by
  have hn2 : ((n : ℂ) ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n)))
  have hinj : Function.Injective (normDft2 (n := n)) := smul_dft2_injective hn2
  rw [crossMul_eq_self_iff_complex X, ← hinj.eq_iff, normDft2_hadamardMulMat, normDft2_conv2D]

/-- Symmetric spectral characterization `F(X) * (F(Γ) ⊙ F(X)) = F(X)` under `unitaryDft2`. -/
theorem crossMul_eq_self_iff_unitaryDft2 {n : ℕ} [NeZero n] (X : Matrix (ZMod n) (ZMod n) ℝ) :
    let Xc := X.map Complex.ofReal; let Γc := (gammaKernel n).map Complex.ofReal
    hadamardMulMat X (crossSum X) = X ↔
      conv2D (unitaryDft2 Xc) (hadamardMulMat (unitaryDft2 Γc) (unitaryDft2 Xc)) =
        unitaryDft2 Xc := by
  have hn : (n : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hinj : Function.Injective (unitaryDft2 (n := n)) := smul_dft2_injective hn
  rw [crossMul_eq_self_iff_complex X, ← hinj.eq_iff, unitaryDft2_hadamardMulMat_conv2D]

/-- For a cross-normalizable matrix, `crossNorm X = X` iff `hadamardMulMat X (crossSum X) = X`. -/
theorem crossNorm_eq_self_iff_crossMul_eq_self {ι : Type*} [Fintype ι] {X : Matrix ι ι ℝ}
    (hX : IsCrossNormalizable X) :
    crossNorm X = X ↔ hadamardMulMat X (crossSum X) = X := by
  have hcs : ∀ i j, 0 < crossSum X i j := ((isCrossNormalizable_iff_crossSum_pos X).mp hX).2
  have hentry (i j : ι) :
      crossNorm X i j = X i j ↔ hadamardMulMat X (crossSum X) i j = X i j := by
    rw [crossNorm_apply, hadamardMulMat_apply, div_eq_iff (hcs i j).ne', eq_comm]
  exact ⟨fun h ↦ by ext i j; exact (hentry i j).mp (congrFun (congrFun h i) j),
    fun h ↦ by ext i j; exact (hentry i j).mpr (congrFun (congrFun h i) j)⟩

/-- Spectral characterization of cross-normalization fixed points under `dft2`. -/
theorem crossNorm_eq_self_iff_dft2 {n : ℕ} [NeZero n] {X : Matrix (ZMod n) (ZMod n) ℝ}
    (hX : IsCrossNormalizable X) :
    let Xc := X.map Complex.ofReal; let Γc := (gammaKernel n).map Complex.ofReal
    crossNorm X = X ↔
      conv2D (dft2 Xc) (hadamardMulMat (dft2 Γc) (dft2 Xc)) = (n : ℂ) ^ 2 • dft2 Xc :=
  (crossNorm_eq_self_iff_crossMul_eq_self hX).trans (crossMul_eq_self_iff_dft2 X)

/-- Spectral characterization of cross-normalization fixed points under `normDft2`. -/
theorem crossNorm_eq_self_iff_normDft2 {n : ℕ} [NeZero n] {X : Matrix (ZMod n) (ZMod n) ℝ}
    (hX : IsCrossNormalizable X) :
    let Xc := X.map Complex.ofReal; let Γc := (gammaKernel n).map Complex.ofReal
    crossNorm X = X ↔
      conv2D (normDft2 Xc) (hadamardMulMat (dft2 Γc) (normDft2 Xc)) = normDft2 Xc :=
  (crossNorm_eq_self_iff_crossMul_eq_self hX).trans (crossMul_eq_self_iff_normDft2 X)

/-- Spectral characterization of cross-normalization fixed points under `unitaryDft2`. -/
theorem crossNorm_eq_self_iff_unitaryDft2 {n : ℕ} [NeZero n] {X : Matrix (ZMod n) (ZMod n) ℝ}
    (hX : IsCrossNormalizable X) :
    let Xc := X.map Complex.ofReal; let Γc := (gammaKernel n).map Complex.ofReal
    crossNorm X = X ↔
      conv2D (unitaryDft2 Xc) (hadamardMulMat (unitaryDft2 Γc) (unitaryDft2 Xc)) =
        unitaryDft2 Xc :=
  (crossNorm_eq_self_iff_crossMul_eq_self hX).trans (crossMul_eq_self_iff_unitaryDft2 X)

end FourierFixedPoints

end

end Papers.arxiv_2012_07764
