module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Moucouf, "P-canonical forms and
   Drazin inverses", arXiv:2007.10199 (v5), https://arxiv.org/abs/2007.10199. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2007_10199.RealPCanonicalForm
import Mathlib.Algebra.Polynomial.Splits

/-!
# Worked Examples and Statement Discrepancy Counterexamples

This module formalizes all four worked examples from Mohammed Mouçouf,
*$\mathcal{P}$-canonical forms and Drazin inverses* (`arXiv:2007.10199v5`):

* **Examples 3.9 and 4.11** (`exampleA`, `exampleASeq`, `exampleAPi2`, `exampleAPiNeg2`,
  `exampleAPi0`, `exampleAd`): a $4 \times 4$ singular rational matrix of Drazin index $2$ with
  minimal polynomial $X^2 (X - 2)(X + 2)$, spectral projections, $\mathcal{P}$-canonical form,
  Jordan–Chevalley decomposition ($A_s = A(1)$, $A_n = A - A(1)$), and closed-form Drazin inverse
  powers.
* **Example 4.10** (`exampleB`, `exampleBSeq`, `exampleBInv`, `exampleBs`): a $4 \times 4$
  nonsingular real matrix whose powers and negative powers are given by a trigonometric-polynomial
  formula, together with its minimal polynomial $(X^2 + 1)^2$ and diagonalizable part $B_s$.
* **Example 4.12** (`deltaPow`, `exampleE`, `exampleESeq`, `exampleEd`, `exampleEdSeqPrinted`,
  `exampleEdSeqCorrected`): a $3 \times 3$ complex matrix parameterized by $x \in \mathbb{C}$,
  its characteristic and minimal polynomials (showing both the generic $x \notin \{\sqrt{3}\pm i\}$
  case, the quadratic special-root reduction when $x \in \{\sqrt{3}\pm i\}$, and the counterexample
  to the degree-5 LHS formula at `main.tex:621`), and the counterexample
  (`exampleE_printed_a32_ne_drazinInverse`) to the printed minus sign in $a_{32}(k)$ along with the
  proof of the corrected formula.
* **Remark 4.9 counterexample** (`remark49CounterMat`,
  `remark49_printed_inverse_ne_matrixPCfCoeff`): explicit $3 \times 3$ unipotent Jordan block
  $J_3(1)$ refuting the printed $j!\, S(j, i)$ factor at `main.tex:504`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2007_10199

open Polynomial Matrix

private theorem isPurelyGeometricMatrixSeq_smul_geomSeq {F n : Type*} [Field F]
    {μ : F} (hμ : μ ≠ 0) (M : Matrix n n F) :
    IsPurelyGeometricMatrixSeq (fun k ↦ μ ^ k • M) := by
  rw [isPurelyGeometricMatrixSeq_iff]; intro i j
  rw [isPurelyGeometric_iff, geomBinomSubspace_def]
  have hfun : (fun k ↦ (μ ^ k • M) i j) = M i j • geomBinomBasisFun F (0, Units.mk0 μ hμ) := by
    ext k; simp [mul_comm]
  rw [hfun]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0, Units.mk0 μ hμ), rfl⟩)

private theorem isPurelyGeometricMatrixSeq_add {F n : Type*} [CommSemiring F]
    {U V : ℕ → Matrix n n F} (hU : IsPurelyGeometricMatrixSeq U)
    (hV : IsPurelyGeometricMatrixSeq V) :
    IsPurelyGeometricMatrixSeq (fun k ↦ U k + V k) :=
  isPurelyGeometricMatrixSeq_iff.mpr fun i j ↦ isPurelyGeometric_iff.mpr <| Submodule.add_mem _
    (isPurelyGeometric_iff.mp (isPurelyGeometricMatrixSeq_iff.mp hU i j))
    (isPurelyGeometric_iff.mp (isPurelyGeometricMatrixSeq_iff.mp hV i j))

private theorem mul_matrixSpectralProj_of_factor {F n : Type*} [Field F] [Fintype n]
    [DecidableEq n] {A : Matrix n n F} (hsplit : (minpoly F A).Splits) {μ : F} {Q : F[X]}
    (hm : minpoly F A = (X - C μ) * Q) (hQ : ¬ Q.IsRoot μ) :
    A * matrixSpectralProj A μ = μ • matrixSpectralProj A μ := by
  have hmult : rootMult A μ = 1 := by
    classical
    rw [rootMult_def, hm, rootMultiplicity_mul (hm ▸ minpoly_ne_zero A), rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_eq_zero hQ]; simp
  have h := pow_sub_scalar_mul_matrixSpectralProj_eq_zero hsplit μ
  rw [hmult, pow_one, sub_mul, scalar_eq_algebraMap, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, sub_eq_zero] at h
  exact h

private theorem poly_deg_lt_four_expand {F : Type*} [Semiring F] {q : F[X]}
    (hq_lt : q.natDegree < 4) :
    q = C (q.coeff 3) * X ^ 3 + C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  ext n; by_cases hn : n < 4
  · interval_cases n <;> simp
  · simp [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n), coeff_X, coeff_C,
      show n ≠ 0 by omega, show 1 ≠ n by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]

private theorem minpoly_unique_deg4 {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    {P : F[X]} (hP_monic : P.Monic) (hP_deg : P.degree = 4) (hP_ann : aeval A P = 0)
    (hvanish : ∀ q : F[X], q ≠ 0 → q.natDegree < 4 → aeval A q = 0 →
      q.coeff 3 = 0 ∧ q.coeff 2 = 0 ∧ q.coeff 1 = 0 ∧ q.coeff 0 = 0) :
    minpoly F A = P := by
  symm; refine minpoly.unique' F A hP_monic hP_ann fun q hqdeg ↦ ?_
  by_cases hq0 : q = 0
  · exact Or.inl hq0
  · right; intro hqann
    rw [hP_deg, degree_eq_natDegree hq0] at hqdeg
    have hq_lt : q.natDegree < 4 := by exact_mod_cast hqdeg
    obtain ⟨h3, h2, h1, h0⟩ := hvanish q hq0 hq_lt hqann
    apply hq0
    rw [poly_deg_lt_four_expand hq_lt, h3, h2, h1, h0]; simp

private theorem eq_of_add_and_smul_add {F n : Type*} [Field F] {a b : F} (hab : a ≠ b)
    {X₁ X₂ Y₁ Y₂ : Matrix n n F} (hsum : X₁ + X₂ = Y₁ + Y₂)
    (hmul : a • X₁ + b • X₂ = a • Y₁ + b • Y₂) : X₁ = Y₁ ∧ X₂ = Y₂ := by
  have h1 : (a - b) • X₁ = (a - b) • Y₁ := by
    ext i j
    have hs := congr_arg (fun M : Matrix n n F ↦ M i j) hsum
    have hm := congr_arg (fun M : Matrix n n F ↦ M i j) hmul
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hs hm ⊢
    linear_combination hm - b * hs
  have hX1 : X₁ = Y₁ := smul_right_injective _ (sub_ne_zero.mpr hab) h1
  exact ⟨hX1, add_left_cancel (hX1 ▸ hsum)⟩

/-! ### Examples 3.9 and 4.11: Singular $4 \times 4$ Rational Matrix of Index $2$ -/

section Example3_9_and_4_11

/-- The $4 \times 4$ rational matrix $A$ of Examples 3.9 and 4.11. -/
def exampleA : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 1, 1, 0; 1, 1, 1, -1; 0, 0, -1, 1; 0, 0, 1, -1]

/-- The spectral projection $\pi_2$ of `exampleA` at eigenvalue $2$. -/
def exampleAPi2 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1 / 2, 1 / 2, 5 / 16, -1 / 16; 1 / 2, 1 / 2, 5 / 16, -1 / 16; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The spectral projection $\pi_{-2}$ of `exampleA` at eigenvalue $-2$. -/
def exampleAPiNeg2 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 0, -1 / 16, 1 / 16; 0, 0, -5 / 16, 5 / 16; 0, 0, 1 / 2, -1 / 2; 0, 0, -1 / 2, 1 / 2]

/-- The spectral projection $\pi_0 = I_4 - \pi_2 - \pi_{-2}$ of `exampleA` at eigenvalue $0$. -/
def exampleAPi0 : Matrix (Fin 4) (Fin 4) ℚ := 1 - exampleAPi2 - exampleAPiNeg2

/-- The purely geometric sequence matrix $A(k)$ ($k \in \mathbb{Z}$) of Examples 3.9 and 4.11. -/
def exampleASeq (k : ℤ) : Matrix (Fin 4) (Fin 4) ℚ :=
  let t : ℚ := (2 : ℚ) ^ k
  let s : ℚ := (-1 : ℚ) ^ k
  !![(2 : ℚ) ^ (-1 + k), (2 : ℚ) ^ (-1 + k),
     (1 / 16 : ℚ) * t * ((-1 : ℚ) ^ (1 + k) + 5), (1 / 16 : ℚ) * t * (s - 1);
     (2 : ℚ) ^ (-1 + k), (2 : ℚ) ^ (-1 + k),
     (5 / 16 : ℚ) * t * ((-1 : ℚ) ^ (1 + k) + 1), (1 / 16 : ℚ) * t * (5 * s - 1);
     0, 0, s * (2 : ℚ) ^ (-1 + k), (-1 : ℚ) ^ (1 + k) * (2 : ℚ) ^ (-1 + k);
     0, 0, (-1 : ℚ) ^ (1 + k) * (2 : ℚ) ^ (-1 + k), s * (2 : ℚ) ^ (-1 + k)]

/-- The Drazin inverse $A_d$ of `exampleA` (Example 4.11). -/
def exampleAd : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1 / 4, 1 / 4, 3 / 16, -1 / 16; 1 / 4, 1 / 4, 5 / 16, -3 / 16;
     0, 0, -1 / 4, 1 / 4; 0, 0, 1 / 4, -1 / 4]

private theorem exampleA_spectral_mul (a₁ b₁ a₂ b₂ : ℚ) :
    (a₁ • exampleAPi2 + b₁ • exampleAPiNeg2) * (a₂ • exampleAPi2 + b₂ • exampleAPiNeg2) =
      (a₁ * a₂) • exampleAPi2 + (b₁ * b₂) • exampleAPiNeg2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [exampleAPi2, exampleAPiNeg2, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem exampleA_mul_exampleAPi2 : exampleA * exampleAPi2 = (2 : ℚ) • exampleAPi2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exampleA, exampleAPi2, Matrix.mul_apply, Fin.sum_univ_four]

private theorem exampleA_mul_exampleAPiNeg2 :
    exampleA * exampleAPiNeg2 = (-2 : ℚ) • exampleAPiNeg2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exampleA, exampleAPiNeg2, Matrix.mul_apply, Fin.sum_univ_four]

private theorem exampleA_sq_mul_exampleAPi0 : exampleA ^ 2 * exampleAPi0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [sq, exampleA, exampleAPi0, exampleAPi2, exampleAPiNeg2, Matrix.mul_apply,
      Fin.sum_univ_four]

/-- Spectral decomposition $A(k) = 2^k \pi_2 + (-2)^k \pi_{-2}$ for all $k \in \mathbb{Z}$. -/
theorem exampleASeq_eq_spectral (k : ℤ) :
    exampleASeq k = (2 : ℚ) ^ k • exampleAPi2 + (-2 : ℚ) ^ k • exampleAPiNeg2 := by
  have h2 : (2 : ℚ) ^ (-1 + k) = (1 / 2 : ℚ) * (2 : ℚ) ^ k := by
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; norm_num
  have hm1 : (-1 : ℚ) ^ (1 + k) = -((-1 : ℚ) ^ k) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)]; norm_num
  have hm2 : (-2 : ℚ) ^ k = (-1 : ℚ) ^ k * (2 : ℚ) ^ k := by
    rw [show (-2 : ℚ) = (-1 : ℚ) * 2 by norm_num, mul_zpow]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [exampleASeq, exampleAPi2, exampleAPiNeg2, h2, hm1, hm2] <;> ring

/-- The spectral projection $\pi_0$ equals $I_4 - A(0)$. -/
theorem exampleAPi0_eq_one_sub_exampleASeq_zero : exampleAPi0 = 1 - exampleASeq 0 := by
  rw [exampleASeq_eq_spectral 0, zpow_zero, zpow_zero, one_smul, one_smul, exampleAPi0,
    sub_add_eq_sub_sub]

/-- For every $k \ge 2$, $A^k = A(k)$ (Example 3.9). -/
theorem exampleA_pow_eq (k : ℕ) (hk : 2 ≤ k) : exampleA ^ k = exampleASeq k := by
  have hpow : ∀ (c : ℚ) (π : Matrix (Fin 4) (Fin 4) ℚ),
      exampleA * π = c • π → ∀ n : ℕ, exampleA ^ n * π = c ^ n • π := fun c π hπ n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, ih, mul_smul_comm, hπ, smul_smul, mul_comm, pow_succ']
  have hpow0 : exampleA ^ k * exampleAPi0 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_add, mul_assoc, exampleA_sq_mul_exampleAPi0, mul_zero]
  have hsum : exampleAPi2 + exampleAPiNeg2 + exampleAPi0 = 1 := by simp [exampleAPi0]
  rw [← mul_one (exampleA ^ k), ← hsum, mul_add, mul_add, hpow 2 _ exampleA_mul_exampleAPi2,
    hpow (-2) _ exampleA_mul_exampleAPiNeg2, hpow0, add_zero, exampleASeq_eq_spectral (k : ℤ),
    zpow_natCast, zpow_natCast]

/-- Since $A(0) \ne I_4$, $A$ is singular (Example 3.9). -/
theorem exampleASeq_zero_ne_one : exampleASeq 0 ≠ 1 := fun h ↦ by
  have := congr_arg (fun M : Matrix (Fin 4) (Fin 4) ℚ ↦ M 0 0) h; norm_num [exampleASeq] at this

/-- $A(1) \ne A$ (Example 3.9). -/
theorem exampleASeq_one_ne_exampleA : exampleASeq 1 ≠ exampleA := fun h ↦ by
  have := congr_arg (fun M : Matrix (Fin 4) (Fin 4) ℚ ↦ M 0 3) h
  norm_num [exampleASeq, exampleA] at this

private theorem exampleA_isDrazinInverseOf_exampleAd : IsDrazinInverseOf exampleA exampleAd 2 := by
  rw [isDrazinInverseOf_iff]
  refine ⟨by change exampleA * exampleAd = exampleAd * exampleA; ext i j; fin_cases i <;>
      fin_cases j <;> norm_num [exampleA, exampleAd, Matrix.mul_apply, Fin.sum_univ_four],
    by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [exampleA, exampleAd, Matrix.mul_apply, Fin.sum_univ_four],
    by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sq, exampleA, exampleAd, Matrix.mul_apply, Fin.sum_univ_four]⟩

/-- The matrix $A$ of Example 3.9 is singular. -/
theorem exampleA_not_isUnit : ¬ IsUnit exampleA := by
  rw [← exampleA_isDrazinInverseOf_exampleAd.one_sub_mul_eq_zero_iff_isUnit]
  intro h; have := congr_arg (fun M : Matrix (Fin 4) (Fin 4) ℚ ↦ M 0 0) h
  norm_num [exampleA, exampleAd, Matrix.mul_apply, Fin.sum_univ_four] at this

/-- The minimal polynomial of `exampleA` is $X^2 (X - 2)(X + 2)$ (Example 3.9). -/
theorem exampleA_minpoly : minpoly ℚ exampleA = X ^ 2 * (X - C 2) * (X + C 2) := by
  let P : ℚ[X] := X ^ 2 * (X - C 2) * (X + C 2)
  have hP_monic : P.Monic := ((monic_X_pow 2).mul (monic_X_sub_C 2)).mul (monic_X_add_C 2)
  have hP_deg : P.degree = 4 := by
    rw [show P = X ^ 2 * (X - C 2) * (X + C 2) from rfl, degree_mul, degree_mul, degree_X_pow,
      degree_X_sub_C, degree_X_add_C]; norm_num
  have hP_ann : aeval exampleA P = 0 := by
    have hP_eq : P = X ^ 4 - C 4 * X ^ 2 := by
      simp only [P, show C (4 : ℚ) = C 2 * C 2 by rw [← C_mul]; norm_num]; ring
    rw [hP_eq, map_sub, map_mul, map_pow, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, exampleA_pow_eq 4 (by omega),
      exampleA_pow_eq 2 (by omega), exampleASeq_eq_spectral, exampleASeq_eq_spectral]
    ext i j; simp; ring
  refine minpoly_unique_deg4 exampleA hP_monic hP_deg hP_ann fun q _ hq_lt hqann ↦ ?_
  rw [poly_deg_lt_four_expand hq_lt] at hqann
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, exampleA_pow_eq 3 (by omega), exampleA_pow_eq 2 (by omega)] at hqann
  have he := fun i j ↦ congr_arg (fun M : Matrix (Fin 4) (Fin 4) ℚ ↦ M i j) hqann
  have h03 := he 0 3; have h01 := he 0 1; have h00 := he 0 0; have h22 := he 2 2
  norm_num [exampleA, exampleASeq] at h03 h01 h00 h22
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The Drazin index of `exampleA` is $2$ (Example 3.9). -/
theorem exampleA_drazinIndex : drazinIndex exampleA = 2 := by
  rw [Matrix.drazinIndex_eq_rootMultiplicity_minpoly, exampleA_minpoly, mul_assoc]
  rw [rootMultiplicity_mul (by rw [← mul_assoc, ← exampleA_minpoly]; exact minpoly_ne_zero _),
    show (X ^ 2 : ℚ[X]) = (X - C 0) ^ 2 by simp, rootMultiplicity_X_sub_C_pow,
    Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot]), add_zero]

/-- The minimal polynomial of `exampleA` splits over $\mathbb{Q}$ (Example 3.9). -/
theorem exampleA_minpoly_splits : (minpoly ℚ exampleA).Splits := by
  rw [exampleA_minpoly, show (X + C (2 : ℚ)) = X - C (-2 : ℚ) by simp]
  exact ((Polynomial.Splits.X_pow 2).mul (Polynomial.Splits.X_sub_C 2)).mul
    (Polynomial.Splits.X_sub_C (-2))

private theorem exampleA_pcf_decomp :
    matrixNonGeomPart exampleA =
        (fun k ↦ deltaSeq ℚ 0 k • (1 - exampleASeq 0) +
          deltaSeq ℚ 1 k • (exampleA - exampleASeq 1)) ∧
      matrixGeomPart exampleA = fun k : ℕ ↦ exampleASeq k := by
  let V : ℕ → Matrix (Fin 4) (Fin 4) ℚ :=
    fun k ↦ deltaSeq ℚ 0 k • (1 - exampleASeq 0) + deltaSeq ℚ 1 k • (exampleA - exampleASeq 1)
  have hV : IsMatrixNonGeomSeq V := by
    convert isMatrixNonGeomSeq_sum_deltaSeq 2
      (fun i ↦ if i = 0 then 1 - exampleASeq 0 else exampleA - exampleASeq 1) using 1
    ext k; simp [V, Finset.sum_range_succ]
  have hW : IsPurelyGeometricMatrixSeq (fun k : ℕ ↦ exampleASeq k) := by
    convert isPurelyGeometricMatrixSeq_add
      (isPurelyGeometricMatrixSeq_smul_geomSeq (by norm_num : (2 : ℚ) ≠ 0) exampleAPi2)
      (isPurelyGeometricMatrixSeq_smul_geomSeq (by norm_num : (-2 : ℚ) ≠ 0) exampleAPiNeg2) using 1
    ext k i j; simpa [zpow_natCast] using congr_arg
      (fun M : Matrix (Fin 4) (Fin 4) ℚ ↦ M i j) (exampleASeq_eq_spectral (k : ℤ))
  have hpow : matrixPowerSeq exampleA = V + fun k : ℕ ↦ exampleASeq k := by
    funext k; rw [matrixPowerSeq_apply, Pi.add_apply]
    rcases k with _ | _ | k
    · simp [V]
    · simp [V]
    · simp only [V, deltaSeq_of_ne (by omega : k + 2 ≠ 0),
        deltaSeq_of_ne (by omega : k + 2 ≠ 1), zero_smul, add_zero, zero_add]
      exact exampleA_pow_eq (k + 2) (by omega)
  exact matrixPCf_decomp_unique (isMatrixNonGeomSeq_matrixNonGeomPart exampleA) hV
    (isPurelyGeometricMatrixSeq_matrixGeomPart exampleA) hW
    ((matrixPowerSeq_eq_nonGeomPart_add_geomPart exampleA_minpoly_splits).symm.trans hpow)

/-- The geometric part of `exampleA` is the sequence $(A(k))_{k \ge 0}$ (Example 3.9). -/
theorem exampleA_geomPart : matrixGeomPart exampleA = fun k : ℕ ↦ exampleASeq k :=
  exampleA_pcf_decomp.2

/-- The non-geometric part of `exampleA` is $(I_4 - A(0))\pmb{0}_0 + (A - A(1))\pmb{0}_1$
(Example 3.9). -/
theorem exampleA_nonGeomPart :
    matrixNonGeomPart exampleA =
      fun k ↦ deltaSeq ℚ 0 k • (1 - exampleASeq 0) +
        deltaSeq ℚ 1 k • (exampleA - exampleASeq 1) := exampleA_pcf_decomp.1

/-- The spectral projection of `exampleA` at eigenvalue $0$ is `exampleAPi0` (Example 3.9). -/
theorem exampleA_spectralProj_zero : matrixSpectralProj exampleA 0 = exampleAPi0 := by
  have h := congrFun exampleA_nonGeomPart 0
  rw [matrixNonGeomPart_eq_pow_mul_spectralProj_zero exampleA_minpoly_splits 0, pow_zero,
    one_mul, deltaSeq_same, one_smul, deltaSeq_of_ne (by omega : 0 ≠ 1), zero_smul, add_zero] at h
  exact h.trans exampleAPi0_eq_one_sub_exampleASeq_zero.symm

private theorem exampleA_spectralProj_two_and_neg_two :
    matrixSpectralProj exampleA 2 = exampleAPi2 ∧
      matrixSpectralProj exampleA (-2) = exampleAPiNeg2 := by
  have hspec : nonzeroSpectrum exampleA = {2, -2} := by
    ext μ; simp only [mem_nonzeroSpectrum_iff, mem_minpolyRoots_iff, exampleA_minpoly,
      Polynomial.mem_roots (exampleA_minpoly ▸ minpoly_ne_zero exampleA), Polynomial.IsRoot,
      eval_mul, eval_pow, eval_X, eval_sub, eval_add, eval_C, mul_eq_zero, sq_eq_zero_iff,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h0, h⟩ ↦ h.elim (fun h1 ↦ Or.inl (by linarith [h1.resolve_left h0]))
      (fun h2 ↦ Or.inr (by linarith)), by rintro (rfl | rfl) <;> norm_num⟩
  have hsum : matrixSpectralProj exampleA 2 + matrixSpectralProj exampleA (-2) =
      exampleAPi2 + exampleAPiNeg2 := by
    have h := sum_nonzeroSpectrum_matrixSpectralProj exampleA_minpoly_splits
    rw [hspec, Finset.sum_pair (by norm_num : (2 : ℚ) ≠ -2), exampleA_spectralProj_zero,
      exampleAPi0] at h
    exact h.trans (by abel)
  refine eq_of_add_and_smul_add (by norm_num : (2 : ℚ) ≠ -2) hsum ?_
  have h := congr_arg (exampleA * ·) hsum
  rw [mul_add, mul_add, exampleA_mul_exampleAPi2, exampleA_mul_exampleAPiNeg2,
    mul_matrixSpectralProj_of_factor exampleA_minpoly_splits (Q := X ^ 2 * (X + C 2))
      (by rw [exampleA_minpoly]; ring) (by simp [Polynomial.IsRoot]),
    mul_matrixSpectralProj_of_factor exampleA_minpoly_splits (Q := X ^ 2 * (X - C 2))
      (by rw [exampleA_minpoly]; simp [sub_neg_eq_add]; ring)
      (by simp [Polynomial.IsRoot]; norm_num)] at h
  exact h

/-- The spectral projection of `exampleA` at eigenvalue $2$ is `exampleAPi2` (Example 3.9). -/
theorem exampleA_spectralProj_two : matrixSpectralProj exampleA 2 = exampleAPi2 :=
  exampleA_spectralProj_two_and_neg_two.1

/-- The spectral projection of `exampleA` at eigenvalue $-2$ is `exampleAPiNeg2` (Example 3.9). -/
theorem exampleA_spectralProj_neg_two : matrixSpectralProj exampleA (-2) = exampleAPiNeg2 :=
  exampleA_spectralProj_two_and_neg_two.2

/-- **Example 3.9 (`main.tex:310`)**: $\mathcal{A}_0(1) = A(1)$ and the diagonalizable part of
`exampleA` is $A_s = A(1)$. -/
theorem exampleA_semisimpleMat_eq : semisimpleMat exampleA = exampleASeq 1 := by
  have hgeom0 : matrixPCfCoeff exampleA 0 1 = exampleASeq 1 := by
    let W : ℕ → ℕ → Matrix (Fin 4) (Fin 4) ℚ := fun _ k ↦ exampleASeq k
    have hW : ∀ j ∈ Finset.range 1, IsMatrixGeomSeq (W j) := fun _ _ ↦ by
      rw [isMatrixGeomSeq_iff]; intro r c
      have hfun : (fun k : ℕ ↦ W 0 k r c) =
          exampleAPi2 r c • geomSeq (2 : ℚ) + exampleAPiNeg2 r c • geomSeq (-2 : ℚ) := by
        ext k
        simp only [W, exampleASeq_eq_spectral, zpow_natCast, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Pi.add_apply, Pi.smul_apply, geomSeq_apply, mul_comm]
      change (fun k : ℕ ↦ W 0 k r c) ∈ geomSubspace ℚ
      rw [hfun, geomSubspace_def]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (mem_nonzeroGeomSet_iff.mpr
          ⟨2, by norm_num, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (mem_nonzeroGeomSet_iff.mpr
          ⟨-2, by norm_num, rfl⟩)))
    have hdecomp : matrixPowerSeq exampleA =
        fun k ↦ matrixNonGeomPart exampleA k +
          ∑ j ∈ Finset.range 1, binomSeq ℚ j k • W j k := by
      ext k r c
      have h := congrFun (matrixPowerSeq_eq_nonGeomPart_add_geomPart exampleA_minpoly_splits) k
      rw [exampleA_geomPart] at h
      simpa [W, binomSeq_apply] using congr_arg (fun M : Matrix (Fin 4) (Fin 4) ℚ ↦ M r c) h
    have hcoeff := matrixPCfCoeff_eq_of_decomp exampleA_minpoly_splits
      (isMatrixNonGeomSeq_matrixNonGeomPart exampleA) hW hdecomp 0
    have h0 := congrFun (hcoeff.symm) 1
    exact h0.trans rfl
  rw [semisimpleMat_eq_matrixPCfCoeff_zero_one exampleA_minpoly_splits]
  exact hgeom0

/-- **Example 3.9 (`main.tex:310`)**: $N(A)(1) = A - A(1)$ and the nilpotent part of `exampleA`
is $A_n = A - A(1)$. -/
theorem exampleA_nilpotentPart_eq : nilpotentPartMat exampleA = exampleA - exampleASeq 1 := by
  rw [nilpotentPartMat_def, exampleA_semisimpleMat_eq]

/-- **Example 3.9 (`main.tex:310`)**: $N(A)(1) = A - A(1)$ directly from `exampleA_nonGeomPart`. -/
theorem exampleA_nonGeomPart_one_eq : matrixNonGeomPart exampleA 1 = exampleA - exampleASeq 1 := by
  rw [exampleA_nonGeomPart]
  simp only [deltaSeq_of_ne (by omega : 1 ≠ 0), deltaSeq_same, zero_smul, one_smul, zero_add]

/-- The Drazin inverse of `exampleA` is `exampleAd` (Example 4.11). -/
theorem exampleA_drazinInverse : drazinInverse exampleA = exampleAd :=
  exampleA_isDrazinInverseOf_exampleAd.eq_drazinInverse.symm

/-- $A_d = A(-1)$ (Example 4.11). -/
theorem exampleAd_eq_exampleASeq_neg_one : exampleAd = exampleASeq (-1) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [exampleAd, exampleASeq]

/-- For every $k \ge 1$, $A_d^k = A(-k)$ (Example 4.11). -/
theorem exampleA_drazinInverse_pow (k : ℕ) (hk : 1 ≤ k) :
    (drazinInverse exampleA) ^ k = exampleASeq (-(k : ℤ)) := by
  rw [exampleA_drazinInverse]
  have hAd :
      exampleAd = (2 : ℚ) ^ (-1 : ℤ) • exampleAPi2 + (-2 : ℚ) ^ (-1 : ℤ) • exampleAPiNeg2 := by
    rw [exampleAd_eq_exampleASeq_neg_one, exampleASeq_eq_spectral (-1)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk; rw [exampleASeq_eq_spectral]
  induction m with
  | zero => simpa using hAd
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 by rfl, pow_succ, ih, hAd, exampleA_spectral_mul,
      ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), ← zpow_add₀ (by norm_num : (-2 : ℚ) ≠ 0)]
    congr 2

end Example3_9_and_4_11

/-! ### Example 4.10: Nonsingular $4 \times 4$ Real Matrix -/

section Example4_10

/-- The $4 \times 4$ real matrix $B$ of Example 4.10. -/
def exampleB : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 0, 0; -2, 0, 1, 0; 2, 0, 0, 1; -2, -1, -1, -1]

/-- The sequence matrix $B(k)$ ($k \in \mathbb{Z}$) of Example 4.10. -/
noncomputable def exampleBSeq (k : ℤ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r : ℝ := k
  let c : ℝ := Real.cos (r * Real.pi / 2)
  let s : ℝ := Real.sin (r * Real.pi / 2)
  !![c + s, (2 * s - r * c) / 2, ((1 - r) * s - r * c) / 2, (1 - r) * s / 2;
     -2 * s, ((r + 2) * c + (r - 1) * s) / 2, r * s, (-r * c + (r - 1) * s) / 2;
     2 * s, (-r * c + (1 - r) * s) / 2, (1 - r) * s + c, (r * c + (3 - r) * s) / 2;
     -2 * s, (r * c + (r - 3) * s) / 2, (r - 2) * s, ((2 - r) * c + (r - 3) * s) / 2]

/-- The inverse matrix $B^{-1}$ of Example 4.10. -/
def exampleBInv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, -1, -1, -1; 2, 1, 1, 1; -2, -1, -2, -2; 2, 2, 3, 2]

/-- The diagonalizable part $B_s = \mathcal{B}_0(1)$ of `exampleB` (Example 4.10,
`main.tex:545-547`). -/
noncomputable def exampleBs : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 1 / 2, 1 / 2; -2, -1 / 2, 0, -1 / 2; 2, 1 / 2, 1, 3 / 2; -2, -3 / 2, -2, -3 / 2]

/-- $B(0) = I_4$ (Example 4.10). -/
theorem exampleBSeq_zero : exampleBSeq 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exampleBSeq]

/-- Recurrence $B \cdot B(k) = B(k + 1)$ for all $k \in \mathbb{Z}$. -/
theorem exampleB_mul_exampleBSeq (k : ℤ) : exampleB * exampleBSeq k = exampleBSeq (k + 1) := by
  have harg : ((k + 1 : ℤ) : ℝ) * Real.pi / 2 = (k : ℝ) * Real.pi / 2 + Real.pi / 2 := by
    push_cast; ring
  have hcos : Real.cos (((k + 1 : ℤ) : ℝ) * Real.pi / 2) = -Real.sin ((k : ℝ) * Real.pi / 2) := by
    rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hsin : Real.sin (((k + 1 : ℤ) : ℝ) * Real.pi / 2) = Real.cos ((k : ℝ) * Real.pi / 2) := by
    rw [harg, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  ext i j; dsimp only [exampleB, exampleBSeq]; rw [hcos, hsin]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- $B^{-1} = B(-1)$ (Example 4.10). -/
theorem exampleBInv_eq_exampleBSeq_neg_one : exampleBInv = exampleBSeq (-1) := by
  have harg : ((-1 : ℤ) : ℝ) * Real.pi / 2 = -(Real.pi / 2) := by push_cast; ring
  have hcos : Real.cos (((-1 : ℤ) : ℝ) * Real.pi / 2) = 0 := by
    rw [harg, Real.cos_neg, Real.cos_pi_div_two]
  have hsin : Real.sin (((-1 : ℤ) : ℝ) * Real.pi / 2) = -1 := by
    rw [harg, Real.sin_neg, Real.sin_pi_div_two]
  ext i j; dsimp only [exampleBInv, exampleBSeq]; rw [hcos, hsin]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- $B \cdot B^{-1} = I_4$ (Example 4.10). -/
theorem exampleB_mul_exampleBInv : exampleB * exampleBInv = 1 := by
  rw [exampleBInv_eq_exampleBSeq_neg_one, exampleB_mul_exampleBSeq (-1)]
  simpa using exampleBSeq_zero

/-- $B^{-1} \cdot B = I_4$ (Example 4.10). -/
theorem exampleBInv_mul_exampleB : exampleBInv * exampleB = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exampleB, exampleBInv, Matrix.mul_apply, Fin.sum_univ_four]

/-- The matrix $B$ of Example 4.10 is nonsingular. -/
theorem exampleB_isUnit : IsUnit exampleB :=
  ⟨⟨exampleB, exampleBInv, exampleB_mul_exampleBInv, exampleBInv_mul_exampleB⟩, rfl⟩

/-- For every $k \in \mathbb{N}$, $B^k = B(k)$ (Example 4.10). -/
theorem exampleB_pow_eq (k : ℕ) : exampleB ^ k = exampleBSeq k := by
  induction k with
  | zero => simpa using exampleBSeq_zero.symm
  | succ k ih => rw [pow_succ', ih, exampleB_mul_exampleBSeq]; push_cast; rfl

/-- For every $k \in \mathbb{N}$, $(B^{-1})^k = B(-k)$ (Example 4.10). -/
theorem exampleBInv_pow_eq (k : ℕ) : exampleBInv ^ k = exampleBSeq (-(k : ℤ)) := by
  have hstep : ∀ m : ℤ, exampleBInv * exampleBSeq m = exampleBSeq (m - 1) := fun m ↦ by
    rw [show m = (m - 1) + 1 by ring, ← exampleB_mul_exampleBSeq (m - 1), ← mul_assoc,
      exampleBInv_mul_exampleB, one_mul]; simp
  induction k with
  | zero => simpa using exampleBSeq_zero.symm
  | succ k ih => rw [pow_succ', ih, hstep]; congr 1; push_cast; ring

/-- **Example 4.10 (`main.tex:542-543`)**: the minimal polynomial of `exampleB` over $\mathbb{R}$
is $(X^2 + 1)^2$. -/
theorem exampleB_minpoly : minpoly ℝ exampleB = (X ^ 2 + 1) ^ 2 := by
  let P : ℝ[X] := (X ^ 2 + 1) ^ 2
  have hP_monic : P.Monic := (monic_X_pow_add_C 1 (by norm_num : 2 ≠ 0)).pow 2
  have hP_deg : P.degree = 4 := by
    rw [show P = (X ^ 2 + C (1 : ℝ)) ^ 2 by simp [P], degree_pow, degree_X_pow_add_C (by norm_num)]
    norm_num
  have hP_ann : aeval exampleB P = 0 := by
    rw [show P = (X ^ 2 + 1) ^ 2 by rfl, map_pow, map_add, map_pow, map_one, aeval_X]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sq, exampleB, Matrix.mul_apply, Fin.sum_univ_four]
  refine minpoly_unique_deg4 exampleB hP_monic hP_deg hP_ann fun q _ hq_lt hqann ↦ ?_
  rw [poly_deg_lt_four_expand hq_lt] at hqann
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul] at hqann
  have he := fun i j ↦ congr_arg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M i j) hqann
  have h00 := he 0 0; have h01 := he 0 1; have h02 := he 0 2; have h03 := he 0 3
  norm_num [pow_succ, exampleB, Matrix.mul_apply, Fin.sum_univ_four] at h00 h01 h02 h03
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Example 4.10 (`main.tex:542-543`)**: over $\mathbb{C}$, the minimal polynomial of
`exampleB` factors as $(X - \mathrm{i})^2 (X + \mathrm{i})^2 = (X^2 + 1)^2$. -/
theorem exampleB_map_minpoly_complex :
    minpoly ℂ (exampleB.map Complex.ofReal) =
      (X - C Complex.I) ^ 2 * (X + C Complex.I) ^ 2 := by
  let BC : Matrix (Fin 4) (Fin 4) ℂ := exampleB.map Complex.ofReal
  have hfac : ((X - C Complex.I) ^ 2 * (X + C Complex.I) ^ 2 : ℂ[X]) = (X ^ 2 + 1) ^ 2 := by
    have hI2 : C Complex.I ^ 2 = -(1 : ℂ[X]) := by rw [sq, ← C_mul]; simp
    have hstep : (X - C Complex.I) * (X + C Complex.I) = X ^ 2 + 1 := by
      linear_combination -hI2
    rw [← mul_pow, hstep]
  rw [hfac]
  let P : ℂ[X] := (X ^ 2 + 1) ^ 2
  have hP_monic : P.Monic := (monic_X_pow_add_C 1 (by norm_num : 2 ≠ 0)).pow 2
  have hP_deg : P.degree = 4 := by
    rw [show P = (X ^ 2 + C (1 : ℂ)) ^ 2 by simp [P], degree_pow, degree_X_pow_add_C (by norm_num)]
    norm_num
  have hP_ann : aeval BC P = 0 := by
    rw [show P = (X ^ 2 + 1) ^ 2 by rfl, map_pow, map_add, map_pow, map_one, aeval_X]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sq, BC, exampleB, Matrix.mul_apply, Fin.sum_univ_four]
  refine minpoly_unique_deg4 BC hP_monic hP_deg hP_ann fun q _ hq_lt hqann ↦ ?_
  rw [poly_deg_lt_four_expand hq_lt] at hqann
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul] at hqann
  have he := fun i j ↦ congr_arg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M i j) hqann
  have h00 := he 0 0; have h01 := he 0 1; have h02 := he 0 2; have h03 := he 0 3
  norm_num [pow_succ, BC, exampleB, Matrix.mul_apply, Fin.sum_univ_four] at h00 h01 h02 h03
  have hc3 : q.coeff 3 = 0 := by linear_combination h03
  have hc2 : q.coeff 2 = 0 := by linear_combination h02 - hc3
  have hc1 : q.coeff 1 = 0 := by linear_combination h01 - hc2 + hc3
  have hc0 : q.coeff 0 = 0 := by linear_combination h00 - hc1 + hc2 + hc3
  exact ⟨hc3, hc2, hc1, hc0⟩

/-- $B_s^2 = -I_4$ (Example 4.10). -/
theorem exampleBs_sq : exampleBs ^ 2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [sq, exampleBs, Matrix.mul_apply, Fin.sum_univ_four]

/-- $(B - B_s)^2 = 0$ (Example 4.10). -/
theorem exampleB_sub_exampleBs_sq : (exampleB - exampleBs) ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [sq, exampleB, exampleBs, Matrix.mul_apply, Fin.sum_univ_four]

/-- $B_s$ commutes with $B - B_s$ (Example 4.10). -/
theorem commute_exampleBs_sub : Commute exampleBs (exampleB - exampleBs) := by
  change exampleBs * (exampleB - exampleBs) = (exampleB - exampleBs) * exampleBs
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exampleB, exampleBs, Matrix.mul_apply, Fin.sum_univ_four]

/-- **Example 4.10 (`main.tex:544-547`)**: over $\mathbb{C}$, the diagonalizable part
$B_s = \mathcal{B}_0(1) = \mathcal{B}'_0(1)$ of `exampleB` equals `exampleBs.map Complex.ofReal`. -/
theorem exampleB_map_semisimpleMat :
    semisimpleMat (exampleB.map Complex.ofReal) = exampleBs.map Complex.ofReal ∧
      matrixGammaPCfCoeff (exampleB.map Complex.ofReal) 0 1 = exampleBs.map Complex.ofReal := by
  let φ : ℝ →+* ℂ := Complex.ofRealHom
  let BC : Matrix (Fin 4) (Fin 4) ℂ := exampleB.map φ
  let BsC : Matrix (Fin 4) (Fin 4) ℂ := exampleBs.map φ
  let BnC : Matrix (Fin 4) (Fin 4) ℂ := (exampleB - exampleBs).map φ
  have hsplit : (minpoly ℂ BC).Splits := splits_minpoly_of_splits_charpoly (IsAlgClosed.splits _)
  have hBs_sq : BsC ^ 2 = -1 := by
    change (RingHom.mapMatrix φ exampleBs) ^ 2 = -1
    rw [← map_pow, exampleBs_sq, map_neg, map_one]
  have hBs_diag : BsC.IsDiagonalizable := by
    refine Matrix.isDiagonalizable_of_aeval_prod_X_sub_C_eq_zero
      (s := ({Complex.I, -Complex.I} : Finset ℂ)) ?_
    rw [Finset.prod_pair (by intro h; have := congrArg Complex.im h; norm_num at this),
      map_mul, map_sub, map_sub, aeval_X, aeval_C, aeval_C]
    have hmul : (BsC - algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) Complex.I) *
        (BsC - algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) (-Complex.I)) = BsC ^ 2 + 1 := by
      simp only [Algebra.algebraMap_eq_smul_one, neg_smul, sub_neg_eq_add, mul_add, sub_mul,
        smul_mul_assoc, mul_smul_comm, smul_sub, one_mul, mul_one, smul_smul, ← sq, Complex.I_sq]
      simp only [one_smul]
      abel
    rw [hmul, hBs_sq, neg_add_cancel]
  have hBn_nil : IsNilpotent BnC := ⟨2, by
    change (RingHom.mapMatrix φ (exampleB - exampleBs)) ^ 2 = 0
    rw [← map_pow, exampleB_sub_exampleBs_sq, map_zero]⟩
  have hcomm : Commute BnC BsC :=
    commute_exampleBs_sub.symm.map (RingHom.mapMatrix φ)
  have hsum : BnC + BsC = BC := by
    change RingHom.mapMatrix φ (exampleB - exampleBs) + RingHom.mapMatrix φ exampleBs =
      RingHom.mapMatrix φ exampleB
    rw [← map_add, sub_add_cancel]
  have huniq := (matrix_jordan_chevalley_unique hsplit hBn_nil hBs_diag hcomm hsum).2
  have hsem : semisimpleMat BC = BsC := by
    rw [semisimpleMat_eq_matrixPCfCoeff_zero_one hsplit]; exact huniq.symm
  refine ⟨hsem, ?_⟩
  change matrixGammaPCfCoeff BC 0 1 = BsC
  rw [← semisimpleMat_eq_matrixGammaPCfCoeff_zero_one hsplit, hsem]

end Example4_10

/-! ### Example 4.12: Parameterized $3 \times 3$ Complex Matrix and Counterexamples -/

section Example4_12

/-- The piecewise power $\delta_s(x)$ equal to $0$ if $x = 0$ and $x^s$ if $x \ne 0$
(Example 4.12). -/
noncomputable def deltaPow (s : ℤ) (x : ℂ) : ℂ :=
  if x = 0 then 0 else x ^ s

theorem deltaPow_def (s : ℤ) (x : ℂ) : deltaPow s x = if x = 0 then 0 else x ^ s := by rfl

@[simp]
theorem deltaPow_zero_arg (s : ℤ) : deltaPow s 0 = 0 := by simp [deltaPow]

theorem deltaPow_of_ne_zero (s : ℤ) {x : ℂ} (hx : x ≠ 0) : deltaPow s x = x ^ s := by
  simp [deltaPow, hx]

private theorem mul_deltaPow (x : ℂ) (k : ℤ) : x * deltaPow k x = deltaPow (k + 1) x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [deltaPow, hx, zpow_add_one₀ hx, mul_comm]

private theorem deltaPow_neg_one_mul (x : ℂ) (k : ℤ) :
    deltaPow (-1) x * deltaPow k x = deltaPow (k - 1) x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [deltaPow, ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
    rw [← zpow_add₀ hx, show (-1 : ℤ) + k = k - 1 by ring]

/-- The $3 \times 3$ complex matrix $E$ parameterized by $x \in \mathbb{C}$ (Example 4.12). -/
noncomputable def exampleE (x : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let r : ℂ := (Real.sqrt 3 : ℝ)
  !![2 * r - x - 10, 2 * r - 2 * x - 23, r - x - 5;
     4, r + 9, 2;
     -2 * r + 2 * x + 2, -4 * r + 4 * x + 5, -r + 2 * x + 1]

/-- The sequence matrix $E(k)$ ($k \in \mathbb{Z}$) of Example 4.12. -/
noncomputable def exampleESeq (x : ℂ) (k : ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let c : ℂ := (Real.cos ((k : ℝ) * Real.pi / 6) : ℝ)
  let s : ℂ := (Real.sin ((k : ℝ) * Real.pi / 6) : ℝ)
  let d : ℂ := deltaPow k x
  !![(2 : ℂ) ^ (k + 1) * (c - 5 * s) - d, (2 : ℂ) ^ (k + 1) * (c - (23 / 2 : ℂ) * s) - 2 * d,
     (2 : ℂ) ^ k * (c - 5 * s) - d;
     (2 : ℂ) ^ (k + 2) * s, (2 : ℂ) ^ k * (c + 9 * s), (2 : ℂ) ^ (k + 1) * s;
     -(2 : ℂ) ^ (k + 1) * (c - s) + 2 * d, -(2 : ℂ) ^ (k + 2) * (c - (5 / 4 : ℂ) * s) + 4 * d,
     -(2 : ℂ) ^ k * (c - s) + 2 * d]

/-- The Drazin inverse $E_d$ of `exampleE x` (Example 4.12). -/
noncomputable def exampleEd (x : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let r : ℂ := (Real.sqrt 3 : ℝ)
  let d : ℂ := deltaPow (-1) x
  !![(r + 5) / 2 - d, (2 * r + 23) / 4 - 2 * d, (r + 5) / 4 - d;
     -1, (r - 9) / 4, -1 / 2;
     (-r - 1) / 2 + 2 * d, (-4 * r - 5) / 4 + 4 * d, (-r - 1) / 4 + 2 * d]

/-- The printed formula for $E_d^k$ in Example 4.12 (with the printed minus sign in
$a_{32}(k)$). -/
noncomputable def exampleEdSeqPrinted (x : ℂ) (k : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let c : ℂ := (Real.cos ((k : ℝ) * Real.pi / 6) : ℝ)
  let s : ℂ := (Real.sin ((k : ℝ) * Real.pi / 6) : ℝ)
  let d : ℂ := deltaPow (-(k : ℤ)) x
  !![(2 : ℂ) ^ (-(k : ℤ) + 1) * (c + 5 * s) - d,
     (2 : ℂ) ^ (-(k : ℤ) + 1) * (c + (23 / 2 : ℂ) * s) - 2 * d,
     (2 : ℂ) ^ (-(k : ℤ)) * (c + 5 * s) - d;
     -(2 : ℂ) ^ (-(k : ℤ) + 2) * s, (2 : ℂ) ^ (-(k : ℤ)) * c - 9 * (2 : ℂ) ^ (-(k : ℤ)) * s,
     -(2 : ℂ) ^ (-(k : ℤ) + 1) * s;
     -(2 : ℂ) ^ (-(k : ℤ) + 1) * (c + s) + 2 * d,
     -(2 : ℂ) ^ (-(k : ℤ) + 2) * (c - (5 / 4 : ℂ) * s) + 4 * d,
     -(2 : ℂ) ^ (-(k : ℤ)) * (c + s) + 2 * d]

/-- The corrected formula for $E_d^k$ in Example 4.12 (with $+ \frac{5}{4} \sin(k\pi/6)$ in
$a_{32}(k)$). -/
noncomputable def exampleEdSeqCorrected (x : ℂ) (k : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let c : ℂ := (Real.cos ((k : ℝ) * Real.pi / 6) : ℝ)
  let s : ℂ := (Real.sin ((k : ℝ) * Real.pi / 6) : ℝ)
  let d : ℂ := deltaPow (-(k : ℤ)) x
  !![(2 : ℂ) ^ (-(k : ℤ) + 1) * (c + 5 * s) - d,
     (2 : ℂ) ^ (-(k : ℤ) + 1) * (c + (23 / 2 : ℂ) * s) - 2 * d,
     (2 : ℂ) ^ (-(k : ℤ)) * (c + 5 * s) - d;
     -(2 : ℂ) ^ (-(k : ℤ) + 2) * s, (2 : ℂ) ^ (-(k : ℤ)) * c - 9 * (2 : ℂ) ^ (-(k : ℤ)) * s,
     -(2 : ℂ) ^ (-(k : ℤ) + 1) * s;
     -(2 : ℂ) ^ (-(k : ℤ) + 1) * (c + s) + 2 * d,
     -(2 : ℂ) ^ (-(k : ℤ) + 2) * (c + (5 / 4 : ℂ) * s) + 4 * d,
     -(2 : ℂ) ^ (-(k : ℤ)) * (c + s) + 2 * d]

private theorem two_zpow_add (k m : ℤ) : (2 : ℂ) ^ (k + m) = (2 : ℂ) ^ k * (2 : ℂ) ^ m :=
  zpow_add₀ (by norm_num) k m

private theorem exampleESeq_one (x : ℂ) : exampleESeq x 1 = exampleE x := by
  have hcos : Real.cos (((1 : ℤ) : ℝ) * Real.pi / 6) = Real.sqrt 3 / 2 := by
    simp [Real.cos_pi_div_six]
  have hsin : Real.sin (((1 : ℤ) : ℝ) * Real.pi / 6) = 1 / 2 := by simp [Real.sin_pi_div_six]
  have hd : deltaPow 1 x = x := by by_cases hx : x = 0 <;> simp [deltaPow, hx]
  ext i j; dsimp only [exampleESeq, exampleE]; rw [hcos, hsin, hd]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Evaluation of $E(k)$ at $k = 0$ (Example 4.12). -/
theorem exampleESeq_zero (x : ℂ) :
    exampleESeq x 0 =
      !![2 - deltaPow 0 x, 2 - 2 * deltaPow 0 x, 1 - deltaPow 0 x;
         0, 1, 0;
         -2 + 2 * deltaPow 0 x, -4 + 4 * deltaPow 0 x, -1 + 2 * deltaPow 0 x] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exampleESeq]; ring

/-- $E_d = E(-1)$ (Example 4.12). -/
theorem exampleEd_eq_exampleESeq_neg_one (x : ℂ) : exampleEd x = exampleESeq x (-1) := by
  have harg : ((-1 : ℤ) : ℝ) * Real.pi / 6 = -(Real.pi / 6) := by push_cast; ring
  have hcos : Real.cos (((-1 : ℤ) : ℝ) * Real.pi / 6) = Real.sqrt 3 / 2 := by
    rw [harg, Real.cos_neg, Real.cos_pi_div_six]
  have hsin : Real.sin (((-1 : ℤ) : ℝ) * Real.pi / 6) = -(1 / 2) := by
    rw [harg, Real.sin_neg, Real.sin_pi_div_six]
  ext i j; dsimp only [exampleEd, exampleESeq]; rw [hcos, hsin]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem exampleE_mul_exampleESeq (x : ℂ) (k : ℤ) :
    exampleE x * exampleESeq x k = exampleESeq x (k + 1) := by
  have harg : ((k + 1 : ℤ) : ℝ) * Real.pi / 6 = (k : ℝ) * Real.pi / 6 + Real.pi / 6 := by
    push_cast; ring
  have hcos : Real.cos (((k + 1 : ℤ) : ℝ) * Real.pi / 6) =
      Real.cos ((k : ℝ) * Real.pi / 6) * (Real.sqrt 3 / 2) -
        Real.sin ((k : ℝ) * Real.pi / 6) * (1 / 2) := by
    rw [harg, Real.cos_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
  have hsin : Real.sin (((k + 1 : ℤ) : ℝ) * Real.pi / 6) =
      Real.sin ((k : ℝ) * Real.pi / 6) * (Real.sqrt 3 / 2) +
        Real.cos ((k : ℝ) * Real.pi / 6) * (1 / 2) := by
    rw [harg, Real.sin_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ext i j; dsimp only [exampleE, exampleESeq]
  rw [hcos, hsin, two_zpow_add (k + 1) 2, two_zpow_add (k + 1) 1, two_zpow_add k 2,
    two_zpow_add k 1, ← mul_deltaPow x k]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem exampleEd_mul_exampleESeq (x : ℂ) (k : ℤ) :
    exampleEd x * exampleESeq x k = exampleESeq x (k - 1) := by
  have harg : ((k - 1 : ℤ) : ℝ) * Real.pi / 6 = (k : ℝ) * Real.pi / 6 - Real.pi / 6 := by
    push_cast; ring
  have hcos : Real.cos (((k - 1 : ℤ) : ℝ) * Real.pi / 6) =
      Real.cos ((k : ℝ) * Real.pi / 6) * (Real.sqrt 3 / 2) +
        Real.sin ((k : ℝ) * Real.pi / 6) * (1 / 2) := by
    rw [harg, Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
  have hsin : Real.sin (((k - 1 : ℤ) : ℝ) * Real.pi / 6) =
      Real.sin ((k : ℝ) * Real.pi / 6) * (Real.sqrt 3 / 2) -
        Real.cos ((k : ℝ) * Real.pi / 6) * (1 / 2) := by
    rw [harg, Real.sin_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
  have h2m1 : (2 : ℂ) ^ (k - 1) = (2 : ℂ) ^ k * (1 / 2) := by
    rw [zpow_sub_one₀ (by norm_num)]; norm_num
  ext i j; dsimp only [exampleEd, exampleESeq]
  rw [hcos, hsin, two_zpow_add (k - 1) 2, two_zpow_add (k - 1) 1, h2m1, two_zpow_add k 2,
    two_zpow_add k 1, ← deltaPow_neg_one_mul x k]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- For every $x \in \mathbb{C}$ and $k \ge 1$, $E^k = E(k)$ (Example 4.12). -/
theorem exampleE_pow_eq (x : ℂ) (k : ℕ) (hk : 1 ≤ k) : exampleE x ^ k = exampleESeq x k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => simpa using (exampleESeq_one x).symm
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 by rfl, pow_succ', ih, exampleE_mul_exampleESeq]
    push_cast; rfl

private theorem exampleE_isDrazinInverseOf_exampleEd (x : ℂ) :
    IsDrazinInverseOf (exampleE x) (exampleEd x) 1 := by
  have hEEd : exampleE x * exampleEd x = exampleESeq x 0 := by
    rw [exampleEd_eq_exampleESeq_neg_one, exampleE_mul_exampleESeq]; norm_num
  have hEdE : exampleEd x * exampleE x = exampleESeq x 0 := by
    rw [← exampleESeq_one x, exampleEd_mul_exampleESeq]; norm_num
  rw [isDrazinInverseOf_iff]
  refine ⟨by change exampleE x * exampleEd x = exampleEd x * exampleE x; rw [hEEd, hEdE],
    by rw [mul_assoc, hEEd, exampleEd_mul_exampleESeq, exampleEd_eq_exampleESeq_neg_one]; norm_num,
    by rw [pow_one, mul_assoc, hEdE, exampleE_mul_exampleESeq, zero_add, exampleESeq_one]⟩

/-- The matrix $E$ of Example 4.12 is nonsingular if and only if $x \ne 0$. -/
theorem exampleE_isUnit_iff (x : ℂ) : IsUnit (exampleE x) ↔ x ≠ 0 := by
  rw [← (exampleE_isDrazinInverseOf_exampleEd x).one_sub_mul_eq_zero_iff_isUnit,
    show exampleE x * exampleEd x = exampleESeq x 0 by
      rw [exampleEd_eq_exampleESeq_neg_one, exampleE_mul_exampleESeq]; norm_num, sub_eq_zero]
  refine ⟨fun h hx ↦ ?_, fun hx ↦ ?_⟩
  · have h00 := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) h
    simp [exampleESeq, hx] at h00
  · ext i j; fin_cases i <;> fin_cases j <;> simp [exampleESeq, deltaPow, hx] <;> norm_num

/-- The Drazin inverse of `exampleE x` is `exampleEd x` (Example 4.12). -/
theorem exampleE_drazinInverse (x : ℂ) : drazinInverse (exampleE x) = exampleEd x :=
  (exampleE_isDrazinInverseOf_exampleEd x).eq_drazinInverse.symm

/-- The corrected sequence matrix for $E_d^k$ coincides with $E(-k)$ for all $k \in \mathbb{N}$. -/
theorem exampleEdSeqCorrected_eq_exampleESeq (x : ℂ) (k : ℕ) :
    exampleEdSeqCorrected x k = exampleESeq x (-(k : ℤ)) := by
  have harg : ((-(k : ℤ) : ℤ) : ℝ) * Real.pi / 6 = -((k : ℝ) * Real.pi / 6) := by push_cast; ring
  have hcos : Real.cos (((-(k : ℤ) : ℤ) : ℝ) * Real.pi / 6) = Real.cos ((k : ℝ) * Real.pi / 6) :=
    by rw [harg, Real.cos_neg]
  have hsin : Real.sin (((-(k : ℤ) : ℤ) : ℝ) * Real.pi / 6) =
      -Real.sin ((k : ℝ) * Real.pi / 6) := by rw [harg, Real.sin_neg]
  ext i j; dsimp only [exampleEdSeqCorrected, exampleESeq]; rw [hcos, hsin]
  fin_cases i <;> fin_cases j <;> simp; ring

/-- For every $x \in \mathbb{C}$ and $k \ge 1$, $E_d^k$ equals `exampleEdSeqCorrected x k`
(Example 4.12). -/
theorem exampleE_drazinInverse_pow_eq_corrected (x : ℂ) (k : ℕ) (hk : 1 ≤ k) :
    (drazinInverse (exampleE x)) ^ k = exampleEdSeqCorrected x k := by
  rw [exampleE_drazinInverse, exampleEdSeqCorrected_eq_exampleESeq]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => simpa using exampleEd_eq_exampleESeq_neg_one x
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 by rfl, pow_succ', ih, exampleEd_mul_exampleESeq]; congr 1

/-- **Discrepancy counterexample for Example 4.12 (`main.tex:616`)**: at $k = 1$, the printed
$(3, 2)$ entry $a_{32}(1)$ differs from $(E_d)_{3, 2}$ by $5 / 2 \ne 0$ ($\forall x$). -/
theorem exampleE_printed_a32_ne_drazinInverse (x : ℂ) :
    exampleEdSeqPrinted x 1 2 1 ≠ drazinInverse (exampleE x) 2 1 := by
  rw [exampleE_drazinInverse]
  have hdiff : exampleEdSeqPrinted x 1 2 1 - exampleEd x 2 1 = (5 / 2 : ℂ) := by
    have hcos : Real.cos (((1 : ℕ) : ℝ) * Real.pi / 6) = Real.sqrt 3 / 2 := by
      simp [Real.cos_pi_div_six]
    have hsin : Real.sin (((1 : ℕ) : ℝ) * Real.pi / 6) = 1 / 2 := by simp [Real.sin_pi_div_six]
    dsimp only [exampleEdSeqPrinted, exampleEd]; rw [hcos, hsin]; simp; ring
  intro heq; rw [heq, sub_self] at hdiff; norm_num at hdiff

/-- The eigenvalue $2 e^{\pi \mathrm{i} / 6} = \sqrt{3} + \mathrm{i}$ of `exampleE x`. -/
noncomputable def exampleE_rootPos : ℂ := (Real.sqrt 3 : ℝ) + Complex.I

/-- The eigenvalue $2 e^{-\pi \mathrm{i} / 6} = \sqrt{3} - \mathrm{i}$ of `exampleE x`. -/
noncomputable def exampleE_rootNeg : ℂ := (Real.sqrt 3 : ℝ) - Complex.I

/-- The quadratic factor $X^2 - 2\sqrt{3}\,X + 4$ of the characteristic polynomial of
`exampleE x` (Example 4.12, `main.tex:621`). -/
noncomputable def exampleE_quadPoly : ℂ[X] :=
  X ^ 2 - C (2 * ((Real.sqrt 3 : ℝ) : ℂ)) * X + C 4

private theorem sqrt3_sq_complex : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

/-- Factorization $X^2 - 2\sqrt{3}\,X + 4 = (X - (\sqrt{3} + \mathrm{i}))(X - (\sqrt{3} -
\mathrm{i}))$. -/
theorem exampleE_quadPoly_eq_mul :
    exampleE_quadPoly = (X - C exampleE_rootPos) * (X - C exampleE_rootNeg) := by
  have hprod : exampleE_rootPos * exampleE_rootNeg = 4 := by
    dsimp only [exampleE_rootPos, exampleE_rootNeg]
    linear_combination sqrt3_sq_complex - Complex.I_sq
  have hsum : exampleE_rootPos + exampleE_rootNeg = 2 * ((Real.sqrt 3 : ℝ) : ℂ) := by
    dsimp only [exampleE_rootPos, exampleE_rootNeg]; ring
  rw [exampleE_quadPoly, ← hsum, ← hprod, map_add, map_mul]; ring

private theorem exampleE_sq (x : ℂ) :
    exampleE x ^ 2 =
      !![4 - 20 * ((Real.sqrt 3 : ℝ) : ℂ) - x ^ 2,
         4 - 46 * ((Real.sqrt 3 : ℝ) : ℂ) - 2 * x ^ 2,
         2 - 10 * ((Real.sqrt 3 : ℝ) : ℂ) - x ^ 2;
         8 * ((Real.sqrt 3 : ℝ) : ℂ),
         2 + 18 * ((Real.sqrt 3 : ℝ) : ℂ),
         4 * ((Real.sqrt 3 : ℝ) : ℂ);
         -4 + 4 * ((Real.sqrt 3 : ℝ) : ℂ) + 2 * x ^ 2,
         -8 + 10 * ((Real.sqrt 3 : ℝ) : ℂ) + 4 * x ^ 2,
         -2 + 2 * ((Real.sqrt 3 : ℝ) : ℂ) + 2 * x ^ 2] := by
  have hr2 := sqrt3_sq_complex
  rw [pow_two]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [exampleE, Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, of_apply, cons_val', cons_val, cons_val_zero, cons_val_one,
      cons_val_fin_one] <;>
    first
    | ring1
    | (ring_nf; rw [hr2]; ring)

/-- Evaluation of $X^2 - 2\sqrt{3}\,X + 4$ at `exampleE x`: vanishes iff
$x \in \{\sqrt{3} + \mathrm{i}, \sqrt{3} - \mathrm{i}\}$. -/
theorem exampleE_aeval_quadPoly (x : ℂ) :
    aeval (exampleE x) exampleE_quadPoly =
      (x ^ 2 - 2 * ((Real.sqrt 3 : ℝ) : ℂ) * x + 4) •
        !![-1, -2, -1; 0, 0, 0; 2, 4, 2] := by
  have hone : (1 : Matrix (Fin 3) (Fin 3) ℂ) = !![1, 0, 0; 0, 1, 0; 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [exampleE_quadPoly, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, aeval_C,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    exampleE_sq, hone]
  have hr2 := sqrt3_sq_complex
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [exampleE, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, of_apply, cons_val', cons_val,
      cons_val_zero, cons_val_one, cons_val_fin_one] <;>
    first
    | ring1
    | (ring_nf; rw [hr2]; ring)

/-- For every $x \in \mathbb{C}$, the cubic polynomial $(X - x)(X^2 - 2\sqrt{3}\,X + 4)$
annihilates `exampleE x`. -/
theorem exampleE_aeval_cubic (x : ℂ) :
    aeval (exampleE x) ((X - C x) * exampleE_quadPoly) = 0 := by
  rw [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    exampleE_aeval_quadPoly, mul_smul_comm]
  have hmul : (exampleE x - x • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
      !![-1, -2, -1; 0, 0, 0; 2, 4, 2] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [exampleE, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  rw [hmul, smul_zero]

/-- **Example 4.12 (`main.tex:619-622`, generic case)**: whenever
$x \notin \{\sqrt{3} + \mathrm{i}, \sqrt{3} - \mathrm{i}\}$, the minimal polynomial of `exampleE x`
is $(X - x)(X^2 - 2\sqrt{3}\,X + 4)$. -/
theorem exampleE_minpoly_of_ne (x : ℂ) (hx1 : x ≠ exampleE_rootPos)
    (hx2 : x ≠ exampleE_rootNeg) :
    minpoly ℂ (exampleE x) = (X - C x) * exampleE_quadPoly := by
  let P : ℂ[X] := (X - C x) * exampleE_quadPoly
  have hquad_monic : exampleE_quadPoly.Monic := by
    rw [exampleE_quadPoly_eq_mul]; exact (monic_X_sub_C _).mul (monic_X_sub_C _)
  have hquad_deg : exampleE_quadPoly.degree = 2 := by
    rw [exampleE_quadPoly_eq_mul, degree_mul, degree_X_sub_C, degree_X_sub_C]; norm_num
  have hP_monic : P.Monic := (monic_X_sub_C x).mul hquad_monic
  have hP_deg : P.degree = 3 := by
    rw [show P = (X - C x) * exampleE_quadPoly by rfl, degree_mul, degree_X_sub_C, hquad_deg]
    norm_num
  have hqeval_ne : x ^ 2 - 2 * ((Real.sqrt 3 : ℝ) : ℂ) * x + 4 ≠ 0 := by
    have hfac : x ^ 2 - 2 * ((Real.sqrt 3 : ℝ) : ℂ) * x + 4 =
        (x - exampleE_rootPos) * (x - exampleE_rootNeg) := by
      dsimp only [exampleE_rootPos, exampleE_rootNeg]
      linear_combination -(sqrt3_sq_complex - Complex.I_sq)
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hx1) (sub_ne_zero.mpr hx2)
  symm; refine minpoly.unique' ℂ (exampleE x) hP_monic (exampleE_aeval_cubic x) fun q hqdeg ↦ ?_
  by_cases hq0 : q = 0
  · exact Or.inl hq0
  · right; intro hqann
    rw [hP_deg, degree_eq_natDegree hq0] at hqdeg
    have hq_lt : q.natDegree < 3 := by exact_mod_cast hqdeg
    have hq_eq : q = C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
      ext n; by_cases hn : n < 3
      · interval_cases n <;> simp
      · simp [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n), coeff_X, coeff_C,
          show n ≠ 0 by omega, show 1 ≠ n by omega, show n ≠ 2 by omega]
    rw [hq_eq] at hqann
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, exampleE_sq] at hqann
    have he := fun i j ↦ congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M i j) hqann
    have h10 := he 1 0; have h11 := he 1 1; have h00 := he 0 0
    simp only [exampleE, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0), smul_eq_mul, mul_zero, mul_one,
      add_zero, Matrix.zero_apply] at h10 h11 h00
    have hc1 : q.coeff 1 = -2 * ((Real.sqrt 3 : ℝ) : ℂ) * q.coeff 2 := by
      linear_combination (1 / 4 : ℂ) * h10
    have hc0 : q.coeff 0 = 4 * q.coeff 2 := by
      have hr2 := sqrt3_sq_complex
      linear_combination h11 - (((Real.sqrt 3 : ℝ) : ℂ) + 9) * hc1 + 2 * q.coeff 2 * hr2
    have hc2_mul : q.coeff 2 * (x ^ 2 - 2 * ((Real.sqrt 3 : ℝ) : ℂ) * x + 4) = 0 := by
      have hr2 := sqrt3_sq_complex
      linear_combination -h00 + (2 * ((Real.sqrt 3 : ℝ) : ℂ) - x - 10) * hc1 + hc0 -
        4 * q.coeff 2 * hr2
    have hc2 : q.coeff 2 = 0 := (mul_eq_zero.mp hc2_mul).resolve_right hqeval_ne
    rw [hc2, mul_zero] at hc1 hc0
    apply hq0; rw [hq_eq, hc2, hc1, hc0]; simp

/-- **Example 4.12 (`main.tex:619-622`, special-root reduction)**: when
$x \in \{\sqrt{3} + \mathrm{i}, \sqrt{3} - \mathrm{i}\}$, `exampleE x` remains diagonalizable with
only two distinct eigenvalues, so its minimal polynomial drops to the quadratic
$X^2 - 2\sqrt{3}\,X + 4$ (strictly dividing the degree-3 polynomial printed at `main.tex:621`). -/
theorem exampleE_minpoly_of_eq_root {x : ℂ}
    (hx : x = exampleE_rootPos ∨ x = exampleE_rootNeg) :
    minpoly ℂ (exampleE x) = exampleE_quadPoly := by
  have hquad_monic : exampleE_quadPoly.Monic := by
    rw [exampleE_quadPoly_eq_mul]; exact (monic_X_sub_C _).mul (monic_X_sub_C _)
  have hquad_deg : exampleE_quadPoly.degree = 2 := by
    rw [exampleE_quadPoly_eq_mul, degree_mul, degree_X_sub_C, degree_X_sub_C]; norm_num
  have hquad_zero : x ^ 2 - 2 * ((Real.sqrt 3 : ℝ) : ℂ) * x + 4 = 0 := by
    have hfac : x ^ 2 - 2 * ((Real.sqrt 3 : ℝ) : ℂ) * x + 4 =
        (x - exampleE_rootPos) * (x - exampleE_rootNeg) := by
      dsimp only [exampleE_rootPos, exampleE_rootNeg]
      linear_combination -(sqrt3_sq_complex - Complex.I_sq)
    rw [hfac]; rcases hx with rfl | rfl <;> simp
  have hann : aeval (exampleE x) exampleE_quadPoly = 0 := by
    rw [exampleE_aeval_quadPoly, hquad_zero, zero_smul]
  symm; refine minpoly.unique' ℂ (exampleE x) hquad_monic hann fun q hqdeg ↦ ?_
  by_cases hq0 : q = 0
  · exact Or.inl hq0
  · right; intro hqann
    rw [hquad_deg, degree_eq_natDegree hq0] at hqdeg
    have hq_lt : q.natDegree < 2 := by exact_mod_cast hqdeg
    have hq_lin : q = C (q.coeff 1) * X + C (q.coeff 0) := by
      ext n; rcases n with _ | _ | n
      · simp
      · simp
      · simp [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n + 2)]
    rw [hq_lin, map_add, map_mul, aeval_C, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul] at hqann
    have h10 := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 0) hqann
    have h11 := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 1) hqann
    simp only [exampleE, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0), smul_eq_mul, mul_zero, mul_one,
      add_zero, Matrix.zero_apply] at h10 h11
    have hc1 : q.coeff 1 = 0 := by linear_combination (1 / 4 : ℂ) * h10
    have hc0 : q.coeff 0 = 0 := by linear_combination h11 - (((Real.sqrt 3 : ℝ) : ℂ) + 9) * hc1
    apply hq0; rw [hq_lin, hc1, hc0]; simp

/-- **Discrepancy counterexample for Example 4.12 (`main.tex:621`)**: the printed degree-3 RHS
$(X - x)(X^2 - 2\sqrt{3}\,X + 4)$ is not the minimal polynomial of `exampleE x` when
$x = \sqrt{3} + \mathrm{i}$ (nor when $x = \sqrt{3} - \mathrm{i}$), since its degree is $3$ while
the true minimal polynomial has degree $2$. -/
theorem exampleE_printed_minpoly_rhs_ne_of_rootPos :
    minpoly ℂ (exampleE exampleE_rootPos) ≠ (X - C exampleE_rootPos) * exampleE_quadPoly := by
  rw [exampleE_minpoly_of_eq_root (Or.inl rfl)]
  intro h
  have hdeg := congrArg Polynomial.degree h
  have hqd : exampleE_quadPoly.degree = 2 := by
    rw [exampleE_quadPoly_eq_mul, degree_mul, degree_X_sub_C, degree_X_sub_C]; norm_num
  rw [degree_mul, degree_X_sub_C, hqd] at hdeg
  norm_num at hdeg

/-- **Discrepancy counterexample for Example 4.12 (`main.tex:621`)**: the printed degree-5 LHS
$(X - x)(X - 2e^{\pi \mathrm{i}/6})^2(X - e^{-\pi \mathrm{i}/6})^2$ does not equal the printed
degree-3 RHS $(X - x)(X^2 - 2\sqrt{3}\,X + 4)$ for any $x \in \mathbb{C}$. -/
theorem exampleE_printed_minpoly_lhs_ne_rhs (x : ℂ) :
    (X - C x) * (X - C exampleE_rootPos) ^ 2 * (X - C (exampleE_rootNeg / 2)) ^ 2 ≠
      (X - C x) * exampleE_quadPoly := by
  intro h
  have hdeg := congrArg Polynomial.degree h
  have hqd : exampleE_quadPoly.degree = 2 := by
    rw [exampleE_quadPoly_eq_mul, degree_mul, degree_X_sub_C, degree_X_sub_C]; norm_num
  rw [degree_mul, degree_mul, degree_pow, degree_pow, degree_mul, degree_X_sub_C, degree_X_sub_C,
    degree_X_sub_C, hqd] at hdeg
  norm_num at hdeg

end Example4_12

/-! ### Remark 4.9 Counterexample (`main.tex:504`) -/

section Remark49Counterexample

/-- Explicit $3 \times 3$ unipotent Jordan block $J_3(1) = I_3 + N_3$ over $\mathbb{Q}$ used to
refute the printed $j!\, S(j, i)$ factor in Remark 4.9 (`main.tex:504`). -/
def remark49CounterMat : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 1, 0; 0, 1, 1; 0, 0, 1]

private theorem remark49CounterMat_pow (k : ℕ) :
    remark49CounterMat ^ k =
      !![1, (k : ℚ), ((k.choose 2 : ℕ) : ℚ); 0, 1, (k : ℚ); 0, 0, 1] := by
  induction k with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [remark49CounterMat, Matrix.mul_apply, Fin.sum_univ_three, Nat.choose_succ_succ] <;>
      ring

private theorem remark49CounterMat_minpoly :
    minpoly ℚ remark49CounterMat = (X - C 1) ^ 3 := by
  let P : ℚ[X] := (X - C 1) ^ 3
  have hP_monic : P.Monic := monic_X_sub_C 1 |>.pow 3
  have hP_deg : P.degree = 3 := by
    rw [show P = (X - C 1) ^ 3 by rfl, degree_pow, degree_X_sub_C]; norm_num
  have hsub : remark49CounterMat - (1 : Matrix (Fin 3) (Fin 3) ℚ) =
      !![0, 1, 0; 0, 0, 1; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [remark49CounterMat]
  have hP_ann : aeval remark49CounterMat P = 0 := by
    rw [show P = (X - C 1) ^ 3 by rfl, map_pow, map_sub, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, one_smul, hsub]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  symm; refine minpoly.unique' ℚ remark49CounterMat hP_monic hP_ann fun q hqdeg ↦ ?_
  by_cases hq0 : q = 0
  · exact Or.inl hq0
  · right; intro hqann
    rw [hP_deg, degree_eq_natDegree hq0] at hqdeg
    have hq_lt : q.natDegree < 3 := by exact_mod_cast hqdeg
    have hq_eq : q = C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
      ext n; by_cases hn : n < 3
      · interval_cases n <;> simp
      · simp [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n), coeff_X, coeff_C,
          show n ≠ 0 by omega, show 1 ≠ n by omega, show n ≠ 2 by omega]
    rw [hq_eq] at hqann
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, remark49CounterMat_pow 2] at hqann
    have he := fun i j ↦ congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M i j) hqann
    have h02 := he 0 2; have h01 := he 0 1; have h00 := he 0 0
    norm_num [remark49CounterMat] at h02 h01 h00
    apply hq0; rw [hq_eq, show q.coeff 2 = 0 by linarith, show q.coeff 1 = 0 by linarith,
      show q.coeff 0 = 0 by linarith]; simp

private theorem remark49CounterMat_minpoly_splits : (minpoly ℚ remark49CounterMat).Splits := by
  rw [remark49CounterMat_minpoly]; exact Polynomial.Splits.X_sub_C 1 |>.pow 3

private theorem remark49CounterMat_pcf_aux :
    matrixPCfCoeff remark49CounterMat 0 0 = !![1, 0, 0; 0, 1, 0; 0, 0, 1] ∧
      matrixPCfCoeff remark49CounterMat 1 0 = !![0, 1, 0; 0, 0, 1; 0, 0, 0] ∧
      matrixPCfCoeff remark49CounterMat 2 0 = !![0, 0, 1; 0, 0, 0; 0, 0, 0] ∧
      maxNonzeroMultPred remark49CounterMat = 2 := by
  let W : ℕ → ℕ → Matrix (Fin 3) (Fin 3) ℚ := fun i k ↦
    if i = 0 then !![1, 0, 0; 0, 1, 0; 0, 0, 1]
    else if i = 1 then !![0, 1, 0; 0, 0, 1; 0, 0, 0]
    else if i = 2 then !![0, 0, 1; 0, 0, 0; 0, 0, 0]
    else 0
  have hV : IsMatrixNonGeomSeq (0 : ℕ → Matrix (Fin 3) (Fin 3) ℚ) := by
    rw [isMatrixNonGeomSeq_iff]; intro r c; exact Submodule.zero_mem _
  have hW : ∀ j ∈ Finset.range 3, IsMatrixGeomSeq (W j) := fun j _ ↦ by
    rw [isMatrixGeomSeq_iff]; intro r c
    have hconst : ∀ c₀ : ℚ, (fun _ : ℕ ↦ c₀) ∈ geomSubspace ℚ := fun c₀ ↦ by
      have hfun : (fun _ : ℕ ↦ c₀) = c₀ • geomSeq (1 : ℚ) := by ext k; simp
      rw [hfun, geomSubspace_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_nonzeroGeomSet_iff.mpr
        ⟨1, one_ne_zero, rfl⟩))
    dsimp [W]
    split_ifs <;> fin_cases r <;> fin_cases c <;>
      first | exact hconst 1 | exact hconst 0
  have hdecomp : matrixPowerSeq remark49CounterMat =
      fun k ↦ (0 : ℕ → Matrix (Fin 3) (Fin 3) ℚ) k +
        ∑ j ∈ Finset.range 3, binomSeq ℚ j k • W j k := by
    ext k r c
    rw [matrixPowerSeq_apply, Pi.zero_apply, zero_add, remark49CounterMat_pow]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, binomSeq_apply]
    fin_cases r <;> fin_cases c <;> simp [W]
  have hcoeff := matrixPCfCoeff_eq_of_decomp remark49CounterMat_minpoly_splits hV hW hdecomp
  have hroots : minpolyRoots remark49CounterMat = {1} := by
    ext μ; simp only [mem_minpolyRoots_iff, remark49CounterMat_minpoly,
      Polynomial.mem_roots (remark49CounterMat_minpoly ▸ minpoly_ne_zero _), Polynomial.IsRoot,
      eval_pow, eval_sub, eval_X, eval_C, pow_eq_zero_iff (by omega : 3 ≠ 0),
      Finset.mem_singleton, sub_eq_zero]
  have hnz : nonzeroSpectrum remark49CounterMat = {1} := by
    ext μ
    simp only [mem_nonzeroSpectrum_iff, hroots, Finset.mem_singleton, and_iff_right_iff_imp]
    rintro rfl; exact one_ne_zero
  have hrm : rootMult remark49CounterMat 1 = 3 := by
    rw [rootMult_def, remark49CounterMat_minpoly, rootMultiplicity_X_sub_C_pow]
  have hmax : maxNonzeroMultPred remark49CounterMat = 2 := by
    rw [maxNonzeroMultPred_def, hnz, Finset.sup_singleton, hrm]
  refine ⟨?_, ?_, ?_, hmax⟩
  · have h0 := congrFun (hcoeff 0) 0; dsimp [W] at h0; exact h0.symm
  · have h1 := congrFun (hcoeff 1) 0; dsimp [W] at h1; exact h1.symm
  · have h2 := congrFun (hcoeff 2) 0; dsimp [W] at h2; exact h2.symm

/-- **Discrepancy counterexample for Remark 4.9 (`main.tex:504`)**: for $A = J_3(1)$ ($m = 2$) at
index $i = 1$ and $k = 0$, the printed formula $\sum_{j=0}^2 j!\, S(j, 1)\, \mathcal{A}'_j$
evaluates at entry $(0, 2)$ to $\frac{1}{2}$ (because $S(0,1)=0$, $1!\,S(1,1)\,(-\frac{1}{2}) +
2!\,S(2,1)\,\frac{1}{2} = -\frac{1}{2} + 1 = \frac{1}{2}$), whereas $\mathcal{A}_1(0)_{0,2} =
0$. -/
theorem remark49_printed_inverse_ne_matrixPCfCoeff :
    (∑ j ∈ Finset.range (maxNonzeroMultPred remark49CounterMat + 1),
        ((j.factorial : ℚ) * (Nat.stirlingSecond j 1 : ℚ)) •
          matrixGammaPCfCoeff remark49CounterMat j 0) ≠
      matrixPCfCoeff remark49CounterMat 1 0 := by
  obtain ⟨_, h1, h2, hmax⟩ := remark49CounterMat_pcf_aux
  have hG1 : matrixGammaPCfCoeff remark49CounterMat 1 0 =
      matrixPCfCoeff remark49CounterMat 1 0 -
        (1 / 2 : ℚ) • matrixPCfCoeff remark49CounterMat 2 0 := by
    rw [matrixGammaPCfCoeff_def, hmax, show Finset.Ico 1 (2 + 1) = {1, 2} by decide,
      Finset.sum_pair (by omega)]
    norm_num [Nat.stirlingFirst]
    ext r c; simp [sub_eq_add_neg]
  have hG2 : matrixGammaPCfCoeff remark49CounterMat 2 0 =
      (1 / 2 : ℚ) • matrixPCfCoeff remark49CounterMat 2 0 := by
    rw [matrixGammaPCfCoeff_def, hmax, show Finset.Ico 2 (2 + 1) = {2} by decide,
      Finset.sum_singleton]
    norm_num [Nat.stirlingFirst]
  intro heq
  have h02 := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M 0 2) heq
  rw [hmax, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h02
  simp only [Nat.stirlingSecond_zero_succ, Nat.stirlingSecond_self, Nat.cast_zero, Nat.cast_one,
    mul_zero, zero_smul, zero_add, Nat.factorial_one, Nat.factorial_two, mul_one,
    show Nat.stirlingSecond 2 1 = 1 by decide] at h02
  rw [hG1, hG2, h1, h2] at h02
  norm_num [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] at h02

end Remark49Counterexample

end Papers.arxiv_2007_10199

end
