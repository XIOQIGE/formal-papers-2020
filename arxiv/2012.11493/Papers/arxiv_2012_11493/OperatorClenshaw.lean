module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Snowball, Sheehan Olver, "Sparse
   spectral methods for partial differential equations on spherical caps", arXiv:2012.11493,
   https://arxiv.org/abs/2012.11493. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11493.ClenshawAlgorithm
public import Papers.arxiv_2012_11493.DifferentialOperators
public import Papers.arxiv_2012_11493.Quadrature

import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operator Matrix Quadrature (§4.5) and Finite-Matrix Operator Clenshaw (§4.6)

Formalizes Sections 4.5 and 4.6 of Snowball & Olver (`arXiv:2012.11493`):

1. **Section 4.5 (`\label{subsection:Computation-operatormatrices}`)**: Exact 1D Gaussian
   quadrature representation of `omegaR`, `innerR`, and all seven operator coupling coefficients
   from Definitions 5 and 6 (`dPhiCoeff`, `wPhiCoeff`, `laplaceCoeff`, `weightedLaplaceCoeff`,
   `laplaceW1Coeff`, `convertCoeff`, `weightedConvertCoeff`).
2. **Section 4.6 (`\label{subsection:operatorclenshaw}`)**: Finite-degree truncated transposed
   Jacobi matrices $X = (J_x^{(a)})^\top$, $Y = (J_y^{(a)})^\top$, $Z = (J_z^{(a)})^\top$ plugged
   into `opClenshawEval` (`opClenshawMat`), together with exact polynomial multiplication action,
   banded-block-banded sparsity `(N, N)` and `(3 * N, 3 * N)`, and Fourier-mode reordering
   (`ModeIdx`, `padModeVec`, `opVarCoeffMulVec`).

## Source correspondence

`spherical-caps.tex` (`arXiv:2012.11493`):
* Section 4.5 (lines 1055–1058): `omegaR_even_eq_quadSum`, `innerR_even_eq_quadSum`, and
  `*_eq_quadSum`.
* Section 4.6 (lines 1060–1075): `TruncIdx`, `truncJacXT`, `truncJacYT`, `truncJacZT`,
  `opClenshawMat`, `opClenshawMat_action`, `opClenshawMat_sparsity`, and `opVarCoeffMulVec`.

-/

@[expose] public section

open Finset MeasureTheory Polynomial Set
open scoped Matrix Polynomial Real

namespace Papers.arxiv_2012_11493

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "Rp(" α ", " a ", " k ")" => polyR α a ((2 * k : ℕ) : ℝ)

/-! ### Section 4.5: Computing 1D inner products and operator entries via 1D quadrature -/

private lemma natDeg_Rp {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (k n : ℕ) :
    (Rp(α, a, k) n).natDegree = n := natDegree_polyR hα0 hα1 ha (Nat.cast_nonneg _) n

/-- Exact $M_1$-point 1D Gaussian quadrature formula for $\omega_R^{(a, 2k)}$ when $k < M_1$. -/
theorem omegaR_even_eq_quadSum {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M₁ k : ℕ} (hk : k < M₁) :
    omegaR α a ((2 * k : ℕ) : ℝ) =
      ∑ j : Fin M₁, quadWeightT α a M₁ j * (1 - quadNodeT α a M₁ j ^ 2) ^ k := by
  have hM₁ : 1 ≤ M₁ := by omega
  let q : ℝ[X] := (1 - X ^ 2) ^ k
  have hdeg : q.natDegree ≤ 2 * M₁ - 1 := by
    have hq : q.natDegree ≤ 2 * k := by
      refine (natDegree_pow_le).trans ?_
      have h1 : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
      nlinarith
    omega
  have hcongr : EqOn (weightR α a ((2 * k : ℕ) : ℝ))
      (fun z ↦ q.eval z * weightR α a 0 z) (uIcc α 1) := fun z hz ↦ by
    rw [uIcc_of_le hα1.le] at hz
    rw [weightR_eq_pow_nat_even k (by linarith [hz.1]) hz.2]
    dsimp only
    rw [weightR_def, Real.rpow_zero, mul_one]
    simp only [q, eval_pow, eval_sub, eval_one, eval_X]; ring
  rw [omegaR_def, intervalIntegral.integral_congr hcongr,
    integral_eval_mul_weightR_eq_sum_quadWeightT hα0 hα1 ha hM₁ hdeg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [q]

/-- Exact $M_1$-point 1D Gaussian quadrature formula for
$\langle p, q \rangle_{w_R^{(a, 2k)}}$ when $\deg p + \deg q + 2k \le 2 M_1 - 1$. -/
theorem innerR_even_eq_quadSum {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M₁ k : ℕ} (hM₁ : 1 ≤ M₁) {p q : ℝ[X]}
    (hdeg : p.natDegree + q.natDegree + 2 * k ≤ 2 * M₁ - 1) :
    innerR α a ((2 * k : ℕ) : ℝ) p q =
      (∑ j : Fin M₁, quadWeightT α a M₁ j * (1 - quadNodeT α a M₁ j ^ 2) ^ k)⁻¹ *
        ∑ j : Fin M₁, quadWeightT α a M₁ j *
          (p.eval (quadNodeT α a M₁ j) * q.eval (quadNodeT α a M₁ j) *
            (1 - quadNodeT α a M₁ j ^ 2) ^ k) := by
  have hk : k < M₁ := by omega
  let r : ℝ[X] := p * q * (1 - X ^ 2) ^ k
  have hr_deg : r.natDegree ≤ 2 * M₁ - 1 := by
    have h1 : (p * q).natDegree ≤ p.natDegree + q.natDegree := natDegree_mul_le
    have h2 : ((1 - X ^ 2 : ℝ[X]) ^ k).natDegree ≤ 2 * k := by
      refine (natDegree_pow_le).trans ?_
      have hsub : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
      nlinarith
    exact (natDegree_mul_le.trans (add_le_add h1 h2)).trans hdeg
  have hcongr : EqOn (fun z ↦ p.eval z * q.eval z * weightR α a ((2 * k : ℕ) : ℝ) z)
      (fun z ↦ r.eval z * weightR α a 0 z) (uIcc α 1) := fun z hz ↦ by
    rw [uIcc_of_le hα1.le] at hz
    dsimp only
    rw [weightR_eq_pow_nat_even k (by linarith [hz.1]) hz.2, weightR_def, Real.rpow_zero,
      mul_one]
    simp only [r, eval_mul, eval_pow, eval_sub, eval_one, eval_X]; ring
  rw [innerR_def, omegaR_even_eq_quadSum hα0 hα1 ha hk,
    intervalIntegral.integral_congr hcongr,
    integral_eval_mul_weightR_eq_sum_quadWeightT hα0 hα1 ha hM₁ hr_deg]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [r]

/-- 1D Gaussian quadrature formula for the entries of $D_\varphi^{(a)}$. -/
theorem dPhiCoeff_eq_quadSum {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M₁ k j l : ℕ} (hM₁ : 1 ≤ M₁) (hdeg : l + j + 2 * k + 1 ≤ 2 * M₁ - 1) :
    dPhiCoeff α a k j l =
      (∑ r : Fin M₁, quadWeightT α (a + 1) M₁ r * (1 - quadNodeT α (a + 1) M₁ r ^ 2) ^ k)⁻¹ *
        ∑ r : Fin M₁, quadWeightT α (a + 1) M₁ r *
          ((dPhiPoly k (Rp(α, a, k) l)).eval (quadNodeT α (a + 1) M₁ r) *
            (Rp(α, a + 1, k) j).eval (quadNodeT α (a + 1) M₁ r) *
            (1 - quadNodeT α (a + 1) M₁ r ^ 2) ^ k) := by
  refine innerR_even_eq_quadSum hα0 hα1 (by linarith) hM₁ ?_
  have hd1 := natDegree_dPhiPoly_le k (Rp(α, a, k) l)
  rw [natDeg_Rp hα0 hα1 ha k l] at hd1
  rw [natDeg_Rp hα0 hα1 (by linarith) k j]
  omega

/-- 1D Gaussian quadrature formula for the entries of $W_\varphi^{(a)}$ ($a \ge 1$). -/
theorem wPhiCoeff_eq_quadSum {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) {a M₁ k j l : ℕ}
    (ha : 1 ≤ a) (hM₁ : 1 ≤ M₁) (hdeg : l + j + 2 * k + 2 ≤ 2 * M₁ - 1) :
    wPhiCoeff α a k j l =
      (∑ r : Fin M₁,
          quadWeightT α ((a - 1 : ℕ) : ℝ) M₁ r *
            (1 - quadNodeT α ((a - 1 : ℕ) : ℝ) M₁ r ^ 2) ^ k)⁻¹ *
        ∑ r : Fin M₁, quadWeightT α ((a - 1 : ℕ) : ℝ) M₁ r *
          ((wPhiPoly α a k (Rp(α, (a : ℝ), k) l)).eval (quadNodeT α ((a - 1 : ℕ) : ℝ) M₁ r) *
            (Rp(α, ((a - 1 : ℕ) : ℝ), k) j).eval (quadNodeT α ((a - 1 : ℕ) : ℝ) M₁ r) *
            (1 - quadNodeT α ((a - 1 : ℕ) : ℝ) M₁ r ^ 2) ^ k) := by
  refine innerR_even_eq_quadSum hα0 hα1 (Nat.cast_nonneg _) hM₁ ?_
  have hd1 := natDegree_wPhiPoly_le α ha k (Rp(α, (a : ℝ), k) l)
  rw [natDeg_Rp hα0 hα1 (Nat.cast_nonneg _) k l] at hd1
  rw [natDeg_Rp hα0 hα1 (Nat.cast_nonneg _) k j]
  omega

/-- 1D Gaussian quadrature formula for the entries of $\mathcal{L}^{(a)\to(a+\tilde a)}$. -/
theorem laplaceCoeff_eq_quadSum {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {aTilde M₁ k j l : ℕ} (hM₁ : 1 ≤ M₁) (hdeg : l + j + 2 * k ≤ 2 * M₁ - 1) :
    laplaceCoeff α a aTilde k j l =
      (∑ r : Fin M₁,
          quadWeightT α (a + (aTilde : ℝ)) M₁ r *
            (1 - quadNodeT α (a + (aTilde : ℝ)) M₁ r ^ 2) ^ k)⁻¹ *
        ∑ r : Fin M₁, quadWeightT α (a + (aTilde : ℝ)) M₁ r *
          ((sturmLiouvillePoly k (Rp(α, a, k) l)).eval (quadNodeT α (a + (aTilde : ℝ)) M₁ r) *
            (Rp(α, a + (aTilde : ℝ), k) j).eval (quadNodeT α (a + (aTilde : ℝ)) M₁ r) *
            (1 - quadNodeT α (a + (aTilde : ℝ)) M₁ r ^ 2) ^ k) := by
  refine innerR_even_eq_quadSum hα0 hα1 (by positivity) hM₁ ?_
  have hd1 := natDegree_sturmLiouvillePoly_le k (Rp(α, a, k) l)
  rw [natDeg_Rp hα0 hα1 ha k l] at hd1
  rw [natDeg_Rp hα0 hα1 (by positivity) k j]
  omega

/-- 1D Gaussian quadrature formula for the entries of $\mathcal{L}_W^{(a)\to(a-\tilde a)}$. -/
theorem weightedLaplaceCoeff_eq_quadSum {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {a aTilde M₁ k j l : ℕ} (haTilde : 2 ≤ aTilde) (hle : aTilde ≤ a) (hM₁ : 1 ≤ M₁)
    (hdeg : l + j + 2 * k + aTilde ≤ 2 * M₁ - 1) :
    weightedLaplaceCoeff α a aTilde k j l =
      (∑ r : Fin M₁,
          quadWeightT α ((a - aTilde : ℕ) : ℝ) M₁ r *
            (1 - quadNodeT α ((a - aTilde : ℕ) : ℝ) M₁ r ^ 2) ^ k)⁻¹ *
        ∑ r : Fin M₁, quadWeightT α ((a - aTilde : ℕ) : ℝ) M₁ r *
          ((weightedLaplacePoly α a aTilde k (Rp(α, (a : ℝ), k) l)).eval
              (quadNodeT α ((a - aTilde : ℕ) : ℝ) M₁ r) *
            (Rp(α, ((a - aTilde : ℕ) : ℝ), k) j).eval
              (quadNodeT α ((a - aTilde : ℕ) : ℝ) M₁ r) *
            (1 - quadNodeT α ((a - aTilde : ℕ) : ℝ) M₁ r ^ 2) ^ k) := by
  refine innerR_even_eq_quadSum hα0 hα1 (Nat.cast_nonneg _) hM₁ ?_
  have hd1 := natDegree_weightedLaplacePoly_le α haTilde hle k (Rp(α, (a : ℝ), k) l)
  rw [natDeg_Rp hα0 hα1 (Nat.cast_nonneg _) k l] at hd1
  rw [natDeg_Rp hα0 hα1 (Nat.cast_nonneg _) k j]
  omega

/-- 1D Gaussian quadrature formula for the entries of $\Delta_W^{(1)}$. -/
theorem laplaceW1Coeff_eq_quadSum {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {M₁ k j l : ℕ} (hM₁ : 1 ≤ M₁) (hdeg : l + j + 2 * k + 1 ≤ 2 * M₁ - 1) :
    laplaceW1Coeff α k j l =
      (∑ r : Fin M₁, quadWeightT α 1 M₁ r * (1 - quadNodeT α 1 M₁ r ^ 2) ^ k)⁻¹ *
        ∑ r : Fin M₁, quadWeightT α 1 M₁ r *
          ((sturmLiouvillePoly k ((X - C α) * Rp(α, 1, k) l)).eval (quadNodeT α 1 M₁ r) *
            (Rp(α, 1, k) j).eval (quadNodeT α 1 M₁ r) *
            (1 - quadNodeT α 1 M₁ r ^ 2) ^ k) := by
  refine innerR_even_eq_quadSum hα0 hα1 zero_le_one hM₁ ?_
  have hd1 := natDegree_sturmLiouvillePoly_le k ((X - C α) * Rp(α, 1, k) l)
  have hm := natDegree_mul_le (p := X - C α) (q := Rp(α, 1, k) l)
  rw [natDegree_X_sub_C, natDeg_Rp hα0 hα1 zero_le_one k l] at hm
  rw [natDeg_Rp hα0 hα1 zero_le_one k j]
  omega

/-- 1D Gaussian quadrature formula for the entries of $T^{(a)\to(a+\tilde a)}$. -/
theorem convertCoeff_eq_quadSum {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {aTilde M₁ k j l : ℕ} (hM₁ : 1 ≤ M₁) (hdeg : l + j + 2 * k ≤ 2 * M₁ - 1) :
    convertCoeff α a aTilde k j l =
      (∑ r : Fin M₁,
          quadWeightT α (a + (aTilde : ℝ)) M₁ r *
            (1 - quadNodeT α (a + (aTilde : ℝ)) M₁ r ^ 2) ^ k)⁻¹ *
        ∑ r : Fin M₁, quadWeightT α (a + (aTilde : ℝ)) M₁ r *
          ((Rp(α, a, k) l).eval (quadNodeT α (a + (aTilde : ℝ)) M₁ r) *
            (Rp(α, a + (aTilde : ℝ), k) j).eval (quadNodeT α (a + (aTilde : ℝ)) M₁ r) *
            (1 - quadNodeT α (a + (aTilde : ℝ)) M₁ r ^ 2) ^ k) := by
  refine innerR_even_eq_quadSum hα0 hα1 (by positivity) hM₁ ?_
  rw [natDeg_Rp hα0 hα1 ha k l, natDeg_Rp hα0 hα1 (by positivity) k j]
  omega

/-- 1D Gaussian quadrature formula for the entries of $T_W^{(a)\to(a-\tilde a)}$. -/
theorem weightedConvertCoeff_eq_quadSum {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {a aTilde M₁ k j l : ℕ} (_hle : aTilde ≤ a) (hM₁ : 1 ≤ M₁)
    (hdeg : l + j + 2 * k + aTilde ≤ 2 * M₁ - 1) :
    weightedConvertCoeff α a aTilde k j l =
      (∑ r : Fin M₁,
          quadWeightT α ((a - aTilde : ℕ) : ℝ) M₁ r *
            (1 - quadNodeT α ((a - aTilde : ℕ) : ℝ) M₁ r ^ 2) ^ k)⁻¹ *
        ∑ r : Fin M₁, quadWeightT α ((a - aTilde : ℕ) : ℝ) M₁ r *
          ((((X - C α) ^ aTilde * Rp(α, (a : ℝ), k) l).eval
              (quadNodeT α ((a - aTilde : ℕ) : ℝ) M₁ r)) *
            (Rp(α, ((a - aTilde : ℕ) : ℝ), k) j).eval
              (quadNodeT α ((a - aTilde : ℕ) : ℝ) M₁ r) *
            (1 - quadNodeT α ((a - aTilde : ℕ) : ℝ) M₁ r ^ 2) ^ k) := by
  refine innerR_even_eq_quadSum hα0 hα1 (Nat.cast_nonneg _) hM₁ ?_
  have hm := natDegree_mul_le (p := (X - C α) ^ aTilde) (q := Rp(α, (a : ℝ), k) l)
  rw [natDegree_pow, natDegree_X_sub_C, mul_one,
    natDeg_Rp hα0 hα1 (Nat.cast_nonneg _) k l] at hm
  rw [natDeg_Rp hα0 hα1 (Nat.cast_nonneg _) k j]
  omega

/-! ### Section 4.6: Finite-degree truncated Jacobi matrices and matrix operator Clenshaw -/

/-- Flattened degree-grouped index type up to total degree `M` (`(M + 1)^2` elements). -/
abbrev TruncIdx (M : ℕ) := Σ n : Fin (M + 1), Fin (2 * n.1 + 1)

/-- Finite matrix of size `(M + 1)^2 × (M + 1)^2` indexed by `TruncIdx M`. -/
abbrev TruncMat (M : ℕ) := Matrix (TruncIdx M) (TruncIdx M) ℝ

/-- Degree-`M` truncated Jacobi matrix $J_x^{(a)}$ in degree-grouped ordering. -/
noncomputable def truncJacX (α a : ℝ) (M : ℕ) : TruncMat M :=
  Matrix.of fun r c ↦ jacMatX α a r.1.1 c.1.1 r.2 c.2

/-- Degree-`M` truncated Jacobi matrix $J_y^{(a)}$ in degree-grouped ordering. -/
noncomputable def truncJacY (α a : ℝ) (M : ℕ) : TruncMat M :=
  Matrix.of fun r c ↦ jacMatY α a r.1.1 c.1.1 r.2 c.2

/-- Degree-`M` truncated Jacobi matrix $J_z^{(a)}$ in degree-grouped ordering. -/
noncomputable def truncJacZ (α a : ℝ) (M : ℕ) : TruncMat M :=
  Matrix.of fun r c ↦ jacMatZ α a r.1.1 c.1.1 r.2 c.2

/-- Transposed truncated Jacobi matrix $X := (J_x^{(a)})^\top$ (§4.6). -/
noncomputable def truncJacXT (α a : ℝ) (M : ℕ) : TruncMat M :=
  (truncJacX α a M).transpose

/-- Transposed truncated Jacobi matrix $Y := (J_y^{(a)})^\top$ (§4.6). -/
noncomputable def truncJacYT (α a : ℝ) (M : ℕ) : TruncMat M :=
  (truncJacY α a M).transpose

/-- Transposed truncated Jacobi matrix $Z := (J_z^{(a)})^\top$ (§4.6). -/
noncomputable def truncJacZT (α a : ℝ) (M : ℕ) : TruncMat M :=
  (truncJacZ α a M).transpose

/-- Truncated degree-grouped OP vector $\mathbb{Q}_{\le M}^{(a)}(u)$ on $\mathbb{S}^2$. -/
noncomputable def capVecQTrunc (α a : ℝ) (M : ℕ) (u : S2) : TruncIdx M → ℝ :=
  fun idx ↦ capVecQ α a idx.1.1 u idx.2

/-- Degree-support predicate: `f` vanishes on all basis entries of degree strictly above `d`. -/
def DegSupported {M : ℕ} (d : ℕ) (f : TruncIdx M → ℝ) : Prop :=
  ∀ idx : TruncIdx M, d < idx.1.1 → f idx = 0

/-- Block-and-sub-block bandwidth predicate for finite matrices `A : TruncMat M`. -/
def HasTruncBand {M : ℕ} (A : TruncMat M) (L U lam mu : ℕ) : Prop :=
  ∀ r c : TruncIdx M, A r c ≠ 0 →
    (-(L : ℤ) ≤ (c.1.1 : ℤ) - (r.1.1 : ℤ) ∧ (c.1.1 : ℤ) - (r.1.1 : ℤ) ≤ (U : ℤ)) ∧
    (-(lam : ℤ) ≤ (c.2.1 : ℤ) - (r.2.1 : ℤ) ∧ (c.2.1 : ℤ) - (r.2.1 : ℤ) ≤ (mu : ℤ))

/-- Extract the `(m, n)` degree block of a truncated matrix `A : TruncMat M` (zero if out of
range). -/
def truncBlock {M : ℕ} (A : TruncMat M) (m n : ℕ) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * n + 1)) ℝ :=
  if hm : m ≤ M then
    if hn : n ≤ M then
      Matrix.of fun p q ↦ A ⟨⟨m, Nat.lt_succ_of_le hm⟩, p⟩ ⟨⟨n, Nat.lt_succ_of_le hn⟩, q⟩
    else 0
  else 0

theorem hasTruncBand_iff_isBandedBlockBanded {M : ℕ} (A : TruncMat M) (L U lam mu : ℕ) :
    HasTruncBand A L U lam mu →
      IsBandedBlockBanded (truncBlock A) L U lam mu := by
  intro hA
  refine ⟨fun m n hne ↦ ?_, fun m n p q hpq ↦ ?_⟩
  · by_contra hbd
    apply hne; ext p q
    simp only [truncBlock]
    split_ifs with hm hn
    · simp only [Matrix.of_apply, Matrix.zero_apply]
      by_contra hnz
      exact hbd (hA _ _ hnz).1
    · rfl
    · rfl
  · simp only [truncBlock] at hpq
    split_ifs at hpq with hm hn
    · exact (hA _ _ hpq).2
    · exact (hpq rfl).elim
    · exact (hpq rfl).elim

private lemma hasTruncBand_mono {M : ℕ} {A : TruncMat M} {L L' U U' lam lam' mu mu' : ℕ}
    (hA : HasTruncBand A L U lam mu)
    (hL : L ≤ L') (hU : U ≤ U') (hlam : lam ≤ lam') (hmu : mu ≤ mu') :
    HasTruncBand A L' U' lam' mu' := fun r c h ↦ by
  have ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hA r c h
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma hasTruncBand_zero {M : ℕ} (L U lam mu : ℕ) :
    HasTruncBand (0 : TruncMat M) L U lam mu := fun _ _ h ↦ (h rfl).elim

private lemma hasTruncBand_one {M : ℕ} :
    HasTruncBand (1 : TruncMat M) 0 0 0 0 := fun r c h ↦ by
  rw [Matrix.one_apply] at h
  have rfl_eq : r = c := by by_contra hne; simp [hne] at h
  subst rfl_eq; simp

private lemma hasTruncBand_add {M : ℕ} {A B : TruncMat M} {L U lam mu : ℕ}
    (hA : HasTruncBand A L U lam mu) (hB : HasTruncBand B L U lam mu) :
    HasTruncBand (A + B) L U lam mu := fun r c h ↦ by
  by_cases hAr : A r c = 0
  · exact hB r c fun hBr ↦ h (by simp [hAr, hBr])
  · exact hA r c hAr

private lemma hasTruncBand_sub {M : ℕ} {A B : TruncMat M} {L U lam mu : ℕ}
    (hA : HasTruncBand A L U lam mu) (hB : HasTruncBand B L U lam mu) :
    HasTruncBand (A - B) L U lam mu := fun r c h ↦ by
  by_cases hAr : A r c = 0
  · exact hB r c fun hBr ↦ h (by simp [hAr, hBr])
  · exact hA r c hAr

private lemma hasTruncBand_smul {M : ℕ} (s : ℝ) {A : TruncMat M} {L U lam mu : ℕ}
    (hA : HasTruncBand A L U lam mu) : HasTruncBand (s • A) L U lam mu := fun r c h ↦
  hA r c fun h0 ↦ h (by simp [h0])

private lemma hasTruncBand_mul {M : ℕ} {A B : TruncMat M} {LA UA LB UB lA uA lB uB : ℕ}
    (hA : HasTruncBand A LA UA lA uA) (hB : HasTruncBand B LB UB lB uB) :
    HasTruncBand (A * B) (LA + LB) (UA + UB) (lA + lB) (uA + uB) := fun r c h ↦ by
  rw [Matrix.mul_apply] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hA r k (left_ne_zero_of_mul hk)
  have ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := hB k c (right_ne_zero_of_mul hk)
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma hasTruncBand_transpose {M : ℕ} {A : TruncMat M} {L U lam mu : ℕ}
    (hA : HasTruncBand A L U lam mu) : HasTruncBand A.transpose U L mu lam := fun r c h ↦ by
  have ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hA c r h
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem hasTruncBand_truncJacXT (α a : ℝ) (M : ℕ) :
    HasTruncBand (truncJacXT α a M) 1 1 2 2 := by
  refine hasTruncBand_transpose (fun r c h ↦ ?_)
  have hb := isBandedBlockBanded_jacMatX α a
  exact ⟨hb.1 r.1.1 c.1.1 fun h0 ↦ h (by simp [truncJacX, h0]), hb.2 r.1.1 c.1.1 r.2 c.2 h⟩

theorem hasTruncBand_truncJacYT (α a : ℝ) (M : ℕ) :
    HasTruncBand (truncJacYT α a M) 1 1 3 3 := by
  refine hasTruncBand_transpose (fun r c h ↦ ?_)
  have hb := isBandedBlockBanded_jacMatY α a
  exact ⟨hb.1 r.1.1 c.1.1 fun h0 ↦ h (by simp [truncJacY, h0]), hb.2 r.1.1 c.1.1 r.2 c.2 h⟩

theorem hasTruncBand_truncJacZT (α a : ℝ) (M : ℕ) :
    HasTruncBand (truncJacZT α a M) 1 1 0 0 := by
  refine hasTruncBand_transpose (fun r c h ↦ ?_)
  have hb := isBandedBlockBanded_jacMatZ α a
  exact ⟨hb.1 r.1.1 c.1.1 fun h0 ↦ h (by simp [truncJacZ, h0]), hb.2 r.1.1 c.1.1 r.2 c.2 h⟩

private lemma degSupported_mulVec {M : ℕ} {A : TruncMat M} {L U lam mu d : ℕ}
    (hA : HasTruncBand A L U lam mu) {f : TruncIdx M → ℝ} (hf : DegSupported d f) :
    DegSupported (d + L) (A *ᵥ f) := fun r hr ↦ by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hAc : A r c = 0
  · simp [hAc]
  · have hfc : f c = 0 := hf c (by have := (hA r c hAc).1; omega)
    simp [hfc]

private lemma truncJacT_mulVec_dot {α a : ℝ} {M d : ℕ} (hd : d < M)
    {f : TruncIdx M → ℝ} (hf : DegSupported d f) (u : S2) (coord : ℝ)
    (jac : TruncMat M)
    (A : ∀ n : ℕ, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 3)) ℝ)
    (B : ∀ n : ℕ, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (C : ∀ n : ℕ, Matrix (Fin (2 * n + 1)) (Fin (2 * (n - 1) + 1)) ℝ)
    (hC0 : C 0 = 0)
    (hrow_eq : ∀ (n : Fin (M + 1)) (p : Fin (2 * n.1 + 1)) (r : Fin (M + 1)),
      (∑ q : Fin (2 * r.1 + 1), jac ⟨n, p⟩ ⟨r, q⟩ * capVecQTrunc α a M u ⟨r, q⟩) =
        if r.1 = n.1 + 1 then (A n.1 *ᵥ capVecQ α a (n.1 + 1) u) p
        else if r.1 = n.1 then (B n.1 *ᵥ capVecQ α a n.1 u) p
        else if n.1 = r.1 + 1 then (C n.1 *ᵥ capVecQ α a (n.1 - 1) u) p
        else 0)
    (hjac_rec : ∀ n : ℕ,
      C n *ᵥ capVecQ α a (n - 1) u + B n *ᵥ capVecQ α a n u +
        A n *ᵥ capVecQ α a (n + 1) u = coord • capVecQ α a n u) :
    (jac.transpose *ᵥ f) ⬝ᵥ capVecQTrunc α a M u =
      coord * (f ⬝ᵥ capVecQTrunc α a M u) := by
  have hdot : (jac.transpose *ᵥ f) ⬝ᵥ capVecQTrunc α a M u =
      f ⬝ᵥ (jac *ᵥ capVecQTrunc α a M u) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdot]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hn : d < n.1
  · simp [hf ⟨n, p⟩ hn]
  · have hnm : n.1 < M := by omega
    have hrow : (∑ r : Fin (M + 1), ∑ q : Fin (2 * r.1 + 1),
        jac ⟨n, p⟩ ⟨r, q⟩ * capVecQTrunc α a M u ⟨r, q⟩) =
        coord * capVecQTrunc α a M u ⟨n, p⟩ := by
      have hjac := congrFun (hjac_rec n.1) p
      simp_rw [hrow_eq n p]
      let rPlus : Fin (M + 1) := ⟨n.1 + 1, by omega⟩
      by_cases hn0 : n.1 = 0
      · have hsub : ({rPlus, n} : Finset (Fin (M + 1))) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub (fun r _ hr ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          have h1 : r.1 ≠ n.1 + 1 := fun h ↦ hr.1 (Fin.ext (by simp [rPlus, h]))
          have h2 : r.1 ≠ n.1 := fun h ↦ hr.2 (Fin.ext h)
          have h3 : n.1 ≠ r.1 + 1 := by omega
          simp [h1, h2, h3])]
        have hpn : rPlus ≠ n := fun h ↦ by
          have hv := congrArg Fin.val h; simp [rPlus] at hv
        rw [Finset.sum_insert (by simp [hpn]), Finset.sum_singleton]
        have hrp : rPlus.1 = n.1 + 1 := rfl
        have hne1 : n.1 ≠ n.1 + 1 := by omega
        simp only [hrp, hne1, ↓reduceIte]
        have hCz : ∀ (m : ℕ), m = 0 → ∀ q : Fin (2 * m + 1),
            (C m *ᵥ capVecQ α a (m - 1) u) q = 0 := by
          rintro _ rfl q; simp [hC0]
        have hc0p := hCz n.1 hn0 p
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, capVecQTrunc] at hjac ⊢
        linarith
      · let rMinus : Fin (M + 1) := ⟨n.1 - 1, by omega⟩
        have hsub : ({rPlus, n, rMinus} : Finset (Fin (M + 1))) ⊆ Finset.univ :=
          Finset.subset_univ _
        rw [← Finset.sum_subset hsub (fun r _ hr ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          have h1 : r.1 ≠ n.1 + 1 := fun h ↦ hr.1 (Fin.ext (by simp [rPlus, h]))
          have h2 : r.1 ≠ n.1 := fun h ↦ hr.2.1 (Fin.ext h)
          have h3 : n.1 ≠ r.1 + 1 := fun h ↦ hr.2.2 (Fin.ext (by simp [rMinus]; omega))
          simp [h1, h2, h3])]
        have h12 : rPlus ≠ n := fun h ↦ by have := congrArg Fin.val h; simp [rPlus] at this
        have h13 : rPlus ≠ rMinus := fun h ↦ by
          have := congrArg Fin.val h; simp [rPlus, rMinus] at this; omega
        have h23 : n ≠ rMinus := fun h ↦ by
          have := congrArg Fin.val h; simp [rMinus] at this; omega
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton]
        have hrp : (if rPlus.1 = n.1 + 1 then (A n.1 *ᵥ capVecQ α a (n.1 + 1) u) p
            else if rPlus.1 = n.1 then (B n.1 *ᵥ capVecQ α a n.1 u) p
            else if n.1 = rPlus.1 + 1 then (C n.1 *ᵥ capVecQ α a (n.1 - 1) u) p else 0) =
            (A n.1 *ᵥ capVecQ α a (n.1 + 1) u) p :=
          ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
        have hrn : (if n.1 = n.1 + 1 then (A n.1 *ᵥ capVecQ α a (n.1 + 1) u) p
            else if n.1 = n.1 then (B n.1 *ᵥ capVecQ α a n.1 u) p
            else if n.1 = n.1 + 1 then (C n.1 *ᵥ capVecQ α a (n.1 - 1) u) p else 0) =
            (B n.1 *ᵥ capVecQ α a n.1 u) p := by
          split_ifs <;> first | rfl | omega
        have hrm : (if rMinus.1 = n.1 + 1 then (A n.1 *ᵥ capVecQ α a (n.1 + 1) u) p
            else if rMinus.1 = n.1 then (B n.1 *ᵥ capVecQ α a n.1 u) p
            else if n.1 = rMinus.1 + 1 then (C n.1 *ᵥ capVecQ α a (n.1 - 1) u) p else 0) =
            (C n.1 *ᵥ capVecQ α a (n.1 - 1) u) p := by
          split_ifs <;> first | rfl | (dsimp [rMinus] at *; omega)
        rw [hrp, hrn, hrm]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, capVecQTrunc] at hjac ⊢
        linarith
    simp_rw [← Finset.mul_sum]
    rw [hrow]; ring

private lemma sum_mat_capVecQ_congr {α a : ℝ} {nr m₁ m₂ : ℕ}
    (F : ∀ m : ℕ, Matrix (Fin (2 * nr + 1)) (Fin (2 * m + 1)) ℝ)
    (p : Fin (2 * nr + 1)) (u : S2) (hm : m₁ = m₂) :
    (∑ q : Fin (2 * m₁ + 1), F m₁ p q * capVecQ α a m₁ u q) =
      (F m₂ *ᵥ capVecQ α a m₂ u) p := by
  subst hm; rfl

private lemma jacMatX_eq_ite (α a : ℝ) (n m : ℕ) :
    jacMatX α a n m =
      if m = n + 1 then jacCoordBlock α a 0 n m
      else if m = n then jacCoordBlock α a 0 n m
      else if n = m + 1 then jacCoordBlock α a 0 n m else 0 := by
  rw [jacMatX_def]
  split_ifs <;> first | rfl | omega

private lemma jacMatY_eq_ite (α a : ℝ) (n m : ℕ) :
    jacMatY α a n m =
      if m = n + 1 then jacCoordBlock α a 1 n m
      else if m = n then jacCoordBlock α a 1 n m
      else if n = m + 1 then jacCoordBlock α a 1 n m else 0 := by
  rw [jacMatY_def]
  split_ifs <;> first | rfl | omega

private lemma truncJacXT_mulVec_dot {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M d : ℕ} (hd : d < M) {f : TruncIdx M → ℝ} (hf : DegSupported d f) (u : S2) :
    (truncJacXT α a M *ᵥ f) ⬝ᵥ capVecQTrunc α a M u =
      u.1 0 * (f ⬝ᵥ capVecQTrunc α a M u) := by
  refine truncJacT_mulVec_dot hd hf u (u.1 0) (truncJacX α a M) (jacAx α a) (jacBx α a)
    (jacCx α a) (jacCx_zero α a) (fun n p r ↦ ?_) (fun m ↦ jacMatX_mulVec_capVecQ hα0 hα1 ha m u)
  simp only [truncJacX, Matrix.of_apply, jacMatX_eq_ite, capVecQTrunc]
  split_ifs with h1 h2 h3
  · exact sum_mat_capVecQ_congr (fun m ↦ jacCoordBlock α a 0 n.1 m) p u h1
  · exact sum_mat_capVecQ_congr (fun m ↦ jacCoordBlock α a 0 n.1 m) p u h2
  · have hne0 : n.1 ≠ 0 := by omega
    simp only [jacCx_def, hne0, ↓reduceIte]
    exact sum_mat_capVecQ_congr (fun m ↦ jacCoordBlock α a 0 n.1 m) p u (by omega)
  · simp [Matrix.zero_apply]

private lemma truncJacYT_mulVec_dot {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M d : ℕ} (hd : d < M) {f : TruncIdx M → ℝ} (hf : DegSupported d f) (u : S2) :
    (truncJacYT α a M *ᵥ f) ⬝ᵥ capVecQTrunc α a M u =
      u.1 1 * (f ⬝ᵥ capVecQTrunc α a M u) := by
  refine truncJacT_mulVec_dot hd hf u (u.1 1) (truncJacY α a M) (jacAy α a) (jacBy α a)
    (jacCy α a) (jacCy_zero α a) (fun n p r ↦ ?_) (fun m ↦ jacMatY_mulVec_capVecQ hα0 hα1 ha m u)
  simp only [truncJacY, Matrix.of_apply, jacMatY_eq_ite, capVecQTrunc]
  split_ifs with h1 h2 h3
  · exact sum_mat_capVecQ_congr (fun m ↦ jacCoordBlock α a 1 n.1 m) p u h1
  · exact sum_mat_capVecQ_congr (fun m ↦ jacCoordBlock α a 1 n.1 m) p u h2
  · have hne0 : n.1 ≠ 0 := by omega
    simp only [jacCy_def, hne0, ↓reduceIte]
    exact sum_mat_capVecQ_congr (fun m ↦ jacCoordBlock α a 1 n.1 m) p u (by omega)
  · simp [Matrix.zero_apply]

private lemma truncJacZT_mulVec_dot {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M d : ℕ} (hd : d < M) {f : TruncIdx M → ℝ} (hf : DegSupported d f) (u : S2) :
    (truncJacZT α a M *ᵥ f) ⬝ᵥ capVecQTrunc α a M u =
      u.1 2 * (f ⬝ᵥ capVecQTrunc α a M u) := by
  refine truncJacT_mulVec_dot hd hf u (u.1 2) (truncJacZ α a M) (jacAz α a) (jacBz α a)
    (jacCz α a) (jacCz_zero α a) (fun n p r ↦ ?_) (fun m ↦ jacMatZ_mulVec_capVecQ hα0 hα1 ha m u)
  simp only [truncJacZ, Matrix.of_apply, jacMatZ_def, capVecQTrunc]
  split_ifs with h1 h2 h3
  · exact sum_mat_capVecQ_congr (fun m ↦ jacZBlock n.1 m (jacGamma3 α a n.1)) p u h1
  · exact sum_mat_capVecQ_congr (fun m ↦ jacZBlock n.1 m (jacGamma2 α a n.1)) p u h2
  · have hne0 : n.1 ≠ 0 := by omega
    simp only [jacCz_def, hne0, ↓reduceIte]
    exact sum_mat_capVecQ_congr (fun m ↦ jacZBlock n.1 m (jacGamma1 α a n.1)) p u (by omega)
  · simp [Matrix.zero_apply]

/-- Matrix operator Clenshaw $V = v(X, Y, Z) \in \mathbb{R}^{(M+1)^2 \times (M+1)^2}$ (§4.6)
obtained by evaluating `opClenshawEval` on the transposed truncated Jacobi matrices
$X = (J_x^{(a)})^\top$, $Y = (J_y^{(a)})^\top$, $Z = (J_z^{(a)})^\top$. -/
noncomputable def opClenshawMat (α a : ℝ) (N M : ℕ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) : TruncMat M :=
  opClenshawEval α a N v (truncJacXT α a M) (truncJacYT α a M) (truncJacZT α a M)

private lemma mul_opClenshawG_apply {R : Type*} [Ring R] [Algebra ℝ R]
    {k : ℕ} (L : Matrix (Fin (2 * k + 3)) (Fin (3 * (2 * k + 1))) ℝ)
    (X Y Z : R) (i : Fin (2 * k + 3)) (j : Fin (2 * k + 1)) :
    (L.map (algebraMap ℝ R) * opClenshawG k X Y Z) i j =
      L i ⟨j.1, by omega⟩ • X +
      L i ⟨(2 * k + 1) + j.1, by omega⟩ • Y +
      L i ⟨2 * (2 * k + 1) + j.1, by omega⟩ • Z := by
  let m := 2 * k + 1
  let r0 : Fin (3 * m) := ⟨j.1, by omega⟩
  let r1 : Fin (3 * m) := ⟨m + j.1, by omega⟩
  let r2 : Fin (3 * m) := ⟨2 * m + j.1, by omega⟩
  have hsub : ({r0, r1, r2} : Finset (Fin (3 * m))) ⊆ Finset.univ := Finset.subset_univ _
  rw [Matrix.mul_apply, ← Finset.sum_subset hsub (fun r _ hr ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    have hr0 : r.1 ≠ j.1 := fun h ↦ hr.1 (Fin.ext h)
    have hr1 : r.1 ≠ m + j.1 := fun h ↦ hr.2.1 (Fin.ext h)
    have hr2 : r.1 ≠ 2 * m + j.1 := fun h ↦ hr.2.2 (Fin.ext h)
    have hG : opClenshawG k X Y Z r j = 0 := by
      simp only [opClenshawG_def, stackThreeRows_def, Matrix.of_apply, Matrix.diagonal_apply]
      split_ifs <;> simp_all [Fin.ext_iff, m] <;> omega
    simp [hG])]
  have h01 : r0 ≠ r1 := fun h ↦ by have := congrArg Fin.val h; simp [r0, r1, m] at this
  have h02 : r0 ≠ r2 := fun h ↦ by have := congrArg Fin.val h; simp [r0, r2, m] at this
  have h12 : r1 ≠ r2 := fun h ↦ by have := congrArg Fin.val h; simp [r1, r2, m] at this
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton]
  have g0 : opClenshawG k X Y Z r0 j = X := by
    simp only [opClenshawG_def, stackThreeRows_def, r0, Matrix.of_apply]
    split_ifs with h1 h2
    · simp
    · exfalso; exact h1 j.2
    · exfalso; exact h1 j.2
  have g1 : opClenshawG k X Y Z r1 j = Y := by
    simp only [opClenshawG_def, stackThreeRows_def, r1, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; dsimp [m] at h1; omega
    · simp only [Matrix.diagonal_apply]; split_ifs with h3
      · rfl
      · exfalso; apply h3; ext; simp [m]
    · exfalso; dsimp [m] at h2; omega
  have g2 : opClenshawG k X Y Z r2 j = Z := by
    simp only [opClenshawG_def, stackThreeRows_def, r2, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; dsimp [m] at h1; omega
    · exfalso; dsimp [m] at h2; omega
    · simp only [Matrix.diagonal_apply]; split_ifs with h3
      · rfl
      · exfalso; apply h3; ext; simp [m]
  have e0 : L i r0 = L i ⟨j.1, by omega⟩ := rfl
  have e1 : L i r1 = L i ⟨(2 * k + 1) + j.1, by omega⟩ := rfl
  have e2 : L i r2 = L i ⟨2 * (2 * k + 1) + j.1, by omega⟩ := rfl
  simp only [Matrix.map_apply, g0, g1, g2, Algebra.smul_def, e0, e1, e2, add_assoc]

private lemma mul_clenshawG_apply {k : ℕ}
    (L : Matrix (Fin (2 * k + 3)) (Fin (3 * (2 * k + 1))) ℝ)
    (x y z : ℝ) (i : Fin (2 * k + 3)) (j : Fin (2 * k + 1)) :
    (L * clenshawG k x y z) i j =
      L i ⟨j.1, by omega⟩ * x +
      L i ⟨(2 * k + 1) + j.1, by omega⟩ * y +
      L i ⟨2 * (2 * k + 1) + j.1, by omega⟩ * z := by
  have hg : clenshawG k x y z = opClenshawG k x y z := by
    have hdiag : ∀ c : ℝ, c • (1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) =
        Matrix.diagonal (fun _ ↦ c) := fun c ↦ by
      ext p q; simp [Matrix.one_apply, Matrix.diagonal_apply]
    simp [clenshawG_def, opClenshawG_def, hdiag]
  have hm : L.map (algebraMap ℝ ℝ) = L := by ext p q; rfl
  simpa [hg, hm, smul_eq_mul] using mul_opClenshawG_apply L x y z i j

private lemma opClenshawMatB_apply {R : Type*} [Ring R] [Algebra ℝ R]
    (α a : ℝ) (k : ℕ) (X Y Z : R) (i : Fin (2 * k + 3)) (j : Fin (2 * k + 1)) :
    opClenshawMatB α a k X Y Z i j =
      algebraMap ℝ R ((clenshawLeftInv α a k * clenshawB α a k) i j) -
        (clenshawLeftInv α a k i ⟨j.1, by omega⟩ • X +
         clenshawLeftInv α a k i ⟨(2 * k + 1) + j.1, by omega⟩ • Y +
         clenshawLeftInv α a k i ⟨2 * (2 * k + 1) + j.1, by omega⟩ • Z) := by
  rw [opClenshawMatB_def, Matrix.mul_sub, Matrix.sub_apply, mul_opClenshawG_apply]
  congr 1
  have hhom : Matrix.map (clenshawLeftInv α a k * clenshawB α a k) (algebraMap ℝ R) =
      (clenshawLeftInv α a k).map (algebraMap ℝ R) * (clenshawB α a k).map (algebraMap ℝ R) :=
    Matrix.map_mul
  rw [← hhom]; rfl

theorem hasTruncBand_opClenshawMat (α a : ℝ) (N M : ℕ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) :
    HasTruncBand (opClenshawMat α a N M v) N N (3 * N) (3 * N) := by
  have hstep : ∀ d n : ℕ, N + 1 - n = d → ∀ j : Fin (2 * n + 1),
      HasTruncBand
        (opClenshawVec α a N v (truncJacXT α a M) (truncJacYT α a M) (truncJacZT α a M) n j)
        (N - n) (N - n) (3 * (N - n)) (3 * (N - n)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro n hd j
      rw [opClenshawVec_def]
      split_ifs with hn
      · let ξ₁ := opClenshawVec α a N v (truncJacXT α a M)
          (truncJacYT α a M) (truncJacZT α a M) (n + 1)
        let ξ₂ := opClenshawVec α a N v (truncJacXT α a M)
          (truncJacYT α a M) (truncJacZT α a M) (n + 2)
        have hξ₁ : ∀ i, HasTruncBand (ξ₁ i) (N - (n + 1)) (N - (n + 1))
            (3 * (N - (n + 1))) (3 * (N - (n + 1))) := fun i ↦
          ih (N + 1 - (n + 1)) (by omega) (n + 1) rfl i
        have hξ₂ : ∀ i, HasTruncBand (ξ₂ i) (N - (n + 2)) (N - (n + 2))
            (3 * (N - (n + 2))) (3 * (N - (n + 2))) := fun i ↦
          ih (N + 1 - (n + 2)) (by omega) (n + 2) rfl i
        have hB : ∀ r : Fin (2 * n + 3),
            HasTruncBand (ξ₁ r * opClenshawMatB α a n (truncJacXT α a M) (truncJacYT α a M)
              (truncJacZT α a M) r j) (N - n) (N - n) (3 * (N - n)) (3 * (N - n)) := fun r ↦ by
          by_cases hnN : n = N
          · have h0 : ξ₁ r = 0 :=
              congrFun (opClenshawVec_of_gt α a N v _ _ _ (by omega : N < n + 1)) r
            rw [h0, zero_mul]; exact hasTruncBand_zero _ _ _ _
          · have hlt : n < N := by omega
            rw [opClenshawMatB_apply, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add]
            refine hasTruncBand_sub ?_ (hasTruncBand_add (hasTruncBand_add ?_ ?_) ?_)
            · rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one]
              exact hasTruncBand_mono (hasTruncBand_smul _ (hξ₁ r))
                (by omega) (by omega) (by omega) (by omega)
            · rw [Matrix.mul_smul]
              exact hasTruncBand_smul _ (hasTruncBand_mono
                (hasTruncBand_mul (hξ₁ r) (hasTruncBand_truncJacXT α a M))
                (by omega) (by omega) (by omega) (by omega))
            · rw [Matrix.mul_smul]
              exact hasTruncBand_smul _ (hasTruncBand_mono
                (hasTruncBand_mul (hξ₁ r) (hasTruncBand_truncJacYT α a M))
                (by omega) (by omega) (by omega) (by omega))
            · rw [Matrix.mul_smul]
              exact hasTruncBand_smul _ (hasTruncBand_mono
                (hasTruncBand_mul (hξ₁ r) (hasTruncBand_truncJacZT α a M))
                (by omega) (by omega) (by omega) (by omega))
        have hC : ∀ r : Fin (2 * (n + 2) + 1),
            HasTruncBand (ξ₂ r * opClenshawMatCNext α a n r j)
              (N - n) (N - n) (3 * (N - n)) (3 * (N - n)) := fun r ↦ by
          rw [opClenshawMatCNext_def, Matrix.map_apply, Algebra.algebraMap_eq_smul_one,
            Matrix.mul_smul, Matrix.mul_one]
          exact hasTruncBand_mono (hasTruncBand_smul _ (hξ₂ r))
            (by omega) (by omega) (by omega) (by omega)
        have hsumB : HasTruncBand ((ξ₁ ᵥ* opClenshawMatB α a n
            (truncJacXT α a M) (truncJacYT α a M) (truncJacZT α a M)) j)
            (N - n) (N - n) (3 * (N - n)) (3 * (N - n)) := by
          change HasTruncBand (∑ r, ξ₁ r * opClenshawMatB α a n _ _ _ r j) _ _ _ _
          have : ∀ s : Finset (Fin (2 * n + 3)), HasTruncBand (∑ r ∈ s, ξ₁ r * opClenshawMatB α a n
              (truncJacXT α a M) (truncJacYT α a M) (truncJacZT α a M) r j)
              (N - n) (N - n) (3 * (N - n)) (3 * (N - n)) := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simpa using hasTruncBand_zero _ _ _ _
            | insert r s hrs ihs => rw [Finset.sum_insert hrs]; exact hasTruncBand_add (hB r) ihs
          exact this Finset.univ
        have hsumC : HasTruncBand ((ξ₂ ᵥ* opClenshawMatCNext α a n) j)
            (N - n) (N - n) (3 * (N - n)) (3 * (N - n)) := by
          change HasTruncBand (∑ r, ξ₂ r * opClenshawMatCNext α a n r j) _ _ _ _
          have : ∀ s : Finset (Fin (2 * (n + 2) + 1)),
              HasTruncBand (∑ r ∈ s, ξ₂ r * opClenshawMatCNext α a n r j)
                (N - n) (N - n) (3 * (N - n)) (3 * (N - n)) := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simpa using hasTruncBand_zero _ _ _ _
            | insert r s hrs ihs => rw [Finset.sum_insert hrs]; exact hasTruncBand_add (hC r) ihs
          exact this Finset.univ
        simp only [opClenshawStep_def, Pi.sub_apply]
        refine hasTruncBand_sub (hasTruncBand_sub ?_ hsumB) hsumC
        rw [Algebra.algebraMap_eq_smul_one]
        exact hasTruncBand_mono (hasTruncBand_smul _ hasTruncBand_one)
          (by omega) (by omega) (by omega) (by omega)
      · exact hasTruncBand_zero _ _ _ _
  have h0 := hstep (N + 1) 0 rfl 0
  rw [Nat.sub_zero] at h0
  exact hasTruncBand_smul Y0 h0

/-- Banded-block-banded sparsity of `opClenshawMat` (§4.6): block-bandwidths `(N, N)` and
sub-block-bandwidths `(3 * N, 3 * N)`. -/
theorem opClenshawMat_sparsity (α a : ℝ) (N M : ℕ) (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) :
    IsBandedBlockBanded (truncBlock (opClenshawMat α a N M v)) N N (3 * N) (3 * N) :=
  hasTruncBand_iff_isBandedBlockBanded _ N N (3 * N) (3 * N) (hasTruncBand_opClenshawMat α a N M v)

/-- Exact polynomial multiplication action of finite-matrix operator Clenshaw (§4.6): for any
coefficient vector `f : TruncIdx M → ℝ` supported on degrees $\le K$ with $N + K \le M$,
`(opClenshawMat α a N M v) *ᵥ f` represents $v(u) \cdot f(u)$ on $\mathbb{S}^2$. -/
theorem opClenshawMat_action {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {N K M : ℕ} (hdeg : N + K ≤ M) (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ)
    {f : TruncIdx M → ℝ} (hf : DegSupported K f) (u : S2) :
    (opClenshawMat α a N M v *ᵥ f) ⬝ᵥ capVecQTrunc α a M u =
      (∑ n ∈ Finset.range (N + 1), v n ⬝ᵥ capVecQ α a n u) *
        (f ⬝ᵥ capVecQTrunc α a M u) := by
  let XT := truncJacXT α a M
  let YT := truncJacYT α a M
  let ZT := truncJacZT α a M
  have hinv : ∀ d n : ℕ, N + 1 - n = d → ∀ j : Fin (2 * n + 1),
      ∀ K' : ℕ, K' + (N - n) ≤ M → ∀ f' : TruncIdx M → ℝ, DegSupported K' f' →
        DegSupported (K' + (N - n)) (opClenshawVec α a N v XT YT ZT n j *ᵥ f') ∧
        (opClenshawVec α a N v XT YT ZT n j *ᵥ f') ⬝ᵥ capVecQTrunc α a M u =
          clenshawVec α a N v (u.1 0) (u.1 1) (u.1 2) n j *
            (f' ⬝ᵥ capVecQTrunc α a M u) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro n hd j K' hKM f' hf'
      rw [opClenshawVec_def, clenshawVec_def]
      split_ifs with hn
      · rw [opClenshawStep_def, clenshawStep_def]
        have hf_deg : DegSupported (K' + (N - n))
            (algebraMap ℝ (TruncMat M) (v n j) *ᵥ f') := by
          rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
          exact fun idx hi ↦ by simp [hf' idx (by omega)]
        have hf_dot : (algebraMap ℝ (TruncMat M) (v n j) *ᵥ f') ⬝ᵥ capVecQTrunc α a M u =
            v n j * (f' ⬝ᵥ capVecQTrunc α a M u) := by
          rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
          rw [smul_dotProduct, smul_eq_mul]
        have hB : ∀ r : Fin (2 * n + 3),
            DegSupported (K' + (N - n))
              ((opClenshawVec α a N v XT YT ZT (n + 1) r * opClenshawMatB α a n XT YT ZT r j) *ᵥ
                f') ∧
            ((opClenshawVec α a N v XT YT ZT (n + 1) r * opClenshawMatB α a n XT YT ZT r j) *ᵥ
                f') ⬝ᵥ capVecQTrunc α a M u =
              clenshawVec α a N v (u.1 0) (u.1 1) (u.1 2) (n + 1) r *
                (clenshawLeftInv α a n * (clenshawB α a n - clenshawG n (u.1 0) (u.1 1) (u.1 2)))
                  r j * (f' ⬝ᵥ capVecQTrunc α a M u) := fun r ↦ by
          by_cases hnN : n = N
          · have h0 : opClenshawVec α a N v XT YT ZT (n + 1) r = 0 :=
              congrFun (opClenshawVec_of_gt α a N v XT YT ZT (by omega : N < n + 1)) r
            have h0s : clenshawVec α a N v (u.1 0) (u.1 1) (u.1 2) (n + 1) r = 0 := by
              rw [clenshawVec_def]; simp [show ¬ n + 1 ≤ N by omega]
            rw [h0, Matrix.zero_mul, Matrix.zero_mulVec, h0s, zero_mul, zero_mul]
            exact ⟨fun _ _ ↦ rfl, zero_dotProduct _⟩
          · have hlt : n < N := by omega
            have hK1 : (K' + 1) + (N - (n + 1)) ≤ M := by omega
            have ih0 := ih (N + 1 - (n + 1)) (by omega) (n + 1) rfl r K' (by omega) f' hf'
            have ihX := ih (N + 1 - (n + 1)) (by omega) (n + 1) rfl r (K' + 1) hK1
              (XT *ᵥ f') (degSupported_mulVec (hasTruncBand_truncJacXT α a M) hf')
            have ihY := ih (N + 1 - (n + 1)) (by omega) (n + 1) rfl r (K' + 1) hK1
              (YT *ᵥ f') (degSupported_mulVec (hasTruncBand_truncJacYT α a M) hf')
            have ihZ := ih (N + 1 - (n + 1)) (by omega) (n + 1) rfl r (K' + 1) hK1
              (ZT *ᵥ f') (degSupported_mulVec (hasTruncBand_truncJacZT α a M) hf')
            rw [opClenshawMatB_apply, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add,
              Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec]
            have hb0 : (opClenshawVec α a N v XT YT ZT (n + 1) r *
                algebraMap ℝ (TruncMat M) ((clenshawLeftInv α a n * clenshawB α a n) r j)) *ᵥ f' =
                (clenshawLeftInv α a n * clenshawB α a n) r j •
                  (opClenshawVec α a N v XT YT ZT (n + 1) r *ᵥ f') := by
              rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
                Matrix.smul_mulVec]
            have hbX : (opClenshawVec α a N v XT YT ZT (n + 1) r *
                (clenshawLeftInv α a n r ⟨j.1, by omega⟩ • XT)) *ᵥ f' =
                clenshawLeftInv α a n r ⟨j.1, by omega⟩ •
                  (opClenshawVec α a N v XT YT ZT (n + 1) r *ᵥ (XT *ᵥ f')) := by
              rw [Matrix.mul_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
            have hbY : (opClenshawVec α a N v XT YT ZT (n + 1) r *
                (clenshawLeftInv α a n r ⟨(2 * n + 1) + j.1, by omega⟩ • YT)) *ᵥ f' =
                clenshawLeftInv α a n r ⟨(2 * n + 1) + j.1, by omega⟩ •
                  (opClenshawVec α a N v XT YT ZT (n + 1) r *ᵥ (YT *ᵥ f')) := by
              rw [Matrix.mul_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
            have hbZ : (opClenshawVec α a N v XT YT ZT (n + 1) r *
                (clenshawLeftInv α a n r ⟨2 * (2 * n + 1) + j.1, by omega⟩ • ZT)) *ᵥ f' =
                clenshawLeftInv α a n r ⟨2 * (2 * n + 1) + j.1, by omega⟩ •
                  (opClenshawVec α a N v XT YT ZT (n + 1) r *ᵥ (ZT *ᵥ f')) := by
              rw [Matrix.mul_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
            rw [hb0, hbX, hbY, hbZ]
            constructor
            · intro idx hidx
              simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have hdegEq : K' + (N - n) = (K' + 1) + (N - (n + 1)) := by omega
              have hidx0 : K' + (N - (n + 1)) < idx.1.1 := by omega
              have hidx1 : (K' + 1) + (N - (n + 1)) < idx.1.1 := hdegEq ▸ hidx
              rw [ih0.1 idx hidx0, ihX.1 idx hidx1, ihY.1 idx hidx1, ihZ.1 idx hidx1]; ring
            · simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
              rw [ih0.2, ihX.2, ihY.2, ihZ.2,
                truncJacXT_mulVec_dot hα0 hα1 ha (by omega : K' < M) hf' u,
                truncJacYT_mulVec_dot hα0 hα1 ha (by omega : K' < M) hf' u,
                truncJacZT_mulVec_dot hα0 hα1 ha (by omega : K' < M) hf' u,
                Matrix.mul_sub, Matrix.sub_apply, mul_clenshawG_apply]; ring
        have hC : ∀ r : Fin (2 * (n + 2) + 1),
            DegSupported (K' + (N - n))
              ((opClenshawVec α a N v XT YT ZT (n + 2) r * opClenshawMatCNext α a n r j) *ᵥ f') ∧
            ((opClenshawVec α a N v XT YT ZT (n + 2) r * opClenshawMatCNext α a n r j) *ᵥ
                f') ⬝ᵥ capVecQTrunc α a M u =
              clenshawVec α a N v (u.1 0) (u.1 1) (u.1 2) (n + 2) r *
                clenshawMatCNext α a n r j * (f' ⬝ᵥ capVecQTrunc α a M u) := fun r ↦ by
          by_cases hgt : N < n + 2
          · have h0 : opClenshawVec α a N v XT YT ZT (n + 2) r = 0 :=
              congrFun (opClenshawVec_of_gt α a N v XT YT ZT hgt) r
            have h0s : clenshawVec α a N v (u.1 0) (u.1 1) (u.1 2) (n + 2) r = 0 := by
              rw [clenshawVec_def]; simp [show ¬ n + 2 ≤ N by omega]
            rw [h0, Matrix.zero_mul, Matrix.zero_mulVec, h0s, zero_mul, zero_mul]
            exact ⟨fun _ _ ↦ rfl, zero_dotProduct _⟩
          · have ih2 := ih (N + 1 - (n + 2)) (by omega) (n + 2) rfl r K' (by omega) f' hf'
            have hrew : (opClenshawVec α a N v XT YT ZT (n + 2) r *
                opClenshawMatCNext α a n r j) *ᵥ f' =
                clenshawMatCNext α a n r j •
                  (opClenshawVec α a N v XT YT ZT (n + 2) r *ᵥ f') := by
              simp only [opClenshawMatCNext_def, Matrix.map_apply, Algebra.algebraMap_eq_smul_one,
                Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
            rw [hrew]
            constructor
            · exact fun idx hidx ↦ by simp [ih2.1 idx (by omega)]
            · rw [smul_dotProduct, smul_eq_mul, ih2.2]; ring
        have hstepB_deg : DegSupported (K' + (N - n))
            ((opClenshawVec α a N v XT YT ZT (n + 1) ᵥ*
              opClenshawMatB α a n XT YT ZT) j *ᵥ f') := fun idx hidx ↦ by
          change ((∑ r, opClenshawVec α a N v XT YT ZT (n + 1) r *
            opClenshawMatB α a n XT YT ZT r j) *ᵥ f') idx = 0
          simp only [Matrix.sum_mulVec, Finset.sum_apply]
          exact Finset.sum_eq_zero fun r _ ↦ (hB r).1 idx hidx
        have hstepC_deg : DegSupported (K' + (N - n))
            ((opClenshawVec α a N v XT YT ZT (n + 2) ᵥ*
              opClenshawMatCNext α a n) j *ᵥ f') := fun idx hidx ↦ by
          change ((∑ r, opClenshawVec α a N v XT YT ZT (n + 2) r *
            opClenshawMatCNext α a n r j) *ᵥ f') idx = 0
          simp only [Matrix.sum_mulVec, Finset.sum_apply]
          exact Finset.sum_eq_zero fun r _ ↦ (hC r).1 idx hidx
        constructor
        · intro idx hidx
          simp only [Pi.sub_apply, Matrix.sub_mulVec]
          rw [hf_deg idx hidx, hstepB_deg idx hidx, hstepC_deg idx hidx]; norm_num
        · simp only [Pi.sub_apply, Matrix.sub_mulVec, sub_dotProduct, hf_dot]
          have hdotB : ((opClenshawVec α a N v XT YT ZT (n + 1) ᵥ*
                opClenshawMatB α a n XT YT ZT) j *ᵥ f') ⬝ᵥ capVecQTrunc α a M u =
              ((clenshawVec α a N v (u.1 0) (u.1 1) (u.1 2) (n + 1) ᵥ*
                (clenshawLeftInv α a n * (clenshawB α a n -
                  clenshawG n (u.1 0) (u.1 1) (u.1 2)))) j) * (f' ⬝ᵥ capVecQTrunc α a M u) := by
            change ((∑ r, opClenshawVec α a N v XT YT ZT (n + 1) r *
                opClenshawMatB α a n XT YT ZT r j) *ᵥ f') ⬝ᵥ capVecQTrunc α a M u = _
            rw [Matrix.sum_mulVec, sum_dotProduct]
            simp_rw [(hB _).2, ← Finset.sum_mul]
            rfl
          have hdotC : ((opClenshawVec α a N v XT YT ZT (n + 2) ᵥ*
                opClenshawMatCNext α a n) j *ᵥ f') ⬝ᵥ capVecQTrunc α a M u =
              ((clenshawVec α a N v (u.1 0) (u.1 1) (u.1 2) (n + 2) ᵥ*
                clenshawMatCNext α a n) j) * (f' ⬝ᵥ capVecQTrunc α a M u) := by
            change ((∑ r, opClenshawVec α a N v XT YT ZT (n + 2) r *
                opClenshawMatCNext α a n r j) *ᵥ f') ⬝ᵥ capVecQTrunc α a M u = _
            rw [Matrix.sum_mulVec, sum_dotProduct]
            simp_rw [(hC _).2, ← Finset.sum_mul]
            rfl
          rw [hdotB, hdotC]; ring
      · exact ⟨fun idx _ ↦ by simp, by simp⟩
  have h0 := (hinv (N + 1) 0 rfl 0 K (by omega) f hf).2
  rw [opClenshawMat, opClenshawEval_def, Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul, h0,
    ← mul_assoc, ← clenshawEval_eq_sum hα0 hα1 ha N v u, clenshawEval_def]

/-! ### Fourier-mode reordering for `opClenshawMat` (`opVarCoeffMulVec`) -/

/-- Flattened Fourier-mode index type up to total degree `M`. -/
abbrev ModeIdx (M : ℕ) := Σ k : Fin (M + 1), Fin (modeBlockSize M k.1)

/-- Degree-grouped `TruncIdx M` equivalence with `CapIdxLE M`. -/
def degTruncEquiv (M : ℕ) : CapIdxLE M ≃ TruncIdx M :=
  (capIdxLEEquivSigma M).trans (Equiv.sigmaCongrRight fun n ↦ degIdxEquiv n.1)

/-- Fourier-mode-grouped `ModeIdx M` equivalence with `CapIdxLE M`. -/
def modeTruncEquiv (M : ℕ) : CapIdxLE M ≃ ModeIdx M where
  toFun idx :=
    ⟨⟨idx.1.k, Nat.lt_succ_of_le (idx.1.hk.trans idx.2)⟩,
      modeIdxEquiv M idx.1.k (idx.1.hk.trans idx.2) ⟨idx, rfl⟩⟩
  invFun p := ((modeIdxEquiv M p.1.1 (Nat.le_of_lt_succ p.1.2)).symm p.2).1
  left_inv idx := by
    let kFin : Fin (M + 1) := ⟨idx.1.k, Nat.lt_succ_of_le (idx.1.hk.trans idx.2)⟩
    have hinv := (modeIdxEquiv M kFin.1 (Nat.le_of_lt_succ kFin.2)).symm_apply_apply ⟨idx, rfl⟩
    exact congrArg Subtype.val hinv
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, q⟩
    let idxm := (modeIdxEquiv M k (Nat.le_of_lt_succ hk)).symm q
    have hkeq : idxm.1.1.k = k := idxm.2
    have h1 : modeIdxEquiv M k (Nat.le_of_lt_succ hk) idxm = q :=
      (modeIdxEquiv M k (Nat.le_of_lt_succ hk)).apply_symm_apply q
    refine Sigma.ext (Fin.ext hkeq) ?_
    have hfun : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ M) (hk₂ : k₂ ≤ M)
        (a : CapIdxMode M k₁) (b : CapIdxMode M k₂),
        k₁ = k₂ → a.1 = b.1 →
        (modeIdxEquiv M k₁ hk₁ a) ≍ (modeIdxEquiv M k₂ hk₂ b) := by
      rintro k₁ _ hk₁ hk₂ a b rfl hab
      have : a = b := Subtype.ext hab
      subst this; rfl
    exact (hfun _ (Nat.le_of_lt_succ hk) ⟨idxm.1, rfl⟩ idxm hkeq rfl).trans (heq_of_eq h1)

/-- Bijection between degree-grouped `TruncIdx M` and Fourier-mode-grouped `ModeIdx M`. -/
def degToModeEquiv (M : ℕ) : TruncIdx M ≃ ModeIdx M :=
  (degTruncEquiv M).symm.trans (modeTruncEquiv M)

/-- Zero-pad a `ModeVec K` into `ModeVec M` for `K ≤ M`, preserving all coefficients of degree
$\le K$. -/
def padModeVec {K M : ℕ} (_hKM : K ≤ M) (f : ModeVec K) : ModeVec M := fun k p ↦
  if hk : k ≤ K then
    if hdeg : modeEntryDeg k p.1 ≤ K then
      f k ⟨p.1, by
        by_cases hk0 : k = 0
        · simp [modeBlockSize_def, modeEntryDeg_def, hk0] at hdeg ⊢; omega
        · simp [modeBlockSize_def, modeEntryDeg_def, hk0] at hdeg ⊢; omega⟩
    else 0
  else 0

private lemma modeBlockSize_mono (k : ℕ) {K M : ℕ} (hKM : K ≤ M) :
    modeBlockSize K k ≤ modeBlockSize M k := by
  by_cases hk0 : k = 0 <;> simp [modeBlockSize_def, hk0] <;> omega

private lemma modeEntryDeg_le_iff_lt_modeBlockSize {k K M : ℕ} (hkK : k ≤ K) (_hKM : K ≤ M)
    (p : Fin (modeBlockSize M k)) :
    modeEntryDeg k p.1 ≤ K ↔ p.1 < modeBlockSize K k := by
  by_cases hk0 : k = 0
  · simp [modeEntryDeg_def, modeBlockSize_def, hk0]
  · simp [modeEntryDeg_def, modeBlockSize_def, hk0]; omega

theorem modeExpansion_padModeVec (α b : ℝ) {K M : ℕ} (hKM : K ≤ M) (f : ModeVec K)
    (x : EuclideanSpace ℝ (Fin 3)) :
    modeExpansion α b M (padModeVec hKM f) x = modeExpansion α b K f x := by
  rw [modeExpansion_def, modeExpansion_def]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hKM))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_filter_of_ne (p := fun p : Fin (modeBlockSize M k) ↦ p.1 < modeBlockSize K k)
      (fun p _ hp ↦ by
        by_contra hne
        have hnot : ¬ modeEntryDeg k p.1 ≤ K :=
          fun h ↦ hne ((modeEntryDeg_le_iff_lt_modeBlockSize hkK hKM p).mp h)
        exact hp (by simp [padModeVec, hkK, hnot]))]
    refine (Finset.sum_bij (fun (p : Fin (modeBlockSize M k)) hp ↦
        (⟨p.1, (Finset.mem_filter.mp hp).2⟩ : Fin (modeBlockSize K k)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun q _ ↦ ⟨⟨q.1, lt_of_lt_of_le q.2 (modeBlockSize_mono k hKM)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩)
      fun p hp ↦ ?_)
    have hlt : p.1 < modeBlockSize K k := (Finset.mem_filter.mp hp).2
    have hdeg : modeEntryDeg k p.1 ≤ K :=
      (modeEntryDeg_le_iff_lt_modeBlockSize hkK hKM p).mpr hlt
    simp only [padModeVec, hkK, ↓reduceDIte, hdeg]
  · intro k _ hnk
    have hknot : ¬ k ≤ K := fun h ↦ hnk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp [padModeVec, hknot]

theorem weightedModeExpansion_padModeVec (α : ℝ) (a : ℕ) {K M : ℕ} (hKM : K ≤ M)
    (f : ModeVec K) (x : EuclideanSpace ℝ (Fin 3)) :
    weightedModeExpansion α a M (padModeVec hKM f) x = weightedModeExpansion α a K f x := by
  simp [weightedModeExpansion_def, modeExpansion_padModeVec]

/-- Convert a Fourier-mode vector `f : ModeVec M` into a degree-grouped vector `TruncIdx M → ℝ`. -/
def modeToTruncVec (M : ℕ) (f : ModeVec M) : TruncIdx M → ℝ :=
  fun idx ↦ let p := degToModeEquiv M idx; f p.1.1 p.2

/-- Convert a degree-grouped vector `g : TruncIdx M → ℝ` into a Fourier-mode vector `ModeVec M`. -/
def truncToModeVec (M : ℕ) (g : TruncIdx M → ℝ) : ModeVec M :=
  fun k q ↦ if hk : k ≤ M then g ((degToModeEquiv M).symm ⟨⟨k, Nat.lt_succ_of_le hk⟩, q⟩) else 0

theorem modeToTruncVec_truncToModeVec (M : ℕ) (g : TruncIdx M → ℝ) :
    modeToTruncVec M (truncToModeVec M g) = g := by
  ext idx
  let p := degToModeEquiv M idx
  have hp : p.1.1 ≤ M := Nat.le_of_lt_succ p.1.2
  simp [modeToTruncVec, truncToModeVec, hp, p]

theorem truncToModeVec_modeToTruncVec (M : ℕ) (f : ModeVec M) {k : ℕ} (hk : k ≤ M)
    (q : Fin (modeBlockSize M k)) :
    truncToModeVec M (modeToTruncVec M f) k q = f k q := by
  simp only [truncToModeVec, hk, ↓reduceDIte, modeToTruncVec]
  rw [(degToModeEquiv M).apply_symm_apply]

private lemma capIdxLE_of_degTruncEquiv (M : ℕ) (idx : TruncIdx M) :
    ((degTruncEquiv M).symm idx).1.n = idx.1.1 ∧
    ((degTruncEquiv M).symm idx).1.k = ((degIdxEquiv idx.1.1).symm idx.2).1.k ∧
    ((degTruncEquiv M).symm idx).1.i = ((degIdxEquiv idx.1.1).symm idx.2).1.i := by
  rcases idx with ⟨⟨n, hn⟩, r⟩
  let c := (degTruncEquiv M).symm ⟨⟨n, hn⟩, r⟩
  have heq : (⟨⟨c.1.n, Nat.lt_succ_of_le c.2⟩,
      degIdxEquiv c.1.n ⟨c.1, rfl⟩⟩ : TruncIdx M) = ⟨⟨n, hn⟩, r⟩ :=
    (degTruncEquiv M).apply_symm_apply ⟨⟨n, hn⟩, r⟩
  have hcn : c.1.n = n := Fin.mk.inj (Sigma.ext_iff.mp heq).1
  have hr_heq : degIdxEquiv c.1.n ⟨c.1, rfl⟩ ≍ r := (Sigma.ext_iff.mp heq).2
  have hfun : ∀ {m₁ m₂ : ℕ} (a : CapIdxEq m₁) (b : CapIdxEq m₂),
      m₁ = m₂ → degIdxEquiv m₁ a ≍ degIdxEquiv m₂ b → a.1 = b.1 := by
    rintro m₁ _ a b rfl hab
    exact congrArg Subtype.val ((degIdxEquiv m₁).injective (eq_of_heq hab))
  have hc : c.1 = ((degIdxEquiv n).symm r).1 :=
    hfun ⟨c.1, rfl⟩ ((degIdxEquiv n).symm r) hcn
      (hr_heq.trans (heq_of_eq ((degIdxEquiv n).apply_symm_apply r).symm))
  exact ⟨hcn, congrArg CapIdx.k hc, congrArg CapIdx.i hc⟩

private lemma capIdxLE_of_modeTruncEquiv (M : ℕ) (c : CapIdxLE M) :
    (modeTruncEquiv M c).1.1 = c.1.k ∧
    modeEntryDeg (modeTruncEquiv M c).1.1 (modeTruncEquiv M c).2.1 = c.1.n ∧
    modeEntryParity (modeTruncEquiv M c).1.1 (modeTruncEquiv M c).2.1 = c.1.i := by
  rcases c with ⟨⟨n, k, i, hkn, hi0⟩, hnM⟩
  have hp1 : (modeTruncEquiv M ⟨⟨n, k, i, hkn, hi0⟩, hnM⟩).1.1 = k := rfl
  have hp2 : (modeTruncEquiv M ⟨⟨n, k, i, hkn, hi0⟩, hnM⟩).2 =
      modeIdxEquiv M k (hkn.trans hnM) ⟨⟨⟨n, k, i, hkn, hi0⟩, hnM⟩, rfl⟩ := rfl
  refine ⟨hp1, ?_, ?_⟩
  · by_cases hk0 : k = 0
    · subst hk0
      have hi : i = 0 := hi0 rfl
      subst hi
      simp only [hp1, hp2, modeEntryDeg_def, ↓reduceIte, modeIdxEquiv_zero_apply M n hnM]
    · have hk1 : 1 ≤ k := by omega
      simp only [hp1, hp2, modeEntryDeg_def, hk0, ↓reduceIte,
        modeIdxEquiv_pos_apply M k n i hk1 hkn hnM]
      have hi : i.1 ≤ 1 := Nat.le_of_lt_succ i.2
      omega
  · by_cases hk0 : k = 0
    · subst hk0
      have hi : i = 0 := hi0 rfl
      subst hi
      simp only [hp1, hp2, modeEntryParity_def, ↓reduceIte]
    · have hk1 : 1 ≤ k := by omega
      simp only [hp1, hp2, modeEntryParity_def, hk0, ↓reduceIte, Fin.ext_iff,
        modeIdxEquiv_pos_apply M k n i hk1 hkn hnM]
      have hi : i.1 ≤ 1 := Nat.le_of_lt_succ i.2
      omega

/-- Exact equality between `modeExpansion α a M f` and the degree-grouped dot product
`modeToTruncVec M f ⬝ᵥ capVecQTrunc α a M u` on $\mathbb{S}^2$. -/
theorem modeExpansion_eq_modeToTruncVec_dot (α a : ℝ) (M : ℕ) (f : ModeVec M) (u : S2) :
    modeExpansion α a M f (u : EuclideanSpace ℝ (Fin 3)) =
      modeToTruncVec M f ⬝ᵥ capVecQTrunc α a M u := by
  rw [modeExpansion_def]; unfold dotProduct
  rw [← Fin.sum_univ_eq_sum_range (f := fun k ↦ ∑ p : Fin (modeBlockSize M k),
      f k p * capFunQ α a (modeEntryDeg k p.1) k (modeEntryParity k p.1) (u : _)),
    ← Fintype.sum_sigma (f := fun p : ModeIdx M ↦
      f p.1.1 p.2 * capFunQ α a (modeEntryDeg p.1.1 p.2.1) p.1.1 (modeEntryParity p.1.1 p.2.1)
        (u : _)),
    ← (modeTruncEquiv M).sum_comp, ← (degTruncEquiv M).sum_comp]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hm := capIdxLE_of_modeTruncEquiv M c
  have heqv : degToModeEquiv M (degTruncEquiv M c) = modeTruncEquiv M c := by
    rw [degToModeEquiv, Equiv.trans_apply, (degTruncEquiv M).symm_apply_apply]
  have hd : (degTruncEquiv M c).1.1 = c.1.n ∧
      ((degIdxEquiv (degTruncEquiv M c).1.1).symm (degTruncEquiv M c).2).1.k = c.1.k ∧
      ((degIdxEquiv (degTruncEquiv M c).1.1).symm (degTruncEquiv M c).2).1.i = c.1.i := by
    have h0 := capIdxLE_of_degTruncEquiv M (degTruncEquiv M c)
    rw [(degTruncEquiv M).symm_apply_apply] at h0
    exact ⟨h0.1.symm, h0.2.1.symm, h0.2.2.symm⟩
  simp only [modeToTruncVec, capVecQTrunc, capVecQ_apply]
  congr 1
  · exact congrArg (fun p : ModeIdx M ↦ f p.1.1 p.2) heqv.symm
  · rw [hm.2.1, hm.2.2, hm.1, hd.2.1, hd.2.2, hd.1]

theorem modeExpansion_truncToModeVec_dot (α a : ℝ) (M : ℕ) (g : TruncIdx M → ℝ) (u : S2) :
    modeExpansion α a M (truncToModeVec M g) (u : EuclideanSpace ℝ (Fin 3)) =
      g ⬝ᵥ capVecQTrunc α a M u := by
  rw [modeExpansion_eq_modeToTruncVec_dot, modeToTruncVec_truncToModeVec]

theorem degSupported_modeToTruncVec_padModeVec {K M : ℕ} (hKM : K ≤ M) (f : ModeVec K) :
    DegSupported K (modeToTruncVec M (padModeVec hKM f)) := by
  intro idx hidx
  have hd := capIdxLE_of_degTruncEquiv M idx
  have hm := capIdxLE_of_modeTruncEquiv M ((degTruncEquiv M).symm idx)
  simp only [modeToTruncVec, degToModeEquiv, Equiv.trans_apply]
  have hgt : K < modeEntryDeg (modeTruncEquiv M ((degTruncEquiv M).symm idx)).1.1
      (modeTruncEquiv M ((degTruncEquiv M).symm idx)).2.1 := by
    rw [hm.2.1, hd.1]; exact hidx
  by_cases hk : (modeTruncEquiv M ((degTruncEquiv M).symm idx)).1.1 ≤ K
  · have hnot : ¬ modeEntryDeg (modeTruncEquiv M ((degTruncEquiv M).symm idx)).1.1
        (modeTruncEquiv M ((degTruncEquiv M).symm idx)).2.1 ≤ K := by omega
    simp only [padModeVec, hk, ↓reduceDIte, hnot]
  · simp [padModeVec, hk]

/-- Variable-coefficient multiplication matrix in Fourier-mode ordering on `ModeIdx M`. -/
noncomputable def opVarCoeffModeMat (α a : ℝ) (Nv M : ℕ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) : Matrix (ModeIdx M) (ModeIdx M) ℝ :=
  (opClenshawMat α a Nv M v).submatrix (degToModeEquiv M).symm (degToModeEquiv M).symm

/-- Variable-coefficient multiplication action on `ModeVec M` induced by finite-matrix operator
Clenshaw (§4.6, §5.2). -/
noncomputable def opVarCoeffMulVec (α a : ℝ) (Nv M : ℕ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (f : ModeVec M) : ModeVec M :=
  truncToModeVec M (opClenshawMat α a Nv M v *ᵥ modeToTruncVec M f)

theorem opVarCoeffModeMat_mulVec_eq {α a : ℝ} (Nv M : ℕ)
    (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ) (f : ModeVec M) {k : ℕ} (hk : k ≤ M)
    (q : Fin (modeBlockSize M k)) :
    (opVarCoeffModeMat α a Nv M v *ᵥ fun p : ModeIdx M ↦ f p.1.1 p.2)
        ⟨⟨k, Nat.lt_succ_of_le hk⟩, q⟩ =
      opVarCoeffMulVec α a Nv M v f k q := by
  simp only [opVarCoeffModeMat, opVarCoeffMulVec, truncToModeVec, hk, ↓reduceDIte,
    Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [← (degToModeEquiv M).sum_comp]
  exact Finset.sum_congr rfl fun idx _ ↦ by simp [modeToTruncVec]

/-- Exact variable-coefficient multiplication theorem in Fourier-mode ordering (§4.6 / §5.2):
for `f : ModeVec K` and `Nv + K ≤ M`, `opVarCoeffMulVec` computes the exact product
`v(u) * f(u)` on $\mathbb{S}^2$. -/
theorem opVarCoeffMulVec_action {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {Nv K M : ℕ} (hdeg : Nv + K ≤ M) (v : ∀ n : ℕ, Fin (2 * n + 1) → ℝ)
    (f : ModeVec K) (u : S2) :
    modeExpansion α a M (opVarCoeffMulVec α a Nv M v (padModeVec (by omega : K ≤ M) f))
        (u : EuclideanSpace ℝ (Fin 3)) =
      (∑ n ∈ Finset.range (Nv + 1), v n ⬝ᵥ capVecQ α a n u) *
        modeExpansion α a K f (u : EuclideanSpace ℝ (Fin 3)) := by
  rw [opVarCoeffMulVec, modeExpansion_truncToModeVec_dot,
    opClenshawMat_action hα0 hα1 ha hdeg v (degSupported_modeToTruncVec_padModeVec _ f) u,
    ← modeExpansion_eq_modeToTruncVec_dot α a M (padModeVec (by omega : K ≤ M) f) u,
    modeExpansion_padModeVec]

end Papers.arxiv_2012_11493
