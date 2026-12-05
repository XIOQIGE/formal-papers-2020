module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Vladimir Belavin, Gleb
   Koshevoy, "Periods of the multiple Berglund–Hübsch–Krawitz mirrors", arXiv:2012.03320
   (arXiv:2012.03320v2), https://arxiv.org/abs/2012.03320, DOI:
   https://doi.org/10.1007/s11005-021-01439-5. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03320.KrawitzDuality
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Berglund–Hübsch–Krawitz Period Series, Euler–Gamma Integrals, and Polydisc Convergence

Resonance exponent cones $\Sigma_{\vec{\mu}}$, rational inverse characterizations and Belavin–Eremin
linear systems, Euler–Gamma period coefficients $C(\{m_l\})$, positive-orthant monomial Euler–Gamma
integrals for diagonal invertible potentials, formal multivariate power series periods, and analytic
`tsum` period convergence on positive-radius polydiscs, formalized from `arXiv:2012.03320v2`
(`revised_version.tex`, Section 3) under standard Lean axioms.

## Main declarations

- **Resonance exponent cone $\Sigma_{\vec{\mu}}$ and rational inverse system**:
  - `periodExponentCone`, `mem_periodExponentCone_iff`, `zero_mem_periodExponentCone_zero`,
    `mem_periodExponentCone_iff_invExponentMatrix`, `periodExponentCone_witness_unique`,
    `sum_bhkPairing_eq_of_transpose_cone_eq`.
- **Gamma arguments, positivity guards, and coefficient product $C(\{m_l\})$**:
  - `periodGammaArg`, `periodGammaArg_transpose`, `periodGammaArg_eq_sum_add_of_cone_eq`,
    `periodGammaArg_pos_of_cone`, `periodGammaArg_pos_zero_of_hasPositiveRationalWeights_transpose`,
    `periodGammaArg_transpose_pos_zero_of_hasPositiveRationalWeights`,
    `periodGammaCoeffReal`, `periodGammaCoeff`, `ofReal_periodGammaCoeffReal`,
    `periodGammaCoeffReal_pos`, `periodExponentCone_and_coeff_eq_of_mul_inv_eq`.
- **Multinomial deformation expansion and positive-orthant Euler–Gamma integrals**:
  - `prod_monomialProd_pow`, `sum_smul_monomialProd_pow`,
    `inv_factorial_smul_sum_monomialProd_pow`, `integral_exp_neg_pow_mul_pow_Ioi`,
    `invExponentMatrix_diagonal`, `periodGammaArg_diagonal`, `periodGammaCoeffReal_diagonal`,
    `integral_orthant_exp_neg_diagonal_mul_monomialProd`,
    `integral_orthant_exp_neg_diagonal_deformedMonomial`.
- **Formal `MvPowerSeries`, analytic `tsum` periods, coincidence, and polydisc summability**:
  - `bhkPeriodPowerSeries`, `coeff_bhkPeriodPowerSeries`, `bhkPeriodTerm`, `bhkPeriodAnalytic`,
    `bhkPeriodPowerSeries_eq_of_mul_inv_eq`, `bhkPeriodTerm_eq_of_mul_inv_eq`,
    `bhkPeriodAnalytic_eq_of_mul_inv_eq`, `norm_bhkPeriodTerm_le_of_le_one`,
    `summable_norm_bhkPeriodTerm_of_norm_lt`, `summable_bhkPeriodTerm_of_norm_lt`,
    `summable_bhkPeriodTerm_of_gammaArg_pos`, `quinticFermat_fundamentalPeriod_witness`.

## Source correspondence

Specification file: `revised_version.tex`, Section 3.

- Unnumbered display equations (L395, L439–449) and `\label{period}` (L451–453):
  `sum_smul_monomialProd_pow`, `inv_factorial_smul_sum_monomialProd_pow`,
  `integral_exp_neg_pow_mul_pow_Ioi`, `integral_orthant_exp_neg_diagonal_mul_monomialProd`,
  `integral_orthant_exp_neg_diagonal_deformedMonomial`, `periodGammaArg`, `periodGammaCoeffReal`,
  `periodGammaCoeff`.
- Unnumbered display equation (L463–465) and `\label{m_r}` (L559–561):
  `periodExponentCone`, `mem_periodExponentCone_iff`,
  `mem_periodExponentCone_iff_invExponentMatrix`, `periodExponentCone_witness_unique`.
- `\label{R-B}` (L532–534), `\label{period1}` (L547–551), `\label{period11}` (L553–556),
  `\label{system1}` (L567–569), and `\label{system2}` (L571–573):
  `periodGammaArg_transpose`, `sum_bhkPairing_eq_of_transpose_cone_eq`,
  `periodExponentCone_and_coeff_eq_of_mul_inv_eq`, `bhkPeriodPowerSeries`, `bhkPeriodTerm`,
  `bhkPeriodAnalytic`, `bhkPeriodPowerSeries_eq_of_mul_inv_eq`,
  `bhkPeriodAnalytic_eq_of_mul_inv_eq`, `summable_bhkPeriodTerm_of_norm_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03320

open Matrix MvPolynomial MeasureTheory

section PeriodExponentCone

/-- Resonance exponent cone $\Sigma_{\vec{\mu}}$ of multi-indices $m : \kappa \to \mathbb{N}$
admitting a non-negative integer vector $n : \iota \to \mathbb{N}$ such that
$\sum_{l \in \kappa} m_l S_{l, j} = \mu_j + \sum_{k \in \iota} n_k M_{k, j}$ for every
coordinate $j \in \iota$. -/
def periodExponentCone {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι ι ℕ)
    (S : κ → ι → ℕ) (μ : ι → ℕ) : Set (κ → ℕ) :=
  {m : κ → ℕ | ∃ n : ι → ℕ, ∀ j : ι, ∑ l : κ, m l * S l j = μ j + ∑ k : ι, n k * M k j}

/-- Definitional formula for `periodExponentCone`. -/
theorem periodExponentCone_def {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι ι ℕ)
    (S : κ → ι → ℕ) (μ : ι → ℕ) :
    periodExponentCone M S μ =
      {m : κ → ℕ | ∃ n : ι → ℕ, ∀ j : ι, ∑ l : κ, m l * S l j = μ j + ∑ k : ι, n k * M k j} := by
  rfl

@[simp, grind =]
theorem mem_periodExponentCone_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι ι ℕ)
    (S : κ → ι → ℕ) (μ : ι → ℕ) (m : κ → ℕ) :
    m ∈ periodExponentCone M S μ ↔
      ∃ n : ι → ℕ, ∀ j : ι, ∑ l : κ, m l * S l j = μ j + ∑ k : ι, n k * M k j := Iff.rfl

/-- The zero multi-index belongs to the fundamental resonance cone `periodExponentCone M S 0`. -/
theorem zero_mem_periodExponentCone_zero {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι ι ℕ)
    (S : κ → ι → ℕ) : (0 : κ → ℕ) ∈ periodExponentCone M S 0 := ⟨0, fun _ ↦ by simp⟩

/-- For non-singular $M$, a tuple $n : \iota \to \mathbb{N}$ witnesses the resonance relation
$\sum_l m_l S_{l, j} = \mu_j + \sum_k n_k M_{k, j}$ for all $j$ iff multiplying
$(\sum_l m_l S_{l, \cdot} - \mu)$ on the right by $B = M_{\mathbb{Q}}^{-1}$ recovers $n$. -/
theorem mem_periodExponentCone_iff_invExponentMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {M : Matrix ι ι ℕ} (hM : M.IsNonsingularExponent) (S : κ → ι → ℕ) (μ : ι → ℕ)
    (m : κ → ℕ) (n : ι → ℕ) :
    (∀ j : ι, ∑ l : κ, m l * S l j = μ j + ∑ k : ι, n k * M k j) ↔
      ∀ i : ι, ∑ j : ι,
        (((∑ l : κ, m l * S l j : ℕ) : ℚ) - (μ j : ℚ)) * invExponentMatrix M j i = (n i : ℚ) := by
  refine ⟨fun h i ↦ ?_, fun hinv j ↦ ?_⟩
  · have hsub : ∀ j : ι, ((∑ l : κ, m l * S l j : ℕ) : ℚ) - (μ j : ℚ) =
        ∑ k : ι, (n k : ℚ) * (M k j : ℚ) := fun j ↦ by
      have hj : ((∑ l : κ, m l * S l j : ℕ) : ℚ) =
          (μ j : ℚ) + ∑ k : ι, (n k : ℚ) * (M k j : ℚ) := by exact_mod_cast h j
      linarith
    simp_rw [hsub, Finset.sum_mul]; rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_mul_invExponentMatrix_eq hM]; simp
  · have hj : ∑ i : ι, (n i : ℚ) * (M i j : ℚ) =
        ((∑ l : κ, m l * S l j : ℕ) : ℚ) - (μ j : ℚ) := by
      simp_rw [← hinv, Finset.sum_mul]; rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum, sum_invExponentMatrix_mul_eq hM]; simp
    have hq : ((∑ l : κ, m l * S l j : ℕ) : ℚ) = ((μ j + ∑ k : ι, n k * M k j : ℕ) : ℚ) := by
      push_cast at hj ⊢; linarith
    exact_mod_cast hq

/-- Uniqueness of the resonance witness $n : \iota \to \mathbb{N}$ for non-singular $M$. -/
theorem periodExponentCone_witness_unique {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {M : Matrix ι ι ℕ} (hM : M.IsNonsingularExponent) {S : κ → ι → ℕ} {μ : ι → ℕ} {m : κ → ℕ}
    {n₁ n₂ : ι → ℕ}
    (hn₁ : ∀ j : ι, ∑ l : κ, m l * S l j = μ j + ∑ k : ι, n₁ k * M k j)
    (hn₂ : ∀ j : ι, ∑ l : κ, m l * S l j = μ j + ∑ k : ι, n₂ k * M k j) : n₁ = n₂ := by
  have h₁ := (mem_periodExponentCone_iff_invExponentMatrix hM S μ m n₁).mp hn₁
  have h₂ := (mem_periodExponentCone_iff_invExponentMatrix hM S μ m n₂).mp hn₂
  ext i; exact_mod_cast (h₁ i).symm.trans (h₂ i)

/-- Belavin–Eremin pairing linear system for mirror resonance relations: if $M$ is non-singular and
$\sum_r m_r T_{r, j} = \mu_j + \sum_k n_k (M^{\mathsf{T}})_{k, j}$ for all $j$, then pairing against
any $S : \iota \to \mathbb{Z}$ yields
$\sum_r m_r (S, T_r)_M = (S, \mu)_M + \sum_i S_i n_i$. -/
theorem sum_bhkPairing_eq_of_transpose_cone_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {M : Matrix ι ι ℕ} (hM : M.IsNonsingularExponent) {T : κ → ι → ℕ} {μ : ι → ℕ}
    {m : κ → ℕ} {n : ι → ℕ}
    (hcone : ∀ j : ι, ∑ r : κ, m r * T r j = μ j + ∑ k : ι, n k * Mᵀ k j) (S : ι → ℤ) :
    ∑ r : κ, (m r : ℚ) * bhkPairing M S (Int.ofNat ∘ T r) =
      bhkPairing M S (Int.ofNat ∘ μ) + ∑ i : ι, (S i : ℚ) * (n i : ℚ) := by
  have hcone_q : ∀ j : ι, ∑ r : κ, (m r : ℚ) * (T r j : ℚ) =
      (μ j : ℚ) + ∑ k : ι, (n k : ℚ) * (M j k : ℚ) := fun j ↦ by
    have hj : ((∑ r : κ, m r * T r j : ℕ) : ℚ) = ((μ j + ∑ k : ι, n k * Mᵀ k j : ℕ) : ℚ) := by
      exact_mod_cast hcone j
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, transpose_apply] using hj
  calc
    ∑ r : κ, (m r : ℚ) * bhkPairing M S (Int.ofNat ∘ T r)
      = ∑ i : ι, ∑ j : ι, invExponentMatrix M i j * (S i : ℚ) *
          ∑ r : κ, (m r : ℚ) * (T r j : ℚ) := by
        simp_rw [bhkPairing_def, Function.comp_apply, Int.ofNat_eq_natCast, Int.cast_natCast,
          Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = bhkPairing M S (Int.ofNat ∘ μ) + ∑ i : ι, (S i : ℚ) * ∑ k : ι, (n k : ℚ) *
            ∑ j : ι, invExponentMatrix M i j * (M j k : ℚ) := by
        simp_rw [hcone_q, mul_add, Finset.sum_add_distrib, bhkPairing_def, Function.comp_apply,
          Int.ofNat_eq_natCast, Int.cast_natCast]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = bhkPairing M S (Int.ofNat ∘ μ) + ∑ i : ι, (S i : ℚ) * (n i : ℚ) := by
        simp_rw [sum_invExponentMatrix_mul_eq hM]; simp

end PeriodExponentCone

section PeriodGammaCoeff

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- $i$-th rational Euler–Gamma argument $\sum_j (\sum_l m_l S_{l, j} + 1) B_{j, i} \in \mathbb{Q}$
of the BHK period expansion. -/
noncomputable def periodGammaArg (M : Matrix ι ι ℕ) (S : κ → ι → ℕ) (m : κ → ℕ) (i : ι) : ℚ :=
  ∑ j : ι, (((∑ l : κ, m l * S l j : ℕ) : ℚ) + 1) * invExponentMatrix M j i

/-- Definitional formula for `periodGammaArg`. -/
theorem periodGammaArg_def (M : Matrix ι ι ℕ) (S : κ → ι → ℕ) (m : κ → ℕ) (i : ι) :
    periodGammaArg M S m i =
      ∑ j : ι, (((∑ l : κ, m l * S l j : ℕ) : ℚ) + 1) * invExponentMatrix M j i := by rfl

/-- At $m = 0$, `periodGammaArg M S 0 i` equals the dual rational weight $(q_M^\vee)_i$. -/
theorem periodGammaArg_zero (M : Matrix ι ι ℕ) (S : κ → ι → ℕ) (i : ι) :
    periodGammaArg M S 0 i = M.dualRationalWeight i := by simp [periodGammaArg_def]

/-- Mirror Gamma argument formula for $M^{\mathsf{T}}$:
$\sum_j (\sum_r m_r T_{r, j} + 1) (B^{\mathsf{T}})_{j, i} =
\sum_j (\sum_r m_r T_{r, j} + 1) B_{i, j}$. -/
@[simp]
theorem periodGammaArg_transpose (M : Matrix ι ι ℕ) (T : κ → ι → ℕ) (m : κ → ℕ) (i : ι) :
    periodGammaArg Mᵀ T m i =
      ∑ j : ι, (((∑ r : κ, m r * T r j : ℕ) : ℚ) + 1) * invExponentMatrix M i j := by
  simp_rw [periodGammaArg_def, invExponentMatrix_transpose, transpose_apply]

/-- Decomposition of `periodGammaArg` on the resonance cone $\Sigma_{\vec{\mu}}$ into the base shift
$\sum_j (\mu_j + 1) B_{j, i}$ plus the non-negative integer witness $n_i$. -/
theorem periodGammaArg_eq_sum_add_of_cone_eq {M : Matrix ι ι ℕ} (hM : M.IsNonsingularExponent)
    {S : κ → ι → ℕ} {μ : ι → ℕ} {m : κ → ℕ} {n : ι → ℕ}
    (hcone : ∀ j : ι, ∑ l : κ, m l * S l j = μ j + ∑ k : ι, n k * M k j) (i : ι) :
    periodGammaArg M S m i =
      (∑ j : ι, ((μ j : ℚ) + 1) * invExponentMatrix M j i) + (n i : ℚ) := by
  rw [periodGammaArg_def, ← (mem_periodExponentCone_iff_invExponentMatrix hM S μ m n).mp hcone i,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Strict positivity guard for `periodGammaArg` on `periodExponentCone M S μ`: whenever the base
shift $\sum_j (\mu_j + 1) B_{j, i}$ is strictly positive, every Gamma argument in the cone is
strictly positive and hence avoids all non-positive poles of $\Gamma$. -/
theorem periodGammaArg_pos_of_cone {M : Matrix ι ι ℕ} (hM : M.IsNonsingularExponent)
    {S : κ → ι → ℕ} {μ : ι → ℕ} {m : κ → ℕ} (hm : m ∈ periodExponentCone M S μ)
    (hμ_pos : ∀ i : ι, 0 < ∑ j : ι, ((μ j : ℚ) + 1) * invExponentMatrix M j i) (i : ι) :
    0 < periodGammaArg M S m i := by
  obtain ⟨n, hn⟩ := hm
  rw [periodGammaArg_eq_sum_add_of_cone_eq hM hn]
  exact add_pos_of_pos_of_nonneg (hμ_pos i) (Nat.cast_nonneg (n i))

/-- Strict positivity of fundamental-period ($\mu = 0$) Gamma arguments when $M^{\mathsf{T}}$ has
positive rational weights. -/
theorem periodGammaArg_pos_zero_of_hasPositiveRationalWeights_transpose {M : Matrix ι ι ℕ}
    (hMt : (Mᵀ).HasPositiveRationalWeights) {S : κ → ι → ℕ} {m : κ → ℕ}
    (hm : m ∈ periodExponentCone M S 0) (i : ι) : 0 < periodGammaArg M S m i := by
  refine periodGammaArg_pos_of_cone
    ((isNonsingularExponent_transpose_iff M).mp hMt.isNonsingularExponent) hm (fun k ↦ ?_) i
  simpa only [Pi.zero_apply, Nat.cast_zero, zero_add, one_mul, sum_invExponentMatrix_left,
    dualRationalWeight_def] using (hasPositiveRationalWeights_iff Mᵀ).mp hMt |>.2 k

/-- Strict positivity of mirror fundamental-period ($\mu = 0$) Gamma arguments for $M^{\mathsf{T}}$
when $M$ has positive rational weights. -/
theorem periodGammaArg_transpose_pos_zero_of_hasPositiveRationalWeights {M : Matrix ι ι ℕ}
    (hM : M.HasPositiveRationalWeights) {T : κ → ι → ℕ} {m : κ → ℕ}
    (hm : m ∈ periodExponentCone Mᵀ T 0) (i : ι) : 0 < periodGammaArg Mᵀ T m i :=
  periodGammaArg_pos_zero_of_hasPositiveRationalWeights_transpose
    (by simpa only [transpose_transpose] using hM) hm i

/-- Real Euler–Gamma product coefficient
$C_{\mathbb{R}}(\{m_l\}) = \prod_{i \in \iota} \Gamma(\mathrm{periodGammaArg}_{M, S}(m)_i)
\in \mathbb{R}$. -/
noncomputable def periodGammaCoeffReal (M : Matrix ι ι ℕ) (S : κ → ι → ℕ) (m : κ → ℕ) : ℝ :=
  ∏ i : ι, Real.Gamma (periodGammaArg M S m i : ℝ)

/-- Definitional formula for `periodGammaCoeffReal`. -/
theorem periodGammaCoeffReal_def (M : Matrix ι ι ℕ) (S : κ → ι → ℕ) (m : κ → ℕ) :
    periodGammaCoeffReal M S m = ∏ i : ι, Real.Gamma (periodGammaArg M S m i : ℝ) := by rfl

/-- Complex Euler–Gamma product coefficient
$C(\{m_l\}) = \prod_{i \in \iota} \Gamma(\mathrm{periodGammaArg}_{M, S}(m)_i) \in \mathbb{C}$. -/
noncomputable def periodGammaCoeff (M : Matrix ι ι ℕ) (S : κ → ι → ℕ) (m : κ → ℕ) : ℂ :=
  ∏ i : ι, Complex.Gamma (periodGammaArg M S m i : ℂ)

/-- Definitional formula for `periodGammaCoeff`. -/
theorem periodGammaCoeff_def (M : Matrix ι ι ℕ) (S : κ → ι → ℕ) (m : κ → ℕ) :
    periodGammaCoeff M S m = ∏ i : ι, Complex.Gamma (periodGammaArg M S m i : ℂ) := by rfl

@[simp, norm_cast]
theorem ofReal_periodGammaCoeffReal (M : Matrix ι ι ℕ) (S : κ → ι → ℕ) (m : κ → ℕ) :
    ((periodGammaCoeffReal M S m : ℝ) : ℂ) = periodGammaCoeff M S m := by
  rw [periodGammaCoeffReal_def, periodGammaCoeff_def, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [← Complex.Gamma_ofReal, Complex.ofReal_ratCast]

/-- Strict positivity of `periodGammaCoeffReal M S m` whenever all Gamma arguments are positive. -/
theorem periodGammaCoeffReal_pos {M : Matrix ι ι ℕ} {S : κ → ι → ℕ} {m : κ → ℕ}
    (hpos : ∀ i : ι, 0 < periodGammaArg M S m i) : 0 < periodGammaCoeffReal M S m := by
  rw [periodGammaCoeffReal_def]
  exact Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (Rat.cast_pos.mpr (hpos i))

/-- Non-vanishing of `periodGammaCoeff M S m` whenever all Gamma arguments are positive. -/
theorem periodGammaCoeff_ne_zero {M : Matrix ι ι ℕ} {S : κ → ι → ℕ} {m : κ → ℕ}
    (hpos : ∀ i : ι, 0 < periodGammaArg M S m i) : periodGammaCoeff M S m ≠ 0 := by
  rw [← ofReal_periodGammaCoeffReal, Complex.ofReal_ne_zero]
  exact (periodGammaCoeffReal_pos hpos).ne'

/-- Complex norm of `periodGammaCoeff M S m` equals `periodGammaCoeffReal M S m` when all Gamma
arguments are positive. -/
theorem norm_periodGammaCoeff_of_pos {M : Matrix ι ι ℕ} {S : κ → ι → ℕ} {m : κ → ℕ}
    (hpos : ∀ i : ι, 0 < periodGammaArg M S m i) :
    ‖periodGammaCoeff M S m‖ = periodGammaCoeffReal M S m := by
  rw [← ofReal_periodGammaCoeffReal, Complex.norm_of_nonneg (periodGammaCoeffReal_pos hpos).le]

private lemma sum_weighted_invExponentMatrix_eq {M₁ M₂ : Matrix ι ι ℕ} {S₁ S₂ : κ → ι → ℕ}
    (hS : ∀ (r : κ) (i : ι), ∑ j : ι, (S₁ r j : ℚ) * invExponentMatrix M₁ j i =
      ∑ j : ι, (S₂ r j : ℚ) * invExponentMatrix M₂ j i) (m : κ → ℕ) (i : ι) :
    ∑ j : ι, ((∑ r : κ, m r * S₁ r j : ℕ) : ℚ) * invExponentMatrix M₁ j i =
      ∑ j : ι, ((∑ r : κ, m r * S₂ r j : ℕ) : ℚ) * invExponentMatrix M₂ j i := by
  have expand : ∀ (S : κ → ι → ℕ) (M : Matrix ι ι ℕ),
      ∑ j : ι, ((∑ r : κ, m r * S r j : ℕ) : ℚ) * invExponentMatrix M j i =
        ∑ r : κ, (m r : ℚ) * ∑ j : ι, (S r j : ℚ) * invExponentMatrix M j i := fun S M ↦ by
    push_cast; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [expand S₁ M₁, expand S₂ M₂]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hS r i]

/-- **Coincidence of resonance cones, Gamma arguments, and Gamma coefficients**: if two
non-singular exponent matrices $M_1, M_2$ have equal column sums of $B_1, B_2$, equal transformed
deformation vectors $S_r B_1 = S_r B_2$, and equal transformed chiral shifts
$\mu_1 B_1 = \mu_2 B_2$, then their resonance cones $\Sigma_{\vec{\mu}}$, Gamma arguments, and
Euler–Gamma coefficients coincide identically. -/
theorem periodExponentCone_and_coeff_eq_of_mul_inv_eq {M₁ M₂ : Matrix ι ι ℕ}
    (hM₁ : M₁.IsNonsingularExponent) (hM₂ : M₂.IsNonsingularExponent) {S₁ S₂ : κ → ι → ℕ}
    {μ₁ μ₂ : ι → ℕ}
    (h1 : ∀ i : ι, ∑ j : ι, invExponentMatrix M₁ j i = ∑ j : ι, invExponentMatrix M₂ j i)
    (hS : ∀ (r : κ) (i : ι), ∑ j : ι, (S₁ r j : ℚ) * invExponentMatrix M₁ j i =
      ∑ j : ι, (S₂ r j : ℚ) * invExponentMatrix M₂ j i)
    (hμ : ∀ i : ι, ∑ j : ι, (μ₁ j : ℚ) * invExponentMatrix M₁ j i =
      ∑ j : ι, (μ₂ j : ℚ) * invExponentMatrix M₂ j i) :
    periodExponentCone M₁ S₁ μ₁ = periodExponentCone M₂ S₂ μ₂ ∧
      (∀ m : κ → ℕ, ∀ i : ι, periodGammaArg M₁ S₁ m i = periodGammaArg M₂ S₂ m i) ∧
      ∀ m : κ → ℕ, periodGammaCoeff M₁ S₁ m = periodGammaCoeff M₂ S₂ m := by
  have harg : ∀ m : κ → ℕ, ∀ i : ι, periodGammaArg M₁ S₁ m i = periodGammaArg M₂ S₂ m i :=
    fun m i ↦ by
      simp_rw [periodGammaArg_def, add_mul, one_mul, Finset.sum_add_distrib]
      rw [sum_weighted_invExponentMatrix_eq hS m i, h1 i]
  refine ⟨?_, harg, fun m ↦ by simp_rw [periodGammaCoeff_def, harg m]⟩
  ext m; rw [mem_periodExponentCone_iff, mem_periodExponentCone_iff]
  refine exists_congr fun n ↦ ?_
  rw [mem_periodExponentCone_iff_invExponentMatrix hM₁,
    mem_periodExponentCone_iff_invExponentMatrix hM₂]
  refine forall_congr' fun i ↦ ?_
  simp_rw [sub_mul, Finset.sum_sub_distrib]; rw [sum_weighted_invExponentMatrix_eq hS m i, hμ i]

end PeriodGammaCoeff

section EulerGammaOrthantIntegral

/-- Product of powers of coordinate monomials combines exponent vectors linearly:
$\prod_{l \in \kappa} (\prod_{j \in \iota} X_j^{S_{l, j}})^{m_l} =
\prod_{j \in \iota} X_j^{\sum_l m_l S_{l, j}}$. -/
theorem prod_monomialProd_pow {ι κ : Type*} [Fintype ι] [Fintype κ] (R : Type*) [CommSemiring R]
    (S : κ → ι → ℕ) (m : κ → ℕ) :
    ∏ l : κ, monomialProd R (S l) ^ m l = monomialProd R (fun j ↦ ∑ l : κ, m l * S l j) := by
  simp_rw [monomialProd_def, ← Finset.prod_pow, ← pow_mul, mul_comm (S _ _) (m _)]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ ↦
    Finset.prod_pow_eq_pow_sum Finset.univ (fun l ↦ m l * S l j) (X j)

/-- Algebraic multinomial expansion of the $N$-th power of the deformation potential
$(\sum_{l \in \kappa} \varphi_l e_l(X))^N$ over `Finset.piAntidiag`. -/
theorem sum_smul_monomialProd_pow {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [CommSemiring R] (S : κ → ι → ℕ) (φ : κ → R) (N : ℕ) :
    (∑ l : κ, φ l • monomialProd R (S l)) ^ N =
      ∑ m ∈ Finset.piAntidiag Finset.univ N,
        ((Nat.multinomial Finset.univ m : R) * ∏ l : κ, φ l ^ m l) •
          monomialProd R (fun j ↦ ∑ l : κ, m l * S l j) := by
  have hsmul : ∀ (c : R) (p : MvPolynomial ι R), c • p = C c * p := fun c p ↦ by
    rw [Algebra.smul_def, algebraMap_eq]
  rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun l : κ ↦ φ l • monomialProd R (S l)) N]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [hsmul, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, prod_monomialProd_pow,
    ← mul_assoc, map_mul, map_natCast]

/-- Factorial-divided multinomial expansion of $\frac{1}{N!} (\sum_{l \in \kappa} \varphi_l e_l)^N$
over any characteristic-zero field, producing the BHK deformation weights
$\prod_{l \in \kappa} \varphi_l^{m_l} / m_l!$. -/
theorem inv_factorial_smul_sum_monomialProd_pow {ι κ K : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [Field K] [CharZero K] (S : κ → ι → ℕ) (φ : κ → K) (N : ℕ) :
    ((N.factorial : K)⁻¹) • (∑ l : κ, φ l • monomialProd K (S l)) ^ N =
      ∑ m ∈ Finset.piAntidiag Finset.univ N,
        (∏ l : κ, φ l ^ m l / ((m l).factorial : K)) •
          monomialProd K (fun j ↦ ∑ l : κ, m l * S l j) := by
  rw [sum_smul_monomialProd_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hsum : ∑ l : κ, m l = N := (Finset.mem_piAntidiag.mp hm).1
  have hspec : (∏ l : κ, ((m l).factorial : K)) * (Nat.multinomial Finset.univ m : K) =
      (N.factorial : K) := by
    exact_mod_cast (Nat.multinomial_spec Finset.univ m).trans (by rw [hsum])
  have hprod_ne : (∏ l : κ, ((m l).factorial : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m l))
  have hN_ne : (N.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [smul_smul, Finset.prod_div_distrib]; congr 1; rw [eq_div_iff hprod_ne]
  calc
    (N.factorial : K)⁻¹ * ((Nat.multinomial Finset.univ m : K) * ∏ l : κ, φ l ^ m l) *
        ∏ l : κ, ((m l).factorial : K)
      = (N.factorial : K)⁻¹ *
          ((∏ l : κ, ((m l).factorial : K)) * (Nat.multinomial Finset.univ m : K)) *
          ∏ l : κ, φ l ^ m l := by ring
    _ = ∏ l : κ, φ l ^ m l := by rw [hspec, inv_mul_cancel₀ hN_ne, one_mul]

/-- One-dimensional positive-half-line monomial Euler–Gamma integral: for integers $a \ge 1$ and
$p \ge 0$, $\int_0^\infty e^{-x^a} x^p \, dx = a^{-1} \Gamma((p + 1) / a)$. -/
theorem integral_exp_neg_pow_mul_pow_Ioi {a : ℕ} (ha : 1 ≤ a) (p : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ a)) * (x ^ p : ℝ) =
      (a : ℝ)⁻¹ * Real.Gamma (((p : ℝ) + 1) / (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  let s : ℝ := ((p : ℝ) + 1) / (a : ℝ)
  have hs_pos : 0 < s := div_pos (by positivity) ha_pos
  let g : ℝ → ℝ := fun y ↦ Real.exp (-y) * y ^ (s - 1)
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), ((a : ℝ) * x ^ ((a : ℝ) - 1)) • g (x ^ (a : ℝ)) =
      (a : ℝ) * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ a)) * (x ^ p : ℝ) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : (0 : ℝ) < x := hx
    dsimp only [g]; rw [smul_eq_mul, ← Real.rpow_mul hx_pos.le, Real.rpow_natCast x a]
    have hexp : ((a : ℝ) - 1) + (a : ℝ) * (s - 1) = (p : ℝ) := by
      have hmul : (a : ℝ) * s = (p : ℝ) + 1 := mul_div_cancel₀ _ ha_pos.ne'; linarith
    calc
      (a : ℝ) * x ^ ((a : ℝ) - 1) * (Real.exp (-(x ^ a)) * x ^ ((a : ℝ) * (s - 1)))
        = (a : ℝ) * (Real.exp (-(x ^ a)) * (x ^ ((a : ℝ) - 1) * x ^ ((a : ℝ) * (s - 1)))) := by
          ring
      _ = (a : ℝ) * (Real.exp (-(x ^ a)) * x ^ p) := by
          rw [← Real.rpow_add hx_pos, hexp, Real.rpow_natCast]
  have heq : (a : ℝ) * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ a)) * (x ^ p : ℝ) = Real.Gamma s :=
    hcongr.symm.trans ((integral_comp_rpow_Ioi_of_pos ha_pos).trans
      (Real.Gamma_eq_integral hs_pos).symm)
  rw [← inv_mul_cancel_left₀ ha_pos.ne' (∫ x in Set.Ioi (0 : ℝ), _), heq]

/-- Rational inverse matrix of a non-singular diagonal exponent matrix $\mathrm{diag}(a)$ equals
$\mathrm{diag}(a^{-1})$. -/
theorem invExponentMatrix_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℕ}
    (ha : ∀ i : ι, a i ≠ 0) :
    invExponentMatrix (diagonal a) = diagonal (fun i : ι ↦ (a i : ℚ)⁻¹) := by
  have hm : (diagonal a).map (Nat.cast : ℕ → ℚ) = diagonal (fun i : ι ↦ (a i : ℚ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [invExponentMatrix_def, hm]; refine inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal, show (fun i : ι ↦ (a i : ℚ) * (a i : ℚ)⁻¹) = fun _ ↦ 1 from
    funext fun i ↦ mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (ha i)), diagonal_one]

/-- Explicit Gamma argument formula for a non-singular diagonal (Fermat) exponent matrix
$\mathrm{diag}(a)$. -/
theorem periodGammaArg_diagonal {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {a : ι → ℕ} (ha : ∀ i : ι, a i ≠ 0) (S : κ → ι → ℕ) (m : κ → ℕ) (i : ι) :
    periodGammaArg (diagonal a) S m i =
      (((∑ l : κ, m l * S l i : ℕ) : ℚ) + 1) / (a i : ℚ) := by
  rw [periodGammaArg_def, invExponentMatrix_diagonal ha,
    Finset.sum_eq_single i (fun j _ hji ↦ by simp [diagonal_apply_ne _ hji])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i))),
    diagonal_apply_eq, div_eq_mul_inv]

/-- Explicit real Euler–Gamma coefficient for a non-singular diagonal (Fermat) exponent matrix. -/
theorem periodGammaCoeffReal_diagonal {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {a : ι → ℕ} (ha : ∀ i : ι, a i ≠ 0) (S : κ → ι → ℕ) (m : κ → ℕ) :
    periodGammaCoeffReal (diagonal a) S m =
      ∏ i : ι, Real.Gamma ((((∑ l : κ, m l * S l i : ℕ) : ℝ) + 1) / (a i : ℝ)) := by
  rw [periodGammaCoeffReal_def]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [periodGammaArg_diagonal ha]; push_cast; rfl

/-- Multivariate positive-orthant Euler–Gamma integral for a diagonal (Fermat) invertible
polynomial $W_{\mathrm{diag}(a)}^0(x) = \sum_i x_i^{a_i}$ against any pure monomial
$\prod_i x_i^{P_i}$. -/
theorem integral_orthant_exp_neg_diagonal_mul_monomialProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} (ha : ∀ i : ι, 1 ≤ a i) (P : ι → ℕ) :
    ∫ x in Set.univ.pi (fun _ : ι ↦ Set.Ioi (0 : ℝ)),
        Real.exp (-eval x (invertiblePoly ℝ (diagonal a))) * eval x (monomialProd ℝ P) =
      (∏ i : ι, (a i : ℝ)⁻¹) * ∏ i : ι, Real.Gamma (((P i : ℝ) + 1) / (a i : ℝ)) := by
  have hintegrand : ∀ x : ι → ℝ,
      Real.exp (-eval x (invertiblePoly ℝ (diagonal a))) * eval x (monomialProd ℝ P) =
        ∏ i : ι, (Real.exp (-(x i ^ a i)) * (x i ^ P i : ℝ)) := fun x ↦ by
    have hpoly : eval x (invertiblePoly ℝ (diagonal a)) = ∑ i : ι, x i ^ a i := by
      rw [eval_invertiblePoly]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [diagonal_apply_ne _ hji.symm])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i))), diagonal_apply_eq]
    rw [hpoly, eval_monomialProd, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  have hmeas : (volume : Measure (ι → ℝ)).restrict (Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)) =
      Measure.pi (fun _ : ι ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) :=
    Measure.restrict_pi_pi (μ := fun _ : ι ↦ (volume : Measure ℝ)) (fun _ : ι ↦ Set.Ioi (0 : ℝ))
  simp_rw [hintegrand]
  rw [hmeas, integral_fintype_prod_eq_prod
    (fun i : ι ↦ fun t : ℝ ↦ Real.exp (-(t ^ a i)) * (t ^ P i : ℝ))]
  simp_rw [integral_exp_neg_pow_mul_pow_Ioi (ha _) (P _), Finset.prod_mul_distrib]

/-- Positive-orthant integral of a multi-index deformation monomial against
$\exp(-W_{\mathrm{diag}(a)}^0(x))$ recovers `periodGammaCoeffReal (diagonal a) S m` up to the
prefactor $\prod_i a_i^{-1}$. -/
theorem integral_orthant_exp_neg_diagonal_deformedMonomial {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] {a : ι → ℕ} (ha : ∀ i : ι, 1 ≤ a i) (S : κ → ι → ℕ) (m : κ → ℕ) :
    ∫ x in Set.univ.pi (fun _ : ι ↦ Set.Ioi (0 : ℝ)),
        Real.exp (-eval x (invertiblePoly ℝ (diagonal a))) *
          eval x (monomialProd ℝ (fun j ↦ ∑ l : κ, m l * S l j)) =
      (∏ i : ι, (a i : ℝ)⁻¹) * periodGammaCoeffReal (diagonal a) S m :=
  (integral_orthant_exp_neg_diagonal_mul_monomialProd ha _).trans
    (by rw [periodGammaCoeffReal_diagonal fun i ↦ Nat.pos_iff_ne_zero.mp (ha i)])

end EulerGammaOrthantIntegral

section BHKPeriodSeries

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Formal multivariate power series $\sigma_{\vec{\mu}}^{\mathrm{formal}} \in
\mathbb{C}\llbracket \psi_\kappa \rrbracket$ of the BHK period expansion associated with
$(M, S, \vec{\mu})$. -/
noncomputable def bhkPeriodPowerSeries (M : Matrix ι ι ℕ) (S : κ → ι → ℕ) (μ : ι → ℕ) :
    MvPowerSeries κ ℂ :=
  fun m : κ →₀ ℕ ↦ by
    classical
    exact if (m : κ → ℕ) ∈ periodExponentCone M S μ then
      periodGammaCoeff M S m / ∏ l : κ, ((m l).factorial : ℂ)
    else 0

/-- Definitional formula for `bhkPeriodPowerSeries`. -/
theorem bhkPeriodPowerSeries_def (M : Matrix ι ι ℕ) (S : κ → ι → ℕ) (μ : ι → ℕ) :
    bhkPeriodPowerSeries M S μ =
      fun m : κ →₀ ℕ ↦ by
        classical
        exact if (m : κ → ℕ) ∈ periodExponentCone M S μ then
          periodGammaCoeff M S m / ∏ l : κ, ((m l).factorial : ℂ)
        else 0 := by
  rfl

@[simp]
theorem coeff_bhkPeriodPowerSeries (M : Matrix ι ι ℕ) (S : κ → ι → ℕ) (μ : ι → ℕ) (m : κ →₀ ℕ)
    [Decidable ((m : κ → ℕ) ∈ periodExponentCone M S μ)] :
    MvPowerSeries.coeff m (bhkPeriodPowerSeries M S μ) =
      if (m : κ → ℕ) ∈ periodExponentCone M S μ then
        periodGammaCoeff M S m / ∏ l : κ, ((m l).factorial : ℂ)
      else 0 := by
  rw [MvPowerSeries.coeff_apply, bhkPeriodPowerSeries_def]
  dsimp only
  congr

/-- Individual complex summand $C(\{m_l\}) \prod_{l \in \kappa} \psi_l^{m_l} / m_l!$ (supported on
`periodExponentCone M S μ`) of the analytic BHK period series at deformation parameters
$\psi : \kappa \to \mathbb{C}$. -/
noncomputable def bhkPeriodTerm (M : Matrix ι ι ℕ) (S : κ → ι → ℕ) (μ : ι → ℕ) (ψ : κ → ℂ)
    (m : κ → ℕ) : ℂ := by
  classical
  exact if m ∈ periodExponentCone M S μ then
    periodGammaCoeff M S m * ∏ l : κ, ψ l ^ m l / ((m l).factorial : ℂ)
  else 0

/-- Definitional formula for `bhkPeriodTerm`. -/
theorem bhkPeriodTerm_def (M : Matrix ι ι ℕ) (S : κ → ι → ℕ) (μ : ι → ℕ) (ψ : κ → ℂ)
    (m : κ → ℕ) :
    bhkPeriodTerm M S μ ψ m = by
      classical
      exact if m ∈ periodExponentCone M S μ then
        periodGammaCoeff M S m * ∏ l : κ, ψ l ^ m l / ((m l).factorial : ℂ)
      else 0 := by
  rfl

/-- Evaluation of `bhkPeriodTerm` inside `periodExponentCone M S μ`. -/
theorem bhkPeriodTerm_of_mem {M : Matrix ι ι ℕ} {S : κ → ι → ℕ} {μ : ι → ℕ} (ψ : κ → ℂ)
    {m : κ → ℕ} (hm : m ∈ periodExponentCone M S μ) :
    bhkPeriodTerm M S μ ψ m =
      periodGammaCoeff M S m * ∏ l : κ, ψ l ^ m l / ((m l).factorial : ℂ) := by
  rw [bhkPeriodTerm_def]
  classical
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hm)

/-- Vanishing of `bhkPeriodTerm` outside `periodExponentCone M S μ`. -/
theorem bhkPeriodTerm_of_notMem {M : Matrix ι ι ℕ} {S : κ → ι → ℕ} {μ : ι → ℕ} (ψ : κ → ℂ)
    {m : κ → ℕ} (hm : m ∉ periodExponentCone M S μ) :
    bhkPeriodTerm M S μ ψ m = 0 := by
  rw [bhkPeriodTerm_def]
  classical
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hm h)

/-- Each analytic summand `bhkPeriodTerm M S μ ψ m` equals the corresponding formal power series
coefficient multiplied by $\prod_{l \in \kappa} \psi_l^{m_l}$. -/
theorem bhkPeriodTerm_eq_coeff_bhkPeriodPowerSeries_mul (M : Matrix ι ι ℕ) (S : κ → ι → ℕ)
    (μ : ι → ℕ) (ψ : κ → ℂ) (m : κ → ℕ) :
    bhkPeriodTerm M S μ ψ m =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm m) (bhkPeriodPowerSeries M S μ) *
        ∏ l : κ, ψ l ^ m l := by
  classical
  have hm : ((Finsupp.equivFunOnFinite.symm m : κ →₀ ℕ) : κ → ℕ) = m :=
    funext fun l ↦ Finsupp.equivFunOnFinite_symm_apply_apply m l
  rw [coeff_bhkPeriodPowerSeries, hm]
  by_cases hmem : m ∈ periodExponentCone M S μ
  · rw [bhkPeriodTerm_of_mem ψ hmem, ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem),
      Finset.prod_div_distrib, mul_div_assoc', div_mul_eq_mul_div]
  · rw [bhkPeriodTerm_of_notMem ψ hmem, ite_eq_right_iff.mpr fun h ↦ False.elim (hmem h),
      zero_mul]

/-- Analytic BHK period function $\sigma_{\vec{\mu}}(\psi) = \sum'_{m : \kappa \to \mathbb{N}}
\mathrm{bhkPeriodTerm}_{M, S, \vec{\mu}}(\psi, m) \in \mathbb{C}$. -/
noncomputable def bhkPeriodAnalytic (M : Matrix ι ι ℕ) (S : κ → ι → ℕ) (μ : ι → ℕ)
    (ψ : κ → ℂ) : ℂ :=
  ∑' m : κ → ℕ, bhkPeriodTerm M S μ ψ m

/-- Definitional formula for `bhkPeriodAnalytic`. -/
theorem bhkPeriodAnalytic_def (M : Matrix ι ι ℕ) (S : κ → ι → ℕ) (μ : ι → ℕ) (ψ : κ → ℂ) :
    bhkPeriodAnalytic M S μ ψ = ∑' m : κ → ℕ, bhkPeriodTerm M S μ ψ m := by
  rfl

/-- Coincidence of formal multivariate period power series `bhkPeriodPowerSeries` when the
transformed weight, deformation, and chiral shift vectors match. -/
theorem bhkPeriodPowerSeries_eq_of_mul_inv_eq {M₁ M₂ : Matrix ι ι ℕ}
    (hM₁ : M₁.IsNonsingularExponent) (hM₂ : M₂.IsNonsingularExponent) {S₁ S₂ : κ → ι → ℕ}
    {μ₁ μ₂ : ι → ℕ}
    (h1 : ∀ i : ι, ∑ j : ι, invExponentMatrix M₁ j i = ∑ j : ι, invExponentMatrix M₂ j i)
    (hS : ∀ (r : κ) (i : ι), ∑ j : ι, (S₁ r j : ℚ) * invExponentMatrix M₁ j i =
      ∑ j : ι, (S₂ r j : ℚ) * invExponentMatrix M₂ j i)
    (hμ : ∀ i : ι, ∑ j : ι, (μ₁ j : ℚ) * invExponentMatrix M₁ j i =
      ∑ j : ι, (μ₂ j : ℚ) * invExponentMatrix M₂ j i) :
    bhkPeriodPowerSeries M₁ S₁ μ₁ = bhkPeriodPowerSeries M₂ S₂ μ₂ := by
  classical
  obtain ⟨hcone, _, hcoeff⟩ := periodExponentCone_and_coeff_eq_of_mul_inv_eq hM₁ hM₂ h1 hS hμ
  ext m; simp only [coeff_bhkPeriodPowerSeries, hcone, hcoeff]

/-- Termwise coincidence of `bhkPeriodTerm` when the transformed weight, deformation, and chiral
shift vectors match. -/
theorem bhkPeriodTerm_eq_of_mul_inv_eq {M₁ M₂ : Matrix ι ι ℕ}
    (hM₁ : M₁.IsNonsingularExponent) (hM₂ : M₂.IsNonsingularExponent) {S₁ S₂ : κ → ι → ℕ}
    {μ₁ μ₂ : ι → ℕ}
    (h1 : ∀ i : ι, ∑ j : ι, invExponentMatrix M₁ j i = ∑ j : ι, invExponentMatrix M₂ j i)
    (hS : ∀ (r : κ) (i : ι), ∑ j : ι, (S₁ r j : ℚ) * invExponentMatrix M₁ j i =
      ∑ j : ι, (S₂ r j : ℚ) * invExponentMatrix M₂ j i)
    (hμ : ∀ i : ι, ∑ j : ι, (μ₁ j : ℚ) * invExponentMatrix M₁ j i =
      ∑ j : ι, (μ₂ j : ℚ) * invExponentMatrix M₂ j i) (ψ : κ → ℂ) (m : κ → ℕ) :
    bhkPeriodTerm M₁ S₁ μ₁ ψ m = bhkPeriodTerm M₂ S₂ μ₂ ψ m := by
  obtain ⟨hcone, _, hcoeff⟩ := periodExponentCone_and_coeff_eq_of_mul_inv_eq hM₁ hM₂ h1 hS hμ
  by_cases hm : m ∈ periodExponentCone M₂ S₂ μ₂
  · rw [bhkPeriodTerm_of_mem ψ (hcone ▸ hm), bhkPeriodTerm_of_mem ψ hm, hcoeff]
  · rw [bhkPeriodTerm_of_notMem ψ (hcone ▸ hm), bhkPeriodTerm_of_notMem ψ hm]

/-- Coincidence of analytic BHK period series `bhkPeriodAnalytic` for all complex parameters $\psi$
when the transformed weight, deformation, and chiral shift vectors match. -/
theorem bhkPeriodAnalytic_eq_of_mul_inv_eq {M₁ M₂ : Matrix ι ι ℕ}
    (hM₁ : M₁.IsNonsingularExponent) (hM₂ : M₂.IsNonsingularExponent) {S₁ S₂ : κ → ι → ℕ}
    {μ₁ μ₂ : ι → ℕ}
    (h1 : ∀ i : ι, ∑ j : ι, invExponentMatrix M₁ j i = ∑ j : ι, invExponentMatrix M₂ j i)
    (hS : ∀ (r : κ) (i : ι), ∑ j : ι, (S₁ r j : ℚ) * invExponentMatrix M₁ j i =
      ∑ j : ι, (S₂ r j : ℚ) * invExponentMatrix M₂ j i)
    (hμ : ∀ i : ι, ∑ j : ι, (μ₁ j : ℚ) * invExponentMatrix M₁ j i =
      ∑ j : ι, (μ₂ j : ℚ) * invExponentMatrix M₂ j i) (ψ : κ → ℂ) :
    bhkPeriodAnalytic M₁ S₁ μ₁ ψ = bhkPeriodAnalytic M₂ S₂ μ₂ ψ := by
  simp_rw [bhkPeriodAnalytic_def, bhkPeriodTerm_eq_of_mul_inv_eq hM₁ hM₂ h1 hS hμ ψ]

private lemma gamma_add_nat_le_mul_pow_mul_factorial {y B : ℝ} (hy_pos : 0 < y) (hyB : y ≤ B)
    (hB : 1 ≤ B) (n : ℕ) :
    Real.Gamma (y + (n : ℝ)) ≤ Real.Gamma y * B ^ n * (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hyn_pos : 0 < y + (n : ℝ) := add_pos_of_pos_of_nonneg hy_pos (Nat.cast_nonneg n)
    have hstep : y + (n : ℝ) ≤ B * ((n : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Nat.cast_add_one, ← add_assoc, Real.Gamma_add_one hyn_pos.ne']
    refine (mul_le_mul hstep ih (Real.Gamma_pos_of_pos hyn_pos).le (by positivity)).trans_eq ?_
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; ring

private lemma real_prod_le_prod {α : Type*} (s : Finset α) {f g : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) : ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx)))
      (Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma prod_factorial_le_factorial_sum {α : Type*} [Fintype α] (n : α → ℕ) :
    ∏ i : α, (n i).factorial ≤ (∑ i : α, n i).factorial := by
  rw [← Nat.multinomial_spec Finset.univ n]
  exact Nat.le_mul_of_pos_right _ (Nat.multinomial_pos Finset.univ n)

private lemma factorial_sum_le_card_pow_mul_prod_factorial {α : Type*} [Fintype α] (m : α → ℕ) :
    (∑ r : α, m r).factorial ≤ (Fintype.card α) ^ (∑ r : α, m r) * ∏ r : α, (m r).factorial := by
  classical
  have hmem : m ∈ Finset.piAntidiag (Finset.univ : Finset α) (∑ r : α, m r) :=
    Finset.mem_piAntidiag.mpr ⟨rfl, fun r _ ↦ Finset.mem_univ r⟩
  have hpow := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset α) (fun _ ↦ (1 : ℕ))
    (∑ r : α, m r)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, one_pow,
    Finset.prod_const_one] at hpow
  rw [← Nat.multinomial_spec Finset.univ m, mul_comm]
  exact Nat.mul_le_mul_right _ (hpow ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)

private lemma sum_cone_witness_le_sum_of_deg {M : Matrix ι ι ℕ} (hM : M.IsNonsingularExponent)
    {S : κ → ι → ℕ} {μ : ι → ℕ} {m : κ → ℕ} {n : ι → ℕ}
    (hn : ∀ j : ι, ∑ l : κ, m l * S l j = μ j + ∑ k : ι, n k * M k j)
    (hdeg_S : ∀ r : κ, ∑ i : ι, ∑ j : ι, (S r j : ℚ) * invExponentMatrix M j i = 1)
    (hdeg_μ : 0 ≤ ∑ i : ι, ∑ j : ι, (μ j : ℚ) * invExponentMatrix M j i) :
    ∑ i : ι, n i ≤ ∑ r : κ, m r := by
  have hinv := (mem_periodExponentCone_iff_invExponentMatrix hM S μ m n).mp hn
  have hsum_n : ∑ i : ι, (n i : ℚ) =
      (∑ r : κ, (m r : ℚ)) - ∑ i : ι, ∑ j : ι, (μ j : ℚ) * invExponentMatrix M j i := by
    simp_rw [← hinv, sub_mul, Finset.sum_sub_distrib]; congr 1
    calc
      ∑ i : ι, ∑ j : ι, ((∑ r : κ, m r * S r j : ℕ) : ℚ) * invExponentMatrix M j i
        = ∑ i : ι, ∑ r : κ, ∑ j : ι, (m r : ℚ) * ((S r j : ℚ) * invExponentMatrix M j i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          push_cast; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ r : κ, (m r : ℚ) * ∑ i : ι, ∑ j : ι, (S r j : ℚ) * invExponentMatrix M j i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [← Finset.mul_sum]
      _ = ∑ r : κ, (m r : ℚ) := by simp_rw [hdeg_S, mul_one]
  have hle_q : ((∑ i : ι, n i : ℕ) : ℚ) ≤ ((∑ r : κ, m r : ℕ) : ℚ) := by push_cast; linarith
  exact_mod_cast hle_q

private lemma norm_bhkPeriodTerm_le_of_le_bound {M : Matrix ι ι ℕ} (hM : M.IsNonsingularExponent)
    {S : κ → ι → ℕ} {μ : ι → ℕ} {B : ℝ} (hB : 1 ≤ B)
    (hy : ∀ i : ι, 0 < ∑ j : ι, ((μ j : ℚ) + 1) * invExponentMatrix M j i ∧
      ((∑ j : ι, ((μ j : ℚ) + 1) * invExponentMatrix M j i : ℚ) : ℝ) ≤ B)
    (hdeg_S : ∀ r : κ, ∑ i : ι, ∑ j : ι, (S r j : ℚ) * invExponentMatrix M j i = 1)
    (hdeg_μ : 0 ≤ ∑ i : ι, ∑ j : ι, (μ j : ℚ) * invExponentMatrix M j i)
    (ψ : κ → ℂ) (m : κ → ℕ) :
    ‖bhkPeriodTerm M S μ ψ m‖ ≤
      (∏ i : ι, Real.Gamma ((∑ j : ι, ((μ j : ℚ) + 1) * invExponentMatrix M j i : ℚ) : ℝ)) *
        ∏ r : κ, (B * (Fintype.card κ : ℝ) * ‖ψ r‖) ^ m r := by
  let y : ι → ℝ := fun i ↦ ((∑ j : ι, ((μ j : ℚ) + 1) * invExponentMatrix M j i : ℚ) : ℝ)
  have hy_pos : ∀ i : ι, 0 < y i := fun i ↦ Rat.cast_pos.mpr (hy i).1
  have hy_gamma_pos : 0 < ∏ i : ι, Real.Gamma (y i) :=
    Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hy_pos i)
  by_cases hm : m ∈ periodExponentCone M S μ
  · rw [bhkPeriodTerm_of_mem ψ hm]
    have harg_pos := periodGammaArg_pos_of_cone hM hm (fun i ↦ (hy i).1)
    obtain ⟨n, hn⟩ := hm
    have hsum_le := sum_cone_witness_le_sum_of_deg hM hn hdeg_S hdeg_μ
    have hcoeff_le : periodGammaCoeffReal M S m ≤
        (∏ i : ι, Real.Gamma (y i)) * B ^ (∑ r : κ, m r) *
          ((Fintype.card κ : ℝ) ^ (∑ r : κ, m r) * ∏ r : κ, ((m r).factorial : ℝ)) := by
      rw [periodGammaCoeffReal_def]
      have hprod_le : ∏ i : ι, Real.Gamma (periodGammaArg M S m i : ℝ) ≤
          ∏ i : ι, (Real.Gamma (y i) * B ^ n i * ((n i).factorial : ℝ)) :=
        real_prod_le_prod Finset.univ
          (fun i _ ↦ (Real.Gamma_pos_of_pos (Rat.cast_pos.mpr (harg_pos i))).le) fun i _ ↦ by
            rw [periodGammaArg_eq_sum_add_of_cone_eq hM hn i, Rat.cast_add, Rat.cast_natCast]
            exact gamma_add_nat_le_mul_pow_mul_factorial (hy_pos i) (hy i).2 hB (n i)
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod_le
      have hfact_real : (∏ i : ι, ((n i).factorial : ℝ)) ≤
          (Fintype.card κ : ℝ) ^ (∑ r : κ, m r) * ∏ r : κ, ((m r).factorial : ℝ) := by
        exact_mod_cast (prod_factorial_le_factorial_sum n).trans
          ((Nat.factorial_le hsum_le).trans (factorial_sum_le_card_pow_mul_prod_factorial m))
      exact hprod_le.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hsum_le) hy_gamma_pos.le)
        hfact_real (by positivity) (by positivity))
    have hprod_fact_pos : 0 < ∏ r : κ, ((m r).factorial : ℝ) :=
      Finset.prod_pos fun r _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (m r))
    rw [norm_mul, norm_periodGammaCoeff_of_pos harg_pos, Finset.prod_div_distrib, norm_div]
    simp_rw [norm_prod, norm_pow, Complex.norm_natCast]
    rw [← mul_div_assoc, div_le_iff₀ hprod_fact_pos]
    refine (mul_le_mul_of_nonneg_right hcoeff_le (by positivity)).trans_eq ?_
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
  · rw [bhkPeriodTerm_of_notMem ψ hm, norm_zero]; positivity

/-- Explicit termwise norm bound on `bhkPeriodTerm` when all base Gamma arguments lie in $(0, 1]$,
all deformation monomials have total rational degree $1$, and $\mu$ has non-negative rational
degree:
$\|\mathrm{bhkPeriodTerm}_{M, S, \vec{\mu}}(\psi, m)\| \le (\prod_i \Gamma(y_i)) \prod_r
(|\kappa| \cdot \|\psi_r\|)^{m_r}$. -/
theorem norm_bhkPeriodTerm_le_of_le_one {M : Matrix ι ι ℕ} (hM : M.IsNonsingularExponent)
    {S : κ → ι → ℕ} {μ : ι → ℕ}
    (hy : ∀ i : ι, 0 < ∑ j : ι, ((μ j : ℚ) + 1) * invExponentMatrix M j i ∧
      ∑ j : ι, ((μ j : ℚ) + 1) * invExponentMatrix M j i ≤ 1)
    (hdeg_S : ∀ r : κ, ∑ i : ι, ∑ j : ι, (S r j : ℚ) * invExponentMatrix M j i = 1)
    (hdeg_μ : 0 ≤ ∑ i : ι, ∑ j : ι, (μ j : ℚ) * invExponentMatrix M j i)
    (ψ : κ → ℂ) (m : κ → ℕ) :
    ‖bhkPeriodTerm M S μ ψ m‖ ≤
      (∏ i : ι, Real.Gamma ((∑ j : ι, ((μ j : ℚ) + 1) * invExponentMatrix M j i : ℚ) : ℝ)) *
        ∏ r : κ, ((Fintype.card κ : ℝ) * ‖ψ r‖) ^ m r := by
  simpa only [one_mul] using norm_bhkPeriodTerm_le_of_le_bound hM le_rfl
    (fun i ↦ ⟨(hy i).1, by exact_mod_cast (hy i).2⟩) hdeg_S hdeg_μ ψ m

private lemma summable_norm_bhkPeriodTerm_of_le_bound {M : Matrix ι ι ℕ}
    (hM : M.IsNonsingularExponent) {S : κ → ι → ℕ} {μ : ι → ℕ} {B : ℝ} (hB : 1 ≤ B)
    (hy : ∀ i : ι, 0 < ∑ j : ι, ((μ j : ℚ) + 1) * invExponentMatrix M j i ∧
      ((∑ j : ι, ((μ j : ℚ) + 1) * invExponentMatrix M j i : ℚ) : ℝ) ≤ B)
    (hdeg_S : ∀ r : κ, ∑ i : ι, ∑ j : ι, (S r j : ℚ) * invExponentMatrix M j i = 1)
    (hdeg_μ : 0 ≤ ∑ i : ι, ∑ j : ι, (μ j : ℚ) * invExponentMatrix M j i)
    {ψ : κ → ℂ} (hψ : ∀ r : κ, ‖ψ r‖ < (B * (Fintype.card κ : ℝ))⁻¹) :
    Summable fun m : κ → ℕ ↦ ‖bhkPeriodTerm M S μ ψ m‖ := by
  have hgeom : ∀ r : κ, Summable fun b : ℕ ↦ ‖((B * (Fintype.card κ : ℝ) * ‖ψ r‖) ^ b : ℝ)‖ := by
    intro r
    have hcard_pos : (0 : ℝ) < B * (Fintype.card κ : ℝ) :=
      mul_pos (lt_of_lt_of_le zero_lt_one hB) (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨r⟩))
    have hlt_one : B * (Fintype.card κ : ℝ) * ‖ψ r‖ < 1 :=
      (mul_lt_mul_of_pos_left (hψ r) hcard_pos).trans_eq (mul_inv_cancel₀ hcard_pos.ne')
    simp_rw [show ∀ b : ℕ, ‖((B * (Fintype.card κ : ℝ) * ‖ψ r‖) ^ b : ℝ)‖ =
        (B * (Fintype.card κ : ℝ) * ‖ψ r‖) ^ b from
      fun _ ↦ Real.norm_of_nonneg (by positivity)]
    exact summable_geometric_of_lt_one (by positivity) hlt_one
  have hprod_sum : Summable fun m : κ → ℕ ↦
      ∏ r : κ, (B * (Fintype.card κ : ℝ) * ‖ψ r‖) ^ m r :=
    (TauCeti.summable_norm_prod_of_summable_norm
      (f := fun (r : κ) (b : ℕ) ↦ ((B * (Fintype.card κ : ℝ) * ‖ψ r‖) ^ b : ℝ)) hgeom).congr
      fun _ ↦ Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun m ↦ norm_bhkPeriodTerm_le_of_le_bound hM hB hy hdeg_S hdeg_μ ψ m) (hprod_sum.mul_left _)

/-- General positive-radius polydisc summability of `bhkPeriodTerm M S μ ψ` for arbitrary positive
base Gamma shifts $\sum_j (\mu_j + 1) B_{j, i} > 0$ bounded above by $B \ge 1$, on the polydisc
$\|\psi_r\| < (B \cdot |\kappa|)^{-1}$. -/
theorem summable_bhkPeriodTerm_of_gammaArg_pos {M : Matrix ι ι ℕ} (hM : M.IsNonsingularExponent)
    {S : κ → ι → ℕ} {μ : ι → ℕ} {B : ℝ} (hB : 1 ≤ B)
    (hy : ∀ i : ι, 0 < ∑ j : ι, ((μ j : ℚ) + 1) * invExponentMatrix M j i ∧
      ((∑ j : ι, ((μ j : ℚ) + 1) * invExponentMatrix M j i : ℚ) : ℝ) ≤ B)
    (hdeg_S : ∀ r : κ, ∑ i : ι, ∑ j : ι, (S r j : ℚ) * invExponentMatrix M j i = 1)
    (hdeg_μ : 0 ≤ ∑ i : ι, ∑ j : ι, (μ j : ℚ) * invExponentMatrix M j i)
    {ψ : κ → ℂ} (hψ : ∀ r : κ, ‖ψ r‖ < (B * (Fintype.card κ : ℝ))⁻¹) :
    Summable (bhkPeriodTerm M S μ ψ) :=
  (summable_norm_bhkPeriodTerm_of_le_bound hM hB hy hdeg_S hdeg_μ hψ).of_norm

/-- Absolute summability of the BHK period series on the explicit positive-radius polydisc
$\|\psi_r\| < |\kappa|^{-1}$ when all base Gamma arguments lie in $(0, 1]$. -/
theorem summable_norm_bhkPeriodTerm_of_norm_lt {M : Matrix ι ι ℕ} (hM : M.IsNonsingularExponent)
    {S : κ → ι → ℕ} {μ : ι → ℕ}
    (hy : ∀ i : ι, 0 < ∑ j : ι, ((μ j : ℚ) + 1) * invExponentMatrix M j i ∧
      ∑ j : ι, ((μ j : ℚ) + 1) * invExponentMatrix M j i ≤ 1)
    (hdeg_S : ∀ r : κ, ∑ i : ι, ∑ j : ι, (S r j : ℚ) * invExponentMatrix M j i = 1)
    (hdeg_μ : 0 ≤ ∑ i : ι, ∑ j : ι, (μ j : ℚ) * invExponentMatrix M j i)
    {ψ : κ → ℂ} (hψ : ∀ r : κ, ‖ψ r‖ < (Fintype.card κ : ℝ)⁻¹) :
    Summable fun m : κ → ℕ ↦ ‖bhkPeriodTerm M S μ ψ m‖ :=
  summable_norm_bhkPeriodTerm_of_le_bound hM le_rfl
    (fun i ↦ ⟨(hy i).1, by exact_mod_cast (hy i).2⟩) hdeg_S hdeg_μ
    (fun r ↦ by simpa only [one_mul] using hψ r)

/-- Summability of the complex BHK period series `bhkPeriodTerm M S μ ψ` on the explicit polydisc
$\|\psi_r\| < |\kappa|^{-1}$ when all base Gamma arguments lie in $(0, 1]$. -/
theorem summable_bhkPeriodTerm_of_norm_lt {M : Matrix ι ι ℕ} (hM : M.IsNonsingularExponent)
    {S : κ → ι → ℕ} {μ : ι → ℕ}
    (hy : ∀ i : ι, 0 < ∑ j : ι, ((μ j : ℚ) + 1) * invExponentMatrix M j i ∧
      ∑ j : ι, ((μ j : ℚ) + 1) * invExponentMatrix M j i ≤ 1)
    (hdeg_S : ∀ r : κ, ∑ i : ι, ∑ j : ι, (S r j : ℚ) * invExponentMatrix M j i = 1)
    (hdeg_μ : 0 ≤ ∑ i : ι, ∑ j : ι, (μ j : ℚ) * invExponentMatrix M j i)
    {ψ : κ → ℂ} (hψ : ∀ r : κ, ‖ψ r‖ < (Fintype.card κ : ℝ)⁻¹) :
    Summable (bhkPeriodTerm M S μ ψ) :=
  (summable_norm_bhkPeriodTerm_of_norm_lt hM hy hdeg_S hdeg_μ hψ).of_norm

end BHKPeriodSeries

section QuinticDworkWitness

/-- Non-vacuity witness on the $5 \times 5$ Fermat quintic $M = 5 I_5$ with fundamental deformation
$e_h = X_0 X_1 X_2 X_3 X_4$: the resonance cone consists precisely of multiples of $5$, the
$(5k)$-th Euler–Gamma coefficient equals $\Gamma(k + 1/5)^5 > 0$, and the analytic period series is
summable on the open unit disc $\|\psi\| < 1$. -/
theorem quinticFermat_fundamentalPeriod_witness :
    let M : Matrix (Fin 5) (Fin 5) ℕ := diagonal (fun _ : Fin 5 ↦ 5)
    let S : Unit → Fin 5 → ℕ := fun _ _ ↦ 1
    (∀ m : Unit → ℕ, m ∈ periodExponentCone M S 0 ↔ 5 ∣ m ()) ∧
      (∀ k : ℕ, periodGammaCoeffReal M S (fun _ ↦ 5 * k) = Real.Gamma ((k : ℝ) + 1 / 5) ^ 5) ∧
      ∀ ψ : Unit → ℂ, ‖ψ ()‖ < 1 → Summable (bhkPeriodTerm M S 0 ψ) := by
  intro M S
  have ha : ∀ _ : Fin 5, (5 : ℕ) ≠ 0 := fun _ ↦ by decide
  have hns : M.IsNonsingularExponent := (isNonsingularExponent_diagonal_iff _).mpr ha
  refine ⟨fun m ↦ ?_, fun k ↦ ?_, fun ψ hψ ↦ ?_⟩
  · rw [mem_periodExponentCone_iff]
    refine ⟨fun ⟨n, hn⟩ ↦ ⟨n 0, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨fun _ ↦ k, fun j ↦ ?_⟩⟩
    · have h0 := hn 0
      rw [Fintype.sum_unique, mul_one, Pi.zero_apply, zero_add,
        Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [M, diagonal_apply_ne _ hb])
          (fun h ↦ False.elim (h (Finset.mem_univ 0)))] at h0
      simpa [M, mul_comm] using h0
    · rw [Fintype.sum_unique, mul_one, hk, Pi.zero_apply, zero_add,
        Finset.sum_eq_single j (fun b _ hb ↦ by simp [M, diagonal_apply_ne _ hb])
          (fun h ↦ False.elim (h (Finset.mem_univ j)))]
      simp [M, mul_comm]
  · rw [periodGammaCoeffReal_diagonal ha]
    have hterm : ∀ i : Fin 5,
        Real.Gamma ((((∑ l : Unit, 5 * k * S l i : ℕ) : ℝ) + 1) / ((5 : ℕ) : ℝ)) =
          Real.Gamma ((k : ℝ) + 1 / 5) := fun i ↦ by
      rw [Fintype.sum_unique]; simp only [S, mul_one, Nat.cast_mul, Nat.cast_ofNat]; congr 1; ring
    rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · refine summable_bhkPeriodTerm_of_norm_lt hns (fun i ↦ ?_) (fun _ ↦ ?_) ?_
      (fun r ↦ by cases r; rw [Fintype.card_unique, Nat.cast_one, inv_one]; exact hψ)
    · have hsum : ∑ j : Fin 5, (((0 : Fin 5 → ℕ) j : ℚ) + 1) * invExponentMatrix M j i = 1 / 5 := by
        rw [invExponentMatrix_diagonal ha]
        simp only [Pi.zero_apply, Nat.cast_zero, zero_add, one_mul]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [diagonal_apply_ne _ hji])
          (fun hi ↦ False.elim (hi (Finset.mem_univ i))), diagonal_apply_eq]; norm_num
      rw [hsum]; norm_num
    · have hinner : ∀ i : Fin 5, ∑ j : Fin 5, (S () j : ℚ) * invExponentMatrix M j i = 1 / 5 :=
        fun i ↦ by
          rw [invExponentMatrix_diagonal ha]; simp only [S, Nat.cast_one, one_mul]
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [diagonal_apply_ne _ hji])
            (fun hi ↦ False.elim (hi (Finset.mem_univ i))), diagonal_apply_eq]; norm_num
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
    · simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero]; exact le_rfl

end QuinticDworkWitness

end Papers.arxiv_2012_03320
