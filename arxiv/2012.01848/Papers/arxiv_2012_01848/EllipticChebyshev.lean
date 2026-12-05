module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Schiela, Matthias Stöcklein, Martin
   Weiser, "A Primal-Dual Projection Algorithm for Efficient Constraint Preconditioning",
   arXiv:2012.01848, https://arxiv.org/abs/2012.01848, DOI: https://doi.org/10.1137/20m1380739.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ChebyshevSmoother
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Infinite-Dimensional Elliptic Chebyshev Preconditioning and Convergence Rate

Hilbert-space formalization of Section 6.1 (lines 1225–1246, 1262–1266) of
Schiela–Stöcklein–Weiser on an arbitrary (not necessarily finite-dimensional) real Hilbert space
$Y$ equipped with symmetric coercive continuous bilinear forms $a, q_A : Y \to_L Y \to_L \mathbb{R}$
representing $A, Q_A : Y \to Y^*$:

1. **Elliptic energy norm and Lax–Milgram operators**:
`Papers.arxiv_2012_01848.ellipticEnergyNorm`,
   `Papers.arxiv_2012_01848.ellipticInv` ($A^{-1} : Y^* \to_L Y$), and
   `Papers.arxiv_2012_01848.ellipticPrecondOp`
   ($Q_A^{-1} A : Y \to_L Y$), with $a$-self-adjointness and $q_A$-self-adjointness.
2. **Repaired Chebyshev approximate inverse and Erratum 4 disproof**: correction polynomial
   `Papers.arxiv_2012_01848.chebCorrectionPoly` satisfying $1 - p_k(X) = X q_k(X)$, repaired
   linear operator
   `Papers.arxiv_2012_01848.chebApproxInv` ($\widetilde{A}^{-1} = q_k(Q_A^{-1} A) Q_A^{-1} =
   (I - p_k(Q_A^{-1} A)) A^{-1} : Y^* \to_L Y$), semi-iterative step
   `Papers.arxiv_2012_01848.chebIterate`,
   dual symmetry of $\widetilde{A}^{-1}$, and compiling counterexample
   `Papers.arxiv_2012_01848.erratum4_chebApproxInv_literal_false` refuting the literal formula
   $\widetilde{A}^{-1} := p_k(Q_A^{-1} A)$ in line 1236.
3. **Spectral-theorem-free Hilbert-space Chebyshev rate (eq. (23)) and minimal step count**:
   proved without `FiniteDimensional` or `CFC` via the algebraic Pell–Chebyshev identity
   $T_k^2 + (1 - X^2) U_{k-1}^2 = 1$ and $a$-self-adjoint numerical-radius polarization, yielding
   exact rate $2 (\rho^k + \rho^{-k})^{-1}$ for $\rho = (\sqrt{\kappa_{\mathrm{C}}} - 1) /
   (\sqrt{\kappa_{\mathrm{C}}} + 1)$ ($\kappa_{\mathrm{C}} = \varsigma_{\max} / \varsigma_{\min}$),
   degenerate exactness for $\varsigma_{\min} = \varsigma_{\max}$, existence of the smallest
   $k \ge 1$ achieving relative tolerance $\Lambda_{\widetilde{A}} > 0$, matrix specialization on
   `EuclideanSpace ℝ n`, and `Fin 2` plus infinite-dimensional `lp (fun _ : ℕ ↦ ℝ) 2` witnesses.

## Main declarations

- `Papers.arxiv_2012_01848.ellipticEnergyNorm`,
  `Papers.arxiv_2012_01848.ellipticEnergyNorm_def`,
  `Papers.arxiv_2012_01848.ellipticEnergyNorm_zero`,
  `Papers.arxiv_2012_01848.ellipticEnergyNorm_neg`,
  `Papers.arxiv_2012_01848.ellipticEnergyNorm_nonneg`,
  `Papers.arxiv_2012_01848.ellipticEnergyNorm_sq`,
  `Papers.arxiv_2012_01848.ellipticEnergyNorm_smul`,
  `Papers.arxiv_2012_01848.ellipticEnergyNorm_eq_zero_iff`,
  `Papers.arxiv_2012_01848.ellipticEnergyNorm_add_le`.
- `Papers.arxiv_2012_01848.ellipticInv`, `Papers.arxiv_2012_01848.ellipticInv_def`,
  `Papers.arxiv_2012_01848.apply_ellipticInv`, `Papers.arxiv_2012_01848.ellipticInv_apply_self`,
  `Papers.arxiv_2012_01848.ellipticInv_comp_self`,
  `Papers.arxiv_2012_01848.comp_ellipticInv_self`,
  `Papers.arxiv_2012_01848.ellipticPrecondOp`, `Papers.arxiv_2012_01848.ellipticPrecondOp_def`,
  `Papers.arxiv_2012_01848.qA_ellipticPrecondOp`,
  `Papers.arxiv_2012_01848.apply_ellipticPrecondOp_comm`,
  `Papers.arxiv_2012_01848.qA_ellipticPrecondOp_comm`.
- `Papers.arxiv_2012_01848.chebCorrectionPoly`,
  `Papers.arxiv_2012_01848.chebCorrectionPoly_def`,
  `Papers.arxiv_2012_01848.chebyshevResidualPoly_zero`,
  `Papers.arxiv_2012_01848.chebyshevResidualPoly_eval_zero_of_lt`,
  `Papers.arxiv_2012_01848.one_sub_chebyshevResidualPoly_eq_X_mul_chebCorrectionPoly`,
  `Papers.arxiv_2012_01848.chebCorrectionPoly_mem_degreeLT`,
  `Papers.arxiv_2012_01848.chebApproxInv`, `Papers.arxiv_2012_01848.chebApproxInv_def`,
  `Papers.arxiv_2012_01848.chebApproxInv_comp_bilin`,
  `Papers.arxiv_2012_01848.chebApproxInv_eq_one_sub_comp_ellipticInv`,
  `Papers.arxiv_2012_01848.chebApproxInv_symm`,
  `Papers.arxiv_2012_01848.chebIterate`, `Papers.arxiv_2012_01848.chebIterate_def`,
  `Papers.arxiv_2012_01848.chebIterate_zero_steps`,
  `Papers.arxiv_2012_01848.chebIterate_zero_init`,
  `Papers.arxiv_2012_01848.chebIterate_sub_solution`,
  `Papers.arxiv_2012_01848.erratum4_chebApproxInv_literal_false`.
- `Papers.arxiv_2012_01848.ellipticEnergyNorm_aeval_chebyshevResidualPoly_le`,
  `Papers.arxiv_2012_01848.ellipticEnergyNorm_chebIterate_sub_le`,
  `Papers.arxiv_2012_01848.ellipticEnergyNorm_chebApproxInv_sub_le`,
  `Papers.arxiv_2012_01848.cheb_exact_of_eq`, `Papers.arxiv_2012_01848.exists_least_chebSteps`.
- `Papers.arxiv_2012_01848.matrixEllipticForm`,
  `Papers.arxiv_2012_01848.matrixEllipticForm_def`,
  `Papers.arxiv_2012_01848.matrixEllipticForm_apply`,
  `Papers.arxiv_2012_01848.matrixEllipticForm_symm`,
  `Papers.arxiv_2012_01848.isCoercive_matrixEllipticForm`,
  `Papers.arxiv_2012_01848.matrixEllipticForm_bounds_of_spectrum_subset_Icc`,
  `Papers.arxiv_2012_01848.ellipticEnergyNorm_chebIterate_matrix_le`,
  `Papers.arxiv_2012_01848.ellipticChebyshev_fin_two_witness`,
  `Papers.arxiv_2012_01848.ellipticChebyshev_lp_two_witness`.

## Source correspondence

Read against `paper_arxiv.tex`, Section 6.1 (lines 1225–1246,
1262–1266):
- Elliptic operator setting $P = Y$, $A = A^* : Y \to Y^*$ (lines 1227–1234):
  `Papers.arxiv_2012_01848.ellipticEnergyNorm`, `Papers.arxiv_2012_01848.ellipticInv`,
  `Papers.arxiv_2012_01848.ellipticPrecondOp`,
  `Papers.arxiv_2012_01848.apply_ellipticPrecondOp_comm`.
- Chebyshev preconditioner $\widetilde{A}^{-1}$ and error polynomial $p_k(Q_A^{-1} A)$
  (lines 1234–1239): `Papers.arxiv_2012_01848.chebCorrectionPoly`,
  `Papers.arxiv_2012_01848.chebApproxInv`,
  `Papers.arxiv_2012_01848.chebIterate`, `Papers.arxiv_2012_01848.chebIterate_sub_solution`,
  `Papers.arxiv_2012_01848.erratum4_chebApproxInv_literal_false`.
- Linear convergence rate `\label{eq:chebyest}` (eq. (23), lines 1240–1244):
  `Papers.arxiv_2012_01848.ellipticEnergyNorm_aeval_chebyshevResidualPoly_le`,
  `Papers.arxiv_2012_01848.ellipticEnergyNorm_chebIterate_sub_le`,
  `Papers.arxiv_2012_01848.ellipticEnergyNorm_chebApproxInv_sub_le`,
  `Papers.arxiv_2012_01848.cheb_exact_of_eq`.
- Minimal Chebyshev iteration count for relative tolerance $\Lambda_{\widetilde{A}}$
  (lines 1262–1266): `Papers.arxiv_2012_01848.exists_least_chebSteps`,
  `Papers.arxiv_2012_01848.ellipticEnergyNorm_chebIterate_matrix_le`,
  `Papers.arxiv_2012_01848.ellipticChebyshev_fin_two_witness`,
  `Papers.arxiv_2012_01848.ellipticChebyshev_lp_two_witness`.

## Formalization Notes

- **Erratum 4 (`paper_arxiv.tex`, Section 6.1, line 1236)**:
  After stating $(x_k - x_*) = p_k(Q_A^{-1} A)(x_0 - x_*)$ with $p_k(0) = 1$, line 1236 defines
  $\widetilde{A}^{-1} := p_k(Q_A^{-1} A)$. First, $p_k(Q_A^{-1} A) : Y \to Y$ has domain $Y$ rather
  than $Y^*$. Second, even on $Y = \mathbb{R} \simeq \mathbb{R}^*$, $p_k(Q_A^{-1} A)$ is the *error
  propagation operator* $I - \widetilde{A}^{-1} A$ (which converges to $0$, not $A^{-1}$, as
  $k \to \infty$): for $a(u, v) = 2 u v$, $q_A(u, v) = u v$, $[\varsigma_{\min}, \varsigma_{\max}] =
  [1, 3]$, and $k = 2$, $p_2(2) = -1 / 7 < 0$ whereas $A^{-1}(1) = 1 / 2$
  (`Papers.arxiv_2012_01848.erratum4_chebApproxInv_literal_false`). Setting $x_0 = 0$ in
  $x_k - x_* = p_k(Q_A^{-1} A)(x_0 - x_*)$ yields the unique repaired linear preconditioner
  $\widetilde{A}^{-1} = q_k(Q_A^{-1} A) Q_A^{-1} = (I - p_k(Q_A^{-1} A)) A^{-1} : Y^* \to_L Y$
  (`Papers.arxiv_2012_01848.chebApproxInv`), where $1 - p_k(X) = X q_k(X)$.
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder ComplexOrder

namespace Papers.arxiv_2012_01848

section BilinearHelpers

variable {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma cauchy_schwarz_symm_psd {a : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (ha_nn : ∀ u : Y, 0 ≤ a u u) (u v : Y) :
    (a u v) ^ 2 ≤ a u u * a v v := by
  rcases eq_or_lt_of_le (ha_nn v) with hvv0 | hvvpos
  · have hquad : ∀ t : ℝ, 0 ≤ a u u + 2 * t * a u v := fun t ↦ by
      have hnn := ha_nn (u + t • v)
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ha_symm v u, ← hvv0,
        mul_zero, add_zero] at hnn
      linarith
    have h0 : a u v = 0 := by
      by_contra hne
      have ht := hquad ((-a u u - 1) / (2 * a u v))
      have hcalc : a u u + 2 * ((-a u u - 1) / (2 * a u v)) * a u v = -1 := by
        field_simp [hne]; ring
      linarith
    rw [h0, ← hvv0]; simp
  · have hnn := ha_nn (a v v • u - a u v • v)
    have hexp : a (a v v • u - a u v • v) (a v v • u - a u v • v) =
        a v v * (a u u * a v v - (a u v) ^ 2) := by
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, ha_symm v u]
      ring
    rw [hexp] at hnn
    linarith [nonneg_of_mul_nonneg_right hnn hvvpos]

private lemma self_adjoint_quad_bound {a : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (ha_nn : ∀ u : Y, 0 ≤ a u u)
    {S : Y →L[ℝ] Y} (hS_symm : ∀ u v : Y, a (S u) v = a u (S v))
    {r : ℝ} (hr : 0 ≤ r) (hS_ray : ∀ v : Y, |a (S v) v| ≤ r * a v v) (u : Y) :
    a (S u) (S u) ≤ r ^ 2 * a u u := by
  set w := S u
  rcases eq_or_lt_of_le (ha_nn w) with hw0 | hwpos
  · rw [← hw0]; exact mul_nonneg (sq_nonneg r) (ha_nn u)
  · rcases eq_or_lt_of_le (ha_nn u) with hu0 | hupos
    · have hcs := cauchy_schwarz_symm_psd ha_symm ha_nn u (S w)
      rw [← hS_symm u w, ← hu0, zero_mul] at hcs
      linarith [sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))]
    · set α := Real.sqrt (a w w)
      set β := Real.sqrt (a u u)
      have hα2 : α ^ 2 = a w w := Real.sq_sqrt hwpos.le
      have hβ2 : β ^ 2 = a u u := Real.sq_sqrt hupos.le
      have hplus := (le_abs_self _).trans (hS_ray (α • u + β • w))
      have hminus := (neg_le_abs _).trans (hS_ray (α • u - β • w))
      have hlhs : a (S (α • u + β • w)) (α • u + β • w) -
          a (S (α • u - β • w)) (α • u - β • w) = 4 * α * β * a w w := by
        simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
        have h1 : a (S u) w = a w w := rfl
        have h2 : a (S w) u = a w w := by rw [hS_symm, ha_symm]
        rw [h1, h2]; ring
      have hrhs : r * a (α • u + β • w) (α • u + β • w) +
          r * a (α • u - β • w) (α • u - β • w) =
          2 * r * (α ^ 2 * a u u + β ^ 2 * a w w) := by
        simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
          ha_symm w u]
        ring
      have h1 : 4 * (α * β) * a w w ≤ 2 * r * (α ^ 2 * a u u + β ^ 2 * a w w) := by linarith
      have h2 : α ^ 2 * a u u + β ^ 2 * a w w = 2 * (α ^ 2 * β ^ 2) := by
        rw [← hα2, ← hβ2]; ring
      have hcomb : 4 * (α * β) * a w w ≤ 4 * (α * β) * (r * α * β) := by
        rw [h2] at h1; linarith
      have hαβpos : 0 < α * β := mul_pos (Real.sqrt_pos.mpr hwpos) (Real.sqrt_pos.mpr hupos)
      have hle : a w w ≤ r * α * β := le_of_mul_le_mul_left hcomb (by positivity)
      have hsq_le : (a w w) ^ 2 ≤ (r * α * β) ^ 2 := by
        nlinarith [hwpos.le, mul_nonneg hr hαβpos.le]
      have hsq_eq : (r * α * β) ^ 2 = r ^ 2 * a w w * a u u := by
        calc (r * α * β) ^ 2 = r ^ 2 * α ^ 2 * β ^ 2 := by ring
          _ = r ^ 2 * a w w * a u u := by rw [hα2, hβ2]
      rw [hsq_eq] at hsq_le
      exact le_of_mul_le_mul_left (by nlinarith) hwpos

/-- Energy seminorm/norm `‖y‖_a = √(a y y)` induced by a continuous bilinear form `a` on `Y`. -/
noncomputable def ellipticEnergyNorm (a : Y →L[ℝ] Y →L[ℝ] ℝ) (y : Y) : ℝ :=
  Real.sqrt (a y y)

theorem ellipticEnergyNorm_def (a : Y →L[ℝ] Y →L[ℝ] ℝ) (y : Y) :
    ellipticEnergyNorm a y = Real.sqrt (a y y) := rfl

@[simp, grind =]
theorem ellipticEnergyNorm_zero (a : Y →L[ℝ] Y →L[ℝ] ℝ) :
    ellipticEnergyNorm a 0 = 0 := by
  simp [ellipticEnergyNorm_def]

@[simp, grind =]
theorem ellipticEnergyNorm_neg (a : Y →L[ℝ] Y →L[ℝ] ℝ) (y : Y) :
    ellipticEnergyNorm a (-y) = ellipticEnergyNorm a y := by
  simp [ellipticEnergyNorm_def]

/-- `Papers.arxiv_2012_01848.ellipticEnergyNorm` is always nonnegative. -/
theorem ellipticEnergyNorm_nonneg (a : Y →L[ℝ] Y →L[ℝ] ℝ) (y : Y) :
    0 ≤ ellipticEnergyNorm a y :=
  Real.sqrt_nonneg _

/-- Squaring `Papers.arxiv_2012_01848.ellipticEnergyNorm` recovers `a y y` when `0 ≤ a y y`. -/
theorem ellipticEnergyNorm_sq {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : ∀ y : Y, 0 ≤ a y y) (y : Y) :
    ellipticEnergyNorm a y ^ 2 = a y y :=
  Real.sq_sqrt (ha y)

/-- Absolute scalar homogeneity of `Papers.arxiv_2012_01848.ellipticEnergyNorm`. -/
theorem ellipticEnergyNorm_smul (a : Y →L[ℝ] Y →L[ℝ] ℝ) (c : ℝ) (y : Y) :
    ellipticEnergyNorm a (c • y) = |c| * ellipticEnergyNorm a y := by
  rw [ellipticEnergyNorm_def, ellipticEnergyNorm_def]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [show c * (c * a y y) = c ^ 2 * a y y by ring, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- Triangle inequality for `Papers.arxiv_2012_01848.ellipticEnergyNorm` when `a` is symmetric and
positive
semidefinite. -/
theorem ellipticEnergyNorm_add_le {a : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (ha_nn : ∀ y : Y, 0 ≤ a y y) (u v : Y) :
    ellipticEnergyNorm a (u + v) ≤ ellipticEnergyNorm a u + ellipticEnergyNorm a v := by
  have hcs := cauchy_schwarz_symm_psd ha_symm ha_nn u v
  have habs : a u v ≤ ellipticEnergyNorm a u * ellipticEnergyNorm a v := by
    have hsq : (a u v) ^ 2 ≤ (ellipticEnergyNorm a u * ellipticEnergyNorm a v) ^ 2 := by
      rw [mul_pow, ellipticEnergyNorm_sq ha_nn, ellipticEnergyNorm_sq ha_nn]
      exact hcs
    exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq
      (abs_of_nonneg (mul_nonneg (ellipticEnergyNorm_nonneg a u) (ellipticEnergyNorm_nonneg a v))))
  have hexp : a (u + v) (u + v) ≤ (ellipticEnergyNorm a u + ellipticEnergyNorm a v) ^ 2 := by
    simp only [map_add, add_apply, ha_symm v u]
    rw [add_sq, ellipticEnergyNorm_sq ha_nn, ellipticEnergyNorm_sq ha_nn]
    linarith
  rw [ellipticEnergyNorm_def, ← Real.sqrt_sq (add_nonneg (ellipticEnergyNorm_nonneg a u)
    (ellipticEnergyNorm_nonneg a v))]
  exact Real.sqrt_le_sqrt hexp

end BilinearHelpers

section EllipticNormZero

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- For a coercive continuous bilinear form `a`, `ellipticEnergyNorm a y = 0` iff `y = 0`. -/
theorem ellipticEnergyNorm_eq_zero_iff {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a) (y : Y) :
    ellipticEnergyNorm a y = 0 ↔ y = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hy ↦ by rw [hy, ellipticEnergyNorm_zero]⟩
  have hayy : a y y = 0 := (Real.sqrt_eq_zero (ha.apply_self_nonneg y)).mp h0
  rcases ha with ⟨C, hC, hle⟩
  have hnorm : C * ‖y‖ * ‖y‖ ≤ 0 := (hle y).trans hayy.le
  have hsq : ‖y‖ ^ 2 ≤ 0 := by nlinarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

end EllipticNormZero

section EllipticOperatorsAndChebyshev

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Exact inverse operator `A⁻¹ : StrongDual ℝ Y →L[ℝ] Y` of a coercive bilinear form `a`, supplied
by Lax–Milgram (`ha.solutionOfFunctional`). -/
noncomputable def ellipticInv {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a) :
    StrongDual ℝ Y →L[ℝ] Y :=
  ha.solutionOfFunctional

theorem ellipticInv_def {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a) :
    ellipticInv ha = ha.solutionOfFunctional := rfl

@[simp, grind =]
theorem apply_ellipticInv {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a) (f : StrongDual ℝ Y)
    (v : Y) :
    a (ellipticInv ha f) v = f v :=
  ha.apply_solutionOfFunctional_eq f v

@[simp, grind =]
theorem ellipticInv_apply_self {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a) (u : Y) :
    ellipticInv ha (a u) = u :=
  (ha.eq_solutionOfFunctional fun _ ↦ rfl).symm

@[simp, grind =]
theorem ellipticInv_comp_self {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a) :
    (ellipticInv ha).comp a = ContinuousLinearMap.id ℝ Y := by
  ext u
  exact ellipticInv_apply_self ha u

@[simp, grind =]
theorem comp_ellipticInv_self {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a) :
    a.comp (ellipticInv ha) = ContinuousLinearMap.id ℝ (StrongDual ℝ Y) := by
  ext f v
  exact apply_ellipticInv ha f v

/-- Preconditioned elliptic operator `Q_A⁻¹ A : Y →L[ℝ] Y` associated with bilinear forms `a` and
`qA` (`hqA : IsCoercive qA`). -/
noncomputable def ellipticPrecondOp (a qA : Y →L[ℝ] Y →L[ℝ] ℝ) (hqA : IsCoercive qA) :
    Y →L[ℝ] Y :=
  hqA.solutionOfFunctional.comp a

theorem ellipticPrecondOp_def (a qA : Y →L[ℝ] Y →L[ℝ] ℝ) (hqA : IsCoercive qA) :
    ellipticPrecondOp a qA hqA = hqA.solutionOfFunctional.comp a := rfl

@[simp, grind =]
theorem qA_ellipticPrecondOp (a qA : Y →L[ℝ] Y →L[ℝ] ℝ) (hqA : IsCoercive qA) (u v : Y) :
    qA (ellipticPrecondOp a qA hqA u) v = a u v :=
  hqA.apply_solutionOfFunctional_eq (a u) v

/-- `Papers.arxiv_2012_01848.ellipticPrecondOp` is self-adjoint with respect to `a` when both `a`
and `qA` are
symmetric. -/
theorem apply_ellipticPrecondOp_comm {a qA : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (hqA_symm : ∀ u v : Y, qA u v = qA v u)
    (hqA : IsCoercive qA) (u v : Y) :
    a (ellipticPrecondOp a qA hqA u) v = a u (ellipticPrecondOp a qA hqA v) := by
  calc
    a (ellipticPrecondOp a qA hqA u) v = a v (ellipticPrecondOp a qA hqA u) := ha_symm _ _
    _ = qA (ellipticPrecondOp a qA hqA v) (ellipticPrecondOp a qA hqA u) :=
        (qA_ellipticPrecondOp a qA hqA v _).symm
    _ = qA (ellipticPrecondOp a qA hqA u) (ellipticPrecondOp a qA hqA v) := hqA_symm _ _
    _ = a u (ellipticPrecondOp a qA hqA v) := qA_ellipticPrecondOp a qA hqA u _

/-- `Papers.arxiv_2012_01848.ellipticPrecondOp` is self-adjoint with respect to `qA` when both `a`
and `qA` are
symmetric. -/
theorem qA_ellipticPrecondOp_comm {a qA : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (hqA_symm : ∀ u v : Y, qA u v = qA v u)
    (hqA : IsCoercive qA) (u v : Y) :
    qA (ellipticPrecondOp a qA hqA u) v = qA u (ellipticPrecondOp a qA hqA v) := by
  rw [qA_ellipticPrecondOp, hqA_symm u, qA_ellipticPrecondOp, ha_symm]

/-- Chebyshev correction polynomial `q_k(X) = (1 - p_k(X)) / X` of degree `< k`. -/
noncomputable def chebCorrectionPoly (k : ℕ) (ςmin ςmax : ℝ) : Polynomial ℝ :=
  (1 - Polynomial.chebyshevResidualPoly k ςmin ςmax).divX

theorem chebCorrectionPoly_def (k : ℕ) (ςmin ςmax : ℝ) :
    chebCorrectionPoly k ςmin ςmax = (1 - Polynomial.chebyshevResidualPoly k ςmin ςmax).divX := rfl

/-- At `k = 0`, `Polynomial.chebyshevResidualPoly 0 ςmin ςmax = 1`. -/
@[simp, grind =]
theorem chebyshevResidualPoly_zero (ςmin ςmax : ℝ) :
    Polynomial.chebyshevResidualPoly 0 ςmin ςmax = 1 := by
  rw [Polynomial.chebyshevResidualPoly_def]
  simp

/-- Origin normalization `(chebyshevResidualPoly k ςmin ςmax).eval 0 = 1` for all `k : ℕ` when
`0 < ςmin < ςmax`. -/
theorem chebyshevResidualPoly_eval_zero_of_lt (k : ℕ) {ςmin ςmax : ℝ} (hmin : 0 < ςmin)
    (hminmax : ςmin < ςmax) :
    (Polynomial.chebyshevResidualPoly k ςmin ςmax).eval 0 = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact Polynomial.chebyshevResidualPoly_eval_zero hk hmin hminmax

/-- Exact factorization `1 - chebyshevResidualPoly k ςmin ςmax = X * chebCorrectionPoly k ςmin ςmax`
for all `k : ℕ` when `0 < ςmin < ςmax`. -/
theorem one_sub_chebyshevResidualPoly_eq_X_mul_chebCorrectionPoly (k : ℕ) {ςmin ςmax : ℝ}
    (hmin : 0 < ςmin) (hminmax : ςmin < ςmax) :
    1 - Polynomial.chebyshevResidualPoly k ςmin ςmax =
      Polynomial.X * chebCorrectionPoly k ςmin ςmax := by
  let P : Polynomial ℝ := 1 - Polynomial.chebyshevResidualPoly k ςmin ςmax
  have hP0 : P.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [P, chebyshevResidualPoly_eval_zero_of_lt k hmin hminmax]
  have hdiv := Polynomial.X_mul_divX_add P
  rw [hP0, map_zero, add_zero] at hdiv
  exact hdiv.symm

/-- For `1 ≤ k` and `0 < ςmin < ςmax`, `chebCorrectionPoly k ςmin ςmax` lies in `degreeLT ℝ k`. -/
theorem chebCorrectionPoly_mem_degreeLT {k : ℕ} (hk : 1 ≤ k) {ςmin ςmax : ℝ} (hmin : 0 < ςmin)
    (hminmax : ςmin < ςmax) :
    chebCorrectionPoly k ςmin ςmax ∈ Polynomial.degreeLT ℝ k := by
  rw [Polynomial.mem_degreeLT]
  let P : Polynomial ℝ := 1 - Polynomial.chebyshevResidualPoly k ςmin ςmax
  have hdegP : P.natDegree ≤ k := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    rw [Polynomial.natDegree_chebyshevResidualPoly hk hmin hminmax]
  rcases eq_or_ne (chebCorrectionPoly k ςmin ςmax) 0 with h0 | hne
  · simp [h0]
  · rw [Polynomial.degree_eq_natDegree hne]
    have hmul : Polynomial.X * chebCorrectionPoly k ςmin ςmax = P :=
      (one_sub_chebyshevResidualPoly_eq_X_mul_chebCorrectionPoly k hmin hminmax).symm
    have hX_ne : (Polynomial.X : Polynomial ℝ) ≠ 0 := Polynomial.X_ne_zero
    have hnat := congr_arg Polynomial.natDegree hmul
    rw [Polynomial.natDegree_mul hX_ne hne, Polynomial.natDegree_X] at hnat
    have hle : 1 + (chebCorrectionPoly k ςmin ςmax).natDegree ≤ k := hnat.trans_le hdegP
    have hlt_nat : (chebCorrectionPoly k ςmin ςmax).natDegree < k := by omega
    exact Nat.cast_lt.mpr hlt_nat

/-- Repaired Chebyshev polynomial approximate inverse `Ã⁻¹ : StrongDual ℝ Y →L[ℝ] Y` defined by
`q_k(Q_A⁻¹ A) ∘L Q_A⁻¹`, restoring affine consistency `(I - p_k(Q_A⁻¹ A)) A⁻¹`. -/
noncomputable def chebApproxInv (a qA : Y →L[ℝ] Y →L[ℝ] ℝ) (hqA : IsCoercive qA)
    (k : ℕ) (ςmin ςmax : ℝ) : StrongDual ℝ Y →L[ℝ] Y :=
  (Polynomial.aeval (ellipticPrecondOp a qA hqA) (chebCorrectionPoly k ςmin ςmax)).comp
    hqA.solutionOfFunctional

theorem chebApproxInv_def (a qA : Y →L[ℝ] Y →L[ℝ] ℝ) (hqA : IsCoercive qA)
    (k : ℕ) (ςmin ςmax : ℝ) :
    chebApproxInv a qA hqA k ςmin ςmax =
      (Polynomial.aeval (ellipticPrecondOp a qA hqA) (chebCorrectionPoly k ςmin ςmax)).comp
        hqA.solutionOfFunctional := rfl

/-- Exact operator identity `chebApproxInv ... ∘L a = id - p_k(Q_A⁻¹ A)` when `0 < ςmin < ςmax`. -/
theorem chebApproxInv_comp_bilin (a qA : Y →L[ℝ] Y →L[ℝ] ℝ) (hqA : IsCoercive qA) (k : ℕ)
    {ςmin ςmax : ℝ} (hmin : 0 < ςmin) (hminmax : ςmin < ςmax) :
    (chebApproxInv a qA hqA k ςmin ςmax).comp a =
      ContinuousLinearMap.id ℝ Y -
        Polynomial.aeval (ellipticPrecondOp a qA hqA)
          (Polynomial.chebyshevResidualPoly k ςmin ςmax) := by
  set T := ellipticPrecondOp a qA hqA
  have hcomp : ((Polynomial.aeval T (chebCorrectionPoly k ςmin ςmax)).comp
      hqA.solutionOfFunctional).comp a =
      (Polynomial.aeval T (chebCorrectionPoly k ςmin ςmax)) * T :=
    ContinuousLinearMap.comp_assoc _ _ _
  rw [chebApproxInv_def, hcomp,
    show Polynomial.aeval T (chebCorrectionPoly k ςmin ςmax) * T =
      Polynomial.aeval T (chebCorrectionPoly k ςmin ςmax * Polynomial.X) by
        rw [map_mul, Polynomial.aeval_X],
    mul_comm _ Polynomial.X,
    ← one_sub_chebyshevResidualPoly_eq_X_mul_chebCorrectionPoly k hmin hminmax,
    map_sub, map_one]
  rfl

/-- Representation of `Papers.arxiv_2012_01848.chebApproxInv` via the exact inverse
`ha.solutionOfFunctional`:
`chebApproxInv = (id - p_k(Q_A⁻¹ A)) ∘L A⁻¹`. -/
theorem chebApproxInv_eq_one_sub_comp_ellipticInv {a qA : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a)
    (hqA : IsCoercive qA) (k : ℕ) {ςmin ςmax : ℝ} (hmin : 0 < ςmin) (hminmax : ςmin < ςmax) :
    chebApproxInv a qA hqA k ςmin ςmax =
      (ContinuousLinearMap.id ℝ Y -
        Polynomial.aeval (ellipticPrecondOp a qA hqA)
          (Polynomial.chebyshevResidualPoly k ςmin ςmax)).comp ha.solutionOfFunctional := by
  ext f
  have h := DFunLike.congr_fun (chebApproxInv_comp_bilin a qA hqA k hmin hminmax)
    (ha.solutionOfFunctional f)
  have haf : a (ha.solutionOfFunctional f) = f := by
    ext v; exact ha.apply_solutionOfFunctional_eq f v
  simpa [ContinuousLinearMap.comp_apply, haf] using h

omit [CompleteSpace Y] in
private lemma aeval_symm_of_symm {a : Y →L[ℝ] Y →L[ℝ] ℝ} {S : Y →L[ℝ] Y}
    (hS : ∀ u v : Y, a (S u) v = a u (S v)) (P : Polynomial ℝ) (u v : Y) :
    a (Polynomial.aeval S P u) v = a u (Polynomial.aeval S P v) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_apply]
    rw [hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    simp only [smul_apply, map_smul, smul_eq_mul]
    congr 1
    induction n generalizing u v with
    | zero => rfl
    | succ n ihn =>
      calc
        a ((S ^ (n + 1)) u) v = a (S ((S ^ n) u)) v := by
          rw [pow_succ' S n, mul_apply_eq_comp]
        _ = a ((S ^ n) u) (S v) := hS _ _
        _ = a u ((S ^ n) (S v)) := ihn u (S v)
        _ = a u ((S ^ (n + 1)) v) := by
          rw [pow_succ S n, mul_apply_eq_comp]

/-- Dual symmetry of `Papers.arxiv_2012_01848.chebApproxInv`: `f (Ã⁻¹ g) = g (Ã⁻¹ f)` when `a`
and `qA` are
symmetric and coercive and `0 < ςmin < ςmax`. -/
theorem chebApproxInv_symm {a qA : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (hqA_symm : ∀ u v : Y, qA u v = qA v u)
    (ha : IsCoercive a) (hqA : IsCoercive qA) (k : ℕ) {ςmin ςmax : ℝ} (hmin : 0 < ςmin)
    (hminmax : ςmin < ςmax) (f g : StrongDual ℝ Y) :
    f (chebApproxInv a qA hqA k ςmin ςmax g) = g (chebApproxInv a qA hqA k ςmin ςmax f) := by
  rw [chebApproxInv_eq_one_sub_comp_ellipticInv ha hqA k hmin hminmax]
  set uf := ha.solutionOfFunctional f
  set ug := ha.solutionOfFunctional g
  set P := Polynomial.aeval (ellipticPrecondOp a qA hqA)
    (Polynomial.chebyshevResidualPoly k ςmin ςmax)
  have hPsymm := aeval_symm_of_symm (apply_ellipticPrecondOp_comm ha_symm hqA_symm hqA)
    (Polynomial.chebyshevResidualPoly k ςmin ςmax)
  have hf_eq : ∀ w : Y, f w = a uf w := fun w ↦ (ha.apply_solutionOfFunctional_eq f w).symm
  have hg_eq : ∀ w : Y, g w = a ug w := fun w ↦ (ha.apply_solutionOfFunctional_eq g w).symm
  rw [hf_eq, hg_eq]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, map_sub]
  rw [ha_symm uf ug, ha_symm uf (P ug), hPsymm ug uf]

/-- The `k`-th Chebyshev semi-iterate `x_k = Ã⁻¹ f + p_k(Q_A⁻¹ A) x₀` for solving `A x = f` from
initial guess `x₀`. -/
noncomputable def chebIterate (a qA : Y →L[ℝ] Y →L[ℝ] ℝ) (hqA : IsCoercive qA)
    (k : ℕ) (ςmin ςmax : ℝ) (f : StrongDual ℝ Y) (x₀ : Y) : Y :=
  chebApproxInv a qA hqA k ςmin ςmax f +
    Polynomial.aeval (ellipticPrecondOp a qA hqA)
      (Polynomial.chebyshevResidualPoly k ςmin ςmax) x₀

theorem chebIterate_def (a qA : Y →L[ℝ] Y →L[ℝ] ℝ) (hqA : IsCoercive qA)
    (k : ℕ) (ςmin ςmax : ℝ) (f : StrongDual ℝ Y) (x₀ : Y) :
    chebIterate a qA hqA k ςmin ςmax f x₀ =
      chebApproxInv a qA hqA k ςmin ςmax f +
        Polynomial.aeval (ellipticPrecondOp a qA hqA)
          (Polynomial.chebyshevResidualPoly k ςmin ςmax) x₀ := rfl

@[simp, grind =]
theorem chebIterate_zero_steps (a qA : Y →L[ℝ] Y →L[ℝ] ℝ) (hqA : IsCoercive qA)
    (ςmin ςmax : ℝ) (f : StrongDual ℝ Y) (x₀ : Y) :
    chebIterate a qA hqA 0 ςmin ςmax f x₀ = x₀ := by
  simp [chebIterate_def, chebApproxInv_def, chebCorrectionPoly_def]

@[simp, grind =]
theorem chebIterate_zero_init (a qA : Y →L[ℝ] Y →L[ℝ] ℝ) (hqA : IsCoercive qA)
    (k : ℕ) (ςmin ςmax : ℝ) (f : StrongDual ℝ Y) :
    chebIterate a qA hqA k ςmin ςmax f 0 = chebApproxInv a qA hqA k ςmin ςmax f := by
  simp [chebIterate_def]

/-- Exact error propagation identity `(x_k - x_*) = p_k(Q_A⁻¹ A)(x₀ - x_*)` for
`Papers.arxiv_2012_01848.chebIterate` when `0 < ςmin < ςmax`. -/
theorem chebIterate_sub_solution {a qA : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a)
    (hqA : IsCoercive qA) (k : ℕ) {ςmin ςmax : ℝ} (hmin : 0 < ςmin) (hminmax : ςmin < ςmax)
    (f : StrongDual ℝ Y) (x₀ : Y) :
    chebIterate a qA hqA k ςmin ςmax f x₀ - ha.solutionOfFunctional f =
      Polynomial.aeval (ellipticPrecondOp a qA hqA)
        (Polynomial.chebyshevResidualPoly k ςmin ςmax) (x₀ - ha.solutionOfFunctional f) := by
  rw [chebIterate_def, chebApproxInv_eq_one_sub_comp_ellipticInv ha hqA k hmin hminmax]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, map_sub]
  abel

/-! ### Chebyshev convergence rate (eq. (23)) and minimal step count -/

private lemma chebyshev_T_sq_add_one_sub_X_sq_mul_U_sq (k : ℤ) :
    Polynomial.Chebyshev.T ℝ k ^ 2 +
      (1 - Polynomial.X ^ 2) * Polynomial.Chebyshev.U ℝ (k - 1) ^ 2 = 1 := by
  have hS := congr_arg (·.comp (2 * Polynomial.X))
    (Polynomial.Chebyshev.S_sq_add_S_sq ℝ (k - 1))
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.mul_comp,
    Polynomial.one_comp, Polynomial.X_comp, Polynomial.Chebyshev.S_comp_two_mul_X,
    sub_add_cancel] at hS
  have hT := Polynomial.Chebyshev.T_eq_U_sub_X_mul_U ℝ k
  linear_combination
    (Polynomial.Chebyshev.T ℝ k + Polynomial.Chebyshev.U ℝ k -
      Polynomial.X * Polynomial.Chebyshev.U ℝ (k - 1)) * hT + hS

private lemma chebyshev_T_eval_half_add_inv {z : ℝ} (hz : z ≠ 0) :
    ∀ k : ℕ, (Polynomial.Chebyshev.T ℝ k).eval ((z + z⁻¹) / 2) = (z ^ k + z ^ (-(k : ℤ))) / 2
  | 0 => by norm_num
  | 1 => by simp
  | k + 2 => by
    have hrec : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
        2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.T ℝ k := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_assoc] using
        Polynomial.Chebyshev.T_add_two ℝ k
    rw [hrec]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [chebyshev_T_eval_half_add_inv hz (k + 1), chebyshev_T_eval_half_add_inv hz k]
    have hzinv : ∀ m : ℕ, z ^ (-(m : ℤ)) = (z⁻¹) ^ m := fun m ↦ by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hzinv (k + 2), hzinv (k + 1), hzinv k]
    have h1 : z ^ (k + 2) = z * z ^ (k + 1) := by ring
    have h2 : (z⁻¹) ^ (k + 2) = z⁻¹ * (z⁻¹) ^ (k + 1) := by ring
    have h3 : z * (z⁻¹) ^ (k + 1) = (z⁻¹) ^ k := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    have h4 : z⁻¹ * z ^ (k + 1) = z ^ k := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    linear_combination -h1 / 2 - h2 / 2 + h3 / 2 + h4 / 2

private lemma ratio_eq_half_rho_add_inv {ςmin ςmax : ℝ} (hmin : 0 < ςmin) (hminmax : ςmin < ςmax) :
    let κ := ςmax / ςmin
    let ρ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    0 < ρ ∧ ρ < 1 ∧ (ςmax + ςmin) / (ςmax - ςmin) = (ρ + ρ⁻¹) / 2 := by
  dsimp only
  set κ := ςmax / ςmin
  have hκ_gt : 1 < κ := (one_lt_div hmin).mpr hminmax
  have hsqrt_gt : 1 < Real.sqrt κ := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  set ρ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
  have hs_add : 0 < Real.sqrt κ + 1 := by positivity
  have hs_sub : 0 < Real.sqrt κ - 1 := sub_pos.mpr hsqrt_gt
  have hρ_pos : 0 < ρ := div_pos hs_sub hs_add
  have hρ_lt : ρ < 1 := (div_lt_one hs_add).mpr (by linarith)
  refine ⟨hρ_pos, hρ_lt, ?_⟩
  have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (by positivity)
  have hκ_sub : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ_gt.ne'
  have hdiff_sq : (Real.sqrt κ + 1) * (Real.sqrt κ - 1) = κ - 1 := by linear_combination hsq
  have hmax : ςmax = κ * ςmin := (div_mul_cancel₀ ςmax hmin.ne').symm
  rw [show (ςmax + ςmin) / (ςmax - ςmin) = (κ + 1) / (κ - 1) by
    rw [hmax]; field_simp [hmin.ne', hκ_sub]]
  dsimp only [ρ]
  rw [inv_div]
  field_simp [hs_add.ne', hs_sub.ne', hκ_sub]
  linear_combination 2 * (κ + 1) * hdiff_sq - 2 * (κ - 1) * hsq

private lemma ellipticPrecondOp_rayleigh_bounds {a qA : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (hqA_symm : ∀ u v : Y, qA u v = qA v u)
    (hqA : IsCoercive qA) {ςmin ςmax : ℝ} (hmin : 0 < ςmin) (hminmax : ςmin ≤ ςmax)
    (hspec : ∀ y : Y, ςmin * qA y y ≤ a y y ∧ a y y ≤ ςmax * qA y y) (y : Y) :
    ςmin * a y y ≤ a (ellipticPrecondOp a qA hqA y) y ∧
      a (ellipticPrecondOp a qA hqA y) y ≤ ςmax * a y y := by
  set g := ellipticPrecondOp a qA hqA y
  have ha_nn : ∀ u : Y, 0 ≤ a u u := fun u ↦ by
    have hq_nn := hqA.apply_self_nonneg u
    nlinarith [(hspec u).1]
  have hqA_nn : ∀ u : Y, 0 ≤ qA u u := hqA.apply_self_nonneg
  have haggy : a g y = qA g g := by rw [ha_symm, ← qA_ellipticPrecondOp]
  have hayy : a y y = qA g y := (qA_ellipticPrecondOp a qA hqA y y).symm
  constructor
  · rcases eq_or_lt_of_le (ha_nn y) with hy0 | hypos
    · rw [← hy0, mul_zero, haggy]; exact hqA_nn g
    · have hcs := cauchy_schwarz_symm_psd hqA_symm hqA_nn g y
      rw [← hayy] at hcs
      have hmul : a y y * (ςmin * a y y) ≤ a y y * qA g g := by
        have h1 : ςmin * qA y y ≤ a y y := (hspec y).1
        have h2 : ςmin * (a y y) ^ 2 ≤ qA g g * (ςmin * qA y y) := by nlinarith [hqA_nn g]
        have h3 : qA g g * (ςmin * qA y y) ≤ qA g g * a y y :=
          mul_le_mul_of_nonneg_left h1 (hqA_nn g)
        nlinarith
      rw [haggy]
      exact le_of_mul_le_mul_left hmul hypos
  · rcases eq_or_lt_of_le (hqA_nn g) with hg0 | hgpos
    · rw [haggy, ← hg0]; exact mul_nonneg (hmin.le.trans hminmax) (ha_nn y)
    · have hcs := cauchy_schwarz_symm_psd ha_symm ha_nn y g
      rw [ha_symm y g, haggy] at hcs
      have hmul : qA g g * qA g g ≤ qA g g * (ςmax * a y y) := by
        have h1 : a g g ≤ ςmax * qA g g := (hspec g).2
        have h2 : a y y * a g g ≤ a y y * (ςmax * qA g g) :=
          mul_le_mul_of_nonneg_left h1 (ha_nn y)
        linarith
      rw [haggy]
      exact le_of_mul_le_mul_left hmul hgpos

/-- **Operator energy contraction of `Polynomial.chebyshevResidualPoly`** on an arbitrary real
Hilbert space `Y`: when `ςmin * qA y y ≤ a y y ≤ ςmax * qA y y` (`0 < ςmin < ςmax`),
`‖p_k(Q_A⁻¹ A) y‖_a ≤ 2 * (ρ ^ k + ρ ^ (-(k : ℤ)))⁻¹ * ‖y‖_a`. -/
theorem ellipticEnergyNorm_aeval_chebyshevResidualPoly_le {a qA : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (hqA_symm : ∀ u v : Y, qA u v = qA v u)
    (hqA : IsCoercive qA) {ςmin ςmax : ℝ} (hmin : 0 < ςmin) (hminmax : ςmin < ςmax)
    (hspec : ∀ y : Y, ςmin * qA y y ≤ a y y ∧ a y y ≤ ςmax * qA y y) (k : ℕ) (y : Y) :
    let κ := ςmax / ςmin
    let ρ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    ellipticEnergyNorm a
      (Polynomial.aeval (ellipticPrecondOp a qA hqA)
        (Polynomial.chebyshevResidualPoly k ςmin ςmax) y) ≤
      2 * (ρ ^ k + ρ ^ (-(k : ℤ)))⁻¹ * ellipticEnergyNorm a y := by
  dsimp only
  have ha_nn : ∀ u : Y, 0 ≤ a u u := fun u ↦ by
    have := hqA.apply_self_nonneg u; nlinarith [(hspec u).1]
  set T := ellipticPrecondOp a qA hqA
  set S := Polynomial.aeval T (Polynomial.chebyshevAffineMap ςmin ςmax)
  have hT_symm : ∀ u v : Y, a (T u) v = a u (T v) :=
    apply_ellipticPrecondOp_comm ha_symm hqA_symm hqA
  have hS_symm : ∀ u v : Y, a (S u) v = a u (S v) :=
    aeval_symm_of_symm hT_symm (Polynomial.chebyshevAffineMap ςmin ςmax)
  have hsub_pos : 0 < ςmax - ςmin := sub_pos.mpr hminmax
  have hS_ray : ∀ v : Y, |a (S v) v| ≤ 1 * a v v := fun v ↦ by
    have hSv : S v = ((ςmax + ςmin) / (ςmax - ςmin)) • v - (2 / (ςmax - ςmin)) • T v := by
      dsimp only [S]
      rw [Polynomial.chebyshevAffineMap_def, map_sub, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rfl
    have hval : a (S v) v = ((ςmax + ςmin) * a v v - 2 * a (T v) v) / (ςmax - ςmin) := by
      rw [hSv, map_sub, map_smul, map_smul, sub_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul]
      field_simp [hsub_pos.ne']
    have hray := ellipticPrecondOp_rayleigh_bounds ha_symm hqA_symm hqA hmin hminmax.le hspec v
    change ςmin * a v v ≤ a (T v) v ∧ a (T v) v ≤ ςmax * a v v at hray
    rw [hval, one_mul]
    rcases eq_or_lt_of_le (ha_nn v) with hv0 | hvpos
    · rw [← hv0, mul_zero, mul_zero] at hray
      have hTv0 : a (T v) v = 0 := le_antisymm hray.2 hray.1
      rw [← hv0, hTv0]; simp
    · rw [abs_div, abs_of_pos hsub_pos, div_le_iff₀ hsub_pos, abs_le]
      constructor <;> linarith [hray.1, hray.2]
  have hS_quad : ∀ w : Y, a (S w) (S w) ≤ a w w := fun w ↦ by
    simpa using self_adjoint_quad_bound ha_symm ha_nn hS_symm zero_le_one hS_ray w
  set Tk := Polynomial.aeval S (Polynomial.Chebyshev.T ℝ k)
  set Uk := Polynomial.aeval S (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1))
  have hTk_symm : ∀ u v : Y, a (Tk u) v = a u (Tk v) :=
    aeval_symm_of_symm hS_symm _
  have hUk_symm : ∀ u v : Y, a (Uk u) v = a u (Uk v) :=
    aeval_symm_of_symm hS_symm _
  have hpoly : Polynomial.Chebyshev.T ℝ k * Polynomial.Chebyshev.T ℝ k +
      Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1) *
        (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1) -
          Polynomial.X * (Polynomial.X * Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1))) = 1 := by
    linear_combination chebyshev_T_sq_add_one_sub_X_sq_mul_U_sq k
  have hop0 : Tk * Tk + Uk * (Uk - S * (S * Uk)) = 1 := by
    simpa only [map_add, map_mul, map_sub, map_one, Polynomial.aeval_X, Tk, Uk] using
      congr_arg (Polynomial.aeval S) hpoly
  have hop : a ((Tk * Tk + Uk * (Uk - S * (S * Uk))) y) y = a y y := by
    rw [hop0, one_apply_eq_self]
  simp only [add_apply, sub_apply, mul_apply_eq_comp, map_add] at hop
  have h1 : a (Tk (Tk y)) y = a (Tk y) (Tk y) := hTk_symm (Tk y) y
  have h2 : a (Uk (Uk y - S (S (Uk y)))) y = a (Uk y) (Uk y) - a (S (Uk y)) (S (Uk y)) := by
    rw [hUk_symm _ y, map_sub, sub_apply, hS_symm (S (Uk y)) (Uk y)]
  rw [h1, h2] at hop
  have hTk_le : a (Tk y) (Tk y) ≤ a y y := by
    linarith [hS_quad (Uk y)]
  have hTk_norm : ellipticEnergyNorm a (Tk y) ≤ ellipticEnergyNorm a y :=
    Real.sqrt_le_sqrt hTk_le
  obtain ⟨hρ_pos, _, hratio⟩ := ratio_eq_half_rho_add_inv hmin hminmax
  set κ := ςmax / ςmin
  set ρ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
  let denom := (Polynomial.Chebyshev.T ℝ k).eval ((ςmax + ςmin) / (ςmax - ςmin))
  have hdenom_eq : denom = (ρ ^ k + ρ ^ (-(k : ℤ))) / 2 := by
    dsimp only [denom]
    rw [hratio, chebyshev_T_eval_half_add_inv hρ_pos.ne' k]
  have hdenom_pos : 0 < denom := by
    rw [hdenom_eq]
    have h1 : 0 < ρ ^ k := pow_pos hρ_pos k
    have h2 : 0 < ρ ^ (-(k : ℤ)) := zpow_pos hρ_pos _
    linarith
  have hres_apply : Polynomial.aeval T (Polynomial.chebyshevResidualPoly k ςmin ςmax) y =
      denom⁻¹ • Tk y := by
    rw [Polynomial.chebyshevResidualPoly_def, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_comp, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_apply]
  have hdenom_inv : denom⁻¹ = 2 * (ρ ^ k + ρ ^ (-(k : ℤ)))⁻¹ := by
    rw [hdenom_eq, inv_div, div_eq_mul_inv]
  rw [hres_apply, ellipticEnergyNorm_smul a, abs_of_pos (inv_pos.mpr hdenom_pos), hdenom_inv]
  exact mul_le_mul_of_nonneg_left hTk_norm
    (by rw [← hdenom_inv]; exact inv_nonneg.mpr hdenom_pos.le)

/-- **Chebyshev semi-iteration linear convergence rate** on an arbitrary real Hilbert space `Y`:
`‖x_k - x_*‖_a ≤ 2 * (ρ ^ k + ρ ^ (-k))⁻¹ * ‖x₀ - x_*‖_a`. -/
theorem ellipticEnergyNorm_chebIterate_sub_le {a qA : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (hqA_symm : ∀ u v : Y, qA u v = qA v u)
    (ha : IsCoercive a) (hqA : IsCoercive qA) {ςmin ςmax : ℝ} (hmin : 0 < ςmin)
    (hminmax : ςmin < ςmax)
    (hspec : ∀ y : Y, ςmin * qA y y ≤ a y y ∧ a y y ≤ ςmax * qA y y)
    (f : StrongDual ℝ Y) (x₀ : Y) (k : ℕ) :
    let xStar := ha.solutionOfFunctional f
    let κ := ςmax / ςmin
    let ρ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    ellipticEnergyNorm a (chebIterate a qA hqA k ςmin ςmax f x₀ - xStar) ≤
      2 * (ρ ^ k + ρ ^ (-(k : ℤ)))⁻¹ * ellipticEnergyNorm a (x₀ - xStar) := by
  dsimp only
  rw [chebIterate_sub_solution ha hqA k hmin hminmax f x₀]
  exact ellipticEnergyNorm_aeval_chebyshevResidualPoly_le ha_symm hqA_symm hqA hmin hminmax hspec k
    (x₀ - ha.solutionOfFunctional f)

/-- **Relative energy error bound of `Papers.arxiv_2012_01848.chebApproxInv`** (`x₀ = 0`
specialization):
`‖(Ã⁻¹ - A⁻¹) f‖_a ≤ 2 * (ρ ^ k + ρ ^ (-k))⁻¹ * ‖A⁻¹ f‖_a`. -/
theorem ellipticEnergyNorm_chebApproxInv_sub_le {a qA : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (hqA_symm : ∀ u v : Y, qA u v = qA v u)
    (ha : IsCoercive a) (hqA : IsCoercive qA) {ςmin ςmax : ℝ} (hmin : 0 < ςmin)
    (hminmax : ςmin < ςmax)
    (hspec : ∀ y : Y, ςmin * qA y y ≤ a y y ∧ a y y ≤ ςmax * qA y y)
    (f : StrongDual ℝ Y) (k : ℕ) :
    let κ := ςmax / ςmin
    let ρ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    ellipticEnergyNorm a ((chebApproxInv a qA hqA k ςmin ςmax - ha.solutionOfFunctional) f) ≤
      2 * (ρ ^ k + ρ ^ (-(k : ℤ)))⁻¹ * ellipticEnergyNorm a (ha.solutionOfFunctional f) := by
  dsimp only
  have h := ellipticEnergyNorm_chebIterate_sub_le ha_symm hqA_symm ha hqA hmin hminmax hspec f 0 k
  simpa [sub_apply] using h

/-- **Degenerate exact-preconditioner case (`ςmin = ςmax`)**: when `a y y = ςmin * qA y y` for all
`y`, `ςmin⁻¹ • Q_A⁻¹` equals `A⁻¹` and one preconditioned Richardson step solves `A x = f` from any
initial iterate `x₀`. -/
theorem cheb_exact_of_eq {a qA : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (hqA_symm : ∀ u v : Y, qA u v = qA v u)
    (ha : IsCoercive a) (hqA : IsCoercive qA) {ςmin : ℝ} (hmin : 0 < ςmin)
    (hspec : ∀ y : Y, ςmin * qA y y ≤ a y y ∧ a y y ≤ ςmin * qA y y) :
    ςmin⁻¹ • hqA.solutionOfFunctional = ha.solutionOfFunctional ∧
      ∀ (f : StrongDual ℝ Y) (x₀ : Y),
        x₀ + ςmin⁻¹ • hqA.solutionOfFunctional (f - a x₀) = ha.solutionOfFunctional f := by
  have hdiag : ∀ y : Y, a y y = ςmin * qA y y := fun y ↦ le_antisymm (hspec y).2 (hspec y).1
  have hbilin : ∀ u v : Y, a u v = ςmin * qA u v := fun u v ↦ by
    have h1 := hdiag (u + v)
    simp only [map_add, add_apply, ha_symm v u, hqA_symm v u, hdiag u, hdiag v] at h1
    linarith
  have hop : ςmin⁻¹ • hqA.solutionOfFunctional = ha.solutionOfFunctional := by
    ext f
    refine ha.eq_solutionOfFunctional fun v ↦ ?_
    rw [smul_apply, map_smul, smul_apply, smul_eq_mul,
      hbilin, ← mul_assoc, inv_mul_cancel₀ hmin.ne', one_mul, hqA.apply_solutionOfFunctional_eq]
  refine ⟨hop, fun f x₀ ↦ ?_⟩
  have hsub : ςmin⁻¹ • hqA.solutionOfFunctional (f - a x₀) =
      ha.solutionOfFunctional f - ha.solutionOfFunctional (a x₀) := by
    rw [← smul_apply, hop, map_sub]
  rw [hsub, ← ellipticInv_def, ellipticInv_apply_self ha x₀]
  abel

/-- **Existence of the smallest Chebyshev step count `k ≥ 1`** achieving any prescribed relative
accuracy `Λ_A > 0`. -/
theorem exists_least_chebSteps {a qA : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (hqA_symm : ∀ u v : Y, qA u v = qA v u)
    (ha : IsCoercive a) (hqA : IsCoercive qA) {ςmin ςmax Λ_A : ℝ} (hmin : 0 < ςmin)
    (hminmax : ςmin < ςmax) (hΛ : 0 < Λ_A)
    (hspec : ∀ y : Y, ςmin * qA y y ≤ a y y ∧ a y y ≤ ςmax * qA y y) :
    let κ := ςmax / ςmin
    let ρ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    ∃ k : ℕ,
      IsLeast {m : ℕ | 1 ≤ m ∧ 2 * (ρ ^ m + ρ ^ (-(m : ℤ)))⁻¹ ≤ Λ_A} k ∧
      (∀ (f : StrongDual ℝ Y) (x₀ : Y),
        ellipticEnergyNorm a (chebIterate a qA hqA k ςmin ςmax f x₀ - ha.solutionOfFunctional f) ≤
          Λ_A * ellipticEnergyNorm a (x₀ - ha.solutionOfFunctional f)) ∧
      (∀ f : StrongDual ℝ Y,
        ellipticEnergyNorm a ((chebApproxInv a qA hqA k ςmin ςmax - ha.solutionOfFunctional) f) ≤
          Λ_A * ellipticEnergyNorm a (ha.solutionOfFunctional f)) := by
  dsimp only
  obtain ⟨hρ_pos, hρ_lt, _⟩ := ratio_eq_half_rho_add_inv hmin hminmax
  set κ := ςmax / ςmin
  set ρ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
  have hinv_gt : 1 < ρ⁻¹ := (one_lt_inv₀ hρ_pos).mpr hρ_lt
  let δ : ℝ := ρ⁻¹ - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hinv_gt
  let N : ℕ := max 1 (Nat.ceil (2 / (Λ_A * δ)))
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_ceil : Nat.ceil (2 / (Λ_A * δ)) ≤ N := le_max_right _ _
  have hN_real : 2 / (Λ_A * δ) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hN_ceil)
  have hbern : 1 + (N : ℝ) * δ ≤ ρ ^ (-(N : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, show ρ⁻¹ = 1 + δ by simp [δ]]
    exact one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) N
  have hsum_gt : 2 / Λ_A ≤ ρ ^ N + ρ ^ (-(N : ℤ)) := by
    have hmul : 2 / Λ_A ≤ (N : ℝ) * δ := by
      have h := mul_le_mul_of_nonneg_right hN_real hδ_pos.le
      have hlhs : 2 / (Λ_A * δ) * δ = 2 / Λ_A := by field_simp [hδ_pos.ne', hΛ.ne']
      rwa [hlhs] at h
    have hpow_nn : 0 ≤ ρ ^ N := pow_nonneg hρ_pos.le N
    linarith
  let S_set : Set ℕ := {m : ℕ | 1 ≤ m ∧ 2 * (ρ ^ m + ρ ^ (-(m : ℤ)))⁻¹ ≤ Λ_A}
  have hN_mem : N ∈ S_set := by
    refine ⟨hN1, ?_⟩
    have hpos_2Λ : 0 < 2 / Λ_A := div_pos two_pos hΛ
    have hinv_le : (ρ ^ N + ρ ^ (-(N : ℤ)))⁻¹ ≤ (2 / Λ_A)⁻¹ := inv_anti₀ hpos_2Λ hsum_gt
    calc
      2 * (ρ ^ N + ρ ^ (-(N : ℤ)))⁻¹ ≤ 2 * (2 / Λ_A)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_le zero_le_two
      _ = Λ_A := by rw [inv_div, mul_div_cancel₀ _ two_ne_zero]
  obtain ⟨k, hk_mem, hk_min⟩ := Nat.lt_wfRel.wf.has_min S_set ⟨N, hN_mem⟩
  have hk_least : IsLeast S_set k := ⟨hk_mem, fun m hm ↦ not_lt.mp (hk_min m hm)⟩
  have hk_bound : 2 * (ρ ^ k + ρ ^ (-(k : ℤ)))⁻¹ ≤ Λ_A := hk_mem.2
  refine ⟨k, hk_least, fun f x₀ ↦ ?_, fun f ↦ ?_⟩
  · exact (ellipticEnergyNorm_chebIterate_sub_le ha_symm hqA_symm ha hqA hmin hminmax hspec
      f x₀ k).trans (mul_le_mul_of_nonneg_right hk_bound (ellipticEnergyNorm_nonneg a _))
  · exact (ellipticEnergyNorm_chebApproxInv_sub_le ha_symm hqA_symm ha hqA hmin hminmax hspec
      f k).trans (mul_le_mul_of_nonneg_right hk_bound (ellipticEnergyNorm_nonneg a _))

end EllipticOperatorsAndChebyshev

section Erratum4Disproof

/-- **Erratum 4 compiling disproof** against the literal formula `p_k(Q_A⁻¹ A)`:
on `Y = ℝ` with `a(u, v) = 2 u v`, `qA(u, v) = u v`, `ςmin = 1`, `ςmax = 3`, and `k = 2`, all
hypotheses hold, yet `p_2(Q_A⁻¹ A)` evaluates at `1` to `-1 / 7` (negative, unequal to
`A⁻¹(1) = 1 / 2`, and magnifying the residual to `9 / 7 > 1`), whereas
`Papers.arxiv_2012_01848.chebApproxInv`
evaluates to `4 / 7`, achieves exact relative energy error `1 / 7`, and satisfies
`(x_2 - x_*) = p_2(Q_A⁻¹ A)(x₀ - x_*)`. -/
theorem erratum4_chebApproxInv_literal_false :
    let qA : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
    let a : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (2 : ℝ) • qA
    let f : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
    ∃ (ha : IsCoercive a) (hqA : IsCoercive qA),
      (∀ u v : ℝ, a u v = a v u) ∧
      (∀ u v : ℝ, qA u v = qA v u) ∧
      (∀ u : ℝ, 1 * qA u u ≤ a u u ∧ a u u ≤ 3 * qA u u) ∧
      Polynomial.aeval (ellipticPrecondOp a qA hqA) (Polynomial.chebyshevResidualPoly 2 1 3) 1 =
        -1 / 7 ∧
      ha.solutionOfFunctional f = 1 / 2 ∧
      Polynomial.aeval (ellipticPrecondOp a qA hqA) (Polynomial.chebyshevResidualPoly 2 1 3) 1 ≠
        ha.solutionOfFunctional f ∧
      1 < |1 - Polynomial.aeval (ellipticPrecondOp a qA hqA)
        (Polynomial.chebyshevResidualPoly 2 1 3) 1 * 2| ∧
      chebApproxInv a qA hqA 2 1 3 f = 4 / 7 ∧
      ellipticEnergyNorm a (chebApproxInv a qA hqA 2 1 3 f - ha.solutionOfFunctional f) =
        (1 / 7 : ℝ) * ellipticEnergyNorm a (ha.solutionOfFunctional f) ∧
      (∀ x₀ : ℝ,
        chebIterate a qA hqA 2 1 3 f x₀ - ha.solutionOfFunctional f =
          Polynomial.aeval (ellipticPrecondOp a qA hqA) (Polynomial.chebyshevResidualPoly 2 1 3)
            (x₀ - ha.solutionOfFunctional f)) := by
  dsimp only
  let qA : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let a : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (2 : ℝ) • qA
  let f : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  have hqA_apply : ∀ u v : ℝ, qA u v = u * v := fun _ _ ↦ rfl
  have ha_apply : ∀ u v : ℝ, a u v = 2 * (u * v) := fun _ _ ↦ rfl
  have ha : IsCoercive a := ⟨2, two_pos, fun u ↦ by
    rw [ha_apply, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self]⟩
  have hqA : IsCoercive qA := ⟨1, one_pos, fun u ↦ by
    rw [hqA_apply, one_mul, Real.norm_eq_abs, abs_mul_abs_self]⟩
  have ha_symm : ∀ u v : ℝ, a u v = a v u := fun u v ↦ by rw [ha_apply, ha_apply]; ring
  have hqA_symm : ∀ u v : ℝ, qA u v = qA v u := fun u v ↦ mul_comm u v
  have hspec : ∀ u : ℝ, 1 * qA u u ≤ a u u ∧ a u u ≤ 3 * qA u u := fun u ↦ by
    rw [ha_apply, hqA_apply]
    constructor <;> nlinarith [mul_self_nonneg u]
  have hT_eq : ellipticPrecondOp a qA hqA = (2 : ℝ) • (1 : ℝ →L[ℝ] ℝ) :=
    ContinuousLinearMap.ext fun u ↦ by
      rw [smul_apply, one_apply_eq_self, smul_eq_mul]
      symm
      refine hqA.eq_solutionOfFunctional fun v ↦ ?_
      rw [hqA_apply]
      change 2 * u * v = a u v
      rw [ha_apply]
      ring
  have haeval_T : ∀ P : Polynomial ℝ,
      Polynomial.aeval (ellipticPrecondOp a qA hqA) P =
        P.eval 2 • (1 : ℝ →L[ℝ] ℝ) := fun P ↦ by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, Polynomial.eval_add, add_smul, hp, hq]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, hT_eq,
        Algebra.algebraMap_eq_smul_one, smul_pow, one_pow, smul_mul_smul_comm, mul_one]
  have hp2_eval : (Polynomial.chebyshevResidualPoly 2 1 3).eval 2 = -1 / 7 := by
    rw [Polynomial.chebyshevResidualPoly_eval 2 (by norm_num : (1 : ℝ) ≠ 3) 2]
    change ((Polynomial.Chebyshev.T ℝ 2).eval ((3 + 1 : ℝ) / (3 - 1)))⁻¹ *
        (Polynomial.Chebyshev.T ℝ 2).eval ((3 + 1 - 2 * 2 : ℝ) / (3 - 1)) = -1 / 7
    rw [Polynomial.Chebyshev.T_two]
    norm_num
  have hp2_op : Polynomial.aeval (ellipticPrecondOp a qA hqA)
      (Polynomial.chebyshevResidualPoly 2 1 3) 1 = -1 / 7 := by
    rw [haeval_T, hp2_eval, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one]
  have hxstar : ha.solutionOfFunctional f = 1 / 2 := by
    symm
    refine ha.eq_solutionOfFunctional fun v ↦ ?_
    rw [ha_apply]
    change 2 * (1 / 2 * v) = v
    ring
  have hcheb_val : chebApproxInv a qA hqA 2 1 3 f = 4 / 7 := by
    rw [chebApproxInv_eq_one_sub_comp_ellipticInv ha hqA 2 one_pos (by norm_num),
      ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      hxstar, haeval_T, hp2_eval, smul_apply, one_apply_eq_self, smul_eq_mul]
    norm_num
  refine ⟨ha, hqA, ha_symm, hqA_symm, hspec, hp2_op, hxstar, ?_, ?_, hcheb_val, ?_,
    fun x₀ ↦ chebIterate_sub_solution ha hqA 2 one_pos (by norm_num) f x₀⟩
  · rw [hp2_op, hxstar]; norm_num
  · rw [hp2_op]; norm_num
  · rw [hcheb_val, hxstar, show (4 / 7 : ℝ) - 1 / 2 = (1 / 7 : ℝ) * (1 / 2) by norm_num,
      ← smul_eq_mul, ellipticEnergyNorm_smul a, abs_of_pos (by norm_num)]

end Erratum4Disproof

section MatrixSpecializationAndWitnesses

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Continuous bilinear form `(u, v) ↦ ⟪u, M.toEuclideanLin v⟫_ℝ` on `EuclideanSpace ℝ n` induced
by a real matrix `M`. -/
noncomputable def matrixEllipticForm (M : Matrix n n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n))
    M.toEuclideanLin.toContinuousLinearMap

theorem matrixEllipticForm_def (M : Matrix n n ℝ) :
    matrixEllipticForm M =
      (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n))
        M.toEuclideanLin.toContinuousLinearMap := rfl

@[simp, grind =]
theorem matrixEllipticForm_apply (M : Matrix n n ℝ) (u v : EuclideanSpace ℝ n) :
    matrixEllipticForm M u v = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [matrixEllipticForm_def, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply,
    LinearMap.coe_toContinuousLinearMap', innerSL_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

/-- Symmetry of `Papers.arxiv_2012_01848.matrixEllipticForm` when `M` is Hermitian (symmetric over
`ℝ`). -/
theorem matrixEllipticForm_symm {M : Matrix n n ℝ} (hM : M.IsHermitian)
    (u v : EuclideanSpace ℝ n) :
    matrixEllipticForm M u v = matrixEllipticForm M v u := by
  have hsymm : Mᵀ = M := hM
  rw [matrixEllipticForm_apply, matrixEllipticForm_apply, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]

/-- Positive definiteness of `M` implies coercivity of `Papers.arxiv_2012_01848.matrixEllipticForm
M` on
`EuclideanSpace ℝ n`. -/
theorem isCoercive_matrixEllipticForm {M : Matrix n n ℝ} (hM : M.PosDef) :
    IsCoercive (matrixEllipticForm M) := by
  by_cases hne : Nonempty n
  · let hMh : M.IsHermitian := hM.isHermitian
    let U := hMh.eigenvectorUnitary
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ hMh.eigenvalues Finset.univ_nonempty
    refine ⟨hMh.eigenvalues i₀, hM.eigenvalues_pos i₀, fun u ↦ ?_⟩
    let z : n → ℝ := (star (U : Matrix n n ℝ)) *ᵥ u.ofLp
    have hUU : (U : Matrix n n ℝ) * (star (U : Matrix n n ℝ)) = 1 := Unitary.coe_mul_star_self U
    have hUTU : (U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ) = 1 := Unitary.coe_star_mul_self U
    have hUz : (U : Matrix n n ℝ) *ᵥ z = u.ofLp := by
      dsimp only [z]; rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    have hnorm_sq : ‖u‖ * ‖u‖ = ∑ i : n, (z i) ^ 2 := by
      rw [← sq, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, ← hUz, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec z (U : Matrix n n ℝ)ᵀ (U : Matrix n n ℝ), hUTU, Matrix.one_mulVec]
      simp [dotProduct, sq]
    have hquad : matrixEllipticForm M u u = ∑ i : n, hMh.eigenvalues i * (z i) ^ 2 := by
      rw [matrixEllipticForm_apply]
      have hspec : M = (U : Matrix n n ℝ) * Matrix.diagonal hMh.eigenvalues *
          (star (U : Matrix n n ℝ)) := by simpa using hMh.spectral_theorem
      conv_lhs => rw [hspec]
      have hMu : ((U : Matrix n n ℝ) * Matrix.diagonal hMh.eigenvalues *
          (star (U : Matrix n n ℝ))) *ᵥ u.ofLp =
          (U : Matrix n n ℝ) *ᵥ (Matrix.diagonal hMh.eigenvalues *ᵥ z) := by
        dsimp only [z]; simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      rw [hMu, ← hUz, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec z (U : Matrix n n ℝ)ᵀ (U : Matrix n n ℝ), hUTU, Matrix.one_mulVec]
      simp only [Matrix.mulVec_diagonal, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [mul_assoc, hnorm_sq, hquad, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (sq_nonneg _)
  · refine ⟨1, one_pos, fun u ↦ ?_⟩
    have hu0 : u = 0 := PiLp.ext fun i ↦ False.elim (hne ⟨i⟩)
    rw [hu0]; simp

/-- Spectral enclosure `spectrum ℝ (Q_A⁻¹ * A) ⊆ Set.Icc ςmin ςmax` implies the two-sided Rayleigh
sandwich `ςmin * qA y y ≤ a y y ≤ ςmax * qA y y` on `EuclideanSpace ℝ n`. -/
theorem matrixEllipticForm_bounds_of_spectrum_subset_Icc {A Q_A : Matrix n n ℝ}
    (hA : A.PosDef) (hQA : Q_A.PosDef) {ςmin ςmax : ℝ}
    (hspec : spectrum ℝ (Q_A⁻¹ * A) ⊆ Set.Icc ςmin ςmax) (y : EuclideanSpace ℝ n) :
    ςmin * matrixEllipticForm Q_A y y ≤ matrixEllipticForm A y y ∧
      matrixEllipticForm A y y ≤ ςmax * matrixEllipticForm Q_A y y := by
  set L := CFC.sqrt Q_A
  have hnonneg : 0 ≤ Q_A := hQA.posSemidef.nonneg
  have hL0 : 0 ≤ L := CFC.sqrt_nonneg Q_A
  have hL_symm : Lᵀ = L := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact IsSelfAdjoint.of_nonneg hL0
  have hL_sq : L * L = Q_A := by rw [← sq, CFC.sq_sqrt Q_A]
  have hL_det : L.det ≠ 0 := by
    rw [hQA.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hQA.posSemidef.det_nonneg]
    exact (Real.sqrt_pos.mpr hQA.det_pos).ne'
  have hL_unit : IsUnit L := L.isUnit_iff_isUnit_det.mpr hL_det.isUnit
  have hL_det_unit : IsUnit L.det := hL_det.isUnit
  have hLinv_sq : L⁻¹ * L⁻¹ = Q_A⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    calc
      Q_A * (L⁻¹ * L⁻¹) = L * (L * L⁻¹) * L⁻¹ := by rw [← hL_sq]; simp only [Matrix.mul_assoc]
      _ = L * 1 * L⁻¹ := by rw [Matrix.mul_nonsing_inv L hL_det_unit]
      _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv L hL_det_unit]
  have hLinv_symm : (L⁻¹)ᵀ = L⁻¹ := by rw [Matrix.transpose_nonsing_inv, hL_symm]
  set Ahat := L⁻¹ * A * L⁻¹
  have hAhat_herm : Ahat.IsHermitian := by
    have hct : L⁻¹ * A * (L⁻¹)ᴴ = L⁻¹ * A * L⁻¹ := by
      have h1 : (L⁻¹)ᴴ = L⁻¹ := hLinv_symm
      rw [h1]
    dsimp only [Ahat]; rw [← hct]
    exact Matrix.isHermitian_symmPrecond hA.isHermitian L
  have hspec_eq : spectrum ℝ (Q_A⁻¹ * A) = spectrum ℝ Ahat := by
    have hleft : Q_A⁻¹ * A = L⁻¹ * (L⁻¹ * A) := by rw [← hLinv_sq, Matrix.mul_assoc]
    rw [hleft, Matrix.spectrum_leftPrecond_eq_rightPrecond hL_unit]
  let w : n → ℝ := L *ᵥ y.ofLp
  have hLinv_w : L⁻¹ *ᵥ w = y.ofLp := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hL_det_unit, Matrix.one_mulVec]
  have hQA_y : matrixEllipticForm Q_A y y = w ⬝ᵥ w := by
    rw [matrixEllipticForm_apply, ← hL_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hL_symm]
  have hA_y : matrixEllipticForm A y y = w ⬝ᵥ (Ahat *ᵥ w) := by
    rw [matrixEllipticForm_apply, ← hLinv_w]
    dsimp only [Ahat]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hLinv_symm,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dotProduct_comm]
  let U := hAhat_herm.eigenvectorUnitary
  let z : n → ℝ := (star (U : Matrix n n ℝ)) *ᵥ w
  have hUU : (U : Matrix n n ℝ) * (star (U : Matrix n n ℝ)) = 1 := Unitary.coe_mul_star_self U
  have hUTU : (U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ) = 1 := Unitary.coe_star_mul_self U
  have hUz : (U : Matrix n n ℝ) *ᵥ z = w := by
    dsimp only [z]; rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have hww : w ⬝ᵥ w = ∑ i : n, (z i) ^ 2 := by
    rw [← hUz, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec z (U : Matrix n n ℝ)ᵀ (U : Matrix n n ℝ), hUTU, Matrix.one_mulVec]
    simp [dotProduct, sq]
  have hwAw : w ⬝ᵥ (Ahat *ᵥ w) = ∑ i : n, hAhat_herm.eigenvalues i * (z i) ^ 2 := by
    have hst : Ahat = (U : Matrix n n ℝ) * Matrix.diagonal hAhat_herm.eigenvalues *
        (star (U : Matrix n n ℝ)) := by simpa using hAhat_herm.spectral_theorem
    conv_lhs => rw [hst]
    have hMw : ((U : Matrix n n ℝ) * Matrix.diagonal hAhat_herm.eigenvalues *
        (star (U : Matrix n n ℝ))) *ᵥ w =
        (U : Matrix n n ℝ) *ᵥ (Matrix.diagonal hAhat_herm.eigenvalues *ᵥ z) := by
      dsimp only [z]; simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hMw, ← hUz, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec z (U : Matrix n n ℝ)ᵀ (U : Matrix n n ℝ), hUTU, Matrix.one_mulVec]
    simp only [Matrix.mulVec_diagonal, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hQA_y, hA_y, hww, hwAw, Finset.mul_sum, Finset.mul_sum]
  have heig : ∀ i : n, hAhat_herm.eigenvalues i ∈ Set.Icc ςmin ςmax := fun i ↦
    hspec (hspec_eq.symm ▸ hAhat_herm.eigenvalues_mem_spectrum_real i)
  exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig i).1 (sq_nonneg _),
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig i).2 (sq_nonneg _)⟩

/-- Matrix specialization of the Chebyshev energy convergence rate on `EuclideanSpace ℝ n` for
positive definite matrices `A, Q_A` satisfying `spectrum ℝ (Q_A⁻¹ * A) ⊆ Set.Icc ςmin ςmax`. -/
theorem ellipticEnergyNorm_chebIterate_matrix_le {A Q_A : Matrix n n ℝ}
    (hA : A.PosDef) (hQA : Q_A.PosDef) {ςmin ςmax : ℝ} (hmin : 0 < ςmin) (hminmax : ςmin < ςmax)
    (hspec : spectrum ℝ (Q_A⁻¹ * A) ⊆ Set.Icc ςmin ςmax)
    (f : StrongDual ℝ (EuclideanSpace ℝ n)) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    let a := matrixEllipticForm A
    let qA := matrixEllipticForm Q_A
    let ha := isCoercive_matrixEllipticForm hA
    let hqA := isCoercive_matrixEllipticForm hQA
    let xStar := ha.solutionOfFunctional f
    let κ := ςmax / ςmin
    let ρ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    ellipticEnergyNorm a (chebIterate a qA hqA k ςmin ςmax f x₀ - xStar) ≤
      2 * (ρ ^ k + ρ ^ (-(k : ℤ)))⁻¹ * ellipticEnergyNorm a (x₀ - xStar) :=
  ellipticEnergyNorm_chebIterate_sub_le (matrixEllipticForm_symm hA.isHermitian)
    (matrixEllipticForm_symm hQA.isHermitian) (isCoercive_matrixEllipticForm hA)
    (isCoercive_matrixEllipticForm hQA) hmin hminmax
    (matrixEllipticForm_bounds_of_spectrum_subset_Icc hA hQA hspec) f x₀ k

private lemma cheb_two_factor_one_three :
    let ρ := (Real.sqrt ((3 : ℝ) / 1) - 1) / (Real.sqrt ((3 : ℝ) / 1) + 1)
    2 * (ρ ^ (2 : ℕ) + ρ ^ (-((2 : ℕ) : ℤ)))⁻¹ = 1 / 7 := by
  dsimp only
  set ρ := (Real.sqrt ((3 : ℝ) / 1) - 1) / (Real.sqrt ((3 : ℝ) / 1) + 1)
  have hrat : 0 < ρ ∧ ρ < 1 ∧ ((3 : ℝ) + 1) / (3 - 1) = (ρ + ρ⁻¹) / 2 :=
    ratio_eq_half_rho_add_inv one_pos (by norm_num)
  have hT2 : (Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval (((3 : ℝ) + 1) / (3 - 1)) = 7 := by
    change (Polynomial.Chebyshev.T ℝ 2).eval _ = 7
    rw [Polynomial.Chebyshev.T_two]; norm_num
  rw [hrat.2.2, chebyshev_T_eval_half_add_inv hrat.1.ne' 2,
    div_eq_iff (two_ne_zero : (2 : ℝ) ≠ 0)] at hT2
  rw [hT2]; norm_num

/-- Concrete `Fin 2` witness (`A = diagonal ![1, 3]`, `Q_A = 1`, `ςmin = 1`, `ςmax = 3`, `k = 2`)
certifying non-vacuous `1 / 7` energy contraction of `Papers.arxiv_2012_01848.chebApproxInv`. -/
theorem ellipticChebyshev_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 3]
    let Q_A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let a := matrixEllipticForm A
    let qA := matrixEllipticForm Q_A
    let ha := isCoercive_matrixEllipticForm
      ((Matrix.posDef_diagonal_iff (d := ![(1 : ℝ), 3])).mpr fun i ↦ by fin_cases i <;> simp)
    let hqA := isCoercive_matrixEllipticForm Matrix.PosDef.one
    let uStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    let f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := a uStar
    0 < ellipticEnergyNorm a (ha.solutionOfFunctional f) ∧
    ellipticEnergyNorm a ((chebApproxInv a qA hqA 2 1 3 - ha.solutionOfFunctional) f) ≤
      (1 / 7 : ℝ) * ellipticEnergyNorm a (ha.solutionOfFunctional f) := by
  intro A Q_A a qA ha hqA uStar f
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hQA : Q_A.PosDef := Matrix.PosDef.one
  have hxstar : ha.solutionOfFunctional f = uStar := ellipticInv_apply_self ha uStar
  have hnorm_pos : 0 < ellipticEnergyNorm a (ha.solutionOfFunctional f) := by
    rw [hxstar, ellipticEnergyNorm_def, matrixEllipticForm_apply]
    refine Real.sqrt_pos.mpr ?_
    simp only [A, uStar, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]
    norm_num
  have hspec : spectrum ℝ (Q_A⁻¹ * A) ⊆ Set.Icc (1 : ℝ) 3 := by
    intro μ hμ
    have hQA_inv : Q_A⁻¹ * A = A := by
      dsimp only [Q_A]
      rw [_root_.inv_one, Matrix.one_mul]
    rw [hQA_inv, _root_.spectrum_diagonal] at hμ
    rcases hμ with ⟨i, rfl⟩
    fin_cases i <;> norm_num
  set ρ := (Real.sqrt ((3 : ℝ) / 1) - 1) / (Real.sqrt ((3 : ℝ) / 1) + 1)
  have hfac : 2 * (ρ ^ (2 : ℕ) + ρ ^ (-((2 : ℕ) : ℤ)))⁻¹ = 1 / 7 := cheb_two_factor_one_three
  refine ⟨hnorm_pos, ?_⟩
  have hbound : ellipticEnergyNorm a
      ((chebApproxInv a qA hqA 2 1 3 - ha.solutionOfFunctional) f) ≤
      2 * (ρ ^ (2 : ℕ) + ρ ^ (-((2 : ℕ) : ℤ)))⁻¹ *
        ellipticEnergyNorm a (ha.solutionOfFunctional f) :=
    ellipticEnergyNorm_chebApproxInv_sub_le
      (matrixEllipticForm_symm hA.isHermitian) (matrixEllipticForm_symm hQA.isHermitian)
      ha hqA one_pos (by norm_num)
      (matrixEllipticForm_bounds_of_spectrum_subset_Icc hA hQA hspec) f 2
  rwa [hfac] at hbound

private noncomputable def lpBasisVec (m : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 m (1 : ℝ)

private lemma inner_lpBasisVec_left (m : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪lpBasisVec m, x⟫_ℝ = x m := by
  rw [lp.inner_eq_tsum]
  refine HasSum.tsum_eq ?_
  have heq : (fun j : ℕ ↦ ⟪(lpBasisVec m j : ℝ), x j⟫_ℝ) =
      fun j : ℕ ↦ if j = m then x m else 0 :=
    funext fun j ↦ by by_cases hj : j = m <;> simp [lpBasisVec, hj]
  rw [heq]
  exact hasSum_ite_eq m (x m)

private lemma inner_lpBasisVec_self (m j : ℕ) :
    ⟪lpBasisVec m, lpBasisVec j⟫_ℝ = if m = j then 1 else 0 := by
  rw [inner_lpBasisVec_left]
  by_cases h : m = j <;> simp [lpBasisVec, h]

/-- Genuine infinite-dimensional Hilbert-space witness on `lp (fun _ : ℕ ↦ ℝ) 2`
(`¬ FiniteDimensional ℝ Y`) with symmetric coercive forms `a, qA` attaining three distinct spectral
values `{1, 2, 3}`, strict `1 / 7` Chebyshev energy contraction at `k = 2`, and least step count
attaining relative accuracy `Λ_A = 1 / 5`. -/
theorem ellipticChebyshev_lp_two_witness :
    let Y := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (a qA : Y →L[ℝ] Y →L[ℝ] ℝ) (ha : IsCoercive a) (hqA : IsCoercive qA)
      (f : StrongDual ℝ Y) (kMin : ℕ),
      ¬ FiniteDimensional ℝ Y ∧
      (∀ u v : Y, a u v = a v u) ∧
      (∀ u v : Y, qA u v = qA v u) ∧
      (∀ y : Y, 1 * qA y y ≤ a y y ∧ a y y ≤ 3 * qA y y) ∧
      (∃ y₁ y₂ y₃ : Y, y₁ ≠ 0 ∧ y₂ ≠ 0 ∧ y₃ ≠ 0 ∧
        a y₁ y₁ = 1 * qA y₁ y₁ ∧ a y₂ y₂ = 2 * qA y₂ y₂ ∧ a y₃ y₃ = 3 * qA y₃ y₃) ∧
      0 < ellipticEnergyNorm a (ha.solutionOfFunctional f) ∧
      ellipticEnergyNorm a ((chebApproxInv a qA hqA 2 1 3 - ha.solutionOfFunctional) f) ≤
        (1 / 7 : ℝ) * ellipticEnergyNorm a (ha.solutionOfFunctional f) ∧
      1 ≤ kMin ∧ kMin ≤ 2 ∧
      ellipticEnergyNorm a ((chebApproxInv a qA hqA kMin 1 3 - ha.solutionOfFunctional) f) ≤
        (1 / 5 : ℝ) * ellipticEnergyNorm a (ha.solutionOfFunctional f) := by
  dsimp only
  let Y := lp (fun _ : ℕ ↦ ℝ) 2
  let e₀ : Y := lpBasisVec 0
  let e₁ : Y := lpBasisVec 1
  let e₂ : Y := lpBasisVec 2
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := inner_lpBasisVec_self 0 0
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := inner_lpBasisVec_self 1 1
  have h22 : ⟪e₂, e₂⟫_ℝ = 1 := inner_lpBasisVec_self 2 2
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := inner_lpBasisVec_self 0 1
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := inner_lpBasisVec_self 1 0
  have h02 : ⟪e₀, e₂⟫_ℝ = 0 := inner_lpBasisVec_self 0 2
  have h20 : ⟪e₂, e₀⟫_ℝ = 0 := inner_lpBasisVec_self 2 0
  have h12 : ⟪e₁, e₂⟫_ℝ = 0 := inner_lpBasisVec_self 1 2
  have h21 : ⟪e₂, e₁⟫_ℝ = 0 := inner_lpBasisVec_self 2 1
  let qA : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  let a : Y →L[ℝ] Y →L[ℝ] ℝ :=
    qA + (innerSL ℝ e₁).smulRight (innerSL ℝ e₁) +
      (2 : ℝ) • ((innerSL ℝ e₀).smulRight (innerSL ℝ e₀))
  have hqA : IsCoercive qA := ⟨1, one_pos, fun u ↦ by
    dsimp only [qA]; rw [one_mul, ← sq, innerSL_apply_apply, real_inner_self_eq_norm_sq]⟩
  have ha_apply : ∀ u v : Y,
      a u v = ⟪u, v⟫_ℝ + ⟪e₁, u⟫_ℝ * ⟪e₁, v⟫_ℝ + 2 * (⟪e₀, u⟫_ℝ * ⟪e₀, v⟫_ℝ) := fun u v ↦ by
    dsimp only [a, qA]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_eq_mul]
    rw [innerSL_apply_apply]
  have ha : IsCoercive a := ⟨1, one_pos, fun u ↦ by
    rw [ha_apply, one_mul, ← sq, ← real_inner_self_eq_norm_sq]
    nlinarith [mul_self_nonneg ⟪e₁, u⟫_ℝ, mul_self_nonneg ⟪e₀, u⟫_ℝ]⟩
  have ha_symm : ∀ u v : Y, a u v = a v u := fun u v ↦ by
    rw [ha_apply, ha_apply, real_inner_comm v u]; ring
  have hqA_symm : ∀ u v : Y, qA u v = qA v u := fun u v ↦ real_inner_comm v u
  have hspec : ∀ y : Y, 1 * qA y y ≤ a y y ∧ a y y ≤ 3 * qA y y := fun y ↦ by
    rw [ha_apply, show qA = innerSL ℝ from rfl, innerSL_apply_apply]
    have hbessel : ⟪e₀, y⟫_ℝ ^ 2 + ⟪e₁, y⟫_ℝ ^ 2 ≤ ⟪y, y⟫_ℝ := by
      let r : Y := y - ⟪e₀, y⟫_ℝ • e₀ - ⟪e₁, y⟫_ℝ • e₁
      have hr_nn : 0 ≤ ⟪r, r⟫_ℝ := real_inner_self_nonneg
      have hr_exp : ⟪r, r⟫_ℝ = ⟪y, y⟫_ℝ - ⟪e₀, y⟫_ℝ ^ 2 - ⟪e₁, y⟫_ℝ ^ 2 := by
        dsimp only [r]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          conj_trivial, h00, h11, h01, h10, real_inner_comm y e₀, real_inner_comm y e₁]
        ring
      linarith
    constructor <;> nlinarith [mul_self_nonneg ⟪e₁, y⟫_ℝ, mul_self_nonneg ⟪e₀, y⟫_ℝ]
  have hinf : ¬ FiniteDimensional ℝ Y := fun hfd ↦ by
    have horth : Orthonormal ℝ lpBasisVec := orthonormal_iff_ite.mpr inner_lpBasisVec_self
    have hle : Cardinal.aleph0 ≤ Module.rank ℝ Y := by
      simpa using horth.linearIndependent.cardinal_le_rank
    exact not_lt_of_ge hle (Module.rank_lt_aleph0 ℝ Y)
  let f : StrongDual ℝ Y := a (e₀ + e₁ + e₂)
  have hxstar : ha.solutionOfFunctional f = e₀ + e₁ + e₂ := ellipticInv_apply_self ha _
  have hnorm_pos : 0 < ellipticEnergyNorm a (ha.solutionOfFunctional f) := by
    rw [hxstar, ellipticEnergyNorm_def, ha_apply]
    refine Real.sqrt_pos.mpr ?_
    simp only [inner_add_left, inner_add_right, h00, h11, h22, h01, h10, h02, h20, h12, h21]
    norm_num
  set ρ := (Real.sqrt ((3 : ℝ) / 1) - 1) / (Real.sqrt ((3 : ℝ) / 1) + 1)
  have hfac2 : 2 * (ρ ^ (2 : ℕ) + ρ ^ (-((2 : ℕ) : ℤ)))⁻¹ = 1 / 7 := cheb_two_factor_one_three
  obtain ⟨kMin, hkMin_least, _, hkMin_op⟩ := exists_least_chebSteps ha_symm hqA_symm ha hqA
    one_pos (by norm_num : (1 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1 / 5) hspec
  have hkMin_le2 : kMin ≤ 2 := hkMin_least.2 ⟨Nat.zero_lt_two, by
    have hle : 2 * (ρ ^ (2 : ℕ) + ρ ^ (-((2 : ℕ) : ℤ)))⁻¹ ≤ 1 / 5 := by rw [hfac2]; norm_num
    exact hle⟩
  have h2_bound : ellipticEnergyNorm a
      ((chebApproxInv a qA hqA 2 1 3 - ha.solutionOfFunctional) f) ≤
      2 * (ρ ^ (2 : ℕ) + ρ ^ (-((2 : ℕ) : ℤ)))⁻¹ *
        ellipticEnergyNorm a (ha.solutionOfFunctional f) :=
    ellipticEnergyNorm_chebApproxInv_sub_le ha_symm hqA_symm ha hqA
      one_pos (by norm_num) hspec f 2
  rw [hfac2] at h2_bound
  refine ⟨a, qA, ha, hqA, f, kMin, hinf, ha_symm, hqA_symm, hspec,
    ⟨e₂, e₁, e₀, ?_, ?_, ?_, ?_, ?_, ?_⟩, hnorm_pos, h2_bound, hkMin_least.1.1, hkMin_le2,
    hkMin_op f⟩
  · intro h0
    have h := h0 ▸ h22
    rw [inner_zero_left] at h
    exact zero_ne_one h
  · intro h0
    have h := h0 ▸ h11
    rw [inner_zero_left] at h
    exact zero_ne_one h
  · intro h0
    have h := h0 ▸ h00
    rw [inner_zero_left] at h
    exact zero_ne_one h
  · rw [ha_apply, show qA = innerSL ℝ from rfl, innerSL_apply_apply, h22, h12, h02]; norm_num
  · rw [ha_apply, show qA = innerSL ℝ from rfl, innerSL_apply_apply, h11, h01]; norm_num
  · rw [ha_apply, show qA = innerSL ℝ from rfl, innerSL_apply_apply, h00, h10]; norm_num

end MatrixSpecializationAndWitnesses

end Papers.arxiv_2012_01848
