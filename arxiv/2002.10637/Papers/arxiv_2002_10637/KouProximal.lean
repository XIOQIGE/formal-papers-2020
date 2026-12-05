module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaowu Pan, Nicholas Arnold-Medabalimi,
   Karthik Duraisamy, "Sparsity-promoting algorithms for the discovery of informative Koopman
   invariant subspaces", arXiv:2002.10637, https://arxiv.org/abs/2002.10637, DOI:
   https://doi.org/10.1017/jfm.2021.271. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Papers.arxiv_2002_10637.FrobeniusLeastSquares
public import Papers.arxiv_2002_10637.KoopmanSubspace
public import Papers.arxiv_2002_10637.MultiTaskElasticNet
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Kou's Energy Criterion, Weighted $\ell_0$ Proximal Operator, and Mode Selection

Formalization of the weighted $\ell_0$ proximal gradient interpretation of Kou's mode-selection
energy criterion (Section 3.2.1, Eqs. (3.15)–(3.22)) and the 2D fixed-point Kou ranking behavior
(Sections 4.1.1–4.1.2) from Pan, Arnold-Medabalimi, and Duraisamy (`arXiv:2002.10637`), under
standard Lean axioms.

## Main declarations

- **Kou's energy criterion & monotonicity**: `kouBeta`, `kouEnergy`, `kouWeight`,
  `kouBeta_nonneg`, `kouBeta_pos`, `kouEnergy_nonneg`, `kouEnergy_eq_norm_mul_kouBeta`,
  `kouBeta_eq_geom_sum`, `kouBeta_eq_ite`, `kouEnergy_eq_ite`, `kouBeta_strictMono_re`,
  `kouWeight_pos`, `kouWeight_strictAnti_re`, `norm_div_sqrt_kouWeight_eq_kouEnergy`.
- **DMD rank-1 summation & quadratic loss Fréchet derivative**: `dmdPredMatrix`,
  `dmdPredMatrix_eq_sum_rankOne`, `dmdQuadLoss`, `dmdQuadLoss_nonneg`,
  `dmdQuadLoss_eq_zero_at_dmdPredMatrix`, `dmdQuadLossGrad`, `hasFDerivAt_dmdQuadLoss`,
  `fderiv_dmdQuadLoss_apply`, `dmdQuadLossGrad_at_dmdPredMatrix_eq_zero`,
  `fderiv_dmdQuadLoss_at_dmdPredMatrix_eq_zero`.
- **Weighted $\ell_0$ pseudo-norm & Moreau–Yosida resolvent**: `weightedL0`, `weightedL0Obj`,
  `hardThreshold`, `weightedL0Prox`, `mem_moreauYosidaResolvent_weightedL0_iff`,
  `weightedL0Prox_mem_moreauYosidaResolvent`, `moreauYosidaResolvent_weightedL0_eq_singleton`,
  `weightedL0Prox_eq_sqrt_mul_hardThreshold`.
- **Proximal-operator formula notes & witnesses**: `paper_hardThreshold_reversed_not_mem_resolvent`,
  `paper_prox_missing_sqrt_weight_not_mem_resolvent`.
- **Proximal-to-Kou equivalence & 2D fixed-point ranking**: `one_step_prox_eq_kou_criterion`,
  `small_stepsize_prox_gradient_tendsto`, `fixedPoint_kou_ranks_zero_mode_above_true_eigenmodes`,
  `fixedPoint_kou_eigenmodes_witness`.

## Source correspondence

- **Section 3.2.1, Eqs. (3.15) and (3.21)**: `kouBeta`, `kouEnergy`, `kouWeight`, `kouBeta_eq_ite`,
  `kouEnergy_eq_ite`, `kouBeta_strictMono_re`, `kouWeight_strictAnti_re`.
- **Section 3.2.1, Eqs. (3.16)–(3.19)**: `dmdPredMatrix`, `dmdPredMatrix_eq_sum_rankOne`,
  `dmdQuadLoss`, `dmdQuadLossGrad`, `hasFDerivAt_dmdQuadLoss`, `weightedL0`, `weightedL0Obj`.
- **Section 3.2.1, Eqs. (3.20)–(3.22)**: `hardThreshold`, `weightedL0Prox`,
  `mem_moreauYosidaResolvent_weightedL0_iff`, `weightedL0Prox_eq_sqrt_mul_hardThreshold`,
  `one_step_prox_eq_kou_criterion`, `small_stepsize_prox_gradient_tendsto`.
- **Sections 4.1.1–4.1.2**: `fixedPoint_kou_ranks_zero_mode_above_true_eigenmodes`,
  `fixedPoint_kou_eigenmodes_witness`.

## Formalization notes

- **Section 3.2.1 (following Eq. (3.20))**: The text defines
  $\mathcal{H}_{\sqrt{\lambda \eta_k}}(a)$ as $a$ if $|a| < \sqrt{\lambda \eta_k}$ and $0$
  otherwise, reversing the inequality direction relative to the Moreau–Yosida resolvent and
  Eq. (3.22). For $L = 1$, $w = (1)$, $\tau = 1$ ($\lambda \eta_k = 2$), and $a = 10$, the reversed
  rule outputs $0$, which is not in the Moreau–Yosida resolvent
  (`paper_hardThreshold_reversed_not_mem_resolvent`).
- **Section 3.2.1, Eq. (3.20)**: Even with standard hard thresholding $\mathcal{H}_t(z) = 0$ for
  $|z| < t$ and $z$ otherwise, writing $\mathcal{H}_{\sqrt{\lambda \eta_k}}(a_i / \sqrt{w_i})$ omits
  the outer rescaling factor $\sqrt{w_i}$. For $L = 1$, $w = (4)$, $\tau = 1/2$
  ($\lambda \eta_k = 1$), and $a = 10$, the unscaled expression outputs $5$, which is not in the
  Moreau–Yosida resolvent, whereas $\sqrt{w_i}\,\mathcal{H}_{\sqrt{\lambda \eta_k}}(a_i /
  \sqrt{w_i}) = 10$ is its unique element (`paper_prox_missing_sqrt_weight_not_mem_resolvent`,
  `weightedL0Prox_eq_sqrt_mul_hardThreshold`).
-/

public section

open Dynamics.Semigroup Set
open scoped Matrix NNReal ENNReal Topology

noncomputable section

namespace Papers.arxiv_2002_10637

/-! ### 1. Kou's energy criterion and monotonicity -/

section KouEnergyCriterion

/-- Geometric temporal energy factor $\beta_i = \sum_{j=0}^{M-1} |e^{j \Delta t \lambda}|$
associated with continuous-time eigenvalue $\lambda$ over $M$ steps of size $\Delta t$. -/
def kouBeta (M : ℕ) (Δt : ℝ) (lam : ℂ) : ℝ :=
  ∑ j : Fin M, ‖Complex.exp (((j : ℕ) : ℂ) * (Δt : ℂ) * lam)‖
lemma kouBeta_def (M : ℕ) (Δt : ℝ) (lam : ℂ) :
    kouBeta M Δt lam = ∑ j : Fin M, ‖Complex.exp (((j : ℕ) : ℂ) * (Δt : ℂ) * lam)‖ := by rfl

/-- Kou's temporal energy criterion $I = \sum_{j=0}^{M-1} |\alpha e^{j \Delta t \lambda}|$
for a mode with amplitude $\alpha$ and eigenvalue $\lambda$. -/
def kouEnergy (M : ℕ) (Δt : ℝ) (lam α : ℂ) : ℝ :=
  ∑ j : Fin M, ‖α * Complex.exp (((j : ℕ) : ℂ) * (Δt : ℂ) * lam)‖
lemma kouEnergy_def (M : ℕ) (Δt : ℝ) (lam α : ℂ) :
    kouEnergy M Δt lam α =
      ∑ j : Fin M, ‖α * Complex.exp (((j : ℕ) : ℂ) * (Δt : ℂ) * lam)‖ := by rfl

/-- Inverse-square Kou weight $w = 1 / \beta^2$ used in the weighted $\ell_0$ penalty. -/
def kouWeight (M : ℕ) (Δt : ℝ) (lam : ℂ) : ℝ := 1 / (kouBeta M Δt lam) ^ 2
lemma kouWeight_def (M : ℕ) (Δt : ℝ) (lam : ℂ) :
    kouWeight M Δt lam = 1 / (kouBeta M Δt lam) ^ 2 := by rfl

/-- Nonnegativity of `kouBeta`. -/
theorem kouBeta_nonneg (M : ℕ) (Δt : ℝ) (lam : ℂ) : 0 ≤ kouBeta M Δt lam := by
  rw [kouBeta_def]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Geometric-sum expression `kouBeta M Δt lam = ∑ j : Fin M, exp (Δt * lam.re) ^ j`. -/
theorem kouBeta_eq_geom_sum (M : ℕ) (Δt : ℝ) (lam : ℂ) :
    kouBeta M Δt lam = ∑ j : Fin M, Real.exp (Δt * lam.re) ^ (j : ℕ) := by
  rw [kouBeta_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.norm_exp, ← Real.exp_nat_mul]; congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

/-- Positivity of `kouBeta` whenever `0 < M`. -/
theorem kouBeta_pos {M : ℕ} (hM : 0 < M) (Δt : ℝ) (lam : ℂ) : 0 < kouBeta M Δt lam := by
  rw [kouBeta_eq_geom_sum]
  exact Finset.sum_pos (fun j _ ↦ pow_pos (Real.exp_pos _) _)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)

/-- Nonnegativity of `kouEnergy`. -/
theorem kouEnergy_nonneg (M : ℕ) (Δt : ℝ) (lam α : ℂ) : 0 ≤ kouEnergy M Δt lam α := by
  rw [kouEnergy_def]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Factorization `kouEnergy M Δt lam α = ‖α‖ * kouBeta M Δt lam`. -/
theorem kouEnergy_eq_norm_mul_kouBeta (M : ℕ) (Δt : ℝ) (lam α : ℂ) :
    kouEnergy M Δt lam α = ‖α‖ * kouBeta M Δt lam := by
  rw [kouEnergy_def, kouBeta_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ norm_mul _ _

/-- Closed-form geometric-series formula for `kouBeta`. -/
theorem kouBeta_eq_ite (M : ℕ) (Δt : ℝ) (lam : ℂ) :
    kouBeta M Δt lam =
      if ‖Complex.exp ((Δt : ℂ) * lam)‖ ≠ 1 then
        (1 - ‖Complex.exp ((Δt : ℂ) * lam)‖ ^ M) / (1 - ‖Complex.exp ((Δt : ℂ) * lam)‖)
      else (M : ℝ) := by
  have hnorm : ‖Complex.exp ((Δt : ℂ) * lam)‖ = Real.exp (Δt * lam.re) := by
    rw [Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [kouBeta_eq_geom_sum, ← hnorm,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ‖Complex.exp ((Δt : ℂ) * lam)‖ ^ k)]
  split_ifs with hne
  · rw [geom_sum_eq hne M]
    have h1 : ‖Complex.exp ((Δt : ℂ) * lam)‖ - 1 ≠ 0 := sub_ne_zero.mpr hne
    have h2 : 1 - ‖Complex.exp ((Δt : ℂ) * lam)‖ ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp [h1, h2]; ring
  · push Not at hne; simp [hne]

/-- Closed-form piecewise formula for Kou's energy `kouEnergy`. -/
theorem kouEnergy_eq_ite (M : ℕ) (Δt : ℝ) (lam α : ℂ) :
    kouEnergy M Δt lam α =
      if ‖Complex.exp ((Δt : ℂ) * lam)‖ ≠ 1 then
        ‖α‖ * (1 - ‖Complex.exp ((Δt : ℂ) * lam)‖ ^ M) / (1 - ‖Complex.exp ((Δt : ℂ) * lam)‖)
      else (M : ℝ) * ‖α‖ := by
  rw [kouEnergy_eq_norm_mul_kouBeta, kouBeta_eq_ite]
  split_ifs <;> [rw [mul_div_assoc]; rw [mul_comm]]

/-- Strict monotonicity of `kouBeta` in `lam.re` for `2 ≤ M` and `0 < Δt`: unstable or neutral
modes have strictly larger temporal factor $\beta$ than faster-decaying modes. -/
theorem kouBeta_strictMono_re {M : ℕ} (hM : 2 ≤ M) {Δt : ℝ} (hΔt : 0 < Δt) {lam₁ lam₂ : ℂ}
    (hre : lam₁.re < lam₂.re) : kouBeta M Δt lam₁ < kouBeta M Δt lam₂ := by
  rw [kouBeta_eq_geom_sum, kouBeta_eq_geom_sum]
  have hexp_lt : Real.exp (Δt * lam₁.re) < Real.exp (Δt * lam₂.re) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hre hΔt)
  exact Finset.sum_lt_sum (fun j _ ↦ pow_le_pow_left₀ (Real.exp_pos _).le hexp_lt.le (j : ℕ))
    ⟨⟨1, by omega⟩, Finset.mem_univ _, by simpa only [pow_one] using hexp_lt⟩

/-- Positivity of `kouWeight` whenever `0 < M`. -/
theorem kouWeight_pos {M : ℕ} (hM : 0 < M) (Δt : ℝ) (lam : ℂ) : 0 < kouWeight M Δt lam := by
  rw [kouWeight_def]; exact one_div_pos.mpr (sq_pos_of_pos (kouBeta_pos hM Δt lam))

/-- Strict antitonicity of `kouWeight` in `lam.re` for `2 ≤ M` and `0 < Δt`: faster-decaying
modes receive strictly larger $\ell_0$ penalty weights $w = 1 / \beta^2$. -/
theorem kouWeight_strictAnti_re {M : ℕ} (hM : 2 ≤ M) {Δt : ℝ} (hΔt : 0 < Δt) {lam₁ lam₂ : ℂ}
    (hre : lam₁.re < lam₂.re) : kouWeight M Δt lam₂ < kouWeight M Δt lam₁ := by
  rw [kouWeight_def, kouWeight_def]
  have hpos₁ : 0 < kouBeta M Δt lam₁ := kouBeta_pos (by omega) Δt lam₁
  have hlt : kouBeta M Δt lam₁ < kouBeta M Δt lam₂ := kouBeta_strictMono_re hM hΔt hre
  exact one_div_lt_one_div_of_lt (sq_pos_of_pos hpos₁) (sq_lt_sq' (by linarith) hlt)

/-- Exact equivalence `‖α‖ / √(kouWeight M Δt lam) = kouEnergy M Δt lam α` for `0 < M`. -/
theorem norm_div_sqrt_kouWeight_eq_kouEnergy {M : ℕ} (hM : 0 < M) (Δt : ℝ) (lam α : ℂ) :
    ‖α‖ / Real.sqrt (kouWeight M Δt lam) = kouEnergy M Δt lam α := by
  have hpos : 0 < kouBeta M Δt lam := kouBeta_pos hM Δt lam
  rw [kouWeight_def, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hpos.le,
    div_eq_mul_inv, one_div, inv_inv, kouEnergy_eq_norm_mul_kouBeta]

end KouEnergyCriterion

/-! ### 2. DMD rank-1 summation and quadratic loss Fréchet derivative -/

section DmdQuadLoss

open scoped Matrix.Norms.Frobenius

/-- A posteriori DMD prediction matrix `multiStepScaledMatrix M lam Δt * (diagonal a * Φᵀ)`. -/
def dmdPredMatrix {M L N : ℕ} (lam : Fin L → ℂ) (Δt : ℝ) (Φ : Matrix (Fin N) (Fin L) ℂ)
    (a : Fin L → ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  multiStepScaledMatrix M lam Δt * (Matrix.diagonal a * Φᵀ)
lemma dmdPredMatrix_def {M L N : ℕ} (lam : Fin L → ℂ) (Δt : ℝ) (Φ : Matrix (Fin N) (Fin L) ℂ)
    (a : Fin L → ℂ) :
    dmdPredMatrix (M := M) lam Δt Φ a =
      multiStepScaledMatrix M lam Δt * (Matrix.diagonal a * Φᵀ) := by rfl
@[simp, grind =] lemma dmdPredMatrix_apply {M L N : ℕ} (lam : Fin L → ℂ) (Δt : ℝ)
    (Φ : Matrix (Fin N) (Fin L) ℂ) (a : Fin L → ℂ) (m : Fin M) (n : Fin N) :
    dmdPredMatrix (M := M) lam Δt Φ a m n =
      ∑ i : Fin L, Complex.exp (lam i * (((m : ℕ) : ℂ) * (Δt : ℂ))) * (a i * Φ n i) := by
  rw [dmdPredMatrix_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multiStepScaledMatrix_apply, Matrix.mul_apply]; simp [Matrix.diagonal_apply]

lemma dmdPredMatrix_add {M L N : ℕ} (lam : Fin L → ℂ) (Δt : ℝ) (Φ : Matrix (Fin N) (Fin L) ℂ)
    (a b : Fin L → ℂ) :
    dmdPredMatrix (M := M) lam Δt Φ (a + b) =
      dmdPredMatrix (M := M) lam Δt Φ a + dmdPredMatrix (M := M) lam Δt Φ b := by
  ext m n
  simp only [dmdPredMatrix_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Rank-1 modal summation identity expressing the DMD prediction matrix as a sum of outer
products of temporal exponentials and spatial DMD modes. -/
theorem dmdPredMatrix_eq_sum_rankOne {M L N : ℕ} (lam : Fin L → ℂ) (Δt : ℝ)
    (Φ : Matrix (Fin N) (Fin L) ℂ) (a : Fin L → ℂ) :
    dmdPredMatrix (M := M) lam Δt Φ a =
      ∑ i : Fin L, a i • Matrix.vecMulVec
        (fun m : Fin M ↦ Complex.exp (lam i * (((m : ℕ) : ℂ) * (Δt : ℂ))))
        (fun n : Fin N ↦ Φ n i) := by
  ext m n
  simp only [dmdPredMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Smooth quadratic DMD reconstruction loss $\mathcal{Q}(a) = \frac{1}{2}\|X_{\mathrm{DMD}} -
\Psi_{\mathrm{scaled}}\mathrm{diag}(a)\Phi^{\mathsf{T}}\|_F^2$. -/
def dmdQuadLoss {M L N : ℕ} (X_dmd : Matrix (Fin M) (Fin N) ℂ) (lam : Fin L → ℂ) (Δt : ℝ)
    (Φ : Matrix (Fin N) (Fin L) ℂ) (a : EuclideanSpace ℂ (Fin L)) : ℝ :=
  (1 / 2 : ℝ) * ‖X_dmd - dmdPredMatrix lam Δt Φ a.ofLp‖ ^ 2
lemma dmdQuadLoss_def {M L N : ℕ} (X_dmd : Matrix (Fin M) (Fin N) ℂ) (lam : Fin L → ℂ) (Δt : ℝ)
    (Φ : Matrix (Fin N) (Fin L) ℂ) :
    dmdQuadLoss X_dmd lam Δt Φ = fun a : EuclideanSpace ℂ (Fin L) ↦
      (1 / 2 : ℝ) * ‖X_dmd - dmdPredMatrix lam Δt Φ a.ofLp‖ ^ 2 := by rfl
@[simp, grind =] lemma dmdQuadLoss_apply {M L N : ℕ} (X_dmd : Matrix (Fin M) (Fin N) ℂ)
    (lam : Fin L → ℂ) (Δt : ℝ) (Φ : Matrix (Fin N) (Fin L) ℂ)
    (a : EuclideanSpace ℂ (Fin L)) :
    dmdQuadLoss X_dmd lam Δt Φ a = (1 / 2 : ℝ) * ‖X_dmd - dmdPredMatrix lam Δt Φ a.ofLp‖ ^ 2 := by
  rfl

/-- Nonnegativity of `dmdQuadLoss`. -/
theorem dmdQuadLoss_nonneg {M L N : ℕ} (X_dmd : Matrix (Fin M) (Fin N) ℂ) (lam : Fin L → ℂ)
    (Δt : ℝ) (Φ : Matrix (Fin N) (Fin L) ℂ) (a : EuclideanSpace ℂ (Fin L)) :
    0 ≤ dmdQuadLoss X_dmd lam Δt Φ a := by rw [dmdQuadLoss_apply]; positivity

/-- Exact vanishing of `dmdQuadLoss` at the generating DMD amplitude vector `α`. -/
theorem dmdQuadLoss_eq_zero_at_dmdPredMatrix {M L N : ℕ} (lam : Fin L → ℂ) (Δt : ℝ)
    (Φ : Matrix (Fin N) (Fin L) ℂ) (α : EuclideanSpace ℂ (Fin L)) :
    dmdQuadLoss (dmdPredMatrix (M := M) lam Δt Φ α.ofLp) lam Δt Φ α = 0 := by
  simp [dmdQuadLoss_apply]

/-- Exact real-inner-product (Wirtinger) gradient $\nabla_a \mathcal{Q}(a) \in \mathbb{C}^L$ of
`dmdQuadLoss` with respect to $\mathrm{Re}\langle \cdot, \cdot \rangle$. -/
def dmdQuadLossGrad {M L N : ℕ} (X_dmd : Matrix (Fin M) (Fin N) ℂ) (lam : Fin L → ℂ) (Δt : ℝ)
    (Φ : Matrix (Fin N) (Fin L) ℂ) (a : EuclideanSpace ℂ (Fin L)) : EuclideanSpace ℂ (Fin L) :=
  WithLp.toLp 2 fun i : Fin L ↦
    -∑ m : Fin M, ∑ n : Fin N,
      star (multiStepScaledMatrix M lam Δt m i * Φ n i) *
        (X_dmd m n - dmdPredMatrix lam Δt Φ a.ofLp m n)
lemma dmdQuadLossGrad_def {M L N : ℕ} (X_dmd : Matrix (Fin M) (Fin N) ℂ) (lam : Fin L → ℂ)
    (Δt : ℝ) (Φ : Matrix (Fin N) (Fin L) ℂ) (a : EuclideanSpace ℂ (Fin L)) :
    dmdQuadLossGrad X_dmd lam Δt Φ a =
      WithLp.toLp 2 fun i : Fin L ↦
        -∑ m : Fin M, ∑ n : Fin N,
          star (multiStepScaledMatrix M lam Δt m i * Φ n i) *
            (X_dmd m n - dmdPredMatrix lam Δt Φ a.ofLp m n) := by rfl
lemma dmdQuadLossGrad_apply {M L N : ℕ} (X_dmd : Matrix (Fin M) (Fin N) ℂ) (lam : Fin L → ℂ)
    (Δt : ℝ) (Φ : Matrix (Fin N) (Fin L) ℂ) (a : EuclideanSpace ℂ (Fin L)) (i : Fin L) :
    (dmdQuadLossGrad X_dmd lam Δt Φ a).ofLp i =
      -∑ m : Fin M, ∑ n : Fin N,
        star (multiStepScaledMatrix M lam Δt m i * Φ n i) *
          (X_dmd m n - dmdPredMatrix lam Δt Φ a.ofLp m n) := by rfl

private lemma normSq_sub_eq (r p : ℂ) :
    Complex.normSq (r - p) = Complex.normSq r - 2 * (star r * p).re + Complex.normSq p := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma dmdQuadLoss_expand {M L N : ℕ} (X_dmd : Matrix (Fin M) (Fin N) ℂ) (lam : Fin L → ℂ)
    (Δt : ℝ) (Φ : Matrix (Fin N) (Fin L) ℂ) (a h : EuclideanSpace ℂ (Fin L)) :
    dmdQuadLoss X_dmd lam Δt Φ (a + h) - dmdQuadLoss X_dmd lam Δt Φ a -
      RCLike.re (inner ℂ (dmdQuadLossGrad X_dmd lam Δt Φ a) h) =
      (1 / 2 : ℝ) * ‖dmdPredMatrix (M := M) lam Δt Φ h.ofLp‖ ^ 2 := by
  let R : Matrix (Fin M) (Fin N) ℂ := X_dmd - dmdPredMatrix (M := M) lam Δt Φ a.ofLp
  let P : Matrix (Fin M) (Fin N) ℂ := dmdPredMatrix (M := M) lam Δt Φ h.ofLp
  have hsub : X_dmd - dmdPredMatrix (M := M) lam Δt Φ (a + h).ofLp = R - P := by
    change X_dmd - dmdPredMatrix (M := M) lam Δt Φ (a.ofLp + h.ofLp) = R - P
    rw [dmdPredMatrix_add]; exact sub_add_eq_sub_sub X_dmd _ _
  have hdiff : dmdQuadLoss X_dmd lam Δt Φ (a + h) - dmdQuadLoss X_dmd lam Δt Φ a =
      -∑ m : Fin M, ∑ n : Fin N, (star (R m n) * P m n).re + (1 / 2 : ℝ) * ‖P‖ ^ 2 := by
    rw [dmdQuadLoss_apply, dmdQuadLoss_apply, hsub, Matrix.frobenius_norm_sq_eq_sum_normSq,
      Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
    have hexp : ∑ m : Fin M, ∑ n : Fin N, Complex.normSq ((R - P) m n) =
        (∑ m : Fin M, ∑ n : Fin N, Complex.normSq (R m n)) -
          2 * (∑ m : Fin M, ∑ n : Fin N, (star (R m n) * P m n).re) +
          (∑ m : Fin M, ∑ n : Fin N, Complex.normSq (P m n)) := by
      simp_rw [Matrix.sub_apply, normSq_sub_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
    rw [hexp]; ring
  have hinner : inner ℂ (dmdQuadLossGrad X_dmd lam Δt Φ a) h =
      -∑ m : Fin M, ∑ n : Fin N, star (R m n) * P m n := by
    rw [PiLp.inner_apply]
    have hterm : ∀ i : Fin L, inner ℂ ((dmdQuadLossGrad X_dmd lam Δt Φ a).ofLp i) (h.ofLp i) =
        -∑ m : Fin M, ∑ n : Fin N,
          star (R m n) * (multiStepScaledMatrix M lam Δt m i * (h.ofLp i * Φ n i)) := fun i ↦ by
      rw [RCLike.inner_apply, dmdQuadLossGrad_apply]
      simp only [map_neg, map_sum, map_mul, Complex.star_def, starRingEnd_self_apply, R,
        Matrix.sub_apply, mul_neg, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    simp_rw [hterm, Finset.sum_neg_distrib]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
    simp only [P, dmdPredMatrix_apply, multiStepScaledMatrix_apply]
  have hre : RCLike.re (inner ℂ (dmdQuadLossGrad X_dmd lam Δt Φ a) h) =
      -∑ m : Fin M, ∑ n : Fin N, (star (R m n) * P m n).re := by
    rw [hinner]; simp only [RCLike.re_to_complex, Complex.neg_re, Complex.re_sum]
  rw [hdiff, hre]; ring

private lemma frobenius_norm_sq_dmdPredMatrix_le {M L N : ℕ} (lam : Fin L → ℂ) (Δt : ℝ)
    (Φ : Matrix (Fin N) (Fin L) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : EuclideanSpace ℂ (Fin L),
      ‖dmdPredMatrix (M := M) lam Δt Φ h.ofLp‖ ^ 2 ≤ C * ‖h‖ ^ 2 := by
  let C : ℝ := ∑ m : Fin M, ∑ n : Fin N,
    (∑ i : Fin L, ‖Complex.exp (lam i * (((m : ℕ) : ℂ) * (Δt : ℂ))) * Φ n i‖) ^ 2
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, fun h ↦ ?_⟩
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp_rw [Complex.normSq_eq_norm_sq]
  have hentry : ∀ (m : Fin M) (n : Fin N),
      ‖dmdPredMatrix (M := M) lam Δt Φ h.ofLp m n‖ ^ 2 ≤
        (∑ i : Fin L, ‖Complex.exp (lam i * (((m : ℕ) : ℂ) * (Δt : ℂ))) * Φ n i‖) ^ 2 *
          ‖h‖ ^ 2 := fun m n ↦ by
    have hnorm : ‖dmdPredMatrix (M := M) lam Δt Φ h.ofLp m n‖ ≤
        (∑ i : Fin L, ‖Complex.exp (lam i * (((m : ℕ) : ℂ) * (Δt : ℂ))) * Φ n i‖) * ‖h‖ := by
      rw [dmdPredMatrix_apply, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      calc ‖Complex.exp (lam i * (((m : ℕ) : ℂ) * (Δt : ℂ))) * (h.ofLp i * Φ n i)‖
          = ‖Complex.exp (lam i * (((m : ℕ) : ℂ) * (Δt : ℂ))) * Φ n i‖ * ‖h.ofLp i‖ := by
            rw [← norm_mul]; congr 1; ring
        _ ≤ ‖Complex.exp (lam i * (((m : ℕ) : ℂ) * (Δt : ℂ))) * Φ n i‖ * ‖h‖ :=
            mul_le_mul_of_nonneg_left (PiLp.norm_apply_le h i) (norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (mul_pow _ _ 2)
  calc ∑ m : Fin M, ∑ n : Fin N, ‖dmdPredMatrix (M := M) lam Δt Φ h.ofLp m n‖ ^ 2
      ≤ ∑ m : Fin M, ∑ n : Fin N,
          (∑ i : Fin L, ‖Complex.exp (lam i * (((m : ℕ) : ℂ) * (Δt : ℂ))) * Φ n i‖) ^ 2 *
            ‖h‖ ^ 2 := Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ hentry m n
    _ = C * ‖h‖ ^ 2 := by simp only [C, Finset.sum_mul]

/-- Exact real Fréchet derivative of `dmdQuadLoss` at any amplitude vector `a`. -/
theorem hasFDerivAt_dmdQuadLoss {M L N : ℕ} (X_dmd : Matrix (Fin M) (Fin N) ℂ) (lam : Fin L → ℂ)
    (Δt : ℝ) (Φ : Matrix (Fin N) (Fin L) ℂ) (a : EuclideanSpace ℂ (Fin L)) :
    HasFDerivAt (dmdQuadLoss X_dmd lam Δt Φ)
      (RCLike.reCLM.comp
        ((innerSL ℂ (dmdQuadLossGrad X_dmd lam Δt Φ a)).restrictScalars ℝ)) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  obtain ⟨C, hC_nn, hC⟩ := frobenius_norm_sq_dmdPredMatrix_le (M := M) lam Δt Φ
  rw [Asymptotics.isLittleO_iff]; intro c hc
  have hden : 0 < (1 / 2 : ℝ) * C + 1 := by linarith
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℂ (Fin L)) (div_pos hc hden)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  change ‖dmdQuadLoss X_dmd lam Δt Φ (a + h) - dmdQuadLoss X_dmd lam Δt Φ a -
      RCLike.re (inner ℂ (dmdQuadLossGrad X_dmd lam Δt Φ a) h)‖ ≤ c * ‖h‖
  rw [dmdQuadLoss_expand, Real.norm_of_nonneg (by positivity)]
  have hle1 : (1 / 2 : ℝ) * ‖dmdPredMatrix (M := M) lam Δt Φ h.ofLp‖ ^ 2 ≤
      ((1 / 2 : ℝ) * C) * ‖h‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left (hC h) (by norm_num : (0 : ℝ) ≤ 1 / 2); linarith
  have hle2 : ((1 / 2 : ℝ) * C) * ‖h‖ ≤ c := by
    have hlt : ‖h‖ * ((1 / 2 : ℝ) * C + 1) < c := (lt_div_iff₀ hden).mp hh
    have hnn_h : 0 ≤ ‖h‖ := norm_nonneg h; nlinarith
  calc (1 / 2 : ℝ) * ‖dmdPredMatrix (M := M) lam Δt Φ h.ofLp‖ ^ 2
      ≤ ((1 / 2 : ℝ) * C) * ‖h‖ ^ 2 := hle1
    _ = (((1 / 2 : ℝ) * C) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hle2 (norm_nonneg h)

/-- Pointwise evaluation of `fderiv ℝ (dmdQuadLoss X_dmd lam Δt Φ) a` via `dmdQuadLossGrad`. -/
theorem fderiv_dmdQuadLoss_apply {M L N : ℕ} (X_dmd : Matrix (Fin M) (Fin N) ℂ) (lam : Fin L → ℂ)
    (Δt : ℝ) (Φ : Matrix (Fin N) (Fin L) ℂ) (a h : EuclideanSpace ℂ (Fin L)) :
    fderiv ℝ (dmdQuadLoss X_dmd lam Δt Φ) a h =
      RCLike.re (inner ℂ (dmdQuadLossGrad X_dmd lam Δt Φ a) h) := by
  rw [(hasFDerivAt_dmdQuadLoss X_dmd lam Δt Φ a).fderiv]; rfl

/-- At `X_dmd = dmdPredMatrix lam Δt Φ α.ofLp`, the Wirtinger gradient `dmdQuadLossGrad` vanishes
identically at `α`. -/
theorem dmdQuadLossGrad_at_dmdPredMatrix_eq_zero {M L N : ℕ} (lam : Fin L → ℂ) (Δt : ℝ)
    (Φ : Matrix (Fin N) (Fin L) ℂ) (α : EuclideanSpace ℂ (Fin L)) :
    dmdQuadLossGrad (dmdPredMatrix (M := M) lam Δt Φ α.ofLp) lam Δt Φ α = 0 := by
  ext i; rw [dmdQuadLossGrad_apply]; simp

/-- At `X_dmd = dmdPredMatrix lam Δt Φ α.ofLp`, the Fréchet derivative of `dmdQuadLoss` at `α` is
identically zero. -/
theorem fderiv_dmdQuadLoss_at_dmdPredMatrix_eq_zero {M L N : ℕ} (lam : Fin L → ℂ) (Δt : ℝ)
    (Φ : Matrix (Fin N) (Fin L) ℂ) (α : EuclideanSpace ℂ (Fin L)) :
    fderiv ℝ (dmdQuadLoss (dmdPredMatrix (M := M) lam Δt Φ α.ofLp) lam Δt Φ) α = 0 := by
  ext h; simp [fderiv_dmdQuadLoss_apply, dmdQuadLossGrad_at_dmdPredMatrix_eq_zero]

end DmdQuadLoss

/-! ### 3. Weighted $\ell_0$ pseudo-norm, Moreau–Yosida resolvent, and hard thresholding -/

section WeightedL0Proximal

open scoped Matrix.Norms.Frobenius

/-- Weighted $\ell_0$ pseudo-norm $\|a\|_{w,0} = \sum_i w_i |a_i|^0$. -/
def weightedL0 {L : ℕ} (w : Fin L → ℝ) (a : Fin L → ℂ) : ℝ :=
  ∑ i : Fin L, if a i = 0 then 0 else w i
lemma weightedL0_def {L : ℕ} (w : Fin L → ℝ) (a : Fin L → ℂ) :
    weightedL0 w a = ∑ i : Fin L, if a i = 0 then 0 else w i := by rfl

/-- Nonnegativity of `weightedL0` under nonnegative weights. -/
theorem weightedL0_nonneg {L : ℕ} {w : Fin L → ℝ} (hw : ∀ i : Fin L, 0 ≤ w i) (a : Fin L → ℂ) :
    0 ≤ weightedL0 w a := by
  rw [weightedL0_def]
  exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact le_rfl; exact hw i]

/-- Weighted $\ell_0$-regularized DMD mode-selection objective. -/
def weightedL0Obj {M L N : ℕ} (X_dmd : Matrix (Fin M) (Fin N) ℂ) (lam : Fin L → ℂ) (Δt : ℝ)
    (Φ : Matrix (Fin N) (Fin L) ℂ) (γ : ℝ) (w : Fin L → ℝ) (a : Fin L → ℂ) : ℝ :=
  ‖X_dmd - dmdPredMatrix lam Δt Φ a‖ ^ 2 + γ * weightedL0 w a
lemma weightedL0Obj_def {M L N : ℕ} (X_dmd : Matrix (Fin M) (Fin N) ℂ) (lam : Fin L → ℂ) (Δt : ℝ)
    (Φ : Matrix (Fin N) (Fin L) ℂ) (γ : ℝ) (w : Fin L → ℝ) :
    weightedL0Obj X_dmd lam Δt Φ γ w = fun a : Fin L → ℂ ↦
      ‖X_dmd - dmdPredMatrix lam Δt Φ a‖ ^ 2 + γ * weightedL0 w a := by rfl
@[simp, grind =] lemma weightedL0Obj_apply {M L N : ℕ} (X_dmd : Matrix (Fin M) (Fin N) ℂ)
    (lam : Fin L → ℂ) (Δt : ℝ) (Φ : Matrix (Fin N) (Fin L) ℂ) (γ : ℝ) (w : Fin L → ℝ)
    (a : Fin L → ℂ) :
    weightedL0Obj X_dmd lam Δt Φ γ w a =
      ‖X_dmd - dmdPredMatrix lam Δt Φ a‖ ^ 2 + γ * weightedL0 w a := by rfl

/-- Nonnegativity of `weightedL0Obj` when `0 ≤ γ` and `∀ i, 0 ≤ w i`. -/
theorem weightedL0Obj_nonneg {M L N : ℕ} (X_dmd : Matrix (Fin M) (Fin N) ℂ) (lam : Fin L → ℂ)
    (Δt : ℝ) (Φ : Matrix (Fin N) (Fin L) ℂ) {γ : ℝ} (hγ : 0 ≤ γ) {w : Fin L → ℝ}
    (hw : ∀ i : Fin L, 0 ≤ w i) (a : Fin L → ℂ) : 0 ≤ weightedL0Obj X_dmd lam Δt Φ γ w a := by
  rw [weightedL0Obj_apply]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hγ (weightedL0_nonneg hw a))

/-- Standard element-wise complex hard thresholding operator: returns `0` if `‖z‖ < τ` and `z`
otherwise. -/
def hardThreshold (τ : ℝ) (z : ℂ) : ℂ := if ‖z‖ < τ then 0 else z
lemma hardThreshold_def (τ : ℝ) (z : ℂ) :
    hardThreshold τ z = if ‖z‖ < τ then 0 else z := by rfl
@[simp, grind =] lemma hardThreshold_zero (τ : ℝ) : hardThreshold τ 0 = 0 := by
  rw [hardThreshold_def]; split_ifs <;> rfl

lemma hardThreshold_eq_zero_of_lt {τ : ℝ} {z : ℂ} (h : ‖z‖ < τ) : hardThreshold τ z = 0 := by
  rw [hardThreshold_def, ite_eq_left_iff]; exact fun hn ↦ (hn h).elim

lemma hardThreshold_eq_self_of_le {τ : ℝ} {z : ℂ} (h : τ ≤ ‖z‖) : hardThreshold τ z = z := by
  rw [hardThreshold_def, ite_eq_right_iff]; exact fun hlt ↦ (not_lt.mpr h hlt).elim

/-- Coordinate-wise proximal operator for `τ * weightedL0 w` on `EuclideanSpace ℂ (Fin L)`:
thresholds coordinate `i` at `√(2 * τ * w i)`. -/
def weightedL0Prox {L : ℕ} (τ : ℝ) (w : Fin L → ℝ) (a : EuclideanSpace ℂ (Fin L)) :
    EuclideanSpace ℂ (Fin L) :=
  WithLp.toLp 2 fun i : Fin L ↦ hardThreshold (Real.sqrt (2 * τ * w i)) (a.ofLp i)
lemma weightedL0Prox_def {L : ℕ} (τ : ℝ) (w : Fin L → ℝ) (a : EuclideanSpace ℂ (Fin L)) :
    weightedL0Prox τ w a =
      WithLp.toLp 2 fun i : Fin L ↦ hardThreshold (Real.sqrt (2 * τ * w i)) (a.ofLp i) := by rfl
@[simp, grind =] lemma weightedL0Prox_apply {L : ℕ} (τ : ℝ) (w : Fin L → ℝ)
    (a : EuclideanSpace ℂ (Fin L)) (i : Fin L) :
    (weightedL0Prox τ w a).ofLp i = hardThreshold (Real.sqrt (2 * τ * w i)) (a.ofLp i) := by rfl

private lemma scalar_weightedL0_min_iff {τ : ℝ} (hτ : 0 < τ) {wi : ℝ} (hwi : 0 ≤ wi) (x z : ℂ) :
    (∀ u : ℂ, (if z = 0 then 0 else wi) + ‖x - z‖ ^ 2 / (2 * τ) ≤
        (if u = 0 then 0 else wi) + ‖x - u‖ ^ 2 / (2 * τ)) ↔
      (‖x‖ ^ 2 < 2 * τ * wi → z = 0) ∧ (2 * τ * wi < ‖x‖ ^ 2 → z = x) ∧
      (‖x‖ ^ 2 = 2 * τ * wi → z = 0 ∨ z = x) := by
  have h2τ : 0 < 2 * τ := by linarith
  have hscale : ∀ u : ℂ,
      2 * τ * ((if u = 0 then 0 else wi) + ‖x - u‖ ^ 2 / (2 * τ)) =
        (if u = 0 then 0 else 2 * τ * wi) + ‖x - u‖ ^ 2 := fun u ↦ by
    split_ifs
    · rw [zero_add, mul_div_cancel₀ _ h2τ.ne', zero_add]
    · rw [mul_add, mul_div_cancel₀ _ h2τ.ne']
  have heq : (∀ u : ℂ, (if z = 0 then 0 else wi) + ‖x - z‖ ^ 2 / (2 * τ) ≤
        (if u = 0 then 0 else wi) + ‖x - u‖ ^ 2 / (2 * τ)) ↔
      ∀ u : ℂ, (if z = 0 then 0 else 2 * τ * wi) + ‖x - z‖ ^ 2 ≤
        (if u = 0 then 0 else 2 * τ * wi) + ‖x - u‖ ^ 2 :=
    forall_congr' fun u ↦ by rw [← mul_le_mul_iff_right₀ h2τ, hscale z, hscale u]
  rw [heq]; set c : ℝ := 2 * τ * wi; have hc_nn : 0 ≤ c := mul_nonneg h2τ.le hwi
  constructor
  · intro hmin; have h0 := hmin 0; have hx := hmin x
    simp only [↓reduceIte, zero_add, sub_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] at h0 hx
    refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_, fun hEq ↦ ?_⟩
    · by_contra hz; simp only [hz, ↓reduceIte] at h0; linarith [sq_nonneg ‖x - z‖]
    · have hx_ne : x ≠ 0 := fun hx0 ↦ by
        rw [hx0, norm_zero, zero_pow two_ne_zero] at hgt; linarith
      simp only [hx_ne, ↓reduceIte] at hx
      have hz_ne : z ≠ 0 := fun hz0 ↦ by
        simp only [hz0, ↓reduceIte, zero_add, sub_zero] at hx; linarith
      simp only [hz_ne, ↓reduceIte] at hx
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (by linarith) (sq_nonneg _))))).symm
    · by_cases hz : z = 0
      · exact Or.inl hz
      · simp only [hz, ↓reduceIte] at h0
        exact Or.inr (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
          (le_antisymm (by linarith) (sq_nonneg _))))).symm
  · rintro ⟨h1, h2, h3⟩ u
    rcases lt_trichotomy (‖x‖ ^ 2) c with hlt | hEq | hgt
    · rw [h1 hlt]; by_cases hu : u = 0 <;>
        simp only [hu, ↓reduceIte, zero_add, sub_zero] <;> linarith [sq_nonneg ‖x - u‖]
    · rcases h3 hEq with hzx | hzx
      · rw [hzx]; by_cases hu : u = 0 <;>
          simp only [hu, ↓reduceIte, zero_add, sub_zero] <;> linarith [sq_nonneg ‖x - u‖]
      · rw [hzx]; by_cases hx : x = 0 <;> by_cases hu : u = 0 <;>
          simp only [hx, hu, ↓reduceIte, zero_add, sub_zero, sub_self, norm_zero,
            zero_pow two_ne_zero, add_zero] <;>
          linarith [sq_nonneg ‖x - u‖, sq_nonneg ‖(0 : ℂ) - u‖]
    · have hx_ne : x ≠ 0 := fun hx0 ↦ by
        rw [hx0, norm_zero, zero_pow two_ne_zero] at hgt; linarith
      rw [h2 hgt]; by_cases hu : u = 0 <;>
        simp only [hx_ne, hu, ↓reduceIte, zero_add, sub_zero, sub_self, norm_zero,
          zero_pow two_ne_zero, add_zero] <;> linarith [sq_nonneg ‖x - u‖]

/-- **Exact Moreau–Yosida resolvent characterization for weighted $\ell_0$** on
`EuclideanSpace ℂ (Fin L)` via `TauCeti.moreauYosidaResolvent`. -/
theorem mem_moreauYosidaResolvent_weightedL0_iff {L : ℕ} {w : Fin L → ℝ}
    (hw : ∀ i : Fin L, 0 ≤ w i) {τ : ℝ≥0} (hτ : 0 < τ) (a z : EuclideanSpace ℂ (Fin L)) :
    z ∈ TauCeti.moreauYosidaResolvent
        (fun y : EuclideanSpace ℂ (Fin L) ↦ (weightedL0 w y.ofLp : EReal)) τ a ↔
      ∀ i : Fin L,
        (‖a.ofLp i‖ ^ 2 < 2 * (τ : ℝ) * w i → z.ofLp i = 0) ∧
        (2 * (τ : ℝ) * w i < ‖a.ofLp i‖ ^ 2 → z.ofLp i = a.ofLp i) ∧
        (‖a.ofLp i‖ ^ 2 = 2 * (τ : ℝ) * w i → z.ofLp i = 0 ∨ z.ofLp i = a.ofLp i) := by
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn]
  let f : Fin L → ℂ → ℝ := fun i u ↦
    (if u = 0 then 0 else w i) + ‖a.ofLp i - u‖ ^ 2 / (2 * (τ : ℝ))
  have hobj : ∀ y : EuclideanSpace ℂ (Fin L),
      (weightedL0 w y.ofLp : EReal) + ((edist a y ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) : EReal) =
        ((∑ i : Fin L, f i (y.ofLp i) : ℝ) : EReal) := fun y ↦ by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ a y, ← EReal.coe_add]; congr 1
    rw [weightedL0_def, dist_eq_norm, PiLp.norm_sq_eq_of_L2, Finset.sum_div,
      ← Finset.sum_add_distrib]; rfl
  have hmin_iff :
      IsMinOn (fun y : EuclideanSpace ℂ (Fin L) ↦
          (weightedL0 w y.ofLp : EReal) + ((edist a y ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) : EReal))
          Set.univ z ↔
        ∀ y : EuclideanSpace ℂ (Fin L),
          ∑ i : Fin L, f i (z.ofLp i) ≤ ∑ i : Fin L, f i (y.ofLp i) := by
    simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ,
      forall_true_left, hobj, EReal.coe_le_coe_iff]
  rw [hmin_iff]
  have hcoord :
      (∀ y : EuclideanSpace ℂ (Fin L),
          ∑ i : Fin L, f i (z.ofLp i) ≤ ∑ i : Fin L, f i (y.ofLp i)) ↔
        ∀ (i : Fin L) (u : ℂ), f i (z.ofLp i) ≤ f i u := by
    constructor
    · intro h i u
      let y : EuclideanSpace ℂ (Fin L) := WithLp.toLp 2 (Function.update z.ofLp i u)
      have hy := h y
      have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ f j (z.ofLp j)) (Finset.mem_univ i)
      have hsplit' :=
        Finset.add_sum_erase Finset.univ (fun j ↦ f j (y.ofLp j)) (Finset.mem_univ i)
      have herase : ∑ j ∈ Finset.univ.erase i, f j (y.ofLp j) =
          ∑ j ∈ Finset.univ.erase i, f j (z.ofLp j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp only [y, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hyi : y.ofLp i = u := by simp [y]
      rw [← hsplit, ← hsplit', herase, hyi] at hy; exact le_of_add_le_add_right hy
    · exact fun h y ↦ Finset.sum_le_sum fun i _ ↦ h i (y.ofLp i)
  rw [hcoord]
  exact forall_congr' fun i ↦ scalar_weightedL0_min_iff hτ (hw i) (a.ofLp i) (z.ofLp i)

/-- `weightedL0Prox (τ : ℝ) w a` always belongs to `TauCeti.moreauYosidaResolvent` for `0 < τ`
and nonnegative weights `w`. -/
theorem weightedL0Prox_mem_moreauYosidaResolvent {L : ℕ} {w : Fin L → ℝ}
    (hw : ∀ i : Fin L, 0 ≤ w i) {τ : ℝ≥0} (hτ : 0 < τ) (a : EuclideanSpace ℂ (Fin L)) :
    weightedL0Prox (τ : ℝ) w a ∈ TauCeti.moreauYosidaResolvent
      (fun y : EuclideanSpace ℂ (Fin L) ↦ (weightedL0 w y.ofLp : EReal)) τ a := by
  rw [mem_moreauYosidaResolvent_weightedL0_iff hw hτ]
  intro i; rw [weightedL0Prox_apply]
  have hiff : ‖a.ofLp i‖ < Real.sqrt (2 * (τ : ℝ) * w i) ↔ ‖a.ofLp i‖ ^ 2 < 2 * (τ : ℝ) * w i :=
    Real.lt_sqrt (norm_nonneg _)
  exact ⟨fun hlt ↦ hardThreshold_eq_zero_of_lt (hiff.mpr hlt),
    fun hgt ↦ hardThreshold_eq_self_of_le (not_lt.mp (mt hiff.mp (not_lt.mpr hgt.le))),
    fun hEq ↦ Or.inr (hardThreshold_eq_self_of_le (not_lt.mp (mt hiff.mp (not_lt.mpr hEq.ge))))⟩

/-- Off the tie-breaking boundary `‖a_i‖ = √(2 τ w_i)`, the Moreau–Yosida resolvent of
`weightedL0` is the singleton `{weightedL0Prox (τ : ℝ) w a}`. -/
theorem moreauYosidaResolvent_weightedL0_eq_singleton {L : ℕ} {w : Fin L → ℝ}
    (hw : ∀ i : Fin L, 0 ≤ w i) {τ : ℝ≥0} (hτ : 0 < τ) {a : EuclideanSpace ℂ (Fin L)}
    (hne : ∀ i : Fin L, ‖a.ofLp i‖ ≠ Real.sqrt (2 * (τ : ℝ) * w i)) :
    TauCeti.moreauYosidaResolvent
        (fun y : EuclideanSpace ℂ (Fin L) ↦ (weightedL0 w y.ofLp : EReal)) τ a =
      {weightedL0Prox (τ : ℝ) w a} := by
  ext z; simp only [Set.mem_singleton_iff]
  constructor
  · intro hz; rw [mem_moreauYosidaResolvent_weightedL0_iff hw hτ] at hz
    ext i; rw [weightedL0Prox_apply]
    have hiff : ‖a.ofLp i‖ < Real.sqrt (2 * (τ : ℝ) * w i) ↔ ‖a.ofLp i‖ ^ 2 < 2 * (τ : ℝ) * w i :=
      Real.lt_sqrt (norm_nonneg _)
    rcases lt_trichotomy (‖a.ofLp i‖ ^ 2) (2 * (τ : ℝ) * w i) with hlt | hEq | hgt
    · rw [hardThreshold_eq_zero_of_lt (hiff.mpr hlt)]; exact (hz i).1 hlt
    · exact absurd (by rw [← hEq, Real.sqrt_sq (norm_nonneg _)]) (hne i)
    · rw [hardThreshold_eq_self_of_le (not_lt.mp (mt hiff.mp (not_lt.mpr hgt.le)))]
      exact (hz i).2.1 hgt
  · rintro rfl; exact weightedL0Prox_mem_moreauYosidaResolvent hw hτ a

/-- Rescaled weighted hard-thresholding formula: for `0 ≤ τ` and `0 < w i`, the `i`-th entry of
`weightedL0Prox τ w a` equals `√(w i) * hardThreshold (√(2 * τ)) (a_i / √(w i))`. -/
theorem weightedL0Prox_eq_sqrt_mul_hardThreshold {L : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {w : Fin L → ℝ}
    {i : Fin L} (hwi : 0 < w i) (a : EuclideanSpace ℂ (Fin L)) :
    (weightedL0Prox τ w a).ofLp i =
      ((Real.sqrt (w i) : ℝ) : ℂ) *
        hardThreshold (Real.sqrt (2 * τ)) (a.ofLp i / ((Real.sqrt (w i) : ℝ) : ℂ)) := by
  have hs_pos : 0 < Real.sqrt (w i) := Real.sqrt_pos.mpr hwi
  have hs_ne : ((Real.sqrt (w i) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  rw [weightedL0Prox_apply]
  have hnorm_div : ‖a.ofLp i / ((Real.sqrt (w i) : ℝ) : ℂ)‖ = ‖a.ofLp i‖ / Real.sqrt (w i) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
  have hcmp :
      ‖a.ofLp i‖ < Real.sqrt (2 * τ * w i) ↔
        ‖a.ofLp i / ((Real.sqrt (w i) : ℝ) : ℂ)‖ < Real.sqrt (2 * τ) := by
    rw [hnorm_div, div_lt_iff₀ hs_pos, ← Real.sqrt_mul (by linarith)]
  by_cases hlt : ‖a.ofLp i‖ < Real.sqrt (2 * τ * w i)
  · rw [hardThreshold_eq_zero_of_lt hlt, hardThreshold_eq_zero_of_lt (hcmp.mp hlt), mul_zero]
  · rw [hardThreshold_eq_self_of_le (not_lt.mp hlt),
      hardThreshold_eq_self_of_le (not_lt.mp (mt hcmp.mpr hlt)), mul_div_cancel₀ _ hs_ne]

end WeightedL0Proximal

/-! ### 4. Proximal-operator formula witnesses -/

section SourceErrata

/-- Counterexample for the reversed hard-thresholding inequality: for `L = 1`, `w = ![1]`, `τ = 1`
(`γ * η = 2`), and `a = (10 : ℂ)`, the reversed operator `if ‖z‖ < √(2 * τ) then z else 0` outputs
`0`, which does not belong to `TauCeti.moreauYosidaResolvent` (scaled proximal objective `50` vs
`1`). -/
theorem paper_hardThreshold_reversed_not_mem_resolvent :
    let w : Fin 1 → ℝ := ![1]
    let τ : ℝ≥0 := 1
    let a : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![(10 : ℂ)]
    let z_rev : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2
      ![if ‖(10 : ℂ)‖ < Real.sqrt (2 * (τ : ℝ)) then (10 : ℂ) else 0]
    let φ : EuclideanSpace ℂ (Fin 1) → EReal := fun y ↦ (weightedL0 w y.ofLp : EReal)
    z_rev = 0 ∧
    z_rev ∉ TauCeti.moreauYosidaResolvent φ τ a ∧
    a ∈ TauCeti.moreauYosidaResolvent φ τ a ∧
    (1 / 2 : ℝ) * dist a a ^ 2 + (τ : ℝ) * weightedL0 w a.ofLp = 1 ∧
    (1 / 2 : ℝ) * dist a z_rev ^ 2 + (τ : ℝ) * weightedL0 w z_rev.ofLp = 50 := by
  intro w τ a z_rev φ
  have h10_not_lt : ¬ ‖(10 : ℂ)‖ < Real.sqrt (2 * (τ : ℝ)) := by
    rw [show ‖(10 : ℂ)‖ = 10 by norm_num, Real.lt_sqrt (by norm_num)]; norm_num [τ]
  have hz_zero : z_rev = 0 := by
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    change (if ‖(10 : ℂ)‖ < Real.sqrt (2 * (τ : ℝ)) then (10 : ℂ) else 0) = 0
    exact ite_eq_right_iff.mpr fun h ↦ (h10_not_lt h).elim
  have hw : ∀ i : Fin 1, 0 ≤ w i := fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0; norm_num [w]
  have hz_not_mem : z_rev ∉ TauCeti.moreauYosidaResolvent φ τ a := by
    rw [mem_moreauYosidaResolvent_weightedL0_iff hw zero_lt_one]
    intro h; have h0 := (h 0).2.1 (by norm_num [a, w, τ])
    rw [hz_zero] at h0; norm_num [a] at h0
  have ha_mem : a ∈ TauCeti.moreauYosidaResolvent φ τ a := by
    rw [mem_moreauYosidaResolvent_weightedL0_iff hw zero_lt_one]
    intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
    exact ⟨fun hlt ↦ by norm_num [a, w, τ] at hlt, fun _ ↦ rfl, fun _ ↦ Or.inr rfl⟩
  have hobj_a : (1 / 2 : ℝ) * dist a a ^ 2 + (τ : ℝ) * weightedL0 w a.ofLp = 1 := by
    simp [weightedL0_def, a, w, τ]
  have hobj_z : (1 / 2 : ℝ) * dist a z_rev ^ 2 + (τ : ℝ) * weightedL0 w z_rev.ofLp = 50 := by
    rw [hz_zero, dist_zero_right, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    have hwl0 : weightedL0 w (0 : EuclideanSpace ℂ (Fin 1)).ofLp = 0 := by simp [weightedL0_def]
    rw [hwl0]; norm_num [a]
  exact ⟨hz_zero, hz_not_mem, ha_mem, hobj_a, hobj_z⟩

/-- Counterexample for the missing outer $\sqrt{w_i}$ rescaling factor in the weighted $\ell_0$
proximal operator: for `L = 1`, `w = ![4]`, `τ = 1/2` (`γ * η = 1`), and `a = (10 : ℂ)`,
`hardThreshold √(2 * τ) (a / √w)` outputs `5`, which does not belong to
`TauCeti.moreauYosidaResolvent` (scaled proximal objective `14.5` vs `2`), whereas
`√w * hardThreshold √(2 * τ) (a / √w) = 10` is the unique resolvent element. -/
theorem paper_prox_missing_sqrt_weight_not_mem_resolvent :
    let w : Fin 1 → ℝ := ![4]
    let τ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    let a : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![(10 : ℂ)]
    let z_unscaled : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2
      ![hardThreshold (Real.sqrt (2 * (τ : ℝ))) ((10 : ℂ) / ((Real.sqrt (w 0) : ℝ) : ℂ))]
    let z_repaired : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2
      ![((Real.sqrt (w 0) : ℝ) : ℂ) *
        hardThreshold (Real.sqrt (2 * (τ : ℝ))) ((10 : ℂ) / ((Real.sqrt (w 0) : ℝ) : ℂ))]
    let φ : EuclideanSpace ℂ (Fin 1) → EReal := fun y ↦ (weightedL0 w y.ofLp : EReal)
    z_unscaled = WithLp.toLp 2 ![(5 : ℂ)] ∧
    z_repaired = a ∧
    z_unscaled ∉ TauCeti.moreauYosidaResolvent φ τ a ∧
    TauCeti.moreauYosidaResolvent φ τ a = {z_repaired} ∧
    (1 / 2 : ℝ) * dist a a ^ 2 + (τ : ℝ) * weightedL0 w a.ofLp = 2 ∧
    (1 / 2 : ℝ) * dist a z_unscaled ^ 2 + (τ : ℝ) * weightedL0 w z_unscaled.ofLp = 29 / 2 := by
  intro w τ a z_unscaled z_repaired φ
  have hτval : (τ : ℝ) = 1 / 2 := rfl
  have hsqrt4 : Real.sqrt (w 0) = 2 := by
    rw [show w 0 = 2 ^ 2 by norm_num [w], Real.sqrt_sq (by norm_num)]
  have hsqrt1 : Real.sqrt (2 * (τ : ℝ)) = 1 := by
    rw [hτval, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one]
  have hht : hardThreshold (Real.sqrt (2 * (τ : ℝ))) ((10 : ℂ) / ((Real.sqrt (w 0) : ℝ) : ℂ)) =
      (5 : ℂ) := by
    rw [hsqrt4, hsqrt1, show (10 : ℂ) / ((2 : ℝ) : ℂ) = 5 by norm_num]
    exact hardThreshold_eq_self_of_le (by norm_num)
  have hz_unscaled : z_unscaled = WithLp.toLp 2 ![(5 : ℂ)] := by
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; exact hht
  have hz_repaired : z_repaired = a := by
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    change ((Real.sqrt (w 0) : ℝ) : ℂ) *
      hardThreshold (Real.sqrt (2 * (τ : ℝ))) ((10 : ℂ) / ((Real.sqrt (w 0) : ℝ) : ℂ)) = 10
    rw [hht, hsqrt4]; norm_num
  have hw : ∀ i : Fin 1, 0 ≤ w i := fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0; norm_num [w]
  have hτ : (0 : ℝ≥0) < τ := by change (0 : ℝ) < 1 / 2; norm_num
  have hne : ∀ i : Fin 1, ‖a.ofLp i‖ ≠ Real.sqrt (2 * (τ : ℝ) * w i) := fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [hτval, show (2 : ℝ) * (1 / 2) * w 0 = 2 ^ 2 by norm_num [w], Real.sqrt_sq (by norm_num)]
    norm_num [a]
  have hprox : weightedL0Prox (τ : ℝ) w a = z_repaired := by
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [weightedL0Prox_eq_sqrt_mul_hardThreshold (NNReal.coe_nonneg τ)
      (by norm_num [w] : 0 < w 0) a]; rfl
  have hsing : TauCeti.moreauYosidaResolvent φ τ a = {z_repaired} := by
    rw [← hprox]; exact moreauYosidaResolvent_weightedL0_eq_singleton hw hτ hne
  have hz_not_mem : z_unscaled ∉ TauCeti.moreauYosidaResolvent φ τ a := by
    rw [hsing, Set.mem_singleton_iff, hz_unscaled, hz_repaired]
    intro heq; have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 1) ↦ v.ofLp 0) heq
    norm_num [a] at h0
  have hobj_a : (1 / 2 : ℝ) * dist a a ^ 2 + (τ : ℝ) * weightedL0 w a.ofLp = 2 := by
    have hwa : weightedL0 w a.ofLp = 4 := by
      rw [weightedL0_def, Fin.sum_univ_one]; simp [a, w]
    rw [dist_self, hwa, hτval]; norm_num
  have hobj_z :
      (1 / 2 : ℝ) * dist a z_unscaled ^ 2 + (τ : ℝ) * weightedL0 w z_unscaled.ofLp = 29 / 2 := by
    rw [hz_unscaled, dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    have hw5 : weightedL0 w (WithLp.toLp 2 ![(5 : ℂ)] : EuclideanSpace ℂ (Fin 1)).ofLp = 4 := by
      rw [weightedL0_def, Fin.sum_univ_one]; simp [w]
    have hdiff : ‖(a - WithLp.toLp 2 ![(5 : ℂ)]).ofLp 0‖ = 5 := by
      change ‖(10 : ℂ) - 5‖ = 5; rw [show (10 : ℂ) - 5 = 5 by norm_num]; norm_num
    rw [hw5, hdiff, hτval]; norm_num
  exact ⟨hz_unscaled, hz_repaired, hz_not_mem, hsing, hobj_a, hobj_z⟩

end SourceErrata

/-! ### 5. Proximal-to-Kou equivalence and 2D fixed-point Kou ranking witness -/

section KouProximalEquivalence

private lemma sqrt_two_mul_half_mul_kouWeight {M : ℕ} (hM : 0 < M) (Δt : ℝ) (lam : ℂ)
    {s : ℝ} (hs : 0 ≤ s) :
    Real.sqrt (2 * (s / 2) * kouWeight M Δt lam) = Real.sqrt s / kouBeta M Δt lam := by
  have hβ : 0 < kouBeta M Δt lam := kouBeta_pos hM Δt lam
  rw [show 2 * (s / 2) = s by ring, kouWeight_def, mul_one_div, Real.sqrt_div hs,
    Real.sqrt_sq hβ.le]

/-- **One-step proximal gradient equals Kou's criterion**: when
`X_dmd = dmdPredMatrix lam Δt Φ α.ofLp`, `0 < M`, `w i = kouWeight M Δt (lam i)`, `0 < γ`, and
`0 < η`, the gradient step at `α` leaves `α` unchanged, `weightedL0Prox (γ * η / 2) w α` zeroes
out precisely those modes with `kouEnergy M Δt (lam i) (α.ofLp i) < √(γ * η)` and retains all
other amplitudes unchanged, and off the threshold boundary the Moreau–Yosida resolvent is
uniquely `{weightedL0Prox (γ * η / 2) w α}`. -/
theorem one_step_prox_eq_kou_criterion {M L N : ℕ} (hM : 0 < M) (lam : Fin L → ℂ) (Δt : ℝ)
    (Φ : Matrix (Fin N) (Fin L) ℂ) (α : EuclideanSpace ℂ (Fin L)) {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) :
    let X_dmd : Matrix (Fin M) (Fin N) ℂ := dmdPredMatrix (M := M) lam Δt Φ α.ofLp
    let w : Fin L → ℝ := fun i ↦ kouWeight M Δt (lam i)
    let τ : ℝ≥0 := ⟨γ * η / 2, by positivity⟩
    let aGrad : EuclideanSpace ℂ (Fin L) := α - η • dmdQuadLossGrad X_dmd lam Δt Φ α
    aGrad = α ∧
    (∀ i : Fin L, (weightedL0Prox (γ * η / 2) w aGrad).ofLp i =
      if kouEnergy M Δt (lam i) (α.ofLp i) < Real.sqrt (γ * η) then 0 else α.ofLp i) ∧
    (∀ i : Fin L, (weightedL0Prox (γ * η / 2) w aGrad).ofLp i = 0 ↔
      kouEnergy M Δt (lam i) (α.ofLp i) < Real.sqrt (γ * η)) ∧
    ((∀ i : Fin L, kouEnergy M Δt (lam i) (α.ofLp i) ≠ Real.sqrt (γ * η)) →
      TauCeti.moreauYosidaResolvent
        (fun y : EuclideanSpace ℂ (Fin L) ↦ (weightedL0 w y.ofLp : EReal)) τ aGrad =
          {weightedL0Prox (γ * η / 2) w aGrad}) := by
  intro X_dmd w τ aGrad
  have hgrad : aGrad = α := by simp [aGrad, X_dmd, dmdQuadLossGrad_at_dmdPredMatrix_eq_zero]
  have hγn_pos : 0 < γ * η := mul_pos hγ hη
  have hcmp : ∀ i : Fin L,
      ‖α.ofLp i‖ < Real.sqrt (2 * (γ * η / 2) * w i) ↔
        kouEnergy M Δt (lam i) (α.ofLp i) < Real.sqrt (γ * η) := fun i ↦ by
    rw [sqrt_two_mul_half_mul_kouWeight hM Δt (lam i) hγn_pos.le,
      lt_div_iff₀ (kouBeta_pos hM Δt (lam i)), kouEnergy_eq_norm_mul_kouBeta]
  have hpiece : ∀ i : Fin L, (weightedL0Prox (γ * η / 2) w aGrad).ofLp i =
      if kouEnergy M Δt (lam i) (α.ofLp i) < Real.sqrt (γ * η) then 0 else α.ofLp i := fun i ↦ by
    rw [hgrad, weightedL0Prox_apply]
    by_cases hlt : ‖α.ofLp i‖ < Real.sqrt (2 * (γ * η / 2) * w i)
    · rw [hardThreshold_eq_zero_of_lt hlt,
        ite_eq_left_iff.mpr fun hn ↦ (hn ((hcmp i).mp hlt)).elim]
    · rw [hardThreshold_eq_self_of_le (not_lt.mp hlt),
        ite_eq_right_iff.mpr fun h ↦ (hlt ((hcmp i).mpr h)).elim]
  have hzero : ∀ i : Fin L, (weightedL0Prox (γ * η / 2) w aGrad).ofLp i = 0 ↔
      kouEnergy M Δt (lam i) (α.ofLp i) < Real.sqrt (γ * η) := fun i ↦ by
    rw [hpiece i]
    by_cases hα : α.ofLp i = 0
    · have hlt : kouEnergy M Δt (lam i) (α.ofLp i) < Real.sqrt (γ * η) := by
        rw [kouEnergy_eq_norm_mul_kouBeta, hα, norm_zero, zero_mul]
        exact Real.sqrt_pos.mpr hγn_pos
      simp [hlt]
    · split_ifs with hlt <;> simp [hα, hlt]
  have hsing : (∀ i : Fin L, kouEnergy M Δt (lam i) (α.ofLp i) ≠ Real.sqrt (γ * η)) →
      TauCeti.moreauYosidaResolvent
        (fun y : EuclideanSpace ℂ (Fin L) ↦ (weightedL0 w y.ofLp : EReal)) τ aGrad =
          {weightedL0Prox (γ * η / 2) w aGrad} := fun hne ↦ by
    have hτval : (τ : ℝ) = γ * η / 2 := rfl
    have hw_nn : ∀ i : Fin L, 0 ≤ w i := fun i ↦ (kouWeight_pos hM Δt (lam i)).le
    have hτ_pos : (0 : ℝ≥0) < τ := by change (0 : ℝ) < γ * η / 2; positivity
    have hne' : ∀ i : Fin L, ‖aGrad.ofLp i‖ ≠ Real.sqrt (2 * (τ : ℝ) * w i) := fun i heq ↦ by
      have hβ : 0 < kouBeta M Δt (lam i) := kouBeta_pos hM Δt (lam i)
      rw [hgrad, hτval, sqrt_two_mul_half_mul_kouWeight hM Δt (lam i) hγn_pos.le,
        eq_div_iff hβ.ne'] at heq
      exact hne i (by rw [kouEnergy_eq_norm_mul_kouBeta]; exact heq)
    simpa only [hτval] using moreauYosidaResolvent_weightedL0_eq_singleton hw_nn hτ_pos hne'
  exact ⟨hgrad, hpiece, hzero, hsing⟩

/-- **Small-step-size proximal gradient convergence to Kou support**: for any initial iterate
`a₀ : EuclideanSpace ℂ (Fin L)` and fixed energy threshold `c > 0` (corresponding to `γ = c^2 / η`
so `γ * η / 2 = c^2 / 2`), as `η → 0⁺`, the gradient step
`a₀ - η • dmdQuadLossGrad X_dmd lam Δt Φ a₀` tends to `a₀`, and if no coordinate of `a₀` lies on
the Kou threshold boundary `kouEnergy M Δt (lam i) (a₀.ofLp i) = c`, then eventually for
sufficiently small `η > 0`, the support of
`weightedL0Prox (c^2 / 2) (fun i ↦ kouWeight M Δt (lam i)) (a₀ - η • g)` equals
`{i | c ≤ kouEnergy M Δt (lam i) (a₀.ofLp i)}`. -/
theorem small_stepsize_prox_gradient_tendsto {M L N : ℕ} (hM : 0 < M)
    (X_dmd : Matrix (Fin M) (Fin N) ℂ) (lam : Fin L → ℂ) (Δt : ℝ)
    (Φ : Matrix (Fin N) (Fin L) ℂ) (a₀ : EuclideanSpace ℂ (Fin L)) {c : ℝ} (hc : 0 < c) :
    let g := dmdQuadLossGrad X_dmd lam Δt Φ a₀
    let w : Fin L → ℝ := fun i ↦ kouWeight M Δt (lam i)
    Filter.Tendsto (fun η : ℝ ↦ a₀ - η • g) (𝓝[>] (0 : ℝ)) (𝓝 a₀) ∧
    ((∀ i : Fin L, kouEnergy M Δt (lam i) (a₀.ofLp i) ≠ c) →
      ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
        {i : Fin L | (weightedL0Prox (c ^ 2 / 2) w (a₀ - η • g)).ofLp i ≠ 0} =
          {i : Fin L | c ≤ kouEnergy M Δt (lam i) (a₀.ofLp i)}) := by
  intro g w
  have htend : Filter.Tendsto (fun η : ℝ ↦ a₀ - η • g) (𝓝[>] (0 : ℝ)) (𝓝 a₀) := by
    have hcont : Continuous (fun η : ℝ ↦ a₀ - η • g) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have h0 : a₀ - (0 : ℝ) • g = a₀ := by simp
    exact (h0 ▸ hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨htend, fun hne ↦ ?_⟩
  have hcoord_ev : ∀ i : Fin L, ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      ((weightedL0Prox (c ^ 2 / 2) w (a₀ - η • g)).ofLp i ≠ 0 ↔
        c ≤ kouEnergy M Δt (lam i) (a₀.ofLp i)) := fun i ↦ by
    have hβ : 0 < kouBeta M Δt (lam i) := kouBeta_pos hM Δt (lam i)
    have hthresh : Real.sqrt (2 * (c ^ 2 / 2) * w i) = c / kouBeta M Δt (lam i) := by
      rw [sqrt_two_mul_half_mul_kouWeight hM Δt (lam i) (sq_nonneg c), Real.sqrt_sq hc.le]
    have ht_pos : 0 < c / kouBeta M Δt (lam i) := div_pos hc hβ
    have hnorm_tend : Filter.Tendsto (fun η : ℝ ↦ ‖(a₀ - η • g).ofLp i‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖a₀.ofLp i‖) :=
      ((continuous_norm.comp (PiLp.continuous_apply 2 (fun _ : Fin L ↦ ℂ) i)).tendsto a₀).comp
        htend
    have hneq_div : ‖a₀.ofLp i‖ ≠ c / kouBeta M Δt (lam i) := fun heq ↦
      hne i (by rw [kouEnergy_eq_norm_mul_kouBeta, heq, div_mul_cancel₀ _ hβ.ne'])
    rcases lt_or_gt_of_ne hneq_div with hlt | hgt
    · have hnot_le : ¬ c ≤ kouEnergy M Δt (lam i) (a₀.ofLp i) := by
        rw [not_le, kouEnergy_eq_norm_mul_kouBeta]; exact (lt_div_iff₀ hβ).mp hlt
      filter_upwards [hnorm_tend.eventually (gt_mem_nhds hlt)] with η hη
      rw [weightedL0Prox_apply, hthresh, hardThreshold_eq_zero_of_lt hη]
      exact iff_of_false (not_not.mpr rfl) hnot_le
    · have hle : c ≤ kouEnergy M Δt (lam i) (a₀.ofLp i) := by
        rw [kouEnergy_eq_norm_mul_kouBeta]; exact ((div_lt_iff₀ hβ).mp hgt).le
      filter_upwards [hnorm_tend.eventually (lt_mem_nhds hgt)] with η hη
      rw [weightedL0Prox_apply, hthresh, hardThreshold_eq_self_of_le hη.le]
      have hnz : (a₀ - η • g).ofLp i ≠ 0 := fun hz ↦ by rw [hz, norm_zero] at hη; linarith
      exact iff_of_true hnz hle
  filter_upwards [Filter.eventually_all.mpr hcoord_ev] with η hη
  ext i; exact hη i

/-- **2D fixed-point Kou ranking**: on the 2D fixed-point attractor eigenvalues $\lambda = -1$,
$2\mu = -1/10$, $\mu = -1/20$, and the trivial constant-mode eigenvalue $\lambda_0 = 0$, for any
$M \ge 2$, $\Delta t > 0$, and equal nonzero amplitude $c \ne 0$, Kou's energy strictly ranks the
zero eigenvalue above all three true decaying eigenmodes. -/
theorem fixedPoint_kou_ranks_zero_mode_above_true_eigenmodes {M : ℕ} (hM : 2 ≤ M) {Δt : ℝ}
    (hΔt : 0 < Δt) {c : ℂ} (hc : c ≠ 0) :
    kouEnergy M Δt (-1) c < kouEnergy M Δt (-1 / 10) c ∧
    kouEnergy M Δt (-1 / 10) c < kouEnergy M Δt (-1 / 20) c ∧
    kouEnergy M Δt (-1 / 20) c < kouEnergy M Δt 0 c := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  simp_rw [kouEnergy_eq_norm_mul_kouBeta]
  exact ⟨mul_lt_mul_of_pos_left (kouBeta_strictMono_re hM hΔt (by norm_num)) hc_pos,
    mul_lt_mul_of_pos_left (kouBeta_strictMono_re hM hΔt (by norm_num)) hc_pos,
    mul_lt_mul_of_pos_left (kouBeta_strictMono_re hM hΔt (by norm_num)) hc_pos⟩

/-- **Intended-domain 2D fixed-point Koopman eigenmode & Kou ranking witness**: ties
`fixedPointFlow (-1/20) (-1)` and its true eigenfunctions `fpEig₁`, `fpEig₃`, `fpEig₂` (plus the
constant $0$-eigenvalue observable) directly to the strict Kou energy and inverse-weight
orderings. -/
theorem fixedPoint_kou_eigenmodes_witness {M : ℕ} (hM : 2 ≤ M) {Δt : ℝ} (hΔt : 0 < Δt) {c : ℂ}
    (hc : c ≠ 0) :
    let Φ := fixedPointFlow (-1 / 20) (-1)
    IsKoopmanGenEigenfunction Φ (fpEig₁ (-1 / 20) (-1)) (-1 : ℂ) ∧
    IsKoopmanGenEigenfunction Φ fpEig₃ (-1 / 10 : ℂ) ∧
    IsKoopmanGenEigenfunction Φ fpEig₂ (-1 / 20 : ℂ) ∧
    IsKoopmanGenEigenfunction Φ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℂ)) (0 : ℂ) ∧
    kouEnergy M Δt (-1) c < kouEnergy M Δt (-1 / 10) c ∧
    kouEnergy M Δt (-1 / 10) c < kouEnergy M Δt (-1 / 20) c ∧
    kouEnergy M Δt (-1 / 20) c < kouEnergy M Δt 0 c ∧
    kouWeight M Δt 0 < kouWeight M Δt (-1 / 20) ∧
    kouWeight M Δt (-1 / 20) < kouWeight M Δt (-1 / 10) ∧
    kouWeight M Δt (-1 / 10) < kouWeight M Δt (-1) := by
  intro Φ
  have hw := paper_fp_parameters_witness
  have hconst :
      IsKoopmanGenEigenfunction Φ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℂ)) (0 : ℂ) := by
    rw [isKoopmanGenEigenfunction_iff_forall]
    intro x
    simpa only [zero_mul] using (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (1 : ℂ))
  have hrank := fixedPoint_kou_ranks_zero_mode_above_true_eigenmodes hM hΔt hc
  exact ⟨hw.2.1, hw.2.2.2.1, hw.2.2.1, hconst, hrank.1, hrank.2.1, hrank.2.2,
    kouWeight_strictAnti_re hM hΔt (by norm_num),
    kouWeight_strictAnti_re hM hΔt (by norm_num),
    kouWeight_strictAnti_re hM hΔt (by norm_num)⟩

end KouProximalEquivalence

end Papers.arxiv_2002_10637
