module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Meng and Xiuxian Li, "Aug-PDG: Linear Convergence of Convex Optimization with Inequality
Constraints", arXiv:2011.08569 (v1), https://arxiv.org/abs/2011.08569. Original paper copyright
(c) 2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2011_08569.Algorithm
public import Papers.arxiv_2011_08569.Assumptions

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Positivity

/-!
# Lyapunov Function, Gradient-Difference Bounds, and Qu–Li Matrix Inequality

Lyapunov function `V_δ`, primal/dual gradient-difference estimates, coordinatewise slope
linearizations `ξ_{i,λ}` and `ξ̃_{i,k}`, and the repaired Qu–Li diagonal Gram matrix inequality
supporting the discrete-time `Aug-PDG` linear convergence proof:

1. **Lyapunov function `V_δ`**: `Papers.arxiv_2011_08569.lyapunovVal` and its quadratic-form
   sandwich with `condQDelta` (`lyapunovVal_lower`, `lyapunovVal_upper`,
   `norm_sq_le_condQDelta_mul`).
2. **Gradient and residual bounds**: `norm_augPenalty_grad_primal_sub_le` (eq. (27)),
   `norm_augPenalty_grad_primal_same_dual_le` (repaired eq. (38) using `theta1Tilde`),
   `norm_augPenalty_grad_dual_sq_le` (eq. (33)), and `gradient_augPenalty_dual_eq_zero_of_isKKT`.
3. **Inactive-constraint damping and Qu–Li matrix inequality**: `xiLamCoord` (eq. (39)),
   `grad_augPenalty_primal_dual_diff_eq` (eq. (40)), `tildeXiCoord` (eq. (43)),
   `augPenalty_dual_diff_eq` (eq. (44)), and `quLi_diag_gram_nonneg` (repaired Lemma 6 of
   Qu–Li).

## Main declarations

- `Papers.arxiv_2011_08569.lyapunovVal`, `Papers.arxiv_2011_08569.lyapunovVal_def`,
  `Papers.arxiv_2011_08569.lyapunovVal_eq_dotProduct`,
  `Papers.arxiv_2011_08569.lyapunovVal_lower`, `Papers.arxiv_2011_08569.lyapunovVal_upper`,
  `Papers.arxiv_2011_08569.norm_sq_le_condQDelta_mul`.
- `Papers.arxiv_2011_08569.norm_augPenalty_grad_primal_sub_le`,
  `Papers.arxiv_2011_08569.norm_augPenalty_grad_primal_same_dual_le`,
  `Papers.arxiv_2011_08569.norm_augPenalty_grad_dual_sq_le`,
  `Papers.arxiv_2011_08569.gradient_augPenalty_dual_eq_zero_of_isKKT`.
- `Papers.arxiv_2011_08569.xiLamCoord`, `Papers.arxiv_2011_08569.xiLamCoord_def`,
  `Papers.arxiv_2011_08569.xiLamCoord_mem_Icc`,
  `Papers.arxiv_2011_08569.xiLamCoord_of_mem_activeSet`,
  `Papers.arxiv_2011_08569.grad_augPenalty_primal_dual_diff_eq`,
  `Papers.arxiv_2011_08569.tildeXiCoord`, `Papers.arxiv_2011_08569.tildeXiCoord_def`,
  `Papers.arxiv_2011_08569.tildeXiCoord_mem_Icc`,
  `Papers.arxiv_2011_08569.tildeXiCoord_of_mem_activeSet`,
  `Papers.arxiv_2011_08569.tildeXiCoord_le_xiLamCoord_of_not_mem_activeSet`,
  `Papers.arxiv_2011_08569.tildeXiCoord_le_piStarVal`,
  `Papers.arxiv_2011_08569.augPenalty_dual_diff_eq`,
  `Papers.arxiv_2011_08569.quLi_diag_gram_nonneg`.

## Source correspondence

Anchored to `Linear_Convergence_Nonlinear_Constriants.tex` (`arXiv:2011.08569v1`):

- Section 3.2, equations (17), (47): `lyapunovVal`, `lyapunovVal_lower`, `lyapunovVal_upper`,
  `norm_sq_le_condQDelta_mul`.
- Section 3.2, equations (27), (33), (38)–(40): `norm_augPenalty_grad_primal_sub_le`,
  `norm_augPenalty_grad_dual_sq_le`, `norm_augPenalty_grad_primal_same_dual_le`, `xiLamCoord`,
  `grad_augPenalty_primal_dual_diff_eq`.
- Section 3.2, equations (43)–(44) & proof line 656: `tildeXiCoord`, `augPenalty_dual_diff_eq`,
  `quLi_diag_gram_nonneg`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full details:
- `norm_augPenalty_grad_primal_same_dual_le` repairs eq. (38) by using `theta1Tilde`
  (`ρ B_g^2 + L_g (‖λ*‖ + √C d₀)`) in place of `ρ B_g^2 + L_g ‖λ*‖`.
- `quLi_diag_gram_nonneg` repairs the Qu–Li diagonal Gram matrix inequality cited at proof line 656
  by using `B_g^2` in place of `L_g^2`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2011_08569

/-! ### 1. Lyapunov Function `V_δ` and Spectral Sandwich -/

section LyapunovFunction

variable {n m : ℕ}

/-- Coupled quadratic Lyapunov function `V_δ(x, λ; x*, λ*)` from (17):
`‖x - x*‖^2 + ‖λ - λ*‖^2 + 2 * δ * ⟪J * (x - x*), λ - λ*⟫_ℝ`. -/
def lyapunovVal (J : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ)
    (x xStar : EuclideanSpace ℝ (Fin n)) (lam lamStar : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖x - xStar‖ ^ 2 + ‖lam - lamStar‖ ^ 2 +
    2 * δ * ⟪WithLp.toLp 2 (J *ᵥ (x - xStar).ofLp), lam - lamStar⟫_ℝ

/-- Definitional unfolding of `Papers.arxiv_2011_08569.lyapunovVal`. -/
theorem lyapunovVal_def (J : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ)
    (x xStar : EuclideanSpace ℝ (Fin n)) (lam lamStar : EuclideanSpace ℝ (Fin m)) :
    lyapunovVal J δ x xStar lam lamStar =
      ‖x - xStar‖ ^ 2 + ‖lam - lamStar‖ ^ 2 +
        2 * δ * ⟪WithLp.toLp 2 (J *ᵥ (x - xStar).ofLp), lam - lamStar⟫_ℝ := rfl

/-- Quadratic-form identity linking `lyapunovVal` to `lyapunovMat`. -/
theorem lyapunovVal_eq_dotProduct (J : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ)
    (x xStar : EuclideanSpace ℝ (Fin n)) (lam lamStar : EuclideanSpace ℝ (Fin m)) :
    lyapunovVal J δ x xStar lam lamStar =
      (Sum.elim (x - xStar).ofLp (lam - lamStar).ofLp) ⬝ᵥ
        (lyapunovMat J δ *ᵥ Sum.elim (x - xStar).ofLp (lam - lamStar).ofLp) :=
  (lyapunovMat_dotProduct_eq J δ (x - xStar) (lam - lamStar)).symm

/-- Lower spectral bound `λ_min(Q_δ) * (‖x - x*‖^2 + ‖λ - λ*‖^2) ≤ V_δ(x, λ)` (and `1 * ...`
when `n = 0 ∧ m = 0`). -/
theorem lyapunovVal_lower [Nonempty (Fin n ⊕ Fin m)] (J : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ)
    (x xStar : EuclideanSpace ℝ (Fin n)) (lam lamStar : EuclideanSpace ℝ (Fin m)) :
    (isHermitian_lyapunovMat J δ).minEigenvalue * (‖x - xStar‖ ^ 2 + ‖lam - lamStar‖ ^ 2) ≤
      lyapunovVal J δ x xStar lam lamStar := by
  rw [lyapunovVal_eq_dotProduct]
  have hmin := (isHermitian_lyapunovMat J δ).minEigenvalue_mul_dotProduct_le
    (Sum.elim (x - xStar).ofLp (lam - lamStar).ofLp)
  have hdot : Sum.elim (x - xStar).ofLp (lam - lamStar).ofLp ⬝ᵥ
      Sum.elim (x - xStar).ofLp (lam - lamStar).ofLp =
      ‖x - xStar‖ ^ 2 + ‖lam - lamStar‖ ^ 2 := by
    rw [dotProduct, Fintype.sum_sum_type]
    have hx : ∑ i : Fin n, (x - xStar).ofLp i * (x - xStar).ofLp i = ‖x - xStar‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq]
    have hl : ∑ j : Fin m, (lam - lamStar).ofLp j * (lam - lamStar).ofLp j =
        ‖lam - lamStar‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hx, hl]
  rwa [hdot] at hmin

/-- Upper spectral bound `V_δ(x, λ) ≤ λ_max(Q_δ) * (‖x - x*‖^2 + ‖λ - λ*‖^2)`. -/
theorem lyapunovVal_upper [Nonempty (Fin n ⊕ Fin m)] (J : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ)
    (x xStar : EuclideanSpace ℝ (Fin n)) (lam lamStar : EuclideanSpace ℝ (Fin m)) :
    lyapunovVal J δ x xStar lam lamStar ≤
      (isHermitian_lyapunovMat J δ).maxEigenvalue * (‖x - xStar‖ ^ 2 + ‖lam - lamStar‖ ^ 2) := by
  rw [lyapunovVal_eq_dotProduct]
  have hmax := (isHermitian_lyapunovMat J δ).dotProduct_le_maxEigenvalue_mul
    (Sum.elim (x - xStar).ofLp (lam - lamStar).ofLp)
  have hdot : Sum.elim (x - xStar).ofLp (lam - lamStar).ofLp ⬝ᵥ
      Sum.elim (x - xStar).ofLp (lam - lamStar).ofLp =
      ‖x - xStar‖ ^ 2 + ‖lam - lamStar‖ ^ 2 := by
    rw [dotProduct, Fintype.sum_sum_type]
    have hx : ∑ i : Fin n, (x - xStar).ofLp i * (x - xStar).ofLp i = ‖x - xStar‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq]
    have hl : ∑ j : Fin m, (lam - lamStar).ofLp j * (lam - lamStar).ofLp j =
        ‖lam - lamStar‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hx, hl]
  rwa [hdot] at hmax

/-- Condition-number norm transfer: if `|δ| * B_g < 1`, `‖J‖ ≤ B_g`, and
`V_δ(x, λ) ≤ R * V_δ(x₀, λ₀)` with `0 ≤ R`, then
`‖x - x*‖^2 + ‖λ - λ*‖^2 ≤ condQDelta J δ * R * (‖x₀ - x*‖^2 + ‖λ₀ - λ*‖^2)`. -/
theorem norm_sq_le_condQDelta_mul {J : Matrix (Fin m) (Fin n) ℝ} {Bg δ R : ℝ}
    (hJ : ‖J‖ ≤ Bg) (hδ : |δ| * Bg < 1) (hR : 0 ≤ R)
    {x x₀ xStar : EuclideanSpace ℝ (Fin n)} {lam lam₀ lamStar : EuclideanSpace ℝ (Fin m)}
    (hV : lyapunovVal J δ x xStar lam lamStar ≤ R * lyapunovVal J δ x₀ xStar lam₀ lamStar) :
    ‖x - xStar‖ ^ 2 + ‖lam - lamStar‖ ^ 2 ≤
      condQDelta J δ * R * (‖x₀ - xStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2) := by
  by_cases hnm : Nonempty (Fin n ⊕ Fin m)
  · have hpos : (lyapunovMat J δ).PosDef := posDef_lyapunovMat hJ hδ
    have hmin_pos : 0 < (isHermitian_lyapunovMat J δ).minEigenvalue := hpos.minEigenvalue_pos
    have hlow := lyapunovVal_lower J δ x xStar lam lamStar
    have hupp := lyapunovVal_upper J δ x₀ xStar lam₀ lamStar
    have hcomb : (isHermitian_lyapunovMat J δ).minEigenvalue *
          (‖x - xStar‖ ^ 2 + ‖lam - lamStar‖ ^ 2) ≤
        R * ((isHermitian_lyapunovMat J δ).maxEigenvalue *
          (‖x₀ - xStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2)) :=
      hlow.trans (hV.trans (mul_le_mul_of_nonneg_left hupp hR))
    rw [condQDelta_eq_div]
    calc ‖x - xStar‖ ^ 2 + ‖lam - lamStar‖ ^ 2
        ≤ (R * ((isHermitian_lyapunovMat J δ).maxEigenvalue *
            (‖x₀ - xStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2))) /
            (isHermitian_lyapunovMat J δ).minEigenvalue :=
          (le_div_iff₀' hmin_pos).mpr hcomb
      _ = ((isHermitian_lyapunovMat J δ).maxEigenvalue /
            (isHermitian_lyapunovMat J δ).minEigenvalue) * R *
            (‖x₀ - xStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2) := by ring
  · have hempty : IsEmpty (Fin n ⊕ Fin m) := not_nonempty_iff.mp hnm
    have hn : IsEmpty (Fin n) := @Function.isEmpty (Fin n) (Fin n ⊕ Fin m) hempty Sum.inl
    have hm : IsEmpty (Fin m) := @Function.isEmpty (Fin m) (Fin n ⊕ Fin m) hempty Sum.inr
    have hx : x - xStar = 0 := Subsingleton.elim _ _
    have hl : lam - lamStar = 0 := Subsingleton.elim _ _
    simp only [hx, hl, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    rw [@condQDelta_eq_one n m J δ hempty]
    exact mul_nonneg (mul_nonneg zero_le_one hR) (add_nonneg (sq_nonneg _) (sq_nonneg _))

end LyapunovFunction

/-! ### 2. Gradient-Difference Bounds (Equations (27), (33), (38)–(40)) -/

section GradientBounds

variable {n m : ℕ}

private lemma sum_mul_le_sqrt_sum_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have h1 : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : (∑ i ∈ s, a i * b i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
    exact h
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsq

/-- **Equation (27)**: bound on `‖∇_x U_ρ(x, λ) - ∇_x U_ρ(x*, λ*)‖` at a KKT point `(x*, λ*)`:
`‖∇_x U_ρ(x, λ) - ∇_x U_ρ(x*, λ*)‖ ≤ (ρ * B_g^2 + L_g * ‖λ*‖) * ‖x - x*‖ + B_g * ‖λ - λ*‖`. -/
theorem norm_augPenalty_grad_primal_sub_le
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) {LgVec BgVec : Fin m → ℝ}
    (hgLip : ∀ i : Fin m, TauCeti.HasLipschitzGrad (LgVec i) (g i) (∇ (g i)))
    (hgBound : ∀ i : Fin m, ∀ z : EuclideanSpace ℝ (Fin n), ‖∇ (g i) z‖ ≤ BgVec i)
    {x xStar : EuclideanSpace ℝ (Fin n)} {lam lamStar : EuclideanSpace ℝ (Fin m)}
    (hkkt : IsKKT f g xStar lamStar) :
    ‖∇ (fun y ↦ augPenalty g ρ y lam) x - ∇ (fun y ↦ augPenalty g ρ y lamStar) xStar‖ ≤
      (ρ * bgParam BgVec ^ 2 + lgParam LgVec * ‖lamStar‖) * ‖x - xStar‖ +
        bgParam BgVec * ‖lam - lamStar‖ := by
  have hgDiff : ∀ i : Fin m, ∀ z, DifferentiableAt ℝ (g i) z := fun i z ↦
    ((hgLip i).hasFDerivAt z).differentiableAt
  rw [gradient_augPenalty_primal hρ lam (fun i ↦ hgDiff i x),
    gradient_augPenalty_primal hρ lamStar (fun i ↦ hgDiff i xStar)]
  have hBg_nn : ∀ i : Fin m, 0 ≤ BgVec i := fun i ↦ (norm_nonneg _).trans (hgBound i x)
  have hsplit : (∑ i : Fin m, max (ρ * g i x + lam i) 0 • ∇ (g i) x) -
        (∑ i : Fin m, max (ρ * g i xStar + lamStar i) 0 • ∇ (g i) xStar) =
      (∑ i : Fin m, (max (ρ * g i x + lam i) 0 - max (ρ * g i xStar + lamStar i) 0) •
          ∇ (g i) x) +
        (∑ i : Fin m, max (ρ * g i xStar + lamStar i) 0 • (∇ (g i) x - ∇ (g i) xStar)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_smul, smul_sub]
    abel
  rw [hsplit]
  have hmax_kkt : ∀ i : Fin m, max (ρ * g i xStar + lamStar i) 0 = lamStar i := fun i ↦ by
    rcases eq_or_lt_of_le (hkkt.2.1 i) with hl0 | hlpos
    · rw [← hl0, add_zero]
      exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hρ.le (hkkt.1 i))
    · have hg0 : g i xStar = 0 := (mul_eq_zero.mp (hkkt.2.2.1 i)).resolve_left hlpos.ne'
      rw [hg0, mul_zero, zero_add]
      exact max_eq_left (hkkt.2.1 i)
  have hterm1 : ‖∑ i : Fin m, (max (ρ * g i x + lam i) 0 -
        max (ρ * g i xStar + lamStar i) 0) • ∇ (g i) x‖ ≤
      ρ * bgParam BgVec ^ 2 * ‖x - xStar‖ + bgParam BgVec * ‖lam - lamStar‖ := by
    refine (norm_sum_le _ _).trans ?_
    have hcoord : ∀ i : Fin m,
        ‖(max (ρ * g i x + lam i) 0 - max (ρ * g i xStar + lamStar i) 0) • ∇ (g i) x‖ ≤
          ρ * BgVec i ^ 2 * ‖x - xStar‖ + BgVec i * |lam i - lamStar i| := fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      set ξ := posPartSlope (ρ * g i x + lam i) (ρ * g i xStar + lamStar i)
      have hξ := posPartSlope_mem_Icc (ρ * g i x + lam i) (ρ * g i xStar + lamStar i)
      have hfac := posPart_sub_eq_posPartSlope_mul (ρ * g i x + lam i) (ρ * g i xStar + lamStar i)
      have hdiff : ρ * g i x + lam i - (ρ * g i xStar + lamStar i) =
          ρ * (g i x - g i xStar) + (lam i - lamStar i) := by ring
      have habs : |max (ρ * g i x + lam i) 0 - max (ρ * g i xStar + lamStar i) 0| ≤
          ρ * BgVec i * ‖x - xStar‖ + |lam i - lamStar i| := by
        rw [hfac, hdiff, abs_mul, abs_of_nonneg hξ.1]
        have hgi := abs_g_sub_le (hgDiff i) (hgBound i) x xStar
        have h1 : ξ * |ρ * (g i x - g i xStar) + (lam i - lamStar i)| ≤
            1 * (ρ * (BgVec i * ‖x - xStar‖) + |lam i - lamStar i|) := by
          refine mul_le_mul hξ.2 ?_ (abs_nonneg _) zero_le_one
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [abs_mul, abs_of_nonneg hρ.le]
          exact mul_le_mul_of_nonneg_left hgi hρ.le
        linarith
      calc |max (ρ * g i x + lam i) 0 - max (ρ * g i xStar + lamStar i) 0| * ‖∇ (g i) x‖
          ≤ (ρ * BgVec i * ‖x - xStar‖ + |lam i - lamStar i|) * BgVec i :=
            mul_le_mul habs (hgBound i x) (norm_nonneg _)
              (add_nonneg (mul_nonneg (mul_nonneg hρ.le (hBg_nn i)) (norm_nonneg _))
                (abs_nonneg _))
        _ = ρ * BgVec i ^ 2 * ‖x - xStar‖ + BgVec i * |lam i - lamStar i| := by ring
    calc ∑ i : Fin m, ‖(max (ρ * g i x + lam i) 0 -
            max (ρ * g i xStar + lamStar i) 0) • ∇ (g i) x‖
        ≤ ∑ i : Fin m, (ρ * BgVec i ^ 2 * ‖x - xStar‖ + BgVec i * |lam i - lamStar i|) :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = ρ * (∑ i : Fin m, BgVec i ^ 2) * ‖x - xStar‖ +
            ∑ i : Fin m, BgVec i * |lam i - lamStar i| := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ ρ * bgParam BgVec ^ 2 * ‖x - xStar‖ + bgParam BgVec * ‖lam - lamStar‖ := by
          have hBg2 : ∑ i : Fin m, BgVec i ^ 2 = bgParam BgVec ^ 2 := by
            rw [bgParam_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          have hcs := sum_mul_le_sqrt_sum_sq Finset.univ BgVec (fun i ↦ |lam i - lamStar i|)
          have hlam_norm : Real.sqrt (∑ i : Fin m, |lam i - lamStar i| ^ 2) = ‖lam - lamStar‖ := by
            rw [EuclideanSpace.norm_eq]
            refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
            simp [Real.norm_eq_abs]
          rw [← bgParam_def, hlam_norm] at hcs
          rw [hBg2]
          exact add_le_add le_rfl hcs
  have hterm2 : ‖∑ i : Fin m, max (ρ * g i xStar + lamStar i) 0 •
        (∇ (g i) x - ∇ (g i) xStar)‖ ≤
      lgParam LgVec * ‖lamStar‖ * ‖x - xStar‖ := by
    refine (norm_sum_le _ _).trans ?_
    have hcoord : ∀ i : Fin m,
        ‖max (ρ * g i xStar + lamStar i) 0 • (∇ (g i) x - ∇ (g i) xStar)‖ ≤
          (LgVec i * lamStar i) * ‖x - xStar‖ := fun i ↦ by
      rw [hmax_kkt i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hkkt.2.1 i)]
      have hlip := (hgLip i).lipschitz x xStar
      have hle : lamStar i * ‖∇ (g i) x - ∇ (g i) xStar‖ ≤ lamStar i * (LgVec i * ‖x - xStar‖) :=
        mul_le_mul_of_nonneg_left hlip (hkkt.2.1 i)
      linarith
    calc ∑ i : Fin m, ‖max (ρ * g i xStar + lamStar i) 0 • (∇ (g i) x - ∇ (g i) xStar)‖
        ≤ ∑ i : Fin m, (LgVec i * lamStar i) * ‖x - xStar‖ :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (∑ i : Fin m, LgVec i * lamStar i) * ‖x - xStar‖ := by rw [← Finset.sum_mul]
      _ ≤ (lgParam LgVec * ‖lamStar‖) * ‖x - xStar‖ := by
          have hcs := sum_mul_le_sqrt_sum_sq Finset.univ LgVec (fun i ↦ lamStar i)
          have hnorm_lam : Real.sqrt (∑ i : Fin m, lamStar i ^ 2) = ‖lamStar‖ := by
            rw [EuclideanSpace.norm_eq]
            refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
            simp [Real.norm_eq_abs]
          rw [← lgParam_def, hnorm_lam] at hcs
          exact mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
  have htri := (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  linarith

/-- **Repaired equation (38)**: bound on `‖∇_x U_ρ(x, λ) - ∇_x U_ρ(x*, λ)‖` at a feasible `x*`
along any point with `0 ≤ λ` and `‖λ - λ*‖ ≤ √C * d₀`:
`‖∇_x U_ρ(x, λ) - ∇_x U_ρ(x*, λ)‖ ≤ theta1Tilde ρ B_g L_g ‖λ*‖ C d₀ * ‖x - x*‖`. -/
theorem norm_augPenalty_grad_primal_same_dual_le
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ C d₀ : ℝ} (hρ : 0 < ρ) {LgVec BgVec : Fin m → ℝ}
    (hgLip : ∀ i : Fin m, TauCeti.HasLipschitzGrad (LgVec i) (g i) (∇ (g i)))
    (hgBound : ∀ i : Fin m, ∀ z : EuclideanSpace ℝ (Fin n), ‖∇ (g i) z‖ ≤ BgVec i)
    {x xStar : EuclideanSpace ℝ (Fin n)} (hfeas : IsFeasible g xStar)
    {lam lamStar : EuclideanSpace ℝ (Fin m)}
    (hlam : ∀ i : Fin m, 0 ≤ lam i) (hlam_bound : ‖lam - lamStar‖ ≤ Real.sqrt C * d₀) :
    ‖∇ (fun y ↦ augPenalty g ρ y lam) x - ∇ (fun y ↦ augPenalty g ρ y lam) xStar‖ ≤
      theta1Tilde ρ (bgParam BgVec) (lgParam LgVec) ‖lamStar‖ C d₀ * ‖x - xStar‖ := by
  have hgDiff : ∀ i : Fin m, ∀ z, DifferentiableAt ℝ (g i) z := fun i z ↦
    ((hgLip i).hasFDerivAt z).differentiableAt
  rw [gradient_augPenalty_primal hρ lam (fun i ↦ hgDiff i x),
    gradient_augPenalty_primal hρ lam (fun i ↦ hgDiff i xStar)]
  have hBg_nn : ∀ i : Fin m, 0 ≤ BgVec i := fun i ↦ (norm_nonneg _).trans (hgBound i x)
  have hsplit : (∑ i : Fin m, max (ρ * g i x + lam i) 0 • ∇ (g i) x) -
        (∑ i : Fin m, max (ρ * g i xStar + lam i) 0 • ∇ (g i) xStar) =
      (∑ i : Fin m, (max (ρ * g i x + lam i) 0 - max (ρ * g i xStar + lam i) 0) • ∇ (g i) x) +
        (∑ i : Fin m, max (ρ * g i xStar + lam i) 0 • (∇ (g i) x - ∇ (g i) xStar)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_smul, smul_sub]
    abel
  rw [hsplit]
  have hterm1 : ‖∑ i : Fin m, (max (ρ * g i x + lam i) 0 - max (ρ * g i xStar + lam i) 0) •
        ∇ (g i) x‖ ≤
      ρ * bgParam BgVec ^ 2 * ‖x - xStar‖ := by
    refine (norm_sum_le _ _).trans ?_
    have hcoord : ∀ i : Fin m,
        ‖(max (ρ * g i x + lam i) 0 - max (ρ * g i xStar + lam i) 0) • ∇ (g i) x‖ ≤
          ρ * BgVec i ^ 2 * ‖x - xStar‖ := fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      set ξ := posPartSlope (ρ * g i x + lam i) (ρ * g i xStar + lam i)
      have hξ := posPartSlope_mem_Icc (ρ * g i x + lam i) (ρ * g i xStar + lam i)
      have hfac := posPart_sub_eq_posPartSlope_mul (ρ * g i x + lam i) (ρ * g i xStar + lam i)
      have hdiff : ρ * g i x + lam i - (ρ * g i xStar + lam i) = ρ * (g i x - g i xStar) := by
        ring
      have habs : |max (ρ * g i x + lam i) 0 - max (ρ * g i xStar + lam i) 0| ≤
          ρ * BgVec i * ‖x - xStar‖ := by
        rw [hfac, hdiff, abs_mul, abs_of_nonneg hξ.1, abs_mul, abs_of_nonneg hρ.le]
        have hgi := abs_g_sub_le (hgDiff i) (hgBound i) x xStar
        have h1 : ξ * (ρ * |g i x - g i xStar|) ≤ 1 * (ρ * (BgVec i * ‖x - xStar‖)) :=
          mul_le_mul hξ.2 (mul_le_mul_of_nonneg_left hgi hρ.le) (by positivity) zero_le_one
        linarith
      have hle_nn : 0 ≤ ρ * BgVec i * ‖x - xStar‖ :=
        mul_nonneg (mul_nonneg hρ.le (hBg_nn i)) (norm_nonneg _)
      calc |max (ρ * g i x + lam i) 0 - max (ρ * g i xStar + lam i) 0| * ‖∇ (g i) x‖
          ≤ (ρ * BgVec i * ‖x - xStar‖) * BgVec i :=
            mul_le_mul habs (hgBound i x) (norm_nonneg _) hle_nn
        _ = ρ * BgVec i ^ 2 * ‖x - xStar‖ := by ring
    calc ∑ i : Fin m, ‖(max (ρ * g i x + lam i) 0 - max (ρ * g i xStar + lam i) 0) •
            ∇ (g i) x‖
        ≤ ∑ i : Fin m, ρ * BgVec i ^ 2 * ‖x - xStar‖ := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = ρ * (∑ i : Fin m, BgVec i ^ 2) * ‖x - xStar‖ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = ρ * bgParam BgVec ^ 2 * ‖x - xStar‖ := by
          rw [bgParam_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hterm2 : ‖∑ i : Fin m, max (ρ * g i xStar + lam i) 0 • (∇ (g i) x - ∇ (g i) xStar)‖ ≤
      lgParam LgVec * (‖lamStar‖ + Real.sqrt C * d₀) * ‖x - xStar‖ := by
    refine (norm_sum_le _ _).trans ?_
    have hlam_norm : ‖lam‖ ≤ ‖lamStar‖ + Real.sqrt C * d₀ := by
      have h := norm_le_norm_add_norm_sub' lam lamStar
      linarith
    have hmax_le : ∀ i : Fin m, max (ρ * g i xStar + lam i) 0 ≤ lam i := fun i ↦
      max_le (by nlinarith [hfeas i]) (hlam i)
    have hcoord : ∀ i : Fin m,
        ‖max (ρ * g i xStar + lam i) 0 • (∇ (g i) x - ∇ (g i) xStar)‖ ≤
          (LgVec i * lam i) * ‖x - xStar‖ := fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ 0)]
      have hlip := (hgLip i).lipschitz x xStar
      have hlg_nn : 0 ≤ LgVec i := (hgLip i).nonneg
      calc max (ρ * g i xStar + lam i) 0 * ‖∇ (g i) x - ∇ (g i) xStar‖
          ≤ lam i * ‖∇ (g i) x - ∇ (g i) xStar‖ :=
            mul_le_mul_of_nonneg_right (hmax_le i) (norm_nonneg _)
        _ ≤ lam i * (LgVec i * ‖x - xStar‖) := mul_le_mul_of_nonneg_left hlip (hlam i)
        _ = (LgVec i * lam i) * ‖x - xStar‖ := by ring
    calc ∑ i : Fin m, ‖max (ρ * g i xStar + lam i) 0 • (∇ (g i) x - ∇ (g i) xStar)‖
        ≤ ∑ i : Fin m, (LgVec i * lam i) * ‖x - xStar‖ := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (∑ i : Fin m, LgVec i * lam i) * ‖x - xStar‖ := by rw [← Finset.sum_mul]
      _ ≤ (lgParam LgVec * ‖lam‖) * ‖x - xStar‖ := by
          have hcs := sum_mul_le_sqrt_sum_sq Finset.univ LgVec (fun i ↦ lam i)
          have hnorm_lam : Real.sqrt (∑ i : Fin m, lam i ^ 2) = ‖lam‖ := by
            rw [EuclideanSpace.norm_eq]
            refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
            simp [Real.norm_eq_abs]
          rw [← lgParam_def, hnorm_lam] at hcs
          exact mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
      _ ≤ (lgParam LgVec * (‖lamStar‖ + Real.sqrt C * d₀)) * ‖x - xStar‖ := by
          have hlg_nn : 0 ≤ lgParam LgVec := lgParam_nonneg LgVec
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_norm hlg_nn)
            (norm_nonneg _)
  have htri := (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  rw [theta1Tilde_def]
  linarith

/-- **Equation (33)**: squared dual gradient difference bound:
`‖∇_λ U_ρ(x, λ) - ∇_λ U_ρ(x*, λ*)‖^2 ≤ 2 * B_g^2 * ‖x - x*‖^2 + (2 / ρ^2) * ‖λ - λ*‖^2`. -/
theorem norm_augPenalty_grad_dual_sq_le
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) {BgVec : Fin m → ℝ}
    (hgDiff : ∀ i : Fin m, ∀ z : EuclideanSpace ℝ (Fin n), DifferentiableAt ℝ (g i) z)
    (hgBound : ∀ i : Fin m, ∀ z : EuclideanSpace ℝ (Fin n), ‖∇ (g i) z‖ ≤ BgVec i)
    (x xStar : EuclideanSpace ℝ (Fin n)) (lam lamStar : EuclideanSpace ℝ (Fin m)) :
    ‖∇ (fun l ↦ augPenalty g ρ x l) lam - ∇ (fun l ↦ augPenalty g ρ xStar l) lamStar‖ ^ 2 ≤
      2 * bgParam BgVec ^ 2 * ‖x - xStar‖ ^ 2 + (2 / ρ ^ 2) * ‖lam - lamStar‖ ^ 2 := by
  have hdiff : ∇ (fun l ↦ augPenalty g ρ x l) lam - ∇ (fun l ↦ augPenalty g ρ xStar l) lamStar =
      ∑ i : Fin m,
        (posPartSlope (ρ * g i x + lam i) (ρ * g i xStar + lamStar i) * (g i x - g i xStar) +
          (posPartSlope (ρ * g i x + lam i) (ρ * g i xStar + lamStar i) - 1) / ρ *
            (lam i - lamStar i)) • EuclideanSpace.single i (1 : ℝ) := by
    rw [gradient_augPenalty_dual g hρ x lam, gradient_augPenalty_dual g hρ xStar lamStar,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul]
    congr 1
    have hfac := posPart_sub_eq_posPartSlope_mul (ρ * g i x + lam i) (ρ * g i xStar + lamStar i)
    field_simp [hρ.ne']
    linarith
  rw [hdiff, EuclideanSpace.norm_sq_eq]
  have hterm : ∀ i : Fin m,
      ‖(∑ j : Fin m,
          (posPartSlope (ρ * g j x + lam j) (ρ * g j xStar + lamStar j) * (g j x - g j xStar) +
            (posPartSlope (ρ * g j x + lam j) (ρ * g j xStar + lamStar j) - 1) / ρ *
              (lam j - lamStar j)) • EuclideanSpace.single j (1 : ℝ)) i‖ ^ 2 ≤
        2 * (BgVec i ^ 2 * ‖x - xStar‖ ^ 2) + 2 * ((lam i - lamStar i) ^ 2 / ρ ^ 2) := by
    intro i
    have hcoord_eq : (∑ j : Fin m,
          (posPartSlope (ρ * g j x + lam j) (ρ * g j xStar + lamStar j) * (g j x - g j xStar) +
            (posPartSlope (ρ * g j x + lam j) (ρ * g j xStar + lamStar j) - 1) / ρ *
              (lam j - lamStar j)) • EuclideanSpace.single j (1 : ℝ)) i =
        posPartSlope (ρ * g i x + lam i) (ρ * g i xStar + lamStar i) * (g i x - g i xStar) +
          (posPartSlope (ρ * g i x + lam i) (ρ * g i xStar + lamStar i) - 1) / ρ *
            (lam i - lamStar i) := by
      simp [Pi.single_apply]
    rw [hcoord_eq, Real.norm_eq_abs, sq_abs]
    set ξ := posPartSlope (ρ * g i x + lam i) (ρ * g i xStar + lamStar i)
    have hξ := posPartSlope_mem_Icc (ρ * g i x + lam i) (ρ * g i xStar + lamStar i)
    have h2 : (ξ * (g i x - g i xStar) + (ξ - 1) / ρ * (lam i - lamStar i)) ^ 2 ≤
        2 * (ξ * (g i x - g i xStar)) ^ 2 + 2 * ((ξ - 1) / ρ * (lam i - lamStar i)) ^ 2 := by
      nlinarith [sq_nonneg (ξ * (g i x - g i xStar) - (ξ - 1) / ρ * (lam i - lamStar i))]
    have ha : (ξ * (g i x - g i xStar)) ^ 2 ≤ BgVec i ^ 2 * ‖x - xStar‖ ^ 2 := by
      have hgi := abs_g_sub_le (hgDiff i) (hgBound i) x xStar
      have hξ_abs : |ξ| ≤ 1 := abs_le.mpr ⟨by linarith [hξ.1], hξ.2⟩
      have hmul : |ξ * (g i x - g i xStar)| ≤ BgVec i * ‖x - xStar‖ := by
        rw [abs_mul]
        calc |ξ| * |g i x - g i xStar| ≤ 1 * (BgVec i * ‖x - xStar‖) :=
              mul_le_mul hξ_abs hgi (abs_nonneg _) zero_le_one
          _ = BgVec i * ‖x - xStar‖ := one_mul _
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hmul 2
      simpa [sq_abs, mul_pow] using hsq
    have hb : ((ξ - 1) / ρ * (lam i - lamStar i)) ^ 2 ≤ (lam i - lamStar i) ^ 2 / ρ ^ 2 := by
      have hξ1 : |ξ - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      have hsq1 : (ξ - 1) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hξ1 2
      have hrew : ((ξ - 1) / ρ * (lam i - lamStar i)) ^ 2 =
          (ξ - 1) ^ 2 * ((lam i - lamStar i) ^ 2 / ρ ^ 2) := by ring
      rw [hrew]
      nlinarith [div_nonneg (sq_nonneg (lam i - lamStar i)) (sq_nonneg ρ)]
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.sum_div] at hsum
  have hBg2 : ∑ i : Fin m, BgVec i ^ 2 = bgParam BgVec ^ 2 := by
    rw [bgParam_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hlam2 : ∑ i : Fin m, (lam i - lamStar i) ^ 2 = ‖lam - lamStar‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hBg2, hlam2] at hsum
  have hrw : 2 * (‖lam - lamStar‖ ^ 2 / ρ ^ 2) = 2 / ρ ^ 2 * ‖lam - lamStar‖ ^ 2 := by ring
  linarith

/-- Dual gradient of `augPenalty` vanishes at every KKT point `(x*, λ*)`. -/
theorem gradient_augPenalty_dual_eq_zero_of_isKKT
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hkkt : IsKKT f g xStar lamStar) :
    ∇ (fun l ↦ augPenalty g ρ xStar l) lamStar = 0 := by
  rw [gradient_augPenalty_dual g hρ xStar lamStar]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hmax : max (ρ * g i xStar + lamStar i) 0 = lamStar i := by
    rcases eq_or_lt_of_le (hkkt.2.1 i) with hl0 | hlpos
    · rw [← hl0, add_zero]
      exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hρ.le (hkkt.1 i))
    · have hg0 : g i xStar = 0 := (mul_eq_zero.mp (hkkt.2.2.1 i)).resolve_left hlpos.ne'
      rw [hg0, mul_zero, zero_add]
      exact max_eq_left (hkkt.2.1 i)
  rw [hmax, sub_self, zero_div, zero_smul]

end GradientBounds

/-! ### 3. Dual Linearization `ξ_{i,λ}`, `ξ̃_{i,k}`, and Qu–Li Matrix Inequality -/

section DampingAndQuLi

variable {n m : ℕ}

/-- Coordinatewise dual linearization slope `ξ_{i,λ}` from (39): equal to `1` for `i ∈ activeSet`
and `posPartSlope (ρ * g_i(x*) + λ_i) (ρ * g_i(x*) + λ_i*)` otherwise. -/
def xiLamCoord (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (lam lamStar : EuclideanSpace ℝ (Fin m))
    (i : Fin m) : ℝ := by
  classical
  exact if i ∈ activeSet g xStar then 1
  else posPartSlope (ρ * g i xStar + lam i) (ρ * g i xStar + lamStar i)

/-- Definitional unfolding of `Papers.arxiv_2011_08569.xiLamCoord`. -/
theorem xiLamCoord_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (lam lamStar : EuclideanSpace ℝ (Fin m))
    (i : Fin m) :
    xiLamCoord g ρ xStar lam lamStar i =
      @ite ℝ (i ∈ activeSet g xStar) (Classical.propDecidable _) 1
        (posPartSlope (ρ * g i xStar + lam i) (ρ * g i xStar + lamStar i)) := by
  classical
  rfl

theorem xiLamCoord_mem_Icc (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (lam lamStar : EuclideanSpace ℝ (Fin m))
    (i : Fin m) : xiLamCoord g ρ xStar lam lamStar i ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [xiLamCoord]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact posPartSlope_mem_Icc _ _

@[simp] theorem xiLamCoord_of_mem_activeSet {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (ρ : ℝ)
    {xStar : EuclideanSpace ℝ (Fin n)} (lam lamStar : EuclideanSpace ℝ (Fin m))
    {i : Fin m} (hi : i ∈ activeSet g xStar) :
    xiLamCoord g ρ xStar lam lamStar i = 1 := by
  classical
  rw [xiLamCoord, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

/-- Exact representation of `∇_x U_ρ(x*, λ) - ∇_x U_ρ(x*, λ*) = ∑ i, ξ_{i,λ} (λ_i - λ_i*) ∇ g_i(x*)`
from (40) when `λ ≥ 0` and `(x*, λ*)` is KKT. -/
theorem grad_augPenalty_primal_dual_diff_eq
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hgDiff : ∀ i : Fin m, DifferentiableAt ℝ (g i) xStar)
    {lam lamStar : EuclideanSpace ℝ (Fin m)} (hkkt : IsKKT f g xStar lamStar)
    (hlam : ∀ i : Fin m, 0 ≤ lam i) :
    ∇ (fun y ↦ augPenalty g ρ y lam) xStar -
        ∇ (fun y ↦ augPenalty g ρ y lamStar) xStar =
      ∑ i : Fin m, (xiLamCoord g ρ xStar lam lamStar i * (lam i - lamStar i)) •
        ∇ (g i) xStar := by
  rw [gradient_augPenalty_primal hρ lam hgDiff, gradient_augPenalty_primal hρ lamStar hgDiff,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sub_smul]
  congr 1
  classical
  rw [xiLamCoord]
  split_ifs with hi
  · have hg0 : g i xStar = 0 := hi
    rw [hg0, mul_zero, zero_add, zero_add, max_eq_left (hlam i), max_eq_left (hkkt.2.1 i),
      one_mul]
  · have hfac := posPart_sub_eq_posPartSlope_mul (ρ * g i xStar + lam i)
      (ρ * g i xStar + lamStar i)
    have hdiff : ρ * g i xStar + lam i - (ρ * g i xStar + lamStar i) = lam i - lamStar i := by
      ring
    rwa [hdiff] at hfac

/-- Inactive-constraint quadratic damping slope `ξ̃_{i,k}` adapted from (43): `1` for
`i ∈ activeSet g x*`, `max (ρ * g_i(x*) / λ_i + 1) 0 ^ 2` for `i ∉ activeSet g x*` with
`λ_i ≠ 0`, and `0` when `i ∉ activeSet g x*` and `λ_i = 0`. -/
def tildeXiCoord (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) (i : Fin m) : ℝ := by
  classical
  exact if i ∈ activeSet g xStar then 1
  else if lam i = 0 then 0
  else max (ρ * g i xStar / lam i + 1) 0 ^ 2

/-- Definitional unfolding of `Papers.arxiv_2011_08569.tildeXiCoord`. -/
theorem tildeXiCoord_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    tildeXiCoord g ρ xStar lam i =
      @ite ℝ (i ∈ activeSet g xStar) (Classical.propDecidable _) 1
        (@ite ℝ (lam i = 0) (Classical.propDecidable _) 0
          (max (ρ * g i xStar / lam i + 1) 0 ^ 2)) := by
  classical
  rfl

theorem tildeXiCoord_mem_Icc (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hfeas : IsFeasible g xStar)
    {lam : EuclideanSpace ℝ (Fin m)} (hlam : ∀ i : Fin m, 0 ≤ lam i) (i : Fin m) :
    tildeXiCoord g ρ xStar lam i ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [tildeXiCoord]
  split_ifs with hi h0
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨sq_nonneg _, ?_⟩
    have hlpos : 0 < lam i := lt_of_le_of_ne (hlam i) (Ne.symm h0)
    have hgi : g i xStar ≤ 0 := hfeas i
    have hfrac : ρ * g i xStar / lam i ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hρ.le hgi) hlpos.le
    have hmax_le : max (ρ * g i xStar / lam i + 1) 0 ≤ 1 := max_le (by linarith) zero_le_one
    nlinarith [le_max_right (ρ * g i xStar / lam i + 1) 0]

@[simp] theorem tildeXiCoord_of_mem_activeSet (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    {xStar : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    {i : Fin m} (hi : i ∈ activeSet g xStar) :
    tildeXiCoord g ρ xStar lam i = 1 := by
  classical
  rw [tildeXiCoord, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

/-- On inactive constraints `i ∉ activeSet g x*`, `tildeXiCoord ≤ xiLamCoord` when `0 ≤ λ_i`
and `(x*, λ*)` is KKT. -/
theorem tildeXiCoord_le_xiLamCoord_of_not_mem_activeSet
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) {xStar : EuclideanSpace ℝ (Fin n)} {lam lamStar : EuclideanSpace ℝ (Fin m)}
    (hkkt : IsKKT f g xStar lamStar) (hlam : ∀ i : Fin m, 0 ≤ lam i)
    {i : Fin m} (hi : i ∉ activeSet g xStar) :
    tildeXiCoord g ρ xStar lam i ≤ xiLamCoord g ρ xStar lam lamStar i := by
  classical
  have hlstar0 : lamStar i = 0 := (mul_eq_zero.mp (hkkt.2.2.1 i)).resolve_right hi
  have hgneg : g i xStar < 0 := lt_of_le_of_ne (hkkt.1 i) hi
  rw [tildeXiCoord, xiLamCoord, ite_eq_right_iff.mpr fun h ↦ absurd h hi,
    ite_eq_right_iff.mpr fun h ↦ absurd h hi]
  split_ifs with h0
  · exact (posPartSlope_mem_Icc _ _).1
  · have hlpos : 0 < lam i := lt_of_le_of_ne (hlam i) (Ne.symm h0)
    have hy : ρ * g i xStar + lam i ≠ ρ * g i xStar + lamStar i := by
      rw [hlstar0, add_zero]
      linarith
    have hystar : max (ρ * g i xStar + lamStar i) 0 = 0 := by
      rw [hlstar0, add_zero]
      exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hρ.le hgneg.le)
    rw [posPartSlope_def, ite_eq_right_iff.mpr fun h ↦ absurd h hy, hystar, sub_zero, hlstar0,
      add_zero]
    have hden : ρ * g i xStar + lam i - ρ * g i xStar = lam i := by ring
    rw [hden]
    have hquot : max (ρ * g i xStar + lam i) 0 / lam i =
        max (ρ * g i xStar / lam i + 1) 0 := by
      have hm : max (ρ * g i xStar + lam i) 0 =
          max (ρ * g i xStar / lam i + 1) 0 * lam i := by
        rw [max_mul_of_nonneg _ _ hlpos.le, zero_mul, add_mul, div_mul_cancel₀ _ hlpos.ne',
          one_mul]
      rw [hm, mul_div_cancel_right₀ _ hlpos.ne']
    rw [hquot]
    have hnn : 0 ≤ max (ρ * g i xStar / lam i + 1) 0 := le_max_right _ 0
    have hle1 : max (ρ * g i xStar / lam i + 1) 0 ≤ 1 := by
      refine max_le ?_ zero_le_one
      have : ρ * g i xStar / lam i ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hρ.le hgneg.le) hlpos.le
      linarith
    nlinarith

/-- On inactive constraints `i ∉ activeSet g x*`, if `0 ≤ λ` and `‖λ - λ*‖ ≤ √C * d₀`, then
`tildeXiCoord g ρ x* λ i ≤ piStarVal g x* ρ C d₀`. -/
theorem tildeXiCoord_le_piStarVal
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ C d₀ : ℝ} (hρ : 0 < ρ) {xStar : EuclideanSpace ℝ (Fin n)}
    {lam lamStar : EuclideanSpace ℝ (Fin m)} (hkkt : IsKKT f g xStar lamStar)
    (hlam : ∀ i : Fin m, 0 ≤ lam i) (hbound : ‖lam - lamStar‖ ≤ Real.sqrt C * d₀)
    {i : Fin m} (hi : i ∉ activeSet g xStar) :
    tildeXiCoord g ρ xStar lam i ≤ piStarVal g xStar ρ C d₀ := by
  classical
  rw [tildeXiCoord, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
  split_ifs with h0
  · exact piStarVal_nonneg g xStar ρ C d₀
  · have hlpos : 0 < lam i := lt_of_le_of_ne (hlam i) (Ne.symm h0)
    have hlstar0 : lamStar i = 0 := (mul_eq_zero.mp (hkkt.2.2.1 i)).resolve_right hi
    have hcoord_le : lam i ≤ Real.sqrt C * d₀ := by
      have h1 : |lam i - lamStar i| ≤ ‖lam - lamStar‖ := by
        have hsq1 : (lam i - lamStar i) ^ 2 ≤ ∑ k : Fin m, (lam k - lamStar k) ^ 2 :=
          Finset.single_le_sum (f := fun k : Fin m ↦ (lam k - lamStar k) ^ 2)
            (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
        have hsq2 : ∑ k : Fin m, (lam k - lamStar k) ^ 2 = ‖lam - lamStar‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [Real.norm_eq_abs, sq_abs]
        have hle2 : |lam i - lamStar i| ^ 2 ≤ ‖lam - lamStar‖ ^ 2 := by
          simpa [sq_abs] using hsq1.trans_eq hsq2
        exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hle2
      have h2 : |lam i - lamStar i| = lam i := by
        rw [hlstar0, sub_zero, abs_of_nonneg hlpos.le]
      linarith
    exact posPart_div_sq_le_piStarVal hρ hlpos hcoord_le hi (hkkt.1 i)

/-- **Equation (44)**: exact quadratic expansion
`U_ρ(x*, λ) - U_ρ(x*, λ*) = (1 / (2 * ρ)) * ∑ i, (tildeXiCoord g ρ x* λ i - 1) * (λ_i - λ_i*)^2`
when `λ ≥ 0` and `(x*, λ*)` is KKT. -/
theorem augPenalty_dual_diff_eq
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) {xStar : EuclideanSpace ℝ (Fin n)}
    {lam lamStar : EuclideanSpace ℝ (Fin m)} (hkkt : IsKKT f g xStar lamStar)
    (hlam : ∀ i : Fin m, 0 ≤ lam i) :
    augPenalty g ρ xStar lam - augPenalty g ρ xStar lamStar =
      1 / (2 * ρ) * ∑ i : Fin m, (tildeXiCoord g ρ xStar lam i - 1) * (lam i - lamStar i) ^ 2 := by
  rw [augPenalty_apply, augPenalty_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  classical
  by_cases hi : i ∈ activeSet g xStar
  · have hg0 : g i xStar = 0 := hi
    rw [tildeXiCoord_of_mem_activeSet g ρ lam hi, hg0, mul_zero, zero_add, zero_add,
      max_eq_left (hlam i), max_eq_left (hkkt.2.1 i), sub_self, sub_self]
    ring
  · have hlstar0 : lamStar i = 0 := (mul_eq_zero.mp (hkkt.2.2.1 i)).resolve_right hi
    have hmax_star : max (ρ * g i xStar + lamStar i) 0 = 0 := by
      rw [hlstar0, add_zero]
      exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hρ.le (hkkt.1 i))
    rw [hmax_star, hlstar0, zero_pow two_ne_zero, sub_zero, zero_div, sub_zero, sub_zero]
    rw [tildeXiCoord, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    split_ifs with h0
    · rw [h0]
      simp [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hρ.le (hkkt.1 i))]
    · have hlpos : 0 < lam i := lt_of_le_of_ne (hlam i) (Ne.symm h0)
      have hm : max (ρ * g i xStar + lam i) 0 =
          max (ρ * g i xStar / lam i + 1) 0 * lam i := by
        rw [max_mul_of_nonneg _ _ hlpos.le, zero_mul, add_mul, div_mul_cancel₀ _ hlpos.ne',
          one_mul]
      rw [hm, mul_pow]
      ring

/-- **Repaired Qu–Li matrix inequality (proof line 656)**: for any matrix `M : Matrix p n ℝ`
with `‖M‖ ≤ B_g`, any vector `w : EuclideanSpace ℝ p`, and any diagonal weights `d i ∈ [0, 1]`,
`0 ≤ B_g^2 * ∑ i, (1 - d i) * w i ^ 2 + 2 * ∑ i, d i * w i * (M * Mᵀ *ᵥ w) i`.
This uses the exact identity `2 * ⟪u, u + v⟫ = ‖u‖^2 + ‖u + v‖^2 - ‖v‖^2` with
`u = Mᵀ (d • w)` and `v = Mᵀ ((1 - d) • w)`. -/
theorem quLi_diag_gram_nonneg {p : Type*} [Fintype p]
    (M : Matrix p (Fin n) ℝ) {Bg : ℝ} (hM : ‖M‖ ≤ Bg)
    (d : p → ℝ) (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) (w : EuclideanSpace ℝ p) :
    0 ≤ Bg ^ 2 * (∑ i : p, (1 - d i) * w i ^ 2) +
      2 * (∑ i : p, d i * w i * ((M * Mᵀ) *ᵥ w.ofLp) i) := by
  classical
  let dw : EuclideanSpace ℝ p := WithLp.toLp 2 (fun i ↦ d i * w i)
  let idw : EuclideanSpace ℝ p := WithLp.toLp 2 (fun i ↦ (1 - d i) * w i)
  have hsum_w : dw + idw = w := by
    ext i; simp [dw, idw]; ring
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Mᵀ *ᵥ dw.ofLp)
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Mᵀ *ᵥ idw.ofLp)
  have huv : u + v = WithLp.toLp 2 (Mᵀ *ᵥ w.ofLp) := by
    ext j
    change (Mᵀ *ᵥ dw.ofLp) j + (Mᵀ *ᵥ idw.ofLp) j = (Mᵀ *ᵥ w.ofLp) j
    have hadd : (Mᵀ *ᵥ (dw.ofLp + idw.ofLp)) j = (Mᵀ *ᵥ w.ofLp) j := by
      have : dw.ofLp + idw.ofLp = w.ofLp := congrArg WithLp.ofLp hsum_w
      rw [this]
    simpa only [mulVec_add, Pi.add_apply] using hadd
  have hgram : ∑ i : p, d i * w i * ((M * Mᵀ) *ᵥ w.ofLp) i = ⟪u, u + v⟫_ℝ := by
    rw [huv, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hlhs : ∑ i : p, d i * w i * ((M * Mᵀ) *ᵥ w.ofLp) i =
        dw.ofLp ⬝ᵥ ((M * Mᵀ) *ᵥ w.ofLp) := rfl
    have heq : dw.ofLp ⬝ᵥ ((M * Mᵀ) *ᵥ w.ofLp) = (Mᵀ *ᵥ dw.ofLp) ⬝ᵥ (Mᵀ *ᵥ w.ofLp) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose M dw.ofLp]
    exact hlhs.trans heq
  have hident : 2 * ⟪u, u + v⟫_ℝ = ‖u‖ ^ 2 + ‖u + v‖ ^ 2 - ‖v‖ ^ 2 := by
    rw [inner_add_right, real_inner_self_eq_norm_sq]
    have hnorm : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_add_sq_real u v
    linarith
  have hv_norm : ‖v‖ ^ 2 ≤ Bg ^ 2 * ‖idw‖ ^ 2 := by
    have hT : ‖Mᵀ‖ ≤ Bg := by
      have hnorm_t : ‖Mᵀ‖ = ‖M‖ := by
        rw [← conjTranspose_eq_transpose_of_trivial]
        exact Matrix.l2_opNorm_conjTranspose M
      rwa [hnorm_t]
    have hmv : ‖(WithLp.toLp 2 (Mᵀ *ᵥ idw.ofLp) : EuclideanSpace ℝ (Fin n))‖ ≤ ‖Mᵀ‖ * ‖idw‖ :=
      Matrix.l2_opNorm_mulVec Mᵀ idw
    have h1 : ‖v‖ ≤ Bg * ‖idw‖ :=
      hmv.trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
    have h2 := pow_le_pow_left₀ (norm_nonneg v) h1 2
    simpa only [mul_pow] using h2
  have hidw_sq : ‖idw‖ ^ 2 ≤ ∑ i : p, (1 - d i) * w i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdi := hd i
    have h1d : (1 - d i) ^ 2 ≤ 1 - d i := by nlinarith [hdi.1, hdi.2]
    have hrew : ‖idw i‖ ^ 2 = (1 - d i) ^ 2 * w i ^ 2 := by
      simp [idw, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hrew]
    exact mul_le_mul_of_nonneg_right h1d (sq_nonneg _)
  have hBg_nn : 0 ≤ Bg ^ 2 := sq_nonneg _
  nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖u + v‖]

end DampingAndQuLi

end Papers.arxiv_2011_08569

end
