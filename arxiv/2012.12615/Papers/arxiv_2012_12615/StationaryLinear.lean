module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Cockayne, Ilse C. F. Ipsen, Chris J.
   Oates, Tim W. Reid, "Probabilistic Iterative Methods for Linear Systems", arXiv:2012.12615
   (v1), https://arxiv.org/abs/2012.12615v1. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2012_12615.IterativeMethods
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Linear Stationary, Non-Stationary, and Higher-Degree Probabilistic Iterative Methods

Formalizes Sections 3.1, 3.3.1, and 3.3.2 of Cockayne, Ipsen, Oates, and Reid (arXiv:2012.12615v1)
under standard Lean axioms:

* **Section 3.1 (, `main_text.tex:298–350`)**:
  `stationaryAffineMap` ($P(v) = G v + f$), `stationaryIterate_eq_pow_add_geomSum` (repairing
  `main_text.tex:305`), `IsFixedPointConsistent`, `probabilisticIterate_stationary`,
  `richardsonStep_toLp_eq_stationaryAffineMap`, `jacobiStep_eq_stationaryAffineMap`, contraction
  convergence, Gaussian affine pushforwards
  (`posSemidef_mul_mul_transpose`, `multivariateGaussian_map_toEuclideanLin_add`,
  `multivariateGaussian_map_toEuclideanLin`, `multivariateGaussian_map_affine`),
  `gaussian_stationary_iterative`, and covariance
  norm bounds.
* **Section 3.3.1 (, `main_text.tex:514–535`)**: `nonStationaryIterate`,
  `nonStationaryGHat`, `nonStationaryFHat_eq_sum` via `nonStationaryProdRange` (repairing
  `main_text.tex:524–527`), Gaussian pushforward, error propagation, convergence equivalence
  with $\hat{G}_m \to 0$, and atomic-mass concentration onto $\delta_x$.
* **Section 3.3.2 (, `main_text.tex:536–579`)**: `secondDegreeStep`,
  `secondDegreeIterate`, `secondDegreeAugG`, `secondDegreeAugK`, `isUnit_secondDegreeAugG_iff`,
  $m$-step companion equivalence, and $\rho(\tilde{G}) < 1$ convergence equivalence.
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp Filter
open scoped RealInnerProductSpace Topology BigOperators

namespace Papers.arxiv_2012_12615

/-! ### Linear and Stationary First-Degree Iterative Methods -/

section Stationary

section GenericIndex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Affine step map $P(v) = G v + f$ of a linear stationary first-degree iterative method. -/
noncomputable def stationaryAffineMap (G : Matrix ι ι ℝ)
    (f v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := toEuclideanCLM (𝕜 := ℝ) G v + f

/-- Definitional unfolding of `stationaryAffineMap`. -/
theorem stationaryAffineMap_def (G : Matrix ι ι ℝ) (f v : EuclideanSpace ℝ ι) :
    stationaryAffineMap G f v = toEuclideanCLM (𝕜 := ℝ) G v + f := by rfl

@[simp] theorem stationaryAffineMap_ofLp (G : Matrix ι ι ℝ)
    (f v : EuclideanSpace ℝ ι) :
    (stationaryAffineMap G f v).ofLp = G *ᵥ v.ofLp + f.ofLp := by rfl

@[fun_prop] theorem measurable_stationaryAffineMap (G : Matrix ι ι ℝ)
    (f : EuclideanSpace ℝ ι) : Measurable (stationaryAffineMap G f) := by
  have h : stationaryAffineMap G f = fun v ↦ toEuclideanCLM (𝕜 := ℝ) G v + f := rfl
  rw [h]; fun_prop

/-- Lifting a stationary affine map via `probabilisticIterate` coincides with pushing forward
$\mu_0$ under `stationaryAffineMap G f` iterated $m$ times. -/
theorem probabilisticIterate_stationary (G : Matrix ι ι ℝ)
    (f : EuclideanSpace ℝ ι) (m : ℕ) (μ₀ : Measure (EuclideanSpace ℝ ι)) :
    probabilisticIterate (fun _ ↦ stationaryAffineMap G f) m μ₀ =
      μ₀.map (stationaryAffineMap G f)^[m] := by
  rw [probabilisticIterate_eq_map_firstDegreeCumul m
    (fun _ _ ↦ measurable_stationaryAffineMap G f) μ₀]
  congr 1; funext x₀; exact firstDegreeCumul_const (stationaryAffineMap G f) m x₀

/-- The $m$-th iterate $x_m = P^m(x_0)$ of a linear stationary first-degree iterative method. -/
noncomputable def stationaryIterate (G : Matrix ι ι ℝ)
    (f x₀ : EuclideanSpace ℝ ι) (m : ℕ) : EuclideanSpace ℝ ι :=
  (stationaryAffineMap G f)^[m] x₀

/-- Definitional unfolding of `stationaryIterate`. -/
theorem stationaryIterate_def (G : Matrix ι ι ℝ)
    (f x₀ : EuclideanSpace ℝ ι) (m : ℕ) :
    stationaryIterate G f x₀ m = (stationaryAffineMap G f)^[m] x₀ := by rfl

@[simp] theorem stationaryIterate_zero (G : Matrix ι ι ℝ)
    (f x₀ : EuclideanSpace ℝ ι) : stationaryIterate G f x₀ 0 = x₀ := by rfl

@[simp] theorem stationaryIterate_succ (G : Matrix ι ι ℝ)
    (f x₀ : EuclideanSpace ℝ ι) (m : ℕ) :
    stationaryIterate G f x₀ (m + 1) =
      toEuclideanCLM (𝕜 := ℝ) G (stationaryIterate G f x₀ m) + f := by
  rw [stationaryIterate_def, Function.iterate_succ_apply', ← stationaryIterate_def,
    stationaryAffineMap_def]

/-- Closed-form geometric-series expansion $P^m(x_0) = G^m x_0 + \sum_{i=0}^{m-1} G^i f$. -/
theorem stationaryIterate_eq_pow_add_geomSum (G : Matrix ι ι ℝ)
    (f x₀ : EuclideanSpace ℝ ι) (m : ℕ) :
    stationaryIterate G f x₀ m = toEuclideanCLM (𝕜 := ℝ) (G ^ m) x₀ +
      ∑ i ∈ Finset.range m, toEuclideanCLM (𝕜 := ℝ) (G ^ i) f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [stationaryIterate_succ, ih, map_add, map_sum]
    have hpow_x₀ : toEuclideanCLM (𝕜 := ℝ) G (toEuclideanCLM (𝕜 := ℝ) (G ^ m) x₀) =
        toEuclideanCLM (𝕜 := ℝ) (G ^ (m + 1)) x₀ := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, ← pow_succ']
    have hpow_f :
        (∑ i ∈ Finset.range m, toEuclideanCLM (𝕜 := ℝ) G (toEuclideanCLM (𝕜 := ℝ) (G ^ i) f)) + f =
          ∑ i ∈ Finset.range (m + 1), toEuclideanCLM (𝕜 := ℝ) (G ^ i) f := by
      rw [Finset.sum_range_succ']; simp only [pow_zero, map_one, one_apply_eq_self]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, ← pow_succ']
    rw [hpow_x₀, add_assoc, hpow_f]

/-- Fixed-point consistency relation $f = (I - G) x$ ensuring $P(x) = x$. -/
def IsFixedPointConsistent (G : Matrix ι ι ℝ) (f x : EuclideanSpace ℝ ι) : Prop :=
  f = toEuclideanCLM (𝕜 := ℝ) (1 - G) x

@[simp] theorem isFixedPointConsistent_iff (G : Matrix ι ι ℝ)
    (f x : EuclideanSpace ℝ ι) :
    IsFixedPointConsistent G f x ↔ f = toEuclideanCLM (𝕜 := ℝ) (1 - G) x := Iff.rfl

/-- Consistency $f = (I - G) x$ is equivalent to $f = x - G x$. -/
theorem isFixedPointConsistent_iff_eq_sub (G : Matrix ι ι ℝ)
    (f x : EuclideanSpace ℝ ι) :
    IsFixedPointConsistent G f x ↔ f = x - toEuclideanCLM (𝕜 := ℝ) G x := by
  rw [isFixedPointConsistent_iff, map_sub, map_one, sub_apply, one_apply_eq_self]

/-- Rewrite $f = x - G x$ from `IsFixedPointConsistent G f x`. -/
theorem IsFixedPointConsistent.eq_sub {G : Matrix ι ι ℝ}
    {f x : EuclideanSpace ℝ ι} (h : IsFixedPointConsistent G f x) :
    f = x - toEuclideanCLM (𝕜 := ℝ) G x := (isFixedPointConsistent_iff_eq_sub G f x).mp h

/-- $x$ is a fixed point of `stationaryAffineMap G f` iff `IsFixedPointConsistent G f x` holds. -/
theorem stationaryAffineMap_fixed_iff_isFixedPointConsistent (G : Matrix ι ι ℝ)
    (f x : EuclideanSpace ℝ ι) :
    stationaryAffineMap G f x = x ↔ IsFixedPointConsistent G f x := by
  rw [stationaryAffineMap_def, isFixedPointConsistent_iff_eq_sub, add_comm, ← eq_sub_iff_add_eq]

/-- If $A$ is nonsingular, $A x = b$, and $f = (I - G) A^{-1} b$, then
`IsFixedPointConsistent G f x` holds. -/
theorem isFixedPointConsistent_of_inv {A G : Matrix ι ι ℝ}
    {b f x : EuclideanSpace ℝ ι} (hA : IsUnit A)
    (hAx : toEuclideanCLM (𝕜 := ℝ) A x = b)
    (hf : f = toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹) b) :
    IsFixedPointConsistent G f x := by
  have hAdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [isFixedPointConsistent_iff, hf, ← hAx, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def, ← map_mul, mul_assoc, Matrix.nonsing_inv_mul _ hAdet, mul_one]

/-- For any $A$, $G$, and $b$, $f = (I - G) A^{-1} b$ is fixed-point consistent with
$x = A^{-1} b$. -/
theorem isFixedPointConsistent_inv_mulVec (A G : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) :
    IsFixedPointConsistent G (toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹) b)
      (toEuclideanCLM (𝕜 := ℝ) A⁻¹ b) := by
  rw [isFixedPointConsistent_iff, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def, ← map_mul]

/-- One-step error recurrence $x - x_{m+1} = G (x - x_m)$ under fixed-point consistency. -/
theorem stationaryIterate_error_succ {G : Matrix ι ι ℝ}
    {f x : EuclideanSpace ℝ ι} (hfp : IsFixedPointConsistent G f x)
    (x₀ : EuclideanSpace ℝ ι) (m : ℕ) :
    x - stationaryIterate G f x₀ (m + 1) =
      toEuclideanCLM (𝕜 := ℝ) G (x - stationaryIterate G f x₀ m) := by
  rw [stationaryIterate_succ, hfp.eq_sub, map_sub]; abel

/-- Exact error formula $x - x_m = G^m (x - x_0)$ under fixed-point consistency. -/
theorem stationaryIterate_error_eq {G : Matrix ι ι ℝ}
    {f x : EuclideanSpace ℝ ι} (hfp : IsFixedPointConsistent G f x)
    (x₀ : EuclideanSpace ℝ ι) (m : ℕ) :
    x - stationaryIterate G f x₀ m = toEuclideanCLM (𝕜 := ℝ) (G ^ m) (x - x₀) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [stationaryIterate_error_succ hfp, ih, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, ← map_mul, ← pow_succ']

end GenericIndex

variable {d : ℕ}

/-- The stationary Richardson step coincides with `stationaryAffineMap`. -/
theorem richardsonStep_toLp_eq_stationaryAffineMap (ω : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (b v : EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 (A.richardsonStep ω b.ofLp v.ofLp) =
      stationaryAffineMap (richardsonG ω A) (richardsonF ω b) v := by
  rw [richardsonStep_toLp_eq_linear, stationaryAffineMap_def]

/-- Fixed-point consistency of the stationary Richardson parameters when $A x = b$. -/
theorem isFixedPointConsistent_richardson (ω : ℝ) {A : Matrix (Fin d) (Fin d) ℝ}
    {b x : EuclideanSpace ℝ (Fin d)} (hAx : toEuclideanCLM (𝕜 := ℝ) A x = b) :
    IsFixedPointConsistent (richardsonG ω A) (richardsonF ω b) x := by
  rw [← stationaryAffineMap_fixed_iff_isFixedPointConsistent,
    ← richardsonStep_toLp_eq_stationaryAffineMap]
  exact richardsonStep_toLp_fixed_of_eq ω hAx

/-- Under nonzero diagonal entries, `jacobiStep` coincides with `stationaryAffineMap` for
`dampedJacobiG 1 A` and `dampedJacobiF 1 A b`. -/
theorem jacobiStep_eq_stationaryAffineMap {A : Matrix (Fin d) (Fin d) ℝ}
    (hdiag : ∀ i, A i i ≠ 0) (b v : EuclideanSpace ℝ (Fin d)) :
    jacobiStep A b v = stationaryAffineMap (dampedJacobiG 1 A) (dampedJacobiF 1 A b) v := by
  rw [jacobiStep_eq_dampedJacobi hdiag, stationaryAffineMap_def]

/-- Fixed-point consistency of the damped Jacobi parameters when $A x = b$. -/
theorem isFixedPointConsistent_dampedJacobi (ω : ℝ) {A : Matrix (Fin d) (Fin d) ℝ}
    {b x : EuclideanSpace ℝ (Fin d)} (hAx : toEuclideanCLM (𝕜 := ℝ) A x = b) :
    IsFixedPointConsistent (dampedJacobiG ω A) (dampedJacobiF ω A b) x := by
  rw [← stationaryAffineMap_fixed_iff_isFixedPointConsistent, stationaryAffineMap_def]
  exact dampedJacobi_fixed_of_eq ω hAx

end Stationary

/-! ### Contraction Error Bound and Convergence in Normed and Euclidean Spaces -/

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In any real normed space $E$, if $G : E \to_L[\mathbb{R}] E$ and $f = x - G x$, then the
$m$-th iterate of $v \mapsto G v + f$ satisfies $x - P^m(x_0) = G^m(x - x_0)$. -/
theorem sub_affineCLM_iterate_eq (G : E →L[ℝ] E) {f x : E} (hfp : f = x - G x)
    (x₀ : E) (m : ℕ) : x - (fun v ↦ G v + f)^[m] x₀ = (G ^ m) (x - x₀) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', hfp]
    have hstep : x - (G ((fun v ↦ G v + (x - G x))^[m] x₀) + (x - G x)) =
        G (x - (fun v ↦ G v + (x - G x))^[m] x₀) := by rw [map_sub]; abel
    rw [hstep, ← hfp, ih, pow_succ', mul_apply_eq_comp]

/-- Norm error bound $\|x - P^m(x_0)\| \le \|G\|^m \|x - x_0\|$ in any real normed space $E$. -/
theorem norm_sub_affineCLM_iterate_le (G : E →L[ℝ] E) {f x : E} (hfp : f = x - G x)
    (x₀ : E) (m : ℕ) : ‖x - (fun v ↦ G v + f)^[m] x₀‖ ≤ ‖G‖ ^ m * ‖x - x₀‖ := by
  cases m with
  | zero => simp
  | succ k =>
    rw [sub_affineCLM_iterate_eq G hfp x₀ (k + 1)]
    exact (G ^ (k + 1)).le_opNorm (x - x₀) |>.trans
      (mul_le_mul_of_nonneg_right (norm_pow_le' G (Nat.succ_pos k)) (norm_nonneg _))

/-- Contraction convergence $P^m(x_0) \to x$ when $\|G\| < 1$ and $f = x - G x$. -/
theorem tendsto_affineCLM_iterate_of_norm_lt_one (G : E →L[ℝ] E) {f x : E}
    (hfp : f = x - G x) (hG : ‖G‖ < 1) (x₀ : E) :
    Tendsto (fun m ↦ (fun v ↦ G v + f)^[m] x₀) atTop (nhds x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun m ↦ ‖G‖ ^ m * ‖x - x₀‖) (fun _ ↦ norm_nonneg _)
    (fun m ↦ by rw [norm_sub_rev]; exact norm_sub_affineCLM_iterate_le G hfp x₀ m) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg G) hG).mul_const ‖x - x₀‖

section GenericConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euclidean $\ell_2$-norm error bound $\|x - x_m\| \le \|G\|_2^m \|x - x_0\|$ under
`IsFixedPointConsistent G f x`. -/
theorem norm_sub_stationaryIterate_le {G : Matrix ι ι ℝ}
    {f x : EuclideanSpace ℝ ι} (hfp : IsFixedPointConsistent G f x)
    (x₀ : EuclideanSpace ℝ ι) (m : ℕ) :
    ‖x - stationaryIterate G f x₀ m‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) G‖ ^ m * ‖x - x₀‖ :=
  stationaryIterate_def G f x₀ m ▸
    norm_sub_affineCLM_iterate_le (toEuclideanCLM (𝕜 := ℝ) G) hfp.eq_sub x₀ m

/-- Convergence $x_m \to x$ when `IsFixedPointConsistent G f x` and $\|G\|_2 < 1$. -/
theorem tendsto_stationaryIterate_of_norm_lt_one {G : Matrix ι ι ℝ}
    {f x : EuclideanSpace ℝ ι} (hfp : IsFixedPointConsistent G f x)
    (hG : ‖toEuclideanCLM (𝕜 := ℝ) G‖ < 1) (x₀ : EuclideanSpace ℝ ι) :
    Tendsto (stationaryIterate G f x₀) atTop (nhds x) :=
  (tendsto_affineCLM_iterate_of_norm_lt_one (toEuclideanCLM (𝕜 := ℝ) G) hfp.eq_sub hG x₀).congr
    fun m ↦ (stationaryIterate_def G f x₀ m).symm

/-- Convergence of a stationary linear method solving $A x = b$ when $A$ is nonsingular,
$\|G\|_2 < 1$, and $f = (I - G) A^{-1} b$. -/
theorem tendsto_stationaryIterate_of_isUnit {A G : Matrix ι ι ℝ}
    {b f x : EuclideanSpace ℝ ι} (hA : IsUnit A) (hG : ‖toEuclideanCLM (𝕜 := ℝ) G‖ < 1)
    (hAx : toEuclideanCLM (𝕜 := ℝ) A x = b) (hf : f = toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹) b)
    (x₀ : EuclideanSpace ℝ ι) : Tendsto (stationaryIterate G f x₀) atTop (nhds x) :=
  tendsto_stationaryIterate_of_norm_lt_one (isFixedPointConsistent_of_inv hA hAx hf) hG x₀

/-- Combined stationary iterative convergence (,
`main_text.tex:309–323`) for an arbitrary real normed space $E$: if $\|G\| < 1$ and $f = x - G x$,
then $P^m(x_0) \to x$ and $\|x - P^m(x_0)\| \le \|G\|^m \|x - x_0\|$ for all $x_0 \in E$. -/
theorem stationary_iterative_convergence_clm
    (G : E →L[ℝ] E) {f x : E} (hfp : f = x - G x) (hG : ‖G‖ < 1) (x₀ : E) :
    Tendsto (fun m ↦ (fun v ↦ G v + f)^[m] x₀) atTop (nhds x) ∧
      ∀ m : ℕ, ‖x - (fun v ↦ G v + f)^[m] x₀‖ ≤ ‖G‖ ^ m * ‖x - x₀‖ :=
  ⟨tendsto_affineCLM_iterate_of_norm_lt_one G hfp hG x₀,
    norm_sub_affineCLM_iterate_le G hfp x₀⟩

/-- Combined stationary iterative convergence (,
`main_text.tex:309–323`) on `EuclideanSpace ℝ ι`: under nonsingular $A$, $\|G\|_2 < 1$, and
$f = (I - G) A^{-1} b$, `stationaryIterate G f x₀` converges to $x = A^{-1} b$ and satisfies
$\|x - x_m\| \le \|G\|_2^m \|x - x_0\|$ for all $m$ and $x_0$. -/
theorem stationary_iterative_convergence {A G : Matrix ι ι ℝ}
    {b f x : EuclideanSpace ℝ ι} (hA : IsUnit A) (hG : ‖toEuclideanCLM (𝕜 := ℝ) G‖ < 1)
    (hAx : toEuclideanCLM (𝕜 := ℝ) A x = b) (hf : f = toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹) b)
    (x₀ : EuclideanSpace ℝ ι) :
    Tendsto (stationaryIterate G f x₀) atTop (nhds x) ∧
      ∀ m : ℕ, ‖x - stationaryIterate G f x₀ m‖ ≤
        ‖toEuclideanCLM (𝕜 := ℝ) G‖ ^ m * ‖x - x₀‖ :=
  ⟨tendsto_stationaryIterate_of_isUnit hA hG hAx hf x₀,
    norm_sub_stationaryIterate_le (isFixedPointConsistent_of_inv hA hAx hf) x₀⟩

end GenericConvergence

end Convergence

/-! ### Multivariate Gaussian Pushforward under Linear and Affine Transformations -/

section GaussianAffinePushforward

/-- Congruence of a positive-semidefinite matrix $S_0$ by $M$ yields $M S_0 M^\top \succeq 0$. -/
theorem posSemidef_mul_mul_transpose {ι κ : Type*} [Fintype ι] [Finite κ] {S₀ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosSemidef) (M : Matrix κ ι ℝ) : (M * S₀ * Mᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hS₀.mul_mul_conjTranspose_same M

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Pushforward of $\mathcal{N}(x_0, S_0)$ under a rectangular affine map $v \mapsto M v + c$ is
$\mathcal{N}(M x_0 + c, M S_0 M^\top)$. -/
theorem multivariateGaussian_map_toEuclideanLin_add (x₀ : EuclideanSpace ℝ ι)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) (M : Matrix κ ι ℝ) (c : EuclideanSpace ℝ κ) :
    (multivariateGaussian x₀ S₀).map (fun v ↦ toEuclideanLin M v + c) =
      multivariateGaussian (toEuclideanLin M x₀ + c) (M * S₀ * Mᵀ) :=
  TauCeti.Probability.map_affine_multivariateGaussian x₀ hS₀ M c

/-- Pushforward of $\mathcal{N}(x_0, S_0)$ under `toEuclideanLin M` is
$\mathcal{N}(M x_0, M S_0 M^\top)$. -/
theorem multivariateGaussian_map_toEuclideanLin (x₀ : EuclideanSpace ℝ ι)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) (M : Matrix κ ι ℝ) :
    (multivariateGaussian x₀ S₀).map (toEuclideanLin M) =
      multivariateGaussian (toEuclideanLin M x₀) (M * S₀ * Mᵀ) := by
  simpa using multivariateGaussian_map_toEuclideanLin_add x₀ hS₀ M 0

/-- Pushforward of $\mathcal{N}(x_0, S_0)$ under a square affine map
$v \mapsto \mathrm{toEuclideanCLM}\ M\ v + c$. -/
theorem multivariateGaussian_map_affine (x₀ : EuclideanSpace ℝ ι)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) (M : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) :
    (multivariateGaussian x₀ S₀).map (fun v ↦ toEuclideanCLM (𝕜 := ℝ) M v + c) =
      multivariateGaussian (toEuclideanCLM (𝕜 := ℝ) M x₀ + c) (M * S₀ * Mᵀ) :=
  multivariateGaussian_map_toEuclideanLin_add x₀ hS₀ M c

end GaussianAffinePushforward

/-! ### Gaussian Stationary Probabilistic Iterative Method and Covariance Norm Bounds -/

section GaussianStationary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The $m$-th covariance matrix $S_m = G^m S_0 (G^m)^\top$ of a linear stationary first-degree
probabilistic iterative method initialized at $\mathcal{N}(x_0, S_0)$. -/
def stationaryCov (G S₀ : Matrix ι ι ℝ) (m : ℕ) : Matrix ι ι ℝ :=
  G ^ m * S₀ * (G ^ m)ᵀ

/-- Definitional unfolding of `stationaryCov`. -/
theorem stationaryCov_def (G S₀ : Matrix ι ι ℝ) (m : ℕ) :
    stationaryCov G S₀ m = G ^ m * S₀ * (G ^ m)ᵀ := by rfl

@[simp] theorem stationaryCov_zero (G S₀ : Matrix ι ι ℝ) :
    stationaryCov G S₀ 0 = S₀ := by simp [stationaryCov]

/-- One-step covariance update $S_{m+1} = G S_m G^\top$. -/
theorem stationaryCov_succ (G S₀ : Matrix ι ι ℝ) (m : ℕ) :
    stationaryCov G S₀ (m + 1) = G * stationaryCov G S₀ m * Gᵀ := by
  simp only [stationaryCov, pow_succ', transpose_mul]; noncomm_ring

/-- Positive semidefiniteness of `stationaryCov G S₀ m` when $S_0$ is positive semidefinite. -/
theorem posSemidef_stationaryCov (G : Matrix ι ι ℝ)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) (m : ℕ) :
    (stationaryCov G S₀ m).PosSemidef :=
  posSemidef_mul_mul_transpose hS₀ (G ^ m)

/-- Positive definiteness of `stationaryCov G S₀ m` when $S_0$ is positive definite and $G$ is
nonsingular. -/
theorem posDef_stationaryCov {G S₀ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hG : IsUnit G) (m : ℕ) : (stationaryCov G S₀ m).PosDef := by
  rw [stationaryCov, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose,
    (hG.pow m).posDef_star_right_conjugate_iff]
  exact hS₀

/-- Pushing forward $\mathcal{N}(x_0, S_0)$ under `stationaryAffineMap G f` iterated $m$ times
yields $\mathcal{N}(x_m, S_m)$. -/
theorem multivariateGaussian_map_stationaryAffineMap_iterate
    (G : Matrix ι ι ℝ) (f x₀ : EuclideanSpace ℝ ι)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) (m : ℕ) :
    (multivariateGaussian x₀ S₀).map (stationaryAffineMap G f)^[m] =
      multivariateGaussian (stationaryIterate G f x₀ m) (stationaryCov G S₀ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ',
      ← Measure.map_map (measurable_stationaryAffineMap G f)
        ((measurable_stationaryAffineMap G f).iterate m), ih]
    have hstep : stationaryAffineMap G f = fun v ↦ toEuclideanCLM (𝕜 := ℝ) G v + f := by
      funext v; exact stationaryAffineMap_def G f v
    rw [hstep, multivariateGaussian_map_affine (stationaryIterate G f x₀ m)
      (posSemidef_stationaryCov G hS₀ m) G f, ← stationaryIterate_succ, ← stationaryCov_succ]

private lemma submult_pow_succ_le {N : Matrix ι ι ℝ → ℝ}
    (hN_nonneg : ∀ A, 0 ≤ N A) (hN_mul : ∀ A B, N (A * B) ≤ N A * N B)
    (A : Matrix ι ι ℝ) (k : ℕ) : N (A ^ (k + 1)) ≤ N A ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (a := A) (k + 1), pow_succ (a := N A) (k + 1)]
    exact (hN_mul (A ^ (k + 1)) A).trans (mul_le_mul_of_nonneg_right ih (hN_nonneg A))

/-- For any non-negative submultiplicative matrix function $N$,
$N(S_m) \le N(G)^m N(G^\top)^m N(S_0)$. -/
theorem submult_norm_stationaryCov_le {N : Matrix ι ι ℝ → ℝ}
    (hN_nonneg : ∀ A, 0 ≤ N A) (hN_mul : ∀ A B, N (A * B) ≤ N A * N B)
    (G S₀ : Matrix ι ι ℝ) (m : ℕ) :
    N (stationaryCov G S₀ m) ≤ N G ^ m * N Gᵀ ^ m * N S₀ := by
  cases m with
  | zero => simp
  | succ k =>
    rw [stationaryCov_def, transpose_pow]
    have h1 : N (G ^ (k + 1) * S₀ * (Gᵀ) ^ (k + 1)) ≤
        N (G ^ (k + 1)) * N ((Gᵀ) ^ (k + 1)) * N S₀ := by
      calc
        N (G ^ (k + 1) * S₀ * (Gᵀ) ^ (k + 1))
            ≤ (N (G ^ (k + 1)) * N S₀) * N ((Gᵀ) ^ (k + 1)) :=
          (hN_mul _ _).trans (mul_le_mul_of_nonneg_right (hN_mul _ _) (hN_nonneg _))
        _ = N (G ^ (k + 1)) * N ((Gᵀ) ^ (k + 1)) * N S₀ := by ring
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hN_nonneg S₀))
    exact mul_le_mul (submult_pow_succ_le hN_nonneg hN_mul G k)
      (submult_pow_succ_le hN_nonneg hN_mul Gᵀ k) (hN_nonneg _) (pow_nonneg (hN_nonneg G) _)

/-- Euclidean $\ell_2$-operator norm bound $\|S_m\|_2 \le \|G\|_2^m \|G^\top\|_2^m \|S_0\|_2$. -/
theorem l2_opNorm_stationaryCov_le (G S₀ : Matrix ι ι ℝ) (m : ℕ) :
    ‖toEuclideanCLM (𝕜 := ℝ) (stationaryCov G S₀ m)‖ ≤
      ‖toEuclideanCLM (𝕜 := ℝ) G‖ ^ m * ‖toEuclideanCLM (𝕜 := ℝ) Gᵀ‖ ^ m *
        ‖toEuclideanCLM (𝕜 := ℝ) S₀‖ :=
  submult_norm_stationaryCov_le (N := fun A : Matrix ι ι ℝ ↦ ‖toEuclideanCLM (𝕜 := ℝ) A‖)
    (fun A ↦ norm_nonneg (toEuclideanCLM (𝕜 := ℝ) A))
    (fun A B ↦ by
      rw [map_mul, ContinuousLinearMap.mul_def]
      exact ContinuousLinearMap.opNorm_comp_le (toEuclideanCLM (𝕜 := ℝ) A)
        (toEuclideanCLM (𝕜 := ℝ) B))
    G S₀ m

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm bound $\|S_m\|_F \le \|G\|_F^m \|G^\top\|_F^m \|S_0\|_F$. -/
theorem frobenius_norm_stationaryCov_le (G S₀ : Matrix ι ι ℝ) (m : ℕ) :
    ‖stationaryCov G S₀ m‖ ≤ ‖G‖ ^ m * ‖Gᵀ‖ ^ m * ‖S₀‖ :=
  submult_norm_stationaryCov_le norm_nonneg frobenius_norm_mul G S₀ m

/-- Combined Gaussian stationary probabilistic iterative method theorem: starting from
$\mu_0 = \mathcal{N}(x_0, S_0)$ with $S_0$ positive semidefinite and fixed-point consistent
$(G, f, x)$, the $m$-th probabilistic iterate equals $\mathcal{N}(x_m, S_m)$ and satisfies both
the mean error bound and the covariance operator-norm bound. -/
theorem gaussian_stationary_iterative {G : Matrix ι ι ℝ}
    {f x : EuclideanSpace ℝ ι} (hfp : IsFixedPointConsistent G f x)
    (x₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef)
    (m : ℕ) :
    probabilisticIterate (fun _ ↦ stationaryAffineMap G f) m (multivariateGaussian x₀ S₀) =
        multivariateGaussian (stationaryIterate G f x₀ m) (stationaryCov G S₀ m) ∧
      ‖x - stationaryIterate G f x₀ m‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) G‖ ^ m * ‖x - x₀‖ ∧
      ‖toEuclideanCLM (𝕜 := ℝ) (stationaryCov G S₀ m)‖ ≤
        ‖toEuclideanCLM (𝕜 := ℝ) G‖ ^ m * ‖toEuclideanCLM (𝕜 := ℝ) Gᵀ‖ ^ m *
          ‖toEuclideanCLM (𝕜 := ℝ) S₀‖ :=
  ⟨(probabilisticIterate_stationary G f m _).trans
      (multivariateGaussian_map_stationaryAffineMap_iterate G f x₀ hS₀ m),
    norm_sub_stationaryIterate_le hfp x₀ m, l2_opNorm_stationaryCov_le G S₀ m⟩

end GaussianStationary

/-! ### Non-Stationary Linear First-Degree Iterative Methods -/

section NonStationary

variable {d : ℕ}

/-- One step $v \mapsto G_m v + f_m$ of a non-stationary linear first-degree iterative method. -/
noncomputable def nonStationaryStep (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (fSeq : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  toEuclideanCLM (𝕜 := ℝ) (GSeq m) v + fSeq m

/-- Definitional unfolding of `nonStationaryStep`. -/
theorem nonStationaryStep_def (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (fSeq : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    nonStationaryStep GSeq fSeq m v = toEuclideanCLM (𝕜 := ℝ) (GSeq m) v + fSeq m := by rfl

/-- The $m$-th iterate $x_m$ defined by $x_0$ at $m = 0$ and $x_{m+1} = G_m x_m + f_m$. -/
noncomputable def nonStationaryIterate (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (fSeq : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | 0, x₀ => x₀
  | m + 1, x₀ => nonStationaryStep GSeq fSeq m (nonStationaryIterate GSeq fSeq m x₀)

@[simp] theorem nonStationaryIterate_zero (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (fSeq : ℕ → EuclideanSpace ℝ (Fin d)) (x₀ : EuclideanSpace ℝ (Fin d)) :
    nonStationaryIterate GSeq fSeq 0 x₀ = x₀ := by rfl

@[simp] theorem nonStationaryIterate_succ (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (fSeq : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    nonStationaryIterate GSeq fSeq (m + 1) x₀ =
      toEuclideanCLM (𝕜 := ℝ) (GSeq m) (nonStationaryIterate GSeq fSeq m x₀) + fSeq m := by rfl

/-- `nonStationaryIterate` coincides with `firstDegreeCumul (nonStationaryStep GSeq fSeq)`. -/
theorem nonStationaryIterate_eq_firstDegreeCumul (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (fSeq : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    nonStationaryIterate GSeq fSeq m x₀ =
      firstDegreeCumul (nonStationaryStep GSeq fSeq) m x₀ := by
  induction m with
  | zero => simp
  | succ m ih => rw [nonStationaryIterate_succ, firstDegreeCumul_succ, nonStationaryStep_def, ih]

/-- Cumulative transition matrix $\hat{G}_m = G_{m-1} \cdots G_0$ after $m$ steps. -/
def nonStationaryGHat (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 1
  | m + 1 => GSeq m * nonStationaryGHat GSeq m

@[simp] theorem nonStationaryGHat_zero (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    nonStationaryGHat GSeq 0 = 1 := by rfl

@[simp] theorem nonStationaryGHat_succ (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    nonStationaryGHat GSeq (m + 1) = GSeq m * nonStationaryGHat GSeq m := by rfl

/-- Cumulative shift vector $\hat{f}_m$ satisfying $\hat{f}_0 = 0$ and
$\hat{f}_{m+1} = G_m \hat{f}_m + f_m$. -/
noncomputable def nonStationaryFHat (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (fSeq : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | m + 1 => toEuclideanCLM (𝕜 := ℝ) (GSeq m) (nonStationaryFHat GSeq fSeq m) + fSeq m

@[simp] theorem nonStationaryFHat_zero (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (fSeq : ℕ → EuclideanSpace ℝ (Fin d)) : nonStationaryFHat GSeq fSeq 0 = 0 := by rfl

@[simp] theorem nonStationaryFHat_succ (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (fSeq : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    nonStationaryFHat GSeq fSeq (m + 1) =
      toEuclideanCLM (𝕜 := ℝ) (GSeq m) (nonStationaryFHat GSeq fSeq m) + fSeq m := by rfl

/-- Ordered range product $G_{m-1} \cdots G_{i+1}$ multiplying the step-$i$ shift $f_i$ inside
$\hat{f}_m$ (equal to $1$ when $i \ge m - 1$). -/
def nonStationaryProdRange (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) (i : ℕ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 1
  | m + 1 => if i < m then GSeq m * nonStationaryProdRange GSeq i m else 1

@[simp] theorem nonStationaryProdRange_zero (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) (i : ℕ) :
    nonStationaryProdRange GSeq i 0 = 1 := by rfl

@[simp] theorem nonStationaryProdRange_self_succ (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    nonStationaryProdRange GSeq m (m + 1) = 1 := by
  change (if m < m then _ else 1) = 1; simp

/-- Recursion step for `nonStationaryProdRange` when $i < m$. -/
theorem nonStationaryProdRange_succ_of_lt (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    {i m : ℕ} (hi : i < m) :
    nonStationaryProdRange GSeq i (m + 1) = GSeq m * nonStationaryProdRange GSeq i m := by
  change (if i < m then GSeq m * nonStationaryProdRange GSeq i m else 1) = _
  exact ite_eq_left_iff.mpr fun h ↦ (h hi).elim

/-- Explicit sum representation $\hat{f}_m = \sum_{i=0}^{m-1} (\prod_{j=i+1}^{m-1} G_j) f_i$
without double-counting the final shift term. -/
theorem nonStationaryFHat_eq_sum (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (fSeq : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    nonStationaryFHat GSeq fSeq m =
      ∑ i ∈ Finset.range m,
        toEuclideanCLM (𝕜 := ℝ) (nonStationaryProdRange GSeq i m) (fSeq i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [nonStationaryFHat_succ, ih, map_sum, Finset.sum_range_succ,
      nonStationaryProdRange_self_succ, map_one, one_apply_eq_self]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [nonStationaryProdRange_succ_of_lt GSeq (Finset.mem_range.mp hi), map_mul,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- The $m$-th covariance matrix $S_m = \hat{G}_m S_0 \hat{G}_m^\top$ of a non-stationary linear
first-degree probabilistic iterative method. -/
def nonStationaryCov (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  nonStationaryGHat GSeq m * S₀ * (nonStationaryGHat GSeq m)ᵀ

/-- Definitional unfolding of `nonStationaryCov`. -/
theorem nonStationaryCov_def (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    nonStationaryCov GSeq S₀ m =
      nonStationaryGHat GSeq m * S₀ * (nonStationaryGHat GSeq m)ᵀ := by rfl

@[simp] theorem nonStationaryCov_zero (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) : nonStationaryCov GSeq S₀ 0 = S₀ := by
  simp [nonStationaryCov]

/-- One-step covariance recurrence $S_{m+1} = G_m S_m G_m^\top$ for a non-stationary method. -/
theorem nonStationaryCov_succ (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    nonStationaryCov GSeq S₀ (m + 1) = GSeq m * nonStationaryCov GSeq S₀ m * (GSeq m)ᵀ := by
  simp only [nonStationaryCov, nonStationaryGHat_succ, transpose_mul]; noncomm_ring

/-- Positive semidefiniteness of `nonStationaryCov GSeq S₀ m`. -/
theorem posSemidef_nonStationaryCov (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosSemidef) (m : ℕ) :
    (nonStationaryCov GSeq S₀ m).PosSemidef :=
  posSemidef_mul_mul_transpose hS₀ (nonStationaryGHat GSeq m)

/-- Closed-form affine representation $x_m = \hat{G}_m x_0 + \hat{f}_m$. -/
theorem nonStationaryIterate_eq_affine (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (fSeq : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    nonStationaryIterate GSeq fSeq m x₀ =
      toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m) x₀ + nonStationaryFHat GSeq fSeq m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [nonStationaryIterate_succ, ih, map_add, nonStationaryGHat_succ, nonStationaryFHat_succ,
      map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, add_assoc]

/-- Pushing forward $\mathcal{N}(x_0, S_0)$ under $m$ steps of a non-stationary linear method
yields $\mathcal{N}(x_m, \hat{G}_m S_0 \hat{G}_m^\top)$. -/
theorem multivariateGaussian_map_nonStationaryIterate
    (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) (fSeq : ℕ → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosSemidef) (m : ℕ) :
    (multivariateGaussian x₀ S₀).map (nonStationaryIterate GSeq fSeq m) =
      multivariateGaussian (nonStationaryIterate GSeq fSeq m x₀) (nonStationaryCov GSeq S₀ m) := by
  have hfun : nonStationaryIterate GSeq fSeq m =
      fun v ↦ toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m) v +
        nonStationaryFHat GSeq fSeq m := funext (nonStationaryIterate_eq_affine GSeq fSeq m)
  rw [hfun, multivariateGaussian_map_affine x₀ hS₀ (nonStationaryGHat GSeq m)
    (nonStationaryFHat GSeq fSeq m), ← nonStationaryCov_def]

/-- Lifting a non-stationary linear iterative method via `probabilisticIterate` from a Gaussian
initial distribution $\mathcal{N}(x_0, S_0)$ produces $\mathcal{N}(x_m, \hat{G}_m S_0
\hat{G}_m^\top)$ (`main_text.tex:527`). -/
theorem probabilisticIterate_nonStationary_gaussian
    (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) (fSeq : ℕ → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosSemidef) (m : ℕ) :
    probabilisticIterate (nonStationaryStep GSeq fSeq) m (multivariateGaussian x₀ S₀) =
      multivariateGaussian (nonStationaryIterate GSeq fSeq m x₀)
        (nonStationaryCov GSeq S₀ m) := by
  have hstep : ∀ k < m, Measurable (nonStationaryStep GSeq fSeq k) := by
    intro k _
    have hfun : nonStationaryStep GSeq fSeq k =
        fun v ↦ toEuclideanCLM (𝕜 := ℝ) (GSeq k) v + fSeq k := rfl
    rw [hfun]; fun_prop
  rw [probabilisticIterate_eq_map_firstDegreeCumul m hstep,
    show firstDegreeCumul (nonStationaryStep GSeq fSeq) m = nonStationaryIterate GSeq fSeq m from
      funext fun v ↦ (nonStationaryIterate_eq_firstDegreeCumul GSeq fSeq m v).symm]
  exact multivariateGaussian_map_nonStationaryIterate GSeq fSeq x₀ hS₀ m

/-- Exact error propagation $x - x_m = \hat{G}_m (x - x_0)$ when $x$ is fixed-point consistent at
every step $k < m$. -/
theorem nonStationaryIterate_error_eq (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (fSeq : ℕ → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (m : ℕ) (hfp : ∀ k < m, IsFixedPointConsistent (GSeq k) (fSeq k) x)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    x - nonStationaryIterate GSeq fSeq m x₀ =
      toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m) (x - x₀) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfp_m := hfp m (Nat.lt_succ_self m)
    have ih' := ih fun k hk ↦ hfp k (Nat.lt_succ_of_lt hk)
    rw [nonStationaryIterate_succ, hfp_m.eq_sub]
    have hstep : x - (toEuclideanCLM (𝕜 := ℝ) (GSeq m) (nonStationaryIterate GSeq fSeq m x₀) +
        (x - toEuclideanCLM (𝕜 := ℝ) (GSeq m) x)) =
        toEuclideanCLM (𝕜 := ℝ) (GSeq m) (x - nonStationaryIterate GSeq fSeq m x₀) := by
      rw [map_sub]; abel
    rw [hstep, ih', nonStationaryGHat_succ, map_mul, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]

/-- If $\hat{G}_m \to 0$ as $m \to \infty$, then $S_m = \hat{G}_m S_0 \hat{G}_m^\top \to 0$. -/
theorem tendsto_nonStationaryCov_zero {GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (hG : Tendsto (nonStationaryGHat GSeq) atTop (nhds 0)) :
    Tendsto (nonStationaryCov GSeq S₀) atTop (nhds 0) := by
  have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M * S₀ * Mᵀ) := by fun_prop
  have hlim : Tendsto (fun m ↦ nonStationaryGHat GSeq m * S₀ * (nonStationaryGHat GSeq m)ᵀ)
      atTop (nhds ((0 : Matrix (Fin d) (Fin d) ℝ) * S₀ * (0 : Matrix (Fin d) (Fin d) ℝ)ᵀ)) :=
    (hcont.tendsto 0).comp hG
  simp only [zero_mul] at hlim
  exact hlim.congr fun m ↦ (nonStationaryCov_def GSeq S₀ m).symm

/-- Measurability of the `m`-th step map `nonStationaryStep GSeq fSeq m`. -/
@[fun_prop] theorem measurable_nonStationaryStep (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (fSeq : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    Measurable (nonStationaryStep GSeq fSeq m) := by
  have h : nonStationaryStep GSeq fSeq m =
      fun v ↦ toEuclideanCLM (𝕜 := ℝ) (GSeq m) v + fSeq m := rfl
  rw [h]; fun_prop

private lemma l2_opNorm_toEuclideanCLM_le_sum_abs (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖toEuclideanCLM (𝕜 := ℝ) M‖ ≤ ∑ i : Fin d, ∑ j : Fin d, |M i j| := by
  have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, |M i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hnn fun v ↦ ?_
  have hsq : ‖toEuclideanCLM (𝕜 := ℝ) M v‖ ^ 2 ≤
      ((∑ i : Fin d, ∑ j : Fin d, |M i j|) * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hi : ∀ i : Fin d,
        ‖(toEuclideanCLM (𝕜 := ℝ) M v) i‖ ^ 2 ≤
          ((∑ j : Fin d, |M i j|) * ‖v‖) ^ 2 := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs]
      change (M *ᵥ v.ofLp) i ^ 2 ≤ ((∑ j : Fin d, |M i j|) * ‖v‖) ^ 2
      rw [← sq_abs ((M *ᵥ v.ofLp) i), mulVec, dotProduct]
      have hsum : |∑ j : Fin d, M i j * v.ofLp j| ≤ (∑ j : Fin d, |M i j|) * ‖v‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j) (abs_nonneg _)
      exact pow_le_pow_left₀ (abs_nonneg _) hsum 2
    calc ∑ i : Fin d, ‖(toEuclideanCLM (𝕜 := ℝ) M v) i‖ ^ 2
        ≤ ∑ i : Fin d, ((∑ j : Fin d, |M i j|) * ‖v‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hi i
      _ = (∑ i : Fin d, (∑ j : Fin d, |M i j|) ^ 2) * ‖v‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.sum_mul]
      _ ≤ (∑ i : Fin d, ∑ j : Fin d, |M i j|) ^ 2 * ‖v‖ ^ 2 := by
          gcongr
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦
            Finset.sum_nonneg fun j _ ↦ abs_nonneg (M i j)
      _ = ((∑ i : Fin d, ∑ j : Fin d, |M i j|) * ‖v‖) ^ 2 := by ring
  nlinarith [norm_nonneg (toEuclideanCLM (𝕜 := ℝ) M v), mul_nonneg hnn (norm_nonneg v)]

private lemma tendsto_l2_opNorm_of_tendsto_zero {MSeq : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hM : Tendsto MSeq atTop (nhds 0)) :
    Tendsto (fun m ↦ ‖toEuclideanCLM (𝕜 := ℝ) (MSeq m)‖) atTop (nhds 0) := by
  have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦
      ∑ i : Fin d, ∑ j : Fin d, |M i j|) := by fun_prop
  have h0 : (∑ i : Fin d, ∑ j : Fin d, |(0 : Matrix (Fin d) (Fin d) ℝ) i j|) = 0 := by simp
  have hsum : Tendsto (fun m ↦ ∑ i : Fin d, ∑ j : Fin d, |MSeq m i j|) atTop (nhds 0) := by
    have ht := (hcont.tendsto 0).comp hM
    rw [h0] at ht
    exact ht
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun m ↦ l2_opNorm_toEuclideanCLM_le_sum_abs (MSeq m)) hsum

/-- Euclidean $\ell_2$-norm error bound $\|x - x_m\| \le \|\hat{G}_m\|_2 \|x - x_0\|$ under
fixed-point consistency at steps $k < m$. -/
theorem norm_sub_nonStationaryIterate_le (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (fSeq : ℕ → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (m : ℕ)
    (hfp : ∀ k < m, IsFixedPointConsistent (GSeq k) (fSeq k) x)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ‖x - nonStationaryIterate GSeq fSeq m x₀‖ ≤
      ‖toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m)‖ * ‖x - x₀‖ := by
  rw [nonStationaryIterate_error_eq GSeq fSeq m hfp x₀]
  exact ContinuousLinearMap.le_opNorm _ _

/-- If $x$ is fixed-point consistent at every step and $\hat{G}_m \to 0$, then the non-stationary
iterate $x_m$ converges to $x$ for every initial vector $x_0$. -/
theorem tendsto_nonStationaryIterate_of_tendsto_zero (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (fSeq : ℕ → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (hfp : ∀ k, IsFixedPointConsistent (GSeq k) (fSeq k) x)
    (hG : Tendsto (nonStationaryGHat GSeq) atTop (nhds 0))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun m ↦ nonStationaryIterate GSeq fSeq m x₀) atTop (nhds x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ m, ‖nonStationaryIterate GSeq fSeq m x₀ - x‖ ≤
      ‖toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m)‖ * ‖x - x₀‖ := fun m ↦ by
    rw [norm_sub_rev]
    exact norm_sub_nonStationaryIterate_le GSeq fSeq m (fun k _ ↦ hfp k) x₀
  have hlim : Tendsto (fun m ↦ ‖toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m)‖ * ‖x - x₀‖)
      atTop (nhds 0) := by
    simpa using (tendsto_l2_opNorm_of_tendsto_zero hG).mul_const ‖x - x₀‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hlim

/-- Young (1971) necessary condition: under fixed-point consistency at every step, if the
non-stationary iterate converges to $x$ for all $x_0$, then $\hat{G}_m \to 0$. -/
theorem tendsto_nonStationaryGHat_zero_of_forall_tendsto_iterate
    (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) (fSeq : ℕ → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hfp : ∀ k, IsFixedPointConsistent (GSeq k) (fSeq k) x)
    (hconv : ∀ x₀ : EuclideanSpace ℝ (Fin d),
      Tendsto (fun m ↦ nonStationaryIterate GSeq fSeq m x₀) atTop (nhds x)) :
    Tendsto (nonStationaryGHat GSeq) atTop (nhds 0) := by
  change Tendsto (fun m (i j : Fin d) ↦ nonStationaryGHat GSeq m i j) atTop (nhds 0)
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  have hlim_vec : Tendsto (fun m ↦ toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m) ej)
      atTop (nhds 0) := by
    have heq : (fun m ↦ toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m) ej) =
        fun m ↦ x - nonStationaryIterate GSeq fSeq m (x - ej) := by
      funext m
      have herr := nonStationaryIterate_error_eq GSeq fSeq m (fun k _ ↦ hfp k) (x - ej)
      simpa [sub_sub_cancel] using herr.symm
    rw [heq]
    simpa [sub_self] using (tendsto_const_nhds (x := x)).sub (hconv (x - ej))
  have hcoord := ((EuclideanSpace.proj i).continuous.tendsto 0).comp hlim_vec
  refine hcoord.congr' (Filter.Eventually.of_forall fun m ↦ ?_)
  change (nonStationaryGHat GSeq m *ᵥ (PiLp.single 2 j (1 : ℝ)).ofLp) i =
    nonStationaryGHat GSeq m i j
  simp

/-- Necessary and sufficient convergence criterion: under fixed-point consistency at all steps,
$x_m \to x$ for every $x_0$ if and only if $\hat{G}_m \to 0$. -/
theorem forall_tendsto_nonStationaryIterate_iff_tendsto_nonStationaryGHat_zero
    (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) (fSeq : ℕ → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hfp : ∀ k, IsFixedPointConsistent (GSeq k) (fSeq k) x) :
    (∀ x₀ : EuclideanSpace ℝ (Fin d),
        Tendsto (fun m ↦ nonStationaryIterate GSeq fSeq m x₀) atTop (nhds x)) ↔
      Tendsto (nonStationaryGHat GSeq) atTop (nhds 0) :=
  ⟨tendsto_nonStationaryGHat_zero_of_forall_tendsto_iterate GSeq fSeq hfp,
    tendsto_nonStationaryIterate_of_tendsto_zero GSeq fSeq hfp⟩

/-- Tail-probability concentration of non-stationary probabilistic iterates onto $B_\delta(x)$ when
$\hat{G}_m \to 0$ and $\int \|x - v\|^k \, d\mu_0(v) < \infty$. -/
theorem tendsto_probabilisticIterate_nonStationary_compl_ball_zero
    (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) (fSeq : ℕ → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hfp : ∀ k, IsFixedPointConsistent (GSeq k) (fSeq k) x)
    (hG : Tendsto (nonStationaryGHat GSeq) atTop (nhds 0)) {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} (hint : Integrable (fun v ↦ ‖x - v‖ ^ k) μ₀) :
    Tendsto (fun m ↦ (probabilisticIterate (nonStationaryStep GSeq fSeq) m μ₀).real
        (Metric.ball x δ)ᶜ) atTop (nhds 0) := by
  refine tendsto_probabilisticIterate_compl_ball_zero (measurable_nonStationaryStep GSeq fSeq)
    (φ := fun m ↦ ‖toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m)‖)
    (fun m _ x₀ ↦ by
      rw [← nonStationaryIterate_eq_firstDegreeCumul]
      exact norm_sub_nonStationaryIterate_le GSeq fSeq m (fun j _ ↦ hfp j) x₀)
    (tendsto_l2_opNorm_of_tendsto_zero hG) hk hδ hint

/-- Convergence of integrals of bounded continuous test functions under non-stationary
probabilistic iterates toward the point evaluation at $x$ whenever $\hat{G}_m \to 0$. -/
theorem tendsto_probabilisticIterate_nonStationary_integral_eq
    (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) (fSeq : ℕ → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hfp : ∀ k, IsFixedPointConsistent (GSeq k) (fSeq k) x)
    (hG : Tendsto (nonStationaryGHat GSeq) atTop (nhds 0))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀]
    (g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    Tendsto (fun m ↦ ∫ v, g v ∂probabilisticIterate (nonStationaryStep GSeq fSeq) m μ₀)
      atTop (nhds (g x)) := by
  have heq : (fun m ↦ ∫ v, g v ∂probabilisticIterate (nonStationaryStep GSeq fSeq) m μ₀) =
      fun m ↦ ∫ x₀, g (nonStationaryIterate GSeq fSeq m x₀) ∂μ₀ := by
    funext m
    have hstep : ∀ j < m, Measurable (nonStationaryStep GSeq fSeq j) :=
      fun j _ ↦ measurable_nonStationaryStep GSeq fSeq j
    have hcum : Measurable (firstDegreeCumul (nonStationaryStep GSeq fSeq) m) :=
      measurable_firstDegreeCumul (measurable_nonStationaryStep GSeq fSeq) m
    rw [probabilisticIterate_eq_map_firstDegreeCumul m hstep μ₀,
      integral_map hcum.aemeasurable g.continuous.measurable.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
    dsimp only
    rw [nonStationaryIterate_eq_firstDegreeCumul]
  rw [heq, show g x = ∫ _x₀, g x ∂μ₀ by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
    (fun m ↦ by
      have hm : Measurable (fun x₀ ↦ nonStationaryIterate GSeq fSeq m x₀) := by
        simp_rw [nonStationaryIterate_eq_firstDegreeCumul]
        exact measurable_firstDegreeCumul (measurable_nonStationaryStep GSeq fSeq) m
      exact (g.continuous.measurable.comp hm).aestronglyMeasurable)
    (integrable_const ‖g‖)
    (fun _ ↦ Filter.Eventually.of_forall fun x₀ ↦ g.norm_coe_le_norm _)
    (Filter.Eventually.of_forall fun x₀ ↦
      g.continuous.continuousAt.tendsto.comp
        (tendsto_nonStationaryIterate_of_tendsto_zero GSeq fSeq hfp hG x₀))

/-- Weak convergence of probability measures $\mu_m \Rightarrow \delta_x$ in
`MeasureTheory.ProbabilityMeasure` whenever $x$ is fixed-point consistent and $\hat{G}_m \to 0$. -/
theorem tendsto_probabilisticIterate_nonStationary_probabilityMeasure
    (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) (fSeq : ℕ → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hfp : ∀ k, IsFixedPointConsistent (GSeq k) (fSeq k) x)
    (hG : Tendsto (nonStationaryGHat GSeq) atTop (nhds 0))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀] :
    Tendsto (fun m ↦ @Measure.toProbabilityMeasure _ _
        (probabilisticIterate (nonStationaryStep GSeq fSeq) m μ₀)
        (isProbabilityMeasure_probabilisticIterate m
          (fun k _ ↦ measurable_nonStationaryStep GSeq fSeq k) μ₀))
      atTop (nhds (Measure.dirac x).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hint := tendsto_probabilisticIterate_nonStationary_integral_eq GSeq fSeq hfp hG μ₀ g
  simpa [integral_dirac] using hint

end NonStationary

/-! ### Higher-Degree (Second-Degree) Linear Iterative Methods -/

section SecondDegree

variable {d : ℕ}

/-- One step $x_m = G x_{m-1} + H x_{m-2} + k$ of a second-degree linear stationary method. -/
noncomputable def secondDegreeStep (G H : Matrix (Fin d) (Fin d) ℝ)
    (k xPrev2 xPrev1 : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  toEuclideanCLM (𝕜 := ℝ) G xPrev1 + toEuclideanCLM (𝕜 := ℝ) H xPrev2 + k

/-- Definitional unfolding of `secondDegreeStep`. -/
theorem secondDegreeStep_def (G H : Matrix (Fin d) (Fin d) ℝ)
    (k xPrev2 xPrev1 : EuclideanSpace ℝ (Fin d)) :
    secondDegreeStep G H k xPrev2 xPrev1 =
      toEuclideanCLM (𝕜 := ℝ) G xPrev1 + toEuclideanCLM (𝕜 := ℝ) H xPrev2 + k := by rfl

@[simp] theorem secondDegreeStep_ofLp (G H : Matrix (Fin d) (Fin d) ℝ)
    (k xPrev2 xPrev1 : EuclideanSpace ℝ (Fin d)) :
    (secondDegreeStep G H k xPrev2 xPrev1).ofLp =
      G *ᵥ xPrev1.ofLp + H *ᵥ xPrev2.ofLp + k.ofLp := by rfl

/-- Block companion matrix $\tilde{G} = \begin{pmatrix} 0 & I_d \\ H & G \end{pmatrix}$ on
`Fin d ⊕ Fin d`. -/
def secondDegreeAugG (G H : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.fromBlocks 0 1 H G

/-- Definitional unfolding of `secondDegreeAugG`. -/
theorem secondDegreeAugG_def (G H : Matrix (Fin d) (Fin d) ℝ) :
    secondDegreeAugG G H = Matrix.fromBlocks 0 1 H G := by rfl

/-- Augmented shift vector $\tilde{k} = \begin{pmatrix} 0 \\ k \end{pmatrix}$ on `Fin d ⊕ Fin d`. -/
def secondDegreeAugK (k : Fin d → ℝ) : Fin d ⊕ Fin d → ℝ := Sum.elim 0 k

/-- Definitional unfolding of `secondDegreeAugK`. -/
theorem secondDegreeAugK_def (k : Fin d → ℝ) : secondDegreeAugK k = Sum.elim (0 : Fin d → ℝ) k := by
  rfl

@[simp] theorem secondDegreeAugK_inl (k : Fin d → ℝ) (i : Fin d) :
    secondDegreeAugK k (Sum.inl i) = 0 := by rfl

@[simp] theorem secondDegreeAugK_inr (k : Fin d → ℝ) (i : Fin d) :
    secondDegreeAugK k (Sum.inr i) = k i := by rfl

/-- Applying $\tilde{G} z + \tilde{k}$ to $z = (x_0, x_1)$ produces $(x_1, G x_1 + H x_0 + k)$. -/
theorem secondDegreeAugG_mulVec_add_augK (G H : Matrix (Fin d) (Fin d) ℝ) (k x₀ x₁ : Fin d → ℝ) :
    secondDegreeAugG G H *ᵥ Sum.elim x₀ x₁ + secondDegreeAugK k =
      Sum.elim x₁ (G *ᵥ x₁ + H *ᵥ x₀ + k) := by
  ext (i | i) <;> simp [secondDegreeAugG_def, secondDegreeAugK_def, fromBlocks_mulVec, add_comm]

/-- A diagonal augmented state $(x, x)$ is a fixed point of $z \mapsto \tilde{G} z + \tilde{k}$
if and only if $k = (I_d - G - H) x$. -/
theorem secondDegreeAug_fixed_iff (G H : Matrix (Fin d) (Fin d) ℝ) (k x : Fin d → ℝ) :
    (secondDegreeAugG G H *ᵥ Sum.elim x x + secondDegreeAugK k = Sum.elim x x) ↔
      k = (1 - G - H) *ᵥ x := by
  rw [secondDegreeAugG_mulVec_add_augK]; refine ⟨fun h ↦ ?_, fun hk ↦ ?_⟩
  · have hinr : G *ᵥ x + H *ᵥ x + k = x := by ext i; exact congr_fun h (Sum.inr i)
    rw [sub_mulVec, sub_mulVec, one_mulVec]; ext i
    have hi := congr_fun hinr i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
  · rw [hk, sub_mulVec, sub_mulVec, one_mulVec]
    congr 1; ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- Multi-step second-degree linear iterate $x_0, x_1, x_m = G x_{m-1} + H x_{m-2} + k$. -/
noncomputable def secondDegreeIterate (G H : Matrix (Fin d) (Fin d) ℝ)
    (k x₀ x₁ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | 1 => x₁
  | m + 2 => secondDegreeStep G H k (secondDegreeIterate G H k x₀ x₁ m)
      (secondDegreeIterate G H k x₀ x₁ (m + 1))

@[simp] theorem secondDegreeIterate_zero (G H : Matrix (Fin d) (Fin d) ℝ)
    (k x₀ x₁ : EuclideanSpace ℝ (Fin d)) : secondDegreeIterate G H k x₀ x₁ 0 = x₀ := by rfl

@[simp] theorem secondDegreeIterate_one (G H : Matrix (Fin d) (Fin d) ℝ)
    (k x₀ x₁ : EuclideanSpace ℝ (Fin d)) : secondDegreeIterate G H k x₀ x₁ 1 = x₁ := by rfl

@[simp] theorem secondDegreeIterate_succ_succ (G H : Matrix (Fin d) (Fin d) ℝ)
    (k x₀ x₁ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    secondDegreeIterate G H k x₀ x₁ (m + 2) =
      secondDegreeStep G H k (secondDegreeIterate G H k x₀ x₁ m)
        (secondDegreeIterate G H k x₀ x₁ (m + 1)) := by rfl

/-- Embed a pair `(x, y)` of vectors in `EuclideanSpace ℝ (Fin d)` into the augmented space
`EuclideanSpace ℝ (Fin d ⊕ Fin d)`. -/
noncomputable def augVec (x y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d ⊕ Fin d) :=
  WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp)

/-- First `Fin d` block projection of `z : EuclideanSpace ℝ (Fin d ⊕ Fin d)`. -/
noncomputable def augFst (z : EuclideanSpace ℝ (Fin d ⊕ Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i))

/-- Second `Fin d` block projection of `z : EuclideanSpace ℝ (Fin d ⊕ Fin d)`. -/
noncomputable def augSnd (z : EuclideanSpace ℝ (Fin d ⊕ Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inr i))

theorem augVec_def (x y : EuclideanSpace ℝ (Fin d)) :
    augVec x y = WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp) := by rfl

theorem augFst_def (z : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    augFst z = WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i)) := by rfl

theorem augSnd_def (z : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    augSnd z = WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inr i)) := by rfl

@[simp] theorem augFst_augVec (x y : EuclideanSpace ℝ (Fin d)) :
    augFst (augVec x y) = x := by
  ext i; simp [augFst_def, augVec_def]

@[simp] theorem augSnd_augVec (x y : EuclideanSpace ℝ (Fin d)) :
    augSnd (augVec x y) = y := by
  ext i; simp [augSnd_def, augVec_def]

@[simp] theorem augVec_augFst_augSnd (z : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    augVec (augFst z) (augSnd z) = z := by
  ext (i | i) <;> simp [augVec_def, augFst_def, augSnd_def]

@[simp] theorem augVec_sub (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    augVec x₁ y₁ - augVec x₂ y₂ = augVec (x₁ - x₂) (y₁ - y₂) := by
  ext (i | i) <;> simp [augVec_def]

@[fun_prop] theorem continuous_augVec :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ augVec p.1 p.2) := by
  have hpi : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Sum.elim p.1.ofLp p.2.ofLp) := by
    refine continuous_pi fun x ↦ ?_
    cases x with
    | inl i => exact (EuclideanSpace.proj i).continuous.comp continuous_fst
    | inr i => exact (EuclideanSpace.proj i).continuous.comp continuous_snd
  exact (EuclideanSpace.equiv (Fin d ⊕ Fin d) ℝ).symm.continuous.comp hpi

@[fun_prop] theorem measurable_augVec :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ augVec p.1 p.2) :=
  continuous_augVec.measurable

@[fun_prop] theorem continuous_augFst :
    Continuous (augFst : EuclideanSpace ℝ (Fin d ⊕ Fin d) → EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ (EuclideanSpace.proj (Sum.inl i)).continuous)

@[fun_prop] theorem continuous_augSnd :
    Continuous (augSnd : EuclideanSpace ℝ (Fin d ⊕ Fin d) → EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ (EuclideanSpace.proj (Sum.inr i)).continuous)

@[fun_prop] theorem measurable_augFst :
    Measurable (augFst : EuclideanSpace ℝ (Fin d ⊕ Fin d) → EuclideanSpace ℝ (Fin d)) :=
  continuous_augFst.measurable

@[fun_prop] theorem measurable_augSnd :
    Measurable (augSnd : EuclideanSpace ℝ (Fin d ⊕ Fin d) → EuclideanSpace ℝ (Fin d)) :=
  continuous_augSnd.measurable

/-- Single augmented step `stationaryAffineMap (secondDegreeAugG G H) (augVec 0 k)` maps
`(x₀, x₁)` to `(x₁, secondDegreeStep G H k x₀ x₁)`. -/
theorem stationaryAffineMap_augVec (G H : Matrix (Fin d) (Fin d) ℝ)
    (k x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    stationaryAffineMap (secondDegreeAugG G H) (augVec 0 k) (augVec x₀ x₁) =
      augVec x₁ (secondDegreeStep G H k x₀ x₁) := by
  apply WithLp.ofLp_injective 2
  rw [stationaryAffineMap_ofLp]
  change secondDegreeAugG G H *ᵥ Sum.elim x₀.ofLp x₁.ofLp + secondDegreeAugK k.ofLp =
    Sum.elim x₁.ofLp (secondDegreeStep G H k x₀ x₁).ofLp
  rw [secondDegreeAugG_mulVec_add_augK, secondDegreeStep_ofLp]

/-- Multi-step equivalence: the `m`-th iterate of the augmented stationary linear method on
`Fin d ⊕ Fin d` starting from `(x₀, x₁)` is `(x_m, x_{m+1})`. -/
theorem stationaryIterate_secondDegreeAug (G H : Matrix (Fin d) (Fin d) ℝ)
    (k x₀ x₁ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    stationaryIterate (secondDegreeAugG G H) (augVec 0 k) (augVec x₀ x₁) m =
      augVec (secondDegreeIterate G H k x₀ x₁ m) (secondDegreeIterate G H k x₀ x₁ (m + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [stationaryIterate_succ, ← stationaryAffineMap_def, ih, stationaryAffineMap_augVec,
      secondDegreeIterate_succ_succ]

/-- The first block of the `m`-th augmented iterate is `secondDegreeIterate G H k x₀ x₁ m`. -/
theorem augFst_stationaryIterate_secondDegreeAug (G H : Matrix (Fin d) (Fin d) ℝ)
    (k x₀ x₁ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    augFst (stationaryIterate (secondDegreeAugG G H) (augVec 0 k) (augVec x₀ x₁) m) =
      secondDegreeIterate G H k x₀ x₁ m := by
  rw [stationaryIterate_secondDegreeAug, augFst_augVec]

/-- The second block of the `m`-th augmented stationary iterate is
`secondDegreeIterate G H k x₀ x₁ (m + 1)`. -/
theorem augSnd_stationaryIterate_secondDegreeAug (G H : Matrix (Fin d) (Fin d) ℝ)
    (k x₀ x₁ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    augSnd (stationaryIterate (secondDegreeAugG G H) (augVec 0 k) (augVec x₀ x₁) m) =
      secondDegreeIterate G H k x₀ x₁ (m + 1) := by
  rw [stationaryIterate_secondDegreeAug, augSnd_augVec]

/-- One step of the second-degree stationary recurrence lifted to the Cartesian product
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
noncomputable def secondDegreePairStep (G H : Matrix (Fin d) (Fin d) ℝ)
    (k : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (p.2, secondDegreeStep G H k p.1 p.2)

theorem secondDegreePairStep_def (G H : Matrix (Fin d) (Fin d) ℝ)
    (k : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    secondDegreePairStep G H k p = (p.2, secondDegreeStep G H k p.1 p.2) := by rfl

@[fun_prop] theorem measurable_secondDegreePairStep (G H : Matrix (Fin d) (Fin d) ℝ)
    (k : EuclideanSpace ℝ (Fin d)) :
    Measurable (secondDegreePairStep G H k) := by
  have h : secondDegreePairStep G H k = fun p ↦
      (p.2, toEuclideanCLM (𝕜 := ℝ) G p.2 + toEuclideanCLM (𝕜 := ℝ) H p.1 + k) := rfl
  rw [h]; fun_prop

/-- Pushing forward the probabilistic second-degree pair iterates along `augVec` equals the
augmented stationary first-degree probabilistic iterates on `EuclideanSpace ℝ (Fin d ⊕ Fin d)`. -/
theorem probabilisticIterate_secondDegreePairStep (G H : Matrix (Fin d) (Fin d) ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (m : ℕ)
    (μ₀₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (probabilisticIterate (fun _ ↦ secondDegreePairStep G H k) m μ₀₁).map
        (fun p ↦ augVec p.1 p.2) =
      probabilisticIterate (fun _ ↦ stationaryAffineMap (secondDegreeAugG G H) (augVec 0 k)) m
        (μ₀₁.map (fun p ↦ augVec p.1 p.2)) := by
  have hcomm : Function.Semiconj
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ augVec p.1 p.2)
      (secondDegreePairStep G H k)
      (stationaryAffineMap (secondDegreeAugG G H) (augVec 0 k)) :=
    fun p ↦ (stationaryAffineMap_augVec G H k p.1 p.2).symm
  have hiter := hcomm.iterate_right m
  have hcum : firstDegreeCumul (fun _ ↦ secondDegreePairStep G H k) m =
      (secondDegreePairStep G H k)^[m] :=
    funext (firstDegreeCumul_const (secondDegreePairStep G H k) m)
  rw [probabilisticIterate_eq_map_firstDegreeCumul m
      (fun _ _ ↦ measurable_secondDegreePairStep G H k) μ₀₁,
    probabilisticIterate_stationary (secondDegreeAugG G H) (augVec 0 k) m, hcum,
    Measure.map_map measurable_augVec ((measurable_secondDegreePairStep G H k).iterate m),
    Measure.map_map ((measurable_stationaryAffineMap _ _).iterate m) measurable_augVec,
    hiter.comp_eq]

/-- Gaussian pushforward for the augmented second-degree linear system initialized at
$\mathcal{N}((x_0, x_1), S_0)$. -/
theorem multivariateGaussian_map_secondDegreeAug (G H : Matrix (Fin d) (Fin d) ℝ)
    (k x₀ x₁ : EuclideanSpace ℝ (Fin d))
    {S₀ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hS₀ : S₀.PosSemidef) (m : ℕ) :
    probabilisticIterate (fun _ ↦ stationaryAffineMap (secondDegreeAugG G H) (augVec 0 k)) m
        (multivariateGaussian (augVec x₀ x₁) S₀) =
      multivariateGaussian
        (augVec (secondDegreeIterate G H k x₀ x₁ m) (secondDegreeIterate G H k x₀ x₁ (m + 1)))
        (stationaryCov (secondDegreeAugG G H) S₀ m) := by
  rw [probabilisticIterate_stationary,
    multivariateGaussian_map_stationaryAffineMap_iterate _ _ _ hS₀,
    stationaryIterate_secondDegreeAug]

/-- Fixed-point consistency of the augmented second-degree system at `(x, x)` is equivalent to
$k = (I_d - G - H) x$. -/
theorem isFixedPointConsistent_secondDegreeAug_iff (G H : Matrix (Fin d) (Fin d) ℝ)
    (k x : EuclideanSpace ℝ (Fin d)) :
    IsFixedPointConsistent (secondDegreeAugG G H) (augVec 0 k) (augVec x x) ↔
      k = toEuclideanCLM (𝕜 := ℝ) (1 - G - H) x := by
  rw [← stationaryAffineMap_fixed_iff_isFixedPointConsistent, stationaryAffineMap_augVec]
  constructor
  · intro h
    have hsnd := congrArg augSnd h
    rw [augSnd_augVec, augSnd_augVec, secondDegreeStep_def] at hsnd
    rw [map_sub, map_sub, map_one, sub_apply, sub_apply, one_apply_eq_self, sub_sub]
    exact eq_sub_of_add_eq (by rw [add_comm]; exact hsnd)
  · intro hk
    rw [secondDegreeStep_def, hk, map_sub, map_sub, map_one, sub_apply, sub_apply,
      one_apply_eq_self]
    congr 1; abel

/-- The block companion matrix `secondDegreeAugG G H` is nonsingular if and only if $H$ is
nonsingular. -/
theorem isUnit_secondDegreeAugG_iff (G H : Matrix (Fin d) (Fin d) ℝ) :
    IsUnit (secondDegreeAugG G H) ↔ IsUnit H := by
  let J : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.fromBlocks 0 1 1 0
  have hJ2 : J * J = 1 := by
    rw [show J = Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 1 1 0 from rfl,
      Matrix.fromBlocks_multiply]
    simp
  have hJ : IsUnit J := isUnit_iff_exists_inv.mpr ⟨J, hJ2⟩
  have hprod : J * secondDegreeAugG G H = Matrix.fromBlocks H G 0 1 := by
    rw [show J = Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 1 1 0 from rfl,
      secondDegreeAugG_def, Matrix.fromBlocks_multiply]
    simp
  have hmul : IsUnit (J * secondDegreeAugG G H) ↔ IsUnit J ∧ IsUnit (secondDegreeAugG G H) :=
    IsUnit.mul_iff
  rw [hprod, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    mul_one, ← Matrix.isUnit_iff_isUnit_det] at hmul
  exact (by simpa [hJ] using hmul : IsUnit H ↔ IsUnit (secondDegreeAugG G H)).symm

private lemma tendsto_pow_atTop_nhds_zero_iff_spectralRadius_map_lt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    Tendsto (fun m : ℕ ↦ M ^ m) atTop (nhds 0) ↔
      spectralRadius ℂ (M.map Complex.ofReal) < 1 := by
  have hpow : ∀ m : ℕ, (M.map Complex.ofReal) ^ m = (M ^ m).map Complex.ofReal := fun m ↦ by
    change (Complex.ofRealHom.mapMatrix M) ^ m = Complex.ofRealHom.mapMatrix (M ^ m)
    rw [map_pow]
  have hcont_ofReal : Continuous (fun A : Matrix ι ι ℝ ↦ A.map Complex.ofReal) :=
    continuous_matrix fun i j ↦
      Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  have hcont_re : Continuous (fun C : Matrix ι ι ℂ ↦ C.map Complex.re) :=
    continuous_matrix fun i j ↦
      Complex.continuous_re.comp ((continuous_apply j).comp (continuous_apply i))
  rw [← Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one]
  constructor
  · intro hM
    have h0 : (0 : Matrix ι ι ℝ).map Complex.ofReal = 0 := by ext i j; simp
    have ht := (hcont_ofReal.tendsto 0).comp hM
    rw [h0] at ht
    exact ht.congr fun m ↦ (hpow m).symm
  · intro hC
    have h0 : (0 : Matrix ι ι ℂ).map Complex.re = 0 := by ext i j; simp
    have ht := (hcont_re.tendsto 0).comp hC
    rw [h0] at ht
    refine ht.congr fun m ↦ ?_
    change ((M.map Complex.ofReal) ^ m).map Complex.re = M ^ m
    rw [hpow m]
    ext i j; simp

/-- Spectral-radius equivalence for powers of the augmented companion matrix $\tilde{G}$:
$\tilde{G}^m \to 0$ if and only if $\rho(\tilde{G}) < 1$. -/
theorem tendsto_secondDegreeAugG_pow_iff_spectralRadius_lt_one (G H : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun m : ℕ ↦ (secondDegreeAugG G H) ^ m) atTop (nhds 0) ↔
      spectralRadius ℂ ((secondDegreeAugG G H).map Complex.ofReal) < 1 :=
  tendsto_pow_atTop_nhds_zero_iff_spectralRadius_map_lt_one (secondDegreeAugG G H)

/-- Convergence of the second-degree iterate $x_m \to x$ for all initial pairs $(x_0, x_1)$ when
$k = (I_d - G - H) x$ and $\rho(\tilde{G}) < 1$. -/
theorem tendsto_secondDegreeIterate_of_spectralRadius_lt_one
    (G H : Matrix (Fin d) (Fin d) ℝ) {k x : EuclideanSpace ℝ (Fin d)}
    (hk : k = toEuclideanCLM (𝕜 := ℝ) (1 - G - H) x)
    (hrho : spectralRadius ℂ ((secondDegreeAugG G H).map Complex.ofReal) < 1)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (secondDegreeIterate G H k x₀ x₁) atTop (nhds x) := by
  have hfp : IsFixedPointConsistent (secondDegreeAugG G H) (augVec 0 k) (augVec x x) :=
    (isFixedPointConsistent_secondDegreeAug_iff G H k x).mpr hk
  have hpow : Tendsto (fun m ↦ (secondDegreeAugG G H) ^ m) atTop (nhds 0) :=
    (tendsto_secondDegreeAugG_pow_iff_spectralRadius_lt_one G H).mpr hrho
  have herr_aug : Tendsto
      (fun m ↦ toEuclideanCLM (𝕜 := ℝ) ((secondDegreeAugG G H) ^ m) (augVec x x - augVec x₀ x₁))
      atTop (nhds 0) := by
    have hcont : Continuous fun M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ ↦
        WithLp.toLp 2 (M *ᵥ (augVec x x - augVec x₀ x₁).ofLp) := by
      refine (EuclideanSpace.equiv (Fin d ⊕ Fin d) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ ?_)
      simp only [mulVec, dotProduct]; fun_prop
    have ht := (hcont.tendsto 0).comp hpow
    have h0 : WithLp.toLp 2 ((0 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) *ᵥ
        (augVec x x - augVec x₀ x₁).ofLp) = 0 := by simp
    rw [h0] at ht
    exact ht.congr fun m ↦ rfl
  have hlim_aug : Tendsto
      (fun m ↦ stationaryIterate (secondDegreeAugG G H) (augVec 0 k) (augVec x₀ x₁) m)
      atTop (nhds (augVec x x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have heq : (fun m ↦ ‖stationaryIterate (secondDegreeAugG G H) (augVec 0 k) (augVec x₀ x₁) m -
        augVec x x‖) = fun m ↦
          ‖toEuclideanCLM (𝕜 := ℝ) ((secondDegreeAugG G H) ^ m) (augVec x x - augVec x₀ x₁)‖ := by
      funext m
      rw [norm_sub_rev, stationaryIterate_error_eq hfp (augVec x₀ x₁) m]
    rw [heq]
    simpa using herr_aug.norm
  have hfst := (continuous_augFst.tendsto (augVec x x)).comp hlim_aug
  rw [augFst_augVec] at hfst
  exact hfst.congr fun m ↦ augFst_stationaryIterate_secondDegreeAug G H k x₀ x₁ m

/-- Necessary and sufficient spectral-radius convergence criterion for second-degree linear
methods: under $k = (I_d - G - H) x$, $x_m \to x$ for all initial pairs $(x_0, x_1)$ if and only
if $\rho(\tilde{G}) < 1$. -/
theorem forall_tendsto_secondDegreeIterate_iff_spectralRadius_lt_one
    (G H : Matrix (Fin d) (Fin d) ℝ) {k x : EuclideanSpace ℝ (Fin d)}
    (hk : k = toEuclideanCLM (𝕜 := ℝ) (1 - G - H) x) :
    (∀ x₀ x₁ : EuclideanSpace ℝ (Fin d),
        Tendsto (secondDegreeIterate G H k x₀ x₁) atTop (nhds x)) ↔
      spectralRadius ℂ ((secondDegreeAugG G H).map Complex.ofReal) < 1 := by
  refine ⟨fun hconv ↦ ?_, fun hrho x₀ x₁ ↦
    tendsto_secondDegreeIterate_of_spectralRadius_lt_one G H hk hrho x₀ x₁⟩
  have hfp : IsFixedPointConsistent (secondDegreeAugG G H) (augVec 0 k) (augVec x x) :=
    (isFixedPointConsistent_secondDegreeAug_iff G H k x).mpr hk
  rw [← tendsto_secondDegreeAugG_pow_iff_spectralRadius_lt_one]
  change Tendsto (fun m (i j : Fin d ⊕ Fin d) ↦ ((secondDegreeAugG G H) ^ m) i j) atTop (nhds 0)
  rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
  let ej : EuclideanSpace ℝ (Fin d ⊕ Fin d) := EuclideanSpace.single j (1 : ℝ)
  let x₀ : EuclideanSpace ℝ (Fin d) := x - augFst ej
  let x₁ : EuclideanSpace ℝ (Fin d) := x - augSnd ej
  have hdiff : augVec x x - augVec x₀ x₁ = ej := by
    rw [augVec_sub]
    simp [x₀, x₁]
  have hconv₀ := hconv x₀ x₁
  have hconv₁ : Tendsto (fun m ↦ secondDegreeIterate G H k x₀ x₁ (m + 1)) atTop (nhds x) :=
    (tendsto_add_atTop_iff_nat 1).mpr hconv₀
  have herr_fst : Tendsto (fun m ↦ x - secondDegreeIterate G H k x₀ x₁ m) atTop (nhds 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := x)).sub hconv₀
  have herr_snd : Tendsto (fun m ↦ x - secondDegreeIterate G H k x₀ x₁ (m + 1))
      atTop (nhds 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := x)).sub hconv₁
  have herr_aug : Tendsto
      (fun m ↦ toEuclideanCLM (𝕜 := ℝ) ((secondDegreeAugG G H) ^ m) ej) atTop (nhds 0) := by
    have heq : (fun m ↦ toEuclideanCLM (𝕜 := ℝ) ((secondDegreeAugG G H) ^ m) ej) =
        fun m ↦ augVec (x - secondDegreeIterate G H k x₀ x₁ m)
          (x - secondDegreeIterate G H k x₀ x₁ (m + 1)) := by
      funext m
      rw [← hdiff, ← stationaryIterate_error_eq hfp (augVec x₀ x₁) m,
        stationaryIterate_secondDegreeAug, augVec_sub]
    rw [heq]
    have h0 : (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) = augVec 0 0 := by
      ext (a | a) <;> simp [augVec_def]
    rw [h0]
    exact (continuous_augVec.tendsto (0, 0)).comp (herr_fst.prodMk_nhds herr_snd)
  have hcoord := ((EuclideanSpace.proj i).continuous.tendsto 0).comp herr_aug
  refine hcoord.congr' (Filter.Eventually.of_forall fun m ↦ ?_)
  change ((secondDegreeAugG G H) ^ m *ᵥ (PiLp.single 2 j (1 : ℝ)).ofLp) i =
    ((secondDegreeAugG G H) ^ m) i j
  simp

/-- If $\rho(\tilde{G}) < 1$, then the augmented second-degree covariance sequence
`stationaryCov (secondDegreeAugG G H) S₀` converges to $0$. -/
theorem tendsto_secondDegreeAugCov_of_spectralRadius_lt_one (G H : Matrix (Fin d) (Fin d) ℝ)
    (S₀ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (hrho : spectralRadius ℂ ((secondDegreeAugG G H).map Complex.ofReal) < 1) :
    Tendsto (stationaryCov (secondDegreeAugG G H) S₀) atTop (nhds 0) := by
  have hpow := (tendsto_secondDegreeAugG_pow_iff_spectralRadius_lt_one G H).mpr hrho
  have hcont : Continuous (fun M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ ↦ M * S₀ * Mᵀ) := by
    fun_prop
  have hlim := (hcont.tendsto 0).comp hpow
  simp only [zero_mul] at hlim
  exact hlim.congr fun m ↦ (stationaryCov_def (secondDegreeAugG G H) S₀ m).symm

end SecondDegree
end Papers.arxiv_2012_12615
