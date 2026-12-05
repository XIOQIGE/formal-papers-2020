module

public import Papers.arxiv_2012_14568.Unlinking

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Concrete Non-Convex Witnesses and Hypothesis Sharpness

This module verifies that the main unlinking theorems in `Unlinking` are inhabited by genuine
non-convex, non-axis-aligned symmetric quasi-convex polynomials, and proves that both key hypotheses
(`Function.Even` and `QuasiconvexOn`) of Theorem 2.6 (`ProbabilityTheory.unlinking_of_cov_eq_zero`)
are essential.

## Main declarations

- `Witnesses.fWit` and `Witnesses.gWit`: rotated degree-6 symmetric, quasi-convex, **non-convex**
  polynomials on `ℝ²` (`(X 0 ± X 1)⁶ - 3(X 0 ± X 1)⁴ + 4(X 0 ± X 1)²`) that are independent under
  the standard Gaussian measure (`Witnesses.fWit_gWit_indepFun`), satisfy `concordantOrder = 0`,
  and are unlinked (`Witnesses.fWit_gWit_unlinked`), together with a non-zero-constant shifted
  instance (`Witnesses.fWit_gWit_shifted_unlinked`).
- `Witnesses.evenSharpU` and `Witnesses.evenSharpV`: `X 0` and `(X 0 + X 1)²` on `ℝ²`, which are
  quasi-convex, vanish at `0`, and have zero standard Gaussian covariance, yet are not unlinked
  because `evenSharpU` is not even.
- `Witnesses.qcSharpU` and `Witnesses.qcSharpV`: `X 0² + X 1²` and `X 0⁴ - 6 • X 0²` on `ℝ²`, which
  are even, vanish at `0`, and have zero standard Gaussian covariance, yet are not unlinked because
  `qcSharpV` is not quasi-convex.

## Source correspondence

- `main.tex`:
  - Concrete non-convex witness for Theorem 1.1 (lines 112–114),
    Theorem 2.6 (lines 318–328), and Remark 2.7 (lines 452–458):
    `Witnesses.fWit_gWit_unlinked`, `Witnesses.fWit_gWit_shifted_unlinked`.
  - Sharpness witnesses for Theorem 2.6 (lines 318–328):
    `Witnesses.evenSharp_not_unlinked`, `Witnesses.qcSharp_not_unlinked`.
-/

public section

noncomputable section

open MeasureTheory MvPolynomial ProbabilityTheory
open scoped Nat RealInnerProductSpace

namespace Papers.«arxiv_2012_14568»

open MvPolynomial ProbabilityTheory

namespace Witnesses

private lemma stdGaussian_fin2_eq_map_prod :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ WithLp.toLp (2 : ENNReal) ![p.1, p.2]) =
      stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  let e : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)).symm
  have hpi : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map e =
      Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1) :=
    (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gaussianReal 0 1)).symm.map_eq
  rw [← map_pi_eq_stdGaussian (ι := Fin 2), ← hpi,
    Measure.map_map (by fun_prop) e.measurable]
  refine congrArg (fun g ↦ Measure.map g ((gaussianReal 0 1).prod (gaussianReal 0 1))) ?_
  funext ⟨a, b⟩
  ext i
  fin_cases i <;> rfl

private lemma integral_stdGaussian_fin2 {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Measurable f) :
    ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) =
      ∫ p : ℝ × ℝ, f (WithLp.toLp 2 ![p.1, p.2])
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  rw [← stdGaussian_fin2_eq_map_prod, integral_map (by fun_prop) hf.aestronglyMeasurable]

private lemma integral_pow_gaussianReal_std (k : ℕ) :
    ∫ z : ℝ, z ^ k ∂gaussianReal 0 1 = if Even k then ((k - 1 : ℕ)‼ : ℝ) else 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    simp only [hev, ↓reduceIte]
    rw [show m + m = 2 * m by ring]
    simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m
  · have hodd : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    simp only [hodd, ↓reduceIte]
    simpa [_root_.ProbabilityTheory.centralMoment, integral_id_gaussianReal] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 m

private lemma eval_line_quasiconvex (ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (g : Polynomial ℝ) (hg : StrictMono (fun s ↦ g.eval s)) :
    QuasiconvexOn ℝ Set.univ (fun x ↦ g.eval ((ℓ x) ^ 2)) := by
  rw [quasiconvexOn_univ_iff_Icc]
  intro α hα x y
  have hsq : ConvexOn ℝ Set.univ (fun z ↦ (ℓ z) ^ 2) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [map_add, map_smul, smul_eq_mul]
    nlinarith [sq_nonneg (ℓ u - ℓ v), mul_nonneg ha hb]
  have hconv := hsq.2 (Set.mem_univ x) (Set.mem_univ y) hα.1 (sub_nonneg.mpr hα.2)
    (add_sub_cancel α 1)
  have hle : (ℓ (α • x + (1 - α) • y)) ^ 2 ≤ max ((ℓ x) ^ 2) ((ℓ y) ^ 2) := by
    refine hconv.trans ?_
    simp only [smul_eq_mul]
    rcases le_total ((ℓ x) ^ 2) ((ℓ y) ^ 2) with hxy | hyx
    · rw [max_eq_right hxy]
      nlinarith [hα.1, sub_nonneg.mpr hα.2]
    · rw [max_eq_left hyx]
      nlinarith [hα.1, sub_nonneg.mpr hα.2]
  have hmono := hg.monotone hle
  rcases le_total ((ℓ x) ^ 2) ((ℓ y) ^ 2) with hxy | hyx
  · rw [max_eq_right hxy] at hmono
    exact hmono.trans (le_max_right _ _)
  · rw [max_eq_left hyx] at hmono
    exact hmono.trans (le_max_left _ _)

private lemma not_convex_of_eval_line_midpoint {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (p q m : EuclideanSpace ℝ (Fin 2))
    (hm : m = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q)
    (hgt : (1 / 2 : ℝ) * f p + (1 / 2 : ℝ) * f q < f m) : False := by
  have hle := hf.2 (Set.mem_univ p) (Set.mem_univ q) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [← hm] at hle
  exact not_le_of_gt hgt (by simpa [smul_eq_mul] using hle)

private lemma not_even_of_val_ne {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (heven : Function.Even f) (x : EuclideanSpace ℝ (Fin 2)) (hne : f (-x) ≠ f x) : False :=
  hne (heven x)

private lemma const_of_dependsOnlyOn_empty {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : DependsOnlyOn {i : Fin 2 | i.1 < 0} f) (y : EuclideanSpace ℝ (Fin 2)) :
    f y = f 0 := by
  rw [dependsOnlyOn_def] at hf
  refine hf y 0 fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq, not_lt_zero] at hi

/-- Strictly increasing cubic polynomial $g(s) = s^3 - 3 s^2 + 4 s$ with
$g'(s) = 3(s - 1)^2 + 1 \ge 1$. -/
@[expose]
def witnessCubic : Polynomial ℝ :=
  _root_.Polynomial.X ^ 3 - _root_.Polynomial.C 3 * _root_.Polynomial.X ^ 2 +
    _root_.Polynomial.C 4 * _root_.Polynomial.X

@[simp]
theorem eval_witnessCubic (s : ℝ) : witnessCubic.eval s = s ^ 3 - 3 * s ^ 2 + 4 * s := by
  simp [witnessCubic]

/-- `witnessCubic` is strictly increasing on `ℝ`. -/
theorem witnessCubic_strictMono : StrictMono (fun s ↦ witnessCubic.eval s) := by
  refine strictMono_of_hasDerivAt_pos (fun s ↦ witnessCubic.hasDerivAt s) fun s ↦ ?_
  have hval : witnessCubic.derivative.eval s = 3 * (s - 1) ^ 2 + 1 := by
    simp only [witnessCubic, _root_.Polynomial.derivative_add, _root_.Polynomial.derivative_sub,
      _root_.Polynomial.derivative_mul, _root_.Polynomial.derivative_C,
      _root_.Polynomial.derivative_X_pow, _root_.Polynomial.derivative_X, zero_mul, zero_add,
      _root_.Polynomial.eval_add, _root_.Polynomial.eval_sub, _root_.Polynomial.eval_mul,
      _root_.Polynomial.eval_C, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X,
      _root_.Polynomial.eval_one]
    ring
  rw [hval]
  positivity

/-- Rotated symmetric quasi-convex non-convex polynomial
$f(x_0, x_1) = (x_0 + x_1)^6 - 3(x_0 + x_1)^4 + 4(x_0 + x_1)^2$ on `ℝ²`. -/
@[expose]
def fWit : MvPolynomial (Fin 2) ℝ :=
  (X 0 + X 1) ^ 6 - (3 : ℝ) • (X 0 + X 1) ^ 4 + (4 : ℝ) • (X 0 + X 1) ^ 2

/-- Rotated symmetric quasi-convex non-convex polynomial
$g(x_0, x_1) = (x_0 - x_1)^6 - 3(x_0 - x_1)^4 + 4(x_0 - x_1)^2$ on `ℝ²`. -/
@[expose]
def gWit : MvPolynomial (Fin 2) ℝ :=
  (X 0 - X 1) ^ 6 - (3 : ℝ) • (X 0 - X 1) ^ 4 + (4 : ℝ) • (X 0 - X 1) ^ 2

theorem evalEuclidean_fWit (x : EuclideanSpace ℝ (Fin 2)) :
    evalEuclidean fWit x = witnessCubic.eval ((x 0 + x 1) ^ 2) := by
  simp only [fWit, evalEuclidean_add, evalEuclidean_sub, evalEuclidean_smul, evalEuclidean_pow,
    evalEuclidean_X, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul,
    eval_witnessCubic]
  ring

theorem evalEuclidean_gWit (x : EuclideanSpace ℝ (Fin 2)) :
    evalEuclidean gWit x = witnessCubic.eval ((x 0 - x 1) ^ 2) := by
  simp only [gWit, evalEuclidean_add, evalEuclidean_sub, evalEuclidean_smul, evalEuclidean_pow,
    evalEuclidean_X, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul,
    eval_witnessCubic]
  ring

/-- `fWit` is an even polynomial on `ℝ²`. -/
theorem fWit_even : Function.Even (evalEuclidean fWit) := fun x ↦ by
  simp only [evalEuclidean_fWit, PiLp.neg_apply]
  congr 1
  ring

/-- `gWit` is an even polynomial on `ℝ²`. -/
theorem gWit_even : Function.Even (evalEuclidean gWit) := fun x ↦ by
  simp only [evalEuclidean_gWit, PiLp.neg_apply]
  congr 1
  ring

/-- `fWit` vanishes at the origin. -/
theorem fWit_zero : evalEuclidean fWit 0 = 0 := by
  rw [evalEuclidean_fWit]
  simp

/-- `gWit` vanishes at the origin. -/
theorem gWit_zero : evalEuclidean gWit 0 = 0 := by
  rw [evalEuclidean_gWit]
  simp

/-- `fWit` is quasi-convex on `ℝ²`. -/
theorem fWit_quasiconvex : QuasiconvexOn ℝ Set.univ (evalEuclidean fWit) := by
  let ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  have heq : evalEuclidean fWit = fun x ↦ witnessCubic.eval ((ℓ x) ^ 2) := by
    funext x
    exact evalEuclidean_fWit x
  rw [heq]
  exact eval_line_quasiconvex ℓ witnessCubic witnessCubic_strictMono

/-- `gWit` is quasi-convex on `ℝ²`. -/
theorem gWit_quasiconvex : QuasiconvexOn ℝ Set.univ (evalEuclidean gWit) := by
  let ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap -
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  have heq : evalEuclidean gWit = fun x ↦ witnessCubic.eval ((ℓ x) ^ 2) := by
    funext x
    exact evalEuclidean_gWit x
  rw [heq]
  exact eval_line_quasiconvex ℓ witnessCubic witnessCubic_strictMono

/-- `evalEuclidean fWit` is genuinely non-convex on `ℝ²`: along `(t, 0)` its midpoint value at
`t = 3/4` strictly exceeds the average of `t = 1/2` and `t = 1`. -/
theorem fWit_not_convex : ¬ ConvexOn ℝ Set.univ (evalEuclidean fWit) := by
  intro hf
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 0]
  have hm : m = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q := by
    ext i
    fin_cases i
    · simp [p, q, m]
      norm_num
    · simp [p, q, m]
  refine not_convex_of_eval_line_midpoint hf p q m hm ?_
  simp only [evalEuclidean_fWit, p, q, m, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- `evalEuclidean gWit` is genuinely non-convex on `ℝ²`. -/
theorem gWit_not_convex : ¬ ConvexOn ℝ Set.univ (evalEuclidean gWit) := by
  intro hg
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 0]
  have hm : m = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q := by
    ext i
    fin_cases i
    · simp [p, q, m]
      norm_num
    · simp [p, q, m]
  refine not_convex_of_eval_line_midpoint hg p q m hm ?_
  simp only [evalEuclidean_gWit, p, q, m, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- The constancy subspace of `fWit` is the diagonal line spanned by `(1, -1)`. -/
theorem fWit_constancySubspace :
    constancySubspace fWit = Submodule.span ℝ {WithLp.toLp (2 : ENNReal) ![1, -1]} := by
  ext α
  rw [mem_constancySubspace_iff fWit_quasiconvex fWit_zero, Submodule.mem_span_singleton]
  constructor
  · intro hα
    have h1 := hα 1
    rw [one_smul, evalEuclidean_fWit] at h1
    have h0 : witnessCubic.eval 0 = 0 := by simp
    have hsq : (α 0 + α 1) ^ 2 = 0 := witnessCubic_strictMono.injective (h1.trans h0.symm)
    have hsum : α 0 + α 1 = 0 := sq_eq_zero_iff.mp hsq
    refine ⟨α 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · change α 0 * (-1 : ℝ) = α 1
      linarith
  · rintro ⟨c, rfl⟩ t
    rw [evalEuclidean_fWit]
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : t * (c * 1) + t * (c * -1) = 0 := by ring
    rw [h0]
    simp

/-- The constancy subspace of `gWit` is the main diagonal spanned by `(1, 1)`. -/
theorem gWit_constancySubspace :
    constancySubspace gWit = Submodule.span ℝ {WithLp.toLp (2 : ENNReal) ![1, 1]} := by
  ext α
  rw [mem_constancySubspace_iff gWit_quasiconvex gWit_zero, Submodule.mem_span_singleton]
  constructor
  · intro hα
    have h1 := hα 1
    rw [one_smul, evalEuclidean_gWit] at h1
    have h0 : witnessCubic.eval 0 = 0 := by simp
    have hsq : (α 0 - α 1) ^ 2 = 0 := witnessCubic_strictMono.injective (h1.trans h0.symm)
    have hdiff : α 0 - α 1 = 0 := sq_eq_zero_iff.mp hsq
    refine ⟨α 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · change α 0 * (1 : ℝ) = α 1
      linarith
  · rintro ⟨c, rfl⟩ t
    rw [evalEuclidean_gWit]
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : t * (c * 1) - t * (c * 1) = 0 := by ring
    rw [h0]
    simp

/-- `fWit` and `gWit` have concordant order `0`. -/
theorem fWit_gWit_concordantOrder : concordantOrder fWit gWit = 0 := by
  have hle : (constancySubspace fWit)ᗮ ≤ constancySubspace gWit := by
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    have hu : WithLp.toLp (2 : ENNReal) ![1, -1] ∈ constancySubspace fWit := by
      rw [fWit_constancySubspace]
      exact Submodule.subset_span (Set.mem_singleton _)
    have hinner := hv _ hu
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_neg] at hinner
    have hv_eq : v 0 = v 1 := by linarith
    rw [gWit_constancySubspace, Submodule.mem_span_singleton]
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i <;> simp [hv_eq]
  rw [concordantOrder_def, inf_eq_left.mpr hle, Nat.sub_self]

/-- The polynomials `fWit` and `gWit` are independent under the standard Gaussian measure
on `ℝ²`. -/
theorem fWit_gWit_indepFun :
    IndepFun (evalEuclidean fWit) (evalEuclidean gWit)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  let e₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let e₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let L₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := e₀ + e₁
  let L₂ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := e₀ - e₁
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ := L₁.prod L₂
  have hL_eq : ⇑L = fun x : EuclideanSpace ℝ (Fin 2) ↦ (L₁ x, L₂ x) := rfl
  have hL_gauss : HasGaussianLaw (fun x : EuclideanSpace ℝ (Fin 2) ↦ (L₁ x, L₂ x))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hL_eq]
    exact (IsGaussian.hasGaussianLaw_id
      (μ := stdGaussian (EuclideanSpace ℝ (Fin 2)))).map_fun L
  have hL₁_lp : MemLp L₁ 2 (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin 2))) L₁ 2 (by simp)
  have hL₂_lp : MemLp L₂ 2 (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin 2))) L₂ 2 (by simp)
  have hcov : cov[⇑L₁, ⇑L₂; stdGaussian (EuclideanSpace ℝ (Fin 2))] = 0 := by
    rw [covariance_eq_sub hL₁_lp hL₂_lp, integral_strongDual_stdGaussian L₁,
      integral_strongDual_stdGaussian L₂]
    have hprod : ∫ x, (⇑L₁ * ⇑L₂) x ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = 0 := by
      rw [integral_stdGaussian_fin2 (by fun_prop)]
      have hintegrand : (fun p : ℝ × ℝ ↦ (⇑L₁ * ⇑L₂) (WithLp.toLp 2 ![p.1, p.2])) =
          fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.2 ^ 2 := by
        funext ⟨a, b⟩
        change (a + b) * (a - b) = a ^ 2 - b ^ 2
        ring
      rw [hintegrand]
      let ν := gaussianReal (0 : ℝ) 1
      have hp1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (ν.prod ν) :=
        (TauCeti.integrable_pow_gaussianReal (μ := 0) (v := 1) 2).comp_fst ν
      have hp2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (ν.prod ν) :=
        (TauCeti.integrable_pow_gaussianReal (μ := 0) (v := 1) 2).comp_snd ν
      rw [integral_sub hp1 hp2, integral_fun_fst (f := fun z : ℝ ↦ z ^ 2),
        integral_fun_snd (f := fun z : ℝ ↦ z ^ 2), probReal_univ, one_smul]
      have hsq : ∫ z : ℝ, z ^ 2 ∂ν = 1 := by
        simpa [ν] using TauCeti.Probability.integral_sq_gaussianReal (0 : ℝ) 1
      rw [hsq, sub_self]
    rw [hprod]
    ring
  have hindep_lin : IndepFun L₁ L₂ (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    hL_gauss.indepFun_of_covariance_eq_zero hcov
  let ψ : ℝ → ℝ := fun t ↦ witnessCubic.eval (t ^ 2)
  have hψ_meas : Measurable ψ := by
    refine Continuous.measurable ?_
    simp only [ψ, eval_witnessCubic]
    fun_prop
  have hf_eq : evalEuclidean fWit = ψ ∘ L₁ := by
    funext x
    exact evalEuclidean_fWit x
  have hg_eq : evalEuclidean gWit = ψ ∘ L₂ := by
    funext x
    exact evalEuclidean_gWit x
  rw [hf_eq, hg_eq]
  exact hindep_lin.comp hψ_meas hψ_meas

/-- The standard Gaussian covariance between `fWit` and `gWit` vanishes. -/
theorem fWit_gWit_cov_eq_zero :
    cov[evalEuclidean fWit, evalEuclidean gWit; stdGaussian (EuclideanSpace ℝ (Fin 2))] = 0 :=
  fWit_gWit_indepFun.covariance_eq_zero
    (memLp_two_evalEuclidean_stdGaussian fWit) (memLp_two_evalEuclidean_stdGaussian gWit)

/-- Non-vacuous witness showing `ProbabilityTheory.unlinking_of_indepFun_stdGaussian` is
inhabited by genuinely non-convex, non-axis-aligned symmetric quasi-convex polynomials. -/
theorem fWit_gWit_unlinked : AreUnlinked (evalEuclidean fWit) (evalEuclidean gWit) :=
  unlinking_of_indepFun_stdGaussian fWit_even gWit_even fWit_quasiconvex gWit_quasiconvex
    fWit_gWit_indepFun

/-- Witness for `ProbabilityTheory.unlinking_of_cov_eq_zero_of_even_quasiconvex` with nonzero
constant terms `evalEuclidean (fWit + C 1) 0 = 1` and `evalEuclidean (gWit + C 2) 0 = 2`. -/
theorem fWit_gWit_shifted_unlinked :
    AreUnlinked (evalEuclidean (fWit + C 1)) (evalEuclidean (gWit + C 2)) := by
  have hev1 : Function.Even (evalEuclidean (fWit + C 1)) := fun x ↦ by
    simp only [evalEuclidean_add, evalEuclidean_C, Pi.add_apply, fWit_even x]
  have hev2 : Function.Even (evalEuclidean (gWit + C 2)) := fun x ↦ by
    simp only [evalEuclidean_add, evalEuclidean_C, Pi.add_apply, gWit_even x]
  have hqc1 : QuasiconvexOn ℝ Set.univ (evalEuclidean (fWit + C 1)) := by
    rw [quasiconvexOn_univ_iff_Icc]
    intro α hα x y
    have h := (quasiconvexOn_univ_iff_Icc.mp fWit_quasiconvex) α hα x y
    simp only [evalEuclidean_add, evalEuclidean_C, Pi.add_apply]
    rw [max_add_add_right]
    exact add_le_add h le_rfl
  have hqc2 : QuasiconvexOn ℝ Set.univ (evalEuclidean (gWit + C 2)) := by
    rw [quasiconvexOn_univ_iff_Icc]
    intro α hα x y
    have h := (quasiconvexOn_univ_iff_Icc.mp gWit_quasiconvex) α hα x y
    simp only [evalEuclidean_add, evalEuclidean_C, Pi.add_apply]
    rw [max_add_add_right]
    exact add_le_add h le_rfl
  have hcov : cov[evalEuclidean (fWit + C 1), evalEuclidean (gWit + C 2);
      stdGaussian (EuclideanSpace ℝ (Fin 2))] = 0 := by
    have h1 : evalEuclidean (fWit + C 1) = fun x ↦ evalEuclidean fWit x + 1 := by
      funext x; simp
    have h2 : evalEuclidean (gWit + C 2) = fun x ↦ evalEuclidean gWit x + 2 := by
      funext x; simp
    rw [h1, h2, covariance_add_const_left (integrable_evalEuclidean_stdGaussian fWit),
      covariance_add_const_right (integrable_evalEuclidean_stdGaussian gWit)]
    exact fWit_gWit_cov_eq_zero
  exact unlinking_of_cov_eq_zero_of_even_quasiconvex
    (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin 2))))
    hev1 hev2 hqc1 hqc2 hcov

/-- First polynomial in the symmetry-sharpness pair: $U(x_0, x_1) = x_0$ on `ℝ²`. -/
@[expose]
def evenSharpU : MvPolynomial (Fin 2) ℝ := X 0

/-- Second polynomial in the symmetry-sharpness pair: $V(x_0, x_1) = (x_0 + x_1)^2$ on `ℝ²`. -/
@[expose]
def evenSharpV : MvPolynomial (Fin 2) ℝ := (X 0 + X 1) ^ 2

/-- `evenSharpU` is quasi-convex on `ℝ²`. -/
theorem evenSharpU_quasiconvex : QuasiconvexOn ℝ Set.univ (evalEuclidean evenSharpU) := by
  rw [quasiconvexOn_univ_iff_Icc]
  intro α hα x y
  simp only [evenSharpU, evalEuclidean_X, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases le_total (x 0) (y 0) with hxy | hyx
  · rw [max_eq_right hxy]
    nlinarith [hα.1, sub_nonneg.mpr hα.2]
  · rw [max_eq_left hyx]
    nlinarith [hα.1, sub_nonneg.mpr hα.2]

/-- `evenSharpV` is quasi-convex on `ℝ²`. -/
theorem evenSharpV_quasiconvex : QuasiconvexOn ℝ Set.univ (evalEuclidean evenSharpV) := by
  let ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  have heq : evalEuclidean evenSharpV = fun x ↦ _root_.Polynomial.X.eval ((ℓ x) ^ 2) := by
    funext x
    simp [evenSharpV, ℓ]
  rw [heq]
  exact eval_line_quasiconvex ℓ _root_.Polynomial.X fun _ _ h ↦ by simpa using h

/-- `evenSharpV` is an even polynomial on `ℝ²`. -/
theorem evenSharpV_even : Function.Even (evalEuclidean evenSharpV) := fun x ↦ by
  simp only [evenSharpV, evalEuclidean_pow, evalEuclidean_add, evalEuclidean_X, Pi.pow_apply,
    Pi.add_apply, PiLp.neg_apply]
  ring

/-- `evenSharpU` is not an even function on `ℝ²`. -/
theorem evenSharpU_not_even : ¬ Function.Even (evalEuclidean evenSharpU) := fun h ↦
  not_even_of_val_ne h (WithLp.toLp 2 ![1, 0]) (by simp [evenSharpU]; norm_num)

/-- The standard Gaussian covariance between `evenSharpU` and `evenSharpV` vanishes. -/
theorem evenSharp_cov_eq_zero :
    cov[evalEuclidean evenSharpU, evalEuclidean evenSharpV;
      stdGaussian (EuclideanSpace ℝ (Fin 2))] = 0 := by
  rw [covariance_eq_sub (memLp_two_evalEuclidean_stdGaussian evenSharpU)
    (memLp_two_evalEuclidean_stdGaussian evenSharpV)]
  have hoddU : Function.Odd (evalEuclidean evenSharpU) := fun x ↦ by
    simp [evenSharpU]
  have hoddUV : Function.Odd (evalEuclidean evenSharpU * evalEuclidean evenSharpV) :=
    fun x ↦ by
      simp only [Pi.mul_apply, hoddU x, evenSharpV_even x, neg_mul]
  have h0U : ∫ x, evalEuclidean evenSharpU x ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = 0 := by
    have h := _root_.ProbabilityTheory.IsGaussian.integral_comp_sub_eq_zero_of_odd
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) hoddU
    simpa [integral_id_stdGaussian] using h
  have h0UV : ∫ x, (evalEuclidean evenSharpU * evalEuclidean evenSharpV) x
      ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = 0 := by
    have h := _root_.ProbabilityTheory.IsGaussian.integral_comp_sub_eq_zero_of_odd
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) hoddUV
    simpa [integral_id_stdGaussian] using h
  rw [h0UV, h0U]
  ring

/-- Symmetry (`Function.Even`) is essential for `ProbabilityTheory.unlinking_of_cov_eq_zero`:
`evenSharpU` and `evenSharpV` are quasi-convex, vanish at `0`, and have zero Gaussian covariance,
yet are not unlinked. -/
theorem evenSharp_not_unlinked :
    ¬ AreUnlinked (evalEuclidean evenSharpU) (evalEuclidean evenSharpV) := by
  rw [areUnlinked_iff_dependsOnlyOn]
  rintro ⟨L, k, hk, hdepU, hdepV⟩
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hk0)
    subst hk0'
    have hL1 := const_of_dependsOnlyOn_empty hdepU (L.symm (WithLp.toLp 2 ![1, 0]))
    have h0' := const_of_dependsOnlyOn_empty hdepU (L.symm 0)
    simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply, evenSharpU,
      evalEuclidean_X, PiLp.zero_apply, Matrix.cons_val_zero] at hL1 h0'
    linarith
  rw [dependsOnlyOn_def] at hdepU hdepV
  have hk_lt : k < 2 := by
    by_contra hge
    have hk2 : k = 2 := by omega
    subst hk2
    have heq : (evalEuclidean evenSharpV ∘ L) (L.symm (WithLp.toLp 2 ![1, 0])) =
        (evalEuclidean evenSharpV ∘ L) 0 := by
      apply hdepV
      intro i hi
      simp only [Set.mem_ofPred_eq] at hi
      omega
    simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply, map_zero, evenSharpV,
      evalEuclidean_pow, evalEuclidean_add, evalEuclidean_X, Pi.pow_apply, Pi.add_apply,
      PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at heq
    norm_num at heq
  have hk1 : k = 1 := by omega
  subst hk1
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hLe1_0 : (L e1) 0 = 0 := by
    have h := hdepU e1 0 fun i hi ↦ by
      simp only [Set.mem_ofPred_eq] at hi
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      simp [e1]
    simpa [evenSharpU] using h
  have he1_norm : ‖L e1‖ = 1 := by
    rw [L.norm_map]
    simp [e1, PiLp.norm_eq_of_L2]
  have he0_norm : ‖L e0‖ = 1 := by
    rw [L.norm_map]
    simp [e0, PiLp.norm_eq_of_L2]
  have horth : ⟪L e0, L e1⟫ = 0 := by
    rw [L.inner_map_map]
    simp [e0, e1, PiLp.inner_apply, Fin.sum_univ_two]
  have hLe1_1_sq : (L e1 1) ^ 2 = 1 := by
    have hsq : ‖L e1‖ ^ 2 = (L e1 0) ^ 2 + (L e1 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    rw [he1_norm, hLe1_0] at hsq
    linarith
  have hLe1_1_ne : L e1 1 ≠ 0 := fun h ↦ by
    rw [h] at hLe1_1_sq
    norm_num at hLe1_1_sq
  have hLe0_1 : L e0 1 = 0 := by
    have hin : L e0 0 * L e1 0 + L e0 1 * L e1 1 = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two] at horth
      simp only [RCLike.inner_apply, conj_trivial] at horth
      linarith
    rw [hLe1_0, mul_zero, zero_add] at hin
    exact (mul_eq_zero.mp hin).resolve_right hLe1_1_ne
  have hLe0_0_sq : (L e0 0) ^ 2 = 1 := by
    have hsq : ‖L e0‖ ^ 2 = (L e0 0) ^ 2 + (L e0 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    rw [he0_norm, hLe0_1] at hsq
    linarith
  have hV_e0 : (evalEuclidean evenSharpV ∘ L) e0 = 1 := by
    simp only [Function.comp_apply, evenSharpV, evalEuclidean_pow, evalEuclidean_add,
      evalEuclidean_X, Pi.pow_apply, Pi.add_apply, hLe0_1, add_zero]
    exact hLe0_0_sq
  have hV_eq : (evalEuclidean evenSharpV ∘ L) e0 = (evalEuclidean evenSharpV ∘ L) 0 := by
    apply hdepV
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi
    have hi1 : i = 1 := Fin.ext (by omega)
    subst hi1
    simp [e0]
  have hV_0 : (evalEuclidean evenSharpV ∘ L) 0 = 0 := by
    simp [evenSharpV]
  linarith

/-- First polynomial in the quasi-convexity-sharpness pair:
$U(x_0, x_1) = x_0^2 + x_1^2$ on `ℝ²`. -/
@[expose]
def qcSharpU : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2

/-- Second polynomial in the quasi-convexity-sharpness pair:
$V(x_0, x_1) = x_0^4 - 6 x_0^2$ on `ℝ²`. -/
@[expose]
def qcSharpV : MvPolynomial (Fin 2) ℝ := X 0 ^ 4 - (6 : ℝ) • X 0 ^ 2

theorem evalEuclidean_qcSharpU (x : EuclideanSpace ℝ (Fin 2)) :
    evalEuclidean qcSharpU x = x 0 ^ 2 + x 1 ^ 2 := by
  simp [qcSharpU]

theorem evalEuclidean_qcSharpV (x : EuclideanSpace ℝ (Fin 2)) :
    evalEuclidean qcSharpV x = x 0 ^ 4 - 6 * x 0 ^ 2 := by
  simp [qcSharpV]

/-- `qcSharpU` is an even polynomial on `ℝ²`. -/
theorem qcSharpU_even : Function.Even (evalEuclidean qcSharpU) := fun x ↦ by
  simp only [evalEuclidean_qcSharpU, PiLp.neg_apply]
  ring

/-- `qcSharpV` is an even polynomial on `ℝ²`. -/
theorem qcSharpV_even : Function.Even (evalEuclidean qcSharpV) := fun x ↦ by
  simp only [evalEuclidean_qcSharpV, PiLp.neg_apply]
  ring

/-- `qcSharpU` is quasi-convex on `ℝ²`. -/
theorem qcSharpU_quasiconvex : QuasiconvexOn ℝ Set.univ (evalEuclidean qcSharpU) := by
  rw [quasiconvexOn_univ_iff_Icc]
  intro α hα x y
  have hconv : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hnorm := (convexOn_norm convex_univ).2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    have hsq_le : (a * ‖u‖ + b * ‖v‖) ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
      have h1 : a * b * (‖u‖ - ‖v‖) ^ 2 ≥ 0 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have h2 : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2 =
          a * b * (‖u‖ - ‖v‖) ^ 2 + (1 - a - b) * (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) := by ring
      nlinarith [hab]
    have h0 : 0 ≤ ‖a • u + b • v‖ := norm_nonneg _
    have hsq := pow_le_pow_left₀ h0 (by simpa [smul_eq_mul] using hnorm) 2
    exact hsq.trans hsq_le
  have hle := hconv.2 (Set.mem_univ x) (Set.mem_univ y) hα.1 (sub_nonneg.mpr hα.2)
    (add_sub_cancel α 1)
  have hnorm_eq : ∀ z : EuclideanSpace ℝ (Fin 2), evalEuclidean qcSharpU z = ‖z‖ ^ 2 := fun z ↦ by
    rw [evalEuclidean_qcSharpU, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  rw [hnorm_eq, hnorm_eq, hnorm_eq]
  refine hle.trans ?_
  simp only [smul_eq_mul]
  rcases le_total (‖x‖ ^ 2) (‖y‖ ^ 2) with hxy | hyx
  · rw [max_eq_right hxy]
    nlinarith [hα.1, sub_nonneg.mpr hα.2]
  · rw [max_eq_left hyx]
    nlinarith [hα.1, sub_nonneg.mpr hα.2]

/-- `qcSharpV` fails quasi-convexity on `ℝ²`. -/
theorem qcSharpV_not_quasiconvex : ¬ QuasiconvexOn ℝ Set.univ (evalEuclidean qcSharpV) := by
  intro hqc
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
  have hle := (quasiconvexOn_univ_iff_Icc.mp hqc) (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩ p q
  have hmid : (1 / 2 : ℝ) • p + (1 - 1 / 2 : ℝ) • q = 0 := by
    ext i
    fin_cases i
    · simp [p, q]
      norm_num
    · simp [p, q]
  rw [hmid] at hle
  simp only [evalEuclidean_qcSharpV, p, q, PiLp.zero_apply, Matrix.cons_val_zero] at hle
  norm_num at hle

/-- The standard Gaussian covariance between `qcSharpU` and `qcSharpV` vanishes. -/
theorem qcSharp_cov_eq_zero :
    cov[evalEuclidean qcSharpU, evalEuclidean qcSharpV;
      stdGaussian (EuclideanSpace ℝ (Fin 2))] = 0 := by
  rw [covariance_eq_sub (memLp_two_evalEuclidean_stdGaussian qcSharpU)
    (memLp_two_evalEuclidean_stdGaussian qcSharpV)]
  let ν := gaussianReal (0 : ℝ) 1
  have hm2 : ∫ z : ℝ, z ^ 2 ∂ν = 1 := by
    have h := integral_pow_gaussianReal_std 2
    norm_num [Nat.doubleFactorial] at h
    exact h
  have hm4 : ∫ z : ℝ, z ^ 4 ∂ν = 3 := by
    have h := integral_pow_gaussianReal_std 4
    norm_num [Nat.doubleFactorial] at h
    exact h
  have hm6 : ∫ z : ℝ, z ^ 6 ∂ν = 15 := by
    have h := integral_pow_gaussianReal_std 6
    norm_num [Nat.doubleFactorial] at h
    exact h
  have hi_pow : ∀ k : ℕ, Integrable (fun z : ℝ ↦ z ^ k) ν := fun k ↦
    TauCeti.integrable_pow_gaussianReal (μ := 0) (v := 1) k
  have hEU : ∫ x, evalEuclidean qcSharpU x ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = 2 := by
    rw [integral_stdGaussian_fin2 (measurable_evalEuclidean qcSharpU)]
    have hfn : (fun p : ℝ × ℝ ↦ evalEuclidean qcSharpU (WithLp.toLp 2 ![p.1, p.2])) =
        fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 := by
      funext ⟨a, b⟩
      simp [qcSharpU]
    rw [hfn, integral_add ((hi_pow 2).comp_fst ν) ((hi_pow 2).comp_snd ν),
      integral_fun_fst (f := fun z : ℝ ↦ z ^ 2),
      integral_fun_snd (f := fun z : ℝ ↦ z ^ 2), probReal_univ, one_smul, hm2]
    norm_num
  have hEV : ∫ x, evalEuclidean qcSharpV x ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = -3 := by
    rw [integral_stdGaussian_fin2 (measurable_evalEuclidean qcSharpV)]
    have hfn : (fun p : ℝ × ℝ ↦ evalEuclidean qcSharpV (WithLp.toLp 2 ![p.1, p.2])) =
        fun p : ℝ × ℝ ↦ p.1 ^ 4 - 6 * p.1 ^ 2 := by
      funext ⟨a, b⟩
      simp [qcSharpV]
    rw [hfn, integral_sub ((hi_pow 4).comp_fst ν) (((hi_pow 2).const_mul 6).comp_fst ν),
      integral_fun_fst (f := fun z : ℝ ↦ z ^ 4),
      integral_fun_fst (f := fun z : ℝ ↦ 6 * z ^ 2),
      probReal_univ, one_smul, integral_const_mul, hm4, hm2]
    norm_num
  have hEUV : ∫ x, (evalEuclidean qcSharpU * evalEuclidean qcSharpV) x
      ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = -6 := by
    rw [integral_stdGaussian_fin2 ((measurable_evalEuclidean qcSharpU).mul
      (measurable_evalEuclidean qcSharpV))]
    let g1 : ℝ → ℝ := fun z ↦ z ^ 6 - 6 * z ^ 4
    let g2 : ℝ → ℝ := fun z ↦ z ^ 4 - 6 * z ^ 2
    have hfn : (fun p : ℝ × ℝ ↦ (evalEuclidean qcSharpU * evalEuclidean qcSharpV)
        (WithLp.toLp 2 ![p.1, p.2])) =
        fun p : ℝ × ℝ ↦ g1 p.1 + g2 p.1 * p.2 ^ 2 := by
      funext ⟨a, b⟩
      simp only [g1, g2, Pi.mul_apply, evalEuclidean_qcSharpU, evalEuclidean_qcSharpV,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hi1 : Integrable g1 ν := (hi_pow 6).sub ((hi_pow 4).const_mul 6)
    have hi2 : Integrable g2 ν := (hi_pow 4).sub ((hi_pow 2).const_mul 6)
    rw [hfn, integral_add (hi1.comp_fst ν) (hi2.mul_prod (hi_pow 2)),
      integral_fun_fst (f := g1), probReal_univ, one_smul,
      integral_prod_mul (f := g2) (g := fun z : ℝ ↦ z ^ 2)]
    simp only [g1, g2]
    rw [integral_sub (hi_pow 6) ((hi_pow 4).const_mul 6),
      integral_sub (hi_pow 4) ((hi_pow 2).const_mul 6), integral_const_mul, integral_const_mul,
      hm6, hm4, hm2]
    norm_num
  rw [hEUV, hEU, hEV]
  norm_num

/-- Quasi-convexity (`QuasiconvexOn`) is essential for
`ProbabilityTheory.unlinking_of_cov_eq_zero`: `qcSharpU` and `qcSharpV` are even, vanish at `0`,
and have zero Gaussian covariance, yet are not unlinked. -/
theorem qcSharp_not_unlinked :
    ¬ AreUnlinked (evalEuclidean qcSharpU) (evalEuclidean qcSharpV) := by
  rw [areUnlinked_iff_dependsOnlyOn]
  rintro ⟨L, k, hk, hdepU, hdepV⟩
  have hnorm_U : ∀ y : EuclideanSpace ℝ (Fin 2),
      evalEuclidean qcSharpU (L y) = y 0 ^ 2 + y 1 ^ 2 := fun y ↦ by
    have hsq1 : evalEuclidean qcSharpU (L y) = ‖L y‖ ^ 2 := by
      rw [evalEuclidean_qcSharpU, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    have hsq2 : ‖L y‖ ^ 2 = ‖y‖ ^ 2 := by rw [L.norm_map]
    rw [hsq1, hsq2, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have hk_ne_0 : k ≠ 0 := by
    intro hk0
    subst hk0
    have heq := const_of_dependsOnlyOn_empty hdepU (WithLp.toLp 2 ![1, 0])
    simp only [Function.comp_apply, hnorm_U, PiLp.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at heq
    norm_num at heq
  rw [dependsOnlyOn_def] at hdepU hdepV
  have hk_ne_1 : k ≠ 1 := by
    intro hk1
    subst hk1
    have heq : (evalEuclidean qcSharpU ∘ L) (WithLp.toLp 2 ![0, 1]) =
        (evalEuclidean qcSharpU ∘ L) 0 := by
      apply hdepU
      intro i hi
      simp only [Set.mem_ofPred_eq] at hi
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      simp
    simp only [Function.comp_apply, hnorm_U, PiLp.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at heq
    norm_num at heq
  have hk2 : k = 2 := by omega
  subst hk2
  have heq : (evalEuclidean qcSharpV ∘ L) (L.symm (WithLp.toLp 2 ![2, 0])) =
      (evalEuclidean qcSharpV ∘ L) 0 := by
    apply hdepV
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi
    omega
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply, map_zero,
    evalEuclidean_qcSharpV, PiLp.zero_apply, Matrix.cons_val_zero] at heq
  norm_num at heq

end Witnesses

end Papers.«arxiv_2012_14568»
