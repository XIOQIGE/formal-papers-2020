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

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import PaperLib.NumericalAnalysis.Approximation.GaussianQuadrature.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.Polynomial

/-!
# Univariate Orthogonal Polynomials on Spherical-Cap Intervals

This module constructs the semi-classical two-parameter univariate orthogonal polynomial family
$\{R_n^{(a, b)}\}_{n \ge 0}$ on $[\alpha, 1]$ ($\alpha \in (-1, 1)$, $a, b \ge 0$) with respect to
the weight $w_R^{(a, b)}(x) = (x - \alpha)^a \rho(x)^b$, where $\rho(x) = \sqrt{1 - x^2}$.

The family is constructed via Gram--Schmidt monic orthogonalization
(`Polynomial.gramSchmidtMonicPoly` from
`PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal`), normalized with respect
to $\omega_R^{(a, b)} = \int_\alpha^1 w_R^{(a, b)}(x)\,\mathrm{d}x$, proven to satisfy the
three-term recurrence relation, and bridged to `Polynomial.IsThreeTermOrthonormalSystem`
(`PaperLib.NumericalAnalysis.Approximation.GaussianQuadrature.Defs`) for Gaussian quadrature.

## Main declarations

* `Papers.«arxiv-2012.11493».rho`: the radial factor $\rho(z) = \sqrt{1 - z^2}$.
* `Papers.«arxiv-2012.11493».weightR`, `Papers.«arxiv-2012.11493».omegaR`,
  `Papers.«arxiv-2012.11493».innerR`: the weight $w_R^{(a, b)}$, normalization constant
  $\omega_R^{(a, b)}$, and normalized weighted inner product $\langle \cdot, \cdot \rangle_{w_R}$.
* `Papers.«arxiv-2012.11493».polyR`, `Papers.«arxiv-2012.11493».recAlphaR`,
  `Papers.«arxiv-2012.11493».recBetaR`: orthonormal polynomials $R_n^{(a, b)}$ and their
  three-term recurrence coefficients.
* `Papers.«arxiv-2012.11493».x_mul_eval_polyR`: three-term recurrence for $R_n^{(a, b)}$.
* `Papers.«arxiv-2012.11493».measureR`, `Papers.«arxiv-2012.11493».orthonormalPolyR`,
  `Papers.«arxiv-2012.11493».isThreeTermOrthonormalSystem_measureR`: measure-theoretic bridge to
  Gaussian quadrature on $[\alpha, 1]$.

## Source correspondence

`spherical-caps.tex` (`arXiv:2012.11493`):
* Section 1 (p. 2): `rho`.
* Definition `\label{def:OPconstruction}` (`\label{eqn:ipgenjac}`, `\label{eqn:ipnormalisation}`):
  `weightR`, `omegaR`, `innerR`, `polyR`, `innerR_polyR`, `polyR_zero`.
* Section 2.2 (`\label{eqn:Rrecurrence}`): `recAlphaR`, `recBetaR`, `X_mul_polyR_zero`,
  `X_mul_polyR_succ`, `x_mul_eval_polyR`.

## Formalization notes

None.
-/

@[expose] public section

open Finset MeasureTheory Polynomial Set
open scoped Polynomial ENNReal

namespace Papers.arxiv_2012_11493

/-! ### Radial factor `ρ(z) = √(1 - z²)` -/

/-- The radial factor $\rho(z) = \sqrt{1 - z^2}$ for spherical coordinates on $\mathbb{S}^2$. -/
noncomputable def rho (z : ℝ) : ℝ :=
  Real.sqrt (1 - z ^ 2)

theorem rho_def (z : ℝ) : rho z = Real.sqrt (1 - z ^ 2) := rfl

@[simp]
theorem rho_nonneg (z : ℝ) : 0 ≤ rho z :=
  Real.sqrt_nonneg _

theorem rho_sq {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) : rho z ^ 2 = 1 - z ^ 2 := by
  rw [rho_def, Real.sq_sqrt (by nlinarith)]

theorem rho_pos {z : ℝ} (hz1 : -1 < z) (hz2 : z < 1) : 0 < rho z := by
  rw [rho_def]
  exact Real.sqrt_pos.mpr (by nlinarith)

theorem rho_ne_zero {z : ℝ} (hz1 : -1 < z) (hz2 : z < 1) : rho z ≠ 0 :=
  (rho_pos hz1 hz2).ne'

@[simp, grind =]
theorem rho_one : rho 1 = 0 := by
  simp [rho_def]

theorem rho_neg_one : rho (-1) = 0 := by
  simp [rho_def]

@[simp, grind =]
theorem rho_zero : rho 0 = 1 := by
  simp [rho_def]

@[simp, grind =]
theorem rho_neg (z : ℝ) : rho (-z) = rho z := by
  simp [rho_def]

theorem rho_cos {φ : ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ ≤ Real.pi) :
    rho (Real.cos φ) = Real.sin φ := by
  have hsq : 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  rw [rho_def, hsq, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφπ)]

theorem continuous_rho : Continuous rho := by
  unfold rho
  fun_prop

theorem hasDerivAt_rho {z : ℝ} (hz1 : -1 < z) (hz2 : z < 1) :
    HasDerivAt rho (-z / rho z) z := by
  have hpos : 0 < 1 - z ^ 2 := by nlinarith
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (0 - (2 : ℕ) * z ^ (2 - 1) * 1) z :=
    (hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).pow 2)
  have h2 : HasDerivAt rho ((0 - (2 : ℕ) * z ^ (2 - 1) * 1) / (2 * Real.sqrt (1 - z ^ 2))) z :=
    h1.sqrt hpos.ne'
  convert h2 using 1
  rw [rho_def]
  field_simp [Real.sqrt_ne_zero'.mpr hpos]
  ring

/-! ### Weight function `weightR` and normalization `omegaR` -/

/-- The univariate weight function $w_R^{(a, b)}(x) = (x - \alpha)^a \rho(x)^b$ on $(\alpha, 1)$. -/
noncomputable def weightR (α a b x : ℝ) : ℝ :=
  (x - α) ^ a * (rho x) ^ b

theorem weightR_def (α a b x : ℝ) : weightR α a b x = (x - α) ^ a * (rho x) ^ b := rfl

@[simp, grind =]
theorem weightR_zero_zero (α x : ℝ) : weightR α 0 0 x = 1 := by
  simp [weightR_def]

theorem weightR_nonneg {α a b x : ℝ} (hx1 : α ≤ x) : 0 ≤ weightR α a b x :=
  mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx1) a) (Real.rpow_nonneg (rho_nonneg x) b)

theorem weightR_pos {α a b x : ℝ} (hα : -1 ≤ α) (hx1 : α < x) (hx2 : x < 1) :
    0 < weightR α a b x :=
  mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx1) a)
    (Real.rpow_pos_of_pos (rho_pos (by linarith) hx2) b)

theorem weightR_eq_pow_nat_even {α a : ℝ} (k : ℕ) {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    weightR α a ((2 * k : ℕ) : ℝ) x = (x - α) ^ a * (1 - x ^ 2) ^ k := by
  rw [weightR_def, Real.rpow_natCast, pow_mul, rho_sq hx1 hx2]

theorem weightR_nat_nat_even {α : ℝ} (a k : ℕ) {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    weightR α (a : ℝ) ((2 * k : ℕ) : ℝ) x = (x - α) ^ a * (1 - x ^ 2) ^ k := by
  rw [weightR_eq_pow_nat_even k hx1 hx2, Real.rpow_natCast]

theorem weightR_add_left {α a₁ a₂ b x : ℝ} (hx : α < x) :
    weightR α (a₁ + a₂) b x = (x - α) ^ a₁ * weightR α a₂ b x := by
  rw [weightR_def, weightR_def, Real.rpow_add (sub_pos.mpr hx), mul_assoc]

theorem weightR_add_right {α a b₁ b₂ x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    weightR α a (b₁ + b₂) x = rho x ^ b₁ * weightR α a b₂ x := by
  rw [weightR_def, weightR_def, Real.rpow_add (rho_pos hx1 hx2)]
  ring

theorem weightR_mul {α a₁ a₂ b₁ b₂ x : ℝ} (hα : -1 ≤ α) (hx1 : α < x) (hx2 : x < 1) :
    weightR α (a₁ + a₂) (b₁ + b₂) x = weightR α a₁ b₁ x * weightR α a₂ b₂ x := by
  rw [weightR_def, weightR_def, weightR_def, Real.rpow_add (sub_pos.mpr hx1),
    Real.rpow_add (rho_pos (by linarith) hx2)]
  ring

theorem weightR_left_endpoint {α a b : ℝ} (ha : 0 < a) : weightR α a b α = 0 := by
  rw [weightR_def, sub_self, Real.zero_rpow ha.ne', zero_mul]

theorem weightR_right_endpoint {α a b : ℝ} (hb : 0 < b) : weightR α a b 1 = 0 := by
  rw [weightR_def, rho_one, Real.zero_rpow hb.ne', mul_zero]

theorem continuousOn_weightR {α a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ContinuousOn (weightR α a b) (Icc α 1) := by
  refine ContinuousOn.mul ?_ ?_
  · exact ((continuous_id.sub continuous_const).continuousOn).rpow_const
      fun x _ ↦ Or.inr ha
  · exact continuous_rho.continuousOn.rpow_const fun x _ ↦ Or.inr hb

theorem continuousOn_weightR_Ioo {α a b : ℝ} (hα : -1 ≤ α) :
    ContinuousOn (weightR α a b) (Ioo α 1) := by
  refine ContinuousOn.mul ?_ ?_
  · exact ((continuous_id.sub continuous_const).continuousOn).rpow_const
      fun x hx ↦ Or.inl (sub_pos.mpr hx.1).ne'
  · exact continuous_rho.continuousOn.rpow_const
      fun x hx ↦ Or.inl (rho_pos (by linarith [hx.1]) hx.2).ne'

theorem hasDerivAt_weightR_even {α a : ℝ} (k : ℕ) {x : ℝ} (hα : -1 ≤ α)
    (hx1 : α < x) (hx2 : x < 1) :
    HasDerivAt (weightR α a ((2 * k : ℕ) : ℝ))
      (a * (x - α) ^ (a - 1) * (1 - x ^ 2) ^ k -
        2 * (k : ℝ) * x * (x - α) ^ a * (1 - x ^ 2) ^ (k - 1)) x := by
  have h_eq : weightR α a ((2 * k : ℕ) : ℝ) =ᶠ[nhds x]
      fun t : ℝ ↦ (t - α) ^ a * (1 - t ^ 2) ^ k := by
    filter_upwards [Ioo_mem_nhds (by linarith : (-1 : ℝ) < x) hx2] with t ht
    exact weightR_eq_pow_nat_even k ht.1.le ht.2.le
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - α) ^ a) (1 * a * (x - α) ^ (a - 1)) x :=
    ((hasDerivAt_id x).sub_const α).rpow_const (p := a) (Or.inl (sub_pos.mpr hx1).ne')
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ k)
      ((k : ℝ) * (1 - x ^ 2) ^ (k - 1) * (0 - (2 : ℕ) * x ^ (2 - 1) * 1)) x := by
    have hbase : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (0 - (2 : ℕ) * x ^ (2 - 1) * 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)
    exact hbase.pow k
  convert h1.mul h2 using 1
  ring

theorem integrableOn_eval_mul_weightR {α a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℝ[X]) :
    IntegrableOn (fun x ↦ q.eval x * weightR α a b x) (Ioo α 1) := by
  refine ((q.continuous.continuousOn.mul (continuousOn_weightR ha hb)).integrableOn_Icc).mono_set
    Ioo_subset_Icc_self

theorem integrableOn_pow_mul_weightR {α a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    IntegrableOn (fun x ↦ x ^ k * weightR α a b x) (Ioo α 1) := by
  simpa using integrableOn_eval_mul_weightR (α := α) ha hb (X ^ k)

theorem intervalIntegrable_eval_mul_weightR {α a b : ℝ} (hα1 : α ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℝ[X]) :
    IntervalIntegrable (fun x ↦ q.eval x * weightR α a b x) volume α 1 :=
  (q.continuous.continuousOn.mul (continuousOn_weightR ha hb)).intervalIntegrable_of_Icc hα1

theorem integral_eval_sq_mul_weightR_pos {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {q : ℝ[X]} (hq : q ≠ 0) :
    0 < ∫ x in Ioo α 1, q.eval x ^ 2 * weightR α a b x := by
  have hcont : ContinuousOn (fun x ↦ q.eval x ^ 2 * weightR α a b x) (Icc α 1) :=
    ((q.continuous.pow 2).continuousOn).mul (continuousOn_weightR ha hb)
  have hnn : ∀ x ∈ Icc α 1, 0 ≤ q.eval x ^ 2 * weightR α a b x := fun x hx ↦
    mul_nonneg (sq_nonneg _) (weightR_nonneg hx.1)
  have hex : ∃ c ∈ Ioo α 1, 0 < q.eval c ^ 2 * weightR α a b c := by
    have hinf : (Ioo α 1).Infinite := Set.Ioo_infinite hα1
    have hfin : (q.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
    obtain ⟨c, hcIoo, hcnot⟩ := (hinf.sdiff hfin).nonempty
    have hqne : q.eval c ≠ 0 := by
      intro h0
      exact hcnot (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hq).mpr h0)))
    exact ⟨c, hcIoo, mul_pos (sq_pos_of_ne_zero hqne) (weightR_pos hα0 hcIoo.1 hcIoo.2)⟩
  obtain ⟨c, hc, hcpos⟩ := hex
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hα1.le]
  exact intervalIntegral.integral_pos hα1 hcont (fun x hx ↦ hnn x (Ioc_subset_Icc_self hx))
    ⟨c, Ioo_subset_Icc_self hc, hcpos⟩

/-- The normalizing constant $\omega_R^{(a, b)} = \int_\alpha^1 w_R^{(a, b)}(x)\,\mathrm{d}x$. -/
noncomputable def omegaR (α a b : ℝ) : ℝ :=
  ∫ x in α..1, weightR α a b x

theorem omegaR_def (α a b : ℝ) : omegaR α a b = ∫ x in α..1, weightR α a b x := rfl

theorem omegaR_eq_setIntegral {α a b : ℝ} (hα1 : α ≤ 1) :
    omegaR α a b = ∫ x in Ioo α 1, weightR α a b x := by
  rw [omegaR_def, intervalIntegral.integral_of_le hα1, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]

theorem omegaR_pos {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < omegaR α a b := by
  rw [omegaR_eq_setIntegral hα1.le]
  have h := integral_eval_sq_mul_weightR_pos hα0 hα1 ha hb (q := 1) one_ne_zero
  simpa using h

theorem omegaR_ne_zero {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    omegaR α a b ≠ 0 :=
  (omegaR_pos hα0 hα1 ha hb).ne'

theorem omegaR_strictAnti_add_two {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    omegaR α a (b + 2) < omegaR α a b := by
  rw [omegaR_def, omegaR_def]
  have hdiff :
      (∫ x in α..1, weightR α a b x) - (∫ x in α..1, weightR α a (b + 2) x) =
        ∫ x in Ioo α 1, x ^ 2 * weightR α a b x := by
    have hi1 : IntervalIntegrable (weightR α a b) volume α 1 :=
      (continuousOn_weightR (α := α) ha hb).intervalIntegrable_of_Icc hα1.le
    have hi2 : IntervalIntegrable (weightR α a (b + 2)) volume α 1 :=
      (continuousOn_weightR (α := α) ha (by linarith)).intervalIntegrable_of_Icc hα1.le
    rw [← intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_of_le hα1.le,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hρ : rho x ^ (b + 2) = rho x ^ b * (1 - x ^ 2) := by
      rw [Real.rpow_add (rho_pos (by linarith [hx.1]) hx.2), Real.rpow_two,
        rho_sq (by linarith [hx.1]) hx.2.le]
    rw [weightR_def, weightR_def, hρ]
    ring
  have hpos : 0 < ∫ x in Ioo α 1, (X : ℝ[X]).eval x ^ 2 * weightR α a b x :=
    integral_eval_sq_mul_weightR_pos hα0 hα1 ha hb Polynomial.X_ne_zero
  simp only [Polynomial.eval_X] at hpos
  linarith

theorem omegaR_zero_zero_zero : omegaR 0 0 0 = 1 := by
  simp [omegaR_def, weightR_zero_zero]

theorem omegaR_zero_zero_two : omegaR 0 0 2 = 2 / 3 := by
  rw [omegaR_def]
  have hcongr : EqOn (weightR 0 0 2) (fun x : ℝ ↦ 1 - x ^ 2) (uIcc 0 1) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    simpa [weightR_def, Real.rpow_two] using rho_sq (by linarith [hx.1]) hx.2
  rw [intervalIntegral.integral_congr hcongr]
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun x : ℝ ↦ x ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, integral_pow]
  norm_num

/-! ### Normalized weighted inner product `innerR` -/

/-- The normalized weighted inner product
$\langle p, q \rangle_{w_R^{(a, b)}} =
(\omega_R^{(a, b)})^{-1} \int_\alpha^1 p(x) q(x) w_R^{(a, b)}(x)\,\mathrm{d}x$. -/
noncomputable def innerR (α a b : ℝ) (p q : ℝ[X]) : ℝ :=
  (omegaR α a b)⁻¹ * ∫ x in α..1, p.eval x * q.eval x * weightR α a b x

theorem innerR_def (α a b : ℝ) (p q : ℝ[X]) :
    innerR α a b p q =
      (omegaR α a b)⁻¹ * ∫ x in α..1, p.eval x * q.eval x * weightR α a b x := rfl

theorem innerR_eq_setIntegral {α a b : ℝ} (hα1 : α ≤ 1) (p q : ℝ[X]) :
    innerR α a b p q =
      (omegaR α a b)⁻¹ * ∫ x in Ioo α 1, p.eval x * q.eval x * weightR α a b x := by
  rw [innerR_def, intervalIntegral.integral_of_le hα1, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]

theorem innerR_comm (α a b : ℝ) (p q : ℝ[X]) : innerR α a b p q = innerR α a b q p := by
  simp only [innerR_def, mul_comm (p.eval _) (q.eval _)]

@[simp, grind =]
theorem innerR_zero_left (α a b : ℝ) (q : ℝ[X]) : innerR α a b 0 q = 0 := by
  simp [innerR_def]

@[simp, grind =]
theorem innerR_zero_right (α a b : ℝ) (p : ℝ[X]) : innerR α a b p 0 = 0 := by
  simp [innerR_def]

theorem innerR_C_mul_left (α a b c : ℝ) (p q : ℝ[X]) :
    innerR α a b (C c * p) q = c * innerR α a b p q := by
  simp only [innerR_def, eval_mul, eval_C]
  have h : (fun x ↦ c * p.eval x * q.eval x * weightR α a b x) =
      fun x ↦ c * (p.eval x * q.eval x * weightR α a b x) := by ext x; ring
  rw [h, intervalIntegral.integral_const_mul]
  ring

theorem innerR_C_mul_right (α a b c : ℝ) (p q : ℝ[X]) :
    innerR α a b p (C c * q) = c * innerR α a b p q := by
  rw [innerR_comm, innerR_C_mul_left, innerR_comm]

theorem innerR_add_left {α a b : ℝ} (hα1 : α ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p₁ p₂ q : ℝ[X]) :
    innerR α a b (p₁ + p₂) q = innerR α a b p₁ q + innerR α a b p₂ q := by
  simp only [innerR_def, eval_add]
  have h : (fun x ↦ (p₁.eval x + p₂.eval x) * q.eval x * weightR α a b x) =
      fun x ↦ p₁.eval x * q.eval x * weightR α a b x +
        p₂.eval x * q.eval x * weightR α a b x := by ext x; ring
  have hi1 : IntervalIntegrable (fun x ↦ p₁.eval x * q.eval x * weightR α a b x) volume α 1 := by
    simpa [eval_mul] using intervalIntegrable_eval_mul_weightR hα1 ha hb (p₁ * q)
  have hi2 : IntervalIntegrable (fun x ↦ p₂.eval x * q.eval x * weightR α a b x) volume α 1 := by
    simpa [eval_mul] using intervalIntegrable_eval_mul_weightR hα1 ha hb (p₂ * q)
  rw [h, intervalIntegral.integral_add hi1 hi2, mul_add]

theorem innerR_add_right {α a b : ℝ} (hα1 : α ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p q₁ q₂ : ℝ[X]) :
    innerR α a b p (q₁ + q₂) = innerR α a b p q₁ + innerR α a b p q₂ := by
  rw [innerR_comm, innerR_add_left hα1 ha hb, innerR_comm, innerR_comm α a b q₂ p]

theorem innerR_sum_left {ι : Type*} {α a b : ℝ} (hα1 : α ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (s : Finset ι) (f : ι → ℝ[X]) (q : ℝ[X]) :
    innerR α a b (∑ i ∈ s, f i) q = ∑ i ∈ s, innerR α a b (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, innerR_add_left hα1 ha hb, ih]

theorem innerR_sum_right {ι : Type*} {α a b : ℝ} (hα1 : α ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (s : Finset ι) (p : ℝ[X]) (g : ι → ℝ[X]) :
    innerR α a b p (∑ i ∈ s, g i) = ∑ i ∈ s, innerR α a b p (g i) := by
  rw [innerR_comm, innerR_sum_left hα1 ha hb]
  exact Finset.sum_congr rfl fun i _ ↦ innerR_comm _ _ _ _ _

theorem innerR_one_one {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    innerR α a b 1 1 = 1 := by
  simp only [innerR_def, eval_one, one_mul, ← omegaR_def]
  exact inv_mul_cancel₀ (omegaR_ne_zero hα0 hα1 ha hb)

/-! ### Construction of orthonormal polynomials `R_n^{(a, b)}` -/

/-- The monic orthogonal polynomial sequence on `(α, 1)` with weight `weightR α a b`. -/
noncomputable def monicR (α a b : ℝ) : ℕ → ℝ[X] :=
  Polynomial.gramSchmidtMonicPoly (Ioo α 1) (weightR α a b)

/-- The squared weighted norm of `monicR α a b n` on `(α, 1)`. -/
noncomputable def normSqMonicR (α a b : ℝ) : ℕ → ℝ :=
  Polynomial.gramSchmidtNormSq (Ioo α 1) (weightR α a b)

theorem monicR_def (α a b : ℝ) :
    monicR α a b = Polynomial.gramSchmidtMonicPoly (Ioo α 1) (weightR α a b) := rfl

theorem normSqMonicR_def (α a b : ℝ) :
    normSqMonicR α a b = Polynomial.gramSchmidtNormSq (Ioo α 1) (weightR α a b) := rfl

/-- The Gram--Schmidt monic polynomials `monicR α a b` satisfy `IsMonicOrthogonalOn`. -/
theorem isMonicOrthogonalOn_monicR {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Polynomial.IsMonicOrthogonalOn (Ioo α 1) (weightR α a b)
      (monicR α a b) (normSqMonicR α a b) :=
  Polynomial.isMonicOrthogonalOn_gramSchmidt (Ioo α 1) (weightR α a b)
    (integrableOn_pow_mul_weightR ha hb)
    (fun _ hq ↦ integral_eval_sq_mul_weightR_pos hα0 hα1 ha hb hq)

theorem normSqMonicR_pos {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : 0 < normSqMonicR α a b n :=
  (isMonicOrthogonalOn_monicR hα0 hα1 ha hb).normSq_pos n

theorem normSqMonicR_zero {α a b : ℝ} (hα1 : α ≤ 1) :
    normSqMonicR α a b 0 = omegaR α a b := by
  rw [normSqMonicR_def, Polynomial.gramSchmidtNormSq_eq, Polynomial.gramSchmidtMonicPoly_zero,
    omegaR_eq_setIntegral hα1]
  simp

/-- The orthonormal polynomial $R_n^{(a, b)} \in \mathbb{R}[X]$ with respect to
$\langle \cdot, \cdot \rangle_{w_R^{(a, b)}}$, having degree $n$ and positive leading coefficient
(Definition `\label{def:OPconstruction}`). -/
noncomputable def polyR (α a b : ℝ) (n : ℕ) : ℝ[X] :=
  C (Real.sqrt (omegaR α a b / normSqMonicR α a b n)) * monicR α a b n

theorem polyR_def (α a b : ℝ) (n : ℕ) :
    polyR α a b n = C (Real.sqrt (omegaR α a b / normSqMonicR α a b n)) * monicR α a b n := rfl

theorem polyR_zero {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    polyR α a b 0 = 1 := by
  rw [polyR_def, normSqMonicR_zero hα1.le, div_self (omegaR_ne_zero hα0 hα1 ha hb),
    Real.sqrt_one, map_one, one_mul, monicR_def, Polynomial.gramSchmidtMonicPoly_zero]

private lemma scale_polyR_pos {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    0 < Real.sqrt (omegaR α a b / normSqMonicR α a b n) :=
  Real.sqrt_pos.mpr (div_pos (omegaR_pos hα0 hα1 ha hb) (normSqMonicR_pos hα0 hα1 ha hb n))

theorem leadingCoeff_polyR {α a b : ℝ} (n : ℕ) :
    (polyR α a b n).leadingCoeff = Real.sqrt (omegaR α a b / normSqMonicR α a b n) := by
  rw [polyR_def, leadingCoeff_mul, leadingCoeff_C, monicR_def,
    (Polynomial.gramSchmidtMonicPoly_monic (Ioo α 1) (weightR α a b) n).leadingCoeff, mul_one]

theorem leadingCoeff_polyR_pos {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : 0 < (polyR α a b n).leadingCoeff := by
  rw [leadingCoeff_polyR]
  exact scale_polyR_pos hα0 hα1 ha hb n

theorem polyR_ne_zero {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : polyR α a b n ≠ 0 :=
  fun h ↦ (leadingCoeff_polyR_pos hα0 hα1 ha hb n).ne' (by rw [h, leadingCoeff_zero])

theorem natDegree_polyR {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : (polyR α a b n).natDegree = n := by
  rw [polyR_def, natDegree_C_mul (scale_polyR_pos hα0 hα1 ha hb n).ne',
    monicR_def, Polynomial.gramSchmidtMonicPoly_natDegree]

theorem degree_polyR {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : (polyR α a b n).degree = n := by
  rw [degree_eq_natDegree (polyR_ne_zero hα0 hα1 ha hb n), natDegree_polyR hα0 hα1 ha hb n]

/-- Orthonormality of $\{R_n^{(a, b)}\}$ with respect to
$\langle \cdot, \cdot \rangle_{w_R^{(a, b)}}$. -/
theorem innerR_polyR {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (m n : ℕ) :
    innerR α a b (polyR α a b m) (polyR α a b n) = if m = n then 1 else 0 := by
  have hO := isMonicOrthogonalOn_monicR hα0 hα1 ha hb
  rw [polyR_def, polyR_def, innerR_C_mul_left, innerR_C_mul_right, innerR_eq_setIntegral hα1.le,
    hO.ortho m n]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    have hω := omegaR_pos hα0 hα1 ha hb
    have hh := hO.normSq_pos m
    calc
      Real.sqrt (omegaR α a b / normSqMonicR α a b m) *
          (Real.sqrt (omegaR α a b / normSqMonicR α a b m) *
            ((omegaR α a b)⁻¹ * normSqMonicR α a b m))
          = (Real.sqrt (omegaR α a b / normSqMonicR α a b m)) ^ 2 *
              (normSqMonicR α a b m / omegaR α a b) := by ring
      _ = (omegaR α a b / normSqMonicR α a b m) * (normSqMonicR α a b m / omegaR α a b) := by
          rw [Real.sq_sqrt (div_nonneg hω.le hh.le)]
      _ = 1 := by field_simp [hω.ne', hh.ne']
  · simp [hmn]

/-- Raw integral orthogonality of $\{R_n^{(a, b)}\}$ on $[\alpha, 1]$. -/
theorem integral_polyR_mul {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (m n : ℕ) :
    ∫ x in α..1, (polyR α a b m).eval x * (polyR α a b n).eval x * weightR α a b x =
      if m = n then omegaR α a b else 0 := by
  have h := innerR_polyR hα0 hα1 ha hb m n
  rw [innerR_def] at h
  have hω := omegaR_ne_zero hα0 hα1 ha hb
  calc
    ∫ x in α..1, (polyR α a b m).eval x * (polyR α a b n).eval x * weightR α a b x
        = omegaR α a b * ((omegaR α a b)⁻¹ *
            ∫ x in α..1, (polyR α a b m).eval x * (polyR α a b n).eval x * weightR α a b x) := by
          field_simp [hω]
    _ = omegaR α a b * (if m = n then 1 else 0) := by rw [h]
    _ = if m = n then omegaR α a b else 0 := by split_ifs <;> ring

/-- Orthogonality of $R_n^{(a, b)}$ to every polynomial of degree strictly less than $n$. -/
theorem innerR_eq_zero_of_natDegree_lt {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {q : ℝ[X]} {n : ℕ} (hq : q = 0 ∨ q.natDegree < n) :
    innerR α a b q (polyR α a b n) = 0 := by
  have hO := isMonicOrthogonalOn_monicR hα0 hα1 ha hb
  rw [polyR_def, innerR_C_mul_right, innerR_eq_setIntegral hα1.le,
    hO.integral_eval_mul_eq_zero_of_natDegree_lt hq]
  ring

theorem integral_eval_mul_polyR_eq_zero_of_natDegree_lt {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {q : ℝ[X]} {n : ℕ} (hq : q = 0 ∨ q.natDegree < n) :
    ∫ x in α..1, q.eval x * (polyR α a b n).eval x * weightR α a b x = 0 := by
  have h := innerR_eq_zero_of_natDegree_lt hα0 hα1 ha hb hq
  rw [innerR_def] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (omegaR_ne_zero hα0 hα1 ha hb))

/-- Orthogonal expansion of any polynomial of degree at most $d$ in the $\{R_j^{(a, b)}\}$ basis. -/
theorem poly_eq_sum_polyR {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℝ[X]) (d : ℕ) (hd : q.natDegree ≤ d) :
    q = ∑ j ∈ range (d + 1), C (innerR α a b q (polyR α a b j)) * polyR α a b j := by
  have hO := isMonicOrthogonalOn_monicR hα0 hα1 ha hb
  have hrepr := hO.eq_sum_proj q d hd
  conv_lhs => rw [hrepr]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [polyR_def, ← mul_assoc, ← C_mul, innerR_C_mul_right, innerR_eq_setIntegral hα1.le]
  congr 2
  have hω := omegaR_pos hα0 hα1 ha hb
  have hh := hO.normSq_pos j
  calc
    (∫ x in Ioo α 1, q.eval x * (monicR α a b j).eval x * weightR α a b x) /
        normSqMonicR α a b j
        = (Real.sqrt (omegaR α a b / normSqMonicR α a b j)) ^ 2 *
            ((omegaR α a b)⁻¹ *
              ∫ x in Ioo α 1, q.eval x * (monicR α a b j).eval x * weightR α a b x) := by
          rw [Real.sq_sqrt (div_nonneg hω.le hh.le)]
          field_simp [hω.ne', hh.ne']
    _ = Real.sqrt (omegaR α a b / normSqMonicR α a b j) *
          ((omegaR α a b)⁻¹ *
            ∫ x in Ioo α 1, q.eval x * (monicR α a b j).eval x * weightR α a b x) *
        Real.sqrt (omegaR α a b / normSqMonicR α a b j) := by ring

/-! ### Three-term recurrence relation (`eqn:Rrecurrence`) -/

/-- Diagonal three-term recurrence coefficient $\alpha_n^{(a, b)}$ for $R_n^{(a, b)}$. -/
noncomputable def recAlphaR (α a b : ℝ) (n : ℕ) : ℝ :=
  Polynomial.monicRecAlpha (Ioo α 1) (weightR α a b) (monicR α a b) (normSqMonicR α a b) n

/-- Off-diagonal three-term recurrence coefficient $\beta_n^{(a, b)}$ for $R_n^{(a, b)}$
(connecting $R_n^{(a, b)}$ and $R_{n+1}^{(a, b)}$). -/
noncomputable def recBetaR (α a b : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (normSqMonicR α a b (n + 1) / normSqMonicR α a b n)

theorem recAlphaR_def (α a b : ℝ) (n : ℕ) :
    recAlphaR α a b n =
      Polynomial.monicRecAlpha (Ioo α 1) (weightR α a b) (monicR α a b) (normSqMonicR α a b) n :=
  rfl

theorem recBetaR_def (α a b : ℝ) (n : ℕ) :
    recBetaR α a b n = Real.sqrt (normSqMonicR α a b (n + 1) / normSqMonicR α a b n) := rfl

theorem recBetaR_pos {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : 0 < recBetaR α a b n :=
  Real.sqrt_pos.mpr
    (div_pos (normSqMonicR_pos hα0 hα1 ha hb (n + 1)) (normSqMonicR_pos hα0 hα1 ha hb n))

theorem recBetaR_ne_zero {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : recBetaR α a b n ≠ 0 :=
  (recBetaR_pos hα0 hα1 ha hb n).ne'

/-- Three-term recurrence for $R_0^{(a, b)}$:
$X R_0^{(a, b)} = \beta_0^{(a, b)} R_1^{(a, b)} + \alpha_0^{(a, b)} R_0^{(a, b)}$. -/
theorem X_mul_polyR_zero {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    X * polyR α a b 0 =
      C (recBetaR α a b 0) * polyR α a b 1 + C (recAlphaR α a b 0) * polyR α a b 0 := by
  have hO := isMonicOrthogonalOn_monicR hα0 hα1 ha hb
  have hrec := hO.three_term_recurrence 0
  rw [Polynomial.monicRecBeta_zero, map_zero, zero_mul, add_zero] at hrec
  have hω := omegaR_pos hα0 hα1 ha hb
  have h0 := hO.normSq_pos 0
  have h1 := hO.normSq_pos 1
  have hratio : Real.sqrt (omegaR α a b / normSqMonicR α a b 0) =
      recBetaR α a b 0 * Real.sqrt (omegaR α a b / normSqMonicR α a b 1) := by
    rw [recBetaR_def, ← Real.sqrt_mul (div_nonneg h1.le h0.le)]
    congr 1
    field_simp [h0.ne', h1.ne']
  rw [polyR_def, polyR_def, ← mul_assoc, mul_comm X (C _), mul_assoc, hrec, mul_add]
  have hterm1 : C (Real.sqrt (omegaR α a b / normSqMonicR α a b 0)) * monicR α a b 1 =
      C (recBetaR α a b 0) *
        (C (Real.sqrt (omegaR α a b / normSqMonicR α a b 1)) * monicR α a b 1) := by
    rw [hratio, map_mul, mul_assoc]
  rw [hterm1, recAlphaR_def]
  ring

/-- Three-term recurrence for $R_{n+1}^{(a, b)}$ (`\label{eqn:Rrecurrence}`):
$X R_{n+1}^{(a, b)} = \beta_{n+1}^{(a, b)} R_{n+2}^{(a, b)} + \alpha_{n+1}^{(a, b)} R_{n+1}^{(a, b)}
+ \beta_n^{(a, b)} R_n^{(a, b)}$. -/
theorem X_mul_polyR_succ {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    X * polyR α a b (n + 1) =
      C (recBetaR α a b (n + 1)) * polyR α a b (n + 2) +
        C (recAlphaR α a b (n + 1)) * polyR α a b (n + 1) +
        C (recBetaR α a b n) * polyR α a b n := by
  have hO := isMonicOrthogonalOn_monicR hα0 hα1 ha hb
  have hrec := hO.three_term_recurrence (n + 1)
  rw [Polynomial.monicRecBeta_succ, Nat.add_sub_cancel] at hrec
  have hω := omegaR_pos hα0 hα1 ha hb
  have hn0 := hO.normSq_pos n
  have hn1 := hO.normSq_pos (n + 1)
  have hn2 := hO.normSq_pos (n + 2)
  have hratio_up : Real.sqrt (omegaR α a b / normSqMonicR α a b (n + 1)) =
      recBetaR α a b (n + 1) * Real.sqrt (omegaR α a b / normSqMonicR α a b (n + 2)) := by
    rw [recBetaR_def, ← Real.sqrt_mul (div_nonneg hn2.le hn1.le)]
    congr 1
    field_simp [hn1.ne', hn2.ne']
  have hratio_dn :
      Real.sqrt (omegaR α a b / normSqMonicR α a b (n + 1)) *
        (normSqMonicR α a b (n + 1) / normSqMonicR α a b n) =
      recBetaR α a b n * Real.sqrt (omegaR α a b / normSqMonicR α a b n) := by
    have hsq : Real.sqrt (normSqMonicR α a b (n + 1) / normSqMonicR α a b n) ^ 2 =
        normSqMonicR α a b (n + 1) / normSqMonicR α a b n :=
      Real.sq_sqrt (div_nonneg hn1.le hn0.le)
    have hprod :
        Real.sqrt (omegaR α a b / normSqMonicR α a b (n + 1)) *
          Real.sqrt (normSqMonicR α a b (n + 1) / normSqMonicR α a b n) =
        Real.sqrt (omegaR α a b / normSqMonicR α a b n) := by
      rw [← Real.sqrt_mul (div_nonneg hω.le hn1.le)]
      congr 1
      field_simp [hn1.ne', hn0.ne']
    calc
      Real.sqrt (omegaR α a b / normSqMonicR α a b (n + 1)) *
          (normSqMonicR α a b (n + 1) / normSqMonicR α a b n)
          = Real.sqrt (omegaR α a b / normSqMonicR α a b (n + 1)) *
              (Real.sqrt (normSqMonicR α a b (n + 1) / normSqMonicR α a b n) ^ 2) := by
            rw [hsq]
      _ = (Real.sqrt (omegaR α a b / normSqMonicR α a b (n + 1)) *
            Real.sqrt (normSqMonicR α a b (n + 1) / normSqMonicR α a b n)) *
            Real.sqrt (normSqMonicR α a b (n + 1) / normSqMonicR α a b n) := by ring
      _ = Real.sqrt (omegaR α a b / normSqMonicR α a b n) *
            Real.sqrt (normSqMonicR α a b (n + 1) / normSqMonicR α a b n) := by rw [hprod]
      _ = recBetaR α a b n * Real.sqrt (omegaR α a b / normSqMonicR α a b n) := by
            rw [recBetaR_def, mul_comm]
  rw [polyR_def, polyR_def, polyR_def, ← mul_assoc, mul_comm X (C _), mul_assoc, hrec,
    mul_add, mul_add]
  have h1 : C (Real.sqrt (omegaR α a b / normSqMonicR α a b (n + 1))) * monicR α a b (n + 2) =
      C (recBetaR α a b (n + 1)) *
        (C (Real.sqrt (omegaR α a b / normSqMonicR α a b (n + 2))) * monicR α a b (n + 2)) := by
    rw [hratio_up, map_mul, mul_assoc]
  have h3 : C (Real.sqrt (omegaR α a b / normSqMonicR α a b (n + 1))) *
        (C (normSqMonicR α a b (n + 1) / normSqMonicR α a b n) * monicR α a b n) =
      C (recBetaR α a b n) *
        (C (Real.sqrt (omegaR α a b / normSqMonicR α a b n)) * monicR α a b n) := by
    rw [← mul_assoc, ← C_mul, hratio_dn, C_mul, mul_assoc]
  rw [h1, recAlphaR_def, h3]
  ring

/-- Pointwise three-term recurrence for $R_n^{(a, b)}(x)$ (`\label{eqn:Rrecurrence}`). -/
theorem x_mul_eval_polyR {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (x : ℝ) :
    x * (polyR α a b n).eval x =
      recBetaR α a b n * (polyR α a b (n + 1)).eval x +
        recAlphaR α a b n * (polyR α a b n).eval x +
        (if n = 0 then 0 else recBetaR α a b (n - 1) * (polyR α a b (n - 1)).eval x) := by
  cases n with
  | zero =>
    have h := congrArg (Polynomial.eval x) (X_mul_polyR_zero hα0 hα1 ha hb)
    simpa [eval_mul, eval_add, eval_X, eval_C] using h
  | succ m =>
    have h := congrArg (Polynomial.eval x) (X_mul_polyR_succ hα0 hα1 ha hb m)
    simpa [eval_mul, eval_add, eval_X, eval_C] using h

/-! ### Measure-theoretic bridge to `Polynomial.IsThreeTermOrthonormalSystem` -/

/-- Weighted Borel measure
$\mathrm{d}\mu_{\alpha, a, b}(x) = w_R^{(a, b)}(x)\,\mathbf{1}_{[\alpha, 1]}(x)\,\mathrm{d}x$. -/
noncomputable def measureR (α a b : ℝ) : Measure ℝ :=
  (volume.restrict (Icc α 1)).withDensity fun x ↦ ENNReal.ofReal (weightR α a b x)

theorem measureR_def (α a b : ℝ) :
    measureR α a b =
      (volume.restrict (Icc α 1)).withDensity fun x ↦ ENNReal.ofReal (weightR α a b x) := rfl

theorem integrableOn_weightR_Icc {α a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntegrableOn (weightR α a b) (Icc α 1) :=
  (continuousOn_weightR ha hb).integrableOn_Icc

theorem isFiniteMeasure_measureR {α a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsFiniteMeasure (measureR α a b) := by
  constructor
  rw [measureR_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := integrableOn_weightR_Icc (α := α) ha hb
  exact (hasFiniteIntegral_iff_ofReal
    ((ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun x hx ↦ weightR_nonneg hx.1))).mp hint.2

theorem measureR_compl_Icc (α a b : ℝ) : measureR α a b (Icc α 1)ᶜ = 0 := by
  rw [measureR_def, withDensity_apply _ measurableSet_Icc.compl]
  have hrestrict : (volume.restrict (Icc α 1)).restrict (Icc α 1)ᶜ = 0 := by
    rw [Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
      Measure.restrict_empty]
  simp [hrestrict]

theorem integral_measureR_eq_intervalIntegral {α a b : ℝ} (hα1 : α ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (f : ℝ → ℝ) :
    ∫ x, f x ∂(measureR α a b) = ∫ x in α..1, f x * weightR α a b x := by
  rw [measureR_def]
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (weightR α a b x))
      (volume.restrict (Icc α 1)) :=
    (continuousOn_weightR ha hb).aemeasurable measurableSet_Icc |>.ennreal_ofReal
  have hlt : ∀ᵐ x ∂(volume.restrict (Icc α 1)),
      ENNReal.ofReal (weightR α a b x) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas hlt]
  have hcongr : ∀ᵐ x ∂(volume.restrict (Icc α 1)),
      (ENNReal.ofReal (weightR α a b x)).toReal • f x = f x * weightR α a b x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [ENNReal.toReal_ofReal (weightR_nonneg hx.1), smul_eq_mul, mul_comm]
  rw [integral_congr_ae hcongr, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le hα1]

theorem measureR_real_Icc {α a b : ℝ} (hα1 : α ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (measureR α a b).real (Icc α 1) = omegaR α a b := by
  have : IsFiniteMeasure (measureR α a b) := isFiniteMeasure_measureR ha hb
  have hrest : (measureR α a b).restrict (Icc α 1) = measureR α a b :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (measureR_compl_Icc α a b))
  calc
    (measureR α a b).real (Icc α 1)
        = ∫ _ in Icc α 1, (1 : ℝ) ∂(measureR α a b) := by simp [Measure.real]
    _ = ∫ _, (1 : ℝ) ∂(measureR α a b) := by rw [hrest]
    _ = ∫ x in α..1, (1 : ℝ) * weightR α a b x :=
        integral_measureR_eq_intervalIntegral hα1 ha hb (fun _ ↦ 1)
    _ = omegaR α a b := by simp [omegaR_def]

/-- Polynomial family orthonormal with respect to the unnormalized measure `measureR α a b`,
scaled as $(\omega_R^{(a, b)})^{-1/2} R_n^{(a, b)}$ for compatibility with
`Polynomial.IsThreeTermOrthonormalSystem`. -/
noncomputable def orthonormalPolyR (α a b : ℝ) (n : ℕ) : ℝ[X] :=
  C ((omegaR α a b) ^ (-(1 / 2 : ℝ))) * polyR α a b n

theorem orthonormalPolyR_def (α a b : ℝ) (n : ℕ) :
    orthonormalPolyR α a b n = C ((omegaR α a b) ^ (-(1 / 2 : ℝ))) * polyR α a b n := rfl

/-- The measure `measureR α a b` and rescaled polynomials `orthonormalPolyR α a b` form a
`Polynomial.IsThreeTermOrthonormalSystem` on `[α, 1]`. -/
theorem isThreeTermOrthonormalSystem_measureR {α a b : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Polynomial.IsThreeTermOrthonormalSystem α 1 (measureR α a b) (orthonormalPolyR α a b)
      (recAlphaR α a b) (fun k ↦ if k = 0 then 0 else recBetaR α a b (k - 1)) := by
  have hω := omegaR_pos hα0 hα1 ha hb
  have hreal : (measureR α a b).real (Icc α 1) = omegaR α a b :=
    measureR_real_Icc hα1.le ha hb
  have hsc_pos : 0 < (omegaR α a b) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hω _
  have hsc_sq : (omegaR α a b) ^ (-(1 / 2 : ℝ)) * (omegaR α a b) ^ (-(1 / 2 : ℝ)) =
      (omegaR α a b)⁻¹ := by
    rw [← Real.rpow_add hω]
    norm_num
    exact Real.rpow_neg_one _
  rw [Polynomial.isThreeTermOrthonormalSystem_iff]
  refine ⟨hα1, measureR_compl_Icc α a b, by rwa [hreal], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [integral_measureR_eq_intervalIntegral hα1.le ha hb (fun x ↦ q.eval x ^ 2),
      intervalIntegral.integral_of_le hα1.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    exact integral_eval_sq_mul_weightR_pos hα0 hα1 ha hb hq
  · intro k
    refine ⟨?_, ?_⟩
    · rw [orthonormalPolyR_def, natDegree_C_mul hsc_pos.ne', natDegree_polyR hα0 hα1 ha hb k]
    · rw [orthonormalPolyR_def, leadingCoeff_mul, leadingCoeff_C]
      exact mul_pos hsc_pos (leadingCoeff_polyR_pos hα0 hα1 ha hb k)
  · intro j k
    rw [integral_measureR_eq_intervalIntegral hα1.le ha hb
      (fun x ↦ (orthonormalPolyR α a b j).eval x * (orthonormalPolyR α a b k).eval x)]
    have hfun : (fun x ↦ (orthonormalPolyR α a b j).eval x * (orthonormalPolyR α a b k).eval x *
          weightR α a b x) =
        fun x ↦ (omegaR α a b)⁻¹ *
          ((polyR α a b j).eval x * (polyR α a b k).eval x * weightR α a b x) := by
      ext x
      simp only [orthonormalPolyR_def, eval_mul, eval_C]
      calc
        omegaR α a b ^ (-(1 / 2 : ℝ)) * (polyR α a b j).eval x *
            (omegaR α a b ^ (-(1 / 2 : ℝ)) * (polyR α a b k).eval x) * weightR α a b x
            = (omegaR α a b ^ (-(1 / 2 : ℝ)) * omegaR α a b ^ (-(1 / 2 : ℝ))) *
                ((polyR α a b j).eval x * (polyR α a b k).eval x * weightR α a b x) := by ring
        _ = (omegaR α a b)⁻¹ *
              ((polyR α a b j).eval x * (polyR α a b k).eval x * weightR α a b x) := by
            rw [hsc_sq]
    rw [hfun, intervalIntegral.integral_const_mul, ← innerR_def]
    exact innerR_polyR hα0 hα1 ha hb j k
  · rw [orthonormalPolyR_def, polyR_zero hα0 hα1 ha hb, mul_one, hreal]
  · intro k hk
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte]
    exact recBetaR_pos hα0 hα1 ha hb (k - 1)
  · simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, orthonormalPolyR_def]
    have h0 := X_mul_polyR_zero hα0 hα1 ha hb
    calc
      X * (C (omegaR α a b ^ (-(1 / 2 : ℝ))) * polyR α a b 0)
          = C (omegaR α a b ^ (-(1 / 2 : ℝ))) * (X * polyR α a b 0) := by ring
      _ = C (omegaR α a b ^ (-(1 / 2 : ℝ))) *
            (C (recBetaR α a b 0) * polyR α a b 1 +
              C (recAlphaR α a b 0) * polyR α a b 0) := by rw [h0]
      _ = C (recAlphaR α a b 0) * (C (omegaR α a b ^ (-(1 / 2 : ℝ))) * polyR α a b 0) +
            C (recBetaR α a b 0) * (C (omegaR α a b ^ (-(1 / 2 : ℝ))) * polyR α a b 1) := by ring
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, orthonormalPolyR_def]
    have hm := X_mul_polyR_succ hα0 hα1 ha hb m
    calc
      X * (C (omegaR α a b ^ (-(1 / 2 : ℝ))) * polyR α a b (m + 1))
          = C (omegaR α a b ^ (-(1 / 2 : ℝ))) * (X * polyR α a b (m + 1)) := by ring
      _ = C (omegaR α a b ^ (-(1 / 2 : ℝ))) *
            (C (recBetaR α a b (m + 1)) * polyR α a b (m + 2) +
              C (recAlphaR α a b (m + 1)) * polyR α a b (m + 1) +
              C (recBetaR α a b m) * polyR α a b m) := by rw [hm]
      _ = C (recBetaR α a b m) * (C (omegaR α a b ^ (-(1 / 2 : ℝ))) * polyR α a b m) +
            C (recAlphaR α a b (m + 1)) *
              (C (omegaR α a b ^ (-(1 / 2 : ℝ))) * polyR α a b (m + 1)) +
            C (recBetaR α a b (m + 1)) *
              (C (omegaR α a b ^ (-(1 / 2 : ℝ))) * polyR α a b (m + 2)) := by ring

end Papers.arxiv_2012_11493
