module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Guo Liu, "Kronecker theta function and
   a decomposition theorem for theta functions I", arXiv:2012.01670,
   https://arxiv.org/abs/2012.01670v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2012_01670.RamanujanPsi
public import Papers.arxiv_2012_01670.ThetaPeriods
public import TauCeti.Analysis.Contour.Residue.Quotient

import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Kronecker Theta Function, Bilateral Series, and Inequivalent Pole/Zero Sets

This module formalizes in Lean under standard Lean axioms Kronecker's bilateral series identity,
the cubic-remainder expansion $\theta_1(z \mid \tau) = \theta_1'(0 \mid \tau) z + O(z^3)$, the
Kronecker theta function $K_y(z \mid \tau)$ together with its quasi-periodicity, analyticity away
from shifted lattice points, simple-pole order, and unit residue, and the complete inequivalent
pole and zero set predicates modulo the period lattice $\Lambda = \mathbb{Z}\pi +
\mathbb{Z}\pi\tau$.

## Main declarations

- `Papers.arxiv_2012_01670.deriv_theta1_zero_eq_qPochhammerInf`,
  `Papers.arxiv_2012_01670.hasSum_kronecker_bilateral`,
  `Papers.arxiv_2012_01670.tsum_kronecker_bilateral`: evaluation of $\theta_1'(0 \mid \tau)$ via
  $(q; q)_\infty^3$ and Kronecker's bilateral Lambert-type series identity.
- `Papers.arxiv_2012_01670.exists_differentiable_odd_sub_deriv_mul`,
  `Papers.arxiv_2012_01670.exists_differentiable_theta1_sub_linear`,
  `Papers.arxiv_2012_01670.isBigO_theta1_sub_deriv_mul_zero`: odd entire cubic-remainder
  factorization $\theta_1(z \mid \tau) = \theta_1'(0 \mid \tau) z + z^3 g(z)$ and asymptotic
  $\theta_1(z \mid \tau) = \theta_1'(0 \mid \tau) z + O(z^3)$ as $z \to 0$.
- `Papers.arxiv_2012_01670.kroneckerTheta`,
  `Papers.arxiv_2012_01670.kroneckerTheta_add_pi`,
  `Papers.arxiv_2012_01670.kroneckerTheta_add_pi_mul_tau`,
  `Papers.arxiv_2012_01670.kroneckerTheta_eq_exp_mul_add_pi_mul_tau`,
  `Papers.arxiv_2012_01670.analyticAt_kroneckerTheta_sub`,
  `Papers.arxiv_2012_01670.meromorphicOrderAt_kroneckerTheta_sub_eq_neg_one`,
  `Papers.arxiv_2012_01670.residue_kroneckerTheta_sub`: the Kronecker theta function
  $K_y(z \mid \tau) = \theta_1'(0 \mid \tau)\theta_1(z+y \mid \tau)/(\theta_1(z \mid \tau)
  \theta_1(y \mid \tau))$, its quasi-periodicity, analyticity away from shifted lattice points,
  simple-pole order $-1$, and unit residue.
- `Papers.arxiv_2012_01670.IsCompleteModPeriodPoleSet`,
  `Papers.arxiv_2012_01670.IsCompleteModPeriodZeroSet`,
  `Papers.arxiv_2012_01670.IsCompleteModPeriodPoleFamily`,
  `Papers.arxiv_2012_01670.IsCompleteModPeriodZeroFamily`: predicates characterizing complete
  sets and `Fin n`-indexed families of pairwise $\Lambda$-inequivalent poles or zeros.

## Source correspondence

- `main.tex`, Sections 1 and 2:
  - Equation (, lines 178--182): `hasSum_kronecker_bilateral`,
    `tsum_kronecker_bilateral`, `tsum_kronecker_bilateral_eq_kroneckerTheta`.
  - Definition (, , lines 187--192) and Equations
    (, , , lines 281--296):
    `kroneckerTheta`, `kroneckerTheta_add_pi`, `kroneckerTheta_add_pi_mul_tau`,
    `kroneckerTheta_eq_exp_mul_add_pi_mul_tau`, `exists_differentiable_theta1_sub_linear`,
    `isBigO_theta1_sub_deriv_mul_zero`, `analyticAt_kroneckerTheta_sub`,
    `meromorphicOrderAt_kroneckerTheta_sub_eq_neg_one`, `residue_kroneckerTheta_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_01670

open scoped Topology

/-! ### 1. Kronecker's Bilateral Series Identity -/

/-- Infinite $q$-Pochhammer cube formula for $\theta_1'(0 \mid \tau)$: for $\mathrm{Im}\,\tau > 0$,
$\theta_1'(0 \mid \tau) = 2 q^{1/8} (q; q)_\infty^3$. -/
theorem deriv_theta1_zero_eq_qPochhammerInf {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun w ↦ theta1 w τ) 0 =
      2 * qPow τ (1 / 8) * TauCeti.qPochhammerInf (qParam τ) (qParam τ) ^ 3 := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hm : Multipliable fun n : ℕ ↦ 1 - qParam τ ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hprod : TauCeti.qPochhammerInf (qParam τ) (qParam τ) =
      ∏' n : ℕ, (1 - qParam τ ^ (n + 1)) :=
    QSeries.qPochhammerInf_self_eq_tprod hq
  rw [deriv_theta1_zero_eq_tprod hτ, hprod, ← hm.tprod_pow 3]

/-- Characterization of $e^{2iw} = q^k$ in terms of integer multiples of $\pi$ and $\pi\tau$. -/
theorem exp_two_I_eq_qParam_zpow_iff {w τ : ℂ} {k : ℤ} :
    Complex.exp (2 * Complex.I * w) = qParam τ ^ k ↔
      ∃ m : ℤ, w = (m : ℂ) * Real.pi + (k : ℂ) * Real.pi * τ := by
  have hqk : qParam τ ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * τ) := by
    rw [← qPow_intCast, qPow_def]
  rw [hqk, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩⟩
  · apply mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    linear_combination hm
  · rw [hm]
    ring

private lemma not_mem_periodLattice_of_im_mem_Ioo {y τ : ℂ} (hy0 : 0 < y.im)
    (hy1 : y.im < Real.pi * τ.im) : y ∉ periodLattice τ := by
  intro hy
  rw [mem_periodLattice_iff] at hy
  obtain ⟨m, n, hmn⟩ := hy
  have him : y.im = (n : ℝ) * (Real.pi * τ.im) := by
    have h1 := congrArg Complex.im hmn
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, zero_mul] at h1
    have hnr : ((n : ℂ) * Real.pi).re = (n : ℝ) * Real.pi := by simp
    rw [hnr] at h1
    linarith
  have hpos : 0 < Real.pi * τ.im := by linarith
  have hn0 : (0 : ℤ) < n := by
    have hnr : (0 : ℝ) < n := (mul_pos_iff_of_pos_right hpos).mp (him ▸ hy0)
    exact_mod_cast hnr
  have hn1 : n < (1 : ℤ) := by
    have hnr : (n : ℝ) < 1 := by
      have hlt : (n : ℝ) * (Real.pi * τ.im) < 1 * (Real.pi * τ.im) := by linarith
      exact lt_of_mul_lt_mul_right hlt hpos.le
    exact_mod_cast hnr
  omega

/-- **Kronecker's bilateral series identity** (`HasSum` form): for $\mathrm{Im}\,\tau > 0$,
$0 < \mathrm{Im}\,y < \pi\,\mathrm{Im}\,\tau$, and $z \notin \Lambda$,
$$\sum_{k = -\infty}^{\infty} \frac{e^{2kiy}}{1 - q^k e^{2iz}} =
  \frac{i\,\theta_1'(0 \mid \tau)\,\theta_1(y + z \mid \tau)}
       {2\,\theta_1(y \mid \tau)\,\theta_1(z \mid \tau)}.$$ -/
theorem hasSum_kronecker_bilateral {y z τ : ℂ} (hτ : 0 < τ.im) (hy0 : 0 < y.im)
    (hy1 : y.im < Real.pi * τ.im) (hz : z ∉ periodLattice τ) :
    HasSum
      (fun k : ℤ ↦
        Complex.exp (2 * (k : ℂ) * Complex.I * y) /
          (1 - qParam τ ^ k * Complex.exp (2 * Complex.I * z)))
      (Complex.I * deriv (fun w ↦ theta1 w τ) 0 * theta1 (y + z) τ /
        (2 * theta1 y τ * theta1 z τ)) := by
  set q : ℂ := qParam τ
  set a₀ : ℂ := Complex.exp (2 * Complex.I * z)
  set z₀ : ℂ := Complex.exp (2 * Complex.I * y)
  have hq0 : q ≠ 0 := qParam_ne_zero τ
  have hq : ‖q‖ < 1 := norm_qParam_lt_one hτ
  have ha0 : a₀ ≠ 0 := Complex.exp_ne_zero _
  have ha : ∀ k : ℤ, a₀ ≠ q ^ k := fun k hk ↦ by
    obtain ⟨m, hm⟩ := exp_two_I_eq_qParam_zpow_iff.mp hk
    exact hz (mem_periodLattice_iff.mpr ⟨m, k, hm⟩)
  have hre_y : (2 * Complex.I * y).re = -2 * y.im := by
    simp [Complex.mul_re, Complex.mul_im]
  have hz1 : ‖z₀‖ < 1 := by
    dsimp only [z₀]
    rw [Complex.norm_exp, hre_y, Real.exp_lt_one_iff]
    linarith
  have hqz : ‖q‖ < ‖z₀‖ := by
    dsimp only [q, z₀]
    rw [norm_qParam, Complex.norm_exp, hre_y, Real.exp_lt_exp]
    linarith
  have hsum := hasSum_pow_div_one_sub_mul_zpow hq0 hq ha0 ha hqz hz1
  have hy_lat : y ∉ periodLattice τ := not_mem_periodLattice_of_im_mem_Ioo hy0 hy1
  have hθy : theta1 y τ ≠ 0 := mt (theta1_eq_zero_iff y hτ).mp hy_lat
  have hθz : theta1 z τ ≠ 0 := mt (theta1_eq_zero_iff z hτ).mp hz
  have hdiv_exp : ∀ w : ℂ, q / Complex.exp (2 * Complex.I * w) =
      q * Complex.exp (-2 * Complex.I * w) := fun w ↦ by
    rw [div_eq_mul_inv, ← Complex.exp_neg]
    congr 2
    ring
  have haz_eq : a₀ * z₀ = Complex.exp (2 * Complex.I * (y + z)) := by
    dsimp only [a₀, z₀]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hrhs : TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (a₀ * z₀) q *
        TauCeti.qPochhammerInf (q / (a₀ * z₀)) q /
      (TauCeti.qPochhammerInf a₀ q * TauCeti.qPochhammerInf (q / a₀) q *
        TauCeti.qPochhammerInf z₀ q * TauCeti.qPochhammerInf (q / z₀) q) =
      Complex.I * deriv (fun w ↦ theta1 w τ) 0 * theta1 (y + z) τ /
        (2 * theta1 y τ * theta1 z τ) := by
    have hden_theta : 2 * theta1 y τ * theta1 z τ ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hθy) hθz
    have hty := theta1_eq_qPochhammerInf y hτ
    have htz := theta1_eq_qPochhammerInf z hτ
    have htyz := theta1_eq_qPochhammerInf (y + z) hτ
    have hd0 := deriv_theta1_zero_eq_qPochhammerInf hτ
    dsimp only [q] at *
    rw [haz_eq, hdiv_exp (y + z), show a₀ = Complex.exp (2 * Complex.I * z) from rfl,
      show z₀ = Complex.exp (2 * Complex.I * y) from rfl, hdiv_exp z, hdiv_exp y]
    have hden_poch : TauCeti.qPochhammerInf (Complex.exp (2 * Complex.I * z)) (qParam τ) *
        TauCeti.qPochhammerInf (qParam τ * Complex.exp (-2 * Complex.I * z)) (qParam τ) *
        TauCeti.qPochhammerInf (Complex.exp (2 * Complex.I * y)) (qParam τ) *
        TauCeti.qPochhammerInf (qParam τ * Complex.exp (-2 * Complex.I * y)) (qParam τ) ≠ 0 := by
      rw [hty] at hθy
      rw [htz] at hθz
      have hy1_ne := right_ne_zero_of_mul (left_ne_zero_of_mul hθy)
      have hy2_ne := right_ne_zero_of_mul hθy
      have hz1_ne := right_ne_zero_of_mul (left_ne_zero_of_mul hθz)
      have hz2_ne := right_ne_zero_of_mul hθz
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hz1_ne hz2_ne) hy1_ne) hy2_ne
    rw [div_eq_div_iff hden_poch hden_theta, hd0, htyz, hty, htz]
    have hexp_yz : Complex.exp (-Complex.I * (y + z)) =
        Complex.exp (-Complex.I * y) * Complex.exp (-Complex.I * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp_yz]
    ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  dsimp only [z₀, a₀, q]
  rw [← Complex.exp_int_mul, show (k : ℂ) * (2 * Complex.I * y) =
    2 * (k : ℂ) * Complex.I * y by ring, mul_comm (Complex.exp (2 * Complex.I * z))]

/-- **Kronecker's bilateral series identity** (`tsum` form): for $\mathrm{Im}\,\tau > 0$,
$0 < \mathrm{Im}\,y < \pi\,\mathrm{Im}\,\tau$, and $z \notin \Lambda$,
$$\sum_{k = -\infty}^{\infty} \frac{e^{2kiy}}{1 - q^k e^{2iz}} =
  \frac{i\,\theta_1'(0 \mid \tau)\,\theta_1(y + z \mid \tau)}
       {2\,\theta_1(y \mid \tau)\,\theta_1(z \mid \tau)}.$$ -/
theorem tsum_kronecker_bilateral {y z τ : ℂ} (hτ : 0 < τ.im) (hy0 : 0 < y.im)
    (hy1 : y.im < Real.pi * τ.im) (hz : z ∉ periodLattice τ) :
    (∑' k : ℤ,
      Complex.exp (2 * (k : ℂ) * Complex.I * y) /
        (1 - qParam τ ^ k * Complex.exp (2 * Complex.I * z))) =
      Complex.I * deriv (fun w ↦ theta1 w τ) 0 * theta1 (y + z) τ /
        (2 * theta1 y τ * theta1 z τ) :=
  (hasSum_kronecker_bilateral hτ hy0 hy1 hz).tsum_eq

/-! ### 2. Small-Argument Cubic Remainder of Odd Entire Functions and $\theta_1$ -/

/-- Any odd entire function $f : \mathbb{C} \to \mathbb{C}$ admits an entire cubic-remainder
factorization $f(z) = f'(0)\,z + z^3\,g(z)$ for all $z \in \mathbb{C}$. -/
theorem exists_differentiable_odd_sub_deriv_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hodd : ∀ z : ℂ, f (-z) = -f z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z : ℂ, f z = deriv f 0 * z + z ^ 3 * g z := by
  have hf0 : f 0 = 0 := by
    have h0 := hodd 0
    rw [neg_zero] at h0
    linear_combination h0 / 2
  let g₁ : ℂ → ℂ := dslope f 0
  have hg₁ : Differentiable ℂ g₁ :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      hf.differentiableOn)
  have hg₁_even : ∀ z : ℂ, g₁ (-z) = g₁ z := fun z ↦ by
    by_cases hz : z = 0
    · simp [hz]
    · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
      simp only [g₁, dslope_of_ne _ hz, dslope_of_ne _ hnz, slope_def_field, hf0, sub_zero,
        hodd z]
      ring
  let g₂ : ℂ → ℂ := dslope g₁ 0
  have hg₂ : Differentiable ℂ g₂ :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      hg₁.differentiableOn)
  have hg₂0 : g₂ 0 = 0 := by
    change dslope g₁ 0 0 = 0
    rw [dslope_same]
    have hc := deriv_comp_neg g₁ 0
    rw [neg_zero, funext hg₁_even] at hc
    linear_combination hc / 2
  let g₃ : ℂ → ℂ := dslope g₂ 0
  have hg₃ : Differentiable ℂ g₃ :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      hg₂.differentiableOn)
  have hdslope_mul : ∀ (h : ℂ → ℂ) (z : ℂ), z * dslope h 0 z = h z - h 0 := fun h z ↦ by
    by_cases hz : z = 0
    · simp [hz]
    · simp [dslope_of_ne h hz, slope_def_field, mul_div_cancel₀ _ hz]
  refine ⟨g₃, hg₃, fun z ↦ ?_⟩
  have h1 : z * g₁ z = f z := by simpa [g₁, hf0] using hdslope_mul f z
  have h2 : z * g₂ z = g₁ z - deriv f 0 := by
    simpa [g₁, g₂, dslope_same f 0] using hdslope_mul g₁ z
  have h3 : z * g₃ z = g₂ z := by simpa [g₃, hg₂0] using hdslope_mul g₂ z
  linear_combination -h1 + z * (-h2) + z ^ 2 * (-h3)

/-- Exact entire cubic-remainder factorization of $\theta_1(z \mid \tau)$ around $z = 0$: for
$\mathrm{Im}\,\tau > 0$, there exists an entire function $g : \mathbb{C} \to \mathbb{C}$ such that
$\theta_1(z \mid \tau) = \theta_1'(0 \mid \tau)\,z + z^3\,g(z)$ for all $z \in \mathbb{C}$. -/
theorem exists_differentiable_theta1_sub_linear {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ z : ℂ, theta1 z τ = deriv (fun w ↦ theta1 w τ) 0 * z + z ^ 3 * g z :=
  exists_differentiable_odd_sub_deriv_mul (differentiable_theta1 hτ) (fun z ↦ theta1_neg z τ)

/-- Small-argument expansion $\theta_1(z \mid \tau) = \theta_1'(0 \mid \tau)\,z + O(z^3)$ as
$z \to 0$ for $\mathrm{Im}\,\tau > 0$. -/
theorem isBigO_theta1_sub_deriv_mul_zero {τ : ℂ} (hτ : 0 < τ.im) :
    (fun z : ℂ ↦ theta1 z τ - deriv (fun w ↦ theta1 w τ) 0 * z) =O[𝓝 0] fun z : ℂ ↦ z ^ 3 := by
  obtain ⟨g, hg, hfac⟩ := exists_differentiable_theta1_sub_linear hτ
  have hcont : ContinuousAt g 0 := hg.continuous.continuousAt
  have hbdd : g =O[𝓝 (0 : ℂ)] fun _ : ℂ ↦ (1 : ℂ) := hcont.norm.isBoundedUnder_le.isBigO_one ℂ
  have hmul : (fun z : ℂ ↦ z ^ 3 * g z) =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ z ^ 3 * 1 :=
    (Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ 3) (𝓝 0)).mul hbdd
  refine (Asymptotics.isBigO_congr ?_ .rfl).mp (by simpa only [mul_one] using hmul)
  exact Filter.Eventually.of_forall fun z ↦ by dsimp only; rw [hfac z]; ring

/-! ### 3. Kronecker Theta Function: Quasi-Periodicity, Analyticity, and Simple Poles -/

/-- The Kronecker theta function
$K_y(z \mid \tau) = \frac{\theta_1'(0 \mid \tau)\,\theta_1(z + y \mid \tau)}
{\theta_1(z \mid \tau)\,\theta_1(y \mid \tau)}$. -/
noncomputable def kroneckerTheta (y z τ : ℂ) : ℂ :=
  deriv (fun w ↦ theta1 w τ) 0 * theta1 (z + y) τ / (theta1 z τ * theta1 y τ)

/-- Defining quotient formula for `kroneckerTheta`. -/
theorem kroneckerTheta_def (y z τ : ℂ) :
    kroneckerTheta y z τ =
      deriv (fun w ↦ theta1 w τ) 0 * theta1 (z + y) τ / (theta1 z τ * theta1 y τ) := by
  rfl

/-- Symmetry of the Kronecker theta function in its first two arguments:
$K_y(z \mid \tau) = K_z(y \mid \tau)$. -/
theorem kroneckerTheta_comm (y z τ : ℂ) :
    kroneckerTheta y z τ = kroneckerTheta z y τ := by
  rw [kroneckerTheta_def, kroneckerTheta_def, add_comm z y, mul_comm (theta1 z τ)]

/-- Simultaneous negation of $(y, z)$ negates the Kronecker theta function:
$K_{-y}(-z \mid \tau) = -K_y(z \mid \tau)$. -/
@[simp, grind =]
theorem kroneckerTheta_neg (y z τ : ℂ) :
    kroneckerTheta (-y) (-z) τ = -kroneckerTheta y z τ := by
  rw [kroneckerTheta_def, kroneckerTheta_def, show -z + -y = -(z + y) by ring,
    theta1_neg, theta1_neg, theta1_neg]
  ring

/-- Kronecker's bilateral series expressed directly in terms of `kroneckerTheta`:
for $\mathrm{Im}\,\tau > 0$, $0 < \mathrm{Im}\,y < \pi\,\mathrm{Im}\,\tau$, and $z \notin \Lambda$,
$\sum_{k \in \mathbb{Z}} \frac{e^{2kiy}}{1 - q^k e^{2iz}} = \frac{i}{2}\,K_y(z \mid \tau)$. -/
theorem tsum_kronecker_bilateral_eq_kroneckerTheta {y z τ : ℂ} (hτ : 0 < τ.im) (hy0 : 0 < y.im)
    (hy1 : y.im < Real.pi * τ.im) (hz : z ∉ periodLattice τ) :
    (∑' k : ℤ,
      Complex.exp (2 * (k : ℂ) * Complex.I * y) /
        (1 - qParam τ ^ k * Complex.exp (2 * Complex.I * z))) =
      Complex.I / 2 * kroneckerTheta y z τ := by
  rw [tsum_kronecker_bilateral hτ hy0 hy1 hz, kroneckerTheta_def, add_comm y z]
  ring

/-- Periodicity of $z \mapsto K_y(z \mid \tau)$ under translation by $\pi$:
for $\mathrm{Im}\,\tau > 0$, $K_y(z + \pi \mid \tau) = K_y(z \mid \tau)$. -/
theorem kroneckerTheta_add_pi (y z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    kroneckerTheta y (z + Real.pi) τ = kroneckerTheta y z τ := by
  rw [kroneckerTheta_def, kroneckerTheta_def, show z + Real.pi + y = (z + y) + Real.pi by ring,
    theta1_add_pi _ hτ, theta1_add_pi z hτ]
  ring

/-- Symmetric form of $\pi$-periodicity of $K_y(z \mid \tau)$:
for $\mathrm{Im}\,\tau > 0$, $K_y(z \mid \tau) = K_y(z + \pi \mid \tau)$. -/
theorem kroneckerTheta_eq_add_pi (y z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    kroneckerTheta y z τ = kroneckerTheta y (z + Real.pi) τ :=
  (kroneckerTheta_add_pi y z hτ).symm

/-- Quasi-periodicity of $z \mapsto K_y(z \mid \tau)$ under translation by $\pi\tau$:
for $\mathrm{Im}\,\tau > 0$, $K_y(z + \pi\tau \mid \tau) = e^{-2iy} K_y(z \mid \tau)$. -/
theorem kroneckerTheta_add_pi_mul_tau (y z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    kroneckerTheta y (z + Real.pi * τ) τ =
      Complex.exp (-2 * Complex.I * y) * kroneckerTheta y z τ := by
  rw [kroneckerTheta_def, kroneckerTheta_def,
    show z + Real.pi * τ + y = (z + y) + Real.pi * τ by ring,
    theta1_add_pi_mul_tau _ hτ, theta1_add_pi_mul_tau z hτ]
  set u : ℂ := -qPow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z)
  have hu : u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (qPow_ne_zero _ _)) (Complex.exp_ne_zero _)
  have hexp : -qPow τ (-1 / 2) * Complex.exp (-2 * Complex.I * (z + y)) =
      u * Complex.exp (-2 * Complex.I * y) := by
    dsimp only [u]
    rw [show -2 * Complex.I * (z + y) = -2 * Complex.I * z + (-2 * Complex.I * y) by ring,
      Complex.exp_add]
    ring
  rw [hexp, show deriv (fun w ↦ theta1 w τ) 0 * (u * Complex.exp (-2 * Complex.I * y) *
      theta1 (z + y) τ) = u * (Complex.exp (-2 * Complex.I * y) *
      (deriv (fun w ↦ theta1 w τ) 0 * theta1 (z + y) τ)) by ring,
    show u * theta1 z τ * theta1 y τ = u * (theta1 z τ * theta1 y τ) by ring,
    mul_div_mul_left _ _ hu, mul_div_assoc]

/-- Symmetric form of $\pi\tau$-quasi-periodicity of $K_y(z \mid \tau)$:
for $\mathrm{Im}\,\tau > 0$, $K_y(z \mid \tau) = e^{2iy} K_y(z + \pi\tau \mid \tau)$. -/
theorem kroneckerTheta_eq_exp_mul_add_pi_mul_tau (y z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    kroneckerTheta y z τ =
      Complex.exp (2 * Complex.I * y) * kroneckerTheta y (z + Real.pi * τ) τ := by
  rw [kroneckerTheta_add_pi_mul_tau y z hτ, ← mul_assoc, ← Complex.exp_add,
    show 2 * Complex.I * y + -2 * Complex.I * y = 0 by ring, Complex.exp_zero, one_mul]

/-- Analyticity of $z \mapsto \theta_1(z + c \mid \tau)$ at $w \in \mathbb{C}$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem analyticAt_theta1_add (c w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    AnalyticAt ℂ (fun z ↦ theta1 (z + c) τ) w :=
  ((differentiable_theta1 hτ).comp (differentiable_id.add (differentiable_const c))).analyticAt w

/-- Analyticity of $z \mapsto \theta_1(z - c \mid \tau)$ at $w \in \mathbb{C}$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem analyticAt_theta1_sub (c w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    AnalyticAt ℂ (fun z ↦ theta1 (z - c) τ) w :=
  ((differentiable_theta1 hτ).comp (differentiable_id.sub (differentiable_const c))).analyticAt w

private lemma analyticAt_theta1_sub_add (a y w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    AnalyticAt ℂ (fun z ↦ theta1 (z - a + y) τ) w := by
  simpa only [sub_add_eq_add_sub, add_sub_assoc] using analyticAt_theta1_add (y - a) w hτ

/-- Derivative of $z \mapsto \theta_1(z - a \mid \tau)$ at $w \in \mathbb{C}$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem hasDerivAt_theta1_sub (a w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (fun z ↦ theta1 (z - a) τ) (deriv (fun u ↦ theta1 u τ) (w - a)) w := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z - a) 1 w := by
    simpa using (hasDerivAt_id w).sub_const a
  simpa only [Function.comp_def, mul_one] using
    (differentiable_theta1 hτ (w - a)).hasDerivAt.comp w h1

/-- Meromorphicity of $z \mapsto K_y(z - a \mid \tau)$ at any point $w \in \mathbb{C}$ when
$\mathrm{Im}\,\tau > 0$. -/
theorem meromorphicAt_kroneckerTheta_sub (y a w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    MeromorphicAt (fun z ↦ kroneckerTheta y (z - a) τ) w :=
  (analyticAt_const.mul (analyticAt_theta1_sub_add a y w hτ)).meromorphicAt.div
    ((analyticAt_theta1_sub a w hτ).mul analyticAt_const).meromorphicAt

/-- Global meromorphicity of $z \mapsto K_y(z - a \mid \tau)$ on $\mathbb{C}$ when
$\mathrm{Im}\,\tau > 0$. -/
theorem meromorphicOn_kroneckerTheta_sub (y a : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    MeromorphicOn (fun z ↦ kroneckerTheta y (z - a) τ) Set.univ :=
  fun w _ ↦ meromorphicAt_kroneckerTheta_sub y a w hτ

/-- Analyticity of $z \mapsto K_y(z - a \mid \tau)$ at $w \in \mathbb{C}$ whenever
$\mathrm{Im}\,\tau > 0$ and $w \not\equiv a \pmod{\Lambda}$. -/
theorem analyticAt_kroneckerTheta_sub {y a w τ : ℂ} (hτ : 0 < τ.im)
    (hw : ¬ ModPeriodEquiv τ w a) :
    AnalyticAt ℂ (fun z ↦ kroneckerTheta y (z - a) τ) w := by
  by_cases hy0 : theta1 y τ = 0
  · have hzero : (fun z ↦ kroneckerTheta y (z - a) τ) = fun _ ↦ (0 : ℂ) := by
      ext z
      simp [kroneckerTheta_def, hy0]
    rw [hzero]
    exact analyticAt_const
  · have hwa : theta1 (w - a) τ ≠ 0 := by
      intro h0
      exact hw (ModPeriodEquiv_iff.mpr ((theta1_eq_zero_iff (w - a) hτ).mp h0))
    exact (analyticAt_const.mul (analyticAt_theta1_sub_add a y w hτ)).div
      ((analyticAt_theta1_sub a w hτ).mul analyticAt_const) (mul_ne_zero hwa hy0)

/-- Simple-pole order of $z \mapsto K_y(z - a \mid \tau)$ at $z = a$: for $\mathrm{Im}\,\tau > 0$
and $y \notin \Lambda$, $\mathrm{ord}_a(z \mapsto K_y(z - a \mid \tau)) = -1$. -/
theorem meromorphicOrderAt_kroneckerTheta_sub_eq_neg_one {y τ : ℂ} (hτ : 0 < τ.im)
    (hy : y ∉ periodLattice τ) (a : ℂ) :
    meromorphicOrderAt (fun z ↦ kroneckerTheta y (z - a) τ) a = -1 := by
  have hθy : theta1 y τ ≠ 0 := mt (theta1_eq_zero_iff y hτ).mp hy
  have hd0 : deriv (fun u ↦ theta1 u τ) 0 ≠ 0 := deriv_theta1_zero_ne_zero hτ
  have hnum : AnalyticAt ℂ (fun z ↦ deriv (fun u ↦ theta1 u τ) 0 * theta1 (z - a + y) τ) a :=
    analyticAt_const.mul (analyticAt_theta1_sub_add a y a hτ)
  have hden : AnalyticAt ℂ (fun z ↦ theta1 (z - a) τ * theta1 y τ) a :=
    (analyticAt_theta1_sub a a hτ).mul analyticAt_const
  have hd_den : deriv (fun z ↦ theta1 (z - a) τ * theta1 y τ) a =
      deriv (fun u ↦ theta1 u τ) 0 * theta1 y τ := by
    simpa using ((hasDerivAt_theta1_sub a a hτ).mul_const (theta1 y τ)).deriv
  exact TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one hnum
    (by simpa using mul_ne_zero hd0 hθy) hden (by simp) (hd_den ▸ mul_ne_zero hd0 hθy)

/-- At every $w \in \mathbb{C}$, $z \mapsto K_y(z - a \mid \tau)$ has at most a simple pole when
$\mathrm{Im}\,\tau > 0$. -/
theorem neg_one_le_meromorphicOrderAt_kroneckerTheta_sub (y a w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ kroneckerTheta y (z - a) τ) w := by
  by_cases hw : ModPeriodEquiv τ w a
  · by_cases hy0 : theta1 y τ = 0
    · have hzero : (fun z ↦ kroneckerTheta y (z - a) τ) = fun _ ↦ (0 : ℂ) := by
        ext z; simp [kroneckerTheta_def, hy0]
      rw [hzero, meromorphicOrderAt_eq_top_iff.mpr (Filter.Eventually.of_forall fun _ ↦ rfl)]
      exact le_top
    · have hnum : AnalyticAt ℂ
          (fun z ↦ deriv (fun u ↦ theta1 u τ) 0 * theta1 (z - a + y) τ) w :=
        analyticAt_const.mul (analyticAt_theta1_sub_add a y w hτ)
      have hden : AnalyticAt ℂ (fun z ↦ theta1 (z - a) τ * theta1 y τ) w :=
        (analyticAt_theta1_sub a w hτ).mul analyticAt_const
      have hd_ne : deriv (fun z ↦ theta1 (z - a) τ * theta1 y τ) w ≠ 0 := by
        rw [((hasDerivAt_theta1_sub a w hτ).mul_const (theta1 y τ)).deriv]
        exact mul_ne_zero (deriv_theta1_ne_zero_of_mem_periodLattice hτ (ModPeriodEquiv_iff.mp hw))
          hy0
      have h0 : theta1 (w - a) τ * theta1 y τ = 0 := by
        rw [(theta1_eq_zero_iff (w - a) hτ).mpr (ModPeriodEquiv_iff.mp hw), zero_mul]
      rw [show (fun z ↦ kroneckerTheta y (z - a) τ) = fun z ↦
          (deriv (fun u ↦ theta1 u τ) 0 * theta1 (z - a + y) τ) /
            (theta1 (z - a) τ * theta1 y τ) from rfl,
        TauCeti.Contour.meromorphicOrderAt_div_of_zero_deriv_ne_zero hnum.meromorphicAt hden h0
          hd_ne]
      rcases eq_or_ne (meromorphicOrderAt
          (fun z ↦ deriv (fun u ↦ theta1 u τ) 0 * theta1 (z - a + y) τ) w) ⊤ with htop | hntop
      · simp [htop]
      · have hnn := hnum.meromorphicOrderAt_nonneg
        lift meromorphicOrderAt
          (fun z ↦ deriv (fun u ↦ theta1 u τ) 0 * theta1 (z - a + y) τ) w to ℤ using hntop with k hk
        have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast (hk ▸ hnn : (0 : WithTop ℤ) ≤ k)
        change ((-1 : ℤ) : WithTop ℤ) ≤ ((k : WithTop ℤ) - ((1 : ℤ) : WithTop ℤ))
        have hsub : ((k : WithTop ℤ) - ((1 : ℤ) : WithTop ℤ)) = (((k - 1 : ℤ) : WithTop ℤ)) :=
          rfl
        rw [hsub, WithTop.coe_le_coe]
        omega
  · exact le_trans (by decide : (-1 : WithTop ℤ) ≤ 0)
      (analyticAt_kroneckerTheta_sub hτ hw).meromorphicOrderAt_nonneg

/-- Unit residue of $z \mapsto K_y(z - a \mid \tau)$ at $z = a$: for $\mathrm{Im}\,\tau > 0$ and
$y \notin \Lambda$, $\mathrm{res}_{z = a}\,K_y(z - a \mid \tau) = 1$. -/
@[simp]
theorem residue_kroneckerTheta_sub {y τ : ℂ} (hτ : 0 < τ.im) (hy : y ∉ periodLattice τ) (a : ℂ) :
    TauCeti.Contour.residue (fun z ↦ kroneckerTheta y (z - a) τ) a = 1 := by
  have hθy : theta1 y τ ≠ 0 := mt (theta1_eq_zero_iff y hτ).mp hy
  have hd0 : deriv (fun u ↦ theta1 u τ) 0 ≠ 0 := deriv_theta1_zero_ne_zero hτ
  have hnum : AnalyticAt ℂ (fun z ↦ deriv (fun u ↦ theta1 u τ) 0 * theta1 (z - a + y) τ) a :=
    analyticAt_const.mul (analyticAt_theta1_sub_add a y a hτ)
  have hden : AnalyticAt ℂ (fun z ↦ theta1 (z - a) τ * theta1 y τ) a :=
    (analyticAt_theta1_sub a a hτ).mul analyticAt_const
  have hd_den : deriv (fun z ↦ theta1 (z - a) τ * theta1 y τ) a =
      deriv (fun u ↦ theta1 u τ) 0 * theta1 y τ := by
    simpa using ((hasDerivAt_theta1_sub a a hτ).mul_const (theta1 y τ)).deriv
  rw [show (fun z ↦ kroneckerTheta y (z - a) τ) = fun z ↦
      (deriv (fun u ↦ theta1 u τ) 0 * theta1 (z - a + y) τ) /
        (theta1 (z - a) τ * theta1 y τ) from rfl,
    TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hnum hden (by simp)
      (hd_den ▸ mul_ne_zero hd0 hθy),
    hd_den]
  simp only [sub_self, zero_add]
  exact div_self (mul_ne_zero hd0 hθy)

/-! ### 4. Complete Inequivalent Pole and Zero Sets Modulo the Period Lattice -/

/-- Predicate asserting that `P : Finset ℂ` is a complete set of pairwise $\Lambda$-inequivalent
poles of $f$: every element of `P` is a pole of $f$, distinct elements of `P` are inequivalent
modulo `periodLattice τ`, and every pole of $f$ in $\mathbb{C}$ is congruent modulo
`periodLattice τ` to some element of `P`. -/
@[expose]
def IsCompleteModPeriodPoleSet (τ : ℂ) (f : ℂ → ℂ) (P : Finset ℂ) : Prop :=
  (∀ a ∈ P, meromorphicOrderAt f a < 0) ∧
    (P : Set ℂ).Pairwise (fun a b ↦ ¬ ModPeriodEquiv τ a b) ∧
    ∀ w : ℂ, meromorphicOrderAt f w < 0 → ∃ a ∈ P, ModPeriodEquiv τ w a

/-- Defining formula for `IsCompleteModPeriodPoleSet`. -/
theorem IsCompleteModPeriodPoleSet_def (τ : ℂ) (f : ℂ → ℂ) (P : Finset ℂ) :
    IsCompleteModPeriodPoleSet τ f P =
      ((∀ a ∈ P, meromorphicOrderAt f a < 0) ∧
        (P : Set ℂ).Pairwise (fun a b ↦ ¬ ModPeriodEquiv τ a b) ∧
        ∀ w : ℂ, meromorphicOrderAt f w < 0 → ∃ a ∈ P, ModPeriodEquiv τ w a) := by
  rfl

/-- Unfolding equivalence for `IsCompleteModPeriodPoleSet`. -/
@[simp, grind =]
theorem IsCompleteModPeriodPoleSet_iff {τ : ℂ} {f : ℂ → ℂ} {P : Finset ℂ} :
    IsCompleteModPeriodPoleSet τ f P ↔
      (∀ a ∈ P, meromorphicOrderAt f a < 0) ∧
        (P : Set ℂ).Pairwise (fun a b ↦ ¬ ModPeriodEquiv τ a b) ∧
        ∀ w : ℂ, meromorphicOrderAt f w < 0 → ∃ a ∈ P, ModPeriodEquiv τ w a := by
  rfl

/-- Predicate asserting that `P : Finset ℂ` is a complete set of pairwise $\Lambda$-inequivalent
zeros of $G$: every element of `P` is a zero of $G$, distinct elements of `P` are inequivalent
modulo `periodLattice τ`, and every zero of $G$ in $\mathbb{C}$ is congruent modulo
`periodLattice τ` to some element of `P`. -/
@[expose]
def IsCompleteModPeriodZeroSet (τ : ℂ) (G : ℂ → ℂ) (P : Finset ℂ) : Prop :=
  (∀ a ∈ P, G a = 0) ∧
    (P : Set ℂ).Pairwise (fun a b ↦ ¬ ModPeriodEquiv τ a b) ∧
    ∀ w : ℂ, G w = 0 → ∃ a ∈ P, ModPeriodEquiv τ w a

/-- Defining formula for `IsCompleteModPeriodZeroSet`. -/
theorem IsCompleteModPeriodZeroSet_def (τ : ℂ) (G : ℂ → ℂ) (P : Finset ℂ) :
    IsCompleteModPeriodZeroSet τ G P =
      ((∀ a ∈ P, G a = 0) ∧
        (P : Set ℂ).Pairwise (fun a b ↦ ¬ ModPeriodEquiv τ a b) ∧
        ∀ w : ℂ, G w = 0 → ∃ a ∈ P, ModPeriodEquiv τ w a) := by
  rfl

/-- Unfolding equivalence for `IsCompleteModPeriodZeroSet`. -/
@[simp, grind =]
theorem IsCompleteModPeriodZeroSet_iff {τ : ℂ} {G : ℂ → ℂ} {P : Finset ℂ} :
    IsCompleteModPeriodZeroSet τ G P ↔
      (∀ a ∈ P, G a = 0) ∧
        (P : Set ℂ).Pairwise (fun a b ↦ ¬ ModPeriodEquiv τ a b) ∧
        ∀ w : ℂ, G w = 0 → ∃ a ∈ P, ModPeriodEquiv τ w a := by
  rfl

/-- Indexed-family counterpart of `IsCompleteModPeriodPoleSet`: `a : Fin n → ℂ` enumerates a
complete system of pairwise $\Lambda$-inequivalent poles of $f$. -/
@[expose]
def IsCompleteModPeriodPoleFamily (τ : ℂ) (f : ℂ → ℂ) {n : ℕ} (a : Fin n → ℂ) : Prop :=
  (∀ k : Fin n, meromorphicOrderAt f (a k) < 0) ∧
    Pairwise (fun i j ↦ ¬ ModPeriodEquiv τ (a i) (a j)) ∧
    ∀ w : ℂ, meromorphicOrderAt f w < 0 → ∃ k : Fin n, ModPeriodEquiv τ w (a k)

/-- Defining formula for `IsCompleteModPeriodPoleFamily`. -/
theorem IsCompleteModPeriodPoleFamily_def (τ : ℂ) (f : ℂ → ℂ) {n : ℕ} (a : Fin n → ℂ) :
    IsCompleteModPeriodPoleFamily τ f a =
      ((∀ k : Fin n, meromorphicOrderAt f (a k) < 0) ∧
        Pairwise (fun i j ↦ ¬ ModPeriodEquiv τ (a i) (a j)) ∧
        ∀ w : ℂ, meromorphicOrderAt f w < 0 → ∃ k : Fin n, ModPeriodEquiv τ w (a k)) := by
  rfl

/-- Unfolding equivalence for `IsCompleteModPeriodPoleFamily`. -/
@[simp, grind =]
theorem IsCompleteModPeriodPoleFamily_iff {τ : ℂ} {f : ℂ → ℂ} {n : ℕ} {a : Fin n → ℂ} :
    IsCompleteModPeriodPoleFamily τ f a ↔
      (∀ k : Fin n, meromorphicOrderAt f (a k) < 0) ∧
        Pairwise (fun i j ↦ ¬ ModPeriodEquiv τ (a i) (a j)) ∧
        ∀ w : ℂ, meromorphicOrderAt f w < 0 → ∃ k : Fin n, ModPeriodEquiv τ w (a k) := by
  rfl

/-- Any complete $\Lambda$-inequivalent pole family `a : Fin n → ℂ` is injective. -/
theorem IsCompleteModPeriodPoleFamily.injective {τ : ℂ} {f : ℂ → ℂ} {n : ℕ} {a : Fin n → ℂ}
    (ha : IsCompleteModPeriodPoleFamily τ f a) : Function.Injective a := by
  intro i j hij
  by_contra hne
  exact ha.2.1 hne (hij ▸ (equivalence_modPeriodEquiv τ).refl (a i))

/-- Converting a complete $\Lambda$-inequivalent pole family `a : Fin n → ℂ` into a `Finset ℂ`
via `Finset.univ.map` yields an `IsCompleteModPeriodPoleSet`. -/
theorem IsCompleteModPeriodPoleFamily.isCompleteModPeriodPoleSet {τ : ℂ} {f : ℂ → ℂ} {n : ℕ}
    {a : Fin n → ℂ} (ha : IsCompleteModPeriodPoleFamily τ f a) :
    IsCompleteModPeriodPoleSet τ f (Finset.univ.map ⟨a, ha.injective⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨k, _, rfl⟩
    exact ha.1 k
  · intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨j, _, rfl⟩
    exact ha.2.1 (fun hij ↦ hxy (congrArg a hij))
  · intro w hw
    obtain ⟨k, hk⟩ := ha.2.2 w hw
    exact ⟨a k, Finset.mem_map_of_mem _ (Finset.mem_univ k), hk⟩

/-- Indexed-family counterpart of `IsCompleteModPeriodZeroSet`: `a : Fin n → ℂ` enumerates a
complete system of pairwise $\Lambda$-inequivalent zeros of $G$. -/
@[expose]
def IsCompleteModPeriodZeroFamily (τ : ℂ) (G : ℂ → ℂ) {n : ℕ} (a : Fin n → ℂ) : Prop :=
  (∀ k : Fin n, G (a k) = 0) ∧
    Pairwise (fun i j ↦ ¬ ModPeriodEquiv τ (a i) (a j)) ∧
    ∀ w : ℂ, G w = 0 → ∃ k : Fin n, ModPeriodEquiv τ w (a k)

/-- Defining formula for `IsCompleteModPeriodZeroFamily`. -/
theorem IsCompleteModPeriodZeroFamily_def (τ : ℂ) (G : ℂ → ℂ) {n : ℕ} (a : Fin n → ℂ) :
    IsCompleteModPeriodZeroFamily τ G a =
      ((∀ k : Fin n, G (a k) = 0) ∧
        Pairwise (fun i j ↦ ¬ ModPeriodEquiv τ (a i) (a j)) ∧
        ∀ w : ℂ, G w = 0 → ∃ k : Fin n, ModPeriodEquiv τ w (a k)) := by
  rfl

/-- Unfolding equivalence for `IsCompleteModPeriodZeroFamily`. -/
@[simp, grind =]
theorem IsCompleteModPeriodZeroFamily_iff {τ : ℂ} {G : ℂ → ℂ} {n : ℕ} {a : Fin n → ℂ} :
    IsCompleteModPeriodZeroFamily τ G a ↔
      (∀ k : Fin n, G (a k) = 0) ∧
        Pairwise (fun i j ↦ ¬ ModPeriodEquiv τ (a i) (a j)) ∧
        ∀ w : ℂ, G w = 0 → ∃ k : Fin n, ModPeriodEquiv τ w (a k) := by
  rfl

/-- Any complete $\Lambda$-inequivalent zero family `a : Fin n → ℂ` is injective. -/
theorem IsCompleteModPeriodZeroFamily.injective {τ : ℂ} {G : ℂ → ℂ} {n : ℕ} {a : Fin n → ℂ}
    (ha : IsCompleteModPeriodZeroFamily τ G a) : Function.Injective a := by
  intro i j hij
  by_contra hne
  exact ha.2.1 hne (hij ▸ (equivalence_modPeriodEquiv τ).refl (a i))

/-- Converting a complete $\Lambda$-inequivalent zero family `a : Fin n → ℂ` into a `Finset ℂ`
via `Finset.univ.map` yields an `IsCompleteModPeriodZeroSet`. -/
theorem IsCompleteModPeriodZeroFamily.isCompleteModPeriodZeroSet {τ : ℂ} {G : ℂ → ℂ} {n : ℕ}
    {a : Fin n → ℂ} (ha : IsCompleteModPeriodZeroFamily τ G a) :
    IsCompleteModPeriodZeroSet τ G (Finset.univ.map ⟨a, ha.injective⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨k, _, rfl⟩
    exact ha.1 k
  · intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨j, _, rfl⟩
    exact ha.2.1 (fun hij ↦ hxy (congrArg a hij))
  · intro w hw
    obtain ⟨k, hk⟩ := ha.2.2 w hw
    exact ⟨a k, Finset.mem_map_of_mem _ (Finset.mem_univ k), hk⟩

end Papers.arxiv_2012_01670
