module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideto Nakashima, Piotr Graczyk, "Analysis
   on Lambert-Tsallis functions", arXiv:2011.06199 (v1), https://arxiv.org/abs/2011.06199. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06199.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Polar Coordinates, Characteristic Quadratic, and Auxiliary Real Functions

Polar coordinate functions $b(\theta)$, $D(\theta)$, $r_\pm(\theta)$, and $r_0(\theta)$ with their
derivatives, auxiliary trigonometric and rational functions $H_\alpha$, $F_\kappa$, $J_\kappa$,
$\ell(\kappa,a)$, $B(\theta)$, and $G(x)$, and the unified characteristic quadratic
$q_{\kappa,\gamma}(z)$ with roots $\alpha_1, \alpha_2$ for Hideto Nakashima and Piotr Graczyk,
*Analysis on Lambert-Tsallis functions* (`arXiv:2011.06199v1`), formalized under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2011_06199.polarB`, `Papers.arxiv_2011_06199.polarDisc`,
  `Papers.arxiv_2011_06199.polarRPlus`, `Papers.arxiv_2011_06199.polarRMinus`,
  `Papers.arxiv_2011_06199.polarRZero`: polar coefficient $b(\theta)$, discriminant $D(\theta)$,
  quadratic radial roots $r_\pm(\theta)$, and linear radial root $r_0(\theta)$ at $a = 0$.
* `Papers.arxiv_2011_06199.implicitFOffAxis_polar_eq`: polar reduction
  $F(x,y) = \kappa(a r^2 + b(\theta) r + a - 1)$ for $1 + z/\kappa = r e^{i\theta}$.
* `Papers.arxiv_2011_06199.funcH`, `Papers.arxiv_2011_06199.funcF`,
  `Papers.arxiv_2011_06199.funcJ`, `Papers.arxiv_2011_06199.ellParam`,
  `Papers.arxiv_2011_06199.funcB`, `Papers.arxiv_2011_06199.funcG`: auxiliary real functions
  governing the variation of $b(\theta)$ and $b'(\theta)$.
* `Papers.arxiv_2011_06199.hasDerivAt_polarB`, `Papers.arxiv_2011_06199.hasDerivAt_polarDisc`,
  `Papers.arxiv_2011_06199.hasDerivAt_polarRPlus`,
  `Papers.arxiv_2011_06199.hasDerivAt_polarRMinus`: polar derivative identities for $b(\theta)$,
  $D(\theta)$, and $r_\pm(\theta)$.
* `Papers.arxiv_2011_06199.quadLinCoeff`, `Papers.arxiv_2011_06199.quadDisc`,
  `Papers.arxiv_2011_06199.quadPoly`, `Papers.arxiv_2011_06199.quadAlpha1`,
  `Papers.arxiv_2011_06199.quadAlpha2`: characteristic quadratic $q_{\kappa,\gamma}(z)$ and its
  ordered roots $\alpha_1, \alpha_2$.

## Source correspondence

* Section 1.3 (`Analysis_of_Lambert_Tsallis_functions.tex`, lines 329–448 and 752–852):
  equations (6)–(12), (15)–(16), and the $a = 0$ radial curve in Proposition 2.2(2) (line 1044).
-/

@[expose] public section

namespace Papers.arxiv_2011_06199

open Filter Set
open scoped Topology ComplexConjugate

private lemma re_im_ofReal_add_I (a b : ℝ) :
    ((a : ℂ) + (b : ℂ) * Complex.I).re = a ∧ ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add,
    and_self]

private lemma mul_sinc (t : ℝ) : t * Real.sinc t = Real.sin t := by
  rcases eq_or_ne t 0 with rfl | ht; · simp
  rw [Real.sinc_of_ne_zero ht, mul_div_cancel₀ _ ht]

/-! ### Polar Variables and Radial Roots -/

/-- Polar linear coefficient $b(\theta) = (1 - 2a)\cos\theta + \sin\theta \cot(\kappa\theta)$ for
$\theta \neq 0$, continuously extended at $\theta = 0$ by $(\kappa + 1)/\kappa - 2a$. -/
noncomputable def polarB (k a θ : ℝ) : ℝ :=
  if θ = 0 then (k + 1) / k - 2 * a
  else (1 - 2 * a) * Real.cos θ + Real.sin θ * (Real.cos (k * θ) / Real.sin (k * θ))

@[simp] theorem polarB_zero (k a : ℝ) : polarB k a 0 = (k + 1) / k - 2 * a := by simp [polarB]

/-- Off-origin formula for $b(\theta)$ when $\theta \neq 0$. -/
theorem polarB_of_ne_zero {k a θ : ℝ} (hθ : θ ≠ 0) :
    polarB k a θ =
      (1 - 2 * a) * Real.cos θ + Real.sin θ * (Real.cos (k * θ) / Real.sin (k * θ)) := by
  simp [polarB, hθ]

/-- The polar coefficient $b(\theta)$ is an even function of $\theta$. -/
@[simp] theorem polarB_neg (k a θ : ℝ) : polarB k a (-θ) = polarB k a θ := by
  rcases eq_or_ne θ 0 with rfl | hθ; · simp
  rw [polarB_of_ne_zero (neg_ne_zero.mpr hθ), polarB_of_ne_zero hθ, mul_neg, Real.cos_neg,
    Real.cos_neg, Real.sin_neg, Real.sin_neg, div_neg]; ring

/-- Continuity limit $\lim_{\theta \to 0} b(\theta) = (\kappa + 1)/\kappa - 2a$ for
$\kappa \neq 0$. -/
theorem tendsto_polarB_zero {k : ℝ} (hk : k ≠ 0) (a : ℝ) :
    Tendsto (polarB k a) (𝓝 0) (𝓝 ((k + 1) / k - 2 * a)) := by
  let G : ℝ → ℝ := fun θ ↦
    (1 - 2 * a) * Real.cos θ + Real.sinc θ * Real.cos (k * θ) / (k * Real.sinc (k * θ))
  have hG_cont : ContinuousAt G 0 := ContinuousAt.add (by fun_prop) <|
    ((by fun_prop : Continuous fun θ : ℝ ↦ Real.sinc θ * Real.cos (k * θ)).continuousAt).div
      ((by fun_prop : Continuous fun θ : ℝ ↦ k * Real.sinc (k * θ)).continuousAt)
      (by simp [hk])
  have hG0 : G 0 = (k + 1) / k - 2 * a := by
    simp only [G, Real.sinc_zero, mul_zero, Real.cos_zero, mul_one]; field_simp [hk]; ring
  rw [← hG0]; refine hG_cont.tendsto.congr' ?_
  have ht : Tendsto (fun θ : ℝ ↦ k * θ) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_id.const_mul k).continuousAt (x := (0 : ℝ))).tendsto
  filter_upwards [ht.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)]
    with θ hθ_pi
  rcases eq_or_ne θ 0 with rfl | hθ; · simp [hG0]
  have hsinc : Real.sinc (k * θ) ≠ 0 := (Real.sinc_pos (abs_lt.mpr ⟨hθ_pi.1, hθ_pi.2⟩)).ne'
  simp only [G, polarB_of_ne_zero hθ]; congr 1
  rw [← mul_sinc θ, ← mul_sinc (k * θ)]; field_simp [hk, hθ, hsinc]

/-- Polar discriminant $D(\theta) = b(\theta)^2 - 4a(a - 1)$ of $a r^2 + b(\theta) r + a - 1$. -/
noncomputable def polarDisc (k a θ : ℝ) : ℝ := polarB k a θ ^ 2 - 4 * a * (a - 1)

theorem polarDisc_def (k a θ : ℝ) : polarDisc k a θ = polarB k a θ ^ 2 - 4 * a * (a - 1) := rfl

/-- The polar discriminant $D(\theta)$ is an even function of $\theta$. -/
@[simp] theorem polarDisc_neg (k a θ : ℝ) : polarDisc k a (-θ) = polarDisc k a θ := by
  simp [polarDisc]

/-- Plus-sign polar radial root $r_+(\theta) = (-b(\theta) + \sqrt{D(\theta)}) / (2a)$. -/
noncomputable def polarRPlus (k a θ : ℝ) : ℝ :=
  (-polarB k a θ + Real.sqrt (polarDisc k a θ)) / (2 * a)

theorem polarRPlus_def (k a θ : ℝ) :
    polarRPlus k a θ = (-polarB k a θ + Real.sqrt (polarDisc k a θ)) / (2 * a) := rfl

/-- The radial root $r_+(\theta)$ is an even function of $\theta$. -/
@[simp] theorem polarRPlus_neg (k a θ : ℝ) : polarRPlus k a (-θ) = polarRPlus k a θ := by
  simp [polarRPlus]

/-- Minus-sign polar radial root $r_-(\theta) = (-b(\theta) - \sqrt{D(\theta)}) / (2a)$. -/
noncomputable def polarRMinus (k a θ : ℝ) : ℝ :=
  (-polarB k a θ - Real.sqrt (polarDisc k a θ)) / (2 * a)

theorem polarRMinus_def (k a θ : ℝ) :
    polarRMinus k a θ = (-polarB k a θ - Real.sqrt (polarDisc k a θ)) / (2 * a) := rfl

/-- The radial root $r_-(\theta)$ is an even function of $\theta$. -/
@[simp] theorem polarRMinus_neg (k a θ : ℝ) : polarRMinus k a (-θ) = polarRMinus k a θ := by
  simp [polarRMinus]

/-- Linear-case polar radial curve $r_0(\theta) = \sin(\kappa\theta) / \sin((\kappa + 1)\theta)$
solving $b(\theta) r - 1 = 0$ at $a = 0$, continuously extended at $\theta = 0$ by
$\kappa / (\kappa + 1)$. -/
noncomputable def polarRZero (k θ : ℝ) : ℝ :=
  if θ = 0 then k / (k + 1) else Real.sin (k * θ) / Real.sin ((k + 1) * θ)

theorem polarRZero_def (k θ : ℝ) :
    polarRZero k θ =
      if θ = 0 then k / (k + 1) else Real.sin (k * θ) / Real.sin ((k + 1) * θ) := rfl

@[simp] theorem polarRZero_zero (k : ℝ) : polarRZero k 0 = k / (k + 1) := by simp [polarRZero]

/-- Off-origin formula for $r_0(\theta)$ when $\theta \neq 0$. -/
theorem polarRZero_of_ne_zero {k θ : ℝ} (hθ : θ ≠ 0) :
    polarRZero k θ = Real.sin (k * θ) / Real.sin ((k + 1) * θ) := by simp [polarRZero, hθ]

/-- The linear-case radial root $r_0(\theta)$ is an even function of $\theta$. -/
@[simp] theorem polarRZero_neg (k θ : ℝ) : polarRZero k (-θ) = polarRZero k θ := by
  rcases eq_or_ne θ 0 with rfl | hθ; · simp
  rw [polarRZero_of_ne_zero (neg_ne_zero.mpr hθ), polarRZero_of_ne_zero hθ, mul_neg, mul_neg,
    Real.sin_neg, Real.sin_neg, neg_div_neg_eq]

/-- Continuity limit $\lim_{\theta \to 0} r_0(\theta) = \kappa / (\kappa + 1)$ whenever
$\kappa + 1 \neq 0$. -/
theorem tendsto_polarRZero_zero {k : ℝ} (hk : k + 1 ≠ 0) :
    Tendsto (polarRZero k) (𝓝 0) (𝓝 (k / (k + 1))) := by
  let G : ℝ → ℝ := fun θ ↦ (k * Real.sinc (k * θ)) / ((k + 1) * Real.sinc ((k + 1) * θ))
  have hG_cont : ContinuousAt G 0 :=
    ((by fun_prop : Continuous fun θ : ℝ ↦ k * Real.sinc (k * θ)).continuousAt).div
      ((by fun_prop : Continuous fun θ : ℝ ↦ (k + 1) * Real.sinc ((k + 1) * θ)).continuousAt)
      (by simp [hk])
  have hG0 : G 0 = k / (k + 1) := by simp [G]
  rw [← hG0]; refine hG_cont.tendsto.congr' ?_
  have ht : Tendsto (fun θ : ℝ ↦ (k + 1) * θ) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_id.const_mul (k + 1)).continuousAt (x := (0 : ℝ))).tendsto
  filter_upwards [ht.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)]
    with θ hθ_pi
  rcases eq_or_ne θ 0 with rfl | hθ; · simp [hG0]
  have hsinc : Real.sinc ((k + 1) * θ) ≠ 0 := (Real.sinc_pos (abs_lt.mpr ⟨hθ_pi.1, hθ_pi.2⟩)).ne'
  rw [polarRZero_of_ne_zero hθ]; dsimp only [G]
  rw [← mul_sinc (k * θ), ← mul_sinc ((k + 1) * θ)]; field_simp [hθ, hk, hsinc]

/-- In shifted polar coordinates $1 + z/\kappa = r e^{i\theta}$ with $\kappa > 0$, $r > 0$, and
$\theta \in (0, \pi)$, the off-axis implicit function satisfies
$F(x,y) = \kappa(\gamma\kappa r^2 + b(\theta) r + \gamma\kappa - 1)$. -/
theorem implicitFOffAxis_polar_eq {k γ r θ : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 Real.pi) :
    let z : ℂ := (k : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1)
    implicitFOffAxis (k : WithTop ℝ) γ z.re z.im =
      k * ((γ * k) * r ^ 2 + polarB k (γ * k) θ * r + (γ * k - 1)) := by
  intro z; have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hz_eq : z = ((k * (r * Real.cos θ - 1) : ℝ) : ℂ) +
      ((k * r * Real.sin θ : ℝ) : ℂ) * Complex.I := by simp only [z, hexp]; push_cast; ring
  obtain ⟨hz_re, hz_im⟩ :=
    hz_eq ▸ re_im_ofReal_add_I (k * (r * Real.cos θ - 1)) (k * r * Real.sin θ)
  have hw : 1 + ((z.re : ℂ) + (z.im : ℂ) * Complex.I) / (k : ℂ) =
      (r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
    rw [Complex.re_add_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [z, hexp]; field_simp [hkC]; ring
  have harg : argShift k z.re z.im = θ := by
    rw [argShift_def, hw]
    exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
  rw [implicitFOffAxis_coe, harg, polarB_of_ne_zero hθ.1.ne', hz_re, hz_im]
  linear_combination k * γ * k * r ^ 2 * Real.cos_sq_add_sin_sq θ

/-! ### Auxiliary Real Functions and Polar Derivative Formulas -/

/-- Auxiliary trigonometric difference $H_\alpha(x) = \sin(\alpha x) - \alpha \sin x$. -/
noncomputable def funcH (α x : ℝ) : ℝ := Real.sin (α * x) - α * Real.sin x

theorem funcH_def (α x : ℝ) : funcH α x = Real.sin (α * x) - α * Real.sin x := rfl

/-- Auxiliary trigonometric quotient $F_\kappa(x) = \tan x \cot(\kappa x)$. -/
noncomputable def funcF (k x : ℝ) : ℝ := Real.tan x * (Real.cos (k * x) / Real.sin (k * x))

theorem funcF_def (k x : ℝ) : funcF k x = Real.tan x * (Real.cos (k * x) / Real.sin (k * x)) := rfl

/-- Auxiliary Möbius transformation
$J_\kappa(x) = \frac{2x - 2\kappa - 1}{4\kappa x - 2\kappa - 1}$. -/
noncomputable def funcJ (k x : ℝ) : ℝ := (2 * x - 2 * k - 1) / (4 * k * x - 2 * k - 1)

theorem funcJ_def (k x : ℝ) : funcJ k x = (2 * x - 2 * k - 1) / (4 * k * x - 2 * k - 1) := rfl

/-- Linear parameter $\ell(\kappa, a) = 4 a \kappa - 2\kappa - 1$ appearing in $B'(\theta)$. -/
def ellParam (k a : ℝ) : ℝ := 4 * a * k - 2 * k - 1

theorem ellParam_def (k a : ℝ) : ellParam k a = 4 * a * k - 2 * k - 1 := rfl

/-- Rescaled polar derivative numerator
$B(\theta) = H_{2\kappa + 1}(\theta) + 4 a \sin\theta \sin^2(\kappa\theta)$. -/
noncomputable def funcB (k a θ : ℝ) : ℝ :=
  funcH (2 * k + 1) θ + 4 * a * Real.sin θ * Real.sin (k * θ) ^ 2

theorem funcB_def (k a θ : ℝ) :
    funcB k a θ = funcH (2 * k + 1) θ + 4 * a * Real.sin θ * Real.sin (k * θ) ^ 2 := rfl

/-- Threshold rational function $G(x) = \frac{2x^2 + 3x + 1}{6x}$ governing sign changes of
$b'(\theta)$. -/
noncomputable def funcG (x : ℝ) : ℝ := (2 * x ^ 2 + 3 * x + 1) / (6 * x)

theorem funcG_def (x : ℝ) : funcG x = (2 * x ^ 2 + 3 * x + 1) / (6 * x) := rfl

/-- Derivative formula $b'(\theta) = B(\theta) / (2 \sin^2(\kappa\theta))$ at any angle $\theta$
with $\sin(\kappa\theta) \neq 0$. -/
theorem hasDerivAt_polarB {k a θ : ℝ} (hsin : Real.sin (k * θ) ≠ 0) :
    HasDerivAt (polarB k a) (funcB k a θ / (2 * Real.sin (k * θ) ^ 2)) θ := by
  have hkθ : k * θ ≠ 0 := fun h0 ↦ hsin (by rw [h0, Real.sin_zero])
  have hθ : θ ≠ 0 := right_ne_zero_of_mul hkθ
  let g : ℝ → ℝ :=
    fun t ↦ (1 - 2 * a) * Real.cos t + Real.sin t * (Real.cos (k * t) / Real.sin (k * t))
  have hev : g =ᶠ[𝓝 θ] polarB k a :=
    (eventually_ne_nhds hθ).mono fun t ht ↦ (polarB_of_ne_zero ht).symm
  have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k θ := by simpa using (hasDerivAt_id θ).const_mul k
  have hd_cosk : HasDerivAt (fun t : ℝ ↦ Real.cos (k * t)) (-Real.sin (k * θ) * k) θ :=
    (Real.hasDerivAt_cos (k * θ)).comp θ hlin
  have hd_sink : HasDerivAt (fun t : ℝ ↦ Real.sin (k * t)) (Real.cos (k * θ) * k) θ :=
    (Real.hasDerivAt_sin (k * θ)).comp θ hlin
  have hd_cotk := hd_cosk.div hd_sink hsin
  have hdg : HasDerivAt g
      ((1 - 2 * a) * (-Real.sin θ) +
        (Real.cos θ * (Real.cos (k * θ) / Real.sin (k * θ)) +
          Real.sin θ *
            ((-Real.sin (k * θ) * k * Real.sin (k * θ) -
              Real.cos (k * θ) * (Real.cos (k * θ) * k)) / Real.sin (k * θ) ^ 2))) θ :=
    ((Real.hasDerivAt_cos θ).const_mul (1 - 2 * a)).add ((Real.hasDerivAt_sin θ).mul hd_cotk)
  refine (hdg.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hsin2 : Real.sin ((2 * k + 1) * θ) =
      2 * Real.sin (k * θ) * Real.cos (k * θ) * Real.cos θ +
        (Real.cos (k * θ) ^ 2 - Real.sin (k * θ) ^ 2) * Real.sin θ := by
    rw [show (2 * k + 1) * θ = k * θ + (k * θ + θ) by ring, Real.sin_add, Real.cos_add,
      Real.sin_add]
    ring
  rw [funcB, funcH, hsin2]
  field_simp [hsin]
  linear_combination -(2 * k + 1) * Real.sin θ * Real.cos_sq_add_sin_sq (k * θ)

/-- Explicit value of `deriv (polarB k a) θ` in terms of $B(\theta)$ when
$\sin(\kappa\theta) \neq 0$. -/
theorem deriv_polarB {k a θ : ℝ} (hsin : Real.sin (k * θ) ≠ 0) :
    deriv (polarB k a) θ = funcB k a θ / (2 * Real.sin (k * θ) ^ 2) :=
  (hasDerivAt_polarB hsin).deriv

/-- Expression of `deriv (polarB k a) θ` via $H_{2\kappa + 1}(\theta)$ when
$\sin(\kappa\theta) \neq 0$. -/
theorem deriv_polarB_eq_funcH {k a θ : ℝ} (hsin : Real.sin (k * θ) ≠ 0) :
    deriv (polarB k a) θ =
      funcH (2 * k + 1) θ / (2 * Real.sin (k * θ) ^ 2) + 2 * a * Real.sin θ := by
  rw [deriv_polarB hsin, funcB]; field_simp [hsin]; ring

/-- Polar discriminant derivative $D'(\theta) = 2 b(\theta) b'(\theta)$ when
$\sin(\kappa\theta) \neq 0$. -/
theorem hasDerivAt_polarDisc {k a θ : ℝ} (hsin : Real.sin (k * θ) ≠ 0) :
    HasDerivAt (polarDisc k a) (2 * polarB k a θ * deriv (polarB k a) θ) θ := by
  have hb : HasDerivAt (polarB k a) (deriv (polarB k a) θ) θ :=
    (hasDerivAt_polarB hsin).congr_deriv (deriv_polarB hsin).symm
  rw [show polarDisc k a = fun t ↦ (polarB k a * polarB k a) t - 4 * a * (a - 1) by
    ext t; simp [polarDisc, sq]]
  exact ((hb.mul hb).congr_deriv (by ring)).sub_const (4 * a * (a - 1))

/-- Explicit value of `deriv (polarDisc k a) θ` when $\sin(\kappa\theta) \neq 0$. -/
theorem deriv_polarDisc {k a θ : ℝ} (hsin : Real.sin (k * θ) ≠ 0) :
    deriv (polarDisc k a) θ = 2 * polarB k a θ * deriv (polarB k a) θ :=
  (hasDerivAt_polarDisc hsin).deriv

/-- Derivative formula $r_+'(\theta) = -b'(\theta) r_+(\theta) / \sqrt{D(\theta)}$ when $a \neq 0$,
$\sin(\kappa\theta) \neq 0$, and $D(\theta) > 0$. -/
theorem hasDerivAt_polarRPlus {k a θ : ℝ} (ha : a ≠ 0) (hsin : Real.sin (k * θ) ≠ 0)
    (hD : 0 < polarDisc k a θ) :
    HasDerivAt (polarRPlus k a)
      (-deriv (polarB k a) θ * polarRPlus k a θ / Real.sqrt (polarDisc k a θ)) θ := by
  have hb : HasDerivAt (polarB k a) (deriv (polarB k a) θ) θ :=
    (hasDerivAt_polarB hsin).congr_deriv (deriv_polarB hsin).symm
  have hsqrt := (hasDerivAt_polarDisc hsin).sqrt hD.ne'
  have hs : Real.sqrt (polarDisc k a θ) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  refine ((hb.neg.add hsqrt).div_const (2 * a)).congr_deriv ?_
  rw [polarRPlus]; field_simp [ha, hs]; ring

/-- Explicit value of `deriv (polarRPlus k a) θ` when $a \neq 0$, $\sin(\kappa\theta) \neq 0$, and
$D(\theta) > 0$. -/
theorem deriv_polarRPlus {k a θ : ℝ} (ha : a ≠ 0) (hsin : Real.sin (k * θ) ≠ 0)
    (hD : 0 < polarDisc k a θ) :
    deriv (polarRPlus k a) θ =
      -deriv (polarB k a) θ * polarRPlus k a θ / Real.sqrt (polarDisc k a θ) :=
  (hasDerivAt_polarRPlus ha hsin hD).deriv

/-- Derivative formula $r_-'(\theta) = b'(\theta) r_-(\theta) / \sqrt{D(\theta)}$ when $a \neq 0$,
$\sin(\kappa\theta) \neq 0$, and $D(\theta) > 0$. -/
theorem hasDerivAt_polarRMinus {k a θ : ℝ} (ha : a ≠ 0) (hsin : Real.sin (k * θ) ≠ 0)
    (hD : 0 < polarDisc k a θ) :
    HasDerivAt (polarRMinus k a)
      (deriv (polarB k a) θ * polarRMinus k a θ / Real.sqrt (polarDisc k a θ)) θ := by
  have hb : HasDerivAt (polarB k a) (deriv (polarB k a) θ) θ :=
    (hasDerivAt_polarB hsin).congr_deriv (deriv_polarB hsin).symm
  have hsqrt := (hasDerivAt_polarDisc hsin).sqrt hD.ne'
  have hs : Real.sqrt (polarDisc k a θ) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  refine ((hb.neg.sub hsqrt).div_const (2 * a)).congr_deriv ?_
  rw [polarRMinus]; field_simp [ha, hs]; ring

/-- Explicit value of `deriv (polarRMinus k a) θ` when $a \neq 0$, $\sin(\kappa\theta) \neq 0$, and
$D(\theta) > 0$. -/
theorem deriv_polarRMinus {k a θ : ℝ} (ha : a ≠ 0) (hsin : Real.sin (k * θ) ≠ 0)
    (hD : 0 < polarDisc k a θ) :
    deriv (polarRMinus k a) θ =
      deriv (polarB k a) θ * polarRMinus k a θ / Real.sqrt (polarDisc k a θ) :=
  (hasDerivAt_polarRMinus ha hsin hD).deriv

/-! ### Characteristic Quadratic and Ordered Roots -/

/-- Linear coefficient of $q_{\kappa,\gamma}(z)$, equal to $1 + 1/\kappa$ for finite $\kappa$ and
$1$ at $\kappa = \infty$. -/
noncomputable def quadLinCoeff (κ : WithTop ℝ) : ℝ :=
  match κ with | (k : ℝ) => 1 + 1 / k | ⊤ => 1

@[simp] theorem quadLinCoeff_coe (k : ℝ) : quadLinCoeff (k : WithTop ℝ) = 1 + 1 / k := rfl

@[simp] theorem quadLinCoeff_top : quadLinCoeff ⊤ = 1 := rfl

/-- Discriminant $\Delta_{\kappa,\gamma} = (1 + 1/\kappa)^2 - 4\gamma$ (or $1 - 4\gamma$ at
$\kappa = \infty$) of $q_{\kappa,\gamma}(z)$. -/
noncomputable def quadDisc (κ : WithTop ℝ) (γ : ℝ) : ℝ := quadLinCoeff κ ^ 2 - 4 * γ
theorem quadDisc_def (κ : WithTop ℝ) (γ : ℝ) : quadDisc κ γ = quadLinCoeff κ ^ 2 - 4 * γ := rfl
@[simp] theorem quadDisc_coe (k γ : ℝ) :
    quadDisc (k : WithTop ℝ) γ = (1 + 1 / k) ^ 2 - 4 * γ := rfl
@[simp] theorem quadDisc_top (γ : ℝ) : quadDisc ⊤ γ = 1 - 4 * γ := by simp [quadDisc]

/-- Characteristic quadratic polynomial $q_{\kappa,\gamma}(z) = \gamma z^2 + (1 + 1/\kappa) z + 1$
(or $\gamma z^2 + z + 1$ at $\kappa = \infty$) governing critical points of $f_{\kappa,\gamma}$. -/
noncomputable def quadPoly (κ : WithTop ℝ) (γ : ℝ) (z : ℂ) : ℂ :=
  match κ with
  | (k : ℝ) => (γ : ℂ) * z ^ 2 + (1 + 1 / (k : ℂ)) * z + 1
  | ⊤ => (γ : ℂ) * z ^ 2 + z + 1

@[simp] theorem quadPoly_coe (k γ : ℝ) (z : ℂ) :
    quadPoly (k : WithTop ℝ) γ z = (γ : ℂ) * z ^ 2 + (1 + 1 / (k : ℂ)) * z + 1 := rfl

@[simp] theorem quadPoly_top (γ : ℝ) (z : ℂ) : quadPoly ⊤ γ z = (γ : ℂ) * z ^ 2 + z + 1 := rfl

/-- Unified expression of $q_{\kappa,\gamma}(z)$ in terms of `quadLinCoeff κ`. -/
theorem quadPoly_eq_linCoeff (κ : WithTop ℝ) (γ : ℝ) (z : ℂ) :
    quadPoly κ γ z = (γ : ℂ) * z ^ 2 + (quadLinCoeff κ : ℂ) * z + 1 := by cases κ <;> simp

/-- Value $q_{\kappa,\gamma}(-1/\gamma) = (\gamma\kappa - 1) / (\gamma\kappa)$ for finite
$\kappa \neq 0$ and $\gamma \neq 0$. -/
theorem quadPoly_neg_inv_gamma {k γ : ℝ} (hk : k ≠ 0) (hγ : γ ≠ 0) :
    quadPoly (k : WithTop ℝ) γ (-1 / (γ : ℂ)) = (((γ * k - 1) / (γ * k) : ℝ) : ℂ) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  rw [quadPoly_coe]; push_cast; field_simp [hkC, hγC]; ring

/-- Value $q_{\kappa,\gamma}(-\kappa) = (\gamma\kappa - 1)\kappa$ for finite $\kappa \neq 0$. -/
theorem quadPoly_neg_coe {k γ : ℝ} (hk : k ≠ 0) :
    quadPoly (k : WithTop ℝ) γ (-(k : ℂ)) = (((γ * k - 1) * k : ℝ) : ℂ) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [quadPoly_coe]; push_cast; field_simp [hkC]; ring

/-- At $\theta = 0$ and $a = \gamma\kappa$, the polar discriminant $D(0)$ coincides with the
characteristic discriminant $\Delta_{\kappa,\gamma}$ whenever $\kappa \neq 0$. -/
theorem polarDisc_zero_eq_quadDisc {k : ℝ} (hk : k ≠ 0) (γ : ℝ) :
    polarDisc k (γ * k) 0 = quadDisc (k : WithTop ℝ) γ := by
  rw [polarDisc, polarB_zero, quadDisc_coe]; field_simp [hk]; ring

/-- First root $\alpha_1$ of $q_{\kappa,\gamma}(z)$, ordered so that $\alpha_1 \le \alpha_2$ when
the roots are real and $\mathrm{Im}\,\alpha_1 > 0$ when $\Delta_{\kappa,\gamma} < 0$ (and equal to
the unique linear root at $\gamma = 0$). -/
noncomputable def quadAlpha1 (κ : WithTop ℝ) (γ : ℝ) : ℂ :=
  if γ = 0 then match κ with | (k : ℝ) => (-(k / (k + 1)) : ℝ) | ⊤ => -1
  else if 0 ≤ quadDisc κ γ then
    if 0 < γ then (((-quadLinCoeff κ - Real.sqrt (quadDisc κ γ)) / (2 * γ) : ℝ) : ℂ)
    else (((-quadLinCoeff κ + Real.sqrt (quadDisc κ γ)) / (2 * γ) : ℝ) : ℂ)
  else ((-quadLinCoeff κ / (2 * γ) : ℝ) : ℂ) +
      ((Real.sqrt (-quadDisc κ γ) / (2 * γ) : ℝ) : ℂ) * Complex.I

/-- Second root $\alpha_2$ of $q_{\kappa,\gamma}(z)$, ordered so that $\alpha_1 \le \alpha_2$ when
the roots are real and $\mathrm{Im}\,\alpha_2 < 0$ when $\Delta_{\kappa,\gamma} < 0$ (and equal to
the unique linear root at $\gamma = 0$). -/
noncomputable def quadAlpha2 (κ : WithTop ℝ) (γ : ℝ) : ℂ :=
  if γ = 0 then match κ with | (k : ℝ) => (-(k / (k + 1)) : ℝ) | ⊤ => -1
  else if 0 ≤ quadDisc κ γ then
    if 0 < γ then (((-quadLinCoeff κ + Real.sqrt (quadDisc κ γ)) / (2 * γ) : ℝ) : ℂ)
    else (((-quadLinCoeff κ - Real.sqrt (quadDisc κ γ)) / (2 * γ) : ℝ) : ℂ)
  else ((-quadLinCoeff κ / (2 * γ) : ℝ) : ℂ) -
      ((Real.sqrt (-quadDisc κ γ) / (2 * γ) : ℝ) : ℂ) * Complex.I

@[simp] theorem quadAlpha1_top_zero : quadAlpha1 ⊤ 0 = -1 := by simp [quadAlpha1]

@[simp] theorem quadAlpha2_top_zero : quadAlpha2 ⊤ 0 = -1 := by simp [quadAlpha2]

@[simp] theorem quadAlpha1_coe_zero (k : ℝ) :
    quadAlpha1 (k : WithTop ℝ) 0 = -(k : ℂ) / ((k : ℂ) + 1) := by simp [quadAlpha1, neg_div]

@[simp] theorem quadAlpha2_coe_zero (k : ℝ) :
    quadAlpha2 (k : WithTop ℝ) 0 = -(k : ℂ) / ((k : ℂ) + 1) := by simp [quadAlpha2, neg_div]

/-- Ordering inequality $\mathrm{Re}\,\alpha_1 \le \mathrm{Re}\,\alpha_2$ for all
$(\kappa, \gamma)$. -/
theorem quadAlpha1_re_le_quadAlpha2_re (κ : WithTop ℝ) (γ : ℝ) :
    (quadAlpha1 κ γ).re ≤ (quadAlpha2 κ γ).re := by
  dsimp only [quadAlpha1, quadAlpha2]; split_ifs with hγ hΔ hpos
  · exact le_rfl
  · rw [Complex.ofReal_re, Complex.ofReal_re]
    exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (quadDisc κ γ)]) (by linarith)
  · rw [Complex.ofReal_re, Complex.ofReal_re]
    have hγ_neg : 2 * γ < 0 := by linarith [lt_of_le_of_ne (not_lt.mp hpos) hγ]
    exact div_le_div_of_nonpos_of_le hγ_neg.le (by linarith [Real.sqrt_nonneg (quadDisc κ γ)])
  · rw [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero,
      sub_zero]

/-- Whenever $\Delta_{\kappa,\gamma} \ge 0$, both $\alpha_1$ and $\alpha_2$ have zero imaginary
part. -/
theorem quadAlpha_im_eq_zero_of_disc_nonneg {κ : WithTop ℝ} {γ : ℝ} (hΔ : 0 ≤ quadDisc κ γ) :
    (quadAlpha1 κ γ).im = 0 ∧ (quadAlpha2 κ γ).im = 0 := by
  by_cases hγ : γ = 0
  · cases κ with
    | top => simp [quadAlpha1, quadAlpha2, hγ]
    | coe k => simp only [quadAlpha1, quadAlpha2, hγ, ↓reduceIte, Complex.ofReal_im, and_self]
  · by_cases hpos : 0 < γ <;>
      simp only [quadAlpha1, quadAlpha2, hγ, hΔ, hpos, ↓reduceIte, Complex.ofReal_im, and_self]

/-- When $\gamma \neq 0$ and $\Delta_{\kappa,\gamma} > 0$, the real parts satisfy strict inequality
$\mathrm{Re}\,\alpha_1 < \mathrm{Re}\,\alpha_2$. -/
theorem quadAlpha1_re_lt_quadAlpha2_re_of_disc_pos {κ : WithTop ℝ} {γ : ℝ} (hγ : γ ≠ 0)
    (hΔ : 0 < quadDisc κ γ) : (quadAlpha1 κ γ).re < (quadAlpha2 κ γ).re := by
  dsimp only [quadAlpha1, quadAlpha2]; have hs := Real.sqrt_pos.mpr hΔ
  split_ifs with hγ0 hΔ' hpos
  · exact absurd hγ0 hγ
  · rw [Complex.ofReal_re, Complex.ofReal_re]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  · rw [Complex.ofReal_re, Complex.ofReal_re, div_eq_mul_inv, div_eq_mul_inv]
    have hγ_neg : 2 * γ < 0 := by linarith [lt_of_le_of_ne (not_lt.mp hpos) hγ]
    exact mul_lt_mul_of_neg_right (by linarith) (inv_lt_zero.mpr hγ_neg)
  · exact absurd hΔ.le hΔ'

/-- When $\gamma < 0$, the discriminant $\Delta_{\kappa,\gamma}$ is strictly positive and
$\alpha_1, \alpha_2$ are real with $\alpha_1 < 0 < \alpha_2$. -/
theorem quadAlpha_signs_of_neg (κ : WithTop ℝ) {γ : ℝ} (hγ : γ < 0) :
    0 < quadDisc κ γ ∧ (quadAlpha1 κ γ).im = 0 ∧ (quadAlpha2 κ γ).im = 0 ∧
      (quadAlpha1 κ γ).re < 0 ∧ 0 < (quadAlpha2 κ γ).re := by
  have hΔ : 0 < quadDisc κ γ := by rw [quadDisc]; nlinarith [sq_nonneg (quadLinCoeff κ)]
  obtain ⟨him1, him2⟩ := quadAlpha_im_eq_zero_of_disc_nonneg hΔ.le
  have hsq : |quadLinCoeff κ| < Real.sqrt (quadDisc κ γ) :=
    Real.sqrt_sq_eq_abs (quadLinCoeff κ) ▸
      Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [quadDisc]; linarith)
  have hre1 : (quadAlpha1 κ γ).re = (-quadLinCoeff κ + Real.sqrt (quadDisc κ γ)) / (2 * γ) := by
    simp only [quadAlpha1, hγ.ne, hΔ.le, not_lt.mpr hγ.le, ↓reduceIte, Complex.ofReal_re]
  have hre2 : (quadAlpha2 κ γ).re = (-quadLinCoeff κ - Real.sqrt (quadDisc κ γ)) / (2 * γ) := by
    simp only [quadAlpha2, hγ.ne, hΔ.le, not_lt.mpr hγ.le, ↓reduceIte, Complex.ofReal_re]
  exact ⟨hΔ, him1, him2, hre1 ▸ div_neg_of_pos_of_neg (by linarith [le_abs_self (quadLinCoeff κ)])
    (by linarith), hre2 ▸ div_pos_of_neg_of_neg (by linarith [neg_le_abs (quadLinCoeff κ)])
    (by linarith)⟩

/-- When $\Delta_{\kappa,\gamma} < 0$, one has $\gamma > 0$, $\mathrm{Im}\,\alpha_1 > 0$,
$\mathrm{Im}\,\alpha_2 < 0$, and $\alpha_2 = \overline{\alpha_1}$. -/
theorem quadAlpha_conj_of_disc_neg {κ : WithTop ℝ} {γ : ℝ} (hΔ : quadDisc κ γ < 0) :
    0 < γ ∧ 0 < (quadAlpha1 κ γ).im ∧ (quadAlpha2 κ γ).im < 0 ∧
      quadAlpha2 κ γ = conj (quadAlpha1 κ γ) := by
  have hγ_pos : 0 < γ := by rw [quadDisc] at hΔ; nlinarith [sq_nonneg (quadLinCoeff κ)]
  have hpos_im : 0 < Real.sqrt (-quadDisc κ γ) / (2 * γ) :=
    div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hΔ)) (by linarith)
  simp only [quadAlpha1, quadAlpha2, hγ_pos.ne', not_le.mpr hΔ, ↓reduceIte]
  refine ⟨hγ_pos, (re_im_ofReal_add_I _ _).2 ▸ hpos_im, ?_, ?_⟩
  · rw [Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_sub]
    exact neg_lt_zero.mpr hpos_im
  · rw [map_add, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      sub_eq_add_neg]

/-- Factorization $q_{\kappa,\gamma}(z) = \gamma (z - \alpha_1)(z - \alpha_2)$ whenever
$\gamma \neq 0$. -/
theorem quadPoly_eq_mul_roots (κ : WithTop ℝ) {γ : ℝ} (hγ : γ ≠ 0) (z : ℂ) :
    quadPoly κ γ z = (γ : ℂ) * (z - quadAlpha1 κ γ) * (z - quadAlpha2 κ γ) := by
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have hvieta (a b : ℂ) (hs : 2 * (γ : ℂ) * (a + b) = -2 * (quadLinCoeff κ : ℂ))
      (hp : 4 * (γ : ℂ) ^ 2 * (a * b) = 4 * (γ : ℂ)) :
      (γ : ℂ) * z ^ 2 + (quadLinCoeff κ : ℂ) * z + 1 = (γ : ℂ) * (z - a) * (z - b) :=
    mul_left_cancel₀ (a := 4 * (γ : ℂ)) (mul_ne_zero (by norm_num) hγC)
      (by linear_combination 2 * (γ : ℂ) * z * hs - hp)
  have hsq_pos (hΔ : 0 ≤ quadDisc κ γ) :
      (Real.sqrt (quadDisc κ γ) : ℂ) ^ 2 = (quadLinCoeff κ : ℂ) ^ 2 - 4 * (γ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hΔ, quadDisc]; push_cast; ring
  rw [quadPoly_eq_linCoeff]; dsimp only [quadAlpha1, quadAlpha2]
  split_ifs with h0 hΔ hpos
  · exact absurd h0 hγ
  · push_cast; refine hvieta _ _ (by field_simp [hγC]; ring) ?_
    rw [show 4 * (γ : ℂ) ^ 2 * (_ * _) = (quadLinCoeff κ : ℂ) ^ 2 -
      (Real.sqrt (quadDisc κ γ) : ℂ) ^ 2 by field_simp [hγC]; ring]
    linear_combination -(hsq_pos hΔ)
  · push_cast; refine hvieta _ _ (by field_simp [hγC]; ring) ?_
    rw [show 4 * (γ : ℂ) ^ 2 * (_ * _) = (quadLinCoeff κ : ℂ) ^ 2 -
      (Real.sqrt (quadDisc κ γ) : ℂ) ^ 2 by field_simp [hγC]; ring]
    linear_combination -(hsq_pos hΔ)
  · have hsq : (Real.sqrt (-quadDisc κ γ) : ℂ) ^ 2 = 4 * (γ : ℂ) - (quadLinCoeff κ : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith), quadDisc]; push_cast; ring
    push_cast; refine hvieta _ _ (by field_simp [hγC]; ring) ?_
    rw [show 4 * (γ : ℂ) ^ 2 * (_ * _) = (quadLinCoeff κ : ℂ) ^ 2 -
      (Real.sqrt (-quadDisc κ γ) : ℂ) ^ 2 * Complex.I ^ 2 by field_simp [hγC]; ring]
    linear_combination hsq - (Real.sqrt (-quadDisc κ γ) : ℂ) ^ 2 * Complex.I_sq

/-- Whenever $\gamma \neq 0$, $\alpha_1$ is a root of $q_{\kappa,\gamma}(z)$. -/
theorem quadPoly_quadAlpha1_of_ne_zero (κ : WithTop ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    quadPoly κ γ (quadAlpha1 κ γ) = 0 := by rw [quadPoly_eq_mul_roots κ hγ]; simp

/-- Whenever $\gamma \neq 0$, $\alpha_2$ is a root of $q_{\kappa,\gamma}(z)$. -/
theorem quadPoly_quadAlpha2_of_ne_zero (κ : WithTop ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    quadPoly κ γ (quadAlpha2 κ γ) = 0 := by rw [quadPoly_eq_mul_roots κ hγ]; simp

end Papers.arxiv_2011_06199
