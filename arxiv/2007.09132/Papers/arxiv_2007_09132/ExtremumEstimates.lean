module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kishor D. Kucche, Sagar T. Sutar, "Analysis
   of Nonlinear Fractional Differential Equations Involving Atangana-Baleanu-Caputo Derivative",
   arXiv:2007.09132, https://arxiv.org/abs/2007.09132, DOI:
   https://doi.org/10.1016/j.chaos.2020.110556. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_09132.Preliminaries

import PaperLib.Analysis.FractionalCalculus.AtanganaBaleanuGronwall
import PaperLib.Analysis.SpecialFunctions.MittagLefflerBounds
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay

/-!
# Estimates on Atangana–Baleanu–Caputo Derivatives at Extreme Points (`arXiv:2007.09132v1`)

Formalizes Section 3 (Theorems 3.1–3.4 and Equations (3.1)–(3.4)) of Kishor D. Kucche and Sagar T.
Sutar, *Analysis of Nonlinear Fractional Differential Equations Involving Atangana--Baleanu--Caputo
Derivative*, `arXiv:2007.09132v1` (`main.tex`).

## Main declarations

- `Papers.arxiv_2007_09132.pollardSpectralKernel`,
  `Papers.arxiv_2007_09132.pollardSpectralKernel_pos`,
  `Papers.arxiv_2007_09132.mittagLefflerOne_neg_rpow_eq_pollardIntegral`,
  `Papers.arxiv_2007_09132.mittagLefflerOne_abKernel_eq_pollardIntegral`,
  `Papers.arxiv_2007_09132.neg_div_mul_mittagLefflerOne_abKernel_mul_nonneg`: Pollard's positive
  spectral kernel $K_\alpha(r)$, its integral representation for $E_\alpha(-\tau^\alpha)$ and
  $E_\alpha\bigl(-\frac{\alpha}{1 - \alpha}\tau_0^\alpha\bigr)$, and nonnegativity of the initial
  boundary term when $m(0) \le 0$.
- `Papers.arxiv_2007_09132.abCaputo_eq_neg_mul_add_integral_of_apply_eq_zero`,
  `Papers.arxiv_2007_09132.deriv_mittagLefflerOne_abKernel_mul_neg_nonneg`: scalar
  integration-by-parts formula at a zero $m(\tau_0) = 0$ and nonnegativity of the interior
  kernel-derivative integrand.
- `Papers.arxiv_2007_09132.abCaputo_nonneg_of_zero_of_nonpos`,
  `Papers.arxiv_2007_09132.abCaputo_nonneg_of_differentiableOn_zero_of_nonpos`,
  `Papers.arxiv_2007_09132.abCaputo_strict_pos_witness_sub`: nonnegativity of
  ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau_0)$ at $\tau_0 \in (0, T]$ with
  $m(\tau_0) = 0$ and $m \le 0$ on $[0, \tau_0)$, on both `MemSobolevH1Icc 0 T` and classically
  differentiable $L^2$-derivative functions, with strict witness $m(\tau) = \tau - T$.
- `Papers.arxiv_2007_09132.abCaputo_nonpos_of_zero_of_nonneg`,
  `Papers.arxiv_2007_09132.abCaputo_nonpos_of_differentiableOn_zero_of_nonneg`,
  `Papers.arxiv_2007_09132.abCaputo_strict_neg_witness_sub`: dual nonpositivity estimate when
  $m(\tau_0) = 0$ and $m \ge 0$ on $[0, \tau_0)$, with strict witness $m(\tau) = T - \tau$.
- `Papers.arxiv_2007_09132.abCaputo_nonneg_of_isMaxOn`,
  `Papers.arxiv_2007_09132.abCaputo_nonneg_of_differentiableOn_isMaxOn`,
  `Papers.arxiv_2007_09132.abCaputo_interior_max_witness`,
  `Papers.arxiv_2007_09132.abCaputo_nonpos_of_isMinOn`,
  `Papers.arxiv_2007_09132.abCaputo_nonpos_of_differentiableOn_isMinOn`,
  `Papers.arxiv_2007_09132.abCaputo_interior_min_witness`: maximum and minimum principles for
  ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha f(\tau_0)$ at $\tau_0 \in [0, T]$, together with
  interior extremum witnesses on $[0, T]$.

## Source correspondence

* `main.tex`:
  - Section 3, Proof of Theorem 3.1, Equation (3.1) (lines 155–157):
    `abCaputo_eq_neg_mul_add_integral_of_apply_eq_zero`.
  - Section 3, Proof of Theorem 3.1, Pollard representation and Equations (3.2), (3.3), and (3.4)
    (lines 158–190): `pollardSpectralKernel`,
    `pollardSpectralKernel_def`, `pollardSpectralKernel_zero`, `pollardSpectralKernel_pos`,
    `mittagLefflerOne_neg_rpow_eq_pollardIntegral`,
    `mittagLefflerOne_abKernel_eq_pollardIntegral`,
    `neg_div_mul_mittagLefflerOne_abKernel_mul_nonneg`, and
    `deriv_mittagLefflerOne_abKernel_mul_neg_nonneg`.
  - Section 3, Theorem 3.1 (lines 143–146):
    `abCaputo_nonneg_of_zero_of_nonpos`, `abCaputo_nonneg_of_differentiableOn_zero_of_nonpos`, and
    `abCaputo_strict_pos_witness_sub`.
  - Section 3, Theorem 3.2 (lines 199–202):
    `abCaputo_nonpos_of_zero_of_nonneg`, `abCaputo_nonpos_of_differentiableOn_zero_of_nonneg`, and
    `abCaputo_strict_neg_witness_sub`.
  - Section 3, Theorem 3.3 (lines 212–216):
    `abCaputo_nonneg_of_isMaxOn`, `abCaputo_nonneg_of_differentiableOn_isMaxOn`, and
    `abCaputo_interior_max_witness`.
  - Section 3, Theorem 3.4 (unlabelled `theorem`, lines 234–238):
    `abCaputo_nonpos_of_isMinOn`, `abCaputo_nonpos_of_differentiableOn_isMinOn`, and
    `abCaputo_interior_min_witness`.

## Formalization notes

1. **Ambient $H^1(0, T)$ regularity in Section 3** (lines 143–241): Theorems 3.1–3.4 assume $m$
   (or $f$) is differentiable on $J = [0, T]$ with ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m
   \in C(J)$, while Definition 2.2 defines ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha$ on
   $H^1(0, T)$ and line 148 integrates ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m$ by parts on
   $[0, \tau_0]$. Because pointwise differentiability on $[0, T]$ alone does not ensure Lebesgue
   integrability of $m'$ on $(0, T)$ (whereas $m \in H^1(0, T) \cap C([0, T])$ gives absolute
   continuity and automatically yields ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m \in
   C([0, T])$), each estimate is proved both on the ambient Sobolev carrier `MemSobolevH1Icc 0 T`
   and in a classically differentiable $L^2$-derivative specialization establishing continuity of
   ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m$ as part of the conclusion.
2. **Left endpoint $\tau_0 = 0$ in Theorems 3.3–3.4** (lines 217–231): the proof of Theorem 3.3
   invokes Theorem 3.1 (stated for $\tau_0 \in (0, T]$) at an arbitrary maximizer $\tau_0 \in J =
   [0, T]$ and writes strict inequality $m(\tau) < 0$ on $J \setminus \{\tau_0\}$. At $\tau_0 = 0$
   the fractional derivative vanishes directly (`atanganaBaleanuCaputoDeriv_same`), and on
   $[0, \tau_0)$ only the non-strict inequality $m(\tau) \le 0$ is needed and holds for general
   maximizers.
-/

@[expose] public section

namespace Papers.arxiv_2007_09132

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### Part 1: Pollard Spectral Kernel and Integration-by-Parts Identities -/

section PollardKernelAndIBP

/-- Pollard's positive spectral kernel
$K_\alpha(r) = \frac{1}{\pi} \frac{r^{\alpha - 1} \sin(\alpha \pi)}{r^{2\alpha} +
2 r^\alpha \cos(\alpha \pi) + 1}$ appearing in the Laplace-mixture representation of
$E_\alpha(-\tau^\alpha)$ for $0 < \alpha < 1$ and $r > 0$. -/
noncomputable def pollardSpectralKernel (α r : ℝ) : ℝ :=
  (1 / π) * (r ^ (α - 1) * Real.sin (α * π) /
    (r ^ (2 * α) + 2 * r ^ α * Real.cos (α * π) + 1))

/-- Definitional unfolding of `Papers.arxiv_2007_09132.pollardSpectralKernel`. -/
lemma pollardSpectralKernel_def (α r : ℝ) :
    pollardSpectralKernel α r =
      (1 / π) * (r ^ (α - 1) * Real.sin (α * π) /
        (r ^ (2 * α) + 2 * r ^ α * Real.cos (α * π) + 1)) := rfl

@[simp, grind =] theorem pollardSpectralKernel_zero {α : ℝ} (hα : α ≠ 1) :
    pollardSpectralKernel α 0 = 0 := by
  rw [pollardSpectralKernel_def, Real.zero_rpow (sub_ne_zero.mpr hα), zero_mul, zero_div, mul_zero]

/-- Strict positivity of `pollardSpectralKernel α r` for $0 < \alpha < 1$ and $r > 0$. -/
theorem pollardSpectralKernel_pos {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) :
    0 < pollardSpectralKernel α r := by
  rw [pollardSpectralKernel_def]
  have hsin : 0 < Real.sin (α * π) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  have hcos : -1 < Real.cos (α * π) := by
    have hlt : Real.cos π < Real.cos (α * π) :=
      Real.strictAntiOn_cos ⟨(mul_pos hα0 Real.pi_pos).le, by nlinarith [Real.pi_pos]⟩
        ⟨Real.pi_pos.le, le_rfl⟩ (by nlinarith [Real.pi_pos])
    rwa [Real.cos_pi] at hlt
  have h2α : r ^ (2 * α) = (r ^ α) ^ 2 := by
    rw [← Real.rpow_natCast (r ^ α) 2, ← Real.rpow_mul hr.le]; congr 1; ring
  have hden : 0 < r ^ (2 * α) + 2 * r ^ α * Real.cos (α * π) + 1 := by
    rw [h2α]
    have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
    have hsq1 : 0 ≤ (1 - Real.cos (α * π)) / 2 * (r ^ α - 1) ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) zero_le_two) (sq_nonneg _)
    have hsq2 : 0 < (1 + Real.cos (α * π)) / 2 * (r ^ α + 1) ^ 2 :=
      mul_pos (div_pos (by linarith) zero_lt_two) (sq_pos_of_pos (by linarith))
    nlinarith
  have hrpow : 0 < r ^ (α - 1) := Real.rpow_pos_of_pos hr (α - 1)
  positivity

/-- Pollard's Laplace-mixture integral representation on $(0, \infty)$: for $0 < \alpha < 1$ and
$\tau > 0$, $E_\alpha(-\tau^\alpha) = \int_0^\infty e^{-r \tau} K_\alpha(r)\,\mathrm{d}r$. -/
theorem mittagLefflerOne_neg_rpow_eq_pollardIntegral {α τ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 < τ) :
    Real.mittagLefflerOne α (-τ ^ α) =
      ∫ r in Ioi (0 : ℝ), Real.exp (-r * τ) * pollardSpectralKernel α r := by
  let χ : ℝ := τ ^ α
  have hχ : 0 < χ := Real.rpow_pos_of_pos hτ α
  rw [show -τ ^ α = -χ from rfl, Real.mittagLefflerOne_neg_eq_branchCutIntegral hα0 hα1 hχ]
  have hchg := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ χ * u ^ (α - 1) * Real.exp (-u) /
      (u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (π * α) + χ ^ 2)) 0 hτ
  simp only [mul_zero, smul_eq_mul] at hchg
  have hpull : (Real.sin (π * α) / π) *
      (∫ u in Ioi (0 : ℝ), χ * u ^ (α - 1) * Real.exp (-u) /
        (u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (π * α) + χ ^ 2)) =
      ∫ r in Ioi (0 : ℝ), ((Real.sin (π * α) / π) * τ) *
        (χ * (τ * r) ^ (α - 1) * Real.exp (-(τ * r)) /
          ((τ * r) ^ (2 * α) + 2 * (τ * r) ^ α * χ * Real.cos (π * α) + χ ^ 2)) := by
    rw [integral_const_mul, hchg, ← mul_assoc, mul_assoc (Real.sin (π * α) / π),
      mul_inv_cancel₀ hτ.ne', mul_one]
  rw [hpull]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := mem_Ioi.mp hr
  have h2α : τ ^ (2 * α) = χ ^ 2 := by
    dsimp [χ]
    rw [← Real.rpow_natCast (τ ^ α) 2, ← Real.rpow_mul hτ.le]; congr 1; ring
  have hτ1 : τ * τ ^ (α - 1) = χ := by
    dsimp [χ]
    rw [← Real.rpow_one_add' hτ.le (by linarith : 1 + (α - 1) ≠ 0)]; congr 1; ring
  rw [Real.mul_rpow hτ.le hr0.le, Real.mul_rpow hτ.le hr0.le, Real.mul_rpow hτ.le hr0.le,
    show τ ^ α = χ from rfl, h2α, pollardSpectralKernel_def, mul_comm π α,
    show -(τ * r) = -r * τ by ring,
    show χ ^ 2 * r ^ (2 * α) + 2 * (χ * r ^ α) * χ * Real.cos (α * π) + χ ^ 2 =
      χ ^ 2 * (r ^ (2 * α) + 2 * r ^ α * Real.cos (α * π) + 1) by ring]
  have hden_ne : r ^ (2 * α) + 2 * r ^ α * Real.cos (α * π) + 1 ≠ 0 := by
    have hp := pollardSpectralKernel_pos hα0 hα1 hr0
    rw [pollardSpectralKernel_def] at hp
    intro h0; rw [h0, div_zero, mul_zero] at hp; exact hp.false
  calc ((Real.sin (α * π) / π) * τ) *
        (χ * (τ ^ (α - 1) * r ^ (α - 1)) * Real.exp (-r * τ) /
          (χ ^ 2 * (r ^ (2 * α) + 2 * r ^ α * Real.cos (α * π) + 1)))
      = ((Real.sin (α * π) / π) * (χ * (τ * τ ^ (α - 1)))) *
          (r ^ (α - 1) * Real.exp (-r * τ) /
            (χ ^ 2 * (r ^ (2 * α) + 2 * r ^ α * Real.cos (α * π) + 1))) := by ring
    _ = Real.exp (-r * τ) *
          (1 / π * (r ^ (α - 1) * Real.sin (α * π) /
            (r ^ (2 * α) + 2 * r ^ α * Real.cos (α * π) + 1))) := by
          rw [hτ1]; field_simp [hχ.ne', hden_ne, Real.pi_ne_zero]

/-- Pollard spectral integral formula and strict positivity for the Atangana–Baleanu Mittag-Leffler
kernel at $\tau_0 > 0$: for $0 < \alpha < 1$ and $\tau_0 > 0$,
$E_\alpha\bigl(-\frac{\alpha}{1 - \alpha}\tau_0^\alpha\bigr) = \int_0^\infty
\exp\bigl(-r \bigl(\frac{\alpha}{1 - \alpha}\bigr)^{1 / \alpha} \tau_0\bigr) K_\alpha(r)
\,\mathrm{d}r > 0$. -/
theorem mittagLefflerOne_abKernel_eq_pollardIntegral {α τ₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ₀ : 0 < τ₀) :
    Real.mittagLefflerOne α (-(α / (1 - α)) * τ₀ ^ α) =
      (∫ r in Ioi (0 : ℝ),
        Real.exp (-r * ((α / (1 - α)) ^ (1 / α) * τ₀)) * pollardSpectralKernel α r) ∧
      0 < ∫ r in Ioi (0 : ℝ),
        Real.exp (-r * ((α / (1 - α)) ^ (1 / α) * τ₀)) * pollardSpectralKernel α r := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hrate : 0 < α / (1 - α) := div_pos hα0 h1α
  let τ : ℝ := (α / (1 - α)) ^ (1 / α) * τ₀
  have hτ : 0 < τ := mul_pos (Real.rpow_pos_of_pos hrate _) hτ₀
  have hpow : -(α / (1 - α)) * τ₀ ^ α = -τ ^ α := by
    dsimp [τ]
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hrate _).le hτ₀.le, ← Real.rpow_mul hrate.le,
      one_div_mul_cancel hα0.ne', Real.rpow_one, neg_mul]
  have heq : Real.mittagLefflerOne α (-(α / (1 - α)) * τ₀ ^ α) =
      ∫ r in Ioi (0 : ℝ), Real.exp (-r * τ) * pollardSpectralKernel α r := by
    rw [hpow]
    exact mittagLefflerOne_neg_rpow_eq_pollardIntegral hα0 hα1 hτ
  have hpos : 0 < Real.mittagLefflerOne α (-(α / (1 - α)) * τ₀ ^ α) := by
    simpa only [sub_zero] using mittagLefflerOne_abKernel_pos hα0 hα1 hτ₀.le (x := τ₀) (s := 0)
  exact ⟨heq, heq ▸ hpos⟩

/-- Nonnegativity of the initial boundary term
$-\frac{B(\alpha)}{1 - \alpha} E_\alpha\bigl(-\frac{\alpha}{1 - \alpha}\tau_0^\alpha\bigr) m(0)$
when $0 < \alpha < 1$, $B(\alpha) > 0$, $\tau_0 > 0$, and $m(0) \le 0$. -/
theorem neg_div_mul_mittagLefflerOne_abKernel_mul_nonneg
    {B : ℝ → ℝ} {α τ₀ : ℝ} {m : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) (hτ₀ : 0 < τ₀) (hm0 : m 0 ≤ 0) :
    0 ≤ -(B α / (1 - α)) * Real.mittagLefflerOne α (-(α / (1 - α)) * τ₀ ^ α) * m 0 := by
  obtain ⟨heq, hint_pos⟩ := mittagLefflerOne_abKernel_eq_pollardIntegral hα0 hα1 hτ₀
  have hker_pos : 0 < Real.mittagLefflerOne α (-(α / (1 - α)) * τ₀ ^ α) := heq.symm ▸ hint_pos
  have hpref_pos : 0 < B α / (1 - α) := div_pos hB (sub_pos.mpr hα1)
  exact mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpref_pos.le) hker_pos.le) hm0

/-- Scalar integration-by-parts identity for `atanganaBaleanuCaputoDeriv` at a point
$\tau_0 \in [0, T]$ where $m(\tau_0) = 0$, for any $m \in H^1(0, T) \cap C([0, T])$ and
$\alpha > 0$. -/
theorem abCaputo_eq_neg_mul_add_integral_of_apply_eq_zero
    {B : ℝ → ℝ} {α T τ₀ : ℝ} {m : ℝ → ℝ}
    (hα : 0 < α) (hm : MemSobolevH1Icc 0 T m) (hτ₀ : τ₀ ∈ Icc 0 T) (hm0 : m τ₀ = 0) :
    atanganaBaleanuCaputoDeriv (B α) α 0 m τ₀ =
      -(B α / (1 - α)) *
        (Real.mittagLefflerOne α (-(α / (1 - α)) * τ₀ ^ α) * m 0 +
          ∫ σ in (0 : ℝ)..τ₀,
            deriv (fun u : ℝ ↦ Real.mittagLefflerOne α (-(α / (1 - α)) * (τ₀ - u) ^ α)) σ *
              m σ) := by
  have hac := (hm.mono le_rfl hτ₀.1 hτ₀.2).absolutelyContinuousOnInterval hτ₀.1
  rw [atanganaBaleanuCaputoDeriv_eq_sub_integral hα hτ₀.1 hac, hm0, sub_zero]
  rcases eq_or_lt_of_le hτ₀.1 with rfl | hpos
  · simp [hm0]
  · have hcongr :
        (∫ σ in (0 : ℝ)..τ₀,
          ((α / (1 - α)) * (τ₀ - σ) ^ (α - 1) *
            Real.mittagLeffler α α (-(α / (1 - α)) * (τ₀ - σ) ^ α)) * m σ) =
        ∫ σ in (0 : ℝ)..τ₀,
          deriv (fun u : ℝ ↦ Real.mittagLefflerOne α (-(α / (1 - α)) * (τ₀ - u) ^ α)) σ * m σ := by
      rw [intervalIntegral.integral_of_le hpos.le, intervalIntegral.integral_of_le hpos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun σ hσ ↦ ?_
      rw [(hasDerivAt_mittagLefflerOne_abKernel hα hσ.2).deriv]
    rw [hcongr]
    ring

/-- Pointwise nonnegativity of
$\bigl(\frac{\mathrm{d}}{\mathrm{d}\tau} E_\alpha\bigl(-\frac{\alpha}{1 - \alpha}
(\tau_0 - \tau)^\alpha\bigr)\bigr)(-m(\tau))$ on $[0, \tau_0)$ when $0 < \alpha < 1$ and
$m(\tau) \le 0$. -/
theorem deriv_mittagLefflerOne_abKernel_mul_neg_nonneg
    {α τ₀ τ : ℝ} {m : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ : τ ∈ Ico 0 τ₀) (hmτ : m τ ≤ 0) :
    0 ≤ deriv (fun u : ℝ ↦ Real.mittagLefflerOne α (-(α / (1 - α)) * (τ₀ - u) ^ α)) τ * (-m τ) := by
  rw [(hasDerivAt_mittagLefflerOne_abKernel hα0 hτ.2).deriv]
  exact mul_nonneg (deriv_mittagLefflerOne_abKernel_pos hα0 hα1 hτ.2).le (neg_nonneg.mpr hmτ)

end PollardKernelAndIBP

/-! ### Part 2: Sign Estimates at Zeros Approached One-Sidedly -/

section ZeroBoundarySignEstimates

/-- If $0 < \alpha < 1$, $B(\alpha) > 0$, $m \in H^1(0, T) \cap C([0, T])$, $\tau_0 \in (0, T]$,
$m(\tau_0) = 0$, and $m(\tau) \le 0$ for all $\tau \in [0, \tau_0)$, then
$0 \le {}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau_0)$. -/
theorem abCaputo_nonneg_of_zero_of_nonpos
    {B : ℝ → ℝ} {α T τ₀ : ℝ} {m : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hm : MemSobolevH1Icc 0 T m) (hτ₀ : τ₀ ∈ Ioc 0 T)
    (hm0 : m τ₀ = 0) (hm_le : ∀ τ ∈ Ico 0 τ₀, m τ ≤ 0) :
    0 ≤ atanganaBaleanuCaputoDeriv (B α) α 0 m τ₀ :=
  atanganaBaleanuCaputoDeriv_nonneg_of_nonpos hα0 hα1 hB hτ₀.1
    ((hm.mono le_rfl hτ₀.1.le hτ₀.2).absolutelyContinuousOnInterval hτ₀.1.le) hm0 hm_le

/-- Classically differentiable specialization of `abCaputo_nonneg_of_zero_of_nonpos`: if $m$ is
differentiable on $[0, T]$ with $m' \in L^2(0, T)$ and satisfies $m(\tau_0) = 0$ at
$\tau_0 \in (0, T]$ with $m \le 0$ on $[0, \tau_0)$, then
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau_0) \ge 0$ and
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m$ is continuous on $[0, T]$. -/
theorem abCaputo_nonneg_of_differentiableOn_zero_of_nonpos
    {B : ℝ → ℝ} {α T τ₀ : ℝ} {m : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hm_diff : DifferentiableOn ℝ m (Icc 0 T))
    (hm_lp : MemLp (deriv m) 2 (volume.restrict (Ioo 0 T)))
    (hτ₀ : τ₀ ∈ Ioc 0 T) (hm0 : m τ₀ = 0) (hm_le : ∀ τ ∈ Ico 0 τ₀, m τ ≤ 0) :
    0 ≤ atanganaBaleanuCaputoDeriv (B α) α 0 m τ₀ ∧
      ContinuousOn (atanganaBaleanuCaputoDeriv (B α) α 0 m) (Icc 0 T) := by
  have hT : 0 ≤ T := hτ₀.1.le.trans hτ₀.2
  have hm : MemSobolevH1Icc 0 T m := memSobolevH1Icc_of_differentiableOn hm_diff hT hm_lp
  exact ⟨abCaputo_nonneg_of_zero_of_nonpos hα0 hα1 hB hm hτ₀ hm0 hm_le,
    hm.continuousOn_atanganaBaleanuCaputoDeriv hα0 hT⟩

/-- Non-vacuity and strictness witness for `abCaputo_nonneg_of_zero_of_nonpos`: on $[0, T]$ with
$T > 0$, the smooth affine function $m(\tau) = \tau - T$ belongs to `MemSobolevH1Icc 0 T`, vanishes
at $\tau_0 = T \in (0, T]$, satisfies $m(\tau) < 0$ on $[0, T)$, and has strictly positive ABC
fractional derivative ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(T) > 0$. -/
theorem abCaputo_strict_pos_witness_sub
    {B : ℝ → ℝ} {α T : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) :
    let m : ℝ → ℝ := fun τ ↦ τ - T
    MemSobolevH1Icc 0 T m ∧
      ContDiffOn ℝ 1 m (Icc 0 T) ∧
      m T = 0 ∧
      (∀ τ ∈ Ico 0 T, m τ < 0) ∧
      0 < atanganaBaleanuCaputoDeriv (B α) α 0 m T := by
  dsimp only
  have hcd : ContDiffOn ℝ 1 (fun τ : ℝ ↦ τ - T) (Icc 0 T) := contDiffOn_id.sub contDiffOn_const
  refine ⟨memSobolevH1Icc_of_contDiffOn hcd hT.le, hcd, sub_self T,
    fun τ hτ ↦ sub_neg.mpr hτ.2, ?_⟩
  have heq : atanganaBaleanuCaputoDeriv (B α) α 0 (fun τ : ℝ ↦ τ - T) T =
      atanganaBaleanuCaputoDeriv (B α) α 0 (fun τ : ℝ ↦ τ - 0) T := by
    rw [atanganaBaleanuCaputoDeriv_sub_const]
    simp only [sub_zero]
  rw [heq, atanganaBaleanuCaputoDeriv_sub_const_self hα0 hT, sub_zero]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hξ : 0 ≤ (α / (1 - α)) * T ^ α :=
    mul_nonneg (div_nonneg hα0.le h1α.le) (Real.rpow_nonneg hT.le α)
  have hml : 0 < Real.mittagLeffler α 2 (-(α / (1 - α)) * T ^ α) := by
    rw [neg_mul]
    exact Real.mittagLeffler_neg_pos hα0 hα1.le (by linarith) hξ
  exact mul_pos (mul_pos (div_pos hB h1α) hT) hml

/-- Dual sign estimate at a zero approached from above: if $0 < \alpha < 1$, $B(\alpha) > 0$,
$m \in H^1(0, T) \cap C([0, T])$, $\tau_0 \in (0, T]$, $m(\tau_0) = 0$, and $0 \le m(\tau)$ for all
$\tau \in [0, \tau_0)$, then ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau_0) \le 0$. -/
theorem abCaputo_nonpos_of_zero_of_nonneg
    {B : ℝ → ℝ} {α T τ₀ : ℝ} {m : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hm : MemSobolevH1Icc 0 T m) (hτ₀ : τ₀ ∈ Ioc 0 T)
    (hm0 : m τ₀ = 0) (hm_ge : ∀ τ ∈ Ico 0 τ₀, 0 ≤ m τ) :
    atanganaBaleanuCaputoDeriv (B α) α 0 m τ₀ ≤ 0 := by
  have h := abCaputo_nonneg_of_zero_of_nonpos hα0 hα1 hB hm.neg hτ₀
    (by simp [hm0]) (fun τ hτ ↦ neg_nonpos.mpr (hm_ge τ hτ))
  rw [atanganaBaleanuCaputoDeriv_neg] at h
  exact neg_nonneg.mp h

/-- Classically differentiable specialization of `abCaputo_nonpos_of_zero_of_nonneg`: if $m$ is
differentiable on $[0, T]$ with $m' \in L^2(0, T)$ and satisfies $m(\tau_0) = 0$ at
$\tau_0 \in (0, T]$ with $m \ge 0$ on $[0, \tau_0)$, then
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau_0) \le 0$ and
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m$ is continuous on $[0, T]$. -/
theorem abCaputo_nonpos_of_differentiableOn_zero_of_nonneg
    {B : ℝ → ℝ} {α T τ₀ : ℝ} {m : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hm_diff : DifferentiableOn ℝ m (Icc 0 T))
    (hm_lp : MemLp (deriv m) 2 (volume.restrict (Ioo 0 T)))
    (hτ₀ : τ₀ ∈ Ioc 0 T) (hm0 : m τ₀ = 0) (hm_ge : ∀ τ ∈ Ico 0 τ₀, 0 ≤ m τ) :
    atanganaBaleanuCaputoDeriv (B α) α 0 m τ₀ ≤ 0 ∧
      ContinuousOn (atanganaBaleanuCaputoDeriv (B α) α 0 m) (Icc 0 T) := by
  have hT : 0 ≤ T := hτ₀.1.le.trans hτ₀.2
  have hm : MemSobolevH1Icc 0 T m := memSobolevH1Icc_of_differentiableOn hm_diff hT hm_lp
  exact ⟨abCaputo_nonpos_of_zero_of_nonneg hα0 hα1 hB hm hτ₀ hm0 hm_ge,
    hm.continuousOn_atanganaBaleanuCaputoDeriv hα0 hT⟩

/-- Non-vacuity and strictness witness for `abCaputo_nonpos_of_zero_of_nonneg`: on $[0, T]$ with
$T > 0$, $m(\tau) = T - \tau$ belongs to `MemSobolevH1Icc 0 T`, vanishes at $\tau_0 = T \in (0, T]$,
satisfies $m(\tau) > 0$ on $[0, T)$, and has strictly negative ABC fractional derivative
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(T) < 0$. -/
theorem abCaputo_strict_neg_witness_sub
    {B : ℝ → ℝ} {α T : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) :
    let m : ℝ → ℝ := fun τ ↦ T - τ
    MemSobolevH1Icc 0 T m ∧
      ContDiffOn ℝ 1 m (Icc 0 T) ∧
      m T = 0 ∧
      (∀ τ ∈ Ico 0 T, 0 < m τ) ∧
      atanganaBaleanuCaputoDeriv (B α) α 0 m T < 0 := by
  dsimp only
  obtain ⟨hm_sob, hm_cd, _, _, hpos⟩ := abCaputo_strict_pos_witness_sub hT hα0 hα1 hB
  have hneg_eq : (fun τ : ℝ ↦ T - τ) = -(fun τ : ℝ ↦ τ - T) := funext fun _ ↦ (neg_sub _ _).symm
  refine ⟨hneg_eq ▸ hm_sob.neg, hneg_eq ▸ hm_cd.neg, sub_self T, fun τ hτ ↦ sub_pos.mpr hτ.2, ?_⟩
  rw [hneg_eq, atanganaBaleanuCaputoDeriv_neg]
  exact neg_neg_of_pos hpos

end ZeroBoundarySignEstimates

/-! ### Part 3: Global Maximum and Minimum Estimates on `[0, T]` -/

section GlobalExtremumEstimates

/-- Maximum principle for the Atangana–Baleanu–Caputo fractional derivative: if $0 < \alpha < 1$,
$B(\alpha) > 0$, $f \in H^1(0, T) \cap C([0, T])$, and $f$ attains its maximum on $[0, T]$ at
$\tau_0 \in [0, T]$, then $0 \le {}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha f(\tau_0)$. -/
theorem abCaputo_nonneg_of_isMaxOn
    {B : ℝ → ℝ} {α T τ₀ : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hf : MemSobolevH1Icc 0 T f) (hτ₀ : τ₀ ∈ Icc 0 T) (hmax : IsMaxOn f (Icc 0 T) τ₀) :
    0 ≤ atanganaBaleanuCaputoDeriv (B α) α 0 f τ₀ := by
  rcases eq_or_lt_of_le hτ₀.1 with rfl | hpos
  · simp
  · rw [← atanganaBaleanuCaputoDeriv_sub_const (B α) α 0 f (f τ₀) τ₀]
    exact abCaputo_nonneg_of_zero_of_nonpos hα0 hα1 hB
      (hf.sub (memSobolevH1Icc_const 0 T (f τ₀))) ⟨hpos, hτ₀.2⟩ (sub_self _)
      fun τ hτ ↦ sub_nonpos.mpr (hmax ⟨hτ.1, hτ.2.le.trans hτ₀.2⟩)

/-- Classically differentiable specialization of `abCaputo_nonneg_of_isMaxOn`: if $f$ is
differentiable on $[0, T]$ with $f' \in L^2(0, T)$ and attains its maximum on $[0, T]$ at
$\tau_0 \in [0, T]$, then ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha f(\tau_0) \ge 0$ and
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha f$ is continuous on $[0, T]$. -/
theorem abCaputo_nonneg_of_differentiableOn_isMaxOn
    {B : ℝ → ℝ} {α T τ₀ : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hf_diff : DifferentiableOn ℝ f (Icc 0 T))
    (hf_lp : MemLp (deriv f) 2 (volume.restrict (Ioo 0 T)))
    (hτ₀ : τ₀ ∈ Icc 0 T) (hmax : IsMaxOn f (Icc 0 T) τ₀) :
    0 ≤ atanganaBaleanuCaputoDeriv (B α) α 0 f τ₀ ∧
      ContinuousOn (atanganaBaleanuCaputoDeriv (B α) α 0 f) (Icc 0 T) := by
  have hT : 0 ≤ T := hτ₀.1.trans hτ₀.2
  have hf : MemSobolevH1Icc 0 T f := memSobolevH1Icc_of_differentiableOn hf_diff hT hf_lp
  exact ⟨abCaputo_nonneg_of_isMaxOn hα0 hα1 hB hf hτ₀ hmax,
    hf.continuousOn_atanganaBaleanuCaputoDeriv hα0 hT⟩

/-- Interior maximum witness for `abCaputo_nonneg_of_isMaxOn`: on $[0, T]$ with $T > 0$, the smooth
quadratic $f(\tau) = \tau(T - \tau)$ belongs to `MemSobolevH1Icc 0 T`, attains its global maximum at
the interior midpoint $\tau_0 = T / 2 \in (0, T)$, and satisfies
$0 \le {}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha f(T / 2)$. -/
theorem abCaputo_interior_max_witness
    {B : ℝ → ℝ} {α T : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) :
    let f : ℝ → ℝ := fun τ ↦ τ * (T - τ)
    MemSobolevH1Icc 0 T f ∧
      ContDiffOn ℝ 1 f (Icc 0 T) ∧
      T / 2 ∈ Ioo 0 T ∧
      IsMaxOn f (Icc 0 T) (T / 2) ∧
      0 ≤ atanganaBaleanuCaputoDeriv (B α) α 0 f (T / 2) := by
  dsimp only
  let f : ℝ → ℝ := fun τ ↦ τ * (T - τ)
  have hcd : ContDiffOn ℝ 1 f (Icc 0 T) :=
    contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)
  have hf_sob : MemSobolevH1Icc 0 T f := memSobolevH1Icc_of_contDiffOn hcd hT.le
  have hmid : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have hmax : IsMaxOn f (Icc 0 T) (T / 2) := fun τ _ ↦ by
    dsimp [f]
    have hsq : 0 ≤ (τ - T / 2) ^ 2 := sq_nonneg (τ - T / 2)
    nlinarith
  exact ⟨hf_sob, hcd, hmid, hmax,
    abCaputo_nonneg_of_isMaxOn hα0 hα1 hB hf_sob (Ioo_subset_Icc_self hmid) hmax⟩

/-- Minimum principle for the Atangana–Baleanu–Caputo fractional derivative: if $0 < \alpha < 1$,
$B(\alpha) > 0$, $f \in H^1(0, T) \cap C([0, T])$, and $f$ attains its minimum on $[0, T]$ at
$\tau_0 \in [0, T]$, then ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha f(\tau_0) \le 0$. -/
theorem abCaputo_nonpos_of_isMinOn
    {B : ℝ → ℝ} {α T τ₀ : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hf : MemSobolevH1Icc 0 T f) (hτ₀ : τ₀ ∈ Icc 0 T) (hmin : IsMinOn f (Icc 0 T) τ₀) :
    atanganaBaleanuCaputoDeriv (B α) α 0 f τ₀ ≤ 0 := by
  have h := abCaputo_nonneg_of_isMaxOn (B := B) hα0 hα1 hB hf.neg hτ₀ hmin.neg
  rw [atanganaBaleanuCaputoDeriv_neg] at h
  exact neg_nonneg.mp h

/-- Classically differentiable specialization of `abCaputo_nonpos_of_isMinOn`: if $f$ is
differentiable on $[0, T]$ with $f' \in L^2(0, T)$ and attains its minimum on $[0, T]$ at
$\tau_0 \in [0, T]$, then ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha f(\tau_0) \le 0$ and
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha f$ is continuous on $[0, T]$. -/
theorem abCaputo_nonpos_of_differentiableOn_isMinOn
    {B : ℝ → ℝ} {α T τ₀ : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hf_diff : DifferentiableOn ℝ f (Icc 0 T))
    (hf_lp : MemLp (deriv f) 2 (volume.restrict (Ioo 0 T)))
    (hτ₀ : τ₀ ∈ Icc 0 T) (hmin : IsMinOn f (Icc 0 T) τ₀) :
    atanganaBaleanuCaputoDeriv (B α) α 0 f τ₀ ≤ 0 ∧
      ContinuousOn (atanganaBaleanuCaputoDeriv (B α) α 0 f) (Icc 0 T) := by
  have hT : 0 ≤ T := hτ₀.1.trans hτ₀.2
  have hf : MemSobolevH1Icc 0 T f := memSobolevH1Icc_of_differentiableOn hf_diff hT hf_lp
  exact ⟨abCaputo_nonpos_of_isMinOn hα0 hα1 hB hf hτ₀ hmin,
    hf.continuousOn_atanganaBaleanuCaputoDeriv hα0 hT⟩

/-- Interior minimum witness for `abCaputo_nonpos_of_isMinOn`: on $[0, T]$ with $T > 0$, the smooth
quadratic $f(\tau) = (\tau - T / 2)^2$ belongs to `MemSobolevH1Icc 0 T`, attains its global minimum
at the interior midpoint $\tau_0 = T / 2 \in (0, T)$, and satisfies
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha f(T / 2) \le 0$. -/
theorem abCaputo_interior_min_witness
    {B : ℝ → ℝ} {α T : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) :
    let f : ℝ → ℝ := fun τ ↦ (τ - T / 2) ^ 2
    MemSobolevH1Icc 0 T f ∧
      ContDiffOn ℝ 1 f (Icc 0 T) ∧
      T / 2 ∈ Ioo 0 T ∧
      IsMinOn f (Icc 0 T) (T / 2) ∧
      atanganaBaleanuCaputoDeriv (B α) α 0 f (T / 2) ≤ 0 := by
  dsimp only
  let f : ℝ → ℝ := fun τ ↦ (τ - T / 2) ^ 2
  have hcd : ContDiffOn ℝ 1 f (Icc 0 T) := (contDiffOn_id.sub contDiffOn_const).pow 2
  have hf_sob : MemSobolevH1Icc 0 T f := memSobolevH1Icc_of_contDiffOn hcd hT.le
  have hmid : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have hmin : IsMinOn f (Icc 0 T) (T / 2) := fun τ _ ↦ by
    dsimp [f]
    rw [sub_self, zero_pow two_ne_zero]
    exact sq_nonneg (τ - T / 2)
  exact ⟨hf_sob, hcd, hmid, hmin,
    abCaputo_nonpos_of_isMinOn hα0 hα1 hB hf_sob (Ioo_subset_Icc_self hmid) hmin⟩

end GlobalExtremumEstimates

end Papers.arxiv_2007_09132
