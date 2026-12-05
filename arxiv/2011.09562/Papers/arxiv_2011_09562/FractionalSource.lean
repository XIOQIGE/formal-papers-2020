module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Dahan Kassim, Nasser Eddine Tatar,
   "Convergence of solutions of fractional differential equations to power-type functions",
   arXiv:2011.09562, https://arxiv.org/abs/2011.09562. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09562.Preliminaries
public import Papers.arxiv_2011_09562.Inequalities

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Asymptotic Behavior for Fractional Source Terms (`arXiv:2011.09562v1`, Section 5)

Formalizes Section 5 of Kassim and Tatar (`arXiv:2011.09562v1`) on the large-time power-type
asymptotics of solutions to Caputo fractional differential equations whose right-hand side depends
on a lower-order Caputo fractional derivative:

1. **Initial value problem and Volterra representations**:
   - `IsFractionalCaputoIVP`, `isFractionalCaputoIVP_def`, `isFractionalCaputoIVP_iff`:
     the initial value problem
     $({}^C D_{0^+}^\alpha x)'(\tau) = f(\tau, x(\tau), {}^C D_{0^+}^\beta x(\tau))$ ($\tau > 0$),
     $x(0) = b_1$, $\lim_{\tau \to 0^+} ({}^C D_{0^+}^\alpha x)(\tau) = b_2$ with
     $0 < \beta < \alpha < 1$.
   - `isFractionalCaputoIVP_caputoDeriv_eq`, `isFractionalCaputoIVP_x_eq`,
     `isFractionalCaputoIVP_caputoDeriv_lower_eq`, and
     `continuousOn_caputoDeriv_lower_of_isFractionalCaputoIVP`: integral representations of
     ${}^C D_{0^+}^\alpha x$, $x$, and ${}^C D_{0^+}^\beta x$, together with continuity of
     ${}^C D_{0^+}^\beta x$ on $[0, \infty)$.
2. **Structural hypotheses `(C3)` and `(C4)`**:
   - `CondC3`, `condC3_def`, `condC3_iff`: mapping property into $C_{1 - \alpha}[0, \infty)$ along
     pairs in $AC[0, \infty)$.
   - `CondC4`, `condC4_def`, `condC4_iff`, `InClassMWith`: class-$M$ domination bound
     $|f(\tau, u, v)| \le F_1(\tau, |u|) + F_2(\tau, \tau^\beta |v|)$ and explicit Lipschitz
     weight witness predicate `InClassMWith`.
3. **A priori envelope estimate**:
   - `continuousOn_fractionalCaputoEnvelope`, `fractionalCaputoIVP_max_le`, and
     `fractionalCaputoIVP_max_le_rpow_top`: continuity, nonnegativity, and pointwise bounds
     $\max\{|x(\tau)|, \tau^\beta |{}^C D_{0^+}^\beta x(\tau)|\} \le |b_1| + z(\tau)$ (including
     the literal `\eqref{cd33}` integrand with $\tau^\beta$).
4. **Main asymptotic theorem**:
   - `tendsto_div_rpow_of_fractionalCaputoIVP_eq`, `tendsto_div_rpow_of_fractionalCaputoIVP`,
     `tendsto_div_rpow_of_fractionalCaputoIVP_lipWeight_eq`, and
     `tendsto_div_rpow_of_fractionalCaputoIVP_lipWeight`: global variable-rate Grönwall bound,
     $L^1((0, \infty))$ integrability of the source along solutions, and convergence
     $\lim_{\tau \to \infty} x(\tau) / \tau^\alpha = a$ with explicit identification
     $a = \bigl(b_2 + \int_{(0, \infty)} f(s, x(s), {}^C D_{0^+}^\beta x(s))\,\mathrm{d}s\bigr) /
     \Gamma(1 + \alpha)$.
5. **Explicit non-vacuity witness**:
   - `exists_nonTrivial_fractionalCaputoIVP_solution`: explicit non-degenerate solution with
     $\alpha = 2 / 3$, $\beta = 1 / 3$, $b_1 = 1$, $b_2 = 1$, and nonzero asymptotic limit.

## Main declarations

- `Papers.«arxiv-2011.09562».IsFractionalCaputoIVP`,
  `Papers.«arxiv-2011.09562».isFractionalCaputoIVP_def`,
  `Papers.«arxiv-2011.09562».isFractionalCaputoIVP_iff`,
  `Papers.«arxiv-2011.09562».isFractionalCaputoIVP_caputoDeriv_eq`,
  `Papers.«arxiv-2011.09562».isFractionalCaputoIVP_x_eq`,
  `Papers.«arxiv-2011.09562».isFractionalCaputoIVP_caputoDeriv_lower_eq`,
  `Papers.«arxiv-2011.09562».continuousOn_caputoDeriv_lower_of_isFractionalCaputoIVP`.
- `Papers.«arxiv-2011.09562».CondC3`, `Papers.«arxiv-2011.09562».condC3_def`,
  `Papers.«arxiv-2011.09562».condC3_iff`.
- `Papers.«arxiv-2011.09562».CondC4`, `Papers.«arxiv-2011.09562».condC4_def`,
  `Papers.«arxiv-2011.09562».condC4_iff`, `Papers.«arxiv-2011.09562».InClassMWith`.
- `Papers.«arxiv-2011.09562».continuousOn_fractionalCaputoEnvelope`,
  `Papers.«arxiv-2011.09562».fractionalCaputoIVP_max_le`,
  `Papers.«arxiv-2011.09562».fractionalCaputoIVP_max_le_rpow_top`.
- `Papers.«arxiv-2011.09562».tendsto_div_rpow_of_fractionalCaputoIVP_eq`,
  `Papers.«arxiv-2011.09562».tendsto_div_rpow_of_fractionalCaputoIVP`,
  `Papers.«arxiv-2011.09562».tendsto_div_rpow_of_fractionalCaputoIVP_lipWeight_eq`,
  `Papers.«arxiv-2011.09562».tendsto_div_rpow_of_fractionalCaputoIVP_lipWeight`.
- `Papers.«arxiv-2011.09562».exists_nonTrivial_fractionalCaputoIVP_solution`.

## Source correspondence

- `kassim.tex` (`\label{sec5}`, lines 684–875):
  - `\label{cd1}`: `IsFractionalCaputoIVP`.
  - `\label{cd2}`: `CondC3`, `CondC4`.
  - `\label{cd6}`: `isFractionalCaputoIVP_caputoDeriv_eq`.
  - `\label{cd7}`: `isFractionalCaputoIVP_x_eq`.
  - `\label{cd9.5}`: `isFractionalCaputoIVP_caputoDeriv_lower_eq`.
  - `\label{lem:4.2.3}`, `\label{cd32}`, `\label{cd33}`: `continuousOn_fractionalCaputoEnvelope`,
    `fractionalCaputoIVP_max_le`, `fractionalCaputoIVP_max_le_rpow_top` (with local
    interval-integrability guards for `F₁ s |b₁|` and `F₂ s |b₁|` on `[0, T]`).
  - `\label{thm:4.2.1}`, `\label{cd4}`: `tendsto_div_rpow_of_fractionalCaputoIVP_eq`,
    `tendsto_div_rpow_of_fractionalCaputoIVP`,
    `tendsto_div_rpow_of_fractionalCaputoIVP_lipWeight_eq`,
    `tendsto_div_rpow_of_fractionalCaputoIVP_lipWeight` (via `InClassMWith` or
    `InClassM.lipWeight`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2011_09562

private lemma continuousOn_Ici_of_forall_Icc {h : ℝ → ℝ}
    (hh : ∀ b > 0, ContinuousOn h (Icc 0 b)) :
    ContinuousOn h (Ici 0) := by
  intro x hx
  have hbx : 0 < x + 1 := by linarith [mem_Ici.mp hx]
  have hnhds : Icc 0 (x + 1) ∈ 𝓝[Ici 0] x :=
    mem_nhdsWithin.mpr
      ⟨Iio (x + 1), isOpen_Iio, mem_Iio.mpr (by linarith), fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
  exact (hh (x + 1) hbx x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin hnhds

/-! ### 1. Initial Value Problem and Integral Representations -/

section InitialValueProblem

/-- Caputo fractional initial value problem on $[0, \infty)$ with fractional source $f$:
$x \in AC[0, \infty)$, the continuous extension of ${}^C D_{0^+}^\alpha x$ taking value $b_2$ at
$0$ lies in $C_{1 - \alpha}^1[0, \infty)$,
$({}^C D_{0^+}^\alpha x)'(\tau) = f(\tau, x(\tau), {}^C D_{0^+}^\beta x(\tau))$ for all
$\tau > 0$, and $x(0) = b_1$. -/
def IsFractionalCaputoIVP (α β b₁ b₂ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  LocallyAbsCont x ∧
    MemWeightedContDiffHalfLine 1 (1 - α) (Function.update (caputoDeriv α 0 x) 0 b₂) ∧
    (∀ τ > 0, deriv (caputoDeriv α 0 x) τ = f τ (x τ) (caputoDeriv β 0 x τ)) ∧
    x 0 = b₁

/-- Definitional unfolding of `IsFractionalCaputoIVP`. -/
theorem isFractionalCaputoIVP_def (α β b₁ b₂ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) :
    IsFractionalCaputoIVP α β b₁ b₂ f x =
      (LocallyAbsCont x ∧
        MemWeightedContDiffHalfLine 1 (1 - α) (Function.update (caputoDeriv α 0 x) 0 b₂) ∧
        (∀ τ > 0, deriv (caputoDeriv α 0 x) τ = f τ (x τ) (caputoDeriv β 0 x τ)) ∧
        x 0 = b₁) :=
  rfl

/-- Characterization of `IsFractionalCaputoIVP`. -/
@[simp, grind =]
theorem isFractionalCaputoIVP_iff {α β b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ} :
    IsFractionalCaputoIVP α β b₁ b₂ f x ↔
      LocallyAbsCont x ∧
        MemWeightedContDiffHalfLine 1 (1 - α) (Function.update (caputoDeriv α 0 x) 0 b₂) ∧
        (∀ τ > 0, deriv (caputoDeriv α 0 x) τ = f τ (x τ) (caputoDeriv β 0 x τ)) ∧
        x 0 = b₁ :=
  Iff.rfl

private lemma deriv_update_caputoDeriv_eq {α β b₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hderiv : ∀ τ > 0, deriv (caputoDeriv α 0 x) τ = f τ (x τ) (caputoDeriv β 0 x τ))
    {s : ℝ} (hs : 0 < s) :
    deriv (Function.update (caputoDeriv α 0 x) 0 b₂) s =
      f s (x s) (caputoDeriv β 0 x s) := by
  have hev : Function.update (caputoDeriv α 0 x) 0 b₂ =ᶠ[𝓝 s] caputoDeriv α 0 x :=
    eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) fun _ ht ↦
      Function.update_of_ne (ne_of_gt ht) b₂ (caputoDeriv α 0 x)
  rw [hev.deriv_eq, hderiv s hs]

/-- First integral representation of a solution $x$ to `IsFractionalCaputoIVP`: for
$0 < \beta < \alpha < 1$ and $\tau > 0$,
$({}^C D_{0^+}^\alpha x)(\tau) =
b_2 + \int_0^\tau f(s, x(s), {}^C D_{0^+}^\beta x(s))\,\mathrm{d}s$. -/
theorem isFractionalCaputoIVP_caputoDeriv_eq
    {α β b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α)
    (hx : IsFractionalCaputoIVP α β b₁ b₂ f x) {τ : ℝ} (hτ : 0 < τ) :
    caputoDeriv α 0 x τ = b₂ + ∫ s in (0 : ℝ)..τ, f s (x s) (caputoDeriv β 0 x s) := by
  have hα0 : 0 < α := hβ.trans hβα
  let g : ℝ → ℝ := Function.update (caputoDeriv α 0 x) 0 b₂
  obtain ⟨hg_cont, hg_diff, hg'_mem⟩ := memWeightedContDiffOn_one_iff.mp (hx.2.1 τ hτ)
  have hg'_int : IntervalIntegrable (deriv g) volume 0 τ :=
    hg'_mem.intervalIntegrable (by linarith) (right_mem_Icc.mpr hτ.le)
  have hftc : (∫ s in (0 : ℝ)..τ, deriv g s) = g τ - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.le hg_cont
      (fun s hs ↦ (hg_diff s hs).hasDerivAt) hg'_int
  have hae : ∀ᵐ s, s ∈ Ι 0 τ → deriv g s = f s (x s) (caputoDeriv β 0 x s) := by
    rw [uIoc_of_le hτ.le]
    exact Eventually.of_forall fun s hs ↦ deriv_update_caputoDeriv_eq hx.2.2.1 hs.1
  have hint_eq : (∫ s in (0 : ℝ)..τ, deriv g s) =
      ∫ s in (0 : ℝ)..τ, f s (x s) (caputoDeriv β 0 x s) :=
    intervalIntegral.integral_congr_ae hae
  have hgτ : g τ = caputoDeriv α 0 x τ :=
    Function.update_of_ne hτ.ne' b₂ (caputoDeriv α 0 x)
  have hg0 : g 0 = b₂ := Function.update_self 0 b₂ (caputoDeriv α 0 x)
  linarith

/-- Volterra integral representation of a solution $x$ to `IsFractionalCaputoIVP`: for
$0 < \beta < \alpha < 1$ and $\tau \ge 0$,
$x(\tau) = b_1 + \frac{b_2}{\Gamma(\alpha + 1)} \tau^\alpha +
(I_{0^+}^{\alpha + 1} f(\cdot, x(\cdot), {}^C D_{0^+}^\beta x(\cdot)))(\tau)$. -/
theorem isFractionalCaputoIVP_x_eq
    {α β b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (hx : IsFractionalCaputoIVP α β b₁ b₂ f x) {τ : ℝ} (hτ : 0 ≤ τ) :
    x τ = b₁ + (b₂ / Real.Gamma (α + 1)) * τ ^ α +
      riemannLiouvilleIntegral (α + 1) 0 (fun s ↦ f s (x s) (caputoDeriv β 0 x s)) τ := by
  have hα0 : 0 < α := hβ.trans hβα
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · simp [hx.2.2.2, Real.zero_rpow hα0.ne']
  · let g : ℝ → ℝ := Function.update (caputoDeriv α 0 x) 0 b₂
    have hboot := (riemannLiouvilleIntegrable_of_caputoDeriv_memWeightedContDiffOn_of_eqOn
      hα0 hα hτ_pos (hx.1 τ hτ_pos) (hx.2.1 τ hτ_pos)
      (fun t ht ↦ (Function.update_of_ne ht.1.ne' b₂ (caputoDeriv α 0 x)).symm)).1
      τ (right_mem_Icc.mpr hτ_pos.le)
    have hrl_eq : riemannLiouvilleIntegral (α + 1) 0 (deriv g) τ =
        riemannLiouvilleIntegral (α + 1) 0 (fun s ↦ f s (x s) (caputoDeriv β 0 x s)) τ :=
      riemannLiouvilleIntegral_congr fun s hs ↦ deriv_update_caputoDeriv_eq hx.2.2.1 hs.1
    rw [hboot, hx.2.2.2, Function.update_self, sub_zero, hrl_eq]
    ring

/-- Fractional integral representation of the lower-order Caputo derivative of a solution $x$ to
`IsFractionalCaputoIVP`: for $0 < \beta < \alpha < 1$ and $\tau > 0$,
$({}^C D_{0^+}^\beta x)(\tau) = \frac{b_2}{\Gamma(\alpha - \beta + 1)} \tau^{\alpha - \beta} +
(I_{0^+}^{\alpha - \beta + 1} f(\cdot, x(\cdot), {}^C D_{0^+}^\beta x(\cdot)))(\tau)$. -/
theorem isFractionalCaputoIVP_caputoDeriv_lower_eq
    {α β b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (hx : IsFractionalCaputoIVP α β b₁ b₂ f x) {τ : ℝ} (hτ : 0 < τ) :
    caputoDeriv β 0 x τ = (b₂ / Real.Gamma (α - β + 1)) * τ ^ (α - β) +
      riemannLiouvilleIntegral (α - β + 1) 0 (fun s ↦ f s (x s) (caputoDeriv β 0 x s)) τ := by
  have hα0 : 0 < α := hβ.trans hβα
  have hαβ : 0 < α - β := sub_pos.mpr hβα
  let g : ℝ → ℝ := Function.update (caputoDeriv α 0 x) 0 b₂
  have hboot := (riemannLiouvilleIntegrable_of_caputoDeriv_memWeightedContDiffOn_of_eqOn
    hα0 hα hτ (hx.1 τ hτ) (hx.2.1 τ hτ)
    (fun t ht ↦ (Function.update_of_ne ht.1.ne' b₂ (caputoDeriv α 0 x)).symm)).2.2.2
    β ⟨hβ, hβα⟩ τ (right_mem_Icc.mpr hτ.le)
  obtain ⟨hg_cont, hg_diff, hg'_mem⟩ := memWeightedContDiffOn_one_iff.mp (hx.2.1 τ hτ)
  have hg'_int : IntervalIntegrable (deriv g) volume 0 τ :=
    hg'_mem.intervalIntegrable (by linarith) (right_mem_Icc.mpr hτ.le)
  let P : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, deriv g r
  have hg_split : EqOn g ((fun _ ↦ b₂) + P) (Ioo 0 τ) := by
    intro s hs
    have hsub : uIcc 0 s ⊆ uIcc 0 τ := by
      rw [uIcc_of_le hs.1.le, uIcc_of_le hτ.le]
      exact Icc_subset_Icc_right hs.2.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le
      (hg_cont.mono (Icc_subset_Icc_right hs.2.le))
      (fun r hr ↦ (hg_diff r ⟨hr.1, hr.2.trans_le hs.2.le⟩).hasDerivAt)
      (hg'_int.mono_set hsub)
    have hg0 : g 0 = b₂ := Function.update_self 0 b₂ (caputoDeriv α 0 x)
    dsimp only [Pi.add_apply, P]
    linarith
  have hP_cont : ContinuousOn P (Icc 0 τ) := by
    simpa only [P, uIcc_of_le hτ.le] using
      intervalIntegral.continuousOn_primitive_interval' hg'_int left_mem_uIcc
  have hint1 : RiemannLiouvilleIntegrable (α - β) 0 (fun _ : ℝ ↦ b₂) τ :=
    ContinuousOn.riemannLiouvilleIntegrable hαβ continuousOn_const
  have hint2 : RiemannLiouvilleIntegrable (α - β) 0 P τ :=
    ContinuousOn.riemannLiouvilleIntegrable hαβ hP_cont
  have hrl_eq : riemannLiouvilleIntegral (α - β + 1) 0 (deriv g) τ =
      riemannLiouvilleIntegral (α - β + 1) 0 (fun s ↦ f s (x s) (caputoDeriv β 0 x s)) τ :=
    riemannLiouvilleIntegral_congr fun s hs ↦ deriv_update_caputoDeriv_eq hx.2.2.1 hs.1
  rw [hboot.2, riemannLiouvilleIntegral_congr hg_split, riemannLiouvilleIntegral_add hint1 hint2,
    riemannLiouvilleIntegral_const hαβ hτ.le b₂, smul_eq_mul,
    riemannLiouvilleIntegral_primitive_eq_add_one hαβ hτ.le hg'_int, sub_zero, hrl_eq]
  ring

/-- Continuity of the lower-order Caputo fractional derivative ${}^C D_{0^+}^\beta x$ on
$[0, \infty)$ for any solution $x$ of `IsFractionalCaputoIVP` with $0 < \beta < \alpha < 1$. -/
theorem continuousOn_caputoDeriv_lower_of_isFractionalCaputoIVP
    {α β b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (hx : IsFractionalCaputoIVP α β b₁ b₂ f x) :
    ContinuousOn (caputoDeriv β 0 x) (Ici 0) := by
  have hα0 : 0 < α := hβ.trans hβα
  have hαβ : 0 < α - β := sub_pos.mpr hβα
  let g : ℝ → ℝ := Function.update (caputoDeriv α 0 x) 0 b₂
  refine continuousOn_Ici_of_forall_Icc fun b hb ↦ ?_
  have hg_cont : ContinuousOn g (Icc 0 b) := (memWeightedContDiffOn_one_iff.mp (hx.2.1 b hb)).1
  have hg_w0 : MemWeightedContinuousOn 0 0 b g :=
    MemWeightedContinuousOn.of_continuousOn le_rfl hg_cont
  have hrl_cont : ContinuousOn (riemannLiouvilleIntegral (α - β) 0 g) (Icc 0 b) :=
    continuousOn_Icc_riemannLiouvilleIntegral_of_lt hαβ zero_lt_one hαβ hg_w0
  have hboot := (riemannLiouvilleIntegrable_of_caputoDeriv_memWeightedContDiffOn_of_eqOn
    hα0 hα hb (hx.1 b hb) (hx.2.1 b hb)
    (fun t ht ↦ (Function.update_of_ne ht.1.ne' b₂ (caputoDeriv α 0 x)).symm)).2.2.2
    β ⟨hβ, hβα⟩
  refine hrl_cont.congr fun τ hτ ↦ ?_
  rcases hτ.1.eq_or_lt with rfl | hτ_pos
  · rw [caputoDeriv_def, riemannLiouvilleIntegral_same, riemannLiouvilleIntegral_same]
  · exact (hboot τ hτ).2

end InitialValueProblem

/-! ### 2. Structural Hypotheses `(C3)` and `(C4)` -/

section Hypotheses

/-- Structural hypothesis `(C3)`: $f(\cdot, v(\cdot), w(\cdot)) \in C_{1 - \alpha}[0, \infty)$
for every pair of locally absolutely continuous functions $v, w \in AC[0, \infty)$. -/
def CondC3 (α : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ v w : ℝ → ℝ, LocallyAbsCont v → LocallyAbsCont w →
    MemWeightedContinuousHalfLine (1 - α) (fun τ ↦ f τ (v τ) (w τ))

/-- Definitional unfolding of `CondC3`. -/
theorem condC3_def (α : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    CondC3 α f =
      (∀ v w : ℝ → ℝ, LocallyAbsCont v → LocallyAbsCont w →
        MemWeightedContinuousHalfLine (1 - α) (fun τ ↦ f τ (v τ) (w τ))) :=
  rfl

/-- Characterization of `CondC3`. -/
@[simp, grind =]
theorem condC3_iff {α : ℝ} {f : ℝ → ℝ → ℝ → ℝ} :
    CondC3 α f ↔
      ∀ v w : ℝ → ℝ, LocallyAbsCont v → LocallyAbsCont w →
        MemWeightedContinuousHalfLine (1 - α) (fun τ ↦ f τ (v τ) (w τ)) :=
  Iff.rfl

/-- Structural hypothesis `(C4)`: there exist $F_1, F_2 \in M$ such that
$|f(\tau, u, v)| \le F_1(\tau, |u|) + F_2(\tau, \tau^\beta |v|)$ for all $\tau > 0$ and
$u, v \in \mathbb{R}$. -/
def CondC4 (β : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ F₁ F₂ : ℝ → ℝ → ℝ, InClassM F₁ ∧ InClassM F₂ ∧
    ∀ τ > 0, ∀ u v : ℝ, |f τ u v| ≤ F₁ τ |u| + F₂ τ (τ ^ β * |v|)

/-- Definitional unfolding of `CondC4`. -/
theorem condC4_def (β : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    CondC4 β f =
      (∃ F₁ F₂ : ℝ → ℝ → ℝ, InClassM F₁ ∧ InClassM F₂ ∧
        ∀ τ > 0, ∀ u v : ℝ, |f τ u v| ≤ F₁ τ |u| + F₂ τ (τ ^ β * |v|)) :=
  rfl

/-- Characterization of `CondC4`. -/
@[simp, grind =]
theorem condC4_iff {β : ℝ} {f : ℝ → ℝ → ℝ → ℝ} :
    CondC4 β f ↔
      ∃ F₁ F₂ : ℝ → ℝ → ℝ, InClassM F₁ ∧ InClassM F₂ ∧
        ∀ τ > 0, ∀ u v : ℝ, |f τ u v| ≤ F₁ τ |u| + F₂ τ (τ ^ β * |v|) :=
  Iff.rfl

/-- Explicit-weight membership in class $M$: $F : (0, \infty) \times [0, \infty) \to [0, \infty)$
is nonnegative, Carathéodory measurable, nondecreasing in the second argument, and Lipschitz in
the second argument with continuous weight $N$ on $[0, \infty)$. -/
def InClassMWith (F : ℝ → ℝ → ℝ) (N : ℝ → ℝ) : Prop :=
  (∀ τ > 0, ∀ r ≥ 0, 0 ≤ F τ r) ∧
    (∀ r ≥ 0, AEStronglyMeasurable (fun τ ↦ F τ r) (volume.restrict (Ioi 0))) ∧
    ContinuousOn N (Ici 0) ∧
    ∀ τ > 0, ∀ r s : ℝ, 0 ≤ r → r ≤ s →
      0 ≤ F τ s - F τ r ∧ F τ s - F τ r ≤ N τ * (s - r)

/-- Definitional unfolding of `InClassMWith`. -/
theorem inClassMWith_def (F : ℝ → ℝ → ℝ) (N : ℝ → ℝ) :
    InClassMWith F N =
      ((∀ τ > 0, ∀ r ≥ 0, 0 ≤ F τ r) ∧
        (∀ r ≥ 0, AEStronglyMeasurable (fun τ ↦ F τ r) (volume.restrict (Ioi 0))) ∧
        ContinuousOn N (Ici 0) ∧
        ∀ τ > 0, ∀ r s : ℝ, 0 ≤ r → r ≤ s →
          0 ≤ F τ s - F τ r ∧ F τ s - F τ r ≤ N τ * (s - r)) :=
  rfl

/-- Characterization of `InClassMWith`. -/
@[simp, grind =]
theorem inClassMWith_iff {F : ℝ → ℝ → ℝ} {N : ℝ → ℝ} :
    InClassMWith F N ↔
      (∀ τ > 0, ∀ r ≥ 0, 0 ≤ F τ r) ∧
        (∀ r ≥ 0, AEStronglyMeasurable (fun τ ↦ F τ r) (volume.restrict (Ioi 0))) ∧
        ContinuousOn N (Ici 0) ∧
        ∀ τ > 0, ∀ r s : ℝ, 0 ≤ r → r ≤ s →
          0 ≤ F τ s - F τ r ∧ F τ s - F τ r ≤ N τ * (s - r) :=
  Iff.rfl

/-- Every `InClassMWith F N` witness yields `InClassM F`. -/
theorem InClassMWith.inClassM {F : ℝ → ℝ → ℝ} {N : ℝ → ℝ} (hF : InClassMWith F N) :
    InClassM F :=
  ⟨hF.1, hF.2.1, N, hF.2.2⟩

/-- Equivalence between `InClassM F` and existential `InClassMWith F N`. -/
theorem inClassM_iff_exists_inClassMWith {F : ℝ → ℝ → ℝ} :
    InClassM F ↔ ∃ N : ℝ → ℝ, InClassMWith F N :=
  ⟨fun ⟨h1, h2, N, hN⟩ ↦ ⟨N, h1, h2, hN⟩, fun ⟨_, h⟩ ↦ h.inClassM⟩

end Hypotheses

/-! ### 3. A Priori Envelope Lemma -/

section EnvelopeEstimate

private lemma InClassM.intervalIntegrable_comp_halfLine {F : ℝ → ℝ → ℝ} (hF : InClassM F)
    {c : ℝ} (hc : 0 ≤ c) (hFc : ∀ T > 0, IntervalIntegrable (fun s ↦ F s c) volume 0 T)
    {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0)) (hu_nn : ∀ s ≥ 0, 0 ≤ u s)
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun s ↦ F s (u s)) volume 0 T := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · exact IntervalIntegrable.refl
  have hF0 : IntervalIntegrable (fun s ↦ F s 0) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT]
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp (hFc T hT_pos)).mono'
      ((hF.2.1 0 le_rfl).mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (hF.1 s hs.1 0 le_rfl)]
    exact hF.mono_right hs.1 le_rfl hc
  exact hF.intervalIntegrable_comp hT (hu_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hu_nn s hs.1) hF0

private lemma envelope_integrand_intervalIntegrable
    {α β b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ} {F₁ F₂ : ℝ → ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (hF₁ : InClassM F₁) (hF₂ : InClassM F₂)
    (hInt₁ : ∀ T > 0, IntervalIntegrable (fun s ↦ F₁ s |b₁|) volume 0 T)
    (hInt₂ : ∀ T > 0, IntervalIntegrable (fun s ↦ F₂ s |b₁|) volume 0 T)
    (hx : IsFractionalCaputoIVP α β b₁ b₂ f x) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable
      (fun s ↦ F₁ s |x s| + F₂ s (s ^ β * |caputoDeriv β 0 x s|)) volume 0 T := by
  have h1 : IntervalIntegrable (fun s ↦ F₁ s |x s|) volume 0 T :=
    hF₁.intervalIntegrable_comp_halfLine (abs_nonneg b₁) hInt₁
      hx.1.continuousOn_Ici.abs (fun _ _ ↦ abs_nonneg _) hT
  have hcap_cont : ContinuousOn (caputoDeriv β 0 x) (Ici 0) :=
    continuousOn_caputoDeriv_lower_of_isFractionalCaputoIVP hβ hβα hα hx
  have hu₂_cont : ContinuousOn (fun s : ℝ ↦ s ^ β * |caputoDeriv β 0 x s|) (Ici 0) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ.le).mul hcap_cont.abs
  have hu₂_nn : ∀ s ≥ 0, 0 ≤ s ^ β * |caputoDeriv β 0 x s| := fun s hs ↦
    mul_nonneg (Real.rpow_nonneg hs β) (abs_nonneg _)
  have h2 : IntervalIntegrable (fun s ↦ F₂ s (s ^ β * |caputoDeriv β 0 x s|)) volume 0 T :=
    hF₂.intervalIntegrable_comp_halfLine (abs_nonneg b₁) hInt₂ hu₂_cont hu₂_nn hT
  exact h1.add h2

/-- Continuity and nonnegativity of the a priori envelope function
$z(\tau) = C_2 \tau^\alpha + C_3 \tau^\alpha \int_0^\tau \bigl(F_1(s, |x(s)|) +
F_2(s, s^\beta |{}^C D_{0^+}^\beta x(s)|)\bigr)\,\mathrm{d}s$ on $[0, \infty)$. -/
theorem continuousOn_fractionalCaputoEnvelope
    {α β b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ} {F₁ F₂ : ℝ → ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (hF₁ : InClassM F₁) (hF₂ : InClassM F₂)
    (hInt₁ : ∀ T > 0, IntervalIntegrable (fun s ↦ F₁ s |b₁|) volume 0 T)
    (hInt₂ : ∀ T > 0, IntervalIntegrable (fun s ↦ F₂ s |b₁|) volume 0 T)
    (hx : IsFractionalCaputoIVP α β b₁ b₂ f x) :
    let C₃ := max (1 / Real.Gamma (α + 1)) (1 / Real.Gamma (α - β + 1))
    let C₂ := |b₂| * C₃
    let z : ℝ → ℝ := fun τ ↦ C₂ * τ ^ α +
      C₃ * τ ^ α * ∫ s in (0 : ℝ)..τ, (F₁ s |x s| + F₂ s (s ^ β * |caputoDeriv β 0 x s|))
    ContinuousOn z (Ici 0) ∧ ∀ τ ≥ 0, 0 ≤ z τ := by
  intro C₃ C₂ z
  have hα0 : 0 < α := hβ.trans hβα
  have hC₃_nn : 0 ≤ C₃ :=
    le_trans (div_nonneg zero_le_one (Real.Gamma_pos_of_pos (by linarith)).le) (le_max_left _ _)
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (abs_nonneg b₂) hC₃_nn
  let G : ℝ → ℝ := fun s ↦ F₁ s |x s| + F₂ s (s ^ β * |caputoDeriv β 0 x s|)
  refine ⟨continuousOn_Ici_of_forall_Icc fun b hb ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hG_int : IntegrableOn G [[0, b]] volume := by
      rw [uIcc_of_le hb.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mp
        (envelope_integrand_intervalIntegrable hβ hβα hα hF₁ hF₂ hInt₁ hInt₂ hx hb.le)
    have hI_cont : ContinuousOn (fun τ ↦ ∫ s in (0 : ℝ)..τ, G s) (Icc 0 b) := by
      rw [← uIcc_of_le hb.le]
      exact intervalIntegral.continuousOn_primitive_interval hG_int
    have hpow_cont : ContinuousOn (fun τ : ℝ ↦ τ ^ α) (Icc 0 b) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα0.le
    exact (continuousOn_const.mul hpow_cont).add
      ((continuousOn_const.mul hpow_cont).mul hI_cont)
  · have hI_nn : 0 ≤ ∫ s in (0 : ℝ)..τ, G s := by
      rw [intervalIntegral.integral_of_le hτ, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
      exact add_nonneg (hF₁.1 s hs.1 |x s| (abs_nonneg _))
        (hF₂.1 s hs.1 _ (mul_nonneg (Real.rpow_nonneg hs.1.le β) (abs_nonneg _)))
    exact add_nonneg (mul_nonneg hC₂_nn (Real.rpow_nonneg hτ α))
      (mul_nonneg (mul_nonneg hC₃_nn (Real.rpow_nonneg hτ α)) hI_nn)

private lemma riemannLiouvilleIntegral_abs_le_rpow_mul_integral
    {γ τ C₃ : ℝ} {F_rhs G : ℝ → ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ)
    (hC₃ : 1 / Real.Gamma (γ + 1) ≤ C₃)
    (hF_le : ∀ s ∈ Ioo 0 τ, |F_rhs s| ≤ G s)
    (hG_int : IntervalIntegrable G volume 0 τ) :
    |riemannLiouvilleIntegral (γ + 1) 0 F_rhs τ| ≤
      C₃ * τ ^ γ * ∫ s in (0 : ℝ)..τ, G s := by
  have hGγ : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hdom : IntegrableOn (fun s : ℝ ↦ C₃ * τ ^ γ * G s) (Ioo 0 τ) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).mp hG_int).const_mul _
  rw [riemannLiouvilleIntegral_def, ← Real.norm_eq_abs]
  calc ‖∫ s in Ioo 0 τ, ((τ - s) ^ ((γ + 1) - 1) / Real.Gamma (γ + 1)) • F_rhs s‖
      ≤ ∫ s in Ioo 0 τ, C₃ * τ ^ γ * G s := by
        refine norm_integral_le_of_norm_le hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hτs_pos : 0 < τ - s := sub_pos.mpr hs.2
        have hpow_le : (τ - s) ^ γ ≤ τ ^ γ :=
          Real.rpow_le_rpow hτs_pos.le (sub_le_self τ hs.1.le) hγ.le
        rw [add_sub_cancel_right, smul_eq_mul, norm_mul, norm_div,
          Real.norm_of_nonneg (Real.rpow_nonneg hτs_pos.le _), Real.norm_of_nonneg hGγ.le,
          Real.norm_eq_abs, div_eq_mul_inv, mul_comm ((τ - s) ^ γ), ← one_div]
        have hcoeff : (1 / Real.Gamma (γ + 1)) * (τ - s) ^ γ ≤ C₃ * τ ^ γ :=
          mul_le_mul hC₃ hpow_le (Real.rpow_nonneg hτs_pos.le _)
            (le_trans (div_nonneg zero_le_one hGγ.le) hC₃)
        exact mul_le_mul hcoeff (hF_le s hs) (abs_nonneg _)
          (mul_nonneg (le_trans (div_nonneg zero_le_one hGγ.le) hC₃) (Real.rpow_nonneg hτ.le _))
    _ = C₃ * τ ^ γ * ∫ s in (0 : ℝ)..τ, G s := by
        rw [integral_const_mul, intervalIntegral.integral_of_le hτ.le,
          integral_Ioc_eq_integral_Ioo]

/-- A priori envelope estimate for solutions of `IsFractionalCaputoIVP`: under `(C4)` and
local interval integrability of $s \mapsto F_i(s, |b_1|)$, for every $\tau > 0$,
$\max\bigl\{|x(\tau)|, \tau^\beta |{}^C D_{0^+}^\beta x(\tau)|\bigr\} \le |b_1| + z(\tau)$. -/
theorem fractionalCaputoIVP_max_le
    {α β b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ} {F₁ F₂ : ℝ → ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (hF₁ : InClassM F₁) (hF₂ : InClassM F₂)
    (hC4 : ∀ τ > 0, ∀ u v : ℝ, |f τ u v| ≤ F₁ τ |u| + F₂ τ (τ ^ β * |v|))
    (hInt₁ : ∀ T > 0, IntervalIntegrable (fun s ↦ F₁ s |b₁|) volume 0 T)
    (hInt₂ : ∀ T > 0, IntervalIntegrable (fun s ↦ F₂ s |b₁|) volume 0 T)
    (hx : IsFractionalCaputoIVP α β b₁ b₂ f x) :
    let C₃ := max (1 / Real.Gamma (α + 1)) (1 / Real.Gamma (α - β + 1))
    let C₂ := |b₂| * C₃
    let z : ℝ → ℝ := fun τ ↦ C₂ * τ ^ α +
      C₃ * τ ^ α * ∫ s in (0 : ℝ)..τ, (F₁ s |x s| + F₂ s (s ^ β * |caputoDeriv β 0 x s|))
    ∀ τ > 0, max |x τ| (τ ^ β * |caputoDeriv β 0 x τ|) ≤ |b₁| + z τ := by
  intro C₃ C₂ z τ hτ
  have hα0 : 0 < α := hβ.trans hβα
  have hαβ : 0 < α - β := sub_pos.mpr hβα
  have hGα : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGαβ : 0 < Real.Gamma (α - β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hC₃_1 : 1 / Real.Gamma (α + 1) ≤ C₃ := le_max_left _ _
  have hC₃_2 : 1 / Real.Gamma (α - β + 1) ≤ C₃ := le_max_right _ _
  let F_rhs : ℝ → ℝ := fun s ↦ f s (x s) (caputoDeriv β 0 x s)
  let G : ℝ → ℝ := fun s ↦ F₁ s |x s| + F₂ s (s ^ β * |caputoDeriv β 0 x s|)
  have hF_le : ∀ s ∈ Ioo 0 τ, |F_rhs s| ≤ G s := fun s hs ↦
    hC4 s hs.1 (x s) (caputoDeriv β 0 x s)
  have hG_int : IntervalIntegrable G volume 0 τ :=
    envelope_integrand_intervalIntegrable hβ hβα hα hF₁ hF₂ hInt₁ hInt₂ hx hτ.le
  have hrl₁ : |riemannLiouvilleIntegral (α + 1) 0 F_rhs τ| ≤
      C₃ * τ ^ α * ∫ s in (0 : ℝ)..τ, G s :=
    riemannLiouvilleIntegral_abs_le_rpow_mul_integral hα0 hτ hC₃_1 hF_le hG_int
  have hrl₂ : |riemannLiouvilleIntegral (α - β + 1) 0 F_rhs τ| ≤
      C₃ * τ ^ (α - β) * ∫ s in (0 : ℝ)..τ, G s :=
    riemannLiouvilleIntegral_abs_le_rpow_mul_integral hαβ hτ hC₃_2 hF_le hG_int
  have hx_bd : |x τ| ≤ |b₁| + z τ := by
    rw [isFractionalCaputoIVP_x_eq hβ hβα hα hx hτ.le]
    have htri : |b₁ + (b₂ / Real.Gamma (α + 1)) * τ ^ α +
          riemannLiouvilleIntegral (α + 1) 0 F_rhs τ| ≤
        |b₁| + |(b₂ / Real.Gamma (α + 1)) * τ ^ α| +
          |riemannLiouvilleIntegral (α + 1) 0 F_rhs τ| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hb₂_bd : |(b₂ / Real.Gamma (α + 1)) * τ ^ α| ≤ C₂ * τ ^ α := by
      rw [abs_mul, abs_div, abs_of_pos hGα, abs_of_pos (Real.rpow_pos_of_pos hτ α),
        div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hC₃_1 (abs_nonneg b₂)) (Real.rpow_nonneg hτ.le α)
    dsimp only [z]
    linarith
  have hcap_bd : τ ^ β * |caputoDeriv β 0 x τ| ≤ |b₁| + z τ := by
    rw [isFractionalCaputoIVP_caputoDeriv_lower_eq hβ hβα hα hx hτ]
    have htri : |((b₂ / Real.Gamma (α - β + 1)) * τ ^ (α - β) +
          riemannLiouvilleIntegral (α - β + 1) 0 F_rhs τ)| ≤
        |(b₂ / Real.Gamma (α - β + 1)) * τ ^ (α - β)| +
          |riemannLiouvilleIntegral (α - β + 1) 0 F_rhs τ| :=
      abs_add_le _ _
    have hτβ_pos : 0 < τ ^ β := Real.rpow_pos_of_pos hτ β
    have hpow_mul : τ ^ β * τ ^ (α - β) = τ ^ α := by
      rw [← Real.rpow_add hτ, add_sub_cancel]
    have hb₂_bd : τ ^ β * |(b₂ / Real.Gamma (α - β + 1)) * τ ^ (α - β)| ≤ C₂ * τ ^ α := by
      rw [abs_mul, abs_div, abs_of_pos hGαβ, abs_of_pos (Real.rpow_pos_of_pos hτ (α - β)),
        div_eq_mul_inv, ← one_div]
      calc τ ^ β * (|b₂| * (1 / Real.Gamma (α - β + 1)) * τ ^ (α - β))
          = |b₂| * (1 / Real.Gamma (α - β + 1)) * (τ ^ β * τ ^ (α - β)) := by ring
        _ = |b₂| * (1 / Real.Gamma (α - β + 1)) * τ ^ α := by rw [hpow_mul]
        _ ≤ C₂ * τ ^ α := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hC₃_2 (abs_nonneg b₂)) (Real.rpow_nonneg hτ.le α)
    have hrl_bd : τ ^ β * |riemannLiouvilleIntegral (α - β + 1) 0 F_rhs τ| ≤
        C₃ * τ ^ α * ∫ s in (0 : ℝ)..τ, G s := by
      calc τ ^ β * |riemannLiouvilleIntegral (α - β + 1) 0 F_rhs τ|
          ≤ τ ^ β * (C₃ * τ ^ (α - β) * ∫ s in (0 : ℝ)..τ, G s) :=
            mul_le_mul_of_nonneg_left hrl₂ hτβ_pos.le
        _ = C₃ * (τ ^ β * τ ^ (α - β)) * ∫ s in (0 : ℝ)..τ, G s := by ring
        _ = C₃ * τ ^ α * ∫ s in (0 : ℝ)..τ, G s := by rw [hpow_mul]
    have hmul := mul_le_mul_of_nonneg_left htri hτβ_pos.le
    rw [mul_add] at hmul
    have hb1_nn : 0 ≤ |b₁| := abs_nonneg b₁
    dsimp only [z]
    linarith
  exact max_le hx_bd hcap_bd

/-- Upper-endpoint envelope estimate: replacing $s^\beta$ by $\tau^\beta$ inside the second
integrand of `fractionalCaputoIVP_max_le` yields a pointwise larger envelope
$z_{\mathrm{top}}(\tau)$ satisfying
$\max\bigl\{|x(\tau)|, \tau^\beta |{}^C D_{0^+}^\beta x(\tau)|\bigr\} \le |b_1| +
z_{\mathrm{top}}(\tau)$ for all $\tau > 0$. -/
theorem fractionalCaputoIVP_max_le_rpow_top
    {α β b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ} {F₁ F₂ : ℝ → ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (hF₁ : InClassM F₁) (hF₂ : InClassM F₂)
    (hC4 : ∀ τ > 0, ∀ u v : ℝ, |f τ u v| ≤ F₁ τ |u| + F₂ τ (τ ^ β * |v|))
    (hInt₁ : ∀ T > 0, IntervalIntegrable (fun s ↦ F₁ s |b₁|) volume 0 T)
    (hInt₂ : ∀ T > 0, IntervalIntegrable (fun s ↦ F₂ s |b₁|) volume 0 T)
    (hx : IsFractionalCaputoIVP α β b₁ b₂ f x) :
    let C₃ := max (1 / Real.Gamma (α + 1)) (1 / Real.Gamma (α - β + 1))
    let C₂ := |b₂| * C₃
    let z : ℝ → ℝ := fun τ ↦ C₂ * τ ^ α +
      C₃ * τ ^ α * ∫ s in (0 : ℝ)..τ, (F₁ s |x s| + F₂ s (τ ^ β * |caputoDeriv β 0 x s|))
    ∀ τ > 0, max |x τ| (τ ^ β * |caputoDeriv β 0 x τ|) ≤ |b₁| + z τ := by
  intro C₃ C₂ z τ hτ
  have hα0 : 0 < α := hβ.trans hβα
  have hmain := fractionalCaputoIVP_max_le hβ hβα hα hF₁ hF₂ hC4 hInt₁ hInt₂ hx τ hτ
  have hint_lo :
      IntervalIntegrable (fun s ↦ F₁ s |x s| + F₂ s (s ^ β * |caputoDeriv β 0 x s|))
        volume 0 τ :=
    envelope_integrand_intervalIntegrable hβ hβα hα hF₁ hF₂ hInt₁ hInt₂ hx hτ.le
  have h1 : IntervalIntegrable (fun s ↦ F₁ s |x s|) volume 0 τ :=
    hF₁.intervalIntegrable_comp_halfLine (abs_nonneg b₁) hInt₁
      hx.1.continuousOn_Ici.abs (fun _ _ ↦ abs_nonneg _) hτ.le
  have hcap_cont : ContinuousOn (caputoDeriv β 0 x) (Ici 0) :=
    continuousOn_caputoDeriv_lower_of_isFractionalCaputoIVP hβ hβα hα hx
  have h2 : IntervalIntegrable (fun s ↦ F₂ s (τ ^ β * |caputoDeriv β 0 x s|)) volume 0 τ :=
    hF₂.intervalIntegrable_comp_halfLine (abs_nonneg b₁) hInt₂
      (continuousOn_const.mul hcap_cont.abs)
      (fun s _ ↦ mul_nonneg (Real.rpow_nonneg hτ.le β) (abs_nonneg _)) hτ.le
  have hint_mono :
      (∫ s in (0 : ℝ)..τ, (F₁ s |x s| + F₂ s (s ^ β * |caputoDeriv β 0 x s|))) ≤
        ∫ s in (0 : ℝ)..τ, (F₁ s |x s| + F₂ s (τ ^ β * |caputoDeriv β 0 x s|)) := by
    rw [intervalIntegral.integral_of_le hτ.le, intervalIntegral.integral_of_le hτ.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).mp hint_lo)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).mp (h1.add h2))
      measurableSet_Ioo fun s hs ↦ ?_
    have hs_rpow : s ^ β ≤ τ ^ β := Real.rpow_le_rpow hs.1.le hs.2.le hβ.le
    have harg : s ^ β * |caputoDeriv β 0 x s| ≤ τ ^ β * |caputoDeriv β 0 x s| :=
      mul_le_mul_of_nonneg_right hs_rpow (abs_nonneg _)
    exact add_le_add le_rfl (hF₂.mono_right hs.1
      (mul_nonneg (Real.rpow_nonneg hs.1.le β) (abs_nonneg _)) harg)
  have hC₃_nn : 0 ≤ C₃ :=
    le_trans (div_nonneg zero_le_one (Real.Gamma_pos_of_pos (by linarith)).le) (le_max_left _ _)
  have hcoeff_nn : 0 ≤ C₃ * τ ^ α := mul_nonneg hC₃_nn (Real.rpow_nonneg hτ.le α)
  dsimp only [z]
  exact hmain.trans (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hint_mono hcoeff_nn)))

end EnvelopeEstimate

/-! ### 4. Main Asymptotic Theorem -/

section MainAsymptoticTheorem

private lemma envelope_rpow_growth_bound
    {α β b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    {F₁ F₂ : ℝ → ℝ → ℝ} {N₁ N₂ : ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (hF₁ : InClassMWith F₁ N₁) (hF₂ : InClassMWith F₂ N₂)
    (hC4 : ∀ τ > 0, ∀ u v : ℝ, |f τ u v| ≤ F₁ τ |u| + F₂ τ (τ ^ β * |v|))
    (hN₁ : IntegrableOn (fun s ↦ s ^ α * N₁ s) (Ioi 0))
    (hN₂ : IntegrableOn (fun s ↦ s ^ α * N₂ s) (Ioi 0))
    (hInt₁ : IntegrableOn (fun s ↦ F₁ s |b₁|) (Ioi 0))
    (hInt₂ : IntegrableOn (fun s ↦ F₂ s |b₁|) (Ioi 0))
    (hx : IsFractionalCaputoIVP α β b₁ b₂ f x) :
    let C₃ := max (1 / Real.Gamma (α + 1)) (1 / Real.Gamma (α - β + 1))
    let C₂ := |b₂| * C₃
    let z : ℝ → ℝ := fun τ ↦ C₂ * τ ^ α +
      C₃ * τ ^ α * ∫ s in (0 : ℝ)..τ, (F₁ s |x s| + F₂ s (s ^ β * |caputoDeriv β 0 x s|))
    ∃ C ≥ 0, ∀ τ > 0, z τ ≤ C * τ ^ α := by
  intro C₃ C₂ z
  have hα0 : 0 < α := hβ.trans hβα
  have hF₁_ii : ∀ T > 0, IntervalIntegrable (fun s ↦ F₁ s |b₁|) volume 0 T := fun T hT ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
      (hInt₁.mono_set Ioo_subset_Ioi_self)
  have hF₂_ii : ∀ T > 0, IntervalIntegrable (fun s ↦ F₂ s |b₁|) volume 0 T := fun T hT ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
      (hInt₂.mono_set Ioo_subset_Ioi_self)
  obtain ⟨_, hz_nn⟩ := continuousOn_fractionalCaputoEnvelope
    hβ hβα hα hF₁.inClassM hF₂.inClassM hF₁_ii hF₂_ii hx
  have hmax := fractionalCaputoIVP_max_le
    hβ hβα hα hF₁.inClassM hF₂.inClassM hC4 hF₁_ii hF₂_ii hx
  have hC₃_nn : 0 ≤ C₃ :=
    le_trans (div_nonneg zero_le_one (Real.Gamma_pos_of_pos (by linarith)).le) (le_max_left _ _)
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (abs_nonneg b₂) hC₃_nn
  let G : ℝ → ℝ := fun s ↦ F₁ s |x s| + F₂ s (s ^ β * |caputoDeriv β 0 x s|)
  let U : ℝ → ℝ := fun t ↦ C₂ + C₃ * ∫ s in (0 : ℝ)..t, G s
  let α_fn : ℝ → ℝ := fun t ↦ C₂ + C₃ * ∫ s in (0 : ℝ)..t, (F₁ s |b₁| + F₂ s |b₁|)
  let β_fn : ℝ → ℝ := fun s ↦ C₃ * s ^ α * (N₁ s + N₂ s)
  have hN_nn : ∀ {F : ℝ → ℝ → ℝ} {N : ℝ → ℝ}, InClassMWith F N → ∀ s ≥ 0, 0 ≤ N s := by
    intro F N hF s hs
    have hpos : ∀ t > 0, 0 ≤ N t := fun t ht ↦ by
      have h01 := hF.2.2.2 t ht 0 1 le_rfl zero_le_one
      rw [sub_zero, mul_one] at h01
      linarith [h01.1, h01.2]
    rcases hs.eq_or_lt with rfl | ht
    · exact ge_of_tendsto ((hF.2.2.1 0 self_mem_Ici).mono Ioi_subset_Ici_self)
        (eventually_nhdsWithin_of_forall hpos)
    · exact hpos s ht
  have hN₁_nn : ∀ s ≥ 0, 0 ≤ N₁ s := hN_nn hF₁
  have hN₂_nn : ∀ s ≥ 0, 0 ≤ N₂ s := hN_nn hF₂
  have hU_gron : ∀ τ > 0, U τ ≤ α_fn τ * Real.exp (∫ s in (0 : ℝ)..τ, β_fn s) := by
    intro τ hτ
    have hG_int : IntervalIntegrable G volume 0 τ :=
      envelope_integrand_intervalIntegrable
        hβ hβα hα hF₁.inClassM hF₂.inClassM hF₁_ii hF₂_ii hx hτ.le
    have hFb_int : IntervalIntegrable (fun s ↦ F₁ s |b₁| + F₂ s |b₁|) volume 0 τ :=
      (hF₁_ii τ hτ).add (hF₂_ii τ hτ)
    have hU_cont : ContinuousOn U (Icc 0 τ) := by
      have hG_icc : IntegrableOn G [[0, τ]] volume := by
        rw [uIcc_of_le hτ.le]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.le).mp hG_int
      rw [← uIcc_of_le hτ.le]
      exact continuousOn_const.add
        (continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval hG_icc))
    have hα_cont : ContinuousOn α_fn (Icc 0 τ) := by
      have hFb_icc : IntegrableOn (fun s ↦ F₁ s |b₁| + F₂ s |b₁|) [[0, τ]] volume := by
        rw [uIcc_of_le hτ.le]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.le).mp hFb_int
      rw [← uIcc_of_le hτ.le]
      exact continuousOn_const.add
        (continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval hFb_icc))
    have hα_mono : MonotoneOn α_fn (Icc 0 τ) := by
      intro t₁ ht₁ t₂ ht₂ ht12
      have hsub : uIcc t₁ t₂ ⊆ uIcc 0 τ := by
        rw [uIcc_of_le ht12, uIcc_of_le hτ.le]
        exact Icc_subset_Icc ht₁.1 ht₂.2
      have hint_nn : 0 ≤ ∫ s in t₁..t₂, (F₁ s |b₁| + F₂ s |b₁|) := by
        rw [intervalIntegral.integral_of_le ht12, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
        have hs_pos : 0 < s := ht₁.1.trans_lt hs.1
        exact add_nonneg (hF₁.1 s hs_pos |b₁| (abs_nonneg _))
          (hF₂.1 s hs_pos |b₁| (abs_nonneg _))
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hFb_int.mono_set (by
          rw [uIcc_of_le ht₁.1, uIcc_of_le hτ.le]
          exact Icc_subset_Icc_right ht₁.2))
        (hFb_int.mono_set hsub)
      dsimp only [α_fn]
      nlinarith
    have hβ_cont : ContinuousOn β_fn (Icc 0 τ) :=
      (continuousOn_const.mul ((continuousOn_id (s := Icc 0 τ)).rpow_const
        fun _ _ ↦ Or.inr hα0.le)).mul
        ((hF₁.2.2.1.mono Icc_subset_Ici_self).add (hF₂.2.2.1.mono Icc_subset_Ici_self))
    have hβ_nn : ∀ s ∈ Icc 0 τ, 0 ≤ β_fn s := fun s hs ↦
      mul_nonneg (mul_nonneg hC₃_nn (Real.rpow_nonneg hs.1 α))
        (add_nonneg (hN₁_nn s hs.1) (hN₂_nn s hs.1))
    have hle : ∀ t ∈ Icc 0 τ, U t ≤ α_fn t + ∫ s in (0 : ℝ)..t, β_fn s * U s := by
      intro t ht
      have hsub : uIcc 0 t ⊆ uIcc 0 τ := by
        rw [uIcc_of_le ht.1, uIcc_of_le hτ.le]
        exact Icc_subset_Icc_right ht.2
      have hG_t : IntervalIntegrable G volume 0 t := hG_int.mono_set hsub
      have hFb_t : IntervalIntegrable (fun s ↦ F₁ s |b₁| + F₂ s |b₁|) volume 0 t :=
        hFb_int.mono_set hsub
      have hβU_t : IntervalIntegrable (fun s ↦ s ^ α * (N₁ s + N₂ s) * U s) volume 0 t := by
        have hcont : ContinuousOn (fun s ↦ s ^ α * (N₁ s + N₂ s) * U s) (Icc 0 t) :=
          (((continuousOn_id (s := Icc 0 t)).rpow_const fun _ _ ↦ Or.inr hα0.le).mul
            ((hF₁.2.2.1.mono Icc_subset_Ici_self).add
              (hF₂.2.2.1.mono Icc_subset_Ici_self))).mul
            (hU_cont.mono (Icc_subset_Icc_right ht.2))
        exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1]; exact hcont)
      have hint_mono : (∫ s in (0 : ℝ)..t, G s) ≤
          ∫ s in (0 : ℝ)..t, ((F₁ s |b₁| + F₂ s |b₁|) + s ^ α * (N₁ s + N₂ s) * U s) := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_mono_on
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp hG_t)
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp (hFb_t.add hβU_t))
          measurableSet_Ioo fun s hs ↦ ?_
        have hs_pos : 0 < s := hs.1
        have hz_eq : z s = s ^ α * U s := by
          dsimp only [z, U]
          ring
        have hzs_nn : 0 ≤ s ^ α * U s := hz_eq ▸ hz_nn s hs_pos.le
        have hmax_s := hmax s hs_pos
        have hx_le : |x s| ≤ |b₁| + s ^ α * U s := hz_eq ▸ (le_max_left _ _).trans hmax_s
        have hcap_le : s ^ β * |caputoDeriv β 0 x s| ≤ |b₁| + s ^ α * U s :=
          hz_eq ▸ (le_max_right _ _).trans hmax_s
        have hF₁_m : F₁ s |x s| ≤ F₁ s (|b₁| + s ^ α * U s) :=
          hF₁.inClassM.mono_right hs_pos (abs_nonneg _) hx_le
        have hF₂_m : F₂ s (s ^ β * |caputoDeriv β 0 x s|) ≤ F₂ s (|b₁| + s ^ α * U s) :=
          hF₂.inClassM.mono_right hs_pos
            (mul_nonneg (Real.rpow_nonneg hs_pos.le β) (abs_nonneg _)) hcap_le
        have hF₁_l := (hF₁.2.2.2 s hs_pos |b₁| (|b₁| + s ^ α * U s)
          (abs_nonneg _) (le_add_of_nonneg_right hzs_nn)).2
        have hF₂_l := (hF₂.2.2.2 s hs_pos |b₁| (|b₁| + s ^ α * U s)
          (abs_nonneg _) (le_add_of_nonneg_right hzs_nn)).2
        rw [add_sub_cancel_left] at hF₁_l hF₂_l
        dsimp only [G]
        linarith
      rw [intervalIntegral.integral_add hFb_t hβU_t] at hint_mono
      have hcongr : (∫ s in (0 : ℝ)..t, β_fn s * U s) =
          C₃ * ∫ s in (0 : ℝ)..t, s ^ α * (N₁ s + N₂ s) * U s := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [β_fn]; ring
      rw [hcongr]
      dsimp only [U, α_fn]
      nlinarith
    exact ODE.le_mul_exp_integral_of_le_add_integral_mul
      hU_cont hα_cont hα_mono hβ_cont hβ_nn hle τ ⟨hτ.le, le_rfl⟩
  let I_F : ℝ := ∫ s in Ioi 0, (F₁ s |b₁| + F₂ s |b₁|)
  let I_N : ℝ := ∫ s in Ioi 0, s ^ α * (N₁ s + N₂ s)
  have hF_sum_int : IntegrableOn (fun s ↦ F₁ s |b₁| + F₂ s |b₁|) (Ioi 0) :=
    hInt₁.add hInt₂
  have hN_sum_int : IntegrableOn (fun s ↦ s ^ α * (N₁ s + N₂ s)) (Ioi 0) := by
    refine (hN₁.add hN₂).congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.add_apply]
    ring
  have hIF_nn : 0 ≤ I_F := setIntegral_nonneg measurableSet_Ioi fun s hs ↦
    add_nonneg (hF₁.1 s hs |b₁| (abs_nonneg _)) (hF₂.1 s hs |b₁| (abs_nonneg _))
  let C : ℝ := (C₂ + C₃ * I_F) * Real.exp (C₃ * I_N)
  have hC_nn : 0 ≤ C := mul_nonneg (add_nonneg hC₂_nn (mul_nonneg hC₃_nn hIF_nn))
    (Real.exp_pos _).le
  refine ⟨C, hC_nn, fun τ hτ ↦ ?_⟩
  have hIF_le : (∫ s in (0 : ℝ)..τ, (F₁ s |b₁| + F₂ s |b₁|)) ≤ I_F := by
    rw [intervalIntegral.integral_of_le hτ.le]
    exact setIntegral_mono_set hF_sum_int (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      add_nonneg (hF₁.1 s hs |b₁| (abs_nonneg _)) (hF₂.1 s hs |b₁| (abs_nonneg _)))
      Ioc_subset_Ioi_self.eventuallySubset
  have hIN_le : (∫ s in (0 : ℝ)..τ, s ^ α * (N₁ s + N₂ s)) ≤ I_N := by
    rw [intervalIntegral.integral_of_le hτ.le]
    exact setIntegral_mono_set hN_sum_int (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      mul_nonneg (Real.rpow_nonneg hs.le α) (add_nonneg (hN₁_nn s hs.le) (hN₂_nn s hs.le)))
      Ioc_subset_Ioi_self.eventuallySubset
  have hβ_int : (∫ s in (0 : ℝ)..τ, β_fn s) =
      C₃ * ∫ s in (0 : ℝ)..τ, s ^ α * (N₁ s + N₂ s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [β_fn]; ring
  have hα_τ_nn : 0 ≤ α_fn τ := by
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..τ, (F₁ s |b₁| + F₂ s |b₁|) := by
      rw [intervalIntegral.integral_of_le hτ.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        add_nonneg (hF₁.1 s hs.1 |b₁| (abs_nonneg _)) (hF₂.1 s hs.1 |b₁| (abs_nonneg _))
    exact add_nonneg hC₂_nn (mul_nonneg hC₃_nn hint_nn)
  have hU_le : U τ ≤ C := by
    refine (hU_gron τ hτ).trans ?_
    rw [hβ_int]
    exact mul_le_mul (add_le_add_right (mul_le_mul_of_nonneg_left hIF_le hC₃_nn) C₂)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hIN_le hC₃_nn))
      (Real.exp_pos _).le (add_nonneg hC₂_nn (mul_nonneg hC₃_nn hIF_nn))
  have hz_eq : z τ = τ ^ α * U τ := by
    dsimp only [z, U]
    ring
  rw [hz_eq, mul_comm C]
  exact mul_le_mul_of_nonneg_left hU_le (Real.rpow_nonneg hτ.le α)

/-- Main asymptotic theorem with explicit limit value: under `(C4)` with explicit continuous
Lipschitz weights $N_1, N_2$ satisfying $\int_0^\infty s^\alpha N_i(s)\,\mathrm{d}s < \infty$ and
$\int_0^\infty F_i(s, |b_1|)\,\mathrm{d}s < \infty$, every solution $x$ of
`IsFractionalCaputoIVP α β b₁ b₂ f x` satisfies
$\lim_{\tau \to \infty} \frac{x(\tau)}{\tau^\alpha} =
\frac{b_2 + \int_{(0, \infty)} f(s, x(s), {}^C D_{0^+}^\beta x(s))\,\mathrm{d}s}{\Gamma(1 +
\alpha)}$. -/
theorem tendsto_div_rpow_of_fractionalCaputoIVP_eq
    {α β b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    {F₁ F₂ : ℝ → ℝ → ℝ} {N₁ N₂ : ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (hF₁ : InClassMWith F₁ N₁) (hF₂ : InClassMWith F₂ N₂)
    (hC4 : ∀ τ > 0, ∀ u v : ℝ, |f τ u v| ≤ F₁ τ |u| + F₂ τ (τ ^ β * |v|))
    (hN₁ : IntegrableOn (fun s ↦ s ^ α * N₁ s) (Ioi 0))
    (hN₂ : IntegrableOn (fun s ↦ s ^ α * N₂ s) (Ioi 0))
    (hInt₁ : IntegrableOn (fun s ↦ F₁ s |b₁|) (Ioi 0))
    (hInt₂ : IntegrableOn (fun s ↦ F₂ s |b₁|) (Ioi 0))
    (hx : IsFractionalCaputoIVP α β b₁ b₂ f x) :
    Tendsto (fun τ : ℝ ↦ x τ / τ ^ α) atTop
      (𝓝 ((b₂ + ∫ s in Ioi 0, f s (x s) (caputoDeriv β 0 x s)) / Real.Gamma (1 + α))) := by
  have hα0 : 0 < α := hβ.trans hβα
  have hF₁_ii : ∀ T > 0, IntervalIntegrable (fun s ↦ F₁ s |b₁|) volume 0 T := fun T hT ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
      (hInt₁.mono_set Ioo_subset_Ioi_self)
  have hF₂_ii : ∀ T > 0, IntervalIntegrable (fun s ↦ F₂ s |b₁|) volume 0 T := fun T hT ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
      (hInt₂.mono_set Ioo_subset_Ioi_self)
  obtain ⟨C, hC_nn, hz_bd⟩ := envelope_rpow_growth_bound
    hβ hβα hα hF₁ hF₂ hC4 hN₁ hN₂ hInt₁ hInt₂ hx
  have hmax := fractionalCaputoIVP_max_le
    hβ hβα hα hF₁.inClassM hF₂.inClassM hC4 hF₁_ii hF₂_ii hx
  let F_rhs : ℝ → ℝ := fun s ↦ f s (x s) (caputoDeriv β 0 x s)
  have hF_meas : AEStronglyMeasurable F_rhs (volume.restrict (Ioi 0)) := by
    have hF_cont : ContinuousOn F_rhs (Ioi 0) := by
      intro s hs
      have hb : 0 < s + 1 := by linarith [mem_Ioi.mp hs]
      let g : ℝ → ℝ := Function.update (caputoDeriv α 0 x) 0 b₂
      have hg'_cont : ContinuousOn (deriv g) (Ioc 0 (s + 1)) :=
        (memWeightedContDiffOn_one_iff.mp (hx.2.1 (s + 1) hb)).2.2.continuousOn_Ioc
      have hF_ioc : ContinuousOn F_rhs (Ioc 0 (s + 1)) :=
        hg'_cont.congr fun t ht ↦ (deriv_update_caputoDeriv_eq hx.2.2.1 ht.1).symm
      have hnhds : Ioc 0 (s + 1) ∈ 𝓝[Ioi 0] s :=
        mem_nhdsWithin_of_mem_nhds
          (mem_of_superset (isOpen_Ioo.mem_nhds ⟨hs, by linarith⟩) Ioo_subset_Ioc_self)
      exact (hF_ioc s ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin hnhds
    exact hF_cont.aestronglyMeasurable measurableSet_Ioi
  have hF_dom : IntegrableOn
      (fun s : ℝ ↦ (F₁ s |b₁| + F₂ s |b₁|) + C * (s ^ α * N₁ s + s ^ α * N₂ s)) (Ioi 0) :=
    (hInt₁.add hInt₂).add ((hN₁.add hN₂).const_mul C)
  have hF_int : IntegrableOn F_rhs (Ioi 0) := by
    refine hF_dom.mono' hF_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hmax_s := (hmax s hs).trans (add_le_add_right (hz_bd s hs) |b₁|)
    have hx_le : |x s| ≤ |b₁| + C * s ^ α := (le_max_left _ _).trans hmax_s
    have hcap_le : s ^ β * |caputoDeriv β 0 x s| ≤ |b₁| + C * s ^ α :=
      (le_max_right _ _).trans hmax_s
    have hCs_nn : 0 ≤ C * s ^ α := mul_nonneg hC_nn (Real.rpow_nonneg hs.le α)
    have hF₁_m : F₁ s |x s| ≤ F₁ s (|b₁| + C * s ^ α) :=
      hF₁.inClassM.mono_right hs (abs_nonneg _) hx_le
    have hF₂_m : F₂ s (s ^ β * |caputoDeriv β 0 x s|) ≤ F₂ s (|b₁| + C * s ^ α) :=
      hF₂.inClassM.mono_right hs (mul_nonneg (Real.rpow_nonneg hs.le β) (abs_nonneg _)) hcap_le
    have hF₁_l := (hF₁.2.2.2 s hs |b₁| (|b₁| + C * s ^ α)
      (abs_nonneg _) (le_add_of_nonneg_right hCs_nn)).2
    have hF₂_l := (hF₂.2.2.2 s hs |b₁| (|b₁| + C * s ^ α)
      (abs_nonneg _) (le_add_of_nonneg_right hCs_nn)).2
    rw [add_sub_cancel_left] at hF₁_l hF₂_l
    rw [Real.norm_eq_abs]
    calc |F_rhs s|
        ≤ F₁ s |x s| + F₂ s (s ^ β * |caputoDeriv β 0 x s|) :=
          hC4 s hs (x s) (caputoDeriv β 0 x s)
      _ ≤ F₁ s (|b₁| + C * s ^ α) + F₂ s (|b₁| + C * s ^ α) := add_le_add hF₁_m hF₂_m
      _ ≤ (F₁ s |b₁| + N₁ s * (C * s ^ α)) + (F₂ s |b₁| + N₂ s * (C * s ^ α)) :=
          add_le_add (by linarith) (by linarith)
      _ = (F₁ s |b₁| + F₂ s |b₁|) + C * (s ^ α * N₁ s + s ^ α * N₂ s) := by ring
  have hlim_b1 : Tendsto (fun τ : ℝ ↦ b₁ / τ ^ α) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hα0)
  have hlim_rl : Tendsto (fun τ : ℝ ↦ riemannLiouvilleIntegral (α + 1) 0 F_rhs τ / τ ^ α)
      atTop (𝓝 ((∫ s in Ioi 0, F_rhs s) / Real.Gamma (α + 1))) :=
    tendsto_rlIntegral_add_one_div_rpow hα0 hF_int
  have hsum : Tendsto
      (fun τ : ℝ ↦ b₁ / τ ^ α + b₂ / Real.Gamma (α + 1) +
        riemannLiouvilleIntegral (α + 1) 0 F_rhs τ / τ ^ α)
      atTop (𝓝 (0 + b₂ / Real.Gamma (α + 1) + (∫ s in Ioi 0, F_rhs s) / Real.Gamma (α + 1))) :=
    (hlim_b1.add tendsto_const_nhds).add hlim_rl
  have hlim_eq : 0 + b₂ / Real.Gamma (α + 1) + (∫ s in Ioi 0, F_rhs s) / Real.Gamma (α + 1) =
      (b₂ + ∫ s in Ioi 0, F_rhs s) / Real.Gamma (1 + α) := by
    rw [add_comm 1 α]
    ring
  rw [hlim_eq] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  have hτ_pow : τ ^ α ≠ 0 := (Real.rpow_pos_of_pos hτ α).ne'
  have hGα : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [isFractionalCaputoIVP_x_eq hβ hβα hα hx hτ.le]
  dsimp only [F_rhs]
  field_simp [hτ_pow, hGα]

/-- Main asymptotic theorem: under `(C4)` with explicit continuous Lipschitz weights
$N_1, N_2$ satisfying $\int_0^\infty s^\alpha N_i(s)\,\mathrm{d}s < \infty$ and
$\int_0^\infty F_i(s, |b_1|)\,\mathrm{d}s < \infty$, every solution $x$ of
`IsFractionalCaputoIVP α β b₁ b₂ f x` satisfies $\lim_{\tau \to \infty} x(\tau) / \tau^\alpha
= a$ for some $a \in \mathbb{R}$. -/
theorem tendsto_div_rpow_of_fractionalCaputoIVP
    {α β b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    {F₁ F₂ : ℝ → ℝ → ℝ} {N₁ N₂ : ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (hF₁ : InClassMWith F₁ N₁) (hF₂ : InClassMWith F₂ N₂)
    (hC4 : ∀ τ > 0, ∀ u v : ℝ, |f τ u v| ≤ F₁ τ |u| + F₂ τ (τ ^ β * |v|))
    (hN₁ : IntegrableOn (fun s ↦ s ^ α * N₁ s) (Ioi 0))
    (hN₂ : IntegrableOn (fun s ↦ s ^ α * N₂ s) (Ioi 0))
    (hInt₁ : IntegrableOn (fun s ↦ F₁ s |b₁|) (Ioi 0))
    (hInt₂ : IntegrableOn (fun s ↦ F₂ s |b₁|) (Ioi 0))
    (hx : IsFractionalCaputoIVP α β b₁ b₂ f x) :
    ∃ a : ℝ, Tendsto (fun τ : ℝ ↦ x τ / τ ^ α) atTop (𝓝 a) :=
  ⟨_, tendsto_div_rpow_of_fractionalCaputoIVP_eq
    hβ hβα hα hF₁ hF₂ hC4 hN₁ hN₂ hInt₁ hInt₂ hx⟩

/-- Main asymptotic theorem with explicit limit value stated directly for `InClassM` bounds using
`InClassM.lipWeight`: under `(C4)` with $s \mapsto s^\alpha N_i(s) \in L^1(0, \infty)$ for the
chosen continuous Lipschitz weights $N_i = \mathrm{lipWeight}(F_i)$ and
$s \mapsto F_i(s, |b_1|) \in L^1(0, \infty)$,
$\lim_{\tau \to \infty} \frac{x(\tau)}{\tau^\alpha} =
\frac{b_2 + \int_{(0, \infty)} f(s, x(s), {}^C D_{0^+}^\beta x(s))\,\mathrm{d}s}{\Gamma(1 +
\alpha)}$. -/
theorem tendsto_div_rpow_of_fractionalCaputoIVP_lipWeight_eq
    {α β b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    {F₁ F₂ : ℝ → ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (hF₁ : InClassM F₁) (hF₂ : InClassM F₂)
    (hC4 : ∀ τ > 0, ∀ u v : ℝ, |f τ u v| ≤ F₁ τ |u| + F₂ τ (τ ^ β * |v|))
    (hN₁ : IntegrableOn (fun s ↦ s ^ α * hF₁.lipWeight s) (Ioi 0))
    (hN₂ : IntegrableOn (fun s ↦ s ^ α * hF₂.lipWeight s) (Ioi 0))
    (hInt₁ : IntegrableOn (fun s ↦ F₁ s |b₁|) (Ioi 0))
    (hInt₂ : IntegrableOn (fun s ↦ F₂ s |b₁|) (Ioi 0))
    (hx : IsFractionalCaputoIVP α β b₁ b₂ f x) :
    Tendsto (fun τ : ℝ ↦ x τ / τ ^ α) atTop
      (𝓝 ((b₂ + ∫ s in Ioi 0, f s (x s) (caputoDeriv β 0 x s)) / Real.Gamma (1 + α))) :=
  tendsto_div_rpow_of_fractionalCaputoIVP_eq hβ hβα hα
    ⟨hF₁.1, hF₁.2.1, continuousOn_lipWeight hF₁, lipWeight_spec hF₁⟩
    ⟨hF₂.1, hF₂.2.1, continuousOn_lipWeight hF₂, lipWeight_spec hF₂⟩
    hC4 hN₁ hN₂ hInt₁ hInt₂ hx

/-- Main asymptotic theorem stated directly for `InClassM` bounds using `InClassM.lipWeight`:
every solution $x$ of `IsFractionalCaputoIVP α β b₁ b₂ f x` satisfies
$\lim_{\tau \to \infty} x(\tau) / \tau^\alpha = a$ for some $a \in \mathbb{R}$. -/
theorem tendsto_div_rpow_of_fractionalCaputoIVP_lipWeight
    {α β b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    {F₁ F₂ : ℝ → ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (hF₁ : InClassM F₁) (hF₂ : InClassM F₂)
    (hC4 : ∀ τ > 0, ∀ u v : ℝ, |f τ u v| ≤ F₁ τ |u| + F₂ τ (τ ^ β * |v|))
    (hN₁ : IntegrableOn (fun s ↦ s ^ α * hF₁.lipWeight s) (Ioi 0))
    (hN₂ : IntegrableOn (fun s ↦ s ^ α * hF₂.lipWeight s) (Ioi 0))
    (hInt₁ : IntegrableOn (fun s ↦ F₁ s |b₁|) (Ioi 0))
    (hInt₂ : IntegrableOn (fun s ↦ F₂ s |b₁|) (Ioi 0))
    (hx : IsFractionalCaputoIVP α β b₁ b₂ f x) :
    ∃ a : ℝ, Tendsto (fun τ : ℝ ↦ x τ / τ ^ α) atTop (𝓝 a) :=
  ⟨_, tendsto_div_rpow_of_fractionalCaputoIVP_lipWeight_eq
    hβ hβα hα hF₁ hF₂ hC4 hN₁ hN₂ hInt₁ hInt₂ hx⟩

end MainAsymptoticTheorem

/-! ### 5. Explicit Non-Vacuity Witness -/

section NonVacuityWitness

private lemma gamma_five_thirds_eq :
    Real.Gamma (5 / 3 : ℝ) = (2 / 3 : ℝ) * Real.Gamma (2 / 3 : ℝ) := by
  have h := Real.Gamma_add_one (by norm_num : (2 / 3 : ℝ) ≠ 0)
  norm_num at h ⊢
  exact h

private lemma integral_rpow_neg_one_third_eq (τ : ℝ) :
    (∫ v in (0 : ℝ)..τ, (1 / Real.Gamma (2 / 3)) * v ^ (-1 / 3 : ℝ)) =
      (1 / Real.Gamma (5 / 3)) * τ ^ (2 / 3 : ℝ) := by
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 3))]
  have h1 : (-1 / 3 : ℝ) + 1 = 2 / 3 := by norm_num
  rw [h1, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), sub_zero, gamma_five_thirds_eq]
  have hG : Real.Gamma (2 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [hG]

private lemma hasDerivAt_exp_neg_two_mul (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * τ)) τ :=
  ((hasDerivAt_id τ |>.const_mul (-2)).exp).congr_deriv (by simp; ring)

/-- Explicit non-degenerate witness for `IsFractionalCaputoIVP` and
`tendsto_div_rpow_of_fractionalCaputoIVP` with $\alpha = 2 / 3$, $\beta = 1 / 3$, $b_1 = 1$,
$b_2 = 1$, $f(\tau, u, v) = e^{-2\tau}$, $F_1(\tau, r) = e^{-2\tau}(1 + r)$,
$F_2(\tau, r) = e^{-2\tau} r$, $N_1(\tau) = N_2(\tau) = e^{-2\tau}$, and nonzero asymptotic
limit $(3 / 2) / \Gamma(5 / 3) \ne 0$. -/
theorem exists_nonTrivial_fractionalCaputoIVP_solution :
    ∃ (f : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) (F₁ F₂ : ℝ → ℝ → ℝ) (N₁ N₂ : ℝ → ℝ),
      CondC3 (2 / 3) f ∧
      CondC4 (1 / 3) f ∧
      InClassMWith F₁ N₁ ∧
      InClassMWith F₂ N₂ ∧
      (∀ τ > 0, ∀ u v : ℝ, |f τ u v| ≤ F₁ τ |u| + F₂ τ (τ ^ (1 / 3 : ℝ) * |v|)) ∧
      IntegrableOn (fun s ↦ s ^ (2 / 3 : ℝ) * N₁ s) (Ioi 0) ∧
      IntegrableOn (fun s ↦ s ^ (2 / 3 : ℝ) * N₂ s) (Ioi 0) ∧
      IntegrableOn (fun s ↦ F₁ s |(1 : ℝ)|) (Ioi 0) ∧
      IntegrableOn (fun s ↦ F₂ s |(1 : ℝ)|) (Ioi 0) ∧
      IsFractionalCaputoIVP (2 / 3) (1 / 3) 1 1 f x ∧
      Tendsto (fun τ : ℝ ↦ x τ / τ ^ (2 / 3 : ℝ)) atTop (𝓝 ((3 / 2 : ℝ) / Real.Gamma (5 / 3))) ∧
      ((3 / 2 : ℝ) / Real.Gamma (5 / 3) ≠ 0) := by
  let h : ℝ → ℝ := fun s ↦ Real.exp (-2 * s)
  let f : ℝ → ℝ → ℝ → ℝ := fun τ _ _ ↦ h τ
  let F₁ : ℝ → ℝ → ℝ := fun τ r ↦ h τ * (1 + r)
  let F₂ : ℝ → ℝ → ℝ := fun τ r ↦ h τ * r
  let x : ℝ → ℝ := fun τ ↦
    1 + (1 / Real.Gamma (5 / 3)) * τ ^ (2 / 3 : ℝ) + riemannLiouvilleIntegral (5 / 3) 0 h τ
  let H : ℝ → ℝ := riemannLiouvilleIntegral (2 / 3) 0 h
  let dx : ℝ → ℝ := fun v ↦ (1 / Real.Gamma (2 / 3)) * v ^ (-1 / 3 : ℝ) + H v
  have hh_cont : Continuous h := by fun_prop
  have hc3 : CondC3 (2 / 3) f := fun _ _ _ _ b _ ↦
    MemWeightedContinuousOn.of_continuousOn (by norm_num) hh_cont.continuousOn
  have hF₁_w : InClassMWith F₁ h := by
    refine ⟨fun τ _ r hr ↦ mul_nonneg (Real.exp_pos _).le (by linarith),
      fun r _ ↦ (hh_cont.mul continuous_const).continuousOn.aestronglyMeasurable measurableSet_Ioi,
      hh_cont.continuousOn, fun τ _ r s _ hrs ↦ ?_⟩
    have heq : F₁ τ s - F₁ τ r = h τ * (s - r) := by dsimp [F₁]; ring
    rw [heq]
    exact ⟨mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hrs), le_rfl⟩
  have hF₂_w : InClassMWith F₂ h := by
    refine ⟨fun τ _ r hr ↦ mul_nonneg (Real.exp_pos _).le hr,
      fun r _ ↦ (hh_cont.mul continuous_const).continuousOn.aestronglyMeasurable measurableSet_Ioi,
      hh_cont.continuousOn, fun τ _ r s _ hrs ↦ ?_⟩
    have heq : F₂ τ s - F₂ τ r = h τ * (s - r) := by dsimp [F₂]; ring
    rw [heq]
    exact ⟨mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hrs), le_rfl⟩
  have hC4_pt : ∀ τ > 0, ∀ u v : ℝ, |f τ u v| ≤ F₁ τ |u| + F₂ τ (τ ^ (1 / 3 : ℝ) * |v|) := by
    intro τ hτ u v
    dsimp only [f, F₁, F₂, h]
    rw [abs_of_pos (Real.exp_pos _)]
    have h1 : 0 ≤ Real.exp (-2 * τ) * |u| := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    have h2 : 0 ≤ Real.exp (-2 * τ) * (τ ^ (1 / 3 : ℝ) * |v|) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg hτ.le _) (abs_nonneg _))
    linarith
  have hc4 : CondC4 (1 / 3) f := ⟨F₁, F₂, hF₁_w.inClassM, hF₂_w.inClassM, hC4_pt⟩
  have hh_int : IntegrableOn h (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
  have hN_int : IntegrableOn (fun s ↦ s ^ (2 / 3 : ℝ) * h s) (Ioi 0) := by
    have hgam := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 5 / 3)
    have hscale : IntegrableOn (fun s : ℝ ↦ Real.exp (-(2 * s)) * (2 * s) ^ ((5 / 3 : ℝ) - 1))
        (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ ↦ Real.exp (-u) * u ^ ((5 / 3 : ℝ) - 1)) 0 (by norm_num : (0 : ℝ) < 2)).mpr
        (by simpa using hgam)
    have hmul : IntegrableOn
        (fun s : ℝ ↦ (2 : ℝ) ^ (-(2 / 3 : ℝ)) *
          (Real.exp (-(2 * s)) * (2 * s) ^ ((5 / 3 : ℝ) - 1))) (Ioi 0) :=
      hscale.const_mul ((2 : ℝ) ^ (-(2 / 3 : ℝ)))
    refine hmul.congr_fun (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
    dsimp only [h]
    have hexp : (5 / 3 : ℝ) - 1 = 2 / 3 := by norm_num
    rw [hexp, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs.le, ← neg_mul 2 s]
    have h2 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
    calc (2 : ℝ) ^ (-(2 / 3 : ℝ)) *
          (Real.exp (-2 * s) * ((2 : ℝ) ^ (2 / 3 : ℝ) * s ^ (2 / 3 : ℝ)))
        = ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ)) *
            (s ^ (2 / 3 : ℝ) * Real.exp (-2 * s)) := by ring
      _ = s ^ (2 / 3 : ℝ) * Real.exp (-2 * s) := by rw [h2, one_mul]
  have hInt₁ : IntegrableOn (fun s ↦ F₁ s |(1 : ℝ)|) (Ioi 0) :=
    hh_int.mul_const (1 + |(1 : ℝ)|)
  have hInt₂ : IntegrableOn (fun s ↦ F₂ s |(1 : ℝ)|) (Ioi 0) :=
    hh_int.mul_const |(1 : ℝ)|
  have hH_cont : ∀ b : ℝ, ContinuousOn H (Icc 0 b) := fun b ↦
    continuousOn_Icc_riemannLiouvilleIntegral_of_lt (by norm_num) (by norm_num) (by norm_num)
      (MemWeightedContinuousOn.of_continuousOn le_rfl hh_cont.continuousOn)
  have hx_repr : ∀ τ ≥ 0,
      x τ = 1 + (1 / Real.Gamma (5 / 3)) * τ ^ (2 / 3 : ℝ) + ∫ v in (0 : ℝ)..τ, H v := by
    intro τ hτ
    have hprim := riemannLiouvilleIntegral_add_one_eq_primitive
      (by norm_num : (0 : ℝ) < 2 / 3) hτ (hh_cont.intervalIntegrable 0 τ)
    norm_num at hprim
    dsimp only [x, H]
    rw [hprim]
  have hdx_int : ∀ b > 0, IntervalIntegrable dx volume 0 b := fun b hb ↦
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 3)).const_mul _).add
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hb.le]; exact hH_cont b))
  have hx_int_repr : ∀ τ ≥ 0, x τ = 1 + ∫ v in (0 : ℝ)..τ, dx v := by
    intro τ hτ
    have h1 : IntervalIntegrable (fun v : ℝ ↦ (1 / Real.Gamma (2 / 3)) * v ^ (-1 / 3 : ℝ))
        volume 0 τ :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 3)).const_mul _
    have h2 : IntervalIntegrable H volume 0 τ :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hτ]; exact hH_cont τ)
    dsimp only [dx]
    rw [intervalIntegral.integral_add h1 h2, integral_rpow_neg_one_third_eq τ, hx_repr τ hτ,
      add_assoc]
  have hx_ac : LocallyAbsCont x := by
    intro b hb
    have hac_int : AbsolutelyContinuousOnInterval (fun τ ↦ ∫ v in (0 : ℝ)..τ, dx v) 0 b :=
      (hdx_int b hb).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hac_const : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) 0 b :=
      (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    refine (hac_const.add hac_int).congr ?_
    rw [uIcc_of_le hb.le]
    intro τ hτ
    exact (hx_int_repr τ hτ.1).symm
  have hx_deriv : ∀ v > 0, deriv x v = dx v := by
    intro v hv
    let F : ℝ → ℝ := fun t ↦
      1 + (1 / Real.Gamma (5 / 3)) * t ^ (2 / 3 : ℝ) + ∫ s in (0 : ℝ)..t, H s
    have hF_eq : x =ᶠ[𝓝 v] F :=
      eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hv) fun t ht ↦ hx_repr t (le_of_lt ht)
    have hd1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 v := hasDerivAt_const v 1
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 / Real.Gamma (5 / 3)) * t ^ (2 / 3 : ℝ))
        ((1 / Real.Gamma (2 / 3)) * v ^ (-1 / 3 : ℝ)) v := by
      have hp := ((hasDerivAt_id' v).rpow_const (p := (2 / 3 : ℝ)) (Or.inl hv.ne')).const_mul
        (1 / Real.Gamma (5 / 3))
      refine hp.congr_deriv ?_
      rw [gamma_five_thirds_eq]
      have hG : Real.Gamma (2 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      have hexp : (2 / 3 : ℝ) - 1 = -1 / 3 := by norm_num
      rw [hexp]
      field_simp [hG]
    have hd3 : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, H s) (H v) v := by
      have hH_int : IntervalIntegrable H volume 0 v :=
        ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hv.le]; exact hH_cont v)
      exact intervalIntegral.integral_hasDerivAt_right hH_int
        (((hH_cont (v + 1)).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
          isOpen_Ioo v ⟨hv, by linarith⟩)
        (((hH_cont (v + 1)).mono Ioo_subset_Icc_self).continuousAt
          (isOpen_Ioo.mem_nhds ⟨hv, by linarith⟩))
    have hdF : HasDerivAt F (dx v) v := by
      convert (hd1.add hd2).add hd3 using 1
      simp [dx]
    rw [hF_eq.deriv_eq, hdF.deriv]
  have hcap_eq : ∀ τ > 0, caputoDeriv (2 / 3) 0 x τ = 3 / 2 - (1 / 2) * Real.exp (-2 * τ) := by
    intro τ hτ
    have h13 : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
    rw [caputoDeriv_def, h13]
    have hcongr : riemannLiouvilleIntegral (1 / 3) 0 (deriv x) τ =
        riemannLiouvilleIntegral (1 / 3) 0 dx τ :=
      riemannLiouvilleIntegral_congr fun v hv ↦ hx_deriv v hv.1
    rw [hcongr]
    let dx₁ : ℝ → ℝ := fun v ↦ (1 / Real.Gamma (2 / 3)) * v ^ ((2 / 3 : ℝ) - 1)
    have hdx_eq : dx = dx₁ + H := by
      ext v
      dsimp only [dx, dx₁, Pi.add_apply]
      norm_num
    rw [hdx_eq]
    have hint1 : RiemannLiouvilleIntegrable (1 / 3) 0 dx₁ τ := by
      have hm : MemWeightedContinuousOn (1 / 3) 0 τ dx₁ := by
        simpa [dx₁, smul_eq_mul, mul_comm] using
          memWeightedContinuousOn_sub_rpow_smul (μ := (1 / 3 : ℝ)) (δ := (2 / 3 : ℝ))
            (a := 0) (b := τ) (by norm_num) (1 / Real.Gamma (2 / 3))
      exact riemannLiouvilleIntegrable_of_memWeightedContinuousOn
        (by norm_num) (by norm_num) hm (right_mem_Icc.mpr hτ.le)
    have hint2 : RiemannLiouvilleIntegrable (1 / 3) 0 H τ :=
      ContinuousOn.riemannLiouvilleIntegrable (by norm_num) (hH_cont τ)
    rw [riemannLiouvilleIntegral_add hint1 hint2]
    have hval1 : riemannLiouvilleIntegral (1 / 3) 0 dx₁ τ = 1 := by
      have hsm : dx₁ = (1 / Real.Gamma (2 / 3)) • fun v : ℝ ↦ (v - 0) ^ ((2 / 3 : ℝ) - 1) := by
        ext v
        simp [dx₁, smul_eq_mul]
      rw [hsm, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
        rlIntegral_sub_rpow_eq (by norm_num) (by norm_num) hτ]
      norm_num
      have hG : Real.Gamma (2 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      field_simp [hG]
    have hval2 : riemannLiouvilleIntegral (1 / 3) 0 H τ = (1 / 2) * (1 - Real.exp (-2 * τ)) := by
      have hsemi := rlIntegral_semigroup_of_memWeightedSpace (η := 0) (α := 2 / 3) (β := 1 / 3)
        (a := 0) (b := τ) le_rfl (by norm_num) (by norm_num) (by norm_num)
        (MemWeightedContinuousOn.of_continuousOn le_rfl hh_cont.continuousOn)
        ⟨hτ, le_rfl⟩
      have hone : (1 / 3 : ℝ) + 2 / 3 = 1 := by norm_num
      dsimp only [H]
      rw [hsemi, hone, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hτ.le]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := 0) (b := τ) (f := fun s : ℝ ↦ -(1 / 2) * Real.exp (-2 * s)) (f' := h)
        (fun s _ ↦ ((hasDerivAt_exp_neg_two_mul s).const_mul (-(1 / 2 : ℝ))).congr_deriv
          (by dsimp [h]; ring))
        (hh_cont.intervalIntegrable 0 τ)
      dsimp only [h] at hftc ⊢
      rw [hftc, mul_zero, Real.exp_zero]
      ring
    rw [hval1, hval2]
    ring
  have hivp : IsFractionalCaputoIVP (2 / 3) (1 / 3) 1 1 f x := by
    refine ⟨hx_ac, ?_, fun τ hτ ↦ ?_, ?_⟩
    · intro b _
      let g : ℝ → ℝ := Function.update (caputoDeriv (2 / 3) 0 x) 0 1
      let φ₀ : ℝ → ℝ := fun τ ↦ 3 / 2 - (1 / 2) * Real.exp (-2 * τ)
      have hg_eq : EqOn g φ₀ (Icc 0 b) := by
        intro τ hτ
        rcases hτ.1.eq_or_lt with rfl | hτ_pos
        · simp only [g, φ₀, Function.update_self, mul_zero, Real.exp_zero]
          norm_num
        · dsimp only [g, φ₀]
          rw [Function.update_of_ne hτ_pos.ne', hcap_eq τ hτ_pos]
      have hg_ev : ∀ τ > 0, g =ᶠ[𝓝 τ] φ₀ := fun τ hτ ↦
        eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hτ) fun t ht ↦ by
          dsimp only [g, φ₀]
          rw [Function.update_of_ne (ne_of_gt ht), hcap_eq t ht]
      have hφ₀_deriv : ∀ τ : ℝ, HasDerivAt φ₀ (h τ) τ := fun τ ↦
        ((hasDerivAt_const τ (3 / 2 : ℝ)).sub
          ((hasDerivAt_exp_neg_two_mul τ).const_mul (1 / 2 : ℝ))).congr_deriv
          (by dsimp [h]; ring)
      rw [memWeightedContDiffOn_one_iff]
      refine ⟨(by fun_prop : Continuous φ₀).continuousOn.congr hg_eq, fun τ hτ ↦
        (hφ₀_deriv τ).differentiableAt.congr_of_eventuallyEq (hg_ev τ hτ.1), ?_⟩
      refine (MemWeightedContinuousOn.of_continuousOn (by norm_num)
        hh_cont.continuousOn).congr fun τ hτ ↦ ?_
      exact ((hg_ev τ hτ.1).deriv_eq.trans (hφ₀_deriv τ).deriv).symm
    · have hev : caputoDeriv (2 / 3) 0 x =ᶠ[𝓝 τ] fun t ↦ 3 / 2 - (1 / 2) * Real.exp (-2 * t) :=
        eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hτ) fun t ht ↦ hcap_eq t ht
      have hd : HasDerivAt (fun t : ℝ ↦ 3 / 2 - (1 / 2) * Real.exp (-2 * t)) (h τ) τ :=
        ((hasDerivAt_const τ (3 / 2 : ℝ)).sub
          ((hasDerivAt_exp_neg_two_mul τ).const_mul (1 / 2 : ℝ))).congr_deriv
          (by dsimp [h]; ring)
      rw [hev.deriv_eq, hd.deriv]
    · simp [x]
  have hlim := tendsto_div_rpow_of_fractionalCaputoIVP_eq
    (by norm_num) (by norm_num) (by norm_num)
    hF₁_w hF₂_w hC4_pt hN_int hN_int hInt₁ hInt₂ hivp
  have hint_val : (∫ s in Ioi (0 : ℝ), f s (x s) (caputoDeriv (1 / 3) 0 x s)) = 1 / 2 := by
    have hcomp :=
      integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u)) 0 (by norm_num : (0 : ℝ) < 2)
    simp only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one] at hcomp
    simpa [f, h, neg_mul] using hcomp
  rw [hint_val, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
    show (1 : ℝ) + 2 / 3 = 5 / 3 by norm_num] at hlim
  exact ⟨f, x, F₁, F₂, h, h, hc3, hc4, hF₁_w, hF₂_w, hC4_pt,
    hN_int, hN_int, hInt₁, hInt₂, hivp, hlim,
    div_ne_zero (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)).ne'⟩

end NonVacuityWitness

end Papers.arxiv_2011_09562
