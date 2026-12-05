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

public import Papers.arxiv_2011_09562.Inequalities

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Standing-Assumption Counterexamples for Section 3 Boundary Guards (`arXiv:2011.09562v1`)

Formalizes compiling counterexamples showing that the positivity and range/divergence guards
explicitly added in `Papers/arxiv-2011.09562/Inequalities.lean` for Lemma 3.1 (`\label{lem:3.1.1}`,
lines 420–448) and Lemma 3.5 (`\label{lem:res1}`, lines 497–518) are mathematically necessary:

1. **Lemma 3.1 (`\label{lem:3.1.1}`, zero-initial-sum boundary $c_1 = c_2 = 0$)**:
   - `bihariRpowGrowth_zero_init_not_integrable`: for $\varphi(s) = s \in \Phi$,
     $1 / \varphi(s) = s^{-1}$ is not interval-integrable on $[0, 1]$, so
     $E(|c_1| + |c_2|) = E(0) = \int_1^0 s^{-1}\,\mathrm{d}s$ diverges when $c_1 = c_2 = 0$.
   - `bihariRpowGrowth_zero_init_peano_counterexample`: even when $1 / \varphi$ is integrable near
     $0^+$, taking $\varphi(s) = 2\sqrt{s} \in \Phi$, $\xi_0 = 1$, $c_1 = c_2 = 0$, $c_3 = 1$,
     $\gamma = 0$, $g \equiv 1$, and $z(\tau) = \tau^2$ satisfies every literal hypothesis of
     Lemma 3.1, yet $z(\tau) = \tau^2 > 0$ on $(0, \infty)$ while
     $E(|c_1| + |c_2|) = E(0) = -1 \notin E((0, \infty)) = (-1, \infty)$ (exiting the domain of
     $E^{-1}$).
2. **Lemma 3.5 (`\label{lem:res1}`, zero-$K_1$ and superlinear non-explosion guards)**:
   - `bihariRpowProd_zero_K1_not_integrable`: for $q = 2$ and
     $\varphi_1(r) = \varphi_2(r) = r^{1/2}$, $\varphi_1^2(s^{1/2})\varphi_2^2(s^{1/2}) = s$ on
     $[0, \infty)$, so at $K_1 = 0$ the integrand $s^{-1}$ is not interval-integrable on $[0, 1]$.
   - `bihariRpowProd_superlinear_out_of_range`: for $q = 2$, $\xi_0 = 1$, $K_1 = 1$, $K_2 = 1$,
     $h \equiv 1$, and superlinear $\varphi_1(r) = \varphi_2(r) = \sqrt{1 + r^2}$, $E(\xi) =
     \int_1^\xi (1 + s)^{-2}\,\mathrm{d}s < 1/2$ for all $\xi > 0$, whereas at $\tau = 1$ the
     shifted argument $E(2) + 2 = 13/6$ exits $E((0, \infty))$ (so the totalized inverse
     evaluates to $0 < 1 = z(1)$ for $z \equiv 1$).

## Main declarations

- `Papers.«arxiv-2011.09562».bihariRpowGrowth_zero_init_not_integrable`,
  `Papers.«arxiv-2011.09562».bihariRpowGrowth_zero_init_peano_counterexample`.
- `Papers.«arxiv-2011.09562».bihariRpowProd_zero_K1_not_integrable`,
  `Papers.«arxiv-2011.09562».bihariRpowProd_superlinear_out_of_range`.

## Source correspondence

- `kassim.tex`:
  - `\label{lem:3.1.1}` (lines 420–448): `bihariRpowGrowth_zero_init_not_integrable`,
    `bihariRpowGrowth_zero_init_peano_counterexample`.
  - `\label{lem:res1}` (lines 497–518): `bihariRpowProd_zero_K1_not_integrable`,
    `bihariRpowProd_superlinear_out_of_range`.

See `README.md#formalization-notes` Sections 4–5 for discussion of these boundary guards.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2011_09562

/-! ### 1. Lemma 3.1 (`\label{lem:3.1.1}`) Zero-Initial-Sum Boundary -/

section Lemma31Boundary

/-- Non-integrability of $1 / \varphi$ at $0^+$ for $\varphi(s) = s \in \Phi$: when $c_1 = c_2 = 0$,
the primitive $E(|c_1| + |c_2|) = E(0) = \int_1^0 s^{-1}\,\mathrm{d}s$ fails to be
interval-integrable, refuting the unguarded finiteness claim for $C = E(|c_1| + |c_2|) +
|c_3| \int_0^1 g(s)\,\mathrm{d}s$ without $0 < |c_1| + |c_2|$. -/
theorem bihariRpowGrowth_zero_init_not_integrable :
    InClassPhi (fun s : ℝ ↦ s) ∧
      ¬ IntervalIntegrable (fun s : ℝ ↦ (s : ℝ)⁻¹) volume 0 1 := by
  refine ⟨by simpa using inClassPhi_rpow zero_lt_one le_rfl, ?_⟩
  simp [intervalIntegrable_inv_iff]

/-- Out-of-domain Peano witness at $c_1 = c_2 = 0$ for power-weighted Bihari inequalities: with
$\varphi(s) = 2\sqrt{s} \in \Phi$, $\xi_0 = 1$, $c_1 = c_2 = 0$, $c_3 = 1$, $\gamma = 0$,
$g(\tau) = 1$, and $z(\tau) = \tau^2$, all continuity, nonnegativity, and integral inequality
hypotheses hold on $[0, \infty)$ with $z(\tau) > 0$ for $\tau > 0$, yet
$E(|c_1| + |c_2|) = E(0) = -1 \notin E((0, \infty))$ exits the domain of $E^{-1}$. -/
theorem bihariRpowGrowth_zero_init_peano_counterexample :
    let φ : ℝ → ℝ := fun s ↦ 2 * Real.sqrt s
    let g : ℝ → ℝ := fun _ ↦ 1
    let z : ℝ → ℝ := fun τ ↦ τ ^ 2
    InClassPhi φ ∧
      ContinuousOn g (Ici 0) ∧ (∀ τ ≥ 0, 0 ≤ g τ) ∧
      ContinuousOn z (Ici 0) ∧ (∀ τ ≥ 0, 0 ≤ z τ) ∧
      (∀ τ ≥ 0, z τ ≤ (0 : ℝ) + 0 * τ ^ (0 : ℝ) +
        (1 : ℝ) * τ ^ (0 : ℝ) * ∫ s in (0 : ℝ)..τ, g s * φ (z s)) ∧
      (∀ τ > 0, 0 < z τ) ∧
      ODE.bihariPrimitive φ 1 (|(0 : ℝ)| + |(0 : ℝ)|) ∉ (ODE.bihariPrimitive φ 1) '' Ioi 0 := by
  intro φ g z
  have hφ : InClassPhi φ := by
    refine ⟨continuousOn_const.mul (Real.continuous_sqrt.continuousOn),
      fun a _ b _ hab ↦ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) (by norm_num),
      fun r hr ↦ mul_pos (by norm_num) (Real.sqrt_pos.mpr hr),
      fun w hw v hv ↦ ?_⟩
    have hv_pos : 0 < v := zero_lt_one.trans_le hv
    have hv_sqrt : v ^ (1 / 2 : ℝ) ≤ v := by
      calc v ^ (1 / 2 : ℝ) ≤ v ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
        _ = v := Real.rpow_one v
    dsimp only [φ]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.div_rpow hw.le hv_pos.le]
    calc 1 / v * (2 * w ^ (1 / 2 : ℝ))
        = 2 * (w ^ (1 / 2 : ℝ) / v) := by ring
      _ ≤ 2 * (w ^ (1 / 2 : ℝ) / v ^ (1 / 2 : ℝ)) := by gcongr
  have hprim_formula : ∀ x ≥ (0 : ℝ), ODE.bihariPrimitive φ 1 x = Real.sqrt x - 1 := by
    intro x hx
    rw [ODE.bihariPrimitive_def]
    have hcongr : (∫ s in (1 : ℝ)..x, (φ s)⁻¹) =
        ∫ s in (1 : ℝ)..x, (1 / 2 : ℝ) * s ^ (-1 / 2 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_nn : 0 ≤ s := by
        rcases le_total 1 x with h1x | hx1
        · rw [uIcc_of_le h1x] at hs; exact zero_le_one.trans hs.1
        · rw [uIcc_of_ge hx1] at hs; exact hx.trans hs.1
      dsimp only [φ]
      rw [Real.sqrt_eq_rpow, mul_inv, ← Real.rpow_neg hs_nn]
      norm_num
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2)),
      Real.sqrt_eq_rpow, Real.one_rpow]
    norm_num; ring
  have hnot_mem : ODE.bihariPrimitive φ 1 (|(0 : ℝ)| + |(0 : ℝ)|) ∉
      (ODE.bihariPrimitive φ 1) '' Ioi 0 := by
    simp only [abs_zero, add_zero, hprim_formula 0 le_rfl, Real.sqrt_zero, zero_sub]
    rintro ⟨r, hr : 0 < r, heq⟩
    rw [hprim_formula r hr.le] at heq
    have hpos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    linarith
  refine ⟨hφ, continuousOn_const, fun _ _ ↦ zero_le_one,
    (continuous_pow 2).continuousOn, fun τ _ ↦ sq_nonneg τ, ?_,
    fun τ hτ ↦ sq_pos_of_pos hτ, hnot_mem⟩
  intro τ hτ
  have hcongr : (∫ s in (0 : ℝ)..τ, g s * φ (z s)) = ∫ s in (0 : ℝ)..τ, 2 * s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hτ] at hs
    dsimp only [g, φ, z]
    rw [one_mul, Real.sqrt_sq hs.1]
  rw [Real.rpow_zero, zero_mul, add_zero, one_mul, one_mul, hcongr,
    intervalIntegral.integral_const_mul, integral_id]
  dsimp only [z]
  linarith

end Lemma31Boundary

/-! ### 2. Lemma 3.5 (`\label{lem:res1}`) Zero-$K_1$ and Superlinear Range Guards -/

section Lemma35Boundary

/-- Non-integrability of the Bihari product integrand at $s = 0$ when $K_1 = 0$: for $q = 2$ and
$\varphi_1(r) = \varphi_2(r) = r^{1/2}$, $\varphi_1^2(s^{1/2})\varphi_2^2(s^{1/2}) = s$ on
$[0, \infty)$, so $E(2^{q - 1} K_1^q) = E(0)$ integrates $s^{-1}$ over $[0, 1]$, which is not
interval-integrable. -/
theorem bihariRpowProd_zero_K1_not_integrable :
    let φ₁ : ℝ → ℝ := fun r ↦ r ^ (1 / 2 : ℝ)
    let φ₂ : ℝ → ℝ := fun r ↦ r ^ (1 / 2 : ℝ)
    ContinuousOn φ₁ (Ici 0) ∧ MonotoneOn φ₁ (Ici 0) ∧ (∀ r > 0, 0 < φ₁ r) ∧
      ContinuousOn φ₂ (Ici 0) ∧ MonotoneOn φ₂ (Ici 0) ∧ (∀ r > 0, 0 < φ₂ r) ∧
      (∀ s ≥ 0, φ₁ (s ^ (1 / 2 : ℝ)) ^ (2 : ℝ) * φ₂ (s ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = s) ∧
      ¬ IntervalIntegrable
        (fun s : ℝ ↦ (φ₁ (s ^ (1 / 2 : ℝ)) ^ (2 : ℝ) * φ₂ (s ^ (1 / 2 : ℝ)) ^ (2 : ℝ))⁻¹)
        volume 0 1 := by
  intro φ₁ φ₂
  have hcont : ContinuousOn φ₁ (Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hmono : MonotoneOn φ₁ (Ici 0) := fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha hab (by norm_num)
  have hpos : ∀ r > 0, 0 < φ₁ r := fun r hr ↦ Real.rpow_pos_of_pos hr _
  have hprod : ∀ s ≥ 0, φ₁ (s ^ (1 / 2 : ℝ)) ^ (2 : ℝ) * φ₂ (s ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = s := by
    intro s hs
    dsimp only [φ₁, φ₂]
    rw [← Real.rpow_mul hs, ← Real.rpow_mul hs, ← Real.rpow_add' hs (by norm_num)]
    norm_num
  refine ⟨hcont, hmono, hpos, hcont, hmono, hpos, hprod, ?_⟩
  have hnot_inv : ¬ IntervalIntegrable (fun s : ℝ ↦ (s : ℝ)⁻¹) volume 0 1 := by
    simp [intervalIntegrable_inv_iff]
  refine fun hint ↦ hnot_inv (hint.congr fun s hs ↦ ?_)
  rw [uIoc_of_le zero_le_one] at hs
  rw [hprod s hs.1.le]

/-- Necessity of the range / non-explosion hypothesis for Bihari product power inequalities: for
$q = 2$, $\xi_0 = 1$, $K_1 = 1$, $K_2 = 1$, $h \equiv 1$, and superlinear
$\varphi_1(r) = \varphi_2(r) = \sqrt{1 + r^2}$, we have $E(\xi) = \int_1^\xi (1 + s)^{-2}\,
\mathrm{d}s < 1 / 2$ for every $\xi > 0$, whereas at $\tau = 1$ the shifted argument
$E(2^{2 - 1} \cdot 1^2) + 2^{2 - 1} \cdot 1^2 \int_0^1 1^2\,\mathrm{d}s = 13 / 6$ exits
$E((0, \infty))$ (so the totalized inverse evaluates to $0 < 1 = z(1)$ for $z \equiv 1$). -/
theorem bihariRpowProd_superlinear_out_of_range :
    let φ₁ : ℝ → ℝ := fun r ↦ Real.sqrt (1 + r ^ 2)
    let φ₂ : ℝ → ℝ := fun r ↦ Real.sqrt (1 + r ^ 2)
    let h : ℝ → ℝ := fun _ ↦ 1
    let z : ℝ → ℝ := fun _ ↦ 1
    let ω : ℝ → ℝ := fun s ↦ φ₁ (s ^ (1 / 2 : ℝ)) ^ (2 : ℝ) * φ₂ (s ^ (1 / 2 : ℝ)) ^ (2 : ℝ)
    ContinuousOn φ₁ (Ici 0) ∧ MonotoneOn φ₁ (Ici 0) ∧ (∀ r > 0, 0 < φ₁ r) ∧
      ContinuousOn φ₂ (Ici 0) ∧ MonotoneOn φ₂ (Ici 0) ∧ (∀ r > 0, 0 < φ₂ r) ∧
      (∀ s > 0, z s ≤ (1 : ℝ) + (1 : ℝ) *
        (∫ r in (0 : ℝ)..s, h r ^ (2 : ℝ) * φ₁ (z r) ^ (2 : ℝ) * φ₂ (z r) ^ (2 : ℝ)) ^
          (1 / 2 : ℝ)) ∧
      (∀ ξ > 0, ODE.bihariPrimitive ω 1 ξ < 1 / 2) ∧
      ODE.bihariPrimitive ω 1 (2 ^ ((2 : ℝ) - 1) * (1 : ℝ) ^ (2 : ℝ)) +
        2 ^ ((2 : ℝ) - 1) * (1 : ℝ) ^ (2 : ℝ) * ∫ s in (0 : ℝ)..(1 : ℝ), h s ^ (2 : ℝ) ∉
        (ODE.bihariPrimitive ω 1) '' Ioi 0 ∧
      (ODE.bihariInv ω 1
        (ODE.bihariPrimitive ω 1 (2 ^ ((2 : ℝ) - 1) * (1 : ℝ) ^ (2 : ℝ)) +
          2 ^ ((2 : ℝ) - 1) * (1 : ℝ) ^ (2 : ℝ) * ∫ s in (0 : ℝ)..(1 : ℝ), h s ^ (2 : ℝ))) ^
        (1 / 2 : ℝ) < z 1 := by
  intro φ₁ φ₂ h z ω
  have hcont : ContinuousOn φ₁ (Ici 0) :=
    (continuous_const.add (continuous_pow 2)).sqrt.continuousOn
  have hmono : MonotoneOn φ₁ (Ici 0) := fun a ha b _ hab ↦
    Real.sqrt_le_sqrt (by nlinarith [mem_Ici.mp ha])
  have hpos : ∀ r > 0, 0 < φ₁ r := fun r _ ↦ Real.sqrt_pos.mpr (by positivity)
  have hω_eq : ∀ s ≥ 0, ω s = (1 + s) ^ 2 := by
    intro s hs
    dsimp only [ω, φ₁, φ₂]
    rw [← Real.sqrt_eq_rpow, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hs]
    ring
  have hprim_eq : ∀ ξ > 0, ODE.bihariPrimitive ω 1 ξ = 1 / 2 - (1 + ξ)⁻¹ := by
    intro ξ hξ
    rw [ODE.bihariPrimitive_def]
    have hcongr : (∫ s in (1 : ℝ)..ξ, (ω s)⁻¹) = ∫ s in (1 : ℝ)..ξ, (1 + s) ^ (-2 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_nn : 0 ≤ s := by
        rcases le_total 1 ξ with h1ξ | hξ1
        · rw [uIcc_of_le h1ξ] at hs; exact zero_le_one.trans hs.1
        · rw [uIcc_of_ge hξ1] at hs; exact hξ.le.trans hs.1
      rw [hω_eq s hs_nn, ← Real.rpow_neg_one, ← Real.rpow_natCast (1 + s) 2,
        ← Real.rpow_mul (by linarith)]
      norm_num
    have hc := intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u ^ (-2 : ℝ)) (1 : ℝ)
      (a := 1) (b := ξ)
    have hnot' : (0 : ℝ) ∉ uIcc (1 + 1) (1 + ξ) := by
      rcases le_total 1 ξ with h1ξ | hξ1
      · rw [uIcc_of_le (by linarith)]; rintro ⟨h0, _⟩; linarith
      · rw [uIcc_of_ge (by linarith)]; rintro ⟨h0, _⟩; linarith
    rw [hcongr, hc, integral_rpow (Or.inr ⟨by norm_num, hnot'⟩),
      show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
    norm_num; ring
  have hlt : ∀ ξ > 0, ODE.bihariPrimitive ω 1 ξ < 1 / 2 := by
    intro ξ hξ
    rw [hprim_eq ξ hξ]
    have hpos_inv : 0 < (1 + ξ)⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have harg_val : ODE.bihariPrimitive ω 1 (2 ^ ((2 : ℝ) - 1) * (1 : ℝ) ^ (2 : ℝ)) +
      2 ^ ((2 : ℝ) - 1) * (1 : ℝ) ^ (2 : ℝ) * ∫ s in (0 : ℝ)..(1 : ℝ), h s ^ (2 : ℝ) =
      13 / 6 := by
    have h2 : (2 ^ ((2 : ℝ) - 1) * (1 : ℝ) ^ (2 : ℝ)) = 2 := by norm_num
    have hint1 : (∫ s in (0 : ℝ)..(1 : ℝ), h s ^ (2 : ℝ)) = 1 := by simp [h]
    rw [h2, hint1, hprim_eq 2 (by norm_num)]
    norm_num
  have hnot_mem : ODE.bihariPrimitive ω 1 (2 ^ ((2 : ℝ) - 1) * (1 : ℝ) ^ (2 : ℝ)) +
      2 ^ ((2 : ℝ) - 1) * (1 : ℝ) ^ (2 : ℝ) * ∫ s in (0 : ℝ)..(1 : ℝ), h s ^ (2 : ℝ) ∉
      (ODE.bihariPrimitive ω 1) '' Ioi 0 := by
    rw [harg_val]
    rintro ⟨ξ, hξ : 0 < ξ, heq⟩
    have := hlt ξ hξ
    linarith
  refine ⟨hcont, hmono, hpos, hcont, hmono, hpos, ?_, hlt, hnot_mem, ?_⟩
  · intro s hs
    have hint_nn :
        0 ≤ ∫ r in (0 : ℝ)..s, h r ^ (2 : ℝ) * φ₁ (z r) ^ (2 : ℝ) * φ₂ (z r) ^ (2 : ℝ) :=
      intervalIntegral.integral_nonneg hs.le fun r _ ↦ by
        dsimp only [h, φ₁, φ₂, z]
        positivity
    have hrpow_nn : 0 ≤
        (∫ r in (0 : ℝ)..s, h r ^ (2 : ℝ) * φ₁ (z r) ^ (2 : ℝ) * φ₂ (z r) ^ (2 : ℝ)) ^
          (1 / 2 : ℝ) := Real.rpow_nonneg hint_nn _
    dsimp only [z]
    linarith
  · rw [ODE.bihariInv_eq_zero_of_notMem hnot_mem, Real.zero_rpow (by norm_num)]
    dsimp only [z]
    norm_num

end Lemma35Boundary

end Papers.arxiv_2011_09562
