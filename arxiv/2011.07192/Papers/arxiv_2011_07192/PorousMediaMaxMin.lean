module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Chun Liu, Andrei Tarfulea,
   "Positivity of temperature for some non-isothermal fluid models", arXiv:2011.07192,
   https://arxiv.org/abs/2011.07192, DOI: https://doi.org/10.1016/j.jde.2022.08.025. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07192.Defs
public import Papers.arxiv_2011_07192.ParabolicMaxPrinciple
public import Papers.arxiv_2011_07192.PorousMediaODE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Maximum/Minimum Principles for the Thermal Porous Media Model

Formalization of Section 5 (`main.tex:732-1016`) of `arXiv:2011.07192`: density rescaling and the
unscaled `\eqref{eq:pm2}` discrepancy, weighted critical-point PDE identities for the ODE branches
`pmWeightPos` and `pmWeightNeg`, Theorem 5.1 Part I (high-density temperature lower bounds), and
Theorem 5.1 Part II (low-density temperature upper bound, repaired exponential-density lower bound
for arbitrary `κ₁ > 0`, literal `\eqref{lbdrho}` corollary for `1 ≤ κ₁`, vanishing-density limit,
and joint non-vacuity). All proofs use standard Lean axioms.

## Source correspondence

- Rescaling `\tilde{\rho} = \kappa_1^{1/a} \rho` and `\eqref{eq:pm2}` (`main.tex:782-795`).
- Weighted PDE identities for `f_±` (`main.tex:797-895`, `926-940`).
- Theorem 5.1 Parts I and II and `\eqref{lbdrho}` (`main.tex:745-776`,
  `1002-1015`).

## Formalization Notes

- `main.tex:782-795`: rescaling `\tilde{\rho} = \kappa_1^{1/a} \rho` leaves `\eqref{eq:pm2}`
  invariant only if the thermal conductivity `\kappa_3 = a D \theta` is likewise rescaled to
  `a (\kappa_1^{1/a} D) \theta` (`isPorousMediaPDE_rescale`,
  `not_isPorousMediaPDE_unscaled_rescale`).
- `main.tex:760-768`: for general `\kappa_1 > 0`, the low-density exponential exponent is
  `D / (\kappa_1 \kappa_2 (a + 1))` (`porousMedia_maxMin_lowDensity`), which coincides with the
  printed `D / (\kappa_2 (a + 1))` when `\kappa_1 = 1` and implies `\eqref{lbdrho}` whenever
  `1 ≤ \kappa_1` (`porousMedia_maxMin_lowDensity_of_one_le`).
-/

public section

namespace Papers.arxiv_2011_07192

open Filter InnerProductSpace Laplacian Set Topology
open scoped ContDiff Gradient InnerProductSpace

/-! ### Local calculus and scaling helpers -/

private lemma isSmoothPeriodicField_const {n : ℕ} {T : ℝ} (c : ℝ) :
    IsSmoothPeriodicField n T (fun _ ↦ c) :=
  isSmoothPeriodicField_iff.mpr ⟨contDiffOn_const, fun _ _ ↦ Dynamics.isLatticePeriodic_const c⟩
private lemma rpow_inv_cancel_mm {b p : ℝ} (hb : 0 ≤ b) (hp : p ≠ 0) : (b ^ (1 / p)) ^ p = b := by
  rw [← Real.rpow_mul hb, one_div_mul_cancel hp, Real.rpow_one]
private lemma rpow_add_one_mm {r : ℝ} (hr : 0 < r) (p : ℝ) : r ^ (p + 1) = r ^ p * r := by
  rw [Real.rpow_add hr, Real.rpow_one]
private lemma spaceGrad_const_mul {n : ℕ} (c : ℝ) (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spaceGrad (fun p ↦ c * f p) t x = c • spaceGrad f t x := by
  rw [spaceGrad_apply, spaceGrad_apply, show (fun y ↦ c * f (t, y)) = c • (f ⟨t, ·⟩) from rfl,
    TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]
private lemma spaceDiv_const_smul {n : ℕ} (c : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : spaceDiv (fun p ↦ c • u p) t x = c * spaceDiv u t x := by
  have hfd : fderiv ℝ (fun y ↦ c • u (t, y)) x = c • fderiv ℝ (fun y ↦ u (t, y)) x := by
    change fderiv ℝ (c • fun y ↦ u (t, y)) x = _; rw [fderiv_const_smul_field]; rfl
  rw [spaceDiv_apply, spaceDiv_apply, TauCeti.PDE.pointwiseDiv_apply,
    TauCeti.PDE.pointwiseDiv_apply, hfd, ContinuousLinearMap.toLinearMap_smul, map_smul,
    smul_eq_mul]
private lemma spaceDiv_eq_const_mul_of_nhds {n : ℕ} (c : ℝ)
    {u v : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : (fun y ↦ u (t, y)) =ᶠ[𝓝 x] fun y ↦ c • v (t, y)) :
    spaceDiv u t x = c * spaceDiv v t x := by
  rw [spaceDiv_apply, TauCeti.PDE.pointwiseDiv_apply, h.fderiv_eq, ← TauCeti.PDE.pointwiseDiv_apply,
    ← spaceDiv_apply (fun p ↦ c • v p), spaceDiv_const_smul]
private lemma timeDeriv_const_mul_field {n : ℕ} {T : ℝ} (c : ℝ)
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsSmoothPeriodicField n T f)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : EuclideanSpace ℝ (Fin n)) :
    timeDeriv (Ico 0 T) (fun p ↦ c * f p) t x = c * timeDeriv (Ico 0 T) f t x := by
  rw [timeDeriv_apply]
  exact ((hf.hasDerivWithinAt_time ht x).const_mul c).derivWithin (uniqueDiffOn_Ico 0 T t ht)
private lemma spaceDiv_smul_spaceGrad_at {n : ℕ} {φ g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ (fun y ↦ φ (t, y)) x)
    (hg : ContDiffAt ℝ 2 (fun y ↦ g (t, y)) x) :
    spaceDiv (fun p ↦ φ p • spaceGrad g p.1 p.2) t x =
      ⟪spaceGrad φ t x, spaceGrad g t x⟫_ℝ + φ (t, x) * spaceLaplacian g t x := by
  rw [spaceDiv_smul hφ ((funext fun y ↦ spaceGrad_apply g t y : (fun y ↦ spaceGrad g t y) = _) ▸
    (hg.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero), spaceDiv_spaceGrad]
private lemma gradient_mul_at_mm {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y * g y) x = g x • ∇ f x + f x • ∇ g x := by
  rw [gradient, fderiv_fun_mul hf hg, map_add, map_smul, map_smul]; simp [gradient, add_comm]
private lemma gradient_rpow_const_at_mm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : ℝ} (hf : DifferentiableAt ℝ f x) (hf0 : 0 < f x) :
    ∇ (fun y ↦ f y ^ p) x = (p * f x ^ (p - 1)) • ∇ f x :=
  ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hf0.ne')).comp_hasGradientAt
    hf.hasGradientAt).gradient
private lemma contDiffAt_rpow_comp {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : ℝ} (hf : ContDiffAt ℝ 2 f x) (hf0 : 0 < f x) :
    ContDiffAt ℝ 2 (fun y ↦ f y ^ p) x :=
  (Real.contDiffAt_rpow_const_of_ne (p := p) hf0.ne').comp x hf
private lemma laplacian_rpow_add_one_at {n : ℕ} {a : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (hf0 : 0 < f x) :
    Δ (fun y ↦ f y ^ (a + 1)) x =
      (a + 1) * a * f x ^ (a - 1) * ‖∇ f x‖ ^ 2 + (a + 1) * f x ^ a * Δ f x := by
  let Fp : ℝ → ℝ := fun z ↦ z ^ (a + 1)
  have hd1 : deriv Fp =ᶠ[𝓝 (f x)] fun z ↦ (a + 1) * z ^ a := (eventually_gt_nhds hf0).mono fun
    z hz ↦ by simpa [Fp, add_sub_cancel_right] using
      (Real.hasDerivAt_rpow_const (p := a + 1) (Or.inl hz.ne')).deriv
  have hd2 : deriv (deriv Fp) (f x) = (a + 1) * a * f x ^ (a - 1) := by
    rw [hd1.deriv_eq]; simpa [mul_assoc] using
      ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hf0.ne')).const_mul (a + 1)).deriv
  have hcomp := (Real.contDiffAt_rpow_const_of_ne (p := a + 1) hf0.ne').laplacian_comp hf
  change Δ (fun y ↦ Fp (f y)) x = _ at hcomp; rw [hcomp, hd1.self_of_nhds, hd2]

/-! ### Energy LHS and density rescaling (`main.tex:782-795`) -/

/-- Left-hand side of the porous media energy equation in `IsPorousMediaPDE` for `α = a + 1`. -/
noncomputable def pmEnergyLHS {n : ℕ} (T κ₁ κ₂ a : ℝ) (ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  κ₂ * timeDeriv (Ico 0 T) (fun p ↦ ρ p * θ p) t x - κ₁ * κ₂ * a * spaceDiv (fun p ↦ θ p •
    spaceGrad (fun q ↦ θ q * (ρ q) ^ (a + 1)) p.1 p.2) t x - κ₁ ^ 2 * a ^ 2 * spaceDiv (fun p ↦
    (θ p * (ρ p) ^ a) • spaceGrad (fun q ↦ θ q * (ρ q) ^ (a + 1)) p.1 p.2) t x

lemma pmEnergyLHS_def {n : ℕ} (T κ₁ κ₂ a : ℝ) (ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    pmEnergyLHS T κ₁ κ₂ a ρ θ = fun t x ↦ κ₂ * timeDeriv (Ico 0 T) (fun p ↦ ρ p * θ p) t x -
      κ₁ * κ₂ * a * spaceDiv (fun p ↦ θ p • spaceGrad (fun q ↦ θ q * (ρ q) ^ (a + 1)) p.1 p.2)
        t x - κ₁ ^ 2 * a ^ 2 * spaceDiv (fun p ↦ (θ p * (ρ p) ^ a) •
        spaceGrad (fun q ↦ θ q * (ρ q) ^ (a + 1)) p.1 p.2) t x := by rfl

@[simp] lemma pmEnergyLHS_apply {n : ℕ} (T κ₁ κ₂ a : ℝ) (ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pmEnergyLHS T κ₁ κ₂ a ρ θ t x = κ₂ * timeDeriv (Ico 0 T) (fun p ↦ ρ p * θ p) t x -
      κ₁ * κ₂ * a * spaceDiv (fun p ↦ θ p • spaceGrad (fun q ↦ θ q * (ρ q) ^ (a + 1)) p.1 p.2)
        t x - κ₁ ^ 2 * a ^ 2 * spaceDiv (fun p ↦ (θ p * (ρ p) ^ a) •
        spaceGrad (fun q ↦ θ q * (ρ q) ^ (a + 1)) p.1 p.2) t x := by rfl

/-- Characterization of `IsPorousMediaPDE` for `α = a + 1` via `pmEnergyLHS`. -/
theorem isPorousMediaPDE_iff_pmEnergyLHS {n : ℕ} {T κ₁ κ₂ a : ℝ}
    {κ₃ ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} :
    IsPorousMediaPDE n T κ₁ κ₂ (a + 1) κ₃ ρ θ ↔ ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
      timeDeriv (Ico 0 T) ρ t x = κ₁ * a * spaceLaplacian (fun p ↦ θ p * (ρ p) ^ (a + 1)) t x ∧
        pmEnergyLHS T κ₁ κ₂ a ρ θ t x = spaceDiv (fun p ↦ κ₃ p • spaceGrad θ p.1 p.2) t x := by
  simp only [isPorousMediaPDE_iff, pmEnergyLHS_apply, add_sub_cancel_right]

private lemma porousMedia_pointwise_rescale {n : ℕ} {T κ₁ κ₂ a : ℝ}
    {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hκ₁ : 0 < κ₁) (ha : 0 < a)
    (hρ : IsSmoothPeriodicField n T ρ) (hθ : IsSmoothPeriodicField n T θ) {t : ℝ}
    (ht : t ∈ Ico 0 T) {x : EuclideanSpace ℝ (Fin n)} (hρ_pos : 0 < ρ (t, x)) :
    let s := κ₁ ^ (1 / a)
    timeDeriv (Ico 0 T) (fun p ↦ s * ρ p) t x = s * timeDeriv (Ico 0 T) ρ t x ∧
      spaceLaplacian (fun p ↦ θ p * (s * ρ p) ^ (a + 1)) t x =
        κ₁ * s * spaceLaplacian (fun p ↦ θ p * (ρ p) ^ (a + 1)) t x ∧
      pmEnergyLHS T 1 κ₂ a (fun p ↦ s * ρ p) θ t x = s * pmEnergyLHS T κ₁ κ₂ a ρ θ t x := by
  intro s; let Gs p := θ p * (s * ρ p) ^ (a + 1); let G p := θ p * (ρ p) ^ (a + 1)
  have hs : 0 < s := Real.rpow_pos_of_pos hκ₁ _
  have hsa : s ^ a = κ₁ := rpow_inv_cancel_mm hκ₁.le ha.ne'
  have hsa1 : s ^ (a + 1) = κ₁ * s := by rw [rpow_add_one_mm hs a, hsa]
  have hopen := (hρ.continuous_space ht).continuousAt.eventually (Ioi_mem_nhds hρ_pos)
  have hpot : (fun y ↦ Gs (t, y)) =ᶠ[𝓝 x] fun y ↦ (κ₁ * s) * G (t, y) :=
    hopen.mono fun y hy ↦ by dsimp [Gs, G]; rw [Real.mul_rpow hs.le hy.le, hsa1]; ring
  have hgrad : ∀ᶠ y in 𝓝 x, spaceGrad Gs t y = (κ₁ * s) • spaceGrad G t y :=
    hpot.eventually_nhds.mono fun y hy ↦ by
      rw [← spaceGrad_const_mul (κ₁ * s) G t y, spaceGrad_apply, spaceGrad_apply]
      exact (toDual ℝ _).injective
        (by simp only [toDual_gradient, Filter.EventuallyEq.fderiv_eq hy])
  have hdiv1 := spaceDiv_eq_const_mul_of_nhds (κ₁ * s) (u := fun p ↦ θ p • spaceGrad Gs p.1 p.2)
    (v := fun p ↦ θ p • spaceGrad G p.1 p.2) (t := t) (x := x)
    (hgrad.mono fun y hy ↦ by dsimp only; rw [hy, smul_comm])
  have hdiv2 := spaceDiv_eq_const_mul_of_nhds (κ₁ ^ 2 * s) (u := fun p ↦ (θ p * (s * ρ p) ^ a) •
    spaceGrad Gs p.1 p.2) (v := fun p ↦ (θ p * (ρ p) ^ a) • spaceGrad G p.1 p.2) (t := t) (x := x)
    ((hopen.and hgrad).mono fun y ⟨hy, hg⟩ ↦ by
      dsimp only; rw [hg, Real.mul_rpow hs.le hy.le, hsa, smul_smul, smul_smul]; ring_nf)
  refine ⟨timeDeriv_const_mul_field s hρ ht x, ?_, ?_⟩
  · rw [← spaceDiv_spaceGrad Gs, spaceDiv_eq_const_mul_of_nhds (κ₁ * s)
      (u := fun p ↦ spaceGrad Gs p.1 p.2) (v := fun p ↦ spaceGrad G p.1 p.2) hgrad,
      spaceDiv_spaceGrad]
  · rw [pmEnergyLHS_apply, pmEnergyLHS_apply, show (fun p ↦ (s * ρ p) * θ p) = fun p ↦
      s * (ρ p * θ p) from funext fun _ ↦ mul_assoc _ _ _, timeDeriv_const_mul_field s
      (hρ.mul hθ) ht x, hdiv1, hdiv2]; ring

/-- Scaling invariance of `pmEnergyLHS` under `ρ̃ = κ₁^(1/a) ρ` when `ρ(t, x) > 0`. -/
theorem pmEnergyLHS_rescale {n : ℕ} {T κ₁ κ₂ a : ℝ} {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hκ₁ : 0 < κ₁) (ha : 0 < a) (hρ : IsSmoothPeriodicField n T ρ)
    (hθ : IsSmoothPeriodicField n T θ) {t : ℝ} (ht : t ∈ Ico 0 T)
    {x : EuclideanSpace ℝ (Fin n)} (hρ_pos : 0 < ρ (t, x)) :
    pmEnergyLHS T 1 κ₂ a (fun p ↦ κ₁ ^ (1 / a) * ρ p) θ t x =
      κ₁ ^ (1 / a) * pmEnergyLHS T κ₁ κ₂ a ρ θ t x :=
  (porousMedia_pointwise_rescale hκ₁ ha hρ hθ ht hρ_pos).2.2

/-- **Density Rescaling Theorem (`main.tex:782-795`).**
Setting `r = κ₁^(1/a) ρ` eliminates `κ₁` from `IsPorousMediaPDE` iff the conductivity `κ₃` is
likewise rescaled to `κ₁^(1/a) κ₃`. -/
theorem isPorousMediaPDE_rescale {n : ℕ} {T κ₁ κ₂ a : ℝ}
    {κ₃ ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hκ₁ : 0 < κ₁) (ha : 0 < a)
    (hρ : IsSmoothPeriodicField n T ρ) (hθ : IsSmoothPeriodicField n T θ)
    (hρ_pos : ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n), 0 < ρ (t, x)) :
    let s := κ₁ ^ (1 / a)
    IsPorousMediaPDE n T κ₁ κ₂ (a + 1) κ₃ ρ θ ↔
      IsPorousMediaPDE n T 1 κ₂ (a + 1) (fun p ↦ s * κ₃ p) (fun p ↦ s * ρ p) θ := by
  intro s; have hs : 0 < s := Real.rpow_pos_of_pos hκ₁ _
  have hdiv_rhs t x : spaceDiv (fun p ↦ (s * κ₃ p) • spaceGrad θ p.1 p.2) t x =
      s * spaceDiv (fun p ↦ κ₃ p • spaceGrad θ p.1 p.2) t x := by
    rw [show (fun p ↦ (s * κ₃ p) • spaceGrad θ p.1 p.2) = fun p ↦
      s • (κ₃ p • spaceGrad θ p.1 p.2) from funext fun _ ↦ mul_smul _ _ _, spaceDiv_const_smul]
  simp only [isPorousMediaPDE_iff_pmEnergyLHS]
  refine ⟨fun h t ht x ↦ ?_, fun h t ht x ↦ ?_⟩ <;>
  · rcases h t ht x with ⟨h1, h2⟩
    obtain ⟨htime, hlap, hlhs⟩ :=
      porousMedia_pointwise_rescale (κ₂ := κ₂) hκ₁ ha hρ hθ ht (hρ_pos t ht x)
    first
    | exact ⟨by rw [htime, hlap, h1]; ring, by rw [hlhs, h2, hdiv_rhs]⟩
    | (rw [htime, hlap] at h1; rw [hlhs, hdiv_rhs] at h2
       exact ⟨mul_left_cancel₀ hs.ne' (by linarith), mul_left_cancel₀ hs.ne' h2⟩)

/-- Specialization of `isPorousMediaPDE_rescale` to `κ₃ = a D θ`, showing `Dtilde = s * D`. -/
theorem isPorousMediaPDE_rescale_conductivity {n : ℕ} {T κ₁ κ₂ a D : ℝ}
    {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hκ₁ : 0 < κ₁) (ha : 0 < a)
    (hρ : IsSmoothPeriodicField n T ρ) (hθ : IsSmoothPeriodicField n T θ)
    (hρ_pos : ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n), 0 < ρ (t, x)) :
    let s := κ₁ ^ (1 / a)
    IsPorousMediaPDE n T κ₁ κ₂ (a + 1) (fun p ↦ a * D * θ p) ρ θ ↔
      IsPorousMediaPDE n T 1 κ₂ (a + 1) (fun p ↦ a * (s * D) * θ p) (fun p ↦ s * ρ p) θ := by
  intro s; rw [show (fun p ↦ a * (s * D) * θ p) = fun p ↦ s * (a * D * θ p) by funext p; ring]
  exact isPorousMediaPDE_rescale hκ₁ ha hρ hθ hρ_pos

/-- **Disproof of unscaled `\eqref{eq:pm2}` (`main.tex:782-795`).**
Without rescaling `κ₃` by `κ₁^(1/a)`, the scaled energy residual for `(κ₁ = 2, κ₂ = 1, a = 1,
D = 1)` does not equal the unscaled `\eqref{eq:pm2}` residual on an explicit smooth periodic pair
`ρ ≡ 1`, `θ(t, x) = 2 + cos(2π x₀)` at `(t, x) = (0, 0)`. -/
theorem not_isPorousMediaPDE_unscaled_rescale :
    let ρ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let θ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ 2 + Real.cos (2 * Real.pi * p.2 0)
    IsSmoothPeriodicField 1 1 ρ ∧ IsSmoothPeriodicField 1 1 θ ∧
      spaceDiv (fun p ↦ θ p • spaceGrad θ p.1 p.2) 0 0 = -12 * Real.pi ^ 2 ∧
      spaceDiv (fun p ↦ θ p • spaceGrad θ p.1 p.2) 0 0 ≠ 0 ∧
      pmEnergyLHS 1 1 1 1 (fun p ↦ 2 * ρ p) θ 0 0 = 2 * pmEnergyLHS 1 2 1 1 ρ θ 0 0 ∧
      2 * (pmEnergyLHS 1 2 1 1 ρ θ 0 0 -
          spaceDiv (fun p ↦ θ p • spaceGrad θ p.1 p.2) 0 0) ≠
        pmEnergyLHS 1 1 1 1 (fun p ↦ 2 * ρ p) θ 0 0 -
          spaceDiv (fun p ↦ θ p • spaceGrad θ p.1 p.2) 0 0 := by
  intro ρ θ
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ); let q y := ⟪v, y⟫_ℝ
  let F : ℝ → ℝ := fun z ↦ 2 + Real.cos (2 * Real.pi * z)
  have hq_eq y : q y = y 0 := by simp [q, v, PiLp.inner_apply]
  have hq_cd : ContDiff ℝ ∞ q := (innerSL ℝ v).contDiff
  have hq_hasGrad0 : HasGradientAt q v 0 := hasGradientAt_iff_hasFDerivAt.mpr
    ((innerSL ℝ v).hasFDerivAt.congr_fderiv (by ext w; simp [toDual_apply_apply]))
  have hθ_cd : ContDiff ℝ ∞ θ := by
    rw [show θ = fun p ↦ 2 + Real.cos (2 * Real.pi * q p.2) from
      funext fun p ↦ by simp [θ, hq_eq]]
    exact contDiff_const.add (contDiff_const.mul (hq_cd.comp contDiff_snd)).cos
  have hθ_sp : IsSmoothPeriodicField 1 1 θ := isSmoothPeriodicField_iff.mpr ⟨hθ_cd.contDiffOn,
    fun _ _ y k ↦ by simp only [θ, Dynamics.intShift_apply]; rw [mul_add,
      mul_comm (2 * Real.pi) (k 0 : ℝ), Real.cos_add_int_mul_two_pi]⟩
  have hcomp : (fun y ↦ θ (0, y)) = F ∘ q := funext fun y ↦ by simp [θ, F, hq_eq]
  have hdF z : HasDerivAt F (-2 * Real.pi * Real.sin (2 * Real.pi * z)) z := by
    simpa [F, mul_comm, mul_assoc, mul_left_comm] using
      ((hasDerivAt_id z).const_mul (2 * Real.pi)).cos.const_add 2
  have hgrad0 : spaceGrad θ 0 0 = 0 := by
    rw [spaceGrad_apply, hcomp, ((hdF (q 0)).comp_hasGradientAt hq_hasGrad0).gradient]; simp [q]
  have hlap0 : spaceLaplacian θ 0 0 = -4 * Real.pi ^ 2 := by
    have hq_lap : Δ q 0 = 0 := by
      rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ q = fun _ ↦ innerSL ℝ v from
        funext fun _ ↦ (innerSL ℝ v).hasFDerivAt.fderiv, fderiv_const_apply, map_zero]
    have hddF : deriv (deriv F) 0 = -4 * Real.pi ^ 2 := by
      rw [show deriv F = fun z ↦ -2 * Real.pi * Real.sin (2 * Real.pi * z) from
        funext fun z ↦ (hdF z).deriv]
      have h := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)).sin.const_mul
        (-2 * Real.pi)).deriv; simp only [id_eq, mul_one, mul_zero, Real.cos_zero] at h; linarith
    rw [spaceLaplacian_apply, hcomp, ((contDiff_const.add (contDiff_const.mul
      contDiff_id).cos : ContDiff ℝ ∞ F).of_le (by simp)).contDiffAt.laplacian_comp
      ((hq_cd.of_le (by simp)).contDiffAt), hq_hasGrad0.gradient, hq_lap,
      show ‖v‖ = 1 by simp [v], show q 0 = 0 by simp [q], hddF]; ring
  have hdiv : spaceDiv (fun p ↦ θ p • spaceGrad θ p.1 p.2) 0 0 = -12 * Real.pi ^ 2 := by
    rw [spaceDiv_smul_spaceGrad (hθ_cd.differentiable (by simp) _ |>.comp 0
      ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)) hθ_sp
      (left_mem_Ico.mpr one_pos), hgrad0, hlap0, show θ (0, 0) = 3 by norm_num [θ],
      inner_zero_left]; ring
  have hdiv_ne : spaceDiv (fun p ↦ θ p • spaceGrad θ p.1 p.2) 0 0 ≠ 0 :=
    hdiv ▸ mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero)
  have hρ_sp : IsSmoothPeriodicField 1 1 ρ := isSmoothPeriodicField_const 1
  have hres : pmEnergyLHS 1 1 1 1 (fun p ↦ 2 * ρ p) θ 0 0 = 2 * pmEnergyLHS 1 2 1 1 ρ θ 0 0 := by
    simpa [show (2 : ℝ) ^ (1 / (1 : ℝ)) = 2 by norm_num] using pmEnergyLHS_rescale
      (κ₁ := 2) (κ₂ := 1) (a := 1) (T := 1) (x := 0) zero_lt_two zero_lt_one hρ_sp hθ_sp
      (left_mem_Ico.mpr one_pos) (by norm_num [ρ])
  exact ⟨hρ_sp, hθ_sp, hdiv, hdiv_ne, hres, fun heq ↦ hdiv_ne (by linarith [hres, heq])⟩

/-! ### Core weighted PDE identity (`main.tex:797-895`, `926-940`) -/

private lemma porousMedia_weighted_pde_of_branch {n : ℕ} {T κ₁ κ₂ a D : ℝ}
    {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {f Ψ : ℝ → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hκ₁ : 0 < κ₁) (ha : 0 < a)
    (hρ : IsSmoothPeriodicField n T ρ) (hθ : IsSmoothPeriodicField n T θ)
    (hPDE : IsPorousMediaPDE n T κ₁ κ₂ (a + 1) (fun p ↦ a * D * θ p) ρ θ)
    (ht : t ∈ Ico 0 T) (hρ_pos : 0 < ρ (t, x)) (hθ_pos : 0 < θ (t, x))
    (hf_cd : ContDiffAt ℝ 2 f (κ₁ ^ (1 / a) * ρ (t, x)))
    (hf_pos : 0 < f (κ₁ ^ (1 / a) * ρ (t, x))) (hf_deriv : deriv f (κ₁ ^ (1 / a) * ρ (t, x)) =
      f (κ₁ ^ (1 / a) * ρ (t, x)) * Ψ (κ₁ ^ (1 / a) * ρ (t, x)))
    (hcompat : pmLambdaTilde κ₂ a (κ₁ ^ (1 / a) * D) Ψ (κ₁ ^ (1 / a) * ρ (t, x)) *
        (Ψ (κ₁ ^ (1 / a) * ρ (t, x)) * (κ₁ ^ (1 / a) * ρ (t, x)) + 1) =
      (a + 1) * (κ₂ * (κ₁ ^ (1 / a) * ρ (t, x)) ^ (a + 2) * Ψ (κ₁ ^ (1 / a) * ρ (t, x)) +
        (κ₂ + a * (κ₁ ^ (1 / a) * ρ (t, x)) ^ a) * (κ₁ ^ (1 / a) * ρ (t, x)) ^ (a + 1)))
    (hw_ne : Ψ (κ₁ ^ (1 / a) * ρ (t, x)) * (κ₁ ^ (1 / a) * ρ (t, x)) + 1 ≠ 0)
    (hcrit : spaceGrad (fun p ↦ f (κ₁ ^ (1 / a) * ρ p) * (κ₁ ^ (1 / a) * ρ p) * θ p) t x = 0) :
    let s := κ₁ ^ (1 / a); let Dtilde := s * D; let r := fun p ↦ s * ρ p
    κ₂ * timeDeriv (Ico 0 T) (fun p ↦ f (r p) * r p * θ p) t x =
      (a * θ (t, x) * pmLambdaTilde κ₂ a Dtilde Ψ (r (t, x)) / r (t, x)) *
        spaceLaplacian (fun p ↦ f (r p) * r p * θ p) t x +
        pmGTilde κ₂ a Dtilde f (r (t, x)) * ‖spaceGrad θ t x‖ ^ 2 := by
  intro s Dtilde r; have hs : 0 < s := Real.rpow_pos_of_pos hκ₁ _
  have hr_pos : 0 < r (t, x) := mul_pos hs hρ_pos; have hr := hρ.const_mul s
  obtain ⟨htime, hlap, hlhs⟩ := porousMedia_pointwise_rescale (κ₂ := κ₂) hκ₁ ha hρ hθ ht hρ_pos
  obtain ⟨h1, h2⟩ := isPorousMediaPDE_iff_pmEnergyLHS.mp hPDE t ht x
  have henergy : κ₂ * timeDeriv (Ico 0 T) (fun p ↦ r p * θ p) t x = κ₂ * a * spaceDiv (fun p ↦
      θ p • spaceGrad (fun q ↦ θ q * (r q) ^ (a + 1)) p.1 p.2) t x + a ^ 2 * spaceDiv (fun p ↦
      (θ p * (r p) ^ a) • spaceGrad (fun q ↦ θ q * (r q) ^ (a + 1)) p.1 p.2) t x +
      spaceDiv (fun p ↦ (a * Dtilde * θ p) • spaceGrad θ p.1 p.2) t x := by
    rw [show spaceDiv (fun p ↦ (a * Dtilde * θ p) • spaceGrad θ p.1 p.2) t x = s * spaceDiv
      (fun p ↦ (a * D * θ p) • spaceGrad θ p.1 p.2) t x from by rw [show (fun p ↦
        (a * Dtilde * θ p) • spaceGrad θ p.1 p.2) = fun p ↦ s • ((a * D * θ p) •
        spaceGrad θ p.1 p.2) from by funext p; dsimp [Dtilde]; module, spaceDiv_const_smul],
      ← h2, ← hlhs, pmEnergyLHS_apply]; ring
  set r₀ := r (t, x); set ra := r₀ ^ a; set θ₀ := θ (t, x); set f₀ := f r₀; set f' := deriv f r₀
  set f'' := deriv (deriv f) r₀; set Ψ₀ := Ψ r₀; set gθ := spaceGrad θ t x
  set gρ := spaceGrad r t x; set Lθ := spaceLaplacian θ t x; set Lρ := spaceLaplacian r t x
  have hpow1 : r₀ ^ (a + 1) = ra * r₀ := rpow_add_one_mm hr_pos a
  have hpow2 : r₀ ^ (a + 2) = ra * r₀ ^ 2 := by rw [Real.rpow_add hr_pos, Real.rpow_two]
  have hpow2a : r₀ ^ (2 * a) = ra ^ 2 := by rw [two_mul, Real.rpow_add hr_pos, sq]
  have hpow2a1 : r₀ ^ (2 * a + 1) = ra ^ 2 * r₀ := by rw [rpow_add_one_mm hr_pos (2 * a), hpow2a]
  have hpowm1 : r₀ ^ (a - 1) = ra / r₀ := by
    rw [sub_eq_add_neg, Real.rpow_add hr_pos, Real.rpow_neg_one, div_eq_mul_inv]
  have hr2 := ((hr.contDiff_space ht).contDiffAt (x := x)).of_le (m := 2) (by simp)
  have hθ2 := ((hθ.contDiff_space ht).contDiffAt (x := x)).of_le (m := 2) (by simp)
  have hrd := hr.differentiableAt_space ht x; have hθd := hθ.differentiableAt_space ht x
  have hra_cd := contDiffAt_rpow_comp hr2 hr_pos (p := a)
  have hra1_cd := contDiffAt_rpow_comp hr2 hr_pos (p := a + 1)
  have hP_cd : ContDiffAt ℝ 2 (fun y ↦ θ (t, y) * r (t, y) ^ (a + 1)) x := hθ2.mul hra1_cd
  have hc_ne : f' * r₀ + f₀ ≠ 0 := by
    rw [show f' * r₀ + f₀ = f₀ * (Ψ₀ * r₀ + 1) by rw [hf_deriv]; ring]
    exact mul_ne_zero hf_pos.ne' hw_ne
  set c := -(f₀ * r₀) / ((f' * r₀ + f₀) * θ₀)
  have hcr : gρ = c • gθ := spaceGrad_rho_eq_of_weight_crit hr hθ ht x
    (hf_cd.differentiableAt (by simp)) hcrit hc_ne hθ_pos.ne'
  have hgrad_ra1 : ∇ (fun y ↦ r (t, y) ^ (a + 1)) x = ((a + 1) * ra * c) • gθ := by
    rw [gradient_rpow_const_at_mm hrd hr_pos (p := a + 1), add_sub_cancel_right,
      ← spaceGrad_apply r t x]; change ((a + 1) * ra) • gρ = _; rw [hcr, smul_smul, mul_assoc]
  have hgrad_P : spaceGrad (fun q ↦ θ q * (r q) ^ (a + 1)) t x =
      ((a + 1) * θ₀ * ra * c + ra * r₀) • gθ := by
    rw [spaceGrad_apply, gradient_mul_at_mm hθd (hra1_cd.differentiableAt (by simp)), hgrad_ra1,
      ← spaceGrad_apply θ t x, hpow1]; dsimp only [gθ, θ₀, r₀, ra]; module
  have hgrad_θra :
      spaceGrad (fun p ↦ θ p * (r p) ^ a) t x = (a * θ₀ * (ra / r₀) * c + ra) • gθ := by
    rw [spaceGrad_apply, gradient_mul_at_mm hθd (hra_cd.differentiableAt (by simp)),
      gradient_rpow_const_at_mm hrd hr_pos (p := a), hpowm1, ← spaceGrad_apply θ t x,
      ← spaceGrad_apply r t x, show spaceGrad r t x = gρ from rfl, hcr, smul_smul, smul_smul]
    dsimp only [gθ, θ₀, r₀, ra]; module
  have hdiv3 : spaceDiv (fun p ↦ (a * Dtilde * θ p) • spaceGrad θ p.1 p.2) t x =
      a * Dtilde * ‖gθ‖ ^ 2 + a * Dtilde * θ₀ * Lθ := by
    rw [spaceDiv_smul_spaceGrad_at (hθd.const_mul (a * Dtilde)) hθ2, spaceGrad_const_mul,
      inner_smul_left, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
  have hL_exp : spaceLaplacian (fun p ↦ f (r p) * r p * θ p) t x =
      (‖gθ‖ ^ 2 / θ₀) * ((f₀ * r₀) ^ 2 * (2 * f' + f'' * r₀) / (f' * r₀ + f₀) ^ 2 -
        2 * (f₀ * r₀)) + (f' * r₀ + f₀) * θ₀ * Lρ + f₀ * r₀ * Lθ :=
    spaceLaplacian_weight_mul_of_crit hr hθ ht x hf_cd hcrit hc_ne hθ_pos.ne'
  have hdt : timeDeriv (Ico 0 T) (fun p ↦ f (r p) * r p * θ p) t x =
      θ₀ * f' * r₀ * timeDeriv (Ico 0 T) r t x +
        f₀ * timeDeriv (Ico 0 T) (fun p ↦ r p * θ p) t x :=
    timeDeriv_weight_mul hr hθ ht x (hf_cd.differentiableAt (by simp))
  set Q := θ₀ * ((a + 1) * a * (ra / r₀) * c ^ 2 * ‖gθ‖ ^ 2 + (a + 1) * ra * Lρ) +
    2 * ((a + 1) * ra) * (c * ‖gθ‖ ^ 2) + ra * r₀ * Lθ
  have hlap_P : spaceLaplacian (fun q ↦ θ q * (r q) ^ (a + 1)) t x = Q := by
    rw [spaceLaplacian_apply, hθ2.laplacian_fun_mul hra1_cd, laplacian_rpow_add_one_at hr2 hr_pos,
      hpowm1, ← spaceGrad_apply r t x, ← spaceLaplacian_apply r t x, hgrad_ra1, inner_smul_right,
      ← spaceGrad_apply θ t x, ← spaceLaplacian_apply θ t x, hpow1]
    change θ₀ * ((a + 1) * a * (ra / r₀) * ‖gρ‖ ^ 2 + (a + 1) * ra * Lρ) +
      2 * ((a + 1) * ra * c * ⟪gθ, gθ⟫_ℝ) + ra * r₀ * Lθ = Q
    rw [hcr, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_self_eq_norm_sq]
    dsimp only [Q]; ring
  have hdiv1_simp : spaceDiv (fun p ↦ θ p • spaceGrad (fun q ↦ θ q * (r q) ^ (a + 1)) p.1 p.2)
      t x = ((a + 1) * θ₀ * ra * c + ra * r₀) * ‖gθ‖ ^ 2 + θ₀ * Q := by
    rw [spaceDiv_smul_spaceGrad_at hθd hP_cd, hgrad_P, hlap_P, inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hdiv2_simp : spaceDiv (fun p ↦ (θ p * (r p) ^ a) • spaceGrad (fun q ↦
      θ q * (r q) ^ (a + 1)) p.1 p.2) t x = (a * (a + 1) * θ₀ ^ 2 * (ra / r₀) * ra * c ^ 2 +
      (2 * a + 1) * θ₀ * ra ^ 2 * c + ra ^ 2 * r₀) * ‖gθ‖ ^ 2 + (θ₀ * ra) * Q := by
    rw [spaceDiv_smul_spaceGrad_at (hθd.mul (hra_cd.differentiableAt (by simp))) hP_cd,
      hgrad_θra, hgrad_P, hlap_P, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      starRingEnd_apply, star_trivial, show θ (t, x) * r (t, x) ^ a = θ₀ * ra from rfl]
    linear_combination (a * θ₀ * ra * c * ‖gθ‖ ^ 2) * (div_mul_cancel₀ ra hr_pos.ne')
  have hmass_simp : timeDeriv (Ico 0 T) r t x = a * Q := by rw [htime, h1, ← hlap_P, hlap]; ring
  have hf₀_eq : f r₀ = f₀ := rfl; have hf'_eq : deriv f r₀ = f' := rfl
  have hf''_eq : deriv (deriv f) r₀ = f'' := rfl; have hra_eq : r₀ ^ a = ra := rfl
  change pmLambdaTilde κ₂ a Dtilde Ψ r₀ * (Ψ₀ * r₀ + 1) =
    (a + 1) * (κ₂ * r₀ ^ (a + 2) * Ψ₀ + (κ₂ + a * ra) * r₀ ^ (a + 1)) at hcompat
  rw [pmLambdaTilde_apply, hpow2, hpow1, hra_eq] at hcompat
  have hc_eq : c = -(f₀ * r₀) / ((f₀ * Ψ₀ * r₀ + f₀) * θ₀) := by dsimp [c]; rw [hf_deriv]
  change f' = f₀ * Ψ₀ at hf_deriv
  rw [hdt, mul_add, ← mul_assoc κ₂ (θ₀ * f' * r₀), mul_left_comm κ₂ f₀, henergy, hdiv1_simp,
    hdiv2_simp, hdiv3, hmass_simp, hL_exp, pmLambdaTilde_apply, pmGTilde_apply, hpow2, hpow2a,
    hpow2a1, hpow1, hf₀_eq, hf'_eq, hf''_eq, hra_eq]
  dsimp only [Q]; rw [hf_deriv, hc_eq, show f₀ * Ψ₀ * r₀ + f₀ = f₀ * (Ψ₀ * r₀ + 1) by ring]
  have hw_ne' : Ψ₀ * r₀ + 1 ≠ 0 := hw_ne; have hf_ne' : f₀ ≠ 0 := hf_pos.ne'
  have hr_ne' : r₀ ≠ 0 := hr_pos.ne'; have hθ_ne' : θ₀ ≠ 0 := hθ_pos.ne'
  field_simp [hf_ne', hr_ne', hθ_ne', hw_ne']
  linear_combination -f₀ * θ₀ ^ 2 * Lρ * (Ψ₀ * r₀ + 1) ^ 2 * hcompat

/-- Core weighted PDE identity on the positive branch `pmWeightPos` (`main.tex:797-895`,
`926-940`) directly from `IsPorousMediaPDE`. -/
theorem porousMedia_weighted_pde_pos {n : ℕ} {T κ₁ κ₂ a D : ℝ}
    {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (ha : 0 < a) (hρ : IsSmoothPeriodicField n T ρ)
    (hθ : IsSmoothPeriodicField n T θ)
    (hPDE : IsPorousMediaPDE n T κ₁ κ₂ (a + 1) (fun p ↦ a * D * θ p) ρ θ)
    (ht : t ∈ Ico 0 T) (hρ_pos : 0 < ρ (t, x)) (hθ_pos : 0 < θ (t, x))
    (hcrit : spaceGrad (fun p ↦ pmWeightPos κ₂ a (κ₁ ^ (1 / a) * D) (κ₁ ^ (1 / a) * ρ p) *
      (κ₁ ^ (1 / a) * ρ p) * θ p) t x = 0) :
    let s := κ₁ ^ (1 / a); let Dtilde := s * D; let r := fun p ↦ s * ρ p
    κ₂ * timeDeriv (Ico 0 T) (fun p ↦ pmWeightPos κ₂ a Dtilde (r p) * r p * θ p) t x =
      (a * θ (t, x) * pmLambdaTilde κ₂ a Dtilde (pmPsiPos κ₂ a Dtilde) (r (t, x)) / r (t, x)) *
        spaceLaplacian (fun p ↦ pmWeightPos κ₂ a Dtilde (r p) * r p * θ p) t x +
        pmGTilde κ₂ a Dtilde (pmWeightPos κ₂ a Dtilde) (r (t, x)) * ‖spaceGrad θ t x‖ ^ 2 :=
  have hrp := mul_pos (Real.rpow_pos_of_pos hκ₁ _) hρ_pos
  porousMedia_weighted_pde_of_branch hκ₁ ha hρ hθ hPDE ht hρ_pos hθ_pos
    (((contDiffOn_pmWeightPos hκ₂ ha).contDiffAt (Ioi_mem_nhds hrp)).of_le (by simp))
    (pmWeightPos_pos _ _ _ _) (hasDerivAt_pmWeightPos hκ₂ ha hrp).deriv
    (pmLambdaTilde_pmPsiPos_compat hκ₂ ha hrp) (pmPsiPos_mul_add_one_pos hκ₂ ha hrp).ne' hcrit

/-- Core weighted PDE identity on the negative branch `pmWeightNeg` (`main.tex:797-895`,
`926-940`) directly from `IsPorousMediaPDE`. -/
theorem porousMedia_weighted_pde_neg {n : ℕ} {T κ₁ κ₂ a D : ℝ}
    {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (ha : 0 < a) (hρ : IsSmoothPeriodicField n T ρ)
    (hθ : IsSmoothPeriodicField n T θ)
    (hPDE : IsPorousMediaPDE n T κ₁ κ₂ (a + 1) (fun p ↦ a * D * θ p) ρ θ)
    (ht : t ∈ Ico 0 T) (hρ_pos : 0 < ρ (t, x)) (hθ_pos : 0 < θ (t, x))
    (hcrit : spaceGrad (fun p ↦ pmWeightNeg κ₂ a (κ₁ ^ (1 / a) * D) (κ₁ ^ (1 / a) * ρ p) *
      (κ₁ ^ (1 / a) * ρ p) * θ p) t x = 0) :
    let s := κ₁ ^ (1 / a); let Dtilde := s * D; let r := fun p ↦ s * ρ p
    κ₂ * timeDeriv (Ico 0 T) (fun p ↦ pmWeightNeg κ₂ a Dtilde (r p) * r p * θ p) t x =
      (a * θ (t, x) * pmLambdaTilde κ₂ a Dtilde (pmPsiNeg κ₂ a Dtilde) (r (t, x)) / r (t, x)) *
        spaceLaplacian (fun p ↦ pmWeightNeg κ₂ a Dtilde (r p) * r p * θ p) t x +
        pmGTilde κ₂ a Dtilde (pmWeightNeg κ₂ a Dtilde) (r (t, x)) * ‖spaceGrad θ t x‖ ^ 2 :=
  have hrp := mul_pos (Real.rpow_pos_of_pos hκ₁ _) hρ_pos
  porousMedia_weighted_pde_of_branch hκ₁ ha hρ hθ hPDE ht hρ_pos hθ_pos
    (((contDiffOn_pmWeightNeg hκ₂ ha).contDiffAt (Ioi_mem_nhds hrp)).of_le (by simp))
    (pmWeightNeg_pos _ _ _ _) (hasDerivAt_pmWeightNeg hκ₂ ha hrp).deriv
    (pmLambdaTilde_pmPsiNeg_compat hκ₂ ha hrp) (pmPsiNeg_mul_add_one_neg hκ₂ ha hrp).ne hcrit

/-- Core weighted PDE identity on the positive branch `pmWeightPos` (`main.tex:797-895`,
`926-940`) for the rescaled system `(κ₁ = 1)`. -/
theorem porousMedia_weighted_pde_pos_of_rescaled {n : ℕ} {T κ₂ a D : ℝ}
    {r θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : IsSmoothPeriodicField n T r)
    (hθ : IsSmoothPeriodicField n T θ)
    (hPDE : IsPorousMediaPDE n T 1 κ₂ (a + 1) (fun p ↦ a * D * θ p) r θ)
    (ht : t ∈ Ico 0 T) (hr_pos : 0 < r (t, x)) (hθ_pos : 0 < θ (t, x))
    (hcrit : spaceGrad (fun p ↦ pmWeightPos κ₂ a D (r p) * r p * θ p) t x = 0) :
    κ₂ * timeDeriv (Ico 0 T) (fun p ↦ pmWeightPos κ₂ a D (r p) * r p * θ p) t x =
      (a * θ (t, x) * pmLambdaTilde κ₂ a D (pmPsiPos κ₂ a D) (r (t, x)) / r (t, x)) *
        spaceLaplacian (fun p ↦ pmWeightPos κ₂ a D (r p) * r p * θ p) t x +
        pmGTilde κ₂ a D (pmWeightPos κ₂ a D) (r (t, x)) * ‖spaceGrad θ t x‖ ^ 2 := by
  simpa [one_mul] using porousMedia_weighted_pde_pos one_pos hκ₂ ha hr hθ hPDE ht hr_pos hθ_pos
    (by simpa [one_mul] using hcrit)

/-- Core weighted PDE identity on the negative branch `pmWeightNeg` (`main.tex:797-895`,
`926-940`) for the rescaled system `(κ₁ = 1)`. -/
theorem porousMedia_weighted_pde_neg_of_rescaled {n : ℕ} {T κ₂ a D : ℝ}
    {r θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : IsSmoothPeriodicField n T r)
    (hθ : IsSmoothPeriodicField n T θ)
    (hPDE : IsPorousMediaPDE n T 1 κ₂ (a + 1) (fun p ↦ a * D * θ p) r θ)
    (ht : t ∈ Ico 0 T) (hr_pos : 0 < r (t, x)) (hθ_pos : 0 < θ (t, x))
    (hcrit : spaceGrad (fun p ↦ pmWeightNeg κ₂ a D (r p) * r p * θ p) t x = 0) :
    κ₂ * timeDeriv (Ico 0 T) (fun p ↦ pmWeightNeg κ₂ a D (r p) * r p * θ p) t x =
      (a * θ (t, x) * pmLambdaTilde κ₂ a D (pmPsiNeg κ₂ a D) (r (t, x)) / r (t, x)) *
        spaceLaplacian (fun p ↦ pmWeightNeg κ₂ a D (r p) * r p * θ p) t x +
        pmGTilde κ₂ a D (pmWeightNeg κ₂ a D) (r (t, x)) * ‖spaceGrad θ t x‖ ^ 2 := by
  simpa [one_mul] using porousMedia_weighted_pde_neg one_pos hκ₂ ha hr hθ hPDE ht hr_pos hθ_pos
    (by simpa [one_mul] using hcrit)

/-! ### Section 5: Maximum/Minimum Principles (`main.tex:745-779`, `1002-1015`) -/

private lemma endpoint_theta_pos_of_weighted {n : ℕ} {T t₁ s : ℝ} {F : ℝ → ℝ}
    {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiffOn ℝ ∞ F (Ioi 0))
    (hF_pos : ∀ y, 0 < F y) (hρ : IsSmoothPeriodicField n T ρ) (hθ : IsSmoothPeriodicField n T θ)
    (ht₁ : t₁ ∈ Ioo 0 T) (hs : 0 < s) (x : EuclideanSpace ℝ (Fin n)) (hρ_pos : 0 < ρ (t₁, x))
    (hm : 0 < torusMin (fun p ↦ F (s * ρ p) * (s * ρ p) * θ p) 0)
    (hbd : ∀ s₀ ∈ Ioo 0 t₁, torusMin (fun p ↦ F (s * ρ p) * (s * ρ p) * θ p) 0 ≤
      F (s * ρ (s₀, x)) * (s * ρ (s₀, x)) * θ (s₀, x)) : 0 < θ (t₁, x) := by
  have ht₁_co : t₁ ∈ Ico 0 T := ⟨ht₁.1.le, ht₁.2⟩
  have hr_c : ContinuousWithinAt (fun t ↦ s * ρ (t, x)) (Ico 0 T) t₁ :=
    continuousWithinAt_const.mul (hρ.continuousOn_time x t₁ ht₁_co)
  have hcF : ContinuousWithinAt (fun t ↦ F (s * ρ (t, x))) (Ico 0 T) t₁ :=
    (hF.continuousOn.continuousAt (Ioi_mem_nhds (mul_pos hs hρ_pos))).comp_continuousWithinAt
      (f := fun t ↦ s * ρ (t, x)) hr_c
  have hc := (hcF.mul hr_c).mul (hθ.continuousOn_time x t₁ ht₁_co)
  have hne : (𝓝[Ioo 0 t₁] t₁).NeBot := by
    rw [show Ioo 0 t₁ = Iio t₁ ∩ Ioi 0 from Set.ext fun _ ↦ and_comm,
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht₁.1))]
    exact nhdsLT_neBot t₁
  exact pos_of_mul_pos_right (hm.trans_le (ge_of_tendsto (hc.mono_left (nhdsWithin_mono _
    (Ioo_subset_Ico_self.trans (Ico_subset_Ico_right ht₁.2.le))))
    (eventually_nhdsWithin_of_forall hbd))) (mul_pos (hF_pos _) (mul_pos hs hρ_pos)).le

private lemma weighted_torusMin_pos {n : ℕ} {T T' s : ℝ} {F : ℝ → ℝ}
    {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hT' : 0 < T') (hT'T : T' ≤ T) (hs : 0 < s)
    (hF : ContDiffOn ℝ ∞ F (Ioi 0)) (hF_pos : ∀ r, 0 < F r) (hρ : IsSmoothPeriodicField n T ρ)
    (hθ : IsSmoothPeriodicField n T θ) (hρ_pos : ∀ t ∈ Ico 0 T', ∀ x, 0 < ρ (t, x))
    (hθ0 : ∀ x, 0 < θ (0, x)) : 0 < torusMin (fun p ↦ F (s * ρ p) * (s * ρ p) * θ p) 0 :=
  (((hρ.mono hT'T).const_mul s).weight_mul hF (hθ.mono hT'T) fun t ht x ↦
    mul_pos hs (hρ_pos t ht x)).torusMin_pos_of_pos (left_mem_Ico.mpr hT') fun y ↦
    mul_pos (mul_pos (hF_pos _) (mul_pos hs (hρ_pos 0 (left_mem_Ico.mpr hT') y))) (hθ0 y)

private lemma weighted_pos_min_on_Icc {n : ℕ} {T T' t₁ κ₁ κ₂ a D : ℝ}
    {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (ha : 0 < a)
    (hD : 0 < D) (hρ : IsSmoothPeriodicField n T ρ) (hθ : IsSmoothPeriodicField n T θ)
    (hPDE : IsPorousMediaPDE n T κ₁ κ₂ (a + 1) (fun p ↦ a * D * θ p) ρ θ) (hT' : T' ≤ T)
    (ht₁ : t₁ ∈ Ico 0 T') (hρ_pos : ∀ t ∈ Ico 0 T', ∀ x, 0 < ρ (t, x))
    (hθ_pos : ∀ t ∈ Ioc 0 t₁, ∀ x, 0 < θ (t, x)) (hG : ∀ t ∈ Ioc 0 t₁, ∀ x, 0 ≤ pmGTildeRatio
      κ₂ a (κ₁ ^ (1 / a) * D) (pmPsiPos κ₂ a (κ₁ ^ (1 / a) * D)) (κ₁ ^ (1 / a) * ρ (t, x))) :
    let s := κ₁ ^ (1 / a); let w := fun p ↦ pmWeightPos κ₂ a (s * D) (s * ρ p) * (s * ρ p) * θ p
    ∀ t ∈ Icc 0 t₁, ∀ x, torusMin w 0 ≤ w (t, x) := by
  intro s w; have hs : 0 < s := Real.rpow_pos_of_pos hκ₁ _
  have hw' := ((hρ.mono hT').const_mul s).weight_mul (contDiffOn_pmWeightPos (D := s * D) hκ₂ ha)
    (hθ.mono hT') fun t ht x ↦ mul_pos hs (hρ_pos t ht x)
  refine parabolic_min_principle_on_Icc hw' ht₁ fun t ht x hmin _ ↦ ?_
  have hco : t ∈ Ico 0 T' := ⟨ht.1.le, ht.2.trans_lt ht₁.2⟩; have hrp := mul_pos hs (hρ_pos t hco x)
  rw [timeDeriv_congr_interval hT' ⟨ht.1, ht.2.trans_lt ht₁.2⟩]
  refine nonneg_of_mul_nonneg_right ?_ hκ₂
  rw [porousMedia_weighted_pde_pos hκ₁ hκ₂ ha hρ hθ hPDE (Ico_subset_Ico_right hT' hco)
    (hρ_pos t hco x) (hθ_pos t ht x) (spaceGrad_eq_zero_of_isMinOn hmin),
    pmGTilde_pmWeightPos hκ₂ ha hrp]
  exact add_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ha.le (hθ_pos t ht x).le)
    (pmLambdaTilde_pmPsiPos_pos hκ₂ ha (mul_pos hs hD) hrp).le) hrp.le)
    (spaceLaplacian_nonneg_of_isMinOn hw' hco hmin))
    (mul_nonneg (mul_nonneg (pmWeightPos_pos _ _ _ _).le (hG t ht x)) (sq_nonneg _))

private lemma weighted_neg_min_on_Icc {n : ℕ} {T T' t₁ κ₁ κ₂ a D : ℝ}
    {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (ha : 0 < a)
    (hD : 0 < D) (hρ : IsSmoothPeriodicField n T ρ) (hθ : IsSmoothPeriodicField n T θ)
    (hPDE : IsPorousMediaPDE n T κ₁ κ₂ (a + 1) (fun p ↦ a * D * θ p) ρ θ) (hT' : T' ≤ T)
    (ht₁ : t₁ ∈ Ico 0 T') (hρ_pos : ∀ t ∈ Ico 0 T', ∀ x, 0 < ρ (t, x))
    (hθ_pos : ∀ t ∈ Ioc 0 t₁, ∀ x, 0 < θ (t, x)) (hG : ∀ t ∈ Ioc 0 t₁, ∀ x, 0 ≤ pmGTildeRatio
      κ₂ a (κ₁ ^ (1 / a) * D) (pmPsiNeg κ₂ a (κ₁ ^ (1 / a) * D)) (κ₁ ^ (1 / a) * ρ (t, x))) :
    let s := κ₁ ^ (1 / a); let w := fun p ↦ pmWeightNeg κ₂ a (s * D) (s * ρ p) * (s * ρ p) * θ p
    ∀ t ∈ Icc 0 t₁, ∀ x, torusMin w 0 ≤ w (t, x) := by
  intro s w; have hs : 0 < s := Real.rpow_pos_of_pos hκ₁ _
  have hw' := ((hρ.mono hT').const_mul s).weight_mul (contDiffOn_pmWeightNeg (D := s * D) hκ₂ ha)
    (hθ.mono hT') fun t ht x ↦ mul_pos hs (hρ_pos t ht x)
  refine parabolic_min_principle_on_Icc hw' ht₁ fun t ht x hmin _ ↦ ?_
  have hco : t ∈ Ico 0 T' := ⟨ht.1.le, ht.2.trans_lt ht₁.2⟩; have hrp := mul_pos hs (hρ_pos t hco x)
  rw [timeDeriv_congr_interval hT' ⟨ht.1, ht.2.trans_lt ht₁.2⟩]
  refine nonneg_of_mul_nonneg_right ?_ hκ₂
  rw [porousMedia_weighted_pde_neg hκ₁ hκ₂ ha hρ hθ hPDE (Ico_subset_Ico_right hT' hco)
    (hρ_pos t hco x) (hθ_pos t ht x) (spaceGrad_eq_zero_of_isMinOn hmin),
    pmGTilde_pmWeightNeg hκ₂ ha hrp]
  exact add_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ha.le (hθ_pos t ht x).le)
    (pmLambdaTilde_pmPsiNeg_pos hκ₂ ha (mul_pos hs hD) hrp).le) hrp.le)
    (spaceLaplacian_nonneg_of_isMinOn hw' hco hmin))
    (mul_nonneg (mul_nonneg (pmWeightNeg_pos _ _ _ _).le (hG t ht x)) (sq_nonneg _))

private lemma weighted_pos_max_on_Icc {n : ℕ} {T T' t₁ κ₁ κ₂ a D : ℝ}
    {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (ha : 0 < a)
    (hD : 0 < D) (hρ : IsSmoothPeriodicField n T ρ) (hθ : IsSmoothPeriodicField n T θ)
    (hPDE : IsPorousMediaPDE n T κ₁ κ₂ (a + 1) (fun p ↦ a * D * θ p) ρ θ) (hT' : T' ≤ T)
    (ht₁ : t₁ ∈ Ico 0 T') (hρ_pos : ∀ t ∈ Ico 0 T', ∀ x, 0 < ρ (t, x))
    (hθ_pos : ∀ t ∈ Ioc 0 t₁, ∀ x, 0 < θ (t, x)) (hG : ∀ t ∈ Ioc 0 t₁, ∀ x, pmGTildeRatio
      κ₂ a (κ₁ ^ (1 / a) * D) (pmPsiPos κ₂ a (κ₁ ^ (1 / a) * D)) (κ₁ ^ (1 / a) * ρ (t, x)) ≤ 0) :
    let s := κ₁ ^ (1 / a); let w := fun p ↦ pmWeightPos κ₂ a (s * D) (s * ρ p) * (s * ρ p) * θ p
    ∀ t ∈ Icc 0 t₁, ∀ x, w (t, x) ≤ torusMax w 0 := by
  intro s w; have hs : 0 < s := Real.rpow_pos_of_pos hκ₁ _
  have hw' := ((hρ.mono hT').const_mul s).weight_mul (contDiffOn_pmWeightPos (D := s * D) hκ₂ ha)
    (hθ.mono hT') fun t ht x ↦ mul_pos hs (hρ_pos t ht x)
  refine parabolic_max_principle_on_Icc hw' ht₁ fun t ht x hmax _ ↦ ?_
  have hco : t ∈ Ico 0 T' := ⟨ht.1.le, ht.2.trans_lt ht₁.2⟩; have hrp := mul_pos hs (hρ_pos t hco x)
  rw [timeDeriv_congr_interval hT' ⟨ht.1, ht.2.trans_lt ht₁.2⟩]
  refine nonpos_of_mul_nonpos_right ?_ hκ₂
  rw [porousMedia_weighted_pde_pos hκ₁ hκ₂ ha hρ hθ hPDE (Ico_subset_Ico_right hT' hco)
    (hρ_pos t hco x) (hθ_pos t ht x) (spaceGrad_eq_zero_of_isMaxOn hmax),
    pmGTilde_pmWeightPos hκ₂ ha hrp]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (mul_nonneg (mul_nonneg ha.le
    (hθ_pos t ht x).le) (pmLambdaTilde_pmPsiPos_pos hκ₂ ha (mul_pos hs hD) hrp).le) hrp.le)
    (spaceLaplacian_nonpos_of_isMaxOn hw' hco hmax)) (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (pmWeightPos_pos _ _ _ _).le (hG t ht x)) (sq_nonneg _))

private lemma spaceLaplacian_theta_mul_rpow_ge_of_isMinOn {n : ℕ} {T a : ℝ}
    {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (ha : 0 < a) (hρ : IsSmoothPeriodicField n T ρ) (hθ : IsSmoothPeriodicField n T θ)
    (ht : t ∈ Ico 0 T) (hmin : IsMinOn (fun y ↦ ρ (t, y)) univ x)
    (hρ_pos : 0 < ρ (t, x)) (hθ_pos : 0 < θ (t, x)) :
    ρ (t, x) ^ (a + 1) * spaceLaplacian θ t x ≤
      spaceLaplacian (fun p ↦ θ p * (ρ p) ^ (a + 1)) t x := by
  have hρ2 := ((hρ.contDiff_space ht).contDiffAt (x := x)).of_le (m := 2) (by simp)
  have hθ2 := ((hθ.contDiff_space ht).contDiffAt (x := x)).of_le (m := 2) (by simp)
  have hgrad0 : ∇ (fun y ↦ ρ (t, y)) x = 0 :=
    spaceGrad_apply ρ t x ▸ spaceGrad_eq_zero_of_isMinOn hmin
  have hlap_ra1 : 0 ≤ Δ (fun y ↦ ρ (t, y) ^ (a + 1)) x := by
    rw [laplacian_rpow_add_one_at hρ2 hρ_pos, hgrad0, norm_zero, sq, mul_zero, mul_zero, zero_add,
      ← spaceLaplacian_apply]
    exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hρ_pos.le a))
      (spaceLaplacian_nonneg_of_isMinOn hρ ht hmin)
  rw [spaceLaplacian_apply (fun p ↦ θ p * (ρ p) ^ (a + 1)) t x, hθ2.laplacian_fun_mul
    (contDiffAt_rpow_comp hρ2 hρ_pos), gradient_rpow_const_at_mm (hρ.differentiableAt_space ht x)
    hρ_pos, hgrad0, smul_zero, inner_zero_right, mul_zero, add_zero, ← spaceLaplacian_apply θ t x]
  linarith [mul_nonneg hθ_pos.le hlap_ra1]

/-- **Porous media high-density temperature lower bounds ( Part I,
`main.tex:754-758`, `1002-1009`).**
For `ρ(t, x) > ρbar`, `θ` remains strictly positive on `[0, T) × ℝⁿ` and satisfies positive lower
bounds on `ρ^(a+1) θ`, `ρ exp(-(κ₁ a / (κ₂(a+1))) ρ^a) θ`, `exp(-(κ₁ / κ₂) ρ^a) θ`, and an
absolute lower bound `θ ≥ θ_min > 0`. -/
theorem porousMedia_maxMin_highDensity {n : ℕ} {T κ₁ κ₂ a D : ℝ}
    (hT : 0 < T) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (ha : 0 < a) (hD : 0 < D) :
    ∃ ρbar : ℝ, 0 < ρbar ∧
      ∀ {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ},
        IsSmoothPeriodicField n T ρ → IsSmoothPeriodicField n T θ →
        IsPorousMediaPDE n T κ₁ κ₂ (a + 1) (fun p ↦ a * D * θ p) ρ θ →
        (∀ x, 0 < θ (0, x)) →
        (∀ t ∈ Ico 0 T, ∀ x, ρbar < ρ (t, x)) →
        (∀ t ∈ Ico 0 T, ∀ x, 0 < θ (t, x)) ∧
          ∃ c₁ c₂ c₂' θ_min : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₂' ∧ 0 < θ_min ∧
            ∀ t ∈ Ico 0 T, ∀ x,
              c₁ ≤ ρ (t, x) ^ (a + 1) * θ (t, x) ∧
              c₂ ≤ ρ (t, x) * Real.exp (-((κ₁ * a / (κ₂ * (a + 1))) * ρ (t, x) ^ a)) *
                θ (t, x) ∧
              c₂' ≤ Real.exp (-((κ₁ / κ₂) * ρ (t, x) ^ a)) * θ (t, x) ∧
              max (c₁ * ρ (t, x) ^ (-a - 1))
                (c₂ * ρ (t, x) ^ (-1 : ℝ) *
                  Real.exp ((κ₁ * a / (κ₂ * (a + 1))) * ρ (t, x) ^ a)) ≤ θ (t, x) ∧
              θ_min ≤ θ (t, x) := by
  let s : ℝ := κ₁ ^ (1 / a); have hs : 0 < s := Real.rpow_pos_of_pos hκ₁ _
  have hsa : s ^ a = κ₁ := rpow_inv_cancel_mm hκ₁.le ha.ne'
  have hsa1 : s ^ (a + 1) = κ₁ * s := by rw [rpow_add_one_mm hs a, hsa]
  obtain ⟨R, _, hR⟩ := exists_pmGTildeRatio_pos_large hκ₂ ha (mul_pos hs hD)
  refine ⟨max R 1 / s, div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hs,
    fun {ρ θ} hρ hθ hPDE hθ0 hρ_gt ↦ ?_⟩
  have hr_gtR t ht x := (le_max_left R 1).trans_lt ((div_lt_iff₀' hs).mp (hρ_gt t ht x))
  have hr_ge1 t ht x := ((le_max_right R 1).trans_lt ((div_lt_iff₀' hs).mp (hρ_gt t ht x))).le
  have hρ_pos t (ht : t ∈ Ico 0 T) x : 0 < ρ (t, x) :=
    pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (hr_ge1 t ht x)) hs.le
  let wPos p := pmWeightPos κ₂ a (s * D) (s * ρ p) * (s * ρ p) * θ p
  let wNeg p := pmWeightNeg κ₂ a (s * D) (s * ρ p) * (s * ρ p) * θ p
  have hwPos0 := weighted_torusMin_pos hT le_rfl hs
    (contDiffOn_pmWeightPos (D := s * D) hκ₂ ha) (pmWeightPos_pos _ _ _) hρ hθ hρ_pos hθ0
  have hwNeg0 := weighted_torusMin_pos hT le_rfl hs
    (contDiffOn_pmWeightNeg (D := s * D) hκ₂ ha) (pmWeightNeg_pos _ _ _) hρ hθ hρ_pos hθ0
  have minPos {t₁} (ht₁ : t₁ ∈ Ico 0 T) (hθp : ∀ t ∈ Ioc 0 t₁, ∀ x, 0 < θ (t, x)) :=
    weighted_pos_min_on_Icc hκ₁ hκ₂ ha hD hρ hθ hPDE le_rfl ht₁ hρ_pos hθp fun t ht y ↦
      (hR _ (hr_gtR t ⟨ht.1.le, ht.2.trans_lt ht₁.2⟩ y)).1.le
  have hθ_pos : ∀ t ∈ Ico 0 T, ∀ x, 0 < θ (t, x) := bootstrap_Ico (fun t ↦ ∀ x, 0 < θ (t, x)) hθ0
    (fun t ht hpos ↦ isSmoothPeriodicField_pos_open hθ ht hpos) fun t₁ ht₁ hprev x ↦
      endpoint_theta_pos_of_weighted (contDiffOn_pmWeightPos (D := s * D) hκ₂ ha)
        (pmWeightPos_pos _ _ _) hρ hθ ht₁ hs x (hρ_pos t₁ ⟨ht₁.1.le, ht₁.2⟩ x) hwPos0
        fun s₀ hs₀ ↦ minPos ⟨hs₀.1.le, hs₀.2.trans ht₁.2⟩ (fun t ht y ↦ hprev t
          ⟨ht.1.le, ht.2.trans_lt hs₀.2⟩ y) s₀ (right_mem_Icc.mpr hs₀.1.le) x
  obtain ⟨_, Cp, _, hCp, hPos_bd⟩ := exists_pmWeightPos_bounds_large hκ₂ ha (mul_pos hs hD)
  obtain ⟨Cn, hCn, hNeg_bd⟩ := exists_pmWeightNeg_upper_large hκ₂ ha (mul_pos hs hD)
  let c₁ := torusMin wPos 0 / (Cp * (κ₁ * s)); let c₂' := torusMin wNeg 0 / Cn; let c₂ := c₂' / s
  refine ⟨hθ_pos, c₁, c₂, c₂', c₂', div_pos hwPos0 (by positivity),
    div_pos (div_pos hwNeg0 hCn) hs, div_pos hwNeg0 hCn, div_pos hwNeg0 hCn, fun t ht x ↦ ?_⟩
  have hρtx := hρ_pos t ht x; have hθtx := hθ_pos t ht x; have hsr1 := hr_ge1 t ht x
  have hwPos_le := minPos ht (fun u hu y ↦ hθ_pos u ⟨hu.1.le, hu.2.trans_lt ht.2⟩ y) t
    (right_mem_Icc.mpr ht.1) x
  have hwNeg_le := weighted_neg_min_on_Icc hκ₁ hκ₂ ha hD hρ hθ hPDE le_rfl ht hρ_pos
    (fun u hu y ↦ hθ_pos u ⟨hu.1.le, hu.2.trans_lt ht.2⟩ y) (fun u hu y ↦
      (hR _ (hr_gtR u ⟨hu.1.le, hu.2.trans_lt ht.2⟩ y)).2.le) t (right_mem_Icc.mpr ht.1) x
  have hc₁ : c₁ ≤ ρ (t, x) ^ (a + 1) * θ (t, x) := by
    have hpow : (s * ρ (t, x)) ^ a * (s * ρ (t, x)) = κ₁ * s * ρ (t, x) ^ (a + 1) := by
      rw [← rpow_add_one_mm (mul_pos hs hρtx) a, Real.mul_rpow hs.le hρtx.le, hsa1]
    exact (div_le_iff₀' (by positivity : 0 < Cp * (κ₁ * s))).mpr (hwPos_le.trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hPos_bd (s * ρ (t, x)) hsr1).2
        (mul_pos hs hρtx).le) hθtx.le).trans_eq (by linear_combination (Cp * θ (t, x)) * hpow)))
  have hc₂' : c₂' ≤ Real.exp (-((κ₁ / κ₂) * ρ (t, x) ^ a)) * θ (t, x) :=
    (div_le_iff₀' hCn).mpr (hwNeg_le.trans ((mul_le_mul_of_nonneg_right
      (hNeg_bd (s * ρ (t, x)) hsr1) hθtx.le).trans_eq (by rw [show (1 / κ₂) * (s * ρ (t, x)) ^ a =
        (κ₁ / κ₂) * ρ (t, x) ^ a by rw [Real.mul_rpow hs.le hρtx.le, hsa]; ring]; ring)))
  have hc₂ : c₂ ≤ ρ (t, x) * Real.exp (-((κ₁ * a / (κ₂ * (a + 1))) * ρ (t, x) ^ a)) * θ (t, x) :=
    ((mul_le_mul_of_nonneg_left hc₂' (by positivity : 0 ≤ 1 / s)).trans (mul_le_mul
      ((div_le_iff₀' hs).mpr hsr1) (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right (show κ₁ * a / (κ₂ * (a + 1)) ≤ κ₁ / κ₂ from
          (div_le_div_iff₀ (by positivity) hκ₂).mpr (by nlinarith [mul_pos hκ₁ hκ₂]))
          (Real.rpow_nonneg hρtx.le a)))) hθtx.le) (by positivity) hρtx.le)).trans_eq'
      (by dsimp [c₂]; ring) |>.trans_eq (by ring)
  let α := (κ₁ * a / (κ₂ * (a + 1))) * ρ (t, x) ^ a
  have hmax : max (c₁ * ρ (t, x) ^ (-a - 1)) (c₂ * ρ (t, x) ^ (-1 : ℝ) * Real.exp α) ≤
      θ (t, x) := max_le ((mul_le_mul_of_nonneg_right hc₁ (Real.rpow_nonneg hρtx.le _)).trans_eq
    (by rw [mul_comm (ρ (t, x) ^ (a + 1)), mul_assoc, ← Real.rpow_add hρtx,
          show a + 1 + (-a - 1) = (0 : ℝ) by ring, Real.rpow_zero, mul_one]))
    (by rw [mul_assoc c₂]; refine (mul_le_mul_of_nonneg_right hc₂ (mul_nonneg
          (Real.rpow_nonneg hρtx.le (-1)) (Real.exp_pos α).le)).trans_eq ?_
        rw [Real.rpow_neg_one]; calc _ = (ρ (t, x) * (ρ (t, x))⁻¹) *
          (Real.exp (-α) * Real.exp α) * θ (t, x) := by ring
          _ = θ (t, x) := by rw [mul_inv_cancel₀ hρtx.ne', ← Real.exp_add, neg_add_cancel,
            Real.exp_zero, one_mul, one_mul])
  exact ⟨hc₁, hc₂, hc₂', hmax, hc₂'.trans ((mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (div_pos hκ₁ hκ₂).le (Real.rpow_nonneg hρtx.le a))))
    hθtx.le).trans_eq (one_mul _))⟩

private lemma porousMedia_maxMin_lowDensity_of_threshold {n : ℕ} {T κ₁ κ₂ a D r₀ : ℝ}
    (hT : 0 < T) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (ha : 0 < a) (hD : 0 < D)
    (hr₀ : ∀ r ∈ Ioo 0 r₀,
      pmGTildeRatio κ₂ a (κ₁ ^ (1 / a) * D) (pmPsiPos κ₂ a (κ₁ ^ (1 / a) * D)) r < 0 ∧
      0 < pmGTildeRatio κ₂ a (κ₁ ^ (1 / a) * D) (pmPsiNeg κ₂ a (κ₁ ^ (1 / a) * D)) r)
    {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : IsSmoothPeriodicField n T ρ) (hθ : IsSmoothPeriodicField n T θ)
    (hPDE : IsPorousMediaPDE n T κ₁ κ₂ (a + 1) (fun p ↦ a * D * θ p) ρ θ)
    (h0 : ∀ x, 0 < ρ (0, x) ∧ 0 < θ (0, x))
    (hρ_lt : ∀ t ∈ Ico 0 T, ∀ x, ρ (t, x) < min r₀ 1 / κ₁ ^ (1 / a)) :
    (∀ t ∈ Ico 0 T, ∀ x, 0 < ρ (t, x) ∧ 0 < θ (t, x)) ∧
      ∃ c₁ c₂ c₂' : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₂' ∧
        ∀ t ∈ Ico 0 T, ∀ x,
          θ (t, x) ≤ c₁ ∧
          c₂' ≤ ρ (t, x) ^ (a + 1) * θ (t, x) *
            Real.exp (D / (κ₁ * κ₂ * (a + 1)) * ρ (t, x) ^ (-a - 1)) ∧
          c₂ ≤ ρ (t, x) * θ (t, x) *
            Real.exp (D / (κ₁ * κ₂ * (a + 1)) * ρ (t, x) ^ (-a - 1)) ∧
          c₂ / c₁ ≤ ρ (t, x) *
            Real.exp (D / (κ₁ * κ₂ * (a + 1)) * ρ (t, x) ^ (-a - 1)) := by
  let s : ℝ := κ₁ ^ (1 / a); have hs : 0 < s := Real.rpow_pos_of_pos hκ₁ _
  have hsa : s ^ a = κ₁ := rpow_inv_cancel_mm hκ₁.le ha.ne'
  have hsa1 : s ^ (a + 1) = κ₁ * s := by rw [rpow_add_one_mm hs a, hsa]
  let ρunder := min r₀ 1 / s
  have hsρ_lt t (ht : t ∈ Ico 0 T) x := (lt_div_iff₀' hs).mp (hρ_lt t ht x)
  have hr_lt0 t (ht : t ∈ Ico 0 T) x := (hsρ_lt t ht x).trans_le (min_le_left _ _)
  have hr_le1 t (ht : t ∈ Ico 0 T) x := ((hsρ_lt t ht x).trans_le (min_le_right _ _)).le
  let wPos p := pmWeightPos κ₂ a (s * D) (s * ρ p) * (s * ρ p) * θ p
  let wNeg p := pmWeightNeg κ₂ a (s * D) (s * ρ p) * (s * ρ p) * θ p
  have minNeg {T' t₁} (hT' : T' ≤ T) (ht₁ : t₁ ∈ Ico 0 T')
      (hρp : ∀ t ∈ Ico 0 T', ∀ x, 0 < ρ (t, x)) (hθp : ∀ t ∈ Ioc 0 t₁, ∀ x, 0 < θ (t, x)) :=
    weighted_neg_min_on_Icc hκ₁ hκ₂ ha hD hρ hθ hPDE hT' ht₁ hρp hθp fun t ht y ↦
      (hr₀ _ ⟨mul_pos hs (hρp t (Ioo_subset_Ico_self ⟨ht.1, ht.2.trans_lt ht₁.2⟩) y),
        hr_lt0 t ⟨ht.1.le, (ht.2.trans_lt ht₁.2).trans_le hT'⟩ y⟩).2.le
  have hpos_all : ∀ t ∈ Ico 0 T, ∀ x, 0 < ρ (t, x) ∧ 0 < θ (t, x) := by
    refine bootstrap_pos_on_Ico hρ hθ h0 fun t₁ ht₁ hprev ↦ ?_
    obtain ⟨B, _, hB_bd⟩ := hθ.exists_bound_spaceLaplacian_on_Icc ⟨ht₁.1.le, ht₁.2⟩
    have hρ_t₁ : ∀ x, 0 < ρ (t₁, x) := hρ.pos_at_endpoint_of_deriv_ge_neg_mul ht₁
      (fun x ↦ (h0 x).1) (M := κ₁ * a * ρunder ^ a * B) fun t ht x hmin ↦ by
      have ht_T : t ∈ Ico 0 T := ⟨ht.1.le, ht.2.trans ht₁.2⟩
      have hρtx := (hprev t ⟨ht.1.le, ht.2⟩ x).1
      have hlap : -B * ρ (t, x) ^ (a + 1) ≤ spaceLaplacian (fun p ↦ θ p * (ρ p) ^ (a + 1)) t x :=
        ((mul_le_mul_of_nonneg_left (abs_le.mp (hB_bd t ⟨ht.1.le, ht.2.le⟩ x)).1
          (Real.rpow_nonneg hρtx.le _)).trans_eq' (by ring)).trans
          (spaceLaplacian_theta_mul_rpow_ge_of_isMinOn ha hρ hθ ht_T hmin hρtx
            (hprev t ⟨ht.1.le, ht.2⟩ x).2)
      rw [(isPorousMediaPDE_iff.mp hPDE t ht_T x).1, add_sub_cancel_right]
      have h1 : -(κ₁ * a * B * ρ (t, x) ^ a) * ρ (t, x) ≤
          κ₁ * a * spaceLaplacian (fun p ↦ θ p * (ρ p) ^ (a + 1)) t x :=
        (mul_le_mul_of_nonneg_left hlap (by positivity)).trans_eq'
          (by rw [rpow_add_one_mm hρtx a]; ring)
      linarith [h1, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        hρtx.le (hρ_lt t ht_T x).le ha.le) (by positivity : 0 ≤ κ₁ * a * B)) hρtx.le]
    exact fun x ↦ ⟨hρ_t₁ x, endpoint_theta_pos_of_weighted
      (contDiffOn_pmWeightNeg (D := s * D) hκ₂ ha) (pmWeightNeg_pos _ _ _) hρ hθ ht₁ hs x
      (hρ_t₁ x) (weighted_torusMin_pos ht₁.1 ht₁.2.le hs (contDiffOn_pmWeightNeg hκ₂ ha)
        (pmWeightNeg_pos _ _ _) hρ hθ (fun t ht y ↦ (hprev t ht y).1) (fun y ↦ (h0 y).2))
      fun s₀ hs₀ ↦ minNeg ht₁.2.le ⟨hs₀.1.le, hs₀.2⟩ (fun t ht y ↦ (hprev t ht y).1)
        (fun t ht y ↦ (hprev t ⟨ht.1.le, ht.2.trans_lt hs₀.2⟩ y).2) s₀
        (right_mem_Icc.mpr hs₀.1.le) x⟩
  have hρ_pos t (ht : t ∈ Ico 0 T) x := (hpos_all t ht x).1
  have hθ_pos t (ht : t ∈ Ico 0 T) x := (hpos_all t ht x).2
  have hwPos0 : 0 < torusMax wPos 0 := (mul_pos (mul_pos (pmWeightPos_pos _ _ _ _)
    (mul_pos hs (h0 0).1)) (h0 0).2).trans_le (le_torusMax ((hρ.const_mul s).weight_mul
      (contDiffOn_pmWeightPos (D := s * D) hκ₂ ha) hθ fun t ht x ↦ mul_pos hs (hρ_pos t ht x))
      (left_mem_Ico.mpr hT) 0)
  have hwNeg0 := weighted_torusMin_pos hT le_rfl hs
    (contDiffOn_pmWeightNeg (D := s * D) hκ₂ ha) (pmWeightNeg_pos _ _ _) hρ hθ hρ_pos
    fun y ↦ (h0 y).2
  obtain ⟨cp, _, hcp, _, hPos_bd⟩ := exists_pmWeightPos_bounds_small hκ₂ ha (mul_pos hs hD)
  obtain ⟨Cn, hCn, hNeg_bd⟩ := exists_pmWeightNeg_upper_small hκ₂ ha (mul_pos hs hD)
  let c₁ := torusMax wPos 0 / cp; let c₂' := torusMin wNeg 0 / (Cn * (κ₁ * s)); let c₂ := κ₁ * c₂'
  refine ⟨hpos_all, c₁, c₂, c₂', div_pos hwPos0 hcp, mul_pos hκ₁ (div_pos hwNeg0
    (by positivity)), div_pos hwNeg0 (by positivity), fun t ht x ↦ ?_⟩
  have hρtx := hρ_pos t ht x; have hθtx := hθ_pos t ht x
  have hsr_mem : s * ρ (t, x) ∈ Ioc 0 1 := ⟨mul_pos hs hρtx, hr_le1 t ht x⟩
  have hwPos_ge := weighted_pos_max_on_Icc hκ₁ hκ₂ ha hD hρ hθ hPDE le_rfl ht hρ_pos
    (fun u hu y ↦ hθ_pos u ⟨hu.1.le, hu.2.trans_lt ht.2⟩ y) (fun u hu y ↦ (hr₀ _ ⟨mul_pos hs
      (hρ_pos u ⟨hu.1.le, hu.2.trans_lt ht.2⟩ y), hr_lt0 u ⟨hu.1.le, hu.2.trans_lt ht.2⟩
        y⟩).1.le) t (right_mem_Icc.mpr ht.1) x
  have hwNeg_le := minNeg le_rfl ht hρ_pos
    (fun u hu y ↦ hθ_pos u ⟨hu.1.le, hu.2.trans_lt ht.2⟩ y) t (right_mem_Icc.mpr ht.1) x
  have hc₁ : θ (t, x) ≤ c₁ := (le_div_iff₀ hcp).mpr (by
    linarith [((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hPos_bd (s * ρ (t, x))
      hsr_mem).1 hsr_mem.1.le) hθtx.le).trans_eq' (by field_simp [hsr_mem.1.ne']) :
        cp * θ (t, x) ≤ wPos (t, x)).trans hwPos_ge])
  let β := D / (κ₁ * κ₂ * (a + 1)) * ρ (t, x) ^ (-a - 1)
  have hc₂' : c₂' ≤ ρ (t, x) ^ (a + 1) * θ (t, x) * Real.exp β := by
    have hs_neg : s ^ (-a - 1) = (κ₁ * s)⁻¹ := by
      rw [show (-a - 1 : ℝ) = -(a + 1) by ring, Real.rpow_neg hs.le, hsa1]
    have hexp : (s * D) / (κ₂ * (a + 1)) * (s * ρ (t, x)) ^ (-a - 1) = β := by
      rw [Real.mul_rpow hs.le hρtx.le, ← mul_assoc, hs_neg]
      dsimp [β]; field_simp [hs.ne', hκ₁.ne', hκ₂.ne', (by positivity : a + 1 ≠ 0)]
    exact (div_le_iff₀' (by positivity : 0 < Cn * (κ₁ * s))).mpr (hwNeg_le.trans
      ((mul_le_mul_of_nonneg_right (hNeg_bd (s * ρ (t, x)) hsr_mem) hθtx.le).trans_eq
        (by rw [hexp, Real.mul_rpow hs.le hρtx.le, hsa1]; ring)))
  have hc₂ : c₂ ≤ ρ (t, x) * θ (t, x) * Real.exp β := by
    have hsρa := Real.rpow_le_one hsr_mem.1.le (hr_le1 t ht x) ha.le
    rw [Real.mul_rpow hs.le hρtx.le, hsa] at hsρa
    have hρa1 : ρ (t, x) ^ (a + 1) ≤ κ₁⁻¹ * ρ (t, x) := by
      rw [rpow_add_one_mm hρtx a, ← one_div]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hκ₁).mpr hsρa) hρtx.le
    have hbd_κ : ρ (t, x) ^ (a + 1) * θ (t, x) * Real.exp β ≤
        κ₁⁻¹ * (ρ (t, x) * θ (t, x) * Real.exp β) :=
      ((mul_le_mul_of_nonneg_right hρa1 (mul_nonneg hθtx.le (Real.exp_pos β).le)).trans_eq'
        (by ring)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left (hc₂'.trans hbd_κ) hκ₁.le).trans_eq
      (by rw [← mul_assoc, mul_inv_cancel₀ hκ₁.ne', one_mul])
  exact ⟨hc₁, hc₂', hc₂, (div_le_iff₀' (div_pos hwPos0 hcp)).mpr (hc₂.trans
    ((mul_le_mul_of_nonneg_right hc₁ (mul_nonneg hρtx.le (Real.exp_pos _).le)).trans_eq'
      (by ring)))⟩

/-- **Porous media low-density estimates ( Part II, `main.tex:760-768`,
`1011-1015`).**
Repaired statement valid for all `κ₁ > 0`: when `ρ(t, x) < ρunder`, positivity of `(ρ, θ)` is
preserved on `[0, T)`, `θ` is bounded above by `c₁`, and the exponential lower bound holds with
rate `D / (κ₁ κ₂ (a + 1))`. -/
theorem porousMedia_maxMin_lowDensity {n : ℕ} {T κ₁ κ₂ a D : ℝ}
    (hT : 0 < T) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (ha : 0 < a) (hD : 0 < D) :
    ∃ ρunder : ℝ, 0 < ρunder ∧
      ∀ {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ},
        IsSmoothPeriodicField n T ρ → IsSmoothPeriodicField n T θ →
        IsPorousMediaPDE n T κ₁ κ₂ (a + 1) (fun p ↦ a * D * θ p) ρ θ →
        (∀ x, 0 < ρ (0, x) ∧ 0 < θ (0, x)) →
        (∀ t ∈ Ico 0 T, ∀ x, ρ (t, x) < ρunder) →
        (∀ t ∈ Ico 0 T, ∀ x, 0 < ρ (t, x) ∧ 0 < θ (t, x)) ∧
          ∃ c₁ c₂ c₂' : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₂' ∧
            ∀ t ∈ Ico 0 T, ∀ x,
              θ (t, x) ≤ c₁ ∧
              c₂' ≤ ρ (t, x) ^ (a + 1) * θ (t, x) *
                Real.exp (D / (κ₁ * κ₂ * (a + 1)) * ρ (t, x) ^ (-a - 1)) ∧
              c₂ ≤ ρ (t, x) * θ (t, x) *
                Real.exp (D / (κ₁ * κ₂ * (a + 1)) * ρ (t, x) ^ (-a - 1)) ∧
              c₂ / c₁ ≤ ρ (t, x) *
                Real.exp (D / (κ₁ * κ₂ * (a + 1)) * ρ (t, x) ^ (-a - 1)) := by
  obtain ⟨r₀, hr₀_pos, hr₀⟩ :=
    exists_pmGTildeRatio_pos_small_neg hκ₂ ha (mul_pos (Real.rpow_pos_of_pos hκ₁ _) hD)
  exact ⟨min r₀ 1 / κ₁ ^ (1 / a), div_pos (lt_min hr₀_pos zero_lt_one)
    (Real.rpow_pos_of_pos hκ₁ _), fun hρ hθ hPDE h0 hρ_lt ↦
    porousMedia_maxMin_lowDensity_of_threshold hT hκ₁ hκ₂ ha hD hr₀
      hρ hθ hPDE h0 hρ_lt⟩

/-- Literal low-density corollary `\eqref{lbdrho}` (`main.tex:760-768`) whenever `1 ≤ κ₁`. -/
theorem porousMedia_maxMin_lowDensity_of_one_le {n : ℕ} {T κ₁ κ₂ a D : ℝ}
    (hT : 0 < T) (hκ₁ : 1 ≤ κ₁) (hκ₂ : 0 < κ₂) (ha : 0 < a) (hD : 0 < D) :
    ∃ ρunder : ℝ, 0 < ρunder ∧
      ∀ {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ},
        IsSmoothPeriodicField n T ρ → IsSmoothPeriodicField n T θ →
        IsPorousMediaPDE n T κ₁ κ₂ (a + 1) (fun p ↦ a * D * θ p) ρ θ →
        (∀ x, 0 < ρ (0, x) ∧ 0 < θ (0, x)) →
        (∀ t ∈ Ico 0 T, ∀ x, ρ (t, x) < ρunder) →
        (∀ t ∈ Ico 0 T, ∀ x, 0 < ρ (t, x) ∧ 0 < θ (t, x)) ∧
          ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
            ∀ t ∈ Ico 0 T, ∀ x,
              θ (t, x) ≤ c₁ ∧
              c₂ ≤ ρ (t, x) * θ (t, x) *
                Real.exp (D / (κ₂ * (a + 1)) * ρ (t, x) ^ (-a - 1)) ∧
              c₂ / c₁ ≤ ρ (t, x) *
                Real.exp (D / (κ₂ * (a + 1)) * ρ (t, x) ^ (-a - 1)) := by
  obtain ⟨ρunder, hρunder, hmain⟩ :=
    porousMedia_maxMin_lowDensity hT (lt_of_lt_of_le zero_lt_one hκ₁) hκ₂ ha hD
  refine ⟨ρunder, hρunder, fun {ρ θ} hρ hθ hPDE h0 hlt ↦ ?_⟩
  obtain ⟨hpos, c₁, c₂, _, hc₁, hc₂, _, hbd⟩ := hmain hρ hθ hPDE h0 hlt
  refine ⟨hpos, c₁, c₂, hc₁, hc₂, fun t ht x ↦ ?_⟩
  rcases hbd t ht x with ⟨h1, _, h3, h4⟩
  have hρtx := (hpos t ht x).1; have hθtx := (hpos t ht x).2
  have hexp : Real.exp (D / (κ₁ * κ₂ * (a + 1)) * ρ (t, x) ^ (-a - 1)) ≤
      Real.exp (D / (κ₂ * (a + 1)) * ρ (t, x) ^ (-a - 1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hD.le
      (by positivity) ((le_mul_of_one_le_left (by positivity : 0 ≤ κ₂ * (a + 1)) hκ₁).trans_eq
        (by ring))) (Real.rpow_nonneg hρtx.le _))
  exact ⟨h1, h3.trans (mul_le_mul_of_nonneg_left hexp (mul_nonneg hρtx.le hθtx.le)),
    h4.trans (mul_le_mul_of_nonneg_left hexp hρtx.le)⟩

/-- Quantitative vanishing-density bound (`main.tex:776`): under the low-density exponential
lower bound, sufficiently small temperature forces density below any `ε > 0`. -/
theorem porousMedia_lowDensity_rho_lt_of_theta_lt {κ₁ κ₂ a D ρunder c₂ ε : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (ha : 0 < a) (hD : 0 < D) (hρu : 0 < ρunder)
    (hc₂ : 0 < c₂) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {r_val θ_val : ℝ}, 0 < r_val → r_val < ρunder → 0 < θ_val → θ_val < δ →
        c₂ ≤ r_val * θ_val * Real.exp (D / (κ₁ * κ₂ * (a + 1)) * r_val ^ (-a - 1)) →
        r_val < ε := by
  let β : ℝ := D / (κ₁ * κ₂ * (a + 1))
  refine ⟨c₂ / (ρunder * Real.exp (β * ε ^ (-a - 1))), div_pos hc₂
    (mul_pos hρu (Real.exp_pos _)), fun {r_val θ_val} hr0 hr_lt hθ0 hθ_lt hbd ↦
      by_contra fun h ↦ ?_⟩
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hε (le_of_not_gt h) (by linarith : (-a - 1 : ℝ) ≤ 0))
    (by positivity : 0 ≤ β))
  have hbad : r_val * θ_val * Real.exp (β * r_val ^ (-a - 1)) < c₂ := by
    rw [mul_assoc]; exact (mul_lt_mul' hr_lt.le ((mul_le_mul_of_nonneg_left hexp hθ0.le).trans_lt
      (mul_lt_mul_of_pos_right hθ_lt (Real.exp_pos _)))
      (mul_nonneg hθ0.le (Real.exp_pos _).le) hρu).trans_eq
      (by field_simp [hρu.ne', (Real.exp_pos _).ne'])
  linarith

/-- Vanishing-density limit (`main.tex:776`): in the low-density regime, if `θ` approaches `0`
along any filter of points in `[0, T) × ℝⁿ`, then `ρ` also approaches `0`. -/
theorem porousMedia_lowDensity_rho_tendsto_zero_of_theta {n : ℕ} {T κ₁ κ₂ a D : ℝ}
    (hT : 0 < T) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (ha : 0 < a) (hD : 0 < D) :
    ∃ ρunder : ℝ, 0 < ρunder ∧
      ∀ {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ},
        IsSmoothPeriodicField n T ρ → IsSmoothPeriodicField n T θ →
        IsPorousMediaPDE n T κ₁ κ₂ (a + 1) (fun p ↦ a * D * θ p) ρ θ →
        (∀ x, 0 < ρ (0, x) ∧ 0 < θ (0, x)) →
        (∀ t ∈ Ico 0 T, ∀ x, ρ (t, x) < ρunder) →
        ∀ {ι : Type*} {l : Filter ι} {t : ι → ℝ} {x : ι → EuclideanSpace ℝ (Fin n)},
          (∀ᶠ i in l, t i ∈ Ico 0 T) →
          Tendsto (fun i ↦ θ (t i, x i)) l (𝓝 0) →
          Tendsto (fun i ↦ ρ (t i, x i)) l (𝓝 0) := by
  obtain ⟨ρunder, hρunder, hmain⟩ := porousMedia_maxMin_lowDensity hT hκ₁ hκ₂ ha hD
  refine ⟨ρunder, hρunder, fun {ρ θ} hρ hθ hPDE h0 hlt {ι l t x} ht_ev hθ_lim ↦ ?_⟩
  obtain ⟨hpos, _, c₂, _, _, hc₂, _, hbd⟩ := hmain hρ hθ hPDE h0 hlt
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, himp⟩ := porousMedia_lowDensity_rho_lt_of_theta_lt hκ₁ hκ₂ ha hD hρunder hc₂ hε
  filter_upwards [ht_ev, hθ_lim.eventually (Iio_mem_nhds hδ)] with i hti hθi
  have hr0 := (hpos (t i) hti (x i)).1
  simpa [Real.dist_eq, abs_of_pos hr0] using
    himp hr0 (hlt (t i) hti (x i)) (hpos (t i) hti (x i)).2 hθi (hbd (t i) hti (x i)).2.2.1

/-- Monotonicity of the left-hand side of `\eqref{lbdrho}` (`main.tex:772`): for `β > 0` and
`a > 0`, the map `r ↦ r * exp(β * r ^ (-a - 1))` is strictly decreasing on
`(0, (β * (a + 1)) ^ (1 / (a + 1))]`. -/
theorem strictAntiOn_lowDensity_lhs {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    StrictAntiOn (fun r : ℝ ↦ r * Real.exp (β * r ^ (-a - 1)))
      (Ioc 0 ((β * (a + 1)) ^ (1 / (a + 1)))) := by
  let Rcrit : ℝ := (β * (a + 1)) ^ (1 / (a + 1))
  let g : ℝ → ℝ := fun r ↦ r * Real.exp (β * r ^ (-a - 1))
  have hg_cont : ContinuousOn g (Ioc 0 Rcrit) :=
    continuousOn_id.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (continuousOn_id.rpow continuousOn_const fun r (hr : r ∈ Ioc 0 Rcrit) ↦
        Or.inl hr.1.ne')))
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 Rcrit) hg_cont fun r hr ↦ ?_
  rw [interior_Ioc] at hr
  have hr0 : 0 < r := hr.1
  have hpow_lt : r ^ (a + 1) < β * (a + 1) := by
    have h1 := Real.rpow_lt_rpow hr0.le hr.2 (by positivity : 0 < a + 1)
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity),
      Real.rpow_one] at h1
  have hfac_neg : 1 - β * (a + 1) * r ^ (-a - 1) < 0 := by
    have hmul : 1 < β * (a + 1) * r ^ (-a - 1) := by
      rw [show (-a - 1 : ℝ) = -(a + 1) by ring, Real.rpow_neg hr0.le,
        ← div_eq_mul_inv, one_lt_div (Real.rpow_pos_of_pos hr0 _)]
      exact hpow_lt
    linarith
  have hd_pow : HasDerivAt (fun s : ℝ ↦ s ^ (-a - 1)) ((-a - 1) * r ^ (-a - 2)) r := by
    simpa [show (-a - 1 - 1 : ℝ) = -a - 2 by ring] using
      Real.hasDerivAt_rpow_const (p := -a - 1) (Or.inl hr0.ne')
  have hd_g : HasDerivAt g (1 * Real.exp (β * r ^ (-a - 1)) +
      r * (Real.exp (β * r ^ (-a - 1)) * (β * ((-a - 1) * r ^ (-a - 2))))) r :=
    (hasDerivAt_id r).mul ((hd_pow.const_mul β).exp)
  have hderiv_eq : 1 * Real.exp (β * r ^ (-a - 1)) +
      r * (Real.exp (β * r ^ (-a - 1)) * (β * ((-a - 1) * r ^ (-a - 2)))) =
      Real.exp (β * r ^ (-a - 1)) * (1 - β * (a + 1) * r ^ (-a - 1)) := by
    have hpow2 : r * r ^ (-a - 2) = r ^ (-a - 1) := by
      calc r * r ^ (-a - 2) = r ^ (1 : ℝ) * r ^ (-a - 2) := by rw [Real.rpow_one]
        _ = r ^ (1 + (-a - 2)) := (Real.rpow_add hr0 1 (-a - 2)).symm
        _ = r ^ (-a - 1) := by ring_nf
    calc 1 * Real.exp (β * r ^ (-a - 1)) +
          r * (Real.exp (β * r ^ (-a - 1)) * (β * ((-a - 1) * r ^ (-a - 2))))
        = Real.exp (β * r ^ (-a - 1)) * (1 - β * (a + 1) * (r * r ^ (-a - 2))) := by ring
      _ = Real.exp (β * r ^ (-a - 1)) * (1 - β * (a + 1) * r ^ (-a - 1)) := by rw [hpow2]
  rw [hd_g.deriv, hderiv_eq]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) hfac_neg

/-- **Self-maintaining low-density regime (`main.tex:771-776`).** Given positive initial
temperature bounds `θ_lo ≤ θ(0, x) ≤ θ_hi`, sufficiently small positive initial density
`ρ(0, x) ≤ ρ₀` traps `ρ(t, x) < ρ₁ < ρunder` for the entire existence time `[0, T)`, making all
low-density conclusions of `porousMedia_maxMin_lowDensity` hold without a priori assumptions on
`t > 0`. -/
theorem porousMedia_lowDensity_selfMaintaining {n : ℕ} {T κ₁ κ₂ a D θ_lo θ_hi : ℝ}
    (hT : 0 < T) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (ha : 0 < a) (hD : 0 < D)
    (hθ_lo : 0 < θ_lo) (hθ_lohi : θ_lo ≤ θ_hi) :
    ∃ ρ₀ ρ₁ : ℝ, 0 < ρ₀ ∧ ρ₀ < ρ₁ ∧
      ∀ {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ},
        IsSmoothPeriodicField n T ρ → IsSmoothPeriodicField n T θ →
        IsPorousMediaPDE n T κ₁ κ₂ (a + 1) (fun p ↦ a * D * θ p) ρ θ →
        (∀ x, 0 < ρ (0, x) ∧ ρ (0, x) ≤ ρ₀) →
        (∀ x, θ_lo ≤ θ (0, x) ∧ θ (0, x) ≤ θ_hi) →
        (∀ t ∈ Ico 0 T, ∀ x, 0 < ρ (t, x) ∧ ρ (t, x) < ρ₁ ∧ 0 < θ (t, x)) ∧
          ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
            ∀ t ∈ Ico 0 T, ∀ x,
              θ (t, x) ≤ c₁ ∧
              c₂ ≤ ρ (t, x) * θ (t, x) *
                Real.exp (D / (κ₁ * κ₂ * (a + 1)) * ρ (t, x) ^ (-a - 1)) := by
  let s : ℝ := κ₁ ^ (1 / a); have hs : 0 < s := Real.rpow_pos_of_pos hκ₁ _
  have hsa : s ^ a = κ₁ := rpow_inv_cancel_mm hκ₁.le ha.ne'
  have hsa1 : s ^ (a + 1) = κ₁ * s := by rw [rpow_add_one_mm hs a, hsa]
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_pmGTildeRatio_pos_small_neg hκ₂ ha (mul_pos hs hD)
  let ρunder := min r₀ 1 / s
  have hρunder : 0 < ρunder := div_pos (lt_min hr₀_pos zero_lt_one) hs
  let β : ℝ := D / (κ₁ * κ₂ * (a + 1))
  have hβ : 0 < β := by positivity
  let ρ₁ : ℝ := ρunder / 2
  have hρ₁ : 0 < ρ₁ := half_pos hρunder
  have hρ₁_lt : ρ₁ < ρunder := half_lt_self hρunder
  obtain ⟨cp, Cp, hcp, hCp, hPos_bd⟩ := exists_pmWeightPos_bounds_small hκ₂ ha (mul_pos hs hD)
  obtain ⟨cn, hcn, hNeg_low⟩ := exists_pmWeightNeg_lower_small hκ₂ ha (mul_pos hs hD)
  obtain ⟨Cn, hCn, hNeg_up⟩ := exists_pmWeightNeg_upper_small hκ₂ ha (mul_pos hs hD)
  have hθ_hi : 0 < θ_hi := lt_of_lt_of_le hθ_lo hθ_lohi
  let Kconst : ℝ := (cp * cn * κ₁ * θ_lo * β) / (2 * Cn * Cp * θ_hi)
  have hKconst : 0 < Kconst := by positivity
  let Ltarget : ℝ := (ρ₁ * Real.exp (β * ρ₁ ^ (-a - 1))) / Kconst
  let Bexp : ℝ := max 1 Ltarget + 1
  have hBexp_gt : 1 < Bexp := by linarith [le_max_left 1 Ltarget]
  have hlogB : 0 < Real.log Bexp := Real.log_pos hBexp_gt
  let ρ₀ : ℝ := min (ρ₁ / 2) ((β / (2 * Real.log Bexp)) ^ (1 / (a + 1)))
  have hρ₀ : 0 < ρ₀ := lt_min (half_pos hρ₁) (by positivity)
  have hρ₀_lt_ρ₁ : ρ₀ < ρ₁ := (min_le_left _ _).trans_lt (half_lt_self hρ₁)
  refine ⟨ρ₀, ρ₁, hρ₀, hρ₀_lt_ρ₁, fun {ρ θ} hρ hθ hPDE hρ0 hθ0 ↦ ?_⟩
  let wPos p := pmWeightPos κ₂ a (s * D) (s * ρ p) * (s * ρ p) * θ p
  let wNeg p := pmWeightNeg κ₂ a (s * D) (s * ρ p) * (s * ρ p) * θ p
  have hsr₀_le1 : ∀ x, s * ρ (0, x) ∈ Ioc 0 1 := fun x ↦ ⟨mul_pos hs (hρ0 x).1,
    ((mul_le_mul_of_nonneg_left ((hρ0 x).2.trans hρ₀_lt_ρ₁.le |>.trans hρ₁_lt.le) hs.le).trans
      (by dsimp [ρunder]; rw [mul_div_cancel₀ _ hs.ne'])).trans (min_le_right _ _)⟩
  have hwPos0_le : torusMax wPos 0 ≤ Cp * θ_hi := by
    rw [torusMax_apply]
    refine csSup_le (range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_
    have hbd1 := (hPos_bd (s * ρ (0, x)) (hsr₀_le1 x)).2
    have hwp : pmWeightPos κ₂ a (s * D) (s * ρ (0, x)) * (s * ρ (0, x)) ≤ Cp :=
      (mul_le_mul_of_nonneg_right hbd1 (hsr₀_le1 x).1.le).trans_eq
        (by field_simp [hs.ne', (hρ0 x).1.ne'])
    rw [← hx]; exact mul_le_mul hwp (hθ0 x).2 (lt_of_lt_of_le hθ_lo (hθ0 x).1).le hCp.le
  have hK_ineq : ∀ x,
      Kconst * Bexp ≤ (cp * cn * κ₁ * θ_lo / (Cn * Cp * θ_hi)) *
        (ρ (0, x) ^ (a + 1) * Real.exp (β * ρ (0, x) ^ (-a - 1))) := by
    intro x
    have hr0x := (hρ0 x).1
    have hpow_le : ρ (0, x) ^ (a + 1) ≤ ρ₀ ^ (a + 1) :=
      Real.rpow_le_rpow hr0x.le (hρ0 x).2 (by positivity)
    have hρ₀_pow : ρ₀ ^ (a + 1) ≤ β / (2 * Real.log Bexp) := by
      have h1 := Real.rpow_le_rpow hρ₀.le (min_le_right _ _) (by positivity : 0 ≤ a + 1)
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity),
        Real.rpow_one] at h1
    have hexp_ge1 : Real.log Bexp ≤ (β / 2) * ρ (0, x) ^ (-a - 1) := by
      rw [show (-a - 1 : ℝ) = -(a + 1) by ring, Real.rpow_neg hr0x.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hr0x _)]
      calc Real.log Bexp * ρ (0, x) ^ (a + 1)
          ≤ Real.log Bexp * (β / (2 * Real.log Bexp)) :=
            mul_le_mul_of_nonneg_left (hpow_le.trans hρ₀_pow) hlogB.le
        _ = β / 2 := by field_simp [hlogB.ne']
    have hBexp_le : Bexp ≤ Real.exp ((β / 2) * ρ (0, x) ^ (-a - 1)) := by
      rw [← Real.exp_log (lt_trans zero_lt_one hBexp_gt)]
      exact Real.exp_le_exp.mpr hexp_ge1
    have hhalf_le : β / 2 ≤ ρ (0, x) ^ (a + 1) * Real.exp ((β / 2) * ρ (0, x) ^ (-a - 1)) := by
      have hlin := Real.add_one_le_exp ((β / 2) * ρ (0, x) ^ (-a - 1))
      have hy : (β / 2) * ρ (0, x) ^ (-a - 1) ≤ Real.exp ((β / 2) * ρ (0, x) ^ (-a - 1)) := by
        linarith
      calc β / 2 = ρ (0, x) ^ (a + 1) * ((β / 2) * ρ (0, x) ^ (-a - 1)) := by
            rw [mul_left_comm, show (-a - 1 : ℝ) = -(a + 1) by ring, ← Real.rpow_add hr0x,
              add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ ρ (0, x) ^ (a + 1) * Real.exp ((β / 2) * ρ (0, x) ^ (-a - 1)) :=
            mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg hr0x.le _)
    have hprod_le : (β / 2) * Bexp ≤ ρ (0, x) ^ (a + 1) * Real.exp (β * ρ (0, x) ^ (-a - 1)) := by
      rw [show β * ρ (0, x) ^ (-a - 1) = (β / 2) * ρ (0, x) ^ (-a - 1) +
        (β / 2) * ρ (0, x) ^ (-a - 1) by ring, Real.exp_add, ← mul_assoc]
      exact mul_le_mul hhalf_le hBexp_le (lt_trans zero_lt_one hBexp_gt).le
        (mul_nonneg (Real.rpow_nonneg hr0x.le _) (Real.exp_pos _).le)
    calc Kconst * Bexp = (cp * cn * κ₁ * θ_lo / (Cn * Cp * θ_hi)) * ((β / 2) * Bexp) := by
          dsimp [Kconst]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod_le (by positivity)
  have hwNeg0_ge : Kconst * Bexp * (Cn * s * (Cp * θ_hi / cp)) ≤ torusMin wNeg 0 := by
    rw [torusMin_apply]
    refine le_csInf (range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_
    have hr0x := (hρ0 x).1
    have hlow := hNeg_low (s * ρ (0, x)) (hsr₀_le1 x)
    have hexp : (s * D) / (κ₂ * (a + 1)) * (s * ρ (0, x)) ^ (-a - 1) =
        β * ρ (0, x) ^ (-a - 1) := by
      have hs_neg : s ^ (-a - 1) = (κ₁ * s)⁻¹ := by
        rw [show (-a - 1 : ℝ) = -(a + 1) by ring, Real.rpow_neg hs.le, hsa1]
      rw [Real.mul_rpow hs.le hr0x.le, ← mul_assoc, hs_neg]
      dsimp [β]; field_simp [hs.ne', hκ₁.ne', hκ₂.ne', (by positivity : a + 1 ≠ 0)]
    have h1 := hK_ineq x
    have hval : Kconst * Bexp * (Cn * Cp * θ_hi) / (cp * cn * κ₁ * θ_lo) ≤
        ρ (0, x) ^ (a + 1) * Real.exp (β * ρ (0, x) ^ (-a - 1)) := by
      have hc0 : 0 < cp * cn * κ₁ * θ_lo / (Cn * Cp * θ_hi) := by positivity
      calc Kconst * Bexp * (Cn * Cp * θ_hi) / (cp * cn * κ₁ * θ_lo)
          = (Kconst * Bexp) / (cp * cn * κ₁ * θ_lo / (Cn * Cp * θ_hi)) := by
            field_simp [hcp.ne', hcn.ne', hκ₁.ne', hθ_lo.ne', hCn.ne', hCp.ne', hθ_hi.ne']
        _ ≤ _ := (div_le_iff₀' hc0).mpr h1
    rw [← hx]
    calc Kconst * Bexp * (Cn * s * (Cp * θ_hi / cp))
        = cn * (κ₁ * s) * θ_lo *
            (Kconst * Bexp * (Cn * Cp * θ_hi) / (cp * cn * κ₁ * θ_lo)) := by
          field_simp [hcp.ne', hcn.ne', hκ₁.ne', hs.ne', hθ_lo.ne', hCn.ne', hCp.ne', hθ_hi.ne']
      _ ≤ cn * (κ₁ * s) * θ_lo * (ρ (0, x) ^ (a + 1) * Real.exp (β * ρ (0, x) ^ (-a - 1))) :=
          mul_le_mul_of_nonneg_left hval (by positivity)
      _ ≤ pmWeightNeg κ₂ a (s * D) (s * ρ (0, x)) * (s * ρ (0, x)) * θ (0, x) := by
          have hlow' : cn * (κ₁ * s) *
              (ρ (0, x) ^ (a + 1) * Real.exp (β * ρ (0, x) ^ (-a - 1))) ≤
              pmWeightNeg κ₂ a (s * D) (s * ρ (0, x)) * (s * ρ (0, x)) := by
            calc cn * (κ₁ * s) * (ρ (0, x) ^ (a + 1) * Real.exp (β * ρ (0, x) ^ (-a - 1)))
                = cn * (s * ρ (0, x)) ^ (a + 1) *
                    Real.exp (s * D / (κ₂ * (a + 1)) * (s * ρ (0, x)) ^ (-a - 1)) := by
                  rw [Real.mul_rpow hs.le hr0x.le, hsa1, hexp]; ring
              _ ≤ pmWeightNeg κ₂ a (s * D) (s * ρ (0, x)) * (s * ρ (0, x)) := hlow
          exact (mul_le_mul hlow' (hθ0 x).1 hθ_lo.le
            (le_trans (by positivity) hlow)).trans_eq' (by ring)
  have htrap : ∀ t ∈ Ico 0 T, ∀ x, ρ (t, x) < ρ₁ := by
    by_contra! hbad
    rcases hbad with ⟨t_bad, ht_bad, x_bad, hge_bad⟩
    let B : Set ℝ := {t ∈ Ico 0 T | ρ₁ ≤ torusMax ρ t}
    have ht_bad_mem : t_bad ∈ B :=
      ⟨ht_bad, hge_bad.trans (le_torusMax hρ ht_bad x_bad)⟩
    have hB_ne : B.Nonempty := ⟨t_bad, ht_bad_mem⟩
    have hB_bdd : BddBelow B := ⟨0, fun _ hb ↦ hb.1.1⟩
    let t₁ := sInf B
    have ht₁_nonneg : 0 ≤ t₁ := le_csInf hB_ne fun _ hb ↦ hb.1.1
    have ht₁_lt : t₁ < T := (csInf_le hB_bdd ht_bad_mem).trans_lt ht_bad.2
    have ht₁_Ico : t₁ ∈ Ico 0 T := ⟨ht₁_nonneg, ht₁_lt⟩
    have ht₁_max : ρ₁ ≤ torusMax ρ t₁ := by
      by_contra hlt
      push Not at hlt
      have hopen : IsOpen {t : Ico 0 T | torusMax ρ t.1 < ρ₁} :=
        isOpen_Iio.preimage ((continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_torusMax hρ)).congr fun s ↦ rfl)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen ⟨t₁, ht₁_Ico⟩ hlt
      have hge_sInf : t₁ + δ ≤ t₁ := le_csInf hB_ne fun b hb ↦ by
        by_contra hb_lt
        have hb_mem : (⟨b, hb.1⟩ : Ico 0 T) ∈ Metric.ball ⟨t₁, ht₁_Ico⟩ δ := by
          change |b - t₁| < δ
          rw [abs_of_nonneg (sub_nonneg.mpr (csInf_le hB_bdd hb))]
          linarith
        exact hb.2.not_gt (hball hb_mem)
      linarith
    have ht₁_pos : 0 < t₁ := by
      refine lt_of_le_of_ne ht₁_nonneg fun h0 ↦ ?_
      have hmax0 : torusMax ρ 0 ≤ ρ₀ := by
        rw [torusMax_apply]
        exact csSup_le (range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ (hρ0 x).2
      linarith [h0 ▸ ht₁_max]
    have hρ_lt_t₁ : ∀ t ∈ Ico 0 t₁, ∀ x, ρ (t, x) < ρ₁ := by
      intro t ht x
      by_contra hge
      have hle : t₁ ≤ t := csInf_le hB_bdd
        ⟨⟨ht.1, ht.2.trans ht₁_lt⟩,
          (not_lt.mp hge).trans (le_torusMax hρ ⟨ht.1, ht.2.trans ht₁_lt⟩ x)⟩
      exact ht.2.not_ge hle
    have hρ_lt_under_t₁ : ∀ t ∈ Ico 0 t₁, ∀ x, ρ (t, x) < ρunder := fun t ht x ↦
      (hρ_lt_t₁ t ht x).trans hρ₁_lt
    have hpos_t₁ : ∀ t ∈ Ico 0 t₁, ∀ x, 0 < ρ (t, x) ∧ 0 < θ (t, x) := by
      refine bootstrap_pos_on_Ico (hρ.mono ht₁_lt.le) (hθ.mono ht₁_lt.le)
        (fun x ↦ ⟨(hρ0 x).1, lt_of_lt_of_le hθ_lo (hθ0 x).1⟩) fun s₁ hs₁ hprev ↦ ?_
      obtain ⟨Bθ, _, hBθ⟩ :=
        (hθ.mono ht₁_lt.le).exists_bound_spaceLaplacian_on_Icc ⟨hs₁.1.le, hs₁.2⟩
      have hρ_s₁ : ∀ x, 0 < ρ (s₁, x) := (hρ.mono ht₁_lt.le).pos_at_endpoint_of_deriv_ge_neg_mul
        hs₁ (fun x ↦ (hρ0 x).1) (M := κ₁ * a * ρunder ^ a * Bθ) fun t ht x hmin ↦ by
        have ht_T : t ∈ Ico 0 T := ⟨ht.1.le, (ht.2.trans hs₁.2).trans ht₁_lt⟩
        have hρtx := (hprev t ⟨ht.1.le, ht.2⟩ x).1
        have hlap : -Bθ * ρ (t, x) ^ (a + 1) ≤
            spaceLaplacian (fun p ↦ θ p * (ρ p) ^ (a + 1)) t x :=
          ((mul_le_mul_of_nonneg_left (abs_le.mp (hBθ t ⟨ht.1.le, ht.2.le⟩ x)).1
            (Real.rpow_nonneg hρtx.le _)).trans_eq' (by ring)).trans
            (spaceLaplacian_theta_mul_rpow_ge_of_isMinOn ha hρ hθ ht_T hmin hρtx
              (hprev t ⟨ht.1.le, ht.2⟩ x).2)
        rw [timeDeriv_congr_interval ht₁_lt.le ⟨ht.1, ht.2.trans hs₁.2⟩,
          (isPorousMediaPDE_iff.mp hPDE t ht_T x).1, add_sub_cancel_right]
        have h1 : -(κ₁ * a * Bθ * ρ (t, x) ^ a) * ρ (t, x) ≤
            κ₁ * a * spaceLaplacian (fun p ↦ θ p * (ρ p) ^ (a + 1)) t x :=
          (mul_le_mul_of_nonneg_left hlap (by positivity)).trans_eq'
            (by rw [rpow_add_one_mm hρtx a]; ring)
        linarith [h1, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hρtx.le (hρ_lt_under_t₁ t ⟨ht.1.le, ht.2.trans hs₁.2⟩ x).le ha.le)
          (by positivity : 0 ≤ κ₁ * a * Bθ)) hρtx.le]
      have hwNeg0_pos : 0 < torusMin wNeg 0 :=
        weighted_torusMin_pos hs₁.1 (hs₁.2.le.trans ht₁_lt.le) hs
          (contDiffOn_pmWeightNeg (D := s * D) hκ₂ ha) (pmWeightNeg_pos _ _ _) hρ hθ
          (fun t ht y ↦ (hprev t ht y).1) (fun y ↦ lt_of_lt_of_le hθ_lo (hθ0 y).1)
      exact fun x ↦ ⟨hρ_s₁ x, endpoint_theta_pos_of_weighted
        (contDiffOn_pmWeightNeg (D := s * D) hκ₂ ha) (pmWeightNeg_pos _ _ _) hρ hθ
        ⟨hs₁.1, hs₁.2.trans ht₁_lt⟩ hs x (hρ_s₁ x) hwNeg0_pos fun s₀ hs₀ ↦
        weighted_neg_min_on_Icc hκ₁ hκ₂ ha hD hρ hθ hPDE (hs₁.2.le.trans ht₁_lt.le)
          ⟨hs₀.1.le, hs₀.2⟩ (fun t ht y ↦ (hprev t ht y).1)
          (fun t ht y ↦ (hprev t ⟨ht.1.le, ht.2.trans_lt hs₀.2⟩ y).2)
          (fun t ht y ↦ (hr₀ _ ⟨mul_pos hs (hprev t ⟨ht.1.le, ht.2.trans_lt hs₀.2⟩ y).1,
            (lt_div_iff₀' hs).mp (hρ_lt_under_t₁ t
              ⟨ht.1.le, (ht.2.trans_lt hs₀.2).trans hs₁.2⟩ y) |>.trans_le
              (min_le_left _ _)⟩).2.le) s₀ (right_mem_Icc.mpr hs₀.1.le) x⟩
    obtain ⟨x₁, hx₁⟩ := exists_eq_torusMax hρ ht₁_Ico
    have hρ_t₁_ge : ρ₁ ≤ ρ (t₁, x₁) := hx₁ ▸ ht₁_max
    have hρ_t₁_le : ρ (t₁, x₁) ≤ ρ₁ := by
      have hlim : Tendsto (fun t ↦ ρ (t, x₁)) (𝓝[Ioo 0 t₁] t₁) (𝓝 (ρ (t₁, x₁))) :=
        (hρ.continuousOn_time x₁ t₁ ht₁_Ico).mono_left
          (nhdsWithin_mono _ (Ioo_subset_Ico_self.trans (Ico_subset_Ico_right ht₁_lt.le)))
      have hne : (𝓝[Ioo 0 t₁] t₁).NeBot := by
        rw [show Ioo 0 t₁ = Iio t₁ ∩ Ioi 0 from Set.ext fun _ ↦ and_comm,
          nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht₁_pos))]
        exact nhdsLT_neBot t₁
      exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦
        (hρ_lt_t₁ t ⟨ht.1.le, ht.2⟩ x₁).le)
    have hρ_t₁_eq : ρ (t₁, x₁) = ρ₁ := le_antisymm hρ_t₁_le hρ_t₁_ge
    have hratio_on : ∀ t ∈ Ioo 0 t₁,
        Kconst * Bexp ≤ ρ (t, x₁) * Real.exp (β * ρ (t, x₁) ^ (-a - 1)) := by
      intro t ht
      have ht_co : t ∈ Ico 0 t₁ := ⟨ht.1.le, ht.2⟩
      have hwPos_t := weighted_pos_max_on_Icc hκ₁ hκ₂ ha hD hρ hθ hPDE ht₁_lt.le ht_co
        (fun u hu y ↦ (hpos_t₁ u hu y).1)
        (fun u hu y ↦ (hpos_t₁ u ⟨hu.1.le, hu.2.trans_lt ht.2⟩ y).2)
        (fun u hu y ↦ (hr₀ _ ⟨mul_pos hs (hpos_t₁ u ⟨hu.1.le, hu.2.trans_lt ht.2⟩ y).1,
          (lt_div_iff₀' hs).mp (hρ_lt_under_t₁ u ⟨hu.1.le, hu.2.trans_lt ht.2⟩ y) |>.trans_le
            (min_le_left _ _)⟩).1.le) t (right_mem_Icc.mpr ht.1.le) x₁
      have hwNeg_t := weighted_neg_min_on_Icc hκ₁ hκ₂ ha hD hρ hθ hPDE ht₁_lt.le ht_co
        (fun u hu y ↦ (hpos_t₁ u hu y).1)
        (fun u hu y ↦ (hpos_t₁ u ⟨hu.1.le, hu.2.trans_lt ht.2⟩ y).2)
        (fun u hu y ↦ (hr₀ _ ⟨mul_pos hs (hpos_t₁ u ⟨hu.1.le, hu.2.trans_lt ht.2⟩ y).1,
          (lt_div_iff₀' hs).mp (hρ_lt_under_t₁ u ⟨hu.1.le, hu.2.trans_lt ht.2⟩ y) |>.trans_le
            (min_le_left _ _)⟩).2.le) t (right_mem_Icc.mpr ht.1.le) x₁
      have hρtx := (hpos_t₁ t ht_co x₁).1; have hθtx := (hpos_t₁ t ht_co x₁).2
      have hsr_mem : s * ρ (t, x₁) ∈ Ioc 0 1 := ⟨mul_pos hs hρtx,
        ((mul_le_mul_of_nonneg_left (hρ_lt_under_t₁ t ht_co x₁).le hs.le).trans_eq
          (by dsimp [ρunder]; rw [mul_div_cancel₀ _ hs.ne'])).trans (min_le_right _ _)⟩
      have hθ_ub : θ (t, x₁) ≤ Cp * θ_hi / cp := (le_div_iff₀ hcp).mpr (by
        have h1 : cp * θ (t, x₁) ≤ wPos (t, x₁) :=
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hPos_bd (s * ρ (t, x₁)) hsr_mem).1 hsr_mem.1.le) hθtx.le).trans_eq'
            (by field_simp [hsr_mem.1.ne']))
        exact (mul_comm _ _).le.trans (h1.trans (hwPos_t.trans hwPos0_le)))
      have hs_neg : s ^ (-a - 1) = (κ₁ * s)⁻¹ := by
        rw [show (-a - 1 : ℝ) = -(a + 1) by ring, Real.rpow_neg hs.le, hsa1]
      have hexp : (s * D) / (κ₂ * (a + 1)) * (s * ρ (t, x₁)) ^ (-a - 1) =
          β * ρ (t, x₁) ^ (-a - 1) := by
        rw [Real.mul_rpow hs.le hρtx.le, ← mul_assoc, hs_neg]
        dsimp [β]; field_simp [hs.ne', hκ₁.ne', hκ₂.ne', (by positivity : a + 1 ≠ 0)]
      have hρa1 : ρ (t, x₁) ^ (a + 1) ≤ κ₁⁻¹ * ρ (t, x₁) := by
        have hsρa := Real.rpow_le_one hsr_mem.1.le hsr_mem.2 ha.le
        rw [Real.mul_rpow hs.le hρtx.le, hsa] at hsρa
        rw [rpow_add_one_mm hρtx a, ← one_div]
        exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hκ₁).mpr hsρa) hρtx.le
      have hneg_ub : wNeg (t, x₁) ≤ Cn * s * θ (t, x₁) *
          (ρ (t, x₁) * Real.exp (β * ρ (t, x₁) ^ (-a - 1))) := by
        have h1 : wNeg (t, x₁) ≤ Cn * (κ₁ * s) * ρ (t, x₁) ^ (a + 1) * θ (t, x₁) *
            Real.exp (β * ρ (t, x₁) ^ (-a - 1)) :=
          (mul_le_mul_of_nonneg_right (hNeg_up (s * ρ (t, x₁)) hsr_mem) hθtx.le).trans_eq
            (by rw [hexp, Real.mul_rpow hs.le hρtx.le, hsa1]; ring)
        calc wNeg (t, x₁) ≤ Cn * (κ₁ * s) * θ (t, x₁) * Real.exp (β * ρ (t, x₁) ^ (-a - 1)) *
              ρ (t, x₁) ^ (a + 1) := by linarith
          _ ≤ Cn * (κ₁ * s) * θ (t, x₁) * Real.exp (β * ρ (t, x₁) ^ (-a - 1)) *
              (κ₁⁻¹ * ρ (t, x₁)) :=
            mul_le_mul_of_nonneg_left hρa1 (by positivity)
          _ = Cn * s * θ (t, x₁) * (ρ (t, x₁) * Real.exp (β * ρ (t, x₁) ^ (-a - 1))) := by
            field_simp [hκ₁.ne']
      have hθ_lb : Cn * s * θ (t, x₁) ≤ Cn * s * (Cp * θ_hi / cp) :=
        mul_le_mul_of_nonneg_left hθ_ub (by positivity)
      have hprod_ge : torusMin wNeg 0 ≤ Cn * s * (Cp * θ_hi / cp) *
          (ρ (t, x₁) * Real.exp (β * ρ (t, x₁) ^ (-a - 1))) :=
        hwNeg_t.trans (hneg_ub.trans (mul_le_mul_of_nonneg_right hθ_lb (by positivity)))
      exact le_of_mul_le_mul_right ((hwNeg0_ge.trans hprod_ge).trans_eq (mul_comm _ _))
        (by positivity : 0 < Cn * s * (Cp * θ_hi / cp))
    have hlim_rhs : Tendsto (fun t ↦ ρ (t, x₁) * Real.exp (β * ρ (t, x₁) ^ (-a - 1)))
        (𝓝[Ioo 0 t₁] t₁) (𝓝 (ρ₁ * Real.exp (β * ρ₁ ^ (-a - 1)))) := by
      have hcont_r := (hρ.continuousOn_time x₁ t₁ ht₁_Ico).mono_left
        (nhdsWithin_mono _ (Ioo_subset_Ico_self.trans (Ico_subset_Ico_right ht₁_lt.le)))
      dsimp only at hcont_r; rw [hρ_t₁_eq] at hcont_r
      exact hcont_r.mul (Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds.mul (hcont_r.rpow tendsto_const_nhds (Or.inl hρ₁.ne')))))
    have hne : (𝓝[Ioo 0 t₁] t₁).NeBot := by
      rw [show Ioo 0 t₁ = Iio t₁ ∩ Ioi 0 from Set.ext fun _ ↦ and_comm,
        nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht₁_pos))]
      exact nhdsLT_neBot t₁
    have hcontra : Kconst * Bexp ≤ ρ₁ * Real.exp (β * ρ₁ ^ (-a - 1)) :=
      ge_of_tendsto hlim_rhs (eventually_nhdsWithin_of_forall hratio_on)
    have hlt_Bexp : ρ₁ * Real.exp (β * ρ₁ ^ (-a - 1)) < Kconst * Bexp := by
      calc ρ₁ * Real.exp (β * ρ₁ ^ (-a - 1)) = Kconst * Ltarget := by
            dsimp [Ltarget]; field_simp [hKconst.ne']
        _ ≤ Kconst * max 1 Ltarget := mul_le_mul_of_nonneg_left (le_max_right _ _) hKconst.le
        _ < Kconst * Bexp := mul_lt_mul_of_pos_left (by dsimp [Bexp]; linarith) hKconst
    linarith
  obtain ⟨hpos_all, c₁, c₂, _, hc₁, hc₂, _, hbd⟩ :=
    porousMedia_maxMin_lowDensity_of_threshold hT hκ₁ hκ₂ ha hD hr₀
      hρ hθ hPDE (fun x ↦ ⟨(hρ0 x).1, lt_of_lt_of_le hθ_lo (hθ0 x).1⟩)
      (fun t ht x ↦ (htrap t ht x).trans hρ₁_lt)
  exact ⟨fun t ht x ↦ ⟨(hpos_all t ht x).1, htrap t ht x, (hpos_all t ht x).2⟩,
    c₁, c₂, hc₁, hc₂, fun t ht x ↦ ⟨(hbd t ht x).1, (hbd t ht x).2.2.1⟩⟩

private lemma isPorousMediaPDE_const {n : ℕ} {T κ₁ κ₂ a D c₁ c₂ : ℝ} :
    let ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ c₁
    let θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ c₂
    IsSmoothPeriodicField n T ρ ∧ IsSmoothPeriodicField n T θ ∧
      IsPorousMediaPDE n T κ₁ κ₂ (a + 1) (fun p ↦ a * D * θ p) ρ θ := by
  refine ⟨isSmoothPeriodicField_const c₁, isSmoothPeriodicField_const c₂,
    isPorousMediaPDE_iff.mpr fun t ht x ↦ ?_⟩
  have ht_c v : timeDeriv (Ico 0 T) (fun _ : ℝ × EuclideanSpace ℝ (Fin n) ↦ v) t x = 0 := by
    rw [timeDeriv_apply]; exact (hasDerivAt_const t v).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ico 0 T t ht)
  have hg_c v s y : spaceGrad (fun _ : ℝ × EuclideanSpace ℝ (Fin n) ↦ v) s y = 0 := by
    rw [spaceGrad_apply, TauCeti.gradient_eq_zero_iff]; exact fderiv_const_apply v
  have hd_z u (hu : ∀ p : ℝ × EuclideanSpace ℝ (Fin n), u p = 0) : spaceDiv u t x = 0 := by
    rw [spaceDiv_apply, TauCeti.PDE.pointwiseDiv_apply, show (fun y ↦ u (t, y)) = fun _ ↦ 0
      from funext fun y ↦ hu (t, y), fderiv_const_apply, ContinuousLinearMap.toLinearMap_zero,
      map_zero]
  simp only [add_sub_cancel_right]
  exact ⟨by rw [ht_c _, ← spaceDiv_spaceGrad, hd_z _ fun p ↦ hg_c _ p.1 p.2, mul_zero], by
    rw [ht_c _, hd_z _ fun _ ↦ by rw [hg_c, smul_zero], hd_z _ fun _ ↦ by rw [hg_c, smul_zero],
      hd_z _ fun _ ↦ by rw [hg_c, smul_zero]]; ring⟩

/-- Joint satisfiability witness for the high-density hypotheses in
`porousMedia_maxMin_highDensity`. -/
theorem porousMedia_highDensity_nonvacuous {n : ℕ} {T κ₁ κ₂ a D ρbar : ℝ}
    (hρbar : 0 < ρbar) :
    ∃ ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
      IsSmoothPeriodicField n T ρ ∧ IsSmoothPeriodicField n T θ ∧
      IsPorousMediaPDE n T κ₁ κ₂ (a + 1) (fun p ↦ a * D * θ p) ρ θ ∧
      (∀ x, 0 < θ (0, x)) ∧ (∀ t ∈ Ico 0 T, ∀ x, 0 < ρ (t, x) ∧ ρbar < ρ (t, x)) :=
  let ⟨hρ, hθ, hPDE⟩ := isPorousMediaPDE_const (n := n) (T := T) (κ₁ := κ₁) (κ₂ := κ₂)
    (a := a) (D := D) (c₁ := ρbar + 1) (c₂ := 1)
  ⟨_, _, hρ, hθ, hPDE, fun _ ↦ zero_lt_one, fun _ _ _ ↦ ⟨by linarith, by linarith⟩⟩

/-- Joint satisfiability witness for the low-density hypotheses in
`porousMedia_maxMin_lowDensity`. -/
theorem porousMedia_lowDensity_nonvacuous {n : ℕ} {T κ₁ κ₂ a D ρunder : ℝ}
    (hρunder : 0 < ρunder) :
    ∃ ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
      IsSmoothPeriodicField n T ρ ∧ IsSmoothPeriodicField n T θ ∧
      IsPorousMediaPDE n T κ₁ κ₂ (a + 1) (fun p ↦ a * D * θ p) ρ θ ∧
      (∀ x, 0 < ρ (0, x) ∧ 0 < θ (0, x)) ∧ (∀ t ∈ Ico 0 T, ∀ x, ρ (t, x) < ρunder) :=
  let ⟨hρ, hθ, hPDE⟩ := isPorousMediaPDE_const (n := n) (T := T) (κ₁ := κ₁) (κ₂ := κ₂)
    (a := a) (D := D) (c₁ := ρunder / 2) (c₂ := 1)
  ⟨_, _, hρ, hθ, hPDE, fun _ ↦ ⟨half_pos hρunder, zero_lt_one⟩, fun _ _ _ ↦ half_lt_self hρunder⟩

end Papers.arxiv_2011_07192
