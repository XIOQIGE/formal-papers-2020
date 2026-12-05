module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tudor Giurgica-Tiron, Iordanis Kerenidis,
   Farrokh Labib, Anupam Prakash, William Zeng, "Low depth algorithms for quantum amplitude
   estimation", arXiv:2012.03348, https://arxiv.org/abs/2012.03348, DOI:
   https://doi.org/10.22331/q-2022-06-27-745. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power-Law Amplitude Estimation: Fisher Information, Tradeoffs, and Depolarizing Noise

Formalizes the Fisher information analysis, power-law schedule resource bounds, and depolarizing
noise bounds of Section 2 (`main.tex:294–441`) of `arXiv:2012.03348`:

- **Proposition 2.2 (`propf`, `main.tex:328–341`)**:
  for a depth-`m` amplitude amplification Bernoulli measurement with `α = cos² θ` and
  `β = cos²((2m + 1) θ)`, both the score-variance Fisher information (`propf_fisherInfo_var`) and
  the negative expected second derivative of the log-likelihood
  (`propf_fisherInfo_neg_expected_deriv2`) equal `(2m + 1)² / (α (1 - α))`.
- **Power-law schedule tradeoffs (`AE:pls`, Theorem 2.3 resource bounds, `main.tex:352–380`)**:
  for `m_k = ⌊k^{(1-β)/(2β)}⌋` and `K = max(⌈ε^{-2β}⌉, ⌈log(1/ε)⌉)`, explicit non-asymptotic and
  small-`ε` scaling bounds showing maximum depth `D = Θ(ε^{-(1-β)})`, total oracle calls
  `N = Θ(N_shot ε^{-(1+β)})`, tradeoff `N D = Θ(N_shot ε^{-2})`, and total Fisher information
  `I_f(α) = Θ(N_shot ε^{-2} / (α (1 - α)))`.
- **Noisy power-law analysis (Section 2.3, `main.tex:415–441`)**:
  exact noisy Fisher information (`noisy_bernoulli_fisherInfo_eq`, `main.tex:418`), finite
  Cramér–Rao inequality (`cramer_rao_finite`), uniform noisy Fisher upper bound
  `I_f(α) ≤ C(β, θ) N_shot γ^{-2/(1-β)}` (`noisy_powerLaw_fisherInfo_upper_bound`, `cramer`),
  and **Proposition 2.5 (`prop:pwl_exponent_noise`, `main.tex:437–441`)**
  (`optimal_powerLaw_exponent_noise`).
-/

public section

namespace Papers.arxiv_2012_03348

open Finset Filter

section FisherInformation

/-- Log-likelihood `l(x, α) = x log p(α) + (1 - x) log(1 - p(α))` of a parameterized Bernoulli
family `p : ℝ → ℝ` (`main.tex:298, 333`). -/
noncomputable def bernoulliLogLik (p : ℝ → ℝ) (x : Bool) (α : ℝ) : ℝ :=
  if x then Real.log (p α) else Real.log (1 - p α)

/-- Score function `l'(x, α) = ∂l(x, α)/∂α` of a parameterized Bernoulli family (`main.tex:298`). -/
noncomputable def bernoulliScore (p : ℝ → ℝ) (x : Bool) (α : ℝ) : ℝ :=
  deriv (bernoulliLogLik p x) α

/-- Second partial derivative `l''(x, α) = ∂²l(x, α)/∂α²` of the Bernoulli log-likelihood. -/
noncomputable def bernoulliLogLikDeriv2 (p : ℝ → ℝ) (x : Bool) (α : ℝ) : ℝ :=
  deriv (bernoulliScore p x) α

/-- Fisher information `I_f(α) = E[l'(X, α)²]` (which equals `Var[l'(X, α)]` since `E[l'] = 0`,
`main.tex:300`) of a parameterized Bernoulli family `p : ℝ → ℝ`. -/
noncomputable def bernoulliFisherInfo (p : ℝ → ℝ) (α : ℝ) : ℝ :=
  p α * bernoulliScore p true α ^ 2 + (1 - p α) * bernoulliScore p false α ^ 2

/-- Negative expected second derivative `-E[l''(X, α)]` of a parameterized Bernoulli family
(`main.tex:300`). -/
noncomputable def bernoulliNegExpectedDeriv2 (p : ℝ → ℝ) (α : ℝ) : ℝ :=
  -(p α * bernoulliLogLikDeriv2 p true α + (1 - p α) * bernoulliLogLikDeriv2 p false α)

theorem bernoulliScore_true_eq {p : ℝ → ℝ} {α p' : ℝ}
    (hp : HasDerivAt p p' α) (hp0 : p α ≠ 0) :
    bernoulliScore p true α = p' / p α := by
  have hfun : bernoulliLogLik p true = fun u ↦ Real.log (p u) := by
    ext u; simp [bernoulliLogLik]
  rw [bernoulliScore, hfun]
  exact (hp.log hp0).deriv

theorem bernoulliScore_false_eq {p : ℝ → ℝ} {α p' : ℝ}
    (hp : HasDerivAt p p' α) (hp1 : 1 - p α ≠ 0) :
    bernoulliScore p false α = -p' / (1 - p α) := by
  have hfun : bernoulliLogLik p false = fun u ↦ Real.log (1 - p u) := by
    ext u; simp [bernoulliLogLik]
  rw [bernoulliScore, hfun]
  exact ((hp.const_sub 1).log hp1).deriv

/-- The Bernoulli score has expectation zero: `E[l'(X, α)] = 0`. -/
theorem bernoulliScore_expect_zero {p : ℝ → ℝ} {α p' : ℝ}
    (hp : HasDerivAt p p' α) (hp0 : p α ≠ 0) (hp1 : 1 - p α ≠ 0) :
    p α * bernoulliScore p true α + (1 - p α) * bernoulliScore p false α = 0 := by
  rw [bernoulliScore_true_eq hp hp0, bernoulliScore_false_eq hp hp1]
  field_simp
  ring

/-- General formula for the Fisher information of a differentiable Bernoulli family:
`I_f(α) = p'(α)² / (p(α) (1 - p(α)))`. -/
theorem bernoulliFisherInfo_eq {p : ℝ → ℝ} {α p' : ℝ}
    (hp : HasDerivAt p p' α) (hp0 : p α ≠ 0) (hp1 : 1 - p α ≠ 0) :
    bernoulliFisherInfo p α = p' ^ 2 / (p α * (1 - p α)) := by
  rw [bernoulliFisherInfo, bernoulliScore_true_eq hp hp0, bernoulliScore_false_eq hp hp1]
  field_simp
  ring

/-- Equivalence of the variance and negative-second-derivative definitions of Fisher information
(`main.tex:300`) for twice-differentiable Bernoulli families. -/
theorem bernoulliNegExpectedDeriv2_eq {p : ℝ → ℝ} {α p' p'' : ℝ}
    (hdiff : ∀ᶠ u in nhds α, DifferentiableAt ℝ p u ∧ p u ≠ 0 ∧ 1 - p u ≠ 0)
    (hp : HasDerivAt p p' α) (hp2 : HasDerivAt (deriv p) p'' α)
    (hp0 : p α ≠ 0) (hp1 : 1 - p α ≠ 0) :
    bernoulliNegExpectedDeriv2 p α = p' ^ 2 / (p α * (1 - p α)) := by
  have hscore_t : bernoulliScore p true =ᶠ[nhds α] fun u ↦ deriv p u / p u := by
    filter_upwards [hdiff] with u hu
    exact bernoulliScore_true_eq hu.1.hasDerivAt hu.2.1
  have hscore_f : bernoulliScore p false =ᶠ[nhds α] fun u ↦ -deriv p u / (1 - p u) := by
    filter_upwards [hdiff] with u hu
    exact bernoulliScore_false_eq hu.1.hasDerivAt hu.2.2
  have hd_t : bernoulliLogLikDeriv2 p true α = (p'' * p α - p' * p') / (p α) ^ 2 := by
    rw [bernoulliLogLikDeriv2, hscore_t.deriv_eq]
    have hdiv := hp2.div hp hp0
    rw [hp.deriv] at hdiv
    exact hdiv.deriv
  have hd_f : bernoulliLogLikDeriv2 p false α =
      (-p'' * (1 - p α) - p' * p') / (1 - p α) ^ 2 := by
    rw [bernoulliLogLikDeriv2, hscore_f.deriv_eq]
    have hsub : HasDerivAt (fun u ↦ 1 - p u) (-p') α := hp.const_sub 1
    have hdiv := hp2.neg.div hsub hp1
    simp only [Pi.neg_apply, hp.deriv] at hdiv
    have heq : (-p'' * (1 - p α) - -p' * -p') / (1 - p α) ^ 2 =
        (-p'' * (1 - p α) - p' * p') / (1 - p α) ^ 2 := by ring
    exact hdiv.deriv.trans heq
  rw [bernoulliNegExpectedDeriv2, hd_t, hd_f]
  field_simp
  ring

/-- Success probability `β(α) = cos²((2m + 1) arccos(√α))` for depth `m` as a function of
`α = cos² θ` (`main.tex:329`). -/
noncomputable def groverProbOfAlpha (m : ℕ) (α : ℝ) : ℝ :=
  Real.cos ((2 * (m : ℝ) + 1) * Real.arccos (Real.sqrt α)) ^ 2

private theorem hasDerivAt_arccos_sqrt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasDerivAt (fun u ↦ Real.arccos (Real.sqrt u)) (-(1 / (2 * Real.sqrt (α * (1 - α))))) α := by
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt α)) α :=
    Real.hasDerivAt_sqrt (ne_of_gt hα0)
  have hsq_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hsq_lt : Real.sqrt α < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have harccos : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - (Real.sqrt α) ^ 2))) (Real.sqrt α) :=
    Real.hasDerivAt_arccos (by linarith) (ne_of_lt hsq_lt)
  have hcomp := harccos.comp α hsqrt
  have hval : -(1 / Real.sqrt (1 - (Real.sqrt α) ^ 2)) * (1 / (2 * Real.sqrt α)) =
      -(1 / (2 * Real.sqrt (α * (1 - α)))) := by
    rw [Real.sq_sqrt (le_of_lt hα0), Real.sqrt_mul (le_of_lt hα0)]
    have h1 : Real.sqrt α ≠ 0 := ne_of_gt hsq_pos
    have h2 : Real.sqrt (1 - α) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    field_simp
  rwa [hval] at hcomp

private theorem hasDerivAt_groverProbOfAlpha (m : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasDerivAt (groverProbOfAlpha m)
      ((2 * (m : ℝ) + 1) * Real.sin (2 * (2 * (m : ℝ) + 1) * Real.arccos (Real.sqrt α)) /
        (2 * Real.sqrt (α * (1 - α)))) α := by
  set M : ℝ := 2 * (m : ℝ) + 1
  have hθ := hasDerivAt_arccos_sqrt hα0 hα1
  have hMθ : HasDerivAt (fun u ↦ M * Real.arccos (Real.sqrt u))
      (M * -(1 / (2 * Real.sqrt (α * (1 - α))))) α := hθ.const_mul M
  have hcos : HasDerivAt (fun u ↦ Real.cos (M * Real.arccos (Real.sqrt u)))
      (-Real.sin (M * Real.arccos (Real.sqrt α)) * (M * -(1 / (2 * Real.sqrt (α * (1 - α)))))) α :=
    hMθ.cos
  have hsq : HasDerivAt (groverProbOfAlpha m)
      (2 * Real.cos (M * Real.arccos (Real.sqrt α)) *
        (-Real.sin (M * Real.arccos (Real.sqrt α)) *
          (M * -(1 / (2 * Real.sqrt (α * (1 - α))))))) α := by
    have hm := hcos.mul hcos
    have hfun : ((fun u ↦ Real.cos (M * Real.arccos (Real.sqrt u))) *
        fun u ↦ Real.cos (M * Real.arccos (Real.sqrt u))) = groverProbOfAlpha m := by
      ext u; simp [groverProbOfAlpha, M, sq]
    rw [hfun] at hm
    convert hm using 1
    ring
  have hsin2 : 2 * Real.cos (M * Real.arccos (Real.sqrt α)) *
      Real.sin (M * Real.arccos (Real.sqrt α)) =
      Real.sin (2 * M * Real.arccos (Real.sqrt α)) := by
    have h := Real.sin_two_mul (M * Real.arccos (Real.sqrt α))
    have harg : 2 * (M * Real.arccos (Real.sqrt α)) = 2 * M * Real.arccos (Real.sqrt α) := by ring
    rw [harg] at h
    linarith
  have hval : 2 * Real.cos (M * Real.arccos (Real.sqrt α)) *
      (-Real.sin (M * Real.arccos (Real.sqrt α)) * (M * -(1 / (2 * Real.sqrt (α * (1 - α)))))) =
      M * Real.sin (2 * M * Real.arccos (Real.sqrt α)) / (2 * Real.sqrt (α * (1 - α))) := by
    have h2 : 2 * Real.cos (M * Real.arccos (Real.sqrt α)) *
        (-Real.sin (M * Real.arccos (Real.sqrt α)) * (M * -(1 / (2 * Real.sqrt (α * (1 - α)))))) =
        (2 * Real.cos (M * Real.arccos (Real.sqrt α)) *
          Real.sin (M * Real.arccos (Real.sqrt α))) *
          (M / (2 * Real.sqrt (α * (1 - α)))) := by ring
    rw [h2, hsin2]
    ring
  rwa [hval] at hsq

private theorem arccos_sqrt_cos_sq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) :
    Real.arccos (Real.sqrt (Real.cos θ ^ 2)) = θ := by
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  rw [Real.sqrt_sq (le_of_lt hcos_pos), Real.arccos_cos (le_of_lt hθ0) (by linarith)]

private theorem cos_sq_mem_Ioo {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) :
    0 < Real.cos θ ^ 2 ∧ Real.cos θ ^ 2 < 1 := by
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  refine ⟨sq_pos_of_pos hcos_pos, ?_⟩
  nlinarith [Real.cos_sq_add_sin_sq θ, sq_pos_of_pos hsin_pos]

/-- **Proposition 2.2 (`propf`, `main.tex:328–341`, variance form)**:
for `θ ∈ (0, π / 2)` with `α = cos² θ` and non-degenerate `sin(2 (2m + 1) θ) ≠ 0`, the Fisher
information of a depth-`m` Bernoulli measurement with success probability `cos²((2m + 1) θ)` is
`I_f(α) = (2m + 1)² / (α (1 - α))`. -/
theorem propf_fisherInfo_var (m : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hnondeg : Real.sin (2 * (2 * (m : ℝ) + 1) * θ) ≠ 0) :
    bernoulliFisherInfo (groverProbOfAlpha m) (Real.cos θ ^ 2) =
      (2 * (m : ℝ) + 1) ^ 2 / (Real.cos θ ^ 2 * (1 - Real.cos θ ^ 2)) := by
  set α : ℝ := Real.cos θ ^ 2
  have ⟨hα0, hα1⟩ := cos_sq_mem_Ioo hθ0 hθ1
  have harc : Real.arccos (Real.sqrt α) = θ := arccos_sqrt_cos_sq hθ0 hθ1
  set M : ℝ := 2 * (m : ℝ) + 1
  have hp_eq : groverProbOfAlpha m α = Real.cos (M * θ) ^ 2 := by
    simp [groverProbOfAlpha, harc, M]
  have hprod_eq : groverProbOfAlpha m α * (1 - groverProbOfAlpha m α) =
      Real.sin (2 * M * θ) ^ 2 / 4 := by
    rw [hp_eq]
    have h1 : 1 - Real.cos (M * θ) ^ 2 = Real.sin (M * θ) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (M * θ)]
    have h2 : Real.sin (2 * M * θ) = 2 * Real.sin (M * θ) * Real.cos (M * θ) := by
      have := Real.sin_two_mul (M * θ)
      have harg : 2 * (M * θ) = 2 * M * θ := by ring
      rwa [harg] at this
    rw [h1, h2]
    ring
  have hp0 : groverProbOfAlpha m α ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod_eq
    have : Real.sin (2 * M * θ) ^ 2 = 0 := by linarith
    exact hnondeg (sq_eq_zero_iff.mp this)
  have hp1 : 1 - groverProbOfAlpha m α ≠ 0 := by
    intro h1
    rw [h1, mul_zero] at hprod_eq
    have : Real.sin (2 * M * θ) ^ 2 = 0 := by linarith
    exact hnondeg (sq_eq_zero_iff.mp this)
  have hd := hasDerivAt_groverProbOfAlpha m hα0 hα1
  rw [bernoulliFisherInfo_eq hd hp0 hp1, harc, hprod_eq]
  have hα_prod_pos : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  have hsq : Real.sqrt (α * (1 - α)) ^ 2 = α * (1 - α) := Real.sq_sqrt (le_of_lt hα_prod_pos)
  have hsin_sq_ne : Real.sin (2 * M * θ) ^ 2 ≠ 0 := pow_ne_zero 2 hnondeg
  have hα_ne : α * (1 - α) ≠ 0 := ne_of_gt hα_prod_pos
  change (M * Real.sin (2 * M * θ) / (2 * Real.sqrt (α * (1 - α)))) ^ 2 /
      (Real.sin (2 * M * θ) ^ 2 / 4) = M ^ 2 / (α * (1 - α))
  rw [div_pow, mul_pow, mul_pow, hsq, div_div,
    div_eq_div_iff (by positivity : (2 ^ 2 * (α * (1 - α))) * (Real.sin (2 * M * θ) ^ 2 / 4) ≠ 0)
      hα_ne]
  ring

/-- **Proposition 2.2 (`propf`, `main.tex:300, 328–341`, negative expected second derivative)**:
`-E[l''(X, α)] = (2m + 1)² / (α (1 - α))`. -/
theorem propf_fisherInfo_neg_expected_deriv2 (m : ℕ) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < Real.pi / 2) (hnondeg : Real.sin (2 * (2 * (m : ℝ) + 1) * θ) ≠ 0) :
    bernoulliNegExpectedDeriv2 (groverProbOfAlpha m) (Real.cos θ ^ 2) =
      (2 * (m : ℝ) + 1) ^ 2 / (Real.cos θ ^ 2 * (1 - Real.cos θ ^ 2)) := by
  set α : ℝ := Real.cos θ ^ 2
  set M : ℝ := 2 * (m : ℝ) + 1
  have ⟨hα0, hα1⟩ := cos_sq_mem_Ioo hθ0 hθ1
  have harc : Real.arccos (Real.sqrt α) = θ := arccos_sqrt_cos_sq hθ0 hθ1
  have hp_prod : groverProbOfAlpha m α * (1 - groverProbOfAlpha m α) =
      Real.sin (2 * M * θ) ^ 2 / 4 := by
    have hp_eq : groverProbOfAlpha m α = Real.cos (M * θ) ^ 2 := by
      simp [groverProbOfAlpha, harc, M]
    rw [hp_eq]
    have h1 : 1 - Real.cos (M * θ) ^ 2 = Real.sin (M * θ) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (M * θ)]
    have h2 : Real.sin (2 * M * θ) = 2 * Real.sin (M * θ) * Real.cos (M * θ) := by
      have := Real.sin_two_mul (M * θ)
      have harg : 2 * (M * θ) = 2 * M * θ := by ring
      rwa [harg] at this
    rw [h1, h2]
    ring
  have hp0 : groverProbOfAlpha m α ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hp_prod
    exact hnondeg (sq_eq_zero_iff.mp (by linarith))
  have hp1 : 1 - groverProbOfAlpha m α ≠ 0 := by
    intro h1; rw [h1, mul_zero] at hp_prod
    exact hnondeg (sq_eq_zero_iff.mp (by linarith))
  have hd := hasDerivAt_groverProbOfAlpha m hα0 hα1
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhds α := IsOpen.mem_nhds isOpen_Ioo ⟨hα0, hα1⟩
  have hcont_p : ContinuousAt (groverProbOfAlpha m) α := hd.continuousAt
  have hp0_ev : ∀ᶠ u in nhds α, groverProbOfAlpha m u ≠ 0 :=
    hcont_p.eventually_ne hp0
  have hp1_ev : ∀ᶠ u in nhds α, 1 - groverProbOfAlpha m u ≠ 0 :=
    ((continuousAt_const.sub hcont_p).eventually_ne hp1)
  have hdiff : ∀ᶠ u in nhds α,
      DifferentiableAt ℝ (groverProbOfAlpha m) u ∧
        groverProbOfAlpha m u ≠ 0 ∧ 1 - groverProbOfAlpha m u ≠ 0 := by
    filter_upwards [hIoo, hp0_ev, hp1_ev] with u hu h0 h1
    exact ⟨(hasDerivAt_groverProbOfAlpha m hu.1 hu.2).differentiableAt, h0, h1⟩
  have hderiv_ev : deriv (groverProbOfAlpha m) =ᶠ[nhds α]
      fun u ↦ M * Real.sin (2 * M * Real.arccos (Real.sqrt u)) /
        (2 * Real.sqrt (u * (1 - u))) := by
    filter_upwards [hIoo] with u hu
    exact (hasDerivAt_groverProbOfAlpha m hu.1 hu.2).deriv
  have hderiv_diff : DifferentiableAt ℝ
      (fun u ↦ M * Real.sin (2 * M * Real.arccos (Real.sqrt u)) /
        (2 * Real.sqrt (u * (1 - u)))) α := by
    have h1 : DifferentiableAt ℝ (fun u ↦ Real.arccos (Real.sqrt u)) α :=
      (hasDerivAt_arccos_sqrt hα0 hα1).differentiableAt
    have hnum : DifferentiableAt ℝ (fun u ↦ M * Real.sin (2 * M * Real.arccos (Real.sqrt u))) α :=
      ((h1.const_mul (2 * M)).sin).const_mul M
    have hpoly : DifferentiableAt ℝ (fun u : ℝ ↦ u * (1 - u)) α :=
      differentiableAt_id.mul (differentiableAt_const 1 |>.sub differentiableAt_id)
    have hprod_ne : α * (1 - α) ≠ 0 := ne_of_gt (mul_pos hα0 (by linarith))
    have hden : DifferentiableAt ℝ (fun u ↦ 2 * Real.sqrt (u * (1 - u))) α :=
      ((Real.hasDerivAt_sqrt hprod_ne).comp α hpoly.hasDerivAt).differentiableAt.const_mul 2
    have hden_ne : 2 * Real.sqrt (α * (1 - α)) ≠ 0 := by
      have : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
      positivity
    exact hnum.div hden hden_ne
  have hp2 : DifferentiableAt ℝ (deriv (groverProbOfAlpha m)) α :=
    hderiv_diff.congr_of_eventuallyEq hderiv_ev
  rw [bernoulliNegExpectedDeriv2_eq hdiff hd hp2.hasDerivAt hp0 hp1, harc, hp_prod]
  have hα_prod_pos : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  have hsq : Real.sqrt (α * (1 - α)) ^ 2 = α * (1 - α) := Real.sq_sqrt (le_of_lt hα_prod_pos)
  have hsin_sq_ne : Real.sin (2 * M * θ) ^ 2 ≠ 0 := pow_ne_zero 2 hnondeg
  have hα_ne : α * (1 - α) ≠ 0 := ne_of_gt hα_prod_pos
  change (M * Real.sin (2 * M * θ) / (2 * Real.sqrt (α * (1 - α)))) ^ 2 /
      (Real.sin (2 * M * θ) ^ 2 / 4) = M ^ 2 / (α * (1 - α))
  rw [div_pow, mul_pow, mul_pow, hsq, div_div,
    div_eq_div_iff (by positivity : (2 ^ 2 * (α * (1 - α))) * (Real.sin (2 * M * θ) ^ 2 / 4) ≠ 0)
      hα_ne]
  ring

/-- Additive Fisher information of an amplitude-estimation schedule `(m_k, N_k)`
(`main.tex:344`). -/
noncomputable def scheduleFisherInfo {K : ℕ} (depths shots : Fin K → ℕ) (α : ℝ) : ℝ :=
  ∑ k : Fin K, (shots k : ℝ) * bernoulliFisherInfo (groverProbOfAlpha (depths k)) α

/-- Exact formula for the schedule Fisher information when every depth is non-degenerate
(`main.tex:344, 378`). -/
theorem scheduleFisherInfo_eq {K : ℕ} (depths shots : Fin K → ℕ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hnondeg : ∀ k : Fin K, Real.sin (2 * (2 * (depths k : ℝ) + 1) * θ) ≠ 0) :
    scheduleFisherInfo depths shots (Real.cos θ ^ 2) =
      (1 / (Real.cos θ ^ 2 * (1 - Real.cos θ ^ 2))) *
        ∑ k : Fin K, (shots k : ℝ) * (2 * (depths k : ℝ) + 1) ^ 2 := by
  unfold scheduleFisherInfo
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [propf_fisherInfo_var (depths k) hθ0 hθ1 (hnondeg k)]
  ring

end FisherInformation

section PowerLawSchedule

/-- Power-law schedule depth `m_k = ⌊k^{(1-β)/(2β)}⌋` (`AE:pls`, `main.tex:361`). -/
noncomputable def powerLawDepth (β : ℝ) (k : ℕ) : ℕ :=
  ⌊(k : ℝ) ^ ((1 - β) / (2 * β))⌋₊

/-- Number of schedule rounds `K(β, ε) = max(⌈ε^{-2β}⌉, ⌈log(1/ε)⌉)` (`AE:pls`, `main.tex:359`). -/
noncomputable def powerLawRounds (β ε : ℝ) : ℕ :=
  max ⌈ε ^ (-(2 * β))⌉₊ ⌈Real.log (1 / ε)⌉₊

/-- Maximum oracle depth `2 m_K + 1` in the `K`-round power-law schedule (`main.tex:378–379`). -/
noncomputable def powerLawMaxDepth (β : ℝ) (K : ℕ) : ℕ :=
  2 * powerLawDepth β K + 1

/-- Total number of oracle calls `N = ∑_{k=1}^K N_shot (2 m_k + 1)` (`main.tex:378`). -/
noncomputable def powerLawTotalCalls (β : ℝ) (K Nshot : ℕ) : ℕ :=
  Nshot * ∑ k ∈ Finset.Icc 1 K, (2 * powerLawDepth β k + 1)

/-- Closed-form Fisher information of the `K`-round power-law schedule (`main.tex:378`):
`I_f(α) = (N_shot / (α (1 - α))) ∑_{k=1}^K (2 m_k + 1)²`. -/
noncomputable def powerLawFisherInfo (β : ℝ) (K Nshot : ℕ) (α : ℝ) : ℝ :=
  (Nshot : ℝ) / (α * (1 - α)) *
    ∑ k ∈ Finset.Icc 1 K, ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2

private theorem rpow_step_bounds {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hab : a < b) :
    a ^ r * (b - a) ≤ (b ^ (r + 1) - a ^ (r + 1)) / (r + 1) ∧
    (b ^ (r + 1) - a ^ (r + 1)) / (r + 1) ≤ b ^ r * (b - a) := by
  let f : ℝ → ℝ := fun x ↦ x ^ (r + 1) / (r + 1)
  have hcont : ContinuousOn f (Set.Icc a b) := by
    refine ContinuousOn.div_const ?_ (r + 1)
    exact ContinuousOn.rpow_const continuousOn_id fun x _ ↦ Or.inr (by linarith)
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (x ^ r) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
    have hd := Real.hasDerivAt_rpow_const (p := r + 1) (Or.inl (ne_of_gt hx0))
    have hdiv := hd.div_const (r + 1)
    have hval : (r + 1) * x ^ (r + 1 - 1) / (r + 1) = x ^ r := by
      have hne : r + 1 ≠ 0 := by linarith
      have hexp : r + 1 - 1 = r := by ring
      rw [hexp]
      field_simp
    rwa [hval] at hdiv
  obtain ⟨c, hc, hEq⟩ := exists_hasDerivAt_eq_slope f (fun x ↦ x ^ r) hab hcont hderiv
  have hdiff : f b - f a = c ^ r * (b - a) := by
    have hne : b - a ≠ 0 := by linarith
    field_simp [hne] at hEq
    linarith
  have hfa : f b - f a = (b ^ (r + 1) - a ^ (r + 1)) / (r + 1) := by
    simp only [f]
    ring
  rw [← hfa, hdiff]
  have hba0 : 0 ≤ b - a := by linarith
  have h1 : a ^ r ≤ c ^ r := Real.rpow_le_rpow ha (le_of_lt hc.1) hr
  have h2 : c ^ r ≤ b ^ r := Real.rpow_le_rpow (le_trans ha (le_of_lt hc.1)) (le_of_lt hc.2) hr
  exact ⟨mul_le_mul_of_nonneg_right h1 hba0, mul_le_mul_of_nonneg_right h2 hba0⟩

/-- Elementary integral-comparison bounds for power sums:
for `r ≥ 0` and `K : ℕ`, `K^{r+1} / (r + 1) ≤ ∑_{k=1}^K k^r ≤ (K + 1)^{r+1} / (r + 1)`. -/
theorem sum_rpow_bounds {r : ℝ} (hr : 0 ≤ r) (K : ℕ) :
    (K : ℝ) ^ (r + 1) / (r + 1) ≤ ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ r ∧
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ r ≤ ((K : ℝ) + 1) ^ (r + 1) / (r + 1) := by
  induction K with
  | zero =>
    have h1 : (0 : ℝ) ^ (r + 1) = 0 := Real.zero_rpow (by linarith)
    simp only [Nat.cast_zero, h1, zero_div, zero_add, Real.one_rpow, Finset.Icc_eq_empty_of_lt,
      Finset.sum_empty, Nat.zero_lt_one, le_refl, true_and]
    positivity
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : K + 1 ∉ Finset.Icc 1 K := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hlow := (rpow_step_bounds hr (Nat.cast_nonneg K)
      (by push_cast; linarith : (K : ℝ) < ((K + 1 : ℕ) : ℝ))).2
    have hup := (rpow_step_bounds hr (Nat.cast_nonneg (K + 1))
      (by push_cast; linarith : ((K + 1 : ℕ) : ℝ) < ((K + 1 : ℕ) : ℝ) + 1)).1
    have hsub1 : ((K + 1 : ℕ) : ℝ) - (K : ℝ) = 1 := by push_cast; ring
    have hsub2 : ((K + 1 : ℕ) : ℝ) + 1 - ((K + 1 : ℕ) : ℝ) = 1 := by ring
    rw [hsub1, mul_one] at hlow
    rw [hsub2, mul_one] at hup
    constructor
    · have h1 : (((K + 1 : ℕ) : ℝ) ^ (r + 1) - (K : ℝ) ^ (r + 1)) / (r + 1) =
          ((K + 1 : ℕ) : ℝ) ^ (r + 1) / (r + 1) - (K : ℝ) ^ (r + 1) / (r + 1) := by ring
      linarith [ih.1, hlow, h1]
    · have h2 : ((((K + 1 : ℕ) : ℝ) + 1) ^ (r + 1) - ((K + 1 : ℕ) : ℝ) ^ (r + 1)) / (r + 1) =
          (((K + 1 : ℕ) : ℝ) + 1) ^ (r + 1) / (r + 1) -
            ((K + 1 : ℕ) : ℝ) ^ (r + 1) / (r + 1) := by ring
      have hcast : ((K : ℝ) + 1) = ((K + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast] at ih
      linarith [ih.2, hup, h2]

/-- Explicit non-asymptotic bounds on maximum depth, total oracle calls, and Fisher information
of the `K`-round power-law schedule (`main.tex:378–379`). -/
theorem powerLaw_schedule_bounds_of_K {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) (Nshot : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let η : ℝ := (1 - β) / (2 * β)
    (K : ℝ) ^ η ≤ (powerLawMaxDepth β K : ℝ) ∧
    (powerLawMaxDepth β K : ℝ) ≤ 3 * (K : ℝ) ^ η ∧
    (Nshot : ℝ) * (K : ℝ) ^ ((1 + β) / (2 * β)) / ((1 + β) / (2 * β)) ≤
      (powerLawTotalCalls β K Nshot : ℝ) ∧
    (powerLawTotalCalls β K Nshot : ℝ) ≤
      3 * (Nshot : ℝ) * ((K : ℝ) + 1) ^ ((1 + β) / (2 * β)) / ((1 + β) / (2 * β)) ∧
    (Nshot : ℝ) / (α * (1 - α)) * (β * (K : ℝ) ^ (1 / β)) ≤
      powerLawFisherInfo β K Nshot α ∧
    powerLawFisherInfo β K Nshot α ≤
      (Nshot : ℝ) / (α * (1 - α)) * (9 * β * ((K : ℝ) + 1) ^ (1 / β)) := by
  intro η
  have hη : 0 ≤ η := div_nonneg (by linarith) (by linarith)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hpow_ge1 : ∀ k ∈ Finset.Icc 1 K, (1 : ℝ) ≤ (k : ℝ) ^ η := fun k hk ↦
    Real.one_le_rpow (by exact_mod_cast (Finset.mem_Icc.mp hk).1) hη
  have hterm_bounds : ∀ k ∈ Finset.Icc 1 K,
      (k : ℝ) ^ η ≤ ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ∧
      ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) ^ η := by
    intro k hk
    have hge1 := hpow_ge1 k hk
    have hfl1 : (powerLawDepth β k : ℝ) ≤ (k : ℝ) ^ η :=
      Nat.floor_le (by positivity)
    have hfl2 : (k : ℝ) ^ η < (powerLawDepth β k : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    push_cast
    constructor <;> linarith
  have hD := hterm_bounds K (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩)
  have hη1 : η + 1 = (1 + β) / (2 * β) := by
    simp only [η]; field_simp; ring
  have h2η1 : 2 * η + 1 = 1 / β := by
    simp only [η]; field_simp; ring
  have hsum1 := sum_rpow_bounds hη K
  have hsum2 := sum_rpow_bounds (by linarith : 0 ≤ 2 * η) K
  have hcalls_low :
      (Nshot : ℝ) * ((K : ℝ) ^ (η + 1) / (η + 1)) ≤ (powerLawTotalCalls β K Nshot : ℝ) := by
    unfold powerLawTotalCalls
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg Nshot)
    refine hsum1.1.trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have := (hterm_bounds k hk).1
    push_cast at this
    exact this
  have hcalls_up :
      (powerLawTotalCalls β K Nshot : ℝ) ≤
        3 * (Nshot : ℝ) * (((K : ℝ) + 1) ^ (η + 1) / (η + 1)) := by
    unfold powerLawTotalCalls
    push_cast
    have hsum_le : ∑ k ∈ Finset.Icc 1 K, (2 * (powerLawDepth β k : ℝ) + 1) ≤
        3 * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ η := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have := (hterm_bounds k hk).2
      push_cast at this
      exact this
    have hle := hsum_le.trans (mul_le_mul_of_nonneg_left hsum1.2 (by norm_num))
    nlinarith [Nat.cast_nonneg (α := ℝ) Nshot]
  have hpref_nn : 0 ≤ (Nshot : ℝ) / (α * (1 - α)) := by
    have : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
    positivity
  have hsq_eq : ∀ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ η) ^ 2 = (k : ℝ) ^ (2 * η) := by
    intro k hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [← Real.rpow_natCast ((k : ℝ) ^ η) 2, ← Real.rpow_mul hk0]
    congr 1; push_cast; ring
  have hF_low :
      (Nshot : ℝ) / (α * (1 - α)) * ((K : ℝ) ^ (2 * η + 1) / (2 * η + 1)) ≤
        powerLawFisherInfo β K Nshot α := by
    unfold powerLawFisherInfo
    refine mul_le_mul_of_nonneg_left ?_ hpref_nn
    refine hsum2.1.trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [← hsq_eq k hk]
    exact pow_le_pow_left₀ (by positivity) (hterm_bounds k hk).1 2
  have hF_up :
      powerLawFisherInfo β K Nshot α ≤
        (Nshot : ℝ) / (α * (1 - α)) * (9 * (((K : ℝ) + 1) ^ (2 * η + 1) / (2 * η + 1))) := by
    unfold powerLawFisherInfo
    refine mul_le_mul_of_nonneg_left ?_ hpref_nn
    have hsum_le : ∑ k ∈ Finset.Icc 1 K, ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2 ≤
        9 * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (2 * η) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [← hsq_eq k hk]
      have h1 := (hterm_bounds k hk).2
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      linarith
    exact hsum_le.trans (mul_le_mul_of_nonneg_left hsum2.2 (by norm_num))
  have hdiv_beta : ∀ x : ℝ, x / (1 / β) = β * x := fun x ↦ by field_simp
  rw [hη1] at hcalls_low hcalls_up
  rw [h2η1] at hF_low hF_up
  refine ⟨hD.1, hD.2, ?_, ?_, ?_, ?_⟩
  · simpa [mul_div_assoc] using hcalls_low
  · simpa [mul_div_assoc] using hcalls_up
  · rw [hdiv_beta] at hF_low
    exact hF_low
  · have h9 : 9 * (((K : ℝ) + 1) ^ (1 / β) / (1 / β)) = 9 * β * ((K : ℝ) + 1) ^ (1 / β) := by
      rw [hdiv_beta]; ring
    rw [h9] at hF_up
    exact hF_up

/-- For any fixed `β ∈ (0, 1]`, once `ε > 0` is small enough (`ε ≤ exp(-1 / β)` suffices for
`log(1/ε) ≤ ε^{-2β}`), `K = powerLawRounds β ε` satisfies `ε^{-2β} ≤ K ≤ 2 ε^{-2β}` and yields
the exact tradeoff `D = Θ(ε^{-(1-β)})`, `N = Θ(N_shot ε^{-(1+β)})`, `N D = Θ(N_shot ε^{-2})`,
and `I_f(α) = Θ(N_shot ε^{-2} / (α (1 - α)))` (`thm:Bvm_proof_of_MLE`, `main.tex:373–380`). -/
theorem powerLaw_tradeoff_small_eps {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε_small : Real.log (1 / ε) ≤ ε ^ (-(2 * β))) (hε1 : ε ≤ 1)
    (Nshot : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let K := powerLawRounds β ε
    let D := (powerLawMaxDepth β K : ℝ)
    let N := (powerLawTotalCalls β K Nshot : ℝ)
    ε ^ (-(1 - β)) ≤ D ∧
    D ≤ 3 * (2 : ℝ) ^ ((1 - β) / (2 * β)) * ε ^ (-(1 - β)) ∧
    (Nshot : ℝ) * (2 * β / (1 + β)) * ε ^ (-(1 + β)) ≤ N ∧
    N ≤ 3 * (Nshot : ℝ) * (2 * β / (1 + β)) *
        (3 : ℝ) ^ ((1 + β) / (2 * β)) * ε ^ (-(1 + β)) ∧
    N * D ≤ 9 * (Nshot : ℝ) * (2 * β / (1 + β)) *
        (2 : ℝ) ^ ((1 - β) / (2 * β)) * (3 : ℝ) ^ ((1 + β) / (2 * β)) * ε ^ (-2 : ℝ) ∧
    (Nshot : ℝ) / (α * (1 - α)) * (β * ε ^ (-2 : ℝ)) ≤ powerLawFisherInfo β K Nshot α := by
  intro K D N
  have hpow_ge1 : (1 : ℝ) ≤ ε ^ (-(2 * β)) := by
    have h1 : ε ^ (2 * β) ≤ 1 := Real.rpow_le_one (le_of_lt hε0) hε1 (by linarith)
    rw [Real.rpow_neg (le_of_lt hε0)]
    exact one_le_inv₀ (Real.rpow_pos_of_pos hε0 _) |>.mpr h1
  have hK_eq : K = ⌈ε ^ (-(2 * β))⌉₊ := by
    simp only [K, powerLawRounds]
    exact max_eq_left (Nat.ceil_mono hε_small)
  have hK_ge1 : 1 ≤ K := by
    rw [hK_eq]
    exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (by linarith)))
  have hK_low : ε ^ (-(2 * β)) ≤ (K : ℝ) := by
    rw [hK_eq]; exact Nat.le_ceil _
  have hK_up : (K : ℝ) ≤ 2 * ε ^ (-(2 * β)) := by
    rw [hK_eq]
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ ε ^ (-(2 * β)))
    linarith
  have hK1_up : (K : ℝ) + 1 ≤ 3 * ε ^ (-(2 * β)) := by linarith
  have hb := powerLaw_schedule_bounds_of_K hβ0 hβ1 hK_ge1 Nshot hα0 hα1
  have hη : 0 ≤ (1 - β) / (2 * β) := div_nonneg (by linarith) (by linarith)
  have hγ : 0 ≤ (1 + β) / (2 * β) := div_nonneg (by linarith) (by linarith)
  have hinvβ : 0 ≤ 1 / β := by positivity
  have hexpD : (ε ^ (-(2 * β))) ^ ((1 - β) / (2 * β)) = ε ^ (-(1 - β)) := by
    rw [← Real.rpow_mul (le_of_lt hε0)]
    congr 1; field_simp
  have hexpN : (ε ^ (-(2 * β))) ^ ((1 + β) / (2 * β)) = ε ^ (-(1 + β)) := by
    rw [← Real.rpow_mul (le_of_lt hε0)]
    congr 1; field_simp
  have hexpF : (ε ^ (-(2 * β))) ^ (1 / β) = ε ^ (-2 : ℝ) := by
    rw [← Real.rpow_mul (le_of_lt hε0)]
    congr 1; field_simp
  have hD_low : ε ^ (-(1 - β)) ≤ D := by
    have h1 : (ε ^ (-(2 * β))) ^ ((1 - β) / (2 * β)) ≤ (K : ℝ) ^ ((1 - β) / (2 * β)) :=
      Real.rpow_le_rpow (by linarith) hK_low hη
    rw [hexpD] at h1
    exact h1.trans hb.1
  have hD_up : D ≤ 3 * (2 : ℝ) ^ ((1 - β) / (2 * β)) * ε ^ (-(1 - β)) := by
    have h1 : (K : ℝ) ^ ((1 - β) / (2 * β)) ≤
        (2 * ε ^ (-(2 * β))) ^ ((1 - β) / (2 * β)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg K) hK_up hη
    rw [Real.mul_rpow (by norm_num) (by linarith), hexpD] at h1
    have := hb.2.1
    linarith
  have hfrac : ∀ x : ℝ, x / ((1 + β) / (2 * β)) = x * (2 * β / (1 + β)) := fun x ↦ by
    have h1 : 1 + β ≠ 0 := by linarith
    have h2 : 2 * β ≠ 0 := by linarith
    field_simp
  have hN_low : (Nshot : ℝ) * (2 * β / (1 + β)) * ε ^ (-(1 + β)) ≤ N := by
    have h1 : (ε ^ (-(2 * β))) ^ ((1 + β) / (2 * β)) ≤ (K : ℝ) ^ ((1 + β) / (2 * β)) :=
      Real.rpow_le_rpow (by linarith) hK_low hγ
    rw [hexpN] at h1
    have h2 := hb.2.2.1
    rw [hfrac] at h2
    have hcoeff : 0 ≤ (Nshot : ℝ) * (2 * β / (1 + β)) := by positivity
    nlinarith
  have hN_up : N ≤ 3 * (Nshot : ℝ) * (2 * β / (1 + β)) *
      (3 : ℝ) ^ ((1 + β) / (2 * β)) * ε ^ (-(1 + β)) := by
    have h1 : ((K : ℝ) + 1) ^ ((1 + β) / (2 * β)) ≤
        (3 * ε ^ (-(2 * β))) ^ ((1 + β) / (2 * β)) :=
      Real.rpow_le_rpow (by positivity) hK1_up hγ
    rw [Real.mul_rpow (by norm_num) (by linarith), hexpN] at h1
    have h2 := hb.2.2.2.1
    rw [hfrac] at h2
    have hcoeff : 0 ≤ 3 * (Nshot : ℝ) * (2 * β / (1 + β)) := by positivity
    nlinarith
  have hND_up : N * D ≤ 9 * (Nshot : ℝ) * (2 * β / (1 + β)) *
      (2 : ℝ) ^ ((1 - β) / (2 * β)) * (3 : ℝ) ^ ((1 + β) / (2 * β)) * ε ^ (-2 : ℝ) := by
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    have hD0 : 0 ≤ D := Nat.cast_nonneg _
    have hmul := mul_le_mul hN_up hD_up hD0 (by positivity)
    have hpow_mul : ε ^ (-(1 + β)) * ε ^ (-(1 - β)) = ε ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hε0]
      congr 1; ring
    calc N * D
        ≤ (3 * (Nshot : ℝ) * (2 * β / (1 + β)) * (3 : ℝ) ^ ((1 + β) / (2 * β)) *
            ε ^ (-(1 + β))) *
          (3 * (2 : ℝ) ^ ((1 - β) / (2 * β)) * ε ^ (-(1 - β))) := hmul
      _ = 9 * (Nshot : ℝ) * (2 * β / (1 + β)) * (2 : ℝ) ^ ((1 - β) / (2 * β)) *
          (3 : ℝ) ^ ((1 + β) / (2 * β)) * (ε ^ (-(1 + β)) * ε ^ (-(1 - β))) := by ring
      _ = _ := by rw [hpow_mul]
  have hF_low :
      (Nshot : ℝ) / (α * (1 - α)) * (β * ε ^ (-2 : ℝ)) ≤ powerLawFisherInfo β K Nshot α := by
    have h1 : (ε ^ (-(2 * β))) ^ (1 / β) ≤ (K : ℝ) ^ (1 / β) :=
      Real.rpow_le_rpow (by linarith) hK_low hinvβ
    rw [hexpF] at h1
    have hpref : 0 ≤ (Nshot : ℝ) / (α * (1 - α)) := by
      have : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
      positivity
    have hmul : (Nshot : ℝ) / (α * (1 - α)) * (β * ε ^ (-2 : ℝ)) ≤
        (Nshot : ℝ) / (α * (1 - α)) * (β * (K : ℝ) ^ (1 / β)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (le_of_lt hβ0)) hpref
    exact hmul.trans hb.2.2.2.2.1
  exact ⟨hD_low, hD_up, hN_low, hN_up, hND_up, hF_low⟩

/-- For any fixed `β > 0`, `log (1 / ε) ≤ ε ^ (-(2 * β))` holds for all sufficiently small
`ε > 0` (explicitly `0 < ε ≤ exp (-(1 / β²))`). -/
theorem eventually_log_inv_le_rpow_neg_two_mul {β : ℝ} (hβ0 : 0 < β) :
    ∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-(1 / β ^ 2)) → Real.log (1 / ε) ≤ ε ^ (-(2 * β)) := by
  intro ε hε0 hε
  have hlog_eq : Real.log (1 / ε) = -Real.log ε := by simp [one_div]
  rw [hlog_eq, Real.rpow_neg (le_of_lt hε0)]
  set u : ℝ := -Real.log ε
  have hu : 1 / β ^ 2 ≤ u := by
    have h1 : Real.log ε ≤ -(1 / β ^ 2) :=
      (Real.log_le_log hε0 hε).trans_eq (Real.log_exp _)
    linarith
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hε_pos_pow : 0 < ε ^ (2 * β) := Real.rpow_pos_of_pos hε0 _
  rw [le_inv_comm₀ hu_pos hε_pos_pow]
  have hexp_u : ε ^ (2 * β) = Real.exp (-(2 * β * u)) := by
    rw [Real.rpow_def_of_pos hε0]
    congr 1
    simp only [u]
    ring
  rw [hexp_u, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hu_pos]
  have hsq : (β * u) ^ 2 ≤ Real.exp (2 * β * u) := by
    have h1 : β * u ≤ Real.exp (β * u) := by linarith [Real.add_one_le_exp (β * u)]
    have h2 : (β * u) ^ 2 ≤ Real.exp (β * u) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : Real.exp (β * u) ^ 2 = Real.exp (2 * β * u) := by
      rw [sq, ← Real.exp_add]
      congr 1; ring
    linarith
  have hbu : 1 ≤ β ^ 2 * u := by
    have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ0
    rwa [div_le_iff₀ hβ2, mul_comm] at hu
  have hu_le : u ≤ (β * u) ^ 2 := by
    calc u = 1 * u := (one_mul u).symm
      _ ≤ (β ^ 2 * u) * u := mul_le_mul_of_nonneg_right hbu (le_of_lt hu_pos)
      _ = (β * u) ^ 2 := by ring
  exact hu_le.trans hsq

end PowerLawSchedule

section NoisyPowerLaw

/-- Noisy Bernoulli success probability under depolarizing noise rate `γ ≥ 0` per oracle call
as a function of `α = cos² θ` (`eq:depoldef`, `main.tex:411`). -/
noncomputable def noisyGroverProbOfAlpha (γ : ℝ) (m : ℕ) (α : ℝ) : ℝ :=
  1 / 2 - 1 / 2 * Real.exp (-(γ * (m : ℝ))) *
    Real.cos (2 * (2 * (m : ℝ) + 1) * Real.arccos (Real.sqrt α))

private theorem hasDerivAt_noisyGroverProbOfAlpha (γ : ℝ) (m : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    HasDerivAt (noisyGroverProbOfAlpha γ m)
      (-((2 * (m : ℝ) + 1) * Real.exp (-(γ * (m : ℝ))) *
          Real.sin (2 * (2 * (m : ℝ) + 1) * Real.arccos (Real.sqrt α)) /
        (2 * Real.sqrt (α * (1 - α))))) α := by
  set M : ℝ := 2 * (m : ℝ) + 1
  have hθ := hasDerivAt_arccos_sqrt hα0 hα1
  have h2Mθ : HasDerivAt (fun u ↦ 2 * M * Real.arccos (Real.sqrt u))
      (2 * M * -(1 / (2 * Real.sqrt (α * (1 - α))))) α := hθ.const_mul (2 * M)
  have hcos : HasDerivAt (fun u ↦ Real.cos (2 * M * Real.arccos (Real.sqrt u)))
      (-Real.sin (2 * M * Real.arccos (Real.sqrt α)) *
        (2 * M * -(1 / (2 * Real.sqrt (α * (1 - α)))))) α := h2Mθ.cos
  have hmul := hcos.const_mul (1 / 2 * Real.exp (-(γ * (m : ℝ))))
  have hsub : HasDerivAt (noisyGroverProbOfAlpha γ m)
      (-(1 / 2 * Real.exp (-(γ * (m : ℝ))) *
        (-Real.sin (2 * M * Real.arccos (Real.sqrt α)) *
          (2 * M * -(1 / (2 * Real.sqrt (α * (1 - α)))))))) α := by
    have hfun : noisyGroverProbOfAlpha γ m =
        fun u ↦ 1 / 2 - 1 / 2 * Real.exp (-(γ * (m : ℝ))) *
          Real.cos (2 * M * Real.arccos (Real.sqrt u)) := rfl
    rw [hfun]
    exact hmul.const_sub (1 / 2 : ℝ)
  have hval : -(1 / 2 * Real.exp (-(γ * (m : ℝ))) *
      (-Real.sin (2 * M * Real.arccos (Real.sqrt α)) *
        (2 * M * -(1 / (2 * Real.sqrt (α * (1 - α))))))) =
      -(M * Real.exp (-(γ * (m : ℝ))) * Real.sin (2 * M * Real.arccos (Real.sqrt α)) /
        (2 * Real.sqrt (α * (1 - α)))) := by
    ring
  rwa [hval] at hsub

/-- **Noisy Fisher information formula (`main.tex:418`, Tanaka et al. 2020)**:
for `θ ∈ (0, π / 2)` and depolarizing rate `γ ≥ 0`, whenever the noisy probability lies in `(0, 1)`,
the per-shot Fisher information at depth `m` equals
`((2m + 1)² / sin²(2θ)) · (4 e^{-2γm} sin²(2(2m+1)θ) / (1 - e^{-2γm} cos²(2(2m+1)θ)))`. -/
theorem noisy_bernoulli_fisherInfo_eq {γ : ℝ} (m : ℕ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hden : 1 - Real.exp (-2 * γ * (m : ℝ)) *
      Real.cos (2 * (2 * (m : ℝ) + 1) * θ) ^ 2 ≠ 0) :
    bernoulliFisherInfo (noisyGroverProbOfAlpha γ m) (Real.cos θ ^ 2) =
      ((2 * (m : ℝ) + 1) ^ 2 / Real.sin (2 * θ) ^ 2) *
        (4 * Real.exp (-2 * γ * (m : ℝ)) * Real.sin (2 * (2 * (m : ℝ) + 1) * θ) ^ 2 /
          (1 - Real.exp (-2 * γ * (m : ℝ)) * Real.cos (2 * (2 * (m : ℝ) + 1) * θ) ^ 2)) := by
  set α : ℝ := Real.cos θ ^ 2
  set M : ℝ := 2 * (m : ℝ) + 1
  have ⟨hα0, hα1⟩ := cos_sq_mem_Ioo hθ0 hθ1
  have harc : Real.arccos (Real.sqrt α) = θ := arccos_sqrt_cos_sq hθ0 hθ1
  have hexp2 : Real.exp (-(γ * (m : ℝ))) ^ 2 = Real.exp (-2 * γ * (m : ℝ)) := by
    rw [sq, ← Real.exp_add]
    congr 1; ring
  have hprod : noisyGroverProbOfAlpha γ m α * (1 - noisyGroverProbOfAlpha γ m α) =
      (1 - Real.exp (-2 * γ * (m : ℝ)) * Real.cos (2 * M * θ) ^ 2) / 4 := by
    unfold noisyGroverProbOfAlpha
    rw [harc]
    have : (1 / 2 - 1 / 2 * Real.exp (-(γ * (m : ℝ))) * Real.cos (2 * M * θ)) *
        (1 - (1 / 2 - 1 / 2 * Real.exp (-(γ * (m : ℝ))) * Real.cos (2 * M * θ))) =
        (1 - Real.exp (-(γ * (m : ℝ))) ^ 2 * Real.cos (2 * M * θ) ^ 2) / 4 := by ring
    rw [this, hexp2]
  have hp0 : noisyGroverProbOfAlpha γ m α ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprod; exact hden (by linarith)
  have hp1 : 1 - noisyGroverProbOfAlpha γ m α ≠ 0 := by
    intro h1; rw [h1, mul_zero] at hprod; exact hden (by linarith)
  have hd := hasDerivAt_noisyGroverProbOfAlpha γ m hα0 hα1
  rw [bernoulliFisherInfo_eq hd hp0 hp1, harc, hprod]
  have hα_prod_eq : 4 * (α * (1 - α)) = Real.sin (2 * θ) ^ 2 := by
    have h1 : 1 - α = Real.sin θ ^ 2 := by
      simp only [α]; linarith [Real.cos_sq_add_sin_sq θ]
    rw [h1, Real.sin_two_mul]
    simp only [α]
    ring
  have hα_prod_pos : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  have hsin2_pos : 0 < Real.sin (2 * θ) ^ 2 := by linarith
  have hsq : Real.sqrt (α * (1 - α)) ^ 2 = α * (1 - α) := Real.sq_sqrt (le_of_lt hα_prod_pos)
  change (-(M * Real.exp (-(γ * (m : ℝ))) * Real.sin (2 * M * θ) /
      (2 * Real.sqrt (α * (1 - α))))) ^ 2 /
      ((1 - Real.exp (-2 * γ * (m : ℝ)) * Real.cos (2 * M * θ) ^ 2) / 4) =
      (M ^ 2 / Real.sin (2 * θ) ^ 2) *
        (4 * Real.exp (-2 * γ * (m : ℝ)) * Real.sin (2 * M * θ) ^ 2 /
          (1 - Real.exp (-2 * γ * (m : ℝ)) * Real.cos (2 * M * θ) ^ 2))
  rw [neg_sq, div_pow, mul_pow, mul_pow, mul_pow, hexp2, hsq, ← hα_prod_eq]
  have hα_ne : α * (1 - α) ≠ 0 := ne_of_gt hα_prod_pos
  field_simp
  ring

/-- **Finite discrete Cramér–Rao inequality (`main.tex:429–431`)**:
for any finite discrete family `p : ι → ℝ → ℝ` with `∑ x, p x α = 1`, `p x α > 0`, and
differentiable at `α`, and any locally unbiased estimator `T : ι → ℝ` with
`∑ x, T x * deriv (p x) α = 1` and `∑ x, deriv (p x) α = 0`, we have
`1 ≤ (∑ x, p x α * (T x - α)²) * (∑ x, p x α * (deriv (p x) α / p x α)²)`. -/
theorem cramer_rao_finite {ι : Type*} [Fintype ι] (p : ι → ℝ → ℝ) (T : ι → ℝ) (α : ℝ)
    (hp_pos : ∀ x, 0 < p x α)
    (hscore_zero : ∑ x : ι, deriv (p x) α = 0)
    (hunbiased : ∑ x : ι, T x * deriv (p x) α = 1) :
    1 ≤ (∑ x : ι, p x α * (T x - α) ^ 2) *
      (∑ x : ι, p x α * (deriv (p x) α / p x α) ^ 2) := by
  have hcov : ∑ x : ι, (Real.sqrt (p x α) * (T x - α)) *
      (Real.sqrt (p x α) * (deriv (p x) α / p x α)) = 1 := by
    have hterm : ∀ x : ι,
        (Real.sqrt (p x α) * (T x - α)) * (Real.sqrt (p x α) * (deriv (p x) α / p x α)) =
          T x * deriv (p x) α - α * deriv (p x) α := by
      intro x
      have hpos : 0 < p x α := hp_pos x
      have hne : p x α ≠ 0 := ne_of_gt hpos
      have hsq : Real.sqrt (p x α) * Real.sqrt (p x α) = p x α :=
        Real.mul_self_sqrt (le_of_lt hpos)
      calc (Real.sqrt (p x α) * (T x - α)) * (Real.sqrt (p x α) * (deriv (p x) α / p x α))
          = (Real.sqrt (p x α) * Real.sqrt (p x α)) * (T x - α) * (deriv (p x) α / p x α) := by
            ring
        _ = p x α * (T x - α) * (deriv (p x) α / p x α) := by rw [hsq]
        _ = T x * deriv (p x) α - α * deriv (p x) α := by field_simp
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hunbiased, hscore_zero, mul_zero, sub_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun x ↦ Real.sqrt (p x α) * (T x - α))
    (fun x ↦ Real.sqrt (p x α) * (deriv (p x) α / p x α))
  rw [hcov, one_pow] at hcs
  have hsq1 : ∀ x : ι, (Real.sqrt (p x α) * (T x - α)) ^ 2 = p x α * (T x - α) ^ 2 := fun x ↦ by
    rw [mul_pow, Real.sq_sqrt (le_of_lt (hp_pos x))]
  have hsq2 : ∀ x : ι, (Real.sqrt (p x α) * (deriv (p x) α / p x α)) ^ 2 =
      p x α * (deriv (p x) α / p x α) ^ 2 := fun x ↦ by
    rw [mul_pow, Real.sq_sqrt (le_of_lt (hp_pos x))]
  simp_rw [hsq1, hsq2] at hcs
  exact hcs

/-- Noisy power-law schedule Fisher information sum from `main.tex:418`:
`I_f(α) = (N_shot / sin²(2θ)) ∑_{k=0}^K (2 m_k + 1)² · (4 e^{-2γm_k} sin²(2(2m_k+1)θ) /
(1 - e^{-2γm_k} cos²(2(2m_k+1)θ)))`. -/
noncomputable def noisyPowerLawFisherInfo (β γ : ℝ) (K Nshot : ℕ) (θ : ℝ) : ℝ :=
  (Nshot : ℝ) / Real.sin (2 * θ) ^ 2 *
    ∑ k ∈ Finset.range (K + 1),
      ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2 *
        (4 * Real.exp (-2 * γ * (powerLawDepth β k : ℝ)) *
            Real.sin (2 * ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) * θ) ^ 2 /
          (1 - Real.exp (-2 * γ * (powerLawDepth β k : ℝ)) *
            Real.cos (2 * ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) * θ) ^ 2))

private theorem noisy_fisher_factor_le_exp {u φ : ℝ} (hu : 0 ≤ u) :
    4 * Real.exp (-2 * u) * Real.sin φ ^ 2 / (1 - Real.exp (-2 * u) * Real.cos φ ^ 2) ≤
      16 * Real.exp (-u) := by
  have hexp2_le1 : Real.exp (-2 * u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp2_pos : 0 < Real.exp (-2 * u) := Real.exp_pos _
  have hcos_le1 : Real.cos φ ^ 2 ≤ 1 := Real.cos_sq_le_one φ
  have hsin_eq : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.cos_sq_add_sin_sq φ]
  have hden_nn : 0 ≤ 1 - Real.exp (-2 * u) * Real.cos φ ^ 2 := by nlinarith [sq_nonneg (Real.cos φ)]
  by_cases hden0 : 1 - Real.exp (-2 * u) * Real.cos φ ^ 2 = 0
  · rw [hden0, div_zero]
    positivity
  · have hden_pos : 0 < 1 - Real.exp (-2 * u) * Real.cos φ ^ 2 :=
      lt_of_le_of_ne hden_nn (Ne.symm hden0)
    by_cases hu1 : u < 1
    · have hle4 : 4 * Real.exp (-2 * u) * Real.sin φ ^ 2 /
          (1 - Real.exp (-2 * u) * Real.cos φ ^ 2) ≤ 4 := by
        rw [div_le_iff₀ hden_pos, hsin_eq]
        nlinarith [sq_nonneg (Real.cos φ)]
      have he_le : Real.exp u ≤ 4 := by
        have h1 : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr (le_of_lt hu1)
        have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
            calc (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
                ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) :=
                  mul_le_mul_of_nonneg_right hhalf (le_of_lt (Real.exp_pos _))
              _ = 1 := by rw [← Real.exp_add]; norm_num
          linarith
        have hexp1 : Real.exp 1 ≤ 4 := by
          have heq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
            rw [← Real.exp_add]; norm_num
          rw [heq]
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        linarith
      have h4_le : 4 ≤ 16 * Real.exp (-u) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos u)]
        linarith
      exact hle4.trans h4_le
    · push Not at hu1
      have hexp2_le_half : Real.exp (-2 * u) ≤ 1 / 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp (2 * u) := by
          have : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
          linarith
        rw [show -2 * u = -(2 * u) by ring, Real.exp_neg]
        exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
      have hden_ge : 1 / 2 ≤ 1 - Real.exp (-2 * u) * Real.cos φ ^ 2 := by
        nlinarith [sq_nonneg (Real.cos φ)]
      have hle8 : 4 * Real.exp (-2 * u) * Real.sin φ ^ 2 /
          (1 - Real.exp (-2 * u) * Real.cos φ ^ 2) ≤ 8 * Real.exp (-2 * u) := by
        rw [div_le_iff₀ hden_pos]
        have hsin1 : Real.sin φ ^ 2 ≤ 1 := Real.sin_sq_le_one φ
        nlinarith [Real.exp_pos (-2 * u)]
      have hexp_mono : Real.exp (-2 * u) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_pos (-u)]

private theorem exp_neg_le_factorial_div_pow {u : ℝ} (hu : 0 < u) (p : ℕ) :
    Real.exp (-u) ≤ (Nat.factorial p : ℝ) / u ^ p := by
  have h1 : u ^ p / (Nat.factorial p : ℝ) ≤ Real.exp u :=
    Real.pow_div_factorial_le_exp u (le_of_lt hu) p
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos u) (pow_pos hu p), one_mul]
  have hfac : (0 : ℝ) < Nat.factorial p := Nat.cast_pos.mpr (Nat.factorial_pos p)
  rw [div_le_iff₀ hfac] at h1
  linarith

private theorem sum_inv_sq_tail_le (L M : ℕ) (hL : 1 ≤ L) :
    ∑ k ∈ Finset.Icc (L + 1) M, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / (L : ℝ) := by
  have htele : ∀ k ∈ Finset.Icc (L + 1) M,
      (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < (k - 1 : ℕ) := by
      have : 1 ≤ k - 1 := by omega
      exact_mod_cast this
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hcast]
    have hk1' : 0 < (k : ℝ) - 1 := by linarith
    field_simp
    nlinarith
  refine (Finset.sum_le_sum htele).trans ?_
  induction M with
  | zero =>
    have hEmpty : Finset.Icc (L + 1) 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hEmpty, Finset.sum_empty]
    positivity
  | succ M ih =>
    by_cases hLM : M < L
    · have hEmpty : Finset.Icc (L + 1) (M + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hEmpty, Finset.sum_empty]
      positivity
    · have hLM' : L ≤ M := by omega
      have hsum_val : ∑ k ∈ Finset.Icc (L + 1) (M + 1),
          ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
          1 / (L : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
        clear ih htele hLM
        induction M, hLM' using Nat.le_induction with
        | base =>
          simp [Finset.Icc_self]
        | succ m hm ih2 =>
          have hIcc : Finset.Icc (L + 1) (m + 1 + 1) =
              insert (m + 1 + 1) (Finset.Icc (L + 1) (m + 1)) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih2]
          have hsub : m + 1 + 1 - 1 = m + 1 := by omega
          rw [hsub]
          ring
      rw [hsum_val]
      have hpos : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
      linarith

/-- **Noisy Fisher information upper bound (`cramer`, `main.tex:425–432`)**:
for any fixed `β ∈ (0, 1)` and `θ ∈ (0, π / 2)`, there exists a constant `C > 0` (independent of
`γ`, `K`, and `N_shot`) such that for all depolarizing rates `γ ∈ (0, 1]` and all schedule lengths
`K : ℕ`, `I_f(α) ≤ C · N_shot · γ^{-2 / (1 - β)}`. -/
theorem noisy_powerLaw_fisherInfo_upper_bound {β θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) :
    ∃ C > 0, ∀ {γ : ℝ}, 0 < γ → γ ≤ 1 → ∀ (K Nshot : ℕ),
      noisyPowerLawFisherInfo β γ K Nshot θ ≤ C * (Nshot : ℝ) * γ ^ (-(2 / (1 - β))) := by
  set η : ℝ := (1 - β) / (2 * β)
  have hη : 0 < η := div_pos (by linarith) (by linarith)
  have hsin2_pos : 0 < Real.sin (2 * θ) ^ 2 := by
    have h1 : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    exact sq_pos_of_pos h1
  set p : ℕ := ⌈2 + 2 / η⌉₊ + 1
  have hp_ge : 2 + 2 / η < (p : ℝ) := by
    have h1 : 2 + 2 / η ≤ (⌈2 + 2 / η⌉₊ : ℝ) := Nat.le_ceil _
    simp only [p]; push_cast; linarith
  have hp_eta : 2 < ((p : ℝ) - 2) * η := by
    have h1 : 2 / η < (p : ℝ) - 2 := by linarith
    rwa [div_lt_iff₀ hη] at h1
  have hexp_eq : 2 + 1 / η = 2 / (1 - β) := by
    simp only [η]; field_simp; ring
  set C0 : ℝ := 16 + 400 * (2 : ℝ) ^ (1 / η) +
      288 * (Nat.factorial p : ℝ) * (2 : ℝ) ^ p * (2 : ℝ) ^ ((2 - ((p : ℝ) - 2) * η) / η)
  refine ⟨C0 / Real.sin (2 * θ) ^ 2, by positivity, fun {γ} hγ0 hγ1 K Nshot ↦ ?_⟩
  have hγ_ge1 : (1 : ℝ) ≤ γ ^ (-(2 / (1 - β))) := by
    rw [Real.rpow_neg (le_of_lt hγ0)]
    have h1mβ : 0 < 1 - β := by linarith
    have hle : γ ^ (2 / (1 - β)) ≤ 1 :=
      Real.rpow_le_one (le_of_lt hγ0) hγ1 (div_nonneg (by norm_num) (le_of_lt h1mβ))
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hγ0 _)).mpr hle
  unfold noisyPowerLawFisherInfo
  have hbound_sum :
      ∑ k ∈ Finset.range (K + 1),
        ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2 *
          (4 * Real.exp (-2 * γ * (powerLawDepth β k : ℝ)) *
              Real.sin (2 * ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) * θ) ^ 2 /
            (1 - Real.exp (-2 * γ * (powerLawDepth β k : ℝ)) *
              Real.cos (2 * ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) * θ) ^ 2)) ≤
        C0 * γ ^ (-(2 / (1 - β))) := by
    have hstep1 :
        ∑ k ∈ Finset.range (K + 1),
          ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2 *
            (4 * Real.exp (-2 * γ * (powerLawDepth β k : ℝ)) *
                Real.sin (2 * ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) * θ) ^ 2 /
              (1 - Real.exp (-2 * γ * (powerLawDepth β k : ℝ)) *
                Real.cos (2 * ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) * θ) ^ 2)) ≤
          ∑ k ∈ Finset.range (K + 1),
            16 * ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2 *
              Real.exp (-(γ * (powerLawDepth β k : ℝ))) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hfac := noisy_fisher_factor_le_exp
        (u := γ * (powerLawDepth β k : ℝ))
        (φ := 2 * ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) * θ) (by positivity)
      have heq : -2 * γ * (powerLawDepth β k : ℝ) = -2 * (γ * (powerLawDepth β k : ℝ)) := by ring
      rw [heq]
      have hnn : 0 ≤ ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hfac hnn
      linarith
    refine hstep1.trans ?_
    set L : ℕ := ⌊(2 / γ) ^ (1 / η)⌋₊
    have h2γ_ge2 : (2 : ℝ) ≤ 2 / γ := by
      rw [le_div_iff₀ hγ0]; linarith
    have hL_real_ge1 : (1 : ℝ) ≤ (2 / γ) ^ (1 / η) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hL_ge1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.floor_pos.mpr hL_real_ge1))
    have hL_le : (L : ℝ) ≤ (2 / γ) ^ (1 / η) := Nat.floor_le (by positivity)
    have hL1_gt : (2 / γ) ^ (1 / η) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have hrange_eq : Finset.range (K + 1) =
        insert 0 (Finset.Icc 1 (min K L) ∪ Finset.Icc (L + 1) K) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (min K L)) (Finset.Icc (L + 1) K) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    have h0_notmem : 0 ∉ Finset.Icc 1 (min K L) ∪ Finset.Icc (L + 1) K := by
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    rw [hrange_eq, Finset.sum_insert h0_notmem, Finset.sum_union hdisj]
    have hpart0 : 16 * ((2 * powerLawDepth β 0 + 1 : ℕ) : ℝ) ^ 2 *
        Real.exp (-(γ * (powerLawDepth β 0 : ℝ))) ≤ 16 * γ ^ (-(2 / (1 - β))) := by
      have hm0 : powerLawDepth β 0 = 0 := by
        have hη_ne : (1 - β) / (2 * β) ≠ 0 := ne_of_gt hη
        simp [powerLawDepth, Real.zero_rpow hη_ne]
      rw [hm0]
      simp only [mul_zero, zero_add, Nat.cast_one, one_pow, Nat.cast_zero, neg_zero, Real.exp_zero,
        mul_one]
      linarith
    have hpart1 : ∑ k ∈ Finset.Icc 1 (min K L),
        16 * ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2 *
          Real.exp (-(γ * (powerLawDepth β k : ℝ))) ≤
        400 * (2 : ℝ) ^ (1 / η) * γ ^ (-(2 / (1 - β))) := by
      have hterm1 : ∀ k ∈ Finset.Icc 1 (min K L),
          16 * ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2 *
            Real.exp (-(γ * (powerLawDepth β k : ℝ))) ≤ 400 * γ ^ (-2 : ℝ) := by
        intro k hk
        have hkL : (k : ℝ) ≤ (2 / γ) ^ (1 / η) :=
          le_trans (by exact_mod_cast (le_trans (Finset.mem_Icc.mp hk).2 (min_le_right K L))) hL_le
        have hkη : (k : ℝ) ^ η ≤ 2 / γ := by
          have h1 := Real.rpow_le_rpow (Nat.cast_nonneg k) hkL (le_of_lt hη)
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hη),
            Real.rpow_one] at h1
          exact h1
        have hm_le : (powerLawDepth β k : ℝ) ≤ 2 / γ :=
          (Nat.floor_le (by positivity)).trans hkη
        have h2m1 : ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ≤ 5 / γ := by
          push_cast
          have h1γ : 1 ≤ 1 / γ := (one_le_div hγ0).mpr hγ1
          have h5 : 2 * (2 / γ) + 1 / γ = 5 / γ := by ring
          linarith
        have hexp_le1 : Real.exp (-(γ * (powerLawDepth β k : ℝ))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (powerLawDepth β k)])
        have hsq : ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2 ≤ 25 * γ ^ (-2 : ℝ) := by
          have h1 : ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2 ≤ (5 / γ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h2m1 2
          have h2 : (5 / γ) ^ 2 = 25 * γ ^ (-2 : ℝ) := by
            rw [div_pow, Real.rpow_neg (le_of_lt hγ0), Real.rpow_two]
            ring
          linarith
        nlinarith [Real.exp_pos (-(γ * (powerLawDepth β k : ℝ)))]
      calc ∑ k ∈ Finset.Icc 1 (min K L),
            16 * ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2 *
              Real.exp (-(γ * (powerLawDepth β k : ℝ)))
          ≤ ∑ _k ∈ Finset.Icc 1 (min K L), (400 * γ ^ (-2 : ℝ)) :=
            Finset.sum_le_sum hterm1
        _ = ((Finset.Icc 1 (min K L)).card : ℝ) * (400 * γ ^ (-2 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * (400 * γ ^ (-2 : ℝ)) := by
            have hcard : (Finset.Icc 1 (min K L)).card ≤ L := by
              rw [Nat.card_Icc]; omega
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ ≤ (2 / γ) ^ (1 / η) * (400 * γ ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hL_le (by positivity)
        _ = 400 * (2 : ℝ) ^ (1 / η) * γ ^ (-(2 / (1 - β))) := by
            rw [Real.div_rpow (by norm_num) (le_of_lt hγ0), div_eq_mul_inv,
              ← Real.rpow_neg (le_of_lt hγ0)]
            have hmul_pow : γ ^ (-(1 / η)) * γ ^ (-2 : ℝ) = γ ^ (-(2 / (1 - β))) := by
              rw [← Real.rpow_add hγ0]
              congr 1; linarith [hexp_eq]
            calc (2 : ℝ) ^ (1 / η) * γ ^ (-(1 / η)) * (400 * γ ^ (-2 : ℝ))
                = 400 * (2 : ℝ) ^ (1 / η) * (γ ^ (-(1 / η)) * γ ^ (-2 : ℝ)) := by ring
              _ = _ := by rw [hmul_pow]
    have hpart2 : ∑ k ∈ Finset.Icc (L + 1) K,
        16 * ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2 *
          Real.exp (-(γ * (powerLawDepth β k : ℝ))) ≤
        288 * (Nat.factorial p : ℝ) * (2 : ℝ) ^ p *
          (2 : ℝ) ^ ((2 - ((p : ℝ) - 2) * η) / η) * γ ^ (-(2 / (1 - β))) := by
      set M_const : ℝ := 144 * (Nat.factorial p : ℝ) * (2 : ℝ) ^ p *
          (2 : ℝ) ^ ((2 - ((p : ℝ) - 2) * η) / η) * γ ^ (-(2 + 2 / η))
      have hterm2 : ∀ k ∈ Finset.Icc (L + 1) K,
          16 * ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2 *
            Real.exp (-(γ * (powerLawDepth β k : ℝ))) ≤
          144 * (Nat.factorial p : ℝ) * (2 : ℝ) ^ p *
            (2 : ℝ) ^ ((2 - ((p : ℝ) - 2) * η) / η) * γ ^ (-(2 + 2 / η)) *
            (1 / ((k : ℝ) ^ 2)) := by
        intro k hk
        have hk_ge_L1 : (L : ℝ) + 1 ≤ (k : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hk_gt : (2 / γ) ^ (1 / η) < (k : ℝ) := lt_of_lt_of_le hL1_gt hk_ge_L1
        have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk_gt
        have hkη_gt : 2 / γ < (k : ℝ) ^ η := by
          have h1 := Real.rpow_lt_rpow (by positivity) hk_gt hη
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hη),
            Real.rpow_one] at h1
        have hkη_ge2 : (2 : ℝ) ≤ (k : ℝ) ^ η := by linarith
        have hm_low : (k : ℝ) ^ η / 2 ≤ (powerLawDepth β k : ℝ) := by
          have hfl := Nat.lt_floor_add_one ((k : ℝ) ^ η)
          have hdef : (powerLawDepth β k : ℝ) = (⌊(k : ℝ) ^ η⌋₊ : ℝ) := rfl
          rw [hdef]
          linarith
        have hm_up : (powerLawDepth β k : ℝ) ≤ (k : ℝ) ^ η := Nat.floor_le (by positivity)
        have h2m1_sq : ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * (k : ℝ) ^ (2 * η) := by
          have h1 : ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) ^ η := by
            push_cast; linarith
          have h2 : ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2 ≤ (3 * (k : ℝ) ^ η) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          have h3 : (3 * (k : ℝ) ^ η) ^ 2 = 9 * (k : ℝ) ^ (2 * η) := by
            rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ η) 2, ← Real.rpow_mul (le_of_lt hk_pos)]
            norm_num
            rw [mul_comm η 2]
          linarith
        have hexp_le : Real.exp (-(γ * (powerLawDepth β k : ℝ))) ≤
            (Nat.factorial p : ℝ) * (2 : ℝ) ^ p * γ ^ (-(p : ℝ)) * (k : ℝ) ^ (-((p : ℝ) * η)) := by
          have h1 : Real.exp (-(γ * (powerLawDepth β k : ℝ))) ≤
              Real.exp (-(γ * (k : ℝ) ^ η / 2)) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hu_pos : 0 < γ * (k : ℝ) ^ η / 2 := by positivity
          have h2 := exp_neg_le_factorial_div_pow hu_pos p
          refine (h1.trans h2).trans_eq ?_
          rw [div_pow, mul_pow, div_div_eq_mul_div,
            ← Real.rpow_natCast γ p, ← Real.rpow_natCast ((k : ℝ) ^ η) p,
            ← Real.rpow_mul (le_of_lt hk_pos),
            div_eq_mul_inv, mul_inv, ← Real.rpow_neg (le_of_lt hγ0),
            ← Real.rpow_neg (le_of_lt hk_pos)]
          have hmul_comm : η * (p : ℝ) = (p : ℝ) * η := mul_comm η (p : ℝ)
          rw [hmul_comm]
          ring
        have hk_pow : (k : ℝ) ^ (2 * η) * (k : ℝ) ^ (-((p : ℝ) * η)) ≤
            (2 : ℝ) ^ ((2 - ((p : ℝ) - 2) * η) / η) *
              γ ^ (-((2 - ((p : ℝ) - 2) * η) / η)) * (1 / (k : ℝ) ^ 2) := by
          have h1 : (k : ℝ) ^ (2 * η) * (k : ℝ) ^ (-((p : ℝ) * η)) =
              (k : ℝ) ^ (2 - ((p : ℝ) - 2) * η) * (1 / (k : ℝ) ^ 2) := by
            rw [← Real.rpow_add hk_pos, one_div, ← Real.rpow_two, ← Real.rpow_neg (le_of_lt hk_pos),
              ← Real.rpow_add hk_pos]
            congr 1; ring
          rw [h1]
          have hneg_exp : 2 - ((p : ℝ) - 2) * η ≤ 0 := by linarith
          have h2 : (k : ℝ) ^ (2 - ((p : ℝ) - 2) * η) ≤
              ((2 / γ) ^ (1 / η)) ^ (2 - ((p : ℝ) - 2) * η) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (le_of_lt hk_gt) hneg_exp
          rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div,
            Real.div_rpow (by norm_num) (le_of_lt hγ0), div_eq_mul_inv,
            ← Real.rpow_neg (le_of_lt hγ0)] at h2
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        have hγ_combine : γ ^ (-(p : ℝ)) * γ ^ (-((2 - ((p : ℝ) - 2) * η) / η)) =
            γ ^ (-(2 + 2 / η)) := by
          rw [← Real.rpow_add hγ0]
          congr 1
          field_simp
          ring
        have hstep_a :
            16 * ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2 *
              Real.exp (-(γ * (powerLawDepth β k : ℝ))) ≤
            16 * (9 * (k : ℝ) ^ (2 * η)) *
              ((Nat.factorial p : ℝ) * (2 : ℝ) ^ p * γ ^ (-(p : ℝ)) *
                (k : ℝ) ^ (-((p : ℝ) * η))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h2m1_sq (by norm_num)) hexp_le
            (le_of_lt (Real.exp_pos _)) (by positivity)
        have hstep_b :
            16 * (9 * (k : ℝ) ^ (2 * η)) *
              ((Nat.factorial p : ℝ) * (2 : ℝ) ^ p * γ ^ (-(p : ℝ)) *
                (k : ℝ) ^ (-((p : ℝ) * η))) =
            144 * (Nat.factorial p : ℝ) * (2 : ℝ) ^ p * γ ^ (-(p : ℝ)) *
              ((k : ℝ) ^ (2 * η) * (k : ℝ) ^ (-((p : ℝ) * η))) := by ring
        have hstep_c := mul_le_mul_of_nonneg_left hk_pow
          (by positivity : 0 ≤ 144 * (Nat.factorial p : ℝ) * (2 : ℝ) ^ p * γ ^ (-(p : ℝ)))
        have hstep_d :
            144 * (Nat.factorial p : ℝ) * (2 : ℝ) ^ p * γ ^ (-(p : ℝ)) *
              ((2 : ℝ) ^ ((2 - ((p : ℝ) - 2) * η) / η) *
                γ ^ (-((2 - ((p : ℝ) - 2) * η) / η)) * (1 / (k : ℝ) ^ 2)) =
            144 * (Nat.factorial p : ℝ) * (2 : ℝ) ^ p *
              (2 : ℝ) ^ ((2 - ((p : ℝ) - 2) * η) / η) *
              (γ ^ (-(p : ℝ)) * γ ^ (-((2 - ((p : ℝ) - 2) * η) / η))) *
              (1 / (k : ℝ) ^ 2) := by ring
        rw [hγ_combine] at hstep_d
        linarith
      have hsum_le : ∑ k ∈ Finset.Icc (L + 1) K,
          16 * ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2 *
            Real.exp (-(γ * (powerLawDepth β k : ℝ))) ≤
          M_const * (1 / (L : ℝ)) := by
        calc ∑ k ∈ Finset.Icc (L + 1) K,
              16 * ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2 *
                Real.exp (-(γ * (powerLawDepth β k : ℝ)))
            ≤ ∑ k ∈ Finset.Icc (L + 1) K, M_const * (1 / ((k : ℝ) ^ 2)) :=
              Finset.sum_le_sum hterm2
          _ = M_const * ∑ k ∈ Finset.Icc (L + 1) K, (1 : ℝ) / ((k : ℝ) ^ 2) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ M_const * (1 / (L : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le L K hL_ge1) (by positivity)
      have hinvL : 1 / (L : ℝ) ≤ 2 * γ ^ (1 / η) := by
        have hL2 : (2 / γ) ^ (1 / η) ≤ 2 * (L : ℝ) := by
          have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
          linarith
        have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / η) := Real.one_le_rpow (by norm_num) (by positivity)
        have hγL : γ ^ (-(1 / η)) ≤ 2 * (L : ℝ) := by
          have hdiv : (2 / γ) ^ (1 / η) = (2 : ℝ) ^ (1 / η) * γ ^ (-(1 / η)) := by
            rw [Real.div_rpow (by norm_num) (le_of_lt hγ0), div_eq_mul_inv,
              ← Real.rpow_neg (le_of_lt hγ0)]
          rw [hdiv] at hL2
          nlinarith [Real.rpow_pos_of_pos hγ0 (-(1 / η))]
        have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_ge1
        rw [div_le_iff₀ hLpos]
        have hinv : γ ^ (1 / η) * γ ^ (-(1 / η)) = 1 := by
          rw [← Real.rpow_add hγ0, add_neg_cancel, Real.rpow_zero]
        nlinarith [Real.rpow_pos_of_pos hγ0 (1 / η)]
      have hmul_tail := hsum_le.trans (mul_le_mul_of_nonneg_left hinvL (by positivity))
      have hγ_final : γ ^ (-(2 + 2 / η)) * γ ^ (1 / η) = γ ^ (-(2 / (1 - β))) := by
        rw [← Real.rpow_add hγ0]
        congr 1
        have h1 : -(2 + 2 / η) + 1 / η = -(2 + 1 / η) := by ring
        rw [h1, hexp_eq]
      calc ∑ k ∈ Finset.Icc (L + 1) K,
            16 * ((2 * powerLawDepth β k + 1 : ℕ) : ℝ) ^ 2 *
              Real.exp (-(γ * (powerLawDepth β k : ℝ)))
          ≤ M_const * (2 * γ ^ (1 / η)) := hmul_tail
        _ = 288 * (Nat.factorial p : ℝ) * (2 : ℝ) ^ p *
              (2 : ℝ) ^ ((2 - ((p : ℝ) - 2) * η) / η) *
              (γ ^ (-(2 + 2 / η)) * γ ^ (1 / η)) := by simp only [M_const]; ring
        _ = _ := by rw [hγ_final]
    linarith
  have hpref : 0 ≤ (Nshot : ℝ) / Real.sin (2 * θ) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbound_sum hpref
  calc (Nshot : ℝ) / Real.sin (2 * θ) ^ 2 * _
      ≤ (Nshot : ℝ) / Real.sin (2 * θ) ^ 2 * (C0 * γ ^ (-(2 / (1 - β)))) := hmul
    _ = C0 / Real.sin (2 * θ) ^ 2 * (Nshot : ℝ) * γ ^ (-(2 / (1 - β))) := by ring

/-- **Proposition 2.5 (`prop:pwl_exponent_noise`, `main.tex:437–441`)**:
given target error `ε` and depolarizing noise level `γ` with `0 < ε < γ < 1`, picking
`β = 1 - c · (log γ / log ε)` with `c ∈ (0, 1]` yields:
1. a valid power-law parameter `β ∈ (0, 1)`,
2. Cramér–Rao noise floor `γ^{1 / (1 - β)} = ε^{1 / c} ≤ ε` (exact equality at `c = 1`),
3. at `c = 1`, depth scaling `ε^{-(1 - β)} = γ⁻¹` and call scaling `ε^{-(1 + β)} = γ / ε²`. -/
theorem optimal_powerLaw_exponent_noise {ε γ c : ℝ}
    (hε0 : 0 < ε) (hεγ : ε < γ) (hγ1 : γ < 1) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    let β : ℝ := 1 - c * (Real.log γ / Real.log ε)
    0 < β ∧ β < 1 ∧
    γ ^ (1 / (1 - β)) = ε ^ (1 / c) ∧
    γ ^ (1 / (1 - β)) ≤ ε ∧
    (c = 1 → ε ^ (-(1 - β)) = γ⁻¹ ∧ ε ^ (-(1 + β)) = γ / ε ^ 2) := by
  intro β
  have hγ0 : 0 < γ := lt_trans hε0 hεγ
  have hε1 : ε < 1 := lt_trans hεγ hγ1
  have hlogγ_neg : Real.log γ < 0 := Real.log_neg hγ0 hγ1
  have hlogε_neg : Real.log ε < 0 := Real.log_neg hε0 hε1
  have hlog_lt : Real.log ε < Real.log γ := Real.log_lt_log hε0 hεγ
  have hratio_pos : 0 < Real.log γ / Real.log ε := div_pos_of_neg_of_neg hlogγ_neg hlogε_neg
  have hratio_lt1 : Real.log γ / Real.log ε < 1 := by
    rw [div_lt_one_of_neg hlogε_neg]
    exact hlog_lt
  have hβ0 : 0 < β := by
    simp only [β]
    nlinarith
  have hβ1 : β < 1 := by
    simp only [β]
    nlinarith
  have h1mβ : 1 - β = c * (Real.log γ / Real.log ε) := by simp only [β]; ring
  have hfloor : γ ^ (1 / (1 - β)) = ε ^ (1 / c) := by
    rw [Real.rpow_def_of_pos hγ0, Real.rpow_def_of_pos hε0, h1mβ]
    congr 1
    have hlogγ_ne : Real.log γ ≠ 0 := ne_of_lt hlogγ_neg
    have hlogε_ne : Real.log ε ≠ 0 := ne_of_lt hlogε_neg
    have hc_ne : c ≠ 0 := ne_of_gt hc0
    field_simp
  have hfloor_le : γ ^ (1 / (1 - β)) ≤ ε := by
    rw [hfloor]
    have h1c : 1 ≤ 1 / c := (one_le_div hc0).mpr hc1
    calc ε ^ (1 / c) ≤ ε ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε0 (le_of_lt hε1) h1c
      _ = ε := Real.rpow_one ε
  refine ⟨hβ0, hβ1, hfloor, hfloor_le, ?_⟩
  rintro rfl
  have h1mβ1 : 1 - β = Real.log γ / Real.log ε := by simp only [β]; ring
  have h1pβ1 : 1 + β = 2 - Real.log γ / Real.log ε := by simp only [β]; ring
  have hlogε_ne : Real.log ε ≠ 0 := ne_of_lt hlogε_neg
  constructor
  · rw [h1mβ1, Real.rpow_def_of_pos hε0]
    have hexp : Real.log ε * -(Real.log γ / Real.log ε) = -Real.log γ := by
      field_simp
    rw [hexp, Real.exp_neg, Real.exp_log hγ0]
  · rw [h1pβ1, Real.rpow_def_of_pos hε0]
    have hexp : Real.log ε * -(2 - Real.log γ / Real.log ε) = Real.log γ - 2 * Real.log ε := by
      field_simp; ring
    rw [hexp, Real.exp_sub, Real.exp_log hγ0,
      show (2 : ℝ) * Real.log ε = Real.log (ε ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_log (sq_pos_of_pos hε0)]

end NoisyPowerLaw

end Papers.arxiv_2012_03348
