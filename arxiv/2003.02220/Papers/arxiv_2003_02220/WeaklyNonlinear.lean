module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stuart J. Thomson, Matthew Durey, Rodolfo
   R. Rosales, "Collective vibrations of a hydrodynamic active lattice", arXiv:2003.02220 (v1),
   https://arxiv.org/abs/2003.02220, DOI: https://doi.org/10.1098/rspa.2020.0155. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_02220.Model
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weakly Nonlinear Stuart–Landau Analysis and Hopf Classification

Formalization of Section 4 and Appendix A of Thomson, Durey, and Rosales (`arXiv:2003.02220v1`).

## Main declarations

- `Papers.arxiv_2003_02220.dispersionRel`, `alpha0Coeff`, `a1Coeff`, `a2Coeff`, `a1TildeCoeff`,
  `alpha1Coeff`, `alpha2Coeff`, `alpha3Coeff`, `gamma1Coeff`, `gamma2Coeff`, `gamma3Coeff`: linear
  dispersion relation, exact multiple-scales coefficients, and derivative identities
  $\alpha_0 = \partial_\lambda \mathcal{D}_0(0; \nu_c)$,
  $\alpha_1 = \partial_\lambda \mathcal{D}_{k_c}(\mathrm{i}\omega_c; \nu_c)$, and
  $\alpha_2 = \partial_\nu \mathcal{D}_{k_c}(\mathrm{i}\omega_c; \nu_c)$ (Appendix A).
- `Papers.arxiv_2003_02220.a2Coeff_eq_sin_sum`, `half_mode_coeffs_zero`: sine-sum identity for
  $a_2$ and vanishing of $a_1, \tilde{a}_1, a_2, \gamma_3$ when $k_c = N / 2$.
- `Papers.arxiv_2003_02220.orderTwoForcing_eq_harmonic_expansion`, `orderTwo_drift_eq_iff`:
  $O(\varepsilon^2)$ spatial lattice-convolution harmonic expansion and drift solvability
  (Eqs. (22) and (28)–(34)). The $O(\varepsilon^3)$ auxiliary ODEs, PDE solution, and
  spatial-convolution derivation of Eqs. (35)–(38) are formalized in
  `Papers.arxiv_2003_02220.OrderThree`.
- `Papers.arxiv_2003_02220.stuartLandau_polar_iff`, `supercritical_hopf_limitCycle`,
  `subcritical_hopf_no_pos_equilibrium`: polar reduction (Eqs. (23)–(24)), supercritical limit
  cycle (Eq. (20)), and subcritical non-existence.

## Source correspondence

- `hopf.tex`, Section 4 (Eqs. (20)–(24)) and Appendix A (Eqs. (25)–(34); Eqs. (35)–(38) in
  `OrderThree.lean`).
-/

public section

namespace Papers.arxiv_2003_02220

open Real Complex

/-! ### Dispersion Relation and Multiple-Scales Coefficients -/

private noncomputable def Hderiv (r : ℕ) (H : ℝ → ℝ) (Λ : ℝ) (N : ℕ) (n : Fin N) : ℝ :=
  iteratedDeriv r H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)

/-- Discrete Fourier mode sum $\sum_{n=1}^N e^{-\mathrm{i} q n \alpha} \mathcal{H}^{(r)}(n\delta)$
of the $r$-th derivative of the wave kernel on the equispaced lattice (Appendix A). -/
noncomputable def derivModeSum (r : ℕ) (H : ℝ → ℝ) (Λ : ℝ) (N : ℕ) (q : ℤ) : ℂ :=
  ∑ n : Fin N, Complex.exp (-Complex.I * (q : ℂ) * ((n.1 + 1 : ℕ) : ℂ) *
    Complex.ofReal (angularSpacing N)) * Complex.ofReal (Hderiv r H Λ N n)

theorem derivModeSum_def (r : ℕ) (H : ℝ → ℝ) (Λ : ℝ) (N : ℕ) (q : ℤ) :
    derivModeSum r H Λ N q =
      ∑ n : Fin N, Complex.exp (-Complex.I * (q : ℂ) * ((n.1 + 1 : ℕ) : ℂ) *
        Complex.ofReal (angularSpacing N)) *
        Complex.ofReal (iteratedDeriv r H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) := by
  unfold derivModeSum Hderiv; rfl

private noncomputable def derivReModeSum (r : ℕ) (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) : ℂ :=
  ∑ n : Fin N, Complex.ofReal (Hderiv r H Λ N n) *
    Complex.ofReal ((Complex.exp (-Complex.I * (k_c : ℂ) * ((n.1 + 1 : ℕ) : ℂ) *
      Complex.ofReal (angularSpacing N)) /
        (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c)).re)

private noncomputable def derivImModeSum (r : ℕ) (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) : ℂ :=
  ∑ n : Fin N, Complex.ofReal (Hderiv r H Λ N n) *
    Complex.ofReal ((Complex.exp (-Complex.I * (k_c : ℂ) * ((n.1 + 1 : ℕ) : ℂ) *
      Complex.ofReal (angularSpacing N)) /
        (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c)).im)

/-- Linear dispersion relation $\mathcal{D}_k(\lambda; \nu)$ (Appendix A). -/
noncomputable def dispersionRel (H : ℝ → ℝ) (Λ ν : ℝ) (N k : ℕ) (lam : ℂ) : ℂ :=
  lam ^ 2 + lam + Complex.ofReal (dctCoeff H Λ N 0 / ν) -
    Complex.ofReal (dctCoeff H Λ N k) / (lam + Complex.ofReal ν)

theorem dispersionRel_def (H : ℝ → ℝ) (Λ ν : ℝ) (N k : ℕ) (lam : ℂ) :
    dispersionRel H Λ ν N k lam = lam ^ 2 + lam + Complex.ofReal (dctCoeff H Λ N 0 / ν) -
      Complex.ofReal (dctCoeff H Λ N k) / (lam + Complex.ofReal ν) := by unfold dispersionRel; rfl

/-- Drift solvability coefficient $\alpha_0 = \partial_\lambda \mathcal{D}_0(0; \nu_c)$
(Appendix A). -/
noncomputable def alpha0Coeff (H : ℝ → ℝ) (Λ ν_c : ℝ) (N : ℕ) : ℝ :=
  1 + (1 / ν_c ^ 2) * ∑ n : Fin N, iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)

theorem alpha0Coeff_def (H : ℝ → ℝ) (Λ ν_c : ℝ) (N : ℕ) :
    alpha0Coeff H Λ ν_c N = 1 + (1 / ν_c ^ 2) *
      ∑ n : Fin N, iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) := by
  unfold alpha0Coeff; rfl

/-- Equivalent form $\alpha_0 = 1 + c_0 / \nu_c^2$. -/
theorem alpha0Coeff_eq_one_add_dctCoeff_zero (H : ℝ → ℝ) (Λ ν_c : ℝ) (N : ℕ) :
    alpha0Coeff H Λ ν_c N = 1 + dctCoeff H Λ N 0 / ν_c ^ 2 := by
  rw [alpha0Coeff_def, dctCoeff_def]
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, one_mul]; ring

/-- Second-harmonic forcing coefficient $a_1$ (Appendix A). -/
noncomputable def a1Coeff (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) : ℂ :=
  ((1 : ℂ) / (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c)) *
    derivModeSum 3 H Λ N (k_c : ℤ) -
  ((1 : ℂ) / (2 * (Complex.ofReal ν_c + 2 * Complex.I * Complex.ofReal ω_c))) *
    derivModeSum 3 H Λ N (2 * (k_c : ℤ))

/-- Self-induced drift coupling coefficient $a_2$ (Appendix A). -/
noncomputable def a2Coeff (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) : ℝ :=
  2 * (((1 : ℂ) / (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c)) *
    derivModeSum 3 H Λ N (k_c : ℤ)).re

/-- Rescaled coefficient $\tilde{a}_1 = a_1 / \mathcal{D}_{2k_c}(2\mathrm{i}\omega_c; \nu_c)$
(Appendix A). -/
noncomputable def a1TildeCoeff (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) : ℂ :=
  a1Coeff H Λ ν_c ω_c N k_c /
    (((2 : ℂ) * Complex.I * Complex.ofReal ω_c) ^ 2 + (2 : ℂ) * Complex.I * Complex.ofReal ω_c +
      Complex.ofReal (dctCoeff H Λ N 0 / ν_c) - Complex.ofReal (dctCoeff H Λ N (2 * k_c)) /
        ((2 : ℂ) * Complex.I * Complex.ofReal ω_c + Complex.ofReal ν_c))

/-- Expression of $\tilde{a}_1$ via `dispersionRel`. -/
theorem a1TildeCoeff_eq_div_dispersionRel (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) :
    a1TildeCoeff H Λ ν_c ω_c N k_c = a1Coeff H Λ ν_c ω_c N k_c /
      dispersionRel H Λ ν_c N (2 * k_c) (2 * Complex.I * Complex.ofReal ω_c) := by
  unfold a1TildeCoeff dispersionRel; rfl

/-- Stuart–Landau time-derivative coefficient
$\alpha_1 = \partial_\lambda \mathcal{D}_{k_c}(\mathrm{i}\omega_c; \nu_c)$ (Appendix A). -/
noncomputable def alpha1Coeff (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) : ℂ :=
  2 * Complex.I * Complex.ofReal ω_c + 1 +
    Complex.ofReal (dctCoeff H Λ N k_c) / (Complex.I * Complex.ofReal ω_c + Complex.ofReal ν_c) ^ 2

theorem alpha1Coeff_def (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) :
    alpha1Coeff H Λ ν_c ω_c N k_c = 2 * Complex.I * Complex.ofReal ω_c + 1 +
      Complex.ofReal (dctCoeff H Λ N k_c) /
        (Complex.I * Complex.ofReal ω_c + Complex.ofReal ν_c) ^ 2 := by
  unfold alpha1Coeff; rfl

/-- Stuart–Landau linear unfolding coefficient
$\alpha_2 = \partial_\nu \mathcal{D}_{k_c}(\mathrm{i}\omega_c; \nu_c)$ (Appendix A). -/
noncomputable def alpha2Coeff (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) : ℂ :=
  -Complex.ofReal (dctCoeff H Λ N 0 / ν_c ^ 2) +
    Complex.ofReal (dctCoeff H Λ N k_c) / (Complex.I * Complex.ofReal ω_c + Complex.ofReal ν_c) ^ 2

theorem alpha2Coeff_def (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) :
    alpha2Coeff H Λ ν_c ω_c N k_c = -Complex.ofReal (dctCoeff H Λ N 0 / ν_c ^ 2) +
      Complex.ofReal (dctCoeff H Λ N k_c) /
        (Complex.I * Complex.ofReal ω_c + Complex.ofReal ν_c) ^ 2 := by
  unfold alpha2Coeff; rfl

/-- Stuart–Landau cubic saturation coefficient $\alpha_3$ (Appendix A). -/
noncomputable def alpha3Coeff (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) : ℂ :=
  Complex.ofReal (3 / (2 * ν_c)) * derivModeSum 4 H Λ N 0 - derivReModeSum 4 H Λ ν_c ω_c N k_c +
  Complex.ofReal (1 / 2) * derivModeSum 4 H Λ N (2 * (k_c : ℤ)) /
    (Complex.ofReal ν_c + 2 * Complex.I * Complex.ofReal ω_c) -
  derivModeSum 4 H Λ N (k_c : ℤ) / (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c) +
  2 * Complex.I * a1TildeCoeff H Λ ν_c ω_c N k_c * derivImModeSum 3 H Λ ν_c ω_c N k_c -
  a1TildeCoeff H Λ ν_c ω_c N k_c * derivModeSum 3 H Λ N (2 * (k_c : ℤ)) /
    (Complex.ofReal ν_c + 2 * Complex.I * Complex.ofReal ω_c) -
  Complex.ofReal (a2Coeff H Λ ν_c ω_c N k_c / alpha0Coeff H Λ ν_c N) *
    derivModeSum 3 H Λ N (k_c : ℤ) / (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c) ^ 2

/-- Normalised Stuart–Landau linear coefficient $\gamma_1 = \alpha_2 / \alpha_1$ (Eq. (21)). -/
noncomputable def gamma1Coeff (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) : ℂ :=
  alpha2Coeff H Λ ν_c ω_c N k_c / alpha1Coeff H Λ ν_c ω_c N k_c

theorem gamma1Coeff_def (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) :
    gamma1Coeff H Λ ν_c ω_c N k_c =
      alpha2Coeff H Λ ν_c ω_c N k_c / alpha1Coeff H Λ ν_c ω_c N k_c := by unfold gamma1Coeff; rfl

/-- Normalised Stuart–Landau cubic coefficient $\gamma_2 = \alpha_3 / \alpha_1$ (Eq. (21)). -/
noncomputable def gamma2Coeff (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) : ℂ :=
  alpha3Coeff H Λ ν_c ω_c N k_c / alpha1Coeff H Λ ν_c ω_c N k_c

theorem gamma2Coeff_def (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) :
    gamma2Coeff H Λ ν_c ω_c N k_c =
      alpha3Coeff H Λ ν_c ω_c N k_c / alpha1Coeff H Λ ν_c ω_c N k_c := by unfold gamma2Coeff; rfl

/-- Normalised drift coefficient $\gamma_3 = a_2 / \alpha_0$ (Eq. (22)). -/
noncomputable def gamma3Coeff (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) : ℝ :=
  a2Coeff H Λ ν_c ω_c N k_c / alpha0Coeff H Λ ν_c N

theorem gamma3Coeff_def (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) :
    gamma3Coeff H Λ ν_c ω_c N k_c =
      a2Coeff H Λ ν_c ω_c N k_c / alpha0Coeff H Λ ν_c N := by unfold gamma3Coeff; rfl

/-- Derivative identity $\partial_\lambda \mathcal{D}_0(0; \nu_c) = \alpha_0$ (Appendix A). -/
theorem hasDerivAt_dispersionRel_lam_zero {H : ℝ → ℝ} {Λ ν_c : ℝ} (hν : ν_c ≠ 0) (N : ℕ) :
    HasDerivAt (fun lam : ℂ ↦ dispersionRel H Λ ν_c N 0 lam)
      (Complex.ofReal (alpha0Coeff H Λ ν_c N)) 0 := by
  have hνC : (0 : ℂ) + Complex.ofReal ν_c ≠ 0 := by
    simpa [zero_add] using Complex.ofReal_ne_zero.mpr hν
  have h1 : HasDerivAt (fun lam : ℂ ↦ lam ^ 2 + lam + Complex.ofReal (dctCoeff H Λ N 0 / ν_c))
      ((2 : ℂ) * 0 ^ (2 - 1) + 1) 0 :=
    ((hasDerivAt_pow 2 (0 : ℂ)).add (hasDerivAt_id (0 : ℂ))).add_const _
  have h2 : HasDerivAt (fun lam : ℂ ↦ Complex.ofReal (dctCoeff H Λ N 0) /
      (lam + Complex.ofReal ν_c))
      (Complex.ofReal (dctCoeff H Λ N 0) * (-1 / ((0 : ℂ) + Complex.ofReal ν_c) ^ 2)) 0 := by
    have hinv := ((hasDerivAt_id (0 : ℂ)).add_const (Complex.ofReal ν_c)).inv hνC
    simpa [div_eq_mul_inv] using hinv.const_mul (Complex.ofReal (dctCoeff H Λ N 0))
  have hsub := h1.sub h2
  convert hsub using 1
  · ext lam; exact (dispersionRel_def H Λ ν_c N 0 lam).symm
  · rw [alpha0Coeff_eq_one_add_dctCoeff_zero]; push_cast; ring

/-- Derivative identity $\alpha_0 = \partial_\lambda \mathcal{D}_0(0; \nu_c)$ (Appendix A). -/
theorem alpha0Coeff_eq_deriv_dispersionRel {H : ℝ → ℝ} {Λ ν_c : ℝ} (hν : ν_c ≠ 0) (N : ℕ) :
    Complex.ofReal (alpha0Coeff H Λ ν_c N) =
      deriv (fun lam : ℂ ↦ dispersionRel H Λ ν_c N 0 lam) 0 :=
  (hasDerivAt_dispersionRel_lam_zero hν N).deriv.symm

/-- Derivative identity
$\partial_\lambda \mathcal{D}_{k_c}(\mathrm{i}\omega_c; \nu_c) = \alpha_1$ (Appendix A). -/
theorem hasDerivAt_dispersionRel_lam {H : ℝ → ℝ} {Λ ν_c ω_c : ℝ}
    (hden : Complex.I * Complex.ofReal ω_c + Complex.ofReal ν_c ≠ 0) (N k_c : ℕ) :
    HasDerivAt (fun lam : ℂ ↦ dispersionRel H Λ ν_c N k_c lam)
      (alpha1Coeff H Λ ν_c ω_c N k_c) (Complex.I * Complex.ofReal ω_c) := by
  set z : ℂ := Complex.I * Complex.ofReal ω_c
  have h1 : HasDerivAt (fun lam : ℂ ↦ lam ^ 2 + lam + Complex.ofReal (dctCoeff H Λ N 0 / ν_c))
      ((2 : ℂ) * z ^ (2 - 1) + 1) z :=
    ((hasDerivAt_pow 2 z).add (hasDerivAt_id z)).add_const _
  have h2 : HasDerivAt (fun lam : ℂ ↦ Complex.ofReal (dctCoeff H Λ N k_c) /
      (lam + Complex.ofReal ν_c))
      (Complex.ofReal (dctCoeff H Λ N k_c) * (-1 / (z + Complex.ofReal ν_c) ^ 2)) z := by
    have hinv := ((hasDerivAt_id z).add_const (Complex.ofReal ν_c)).inv hden
    simpa [div_eq_mul_inv] using hinv.const_mul (Complex.ofReal (dctCoeff H Λ N k_c))
  have hsub := h1.sub h2
  convert hsub using 1
  · ext lam; exact (dispersionRel_def H Λ ν_c N k_c lam).symm
  · unfold alpha1Coeff; dsimp [z]; ring

/-- Derivative identity
$\alpha_1 = \partial_\lambda \mathcal{D}_{k_c}(\mathrm{i}\omega_c; \nu_c)$ (Appendix A). -/
theorem alpha1Coeff_eq_deriv_dispersionRel {H : ℝ → ℝ} {Λ ν_c ω_c : ℝ}
    (hden : Complex.I * Complex.ofReal ω_c + Complex.ofReal ν_c ≠ 0) (N k_c : ℕ) :
    alpha1Coeff H Λ ν_c ω_c N k_c =
      deriv (fun lam : ℂ ↦ dispersionRel H Λ ν_c N k_c lam) (Complex.I * Complex.ofReal ω_c) :=
  (hasDerivAt_dispersionRel_lam hden N k_c).deriv.symm

/-- Derivative identity
$\partial_\nu \mathcal{D}_{k_c}(\mathrm{i}\omega_c; \nu_c) = \alpha_2$ (Appendix A). -/
theorem hasDerivAt_dispersionRel_nu {H : ℝ → ℝ} {Λ ν_c ω_c : ℝ} (hν : ν_c ≠ 0)
    (hden : Complex.I * Complex.ofReal ω_c + Complex.ofReal ν_c ≠ 0) (N k_c : ℕ) :
    HasDerivAt (fun ν : ℝ ↦ dispersionRel H Λ ν N k_c (Complex.I * Complex.ofReal ω_c))
      (alpha2Coeff H Λ ν_c ω_c N k_c) ν_c := by
  set z : ℂ := Complex.I * Complex.ofReal ω_c
  have hνC : Complex.ofReal ν_c ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  have hof : HasDerivAt (fun ν : ℝ ↦ Complex.ofReal ν) (1 : ℂ) ν_c :=
    Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun ν : ℝ ↦ Complex.ofReal (dctCoeff H Λ N 0 / ν))
      (Complex.ofReal (dctCoeff H Λ N 0) * (-(1 : ℂ) / Complex.ofReal ν_c ^ 2)) ν_c := by
    have hinv := hof.inv hνC
    simpa [Complex.ofReal_div, div_eq_mul_inv] using
      hinv.const_mul (Complex.ofReal (dctCoeff H Λ N 0))
  have h2 : HasDerivAt (fun ν : ℝ ↦ Complex.ofReal (dctCoeff H Λ N k_c) /
      (z + Complex.ofReal ν))
      (Complex.ofReal (dctCoeff H Λ N k_c) * (-(1 : ℂ) / (z + Complex.ofReal ν_c) ^ 2)) ν_c := by
    have hinv := (hof.const_add z).inv hden
    simpa [div_eq_mul_inv] using hinv.const_mul (Complex.ofReal (dctCoeff H Λ N k_c))
  have htot := (h1.const_add (z ^ 2 + z)).sub h2
  convert htot using 1
  · ext ν; exact (dispersionRel_def H Λ ν N k_c z).symm
  · unfold alpha2Coeff; dsimp [z]; push_cast; ring

/-- Derivative identity
$\alpha_2 = \partial_\nu \mathcal{D}_{k_c}(\mathrm{i}\omega_c; \nu_c)$ (Appendix A). -/
theorem alpha2Coeff_eq_deriv_dispersionRel {H : ℝ → ℝ} {Λ ν_c ω_c : ℝ} (hν : ν_c ≠ 0)
    (hden : Complex.I * Complex.ofReal ω_c + Complex.ofReal ν_c ≠ 0) (N k_c : ℕ) :
    alpha2Coeff H Λ ν_c ω_c N k_c =
      deriv (fun ν : ℝ ↦ dispersionRel H Λ ν N k_c (Complex.I * Complex.ofReal ω_c)) ν_c :=
  (hasDerivAt_dispersionRel_nu hν hden N k_c).deriv.symm

/-! ### Exact Coefficient Identities and Out-of-Phase ($k_c = N/2$) Simplification -/

private lemma euler_neg_I (θ : ℝ) : Complex.exp (-Complex.ofReal θ * Complex.I) =
    Complex.ofReal (Real.cos θ) - Complex.ofReal (Real.sin θ) * Complex.I := by
  rw [show -Complex.ofReal θ * Complex.I = Complex.ofReal (-θ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Vanishing of cosine-weighted lattice sums of $\mathcal{H}'''$ for even $\Lambda$-periodic
$\mathcal{H}$ (Appendix A). -/
theorem sum_thirdDeriv_mul_cos_eq_zero {H : ℝ → ℝ} {Λ : ℝ} (hΛ : Λ ≠ 0)
    (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (q : ℤ) :
    ∑ n : Fin N, Real.cos ((q : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N) *
      iteratedDeriv 3 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) = 0 := by
  have hzero := sum_lattice_offsets_eq_zero_of_odd_periodic
    (g := fun x ↦ Real.cos ((q : ℝ) * x * (2 * Real.pi / Λ)) * iteratedDeriv 3 H x)
    (fun x ↦ by
      dsimp only
      rw [show (q : ℝ) * (-x) * (2 * Real.pi / Λ) = -((q : ℝ) * x * (2 * Real.pi / Λ)) by ring,
        Real.cos_neg, iteratedDeriv_even_neg heven 3 x]; norm_num)
    (fun x ↦ by
      rw [show (q : ℝ) * (x + Λ) * (2 * Real.pi / Λ) =
        (q : ℝ) * x * (2 * Real.pi / Λ) + (q : ℝ) * (2 * Real.pi) by field_simp [hΛ],
        Real.cos_add_int_mul_two_pi, iteratedDeriv_periodic hper 3]) hN
  simp_rw [show ∀ n : Fin N,
      Real.cos ((q : ℝ) * (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) * (2 * Real.pi / Λ)) =
        Real.cos ((q : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N) from fun n ↦ by
    congr 1; rw [latticeSpacing_def, angularSpacing_def]
    field_simp [hΛ, Nat.cast_ne_zero.mpr hN]] at hzero
  exact hzero

/-- Purely imaginary Fourier transform of $\mathcal{H}'''$ on the equispaced lattice. -/
theorem sum_thirdDeriv_mul_cexp_eq_neg_I_mul_sin {H : ℝ → ℝ} {Λ : ℝ} (hΛ : Λ ≠ 0)
    (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (q : ℤ) :
    ∑ n : Fin N, Complex.exp (-Complex.I * (q : ℂ) * ((n.1 + 1 : ℕ) : ℂ) *
      Complex.ofReal (angularSpacing N)) *
        Complex.ofReal (iteratedDeriv 3 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) =
      -Complex.I * Complex.ofReal (∑ n : Fin N,
        Real.sin ((q : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N) *
          iteratedDeriv 3 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) := by
  have hsplit : ∑ n : Fin N, Complex.exp (-Complex.I * (q : ℂ) * ((n.1 + 1 : ℕ) : ℂ) *
      Complex.ofReal (angularSpacing N)) *
        Complex.ofReal (iteratedDeriv 3 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) =
      Complex.ofReal (∑ n : Fin N, Real.cos ((q : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N) *
        iteratedDeriv 3 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) -
      Complex.I * Complex.ofReal (∑ n : Fin N,
        Real.sin ((q : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N) *
          iteratedDeriv 3 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show -Complex.I * (q : ℂ) * ((n.1 + 1 : ℕ) : ℂ) * Complex.ofReal (angularSpacing N) =
      -Complex.ofReal ((q : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N) * Complex.I by
        push_cast; ring, euler_neg_I]; push_cast; ring
  rw [hsplit, sum_thirdDeriv_mul_cos_eq_zero hΛ heven hper hN q]
  simp only [Complex.ofReal_zero, zero_sub, neg_mul]

/-- Sine-sum identity for $a_2$ (Appendix A):
$a_2 = -\frac{2\omega_c}{\nu_c^2 + \omega_c^2}\sum_{n=1}^N \sin(k_c n \alpha)\mathcal{H}'''_n$. -/
theorem a2Coeff_eq_sin_sum {H : ℝ → ℝ} {Λ : ℝ} (hΛ : Λ ≠ 0)
    (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (ν_c ω_c : ℝ) (k_c : ℕ) :
    a2Coeff H Λ ν_c ω_c N k_c = -(2 * ω_c / (ν_c ^ 2 + ω_c ^ 2)) *
      ∑ n : Fin N, Real.sin ((k_c : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N) *
        iteratedDeriv 3 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) := by
  unfold a2Coeff derivModeSum Hderiv
  rw [sum_thirdDeriv_mul_cexp_eq_neg_I_mul_sin hΛ heven hper hN (k_c : ℤ), Int.cast_natCast,
    one_div, inv_mul_eq_div, Complex.div_re]
  simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    zero_mul, one_mul, sub_zero, add_zero, zero_add, neg_zero, Complex.normSq_apply, ← sq]; ring

/-- Out-of-phase simplification (Section 4 and Appendix A):
when $N = 2 k_c$ ($k_c \neq 0$), $a_1 = 0$, $\tilde{a}_1 = 0$, $a_2 = 0$, and $\gamma_3 = 0$. -/
theorem half_mode_coeffs_zero {H : ℝ → ℝ} {Λ : ℝ} (hΛ : Λ ≠ 0)
    (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N k_c : ℕ} (hk : k_c ≠ 0) (hN : N = 2 * k_c) (ν_c ω_c : ℝ) :
    a1Coeff H Λ ν_c ω_c N k_c = 0 ∧ a1TildeCoeff H Λ ν_c ω_c N k_c = 0 ∧
      a2Coeff H Λ ν_c ω_c N k_c = 0 ∧ gamma3Coeff H Λ ν_c ω_c N k_c = 0 := by
  have hN0 : N ≠ 0 := by omega
  have hsin_zero : ∀ m : ℕ, ∑ n : Fin N, Real.sin (((m * k_c : ℕ) : ℝ) *
      ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N) *
        iteratedDeriv 3 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) = 0 := fun m ↦
    Finset.sum_eq_zero fun n _ ↦ by
      rw [show ((m * k_c : ℕ) : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N =
        ((m * (n.1 + 1) : ℕ) : ℝ) * Real.pi by
          rw [angularSpacing_def]; simp only [hN, Nat.cast_mul, Nat.cast_ofNat]
          field_simp [Nat.cast_ne_zero.mpr hk], Real.sin_nat_mul_pi, zero_mul]
  have hsum : ∀ m : ℕ, derivModeSum 3 H Λ N ((m * k_c : ℕ) : ℤ) = 0 := fun m ↦ by
    unfold derivModeSum Hderiv
    rw [sum_thirdDeriv_mul_cexp_eq_neg_I_mul_sin hΛ heven hper hN0 _, Int.cast_natCast,
      hsin_zero m, Complex.ofReal_zero, mul_zero]
  have hsum1 := hsum 1; simp only [one_mul] at hsum1
  have hsum2 := hsum 2; simp only [Nat.cast_mul, Nat.cast_ofNat] at hsum2
  have hsin1 := hsin_zero 1; simp only [one_mul] at hsin1
  have ha1 : a1Coeff H Λ ν_c ω_c N k_c = 0 := by unfold a1Coeff; rw [hsum1, hsum2]; ring
  have ha2 : a2Coeff H Λ ν_c ω_c N k_c = 0 := by
    rw [a2Coeff_eq_sin_sum hΛ heven hper hN0, hsin1, mul_zero]
  exact ⟨ha1, by unfold a1TildeCoeff; rw [ha1, zero_div], ha2,
    by rw [gamma3Coeff_def, ha2, zero_div]⟩

/-! ### Harmonic Solvability at $O(\varepsilon^2)$ and $O(\varepsilon^3)$ -/

private lemma sum_periodic_trig_shift {f g : ℝ → ℝ} {Λ : ℝ} (hΛ : Λ ≠ 0)
    (hper : ∀ x, f (x + Λ) = f x) (hg2pi : Function.Periodic g (2 * Real.pi))
    {N : ℕ} (hN : N ≠ 0) (q : ℤ) (n : Fin N) :
    ∑ m : Fin N, g ((q : ℝ) * (((n.1 + 1 : ℕ) : ℝ) - ((m.1 + 1 : ℕ) : ℝ)) * angularSpacing N) *
        f (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
          ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) =
      ∑ j : Fin N, g ((q : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * angularSpacing N) *
        f (((j.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) := by
  have hδ : latticeSpacing Λ N ≠ 0 := by
    rw [latticeSpacing_def]; exact div_ne_zero hΛ (Nat.cast_ne_zero.mpr hN)
  have harg : ∀ u : ℝ, (q : ℝ) * u * (2 * Real.pi / Λ) =
      (q : ℝ) * (u / latticeSpacing Λ N) * angularSpacing N := fun u ↦ by
    rw [latticeSpacing_def, angularSpacing_def]; field_simp [hΛ, Nat.cast_ne_zero.mpr hN]
  have hshift := sum_lattice_shift_eq
    (f := fun x ↦ g ((q : ℝ) * x * (2 * Real.pi / Λ)) * f x) (fun x ↦ by
      rw [show (q : ℝ) * (x + Λ) * (2 * Real.pi / Λ) =
        (q : ℝ) * x * (2 * Real.pi / Λ) + (q : ℝ) * (2 * Real.pi) by field_simp [hΛ],
        hg2pi.int_mul q, hper]) hN n
  simp_rw [harg, ← sub_mul, mul_div_cancel_right₀ _ hδ] at hshift
  simp_rw [← sub_mul]; exact hshift

/-- Discrete Fourier convolution on the equispaced lattice for any $\Lambda$-periodic function. -/
theorem sum_periodic_mul_cexp_eq {f : ℝ → ℝ} {Λ : ℝ} (hΛ : Λ ≠ 0)
    (hper : ∀ x, f (x + Λ) = f x) {N : ℕ} (hN : N ≠ 0) (q : ℤ) (n : Fin N) :
    ∑ m : Fin N, Complex.ofReal (f (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
        ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) *
      Complex.exp (Complex.I * (q : ℂ) * ((m.1 + 1 : ℕ) : ℂ) * Complex.ofReal (angularSpacing N)) =
      (∑ j : Fin N, Complex.ofReal (f (((j.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) *
        Complex.exp (-Complex.I * (q : ℂ) * ((j.1 + 1 : ℕ) : ℂ) *
          Complex.ofReal (angularSpacing N))) *
        Complex.exp (Complex.I * (q : ℂ) * ((n.1 + 1 : ℕ) : ℂ) *
          Complex.ofReal (angularSpacing N)) := by
  simp_rw [show ∀ k : Fin N,
      Complex.ofReal (f (((k.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) *
        Complex.exp (-Complex.I * (q : ℂ) * ((k.1 + 1 : ℕ) : ℂ) *
          Complex.ofReal (angularSpacing N)) =
      Complex.ofReal (Real.cos ((q : ℝ) * ((k.1 + 1 : ℕ) : ℝ) * angularSpacing N) *
        f (((k.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) -
      Complex.ofReal (Real.sin ((q : ℝ) * ((k.1 + 1 : ℕ) : ℝ) * angularSpacing N) *
        f (((k.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) * Complex.I from fun k ↦ by
    rw [show -Complex.I * (q : ℂ) * ((k.1 + 1 : ℕ) : ℂ) * Complex.ofReal (angularSpacing N) =
      -Complex.ofReal ((q : ℝ) * ((k.1 + 1 : ℕ) : ℝ) * angularSpacing N) * Complex.I by
        push_cast; ring, euler_neg_I]; push_cast; ring]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    ← sum_periodic_trig_shift hΛ hper Real.cos_periodic hN q n,
    ← sum_periodic_trig_shift hΛ hper Real.sin_periodic hN q n,
    Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show Complex.exp (Complex.I * (q : ℂ) * ((m.1 + 1 : ℕ) : ℂ) *
      Complex.ofReal (angularSpacing N)) =
    Complex.exp (Complex.I * (q : ℂ) * ((n.1 + 1 : ℕ) : ℂ) * Complex.ofReal (angularSpacing N)) *
      Complex.exp (-Complex.ofReal ((q : ℝ) * (((n.1 + 1 : ℕ) : ℝ) - ((m.1 + 1 : ℕ) : ℝ)) *
        angularSpacing N) * Complex.I) by rw [← Complex.exp_add]; congr 1; push_cast; ring,
    euler_neg_I]; push_cast; ring

/-- Carrier phase $\phi_n(\theta) = k_c (n + 1)\alpha + \theta$ (Appendix A). -/
noncomputable def modePhase (N k_c : ℕ) (n : Fin N) (θ : ℝ) : ℝ :=
  (k_c : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N + θ

theorem modePhase_def (N k_c : ℕ) (n : Fin N) (θ : ℝ) :
    modePhase N k_c n θ = (k_c : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N + θ := by
  unfold modePhase; rfl

/-- First-order droplet displacement ansatz $x_n^{(1)}$ (Eq. (27)). -/
noncomputable def x1Ansatz (N k_c : ℕ) (A : ℂ) (B : ℝ) (n : Fin N) (θ : ℝ) : ℂ :=
  Complex.ofReal B + A * Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
    starRingEnd ℂ A * Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ))

theorem x1Ansatz_def (N k_c : ℕ) (A : ℂ) (B : ℝ) (n : Fin N) (θ : ℝ) :
    x1Ansatz N k_c A B n θ =
      Complex.ofReal B + A * Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        starRingEnd ℂ A * Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ)) := by
  unfold x1Ansatz; rfl

/-- First-order auxiliary memory variable $X_n$ (Eq. (27)). -/
noncomputable def X1Ansatz (ν_c ω_c : ℝ) (N k_c : ℕ) (A : ℂ) (B : ℝ) (n : Fin N) (θ : ℝ) : ℂ :=
  Complex.ofReal (B / ν_c) +
    (A / (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c)) *
      Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
    (starRingEnd ℂ A / (Complex.ofReal ν_c - Complex.I * Complex.ofReal ω_c)) *
      Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ))

theorem X1Ansatz_def (ν_c ω_c : ℝ) (N k_c : ℕ) (A : ℂ) (B : ℝ) (n : Fin N) (θ : ℝ) :
    X1Ansatz ν_c ω_c N k_c A B n θ =
      Complex.ofReal (B / ν_c) +
        (A / (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c)) *
          Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        (starRingEnd ℂ A / (Complex.ofReal ν_c - Complex.I * Complex.ofReal ω_c)) *
          Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ)) := by
  unfold X1Ansatz; rfl

/-- Second-order auxiliary variable $Y_n$ solving
$\partial_t Y_n + \nu_c Y_n = \frac{1}{2}(x_n^{(1)})^2$ (Eqs. (30) and (32)). -/
noncomputable def Y2Ansatz (ν_c ω_c : ℝ) (N k_c : ℕ) (A : ℂ) (B : ℝ) (n : Fin N) (θ : ℝ) : ℂ :=
  Complex.ofReal (1 / ν_c) * (Complex.ofReal (Complex.normSq A) + Complex.ofReal (B ^ 2 / 2)) +
  Complex.ofReal B * ((A / (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c)) *
    Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
    (starRingEnd ℂ A / (Complex.ofReal ν_c - Complex.I * Complex.ofReal ω_c)) *
      Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ))) +
  Complex.ofReal (1 / 2) * ((A ^ 2 / (Complex.ofReal ν_c + 2 * Complex.I * Complex.ofReal ω_c)) *
    Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
    (starRingEnd ℂ A ^ 2 / (Complex.ofReal ν_c - 2 * Complex.I * Complex.ofReal ω_c)) *
      Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)))

theorem Y2Ansatz_def (ν_c ω_c : ℝ) (N k_c : ℕ) (A : ℂ) (B : ℝ) (n : Fin N) (θ : ℝ) :
    Y2Ansatz ν_c ω_c N k_c A B n θ =
      Complex.ofReal (1 / ν_c) *
          (Complex.ofReal (Complex.normSq A) + Complex.ofReal (B ^ 2 / 2)) +
        Complex.ofReal B * ((A / (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c)) *
          Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
          (starRingEnd ℂ A / (Complex.ofReal ν_c - Complex.I * Complex.ofReal ω_c)) *
            Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ))) +
        Complex.ofReal (1 / 2) *
          ((A ^ 2 / (Complex.ofReal ν_c + 2 * Complex.I * Complex.ofReal ω_c)) *
            Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
          (starRingEnd ℂ A ^ 2 / (Complex.ofReal ν_c - 2 * Complex.I * Complex.ofReal ω_c)) *
            Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c n θ))) := by
  unfold Y2Ansatz; rfl

/-- Inhomogeneous $O(\varepsilon^2)$ forcing on the right-hand side of Eq. (33). -/
noncomputable def orderTwoForcing (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ)
    (A : ℂ) (B dD : ℝ) (n : Fin N) (θ : ℝ) : ℂ :=
  -Complex.ofReal (alpha0Coeff H Λ ν_c N * dD) -
    ∑ m : Fin N, Y2Ansatz ν_c ω_c N k_c A B m θ * Complex.ofReal (iteratedDeriv 3 H
      (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N - ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) +
    x1Ansatz N k_c A B n θ * ∑ m : Fin N, X1Ansatz ν_c ω_c N k_c A B m θ * Complex.ofReal
      (iteratedDeriv 3 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
        ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N))

/-- Conjugation symmetry of the discrete derivative mode sum. -/
theorem derivModeSum_neg (r : ℕ) (H : ℝ → ℝ) (Λ : ℝ) (N : ℕ) (q : ℤ) :
    derivModeSum r H Λ N (-q) = starRingEnd ℂ (derivModeSum r H Λ N q) := by
  unfold derivModeSum Hderiv; rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2
  simp only [map_mul, map_neg, Complex.conj_I, map_intCast, Int.cast_neg, map_natCast,
    Complex.conj_ofReal]; ring

/-- Discrete lattice convolution of a single carrier harmonic $e^{\mathrm{i} q \phi_m(\theta)}$
with $\mathcal{H}^{(r)}$. -/
theorem derivModeSum_conv {r : ℕ} {H : ℝ → ℝ} {Λ : ℝ} (hΛ : Λ ≠ 0)
    (hper : ∀ x, H (x + Λ) = H x) {N : ℕ} (hN : N ≠ 0) (k_c : ℕ) (n : Fin N) (θ : ℝ)
    (q : ℤ) (c : ℂ) :
    (∑ m : Fin N, c * Complex.exp ((q : ℂ) * Complex.I * Complex.ofReal (modePhase N k_c m θ)) *
      Complex.ofReal (iteratedDeriv r H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
        ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N))) =
    c * derivModeSum r H Λ N (q * (k_c : ℤ)) *
      Complex.exp ((q : ℂ) * Complex.I * Complex.ofReal (modePhase N k_c n θ)) := by
  simp_rw [show ∀ m : Fin N,
      c * Complex.exp ((q : ℂ) * Complex.I * Complex.ofReal (modePhase N k_c m θ)) *
        Complex.ofReal (iteratedDeriv r H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
          ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) =
      (c * Complex.exp ((q : ℂ) * Complex.I * Complex.ofReal θ)) *
        (Complex.ofReal (iteratedDeriv r H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
          ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) *
          Complex.exp (Complex.I * ((q * (k_c : ℤ) : ℤ) : ℂ) * ((m.1 + 1 : ℕ) : ℂ) *
            Complex.ofReal (angularSpacing N))) from fun m ↦ by
    rw [show (q : ℂ) * Complex.I * Complex.ofReal (modePhase N k_c m θ) =
      (q : ℂ) * Complex.I * Complex.ofReal θ + Complex.I * ((q * (k_c : ℤ) : ℤ) : ℂ) *
        ((m.1 + 1 : ℕ) : ℂ) * Complex.ofReal (angularSpacing N) by
          unfold modePhase; push_cast; ring, Complex.exp_add]; ring]
  rw [← Finset.mul_sum,
    sum_periodic_mul_cexp_eq hΛ (iteratedDeriv_periodic hper r) hN (q * (k_c : ℤ)) n]
  have hexp : Complex.exp ((q : ℂ) * Complex.I * Complex.ofReal θ) *
      Complex.exp (Complex.I * ((q * (k_c : ℤ) : ℤ) : ℂ) * ((n.1 + 1 : ℕ) : ℂ) *
        Complex.ofReal (angularSpacing N)) =
      Complex.exp ((q : ℂ) * Complex.I * Complex.ofReal (modePhase N k_c n θ)) := by
    rw [← Complex.exp_add]; congr 1; unfold modePhase; push_cast; ring
  unfold derivModeSum Hderiv
  rw [← hexp, Finset.sum_congr rfl (fun j _ ↦ mul_comm (Complex.exp _) _)]; ring

private lemma conv3_five_terms {H : ℝ → ℝ} {Λ : ℝ} (hΛ : Λ ≠ 0)
    (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (k_c : ℕ) (n : Fin N) (θ : ℝ) (c₀ c₁ c₁' c₂ c₂' : ℂ) :
    ∑ m : Fin N,
      (c₀ + c₁ * Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c m θ)) +
        c₁' * Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c m θ)) +
        c₂ * Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c m θ)) +
        c₂' * Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c m θ))) *
      Complex.ofReal (iteratedDeriv 3 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
        ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) =
    c₁ * derivModeSum 3 H Λ N (k_c : ℤ) *
      Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
    c₁' * derivModeSum 3 H Λ N (-(k_c : ℤ)) *
      Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
    c₂ * derivModeSum 3 H Λ N (2 * (k_c : ℤ)) *
      Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
    c₂' * derivModeSum 3 H Λ N (-(2 * (k_c : ℤ))) *
      Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) := by
  have hH0 : derivModeSum 3 H Λ N 0 = 0 := by
    unfold derivModeSum Hderiv
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_zero]
    exact congrArg Complex.ofReal (by simpa using sum_thirdDeriv_mul_cos_eq_zero hΛ heven hper hN 0)
  have h0 := derivModeSum_conv (r := 3) hΛ hper hN k_c n θ 0 c₀
  simp only [Int.cast_zero, zero_mul, Complex.exp_zero, mul_one, hH0, mul_zero] at h0
  have h1 := derivModeSum_conv (r := 3) hΛ hper hN k_c n θ 1 c₁
  simp only [Int.cast_one, one_mul] at h1
  have h1' := derivModeSum_conv (r := 3) hΛ hper hN k_c n θ (-1) c₁'
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at h1'
  have h2 := derivModeSum_conv (r := 3) hΛ hper hN k_c n θ 2 c₂; simp only [Int.cast_ofNat] at h2
  have h2' := derivModeSum_conv (r := 3) hΛ hper hN k_c n θ (-2) c₂'
  simp only [Int.cast_neg, Int.cast_ofNat,
    show (-2 : ℤ) * (k_c : ℤ) = -(2 * (k_c : ℤ)) by ring] at h2'
  simp only [add_mul, Finset.sum_add_distrib, h0, h1, h1', h2, h2', zero_add]

/-- Harmonic decomposition at $O(\varepsilon^2)$ (Eq. (33)). -/
theorem orderTwoForcing_eq_harmonic_expansion {H : ℝ → ℝ} {Λ ν_c ω_c : ℝ}
    (hΛ : Λ ≠ 0) (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (k_c : ℕ) (A : ℂ) (B dD : ℝ) (n : Fin N) (θ : ℝ) :
    orderTwoForcing H Λ ν_c ω_c N k_c A B dD n θ =
      Complex.ofReal (a2Coeff H Λ ν_c ω_c N k_c * Complex.normSq A -
          alpha0Coeff H Λ ν_c N * dD) +
        (0 : ℂ) * Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        (0 : ℂ) * Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        a1Coeff H Λ ν_c ω_c N k_c * A ^ 2 *
          Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        starRingEnd ℂ (a1Coeff H Λ ν_c ω_c N k_c * A ^ 2) *
          Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) := by
  set z₁ : ℂ := Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c
  set z₁' : ℂ := Complex.ofReal ν_c - Complex.I * Complex.ofReal ω_c
  set z₂ : ℂ := Complex.ofReal ν_c + 2 * Complex.I * Complex.ofReal ω_c
  set z₂' : ℂ := Complex.ofReal ν_c - 2 * Complex.I * Complex.ofReal ω_c
  have hY : ∀ m : Fin N, Y2Ansatz ν_c ω_c N k_c A B m θ =
      Complex.ofReal (1 / ν_c) * (Complex.ofReal (Complex.normSq A) + Complex.ofReal (B ^ 2 / 2)) +
      (Complex.ofReal B * (A / z₁)) *
        Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c m θ)) +
      (Complex.ofReal B * (starRingEnd ℂ A / z₁')) *
        Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c m θ)) +
      (Complex.ofReal (1 / 2) * (A ^ 2 / z₂)) *
        Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c m θ)) +
      (Complex.ofReal (1 / 2) * (starRingEnd ℂ A ^ 2 / z₂')) *
        Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c m θ)) := fun m ↦ by
    unfold Y2Ansatz; dsimp [z₁, z₁', z₂, z₂']; ring
  have hX : ∀ m : Fin N, X1Ansatz ν_c ω_c N k_c A B m θ =
      Complex.ofReal (B / ν_c) +
      (A / z₁) * Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c m θ)) +
      (starRingEnd ℂ A / z₁') * Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c m θ)) +
      0 * Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c m θ)) +
      0 * Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c m θ)) := fun m ↦ by
    unfold X1Ansatz; dsimp [z₁, z₁']; ring
  unfold orderTwoForcing x1Ansatz
  simp_rw [hY, hX, conv3_five_terms hΛ heven hper hN]
  set H3 := derivModeSum 3 H Λ N
  set E₁ : ℂ := Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ))
  set E₁' : ℂ := Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ))
  have hEE : E₁ * E₁' = 1 := by dsimp [E₁, E₁']; rw [← Complex.exp_add]; simp
  have hE2 : Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) = E₁ ^ 2 := by
    dsimp [E₁]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hE2' : Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) = E₁' ^ 2 := by
    dsimp [E₁']; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have ha2_rel : (1 : ℂ) / z₁ * H3 (k_c : ℤ) + (1 : ℂ) / z₁' * H3 (-(k_c : ℤ)) =
      Complex.ofReal (a2Coeff H Λ ν_c ω_c N k_c) := by
    set w : ℂ := (1 : ℂ) / z₁ * H3 (k_c : ℤ)
    have hw_conj : (1 : ℂ) / z₁' * H3 (-(k_c : ℤ)) = starRingEnd ℂ w := by
      dsimp [w, z₁, z₁', H3]; rw [derivModeSum_neg]
      simp only [map_mul, map_div₀, map_one, map_add, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hw_conj, show a2Coeff H Λ ν_c ω_c N k_c = 2 * w.re by unfold a2Coeff; rfl,
      Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have ha1_conj :
      (1 : ℂ) / z₁' * H3 (-(k_c : ℤ)) - (1 : ℂ) / (2 * z₂') * H3 (-(2 * (k_c : ℤ))) =
        starRingEnd ℂ (a1Coeff H Λ ν_c ω_c N k_c) := by
    unfold a1Coeff; dsimp [H3, z₁', z₂']; rw [derivModeSum_neg, derivModeSum_neg]
    simp only [map_sub, map_mul, map_div₀, map_one, map_add, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]; ring
  rw [hE2, hE2', Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, ← Complex.mul_conj A,
    ← mul_one (A * starRingEnd ℂ A), ← hEE, ← ha2_rel, map_mul, map_pow, ← ha1_conj]
  unfold a1Coeff; dsimp [H3, z₁, z₂]; push_cast; simp only [one_div, mul_inv]; ring

/-- Secular solvability Eqs. (34) and (22) at $O(\varepsilon^2)$. -/
theorem orderTwo_drift_eq_iff {H : ℝ → ℝ} {Λ ν_c ω_c : ℝ} {N k_c : ℕ}
    (hα0 : alpha0Coeff H Λ ν_c N ≠ 0) (A : ℂ) (dD : ℝ) :
    (a2Coeff H Λ ν_c ω_c N k_c * Complex.normSq A - alpha0Coeff H Λ ν_c N * dD = 0) ↔
      dD = gamma3Coeff H Λ ν_c ω_c N k_c * Complex.normSq A := by
  rw [gamma3Coeff_def]
  exact ⟨fun h ↦ by field_simp [hα0]; linarith, fun h ↦ by rw [h]; field_simp [hα0]; ring⟩

/-- Second-derivative mode sum equals the discrete cosine transform coefficient `dctCoeff` for
even $\Lambda$-periodic $\mathcal{H}$. -/
theorem derivModeSum_two_eq_dctCoeff {H : ℝ → ℝ} {Λ : ℝ} (hΛ : Λ ≠ 0)
    (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (k : ℕ) :
    derivModeSum 2 H Λ N (k : ℤ) = Complex.ofReal (dctCoeff H Λ N k) := by
  have hsin : ∑ n : Fin N, Real.sin ((k : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N) *
      iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) = 0 := by
    have hzero := sum_lattice_offsets_eq_zero_of_odd_periodic
      (g := fun x ↦ Real.sin ((k : ℝ) * x * (2 * Real.pi / Λ)) * iteratedDeriv 2 H x)
      (fun x ↦ by
        dsimp only
        rw [show (k : ℝ) * (-x) * (2 * Real.pi / Λ) = -((k : ℝ) * x * (2 * Real.pi / Λ)) by ring,
          Real.sin_neg, iteratedDeriv_even_neg heven 2 x]; norm_num)
      (fun x ↦ by
        rw [show (k : ℝ) * (x + Λ) * (2 * Real.pi / Λ) =
          (k : ℝ) * x * (2 * Real.pi / Λ) + (k : ℝ) * (2 * Real.pi) by field_simp [hΛ],
          Real.sin_add_nat_mul_two_pi, iteratedDeriv_periodic hper 2]) hN
    simp_rw [show ∀ n : Fin N,
        Real.sin ((k : ℝ) * (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) * (2 * Real.pi / Λ)) =
          Real.sin ((k : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N) from fun n ↦ by
      congr 1; rw [latticeSpacing_def, angularSpacing_def]
      field_simp [hΛ, Nat.cast_ne_zero.mpr hN]] at hzero
    exact hzero
  unfold derivModeSum Hderiv
  rw [dctCoeff_def]
  have hsplit : ∑ n : Fin N, Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * ((n.1 + 1 : ℕ) : ℂ) *
        Complex.ofReal (angularSpacing N)) *
      Complex.ofReal (iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) =
      Complex.ofReal (∑ n : Fin N, Real.cos ((k : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N) *
        iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) -
      Complex.I * Complex.ofReal (∑ n : Fin N,
        Real.sin ((k : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N) *
          iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show -Complex.I * ((k : ℤ) : ℂ) * ((n.1 + 1 : ℕ) : ℂ) * Complex.ofReal (angularSpacing N) =
      -Complex.ofReal ((k : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N) * Complex.I by
        push_cast; ring, euler_neg_I]; push_cast; ring
  rw [hsplit, hsin, Complex.ofReal_zero, mul_zero, sub_zero]

/-- Vanishing of the zero-mode third-derivative lattice sum for even $\Lambda$-periodic
$\mathcal{H}$. -/
theorem derivModeSum_three_zero {H : ℝ → ℝ} {Λ : ℝ} (hΛ : Λ ≠ 0)
    (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x) {N : ℕ} (hN : N ≠ 0) :
    derivModeSum 3 H Λ N 0 = 0 := by
  unfold derivModeSum Hderiv
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_zero]
  exact congrArg Complex.ofReal (by simpa using sum_thirdDeriv_mul_cos_eq_zero hΛ heven hper hN 0)

/-- Mode-sum identity for `a2Coeff`. -/
theorem a2Coeff_ofReal_eq_modeSums (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) :
    Complex.ofReal (a2Coeff H Λ ν_c ω_c N k_c) =
      derivModeSum 3 H Λ N (k_c : ℤ) / (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c) +
      derivModeSum 3 H Λ N (-(k_c : ℤ)) /
        (Complex.ofReal ν_c - Complex.I * Complex.ofReal ω_c) := by
  set w : ℂ := ((1 : ℂ) / (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c)) *
    derivModeSum 3 H Λ N (k_c : ℤ)
  have hw_conj : derivModeSum 3 H Λ N (-(k_c : ℤ)) /
      (Complex.ofReal ν_c - Complex.I * Complex.ofReal ω_c) = starRingEnd ℂ w := by
    dsimp [w]; rw [derivModeSum_neg]
    simp only [map_mul, map_div₀, map_one, map_add, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [show derivModeSum 3 H Λ N (k_c : ℤ) /
      (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c) = w by dsimp [w]; ring,
    hw_conj, show a2Coeff H Λ ν_c ω_c N k_c = 2 * w.re by unfold a2Coeff; rfl,
    Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Mode-sum expansion of `alpha3Coeff` expressing its real- and imaginary-part lattice sums in
terms of `derivModeSum`. -/
theorem alpha3Coeff_eq_modeSums (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) :
    alpha3Coeff H Λ ν_c ω_c N k_c =
      Complex.ofReal (3 / (2 * ν_c)) * derivModeSum 4 H Λ N 0 -
      Complex.ofReal (1 / 2) *
        (derivModeSum 4 H Λ N (k_c : ℤ) / (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c) +
          derivModeSum 4 H Λ N (-(k_c : ℤ)) /
            (Complex.ofReal ν_c - Complex.I * Complex.ofReal ω_c)) +
      Complex.ofReal (1 / 2) * derivModeSum 4 H Λ N (2 * (k_c : ℤ)) /
        (Complex.ofReal ν_c + 2 * Complex.I * Complex.ofReal ω_c) -
      derivModeSum 4 H Λ N (k_c : ℤ) / (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c) +
      a1TildeCoeff H Λ ν_c ω_c N k_c *
        (derivModeSum 3 H Λ N (k_c : ℤ) / (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c) -
          derivModeSum 3 H Λ N (-(k_c : ℤ)) /
            (Complex.ofReal ν_c - Complex.I * Complex.ofReal ω_c)) -
      a1TildeCoeff H Λ ν_c ω_c N k_c * derivModeSum 3 H Λ N (2 * (k_c : ℤ)) /
        (Complex.ofReal ν_c + 2 * Complex.I * Complex.ofReal ω_c) -
      Complex.ofReal (a2Coeff H Λ ν_c ω_c N k_c / alpha0Coeff H Λ ν_c N) *
        derivModeSum 3 H Λ N (k_c : ℤ) /
          (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c) ^ 2 := by
  have hconj : ∀ r : ℕ, derivModeSum r H Λ N (-(k_c : ℤ)) /
      (Complex.ofReal ν_c - Complex.I * Complex.ofReal ω_c) =
      starRingEnd ℂ (derivModeSum r H Λ N (k_c : ℤ) /
        (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c)) := fun r ↦ by
    rw [map_div₀, derivModeSum_neg]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hre4 : derivReModeSum 4 H Λ ν_c ω_c N k_c = Complex.ofReal (1 / 2) *
      (derivModeSum 4 H Λ N (k_c : ℤ) / (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c) +
        derivModeSum 4 H Λ N (-(k_c : ℤ)) /
          (Complex.ofReal ν_c - Complex.I * Complex.ofReal ω_c)) := by
    rw [hconj 4, Complex.add_conj]
    unfold derivReModeSum derivModeSum Hderiv
    rw [Finset.sum_div, Complex.re_sum, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_comm (Complex.exp _), mul_div_assoc, Complex.re_ofReal_mul]; push_cast; ring
  have him3 : 2 * Complex.I * derivImModeSum 3 H Λ ν_c ω_c N k_c =
      derivModeSum 3 H Λ N (k_c : ℤ) / (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c) -
        derivModeSum 3 H Λ N (-(k_c : ℤ)) /
          (Complex.ofReal ν_c - Complex.I * Complex.ofReal ω_c) := by
    rw [hconj 3, Complex.sub_conj]
    unfold derivImModeSum derivModeSum Hderiv
    rw [Finset.sum_div, Complex.im_sum, Complex.ofReal_mul, Complex.ofReal_sum,
      mul_comm (Complex.ofReal (2 : ℝ) * ∑ i, _) Complex.I, ← mul_assoc, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_comm (Complex.exp _), mul_div_assoc, Complex.im_ofReal_mul]
    simp only [Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  unfold alpha3Coeff
  rw [hre4, show 2 * Complex.I * a1TildeCoeff H Λ ν_c ω_c N k_c *
      derivImModeSum 3 H Λ ν_c ω_c N k_c =
      a1TildeCoeff H Λ ν_c ω_c N k_c * (2 * Complex.I * derivImModeSum 3 H Λ ν_c ω_c N k_c) by
        ring, him3]

/-! ### Polar Decomposition and Supercritical / Subcritical Hopf Classification -/

private lemma normSq_cexp_I_mul (θ : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * Complex.ofReal θ)) = 1 := by
  rw [Complex.normSq_apply, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, ← sq, ← sq, Real.cos_sq_add_sin_sq]

/-- Polar reduction of the Stuart–Landau equation (Eqs. (21), (23), and (24)) for
$A(T) = \rho(T) e^{\mathrm{i}\phi(T)}$ with $\rho(T) > 0$. -/
theorem stuartLandau_polar_iff {γ₁ γ₂ : ℂ} {ρ φ : ℝ → ℝ} {T : ℝ}
    (hρ : 0 < ρ T) (hdρ : DifferentiableAt ℝ ρ T) (hdφ : DifferentiableAt ℝ φ T) :
    let A : ℝ → ℂ := fun t ↦ Complex.ofReal (ρ t) * Complex.exp (Complex.I * Complex.ofReal (φ t))
    (deriv A T = γ₁ * A T - γ₂ * Complex.ofReal (Complex.normSq (A T)) * A T) ↔
      (deriv ρ T = γ₁.re * ρ T - γ₂.re * (ρ T) ^ 3 ∧
        deriv φ T = γ₁.im - γ₂.im * (ρ T) ^ 2) := by
  dsimp only; set E : ℂ := Complex.exp (Complex.I * Complex.ofReal (φ T))
  have hnormSq : Complex.normSq (Complex.ofReal (ρ T) * E) = (ρ T) ^ 2 := by
    rw [map_mul, Complex.normSq_ofReal, normSq_cexp_I_mul, mul_one, sq]
  rw [(hdρ.hasDerivAt.ofReal_comp.fun_mul
    ((hdφ.hasDerivAt.ofReal_comp).const_mul Complex.I).cexp).deriv, hnormSq]
  dsimp [E]
  rw [show (Complex.ofReal (deriv ρ T) * Complex.exp (Complex.I * Complex.ofReal (φ T)) +
        Complex.ofReal (ρ T) *
          (Complex.exp (Complex.I * Complex.ofReal (φ T)) *
            (Complex.I * Complex.ofReal (deriv φ T)))) =
      (Complex.ofReal (deriv ρ T) + Complex.I * Complex.ofReal (ρ T * deriv φ T)) *
        Complex.exp (Complex.I * Complex.ofReal (φ T)) by push_cast; ring,
    show γ₁ * (Complex.ofReal (ρ T) * Complex.exp (Complex.I * Complex.ofReal (φ T))) -
        γ₂ * Complex.ofReal ((ρ T) ^ 2) *
          (Complex.ofReal (ρ T) * Complex.exp (Complex.I * Complex.ofReal (φ T))) =
      (γ₁ * Complex.ofReal (ρ T) - γ₂ * Complex.ofReal ((ρ T) ^ 3)) *
        Complex.exp (Complex.I * Complex.ofReal (φ T)) by push_cast; ring,
    mul_eq_mul_right_iff, or_iff_left (Complex.exp_ne_zero _), Complex.ext_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, sub_zero, Complex.ofReal_im, add_zero, Complex.sub_re, Complex.sub_im,
    Complex.add_im, Complex.mul_im, zero_add]
  exact ⟨fun ⟨hr, hi⟩ ↦ ⟨by linarith, mul_left_cancel₀ hρ.ne' (by linarith)⟩,
    fun ⟨hr, hi⟩ ↦ ⟨by linarith, by rw [hi]; ring⟩⟩

/-- Boundary witness for Section 4 (Eqs. (23)–(24)): at $\rho(T) \equiv 0$, $A(T) \equiv 0$
satisfies the complex Stuart–Landau equation (Eq. (21)) for $\phi(T) \equiv 0$, while the phase
equation $\phi'(T) = \mathrm{Im}(\gamma_1) - \mathrm{Im}(\gamma_2)\rho^2$ fails whenever
$\mathrm{Im}(\gamma_1) \ne 0$, illustrating why `stuartLandau_polar_iff` requires $0 < \rho(T)$. -/
theorem stuartLandau_polar_zero_radius_counterexample {γ₁ γ₂ : ℂ} (hγ₁ : γ₁.im ≠ 0) :
    let ρ : ℝ → ℝ := fun _ ↦ 0
    let φ : ℝ → ℝ := fun _ ↦ 0
    let A : ℝ → ℂ := fun t ↦ Complex.ofReal (ρ t) * Complex.exp (Complex.I * Complex.ofReal (φ t))
    deriv A 0 = γ₁ * A 0 - γ₂ * Complex.ofReal (Complex.normSq (A 0)) * A 0 ∧
    deriv φ 0 ≠ γ₁.im - γ₂.im * (ρ 0) ^ 2 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have hA : (fun t : ℝ ↦ Complex.ofReal (0 : ℝ) *
        Complex.exp (Complex.I * Complex.ofReal (0 : ℝ))) = fun _ ↦ 0 := by
      ext t; simp
    rw [hA, deriv_const]; simp
  · rw [deriv_const]; simpa using hγ₁.symm

/-- Supercritical Hopf bifurcation (Section 4): when $r_1 = \mathrm{Re}(\gamma_1) > 0$ and
$r_2 = \mathrm{Re}(\gamma_2) > 0$, $\rho_* = \sqrt{r_1 / r_2} > 0$ is the unique positive linearly
stable equilibrium, solving Eqs. (21)–(22) and yielding the periodic regime of Eq. (20). -/
theorem supercritical_hopf_limitCycle {γ₁ γ₂ : ℂ} {γ₃ T₀ Λ ν_c ν ω_c ε : ℝ}
    {N k_c : ℕ} (hr₁ : 0 < γ₁.re) (hr₂ : 0 < γ₂.re)
    (hε_pos : 0 < ε) (hε_sq : ν_c - ν = ε ^ 2) :
    let ρ_star : ℝ := Real.sqrt (γ₁.re / γ₂.re)
    let φ_star : ℝ := γ₁.im - γ₂.im * (γ₁.re / γ₂.re)
    let A : ℝ → ℂ := fun T ↦
      Complex.ofReal ρ_star * Complex.exp (Complex.I * Complex.ofReal (φ_star * T))
    let D : ℝ → ℝ := fun T ↦ γ₃ * (γ₁.re / γ₂.re) * (T - T₀)
    0 < ρ_star ∧
    (∀ ρ : ℝ, 0 < ρ → (γ₁.re * ρ - γ₂.re * ρ ^ 3 = 0 ↔ ρ = ρ_star)) ∧
    deriv (fun ρ : ℝ ↦ γ₁.re * ρ - γ₂.re * ρ ^ 3) ρ_star = -2 * γ₁.re ∧
    (∀ T : ℝ, deriv A T = γ₁ * A T - γ₂ * Complex.ofReal (Complex.normSq (A T)) * A T) ∧
    (∀ T : ℝ, deriv D T = γ₃ * Complex.normSq (A T)) ∧
    (∀ (n : Fin N) (t : ℝ),
      let t₀ : ℝ := T₀ / ε ^ 2
      let v : ℝ := γ₃ * (γ₁.re / γ₂.re) * (ν_c - ν)
      let a : ℝ := 2 * ρ_star * Real.sqrt (ν_c - ν)
      let Ω : ℝ := φ_star * (ν_c - ν) + ω_c
      let Ψ_n : ℝ := (k_c : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N
      ((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N + D (ε ^ 2 * t) +
        ε * (A (ε ^ 2 * t) * Complex.exp (Complex.I * Complex.ofReal (Ψ_n + ω_c * t)) +
          starRingEnd ℂ (A (ε ^ 2 * t) *
            Complex.exp (Complex.I * Complex.ofReal (Ψ_n + ω_c * t)))).re =
      ((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N + v * (t - t₀) + a * Real.cos (Ω * t + Ψ_n)) := by
  dsimp only
  set ρ_star : ℝ := Real.sqrt (γ₁.re / γ₂.re)
  set φ_star : ℝ := γ₁.im - γ₂.im * (γ₁.re / γ₂.re)
  have hratio_pos : 0 < γ₁.re / γ₂.re := div_pos hr₁ hr₂
  have hρ_pos : 0 < ρ_star := Real.sqrt_pos.mpr hratio_pos
  have hρ_sq : ρ_star ^ 2 = γ₁.re / γ₂.re := Real.sq_sqrt hratio_pos.le
  have hdiv : γ₂.re * (γ₁.re / γ₂.re) = γ₁.re := mul_div_cancel₀ _ hr₂.ne'
  refine ⟨hρ_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    rw [show γ₁.re * ρ - γ₂.re * ρ ^ 3 = γ₂.re * ρ * (ρ_star ^ 2 - ρ ^ 2) by
      rw [hρ_sq]; linear_combination -ρ * hdiv, mul_eq_zero, mul_eq_zero]
    simp only [hr₂.ne', hρ.ne', false_or]
    exact ⟨fun hsub ↦ by nlinarith, fun heq ↦ by rw [heq, sub_self]⟩
  · have hd : HasDerivAt (fun ρ : ℝ ↦ γ₁.re * ρ - γ₂.re * ρ ^ 3)
        (γ₁.re * 1 - γ₂.re * (3 * ρ_star ^ 2)) ρ_star := by
      simpa using ((hasDerivAt_id ρ_star).const_mul γ₁.re).fun_sub
        ((hasDerivAt_pow 3 ρ_star).const_mul γ₂.re)
    rw [hd.deriv, hρ_sq]; linear_combination -3 * hdiv
  · intro T
    apply (stuartLandau_polar_iff (γ₁ := γ₁) (γ₂ := γ₂)
      (ρ := fun _ ↦ ρ_star) (φ := fun t ↦ φ_star * t) (T := T) hρ_pos
      (differentiableAt_const ρ_star) (differentiableAt_id.const_mul φ_star)).mpr
    refine ⟨by rw [deriv_const, show ρ_star ^ 3 = ρ_star ^ 2 * ρ_star by ring, hρ_sq,
      ← mul_assoc, hdiv, sub_self], ?_⟩
    rw [(by simpa using (hasDerivAt_id T).const_mul φ_star :
      HasDerivAt (fun t : ℝ ↦ φ_star * t) φ_star T).deriv, hρ_sq]
  · intro T
    rw [(by simpa using ((hasDerivAt_id T).sub_const T₀).const_mul (γ₃ * (γ₁.re / γ₂.re)) :
      HasDerivAt (fun t : ℝ ↦ γ₃ * (γ₁.re / γ₂.re) * (t - T₀))
        (γ₃ * (γ₁.re / γ₂.re)) T).deriv,
      map_mul, Complex.normSq_ofReal, normSq_cexp_I_mul, mul_one, ← sq, hρ_sq]
  · intro n t
    have hdrift : γ₃ * (γ₁.re / γ₂.re) * (ε ^ 2 * t - T₀) =
        γ₃ * (γ₁.re / γ₂.re) * (ν_c - ν) * (t - T₀ / ε ^ 2) := by
      rw [hε_sq]; field_simp [pow_ne_zero 2 hε_pos.ne']
    rw [hdrift, Complex.add_conj]; simp only [Complex.ofReal_re]
    rw [mul_assoc (Complex.ofReal ρ_star), ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
      show φ_star * (ε ^ 2 * t) +
        ((k_c : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N + ω_c * t) =
        (φ_star * (ν_c - ν) + ω_c) * t + (k_c : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N by
          rw [hε_sq]; ring,
      mul_comm Complex.I, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      show Real.sqrt (ν_c - ν) = ε by rw [hε_sq]; exact Real.sqrt_sq hε_pos.le]; ring

/-- Subcritical Hopf bifurcation (Section 4):
$r_1 \rho - r_2 \rho^3 > 0$ for every $\rho > 0$ when $r_1 > 0$ and $r_2 < 0$. -/
theorem subcritical_hopf_no_pos_equilibrium {γ₁ γ₂ : ℂ}
    (hr₁ : 0 < γ₁.re) (hr₂ : γ₂.re < 0) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < γ₁.re * ρ - γ₂.re * ρ ^ 3 := by
  have := mul_pos hr₁ hρ; have := mul_pos (neg_pos.mpr hr₂) (pow_pos hρ 3); linarith

end Papers.arxiv_2003_02220
