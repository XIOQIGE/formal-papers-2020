module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwini D. Mali, Kishor D. Kucche,
   "Nonlocal Boundary Value Problem for Generalized Hilfer Implicit Fractional Differential
   Equations", arXiv:2001.08479 (v1, arXiv:2001.08479v1), https://arxiv.org/abs/2001.08479, DOI:
   https://doi.org/10.1002/mma.6521. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HilferFractional.PsiHilferDerivative

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Core Definitions for Nonlocal BVPs of Generalized Hilfer Implicit FDEs

Formalizes the shared standing notation, operators, classical and integral solution predicates,
contraction constants, implicit slope resolver, and Ulam stability definitions for
`arXiv:2001.08479v1` (Ashwini D. Mali and Kishor D. Kucche, *Nonlocal Boundary Value Problem for
Generalized Hilfer Implicit Fractional Differential Equations*, Mathematical Methods in the Applied
Sciences, 2020) on canonical `PaperLib` fractional calculus carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2001_08479.hilferXi`: composite parameter $\xi = \mu + \nu(2 - \mu)$
  (`main.tex:102`).
- `Papers.arxiv_2001_08479.nonlocalBoundaryFunctional`,
  `Papers.arxiv_2001_08479.nonlocalLambda`, `Papers.arxiv_2001_08479.boundaryCoeff`,
  `Papers.arxiv_2001_08479.linearIntegralSolution`: nonlocal integral boundary functional
  `\eqref{eq3}`/`\eqref{eq6}`, denominator $\Lambda$ `\eqref{a1}`, boundary amplitude $\tilde{A}$
  `\eqref{3.14}`, and equivalent integral solution `\eqref{3.7}`/`\eqref{3.12}`.
- `Papers.arxiv_2001_08479.MemHilferDomain`, `Papers.arxiv_2001_08479.IsHilferRhsRegular`,
  `Papers.arxiv_2001_08479.IsLinearNonlocalBVPSolution`,
  `Papers.arxiv_2001_08479.IsImplicitFDESolution`,
  `Papers.arxiv_2001_08479.IsImplicitNonlocalBVPSolution`,
  `Papers.arxiv_2001_08479.IsImplicitIntegralFDESolution`,
  `Papers.arxiv_2001_08479.IsImplicitIntegralBVPSolution`: classical second-order
  $\varphi$-Hilfer fractional domain and differential/integral solution predicates for
  `\eqref{eq1}`–`\eqref{eq6}` and `\eqref{3.12}`–`\eqref{3.14}`.
- `Papers.arxiv_2001_08479.MapsWeightedSpace`,
  `Papers.arxiv_2001_08479.IsImplicitLipschitzOn`,
  `Papers.arxiv_2001_08479.implicitSlope`: hypothesis $(H1)$ (`main.tex:393–397`) and unique
  pointwise/weighted-space resolver $g_y(t) = f(t, y(t), g_y(t))$.
- `Papers.arxiv_2001_08479.boundaryOmega`, `Papers.arxiv_2001_08479.boundaryOmegaAbs`,
  `Papers.arxiv_2001_08479.contractionSigma`, `Papers.arxiv_2001_08479.contractionSigmaAbs`:
  signed formulas `\eqref{41}`–`\eqref{42}` and sharp absolute-value repairs for general real
  $\Lambda \ne 0$ and $\lambda_i \in \mathbb{R}$.
- `Papers.arxiv_2001_08479.IsUlamHyersStable`,
  `Papers.arxiv_2001_08479.IsUlamHyersStableClassical`,
  `Papers.arxiv_2001_08479.IsGeneralizedUlamHyersStable`,
  `Papers.arxiv_2001_08479.IsGeneralizedUlamHyersStableClassical`,
  `Papers.arxiv_2001_08479.IsUlamHyersRassiasStable`,
  `Papers.arxiv_2001_08479.IsUlamHyersRassiasStableClassical`,
  `Papers.arxiv_2001_08479.IsGeneralizedUlamHyersRassiasStable`,
  `Papers.arxiv_2001_08479.IsGeneralizedUlamHyersRassiasStableClassical`,
  `Papers.arxiv_2001_08479.IsBVPUlamHyersStable`,
  `Papers.arxiv_2001_08479.IsBVPUlamHyersStableClassical`,
  `Papers.arxiv_2001_08479.IsBVPUlamHyersRassiasStable`,
  `Papers.arxiv_2001_08479.IsBVPUlamHyersRassiasStableClassical`: Ulam stability definitions
  (`\label{d1}`–`\label{d4}`, `main.tex:620–662`) in classical, integral, and BVP forms.
-/

public section

namespace Papers.arxiv_2001_08479

open Filter Function MeasureTheory PsiHilfer Set
open scoped Topology

/-! ### 1. Composite Hilfer Parameter $\xi = \mu + \nu(2 - \mu)$ -/

/-- Second-order composite Hilfer parameter $\xi(\mu, \nu) = \mu + \nu(2 - \mu)$ (`main.tex:102`),
defined as `PsiHilfer.hilferParamOrder 2 μ ν`. -/
def hilferXi (μ ν : ℝ) : ℝ := hilferParamOrder 2 μ ν

theorem hilferXi_eq_hilferParamOrder (μ ν : ℝ) : hilferXi μ ν = hilferParamOrder 2 μ ν := by rfl

theorem hilferXi_def (μ ν : ℝ) : hilferXi μ ν = μ + ν * (2 - μ) := by
  rw [hilferXi_eq_hilferParamOrder, hilferParamOrder_def]
  norm_num

@[simp] theorem hilferXi_zero_right (μ : ℝ) : hilferXi μ 0 = μ := by
  rw [hilferXi_eq_hilferParamOrder, hilferParamOrder_zero_right]

@[simp] theorem hilferXi_one_right (μ : ℝ) : hilferXi μ 1 = 2 := by
  rw [hilferXi_eq_hilferParamOrder, hilferParamOrder_one_right]
  norm_num

theorem two_sub_hilferXi_eq (μ ν : ℝ) : 2 - hilferXi μ ν = (1 - ν) * (2 - μ) := by
  rw [hilferXi_def]; ring

theorem one_lt_hilferXi {μ ν : ℝ} (hμ_lo : 1 < μ) (hμ_hi : μ ≤ 2) (hν₀ : 0 ≤ ν) :
    1 < hilferXi μ ν := by
  rw [hilferXi_def]
  linarith [mul_nonneg hν₀ (sub_nonneg.mpr hμ_hi)]

theorem hilferXi_pos {μ ν : ℝ} (hμ_lo : 1 < μ) (hμ_hi : μ ≤ 2) (hν₀ : 0 ≤ ν) :
    0 < hilferXi μ ν :=
  zero_lt_one.trans (one_lt_hilferXi hμ_lo hμ_hi hν₀)

theorem hilferXi_le_two {μ ν : ℝ} (hμ_hi : μ ≤ 2) (hν₁ : ν ≤ 1) : hilferXi μ ν ≤ 2 := by
  linarith [two_sub_hilferXi_eq μ ν, mul_nonneg (sub_nonneg.mpr hν₁) (sub_nonneg.mpr hμ_hi)]

theorem hilferXi_lt_two {μ ν : ℝ} (hμ_hi : μ < 2) (hν₁ : ν < 1) : hilferXi μ ν < 2 := by
  linarith [two_sub_hilferXi_eq μ ν, mul_pos (sub_pos.mpr hν₁) (sub_pos.mpr hμ_hi)]

theorem two_sub_hilferXi_nonneg {μ ν : ℝ} (hμ_hi : μ ≤ 2) (hν₁ : ν ≤ 1) :
    0 ≤ 2 - hilferXi μ ν :=
  sub_nonneg.mpr (hilferXi_le_two hμ_hi hν₁)

theorem two_sub_hilferXi_pos {μ ν : ℝ} (hμ_hi : μ < 2) (hν₁ : ν < 1) :
    0 < 2 - hilferXi μ ν :=
  sub_pos.mpr (hilferXi_lt_two hμ_hi hν₁)

theorem two_sub_hilferXi_lt_one {μ ν : ℝ} (hμ_lo : 1 < μ) (hμ_hi : μ ≤ 2) (hν₀ : 0 ≤ ν) :
    2 - hilferXi μ ν < 1 := by
  linarith [one_lt_hilferXi hμ_lo hμ_hi hν₀]

theorem two_sub_hilferXi_lt_mu {μ ν : ℝ} (hμ_lo : 1 < μ) (hμ_hi : μ ≤ 2) (hν₀ : 0 ≤ ν) :
    2 - hilferXi μ ν < μ :=
  (two_sub_hilferXi_lt_one hμ_lo hμ_hi hν₀).trans hμ_lo

/-! ### 2. Nonlocal Boundary Functional, Denominator $\Lambda$, and Linear Integral Formula -/

/-- Nonlocal fractional integral boundary functional
$\sum_{i=1}^m \lambda_i \mathcal{I}_{a^+}^{\delta_i; \varphi} y(\tau_i)$ (`\eqref{eq3}`,
`\eqref{eq6}`, `main.tex:86–88, 221–223`). -/
noncomputable def nonlocalBoundaryFunctional {m : ℕ} (a : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (y : ℝ → ℝ) : ℝ :=
  ∑ i : Fin m, lam i * psiRiemannLiouvilleIntegral (δ i) a φ y (τ i)

theorem nonlocalBoundaryFunctional_def {m : ℕ} (a : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (y : ℝ → ℝ) :
    nonlocalBoundaryFunctional a φ lam δ τ y =
      ∑ i : Fin m, lam i * psiRiemannLiouvilleIntegral (δ i) a φ y (τ i) := by rfl

/-- Nonlocal resonance constant
$\Lambda = \frac{(\varphi(b) - \varphi(a))^{\xi - 1}}{\Gamma(\xi)} - \sum_{i=1}^m
\frac{\lambda_i}{\Gamma(\xi + \delta_i)} (\varphi(\tau_i) - \varphi(a))^{\xi + \delta_i - 1}$
(`\eqref{a1}`, `main.tex:235–236`). -/
noncomputable def nonlocalLambda {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) : ℝ :=
  (φ b - φ a) ^ (hilferXi μ ν - 1) / Real.Gamma (hilferXi μ ν) -
    ∑ i : Fin m,
      lam i / Real.Gamma (hilferXi μ ν + δ i) * (φ (τ i) - φ a) ^ (hilferXi μ ν + δ i - 1)

theorem nonlocalLambda_def {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ) (lam δ τ : Fin m → ℝ) :
    nonlocalLambda μ ν a b φ lam δ τ =
      (φ b - φ a) ^ (hilferXi μ ν - 1) / Real.Gamma (hilferXi μ ν) -
        ∑ i : Fin m,
          lam i / Real.Gamma (hilferXi μ ν + δ i) *
            (φ (τ i) - φ a) ^ (hilferXi μ ν + δ i - 1) := by rfl

/-- Nonlocal boundary amplitude functional
$\tilde{A}(h) = \frac{1}{\Lambda \Gamma(\xi)}
\left[\sum_{i=1}^m \lambda_i \mathcal{I}_{a^+}^{\mu + \delta_i; \varphi} h(\tau_i) -
\mathcal{I}_{a^+}^{\mu; \varphi} h(b)\right]$
(`\eqref{3.14}`, `main.tex:293, 373`). -/
noncomputable def boundaryCoeff {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (h : ℝ → ℝ) : ℝ :=
  (nonlocalLambda μ ν a b φ lam δ τ * Real.Gamma (hilferXi μ ν))⁻¹ *
    ((∑ i : Fin m, lam i * psiRiemannLiouvilleIntegral (μ + δ i) a φ h (τ i)) -
      psiRiemannLiouvilleIntegral μ a φ h b)

theorem boundaryCoeff_def {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (h : ℝ → ℝ) :
    boundaryCoeff μ ν a b φ lam δ τ h =
      (nonlocalLambda μ ν a b φ lam δ τ * Real.Gamma (hilferXi μ ν))⁻¹ *
        ((∑ i : Fin m, lam i * psiRiemannLiouvilleIntegral (μ + δ i) a φ h (τ i)) -
          psiRiemannLiouvilleIntegral μ a φ h b) := by rfl

/-- Equivalent linear nonlocal fractional integral solution formula (`\eqref{3.7}`, `\eqref{3.12}`,
`main.tex:227–231, 365`):
$y(t) = (\varphi(t) - \varphi(a))^{\xi - 1} \tilde{A}(h) +
\mathcal{I}_{a^+}^{\mu; \varphi} h(t)$. -/
noncomputable def linearIntegralSolution {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (φ t - φ a) ^ (hilferXi μ ν - 1) * boundaryCoeff μ ν a b φ lam δ τ h +
    psiRiemannLiouvilleIntegral μ a φ h t

@[simp] theorem linearIntegralSolution_apply {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (h : ℝ → ℝ) (t : ℝ) :
    linearIntegralSolution μ ν a b φ lam δ τ h t =
      (φ t - φ a) ^ (hilferXi μ ν - 1) * boundaryCoeff μ ν a b φ lam δ τ h +
        psiRiemannLiouvilleIntegral μ a φ h t := by rfl

theorem linearIntegralSolution_eq_div {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (h : ℝ → ℝ) (t : ℝ) :
    linearIntegralSolution μ ν a b φ lam δ τ h t =
      (φ t - φ a) ^ (hilferXi μ ν - 1) /
        (nonlocalLambda μ ν a b φ lam δ τ * Real.Gamma (hilferXi μ ν)) *
          ((∑ i : Fin m, lam i * psiRiemannLiouvilleIntegral (μ + δ i) a φ h (τ i)) -
            psiRiemannLiouvilleIntegral μ a φ h b) +
        psiRiemannLiouvilleIntegral μ a φ h t := by
  rw [linearIntegralSolution_apply, boundaryCoeff_def, div_eq_mul_inv, mul_assoc]

theorem linearIntegralSolution_at_left {m : ℕ} {μ ν : ℝ} (a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (h : ℝ → ℝ)
    (hμ_lo : 1 < μ) (hμ_hi : μ ≤ 2) (hν₀ : 0 ≤ ν) :
    linearIntegralSolution μ ν a b φ lam δ τ h a = 0 := by
  have hξ : hilferXi μ ν - 1 ≠ 0 := (sub_pos.mpr (one_lt_hilferXi hμ_lo hμ_hi hν₀)).ne'
  rw [linearIntegralSolution_apply, sub_self, Real.zero_rpow hξ, zero_mul, zero_add,
    psiRiemannLiouvilleIntegral_same]

/-! ### 3. Classical Fractional Domain and BVP Solution Predicates -/

/-- Classical fractional regularity domain in $C_{2 - \xi; \varphi}([a, b]; \mathbb{R})$ on which
the second-order $\varphi$-Hilfer derivative ${}^H\mathcal{D}_{a^+}^{\mu, \nu; \varphi, 2} y$ is
pointwise defined on $(a, b)$ and satisfies the Fractional Fundamental Theorem of Calculus:
$y \in C_{2 - \xi; \varphi}([a, b]; \mathbb{R})$ and
$u = \widetilde{\mathcal{I}}_{a^+}^{2 - \xi; \varphi} y$ has differentiable $\varphi$-iterates of
orders $0, 1$ on $(a, b)$ with finite right-hand limits at $a^+$ and second $\varphi$-derivative in
$C_{\gamma; \varphi}([a, b]; \mathbb{R})$ for some $\gamma < 1$. -/
def MemHilferDomain (μ ν a b : ℝ) (φ y : ℝ → ℝ) : Prop :=
  MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ y ∧
    (∀ t ∈ Ioo a b, DifferentiableAt ℝ
      (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ y) t) ∧
    (∀ t ∈ Ioo a b, DifferentiableAt ℝ
      (psiDeriv φ (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ y)) t) ∧
    (∃ c₀ : ℝ, Tendsto
      (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ y) (𝓝[>] a) (𝓝 c₀)) ∧
    (∃ c₁ : ℝ, Tendsto
      (psiDeriv φ (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ y))
      (𝓝[>] a) (𝓝 c₁)) ∧
    (∃ γ < 1, ∃ d : ℝ → ℝ, MemPsiWeightedContinuousOn γ a b φ d ∧
      EqOn (iteratedPsiDeriv 2 φ
        (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ y)) d (Ioo a b))

theorem memHilferDomain_def (μ ν a b : ℝ) (φ y : ℝ → ℝ) :
    MemHilferDomain μ ν a b φ y ↔
      MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ y ∧
        (∀ t ∈ Ioo a b, DifferentiableAt ℝ
          (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ y) t) ∧
        (∀ t ∈ Ioo a b, DifferentiableAt ℝ
          (psiDeriv φ (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ y)) t) ∧
        (∃ c₀ : ℝ, Tendsto
          (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ y) (𝓝[>] a) (𝓝 c₀)) ∧
        (∃ c₁ : ℝ, Tendsto
          (psiDeriv φ (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ y))
          (𝓝[>] a) (𝓝 c₁)) ∧
        (∃ γ < 1, ∃ d : ℝ → ℝ, MemPsiWeightedContinuousOn γ a b φ d ∧
          EqOn (iteratedPsiDeriv 2 φ
            (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ y)) d (Ioo a b)) := by
  rfl

/-- Right-hand-side regularity condition ensuring that $\mathcal{I}_{a^+}^{\mu; \varphi} h$ lies in
`MemHilferDomain μ ν a b φ` and satisfies the pointwise right-inverse identity
${}^H\mathcal{D}_{a^+}^{\mu, \nu; \varphi, 2}(\mathcal{I}_{a^+}^{\mu; \varphi} h) = h$ on $(a, b)$:
automatic when $\nu = 0$, and for $\nu > 0$ requiring that
$g = \mathcal{I}_{a^+}^{1 - \nu(2 - \mu); \varphi} h$ vanishes as $t \to a^+$ and has a
$\varphi$-derivative in $C_{\eta; \varphi}([a, b]; \mathbb{R})$ ($\eta < 1$). -/
def IsHilferRhsRegular (μ ν a b : ℝ) (φ h : ℝ → ℝ) : Prop :=
  ν = 0 ∨ ∃ η < 1, ∃ d : ℝ → ℝ,
    MemPsiWeightedContinuousOn η a b φ d ∧
      Tendsto (psiRiemannLiouvilleIntegral (1 - ν * (2 - μ)) a φ h) (𝓝[>] a) (𝓝 0) ∧
      (∀ t ∈ Ioo a b,
        DifferentiableAt ℝ (psiRiemannLiouvilleIntegral (1 - ν * (2 - μ)) a φ h) t) ∧
      EqOn (psiDeriv φ (psiRiemannLiouvilleIntegral (1 - ν * (2 - μ)) a φ h)) d (Ioo a b)

theorem isHilferRhsRegular_def (μ ν a b : ℝ) (φ h : ℝ → ℝ) :
    IsHilferRhsRegular μ ν a b φ h ↔
      ν = 0 ∨ ∃ η < 1, ∃ d : ℝ → ℝ,
        MemPsiWeightedContinuousOn η a b φ d ∧
          Tendsto (psiRiemannLiouvilleIntegral (1 - ν * (2 - μ)) a φ h) (𝓝[>] a) (𝓝 0) ∧
          (∀ t ∈ Ioo a b,
            DifferentiableAt ℝ (psiRiemannLiouvilleIntegral (1 - ν * (2 - μ)) a φ h) t) ∧
          EqOn (psiDeriv φ (psiRiemannLiouvilleIntegral (1 - ν * (2 - μ)) a φ h)) d (Ioo a b) := by
  rfl

@[simp] theorem isHilferRhsRegular_zero_type (μ a b : ℝ) (φ h : ℝ → ℝ) :
    IsHilferRhsRegular μ 0 a b φ h := by
  rw [isHilferRhsRegular_def]; exact Or.inl rfl

/-- Classical solution of the linear nonlocal $\varphi$-Hilfer boundary value problem
`\eqref{eq4}`–`\eqref{eq6}` (`main.tex:217–224`). -/
def IsLinearNonlocalBVPSolution {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (h y : ℝ → ℝ) : Prop :=
  MemHilferDomain μ ν a b φ y ∧
    (∀ t ∈ Ioo a b, psiHilferDerivOrder 2 μ ν a φ y t = h t) ∧
    Tendsto y (𝓝[>] a) (𝓝 0) ∧
    y a = 0 ∧
    y b = nonlocalBoundaryFunctional a φ lam δ τ y

theorem isLinearNonlocalBVPSolution_def {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (h y : ℝ → ℝ) :
    IsLinearNonlocalBVPSolution μ ν a b φ lam δ τ h y ↔
      MemHilferDomain μ ν a b φ y ∧
        (∀ t ∈ Ioo a b, psiHilferDerivOrder 2 μ ν a φ y t = h t) ∧
        Tendsto y (𝓝[>] a) (𝓝 0) ∧
        y a = 0 ∧
        y b = nonlocalBoundaryFunctional a φ lam δ τ y := by rfl

/-- Classical solution of the unconstrained $\varphi$-Hilfer implicit fractional differential
equation `\eqref{eq1}` (`main.tex:83–84`). -/
def IsImplicitFDESolution (μ ν a b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) : Prop :=
  MemHilferDomain μ ν a b φ y ∧
    ∀ t ∈ Ioo a b,
      psiHilferDerivOrder 2 μ ν a φ y t = f t (y t) (psiHilferDerivOrder 2 μ ν a φ y t)

theorem isImplicitFDESolution_def (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) :
    IsImplicitFDESolution μ ν a b φ f y ↔
      MemHilferDomain μ ν a b φ y ∧
        ∀ t ∈ Ioo a b,
          psiHilferDerivOrder 2 μ ν a φ y t = f t (y t) (psiHilferDerivOrder 2 μ ν a φ y t) := by
  rfl

/-- Classical solution of the nonlocal boundary value problem `\eqref{eq1}`–`\eqref{eq3}` for
$\varphi$-Hilfer implicit fractional differential equations (`main.tex:83–89`). -/
def IsImplicitNonlocalBVPSolution {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) : Prop :=
  IsImplicitFDESolution μ ν a b φ f y ∧
    Tendsto y (𝓝[>] a) (𝓝 0) ∧
    y a = 0 ∧
    y b = nonlocalBoundaryFunctional a φ lam δ τ y

theorem isImplicitNonlocalBVPSolution_def {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) :
    IsImplicitNonlocalBVPSolution μ ν a b φ lam δ τ f y ↔
      IsImplicitFDESolution μ ν a b φ f y ∧
        Tendsto y (𝓝[>] a) (𝓝 0) ∧
        y a = 0 ∧
        y b = nonlocalBoundaryFunctional a φ lam δ τ y := by rfl

/-- Integral (mild) solution of the unconstrained $\varphi$-Hilfer implicit fractional differential
equation `\eqref{eq1}` in $C_{2 - \xi; \varphi}([a, b]; \mathbb{R})$ with initial singular modes
$(c_0, c_1)$. -/
def IsImplicitIntegralFDESolution (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ c₀ c₁ : ℝ, ∃ g : ℝ → ℝ,
    MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ g ∧
      (∀ t ∈ Ioc a b, g t = f t (y t) (g t)) ∧
      (∀ t ∈ Ioc a b,
        y t =
          c₁ * ((φ t - φ a) ^ (hilferXi μ ν - 1) / Real.Gamma (hilferXi μ ν)) +
            c₀ * ((φ t - φ a) ^ (hilferXi μ ν - 2) / Real.Gamma (hilferXi μ ν - 1)) +
            psiRiemannLiouvilleIntegral μ a φ g t)

theorem isImplicitIntegralFDESolution_def (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) :
    IsImplicitIntegralFDESolution μ ν a b φ f y ↔
      ∃ c₀ c₁ : ℝ, ∃ g : ℝ → ℝ,
        MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ g ∧
          (∀ t ∈ Ioc a b, g t = f t (y t) (g t)) ∧
          (∀ t ∈ Ioc a b,
            y t =
              c₁ * ((φ t - φ a) ^ (hilferXi μ ν - 1) / Real.Gamma (hilferXi μ ν)) +
                c₀ * ((φ t - φ a) ^ (hilferXi μ ν - 2) / Real.Gamma (hilferXi μ ν - 1)) +
                psiRiemannLiouvilleIntegral μ a φ g t) := by rfl

/-- Solution of the equivalent fractional integral equation `\eqref{3.12}`–`\eqref{3.14}` for the
nonlocal implicit boundary value problem (`Theorem 3.2`, `main.tex:364–374`). -/
def IsImplicitIntegralBVPSolution {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ,
    MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ g ∧
      (∀ t ∈ Ioc a b, g t = f t (linearIntegralSolution μ ν a b φ lam δ τ g t) (g t)) ∧
      EqOn y (linearIntegralSolution μ ν a b φ lam δ τ g) (Icc a b)

theorem isImplicitIntegralBVPSolution_def {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) :
    IsImplicitIntegralBVPSolution μ ν a b φ lam δ τ f y ↔
      ∃ g : ℝ → ℝ,
        MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ g ∧
          (∀ t ∈ Ioc a b, g t = f t (linearIntegralSolution μ ν a b φ lam δ τ g t) (g t)) ∧
          EqOn y (linearIntegralSolution μ ν a b φ lam δ τ g) (Icc a b) := by rfl

/-! ### 4. Hypothesis $(H1)$ and Banach Fixed-Point Implicit Slope Resolver -/

/-- Superposition closure of $f : (a, b] \times \mathbb{R}^2 \to \mathbb{R}$ on the weighted space
$C_{\gamma; \varphi}([a, b]; \mathbb{R})$ (`main.tex:363, 393, 452`). -/
def MapsWeightedSpace (γ a b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ y g : ℝ → ℝ,
    MemPsiWeightedContinuousOn γ a b φ y →
    MemPsiWeightedContinuousOn γ a b φ g →
    MemPsiWeightedContinuousOn γ a b φ (fun t ↦ f t (y t) (g t))

theorem mapsWeightedSpace_def (γ a b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    MapsWeightedSpace γ a b φ f ↔
      ∀ y g : ℝ → ℝ,
        MemPsiWeightedContinuousOn γ a b φ y →
        MemPsiWeightedContinuousOn γ a b φ g →
        MemPsiWeightedContinuousOn γ a b φ (fun t ↦ f t (y t) (g t)) := by rfl

theorem MapsWeightedSpace.zero_args {γ a b : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : MapsWeightedSpace γ a b φ f) :
    MemPsiWeightedContinuousOn γ a b φ (fun t ↦ f t 0 0) :=
  hf 0 0 (MemPsiWeightedContinuousOn.zero_fun γ a b φ)
    (MemPsiWeightedContinuousOn.zero_fun γ a b φ)

/-- Lipschitz-type condition in $(H1)$ (`main.tex:395–397`):
$|f(t, x_1, y_1) - f(t, x_2, y_2)| \le K |x_1 - x_2| + L |y_1 - y_2|$ for $t \in (a, b]$. -/
def IsImplicitLipschitzOn (a b K L : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioc a b, ∀ x₁ x₂ y₁ y₂ : ℝ,
    |f t x₁ y₁ - f t x₂ y₂| ≤ K * |x₁ - x₂| + L * |y₁ - y₂|

theorem isImplicitLipschitzOn_def (a b K L : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsImplicitLipschitzOn a b K L f ↔
      ∀ t ∈ Ioc a b, ∀ x₁ x₂ y₁ y₂ : ℝ,
        |f t x₁ y₁ - f t x₂ y₂| ≤ K * |x₁ - x₂| + L * |y₁ - y₂| := by rfl

/-- Pointwise implicit slope resolver $\Phi_f(t, u)$ selecting a solution $v \in \mathbb{R}$ of
$v = f(t, u, v)$ when one exists (and $0$ otherwise). Under `IsImplicitLipschitzOn` with
$0 \le L < 1$, $v \mapsto f(t, u, v)$ is a strict contraction on $\mathbb{R}$, so $\Phi_f(t, u)$ is
the unique fixed point and lifts to $C_{\gamma; \varphi}([a, b]; \mathbb{R})$. -/
noncomputable def implicitSlope (f : ℝ → ℝ → ℝ → ℝ) (t u : ℝ) : ℝ := by
  classical exact if h : ∃ v : ℝ, v = f t u v then Classical.choose h else 0

private lemma contractingWith_fiber {a b K L t : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hLip : IsImplicitLipschitzOn a b K L f)
    (ht : t ∈ Ioc a b) (u : ℝ) :
    ContractingWith (Real.toNNReal L) (fun v : ℝ ↦ f t u v) := by
  refine ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal L hL₀, NNReal.coe_one]; exact hL₁,
    LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  rw [Real.coe_toNNReal L hL₀, Real.dist_eq, Real.dist_eq]
  simpa using hLip t ht u u v₁ v₂

theorem existsUnique_fixedPoint_fiber {a b K L t : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hLip : IsImplicitLipschitzOn a b K L f)
    (ht : t ∈ Ioc a b) (u : ℝ) :
    ∃! v : ℝ, v = f t u v := by
  have hc := contractingWith_fiber hL₀ hL₁ hLip ht u
  refine ⟨ContractingWith.fixedPoint (fun v ↦ f t u v) hc, hc.fixedPoint_isFixedPt.symm,
    fun v hv ↦ hc.fixedPoint_unique hv.symm⟩

theorem implicitSlope_fixed {a b K L t : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hLip : IsImplicitLipschitzOn a b K L f)
    (ht : t ∈ Ioc a b) (u : ℝ) :
    implicitSlope f t u = f t u (implicitSlope f t u) := by
  classical
  obtain ⟨v, hv, -⟩ := existsUnique_fixedPoint_fiber hL₀ hL₁ hLip ht u
  have hex : ∃ w : ℝ, w = f t u w := ⟨v, hv⟩
  have heq : implicitSlope f t u = Classical.choose hex := by
    dsimp only [implicitSlope]
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [heq]
  exact Classical.choose_spec hex

theorem eq_implicitSlope_iff {a b K L t : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hLip : IsImplicitLipschitzOn a b K L f)
    (ht : t ∈ Ioc a b) {u v : ℝ} :
    v = implicitSlope f t u ↔ v = f t u v := by
  obtain ⟨w, -, huniq⟩ := existsUnique_fixedPoint_fiber hL₀ hL₁ hLip ht u
  refine ⟨fun h ↦ h ▸ implicitSlope_fixed hL₀ hL₁ hLip ht u, fun hv ↦ ?_⟩
  rw [huniq v hv, huniq (implicitSlope f t u) (implicitSlope_fixed hL₀ hL₁ hLip ht u)]

/-- Pointwise Lipschitz stability of `implicitSlope` (`\eqref{4.8}`, `\eqref{5.6}`,
`main.tex:560, 750`). -/
theorem abs_implicitSlope_sub_le {a b K L t : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hLip : IsImplicitLipschitzOn a b K L f)
    (ht : t ∈ Ioc a b) (u₁ u₂ : ℝ) :
    |implicitSlope f t u₁ - implicitSlope f t u₂| ≤ K / (1 - L) * |u₁ - u₂| := by
  have h1L : 0 < 1 - L := sub_pos.mpr hL₁
  have hstep : |implicitSlope f t u₁ - implicitSlope f t u₂| ≤
      K * |u₁ - u₂| + L * |implicitSlope f t u₁ - implicitSlope f t u₂| := by
    conv_lhs =>
      rw [implicitSlope_fixed hL₀ hL₁ hLip ht u₁, implicitSlope_fixed hL₀ hL₁ hLip ht u₂]
    exact hLip t ht u₁ u₂ _ _
  rw [div_mul_eq_mul_div, le_div_iff₀ h1L]
  linarith

/-- Pointwise affine growth bound on `implicitSlope` (`\eqref{4.4}`, `main.tex:478`). -/
theorem abs_implicitSlope_le {a b K L t : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hLip : IsImplicitLipschitzOn a b K L f)
    (ht : t ∈ Ioc a b) (u : ℝ) :
    |implicitSlope f t u| ≤ K / (1 - L) * |u| + (1 - L)⁻¹ * |f t 0 0| := by
  have h1L : 0 < 1 - L := sub_pos.mpr hL₁
  set s := implicitSlope f t u
  have hs_eq : s = f t u s := implicitSlope_fixed hL₀ hL₁ hLip ht u
  have h1 : |s| ≤ |f t u s - f t 0 0| + |f t 0 0| := by
    have hsum : (f t u s - f t 0 0) + f t 0 0 = s := by linarith [hs_eq]
    simpa [hsum] using abs_add_le (f t u s - f t 0 0) (f t 0 0)
  have h2 : |f t u s - f t 0 0| ≤ K * |u| + L * |s| := by
    simpa using hLip t ht u 0 s 0
  have hmul : |s| * (1 - L) ≤ K * |u| + 1 * |f t 0 0| := by linarith
  calc |s|
      ≤ (K * |u| + 1 * |f t 0 0|) / (1 - L) := (le_div_iff₀ h1L).mpr hmul
    _ = K / (1 - L) * |u| + (1 - L)⁻¹ * |f t 0 0| := by ring

/-- Weighted-space regularity of $t \mapsto \Phi_f(t, y(t))$: under `MapsWeightedSpace` and
`IsImplicitLipschitzOn` ($0 \le L < 1$), `fun t ↦ implicitSlope f t (y t)` belongs to
$C_{\gamma; \varphi}([a, b]; \mathbb{R})$ whenever $y \in C_{\gamma; \varphi}([a, b]; \mathbb{R})$
(`main.tex:452`). -/
theorem memPsiWeightedContinuousOn_implicitSlope {γ a b K L : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace γ a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hy : MemPsiWeightedContinuousOn γ a b φ y) :
    MemPsiWeightedContinuousOn γ a b φ (fun t ↦ implicitSlope f t (y t)) := by
  let T : PsiWeightedContinuousMap γ a b φ ℝ → PsiWeightedContinuousMap γ a b φ ℝ :=
    fun G ↦ PsiWeightedContinuousMap.ofMem hab hφ
      (hMap y G hy (G.memPsiWeightedContinuousOn hφ))
  have hT_contr : ContractingWith (Real.toNNReal L) T := by
    refine ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal L hL₀, NNReal.coe_one]; exact hL₁,
      LipschitzWith.of_dist_le_mul fun G₁ G₂ ↦ ?_⟩
    rw [Real.coe_toNNReal L hL₀, dist_eq_norm, dist_eq_norm,
      (T G₁ - T G₂).norm_le_iff hab hφ (mul_nonneg hL₀ (norm_nonneg (G₁ - G₂)))]
    intro t ht
    have hrpow_pos : 0 < (φ t - φ a) ^ γ := Real.rpow_pos_of_pos (hφ.sub_pos ht) γ
    rw [PsiWeightedContinuousMap.sub_apply,
      PsiWeightedContinuousMap.ofMem_apply_of_mem_Ioc hab hφ _ ht,
      PsiWeightedContinuousMap.ofMem_apply_of_mem_Ioc hab hφ _ ht,
      smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hrpow_pos]
    calc (φ t - φ a) ^ γ * |f t (y t) (G₁ t) - f t (y t) (G₂ t)|
        ≤ (φ t - φ a) ^ γ * (K * |y t - y t| + L * |G₁ t - G₂ t|) :=
          mul_le_mul_of_nonneg_left (hLip t ht (y t) (y t) (G₁ t) (G₂ t)) hrpow_pos.le
      _ = L * ((φ t - φ a) ^ γ * |G₁ t - G₂ t|) := by simp; ring
      _ ≤ L * ‖G₁ - G₂‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hL₀
          have hle := ((G₁ - G₂).norm_le_iff hab hφ (norm_nonneg _)).mp le_rfl t ht
          simpa [PsiWeightedContinuousMap.sub_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
            abs_of_pos hrpow_pos] using hle
  let G_star := ContractingWith.fixedPoint T hT_contr
  have hfp : T G_star = G_star := hT_contr.fixedPoint_isFixedPt
  refine (G_star.memPsiWeightedContinuousOn hφ).congr fun t ht ↦ ?_
  have hG_eq : G_star t = f t (y t) (G_star t) := by
    conv_lhs => rw [← hfp]
    exact PsiWeightedContinuousMap.ofMem_apply_of_mem_Ioc hab hφ _ ht
  exact (eq_implicitSlope_iff hL₀ hL₁ hLip ht).mpr hG_eq

/-! ### 5. Contraction Constants (`\eqref{41}`–`\eqref{42}`) and Absolute-Value Repairs -/

/-- Paper's signed boundary constant $\Omega$ (`\eqref{42}`, `main.tex:404–405`). -/
noncomputable def boundaryOmega {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ) (lam δ : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m,
      lam i * (φ b - φ a) ^ (δ i) / Real.Gamma (hilferXi μ ν + μ + δ i - 1)) +
    (Real.Gamma (hilferXi μ ν + μ - 1))⁻¹

theorem boundaryOmega_def {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ) (lam δ : Fin m → ℝ) :
    boundaryOmega μ ν a b φ lam δ =
      (∑ i : Fin m,
          lam i * (φ b - φ a) ^ (δ i) / Real.Gamma (hilferXi μ ν + μ + δ i - 1)) +
        (Real.Gamma (hilferXi μ ν + μ - 1))⁻¹ := by rfl

/-- Repaired boundary constant $\Omega_{\mathrm{abs}}$ placing $|\lambda_i|$ on boundary weights so
the triangle inequality holds for arbitrary $\lambda_i \in \mathbb{R}$. -/
noncomputable def boundaryOmegaAbs {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ) (lam δ : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m,
      |lam i| * (φ b - φ a) ^ (δ i) / Real.Gamma (hilferXi μ ν + μ + δ i - 1)) +
    (Real.Gamma (hilferXi μ ν + μ - 1))⁻¹

theorem boundaryOmegaAbs_def {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ) (lam δ : Fin m → ℝ) :
    boundaryOmegaAbs μ ν a b φ lam δ =
      (∑ i : Fin m,
          |lam i| * (φ b - φ a) ^ (δ i) / Real.Gamma (hilferXi μ ν + μ + δ i - 1)) +
        (Real.Gamma (hilferXi μ ν + μ - 1))⁻¹ := by rfl

theorem boundaryOmegaAbs_eq_boundaryOmega_of_nonneg {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    {lam : Fin m → ℝ} (δ : Fin m → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    boundaryOmegaAbs μ ν a b φ lam δ = boundaryOmega μ ν a b φ lam δ := by
  rw [boundaryOmegaAbs_def, boundaryOmega_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_of_nonneg (hlam i)]

/-- Paper's signed contraction constant $\sigma$ (`\eqref{41}`, `main.tex:400`). -/
noncomputable def contractionSigma {m : ℕ} (μ ν a b K L : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) : ℝ :=
  K * Real.Gamma (hilferXi μ ν - 1) * (φ b - φ a) ^ μ / (1 - L) *
    ((φ b - φ a) ^ (hilferXi μ ν - 1) /
        (Real.Gamma (hilferXi μ ν) * nonlocalLambda μ ν a b φ lam δ τ) *
        boundaryOmega μ ν a b φ lam δ +
      (Real.Gamma (hilferXi μ ν + μ - 1))⁻¹)

theorem contractionSigma_def {m : ℕ} (μ ν a b K L : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) :
    contractionSigma μ ν a b K L φ lam δ τ =
      K * Real.Gamma (hilferXi μ ν - 1) * (φ b - φ a) ^ μ / (1 - L) *
        ((φ b - φ a) ^ (hilferXi μ ν - 1) /
            (Real.Gamma (hilferXi μ ν) * nonlocalLambda μ ν a b φ lam δ τ) *
            boundaryOmega μ ν a b φ lam δ +
          (Real.Gamma (hilferXi μ ν + μ - 1))⁻¹) := by rfl

/-- Repaired contraction constant $\sigma_{\mathrm{abs}}$ placing $|\Lambda|$ and
$\Omega_{\mathrm{abs}}$ in `\eqref{41}` (`main.tex:400`). Coincides with `contractionSigma`
whenever $\Lambda > 0$ and $\lambda_i \ge 0$. -/
noncomputable def contractionSigmaAbs {m : ℕ} (μ ν a b K L : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) : ℝ :=
  K * Real.Gamma (hilferXi μ ν - 1) * (φ b - φ a) ^ μ / (1 - L) *
    ((φ b - φ a) ^ (hilferXi μ ν - 1) /
        (Real.Gamma (hilferXi μ ν) * |nonlocalLambda μ ν a b φ lam δ τ|) *
        boundaryOmegaAbs μ ν a b φ lam δ +
      (Real.Gamma (hilferXi μ ν + μ - 1))⁻¹)

theorem contractionSigmaAbs_def {m : ℕ} (μ ν a b K L : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) :
    contractionSigmaAbs μ ν a b K L φ lam δ τ =
      K * Real.Gamma (hilferXi μ ν - 1) * (φ b - φ a) ^ μ / (1 - L) *
        ((φ b - φ a) ^ (hilferXi μ ν - 1) /
            (Real.Gamma (hilferXi μ ν) * |nonlocalLambda μ ν a b φ lam δ τ|) *
            boundaryOmegaAbs μ ν a b φ lam δ +
          (Real.Gamma (hilferXi μ ν + μ - 1))⁻¹) := by rfl

theorem contractionSigmaAbs_eq_contractionSigma_of_pos {m : ℕ} (μ ν a b K L : ℝ) (φ : ℝ → ℝ)
    {lam δ τ : Fin m → ℝ} (hΛ : 0 < nonlocalLambda μ ν a b φ lam δ τ)
    (hlam : ∀ i, 0 ≤ lam i) :
    contractionSigmaAbs μ ν a b K L φ lam δ τ = contractionSigma μ ν a b K L φ lam δ τ := by
  rw [contractionSigmaAbs_def, contractionSigma_def, abs_of_pos hΛ,
    boundaryOmegaAbs_eq_boundaryOmega_of_nonneg μ ν a b φ δ hlam]

/-! ### 6. Ulam–Hyers and Ulam–Hyers–Rassias Stability Definitions (Section 5) -/

/-- **Definition 5.1 (`\label{d1}`, `main.tex:620–630`)**: Ulam–Hyers stability of the implicit
$\varphi$-Hilfer fractional differential equation `\eqref{eq1}` in classical differential form. -/
def IsUlamHyersStableClassical (μ ν a b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ C_f > 0, ∀ ε > 0, ∀ z : ℝ → ℝ,
    MemHilferDomain μ ν a b φ z →
    (∀ t ∈ Ioo a b,
      |psiHilferDerivOrder 2 μ ν a φ z t -
        f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε) →
    ∃ y : ℝ → ℝ,
      IsImplicitFDESolution μ ν a b φ f y ∧
        psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ (z - y) ≤ C_f * ε

/-- Integral-solution Ulam–Hyers stability of `\eqref{eq1}` (`\label{d1}`, `main.tex:620–630`)
valid across all $0 \le \nu \le 1$. -/
def IsUlamHyersStable (μ ν a b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ C_f > 0, ∀ ε > 0, ∀ z : ℝ → ℝ,
    MemHilferDomain μ ν a b φ z →
    (∀ t ∈ Ioo a b,
      |psiHilferDerivOrder 2 μ ν a φ z t -
        f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε) →
    ∃ y : ℝ → ℝ,
      IsImplicitIntegralFDESolution μ ν a b φ f y ∧
        psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ (z - y) ≤ C_f * ε

theorem isUlamHyersStableClassical_def (μ ν a b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsUlamHyersStableClassical μ ν a b φ f ↔
      ∃ C_f > 0, ∀ ε > 0, ∀ z : ℝ → ℝ,
        MemHilferDomain μ ν a b φ z →
        (∀ t ∈ Ioo a b,
          |psiHilferDerivOrder 2 μ ν a φ z t -
            f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε) →
        ∃ y : ℝ → ℝ,
          IsImplicitFDESolution μ ν a b φ f y ∧
            psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ (z - y) ≤ C_f * ε := by rfl

theorem isUlamHyersStable_def (μ ν a b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsUlamHyersStable μ ν a b φ f ↔
      ∃ C_f > 0, ∀ ε > 0, ∀ z : ℝ → ℝ,
        MemHilferDomain μ ν a b φ z →
        (∀ t ∈ Ioo a b,
          |psiHilferDerivOrder 2 μ ν a φ z t -
            f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε) →
        ∃ y : ℝ → ℝ,
          IsImplicitIntegralFDESolution μ ν a b φ f y ∧
            psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ (z - y) ≤ C_f * ε := by rfl

/-- **Definition 5.2 (`\label{d2}`, `main.tex:632–638`)**: Generalized Ulam–Hyers stability of
`\eqref{eq1}`. -/
def IsGeneralizedUlamHyersStable (μ ν a b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ φ_f : ℝ → ℝ,
    ContinuousOn φ_f (Ici 0) ∧
    (∀ r ≥ 0, 0 ≤ φ_f r) ∧
    φ_f 0 = 0 ∧
    ∀ ε > 0, ∀ z : ℝ → ℝ,
      MemHilferDomain μ ν a b φ z →
      (∀ t ∈ Ioo a b,
        |psiHilferDerivOrder 2 μ ν a φ z t -
          f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε) →
      ∃ y : ℝ → ℝ,
        IsImplicitIntegralFDESolution μ ν a b φ f y ∧
          psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ (z - y) ≤ φ_f ε

theorem isGeneralizedUlamHyersStable_def (μ ν a b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsGeneralizedUlamHyersStable μ ν a b φ f ↔
      ∃ φ_f : ℝ → ℝ,
        ContinuousOn φ_f (Ici 0) ∧
        (∀ r ≥ 0, 0 ≤ φ_f r) ∧
        φ_f 0 = 0 ∧
        ∀ ε > 0, ∀ z : ℝ → ℝ,
          MemHilferDomain μ ν a b φ z →
          (∀ t ∈ Ioo a b,
            |psiHilferDerivOrder 2 μ ν a φ z t -
              f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε) →
          ∃ y : ℝ → ℝ,
            IsImplicitIntegralFDESolution μ ν a b φ f y ∧
              psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ (z - y) ≤ φ_f ε := by rfl

/-- **Definition 5.3 (`\label{d3}`, `main.tex:640–650`)**: Ulam–Hyers–Rassias stability of
`\eqref{eq1}` with respect to $\chi : \mathbb{R} \to \mathbb{R}$. -/
def IsUlamHyersRassiasStable (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (χ : ℝ → ℝ) : Prop :=
  ∃ C_fχ > 0, ∀ ε > 0, ∀ z : ℝ → ℝ,
    MemHilferDomain μ ν a b φ z →
    (∀ t ∈ Ioo a b,
      |psiHilferDerivOrder 2 μ ν a φ z t -
        f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε * χ t) →
    ∃ y : ℝ → ℝ,
      IsImplicitIntegralFDESolution μ ν a b φ f y ∧
        ∀ t ∈ Ioc a b, |(φ t - φ a) ^ (2 - hilferXi μ ν) * (z t - y t)| ≤ ε * C_fχ * χ t

theorem isUlamHyersRassiasStable_def (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (χ : ℝ → ℝ) :
    IsUlamHyersRassiasStable μ ν a b φ f χ ↔
      ∃ C_fχ > 0, ∀ ε > 0, ∀ z : ℝ → ℝ,
        MemHilferDomain μ ν a b φ z →
        (∀ t ∈ Ioo a b,
          |psiHilferDerivOrder 2 μ ν a φ z t -
            f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε * χ t) →
        ∃ y : ℝ → ℝ,
          IsImplicitIntegralFDESolution μ ν a b φ f y ∧
            ∀ t ∈ Ioc a b,
              |(φ t - φ a) ^ (2 - hilferXi μ ν) * (z t - y t)| ≤ ε * C_fχ * χ t := by rfl

/-- Classical differential form of Definition 5.3. -/
def IsUlamHyersRassiasStableClassical (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (χ : ℝ → ℝ) : Prop :=
  ∃ C_fχ > 0, ∀ ε > 0, ∀ z : ℝ → ℝ,
    MemHilferDomain μ ν a b φ z →
    (∀ t ∈ Ioo a b,
      |psiHilferDerivOrder 2 μ ν a φ z t -
        f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε * χ t) →
    ∃ y : ℝ → ℝ,
      IsImplicitFDESolution μ ν a b φ f y ∧
        ∀ t ∈ Ioc a b, |(φ t - φ a) ^ (2 - hilferXi μ ν) * (z t - y t)| ≤ ε * C_fχ * χ t

theorem isUlamHyersRassiasStableClassical_def (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (χ : ℝ → ℝ) :
    IsUlamHyersRassiasStableClassical μ ν a b φ f χ ↔
      ∃ C_fχ > 0, ∀ ε > 0, ∀ z : ℝ → ℝ,
        MemHilferDomain μ ν a b φ z →
        (∀ t ∈ Ioo a b,
          |psiHilferDerivOrder 2 μ ν a φ z t -
            f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε * χ t) →
        ∃ y : ℝ → ℝ,
          IsImplicitFDESolution μ ν a b φ f y ∧
            ∀ t ∈ Ioc a b,
              |(φ t - φ a) ^ (2 - hilferXi μ ν) * (z t - y t)| ≤ ε * C_fχ * χ t := by rfl

/-- **Definition 5.4 (`\label{d4}`, `main.tex:652–662`)**: Generalized Ulam–Hyers–Rassias stability
of `\eqref{eq1}` with respect to $\chi : \mathbb{R} \to \mathbb{R}$. -/
def IsGeneralizedUlamHyersRassiasStable (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (χ : ℝ → ℝ) : Prop :=
  ∃ C_fχ > 0, ∀ z : ℝ → ℝ,
    MemHilferDomain μ ν a b φ z →
    (∀ t ∈ Ioo a b,
      |psiHilferDerivOrder 2 μ ν a φ z t -
        f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ χ t) →
    ∃ y : ℝ → ℝ,
      IsImplicitIntegralFDESolution μ ν a b φ f y ∧
        ∀ t ∈ Ioc a b, |(φ t - φ a) ^ (2 - hilferXi μ ν) * (z t - y t)| ≤ C_fχ * χ t

theorem isGeneralizedUlamHyersRassiasStable_def (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (χ : ℝ → ℝ) :
    IsGeneralizedUlamHyersRassiasStable μ ν a b φ f χ ↔
      ∃ C_fχ > 0, ∀ z : ℝ → ℝ,
        MemHilferDomain μ ν a b φ z →
        (∀ t ∈ Ioo a b,
          |psiHilferDerivOrder 2 μ ν a φ z t -
            f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ χ t) →
        ∃ y : ℝ → ℝ,
          IsImplicitIntegralFDESolution μ ν a b φ f y ∧
            ∀ t ∈ Ioc a b,
              |(φ t - φ a) ^ (2 - hilferXi μ ν) * (z t - y t)| ≤ C_fχ * χ t := by rfl

/-- Matched-boundary nonlocal BVP Ulam–Hyers stability for approximate solutions satisfying
`\eqref{eq2}`–`\eqref{eq3}` (`main.tex:709–721, 884–894`). -/
def IsBVPUlamHyersStable {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ C_f > 0, ∀ ε > 0, ∀ z : ℝ → ℝ,
    MemHilferDomain μ ν a b φ z →
    Tendsto z (𝓝[>] a) (𝓝 0) →
    z a = 0 →
    z b = nonlocalBoundaryFunctional a φ lam δ τ z →
    (∀ t ∈ Ioo a b,
      |psiHilferDerivOrder 2 μ ν a φ z t -
        f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε) →
    ∃ y : ℝ → ℝ,
      IsImplicitIntegralBVPSolution μ ν a b φ lam δ τ f y ∧
        psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ (z - y) ≤ C_f * ε

theorem isBVPUlamHyersStable_def {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsBVPUlamHyersStable μ ν a b φ lam δ τ f ↔
      ∃ C_f > 0, ∀ ε > 0, ∀ z : ℝ → ℝ,
        MemHilferDomain μ ν a b φ z →
        Tendsto z (𝓝[>] a) (𝓝 0) →
        z a = 0 →
        z b = nonlocalBoundaryFunctional a φ lam δ τ z →
        (∀ t ∈ Ioo a b,
          |psiHilferDerivOrder 2 μ ν a φ z t -
            f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε) →
        ∃ y : ℝ → ℝ,
          IsImplicitIntegralBVPSolution μ ν a b φ lam δ τ f y ∧
            psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ (z - y) ≤ C_f * ε := by rfl

/-- Matched-boundary nonlocal BVP Ulam–Hyers–Rassias stability for approximate solutions satisfying
`\eqref{eq2}`–`\eqref{eq3}` (`main.tex:816, 903–913`). -/
def IsBVPUlamHyersRassiasStable {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (χ : ℝ → ℝ) : Prop :=
  ∃ C_fχ > 0, ∀ ε > 0, ∀ z : ℝ → ℝ,
    MemHilferDomain μ ν a b φ z →
    Tendsto z (𝓝[>] a) (𝓝 0) →
    z a = 0 →
    z b = nonlocalBoundaryFunctional a φ lam δ τ z →
    (∀ t ∈ Ioo a b,
      |psiHilferDerivOrder 2 μ ν a φ z t -
        f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε * χ t) →
    ∃ y : ℝ → ℝ,
      IsImplicitIntegralBVPSolution μ ν a b φ lam δ τ f y ∧
        ∀ t ∈ Ioc a b, |(φ t - φ a) ^ (2 - hilferXi μ ν) * (z t - y t)| ≤ ε * C_fχ * χ t

theorem isBVPUlamHyersRassiasStable_def {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (χ : ℝ → ℝ) :
    IsBVPUlamHyersRassiasStable μ ν a b φ lam δ τ f χ ↔
      ∃ C_fχ > 0, ∀ ε > 0, ∀ z : ℝ → ℝ,
        MemHilferDomain μ ν a b φ z →
        Tendsto z (𝓝[>] a) (𝓝 0) →
        z a = 0 →
        z b = nonlocalBoundaryFunctional a φ lam δ τ z →
        (∀ t ∈ Ioo a b,
          |psiHilferDerivOrder 2 μ ν a φ z t -
            f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε * χ t) →
        ∃ y : ℝ → ℝ,
          IsImplicitIntegralBVPSolution μ ν a b φ lam δ τ f y ∧
            ∀ t ∈ Ioc a b,
              |(φ t - φ a) ^ (2 - hilferXi μ ν) * (z t - y t)| ≤ ε * C_fχ * χ t := by rfl

/-- Classical differential form of Definition 5.2 (`\label{d2}`, `main.tex:632–638`): generalized
Ulam–Hyers stability of `\eqref{eq1}` with `IsImplicitFDESolution`. -/
def IsGeneralizedUlamHyersStableClassical (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ φ_f : ℝ → ℝ,
    ContinuousOn φ_f (Ici 0) ∧
    (∀ r ≥ 0, 0 ≤ φ_f r) ∧
    φ_f 0 = 0 ∧
    ∀ ε > 0, ∀ z : ℝ → ℝ,
      MemHilferDomain μ ν a b φ z →
      (∀ t ∈ Ioo a b,
        |psiHilferDerivOrder 2 μ ν a φ z t -
          f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε) →
      ∃ y : ℝ → ℝ,
        IsImplicitFDESolution μ ν a b φ f y ∧
          psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ (z - y) ≤ φ_f ε

theorem isGeneralizedUlamHyersStableClassical_def (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) :
    IsGeneralizedUlamHyersStableClassical μ ν a b φ f ↔
      ∃ φ_f : ℝ → ℝ,
        ContinuousOn φ_f (Ici 0) ∧
        (∀ r ≥ 0, 0 ≤ φ_f r) ∧
        φ_f 0 = 0 ∧
        ∀ ε > 0, ∀ z : ℝ → ℝ,
          MemHilferDomain μ ν a b φ z →
          (∀ t ∈ Ioo a b,
            |psiHilferDerivOrder 2 μ ν a φ z t -
              f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε) →
          ∃ y : ℝ → ℝ,
            IsImplicitFDESolution μ ν a b φ f y ∧
              psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ (z - y) ≤ φ_f ε := by rfl

/-- Classical differential form of Definition 5.4 (`\label{d4}`, `main.tex:652–662`): generalized
Ulam–Hyers–Rassias stability of `\eqref{eq1}` with `IsImplicitFDESolution`. -/
def IsGeneralizedUlamHyersRassiasStableClassical (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (χ : ℝ → ℝ) : Prop :=
  ∃ C_fχ > 0, ∀ z : ℝ → ℝ,
    MemHilferDomain μ ν a b φ z →
    (∀ t ∈ Ioo a b,
      |psiHilferDerivOrder 2 μ ν a φ z t -
        f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ χ t) →
    ∃ y : ℝ → ℝ,
      IsImplicitFDESolution μ ν a b φ f y ∧
        ∀ t ∈ Ioc a b, |(φ t - φ a) ^ (2 - hilferXi μ ν) * (z t - y t)| ≤ C_fχ * χ t

theorem isGeneralizedUlamHyersRassiasStableClassical_def (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (χ : ℝ → ℝ) :
    IsGeneralizedUlamHyersRassiasStableClassical μ ν a b φ f χ ↔
      ∃ C_fχ > 0, ∀ z : ℝ → ℝ,
        MemHilferDomain μ ν a b φ z →
        (∀ t ∈ Ioo a b,
          |psiHilferDerivOrder 2 μ ν a φ z t -
            f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ χ t) →
        ∃ y : ℝ → ℝ,
          IsImplicitFDESolution μ ν a b φ f y ∧
            ∀ t ∈ Ioc a b,
              |(φ t - φ a) ^ (2 - hilferXi μ ν) * (z t - y t)| ≤ C_fχ * χ t := by rfl

/-- Classical differential matched-boundary nonlocal BVP Ulam–Hyers stability (`\eqref{eq1}`–
`\eqref{eq3}` with `IsImplicitNonlocalBVPSolution`). -/
def IsBVPUlamHyersStableClassical {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ C_f > 0, ∀ ε > 0, ∀ z : ℝ → ℝ,
    MemHilferDomain μ ν a b φ z →
    Tendsto z (𝓝[>] a) (𝓝 0) →
    z a = 0 →
    z b = nonlocalBoundaryFunctional a φ lam δ τ z →
    (∀ t ∈ Ioo a b,
      |psiHilferDerivOrder 2 μ ν a φ z t -
        f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε) →
    ∃ y : ℝ → ℝ,
      IsImplicitNonlocalBVPSolution μ ν a b φ lam δ τ f y ∧
        psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ (z - y) ≤ C_f * ε

theorem isBVPUlamHyersStableClassical_def {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsBVPUlamHyersStableClassical μ ν a b φ lam δ τ f ↔
      ∃ C_f > 0, ∀ ε > 0, ∀ z : ℝ → ℝ,
        MemHilferDomain μ ν a b φ z →
        Tendsto z (𝓝[>] a) (𝓝 0) →
        z a = 0 →
        z b = nonlocalBoundaryFunctional a φ lam δ τ z →
        (∀ t ∈ Ioo a b,
          |psiHilferDerivOrder 2 μ ν a φ z t -
            f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε) →
        ∃ y : ℝ → ℝ,
          IsImplicitNonlocalBVPSolution μ ν a b φ lam δ τ f y ∧
            psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ (z - y) ≤ C_f * ε := by rfl

/-- Classical differential matched-boundary nonlocal BVP Ulam–Hyers–Rassias stability
(`\eqref{eq1}`–`\eqref{eq3}` with `IsImplicitNonlocalBVPSolution`). -/
def IsBVPUlamHyersRassiasStableClassical {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (χ : ℝ → ℝ) : Prop :=
  ∃ C_fχ > 0, ∀ ε > 0, ∀ z : ℝ → ℝ,
    MemHilferDomain μ ν a b φ z →
    Tendsto z (𝓝[>] a) (𝓝 0) →
    z a = 0 →
    z b = nonlocalBoundaryFunctional a φ lam δ τ z →
    (∀ t ∈ Ioo a b,
      |psiHilferDerivOrder 2 μ ν a φ z t -
        f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε * χ t) →
    ∃ y : ℝ → ℝ,
      IsImplicitNonlocalBVPSolution μ ν a b φ lam δ τ f y ∧
        ∀ t ∈ Ioc a b, |(φ t - φ a) ^ (2 - hilferXi μ ν) * (z t - y t)| ≤ ε * C_fχ * χ t

theorem isBVPUlamHyersRassiasStableClassical_def {m : ℕ} (μ ν a b : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (χ : ℝ → ℝ) :
    IsBVPUlamHyersRassiasStableClassical μ ν a b φ lam δ τ f χ ↔
      ∃ C_fχ > 0, ∀ ε > 0, ∀ z : ℝ → ℝ,
        MemHilferDomain μ ν a b φ z →
        Tendsto z (𝓝[>] a) (𝓝 0) →
        z a = 0 →
        z b = nonlocalBoundaryFunctional a φ lam δ τ z →
        (∀ t ∈ Ioo a b,
          |psiHilferDerivOrder 2 μ ν a φ z t -
            f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε * χ t) →
        ∃ y : ℝ → ℝ,
          IsImplicitNonlocalBVPSolution μ ν a b φ lam δ τ f y ∧
            ∀ t ∈ Ioc a b,
              |(φ t - φ a) ^ (2 - hilferXi μ ν) * (z t - y t)| ≤ ε * C_fχ * χ t := by rfl

end Papers.arxiv_2001_08479
