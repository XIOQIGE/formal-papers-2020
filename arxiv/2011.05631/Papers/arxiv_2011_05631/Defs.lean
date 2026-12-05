module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Zhang, Yanhui Lv, "Supercloseness of
   finite element method on a Bakhvalov-type mesh for a singularly perturbed problem with two
   parameters", arXiv:2011.05631, https://arxiv.org/abs/2011.05631. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Definitions for Two-Parameter Singularly Perturbed FEM on a Bakhvalov-Type Mesh

Core mathematical definitions and API lemmas for the one-dimensional two-parameter singularly
perturbed convection-reaction-diffusion boundary value problem on `Ω = (0, 1)`, its weak and
classical formulations, characteristic boundary-layer parameters `μ₀, μ₁`, the Bakhvalov-type
mesh `{x_i}_{i=0}^N`, linear finite element hat basis functions, Lagrange interpolation `v^I`,
and the modified interpolation `Π u = S^I + E₀^I + π E₁`.

## Main declarations

- `unitOpen`, `H1Unit`, `H10Unit`, `contRep`: canonical `TauCeti` Sobolev spaces `H¹(0, 1)` and
  `H¹₀(0, 1)` and their continuous representatives on `[0, 1]`.
- `l2NormSq`, `l2Norm`, `h1SemiNormSq`, `h1SemiNorm`, `energyNormSq`, `energyNorm`: `L²`, `H¹`
  seminorm, and `ε₁`-weighted energy norm `‖v‖_E`.
- `charRoot0`, `charRoot1`, `mu0`, `mu1`: characteristic roots `g₀ < 0 < g₁` and layer parameters
  `μ₀ = -max_{[0,1]} g₀` and `μ₁ = min_{[0,1]} g₁`.
- `bilinearFormRaw`, `IsWeakSolution`, `IsClassicalSolution`, `IsFESolution`: bilinear form
  `a(u, v)` and solution predicates.
- `sigma`, `meshGenPhi0`, `meshGenPhi1`, `bakhvalovNode`, `meshSize`, `bakhvalovFin`:
  Bakhvalov-type mesh transition points `σ_j`, mesh generating functions `φ_0, φ_1`, and nodes.
- `hatFun`, `lagrangeInterp`, `projE1`, `piE1`, `piU`: piecewise linear hat basis functions `θ_i`,
  Lagrange interpolant `v^I`, transition-node projection `P E₁`, and modified interpolants
  `π E₁` and `Π u`.

## Source correspondence

Corresponds to Sections 1, 2.1, 2.2, and 3 of Jin Zhang and Yanhui Lv,
*Supercloseness of finite element method on a Bakhvalov-type mesh for a singularly perturbed
problem with two parameters*, `arXiv:2011.05631` (Eqs. (1)–(3), Eqs. (8)–(11), Eqs. (17)–(20)).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05631

open MeasureTheory Set TopologicalSpace

/-! ### Canonical 1D Sobolev spaces and energy norm -/

/-- The open unit interval `Ω = (0, 1) ⊂ ℝ`. -/
@[expose]
def unitOpen : Opens ℝ :=
  ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- The canonical Sobolev space `H¹(0, 1) = W^{1,2}(0, 1)`. -/
abbrev H1Unit : Type :=
  TauCeti.W1p (volume : Measure ℝ) unitOpen 2

/-- The canonical zero-trace Sobolev space `H¹₀(0, 1) = W^{1,2}_0(0, 1)`. -/
abbrev H10Unit : Type :=
  TauCeti.W1p0 (volume : Measure ℝ) unitOpen 2

/-- The canonical continuous representative of an element of `H¹(0, 1)` on `[0, 1]`. -/
def contRep (v : H1Unit) : C(Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one v

theorem contRep_def (v : H1Unit) :
    contRep v = TauCeti.W1p.intervalRepresentativeL zero_lt_one v := by rfl

/-- The squared `L²(0, 1)` norm `‖v‖²` of `v ∈ H¹(0, 1)`. -/
def l2NormSq (v : H1Unit) : ℝ :=
  ‖TauCeti.W1p.value v‖ ^ 2

theorem l2NormSq_def (v : H1Unit) :
    l2NormSq v = ‖TauCeti.W1p.value v‖ ^ 2 := by rfl

/-- The `L²(0, 1)` norm `‖v‖` of `v ∈ H¹(0, 1)`. -/
def l2Norm (v : H1Unit) : ℝ :=
  ‖TauCeti.W1p.value v‖

theorem l2Norm_def (v : H1Unit) :
    l2Norm v = ‖TauCeti.W1p.value v‖ := by rfl

/-- The squared `H¹(0, 1)` seminorm `|v|₁² = ‖v'‖²` of `v ∈ H¹(0, 1)`. -/
def h1SemiNormSq (v : H1Unit) : ℝ :=
  ‖TauCeti.W1p.gradient v‖ ^ 2

theorem h1SemiNormSq_def (v : H1Unit) :
    h1SemiNormSq v = ‖TauCeti.W1p.gradient v‖ ^ 2 := by rfl

/-- The `H¹(0, 1)` seminorm `|v|₁ = ‖v'‖` of `v ∈ H¹(0, 1)`. -/
def h1SemiNorm (v : H1Unit) : ℝ :=
  ‖TauCeti.W1p.gradient v‖

theorem h1SemiNorm_def (v : H1Unit) :
    h1SemiNorm v = ‖TauCeti.W1p.gradient v‖ := by rfl

/-- The squared energy norm `‖v‖_E² = ε₁ |v|₁² + ‖v‖²` on `H¹(0, 1)`. -/
def energyNormSq (ε₁ : ℝ) (v : H1Unit) : ℝ :=
  ε₁ * h1SemiNormSq v + l2NormSq v

theorem energyNormSq_def (ε₁ : ℝ) (v : H1Unit) :
    energyNormSq ε₁ v = ε₁ * h1SemiNormSq v + l2NormSq v := by rfl

/-- The energy norm `‖v‖_E = (ε₁ |v|₁² + ‖v‖²)^{1/2}` on `H¹(0, 1)`. -/
def energyNorm (ε₁ : ℝ) (v : H1Unit) : ℝ :=
  Real.sqrt (energyNormSq ε₁ v)

theorem energyNorm_def (ε₁ : ℝ) (v : H1Unit) :
    energyNorm ε₁ v = Real.sqrt (energyNormSq ε₁ v) := by rfl

@[simp]
theorem l2Norm_nonneg (v : H1Unit) : 0 ≤ l2Norm v := by
  rw [l2Norm_def]; exact norm_nonneg _

@[simp]
theorem h1SemiNorm_nonneg (v : H1Unit) : 0 ≤ h1SemiNorm v := by
  rw [h1SemiNorm_def]; exact norm_nonneg _

@[simp]
theorem l2NormSq_nonneg (v : H1Unit) : 0 ≤ l2NormSq v := by
  rw [l2NormSq_def]; exact sq_nonneg _

@[simp]
theorem h1SemiNormSq_nonneg (v : H1Unit) : 0 ≤ h1SemiNormSq v := by
  rw [h1SemiNormSq_def]; exact sq_nonneg _

theorem l2NormSq_eq_sq (v : H1Unit) : l2NormSq v = (l2Norm v) ^ 2 := by rfl

theorem h1SemiNormSq_eq_sq (v : H1Unit) : h1SemiNormSq v = (h1SemiNorm v) ^ 2 := by rfl

theorem energyNormSq_nonneg {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (v : H1Unit) :
    0 ≤ energyNormSq ε₁ v := by
  rw [energyNormSq_def]
  exact add_nonneg (mul_nonneg hε₁ (h1SemiNormSq_nonneg v)) (l2NormSq_nonneg v)

@[simp]
theorem energyNorm_nonneg (ε₁ : ℝ) (v : H1Unit) : 0 ≤ energyNorm ε₁ v := by
  rw [energyNorm_def]; exact Real.sqrt_nonneg _

theorem energyNorm_sq {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (v : H1Unit) :
    (energyNorm ε₁ v) ^ 2 = energyNormSq ε₁ v := by
  rw [energyNorm_def]; exact Real.sq_sqrt (energyNormSq_nonneg hε₁ v)

theorem l2Norm_le_energyNorm {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (v : H1Unit) :
    l2Norm v ≤ energyNorm ε₁ v := by
  rw [energyNorm_def, ← Real.sqrt_sq (l2Norm_nonneg v)]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hε₁ (h1SemiNormSq_nonneg v)))

theorem sqrt_eps1_mul_h1SemiNorm_le_energyNorm {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (v : H1Unit) :
    Real.sqrt ε₁ * h1SemiNorm v ≤ energyNorm ε₁ v := by
  have hnonneg : 0 ≤ Real.sqrt ε₁ * h1SemiNorm v :=
    mul_nonneg (Real.sqrt_nonneg ε₁) (h1SemiNorm_nonneg v)
  rw [energyNorm_def, ← Real.sqrt_sq hnonneg]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, Real.sq_sqrt hε₁, energyNormSq_def, h1SemiNormSq_eq_sq]
  exact le_add_of_nonneg_right (l2NormSq_nonneg v)

theorem energyNorm_le_add {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (v : H1Unit) :
    energyNorm ε₁ v ≤ Real.sqrt ε₁ * h1SemiNorm v + l2Norm v := by
  rw [energyNorm_def]
  have h1 : 0 ≤ Real.sqrt ε₁ * h1SemiNorm v :=
    mul_nonneg (Real.sqrt_nonneg ε₁) (h1SemiNorm_nonneg v)
  have h2 : 0 ≤ l2Norm v := l2Norm_nonneg v
  rw [← Real.sqrt_sq (add_nonneg h1 h2)]
  apply Real.sqrt_le_sqrt
  rw [energyNormSq_def, add_sq, mul_pow, Real.sq_sqrt hε₁, h1SemiNormSq_eq_sq, l2NormSq_eq_sq]
  linarith [mul_nonneg h1 h2]

theorem l2Norm_add_le (u v : H1Unit) : l2Norm (u + v) ≤ l2Norm u + l2Norm v := by
  rw [l2Norm_def, l2Norm_def, l2Norm_def, ← TauCeti.W1p.valueL_apply, map_add,
    TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  exact norm_add_le _ _

theorem h1SemiNorm_add_le (u v : H1Unit) : h1SemiNorm (u + v) ≤ h1SemiNorm u + h1SemiNorm v := by
  rw [h1SemiNorm_def, h1SemiNorm_def, h1SemiNorm_def, TauCeti.W1p.gradient_add]
  exact norm_add_le _ _

@[simp]
theorem l2Norm_neg (v : H1Unit) : l2Norm (-v) = l2Norm v := by
  rw [l2Norm_def, l2Norm_def, ← TauCeti.W1p.valueL_apply, map_neg, TauCeti.W1p.valueL_apply]
  exact norm_neg _

@[simp]
theorem h1SemiNorm_neg (v : H1Unit) : h1SemiNorm (-v) = h1SemiNorm v := by
  rw [h1SemiNorm_def, h1SemiNorm_def, TauCeti.W1p.gradient_neg]
  exact norm_neg _

@[simp]
theorem energyNorm_neg (ε₁ : ℝ) (v : H1Unit) : energyNorm ε₁ (-v) = energyNorm ε₁ v := by
  simp only [energyNorm_def, energyNormSq_def, h1SemiNormSq_eq_sq, l2NormSq_eq_sq,
    h1SemiNorm_neg, l2Norm_neg]

theorem energyNorm_add_le {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (u v : H1Unit) :
    energyNorm ε₁ (u + v) ≤ energyNorm ε₁ u + energyNorm ε₁ v := by
  have hsum_nonneg : 0 ≤ energyNorm ε₁ u + energyNorm ε₁ v :=
    add_nonneg (energyNorm_nonneg ε₁ u) (energyNorm_nonneg ε₁ v)
  rw [energyNorm_def, ← Real.sqrt_sq hsum_nonneg]
  apply Real.sqrt_le_sqrt
  have h1 : h1SemiNorm (u + v) ≤ h1SemiNorm u + h1SemiNorm v := h1SemiNorm_add_le u v
  have h2 : l2Norm (u + v) ≤ l2Norm u + l2Norm v := l2Norm_add_le u v
  have hcs :
      ε₁ * (h1SemiNorm u * h1SemiNorm v) + l2Norm u * l2Norm v ≤
        energyNorm ε₁ u * energyNorm ε₁ v := by
    have hnn : 0 ≤ energyNorm ε₁ u * energyNorm ε₁ v :=
      mul_nonneg (energyNorm_nonneg ε₁ u) (energyNorm_nonneg ε₁ v)
    have hsq :
        (ε₁ * (h1SemiNorm u * h1SemiNorm v) + l2Norm u * l2Norm v) ^ 2 ≤
          (energyNorm ε₁ u * energyNorm ε₁ v) ^ 2 := by
      rw [mul_pow, energyNorm_sq hε₁ u, energyNorm_sq hε₁ v,
        energyNormSq_def, energyNormSq_def, h1SemiNormSq_eq_sq, h1SemiNormSq_eq_sq,
        l2NormSq_eq_sq, l2NormSq_eq_sq]
      have hdiff :
          (ε₁ * h1SemiNorm u ^ 2 + l2Norm u ^ 2) * (ε₁ * h1SemiNorm v ^ 2 + l2Norm v ^ 2) -
            (ε₁ * (h1SemiNorm u * h1SemiNorm v) + l2Norm u * l2Norm v) ^ 2 =
          ε₁ * (h1SemiNorm u * l2Norm v - h1SemiNorm v * l2Norm u) ^ 2 := by ring
      linarith [mul_nonneg hε₁ (sq_nonneg (h1SemiNorm u * l2Norm v - h1SemiNorm v * l2Norm u))]
    nlinarith [sq_nonneg (energyNorm ε₁ u * energyNorm ε₁ v -
      (ε₁ * (h1SemiNorm u * h1SemiNorm v) + l2Norm u * l2Norm v))]
  have h1sq : (h1SemiNorm (u + v)) ^ 2 ≤ (h1SemiNorm u + h1SemiNorm v) ^ 2 :=
    pow_le_pow_left₀ (h1SemiNorm_nonneg _) h1 2
  have h2sq : (l2Norm (u + v)) ^ 2 ≤ (l2Norm u + l2Norm v) ^ 2 :=
    pow_le_pow_left₀ (l2Norm_nonneg _) h2 2
  rw [energyNormSq_def, h1SemiNormSq_eq_sq, l2NormSq_eq_sq, add_sq,
    energyNorm_sq hε₁ u, energyNorm_sq hε₁ v, energyNormSq_def, energyNormSq_def,
    h1SemiNormSq_eq_sq, h1SemiNormSq_eq_sq, l2NormSq_eq_sq, l2NormSq_eq_sq]
  nlinarith

theorem energyNorm_sub_le {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (u v : H1Unit) :
    energyNorm ε₁ (u - v) ≤ energyNorm ε₁ u + energyNorm ε₁ v := by
  simpa only [sub_eq_add_neg, energyNorm_neg] using energyNorm_add_le hε₁ u (-v)

theorem energyNorm_sub_le_add {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (u v w : H1Unit) :
    energyNorm ε₁ (u - w) ≤ energyNorm ε₁ (u - v) + energyNorm ε₁ (v - w) := by
  have h : u - w = (u - v) + (v - w) := by abel
  rw [h]
  exact energyNorm_add_le hε₁ (u - v) (v - w)

/-! ### Characteristic roots and layer parameters `μ₀, μ₁` -/

/-- The supremum norm `‖g‖_{L^∞(0,1)}` of a real function on `(0, 1)`. -/
def supNormOn (g : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |g x|) '' Ioo (0 : ℝ) 1)

theorem supNormOn_def (g : ℝ → ℝ) :
    supNormOn g = sSup ((fun x ↦ |g x|) '' Ioo (0 : ℝ) 1) := by rfl

/-- The negative root `g₀(x)` of the characteristic equation
`-ε₁ g² + ε₂ b(x) g + c(x) = 0`. -/
def charRoot0 (ε₁ ε₂ : ℝ) (b c : ℝ → ℝ) (x : ℝ) : ℝ :=
  (ε₂ * b x - Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x)) / (2 * ε₁)

theorem charRoot0_def (ε₁ ε₂ : ℝ) (b c : ℝ → ℝ) (x : ℝ) :
    charRoot0 ε₁ ε₂ b c x =
      (ε₂ * b x - Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x)) / (2 * ε₁) := by rfl

/-- The positive root `g₁(x)` of the characteristic equation
`-ε₁ g² + ε₂ b(x) g + c(x) = 0`. -/
def charRoot1 (ε₁ ε₂ : ℝ) (b c : ℝ → ℝ) (x : ℝ) : ℝ :=
  (ε₂ * b x + Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x)) / (2 * ε₁)

theorem charRoot1_def (ε₁ ε₂ : ℝ) (b c : ℝ → ℝ) (x : ℝ) :
    charRoot1 ε₁ ε₂ b c x =
      (ε₂ * b x + Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x)) / (2 * ε₁) := by rfl

/-- The left-layer decay parameter `μ₀ = -max_{0 ≤ x ≤ 1} g₀(x)`. -/
def mu0 (ε₁ ε₂ : ℝ) (b c : ℝ → ℝ) : ℝ :=
  -sSup (charRoot0 ε₁ ε₂ b c '' Icc (0 : ℝ) 1)

theorem mu0_def (ε₁ ε₂ : ℝ) (b c : ℝ → ℝ) :
    mu0 ε₁ ε₂ b c = -sSup (charRoot0 ε₁ ε₂ b c '' Icc (0 : ℝ) 1) := by rfl

/-- The right-layer decay parameter `μ₁ = min_{0 ≤ x ≤ 1} g₁(x)`. -/
def mu1 (ε₁ ε₂ : ℝ) (b c : ℝ → ℝ) : ℝ :=
  sInf (charRoot1 ε₁ ε₂ b c '' Icc (0 : ℝ) 1)

theorem mu1_def (ε₁ ε₂ : ℝ) (b c : ℝ → ℝ) :
    mu1 ε₁ ε₂ b c = sInf (charRoot1 ε₁ ε₂ b c '' Icc (0 : ℝ) 1) := by rfl

/-! ### Bilinear form, weak formulation, classical BVP, and FEM -/

/-- The bilinear form `a(u, v) = ε₁(u', v') + ε₂(b u', v) + (c u, v)` on `H¹(0, 1)`. -/
def bilinearFormRaw (ε₁ ε₂ : ℝ) (b c : ℝ → ℝ) (u v : H1Unit) : ℝ :=
  ε₁ * (∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient u x * TauCeti.W1p.gradient v x) +
    ε₂ * (∫ x in (0 : ℝ)..1, b x * TauCeti.W1p.gradient u x * TauCeti.W1p.value v x) +
    ∫ x in (0 : ℝ)..1, c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x

theorem bilinearFormRaw_def (ε₁ ε₂ : ℝ) (b c : ℝ → ℝ) (u v : H1Unit) :
    bilinearFormRaw ε₁ ε₂ b c u v =
      ε₁ * (∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient u x * TauCeti.W1p.gradient v x) +
        ε₂ * (∫ x in (0 : ℝ)..1, b x * TauCeti.W1p.gradient u x * TauCeti.W1p.value v x) +
        ∫ x in (0 : ℝ)..1, c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x := by rfl

/-- Weak solution predicate on `H¹₀(0, 1)`: `a(u, v) = (f, v)` for all `v ∈ H¹₀(0, 1)`. -/
def IsWeakSolution (ε₁ ε₂ : ℝ) (b c f : ℝ → ℝ) (u : H10Unit) : Prop :=
  ∀ v : H10Unit,
    bilinearFormRaw ε₁ ε₂ b c (u : H1Unit) (v : H1Unit) =
      ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.value (v : H1Unit) x

theorem isWeakSolution_iff (ε₁ ε₂ : ℝ) (b c f : ℝ → ℝ) (u : H10Unit) :
    IsWeakSolution ε₁ ε₂ b c f u ↔
      ∀ v : H10Unit,
        bilinearFormRaw ε₁ ε₂ b c (u : H1Unit) (v : H1Unit) =
          ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.value (v : H1Unit) x := by rfl

/-- Classical `C²([0, 1])` solution predicate for
`-ε₁ u'' + ε₂ b(x) u' + c(x) u = f(x)` on `(0, 1)` with `u(0) = u(1) = 0`. -/
def IsClassicalSolution (ε₁ ε₂ : ℝ) (b c f u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
    ∀ x ∈ Ioo (0 : ℝ) 1,
      -ε₁ * deriv (deriv u) x + ε₂ * b x * deriv u x + c x * u x = f x

theorem isClassicalSolution_iff (ε₁ ε₂ : ℝ) (b c f u : ℝ → ℝ) :
    IsClassicalSolution ε₁ ε₂ b c f u ↔
      ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
        ∀ x ∈ Ioo (0 : ℝ) 1,
          -ε₁ * deriv (deriv u) x + ε₂ * b x * deriv u x + c x * u x = f x := by rfl

/-- Galerkin finite element solution predicate on a subspace `VN ≤ H¹₀(0, 1)`:
`u^N ∈ VN` and `a(u^N, v^N) = (f, v^N)` for all `v^N ∈ VN`. -/
def IsFESolution (ε₁ ε₂ : ℝ) (b c f : ℝ → ℝ) (VN : Submodule ℝ H10Unit) (uN : H10Unit) : Prop :=
  uN ∈ VN ∧ ∀ vN ∈ VN,
    bilinearFormRaw ε₁ ε₂ b c (uN : H1Unit) (vN : H1Unit) =
      ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.value (vN : H1Unit) x

theorem isFESolution_iff (ε₁ ε₂ : ℝ) (b c f : ℝ → ℝ) (VN : Submodule ℝ H10Unit) (uN : H10Unit) :
    IsFESolution ε₁ ε₂ b c f VN uN ↔
      uN ∈ VN ∧ ∀ vN ∈ VN,
        bilinearFormRaw ε₁ ε₂ b c (uN : H1Unit) (vN : H1Unit) =
          ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.value (vN : H1Unit) x := by rfl

/-! ### Bakhvalov-type mesh -/

/-- Transition-point width `σ(τ, p, μ) = (τ / (p μ)) ln μ`. -/
def sigma (τ p μ : ℝ) : ℝ :=
  (τ / (p * μ)) * Real.log μ

theorem sigma_def (τ p μ : ℝ) :
    sigma τ p μ = (τ / (p * μ)) * Real.log μ := by rfl

/-- Left-layer Bakhvalov mesh generating function `φ₀(t) = -ln(1 - 4(1 - μ₀⁻¹) t)`. -/
def meshGenPhi0 (μ₀ t : ℝ) : ℝ :=
  -Real.log (1 - 4 * (1 - μ₀⁻¹) * t)

theorem meshGenPhi0_def (μ₀ t : ℝ) :
    meshGenPhi0 μ₀ t = -Real.log (1 - 4 * (1 - μ₀⁻¹) * t) := by rfl

/-- Right-layer Bakhvalov mesh generating function `φ₁(t) = -ln(1 - 4(1 - μ₁⁻¹)(1 - t))`. -/
def meshGenPhi1 (μ₁ t : ℝ) : ℝ :=
  -Real.log (1 - 4 * (1 - μ₁⁻¹) * (1 - t))

theorem meshGenPhi1_def (μ₁ t : ℝ) :
    meshGenPhi1 μ₁ t = -Real.log (1 - 4 * (1 - μ₁⁻¹) * (1 - t)) := by rfl

/-- The `i`-th node `x_i` of the Bakhvalov-type mesh on `[0, 1]` with `N` subintervals. -/
def bakhvalovNode (τ p μ₀ μ₁ : ℝ) (N i : ℕ) : ℝ :=
  if i ≤ N / 4 then
    (τ / (p * μ₀)) * meshGenPhi0 μ₀ ((i : ℝ) / (N : ℝ))
  else if i ≤ 3 * N / 4 then
    sigma τ p μ₀ + 2 * ((i : ℝ) / (N : ℝ) - 1 / 4) * (1 - sigma τ p μ₀ - sigma τ p μ₁)
  else
    1 - (τ / (p * μ₁)) * meshGenPhi1 μ₁ ((i : ℝ) / (N : ℝ))

theorem bakhvalovNode_def (τ p μ₀ μ₁ : ℝ) (N i : ℕ) :
    bakhvalovNode τ p μ₀ μ₁ N i =
      if i ≤ N / 4 then
        (τ / (p * μ₀)) * meshGenPhi0 μ₀ ((i : ℝ) / (N : ℝ))
      else if i ≤ 3 * N / 4 then
        sigma τ p μ₀ +
          2 * ((i : ℝ) / (N : ℝ) - 1 / 4) * (1 - sigma τ p μ₀ - sigma τ p μ₁)
      else
        1 - (τ / (p * μ₁)) * meshGenPhi1 μ₁ ((i : ℝ) / (N : ℝ)) := by rfl

/-- The `i`-th mesh step size `h_i = x_{i+1} - x_i` of the Bakhvalov-type mesh. -/
def meshSize (τ p μ₀ μ₁ : ℝ) (N i : ℕ) : ℝ :=
  bakhvalovNode τ p μ₀ μ₁ N (i + 1) - bakhvalovNode τ p μ₀ μ₁ N i

theorem meshSize_def (τ p μ₀ μ₁ : ℝ) (N i : ℕ) :
    meshSize τ p μ₀ μ₁ N i =
      bakhvalovNode τ p μ₀ μ₁ N (i + 1) - bakhvalovNode τ p μ₀ μ₁ N i := by rfl

/-- The Bakhvalov-type mesh nodes indexed by `Fin (N + 1)`. -/
def bakhvalovFin (τ p μ₀ μ₁ : ℝ) (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  bakhvalovNode τ p μ₀ μ₁ N i.1

@[simp]
theorem bakhvalovFin_apply (τ p μ₀ μ₁ : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    bakhvalovFin τ p μ₀ μ₁ N i = bakhvalovNode τ p μ₀ μ₁ N i.1 := by rfl

/-! ### Piecewise linear hat basis functions, Lagrange and modified interpolants -/

/-- The piecewise linear hat basis function `θ_i` associated with node `x_i` of a 1D mesh
`x : Fin (N + 1) → ℝ`. On `[x_0, x_N]`, `θ_i` is affine on each subinterval `[x_k, x_{k+1}]`,
satisfies `θ_i(x_j) = δ_{ij}`, and vanishes outside `[x_{i-1}, x_{i+1}]`. The boundary hats
`θ_0` and `θ_N` are extended continuously by `1` to `(-∞, x_0]` and `[x_N, ∞)`. -/
def hatFun {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (t : ℝ) : ℝ :=
  if t < x i then
    if hi : 0 < i.1 then
      if x ⟨i.1 - 1, by omega⟩ ≤ t then
        (t - x ⟨i.1 - 1, by omega⟩) / (x i - x ⟨i.1 - 1, by omega⟩)
      else 0
    else 1
  else
    if hi : i.1 < N then
      if t ≤ x ⟨i.1 + 1, by omega⟩ then
        (x ⟨i.1 + 1, by omega⟩ - t) / (x ⟨i.1 + 1, by omega⟩ - x i)
      else 0
    else 1

theorem hatFun_def {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (t : ℝ) :
    hatFun x i t =
      if t < x i then
        if hi : 0 < i.1 then
          if x ⟨i.1 - 1, by omega⟩ ≤ t then
            (t - x ⟨i.1 - 1, by omega⟩) / (x i - x ⟨i.1 - 1, by omega⟩)
          else 0
        else 1
      else
        if hi : i.1 < N then
          if t ≤ x ⟨i.1 + 1, by omega⟩ then
            (x ⟨i.1 + 1, by omega⟩ - t) / (x ⟨i.1 + 1, by omega⟩ - x i)
          else 0
        else 1 := by rfl

theorem hatFun_self {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (i : Fin (N + 1)) :
    hatFun x i (x i) = 1 := by
  rw [hatFun_def, ite_eq_right (lt_irrefl _)]
  by_cases hi : i.1 < N
  · rw [dite_eq_left hi]
    have hlt : x i < x ⟨i.1 + 1, by omega⟩ := hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
    rw [ite_eq_left (le_of_lt hlt)]
    exact div_self (sub_ne_zero.mpr (ne_of_gt hlt))
  · rw [dite_eq_right hi]

theorem hatFun_ne_node {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {i j : Fin (N + 1)} (hij : i ≠ j) :
    hatFun x i (x j) = 0 := by
  rw [hatFun_def]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hxj : ¬ x j < x i := not_lt.mpr (le_of_lt (hx (Fin.mk_lt_mk.mpr hlt)))
    rw [ite_eq_right hxj]
    have hiN : i.1 < N := by omega
    rw [dite_eq_left hiN]
    by_cases hsucc : i.1 + 1 = j.1
    · have heq : (⟨i.1 + 1, by omega⟩ : Fin (N + 1)) = j := Fin.ext hsucc
      rw [heq, ite_eq_left le_rfl, sub_self, zero_div]
    · have hgt1 : (⟨i.1 + 1, by omega⟩ : Fin (N + 1)) < j := Fin.mk_lt_mk.mpr (by omega)
      rw [ite_eq_right (not_le.mpr (hx hgt1))]
  · have hxj : x j < x i := hx (Fin.mk_lt_mk.mpr hgt)
    rw [ite_eq_left hxj]
    have hi0 : 0 < i.1 := by omega
    rw [dite_eq_left hi0]
    by_cases hpred : i.1 - 1 = j.1
    · have heq : (⟨i.1 - 1, by omega⟩ : Fin (N + 1)) = j := Fin.ext hpred
      rw [heq, ite_eq_left le_rfl, sub_self, zero_div]
    · have hlt1 : j < (⟨i.1 - 1, by omega⟩ : Fin (N + 1)) := Fin.mk_lt_mk.mpr (by omega)
      rw [ite_eq_right (not_le.mpr (hx hlt1))]

theorem hatFun_node {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (i j : Fin (N + 1)) :
    hatFun x i (x j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; rw [ite_eq_left rfl]; exact hatFun_self hx i
  · rw [ite_eq_right h]; exact hatFun_ne_node hx h

theorem hatFun_nonneg {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (i : Fin (N + 1)) (t : ℝ) :
    0 ≤ hatFun x i t := by
  rw [hatFun_def]
  by_cases hlt : t < x i
  · rw [ite_eq_left hlt]
    by_cases hi : 0 < i.1
    · rw [dite_eq_left hi]
      by_cases hle : x ⟨i.1 - 1, by omega⟩ ≤ t
      · rw [ite_eq_left hle]
        exact div_nonneg (sub_nonneg.mpr hle)
          (sub_nonneg.mpr (le_of_lt (hx (Fin.mk_lt_mk.mpr (by omega)))))
      · rw [ite_eq_right hle]
    · rw [dite_eq_right hi]; norm_num
  · rw [ite_eq_right hlt]
    by_cases hiN : i.1 < N
    · rw [dite_eq_left hiN]
      by_cases hleR : t ≤ x ⟨i.1 + 1, by omega⟩
      · rw [ite_eq_left hleR]
        exact div_nonneg (sub_nonneg.mpr hleR)
          (sub_nonneg.mpr (le_of_lt (hx (Fin.mk_lt_mk.mpr (by omega)))))
      · rw [ite_eq_right hleR]
    · rw [dite_eq_right hiN]; norm_num

theorem hatFun_le_one {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (i : Fin (N + 1)) (t : ℝ) :
    hatFun x i t ≤ 1 := by
  rw [hatFun_def]
  by_cases hlt : t < x i
  · rw [ite_eq_left hlt]
    by_cases hi : 0 < i.1
    · rw [dite_eq_left hi]
      by_cases hle : x ⟨i.1 - 1, by omega⟩ ≤ t
      · rw [ite_eq_left hle]
        have hpos : 0 < x i - x ⟨i.1 - 1, by omega⟩ :=
          sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega)))
        rw [div_le_one hpos]
        linarith
      · rw [ite_eq_right hle]; norm_num
    · rw [dite_eq_right hi]
  · rw [ite_eq_right hlt]
    by_cases hiN : i.1 < N
    · rw [dite_eq_left hiN]
      by_cases hleR : t ≤ x ⟨i.1 + 1, by omega⟩
      · rw [ite_eq_left hleR]
        have hpos : 0 < x ⟨i.1 + 1, by omega⟩ - x i :=
          sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega)))
        rw [div_le_one hpos]
        linarith
      · rw [ite_eq_right hleR]; norm_num
    · rw [dite_eq_right hiN]

/-- The piecewise linear Lagrange interpolant `v^I(t) = ∑_{i=0}^N v(x_i) θ_i(t)`. -/
def lagrangeInterp {N : ℕ} (x : Fin (N + 1) → ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin (N + 1), v (x i) * hatFun x i t

theorem lagrangeInterp_def {N : ℕ} (x : Fin (N + 1) → ℝ) (v : ℝ → ℝ) (t : ℝ) :
    lagrangeInterp x v t = ∑ i : Fin (N + 1), v (x i) * hatFun x i t := by rfl

theorem lagrangeInterp_node {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (v : ℝ → ℝ) (j : Fin (N + 1)) :
    lagrangeInterp x v (x j) = v (x j) := by
  rw [lagrangeInterp_def]
  simp [hatFun_node hx]

theorem lagrangeInterp_add {N : ℕ} (x : Fin (N + 1) → ℝ) (u v : ℝ → ℝ) (t : ℝ) :
    lagrangeInterp x (fun s ↦ u s + v s) t =
      lagrangeInterp x u t + lagrangeInterp x v t := by
  simp only [lagrangeInterp_def, add_mul, Finset.sum_add_distrib]

theorem lagrangeInterp_sub {N : ℕ} (x : Fin (N + 1) → ℝ) (u v : ℝ → ℝ) (t : ℝ) :
    lagrangeInterp x (fun s ↦ u s - v s) t =
      lagrangeInterp x u t - lagrangeInterp x v t := by
  simp only [lagrangeInterp_def, sub_mul, Finset.sum_sub_distrib]

theorem lagrangeInterp_smul {N : ℕ} (x : Fin (N + 1) → ℝ) (a : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    lagrangeInterp x (fun s ↦ a * v s) t = a * lagrangeInterp x v t := by
  simp only [lagrangeInterp_def, mul_assoc, Finset.mul_sum]

/-- The single-node transition projection `(P E₁)(t) = E₁(x_{3N/4+1}) θ_{3N/4+1}(t)`
for `N ≥ 8` (where `3N/4 + 1 ≤ N`). -/
def projE1 {N : ℕ} (hN : 3 * N / 4 + 1 ≤ N) (x : Fin (N + 1) → ℝ)
    (E₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  E₁ (x ⟨3 * N / 4 + 1, Nat.lt_succ_of_le hN⟩) *
    hatFun x ⟨3 * N / 4 + 1, Nat.lt_succ_of_le hN⟩ t

theorem projE1_def {N : ℕ} (hN : 3 * N / 4 + 1 ≤ N) (x : Fin (N + 1) → ℝ)
    (E₁ : ℝ → ℝ) (t : ℝ) :
    projE1 hN x E₁ t =
      E₁ (x ⟨3 * N / 4 + 1, Nat.lt_succ_of_le hN⟩) *
        hatFun x ⟨3 * N / 4 + 1, Nat.lt_succ_of_le hN⟩ t := by rfl

/-- The modified interpolant `π E₁ = E₁^I - P E₁`, omitting the transition-layer node
`3N/4 + 1` from the Lagrange interpolant of the right-layer component `E₁`. -/
def piE1 {N : ℕ} (hN : 3 * N / 4 + 1 ≤ N) (x : Fin (N + 1) → ℝ)
    (E₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  lagrangeInterp x E₁ t - projE1 hN x E₁ t

theorem piE1_def {N : ℕ} (hN : 3 * N / 4 + 1 ≤ N) (x : Fin (N + 1) → ℝ)
    (E₁ : ℝ → ℝ) (t : ℝ) :
    piE1 hN x E₁ t = lagrangeInterp x E₁ t - projE1 hN x E₁ t := by rfl

/-- The modified interpolant `Π u = S^I + E₀^I + π E₁` associated with a decomposition
`u = S + E₀ + E₁`. -/
def piU {N : ℕ} (hN : 3 * N / 4 + 1 ≤ N) (x : Fin (N + 1) → ℝ)
    (S E₀ E₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  lagrangeInterp x S t + lagrangeInterp x E₀ t + piE1 hN x E₁ t

theorem piU_def {N : ℕ} (hN : 3 * N / 4 + 1 ≤ N) (x : Fin (N + 1) → ℝ)
    (S E₀ E₁ : ℝ → ℝ) (t : ℝ) :
    piU hN x S E₀ E₁ t =
      lagrangeInterp x S t + lagrangeInterp x E₀ t + piE1 hN x E₁ t := by rfl

/-- Identity `Π u = u^I - P E₁` (Eq. (19)). -/
theorem piU_eq_lagrangeInterp_sub_projE1 {N : ℕ} (hN : 3 * N / 4 + 1 ≤ N)
    (x : Fin (N + 1) → ℝ) {u S E₀ E₁ : ℝ → ℝ}
    (hdecomp : ∀ t, u t = S t + E₀ t + E₁ t) (t : ℝ) :
    piU hN x S E₀ E₁ t = lagrangeInterp x u t - projE1 hN x E₁ t := by
  have hu : lagrangeInterp x u t =
      lagrangeInterp x S t + lagrangeInterp x E₀ t + lagrangeInterp x E₁ t := by
    simp only [lagrangeInterp_def, hdecomp, add_mul, Finset.sum_add_distrib]
  rw [piU_def, piE1_def, hu]
  ring

/-- Sum representation `π E₁ = ∑_{i ≠ 3N/4+1} E₁(x_i) θ_i` (Eq. (17)). -/
theorem piE1_eq_sum_erase {N : ℕ} (hN : 3 * N / 4 + 1 ≤ N)
    (x : Fin (N + 1) → ℝ) (E₁ : ℝ → ℝ) (t : ℝ) :
    piE1 hN x E₁ t =
      ∑ i ∈ Finset.univ.erase ⟨3 * N / 4 + 1, Nat.lt_succ_of_le hN⟩,
        E₁ (x i) * hatFun x i t := by
  rw [piE1_def, lagrangeInterp_def, projE1_def]
  have hmem : (⟨3 * N / 4 + 1, Nat.lt_succ_of_le hN⟩ : Fin (N + 1)) ∈ Finset.univ :=
    Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ hmem]
  ring

/-- Outside `(x_{3N/4}, x_{3N/4+2})`, the projection `P E₁` vanishes and `π E₁ = E₁^I`
(Eq. (20)). -/
theorem piE1_eq_lagrangeInterp_of_outer {N : ℕ} (hN : 3 * N / 4 + 2 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (E₁ : ℝ → ℝ) {t : ℝ}
    (ht : t ≤ x ⟨3 * N / 4, by omega⟩ ∨ x ⟨3 * N / 4 + 2, by omega⟩ ≤ t) :
    piE1 (by omega) x E₁ t = lagrangeInterp x E₁ t := by
  rw [piE1_def, projE1_def]
  suffices hzero : hatFun x ⟨3 * N / 4 + 1, by omega⟩ t = 0 by
    rw [hzero, mul_zero, sub_zero]
  rw [hatFun_def]
  rcases ht with hle | hge
  · have hlt1 : x ⟨3 * N / 4, by omega⟩ < x ⟨3 * N / 4 + 1, by omega⟩ :=
      hx (Fin.mk_lt_mk.mpr (by omega))
    have hpos0 : 0 < (⟨3 * N / 4 + 1, by omega⟩ : Fin (N + 1)).1 := Nat.succ_pos _
    rw [ite_eq_left (lt_of_le_of_lt hle hlt1), dite_eq_left hpos0]
    have hidx : (⟨(⟨3 * N / 4 + 1, by omega⟩ : Fin (N + 1)).1 - 1, by omega⟩ : Fin (N + 1)) =
        ⟨3 * N / 4, by omega⟩ := Fin.ext (Nat.add_sub_cancel _ 1)
    rw [hidx]
    by_cases hge' : x ⟨3 * N / 4, by omega⟩ ≤ t
    · rw [ite_eq_left hge', le_antisymm hle hge', sub_self, zero_div]
    · rw [ite_eq_right hge']
  · have hlt2 : x ⟨3 * N / 4 + 1, by omega⟩ < x ⟨3 * N / 4 + 2, by omega⟩ :=
      hx (Fin.mk_lt_mk.mpr (by omega))
    have hltN : (⟨3 * N / 4 + 1, by omega⟩ : Fin (N + 1)).1 < N := by
      change 3 * N / 4 + 1 < N; omega
    rw [ite_eq_right (not_lt.mpr (le_trans (le_of_lt hlt2) hge)), dite_eq_left hltN]
    have hidx : (⟨(⟨3 * N / 4 + 1, by omega⟩ : Fin (N + 1)).1 + 1, by omega⟩ : Fin (N + 1)) =
        ⟨3 * N / 4 + 2, by omega⟩ := Fin.ext rfl
    rw [hidx]
    by_cases hle' : t ≤ x ⟨3 * N / 4 + 2, by omega⟩
    · rw [ite_eq_left hle', le_antisymm hle' hge, sub_self, zero_div]
    · rw [ite_eq_right hle']

end Papers.arxiv_2011_05631
