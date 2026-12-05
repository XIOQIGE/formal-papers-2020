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

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Dynamics.AubryMather.Torus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Shared Definitions for Non-Isothermal Fluid Models

Canonical space-time differential operators, periodic torus regularity predicates, thermodynamic
state functionals, and PDE systems (ideal gas, porous media, and generalized porous media) for
the formalization of `arXiv:2011.07192`.

## Main declarations

- `Papers.arxiv_2011_07192.timeDeriv`, `spaceGrad`, `spaceLaplacian`, `spaceDiv`: canonical
  Eulerian differential operators on `ℝ × EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2011_07192.IsSmoothPeriodicField`: smoothness on `[0, T) × ℝⁿ` together with
  `ℤⁿ`-lattice periodicity (descending to `UnitAddTorus (Fin n)`).
- `Papers.arxiv_2011_07192.IsIdealGasPDE`, `IsPorousMediaPDE`, `IsGenPorousMediaPDE`: the three
  coupled non-isothermal fluid systems.
- `Papers.arxiv_2011_07192.idealGasFreeEnergy`, `porousMediaFreeEnergy`,
  `genPorousMediaFreeEnergy`: the three Helmholtz free energies.

## Source correspondence

- Free energies and thermodynamic definitions (`main.tex:163-188`, `349`, `406`, `459`)
- Ideal gas, porous media, and generalized porous media PDEs (`\eqref{idmodel}`,
  `\eqref{nonisopm}`, `\eqref{gennonisopm}`, `main.tex:391-502`)
- Smooth periodic torus solutions on `[0, T) × 𝕋ⁿ` (`main.tex:531-547`, `745-769`)

## Formalization Notes

None in this definitions module.
-/

public section

namespace Papers.arxiv_2011_07192

open InnerProductSpace Laplacian Set
open scoped ContDiff Gradient InnerProductSpace

/-- Time derivative `∂ₜ f` within a time set `I ⊆ ℝ` on `ℝ × EuclideanSpace ℝ (Fin n)`. -/
noncomputable def timeDeriv {n : ℕ} (I : Set ℝ)
    (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  derivWithin (fun s ↦ f (s, x)) I t

lemma timeDeriv_def {n : ℕ} (I : Set ℝ) (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    timeDeriv I f = fun t x ↦ derivWithin (fun s ↦ f (s, x)) I t := by
  rfl

@[simp]
lemma timeDeriv_apply {n : ℕ} (I : Set ℝ) (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    timeDeriv I f t x = derivWithin (fun s ↦ f (s, x)) I t := by
  rfl

/-- Spatial gradient `∇ₓ f` on `ℝ × EuclideanSpace ℝ (Fin n)`. -/
noncomputable def spaceGrad {n : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∇ (fun y ↦ f (t, y)) x

lemma spaceGrad_def {n : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    spaceGrad f = fun t x ↦ ∇ (fun y ↦ f (t, y)) x := by
  rfl

@[simp]
lemma spaceGrad_apply {n : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spaceGrad f t x = ∇ (fun y ↦ f (t, y)) x := by
  rfl

/-- Spatial Laplacian `Δₓ f` on `ℝ × EuclideanSpace ℝ (Fin n)`. -/
noncomputable def spaceLaplacian {n : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Δ (fun y ↦ f (t, y)) x

lemma spaceLaplacian_def {n : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    spaceLaplacian f = fun t x ↦ Δ (fun y ↦ f (t, y)) x := by
  rfl

@[simp]
lemma spaceLaplacian_apply {n : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spaceLaplacian f t x = Δ (fun y ↦ f (t, y)) x := by
  rfl

/-- Spatial divergence `∇ₓ · u` on `ℝ × EuclideanSpace ℝ (Fin n)`. -/
noncomputable def spaceDiv {n : ℕ}
    (u : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.PDE.pointwiseDiv (fun y ↦ u (t, y)) x

lemma spaceDiv_def {n : ℕ}
    (u : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    spaceDiv u = fun t x ↦ TauCeti.PDE.pointwiseDiv (fun y ↦ u (t, y)) x := by
  rfl

@[simp]
lemma spaceDiv_apply {n : ℕ}
    (u : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spaceDiv u t x = TauCeti.PDE.pointwiseDiv (fun y ↦ u (t, y)) x := by
  rfl

/-- A scalar field `f` is smooth and lattice-periodic (hence defines a smooth map on the torus
`UnitAddTorus (Fin n)`) over the time interval `[0, T)`. -/
def IsSmoothPeriodicField (n : ℕ) (T : ℝ)
    (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ico 0 T ×ˢ univ) ∧
    ∀ t ∈ Ico 0 T, Dynamics.IsLatticePeriodic (fun x ↦ f (t, x))

lemma isSmoothPeriodicField_def (n : ℕ) (T : ℝ)
    (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSmoothPeriodicField n T f =
      (ContDiffOn ℝ ∞ f (Ico 0 T ×ˢ univ) ∧
        ∀ t ∈ Ico 0 T, Dynamics.IsLatticePeriodic (fun x ↦ f (t, x))) := by
  rfl

@[simp]
lemma isSmoothPeriodicField_iff {n : ℕ} {T : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} :
    IsSmoothPeriodicField n T f ↔
      ContDiffOn ℝ ∞ f (Ico 0 T ×ˢ univ) ∧
        ∀ t ∈ Ico 0 T, Dynamics.IsLatticePeriodic (fun x ↦ f (t, x)) := by
  rfl

/-- Torus descent of a smooth periodic scalar field at time `t` onto `UnitAddTorus (Fin n)`. -/
noncomputable def torusSlice {n : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) : UnitAddTorus (Fin n) → ℝ :=
  Dynamics.descendLatticePeriodic (fun x ↦ f (t, x))

lemma torusSlice_def {n : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    torusSlice f t = Dynamics.descendLatticePeriodic (fun x ↦ f (t, x)) := by
  rfl

@[simp]
lemma torusSlice_apply {n : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (z : UnitAddTorus (Fin n)) :
    torusSlice f t z = f (t, Dynamics.torusToFundamental z) := by
  rfl

/-- Evaluating the torus descent at the quotient projection of `x` recovers `f (t, x)`. -/
theorem IsSmoothPeriodicField.torusSlice_toUnitAddTorus {n : ℕ} {T : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsSmoothPeriodicField n T f)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : EuclideanSpace ℝ (Fin n)) :
    torusSlice f t (Dynamics.toUnitAddTorus x) = f (t, x) :=
  (hf.2 t ht).descendLatticePeriodic_toUnitAddTorus x

/-- A smooth periodic field is jointly continuous on `[0, T) × ℝⁿ`. -/
theorem IsSmoothPeriodicField.continuousOn {n : ℕ} {T : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsSmoothPeriodicField n T f) :
    ContinuousOn f (Ico 0 T ×ˢ univ) :=
  hf.1.continuousOn

/-- At each time `t ∈ [0, T)`, the spatial slice `x ↦ f (t, x)` is smooth on `ℝⁿ`. -/
theorem IsSmoothPeriodicField.contDiff_space {n : ℕ} {T : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsSmoothPeriodicField n T f)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ ∞ (fun x ↦ f (t, x)) := by
  rw [← contDiffOn_univ]
  exact hf.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ ↦ ⟨ht, trivial⟩

/-- At each time `t ∈ [0, T)`, the spatial slice `x ↦ f (t, x)` is continuous on `ℝⁿ`. -/
theorem IsSmoothPeriodicField.continuous_space {n : ℕ} {T : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsSmoothPeriodicField n T f)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    Continuous (fun x ↦ f (t, x)) :=
  (hf.contDiff_space ht).continuous

/-- At each spatial point `x ∈ ℝⁿ`, the time slice `t ↦ f (t, x)` is smooth on `[0, T)`. -/
theorem IsSmoothPeriodicField.contDiffOn_time {n : ℕ} {T : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsSmoothPeriodicField n T f)
    (x : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ ∞ (fun t ↦ f (t, x)) (Ico 0 T) :=
  hf.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ ht ↦ ⟨ht, trivial⟩

/-- At each spatial point `x ∈ ℝⁿ`, the time slice `t ↦ f (t, x)` is continuous on `[0, T)`. -/
theorem IsSmoothPeriodicField.continuousOn_time {n : ℕ} {T : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsSmoothPeriodicField n T f)
    (x : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun t ↦ f (t, x)) (Ico 0 T) :=
  (hf.contDiffOn_time x).continuousOn

/-- At each `t ∈ [0, T)` and `x ∈ ℝⁿ`, `t ↦ f (t, x)` has derivative within `[0, T)` equal to
`timeDeriv (Ico 0 T) f t x`. -/
theorem IsSmoothPeriodicField.hasDerivWithinAt_time {n : ℕ} {T : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsSmoothPeriodicField n T f)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivWithinAt (fun s ↦ f (s, x)) (timeDeriv (Ico 0 T) f t x) (Ico 0 T) t :=
  ((hf.contDiffOn_time x).differentiableOn (by simp) t ht).hasDerivWithinAt

/-- At each `t ∈ [0, T)`, the descended torus slice `torusSlice f t` is continuous on `𝕋ⁿ`. -/
theorem IsSmoothPeriodicField.continuous_torusSlice {n : ℕ} {T : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsSmoothPeriodicField n T f)
    {t : ℝ} (ht : t ∈ Ico 0 T) : Continuous (torusSlice f t) :=
  (hf.2 t ht).continuous_descendLatticePeriodic (hf.continuous_space ht)

/-- Specific entropy `η(ρ, θ) = -∂_θ Ψ(ρ, θ)`. -/
noncomputable def specificEntropy (Ψ : ℝ → ℝ → ℝ) (ρ θ : ℝ) : ℝ :=
  -deriv (fun ϑ ↦ Ψ ρ ϑ) θ

lemma specificEntropy_def (Ψ : ℝ → ℝ → ℝ) :
    specificEntropy Ψ = fun ρ θ ↦ -deriv (fun ϑ ↦ Ψ ρ ϑ) θ := by
  rfl

@[simp]
lemma specificEntropy_apply (Ψ : ℝ → ℝ → ℝ) (ρ θ : ℝ) :
    specificEntropy Ψ ρ θ = -deriv (fun ϑ ↦ Ψ ρ ϑ) θ := by
  rfl

/-- Specific internal energy `e(ρ, θ) = Ψ(ρ, θ) + η(ρ, θ) θ = Ψ(ρ, θ) - θ ∂_θ Ψ(ρ, θ)`. -/
noncomputable def internalEnergy (Ψ : ℝ → ℝ → ℝ) (ρ θ : ℝ) : ℝ :=
  Ψ ρ θ + specificEntropy Ψ ρ θ * θ

lemma internalEnergy_def (Ψ : ℝ → ℝ → ℝ) :
    internalEnergy Ψ = fun ρ θ ↦ Ψ ρ θ + specificEntropy Ψ ρ θ * θ := by
  rfl

@[simp]
lemma internalEnergy_apply (Ψ : ℝ → ℝ → ℝ) (ρ θ : ℝ) :
    internalEnergy Ψ ρ θ = Ψ ρ θ + specificEntropy Ψ ρ θ * θ := by
  rfl

/-- Thermodynamic pressure `p(ρ, θ) = ρ ∂_ρ Ψ(ρ, θ) - Ψ(ρ, θ)`. -/
noncomputable def thermoPressure (Ψ : ℝ → ℝ → ℝ) (ρ θ : ℝ) : ℝ :=
  ρ * deriv (fun r ↦ Ψ r θ) ρ - Ψ ρ θ

lemma thermoPressure_def (Ψ : ℝ → ℝ → ℝ) :
    thermoPressure Ψ = fun ρ θ ↦ ρ * deriv (fun r ↦ Ψ r θ) ρ - Ψ ρ θ := by
  rfl

@[simp]
lemma thermoPressure_apply (Ψ : ℝ → ℝ → ℝ) (ρ θ : ℝ) :
    thermoPressure Ψ ρ θ = ρ * deriv (fun r ↦ Ψ r θ) ρ - Ψ ρ θ := by
  rfl

/-- Helmholtz free energy for the ideal gas model:
`Ψ(ρ, θ) = κ₁ θ ρ log ρ - κ₂ ρ θ log θ`. -/
noncomputable def idealGasFreeEnergy (κ₁ κ₂ ρ θ : ℝ) : ℝ :=
  κ₁ * θ * ρ * Real.log ρ - κ₂ * ρ * θ * Real.log θ

lemma idealGasFreeEnergy_def (κ₁ κ₂ : ℝ) :
    idealGasFreeEnergy κ₁ κ₂ =
      fun ρ θ ↦ κ₁ * θ * ρ * Real.log ρ - κ₂ * ρ * θ * Real.log θ := by
  rfl

@[simp]
lemma idealGasFreeEnergy_apply (κ₁ κ₂ ρ θ : ℝ) :
    idealGasFreeEnergy κ₁ κ₂ ρ θ =
      κ₁ * θ * ρ * Real.log ρ - κ₂ * ρ * θ * Real.log θ := by
  rfl

/-- Helmholtz free energy for the porous media model:
`ψ(ρ, θ) = κ₁ θ ρ ^ α - κ₂ ρ θ log θ`. -/
noncomputable def porousMediaFreeEnergy (κ₁ κ₂ α ρ θ : ℝ) : ℝ :=
  κ₁ * θ * ρ ^ α - κ₂ * ρ * θ * Real.log θ

lemma porousMediaFreeEnergy_def (κ₁ κ₂ α : ℝ) :
    porousMediaFreeEnergy κ₁ κ₂ α =
      fun ρ θ ↦ κ₁ * θ * ρ ^ α - κ₂ * ρ * θ * Real.log θ := by
  rfl

@[simp]
lemma porousMediaFreeEnergy_apply (κ₁ κ₂ α ρ θ : ℝ) :
    porousMediaFreeEnergy κ₁ κ₂ α ρ θ =
      κ₁ * θ * ρ ^ α - κ₂ * ρ * θ * Real.log θ := by
  rfl

/-- Helmholtz free energy for the generalized porous media model:
`Ψ(ρ, θ) = k₁ θ ρ ^ α - k₂ ρ θ ^ β`. -/
noncomputable def genPorousMediaFreeEnergy (k₁ k₂ α β ρ θ : ℝ) : ℝ :=
  k₁ * θ * ρ ^ α - k₂ * ρ * θ ^ β

lemma genPorousMediaFreeEnergy_def (k₁ k₂ α β : ℝ) :
    genPorousMediaFreeEnergy k₁ k₂ α β =
      fun ρ θ ↦ k₁ * θ * ρ ^ α - k₂ * ρ * θ ^ β := by
  rfl

@[simp]
lemma genPorousMediaFreeEnergy_apply (k₁ k₂ α β ρ θ : ℝ) :
    genPorousMediaFreeEnergy k₁ k₂ α β ρ θ =
      k₁ * θ * ρ ^ α - k₂ * ρ * θ ^ β := by
  rfl

/-- The non-isothermal ideal gas PDE system on `[0, T) × ℝⁿ`:
`∂ₜ ρ = κ₁ Δ(ρ θ)` and
`κ₂ ∂ₜ(ρ θ) - κ₁(κ₁ + κ₂) ∇·(θ ∇(ρ θ)) = ∇·(κ₃ ∇θ)`. -/
def IsIdealGasPDE (n : ℕ) (T κ₁ κ₂ : ℝ)
    (κ₃ ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
    timeDeriv (Ico 0 T) ρ t x = κ₁ * spaceLaplacian (fun p ↦ ρ p * θ p) t x ∧
      κ₂ * timeDeriv (Ico 0 T) (fun p ↦ ρ p * θ p) t x -
        κ₁ * (κ₁ + κ₂) *
          spaceDiv (fun p ↦ θ p • spaceGrad (fun q ↦ ρ q * θ q) p.1 p.2) t x =
        spaceDiv (fun p ↦ κ₃ p • spaceGrad θ p.1 p.2) t x

lemma isIdealGasPDE_def (n : ℕ) (T κ₁ κ₂ : ℝ)
    (κ₃ ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    IsIdealGasPDE n T κ₁ κ₂ κ₃ ρ θ =
      (∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
        timeDeriv (Ico 0 T) ρ t x = κ₁ * spaceLaplacian (fun p ↦ ρ p * θ p) t x ∧
          κ₂ * timeDeriv (Ico 0 T) (fun p ↦ ρ p * θ p) t x -
            κ₁ * (κ₁ + κ₂) *
              spaceDiv (fun p ↦ θ p • spaceGrad (fun q ↦ ρ q * θ q) p.1 p.2) t x =
            spaceDiv (fun p ↦ κ₃ p • spaceGrad θ p.1 p.2) t x) := by
  rfl

@[simp]
lemma isIdealGasPDE_iff {n : ℕ} {T κ₁ κ₂ : ℝ}
    {κ₃ ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} :
    IsIdealGasPDE n T κ₁ κ₂ κ₃ ρ θ ↔
      ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
        timeDeriv (Ico 0 T) ρ t x = κ₁ * spaceLaplacian (fun p ↦ ρ p * θ p) t x ∧
          κ₂ * timeDeriv (Ico 0 T) (fun p ↦ ρ p * θ p) t x -
            κ₁ * (κ₁ + κ₂) *
              spaceDiv (fun p ↦ θ p • spaceGrad (fun q ↦ ρ q * θ q) p.1 p.2) t x =
            spaceDiv (fun p ↦ κ₃ p • spaceGrad θ p.1 p.2) t x := by
  rfl

/-- The non-isothermal porous media PDE system on `[0, T) × ℝⁿ`:
`∂ₜ ρ = κ₁(α - 1) Δ(θ ρ^α)` and
`κ₂ ∂ₜ(ρ θ) - κ₁ κ₂ (α - 1) ∇·(θ ∇(θ ρ^α)) - κ₁²(α - 1)² ∇·(θ ρ^(α-1) ∇(θ ρ^α)) = ∇·(κ₃ ∇θ)`. -/
def IsPorousMediaPDE (n : ℕ) (T κ₁ κ₂ α : ℝ)
    (κ₃ ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
    timeDeriv (Ico 0 T) ρ t x =
      κ₁ * (α - 1) * spaceLaplacian (fun p ↦ θ p * (ρ p) ^ α) t x ∧
      κ₂ * timeDeriv (Ico 0 T) (fun p ↦ ρ p * θ p) t x -
        κ₁ * κ₂ * (α - 1) *
          spaceDiv (fun p ↦ θ p • spaceGrad (fun q ↦ θ q * (ρ q) ^ α) p.1 p.2) t x -
        κ₁ ^ 2 * (α - 1) ^ 2 *
          spaceDiv
            (fun p ↦ (θ p * (ρ p) ^ (α - 1)) • spaceGrad (fun q ↦ θ q * (ρ q) ^ α) p.1 p.2)
            t x =
        spaceDiv (fun p ↦ κ₃ p • spaceGrad θ p.1 p.2) t x

lemma isPorousMediaPDE_def (n : ℕ) (T κ₁ κ₂ α : ℝ)
    (κ₃ ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPorousMediaPDE n T κ₁ κ₂ α κ₃ ρ θ =
      (∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
        timeDeriv (Ico 0 T) ρ t x =
          κ₁ * (α - 1) * spaceLaplacian (fun p ↦ θ p * (ρ p) ^ α) t x ∧
          κ₂ * timeDeriv (Ico 0 T) (fun p ↦ ρ p * θ p) t x -
            κ₁ * κ₂ * (α - 1) *
              spaceDiv (fun p ↦ θ p • spaceGrad (fun q ↦ θ q * (ρ q) ^ α) p.1 p.2) t x -
            κ₁ ^ 2 * (α - 1) ^ 2 *
              spaceDiv
                (fun p ↦
                  (θ p * (ρ p) ^ (α - 1)) • spaceGrad (fun q ↦ θ q * (ρ q) ^ α) p.1 p.2)
                t x =
            spaceDiv (fun p ↦ κ₃ p • spaceGrad θ p.1 p.2) t x) := by
  rfl

@[simp]
lemma isPorousMediaPDE_iff {n : ℕ} {T κ₁ κ₂ α : ℝ}
    {κ₃ ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} :
    IsPorousMediaPDE n T κ₁ κ₂ α κ₃ ρ θ ↔
      ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
        timeDeriv (Ico 0 T) ρ t x =
          κ₁ * (α - 1) * spaceLaplacian (fun p ↦ θ p * (ρ p) ^ α) t x ∧
          κ₂ * timeDeriv (Ico 0 T) (fun p ↦ ρ p * θ p) t x -
            κ₁ * κ₂ * (α - 1) *
              spaceDiv (fun p ↦ θ p • spaceGrad (fun q ↦ θ q * (ρ q) ^ α) p.1 p.2) t x -
            κ₁ ^ 2 * (α - 1) ^ 2 *
              spaceDiv
                (fun p ↦
                  (θ p * (ρ p) ^ (α - 1)) • spaceGrad (fun q ↦ θ q * (ρ q) ^ α) p.1 p.2)
                t x =
            spaceDiv (fun p ↦ κ₃ p • spaceGrad θ p.1 p.2) t x := by
  rfl

/-- The generalized non-isothermal porous media PDE system on `[0, T) × ℝⁿ`. -/
def IsGenPorousMediaPDE (n : ℕ) (T k₁ k₂ α β : ℝ)
    (k₃ ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
    timeDeriv (Ico 0 T) ρ t x =
      k₁ * (α - 1) * spaceLaplacian (fun p ↦ θ p * (ρ p) ^ α) t x ∧
      k₂ * (β - 1) * timeDeriv (Ico 0 T) (fun p ↦ ρ p * (θ p) ^ β) t x -
        k₁ * k₂ * (α - 1) * (β - 1) *
          spaceDiv (fun p ↦ (θ p) ^ β • spaceGrad (fun q ↦ θ q * (ρ q) ^ α) p.1 p.2) t x -
        k₁ ^ 2 * (α - 1) ^ 2 *
          spaceDiv
            (fun p ↦ (θ p * (ρ p) ^ (α - 1)) • spaceGrad (fun q ↦ θ q * (ρ q) ^ α) p.1 p.2)
            t x =
        spaceDiv (fun p ↦ k₃ p • spaceGrad θ p.1 p.2) t x

lemma isGenPorousMediaPDE_def (n : ℕ) (T k₁ k₂ α β : ℝ)
    (k₃ ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    IsGenPorousMediaPDE n T k₁ k₂ α β k₃ ρ θ =
      (∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
        timeDeriv (Ico 0 T) ρ t x =
          k₁ * (α - 1) * spaceLaplacian (fun p ↦ θ p * (ρ p) ^ α) t x ∧
          k₂ * (β - 1) * timeDeriv (Ico 0 T) (fun p ↦ ρ p * (θ p) ^ β) t x -
            k₁ * k₂ * (α - 1) * (β - 1) *
              spaceDiv (fun p ↦ (θ p) ^ β • spaceGrad (fun q ↦ θ q * (ρ q) ^ α) p.1 p.2) t x -
            k₁ ^ 2 * (α - 1) ^ 2 *
              spaceDiv
                (fun p ↦
                  (θ p * (ρ p) ^ (α - 1)) • spaceGrad (fun q ↦ θ q * (ρ q) ^ α) p.1 p.2)
                t x =
            spaceDiv (fun p ↦ k₃ p • spaceGrad θ p.1 p.2) t x) := by
  rfl

@[simp]
lemma isGenPorousMediaPDE_iff {n : ℕ} {T k₁ k₂ α β : ℝ}
    {k₃ ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} :
    IsGenPorousMediaPDE n T k₁ k₂ α β k₃ ρ θ ↔
      ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
        timeDeriv (Ico 0 T) ρ t x =
          k₁ * (α - 1) * spaceLaplacian (fun p ↦ θ p * (ρ p) ^ α) t x ∧
          k₂ * (β - 1) * timeDeriv (Ico 0 T) (fun p ↦ ρ p * (θ p) ^ β) t x -
            k₁ * k₂ * (α - 1) * (β - 1) *
              spaceDiv (fun p ↦ (θ p) ^ β • spaceGrad (fun q ↦ θ q * (ρ q) ^ α) p.1 p.2) t x -
            k₁ ^ 2 * (α - 1) ^ 2 *
              spaceDiv
                (fun p ↦
                  (θ p * (ρ p) ^ (α - 1)) • spaceGrad (fun q ↦ θ q * (ρ q) ^ α) p.1 p.2)
                t x =
            spaceDiv (fun p ↦ k₃ p • spaceGrad θ p.1 p.2) t x := by
  rfl

end Papers.arxiv_2011_07192
