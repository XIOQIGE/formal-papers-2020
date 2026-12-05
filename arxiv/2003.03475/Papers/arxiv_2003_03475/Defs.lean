module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajan Puri, "Beta Critical for the
   Schrodinger Operator with Delta Potential", arXiv:2003.03475 (v1),
   https://arxiv.org/abs/2003.03475. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MagneticSchrodinger.TransverseGauge
public import PaperLib.Analysis.SpecialFunctions.BesselSecondKind
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Definitions for the Critical Coupling Constant with Delta Potentials

Shared definitions for the critical coupling constant `β_{cr}`, the one-dimensional half-line
Schrödinger operator `-y'' - β δ(x - a) y = λ y` under Dirichlet, Neumann, and Robin boundary
conditions, and the two-dimensional exterior Dirichlet Schrödinger operator
`-Δ u - β δ_{1 + a} u = λ u` on `EuclideanSpace ℝ (Fin 2)` with delta potential supported on the
circle `‖x‖ = 1 + a`, together with the auxiliary functions appearing in the paper's proof.

## Main declarations

* `Papers.arxiv_2003_03475.IsCriticalCoupling`, `Papers.arxiv_2003_03475.betaCritical`:
  the threshold coupling constant predicate and its `sInf` realization.
* `Papers.arxiv_2003_03475.IsHalfLineDeltaEq`,
  `Papers.arxiv_2003_03475.IsHalfLineDirichletEigen`,
  `Papers.arxiv_2003_03475.IsHalfLineNeumannEigen`,
  `Papers.arxiv_2003_03475.IsHalfLineRobinEigen`:
  one-dimensional `L²([0, ∞))` eigenfunction predicates for `-y'' - β δ(x - a) y = λ y`.
* `Papers.arxiv_2003_03475.hasDirichletNegEigen`,
  `Papers.arxiv_2003_03475.hasNeumannNegEigen`,
  `Papers.arxiv_2003_03475.hasRobinNegEigen`:
  existence of a negative eigenvalue `λ < 0` at coupling `β ≥ 0`.
* `Papers.arxiv_2003_03475.dirichletCoupling1D`,
  `Papers.arxiv_2003_03475.neumannCoupling1D`,
  `Papers.arxiv_2003_03475.robinCoupling1D`:
  explicit dispersion formulas for `β` as a function of `k > 0`.
* `Papers.arxiv_2003_03475.twoDimExterior`,
  `Papers.arxiv_2003_03475.twoDimClosedExterior`,
  `Papers.arxiv_2003_03475.twoDimInnerAnnulus`,
  `Papers.arxiv_2003_03475.twoDimOuterRegion`,
  `Papers.arxiv_2003_03475.IsExteriorAnnulusTestFn`,
  `Papers.arxiv_2003_03475.IsCircleDeltaDirichletEigen`,
  `Papers.arxiv_2003_03475.hasTwoDimCircleNegEigen`,
  `Papers.arxiv_2003_03475.trueCircleCoupling`:
  the two-dimensional exterior Dirichlet problem on `{x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖}`
  with delta potential on the circle `‖x‖ = 1 + a`.
* `Papers.arxiv_2003_03475.paperG1`, `Papers.arxiv_2003_03475.paperG2`,
  `Papers.arxiv_2003_03475.paperG`, `Papers.arxiv_2003_03475.paperReducedCoupling`:
  the Bessel quotient `g(k, a)` and reduced equation `-1 + K₁(k(1+a))/K₀(k(1+a)) = β / k` from
  Section 3 of `arXiv:2003.03475v1`.

## Source correspondence

Corresponds to `beta_critical.tex` (`arXiv:2003.03475v1`), Sections 2–3 (Equations (2)–(4),
(6)–(7), and (9)–(12)). See `README.md#formalization-notes` for mathematical discrepancies
identified in Section 2 (the Robin inequality `β/2 ≤ k` and boundary strictness at `β = 1/a`)
and Section 3 (the `J₀/Y₀` ansatz, `g(k, a) = -1`, and `β ∈ (0, 1/2)`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Gradient InnerProductSpace Laplacian

namespace Papers.arxiv_2003_03475

/-! ### Critical Coupling Constant -/

/-- The critical coupling property for a negative-eigenvalue existence predicate `P : ℝ → Prop`:
`0 ≤ βcr`, no `β ∈ [0, βcr)` satisfies `P β`, and every `β > βcr` satisfies `P β`. -/
def IsCriticalCoupling (P : ℝ → Prop) (βcr : ℝ) : Prop :=
  0 ≤ βcr ∧ (∀ β : ℝ, 0 ≤ β → β < βcr → ¬ P β) ∧ (∀ β : ℝ, βcr < β → P β)

/-- Unfolds `IsCriticalCoupling`. -/
theorem isCriticalCoupling_def (P : ℝ → Prop) (βcr : ℝ) :
    IsCriticalCoupling P βcr ↔
      0 ≤ βcr ∧ (∀ β : ℝ, 0 ≤ β → β < βcr → ¬ P β) ∧ (∀ β : ℝ, βcr < β → P β) := by
  rfl

/-- The critical coupling constant `β_{cr}` defined as the infimum of nonnegative couplings `β`
admitting negative eigenvalues. -/
def betaCritical (P : ℝ → Prop) : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ P β}

/-- Unfolds `betaCritical`. -/
theorem betaCritical_def (P : ℝ → Prop) :
    betaCritical P = sInf {β : ℝ | 0 ≤ β ∧ P β} := by
  rfl

/-- Uniqueness of the critical coupling constant satisfying `IsCriticalCoupling P`. -/
theorem IsCriticalCoupling.eq {P : ℝ → Prop} {b₁ b₂ : ℝ}
    (h₁ : IsCriticalCoupling P b₁) (h₂ : IsCriticalCoupling P b₂) : b₁ = b₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let m := (b₁ + b₂) / 2
    have hm1 : b₁ < m := by dsimp [m]; linarith
    have hm2 : m < b₂ := by dsimp [m]; linarith
    have hm0 : 0 ≤ m := h₁.1.trans hm1.le
    exact h₂.2.1 m hm0 hm2 (h₁.2.2 m hm1)
  · let m := (b₁ + b₂) / 2
    have hm2 : b₂ < m := by dsimp [m]; linarith
    have hm1 : m < b₁ := by dsimp [m]; linarith
    have hm0 : 0 ≤ m := h₂.1.trans hm2.le
    exact h₁.2.1 m hm0 hm1 (h₂.2.2 m hm2)

/-- Whenever `b` satisfies `IsCriticalCoupling P b`, `betaCritical P = b`. -/
theorem IsCriticalCoupling.betaCritical_eq {P : ℝ → Prop} {b : ℝ}
    (hb : IsCriticalCoupling P b) : betaCritical P = b := by
  rw [betaCritical_def]
  have hne : {β : ℝ | 0 ≤ β ∧ P β}.Nonempty :=
    ⟨b + 1, by linarith [hb.1], hb.2.2 (b + 1) (by linarith)⟩
  have hbdd : BddBelow {β : ℝ | 0 ≤ β ∧ P β} := ⟨0, fun _ hx ↦ hx.1⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact csInf_le hbdd ⟨by linarith [hb.1], hb.2.2 (b + ε) (by linarith)⟩
  · refine le_csInf hne fun β hβ ↦ ?_
    by_contra! hlt
    exact hb.2.1 β hβ.1 hlt hβ.2

/-! ### 1D Half-Line Schrödinger Operator with Delta Potential -/

/-- A function `y : ℝ → ℝ` is a nontrivial `L²([0, ∞))` solution to the 1D Schrödinger equation
`-y'' - β δ(x - a) y = λ y` on `[0, ∞)`: continuous on `[0, ∞)`, square-integrable on `[0, ∞)`,
not identically zero on `[0, ∞)`, `C²` on `(0, a)` and `(a, ∞)` satisfying `-y'' = λ y`, and
satisfying the delta-potential derivative jump `-(y'(a⁺) - y'(a⁻)) - β y(a) = 0`. -/
def IsHalfLineDeltaEq (a β lam : ℝ) (y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Set.Ici 0) ∧
    MemLp y 2 (volume.restrict (Set.Ici 0)) ∧
    (∃ x ∈ Set.Ici 0, y x ≠ 0) ∧
    ContDiffOn ℝ 2 y (Set.Ioo 0 a) ∧
    ContDiffOn ℝ 2 y (Set.Ioi a) ∧
    (∀ x ∈ Set.Ioo 0 a, -deriv (deriv y) x = lam * y x) ∧
    (∀ x ∈ Set.Ioi a, -deriv (deriv y) x = lam * y x) ∧
    (∃ dL dR : ℝ,
      HasDerivWithinAt y dL (Set.Icc 0 a) a ∧
      HasDerivWithinAt y dR (Set.Ici a) a ∧
      -(dR - dL) - β * y a = 0)

/-- Unfolds `IsHalfLineDeltaEq`. -/
theorem isHalfLineDeltaEq_iff (a β lam : ℝ) (y : ℝ → ℝ) :
    IsHalfLineDeltaEq a β lam y ↔
      ContinuousOn y (Set.Ici 0) ∧
        MemLp y 2 (volume.restrict (Set.Ici 0)) ∧
        (∃ x ∈ Set.Ici 0, y x ≠ 0) ∧
        ContDiffOn ℝ 2 y (Set.Ioo 0 a) ∧
        ContDiffOn ℝ 2 y (Set.Ioi a) ∧
        (∀ x ∈ Set.Ioo 0 a, -deriv (deriv y) x = lam * y x) ∧
        (∀ x ∈ Set.Ioi a, -deriv (deriv y) x = lam * y x) ∧
        (∃ dL dR : ℝ,
          HasDerivWithinAt y dL (Set.Icc 0 a) a ∧
          HasDerivWithinAt y dR (Set.Ici a) a ∧
          -(dR - dL) - β * y a = 0) := by
  rfl

/-- Half-line eigenfunction with Dirichlet boundary condition `y(0) = 0`. -/
def IsHalfLineDirichletEigen (a β lam : ℝ) (y : ℝ → ℝ) : Prop :=
  IsHalfLineDeltaEq a β lam y ∧ y 0 = 0

/-- Unfolds `IsHalfLineDirichletEigen`. -/
@[simp, grind =]
theorem isHalfLineDirichletEigen_iff (a β lam : ℝ) (y : ℝ → ℝ) :
    IsHalfLineDirichletEigen a β lam y ↔ IsHalfLineDeltaEq a β lam y ∧ y 0 = 0 := by
  rfl

/-- Half-line eigenfunction with Neumann boundary condition `y'(0⁺) = 0`. -/
def IsHalfLineNeumannEigen (a β lam : ℝ) (y : ℝ → ℝ) : Prop :=
  IsHalfLineDeltaEq a β lam y ∧ HasDerivWithinAt y 0 (Set.Ici 0) 0

/-- Unfolds `IsHalfLineNeumannEigen`. -/
@[simp, grind =]
theorem isHalfLineNeumannEigen_iff (a β lam : ℝ) (y : ℝ → ℝ) :
    IsHalfLineNeumannEigen a β lam y ↔
      IsHalfLineDeltaEq a β lam y ∧ HasDerivWithinAt y 0 (Set.Ici 0) 0 := by
  rfl

/-- Half-line eigenfunction with Robin boundary condition `(dy/dx + y)|_{x=0} = 0`. -/
def IsHalfLineRobinEigen (a β lam : ℝ) (y : ℝ → ℝ) : Prop :=
  IsHalfLineDeltaEq a β lam y ∧ ∃ d0 : ℝ, HasDerivWithinAt y d0 (Set.Ici 0) 0 ∧ d0 + y 0 = 0

/-- Unfolds `IsHalfLineRobinEigen`. -/
@[simp, grind =]
theorem isHalfLineRobinEigen_iff (a β lam : ℝ) (y : ℝ → ℝ) :
    IsHalfLineRobinEigen a β lam y ↔
      IsHalfLineDeltaEq a β lam y ∧
        ∃ d0 : ℝ, HasDerivWithinAt y d0 (Set.Ici 0) 0 ∧ d0 + y 0 = 0 := by
  rfl

/-- Existence of a negative eigenvalue `λ < 0` for the 1D Dirichlet delta-potential problem. -/
def hasDirichletNegEigen (a β : ℝ) : Prop :=
  ∃ lam < 0, ∃ y : ℝ → ℝ, IsHalfLineDirichletEigen a β lam y

/-- Unfolds `hasDirichletNegEigen`. -/
@[simp, grind =]
theorem hasDirichletNegEigen_iff (a β : ℝ) :
    hasDirichletNegEigen a β ↔ ∃ lam < 0, ∃ y : ℝ → ℝ, IsHalfLineDirichletEigen a β lam y := by
  rfl

/-- Existence of a negative eigenvalue `λ < 0` for the 1D Neumann delta-potential problem. -/
def hasNeumannNegEigen (a β : ℝ) : Prop :=
  ∃ lam < 0, ∃ y : ℝ → ℝ, IsHalfLineNeumannEigen a β lam y

/-- Unfolds `hasNeumannNegEigen`. -/
@[simp, grind =]
theorem hasNeumannNegEigen_iff (a β : ℝ) :
    hasNeumannNegEigen a β ↔ ∃ lam < 0, ∃ y : ℝ → ℝ, IsHalfLineNeumannEigen a β lam y := by
  rfl

/-- Existence of a negative eigenvalue `λ < 0` for the 1D Robin delta-potential problem. -/
def hasRobinNegEigen (a β : ℝ) : Prop :=
  ∃ lam < 0, ∃ y : ℝ → ℝ, IsHalfLineRobinEigen a β lam y

/-- Unfolds `hasRobinNegEigen`. -/
@[simp, grind =]
theorem hasRobinNegEigen_iff (a β : ℝ) :
    hasRobinNegEigen a β ↔ ∃ lam < 0, ∃ y : ℝ → ℝ, IsHalfLineRobinEigen a β lam y := by
  rfl

/-- The 1D Dirichlet coupling curve `β(k) = k + k coth(k a)`. -/
def dirichletCoupling1D (a k : ℝ) : ℝ :=
  k + k * Real.coth (k * a)

/-- Evaluates `dirichletCoupling1D`. -/
@[simp, grind =]
theorem dirichletCoupling1D_apply (a k : ℝ) :
    dirichletCoupling1D a k = k + k * Real.coth (k * a) := by
  rfl

/-- The 1D Neumann coupling curve `β(k) = k + k tanh(k a)`. -/
def neumannCoupling1D (a k : ℝ) : ℝ :=
  k + k * Real.tanh (k * a)

/-- Evaluates `neumannCoupling1D`. -/
@[simp, grind =]
theorem neumannCoupling1D_apply (a k : ℝ) :
    neumannCoupling1D a k = k + k * Real.tanh (k * a) := by
  rfl

/-- The 1D Robin coupling curve `β(k) = k + k (k - coth(k a)) / (k coth(k a) - 1)`. -/
def robinCoupling1D (a k : ℝ) : ℝ :=
  k + k * ((k - Real.coth (k * a)) / (k * Real.coth (k * a) - 1))

/-- Evaluates `robinCoupling1D`. -/
@[simp, grind =]
theorem robinCoupling1D_apply (a k : ℝ) :
    robinCoupling1D a k = k + k * ((k - Real.coth (k * a)) / (k * Real.coth (k * a) - 1)) := by
  rfl

/-! ### 2D Exterior Dirichlet Problem with Delta Potential on the Circle `‖x‖ = 1 + a` -/

/-- Open exterior domain `{x ∈ ℝ² | 1 < ‖x‖}` outside the unit disk. -/
def twoDimExterior : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 1 < ‖x‖}

/-- Closed exterior domain `{x ∈ ℝ² | 1 ≤ ‖x‖}`. -/
def twoDimClosedExterior : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 1 ≤ ‖x‖}

/-- Open inner annulus `{x ∈ ℝ² | 1 < ‖x‖ < 1 + a}` between the Dirichlet boundary and the delta
circle. -/
def twoDimInnerAnnulus (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 1 < ‖x‖ ∧ ‖x‖ < 1 + a}

/-- Open outer exterior `{x ∈ ℝ² | 1 + a < ‖x‖}` beyond the delta circle. -/
def twoDimOuterRegion (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 1 + a < ‖x‖}

@[simp, grind =]
theorem mem_twoDimExterior_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ twoDimExterior ↔ 1 < ‖x‖ := by
  rfl

@[simp, grind =]
theorem mem_twoDimClosedExterior_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ twoDimClosedExterior ↔ 1 ≤ ‖x‖ := by
  rfl

@[simp, grind =]
theorem mem_twoDimInnerAnnulus_iff {a : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ twoDimInnerAnnulus a ↔ 1 < ‖x‖ ∧ ‖x‖ < 1 + a := by
  rfl

@[simp, grind =]
theorem mem_twoDimOuterRegion_iff {a : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ twoDimOuterRegion a ↔ 1 + a < ‖x‖ := by
  rfl

/-- Compactly supported piecewise-`C¹` test function vanishing on the inner Dirichlet circle
`‖x‖ = 1` for the weak 2D exterior delta-potential Schrödinger equation. -/
def IsExteriorAnnulusTestFn (a : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContinuousOn φ twoDimClosedExterior ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 → φ x = 0) ∧
    (∃ R : ℝ, 1 + a < R ∧ ∀ x : EuclideanSpace ℝ (Fin 2), R ≤ ‖x‖ → φ x = 0) ∧
    ContDiffOn ℝ 1 φ (twoDimInnerAnnulus a) ∧
    ContDiffOn ℝ 1 φ (twoDimOuterRegion a) ∧
    MemLp (∇ φ) 2 (volume.restrict twoDimExterior)

/-- Unfolds `IsExteriorAnnulusTestFn`. -/
theorem isExteriorAnnulusTestFn_iff (a : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsExteriorAnnulusTestFn a φ ↔
      ContinuousOn φ twoDimClosedExterior ∧
        (∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 → φ x = 0) ∧
        (∃ R : ℝ, 1 + a < R ∧ ∀ x : EuclideanSpace ℝ (Fin 2), R ≤ ‖x‖ → φ x = 0) ∧
        ContDiffOn ℝ 1 φ (twoDimInnerAnnulus a) ∧
        ContDiffOn ℝ 1 φ (twoDimOuterRegion a) ∧
        MemLp (∇ φ) 2 (volume.restrict twoDimExterior) := by
  rfl

/-- A function `u : EuclideanSpace ℝ (Fin 2) → ℝ` is a genuine `H¹₀({‖x‖ > 1})` eigenfunction of
the 2D exterior Dirichlet Schrödinger operator `-Δ u - β δ_{1 + a} u = λ u` with delta potential
supported on the circle `‖x‖ = 1 + a` (`a > 0`). -/
def IsCircleDeltaDirichletEigen (a β lam : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContinuousOn u twoDimClosedExterior ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 → u x = 0) ∧
    MemLp u 2 (volume.restrict twoDimExterior) ∧
    MemLp (∇ u) 2 (volume.restrict twoDimExterior) ∧
    (∃ x ∈ twoDimExterior, u x ≠ 0) ∧
    ContDiffOn ℝ 2 u (twoDimInnerAnnulus a) ∧
    ContDiffOn ℝ 2 u (twoDimOuterRegion a) ∧
    (∀ x ∈ twoDimInnerAnnulus a, -(Δ u x) = lam * u x) ∧
    (∀ x ∈ twoDimOuterRegion a, -(Δ u x) = lam * u x) ∧
    (∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, IsExteriorAnnulusTestFn a φ →
      ∫ x in twoDimExterior, (⟪∇ u x, ∇ φ x⟫_ℝ - lam * u x * φ x) =
        β * (1 + a) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          u (MagneticSchrodinger.polarPoint (1 + a) θ) *
            φ (MagneticSchrodinger.polarPoint (1 + a) θ))

/-- Unfolds `IsCircleDeltaDirichletEigen`. -/
theorem isCircleDeltaDirichletEigen_iff (a β lam : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsCircleDeltaDirichletEigen a β lam u ↔
      ContinuousOn u twoDimClosedExterior ∧
        (∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 → u x = 0) ∧
        MemLp u 2 (volume.restrict twoDimExterior) ∧
        MemLp (∇ u) 2 (volume.restrict twoDimExterior) ∧
        (∃ x ∈ twoDimExterior, u x ≠ 0) ∧
        ContDiffOn ℝ 2 u (twoDimInnerAnnulus a) ∧
        ContDiffOn ℝ 2 u (twoDimOuterRegion a) ∧
        (∀ x ∈ twoDimInnerAnnulus a, -(Δ u x) = lam * u x) ∧
        (∀ x ∈ twoDimOuterRegion a, -(Δ u x) = lam * u x) ∧
        (∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, IsExteriorAnnulusTestFn a φ →
          ∫ x in twoDimExterior, (⟪∇ u x, ∇ φ x⟫_ℝ - lam * u x * φ x) =
            β * (1 + a) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              u (MagneticSchrodinger.polarPoint (1 + a) θ) *
                φ (MagneticSchrodinger.polarPoint (1 + a) θ)) := by
  rfl

/-- Existence of a negative eigenvalue `λ < 0` for the 2D exterior Dirichlet problem with delta
potential on the circle `‖x‖ = 1 + a`. -/
def hasTwoDimCircleNegEigen (a β : ℝ) : Prop :=
  ∃ lam < 0, ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ, IsCircleDeltaDirichletEigen a β lam u

/-- Unfolds `hasTwoDimCircleNegEigen`. -/
@[simp, grind =]
theorem hasTwoDimCircleNegEigen_iff (a β : ℝ) :
    hasTwoDimCircleNegEigen a β ↔
      ∃ lam < 0, ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ, IsCircleDeltaDirichletEigen a β lam u := by
  rfl

/-- Exact radial coupling constant `β(a, k)` for a negative eigenvalue `λ = -k²` (`k > 0`) of the
2D exterior Dirichlet problem with delta potential on `‖x‖ = 1 + a`, obtained from the modified
Bessel eigenmodes `I₀, K₀`. -/
def trueCircleCoupling (a k : ℝ) : ℝ :=
  Real.besselK 0 k /
    ((1 + a) * Real.besselK 0 (k * (1 + a)) *
      (Real.besselK 0 k * Real.besselI 0 (k * (1 + a)) -
        Real.besselI 0 k * Real.besselK 0 (k * (1 + a))))

/-- Evaluates `trueCircleCoupling`. -/
theorem trueCircleCoupling_def (a k : ℝ) :
    trueCircleCoupling a k =
      Real.besselK 0 k /
        ((1 + a) * Real.besselK 0 (k * (1 + a)) *
          (Real.besselK 0 k * Real.besselI 0 (k * (1 + a)) -
            Real.besselI 0 k * Real.besselK 0 (k * (1 + a)))) := by
  rfl

/-- Numerator `g₁(k, a) = -Y₀(k) J₁(k(1+a)) + J₀(k) Y₁(k(1+a))` from Section 3 of the paper. -/
def paperG1 (k a : ℝ) : ℝ :=
  -Real.besselY 0 k * Real.besselJ 1 (k * (1 + a)) +
    Real.besselJ 0 k * Real.besselY 1 (k * (1 + a))

/-- Denominator `g₂(k, a) = Y₀(k) J₀(k(1+a)) - J₀(k) Y₀(k(1+a))` from Section 3 of the paper. -/
def paperG2 (k a : ℝ) : ℝ :=
  Real.besselY 0 k * Real.besselJ 0 (k * (1 + a)) -
    Real.besselJ 0 k * Real.besselY 0 (k * (1 + a))

/-- The quotient `g(k, a) = g₁(k, a) / g₂(k, a)` from Section 3 of the paper. -/
def paperG (k a : ℝ) : ℝ :=
  paperG1 k a / paperG2 k a

@[simp, grind =]
theorem paperG1_apply (k a : ℝ) :
    paperG1 k a =
      -Real.besselY 0 k * Real.besselJ 1 (k * (1 + a)) +
        Real.besselJ 0 k * Real.besselY 1 (k * (1 + a)) := by
  rfl

@[simp, grind =]
theorem paperG2_apply (k a : ℝ) :
    paperG2 k a =
      Real.besselY 0 k * Real.besselJ 0 (k * (1 + a)) -
        Real.besselJ 0 k * Real.besselY 0 (k * (1 + a)) := by
  rfl

@[simp, grind =]
theorem paperG_apply (k a : ℝ) : paperG k a = paperG1 k a / paperG2 k a := by
  rfl

/-- The reduced coupling curve `β(a, k) = k (-1 + K₁(k(1+a)) / K₀(k(1+a)))` obtained from the
paper's simplified equation `-1 + K₁(k(1+a)) / K₀(k(1+a)) = β / k`. -/
def paperReducedCoupling (a k : ℝ) : ℝ :=
  k * (-1 + Real.besselK 1 (k * (1 + a)) / Real.besselK 0 (k * (1 + a)))

@[simp, grind =]
theorem paperReducedCoupling_apply (a k : ℝ) :
    paperReducedCoupling a k =
      k * (-1 + Real.besselK 1 (k * (1 + a)) / Real.besselK 0 (k * (1 + a))) := by
  rfl

end Papers.arxiv_2003_03475
