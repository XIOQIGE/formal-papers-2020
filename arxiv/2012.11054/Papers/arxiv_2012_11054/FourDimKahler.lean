module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Cecilia Herrera, Marcos Origlia,
   "Invariant Conformal Killing-Yano $2$-forms on five dimensional Lie Groups",
   arXiv:2012.11054, https://arxiv.org/abs/2012.11054. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11054.GeneralStructure

import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.Cochain
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.LeviDecomposition.Solvable
import TauCeti.Algebra.Lie.Quotient
import TauCeti.Algebra.Lie.Solvable.Derived
import TauCeti.Algebra.Lie.Whitehead

/-!
# Foundations and Low-Derived-Dimension Classification of $4$-Dimensional Kähler Lie Algebras

Defines the canonical $S$-adapted orthogonal basis (`FourDimAdaptedBasis`) and the eight
$4$-dimensional base families corresponding to Table 1 of `arXiv:2012.11054` (Section 3, citing
`[Herrera, Section 3]`). Establishes solvability of $4$-dimensional real Kähler metric Lie
algebras, nilpotency of their derived ideal, the structure dichotomy for $2$- and $3$-dimensional
nilpotent ideals, and the classification for $\dim [\mathfrak{h}, \mathfrak{h}] \in \{0, 1, 2\}$.

## Main declarations

* `Papers.arxiv_2012_11054.FourDimAdaptedBasis`: orthogonal basis `{e₁, f₁, e₂, f₂}` with
  diagonal squared norms `(t₁, t₁, t₂, t₂)` and block-skew action of `S` with parameters `(a₁, a₂)`.
* `Papers.arxiv_2012_11054.IsCaseRe2`, `IsCaseR2Aff`, `IsCaseR4Lam`, `IsCaseAffAff`,
  `IsCaseD4Half`, `IsCaseD4Two`, `IsCaseD4Prime`, `IsCaseAbelian4`,
  `Papers.arxiv_2012_11054.IsFourDimParallelClass`: the eight canonical $4$-dimensional families
  underlying Table 1.
* `Papers.arxiv_2012_11054.isSolvable_of_fourDimKahler`,
  `Papers.arxiv_2012_11054.finrank_derivedSeries_one_le_three`,
  `Papers.arxiv_2012_11054.nilpotent_dim_two_abelian`,
  `Papers.arxiv_2012_11054.nilpotent_dim_three_dichotomy`: structural reduction for
  $4$-dimensional Kähler metric Lie algebras.
* `Papers.arxiv_2012_11054.kahler_dim_derived_zero`, `kahler_dim_derived_one`,
  `kahler_dim_derived_two_inv`, `kahler_dim_derived_two_noninv`: classification in the cases
  $\dim [\mathfrak{h}, \mathfrak{h}] \le 2$.

## Source correspondence

In `main.tex` (`arXiv:2012.11054`):
* Section 3 (`\label{tabla1}`, citing `[Herrera, Section 3]`): `FourDimAdaptedBasis`, the eight
  family predicates `IsCaseRe2` through `IsCaseAbelian4`, `IsFourDimParallelClass`, solvability of
  $4$-dimensional Kähler Lie algebras, and classification for derived dimension $\le 2$.

## Formalization Notes

None.
-/

@[expose] public section

open Module TauCeti
open scoped RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2012_11054

/-! ### 1. Adapted Orthogonal Bases and the Eight $4$-Dimensional Base Families -/

section BaseFamilies

/-- An orthogonal `S`-adapted basis `{e₁, f₁, e₂, f₂}` (`basis 0, 1, 2, 3`) of a `4`-dimensional
real metric Lie algebra `H` with diagonal norm squares `(t₁, t₁, t₂, t₂)` and block-skew action
of `S` with parameters `(a₁, a₂)`. -/
structure FourDimAdaptedBasis (H : Type*) [TauCeti.NormedLieRing H]
    [LieAlgebra.InnerProductLieAlgebra ℝ H] (S : H →ₗ[ℝ] H) (t₁ t₂ a₁ a₂ : ℝ) where
  /-- Underlying linear basis `{e₁, f₁, e₂, f₂}` of `H`. -/
  basis : Module.Basis (Fin 4) ℝ H
  pairwise_inner_zero : ∀ i j : Fin 4, i ≠ j → ⟪basis i, basis j⟫ = 0
  norm_sq_zero : ‖basis 0‖ ^ 2 = t₁
  norm_sq_one : ‖basis 1‖ ^ 2 = t₁
  norm_sq_two : ‖basis 2‖ ^ 2 = t₂
  norm_sq_three : ‖basis 3‖ ^ 2 = t₂
  map_zero : S (basis 0) = a₁ • basis 1
  map_one : S (basis 1) = -a₁ • basis 0
  map_two : S (basis 2) = a₂ • basis 3
  map_three : S (basis 3) = -a₂ • basis 2

namespace FourDimAdaptedBasis

variable {H : Type*} [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]

@[simp]
theorem basis_norm_sq_zero {S : H →ₗ[ℝ] H} {t₁ t₂ a₁ a₂ : ℝ}
    (b : FourDimAdaptedBasis H S t₁ t₂ a₁ a₂) : ‖b.basis 0‖ ^ 2 = t₁ :=
  b.norm_sq_zero

@[simp]
theorem basis_norm_sq_one {S : H →ₗ[ℝ] H} {t₁ t₂ a₁ a₂ : ℝ}
    (b : FourDimAdaptedBasis H S t₁ t₂ a₁ a₂) : ‖b.basis 1‖ ^ 2 = t₁ :=
  b.norm_sq_one

@[simp]
theorem basis_norm_sq_two {S : H →ₗ[ℝ] H} {t₁ t₂ a₁ a₂ : ℝ}
    (b : FourDimAdaptedBasis H S t₁ t₂ a₁ a₂) : ‖b.basis 2‖ ^ 2 = t₂ :=
  b.norm_sq_two

@[simp]
theorem basis_norm_sq_three {S : H →ₗ[ℝ] H} {t₁ t₂ a₁ a₂ : ℝ}
    (b : FourDimAdaptedBasis H S t₁ t₂ a₁ a₂) : ‖b.basis 3‖ ^ 2 = t₂ :=
  b.norm_sq_three

theorem inner_zero_self {S : H →ₗ[ℝ] H} {t₁ t₂ a₁ a₂ : ℝ}
    (b : FourDimAdaptedBasis H S t₁ t₂ a₁ a₂) : ⟪b.basis 0, b.basis 0⟫ = t₁ := by
  rw [real_inner_self_eq_norm_sq, b.norm_sq_zero]

theorem inner_one_self {S : H →ₗ[ℝ] H} {t₁ t₂ a₁ a₂ : ℝ}
    (b : FourDimAdaptedBasis H S t₁ t₂ a₁ a₂) : ⟪b.basis 1, b.basis 1⟫ = t₁ := by
  rw [real_inner_self_eq_norm_sq, b.norm_sq_one]

theorem inner_two_self {S : H →ₗ[ℝ] H} {t₁ t₂ a₁ a₂ : ℝ}
    (b : FourDimAdaptedBasis H S t₁ t₂ a₁ a₂) : ⟪b.basis 2, b.basis 2⟫ = t₂ := by
  rw [real_inner_self_eq_norm_sq, b.norm_sq_two]

theorem inner_three_self {S : H →ₗ[ℝ] H} {t₁ t₂ a₁ a₂ : ℝ}
    (b : FourDimAdaptedBasis H S t₁ t₂ a₁ a₂) : ⟪b.basis 3, b.basis 3⟫ = t₂ := by
  rw [real_inner_self_eq_norm_sq, b.norm_sq_three]

/-- Construct a `FourDimAdaptedBasis` by scaling an orthonormal `4`-tuple by `(r₁, r₁, r₂, r₂)`. -/
def ofScaledOrthonormal {S : H →ₗ[ℝ] H} {a₁ a₂ : ℝ}
    (hdim : Module.finrank ℝ H = 4) {v : Fin 4 → H} (hv : Orthonormal ℝ v)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h0 : S (v 0) = a₁ • v 1) (h1 : S (v 1) = -a₁ • v 0)
    (h2 : S (v 2) = a₂ • v 3) (h3 : S (v 3) = -a₂ • v 2) :
    FourDimAdaptedBasis H S (r₁ ^ 2) (r₂ ^ 2) a₁ a₂ :=
  let b₀ : Module.Basis (Fin 4) ℝ H :=
    basisOfOrthonormalOfCardEqFinrank hv (by rw [Fintype.card_fin, hdim])
  let u : Fin 4 → ℝˣ := ![Units.mk0 r₁ hr₁.ne', Units.mk0 r₁ hr₁.ne',
    Units.mk0 r₂ hr₂.ne', Units.mk0 r₂ hr₂.ne']
  have hb₀ : ∀ i, b₀ i = v i := fun i ↦
    congrFun (coe_basisOfOrthonormalOfCardEqFinrank hv (by rw [Fintype.card_fin, hdim])) i
  have happ : ∀ i, b₀.unitsSMul u i = (u i : ℝ) • v i := fun i ↦ by
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, hb₀]
  have hu0 : (u 0 : ℝ) = r₁ := rfl
  have hu1 : (u 1 : ℝ) = r₁ := rfl
  have hu2 : (u 2 : ℝ) = r₂ := rfl
  have hu3 : (u 3 : ℝ) = r₂ := rfl
  { basis := b₀.unitsSMul u
    pairwise_inner_zero := fun i j hij ↦ by
      rw [happ, happ, real_inner_smul_left, real_inner_smul_right, hv.2 hij, mul_zero, mul_zero]
    norm_sq_zero := by
      rw [happ 0, hu0, norm_smul, hv.1 0, Real.norm_of_nonneg hr₁.le, mul_one]
    norm_sq_one := by
      rw [happ 1, hu1, norm_smul, hv.1 1, Real.norm_of_nonneg hr₁.le, mul_one]
    norm_sq_two := by
      rw [happ 2, hu2, norm_smul, hv.1 2, Real.norm_of_nonneg hr₂.le, mul_one]
    norm_sq_three := by
      rw [happ 3, hu3, norm_smul, hv.1 3, Real.norm_of_nonneg hr₂.le, mul_one]
    map_zero := by rw [happ 0, happ 1, hu0, hu1, map_smul, h0, smul_comm]
    map_one := by rw [happ 1, happ 0, hu1, hu0, map_smul, h1, smul_comm]
    map_two := by rw [happ 2, happ 3, hu2, hu3, map_smul, h2, smul_comm]
    map_three := by rw [happ 3, happ 2, hu3, hu2, map_smul, h3, smul_comm] }

@[simp]
theorem ofScaledOrthonormal_basis_zero {S : H →ₗ[ℝ] H} {a₁ a₂ : ℝ}
    (hdim : Module.finrank ℝ H = 4) {v : Fin 4 → H} (hv : Orthonormal ℝ v)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h0 : S (v 0) = a₁ • v 1) (h1 : S (v 1) = -a₁ • v 0)
    (h2 : S (v 2) = a₂ • v 3) (h3 : S (v 3) = -a₂ • v 2) :
    (ofScaledOrthonormal hdim hv hr₁ hr₂ h0 h1 h2 h3).basis 0 = r₁ • v 0 := by
  change (basisOfOrthonormalOfCardEqFinrank hv _).unitsSMul _ 0 = r₁ • v 0
  rw [Module.Basis.unitsSMul_apply, Units.smul_def, coe_basisOfOrthonormalOfCardEqFinrank]; rfl

@[simp]
theorem ofScaledOrthonormal_basis_one {S : H →ₗ[ℝ] H} {a₁ a₂ : ℝ}
    (hdim : Module.finrank ℝ H = 4) {v : Fin 4 → H} (hv : Orthonormal ℝ v)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h0 : S (v 0) = a₁ • v 1) (h1 : S (v 1) = -a₁ • v 0)
    (h2 : S (v 2) = a₂ • v 3) (h3 : S (v 3) = -a₂ • v 2) :
    (ofScaledOrthonormal hdim hv hr₁ hr₂ h0 h1 h2 h3).basis 1 = r₁ • v 1 := by
  change (basisOfOrthonormalOfCardEqFinrank hv _).unitsSMul _ 1 = r₁ • v 1
  rw [Module.Basis.unitsSMul_apply, Units.smul_def, coe_basisOfOrthonormalOfCardEqFinrank]; rfl

@[simp]
theorem ofScaledOrthonormal_basis_two {S : H →ₗ[ℝ] H} {a₁ a₂ : ℝ}
    (hdim : Module.finrank ℝ H = 4) {v : Fin 4 → H} (hv : Orthonormal ℝ v)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h0 : S (v 0) = a₁ • v 1) (h1 : S (v 1) = -a₁ • v 0)
    (h2 : S (v 2) = a₂ • v 3) (h3 : S (v 3) = -a₂ • v 2) :
    (ofScaledOrthonormal hdim hv hr₁ hr₂ h0 h1 h2 h3).basis 2 = r₂ • v 2 := by
  change (basisOfOrthonormalOfCardEqFinrank hv _).unitsSMul _ 2 = r₂ • v 2
  rw [Module.Basis.unitsSMul_apply, Units.smul_def, coe_basisOfOrthonormalOfCardEqFinrank]; rfl

@[simp]
theorem ofScaledOrthonormal_basis_three {S : H →ₗ[ℝ] H} {a₁ a₂ : ℝ}
    (hdim : Module.finrank ℝ H = 4) {v : Fin 4 → H} (hv : Orthonormal ℝ v)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h0 : S (v 0) = a₁ • v 1) (h1 : S (v 1) = -a₁ • v 0)
    (h2 : S (v 2) = a₂ • v 3) (h3 : S (v 3) = -a₂ • v 2) :
    (ofScaledOrthonormal hdim hv hr₁ hr₂ h0 h1 h2 h3).basis 3 = r₂ • v 3 := by
  change (basisOfOrthonormalOfCardEqFinrank hv _).unitsSMul _ 3 = r₂ • v 3
  rw [Module.Basis.unitsSMul_apply, Units.smul_def, coe_basisOfOrthonormalOfCardEqFinrank]; rfl

end FourDimAdaptedBasis

/-- Case 1 (Table 1, Row 1): `ℝ × e(2)` with uniform squared norm `t > 0` and `a₁, a₂ > 0`. -/
def IsCaseRe2 (H : Type*) [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]
    (S : H →ₗ[ℝ] H) : Prop :=
  ∃ (t a₁ a₂ : ℝ), 0 < t ∧ 0 < a₁ ∧ 0 < a₂ ∧
    ∃ b : FourDimAdaptedBasis H S t t a₁ a₂,
      ⁅b.basis 0, b.basis 1⁆ = 0 ∧ ⁅b.basis 0, b.basis 2⁆ = -b.basis 3 ∧
      ⁅b.basis 0, b.basis 3⁆ = b.basis 2 ∧ ⁅b.basis 1, b.basis 2⁆ = 0 ∧
      ⁅b.basis 1, b.basis 3⁆ = 0 ∧ ⁅b.basis 2, b.basis 3⁆ = 0

/-- Case 2 (Table 1, Row 2): `ℝ² × aff(ℝ)` with uniform squared norm `t > 0` and `a₁, a₂ > 0`. -/
def IsCaseR2Aff (H : Type*) [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]
    (S : H →ₗ[ℝ] H) : Prop :=
  ∃ (t a₁ a₂ : ℝ), 0 < t ∧ 0 < a₁ ∧ 0 < a₂ ∧
    ∃ b : FourDimAdaptedBasis H S t t a₁ a₂,
      ⁅b.basis 0, b.basis 1⁆ = 0 ∧ ⁅b.basis 0, b.basis 2⁆ = 0 ∧
      ⁅b.basis 0, b.basis 3⁆ = 0 ∧ ⁅b.basis 1, b.basis 2⁆ = 0 ∧
      ⁅b.basis 1, b.basis 3⁆ = 0 ∧ ⁅b.basis 2, b.basis 3⁆ = b.basis 3

/-- Case 3 (Table 1, Row 3): `r'_{4,λ,0}` with `λ, t, a₁ > 0` and `a₂ ≠ 0`. -/
def IsCaseR4Lam (H : Type*) [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]
    (S : H →ₗ[ℝ] H) : Prop :=
  ∃ (lam t a₁ a₂ : ℝ), 0 < lam ∧ 0 < t ∧ 0 < a₁ ∧ a₂ ≠ 0 ∧
    ∃ b : FourDimAdaptedBasis H S t t a₁ a₂,
      ⁅b.basis 0, b.basis 1⁆ = lam • b.basis 1 ∧ ⁅b.basis 0, b.basis 2⁆ = b.basis 3 ∧
      ⁅b.basis 0, b.basis 3⁆ = -b.basis 2 ∧ ⁅b.basis 1, b.basis 2⁆ = 0 ∧
      ⁅b.basis 1, b.basis 3⁆ = 0 ∧ ⁅b.basis 2, b.basis 3⁆ = 0

/-- Case 4 (Table 1, Row 4): `aff(ℝ) × aff(ℝ)` with `t, s > 0`, `s ≤ 1`, `a₁, a₂ > 0`,
and `s = 1 → a₂ ≤ a₁`. -/
def IsCaseAffAff (H : Type*) [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]
    (S : H →ₗ[ℝ] H) : Prop :=
  ∃ (t s a₁ a₂ : ℝ), 0 < t ∧ 0 < s ∧ s ≤ 1 ∧ 0 < a₁ ∧ 0 < a₂ ∧ (s = 1 → a₂ ≤ a₁) ∧
    ∃ b : FourDimAdaptedBasis H S t (t * s) a₁ a₂,
      ⁅b.basis 0, b.basis 1⁆ = b.basis 1 ∧ ⁅b.basis 0, b.basis 2⁆ = 0 ∧
      ⁅b.basis 0, b.basis 3⁆ = 0 ∧ ⁅b.basis 1, b.basis 2⁆ = 0 ∧
      ⁅b.basis 1, b.basis 3⁆ = 0 ∧ ⁅b.basis 2, b.basis 3⁆ = b.basis 3

/-- Case 5 (Table 1, Row 5): `d_{4,1/2}` with uniform squared norm `t > 0` and `c > 0`. -/
def IsCaseD4Half (H : Type*) [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]
    (S : H →ₗ[ℝ] H) : Prop :=
  ∃ (t c : ℝ), 0 < t ∧ 0 < c ∧
    ∃ b : FourDimAdaptedBasis H S t t c c,
      ⁅b.basis 0, b.basis 1⁆ = b.basis 1 ∧ ⁅b.basis 0, b.basis 2⁆ = (1 / 2 : ℝ) • b.basis 2 ∧
      ⁅b.basis 0, b.basis 3⁆ = (1 / 2 : ℝ) • b.basis 3 ∧ ⁅b.basis 1, b.basis 2⁆ = 0 ∧
      ⁅b.basis 1, b.basis 3⁆ = 0 ∧ ⁅b.basis 2, b.basis 3⁆ = b.basis 1

/-- Case 6 (Table 1, Row 6): `d_{4,2}` with uniform squared norm `t > 0` and `c > 0`. -/
def IsCaseD4Two (H : Type*) [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]
    (S : H →ₗ[ℝ] H) : Prop :=
  ∃ (t c : ℝ), 0 < t ∧ 0 < c ∧
    ∃ b : FourDimAdaptedBasis H S t t c c,
      ⁅b.basis 0, b.basis 1⁆ = -b.basis 0 ∧ ⁅b.basis 0, b.basis 2⁆ = b.basis 3 ∧
      ⁅b.basis 0, b.basis 3⁆ = 0 ∧ ⁅b.basis 1, b.basis 2⁆ = -(1 / 2 : ℝ) • b.basis 2 ∧
      ⁅b.basis 1, b.basis 3⁆ = (1 / 2 : ℝ) • b.basis 3 ∧ ⁅b.basis 2, b.basis 3⁆ = 0

/-- Case 7 (Table 1, Row 7): `d'_{4,δ/2}` with `δ, t > 0` and `c ≠ 0`. -/
def IsCaseD4Prime (H : Type*) [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]
    (S : H →ₗ[ℝ] H) : Prop :=
  ∃ (delta t c : ℝ), 0 < delta ∧ 0 < t ∧ c ≠ 0 ∧
    ∃ b : FourDimAdaptedBasis H S t t c c,
      ⁅b.basis 0, b.basis 1⁆ = b.basis 1 ∧
      ⁅b.basis 0, b.basis 2⁆ = (1 / 2 : ℝ) • b.basis 2 - delta⁻¹ • b.basis 3 ∧
      ⁅b.basis 0, b.basis 3⁆ = delta⁻¹ • b.basis 2 + (1 / 2 : ℝ) • b.basis 3 ∧
      ⁅b.basis 1, b.basis 2⁆ = 0 ∧ ⁅b.basis 1, b.basis 3⁆ = 0 ∧
      ⁅b.basis 2, b.basis 3⁆ = b.basis 1

/-- Case 8 (Table 1, Row 8): abelian `ℝ⁴` with orthonormal basis and `0 < a₂ ≤ a₁`. -/
def IsCaseAbelian4 (H : Type*) [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]
    (S : H →ₗ[ℝ] H) : Prop :=
  ∃ (a₁ a₂ : ℝ), 0 < a₂ ∧ a₂ ≤ a₁ ∧
    ∃ b : FourDimAdaptedBasis H S 1 1 a₁ a₂,
      ⁅b.basis 0, b.basis 1⁆ = 0 ∧ ⁅b.basis 0, b.basis 2⁆ = 0 ∧
      ⁅b.basis 0, b.basis 3⁆ = 0 ∧ ⁅b.basis 1, b.basis 2⁆ = 0 ∧
      ⁅b.basis 1, b.basis 3⁆ = 0 ∧ ⁅b.basis 2, b.basis 3⁆ = 0

/-- Complete eight-family classification predicate for $4$-dimensional real metric Lie algebras
equipped with an invertible parallel skew-symmetric endomorphism (`[Herrera, Section 3]`). -/
def IsFourDimParallelClass (H : Type*) [TauCeti.NormedLieRing H]
    [LieAlgebra.InnerProductLieAlgebra ℝ H] (S : H →ₗ[ℝ] H) : Prop :=
  IsCaseRe2 H S ∨ IsCaseR2Aff H S ∨ IsCaseR4Lam H S ∨ IsCaseAffAff H S ∨
    IsCaseD4Half H S ∨ IsCaseD4Two H S ∨ IsCaseD4Prime H S ∨ IsCaseAbelian4 H S

end BaseFamilies

/-! ### 2. Shared Orthonormal-Frame, Basis, and Kähler Helpers -/

section SharedHelpers

variable {H : Type*} [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]

theorem orthonormal_fin4_iff (u₀ u₁ u₂ u₃ : H) :
    Orthonormal ℝ ![u₀, u₁, u₂, u₃] ↔
      (‖u₀‖ = 1 ∧ ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ‖u₃‖ = 1) ∧
      ⟪u₀, u₁⟫ = 0 ∧ ⟪u₀, u₂⟫ = 0 ∧ ⟪u₀, u₃⟫ = 0 ∧
      ⟪u₁, u₂⟫ = 0 ∧ ⟪u₁, u₃⟫ = 0 ∧ ⟪u₂, u₃⟫ = 0 := by
  constructor
  · intro hv
    exact ⟨⟨hv.1 0, hv.1 1, hv.1 2, hv.1 3⟩,
      hv.2 (i := 0) (j := 1) (by decide), hv.2 (i := 0) (j := 2) (by decide),
      hv.2 (i := 0) (j := 3) (by decide), hv.2 (i := 1) (j := 2) (by decide),
      hv.2 (i := 1) (j := 3) (by decide), hv.2 (i := 2) (j := 3) (by decide)⟩
  · rintro ⟨⟨h0, h1, h2, h3⟩, h01, h02, h03, h12, h13, h23⟩
    refine ⟨fun i ↦ by fin_cases i <;> assumption, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | assumption | rwa [real_inner_comm]

theorem orthonormal_sign_scale {u₀ u₁ u₂ u₃ : H} (hv : Orthonormal ℝ ![u₀, u₁, u₂, u₃])
    {s₀ s₁ s₂ s₃ : ℝ} (h0 : |s₀| = 1) (h1 : |s₁| = 1) (h2 : |s₂| = 1) (h3 : |s₃| = 1) :
    Orthonormal ℝ ![s₀ • u₀, s₁ • u₁, s₂ • u₂, s₃ • u₃] := by
  have h := (orthonormal_fin4_iff u₀ u₁ u₂ u₃).mp hv
  refine (orthonormal_fin4_iff _ _ _ _).mpr ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [norm_smul, real_inner_smul_left, real_inner_smul_right,
      h0, h1, h2, h3, h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2,
      h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2]

theorem orthonormal_swap_pairs {u₀ u₁ u₂ u₃ : H} (hv : Orthonormal ℝ ![u₀, u₁, u₂, u₃]) :
    Orthonormal ℝ ![u₂, u₃, u₀, u₁] := by
  have h := (orthonormal_fin4_iff u₀ u₁ u₂ u₃).mp hv
  exact (orthonormal_fin4_iff u₂ u₃ u₀ u₁).mpr ⟨⟨h.1.2.2.1, h.1.2.2.2, h.1.1, h.1.2.1⟩,
    h.2.2.2.2.2.2, by rw [real_inner_comm]; exact h.2.2.1,
    by rw [real_inner_comm]; exact h.2.2.2.2.1,
    by rw [real_inner_comm]; exact h.2.2.2.1,
    by rw [real_inner_comm]; exact h.2.2.2.2.2.1, h.2.1⟩

theorem expand_orthonormal_fin4 [FiniteDimensional ℝ H] (hdim : Module.finrank ℝ H = 4)
    {u₀ u₁ u₂ u₃ : H} (hv : Orthonormal ℝ ![u₀, u₁, u₂, u₃]) (x : H) :
    x = ⟪x, u₀⟫ • u₀ + ⟪x, u₁⟫ • u₁ + ⟪x, u₂⟫ • u₂ + ⟪x, u₃⟫ • u₃ := by
  have hsp : (Submodule.span ℝ (Set.range ![u₀, u₁, u₂, u₃]))ᗮ = ⊥ := by
    have htop : Submodule.span ℝ (Set.range ![u₀, u₁, u₂, u₃]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin, hdim])
    rw [htop, Submodule.top_orthogonal_eq_bot]
  let eb := OrthonormalBasis.mkOfOrthogonalEqBot hv hsp
  have hrep := (eb.sum_repr' x).symm
  rw [Fin.sum_univ_four] at hrep
  have heb : ∀ i, eb i = ![u₀, u₁, u₂, u₃] i := fun i ↦
    congrFun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk hv hsp) i
  have h0 : eb 0 = u₀ := heb 0
  have h1 : eb 1 = u₁ := heb 1
  have h2 : eb 2 = u₂ := heb 2
  have h3 : eb 3 = u₃ := heb 3
  rw [h0, h1, h2, h3, real_inner_comm x u₀, real_inner_comm x u₁, real_inner_comm x u₂,
    real_inner_comm x u₃] at hrep
  simpa only [add_assoc] using hrep

/-- Canonical Case 4 (`aff(ℝ) × aff(ℝ)`) constructor from an orthonormal adapted basis with
`⁅u₁, w₁⁆ = ρ₁ • w₁` (`ρ₁ > 0`), `⁅u₂, w₂⁆ = ρ₂ • w₂` (`ρ₂ > 0`), and all other brackets `0`. -/
theorem isCaseAffAff_of_orthonormal (hdim : Module.finrank ℝ H = 4)
    {S : H →ₗ[ℝ] H} {u₁ w₁ u₂ w₂ : H} {ρ₁ ρ₂ a₁ a₂ : ℝ}
    (hv : Orthonormal ℝ ![u₁, w₁, u₂, w₂])
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hs0 : S u₁ = a₁ • w₁) (hs1 : S w₁ = -a₁ • u₁)
    (hs2 : S u₂ = a₂ • w₂) (hs3 : S w₂ = -a₂ • u₂)
    (h01 : ⁅u₁, w₁⁆ = ρ₁ • w₁) (h02 : ⁅u₁, u₂⁆ = 0) (h03 : ⁅u₁, w₂⁆ = 0)
    (h12 : ⁅w₁, u₂⁆ = 0) (h13 : ⁅w₁, w₂⁆ = 0) (h23 : ⁅u₂, w₂⁆ = ρ₂ • w₂) :
    IsCaseAffAff H S := by
  have mk : ∀ {p₁ q₁ p₂ q₂ : H} {r₁ r₂ b₁ b₂ : ℝ},
      Orthonormal ℝ ![p₁, q₁, p₂, q₂] → 0 < r₁ → 0 < r₂ → r₁ ≤ r₂ →
      0 < b₁ → 0 < b₂ → (r₁ = r₂ → b₂ ≤ b₁) →
      S p₁ = b₁ • q₁ → S q₁ = -b₁ • p₁ → S p₂ = b₂ • q₂ → S q₂ = -b₂ • p₂ →
      ⁅p₁, q₁⁆ = r₁ • q₁ → ⁅p₁, p₂⁆ = 0 → ⁅p₁, q₂⁆ = 0 →
      ⁅q₁, p₂⁆ = 0 → ⁅q₁, q₂⁆ = 0 → ⁅p₂, q₂⁆ = r₂ • q₂ → IsCaseAffAff H S := by
    intro p₁ q₁ p₂ q₂ r₁ r₂ b₁ b₂ hvo hr₁ hr₂ hle hb₁ hb₂ htie
      hS0 hS1 hS2 hS3 hb01 hb02 hb03 hb12 hb13 hb23
    let t : ℝ := r₁⁻¹ ^ 2; let s : ℝ := (r₁ / r₂) ^ 2
    have ht : 0 < t := sq_pos_of_pos (inv_pos.mpr hr₁)
    have hs : 0 < s := sq_pos_of_pos (div_pos hr₁ hr₂)
    have hs1 : s ≤ 1 := by
      have hdiv : r₁ / r₂ ≤ 1 := (div_le_one hr₂).mpr hle
      nlinarith [div_nonneg hr₁.le hr₂.le]
    have hts : t * s = r₂⁻¹ ^ 2 := by dsimp only [t, s]; field_simp [hr₁.ne', hr₂.ne']
    have hs_eq : s = 1 → b₂ ≤ b₁ := fun h1 ↦ by
      have hsq : r₁ ^ 2 = r₂ ^ 2 := by
        dsimp only [s] at h1
        rw [div_pow, div_eq_one_iff_eq (sq_pos_of_pos hr₂).ne'] at h1; exact h1
      exact htie (by nlinarith)
    have hr₁' : 0 < r₁⁻¹ := inv_pos.mpr hr₁
    have hr₂' : 0 < r₂⁻¹ := inv_pos.mpr hr₂
    let bs := FourDimAdaptedBasis.ofScaledOrthonormal (S := S) (a₁ := b₁) (a₂ := b₂)
      hdim hvo hr₁' hr₂' hS0 hS1 hS2 hS3
    let bs' : FourDimAdaptedBasis H S t (t * s) b₁ b₂ :=
      { bs with
        norm_sq_two := bs.norm_sq_two.trans hts.symm
        norm_sq_three := bs.norm_sq_three.trans hts.symm }
    have hb0 : bs'.basis 0 = r₁⁻¹ • p₁ :=
      FourDimAdaptedBasis.ofScaledOrthonormal_basis_zero hdim hvo hr₁' hr₂' hS0 hS1 hS2 hS3
    have hb1 : bs'.basis 1 = r₁⁻¹ • q₁ :=
      FourDimAdaptedBasis.ofScaledOrthonormal_basis_one hdim hvo hr₁' hr₂' hS0 hS1 hS2 hS3
    have hb2 : bs'.basis 2 = r₂⁻¹ • p₂ :=
      FourDimAdaptedBasis.ofScaledOrthonormal_basis_two hdim hvo hr₁' hr₂' hS0 hS1 hS2 hS3
    have hb3 : bs'.basis 3 = r₂⁻¹ • q₂ :=
      FourDimAdaptedBasis.ofScaledOrthonormal_basis_three hdim hvo hr₁' hr₂' hS0 hS1 hS2 hS3
    refine ⟨t, s, b₁, b₂, ht, hs, hs1, hb₁, hb₂, hs_eq, bs', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hb0, hb1, smul_lie, lie_smul, hb01, smul_smul, smul_smul]; congr 1
      field_simp [hr₁.ne']
    · rw [hb0, hb2, smul_lie, lie_smul, hb02, smul_zero, smul_zero]
    · rw [hb0, hb3, smul_lie, lie_smul, hb03, smul_zero, smul_zero]
    · rw [hb1, hb2, smul_lie, lie_smul, hb12, smul_zero, smul_zero]
    · rw [hb1, hb3, smul_lie, lie_smul, hb13, smul_zero, smul_zero]
    · rw [hb2, hb3, smul_lie, lie_smul, hb23, smul_smul, smul_smul]; congr 1
      field_simp [hr₂.ne']
  by_cases hcond : ρ₁ < ρ₂ ∨ (ρ₁ = ρ₂ ∧ a₂ ≤ a₁)
  · rcases hcond with hlt | ⟨heq, ha⟩
    · exact mk hv hρ₁ hρ₂ hlt.le ha₁ ha₂ (fun h ↦ absurd h hlt.ne) hs0 hs1 hs2 hs3
        h01 h02 h03 h12 h13 h23
    · exact mk hv hρ₁ hρ₂ heq.le ha₁ ha₂ (fun _ ↦ ha) hs0 hs1 hs2 hs3 h01 h02 h03 h12 h13 h23
  · have hge : ρ₂ ≤ ρ₁ := by
      rcases lt_trichotomy ρ₁ ρ₂ with h | h | h
      · exact absurd (Or.inl h) hcond
      · exact h.ge
      · exact h.le
    have htie : ρ₂ = ρ₁ → a₁ ≤ a₂ := fun heq ↦ by
      by_contra hlt; exact hcond (Or.inr ⟨heq.symm, le_of_not_ge hlt⟩)
    exact mk (orthonormal_swap_pairs hv) hρ₂ hρ₁ hge ha₂ ha₁ htie hs2 hs3 hs0 hs1
      h23 (by rw [← lie_skew u₂ u₁, h02, neg_zero]) (by rw [← lie_skew u₂ w₁, h12, neg_zero])
      (by rw [← lie_skew w₂ u₁, h03, neg_zero]) (by rw [← lie_skew w₂ w₁, h13, neg_zero]) h01

theorem mem_derived_one (x y : H) :
    ⁅x, y⁆ ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule := by
  rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq]
  exact Submodule.subset_span ⟨x, y, rfl⟩

theorem finrank_span_singleton_le_one {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) :
    Module.finrank ℝ (ℝ ∙ v) ≤ 1 := by
  by_cases hv : v = 0
  · rw [hv, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
  · rw [finrank_span_singleton hv]

theorem eq_span_singleton_of_finrank_one [FiniteDimensional ℝ H] {W : Submodule ℝ H}
    (hW : Module.finrank ℝ W = 1) {v : H} (hvW : v ∈ W) (hv0 : v ≠ 0) : W = ℝ ∙ v :=
  (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem v W).mpr hvW)
    (by rw [finrank_span_singleton hv0, hW])).symm

theorem derived_eq_bot_of_brackets_zero [FiniteDimensional ℝ H]
    (hdim : Module.finrank ℝ H = 4) {u₀ u₁ u₂ u₃ : H} (hv : Orthonormal ℝ ![u₀, u₁, u₂, u₃])
    (h01 : ⁅u₀, u₁⁆ = 0) (h02 : ⁅u₀, u₂⁆ = 0) (h03 : ⁅u₀, u₃⁆ = 0)
    (h12 : ⁅u₁, u₂⁆ = 0) (h13 : ⁅u₁, u₃⁆ = 0) (h23 : ⁅u₂, u₃⁆ = 0) :
    (LieAlgebra.derivedSeries ℝ H 1).toSubmodule = ⊥ := by
  rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq,
    Submodule.span_eq_bot]
  rintro _ ⟨x, y, rfl⟩
  rw [expand_orthonormal_fin4 hdim hv x, expand_orthonormal_fin4 hdim hv y]
  have h10 : ⁅u₁, u₀⁆ = 0 := by rw [← lie_skew u₁ u₀, h01, neg_zero]
  have h20 : ⁅u₂, u₀⁆ = 0 := by rw [← lie_skew u₂ u₀, h02, neg_zero]
  have h30 : ⁅u₃, u₀⁆ = 0 := by rw [← lie_skew u₃ u₀, h03, neg_zero]
  have h21 : ⁅u₂, u₁⁆ = 0 := by rw [← lie_skew u₂ u₁, h12, neg_zero]
  have h31 : ⁅u₃, u₁⁆ = 0 := by rw [← lie_skew u₃ u₁, h13, neg_zero]
  have h32 : ⁅u₃, u₂⁆ = 0 := by rw [← lie_skew u₃ u₂, h23, neg_zero]
  simp [add_lie, lie_add, smul_lie, lie_smul, lie_self,
    h01, h02, h03, h12, h13, h23, h10, h20, h30, h21, h31, h32]

theorem exists_unit_mem_of_finrank_pos (W : Submodule ℝ H)
    (hpos : 0 < Module.finrank ℝ W) : ∃ v : H, v ∈ W ∧ ‖v‖ = 1 := by
  have hne : W ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖w‖⁻¹ • w, W.smul_mem _ hwW, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]

theorem inner_J_J {J : H →ₗ[ℝ] H} (hJ_skew : IsSkewSymmetric J)
    (hJ_sq : ∀ x, J (J x) = -x) (x y : H) : ⟪J x, J y⟫ = ⟪x, y⟫ := by
  rw [hJ_skew x (J y), hJ_sq y, inner_neg_right, neg_neg]

theorem norm_J {J : H →ₗ[ℝ] H} (hJ_skew : IsSkewSymmetric J)
    (hJ_sq : ∀ x, J (J x) = -x) (x : H) : ‖J x‖ = ‖x‖ := by
  have h : ‖J x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_J_J hJ_skew hJ_sq]
  nlinarith [norm_nonneg (J x), norm_nonneg x]

theorem kahler_nijenhuis [FiniteDimensional ℝ H] {J : H →ₗ[ℝ] H}
    (hJ_sq : ∀ x, J (J x) = -x) (hJ_par : IsParallelEnd J) (x y : H) :
    ⁅J x, J y⁆ - ⁅x, y⁆ - J ⁅J x, y⁆ - J ⁅x, J y⁆ = 0 := by
  have hp (a b : H) : LieAlgebra.metricLeviCivita a (J b) =
      J (LieAlgebra.metricLeviCivita a b) := by
    have h := congrArg (fun f : H →ₗ[ℝ] H ↦ f b) (hJ_par a)
    simpa [covariantDerivEnd_apply, sub_eq_zero] using h
  rw [← LieAlgebra.metricLeviCivita_sub_swap (J x) (J y),
    ← LieAlgebra.metricLeviCivita_sub_swap x y,
    ← LieAlgebra.metricLeviCivita_sub_swap (J x) y,
    ← LieAlgebra.metricLeviCivita_sub_swap x (J y)]
  simp only [map_sub, hp, hJ_sq]; abel

theorem kahler_closed [FiniteDimensional ℝ H] {J : H →ₗ[ℝ] H}
    (hJ_skew : IsSkewSymmetric J) (hJ_par : IsParallelEnd J) (x y z : H) :
    ⟪⁅x, y⁆, J z⟫ + ⟪⁅y, z⁆, J x⟫ + ⟪⁅z, x⁆, J y⟫ = 0 := by
  have hp (a b : H) : LieAlgebra.metricLeviCivita a (J b) =
      J (LieAlgebra.metricLeviCivita a b) := by
    have h := congrArg (fun f : H →ₗ[ℝ] H ↦ f b) (hJ_par a)
    simpa [covariantDerivEnd_apply, sub_eq_zero] using h
  have step (a b c : H) :
      ⟪J ⁅a, b⁆, c⟫ = -⟪J b, LieAlgebra.metricLeviCivita a c⟫ +
        ⟪J a, LieAlgebra.metricLeviCivita b c⟫ := by
    rw [← LieAlgebra.metricLeviCivita_sub_swap a b, map_sub, inner_sub_left, ← hp a b, ← hp b a]
    linarith [LieAlgebra.inner_metricLeviCivita_add a (J b) c,
      LieAlgebra.inner_metricLeviCivita_add b (J a) c]
  have hsum : ⟪J ⁅x, y⁆, z⟫ + ⟪J ⁅y, z⁆, x⟫ + ⟪J ⁅z, x⁆, y⟫ =
      ⟪J x, ⁅y, z⁆⟫ + ⟪J y, ⁅z, x⁆⟫ + ⟪J z, ⁅x, y⁆⟫ := by
    rw [step x y z, step y z x, step z x y, ← LieAlgebra.metricLeviCivita_sub_swap y z,
      ← LieAlgebra.metricLeviCivita_sub_swap z x, ← LieAlgebra.metricLeviCivita_sub_swap x y]
    simp only [inner_sub_right]; ring
  linarith [hJ_skew ⁅x, y⁆ z, hJ_skew ⁅y, z⁆ x, hJ_skew ⁅z, x⁆ y,
    real_inner_comm (J x) ⁅y, z⁆, real_inner_comm (J y) ⁅z, x⁆, real_inner_comm (J z) ⁅x, y⁆]

theorem exists_orthonormal_J_extension [FiniteDimensional ℝ H]
    (hdim : Module.finrank ℝ H = 4) {J : H →ₗ[ℝ] H}
    (hJ_skew : IsSkewSymmetric J) (hJ_sq : ∀ x, J (J x) = -x) {u : H} (hu : ‖u‖ = 1) :
    ∃ v : H, Orthonormal ℝ ![u, J u, v, J v] := by
  let P : Submodule ℝ H := Submodule.span ℝ (Set.range ![u, J u])
  have hP_orth : Orthonormal ℝ ![u, J u] := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact hu
      · simp [norm_J hJ_skew hJ_sq, hu]
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change ⟪u, J u⟫ = 0; rw [real_inner_comm]; exact hJ_skew.inner_self u
      · simp [hJ_skew.inner_self]
      · exact absurd rfl hij
  have hP_eq : Module.finrank ℝ P = 2 := by
    rw [finrank_span_eq_card hP_orth.linearIndependent, Fintype.card_fin]
  have hsum : Module.finrank ℝ P + Module.finrank ℝ Pᗮ = 4 := by
    simpa [hdim] using Submodule.finrank_add_finrank_orthogonal P
  obtain ⟨v, hvP, hv1⟩ := exists_unit_mem_of_finrank_pos Pᗮ (by omega)
  have hvu : ⟪v, u⟫ = 0 := by
    rw [real_inner_comm]; exact hvP u (Submodule.subset_span ⟨0, rfl⟩)
  have hvJu : ⟪v, J u⟫ = 0 := by
    rw [real_inner_comm]; exact hvP (J u) (Submodule.subset_span ⟨1, rfl⟩)
  refine ⟨v, (orthonormal_fin4_iff u (J u) v (J v)).mpr ⟨⟨hu, by rw [norm_J hJ_skew hJ_sq, hu], hv1,
    by rw [norm_J hJ_skew hJ_sq, hv1]⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [real_inner_comm]; exact hJ_skew.inner_self u
  · rw [real_inner_comm]; exact hvu
  · rw [real_inner_comm, hJ_skew v u, hvJu, neg_zero]
  · rw [real_inner_comm]; exact hvJu
  · rw [inner_J_J hJ_skew hJ_sq, real_inner_comm]; exact hvu
  · rw [real_inner_comm]; exact hJ_skew.inner_self v

end SharedHelpers

/-! ### 3. Solvability of $4$-Dimensional Kähler Lie Algebras and Nilpotent Derived Ideal -/

section Solvability

variable {H : Type*} [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]
  [FiniteDimensional ℝ H]

private theorem not_isKilling_of_kahler (hdim : Module.finrank ℝ H = 4)
    {J : H →ₗ[ℝ] H} (hJ_skew : IsSkewSymmetric J) (hJ_sq : ∀ x, J (J x) = -x)
    (hJ_par : IsParallelEnd J) [LieAlgebra.IsKilling ℝ H] : False := by
  let M := TrivialLieModule ℝ H ℝ
  have : FiniteDimensional ℝ M := Module.Finite.equiv (TrivialLieModule.equiv ℝ H ℝ).symm
  let e := TrivialLieModule.equiv ℝ H ℝ
  let ω : LieModule.Cohomology.twoCochain ℝ H M :=
    { val :=
        { toFun := fun x ↦
            { toFun := fun y ↦ e.symm ⟪J x, y⟫
              map_add' := fun y₁ y₂ ↦ by rw [inner_add_right, map_add]
              map_smul' := fun r y ↦ by
                rw [real_inner_smul_right, RingHom.id_apply, ← smul_eq_mul, map_smul] }
          map_add' := fun x₁ x₂ ↦ by ext y; change e.symm ⟪J (x₁ + x₂), y⟫ = _; rw [map_add,
            inner_add_left, map_add]; rfl
          map_smul' := fun r x ↦ by ext y; change e.symm ⟪J (r • x), y⟫ = _; rw [map_smul,
            real_inner_smul_left, ← smul_eq_mul, map_smul]; rfl }
      property := fun x ↦ by
        change e.symm ⟪J x, x⟫ = 0; rw [hJ_skew.inner_self x, map_zero] }
  have hω : ω ∈ LieModule.Cohomology.twoCocycle ℝ H M := by
    rw [LieModule.Cohomology.mem_twoCocycle_iff_of_trivial]
    intro x y z; apply e.injective
    have hc := kahler_closed hJ_skew hJ_par x y z
    have h3 : ⟪J y, ⁅x, z⁆⟫ = -⟪⁅z, x⁆, J y⟫ := by
      rw [← lie_skew z x, inner_neg_left, neg_neg, real_inner_comm]
    change ⟪J x, ⁅y, z⁆⟫ = ⟪J ⁅x, y⁆, z⟫ + ⟪J y, ⁅x, z⁆⟫
    linarith [hJ_skew ⁅x, y⁆ z, real_inner_comm (J x) ⁅y, z⁆]
  obtain ⟨f, hf⟩ := LieModule.Cohomology.exists_d₁₂_eq (K := ℝ) (L := H) (M := M) ⟨ω, hω⟩
  let φ : H →ₗ[ℝ] ℝ := e.toLinearMap.comp f
  have hφ (x y : H) : ⟪J x, y⟫ = -φ ⁅x, y⁆ := by
    have h1 := congrArg (fun c : LieModule.Cohomology.twoCochain ℝ H M ↦ e (c x y)) hf
    rw [LieModule.Cohomology.d₁₂_apply_apply_ofTrivial] at h1
    change e (-f ⁅x, y⁆) = e (e.symm ⟪J x, y⟫) at h1
    rw [map_neg, e.apply_symm_apply] at h1
    exact h1.symm
  have hnd := LieAlgebra.IsKilling.killingForm_nondegenerate ℝ H
  let z : H := ((killingForm ℝ H).toDual hnd).symm φ
  have hz (y : H) : killingForm ℝ H z y = φ y :=
    LinearMap.BilinForm.apply_toDual_symm_apply φ y
  have hJz (y : H) : ⟪J z, y⟫ = 0 := by
    rw [hφ z y, ← hz ⁅z, y⁆, ← LieModule.traceForm_apply_lie_apply ℝ H H z z y, lie_self,
      map_zero, LinearMap.zero_apply, neg_zero]
  have hz0 : z = 0 := by
    have h2 : J z = 0 := inner_self_eq_zero.mp (hJz (J z))
    have h3 := congrArg J h2; rw [hJ_sq z, map_zero, neg_eq_zero] at h3; exact h3
  obtain ⟨u, _, hu1⟩ := exists_unit_mem_of_finrank_pos (⊤ : Submodule ℝ H) (by simp [hdim])
  have hu0 : ⟪J u, J u⟫ = 0 := by
    rw [hφ u (J u), ← hz _, hz0, map_zero, LinearMap.zero_apply, neg_zero]
  rw [inner_J_J hJ_skew hJ_sq, real_inner_self_eq_norm_sq, hu1] at hu0; norm_num at hu0

private theorem finrank_ge_three_of_isKilling {S : Type*} [LieRing S] [LieAlgebra ℝ S]
    [FiniteDimensional ℝ S] [LieAlgebra.IsKilling ℝ S] (hpos : 0 < Module.finrank ℝ S) :
    3 ≤ Module.finrank ℝ S := by
  have hperf : LieAlgebra.derivedSeries ℝ S 1 = ⊤ :=
    TauCeti.derivedSeries_one_eq_top_of_isKilling ℝ S
  by_contra hlt
  have hle2 : Module.finrank ℝ S ≤ 2 := by omega
  interval_cases h : Module.finrank ℝ S
  · let b := Module.finBasisOfFinrankEq ℝ S h
    have hbot : LieAlgebra.derivedSeries ℝ S 1 = ⊥ := by
      rw [← LieSubmodule.toSubmodule_eq_bot, ← LieIdeal.toLieSubalgebra_toSubmodule,
        LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_eq_bot]
      rintro _ ⟨x, y, rfl⟩
      rw [← b.sum_repr x, ← b.sum_repr y, Fin.sum_univ_one, Fin.sum_univ_one,
        smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    rw [hperf] at hbot
    have h0 : Module.finrank ℝ S = 0 := by
      have : (⊤ : Submodule ℝ S) = ⊥ := by simpa using congrArg LieSubmodule.toSubmodule hbot
      rw [← finrank_top ℝ S, this, finrank_bot]
    omega
  · let b := Module.finBasisOfFinrankEq ℝ S h
    have hle : (LieAlgebra.derivedSeries ℝ S 1).toSubmodule ≤ ℝ ∙ ⁅b 0, b 1⁆ := by
      rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq,
        Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩
      rw [← b.sum_repr x, ← b.sum_repr y, Fin.sum_univ_two, Fin.sum_univ_two]
      have h10 : ⁅b 1, b 0⁆ = -⁅b 0, b 1⁆ := by rw [← lie_skew (b 1) (b 0)]
      have hcalc : ⁅(b.repr x 0) • b 0 + (b.repr x 1) • b 1,
          (b.repr y 0) • b 0 + (b.repr y 1) • b 1⁆ =
          (b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0) • ⁅b 0, b 1⁆ := by
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h10, smul_zero, zero_add,
          add_zero, smul_neg]
        module
      rw [hcalc]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hfr := Submodule.finrank_mono hle
    have htop : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ S 1).toSubmodule = 2 := by
      rw [hperf, LieSubmodule.top_toSubmodule, finrank_top, h]
    have hsp := finrank_span_singleton_le_one ⁅b 0, b 1⁆
    omega

/-- Every $4$-dimensional real Kähler metric Lie algebra is solvable. -/
theorem isSolvable_of_fourDimKahler (hdim : Module.finrank ℝ H = 4)
    {J : H →ₗ[ℝ] H} (hJ_skew : IsSkewSymmetric J) (hJ_sq : ∀ x, J (J x) = -x)
    (hJ_par : IsParallelEnd J) : LieAlgebra.IsSolvable H := by
  obtain ⟨S, hS⟩ := TauCeti.exists_leviComplement ℝ H
  have : LieAlgebra.IsKilling ℝ S :=
    LieAlgebra.isKilling_of_equiv ((LieAlgebra.radical ℝ H).quotientEquivOfIsCompl S hS)
  have hS_eq : Module.finrank ℝ S = Module.finrank ℝ S.toSubmodule := rfl
  have hsum : Module.finrank ℝ (LieAlgebra.radical ℝ H).toSubmodule +
      Module.finrank ℝ S.toSubmodule = 4 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (LieAlgebra.radical ℝ H).toSubmodule S.toSubmodule
    rw [hS.sup_eq_top, hS.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdim] at h1
    exact h1.symm
  by_cases hS0 : Module.finrank ℝ S.toSubmodule = 0
  · have hSbot : S.toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp hS0
    have hRtop : (LieAlgebra.radical ℝ H).toSubmodule = ⊤ := by
      have := hS.sup_eq_top; rwa [hSbot, sup_bot_eq] at this
    have hR : LieAlgebra.radical ℝ H = ⊤ :=
      (LieSubmodule.toSubmodule_inj _ _).mp (by simpa using hRtop)
    have hsolv : LieAlgebra.IsSolvable (⊤ : LieIdeal ℝ H) :=
      hR ▸ (inferInstance : LieAlgebra.IsSolvable (LieAlgebra.radical ℝ H))
    exact (LieAlgebra.solvable_iff_equiv_solvable LieIdeal.topEquiv).mp hsolv
  · have hSge3 : 3 ≤ Module.finrank ℝ S := finrank_ge_three_of_isKilling (Nat.pos_of_ne_zero hS0)
    have hS34 : Module.finrank ℝ S = 3 ∨ Module.finrank ℝ S = 4 := by omega
    rcases hS34 with hS3 | hS4
    · exfalso
      have hR1 : Module.finrank ℝ (LieAlgebra.radical ℝ H).toSubmodule = 1 := by omega
      obtain ⟨z, hzR, hz1⟩ := exists_unit_mem_of_finrank_pos
        (LieAlgebra.radical ℝ H).toSubmodule (by omega)
      have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz1
      have hRspan : (LieAlgebra.radical ℝ H).toSubmodule = ℝ ∙ z :=
        eq_span_singleton_of_finrank_one hR1 hzR hz0
      have hSz (s : S) : ⁅(s : H), z⁆ = 0 := by
        let χ : S →ₗ[ℝ] ℝ :=
          { toFun := fun x ↦ ⟪⁅(x : H), z⁆, z⟫
            map_add' := fun x₁ x₂ ↦ by simp [add_lie, inner_add_left]
            map_smul' := fun r x ↦ by simp [smul_lie, real_inner_smul_left] }
        have hχ (x : S) : ⁅(x : H), z⁆ = χ x • z := by
          have hmem : ⁅(x : H), z⁆ ∈ ℝ ∙ z := by
            rw [← hRspan]; exact (LieAlgebra.radical ℝ H).lie_mem hzR
          obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
          have hr' : χ x = r := by
            simp only [χ, LinearMap.coe_mk, AddHom.coe_mk, ← hr, real_inner_smul_left,
              real_inner_self_eq_norm_sq, hz1, one_pow, mul_one]
          rw [hr', hr]
        have hχbr (x y : S) : χ ⁅x, y⁆ = 0 := by
          have h1 : ⁅((⁅x, y⁆ : S) : H), z⁆ =
              ⁅(x : H), ⁅(y : H), z⁆⁆ - ⁅(y : H), ⁅(x : H), z⁆⁆ := lie_lie (x : H) (y : H) z
          rw [hχ ⁅x, y⁆, hχ y, hχ x, lie_smul, lie_smul, hχ x, hχ y, smul_smul, smul_smul,
            mul_comm (χ y) (χ x), sub_self] at h1
          exact (smul_eq_zero.mp h1).resolve_right hz0
        have hs : s ∈ (LieAlgebra.derivedSeries ℝ S 1).toSubmodule := by
          rw [TauCeti.derivedSeries_one_eq_top_of_isKilling ℝ S]; trivial
        rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq] at hs
        have hχ0 : χ s = 0 := by
          induction hs using Submodule.span_induction with
          | mem w hw => obtain ⟨x, y, rfl⟩ := hw; exact hχbr x y
          | zero => simp
          | add u v _ _ hu hv => simp [hu, hv]
          | smul r u _ hu => simp [hu]
        rw [hχ s, hχ0, zero_smul]
      have hJz_orth : J z ∈ S.toSubmoduleᗮ := by
        intro s hs
        have hperp : ∀ w : S, w ∈ Submodule.span ℝ {b | ∃ x y : S, ⁅x, y⁆ = b} →
            ⟪(w : H), J z⟫ = 0 := by
          intro w hw
          induction hw using Submodule.span_induction with
          | mem b hb =>
            obtain ⟨x, y, rfl⟩ := hb
            have hc := kahler_closed hJ_skew hJ_par (x : H) (y : H) z
            have hzx : ⁅z, (x : H)⁆ = 0 := by rw [← lie_skew z (x : H), hSz x, neg_zero]
            have hyz : ⁅(y : H), z⁆ = 0 := hSz y
            simp only [hzx, hyz, inner_zero_left, add_zero] at hc
            exact hc
          | zero => simp
          | add u v _ _ hu hv => simp [inner_add_left, hu, hv]
          | smul r u _ hu => simp [real_inner_smul_left, hu]
        have hs' : (⟨s, hs⟩ : S) ∈ (LieAlgebra.derivedSeries ℝ S 1).toSubmodule := by
          rw [TauCeti.derivedSeries_one_eq_top_of_isKilling ℝ S]; trivial
        rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq] at hs'
        exact hperp ⟨s, hs⟩ hs'
      have hSorth1 : Module.finrank ℝ S.toSubmoduleᗮ = 1 := by
        have h1 := Submodule.finrank_add_finrank_orthogonal S.toSubmodule; omega
      have hJz0 : J z ≠ 0 := fun h ↦
        hz0 (by have := congrArg J h; rw [hJ_sq z, map_zero, neg_eq_zero] at this; exact this)
      have hSorth_eq : S.toSubmoduleᗮ = ℝ ∙ J z :=
        eq_span_singleton_of_finrank_one hSorth1 hJz_orth hJz0
      have hzS : z ∈ S.toSubmodule := by
        rw [← S.toSubmodule.orthogonal_orthogonal]
        intro w hw; rw [hSorth_eq, Submodule.mem_span_singleton] at hw
        obtain ⟨r, rfl⟩ := hw; rw [real_inner_smul_left, hJ_skew.inner_self z, mul_zero]
      have hbot : z ∈ (LieAlgebra.radical ℝ H).toSubmodule ⊓ S.toSubmodule := ⟨hzR, hzS⟩
      rw [hS.inf_eq_bot, Submodule.mem_bot] at hbot; exact hz0 hbot
    · exfalso
      have hStop : S.toSubmodule = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [← hS_eq, hS4, hdim])
      have hStop' : S = ⊤ := by ext x; change x ∈ S.toSubmodule ↔ True; simp [hStop]
      have : LieAlgebra.IsKilling ℝ (⊤ : LieSubalgebra ℝ H) :=
        hStop' ▸ (inferInstance : LieAlgebra.IsKilling ℝ S)
      have : LieAlgebra.IsKilling ℝ H :=
        LieAlgebra.isKilling_of_equiv (LieSubalgebra.topEquiv (R := ℝ) (L := H))
      exact not_isKilling_of_kahler hdim hJ_skew hJ_sq hJ_par

/-- The derived ideal of a $4$-dimensional solvable Lie algebra has dimension at most $3$. -/
theorem finrank_derivedSeries_one_le_three (hdim : Module.finrank ℝ H = 4)
    [LieAlgebra.IsSolvable H] :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule ≤ 3 := by
  have hle : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule ≤ 4 := by
    rw [← hdim]; exact Submodule.finrank_le _
  by_contra hgt
  have h4 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule = 4 := by omega
  have htop : (LieAlgebra.derivedSeries ℝ H 1).toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (h4.trans hdim.symm)
  have hd1 : LieAlgebra.derivedSeries ℝ H 1 = ⊤ :=
    (LieSubmodule.toSubmodule_inj _ _).mp (by simpa using htop)
  have hall : ∀ k : ℕ, LieAlgebra.derivedSeries ℝ H k = ⊤ := fun k ↦ by
    induction k with
    | zero => exact LieAlgebra.derivedSeries_def ℝ H 0 ▸ LieAlgebra.derivedSeriesOfIdeal_zero _ _ _
    | succ k ih =>
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        ← LieAlgebra.derivedSeries_def, ih]
      simpa [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero] using hd1
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable (R := ℝ) (L := H)
  rw [hall k] at hk
  have h0 : Module.finrank ℝ H = 0 := by
    have : (⊤ : Submodule ℝ H) = ⊥ := by simpa using congrArg LieSubmodule.toSubmodule hk
    rw [← finrank_top ℝ H, this, finrank_bot]
  omega

private theorem exists_nonzero_mem_center_of_isNilpotent {D : Type*} [LieRing D]
    [LieAlgebra ℝ D] [LieRing.IsNilpotent D]
    (hpos : 0 < Module.finrank ℝ D) :
    ∃ z : D, z ≠ 0 ∧ ∀ x : D, ⁅x, z⁆ = 0 := by
  classical
  have hnil : ∃ k, LieModule.lowerCentralSeries ℝ D D k = ⊥ :=
    (LieModule.isNilpotent_iff ℝ D D).mp inferInstance
  let k := Nat.find hnil
  have hk : LieModule.lowerCentralSeries ℝ D D k = ⊥ := Nat.find_spec hnil
  have hk0 : k ≠ 0 := fun h0 ↦ by
    rw [h0, LieModule.lowerCentralSeries_zero] at hk
    have : Module.finrank ℝ D = 0 := by
      have h' : (⊤ : Submodule ℝ D) = ⊥ := by simpa using congrArg LieSubmodule.toSubmodule hk
      rw [← finrank_top ℝ D, h', finrank_bot]
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hmne : LieModule.lowerCentralSeries ℝ D D m ≠ ⊥ := Nat.find_min hnil (by omega)
  have hmne' : (LieModule.lowerCentralSeries ℝ D D m).toSubmodule ≠ ⊥ := fun h ↦
    hmne ((LieSubmodule.toSubmodule_inj _ _).mp (by simpa using h))
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmne'
  refine ⟨z, hz0, fun x ↦ ?_⟩
  have hmem : ⁅x, z⁆ ∈ LieModule.lowerCentralSeries ℝ D D m.succ := by
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hz
  rw [← hm, hk] at hmem; exact hmem

/-- Every $2$-dimensional nilpotent real Lie algebra is abelian. -/
theorem nilpotent_dim_two_abelian {D : Type*} [LieRing D] [LieAlgebra ℝ D]
    [FiniteDimensional ℝ D] [LieRing.IsNilpotent D] (hdim : Module.finrank ℝ D = 2) :
    ∀ x y : D, ⁅x, y⁆ = 0 := by
  obtain ⟨z, hz0, hz⟩ := exists_nonzero_mem_center_of_isNilpotent (D := D) (by omega)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (ℝ ∙ z)
  have hW1 : Module.finrank ℝ W = 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ z) W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdim,
      finrank_span_singleton hz0] at h1; omega
  have hWne : W ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hW1; exact absurd hW1 (by decide)
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  have hWsp : W = ℝ ∙ w :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem w W).mpr hwW)
      (by rw [finrank_span_singleton hw0, hW1])).symm
  have hdecomp (u : D) : ∃ a b : ℝ, u = a • z + b • w := by
    have hu : u ∈ (ℝ ∙ z) ⊔ W := by rw [hW.sup_eq_top]; trivial
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    rw [hWsp] at hu₂; obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
    exact ⟨a, b, rfl⟩
  intro x y; obtain ⟨a₁, b₁, rfl⟩ := hdecomp x; obtain ⟨a₂, b₂, rfl⟩ := hdecomp y
  have hzw : ⁅z, w⁆ = 0 := by rw [← lie_skew z w, hz w, neg_zero]
  simp [add_lie, lie_add, smul_lie, lie_smul, lie_self, hz, hzw]

/-- Every $3$-dimensional nilpotent ideal `D` of `H` is either abelian or Heisenberg
with a $1$-dimensional characteristic commutator ideal `ℝ ∙ z ⊆ center(D)`. -/
theorem nilpotent_dim_three_dichotomy {D : LieIdeal ℝ H} [LieRing.IsNilpotent D]
    (hdim : Module.finrank ℝ D.toSubmodule = 3) :
    (∀ u ∈ D.toSubmodule, ∀ v ∈ D.toSubmodule, ⁅u, v⁆ = 0) ∨
    (∃ z : H, z ∈ D.toSubmodule ∧ ‖z‖ = 1 ∧ (∀ u ∈ D.toSubmodule, ⁅u, z⁆ = 0) ∧
      (∀ u ∈ D.toSubmodule, ∀ v ∈ D.toSubmodule, ∃ r : ℝ, ⁅u, v⁆ = r • z) ∧
      (∃ u ∈ D.toSubmodule, ∃ v ∈ D.toSubmodule, ⁅u, v⁆ ≠ 0) ∧
      (∀ x : H, ∃ κ : ℝ, ⁅x, z⁆ = κ • z)) := by
  have hdimD : Module.finrank ℝ D = 3 := hdim
  obtain ⟨z₀, hz₀ne, hz₀⟩ := exists_nonzero_mem_center_of_isNilpotent (D := D) (by omega)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (ℝ ∙ z₀)
  have hW2 : Module.finrank ℝ W = 2 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ z₀) W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdimD,
      finrank_span_singleton hz₀ne] at h1; omega
  let bW := Module.finBasisOfFinrankEq ℝ W hW2
  let x₀ : D := (bW 0 : D); let y₀ : D := (bW 1 : D)
  have hdecomp (u : D) : ∃ a b c : ℝ, u = a • z₀ + b • x₀ + c • y₀ := by
    have hu : u ∈ (ℝ ∙ z₀) ⊔ W := by rw [hW.sup_eq_top]; trivial
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    have h2 : (⟨u₂, hu₂⟩ : W) = bW.repr ⟨u₂, hu₂⟩ 0 • bW 0 + bW.repr ⟨u₂, hu₂⟩ 1 • bW 1 := by
      have h := (bW.sum_repr ⟨u₂, hu₂⟩).symm; rwa [Fin.sum_univ_two] at h
    have h2' : u₂ = bW.repr ⟨u₂, hu₂⟩ 0 • x₀ + bW.repr ⟨u₂, hu₂⟩ 1 • y₀ := congrArg Subtype.val h2
    exact ⟨a, bW.repr ⟨u₂, hu₂⟩ 0, bW.repr ⟨u₂, hu₂⟩ 1,
      by simpa only [add_assoc] using congrArg (a • z₀ + ·) h2'⟩
  have hbr (u v : D) : ∃ r : ℝ, ⁅u, v⁆ = r • ⁅x₀, y₀⁆ := by
    obtain ⟨a₁, b₁, c₁, rfl⟩ := hdecomp u; obtain ⟨a₂, b₂, c₂, rfl⟩ := hdecomp v
    have hzx : ⁅z₀, x₀⁆ = 0 := by rw [← lie_skew z₀ x₀, hz₀ x₀, neg_zero]
    have hzy : ⁅z₀, y₀⁆ = 0 := by rw [← lie_skew z₀ y₀, hz₀ y₀, neg_zero]
    have hyx : ⁅y₀, x₀⁆ = -⁅x₀, y₀⁆ := by rw [← lie_skew y₀ x₀]
    refine ⟨b₁ * c₂ - c₁ * b₂, ?_⟩
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hz₀, hzx, hzy, hyx,
      smul_zero, add_zero, zero_add, smul_neg]
    module
  by_cases hw0 : ⁅x₀, y₀⁆ = 0
  · left; intro u hu v hv
    obtain ⟨r, hr⟩ := hbr ⟨u, hu⟩ ⟨v, hv⟩
    rw [hw0, smul_zero] at hr; exact congrArg Subtype.val hr
  · right
    have hwH : ((⁅x₀, y₀⁆ : D) : H) ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
    let z : H := ‖((⁅x₀, y₀⁆ : D) : H)‖⁻¹ • ((⁅x₀, y₀⁆ : D) : H)
    have hzD : z ∈ D.toSubmodule := D.toSubmodule.smul_mem _ (⁅x₀, y₀⁆).property
    have hz1 : ‖z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwH)]
    have hspan_br (u : H) (hu : u ∈ D.toSubmodule) (v : H) (hv : v ∈ D.toSubmodule) :
        ∃ r : ℝ, ⁅u, v⁆ = r • z := by
      obtain ⟨r, hr⟩ := hbr ⟨u, hu⟩ ⟨v, hv⟩
      refine ⟨r * ‖((⁅x₀, y₀⁆ : D) : H)‖, ?_⟩
      have hr' : ⁅u, v⁆ = r • ((⁅x₀, y₀⁆ : D) : H) := congrArg Subtype.val hr
      rw [hr', smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hwH), mul_one]
    have hideal (x : H) : ∃ κ : ℝ, ⁅x, z⁆ = κ • z := by
      obtain ⟨r₁, hr₁⟩ := hspan_br _ (D.lie_mem x₀.property) _ y₀.property
      obtain ⟨r₂, hr₂⟩ := hspan_br _ x₀.property _ (D.lie_mem y₀.property)
      refine ⟨‖((⁅x₀, y₀⁆ : D) : H)‖⁻¹ * (r₁ + r₂), ?_⟩
      change ⁅x, ‖((⁅x₀, y₀⁆ : D) : H)‖⁻¹ • ⁅(x₀ : H), (y₀ : H)⁆⁆ = _
      rw [lie_smul, leibniz_lie x (x₀ : H) (y₀ : H), hr₁, hr₂, ← add_smul, smul_smul]
    have hcent (u : H) (hu : u ∈ D.toSubmodule) : ⁅u, z⁆ = 0 := by
      obtain ⟨κ, hκ⟩ := hideal u
      obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff ℝ D D).mp inferInstance
      let uD : D := ⟨u, hu⟩; let zD : D := ⟨z, hzD⟩
      have hpow : ∀ n : ℕ, κ ^ n • zD ∈ LieModule.lowerCentralSeries ℝ D D n := fun n ↦ by
        induction n with
        | zero => rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top _
        | succ n ih =>
          rw [LieModule.lowerCentralSeries_succ]
          have hstep : ⁅uD, κ ^ n • zD⁆ = κ ^ (n + 1) • zD := Subtype.ext (by
            change ⁅u, κ ^ n • z⁆ = κ ^ (n + 1) • z
            rw [lie_smul, hκ, smul_smul, ← pow_succ])
          rw [← hstep]; exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top uD) ih
      have h0 : κ ^ k • zD = 0 := by
        have hm := hpow k; rw [hk] at hm; exact hm
      have h0' : κ ^ k • z = 0 := congrArg Subtype.val h0
      have hκ0 : κ = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0').resolve_right (fun h ↦ by
        simp [h] at hz1))
      rw [hκ, hκ0, zero_smul]
    exact ⟨z, hzD, hz1, hcent, hspan_br, ⟨x₀, x₀.property, y₀, y₀.property, hwH⟩, hideal⟩

end Solvability

/-! ### 4. $4$-Dimensional Kähler Classification for $\dim [\mathfrak{h}, \mathfrak{h}] \le 2$ -/

section KahlerLowDerived

variable {H : Type*} [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]
  [FiniteDimensional ℝ H]

/-- Subcase `dim [H, H] = 0`: abelian `ℝ⁴` (Case 8). -/
theorem kahler_dim_derived_zero (hdim : Module.finrank ℝ H = 4)
    {J : H →ₗ[ℝ] H} (hJ_skew : IsSkewSymmetric J) (hJ_sq : ∀ x, J (J x) = -x)
    {c : ℝ} (hc : 0 < c)
    (hd0 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule = 0) :
    IsCaseAbelian4 H (c • J) := by
  have hbot := Submodule.finrank_eq_zero.mp hd0
  have hlie0 (x y : H) : ⁅x, y⁆ = 0 := by
    have := mem_derived_one x y; rwa [hbot, Submodule.mem_bot] at this
  obtain ⟨u, _, hu1⟩ := exists_unit_mem_of_finrank_pos (⊤ : Submodule ℝ H) (by simp [hdim])
  obtain ⟨v, hv⟩ := exists_orthonormal_J_extension hdim hJ_skew hJ_sq hu1
  let b := FourDimAdaptedBasis.ofScaledOrthonormal (S := c • J) (a₁ := c) (a₂ := c)
    hdim hv one_pos one_pos (by simp) (by simp [hJ_sq]) (by simp) (by simp [hJ_sq])
  exact ⟨c, c, hc, le_rfl, by simpa using b, hlie0 _ _, hlie0 _ _, hlie0 _ _, hlie0 _ _,
    hlie0 _ _, hlie0 _ _⟩

/-- Subcase `dim [H, H] = 1`: `ℝ² × aff(ℝ)` (Case 2). -/
theorem kahler_dim_derived_one (hdim : Module.finrank ℝ H = 4)
    {J : H →ₗ[ℝ] H} (hJ_skew : IsSkewSymmetric J) (hJ_sq : ∀ x, J (J x) = -x)
    (hJ_par : IsParallelEnd J) {c : ℝ} (hc : 0 < c)
    (hd1 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule = 1) :
    IsCaseR2Aff H (c • J) := by
  let D := (LieAlgebra.derivedSeries ℝ H 1).toSubmodule
  obtain ⟨f₂, hf₂D, hf₂1⟩ := exists_unit_mem_of_finrank_pos D (by dsimp only [D]; omega)
  have hDsp : D = ℝ ∙ f₂ := eq_span_singleton_of_finrank_one hd1 hf₂D (fun h ↦ by simp [h] at hf₂1)
  have hbr_eq (x y : H) : ⁅x, y⁆ = ⟪⁅x, y⁆, f₂⟫ • f₂ := by
    have hmem : ⁅x, y⁆ ∈ ℝ ∙ f₂ := by rw [← hDsp]; exact mem_derived_one x y
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have hr' : ⟪⁅x, y⁆, f₂⟫ = r := by
      rw [← hr, real_inner_smul_left, real_inner_self_eq_norm_sq, hf₂1, one_pow, mul_one]
    rw [hr', hr]
  let e₂ : H := -J f₂
  have hJe₂ : J e₂ = f₂ := by simp [e₂, hJ_sq]
  have hJf₂ : J f₂ = -e₂ := by rw [← hJe₂, hJ_sq]
  obtain ⟨e₁, hv'⟩ := exists_orthonormal_J_extension hdim hJ_skew hJ_sq
    (show ‖e₂‖ = 1 by simp [e₂, norm_J hJ_skew hJ_sq, hf₂1])
  let f₁ : H := J e₁
  have hv_ord : Orthonormal ℝ ![e₁, f₁, e₂, f₂] := by
    rw [hJe₂] at hv'; exact orthonormal_swap_pairs hv'
  have h_orth := (orthonormal_fin4_iff e₁ f₁ e₂ f₂).mp hv_ord
  have hDorth (x : H) (hx : ⟪f₂, x⟫ = 0) (y z : H) : ⟪⁅y, z⁆, x⟫ = 0 := by
    rw [hbr_eq y z, real_inner_smul_left, hx, mul_zero]
  have h_nj (x y : H) : ⁅J x, J y⁆ = ⁅x, y⁆ ∧ ⁅J x, y⁆ + ⁅x, J y⁆ = 0 := by
    have h1 : ⁅J x, J y⁆ - ⁅x, y⁆ = J (⁅J x, y⁆ + ⁅x, J y⁆) := by
      rw [map_add]; exact sub_eq_zero.mp (by rw [← kahler_nijenhuis hJ_sq hJ_par x y]; abel)
    have hlhs : ⟪⁅J x, J y⁆ - ⁅x, y⁆, e₂⟫ = 0 := by
      rw [inner_sub_left, hDorth e₂ (by rw [real_inner_comm]; exact h_orth.2.2.2.2.2.2),
        hDorth e₂ (by rw [real_inner_comm]; exact h_orth.2.2.2.2.2.2), sub_self]
    rw [h1, hJ_skew, hJe₂, inner_add_left] at hlhs
    have h2 : ⁅J x, y⁆ + ⁅x, J y⁆ = 0 := by
      rw [hbr_eq (J x) y, hbr_eq x (J y), ← add_smul, show ⟪⁅J x, y⁆, f₂⟫ + ⟪⁅x, J y⁆, f₂⟫ = 0 by
        linarith, zero_smul]
    rw [h2, map_zero, sub_eq_zero] at h1; exact ⟨h1, h2⟩
  have h_e1f1 : ⁅e₁, f₁⁆ = 0 := by
    have hc0 := kahler_closed hJ_skew hJ_par e₁ f₁ e₂
    rw [hJe₂, show J f₁ = -e₁ from hJ_sq e₁, inner_neg_right,
      hDorth f₁ (by rw [real_inner_comm]; exact h_orth.2.2.2.2.2.1),
      hDorth e₁ (by rw [real_inner_comm]; exact h_orth.2.2.2.1)] at hc0
    rw [hbr_eq e₁ f₁, show ⟪⁅e₁, f₁⁆, f₂⟫ = 0 by linarith, zero_smul]
  have h_e1f2 : ⁅e₁, f₂⁆ = 0 := by
    have hc0 := kahler_closed hJ_skew hJ_par e₁ f₂ e₂
    rw [hJe₂, hJf₂, inner_neg_right,
      hDorth f₁ (by rw [real_inner_comm]; exact h_orth.2.2.2.2.2.1),
      hDorth e₂ (by rw [real_inner_comm]; exact h_orth.2.2.2.2.2.2)] at hc0
    rw [hbr_eq e₁ f₂, show ⟪⁅e₁, f₂⁆, f₂⟫ = 0 by linarith, zero_smul]
  have h_f1f2 : ⁅f₁, f₂⁆ = 0 := by
    have hc0 := kahler_closed hJ_skew hJ_par f₁ f₂ e₂
    rw [hJe₂, show J f₁ = -e₁ from hJ_sq e₁, hJf₂, inner_neg_right, inner_neg_right,
      hDorth e₁ (by rw [real_inner_comm]; exact h_orth.2.2.2.1),
      hDorth e₂ (by rw [real_inner_comm]; exact h_orth.2.2.2.2.2.2)] at hc0
    rw [hbr_eq f₁ f₂, show ⟪⁅f₁, f₂⁆, f₂⟫ = 0 by linarith, zero_smul]
  have h_e1e2 : ⁅e₁, e₂⁆ = 0 := by
    have := (h_nj e₁ e₂).1; rw [hJe₂, h_f1f2] at this; exact this.symm
  have h_f1e2 : ⁅f₁, e₂⁆ = 0 := by
    have := (h_nj e₁ e₂).2; rw [hJe₂, h_e1f2, add_zero] at this; exact this
  set q : ℝ := ⟪⁅e₂, f₂⁆, f₂⟫
  have hq0 : q ≠ 0 := fun hq ↦ by
    have hbot := derived_eq_bot_of_brackets_zero hdim hv_ord h_e1f1 h_e1e2 h_e1f2 h_f1e2 h_f1f2
      (by rw [hbr_eq e₂ f₂]; change q • f₂ = 0; rw [hq, zero_smul])
    rw [hbot, finrank_bot] at hd1; exact absurd hd1 (by decide)
  let σ : ℝ := if 0 < q then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ2 : σ * σ = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσq : 0 < σ * q := by
    dsimp only [σ]; split_ifs with h
    · linarith
    · have : q < 0 := lt_of_le_of_ne (not_lt.mp h) hq0; linarith
  have hv_fin := orthonormal_sign_scale hv_ord (by norm_num : |(1 : ℝ)| = 1)
    (by norm_num : |(1 : ℝ)| = 1) hσ_abs hσ_abs
  let r : ℝ := (σ * q)⁻¹
  have hr : 0 < r := inv_pos.mpr hσq
  let b := FourDimAdaptedBasis.ofScaledOrthonormal (S := c • J) (a₁ := c) (a₂ := c)
    hdim hv_fin hr hr (by simp [f₁]) (by simp [f₁, hJ_sq])
    (by change (c • J) (σ • e₂) = c • (σ • f₂)
        simp only [map_smul, LinearMap.smul_apply, hJe₂]; rw [smul_comm])
    (by change (c • J) (σ • f₂) = -c • (σ • e₂)
        simp only [map_smul, LinearMap.smul_apply, hJf₂, smul_neg, neg_smul]; rw [smul_comm])
  refine ⟨r ^ 2, c, c, sq_pos_of_pos hr, hc, hc, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [b, smul_lie, lie_smul, h_e1f1]
  · simp [b, smul_lie, lie_smul, h_e1e2]
  · simp [b, smul_lie, lie_smul, h_e1f2]
  · simp [b, smul_lie, lie_smul, h_f1e2]
  · simp [b, smul_lie, lie_smul, h_f1f2]
  · rw [FourDimAdaptedBasis.ofScaledOrthonormal_basis_two,
      FourDimAdaptedBasis.ofScaledOrthonormal_basis_three]
    change ⁅r • (σ • e₂), r • (σ • f₂)⁆ = r • (σ • f₂)
    rw [smul_lie, lie_smul, smul_lie, lie_smul, hbr_eq e₂ f₂]
    change r • r • σ • σ • q • f₂ = r • (σ • f₂)
    simp only [smul_smul]; congr 1
    dsimp only [r]; field_simp [hσq.ne']

/-- Subcase `dim [H, H] = 2` with `J([H, H]) = [H, H]`: `ℝ × e(2)` (Case 1). -/
theorem kahler_dim_derived_two_inv (hdim : Module.finrank ℝ H = 4)
    {J : H →ₗ[ℝ] H} (hJ_skew : IsSkewSymmetric J) (hJ_sq : ∀ x, J (J x) = -x)
    (hJ_par : IsParallelEnd J) {c : ℝ} (hc : 0 < c)
    (hd2 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule = 2)
    (hDab : ∀ u ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule,
      ∀ v ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule, ⁅u, v⁆ = 0)
    (hJinv : ∀ u ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule,
      J u ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule) :
    IsCaseRe2 H (c • J) := by
  let D := (LieAlgebra.derivedSeries ℝ H 1).toSubmodule
  obtain ⟨u₂, hu₂D, hu₂1⟩ := exists_unit_mem_of_finrank_pos D (by dsimp only [D]; omega)
  let v₂ : H := J u₂
  have hv₂D : v₂ ∈ D := hJinv u₂ hu₂D
  have hv₂1 : ‖v₂‖ = 1 := by rw [norm_J hJ_skew hJ_sq, hu₂1]
  have huv₂ : ⟪u₂, v₂⟫ = 0 := by rw [real_inner_comm]; exact hJ_skew.inner_self u₂
  have hDorth_dim : Module.finrank ℝ Dᗮ = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal D; rw [hd2, hdim] at h1; omega
  obtain ⟨u₁, hu₁O, hu₁1⟩ := exists_unit_mem_of_finrank_pos Dᗮ (by omega)
  let v₁ : H := J u₁
  have hv₁O : v₁ ∈ Dᗮ := fun w hw ↦ by
    have h0 : ⟪J w, u₁⟫ = 0 := hu₁O (J w) (hJinv w hw)
    rw [real_inner_comm, hJ_skew u₁ w, real_inner_comm (J w) u₁, h0, neg_zero]
  have hv_ord : Orthonormal ℝ ![u₁, v₁, u₂, v₂] :=
    (orthonormal_fin4_iff u₁ v₁ u₂ v₂).mpr
      ⟨⟨hu₁1, by rw [norm_J hJ_skew hJ_sq, hu₁1], hu₂1, hv₂1⟩,
      by rw [real_inner_comm]; exact hJ_skew.inner_self u₁,
      by rw [real_inner_comm]; exact hu₁O u₂ hu₂D, by rw [real_inner_comm]; exact hu₁O v₂ hv₂D,
      by rw [real_inner_comm]; exact hv₁O u₂ hu₂D,
      by rw [real_inner_comm]; exact hv₁O v₂ hv₂D, huv₂⟩
  have hDexp (w : H) (hw : w ∈ D) : w = ⟪w, u₂⟫ • u₂ + ⟪w, v₂⟫ • v₂ := by
    have h := expand_orthonormal_fin4 hdim hv_ord w
    rw [hu₁O w hw, hv₁O w hw] at h; simpa using h
  have h_u1v1 : ⁅u₁, v₁⁆ = 0 := by
    have h1 := kahler_closed hJ_skew hJ_par u₁ v₁ u₂
    have h2 := kahler_closed hJ_skew hJ_par u₁ v₁ v₂
    rw [show J v₁ = -u₁ from hJ_sq u₁, inner_neg_right, hv₁O _ (mem_derived_one _ _),
      hu₁O _ (mem_derived_one _ _)] at h1 h2
    rw [show J v₂ = -u₂ from hJ_sq u₂, inner_neg_right] at h2
    have h3 := hDexp ⁅u₁, v₁⁆ (mem_derived_one _ _)
    rw [show ⟪⁅u₁, v₁⁆, u₂⟫ = 0 by linarith, show ⟪⁅u₁, v₁⁆, v₂⟫ = 0 by linarith] at h3
    simpa using h3
  set a : ℝ := ⟪⁅u₁, u₂⁆, u₂⟫; set b : ℝ := ⟪⁅u₁, v₂⁆, u₂⟫; set c₁ : ℝ := ⟪⁅u₁, u₂⁆, v₂⟫
  set p : ℝ := ⟪⁅v₁, u₂⁆, u₂⟫; set q : ℝ := ⟪⁅v₁, v₂⁆, u₂⟫; set r : ℝ := ⟪⁅v₁, u₂⁆, v₂⟫
  have htr1 : ⟪⁅u₁, v₂⁆, v₂⟫ = -a := by
    have hc0 := kahler_closed hJ_skew hJ_par u₁ u₂ v₂
    rw [hDab u₂ hu₂D v₂ hv₂D, inner_zero_left, show J v₂ = -u₂ from hJ_sq u₂, inner_neg_right,
      ← lie_skew v₂ u₁, inner_neg_left] at hc0; linarith
  have htr2 : ⟪⁅v₁, v₂⁆, v₂⟫ = -p := by
    have hc0 := kahler_closed hJ_skew hJ_par v₁ u₂ v₂
    rw [hDab u₂ hu₂D v₂ hv₂D, inner_zero_left, show J v₂ = -u₂ from hJ_sq u₂, inner_neg_right,
      ← lie_skew v₂ v₁, inner_neg_left] at hc0; linarith
  have heq1 : ⁅u₁, u₂⁆ = a • u₂ + c₁ • v₂ := hDexp _ (mem_derived_one _ _)
  have heq2 : ⁅u₁, v₂⁆ = b • u₂ + (-a) • v₂ := by
    have h := hDexp ⁅u₁, v₂⁆ (mem_derived_one _ _); rwa [htr1] at h
  have heq3 : ⁅v₁, u₂⁆ = p • u₂ + r • v₂ := hDexp _ (mem_derived_one _ _)
  have heq4 : ⁅v₁, v₂⁆ = q • u₂ + (-p) • v₂ := by
    have h := hDexp ⁅v₁, v₂⁆ (mem_derived_one _ _); rwa [htr2] at h
  have hv₂u₂ : ⟪v₂, u₂⟫ = 0 := by rw [real_inner_comm]; exact huv₂
  have hN := kahler_nijenhuis hJ_sq hJ_par u₁ u₂
  change ⁅v₁, v₂⁆ - ⁅u₁, u₂⁆ - J ⁅v₁, u₂⁆ - J ⁅u₁, v₂⁆ = 0 at hN
  rw [heq4, heq1, heq3, heq2] at hN
  simp only [map_add, map_smul, show J v₂ = -u₂ from hJ_sq u₂, smul_neg] at hN
  have hNu2 := congrArg (fun w ↦ ⟪w, u₂⟫) hN
  have hNv2 := congrArg (fun w ↦ ⟪w, v₂⟫) hN
  simp only [inner_zero_left, inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hu₂1, hv₂1, huv₂, hv₂u₂, show J u₂ = v₂ from rfl] at hNu2 hNv2
  have hJ1 : ⁅u₁, ⁅v₁, u₂⁆⁆ = ⁅v₁, ⁅u₁, u₂⁆⁆ := by
    have h := leibniz_lie u₁ v₁ u₂; rw [h_u1v1, zero_lie, zero_add] at h; exact h
  have hJ2 : ⁅u₁, ⁅v₁, v₂⁆⁆ = ⁅v₁, ⁅u₁, v₂⁆⁆ := by
    have h := leibniz_lie u₁ v₁ v₂; rw [h_u1v1, zero_lie, zero_add] at h; exact h
  rw [heq3, heq1, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_smul,
    heq1, heq2, heq3, heq4] at hJ1
  rw [heq4, heq2, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_smul,
    heq1, heq2, heq3, heq4] at hJ2
  have hJ1_v2 := congrArg (fun w ↦ ⟪w, v₂⟫) hJ1
  have hJ2_u2 := congrArg (fun w ↦ ⟪w, u₂⟫) hJ2
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hu₂1, hv₂1, huv₂, hv₂u₂] at hJ1_v2 hJ2_u2
  have h1 : q + r = 2 * a := by linarith only [hNu2]
  have h2 : b + c₁ = -2 * p := by linarith only [hNv2]
  have h3 : a * q = b * p := by linarith only [hJ2_u2]
  have h4 : a * r = c₁ * p := by linarith only [hJ1_v2]
  have hsq : 2 * a ^ 2 + 2 * p ^ 2 = 0 := by linear_combination -a * h1 + p * h2 + h3 + h4
  have ha0 : a = 0 := by nlinarith only [hsq]
  have hp0 : p = 0 := by nlinarith only [hsq]
  have hr_eq : r = -q := by linarith only [h1, ha0]
  have hc1_eq : c₁ = -b := by linarith only [h2, hp0]
  have hbq_ne : b ^ 2 + q ^ 2 ≠ 0 := fun h0 ↦ by
    have hb0 : b = 0 := by nlinarith only [h0]
    have hq0 : q = 0 := by nlinarith only [h0]
    have hbot := derived_eq_bot_of_brackets_zero hdim hv_ord h_u1v1
      (by rw [heq1, ha0, hc1_eq, hb0]; simp) (by rw [heq2, ha0, hb0]; simp)
      (by rw [heq3, hp0, hr_eq, hq0]; simp) (by rw [heq4, hp0, hq0]; simp) (hDab u₂ hu₂D v₂ hv₂D)
    rw [hbot, finrank_bot] at hd2; exact absurd hd2 (by decide)
  let ρ : ℝ := Real.sqrt (b ^ 2 + q ^ 2)
  have hρpos : 0 < ρ := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hbq_ne))
  have hρsq : ρ ^ 2 = b ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  let e₁ : H := (b / ρ) • u₁ + (q / ρ) • v₁
  let f₁ : H := -(q / ρ) • u₁ + (b / ρ) • v₁
  have hJe₁ : J e₁ = f₁ := by
    simp only [e₁, f₁, map_add, map_smul, show J v₁ = -u₁ from hJ_sq u₁, smul_neg, neg_smul]; abel
  have h_orth0 := (orthonormal_fin4_iff u₁ v₁ u₂ v₂).mp hv_ord
  have he₁1 : ‖e₁‖ = 1 := by
    have hv1u1 : ⟪v₁, u₁⟫ = 0 := by rw [real_inner_comm]; exact h_orth0.2.1
    have h : ‖e₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [e₁, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h_orth0.2.1, hv1u1]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h_orth0.1.1, h_orth0.1.2.1]
      field_simp [hρpos.ne']; linarith only [hρsq]
    nlinarith only [h, norm_nonneg e₁]
  have hv_rot : Orthonormal ℝ ![e₁, f₁, u₂, v₂] :=
    (orthonormal_fin4_iff e₁ f₁ u₂ v₂).mpr
      ⟨⟨he₁1, by rw [← hJe₁, norm_J hJ_skew hJ_sq, he₁1], hu₂1, hv₂1⟩,
      by rw [← hJe₁, real_inner_comm]; exact hJ_skew.inner_self e₁,
      by simp [e₁, inner_add_left, real_inner_smul_left, h_orth0.2.2.1, h_orth0.2.2.2.2.1],
      by simp [e₁, inner_add_left, real_inner_smul_left, h_orth0.2.2.2.1, h_orth0.2.2.2.2.2.1],
      by simp [f₁, inner_add_left, real_inner_smul_left, h_orth0.2.2.1, h_orth0.2.2.2.2.1],
      by simp [f₁, inner_add_left, real_inner_smul_left, h_orth0.2.2.2.1, h_orth0.2.2.2.2.2.1],
      huv₂⟩
  have hρinv : 0 < ρ⁻¹ := inv_pos.mpr hρpos
  have hS0 : (c • J) e₁ = c • f₁ := by simp [hJe₁]
  have hS1 : (c • J) f₁ = -c • e₁ := by simp [show J f₁ = -e₁ by rw [← hJe₁, hJ_sq]]
  have hS2 : (c • J) u₂ = c • v₂ := by simp [v₂]
  have hS3 : (c • J) v₂ = -c • u₂ := by simp [v₂, hJ_sq]
  let bs := FourDimAdaptedBasis.ofScaledOrthonormal (S := c • J) (a₁ := c) (a₂ := c)
    hdim hv_rot hρinv hρinv hS0 hS1 hS2 hS3
  have hbs0 : bs.basis 0 = ρ⁻¹ • e₁ :=
    FourDimAdaptedBasis.ofScaledOrthonormal_basis_zero hdim hv_rot hρinv hρinv hS0 hS1 hS2 hS3
  have hbs1 : bs.basis 1 = ρ⁻¹ • f₁ :=
    FourDimAdaptedBasis.ofScaledOrthonormal_basis_one hdim hv_rot hρinv hρinv hS0 hS1 hS2 hS3
  have hbs2 : bs.basis 2 = ρ⁻¹ • u₂ :=
    FourDimAdaptedBasis.ofScaledOrthonormal_basis_two hdim hv_rot hρinv hρinv hS0 hS1 hS2 hS3
  have hbs3 : bs.basis 3 = ρ⁻¹ • v₂ :=
    FourDimAdaptedBasis.ofScaledOrthonormal_basis_three hdim hv_rot hρinv hρinv hS0 hS1 hS2 hS3
  have heq1' : ⁅u₁, u₂⁆ = -b • v₂ := by rw [heq1, ha0, hc1_eq, zero_smul, zero_add]
  have heq2' : ⁅u₁, v₂⁆ = b • u₂ := by rw [heq2, ha0, neg_zero, zero_smul, add_zero]
  have heq3' : ⁅v₁, u₂⁆ = -q • v₂ := by rw [heq3, hp0, hr_eq, zero_smul, zero_add]
  have heq4' : ⁅v₁, v₂⁆ = q • u₂ := by rw [heq4, hp0, neg_zero, zero_smul, add_zero]
  refine ⟨ρ⁻¹ ^ 2, c, c, sq_pos_of_pos hρinv, hc, hc, bs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h_ef : ⁅e₁, f₁⁆ = 0 := by
      have hvu : ⁅v₁, u₁⁆ = 0 := by rw [← lie_skew v₁ u₁, h_u1v1, neg_zero]
      simp [e₁, f₁, add_lie, lie_add, smul_lie, lie_smul, lie_self, h_u1v1, hvu]
    rw [hbs0, hbs1, smul_lie, lie_smul, h_ef, smul_zero, smul_zero]
  · rw [hbs0, hbs2, hbs3, smul_lie, lie_smul]
    have hcalc : ⁅e₁, u₂⁆ = -ρ • v₂ := by
      simp only [e₁, add_lie, smul_lie, heq1', heq3', smul_smul, ← add_smul]
      congr 1; field_simp [hρpos.ne']; linarith only [hρsq]
    rw [hcalc, smul_smul, smul_smul, ← neg_smul]; congr 1; field_simp [hρpos.ne']
  · rw [hbs0, hbs3, hbs2, smul_lie, lie_smul]
    have hcalc : ⁅e₁, v₂⁆ = ρ • u₂ := by
      simp only [e₁, add_lie, smul_lie, heq2', heq4', smul_smul, ← add_smul]
      congr 1; field_simp [hρpos.ne']; linarith only [hρsq]
    rw [hcalc, smul_smul, smul_smul]; congr 1; field_simp [hρpos.ne']
  · rw [hbs1, hbs2, smul_lie, lie_smul]
    have hcalc : ⁅f₁, u₂⁆ = 0 := by
      simp only [f₁, add_lie, smul_lie, heq1', heq3']; module
    rw [hcalc, smul_zero, smul_zero]
  · rw [hbs1, hbs3, smul_lie, lie_smul]
    have hcalc : ⁅f₁, v₂⁆ = 0 := by
      simp only [f₁, add_lie, smul_lie, heq2', heq4']; module
    rw [hcalc, smul_zero, smul_zero]
  · rw [hbs2, hbs3, smul_lie, lie_smul, hDab u₂ hu₂D v₂ hv₂D, smul_zero, smul_zero]

/-- Subcase `dim [H, H] = 2` with `[H, H] ∩ J([H, H]) = 0`: `aff(ℝ) × aff(ℝ)` (Case 4). -/
theorem kahler_dim_derived_two_noninv (hdim : Module.finrank ℝ H = 4)
    {J : H →ₗ[ℝ] H} (hJ_skew : IsSkewSymmetric J) (hJ_sq : ∀ x, J (J x) = -x)
    (hJ_par : IsParallelEnd J) {c : ℝ} (hc : 0 < c)
    (hd2 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule = 2)
    (hDab : ∀ u ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule,
      ∀ v ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule, ⁅u, v⁆ = 0)
    (hdisj : ∀ u ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule,
      J u ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule → u = 0) :
    IsCaseAffAff H (c • J) := by
  let D := (LieAlgebra.derivedSeries ℝ H 1).toSubmodule
  have hNJ (u v : H) (hu : u ∈ D) (hv : v ∈ D) : ⁅J u, J v⁆ = 0 ∧ ⁅J u, v⁆ = ⁅J v, u⁆ := by
    have hN := kahler_nijenhuis hJ_sq hJ_par u v
    rw [hDab u hu v hv, sub_zero] at hN
    have h1 : ⁅J u, J v⁆ = J (⁅J u, v⁆ + ⁅u, J v⁆) := by
      rw [map_add]; exact sub_eq_zero.mp (by rw [← hN]; abel)
    have h0 := hdisj _ (D.add_mem (mem_derived_one _ _) (mem_derived_one _ _))
      (h1 ▸ mem_derived_one _ _)
    rw [h0, map_zero] at h1
    refine ⟨h1, ?_⟩
    rw [← lie_skew u (J v)] at h0; exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
  let M (u : D) : D →ₗ[ℝ] D :=
    { toFun := fun v ↦ ⟨⁅J (u : H), (v : H)⁆, mem_derived_one _ _⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (lie_add _ _ _)
      map_smul' := fun r v ↦ Subtype.ext (lie_smul _ _ _) }
  have hMsym (u : D) : (M u).IsSymmetric := fun v w ↦ by
    change ⟪⁅J (u : H), (v : H)⁆, (w : H)⟫ = ⟪(v : H), ⁅J (u : H), (w : H)⁆⟫
    have hc1 := kahler_closed hJ_skew hJ_par (J (u : H)) (J (v : H)) (w : H)
    rw [(hNJ u.1 v.1 u.2 v.2).1, inner_zero_left, zero_add, hJ_sq u.1, hJ_sq v.1,
      inner_neg_right, inner_neg_right, ← lie_skew (w : H) (J (u : H)), inner_neg_left] at hc1
    have hc0 := kahler_closed hJ_skew hJ_par (J (v : H)) (J (w : H)) (u : H)
    rw [(hNJ v.1 w.1 v.2 w.2).1, inner_zero_left, zero_add, hJ_sq v.1, hJ_sq w.1,
      inner_neg_right, inner_neg_right, ← lie_skew (u : H) (J (v : H)), inner_neg_left,
      (hNJ w.1 u.1 w.2 u.2).2, (hNJ v.1 u.1 v.2 u.2).2] at hc0
    have hc2 := kahler_closed hJ_skew hJ_par (J (u : H)) (J (w : H)) (v : H)
    rw [(hNJ u.1 w.1 u.2 w.2).1, inner_zero_left, zero_add, hJ_sq u.1, hJ_sq w.1,
      inner_neg_right, inner_neg_right, ← lie_skew (v : H) (J (u : H)), inner_neg_left,
      (hNJ w.1 v.1 w.2 v.2).2] at hc2
    linarith [real_inner_comm (v : H) ⁅J (u : H), (w : H)⁆]
  have hMcomm (u v : D) : (M u).comp (M v) = (M v).comp (M u) := by
    ext w; change ⁅J (u : H), ⁅J (v : H), (w : H)⁆⁆ = ⁅J (v : H), ⁅J (u : H), (w : H)⁆⁆
    have h := leibniz_lie (J (u : H)) (J (v : H)) (w : H)
    rw [(hNJ u.1 v.1 u.2 v.2).1, zero_lie, zero_add] at h; exact h
  let bD : OrthonormalBasis (Fin 2) ℝ D := (stdOrthonormalBasis ℝ D).reindex
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_fin, hd2]))
  let e0 := (hMsym (bD 0)).eigenvectorBasis (n := 2) hd2
  let μ0 := (hMsym (bD 0)).eigenvalues hd2
  have he0_0 : M (bD 0) (e0 0) = μ0 0 • e0 0 := (hMsym (bD 0)).apply_eigenvectorBasis hd2 0
  have he0_1 : M (bD 0) (e0 1) = μ0 1 • e0 1 := (hMsym (bD 0)).apply_eigenvectorBasis hd2 1
  have hexists_sim : ∃ eb : OrthonormalBasis (Fin 2) ℝ D,
      (∃ a₁ b₁ : ℝ, M (bD 0) (eb 0) = a₁ • eb 0 ∧ M (bD 0) (eb 1) = b₁ • eb 1) ∧
      (∃ a₂ b₂ : ℝ, M (bD 1) (eb 0) = a₂ • eb 0 ∧ M (bD 1) (eb 1) = b₂ • eb 1) := by
    by_cases heq : μ0 0 = μ0 1
    · let e1 := (hMsym (bD 1)).eigenvectorBasis (n := 2) hd2
      have hsc (x : D) : M (bD 0) x = μ0 0 • x := by
        conv_lhs => rw [← e0.sum_repr' x, Fin.sum_univ_two]
        rw [map_add, map_smul, map_smul, he0_0, he0_1, ← heq, smul_comm (⟪e0 0, x⟫),
          smul_comm (⟪e0 1, x⟫), ← smul_add, ← Fin.sum_univ_two (fun i ↦ ⟪e0 i, x⟫ • e0 i),
          e0.sum_repr' x]
      exact ⟨e1, ⟨μ0 0, μ0 0, hsc (e1 0), hsc (e1 1)⟩,
        ⟨_, _, (hMsym (bD 1)).apply_eigenvectorBasis hd2 0,
         (hMsym (bD 1)).apply_eigenvectorBasis hd2 1⟩⟩
    · refine ⟨e0, ⟨μ0 0, μ0 1, he0_0, he0_1⟩, ?_⟩
      have hcomm0 : M (bD 0) (M (bD 1) (e0 0)) = μ0 0 • M (bD 1) (e0 0) := by
        have h1 : M (bD 0) (M (bD 1) (e0 0)) = M (bD 1) (M (bD 0) (e0 0)) :=
          LinearMap.congr_fun (hMcomm (bD 0) (bD 1)) (e0 0)
        rw [h1, he0_0, map_smul]
      have horth0 : ⟪M (bD 1) (e0 0), e0 1⟫ = 0 := by
        have h1 : μ0 0 * ⟪M (bD 1) (e0 0), e0 1⟫ = μ0 1 * ⟪M (bD 1) (e0 0), e0 1⟫ := by
          calc μ0 0 * ⟪M (bD 1) (e0 0), e0 1⟫
              = ⟪M (bD 0) (M (bD 1) (e0 0)), e0 1⟫ := by rw [hcomm0, real_inner_smul_left]
            _ = ⟪M (bD 1) (e0 0), M (bD 0) (e0 1)⟫ := hMsym (bD 0) _ _
            _ = μ0 1 * ⟪M (bD 1) (e0 0), e0 1⟫ := by rw [he0_1, real_inner_smul_right]
        exact (mul_eq_zero.mp (by linarith : (μ0 0 - μ0 1) * _ = 0)).resolve_left
          (sub_ne_zero.mpr heq)
      have horth1 : ⟪M (bD 1) (e0 1), e0 0⟫ = 0 := by rw [hMsym (bD 1), real_inner_comm, horth0]
      refine ⟨⟪e0 0, M (bD 1) (e0 0)⟫, ⟪e0 1, M (bD 1) (e0 1)⟫, ?_, ?_⟩
      · have hrep := (e0.sum_repr' (M (bD 1) (e0 0))).symm
        rw [Fin.sum_univ_two, real_inner_comm (M (bD 1) (e0 0)) (e0 1), horth0, zero_smul,
          add_zero] at hrep; exact hrep
      · have hrep := (e0.sum_repr' (M (bD 1) (e0 1))).symm
        rw [Fin.sum_univ_two, real_inner_comm (M (bD 1) (e0 1)) (e0 0), horth1, zero_smul,
          zero_add] at hrep; exact hrep
  obtain ⟨eb, ⟨a₁, b₁, h00, h01⟩, ⟨a₂, b₂, h10, h11⟩⟩ := hexists_sim
  have hMdiag (u : D) : ∃ l₁ l₂ : ℝ, M u (eb 0) = l₁ • eb 0 ∧ M u (eb 1) = l₂ • eb 1 := by
    have hu : u = ⟪bD 0, u⟫ • bD 0 + ⟪bD 1, u⟫ • bD 1 := by
      simpa [Fin.sum_univ_two] using (bD.sum_repr' u).symm
    have h00' : ⁅J (bD 0 : H), (eb 0 : H)⁆ = a₁ • (eb 0 : H) := congrArg Subtype.val h00
    have h10' : ⁅J (bD 1 : H), (eb 0 : H)⁆ = a₂ • (eb 0 : H) := congrArg Subtype.val h10
    have h01' : ⁅J (bD 0 : H), (eb 1 : H)⁆ = b₁ • (eb 1 : H) := congrArg Subtype.val h01
    have h11' : ⁅J (bD 1 : H), (eb 1 : H)⁆ = b₂ • (eb 1 : H) := congrArg Subtype.val h11
    refine ⟨⟪bD 0, u⟫ * a₁ + ⟪bD 1, u⟫ * a₂, ⟪bD 0, u⟫ * b₁ + ⟪bD 1, u⟫ * b₂, ?_, ?_⟩
    · apply Subtype.ext; change ⁅J (u : H), (eb 0 : H)⁆ = _; conv_lhs => rw [hu]
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, map_add, map_smul, map_smul,
        add_lie, smul_lie, smul_lie, h00', h10', smul_smul, smul_smul, ← add_smul]; rfl
    · apply Subtype.ext; change ⁅J (u : H), (eb 1 : H)⁆ = _; conv_lhs => rw [hu]
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, map_add, map_smul, map_smul,
        add_lie, smul_lie, smul_lie, h01', h11', smul_smul, smul_smul, ← add_smul]; rfl
  let f₁ : H := (eb 0 : H); let f₂ : H := (eb 1 : H)
  have hf₁D : f₁ ∈ D := (eb 0).2; have hf₂D : f₂ ∈ D := (eb 1).2
  have hf₁1 : ‖f₁‖ = 1 := eb.orthonormal.1 0; have hf₂1 : ‖f₂‖ = 1 := eb.orthonormal.1 1
  have hf₁₂ : ⟪f₁, f₂⟫ = 0 := eb.orthonormal.2 (by decide)
  obtain ⟨l₁, μ₁, hMf1_0, hMf1_1⟩ := hMdiag (eb 0)
  obtain ⟨l₂, μ₂, hMf2_0, hMf2_1⟩ := hMdiag (eb 1)
  have h11' : ⁅J f₁, f₁⁆ = l₁ • f₁ := congrArg Subtype.val hMf1_0
  have h12' : ⁅J f₁, f₂⁆ = μ₁ • f₂ := congrArg Subtype.val hMf1_1
  have h21' : ⁅J f₂, f₁⁆ = l₂ • f₁ := congrArg Subtype.val hMf2_0
  have h22' : ⁅J f₂, f₂⁆ = μ₂ • f₂ := congrArg Subtype.val hMf2_1
  have hμ₁0 : μ₁ = 0 := by
    have h := congrArg (fun w ↦ ⟪w, f₂⟫) ((hNJ f₁ f₂ hf₁D hf₂D).2)
    rw [h12', h21', real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hf₂1, one_pow, mul_one, hf₁₂, mul_zero] at h; exact h
  have hl₂0 : l₂ = 0 := by
    have h := congrArg (fun w ↦ ⟪w, f₁⟫) ((hNJ f₁ f₂ hf₁D hf₂D).2)
    rw [h12', h21', hμ₁0, zero_smul, inner_zero_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hf₁1, one_pow, mul_one] at h; exact h.symm
  rw [hμ₁0, zero_smul] at h12'; rw [hl₂0, zero_smul] at h21'
  have hHsp (x : H) : ∃ p₁ p₂ q₁ q₂ : ℝ, x = p₁ • f₁ + p₂ • f₂ + q₁ • J f₁ + q₂ • J f₂ := by
    have hinf : D ⊓ D.map J = ⊥ := by
      rw [eq_bot_iff]; rintro x ⟨hxD, y, hyD, rfl⟩; simp [hdisj y hyD hxD]
    have hinj : Function.Injective J := fun x y h ↦ by
      have h' := congrArg J h; simp only [hJ_sq, neg_inj] at h'; exact h'
    have hJD_dim : Module.finrank ℝ (D.map J) = 2 := by
      have h1 : Module.finrank ℝ (D.map J) = Module.finrank ℝ D := by
        rw [← LinearMap.range_domRestrict,
          ← (LinearEquiv.ofInjective (J.domRestrict D)
            (fun x y h ↦ Subtype.ext (hinj h))).finrank_eq]
      rw [h1, hd2]
    have hsup : D ⊔ D.map J = ⊤ := Submodule.eq_top_of_finrank_eq (by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq D (D.map J)
      rw [hinf, finrank_bot, add_zero, hJD_dim, hd2] at h1; exact h1.trans hdim.symm)
    obtain ⟨d, hd, _, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top (x := x))
    have hd' : d = ⟪eb 0, ⟨d, hd⟩⟫ • f₁ + ⟪eb 1, ⟨d, hd⟩⟫ • f₂ := by
      simpa [Fin.sum_univ_two, f₁, f₂] using congrArg Subtype.val (eb.sum_repr' ⟨d, hd⟩).symm
    have hw' : w = ⟪eb 0, ⟨w, hw⟩⟫ • f₁ + ⟪eb 1, ⟨w, hw⟩⟫ • f₂ := by
      simpa [Fin.sum_univ_two, f₁, f₂] using congrArg Subtype.val (eb.sum_repr' ⟨w, hw⟩).symm
    refine ⟨⟪eb 0, ⟨d, hd⟩⟫, ⟪eb 1, ⟨d, hd⟩⟫, ⟪eb 0, ⟨w, hw⟩⟫, ⟪eb 1, ⟨w, hw⟩⟫, ?_⟩
    conv_lhs => rw [hd', hw', map_add, map_smul, map_smul]
    abel
  have hbr_span (x y : H) : ⁅x, y⁆ ∈ Submodule.span ℝ ({l₁ • f₁, μ₂ • f₂} : Set H) := by
    obtain ⟨p₁, p₂, q₁, q₂, rfl⟩ := hHsp x; obtain ⟨r₁, r₂, s₁, s₂, rfl⟩ := hHsp y
    have hff := hDab f₁ hf₁D f₂ hf₂D
    have hff' : ⁅f₂, f₁⁆ = 0 := by rw [← lie_skew f₂ f₁, hff, neg_zero]
    have hJJ := (hNJ f₁ f₂ hf₁D hf₂D).1
    have hJJ' : ⁅J f₂, J f₁⁆ = 0 := by rw [← lie_skew (J f₂) (J f₁), hJJ, neg_zero]
    have h11s : ⁅f₁, J f₁⁆ = -(l₁ • f₁) := by rw [← lie_skew f₁ (J f₁), h11']
    have h22s : ⁅f₂, J f₂⁆ = -(μ₂ • f₂) := by rw [← lie_skew f₂ (J f₂), h22']
    have h12s : ⁅f₂, J f₁⁆ = 0 := by rw [← lie_skew f₂ (J f₁), h12', neg_zero]
    have h21s : ⁅f₁, J f₂⁆ = 0 := by rw [← lie_skew f₁ (J f₂), h21', neg_zero]
    have hm1 : l₁ • f₁ ∈ Submodule.span ℝ ({l₁ • f₁, μ₂ • f₂} : Set H) :=
      Submodule.subset_span (by simp)
    have hm2 : μ₂ • f₂ ∈ Submodule.span ℝ ({l₁ • f₁, μ₂ • f₂} : Set H) :=
      Submodule.subset_span (by simp)
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hff, hff', hJJ, hJJ',
      h11', h22', h12', h21', h11s, h22s, h12s, h21s, smul_zero, add_zero, zero_add, smul_neg]
    repeat apply Submodule.add_mem
    all_goals first
      | (apply Submodule.neg_mem; apply Submodule.smul_mem; apply Submodule.smul_mem;
          first | exact hm1 | exact hm2)
      | (apply Submodule.smul_mem; apply Submodule.smul_mem; first | exact hm1 | exact hm2)
  have hl₁_ne : l₁ ≠ 0 := fun h0 ↦ by
    have hle : D ≤ ℝ ∙ f₂ := by
      dsimp only [D]
      rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq,
        Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩; have hm := hbr_span x y; rw [h0, zero_smul] at hm
      exact (Submodule.span_le.mpr (by
        rintro w (rfl | rfl)
        · exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))) hm
    have hD2 : Module.finrank ℝ D = 2 := hd2
    have := Submodule.finrank_mono hle; have := finrank_span_singleton_le_one f₂; omega
  have hμ₂_ne : μ₂ ≠ 0 := fun h0 ↦ by
    have hle : D ≤ ℝ ∙ f₁ := by
      dsimp only [D]
      rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq,
        Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩; have hm := hbr_span x y; rw [h0, zero_smul] at hm
      exact (Submodule.span_le.mpr (by
        rintro w (rfl | rfl)
        · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
        · exact Submodule.zero_mem _)) hm
    have hD2 : Module.finrank ℝ D = 2 := hd2
    have := Submodule.finrank_mono hle; have := finrank_span_singleton_le_one f₁; omega
  have hf1_Jf2 : ⟪f₁, J f₂⟫ = 0 := by
    have hc0 := kahler_closed hJ_skew hJ_par (J f₁) f₁ f₂
    rw [h11', hDab f₁ hf₁D f₂ hf₂D, ← lie_skew f₂ (J f₁), h12', neg_zero, inner_zero_left,
      inner_zero_left, add_zero, add_zero, real_inner_smul_left] at hc0
    exact (mul_eq_zero.mp hc0).resolve_left hl₁_ne
  let σ₁ : ℝ := if 0 < -l₁ then 1 else -1; let σ₂ : ℝ := if 0 < -μ₂ then 1 else -1
  have hr₁ : 0 < σ₁ * (-l₁) := by
    dsimp only [σ₁]; split_ifs with h
    · linarith
    · have : -l₁ < 0 := lt_of_le_of_ne (not_lt.mp h) (neg_ne_zero.mpr hl₁_ne); linarith
  have hr₂ : 0 < σ₂ * (-μ₂) := by
    dsimp only [σ₂]; split_ifs with h
    · linarith
    · have : -μ₂ < 0 := lt_of_le_of_ne (not_lt.mp h) (neg_ne_zero.mpr hμ₂_ne); linarith
  have hσ₁_abs : |σ₁| = 1 := by dsimp only [σ₁]; split_ifs <;> norm_num
  have hσ₂_abs : |σ₂| = 1 := by dsimp only [σ₂]; split_ifs <;> norm_num
  have horth_base : Orthonormal ℝ ![-J f₁, f₁, -J f₂, f₂] :=
    (orthonormal_fin4_iff (-J f₁) f₁ (-J f₂) f₂).mpr ⟨⟨by simp [norm_J hJ_skew hJ_sq, hf₁1], hf₁1,
      by simp [norm_J hJ_skew hJ_sq, hf₂1], hf₂1⟩,
      by simp [hJ_skew.inner_self], by simp [inner_J_J hJ_skew hJ_sq, hf₁₂],
      by simp [hJ_skew f₁ f₂, hf1_Jf2], by simp [hf1_Jf2], hf₁₂, by simp [hJ_skew.inner_self]⟩
  have horth_uw := orthonormal_sign_scale horth_base hσ₁_abs hσ₁_abs hσ₂_abs hσ₂_abs
  exact isCaseAffAff_of_orthonormal hdim horth_uw hr₁ hr₂ hc hc
    (by simp only [map_smul, map_neg, LinearMap.smul_apply, hJ_sq, smul_neg, neg_neg]
        rw [smul_comm])
    (by simp only [map_smul, LinearMap.smul_apply, smul_neg, neg_smul, neg_neg]; rw [smul_comm])
    (by simp only [map_smul, map_neg, LinearMap.smul_apply, hJ_sq, smul_neg, neg_neg]
        rw [smul_comm])
    (by simp only [map_smul, LinearMap.smul_apply, smul_neg, neg_smul, neg_neg]; rw [smul_comm])
    (by simp only [smul_lie, lie_smul, h11', smul_neg, smul_smul, ← neg_smul]; congr 1; ring)
    (by simp [smul_lie, lie_smul, (hNJ f₁ f₂ hf₁D hf₂D).1])
    (by simp [smul_lie, lie_smul, h12'])
    (by simp [smul_lie, lie_smul, ← lie_skew f₁ (J f₂), h21'])
    (by simp [smul_lie, lie_smul, hDab f₁ hf₁D f₂ hf₂D])
    (by simp only [smul_lie, lie_smul, h22', smul_neg, smul_smul, ← neg_smul]; congr 1; ring)

end KahlerLowDerived

end Papers.arxiv_2012_11054
