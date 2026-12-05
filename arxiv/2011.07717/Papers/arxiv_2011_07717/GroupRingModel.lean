module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, "Emergent
   behaviors in group ring flocks", arXiv:2011.07717 (v1), https://arxiv.org/abs/2011.07717.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Algebra.Category.StarAlgCat.Adjunction
public import TauCeti.Algebra.MonoidAlgebra.Finite
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Group-Ring Flocking Model: Algebra, Geometry, Well-Posedness, and Symmetries

Foundational algebraic, Hilbert-space, and dynamical infrastructure for the first-order aggregation
model on a group `⋆`-algebra `MonoidAlgebra 𝕂 G` over `𝕂 = ℝ` or `ℂ` (`[RCLike 𝕂]`):
- Identity-coefficient trace `Papers.arxiv_2011_07717.groupTrace` and its antidiagonal,
  involution, and commutativity identities.
- Frobenius `𝕂`-inner product, norm, scalar-tower, real normed-space, and finite-module instances
  on `MonoidAlgebra 𝕂 G` (scoped in `GroupStarAlgebra`), sharp submultiplicativity bound over
  finite groups, and canonical `𝕂`-linear isometry
  `Papers.arxiv_2011_07717.frobeniusLinearIsometryEquiv` onto `EuclideanSpace 𝕂 G`.
- `L²` ensemble space `Papers.arxiv_2011_07717.FlockEnsemble`, ensemble centroid
  `Papers.arxiv_2011_07717.flockCentroid`, cubic mean-field vector field
  `Papers.arxiv_2011_07717.flockVectorField`, solution predicate
  `Papers.arxiv_2011_07717.IsFlockSolution`, component/coefficient differential equations, global
  conservation of Frobenius norms, global existence and uniqueness of solutions
  `Papers.arxiv_2011_07717.existsUnique_isFlockSolution`, Kuramoto phase reduction on trivial
  groups, and invariance under group automorphisms `Papers.arxiv_2011_07717.autExtend`.
- Equilibrium set `Papers.arxiv_2011_07717.equilibriumSet` and commutator-vanishing set
  `Papers.arxiv_2011_07717.commutatorEquilibriumSet`, together with their unconditional equality
  `Papers.arxiv_2011_07717.equilibriumSet_eq_commutatorEquilibriumSet`.

## Main declarations

- `Papers.arxiv_2011_07717.groupTrace`, `Papers.arxiv_2011_07717.groupTrace_mul_eq_sum_inv`,
  `Papers.arxiv_2011_07717.groupTrace_mul_eq_sum`, `Papers.arxiv_2011_07717.star_mul_eq`,
  `Papers.arxiv_2011_07717.groupTrace_mul_comm`.
- `Papers.arxiv_2011_07717.instInnerFrobenius`, `Papers.arxiv_2011_07717.frobeniusCore`,
  `Papers.arxiv_2011_07717.instNormedAddCommGroupFrobenius`,
  `Papers.arxiv_2011_07717.instInnerProductSpaceFrobenius`,
  `Papers.arxiv_2011_07717.instIsScalarTowerRealFrobenius`,
  `Papers.arxiv_2011_07717.instNormedSpaceRealFrobenius`,
  `Papers.arxiv_2011_07717.instModuleFiniteRealOfFinite`,
  `Papers.arxiv_2011_07717.frobenius_norm_mul_le`,
  `Papers.arxiv_2011_07717.frobeniusLinearIsometryEquiv`.
- `Papers.arxiv_2011_07717.FlockEnsemble`, `Papers.arxiv_2011_07717.flockCentroid`,
  `Papers.arxiv_2011_07717.flockVectorField`, `Papers.arxiv_2011_07717.IsFlockSolution`,
  `Papers.arxiv_2011_07717.hasDerivAt_coeff_of_isFlockSolution`,
  `Papers.arxiv_2011_07717.isFlockSolution_iff_coeff`,
  `Papers.arxiv_2011_07717.norm_eq_of_isFlockSolution`,
  `Papers.arxiv_2011_07717.unit_norm_of_isFlockSolution`, `Papers.arxiv_2011_07717.flockSolution`,
  `Papers.arxiv_2011_07717.existsUnique_isFlockSolution`.
- `Papers.arxiv_2011_07717.isFlockSolution_exp_iff_kuramoto`,
  `Papers.arxiv_2011_07717.exists_kuramoto_phases_of_isFlockSolution`.
- `Papers.arxiv_2011_07717.autExtend`, `Papers.arxiv_2011_07717.autExtend_mul`,
  `Papers.arxiv_2011_07717.autExtend_star`, `Papers.arxiv_2011_07717.isFlockSolution_autExtend`.
- `Papers.arxiv_2011_07717.equilibriumSet`, `Papers.arxiv_2011_07717.commutatorEquilibriumSet`,
  `Papers.arxiv_2011_07717.isClosed_equilibriumSet`,
  `Papers.arxiv_2011_07717.mul_star_sub_eq_zero_of_mul_self_eq_zero`,
  `Papers.arxiv_2011_07717.equilibriumSet_eq_commutatorEquilibriumSet`.

## Source correspondence

- Source file: `GR.tex`.
- Eq. (1.1), Eq. (1.2): group-algebra linear, multiplicative, and `GroupStarAlgebra`
  conjugate-transpose structure on `MonoidAlgebra 𝕂 G`.
- Definition 2.1 and following remark: `Papers.arxiv_2011_07717.groupTrace`,
  `Papers.arxiv_2011_07717.groupTrace_def`, `Papers.arxiv_2011_07717.groupTrace_apply`,
  `Papers.arxiv_2011_07717.groupTrace_single`, `Papers.arxiv_2011_07717.groupTrace_single_one`,
  `Papers.arxiv_2011_07717.groupTrace_single_of_ne`,
  `Papers.arxiv_2011_07717.groupTrace_mul_eq_sum_inv`,
  `Papers.arxiv_2011_07717.groupTrace_mul_eq_sum`, `Papers.arxiv_2011_07717.groupTrace_star`.
- Lemma 2.1: `Papers.arxiv_2011_07717.star_mul_eq`, `Papers.arxiv_2011_07717.groupTrace_mul_comm`.
- Eq. (2.5) and unnumbered display (`GR.tex`, Section 2, lines 229–232):
  `Papers.arxiv_2011_07717.instInnerFrobenius`, `Papers.arxiv_2011_07717.frobeniusCore`,
  `Papers.arxiv_2011_07717.instNormedAddCommGroupFrobenius`,
  `Papers.arxiv_2011_07717.instInnerProductSpaceFrobenius`,
  `Papers.arxiv_2011_07717.frobenius_inner_eq_groupTrace`,
  `Papers.arxiv_2011_07717.frobenius_inner_eq_coeff`,
  `Papers.arxiv_2011_07717.frobenius_inner_eq_sum`,
  `Papers.arxiv_2011_07717.frobenius_inner_conj_symm`,
  `Papers.arxiv_2011_07717.frobenius_norm_eq_sqrt`,
  `Papers.arxiv_2011_07717.frobenius_norm_sq_eq_sum`,
  `Papers.arxiv_2011_07717.frobenius_norm_single`,
  `Papers.arxiv_2011_07717.norm_coeff_le_frobenius_norm`,
  `Papers.arxiv_2011_07717.frobenius_norm_add_le`,
  `Papers.arxiv_2011_07717.frobenius_norm_inner_le`,
  `Papers.arxiv_2011_07717.frobenius_norm_mul_le`,
  `Papers.arxiv_2011_07717.norm_star_of_group`,
  `Papers.arxiv_2011_07717.frobeniusLinearIsometryEquiv`.
- Eq. (1.3), Eq. (1.4), Eq. (2.3), Eq. (2.4): `Papers.arxiv_2011_07717.FlockEnsemble`,
  `Papers.arxiv_2011_07717.flockCentroid`, `Papers.arxiv_2011_07717.flockVectorField`,
  `Papers.arxiv_2011_07717.flockVectorField_eq_sum`,
  `Papers.arxiv_2011_07717.coeff_mul_star_mul`,
  `Papers.arxiv_2011_07717.coeff_flockVectorField`, `Papers.arxiv_2011_07717.IsFlockSolution`,
  `Papers.arxiv_2011_07717.existsUnique_isFlockSolution`.
- Lemma 2.2, Eq. (2.1): `Papers.arxiv_2011_07717.hasDerivAt_coeff_of_isFlockSolution`,
  `Papers.arxiv_2011_07717.isFlockSolution_iff_coeff`.
- Proposition 2.1: `Papers.arxiv_2011_07717.norm_eq_of_isFlockSolution`,
  `Papers.arxiv_2011_07717.unit_norm_of_isFlockSolution`.
- Corollary 2.1: `Papers.arxiv_2011_07717.isFlockSolution_exp_iff_kuramoto`,
  `Papers.arxiv_2011_07717.exists_kuramoto_phases_of_isFlockSolution`.
- Lemma 2.3 and Proposition 2.2 (`GR.tex`, Section 2, line 340):
  `Papers.arxiv_2011_07717.autExtend`, `Papers.arxiv_2011_07717.autExtend_mul`,
  `Papers.arxiv_2011_07717.autExtend_star`, `Papers.arxiv_2011_07717.isFlockSolution_autExtend`.
- Eq. (3.2), Remark 3.1(2): `Papers.arxiv_2011_07717.equilibriumSet`,
  `Papers.arxiv_2011_07717.commutatorEquilibriumSet`,
  `Papers.arxiv_2011_07717.commutatorEquilibriumSet_subset_equilibriumSet`,
  `Papers.arxiv_2011_07717.equilibriumSet_eq_commutatorEquilibriumSet`.

## Formalization notes

None for the results formalized in this module. Notice that Remark 3.1(2) deduces equality of
the equilibrium set and commutator-vanishing set via positive-coupling Lyapunov differentiation,
whereas `Papers.arxiv_2011_07717.equilibriumSet_eq_commutatorEquilibriumSet` establishes
the equality unconditionally by pure `⋆`-algebra trace positivity.
-/

public section

open scoped GroupStarAlgebra NNReal

namespace Papers.arxiv_2011_07717

open MonoidAlgebra

/-! ### Identity-coefficient trace on a group algebra -/

section GroupTrace

/-- The identity-coefficient `R`-linear trace `x ↦ x.coeff 1` on `MonoidAlgebra R G`. -/
def groupTrace (R G : Type*) [Semiring R] [One G] : MonoidAlgebra R G →ₗ[R] R where
  toFun x := x.coeff 1
  map_add' x y := by simp
  map_smul' r x := by simp

/-- Definitional formula for `Papers.arxiv_2011_07717.groupTrace`. -/
theorem groupTrace_def (R G : Type*) [Semiring R] [One G] (x : MonoidAlgebra R G) :
    groupTrace R G x = x.coeff 1 := (rfl)

/-- Evaluation of `Papers.arxiv_2011_07717.groupTrace` at `x` returns `x.coeff 1`. -/
@[simp, grind =]
theorem groupTrace_apply {R G : Type*} [Semiring R] [One G] (x : MonoidAlgebra R G) :
    groupTrace R G x = x.coeff 1 := (rfl)

/-- Evaluation of `Papers.arxiv_2011_07717.groupTrace` on a basis monomial `single g r`. -/
@[grind =]
theorem groupTrace_single {R G : Type*} [Semiring R] [One G] [DecidableEq G] (g : G) (r : R) :
    groupTrace R G (single g r) = if g = 1 then r else 0 := by simp [Finsupp.single_apply]

/-- At the group identity `1`, `groupTrace R G (single 1 r) = r`. -/
theorem groupTrace_single_one {R G : Type*} [Semiring R] [One G] (r : R) :
    groupTrace R G (single 1 r) = r := by simp

/-- Away from the group identity (`g ≠ 1`), `groupTrace R G (single g r) = 0`. -/
theorem groupTrace_single_of_ne {R G : Type*} [Semiring R] [One G] {g : G} (hg : g ≠ 1) (r : R) :
    groupTrace R G (single g r) = 0 := by
  classical
  simp [hg]

/-- Over a finite group `G`, the trace of a product `x * y` sums `x.coeff g * y.coeff g⁻¹` over
`g : G`. -/
theorem groupTrace_mul_eq_sum_inv {R G : Type*} [Semiring R] [Group G] [Fintype G]
    (x y : MonoidAlgebra R G) :
    groupTrace R G (x * y) = ∑ g : G, x.coeff g * y.coeff g⁻¹ := by
  rw [groupTrace_apply, coeff_mul_apply_left, Finsupp.sum_fintype]
  · simp
  · intro g; simp

/-- Over a finite group `G`, the trace of `x * y` equals the sum of `x.coeff p.1 * y.coeff p.2`
over all pairs `p : G × G` multiplying to `1`. -/
theorem groupTrace_mul_eq_sum {R G : Type*} [Semiring R] [Group G] [Fintype G] [DecidableEq G]
    (x y : MonoidAlgebra R G) :
    groupTrace R G (x * y) =
      ∑ p ∈ Finset.univ.filter (fun p : G × G ↦ p.1 * p.2 = 1), x.coeff p.1 * y.coeff p.2 := by
  rw [groupTrace_apply]
  exact coeff_mul_antidiag x y 1 _ (by simp)

/-- The identity-coefficient trace commutes with the group `⋆`-involution. -/
theorem groupTrace_star {R G : Type*} [Semiring R] [StarRing R] [Group G]
    (x : MonoidAlgebra R G) :
    groupTrace R G (star x) = star (groupTrace R G x) := by simp

/-- Anti-multiplicativity `(x * y)* = y* * x*` of the group `⋆`-involution on
`MonoidAlgebra R G`. -/
theorem star_mul_eq {R G : Type*} [Semiring R] [StarRing R] [Group G]
    (x y : MonoidAlgebra R G) :
    star (x * y) = star y * star x := star_mul x y

/-- Cyclic invariance `groupTrace R G (x * y) = groupTrace R G (y * x)` over any commutative
coefficient semiring `R` and group `G`. -/
theorem groupTrace_mul_comm {R G : Type*} [CommSemiring R] [Group G]
    (x y : MonoidAlgebra R G) :
    groupTrace R G (x * y) = groupTrace R G (y * x) := by
  simpa only [groupTrace_apply] using coeff_one_mul_comm x y

end GroupTrace

/-! ### Frobenius inner product, norm, and Euclidean isometry -/

noncomputable section Frobenius

/-- Frobenius `𝕂`-inner product `⟨x, y⟩_F = (star x * y).coeff 1` on `MonoidAlgebra 𝕂 G`.
Enable with `open scoped GroupStarAlgebra`. -/
@[expose, instance_reducible]
def instInnerFrobenius {𝕂 G : Type*} [RCLike 𝕂] [Group G] : Inner 𝕂 (MonoidAlgebra 𝕂 G) :=
  ⟨fun x y ↦ (star x * y).coeff 1⟩
scoped[GroupStarAlgebra] attribute [instance] Papers.arxiv_2011_07717.instInnerFrobenius

private lemma coeff_star_mul_one_eq_sum_support {𝕂 G : Type*} [RCLike 𝕂] [Group G]
    (x y : MonoidAlgebra 𝕂 G) :
    (star x * y).coeff 1 = ∑ g ∈ y.coeff.support, star (x.coeff g) * y.coeff g := by
  rw [coeff_mul_apply_right, Finsupp.sum]
  exact Finset.sum_congr rfl fun g _ ↦ by simp

private lemma re_coeff_star_mul_self_eq_sum_support {𝕂 G : Type*} [RCLike 𝕂] [Group G]
    (x : MonoidAlgebra 𝕂 G) :
    RCLike.re ((star x * x).coeff 1) = ∑ g ∈ x.coeff.support, ‖x.coeff g‖ ^ 2 := by
  rw [coeff_star_mul_one_eq_sum_support, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Positive-definite `InnerProductSpace.Core` structure for the Frobenius inner product on
`MonoidAlgebra 𝕂 G`. Enable with `open scoped GroupStarAlgebra`. -/
@[expose, instance_reducible]
def frobeniusCore (𝕂 G : Type*) [RCLike 𝕂] [Group G] :
    InnerProductSpace.Core 𝕂 (MonoidAlgebra 𝕂 G) where
  inner x y := (star x * y).coeff 1
  conj_inner_symm x y := by
    simpa [RCLike.star_def, star_mul, star_star] using (coeff_star_of_group (star y * x) 1).symm
  re_inner_nonneg x := by
    rw [re_coeff_star_mul_self_eq_sum_support]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  add_left x y z := by rw [star_add, add_mul, coeff_add, Finsupp.add_apply]
  smul_left x y r := by
    rw [star_smul, smul_mul_assoc, coeff_smul, Finsupp.smul_apply, smul_eq_mul, RCLike.star_def]
  definite x hx := by
    have hre : ∑ g ∈ x.coeff.support, ‖x.coeff g‖ ^ 2 = 0 := by
      rw [← re_coeff_star_mul_self_eq_sum_support, hx, map_zero]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hre
    ext g
    by_cases hg : g ∈ x.coeff.support
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero g hg))
    · exact Finsupp.notMem_support_iff.mp hg
scoped[GroupStarAlgebra] attribute [instance] Papers.arxiv_2011_07717.frobeniusCore

/-- Frobenius `NormedAddCommGroup` structure on `MonoidAlgebra 𝕂 G`.
Enable with `open scoped GroupStarAlgebra`. -/
@[expose, instance_reducible]
def instNormedAddCommGroupFrobenius {𝕂 G : Type*} [RCLike 𝕂] [Group G] :
    NormedAddCommGroup (MonoidAlgebra 𝕂 G) :=
  (frobeniusCore 𝕂 G).toNormedAddCommGroup
scoped[GroupStarAlgebra] attribute [instance]
  Papers.arxiv_2011_07717.instNormedAddCommGroupFrobenius

/-- Frobenius `InnerProductSpace` structure over `𝕂` on `MonoidAlgebra 𝕂 G`.
Enable with `open scoped GroupStarAlgebra`. -/
@[expose, instance_reducible]
def instInnerProductSpaceFrobenius {𝕂 G : Type*} [RCLike 𝕂] [Group G] :
    InnerProductSpace 𝕂 (MonoidAlgebra 𝕂 G) :=
  InnerProductSpace.ofCore _
scoped[GroupStarAlgebra] attribute [instance]
  Papers.arxiv_2011_07717.instInnerProductSpaceFrobenius

/-- `IsScalarTower ℝ 𝕂 (MonoidAlgebra 𝕂 G)` compatibility for the canonical `ℝ`-action.
Enable with `open scoped GroupStarAlgebra`. -/
theorem instIsScalarTowerRealFrobenius {𝕂 G : Type*} [RCLike 𝕂] [Group G] :
    IsScalarTower ℝ 𝕂 (MonoidAlgebra 𝕂 G) :=
  ⟨fun r c x ↦ by ext g; exact smul_assoc r c (x.coeff g)⟩
scoped[GroupStarAlgebra] attribute [instance]
  Papers.arxiv_2011_07717.instIsScalarTowerRealFrobenius

/-- Real `NormedSpace` structure on `MonoidAlgebra 𝕂 G` compatible with its canonical `ℝ`-module
structure. Enable with `open scoped GroupStarAlgebra`. -/
@[expose, instance_reducible]
def instNormedSpaceRealFrobenius {𝕂 G : Type*} [RCLike 𝕂] [Group G] :
    NormedSpace ℝ (MonoidAlgebra 𝕂 G) where
  norm_smul_le r x := by
    rw [← algebraMap_smul 𝕂 r x, norm_smul]
    simp
scoped[GroupStarAlgebra] attribute [instance] Papers.arxiv_2011_07717.instNormedSpaceRealFrobenius

/-- For a finite group `G`, `MonoidAlgebra 𝕂 G` is a finitely generated `ℝ`-module.
Enable with `open scoped GroupStarAlgebra`. -/
theorem instModuleFiniteRealOfFinite {𝕂 G : Type*} [RCLike 𝕂] [Group G] [Finite G] :
    Module.Finite ℝ (MonoidAlgebra 𝕂 G) :=
  Module.Finite.trans 𝕂 (MonoidAlgebra 𝕂 G)
scoped[GroupStarAlgebra] attribute [instance]
  Papers.arxiv_2011_07717.instModuleFiniteRealOfFinite

section FrobeniusAPI

variable {𝕂 G : Type*} [RCLike 𝕂] [Group G]

/-- The Frobenius inner product on `MonoidAlgebra 𝕂 G` equals `groupTrace 𝕂 G (star x * y)`. -/
theorem frobenius_inner_eq_groupTrace (x y : MonoidAlgebra 𝕂 G) :
    inner 𝕂 x y = groupTrace 𝕂 G (star x * y) := (rfl)

/-- The Frobenius inner product on `MonoidAlgebra 𝕂 G` reads the identity coefficient of
`star x * y`. -/
theorem frobenius_inner_eq_coeff (x y : MonoidAlgebra 𝕂 G) :
    inner 𝕂 x y = (star x * y).coeff 1 := (rfl)

/-- Over a finite group `G`, the Frobenius inner product expands as
`∑ g : G, star (x.coeff g) * y.coeff g`. -/
theorem frobenius_inner_eq_sum [Fintype G] (x y : MonoidAlgebra 𝕂 G) :
    inner 𝕂 x y = ∑ g : G, star (x.coeff g) * y.coeff g := by
  rw [frobenius_inner_eq_groupTrace, groupTrace_mul_eq_sum_inv]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ by simp

/-- Conjugate symmetry `⟪x, y⟫ = star ⟪y, x⟫` of the Frobenius inner product. -/
theorem frobenius_inner_conj_symm (x y : MonoidAlgebra 𝕂 G) :
    inner 𝕂 x y = star (inner 𝕂 y x) := by rw [RCLike.star_def, inner_conj_symm]

/-- Definitional square-root formula `‖x‖ = √(re ⟪x, x⟫)` for the Frobenius norm. -/
theorem frobenius_norm_eq_sqrt (x : MonoidAlgebra 𝕂 G) :
    ‖x‖ = √(RCLike.re (inner 𝕂 x x)) := (rfl)

private lemma frobenius_norm_sq_eq_sum_support (x : MonoidAlgebra 𝕂 G) :
    ‖x‖ ^ 2 = ∑ g ∈ x.coeff.support, ‖x.coeff g‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕂), frobenius_inner_eq_coeff,
    re_coeff_star_mul_self_eq_sum_support]

/-- Over a finite group `G`, the squared Frobenius norm equals `∑ g : G, ‖x.coeff g‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_sum [Fintype G] (x : MonoidAlgebra 𝕂 G) :
    ‖x‖ ^ 2 = ∑ g : G, ‖x.coeff g‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_support]
  refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hg, norm_zero, sq, mul_zero]

/-- On basis monomials, `‖single g r‖ = ‖r‖`. -/
@[simp, grind =]
theorem frobenius_norm_single (g : G) (r : 𝕂) :
    ‖(single g r : MonoidAlgebra 𝕂 G)‖ = ‖r‖ := by
  rw [frobenius_norm_eq_sqrt, frobenius_inner_eq_coeff, star_single_of_group, single_mul_single,
    inv_mul_cancel, coeff_single, Finsupp.single_eq_same, RCLike.star_def, RCLike.conj_mul,
    ← RCLike.ofReal_pow, RCLike.ofReal_re, Real.sqrt_sq (norm_nonneg r)]

/-- Each group-element coefficient is bounded in norm by the Frobenius norm. -/
theorem norm_coeff_le_frobenius_norm (x : MonoidAlgebra 𝕂 G) (g : G) :
    ‖x.coeff g‖ ≤ ‖x‖ := by
  by_cases hg : g ∈ x.coeff.support
  · have hle : ‖x.coeff g‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_support]
      exact Finset.single_le_sum (f := fun h ↦ ‖x.coeff h‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hg
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hle)
  · rw [Finsupp.notMem_support_iff.mp hg, norm_zero]
    exact norm_nonneg x

/-- Triangle inequality for the Frobenius norm on `MonoidAlgebra 𝕂 G`. -/
theorem frobenius_norm_add_le (x y : MonoidAlgebra 𝕂 G) :
    ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y

/-- Cauchy–Schwarz inequality for the Frobenius inner product and norm on `MonoidAlgebra 𝕂 G`. -/
theorem frobenius_norm_inner_le (x y : MonoidAlgebra 𝕂 G) :
    ‖inner 𝕂 x y‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y

/-- Sharp submultiplicativity bound `‖x * y‖ ≤ √|G| * ‖x‖ * ‖y‖` for the Frobenius norm on a
finite group algebra `MonoidAlgebra 𝕂 G`. -/
theorem frobenius_norm_mul_le [Fintype G] (x y : MonoidAlgebra 𝕂 G) :
    ‖x * y‖ ≤ √(Fintype.card G : ℝ) * ‖x‖ * ‖y‖ := by
  have hcoeff : ∀ g : G, ‖(x * y).coeff g‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := fun g ↦ by
    have hsum : (x * y).coeff g = ∑ h : G, x.coeff h * y.coeff (h⁻¹ * g) := by
      rw [coeff_mul_apply_left, Finsupp.sum_fintype]
      intro h; simp
    have hle1 : ‖(x * y).coeff g‖ ≤ ∑ h : G, ‖x.coeff h‖ * ‖y.coeff (h⁻¹ * g)‖ := by
      rw [hsum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ ↦ by rw [norm_mul])
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun h : G ↦ ‖x.coeff h‖) (fun h : G ↦ ‖y.coeff (h⁻¹ * g)‖)
    have hy : ∑ h : G, ‖y.coeff (h⁻¹ * g)‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum]
      exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight g)) _ _ fun _ ↦ rfl
    rw [← frobenius_norm_sq_eq_sum x, hy] at hcs
    have hle2 : ‖(x * y).coeff g‖ ≤ √(‖x‖ ^ 2) * √(‖y‖ ^ 2) := hle1.trans hcs
    rw [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (norm_nonneg y)] at hle2
    exact (pow_le_pow_left₀ (norm_nonneg _) hle2 2).trans_eq (mul_pow _ _ 2)
  have hsq : ‖x * y‖ ^ 2 ≤ (√(Fintype.card G : ℝ) * ‖x‖ * ‖y‖) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum]
    calc
      ∑ g : G, ‖(x * y).coeff g‖ ^ 2 ≤ ∑ _g : G, ‖x‖ ^ 2 * ‖y‖ ^ 2 :=
        Finset.sum_le_sum fun g _ ↦ hcoeff g
      _ = (Fintype.card G : ℝ) * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by simp
      _ = (√(Fintype.card G : ℝ) * ‖x‖ * ‖y‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)

/-- The group `⋆`-involution preserves the Frobenius norm. -/
@[simp]
theorem norm_star_of_group (x : MonoidAlgebra 𝕂 G) : ‖star x‖ = ‖x‖ := by
  rw [frobenius_norm_eq_sqrt, frobenius_norm_eq_sqrt, frobenius_inner_eq_coeff,
    frobenius_inner_eq_coeff, star_star, coeff_one_mul_comm]

end FrobeniusAPI

/-- Canonical `𝕂`-linear isometric equivalence between a finite group algebra `MonoidAlgebra 𝕂 G`
with the Frobenius norm and `EuclideanSpace 𝕂 G`. -/
def frobeniusLinearIsometryEquiv (𝕂 G : Type*) [RCLike 𝕂] [Group G] [Fintype G] :
    MonoidAlgebra 𝕂 G ≃ₗᵢ[𝕂] EuclideanSpace 𝕂 G where
  toFun x := WithLp.toLp 2 fun g ↦ x.coeff g
  invFun v := ofCoeff (Finsupp.equivFunOnFinite.symm v.ofLp)
  map_add' x y := by ext g; simp
  map_smul' r x := by ext g; simp
  left_inv x := by ext g; simp
  right_inv v := by ext g; dsimp
  norm_map' x := by
    have hsq : ‖(WithLp.toLp 2 fun g ↦ x.coeff g : EuclideanSpace 𝕂 G)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq_sum]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Definitional formula for `Papers.arxiv_2011_07717.frobeniusLinearIsometryEquiv`. -/
theorem frobeniusLinearIsometryEquiv_def (𝕂 G : Type*) [RCLike 𝕂] [Group G] [Fintype G]
    (x : MonoidAlgebra 𝕂 G) :
    frobeniusLinearIsometryEquiv 𝕂 G x = WithLp.toLp 2 fun g ↦ x.coeff g := (rfl)

@[simp, grind =]
theorem frobeniusLinearIsometryEquiv_apply {𝕂 G : Type*} [RCLike 𝕂] [Group G] [Fintype G]
    (x : MonoidAlgebra 𝕂 G) (g : G) :
    (frobeniusLinearIsometryEquiv 𝕂 G x).ofLp g = x.coeff g := (rfl)

@[simp, grind =]
theorem frobeniusLinearIsometryEquiv_symm_apply {𝕂 G : Type*} [RCLike 𝕂] [Group G] [Fintype G]
    (v : EuclideanSpace 𝕂 G) (g : G) :
    ((frobeniusLinearIsometryEquiv 𝕂 G).symm v).coeff g = v.ofLp g := by
  rw [← frobeniusLinearIsometryEquiv_apply, LinearIsometryEquiv.apply_symm_apply]

end Frobenius

/-! ### Ensemble space, centroid, cubic mean-field vector field, and well-posedness -/

noncomputable section FlockDynamics

/-- The `L²` ensemble space `PiLp 2 (fun _ : Fin N ↦ MonoidAlgebra 𝕂 G)` of `N`-agent
configurations in `MonoidAlgebra 𝕂 G`. -/
abbrev FlockEnsemble (𝕂 G : Type*) [Semiring 𝕂] (N : ℕ) : Type _ :=
  PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G

section EnsembleAlgebra

variable {𝕂 G : Type*} [RCLike 𝕂] [Group G] {N : ℕ}

private lemma star_real_smul (r : ℝ) (x : MonoidAlgebra 𝕂 G) :
    star (r • x) = r • star x := by
  rw [← algebraMap_smul 𝕂 r x, star_smul, RCLike.star_def, RCLike.conj_ofReal,
    algebraMap_smul]

private lemma real_smul_mul_assoc (r : ℝ) (x y : MonoidAlgebra 𝕂 G) :
    (r • x) * y = r • (x * y) := by
  rw [← algebraMap_smul 𝕂 r x, smul_mul_assoc, algebraMap_smul]

private lemma mul_real_smul_comm (r : ℝ) (x y : MonoidAlgebra 𝕂 G) :
    x * (r • y) = r • (x * y) := by
  rw [← algebraMap_smul 𝕂 r y, mul_smul_comm, algebraMap_smul]

/-- Arithmetic mean (centroid) `N⁻¹ • ∑ i : Fin N, X i` of an ensemble
`X : PiLp 2 (fun _ : Fin N ↦ MonoidAlgebra 𝕂 G)`. -/
def flockCentroid (X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) : MonoidAlgebra 𝕂 G :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, X.ofLp i

/-- Definitional formula for `Papers.arxiv_2011_07717.flockCentroid`. -/
theorem flockCentroid_def (X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) :
    flockCentroid X = (N : ℝ)⁻¹ • ∑ i : Fin N, X.ofLp i := (rfl)

@[simp, grind =]
theorem coeff_flockCentroid (X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) (g : G) :
    (flockCentroid X).coeff g = (N : ℝ)⁻¹ • ∑ i : Fin N, (X.ofLp i).coeff g := by
  simp [flockCentroid_def]

@[simp, grind =]
theorem star_flockCentroid (X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) :
    star (flockCentroid X) = (N : ℝ)⁻¹ • ∑ i : Fin N, star (X.ofLp i) := by
  rw [flockCentroid_def, star_real_smul]
  exact congrArg ((N : ℝ)⁻¹ • ·) (map_sum (starAddEquiv : MonoidAlgebra 𝕂 G ≃+ _) _ _)

@[simp]
theorem flockCentroid_const [NeZero N] (x : MonoidAlgebra 𝕂 G) :
    flockCentroid (WithLp.toLp 2 fun _ : Fin N ↦ x) = x := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [flockCentroid_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ N x, smul_smul, inv_mul_cancel₀ hN, one_smul]

/-- Triangle-inequality bound `‖flockCentroid X‖ ≤ N⁻¹ * ∑ i, ‖X i‖` on the centroid norm. -/
theorem norm_flockCentroid_le (X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) :
    ‖flockCentroid X‖ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖X.ofLp i‖ := by
  rw [flockCentroid_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- Cubic mean-field aggregation vector field
`i ↦ κ • (flockCentroid X * star (X i) * X i - X i * star (flockCentroid X) * X i)` on
`PiLp 2 (fun _ : Fin N ↦ MonoidAlgebra 𝕂 G)`. -/
def flockVectorField (κ : ℝ) (X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) :
    PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G :=
  WithLp.toLp 2 fun i ↦
    κ • (flockCentroid X * star (X.ofLp i) * X.ofLp i -
      X.ofLp i * star (flockCentroid X) * X.ofLp i)

/-- Definitional formula for `Papers.arxiv_2011_07717.flockVectorField`. -/
theorem flockVectorField_def (κ : ℝ) (X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) :
    flockVectorField κ X =
      WithLp.toLp 2 fun i ↦
        κ • (flockCentroid X * star (X.ofLp i) * X.ofLp i -
          X.ofLp i * star (flockCentroid X) * X.ofLp i) := (rfl)

@[simp, grind =]
theorem flockVectorField_apply (κ : ℝ) (X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) (i : Fin N) :
    (flockVectorField κ X).ofLp i =
      κ • (flockCentroid X * star (X.ofLp i) * X.ofLp i -
        X.ofLp i * star (flockCentroid X) * X.ofLp i) := (rfl)

/-- Pairwise-interaction sum expansion of `Papers.arxiv_2011_07717.flockVectorField` equivalent to
the mean-field centroid form. -/
theorem flockVectorField_eq_sum (κ : ℝ) (X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G)
    (i : Fin N) :
    (flockVectorField κ X).ofLp i =
      (κ / (N : ℝ)) • ∑ k : Fin N,
        (X.ofLp k * star (X.ofLp i) * X.ofLp i - X.ofLp i * star (X.ofLp k) * X.ofLp i) := by
  rw [flockVectorField_apply, flockCentroid_def, star_real_smul, real_smul_mul_assoc,
    real_smul_mul_assoc, mul_real_smul_comm, real_smul_mul_assoc, ← smul_sub, smul_smul,
    ← div_eq_mul_inv]
  congr 1
  rw [star_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

/-- Over a finite group `G`, the `g`-coefficient of `u * star v * w` expands as
`∑ g₁, ∑ g₂, u.coeff g₁ * star (v.coeff g₂) * w.coeff (g₂ * g₁⁻¹ * g)`. -/
theorem coeff_mul_star_mul [Fintype G] (u v w : MonoidAlgebra 𝕂 G) (g : G) :
    (u * star v * w).coeff g =
      ∑ g₁ : G, ∑ g₂ : G, u.coeff g₁ * star (v.coeff g₂) * w.coeff (g₂ * g₁⁻¹ * g) := by
  have h1 : (u * star v * w).coeff g = ∑ h : G, (u * star v).coeff h * w.coeff (h⁻¹ * g) := by
    rw [coeff_mul_apply_left, Finsupp.sum_fintype]
    intro h; simp
  have h2 : ∀ h : G, (u * star v).coeff h =
      ∑ g₁ : G, u.coeff g₁ * star (v.coeff (h⁻¹ * g₁)) := fun h ↦ by
    rw [coeff_mul_apply_left, Finsupp.sum_fintype]
    · exact Finset.sum_congr rfl fun g₁ _ ↦ by simp [mul_inv_rev]
    · intro g₁; simp
  rw [h1]
  simp_rw [h2, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
  let e : G ≃ G := ⟨fun h ↦ h⁻¹ * g₁, fun g₂ ↦ g₁ * g₂⁻¹, fun h ↦ by group, fun g₂ ↦ by group⟩
  refine Fintype.sum_equiv e _ _ fun h ↦ ?_
  have he : (g₁ * (e h)⁻¹)⁻¹ * g = e h * g₁⁻¹ * g := by dsimp [e]; group
  simp [e, mul_assoc]

/-- Coefficientwise expansion of `Papers.arxiv_2011_07717.flockVectorField` over a finite group
`G`. -/
theorem coeff_flockVectorField [Fintype G] (κ : ℝ)
    (X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) (i : Fin N) (g : G) :
    ((flockVectorField κ X).ofLp i).coeff g =
      κ • ∑ g₁ : G, ∑ g₂ : G,
        ((flockCentroid X).coeff g₁ * star ((X.ofLp i).coeff g₂) *
            (X.ofLp i).coeff (g₂ * g₁⁻¹ * g) -
          (X.ofLp i).coeff g₁ * star ((flockCentroid X).coeff g₂) *
            (X.ofLp i).coeff (g₂ * g₁⁻¹ * g)) := by
  rw [flockVectorField_apply, coeff_smul, Finsupp.smul_apply, coeff_sub, Finsupp.sub_apply,
    coeff_mul_star_mul, coeff_mul_star_mul]
  congr 1
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_sub_distrib _ _).symm

/-- Radial orthogonality: `re ⟪v, u * star v * v - v * star u * v⟫ = 0` for all `u, v` in
`MonoidAlgebra 𝕂 G`. -/
theorem re_inner_mul_star_mul_sub_eq_zero (u v : MonoidAlgebra 𝕂 G) :
    RCLike.re (inner 𝕂 v (u * star v * v - v * star u * v)) = 0 := by
  rw [frobenius_inner_eq_coeff, mul_sub, coeff_sub, Finsupp.sub_apply]
  have hstar : star (star v * (v * star u * v)) = star v * (u * star v * v) := by
    simp [mul_assoc]
  have hcoeff : (star v * (u * star v * v)).coeff 1 =
      star ((star v * (v * star u * v)).coeff 1) := by
    rw [← hstar, coeff_star_of_group, inv_one]
  rw [hcoeff, RCLike.star_def, map_sub, RCLike.conj_re, sub_self]

/-- Each component `(flockVectorField κ X) i` is real-orthogonal to `X i` with respect to the
Frobenius inner product. -/
theorem re_inner_flockVectorField_eq_zero (κ : ℝ) (X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G)
    (i : Fin N) :
    RCLike.re (inner 𝕂 (X.ofLp i) ((flockVectorField κ X).ofLp i)) = 0 := by
  rw [flockVectorField_apply, ← algebraMap_smul 𝕂 κ, inner_smul_right, RCLike.re_ofReal_mul,
    re_inner_mul_star_mul_sub_eq_zero, mul_zero]

end EnsembleAlgebra

section SolutionsAndWellPosedness

variable {𝕂 G : Type*} [RCLike 𝕂] [Group G] {N : ℕ}

/-- A trajectory `X : ℝ → PiLp 2 (fun _ : Fin N ↦ MonoidAlgebra 𝕂 G)` solves the group-ring
aggregation system with coupling strength `κ` if `X' t = flockVectorField κ (X t)` for every
`t : ℝ`. -/
def IsFlockSolution (κ : ℝ) (X : ℝ → PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) : Prop :=
  ∀ t : ℝ, HasDerivAt X (flockVectorField κ (X t)) t

/-- Definitional characterization of `Papers.arxiv_2011_07717.IsFlockSolution`. -/
theorem isFlockSolution_def (κ : ℝ) (X : ℝ → PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) :
    IsFlockSolution κ X ↔ ∀ t : ℝ, HasDerivAt X (flockVectorField κ (X t)) t := Iff.rfl

private lemma hasDerivAt_piLp_iff {E : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {f : ℝ → PiLp 2 E} {f' : PiLp 2 E} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin N, HasDerivAt (fun s ↦ (f s).ofLp i) (f'.ofLp i) t := by
  let e := PiLp.continuousLinearEquiv 2 ℝ E
  constructor
  · intro hf i
    exact hasDerivAt_pi.mp (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf) i
  · intro hf
    exact e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hf)

/-- Componentwise characterization of `Papers.arxiv_2011_07717.IsFlockSolution`. -/
theorem isFlockSolution_iff_componentwise (κ : ℝ)
    (X : ℝ → PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) :
    IsFlockSolution κ X ↔
      ∀ i : Fin N, ∀ t : ℝ,
        HasDerivAt (fun s ↦ (X s).ofLp i) ((flockVectorField κ (X t)).ofLp i) t := by
  simp_rw [isFlockSolution_def, hasDerivAt_piLp_iff]
  exact forall_comm

private lemma hasDerivAt_coeff_iff [Finite G] {f : ℝ → MonoidAlgebra 𝕂 G}
    {f' : MonoidAlgebra 𝕂 G} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ g : G, HasDerivAt (fun s ↦ (f s).coeff g) (f'.coeff g) t := by
  cases nonempty_fintype G
  let eG : MonoidAlgebra 𝕂 G ≃L[ℝ] (G → 𝕂) :=
    ((frobeniusLinearIsometryEquiv 𝕂 G).restrictScalars ℝ).toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : G ↦ 𝕂)
  constructor
  · intro hf g
    exact hasDerivAt_pi.mp (eG.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf) g
  · intro hf
    convert eG.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hf)
      using 1
    · ext s : 1; exact (eG.symm_apply_apply (f s)).symm
    · exact (eG.symm_apply_apply f').symm

/-- Over a finite group `G`, each group-element coefficient `s ↦ ((X s) i).coeff g` of a solution
`X` satisfies the componentwise cubic differential equation. -/
theorem hasDerivAt_coeff_of_isFlockSolution [Fintype G] {κ : ℝ}
    {X : ℝ → PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G} (hX : IsFlockSolution κ X)
    (i : Fin N) (g : G) (t : ℝ) :
    HasDerivAt (fun s ↦ ((X s).ofLp i).coeff g)
      (κ • ∑ g₁ : G, ∑ g₂ : G,
        ((flockCentroid (X t)).coeff g₁ * star (((X t).ofLp i).coeff g₂) *
            ((X t).ofLp i).coeff (g₂ * g₁⁻¹ * g) -
          ((X t).ofLp i).coeff g₁ * star ((flockCentroid (X t)).coeff g₂) *
            ((X t).ofLp i).coeff (g₂ * g₁⁻¹ * g))) t := by
  rw [← coeff_flockVectorField]
  exact hasDerivAt_coeff_iff.mp ((isFlockSolution_iff_componentwise κ X).mp hX i t) g

/-- Over a finite group `G`, `IsFlockSolution κ X` is equivalent to the system of scalar
differential equations for all coefficients `((X s) i).coeff g`. -/
theorem isFlockSolution_iff_coeff [Fintype G] (κ : ℝ)
    (X : ℝ → PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) :
    IsFlockSolution κ X ↔
      ∀ i : Fin N, ∀ g : G, ∀ t : ℝ,
        HasDerivAt (fun s ↦ ((X s).ofLp i).coeff g)
          (κ • ∑ g₁ : G, ∑ g₂ : G,
            ((flockCentroid (X t)).coeff g₁ * star (((X t).ofLp i).coeff g₂) *
                ((X t).ofLp i).coeff (g₂ * g₁⁻¹ * g) -
              ((X t).ofLp i).coeff g₁ * star ((flockCentroid (X t)).coeff g₂) *
                ((X t).ofLp i).coeff (g₂ * g₁⁻¹ * g))) t := by
  refine ⟨fun hX i g t ↦ hasDerivAt_coeff_of_isFlockSolution hX i g t, fun h ↦ ?_⟩
  rw [isFlockSolution_iff_componentwise]
  intro i t
  refine hasDerivAt_coeff_iff.mpr fun g ↦ ?_
  rw [coeff_flockVectorField]
  exact h i g t

private lemma hasDerivAt_norm_sq_of_hasDerivAt
    {f : ℝ → MonoidAlgebra 𝕂 G} {f' : MonoidAlgebra 𝕂 G} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * RCLike.re (inner 𝕂 (f t) f')) t := by
  convert (RCLike.reCLM (K := 𝕂)).hasFDerivAt.comp_hasDerivAt t (hf.inner 𝕂 hf) using 1
  · ext s; exact InnerProductSpace.norm_sq_eq_re_inner (f s)
  · change 2 * RCLike.re (inner 𝕂 (f t) f') = RCLike.re (inner 𝕂 (f t) f' + inner 𝕂 f' (f t))
    rw [map_add, ← inner_conj_symm (f t) f', RCLike.conj_re, two_mul]

private lemma norm_const_of_re_inner_deriv_eq_zero {f f' : ℝ → MonoidAlgebra 𝕂 G}
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (horth : ∀ t : ℝ, RCLike.re (inner 𝕂 (f t) (f' t)) = 0) (t : ℝ) :
    ‖f t‖ = ‖f 0‖ := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun τ ↦ ‖f τ‖ ^ 2) 0 s := fun s ↦ by
    have h0 := hasDerivAt_norm_sq_of_hasDerivAt (hf s)
    rwa [horth s, mul_zero] at h0
  have hsq : ‖f t‖ ^ 2 = ‖f 0‖ ^ 2 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Conservation of individual Frobenius norms along any solution of the group-ring flock system:
`‖(X t) i‖ = ‖(X 0) i‖` for all `t : ℝ` and `i : Fin N`. -/
theorem norm_eq_of_isFlockSolution {κ : ℝ}
    {X : ℝ → PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G} (hX : IsFlockSolution κ X)
    (t : ℝ) (i : Fin N) :
    ‖(X t).ofLp i‖ = ‖(X 0).ofLp i‖ :=
  norm_const_of_re_inner_deriv_eq_zero
    (fun s ↦ (isFlockSolution_iff_componentwise κ X).mp hX i s)
    (fun s ↦ re_inner_flockVectorField_eq_zero κ (X s) i) t

/-- Unit-sphere invariance: if `‖(X 0) i‖ = 1` for every `i : Fin N`, then `‖(X t) i‖ = 1` for all
`t : ℝ` and `i : Fin N` along any solution `IsFlockSolution κ X`. -/
theorem unit_norm_of_isFlockSolution {κ : ℝ}
    {X : ℝ → PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G} (hX : IsFlockSolution κ X)
    (h0 : ∀ i : Fin N, ‖(X 0).ofLp i‖ = 1) (t : ℝ) (i : Fin N) :
    ‖(X t).ofLp i‖ = 1 := by rw [norm_eq_of_isFlockSolution hX t i, h0 i]

/-! #### Radial truncation and global existence/uniqueness -/

private def radialScale {E : Type*} [NormedAddCommGroup E] (R₀ : ℝ) (x : E) : ℝ :=
  min 1 (R₀ / ‖x‖)

private def radialRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R₀ : ℝ)
    (x : E) : E :=
  radialScale R₀ x • x

private lemma radialRetract_eq_self_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R₀ : ℝ} {x : E} (hx : ‖x‖ ≤ R₀) :
    radialRetract R₀ x = x := by
  by_cases hx0 : x = 0
  · subst hx0; exact smul_zero _
  · rw [radialRetract, radialScale, min_eq_left ((one_le_div (norm_pos_iff.mpr hx0)).mpr hx),
      one_smul]

private lemma radialRetract_eq_div_smul_of_lt_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R₀ : ℝ} (hR₀ : 0 < R₀) {x : E} (hx : R₀ < ‖x‖) :
    radialRetract R₀ x = (R₀ / ‖x‖) • x :=
  congrArg (· • x) (min_eq_right ((div_le_one (hR₀.trans hx)).mpr hx.le))

private lemma norm_radialRetract_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R₀ : ℝ} (hR₀ : 0 < R₀) (x : E) :
    ‖radialRetract R₀ x‖ ≤ R₀ := by
  rcases le_or_gt ‖x‖ R₀ with hx | hx
  · rwa [radialRetract_eq_self_of_norm_le hx]
  · have hpos : 0 < ‖x‖ := hR₀.trans hx
    rw [radialRetract_eq_div_smul_of_lt_norm hR₀ hx, norm_smul,
      Real.norm_of_nonneg (div_nonneg hR₀.le hpos.le), div_mul_cancel₀ R₀ hpos.ne']

private lemma norm_radialRetract_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R₀ : ℝ} (hR₀ : 0 < R₀) (x y : E) :
    ‖radialRetract R₀ x - radialRetract R₀ y‖ ≤ 2 * ‖x - y‖ := by
  have hmixed : ∀ {a b : E}, ‖a‖ ≤ R₀ → R₀ < ‖b‖ →
      ‖radialRetract R₀ a - radialRetract R₀ b‖ ≤ 2 * ‖a - b‖ := fun {a b} ha hb ↦ by
    have hbpos : 0 < ‖b‖ := hR₀.trans hb
    have hdiv_lt : R₀ / ‖b‖ < 1 := (div_lt_one hbpos).mpr hb
    rw [radialRetract_eq_self_of_norm_le ha, radialRetract_eq_div_smul_of_lt_norm hR₀ hb]
    have hsplit : a - (R₀ / ‖b‖) • b = (a - b) + (1 - R₀ / ‖b‖) • b := by
      rw [sub_smul, one_smul, sub_add_sub_cancel]
    calc
      ‖a - (R₀ / ‖b‖) • b‖ ≤ ‖a - b‖ + ‖(1 - R₀ / ‖b‖) • b‖ := hsplit ▸ norm_add_le _ _
      _ = ‖a - b‖ + (‖b‖ - R₀) := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hdiv_lt.le), sub_mul, one_mul,
          div_mul_cancel₀ R₀ hbpos.ne']
      _ ≤ ‖a - b‖ + (‖b‖ - ‖a‖) := by gcongr
      _ ≤ ‖a - b‖ + ‖a - b‖ := by
        gcongr; exact (norm_sub_norm_le b a).trans_eq (norm_sub_rev b a)
      _ = 2 * ‖a - b‖ := (two_mul _).symm
  rcases le_or_gt ‖x‖ R₀ with hx | hx
  · rcases le_or_gt ‖y‖ R₀ with hy | hy
    · rw [radialRetract_eq_self_of_norm_le hx, radialRetract_eq_self_of_norm_le hy]
      linarith [norm_nonneg (x - y)]
    · exact hmixed hx hy
  · rcases le_or_gt ‖y‖ R₀ with hy | hy
    · rw [norm_sub_rev, norm_sub_rev x y]; exact hmixed hy hx
    · have hxpos : 0 < ‖x‖ := hR₀.trans hx
      have hypos : 0 < ‖y‖ := hR₀.trans hy
      have hxdiv : R₀ / ‖x‖ ≤ 1 := (div_le_one hxpos).mpr hx.le
      rw [radialRetract_eq_div_smul_of_lt_norm hR₀ hx, radialRetract_eq_div_smul_of_lt_norm hR₀ hy]
      have hsplit : (R₀ / ‖x‖) • x - (R₀ / ‖y‖) • y =
          (R₀ / ‖x‖) • (x - y) + (R₀ / ‖x‖ - R₀ / ‖y‖) • y := by
        rw [smul_sub, sub_smul, sub_add_sub_cancel]
      have hdiff : |R₀ / ‖x‖ - R₀ / ‖y‖| * ‖y‖ = (R₀ / ‖x‖) * |‖y‖ - ‖x‖| := by
        have h1 : R₀ / ‖x‖ - R₀ / ‖y‖ = (R₀ / (‖x‖ * ‖y‖)) * (‖y‖ - ‖x‖) := by
          field_simp [hxpos.ne', hypos.ne']
        rw [h1, abs_mul, abs_of_pos (div_pos hR₀ (mul_pos hxpos hypos))]
        field_simp [hxpos.ne', hypos.ne']
      calc
        ‖(R₀ / ‖x‖) • x - (R₀ / ‖y‖) • y‖
          ≤ ‖(R₀ / ‖x‖) • (x - y)‖ + ‖(R₀ / ‖x‖ - R₀ / ‖y‖) • y‖ := hsplit ▸ norm_add_le _ _
        _ = (R₀ / ‖x‖) * ‖x - y‖ + (R₀ / ‖x‖) * |‖y‖ - ‖x‖| := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hR₀.le hxpos.le),
            Real.norm_eq_abs, hdiff]
        _ ≤ 1 * ‖x - y‖ + 1 * ‖x - y‖ := by
          gcongr; rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
        _ = 2 * ‖x - y‖ := by ring

private lemma norm_triple_mul_sub_le [Fintype G] {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {a₁ b₁ c₁ a₂ b₂ c₂ : MonoidAlgebra 𝕂 G}
    (hb₁ : ‖b₁‖ ≤ R₀) (hc₁ : ‖c₁‖ ≤ R₀) (ha₂ : ‖a₂‖ ≤ R₀) (hb₂ : ‖b₂‖ ≤ R₀) :
    ‖a₁ * b₁ * c₁ - a₂ * b₂ * c₂‖ ≤
      (Fintype.card G : ℝ) * R₀ ^ 2 * (‖a₁ - a₂‖ + ‖b₁ - b₂‖ + ‖c₁ - c₂‖) := by
  let M : ℝ := √(Fintype.card G : ℝ)
  have hMsq : M * M = (Fintype.card G : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have htri (u v w : MonoidAlgebra 𝕂 G) : ‖u * v * w‖ ≤ (Fintype.card G : ℝ) * ‖u‖ * ‖v‖ * ‖w‖ :=
    calc
      ‖u * v * w‖ ≤ M * ‖u * v‖ * ‖w‖ := frobenius_norm_mul_le (u * v) w
      _ ≤ M * (M * ‖u‖ * ‖v‖) * ‖w‖ := by gcongr; exact frobenius_norm_mul_le u v
      _ = (Fintype.card G : ℝ) * ‖u‖ * ‖v‖ * ‖w‖ := by rw [← hMsq]; ring
  have hdecomp : a₁ * b₁ * c₁ - a₂ * b₂ * c₂ =
      (a₁ - a₂) * b₁ * c₁ + a₂ * (b₁ - b₂) * c₁ + a₂ * b₂ * (c₁ - c₂) := by noncomm_ring
  rw [hdecomp]
  calc
    ‖(a₁ - a₂) * b₁ * c₁ + a₂ * (b₁ - b₂) * c₁ + a₂ * b₂ * (c₁ - c₂)‖
      ≤ ‖(a₁ - a₂) * b₁ * c₁‖ + ‖a₂ * (b₁ - b₂) * c₁‖ + ‖a₂ * b₂ * (c₁ - c₂)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ (Fintype.card G : ℝ) * ‖a₁ - a₂‖ * ‖b₁‖ * ‖c₁‖ +
          (Fintype.card G : ℝ) * ‖a₂‖ * ‖b₁ - b₂‖ * ‖c₁‖ +
          (Fintype.card G : ℝ) * ‖a₂‖ * ‖b₂‖ * ‖c₁ - c₂‖ := by
      gcongr <;> exact htri _ _ _
    _ ≤ (Fintype.card G : ℝ) * ‖a₁ - a₂‖ * R₀ * R₀ +
          (Fintype.card G : ℝ) * R₀ * ‖b₁ - b₂‖ * R₀ +
          (Fintype.card G : ℝ) * R₀ * R₀ * ‖c₁ - c₂‖ := by gcongr
    _ = (Fintype.card G : ℝ) * R₀ ^ 2 * (‖a₁ - a₂‖ + ‖b₁ - b₂‖ + ‖c₁ - c₂‖) := by ring

private lemma lipschitzWith_piLp_of_apply {E : Type*} [NormedAddCommGroup E]
    {F : (PiLp 2 fun _ : Fin N ↦ E) → PiLp 2 fun _ : Fin N ↦ E} {L : ℝ} (hL : 0 ≤ L)
    (hcomp : ∀ X Y i, ‖(F X - F Y).ofLp i‖ ≤ L * ‖X - Y‖) :
    ∃ K : ℝ≥0, LipschitzWith K F := by
  let C : ℝ := √(N : ℝ) * L
  have hC : 0 ≤ C := by positivity
  refine ⟨⟨C, hC⟩, LipschitzWith.of_dist_le_mul fun X Y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖F X - F Y‖ ≤ C * ‖X - Y‖
  have hsq : ‖F X - F Y‖ ^ 2 ≤ (C * ‖X - Y‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i : Fin N, ‖(F X - F Y).ofLp i‖ ^ 2 ≤ ∑ _i : Fin N, (L * ‖X - Y‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcomp X Y i) 2
      _ = (N : ℝ) * (L * ‖X - Y‖) ^ 2 := by simp
      _ = (C * ‖X - Y‖) ^ 2 := by
        dsimp [C]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), mul_assoc]
  have hrhs : 0 ≤ C * ‖X - Y‖ := mul_nonneg hC (norm_nonneg _)
  exact nonneg_le_nonneg_of_sq_le_sq hrhs (by simpa only [sq] using hsq)

private def truncFlockVectorField (κ R₀ : ℝ)
    (X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) :
    PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G :=
  let u : MonoidAlgebra 𝕂 G := (N : ℝ)⁻¹ • ∑ k : Fin N, radialRetract R₀ (X.ofLp k)
  WithLp.toLp 2 fun i ↦
    let y := radialRetract R₀ (X.ofLp i)
    κ • (u * star y * y - y * star u * y)

private lemma truncFlockVectorField_eq_flockVectorField {κ R₀ : ℝ}
    {X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G} (hX : ∀ i : Fin N, ‖X.ofLp i‖ ≤ R₀) :
    truncFlockVectorField κ R₀ X = flockVectorField κ X := by
  ext i
  have hret : ∀ k : Fin N, radialRetract R₀ (X.ofLp k) = X.ofLp k := fun k ↦
    radialRetract_eq_self_of_norm_le (hX k)
  simp [truncFlockVectorField, flockVectorField_apply, flockCentroid_def, hret]

private lemma smul_cubic_sub (c : ℝ) (u x : MonoidAlgebra 𝕂 G) :
    u * star (c • x) * (c • x) - (c • x) * star u * (c • x) =
      (c * c) • (u * star x * x - x * star u * x) := by
  rw [star_real_smul, mul_real_smul_comm, mul_real_smul_comm, real_smul_mul_assoc,
    mul_real_smul_comm, real_smul_mul_assoc, real_smul_mul_assoc, smul_smul, smul_smul,
    ← smul_sub]

private lemma re_inner_truncFlockVectorField_eq_zero (κ R₀ : ℝ)
    (X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) (i : Fin N) :
    RCLike.re (inner 𝕂 (X.ofLp i) ((truncFlockVectorField κ R₀ X).ofLp i)) = 0 := by
  let u : MonoidAlgebra 𝕂 G := (N : ℝ)⁻¹ • ∑ k : Fin N, radialRetract R₀ (X.ofLp k)
  let c : ℝ := radialScale R₀ (X.ofLp i)
  have hterm : (truncFlockVectorField κ R₀ X).ofLp i =
      (κ * (c * c)) • (u * star (X.ofLp i) * X.ofLp i - X.ofLp i * star u * X.ofLp i) := by
    change κ • (u * star (c • X.ofLp i) * (c • X.ofLp i) -
        (c • X.ofLp i) * star u * (c • X.ofLp i)) = _
    rw [smul_cubic_sub, smul_smul]
  rw [hterm, ← algebraMap_smul 𝕂 (κ * (c * c)), inner_smul_right, RCLike.re_ofReal_mul,
    re_inner_mul_star_mul_sub_eq_zero, mul_zero]

private lemma norm_inv_nat_smul_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ} (hB : 0 ≤ B) (v : Fin N → E) (hv : ∀ k, ‖v k‖ ≤ B) :
    ‖(N : ℝ)⁻¹ • ∑ k : Fin N, v k‖ ≤ B := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [hB]
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    calc
      ‖(N : ℝ)⁻¹ • ∑ k : Fin N, v k‖
        ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖v k‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, B := by gcongr with k _; exact hv k
      _ = B := by simp [inv_mul_cancel_left₀ hNpos.ne']

private lemma exists_lipschitzWith_truncFlockVectorField [Finite G] (κ : ℝ) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ K : ℝ≥0,
      LipschitzWith K (truncFlockVectorField (𝕂 := 𝕂) (G := G) (N := N) κ R₀) := by
  cases nonempty_fintype G
  refine lipschitzWith_piLp_of_apply (L := |κ| * (12 * ((Fintype.card G : ℝ) * R₀ ^ 2)))
    (by positivity) fun X Y i ↦ ?_
  let uX : MonoidAlgebra 𝕂 G := (N : ℝ)⁻¹ • ∑ k : Fin N, radialRetract R₀ (X.ofLp k)
  let uY : MonoidAlgebra 𝕂 G := (N : ℝ)⁻¹ • ∑ k : Fin N, radialRetract R₀ (Y.ofLp k)
  have huX : ‖uX‖ ≤ R₀ := norm_inv_nat_smul_sum_le hR₀.le _ fun _ ↦ norm_radialRetract_le hR₀ _
  have huY : ‖uY‖ ≤ R₀ := norm_inv_nat_smul_sum_le hR₀.le _ fun _ ↦ norm_radialRetract_le hR₀ _
  have hret_diff : ∀ k : Fin N,
      ‖radialRetract R₀ (X.ofLp k) - radialRetract R₀ (Y.ofLp k)‖ ≤ 2 * ‖X - Y‖ := fun k ↦
    (norm_radialRetract_sub_le hR₀ _ _).trans (mul_le_mul_of_nonneg_left
      (PiLp.norm_apply_le (X - Y) k) zero_le_two)
  have hu_diff : ‖uX - uY‖ ≤ 2 * ‖X - Y‖ := by
    have hsub : uX - uY =
        (N : ℝ)⁻¹ • ∑ k : Fin N, (radialRetract R₀ (X.ofLp k) - radialRetract R₀ (Y.ofLp k)) := by
      simp [uX, uY, smul_sub, Finset.sum_sub_distrib]
    rw [hsub]
    exact norm_inv_nat_smul_sum_le (by positivity) _ hret_diff
  let xᵢ : MonoidAlgebra 𝕂 G := radialRetract R₀ (X.ofLp i)
  let yᵢ : MonoidAlgebra 𝕂 G := radialRetract R₀ (Y.ofLp i)
  have hxᵢ : ‖xᵢ‖ ≤ R₀ := norm_radialRetract_le hR₀ _
  have hyᵢ : ‖yᵢ‖ ≤ R₀ := norm_radialRetract_le hR₀ _
  have hsx : ‖star xᵢ‖ ≤ R₀ := by rwa [norm_star_of_group]
  have hsy : ‖star yᵢ‖ ≤ R₀ := by rwa [norm_star_of_group]
  have hsuX : ‖star uX‖ ≤ R₀ := by rwa [norm_star_of_group]
  have hsuY : ‖star uY‖ ≤ R₀ := by rwa [norm_star_of_group]
  have hxy : ‖xᵢ - yᵢ‖ ≤ 2 * ‖X - Y‖ := hret_diff i
  have hstar_xy : ‖star xᵢ - star yᵢ‖ ≤ 2 * ‖X - Y‖ := by rwa [← star_sub, norm_star_of_group]
  have hstar_u : ‖star uX - star uY‖ ≤ 2 * ‖X - Y‖ := by rwa [← star_sub, norm_star_of_group]
  have h1 := norm_triple_mul_sub_le (a₁ := uX) (c₂ := yᵢ) hR₀.le hsx hxᵢ huY hsy
  have h2 := norm_triple_mul_sub_le (a₁ := xᵢ) (c₂ := yᵢ) hR₀.le hsuX hxᵢ hyᵢ hsuY
  have hrewrite : (truncFlockVectorField κ R₀ X - truncFlockVectorField κ R₀ Y).ofLp i =
      κ • ((uX * star xᵢ * xᵢ - uY * star yᵢ * yᵢ) -
        (xᵢ * star uX * xᵢ - yᵢ * star uY * yᵢ)) := by
    change κ • (uX * star xᵢ * xᵢ - xᵢ * star uX * xᵢ) -
        κ • (uY * star yᵢ * yᵢ - yᵢ * star uY * yᵢ) = _
    rw [← smul_sub, sub_sub_sub_comm]
  rw [hrewrite, norm_smul, Real.norm_eq_abs]
  calc
    |κ| * ‖(uX * star xᵢ * xᵢ - uY * star yᵢ * yᵢ) -
          (xᵢ * star uX * xᵢ - yᵢ * star uY * yᵢ)‖
      ≤ |κ| * (‖uX * star xᵢ * xᵢ - uY * star yᵢ * yᵢ‖ +
          ‖xᵢ * star uX * xᵢ - yᵢ * star uY * yᵢ‖) := by gcongr; exact norm_sub_le _ _
    _ ≤ |κ| * ((Fintype.card G : ℝ) * R₀ ^ 2 * (‖uX - uY‖ + ‖star xᵢ - star yᵢ‖ + ‖xᵢ - yᵢ‖) +
          (Fintype.card G : ℝ) * R₀ ^ 2 * (‖xᵢ - yᵢ‖ + ‖star uX - star uY‖ + ‖xᵢ - yᵢ‖)) := by
        gcongr
    _ ≤ |κ| * ((Fintype.card G : ℝ) * R₀ ^ 2 * (2 * ‖X - Y‖ + 2 * ‖X - Y‖ + 2 * ‖X - Y‖) +
          (Fintype.card G : ℝ) * R₀ ^ 2 * (2 * ‖X - Y‖ + 2 * ‖X - Y‖ + 2 * ‖X - Y‖)) := by
        gcongr
    _ = (|κ| * (12 * ((Fintype.card G : ℝ) * R₀ ^ 2))) * ‖X - Y‖ := by ring

/-- Global existence and uniqueness of solutions to the group-ring flock system over any finite
group `G`: for every coupling constant `κ : ℝ` and initial ensemble `X₀`, there exists a unique
global trajectory `X` satisfying `IsFlockSolution κ X` and `X 0 = X₀`. -/
theorem existsUnique_isFlockSolution [Finite G] (κ : ℝ)
    (X₀ : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) :
    ∃! X : ℝ → PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G,
      IsFlockSolution κ X ∧ X 0 = X₀ := by
  let R₀ : ℝ := ‖X₀‖ + 1
  have hR₀ : 0 < R₀ := by positivity
  obtain ⟨K, hLip⟩ := exists_lipschitzWith_truncFlockVectorField (𝕂 := 𝕂) (G := G) (N := N) κ hR₀
  let φFlow := TauCeti.flowOfLipschitz (truncFlockVectorField κ R₀) hLip
  let X : ℝ → PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G := fun t ↦ φFlow t X₀
  have hX_zero : X 0 = X₀ := Flow.map_zero_apply φFlow X₀
  have hX_trunc : ∀ t : ℝ, HasDerivAt X (truncFlockVectorField κ R₀ (X t)) t :=
    fun t ↦ TauCeti.hasDerivAt_flowOfLipschitz hLip X₀ t
  have hX_norm : ∀ t : ℝ, ∀ i : Fin N, ‖(X t).ofLp i‖ ≤ R₀ := fun t i ↦ by
    have hconst := norm_const_of_re_inner_deriv_eq_zero
      (fun s ↦ hasDerivAt_piLp_iff.mp (hX_trunc s) i)
      (fun s ↦ re_inner_truncFlockVectorField_eq_zero κ R₀ (X s) i) t
    rw [hconst, hX_zero]
    exact (PiLp.norm_apply_le X₀ i).trans (by linarith)
  have hX_sol : IsFlockSolution κ X := fun t ↦ by
    rw [← truncFlockVectorField_eq_flockVectorField (hX_norm t)]
    exact hX_trunc t
  refine ⟨X, ⟨hX_sol, hX_zero⟩, ?_⟩
  rintro Y ⟨hY_sol, hY_zero⟩
  have hY_norm : ∀ t : ℝ, ∀ i : Fin N, ‖(Y t).ofLp i‖ ≤ R₀ := fun t i ↦ by
    rw [norm_eq_of_isFlockSolution hY_sol t i, hY_zero]
    exact (PiLp.norm_apply_le X₀ i).trans (by linarith)
  have hY_trunc : ∀ t : ℝ, HasDerivAt Y (truncFlockVectorField κ R₀ (Y t)) t := fun t ↦ by
    rw [truncFlockVectorField_eq_flockVectorField (hY_norm t)]
    exact hY_sol t
  ext t : 1
  rw [TauCeti.eq_flowOfLipschitz hLip hY_trunc t, hY_zero]

/-- The unique global solution `t ↦ flockSolution κ X₀ t` of the group-ring flock system over a
finite group `G` starting at `X₀`. -/
def flockSolution [Finite G] (κ : ℝ) (X₀ : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) :
    ℝ → PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G :=
  (existsUnique_isFlockSolution κ X₀).choose

/-- `Papers.arxiv_2011_07717.flockSolution κ X₀` solves `IsFlockSolution κ`. -/
theorem isFlockSolution_flockSolution [Finite G] (κ : ℝ)
    (X₀ : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) :
    IsFlockSolution κ (flockSolution κ X₀) :=
  (existsUnique_isFlockSolution κ X₀).choose_spec.1.1

@[simp, grind =]
theorem flockSolution_zero [Finite G] (κ : ℝ)
    (X₀ : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) :
    flockSolution κ X₀ 0 = X₀ :=
  (existsUnique_isFlockSolution κ X₀).choose_spec.1.2

/-- Any global solution `Y` of `IsFlockSolution κ Y` equals `flockSolution κ (Y 0)`. -/
theorem eq_flockSolution_of_isFlockSolution [Finite G] {κ : ℝ}
    {Y : ℝ → PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G} (hY : IsFlockSolution κ Y) :
    Y = flockSolution κ (Y 0) :=
  (existsUnique_isFlockSolution κ (Y 0)).choose_spec.2 Y ⟨hY, rfl⟩

end SolutionsAndWellPosedness

/-! ### Kuramoto phase reduction on trivial groups -/

section KuramotoReduction

private lemma exp_I_sub_exp_neg_I (r : ℝ) :
    Complex.exp (Complex.I * (r : ℂ)) - Complex.exp (-Complex.I * (r : ℂ)) =
      2 * Complex.I * (Real.sin r : ℂ) := by
  have h1 : Complex.exp (Complex.I * (r : ℂ)) =
      (Real.cos r : ℂ) + (Real.sin r : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (-Complex.I * (r : ℂ)) =
      (Real.cos r : ℂ) - (Real.sin r : ℂ) * Complex.I := by
    have hneg : -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [h1, h2]
  ring

/-- Over `ℂ` and a trivial group `G` (`[Subsingleton G]`), a differentiable phase ansatz
`X t i = single 1 (exp (I * θ i t))` solves `IsFlockSolution κ X` if and only if `θ` satisfies the
identical-oscillator Kuramoto equations `θ' i t = (2 * κ / N) * ∑ k, sin (θ k t - θ i t)`. -/
theorem isFlockSolution_exp_iff_kuramoto {G : Type*} [Group G] [Subsingleton G] {N : ℕ}
    (κ : ℝ) {θ θ' : Fin N → ℝ → ℝ}
    (hθ : ∀ i : Fin N, ∀ t : ℝ, HasDerivAt (θ i) (θ' i t) t) :
    IsFlockSolution κ
      (fun t ↦ WithLp.toLp 2
        fun i : Fin N ↦ single (1 : G) (Complex.exp (Complex.I * (θ i t : ℂ)))) ↔
      ∀ t : ℝ, ∀ i : Fin N,
        θ' i t = (2 * κ / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ k t - θ i t) := by
  let _ : Fintype G := Fintype.ofSubsingleton (1 : G)
  let X : ℝ → PiLp 2 fun _ : Fin N ↦ MonoidAlgebra ℂ G :=
    fun t ↦ WithLp.toLp 2 fun i ↦ single (1 : G) (Complex.exp (Complex.I * (θ i t : ℂ)))
  have hf_deriv : ∀ i : Fin N, ∀ t : ℝ,
      HasDerivAt (fun s ↦ ((X s).ofLp i).coeff 1)
        (Complex.exp (Complex.I * (θ i t : ℂ)) * (Complex.I * (θ' i t : ℂ))) t := fun i t ↦ by
    have hfun : (fun s ↦ ((X s).ofLp i).coeff 1) =
        fun s ↦ Complex.exp (Complex.I * (θ i s : ℂ)) := by ext s; simp [X]
    rw [hfun]
    exact (((hθ i t).ofReal_comp).const_mul Complex.I).cexp
  have hrhs_eq : ∀ i : Fin N, ∀ t : ℝ,
      ((flockVectorField κ (X t)).ofLp i).coeff 1 =
        Complex.exp (Complex.I * (θ i t : ℂ)) *
          (Complex.I * (((2 * κ / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ k t - θ i t) : ℝ) : ℂ)) := by
    intro i t
    rw [← groupTrace_apply, flockVectorField_eq_sum]
    change groupTrace ℂ G (((κ / (N : ℝ) : ℝ) : ℂ) • _) = _
    rw [map_smul, map_sum]
    have hterm : ∀ k : Fin N,
        groupTrace ℂ G ((X t).ofLp k * star ((X t).ofLp i) * (X t).ofLp i -
          (X t).ofLp i * star ((X t).ofLp k) * (X t).ofLp i) =
          Complex.exp (Complex.I * (θ i t : ℂ)) *
            (2 * Complex.I * (Real.sin (θ k t - θ i t) : ℂ)) := fun k ↦ by
      let e_i := Complex.exp (Complex.I * (θ i t : ℂ))
      let e_k := Complex.exp (Complex.I * (θ k t : ℂ))
      have hconj : ∀ r : ℝ, (starRingEnd ℂ) (Complex.exp (Complex.I * (r : ℂ))) =
          Complex.exp (-Complex.I * (r : ℂ)) := fun r ↦ by
        rw [← Complex.exp_conj]; simp
      have h1 : e_k * star e_i * e_i =
          e_i * Complex.exp (Complex.I * ((θ k t - θ i t : ℝ) : ℂ)) := by
        change e_k * (starRingEnd ℂ) e_i * e_i = _
        dsimp only [e_i, e_k]
        rw [hconj, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      have h2 : e_i * star e_k * e_i =
          e_i * Complex.exp (-Complex.I * ((θ k t - θ i t : ℝ) : ℂ)) := by
        change e_i * (starRingEnd ℂ) e_k * e_i = _
        dsimp only [e_i, e_k]
        rw [hconj, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      change groupTrace ℂ G (single (1 : G) e_k * star (single (1 : G) e_i) * single (1 : G) e_i -
          single (1 : G) e_i * star (single (1 : G) e_k) * single (1 : G) e_i) = _
      simp only [groupTrace_apply, star_single_of_group, inv_one, single_mul_single, one_mul,
        coeff_sub, Finsupp.sub_apply, coeff_single, Finsupp.single_eq_same]
      rw [h1, h2, ← mul_sub, exp_I_sub_exp_neg_I]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [smul_eq_mul]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, Complex.ofReal_sum]
    ring
  rw [isFlockSolution_iff_coeff]
  simp_rw [← coeff_flockVectorField]
  constructor
  · intro h t i
    have heq := (hf_deriv i t).unique (h i 1 t)
    rw [hrhs_eq i t] at heq
    exact Complex.ofReal_injective
      (mul_left_cancel₀ Complex.I_ne_zero (mul_left_cancel₀ (Complex.exp_ne_zero _) heq))
  · intro h i g t
    rw [Subsingleton.elim g 1, hrhs_eq i t, ← h t i]
    exact hf_deriv i t

private def kuramotoVectorField {N : ℕ} (κ : ℝ) (Θ : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ (2 * κ / (N : ℝ)) * ∑ k : Fin N, Real.sin (Θ.ofLp k - Θ.ofLp i)

private lemma exists_lipschitzWith_kuramotoVectorField {N : ℕ} (κ : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (kuramotoVectorField (N := N) κ) := by
  refine lipschitzWith_piLp_of_apply (L := |2 * κ / (N : ℝ)| * ((N : ℝ) * 2))
    (by positivity) fun Θ₁ Θ₂ i ↦ ?_
  change |(2 * κ / (N : ℝ)) * ∑ k : Fin N, Real.sin (Θ₁.ofLp k - Θ₁.ofLp i) -
      (2 * κ / (N : ℝ)) * ∑ k : Fin N, Real.sin (Θ₂.ofLp k - Θ₂.ofLp i)| ≤ _
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  calc
    |2 * κ / (N : ℝ)| *
        |∑ k : Fin N, (Real.sin (Θ₁.ofLp k - Θ₁.ofLp i) - Real.sin (Θ₂.ofLp k - Θ₂.ofLp i))|
      ≤ |2 * κ / (N : ℝ)| *
          ∑ k : Fin N, |Real.sin (Θ₁.ofLp k - Θ₁.ofLp i) - Real.sin (Θ₂.ofLp k - Θ₂.ofLp i)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ |2 * κ / (N : ℝ)| * ∑ k : Fin N, |(Θ₁.ofLp k - Θ₁.ofLp i) - (Θ₂.ofLp k - Θ₂.ofLp i)| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
          have hsin := Real.lipschitzWith_sin.dist_le_mul
            (Θ₁.ofLp k - Θ₁.ofLp i) (Θ₂.ofLp k - Θ₂.ofLp i)
          rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hsin) (abs_nonneg _)
    _ ≤ |2 * κ / (N : ℝ)| * ∑ _k : Fin N, (2 * ‖Θ₁ - Θ₂‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
          rw [sub_sub_sub_comm]
          calc
            |(Θ₁ - Θ₂).ofLp k - (Θ₁ - Θ₂).ofLp i|
              ≤ |(Θ₁ - Θ₂).ofLp k| + |(Θ₁ - Θ₂).ofLp i| := abs_sub _ _
            _ = ‖(Θ₁ - Θ₂).ofLp k‖ + ‖(Θ₁ - Θ₂).ofLp i‖ := by simp
            _ ≤ ‖Θ₁ - Θ₂‖ + ‖Θ₁ - Θ₂‖ :=
              add_le_add (PiLp.norm_apply_le (Θ₁ - Θ₂) k) (PiLp.norm_apply_le (Θ₁ - Θ₂) i)
            _ = 2 * ‖Θ₁ - Θ₂‖ := (two_mul _).symm) (abs_nonneg _)
    _ = (|2 * κ / (N : ℝ)| * ((N : ℝ) * 2)) * ‖Θ₁ - Θ₂‖ := by simp [mul_assoc]

/-- Every unit-norm solution of `IsFlockSolution κ X` on `MonoidAlgebra ℂ G` over a trivial group
`G` (`[Subsingleton G]`) is represented by smooth phase functions `θ : Fin N → ℝ → ℝ` solving the
Kuramoto model. -/
theorem exists_kuramoto_phases_of_isFlockSolution {G : Type*} [Group G] [Subsingleton G]
    {N : ℕ} {κ : ℝ} {X : ℝ → PiLp 2 fun _ : Fin N ↦ MonoidAlgebra ℂ G}
    (hX : IsFlockSolution κ X) (h0 : ∀ i : Fin N, ‖(X 0).ofLp i‖ = 1) :
    ∃ θ : Fin N → ℝ → ℝ,
      (∀ t : ℝ, ∀ i : Fin N,
        (X t).ofLp i = single 1 (Complex.exp (Complex.I * (θ i t : ℂ)))) ∧
      (∀ t : ℝ, ∀ i : Fin N,
        HasDerivAt (θ i) ((2 * κ / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ k t - θ i t)) t) := by
  obtain ⟨K, hLip⟩ := exists_lipschitzWith_kuramotoVectorField (N := N) κ
  let φKur := TauCeti.flowOfLipschitz (kuramotoVectorField κ) hLip
  let Θ₀ : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun i ↦ Complex.arg (((X 0).ofLp i).coeff 1)
  let θ : Fin N → ℝ → ℝ := fun i t ↦ (φKur t Θ₀).ofLp i
  have hθ_deriv : ∀ i : Fin N, ∀ t : ℝ,
      HasDerivAt (θ i) ((2 * κ / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ k t - θ i t)) t :=
    fun i t ↦ hasDerivAt_piLp_iff.mp (TauCeti.hasDerivAt_flowOfLipschitz hLip Θ₀ t) i
  let Y : ℝ → PiLp 2 fun _ : Fin N ↦ MonoidAlgebra ℂ G :=
    fun t ↦ WithLp.toLp 2 fun i ↦ single (1 : G) (Complex.exp (Complex.I * (θ i t : ℂ)))
  have hY : IsFlockSolution κ Y :=
    (isFlockSolution_exp_iff_kuramoto κ hθ_deriv).mpr fun _ _ ↦ rfl
  have hY0 : Y 0 = X 0 := by
    ext i g
    rw [Subsingleton.elim g 1]
    have hsingle : (X 0).ofLp i = single 1 (((X 0).ofLp i).coeff 1) := by
      ext h; rw [Subsingleton.elim h 1]; simp
    have hnorm : ‖((X 0).ofLp i).coeff 1‖ = 1 := by
      have h1 := h0 i
      rwa [hsingle, frobenius_norm_single] at h1
    have hθ0 : θ i 0 = Complex.arg (((X 0).ofLp i).coeff 1) := by
      change (φKur 0 Θ₀).ofLp i = _
      rw [Flow.map_zero_apply φKur Θ₀]
    change (single (1 : G) (Complex.exp (Complex.I * (θ i 0 : ℂ)))).coeff 1 =
      ((X 0).ofLp i).coeff 1
    rw [coeff_single, Finsupp.single_eq_same, hθ0, mul_comm]
    calc
      Complex.exp ((Complex.arg (((X 0).ofLp i).coeff 1) : ℂ) * Complex.I)
        = (‖((X 0).ofLp i).coeff 1‖ : ℂ) *
            Complex.exp ((Complex.arg (((X 0).ofLp i).coeff 1) : ℂ) * Complex.I) := by
          rw [hnorm, Complex.ofReal_one, one_mul]
      _ = ((X 0).ofLp i).coeff 1 := Complex.norm_mul_exp_arg_mul_I _
  have hXY : X = Y := by
    rw [eq_flockSolution_of_isFlockSolution hX, eq_flockSolution_of_isFlockSolution hY, hY0]
  exact ⟨θ, fun t i ↦ by rw [hXY], fun t i ↦ hθ_deriv i t⟩

end KuramotoReduction

/-! ### Group automorphism extension and symmetry of the flock ODE -/

section AutomorphismInvariance

/-- `R`-algebra automorphism of `MonoidAlgebra R G` extending a group automorphism
`φ : MulAut G`. -/
def autExtend (R : Type*) {G : Type*} [CommSemiring R] [Group G] (φ : MulAut G) :
    MonoidAlgebra R G ≃ₐ[R] MonoidAlgebra R G :=
  domCongr R R φ

/-- Definitional formula `autExtend R φ = domCongr R R φ`. -/
theorem autExtend_def (R : Type*) {G : Type*} [CommSemiring R] [Group G] (φ : MulAut G) :
    autExtend R φ = domCongr R R φ := (rfl)

@[simp, grind =]
theorem autExtend_single (R : Type*) {G : Type*} [CommSemiring R] [Group G] (φ : MulAut G)
    (g : G) (r : R) :
    autExtend R φ (single g r) = single (φ g) r := domCongr_single φ g r

@[simp, grind =]
theorem coeff_autExtend (R : Type*) {G : Type*} [CommSemiring R] [Group G] (φ : MulAut G)
    (x : MonoidAlgebra R G) (g : G) :
    (autExtend R φ x).coeff g = x.coeff (φ.symm g) := coeff_domCongr φ x g

@[simp, grind =]
theorem autExtend_symm (R : Type*) {G : Type*} [CommSemiring R] [Group G] (φ : MulAut G) :
    (autExtend R φ).symm = autExtend R φ.symm := (rfl)

@[simp]
theorem autExtend_refl (R G : Type*) [CommSemiring R] [Group G] :
    autExtend R (1 : MulAut G) = AlgEquiv.refl := by ext x g; simp [MulAut.one_def]

@[simp]
theorem autExtend_trans (R : Type*) {G : Type*} [CommSemiring R] [Group G] (φ ψ : MulAut G) :
    (autExtend R φ).trans (autExtend R ψ) = autExtend R (φ.trans ψ) := by ext x g; simp

/-- Multiplicativity `autExtend R φ (x * y) = autExtend R φ x * autExtend R φ y` of the extended
group automorphism. -/
theorem autExtend_mul (R : Type*) {G : Type*} [CommSemiring R] [Group G] (φ : MulAut G)
    (x y : MonoidAlgebra R G) :
    autExtend R φ (x * y) = autExtend R φ x * autExtend R φ y := map_mul (autExtend R φ) x y

/-- Star-compatibility `autExtend R φ (star x) = star (autExtend R φ x)` of the extended group
automorphism. -/
@[simp, grind =]
theorem autExtend_star (R : Type*) {G : Type*} [CommSemiring R] [StarRing R] [Group G]
    (φ : MulAut G) (x : MonoidAlgebra R G) :
    autExtend R φ (star x) = star (autExtend R φ x) := mapDomainAlgHom_star R φ.toMonoidHom x

@[grind =]
theorem groupTrace_autExtend (R : Type*) {G : Type*} [CommSemiring R] [Group G] (φ : MulAut G)
    (x : MonoidAlgebra R G) :
    groupTrace R G (autExtend R φ x) = groupTrace R G x := by simp

@[simp, grind =]
theorem inner_autExtend {𝕂 G : Type*} [RCLike 𝕂] [Group G] (φ : MulAut G)
    (x y : MonoidAlgebra 𝕂 G) :
    inner 𝕂 (autExtend 𝕂 φ x) (autExtend 𝕂 φ y) = inner 𝕂 x y := by
  rw [frobenius_inner_eq_coeff, frobenius_inner_eq_coeff, ← autExtend_star, ← autExtend_mul,
    coeff_autExtend, map_one]

@[simp, grind =]
theorem norm_autExtend {𝕂 G : Type*} [RCLike 𝕂] [Group G] (φ : MulAut G)
    (x : MonoidAlgebra 𝕂 G) :
    ‖autExtend 𝕂 φ x‖ = ‖x‖ := by
  rw [frobenius_norm_eq_sqrt, frobenius_norm_eq_sqrt, inner_autExtend]

/-- `autExtend 𝕂 φ` commutes with taking the ensemble centroid. -/
theorem flockCentroid_autExtend {𝕂 G : Type*} [RCLike 𝕂] [Group G] {N : ℕ} (φ : MulAut G)
    (X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) :
    flockCentroid (WithLp.toLp 2 fun i ↦ autExtend 𝕂 φ (X.ofLp i)) =
      autExtend 𝕂 φ (flockCentroid X) := by
  rw [flockCentroid_def, flockCentroid_def, ← algebraMap_smul 𝕂 (N : ℝ)⁻¹,
    ← algebraMap_smul 𝕂 (N : ℝ)⁻¹, map_smul, map_sum]

/-- `autExtend 𝕂 φ` intertwines `Papers.arxiv_2011_07717.flockVectorField` componentwise. -/
theorem flockVectorField_autExtend {𝕂 G : Type*} [RCLike 𝕂] [Group G] {N : ℕ} (κ : ℝ)
    (φ : MulAut G) (X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) (i : Fin N) :
    (flockVectorField κ (WithLp.toLp 2 fun k ↦ autExtend 𝕂 φ (X.ofLp k))).ofLp i =
      autExtend 𝕂 φ ((flockVectorField κ X).ofLp i) := by
  rw [flockVectorField_apply, flockVectorField_apply, flockCentroid_autExtend,
    ← algebraMap_smul 𝕂 κ, ← algebraMap_smul 𝕂 κ, map_smul, map_sub]
  simp only [autExtend_mul, autExtend_star]

/-- Invariance of the group-ring flock system under `MulAut G`: pushing every agent along
`autExtend 𝕂 φ` sends solutions of `IsFlockSolution κ` to solutions of `IsFlockSolution κ`. -/
theorem isFlockSolution_autExtend {𝕂 G : Type*} [RCLike 𝕂] [Group G] {N : ℕ} {κ : ℝ}
    {X : ℝ → PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G} (hX : IsFlockSolution κ X)
    (φ : MulAut G) :
    IsFlockSolution κ (fun t ↦ WithLp.toLp 2 fun i ↦ autExtend 𝕂 φ ((X t).ofLp i)) := by
  let L : MonoidAlgebra 𝕂 G ≃ₗᵢ[ℝ] MonoidAlgebra 𝕂 G :=
    { toFun := autExtend 𝕂 φ
      invFun := autExtend 𝕂 φ.symm
      map_add' := map_add (autExtend 𝕂 φ)
      map_smul' r x := by
        rw [RingHom.id_apply, ← algebraMap_smul 𝕂 r x, ← algebraMap_smul 𝕂 r (autExtend 𝕂 φ x),
          map_smul]
      left_inv x := (autExtend 𝕂 φ).symm_apply_apply x
      right_inv x := (autExtend 𝕂 φ).apply_symm_apply x
      norm_map' := norm_autExtend φ }
  rw [isFlockSolution_iff_componentwise]
  intro i t
  rw [flockVectorField_autExtend]
  exact L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((isFlockSolution_iff_componentwise κ X).mp hX i t)

end AutomorphismInvariance

/-! ### Equilibrium sets and their unconditional coincidence -/

section EquilibriumSets

/-- Equilibrium set `ℰ(𝕂[G])` of ensemble configurations where every cubic interaction term
`flockCentroid X * star (X i) * X i - X i * star (flockCentroid X) * X i` vanishes. -/
def equilibriumSet (𝕂 G : Type*) [RCLike 𝕂] [Group G] (N : ℕ) :
    Set (PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) :=
  {X | ∀ i : Fin N,
    flockCentroid X * star (X.ofLp i) * X.ofLp i -
      X.ofLp i * star (flockCentroid X) * X.ofLp i = 0}

/-- Commutator-vanishing set `ℳ(𝕂[G])` of ensemble configurations where
`flockCentroid X * star (X i) - X i * star (flockCentroid X) = 0` for every agent `i`. -/
def commutatorEquilibriumSet (𝕂 G : Type*) [RCLike 𝕂] [Group G] (N : ℕ) :
    Set (PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) :=
  {X | ∀ i : Fin N, flockCentroid X * star (X.ofLp i) - X.ofLp i * star (flockCentroid X) = 0}

/-- Definitional formula for `Papers.arxiv_2011_07717.equilibriumSet`. -/
theorem equilibriumSet_def (𝕂 G : Type*) [RCLike 𝕂] [Group G] (N : ℕ) :
    equilibriumSet 𝕂 G N =
      {X | ∀ i : Fin N,
        flockCentroid X * star (X.ofLp i) * X.ofLp i -
          X.ofLp i * star (flockCentroid X) * X.ofLp i = 0} := (rfl)

/-- Definitional formula for `Papers.arxiv_2011_07717.commutatorEquilibriumSet`. -/
theorem commutatorEquilibriumSet_def (𝕂 G : Type*) [RCLike 𝕂] [Group G] (N : ℕ) :
    commutatorEquilibriumSet 𝕂 G N =
      {X | ∀ i : Fin N,
        flockCentroid X * star (X.ofLp i) - X.ofLp i * star (flockCentroid X) = 0} := (rfl)

@[simp, grind =]
theorem mem_equilibriumSet_iff {𝕂 G : Type*} [RCLike 𝕂] [Group G] {N : ℕ}
    {X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G} :
    X ∈ equilibriumSet 𝕂 G N ↔
      ∀ i : Fin N,
        flockCentroid X * star (X.ofLp i) * X.ofLp i -
          X.ofLp i * star (flockCentroid X) * X.ofLp i = 0 := Iff.rfl

@[simp, grind =]
theorem mem_commutatorEquilibriumSet_iff {𝕂 G : Type*} [RCLike 𝕂] [Group G] {N : ℕ}
    {X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G} :
    X ∈ commutatorEquilibriumSet 𝕂 G N ↔
      ∀ i : Fin N, flockCentroid X * star (X.ofLp i) - X.ofLp i * star (flockCentroid X) = 0 :=
  Iff.rfl

/-- For nonzero coupling `κ ≠ 0`, an ensemble lies in `equilibriumSet 𝕂 G N` if and only if it is
a rest point of `flockVectorField κ`. -/
theorem mem_equilibriumSet_iff_flockVectorField_eq_zero {𝕂 G : Type*} [RCLike 𝕂] [Group G]
    {N : ℕ} {κ : ℝ} (hκ : κ ≠ 0) {X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G} :
    X ∈ equilibriumSet 𝕂 G N ↔ flockVectorField κ X = 0 := by
  rw [mem_equilibriumSet_iff, PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [flockVectorField_apply, PiLp.zero_apply, smul_eq_zero_iff_right hκ]

/-- Every completely synchronized (constant) ensemble `(x, …, x)` belongs to
`equilibriumSet 𝕂 G N`. -/
theorem const_mem_equilibriumSet {𝕂 G : Type*} [RCLike 𝕂] [Group G] {N : ℕ}
    (x : MonoidAlgebra 𝕂 G) :
    (WithLp.toLp 2 fun _ : Fin N ↦ x) ∈ equilibriumSet 𝕂 G N := by
  rcases eq_or_ne N 0 with rfl | hN
  · intro i; exact Fin.elim0 i
  · have _ : NeZero N := ⟨hN⟩
    intro i; simp

/-- The equilibrium set `equilibriumSet 𝕂 G N` is always nonempty. -/
theorem equilibriumSet_nonempty (𝕂 G : Type*) [RCLike 𝕂] [Group G] (N : ℕ) :
    (equilibriumSet 𝕂 G N).Nonempty :=
  ⟨WithLp.toLp 2 fun _ : Fin N ↦ 0, const_mem_equilibriumSet 0⟩

private lemma continuous_mul_of_finite {𝕂 G : Type*} [RCLike 𝕂] [Group G] [Finite G] :
    Continuous fun p : MonoidAlgebra 𝕂 G × MonoidAlgebra 𝕂 G ↦ p.1 * p.2 := by
  cases nonempty_fintype G
  let e : MonoidAlgebra 𝕂 G ≃L[ℝ] (G → 𝕂) :=
    ((frobeniusLinearIsometryEquiv 𝕂 G).restrictScalars ℝ).toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : G ↦ 𝕂)
  rw [← e.toHomeomorph.comp_continuous_iff, continuous_pi_iff]
  intro g
  have hfun : (fun p : MonoidAlgebra 𝕂 G × MonoidAlgebra 𝕂 G ↦
        (e.toHomeomorph ∘ fun q : MonoidAlgebra 𝕂 G × MonoidAlgebra 𝕂 G ↦ q.1 * q.2) p g) =
      fun p ↦ ∑ h : G, p.1.coeff h * p.2.coeff (h⁻¹ * g) := by
    ext p
    have hp : e (p.1 * p.2) g = (p.1 * p.2).coeff g := (rfl)
    change e (p.1 * p.2) g = _
    rw [hp, coeff_mul_apply_left, Finsupp.sum_fintype]
    intro h; simp
  rw [hfun]
  have hc : ∀ k : G, Continuous fun x : MonoidAlgebra 𝕂 G ↦ x.coeff k := fun k ↦
    (continuous_apply k).comp e.continuous
  fun_prop

private lemma continuous_star_of_group {𝕂 G : Type*} [RCLike 𝕂] [Group G] :
    Continuous (star : MonoidAlgebra 𝕂 G → MonoidAlgebra 𝕂 G) :=
  (Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← star_sub, norm_star_of_group]).continuous

/-- Over a finite group `G`, the equilibrium set `equilibriumSet 𝕂 G N` is closed in
`PiLp 2 (fun _ : Fin N ↦ MonoidAlgebra 𝕂 G)`. -/
theorem isClosed_equilibriumSet (𝕂 G : Type*) [RCLike 𝕂] [Group G] [Finite G] (N : ℕ) :
    IsClosed (equilibriumSet 𝕂 G N) := by
  have hcent : Continuous (flockCentroid :
      (PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G) → MonoidAlgebra 𝕂 G) := by
    rw [funext flockCentroid_def]
    have hproj : ∀ i : Fin N,
        Continuous fun X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G ↦ X.ofLp i :=
      fun i ↦ PiLp.continuous_apply 2 _ i
    fun_prop
  have heq : equilibriumSet 𝕂 G N =
      ⋂ i : Fin N,
        (fun X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G ↦
          flockCentroid X * star (X.ofLp i) * X.ofLp i -
            X.ofLp i * star (flockCentroid X) * X.ofLp i) ⁻¹' {0} := by ext X; simp
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_singleton.preimage ?_
  have hi : Continuous fun X : PiLp 2 fun _ : Fin N ↦ MonoidAlgebra 𝕂 G ↦ X.ofLp i :=
    PiLp.continuous_apply 2 _ i
  have h1 := continuous_mul_of_finite.comp (hcent.prodMk (continuous_star_of_group.comp hi))
  have h2 := continuous_mul_of_finite.comp (hi.prodMk (continuous_star_of_group.comp hcent))
  exact (continuous_mul_of_finite.comp (h1.prodMk hi)).sub
    (continuous_mul_of_finite.comp (h2.prodMk hi))

/-- Inclusion `commutatorEquilibriumSet 𝕂 G N ⊆ equilibriumSet 𝕂 G N`. -/
theorem commutatorEquilibriumSet_subset_equilibriumSet (𝕂 G : Type*) [RCLike 𝕂] [Group G]
    (N : ℕ) :
    commutatorEquilibriumSet 𝕂 G N ⊆ equilibriumSet 𝕂 G N := by
  intro X hX i
  rw [← sub_mul, mem_commutatorEquilibriumSet_iff.mp hX i, zero_mul]

/-- Pure `⋆`-algebra cancellation in `MonoidAlgebra 𝕂 G`: if `(u * star v - v * star u) * v = 0`,
then `u * star v - v * star u = 0`. -/
theorem mul_star_sub_eq_zero_of_mul_self_eq_zero {𝕂 G : Type*} [RCLike 𝕂] [Group G]
    {u v : MonoidAlgebra 𝕂 G} (h : (u * star v - v * star u) * v = 0) :
    u * star v - v * star u = 0 := by
  let w : MonoidAlgebra 𝕂 G := u * star v - v * star u
  have hw_star : star w = -w := by simp [w, sub_eq_add_neg, add_comm]
  have hvw : star v * w = 0 := by
    have h0 : star (w * v) = 0 := by rw [h, star_zero]
    rwa [star_mul, hw_star, mul_neg, neg_eq_zero] at h0
  have hsw_v : star w * v = 0 := by rw [hw_star, neg_mul, h, neg_zero]
  have hinner : inner 𝕂 w w = 0 := by
    rw [frobenius_inner_eq_coeff]
    have hmul : star w * w = (star w * u) * star v := by
      calc
        star w * w = star w * (u * star v - v * star u) := rfl
        _ = (star w * u) * star v - (star w * v) * star u := by rw [mul_sub, mul_assoc, mul_assoc]
        _ = (star w * u) * star v := by rw [hsw_v, zero_mul, sub_zero]
    rw [hmul, coeff_one_mul_comm, ← mul_assoc, hw_star, mul_neg, hvw, neg_zero, zero_mul,
      coeff_zero, Finsupp.zero_apply]
  exact inner_self_eq_zero.mp hinner

/-- Unconditional equality `equilibriumSet 𝕂 G N = commutatorEquilibriumSet 𝕂 G N` for every
`[RCLike 𝕂]`, `[Group G]`, and `N : ℕ`. -/
theorem equilibriumSet_eq_commutatorEquilibriumSet (𝕂 G : Type*) [RCLike 𝕂] [Group G] (N : ℕ) :
    equilibriumSet 𝕂 G N = commutatorEquilibriumSet 𝕂 G N := by
  refine Set.Subset.antisymm ?_ (commutatorEquilibriumSet_subset_equilibriumSet 𝕂 G N)
  intro X hX i
  apply mul_star_sub_eq_zero_of_mul_self_eq_zero
  rw [sub_mul]
  exact mem_equilibriumSet_iff.mp hX i

end EquilibriumSets

end FlockDynamics

end Papers.arxiv_2011_07717
