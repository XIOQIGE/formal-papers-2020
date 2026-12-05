module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2010_16381.CrossField

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Poincaré–Hopf Theorem for Piecewise Smooth Domains

This module formalizes Section 4.2 (*Generalized Poincaré-Hopf theorem*) of Macq, Reberol,
Henrotte, Beaufort, Chemin, Remacle, and Van Schaftingen, *Ginzburg-Landau energy and placement
of singularities in generated cross fields* (`arXiv:2010.16381`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2010_16381.MDirectionalUnit`, `Papers.arxiv_2010_16381.mPowerHom`,
  `Papers.arxiv_2010_16381.mDirectionalMulEquivCircle`: the quotient group $\mathrm{SO}(2)/C_M$
  of unit $M$-directional fields, its $M$-th power homomorphism $c \mapsto c^M$, its canonical
  isomorphism with $S^1$ for $M > 0$, and confirmation that `MDirectionalUnit 4 = UnitCross`.
- `Papers.arxiv_2010_16381.cornerSingularityMult`, `Papers.arxiv_2010_16381.minimalTurnMod`,
  `Papers.arxiv_2010_16381.minimalTurnMod_mem_Ioc`,
  `Papers.arxiv_2010_16381.minimalTurnMod_eq_of_mem_Ioc`,
  `Papers.arxiv_2010_16381.circleExp_minimalTurnMod_pow`: minimal-rotation angle reduction
  modulo $2\pi / M$ into $(-\pi / M, \pi / M]$ and associated integer corner multiplicity.
- `Papers.arxiv_2010_16381.boundaryValence`, `Papers.arxiv_2010_16381.smoothTangentIntegral`,
  `Papers.arxiv_2010_16381.boundaryValence_add_smoothTangentIntegral_eq`,
  `Papers.arxiv_2010_16381.generalizedPoincareHopf_disk`,
  `Papers.arxiv_2010_16381.exists_smoothedBoundaryMap_and_lift`,
  `Papers.arxiv_2010_16381.generalizedPoincareHopf_perforated`: boundary valence
  $V(X, \partial G)$, the generalized Poincaré–Hopf identity (`\eqref{eq:PoinHopfGen}`) on simply
  connected and perforated planar domains, and explicit non-vacuity witnesses for arbitrary
  piecewise-$C^1$ turning data.
- `Papers.arxiv_2010_16381.threshold_three_pi_div_four_flat`,
  `Papers.arxiv_2010_16381.threshold_three_pi_div_four_sharp`: the $3\pi/4$ convex corner
  threshold for cross fields (Fig. 15).
- `Papers.arxiv_2010_16381.unitSquare_valence_and_index`,
  `Papers.arxiv_2010_16381.equilateralTriangle_valence_and_index`,
  `Papers.arxiv_2010_16381.regularPentagon_valence_and_index`,
  `Papers.arxiv_2010_16381.regularHexagon_valence_and_index`,
  `Papers.arxiv_2010_16381.fig16TopHexagon_valence_and_index`,
  `Papers.arxiv_2010_16381.fig16BottomHexagon_valence_and_index`,
  `Papers.arxiv_2010_16381.fig17PerforatedHexagon_valence_and_index`,
  `Papers.arxiv_2010_16381.fig17PerforatedHexagon_witness`: exact boundary valences and
  interior cross-field index sums for standard polygons and the domains of Figs. 16–17.
-/

public section

noncomputable section

open Complex Metric Real Set TauCeti
open scoped ComplexConjugate unitInterval

namespace Papers.arxiv_2010_16381

/-! ### Section 1: `M`-directional unit fields `SO(2) / C_M` -/

/-- A unit `M`-directional field value is an element of the quotient group
`SO(2) / C_M = Circle ⧸ C_M`, where `C_M = TauCeti.cyclicCircleSubgroup M` is the subgroup of
`M`-th roots of unity. -/
abbrev MDirectionalUnit (M : ℕ) := Circle ⧸ TauCeti.cyclicCircleSubgroup M

/-- The `M`-th power homomorphism `c ↦ c ^ M` on `Circle`, sending each representative branch of
an `M`-directional unit to its unambiguous representation vector on `S¹`. -/
def mPowerHom (M : ℕ) : Circle →* Circle where
  toFun c := c ^ M
  map_one' := one_pow M
  map_mul' a b := mul_pow a b M

/-- Definitional unfolding of `mPowerHom`. -/
theorem mPowerHom_def (M : ℕ) :
    (mPowerHom M : Circle → Circle) = fun c ↦ c ^ M := by rfl

/-- Evaluation of `mPowerHom` at `c : Circle`. -/
@[simp, grind =]
theorem mPowerHom_apply (M : ℕ) (c : Circle) : mPowerHom M c = c ^ M := by rfl

/-- The kernel of `mPowerHom M` is the `M`-th root of unity subgroup `C_M`. -/
theorem mPowerHom_ker (M : ℕ) :
    (mPowerHom M).ker = TauCeti.cyclicCircleSubgroup M := by
  ext c; simp [mPowerHom_apply, MonoidHom.mem_ker, TauCeti.mem_cyclicCircleSubgroup_iff]

/-- For every `M > 0`, the `M`-th power homomorphism `c ↦ c ^ M` on `Circle` is surjective. -/
theorem mPowerHom_surjective {M : ℕ} (hM : 0 < M) : Function.Surjective (mPowerHom M) := by
  intro u; obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  refine ⟨Circle.exp (θ / (M : ℝ)), ?_⟩
  rw [mPowerHom_apply, ← Circle.exp_natCast_mul]
  congr 1
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  field_simp [hM']

/-- Canonical group isomorphism `MDirectionalUnit M = Circle ⧸ C_M ≃* Circle` induced by
`c ↦ c ^ M` for `M > 0`. -/
def mDirectionalMulEquivCircle {M : ℕ} (hM : 0 < M) : MDirectionalUnit M ≃* Circle :=
  (QuotientGroup.quotientMulEquivOfEq (mPowerHom_ker M).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (mPowerHom M) (mPowerHom_surjective hM))

/-- Evaluation of `mDirectionalMulEquivCircle` on a coset representative `c : Circle`. -/
@[simp, grind =]
theorem mDirectionalMulEquivCircle_mk {M : ℕ} (hM : 0 < M) (c : Circle) :
    mDirectionalMulEquivCircle hM (QuotientGroup.mk c) = c ^ M := by rfl

/-- For `M = 4`, `M`-directional units coincide definitionally with planar unit crosses. -/
theorem mDirectionalUnit_four : MDirectionalUnit 4 = UnitCross := rfl

/-- For `M = 4`, `mPowerHom 4` coincides with `fourthPowerHom`. -/
theorem mPowerHom_four : mPowerHom 4 = fourthPowerHom := by
  ext c; rw [mPowerHom_apply, fourthPowerHom_apply]

/-! ### Section 2: Minimal-rotation angle reduction modulo `2π / M` -/

/-- Integer corner singularity multiplicity `m = ⌈M · δ / (2π) - 1/2⌉` associated with an exterior
boundary turning angle `δ` for an `M`-directional field (contributing `m / M` to the corner
singularity index). -/
def cornerSingularityMult (M : ℕ) (δ : ℝ) : ℤ :=
  ⌈(M : ℝ) * δ / (2 * Real.pi) - 1 / 2⌉

/-- Definitional unfolding of `cornerSingularityMult`. -/
theorem cornerSingularityMult_def (M : ℕ) (δ : ℝ) :
    cornerSingularityMult M δ = ⌈(M : ℝ) * δ / (2 * Real.pi) - 1 / 2⌉ := by rfl

/-- The minimal oriented rotation angle `δ - m · (2π / M) ∈ (-π / M, π / M]` mapping an incoming
`M`-directional unit to the equivalent outgoing `M`-directional unit across a corner of exterior
turning angle `δ`. -/
def minimalTurnMod (M : ℕ) (δ : ℝ) : ℝ :=
  δ - (cornerSingularityMult M δ : ℝ) * (2 * Real.pi / (M : ℝ))

/-- Definitional unfolding of `minimalTurnMod`. -/
theorem minimalTurnMod_def (M : ℕ) (δ : ℝ) :
    minimalTurnMod M δ = δ - (cornerSingularityMult M δ : ℝ) * (2 * Real.pi / (M : ℝ)) := by rfl

/-- Characterization of `cornerSingularityMult M δ = m` by half-open intervals of width
`2π / M` centered at `m · (2π / M)`. -/
theorem cornerSingularityMult_eq_of_Ioc {M : ℕ} (hM : 0 < M) (δ : ℝ) (m : ℤ) :
    cornerSingularityMult M δ = m ↔
      ((m : ℝ) - 1 / 2) * (2 * Real.pi / (M : ℝ)) < δ ∧
        δ ≤ ((m : ℝ) + 1 / 2) * (2 * Real.pi / (M : ℝ)) := by
  have hM' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hstep : (0 : ℝ) < 2 * Real.pi / (M : ℝ) := by positivity
  rw [cornerSingularityMult_def, Int.ceil_eq_iff]
  have hmul_id : ((M : ℝ) * δ / (2 * Real.pi)) * (2 * Real.pi / (M : ℝ)) = δ := by
    field_simp [hM'.ne', hpi.ne']
  constructor
  · rintro ⟨hlt, hle⟩
    constructor
    · have h1 : ((m : ℝ) - 1 / 2) < (M : ℝ) * δ / (2 * Real.pi) := by linarith
      have h2 := mul_lt_mul_of_pos_right h1 hstep
      rwa [hmul_id] at h2
    · have h1 : (M : ℝ) * δ / (2 * Real.pi) ≤ (m : ℝ) + 1 / 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hstep.le
      rwa [hmul_id] at h2
  · rintro ⟨hlt, hle⟩
    have hinv : (0 : ℝ) < (M : ℝ) / (2 * Real.pi) := by positivity
    constructor
    · have h1 := mul_lt_mul_of_pos_right hlt hinv
      have hl : (((m : ℝ) - 1 / 2) * (2 * Real.pi / (M : ℝ))) * ((M : ℝ) / (2 * Real.pi)) =
          (m : ℝ) - 1 / 2 := by field_simp [hM'.ne', hpi.ne']
      have hr : δ * ((M : ℝ) / (2 * Real.pi)) = (M : ℝ) * δ / (2 * Real.pi) := by ring
      rw [hl, hr] at h1; linarith
    · have h1 := mul_le_mul_of_nonneg_right hle hinv.le
      have hl : δ * ((M : ℝ) / (2 * Real.pi)) = (M : ℝ) * δ / (2 * Real.pi) := by ring
      have hr : (((m : ℝ) + 1 / 2) * (2 * Real.pi / (M : ℝ))) * ((M : ℝ) / (2 * Real.pi)) =
          (m : ℝ) + 1 / 2 := by field_simp [hM'.ne', hpi.ne']
      rw [hl, hr] at h1; linarith

/-- For `M > 0`, `minimalTurnMod M δ` lies in the half-open fundamental interval
`(-π / M, π / M]`. -/
theorem minimalTurnMod_mem_Ioc {M : ℕ} (hM : 0 < M) (δ : ℝ) :
    -Real.pi / (M : ℝ) < minimalTurnMod M δ ∧ minimalTurnMod M δ ≤ Real.pi / (M : ℝ) := by
  obtain ⟨hlt, hle⟩ := (cornerSingularityMult_eq_of_Ioc hM δ (cornerSingularityMult M δ)).1 rfl
  rw [minimalTurnMod_def]
  have h1 : ((cornerSingularityMult M δ : ℝ) - 1 / 2) * (2 * Real.pi / (M : ℝ)) =
      (cornerSingularityMult M δ : ℝ) * (2 * Real.pi / (M : ℝ)) - Real.pi / (M : ℝ) := by ring
  have h2 : ((cornerSingularityMult M δ : ℝ) + 1 / 2) * (2 * Real.pi / (M : ℝ)) =
      (cornerSingularityMult M δ : ℝ) * (2 * Real.pi / (M : ℝ)) + Real.pi / (M : ℝ) := by ring
  rw [h1] at hlt; rw [h2] at hle
  rw [neg_div]
  constructor <;> linarith

/-- Uniqueness of the decomposition `δ = Δ + m · (2π / M)` with `Δ ∈ (-π / M, π / M]` and
`m : ℤ`. -/
theorem minimalTurnMod_eq_of_mem_Ioc {M : ℕ} (hM : 0 < M) {δ Δ : ℝ} {m : ℤ}
    (hδ : δ = Δ + (m : ℝ) * (2 * Real.pi / (M : ℝ)))
    (hΔ : -Real.pi / (M : ℝ) < Δ ∧ Δ ≤ Real.pi / (M : ℝ)) :
    cornerSingularityMult M δ = m ∧ minimalTurnMod M δ = Δ := by
  have hm : cornerSingularityMult M δ = m := by
    rw [cornerSingularityMult_eq_of_Ioc hM δ m, hδ]
    have h1 : ((m : ℝ) - 1 / 2) * (2 * Real.pi / (M : ℝ)) =
        -Real.pi / (M : ℝ) + (m : ℝ) * (2 * Real.pi / (M : ℝ)) := by ring
    have h2 : ((m : ℝ) + 1 / 2) * (2 * Real.pi / (M : ℝ)) =
        Real.pi / (M : ℝ) + (m : ℝ) * (2 * Real.pi / (M : ℝ)) := by ring
    rw [h1, h2]; constructor <;> linarith [hΔ.1, hΔ.2]
  refine ⟨hm, ?_⟩
  rw [minimalTurnMod_def, hm, hδ]; ring

/-- Rotating by `minimalTurnMod M δ` produces the same `M`-th power representation on `Circle`
as rotating by `δ`. -/
theorem circleExp_minimalTurnMod_pow {M : ℕ} (hM : 0 < M) (δ : ℝ) :
    Circle.exp (minimalTurnMod M δ) ^ M = Circle.exp δ ^ M := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [minimalTurnMod_def, ← Circle.exp_natCast_mul, ← Circle.exp_natCast_mul]
  rw [Circle.exp_eq_exp]
  refine ⟨-cornerSingularityMult M δ, ?_⟩
  push_cast; field_simp [hM']; ring

/-- Rotating by `minimalTurnMod M δ` represents the exact same element of `MDirectionalUnit M`
as rotating by `δ`. -/
theorem mk_circleExp_minimalTurnMod {M : ℕ} (hM : 0 < M) (δ : ℝ) :
    (QuotientGroup.mk (Circle.exp (minimalTurnMod M δ)) : MDirectionalUnit M) =
      QuotientGroup.mk (Circle.exp δ) := by
  apply (mDirectionalMulEquivCircle hM).injective
  rw [mDirectionalMulEquivCircle_mk, mDirectionalMulEquivCircle_mk]
  exact circleExp_minimalTurnMod_pow hM δ

/-! ### Section 3: Boundary valence and Generalized Poincaré–Hopf Theorem -/

/-- Boundary valence `V(X, ∂G) = (1 / (2π)) ∑_j minimalTurnMod M (δ_j)` of an `M`-directional
field along a piecewise smooth boundary with corner exterior turning angles `δ_j`, normalized
in full turns to match `\eqref{eq:PoinHopfGen}` and Figs. 16–17. -/
def boundaryValence (M : ℕ) {N : ℕ} (δ : Fin N → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∑ j : Fin N, minimalTurnMod M (δ j)

/-- Definitional unfolding of `boundaryValence`. -/
theorem boundaryValence_def (M : ℕ) {N : ℕ} (δ : Fin N → ℝ) :
    boundaryValence M δ = (1 / (2 * Real.pi)) * ∑ j : Fin N, minimalTurnMod M (δ j) := by rfl

/-- Total smooth tangent-angle integral `∑_j ∫_{t_j}^{t_{j+1}} φ'_j(s) ds` along the `N` smooth
arcs of a piecewise-$C^1$ boundary parametrization partitioned by `t : Fin (N + 1) → ℝ`. -/
def smoothTangentIntegral {N : ℕ} (t : Fin (N + 1) → ℝ) (φ' : Fin N → ℝ → ℝ) : ℝ :=
  ∑ j : Fin N, ∫ s in t j.castSucc..t j.succ, φ' j s

/-- Definitional unfolding of `smoothTangentIntegral`. -/
theorem smoothTangentIntegral_def {N : ℕ} (t : Fin (N + 1) → ℝ) (φ' : Fin N → ℝ → ℝ) :
    smoothTangentIntegral t φ' = ∑ j : Fin N, ∫ s in t j.castSucc..t j.succ, φ' j s := by rfl

/-- On a polygonal boundary whose segments are straight (`φ' = 0`), `smoothTangentIntegral`
vanishes. -/
@[simp]
theorem smoothTangentIntegral_zero {N : ℕ} (t : Fin (N + 1) → ℝ) :
    smoothTangentIntegral t (fun _ _ ↦ 0) = 0 := by
  simp [smoothTangentIntegral_def]

/-- **Hopf / valence decomposition**: if the piecewise-$C^1$ turning sum satisfies the Hopf
turning-angle identity `(1 / (2π)) · (∫ dφ + ∑ δ_j) = χ`, then the valence plus smooth tangent
integral equals `χ` minus the sum of corner singularity indices `m_j / M`. -/
theorem boundaryValence_add_smoothTangentIntegral_eq
    {M N : ℕ} (hM : 0 < M) (t : Fin (N + 1) → ℝ) (φ' : Fin N → ℝ → ℝ) (δ : Fin N → ℝ)
    {χ : ℤ}
    (hHopf : (1 / (2 * Real.pi)) * (smoothTangentIntegral t φ' + ∑ j : Fin N, δ j) = (χ : ℝ)) :
    boundaryValence M δ + (1 / (2 * Real.pi)) * smoothTangentIntegral t φ' =
      (χ : ℝ) - ∑ j : Fin N, (cornerSingularityMult M (δ j) : ℝ) / (M : ℝ) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [boundaryValence_def]
  simp_rw [minimalTurnMod_def]
  rw [Finset.sum_sub_distrib, mul_sub]
  have hterm : (1 / (2 * Real.pi)) *
      ∑ j : Fin N, (cornerSingularityMult M (δ j) : ℝ) * (2 * Real.pi / (M : ℝ)) =
      ∑ j : Fin N, (cornerSingularityMult M (δ j) : ℝ) / (M : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hpi, hM']
  rw [hterm]
  have hcomb : (1 / (2 * Real.pi)) * ∑ j : Fin N, δ j +
      (1 / (2 * Real.pi)) * smoothTangentIntegral t φ' = (χ : ℝ) := by
    linarith [hHopf]
  linarith

/-- For any continuous corner-smoothed `M`-th power boundary map `u_bdry : C(Circle, Circle)` with
lift `F` realizing the total phase increment `M · (∫ dφ + ∑ minimalTurnMod M (δ_j))`, the
normalized circle degree `u_bdry.circleDegree / M` equals
`boundaryValence M δ + (1 / (2π)) * smoothTangentIntegral t φ'`. -/
theorem circleDegree_div_eq_boundaryValence_add_smoothTangentIntegral
    {M N : ℕ} (hM : 0 < M) (t : Fin (N + 1) → ℝ) (φ' : Fin N → ℝ → ℝ) (δ : Fin N → ℝ)
    (u_bdry : C(Circle, Circle)) {F : ℝ → ℝ} (hF : u_bdry.IsCircleLift F)
    (hinc : F (2 * Real.pi) - F 0 =
      (M : ℝ) * (smoothTangentIntegral t φ' + ∑ j : Fin N, minimalTurnMod M (δ j))) :
    (u_bdry.circleDegree : ℝ) / (M : ℝ) =
      boundaryValence M δ + (1 / (2 * Real.pi)) * smoothTangentIntegral t φ' := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hdeg : F (2 * Real.pi) - F 0 = (u_bdry.circleDegree : ℝ) * (2 * Real.pi) := by
    have h0 := hF.add_two_pi 0
    rw [zero_add] at h0
    linarith
  rw [boundaryValence_def]
  have hmul : (u_bdry.circleDegree : ℝ) * (2 * Real.pi) =
      (M : ℝ) * (smoothTangentIntegral t φ' + ∑ j : Fin N, minimalTurnMod M (δ j)) := by
    linarith
  field_simp [hM', hpi]
  linarith

/-- Under the Hopf turning-angle identity with Euler characteristic `χ`, the integer circle degree
of the corner-smoothed `M`-th power boundary map equals
`M * χ - ∑ j, cornerSingularityMult M (δ j)`. -/
theorem circleDegree_eq_mul_eulerChar_sub_sum_cornerSingularityMult
    {M N : ℕ} (hM : 0 < M) (t : Fin (N + 1) → ℝ) (φ' : Fin N → ℝ → ℝ) (δ : Fin N → ℝ)
    {χ : ℤ}
    (hHopf : (1 / (2 * Real.pi)) * (smoothTangentIntegral t φ' + ∑ j : Fin N, δ j) = (χ : ℝ))
    (u_bdry : C(Circle, Circle)) {F : ℝ → ℝ} (hF : u_bdry.IsCircleLift F)
    (hinc : F (2 * Real.pi) - F 0 =
      (M : ℝ) * (smoothTangentIntegral t φ' + ∑ j : Fin N, minimalTurnMod M (δ j))) :
    u_bdry.circleDegree = (M : ℤ) * χ - ∑ j : Fin N, cornerSingularityMult M (δ j) := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have h1 := circleDegree_div_eq_boundaryValence_add_smoothTangentIntegral hM t φ' δ u_bdry hF hinc
  have h2 := boundaryValence_add_smoothTangentIntegral_eq hM t φ' δ hHopf
  have hreal : (u_bdry.circleDegree : ℝ) =
      (((M : ℤ) * χ - ∑ j : Fin N, cornerSingularityMult M (δ j) : ℤ) : ℝ) := by
    have h3 : (u_bdry.circleDegree : ℝ) / (M : ℝ) =
        (χ : ℝ) - (∑ j : Fin N, (cornerSingularityMult M (δ j) : ℝ)) / (M : ℝ) := by
      rw [h1, h2, Finset.sum_div]
    push_cast
    have h4 := congrArg (· * (M : ℝ)) h3
    field_simp [hM'] at h4
    linarith
  exact_mod_cast hreal

/-- **Generalized Poincaré–Hopf Theorem on a piecewise smooth disk**: for any continuous planar
`M`-th power representation field `g : ℂ → ℂ` on `closedBall 0 1` with finite zero set
`Z ⊂ ball 0 1` matching the corner-smoothed boundary map `u_bdry` on `Circle`, the sum of interior
`M`-directional indices equals `boundaryValence M δ + (1 / (2π)) * smoothTangentIntegral t φ'`,
and adding the corner singularity indices recovers `χ`. -/
theorem generalizedPoincareHopf_disk
    {M N : ℕ} (hM : 0 < M) (t : Fin (N + 1) → ℝ) (φ' : Fin N → ℝ → ℝ) (δ : Fin N → ℝ)
    {χ : ℤ}
    (hHopf : (1 / (2 * Real.pi)) * (smoothTangentIntegral t φ' + ∑ j : Fin N, δ j) = (χ : ℝ))
    (u_bdry : C(Circle, Circle)) {F : ℝ → ℝ} (hF : u_bdry.IsCircleLift F)
    (hinc : F (2 * Real.pi) - F 0 =
      (M : ℝ) * (smoothTangentIntegral t φ' + ∑ j : Fin N, minimalTurnMod M (δ j)))
    {g : ℂ → ℂ} (hg : Continuous g) {Z : Finset ℂ}
    (hZ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ∈ Z ↔ g z = 0)
    (hZball : ∀ z ∈ Z, z ∈ Metric.ball (0 : ℂ) 1)
    (hu : ∀ w : Circle, (u_bdry w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w) :
    (∑ z ∈ Z, (planarVectorFieldIndex hg z : ℝ) / (M : ℝ) =
      boundaryValence M δ + (1 / (2 * Real.pi)) * smoothTangentIntegral t φ') ∧
    (∑ z ∈ Z, (planarVectorFieldIndex hg z : ℝ) / (M : ℝ) +
      ∑ j : Fin N, (cornerSingularityMult M (δ j) : ℝ) / (M : ℝ) = (χ : ℝ)) := by
  have hdeg : u_bdry.circleDegree = ∑ z ∈ Z, planarVectorFieldIndex hg z :=
    circleDegree_on_disk_eq_sum_vectorFieldIndex hg zero_lt_one hZ hZball u_bdry (fun w ↦ by
      simpa using hu w)
  have hsum : ∑ z ∈ Z, (planarVectorFieldIndex hg z : ℝ) / (M : ℝ) =
      (u_bdry.circleDegree : ℝ) / (M : ℝ) := by
    rw [← Finset.sum_div, hdeg, Int.cast_sum]
  have hval :=
    circleDegree_div_eq_boundaryValence_add_smoothTangentIntegral hM t φ' δ u_bdry hF hinc
  have hdec := boundaryValence_add_smoothTangentIntegral_eq hM t φ' δ hHopf
  refine ⟨by rw [hsum, hval], ?_⟩
  rw [hsum, hval, hdec]; ring

/-- Canonical continuous planar field realizing winding degree `d : ℤ` on `Circle` with zero set
`∅` (if `d = 0`) or `{0}` (if `d ≠ 0`). -/
private def modelDegreeField (d : ℤ) (z : ℂ) : ℂ :=
  if 0 ≤ d then z ^ d.natAbs else (conj z) ^ d.natAbs

private theorem modelDegreeField_continuous (d : ℤ) : Continuous (modelDegreeField d) := by
  unfold modelDegreeField; split_ifs <;> fun_prop

private theorem modelDegreeField_eq_zero_iff (d : ℤ) (z : ℂ) :
    z ∈ (if d = 0 then (∅ : Finset ℂ) else {0}) ↔ modelDegreeField d z = 0 := by
  unfold modelDegreeField
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hpos : d.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hd0
    split_ifs with hle
    · simp [pow_eq_zero_iff hpos]
    · simp [pow_eq_zero_iff hpos]

private theorem modelDegreeField_circle_match (d : ℤ) (w : Circle) :
    (Circle.zpowContinuousMap d w : ℂ) =
      (‖modelDegreeField d w‖⁻¹ : ℝ) • modelDegreeField d w := by
  unfold modelDegreeField
  rw [Circle.zpowContinuousMap_apply]
  split_ifs with hle
  · have hnorm : ‖(w : ℂ) ^ d.natAbs‖ = 1 := by simp [Circle.norm_coe]
    rw [hnorm, inv_one, one_smul]
    have hd : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hle
    conv_lhs => rw [← hd, zpow_natCast]
    push_cast; rfl
  · have hnorm : ‖(conj (w : ℂ)) ^ d.natAbs‖ = 1 := by
      rw [norm_pow, Complex.norm_conj, Circle.norm_coe, one_pow]
    rw [hnorm, inv_one, one_smul]
    have hd : -(d.natAbs : ℤ) = d := by omega
    conv_lhs => rw [← hd, zpow_neg, zpow_natCast]
    rw [Circle.coe_inv_eq_conj, Circle.coe_pow, map_pow]

/-- **Explicit non-vacuity of `generalizedPoincareHopf_disk`**: for every `M > 0`, integer `χ`,
and piecewise-$C^1$ boundary turning data satisfying the Hopf turning-angle identity, there exist
a continuous boundary map `u_bdry = Circle.zpowContinuousMap d` (with
`d = M * χ - ∑ j, cornerSingularityMult M (δ j)`), a linear circle lift `F s = d * s` realizing
the exact corner-smoothed phase increment, and a continuous planar field `g : ℂ → ℂ` with finite
zero set `Z ⊂ ball 0 1` matching `u_bdry` on `Circle`. -/
theorem exists_smoothedBoundaryMap_and_lift
    {M N : ℕ} (hM : 0 < M) (t : Fin (N + 1) → ℝ) (φ' : Fin N → ℝ → ℝ) (δ : Fin N → ℝ)
    {χ : ℤ}
    (hHopf : (1 / (2 * Real.pi)) * (smoothTangentIntegral t φ' + ∑ j : Fin N, δ j) = (χ : ℝ)) :
    let d : ℤ := (M : ℤ) * χ - ∑ j : Fin N, cornerSingularityMult M (δ j)
    ∃ (u_bdry : C(Circle, Circle)) (F : ℝ → ℝ) (g : ℂ → ℂ) (Z : Finset ℂ),
      u_bdry = Circle.zpowContinuousMap d ∧
      F = (fun s : ℝ ↦ (d : ℝ) * s) ∧
      u_bdry.IsCircleLift F ∧
      F (2 * Real.pi) - F 0 =
        (M : ℝ) * (smoothTangentIntegral t φ' + ∑ j : Fin N, minimalTurnMod M (δ j)) ∧
      Continuous g ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ∈ Z ↔ g z = 0) ∧
      (∀ z ∈ Z, z ∈ Metric.ball (0 : ℂ) 1) ∧
      (∀ w : Circle, (u_bdry w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w) := by
  dsimp only
  set d : ℤ := (M : ℤ) * χ - ∑ j : Fin N, cornerSingularityMult M (δ j)
  refine ⟨Circle.zpowContinuousMap d, fun s ↦ (d : ℝ) * s, modelDegreeField d,
    if d = 0 then ∅ else {0}, rfl, rfl, ?_, ?_, modelDegreeField_continuous d,
    fun z _ ↦ modelDegreeField_eq_zero_iff d z, ?_, modelDegreeField_circle_match d⟩
  · rw [ContinuousMap.isCircleLift_iff]
    exact ⟨by fun_prop, fun s ↦ (Circle.zpowContinuousMap_exp d s).symm⟩
  · have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hdec := boundaryValence_add_smoothTangentIntegral_eq hM t φ' δ hHopf
    rw [boundaryValence_def] at hdec
    have hd_real : (d : ℝ) = (M : ℝ) * (χ : ℝ) -
        ∑ j : Fin N, (cornerSingularityMult M (δ j) : ℝ) := by
      simp [d]
    have hsum_div : ∑ j : Fin N, (cornerSingularityMult M (δ j) : ℝ) / (M : ℝ) =
        (∑ j : Fin N, (cornerSingularityMult M (δ j) : ℝ)) / (M : ℝ) := (Finset.sum_div _ _ _).symm
    rw [hsum_div] at hdec
    have hmul := congrArg (fun x ↦ (M : ℝ) * (2 * Real.pi) * x) hdec
    field_simp [hM', hpi] at hmul
    rw [hd_real]; linarith
  · intro z hz
    by_cases hd0 : d = 0
    · simp [hd0] at hz
    · simp only [hd0, ↓reduceIte, Finset.mem_singleton] at hz
      rw [hz]; exact Metric.mem_ball_self zero_lt_one

/-- Helper converting a circle lift with phase increment `M * I_hole` into the normalized circle
degree `(u.circleDegree : ℝ) / M = (1 / (2π)) * I_hole`. -/
private theorem circleDegree_div_eq_of_lift_increment {M : ℕ} (hM : 0 < M)
    (u : C(Circle, Circle)) {F : ℝ → ℝ} (hF : u.IsCircleLift F) {I_val : ℝ}
    (hinc : F (2 * Real.pi) - F 0 = (M : ℝ) * I_val) :
    (u.circleDegree : ℝ) / (M : ℝ) = (1 / (2 * Real.pi)) * I_val := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h0 := hF.add_two_pi 0
  rw [zero_add] at h0
  have hmul : (u.circleDegree : ℝ) * (2 * Real.pi) = (M : ℝ) * I_val := by linarith
  field_simp [hM', hpi]
  linarith

/-- **Multi-boundary Generalized Poincaré–Hopf Theorem (counterclockwise hole maps)**: combining
with `circleDegree_eq_sum_interior_index_add_sum_hole_circleDegree`, on a perforated unit disk
with external piecewise-$C^1$ boundary and `N_int` disjoint smooth internal holes whose
counterclockwise boundary maps have phase increments `-(M : ℝ) * I_hole k` (so clockwise turning
integral `I_hole k`, e.g. `-2π` for a circular hole), the interior `M`-directional index sum
equals `boundaryValence M δ + (1 / (2π)) * smoothTangentIntegral t φ' + ∑ k, (1 / (2π)) * I_hole k`.
-/
theorem generalizedPoincareHopf_perforated_ccw
    {M N N_int : ℕ} (hM : 0 < M) (t : Fin (N + 1) → ℝ) (φ' : Fin N → ℝ → ℝ) (δ : Fin N → ℝ)
    (I_hole : Fin N_int → ℝ)
    {g : ℂ → ℂ} (hg : Continuous g) {Z Z_int : Finset ℂ}
    (hZ : ∀ z, z ∈ Z ↔ g z = 0) (hZball : ∀ z ∈ Z, ‖z‖ < 1)
    {c : Fin N_int → ℂ} {r : Fin N_int → ℝ} (hr : ∀ k, 0 < r k)
    (hdisj : Pairwise fun j k ↦ Disjoint (Metric.ball (c j) (r j)) (Metric.ball (c k) (r k)))
    (havoid : ∀ k, ∀ z ∈ Metric.sphere (c k) (r k), g z ≠ 0)
    (hZ_int : ∀ z, z ∈ Z_int ↔ z ∈ Z ∧ ∀ k, z ∉ Metric.ball (c k) (r k))
    (u_ext : C(Circle, Circle)) {F_ext : ℝ → ℝ} (hF_ext : u_ext.IsCircleLift F_ext)
    (hinc_ext : F_ext (2 * Real.pi) - F_ext 0 =
      (M : ℝ) * (smoothTangentIntegral t φ' + ∑ j : Fin N, minimalTurnMod M (δ j)))
    (hu_ext : ∀ w : Circle, (u_ext w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w)
    (u_hole : Fin N_int → C(Circle, Circle)) {F_hole : Fin N_int → ℝ → ℝ}
    (hF_hole : ∀ k, (u_hole k).IsCircleLift (F_hole k))
    (hinc_hole : ∀ k, F_hole k (2 * Real.pi) - F_hole k 0 = -(M : ℝ) * I_hole k)
    (hu_hole : ∀ (k : Fin N_int) (w : Circle),
      (u_hole k w : ℂ) =
        (‖g (c k + (r k : ℂ) * (w : ℂ))‖⁻¹ : ℝ) • g (c k + (r k : ℂ) * (w : ℂ))) :
    ∑ z ∈ Z_int, (planarVectorFieldIndex hg z : ℝ) / (M : ℝ) =
      boundaryValence M δ + (1 / (2 * Real.pi)) * smoothTangentIntegral t φ' +
        ∑ k : Fin N_int, (1 / (2 * Real.pi)) * I_hole k := by
  have hcons := circleDegree_eq_sum_interior_index_add_sum_hole_circleDegree hg hZ hZball hr
    hdisj havoid hZ_int u_ext hu_ext u_hole hu_hole
  have hext := circleDegree_div_eq_boundaryValence_add_smoothTangentIntegral hM t φ' δ u_ext
    hF_ext hinc_ext
  have hhole : ∀ k : Fin N_int, ((u_hole k).circleDegree : ℝ) / (M : ℝ) =
      -((1 / (2 * Real.pi)) * I_hole k) := fun k ↦ by
    have h := circleDegree_div_eq_of_lift_increment hM (u_hole k) (hF_hole k)
      (I_val := -I_hole k) (by rw [hinc_hole k]; ring)
    linarith
  have hreal : (∑ z ∈ Z_int, (planarVectorFieldIndex hg z : ℝ) / (M : ℝ)) =
      (u_ext.circleDegree : ℝ) / (M : ℝ) -
        ∑ k : Fin N_int, ((u_hole k).circleDegree : ℝ) / (M : ℝ) := by
    have hcast : (u_ext.circleDegree : ℝ) =
        (∑ z ∈ Z_int, (planarVectorFieldIndex hg z : ℝ)) +
          ∑ k : Fin N_int, ((u_hole k).circleDegree : ℝ) := by exact_mod_cast hcons
    rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div]
    congr 1; linarith
  rw [hreal, hext]
  simp_rw [hhole, Finset.sum_neg_distrib, sub_neg_eq_add]

/-- **Multi-boundary Generalized Poincaré–Hopf Theorem (clockwise internal holes)**: on a
perforated unit disk with external piecewise-$C^1$ boundary (valence `V_ext`, smooth integral
`I_ext`) and `N_int` disjoint smooth internal holes traversed clockwise with boundary turning
integrals `I_hole k` (`-2π` for a circular hole), the interior `M`-directional index sum equals
`V_ext + (1 / (2π)) * I_ext + ∑ k, (1 / (2π)) * I_hole k`. -/
theorem generalizedPoincareHopf_perforated
    {M N N_int : ℕ} (hM : 0 < M) (t : Fin (N + 1) → ℝ) (φ' : Fin N → ℝ → ℝ) (δ : Fin N → ℝ)
    (I_hole : Fin N_int → ℝ)
    {g : ℂ → ℂ} (hg : Continuous g) {Z Z_int : Finset ℂ}
    (hZ : ∀ z, z ∈ Z ↔ g z = 0) (hZball : ∀ z ∈ Z, ‖z‖ < 1)
    {c : Fin N_int → ℂ} {r : Fin N_int → ℝ} (hr : ∀ k, 0 < r k)
    (hdisj : Pairwise fun j k ↦ Disjoint (Metric.ball (c j) (r j)) (Metric.ball (c k) (r k)))
    (havoid : ∀ k, ∀ z ∈ Metric.sphere (c k) (r k), g z ≠ 0)
    (hZ_int : ∀ z, z ∈ Z_int ↔ z ∈ Z ∧ ∀ k, z ∉ Metric.ball (c k) (r k))
    (u_ext : C(Circle, Circle)) {F_ext : ℝ → ℝ} (hF_ext : u_ext.IsCircleLift F_ext)
    (hinc_ext : F_ext (2 * Real.pi) - F_ext 0 =
      (M : ℝ) * (smoothTangentIntegral t φ' + ∑ j : Fin N, minimalTurnMod M (δ j)))
    (hu_ext : ∀ w : Circle, (u_ext w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w)
    (u_hole_cw : Fin N_int → C(Circle, Circle)) {F_hole : Fin N_int → ℝ → ℝ}
    (hF_hole : ∀ k, (u_hole_cw k).IsCircleLift (F_hole k))
    (hinc_hole : ∀ k, F_hole k (2 * Real.pi) - F_hole k 0 = (M : ℝ) * I_hole k)
    (hu_hole_cw : ∀ (k : Fin N_int) (w : Circle),
      (u_hole_cw k w : ℂ) =
        (‖g (c k + (r k : ℂ) * conj (w : ℂ))‖⁻¹ : ℝ) •
          g (c k + (r k : ℂ) * conj (w : ℂ))) :
    ∑ z ∈ Z_int, (planarVectorFieldIndex hg z : ℝ) / (M : ℝ) =
      boundaryValence M δ + (1 / (2 * Real.pi)) * smoothTangentIntegral t φ' +
        ∑ k : Fin N_int, (1 / (2 * Real.pi)) * I_hole k := by
  have hcons := (circleDegree_eq_sum_interior_index_sub_sum_cw_hole_circleDegree hg hZ hZball hr
    hdisj havoid hZ_int u_ext hu_ext u_hole_cw hu_hole_cw).2
  have hext := circleDegree_div_eq_boundaryValence_add_smoothTangentIntegral hM t φ' δ u_ext
    hF_ext hinc_ext
  have hhole : ∀ k : Fin N_int, ((u_hole_cw k).circleDegree : ℝ) / (M : ℝ) =
      (1 / (2 * Real.pi)) * I_hole k := fun k ↦
    circleDegree_div_eq_of_lift_increment hM (u_hole_cw k) (hF_hole k) (hinc_hole k)
  have hreal : (∑ z ∈ Z_int, (planarVectorFieldIndex hg z : ℝ) / (M : ℝ)) =
      (u_ext.circleDegree : ℝ) / (M : ℝ) +
        ∑ k : Fin N_int, ((u_hole_cw k).circleDegree : ℝ) / (M : ℝ) := by
    have hcast : (u_ext.circleDegree : ℝ) + ∑ k : Fin N_int, ((u_hole_cw k).circleDegree : ℝ) =
        ∑ z ∈ Z_int, (planarVectorFieldIndex hg z : ℝ) := by exact_mod_cast hcons
    rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, hcast]
  rw [hreal, hext]
  simp_rw [hhole]

/-- Specialization of `generalizedPoincareHopf_perforated` to `N_int` smooth circular holes
(`I_hole k = -2π`) inside a simply connected external boundary (`χ_ext = 1`): adding the corner
singularity indices to the interior index sum recovers the planar Euler–Poincaré characteristic
`surfaceEulerChar 0 (1 + N_int) = 1 - N_int`. -/
theorem generalizedPoincareHopf_perforated_circularHoles
    {M N N_int : ℕ} (hM : 0 < M) (t : Fin (N + 1) → ℝ) (φ' : Fin N → ℝ → ℝ) (δ : Fin N → ℝ)
    (hHopf : (1 / (2 * Real.pi)) * (smoothTangentIntegral t φ' + ∑ j : Fin N, δ j) =
      ((1 : ℤ) : ℝ))
    {g : ℂ → ℂ} (hg : Continuous g) {Z Z_int : Finset ℂ}
    (hZ : ∀ z, z ∈ Z ↔ g z = 0) (hZball : ∀ z ∈ Z, ‖z‖ < 1)
    {c : Fin N_int → ℂ} {r : Fin N_int → ℝ} (hr : ∀ k, 0 < r k)
    (hdisj : Pairwise fun j k ↦ Disjoint (Metric.ball (c j) (r j)) (Metric.ball (c k) (r k)))
    (havoid : ∀ k, ∀ z ∈ Metric.sphere (c k) (r k), g z ≠ 0)
    (hZ_int : ∀ z, z ∈ Z_int ↔ z ∈ Z ∧ ∀ k, z ∉ Metric.ball (c k) (r k))
    (u_ext : C(Circle, Circle)) {F_ext : ℝ → ℝ} (hF_ext : u_ext.IsCircleLift F_ext)
    (hinc_ext : F_ext (2 * Real.pi) - F_ext 0 =
      (M : ℝ) * (smoothTangentIntegral t φ' + ∑ j : Fin N, minimalTurnMod M (δ j)))
    (hu_ext : ∀ w : Circle, (u_ext w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w)
    (u_hole_cw : Fin N_int → C(Circle, Circle)) {F_hole : Fin N_int → ℝ → ℝ}
    (hF_hole : ∀ k, (u_hole_cw k).IsCircleLift (F_hole k))
    (hinc_hole : ∀ k, F_hole k (2 * Real.pi) - F_hole k 0 = (M : ℝ) * (-(2 * Real.pi)))
    (hu_hole_cw : ∀ (k : Fin N_int) (w : Circle),
      (u_hole_cw k w : ℂ) =
        (‖g (c k + (r k : ℂ) * conj (w : ℂ))‖⁻¹ : ℝ) •
          g (c k + (r k : ℂ) * conj (w : ℂ))) :
    (∑ z ∈ Z_int, (planarVectorFieldIndex hg z : ℝ) / (M : ℝ) =
      boundaryValence M δ + (1 / (2 * Real.pi)) * smoothTangentIntegral t φ' - (N_int : ℝ)) ∧
    (∑ z ∈ Z_int, (planarVectorFieldIndex hg z : ℝ) / (M : ℝ) +
      ∑ j : Fin N, (cornerSingularityMult M (δ j) : ℝ) / (M : ℝ) =
        (surfaceEulerChar 0 (1 + N_int) : ℝ)) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hperf := generalizedPoincareHopf_perforated hM t φ' δ (fun _ ↦ -(2 * Real.pi)) hg hZ hZball
    hr hdisj havoid hZ_int u_ext hF_ext hinc_ext hu_ext u_hole_cw hF_hole hinc_hole hu_hole_cw
  have hholes : ∑ _k : Fin N_int, (1 / (2 * Real.pi)) * (-(2 * Real.pi)) = -(N_int : ℝ) := by
    have heach : (1 / (2 * Real.pi)) * (-(2 * Real.pi)) = -1 := by field_simp [hpi]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, heach]; ring
  have hval : ∑ z ∈ Z_int, (planarVectorFieldIndex hg z : ℝ) / (M : ℝ) =
      boundaryValence M δ + (1 / (2 * Real.pi)) * smoothTangentIntegral t φ' - (N_int : ℝ) := by
    rw [hperf, hholes]; ring
  have hdec := boundaryValence_add_smoothTangentIntegral_eq hM t φ' δ hHopf
  refine ⟨hval, ?_⟩
  rw [hval, hdec, surfaceEulerChar_planar]
  push_cast; ring

/-! ### Section 4: The `3π / 4` convex corner threshold -/

/-- **Flat convex corner threshold (`3π/4 ≤ α < π`)**: for a cross field (`M = 4`) at a convex
corner of interior angle `α ∈ [3π/4, π)`, no corner singularity is placed (`m = 0`, index `k = 0`)
and the minimal rotation equals the full exterior turning angle `π - α`. -/
theorem threshold_three_pi_div_four_flat {α : ℝ}
    (hα : 3 * Real.pi / 4 ≤ α ∧ α < Real.pi) :
    cornerSingularityMult 4 (Real.pi - α) = 0 ∧
      minimalTurnMod 4 (Real.pi - α) = Real.pi - α := by
  have hm : cornerSingularityMult 4 (Real.pi - α) = 0 := by
    rw [cornerSingularityMult_eq_of_Ioc (by norm_num : 0 < 4) (Real.pi - α) 0]
    push_cast; constructor <;> linarith [Real.pi_pos, hα.1, hα.2]
  refine ⟨hm, ?_⟩
  rw [minimalTurnMod_def, hm]; norm_num

/-- For a cross field (`M = 4`) at any convex corner of interior angle `α ∈ [π/4, 3π/4)`, the
corner singularity multiplicity is `m = 1` (index `k = 1/4`) and the minimal rotation is
`π/2 - α`. -/
theorem cornerSingularityMult_four_eq_one_of_Ico {α : ℝ}
    (hα : Real.pi / 4 ≤ α ∧ α < 3 * Real.pi / 4) :
    cornerSingularityMult 4 (Real.pi - α) = 1 ∧
      minimalTurnMod 4 (Real.pi - α) = Real.pi / 2 - α := by
  have hm : cornerSingularityMult 4 (Real.pi - α) = 1 := by
    rw [cornerSingularityMult_eq_of_Ioc (by norm_num : 0 < 4) (Real.pi - α) 1]
    push_cast; constructor <;> linarith [Real.pi_pos, hα.1, hα.2]
  refine ⟨hm, ?_⟩
  rw [minimalTurnMod_def, hm]; push_cast; ring

/-- **Sharp convex corner threshold (`π/2 ≤ α < 3π/4`)**: for a cross field (`M = 4`) at a convex
corner of interior angle `α ∈ [π/2, 3π/4)`, a `1/4` corner singularity is placed (`m = 1`) and the
minimal rotation equals `π/2 - α`. -/
theorem threshold_three_pi_div_four_sharp {α : ℝ}
    (hα : Real.pi / 2 ≤ α ∧ α < 3 * Real.pi / 4) :
    cornerSingularityMult 4 (Real.pi - α) = 1 ∧
      minimalTurnMod 4 (Real.pi - α) = Real.pi / 2 - α :=
  cornerSingularityMult_four_eq_one_of_Ico ⟨by linarith [Real.pi_pos, hα.1], hα.2⟩

/-! ### Section 5: Concrete polygonal and perforated domains -/

/-- For a simple polygon with straight edges (`φ' = 0`) and exterior turning angles `δ : Fin N → ℝ`
summing to `2π`, any continuous 4th-power cross-field representation matching the corner-smoothed
boundary map on `Circle` has total interior cross-field index equal to `boundaryValence 4 δ`. -/
private theorem polygon_interior_crossField_index {N : ℕ} (t : Fin (N + 1) → ℝ)
    (δ : Fin N → ℝ) (hsum : ∑ j : Fin N, δ j = 2 * Real.pi)
    (u_bdry : C(Circle, Circle)) {F : ℝ → ℝ} (hF : u_bdry.IsCircleLift F)
    (hinc : F (2 * Real.pi) - F 0 =
      (4 : ℝ) * (smoothTangentIntegral t (fun _ _ ↦ 0) + ∑ j : Fin N, minimalTurnMod 4 (δ j)))
    {g : ℂ → ℂ} (hg : Continuous g) {Z : Finset ℂ}
    (hZ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ∈ Z ↔ g z = 0)
    (hZball : ∀ z ∈ Z, z ∈ Metric.ball (0 : ℂ) 1)
    (hu : ∀ w : Circle, (u_bdry w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w) :
    ∑ z ∈ Z, (planarVectorFieldIndex hg z : ℝ) / 4 = boundaryValence 4 δ := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hHopf : (1 / (2 * Real.pi)) *
      (smoothTangentIntegral t (fun _ _ ↦ 0) + ∑ j : Fin N, δ j) = ((1 : ℤ) : ℝ) := by
    rw [smoothTangentIntegral_zero, zero_add, hsum]; push_cast; field_simp [hpi]
  have hph := (generalizedPoincareHopf_disk (M := 4) (by norm_num) t (fun _ _ ↦ 0) δ hHopf
    u_bdry hF hinc hg hZ hZball hu).1
  simpa [smoothTangentIntegral_zero] using hph

/-- Boundary valence of a regular `N`-gon with uniform exterior turning angle `c`. -/
private theorem boundaryValence_const {M N : ℕ} (c : ℝ) :
    boundaryValence M (fun _ : Fin N ↦ c) =
      (1 / (2 * Real.pi)) * ((N : ℝ) * minimalTurnMod M c) := by
  rw [boundaryValence_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Unit square (`4` corners of `π/2`)**: exterior turning angles sum to `2π`, the boundary
valence is `0`, and every matching interior cross field has total interior index `0`. -/
theorem unitSquare_valence_and_index :
    let δ : Fin 4 → ℝ := fun _ ↦ Real.pi - Real.pi / 2
    (∑ j : Fin 4, δ j = 2 * Real.pi) ∧
    boundaryValence 4 δ = 0 ∧
    (∀ (t : Fin 5 → ℝ) (u_bdry : C(Circle, Circle)) (F : ℝ → ℝ) (_ : u_bdry.IsCircleLift F)
        (_ : F (2 * Real.pi) - F 0 =
          (4 : ℝ) * (smoothTangentIntegral t (fun _ _ ↦ 0) + ∑ j : Fin 4, minimalTurnMod 4 (δ j)))
        (g : ℂ → ℂ) (hg : Continuous g) (Z : Finset ℂ)
        (_ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ∈ Z ↔ g z = 0)
        (_ : ∀ z ∈ Z, z ∈ Metric.ball (0 : ℂ) 1)
        (_ : ∀ w : Circle, (u_bdry w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w),
      ∑ z ∈ Z, (planarVectorFieldIndex hg z : ℝ) / 4 = 0) := by
  dsimp only
  set δ : Fin 4 → ℝ := fun _ ↦ Real.pi - Real.pi / 2
  have hsum : ∑ j : Fin 4, δ j = 2 * Real.pi := by simp [δ]; ring
  have hturn : minimalTurnMod 4 (Real.pi - Real.pi / 2) = 0 := by
    have h := (threshold_three_pi_div_four_sharp ⟨le_rfl, by linarith [Real.pi_pos]⟩).2
    linarith
  have hval : boundaryValence 4 δ = 0 := by
    rw [show δ = fun _ : Fin 4 ↦ Real.pi - Real.pi / 2 from rfl, boundaryValence_const, hturn]
    ring
  refine ⟨hsum, hval, fun t u_bdry F hF hinc g hg Z hZ hZball hu ↦ ?_⟩
  rw [polygon_interior_crossField_index t δ hsum u_bdry hF hinc hg hZ hZball hu, hval]

/-- **Equilateral triangle (`3` corners of `π/3`)**: exterior turning angles sum to `2π`, the
boundary valence is `1/4`, and every matching interior cross field has total interior index
`1/4`. -/
theorem equilateralTriangle_valence_and_index :
    let δ : Fin 3 → ℝ := fun _ ↦ Real.pi - Real.pi / 3
    (∑ j : Fin 3, δ j = 2 * Real.pi) ∧
    boundaryValence 4 δ = 1 / 4 ∧
    (∀ (t : Fin 4 → ℝ) (u_bdry : C(Circle, Circle)) (F : ℝ → ℝ) (_ : u_bdry.IsCircleLift F)
        (_ : F (2 * Real.pi) - F 0 =
          (4 : ℝ) * (smoothTangentIntegral t (fun _ _ ↦ 0) + ∑ j : Fin 3, minimalTurnMod 4 (δ j)))
        (g : ℂ → ℂ) (hg : Continuous g) (Z : Finset ℂ)
        (_ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ∈ Z ↔ g z = 0)
        (_ : ∀ z ∈ Z, z ∈ Metric.ball (0 : ℂ) 1)
        (_ : ∀ w : Circle, (u_bdry w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w),
      ∑ z ∈ Z, (planarVectorFieldIndex hg z : ℝ) / 4 = 1 / 4) := by
  dsimp only
  set δ : Fin 3 → ℝ := fun _ ↦ Real.pi - Real.pi / 3
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsum : ∑ j : Fin 3, δ j = 2 * Real.pi := by simp [δ]; ring
  have hturn : minimalTurnMod 4 (Real.pi - Real.pi / 3) = Real.pi / 6 := by
    have h := (cornerSingularityMult_four_eq_one_of_Ico (α := Real.pi / 3)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).2
    linarith
  have hval : boundaryValence 4 δ = 1 / 4 := by
    rw [show δ = fun _ : Fin 3 ↦ Real.pi - Real.pi / 3 from rfl, boundaryValence_const, hturn]
    push_cast; field_simp [hpi]; ring
  refine ⟨hsum, hval, fun t u_bdry F hF hinc g hg Z hZ hZball hu ↦ ?_⟩
  rw [polygon_interior_crossField_index t δ hsum u_bdry hF hinc hg hZ hZball hu, hval]

/-- **Regular pentagon (`5` corners of `3π/5`)**: exterior turning angles sum to `2π`, the
boundary valence is `-1/4`, and every matching interior cross field has total interior index
`-1/4`. -/
theorem regularPentagon_valence_and_index :
    let δ : Fin 5 → ℝ := fun _ ↦ Real.pi - 3 * Real.pi / 5
    (∑ j : Fin 5, δ j = 2 * Real.pi) ∧
    boundaryValence 4 δ = -1 / 4 ∧
    (∀ (t : Fin 6 → ℝ) (u_bdry : C(Circle, Circle)) (F : ℝ → ℝ) (_ : u_bdry.IsCircleLift F)
        (_ : F (2 * Real.pi) - F 0 =
          (4 : ℝ) * (smoothTangentIntegral t (fun _ _ ↦ 0) + ∑ j : Fin 5, minimalTurnMod 4 (δ j)))
        (g : ℂ → ℂ) (hg : Continuous g) (Z : Finset ℂ)
        (_ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ∈ Z ↔ g z = 0)
        (_ : ∀ z ∈ Z, z ∈ Metric.ball (0 : ℂ) 1)
        (_ : ∀ w : Circle, (u_bdry w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w),
      ∑ z ∈ Z, (planarVectorFieldIndex hg z : ℝ) / 4 = -1 / 4) := by
  dsimp only
  set δ : Fin 5 → ℝ := fun _ ↦ Real.pi - 3 * Real.pi / 5
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsum : ∑ j : Fin 5, δ j = 2 * Real.pi := by simp [δ]; ring
  have hturn : minimalTurnMod 4 (Real.pi - 3 * Real.pi / 5) = -Real.pi / 10 := by
    have h := (threshold_three_pi_div_four_sharp (α := 3 * Real.pi / 5)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).2
    linarith
  have hval : boundaryValence 4 δ = -1 / 4 := by
    rw [show δ = fun _ : Fin 5 ↦ Real.pi - 3 * Real.pi / 5 from rfl, boundaryValence_const, hturn]
    push_cast; field_simp [hpi]; ring
  refine ⟨hsum, hval, fun t u_bdry F hF hinc g hg Z hZ hZball hu ↦ ?_⟩
  rw [polygon_interior_crossField_index t δ hsum u_bdry hF hinc hg hZ hZball hu, hval]

/-- **Regular hexagon (`6` corners of `2π/3`)**: exterior turning angles sum to `2π`, the boundary
valence is `-1/2`, and every matching interior cross field has total interior index `-1/2`. -/
theorem regularHexagon_valence_and_index :
    let δ : Fin 6 → ℝ := fun _ ↦ Real.pi - 2 * Real.pi / 3
    (∑ j : Fin 6, δ j = 2 * Real.pi) ∧
    boundaryValence 4 δ = -1 / 2 ∧
    (∀ (t : Fin 7 → ℝ) (u_bdry : C(Circle, Circle)) (F : ℝ → ℝ) (_ : u_bdry.IsCircleLift F)
        (_ : F (2 * Real.pi) - F 0 =
          (4 : ℝ) * (smoothTangentIntegral t (fun _ _ ↦ 0) + ∑ j : Fin 6, minimalTurnMod 4 (δ j)))
        (g : ℂ → ℂ) (hg : Continuous g) (Z : Finset ℂ)
        (_ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ∈ Z ↔ g z = 0)
        (_ : ∀ z ∈ Z, z ∈ Metric.ball (0 : ℂ) 1)
        (_ : ∀ w : Circle, (u_bdry w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w),
      ∑ z ∈ Z, (planarVectorFieldIndex hg z : ℝ) / 4 = -1 / 2) := by
  dsimp only
  set δ : Fin 6 → ℝ := fun _ ↦ Real.pi - 2 * Real.pi / 3
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsum : ∑ j : Fin 6, δ j = 2 * Real.pi := by simp [δ]; ring
  have hturn : minimalTurnMod 4 (Real.pi - 2 * Real.pi / 3) = -Real.pi / 6 := by
    have h := (threshold_three_pi_div_four_sharp (α := 2 * Real.pi / 3)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).2
    linarith
  have hval : boundaryValence 4 δ = -1 / 2 := by
    rw [show δ = fun _ : Fin 6 ↦ Real.pi - 2 * Real.pi / 3 from rfl, boundaryValence_const, hturn]
    push_cast; field_simp [hpi]
  refine ⟨hsum, hval, fun t u_bdry F hF hinc g hg Z hZ hZball hu ↦ ?_⟩
  rw [polygon_interior_crossField_index t δ hsum u_bdry hF hinc hg hZ hZball hu, hval]

/-- Exterior turning angles of a convex hexagon with two flat corners of interior angle
`5π/6 > 3π/4` and four sharp corners of interior angle `7π/12 < 3π/4`. -/
def fig16TopHexagonAngles : Fin 6 → ℝ :=
  ![Real.pi - 5 * Real.pi / 6, Real.pi - 5 * Real.pi / 6, Real.pi - 7 * Real.pi / 12,
    Real.pi - 7 * Real.pi / 12, Real.pi - 7 * Real.pi / 12, Real.pi - 7 * Real.pi / 12]

/-- Definitional unfolding of `fig16TopHexagonAngles`. -/
theorem fig16TopHexagonAngles_def :
    fig16TopHexagonAngles =
      ![Real.pi - 5 * Real.pi / 6, Real.pi - 5 * Real.pi / 6, Real.pi - 7 * Real.pi / 12,
        Real.pi - 7 * Real.pi / 12, Real.pi - 7 * Real.pi / 12, Real.pi - 7 * Real.pi / 12] := by
  rfl

/-- **Convex hexagon with two `5π/6` and four `7π/12` corners**: exterior turning angles sum to
`2π`, the boundary valence is `0`, and every matching interior cross field has total interior
index `0`. -/
theorem fig16TopHexagon_valence_and_index :
    (∑ j : Fin 6, fig16TopHexagonAngles j = 2 * Real.pi) ∧
    boundaryValence 4 fig16TopHexagonAngles = 0 ∧
    (∀ (t : Fin 7 → ℝ) (u_bdry : C(Circle, Circle)) (F : ℝ → ℝ) (_ : u_bdry.IsCircleLift F)
        (_ : F (2 * Real.pi) - F 0 =
          (4 : ℝ) * (smoothTangentIntegral t (fun _ _ ↦ 0) +
            ∑ j : Fin 6, minimalTurnMod 4 (fig16TopHexagonAngles j)))
        (g : ℂ → ℂ) (hg : Continuous g) (Z : Finset ℂ)
        (_ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ∈ Z ↔ g z = 0)
        (_ : ∀ z ∈ Z, z ∈ Metric.ball (0 : ℂ) 1)
        (_ : ∀ w : Circle, (u_bdry w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w),
      ∑ z ∈ Z, (planarVectorFieldIndex hg z : ℝ) / 4 = 0) := by
  have hsum : ∑ j : Fin 6, fig16TopHexagonAngles j = 2 * Real.pi := by
    rw [Fin.sum_univ_six, fig16TopHexagonAngles_def]; simp; ring
  have hflat : minimalTurnMod 4 (Real.pi - 5 * Real.pi / 6) = Real.pi / 6 := by
    have h := (threshold_three_pi_div_four_flat (α := 5 * Real.pi / 6)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).2
    linarith
  have hsharp : minimalTurnMod 4 (Real.pi - 7 * Real.pi / 12) = -Real.pi / 12 := by
    have h := (threshold_three_pi_div_four_sharp (α := 7 * Real.pi / 12)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).2
    linarith
  have hval : boundaryValence 4 fig16TopHexagonAngles = 0 := by
    rw [boundaryValence_def, Fin.sum_univ_six, fig16TopHexagonAngles_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hflat, hsharp]; ring
  refine ⟨hsum, hval, fun t u_bdry F hF hinc g hg Z hZ hZball hu ↦ ?_⟩
  rw [polygon_interior_crossField_index t fig16TopHexagonAngles hsum u_bdry hF hinc hg hZ hZball hu,
    hval]

/-- Exterior turning angles of a convex hexagon with four flat corners of interior angle
`5π/6 > 3π/4` and two sharp corners of interior angle `π/3 < 3π/4`. -/
def fig16BottomHexagonAngles : Fin 6 → ℝ :=
  ![Real.pi - 5 * Real.pi / 6, Real.pi - 5 * Real.pi / 6, Real.pi - 5 * Real.pi / 6,
    Real.pi - 5 * Real.pi / 6, Real.pi - Real.pi / 3, Real.pi - Real.pi / 3]

/-- Definitional unfolding of `fig16BottomHexagonAngles`. -/
theorem fig16BottomHexagonAngles_def :
    fig16BottomHexagonAngles =
      ![Real.pi - 5 * Real.pi / 6, Real.pi - 5 * Real.pi / 6, Real.pi - 5 * Real.pi / 6,
        Real.pi - 5 * Real.pi / 6, Real.pi - Real.pi / 3, Real.pi - Real.pi / 3] := by
  rfl

/-- **Convex hexagon with four `5π/6` and two `π/3` corners**: exterior turning angles sum to `2π`,
the boundary valence is `1/2`, and every matching interior cross field has total interior index
`1/2`. -/
theorem fig16BottomHexagon_valence_and_index :
    (∑ j : Fin 6, fig16BottomHexagonAngles j = 2 * Real.pi) ∧
    boundaryValence 4 fig16BottomHexagonAngles = 1 / 2 ∧
    (∀ (t : Fin 7 → ℝ) (u_bdry : C(Circle, Circle)) (F : ℝ → ℝ) (_ : u_bdry.IsCircleLift F)
        (_ : F (2 * Real.pi) - F 0 =
          (4 : ℝ) * (smoothTangentIntegral t (fun _ _ ↦ 0) +
            ∑ j : Fin 6, minimalTurnMod 4 (fig16BottomHexagonAngles j)))
        (g : ℂ → ℂ) (hg : Continuous g) (Z : Finset ℂ)
        (_ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ∈ Z ↔ g z = 0)
        (_ : ∀ z ∈ Z, z ∈ Metric.ball (0 : ℂ) 1)
        (_ : ∀ w : Circle, (u_bdry w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w),
      ∑ z ∈ Z, (planarVectorFieldIndex hg z : ℝ) / 4 = 1 / 2) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsum : ∑ j : Fin 6, fig16BottomHexagonAngles j = 2 * Real.pi := by
    rw [Fin.sum_univ_six, fig16BottomHexagonAngles_def]; simp; ring
  have hflat : minimalTurnMod 4 (Real.pi - 5 * Real.pi / 6) = Real.pi / 6 := by
    have h := (threshold_three_pi_div_four_flat (α := 5 * Real.pi / 6)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).2
    linarith
  have hsharp : minimalTurnMod 4 (Real.pi - Real.pi / 3) = Real.pi / 6 := by
    have h := (cornerSingularityMult_four_eq_one_of_Ico (α := Real.pi / 3)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).2
    linarith
  have hval : boundaryValence 4 fig16BottomHexagonAngles = 1 / 2 := by
    rw [boundaryValence_def, Fin.sum_univ_six, fig16BottomHexagonAngles_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hflat, hsharp]; field_simp [hpi]; ring
  refine ⟨hsum, hval, fun t u_bdry F hF hinc g hg Z hZ hZball hu ↦ ?_⟩
  rw [polygon_interior_crossField_index t fig16BottomHexagonAngles hsum u_bdry hF hinc hg hZ
    hZball hu, hval]

/-- **Perforated hexagonal domain (`χ = 0`)**: with external hexagon `fig16BottomHexagonAngles`
(`V = 1/2`) and a smooth circular internal hole contributing `(1 / (2π)) ∫ dφ = -1`, the total
interior cross-field index equals `1/2 + (-1) = -1/2`. -/
theorem fig17PerforatedHexagon_valence_and_index :
    (surfaceEulerChar 0 (1 + 1) = 0) ∧
    (boundaryValence 4 fig16BottomHexagonAngles + (1 / (2 * Real.pi)) * (-(2 * Real.pi)) =
      -1 / 2) ∧
    (∀ (t : Fin 7 → ℝ) (g : ℂ → ℂ) (hg : Continuous g) (Z Z_int : Finset ℂ)
        (_ : ∀ z, z ∈ Z ↔ g z = 0) (_ : ∀ z ∈ Z, ‖z‖ < 1)
        (c : Fin 1 → ℂ) (r : Fin 1 → ℝ) (_ : ∀ k, 0 < r k)
        (_ : Pairwise fun j k ↦ Disjoint (Metric.ball (c j) (r j)) (Metric.ball (c k) (r k)))
        (_ : ∀ k, ∀ z ∈ Metric.sphere (c k) (r k), g z ≠ 0)
        (_ : ∀ z, z ∈ Z_int ↔ z ∈ Z ∧ ∀ k, z ∉ Metric.ball (c k) (r k))
        (u_ext : C(Circle, Circle)) (F_ext : ℝ → ℝ) (_ : u_ext.IsCircleLift F_ext)
        (_ : F_ext (2 * Real.pi) - F_ext 0 =
          (4 : ℝ) * (smoothTangentIntegral t (fun _ _ ↦ 0) +
            ∑ j : Fin 6, minimalTurnMod 4 (fig16BottomHexagonAngles j)))
        (_ : ∀ w : Circle, (u_ext w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w)
        (u_hole_cw : Fin 1 → C(Circle, Circle)) (F_hole : Fin 1 → ℝ → ℝ)
        (_ : ∀ k, (u_hole_cw k).IsCircleLift (F_hole k))
        (_ : ∀ k, F_hole k (2 * Real.pi) - F_hole k 0 = (4 : ℝ) * (-(2 * Real.pi)))
        (_ : ∀ (k : Fin 1) (w : Circle),
          (u_hole_cw k w : ℂ) =
            (‖g (c k + (r k : ℂ) * conj (w : ℂ))‖⁻¹ : ℝ) •
              g (c k + (r k : ℂ) * conj (w : ℂ))),
      ∑ z ∈ Z_int, (planarVectorFieldIndex hg z : ℝ) / 4 = -1 / 2) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hval : boundaryValence 4 fig16BottomHexagonAngles = 1 / 2 :=
    fig16BottomHexagon_valence_and_index.2.1
  have hnet : boundaryValence 4 fig16BottomHexagonAngles +
      (1 / (2 * Real.pi)) * (-(2 * Real.pi)) = -1 / 2 := by
    rw [hval]; field_simp [hpi]; ring
  refine ⟨by rw [surfaceEulerChar_planar]; norm_num, hnet, fun t g hg Z Z_int hZ hZball c r hr
    hdisj havoid hZ_int u_ext F_ext hF_ext hinc_ext hu_ext u_hole_cw F_hole hF_hole hinc_hole
    hu_hole_cw ↦ ?_⟩
  have hperf := generalizedPoincareHopf_perforated (M := 4) (by norm_num) t (fun _ _ ↦ 0)
    fig16BottomHexagonAngles (fun _ : Fin 1 ↦ -(2 * Real.pi)) hg hZ hZball hr hdisj havoid hZ_int
    u_ext hF_ext hinc_ext hu_ext u_hole_cw hF_hole hinc_hole hu_hole_cw
  push_cast at hperf
  rw [hperf, smoothTangentIntegral_zero, mul_zero, add_zero, Fin.sum_univ_one]
  exact hnet

/-- Explicit continuous planar 4th-power witness `g(z) = z ^ 4 * (conj (z - 3/4)) ^ 2` on the
perforated unit disk `B(0, 1) \ B(0, 1/2)` realizing external valence `V = 1/2`, circular hole
contribution `-1`, and interior cross-field index `-1/2` at `z = 3/4`. -/
theorem fig17PerforatedHexagon_witness (t : Fin 7 → ℝ) :
    let g : ℂ → ℂ := fun z ↦ z ^ 4 * (conj (z - (3 / 4 : ℂ))) ^ 2
    ∃ (hg : Continuous g) (u_ext : C(Circle, Circle)) (F_ext : ℝ → ℝ)
      (u_hole_cw : Fin 1 → C(Circle, Circle)) (F_hole : Fin 1 → ℝ → ℝ),
      u_ext.IsCircleLift F_ext ∧
      F_ext (2 * Real.pi) - F_ext 0 =
        (4 : ℝ) * (smoothTangentIntegral t (fun _ _ ↦ 0) +
          ∑ j : Fin 6, minimalTurnMod 4 (fig16BottomHexagonAngles j)) ∧
      (∀ w : Circle, (u_ext w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w) ∧
      (∀ k, (u_hole_cw k).IsCircleLift (F_hole k)) ∧
      (∀ k, F_hole k (2 * Real.pi) - F_hole k 0 = (4 : ℝ) * (-(2 * Real.pi))) ∧
      (∀ (k : Fin 1) (w : Circle),
        (u_hole_cw k w : ℂ) =
          (‖g ((0 : ℂ) + ((1 / 2 : ℝ) : ℂ) * conj (w : ℂ))‖⁻¹ : ℝ) •
            g ((0 : ℂ) + ((1 / 2 : ℝ) : ℂ) * conj (w : ℂ))) ∧
      (planarVectorFieldIndex hg (3 / 4 : ℂ) : ℝ) / 4 = -1 / 2 := by
  dsimp only
  let g : ℂ → ℂ := fun z ↦ z ^ 4 * (conj (z - (3 / 4 : ℂ))) ^ 2
  have hg : Continuous g := by fun_prop
  have hnorm34 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by
    rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  have hne_ext_factor : ∀ w : Circle, (w : ℂ) - (3 / 4 : ℂ) ≠ 0 := fun w h0 ↦ by
    have hw : (w : ℂ) = (3 / 4 : ℂ) := sub_eq_zero.1 h0
    have h1 := Circle.norm_coe w
    rw [hw, hnorm34] at h1; norm_num at h1
  have hne_hole_factor : ∀ w : Circle, ((1 / 2 : ℝ) : ℂ) * conj (w : ℂ) - (3 / 4 : ℂ) ≠ 0 :=
    fun w h0 ↦ by
      have hw : ((1 / 2 : ℝ) : ℂ) * conj (w : ℂ) = (3 / 4 : ℂ) := sub_eq_zero.1 h0
      have h1 : ‖((1 / 2 : ℝ) : ℂ) * conj (w : ℂ)‖ = 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
          Complex.norm_conj, Circle.norm_coe, mul_one]
      rw [hw, hnorm34] at h1; norm_num at h1
  let u4 : C(Circle, Circle) :=
    ⟨fun w ↦ unitCircleOfNeZero ((w : ℂ) - (3 / 4 : ℂ)) (hne_ext_factor w),
      continuous_unitCircleOfNeZero (continuous_subtype_val.sub continuous_const) hne_ext_factor⟩
  let u_ext : C(Circle, Circle) := Circle.zpowContinuousMap 4 * (u4⁻¹ ^ 2)
  have hu_ext_match : ∀ w : Circle, (u_ext w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w := fun w ↦ by
    have hnorm_g : ‖g w‖ = ‖(w : ℂ) - (3 / 4 : ℂ)‖ ^ 2 := by
      simp only [g, norm_mul, norm_pow, Circle.norm_coe, Complex.norm_conj, one_pow, one_mul]
    change (((Circle.zpowContinuousMap 4 w : Circle) * ((u4 w)⁻¹ ^ 2) : Circle) : ℂ) =
      (‖g w‖⁻¹ : ℝ) • g w
    rw [Circle.coe_mul, Circle.zpowContinuousMap_apply, Circle.coe_pow, Circle.coe_inv_eq_conj,
      show (u4 w : ℂ) = (‖(w : ℂ) - (3 / 4 : ℂ)‖⁻¹ : ℝ) • ((w : ℂ) - (3 / 4 : ℂ)) from
        coe_unitCircleOfNeZero _ _]
    rw [hnorm_g, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_pow]
    have hw4 : (((w ^ (4 : ℤ) : Circle) : ℂ)) = (w : ℂ) ^ 4 := by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, Circle.coe_pow]
    rw [hw4]; simp only [g]; push_cast; ring
  have hu4_deg : u4.circleDegree = 1 := by
    rw [ContinuousMap.circleDegree_def, ← Circle.degree_expLoop]
    refine Circle.degree_eq_of_norm_sub_lt (Circle.expLoop.map u4.continuous) Circle.expLoop
      (z := fun s ↦ (Circle.expLoop s : ℂ) - (3 / 4 : ℂ))
      (w := fun s ↦ (Circle.expLoop s : ℂ)) ?_ ?_ ?_
    · intro s
      change (unitCircleOfNeZero ((Circle.expLoop s : ℂ) - (3 / 4 : ℂ)) _ : ℂ) = _
      rw [coe_unitCircleOfNeZero, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
    · intro s
      rw [Circle.norm_coe, Complex.ofReal_one, div_one]
    · intro s
      rw [sub_sub_cancel_left, norm_neg, hnorm34, Circle.norm_coe]; norm_num
  have hu_ext_deg : u_ext.circleDegree = 2 := by
    simp only [u_ext, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_zpowContinuousMap,
      ContinuousMap.circleDegree_pow, ContinuousMap.circleDegree_inv, hu4_deg]
    norm_num
  let v4 : C(Circle, Circle) :=
    ⟨fun w ↦ unitCircleOfNeZero (((1 / 2 : ℝ) : ℂ) * conj (w : ℂ) - (3 / 4 : ℂ))
        (hne_hole_factor w),
      continuous_unitCircleOfNeZero
        ((continuous_const.mul (Complex.continuous_conj.comp continuous_subtype_val)).sub
          continuous_const)
        hne_hole_factor⟩
  let u_hole_cw : Fin 1 → C(Circle, Circle) :=
    fun _ ↦ Circle.zpowContinuousMap (-4) * (v4⁻¹ ^ 2)
  have hu_hole_match : ∀ (k : Fin 1) (w : Circle),
      (u_hole_cw k w : ℂ) =
        (‖g ((0 : ℂ) + ((1 / 2 : ℝ) : ℂ) * conj (w : ℂ))‖⁻¹ : ℝ) •
          g ((0 : ℂ) + ((1 / 2 : ℝ) : ℂ) * conj (w : ℂ)) := fun _ w ↦ by
    have hnorm_half : ‖((1 / 2 : ℝ) : ℂ) * conj (w : ℂ)‖ = 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
        Complex.norm_conj, Circle.norm_coe, mul_one]
    have hnorm_g : ‖g ((0 : ℂ) + ((1 / 2 : ℝ) : ℂ) * conj (w : ℂ))‖ =
        (1 / 16 : ℝ) * ‖((1 / 2 : ℝ) : ℂ) * conj (w : ℂ) - (3 / 4 : ℂ)‖ ^ 2 := by
      rw [zero_add]; simp only [g, norm_mul, norm_pow, hnorm_half, Complex.norm_conj]; norm_num
    change (((Circle.zpowContinuousMap (-4) w : Circle) * ((v4 w)⁻¹ ^ 2) : Circle) : ℂ) = _
    rw [Circle.coe_mul, Circle.zpowContinuousMap_apply, Circle.coe_pow, Circle.coe_inv_eq_conj,
      show (v4 w : ℂ) =
        (‖((1 / 2 : ℝ) : ℂ) * conj (w : ℂ) - (3 / 4 : ℂ)‖⁻¹ : ℝ) •
          (((1 / 2 : ℝ) : ℂ) * conj (w : ℂ) - (3 / 4 : ℂ)) from coe_unitCircleOfNeZero _ _]
    rw [hnorm_g, zero_add, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal,
      mul_pow]
    have hw4 : (((w ^ (-4 : ℤ) : Circle) : ℂ)) = (conj (w : ℂ)) ^ 4 := by
      rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
        Circle.coe_inv_eq_conj, Circle.coe_pow, map_pow]
    rw [hw4]; simp only [g, mul_pow]; push_cast; ring
  have hv4_deg : v4.circleDegree = 0 := by
    rw [ContinuousMap.circleDegree_def, ← Circle.degree_refl (-1 : Circle)]
    refine Circle.degree_eq_of_norm_sub_lt (Circle.expLoop.map v4.continuous) (Path.refl (-1))
      (z := fun s ↦ ((1 / 2 : ℝ) : ℂ) * conj (Circle.expLoop s : ℂ) - (3 / 4 : ℂ))
      (w := fun _ ↦ -(3 / 4 : ℂ)) ?_ ?_ ?_
    · intro s
      change (unitCircleOfNeZero (((1 / 2 : ℝ) : ℂ) * conj (Circle.expLoop s : ℂ) - (3 / 4 : ℂ))
        _ : ℂ) = _
      rw [coe_unitCircleOfNeZero, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
    · intro s
      simp only [Path.refl_apply, Circle.coe_neg, Circle.coe_one, norm_neg, hnorm34]
      push_cast; ring
    · intro s
      rw [sub_neg_eq_add, sub_add_cancel, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num), Complex.norm_conj, Circle.norm_coe, mul_one,
        norm_neg, hnorm34]
      norm_num
  have hu_hole_deg : ∀ k : Fin 1, (u_hole_cw k).circleDegree = -4 := fun _ ↦ by
    simp only [u_hole_cw, ContinuousMap.circleDegree_mul,
      ContinuousMap.circleDegree_zpowContinuousMap, ContinuousMap.circleDegree_pow,
      ContinuousMap.circleDegree_inv, hv4_deg]
    norm_num
  obtain ⟨F_ext, hF_ext⟩ := ContinuousMap.exists_isCircleLift u_ext
  obtain ⟨F_h, hF_h⟩ := ContinuousMap.exists_isCircleLift (u_hole_cw 0)
  let F_hole : Fin 1 → ℝ → ℝ := fun _ ↦ F_h
  have hF_hole : ∀ k : Fin 1, (u_hole_cw k).IsCircleLift (F_hole k) := fun k ↦ by
    rw [Fin.eq_zero k]; exact hF_h
  have hsum_turn : ∑ j : Fin 6, minimalTurnMod 4 (fig16BottomHexagonAngles j) = Real.pi := by
    have hval := fig16BottomHexagon_valence_and_index.2.1
    rw [boundaryValence_def] at hval
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi] at hval; linarith
  have hinc_ext : F_ext (2 * Real.pi) - F_ext 0 =
      (4 : ℝ) * (smoothTangentIntegral t (fun _ _ ↦ 0) +
        ∑ j : Fin 6, minimalTurnMod 4 (fig16BottomHexagonAngles j)) := by
    have h0 := hF_ext.add_two_pi 0
    rw [zero_add, hu_ext_deg] at h0
    rw [smoothTangentIntegral_zero, zero_add, hsum_turn]
    push_cast at h0; linarith
  have hinc_hole : ∀ k : Fin 1, F_hole k (2 * Real.pi) - F_hole k 0 = (4 : ℝ) * (-(2 * Real.pi)) :=
    fun k ↦ by
      have h0 := (hF_hole k).add_two_pi 0
      rw [zero_add, hu_hole_deg k] at h0
      push_cast at h0; linarith
  have hZ : ∀ z : ℂ, z ∈ ({0, (3 / 4 : ℂ)} : Finset ℂ) ↔ g z = 0 := fun z ↦ by
    simp only [g, Finset.mem_insert, Finset.mem_singleton, mul_eq_zero, pow_eq_zero_iff
      (by norm_num : 4 ≠ 0), pow_eq_zero_iff (by norm_num : 2 ≠ 0), map_eq_zero, sub_eq_zero]
  have hZball : ∀ z ∈ ({0, (3 / 4 : ℂ)} : Finset ℂ), ‖z‖ < 1 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · simp
    · rw [hnorm34]; norm_num
  have havoid : ∀ k : Fin 1, ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2 : ℝ), g z ≠ 0 :=
    fun _ z hz h0 ↦ by
    have hmem := (hZ z).2 h0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hdist : ‖z‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    rcases hmem with rfl | rfl
    · simp at hdist
    · rw [hnorm34] at hdist; norm_num at hdist
  have hZ_int : ∀ z : ℂ, z ∈ ({(3 / 4 : ℂ)} : Finset ℂ) ↔
      z ∈ ({0, (3 / 4 : ℂ)} : Finset ℂ) ∧ ∀ _ : Fin 1, z ∉ Metric.ball (0 : ℂ) (1 / 2) := by
    intro z
    simp only [Finset.mem_singleton, Finset.mem_insert, Metric.mem_ball, dist_zero_right,
      Fin.forall_fin_one]
    constructor
    · rintro rfl
      refine ⟨Or.inr rfl, ?_⟩
      rw [hnorm34]; norm_num
    · rintro ⟨rfl | rfl, hnot⟩
      · exact absurd (by simp : ‖(0 : ℂ)‖ < 1 / 2) hnot
      · rfl
  have hidx := fig17PerforatedHexagon_valence_and_index.2.2 t g hg {0, (3 / 4 : ℂ)} {(3 / 4 : ℂ)}
    hZ hZball (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num)
    (fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk) havoid hZ_int
    u_ext F_ext hF_ext hinc_ext hu_ext_match u_hole_cw F_hole hF_hole hinc_hole hu_hole_match
  rw [Finset.sum_singleton] at hidx
  exact ⟨hg, u_ext, F_ext, u_hole_cw, F_hole, hF_ext, hinc_ext, hu_ext_match, hF_hole, hinc_hole,
    hu_hole_match, hidx⟩

end Papers.arxiv_2010_16381

end
