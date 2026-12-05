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

public import Papers.arxiv_2011_07717.GroupRingModel

import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Classification and Matrix Geometry of Group-Ring Equilibrium Sets

Explicit geometric decompositions and matrix-algebraic structure of the equilibrium set
`Papers.arxiv_2011_07717.equilibriumSet ℝ G N` for the real group-ring aggregation model:
- Complete equilibrium triviality `equilibriumSet ℝ G N = Set.univ` over groups of exponent two
  (`∀ g : G, g ^ 2 = 1`), specializing to `Multiplicative (ZMod 2)` (where every trajectory has
  identically zero vector field and remains constant) and finite direct powers
  `Fin n → Multiplicative (ZMod 2)`, contrasted with `equilibriumSet ℂ (Multiplicative (ZMod 2)) 2 ≠
  Set.univ` over `ℂ`.
- Euclidean `ℝ³` coordinate linear isometry `Papers.arxiv_2011_07717.zmod3CoordEquiv` for
  `MonoidAlgebra ℝ (Multiplicative (ZMod 3))`, compiling disproofs of both raw set-equality and
  raw disjointness claims for the uncorrected three-piece formulas, and the repaired disjoint
  three-piece classification `Papers.arxiv_2011_07717.equilibriumSet_zmod3_eq_disjoint_union`.
- Elementary shift matrices `Papers.arxiv_2011_07717.shiftMatrix` (`A^g ∈ ℝ^{G × G}`), their
  transpose, hermitian-transpose, homomorphism, and injectivity laws, the skew-shift linear
  operators `Papers.arxiv_2011_07717.skewShiftLinearMap` and
  `Papers.arxiv_2011_07717.rowSkewShiftLinearMap` with kernel
  `Papers.arxiv_2011_07717.skewShiftNullSpace`, the global disjoint branch decomposition
  `Papers.arxiv_2011_07717.equilibriumSet_real_eq_disjoint_union` over arbitrary finite groups, and
  the right-coset constancy and Lagrange nullity formula
  `Papers.arxiv_2011_07717.finrank_skewShiftNullSpace` relative to
  `Papers.arxiv_2011_07717.sqSubgroup` (`H(g) = ⟨g²⟩`).

## Main declarations

- `Papers.arxiv_2011_07717.equilibriumSet_eq_univ_of_sq_eq_one`,
  `Papers.arxiv_2011_07717.equilibriumSet_zmod2_eq_univ`,
  `Papers.arxiv_2011_07717.flockVectorField_zmod2_eq_zero`,
  `Papers.arxiv_2011_07717.isFlockSolution_zmod2_eq_const`,
  `Papers.arxiv_2011_07717.equilibriumSet_pi_zmod2_eq_univ`,
  `Papers.arxiv_2011_07717.equilibriumSet_complex_zmod2_ne_univ`.
- `Papers.arxiv_2011_07717.zmod3CoordEquiv`, `Papers.arxiv_2011_07717.zmod3Piece1`,
  `Papers.arxiv_2011_07717.zmod3Piece2Raw`, `Papers.arxiv_2011_07717.zmod3Piece3Raw`,
  `Papers.arxiv_2011_07717.zmod3Piece2`, `Papers.arxiv_2011_07717.zmod3Piece3`,
  `Papers.arxiv_2011_07717.unit_mem_zmod3Piece2Raw_notMem_equilibriumSet`,
  `Papers.arxiv_2011_07717.equilibriumSet_zmod3_ne_raw_union`,
  `Papers.arxiv_2011_07717.not_disjoint_zmod3Piece_without_sdiff`,
  `Papers.arxiv_2011_07717.equilibriumSet_zmod3_eq_disjoint_union`.
- `Papers.arxiv_2011_07717.shiftMatrix`, `Papers.arxiv_2011_07717.transpose_shiftMatrix`,
  `Papers.arxiv_2011_07717.shiftMatrix_mul`, `Papers.arxiv_2011_07717.shiftMatrix_injective`,
  `Papers.arxiv_2011_07717.conjTranspose_shiftMatrix`.
- `Papers.arxiv_2011_07717.skewShiftLinearMap`, `Papers.arxiv_2011_07717.rowSkewShiftLinearMap`,
  `Papers.arxiv_2011_07717.skewShiftNullSpace`, `Papers.arxiv_2011_07717.equilibriumSetZero`,
  `Papers.arxiv_2011_07717.equilibriumSetSlice`, `Papers.arxiv_2011_07717.equilibriumSetOne`,
  `Papers.arxiv_2011_07717.equilibriumSetTwo`, `Papers.arxiv_2011_07717.equilibriumBranchIndex`,
  `Papers.arxiv_2011_07717.equilibriumBranchPiece`,
  `Papers.arxiv_2011_07717.equilibriumSet_real_eq_disjoint_union`.
- `Papers.arxiv_2011_07717.sqSubgroup`, `Papers.arxiv_2011_07717.skewShiftNullSpaceEquiv`,
  `Papers.arxiv_2011_07717.skewShiftNullSpace_eq_rightCoset_const`,
  `Papers.arxiv_2011_07717.finrank_skewShiftNullSpace`,
  `Papers.arxiv_2011_07717.cast_finrank_skewShiftNullSpace`.

## Source correspondence

- Source file: `GR.tex`.
- Section 3.2, Proposition 3.1, Eq. (3.7), Eq. (3.8) and following remark:
  `Papers.arxiv_2011_07717.equilibriumSet_eq_univ_of_sq_eq_one`,
  `Papers.arxiv_2011_07717.equilibriumSet_zmod2_eq_univ`,
  `Papers.arxiv_2011_07717.flockVectorField_zmod2_eq_zero`,
  `Papers.arxiv_2011_07717.isFlockSolution_zmod2_eq_const`,
  `Papers.arxiv_2011_07717.equilibriumSet_pi_zmod2_eq_univ`,
  `Papers.arxiv_2011_07717.equilibriumSet_complex_zmod2_ne_univ`.
- Section 3.3, Proposition 3.2, Eq. (3.9), Eq. (3.16), Eq. (3.17):
  `Papers.arxiv_2011_07717.zmod3CoordEquiv`,
  `Papers.arxiv_2011_07717.zmod3CoordEquiv_mem_sphere_iff`,
  `Papers.arxiv_2011_07717.zmod3Piece1`, `Papers.arxiv_2011_07717.zmod3Piece2Raw`,
  `Papers.arxiv_2011_07717.zmod3Piece3Raw`, `Papers.arxiv_2011_07717.zmod3Piece2`,
  `Papers.arxiv_2011_07717.zmod3Piece3`,
  `Papers.arxiv_2011_07717.unit_mem_zmod3Piece2Raw_notMem_equilibriumSet`,
  `Papers.arxiv_2011_07717.equilibriumSet_zmod3_ne_raw_union`,
  `Papers.arxiv_2011_07717.not_disjoint_zmod3Piece_without_sdiff`,
  `Papers.arxiv_2011_07717.equilibriumSet_zmod3_eq_disjoint_union`.
- Section 4.1, Eq. (4.2), Lemma 4.1, Eq. (4.3), Remark 4.1:
  `Papers.arxiv_2011_07717.shiftMatrix`, `Papers.arxiv_2011_07717.shiftMatrix_def`,
  `Papers.arxiv_2011_07717.shiftMatrix_apply_of_eq`,
  `Papers.arxiv_2011_07717.shiftMatrix_apply_of_ne`,
  `Papers.arxiv_2011_07717.shiftMatrix_apply_eq_one_iff`,
  `Papers.arxiv_2011_07717.shiftMatrix_eq_one_iff`, `Papers.arxiv_2011_07717.shiftMatrix_apply_inv`,
  `Papers.arxiv_2011_07717.transpose_shiftMatrix`, `Papers.arxiv_2011_07717.shiftMatrix_mul`,
  `Papers.arxiv_2011_07717.shiftMatrix_ne_of_ne`, `Papers.arxiv_2011_07717.shiftMatrix_injective`,
  `Papers.arxiv_2011_07717.conjTranspose_shiftMatrix`,
  `Papers.arxiv_2011_07717.conjTranspose_shiftMatrix_apply`.
- Theorem 4.1(1), Section 4.2, Eq. (4.6), Eq. (4.8), Eq. (4.9), Eq. (4.10), Eq. (4.14), Eq. (4.15):
  `Papers.arxiv_2011_07717.coeff_mul_star_eq_dotProduct_shiftMatrix`,
  `Papers.arxiv_2011_07717.dotProduct_vecMul_skewShift_eq_inner`,
  `Papers.arxiv_2011_07717.equilibriumSetZero`, `Papers.arxiv_2011_07717.equilibriumSetSlice`,
  `Papers.arxiv_2011_07717.equilibriumSet_real_eq_iInter`,
  `Papers.arxiv_2011_07717.equilibriumSetSlice_eq_skewShift`,
  `Papers.arxiv_2011_07717.equilibriumSetOne`,
  `Papers.arxiv_2011_07717.equilibriumSetOne_eq_skewShiftNullSpace`,
  `Papers.arxiv_2011_07717.equilibriumSetTwo`,
  `Papers.arxiv_2011_07717.equilibriumSetSlice_eq_union`,
  `Papers.arxiv_2011_07717.equilibriumBranchIndex`,
  `Papers.arxiv_2011_07717.equilibriumBranchPiece`,
  `Papers.arxiv_2011_07717.equilibriumBranchPiece_of_eq_one`,
  `Papers.arxiv_2011_07717.equilibriumBranchPiece_of_ne_one`,
  `Papers.arxiv_2011_07717.equilibriumSet_real_eq_disjoint_union`.
- Theorem 4.1(2), Section 4.3, Eq. (4.7), Eq. (4.17), Eq. (4.18), Eq. (4.19), Eq. (4.20),
  Eq. (4.21): `Papers.arxiv_2011_07717.skewShiftLinearMap`,
  `Papers.arxiv_2011_07717.rowSkewShiftLinearMap`, `Papers.arxiv_2011_07717.skewShiftNullSpace`,
  `Papers.arxiv_2011_07717.sqSubgroup`, `Papers.arxiv_2011_07717.rightCoset_sqSubgroup_eq_iff`,
  `Papers.arxiv_2011_07717.coeff_zpow_sq_mul_of_mem_skewShiftNullSpace`,
  `Papers.arxiv_2011_07717.skewShiftNullSpace_eq_rightCoset_const`,
  `Papers.arxiv_2011_07717.skewShiftNullSpaceEquiv`,
  `Papers.arxiv_2011_07717.finrank_skewShiftNullSpace`,
  `Papers.arxiv_2011_07717.cast_finrank_skewShiftNullSpace`,
  `Papers.arxiv_2011_07717.finrank_skewShiftNullSpace_perm_fin3`.

## Formalization notes

In Proposition 3.2 (Eq. (3.9)), the stated set definitions
`ℰ₂(ℝ[ℤ₃]) = {{xⁱ} : ⟨xⁱ, y⟩ = 0 for some y ≠ 0}` and
`ℰ₃(ℝ[ℤ₃]) = {{xⁱ} : φ(xᶜ) ∥ (1, 1, 1)}` fail both equality with `ℰ(ℝ[ℤ₃])` and pairwise
disjointness:
1. Without requiring `⟨y, (1, 1, 1)⟩ = 0` and excluding `ℰ₁ ∪ ℰ₃`, the unit-norm `N = 2` ensemble
   `X = (e, a)` is orthogonal to `y = a² ≠ 0` (hence lies in raw `ℰ₂`), yet `X ∉ ℰ(ℝ[ℤ₃])`
   because `xᶜ (x⁰)* - x⁰ (xᶜ)* ≠ 0` (`Papers.arxiv_2011_07717.equilibriumSet_zmod3_ne_raw_union`).
2. Without excluding `c = 0` from `ℰ₃` and subtracting `ℰ₁ ∪ ℰ₃` from `ℰ₂`, the three pieces
   overlap on unit-norm `N = 2` ensembles
   (`Papers.arxiv_2011_07717.not_disjoint_zmod3Piece_without_sdiff`).
Matching Cases A and B of the paper's proof (`y = (1, 1, 1) × φ(xᶜ) ≠ 0`, which satisfies
`⟨y, (1, 1, 1)⟩ = 0` and `xᶜ ∉ {0} ∪ ℝ(1, 1, 1) \ {0}`), `Papers.arxiv_2011_07717.zmod3Piece2` and
`Papers.arxiv_2011_07717.zmod3Piece3` incorporate these exact conditions and satisfy the disjoint
decomposition `Papers.arxiv_2011_07717.equilibriumSet_zmod3_eq_disjoint_union`.
-/

public section

open scoped GroupStarAlgebra Pointwise

namespace Papers.arxiv_2011_07717

open MonoidAlgebra

/-! ### Exponent-two groups and `ℝ[ℤ₂]` equilibrium triviality -/

section ExponentTwo

private lemma inv_eq_self_of_sq_eq_one {G : Type*} [Group G] (hsq : ∀ g : G, g ^ 2 = 1)
    (g : G) : g⁻¹ = g :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq g)

private lemma mul_comm_of_sq_eq_one {G : Type*} [Group G] (hsq : ∀ g : G, g ^ 2 = 1)
    (g₁ g₂ : G) : g₁ * g₂ = g₂ * g₁ := by
  calc
    g₁ * g₂ = (g₁ * g₂)⁻¹ := (inv_eq_self_of_sq_eq_one hsq (g₁ * g₂)).symm
    _ = g₂⁻¹ * g₁⁻¹ := mul_inv_rev g₁ g₂
    _ = g₂ * g₁ := by rw [inv_eq_self_of_sq_eq_one hsq g₁, inv_eq_self_of_sq_eq_one hsq g₂]

private lemma star_eq_self_of_sq_eq_one {G : Type*} [Group G] (hsq : ∀ g : G, g ^ 2 = 1)
    (x : MonoidAlgebra ℝ G) : star x = x := by
  ext g
  rw [coeff_star_of_group, star_trivial, inv_eq_self_of_sq_eq_one hsq g]

/-- Over `ℝ` and any group `G` of exponent two (`∀ g : G, g ^ 2 = 1`), every `N`-agent ensemble
belongs to `equilibriumSet ℝ G N`. -/
theorem equilibriumSet_eq_univ_of_sq_eq_one {G : Type*} [Group G] (N : ℕ)
    (hsq : ∀ g : G, g ^ 2 = 1) :
    equilibriumSet ℝ G N = Set.univ := by
  have _ : IsMulCommutative G := ⟨⟨mul_comm_of_sq_eq_one hsq⟩⟩
  rw [equilibriumSet_eq_commutatorEquilibriumSet]
  refine Set.eq_univ_of_forall fun X ↦ mem_commutatorEquilibriumSet_iff.mpr fun i ↦ ?_
  rw [star_eq_self_of_sq_eq_one hsq, star_eq_self_of_sq_eq_one hsq, mul_comm', sub_self]

private lemma zmod2_sq_eq_one (g : Multiplicative (ZMod 2)) : g ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  change 2 • Multiplicative.toAdd g = 0
  have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  rw [nsmul_eq_mul, Nat.cast_ofNat, htwo, zero_mul]

/-- Every `N`-agent ensemble in `MonoidAlgebra ℝ (Multiplicative (ZMod 2))` is an equilibrium:
`equilibriumSet ℝ (Multiplicative (ZMod 2)) N = Set.univ`. -/
@[simp]
theorem equilibriumSet_zmod2_eq_univ (N : ℕ) :
    equilibriumSet ℝ (Multiplicative (ZMod 2)) N = Set.univ :=
  equilibriumSet_eq_univ_of_sq_eq_one N zmod2_sq_eq_one

/-- On `MonoidAlgebra ℝ (Multiplicative (ZMod 2))`, the cubic aggregation vector field vanishes
identically for every coupling constant `κ` and ensemble `X`. -/
@[simp]
theorem flockVectorField_zmod2_eq_zero {N : ℕ} (κ : ℝ)
    (X : FlockEnsemble ℝ (Multiplicative (ZMod 2)) N) :
    flockVectorField κ X = 0 := by
  have hmem : X ∈ equilibriumSet ℝ (Multiplicative (ZMod 2)) N := by simp
  ext i g
  rw [flockVectorField_apply, mem_equilibriumSet_iff.mp hmem i, smul_zero, PiLp.zero_apply]

/-- Every global solution of the group-ring aggregation system on
`MonoidAlgebra ℝ (Multiplicative (ZMod 2))` has zero time derivative everywhere and is constant. -/
theorem isFlockSolution_zmod2_eq_const {N : ℕ} {κ : ℝ}
    {X : ℝ → FlockEnsemble ℝ (Multiplicative (ZMod 2)) N} (hX : IsFlockSolution κ X) :
    (∀ t : ℝ, HasDerivAt X 0 t) ∧ ∀ t : ℝ, X t = X 0 := by
  have hderiv : ∀ t : ℝ, HasDerivAt X 0 t := fun t ↦ by
    have ht := (isFlockSolution_def κ X).mp hX t
    rwa [flockVectorField_zmod2_eq_zero] at ht
  have hconst_sol : IsFlockSolution κ (fun _ : ℝ ↦ X 0) :=
    (isFlockSolution_def κ _).mpr fun t ↦ by
      rw [flockVectorField_zmod2_eq_zero]
      exact hasDerivAt_const t (X 0)
  have heq : X = fun _ : ℝ ↦ X 0 :=
    (eq_flockSolution_of_isFlockSolution hX).trans
      (eq_flockSolution_of_isFlockSolution hconst_sol).symm
  exact ⟨hderiv, fun t ↦ congrFun heq t⟩

/-- For every `n, N : ℕ`, the equilibrium set on `MonoidAlgebra ℝ (Fin n → Multiplicative (ZMod 2))`
is the entire ensemble space `Set.univ`. -/
@[simp]
theorem equilibriumSet_pi_zmod2_eq_univ (n N : ℕ) :
    equilibriumSet ℝ (Fin n → Multiplicative (ZMod 2)) N = Set.univ :=
  equilibriumSet_eq_univ_of_sq_eq_one N fun g ↦ funext fun i ↦ zmod2_sq_eq_one (g i)

/-- Over `ℂ`, the equilibrium set `equilibriumSet ℂ (Multiplicative (ZMod 2)) 2` is strictly
smaller than `Set.univ`, showing that real-field triviality of the scalar `⋆`-involution is
essential even on `ℤ₂`. -/
theorem equilibriumSet_complex_zmod2_ne_univ :
    equilibriumSet ℂ (Multiplicative (ZMod 2)) 2 ≠ Set.univ := by
  intro huniv
  let X : FlockEnsemble ℂ (Multiplicative (ZMod 2)) 2 :=
    WithLp.toLp 2 ![single 1 (1 : ℂ), single 1 Complex.I]
  have hmem : X ∈ commutatorEquilibriumSet ℂ (Multiplicative (ZMod 2)) 2 := by
    rw [← equilibriumSet_eq_commutatorEquilibriumSet, huniv]
    exact Set.mem_univ X
  have h0 := congrArg (fun z ↦ z.coeff 1) (mem_commutatorEquilibriumSet_iff.mp hmem 0)
  have hX0 : X.ofLp 0 = 1 := one_def.symm
  rw [hX0, star_one, mul_one, one_mul, coeff_sub, Finsupp.sub_apply, coeff_star_of_group,
    inv_one, coeff_flockCentroid] at h0
  simp only [Fin.sum_univ_two, X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, coeff_single, Finsupp.single_eq_same, coeff_zero,
    Finsupp.zero_apply, Complex.real_smul, RCLike.star_def, map_mul, Complex.conj_ofReal,
    map_add, map_one, Complex.conj_I] at h0
  push_cast at h0
  have hI : (((2 : ℂ)⁻¹ * (1 + Complex.I) -
      (2 : ℂ)⁻¹ * (1 + -Complex.I))) = Complex.I := by ring
  exact Complex.I_ne_zero (hI.symm.trans h0)

end ExponentTwo

/-! ### Geometric classification and repaired piece definitions on `ℝ[ℤ₃]` -/

noncomputable section ZMod3Classification

private def zmod3GroupEquiv : Fin 3 ≃ Multiplicative (ZMod 3) where
  toFun i := Multiplicative.ofAdd (i.val : ZMod 3)
  invFun g := ⟨(Multiplicative.toAdd g).val, (Multiplicative.toAdd g).val_lt⟩
  left_inv i := by fin_cases i <;> decide
  right_inv g := by
    apply Multiplicative.toAdd.injective
    change (((Multiplicative.toAdd g).val : ℕ) : ZMod 3) = Multiplicative.toAdd g
    exact ZMod.natCast_zmod_val (Multiplicative.toAdd g)

private lemma sum_zmod3_eq {M : Type*} [AddCommMonoid M] (f : Multiplicative (ZMod 3) → M) :
    ∑ g : Multiplicative (ZMod 3), f g =
      f 1 + f (Multiplicative.ofAdd 1) + f (Multiplicative.ofAdd 2) := by
  rw [← zmod3GroupEquiv.sum_comp, Fin.sum_univ_three]
  rfl

private lemma forall_zmod3 {P : Multiplicative (ZMod 3) → Prop} :
    (∀ g : Multiplicative (ZMod 3), P g) ↔
      P 1 ∧ P (Multiplicative.ofAdd 1) ∧ P (Multiplicative.ofAdd 2) := by
  refine ⟨fun h ↦ ⟨h 1, h _, h _⟩, fun ⟨h0, h1, h2⟩ g ↦ ?_⟩
  have hg : g = Multiplicative.ofAdd (Multiplicative.toAdd g) := rfl
  rw [hg]
  rcases Multiplicative.toAdd g with ⟨v, hv⟩
  interval_cases v
  · exact h0
  · exact h1
  · exact h2

private lemma zmod3_ne_01 : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 1 := by decide
private lemma zmod3_ne_02 : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 2 := by decide
private lemma zmod3_ne_12 :
    Multiplicative.ofAdd (1 : ZMod 3) ≠ Multiplicative.ofAdd 2 := by decide

private lemma coeff_zmod3_lin (a b c : ℝ) :
    (single (1 : Multiplicative (ZMod 3)) a + single (Multiplicative.ofAdd 1) b +
        single (Multiplicative.ofAdd 2) c).coeff 1 = a ∧
      (single (1 : Multiplicative (ZMod 3)) a + single (Multiplicative.ofAdd 1) b +
          single (Multiplicative.ofAdd 2) c).coeff (Multiplicative.ofAdd 1) = b ∧
      (single (1 : Multiplicative (ZMod 3)) a + single (Multiplicative.ofAdd 1) b +
          single (Multiplicative.ofAdd 2) c).coeff (Multiplicative.ofAdd 2) = c := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Finsupp.single_eq_of_ne' zmod3_ne_01, Finsupp.single_eq_of_ne' zmod3_ne_01.symm,
      Finsupp.single_eq_of_ne' zmod3_ne_02, Finsupp.single_eq_of_ne' zmod3_ne_02.symm,
      Finsupp.single_eq_of_ne' zmod3_ne_12, Finsupp.single_eq_of_ne' zmod3_ne_12.symm]

/-- Linear isometric coordinate equivalence `φ : ℝ[ℤ₃] ≃ₗᵢ[ℝ] ℝ³` sending `x` to
`(x_e, x_a, x_{a²})` in `EuclideanSpace ℝ (Fin 3)`. -/
def zmod3CoordEquiv :
    MonoidAlgebra ℝ (Multiplicative (ZMod 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x :=
    WithLp.toLp 2 ![x.coeff 1, x.coeff (Multiplicative.ofAdd 1), x.coeff (Multiplicative.ofAdd 2)]
  invFun v :=
    single 1 (v.ofLp 0) + single (Multiplicative.ofAdd 1) (v.ofLp 1) +
      single (Multiplicative.ofAdd 2) (v.ofLp 2)
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' r x := by
    ext i
    fin_cases i <;> simp
  left_inv x := by
    rw [MonoidAlgebra.ext_iff, Finsupp.ext_iff, forall_zmod3]
    exact coeff_zmod3_lin _ _ _
  right_inv v := by
    ext i
    fin_cases i
    · exact (coeff_zmod3_lin _ _ _).1
    · exact (coeff_zmod3_lin _ _ _).2.1
    · exact (coeff_zmod3_lin _ _ _).2.2
  norm_map' x := by
    have hsq :
        ‖(WithLp.toLp 2
          ![x.coeff 1, x.coeff (Multiplicative.ofAdd 1), x.coeff (Multiplicative.ofAdd 2)] :
          EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq_sum, Fin.sum_univ_three, sum_zmod3_eq]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Definitional formula for `Papers.arxiv_2011_07717.zmod3CoordEquiv`. -/
theorem zmod3CoordEquiv_def (x : MonoidAlgebra ℝ (Multiplicative (ZMod 3))) :
    zmod3CoordEquiv x =
      WithLp.toLp 2
        ![x.coeff 1, x.coeff (Multiplicative.ofAdd 1), x.coeff (Multiplicative.ofAdd 2)] :=
  (rfl)

@[simp, grind =]
theorem zmod3CoordEquiv_apply (x : MonoidAlgebra ℝ (Multiplicative (ZMod 3))) :
    (zmod3CoordEquiv x).ofLp =
      ![x.coeff 1, x.coeff (Multiplicative.ofAdd 1), x.coeff (Multiplicative.ofAdd 2)] :=
  (rfl)

@[simp, grind =]
theorem zmod3CoordEquiv_symm_apply (v : EuclideanSpace ℝ (Fin 3)) :
    zmod3CoordEquiv.symm v =
      single 1 (v.ofLp 0) + single (Multiplicative.ofAdd 1) (v.ofLp 1) +
        single (Multiplicative.ofAdd 2) (v.ofLp 2) :=
  (rfl)

/-- `zmod3CoordEquiv` maps elements of unit Frobenius norm in `ℝ[ℤ₃]` onto the unit sphere
`𝕊² = Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem zmod3CoordEquiv_mem_sphere_iff (x : MonoidAlgebra ℝ (Multiplicative (ZMod 3))) :
    zmod3CoordEquiv x ∈ Metric.sphere 0 1 ↔ ‖x‖ = 1 := by
  rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]

/-- First piece `ℰ₁(ℝ[ℤ₃]) = {X | flockCentroid X = 0}` of the `ℝ[ℤ₃]` equilibrium set. -/
def zmod3Piece1 (N : ℕ) : Set (FlockEnsemble ℝ (Multiplicative (ZMod 3)) N) :=
  {X | flockCentroid X = 0}

/-- Uncorrected second piece `ℰ₂^raw(ℝ[ℤ₃]) = {X | ∃ y ≠ 0, ∀ i, ⟨X i, y⟩ = 0}` from the raw text
display, prior to imposing orthogonality to `∑ g, g` and subtracting `ℰ₁ ∪ ℰ₃`. -/
def zmod3Piece2Raw (N : ℕ) : Set (FlockEnsemble ℝ (Multiplicative (ZMod 3)) N) :=
  {X | ∃ y : MonoidAlgebra ℝ (Multiplicative (ZMod 3)),
    y ≠ 0 ∧ ∀ i : Fin N, inner ℝ (X.ofLp i) y = 0}

/-- Uncorrected third piece `ℰ₃^raw(ℝ[ℤ₃]) = {X | ∃ c : ℝ, flockCentroid X = c • ∑ g, g}` from
the raw text display, including `c = 0`. -/
def zmod3Piece3Raw (N : ℕ) : Set (FlockEnsemble ℝ (Multiplicative (ZMod 3)) N) :=
  {X | ∃ c : ℝ, flockCentroid X = c • ∑ g : Multiplicative (ZMod 3), single g (1 : ℝ)}

/-- Repaired third piece `ℰ₃(ℝ[ℤ₃]) = {X | ∃ c ≠ 0, flockCentroid X = c • ∑ g, g}` matching
Case A (`0 ≠ φ(xᶜ) ∥ (1, 1, 1)`) of the classification proof. -/
def zmod3Piece3 (N : ℕ) : Set (FlockEnsemble ℝ (Multiplicative (ZMod 3)) N) :=
  {X | ∃ c : ℝ, c ≠ 0 ∧ flockCentroid X = c • ∑ g : Multiplicative (ZMod 3), single g (1 : ℝ)}

/-- Repaired second piece `ℰ₂(ℝ[ℤ₃])` of coplanar ensembles orthogonal to a nonzero vector `y`
satisfying `⟨y, ∑ g, g⟩ = 0` outside `zmod3Piece1 N ∪ zmod3Piece3 N`, matching Case B
(`y = (1, 1, 1) × φ(xᶜ) ≠ 0`). -/
def zmod3Piece2 (N : ℕ) : Set (FlockEnsemble ℝ (Multiplicative (ZMod 3)) N) :=
  {X | ∃ y : MonoidAlgebra ℝ (Multiplicative (ZMod 3)),
    y ≠ 0 ∧ inner ℝ y (∑ g : Multiplicative (ZMod 3), single g (1 : ℝ)) = 0 ∧
      ∀ i : Fin N, inner ℝ (X.ofLp i) y = 0} \ (zmod3Piece1 N ∪ zmod3Piece3 N)

/-- Definitional formula for `Papers.arxiv_2011_07717.zmod3Piece1`. -/
theorem zmod3Piece1_def (N : ℕ) :
    zmod3Piece1 N = {X | flockCentroid X = 0} := (rfl)

/-- Definitional formula for `Papers.arxiv_2011_07717.zmod3Piece2Raw`. -/
theorem zmod3Piece2Raw_def (N : ℕ) :
    zmod3Piece2Raw N =
      {X | ∃ y : MonoidAlgebra ℝ (Multiplicative (ZMod 3)),
        y ≠ 0 ∧ ∀ i : Fin N, inner ℝ (X.ofLp i) y = 0} := (rfl)

/-- Definitional formula for `Papers.arxiv_2011_07717.zmod3Piece3Raw`. -/
theorem zmod3Piece3Raw_def (N : ℕ) :
    zmod3Piece3Raw N =
      {X | ∃ c : ℝ, flockCentroid X = c • ∑ g : Multiplicative (ZMod 3), single g (1 : ℝ)} :=
  (rfl)

/-- Definitional formula for `Papers.arxiv_2011_07717.zmod3Piece3`. -/
theorem zmod3Piece3_def (N : ℕ) :
    zmod3Piece3 N =
      {X | ∃ c : ℝ,
        c ≠ 0 ∧ flockCentroid X = c • ∑ g : Multiplicative (ZMod 3), single g (1 : ℝ)} := (rfl)

/-- Definitional formula for `Papers.arxiv_2011_07717.zmod3Piece2`. -/
theorem zmod3Piece2_def (N : ℕ) :
    zmod3Piece2 N =
      {X | ∃ y : MonoidAlgebra ℝ (Multiplicative (ZMod 3)),
        y ≠ 0 ∧ inner ℝ y (∑ g : Multiplicative (ZMod 3), single g (1 : ℝ)) = 0 ∧
          ∀ i : Fin N, inner ℝ (X.ofLp i) y = 0} \ (zmod3Piece1 N ∪ zmod3Piece3 N) := (rfl)

@[simp, grind =]
theorem mem_zmod3Piece1_iff {N : ℕ} {X : FlockEnsemble ℝ (Multiplicative (ZMod 3)) N} :
    X ∈ zmod3Piece1 N ↔ flockCentroid X = 0 := Iff.rfl

@[simp, grind =]
theorem mem_zmod3Piece2Raw_iff {N : ℕ} {X : FlockEnsemble ℝ (Multiplicative (ZMod 3)) N} :
    X ∈ zmod3Piece2Raw N ↔
      ∃ y : MonoidAlgebra ℝ (Multiplicative (ZMod 3)),
        y ≠ 0 ∧ ∀ i : Fin N, inner ℝ (X.ofLp i) y = 0 := Iff.rfl

@[simp, grind =]
theorem mem_zmod3Piece3Raw_iff {N : ℕ} {X : FlockEnsemble ℝ (Multiplicative (ZMod 3)) N} :
    X ∈ zmod3Piece3Raw N ↔
      ∃ c : ℝ, flockCentroid X = c • ∑ g : Multiplicative (ZMod 3), single g (1 : ℝ) := Iff.rfl

@[simp, grind =]
theorem mem_zmod3Piece3_iff {N : ℕ} {X : FlockEnsemble ℝ (Multiplicative (ZMod 3)) N} :
    X ∈ zmod3Piece3 N ↔
      ∃ c : ℝ, c ≠ 0 ∧ flockCentroid X = c • ∑ g : Multiplicative (ZMod 3), single g (1 : ℝ) :=
  Iff.rfl

@[simp, grind =]
theorem mem_zmod3Piece2_iff {N : ℕ} {X : FlockEnsemble ℝ (Multiplicative (ZMod 3)) N} :
    X ∈ zmod3Piece2 N ↔
      (∃ y : MonoidAlgebra ℝ (Multiplicative (ZMod 3)),
        y ≠ 0 ∧ inner ℝ y (∑ g : Multiplicative (ZMod 3), single g (1 : ℝ)) = 0 ∧
          ∀ i : Fin N, inner ℝ (X.ofLp i) y = 0) ∧
        flockCentroid X ≠ 0 ∧
        ¬ ∃ c : ℝ, c ≠ 0 ∧
          flockCentroid X = c • ∑ g : Multiplicative (ZMod 3), single g (1 : ℝ) := by
  simp [zmod3Piece2_def, not_or]

private def zmod3CrossOne (u : MonoidAlgebra ℝ (Multiplicative (ZMod 3))) :
    MonoidAlgebra ℝ (Multiplicative (ZMod 3)) :=
  single 1 (u.coeff (Multiplicative.ofAdd 2) - u.coeff (Multiplicative.ofAdd 1)) +
    single (Multiplicative.ofAdd 1) (u.coeff 1 - u.coeff (Multiplicative.ofAdd 2)) +
    single (Multiplicative.ofAdd 2) (u.coeff (Multiplicative.ofAdd 1) - u.coeff 1)

private lemma coeff_zmod3CrossOne_one (u : MonoidAlgebra ℝ (Multiplicative (ZMod 3))) :
    (zmod3CrossOne u).coeff 1 =
      u.coeff (Multiplicative.ofAdd 2) - u.coeff (Multiplicative.ofAdd 1) :=
  (coeff_zmod3_lin _ _ _).1

private lemma coeff_zmod3CrossOne_one_add (u : MonoidAlgebra ℝ (Multiplicative (ZMod 3))) :
    (zmod3CrossOne u).coeff (Multiplicative.ofAdd 1) =
      u.coeff 1 - u.coeff (Multiplicative.ofAdd 2) :=
  (coeff_zmod3_lin _ _ _).2.1

private lemma coeff_zmod3CrossOne_two_add (u : MonoidAlgebra ℝ (Multiplicative (ZMod 3))) :
    (zmod3CrossOne u).coeff (Multiplicative.ofAdd 2) =
      u.coeff (Multiplicative.ofAdd 1) - u.coeff 1 :=
  (coeff_zmod3_lin _ _ _).2.2

private lemma inner_zmod3_eq (u v : MonoidAlgebra ℝ (Multiplicative (ZMod 3))) :
    inner ℝ u v =
      u.coeff 1 * v.coeff 1 +
        u.coeff (Multiplicative.ofAdd 1) * v.coeff (Multiplicative.ofAdd 1) +
        u.coeff (Multiplicative.ofAdd 2) * v.coeff (Multiplicative.ofAdd 2) := by
  rw [frobenius_inner_eq_sum, sum_zmod3_eq]
  simp

private lemma coeff_zmod3_all_one (g : Multiplicative (ZMod 3)) :
    (∑ h : Multiplicative (ZMod 3), single h (1 : ℝ)).coeff g = 1 := by
  revert g
  rw [forall_zmod3, sum_zmod3_eq]
  exact coeff_zmod3_lin 1 1 1

private lemma mul_star_sub_eq_zero_iff_inner_zmod3CrossOne
    (u v : MonoidAlgebra ℝ (Multiplicative (ZMod 3))) :
    u * star v - v * star u = 0 ↔ inner ℝ v (zmod3CrossOne u) = 0 := by
  have hmul : ∀ (a b : MonoidAlgebra ℝ (Multiplicative (ZMod 3))) (g : Multiplicative (ZMod 3)),
      (a * star b).coeff g =
        a.coeff 1 * b.coeff g⁻¹ +
          a.coeff (Multiplicative.ofAdd 1) * b.coeff (g⁻¹ * Multiplicative.ofAdd 1) +
          a.coeff (Multiplicative.ofAdd 2) * b.coeff (g⁻¹ * Multiplicative.ofAdd 2) := by
    intro a b g
    rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), sum_zmod3_eq]
    simp [mul_inv_rev]
  have hinv0 : (1 : Multiplicative (ZMod 3))⁻¹ = 1 := inv_one
  have hinv1 : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd 2 := by decide
  have hinv2 : (Multiplicative.ofAdd (2 : ZMod 3))⁻¹ = Multiplicative.ofAdd 1 := by decide
  have h21 : Multiplicative.ofAdd (2 : ZMod 3) * Multiplicative.ofAdd 1 = 1 := by decide
  have h22 : Multiplicative.ofAdd (2 : ZMod 3) * Multiplicative.ofAdd 2 =
      Multiplicative.ofAdd 1 := by decide
  have h11 : Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd 1 =
      Multiplicative.ofAdd 2 := by decide
  have h12 : Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd 2 = 1 := by decide
  rw [inner_zmod3_eq, coeff_zmod3CrossOne_one, coeff_zmod3CrossOne_one_add,
    coeff_zmod3CrossOne_two_add]
  constructor
  · intro h
    have h2 := congrArg (fun z ↦ z.coeff (Multiplicative.ofAdd 2)) h
    rw [coeff_sub, Finsupp.sub_apply, coeff_zero, Finsupp.zero_apply, hmul, hmul, hinv2, h11,
      h12] at h2
    linarith
  · intro h
    rw [MonoidAlgebra.ext_iff, Finsupp.ext_iff, forall_zmod3]
    simp only [coeff_sub, Finsupp.sub_apply, coeff_zero, Finsupp.zero_apply, hmul, hinv0, hinv1,
      hinv2, one_mul, h21, h22, h11, h12]
    exact ⟨by ring, by linarith, by linarith⟩

private lemma zmod3CrossOne_eq_zero_iff (u : MonoidAlgebra ℝ (Multiplicative (ZMod 3))) :
    zmod3CrossOne u = 0 ↔
      u = u.coeff 1 • ∑ g : Multiplicative (ZMod 3), single g (1 : ℝ) := by
  constructor
  · intro h
    have h0 := congrArg (fun z ↦ z.coeff 1) h
    have h1 := congrArg (fun z ↦ z.coeff (Multiplicative.ofAdd 1)) h
    rw [coeff_zmod3CrossOne_one, coeff_zero, Finsupp.zero_apply] at h0
    rw [coeff_zmod3CrossOne_one_add, coeff_zero, Finsupp.zero_apply] at h1
    ext g
    obtain ⟨i, rfl⟩ := zmod3GroupEquiv.surjective g
    rw [coeff_smul, Finsupp.smul_apply, coeff_zmod3_all_one, smul_eq_mul, mul_one]
    fin_cases i
    · rfl
    · change u.coeff (Multiplicative.ofAdd 1) = u.coeff 1
      linarith
    · change u.coeff (Multiplicative.ofAdd 2) = u.coeff 1
      linarith
  · intro hu
    have hc1 : u.coeff (Multiplicative.ofAdd 1) = u.coeff 1 := by
      conv_lhs => rw [hu]
      rw [coeff_smul, Finsupp.smul_apply, coeff_zmod3_all_one, smul_eq_mul, mul_one]
    have hc2 : u.coeff (Multiplicative.ofAdd 2) = u.coeff 1 := by
      conv_lhs => rw [hu]
      rw [coeff_smul, Finsupp.smul_apply, coeff_zmod3_all_one, smul_eq_mul, mul_one]
    simp [zmod3CrossOne, hc1, hc2]

/-- Unit-norm `N = 2` counterexample `X = (e, a)` in `MonoidAlgebra ℝ (Multiplicative (ZMod 3))`:
both agents have Frobenius norm `1` and are orthogonal to `y = a² ≠ 0` (so `X ∈ zmod3Piece2Raw 2`),
yet `X ∉ equilibriumSet ℝ (Multiplicative (ZMod 3)) 2`. -/
theorem unit_mem_zmod3Piece2Raw_notMem_equilibriumSet :
    let X : FlockEnsemble ℝ (Multiplicative (ZMod 3)) 2 :=
      WithLp.toLp 2 ![single 1 1, single (Multiplicative.ofAdd 1) 1]
    (∀ i : Fin 2, ‖X.ofLp i‖ = 1) ∧
      X ∈ zmod3Piece2Raw 2 ∧
      X ∉ equilibriumSet ℝ (Multiplicative (ZMod 3)) 2 := by
  dsimp only
  let X : FlockEnsemble ℝ (Multiplicative (ZMod 3)) 2 :=
    WithLp.toLp 2 ![single 1 1, single (Multiplicative.ofAdd 1) 1]
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> simp
  · refine ⟨single (Multiplicative.ofAdd 2) 1, ?_, fun i ↦ ?_⟩
    · intro h
      have hc := congrArg (fun z ↦ z.coeff (Multiplicative.ofAdd 2)) h
      simp at hc
    · fin_cases i <;>
        simp [inner_zmod3_eq, Finsupp.single_eq_of_ne' zmod3_ne_01,
          Finsupp.single_eq_of_ne' zmod3_ne_01.symm, Finsupp.single_eq_of_ne' zmod3_ne_02,
          Finsupp.single_eq_of_ne' zmod3_ne_02.symm, Finsupp.single_eq_of_ne' zmod3_ne_12,
          Finsupp.single_eq_of_ne' zmod3_ne_12.symm]
  · rw [equilibriumSet_eq_commutatorEquilibriumSet, mem_commutatorEquilibriumSet_iff]
    intro h
    have h0 := (mul_star_sub_eq_zero_iff_inner_zmod3CrossOne (flockCentroid X) (X.ofLp 0)).mp (h 0)
    rw [inner_zmod3_eq, coeff_zmod3CrossOne_one, coeff_zmod3CrossOne_one_add,
      coeff_zmod3CrossOne_two_add] at h0
    simp [X, Fin.sum_univ_two, Finsupp.single_eq_of_ne' zmod3_ne_01,
      Finsupp.single_eq_of_ne' zmod3_ne_01.symm, Finsupp.single_eq_of_ne' zmod3_ne_02,
      Finsupp.single_eq_of_ne' zmod3_ne_12] at h0

/-- Compiling disproof of raw set equality for `N = 2`: the uncorrected union
`zmod3Piece1 2 ∪ zmod3Piece2Raw 2 ∪ zmod3Piece3Raw 2` does not equal
`equilibriumSet ℝ (Multiplicative (ZMod 3)) 2`. -/
theorem equilibriumSet_zmod3_ne_raw_union :
    equilibriumSet ℝ (Multiplicative (ZMod 3)) 2 ≠
      zmod3Piece1 2 ∪ zmod3Piece2Raw 2 ∪ zmod3Piece3Raw 2 := by
  intro heq
  obtain ⟨_, hmem2, hnot⟩ := unit_mem_zmod3Piece2Raw_notMem_equilibriumSet
  exact hnot (heq ▸ Or.inl (Or.inr hmem2))

/-- Compiling disproof of pairwise disjointness without excluding `c = 0` and subtracting
`zmod3Piece1 ∪ zmod3Piece3`, witnessed by unit-norm `N = 2` ensembles in `ℝ[ℤ₃]`. -/
theorem not_disjoint_zmod3Piece_without_sdiff :
    (∃ X : FlockEnsemble ℝ (Multiplicative (ZMod 3)) 2,
      (∀ i : Fin 2, ‖X.ofLp i‖ = 1) ∧
        X ∈ {Y : FlockEnsemble ℝ (Multiplicative (ZMod 3)) 2 |
          ∃ y : MonoidAlgebra ℝ (Multiplicative (ZMod 3)),
            y ≠ 0 ∧ inner ℝ y (∑ g : Multiplicative (ZMod 3), single g (1 : ℝ)) = 0 ∧
              ∀ i : Fin 2, inner ℝ (Y.ofLp i) y = 0} ∧
        X ∈ zmod3Piece3Raw 2) ∧
    (∃ X : FlockEnsemble ℝ (Multiplicative (ZMod 3)) 2,
      (∀ i : Fin 2, ‖X.ofLp i‖ = 1) ∧ X ∈ zmod3Piece1 2 ∧ X ∈ zmod3Piece3Raw 2) ∧
    ¬ Disjoint
      {Y : FlockEnsemble ℝ (Multiplicative (ZMod 3)) 2 |
        ∃ y : MonoidAlgebra ℝ (Multiplicative (ZMod 3)),
          y ≠ 0 ∧ inner ℝ y (∑ g : Multiplicative (ZMod 3), single g (1 : ℝ)) = 0 ∧
            ∀ i : Fin 2, inner ℝ (Y.ofLp i) y = 0}
      (zmod3Piece3Raw 2) ∧
    ¬ Disjoint (zmod3Piece1 2) (zmod3Piece3Raw 2) := by
  let S : MonoidAlgebra ℝ (Multiplicative (ZMod 3)) :=
    ∑ g : Multiplicative (ZMod 3), single g (1 : ℝ)
  let u : MonoidAlgebra ℝ (Multiplicative (ZMod 3)) := (1 / √3) • S
  let X₁ : FlockEnsemble ℝ (Multiplicative (ZMod 3)) 2 := WithLp.toLp 2 fun _ ↦ u
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [frobenius_norm_sq_eq_sum, sum_zmod3_eq]
      simp only [u, coeff_smul, Finsupp.smul_apply, S, coeff_zmod3_all_one, smul_eq_mul, mul_one,
        Real.norm_eq_abs, sq_abs, one_div, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]
      norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u])
  have hS : ∀ g : Multiplicative (ZMod 3), S.coeff g = 1 := coeff_zmod3_all_one
  have h01 : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 1 := by decide
  have h02 : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 2 := by decide
  have h12 : Multiplicative.ofAdd (1 : ZMod 3) ≠ Multiplicative.ofAdd 2 := by decide
  have hX₁_mem2 :
      X₁ ∈ {Y : FlockEnsemble ℝ (Multiplicative (ZMod 3)) 2 |
        ∃ y : MonoidAlgebra ℝ (Multiplicative (ZMod 3)),
          y ≠ 0 ∧ inner ℝ y S = 0 ∧ ∀ i : Fin 2, inner ℝ (Y.ofLp i) y = 0} := by
    refine ⟨single 1 1 - single (Multiplicative.ofAdd 1) 1, ?_, ?_, fun i ↦ ?_⟩
    · intro h
      have hc := congrArg (fun z ↦ z.coeff 1) h
      simp [Finsupp.single_eq_of_ne' h01.symm] at hc
    · rw [inner_zmod3_eq]
      simp [hS, Finsupp.single_eq_of_ne' h01, Finsupp.single_eq_of_ne' h01.symm,
        Finsupp.single_eq_of_ne' h02, Finsupp.single_eq_of_ne' h12]
    · rw [inner_zmod3_eq]
      simp [X₁, u, hS, Finsupp.single_eq_of_ne' h01, Finsupp.single_eq_of_ne' h01.symm,
        Finsupp.single_eq_of_ne' h02, Finsupp.single_eq_of_ne' h12]
  have hX₁_mem3 : X₁ ∈ zmod3Piece3Raw 2 := ⟨1 / √3, flockCentroid_const u⟩
  let v : MonoidAlgebra ℝ (Multiplicative (ZMod 3)) :=
    (1 / √2) • (single 1 (1 : ℝ) - single (Multiplicative.ofAdd 1) 1)
  let X₂ : FlockEnsemble ℝ (Multiplicative (ZMod 3)) 2 := WithLp.toLp 2 ![v, -v]
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [frobenius_norm_sq_eq_sum, sum_zmod3_eq]
      simp only [v, coeff_smul, Finsupp.smul_apply, coeff_sub, Finsupp.sub_apply, coeff_single,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne' h01, Finsupp.single_eq_of_ne' h01.symm,
        Finsupp.single_eq_of_ne' h02, Finsupp.single_eq_of_ne' h12, smul_eq_mul, sub_zero,
        zero_sub, mul_one, mul_neg, mul_zero, Real.norm_eq_abs, sq_abs]
      rw [neg_sq, one_div, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
      norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg v])
  have hX₂_unit : ∀ i : Fin 2, ‖X₂.ofLp i‖ = 1 := fun i ↦ by
    fin_cases i <;> simp [X₂, hv_norm]
  have hX₂_cent : flockCentroid X₂ = 0 := by
    rw [flockCentroid_def, Fin.sum_univ_two]
    simp [X₂]
  have hX₂_mem3 : X₂ ∈ zmod3Piece3Raw 2 := ⟨0, by rw [hX₂_cent, zero_smul]⟩
  exact ⟨⟨X₁, fun _ ↦ hu_norm, hX₁_mem2, hX₁_mem3⟩,
    ⟨X₂, hX₂_unit, hX₂_cent, hX₂_mem3⟩,
    Set.not_disjoint_iff.mpr ⟨X₁, hX₁_mem2, hX₁_mem3⟩,
    Set.not_disjoint_iff.mpr ⟨X₂, hX₂_cent, hX₂_mem3⟩⟩

/-- Repaired three-piece disjoint decomposition of `equilibriumSet ℝ (Multiplicative (ZMod 3)) N`
into `zmod3Piece1 N`, `zmod3Piece2 N`, and `zmod3Piece3 N` for every ensemble size `N : ℕ`. -/
theorem equilibriumSet_zmod3_eq_disjoint_union (N : ℕ) :
    equilibriumSet ℝ (Multiplicative (ZMod 3)) N =
        zmod3Piece1 N ∪ zmod3Piece2 N ∪ zmod3Piece3 N ∧
      Disjoint (zmod3Piece1 N) (zmod3Piece2 N) ∧
      Disjoint (zmod3Piece1 N) (zmod3Piece3 N) ∧
      Disjoint (zmod3Piece2 N) (zmod3Piece3 N) := by
  have hdisj12 : Disjoint (zmod3Piece1 N) (zmod3Piece2 N) :=
    Set.disjoint_left.mpr fun X h1 h2 ↦ (mem_zmod3Piece2_iff.mp h2).2.1 h1
  have hdisj23 : Disjoint (zmod3Piece2 N) (zmod3Piece3 N) :=
    Set.disjoint_left.mpr fun X h2 h3 ↦ (mem_zmod3Piece2_iff.mp h2).2.2 h3
  have hdisj13 : Disjoint (zmod3Piece1 N) (zmod3Piece3 N) := by
    refine Set.disjoint_left.mpr fun X h1 ⟨c, hc, hcent⟩ ↦ hc ?_
    have h0 : (flockCentroid X).coeff 1 = 0 := by rw [mem_zmod3Piece1_iff.mp h1]; simp
    rw [hcent, coeff_smul, Finsupp.smul_apply, coeff_zmod3_all_one, smul_eq_mul, mul_one] at h0
    exact h0
  refine ⟨Set.Subset.antisymm ?_ ?_, hdisj12, hdisj13, hdisj23⟩
  · intro X hX
    rw [equilibriumSet_eq_commutatorEquilibriumSet, mem_commutatorEquilibriumSet_iff] at hX
    have horth : ∀ i : Fin N, inner ℝ (X.ofLp i) (zmod3CrossOne (flockCentroid X)) = 0 :=
      fun i ↦ (mul_star_sub_eq_zero_iff_inner_zmod3CrossOne _ _).mp (hX i)
    by_cases hcross : zmod3CrossOne (flockCentroid X) = 0
    · have hpar := (zmod3CrossOne_eq_zero_iff (flockCentroid X)).mp hcross
      by_cases hc0 : (flockCentroid X).coeff 1 = 0
      · left; left
        rw [mem_zmod3Piece1_iff, hpar, hc0, zero_smul]
      · right
        exact ⟨(flockCentroid X).coeff 1, hc0, hpar⟩
    · left; right
      rw [mem_zmod3Piece2_iff]
      refine ⟨⟨zmod3CrossOne (flockCentroid X), hcross, ?_, horth⟩, ?_, ?_⟩
      · rw [inner_zmod3_eq, coeff_zmod3CrossOne_one, coeff_zmod3CrossOne_one_add,
          coeff_zmod3CrossOne_two_add]
        simp only [coeff_zmod3_all_one, mul_one]
        ring
      · intro h0
        exact hcross (by rw [h0]; simp [zmod3CrossOne])
      · rintro ⟨c, -, hc⟩
        refine hcross ((zmod3CrossOne_eq_zero_iff (flockCentroid X)).mpr ?_)
        have hc1 : (flockCentroid X).coeff 1 = c := by
          rw [hc, coeff_smul, Finsupp.smul_apply, coeff_zmod3_all_one, smul_eq_mul, mul_one]
        rwa [hc1]
  · intro X hX
    rw [equilibriumSet_eq_commutatorEquilibriumSet, mem_commutatorEquilibriumSet_iff]
    intro i
    rw [mul_star_sub_eq_zero_iff_inner_zmod3CrossOne]
    rcases hX with (h1 | h2) | ⟨c, -, hc⟩
    · have hw : zmod3CrossOne (flockCentroid X) = 0 := by
        rw [mem_zmod3Piece1_iff.mp h1]; simp [zmod3CrossOne]
      rw [hw, inner_zero_right]
    · obtain ⟨⟨y, hy_ne, hy_sum, hy_orth⟩, -, -⟩ := mem_zmod3Piece2_iff.mp h2
      have hu_orth : inner ℝ (flockCentroid X) y = 0 := by
        rw [flockCentroid_def, inner_smul_left, RCLike.conj_to_real, sum_inner,
          Finset.sum_eq_zero fun k _ ↦ hy_orth k, mul_zero]
      have hvi := hy_orth i
      rw [inner_zmod3_eq] at hy_sum hu_orth hvi ⊢
      simp only [coeff_zmod3_all_one, mul_one] at hy_sum
      rw [coeff_zmod3CrossOne_one, coeff_zmod3CrossOne_one_add, coeff_zmod3CrossOne_two_add]
      have hsq_ne :
          y.coeff 1 ^ 2 + y.coeff (Multiplicative.ofAdd 1) ^ 2 +
            y.coeff (Multiplicative.ofAdd 2) ^ 2 ≠ 0 := by
        have hnorm : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy_ne)
        rwa [frobenius_norm_sq_eq_sum, sum_zmod3_eq, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, sq_abs, sq_abs] at hnorm
      let u0 := (flockCentroid X).coeff 1
      let u1 := (flockCentroid X).coeff (Multiplicative.ofAdd 1)
      let u2 := (flockCentroid X).coeff (Multiplicative.ofAdd 2)
      let v0 := (X.ofLp i).coeff 1
      let v1 := (X.ofLp i).coeff (Multiplicative.ofAdd 1)
      let v2 := (X.ofLp i).coeff (Multiplicative.ofAdd 2)
      let y0 := y.coeff 1
      let y1 := y.coeff (Multiplicative.ofAdd 1)
      let y2 := y.coeff (Multiplicative.ofAdd 2)
      change v0 * (u2 - u1) + v1 * (u0 - u2) + v2 * (u1 - u0) = 0
      have hprod :
          (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) * (v0 * (u2 - u1) + v1 * (u0 - u2) + v2 * (u1 - u0)) = 0 := by
        linear_combination
          ((u2 - u1) * y0 + (u0 - u2) * y1 + (u1 - u0) * y2) * hvi +
            ((v1 * y0 - v0 * y1) + (v2 * y1 - v1 * y2) + (v0 * y2 - v2 * y0)) * hu_orth +
            (-u2 * (v1 * y0 - v0 * y1) - u0 * (v2 * y1 - v1 * y2) -
              u1 * (v0 * y2 - v2 * y0)) * hy_sum
      exact (mul_eq_zero.mp hprod).resolve_left hsq_ne
    · have hw : zmod3CrossOne (flockCentroid X) = 0 := by
        refine (zmod3CrossOne_eq_zero_iff (flockCentroid X)).mpr ?_
        have hc1 : (flockCentroid X).coeff 1 = c := by
          rw [hc, coeff_smul, Finsupp.smul_apply, coeff_zmod3_all_one, smul_eq_mul, mul_one]
        rwa [hc1]
      rw [hw, inner_zero_right]

end ZMod3Classification

/-! ### Elementary shift matrices, skew-shift operators, and general equilibrium decomposition -/

noncomputable section ShiftMatrices

/-- Elementary shift matrix `A^g ∈ ℝ^{G × G}` with entry `1` when `g₁ * g₂⁻¹ = g` and `0`
otherwise. -/
def shiftMatrix {G : Type*} [Group G] (g : G) : Matrix G G ℝ := by
  classical
  exact Matrix.of fun g₁ g₂ ↦ if g₁ * g₂⁻¹ = g then 1 else 0

/-- Explicit `ite` formula for `Papers.arxiv_2011_07717.shiftMatrix` when `[DecidableEq G]` is
available. -/
theorem shiftMatrix_def {G : Type*} [Group G] [DecidableEq G] (g : G) :
    shiftMatrix g = Matrix.of fun g₁ g₂ ↦ if g₁ * g₂⁻¹ = g then 1 else 0 := by
  ext g₁ g₂
  simp only [shiftMatrix, Matrix.of_apply]
  split_ifs <;> rfl

/-- Entry evaluation `shiftMatrix g g₁ g₂ = 1` when `g₁ * g₂⁻¹ = g`. -/
theorem shiftMatrix_apply_of_eq {G : Type*} [Group G] {g g₁ g₂ : G} (h : g₁ * g₂⁻¹ = g) :
    shiftMatrix g g₁ g₂ = 1 := by
  classical
  simp [shiftMatrix, h]

/-- Entry evaluation `shiftMatrix g g₁ g₂ = 0` when `g₁ * g₂⁻¹ ≠ g`. -/
theorem shiftMatrix_apply_of_ne {G : Type*} [Group G] {g g₁ g₂ : G} (h : g₁ * g₂⁻¹ ≠ g) :
    shiftMatrix g g₁ g₂ = 0 := by
  classical
  simp [shiftMatrix, h]

/-- An entry `shiftMatrix g g₁ g₂` equals `1` if and only if `g₁ * g₂⁻¹ = g`. -/
theorem shiftMatrix_apply_eq_one_iff {G : Type*} [Group G] (g g₁ g₂ : G) :
    shiftMatrix g g₁ g₂ = 1 ↔ g₁ * g₂⁻¹ = g := by
  by_cases h : g₁ * g₂⁻¹ = g
  · simp [shiftMatrix_apply_of_eq h, h]
  · simp [shiftMatrix_apply_of_ne h, h]

@[simp]
theorem shiftMatrix_one {G : Type*} [Group G] [DecidableEq G] :
    shiftMatrix (1 : G) = 1 := by
  ext g₁ g₂
  by_cases h : g₁ = g₂
  · subst h
    rw [shiftMatrix_apply_of_eq (mul_inv_cancel g₁), Matrix.one_apply_eq]
  · rw [shiftMatrix_apply_of_ne (mt mul_inv_eq_one.mp h), Matrix.one_apply_ne h]

/-- `shiftMatrix g` equals the identity matrix `1` if and only if `g = 1`. -/
@[simp]
theorem shiftMatrix_eq_one_iff {G : Type*} [Group G] [DecidableEq G] {g : G} :
    shiftMatrix g = 1 ↔ g = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ shiftMatrix_one⟩
  have hg := congrFun (congrFun h g) 1
  rw [shiftMatrix_apply_of_eq (by simp)] at hg
  by_contra hne
  rw [Matrix.one_apply_ne hne] at hg
  exact one_ne_zero hg

/-- Entrywise inversion symmetry `shiftMatrix g g₁ g₂ = shiftMatrix g⁻¹ g₂ g₁`. -/
theorem shiftMatrix_apply_inv {G : Type*} [Group G] (g g₁ g₂ : G) :
    shiftMatrix g g₁ g₂ = shiftMatrix g⁻¹ g₂ g₁ := by
  have heq : g₁ * g₂⁻¹ = g ↔ g₂ * g₁⁻¹ = g⁻¹ := by
    rw [← inv_inj, mul_inv_rev, inv_inv]
  by_cases h : g₁ * g₂⁻¹ = g
  · rw [shiftMatrix_apply_of_eq h, shiftMatrix_apply_of_eq (heq.mp h)]
  · rw [shiftMatrix_apply_of_ne h, shiftMatrix_apply_of_ne (mt heq.mpr h)]

/-- The transpose of `shiftMatrix g` is `shiftMatrix g⁻¹`. -/
@[simp]
theorem transpose_shiftMatrix {G : Type*} [Group G] (g : G) :
    (shiftMatrix g).transpose = shiftMatrix g⁻¹ := by
  ext g₁ g₂
  rw [Matrix.transpose_apply, shiftMatrix_apply_inv]

/-- Over a finite group `G`, `g ↦ shiftMatrix g` is multiplicative:
`shiftMatrix g * shiftMatrix h = shiftMatrix (g * h)`. -/
@[simp]
theorem shiftMatrix_mul {G : Type*} [Group G] [Fintype G] (g h : G) :
    shiftMatrix g * shiftMatrix h = shiftMatrix (g * h) := by
  ext g₁ g₃
  rw [Matrix.mul_apply, Finset.sum_eq_single (g⁻¹ * g₁)]
  · have h1 : g₁ * (g⁻¹ * g₁)⁻¹ = g := by group
    rw [shiftMatrix_apply_of_eq h1, one_mul]
    have h2 : g⁻¹ * g₁ * g₃⁻¹ = h ↔ g₁ * g₃⁻¹ = g * h :=
      ⟨fun hk ↦ by rw [← hk]; group, fun hk ↦ by
        calc
          g⁻¹ * g₁ * g₃⁻¹ = g⁻¹ * (g₁ * g₃⁻¹) := by group
          _ = g⁻¹ * (g * h) := by rw [hk]
          _ = h := by group⟩
    by_cases hk : g₁ * g₃⁻¹ = g * h
    · rw [shiftMatrix_apply_of_eq (h2.mpr hk), shiftMatrix_apply_of_eq hk]
    · rw [shiftMatrix_apply_of_ne (mt h2.mp hk), shiftMatrix_apply_of_ne hk]
  · intro g₂ _ hg₂
    have hne : g₁ * g₂⁻¹ ≠ g := fun heq ↦ hg₂ (by rw [← heq]; group)
    rw [shiftMatrix_apply_of_ne hne, zero_mul]
  · intro habs
    exact False.elim (habs (Finset.mem_univ _))

/-- Distinct group elements yield distinct shift matrices. -/
theorem shiftMatrix_ne_of_ne {G : Type*} [Group G] {g₁ g₂ : G} (h : g₁ ≠ g₂) :
    shiftMatrix g₁ ≠ shiftMatrix g₂ := by
  intro heq
  have h1 := congrFun (congrFun heq g₁) 1
  rw [shiftMatrix_apply_of_eq (by simp), shiftMatrix_apply_of_ne (by simpa using h)] at h1
  exact one_ne_zero h1

/-- Injectivity of `g ↦ shiftMatrix g`. -/
theorem shiftMatrix_injective (G : Type*) [Group G] :
    Function.Injective (shiftMatrix : G → Matrix G G ℝ) :=
  fun _ _ h ↦ by_contra fun hne ↦ shiftMatrix_ne_of_ne hne h

/-- Since `shiftMatrix g` has real entries, its conjugate transpose coincides with its transpose. -/
theorem conjTranspose_shiftMatrix {G : Type*} [Group G] (g : G) :
    (shiftMatrix g).conjTranspose = (shiftMatrix g).transpose :=
  Matrix.conjTranspose_eq_transpose_of_trivial _

/-- Entrywise formula `(shiftMatrix g).conjTranspose g₁ g₂ = shiftMatrix g g₂ g₁` for the real
shift matrix `shiftMatrix g`. -/
theorem conjTranspose_shiftMatrix_apply {G : Type*} [Group G] (g g₁ g₂ : G) :
    (shiftMatrix g).conjTranspose g₁ g₂ = shiftMatrix g g₂ g₁ := by
  simp

private lemma mulVec_shiftMatrix_apply {G : Type*} [Group G] [Fintype G] (g : G) (v : G → ℝ)
    (h : G) :
    Matrix.mulVec (shiftMatrix g) v h = v (g⁻¹ * h) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (g⁻¹ * h)]
  · rw [shiftMatrix_apply_of_eq (by group), one_mul]
  · intro k _ hk
    rw [shiftMatrix_apply_of_ne (fun heq ↦ hk (by rw [← heq]; group)), zero_mul]
  · intro habs
    exact False.elim (habs (Finset.mem_univ _))

private lemma vecMul_shiftMatrix_apply {G : Type*} [Group G] [Fintype G] (g : G) (v : G → ℝ)
    (h : G) :
    Matrix.vecMul v (shiftMatrix g) h = v (g * h) := by
  rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (g * h)]
  · rw [shiftMatrix_apply_of_eq (by group), mul_one]
  · intro k _ hk
    rw [shiftMatrix_apply_of_ne (fun heq ↦ hk (by rw [← heq]; group)), mul_zero]
  · intro habs
    exact False.elim (habs (Finset.mem_univ _))

/-- Column skew-shift linear operator `x ↦ (A^g - A^{g⁻¹}) x` on `MonoidAlgebra ℝ G`. -/
def skewShiftLinearMap {G : Type*} [Group G] [Fintype G] (g : G) :
    MonoidAlgebra ℝ G →ₗ[ℝ] MonoidAlgebra ℝ G :=
  (coeffLinearEquiv (S := ℝ) (M := G) ℝ).symm.toLinearMap.comp
    ((Finsupp.linearEquivFunOnFinite ℝ ℝ G).symm.toLinearMap.comp
      ((Matrix.mulVecLin (shiftMatrix g - shiftMatrix g⁻¹)).comp
        ((Finsupp.linearEquivFunOnFinite ℝ ℝ G).toLinearMap.comp
          (coeffLinearEquiv (S := ℝ) (M := G) ℝ).toLinearMap)))

/-- Row skew-shift linear operator `y ↦ y (A^g - A^{g⁻¹})` on `MonoidAlgebra ℝ G`. -/
def rowSkewShiftLinearMap {G : Type*} [Group G] [Fintype G] (g : G) :
    MonoidAlgebra ℝ G →ₗ[ℝ] MonoidAlgebra ℝ G :=
  (coeffLinearEquiv (S := ℝ) (M := G) ℝ).symm.toLinearMap.comp
    ((Finsupp.linearEquivFunOnFinite ℝ ℝ G).symm.toLinearMap.comp
      ((Matrix.vecMulLinear (shiftMatrix g - shiftMatrix g⁻¹)).comp
        ((Finsupp.linearEquivFunOnFinite ℝ ℝ G).toLinearMap.comp
          (coeffLinearEquiv (S := ℝ) (M := G) ℝ).toLinearMap)))

/-- Coefficient vector identity `(skewShiftLinearMap g x).coeff = (A^g - A^{g⁻¹}) *ᵥ x.coeff`. -/
theorem coeff_skewShiftLinearMap_eq_mulVec {G : Type*} [Group G] [Fintype G] (g : G)
    (x : MonoidAlgebra ℝ G) :
    ⇑(skewShiftLinearMap g x).coeff =
      Matrix.mulVec (shiftMatrix g - shiftMatrix g⁻¹) x.coeff :=
  (rfl)

/-- Coefficient vector identity `(rowSkewShiftLinearMap g y).coeff = y.coeff ᵥ* (A^g - A^{g⁻¹})`. -/
theorem coeff_rowSkewShiftLinearMap_eq_vecMul {G : Type*} [Group G] [Fintype G] (g : G)
    (y : MonoidAlgebra ℝ G) :
    ⇑(rowSkewShiftLinearMap g y).coeff =
      Matrix.vecMul y.coeff (shiftMatrix g - shiftMatrix g⁻¹) :=
  (rfl)

@[simp, grind =]
theorem coeff_skewShiftLinearMap {G : Type*} [Group G] [Fintype G] (g : G)
    (x : MonoidAlgebra ℝ G) (h : G) :
    (skewShiftLinearMap g x).coeff h = x.coeff (g⁻¹ * h) - x.coeff (g * h) := by
  rw [congrFun (coeff_skewShiftLinearMap_eq_mulVec g x) h, Matrix.sub_mulVec, Pi.sub_apply,
    mulVec_shiftMatrix_apply, mulVec_shiftMatrix_apply, inv_inv]

@[simp, grind =]
theorem coeff_rowSkewShiftLinearMap {G : Type*} [Group G] [Fintype G] (g : G)
    (y : MonoidAlgebra ℝ G) (h : G) :
    (rowSkewShiftLinearMap g y).coeff h = y.coeff (g * h) - y.coeff (g⁻¹ * h) := by
  rw [congrFun (coeff_rowSkewShiftLinearMap_eq_vecMul g y) h, Matrix.vecMul_sub, Pi.sub_apply,
    vecMul_shiftMatrix_apply, vecMul_shiftMatrix_apply]

/-- Skew-symmetry `rowSkewShiftLinearMap g = -skewShiftLinearMap g`. -/
theorem rowSkewShiftLinearMap_eq_neg {G : Type*} [Group G] [Fintype G] (g : G) :
    rowSkewShiftLinearMap g = -skewShiftLinearMap g := by
  ext x h
  simp [sub_eq_neg_add, add_comm]

/-- Null space `Null(A^g - A^{g⁻¹}) = ker (skewShiftLinearMap g)` in `MonoidAlgebra ℝ G`. -/
def skewShiftNullSpace {G : Type*} [Group G] [Fintype G] (g : G) :
    Submodule ℝ (MonoidAlgebra ℝ G) :=
  LinearMap.ker (skewShiftLinearMap g)

/-- Definitional formula for `Papers.arxiv_2011_07717.skewShiftNullSpace`. -/
theorem skewShiftNullSpace_def {G : Type*} [Group G] [Fintype G] (g : G) :
    skewShiftNullSpace g = LinearMap.ker (skewShiftLinearMap g) :=
  (rfl)

@[simp, grind =]
theorem mem_skewShiftNullSpace_iff {G : Type*} [Group G] [Fintype G] {g : G}
    {x : MonoidAlgebra ℝ G} :
    x ∈ skewShiftNullSpace g ↔ ∀ h : G, x.coeff (g ^ 2 * h) = x.coeff h := by
  rw [skewShiftNullSpace_def, LinearMap.mem_ker, MonoidAlgebra.ext_iff, Finsupp.ext_iff]
  simp only [coeff_skewShiftLinearMap, coeff_zero, Finsupp.zero_apply, sub_eq_zero]
  refine ⟨fun hx h ↦ ?_, fun hx k ↦ ?_⟩
  · have h1 := hx (g * h)
    have hmul1 : g⁻¹ * (g * h) = h := by group
    have hmul2 : g * (g * h) = g ^ 2 * h := by rw [← mul_assoc, ← sq]
    rw [hmul1, hmul2] at h1
    exact h1.symm
  · have h1 := hx (g⁻¹ * k)
    have hmul : g ^ 2 * (g⁻¹ * k) = g * k := by group
    rw [hmul] at h1
    exact h1.symm

/-- Column-vector characterization `x ∈ skewShiftNullSpace g ↔ (A^g - A^{g⁻¹}) *ᵥ x.coeff = 0`. -/
theorem mem_skewShiftNullSpace_iff_mulVec {G : Type*} [Group G] [Fintype G] {g : G}
    {x : MonoidAlgebra ℝ G} :
    x ∈ skewShiftNullSpace g ↔
      Matrix.mulVec (shiftMatrix g - shiftMatrix g⁻¹) x.coeff = 0 := by
  rw [skewShiftNullSpace_def, LinearMap.mem_ker, ← coeff_skewShiftLinearMap_eq_mulVec,
    MonoidAlgebra.ext_iff, Finsupp.ext_iff, funext_iff]
  rfl

/-- Row-operator characterization `x ∈ skewShiftNullSpace g ↔ rowSkewShiftLinearMap g x = 0`. -/
theorem mem_skewShiftNullSpace_iff_rowSkewShift {G : Type*} [Group G] [Fintype G] {g : G}
    {x : MonoidAlgebra ℝ G} :
    x ∈ skewShiftNullSpace g ↔ rowSkewShiftLinearMap g x = 0 := by
  rw [rowSkewShiftLinearMap_eq_neg, LinearMap.neg_apply, neg_eq_zero, skewShiftNullSpace_def,
    LinearMap.mem_ker]

/-- Row-vector characterization `x ∈ skewShiftNullSpace g ↔ x.coeff ᵥ* (A^g - A^{g⁻¹}) = 0`. -/
theorem mem_skewShiftNullSpace_iff_vecMul {G : Type*} [Group G] [Fintype G] {g : G}
    {x : MonoidAlgebra ℝ G} :
    x ∈ skewShiftNullSpace g ↔
      Matrix.vecMul x.coeff (shiftMatrix g - shiftMatrix g⁻¹) = 0 := by
  rw [mem_skewShiftNullSpace_iff_rowSkewShift, ← coeff_rowSkewShiftLinearMap_eq_vecMul,
    MonoidAlgebra.ext_iff, Finsupp.ext_iff, funext_iff]
  rfl

@[simp]
theorem skewShiftNullSpace_one {G : Type*} [Group G] [Fintype G] :
    skewShiftNullSpace (1 : G) = ⊤ := by
  ext x
  simp

/-- Quadratic shift-matrix representation `(u * star v).coeff g = (u.coeff ᵥ* shiftMatrix g) ⬝ᵥ
v.coeff` over `ℝ`. -/
theorem coeff_mul_star_eq_dotProduct_shiftMatrix {G : Type*} [Group G] [Fintype G]
    (u v : MonoidAlgebra ℝ G) (g : G) :
    (u * star v).coeff g = dotProduct (Matrix.vecMul u.coeff (shiftMatrix g)) v.coeff := by
  rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), dotProduct]
  simp only [coeff_star_of_group, star_trivial, vecMul_shiftMatrix_apply]
  let e : G ≃ G := ⟨fun g₁ ↦ g⁻¹ * g₁, fun g₂ ↦ g * g₂, fun _ ↦ by group, fun _ ↦ by group⟩
  refine Fintype.sum_equiv e _ _ fun g₁ ↦ ?_
  dsimp [e]
  have h1 : g * (g⁻¹ * g₁) = g₁ := by group
  have h2 : (g₁⁻¹ * g)⁻¹ = g⁻¹ * g₁ := by group
  rw [h1, h2]

/-- Compatibility between the skew-shift matrix bilinear form and the Frobenius inner product:
`(u.coeff ᵥ* (A^g - A^{g⁻¹})) ⬝ᵥ v.coeff = inner ℝ (rowSkewShiftLinearMap g u) v`. -/
theorem dotProduct_vecMul_skewShift_eq_inner {G : Type*} [Group G] [Fintype G]
    (u v : MonoidAlgebra ℝ G) (g : G) :
    dotProduct (Matrix.vecMul u.coeff (shiftMatrix g - shiftMatrix g⁻¹)) v.coeff =
      inner ℝ (rowSkewShiftLinearMap g u) v := by
  rw [← coeff_rowSkewShiftLinearMap_eq_vecMul, frobenius_inner_eq_sum, dotProduct]
  simp

/-! ### Disjoint branch decomposition of `ℰ(ℝ[G])` -/

/-- Zero-centroid equilibrium piece `ℰ₀(ℝ[G]) = {Y | flockCentroid Y = 0}`. -/
def equilibriumSetZero (G : Type*) [Group G] (N : ℕ) : Set (FlockEnsemble ℝ G N) :=
  {Y | flockCentroid Y = 0}

/-- Group-element slice `ℰ^g(ℝ[G]) = {Y | ∀ i, (yᶜ ᵥ* A^g) ⬝ᵥ yⁱ = (yⁱ ᵥ* A^g) ⬝ᵥ yᶜ}`. -/
def equilibriumSetSlice {G : Type*} [Group G] [Fintype G] (g : G) (N : ℕ) :
    Set (FlockEnsemble ℝ G N) :=
  {Y | ∀ i : Fin N,
    dotProduct (Matrix.vecMul (flockCentroid Y).coeff (shiftMatrix g)) (Y.ofLp i).coeff =
      dotProduct (Matrix.vecMul (Y.ofLp i).coeff (shiftMatrix g)) (flockCentroid Y).coeff}

/-- First branch piece `ℰ₁^g(ℝ[G]) = {Y | yᶜ (A^g - A^{g⁻¹}) = 0} \ ℰ₀(ℝ[G])`. -/
def equilibriumSetOne {G : Type*} [Group G] [Fintype G] (g : G) (N : ℕ) :
    Set (FlockEnsemble ℝ G N) :=
  {Y | Matrix.vecMul (flockCentroid Y).coeff (shiftMatrix g - shiftMatrix g⁻¹) = 0} \
    equilibriumSetZero G N

/-- Second branch piece
`ℰ₂^g(ℝ[G]) = {Y | ∀ i, yᶜ (A^g - A^{g⁻¹}) (yⁱ)ᵀ = 0} \ (ℰ₀(ℝ[G]) ∪ ℰ₁^g(ℝ[G]))`. -/
def equilibriumSetTwo {G : Type*} [Group G] [Fintype G] (g : G) (N : ℕ) :
    Set (FlockEnsemble ℝ G N) :=
  {Y | ∀ i : Fin N,
    dotProduct (Matrix.vecMul (flockCentroid Y).coeff (shiftMatrix g - shiftMatrix g⁻¹))
      (Y.ofLp i).coeff = 0} \
    (equilibriumSetZero G N ∪ equilibriumSetOne g N)

/-- Branch index set `ℐ = {a ∈ ℂ[G] : ∀ g ∈ G, a_g = 1 ∨ a_g = 2}`. -/
def equilibriumBranchIndex (G : Type*) : Set (MonoidAlgebra ℂ G) :=
  {a | ∀ g : G, a.coeff g = 1 ∨ a.coeff g = 2}

/-- Indexed branch factor `ℰ^g_{a_g}(ℝ[G])`, selecting `equilibriumSetOne g N` when `a.coeff g = 1`
and `equilibriumSetTwo g N` otherwise. -/
def equilibriumBranchPiece {G : Type*} [Group G] [Fintype G] (g : G) (N : ℕ)
    (a : MonoidAlgebra ℂ G) : Set (FlockEnsemble ℝ G N) := by
  classical
  exact if a.coeff g = 1 then equilibriumSetOne g N else equilibriumSetTwo g N

/-- Definitional formula for `Papers.arxiv_2011_07717.equilibriumSetZero`. -/
theorem equilibriumSetZero_def (G : Type*) [Group G] (N : ℕ) :
    equilibriumSetZero G N = {Y | flockCentroid Y = 0} := (rfl)

/-- Definitional formula for `Papers.arxiv_2011_07717.equilibriumSetSlice`. -/
theorem equilibriumSetSlice_def {G : Type*} [Group G] [Fintype G] (g : G) (N : ℕ) :
    equilibriumSetSlice g N =
      {Y | ∀ i : Fin N,
        dotProduct (Matrix.vecMul (flockCentroid Y).coeff (shiftMatrix g)) (Y.ofLp i).coeff =
          dotProduct (Matrix.vecMul (Y.ofLp i).coeff (shiftMatrix g)) (flockCentroid Y).coeff} :=
  (rfl)

/-- Definitional formula for `Papers.arxiv_2011_07717.equilibriumSetOne`. -/
theorem equilibriumSetOne_def {G : Type*} [Group G] [Fintype G] (g : G) (N : ℕ) :
    equilibriumSetOne g N =
      {Y | Matrix.vecMul (flockCentroid Y).coeff (shiftMatrix g - shiftMatrix g⁻¹) = 0} \
        equilibriumSetZero G N := (rfl)

/-- Definitional formula for `Papers.arxiv_2011_07717.equilibriumSetTwo`. -/
theorem equilibriumSetTwo_def {G : Type*} [Group G] [Fintype G] (g : G) (N : ℕ) :
    equilibriumSetTwo g N =
      {Y | ∀ i : Fin N,
        dotProduct (Matrix.vecMul (flockCentroid Y).coeff (shiftMatrix g - shiftMatrix g⁻¹))
          (Y.ofLp i).coeff = 0} \
        (equilibriumSetZero G N ∪ equilibriumSetOne g N) := (rfl)

/-- Definitional formula for `Papers.arxiv_2011_07717.equilibriumBranchIndex`. -/
theorem equilibriumBranchIndex_def (G : Type*) :
    equilibriumBranchIndex G = {a | ∀ g : G, a.coeff g = 1 ∨ a.coeff g = 2} := (rfl)

@[simp, grind =]
theorem mem_equilibriumSetZero_iff {G : Type*} [Group G] {N : ℕ} {Y : FlockEnsemble ℝ G N} :
    Y ∈ equilibriumSetZero G N ↔ flockCentroid Y = 0 := Iff.rfl

@[simp, grind =]
theorem mem_equilibriumSetSlice_iff {G : Type*} [Group G] [Fintype G] {g : G} {N : ℕ}
    {Y : FlockEnsemble ℝ G N} :
    Y ∈ equilibriumSetSlice g N ↔
      ∀ i : Fin N,
        dotProduct (Matrix.vecMul (flockCentroid Y).coeff (shiftMatrix g)) (Y.ofLp i).coeff =
          dotProduct (Matrix.vecMul (Y.ofLp i).coeff (shiftMatrix g)) (flockCentroid Y).coeff :=
  Iff.rfl

/-- Null-space reformulation `ℰ₁^g(ℝ[G]) = {Y | flockCentroid Y ∈ Null(A^g - A^{g⁻¹}) \ {0}}`. -/
theorem equilibriumSetOne_eq_skewShiftNullSpace {G : Type*} [Group G] [Fintype G] (g : G)
    (N : ℕ) :
    equilibriumSetOne g N =
      {Y | flockCentroid Y ∈ (skewShiftNullSpace g : Set (MonoidAlgebra ℝ G)) \ {0}} := by
  ext Y
  simp only [equilibriumSetOne_def, Set.mem_sdiff, Set.mem_ofPred_eq, mem_equilibriumSetZero_iff,
    Set.mem_singleton_iff, SetLike.mem_coe, mem_skewShiftNullSpace_iff_vecMul]

@[simp, grind =]
theorem mem_equilibriumSetOne_iff {G : Type*} [Group G] [Fintype G] {g : G} {N : ℕ}
    {Y : FlockEnsemble ℝ G N} :
    Y ∈ equilibriumSetOne g N ↔
      Matrix.vecMul (flockCentroid Y).coeff (shiftMatrix g - shiftMatrix g⁻¹) = 0 ∧
        flockCentroid Y ≠ 0 := Iff.rfl

@[simp, grind =]
theorem mem_equilibriumSetTwo_iff {G : Type*} [Group G] [Fintype G] {g : G} {N : ℕ}
    {Y : FlockEnsemble ℝ G N} :
    Y ∈ equilibriumSetTwo g N ↔
      (∀ i : Fin N,
        dotProduct (Matrix.vecMul (flockCentroid Y).coeff (shiftMatrix g - shiftMatrix g⁻¹))
          (Y.ofLp i).coeff = 0) ∧
        flockCentroid Y ≠ 0 ∧
        Matrix.vecMul (flockCentroid Y).coeff (shiftMatrix g - shiftMatrix g⁻¹) ≠ 0 := by
  rw [equilibriumSetTwo_def, Set.mem_sdiff, Set.mem_union, mem_equilibriumSetZero_iff,
    mem_equilibriumSetOne_iff]
  tauto

@[simp, grind =]
theorem mem_equilibriumBranchIndex_iff {G : Type*} {a : MonoidAlgebra ℂ G} :
    a ∈ equilibriumBranchIndex G ↔ ∀ g : G, a.coeff g = 1 ∨ a.coeff g = 2 := Iff.rfl

/-- Branch selection `equilibriumBranchPiece g N a = equilibriumSetOne g N` when `a.coeff g = 1`. -/
theorem equilibriumBranchPiece_of_eq_one {G : Type*} [Group G] [Fintype G] {g : G} {N : ℕ}
    {a : MonoidAlgebra ℂ G} (ha : a.coeff g = 1) :
    equilibriumBranchPiece g N a = equilibriumSetOne g N := by
  classical
  simp [equilibriumBranchPiece, ha]

/-- Branch selection `equilibriumBranchPiece g N a = equilibriumSetTwo g N` when `a.coeff g ≠ 1`. -/
theorem equilibriumBranchPiece_of_ne_one {G : Type*} [Group G] [Fintype G] {g : G} {N : ℕ}
    {a : MonoidAlgebra ℂ G} (ha : a.coeff g ≠ 1) :
    equilibriumBranchPiece g N a = equilibriumSetTwo g N := by
  classical
  simp [equilibriumBranchPiece, ha]

/-- Intersection representation `ℰ(ℝ[G]) = ⋂ g : G, ℰ^g(ℝ[G])` over a finite group `G`. -/
theorem equilibriumSet_real_eq_iInter {G : Type*} [Group G] [Fintype G] (N : ℕ) :
    equilibriumSet ℝ G N = ⋂ g : G, equilibriumSetSlice g N := by
  ext Y
  rw [equilibriumSet_eq_commutatorEquilibriumSet, mem_commutatorEquilibriumSet_iff, Set.mem_iInter]
  simp_rw [mem_equilibriumSetSlice_iff, ← coeff_mul_star_eq_dotProduct_shiftMatrix,
    MonoidAlgebra.ext_iff, Finsupp.ext_iff, coeff_sub, Finsupp.sub_apply, coeff_zero,
    Finsupp.zero_apply, sub_eq_zero]
  exact forall_comm

/-- Skew-shift quadratic-form characterization of `equilibriumSetSlice g N`:
`ℰ^g(ℝ[G]) = {Y | ∀ i, yᶜ (A^g - A^{g⁻¹}) (yⁱ)ᵀ = 0}`. -/
theorem equilibriumSetSlice_eq_skewShift {G : Type*} [Group G] [Fintype G] (g : G) (N : ℕ) :
    equilibriumSetSlice g N =
      {Y | ∀ i : Fin N,
        dotProduct (Matrix.vecMul (flockCentroid Y).coeff (shiftMatrix g - shiftMatrix g⁻¹))
          (Y.ofLp i).coeff = 0} := by
  ext Y
  rw [mem_equilibriumSetSlice_iff]
  refine forall_congr' fun i ↦ ?_
  have hswap :
      dotProduct (Matrix.vecMul (Y.ofLp i).coeff (shiftMatrix g)) (flockCentroid Y).coeff =
        dotProduct (Matrix.vecMul (flockCentroid Y).coeff (shiftMatrix g⁻¹)) (Y.ofLp i).coeff := by
    simp only [dotProduct, vecMul_shiftMatrix_apply]
    let e : G ≃ G := ⟨fun h ↦ g * h, fun k ↦ g⁻¹ * k, fun _ ↦ by group, fun _ ↦ by group⟩
    refine Fintype.sum_equiv e _ _ fun h ↦ ?_
    dsimp [e]
    rw [inv_mul_cancel_left, mul_comm]
  rw [hswap, ← sub_eq_zero, ← sub_dotProduct, ← Matrix.vecMul_sub]

/-- Each slice `equilibriumSetSlice g N` decomposes into the pairwise disjoint union of
`equilibriumSetZero G N`, `equilibriumSetOne g N`, and `equilibriumSetTwo g N`. -/
theorem equilibriumSetSlice_eq_union {G : Type*} [Group G] [Fintype G] (g : G) (N : ℕ) :
    equilibriumSetSlice g N =
        equilibriumSetZero G N ∪ equilibriumSetOne g N ∪ equilibriumSetTwo g N ∧
      Disjoint (equilibriumSetZero G N) (equilibriumSetOne g N) ∧
      Disjoint (equilibriumSetZero G N) (equilibriumSetTwo g N) ∧
      Disjoint (equilibriumSetOne g N) (equilibriumSetTwo g N) := by
  refine ⟨?_,
    Set.disjoint_left.mpr fun Y h0 h1 ↦ h1.2 h0,
    Set.disjoint_left.mpr fun Y h0 h2 ↦ (mem_equilibriumSetTwo_iff.mp h2).2.1 h0,
    Set.disjoint_left.mpr fun Y h1 h2 ↦ (mem_equilibriumSetTwo_iff.mp h2).2.2 h1.1⟩
  rw [equilibriumSetSlice_eq_skewShift]
  ext Y
  simp only [Set.mem_ofPred_eq, Set.mem_union, mem_equilibriumSetZero_iff,
    mem_equilibriumSetOne_iff, mem_equilibriumSetTwo_iff]
  constructor
  · intro h
    by_cases h0 : flockCentroid Y = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : Matrix.vecMul (flockCentroid Y).coeff (shiftMatrix g - shiftMatrix g⁻¹) = 0
      · exact Or.inl (Or.inr ⟨h1, h0⟩)
      · exact Or.inr ⟨h, h0, h1⟩
  · rintro ((h0 | ⟨h1, -⟩) | ⟨h, -, -⟩)
    · intro i
      rw [h0]
      change dotProduct (Matrix.vecMul 0 (shiftMatrix g - shiftMatrix g⁻¹)) (Y.ofLp i).coeff = 0
      rw [Matrix.zero_vecMul, zero_dotProduct]
    · intro i
      rw [h1, zero_dotProduct]
    · exact h

/-- Global disjoint branch decomposition of the real group-ring equilibrium set `ℰ(ℝ[G])` over any
finite group `G`:
`ℰ(ℝ[G]) = ℰ₀(ℝ[G]) ⊔ ⨆_{a ∈ ℐ} ⋂_{g ∈ G} ℰ^g_{a_g}(ℝ[G])`. -/
theorem equilibriumSet_real_eq_disjoint_union {G : Type*} [Group G] [Fintype G] (N : ℕ) :
    equilibriumSet ℝ G N =
        equilibriumSetZero G N ∪
          ⋃ a ∈ equilibriumBranchIndex G, ⋂ g : G, equilibriumBranchPiece g N a ∧
      Disjoint (equilibriumSetZero G N)
        (⋃ a ∈ equilibriumBranchIndex G, ⋂ g : G, equilibriumBranchPiece g N a) ∧
      (equilibriumBranchIndex G).PairwiseDisjoint
        fun a ↦ ⋂ g : G, equilibriumBranchPiece g N a := by
  have hslice := fun g : G ↦ equilibriumSetSlice_eq_union (G := G) g N
  have hpiece_sub : ∀ (a : MonoidAlgebra ℂ G) (g : G),
      equilibriumBranchPiece g N a ⊆ equilibriumSetSlice g N := fun a g Y hY ↦ by
    rw [(hslice g).1]
    by_cases ha : a.coeff g = 1
    · rw [equilibriumBranchPiece_of_eq_one ha] at hY
      exact Or.inl (Or.inr hY)
    · rw [equilibriumBranchPiece_of_ne_one ha] at hY
      exact Or.inr hY
  have hpiece_not_zero : ∀ (a : MonoidAlgebra ℂ G) (g : G) {Y : FlockEnsemble ℝ G N},
      Y ∈ equilibriumBranchPiece g N a → Y ∉ equilibriumSetZero G N := fun a g {Y} hY h0 ↦ by
    by_cases ha : a.coeff g = 1
    · rw [equilibriumBranchPiece_of_eq_one ha] at hY
      exact hY.2 h0
    · rw [equilibriumBranchPiece_of_ne_one ha] at hY
      exact (mem_equilibriumSetTwo_iff.mp hY).2.1 h0
  refine ⟨Set.Subset.antisymm ?_ ?_, ?_, ?_⟩
  · intro Y hY
    rw [equilibriumSet_real_eq_iInter, Set.mem_iInter] at hY
    by_cases h0 : Y ∈ equilibriumSetZero G N
    · exact Or.inl h0
    · right
      classical
      let a : MonoidAlgebra ℂ G :=
        ofCoeff (Finsupp.equivFunOnFinite.symm fun g ↦
          if Y ∈ equilibriumSetOne g N then (1 : ℂ) else 2)
      have ha_coeff : ∀ g : G,
          a.coeff g = if Y ∈ equilibriumSetOne g N then (1 : ℂ) else 2 := fun g ↦ rfl
      have ha_mem : a ∈ equilibriumBranchIndex G := fun g ↦ by
        rw [ha_coeff g]
        split_ifs with h1
        · exact Or.inl rfl
        · exact Or.inr rfl
      refine Set.mem_iUnion₂.mpr ⟨a, ha_mem, Set.mem_iInter.mpr fun g ↦ ?_⟩
      by_cases h1 : Y ∈ equilibriumSetOne g N
      · have hag : a.coeff g = 1 := by simp [ha_coeff, h1]
        rwa [equilibriumBranchPiece_of_eq_one hag]
      · have hag : a.coeff g ≠ 1 := by
          have h2 : a.coeff g = 2 := by simp [ha_coeff, h1]
          rw [h2]
          norm_num
        rw [equilibriumBranchPiece_of_ne_one hag]
        have hg := hY g
        rw [(hslice g).1] at hg
        rcases hg with (hz | ho) | ht
        · exact False.elim (h0 hz)
        · exact False.elim (h1 ho)
        · exact ht
  · intro Y hY
    rw [equilibriumSet_real_eq_iInter, Set.mem_iInter]
    rcases hY with h0 | hbranch
    · intro g
      rw [(hslice g).1]
      exact Or.inl (Or.inl h0)
    · obtain ⟨a, -, haY⟩ := Set.mem_iUnion₂.mp hbranch
      exact fun g ↦ hpiece_sub a g (Set.mem_iInter.mp haY g)
  · refine Set.disjoint_left.mpr fun Y h0 hbranch ↦ ?_
    obtain ⟨a, -, haY⟩ := Set.mem_iUnion₂.mp hbranch
    exact hpiece_not_zero a 1 (Set.mem_iInter.mp haY 1) h0
  · intro a₁ ha₁ a₂ ha₂ hne
    refine Set.disjoint_left.mpr fun Y hY₁ hY₂ ↦ ?_
    have hex : ∃ g : G, a₁.coeff g ≠ a₂.coeff g := by
      by_contra hall
      push Not at hall
      exact hne (MonoidAlgebra.ext (Finsupp.ext hall))
    obtain ⟨g, hg⟩ := hex
    have h₁ := Set.mem_iInter.mp hY₁ g
    have h₂ := Set.mem_iInter.mp hY₂ g
    rcases ha₁ g with ha₁1 | ha₁2 <;> rcases ha₂ g with ha₂1 | ha₂2
    · exact hg (ha₁1.trans ha₂1.symm)
    · rw [equilibriumBranchPiece_of_eq_one ha₁1] at h₁
      rw [equilibriumBranchPiece_of_ne_one (by rw [ha₂2]; norm_num)] at h₂
      exact Set.disjoint_left.mp (hslice g).2.2.2 h₁ h₂
    · rw [equilibriumBranchPiece_of_ne_one (by rw [ha₁2]; norm_num)] at h₁
      rw [equilibriumBranchPiece_of_eq_one ha₂1] at h₂
      exact Set.disjoint_left.mp (hslice g).2.2.2 h₂ h₁
    · exact hg (ha₁2.trans ha₂2.symm)

/-! ### Structure and Lagrange nullity of `Null(A^g - A^{g⁻¹})` -/

/-- Cyclic subgroup `H(g) = ⟨g²⟩ = Subgroup.zpowers (g ^ 2)` generated by `g ^ 2`. -/
def sqSubgroup {G : Type*} [Group G] (g : G) : Subgroup G :=
  Subgroup.zpowers (g ^ 2)

/-- Definitional formula for `Papers.arxiv_2011_07717.sqSubgroup`. -/
theorem sqSubgroup_def {G : Type*} [Group G] (g : G) :
    sqSubgroup g = Subgroup.zpowers (g ^ 2) := (rfl)

/-- Classical membership decidability for `Papers.arxiv_2011_07717.sqSubgroup g`. -/
instance instDecidableMemSqSubgroup {G : Type*} [Group G] (g : G) :
    DecidablePred (· ∈ sqSubgroup g) :=
  Classical.decPred _

@[simp, grind =]
theorem mem_sqSubgroup_iff {G : Type*} [Group G] {g h : G} :
    h ∈ sqSubgroup g ↔ ∃ k : ℤ, (g ^ 2) ^ k = h :=
  Subgroup.mem_zpowers_iff

/-- Over a finite group `G`, the cardinality of `sqSubgroup g` equals `orderOf (g ^ 2)`. -/
@[simp]
theorem card_sqSubgroup {G : Type*} [Group G] [Fintype G] (g : G) :
    Fintype.card (sqSubgroup g) = orderOf (g ^ 2) := by
  rw [← Fintype.card_zpowers (x := g ^ 2)]
  exact Fintype.card_congr (Equiv.refl _)

/-- Equivalence between equality of right cosets `(sqSubgroup g : Set G) * {g₁} =
(sqSubgroup g : Set G) * {g₂}` and `QuotientGroup.rightRel (sqSubgroup g) g₁ g₂`. -/
theorem rightCoset_sqSubgroup_eq_iff {G : Type*} [Group G] (g g₁ g₂ : G) :
    (sqSubgroup g : Set G) * {g₁} = (sqSubgroup g : Set G) * {g₂} ↔
      QuotientGroup.rightRel (sqSubgroup g) g₁ g₂ := by
  rw [QuotientGroup.rightRel_apply]
  constructor
  · intro heq
    have hmem : g₁ ∈ (sqSubgroup g : Set G) * {g₂} := by
      rw [← heq]
      exact ⟨1, (sqSubgroup g).one_mem, g₁, rfl, one_mul g₁⟩
    rcases Set.mem_mul.mp hmem with ⟨h, hh, y, hy, hhy⟩
    rw [Set.mem_singleton_iff] at hy
    subst y
    have heq' : g₂ * g₁⁻¹ = h⁻¹ := by rw [← hhy]; group
    rw [heq']
    exact (sqSubgroup g).inv_mem hh
  · intro hrel
    ext z
    simp only [Set.mem_mul, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, hh, _, hy, rfl⟩
      rw [hy]
      exact ⟨h * (g₂ * g₁⁻¹)⁻¹, (sqSubgroup g).mul_mem hh ((sqSubgroup g).inv_mem hrel),
        g₂, rfl, by group⟩
    · rintro ⟨h, hh, _, hy, rfl⟩
      rw [hy]
      exact ⟨h * (g₂ * g₁⁻¹), (sqSubgroup g).mul_mem hh hrel, g₁, rfl, by group⟩

/-- Even-power shift invariance `x.coeff ((g ^ 2) ^ k * h) = x.coeff h` (`k : ℤ`) for every
`x ∈ skewShiftNullSpace g`. -/
theorem coeff_zpow_sq_mul_of_mem_skewShiftNullSpace {G : Type*} [Group G] [Fintype G]
    {g : G} {x : MonoidAlgebra ℝ G} (hx : x ∈ skewShiftNullSpace g) (k : ℤ) (h : G) :
    x.coeff ((g ^ 2) ^ k * h) = x.coeff h := by
  have hstep := mem_skewShiftNullSpace_iff.mp hx
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hmul : (g ^ 2) ^ ((n : ℤ) + 1) * h = g ^ 2 * ((g ^ 2) ^ (n : ℤ) * h) := by
      rw [add_comm, zpow_add, zpow_one, mul_assoc]
    rw [hmul, hstep, ih]
  | pred n ih =>
    have hback := hstep ((g ^ 2) ^ (-(n : ℤ) - 1) * h)
    have hmul : g ^ 2 * ((g ^ 2) ^ (-(n : ℤ) - 1) * h) = (g ^ 2) ^ (-(n : ℤ)) * h := by
      have h1 : (g ^ 2) ^ ((1 : ℤ) + (-(n : ℤ) - 1)) = g ^ 2 * (g ^ 2) ^ (-(n : ℤ) - 1) := by
        rw [zpow_add, zpow_one]
      have h2 : (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) := by ring
      rw [h2] at h1
      rw [← mul_assoc, ← h1]
    rw [hmul, ih] at hback
    exact hback.symm

/-- Right-coset relation characterization of `skewShiftNullSpace g`. -/
theorem mem_skewShiftNullSpace_iff_rightRel {G : Type*} [Group G] [Fintype G] {g : G}
    {x : MonoidAlgebra ℝ G} :
    x ∈ skewShiftNullSpace g ↔
      ∀ g₁ g₂ : G, QuotientGroup.rightRel (sqSubgroup g) g₁ g₂ → x.coeff g₁ = x.coeff g₂ := by
  constructor
  · intro hx g₁ g₂ hrel
    rw [QuotientGroup.rightRel_apply, mem_sqSubgroup_iff] at hrel
    obtain ⟨k, hk⟩ := hrel
    have hg₂ : g₂ = (g ^ 2) ^ k * g₁ := by rw [hk]; group
    rw [hg₂, coeff_zpow_sq_mul_of_mem_skewShiftNullSpace hx k g₁]
  · intro h
    rw [mem_skewShiftNullSpace_iff]
    intro k
    refine (h k (g ^ 2 * k) ?_).symm
    rw [QuotientGroup.rightRel_apply]
    have hmem : g ^ 2 * k * k⁻¹ = g ^ 2 := by group
    rw [hmem]
    exact Subgroup.mem_zpowers (g ^ 2)

/-- Set-level right-coset constancy formula for `Null(A^g - A^{g⁻¹})`:
`Null(A^g - A^{g⁻¹}) = {x ∈ ℝ[G] | ∀ g₁ g₂, H(g) g₁ = H(g) g₂ → x_{g₁} = x_{g₂}}`. -/
theorem skewShiftNullSpace_eq_rightCoset_const {G : Type*} [Group G] [Fintype G] (g : G) :
    (skewShiftNullSpace g : Set (MonoidAlgebra ℝ G)) =
      {x : MonoidAlgebra ℝ G |
        ∀ g₁ g₂ : G,
          (sqSubgroup g : Set G) * {g₁} = (sqSubgroup g : Set G) * {g₂} →
            x.coeff g₁ = x.coeff g₂} := by
  ext x
  simp_rw [SetLike.mem_coe, mem_skewShiftNullSpace_iff_rightRel, Set.mem_ofPred_eq,
    rightCoset_sqSubgroup_eq_iff]

/-- Linear equivalence identifying `skewShiftNullSpace g` with real-valued functions on the right
coset space `Quotient (QuotientGroup.rightRel (sqSubgroup g))`. -/
def skewShiftNullSpaceEquiv {G : Type*} [Group G] [Fintype G] (g : G) :
    skewShiftNullSpace g ≃ₗ[ℝ] (Quotient (QuotientGroup.rightRel (sqSubgroup g)) → ℝ) where
  toFun x q :=
    Quotient.liftOn' q (fun h ↦ x.1.coeff h) fun _ _ hrel ↦
      mem_skewShiftNullSpace_iff_rightRel.mp x.2 _ _ hrel
  invFun f :=
    ⟨ofCoeff (Finsupp.equivFunOnFinite.symm fun h ↦ f (Quotient.mk'' h)),
      mem_skewShiftNullSpace_iff_rightRel.mpr fun _ _ hrel ↦
        congrArg f (Quotient.sound' hrel)⟩
  map_add' _ _ := funext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
  map_smul' _ _ := funext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
  left_inv _ := Subtype.ext <| MonoidAlgebra.ext <| Finsupp.ext fun _ ↦ rfl
  right_inv _ := funext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl

@[simp, grind =]
theorem skewShiftNullSpaceEquiv_apply_mk {G : Type*} [Group G] [Fintype G] (g : G)
    (x : skewShiftNullSpace g) (h : G) :
    skewShiftNullSpaceEquiv g x (Quotient.mk'' h) = x.1.coeff h := (rfl)

@[simp, grind =]
theorem coeff_skewShiftNullSpaceEquiv_symm {G : Type*} [Group G] [Fintype G] (g : G)
    (f : Quotient (QuotientGroup.rightRel (sqSubgroup g)) → ℝ) (h : G) :
    ((skewShiftNullSpaceEquiv g).symm f : MonoidAlgebra ℝ G).coeff h = f (Quotient.mk'' h) := (rfl)

/-- Nullity formula `finrank ℝ (skewShiftNullSpace g) = |G| / |H(g)|` for any finite group `G` and
`g : G`, proved via `skewShiftNullSpaceEquiv` and Lagrange's theorem. -/
theorem finrank_skewShiftNullSpace {G : Type*} [Group G] [Fintype G] (g : G) :
    Module.finrank ℝ (skewShiftNullSpace g) = Fintype.card G / Fintype.card (sqSubgroup g) := by
  rw [LinearEquiv.finrank_eq (skewShiftNullSpaceEquiv g), Module.finrank_pi ℝ,
    Fintype.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel (s := sqSubgroup g)),
    ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, Subgroup.index_eq_card_div,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- Real-division corollary `(finrank ℝ (skewShiftNullSpace g) : ℝ) = |G| / |H(g)|`, exact without
truncation because `|H(g)|` divides `|G|` by Lagrange's theorem. -/
theorem cast_finrank_skewShiftNullSpace {G : Type*} [Group G] [Fintype G] (g : G) :
    (Module.finrank ℝ (skewShiftNullSpace g) : ℝ) =
      (Fintype.card G : ℝ) / (Fintype.card (sqSubgroup g) : ℝ) := by
  have hdvd : Fintype.card (sqSubgroup g) ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact ⟨(sqSubgroup g).index, (Subgroup.card_mul_index (sqSubgroup g)).symm⟩
  have hne : (Fintype.card (sqSubgroup g) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [finrank_skewShiftNullSpace, Nat.cast_div hdvd hne]

/-- Non-abelian symmetric-group benchmark on `S₃ = Equiv.Perm (Fin 3)`: exhibits non-commuting
elements `τ, σ` (an order-`2` transposition and an order-`3` cycle) whose skew-shift null spaces
have real dimensions `6` and `2`, respectively. -/
theorem finrank_skewShiftNullSpace_perm_fin3 :
    ∃ τ σ : Equiv.Perm (Fin 3),
      τ * σ ≠ σ * τ ∧
        Module.finrank ℝ (skewShiftNullSpace τ) = 6 ∧
        Module.finrank ℝ (skewShiftNullSpace σ) = 2 := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  refine ⟨τ, σ, by decide, ?_, ?_⟩
  · have hτ2 : τ ^ 2 = 1 := by decide
    rw [finrank_skewShiftNullSpace, card_sqSubgroup, hτ2, orderOf_one, Fintype.card_perm,
      Fintype.card_fin]
    decide
  · have hσ_ord : orderOf (σ ^ 2) = 3 := orderOf_eq_prime (by decide) (by decide)
    rw [finrank_skewShiftNullSpace, card_sqSubgroup, hσ_ord, Fintype.card_perm, Fintype.card_fin]
    decide

end ShiftMatrices

end Papers.arxiv_2011_07717
