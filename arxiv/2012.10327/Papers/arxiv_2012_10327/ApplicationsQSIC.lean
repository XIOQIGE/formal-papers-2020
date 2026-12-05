module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu-Quang Nguyen, Ruey-Lin Sheu, Yong Xia,
   "Solving a new type of quadratic optimization problem having a joint numerical range
   constraint", arXiv:2012.10327, https://arxiv.org/abs/2012.10327. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10327.Reductions
public import Papers.arxiv_2012_10327.SProcedure

/-!
# Applications: Quadratic Surfaces Intersection Problem `(QSIC)`

This module formalizes Section 4.1 (Problem `(QSIC)`) of Huu-Quang Nguyen, Ruey-Lin Sheu, and
Yong Xia, *Solving a new type of quadratic optimization problem having a joint numerical range
constraint* (`arXiv:2012.10327`), under standard Lean axioms.

Throughout this development, `f(x) = Matrix.inhomogQuad P p p₀ x = x ⬝ᵥ P *ᵥ x + 2 * (p ⬝ᵥ x) + p₀`
and `g(x) = Matrix.inhomogQuad Q q q₀ x = x ⬝ᵥ Q *ᵥ x + 2 * (q ⬝ᵥ x) + q₀`, so the linear vectors
`p` and `q` represent half the linear coefficients in the paper's `x^T P x + p^T x + p₀`
convention (matching `Defs.lean`, `Reductions.lean`, and `SProcedure.lean`):

1. **Case 1 (`LinearIndependent ℝ ![P, Q]`)**:
   - `qsic_case1_convex_and_sProcedure`: establishes positive semidefiniteness of
     `bivarQuadMatrix 1 0 1`, convexity of `jointRange P p p₀ Q q q₀` (via Flores-Bazán--Opazo),
     and the exact $\mathcal{S}$-procedure equivalence `SProcedureCondG1 ↔ SProcedureCondG2` for
     `(QSIC)`.
   - `qsic_case1_optEReal_eq_sSup_G2`: exact `EReal` strong duality between `(QSIC)` and the
     `(G₂)` dual supremum.
2. **Case 2 (`Q = tStar • P`) Degenerate (`P = Q = 0`) and Nullspace `(QP1EQC)` Reduction**:
   - `qsic_case2_zero_convex`: when `P = 0` and `Q = 0`, the `(QSIC)` objective
     `(2(p ⬝ᵥ x) + p₀)² + (2(q ⬝ᵥ x) + q₀)²` is convex on `Set.univ`.
   - `qsicLiftedAbar`, `qsicLiftedPbar`, `qsicLiftedPvec`, `qsicHyperplaneVec`,
     `qsicHyperplaneConst`, and `qsicParticularSol` (`y₀ = -(h₀ / (h ⬝ᵥ h)) • h`).
   - `qsic_case2_lifted_equiv`: exact `EReal` equivalence between `(QSIC)` with `Q = tStar • P`
     and the `(n ⊕ Fin 2)`-variable problem with one quadratic equality and one hyperplane
     constraint `h ⬝ᵥ y + h₀ = 0`.
   - `qsic_particularSol_hyperplane`: verifies `1 ≤ h ⬝ᵥ h` (`h ≠ 0`) and `h ⬝ᵥ y₀ + h₀ = 0`.
   - `qsic_case2_nullspace_qp1eqc` and `qsic_case2_eq_qp1eqc_po4OptEReal`: for any nullspace
     matrix `V` of the hyperplane row `h`, substituting `y = y₀ + V *ᵥ w` via
     `Matrix.inhomogQuad_add_mulVec` reduces `(QSIC)` to an unconstrained-dimension `(QP1EQC)`.
   - `qsicNullspaceMatrix` and `qsic_explicit_nullspaceMatrix`: explicit constructive
     `(n ⊕ Fin 2) × (n ⊕ Fin 1)` nullspace matrix `V` with proof of `Matrix.IsNullspaceMatrix`.

## Source correspondence

- Section 4.1, Case 1 (`main.tex:1122-1135`): `qsic_case1_convex_and_sProcedure`,
  `qsic_case1_optEReal_eq_sSup_G2`.
- Section 4.1, Case 2 (`main.tex:1139-1168`, `\eqref{27uhhu}`, `\eqref{dfgh}`):
  `qsic_case2_zero_convex`, `qsicLiftedAbar`, `qsicLiftedPbar`, `qsicLiftedPvec`,
  `qsicHyperplaneVec`, `qsicHyperplaneConst`, `qsicParticularSol`, `qsic_case2_lifted_equiv`,
  `qsic_particularSol_hyperplane`, `qsic_case2_nullspace_qp1eqc`,
  `qsic_case2_eq_qp1eqc_po4OptEReal`, `qsicNullspaceMatrix`, `qsic_explicit_nullspaceMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2012_10327

/-! ### Section 4.1, Case 1: Linearly Independent Quadratic Forms -/

section QSICCase1

/-- **Section 4.1, Case 1 (`LinearIndependent ℝ ![P, Q]`)**: for `(QSIC)` (`θ₁ = 1, θ₂ = 0, θ₃ = 1,
η₁ = η₂ = 0`), `bivarQuadMatrix 1 0 1` is positive semidefinite, `jointRange P p p₀ Q q q₀` is
convex, and `SProcedureCondG1 ↔ SProcedureCondG2` holds unconditionally. -/
theorem qsic_case1_convex_and_sProcedure {n : Type*} [Fintype n]
    {P Q : Matrix n n ℝ} (hP : P.IsSymm) (hQ : Q.IsSymm)
    (hIndep : LinearIndependent ℝ ![P, Q]) (p q : n → ℝ) (p₀ q₀ : ℝ) :
    (bivarQuadMatrix 1 0 1).PosSemidef ∧
      Convex ℝ (jointRange P p p₀ Q q q₀) ∧
      ∀ (m : ℕ) (γ : ℝ),
        SProcedureCondG1 P p p₀ Q q q₀ 1 0 1 0 0 γ (0 : Fin m → ℝ) 0 0 ↔
          SProcedureCondG2 P p p₀ Q q q₀ 1 0 1 0 0 γ (0 : Fin m → ℝ) 0 0 := by
  have hΘ : (bivarQuadMatrix 1 0 1).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isSymm_bivarQuadMatrix 1 0 1, fun v ↦ ?_⟩
    simp only [bivarQuadMatrix_def, star_trivial, dotProduct, mulVec, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hC : Convex ℝ (jointRange P p p₀ Q q q₀) :=
    jointRange_convex_of_linearIndependent hP hQ hIndep p q p₀ q₀
  exact ⟨hΘ, hC, fun m γ ↦ sProcedure_iff_of_zero_constraints hΘ hC⟩

/-- **Section 4.1, Case 1 strong duality**: when `P` and `Q` are symmetric and linearly
independent, the `(QSIC)` optimal value equals the `EReal` supremum of `γ` over `(G₂)`. -/
theorem qsic_case1_optEReal_eq_sSup_G2 {n : Type*} [Fintype n]
    {P Q : Matrix n n ℝ} (hP : P.IsSymm) (hQ : Q.IsSymm)
    (hIndep : LinearIndependent ℝ ![P, Q]) (p q : n → ℝ) (p₀ q₀ : ℝ) :
    po4OptEReal P p p₀ Q q q₀ 1 0 1 0 0 (0 : Fin 0 → ℝ) 0 0 =
      ⨆ γ ∈ {γ : ℝ | SProcedureCondG2 P p p₀ Q q q₀ 1 0 1 0 0 γ (0 : Fin 0 → ℝ) 0 0},
        (γ : EReal) := by
  have hsProc := (qsic_case1_convex_and_sProcedure hP hQ hIndep p q p₀ q₀).2.2 0
  rw [qsic_optEReal_eq_unconstrained]
  refine le_antisymm ?_ (iSup₂_le fun b hb ↦ le_iInf fun x ↦ ?_)
  · let vObj : (n → ℝ) → ℝ := fun x ↦
      Matrix.inhomogQuad P p p₀ x ^ 2 + Matrix.inhomogQuad Q q q₀ x ^ 2
    have hvObj_nonneg : ∀ x : n → ℝ, 0 ≤ vObj x := fun x ↦ by dsimp [vObj]; positivity
    have hlt_top : (⨅ x : n → ℝ, (vObj x : EReal)) < ⊤ :=
      lt_of_le_of_lt (iInf_le (fun x ↦ (vObj x : EReal)) (fun _ ↦ 0)) (EReal.coe_lt_top _)
    have hbot_lt : (⊥ : EReal) < ⨅ x : n → ℝ, (vObj x : EReal) :=
      lt_of_lt_of_le (EReal.bot_lt_coe 0)
        (le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (hvObj_nonneg x))
    let v : ℝ := (⨅ x : n → ℝ, (vObj x : EReal)).toReal
    have hv_coe : (v : EReal) = ⨅ x : n → ℝ, (vObj x : EReal) :=
      EReal.coe_toReal hlt_top.ne hbot_lt.ne.symm
    have hvG1 : SProcedureCondG1 P p p₀ Q q q₀ 1 0 1 0 0 v (0 : Fin 0 → ℝ) 0 0 := by
      rw [SProcedureCondG1_iff]
      intro z hz
      obtain ⟨x, hx1, hx2⟩ := mem_jointRange_iff.mp (mem_po4FeasibleSet_iff.mp hz).1
      have hv_le : v ≤ vObj x :=
        EReal.coe_le_coe_iff.mp (hv_coe.symm ▸ iInf_le (fun y ↦ (vObj y : EReal)) x)
      rw [bivarQuad_apply, ← hx1, ← hx2]
      dsimp [vObj] at hv_le
      linarith
    exact hv_coe ▸ le_iSup_of_le v (le_iSup_of_le ((hsProc v).mp hvG1) le_rfl)
  · have hge := (SProcedureCondG1_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp ((hsProc b).mpr hb)
      (Matrix.inhomogQuad P p p₀ x, Matrix.inhomogQuad Q q q₀ x)
      ⟨mem_jointRange_iff.mpr ⟨x, rfl, rfl⟩, fun i ↦ Fin.elim0 i⟩
    rw [bivarQuad_apply] at hge
    exact EReal.coe_le_coe_iff.mpr (by linarith)

end QSICCase1

/-! ### Section 4.1, Case 2: Lifted `(n + 2)` Formulation and Nullspace Reduction -/

section QSICCase2

/-- **Section 4.1, Case 2 (`P = Q = 0`)**: when both `P` and `Q` vanish, `(QSIC)` minimizes
`(2 (p ⬝ᵥ x) + p₀)² + (2 (q ⬝ᵥ x) + q₀)²`, which is convex on `Set.univ`. -/
theorem qsic_case2_zero_convex {n : Type*} [Fintype n]
    (p q : n → ℝ) (p₀ q₀ : ℝ) :
    ConvexOn ℝ Set.univ fun x : n → ℝ ↦
      Matrix.inhomogQuad (0 : Matrix n n ℝ) p p₀ x ^ 2 +
        Matrix.inhomogQuad (0 : Matrix n n ℝ) q q₀ x ^ 2 := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hAff : ∀ (r : n → ℝ) (r₀ : ℝ),
      Matrix.inhomogQuad (0 : Matrix n n ℝ) r r₀ (a • x + b • y) =
        a * Matrix.inhomogQuad (0 : Matrix n n ℝ) r r₀ x +
          b * Matrix.inhomogQuad (0 : Matrix n n ℝ) r r₀ y := fun r r₀ ↦ by
    simp only [Matrix.inhomogQuad_apply, Matrix.zero_mulVec, dotProduct_zero, zero_add,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    linear_combination -r₀ * hab
  have hSq : ∀ u v : ℝ, (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := fun u v ↦ by
    have hid : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 =
        (1 - (a + b)) * (a * u ^ 2 + b * v ^ 2) + a * b * (u - v) ^ 2 := by ring
    rw [hab, sub_self, zero_mul, zero_add] at hid
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
  dsimp only
  simp only [smul_eq_mul]
  rw [hAff p p₀, hAff q q₀]
  linarith [hSq (Matrix.inhomogQuad 0 p p₀ x) (Matrix.inhomogQuad 0 p p₀ y),
    hSq (Matrix.inhomogQuad 0 q q₀ x) (Matrix.inhomogQuad 0 q q₀ y)]

/-- Lifted quadratic objective matrix `\bar{A} = Matrix.fromBlocks 0 0 0 1` on `n ⊕ Fin 2`. -/
def qsicLiftedAbar (n : Type*) : Matrix (n ⊕ Fin 2) (n ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks 0 0 0 1

/-- Definitional expansion of `qsicLiftedAbar`. -/
lemma qsicLiftedAbar_def (n : Type*) :
    qsicLiftedAbar n = Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Entry evaluation for `qsicLiftedAbar`. -/
@[simp, grind =]
lemma qsicLiftedAbar_apply (n : Type*) (i j : n ⊕ Fin 2) :
    qsicLiftedAbar n i j = Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := rfl

/-- Symmetry of `qsicLiftedAbar n`. -/
theorem isSymm_qsicLiftedAbar (n : Type*) : (qsicLiftedAbar n).IsSymm := by
  ext (i | i) (j | j) <;> simp [qsicLiftedAbar_apply, Matrix.one_apply, eq_comm]

/-- Lifted quadratic constraint matrix `\bar{P} = Matrix.fromBlocks P 0 0 0` on `n ⊕ Fin 2`. -/
def qsicLiftedPbar {n : Type*} (P : Matrix n n ℝ) : Matrix (n ⊕ Fin 2) (n ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks P 0 0 0

/-- Definitional expansion of `qsicLiftedPbar`. -/
lemma qsicLiftedPbar_def {n : Type*} (P : Matrix n n ℝ) :
    qsicLiftedPbar P = Matrix.fromBlocks P 0 0 (0 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Entry evaluation for `qsicLiftedPbar`. -/
@[simp, grind =]
lemma qsicLiftedPbar_apply {n : Type*} (P : Matrix n n ℝ) (i j : n ⊕ Fin 2) :
    qsicLiftedPbar P i j = Matrix.fromBlocks P 0 0 (0 : Matrix (Fin 2) (Fin 2) ℝ) i j := rfl

/-- Symmetry of `qsicLiftedPbar P` whenever `P` is symmetric. -/
theorem isSymm_qsicLiftedPbar {n : Type*} {P : Matrix n n ℝ} (hP : P.IsSymm) :
    (qsicLiftedPbar P).IsSymm := by
  ext (i | i) (j | j)
  · exact hP.apply i j
  all_goals rfl

/-- Lifted linear vector `\bar{p} = Sum.elim p ![-1 / 2, 0]` so that
`Matrix.inhomogQuad (qsicLiftedPbar P) (qsicLiftedPvec p) p₀ (Sum.elim x z) =
Matrix.inhomogQuad P p p₀ x - z 0`. -/
noncomputable def qsicLiftedPvec {n : Type*} (p : n → ℝ) : (n ⊕ Fin 2) → ℝ :=
  Sum.elim p ![-1 / 2, 0]

/-- Definitional expansion of `qsicLiftedPvec`. -/
lemma qsicLiftedPvec_def {n : Type*} (p : n → ℝ) :
    qsicLiftedPvec p = Sum.elim p ![-1 / 2, 0] := rfl

/-- Evaluation of `qsicLiftedPvec`. -/
@[simp, grind =]
lemma qsicLiftedPvec_apply {n : Type*} (p : n → ℝ) (i : n ⊕ Fin 2) :
    qsicLiftedPvec p i = Sum.elim p ![-1 / 2, 0] i := rfl

/-- Eliminated hyperplane normal `h = Sum.elim ((2 : ℝ) • (q - tStar • p)) ![tStar, -1]`
on `n ⊕ Fin 2`. -/
def qsicHyperplaneVec {n : Type*} (p q : n → ℝ) (tStar : ℝ) : (n ⊕ Fin 2) → ℝ :=
  Sum.elim ((2 : ℝ) • (q - tStar • p)) ![tStar, -1]

/-- Definitional expansion of `qsicHyperplaneVec`. -/
lemma qsicHyperplaneVec_def {n : Type*} (p q : n → ℝ) (tStar : ℝ) :
    qsicHyperplaneVec p q tStar = Sum.elim ((2 : ℝ) • (q - tStar • p)) ![tStar, -1] := rfl

/-- Evaluation of `qsicHyperplaneVec`. -/
@[simp, grind =]
lemma qsicHyperplaneVec_apply {n : Type*} (p q : n → ℝ) (tStar : ℝ) (i : n ⊕ Fin 2) :
    qsicHyperplaneVec p q tStar i = Sum.elim ((2 : ℝ) • (q - tStar • p)) ![tStar, -1] i := rfl

/-- Eliminated hyperplane constant `h₀ = q₀ - tStar * p₀`. -/
def qsicHyperplaneConst (p₀ q₀ tStar : ℝ) : ℝ :=
  q₀ - tStar * p₀

/-- Definitional expansion of `qsicHyperplaneConst`. -/
lemma qsicHyperplaneConst_def (p₀ q₀ tStar : ℝ) :
    qsicHyperplaneConst p₀ q₀ tStar = q₀ - tStar * p₀ := rfl

/-- Evaluation of `qsicHyperplaneConst`. -/
@[simp, grind =]
lemma qsicHyperplaneConst_apply (p₀ q₀ tStar : ℝ) :
    qsicHyperplaneConst p₀ q₀ tStar = q₀ - tStar * p₀ := rfl

/-- Particular solution `y₀ = -(h₀ / (h ⬝ᵥ h)) • h` on the hyperplane `h ⬝ᵥ y + h₀ = 0`. -/
noncomputable def qsicParticularSol {n : Type*} [Fintype n] (p q : n → ℝ) (p₀ q₀ tStar : ℝ) :
    (n ⊕ Fin 2) → ℝ :=
  (-(qsicHyperplaneConst p₀ q₀ tStar /
    (qsicHyperplaneVec p q tStar ⬝ᵥ qsicHyperplaneVec p q tStar))) •
    qsicHyperplaneVec p q tStar

/-- Definitional expansion of `qsicParticularSol`. -/
lemma qsicParticularSol_def {n : Type*} [Fintype n] (p q : n → ℝ) (p₀ q₀ tStar : ℝ) :
    qsicParticularSol p q p₀ q₀ tStar =
      (-(qsicHyperplaneConst p₀ q₀ tStar /
        (qsicHyperplaneVec p q tStar ⬝ᵥ qsicHyperplaneVec p q tStar))) •
        qsicHyperplaneVec p q tStar := rfl

/-- Evaluation of `qsicParticularSol`. -/
@[simp, grind =]
lemma qsicParticularSol_apply {n : Type*} [Fintype n] (p q : n → ℝ) (p₀ q₀ tStar : ℝ)
    (i : n ⊕ Fin 2) :
    qsicParticularSol p q p₀ q₀ tStar i =
      (-(qsicHyperplaneConst p₀ q₀ tStar /
        (qsicHyperplaneVec p q tStar ⬝ᵥ qsicHyperplaneVec p q tStar))) *
        qsicHyperplaneVec p q tStar i := rfl

private lemma inhomogQuad_qsicLiftedAbar {n : Type*} [Fintype n] (x : n → ℝ) (z : Fin 2 → ℝ) :
    Matrix.inhomogQuad (qsicLiftedAbar n) 0 0 (Sum.elim x z) = z 0 ^ 2 + z 1 ^ 2 := by
  rw [Matrix.inhomogQuad_apply, qsicLiftedAbar_def]
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Pi.zero_apply, zero_mul,
    mul_zero, add_zero, zero_add, Finset.sum_const_zero, Fin.sum_univ_two, ite_mul, one_mul,
    ↓reduceIte]
  norm_num; ring

private lemma inhomogQuad_qsicLiftedPbar {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ) (x : n → ℝ) (z : Fin 2 → ℝ) :
    Matrix.inhomogQuad (qsicLiftedPbar P) (qsicLiftedPvec p) p₀ (Sum.elim x z) =
      Matrix.inhomogQuad P p p₀ x - z 0 := by
  rw [Matrix.inhomogQuad_apply, qsicLiftedPbar_def, qsicLiftedPvec_def, Matrix.inhomogQuad_apply]
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero, add_zero,
    Finset.sum_const_zero, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private lemma qsicHyperplaneVec_dotProduct_add {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p q : n → ℝ) (p₀ q₀ tStar : ℝ) (x : n → ℝ) (z : Fin 2 → ℝ) :
    qsicHyperplaneVec p q tStar ⬝ᵥ Sum.elim x z + qsicHyperplaneConst p₀ q₀ tStar =
      Matrix.inhomogQuad (tStar • P) q q₀ x - z 1 -
        tStar * (Matrix.inhomogQuad P p p₀ x - z 0) := by
  rw [qsicHyperplaneVec_def, qsicHyperplaneConst_def, Matrix.inhomogQuad_apply,
    Matrix.inhomogQuad_apply]
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, Matrix.smul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hN : (∑ i : n, 2 * (q i - tStar * p i) * x i) =
      2 * (∑ i : n, q i * x i) - 2 * tStar * (∑ i : n, p i * x i) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hQuad : (∑ i : n, x i * ∑ j : n, tStar * P i j * x j) =
      tStar * (∑ i : n, x i * ∑ j : n, P i j * x j) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hN, hQuad]; ring

/-- **Section 4.1, Case 2 (`Q = tStar • P`) lifted equivalence**: `(QSIC)` is equivalent to
minimizing `y ⬝ᵥ Abar *ᵥ y` over `y : n ⊕ Fin 2 → ℝ` subject to
`inhomogQuad Pbar pbar p₀ y = 0` and the hyperplane equation `h ⬝ᵥ y + h₀ = 0`. -/
theorem qsic_case2_lifted_equiv {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p q : n → ℝ) (p₀ q₀ tStar : ℝ) :
    po4OptEReal P p p₀ (tStar • P) q q₀ 1 0 1 0 0 (0 : Fin 0 → ℝ) 0 0 =
      ⨅ y ∈ {y : n ⊕ Fin 2 → ℝ |
        Matrix.inhomogQuad (qsicLiftedPbar P) (qsicLiftedPvec p) p₀ y = 0 ∧
          qsicHyperplaneVec p q tStar ⬝ᵥ y + qsicHyperplaneConst p₀ q₀ tStar = 0},
        (Matrix.inhomogQuad (qsicLiftedAbar n) 0 0 y : EReal) := by
  rw [qsic_optEReal_eq_unconstrained]
  refine le_antisymm (le_iInf fun y ↦ le_iInf fun ⟨hyP, hyH⟩ ↦ ?_) (le_iInf fun x ↦ ?_)
  · have hy_eq : y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) := (Sum.elim_comp_inl_inr y).symm
    rw [hy_eq, inhomogQuad_qsicLiftedPbar, sub_eq_zero] at hyP
    rw [hy_eq, qsicHyperplaneVec_dotProduct_add P, hyP, sub_self, mul_zero, sub_zero,
      sub_eq_zero] at hyH
    rw [hy_eq, inhomogQuad_qsicLiftedAbar, ← hyP, ← hyH]
    exact iInf_le (fun x : n → ℝ ↦ ((Matrix.inhomogQuad P p p₀ x ^ 2 +
      Matrix.inhomogQuad (tStar • P) q q₀ x ^ 2 : ℝ) : EReal)) (y ∘ Sum.inl)
  · let z : Fin 2 → ℝ := ![Matrix.inhomogQuad P p p₀ x, Matrix.inhomogQuad (tStar • P) q q₀ x]
    have hzP : Matrix.inhomogQuad (qsicLiftedPbar P) (qsicLiftedPvec p) p₀ (Sum.elim x z) = 0 := by
      rw [inhomogQuad_qsicLiftedPbar]; simp [z]
    have hzH :
        qsicHyperplaneVec p q tStar ⬝ᵥ Sum.elim x z + qsicHyperplaneConst p₀ q₀ tStar = 0 := by
      rw [qsicHyperplaneVec_dotProduct_add P]; simp [z]
    have hObj : Matrix.inhomogQuad (qsicLiftedAbar n) 0 0 (Sum.elim x z) =
        Matrix.inhomogQuad P p p₀ x ^ 2 + Matrix.inhomogQuad (tStar • P) q q₀ x ^ 2 := by
      rw [inhomogQuad_qsicLiftedAbar]; simp [z]
    exact hObj ▸ iInf₂_le (Sum.elim x z) ⟨hzP, hzH⟩

/-- **Hyperplane normal bound and particular solution**: for `h = qsicHyperplaneVec p q tStar`,
`1 ≤ h ⬝ᵥ h` (`h ≠ 0`), and `y₀ = qsicParticularSol p q p₀ q₀ tStar` satisfies
`h ⬝ᵥ y₀ + h₀ = 0`. -/
theorem qsic_particularSol_hyperplane {n : Type*} [Fintype n]
    (p q : n → ℝ) (p₀ q₀ tStar : ℝ) :
    1 ≤ qsicHyperplaneVec p q tStar ⬝ᵥ qsicHyperplaneVec p q tStar ∧
      qsicHyperplaneVec p q tStar ⬝ᵥ qsicParticularSol p q p₀ q₀ tStar +
        qsicHyperplaneConst p₀ q₀ tStar = 0 := by
  have hnorm : 1 ≤ qsicHyperplaneVec p q tStar ⬝ᵥ qsicHyperplaneVec p q tStar := by
    rw [qsicHyperplaneVec_def]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsum_nn : 0 ≤ ∑ x : n, ((2 : ℝ) • (q - tStar • p)) x * ((2 : ℝ) • (q - tStar • p)) x :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    nlinarith [sq_nonneg tStar]
  refine ⟨hnorm, ?_⟩
  rw [qsicParticularSol_def, dotProduct_smul, smul_eq_mul, neg_mul,
    div_mul_cancel₀ _ (by linarith), neg_add_cancel]

/-- **Section 4.1, Case 2 nullspace reduction to `(QP1EQC)` (`\eqref{dfgh}`)**:
for any nullspace matrix `V : Matrix (n ⊕ Fin 2) k ℝ` of the hyperplane row `h`, substituting
`y = y₀ + V *ᵥ w` via `Matrix.inhomogQuad_add_mulVec` reduces `(QSIC)` to an unconstrained-dimension
`(QP1EQC)` over `w : k → ℝ`. -/
theorem qsic_case2_nullspace_qp1eqc {n k : Type*} [Fintype n] [Fintype k]
    {P : Matrix n n ℝ} (hP : P.IsSymm) (p q : n → ℝ) (p₀ q₀ tStar : ℝ)
    {V : Matrix (n ⊕ Fin 2) k ℝ}
    (hNull : Matrix.IsNullspaceMatrix
      (Matrix.of fun (_ : Unit) j ↦ qsicHyperplaneVec p q tStar j) V) :
    let Abar := qsicLiftedAbar n
    let Pbar := qsicLiftedPbar P
    let pbar := qsicLiftedPvec p
    let y₀ := qsicParticularSol p q p₀ q₀ tStar
    po4OptEReal P p p₀ (tStar • P) q q₀ 1 0 1 0 0 (0 : Fin 0 → ℝ) 0 0 =
      ⨅ w ∈ {w : k → ℝ |
        Matrix.inhomogQuad (Vᵀ * Pbar * V) (Vᵀ *ᵥ (Pbar *ᵥ y₀ + pbar))
          (Matrix.inhomogQuad Pbar pbar p₀ y₀) w = 0},
        (Matrix.inhomogQuad (Vᵀ * Abar * V) (Vᵀ *ᵥ (Abar *ᵥ y₀))
          (Matrix.inhomogQuad Abar 0 0 y₀) w : EReal) := by
  intro Abar Pbar pbar y₀
  rw [qsic_case2_lifted_equiv]
  let Ψ : Matrix Unit (n ⊕ Fin 2) ℝ := Matrix.of fun (_ : Unit) j ↦ qsicHyperplaneVec p q tStar j
  have hy₀ : qsicHyperplaneVec p q tStar ⬝ᵥ y₀ + qsicHyperplaneConst p₀ q₀ tStar = 0 :=
    (qsic_particularSol_hyperplane p q p₀ q₀ tStar).2
  have hA_symm : Abar.IsSymm := isSymm_qsicLiftedAbar n
  have hP_symm : Pbar.IsSymm := isSymm_qsicLiftedPbar hP
  refine le_antisymm (le_iInf fun w ↦ le_iInf fun hw ↦ ?_)
    (le_iInf fun y ↦ le_iInf fun ⟨hyP, hyH⟩ ↦ ?_)
  · have hVw : qsicHyperplaneVec p q tStar ⬝ᵥ (V *ᵥ w) = 0 := by
      have hdot : (Ψ *ᵥ (V *ᵥ w)) () = qsicHyperplaneVec p q tStar ⬝ᵥ (V *ᵥ w) := rfl
      rw [← hdot, hNull.mulVec_eq_zero w, Pi.zero_apply]
    have hyH : qsicHyperplaneVec p q tStar ⬝ᵥ (y₀ + V *ᵥ w) +
        qsicHyperplaneConst p₀ q₀ tStar = 0 := by
      rw [dotProduct_add, hVw]; linarith
    have hObj := Matrix.inhomogQuad_add_mulVec hA_symm 0 0 V y₀ w
    rw [add_zero] at hObj
    rw [← hObj]
    exact iInf₂_le (y₀ + V *ᵥ w)
      ⟨(Matrix.inhomogQuad_add_mulVec hP_symm pbar p₀ V y₀ w).trans hw, hyH⟩
  · have hker : Ψ *ᵥ (y - y₀) = 0 := by
      ext ⟨⟩
      have hdot : (Ψ *ᵥ (y - y₀)) () = qsicHyperplaneVec p q tStar ⬝ᵥ (y - y₀) := rfl
      rw [hdot, dotProduct_sub, Pi.zero_apply]; linarith
    obtain ⟨w, hw_eq⟩ := hNull.exists_mulVec_eq hker
    have hy_eq : y = y₀ + V *ᵥ w := eq_add_of_sub_eq' hw_eq
    have hwP : Matrix.inhomogQuad (Vᵀ * Pbar * V) (Vᵀ *ᵥ (Pbar *ᵥ y₀ + pbar))
        (Matrix.inhomogQuad Pbar pbar p₀ y₀) w = 0 := by
      rw [← Matrix.inhomogQuad_add_mulVec hP_symm pbar p₀ V y₀ w, ← hy_eq]; exact hyP
    have hObj : Matrix.inhomogQuad (Vᵀ * Abar * V) (Vᵀ *ᵥ (Abar *ᵥ y₀))
        (Matrix.inhomogQuad Abar 0 0 y₀) w = Matrix.inhomogQuad Abar 0 0 y := by
      rw [hy_eq, Matrix.inhomogQuad_add_mulVec hA_symm 0 0 V y₀ w, add_zero]
    exact hObj ▸ iInf₂_le w hwP

/-- **Section 4.1, Case 2 `po4OptEReal` bridge**: identifies the reduced `(QP1EQC)` from
`qsic_case2_nullspace_qp1eqc` with `po4OptEReal` via `qp1eqc_optEReal_eq`. -/
theorem qsic_case2_eq_qp1eqc_po4OptEReal {n k : Type*} [Fintype n] [Fintype k]
    {P : Matrix n n ℝ} (hP : P.IsSymm) (p q : n → ℝ) (p₀ q₀ tStar : ℝ)
    {V : Matrix (n ⊕ Fin 2) k ℝ}
    (hNull : Matrix.IsNullspaceMatrix
      (Matrix.of fun (_ : Unit) j ↦ qsicHyperplaneVec p q tStar j) V) :
    let Abar := qsicLiftedAbar n
    let Pbar := qsicLiftedPbar P
    let pbar := qsicLiftedPvec p
    let y₀ := qsicParticularSol p q p₀ q₀ tStar
    po4OptEReal P p p₀ (tStar • P) q q₀ 1 0 1 0 0 (0 : Fin 0 → ℝ) 0 0 =
      po4OptEReal (Vᵀ * Abar * V) (Vᵀ *ᵥ (Abar *ᵥ y₀)) (Matrix.inhomogQuad Abar 0 0 y₀)
        (Vᵀ * Pbar * V) (Vᵀ *ᵥ (Pbar *ᵥ y₀ + pbar)) (Matrix.inhomogQuad Pbar pbar p₀ y₀)
        0 0 0 1 0 ![0, 0] ![1, -1] ![0, 0] := by
  intro Abar Pbar pbar y₀
  rw [qsic_case2_nullspace_qp1eqc hP p q p₀ q₀ tStar hNull, qp1eqc_optEReal_eq]

/-- Explicit `(n ⊕ Fin 2) × (n ⊕ Fin 1)` nullspace matrix `V` for the hyperplane row
`h = qsicHyperplaneVec p q tStar`. -/
def qsicNullspaceMatrix {n : Type*} [DecidableEq n] (p q : n → ℝ) (tStar : ℝ) :
    Matrix (n ⊕ Fin 2) (n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (1 : Matrix n n ℝ) 0
    (Matrix.of fun i j ↦ if i = 0 then 0 else 2 * (q j - tStar * p j))
    (Matrix.of fun i _ ↦ if i = 0 then 1 else tStar)

/-- Definitional expansion of `qsicNullspaceMatrix`. -/
lemma qsicNullspaceMatrix_def {n : Type*} [DecidableEq n] (p q : n → ℝ) (tStar : ℝ) :
    qsicNullspaceMatrix p q tStar =
      Matrix.fromBlocks (1 : Matrix n n ℝ) 0
        (Matrix.of fun i j ↦ if i = 0 then 0 else 2 * (q j - tStar * p j))
        (Matrix.of fun i _ ↦ if i = 0 then 1 else tStar) := rfl

/-- Entry evaluation for `qsicNullspaceMatrix`. -/
@[simp, grind =]
lemma qsicNullspaceMatrix_apply {n : Type*} [DecidableEq n] (p q : n → ℝ) (tStar : ℝ)
    (r : n ⊕ Fin 2) (c : n ⊕ Fin 1) :
    qsicNullspaceMatrix p q tStar r c =
      Matrix.fromBlocks (1 : Matrix n n ℝ) 0
        (Matrix.of fun i j ↦ if i = 0 then 0 else 2 * (q j - tStar * p j))
        (Matrix.of fun i _ ↦ if i = 0 then 1 else tStar) r c := rfl

/-- **Constructive nullspace basis witness**: `qsicNullspaceMatrix p q tStar` is a valid
`Matrix.IsNullspaceMatrix` for the hyperplane row `Matrix.of fun (_ : Unit) j ↦ h j`. -/
theorem qsic_explicit_nullspaceMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (p q : n → ℝ) (tStar : ℝ) :
    Matrix.IsNullspaceMatrix
      (Matrix.of fun (_ : Unit) j ↦ qsicHyperplaneVec p q tStar j)
      (qsicNullspaceMatrix p q tStar) := by
  rw [Matrix.isNullspaceMatrix_iff]
  refine ⟨?_, fun y hy ↦ ?_⟩
  · ext ⟨⟩ (j | j)
    · simp only [Matrix.mul_apply, Matrix.of_apply, qsicHyperplaneVec_apply,
        qsicNullspaceMatrix_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue]
      norm_num
    · simp only [Matrix.mul_apply, Matrix.of_apply, qsicHyperplaneVec_apply,
        qsicNullspaceMatrix_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_add, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
      norm_num
  · have hy_eq : (∑ i : n, 2 * (q i - tStar * p i) * y (Sum.inl i)) +
        tStar * y (Sum.inr 0) - y (Sum.inr 1) = 0 := by
      have h0 : ((Matrix.of fun (_ : Unit) j ↦ qsicHyperplaneVec p q tStar j) *ᵥ y) () = 0 := by
        rw [hy, Pi.zero_apply]
      simp only [mulVec, dotProduct, Matrix.of_apply, qsicHyperplaneVec_apply,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h0
      linarith
    refine ⟨Sum.elim (y ∘ Sum.inl) (fun _ ↦ y (Sum.inr 0)), ?_⟩
    ext (i | i)
    · simp only [mulVec, dotProduct, qsicNullspaceMatrix_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Matrix.one_apply,
        ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.comp_apply]
    · fin_cases i
      · simp [mulVec, dotProduct, Fintype.sum_sum_type]
      · simp only [Fin.isValue, mulVec, dotProduct, qsicNullspaceMatrix_apply,
          Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Sum.elim_inl,
          Function.comp_apply, Matrix.fromBlocks_apply₂₂, Sum.elim_inr, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton]
        change y (Sum.inr 1) =
          (∑ x : n, (if (1 : Fin 2) = 0 then 0 else 2 * (q x - tStar * p x)) * y (Sum.inl x)) +
            (if (1 : Fin 2) = 0 then 1 else tStar) * y (Sum.inr 0)
        simp only [Fin.reduceEq, ↓reduceIte]; linarith

end QSICCase2

end Papers.arxiv_2012_10327
