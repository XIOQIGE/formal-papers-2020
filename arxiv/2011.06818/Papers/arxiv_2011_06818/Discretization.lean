module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Khojasteh Salkuyeh, "A new iterative
   method for solving a class of two-by-two block complex linear systems", arXiv:2011.06818v2,
   https://arxiv.org/abs/2011.06818. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block

/-!
# Finite Element Discretization, Complex Reduction, and Block Preconditioners

Formalization of the discrete PDE-constrained optimal control formulation, the 3x3 saddle-point
KKT system, the equivalent 2x2 complex block reduction, and the real block-diagonal and
alternative indefinite preconditioners from `ASSS-Rev.tex`
(`arXiv:2011.06818v2`), proved under standard Lean axioms.

## Main declarations

- **Discrete optimal control and Galerkin bridge**: `ocpObjective`, `ocpConstraint`,
  `ocpLagrangian`, `IsOcpMinimizer`, `galerkin_posDef_mass_stiffness`.
- **3x3 KKT system and variational equivalence**: `kktMatrix`, `kktVec`, `kktRhs`,
  `kktSystem_iff_saddlePoint`, `isMinimizer_iff_kktSystem`, `eq_of_kktSystem_of_ocpObjective_le`,
  `isUnit_kktMatrix`, `existsUnique_kktSystem`.
- **2x2 complex block reduction**: `complexTwoBlockMatrix`, `complexTwoBlockRhs`,
  `kktSystem_iff_complexTwoBlock`, `isUnit_complexTwoBlockMatrix`, `existsUnique_complexTwoBlock`.
- **Real block-diagonal and alternative indefinite preconditioners**: `blockDiagBlock`,
  `isSymm_blockDiagBlock`, `posDef_blockDiagBlock`, `blockDiagPrecondReal`,
  `posDef_blockDiagPrecondReal`, `blockDiagPrecond`, `isHermitian_blockDiagPrecond`,
  `posDef_blockDiagPrecond`, `isUnit_blockDiagPrecond`, `altIndefPrecond`,
  `isHermitian_altIndefPrecond`, `isUnit_altIndefPrecond`.

## Source correspondence

- `ASSS-Rev.tex` (`arXiv:2011.06818v2`), Section 1: Eqs. (1)–(5).
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2011_06818

section Helpers

variable {I : Type*}

private lemma conjTranspose_map_ofReal_of_isSymm {A : Matrix I I ℝ} (hA : A.IsSymm) :
    (A.map Complex.ofReal)ᴴ = A.map Complex.ofReal := by ext i j; simp [hA.apply j i]

private lemma real_quad_nonneg_linear_eq_zero {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ t ^ 2 / 2 * a + t * b) : b = 0 := by
  by_contra hb; have ht := h (-(b / (a + 1)))
  have hneg : (-(b / (a + 1))) ^ 2 / 2 * a + (-(b / (a + 1))) * b =
      -(b ^ 2 * (a + 2)) / (2 * (a + 1) ^ 2) := by field_simp; ring
  have : -(b ^ 2 * (a + 2)) / (2 * (a + 1) ^ 2) < 0 := div_neg_of_neg_of_pos
    (neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero hb) (by linarith))) (by positivity)
  linarith

variable [Fintype I]

private lemma star_dotProduct_mulVec_eq (B : Matrix I I ℂ) (x y : I → ℂ) :
    star x ⬝ᵥ (B *ᵥ y) = star (Bᴴ *ᵥ x) ⬝ᵥ y := by
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
private lemma star_dotProduct_comm_re (x y : I → ℂ) :
    Complex.re (star x ⬝ᵥ y) = Complex.re (star y ⬝ᵥ x) := by
  rw [← show star (star x ⬝ᵥ y) = star y ⬝ᵥ x from by
      rw [star_dotProduct, star_star, dotProduct_comm], Complex.star_def, Complex.conj_re]
private lemma complexQuadForm_real_smul (M : Matrix I I ℝ) (t : ℝ) (x : I → ℂ) :
    Matrix.complexQuadForm M ((t : ℂ) • x) = t ^ 2 * Matrix.complexQuadForm M x := by
  rw [Matrix.complexQuadForm_def, Matrix.complexQuadForm_def, star_smul, mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; ring
private lemma complexQuadForm_diff_expand {M : Matrix I I ℝ} (hM : M.IsSymm) (a b : I → ℂ) :
    Matrix.complexQuadForm M b - Matrix.complexQuadForm M a = Matrix.complexQuadForm M (b - a) +
      2 * Complex.re (star (b - a) ⬝ᵥ ((M.map Complex.ofReal) *ᵥ a)) := by
  rw [Matrix.complexQuadForm_def, Matrix.complexQuadForm_def, Matrix.complexQuadForm_def]
  have hcross : Complex.re (star a ⬝ᵥ ((M.map Complex.ofReal) *ᵥ (b - a))) =
      Complex.re (star (b - a) ⬝ᵥ ((M.map Complex.ofReal) *ᵥ a)) := by
    rw [star_dotProduct_mulVec_eq, conjTranspose_map_ofReal_of_isSymm hM, star_dotProduct_comm_re]
  conv_lhs => rw [(add_sub_cancel a b).symm, star_add, mulVec_add, add_dotProduct, dotProduct_add,
      dotProduct_add]
  simp only [Complex.add_re]; linarith
private lemma re_star_dotProduct_mulVec_conj {M K : Matrix I I ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (ω : ℝ) (p h : I → ℂ) :
    Complex.re (star p ⬝ᵥ ((Complex.I * (ω : ℂ)) • ((M.map Complex.ofReal) *ᵥ h) +
        (K.map Complex.ofReal) *ᵥ h)) = Complex.re (star h ⬝ᵥ
      (((K.map Complex.ofReal) - (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)) *ᵥ p)) := by
  let B := (K.map Complex.ofReal) + (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)
  have hB : B *ᵥ h = (Complex.I * (ω : ℂ)) • ((M.map Complex.ofReal) *ᵥ h) +
      (K.map Complex.ofReal) *ᵥ h := by rw [add_mulVec, smul_mulVec, add_comm]
  have hB_conj : Bᴴ = (K.map Complex.ofReal) - (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal) := by
    simp only [B, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      conjTranspose_map_ofReal_of_isSymm hK, conjTranspose_map_ofReal_of_isSymm hM]
    rw [show star (Complex.I * (ω : ℂ)) = -(Complex.I * (ω : ℂ)) from by simp [mul_comm],
      neg_smul, sub_eq_add_neg]
  rw [← hB, star_dotProduct_mulVec_eq, hB_conj, star_dotProduct_comm_re]
private lemma inv_mulVec_cancel_left_of_isUnit [DecidableEq I] {A : Matrix I I ℂ} (hA : IsUnit A)
    (v : I → ℂ) : A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]
private lemma existsUnique_mulVec_of_isUnit {J : Type*} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℂ} (hA : IsUnit A) (b : J → ℂ) : ∃! x : J → ℂ, A *ᵥ x = b :=
  ⟨A⁻¹ *ᵥ b, inv_mulVec_cancel_left_of_isUnit hA _, fun _ hx ↦
    (Matrix.mulVec_injective_iff_isUnit.mpr hA)
      (hx.trans (inv_mulVec_cancel_left_of_isUnit hA _).symm)⟩

end Helpers

/-! ### 1. Discrete Optimal Control Problem and Galerkin Bridge -/

section OcpFintype

variable {I : Type*} [Fintype I]

/-- Discrete optimal control objective `(1 / 2) * ‖y - y_d‖_M^2 + (ν / 2) * ‖u‖_M^2`. -/
noncomputable def ocpObjective (M : Matrix I I ℝ) (ν : ℝ) (y_bar_d y_bar u_bar : I → ℂ) : ℝ :=
  (1 / 2 : ℝ) * Complex.re (star (y_bar - y_bar_d) ⬝ᵥ
      ((M.map Complex.ofReal) *ᵥ (y_bar - y_bar_d))) +
    (ν / 2 : ℝ) * Complex.re (star u_bar ⬝ᵥ ((M.map Complex.ofReal) *ᵥ u_bar))

theorem ocpObjective_def (M : Matrix I I ℝ) (ν : ℝ) (y_bar_d y_bar u_bar : I → ℂ) :
    ocpObjective M ν y_bar_d y_bar u_bar = (1 / 2 : ℝ) * Complex.re (star (y_bar - y_bar_d) ⬝ᵥ
        ((M.map Complex.ofReal) *ᵥ (y_bar - y_bar_d))) +
      (ν / 2 : ℝ) * Complex.re (star u_bar ⬝ᵥ ((M.map Complex.ofReal) *ᵥ u_bar)) := rfl

/-- Expression of `ocpObjective` in terms of `Matrix.complexQuadForm`. -/
theorem ocpObjective_eq_complexQuadForm (M : Matrix I I ℝ) (ν : ℝ) (y_bar_d y_bar u_bar : I → ℂ) :
    ocpObjective M ν y_bar_d y_bar u_bar = (1 / 2 : ℝ) * Matrix.complexQuadForm M (y_bar - y_bar_d)
      + (ν / 2 : ℝ) * Matrix.complexQuadForm M u_bar := by
  rw [ocpObjective_def, Matrix.complexQuadForm_def, Matrix.complexQuadForm_def]

/-- Nonnegativity of `ocpObjective` when `M` is positive semidefinite and `0 ≤ ν`. -/
theorem ocpObjective_nonneg {M : Matrix I I ℝ} (hM : M.PosSemidef) {ν : ℝ} (hν : 0 ≤ ν)
    (y_bar_d y_bar u_bar : I → ℂ) : 0 ≤ ocpObjective M ν y_bar_d y_bar u_bar := by
  rw [ocpObjective_eq_complexQuadForm]
  exact add_nonneg (mul_nonneg (by norm_num) (hM.complexQuadForm_nonneg _))
    (mul_nonneg (div_nonneg hν (by norm_num)) (hM.complexQuadForm_nonneg _))

/-- Discretized state equation `(i ω M + K) y = M u`. -/
def ocpConstraint (M K : Matrix I I ℝ) (ω : ℝ) (y_bar u_bar : I → ℂ) : Prop :=
  (Complex.I * (ω : ℂ)) • ((M.map Complex.ofReal) *ᵥ y_bar) + (K.map Complex.ofReal) *ᵥ y_bar =
    (M.map Complex.ofReal) *ᵥ u_bar

theorem ocpConstraint_def (M K : Matrix I I ℝ) (ω : ℝ) (y_bar u_bar : I → ℂ) :
    ocpConstraint M K ω y_bar u_bar ↔ (Complex.I * (ω : ℂ)) • ((M.map Complex.ofReal) *ᵥ y_bar) +
      (K.map Complex.ofReal) *ᵥ y_bar = (M.map Complex.ofReal) *ᵥ u_bar := Iff.rfl
@[simp] theorem ocpConstraint_iff (M K : Matrix I I ℝ) (ω : ℝ) (y_bar u_bar : I → ℂ) :
    ocpConstraint M K ω y_bar u_bar ↔
      ((K.map Complex.ofReal) + (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)) *ᵥ y_bar -
        (M.map Complex.ofReal) *ᵥ u_bar = 0 := by
  rw [ocpConstraint_def, add_mulVec, smul_mulVec, sub_eq_zero, add_comm]

/-- The zero state-control pair satisfies `ocpConstraint`. -/
theorem ocpConstraint_zero (M K : Matrix I I ℝ) (ω : ℝ) : ocpConstraint M K ω 0 0 := by simp

/-- Complex Lagrangian for the discrete optimal control problem. -/
noncomputable def ocpLagrangian (M K : Matrix I I ℝ) (ν ω : ℝ)
    (y_bar_d y_bar u_bar p_bar : I → ℂ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * (star (y_bar - y_bar_d) ⬝ᵥ
      ((M.map Complex.ofReal) *ᵥ (y_bar - y_bar_d))) +
    ((ν / 2 : ℝ) : ℂ) * (star u_bar ⬝ᵥ ((M.map Complex.ofReal) *ᵥ u_bar)) +
    star p_bar ⬝ᵥ ((Complex.I * (ω : ℂ)) • ((M.map Complex.ofReal) *ᵥ y_bar) +
      (K.map Complex.ofReal) *ᵥ y_bar - (M.map Complex.ofReal) *ᵥ u_bar)

theorem ocpLagrangian_def (M K : Matrix I I ℝ) (ν ω : ℝ) (y_bar_d y_bar u_bar p_bar : I → ℂ) :
    ocpLagrangian M K ν ω y_bar_d y_bar u_bar p_bar = ((1 / 2 : ℝ) : ℂ) *
      (star (y_bar - y_bar_d) ⬝ᵥ ((M.map Complex.ofReal) *ᵥ (y_bar - y_bar_d))) +
      ((ν / 2 : ℝ) : ℂ) * (star u_bar ⬝ᵥ ((M.map Complex.ofReal) *ᵥ u_bar)) +
      star p_bar ⬝ᵥ ((Complex.I * (ω : ℂ)) • ((M.map Complex.ofReal) *ᵥ y_bar) +
        (K.map Complex.ofReal) *ᵥ y_bar - (M.map Complex.ofReal) *ᵥ u_bar) := rfl

/-- Real part of `ocpLagrangian` decomposed into `ocpObjective` plus constraint pairing. -/
theorem ocpLagrangian_re (M K : Matrix I I ℝ) (ν ω : ℝ) (y_bar_d y_bar u_bar p_bar : I → ℂ) :
    (ocpLagrangian M K ν ω y_bar_d y_bar u_bar p_bar).re = ocpObjective M ν y_bar_d y_bar u_bar +
      Complex.re (star p_bar ⬝ᵥ ((Complex.I * (ω : ℂ)) • ((M.map Complex.ofReal) *ᵥ y_bar) +
        (K.map Complex.ofReal) *ᵥ y_bar - (M.map Complex.ofReal) *ᵥ u_bar)) := by
  rw [ocpLagrangian_def, ocpObjective_def]; simp only [Complex.add_re, Complex.re_ofReal_mul]

/-- On feasible pairs and symmetric `M`, `ocpLagrangian` equals `(ocpObjective : ℂ)`. -/
theorem ocpLagrangian_eq_ofReal_ocpObjective_of_ocpConstraint {M K : Matrix I I ℝ}
    (hM : M.IsSymm) (ν ω : ℝ) {y_bar_d y_bar u_bar : I → ℂ} (hc : ocpConstraint M K ω y_bar u_bar)
    (p_bar : I → ℂ) : ocpLagrangian M K ν ω y_bar_d y_bar u_bar p_bar =
      ((ocpObjective M ν y_bar_d y_bar u_bar : ℝ) : ℂ) := by
  rw [ocpLagrangian_def, ocpObjective_eq_complexQuadForm,
    sub_eq_zero.mpr ((ocpConstraint_def M K ω y_bar u_bar).mp hc), dotProduct_zero, add_zero,
    hM.star_dotProduct_map_ofReal_mulVec_eq_ofReal, hM.star_dotProduct_map_ofReal_mulVec_eq_ofReal]
  push_cast; ring

/-- On feasible pairs, the real part of `ocpLagrangian` equals `ocpObjective`. -/
theorem ocpLagrangian_re_eq_ocpObjective_of_ocpConstraint {M K : Matrix I I ℝ} (ν ω : ℝ)
    {y_bar_d y_bar u_bar : I → ℂ} (hc : ocpConstraint M K ω y_bar u_bar) (p_bar : I → ℂ) :
    (ocpLagrangian M K ν ω y_bar_d y_bar u_bar p_bar).re =
      ocpObjective M ν y_bar_d y_bar u_bar := by
  rw [ocpLagrangian_re, sub_eq_zero.mpr ((ocpConstraint_def M K ω y_bar u_bar).mp hc),
    dotProduct_zero, Complex.zero_re, add_zero]

/-- Global feasible minimizer of the discrete optimal control problem. -/
def IsOcpMinimizer (M K : Matrix I I ℝ) (ν ω : ℝ) (y_bar_d y_bar u_bar : I → ℂ) : Prop :=
  ocpConstraint M K ω y_bar u_bar ∧ ∀ y' u' : I → ℂ, ocpConstraint M K ω y' u' →
    ocpObjective M ν y_bar_d y_bar u_bar ≤ ocpObjective M ν y_bar_d y' u'

theorem isOcpMinimizer_def (M K : Matrix I I ℝ) (ν ω : ℝ) (y_bar_d y_bar u_bar : I → ℂ) :
    IsOcpMinimizer M K ν ω y_bar_d y_bar u_bar ↔ ocpConstraint M K ω y_bar u_bar ∧
      ∀ y' u' : I → ℂ, ocpConstraint M K ω y' u' →
        ocpObjective M ν y_bar_d y_bar u_bar ≤ ocpObjective M ν y_bar_d y' u' := Iff.rfl

end OcpFintype

/-- Bridge from an abstract Galerkin finite element space `(V, H, ι, a, Φ)` to positive definite
mass and stiffness matrices `Matrix.gramMass ι Φ` and `Matrix.galerkinStiffness a Φ`. -/
theorem galerkin_posDef_mass_stiffness {I V H : Type*} [Finite I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →ₗ[ℝ] H) (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Φ : I → V) (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.domRestrict (Submodule.span ℝ (Set.range Φ))))
    (hsym : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a u v = a v u)
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ w ∈ Submodule.span ℝ (Set.range Φ), α * ‖w‖ ^ 2 ≤ a w w) :
    (Matrix.gramMass ι Φ).PosDef ∧ (Matrix.galerkinStiffness a Φ).PosDef :=
  ⟨Matrix.posDef_gramMass hli hinj, Matrix.posDef_galerkinStiffness hli hsym hα hcoer⟩

/-! ### 2. 3x3 KKT System and Variational Equivalence -/

section KKTDefs

variable {I : Type*}

/-- The 3x3 block complex KKT saddle-point matrix on `Fin 3 × I`. -/
noncomputable def kktMatrix (M K : Matrix I I ℝ) (ν ω : ℝ) : Matrix (Fin 3 × I) (Fin 3 × I) ℂ :=
  Matrix.of fun (r, i) (c, j) ↦ match r, c with
    | 0, 0 => (M i j : ℂ) | 0, 1 => 0 | 0, 2 => (K i j : ℂ) - Complex.I * (ω : ℂ) * (M i j : ℂ)
    | 1, 0 => 0 | 1, 1 => (ν : ℂ) * (M i j : ℂ) | 1, 2 => -(M i j : ℂ)
    | 2, 0 => (K i j : ℂ) + Complex.I * (ω : ℂ) * (M i j : ℂ) | 2, 1 => -(M i j : ℂ) | 2, 2 => 0

theorem kktMatrix_def (M K : Matrix I I ℝ) (ν ω : ℝ) : kktMatrix M K ν ω =
    Matrix.of fun (r, i) (c, j) ↦ match r, c with
      | 0, 0 => (M i j : ℂ) | 0, 1 => 0 | 0, 2 => (K i j : ℂ) - Complex.I * (ω : ℂ) * (M i j : ℂ)
      | 1, 0 => 0 | 1, 1 => (ν : ℂ) * (M i j : ℂ) | 1, 2 => -(M i j : ℂ)
      | 2, 0 => (K i j : ℂ) + Complex.I * (ω : ℂ) * (M i j : ℂ) | 2, 1 => -(M i j : ℂ)
      | 2, 2 => 0 := rfl
@[simp] theorem kktMatrix_apply (M K : Matrix I I ℝ) (ν ω : ℝ) (r c : Fin 3) (i j : I) :
    kktMatrix M K ν ω (r, i) (c, j) = match r, c with
      | 0, 0 => (M i j : ℂ) | 0, 1 => 0 | 0, 2 => (K i j : ℂ) - Complex.I * (ω : ℂ) * (M i j : ℂ)
      | 1, 0 => 0 | 1, 1 => (ν : ℂ) * (M i j : ℂ) | 1, 2 => -(M i j : ℂ)
      | 2, 0 => (K i j : ℂ) + Complex.I * (ω : ℂ) * (M i j : ℂ) | 2, 1 => -(M i j : ℂ)
      | 2, 2 => 0 := rfl

/-- Concatenate three vectors `y_bar u_bar p_bar : I → ℂ` into a `Fin 3 × I` KKT vector. -/
def kktVec (y_bar u_bar p_bar : I → ℂ) : Fin 3 × I → ℂ
  | (0, i) => y_bar i | (1, i) => u_bar i | (2, i) => p_bar i

theorem kktVec_def (y_bar u_bar p_bar : I → ℂ) : kktVec y_bar u_bar p_bar = fun (r, i) ↦
    match r with | 0 => y_bar i | 1 => u_bar i | 2 => p_bar i := by
  ext ⟨r, i⟩; fin_cases r <;> rfl

@[simp] theorem kktVec_apply_0 (y u p : I → ℂ) (i : I) : kktVec y u p (0, i) = y i := rfl
@[simp] theorem kktVec_apply_1 (y u p : I → ℂ) (i : I) : kktVec y u p (1, i) = u i := rfl
@[simp] theorem kktVec_apply_2 (y u p : I → ℂ) (i : I) : kktVec y u p (2, i) = p i := rfl

/-- Every vector on `Fin 3 × I` decomposes as `kktVec` of its three block components. -/
theorem kktVec_surjective (v : Fin 3 × I → ℂ) :
    kktVec (fun i ↦ v (0, i)) (fun i ↦ v (1, i)) (fun i ↦ v (2, i)) = v := by
  ext ⟨r, i⟩; fin_cases r <;> rfl

end KKTDefs

section KKTFintype

variable {I : Type*} [Fintype I]

/-- Right-hand side vector `(Mℂ *ᵥ y_bar_d; 0; 0)` of the 3x3 KKT system. -/
noncomputable def kktRhs (M : Matrix I I ℝ) (y_bar_d : I → ℂ) : Fin 3 × I → ℂ
  | (0, i) => ((M.map Complex.ofReal) *ᵥ y_bar_d) i | (1, _) => 0 | (2, _) => 0

theorem kktRhs_def (M : Matrix I I ℝ) (y_bar_d : I → ℂ) : kktRhs M y_bar_d = fun (r, i) ↦
    match r with | 0 => ((M.map Complex.ofReal) *ᵥ y_bar_d) i | 1 => 0 | 2 => 0 := by
  ext ⟨r, i⟩; fin_cases r <;> rfl

@[simp] theorem kktRhs_apply_0 (M : Matrix I I ℝ) (y_bar_d : I → ℂ) (i : I) :
    kktRhs M y_bar_d (0, i) = ((M.map Complex.ofReal) *ᵥ y_bar_d) i := rfl
@[simp] theorem kktRhs_apply_1 (M : Matrix I I ℝ) (y_bar_d : I → ℂ) (i : I) :
    kktRhs M y_bar_d (1, i) = 0 := rfl
@[simp] theorem kktRhs_apply_2 (M : Matrix I I ℝ) (y_bar_d : I → ℂ) (i : I) :
    kktRhs M y_bar_d (2, i) = 0 := rfl
@[simp] theorem kktRhs_zero (M : Matrix I I ℝ) : kktRhs M 0 = 0 := by
  ext ⟨r, i⟩; fin_cases r <;> simp

/-- Blockwise characterization of the 3x3 KKT linear system. -/
theorem kktMatrix_mulVec_kktVec_eq_kktRhs_iff (M K : Matrix I I ℝ) (ν ω : ℝ)
    (y_bar_d y_bar u_bar p_bar : I → ℂ) :
    kktMatrix M K ν ω *ᵥ kktVec y_bar u_bar p_bar = kktRhs M y_bar_d ↔
      ((M.map Complex.ofReal) *ᵥ y_bar +
        ((K.map Complex.ofReal) - (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)) *ᵥ p_bar =
          (M.map Complex.ofReal) *ᵥ y_bar_d) ∧
      ((ν : ℂ) • ((M.map Complex.ofReal) *ᵥ u_bar) - (M.map Complex.ofReal) *ᵥ p_bar = 0) ∧
      (((K.map Complex.ofReal) + (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)) *ᵥ y_bar -
        (M.map Complex.ofReal) *ᵥ u_bar = 0) := by
  have hr : (∀ i, (kktMatrix M K ν ω *ᵥ kktVec y_bar u_bar p_bar) (0, i) = ((M.map Complex.ofReal)
      *ᵥ y_bar + ((K.map Complex.ofReal) - (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)) *ᵥ
        p_bar) i) ∧ (∀ i, (kktMatrix M K ν ω *ᵥ kktVec y_bar u_bar p_bar) (1, i) = ((ν : ℂ) •
      ((M.map Complex.ofReal) *ᵥ u_bar) - (M.map Complex.ofReal) *ᵥ p_bar) i) ∧ (∀ i,
      (kktMatrix M K ν ω *ᵥ kktVec y_bar u_bar p_bar) (2, i) = (((K.map Complex.ofReal) +
      (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)) *ᵥ y_bar - (M.map Complex.ofReal) *ᵥ
        u_bar) i) := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, sub_mul,
        Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib, ← sub_eq_add_neg,
        Finset.mul_sum, mul_assoc]
  rw [funext_iff]; refine ⟨fun h ↦ ⟨funext fun i ↦ by simpa [hr.1 i] using h (0, i),
      funext fun i ↦ by simpa [hr.2.1 i] using h (1, i),
      funext fun i ↦ by simpa [hr.2.2 i] using h (2, i)⟩,
    fun ⟨h0, h1, h2⟩ ⟨r, i⟩ ↦ by fin_cases r <;> dsimp <;>
      [rw [hr.1 i, h0]; (rw [hr.2.1 i, h1]; rfl); (rw [hr.2.2 i, h2]; rfl)]⟩

private lemma ocpLagrangian_re_sub {M K : Matrix I I ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    (ν ω : ℝ) (y_bar_d y_bar u_bar p_bar y' u' : I → ℂ) :
    (ocpLagrangian M K ν ω y_bar_d y' u' p_bar).re -
      (ocpLagrangian M K ν ω y_bar_d y_bar u_bar p_bar).re =
      (1 / 2 : ℝ) * Matrix.complexQuadForm M (y' - y_bar) +
        (ν / 2 : ℝ) * Matrix.complexQuadForm M (u' - u_bar) +
        Complex.re (star (y' - y_bar) ⬝ᵥ ((M.map Complex.ofReal) *ᵥ (y_bar - y_bar_d) +
          ((K.map Complex.ofReal) - (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)) *ᵥ p_bar)) +
        Complex.re (star (u' - u_bar) ⬝ᵥ ((ν : ℂ) • ((M.map Complex.ofReal) *ᵥ u_bar) -
          (M.map Complex.ofReal) *ᵥ p_bar)) := by
  rw [ocpLagrangian_re, ocpLagrangian_re, ocpObjective_eq_complexQuadForm,
    ocpObjective_eq_complexQuadForm]
  have hy := complexQuadForm_diff_expand hM (y_bar - y_bar_d) (y' - y_bar_d)
  rw [show (y' - y_bar_d) - (y_bar - y_bar_d) = y' - y_bar from by abel] at hy
  have hnu_q : ν / 2 * Matrix.complexQuadForm M u' - ν / 2 * Matrix.complexQuadForm M u_bar =
      ν / 2 * Matrix.complexQuadForm M (u' - u_bar) +
        ν * Complex.re (star (u' - u_bar) ⬝ᵥ ((M.map Complex.ofReal) *ᵥ u_bar)) := by
    rw [← mul_sub, complexQuadForm_diff_expand hM u_bar u']; ring
  have hp : Complex.re (star p_bar ⬝ᵥ ((Complex.I * (ω : ℂ)) • ((M.map Complex.ofReal) *ᵥ y') +
      (K.map Complex.ofReal) *ᵥ y' - (M.map Complex.ofReal) *ᵥ u')) -
      Complex.re (star p_bar ⬝ᵥ ((Complex.I * (ω : ℂ)) • ((M.map Complex.ofReal) *ᵥ y_bar) +
        (K.map Complex.ofReal) *ᵥ y_bar - (M.map Complex.ofReal) *ᵥ u_bar)) =
      Complex.re (star (y' - y_bar) ⬝ᵥ (((K.map Complex.ofReal) -
        (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)) *ᵥ p_bar)) -
      Complex.re (star (u' - u_bar) ⬝ᵥ ((M.map Complex.ofReal) *ᵥ p_bar)) := by
    rw [← Complex.sub_re, ← dotProduct_sub, show ((Complex.I * (ω : ℂ)) •
        ((M.map Complex.ofReal) *ᵥ y') + (K.map Complex.ofReal) *ᵥ y' -
          (M.map Complex.ofReal) *ᵥ u') - ((Complex.I * (ω : ℂ)) • ((M.map Complex.ofReal) *ᵥ
            y_bar) + (K.map Complex.ofReal) *ᵥ y_bar - (M.map Complex.ofReal) *ᵥ u_bar) =
        ((Complex.I * (ω : ℂ)) • ((M.map Complex.ofReal) *ᵥ (y' - y_bar)) +
          (K.map Complex.ofReal) *ᵥ (y' - y_bar)) - (M.map Complex.ofReal) *ᵥ (u' - u_bar) from by
        simp only [mulVec_sub, smul_sub]; abel, dotProduct_sub, Complex.sub_re,
      re_star_dotProduct_mulVec_conj hM hK ω p_bar (y' - y_bar)]
    congr 1; rw [star_dotProduct_mulVec_eq (M.map Complex.ofReal),
      conjTranspose_map_ofReal_of_isSymm hM, star_dotProduct_comm_re]
  have hnu : Complex.re (star (u' - u_bar) ⬝ᵥ
      ((ν : ℂ) • ((M.map Complex.ofReal) *ᵥ u_bar) - (M.map Complex.ofReal) *ᵥ p_bar)) =
      ν * Complex.re (star (u' - u_bar) ⬝ᵥ ((M.map Complex.ofReal) *ᵥ u_bar)) -
      Complex.re (star (u' - u_bar) ⬝ᵥ ((M.map Complex.ofReal) *ᵥ p_bar)) := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
  rw [dotProduct_add, Complex.add_re, hnu]; linarith [hy, hnu_q, hp]

private lemma ocpLagrangian_re_sub_smul {M K : Matrix I I ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    (ν ω : ℝ) (y_bar_d y_bar u_bar p_bar dy du : I → ℂ) (t : ℝ) :
    (ocpLagrangian M K ν ω y_bar_d (y_bar + (t : ℂ) • dy) (u_bar + (t : ℂ) • du) p_bar).re -
      (ocpLagrangian M K ν ω y_bar_d y_bar u_bar p_bar).re =
      t ^ 2 / 2 * (Matrix.complexQuadForm M dy + ν * Matrix.complexQuadForm M du) + t *
        (Complex.re (star dy ⬝ᵥ ((M.map Complex.ofReal) *ᵥ (y_bar - y_bar_d) +
          ((K.map Complex.ofReal) - (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)) *ᵥ p_bar)) +
        Complex.re (star du ⬝ᵥ ((ν : ℂ) • ((M.map Complex.ofReal) *ᵥ u_bar) -
          (M.map Complex.ofReal) *ᵥ p_bar))) := by
  have hsub := ocpLagrangian_re_sub hM hK ν ω y_bar_d y_bar u_bar p_bar
    (y_bar + (t : ℂ) • dy) (u_bar + (t : ℂ) • du)
  simp only [add_sub_cancel_left, complexQuadForm_real_smul, star_smul, smul_dotProduct,
    smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul] at hsub; linarith

/-- **Saddle-point equivalence for the KKT system**: for positive semidefinite `M`, symmetric `K`,
and `0 ≤ ν`, `(y_bar, u_bar, p_bar)` solves the KKT system iff it is a saddle point of
`(ocpLagrangian ...).re`. -/
theorem kktSystem_iff_saddlePoint {M K : Matrix I I ℝ} (hM : M.PosSemidef) (hK : K.IsSymm)
    {ν : ℝ} (hν : 0 ≤ ν) (ω : ℝ) (y_bar_d y_bar u_bar p_bar : I → ℂ) :
    kktMatrix M K ν ω *ᵥ kktVec y_bar u_bar p_bar = kktRhs M y_bar_d ↔
      ∀ y' u' p' : I → ℂ,
        (ocpLagrangian M K ν ω y_bar_d y_bar u_bar p').re ≤
          (ocpLagrangian M K ν ω y_bar_d y_bar u_bar p_bar).re ∧
        (ocpLagrangian M K ν ω y_bar_d y_bar u_bar p_bar).re ≤
          (ocpLagrangian M K ν ω y_bar_d y' u' p_bar).re := by
  have hMs := hM.isHermitian.isSymm; rw [kktMatrix_mulVec_kktVec_eq_kktRhs_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩ y' u' p'
    refine ⟨by rw [ocpLagrangian_re, ocpLagrangian_re,
      show (Complex.I * (ω : ℂ)) • ((M.map Complex.ofReal) *ᵥ y_bar) + (K.map Complex.ofReal) *ᵥ
        y_bar - (M.map Complex.ofReal) *ᵥ u_bar = 0 from by
        rw [add_mulVec, smul_mulVec, add_comm] at h2; exact h2,
      dotProduct_zero, dotProduct_zero], ?_⟩
    have hsub := ocpLagrangian_re_sub hMs hK ν ω y_bar_d y_bar u_bar p_bar y' u'
    rw [show (M.map Complex.ofReal) *ᵥ (y_bar - y_bar_d) + ((K.map Complex.ofReal) -
        (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)) *ᵥ p_bar = 0 from by
      rw [mulVec_sub, ← sub_eq_zero.mpr h0]; abel, h1, dotProduct_zero, dotProduct_zero,
      Complex.zero_re, add_zero, add_zero] at hsub
    have := add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (hM.complexQuadForm_nonneg (y' - y_bar)))
      (mul_nonneg (div_nonneg hν (by norm_num : (0 : ℝ) ≤ 2))
      (hM.complexQuadForm_nonneg (u' - u_bar))); linarith
  · intro hsad
    let r := (Complex.I * (ω : ℂ)) • ((M.map Complex.ofReal) *ᵥ y_bar) +
      (K.map Complex.ofReal) *ᵥ y_bar - (M.map Complex.ofReal) *ᵥ u_bar
    have hr0 : r = 0 := by
      have hp := (hsad y_bar u_bar (p_bar + r)).1
      rw [ocpLagrangian_re, ocpLagrangian_re, star_add, add_dotProduct, Complex.add_re] at hp
      have hr_le : Complex.re (star r ⬝ᵥ r) ≤ 0 := by linarith
      rw [Matrix.star_dotProduct_self_eq_ofReal_complexNormSq, Complex.ofReal_re] at hr_le
      exact Matrix.complexNormSq_eq_zero_iff.mp (le_antisymm hr_le (Matrix.complexNormSq_nonneg r))
    let g₁ := (M.map Complex.ofReal) *ᵥ (y_bar - y_bar_d) +
      ((K.map Complex.ofReal) - (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)) *ᵥ p_bar
    let g₂ := (ν : ℂ) • ((M.map Complex.ofReal) *ᵥ u_bar) - (M.map Complex.ofReal) *ᵥ p_bar
    have hg1 : g₁ = 0 := Matrix.complexNormSq_eq_zero_iff.mp <|
      real_quad_nonneg_linear_eq_zero (hM.complexQuadForm_nonneg g₁) fun t ↦ by
        have := (hsad (y_bar + (t : ℂ) • g₁) u_bar p_bar).2
        have hs := ocpLagrangian_re_sub_smul hMs hK ν ω y_bar_d y_bar u_bar p_bar g₁ 0 t
        simp only [smul_zero, add_zero, Matrix.complexQuadForm_zero_vec, mul_zero, star_zero,
          zero_dotProduct, Complex.zero_re] at hs
        change _ = t ^ 2 / 2 * Matrix.complexQuadForm M g₁ + t * Complex.re (star g₁ ⬝ᵥ g₁) at hs
        rw [Matrix.star_dotProduct_self_eq_ofReal_complexNormSq, Complex.ofReal_re] at hs; linarith
    have hg2 : g₂ = 0 := Matrix.complexNormSq_eq_zero_iff.mp <|
      real_quad_nonneg_linear_eq_zero (mul_nonneg hν (hM.complexQuadForm_nonneg g₂)) fun t ↦ by
        have := (hsad y_bar (u_bar + (t : ℂ) • g₂) p_bar).2
        have hs := ocpLagrangian_re_sub_smul hMs hK ν ω y_bar_d y_bar u_bar p_bar 0 g₂ t
        simp only [smul_zero, add_zero, Matrix.complexQuadForm_zero_vec, zero_add, star_zero,
          zero_dotProduct, Complex.zero_re] at hs
        change _ = t ^ 2 / 2 * (ν * Matrix.complexQuadForm M g₂) +
          t * Complex.re (star g₂ ⬝ᵥ g₂) at hs
        rw [Matrix.star_dotProduct_self_eq_ofReal_complexNormSq, Complex.ofReal_re] at hs; linarith
    refine ⟨?_, hg2, by simpa [r, add_mulVec, smul_mulVec, add_comm] using hr0⟩
    calc _ = g₁ + (M.map Complex.ofReal) *ᵥ y_bar_d := by simp only [g₁, mulVec_sub]; abel
      _ = (M.map Complex.ofReal) *ᵥ y_bar_d := by rw [hg1, zero_add]

/-- **Variational equivalence between the discrete optimal control problem and the KKT system**:
for `0 < ν`, positive definite `M`, and symmetric `K`, `(y_bar, u_bar)` is a minimizer of
`ocpObjective` iff there exists a multiplier `p_bar` solving the KKT system. -/
theorem isMinimizer_iff_kktSystem {M K : Matrix I I ℝ} (hM : M.PosDef) (hK : K.IsSymm)
    {ν : ℝ} (hν : 0 < ν) (ω : ℝ) (y_bar_d y_bar u_bar : I → ℂ) :
    IsOcpMinimizer M K ν ω y_bar_d y_bar u_bar ↔
      ∃ p_bar : I → ℂ, kktMatrix M K ν ω *ᵥ kktVec y_bar u_bar p_bar = kktRhs M y_bar_d := by
  classical
  have hMs := hM.isHermitian.isSymm; have hMC_unit := Matrix.isUnit_map_ofReal_iff.mpr hM.isUnit
  constructor
  · rintro ⟨hfeas, hmin⟩; refine ⟨(ν : ℂ) • u_bar, ?_⟩; rw [kktMatrix_mulVec_kktVec_eq_kktRhs_iff]
    have hrow2 := (ocpConstraint_iff M K ω y_bar u_bar).mp hfeas
    refine ⟨?_, by rw [mulVec_smul, sub_self], hrow2⟩
    let B := (K.map Complex.ofReal) + (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)
    let g := (M.map Complex.ofReal) *ᵥ (y_bar - y_bar_d) +
      ((K.map Complex.ofReal) - (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)) *ᵥ ((ν : ℂ) • u_bar)
    have hg : g = 0 := Matrix.complexNormSq_eq_zero_iff.mp <| by
      let k := (M.map Complex.ofReal)⁻¹ *ᵥ (B *ᵥ g)
      have hMk : (M.map Complex.ofReal) *ᵥ k = B *ᵥ g := inv_mulVec_cancel_left_of_isUnit hMC_unit _
      have hfeas_t : ∀ t : ℝ, ocpConstraint M K ω (y_bar + (t : ℂ) • g) (u_bar + (t : ℂ) • k) :=
        fun t ↦ (ocpConstraint_iff _ _ _ _ _).mpr <| by
          change B *ᵥ (y_bar + (t : ℂ) • g) - (M.map Complex.ofReal) *ᵥ (u_bar + (t : ℂ) • k) = 0
          rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]
          calc _ = (B *ᵥ y_bar - (M.map Complex.ofReal) *ᵥ u_bar) +
              (t : ℂ) • (B *ᵥ g - (M.map Complex.ofReal) *ᵥ k) := by rw [smul_sub]; abel
            _ = 0 := by rw [hrow2, hMk, sub_self, smul_zero, add_zero]
      have hcross : Complex.re (star k ⬝ᵥ ((M.map Complex.ofReal) *ᵥ u_bar)) = Complex.re
          (star g ⬝ᵥ (((K.map Complex.ofReal) - (Complex.I * (ω : ℂ)) •
            (M.map Complex.ofReal)) *ᵥ u_bar)) := by
        rw [star_dotProduct_mulVec_eq, conjTranspose_map_ofReal_of_isSymm hMs,
          star_dotProduct_comm_re, hMk]
        simpa [B, add_mulVec, smul_mulVec, add_comm] using
          re_star_dotProduct_mulVec_conj hMs hK ω u_bar g
      exact real_quad_nonneg_linear_eq_zero (add_nonneg (hM.posSemidef.complexQuadForm_nonneg g)
        (mul_nonneg hν.le (hM.posSemidef.complexQuadForm_nonneg k))) fun t ↦ by
        have := hmin (y_bar + (t : ℂ) • g) (u_bar + (t : ℂ) • k) (hfeas_t t)
        have hs := ocpLagrangian_re_sub_smul hMs hK ν ω y_bar_d y_bar u_bar 0 g k t
        rw [ocpLagrangian_re_eq_ocpObjective_of_ocpConstraint ν ω (hfeas_t t) 0,
          ocpLagrangian_re_eq_ocpObjective_of_ocpConstraint ν ω hfeas 0] at hs
        simp only [mulVec_zero, sub_zero, add_zero] at hs
        have hlin : Complex.re (star g ⬝ᵥ ((M.map Complex.ofReal) *ᵥ (y_bar - y_bar_d))) +
            Complex.re (star k ⬝ᵥ ((ν : ℂ) • ((M.map Complex.ofReal) *ᵥ u_bar))) =
            Matrix.complexNormSq g := by
          rw [dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hcross, ← Complex.re_ofReal_mul,
            ← smul_eq_mul (ν : ℂ), ← dotProduct_smul, ← mulVec_smul, ← Complex.add_re,
            ← dotProduct_add]
          change Complex.re (star g ⬝ᵥ g) = _
          rw [Matrix.star_dotProduct_self_eq_ofReal_complexNormSq, Complex.ofReal_re]
        rw [hlin] at hs; linarith
    calc _ = g + (M.map Complex.ofReal) *ᵥ y_bar_d := by simp only [g, mulVec_sub]; abel
      _ = (M.map Complex.ofReal) *ᵥ y_bar_d := by rw [hg, zero_add]
  · rintro ⟨p_bar, hkkt⟩
    have hrow := (kktMatrix_mulVec_kktVec_eq_kktRhs_iff M K ν ω y_bar_d y_bar u_bar p_bar).mp hkkt
    have hfeas := (ocpConstraint_iff M K ω y_bar u_bar).mpr hrow.2.2
    refine ⟨hfeas, fun y' u' hfeas' ↦ ?_⟩
    have hsad := (kktSystem_iff_saddlePoint hM.posSemidef hK hν.le ω
      y_bar_d y_bar u_bar p_bar).mp hkkt y' u' p_bar
    rw [ocpLagrangian_re_eq_ocpObjective_of_ocpConstraint ν ω hfeas p_bar,
      ocpLagrangian_re_eq_ocpObjective_of_ocpConstraint ν ω hfeas' p_bar] at hsad; exact hsad.2

/-- Strict uniqueness of the optimal control minimizer when `(y_bar, u_bar, p_bar)` solves KKT. -/
theorem eq_of_kktSystem_of_ocpObjective_le {M K : Matrix I I ℝ} (hM : M.PosDef) (hK : K.IsSymm)
    {ν : ℝ} (hν : 0 < ν) (ω : ℝ) {y_bar_d y_bar u_bar p_bar y' u' : I → ℂ}
    (hkkt : kktMatrix M K ν ω *ᵥ kktVec y_bar u_bar p_bar = kktRhs M y_bar_d)
    (hfeas' : ocpConstraint M K ω y' u')
    (hle : ocpObjective M ν y_bar_d y' u' ≤ ocpObjective M ν y_bar_d y_bar u_bar) :
    y' = y_bar ∧ u' = u_bar := by
  have hMs := hM.isHermitian.isSymm
  have hrow := (kktMatrix_mulVec_kktVec_eq_kktRhs_iff M K ν ω y_bar_d y_bar u_bar p_bar).mp hkkt
  have hsub := ocpLagrangian_re_sub hMs hK ν ω y_bar_d y_bar u_bar p_bar y' u'
  rw [ocpLagrangian_re_eq_ocpObjective_of_ocpConstraint ν ω
      ((ocpConstraint_iff M K ω y_bar u_bar).mpr hrow.2.2) p_bar,
    ocpLagrangian_re_eq_ocpObjective_of_ocpConstraint ν ω hfeas' p_bar,
    show (M.map Complex.ofReal) *ᵥ (y_bar - y_bar_d) + ((K.map Complex.ofReal) -
      (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)) *ᵥ p_bar = 0 from by
      rw [mulVec_sub, ← sub_eq_zero.mpr hrow.1]; abel, hrow.2.1, dotProduct_zero, dotProduct_zero,
    Complex.zero_re, add_zero, add_zero] at hsub
  have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (hM.posSemidef.complexQuadForm_nonneg (y' - y_bar))
  have := mul_nonneg (div_nonneg hν.le (by norm_num : (0 : ℝ) ≤ 2))
    (hM.posSemidef.complexQuadForm_nonneg (u' - u_bar))
  refine ⟨sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
  · by_contra hne; have := hM.complexQuadForm_pos hne; linarith
  · by_contra hne; have := hM.complexQuadForm_pos hne
    have : 0 < ν / 2 * Matrix.complexQuadForm M (u' - u_bar) := mul_pos (by linarith) this
    linarith

end KKTFintype

/-! ### 3. 2x2 Complex Reduction -/

section ComplexTwoBlockDefs

variable {I : Type*}

/-- The 2x2 complex block matrix `[[M, √ν (K - i ω M)], [√ν (K + i ω M), -M]]` on `I ⊕ I`. -/
noncomputable def complexTwoBlockMatrix (M K : Matrix I I ℝ) (ν ω : ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks (M.map Complex.ofReal)
    ((Real.sqrt ν : ℂ) • ((K.map Complex.ofReal) - (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)))
    ((Real.sqrt ν : ℂ) • ((K.map Complex.ofReal) + (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)))
    (-(M.map Complex.ofReal))

theorem complexTwoBlockMatrix_def (M K : Matrix I I ℝ) (ν ω : ℝ) : complexTwoBlockMatrix M K ν ω =
    Matrix.fromBlocks (M.map Complex.ofReal)
      ((Real.sqrt ν : ℂ) • (K.map Complex.ofReal - (Complex.I * (ω : ℂ)) • M.map Complex.ofReal))
      ((Real.sqrt ν : ℂ) • (K.map Complex.ofReal + (Complex.I * (ω : ℂ)) • M.map Complex.ofReal))
      (-(M.map Complex.ofReal)) := rfl
@[simp] theorem complexTwoBlockMatrix_apply_inl_inl (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    complexTwoBlockMatrix M K ν ω (Sum.inl i) (Sum.inl j) = (M i j : ℂ) := rfl
@[simp] theorem complexTwoBlockMatrix_apply_inl_inr (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    complexTwoBlockMatrix M K ν ω (Sum.inl i) (Sum.inr j) =
      (Real.sqrt ν : ℂ) * ((K i j : ℂ) - Complex.I * (ω : ℂ) * (M i j : ℂ)) := rfl
@[simp] theorem complexTwoBlockMatrix_apply_inr_inl (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    complexTwoBlockMatrix M K ν ω (Sum.inr i) (Sum.inl j) =
      (Real.sqrt ν : ℂ) * ((K i j : ℂ) + Complex.I * (ω : ℂ) * (M i j : ℂ)) := rfl
@[simp] theorem complexTwoBlockMatrix_apply_inr_inr (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    complexTwoBlockMatrix M K ν ω (Sum.inr i) (Sum.inr j) = -(M i j : ℂ) := rfl

end ComplexTwoBlockDefs

section ComplexTwoBlockFintype
variable {I : Type*} [Fintype I]

/-- Right-hand side vector `(Mℂ *ᵥ y_bar_d; 0)` of the 2x2 complex block system. -/
noncomputable def complexTwoBlockRhs (M : Matrix I I ℝ) (y_bar_d : I → ℂ) : I ⊕ I → ℂ :=
  Sum.elim ((M.map Complex.ofReal) *ᵥ y_bar_d) 0
theorem complexTwoBlockRhs_def (M : Matrix I I ℝ) (y_bar_d : I → ℂ) :
    complexTwoBlockRhs M y_bar_d = Sum.elim ((M.map Complex.ofReal) *ᵥ y_bar_d) 0 := rfl
@[simp] theorem complexTwoBlockRhs_inl (M : Matrix I I ℝ) (y_bar_d : I → ℂ) (i : I) :
    complexTwoBlockRhs M y_bar_d (Sum.inl i) = ((M.map Complex.ofReal) *ᵥ y_bar_d) i := rfl
@[simp] theorem complexTwoBlockRhs_inr (M : Matrix I I ℝ) (y_bar_d : I → ℂ) (i : I) :
    complexTwoBlockRhs M y_bar_d (Sum.inr i) = 0 := rfl

/-- Blockwise characterization of the 2x2 complex linear system. -/
theorem complexTwoBlock_mulVec_sumElim_iff (M K : Matrix I I ℝ) (ν ω : ℝ)
    (y_bar_d y_bar q_bar : I → ℂ) :
    complexTwoBlockMatrix M K ν ω *ᵥ Sum.elim y_bar q_bar = complexTwoBlockRhs M y_bar_d ↔
      ((M.map Complex.ofReal) *ᵥ y_bar + (Real.sqrt ν : ℂ) •
          (((K.map Complex.ofReal) - (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)) *ᵥ q_bar) =
          (M.map Complex.ofReal) *ᵥ y_bar_d) ∧
      ((Real.sqrt ν : ℂ) • (((K.map Complex.ofReal) +
          (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)) *ᵥ y_bar) -
        (M.map Complex.ofReal) *ᵥ q_bar = 0) := by
  rw [complexTwoBlockMatrix_def, complexTwoBlockRhs_def, Matrix.fromBlocks_mulVec,
    smul_mulVec, smul_mulVec, neg_mulVec, ← sub_eq_add_neg]
  refine ⟨fun h ↦ ⟨funext fun i ↦ by simpa using congrFun h (Sum.inl i),
      funext fun i ↦ by simpa using congrFun h (Sum.inr i)⟩,
    fun ⟨h0, h1⟩ ↦ by ext (i | i) <;> [simpa using congrFun h0 i; simpa using congrFun h1 i]⟩

/-- **Exact equivalence between the 3x3 KKT system and the 2x2 complex reduction**:
for `0 < ν` and positive definite `M`, `(y_bar, u_bar, p_bar)` solves the KKT system if and only
if `u_bar = (ν⁻¹ : ℂ) • p_bar` and `(y_bar, (√ν)⁻¹ • p_bar)` solves the 2x2 complex system. -/
theorem kktSystem_iff_complexTwoBlock {M K : Matrix I I ℝ} (hM : M.PosDef)
    {ν : ℝ} (hν : 0 < ν) (ω : ℝ) (y_bar_d y_bar u_bar p_bar : I → ℂ) :
    kktMatrix M K ν ω *ᵥ kktVec y_bar u_bar p_bar = kktRhs M y_bar_d ↔
      u_bar = ((ν⁻¹ : ℝ) : ℂ) • p_bar ∧
      complexTwoBlockMatrix M K ν ω *ᵥ Sum.elim y_bar (((Real.sqrt ν : ℂ)⁻¹) • p_bar) =
        complexTwoBlockRhs M y_bar_d := by
  classical
  have hMC_inj := Matrix.mulVec_injective_iff_isUnit.mpr
    (Matrix.isUnit_map_ofReal_iff.mpr hM.isUnit)
  have hs0 : (Real.sqrt ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hν).ne'
  have hnu0 : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hsq : (Real.sqrt ν : ℂ) * (Real.sqrt ν : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hs0
  have hinv_sq : (Real.sqrt ν : ℂ)⁻¹ * (Real.sqrt ν : ℂ)⁻¹ = ((ν⁻¹ : ℝ) : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hν.le, Complex.ofReal_inv]
  rw [kktMatrix_mulVec_kktVec_eq_kktRhs_iff, complexTwoBlock_mulVec_sumElim_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have hu_eq : u_bar = ((ν⁻¹ : ℝ) : ℂ) • p_bar := by
      have hdiff : (M.map Complex.ofReal) *ᵥ ((ν : ℂ) • u_bar - p_bar) = 0 := by
        rwa [mulVec_sub, mulVec_smul]
      rw [← sub_eq_zero.mp (hMC_inj (hdiff.trans (mulVec_zero _).symm)), smul_smul,
        Complex.ofReal_inv, inv_mul_cancel₀ hnu0, one_smul]
    refine ⟨hu_eq, by rwa [mulVec_smul, smul_smul, hsq, one_smul], ?_⟩
    rw [hu_eq, mulVec_smul, ← hinv_sq, ← smul_smul (Real.sqrt ν : ℂ)⁻¹] at h2
    have hm := congr_arg ((Real.sqrt ν : ℂ) • ·) h2
    rw [mulVec_smul]; rwa [smul_sub, smul_smul, hsq, one_smul, smul_zero] at hm
  · rintro ⟨hu_eq, h0, h1⟩
    refine ⟨by rwa [mulVec_smul, smul_smul, hsq, one_smul] at h0,
      by rw [hu_eq, mulVec_smul, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hnu0,
        one_smul, sub_self], ?_⟩
    rw [hu_eq, mulVec_smul, ← hinv_sq, ← smul_smul (Real.sqrt ν : ℂ)⁻¹]
    rw [mulVec_smul] at h1; have hm := congr_arg ((Real.sqrt ν : ℂ)⁻¹ • ·) h1
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hs0, one_smul, smul_zero] at hm

/-- Invertibility of `complexTwoBlockMatrix` for positive definite `M` and symmetric `K`. -/
theorem isUnit_complexTwoBlockMatrix [DecidableEq I] {M K : Matrix I I ℝ}
    (hM : M.PosDef) (hK : K.IsSymm) (ν ω : ℝ) : IsUnit (complexTwoBlockMatrix M K ν ω) := by
  have hMs := hM.isHermitian.isSymm
  refine Matrix.mulVec_injective_iff_isUnit.mp fun v w hvw ↦ ?_
  have hker : complexTwoBlockMatrix M K ν ω *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  let y := fun i ↦ (v - w) (Sum.inl i); let q := fun i ↦ (v - w) (Sum.inr i)
  have hvw_eq : v - w = Sum.elim y q := by ext (i | i) <;> rfl
  rw [hvw_eq, ← show complexTwoBlockRhs M 0 = 0 from by ext (i | i) <;> simp] at hker
  have hsys := (complexTwoBlock_mulVec_sumElim_iff M K ν ω 0 y q).mp hker
  rw [mulVec_zero] at hsys
  let B := (K.map Complex.ofReal) + (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)
  have hB_conj : Bᴴ = (K.map Complex.ofReal) - (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal) := by
    simp only [B, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      conjTranspose_map_ofReal_of_isSymm hK, conjTranspose_map_ofReal_of_isSymm hMs]
    rw [show star (Complex.I * (ω : ℂ)) = -(Complex.I * (ω : ℂ)) from by simp [mul_comm],
      neg_smul, sub_eq_add_neg]
  have hre1 : Matrix.complexQuadForm M y + Complex.re ((Real.sqrt ν : ℂ) *
      (star y ⬝ᵥ (Bᴴ *ᵥ q))) = 0 := by
    simpa [dotProduct_add, dotProduct_smul, smul_eq_mul, hB_conj, Matrix.complexQuadForm_def] using
      congr_arg Complex.re (congr_arg (star y ⬝ᵥ ·) hsys.1)
  have hre2 : Complex.re ((Real.sqrt ν : ℂ) * (star q ⬝ᵥ (B *ᵥ y))) -
      Matrix.complexQuadForm M q = 0 := by
    simpa [dotProduct_sub, dotProduct_smul, smul_eq_mul, Matrix.complexQuadForm_def] using
      congr_arg Complex.re (congr_arg (star q ⬝ᵥ ·) hsys.2)
  have hcross : Complex.re ((Real.sqrt ν : ℂ) * (star y ⬝ᵥ (Bᴴ *ᵥ q))) =
      Complex.re ((Real.sqrt ν : ℂ) * (star q ⬝ᵥ (B *ᵥ y))) := by
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, star_dotProduct_mulVec_eq,
      Matrix.conjTranspose_conjTranspose, star_dotProduct_comm_re]
  have hy0 : y = 0 := by
    by_contra hne; have := hM.complexQuadForm_pos hne
    have := hM.posSemidef.complexQuadForm_nonneg q; linarith
  have hq0 : q = 0 := by
    by_contra hne; have := hM.complexQuadForm_pos hne
    have := hM.posSemidef.complexQuadForm_nonneg y; linarith
  exact sub_eq_zero.mp (by rw [hvw_eq, hy0, hq0]; ext (i | i) <;> rfl)

/-- Invertibility of the 3x3 KKT matrix for positive definite `M`, symmetric `K`, and `0 < ν`. -/
theorem isUnit_kktMatrix [DecidableEq I] {M K : Matrix I I ℝ} (hM : M.PosDef) (hK : K.IsSymm)
    {ν : ℝ} (hν : 0 < ν) (ω : ℝ) : IsUnit (kktMatrix M K ν ω) := by
  have h2inj := Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_complexTwoBlockMatrix hM hK ν ω)
  refine Matrix.mulVec_injective_iff_isUnit.mp fun v w hvw ↦ ?_
  have hker : kktMatrix M K ν ω *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  let y := fun i ↦ (v - w) (0, i); let u := fun i ↦ (v - w) (1, i); let p := fun i ↦ (v - w) (2, i)
  have hvec : v - w = kktVec y u p := (kktVec_surjective (v - w)).symm
  rw [hvec, ← kktRhs_zero M] at hker
  have h2 := (kktSystem_iff_complexTwoBlock hM hν ω 0 y u p).mp hker
  have hyq : Sum.elim y ((Real.sqrt ν : ℂ)⁻¹ • p) = 0 :=
    h2inj (by simpa [complexTwoBlockRhs_def] using h2.2)
  have hp0 : p = 0 := (smul_eq_zero_iff_right (inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr hν).ne'))).mp (funext fun i ↦ congrFun hyq (Sum.inr i))
  exact sub_eq_zero.mp (by rw [hvec, show y = 0 from funext fun i ↦ congrFun hyq (Sum.inl i),
    show u = 0 from by rw [h2.1, hp0, smul_zero], hp0]; ext ⟨r, i⟩; fin_cases r <;> rfl)

/-- Existence and uniqueness of the solution to the 2x2 complex block system. -/
theorem existsUnique_complexTwoBlock {M K : Matrix I I ℝ} (hM : M.PosDef) (hK : K.IsSymm)
    (ν ω : ℝ) (y_bar_d : I → ℂ) :
    ∃! x : I ⊕ I → ℂ, complexTwoBlockMatrix M K ν ω *ᵥ x = complexTwoBlockRhs M y_bar_d := by
  classical exact existsUnique_mulVec_of_isUnit (isUnit_complexTwoBlockMatrix hM hK ν ω) _

/-- Existence and uniqueness of the solution to the 3x3 KKT system when `0 < ν`. -/
theorem existsUnique_kktSystem {M K : Matrix I I ℝ} (hM : M.PosDef) (hK : K.IsSymm)
    {ν : ℝ} (hν : 0 < ν) (ω : ℝ) (y_bar_d : I → ℂ) :
    ∃! v : Fin 3 × I → ℂ, kktMatrix M K ν ω *ᵥ v = kktRhs M y_bar_d := by
  classical exact existsUnique_mulVec_of_isUnit (isUnit_kktMatrix hM hK hν ω) _

end ComplexTwoBlockFintype

/-! ### 4. Real Block-Diagonal and Alternative Indefinite Preconditioners -/

section ClassicalPreconditioners

variable {I : Type*}

/-- Diagonal block `M + √ν (K + ω M)` of the real block-diagonal preconditioner. -/
noncomputable def blockDiagBlock (M K : Matrix I I ℝ) (ν ω : ℝ) : Matrix I I ℝ :=
  M + Real.sqrt ν • (K + ω • M)

theorem blockDiagBlock_def (M K : Matrix I I ℝ) (ν ω : ℝ) :
    blockDiagBlock M K ν ω = M + Real.sqrt ν • (K + ω • M) := rfl
@[simp] theorem blockDiagBlock_apply (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    blockDiagBlock M K ν ω i j = M i j + Real.sqrt ν * (K i j + ω * M i j) := rfl

/-- Symmetry of `blockDiagBlock` for symmetric `M` and `K`. -/
theorem isSymm_blockDiagBlock {M K : Matrix I I ℝ} (hM : M.IsSymm) (hK : K.IsSymm) (ν ω : ℝ) :
    (blockDiagBlock M K ν ω).IsSymm := by
  rw [blockDiagBlock_def]; exact hM.add ((hK.add (hM.smul ω)).smul (Real.sqrt ν))

/-- Positive definiteness of `blockDiagBlock` for `M.PosDef`, `K.PosSemidef`, and `0 ≤ ω`. -/
theorem posDef_blockDiagBlock {M K : Matrix I I ℝ} (hM : M.PosDef) (hK : K.PosSemidef)
    (ν : ℝ) {ω : ℝ} (hω : 0 ≤ ω) : (blockDiagBlock M K ν ω).PosDef := by
  have h1 : 0 < 1 + Real.sqrt ν * ω := by have := mul_nonneg (Real.sqrt_nonneg ν) hω; linarith
  rw [show blockDiagBlock M K ν ω = (1 + Real.sqrt ν * ω) • M + Real.sqrt ν • K from by
    rw [blockDiagBlock_def, smul_add, smul_smul, add_smul, one_smul]; abel]
  exact (hM.smul h1).add_posSemidef (hK.smul (Real.sqrt_nonneg ν))

/-- Real 2x2 block-diagonal preconditioner `[[B, 0], [0, B]]` with `B = blockDiagBlock M K ν ω`. -/
noncomputable def blockDiagPrecondReal (M K : Matrix I I ℝ) (ν ω : ℝ) :
    Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  Matrix.fromBlocks (blockDiagBlock M K ν ω) 0 0 (blockDiagBlock M K ν ω)

theorem blockDiagPrecondReal_def (M K : Matrix I I ℝ) (ν ω : ℝ) : blockDiagPrecondReal M K ν ω =
    Matrix.fromBlocks (blockDiagBlock M K ν ω) 0 0 (blockDiagBlock M K ν ω) := rfl
@[simp] theorem blockDiagPrecondReal_apply_inl_inl (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    blockDiagPrecondReal M K ν ω (Sum.inl i) (Sum.inl j) = blockDiagBlock M K ν ω i j := rfl
@[simp] theorem blockDiagPrecondReal_apply_inl_inr (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    blockDiagPrecondReal M K ν ω (Sum.inl i) (Sum.inr j) = 0 := rfl
@[simp] theorem blockDiagPrecondReal_apply_inr_inl (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    blockDiagPrecondReal M K ν ω (Sum.inr i) (Sum.inl j) = 0 := rfl
@[simp] theorem blockDiagPrecondReal_apply_inr_inr (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    blockDiagPrecondReal M K ν ω (Sum.inr i) (Sum.inr j) = blockDiagBlock M K ν ω i j := rfl

/-- Symmetry of `blockDiagPrecondReal` for symmetric `M` and `K`. -/
theorem isSymm_blockDiagPrecondReal {M K : Matrix I I ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    (ν ω : ℝ) : (blockDiagPrecondReal M K ν ω).IsSymm := by
  rw [blockDiagPrecondReal_def, Matrix.IsSymm, Matrix.fromBlocks_transpose,
    (isSymm_blockDiagBlock hM hK ν ω).eq, transpose_zero]

/-- Positive definiteness of `blockDiagPrecondReal` for `M.PosDef`, `K.PosSemidef`, and `0 ≤ ω`. -/
theorem posDef_blockDiagPrecondReal [Finite I] {M K : Matrix I I ℝ} (hM : M.PosDef)
    (hK : K.PosSemidef) (ν : ℝ) {ω : ℝ} (hω : 0 ≤ ω) :
    (blockDiagPrecondReal M K ν ω).PosDef := by
  have := Fintype.ofFinite I; have hB := posDef_blockDiagBlock hM hK ν hω
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr
    (isSymm_blockDiagPrecondReal hM.isHermitian.isSymm hK.isHermitian.isSymm ν ω)) fun x hx ↦ ?_
  let x₁ := fun i ↦ x (Sum.inl i); let x₂ := fun i ↦ x (Sum.inr i)
  have hq : star x ⬝ᵥ (blockDiagPrecondReal M K ν ω *ᵥ x) =
      x₁ ⬝ᵥ (blockDiagBlock M K ν ω *ᵥ x₁) + x₂ ⬝ᵥ (blockDiagBlock M K ν ω *ᵥ x₂) := by
    simp [dotProduct, mulVec, Fintype.sum_sum_type, blockDiagPrecondReal_def, x₁, x₂]
  rw [hq]; rcases not_and_or.mp (fun h : x₁ = 0 ∧ x₂ = 0 ↦
      hx (by ext (i | i) <;> [exact congrFun h.1 i; exact congrFun h.2 i])) with h1 | h2
  · exact add_pos_of_pos_of_nonneg (by simpa [star_trivial] using hB.dotProduct_mulVec_pos h1)
      (by simpa [star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg x₂)
  · exact add_pos_of_nonneg_of_pos
      (by simpa [star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg x₁)
      (by simpa [star_trivial] using hB.dotProduct_mulVec_pos h2)

/-- Complexified block-diagonal preconditioner `[[M + √ν (K + ω M), 0], [0, M + √ν (K + ω M)]]`
on `I ⊕ I` for the 2x2 complex block system. -/
noncomputable def blockDiagPrecond (M K : Matrix I I ℝ) (ν ω : ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  (blockDiagPrecondReal M K ν ω).map Complex.ofReal

theorem blockDiagPrecond_def (M K : Matrix I I ℝ) (ν ω : ℝ) :
    blockDiagPrecond M K ν ω = (blockDiagPrecondReal M K ν ω).map Complex.ofReal := rfl
@[simp] theorem blockDiagPrecond_apply_inl_inl (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    blockDiagPrecond M K ν ω (Sum.inl i) (Sum.inl j) =
      (M i j : ℂ) + (Real.sqrt ν : ℂ) * ((K i j : ℂ) + (ω : ℂ) * (M i j : ℂ)) := by
  simp [blockDiagPrecond_def]
@[simp] theorem blockDiagPrecond_apply_inl_inr (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    blockDiagPrecond M K ν ω (Sum.inl i) (Sum.inr j) = 0 := by simp [blockDiagPrecond_def]
@[simp] theorem blockDiagPrecond_apply_inr_inl (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    blockDiagPrecond M K ν ω (Sum.inr i) (Sum.inl j) = 0 := by simp [blockDiagPrecond_def]
@[simp] theorem blockDiagPrecond_apply_inr_inr (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    blockDiagPrecond M K ν ω (Sum.inr i) (Sum.inr j) =
      (M i j : ℂ) + (Real.sqrt ν : ℂ) * ((K i j : ℂ) + (ω : ℂ) * (M i j : ℂ)) := by
  simp [blockDiagPrecond_def]

/-- Explicit 2x2 block decomposition of `blockDiagPrecond` over `ℂ`. -/
theorem blockDiagPrecond_eq_fromBlocks (M K : Matrix I I ℝ) (ν ω : ℝ) :
    blockDiagPrecond M K ν ω = Matrix.fromBlocks
      (M.map Complex.ofReal + (Real.sqrt ν : ℂ) •
        (K.map Complex.ofReal + (ω : ℂ) • M.map Complex.ofReal)) 0 0
      (M.map Complex.ofReal + (Real.sqrt ν : ℂ) •
        (K.map Complex.ofReal + (ω : ℂ) • M.map Complex.ofReal)) := by
  ext (i | i) (j | j) <;> simp <;> ring

/-- Hermitian symmetry of `blockDiagPrecond` for symmetric `M` and `K`. -/
theorem isHermitian_blockDiagPrecond {M K : Matrix I I ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    (ν ω : ℝ) : (blockDiagPrecond M K ν ω).IsHermitian :=
  conjTranspose_map_ofReal_of_isSymm (isSymm_blockDiagPrecondReal hM hK ν ω)

/-- Positive definiteness of `blockDiagPrecond` over `ℂ` for `M.PosDef`, `K.PosSemidef`,
and `0 ≤ ω`. -/
theorem posDef_blockDiagPrecond [Finite I] {M K : Matrix I I ℝ} (hM : M.PosDef)
    (hK : K.PosSemidef) (ν : ℝ) {ω : ℝ} (hω : 0 ≤ ω) :
    (blockDiagPrecond M K ν ω).PosDef := by
  have := Fintype.ofFinite I; have hR := posDef_blockDiagPrecondReal hM hK ν hω
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_blockDiagPrecond hM.isHermitian.isSymm hK.isHermitian.isSymm ν ω) fun x hx ↦ ?_
  rw [blockDiagPrecond_def, hR.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal,
    Complex.zero_lt_real]
  exact hR.complexQuadForm_pos hx

/-- Invertibility of `blockDiagPrecond` for `M.PosDef`, `K.PosSemidef`, and `0 ≤ ω`. -/
theorem isUnit_blockDiagPrecond [Fintype I] [DecidableEq I] {M K : Matrix I I ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) (ν : ℝ) {ω : ℝ} (hω : 0 ≤ ω) :
    IsUnit (blockDiagPrecond M K ν ω) :=
  Matrix.isUnit_map_ofReal_iff.mpr (posDef_blockDiagPrecondReal hM hK ν hω).isUnit

/-- Alternative indefinite preconditioner `[[0, M + √ν (K - i ω M)], [M + √ν (K + i ω M), 0]]`
on `I ⊕ I` for the 2x2 complex block system. -/
noncomputable def altIndefPrecond (M K : Matrix I I ℝ) (ν ω : ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks 0
    (M.map Complex.ofReal + (Real.sqrt ν : ℂ) •
      (K.map Complex.ofReal - (Complex.I * (ω : ℂ)) • M.map Complex.ofReal))
    (M.map Complex.ofReal + (Real.sqrt ν : ℂ) •
      (K.map Complex.ofReal + (Complex.I * (ω : ℂ)) • M.map Complex.ofReal)) 0

theorem altIndefPrecond_def (M K : Matrix I I ℝ) (ν ω : ℝ) :
    altIndefPrecond M K ν ω = Matrix.fromBlocks 0
      (M.map Complex.ofReal + (Real.sqrt ν : ℂ) •
        (K.map Complex.ofReal - (Complex.I * (ω : ℂ)) • M.map Complex.ofReal))
      (M.map Complex.ofReal + (Real.sqrt ν : ℂ) •
        (K.map Complex.ofReal + (Complex.I * (ω : ℂ)) • M.map Complex.ofReal)) 0 := rfl
@[simp] theorem altIndefPrecond_apply_inl_inl (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    altIndefPrecond M K ν ω (Sum.inl i) (Sum.inl j) = 0 := rfl
@[simp] theorem altIndefPrecond_apply_inl_inr (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    altIndefPrecond M K ν ω (Sum.inl i) (Sum.inr j) =
      (M i j : ℂ) + (Real.sqrt ν : ℂ) * ((K i j : ℂ) - Complex.I * (ω : ℂ) * (M i j : ℂ)) := rfl
@[simp] theorem altIndefPrecond_apply_inr_inl (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    altIndefPrecond M K ν ω (Sum.inr i) (Sum.inl j) =
      (M i j : ℂ) + (Real.sqrt ν : ℂ) * ((K i j : ℂ) + Complex.I * (ω : ℂ) * (M i j : ℂ)) := rfl
@[simp] theorem altIndefPrecond_apply_inr_inr (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    altIndefPrecond M K ν ω (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- Hermitian symmetry of `altIndefPrecond` for symmetric `M` and `K`. -/
theorem isHermitian_altIndefPrecond {M K : Matrix I I ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    (ν ω : ℝ) : (altIndefPrecond M K ν ω).IsHermitian := by
  rw [altIndefPrecond_def, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, conjTranspose_zero]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    conjTranspose_map_ofReal_of_isSymm hM, conjTranspose_map_ofReal_of_isSymm hK]
  rw [show star (Real.sqrt ν : ℂ) = (Real.sqrt ν : ℂ) from Complex.conj_ofReal _,
    show star (Complex.I * (ω : ℂ)) = -(Complex.I * (ω : ℂ)) from by simp [mul_comm],
    neg_smul, sub_neg_eq_add, sub_eq_add_neg]

private lemma eq_zero_of_altIndefBlock_mulVec_eq_zero [Fintype I] {M K : Matrix I I ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) (ν s : ℝ) {u : I → ℂ}
    (hu : (M.map Complex.ofReal + (Real.sqrt ν : ℂ) •
      (K.map Complex.ofReal + (Complex.I * (s : ℂ)) • M.map Complex.ofReal)) *ᵥ u = 0) :
    u = 0 := by
  have hMs := hM.isHermitian.isSymm; have hKs := hK.isHermitian.isSymm
  have hdot : star u ⬝ᵥ ((M.map Complex.ofReal + (Real.sqrt ν : ℂ) •
      (K.map Complex.ofReal + (Complex.I * (s : ℂ)) • M.map Complex.ofReal)) *ᵥ u) = 0 := by
    rw [hu, dotProduct_zero]
  rw [add_mulVec, smul_mulVec, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    hMs.star_dotProduct_map_ofReal_mulVec_eq_ofReal,
    hKs.star_dotProduct_map_ofReal_mulVec_eq_ofReal] at hdot
  have hre := congrArg Complex.re hdot
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.zero_re] at hre
  have hKnn := mul_nonneg (Real.sqrt_nonneg ν) (hK.complexQuadForm_nonneg u)
  by_contra hne; have := hM.complexQuadForm_pos hne; linarith

/-- Invertibility of `altIndefPrecond` for positive definite `M` and positive semidefinite `K`. -/
theorem isUnit_altIndefPrecond [Fintype I] [DecidableEq I] {M K : Matrix I I ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) (ν ω : ℝ) : IsUnit (altIndefPrecond M K ν ω) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun v w hvw ↦ ?_
  have hker : altIndefPrecond M K ν ω *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  let x := fun i ↦ (v - w) (Sum.inl i); let y := fun i ↦ (v - w) (Sum.inr i)
  have hvw_eq : v - w = Sum.elim x y := by ext (i | i) <;> rfl
  rw [hvw_eq, altIndefPrecond_def, Matrix.fromBlocks_mulVec, zero_mulVec, zero_mulVec, zero_add,
    add_zero] at hker
  have hy_ker : (M.map Complex.ofReal + (Real.sqrt ν : ℂ) •
      (K.map Complex.ofReal + (Complex.I * ((-ω : ℝ) : ℂ)) • M.map Complex.ofReal)) *ᵥ y = 0 := by
    have hr1 : (M.map Complex.ofReal + (Real.sqrt ν : ℂ) •
        (K.map Complex.ofReal - (Complex.I * (ω : ℂ)) • M.map Complex.ofReal)) *ᵥ y = 0 :=
      funext fun i ↦ by simpa using congrFun hker (Sum.inl i)
    simpa [sub_eq_add_neg, neg_smul] using hr1
  have hx_ker : (M.map Complex.ofReal + (Real.sqrt ν : ℂ) •
      (K.map Complex.ofReal + (Complex.I * (ω : ℂ)) • M.map Complex.ofReal)) *ᵥ x = 0 :=
    funext fun i ↦ by simpa using congrFun hker (Sum.inr i)
  exact sub_eq_zero.mp (by rw [hvw_eq, eq_zero_of_altIndefBlock_mulVec_eq_zero hM hK ν ω hx_ker,
    eq_zero_of_altIndefBlock_mulVec_eq_zero hM hK ν (-ω) hy_ker]; ext (i | i) <;> rfl)

end ClassicalPreconditioners

end Papers.arxiv_2011_06818
