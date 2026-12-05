module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Cockayne, Ilse C. F. Ipsen, Chris J.
   Oates, Tim W. Reid, "Probabilistic Iterative Methods for Linear Systems", arXiv:2012.12615
   (v1), https://arxiv.org/abs/2012.12615v1. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Probabilistic Iterative Methods: Notation, Classical Examples, and Contraction

Formalizes Sections 1.4, 2.1, and 2.2 of Cockayne, Ipsen, Oates, and Reid (arXiv:2012.12615v1)
under standard Lean axioms:

* **Section 1.4 (, `main_text.tex:115–130`, `supplement_text.tex:114`)**:
  canonical matrix-weighted norm `Matrix.weightedNorm` (`PaperLib/Analysis/Matrix/WeightedNorm`)
  and square-root factor predicates `IsRightSqrtFactor` ($R^\top R = M$) and `IsLeftSqrtFactor`
  ($L L^\top = T$), connected to `CFC.sqrt`, invertible whitening $L^{-1} T (L^{-1})^\top = I$, and
  the asymmetric right-factor counterexample
  `exists_isRightSqrtFactor_not_whitening_and_not_pushforward`.
* **Section 2.1 (`main_text.tex:135–208`)**: cumulative first-degree composition
  `firstDegreeCumul`, stationary Richardson via `Matrix.richardsonStep`,
  Jacobi and damped Jacobi via `Matrix.diagPart` / `Matrix.jacobiMatrix`,
  and Conjugate Gradient with convergence-guarded `cgStep`, `cgNotTerminated`,
  and non-affinity on the non-converged locus $\{x_0 \mid b - A x_0 \ne 0\}$.
* **Section 2.2 (, ,
  `main_text.tex:216–286`)**: pushforward recursion `probabilisticIterate`, non-inclusion of
  iterated support, moment Chebyshev inequality `meas_ge_le_div_rpow_integral`, cumulative
  contraction `iterative_contraction` (`iterative_contraction_ennreal`,
  `tendsto_probabilisticIterate_compl_ball_zero`), and smooth Gaussian counterexample
  `exists_counterexample_iterative_contraction_stepwise` refuting the single-step bound in
  `main_text.tex:251` (plus `exists_counterexample_jacobi_display_formula` for the extra
  $+\mathbf{x}_{m-1}$ in `main_text.tex:177`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp Filter
open scoped RealInnerProductSpace Topology BigOperators ENNReal NNReal MatrixOrder

namespace Papers.arxiv_2012_12615

/-! ### Generalized Matrix Square-Root Factors -/

section SqrtFactors

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- Right matrix square-root factor predicate $R^\top R = M$ (without requiring $R^\top = R$). -/
def IsRightSqrtFactor (R M : Matrix ι ι ℝ) : Prop := Rᵀ * R = M

@[simp] theorem isRightSqrtFactor_iff (R M : Matrix ι ι ℝ) : IsRightSqrtFactor R M ↔ Rᵀ * R = M :=
  Iff.rfl

/-- Left matrix square-root factor predicate $L L^\top = T$ (without requiring $L^\top = L$). -/
def IsLeftSqrtFactor (L T : Matrix ι ι ℝ) : Prop := L * Lᵀ = T

@[simp] theorem isLeftSqrtFactor_iff (L T : Matrix ι ι ℝ) : IsLeftSqrtFactor L T ↔ L * Lᵀ = T :=
  Iff.rfl

/-- Symmetry of the canonical functional-calculus square root `CFC.sqrt S` on real matrices. -/
theorem transpose_cfc_sqrt (S : Matrix (Fin d) (Fin d) ℝ) : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq

/-- For positive-semidefinite $S$, `CFC.sqrt S` is a left square-root factor of $S$. -/
theorem isLeftSqrtFactor_cfc_sqrt {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    IsLeftSqrtFactor (CFC.sqrt S) S := hS.sqrt_mul_transpose_sqrt

/-- For positive-semidefinite $S$, `CFC.sqrt S` is a right square-root factor of $S$. -/
theorem isRightSqrtFactor_cfc_sqrt {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    IsRightSqrtFactor (CFC.sqrt S) S := by
  rw [isRightSqrtFactor_iff, transpose_cfc_sqrt]; exact CFC.sqrt_mul_sqrt_self S hS.nonneg

/-- Every left square-root factor $L$ of a positive-definite real matrix $T$ is nonsingular. -/
theorem IsLeftSqrtFactor.isUnit [DecidableEq ι] {L T : Matrix ι ι ℝ}
    (hL : IsLeftSqrtFactor L T) (hT : T.PosDef) : IsUnit L := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : L.det * L.det = T.det := calc
    L.det * L.det = L.det * Lᵀ.det := by rw [det_transpose]
    _ = (L * Lᵀ).det := (det_mul L Lᵀ).symm
    _ = T.det := by rw [(isLeftSqrtFactor_iff L T).mp hL]
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit
  rw [← hdet] at hTdet
  exact isUnit_of_mul_isUnit_left hTdet

/-- Whitening identity $L^{-1} T (L^{-1})^\top = I$ for any left square-root factor of a
positive-definite matrix $T$. -/
theorem IsLeftSqrtFactor.inv_mul_mul_inv_transpose [DecidableEq ι] {L T : Matrix ι ι ℝ}
    (hL : IsLeftSqrtFactor L T) (hT : T.PosDef) : L⁻¹ * T * (L⁻¹)ᵀ = 1 := by
  have hUdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp (hL.isUnit hT)
  have hUt_det : IsUnit Lᵀ.det := by simpa [det_transpose] using hUdet
  rw [← (isLeftSqrtFactor_iff L T).mp hL, transpose_nonsing_inv]
  calc
    L⁻¹ * (L * Lᵀ) * (Lᵀ)⁻¹ = (L⁻¹ * L) * (Lᵀ * (Lᵀ)⁻¹) := by noncomm_ring
    _ = 1 * 1 := by rw [nonsing_inv_mul L hUdet, mul_nonsing_inv Lᵀ hUt_det]
    _ = 1 := mul_one 1

/-- Concrete `Fin 2` counterexample showing that an asymmetric right square-root factor
`Rᵀ * R = S₀` (`IsRightSqrtFactor R S₀`) need not whiten `S₀` (`R⁻¹ * S₀ * (R⁻¹)ᵀ ≠ 1`), need
not be preserved by left multiplication (`¬ IsRightSqrtFactor (G * R) (G * S₀ * Gᵀ)`), and need
not be a left square-root factor (`¬ IsLeftSqrtFactor R S₀`). -/
theorem exists_isRightSqrtFactor_not_whitening_and_not_pushforward :
    ∃ (S₀ R G : Matrix (Fin 2) (Fin 2) ℝ),
      S₀.PosDef ∧ IsUnit R ∧ IsUnit G ∧ IsRightSqrtFactor R S₀ ∧
        R⁻¹ * S₀ * (R⁻¹)ᵀ ≠ 1 ∧
        ¬ IsRightSqrtFactor (G * R) (G * S₀ * Gᵀ) ∧
        ¬ IsLeftSqrtFactor R S₀ := by
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 2]]
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let Rinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![0, 1]]
  have hR_mul : R * Rinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Rinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hR_unit : IsUnit R := isUnit_iff_exists_inv.mpr ⟨Rinv, hR_mul⟩
  have hR_inv : R⁻¹ = Rinv := Matrix.inv_eq_right_inv hR_mul
  have hRS₀ : IsRightSqrtFactor R S₀ := by
    rw [isRightSqrtFactor_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, S₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hS₀ : S₀.PosDef :=
    (Matrix.isUnit_iff_posDef_of_transpose_mul_self hRS₀).mp hR_unit
  refine ⟨S₀, R, R, hS₀, hR_unit, hR_unit, hRS₀, ?_, ?_, ?_⟩
  · intro heq
    have h01 := congr_fun (congr_fun heq 0) 1
    rw [hR_inv] at h01
    simp [Rinv, S₀, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  · intro hpush
    rw [isRightSqrtFactor_iff] at hpush
    have h00 := congr_fun (congr_fun hpush 0) 0
    simp [R, S₀, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00
  · intro hleft
    rw [isLeftSqrtFactor_iff] at hleft
    have h00 := congr_fun (congr_fun hleft 0) 0
    simp [R, S₀, Matrix.mul_apply, Fin.sum_univ_two] at h00

end SqrtFactors

/-! ### First-Degree Iterative Methods and Classical Examples -/

section ClassicalExamples

variable {d : ℕ}

/-- Cumulative operator $P^m = P_{m-1} \circ \cdots \circ P_0$ of a first-degree iterative
method. -/
def firstDegreeCumul {E : Type*} (P : ℕ → E → E) : ℕ → E → E
  | 0, x₀ => x₀
  | m + 1, x₀ => P m (firstDegreeCumul P m x₀)

@[simp] theorem firstDegreeCumul_zero {E : Type*} (P : ℕ → E → E) (x₀ : E) :
    firstDegreeCumul P 0 x₀ = x₀ := by rfl

@[simp] theorem firstDegreeCumul_succ {E : Type*} (P : ℕ → E → E) (m : ℕ) (x₀ : E) :
    firstDegreeCumul P (m + 1) x₀ = P m (firstDegreeCumul P m x₀) := by rfl

/-- For a constant step map $S$, `firstDegreeCumul` coincides with `S^[m]`. -/
theorem firstDegreeCumul_const {E : Type*} (S : E → E) (m : ℕ) (x₀ : E) :
    firstDegreeCumul (fun _ ↦ S) m x₀ = S^[m] x₀ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [firstDegreeCumul_succ, ih, Function.iterate_succ_apply']

private lemma measurable_firstDegreeCumul_lt {E : Type*} [MeasurableSpace E] {P : ℕ → E → E}
    (m : ℕ) (hP : ∀ k < m, Measurable (P k)) : Measurable (firstDegreeCumul P m) := by
  induction m with
  | zero => exact measurable_id
  | succ m ih =>
    exact (hP m (Nat.lt_succ_self m)).comp (ih fun k hk ↦ hP k (Nat.lt_succ_of_lt hk))

/-- Measurability of `firstDegreeCumul P m` when all step maps `P k` are measurable. -/
@[fun_prop] theorem measurable_firstDegreeCumul {E : Type*} [MeasurableSpace E] {P : ℕ → E → E}
    (hP : ∀ m, Measurable (P m)) (m : ℕ) : Measurable (firstDegreeCumul P m) :=
  measurable_firstDegreeCumul_lt m fun k _ ↦ hP k

/-- Iteration matrix $G = I_d - \omega A$ of the stationary Richardson method. -/
def richardsonG (ω : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := 1 - ω • A

/-- Definitional unfolding of `richardsonG`. -/
theorem richardsonG_def (ω : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) : richardsonG ω A = 1 - ω • A := by
  rfl

/-- Shift vector $f = \omega b$ of the stationary Richardson method. -/
noncomputable def richardsonF (ω : ℝ) (b : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ω • b

/-- Definitional unfolding of `richardsonF`. -/
theorem richardsonF_def (ω : ℝ) (b : EuclideanSpace ℝ (Fin d)) : richardsonF ω b = ω • b := by rfl

/-- Lifting canonical `Matrix.richardsonStep` via `WithLp.toLp 2` gives the Euclidean affine
decomposition `toEuclideanCLM (richardsonG ω A) v + richardsonF ω b`. -/
theorem richardsonStep_toLp_eq_linear (ω : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (b v : EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 (A.richardsonStep ω b.ofLp v.ofLp) =
      toEuclideanCLM (𝕜 := ℝ) (richardsonG ω A) v + richardsonF ω b := by
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_toLp, Matrix.richardsonStep_eq_one_sub_smul_mulVec_add, richardsonG_def,
    richardsonF_def, ofLp_add, ofLp_smul]
  rfl

/-- Any solution $x$ of $A x = b$ is a fixed point of `Matrix.richardsonStep ω A b`. -/
theorem richardsonStep_toLp_fixed_of_eq (ω : ℝ) {A : Matrix (Fin d) (Fin d) ℝ}
    {b x : EuclideanSpace ℝ (Fin d)} (hAx : toEuclideanCLM (𝕜 := ℝ) A x = b) :
    WithLp.toLp 2 (A.richardsonStep ω b.ofLp x.ofLp) = x := by
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_toLp, Matrix.richardsonStep_def]
  have hAx' : A *ᵥ x.ofLp = b.ofLp := congrArg WithLp.ofLp hAx
  rw [hAx', sub_self, smul_zero, add_zero]

/-- Iteration matrix $G = I_d - \omega D^{-1} A$ of the damped Jacobi method using canonical
`Matrix.diagPart`. -/
noncomputable def dampedJacobiG (ω : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - ω • (A.diagPart⁻¹ * A)

/-- Definitional unfolding of `dampedJacobiG`. -/
theorem dampedJacobiG_def (ω : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    dampedJacobiG ω A = 1 - ω • (A.diagPart⁻¹ * A) := by rfl

/-- When all diagonal entries of $A$ are nonzero, `dampedJacobiG 1 A` coincides with canonical
`Matrix.jacobiMatrix A`. -/
theorem dampedJacobiG_one_eq_jacobiMatrix {A : Matrix (Fin d) (Fin d) ℝ}
    (hdiag : ∀ i, A i i ≠ 0) : dampedJacobiG 1 A = A.jacobiMatrix := by
  have hUdet := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_diagPart_iff.mpr hdiag)
  rw [dampedJacobiG_def, one_smul, Matrix.jacobiMatrix_def, Matrix.mul_sub,
    Matrix.nonsing_inv_mul _ hUdet]

/-- Shift vector $f = \omega D^{-1} b$ of the damped Jacobi method. -/
noncomputable def dampedJacobiF (ω : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ω • toEuclideanCLM (𝕜 := ℝ) A.diagPart⁻¹ b

/-- Definitional unfolding of `dampedJacobiF`. -/
theorem dampedJacobiF_def (ω : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    dampedJacobiF ω A b = ω • toEuclideanCLM (𝕜 := ℝ) A.diagPart⁻¹ b := by rfl

/-- One step $v \mapsto D^{-1}(b - (A - D) v)$ of undamped Jacobi's method using canonical
`Matrix.diagPart`. -/
noncomputable def jacobiStep (A : Matrix (Fin d) (Fin d) ℝ)
    (b v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  toEuclideanCLM (𝕜 := ℝ) A.diagPart⁻¹ (b - toEuclideanCLM (𝕜 := ℝ) (A - A.diagPart) v)

/-- Unapplied definitional unfolding of `jacobiStep`. -/
theorem jacobiStep_def (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    jacobiStep A b = fun v ↦
      toEuclideanCLM (𝕜 := ℝ) A.diagPart⁻¹
        (b - toEuclideanCLM (𝕜 := ℝ) (A - A.diagPart) v) := by rfl

@[simp] theorem jacobiStep_apply (A : Matrix (Fin d) (Fin d) ℝ) (b v : EuclideanSpace ℝ (Fin d)) :
    jacobiStep A b v =
      toEuclideanCLM (𝕜 := ℝ) A.diagPart⁻¹
        (b - toEuclideanCLM (𝕜 := ℝ) (A - A.diagPart) v) := by rfl

/-- Under nonzero diagonal entries, `jacobiStep` equals the residual update
$D^{-1}(b - A v) + v$. -/
theorem jacobiStep_eq_residual {A : Matrix (Fin d) (Fin d) ℝ} (hdiag : ∀ i, A i i ≠ 0)
    (b v : EuclideanSpace ℝ (Fin d)) :
    jacobiStep A b v =
      toEuclideanCLM (𝕜 := ℝ) A.diagPart⁻¹ (b - toEuclideanCLM (𝕜 := ℝ) A v) + v := by
  have hUdet := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_diagPart_iff.mpr hdiag)
  have harg : b - toEuclideanCLM (𝕜 := ℝ) (A - A.diagPart) v =
      (b - toEuclideanCLM (𝕜 := ℝ) A v) + toEuclideanCLM (𝕜 := ℝ) A.diagPart v := by
    rw [map_sub, sub_apply]; abel
  rw [jacobiStep_apply, harg, map_add, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def, ← map_mul, nonsing_inv_mul _ hUdet, map_one, one_apply_eq_self]

/-- Under nonzero diagonal entries, `jacobiStep` coincides with `dampedJacobiG 1 A` and
`dampedJacobiF 1 A b`. -/
theorem jacobiStep_eq_dampedJacobi {A : Matrix (Fin d) (Fin d) ℝ} (hdiag : ∀ i, A i i ≠ 0)
    (b v : EuclideanSpace ℝ (Fin d)) :
    jacobiStep A b v =
      toEuclideanCLM (𝕜 := ℝ) (dampedJacobiG 1 A) v + dampedJacobiF 1 A b := by
  rw [jacobiStep_eq_residual hdiag, dampedJacobiG_def, dampedJacobiF_def]
  simp only [one_smul, map_sub, map_one, map_mul, sub_apply, one_apply_eq_self,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]; abel

/-- Fixed-point property for the damped Jacobi affine map whenever $A x = b$. -/
theorem dampedJacobi_fixed_of_eq (ω : ℝ) {A : Matrix (Fin d) (Fin d) ℝ}
    {b x : EuclideanSpace ℝ (Fin d)} (hAx : toEuclideanCLM (𝕜 := ℝ) A x = b) :
    toEuclideanCLM (𝕜 := ℝ) (dampedJacobiG ω A) x + dampedJacobiF ω A b = x := by
  rw [dampedJacobiG_def, dampedJacobiF_def, map_sub, map_one, map_smul, map_mul, sub_apply,
    one_apply_eq_self, smul_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    hAx]; abel

/-- Under nonzero diagonal entries, any solution $x$ of $A x = b$ is a fixed point of
`jacobiStep A b`. -/
theorem jacobiStep_fixed_of_eq {A : Matrix (Fin d) (Fin d) ℝ} (hdiag : ∀ i, A i i ≠ 0)
    {b x : EuclideanSpace ℝ (Fin d)} (hAx : toEuclideanCLM (𝕜 := ℝ) A x = b) :
    jacobiStep A b x = x := by
  rw [jacobiStep_eq_dampedJacobi hdiag, dampedJacobi_fixed_of_eq 1 hAx]

/-- Witness on $\mathbb{R}^2$ satisfying all standing assumptions (`IsUnit A`, `b ≠ 0`,
`∀ i, A i i ≠ 0`) showing that adding $+\mathbf{x}_{m-1}$ to
$\mathbf{D}^{-1}(\mathbf{b} - (\mathbf{A} - \mathbf{D})\mathbf{x}_{m-1})$ fails to preserve a
nonzero solution $\mathbf{x}$ of $\mathbf{A}\mathbf{x} = \mathbf{b}$. -/
theorem exists_counterexample_jacobi_display_formula :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x : EuclideanSpace ℝ (Fin 2)),
      IsUnit A ∧ (∀ i, A i i ≠ 0) ∧ b ≠ 0 ∧ toEuclideanCLM (𝕜 := ℝ) A x = b ∧
        toEuclideanCLM (𝕜 := ℝ) A.diagPart⁻¹
          (b - toEuclideanCLM (𝕜 := ℝ) (A - A.diagPart) x) + x ≠ x := by
  refine ⟨1, WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0], isUnit_one,
    fun i ↦ by fin_cases i <;> simp,
    fun hb ↦ by have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hb; simp at h0,
    by simp, fun heq ↦ ?_⟩
  rw [Matrix.diagPart_one, sub_self, map_zero, zero_apply, sub_zero, inv_one, map_one,
    one_apply_eq_self] at heq
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; simp at h0

/-- Residual vector $r = b - A x$ for a linear system $A x = b$. -/
noncomputable def cgResidual (A : Matrix (Fin d) (Fin d) ℝ)
    (b x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := b - toEuclideanCLM (𝕜 := ℝ) A x

/-- Definitional unfolding of `cgResidual`. -/
theorem cgResidual_def (A : Matrix (Fin d) (Fin d) ℝ) (b x : EuclideanSpace ℝ (Fin d)) :
    cgResidual A b x = b - toEuclideanCLM (𝕜 := ℝ) A x := by rfl

/-- Step-size scalar $\alpha = \langle s, r \rangle / \langle s, A s \rangle$ in Conjugate
Gradient. -/
noncomputable def cgAlpha (A : Matrix (Fin d) (Fin d) ℝ) (s r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪s, r⟫ / ⟪s, toEuclideanCLM (𝕜 := ℝ) A s⟫

/-- Definitional unfolding of `cgAlpha`. -/
theorem cgAlpha_def (A : Matrix (Fin d) (Fin d) ℝ) (s r : EuclideanSpace ℝ (Fin d)) :
    cgAlpha A s r = ⟪s, r⟫ / ⟪s, toEuclideanCLM (𝕜 := ℝ) A s⟫ := by rfl

/-- Direction-update scalar $\beta = \langle r_{\mathrm{next}}, r_{\mathrm{next}} \rangle /
\langle r, r \rangle$ in Conjugate Gradient. -/
noncomputable def cgBeta (rNext r : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪rNext, rNext⟫ / ⟪r, r⟫

/-- Definitional unfolding of `cgBeta`. -/
theorem cgBeta_def (rNext r : EuclideanSpace ℝ (Fin d)) :
    cgBeta rNext r = ⟪rNext, rNext⟫ / ⟪r, r⟫ := by rfl

/-- Non-termination predicate for a Conjugate Gradient state `(x, s)`: residual `b - A x ≠ 0` and
$A$-energy `⟪s, A s⟫ ≠ 0` so neither `cgAlpha` nor `cgBeta` divides by zero. -/
def cgActive (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : Prop :=
  cgResidual A b state.1 ≠ 0 ∧ ⟪state.2, toEuclideanCLM (𝕜 := ℝ) A state.2⟫ ≠ 0

@[simp] theorem cgActive_iff (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    cgActive A b state ↔
      cgResidual A b state.1 ≠ 0 ∧ ⟪state.2, toEuclideanCLM (𝕜 := ℝ) A state.2⟫ ≠ 0 :=
  Iff.rfl

/-- One state-transition step $(x, s) \mapsto (x', s')$ of the Conjugate Gradient recurrence,
explicitly halting at `(state.1, 0)` once the residual vanishes or `⟪s, A s⟫ = 0`. -/
noncomputable def cgStep (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  let r := cgResidual A b state.1
  if r = 0 ∨ ⟪state.2, toEuclideanCLM (𝕜 := ℝ) A state.2⟫ = 0 then
    (state.1, 0)
  else
    let x' := state.1 + cgAlpha A state.2 r • state.2
    let r' := cgResidual A b x'
    (x', r' + cgBeta r' r • state.2)

/-- Definitional unfolding of `cgStep` on an active (non-terminated) state. -/
theorem cgStep_of_cgActive {A : Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d)}
    {state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hact : cgActive A b state) :
    cgStep A b state =
      (state.1 + cgAlpha A state.2 (cgResidual A b state.1) • state.2,
        let r := cgResidual A b state.1
        let r' := cgResidual A b (state.1 + cgAlpha A state.2 r • state.2)
        r' + cgBeta r' r • state.2) := by
  dsimp only [cgStep]
  split_ifs with h
  · exact (not_or.mpr ⟨hact.1, hact.2⟩ h).elim
  · rfl

/-- `cgStep` halts cleanly at `(state.1, 0)` when `¬ cgActive A b state`. -/
theorem cgStep_of_not_cgActive {A : Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d)}
    {state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinact : ¬ cgActive A b state) : cgStep A b state = (state.1, 0) := by
  dsimp only [cgStep]
  split_ifs with h
  · rfl
  · exact (hinact ⟨(not_or.mp h).1, (not_or.mp h).2⟩).elim

/-- The $m$-th Conjugate Gradient iterate $x_m$ initialized at $(x_0, b - A x_0)$. -/
noncomputable def cgIterate (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((cgStep A b)^[m] (x₀, cgResidual A b x₀)).1

/-- Definitional unfolding of `cgIterate`. -/
theorem cgIterate_def (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    cgIterate A b m x₀ = ((cgStep A b)^[m] (x₀, cgResidual A b x₀)).1 := by rfl

@[simp] theorem cgIterate_zero (A : Matrix (Fin d) (Fin d) ℝ) (b x₀ : EuclideanSpace ℝ (Fin d)) :
    cgIterate A b 0 x₀ = x₀ := by rfl

/-- Conjugate Gradient has not terminated prior to step `m`: every iterate `k < m` is active,
guaranteeing nonzero denominators in `cgAlpha` and `cgBeta` for all `k < m`. -/
def cgNotTerminated (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k < m, cgActive A b ((cgStep A b)^[k] (x₀, cgResidual A b x₀))

@[simp] theorem cgNotTerminated_iff (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    cgNotTerminated A b m x₀ ↔
      ∀ k < m, cgActive A b ((cgStep A b)^[k] (x₀, cgResidual A b x₀)) := Iff.rfl

/-- An exact solution $x$ of $A x = b$ has already converged at $m' = 0$ (`¬ cgActive`,
`¬ cgNotTerminated` for $m > 0$), and the guarded recurrence stays at $x$ for all $m$ without
performing zero divisions. -/
theorem cgIterate_fixed {A : Matrix (Fin d) (Fin d) ℝ} {b x : EuclideanSpace ℝ (Fin d)}
    (hAx : toEuclideanCLM (𝕜 := ℝ) A x = b) :
    (∀ m, cgIterate A b m x = x) ∧
      (∀ m > 0, ¬ cgNotTerminated A b m x) := by
  have hr : cgResidual A b x = 0 := by rw [cgResidual_def, hAx, sub_self]
  have hstep : cgStep A b (x, 0) = (x, 0) :=
    cgStep_of_not_cgActive fun hact ↦ hact.1 hr
  have hiter : ∀ m, (cgStep A b)^[m] (x, 0) = (x, 0) := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hstep]
  refine ⟨fun m ↦ by rw [cgIterate_def, hr, hiter m], fun m hm hnt ↦ ?_⟩
  have hact0 := hnt 0 hm
  simp only [Function.iterate_zero, id_eq] at hact0
  exact hact0.1 hr

/-- For positive-definite $A = \mathrm{diag}(1, 2)$ on $\mathbb{R}^2$ and $b = 0$, every
non-converged initial vector $x_0$ (`cgResidual A 0 x₀ ≠ 0`) is strictly active at step 1
(`cgNotTerminated A 0 1 x₀`), and `cgIterate A 0 1` is not an affine map on the well-defined
non-converged domain `{x₀ | cgResidual A 0 x₀ ≠ 0}`. -/
theorem cgIterate_one_not_affine :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    A.PosDef ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 2), cgResidual A 0 x₀ ≠ 0 → cgNotTerminated A 0 1 x₀) ∧
      ¬ ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (f : EuclideanSpace ℝ (Fin 2)),
        ∀ x₀ : EuclideanSpace ℝ (Fin 2), cgResidual A 0 x₀ ≠ 0 →
          cgIterate A 0 1 x₀ = toEuclideanCLM (𝕜 := ℝ) G x₀ + f := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hnt : ∀ x₀ : EuclideanSpace ℝ (Fin 2),
      cgResidual A 0 x₀ ≠ 0 → cgNotTerminated A 0 1 x₀ := by
    intro x₀ hx₀ k hk
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    simp only [Function.iterate_zero, id_eq, cgActive_iff]
    refine ⟨hx₀, ne_of_gt ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    exact hA.dotProduct_mulVec_pos fun h0 ↦ hx₀ (WithLp.ofLp_injective 2 h0)
  refine ⟨hA, hnt, fun ⟨G, f, hGf⟩ ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let u2 : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • u
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hr_u : cgResidual A 0 u ≠ 0 := by
    intro h0
    have h := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    simp [cgResidual_def, A, u, mulVec_diagonal] at h
  have hr_u2 : cgResidual A 0 u2 ≠ 0 := by
    intro h0
    have h := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    simp [cgResidual_def, A, u2, u, mulVec_diagonal] at h
  have hr_v : cgResidual A 0 v ≠ 0 := by
    intro h0
    have h := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
    simp [cgResidual_def, A, v, mulVec_diagonal] at h
  have hr_uv : cgResidual A 0 (u + v) ≠ 0 := by
    intro h0
    have h := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    simp [cgResidual_def, A, u, v, mulVec_diagonal] at h
  have hstep_active : ∀ x₀ : EuclideanSpace ℝ (Fin 2), cgResidual A 0 x₀ ≠ 0 →
      cgIterate A 0 1 x₀ =
        x₀ + cgAlpha A (cgResidual A 0 x₀) (cgResidual A 0 x₀) • cgResidual A 0 x₀ := by
    intro x₀ hx₀
    have hact : cgActive A 0 (x₀, cgResidual A 0 x₀) := by
      simpa only [Function.iterate_zero, id_eq] using hnt x₀ hx₀ 0 Nat.one_pos
    rw [cgIterate_def, Function.iterate_one, cgStep_of_cgActive hact]
  have hu : cgIterate A 0 1 u = 0 := by
    rw [hstep_active u hr_u]
    ext i; fin_cases i <;> simp [cgResidual_def, cgAlpha_def, A, u, mulVec_diagonal,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hu2 : cgIterate A 0 1 u2 = 0 := by
    rw [hstep_active u2 hr_u2]
    ext i; fin_cases i <;> simp [cgResidual_def, cgAlpha_def, A, u2, u, mulVec_diagonal,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]; norm_num
  have hv : cgIterate A 0 1 v = 0 := by
    rw [hstep_active v hr_v]
    ext i; fin_cases i <;> simp [cgResidual_def, cgAlpha_def, A, v, mulVec_diagonal,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]; norm_num
  have hGu : toEuclideanCLM (𝕜 := ℝ) G u = 0 := by
    have h1 := hGf u hr_u; rw [hu] at h1
    have h2 := hGf u2 hr_u2; rw [hu2] at h2
    have hsub : toEuclideanCLM (𝕜 := ℝ) G u2 - toEuclideanCLM (𝕜 := ℝ) G u = 0 := by
      calc toEuclideanCLM (𝕜 := ℝ) G u2 - toEuclideanCLM (𝕜 := ℝ) G u
          = (toEuclideanCLM (𝕜 := ℝ) G u2 + f) - (toEuclideanCLM (𝕜 := ℝ) G u + f) := by abel
        _ = 0 - 0 := by rw [← h2, ← h1]
        _ = 0 := sub_zero 0
    have h2u : toEuclideanCLM (𝕜 := ℝ) G u2 = (2 : ℝ) • toEuclideanCLM (𝕜 := ℝ) G u := by
      dsimp only [u2]; rw [map_smul]
    rw [h2u, two_smul, add_sub_cancel_right] at hsub
    exact hsub
  have hf : f = 0 := by
    have h1 := hGf u hr_u; rw [hu, hGu, zero_add] at h1; exact h1.symm
  have hGv : toEuclideanCLM (𝕜 := ℝ) G v = 0 := by
    have h3 := hGf v hr_v; rw [hv, hf, add_zero] at h3; exact h3.symm
  have huv_lin : cgIterate A 0 1 (u + v) = 0 := by
    rw [hGf (u + v) hr_uv, map_add, hGu, hGv, hf, add_zero, add_zero]
  have huv_val : (cgIterate A 0 1 (u + v)) 0 = 4 / 9 := by
    rw [hstep_active (u + v) hr_uv]
    simp [cgResidual_def, cgAlpha_def, A, u, v, mulVec_diagonal,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    norm_num
  have h0_coord := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) huv_lin
  simp [huv_val] at h0_coord

/-- For positive-definite $A = \mathrm{diag}(1, 2)$ on $\mathbb{R}^2$ and $b = 0$, the Conjugate
Gradient iteration from $x_0 = (1, 1)$ stays active through two steps, reaches the exact solution
$x_2 = 0$ at step 2, differs from iterating the 1-step map twice, and therefore is not stationary
(`¬ ∃ S, ∀ m x, cgIterate A 0 m x = S^[m] x`). -/
theorem cgIterate_one_not_stationary :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    A.PosDef ∧ cgNotTerminated A 0 2 x₀ ∧ cgIterate A 0 2 x₀ = 0 ∧
      cgIterate A 0 2 x₀ ≠ cgIterate A 0 1 (cgIterate A 0 1 x₀) ∧
      ¬ ∃ S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        ∀ m x, cgIterate A 0 m x = S^[m] x := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hact0 : cgActive A 0 (x₀, cgResidual A 0 x₀) := by
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have h := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
      simp [cgResidual_def, A, x₀, mulVec_diagonal] at h
    · simp [cgResidual_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mulVec,
        Matrix.diagonal_apply, Fin.sum_univ_two, A, x₀] at h0
      norm_num at h0
  have hstep1 : (cgStep A 0)^[1] (x₀, cgResidual A 0 x₀) =
      (WithLp.toLp 2 ![(4 / 9 : ℝ), -(1 / 9)],
        WithLp.toLp 2 ![-(40 / 81 : ℝ), 10 / 81]) := by
    rw [Function.iterate_one, cgStep_of_cgActive hact0]
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i) <;>
      simp [cgResidual_def, cgAlpha_def, cgBeta_def, A, x₀, mulVec, dotProduct,
        Matrix.diagonal_apply, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] <;> norm_num
  have hact1 : cgActive A 0 ((cgStep A 0)^[1] (x₀, cgResidual A 0 x₀)) := by
    rw [hstep1]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have h := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
      simp [cgResidual_def, A, mulVec, dotProduct, Matrix.diagonal_apply] at h
    · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mulVec,
        Matrix.diagonal_apply, Fin.sum_univ_two, A] at h0
      norm_num at h0
  have hnt : cgNotTerminated A 0 2 x₀ := fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simpa using hact0
    · exact hact1
  have hx₂ : cgIterate A 0 2 x₀ = 0 := by
    rw [cgIterate_def, Function.iterate_succ_apply', cgStep_of_cgActive hact1, hstep1]
    ext i; fin_cases i <;>
      simp [cgResidual_def, cgAlpha_def, A, mulVec, dotProduct, Matrix.diagonal_apply,
        EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two] <;> norm_num
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(4 / 9 : ℝ), -(1 / 9)]
  have hx₁_eq : cgIterate A 0 1 x₀ = x₁ := by rw [cgIterate_def, hstep1]
  have hact_x₁ : cgActive A 0 (x₁, cgResidual A 0 x₁) := by
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have h := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
      simp [cgResidual_def, A, x₁, mulVec, dotProduct, Matrix.diagonal_apply] at h
    · simp [cgResidual_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mulVec,
        Matrix.diagonal_apply, Fin.sum_univ_two, A, x₁] at h0
      norm_num at h0
  have hx₁_step : cgIterate A 0 1 (cgIterate A 0 1 x₀) =
      WithLp.toLp 2 ![(2 / 27 : ℝ), 2 / 27] := by
    rw [hx₁_eq, cgIterate_def, Function.iterate_one, cgStep_of_cgActive hact_x₁]
    ext i; fin_cases i <;>
      simp [cgResidual_def, cgAlpha_def, A, x₁, mulVec, dotProduct, Matrix.diagonal_apply,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two] <;> norm_num
  have hne : cgIterate A 0 2 x₀ ≠ cgIterate A 0 1 (cgIterate A 0 1 x₀) := by
    rw [hx₂, hx₁_step]; intro h0
    have h := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    simp at h; norm_num at h
  refine ⟨hA, hnt, hx₂, hne, fun ⟨S, hS⟩ ↦ hne ?_⟩
  have h1 : ∀ x, cgIterate A 0 1 x = S x := fun x ↦ by simpa using hS 1 x
  rw [hS 2 x₀, Function.iterate_succ_apply', Function.iterate_one, ← h1 x₀, ← h1 _]

end ClassicalExamples

/-! ### Probabilistic Iterative Methods and Contraction -/

section ProbabilisticContraction

/-- Recursive lifting of a first-degree iterative method `P : ℕ → E → E` to measures on $E$:
$\mu_0$ at $m = 0$ and $\mu_{m+1} = (P_m)_\# \mu_m$. -/
noncomputable def probabilisticIterate {E : Type*} [MeasurableSpace E]
    (P : ℕ → E → E) : ℕ → Measure E → Measure E
  | 0, μ₀ => μ₀
  | m + 1, μ₀ => (probabilisticIterate P m μ₀).map (P m)

@[simp]
theorem probabilisticIterate_zero {E : Type*} [MeasurableSpace E]
    (P : ℕ → E → E) (μ₀ : Measure E) : probabilisticIterate P 0 μ₀ = μ₀ := by rfl

@[simp]
theorem probabilisticIterate_succ {E : Type*} [MeasurableSpace E]
    (P : ℕ → E → E) (m : ℕ) (μ₀ : Measure E) :
    probabilisticIterate P (m + 1) μ₀ = (probabilisticIterate P m μ₀).map (P m) := by rfl

/-- When each step map `P k` ($k < m$) is measurable, `probabilisticIterate P m μ₀` equals the
pushforward of $\mu_0$ under `firstDegreeCumul P m`. -/
theorem probabilisticIterate_eq_map_firstDegreeCumul {E : Type*} [MeasurableSpace E]
    {P : ℕ → E → E} (m : ℕ) (hP : ∀ k < m, Measurable (P k)) (μ₀ : Measure E) :
    probabilisticIterate P m μ₀ = μ₀.map (firstDegreeCumul P m) := by
  induction m with
  | zero => simp [firstDegreeCumul]
  | succ m ih =>
    have hPm : ∀ k < m, Measurable (P k) := fun k hk ↦ hP k (Nat.lt_succ_of_lt hk)
    rw [probabilisticIterate_succ, ih hPm,
      Measure.map_map (hP m (Nat.lt_succ_self m)) (measurable_firstDegreeCumul_lt m hPm)]
    rfl

/-- Lifting measurable step maps preserves `IsProbabilityMeasure`. -/
theorem isProbabilityMeasure_probabilisticIterate {E : Type*} [MeasurableSpace E]
    {P : ℕ → E → E} (m : ℕ) (hP : ∀ k < m, Measurable (P k))
    (μ₀ : Measure E) [hμ₀ : IsProbabilityMeasure μ₀] :
    IsProbabilityMeasure (probabilisticIterate P m μ₀) := by
  rw [probabilisticIterate_eq_map_firstDegreeCumul m hP μ₀]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_firstDegreeCumul_lt m hP).aemeasurable).mpr hμ₀

/-- Explicit witness on $\mathbb{R}^2$ that `probabilisticIterate` need not keep mass inside the
initial support $\{v_0\}$. -/
theorem exists_probabilisticIterate_not_pos_support :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x v₀ : EuclideanSpace ℝ (Fin 2))
      (ω : ℝ) (μ₀ : Measure (EuclideanSpace ℝ (Fin 2))),
      IsUnit A ∧ toEuclideanCLM (𝕜 := ℝ) A x = b ∧ 0 < ω ∧
        IsProbabilityMeasure μ₀ ∧ μ₀ {v₀} = 1 ∧
        (probabilisticIterate
          (fun _ v ↦ WithLp.toLp 2 (A.richardsonStep ω b.ofLp v.ofLp)) 1 μ₀) {v₀} = 0 := by
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  let step : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ WithLp.toLp 2 ((1 : Matrix (Fin 2) (Fin 2) ℝ).richardsonStep 3 b.ofLp v.ofLp)
  have hstep_eq : step = fun v ↦ toEuclideanCLM (𝕜 := ℝ)
      (richardsonG 3 (1 : Matrix (Fin 2) (Fin 2) ℝ)) v + richardsonF 3 b :=
    funext (richardsonStep_toLp_eq_linear 3 1 b)
  have hmeas : Measurable step := by rw [hstep_eq]; fun_prop
  refine ⟨1, b, b, v₀, 3, Measure.dirac v₀, isUnit_one, by simp, by norm_num, inferInstance,
    Measure.dirac_apply_of_mem (Set.mem_singleton v₀), ?_⟩
  rw [probabilisticIterate_succ, probabilisticIterate_zero, Measure.map_dirac' hmeas]
  have hnot : step v₀ ∉ ({v₀} : Set _) := by
    rw [Set.mem_singleton_iff]; intro h
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    simp [step, Matrix.richardsonStep_def, b, v₀] at h0; norm_num at h0
  rw [Measure.dirac_apply' _ (measurableSet_singleton v₀), Set.indicator_of_notMem hnot]

/-- Complement of a metric ball as a norm superlevel set:
$(B_\delta(x))^\mathsf{c} = \{v \mid \delta \le \|x - v\|\}$. -/
theorem compl_ball_eq_setOf_le_norm_sub {E : Type*} [SeminormedAddCommGroup E]
    (x : E) (δ : ℝ) : (Metric.ball x δ)ᶜ = {v : E | δ ≤ ‖x - v‖} := by
  ext v
  simp only [Set.mem_compl_iff, Metric.mem_ball, Set.mem_ofPred_eq, not_lt, dist_comm,
    dist_eq_norm]

/-- Moment Markov/Chebyshev inequality on any measurable seminormed space $E$:
for $k > 0$ and $\delta > 0$, if $v \mapsto \|x - v\|^k$ is $\mu$-integrable, then
$\mu^{\mathrm{real}}(B_\delta(x)^\mathsf{c}) \le \delta^{-k} \int \|x - v\|^k \, d\mu(v)$. -/
theorem meas_ge_le_div_rpow_integral {E : Type*} [MeasurableSpace E]
    [SeminormedAddCommGroup E] (μ : Measure E) (x : E) {k δ : ℝ}
    (hk : 0 < k) (hδ : 0 < δ) (hint : Integrable (fun v ↦ ‖x - v‖ ^ k) μ) :
    μ.real (Metric.ball x δ)ᶜ ≤ (1 / δ ^ k) * ∫ v, ‖x - v‖ ^ k ∂μ := by
  have hset : (Metric.ball x δ)ᶜ = {v : E | δ ^ k ≤ ‖x - v‖ ^ k} := by
    rw [compl_ball_eq_setOf_le_norm_sub]
    ext v; exact (Real.rpow_le_rpow_iff hδ.le (norm_nonneg _) hk).symm
  have hmarkov : δ ^ k * μ.real {v : E | δ ^ k ≤ ‖x - v‖ ^ k} ≤ ∫ v, ‖x - v‖ ^ k ∂μ :=
    mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun v ↦ Real.rpow_nonneg (norm_nonneg _) k) hint (δ ^ k)
  rw [hset, one_div]
  exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hδ k)).mpr hmarkov

/-- Extended non-negative real (`ℝ≥0∞`) contraction inequality for `probabilisticIterate`,
requiring no moment-integrability hypothesis on $\mu_0$. -/
theorem iterative_contraction_ennreal {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [BorelSpace E] {P : ℕ → E → E} {x : E} {φ : ℕ → ℝ}
    (hmeas : ∀ n, Measurable (P n))
    (hbound : ∀ m ≥ 1, ∀ x₀ : E, ‖x - firstDegreeCumul P m x₀‖ ≤ φ m * ‖x - x₀‖)
    {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) {m : ℕ} (hm : 1 ≤ m) (μ₀ : Measure E) :
    (probabilisticIterate P m μ₀) (Metric.ball x δ)ᶜ ≤
      ENNReal.ofReal ((φ m / δ) ^ k) * ∫⁻ v, ENNReal.ofReal (‖x - v‖ ^ k) ∂μ₀ := by
  by_cases hex : ∃ v₀ : E, v₀ ≠ x
  · rcases hex with ⟨v₀, hv₀⟩
    have hφ_nonneg : 0 ≤ φ m :=
      nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hbound m hm v₀))
        (norm_pos_iff.mpr (sub_ne_zero.mpr hv₀.symm))
    let F := firstDegreeCumul P m
    have hF : Measurable F := measurable_firstDegreeCumul hmeas m
    let μm := probabilisticIterate P m μ₀
    have hμm : μm = μ₀.map F := probabilisticIterate_eq_map_firstDegreeCumul m (fun k _ ↦ hmeas k) _
    have hset : (Metric.ball x δ)ᶜ =
        {w : E | ENNReal.ofReal (δ ^ k) ≤ ENNReal.ofReal (‖x - w‖ ^ k)} := by
      rw [compl_ball_eq_setOf_le_norm_sub]
      ext w
      simp only [Set.mem_ofPred_eq,
        ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (norm_nonneg _) k)]
      exact (Real.rpow_le_rpow_iff hδ.le (norm_nonneg _) hk).symm
    have hmeas_g : Measurable (fun w : E ↦ ENNReal.ofReal (‖x - w‖ ^ k)) := by fun_prop
    have hδk : 0 < δ ^ k := Real.rpow_pos_of_pos hδ k
    have hε0 : ENNReal.ofReal (δ ^ k) ≠ 0 := (ENNReal.ofReal_pos.mpr hδk).ne'
    have hεtop : ENNReal.ofReal (δ ^ k) ≠ ∞ := ENNReal.ofReal_ne_top
    have hmarkov : ENNReal.ofReal (δ ^ k) * μm (Metric.ball x δ)ᶜ ≤
        ∫⁻ w, ENNReal.ofReal (‖x - w‖ ^ k) ∂μm := by
      rw [hset]; exact mul_meas_ge_le_lintegral hmeas_g (ENNReal.ofReal (δ ^ k))
    have hlint : ∫⁻ w, ENNReal.ofReal (‖x - w‖ ^ k) ∂μm ≤
        ENNReal.ofReal (φ m ^ k) * ∫⁻ v, ENNReal.ofReal (‖x - v‖ ^ k) ∂μ₀ := by
      rw [hμm, lintegral_map hmeas_g hF, ← lintegral_const_mul _ hmeas_g]
      refine lintegral_mono fun v ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hφ_nonneg k),
        ← Real.mul_rpow hφ_nonneg (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (norm_nonneg _) (hbound m hm v) hk.le)
    have hcombined := hmarkov.trans hlint
    have hmul : (ENNReal.ofReal (δ ^ k))⁻¹ * (ENNReal.ofReal (δ ^ k) * μm (Metric.ball x δ)ᶜ) ≤
        (ENNReal.ofReal (δ ^ k))⁻¹ *
          (ENNReal.ofReal (φ m ^ k) * ∫⁻ v, ENNReal.ofReal (‖x - v‖ ^ k) ∂μ₀) := by gcongr
    rw [← mul_assoc, ENNReal.inv_mul_cancel hε0 hεtop, one_mul] at hmul
    have hdiv : ENNReal.ofReal ((φ m / δ) ^ k) =
        (ENNReal.ofReal (δ ^ k))⁻¹ * ENNReal.ofReal (φ m ^ k) := by
      rw [Real.div_rpow hφ_nonneg hδ.le, ENNReal.ofReal_div_of_pos hδk, div_eq_mul_inv, mul_comm]
    rw [hdiv, mul_assoc]; exact hmul
  · push Not at hex
    have hempty : (Metric.ball x δ)ᶜ = (∅ : Set E) := by ext v; simp [hex v, hδ]
    simp [hempty]

/-- Probabilistic contraction inequality for a first-degree iterative method: if the cumulative map
`firstDegreeCumul P m` contracts the error to $x$ by factor $\varphi(m)$ for $m \ge 1$, then for
all $k > 0$ and $\delta > 0$ with $v \mapsto \|x - v\|^k$ integrable under $\mu_0$,
$\mu_m^{\mathrm{real}}(B_\delta(x)^\mathsf{c}) \le (\varphi(m) / \delta)^k \int \|x - v\|^k
d\mu_0(v)$. -/
theorem iterative_contraction {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [BorelSpace E] {P : ℕ → E → E} {x : E} {φ : ℕ → ℝ}
    (hmeas : ∀ n, Measurable (P n))
    (hbound : ∀ m ≥ 1, ∀ x₀ : E, ‖x - firstDegreeCumul P m x₀‖ ≤ φ m * ‖x - x₀‖)
    {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) {m : ℕ} (hm : 1 ≤ m)
    {μ₀ : Measure E} (hint : Integrable (fun v ↦ ‖x - v‖ ^ k) μ₀) :
    (probabilisticIterate P m μ₀).real (Metric.ball x δ)ᶜ ≤
      (φ m / δ) ^ k * ∫ v, ‖x - v‖ ^ k ∂μ₀ := by
  by_cases hex : ∃ v₀ : E, v₀ ≠ x
  · rcases hex with ⟨v₀, hv₀⟩
    have hφ : 0 ≤ φ m := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hbound m hm v₀))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hv₀.symm))
    have hnn : ∀ v : E, 0 ≤ ‖x - v‖ ^ k := fun v ↦ Real.rpow_nonneg (norm_nonneg _) k
    have henn := iterative_contraction_ennreal hmeas hbound hk hδ hm μ₀
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hφ hδ.le) k)] at henn
    rw [measureReal_def,
      ← ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (div_nonneg hφ hδ.le) k)
        (integral_nonneg hnn))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
  · push Not at hex
    have hempty : (Metric.ball x δ)ᶜ = (∅ : Set E) := by ext v; simp [hex v, hδ]
    have hzero : (fun v : E ↦ ‖x - v‖ ^ k) = fun _ ↦ 0 := by
      funext v; rw [hex v, sub_self, norm_zero, Real.zero_rpow hk.ne']
    rw [hempty, measureReal_empty, hzero, integral_zero, mul_zero]

/-- Asymptotic concentration of `probabilisticIterate P m μ₀` onto $x$: when $\varphi(m) \to 0$ as
$m \to \infty$ and $\int \|x - v\|^k \, d\mu_0(v) < \infty$, the mass outside $B_\delta(x)$
converges to $0$. -/
theorem tendsto_probabilisticIterate_compl_ball_zero {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [BorelSpace E] {P : ℕ → E → E} {x : E} {φ : ℕ → ℝ}
    (hmeas : ∀ n, Measurable (P n))
    (hbound : ∀ m ≥ 1, ∀ x₀ : E, ‖x - firstDegreeCumul P m x₀‖ ≤ φ m * ‖x - x₀‖)
    (hφ : Tendsto φ atTop (nhds 0)) {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ)
    {μ₀ : Measure E} (hint : Integrable (fun v ↦ ‖x - v‖ ^ k) μ₀) :
    Tendsto (fun m ↦ (probabilisticIterate P m μ₀).real (Metric.ball x δ)ᶜ) atTop (nhds 0) := by
  have hdiv : Tendsto (fun m ↦ φ m / δ) atTop (nhds 0) := by simpa using hφ.div_const δ
  have hrpow : Tendsto (fun m ↦ (φ m / δ) ^ k) atTop (nhds 0) := by
    have hc := (Real.continuousAt_rpow_const 0 k (Or.inr hk.le)).tendsto
    rw [Real.zero_rpow hk.ne'] at hc; exact hc.comp hdiv
  have hupper : Tendsto (fun m ↦ (φ m / δ) ^ k * ∫ v, ‖x - v‖ ^ k ∂μ₀) atTop (nhds 0) := by
    simpa using hrpow.mul_const (∫ v, ‖x - v‖ ^ k ∂μ₀)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hupper
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact iterative_contraction hmeas hbound hk hδ hm hint

/-- Smooth full-support Gaussian counterexample on $\mathbb{R}^2$ showing that if the cumulative
error bound in `iterative_contraction` is replaced by the literal single-step bound
$\|\mathbf{x}^* - P_m(\mathbf{v})\| \le \varphi(m)\|\mathbf{x}^* - \mathbf{v}\|$ (while keeping
nonsingular $\mathbf{A}$, nonzero $\mathbf{b}$, fixed point $P_m(\mathbf{x}^*) = \mathbf{x}^*$,
$\varphi(m) \to 0$, and Gaussian prior $\mu_0 = \mathcal{N}(\mathbf{x}^*, \mathbf{I}_2)$), then the
bound at $m = 2$, $k = 2$, $\delta = 1$ fails strictly. -/
theorem exists_counterexample_iterative_contraction_stepwise :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x : EuclideanSpace ℝ (Fin 2))
      (P : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (φ : ℕ → ℝ) (μ₀ : Measure (EuclideanSpace ℝ (Fin 2))),
      IsUnit A ∧ b ≠ 0 ∧ toEuclideanCLM (𝕜 := ℝ) A x = b ∧
        μ₀ = multivariateGaussian x 1 ∧ IsProbabilityMeasure μ₀ ∧
        (∀ n, Measurable (P n)) ∧ (∀ n, P n x = x) ∧ Tendsto φ atTop (nhds 0) ∧
        (∀ m ≥ 1, ∀ v, ‖x - P (m - 1) v‖ ≤ φ m * ‖x - v‖) ∧
        Integrable (fun v ↦ ‖x - v‖ ^ (2 : ℝ)) μ₀ ∧
        ¬ ((probabilisticIterate P 2 μ₀).real (Metric.ball x 1)ᶜ ≤
            (φ 2 / 1) ^ (2 : ℝ) * ∫ v, ‖x - v‖ ^ (2 : ℝ) ∂μ₀) := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let P : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
    | 0 => fun v ↦ x + (10 : ℝ) • (v - x)
    | n + 1 => fun v ↦ x + (1 / ((n + 2 : ℕ) : ℝ)) • (v - x)
  let φ : ℕ → ℝ | 0 => 0 | 1 => 10 | n + 2 => 1 / ((n + 2 : ℕ) : ℝ)
  let ν : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let g : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun y ↦ x + WithLp.toLp 2 y
  have hg : Measurable g := by fun_prop
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian x 1
  have hμ₀_eq : μ₀ = ν.map g := by
    have hshift : μ₀ = (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (x + ·) := by
      simpa [μ₀] using (TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one x 1).symm
    rw [hshift, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
      Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have hsq_int : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_sq
  have heval_mp := fun i : Fin 2 ↦
    MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i
  have hcoord_int : ∀ i : Fin 2, Integrable (fun y : Fin 2 → ℝ ↦ y i ^ 2) ν := fun i ↦
    (heval_mp i).integrable_comp hsq_int.aestronglyMeasurable |>.mpr hsq_int
  have hcoord_val : ∀ i : Fin 2, (∫ y : Fin 2 → ℝ, y i ^ 2 ∂ν) = 1 := fun i ↦ by
    have h : (∫ t : ℝ, t ^ 2 ∂ν.map (Function.eval i)) = 1 := by
      rw [(heval_mp i).map_eq]; simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
    rwa [integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)] at h
  have hnorm_comp : (fun y : Fin 2 → ℝ ↦ ‖x - g y‖ ^ (2 : ℝ)) = fun y ↦ y 0 ^ 2 + y 1 ^ 2 := by
    funext y; have hsub : x - g y = -WithLp.toLp 2 y := by simp [g]
    rw [hsub, norm_neg, Real.rpow_ofNat, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  have hcont_norm : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖x - v‖ ^ (2 : ℝ)) :=
    (continuous_const.sub continuous_id).norm.rpow_const fun _ ↦ Or.inr (by norm_num)
  have hint_μ₀ : Integrable (fun v ↦ ‖x - v‖ ^ (2 : ℝ)) μ₀ := by
    rw [hμ₀_eq, integrable_map_measure hcont_norm.measurable.aestronglyMeasurable hg.aemeasurable]
    change Integrable (fun y : Fin 2 → ℝ ↦ ‖x - g y‖ ^ (2 : ℝ)) ν
    rw [hnorm_comp]; exact (hcoord_int 0).add (hcoord_int 1)
  have hP_meas : ∀ n, Measurable (P n) := fun n ↦ by cases n <;> fun_prop
  refine ⟨1, x, x, P, φ, μ₀, isUnit_one,
    fun hx ↦ by have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hx; simp [x] at h0,
    by simp, rfl, inferInstance, hP_meas, fun n ↦ by cases n <;> simp [P], ?_, ?_, hint_μ₀, ?_⟩
  · refine tendsto_one_div_atTop_nhds_zero_nat.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; simp [φ]
  · intro m hm v; match m, hm with
    | 1, _ =>
      have hsub : x - P 0 v = -((10 : ℝ) • (v - x)) := by simp [P]
      rw [show (1 : ℕ) - 1 = 0 from rfl, hsub, norm_neg, norm_smul, Real.norm_eq_abs,
        norm_sub_rev v x]; norm_num [φ]
    | n + 2, _ =>
      have hsub : x - P (n + 1) v = -((1 / ((n + 2 : ℕ) : ℝ)) • (v - x)) := by simp [P]
      rw [show n + 2 - 1 = n + 1 from rfl, hsub, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), norm_sub_rev v x]
  · have hint_val : (∫ v, ‖x - v‖ ^ (2 : ℝ) ∂μ₀) = 2 := by
      rw [hμ₀_eq, integral_map hg.aemeasurable hcont_norm.measurable.aestronglyMeasurable]
      change (∫ y : Fin 2 → ℝ, ‖x - g y‖ ^ (2 : ℝ) ∂ν) = 2
      rw [hnorm_comp, integral_add (hcoord_int 0) (hcoord_int 1), hcoord_val 0, hcoord_val 1]
      norm_num
    have hrhs : (φ 2 / 1) ^ (2 : ℝ) * ∫ v, ‖x - v‖ ^ (2 : ℝ) ∂μ₀ = 1 / 2 := by
      rw [hint_val]; change ((1 / ((0 + 2 : ℕ) : ℝ)) / 1) ^ (2 : ℝ) * 2 = 1 / 2; norm_num
    let I := Set.Ioo (-(1 / 5 : ℝ)) (1 / 5)
    have hioo_le : (gaussianReal 0 1).real I ≤ 2 / 5 := by
      rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
          fun t _ ↦ gaussianPDFReal_nonneg 0 1 t)]
      have hpdf_le : ∀ t : ℝ, gaussianPDFReal 0 1 t ≤ 1 := fun t ↦ by
        rw [gaussianPDFReal_def]
        have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * (1 : ℝ≥0)) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          simp only [NNReal.coe_one, mul_one]; linarith [Real.two_le_pi]
        have hexp : Real.exp (-(t - 0) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 := by
          rw [Real.exp_le_one_iff]; simp only [sub_zero, NNReal.coe_one, mul_one]
          linarith [sq_nonneg t]
        nlinarith [inv_le_one_of_one_le₀ hsqrt, Real.exp_nonneg (-(t - 0) ^ 2 / (2 * (1 : ℝ≥0)))]
      refine (setIntegral_mono (integrable_gaussianPDFReal 0 1).integrableOn
        (by simp) hpdf_le).trans_eq (by simp [Real.volume_real_Ioo]; norm_num)
    have htail_1d : 3 / 5 ≤ (gaussianReal 0 1).real Iᶜ := by
      rw [probReal_compl_eq_one_sub measurableSet_Ioo]; linarith
    have hlhs : 3 / 5 ≤ (probabilisticIterate P 2 μ₀).real (Metric.ball x 1)ᶜ := by
      have heval_eq : ν.real (Function.eval 0 ⁻¹' Iᶜ) = (gaussianReal 0 1).real Iᶜ := by
        rw [← (heval_mp 0).map_eq, measureReal_def, measureReal_def,
          Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioo.compl]
      have hiter_eq : probabilisticIterate P 2 μ₀ = ν.map (firstDegreeCumul P 2 ∘ g) := by
        rw [probabilisticIterate_eq_map_firstDegreeCumul 2 (fun k _ ↦ hP_meas k) μ₀, hμ₀_eq,
          Measure.map_map (measurable_firstDegreeCumul hP_meas 2) hg]
      rw [hiter_eq, measureReal_def,
        Measure.map_apply ((measurable_firstDegreeCumul hP_meas 2).comp hg)
          Metric.isOpen_ball.measurableSet.compl, ← measureReal_def]
      refine htail_1d.trans (heval_eq ▸ measureReal_mono fun y hy ↦ ?_)
      simp only [Set.mem_preimage, Function.comp_apply, compl_ball_eq_setOf_le_norm_sub,
        Set.mem_ofPred_eq] at hy ⊢
      have habs : (1 / 5 : ℝ) ≤ |y 0| := by
        by_contra hlt; push Not at hlt; exact hy (abs_lt.mp hlt)
      have hsub : x - firstDegreeCumul P 2 (g y) = -((5 : ℝ) • WithLp.toLp 2 y) := by
        have hcum : firstDegreeCumul P 2 (g y) = x + (5 : ℝ) • WithLp.toLp 2 y := by
          ext i; simp [firstDegreeCumul, P, g]; ring
        rw [hcum]; simp
      have hsq : |y 0| ^ 2 ≤ ‖WithLp.toLp 2 y‖ ^ 2 := by
        rw [sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (y 1)]
      have hnorm_ge : |y 0| ≤ ‖WithLp.toLp 2 y‖ := by
        nlinarith [abs_nonneg (y 0), norm_nonneg (WithLp.toLp 2 y)]
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, show |(5 : ℝ)| = 5 by norm_num]; linarith
    rw [hrhs]; linarith

/-- Positive non-degenerate witness on $\mathbb{R}^2$ jointly satisfying all hypotheses of
`iterative_contraction` and `tendsto_probabilisticIterate_compl_ball_zero`: `A = diag(1, 2)`,
`b = (1, 2)`, `x = (1, 1)`, Gaussian initial distribution $\mu_0 = \mathcal{N}(x, I_2)$, and
stationary Richardson step with $\omega = 1/3$ ($\varphi(m) = (2/3)^m$). -/
theorem exists_iterative_contraction_richardson_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x : EuclideanSpace ℝ (Fin 2))
      (P : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (φ : ℕ → ℝ) (μ₀ : Measure (EuclideanSpace ℝ (Fin 2))),
      IsUnit A ∧ b ≠ 0 ∧ toEuclideanCLM (𝕜 := ℝ) A x = b ∧
        μ₀ = multivariateGaussian x 1 ∧ IsProbabilityMeasure μ₀ ∧
        (∀ n, Measurable (P n)) ∧ (∀ n, P n x = x) ∧ Tendsto φ atTop (nhds 0) ∧
        (∀ m ≥ 1, ∀ x₀, ‖x - firstDegreeCumul P m x₀‖ ≤ φ m * ‖x - x₀‖) ∧
        Integrable (fun v ↦ ‖x - v‖ ^ (2 : ℝ)) μ₀ ∧
        (∀ m ≥ 1, (probabilisticIterate P m μ₀).real (Metric.ball x 1)ᶜ ≤
          (φ m / 1) ^ (2 : ℝ) * ∫ v, ‖x - v‖ ^ (2 : ℝ) ∂μ₀) ∧
        Tendsto (fun m ↦ (probabilisticIterate P m μ₀).real (Metric.ball x 1)ᶜ)
          atTop (nhds 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let b : EuclideanSpace ℝ (Fin 2) := toEuclideanCLM (𝕜 := ℝ) A x
  let ω : ℝ := 1 / 3
  let P : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ v ↦ WithLp.toLp 2 (A.richardsonStep ω b.ofLp v.ofLp)
  let φ : ℕ → ℝ := fun m ↦ (2 / 3 : ℝ) ^ m
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian x 1
  have hA : IsUnit A := isUnit_iff_exists_inv.mpr ⟨Matrix.diagonal ![1, (1 / 2 : ℝ)], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hb : b ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    simp [b, A, x, mulVec_diagonal] at h
  have hP_eq : ∀ v, P 0 v = toEuclideanCLM (𝕜 := ℝ) (richardsonG ω A) v + richardsonF ω b :=
    fun v ↦ richardsonStep_toLp_eq_linear ω A b v
  have hP_meas : ∀ n, Measurable (P n) := fun n ↦ by
    have hfun : P n = fun v ↦ toEuclideanCLM (𝕜 := ℝ) (richardsonG ω A) v + richardsonF ω b :=
      funext hP_eq
    rw [hfun]; fun_prop
  have hP_fix : ∀ n, P n x = x := fun _ ↦ richardsonStep_toLp_fixed_of_eq ω rfl
  have hG_step : ∀ v, x - P 0 v = toEuclideanCLM (𝕜 := ℝ) (richardsonG ω A) (x - v) := fun v ↦ by
    conv_lhs => rw [← hP_fix 0]
    rw [hP_eq x, hP_eq v, add_sub_add_right_eq_sub, ← map_sub]
  have hG_norm : ∀ v, ‖toEuclideanCLM (𝕜 := ℝ) (richardsonG ω A) v‖ ≤ (2 / 3 : ℝ) * ‖v‖ := by
    intro v
    have hsq : ‖toEuclideanCLM (𝕜 := ℝ) (richardsonG ω A) v‖ ^ 2 ≤ ((2 / 3 : ℝ) * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp [richardsonG_def, toEuclideanCLM_apply, mulVec, dotProduct,
        Matrix.diagonal_apply, A, ω]
      norm_num
      nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
    nlinarith [norm_nonneg (toEuclideanCLM (𝕜 := ℝ) (richardsonG ω A) v), norm_nonneg v]
  have hbound_all : ∀ m x₀, ‖x - firstDegreeCumul P m x₀‖ ≤ φ m * ‖x - x₀‖ := by
    intro m x₀
    induction m with
    | zero => simp [φ]
    | succ m ih =>
      rw [firstDegreeCumul_succ, show P m = P 0 from rfl, hG_step]
      calc ‖toEuclideanCLM (𝕜 := ℝ) (richardsonG ω A) (x - firstDegreeCumul P m x₀)‖
          ≤ (2 / 3 : ℝ) * ‖x - firstDegreeCumul P m x₀‖ := hG_norm _
        _ ≤ (2 / 3 : ℝ) * (φ m * ‖x - x₀‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = φ (m + 1) * ‖x - x₀‖ := by simp only [φ, pow_succ']; ring
  have hbound : ∀ m ≥ 1, ∀ x₀, ‖x - firstDegreeCumul P m x₀‖ ≤ φ m * ‖x - x₀‖ :=
    fun m _ x₀ ↦ hbound_all m x₀
  have hint_μ₀ : Integrable (fun v ↦ ‖x - v‖ ^ (2 : ℝ)) μ₀ := by
    let ν : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let g : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun y ↦ x + WithLp.toLp 2 y
    have hg : Measurable g := by fun_prop
    have hμ₀_eq : μ₀ = ν.map g := by
      have hshift : μ₀ = (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (x + ·) := by
        simpa [μ₀] using (TauCeti.Probability.map_add_smul_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one x 1).symm
      rw [hshift, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
        Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    have hsq_int : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_sq
    have hcoord_int : ∀ i : Fin 2, Integrable (fun y : Fin 2 → ℝ ↦ y i ^ 2) ν := fun i ↦
      ((MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).integrable_comp
        hsq_int.aestronglyMeasurable).mpr hsq_int
    have hcont_norm : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖x - v‖ ^ (2 : ℝ)) :=
      (continuous_const.sub continuous_id).norm.rpow_const fun _ ↦ Or.inr (by norm_num)
    rw [hμ₀_eq, integrable_map_measure hcont_norm.measurable.aestronglyMeasurable hg.aemeasurable]
    have hnorm_comp : (fun y : Fin 2 → ℝ ↦ ‖x - g y‖ ^ (2 : ℝ)) = fun y ↦ y 0 ^ 2 + y 1 ^ 2 := by
      funext y; have hsub : x - g y = -WithLp.toLp 2 y := by simp [g]
      rw [hsub, norm_neg, Real.rpow_ofNat, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    change Integrable (fun y : Fin 2 → ℝ ↦ ‖x - g y‖ ^ (2 : ℝ)) ν
    rw [hnorm_comp]; exact (hcoord_int 0).add (hcoord_int 1)
  have hφ_tend : Tendsto φ atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact ⟨A, b, x, P, φ, μ₀, hA, hb, rfl, rfl, inferInstance, hP_meas, hP_fix, hφ_tend, hbound,
    hint_μ₀, fun _ hm ↦ iterative_contraction hP_meas hbound zero_lt_two zero_lt_one hm hint_μ₀,
    tendsto_probabilisticIterate_compl_ball_zero hP_meas hbound hφ_tend zero_lt_two zero_lt_one
      hint_μ₀⟩

end ProbabilisticContraction

end Papers.arxiv_2012_12615
