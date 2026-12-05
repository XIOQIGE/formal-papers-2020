module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqing Jiang, Kun Wang, Xin Wang,
   "Physical Implementability of Linear Maps and Its Application in Error Mitigation",
   arXiv:2012.10959 (v1), https://arxiv.org/abs/2012.10959v1, DOI:
   https://doi.org/10.22331/q-2021-12-07-600. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
public import Papers.arxiv_2012_10959.Properties
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Mixed Unitary Maps, Depolarizing Channels, and Dephasing Channels

Section 3.5 (mixed unitary maps, Theorem 13, qudit depolarizing channel and Lemma 14, qubit and
qudit dephasing channels and Lemma 15) of Jiaqing Jiang, Kun Wang, and Xin Wang,
*"Physical Implementability of Linear Maps and Its Application in Error Mitigation"*
(`arXiv:2012.10959v1`), proved under standard Lean axioms.

## Main declarations

- **Mixed unitary maps**: `mixedUnitaryMap`, `IsMixedUnitaryMap`, `isHPTP_mixedUnitaryMap`,
  `gamma_mixedUnitaryMap_le`.
- **Theorem 13 (Orthogonal mixed unitary maps)**: `maxEntangledVec`, `bellVec`,
  `choiOp_unitaryChannel_eq_vecMulVec`, `choiOp_mixedUnitaryMap_eq_sum_vecMulVec`,
  `dotProduct_star_bellVec_eq_ite`, `traceNorm_choiOp_mixedUnitaryMap`, `gamma_mixedUnitaryMap`,
  `gamma_mixedUnitaryMap_eq_traceNorm_div_card`, `nu_mixedUnitaryMap`,
  `nu_mixedUnitaryMap_eq_logb_traceNorm_div_card`.
- **Qudit depolarizing channel and Lemma 14**: `weylHeisenbergUnitary`,
  `pairwise_orthog_weylHeisenbergUnitary`, `depolarizingChannel`,
  `sum_unitaryChannel_weylHeisenberg`, `depolarizingChannel_eq_add_completelyDepolarizing`,
  `isCPTP_depolarizingChannel`, `depolarizingInverseCoeff`, `depolarizingInverseChannel`,
  `depolarizingInverseChannel_comp_depolarizingChannel`,
  `depolarizingChannel_comp_depolarizingInverseChannel`, `isInvertibleMap_depolarizingChannel`,
  `gamma_depolarizingInverseChannel`, `nu_depolarizingInverseChannel`.
- **Qubit dephasing channel, Lemma 15, and qudit dephasing remark**: `pauliZUnitary`,
  `quditPhase_two_submatrix_eq_pauliZ`, `dephasingChannel`, `isCPTP_dephasingChannel`,
  `dephasingInverseChannel`, `dephasingInverseChannel_comp_dephasingChannel`,
  `dephasingChannel_comp_dephasingInverseChannel`, `isInvertibleMap_dephasingChannel`,
  `not_isInvertibleMap_dephasingChannel_half`, `gamma_dephasingInverseChannel`,
  `nu_dephasingInverseChannel`, `quditDephasingChannel`, `not_isHermitian_quditPhase_of_two_lt`,
  `not_isHermitian_quditPhase_three`.

## Source correspondence

-  (Section 3.5): `mixedUnitaryMap`, `IsMixedUnitaryMap`,
  `isHPTP_mixedUnitaryMap`.
- , ,  (Section 3.5, Theorem 13):
  `choiOp_mixedUnitaryMap_eq_sum_vecMulVec`, `dotProduct_star_bellVec_eq_ite`,
  `traceNorm_choiOp_mixedUnitaryMap`, `gamma_mixedUnitaryMap`,
  `gamma_mixedUnitaryMap_eq_traceNorm_div_card`, `nu_mixedUnitaryMap`,
  `nu_mixedUnitaryMap_eq_logb_traceNorm_div_card`.
- , ,
  ,  (Section 3.5, Lemma 14):
  `weylHeisenbergUnitary`, `pairwise_orthog_weylHeisenbergUnitary`, `depolarizingChannel`,
  `sum_unitaryChannel_weylHeisenberg`, `depolarizingInverseChannel`,
  `gamma_depolarizingInverseChannel`, `nu_depolarizingInverseChannel`.
-  and following Remark (Section 3.5, Lemma 15):
  `quditPhase_two_submatrix_eq_pauliZ`, `dephasingChannel`, `dephasingInverseChannel`,
  `gamma_dephasingInverseChannel`, `nu_dephasingInverseChannel`, `quditDephasingChannel`,
  `not_isHermitian_quditPhase_of_two_lt`, `not_isHermitian_quditPhase_three`.

## Formalization Notes

None for the declarations in this module.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2012_10959

/-! ### Mixed unitary maps -/

section MixedUnitaryBasic

variable {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq A]

/-- Real-weighted linear combination of unitary channels `ρ ↦ ∑ i, r_i U_i ρ U_iᴴ`. -/
def mixedUnitaryMap (r : ι → ℝ) (U : ι → Matrix.unitaryGroup A ℂ) :
    Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ :=
  ∑ i : ι, (r i : ℂ) • unitaryChannel (U i)

theorem mixedUnitaryMap_def (r : ι → ℝ) (U : ι → Matrix.unitaryGroup A ℂ) :
    mixedUnitaryMap r U = ∑ i : ι, (r i : ℂ) • unitaryChannel (U i) := by rfl

@[simp, grind =]
theorem mixedUnitaryMap_apply (r : ι → ℝ) (U : ι → Matrix.unitaryGroup A ℂ)
    (ρ : Matrix A A ℂ) :
    mixedUnitaryMap r U ρ =
      ∑ i : ι, (r i : ℂ) • ((U i : Matrix A A ℂ) * ρ * (U i : Matrix A A ℂ)ᴴ) := by
  rw [mixedUnitaryMap_def]
  simp

/-- Predicate stating that `T` is a mixed unitary map with respect to the unitary family `U`,
i.e. `T = mixedUnitaryMap r U` for real coefficients `r` summing to `1`. -/
def IsMixedUnitaryMap (U : ι → Matrix.unitaryGroup A ℂ)
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) : Prop :=
  ∃ r : ι → ℝ, (∑ i : ι, r i = 1) ∧ T = mixedUnitaryMap r U

theorem isMixedUnitaryMap_def (U : ι → Matrix.unitaryGroup A ℂ)
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) :
    IsMixedUnitaryMap U T =
      ∃ r : ι → ℝ, (∑ i : ι, r i = 1) ∧ T = mixedUnitaryMap r U := by rfl

@[simp, grind =]
theorem isMixedUnitaryMap_iff {U : ι → Matrix.unitaryGroup A ℂ}
    {T : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ} :
    IsMixedUnitaryMap U T ↔
      ∃ r : ι → ℝ, (∑ i : ι, r i = 1) ∧ T = mixedUnitaryMap r U := by rfl

/-- Every real-weighted linear combination of unitary channels is Hermitian-preserving. -/
theorem isHP_mixedUnitaryMap (r : ι → ℝ) (U : ι → Matrix.unitaryGroup A ℂ) :
    IsHP (mixedUnitaryMap r U) := by
  rw [mixedUnitaryMap_def]
  exact IsHP.sum_real Finset.univ r (fun i ↦ unitaryChannel (U i)) fun i _ ↦
    (isCPTP_unitaryChannel (U i)).isHPTP.isHP

/-- An affine combination of unitary channels whose real weights sum to `1` is
trace-preserving. -/
theorem isTP_mixedUnitaryMap {r : ι → ℝ} (hr : ∑ i : ι, r i = 1)
    (U : ι → Matrix.unitaryGroup A ℂ) :
    IsTP (mixedUnitaryMap r U) := by
  rw [mixedUnitaryMap_def]
  refine IsTP.affine_sum Finset.univ (fun i ↦ (r i : ℂ)) ?_
    (fun i ↦ unitaryChannel (U i)) fun i _ ↦ (isCPTP_unitaryChannel (U i)).isTP
  rw [← Complex.ofReal_sum, hr, Complex.ofReal_one]

/-- Every mixed unitary map with real weights summing to `1` is Hermitian- and
trace-preserving (`IsHPTP`). -/
theorem isHPTP_mixedUnitaryMap {r : ι → ℝ} (hr : ∑ i : ι, r i = 1)
    (U : ι → Matrix.unitaryGroup A ℂ) :
    IsHPTP (mixedUnitaryMap r U) :=
  isHPTP_iff.mpr ⟨isHP_mixedUnitaryMap r U, isTP_mixedUnitaryMap hr U⟩

/-- Any map satisfying `IsMixedUnitaryMap U T` is `IsHPTP`. -/
theorem IsMixedUnitaryMap.isHPTP {U : ι → Matrix.unitaryGroup A ℂ}
    {T : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ} (hT : IsMixedUnitaryMap U T) :
    IsHPTP T := by
  rcases hT with ⟨r, hr, rfl⟩
  exact isHPTP_mixedUnitaryMap hr U

/-- The `ℓ₁`-norm `∑ i, |r i|` upper-bounds `gamma (mixedUnitaryMap r U)` since every unitary
channel is CPTP. -/
theorem gamma_mixedUnitaryMap_le (r : ι → ℝ) (U : ι → Matrix.unitaryGroup A ℂ) :
    gamma (mixedUnitaryMap r U) ≤ ∑ i : ι, |r i| := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine gamma_le_of_mem (mem_quasiprobCostSet_iff.mpr
    ⟨Fintype.card ι, fun k ↦ r (e k), fun k ↦ unitaryChannel (U (e k)),
      fun k ↦ isCPTP_unitaryChannel (U (e k)), ?_, ?_⟩)
  · rw [mixedUnitaryMap_def]
    exact (Equiv.sum_comp e fun i ↦ (r i : ℂ) • unitaryChannel (U i)).symm
  · exact (Equiv.sum_comp e fun i ↦ |r i|).symm

end MixedUnitaryBasic

/-! ### Maximally entangled state and orthogonal mixed unitary maps -/

section OrthogonalMixedUnitary

/-- Maximally entangled unit vector `|Ψ⟩ = d⁻¹/² ∑_a |a, a⟩` on `A × A`. -/
def maxEntangledVec (A : Type*) [Fintype A] [DecidableEq A] : A × A → ℂ :=
  fun p ↦ if p.1 = p.2 then (((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ) else 0

theorem maxEntangledVec_def (A : Type*) [Fintype A] [DecidableEq A] :
    maxEntangledVec A =
      fun p ↦ if p.1 = p.2 then (((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by rfl

@[simp, grind =]
theorem maxEntangledVec_apply {A : Type*} [Fintype A] [DecidableEq A] (p : A × A) :
    maxEntangledVec A p =
      if p.1 = p.2 then (((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by rfl

/-- Local action `(I_A ⊗ V) |Ψ⟩` of an operator `V : Matrix A A ℂ` on the maximally entangled
vector `maxEntangledVec A`. -/
def bellVec {A : Type*} [Fintype A] [DecidableEq A] (V : Matrix A A ℂ) : A × A → ℂ :=
  ((1 : Matrix A A ℂ) ⊗ₖ V) *ᵥ maxEntangledVec A

theorem bellVec_def {A : Type*} [Fintype A] [DecidableEq A] (V : Matrix A A ℂ) :
    bellVec V = ((1 : Matrix A A ℂ) ⊗ₖ V) *ᵥ maxEntangledVec A := by rfl

@[simp, grind =]
theorem bellVec_apply {A : Type*} [Fintype A] [DecidableEq A] (V : Matrix A A ℂ) (p : A × A) :
    bellVec V p = (((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ) * V p.2 p.1 := by
  rw [bellVec_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single p.1 fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ ?_]
  · rw [Fintype.sum_eq_single p.1 fun b hb ↦ ?_]
    · simp [Matrix.kroneckerMap_apply, mul_comm]
    · simp [maxEntangledVec_apply, hb.symm]
  · simp [Matrix.kroneckerMap_apply, ha.symm]

/-- Hilbert–Schmidt inner product identity `⟨(I ⊗ V₁)Ψ | (I ⊗ V₂)Ψ⟩ = d⁻¹ Tr(V₁ᴴ V₂)`. -/
theorem dotProduct_star_bellVec {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (V₁ V₂ : Matrix A A ℂ) :
    star (bellVec V₁) ⬝ᵥ bellVec V₂ = ((Fintype.card A : ℂ)⁻¹) * (V₁ᴴ * V₂).trace := by
  have hd_pos : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : (((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ) = (Fintype.card A : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd_pos.le, Complex.ofReal_inv,
      Complex.ofReal_natCast]
  simp only [dotProduct, Pi.star_apply, bellVec_apply, star_mul', Complex.star_def,
    Complex.conj_ofReal, Fintype.sum_prod_type]
  calc ∑ a : A, ∑ b : A,
        (((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (V₁ b a) *
          ((((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ) * V₂ b a)
      = ∑ a : A, ∑ b : A,
          ((((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ)) *
            ((V₁ᴴ a b) * V₂ b a) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [Matrix.conjTranspose_apply, Complex.star_def]
          ring
    _ = ((Fintype.card A : ℂ)⁻¹) * ∑ a : A, ∑ b : A, V₁ᴴ a b * V₂ b a := by
          simp_rw [hsq, ← Finset.mul_sum]
    _ = ((Fintype.card A : ℂ)⁻¹) * (V₁ᴴ * V₂).trace := by
          simp [Matrix.trace, Matrix.mul_apply]

/-- Orthonormality of Bell-type vectors `{(I ⊗ U_i)|Ψ⟩}` associated with trace-orthogonal
unitaries `{U_i}`. -/
theorem dotProduct_star_bellVec_eq_ite {ι A : Type*} [DecidableEq ι] [Fintype A] [Nonempty A]
    [DecidableEq A] {U : ι → Matrix.unitaryGroup A ℂ}
    (horth : Pairwise fun i j ↦ ((U i : Matrix A A ℂ)ᴴ * (U j : Matrix A A ℂ)).trace = 0)
    (i j : ι) :
    star (bellVec (U i : Matrix A A ℂ)) ⬝ᵥ bellVec (U j : Matrix A A ℂ) =
      if i = j then 1 else 0 := by
  rw [dotProduct_star_bellVec]
  by_cases hij : i = j
  · subst hij
    have hUU : (U i : Matrix A A ℂ)ᴴ * (U i : Matrix A A ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (U i).2
    have hd_ne : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [↓reduceIte, hUU, Matrix.trace_one, inv_mul_cancel₀ hd_ne]
  · simp only [hij, ↓reduceIte, horth hij, mul_zero]

/-- Choi operator of a single unitary channel `V` as `d • |(I ⊗ V)Ψ⟩⟨(I ⊗ V)Ψ|`. -/
theorem choiOp_unitaryChannel_eq_vecMulVec {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (V : Matrix.unitaryGroup A ℂ) :
    choiOp (unitaryChannel V) =
      ((Fintype.card A : ℝ) : ℂ) •
        Matrix.vecMulVec (bellVec (V : Matrix A A ℂ)) (star (bellVec (V : Matrix A A ℂ))) := by
  have hd_pos : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hscale : ((Fintype.card A : ℝ) : ℂ) *
      (((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
    rw [mul_assoc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd_pos.le,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hd_pos.ne', Complex.ofReal_one]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [choiOp_apply, unitaryChannel_apply, Matrix.mul_apply]
  rw [Fintype.sum_eq_single a₂ fun x hx ↦ ?_]
  · rw [Matrix.mul_apply, Fintype.sum_eq_single a₁ fun y hy ↦ ?_]
    · simp only [Matrix.single_apply, and_self, ↓reduceIte, mul_one, Matrix.conjTranspose_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, bellVec_apply, star_mul',
        Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
      calc (V : Matrix A A ℂ) b₁ a₁ * (starRingEnd ℂ) ((V : Matrix A A ℂ) b₂ a₂)
          = (((Fintype.card A : ℝ) : ℂ) *
              (((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ)) *
              ((V : Matrix A A ℂ) b₁ a₁ * (starRingEnd ℂ) ((V : Matrix A A ℂ) b₂ a₂)) := by
              rw [hscale, one_mul]
        _ = ((Fintype.card A : ℝ) : ℂ) *
              ((((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ) * (V : Matrix A A ℂ) b₁ a₁ *
                ((((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ) *
                  (starRingEnd ℂ) ((V : Matrix A A ℂ) b₂ a₂))) := by ring
    · simp [hy.symm]
  · have hzero : ((V : Matrix A A ℂ) * Matrix.single a₁ a₂ (1 : ℂ)) b₁ x = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun y _ ↦ by simp [hx.symm]
    rw [hzero, zero_mul]

/-- Choi operator of a mixed unitary map expanded in rank-one Bell projections. -/
theorem choiOp_mixedUnitaryMap_eq_sum_vecMulVec {ι A : Type*} [Fintype ι] [Fintype A]
    [Nonempty A] [DecidableEq A] (r : ι → ℝ) (U : ι → Matrix.unitaryGroup A ℂ) :
    choiOp (mixedUnitaryMap r U) =
      ∑ i : ι, (((Fintype.card A : ℝ) * r i : ℝ) : ℂ) •
        Matrix.vecMulVec (bellVec (U i : Matrix A A ℂ))
          (star (bellVec (U i : Matrix A A ℂ))) := by
  rw [mixedUnitaryMap_def, choiOp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [choiOp_smul, choiOp_unitaryChannel_eq_vecMulVec, smul_smul, Complex.ofReal_mul, mul_comm]

private lemma traceNorm_sum_le {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (s : Finset α) (F : α → Matrix ι κ ℂ) :
    (∑ a ∈ s, F a).traceNorm ≤ ∑ a ∈ s, (F a).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.traceNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (by linarith)

private lemma trace_vecMulVec_self_star {n : Type*} [Fintype n] (v : n → ℂ) :
    (Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ v := by
  simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct, mul_comm]

private lemma traceNorm_vecMulVec_unit {n : Type*} [Fintype n] {v : n → ℂ}
    (hv : star v ⬝ᵥ v = 1) : (Matrix.vecMulVec v (star v)).traceNorm = 1 := by
  rw [(Matrix.posSemidef_vecMulVec_self_star v).traceNorm_eq_re_trace, trace_vecMulVec_self_star,
    hv, RCLike.re_eq_complex_re, Complex.one_re]

private lemma vecMulVec_mul_vecMulVec {n : Type*} [Fintype n] (u v : n → ℂ) :
    Matrix.vecMulVec u (star u) * Matrix.vecMulVec v (star v) =
      (star u ⬝ᵥ v) • Matrix.vecMulVec u (star v) := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
    dotProduct, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma conjTranspose_vecMulVec_self_star {n : Type*} (v : n → ℂ) :
    (Matrix.vecMulVec v (star v))ᴴ = Matrix.vecMulVec v (star v) := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- Trace norm of the Choi operator of any linear combination of mutually trace-orthogonal
unitary channels: `‖J_T‖₁ = d ∑ i, |r_i|`. -/
theorem traceNorm_choiOp_mixedUnitaryMap {ι A : Type*} [Fintype ι] [Fintype A]
    [Nonempty A] [DecidableEq A] {U : ι → Matrix.unitaryGroup A ℂ}
    (horth : Pairwise fun i j ↦ ((U i : Matrix A A ℂ)ᴴ * (U j : Matrix A A ℂ)).trace = 0)
    (r : ι → ℝ) :
    (choiOp (mixedUnitaryMap r U)).traceNorm = (Fintype.card A : ℝ) * ∑ i : ι, |r i| := by
  classical
  let v : ι → A × A → ℂ := fun i ↦ bellVec (U i : Matrix A A ℂ)
  let Pproj : ι → Matrix (A × A) (A × A) ℂ := fun i ↦ Matrix.vecMulVec (v i) (star (v i))
  have hv_orth : ∀ i j : ι, star (v i) ⬝ᵥ v j = if i = j then 1 else 0 :=
    dotProduct_star_bellVec_eq_ite horth
  have hPproj_mul : ∀ i j : ι, Pproj i * Pproj j = if i = j then Pproj i else 0 := fun i j ↦ by
    dsimp only [Pproj]
    rw [vecMulVec_mul_vecMulVec, hv_orth]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hPproj_tr : ∀ i : ι, (Pproj i).trace = 1 := fun i ↦ by
    dsimp only [Pproj]
    rw [trace_vecMulVec_self_star, hv_orth i i]
    simp
  have hPproj_tn : ∀ i : ι, (Pproj i).traceNorm = 1 := fun i ↦
    traceNorm_vecMulVec_unit (by rw [hv_orth i i]; simp)
  have hJ : choiOp (mixedUnitaryMap r U) =
      ∑ i : ι, (((Fintype.card A : ℝ) * r i : ℝ) : ℂ) • Pproj i :=
    choiOp_mixedUnitaryMap_eq_sum_vecMulVec r U
  apply le_antisymm
  · rw [hJ]
    calc (∑ i : ι, (((Fintype.card A : ℝ) * r i : ℝ) : ℂ) • Pproj i).traceNorm
        ≤ ∑ i : ι, ((((Fintype.card A : ℝ) * r i : ℝ) : ℂ) • Pproj i).traceNorm :=
          traceNorm_sum_le Finset.univ _
      _ = ∑ i : ι, (Fintype.card A : ℝ) * |r i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.traceNorm_smul, hPproj_tn i, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ = (Fintype.card A : ℝ) * ∑ i : ι, |r i| := (Finset.mul_sum _ _ _).symm
  · let s : ι → ℝ := fun i ↦ if 0 ≤ r i then 1 else -1
    have hs_sq : ∀ i : ι, (s i : ℂ) * (s i : ℂ) = 1 := fun i ↦ by
      dsimp only [s]; split_ifs <;> norm_num
    have hs_r : ∀ i : ι, (s i : ℂ) * (((Fintype.card A : ℝ) * r i : ℝ) : ℂ) =
        (((Fintype.card A : ℝ) * |r i| : ℝ) : ℂ) := fun i ↦ by
      rw [← Complex.ofReal_mul]
      congr 1
      dsimp only [s]
      split_ifs with hri
      · rw [abs_of_nonneg hri, one_mul]
      · rw [abs_of_neg (lt_of_not_ge hri)]; ring
    let P : Matrix (A × A) (A × A) ℂ := 1 + ∑ i : ι, ((s i - 1 : ℝ) : ℂ) • Pproj i
    have hP_herm : Pᴴ = P := by
      dsimp only [P]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        conjTranspose_vecMulVec_self_star]
    have hsum_mul : ∀ j : ι,
        (∑ i : ι, ((s i - 1 : ℝ) : ℂ) • Pproj i) * Pproj j =
          ((s j - 1 : ℝ) : ℂ) • Pproj j := fun j ↦ by
      rw [Finset.sum_mul]
      simp_rw [smul_mul_assoc, hPproj_mul]
      rw [Fintype.sum_eq_single j fun i hij ↦ by simp [hij]]
      simp
    have hP_Pproj : ∀ j : ι, P * Pproj j = (s j : ℂ) • Pproj j := fun j ↦ by
      dsimp only [P]
      rw [Matrix.add_mul, Matrix.one_mul, hsum_mul]
      nth_rw 1 [← one_smul ℂ (Pproj j)]
      rw [← add_smul]
      congr 1
      push_cast; ring
    have hP_unitary : P ∈ Matrix.unitaryGroup (A × A) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hP_herm]
      calc P * P = P * 1 + ∑ j : ι, ((s j - 1 : ℝ) : ℂ) • (P * Pproj j) := by
            conv_lhs => arg 2; dsimp only [P]
            rw [Matrix.mul_add, Finset.mul_sum]
            simp_rw [mul_smul_comm]
        _ = 1 + ∑ j : ι, (((s j - 1 : ℝ) : ℂ) +
              ((s j - 1 : ℝ) : ℂ) * (s j : ℂ)) • Pproj j := by
            rw [Matrix.mul_one]
            dsimp only [P]
            rw [add_assoc, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hP_Pproj, smul_smul, ← add_smul]
        _ = 1 + 0 := by
            congr 1
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hcoeff : ((s j - 1 : ℝ) : ℂ) + ((s j - 1 : ℝ) : ℂ) * (s j : ℂ) = 0 := by
              push_cast
              linear_combination hs_sq j
            rw [hcoeff, zero_smul]
        _ = 1 := add_zero 1
    have hPJ_tr : RCLike.re (P * choiOp (mixedUnitaryMap r U)).trace =
        (Fintype.card A : ℝ) * ∑ i : ι, |r i| := by
      rw [hJ, Finset.mul_sum, Matrix.trace_sum]
      have hterm : ∀ i : ι,
          (P * ((((Fintype.card A : ℝ) * r i : ℝ) : ℂ) • Pproj i)).trace =
            (((Fintype.card A : ℝ) * |r i| : ℝ) : ℂ) := fun i ↦ by
        rw [mul_smul_comm, hP_Pproj i, smul_smul, mul_comm _ (s i : ℂ), hs_r i, Matrix.trace_smul,
          hPproj_tr i, smul_eq_mul, mul_one]
      simp_rw [hterm]
      rw [← Complex.ofReal_sum, ← Finset.mul_sum, RCLike.re_eq_complex_re, Complex.ofReal_re]
    rw [← hPJ_tr]
    exact Matrix.re_trace_unitary_mul_le_traceNorm _ hP_unitary

/-- Analytical formula `γ(T) = ∑ i, |r_i|` for the exponentiated physical implementability of a
mixed unitary map `T` with respect to mutually trace-orthogonal unitaries. -/
theorem gamma_mixedUnitaryMap {ι A : Type*} [Fintype ι] [Fintype A] [Nonempty A] [DecidableEq A]
    {r : ι → ℝ} {U : ι → Matrix.unitaryGroup A ℂ}
    (horth : Pairwise fun i j ↦ ((U i : Matrix A A ℂ)ᴴ * (U j : Matrix A A ℂ)).trace = 0)
    (hr : ∑ i : ι, r i = 1) :
    gamma (mixedUnitaryMap r U) = ∑ i : ι, |r i| := by
  apply le_antisymm (gamma_mixedUnitaryMap_le r U)
  have hd_ne : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlow := traceNorm_choiOp_div_card_le_gamma (isHPTP_mixedUnitaryMap hr U)
  rw [traceNorm_choiOp_mixedUnitaryMap horth r, mul_div_cancel_left₀ _ hd_ne] at hlow
  exact hlow

/-- Saturation of the normalized Choi trace-norm lower bound `γ(T) = ‖J_T‖₁ / d` for any mixed
unitary map `T` with respect to mutually trace-orthogonal unitaries. -/
theorem gamma_mixedUnitaryMap_eq_traceNorm_div_card {ι A : Type*} [Fintype ι] [Fintype A]
    [Nonempty A] [DecidableEq A] {r : ι → ℝ} {U : ι → Matrix.unitaryGroup A ℂ}
    (horth : Pairwise fun i j ↦ ((U i : Matrix A A ℂ)ᴴ * (U j : Matrix A A ℂ)).trace = 0)
    (hr : ∑ i : ι, r i = 1) :
    gamma (mixedUnitaryMap r U) =
      (choiOp (mixedUnitaryMap r U)).traceNorm / (Fintype.card A : ℝ) := by
  have hd_ne : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [gamma_mixedUnitaryMap horth hr, traceNorm_choiOp_mixedUnitaryMap horth r,
    mul_div_cancel_left₀ _ hd_ne]

/-- Physical implementability `ν(T) = log₂ (∑ i, |r_i|)` of a mixed unitary map `T` with respect
to mutually trace-orthogonal unitaries. -/
theorem nu_mixedUnitaryMap {ι A : Type*} [Fintype ι] [Fintype A] [Nonempty A] [DecidableEq A]
    {r : ι → ℝ} {U : ι → Matrix.unitaryGroup A ℂ}
    (horth : Pairwise fun i j ↦ ((U i : Matrix A A ℂ)ᴴ * (U j : Matrix A A ℂ)).trace = 0)
    (hr : ∑ i : ι, r i = 1) :
    nu (mixedUnitaryMap r U) = Real.logb 2 (∑ i : ι, |r i|) := by
  rw [nu_def, gamma_mixedUnitaryMap horth hr]

/-- Physical implementability `ν(T) = log₂ (‖J_T‖₁ / d)` of a mixed unitary map `T` with respect
to mutually trace-orthogonal unitaries. -/
theorem nu_mixedUnitaryMap_eq_logb_traceNorm_div_card {ι A : Type*} [Fintype ι] [Fintype A]
    [Nonempty A] [DecidableEq A] {r : ι → ℝ} {U : ι → Matrix.unitaryGroup A ℂ}
    (horth : Pairwise fun i j ↦ ((U i : Matrix A A ℂ)ᴴ * (U j : Matrix A A ℂ)).trace = 0)
    (hr : ∑ i : ι, r i = 1) :
    nu (mixedUnitaryMap r U) =
      Real.logb 2 ((choiOp (mixedUnitaryMap r U)).traceNorm / (Fintype.card A : ℝ)) := by
  rw [nu_def, gamma_mixedUnitaryMap_eq_traceNorm_div_card horth hr]

end OrthogonalMixedUnitary

/-! ### Qudit depolarizing channel and its inverse -/

section QuditDepolarizing

/-- Discrete Weyl–Heisenberg operator `W_{x, z}` on `ZMod d` bundled as an element of
`Matrix.unitaryGroup (ZMod d) ℂ`. -/
def weylHeisenbergUnitary (d : ℕ) [NeZero d] (x z : ZMod d) :
    Matrix.unitaryGroup (ZMod d) ℂ :=
  ⟨Matrix.weylHeisenberg x z, Matrix.weylHeisenberg_mem_unitaryGroup x z⟩

theorem weylHeisenbergUnitary_def (d : ℕ) [NeZero d] (x z : ZMod d) :
    weylHeisenbergUnitary d x z =
      ⟨Matrix.weylHeisenberg x z, Matrix.weylHeisenberg_mem_unitaryGroup x z⟩ := by rfl

@[simp, grind =]
theorem coe_weylHeisenbergUnitary (d : ℕ) [NeZero d] (x z : ZMod d) :
    (weylHeisenbergUnitary d x z : Matrix (ZMod d) (ZMod d) ℂ) =
      Matrix.weylHeisenberg x z := by rfl

@[simp]
theorem weylHeisenbergUnitary_zero_zero (d : ℕ) [NeZero d] :
    weylHeisenbergUnitary d 0 0 = 1 := by
  ext y x
  simp [Matrix.one_apply]

/-- Mutual Hilbert–Schmidt trace orthogonality of the discrete Weyl–Heisenberg unitary family
`{W_{x, z}}_{(x, z) ∈ ZMod d × ZMod d}`. -/
theorem pairwise_orthog_weylHeisenbergUnitary (d : ℕ) [NeZero d] :
    Pairwise fun p q : ZMod d × ZMod d ↦
      ((weylHeisenbergUnitary d p.1 p.2 : Matrix (ZMod d) (ZMod d) ℂ)ᴴ *
        (weylHeisenbergUnitary d q.1 q.2 : Matrix (ZMod d) (ZMod d) ℂ)).trace = 0 := by
  intro p q hpq
  rw [coe_weylHeisenbergUnitary, coe_weylHeisenbergUnitary,
    Matrix.trace_conjTranspose_weylHeisenberg_mul]
  have hnot : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦ hpq (Prod.ext h1 h2)
  simp [hnot]

/-- Weyl–Heisenberg twirling identity: `∑_{x, z ∈ ZMod d} W_{x, z} X W_{x, z}ᴴ = d Tr(X) I_d`. -/
theorem sum_unitaryChannel_weylHeisenberg {d : ℕ} [NeZero d]
    (X : Matrix (ZMod d) (ZMod d) ℂ) :
    (∑ p : ZMod d × ZMod d, unitaryChannel (weylHeisenbergUnitary d p.1 p.2) X) =
      ((d : ℂ) * X.trace) • (1 : Matrix (ZMod d) (ZMod d) ℂ) := by
  ext a b
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  have hterm : ∀ x z : ZMod d,
      unitaryChannel (weylHeisenbergUnitary d x z) X a b =
        X (a - x) (b - x) * WeylHeisenberg.rootOfUnity ((a - b) * z) := fun x z ↦ by
    rw [unitaryChannel_apply, coe_weylHeisenbergUnitary, Matrix.mul_apply]
    rw [Fintype.sum_eq_single (b - x) fun v hv ↦ ?_]
    · rw [Matrix.mul_apply, Fintype.sum_eq_single (a - x) fun u hu ↦ ?_]
      · have ha : a = a - x + x := (sub_add_cancel a x).symm
        have hb : b = b - x + x := (sub_add_cancel b x).symm
        rw [Matrix.conjTranspose_apply, Matrix.weylHeisenberg_apply, Matrix.weylHeisenberg_apply,
          ite_eq_left_iff.mpr (fun h ↦ (h ha).elim), ite_eq_left_iff.mpr (fun h ↦ (h hb).elim),
          WeylHeisenberg.rootOfUnity_star, mul_comm (WeylHeisenberg.rootOfUnity _), mul_assoc,
          ← WeylHeisenberg.rootOfUnity_add]
        congr 2
        ring
      · have hne : a ≠ u + x := fun h ↦ hu (by linear_combination -h)
        simp [Matrix.weylHeisenberg_apply, hne]
    · have hne : b ≠ v + x := fun h ↦ hv (by linear_combination -h)
      simp [Matrix.conjTranspose_apply, Matrix.weylHeisenberg_apply, hne]
  simp_rw [hterm, ← Finset.mul_sum]
  have hchar : (∑ z : ZMod d, WeylHeisenberg.rootOfUnity ((a - b) * z)) =
      if a = b then (d : ℂ) else 0 := by
    have htr := Matrix.trace_weylHeisenberg (0 : ZMod d) (a - b)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.weylHeisenberg_apply, add_zero, ↓reduceIte,
      true_and, sub_eq_zero] at htr
    exact htr
  rw [hchar]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      ← Finset.sum_mul]
    have hsum : (∑ x : ZMod d, X (a - x) (a - x)) = X.trace :=
      Fintype.sum_equiv (Equiv.subLeft a) _ _ fun _ ↦ rfl
    rw [hsum, mul_comm]
  · simp [hab]

/-- Qudit depolarizing quantum channel
`D_{d, ε}(ρ) = (1 - ε) ρ + (ε / d²) ∑_{x, z} W_{x, z} ρ W_{x, z}ᴴ` on `ZMod d`. -/
def depolarizingChannel (d : ℕ) [NeZero d] (ε : ℝ) :
    Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ :=
  ((1 - ε : ℝ) : ℂ) • LinearMap.id +
    ((ε / (d : ℝ) ^ 2 : ℝ) : ℂ) •
      ∑ p : ZMod d × ZMod d, unitaryChannel (weylHeisenbergUnitary d p.1 p.2)

theorem depolarizingChannel_def (d : ℕ) [NeZero d] (ε : ℝ) :
    depolarizingChannel d ε =
      ((1 - ε : ℝ) : ℂ) • LinearMap.id +
        ((ε / (d : ℝ) ^ 2 : ℝ) : ℂ) •
          ∑ p : ZMod d × ZMod d, unitaryChannel (weylHeisenbergUnitary d p.1 p.2) := by rfl

@[simp, grind =]
theorem depolarizingChannel_apply (d : ℕ) [NeZero d] (ε : ℝ)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    depolarizingChannel d ε ρ =
      ((1 - ε : ℝ) : ℂ) • ρ +
        ((ε / (d : ℝ) ^ 2 : ℝ) : ℂ) •
          ∑ p : ZMod d × ZMod d,
            Matrix.weylHeisenberg p.1 p.2 * ρ * (Matrix.weylHeisenberg p.1 p.2)ᴴ := by
  rw [depolarizingChannel_def]
  simp

/-- Equivalence between the Weyl-sum definition of `depolarizingChannel d ε` and the convex
combination `(1 - ε) id + ε completelyDepolarizingChannel`. -/
theorem depolarizingChannel_eq_add_completelyDepolarizing (d : ℕ) [NeZero d] (ε : ℝ) :
    depolarizingChannel d ε =
      ((1 - ε : ℝ) : ℂ) • LinearMap.id + (ε : ℂ) • completelyDepolarizingChannel := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  ext ρ a b
  rw [depolarizingChannel_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.sum_apply,
    sum_unitaryChannel_weylHeisenberg, completelyDepolarizingChannel_apply, ZMod.card d,
    smul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  push_cast
  field_simp

/-- For `ε ∈ [0, 1]`, the qudit depolarizing channel `depolarizingChannel d ε` is CPTP. -/
theorem isCPTP_depolarizingChannel (d : ℕ) [NeZero d] {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    IsCPTP (depolarizingChannel d ε) := by
  rw [depolarizingChannel_eq_add_completelyDepolarizing]
  exact IsCPTP.convex_add isCPTP_id isCPTP_completelyDepolarizingChannel
    (sub_nonneg.mpr hε₁) hε₀ (sub_add_cancel 1 ε)

/-- Mixed-unitary expansion coefficients of the inverse qudit depolarizing map `D_{d, ε}⁻¹` with
respect to `{W_{x, z}}`. -/
def depolarizingInverseCoeff (d : ℕ) (ε : ℝ) (p : ZMod d × ZMod d) : ℝ :=
  if p = (0, 0) then 1 + ((d : ℝ) ^ 2 - 1) * ε / ((d : ℝ) ^ 2 * (1 - ε))
  else -ε / ((d : ℝ) ^ 2 * (1 - ε))

theorem depolarizingInverseCoeff_def (d : ℕ) (ε : ℝ) (p : ZMod d × ZMod d) :
    depolarizingInverseCoeff d ε p =
      if p = (0, 0) then 1 + ((d : ℝ) ^ 2 - 1) * ε / ((d : ℝ) ^ 2 * (1 - ε))
      else -ε / ((d : ℝ) ^ 2 * (1 - ε)) := by rfl

/-- Inverse linear map `D_{d, ε}⁻¹` of the qudit depolarizing channel expressed as a mixed unitary
map over the discrete Weyl–Heisenberg operators. -/
def depolarizingInverseChannel (d : ℕ) [NeZero d] (ε : ℝ) :
    Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ :=
  mixedUnitaryMap (depolarizingInverseCoeff d ε) (fun p ↦ weylHeisenbergUnitary d p.1 p.2)

theorem depolarizingInverseChannel_def (d : ℕ) [NeZero d] (ε : ℝ) :
    depolarizingInverseChannel d ε =
      mixedUnitaryMap (depolarizingInverseCoeff d ε)
        (fun p ↦ weylHeisenbergUnitary d p.1 p.2) := by rfl

/-- Decomposition of `depolarizingInverseChannel d ε` into the identity term `(0, 0)` and the sum
over `(ZMod d × ZMod d) \ {(0, 0)}`. -/
theorem depolarizingInverseChannel_eq_sub_sum_erase (d : ℕ) [NeZero d] (ε : ℝ) :
    depolarizingInverseChannel d ε =
      ((1 + ((d : ℝ) ^ 2 - 1) * ε / ((d : ℝ) ^ 2 * (1 - ε)) : ℝ) : ℂ) • LinearMap.id -
        ((ε / ((d : ℝ) ^ 2 * (1 - ε)) : ℝ) : ℂ) •
          ∑ p ∈ Finset.univ.erase ((0, 0) : ZMod d × ZMod d),
            unitaryChannel (weylHeisenbergUnitary d p.1 p.2) := by
  rw [depolarizingInverseChannel_def, mixedUnitaryMap_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, 0) : ZMod d × ZMod d))]
  have h00 : depolarizingInverseCoeff d ε (0, 0) =
      1 + ((d : ℝ) ^ 2 - 1) * ε / ((d : ℝ) ^ 2 * (1 - ε)) := by
    rw [depolarizingInverseCoeff_def]; simp
  have herase : ∀ p ∈ Finset.univ.erase ((0, 0) : ZMod d × ZMod d),
      (depolarizingInverseCoeff d ε p : ℂ) • unitaryChannel (weylHeisenbergUnitary d p.1 p.2) =
        -(((ε / ((d : ℝ) ^ 2 * (1 - ε)) : ℝ) : ℂ) •
          unitaryChannel (weylHeisenbergUnitary d p.1 p.2)) := fun p hp ↦ by
    have hne : p ≠ (0, 0) := Finset.ne_of_mem_erase hp
    rw [depolarizingInverseCoeff_def]
    simp only [hne, ↓reduceIte, neg_div, Complex.ofReal_neg, neg_smul]
  rw [h00, weylHeisenbergUnitary_zero_zero, unitaryChannel_one, Finset.sum_congr rfl herase,
    Finset.sum_neg_distrib, ← Finset.smul_sum, ← sub_eq_add_neg]

private lemma card_erase_zero_zero_zmod (d : ℕ) [NeZero d] :
    ((Finset.univ.erase ((0, 0) : ZMod d × ZMod d)).card : ℝ) = (d : ℝ) ^ 2 - 1 := by
  have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd2_pos : 1 ≤ d * d := Nat.mul_le_mul hd_pos hd_pos
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    ZMod.card d, Nat.cast_sub hd2_pos]
  push_cast
  ring

/-- The mixed-unitary coefficients `depolarizingInverseCoeff d ε` sum to `1` whenever `ε ≠ 1`. -/
theorem sum_depolarizingInverseCoeff (d : ℕ) [NeZero d] {ε : ℝ} (hε : ε ≠ 1) :
    ∑ p : ZMod d × ZMod d, depolarizingInverseCoeff d ε p = 1 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, 0) : ZMod d × ZMod d))]
  have h00 : depolarizingInverseCoeff d ε (0, 0) =
      1 + ((d : ℝ) ^ 2 - 1) * ε / ((d : ℝ) ^ 2 * (1 - ε)) := by
    rw [depolarizingInverseCoeff_def]; simp
  have herase : ∀ p ∈ Finset.univ.erase ((0, 0) : ZMod d × ZMod d),
      depolarizingInverseCoeff d ε p = -ε / ((d : ℝ) ^ 2 * (1 - ε)) := fun p hp ↦ by
    have hne : p ≠ (0, 0) := Finset.ne_of_mem_erase hp
    rw [depolarizingInverseCoeff_def]; simp [hne]
  rw [h00, Finset.sum_congr rfl herase, Finset.sum_const, nsmul_eq_mul, card_erase_zero_zero_zmod]
  field_simp
  ring

/-- Whenever `ε ≠ 1`, `depolarizingInverseChannel d ε` is a mixed unitary map with respect to the
discrete Weyl–Heisenberg unitaries. -/
theorem isMixedUnitaryMap_depolarizingInverseChannel (d : ℕ) [NeZero d] {ε : ℝ} (hε : ε ≠ 1) :
    IsMixedUnitaryMap (fun p : ZMod d × ZMod d ↦ weylHeisenbergUnitary d p.1 p.2)
      (depolarizingInverseChannel d ε) :=
  isMixedUnitaryMap_iff.mpr
    ⟨depolarizingInverseCoeff d ε, sum_depolarizingInverseCoeff d hε,
      depolarizingInverseChannel_def d ε⟩

/-- Whenever `ε ≠ 1`, `depolarizingInverseChannel d ε` is Hermitian- and trace-preserving. -/
theorem isHPTP_depolarizingInverseChannel (d : ℕ) [NeZero d] {ε : ℝ} (hε : ε ≠ 1) :
    IsHPTP (depolarizingInverseChannel d ε) :=
  (isMixedUnitaryMap_depolarizingInverseChannel d hε).isHPTP

private lemma depolarizingInverseChannel_eq_sub_completelyDepolarizing (d : ℕ) [NeZero d]
    {ε : ℝ} (hε : ε ≠ 1) :
    depolarizingInverseChannel d ε =
      (((1 - ε)⁻¹ : ℝ) : ℂ) • LinearMap.id -
        ((ε / (1 - ε) : ℝ) : ℂ) • completelyDepolarizingChannel := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hd_c : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  have hsplit : ∀ p : ZMod d × ZMod d,
      depolarizingInverseCoeff d ε p =
        (if p = (0, 0) then (1 - ε)⁻¹ else 0) - ε / ((d : ℝ) ^ 2 * (1 - ε)) := fun p ↦ by
    rw [depolarizingInverseCoeff_def]
    by_cases hp : p = (0, 0)
    · simp only [hp, ↓reduceIte]; field_simp; ring
    · simp only [hp, ↓reduceIte]; ring
  ext ρ a b
  rw [depolarizingInverseChannel_def, mixedUnitaryMap_def]
  simp only [LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    hsplit, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
    sum_unitaryChannel_weylHeisenberg, completelyDepolarizingChannel_apply, ZMod.card d]
  have hfirst : (∑ x : ZMod d × ZMod d,
      ((if x = (0, 0) then (1 - ε)⁻¹ else 0 : ℝ) : ℂ) •
        unitaryChannel (weylHeisenbergUnitary d x.1 x.2) ρ) =
      (((1 - ε)⁻¹ : ℝ) : ℂ) • ρ := by
    rw [Fintype.sum_eq_single (0, 0) fun p hp ↦ by simp [hp]]
    simp
  rw [hfirst, smul_smul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  push_cast
  field_simp

private lemma completelyDepolarizingChannel_comp_self (d : ℕ) [NeZero d] :
    (completelyDepolarizingChannel (A := ZMod d) (B := ZMod d)).comp
      (completelyDepolarizingChannel (A := ZMod d) (B := ZMod d)) =
      completelyDepolarizingChannel (A := ZMod d) (B := ZMod d) := by
  have hd_c : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  ext ρ a b
  simp only [LinearMap.comp_apply, completelyDepolarizingChannel_apply, ZMod.card d,
    Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  rw [div_mul_cancel₀ _ hd_c]

/-- Left-inverse identity `D_{d, ε}⁻¹ ∘ D_{d, ε} = id` for `ε ≠ 1`. -/
theorem depolarizingInverseChannel_comp_depolarizingChannel (d : ℕ) [NeZero d] {ε : ℝ}
    (hε : ε ≠ 1) :
    (depolarizingInverseChannel d ε).comp (depolarizingChannel d ε) = LinearMap.id := by
  have h1ε : (1 - (ε : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hε.symm)
  rw [depolarizingInverseChannel_eq_sub_completelyDepolarizing d hε,
    depolarizingChannel_eq_add_completelyDepolarizing]
  have hidem : ∀ ρ : Matrix (ZMod d) (ZMod d) ℂ,
      completelyDepolarizingChannel (A := ZMod d) (B := ZMod d)
        (completelyDepolarizingChannel (A := ZMod d) (B := ZMod d) ρ) =
      completelyDepolarizingChannel (A := ZMod d) (B := ZMod d) ρ := fun ρ ↦
    congrArg (fun L ↦ L ρ) (completelyDepolarizingChannel_comp_self d)
  ext ρ a b
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_add, map_smul, hidem ρ, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- Right-inverse identity `D_{d, ε} ∘ D_{d, ε}⁻¹ = id` for `ε ≠ 1`. -/
theorem depolarizingChannel_comp_depolarizingInverseChannel (d : ℕ) [NeZero d] {ε : ℝ}
    (hε : ε ≠ 1) :
    (depolarizingChannel d ε).comp (depolarizingInverseChannel d ε) = LinearMap.id := by
  ext ρ a b
  have hleft : ∀ X, depolarizingInverseChannel d ε (depolarizingChannel d ε X) = X := fun X ↦
    congrArg (fun L ↦ L X) (depolarizingInverseChannel_comp_depolarizingChannel d hε)
  exact congr_fun₂ (comp_right_eq_id_of_left_inv hleft ρ) a b

/-- The qudit depolarizing channel `depolarizingChannel d ε` is invertible whenever `ε ≠ 1`. -/
theorem isInvertibleMap_depolarizingChannel (d : ℕ) [NeZero d] {ε : ℝ} (hε : ε ≠ 1) :
    IsInvertibleMap (depolarizingChannel d ε) :=
  isInvertibleMap_iff.mpr ⟨depolarizingInverseChannel d ε, fun X ↦
    congrArg (fun L ↦ L X) (depolarizingInverseChannel_comp_depolarizingChannel d hε)⟩

/-- At `ε = 1` on any non-trivial qudit system (`1 < d`), `depolarizingChannel d 1` collapses to
the completely depolarizing constant channel and is not invertible. -/
theorem not_isInvertibleMap_depolarizingChannel_one {d : ℕ} [NeZero d] (hd : 1 < d) :
    ¬ IsInvertibleMap (depolarizingChannel d 1) := by
  have : Nontrivial (ZMod d) := (ZMod.nontrivial_iff.mpr (Nat.ne_of_gt hd))
  have heq : depolarizingChannel d 1 =
      constantChannel (((d : ℂ)⁻¹) • (1 : Matrix (ZMod d) (ZMod d) ℂ)) := by
    rw [depolarizingChannel_eq_add_completelyDepolarizing]
    ext ρ a b
    simp [div_eq_mul_inv, ZMod.card d, mul_assoc]
  rw [heq]
  exact not_isInvertibleMap_constantChannel _

/-- Analytical expression `γ(D_{d, ε}⁻¹) = (1 + (1 - 2 / d²) ε) / (1 - ε)` for the exponentiated
physical implementability of the inverse qudit depolarizing channel on `ε ∈ [0, 1)`. -/
theorem gamma_depolarizingInverseChannel (d : ℕ) [NeZero d] {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    gamma (depolarizingInverseChannel d ε) =
      (1 + (1 - 2 / (d : ℝ) ^ 2) * ε) / (1 - ε) := by
  have hne : ε ≠ 1 := hε₁.ne
  rw [depolarizingInverseChannel_def,
    gamma_mixedUnitaryMap (pairwise_orthog_weylHeisenbergUnitary d)
      (sum_depolarizingInverseCoeff d hne)]
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd_pos : 0 < (d : ℝ) := lt_of_lt_of_le zero_lt_one hd_ge
  have hd2_ge : 0 ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε₁
  have hden_pos : 0 < (d : ℝ) ^ 2 * (1 - ε) := by positivity
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, 0) : ZMod d × ZMod d))]
  have h00 : |depolarizingInverseCoeff d ε (0, 0)| =
      1 + ((d : ℝ) ^ 2 - 1) * ε / ((d : ℝ) ^ 2 * (1 - ε)) := by
    rw [depolarizingInverseCoeff_def]
    simp only [↓reduceIte]
    exact abs_of_nonneg (by positivity)
  have herase : ∀ p ∈ Finset.univ.erase ((0, 0) : ZMod d × ZMod d),
      |depolarizingInverseCoeff d ε p| = ε / ((d : ℝ) ^ 2 * (1 - ε)) := fun p hp ↦ by
    have hne0 : p ≠ (0, 0) := Finset.ne_of_mem_erase hp
    rw [depolarizingInverseCoeff_def]
    simp only [hne0, ↓reduceIte, neg_div, abs_neg]
    exact abs_of_nonneg (by positivity)
  rw [h00, Finset.sum_congr rfl herase, Finset.sum_const, nsmul_eq_mul,
    card_erase_zero_zero_zmod]
  field_simp
  ring

/-- Physical implementability `ν(D_{d, ε}⁻¹) = log₂ ((1 + (1 - 2 / d²) ε) / (1 - ε))` of the
inverse qudit depolarizing channel for `ε ∈ [0, 1)`. -/
theorem nu_depolarizingInverseChannel (d : ℕ) [NeZero d] {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    nu (depolarizingInverseChannel d ε) =
      Real.logb 2 ((1 + (1 - 2 / (d : ℝ) ^ 2) * ε) / (1 - ε)) := by
  rw [nu_def, gamma_depolarizingInverseChannel d hε₀ hε₁]

end QuditDepolarizing

/-! ### Qubit dephasing channel, its inverse, and the qudit dephasing remark -/

section Dephasing

/-- The qubit Pauli-`Z` matrix `TauCeti.pauli ![0, 0, 1]` is unitary. -/
theorem pauliZ_mem_unitaryGroup :
    TauCeti.pauli ![0, 0, 1] ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (TauCeti.isHermitian_pauli ![0, 0, 1]).eq, TauCeti.pauli_mul_self]
  have hdot : (![0, 0, 1] ⬝ᵥ ![(0 : ℝ), 0, 1]) = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [hdot, Complex.ofReal_one, one_smul]

/-- Qubit Pauli-`Z` operator `σ_z = TauCeti.pauli ![0, 0, 1]` bundled in
`Matrix.unitaryGroup (Fin 2) ℂ`. -/
def pauliZUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨TauCeti.pauli ![0, 0, 1], pauliZ_mem_unitaryGroup⟩

theorem pauliZUnitary_def :
    pauliZUnitary = ⟨TauCeti.pauli ![0, 0, 1], pauliZ_mem_unitaryGroup⟩ := by rfl

@[simp, grind =]
theorem coe_pauliZUnitary :
    (pauliZUnitary : Matrix (Fin 2) (Fin 2) ℂ) = TauCeti.pauli ![0, 0, 1] := by rfl

@[simp]
theorem pauliZUnitary_mul_self : pauliZUnitary * pauliZUnitary = 1 := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_one, coe_pauliZUnitary, TauCeti.pauli_mul_self]
  have hdot : (![0, 0, 1] ⬝ᵥ ![(0 : ℝ), 0, 1]) = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [hdot, Complex.ofReal_one, one_smul]

/-- When `d = 2`, the generalized Pauli phase operator `Matrix.quditPhase 2` on `ZMod 2` reduces
to the qubit Pauli-`Z` matrix `TauCeti.pauli ![0, 0, 1]` under `Fin 2 ≃ ZMod 2`. -/
theorem quditPhase_two_submatrix_eq_pauliZ :
    (Matrix.quditPhase 2).submatrix (fun i : Fin 2 ↦ (i.val : ZMod 2))
        (fun i : Fin 2 ↦ (i.val : ZMod 2)) =
      TauCeti.pauli ![0, 0, 1] := by
  have hroot1 : WeylHeisenberg.rootOfUnity (1 : ZMod 2) = -1 := by
    have hsq : WeylHeisenberg.rootOfUnity (1 : ZMod 2) ^ 2 = 1 := by
      rw [sq, ← WeylHeisenberg.rootOfUnity_add]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, WeylHeisenberg.rootOfUnity_zero]
    have hne1 : WeylHeisenberg.rootOfUnity (1 : ZMod 2) ≠ 1 :=
      mt (WeylHeisenberg.rootOfUnity_eq_one_iff (1 : ZMod 2)).mp (by decide)
    exact (sq_eq_one_iff.mp hsq).resolve_left hne1
  ext i j
  rw [TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.quditPhase_apply, WeylHeisenberg.rootOfUnity_zero, hroot1]

/-- Qubit dephasing quantum channel `F_ε(ρ) = (1 - ε) ρ + ε σ_z ρ σ_z`. -/
def dephasingChannel (ε : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - ε : ℝ) : ℂ) • LinearMap.id + (ε : ℂ) • unitaryChannel pauliZUnitary

theorem dephasingChannel_def (ε : ℝ) :
    dephasingChannel ε =
      ((1 - ε : ℝ) : ℂ) • LinearMap.id + (ε : ℂ) • unitaryChannel pauliZUnitary := by rfl

@[simp, grind =]
theorem dephasingChannel_apply (ε : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    dephasingChannel ε ρ =
      ((1 - ε : ℝ) : ℂ) • ρ +
        (ε : ℂ) • (TauCeti.pauli ![0, 0, 1] * ρ * TauCeti.pauli ![0, 0, 1]) := by
  rw [dephasingChannel_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.smul_apply, unitaryChannel_apply, coe_pauliZUnitary,
    (TauCeti.isHermitian_pauli ![0, 0, 1]).eq]

/-- For `ε ∈ [0, 1]`, the qubit dephasing channel `dephasingChannel ε` is CPTP. -/
theorem isCPTP_dephasingChannel {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    IsCPTP (dephasingChannel ε) := by
  rw [dephasingChannel_def]
  exact IsCPTP.convex_add isCPTP_id (isCPTP_unitaryChannel pauliZUnitary)
    (sub_nonneg.mpr hε₁) hε₀ (sub_add_cancel 1 ε)

/-- Inverse linear map `F_ε⁻¹(ρ) = ((1 - ε)/(1 - 2ε)) ρ - (ε/(1 - 2ε)) σ_z ρ σ_z` of the qubit
dephasing channel as a mixed unitary map over `{I, σ_z}`. -/
def dephasingInverseChannel (ε : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  mixedUnitaryMap ![(1 - ε) / (1 - 2 * ε), -ε / (1 - 2 * ε)] ![1, pauliZUnitary]

theorem dephasingInverseChannel_def (ε : ℝ) :
    dephasingInverseChannel ε =
      mixedUnitaryMap ![(1 - ε) / (1 - 2 * ε), -ε / (1 - 2 * ε)] ![1, pauliZUnitary] := by rfl

/-- Explicit two-term difference form of `dephasingInverseChannel ε`. -/
theorem dephasingInverseChannel_eq_sub (ε : ℝ) :
    dephasingInverseChannel ε =
      (((1 - ε) / (1 - 2 * ε) : ℝ) : ℂ) • LinearMap.id -
        ((ε / (1 - 2 * ε) : ℝ) : ℂ) • unitaryChannel pauliZUnitary := by
  rw [dephasingInverseChannel_def, mixedUnitaryMap_def, Fin.sum_univ_two]
  simp [neg_div, sub_eq_add_neg]

@[simp, grind =]
theorem dephasingInverseChannel_apply (ε : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    dephasingInverseChannel ε ρ =
      (((1 - ε) / (1 - 2 * ε) : ℝ) : ℂ) • ρ -
        ((ε / (1 - 2 * ε) : ℝ) : ℂ) •
          (TauCeti.pauli ![0, 0, 1] * ρ * TauCeti.pauli ![0, 0, 1]) := by
  rw [dephasingInverseChannel_eq_sub, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.smul_apply, unitaryChannel_apply, coe_pauliZUnitary,
    (TauCeti.isHermitian_pauli ![0, 0, 1]).eq]

private lemma pairwise_orthog_one_pauliZUnitary :
    Pairwise fun i j : Fin 2 ↦
      ((![1, pauliZUnitary] i : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
        (![1, pauliZUnitary] j : Matrix (Fin 2) (Fin 2) ℂ)).trace = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simp [TauCeti.trace_pauli]
  · simp [(TauCeti.isHermitian_pauli ![0, 0, 1]).eq, TauCeti.trace_pauli]
  · exact (hij rfl).elim

private lemma sum_dephasingInverseCoeff {ε : ℝ} (hε : ε ≠ 1 / 2) :
    ∑ i : Fin 2, (![(1 - ε) / (1 - 2 * ε), -ε / (1 - 2 * ε)] : Fin 2 → ℝ) i = 1 := by
  have h12 : 1 - ε * 2 ≠ 0 := by intro h; apply hε; linarith
  rw [Fin.sum_univ_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring

/-- Whenever `ε ≠ 1 / 2`, `dephasingInverseChannel ε` is a mixed unitary map with respect to
`![1, pauliZUnitary]`. -/
theorem isMixedUnitaryMap_dephasingInverseChannel {ε : ℝ} (hε : ε ≠ 1 / 2) :
    IsMixedUnitaryMap ![1, pauliZUnitary] (dephasingInverseChannel ε) :=
  isMixedUnitaryMap_iff.mpr
    ⟨![(1 - ε) / (1 - 2 * ε), -ε / (1 - 2 * ε)], sum_dephasingInverseCoeff hε,
      dephasingInverseChannel_def ε⟩

/-- Whenever `ε ≠ 1 / 2`, `dephasingInverseChannel ε` is Hermitian- and trace-preserving. -/
theorem isHPTP_dephasingInverseChannel {ε : ℝ} (hε : ε ≠ 1 / 2) :
    IsHPTP (dephasingInverseChannel ε) :=
  (isMixedUnitaryMap_dephasingInverseChannel hε).isHPTP

/-- Left-inverse identity `F_ε⁻¹ ∘ F_ε = id` for `ε ≠ 1 / 2`. -/
theorem dephasingInverseChannel_comp_dephasingChannel {ε : ℝ} (hε : ε ≠ 1 / 2) :
    (dephasingInverseChannel ε).comp (dephasingChannel ε) = LinearMap.id := by
  have h12r : 1 - 2 * ε ≠ 0 := by intro h; apply hε; linarith
  have h12c : (1 - (ε : ℂ) * 2) ≠ 0 := by
    have heq : (1 - (ε : ℂ) * 2) = ((1 - 2 * ε : ℝ) : ℂ) := by push_cast; ring
    rw [heq]
    exact Complex.ofReal_ne_zero.mpr h12r
  have hZ2 : (unitaryChannel pauliZUnitary).comp (unitaryChannel pauliZUnitary) =
      LinearMap.id := by
    rw [← unitaryChannel_mul, pauliZUnitary_mul_self, unitaryChannel_one]
  have hZρ : ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      unitaryChannel pauliZUnitary (unitaryChannel pauliZUnitary ρ) = ρ := fun ρ ↦
    congrArg (fun L ↦ L ρ) hZ2
  rw [dephasingInverseChannel_eq_sub, dephasingChannel_def]
  ext ρ a b
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_add, map_smul, hZρ ρ, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- Right-inverse identity `F_ε ∘ F_ε⁻¹ = id` for `ε ≠ 1 / 2`. -/
theorem dephasingChannel_comp_dephasingInverseChannel {ε : ℝ} (hε : ε ≠ 1 / 2) :
    (dephasingChannel ε).comp (dephasingInverseChannel ε) = LinearMap.id := by
  ext ρ a b
  have hleft : ∀ X, dephasingInverseChannel ε (dephasingChannel ε X) = X := fun X ↦
    congrArg (fun L ↦ L X) (dephasingInverseChannel_comp_dephasingChannel hε)
  exact congr_fun₂ (comp_right_eq_id_of_left_inv hleft ρ) a b

/-- The qubit dephasing channel `dephasingChannel ε` is invertible whenever `ε ≠ 1 / 2`. -/
theorem isInvertibleMap_dephasingChannel {ε : ℝ} (hε : ε ≠ 1 / 2) :
    IsInvertibleMap (dephasingChannel ε) :=
  isInvertibleMap_iff.mpr ⟨dephasingInverseChannel ε, fun X ↦
    congrArg (fun L ↦ L X) (dephasingInverseChannel_comp_dephasingChannel hε)⟩

/-- At `ε = 1 / 2`, `dephasingChannel (1 / 2)` annihilates `σ_x = TauCeti.pauli ![1, 0, 0]` and is
therefore not invertible. -/
theorem not_isInvertibleMap_dephasingChannel_half :
    ¬ IsInvertibleMap (dephasingChannel (1 / 2)) := by
  rw [isInvertibleMap_iff]
  rintro ⟨N, hN⟩
  let X : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
  have hFX : dephasingChannel (1 / 2) X = 0 := by
    ext i j
    rw [dephasingChannel_apply]
    fin_cases i <;> fin_cases j <;>
      simp [X, TauCeti.pauli_apply] <;> ring
  have hX0 : X = 0 := by
    calc X = N (dephasingChannel (1 / 2) X) := (hN X).symm
      _ = N 0 := by rw [hFX]
      _ = 0 := map_zero N
  have h01 : X 0 1 = 0 := congr_fun₂ hX0 0 1
  simp [X, TauCeti.pauli_apply] at h01

/-- Analytical expression `γ(F_ε⁻¹) = 1 / (1 - 2ε)` for the exponentiated physical
implementability of the inverse qubit dephasing channel on `ε ∈ [0, 1 / 2)`. -/
theorem gamma_dephasingInverseChannel {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 2) :
    gamma (dephasingInverseChannel ε) = 1 / (1 - 2 * ε) := by
  have hne : ε ≠ 1 / 2 := hε₁.ne
  have h12_pos : 0 < 1 - 2 * ε := by linarith
  have h1_nonneg : 0 ≤ 1 - ε := by linarith
  rw [dephasingInverseChannel_def,
    gamma_mixedUnitaryMap pairwise_orthog_one_pauliZUnitary (sum_dephasingInverseCoeff hne),
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [abs_of_nonneg (div_nonneg h1_nonneg h12_pos.le), neg_div, abs_neg,
    abs_of_nonneg (div_nonneg hε₀ h12_pos.le)]
  field_simp
  ring

/-- Physical implementability `ν(F_ε⁻¹) = log₂ (1 / (1 - 2ε))` of the inverse qubit dephasing
channel for `ε ∈ [0, 1 / 2)`. -/
theorem nu_dephasingInverseChannel {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 2) :
    nu (dephasingInverseChannel ε) = Real.logb 2 (1 / (1 - 2 * ε)) := by
  rw [nu_def, gamma_dephasingInverseChannel hε₀ hε₁]

/-- Qudit dephasing quantum channel `F_{d, ε}(ρ) = (1 - ε) ρ + ε Z ρ Zᴴ` on `ZMod d`, where
`Z = Matrix.quditPhase d` is the generalized Pauli phase operator. -/
def quditDephasingChannel (d : ℕ) [NeZero d] (ε : ℝ) :
    Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ :=
  ((1 - ε : ℝ) : ℂ) • LinearMap.id + (ε : ℂ) • unitaryChannel (weylHeisenbergUnitary d 0 1)

theorem quditDephasingChannel_def (d : ℕ) [NeZero d] (ε : ℝ) :
    quditDephasingChannel d ε =
      ((1 - ε : ℝ) : ℂ) • LinearMap.id +
        (ε : ℂ) • unitaryChannel (weylHeisenbergUnitary d 0 1) := by rfl

@[simp, grind =]
theorem quditDephasingChannel_apply (d : ℕ) [NeZero d] (ε : ℝ)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    quditDephasingChannel d ε ρ =
      ((1 - ε : ℝ) : ℂ) • ρ + (ε : ℂ) • (Matrix.quditPhase d * ρ * (Matrix.quditPhase d)ᴴ) := by
  rw [quditDephasingChannel_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.smul_apply, unitaryChannel_apply, coe_weylHeisenbergUnitary,
    Matrix.weylHeisenberg_zero_one]

/-- For `ε ∈ [0, 1]`, the qudit dephasing channel `quditDephasingChannel d ε` is CPTP. -/
theorem isCPTP_quditDephasingChannel (d : ℕ) [NeZero d] {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    IsCPTP (quditDephasingChannel d ε) := by
  rw [quditDephasingChannel_def]
  exact IsCPTP.convex_add isCPTP_id (isCPTP_unitaryChannel _)
    (sub_nonneg.mpr hε₁) hε₀ (sub_add_cancel 1 ε)

/-- For every dimension `d ≥ 3`, the generalized Pauli phase operator `Matrix.quditPhase d` is not
Hermitian (`Zᴴ ≠ Z`). -/
theorem not_isHermitian_quditPhase_of_two_lt {d : ℕ} (hd : 2 < d) :
    ¬ (Matrix.quditPhase d).IsHermitian := by
  have : NeZero d := ⟨by omega⟩
  intro hH
  have h11 := congr_fun₂ hH.eq (1 : ZMod d) (1 : ZMod d)
  rw [Matrix.conjTranspose_apply, Matrix.quditPhase_apply_self,
    WeylHeisenberg.rootOfUnity_star] at h11
  have heq : (-1 : ZMod d) = (1 : ZMod d) := WeylHeisenberg.rootOfUnity_injective h11
  have htwo : ((2 : ℕ) : ZMod d) = 0 := by
    have hadd : (1 : ZMod d) + 1 = 0 := by linear_combination -heq
    exact_mod_cast hadd
  have hdvd : d ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d).mp htwo
  exact Nat.not_dvd_of_pos_of_lt (by omega) hd hdvd

/-- On a qutrit (`d = 3`), the generalized Pauli phase operator `Matrix.quditPhase 3` is not
Hermitian (`Zᴴ ≠ Z`). -/
theorem not_isHermitian_quditPhase_three :
    ¬ (Matrix.quditPhase 3).IsHermitian :=
  not_isHermitian_quditPhase_of_two_lt (by omega)

end Dephasing

end Papers.arxiv_2012_10959
