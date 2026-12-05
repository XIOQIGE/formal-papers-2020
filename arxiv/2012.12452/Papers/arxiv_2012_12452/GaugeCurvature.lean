module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangqin Zhang, Yisong Yang, "Yang–Mills
   monopoles in extremal Reissner–Nordström black hole metric", arXiv:2012.12452,
   https://arxiv.org/abs/2012.12452, DOI: https://doi.org/10.1063/5.0046290. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2012_12452.StaticDefs
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# SU(2) Monopole Gauge Connection and Non-Abelian Yang–Mills Curvature

Canonical `SU(2)` Pauli and `𝔰𝔲(2)` Lie algebra generators, magnetic monopole gauge connection
`A`, and non-Abelian Yang–Mills curvature 2-form `F = dA + A ∧ A` with Lie-algebra components
`F^a_{μν}` under standard Lean axioms.

## Main declarations
`pauliMat`, `su2Gen`, `leviCivita3`, `conjTranspose_su2Gen`, `trace_su2Gen`,
`su2Gen_mul_sub_mul`, `trace_su2Gen_mul_su2Gen`, `linearIndependent_su2Gen`, `su2OneParam`,
`exp_smul_su2Gen`, `su2OneParam_mem_specialUnitaryGroup`, `exp_smul_su2Gen_mem_specialUnitaryGroup`,
`monopoleOneFormOmega`, `ymGaugeConn`, `ymGaugeConn_eq_monopoleOneFormOmega`, `coordPartialMat`,
`ymCurvatureMat`, `ymCurvatureComp`, `ymCurvatureMat_ymGaugeConn`, `ymCurvatureComp_ymGaugeConn`,
`ymCurvatureComp_ymGaugeConn_indep`.

## Source correspondence
`black-hole-ym.tex` (`arXiv:2012.12452v2`): Section 2, Eqs. `(2.9)`–`(2.17)`.
-/
public section
namespace Papers.arxiv_2012_12452

open MeasureTheory Set Filter
open scoped BigOperators Matrix Topology

/-! ### 1. Canonical `SU(2)` and `𝔰𝔲(2)` Pauli Generators -/
section SU2Generators

/-- Standard `2 × 2` complex Pauli matrix `σ_a` (`a : Fin 3`) via `TauCeti.pauli`. -/
noncomputable def pauliMat (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single a 1)

theorem pauliMat_def (a : Fin 3) : pauliMat a = TauCeti.pauli (Pi.single a 1) := by rfl

/-- Anti-Hermitian `𝔰𝔲(2)` generator `t_a = σ_a / (2 i)` (`a : Fin 3`). -/
noncomputable def su2Gen (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 * Complex.I)⁻¹ : ℂ) • pauliMat a

theorem su2Gen_def (a : Fin 3) : su2Gen a = ((2 * Complex.I)⁻¹ : ℂ) • pauliMat a := by rfl

/-- Three-dimensional Levi-Civita symbol `ε_{abc}` defined via the canonical cross product on
standard basis vectors of `Fin 3 → ℝ`. -/
def leviCivita3 (a b c : Fin 3) : ℝ :=
  (Pi.single a (1 : ℝ) ⨯₃ Pi.single b (1 : ℝ)) c

theorem leviCivita3_def (a b c : Fin 3) :
    leviCivita3 a b c = (Pi.single a (1 : ℝ) ⨯₃ Pi.single b (1 : ℝ)) c := by rfl

private theorem two_mul_I_ne_zero : (2 * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero Complex.I_ne_zero

private theorem inv_two_mul_I_sq : (((2 * Complex.I)⁻¹ : ℂ) ^ 2) = -(1 / 4 : ℂ) := by
  rw [inv_pow, mul_pow, Complex.I_sq]; norm_num

/-- Skew-Hermiticity `(t_a)ᴴ = -t_a` of the `𝔰𝔲(2)` generators. -/
@[simp] theorem conjTranspose_su2Gen (a : Fin 3) :
    (su2Gen a).conjTranspose = -su2Gen a := by
  rw [su2Gen_def, Matrix.conjTranspose_smul, pauliMat_def,
    (TauCeti.isHermitian_pauli _).eq]
  have hstar : star ((2 * Complex.I)⁻¹ : ℂ) = -((2 * Complex.I)⁻¹ : ℂ) := by
    rw [star_inv₀, star_mul', Complex.star_def, map_ofNat, Complex.conj_I]
    ring
  rw [hstar, neg_smul]

/-- Tracelessness `tr(t_a) = 0` of the `𝔰𝔲(2)` generators. -/
@[simp] theorem trace_su2Gen (a : Fin 3) : (su2Gen a).trace = 0 := by
  rw [su2Gen_def, Matrix.trace_smul, pauliMat_def, TauCeti.trace_pauli, smul_zero]

/-- Square identity `t_a² = -(1 / 4) I₂` for each `𝔰𝔲(2)` generator. -/
theorem su2Gen_mul_self (a : Fin 3) :
    su2Gen a * su2Gen a = -(1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [su2Gen_def, pauliMat_def, smul_mul_smul_comm, ← sq, inv_two_mul_I_sq,
    TauCeti.pauli_mul_self]
  have hdot : (Pi.single a (1 : ℝ) ⬝ᵥ Pi.single a (1 : ℝ)) = 1 := by simp
  rw [hdot, Complex.ofReal_one, one_smul]

/-- Trace orthogonality `tr(t_a t_b) = -(1 / 2) δ_{ab}` of the `𝔰𝔲(2)` generators. -/
theorem trace_su2Gen_mul_su2Gen (a b : Fin 3) :
    (su2Gen a * su2Gen b).trace = if a = b then (-1 / 2 : ℂ) else 0 := by
  rw [su2Gen_def, su2Gen_def, pauliMat_def, pauliMat_def, smul_mul_smul_comm, ← sq,
    inv_two_mul_I_sq, Matrix.trace_smul, TauCeti.trace_pauli_mul_pauli]
  split_ifs with hab
  · subst hab
    have hdot : (Pi.single a (1 : ℝ) ⬝ᵥ Pi.single a (1 : ℝ)) = 1 := by simp
    rw [hdot, Complex.ofReal_one, smul_eq_mul]; ring
  · have hdot : (Pi.single a (1 : ℝ) ⬝ᵥ Pi.single b (1 : ℝ)) = 0 := by simp [hab]
    rw [hdot, Complex.ofReal_zero, mul_zero, smul_zero]

/-- Commutation relation `[t_a, t_b] = ∑_c ε_{abc} t_c` of the `𝔰𝔲(2)` Lie algebra. -/
theorem su2Gen_mul_sub_mul (a b : Fin 3) :
    su2Gen a * su2Gen b - su2Gen b * su2Gen a =
      ∑ c : Fin 3, (leviCivita3 a b c : ℂ) • su2Gen c := by
  have hv : Pi.single a (1 : ℝ) ⨯₃ Pi.single b (1 : ℝ) =
      ∑ c : Fin 3, leviCivita3 a b c • Pi.single c (1 : ℝ) := by
    ext c; simp [leviCivita3_def, Finset.sum_apply, Pi.single_apply]
  have hpauli : TauCeti.pauli (Pi.single a (1 : ℝ) ⨯₃ Pi.single b (1 : ℝ)) =
      ∑ c : Fin 3, (leviCivita3 a b c : ℂ) • pauliMat c := by
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [LinearMap.map_smul, ← pauliMat_def]
    ext i j; simp [Complex.real_smul]
  calc su2Gen a * su2Gen b - su2Gen b * su2Gen a
      = (((2 * Complex.I)⁻¹ : ℂ) * ((2 * Complex.I)⁻¹ : ℂ)) •
          (pauliMat a * pauliMat b - pauliMat b * pauliMat a) := by
        rw [su2Gen_def, su2Gen_def, smul_mul_smul_comm, smul_mul_smul_comm, smul_sub]
    _ = ((2 * Complex.I)⁻¹ : ℂ) •
          TauCeti.pauli (Pi.single a (1 : ℝ) ⨯₃ Pi.single b (1 : ℝ)) := by
        rw [pauliMat_def, pauliMat_def, TauCeti.pauli_mul_sub_mul_pauli, smul_smul]
        congr 1; field_simp [two_mul_I_ne_zero]
    _ = ∑ c : Fin 3, (leviCivita3 a b c : ℂ) • su2Gen c := by
        rw [hpauli, Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [su2Gen_def, smul_comm]

/-- Pairwise commutator `[t_1, t_2] = t_3`. -/
theorem su2Gen_comm_01 : su2Gen 0 * su2Gen 1 - su2Gen 1 * su2Gen 0 = su2Gen 2 := by
  rw [su2Gen_mul_sub_mul, Fin.sum_univ_three]
  simp [leviCivita3_def, crossProduct]

/-- Pairwise commutator `[t_2, t_3] = t_1`. -/
theorem su2Gen_comm_12 : su2Gen 1 * su2Gen 2 - su2Gen 2 * su2Gen 1 = su2Gen 0 := by
  rw [su2Gen_mul_sub_mul, Fin.sum_univ_three]
  simp [leviCivita3_def, crossProduct]

/-- Pairwise commutator `[t_3, t_1] = t_2`. -/
theorem su2Gen_comm_20 : su2Gen 2 * su2Gen 0 - su2Gen 0 * su2Gen 2 = su2Gen 1 := by
  rw [su2Gen_mul_sub_mul, Fin.sum_univ_three]
  simp [leviCivita3_def, crossProduct]

/-- Linear independence of the generators `{t_1, t_2, t_3}` over `ℂ`. -/
theorem linearIndependent_complex_su2Gen : LinearIndependent ℂ su2Gen := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have htr : ((∑ a : Fin 3, g a • su2Gen a) * su2Gen i).trace = 0 := by
    rw [hg, zero_mul, Matrix.trace_zero]
  rw [Finset.sum_mul, Matrix.trace_sum] at htr
  have hsum : (∑ a : Fin 3, ((g a • su2Gen a) * su2Gen i).trace) = (-1 / 2 : ℂ) * g i := by
    trans ∑ a : Fin 3, g a * (if a = i then (-1 / 2 : ℂ) else 0)
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_mul_assoc, Matrix.trace_smul, trace_su2Gen_mul_su2Gen, smul_eq_mul]
    · simp; ring
  rw [hsum, mul_eq_zero] at htr
  exact htr.resolve_left (by norm_num)

/-- Linear independence of the generators `{t_1, t_2, t_3}` over `ℝ`. -/
theorem linearIndependent_su2Gen : LinearIndependent ℝ su2Gen :=
  linearIndependent_complex_su2Gen.restrict_scalars' ℝ

/-- Every skew-Hermitian traceless `2 × 2` complex matrix is an `ℝ`-linear combination of
`su2Gen`. -/
theorem exists_real_comb_su2Gen_of_skewHermitian_traceless {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hskew : X.conjTranspose = -X) (htr : X.trace = 0) :
    ∃ c : Fin 3 → ℝ, ∑ a : Fin 3, (c a : ℂ) • su2Gen a = X := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := (2 * Complex.I) • X
  let v : Fin 3 → ℝ := TauCeti.pauliCoord A
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hskew]
    have hst : star (2 * Complex.I : ℂ) = -(2 * Complex.I) := by
      rw [star_mul', Complex.star_def, map_ofNat, Complex.conj_I]; ring
    rw [hst, smul_neg, neg_smul, neg_neg]
  have hA_tr : A.trace = 0 := by
    rw [Matrix.trace_smul, htr, smul_zero]
  refine ⟨v, ?_⟩
  have hA_eq : TauCeti.pauli v = A := TauCeti.pauli_pauliCoord hA_herm hA_tr
  have hexp : v = ∑ a : Fin 3, v a • Pi.single a (1 : ℝ) := by
    ext a; simp [Finset.sum_apply, Pi.single_apply]
  have hsumA : ∑ a : Fin 3, v a • pauliMat a = A := by
    calc ∑ a : Fin 3, v a • pauliMat a
        = ∑ a : Fin 3, TauCeti.pauli (v a • Pi.single a (1 : ℝ)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [LinearMap.map_smul, pauliMat_def]
      _ = TauCeti.pauli (∑ a : Fin 3, v a • Pi.single a (1 : ℝ)) := (map_sum _ _ _).symm
      _ = A := by rw [← hexp, hA_eq]
  have hsmul : ∑ a : Fin 3, (v a : ℂ) • su2Gen a =
      ((2 * Complex.I)⁻¹ : ℂ) • ∑ a : Fin 3, v a • pauliMat a := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ext i j; simp [su2Gen_def, Complex.real_smul, mul_left_comm]
  rw [hsmul, hsumA]
  dsimp [A]; rw [smul_smul, inv_mul_cancel₀ two_mul_I_ne_zero, one_smul]

/-- One-parameter `SU(2)` subgroup element `cos(θ / 2) I₂ + 2 sin(θ / 2) t_a`. -/
noncomputable def su2OneParam (a : Fin 3) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ((2 * Real.sin (θ / 2) : ℝ) : ℂ) • su2Gen a

theorem su2OneParam_def (a : Fin 3) (θ : ℝ) :
    su2OneParam a θ =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((2 * Real.sin (θ / 2) : ℝ) : ℂ) • su2Gen a := by rfl

/-- Membership of `su2OneParam a θ` in `Matrix.specialUnitaryGroup (Fin 2) ℂ`. -/
theorem su2OneParam_mem_specialUnitaryGroup (a : Fin 3) (θ : ℝ) :
    su2OneParam a θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  let c : ℂ := (Real.cos (θ / 2) : ℂ)
  let s : ℂ := ((2 * Real.sin (θ / 2) : ℝ) : ℂ)
  refine ⟨?_, ?_⟩
  · have hstar : star (su2OneParam a θ) =
        c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - s • su2Gen a := by
      have hconjT : (su2Gen a).conjTranspose = -su2Gen a := conjTranspose_su2Gen a
      ext i j
      rw [Matrix.star_apply, su2OneParam_def, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        star_add, star_mul', star_mul']
      have hc : star c = c := Complex.conj_ofReal _
      have hs : star s = s := Complex.conj_ofReal _
      have h1 : star (if j = i then (1 : ℂ) else 0) = if i = j then (1 : ℂ) else 0 := by
        split_ifs with hij hji <;> simp_all
      have hg : star (su2Gen a j i) = -(su2Gen a i j) := by
        simpa [Matrix.conjTranspose_apply, Matrix.neg_apply] using congrFun (congrFun hconjT i) j
      change star c * star (if j = i then (1 : ℂ) else 0) + star s * star (su2Gen a j i) =
        c * (if i = j then 1 else 0) - s * su2Gen a i j
      rw [hc, hs, h1, hg]; ring
    rw [hstar, su2OneParam_def]
    change (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - s • su2Gen a) * (c • 1 + s • su2Gen a) = 1
    have hprod : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - s • su2Gen a) * (c • 1 + s • su2Gen a) =
        (c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (s ^ 2) • (su2Gen a * su2Gen a) := by
      rw [sub_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
        smul_mul_smul_comm, smul_mul_smul_comm, one_mul, mul_one, one_mul, ← sq, ← sq,
        mul_comm s c]
      abel
    rw [hprod, su2Gen_mul_self, smul_smul, ← sub_smul]
    have htrig : c ^ 2 - s ^ 2 * (-(1 / 4 : ℂ)) = 1 := by
      dsimp [c, s]
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
      linear_combination hcs
    rw [htrig, one_smul]
  · have hP : su2OneParam a θ =
        (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (-Complex.I * Real.sin (θ / 2) : ℂ) • pauliMat a := by
      rw [su2OneParam_def, su2Gen_def, smul_smul]
      congr 2; rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [two_mul_I_ne_zero]; rw [Complex.I_sq]; ring
    rw [hP]
    let d : ℂ := -Complex.I * Real.sin (θ / 2)
    let P := pauliMat a
    have htrP : P 0 0 + P 1 1 = 0 := by
      simpa [P, pauliMat_def, Matrix.trace_fin_two] using
        TauCeti.trace_pauli (Pi.single a (1 : ℝ))
    have hdetP : P 0 0 * P 1 1 - P 0 1 * P 1 0 = -1 := by
      have hd := TauCeti.det_pauli (Pi.single a (1 : ℝ))
      have hdot : (Pi.single a (1 : ℝ) ⬝ᵥ Pi.single a (1 : ℝ)) = 1 := by simp
      rw [hdot, Complex.ofReal_one] at hd
      simpa [P, pauliMat_def, Matrix.det_fin_two] using hd
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero, zero_add]
    calc ((Real.cos (θ / 2) : ℂ) + d * P 0 0) * ((Real.cos (θ / 2) : ℂ) + d * P 1 1) -
            d * P 0 1 * (d * P 1 0)
        = (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.cos (θ / 2) : ℂ) * d * (P 0 0 + P 1 1) +
            d ^ 2 * (P 0 0 * P 1 1 - P 0 1 * P 1 0) := by ring
      _ = (Real.cos (θ / 2) : ℂ) ^ 2 - d ^ 2 := by rw [htrP, hdetP]; ring
      _ = 1 := by
          dsimp [d]
          have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
            exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
          rw [mul_pow, neg_sq, Complex.I_sq]; linear_combination hcs

private theorem exp_smul_su2Gen_two (θ : ℝ) :
    NormedSpace.exp ((θ : ℂ) • su2Gen 2) = su2OneParam 2 θ := by
  have hdiag : ((θ : ℂ) • su2Gen 2) =
      Matrix.diagonal ![-(Complex.I * ((θ / 2 : ℝ) : ℂ)), Complex.I * ((θ / 2 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su2Gen_def, pauliMat_def, TauCeti.pauli_apply, Complex.ofReal_div] <;>
      field_simp [two_mul_I_ne_zero]
  rw [hdiag, Matrix.exp_diagonal, Pi.exp_def]
  have hexp_pos : NormedSpace.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [← Complex.exp_eq_exp_ℂ, mul_comm Complex.I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hexp_neg : NormedSpace.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) =
      (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) := by
    have h1 : -(Complex.I * ((θ / 2 : ℝ) : ℂ)) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_neg]; ring
    rw [← Complex.exp_eq_exp_ℂ, h1, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
  ext i j
  fin_cases i <;> fin_cases j
  · change NormedSpace.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) = su2OneParam 2 θ 0 0
    rw [hexp_neg]
    simp [su2OneParam_def, su2Gen_def, pauliMat_def, TauCeti.pauli_apply, Complex.ofReal_mul]
    field_simp [two_mul_I_ne_zero]
    ring
  · simp [su2OneParam_def, su2Gen_def, pauliMat_def, TauCeti.pauli_apply]
  · simp [su2OneParam_def, su2Gen_def, pauliMat_def, TauCeti.pauli_apply]
  · change NormedSpace.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) = su2OneParam 2 θ 1 1
    rw [hexp_pos]
    simp [su2OneParam_def, su2Gen_def, pauliMat_def, TauCeti.pauli_apply, Complex.ofReal_mul]
    field_simp [two_mul_I_ne_zero]

/-- Exact matrix exponential identity `exp(θ t_a) = cos(θ / 2) I₂ + 2 sin(θ / 2) t_a`. -/
theorem exp_smul_su2Gen (a : Fin 3) (θ : ℝ) :
    NormedSpace.exp ((θ : ℂ) • su2Gen a) = su2OneParam a θ := by
  have hconj : ∀ (U V : Matrix (Fin 2) (Fin 2) ℂ),
      U * V = 1 → V * U = 1 → U * su2Gen 2 * V = su2Gen a →
      NormedSpace.exp ((θ : ℂ) • su2Gen a) = su2OneParam a θ := by
    intro U V hUV hVU hUG
    have hunit : IsUnit U := ⟨⟨U, V, hUV, hVU⟩, rfl⟩
    have hinv : U⁻¹ = V := Matrix.inv_eq_right_inv hUV
    have hA : ((θ : ℂ) • su2Gen a) = U * ((θ : ℂ) • su2Gen 2) * U⁻¹ := by
      rw [hinv, ← hUG, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [hA, Matrix.exp_conj U _ hunit, exp_smul_su2Gen_two θ, su2OneParam_def, su2OneParam_def,
      mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, hinv, hUV,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hUG]
  have h2 : NormedSpace.exp ((θ : ℂ) • su2Gen 2) = su2OneParam 2 θ := exp_smul_su2Gen_two θ
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  fin_cases a
  · refine hconj (Matrix.of ![![1, 1], ![1, -1]])
      ((1 / 2 : ℂ) • Matrix.of ![![1, 1], ![1, -1]]) ?_ ?_ ?_ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [su2Gen_def, pauliMat_def, TauCeti.pauli_apply, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring
  · refine hconj (Matrix.of ![![1, 1], ![Complex.I, -Complex.I]])
      ((1 / 2 : ℂ) • Matrix.of ![![1, -Complex.I], ![1, Complex.I]]) ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;>
        (apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      all_goals norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        (apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      all_goals norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        (apply Complex.ext <;>
          simp [su2Gen_def, pauliMat_def, TauCeti.pauli_apply, Matrix.mul_apply,
            Fin.sum_univ_two])
      all_goals norm_num
  · exact h2

/-- Exponential one-parameter subgroup `exp(θ t_a)` lies in `SU(2)`. -/
theorem exp_smul_su2Gen_mem_specialUnitaryGroup (a : Fin 3) (θ : ℝ) :
    NormedSpace.exp ((θ : ℂ) • su2Gen a) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [exp_smul_su2Gen]
  exact su2OneParam_mem_specialUnitaryGroup a θ

end SU2Generators

/-! ### 2. Magnetic Monopole Gauge Connection and Non-Abelian Curvature -/
section GaugeConnectionAndCurvature

/-- Angular Lie-algebraic 1-form `ω = t_1 dθ + t_2 sin θ dφ` in coordinates `(τ, x, θ, φ)`. -/
noncomputable def monopoleOneFormOmega (θ : ℝ) (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match μ with
  | 0 => 0
  | 1 => 0
  | 2 => su2Gen 0
  | 3 => (Real.sin θ : ℂ) • su2Gen 1

theorem monopoleOneFormOmega_def (θ : ℝ) (μ : Fin 4) :
    monopoleOneFormOmega θ μ =
      match μ with
      | 0 => 0
      | 1 => 0
      | 2 => su2Gen 0
      | 3 => (Real.sin θ : ℂ) • su2Gen 1 := by rfl

@[simp, grind =] theorem monopoleOneFormOmega_zero (θ : ℝ) : monopoleOneFormOmega θ 0 = 0 := by rfl
@[simp, grind =] theorem monopoleOneFormOmega_one (θ : ℝ) : monopoleOneFormOmega θ 1 = 0 := by rfl
@[simp, grind =] theorem monopoleOneFormOmega_two (θ : ℝ) :
    monopoleOneFormOmega θ 2 = su2Gen 0 := by rfl
@[simp, grind =] theorem monopoleOneFormOmega_three (θ : ℝ) :
    monopoleOneFormOmega θ 3 = (Real.sin θ : ℂ) • su2Gen 1 := by rfl

/-- Magnetic monopole `𝔰𝔲(2)` gauge connection `A = W(τ, x) ω + t_3 cos θ dφ` in spacetime
coordinates `y = (τ, x, θ, φ)`. -/
noncomputable def ymGaugeConn (u : ℝ → ℝ → ℝ) (y : Fin 4 → ℝ) (μ : Fin 4) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  match μ with
  | 0 => 0
  | 1 => 0
  | 2 => (u (y 0) (y 1) : ℂ) • su2Gen 0
  | 3 => (u (y 0) (y 1) * Real.sin (y 2) : ℂ) • su2Gen 1 + (Real.cos (y 2) : ℂ) • su2Gen 2

theorem ymGaugeConn_def (u : ℝ → ℝ → ℝ) (y : Fin 4 → ℝ) (μ : Fin 4) :
    ymGaugeConn u y μ =
      match μ with
      | 0 => 0
      | 1 => 0
      | 2 => (u (y 0) (y 1) : ℂ) • su2Gen 0
      | 3 => (u (y 0) (y 1) * Real.sin (y 2) : ℂ) • su2Gen 1 +
          (Real.cos (y 2) : ℂ) • su2Gen 2 := by rfl

@[simp, grind =] theorem ymGaugeConn_zero (u : ℝ → ℝ → ℝ) (y : Fin 4 → ℝ) :
    ymGaugeConn u y 0 = 0 := by rfl
@[simp, grind =] theorem ymGaugeConn_one (u : ℝ → ℝ → ℝ) (y : Fin 4 → ℝ) :
    ymGaugeConn u y 1 = 0 := by rfl
@[simp, grind =] theorem ymGaugeConn_two (u : ℝ → ℝ → ℝ) (y : Fin 4 → ℝ) :
    ymGaugeConn u y 2 = (u (y 0) (y 1) : ℂ) • su2Gen 0 := by rfl
@[simp, grind =] theorem ymGaugeConn_three (u : ℝ → ℝ → ℝ) (y : Fin 4 → ℝ) :
    ymGaugeConn u y 3 =
      (u (y 0) (y 1) * Real.sin (y 2) : ℂ) • su2Gen 1 + (Real.cos (y 2) : ℂ) • su2Gen 2 := by rfl

/-- Decomposition `A_μ = W(τ, x) ω_μ + δ_{μ, 3} cos θ t_3` matching the monopole ansatz. -/
theorem ymGaugeConn_eq_monopoleOneFormOmega (u : ℝ → ℝ → ℝ) (y : Fin 4 → ℝ) (μ : Fin 4) :
    ymGaugeConn u y μ =
      (u (y 0) (y 1) : ℂ) • monopoleOneFormOmega (y 2) μ +
        if μ = 3 then (Real.cos (y 2) : ℂ) • su2Gen 2 else 0 := by
  fin_cases μ <;> simp [smul_smul]

/-- Entrywise coordinate partial derivative `∂_μ M(y)` of a `2 × 2` complex matrix field via
`coordPartial` on real and imaginary parts. -/
noncomputable def coordPartialMat (M : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (μ : Fin 4) (y : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    (coordPartial (fun z ↦ (M z i j).re) μ y : ℂ) +
      Complex.I * (coordPartial (fun z ↦ (M z i j).im) μ y : ℂ)

theorem coordPartialMat_def (M : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (μ : Fin 4) (y : Fin 4 → ℝ) :
    coordPartialMat M μ y =
      Matrix.of fun i j ↦
        (coordPartial (fun z ↦ (M z i j).re) μ y : ℂ) +
          Complex.I * (coordPartial (fun z ↦ (M z i j).im) μ y : ℂ) := by rfl

@[simp] theorem coordPartialMat_const (B : Matrix (Fin 2) (Fin 2) ℂ) (μ : Fin 4) (y : Fin 4 → ℝ) :
    coordPartialMat (fun _ ↦ B) μ y = 0 := by
  ext i j; simp [coordPartialMat_def]

private def HasCoordPartialMatAt (M : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (D : Matrix (Fin 2) (Fin 2) ℂ) (μ : Fin 4) (y : Fin 4 → ℝ) : Prop :=
  ∀ i j : Fin 2,
    HasDerivAt (fun s ↦ (M (Function.update y μ s) i j).re) (D i j).re (y μ) ∧
      HasDerivAt (fun s ↦ (M (Function.update y μ s) i j).im) (D i j).im (y μ)

private theorem HasCoordPartialMatAt.coordPartialMat_eq
    {M : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ} {D : Matrix (Fin 2) (Fin 2) ℂ}
    {μ : Fin 4} {y : Fin 4 → ℝ} (h : HasCoordPartialMatAt M D μ y) :
    coordPartialMat M μ y = D := by
  ext i j
  rw [coordPartialMat_def, Matrix.of_apply, HasDerivAt.coordPartial_eq (h i j).1,
    HasDerivAt.coordPartial_eq (h i j).2, mul_comm Complex.I, Complex.re_add_im]

private theorem hasCoordPartialMatAt_real_smul {f : (Fin 4 → ℝ) → ℝ} {d : ℝ}
    (B : Matrix (Fin 2) (Fin 2) ℂ) {μ : Fin 4} {y : Fin 4 → ℝ}
    (hf : HasDerivAt (fun s ↦ f (Function.update y μ s)) d (y μ)) :
    HasCoordPartialMatAt (fun z ↦ (f z : ℂ) • B) ((d : ℂ) • B) μ y := fun i j ↦ by
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hre : ∀ r : ℝ, ((r : ℂ) * B i j).re = r * (B i j).re := fun r ↦ by simp
  have him : ∀ r : ℝ, ((r : ℂ) * B i j).im = r * (B i j).im := fun r ↦ by simp
  simp_rw [hre, him]
  exact ⟨hf.mul_const _, hf.mul_const _⟩

private theorem HasCoordPartialMatAt.add
    {M₁ M₂ : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ} {D₁ D₂ : Matrix (Fin 2) (Fin 2) ℂ}
    {μ : Fin 4} {y : Fin 4 → ℝ} (h₁ : HasCoordPartialMatAt M₁ D₁ μ y)
    (h₂ : HasCoordPartialMatAt M₂ D₂ μ y) :
    HasCoordPartialMatAt (fun z ↦ M₁ z + M₂ z) (D₁ + D₂) μ y := fun i j ↦ by
  simp only [Matrix.add_apply, Complex.add_re, Complex.add_im]
  exact ⟨(h₁ i j).1.add (h₂ i j).1, (h₁ i j).2.add (h₂ i j).2⟩

/-- Non-Abelian Yang–Mills curvature matrix `F_{μν} = ∂_μ A_ν - ∂_ν A_μ + [A_μ, A_ν]`. -/
noncomputable def ymCurvatureMat (A : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (y : Fin 4 → ℝ) (μ ν : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  coordPartialMat (fun z ↦ A z ν) μ y - coordPartialMat (fun z ↦ A z μ) ν y +
    (A y μ * A y ν - A y ν * A y μ)

theorem ymCurvatureMat_def (A : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (y : Fin 4 → ℝ) (μ ν : Fin 4) :
    ymCurvatureMat A y μ ν =
      coordPartialMat (fun z ↦ A z ν) μ y - coordPartialMat (fun z ↦ A z μ) ν y +
        (A y μ * A y ν - A y ν * A y μ) := by rfl

/-- Antisymmetry `F_{νμ} = -F_{μν}` of `ymCurvatureMat`. -/
theorem ymCurvatureMat_swap (A : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (y : Fin 4 → ℝ) (μ ν : Fin 4) :
    ymCurvatureMat A y ν μ = -ymCurvatureMat A y μ ν := by
  rw [ymCurvatureMat_def, ymCurvatureMat_def]; abel

/-- Diagonal vanishing `F_{μμ} = 0` of `ymCurvatureMat`. -/
@[simp] theorem ymCurvatureMat_self (A : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (y : Fin 4 → ℝ) (μ : Fin 4) :
    ymCurvatureMat A y μ μ = 0 := by
  rw [ymCurvatureMat_def]; simp

/-- Real Lie-algebra coordinate components `F^a_{μν}` defined via `F = F^a_{μν} t_a dx^μ ∧ dx^ν`
so that `ymCurvatureMat A y μ ν = 2 ∑_a F^a_{μν} t_a` and `F^a_{μν} = -Re tr(F_{μν} t_a)`. -/
noncomputable def ymCurvatureComp (A : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (a : Fin 3) (y : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  -((ymCurvatureMat A y μ ν * su2Gen a).trace).re

theorem ymCurvatureComp_def (A : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (a : Fin 3) (y : Fin 4 → ℝ) (μ ν : Fin 4) :
    ymCurvatureComp A a y μ ν = -((ymCurvatureMat A y μ ν * su2Gen a).trace).re := by rfl

/-- Antisymmetry `F^a_{νμ} = -F^a_{μν}` of `ymCurvatureComp`. -/
theorem ymCurvatureComp_swap (A : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (a : Fin 3) (y : Fin 4 → ℝ) (μ ν : Fin 4) :
    ymCurvatureComp A a y ν μ = -ymCurvatureComp A a y μ ν := by
  rw [ymCurvatureComp_def, ymCurvatureComp_def, ymCurvatureMat_swap, neg_mul,
    Matrix.trace_neg, Complex.neg_re, neg_neg]

/-- Diagonal vanishing `F^a_{μμ} = 0` of `ymCurvatureComp`. -/
@[simp] theorem ymCurvatureComp_self (A : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (a : Fin 3) (y : Fin 4 → ℝ) (μ : Fin 4) :
    ymCurvatureComp A a y μ μ = 0 := by
  rw [ymCurvatureComp_def, ymCurvatureMat_self, zero_mul, Matrix.trace_zero, Complex.zero_re,
    neg_zero]

private theorem ymCurvatureComp_of_sum_su2Gen
    {A : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} {y : Fin 4 → ℝ} {μ ν : Fin 4}
    {c : Fin 3 → ℝ}
    (hF : ymCurvatureMat A y μ ν = ∑ b : Fin 3, ((2 * c b : ℝ) : ℂ) • su2Gen b) (a : Fin 3) :
    ymCurvatureComp A a y μ ν = c a := by
  rw [ymCurvatureComp_def, hF, Finset.sum_mul, Matrix.trace_sum]
  have hsum : (∑ b : Fin 3, ((((2 * c b : ℝ) : ℂ) • su2Gen b) * su2Gen a).trace) =
      (-(c a) : ℂ) := by
    trans ∑ b : Fin 3, ((2 * c b : ℝ) : ℂ) * (if b = a then (-1 / 2 : ℂ) else 0)
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [smul_mul_assoc, Matrix.trace_smul, trace_su2Gen_mul_su2Gen, smul_eq_mul]
    · simp; ring
  rw [hsum, Complex.neg_re, Complex.ofReal_re, neg_neg]

/-- Closed-form matrix curvature `F_{μν}` of the monopole gauge connection `ymGaugeConn u` on all
upper-triangular index pairs `(μ, ν)` (`μ < ν`). -/
theorem ymCurvatureMat_ymGaugeConn {u : ℝ → ℝ → ℝ} {y : Fin 4 → ℝ}
    (hu0 : DifferentiableAt ℝ (fun s ↦ u s (y 1)) (y 0))
    (hu1 : DifferentiableAt ℝ (u (y 0)) (y 1)) :
    ymCurvatureMat (ymGaugeConn u) y 0 1 = 0 ∧
      ymCurvatureMat (ymGaugeConn u) y 0 2 =
        ((deriv (fun s ↦ u s (y 1)) (y 0) : ℝ) : ℂ) • su2Gen 0 ∧
      ymCurvatureMat (ymGaugeConn u) y 1 2 =
        ((deriv (u (y 0)) (y 1) : ℝ) : ℂ) • su2Gen 0 ∧
      ymCurvatureMat (ymGaugeConn u) y 0 3 =
        ((Real.sin (y 2) * deriv (fun s ↦ u s (y 1)) (y 0) : ℝ) : ℂ) • su2Gen 1 ∧
      ymCurvatureMat (ymGaugeConn u) y 1 3 =
        ((Real.sin (y 2) * deriv (u (y 0)) (y 1) : ℝ) : ℂ) • su2Gen 1 ∧
      ymCurvatureMat (ymGaugeConn u) y 2 3 =
        ((Real.sin (y 2) * (u (y 0) (y 1) ^ 2 - 1) : ℝ) : ℂ) • su2Gen 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ymCurvatureMat_def]
  · rw [ymCurvatureMat_def]; simp_rw [ymGaugeConn_zero, coordPartialMat_const]
    have hd : coordPartialMat (fun z ↦ ymGaugeConn u z 2) 0 y =
        ((deriv (fun s ↦ u s (y 1)) (y 0) : ℝ) : ℂ) • su2Gen 0 := by
      simp_rw [ymGaugeConn_two]
      refine (hasCoordPartialMatAt_real_smul (su2Gen 0) ?_).coordPartialMat_eq
      simpa [Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)] using hu0.hasDerivAt
    rw [hd]; simp
  · rw [ymCurvatureMat_def]; simp_rw [ymGaugeConn_one, coordPartialMat_const]
    have hd : coordPartialMat (fun z ↦ ymGaugeConn u z 2) 1 y =
        ((deriv (u (y 0)) (y 1) : ℝ) : ℂ) • su2Gen 0 := by
      simp_rw [ymGaugeConn_two]
      refine (hasCoordPartialMatAt_real_smul (su2Gen 0) ?_).coordPartialMat_eq
      simpa [Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)] using hu1.hasDerivAt
    rw [hd]; simp
  · rw [ymCurvatureMat_def]; simp_rw [ymGaugeConn_zero, coordPartialMat_const]
    have hd : coordPartialMat (fun z ↦ ymGaugeConn u z 3) 0 y =
        ((deriv (fun s ↦ u s (y 1)) (y 0) * Real.sin (y 2) : ℝ) : ℂ) • su2Gen 1 +
          ((0 : ℝ) : ℂ) • su2Gen 2 := by
      simp_rw [ymGaugeConn_three, ← Complex.ofReal_mul]
      refine ((hasCoordPartialMatAt_real_smul (su2Gen 1) ?_).add
        (hasCoordPartialMatAt_real_smul (su2Gen 2) ?_)).coordPartialMat_eq
      · simpa [Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0)] using
          hu0.hasDerivAt.mul_const (Real.sin (y 2))
      · simpa [Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0)] using
          hasDerivAt_const (y 0) (Real.cos (y 2))
    rw [hd]; simp [mul_comm (Real.sin (y 2))]
  · rw [ymCurvatureMat_def]; simp_rw [ymGaugeConn_one, coordPartialMat_const]
    have hd : coordPartialMat (fun z ↦ ymGaugeConn u z 3) 1 y =
        ((deriv (u (y 0)) (y 1) * Real.sin (y 2) : ℝ) : ℂ) • su2Gen 1 +
          ((0 : ℝ) : ℂ) • su2Gen 2 := by
      simp_rw [ymGaugeConn_three, ← Complex.ofReal_mul]
      refine ((hasCoordPartialMatAt_real_smul (su2Gen 1) ?_).add
        (hasCoordPartialMatAt_real_smul (su2Gen 2) ?_)).coordPartialMat_eq
      · simpa [Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
          Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)] using
          hu1.hasDerivAt.mul_const (Real.sin (y 2))
      · simpa [Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)] using
          hasDerivAt_const (y 1) (Real.cos (y 2))
    rw [hd]; simp [mul_comm (Real.sin (y 2))]
  · rw [ymCurvatureMat_def]
    have hd32 : coordPartialMat (fun z ↦ ymGaugeConn u z 2) 3 y = 0 := by
      simp_rw [ymGaugeConn_two]
      have h := (hasCoordPartialMatAt_real_smul (su2Gen 0) (d := 0) (μ := 3) (y := y)
        (f := fun z ↦ u (z 0) (z 1)) (by
          simpa [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
            Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3)] using
            hasDerivAt_const (y 3) (u (y 0) (y 1)))).coordPartialMat_eq
      simpa using h
    have hd23 : coordPartialMat (fun z ↦ ymGaugeConn u z 3) 2 y =
        ((u (y 0) (y 1) * Real.cos (y 2) : ℝ) : ℂ) • su2Gen 1 +
          ((-Real.sin (y 2) : ℝ) : ℂ) • su2Gen 2 := by
      simp_rw [ymGaugeConn_three, ← Complex.ofReal_mul]
      refine ((hasCoordPartialMatAt_real_smul (su2Gen 1) ?_).add
        (hasCoordPartialMatAt_real_smul (su2Gen 2) ?_)).coordPartialMat_eq
      · simpa [Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)] using
          (Real.hasDerivAt_sin (y 2)).const_mul (u (y 0) (y 1))
      · simpa [Function.update_self] using Real.hasDerivAt_cos (y 2)
    have hcomm : ymGaugeConn u y 2 * ymGaugeConn u y 3 -
        ymGaugeConn u y 3 * ymGaugeConn u y 2 =
        ((u (y 0) (y 1) ^ 2 * Real.sin (y 2) : ℝ) : ℂ) • su2Gen 2 -
          ((u (y 0) (y 1) * Real.cos (y 2) : ℝ) : ℂ) • su2Gen 1 := by
      rw [ymGaugeConn_two, ymGaugeConn_three]
      have hc01 := su2Gen_comm_01
      have hc02 : su2Gen 0 * su2Gen 2 - su2Gen 2 * su2Gen 0 = -su2Gen 1 := by
        rw [← su2Gen_comm_20]; abel
      calc ((u (y 0) (y 1) : ℂ) • su2Gen 0) *
              ((u (y 0) (y 1) * Real.sin (y 2) : ℂ) • su2Gen 1 +
                (Real.cos (y 2) : ℂ) • su2Gen 2) -
            ((u (y 0) (y 1) * Real.sin (y 2) : ℂ) • su2Gen 1 +
              (Real.cos (y 2) : ℂ) • su2Gen 2) *
              ((u (y 0) (y 1) : ℂ) • su2Gen 0)
          = ((u (y 0) (y 1) : ℂ) * (u (y 0) (y 1) * Real.sin (y 2) : ℂ)) •
              (su2Gen 0 * su2Gen 1 - su2Gen 1 * su2Gen 0) +
            ((u (y 0) (y 1) : ℂ) * (Real.cos (y 2) : ℂ)) •
              (su2Gen 0 * su2Gen 2 - su2Gen 2 * su2Gen 0) := by
            rw [mul_add, add_mul, smul_mul_smul_comm, smul_mul_smul_comm,
              smul_mul_smul_comm, smul_mul_smul_comm]
            simp only [mul_comm (u (y 0) (y 1) * Real.sin (y 2) : ℂ),
              mul_comm (Real.cos (y 2) : ℂ) (u (y 0) (y 1) : ℂ)]
            rw [smul_sub, smul_sub]
            abel
        _ = ((u (y 0) (y 1) ^ 2 * Real.sin (y 2) : ℝ) : ℂ) • su2Gen 2 -
              ((u (y 0) (y 1) * Real.cos (y 2) : ℝ) : ℂ) • su2Gen 1 := by
            rw [hc01, hc02, smul_neg, ← sub_eq_add_neg]
            congr 1
            · congr 1; push_cast; ring
            · congr 1; push_cast; ring
    rw [hd23, hd32, sub_zero, hcomm]
    ext i j; simp; ring

/-- Explicit real Lie-algebra coordinate formula for `F^a_{μν}` of `ymGaugeConn u` on all `48`
index triples `(a, μ, ν)`. -/
@[expose] noncomputable def monopoleCurvatureFormula (u : ℝ → ℝ → ℝ) (a : Fin 3) (y : Fin 4 → ℝ)
    (μ ν : Fin 4) : ℝ :=
  match a, μ, ν with
  | 0, 0, 2 => deriv (fun s ↦ u s (y 1)) (y 0) / 2
  | 0, 2, 0 => -(deriv (fun s ↦ u s (y 1)) (y 0) / 2)
  | 0, 1, 2 => deriv (u (y 0)) (y 1) / 2
  | 0, 2, 1 => -(deriv (u (y 0)) (y 1) / 2)
  | 1, 0, 3 => Real.sin (y 2) * deriv (fun s ↦ u s (y 1)) (y 0) / 2
  | 1, 3, 0 => -(Real.sin (y 2) * deriv (fun s ↦ u s (y 1)) (y 0) / 2)
  | 1, 1, 3 => Real.sin (y 2) * deriv (u (y 0)) (y 1) / 2
  | 1, 3, 1 => -(Real.sin (y 2) * deriv (u (y 0)) (y 1) / 2)
  | 2, 2, 3 => Real.sin (y 2) * (u (y 0) (y 1) ^ 2 - 1) / 2
  | 2, 3, 2 => -(Real.sin (y 2) * (u (y 0) (y 1) ^ 2 - 1) / 2)
  | _, _, _ => 0

theorem monopoleCurvatureFormula_def (u : ℝ → ℝ → ℝ) (a : Fin 3) (y : Fin 4 → ℝ)
    (μ ν : Fin 4) :
    monopoleCurvatureFormula u a y μ ν =
      match a, μ, ν with
      | 0, 0, 2 => deriv (fun s ↦ u s (y 1)) (y 0) / 2
      | 0, 2, 0 => -(deriv (fun s ↦ u s (y 1)) (y 0) / 2)
      | 0, 1, 2 => deriv (u (y 0)) (y 1) / 2
      | 0, 2, 1 => -(deriv (u (y 0)) (y 1) / 2)
      | 1, 0, 3 => Real.sin (y 2) * deriv (fun s ↦ u s (y 1)) (y 0) / 2
      | 1, 3, 0 => -(Real.sin (y 2) * deriv (fun s ↦ u s (y 1)) (y 0) / 2)
      | 1, 1, 3 => Real.sin (y 2) * deriv (u (y 0)) (y 1) / 2
      | 1, 3, 1 => -(Real.sin (y 2) * deriv (u (y 0)) (y 1) / 2)
      | 2, 2, 3 => Real.sin (y 2) * (u (y 0) (y 1) ^ 2 - 1) / 2
      | 2, 3, 2 => -(Real.sin (y 2) * (u (y 0) (y 1) ^ 2 - 1) / 2)
      | _, _, _ => 0 := by rfl

/-- Exact Lie-algebra expansion `F_{μν} = ∑_a (2 F^a_{μν}) t_a` and evaluation of all `48`
components `F^a_{μν}` of `ymGaugeConn u`. -/
theorem ymCurvatureComp_ymGaugeConn {u : ℝ → ℝ → ℝ} {y : Fin 4 → ℝ}
    (hu0 : DifferentiableAt ℝ (fun s ↦ u s (y 1)) (y 0))
    (hu1 : DifferentiableAt ℝ (u (y 0)) (y 1)) :
    (∀ (a : Fin 3) (μ ν : Fin 4),
        ymCurvatureComp (ymGaugeConn u) a y μ ν = monopoleCurvatureFormula u a y μ ν) ∧
      ∀ μ ν : Fin 4,
        ymCurvatureMat (ymGaugeConn u) y μ ν =
          ∑ a : Fin 3, ((2 * ymCurvatureComp (ymGaugeConn u) a y μ ν : ℝ) : ℂ) • su2Gen a := by
  obtain ⟨h01, h02, h12, h03, h13, h23⟩ := ymCurvatureMat_ymGaugeConn hu0 hu1
  have hmat : ∀ μ ν : Fin 4,
      ymCurvatureMat (ymGaugeConn u) y μ ν =
        ∑ a : Fin 3, ((2 * monopoleCurvatureFormula u a y μ ν : ℝ) : ℂ) • su2Gen a := by
    intro μ ν
    fin_cases μ <;> fin_cases ν <;> dsimp
    · simp [monopoleCurvatureFormula]
    · simp [h01, monopoleCurvatureFormula]
    · rw [h02, Fin.sum_univ_three]
      simp only [monopoleCurvatureFormula, mul_zero, zero_smul, add_zero]
      exact congrArg (fun r : ℝ ↦ (r : ℂ) • su2Gen 0) (by dsimp; ring)
    · rw [h03, Fin.sum_univ_three]
      simp only [monopoleCurvatureFormula, mul_zero, zero_smul, zero_add, add_zero]
      exact congrArg (fun r : ℝ ↦ (r : ℂ) • su2Gen 1) (by dsimp; ring)
    · rw [ymCurvatureMat_swap, h01]; simp [monopoleCurvatureFormula]
    · simp [monopoleCurvatureFormula]
    · rw [h12, Fin.sum_univ_three]
      simp only [monopoleCurvatureFormula, mul_zero, zero_smul, add_zero]
      exact congrArg (fun r : ℝ ↦ (r : ℂ) • su2Gen 0) (by dsimp; ring)
    · rw [h13, Fin.sum_univ_three]
      simp only [monopoleCurvatureFormula, mul_zero, zero_smul, zero_add, add_zero]
      exact congrArg (fun r : ℝ ↦ (r : ℂ) • su2Gen 1) (by dsimp; ring)
    · rw [ymCurvatureMat_swap, h02, Fin.sum_univ_three, ← neg_smul]
      simp only [monopoleCurvatureFormula, mul_zero, zero_smul, add_zero, ← Complex.ofReal_neg]
      exact congrArg (fun r : ℝ ↦ (r : ℂ) • su2Gen 0) (by dsimp; ring)
    · rw [ymCurvatureMat_swap, h12, Fin.sum_univ_three, ← neg_smul]
      simp only [monopoleCurvatureFormula, mul_zero, zero_smul, add_zero, ← Complex.ofReal_neg]
      exact congrArg (fun r : ℝ ↦ (r : ℂ) • su2Gen 0) (by dsimp; ring)
    · simp [monopoleCurvatureFormula]
    · rw [h23, Fin.sum_univ_three]
      simp only [monopoleCurvatureFormula, mul_zero, zero_smul, zero_add]
      exact congrArg (fun r : ℝ ↦ (r : ℂ) • su2Gen 2) (by dsimp; ring)
    · rw [ymCurvatureMat_swap, h03, Fin.sum_univ_three, ← neg_smul]
      simp only [monopoleCurvatureFormula, mul_zero, zero_smul, zero_add, add_zero,
        ← Complex.ofReal_neg]
      exact congrArg (fun r : ℝ ↦ (r : ℂ) • su2Gen 1) (by dsimp; ring)
    · rw [ymCurvatureMat_swap, h13, Fin.sum_univ_three, ← neg_smul]
      simp only [monopoleCurvatureFormula, mul_zero, zero_smul, zero_add, add_zero,
        ← Complex.ofReal_neg]
      exact congrArg (fun r : ℝ ↦ (r : ℂ) • su2Gen 1) (by dsimp; ring)
    · rw [ymCurvatureMat_swap, h23, Fin.sum_univ_three, ← neg_smul]
      simp only [monopoleCurvatureFormula, mul_zero, zero_smul, zero_add, ← Complex.ofReal_neg]
      exact congrArg (fun r : ℝ ↦ (r : ℂ) • su2Gen 2) (by dsimp; ring)
    · simp [monopoleCurvatureFormula]
  have hcomp : ∀ (a : Fin 3) (μ ν : Fin 4),
      ymCurvatureComp (ymGaugeConn u) a y μ ν = monopoleCurvatureFormula u a y μ ν :=
    fun a μ ν ↦ ymCurvatureComp_of_sum_su2Gen (hmat μ ν) a
  refine ⟨hcomp, fun μ ν ↦ ?_⟩
  simp_rw [hcomp]
  exact hmat μ ν

/-- Explicit five independent nonzero curvature components of `ymGaugeConn u`. -/
theorem ymCurvatureComp_ymGaugeConn_indep {u : ℝ → ℝ → ℝ} {y : Fin 4 → ℝ}
    (hu0 : DifferentiableAt ℝ (fun s ↦ u s (y 1)) (y 0))
    (hu1 : DifferentiableAt ℝ (u (y 0)) (y 1)) :
    ymCurvatureComp (ymGaugeConn u) 0 y 0 2 = deriv (fun s ↦ u s (y 1)) (y 0) / 2 ∧
      ymCurvatureComp (ymGaugeConn u) 0 y 1 2 = deriv (u (y 0)) (y 1) / 2 ∧
      ymCurvatureComp (ymGaugeConn u) 1 y 0 3 =
        Real.sin (y 2) * deriv (fun s ↦ u s (y 1)) (y 0) / 2 ∧
      ymCurvatureComp (ymGaugeConn u) 1 y 1 3 =
        Real.sin (y 2) * deriv (u (y 0)) (y 1) / 2 ∧
      ymCurvatureComp (ymGaugeConn u) 2 y 2 3 =
        Real.sin (y 2) * (u (y 0) (y 1) ^ 2 - 1) / 2 := by
  have hc := (ymCurvatureComp_ymGaugeConn hu0 hu1).1
  simp [hc, monopoleCurvatureFormula]

end GaugeConnectionAndCurvature
end Papers.arxiv_2012_12452
