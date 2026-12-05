module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayoung Choi, Seonguk Yoo, "Any multi-index
   sequence has an interpolating measure", arXiv:2012.07258, https://arxiv.org/abs/2012.07258.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.MeasureTheory.Integral.PowerMoment
public import PaperLib.MeasureTheory.Measure.DiracCombination
public import PaperLib.Optimization.SumOfSquares.MomentCone
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Moment Sequences, Interpolating Measures, Varieties, and Rank-One Matrices

Foundational definitions and calculus for the truncated and full real multi-index moment problem
with signed measures, built directly on `Optimization.SumOfSquares` and `MeasureTheory`:
multi-indices and monomial evaluation (`MultiIndex`, `TruncatedIndex`, `monomialEval`), Riesz
functionals and moment matrices (`rieszFunctional`, `momentMatrix`, `momentMatrix_injective`),
interpolating and representing measures (`IsInterpolatingMeasure`, `IsRepresentingMeasure`,
`IsFullInterpolatingMeasure`), atomic signed measures (`signedAtomicMeasure`) and their Jordan
split, quadrature/cubature rules (`IsQuadratureRule`), polynomial–vector correspondence
(`polyToVec`, `vecToPoly`), algebraic varieties and $V$-consistency (`momentVariety`,
`IsVConsistent`), and rank-one point-evaluation matrices (`pointVec`, `pointEvalMatrixMat`).

## Main declarations

- `Papers.«arxiv-2012.07258».MultiIndex`, `Papers.«arxiv-2012.07258».TruncatedIndex`,
  `Papers.«arxiv-2012.07258».TruncatedSeq`, `Papers.«arxiv-2012.07258».FullSeq`,
  `Papers.«arxiv-2012.07258».monomialEval`.
- `Papers.«arxiv-2012.07258».rieszFunctional`, `Papers.«arxiv-2012.07258».momentMatrix`,
  `Papers.«arxiv-2012.07258».momentMatrix_injective`.
- `Papers.«arxiv-2012.07258».IsInterpolatingMeasure`,
  `Papers.«arxiv-2012.07258».IsRepresentingMeasure`,
  `Papers.«arxiv-2012.07258».IsFullInterpolatingMeasure`.
- `Papers.«arxiv-2012.07258».signedAtomicMeasure`,
  `Papers.«arxiv-2012.07258».signedAtomicMeasure_eq_weightedDiracSum_sub`,
  `Papers.«arxiv-2012.07258».signedAtomicMeasure_eq_weightedDiracFinsetSum_sub`.
- `Papers.«arxiv-2012.07258».IsQuadratureRule`,
  `Papers.«arxiv-2012.07258».isQuadratureRule_two_point_witness`.
- `Papers.«arxiv-2012.07258».polyToVec`, `Papers.«arxiv-2012.07258».vecToPoly`,
  `Papers.«arxiv-2012.07258».colRelPoly`, `Papers.«arxiv-2012.07258».momentVariety`,
  `Papers.«arxiv-2012.07258».seqVariety`, `Papers.«arxiv-2012.07258».IsVConsistent`,
  `Papers.«arxiv-2012.07258».IsSeqVConsistent`.
- `Papers.«arxiv-2012.07258».pointVec`, `Papers.«arxiv-2012.07258».pointEvalMatrixMat`,
  `Papers.«arxiv-2012.07258».isInterpolatingMeasure_signedAtomicMeasure_iff`.

## Source correspondence

Corresponds to `main.tex` (Sections 1 and 2, lines 188–438):
- Moment sequences and measures: `MultiIndex`, `TruncatedIndex`, `TruncatedSeq`, `FullSeq`,
  `monomialEval`, `momentMatrix`, `IsInterpolatingMeasure`, `IsRepresentingMeasure`,
  `IsFullInterpolatingMeasure`.
- Quadrature/cubature rule (Section 1): `IsQuadratureRule`, `isQuadratureRule_two_point_witness`.
- Variety (`\label{d-variety}`), Riesz functional, and $V$-consistency (`\label{cs}`):
  `polyToVec`, `vecToPoly`, `colRelPoly`, `momentVariety`, `seqVariety`, `rieszFunctional`,
  `IsVConsistent`, `IsSeqVConsistent`.
- Positive/negative atomic split (`\label{eq2}`): `signedAtomicMeasure`,
  `signedAtomicMeasure_eq_weightedDiracSum_sub`,
  `signedAtomicMeasure_eq_weightedDiracFinsetSum_sub`, `exists_finset_signedAtomicMeasure_eq_sub`.
- Point vectors $\mathbf{v}(\mathbf{w})$, rank-one matrices $P(\mathbf{w})$, and atomic matrix
  decomposition (Section 2.2): `pointVec`, `pointEvalMatrixMat`,
  `isInterpolatingMeasure_signedAtomicMeasure_iff`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Papers.arxiv_2012_07258

/-! ### Multi-indices, sequences, and monomial evaluation -/

section MultiIndexAndMonomial

/-- A `d`-dimensional nonnegative integer multi-index `i ∈ ℤ_+^d`, represented as `Fin d →₀ ℕ`. -/
abbrev MultiIndex (d : ℕ) : Type := Fin d →₀ ℕ

/-- A truncated `d`-dimensional multi-index of total degree at most `m`. -/
abbrev TruncatedIndex (d m : ℕ) : Type :=
  Optimization.SumOfSquares.BoundedDegreeIndex (Fin d) m

/-- A real truncated moment sequence `β^{(m)}` of degree `m` in `d` variables. -/
abbrev TruncatedSeq (d m : ℕ) : Type := TruncatedIndex d m → ℝ

/-- An infinite (full) real multi-index sequence `β^{(∞)}` in `d` variables. -/
abbrev FullSeq (d : ℕ) : Type := MultiIndex d → ℝ

/-- The total degree `|i|` of `i : MultiIndex d` equals `∑ k : Fin d, i k`. -/
theorem multiIndex_degree_eq_sum {d : ℕ} (i : MultiIndex d) : i.degree = ∑ k : Fin d, i k :=
  Finsupp.sum_fintype i (fun _ e ↦ e) fun _ ↦ rfl

/-- Monomial evaluation `x^i = x_1^{i_1} ⋯ x_d^{i_d}` on `Fin d → ℝ`, with `0^0 = 1`. -/
noncomputable def monomialEval (d : ℕ) (x : Fin d → ℝ) (i : MultiIndex d) : ℝ :=
  ∏ k : Fin d, x k ^ i k

/-- Definitional formula for `monomialEval`. -/
theorem monomialEval_def (d : ℕ) (x : Fin d → ℝ) (i : MultiIndex d) :
    monomialEval d x i = ∏ k : Fin d, x k ^ i k := rfl

/-- Component evaluation formula for `monomialEval`. -/
@[simp, grind =]
theorem monomialEval_apply (d : ℕ) (x : Fin d → ℝ) (i : MultiIndex d) :
    monomialEval d x i = ∏ k : Fin d, x k ^ i k := rfl

/-- `monomialEval d x i` equals `MvPolynomial.eval x (MvPolynomial.monomial i 1)`. -/
theorem monomialEval_eq_eval_monomial (d : ℕ) (x : Fin d → ℝ) (i : MultiIndex d) :
    monomialEval d x i = MvPolynomial.eval x (MvPolynomial.monomial i (1 : ℝ)) := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]; rfl

/-- `monomialEval` on `TruncatedIndex d m` agrees with `Optimization.SumOfSquares.monomialVec`. -/
theorem monomialEval_eq_monomialVec {d m : ℕ} (x : Fin d → ℝ) (i : TruncatedIndex d m) :
    monomialEval d x i.1 = Optimization.SumOfSquares.monomialVec m x i := rfl

/-- Evaluating the zero multi-index monomial yields `1`. -/
theorem monomialEval_zero (d : ℕ) (x : Fin d → ℝ) : monomialEval d x 0 = 1 := by
  simp [monomialEval_apply]

/-- Monomial evaluation is multiplicative in the multi-index. -/
theorem monomialEval_add (d : ℕ) (x : Fin d → ℝ) (i j : MultiIndex d) :
    monomialEval d x (i + j) = monomialEval d x i * monomialEval d x j := by
  simp only [monomialEval_apply, Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- Evaluating a single-coordinate power multi-index `Finsupp.single k n` yields `x k ^ n`. -/
theorem monomialEval_single (d : ℕ) (x : Fin d → ℝ) (k : Fin d) (n : ℕ) :
    monomialEval d x (Finsupp.single k n) = x k ^ n := by
  classical
  simp only [monomialEval_apply, Finsupp.single_apply]
  trans ∏ j : Fin d, if j = k then x j ^ n else 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases h : k = j <;> simp [h, Ne.symm]
  · simp

/-- For every multi-index `i`, `x ↦ monomialEval d x i` is continuous on `Fin d → ℝ`. -/
theorem continuous_monomialEval (d : ℕ) (i : MultiIndex d) :
    Continuous fun x : Fin d → ℝ ↦ monomialEval d x i := by simp_rw [monomialEval_def]; fun_prop

/-- For every multi-index `i`, `x ↦ monomialEval d x i` is Borel measurable on `Fin d → ℝ`. -/
theorem measurable_monomialEval (d : ℕ) (i : MultiIndex d) :
    Measurable fun x : Fin d → ℝ ↦ monomialEval d x i := (continuous_monomialEval d i).measurable

end MultiIndexAndMonomial

/-! ### Riesz functional and moment matrices -/

section RieszAndMomentMatrix

/-- The Riesz linear functional `Λ_β : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ` associated to
`β : TruncatedSeq d m`, mapping `p` to `∑ i : TruncatedIndex d m, p.coeff i.1 * β i`. -/
noncomputable def rieszFunctional {d m : ℕ} (β : TruncatedSeq d m) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∑ i : TruncatedIndex d m, p.coeff i.1 * β i
  map_add' p q := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c p := by simp [Finset.mul_sum, mul_assoc]

/-- Definitional formula for `rieszFunctional`. -/
theorem rieszFunctional_def {d m : ℕ} (β : TruncatedSeq d m) (p : MvPolynomial (Fin d) ℝ) :
    rieszFunctional β p = ∑ i : TruncatedIndex d m, p.coeff i.1 * β i := rfl

/-- Evaluation formula for `rieszFunctional`. -/
@[simp, grind =]
theorem rieszFunctional_apply {d m : ℕ} (β : TruncatedSeq d m) (p : MvPolynomial (Fin d) ℝ) :
    rieszFunctional β p = ∑ i : TruncatedIndex d m, p.coeff i.1 * β i := rfl

/-- For `m = 2 * n`, `rieszFunctional β` equals
`Optimization.SumOfSquares.truncatedRieszMap n β`. -/
theorem rieszFunctional_two_mul_eq_truncatedRieszMap {d n : ℕ} (β : TruncatedSeq d (2 * n)) :
    rieszFunctional β = Optimization.SumOfSquares.truncatedRieszMap n β := by
  ext p; rfl

/-- Applying `rieszFunctional β` to a unit monomial `X^i` with `|i| ≤ m` recovers `β i`. -/
theorem rieszFunctional_monomial {d m : ℕ} (β : TruncatedSeq d m) (i : TruncatedIndex d m) :
    rieszFunctional β (MvPolynomial.monomial i.1 (1 : ℝ)) = β i := by
  classical
  rw [rieszFunctional_apply]
  trans ∑ j : TruncatedIndex d m, if i = j then β j else 0
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.coeff_monomial]
    by_cases h : i = j
    · subst h; simp
    · have hval : i.1 ≠ j.1 := fun heq ↦ h (Subtype.ext heq)
      simp [h, hval]
  · simp

/-- Applying `rieszFunctional β` to `c X^i` with `|i| ≤ m` yields `c * β i`. -/
theorem rieszFunctional_monomial_mul {d m : ℕ} (β : TruncatedSeq d m)
    (i : TruncatedIndex d m) (c : ℝ) :
    rieszFunctional β (MvPolynomial.monomial i.1 c) = c * β i := by
  have h : MvPolynomial.monomial i.1 c = c • MvPolynomial.monomial i.1 (1 : ℝ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, rieszFunctional_monomial, smul_eq_mul]

/-- Evaluating `rieszFunctional β` on `1` yields `β ⟨0, Nat.zero_le _⟩`. -/
theorem rieszFunctional_zero_eq {d m : ℕ} (β : TruncatedSeq d m) :
    rieszFunctional β 1 = β ⟨0, Nat.zero_le _⟩ := by
  have h1 : (1 : MvPolynomial (Fin d) ℝ) = MvPolynomial.monomial (0 : MultiIndex d) (1 : ℝ) := by
    simp
  rw [h1]
  exact rieszFunctional_monomial β ⟨0, Nat.zero_le _⟩

/-- The Riesz functional of the zero sequence vanishes identically. -/
@[simp] theorem rieszFunctional_zero_seq {d m : ℕ} :
    rieszFunctional (0 : TruncatedSeq d m) = 0 := by ext p; simp

/-- `rieszFunctional` is additive in `β`. -/
theorem rieszFunctional_add {d m : ℕ} (β₁ β₂ : TruncatedSeq d m) :
    rieszFunctional (β₁ + β₂) = rieszFunctional β₁ + rieszFunctional β₂ := by
  ext p; simp [mul_add, Finset.sum_add_distrib]

/-- `rieszFunctional` preserves negation of `β`. -/
theorem rieszFunctional_neg {d m : ℕ} (β : TruncatedSeq d m) :
    rieszFunctional (-β) = -rieszFunctional β := by ext p; simp [Finset.sum_neg_distrib]

/-- `rieszFunctional` preserves subtraction of moment sequences. -/
theorem rieszFunctional_sub {d m : ℕ} (β₁ β₂ : TruncatedSeq d m) :
    rieszFunctional (β₁ - β₂) = rieszFunctional β₁ - rieszFunctional β₂ := by
  ext p; simp [mul_sub, Finset.sum_sub_distrib]

/-- `rieszFunctional` is homogeneous in `β`. -/
theorem rieszFunctional_smul {d m : ℕ} (c : ℝ) (β : TruncatedSeq d m) :
    rieszFunctional (c • β) = c • rieszFunctional β := by
  ext p; simp [Finset.mul_sum, mul_left_comm]

/-- The truncated moment matrix `M_d(n)(β) := (β_{i + j})_{|i|, |j| ≤ n}` associated to
`β : TruncatedSeq d (2 * n)`. -/
noncomputable def momentMatrix {d n : ℕ} (β : TruncatedSeq d (2 * n)) :
    Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ :=
  Optimization.SumOfSquares.momentMatrix n (rieszFunctional β)

/-- Definitional formula for `momentMatrix`. -/
theorem momentMatrix_def {d n : ℕ} (β : TruncatedSeq d (2 * n)) :
    momentMatrix β = Optimization.SumOfSquares.momentMatrix n (rieszFunctional β) := rfl

/-- `momentMatrix β` agrees with
`Optimization.SumOfSquares.momentMatrix n (Optimization.SumOfSquares.truncatedRieszMap n β)`. -/
theorem momentMatrix_eq_truncatedRieszMap {d n : ℕ} (β : TruncatedSeq d (2 * n)) :
    momentMatrix β =
      Optimization.SumOfSquares.momentMatrix n
        (Optimization.SumOfSquares.truncatedRieszMap n β) := by
  rw [momentMatrix_def, rieszFunctional_two_mul_eq_truncatedRieszMap]

/-- Entry `(i, j)` of `momentMatrix β` equals `β ⟨i.1 + j.1, _⟩`. -/
@[simp, grind =]
theorem momentMatrix_apply {d n : ℕ} (β : TruncatedSeq d (2 * n)) (i j : TruncatedIndex d n) :
    momentMatrix β i j =
      β ⟨i.1 + j.1, by rw [map_add]; exact (Nat.add_le_add i.2 j.2).trans_eq (two_mul n).symm⟩ := by
  rw [momentMatrix_def, Optimization.SumOfSquares.momentMatrix_apply]
  exact rieszFunctional_monomial β
    ⟨i.1 + j.1, by rw [map_add]; exact (Nat.add_le_add i.2 j.2).trans_eq (two_mul n).symm⟩

/-- Every truncated moment matrix `momentMatrix β` is symmetric. -/
theorem momentMatrix_isSymm {d n : ℕ} (β : TruncatedSeq d (2 * n)) : (momentMatrix β).IsSymm :=
  Optimization.SumOfSquares.momentMatrix_isSymm n (rieszFunctional β)

/-- Every truncated moment matrix `momentMatrix β` is Hermitian (real symmetric). -/
theorem momentMatrix_isHermitian {d n : ℕ} (β : TruncatedSeq d (2 * n)) :
    (momentMatrix β).IsHermitian :=
  Optimization.SumOfSquares.momentMatrix_isHermitian n (rieszFunctional β)

/-- The `(0, 0)`-entry of `momentMatrix β` is `β ⟨0, Nat.zero_le _⟩`. -/
theorem momentMatrix_zero_zero {d n : ℕ} (β : TruncatedSeq d (2 * n)) :
    momentMatrix β ⟨0, Nat.zero_le _⟩ ⟨0, Nat.zero_le _⟩ = β ⟨0, Nat.zero_le _⟩ := by
  simp [momentMatrix_apply]

/-- The moment matrix of the zero sequence is `0`. -/
@[simp] theorem momentMatrix_zero_seq {d n : ℕ} :
    momentMatrix (0 : TruncatedSeq d (2 * n)) = 0 := by ext i j; simp

/-- `momentMatrix` is additive in `β`. -/
theorem momentMatrix_add {d n : ℕ} (β₁ β₂ : TruncatedSeq d (2 * n)) :
    momentMatrix (β₁ + β₂) = momentMatrix β₁ + momentMatrix β₂ := by ext i j; simp

/-- `momentMatrix` preserves negation of `β`. -/
theorem momentMatrix_neg {d n : ℕ} (β : TruncatedSeq d (2 * n)) :
    momentMatrix (-β) = -momentMatrix β := by ext i j; simp

/-- `momentMatrix` preserves subtraction of moment sequences. -/
theorem momentMatrix_sub {d n : ℕ} (β₁ β₂ : TruncatedSeq d (2 * n)) :
    momentMatrix (β₁ - β₂) = momentMatrix β₁ - momentMatrix β₂ := by ext i j; simp

/-- `momentMatrix` is homogeneous in `β`. -/
theorem momentMatrix_smul {d n : ℕ} (c : ℝ) (β : TruncatedSeq d (2 * n)) :
    momentMatrix (c • β) = c • momentMatrix β := by ext i j; simp

private lemma exists_add_eq_of_degree_eq {d n : ℕ} :
    ∀ k : ℕ, ∀ γ : MultiIndex d, γ.degree = k → k ≤ 2 * n →
      ∃ i j : TruncatedIndex d n, i.1 + j.1 = γ := by
  intro k
  induction k with
  | zero =>
    intro γ hγ _
    have h0 : γ = 0 := Finsupp.ext fun s ↦ by
      rw [multiIndex_degree_eq_sum, Finset.sum_eq_zero_iff] at hγ; exact hγ s (Finset.mem_univ s)
    exact ⟨⟨0, Nat.zero_le _⟩, ⟨0, Nat.zero_le _⟩, by simp [h0]⟩
  | succ m ih =>
    intro γ hγ hm
    have hsupp : γ.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
      rw [hempty, map_zero] at hγ; omega
    obtain ⟨r, hr⟩ := hsupp
    have hr_pos : 0 < γ r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
    let γ' : MultiIndex d := γ - Finsupp.single r 1
    have hsplit : γ' + Finsupp.single r 1 = γ := by
      classical
      ext s
      simp only [γ', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      by_cases hs : r = s
      · subst hs; simp; omega
      · simp [hs]
    have hdeg' : γ'.degree = m := by
      have hsum : γ'.degree + (Finsupp.single r 1).degree = m + 1 := by rw [← map_add, hsplit, hγ]
      simp only [Finsupp.degree_single] at hsum; omega
    obtain ⟨i', j', hij'⟩ := ih γ' hdeg' (by omega)
    have hsum_deg : i'.1.degree + j'.1.degree = m := by rw [← map_add, hij', hdeg']
    by_cases hilt : i'.1.degree < n
    · exact ⟨⟨i'.1 + Finsupp.single r 1, by rw [map_add, Finsupp.degree_single]; omega⟩, j',
        by rw [add_right_comm, hij', hsplit]⟩
    · have hj_lt : j'.1.degree < n := by have hle := i'.2; omega
      exact ⟨i', ⟨j'.1 + Finsupp.single r 1, by rw [map_add, Finsupp.degree_single]; omega⟩,
        by rw [← add_assoc, hij', hsplit]⟩

/-- Every multi-index `γ` of degree at most `2 * n` splits as `i.1 + j.1` for
`i, j : TruncatedIndex d n`. -/
theorem exists_add_eq_of_degree_le_two_mul {d n : ℕ} {γ : MultiIndex d} (hγ : γ.degree ≤ 2 * n) :
    ∃ i j : TruncatedIndex d n, i.1 + j.1 = γ :=
  exists_add_eq_of_degree_eq γ.degree γ rfl hγ

/-- The truncated moment matrix map `β ↦ momentMatrix β` is injective on
`TruncatedSeq d (2 * n)`. -/
theorem momentMatrix_injective {d n : ℕ} :
    Function.Injective (momentMatrix (d := d) (n := n)) := by
  intro β₁ β₂ hM
  ext γ
  obtain ⟨i, j, hij⟩ := exists_add_eq_of_degree_le_two_mul γ.2
  have hentry := congrFun (congrFun hM i) j
  simp only [momentMatrix_apply] at hentry
  have hsub :
      (⟨i.1 + j.1, by rw [map_add]; exact (Nat.add_le_add i.2 j.2).trans_eq (two_mul n).symm⟩ :
        TruncatedIndex d (2 * n)) = γ := Subtype.ext hij
  rwa [hsub] at hentry

end RieszAndMomentMatrix

/-! ### Interpolating and representing measures -/

section InterpolatingAndRepresenting

private lemma lsmul_flip_eq_mul_real :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.mul ℝ ℝ := by
  ext
  simp

private lemma integral_toSignedMeasure_of_isFinite {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    ∫ᵛ x, f x ∂<•μ.toSignedMeasure = ∫ x, f x ∂μ :=
  VectorMeasure.integral_toSignedMeasure

private lemma signedMeasure_moments_iff_jordan {d : ℕ} {ι : Type*} (idx : ι → MultiIndex d)
    (β : ι → ℝ) (μ : SignedMeasure (Fin d → ℝ)) :
    ((∀ i, μ.Integrable (fun x ↦ monomialEval d x (idx i))) ∧
      (∀ i, ∫ᵛ x, monomialEval d x (idx i) ∂[ContinuousLinearMap.mul ℝ ℝ; μ] = β i)) ↔
      (∀ i, Integrable (fun x ↦ monomialEval d x (idx i)) μ.toJordanDecomposition.posPart ∧
        Integrable (fun x ↦ monomialEval d x (idx i)) μ.toJordanDecomposition.negPart) ∧
      (∀ i, (∫ x, monomialEval d x (idx i) ∂μ.toJordanDecomposition.posPart) -
        (∫ x, monomialEval d x (idx i) ∂μ.toJordanDecomposition.negPart) = β i) := by
  have hint_iff : ∀ i, μ.Integrable (fun x ↦ monomialEval d x (idx i)) ↔
      Integrable (fun x ↦ monomialEval d x (idx i)) μ.toJordanDecomposition.posPart ∧
        Integrable (fun x ↦ monomialEval d x (idx i)) μ.toJordanDecomposition.negPart := fun i ↦ by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    exact integrable_add_measure
  exact ⟨fun ⟨hint, heq⟩ ↦ ⟨fun i ↦ (hint_iff i).mp (hint i), fun i ↦ by
      rw [← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ (hint i)]
      exact heq i⟩,
    fun ⟨hint, heq⟩ ↦ ⟨fun i ↦ (hint_iff i).mpr (hint i), fun i ↦ by
      rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ
        ((hint_iff i).mpr (hint i))]
      exact heq i⟩⟩

/-- A finite signed Borel measure `μ : SignedMeasure (Fin d → ℝ)` is an *interpolating measure*
for `β : TruncatedSeq d m` if every monomial `x ↦ x^i` (`|i| ≤ m`) is integrable against
`μ.totalVariation` and has signed integral `∫ᵛ x, x^i ∂<•μ = β i`. -/
def IsInterpolatingMeasure {d m : ℕ} (β : TruncatedSeq d m)
    (μ : SignedMeasure (Fin d → ℝ)) : Prop :=
  (∀ i : TruncatedIndex d m, Integrable (fun x ↦ monomialEval d x i.1) μ.totalVariation) ∧
    (∀ i : TruncatedIndex d m, ∫ᵛ x, monomialEval d x i.1 ∂<•μ = β i)

/-- Definitional formula for `IsInterpolatingMeasure`. -/
theorem isInterpolatingMeasure_def {d m : ℕ} (β : TruncatedSeq d m)
    (μ : SignedMeasure (Fin d → ℝ)) :
    IsInterpolatingMeasure β μ =
      ((∀ i : TruncatedIndex d m, Integrable (fun x ↦ monomialEval d x i.1) μ.totalVariation) ∧
        (∀ i : TruncatedIndex d m, ∫ᵛ x, monomialEval d x i.1 ∂<•μ = β i)) := rfl

/-- Characterization of `IsInterpolatingMeasure`. -/
@[simp, grind =] theorem isInterpolatingMeasure_iff {d m : ℕ} {β : TruncatedSeq d m}
    {μ : SignedMeasure (Fin d → ℝ)} :
    IsInterpolatingMeasure β μ ↔
      (∀ i : TruncatedIndex d m, Integrable (fun x ↦ monomialEval d x i.1) μ.totalVariation) ∧
        (∀ i : TruncatedIndex d m, ∫ᵛ x, monomialEval d x i.1 ∂<•μ = β i) := Iff.rfl

/-- Characterization of `IsInterpolatingMeasure` using `VectorMeasure.Integrable` and
`ContinuousLinearMap.mul ℝ ℝ`. -/
theorem isInterpolatingMeasure_iff_mul {d m : ℕ} {β : TruncatedSeq d m}
    {μ : SignedMeasure (Fin d → ℝ)} :
    IsInterpolatingMeasure β μ ↔
      (∀ i : TruncatedIndex d m, μ.Integrable (fun x ↦ monomialEval d x i.1)) ∧
        (∀ i : TruncatedIndex d m,
          ∫ᵛ x, monomialEval d x i.1 ∂[ContinuousLinearMap.mul ℝ ℝ; μ] = β i) := by
  simp only [isInterpolatingMeasure_iff, VectorMeasure.Integrable,
    SignedMeasure.totalVariation_eq_variation, ← lsmul_flip_eq_mul_real]

/-- Jordan-decomposition characterization of `IsInterpolatingMeasure`. -/
theorem isInterpolatingMeasure_iff_jordan {d m : ℕ} {β : TruncatedSeq d m}
    {μ : SignedMeasure (Fin d → ℝ)} :
    IsInterpolatingMeasure β μ ↔
      (∀ i : TruncatedIndex d m,
        Integrable (fun x ↦ monomialEval d x i.1) μ.toJordanDecomposition.posPart ∧
          Integrable (fun x ↦ monomialEval d x i.1) μ.toJordanDecomposition.negPart) ∧
        (∀ i : TruncatedIndex d m,
          (∫ x, monomialEval d x i.1 ∂μ.toJordanDecomposition.posPart) -
            (∫ x, monomialEval d x i.1 ∂μ.toJordanDecomposition.negPart) = β i) := by
  rw [isInterpolatingMeasure_iff_mul]; exact signedMeasure_moments_iff_jordan Subtype.val β μ

/-- The zero signed measure interpolates the zero truncated sequence. -/
theorem isInterpolatingMeasure_zero (d m : ℕ) :
    IsInterpolatingMeasure (0 : TruncatedSeq d m) 0 := by
  refine ⟨fun i ↦ ?_, fun i ↦ by simp⟩
  rw [SignedMeasure.totalVariation_zero]; exact integrable_zero_measure

/-- Sums of interpolating measures interpolate the sum of the sequences. -/
theorem IsInterpolatingMeasure.add {d m : ℕ} {β₁ β₂ : TruncatedSeq d m}
    {μ₁ μ₂ : SignedMeasure (Fin d → ℝ)}
    (h₁ : IsInterpolatingMeasure β₁ μ₁) (h₂ : IsInterpolatingMeasure β₂ μ₂) :
    IsInterpolatingMeasure (β₁ + β₂) (μ₁ + μ₂) := by
  rw [isInterpolatingMeasure_iff_mul] at h₁ h₂ ⊢
  refine ⟨fun i ↦ (h₁.1 i).add_vectorMeasure (h₂.1 i), fun i ↦ ?_⟩
  rw [VectorMeasure.integral_add_vectorMeasure (h₁.1 i) (h₂.1 i), h₁.2 i, h₂.2 i, Pi.add_apply]

/-- Negating an interpolating measure interpolates the negated sequence. -/
theorem IsInterpolatingMeasure.neg {d m : ℕ} {β : TruncatedSeq d m}
    {μ : SignedMeasure (Fin d → ℝ)} (h : IsInterpolatingMeasure β μ) :
    IsInterpolatingMeasure (-β) (-μ) := by
  rw [isInterpolatingMeasure_iff_mul] at h ⊢
  refine ⟨fun i ↦ (h.1 i).neg_vectorMeasure, fun i ↦ ?_⟩
  rw [VectorMeasure.integral_neg_vectorMeasure, h.2 i, Pi.neg_apply]

/-- Differences of interpolating measures interpolate the difference of the sequences. -/
theorem IsInterpolatingMeasure.sub {d m : ℕ} {β₁ β₂ : TruncatedSeq d m}
    {μ₁ μ₂ : SignedMeasure (Fin d → ℝ)}
    (h₁ : IsInterpolatingMeasure β₁ μ₁) (h₂ : IsInterpolatingMeasure β₂ μ₂) :
    IsInterpolatingMeasure (β₁ - β₂) (μ₁ - μ₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Scaling an interpolating measure by `c : ℝ` interpolates `c • β`. -/
theorem IsInterpolatingMeasure.smul {d m : ℕ} (c : ℝ) {β : TruncatedSeq d m}
    {μ : SignedMeasure (Fin d → ℝ)} (h : IsInterpolatingMeasure β μ) :
    IsInterpolatingMeasure (c • β) (c • μ) := by
  rw [isInterpolatingMeasure_iff_mul] at h ⊢
  refine ⟨fun i ↦ (h.1 i).smul_vectorMeasure c, fun i ↦ ?_⟩
  rw [VectorMeasure.integral_smul_vectorMeasure, h.2 i, Pi.smul_apply]

/-- A nonnegative Borel measure `μ : Measure (Fin d → ℝ)` is a *$K$-representing measure* for
`β : TruncatedSeq d m` if `μ.support ⊆ K`, every monomial `x ↦ x^i` (`|i| ≤ m`) is Bochner
integrable with respect to `μ`, and `∫ x, x^i ∂μ = β i`. -/
def IsRepresentingMeasure {d m : ℕ} (K : Set (Fin d → ℝ)) (β : TruncatedSeq d m)
    (μ : Measure (Fin d → ℝ)) : Prop :=
  μ.support ⊆ K ∧ (∀ i : TruncatedIndex d m, Integrable (fun x ↦ monomialEval d x i.1) μ) ∧
    (∀ i : TruncatedIndex d m, ∫ x, monomialEval d x i.1 ∂μ = β i)

/-- Definitional formula for `IsRepresentingMeasure`. -/
theorem isRepresentingMeasure_def {d m : ℕ} (K : Set (Fin d → ℝ)) (β : TruncatedSeq d m)
    (μ : Measure (Fin d → ℝ)) :
    IsRepresentingMeasure K β μ = (μ.support ⊆ K ∧
      (∀ i : TruncatedIndex d m, Integrable (fun x ↦ monomialEval d x i.1) μ) ∧
      (∀ i : TruncatedIndex d m, ∫ x, monomialEval d x i.1 ∂μ = β i)) := rfl

/-- Characterization of `IsRepresentingMeasure`. -/
@[simp, grind =] theorem isRepresentingMeasure_iff {d m : ℕ} {K : Set (Fin d → ℝ)}
    {β : TruncatedSeq d m} {μ : Measure (Fin d → ℝ)} :
    IsRepresentingMeasure K β μ ↔ μ.support ⊆ K ∧
      (∀ i : TruncatedIndex d m, Integrable (fun x ↦ monomialEval d x i.1) μ) ∧
      (∀ i : TruncatedIndex d m, ∫ x, monomialEval d x i.1 ∂μ = β i) := Iff.rfl

/-- Every `K`-representing measure has finite total mass. -/
theorem IsRepresentingMeasure.isFiniteMeasure {d m : ℕ} {K : Set (Fin d → ℝ)}
    {β : TruncatedSeq d m} {μ : Measure (Fin d → ℝ)}
    (h : IsRepresentingMeasure K β μ) : IsFiniteMeasure μ := by
  have h0 := h.2.1 ⟨0, Nat.zero_le _⟩; simp only [monomialEval_zero] at h0
  exact (integrable_const_iff.mp h0).resolve_left one_ne_zero

/-- Every `K`-representing measure induces an interpolating signed measure `μ.toSignedMeasure`. -/
theorem IsRepresentingMeasure.to_isInterpolatingMeasure {d m : ℕ} {K : Set (Fin d → ℝ)}
    {β : TruncatedSeq d m} {μ : Measure (Fin d → ℝ)} [IsFiniteMeasure μ]
    (h : IsRepresentingMeasure K β μ) : IsInterpolatingMeasure β μ.toSignedMeasure :=
  ⟨fun i ↦ by rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]
              exact h.2.1 i,
   fun i ↦ by rw [VectorMeasure.integral_toSignedMeasure]; exact h.2.2 i⟩

/-- Every `K`-representing measure yields an interpolating signed measure without requiring an
ambient `IsFiniteMeasure` instance. -/
theorem IsRepresentingMeasure.exists_isInterpolatingMeasure {d m : ℕ} {K : Set (Fin d → ℝ)}
    {β : TruncatedSeq d m} {μ : Measure (Fin d → ℝ)} (h : IsRepresentingMeasure K β μ) :
    ∃ ν : SignedMeasure (Fin d → ℝ),
      IsInterpolatingMeasure β ν ∧ ∀ f : (Fin d → ℝ) → ℝ, ∫ᵛ x, f x ∂<•ν = ∫ x, f x ∂μ := by
  let inst : IsFiniteMeasure μ := h.isFiniteMeasure
  exact ⟨@Measure.toSignedMeasure _ _ μ inst,
    @IsRepresentingMeasure.to_isInterpolatingMeasure _ _ _ _ μ inst h,
    fun f ↦ @integral_toSignedMeasure_of_isFinite _ _ μ inst f⟩

/-- Monotonicity of `IsRepresentingMeasure` in the support set `K`. -/
theorem IsRepresentingMeasure.mono {d m : ℕ} {K₁ K₂ : Set (Fin d → ℝ)} (hK : K₁ ⊆ K₂)
    {β : TruncatedSeq d m} {μ : Measure (Fin d → ℝ)}
    (h : IsRepresentingMeasure K₁ β μ) : IsRepresentingMeasure K₂ β μ :=
  ⟨h.1.trans hK, h.2⟩

/-- When `K ⊆ Fin d → ℝ` is closed, `μ.support ⊆ K` is equivalent to `μ Kᶜ = 0`. -/
theorem isRepresentingMeasure_iff_measure_compl_eq_zero_of_isClosed {d m : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsClosed K) {β : TruncatedSeq d m} {μ : Measure (Fin d → ℝ)} :
    IsRepresentingMeasure K β μ ↔ μ Kᶜ = 0 ∧
      (∀ i : TruncatedIndex d m, Integrable (fun x ↦ monomialEval d x i.1) μ) ∧
      (∀ i : TruncatedIndex d m, ∫ x, monomialEval d x i.1 ∂μ = β i) :=
  and_congr_left' ⟨fun hsub ↦ measure_mono_null (Set.compl_subset_compl.mpr hsub)
    Measure.measure_compl_support, fun hnull ↦ Measure.support_subset_of_isClosed hK hnull⟩

/-- Characterization of unrestricted (`Set.univ`) representing measures. -/
theorem isRepresentingMeasure_univ_iff {d m : ℕ} {β : TruncatedSeq d m}
    {μ : Measure (Fin d → ℝ)} :
    IsRepresentingMeasure Set.univ β μ ↔
      (∀ i : TruncatedIndex d m, Integrable (fun x ↦ monomialEval d x i.1) μ) ∧
        (∀ i : TruncatedIndex d m, ∫ x, monomialEval d x i.1 ∂μ = β i) := by
  simp [isRepresentingMeasure_iff]

/-- A finite signed Borel measure `μ : SignedMeasure (Fin d → ℝ)` is a *full interpolating
measure* for `β : FullSeq d` if every monomial `x ↦ x^i` is integrable against `μ.totalVariation`
and `∫ᵛ x, x^i ∂<•μ = β i` for all `i : MultiIndex d`. -/
def IsFullInterpolatingMeasure {d : ℕ} (β : FullSeq d) (μ : SignedMeasure (Fin d → ℝ)) : Prop :=
  (∀ i : MultiIndex d, Integrable (fun x ↦ monomialEval d x i) μ.totalVariation) ∧
    (∀ i : MultiIndex d, ∫ᵛ x, monomialEval d x i ∂<•μ = β i)

/-- Definitional formula for `IsFullInterpolatingMeasure`. -/
theorem isFullInterpolatingMeasure_def {d : ℕ} (β : FullSeq d) (μ : SignedMeasure (Fin d → ℝ)) :
    IsFullInterpolatingMeasure β μ =
      ((∀ i : MultiIndex d, Integrable (fun x ↦ monomialEval d x i) μ.totalVariation) ∧
        (∀ i : MultiIndex d, ∫ᵛ x, monomialEval d x i ∂<•μ = β i)) := rfl

/-- Characterization of `IsFullInterpolatingMeasure`. -/
@[simp, grind =] theorem isFullInterpolatingMeasure_iff {d : ℕ} {β : FullSeq d}
    {μ : SignedMeasure (Fin d → ℝ)} :
    IsFullInterpolatingMeasure β μ ↔
      (∀ i : MultiIndex d, Integrable (fun x ↦ monomialEval d x i) μ.totalVariation) ∧
        (∀ i : MultiIndex d, ∫ᵛ x, monomialEval d x i ∂<•μ = β i) := Iff.rfl

/-- Characterization of `IsFullInterpolatingMeasure` using `VectorMeasure.Integrable` and
`ContinuousLinearMap.mul ℝ ℝ`. -/
theorem isFullInterpolatingMeasure_iff_mul {d : ℕ} {β : FullSeq d}
    {μ : SignedMeasure (Fin d → ℝ)} :
    IsFullInterpolatingMeasure β μ ↔
      (∀ i : MultiIndex d, μ.Integrable (fun x ↦ monomialEval d x i)) ∧
        (∀ i : MultiIndex d,
          ∫ᵛ x, monomialEval d x i ∂[ContinuousLinearMap.mul ℝ ℝ; μ] = β i) := by
  simp only [isFullInterpolatingMeasure_iff, VectorMeasure.Integrable,
    SignedMeasure.totalVariation_eq_variation, ← lsmul_flip_eq_mul_real]

/-- Jordan-decomposition characterization of `IsFullInterpolatingMeasure`. -/
theorem isFullInterpolatingMeasure_iff_jordan {d : ℕ} {β : FullSeq d}
    {μ : SignedMeasure (Fin d → ℝ)} :
    IsFullInterpolatingMeasure β μ ↔
      (∀ i : MultiIndex d,
        Integrable (fun x ↦ monomialEval d x i) μ.toJordanDecomposition.posPart ∧
          Integrable (fun x ↦ monomialEval d x i) μ.toJordanDecomposition.negPart) ∧
        (∀ i : MultiIndex d,
          (∫ x, monomialEval d x i ∂μ.toJordanDecomposition.posPart) -
            (∫ x, monomialEval d x i ∂μ.toJordanDecomposition.negPart) = β i) := by
  rw [isFullInterpolatingMeasure_iff_mul]; exact signedMeasure_moments_iff_jordan id β μ

/-- Any full interpolating measure restricts to a truncated interpolating measure of degree `m`. -/
theorem IsFullInterpolatingMeasure.to_truncated {d : ℕ} {β : FullSeq d}
    {μ : SignedMeasure (Fin d → ℝ)} (h : IsFullInterpolatingMeasure β μ) (m : ℕ) :
    IsInterpolatingMeasure (fun i : TruncatedIndex d m ↦ β i.1) μ :=
  ⟨fun i ↦ h.1 i.1, fun i ↦ h.2 i.1⟩

end InterpolatingAndRepresenting

/-! ### Atomic signed measures and Jordan rearrangement -/

section AtomicMeasures

private lemma signedMeasure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → SignedMeasure α) (A : Set α) :
    (∑ k ∈ s, μ k) A = ∑ k ∈ s, μ k A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma toSignedMeasure_congr {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (h : μ₁ = μ₂) :
    μ₁.toSignedMeasure = μ₂.toSignedMeasure := by
  subst h; rfl

/-- A finitely atomic signed Borel measure `∑ k, c k • δ_{w k}` on `Fin d → ℝ` with densities
`c : ι → ℝ` and atoms `w : ι → Fin d → ℝ`. -/
noncomputable def signedAtomicMeasure {d : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (w : ι → Fin d → ℝ) : SignedMeasure (Fin d → ℝ) :=
  ∑ k : ι, c k • (Measure.dirac (w k)).toSignedMeasure

/-- Definitional formula for `signedAtomicMeasure`. -/
theorem signedAtomicMeasure_def {d : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (w : ι → Fin d → ℝ) :
    signedAtomicMeasure c w = ∑ k : ι, c k • (Measure.dirac (w k)).toSignedMeasure := rfl

/-- Evaluation of `signedAtomicMeasure c w` on a measurable set `A`. -/
theorem signedAtomicMeasure_apply_measurable {d : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (w : ι → Fin d → ℝ) {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    signedAtomicMeasure c w A = ∑ k : ι, c k * (Measure.dirac (w k) A).toReal := by
  rw [signedAtomicMeasure_def, signedMeasure_finset_sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.toSignedMeasure_apply_measurable hA, measureReal_def]

/-- Every function `f : (Fin d → ℝ) → ℝ` is integrable against
`(signedAtomicMeasure c w).totalVariation`. -/
theorem integrable_signedAtomicMeasure {d : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (w : ι → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    Integrable f (signedAtomicMeasure c w).totalVariation := by
  rw [SignedMeasure.totalVariation_eq_variation, signedAtomicMeasure_def]
  change (∑ k : ι, c k • (Measure.dirac (w k)).toSignedMeasure).Integrable f
  refine VectorMeasure.Integrable.finsetSum_vectorMeasure fun k _ ↦ ?_
  refine VectorMeasure.Integrable.smul_vectorMeasure ?_ (c k)
  rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
  exact integrable_dirac eNorm_lt_top

/-- Exact signed integral of `f : (Fin d → ℝ) → ℝ` against `signedAtomicMeasure c w`. -/
@[simp]
theorem integral_signedAtomicMeasure {d : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (w : ι → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    ∫ᵛ x, f x ∂<•signedAtomicMeasure c w = ∑ k : ι, c k * f (w k) := by
  rw [signedAtomicMeasure_def, VectorMeasure.integral_finsetSum_vectorMeasure]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_toSignedMeasure,
      integral_dirac, smul_eq_mul]
  · intro k _
    refine VectorMeasure.Integrable.smul_vectorMeasure ?_ (c k)
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact integrable_dirac eNorm_lt_top

/-- Exact integral of `f` against `signedAtomicMeasure c w` using `ContinuousLinearMap.mul ℝ ℝ`. -/
theorem integral_mul_signedAtomicMeasure {d : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (w : ι → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; signedAtomicMeasure c w] =
      ∑ k : ι, c k * f (w k) := by
  rw [← lsmul_flip_eq_mul_real]; exact integral_signedAtomicMeasure c w f

/-- Over an empty index type, `signedAtomicMeasure` is `0`. -/
theorem signedAtomicMeasure_isEmpty {d : ℕ} {ι : Type*} [Fintype ι] [IsEmpty ι]
    (c : ι → ℝ) (w : ι → Fin d → ℝ) : signedAtomicMeasure c w = 0 := by
  simp [signedAtomicMeasure_def]

/-- `signedAtomicMeasure` with zero weights is `0`. -/
theorem signedAtomicMeasure_zero_weights {d : ℕ} {ι : Type*} [Fintype ι] (w : ι → Fin d → ℝ) :
    signedAtomicMeasure (0 : ι → ℝ) w = 0 := by simp [signedAtomicMeasure_def]

/-- Negating the weights negates `signedAtomicMeasure`. -/
theorem signedAtomicMeasure_neg {d : ℕ} {ι : Type*} [Fintype ι] (c : ι → ℝ) (w : ι → Fin d → ℝ) :
    signedAtomicMeasure (-c) w = -signedAtomicMeasure c w := by
  simp [signedAtomicMeasure_def, Finset.sum_neg_distrib]

/-- Scaling the weights scales `signedAtomicMeasure`. -/
theorem signedAtomicMeasure_smul {d : ℕ} {ι : Type*} [Fintype ι]
    (a : ℝ) (c : ι → ℝ) (w : ι → Fin d → ℝ) :
    signedAtomicMeasure (a • c) w = a • signedAtomicMeasure c w := by
  simp [signedAtomicMeasure_def, Finset.smul_sum, smul_smul]

/-- Adding weight functions adds the atomic signed measures. -/
theorem signedAtomicMeasure_add {d : ℕ} {ι : Type*} [Fintype ι]
    (c₁ c₂ : ι → ℝ) (w : ι → Fin d → ℝ) :
    signedAtomicMeasure (c₁ + c₂) w = signedAtomicMeasure c₁ w + signedAtomicMeasure c₂ w := by
  simp [signedAtomicMeasure_def, add_smul, Finset.sum_add_distrib]

/-- Subtracting weight functions subtracts the atomic signed measures. -/
theorem signedAtomicMeasure_sub {d : ℕ} {ι : Type*} [Fintype ι]
    (c₁ c₂ : ι → ℝ) (w : ι → Fin d → ℝ) :
    signedAtomicMeasure (c₁ - c₂) w = signedAtomicMeasure c₁ w - signedAtomicMeasure c₂ w := by
  simp [signedAtomicMeasure_def, sub_smul, Finset.sum_sub_distrib]

/-- Concatenating two finite families of atoms and weights adds the atomic signed measures. -/
theorem signedAtomicMeasure_addCases {d p q : ℕ}
    (c₁ : Fin p → ℝ) (c₂ : Fin q → ℝ) (w₁ : Fin p → Fin d → ℝ) (w₂ : Fin q → Fin d → ℝ) :
    signedAtomicMeasure (Fin.addCases c₁ c₂) (Fin.addCases w₁ w₂) =
      signedAtomicMeasure c₁ w₁ + signedAtomicMeasure c₂ w₂ := by
  rw [signedAtomicMeasure_def, Fin.sum_univ_add, signedAtomicMeasure_def, signedAtomicMeasure_def]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Positive/negative rearrangement of `signedAtomicMeasure c w` as the difference of two finite
nonnegative Dirac combinations `(weightedDiracSum w (max c 0)).toSignedMeasure` and
`(weightedDiracSum w (max (-c) 0)).toSignedMeasure`. -/
theorem signedAtomicMeasure_eq_weightedDiracSum_sub {d : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (w : ι → Fin d → ℝ) :
    signedAtomicMeasure c w =
      (MeasureTheory.weightedDiracSum w (fun k ↦ max (c k) 0)).toSignedMeasure -
        (MeasureTheory.weightedDiracSum w (fun k ↦ max (-c k) 0)).toSignedMeasure := by
  ext A hA
  have hind : ∀ k : ι, A.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (w k) ≠ ⊤ := fun k ↦ by
    by_cases hw : w k ∈ A <;> simp [hw]
  rw [signedAtomicMeasure_apply_measurable c w hA, sub_apply,
    Measure.toSignedMeasure_apply_measurable hA, Measure.toSignedMeasure_apply_measurable hA,
    measureReal_def, measureReal_def,
    MeasureTheory.weightedDiracSum_apply w _ hA, MeasureTheory.weightedDiracSum_apply w _ hA,
    ENNReal.toReal_sum (fun k _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hind k)),
    ENNReal.toReal_sum (fun k _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hind k)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right _ _),
    ENNReal.toReal_ofReal (le_max_right _ _), ← sub_mul, max_zero_sub_max_neg_zero_eq_self,
    Measure.dirac_apply' _ hA]

/-- Integral version of `signedAtomicMeasure_eq_weightedDiracSum_sub`. -/
theorem integral_signedAtomicMeasure_eq_sub {d : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (w : ι → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    ∫ᵛ x, f x ∂<•signedAtomicMeasure c w =
      (∫ x, f x ∂MeasureTheory.weightedDiracSum w (fun k ↦ max (c k) 0)) -
        (∫ x, f x ∂MeasureTheory.weightedDiracSum w (fun k ↦ max (-c k) 0)) := by
  rw [signedAtomicMeasure_eq_weightedDiracSum_sub, lsmul_flip_eq_mul_real,
    VectorMeasure.integral_mul_toSignedMeasure_sub
      (MeasureTheory.integrable_weightedDiracSum w _ f)
      (MeasureTheory.integrable_weightedDiracSum w _ f)]

/-- Positive/negative rearrangement of `signedAtomicMeasure c w` using strictly positive index sets
`sPos` (`0 < c k`) and `sNeg` (`c k < 0`). -/
theorem signedAtomicMeasure_eq_weightedDiracFinsetSum_sub {d : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (w : ι → Fin d → ℝ) {sPos sNeg : Finset ι}
    (hsPos : ∀ k, k ∈ sPos ↔ 0 < c k) (hsNeg : ∀ k, k ∈ sNeg ↔ c k < 0) :
    signedAtomicMeasure c w =
      (MeasureTheory.weightedDiracFinsetSum sPos w c).toSignedMeasure -
        (MeasureTheory.weightedDiracFinsetSum sNeg w (fun k ↦ -c k)).toSignedMeasure := by
  have hpos_eq : MeasureTheory.weightedDiracFinsetSum sPos w c =
      MeasureTheory.weightedDiracSum w (fun k ↦ max (c k) 0) := by
    rw [MeasureTheory.weightedDiracSum_def, ← MeasureTheory.weightedDiracFinsetSum_max_zero sPos]
    exact (MeasureTheory.weightedDiracFinsetSum_eq_of_nonpos_diff (Finset.subset_univ sPos) w
      (fun k ↦ max (c k) 0) fun k _ hk ↦
        max_le (le_of_not_gt ((hsPos k).not.mp hk)) le_rfl).symm
  have hneg_eq : MeasureTheory.weightedDiracFinsetSum sNeg w (fun k ↦ -c k) =
      MeasureTheory.weightedDiracSum w (fun k ↦ max (-c k) 0) := by
    rw [MeasureTheory.weightedDiracSum_def,
      ← MeasureTheory.weightedDiracFinsetSum_max_zero sNeg w (fun k ↦ -c k)]
    exact (MeasureTheory.weightedDiracFinsetSum_eq_of_nonpos_diff (Finset.subset_univ sNeg) w
      (fun k ↦ max (-c k) 0) fun k _ hk ↦
        max_le (neg_nonpos.mpr (not_lt.mp ((hsNeg k).not.mp hk))) le_rfl).symm
  rw [signedAtomicMeasure_eq_weightedDiracSum_sub c w,
    toSignedMeasure_congr hpos_eq, toSignedMeasure_congr hneg_eq]

/-- Existence of disjoint strictly positive/negative index sets `sPos, sNeg : Finset ι` realizing
the Jordan rearrangement of `signedAtomicMeasure c w` and its integral split. -/
theorem exists_finset_signedAtomicMeasure_eq_sub {d : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (w : ι → Fin d → ℝ) :
    ∃ sPos sNeg : Finset ι,
      (∀ k ∈ sPos, 0 < c k) ∧ (∀ k ∈ sNeg, c k < 0) ∧ Disjoint sPos sNeg ∧
      signedAtomicMeasure c w =
        (MeasureTheory.weightedDiracFinsetSum sPos w c).toSignedMeasure -
          (MeasureTheory.weightedDiracFinsetSum sNeg w (fun k ↦ -c k)).toSignedMeasure ∧
      (∀ f : (Fin d → ℝ) → ℝ,
        ∫ᵛ x, f x ∂<•signedAtomicMeasure c w =
          (∫ x, f x ∂MeasureTheory.weightedDiracFinsetSum sPos w c) -
            (∫ x, f x ∂MeasureTheory.weightedDiracFinsetSum sNeg w (fun k ↦ -c k))) := by
  classical
  let sPos : Finset ι := Finset.univ.filter fun k ↦ 0 < c k
  let sNeg : Finset ι := Finset.univ.filter fun k ↦ c k < 0
  have hsPos : ∀ k, k ∈ sPos ↔ 0 < c k := fun k ↦ by simp [sPos]
  have hsNeg : ∀ k, k ∈ sNeg ↔ c k < 0 := fun k ↦ by simp [sNeg]
  have hdisj : Disjoint sPos sNeg := Finset.disjoint_left.mpr fun k h1 h2 ↦
    lt_asymm ((hsPos k).mp h1) ((hsNeg k).mp h2)
  have hmeas := signedAtomicMeasure_eq_weightedDiracFinsetSum_sub c w hsPos hsNeg
  refine ⟨sPos, sNeg, fun k hk ↦ (hsPos k).mp hk, fun k hk ↦ (hsNeg k).mp hk, hdisj, hmeas,
    fun f ↦ ?_⟩
  rw [hmeas, lsmul_flip_eq_mul_real, VectorMeasure.integral_mul_toSignedMeasure_sub
    (MeasureTheory.integrable_weightedDiracFinsetSum sPos w c f)
    (MeasureTheory.integrable_weightedDiracFinsetSum sNeg w (fun k ↦ -c k) f)]

/-- `signedAtomicMeasure c w` interpolates `β` iff `∑ k, c k * (w k)^i = β i` for all `|i| ≤ m`. -/
theorem isInterpolatingMeasure_signedAtomicMeasure_iff_eval {d m : ℕ} {ι : Type*} [Fintype ι]
    {β : TruncatedSeq d m} {c : ι → ℝ} {w : ι → Fin d → ℝ} :
    IsInterpolatingMeasure β (signedAtomicMeasure c w) ↔
      ∀ i : TruncatedIndex d m, ∑ k : ι, c k * monomialEval d (w k) i.1 = β i := by
  simp [isInterpolatingMeasure_iff, integrable_signedAtomicMeasure]

/-- A Dirac mass `Measure.dirac w` at `w ∈ K` is a `K`-representing measure for `i ↦ w^i`. -/
theorem isRepresentingMeasure_dirac {d m : ℕ} {K : Set (Fin d → ℝ)} {w : Fin d → ℝ} (hw : w ∈ K) :
    IsRepresentingMeasure K (fun i : TruncatedIndex d m ↦ monomialEval d w i.1) (Measure.dirac w) :=
  ⟨(Measure.support_subset_of_isClosed isClosed_singleton (by simp)).trans
      (Set.singleton_subset_iff.mpr hw),
    fun _ ↦ integrable_dirac eNorm_lt_top, fun i ↦ integral_dirac (fun x ↦ monomialEval d x i.1) w⟩

/-- A nonnegative weighted Dirac combination `weightedDiracSum w c` whose positively weighted
atoms lie in `K` is a `K`-representing measure for `i ↦ ∑ k, c k * (w k)^i`. -/
theorem isRepresentingMeasure_weightedDiracSum {d m : ℕ} {ι : Type*} [Fintype ι]
    {K : Set (Fin d → ℝ)} {c : ι → ℝ} {w : ι → Fin d → ℝ}
    (hc : ∀ k, 0 ≤ c k) (hw : ∀ k, 0 < c k → w k ∈ K) :
    IsRepresentingMeasure K
      (fun i : TruncatedIndex d m ↦ ∑ k : ι, c k * monomialEval d (w k) i.1)
      (MeasureTheory.weightedDiracSum w c) := by
  refine ⟨?_, fun i ↦ MeasureTheory.integrable_weightedDiracSum w c _, fun i ↦ ?_⟩
  · classical
    rw [MeasureTheory.weightedDiracSum_eq_sum]
    have hsub : ∀ s : Finset ι,
        (∑ k ∈ s, ENNReal.ofReal (c k) • Measure.dirac (w k)).support ⊆ K := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Measure.support_add]
        refine Set.union_subset ?_ ih
        by_cases hpos : 0 < c a
        · refine (Measure.support_subset_of_isClosed isClosed_singleton ?_).trans
            (Set.singleton_subset_iff.mpr (hw a hpos))
          rw [mem_ae_iff, smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]
          simp
        · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hpos), zero_smul, Measure.support_zero]
          exact Set.empty_subset _
    exact hsub Finset.univ
  · rw [MeasureTheory.integral_weightedDiracSum_of_nonneg w hc]
    rfl

end AtomicMeasures

/-! ### Quadrature and cubature rules -/

section QuadratureRule

/-- A *quadrature* (or *cubature*) rule of size `p` and precision `m` relative to a positive Borel
measure `μ₀` on `Fin d → ℝ` uses `p` distinct nodes `w : Fin p → Fin d → ℝ` and weights
`ρ : Fin p → ℝ` such that every polynomial of total degree `≤ m + 1` is `μ₀`-integrable, the rule
is exact for all polynomials of total degree `≤ m`, and it fails on at least one polynomial of
total degree `m + 1`. -/
def IsQuadratureRule {d : ℕ} (μ₀ : Measure (Fin d → ℝ)) (p m : ℕ)
    (w : Fin p → Fin d → ℝ) (ρ : Fin p → ℝ) : Prop :=
  Function.Injective w ∧
    (∀ f : MvPolynomial (Fin d) ℝ, f.totalDegree ≤ m + 1 →
      Integrable (fun x ↦ MvPolynomial.eval x f) μ₀) ∧
    (∀ f : MvPolynomial (Fin d) ℝ, f.totalDegree ≤ m →
      ∫ x, MvPolynomial.eval x f ∂μ₀ = ∑ j : Fin p, ρ j * MvPolynomial.eval (w j) f) ∧
    (∃ f : MvPolynomial (Fin d) ℝ, f.totalDegree = m + 1 ∧
      ∫ x, MvPolynomial.eval x f ∂μ₀ ≠ ∑ j : Fin p, ρ j * MvPolynomial.eval (w j) f)

/-- Definitional formula for `IsQuadratureRule`. -/
theorem isQuadratureRule_def {d : ℕ} (μ₀ : Measure (Fin d → ℝ)) (p m : ℕ)
    (w : Fin p → Fin d → ℝ) (ρ : Fin p → ℝ) :
    IsQuadratureRule μ₀ p m w ρ =
      (Function.Injective w ∧
        (∀ f : MvPolynomial (Fin d) ℝ, f.totalDegree ≤ m + 1 →
          Integrable (fun x ↦ MvPolynomial.eval x f) μ₀) ∧
        (∀ f : MvPolynomial (Fin d) ℝ, f.totalDegree ≤ m →
          ∫ x, MvPolynomial.eval x f ∂μ₀ = ∑ j : Fin p, ρ j * MvPolynomial.eval (w j) f) ∧
        (∃ f : MvPolynomial (Fin d) ℝ, f.totalDegree = m + 1 ∧
          ∫ x, MvPolynomial.eval x f ∂μ₀ ≠ ∑ j : Fin p, ρ j * MvPolynomial.eval (w j) f)) := rfl

/-- Characterization of `IsQuadratureRule`. -/
@[simp, grind =]
theorem isQuadratureRule_iff {d : ℕ} {μ₀ : Measure (Fin d → ℝ)} {p m : ℕ}
    {w : Fin p → Fin d → ℝ} {ρ : Fin p → ℝ} :
    IsQuadratureRule μ₀ p m w ρ ↔
      Function.Injective w ∧
        (∀ f : MvPolynomial (Fin d) ℝ, f.totalDegree ≤ m + 1 →
          Integrable (fun x ↦ MvPolynomial.eval x f) μ₀) ∧
        (∀ f : MvPolynomial (Fin d) ℝ, f.totalDegree ≤ m →
          ∫ x, MvPolynomial.eval x f ∂μ₀ = ∑ j : Fin p, ρ j * MvPolynomial.eval (w j) f) ∧
        (∃ f : MvPolynomial (Fin d) ℝ, f.totalDegree = m + 1 ∧
          ∫ x, MvPolynomial.eval x f ∂μ₀ ≠ ∑ j : Fin p, ρ j * MvPolynomial.eval (w j) f) :=
  Iff.rfl

/-- Any reference measure `μ₀` admitting a quadrature rule is finite. -/
theorem IsQuadratureRule.isFiniteMeasure {d p m : ℕ} {μ₀ : Measure (Fin d → ℝ)}
    {w : Fin p → Fin d → ℝ} {ρ : Fin p → ℝ} (h : IsQuadratureRule μ₀ p m w ρ) :
    IsFiniteMeasure μ₀ := by
  have h1 : Integrable (fun x ↦ MvPolynomial.eval x (1 : MvPolynomial (Fin d) ℝ)) μ₀ :=
    h.2.1 1 (by simp)
  simp only [map_one] at h1
  exact (integrable_const_iff.mp h1).resolve_left one_ne_zero

end QuadratureRule

/-! ### Polynomial–vector correspondence, column relations, varieties, and consistency -/

section PolynomialCorrespondence

/-- Coefficient vector `p̂ : TruncatedIndex d n → ℝ` of `p` truncated to degree at most `n`. -/
noncomputable def polyToVec {d : ℕ} (n : ℕ) (p : MvPolynomial (Fin d) ℝ) :
    TruncatedIndex d n → ℝ :=
  fun i ↦ p.coeff i.1

/-- Definitional formula for `polyToVec`. -/
theorem polyToVec_def {d : ℕ} (n : ℕ) (p : MvPolynomial (Fin d) ℝ) :
    polyToVec n p = fun i ↦ p.coeff i.1 := rfl

/-- Component formula for `polyToVec`. -/
@[simp, grind =]
theorem polyToVec_apply {d : ℕ} (n : ℕ) (p : MvPolynomial (Fin d) ℝ) (i : TruncatedIndex d n) :
    polyToVec n p i = p.coeff i.1 := rfl

/-- `polyToVec n 0 = 0`. -/
@[simp] theorem polyToVec_zero {d : ℕ} (n : ℕ) :
    polyToVec n (0 : MvPolynomial (Fin d) ℝ) = 0 := by ext i; simp

/-- `polyToVec` is additive. -/
theorem polyToVec_add {d : ℕ} (n : ℕ) (p q : MvPolynomial (Fin d) ℝ) :
    polyToVec n (p + q) = polyToVec n p + polyToVec n q := by ext i; simp

/-- `polyToVec` preserves negation. -/
theorem polyToVec_neg {d : ℕ} (n : ℕ) (p : MvPolynomial (Fin d) ℝ) :
    polyToVec n (-p) = -polyToVec n p := by ext i; simp

/-- `polyToVec` preserves subtraction. -/
theorem polyToVec_sub {d : ℕ} (n : ℕ) (p q : MvPolynomial (Fin d) ℝ) :
    polyToVec n (p - q) = polyToVec n p - polyToVec n q := by ext i; simp

/-- `polyToVec` is homogeneous under real scaling. -/
theorem polyToVec_smul {d : ℕ} (n : ℕ) (c : ℝ) (p : MvPolynomial (Fin d) ℝ) :
    polyToVec n (c • p) = c • polyToVec n p := by ext i; simp

/-- Reconstructs `∑_{|i| ≤ n} v_i X^i` from a coefficient vector `v : TruncatedIndex d n → ℝ`. -/
noncomputable def vecToPoly {d n : ℕ} (v : TruncatedIndex d n → ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ i : TruncatedIndex d n, MvPolynomial.monomial i.1 (v i)

/-- Definitional formula for `vecToPoly`. -/
theorem vecToPoly_def {d n : ℕ} (v : TruncatedIndex d n → ℝ) :
    vecToPoly v = ∑ i : TruncatedIndex d n, MvPolynomial.monomial i.1 (v i) := rfl

/-- Coefficient of `vecToPoly v` at `i : TruncatedIndex d n`. -/
@[simp, grind =]
theorem coeff_vecToPoly {d n : ℕ} (v : TruncatedIndex d n → ℝ) (i : TruncatedIndex d n) :
    (vecToPoly v).coeff i.1 = v i := by
  classical
  rw [vecToPoly_def, MvPolynomial.coeff_sum]
  trans ∑ j : TruncatedIndex d n, if i = j then v j else 0
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.coeff_monomial]
    by_cases h : i = j
    · subst h; simp
    · have hval : j.1 ≠ i.1 := fun heq ↦ h (Subtype.ext heq.symm)
      simp [h, hval]
  · simp

/-- Coefficients of `vecToPoly v` vanish at multi-indices of degree exceeding `n`. -/
theorem coeff_vecToPoly_eq_zero_of_lt {d n : ℕ} (v : TruncatedIndex d n → ℝ)
    {α : MultiIndex d} (hα : n < α.degree) : (vecToPoly v).coeff α = 0 := by
  classical
  rw [vecToPoly_def, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [MvPolynomial.coeff_monomial]
  have hne : j.1 ≠ α := fun heq ↦ by have hj := j.2; rw [heq] at hj; omega
  simp [hne]

/-- `vecToPoly 0 = 0`. -/
@[simp] theorem vecToPoly_zero {d n : ℕ} :
    vecToPoly (0 : TruncatedIndex d n → ℝ) = 0 := by simp [vecToPoly_def]

/-- `vecToPoly` is additive. -/
theorem vecToPoly_add {d n : ℕ} (v₁ v₂ : TruncatedIndex d n → ℝ) :
    vecToPoly (v₁ + v₂) = vecToPoly v₁ + vecToPoly v₂ := by
  simp [vecToPoly_def, map_add, Finset.sum_add_distrib]

/-- `vecToPoly` preserves negation. -/
theorem vecToPoly_neg {d n : ℕ} (v : TruncatedIndex d n → ℝ) :
    vecToPoly (-v) = -vecToPoly v := by simp [vecToPoly_def, map_neg, Finset.sum_neg_distrib]

/-- `vecToPoly` preserves subtraction. -/
theorem vecToPoly_sub {d n : ℕ} (v₁ v₂ : TruncatedIndex d n → ℝ) :
    vecToPoly (v₁ - v₂) = vecToPoly v₁ - vecToPoly v₂ := by
  simp [vecToPoly_def, map_sub, Finset.sum_sub_distrib]

/-- `vecToPoly` is homogeneous under real scaling. -/
theorem vecToPoly_smul {d n : ℕ} (c : ℝ) (v : TruncatedIndex d n → ℝ) :
    vecToPoly (c • v) = c • vecToPoly v := by
  simp only [vecToPoly_def, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [MvPolynomial.smul_monomial, smul_eq_mul]

/-- Every polynomial `vecToPoly v` has total degree at most `n`. -/
theorem vecToPoly_totalDegree_le {d n : ℕ} (v : TruncatedIndex d n → ℝ) :
    (vecToPoly v).totalDegree ≤ n := by
  rw [vecToPoly_def]
  refine Finset.sup_le fun s hs ↦ ?_
  classical
  have hmem : s ∈ (Finset.univ : Finset (TruncatedIndex d n)).image Subtype.val := by
    by_contra hnot
    have hcoeff : (∑ i : TruncatedIndex d n, MvPolynomial.monomial i.1 (v i)).coeff s = 0 := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [MvPolynomial.coeff_monomial]
      have hne : i.1 ≠ s := fun heq ↦ hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
      simp [hne]
    exact MvPolynomial.mem_support_iff.mp hs hcoeff
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hmem
  exact i.2

/-- Left inverse: `polyToVec n (vecToPoly v) = v`. -/
theorem polyToVec_vecToPoly {d n : ℕ} (v : TruncatedIndex d n → ℝ) :
    polyToVec n (vecToPoly v) = v := by ext i; simp

/-- Right inverse on polynomials of degree at most `n`. -/
theorem vecToPoly_polyToVec_of_totalDegree_le {d n : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.totalDegree ≤ n) : vecToPoly (polyToVec n p) = p := by
  ext α
  by_cases hdeg : α.degree ≤ n
  · exact coeff_vecToPoly (polyToVec n p) ⟨α, hdeg⟩
  · have hlt : n < α.degree := Nat.lt_of_not_ge hdeg
    rw [coeff_vecToPoly_eq_zero_of_lt _ hlt,
      MvPolynomial.coeff_eq_zero_of_totalDegree_lt (hp.trans_lt hlt)]

/-- Evaluation of `vecToPoly v` at `x` equals `∑ i, v i * monomialEval d x i.1`. -/
theorem eval_vecToPoly {d n : ℕ} (v : TruncatedIndex d n → ℝ) (x : Fin d → ℝ) :
    MvPolynomial.eval x (vecToPoly v) = ∑ i : TruncatedIndex d n, v i * monomialEval d x i.1 := by
  rw [vecToPoly_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm : MvPolynomial.monomial i.1 (v i) =
      MvPolynomial.C (v i) * MvPolynomial.monomial i.1 (1 : ℝ) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hm, map_mul, MvPolynomial.eval_C, monomialEval_eq_eval_monomial]

/-- Polynomial `p` of degree `≤ m` evaluates at `x` to `∑ i, p.coeff i.1 * monomialEval d x i.1`. -/
theorem eval_eq_sum_monomialEval_of_totalDegree_le {d m : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.totalDegree ≤ m) (x : Fin d → ℝ) :
    MvPolynomial.eval x p = ∑ i : TruncatedIndex d m, p.coeff i.1 * monomialEval d x i.1 := by
  conv_lhs => rw [← vecToPoly_polyToVec_of_totalDegree_le hp]
  rw [eval_vecToPoly]; rfl

/-- Every polynomial `p` of total degree `≤ m` is `μ`-integrable when degree-`≤ m` monomials
are `μ`-integrable. -/
theorem integrable_eval_of_totalDegree_le {d m : ℕ} {μ : Measure (Fin d → ℝ)}
    (hmono : ∀ i : TruncatedIndex d m, Integrable (fun x ↦ monomialEval d x i.1) μ)
    {p : MvPolynomial (Fin d) ℝ} (hp : p.totalDegree ≤ m) :
    Integrable (fun x ↦ MvPolynomial.eval x p) μ := by
  have heq : (fun x ↦ MvPolynomial.eval x p) =
      fun x ↦ ∑ i : TruncatedIndex d m, p.coeff i.1 * monomialEval d x i.1 :=
    funext (eval_eq_sum_monomialEval_of_totalDegree_le hp)
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hmono i).const_mul _

/-- Bochner integral of `p` with `p.totalDegree ≤ m` expands as a linear combination of
monomial integrals when all monomials of degree `≤ m` are integrable. -/
theorem integral_eval_eq_sum_of_totalDegree_le {d m : ℕ} {μ : Measure (Fin d → ℝ)}
    (hmono : ∀ i : TruncatedIndex d m, Integrable (fun x ↦ monomialEval d x i.1) μ)
    {p : MvPolynomial (Fin d) ℝ} (hp : p.totalDegree ≤ m) :
    ∫ x, MvPolynomial.eval x p ∂μ =
      ∑ i : TruncatedIndex d m, p.coeff i.1 * ∫ x, monomialEval d x i.1 ∂μ := by
  have heq : (fun x ↦ MvPolynomial.eval x p) =
      fun x ↦ ∑ i : TruncatedIndex d m, p.coeff i.1 * monomialEval d x i.1 :=
    funext (eval_eq_sum_monomialEval_of_totalDegree_le hp)
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦ (hmono i).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

/-- Under `IsInterpolatingMeasure β μ`, any polynomial `p` of total degree `≤ m` is
`μ`-integrable and satisfies `rieszFunctional β p = ∫ᵛ x, MvPolynomial.eval x p ∂<•μ`. -/
theorem rieszFunctional_eq_integral_of_isInterpolatingMeasure {d m : ℕ}
    {β : TruncatedSeq d m} {μ : SignedMeasure (Fin d → ℝ)} (h : IsInterpolatingMeasure β μ)
    {p : MvPolynomial (Fin d) ℝ} (hp : p.totalDegree ≤ m) :
    μ.Integrable (fun x ↦ MvPolynomial.eval x p) ∧
      rieszFunctional β p = ∫ᵛ x, MvPolynomial.eval x p ∂<•μ := by
  have heq : (fun x ↦ MvPolynomial.eval x p) =
      fun x ↦ ∑ i : TruncatedIndex d m, p.coeff i.1 * monomialEval d x i.1 :=
    funext (eval_eq_sum_monomialEval_of_totalDegree_le hp)
  have hint : ∀ i : TruncatedIndex d m,
      μ.Integrable (fun x ↦ p.coeff i.1 * monomialEval d x i.1) := fun i ↦ by
    have hvi : μ.Integrable (fun x ↦ monomialEval d x i.1) := by
      rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
      exact h.1 i
    exact hvi.smul (p.coeff i.1)
  have hp_int : μ.Integrable (fun x ↦ MvPolynomial.eval x p) := by
    rw [heq]; exact VectorMeasure.Integrable.fun_finsetSum Finset.univ fun i _ ↦ hint i
  refine ⟨hp_int, ?_⟩
  rw [heq, VectorMeasure.integral_finsetSum Finset.univ (fun i _ ↦ hint i), rieszFunctional_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change p.coeff i.1 * β i = ∫ᵛ x, p.coeff i.1 • monomialEval d x i.1 ∂<•μ
  rw [VectorMeasure.integral_fun_smul, smul_eq_mul, h.2 i]

/-- Exactness on polynomials of degree at most `m` in `IsQuadratureRule` is equivalent to moment
matching on `TruncatedIndex d m`. -/
theorem isQuadratureRule_exact_iff_moments {d p m : ℕ} {μ₀ : Measure (Fin d → ℝ)}
    {w : Fin p → Fin d → ℝ} {ρ : Fin p → ℝ}
    (hmono : ∀ i : TruncatedIndex d m, Integrable (fun x ↦ monomialEval d x i.1) μ₀) :
    (∀ f : MvPolynomial (Fin d) ℝ, f.totalDegree ≤ m →
      ∫ x, MvPolynomial.eval x f ∂μ₀ = ∑ j : Fin p, ρ j * MvPolynomial.eval (w j) f) ↔
      (∀ i : TruncatedIndex d m,
        ∫ x, monomialEval d x i.1 ∂μ₀ = ∑ j : Fin p, ρ j * monomialEval d (w j) i.1) := by
  constructor
  · intro hex i
    have hdeg : (MvPolynomial.monomial i.1 (1 : ℝ)).totalDegree ≤ m :=
      (MvPolynomial.totalDegree_monomial_le i.1 1).trans i.2
    have hfi := hex (MvPolynomial.monomial i.1 1) hdeg
    simp_rw [← monomialEval_eq_eval_monomial] at hfi
    exact hfi
  · intro hm f hf
    rw [integral_eval_eq_sum_of_totalDegree_le hmono hf]
    simp_rw [hm, eval_eq_sum_monomialEval_of_totalDegree_le hf, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Under monomial integrability against `μ₀`, exactness on degree-`≤ m` polynomials is equivalent
to `signedAtomicMeasure ρ w` interpolating the moments of `μ₀`. -/
theorem isQuadratureRule_exact_iff_signedAtomicMeasure {d p m : ℕ} {μ₀ : Measure (Fin d → ℝ)}
    {w : Fin p → Fin d → ℝ} {ρ : Fin p → ℝ}
    (hmono : ∀ i : TruncatedIndex d m, Integrable (fun x ↦ monomialEval d x i.1) μ₀) :
    (∀ f : MvPolynomial (Fin d) ℝ, f.totalDegree ≤ m →
      ∫ x, MvPolynomial.eval x f ∂μ₀ = ∑ j : Fin p, ρ j * MvPolynomial.eval (w j) f) ↔
      IsInterpolatingMeasure
        (fun i : TruncatedIndex d m ↦ ∫ x, monomialEval d x i.1 ∂μ₀)
        (signedAtomicMeasure ρ w) := by
  rw [isQuadratureRule_exact_iff_moments hmono, isInterpolatingMeasure_signedAtomicMeasure_iff_eval]
  exact forall_congr' fun _ ↦ eq_comm

/-- `rieszFunctional β p` equals `dotProduct (polyToVec m p) β`. -/
theorem rieszFunctional_eq_dotProduct {d m : ℕ} (β : TruncatedSeq d m)
    (p : MvPolynomial (Fin d) ℝ) :
    rieszFunctional β p = dotProduct (polyToVec m p) β := rfl

/-- Applying `rieszFunctional β` to `vecToPoly v` equals `dotProduct v β`. -/
theorem rieszFunctional_vecToPoly {d m : ℕ} (β : TruncatedSeq d m)
    (v : TruncatedIndex d m → ℝ) :
    rieszFunctional β (vecToPoly v) = dotProduct v β := by
  rw [rieszFunctional_eq_dotProduct, polyToVec_vecToPoly]

/-- Quadratic pairing of `momentMatrix β` with polynomial coefficient vectors: for
`p.totalDegree ≤ n` and `q.totalDegree ≤ n`,
`dotProduct (polyToVec n q) ((momentMatrix β).mulVec (polyToVec n p))` equals
`rieszFunctional β (p * q)`. -/
theorem dotProduct_polyToVec_momentMatrix_mulVec {d n : ℕ} (β : TruncatedSeq d (2 * n))
    {p q : MvPolynomial (Fin d) ℝ} (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ n) :
    dotProduct (polyToVec n q) ((momentMatrix β).mulVec (polyToVec n p)) =
      rieszFunctional β (p * q) := by
  have hprod : p * q =
      ∑ i : TruncatedIndex d n, ∑ j : TruncatedIndex d n,
        MvPolynomial.monomial (i.1 + j.1) (p.coeff i.1 * q.coeff j.1) := by
    conv_lhs => rw [← vecToPoly_polyToVec_of_totalDegree_le hp,
      ← vecToPoly_polyToVec_of_totalDegree_le hq]
    simp only [vecToPoly_def, polyToVec_apply, Finset.sum_mul, Finset.mul_sum,
      MvPolynomial.monomial_mul_monomial]
    exact Finset.sum_comm
  rw [hprod, map_sum]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, momentMatrix_apply, polyToVec_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdeg : (i.1 + j.1).degree ≤ 2 * n := by
    rw [map_add]; exact (Nat.add_le_add i.2 j.2).trans_eq (two_mul n).symm
  rw [rieszFunctional_monomial_mul β ⟨i.1 + j.1, hdeg⟩]
  have hidx :
      (⟨j.1 + i.1, by rw [map_add]; exact (Nat.add_le_add j.2 i.2).trans_eq (two_mul n).symm⟩ :
        TruncatedIndex d (2 * n)) = ⟨i.1 + j.1, hdeg⟩ := Subtype.ext (add_comm j.1 i.1)
  rw [hidx]
  ring

end PolynomialCorrespondence

/-! ### Column relations, algebraic variety, and V-consistency -/

section VarietyAndConsistency

private lemma continuous_mvPolynomial_eval {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Continuous fun x : Fin d → ℝ ↦ MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    have hadd : (fun x : Fin d → ℝ ↦ MvPolynomial.eval x (p + q)) =
        (fun x ↦ MvPolynomial.eval x p) + (fun x ↦ MvPolynomial.eval x q) := by ext x; simp
    rw [hadd]; exact hp.add hq
  | mul_X p k hp =>
    have hmul : (fun x : Fin d → ℝ ↦ MvPolynomial.eval x (p * MvPolynomial.X k)) =
        (fun x ↦ MvPolynomial.eval x p) * (fun x ↦ x k) := by ext x; simp
    rw [hmul]; exact hp.mul (continuous_apply k)

/-- A polynomial `p` of degree at most `n` is a column relation `p(X) = 0` of `M` when
`M.mulVec (polyToVec n p) = 0`. -/
def colRelPoly {d n : ℕ} (M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ)
    (p : MvPolynomial (Fin d) ℝ) : Prop := p.totalDegree ≤ n ∧ M.mulVec (polyToVec n p) = 0

/-- Definitional formula for `colRelPoly`. -/
theorem colRelPoly_def {d n : ℕ} (M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ)
    (p : MvPolynomial (Fin d) ℝ) :
    colRelPoly M p = (p.totalDegree ≤ n ∧ M.mulVec (polyToVec n p) = 0) := rfl

/-- Characterization of `colRelPoly`. -/
@[simp, grind =] theorem colRelPoly_iff {d n : ℕ}
    {M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ} {p : MvPolynomial (Fin d) ℝ} :
    colRelPoly M p ↔ p.totalDegree ≤ n ∧ M.mulVec (polyToVec n p) = 0 := Iff.rfl

/-- `vecToPoly v` satisfies `colRelPoly M` iff `v ∈ LinearMap.ker M.mulVecLin`. -/
theorem colRelPoly_vecToPoly_iff {d n : ℕ}
    {M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ} {v : TruncatedIndex d n → ℝ} :
    colRelPoly M (vecToPoly v) ↔ v ∈ LinearMap.ker M.mulVecLin := by
  rw [colRelPoly_iff, polyToVec_vecToPoly, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact and_iff_right (vecToPoly_totalDegree_le v)

/-- The algebraic variety `𝒱_M` associated to `M`: the common zero locus of all column-relation
polynomials of degree at most `n`. -/
def momentVariety {d n : ℕ} (M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ) :
    Set (Fin d → ℝ) :=
  {x | ∀ p : MvPolynomial (Fin d) ℝ,
    p.totalDegree ≤ n → M.mulVec (polyToVec n p) = 0 → MvPolynomial.eval x p = 0}

/-- Definitional formula for `momentVariety`. -/
theorem momentVariety_def {d n : ℕ} (M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ) :
    momentVariety M = {x | ∀ p : MvPolynomial (Fin d) ℝ,
      p.totalDegree ≤ n → M.mulVec (polyToVec n p) = 0 → MvPolynomial.eval x p = 0} := rfl

/-- Membership characterization for `momentVariety`. -/
@[simp, grind =] theorem mem_momentVariety_iff {d n : ℕ}
    {M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ} {x : Fin d → ℝ} :
    x ∈ momentVariety M ↔ ∀ p : MvPolynomial (Fin d) ℝ,
      p.totalDegree ≤ n → M.mulVec (polyToVec n p) = 0 → MvPolynomial.eval x p = 0 := Iff.rfl

/-- Membership in `momentVariety M` in terms of `colRelPoly M`. -/
theorem mem_momentVariety_iff_colRelPoly {d n : ℕ}
    {M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ} {x : Fin d → ℝ} :
    x ∈ momentVariety M ↔
      ∀ p : MvPolynomial (Fin d) ℝ, colRelPoly M p → MvPolynomial.eval x p = 0 :=
  ⟨fun hx p hp ↦ hx p hp.1 hp.2, fun hx p hp1 hp2 ↦ hx p ⟨hp1, hp2⟩⟩

/-- Membership in `momentVariety M` in terms of `LinearMap.ker M.mulVecLin`. -/
theorem mem_momentVariety_iff_ker {d n : ℕ}
    {M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ} {x : Fin d → ℝ} :
    x ∈ momentVariety M ↔
      ∀ v ∈ LinearMap.ker M.mulVecLin, MvPolynomial.eval x (vecToPoly v) = 0 :=
  ⟨fun hx v hv ↦ hx (vecToPoly v) (vecToPoly_totalDegree_le v)
      (by simpa only [polyToVec_vecToPoly, LinearMap.mem_ker, Matrix.mulVecLin_apply] using hv),
    fun hx p hp hMp ↦ by
      rw [← vecToPoly_polyToVec_of_totalDegree_le hp]
      exact hx (polyToVec n p)
        (by simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hMp)⟩

/-- Every `momentVariety M` is a closed subset of `Fin d → ℝ`. -/
theorem isClosed_momentVariety {d n : ℕ} (M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ) :
    IsClosed (momentVariety M) := by
  have heq : momentVariety M =
      ⋂ p : {p : MvPolynomial (Fin d) ℝ // colRelPoly M p},
        {x : Fin d → ℝ | MvPolynomial.eval x p.1 = 0} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall, colRelPoly_iff]
    exact ⟨fun h p ⟨h1, h2⟩ ↦ h p h1 h2, fun h p h1 h2 ↦ h p ⟨h1, h2⟩⟩
  rw [heq]
  exact isClosed_iInter fun p ↦ isClosed_eq (continuous_mvPolynomial_eval p.1) continuous_const

/-- The algebraic variety `𝒱_β := 𝒱_{M_d(n)(β)}` of a truncated sequence `β`. -/
noncomputable abbrev seqVariety {d n : ℕ} (β : TruncatedSeq d (2 * n)) : Set (Fin d → ℝ) :=
  momentVariety (momentMatrix β)

/-- A linear functional `L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ` is *$V$-consistent* (at order `2 * n`)
for `V : Set (Fin d → ℝ)` if `L p = 0` for every polynomial `p` of degree `≤ 2 * n` vanishing on
`V`. -/
def IsVConsistent {d : ℕ} (n : ℕ) (V : Set (Fin d → ℝ))
    (L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ) : Prop :=
  ∀ p : MvPolynomial (Fin d) ℝ,
    p.totalDegree ≤ 2 * n → (∀ x ∈ V, MvPolynomial.eval x p = 0) → L p = 0

/-- Definitional formula for `IsVConsistent`. -/
theorem isVConsistent_def {d : ℕ} (n : ℕ) (V : Set (Fin d → ℝ))
    (L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ) :
    IsVConsistent n V L = (∀ p : MvPolynomial (Fin d) ℝ,
      p.totalDegree ≤ 2 * n → (∀ x ∈ V, MvPolynomial.eval x p = 0) → L p = 0) := rfl

/-- Characterization of `IsVConsistent`. -/
@[simp, grind =] theorem isVConsistent_iff {d : ℕ} {n : ℕ} {V : Set (Fin d → ℝ)}
    {L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ} :
    IsVConsistent n V L ↔ ∀ p : MvPolynomial (Fin d) ℝ,
      p.totalDegree ≤ 2 * n → (∀ x ∈ V, MvPolynomial.eval x p = 0) → L p = 0 := Iff.rfl

/-- `V`-consistency is monotone under enlarging `V`. -/
theorem IsVConsistent.mono {d n : ℕ} {V₁ V₂ : Set (Fin d → ℝ)} (hV : V₁ ⊆ V₂)
    {L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ} (hL : IsVConsistent n V₁ L) : IsVConsistent n V₂ L :=
  fun p hp hzero ↦ hL p hp fun x hx ↦ hzero x (hV hx)

/-- A truncated sequence `β : TruncatedSeq d (2 * n)` is *$V$-consistent* if `rieszFunctional β`
is `V`-consistent at order `2 * n`. -/
def IsSeqVConsistent {d n : ℕ} (V : Set (Fin d → ℝ)) (β : TruncatedSeq d (2 * n)) : Prop :=
  IsVConsistent n V (rieszFunctional β)

/-- Definitional formula for `IsSeqVConsistent`. -/
theorem isSeqVConsistent_def {d n : ℕ} (V : Set (Fin d → ℝ)) (β : TruncatedSeq d (2 * n)) :
    IsSeqVConsistent V β = IsVConsistent n V (rieszFunctional β) := rfl

/-- Characterization of `IsSeqVConsistent`. -/
@[simp, grind =] theorem isSeqVConsistent_iff {d n : ℕ} {V : Set (Fin d → ℝ)}
    {β : TruncatedSeq d (2 * n)} :
    IsSeqVConsistent V β ↔ IsVConsistent n V (rieszFunctional β) := Iff.rfl

/-- `V`-consistency of a truncated sequence is monotone under enlarging `V`. -/
theorem IsSeqVConsistent.mono {d n : ℕ} {V₁ V₂ : Set (Fin d → ℝ)} (hV : V₁ ⊆ V₂)
    {β : TruncatedSeq d (2 * n)} (hβ : IsSeqVConsistent V₁ β) : IsSeqVConsistent V₂ β :=
  IsVConsistent.mono hV hβ

end VarietyAndConsistency

/-! ### Point vectors, rank-one matrices, and atomic moment-matrix decomposition -/

section PointEvalAndDecomposition

/-- The monomial evaluation vector `v(w)` of degree at most `n` at `w : Fin d → ℝ`. -/
noncomputable def pointVec {d : ℕ} (n : ℕ) (w : Fin d → ℝ) : TruncatedIndex d n → ℝ :=
  Optimization.SumOfSquares.monomialVec n w

/-- Definitional formula for `pointVec`. -/
theorem pointVec_def {d : ℕ} (n : ℕ) (w : Fin d → ℝ) :
    pointVec n w = Optimization.SumOfSquares.monomialVec n w := rfl

/-- Component formula `pointVec n w i = monomialEval d w i.1`. -/
@[simp, grind =]
theorem pointVec_apply {d : ℕ} (n : ℕ) (w : Fin d → ℝ) (i : TruncatedIndex d n) :
    pointVec n w i = monomialEval d w i.1 := rfl

/-- Dot product of `v` with `pointVec n x` equals evaluation of `vecToPoly v` at `x`. -/
theorem dotProduct_vecToPoly {d n : ℕ} (v : TruncatedIndex d n → ℝ) (x : Fin d → ℝ) :
    dotProduct v (pointVec n x) = MvPolynomial.eval x (vecToPoly v) := by
  rw [eval_vecToPoly]; rfl

/-- Dot product of `polyToVec n p` with `pointVec n x` equals `MvPolynomial.eval x p` when
`p.totalDegree ≤ n`. -/
theorem dotProduct_polyToVec_pointVec_of_totalDegree_le {d n : ℕ}
    {p : MvPolynomial (Fin d) ℝ} (hp : p.totalDegree ≤ n) (x : Fin d → ℝ) :
    dotProduct (polyToVec n p) (pointVec n x) = MvPolynomial.eval x p := by
  rw [dotProduct_vecToPoly, vecToPoly_polyToVec_of_totalDegree_le hp]

/-- Membership in `momentVariety M` is equivalent to `pointVec n x` being orthogonal to
`LinearMap.ker M.mulVecLin`. -/
theorem mem_momentVariety_iff_dotProduct_pointVec {d n : ℕ}
    {M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ} {x : Fin d → ℝ} :
    x ∈ momentVariety M ↔ ∀ v ∈ LinearMap.ker M.mulVecLin, dotProduct v (pointVec n x) = 0 := by
  simp_rw [mem_momentVariety_iff_ker, dotProduct_vecToPoly]

/-- The rank-one point-evaluation moment matrix `P(w) = v(w) v(w)ᵀ` generated by `δ_w`. -/
noncomputable def pointEvalMatrixMat {d : ℕ} (n : ℕ) (w : Fin d → ℝ) :
    Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ :=
  Optimization.SumOfSquares.pointEvalMatrix n w

/-- Definitional formula for `pointEvalMatrixMat`. -/
theorem pointEvalMatrixMat_def {d : ℕ} (n : ℕ) (w : Fin d → ℝ) :
    pointEvalMatrixMat n w = Optimization.SumOfSquares.pointEvalMatrix n w := rfl

/-- Entry `(i, j)` of `pointEvalMatrixMat n w` equals `monomialEval d w (i.1 + j.1)`. -/
@[simp, grind =]
theorem pointEvalMatrixMat_apply {d : ℕ} (n : ℕ) (w : Fin d → ℝ) (i j : TruncatedIndex d n) :
    pointEvalMatrixMat n w i j = monomialEval d w (i.1 + j.1) := by
  rw [pointEvalMatrixMat_def, Optimization.SumOfSquares.pointEvalMatrix_apply,
    monomialEval_eq_eval_monomial]

/-- `pointEvalMatrixMat n w` equals `Matrix.vecMulVec (pointVec n w) (pointVec n w)`. -/
theorem pointEvalMatrixMat_eq_vecMulVec {d : ℕ} (n : ℕ) (w : Fin d → ℝ) :
    pointEvalMatrixMat n w = Matrix.vecMulVec (pointVec n w) (pointVec n w) :=
  Optimization.SumOfSquares.pointEvalMatrix_eq_vecMulVec n w

/-- Every `pointEvalMatrixMat n w` is symmetric. -/
theorem pointEvalMatrixMat_isSymm {d : ℕ} (n : ℕ) (w : Fin d → ℝ) :
    (pointEvalMatrixMat n w).IsSymm := by ext i j; simp [add_comm j.1 i.1]

/-- Every `pointEvalMatrixMat n w` is Hermitian (real symmetric). -/
theorem pointEvalMatrixMat_isHermitian {d : ℕ} (n : ℕ) (w : Fin d → ℝ) :
    (pointEvalMatrixMat n w).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (pointEvalMatrixMat_isSymm n w)

/-- Every `pointEvalMatrixMat n w` is positive semidefinite. -/
theorem posSemidef_pointEvalMatrixMat {d : ℕ} (n : ℕ) (w : Fin d → ℝ) :
    (pointEvalMatrixMat n w).PosSemidef := Optimization.SumOfSquares.posSemidef_pointEvalMatrix n w

/-- Every `pointEvalMatrixMat n w` has rank `1`. -/
theorem rank_pointEvalMatrixMat {d : ℕ} (n : ℕ) (w : Fin d → ℝ) :
    (pointEvalMatrixMat n w).rank = 1 := Optimization.SumOfSquares.rank_pointEvalMatrix n w

/-- Every `pointEvalMatrixMat n w` is nonzero. -/
theorem pointEvalMatrixMat_ne_zero {d : ℕ} (n : ℕ) (w : Fin d → ℝ) :
    pointEvalMatrixMat n w ≠ 0 := Optimization.SumOfSquares.pointEvalMatrix_ne_zero n w

/-- The `(0, 0)`-entry of `pointEvalMatrixMat n w` equals `1`. -/
theorem pointEvalMatrixMat_zero_zero {d : ℕ} (n : ℕ) (w : Fin d → ℝ) :
    pointEvalMatrixMat n w ⟨0, Nat.zero_le _⟩ ⟨0, Nat.zero_le _⟩ = 1 :=
  Optimization.SumOfSquares.pointEvalMatrix_zero_zero n w

/-- `pointEvalMatrixMat n w` is the moment matrix of `i ↦ monomialEval d w i.1`. -/
theorem pointEvalMatrixMat_eq_momentMatrix {d : ℕ} (n : ℕ) (w : Fin d → ℝ) :
    pointEvalMatrixMat n w =
      momentMatrix (fun i : TruncatedIndex d (2 * n) ↦ monomialEval d w i.1) := by ext i j; simp

/-- Moment matrix of `signedAtomicMeasure c w` is `∑ k, c k • pointEvalMatrixMat n (w k)`. -/
theorem momentMatrix_signedAtomicMeasure {d n : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (w : ι → Fin d → ℝ) :
    momentMatrix (fun i : TruncatedIndex d (2 * n) ↦ ∑ k : ι, c k * monomialEval d (w k) i.1) =
      ∑ k : ι, c k • pointEvalMatrixMat n (w k) := by ext i j; simp [Matrix.sum_apply]

/-- Forward atomic decomposition: if `signedAtomicMeasure c w` interpolates `β`, then
`momentMatrix β = ∑ k, c k • pointEvalMatrixMat n (w k)`. -/
theorem momentMatrix_eq_sum_pointEvalMatrixMat_of_isInterpolatingMeasure {d n : ℕ}
    {ι : Type*} [Fintype ι] {β : TruncatedSeq d (2 * n)} {c : ι → ℝ} {w : ι → Fin d → ℝ}
    (h : IsInterpolatingMeasure β (signedAtomicMeasure c w)) :
    momentMatrix β = ∑ k : ι, c k • pointEvalMatrixMat n (w k) := by
  have hβ : β = fun i : TruncatedIndex d (2 * n) ↦ ∑ k : ι, c k * monomialEval d (w k) i.1 := by
    ext i; exact ((isInterpolatingMeasure_signedAtomicMeasure_iff_eval.mp h) i).symm
  rw [hβ, momentMatrix_signedAtomicMeasure]

/-- Converse atomic decomposition: if `momentMatrix β = ∑ k, c k • pointEvalMatrixMat n (w k)`,
then `signedAtomicMeasure c w` interpolates `β`. -/
theorem isInterpolatingMeasure_signedAtomicMeasure_of_momentMatrix_eq {d n : ℕ}
    {ι : Type*} [Fintype ι] {β : TruncatedSeq d (2 * n)} {c : ι → ℝ} {w : ι → Fin d → ℝ}
    (h : momentMatrix β = ∑ k : ι, c k • pointEvalMatrixMat n (w k)) :
    IsInterpolatingMeasure β (signedAtomicMeasure c w) := by
  have hβ : β = fun i : TruncatedIndex d (2 * n) ↦ ∑ k : ι, c k * monomialEval d (w k) i.1 :=
    momentMatrix_injective (h.trans (momentMatrix_signedAtomicMeasure c w).symm)
  rw [isInterpolatingMeasure_signedAtomicMeasure_iff_eval]
  intro i; exact (congrFun hβ i).symm

/-- Equivalence between `IsInterpolatingMeasure β (signedAtomicMeasure c w)` and
`momentMatrix β = ∑ k, c k • pointEvalMatrixMat n (w k)`. -/
theorem isInterpolatingMeasure_signedAtomicMeasure_iff {d n : ℕ}
    {ι : Type*} [Fintype ι] {β : TruncatedSeq d (2 * n)} {c : ι → ℝ} {w : ι → Fin d → ℝ} :
    IsInterpolatingMeasure β (signedAtomicMeasure c w) ↔
      momentMatrix β = ∑ k : ι, c k • pointEvalMatrixMat n (w k) :=
  ⟨momentMatrix_eq_sum_pointEvalMatrixMat_of_isInterpolatingMeasure,
    isInterpolatingMeasure_signedAtomicMeasure_of_momentMatrix_eq⟩

/-- Any linear combination `∑ k, c k • pointEvalMatrixMat n (w k)` is the moment matrix of an
explicit truncated sequence `β` interpolated by `signedAtomicMeasure c w`. -/
theorem exists_seq_momentMatrix_eq_and_isInterpolatingMeasure_signedAtomicMeasure {d n : ℕ}
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (w : ι → Fin d → ℝ) :
    ∃ β : TruncatedSeq d (2 * n),
      momentMatrix β = ∑ k : ι, c k • pointEvalMatrixMat n (w k) ∧
        IsInterpolatingMeasure β (signedAtomicMeasure c w) :=
  ⟨fun i ↦ ∑ k : ι, c k * monomialEval d (w k) i.1, momentMatrix_signedAtomicMeasure c w,
    isInterpolatingMeasure_signedAtomicMeasure_iff_eval.mpr fun _ ↦ rfl⟩

end PointEvalAndDecomposition

/-! ### Sanity witness for quadrature rules -/

section Witnesses

/-- Non-vacuity witness for `IsQuadratureRule`: the 1-node rule at `0` with weight `2` for
`μ₀ = δ_{-1} + δ_1` on `ℝ¹` has size `1` and precision `1`. -/
theorem isQuadratureRule_two_point_witness :
    IsQuadratureRule (Measure.dirac (![(-1 : ℝ)]) + Measure.dirac (![(1 : ℝ)]))
      1 1 (fun _ _ ↦ (0 : ℝ)) (fun _ ↦ (2 : ℝ)) := by
  have hint_mono : ∀ i : TruncatedIndex 1 2, Integrable (fun x ↦ monomialEval 1 x i.1)
      (Measure.dirac (![(-1 : ℝ)]) + Measure.dirac (![(1 : ℝ)])) := fun _ ↦
    integrable_add_measure.mpr ⟨integrable_dirac eNorm_lt_top, integrable_dirac eNorm_lt_top⟩
  refine ⟨fun i j _ ↦ Subsingleton.elim i j,
    fun f hf ↦ integrable_eval_of_totalDegree_le hint_mono hf, ?_, ?_⟩
  · refine (isQuadratureRule_exact_iff_moments (m := 1)
      (fun i ↦ hint_mono ⟨i.1, Nat.le_succ_of_le i.2⟩)).mpr fun i ↦ ?_
    rw [integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
      integral_dirac, integral_dirac]
    simp only [monomialEval_apply, Fin.prod_univ_one, Fin.sum_univ_one]
    have hdeg : i.1 0 ≤ 1 := by
      have hi := i.2; rw [multiIndex_degree_eq_sum, Fin.sum_univ_one] at hi; exact hi
    interval_cases (i.1 0) <;> norm_num
  · refine ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ 2,
      by simp [MvPolynomial.totalDegree_X_pow], ?_⟩
    rw [integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
      integral_dirac, integral_dirac, Fin.sum_univ_one]
    simp

end Witnesses

end Papers.arxiv_2012_07258
