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

public import Papers.arxiv_2012_07258.Definitions

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Concrete Moment-Problem Examples, Quadrature, and Perturbations

This module formalizes every concrete numerical and parametric example in Hayoung Choi and
Seonguk Yoo, *Any multi-index sequence has an interpolating measure* (`arXiv:2012.07258`),
including the Fibonacci sequence, Gaussian quadrature for $n = 2$ on $[-1, 1]$, the explicit
$6 \times 6$ rank-one matrix $P(\mathbf{w})$ for $d = n = 2$, the non-variety atomic
counterexample and parametric 2-atomic decomposition in `\eqref{e-m1}`, and the
non-positive-semidefinite perturbation example (`\label{example:perturbation}`).

## Main declarations

- **Fibonacci sequence**: `fibonacciTruncSeq`, `fibonacci_momentMatrix_not_posSemidef`,
  `fibonacci_no_representingMeasure`, `fibonacci_has_signed_interpolating`.
- **Gaussian quadrature ($n = 2$ on $[-1, 1]$)**: `μGauss`, `μGauss_def`, `gaussNodes2`,
  `gaussWeights2`, `gaussQuad2_isQuadratureRule`, `idx12Equiv`, `gaussSeq`, `gaussHankel`,
  `gaussHankel_eq_reindex_momentMatrix`, `gaussHankel_rank_eq_two_iff`, `gaussHankel_colRel`,
  `gaussVandermonde42`, `gaussVandermonde_mulVec_weights`, `gaussVandermonde_unique`.
- **Explicit rank-one matrix $P(\mathbf{w})$ ($d = n = 2$)**: `idx22Equiv`,
  `explicitPointEvalMat22`, `pointEvalMatrixMat_fin2_deg2_entries`.
- **Singular 3x3 example (`\eqref{e-m1}`)**: `idx21Equiv`, `ex35Seq`,
  `ex35_momentMatrix_entries`, `ex35_momentMatrix_rank`, `ex35_colRel`, `ex35_seqVariety_iff`,
  `ex35PaperMeasure`, `ex35CorrectedMeasure`, `ex35PaperMeasure_not_interpolating`,
  `integral_ex35PaperMeasure_eq`, `momentMatrix_ex35_add_pointEval`,
  `ex35CorrectedMeasure_isInterpolating`, `ex35CorrectedMeasure_atom_not_in_variety`,
  `ex35ParamWeights`, `ex35ParamAtoms`, `ex35Param_isInterpolating`,
  `ex35ParamAtoms_mem_seqVariety`, `ex35_rank_sub_eq_one_iff_mul`, `ex35_rank_sub_eq_one_iff`.
- **Perturbation away from the PSD cone (`\label{example:perturbation}`)**: `idx24`,
  `ex36UnpertSeq`, `ex36UnpertSeq_entries`, `ex36Unpert_isRepresentingMeasure`, `ex36PertSeq`,
  `ex36PertMat`, `ex36Pert_momentMatrix_entries`, `ex36Pert_momentMatrix_not_posSemidef`,
  `ex36Pert_no_representingMeasure`, `ex36Pert_isInterpolatingMeasure`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1, lines 224–235: `fibonacciTruncSeq`, `fibonacci_momentMatrix_not_posSemidef`,
  `fibonacci_no_representingMeasure`, `fibonacci_has_signed_interpolating`.
- Section 1, lines 265–326: `μGauss`, `gaussNodes2`, `gaussWeights2`,
  `gaussQuad2_isQuadratureRule`, `gaussSeq`, `gaussHankel`, `gaussHankel_eq_reindex_momentMatrix`,
  `gaussHankel_rank_eq_two_iff`, `gaussHankel_colRel`, `gaussVandermonde_mulVec_weights`,
  `gaussVandermonde_unique`.
- Section 2.2, lines 425–438: `explicitPointEvalMat22`, `pointEvalMatrixMat_fin2_deg2_entries`.
- Section 3, lines 524–565 (`\eqref{e-m1}`): `ex35Seq`, `ex35_momentMatrix_entries`,
  `ex35_momentMatrix_rank`, `ex35_colRel`, `ex35_seqVariety_iff`, `ex35PaperMeasure`,
  `ex35CorrectedMeasure`, `ex35PaperMeasure_not_interpolating`, `integral_ex35PaperMeasure_eq`,
  `momentMatrix_ex35_add_pointEval`, `ex35CorrectedMeasure_isInterpolating`,
  `ex35CorrectedMeasure_atom_not_in_variety`, `ex35ParamWeights`, `ex35ParamAtoms`,
  `ex35Param_isInterpolating`, `ex35ParamAtoms_mem_seqVariety`,
  `ex35_rank_sub_eq_one_iff_mul`, `ex35_rank_sub_eq_one_iff`.
- Section 3, lines 571–608 (`\label{example:perturbation}`): `ex36UnpertSeq`,
  `ex36UnpertSeq_entries`, `ex36Unpert_isRepresentingMeasure`, `ex36PertSeq`, `ex36PertMat`,
  `ex36Pert_momentMatrix_entries`, `ex36Pert_momentMatrix_not_posSemidef`,
  `ex36Pert_no_representingMeasure`, `ex36Pert_isInterpolatingMeasure`.

## Formalization notes

* Section 3, discussion following `\eqref{e-m1}` (`main.tex`,
  line 532): the atomic measure $\nu = \delta_{(-2,1)} + \delta_{(-2,-2)} - \delta_{(1,1)} -
  \delta_{(10,1)}$ does not interpolate $\beta^{(2)}$; its moments equal those of $\beta^{(2)}$
  plus $\mathbf{w}^{\mathbf{i}}$ at $\mathbf{w} = (1, 1)$ (in particular, its total mass is
  $0 \neq -1$; see `ex35PaperMeasure_not_interpolating`, `integral_ex35PaperMeasure_eq`, and
  `momentMatrix_ex35_add_pointEval`). Changing the coefficient of $\delta_{(1,1)}$ from $-1$ to
  $-2$ gives `ex35CorrectedMeasure`, which interpolates $\beta^{(2)}$
  (`ex35CorrectedMeasure_isInterpolating`) and still places atoms outside $\mathcal{V}_{\beta}$
  (`ex35CorrectedMeasure_atom_not_in_variety`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Papers.arxiv_2012_07258

/-! ### Shared helpers: representing-measure positivity and index equivalences -/

section Helpers

private lemma posSemidef_momentMatrix_of_isRepresentingMeasure {d n : ℕ}
    {K : Set (Fin d → ℝ)} {β : TruncatedSeq d (2 * n)} {μ : Measure (Fin d → ℝ)}
    (h : IsRepresentingMeasure K β μ) : (momentMatrix β).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (momentMatrix_isHermitian β) fun c ↦ ?_
  rw [star_trivial]
  let p := vecToPoly c
  have hp : p.totalDegree ≤ n := vecToPoly_totalDegree_le c
  have hp2 : (p * p).totalDegree ≤ 2 * n := (MvPolynomial.totalDegree_mul p p).trans (by omega)
  have hquad : dotProduct c ((momentMatrix β).mulVec c) = rieszFunctional β (p * p) := by
    calc dotProduct c ((momentMatrix β).mulVec c)
        = dotProduct (polyToVec n p) ((momentMatrix β).mulVec (polyToVec n p)) := by
            rw [polyToVec_vecToPoly c]
      _ = rieszFunctional β (p * p) := dotProduct_polyToVec_momentMatrix_mulVec β hp hp
  rw [hquad, rieszFunctional_apply]
  simp_rw [fun i ↦ (h.2.2 i).symm]
  rw [← integral_eval_eq_sum_of_totalDegree_le h.2.1 hp2]
  exact integral_nonneg fun x ↦ by rw [map_mul, ← sq]; exact sq_nonneg _

/-- Degree-ordered equivalence between `TruncatedIndex 1 2` and `Fin 3`. -/
noncomputable def idx12Equiv : TruncatedIndex 1 2 ≃ Fin 3 where
  toFun i := ⟨i.1 0, by
    have hi := i.2
    rw [multiIndex_degree_eq_sum, Fin.sum_univ_one] at hi
    omega⟩
  invFun k := ⟨Finsupp.single 0 k.1, by simp; omega⟩
  left_inv i := Subtype.ext <| Finsupp.ext fun r ↦ by fin_cases r; simp
  right_inv k := Fin.ext (by simp)

/-- Degree-lexicographic equivalence between `TruncatedIndex 2 1` and `Fin 3`. -/
noncomputable def idx21Equiv : TruncatedIndex 2 1 ≃ Fin 3 where
  toFun i := match i.1 0, i.1 1 with | 0, 0 => 0 | 1, 0 => 1 | _, _ => 2
  invFun k :=
    match k with
    | 0 => ⟨0, by simp⟩
    | 1 => ⟨Finsupp.single 0 1, by simp⟩
    | 2 => ⟨Finsupp.single 1 1, by simp⟩
  left_inv i := by
    have hi := i.2
    rw [multiIndex_degree_eq_sum, Fin.sum_univ_two] at hi
    have h0le : i.1 0 ≤ 1 := by omega
    have h1le : i.1 1 ≤ 1 := by omega
    interval_cases h0 : i.1 0 <;> interval_cases h1 : i.1 1 <;>
      first | omega | (exact Subtype.ext <| Finsupp.ext fun r ↦ by fin_cases r <;> simp [h0, h1])
  right_inv k := by fin_cases k <;> simp

/-- Degree-lexicographic equivalence between `TruncatedIndex 2 2` and `Fin 6`. -/
noncomputable def idx22Equiv : TruncatedIndex 2 2 ≃ Fin 6 where
  toFun i :=
    match i.1 0, i.1 1 with
    | 0, 0 => 0 | 1, 0 => 1 | 0, 1 => 2 | 2, 0 => 3 | 1, 1 => 4 | _, _ => 5
  invFun k :=
    match k with
    | 0 => ⟨0, by simp⟩
    | 1 => ⟨Finsupp.single 0 1, by simp⟩
    | 2 => ⟨Finsupp.single 1 1, by simp⟩
    | 3 => ⟨Finsupp.single 0 2, by simp⟩
    | 4 => ⟨Finsupp.single 0 1 + Finsupp.single 1 1, by rw [map_add]; simp⟩
    | 5 => ⟨Finsupp.single 1 2, by simp⟩
  left_inv i := by
    have hi := i.2
    rw [multiIndex_degree_eq_sum, Fin.sum_univ_two] at hi
    have h0le : i.1 0 ≤ 2 := by omega
    have h1le : i.1 1 ≤ 2 := by omega
    interval_cases h0 : i.1 0 <;> interval_cases h1 : i.1 1 <;>
      first | omega | (exact Subtype.ext <| Finsupp.ext fun r ↦ by fin_cases r <;> simp [h0, h1])
  right_inv k := by fin_cases k <;> simp

private lemma fin_two_deg_cases {m : ℕ} (hm : m ≤ 2) (i : TruncatedIndex 2 m) :
    (i.1 0 = 0 ∧ i.1 1 = 0) ∨ (i.1 0 = 1 ∧ i.1 1 = 0) ∨ (i.1 0 = 0 ∧ i.1 1 = 1) ∨
      (i.1 0 = 2 ∧ i.1 1 = 0) ∨ (i.1 0 = 1 ∧ i.1 1 = 1) ∨ (i.1 0 = 0 ∧ i.1 1 = 2) := by
  have hi := i.2
  rw [multiIndex_degree_eq_sum, Fin.sum_univ_two] at hi
  omega

private lemma continuous_eval_mvPoly {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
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

private lemma rank_le_two_of_mul_row_two_eq_zero {E M : Matrix (Fin 3) (Fin 3) ℝ}
    (hE : E.det ≠ 0) (hrow : ∀ j : Fin 3, (E * M) 2 j = 0) : M.rank ≤ 2 := by
  have hsupp : Function.support (E * M).row ⊆ ({0, 1} : Finset (Fin 3)) := by
    intro i hi
    fin_cases i
    · simp
    · simp
    · exfalso; apply hi; ext j; exact hrow j
  have hr_le := Matrix.rank_le_card_of_support_subset (E * M) {0, 1} hsupp
  rw [Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hE] at hr_le
  exact hr_le.trans (by decide)

end Helpers

/-! ### 1. Fibonacci moment sequence -/

section Fibonacci

/-- The first six Fibonacci numbers arranged as a 2-dimensional degree-2 truncated moment
sequence: $\beta_{00} = 1, \beta_{10} = 1, \beta_{01} = 2, \beta_{20} = 3, \beta_{11} = 5,
\beta_{02} = 8$. -/
def fibonacciTruncSeq : TruncatedSeq 2 2 := fun i ↦
  match i.1 0, i.1 1 with
  | 0, 0 => 1 | 1, 0 => 1 | 0, 1 => 2 | 2, 0 => 3 | 1, 1 => 5 | 0, 2 => 8 | _, _ => 0

/-- Definitional formula for `fibonacciTruncSeq`. -/
theorem fibonacciTruncSeq_def (i : TruncatedIndex 2 2) :
    fibonacciTruncSeq i =
      match i.1 0, i.1 1 with
      | 0, 0 => 1 | 1, 0 => 1 | 0, 1 => 2 | 2, 0 => 3 | 1, 1 => 5 | 0, 2 => 8 | _, _ => 0 := rfl

/-- The six named entries of `fibonacciTruncSeq`. -/
theorem fibonacciTruncSeq_entries :
    fibonacciTruncSeq (idx22Equiv.symm 0) = 1 ∧ fibonacciTruncSeq (idx22Equiv.symm 1) = 1 ∧
    fibonacciTruncSeq (idx22Equiv.symm 2) = 2 ∧ fibonacciTruncSeq (idx22Equiv.symm 3) = 3 ∧
    fibonacciTruncSeq (idx22Equiv.symm 4) = 5 ∧ fibonacciTruncSeq (idx22Equiv.symm 5) = 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [fibonacciTruncSeq, idx22Equiv]

/-- The moment matrix $M_2(1)$ of `fibonacciTruncSeq` is not positive semidefinite, witnessed by
the quadratic form value $-3 < 0$ at $(-1, -4, 3)$. -/
theorem fibonacci_momentMatrix_not_posSemidef :
    ¬ (momentMatrix (n := 1) fibonacciTruncSeq).PosSemidef := by
  intro hpsd
  let c : TruncatedIndex 2 1 → ℝ := (fun k : Fin 3 ↦ (![-1, -4, 3] : Fin 3 → ℝ) k) ∘ idx21Equiv
  have hnonneg := hpsd.dotProduct_mulVec_nonneg c
  rw [star_trivial] at hnonneg
  have hval : dotProduct c ((momentMatrix (n := 1) fibonacciTruncSeq).mulVec c) = -3 := by
    simp only [dotProduct, Matrix.mulVec]
    rw [Fintype.sum_equiv idx21Equiv _ (fun k ↦ c (idx21Equiv.symm k) *
      ∑ j : TruncatedIndex 2 1,
        momentMatrix (n := 1) fibonacciTruncSeq (idx21Equiv.symm k) j * c j) fun i ↦ by simp]
    have hrow : ∀ k : Fin 3,
        (∑ j : TruncatedIndex 2 1,
          momentMatrix (n := 1) fibonacciTruncSeq (idx21Equiv.symm k) j * c j) =
        ∑ m : Fin 3,
          momentMatrix (n := 1) fibonacciTruncSeq (idx21Equiv.symm k) (idx21Equiv.symm m) *
            c (idx21Equiv.symm m) := fun k ↦
      Fintype.sum_equiv idx21Equiv _ _ fun j ↦ by simp
    simp_rw [hrow, Fin.sum_univ_three]
    simp [c, idx21Equiv, fibonacciTruncSeq, momentMatrix_apply]
    norm_num
  linarith

/-- Consequently, `fibonacciTruncSeq` has no nonnegative Borel representing measure on any
subset `K ⊆ Fin 2 → ℝ`. -/
theorem fibonacci_no_representingMeasure (K : Set (Fin 2 → ℝ)) :
    ¬ ∃ μ : Measure (Fin 2 → ℝ), IsRepresentingMeasure K fibonacciTruncSeq μ := by
  rintro ⟨μ, hμ⟩
  exact fibonacci_momentMatrix_not_posSemidef
    (posSemidef_momentMatrix_of_isRepresentingMeasure (n := 1) hμ)

/-- Explicit 3-atomic signed interpolating measure
$\delta_{(1/2, 1)} + \frac{1}{7}\delta_{(9/2, 7)} - \frac{1}{7}\delta_{(1, 0)}$ for
`fibonacciTruncSeq`. -/
theorem fibonacci_has_signed_interpolating :
    IsInterpolatingMeasure fibonacciTruncSeq
      (signedAtomicMeasure ![1, 1 / 7, -1 / 7] ![ ![1 / 2, 1], ![9 / 2, 7], ![1, 0] ]) := by
  rw [isInterpolatingMeasure_signedAtomicMeasure_iff_eval]
  intro i
  rw [Fin.sum_univ_three]
  simp only [monomialEval_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases fin_two_deg_cases le_rfl i with
    ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp [fibonacciTruncSeq, h0, h1] <;> norm_num

end Fibonacci

/-! ### 2. Gaussian quadrature (`n = 2` on `[-1, 1]`) and Hankel moment-matrix derivation -/

section GaussianQuadrature

/-- Lebesgue measure restricted to $[-1, 1]$ and pushed forward along $t \mapsto (t)$ to
`Fin 1 → ℝ`. -/
noncomputable def μGauss : Measure (Fin 1 → ℝ) :=
  Measure.map (fun t : ℝ ↦ fun _ : Fin 1 ↦ t)
    (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))

/-- Definitional formula for `μGauss`. -/
theorem μGauss_def :
    μGauss = Measure.map (fun t : ℝ ↦ fun _ : Fin 1 ↦ t)
      (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)) := rfl

private lemma integrable_of_continuous_μGauss {f : (Fin 1 → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f μGauss := by
  have hphi : Continuous (fun t : ℝ ↦ fun _ : Fin 1 ↦ t) := continuous_pi fun _ ↦ continuous_id
  rw [μGauss_def, integrable_map_measure hf.aestronglyMeasurable hphi.measurable.aemeasurable]
  exact (hf.comp hphi).integrableOn_Icc

private lemma integral_μGauss_eq_intervalIntegral {f : (Fin 1 → ℝ) → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂μGauss = ∫ t in (-1 : ℝ)..1, f (fun _ ↦ t) := by
  have hphi : Continuous (fun t : ℝ ↦ fun _ : Fin 1 ↦ t) := continuous_pi fun _ ↦ continuous_id
  rw [μGauss_def, integral_map hphi.measurable.aemeasurable hf.aestronglyMeasurable]
  change ∫ t in Set.Icc (-1 : ℝ) 1, f (fun _ ↦ t) = ∫ t in (-1 : ℝ)..1, f (fun _ ↦ t)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma integral_monomialEval_μGauss (k : ℕ) :
    ∫ x, monomialEval 1 x (Finsupp.single 0 k) ∂μGauss =
      ((1 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ (k + 1)) / (k + 1) := by
  rw [integral_μGauss_eq_intervalIntegral (continuous_monomialEval 1 _)]
  have heq : (fun t : ℝ ↦ monomialEval 1 (fun _ : Fin 1 ↦ t) (Finsupp.single 0 k)) =
      fun t : ℝ ↦ t ^ k := by ext t; simp [monomialEval_apply]
  rw [heq]
  exact integral_pow k

/-- The two 2-point Gauss–Legendre nodes $t_0 = -1/\sqrt{3}$ and $t_1 = 1/\sqrt{3}$ in `ℝ¹`. -/
noncomputable def gaussNodes2 : Fin 2 → Fin 1 → ℝ :=
  ![ ![-(1 / Real.sqrt 3)], ![1 / Real.sqrt 3] ]

/-- The two 2-point Gauss–Legendre weights $\rho_0 = \rho_1 = 1$. -/
noncomputable def gaussWeights2 : Fin 2 → ℝ := ![1, 1]

/-- Definitional formula for `gaussNodes2`. -/
theorem gaussNodes2_def : gaussNodes2 = ![ ![-(1 / Real.sqrt 3)], ![1 / Real.sqrt 3] ] := rfl

/-- Definitional formula for `gaussWeights2`. -/
theorem gaussWeights2_def : gaussWeights2 = ![1, 1] := rfl

/-- The 2-point Gauss–Legendre rule on $[-1, 1]$ is a quadrature rule of size $2$ and
precision $3$. -/
theorem gaussQuad2_isQuadratureRule :
    IsQuadratureRule μGauss 2 3 gaussNodes2 gaussWeights2 := by
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hint_mono : ∀ m : ℕ, ∀ i : TruncatedIndex 1 m,
      Integrable (fun x ↦ monomialEval 1 x i.1) μGauss := fun _ i ↦
    integrable_of_continuous_μGauss (continuous_monomialEval 1 i.1)
  have hmom : ∀ i : MultiIndex 1,
      ∫ x, monomialEval 1 x i ∂μGauss =
        ((1 : ℝ) ^ (i 0 + 1) - (-1 : ℝ) ^ (i 0 + 1)) / (i 0 + 1) := fun i ↦ by
    have hi_eq : i = Finsupp.single 0 (i 0) := Finsupp.ext fun r ↦ by fin_cases r; simp
    conv_lhs => rw [hi_eq]
    exact integral_monomialEval_μGauss (i 0)
  refine ⟨?_, fun f _ ↦ integrable_of_continuous_μGauss (continuous_eval_mvPoly f), ?_, ?_⟩
  · intro j k hjk
    have hpos : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
    fin_cases j <;> fin_cases k
    · rfl
    · have h0 := congrFun hjk 0; change -(1 / Real.sqrt 3) = 1 / Real.sqrt 3 at h0; linarith
    · have h0 := congrFun hjk 0; change 1 / Real.sqrt 3 = -(1 / Real.sqrt 3) at h0; linarith
    · rfl
  · refine (isQuadratureRule_exact_iff_moments (m := 3) (hint_mono 3)).mpr fun i ↦ ?_
    rw [hmom i.1, Fin.sum_univ_two]
    simp only [gaussWeights2, gaussNodes2, monomialEval_apply, Fin.prod_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdeg : i.1 0 ≤ 3 := by
      have hi := i.2; rw [multiIndex_degree_eq_sum, Fin.sum_univ_one] at hi; exact hi
    interval_cases h0 : i.1 0
    · norm_num
    · norm_num
    · have hpow2 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hsq3]
      have hnegpow2 : (-(1 / Real.sqrt 3)) ^ 2 = (1 / Real.sqrt 3) ^ 2 := by ring
      rw [hnegpow2, hpow2]; norm_num
    · norm_num; ring
  · refine ⟨(MvPolynomial.X (0 : Fin 1)) ^ 4, by simp [MvPolynomial.totalDegree_X_pow], ?_⟩
    have hev : (fun x : Fin 1 → ℝ ↦ MvPolynomial.eval x ((MvPolynomial.X 0) ^ 4)) =
        fun x ↦ monomialEval 1 x (Finsupp.single 0 4) := by ext x; simp [monomialEval_apply]
    rw [hev, integral_monomialEval_μGauss 4, Fin.sum_univ_two]
    simp only [gaussWeights2, gaussNodes2, map_pow, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpow4 : (1 / Real.sqrt 3) ^ 4 = 1 / 9 := by
      calc (1 / Real.sqrt 3) ^ 4 = (1 / Real.sqrt 3 ^ 2) ^ 2 := by ring
        _ = (1 / 3) ^ 2 := by rw [hsq3]
        _ = 1 / 9 := by norm_num
    have hnegpow4 : (-(1 / Real.sqrt 3)) ^ 4 = (1 / Real.sqrt 3) ^ 4 := by ring
    rw [hnegpow4, hpow4]
    norm_num

/-- Univariate degree-4 moment sequence `(2, 0, 2/3, 0, α)` parameterized by `α : ℝ`. -/
noncomputable def gaussSeq (α : ℝ) : TruncatedSeq 1 4 := fun i ↦
  match i.1 0 with | 0 => 2 | 1 => 0 | 2 => 2 / 3 | 3 => 0 | 4 => α | _ => 0

/-- The $3 \times 3$ Hankel moment matrix $H(\alpha)$ associated to `(2, 0, 2/3, 0, α)`. -/
noncomputable def gaussHankel (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (![ ![2, 0, 2 / 3], ![0, 2 / 3, 0], ![2 / 3, 0, α] ] : Fin 3 → Fin 3 → ℝ) i j

/-- Definitional formula for `gaussHankel`. -/
theorem gaussHankel_def (α : ℝ) :
    gaussHankel α = Matrix.of fun i j : Fin 3 ↦
      (![ ![2, 0, 2 / 3], ![0, 2 / 3, 0], ![2 / 3, 0, α] ] : Fin 3 → Fin 3 → ℝ) i j := rfl

/-- Identifying `TruncatedIndex 1 2 ≃ Fin 3` via `idx12Equiv` turns `momentMatrix (gaussSeq α)`
into `gaussHankel α`. -/
theorem gaussHankel_eq_reindex_momentMatrix (α : ℝ) :
    (momentMatrix (n := 2) (gaussSeq α)).reindex idx12Equiv idx12Equiv = gaussHankel α := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, idx12Equiv, gaussSeq, gaussHankel, momentMatrix_apply]

/-- Rank-2 characterization of the Hankel matrix: `(gaussHankel α).rank = 2 ↔ α = 2 / 9`. -/
theorem gaussHankel_rank_eq_two_iff (α : ℝ) :
    (gaussHankel α).rank = 2 ↔ α = 2 / 9 := by
  constructor
  · intro hr
    by_contra hne
    have hdet_eq : (gaussHankel α).det = (4 / 3) * (α - 2 / 9) := by
      rw [Matrix.det_fin_three]; simp [gaussHankel]; ring
    have hdet : (gaussHankel α).det ≠ 0 := by
      rw [hdet_eq]; exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)
    have h3 := Matrix.rank_of_det_ne_zero hdet
    rw [Fintype.card_fin] at h3
    omega
  · rintro rfl
    have hge : 2 ≤ (gaussHankel (2 / 9)).rank := by
      let sub : Matrix (Fin 2) (Fin 2) ℝ :=
        (gaussHankel (2 / 9)).submatrix Fin.castSucc Fin.castSucc
      have hdet : sub.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [sub, gaussHankel]
      have hsub : sub.rank = 2 := by
        simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
      exact hsub ▸ Matrix.rank_submatrix_le _ _ _
    have hle : (gaussHankel (2 / 9)).rank ≤ 2 := by
      let E : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of fun i j ↦ (![ ![1, 0, 0], ![0, 1, 0], ![-1 / 3, 0, 1] ] : Fin 3 → Fin 3 → ℝ) i j
      have hEdet : E.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [E]
      refine rank_le_two_of_mul_row_two_eq_zero hEdet fun j ↦ ?_
      fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, E, gaussHankel] <;> norm_num
    exact le_antisymm hle hge

/-- Column relation $T^2 = \frac{1}{3}\mathbf{1}$ in `momentMatrix (n := 2) (gaussSeq (2 / 9))` and
in `gaussHankel (2 / 9)`. -/
theorem gaussHankel_colRel :
    colRelPoly (momentMatrix (n := 2) (gaussSeq (2 / 9)))
      ((MvPolynomial.X (0 : Fin 1)) ^ 2 - MvPolynomial.C (1 / 3)) ∧
    (gaussHankel (2 / 9)).col 2 = (1 / 3 : ℝ) • (gaussHankel (2 / 9)).col 0 ∧
    ∀ j : Fin 2, gaussNodes2 j 0 ^ 2 = 1 / 3 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [sub_eq_add_neg, show -(MvPolynomial.C (1 / 3 : ℝ) : MvPolynomial (Fin 1) ℝ) =
      MvPolynomial.C (-1 / 3) by simp [neg_div]]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (MvPolynomial.totalDegree_X_pow (0 : Fin 1) 2).le (by simp))
  · ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [Fintype.sum_equiv idx12Equiv _ (fun k ↦
      momentMatrix (n := 2) (gaussSeq (2 / 9)) i (idx12Equiv.symm k) *
        polyToVec 2 ((MvPolynomial.X 0) ^ 2 - MvPolynomial.C (1 / 3)) (idx12Equiv.symm k))
      fun j ↦ by simp, Fin.sum_univ_three]
    have hcoeff0 :
        polyToVec 2 ((MvPolynomial.X (0 : Fin 1)) ^ 2 - MvPolynomial.C (1 / 3))
          (idx12Equiv.symm 0) = -1 / 3 := by
      have hne0 : Finsupp.single (0 : Fin 1) 2 ≠ 0 := by
        intro h; have h0 := DFunLike.congr_fun h 0; simp at h0
      simp [polyToVec_apply, idx12Equiv, MvPolynomial.X_pow_eq_monomial, hne0]; norm_num
    have hcoeff1 :
        polyToVec 2 ((MvPolynomial.X (0 : Fin 1)) ^ 2 - MvPolynomial.C (1 / 3))
          (idx12Equiv.symm 1) = 0 := by
      have hne1 : (0 : MultiIndex 1) ≠ Finsupp.single 0 1 := by
        intro h; have h0 := DFunLike.congr_fun h 0; simp at h0
      have hne2 : Finsupp.single (0 : Fin 1) 2 ≠ Finsupp.single 0 1 := by
        intro h; have h0 := DFunLike.congr_fun h 0; simp at h0
      simp [polyToVec_apply, idx12Equiv, MvPolynomial.X_pow_eq_monomial, hne1, hne2]
    have hcoeff2 :
        polyToVec 2 ((MvPolynomial.X (0 : Fin 1)) ^ 2 - MvPolynomial.C (1 / 3))
          (idx12Equiv.symm 2) = 1 := by
      have hne : Finsupp.single (0 : Fin 1) 2 ≠ 0 := by
        intro h; have h0 := DFunLike.congr_fun h 0; simp at h0
      simp [polyToVec_apply, idx12Equiv, MvPolynomial.X_pow_eq_monomial, hne.symm]
    rw [hcoeff0, hcoeff1, hcoeff2]
    obtain ⟨k, rfl⟩ := idx12Equiv.symm.surjective i
    fin_cases k <;> simp [idx12Equiv, momentMatrix_apply, gaussSeq] <;> norm_num
  · ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Matrix.col_apply, Matrix.col_apply]
    fin_cases i <;> simp [gaussHankel] <;> norm_num
  · intro j
    fin_cases j <;> simp [gaussNodes2]

/-- The $4 \times 2$ Vandermonde matrix at `gaussNodes2`. -/
noncomputable def gaussVandermonde42 : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (gaussNodes2 j 0) ^ i.1

/-- `gaussWeights2 = ![1, 1]` solves the Vandermonde moment system at `gaussNodes2`. -/
theorem gaussVandermonde_mulVec_weights :
    gaussVandermonde42.mulVec gaussWeights2 = ![2, 0, 2 / 3, 0] := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := by positivity
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gaussVandermonde42, gaussWeights2,
      gaussNodes2]
  · norm_num
  · ring
  · field_simp; linarith [hsq3]

/-- `(1, 1)` is the unique solution to the $4 \times 2$ Vandermonde system at `gaussNodes2`. -/
theorem gaussVandermonde_unique (ρ : Fin 2 → ℝ)
    (hρ : gaussVandermonde42.mulVec ρ = ![2, 0, 2 / 3, 0]) : ρ = gaussWeights2 := by
  have h0 : ρ 0 + ρ 1 = 2 := by
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gaussVandermonde42, gaussNodes2,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, pow_zero, one_mul,
      Matrix.cons_val] using congrFun hρ 0
  have h1 : -(1 / Real.sqrt 3) * ρ 0 + (1 / Real.sqrt 3) * ρ 1 = 0 := by
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gaussVandermonde42, gaussNodes2,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_one, pow_one,
      Matrix.cons_val] using congrFun hρ 1
  have hpos : (1 / Real.sqrt 3 : ℝ) ≠ 0 := by positivity
  have hdiff : (1 / Real.sqrt 3 : ℝ) * (ρ 1 - ρ 0) = 0 := by linarith
  have heq : ρ 0 = ρ 1 := by
    have hzero := (mul_eq_zero.mp hdiff).resolve_left hpos
    linarith
  ext j
  fin_cases j <;> simp [gaussWeights2] <;> linarith

end GaussianQuadrature

/-! ### 3. Explicit rank-one matrix `P(w)` for `d = n = 2` -/

section ExplicitPointEval

/-- The explicit $6 \times 6$ rank-one moment matrix $P(a, b)$ in degree-lexicographic order
$(1, a, b, a^2, ab, b^2)$. -/
noncomputable def explicitPointEvalMat22 (a b : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => (![1, a, b, a ^ 2, a * b, b ^ 2] : Fin 6 → ℝ) j
    | 1 => (![a, a ^ 2, a * b, a ^ 3, a ^ 2 * b, a * b ^ 2] : Fin 6 → ℝ) j
    | 2 => (![b, a * b, b ^ 2, a ^ 2 * b, a * b ^ 2, b ^ 3] : Fin 6 → ℝ) j
    | 3 => (![a ^ 2, a ^ 3, a ^ 2 * b, a ^ 4, a ^ 3 * b, a ^ 2 * b ^ 2] : Fin 6 → ℝ) j
    | 4 => (![a * b, a ^ 2 * b, a * b ^ 2, a ^ 3 * b, a ^ 2 * b ^ 2, a * b ^ 3] : Fin 6 → ℝ) j
    | _ => (![b ^ 2, a * b ^ 2, b ^ 3, a ^ 2 * b ^ 2, a * b ^ 3, b ^ 4] : Fin 6 → ℝ) j

/-- Entry-by-entry verification that `(pointEvalMatrixMat (d := 2) 2 ![a, b])` reindexed by
`idx22Equiv` equals `explicitPointEvalMat22 a b`. -/
theorem pointEvalMatrixMat_fin2_deg2_entries (a b : ℝ) :
    (pointEvalMatrixMat (d := 2) 2 ![a, b]).reindex idx22Equiv idx22Equiv =
      explicitPointEvalMat22 a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, idx22Equiv, explicitPointEvalMat22, pointEvalMatrixMat_apply,
      monomialEval_apply, Fin.prod_univ_two]

end ExplicitPointEval

/-! ### 4. Singular 3x3 example (`\eqref{e-m1}`), Erratum #3, and parametric 2-atomic split -/

section SingularThreeByThree

/-- Degree-2 bivariate moment sequence corresponding to $M_2(1)$ in `\eqref{e-m1}`:
$\beta_{00} = -1, \beta_{10} = -16, \beta_{01} = -4, \beta_{20} = -94, \beta_{11} = -10,
\beta_{02} = 2$. -/
def ex35Seq : TruncatedSeq 2 2 := fun i ↦
  match i.1 0, i.1 1 with
  | 0, 0 => -1 | 1, 0 => -16 | 0, 1 => -4 | 2, 0 => -94 | 1, 1 => -10 | 0, 2 => 2 | _, _ => 0

/-- Definitional formula for `ex35Seq`. -/
theorem ex35Seq_def (i : TruncatedIndex 2 2) :
    ex35Seq i =
      match i.1 0, i.1 1 with
      | 0, 0 => -1 | 1, 0 => -16 | 0, 1 => -4 | 2, 0 => -94 | 1, 1 => -10 | 0, 2 => 2
      | _, _ => 0 := rfl

/-- Explicit $3 \times 3$ matrix entries of `momentMatrix (n := 1) ex35Seq` under `idx21Equiv`. -/
theorem ex35_momentMatrix_entries :
    (momentMatrix (n := 1) ex35Seq).reindex idx21Equiv idx21Equiv =
      Matrix.of fun i j : Fin 3 ↦
        (![ ![-1, -16, -4], ![-16, -94, -10], ![-4, -10, 2] ] : Fin 3 → Fin 3 → ℝ) i j := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, idx21Equiv, ex35Seq, momentMatrix_apply]

/-- The moment matrix `momentMatrix (n := 1) ex35Seq` has rank `2`. -/
theorem ex35_momentMatrix_rank : (momentMatrix (n := 1) ex35Seq).rank = 2 := by
  rw [← Matrix.rank_reindex idx21Equiv idx21Equiv, ex35_momentMatrix_entries]
  set M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦
      (![ ![-1, -16, -4], ![-16, -94, -10], ![-4, -10, 2] ] : Fin 3 → Fin 3 → ℝ) i j
  have hge : 2 ≤ M.rank := by
    let sub : Matrix (Fin 2) (Fin 2) ℝ := M.submatrix Fin.castSucc Fin.castSucc
    have hdet : sub.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [sub, M]; norm_num
    have hsub : sub.rank = 2 := by
      simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
    exact hsub ▸ Matrix.rank_submatrix_le _ _ _
  have hle : M.rank ≤ 2 := by
    let E : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ (![ ![1, 0, 0], ![0, 1, 0], ![4 / 3, -1 / 3, 1] ] :
        Fin 3 → Fin 3 → ℝ) i j
    have hEdet : E.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [E]
    have hprod : E * M = Matrix.of fun i j ↦
        (![ ![-1, -16, -4], ![-16, -94, -10], ![0, 0, 0] ] : Fin 3 → Fin 3 → ℝ) i j := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, E, M] <;> norm_num
    have hsupp : Function.support (E * M).row ⊆ ({0, 1} : Finset (Fin 3)) := by
      intro i hi
      fin_cases i
      · simp
      · simp
      · exfalso; apply hi; ext j; fin_cases j <;> simp [hprod]
    have hr_le := Matrix.rank_le_card_of_support_subset (E * M) {0, 1} hsupp
    rw [Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hEdet] at hr_le
    exact hr_le.trans (by decide)
  exact le_antisymm hle hge

/-- Column relation $X_1 + \frac{4}{3} - \frac{1}{3} X_0 = 0$ in `momentMatrix (n := 1) ex35Seq`. -/
theorem ex35_colRel :
    colRelPoly (momentMatrix (n := 1) ex35Seq)
      (MvPolynomial.X 1 + MvPolynomial.C (4 / 3) - MvPolynomial.C (1 / 3) * MvPolynomial.X 0) := by
  refine ⟨?_, ?_⟩
  · rw [sub_eq_add_neg, show -(MvPolynomial.C (1 / 3 : ℝ) * MvPolynomial.X (0 : Fin 2)) =
      MvPolynomial.C (-1 / 3) * MvPolynomial.X 0 by simp [neg_div]]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  · ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [Fintype.sum_equiv idx21Equiv _ (fun k ↦
      momentMatrix (n := 1) ex35Seq i (idx21Equiv.symm k) *
        polyToVec 1
          (MvPolynomial.X 1 + MvPolynomial.C (4 / 3) - MvPolynomial.C (1 / 3) * MvPolynomial.X 0)
          (idx21Equiv.symm k))
      fun j ↦ by rw [Equiv.symm_apply_apply], Fin.sum_univ_three]
    have hne01 : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := by
      intro h; have h0 := DFunLike.congr_fun h 0; simp at h0
    have hne0_1 : (0 : MultiIndex 2) ≠ Finsupp.single 1 1 := by
      intro h; have h0 := DFunLike.congr_fun h 1; simp at h0
    have hne0_0 : (0 : MultiIndex 2) ≠ Finsupp.single 0 1 := by
      intro h; have h0 := DFunLike.congr_fun h 0; simp at h0
    have hc0 :
        polyToVec 1
          (MvPolynomial.X 1 + MvPolynomial.C (4 / 3) - MvPolynomial.C (1 / 3) * MvPolynomial.X 0)
          (idx21Equiv.symm 0) = 4 / 3 := by
      simp [polyToVec_apply, idx21Equiv, MvPolynomial.C_mul_X_eq_monomial, hne0_0.symm]
    have hc1 :
        polyToVec 1
          (MvPolynomial.X 1 + MvPolynomial.C (4 / 3) - MvPolynomial.C (1 / 3) * MvPolynomial.X 0)
          (idx21Equiv.symm 1) = -1 / 3 := by
      simp [polyToVec_apply, idx21Equiv, MvPolynomial.C_mul_X_eq_monomial, hne0_0]
      norm_num
    have hc2 :
        polyToVec 1
          (MvPolynomial.X 1 + MvPolynomial.C (4 / 3) - MvPolynomial.C (1 / 3) * MvPolynomial.X 0)
          (idx21Equiv.symm 2) = 1 := by
      simp [polyToVec_apply, idx21Equiv, MvPolynomial.C_mul_X_eq_monomial, hne0_1, hne01]
    rw [hc0, hc1, hc2]
    obtain ⟨k, rfl⟩ := idx21Equiv.symm.surjective i
    fin_cases k <;> simp [idx21Equiv, momentMatrix_apply, ex35Seq] <;> norm_num

/-- The algebraic variety of `ex35Seq` is the affine line $x_1 = (x_0 - 4) / 3$. -/
theorem ex35_seqVariety_iff (x : Fin 2 → ℝ) :
    x ∈ seqVariety (n := 1) ex35Seq ↔ x 1 = (x 0 - 4) / 3 := by
  constructor
  · intro hx
    have hev := mem_momentVariety_iff_colRelPoly.mp hx _ ex35_colRel
    simp only [map_sub, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C] at hev
    linarith
  · intro hx
    rw [mem_momentVariety_iff]
    intro p hp hMp
    let v := polyToVec 1 p
    let v0 := v (idx21Equiv.symm 0)
    let v1 := v (idx21Equiv.symm 1)
    let v2 := v (idx21Equiv.symm 2)
    have hm00 : momentMatrix (n := 1) ex35Seq (idx21Equiv.symm 0) (idx21Equiv.symm 0) = -1 := by
      simp [idx21Equiv, ex35Seq, momentMatrix_apply]
    have hm01 : momentMatrix (n := 1) ex35Seq (idx21Equiv.symm 0) (idx21Equiv.symm 1) = -16 := by
      simp [idx21Equiv, ex35Seq, momentMatrix_apply]
    have hm02 : momentMatrix (n := 1) ex35Seq (idx21Equiv.symm 0) (idx21Equiv.symm 2) = -4 := by
      simp [idx21Equiv, ex35Seq, momentMatrix_apply]
    have hm10 : momentMatrix (n := 1) ex35Seq (idx21Equiv.symm 1) (idx21Equiv.symm 0) = -16 := by
      simp [idx21Equiv, ex35Seq, momentMatrix_apply]
    have hm11 : momentMatrix (n := 1) ex35Seq (idx21Equiv.symm 1) (idx21Equiv.symm 1) = -94 := by
      simp [idx21Equiv, ex35Seq, momentMatrix_apply]
    have hm12 : momentMatrix (n := 1) ex35Seq (idx21Equiv.symm 1) (idx21Equiv.symm 2) = -10 := by
      simp [idx21Equiv, ex35Seq, momentMatrix_apply]
    have hrow0 : -1 * v0 + -16 * v1 + -4 * v2 = 0 := by
      have hr0 := congrFun hMp (idx21Equiv.symm 0)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr0
      rw [Fintype.sum_equiv idx21Equiv _ (fun k ↦
        momentMatrix (n := 1) ex35Seq (idx21Equiv.symm 0) (idx21Equiv.symm k) *
          v (idx21Equiv.symm k)) fun j ↦ by rw [Equiv.symm_apply_apply],
        Fin.sum_univ_three] at hr0
      change momentMatrix (n := 1) ex35Seq (idx21Equiv.symm 0) (idx21Equiv.symm 0) * v0 +
          momentMatrix (n := 1) ex35Seq (idx21Equiv.symm 0) (idx21Equiv.symm 1) * v1 +
          momentMatrix (n := 1) ex35Seq (idx21Equiv.symm 0) (idx21Equiv.symm 2) * v2 = 0 at hr0
      rwa [hm00, hm01, hm02] at hr0
    have hrow1 : -16 * v0 + -94 * v1 + -10 * v2 = 0 := by
      have hr1 := congrFun hMp (idx21Equiv.symm 1)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr1
      rw [Fintype.sum_equiv idx21Equiv _ (fun k ↦
        momentMatrix (n := 1) ex35Seq (idx21Equiv.symm 1) (idx21Equiv.symm k) *
          v (idx21Equiv.symm k)) fun j ↦ by rw [Equiv.symm_apply_apply],
        Fin.sum_univ_three] at hr1
      change momentMatrix (n := 1) ex35Seq (idx21Equiv.symm 1) (idx21Equiv.symm 0) * v0 +
          momentMatrix (n := 1) ex35Seq (idx21Equiv.symm 1) (idx21Equiv.symm 1) * v1 +
          momentMatrix (n := 1) ex35Seq (idx21Equiv.symm 1) (idx21Equiv.symm 2) * v2 = 0 at hr1
      rwa [hm10, hm11, hm12] at hr1
    have hv0 : v0 = (4 / 3) * v2 := by linarith
    have hv1 : v1 = -(1 / 3) * v2 := by linarith
    rw [eval_eq_sum_monomialEval_of_totalDegree_le hp x]
    rw [Fintype.sum_equiv idx21Equiv _ (fun k ↦
      p.coeff (idx21Equiv.symm k).1 * monomialEval 2 x (idx21Equiv.symm k).1)
      fun j ↦ by rw [Equiv.symm_apply_apply], Fin.sum_univ_three]
    change v0 * monomialEval 2 x (idx21Equiv.symm 0).1 +
        v1 * monomialEval 2 x (idx21Equiv.symm 1).1 +
        v2 * monomialEval 2 x (idx21Equiv.symm 2).1 = 0
    rw [hv0, hv1]
    simp only [idx21Equiv, Equiv.coe_fn_symm_mk, monomialEval_apply, Fin.prod_univ_two,
      Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), pow_one, one_mul]
    rw [hx]; ring

/-- Signed atomic measure from the source paper:
$\delta_{(-2,1)} + \delta_{(-2,-2)} - \delta_{(1,1)} - \delta_{(10,1)}$. -/
noncomputable def ex35PaperMeasure : SignedMeasure (Fin 2 → ℝ) :=
  signedAtomicMeasure ![1, 1, -1, -1] ![ ![-2, 1], ![-2, -2], ![1, 1], ![10, 1] ]

/-- Corrected signed atomic measure obtained by changing the coefficient of $\delta_{(1,1)}$ from
$-1$ to $-2$. -/
noncomputable def ex35CorrectedMeasure : SignedMeasure (Fin 2 → ℝ) :=
  signedAtomicMeasure ![1, 1, -2, -1] ![ ![-2, 1], ![-2, -2], ![1, 1], ![10, 1] ]

/-- The moments of `ex35PaperMeasure` exceed those of `ex35Seq` by `1^i₁ * 1^i₂` at `(1, 1)`. -/
theorem integral_ex35PaperMeasure_eq (i : TruncatedIndex 2 2) :
    ∫ᵛ x, monomialEval 2 x i.1 ∂<•ex35PaperMeasure =
      ex35Seq i + monomialEval 2 ![1, 1] i.1 := by
  rw [ex35PaperMeasure, integral_signedAtomicMeasure, Fin.sum_univ_four]
  simp only [monomialEval_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases fin_two_deg_cases le_rfl i with
    ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp [ex35Seq, h0, h1] <;> norm_num

/-- At the moment-matrix level, `ex35PaperMeasure` generates
`momentMatrix (n := 1) ex35Seq + pointEvalMatrixMat 1 ![1, 1]`. -/
theorem momentMatrix_ex35_add_pointEval :
    momentMatrix (n := 1) (fun i : TruncatedIndex 2 2 ↦
      ∫ᵛ x, monomialEval 2 x i.1 ∂<•ex35PaperMeasure) =
      momentMatrix (n := 1) ex35Seq + pointEvalMatrixMat 1 ![1, 1] := by
  ext i j
  simpa only [Matrix.add_apply, momentMatrix_apply, pointEvalMatrixMat_apply] using
    integral_ex35PaperMeasure_eq ⟨i.1 + j.1, by
      rw [map_add]; exact (Nat.add_le_add i.2 j.2).trans_eq (two_mul 1).symm⟩

/-- `ex35PaperMeasure` does not interpolate `ex35Seq` (its `(0, 0)`-moment is `0 ≠ -1`). -/
theorem ex35PaperMeasure_not_interpolating :
    ¬ IsInterpolatingMeasure ex35Seq ex35PaperMeasure := by
  intro h
  have h0 := (isInterpolatingMeasure_iff.mp h).2 ⟨0, Nat.zero_le 2⟩
  rw [integral_ex35PaperMeasure_eq] at h0
  simp only [ex35Seq, monomialEval_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
  norm_num at h0

/-- The corrected measure `ex35CorrectedMeasure` interpolates `ex35Seq`. -/
theorem ex35CorrectedMeasure_isInterpolating :
    IsInterpolatingMeasure ex35Seq ex35CorrectedMeasure := by
  rw [ex35CorrectedMeasure, isInterpolatingMeasure_signedAtomicMeasure_iff_eval]
  intro i
  rw [Fin.sum_univ_four]
  simp only [monomialEval_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases fin_two_deg_cases le_rfl i with
    ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp [ex35Seq, h0, h1] <;> norm_num

/-- The atom `(-2, 1)` of `ex35CorrectedMeasure` does not lie in the algebraic variety
`seqVariety (n := 1) ex35Seq`. -/
theorem ex35CorrectedMeasure_atom_not_in_variety :
    ![(-2 : ℝ), 1] ∉ seqVariety (n := 1) ex35Seq := by
  rw [ex35_seqVariety_iff]; norm_num

/-- Parametric weights of the 2-atomic interpolating measure supported on
`seqVariety (n := 1) ex35Seq`. -/
noncomputable def ex35ParamWeights (a : ℝ) : Fin 2 → ℝ :=
  ![-((a - 16) ^ 2) / (a ^ 2 - 32 * a + 94), 162 / (a ^ 2 - 32 * a + 94)]

/-- Parametric atoms of the 2-atomic interpolating measure supported on
`seqVariety (n := 1) ex35Seq`. -/
noncomputable def ex35ParamAtoms (a : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![ ![2 * (8 * a - 47) / (a - 16), 2 * (2 * a - 5) / (a - 16)], ![a, (a - 4) / 3] ]

private lemma ex35_eq_of_div {a x y rhs : ℝ} (ha : a ^ 2 - 32 * a + 94 ≠ 0)
    (h : -((a - 16) ^ 2) * x + 162 * y = rhs * (a ^ 2 - 32 * a + 94)) :
    -((a - 16) ^ 2) / (a ^ 2 - 32 * a + 94) * x + 162 / (a ^ 2 - 32 * a + 94) * y = rhs := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff ha]
  exact h

/-- For every `a` with `a ≠ 16` and `a^2 - 32*a + 94 ≠ 0`, `ex35ParamWeights a` and
`ex35ParamAtoms a` define a 2-atomic signed interpolating measure for `ex35Seq`. -/
theorem ex35Param_isInterpolating {a : ℝ} (ha16 : a ≠ 16) (ha : a ^ 2 - 32 * a + 94 ≠ 0) :
    IsInterpolatingMeasure ex35Seq
      (signedAtomicMeasure (ex35ParamWeights a) (ex35ParamAtoms a)) := by
  have hb : a - 16 ≠ 0 := sub_ne_zero.mpr ha16
  rw [isInterpolatingMeasure_signedAtomicMeasure_iff_eval]
  intro i
  rw [Fin.sum_univ_two]
  simp only [ex35ParamWeights, ex35ParamAtoms, monomialEval_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ex35_eq_of_div ha ?_
  rcases fin_two_deg_cases le_rfl i with
    ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp [ex35Seq, h0, h1] <;> field_simp <;> ring

/-- Both atoms of `ex35ParamAtoms a` lie in `seqVariety (n := 1) ex35Seq` whenever `a ≠ 16`. -/
theorem ex35ParamAtoms_mem_seqVariety {a : ℝ} (ha16 : a ≠ 16) (j : Fin 2) :
    ex35ParamAtoms a j ∈ seqVariety (n := 1) ex35Seq := by
  have hb : a - 16 ≠ 0 := sub_ne_zero.mpr ha16
  rw [ex35_seqVariety_iff]
  fin_cases j <;> simp [ex35ParamAtoms]
  · field_simp; ring

/-- Product-form rank-1 characterization of $M_2(1) - u P(a, (a - 4)/3)$ valid for all `a, u : ℝ`
without division-by-zero side conditions. -/
theorem ex35_rank_sub_eq_one_iff_mul (a u : ℝ) :
    (momentMatrix (n := 1) ex35Seq - u • pointEvalMatrixMat 1 ![a, (a - 4) / 3]).rank = 1 ↔
      u * (a ^ 2 - 32 * a + 94) = 162 := by
  rw [← Matrix.rank_reindex idx21Equiv idx21Equiv]
  set M : Matrix (Fin 3) (Fin 3) ℝ :=
    (momentMatrix (n := 1) ex35Seq - u • pointEvalMatrixMat 1 ![a, (a - 4) / 3]).reindex
      idx21Equiv idx21Equiv
  have hM_entries : ∀ i j : Fin 3, M i j =
      momentMatrix (n := 1) ex35Seq (idx21Equiv.symm i) (idx21Equiv.symm j) -
        u * pointEvalMatrixMat 1 ![a, (a - 4) / 3] (idx21Equiv.symm i) (idx21Equiv.symm j) :=
    fun i j ↦ by simp [M]
  constructor
  · intro hr
    by_contra hne
    let sub : Matrix (Fin 2) (Fin 2) ℝ := M.submatrix Fin.castSucc Fin.castSucc
    have hdet : sub.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp only [sub, Matrix.submatrix_apply, hM_entries, idx21Equiv, Equiv.coe_fn_symm_mk,
        momentMatrix_apply, pointEvalMatrixMat_apply, monomialEval_apply, Fin.prod_univ_two,
        ex35Seq]
      norm_num
      intro h0
      exact hne (by linarith)
    have hsub : sub.rank = 2 := by
      simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
    have hge : 2 ≤ M.rank := hsub ▸ Matrix.rank_submatrix_le _ _ _
    omega
  · intro hu
    have ha_nz : a ^ 2 - 32 * a + 94 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hu; norm_num at hu
    have hu_eq : u = 162 / (a ^ 2 - 32 * a + 94) := (eq_div_iff ha_nz).mpr hu
    by_cases ha16 : a = 16
    · subst ha16
      have hu1 : u = -1 := by rw [hu_eq]; norm_num
      have hM_eq : M = (18 : ℝ) • Matrix.vecMulVec ![0, 3, 1] ![0, 3, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [hM_entries, hu1, idx21Equiv, ex35Seq, momentMatrix_apply,
            pointEvalMatrixMat_apply, monomialEval_apply, Fin.prod_univ_two] <;> norm_num
      have hr_le : M.rank ≤ 1 := by
        rw [hM_eq, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
          (by norm_num : (18 : ℝ) ≠ 0))]
        exact Matrix.rank_vecMulVec_le _ _
      have hr_pos : 1 ≤ M.rank := by
        let sub : Matrix (Fin 1) (Fin 1) ℝ := M.submatrix (fun _ ↦ 1) (fun _ ↦ 1)
        have hdet : sub.det ≠ 0 := by simp [sub, hM_eq]
        have hsub : sub.rank = 1 := by
          simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
        exact hsub ▸ Matrix.rank_submatrix_le _ _ _
      exact le_antisymm hr_le hr_pos
    · have hdecomp : momentMatrix (n := 1) ex35Seq - u • pointEvalMatrixMat 1 ![a, (a - 4) / 3] =
          ex35ParamWeights a 0 • pointEvalMatrixMat 1 (ex35ParamAtoms a 0) := by
        have hsum := momentMatrix_eq_sum_pointEvalMatrixMat_of_isInterpolatingMeasure (n := 1)
          (ex35Param_isInterpolating ha16 ha_nz)
        rw [Fin.sum_univ_two] at hsum
        have hw1 : ex35ParamWeights a 1 = u := by simp [ex35ParamWeights, hu_eq]
        have ha1 : ex35ParamAtoms a 1 = ![a, (a - 4) / 3] := rfl
        rw [hsum, hw1, ha1, add_sub_cancel_right]
      have hw0_nz : ex35ParamWeights a 0 ≠ 0 := by
        simp only [ex35ParamWeights, Matrix.cons_val_zero, neg_div, ne_eq, neg_eq_zero]
        exact div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr ha16)) ha_nz
      rw [Matrix.rank_reindex, hdecomp,
        Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hw0_nz),
        rank_pointEvalMatrixMat]

/-- When $a^2 - 32a + 94 \neq 0$,
`momentMatrix (n := 1) ex35Seq - u • pointEvalMatrixMat 1 ![a, (a-4)/3]` has rank $1$ if and only
if $u = 162 / (a^2 - 32a + 94)$. -/
theorem ex35_rank_sub_eq_one_iff {a u : ℝ} (ha : a ^ 2 - 32 * a + 94 ≠ 0) :
    (momentMatrix (n := 1) ex35Seq - u • pointEvalMatrixMat 1 ![a, (a - 4) / 3]).rank = 1 ↔
      u = 162 / (a ^ 2 - 32 * a + 94) := by
  rw [ex35_rank_sub_eq_one_iff_mul, eq_div_iff ha]

end SingularThreeByThree

/-! ### 5. Perturbation example leaving the positive semidefinite cone -/

section PerturbationExample

/-- The unperturbed degree-4 bivariate moment sequence generated by $2\delta_{(-1, 4)} +
4\delta_{(2, 3)}$. -/
noncomputable def ex36UnpertSeq : TruncatedSeq 2 4 := fun i ↦
  2 * monomialEval 2 ![-1, 4] i.1 + 4 * monomialEval 2 ![2, 3] i.1

/-- Definitional formula for `ex36UnpertSeq`. -/
theorem ex36UnpertSeq_def (i : TruncatedIndex 2 4) :
    ex36UnpertSeq i = 2 * monomialEval 2 ![-1, 4] i.1 + 4 * monomialEval 2 ![2, 3] i.1 := rfl

/-- Helper constructor for bivariate multi-indices in `TruncatedIndex 2 4`. -/
noncomputable def idx24 (p q : ℕ) (h : p + q ≤ 4) : TruncatedIndex 2 4 :=
  ⟨Finsupp.single 0 p + Finsupp.single 1 q, by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; exact h⟩

/-- Explicit verification of all 15 moments of `ex36UnpertSeq` up to degree 4. -/
theorem ex36UnpertSeq_entries :
    ex36UnpertSeq (idx24 0 0 (by omega)) = 6 ∧ ex36UnpertSeq (idx24 1 0 (by omega)) = 6 ∧
    ex36UnpertSeq (idx24 0 1 (by omega)) = 20 ∧ ex36UnpertSeq (idx24 2 0 (by omega)) = 18 ∧
    ex36UnpertSeq (idx24 1 1 (by omega)) = 16 ∧ ex36UnpertSeq (idx24 0 2 (by omega)) = 68 ∧
    ex36UnpertSeq (idx24 3 0 (by omega)) = 30 ∧ ex36UnpertSeq (idx24 2 1 (by omega)) = 56 ∧
    ex36UnpertSeq (idx24 1 2 (by omega)) = 40 ∧ ex36UnpertSeq (idx24 0 3 (by omega)) = 236 ∧
    ex36UnpertSeq (idx24 4 0 (by omega)) = 66 ∧ ex36UnpertSeq (idx24 3 1 (by omega)) = 88 ∧
    ex36UnpertSeq (idx24 2 2 (by omega)) = 176 ∧ ex36UnpertSeq (idx24 1 3 (by omega)) = 88 ∧
    ex36UnpertSeq (idx24 0 4 (by omega)) = 836 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ex36UnpertSeq, idx24, monomialEval_apply, Fin.prod_univ_two] <;> norm_num

/-- The nonnegative atomic measure $2\delta_{(-1, 4)} + 4\delta_{(2, 3)}$ represents
`ex36UnpertSeq` on $\mathbb{R}^2$. -/
theorem ex36Unpert_isRepresentingMeasure :
    IsRepresentingMeasure Set.univ ex36UnpertSeq
      (2 • Measure.dirac ![(-1 : ℝ), 4] + 4 • Measure.dirac ![(2 : ℝ), 3]) := by
  have hmeas : MeasureTheory.weightedDiracSum ![ ![(-1 : ℝ), 4], ![(2 : ℝ), 3] ] ![2, 4] =
      2 • Measure.dirac ![(-1 : ℝ), 4] + 4 • Measure.dirac ![(2 : ℝ), 3] := by
    rw [MeasureTheory.weightedDiracSum_eq_sum, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ENNReal.ofReal_ofNat]
    ext s _; simp
  have hrep := isRepresentingMeasure_weightedDiracSum (d := 2) (m := 4) (K := Set.univ)
    (c := ![2, 4]) (w := ![ ![(-1 : ℝ), 4], ![(2 : ℝ), 3] ])
    (fun k ↦ by fin_cases k <;> norm_num) (fun _ _ ↦ Set.mem_univ _)
  have hseq : (fun i : TruncatedIndex 2 4 ↦
      ∑ k : Fin 2, (![2, 4] : Fin 2 → ℝ) k *
        monomialEval 2 (![ ![(-1 : ℝ), 4], ![(2 : ℝ), 3] ] k) i.1) = ex36UnpertSeq := by
    ext i; rw [Fin.sum_univ_two]; rfl
  rw [hmeas, hseq] at hrep
  exact hrep

/-- Perturbed degree-4 bivariate moment sequence `ex36UnpertSeq - (1 / 100) • δ_{(1/2, 1/5)}`. -/
noncomputable def ex36PertSeq : TruncatedSeq 2 4 := fun i ↦
  ex36UnpertSeq i - (1 / 100 : ℝ) * monomialEval 2 ![1 / 2, 1 / 5] i.1

/-- Definitional formula for `ex36PertSeq`. -/
theorem ex36PertSeq_def (i : TruncatedIndex 2 4) :
    ex36PertSeq i = ex36UnpertSeq i - (1 / 100 : ℝ) * monomialEval 2 ![1 / 2, 1 / 5] i.1 := rfl

/-- Explicit $6 \times 6$ decimal moment matrix of `ex36PertSeq`. -/
noncomputable def ex36PertMat : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => (![5.99, 5.995, 19.998, 17.9975, 15.999, 67.9996] : Fin 6 → ℝ) j
    | 1 => (![5.995, 17.9975, 15.999, 29.99875, 55.9995, 39.9998] : Fin 6 → ℝ) j
    | 2 => (![19.998, 15.999, 67.9996, 55.9995, 39.9998, 235.99992] : Fin 6 → ℝ) j
    | 3 => (![17.9975, 29.99875, 55.9995, 65.999375, 87.99975, 175.9999] : Fin 6 → ℝ) j
    | 4 => (![15.999, 55.9995, 39.9998, 87.99975, 175.9999, 87.99996] : Fin 6 → ℝ) j
    | _ => (![67.9996, 39.9998, 235.99992, 175.9999, 87.99996, 835.999984] : Fin 6 → ℝ) j

private lemma eval_idx22_symm (a b : ℝ) (k : Fin 6) :
    monomialEval 2 ![a, b] (idx22Equiv.symm k).1 =
      (![1, a, b, a ^ 2, a * b, b ^ 2] : Fin 6 → ℝ) k := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases k <;> simp [idx22Equiv, monomialEval_apply, Fin.prod_univ_two, h01, h10]

/-- The $6 \times 6$ moment matrix
`(momentMatrix (n := 2) ex36PertSeq).reindex idx22Equiv idx22Equiv` matches `ex36PertMat`
entrywise. -/
theorem ex36Pert_momentMatrix_entries :
    (momentMatrix (n := 2) ex36PertSeq).reindex idx22Equiv idx22Equiv = ex36PertMat := by
  let u₁ : Fin 6 → ℝ := ![1, -1, 4, 1, -4, 16]
  let u₂ : Fin 6 → ℝ := ![1, 2, 3, 4, 6, 9]
  let u₃ : Fin 6 → ℝ := ![1, 1 / 2, 1 / 5, 1 / 4, 1 / 10, 1 / 25]
  have hu₁ : ∀ k : Fin 6, monomialEval 2 ![-1, 4] (idx22Equiv.symm k).1 = u₁ k := fun k ↦ by
    rw [eval_idx22_symm]; fin_cases k <;> simp only [u₁] <;> norm_num
  have hu₂ : ∀ k : Fin 6, monomialEval 2 ![2, 3] (idx22Equiv.symm k).1 = u₂ k := fun k ↦ by
    rw [eval_idx22_symm]; fin_cases k <;> simp only [u₂] <;> norm_num
  have hu₃ : ∀ k : Fin 6, monomialEval 2 ![1 / 2, 1 / 5] (idx22Equiv.symm k).1 = u₃ k :=
    fun k ↦ by rw [eval_idx22_symm]; fin_cases k <;> simp [u₃] <;> norm_num
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, momentMatrix_apply, ex36PertSeq, ex36UnpertSeq,
    monomialEval_add, monomialEval_add, monomialEval_add, hu₁, hu₁, hu₂, hu₂, hu₃, hu₃]
  fin_cases i <;> fin_cases j <;> simp [u₁, u₂, u₃, ex36PertMat] <;> norm_num

/-- The perturbed moment matrix `momentMatrix (n := 2) ex36PertSeq` is not positive semidefinite,
witnessed by the quadratic form value $-81/1600 < 0$ at $X_0^2 - X_0 - 2$. -/
theorem ex36Pert_momentMatrix_not_posSemidef :
    ¬ (momentMatrix (n := 2) ex36PertSeq).PosSemidef := by
  intro hpsd
  let c : TruncatedIndex 2 2 → ℝ :=
    (fun k : Fin 6 ↦ (![-2, -1, 0, 1, 0, 0] : Fin 6 → ℝ) k) ∘ idx22Equiv
  have hnonneg := hpsd.dotProduct_mulVec_nonneg c
  rw [star_trivial] at hnonneg
  have hM : momentMatrix (n := 2) ex36PertSeq =
      (2 : ℝ) • pointEvalMatrixMat 2 ![-1, 4] + (4 : ℝ) • pointEvalMatrixMat 2 ![2, 3] -
        (1 / 100 : ℝ) • pointEvalMatrixMat 2 ![1 / 2, 1 / 5] := by
    ext i j; simp [momentMatrix_apply, pointEvalMatrixMat_apply, ex36PertSeq, ex36UnpertSeq]
  have hquad_pt : ∀ w : Fin 2 → ℝ,
      dotProduct c ((pointEvalMatrixMat 2 w).mulVec c) = (dotProduct c (pointVec 2 w)) ^ 2 := by
    intro w
    rw [pointEvalMatrixMat_eq_vecMulVec]
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdot_pt : ∀ x y : ℝ, dotProduct c (pointVec 2 ![x, y]) = x ^ 2 - x - 2 := by
    intro x y
    rw [dotProduct, Fintype.sum_equiv idx22Equiv _ (fun k ↦
      c (idx22Equiv.symm k) * pointVec 2 ![x, y] (idx22Equiv.symm k)) fun i ↦ by simp,
      Fin.sum_univ_six]
    simp [c, idx22Equiv, pointVec_apply, monomialEval_apply, Fin.prod_univ_two]
    ring
  have hval : dotProduct c ((momentMatrix (n := 2) ex36PertSeq).mulVec c) = -81 / 1600 := by
    rw [hM, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, hquad_pt, hquad_pt, hquad_pt, hdot_pt, hdot_pt, hdot_pt]
    norm_num
  linarith

/-- Therefore, `ex36PertSeq` admits no representing measure on $\mathbb{R}^2$. -/
theorem ex36Pert_no_representingMeasure :
    ¬ ∃ μ : Measure (Fin 2 → ℝ), IsRepresentingMeasure Set.univ ex36PertSeq μ := by
  rintro ⟨μ, hμ⟩
  exact ex36Pert_momentMatrix_not_posSemidef
    (posSemidef_momentMatrix_of_isRepresentingMeasure (n := 2) hμ)

/-- Explicit 3-atomic signed interpolating measure
$-\frac{1}{100}\delta_{(1/2, 1/5)} + 2\delta_{(-1, 4)} + 4\delta_{(2, 3)}$ for `ex36PertSeq`. -/
theorem ex36Pert_isInterpolatingMeasure :
    IsInterpolatingMeasure ex36PertSeq
      (signedAtomicMeasure ![-(1 / 100), 2, 4] ![ ![1 / 2, 1 / 5], ![-1, 4], ![2, 3] ]) := by
  rw [isInterpolatingMeasure_signedAtomicMeasure_iff_eval]
  intro i
  rw [Fin.sum_univ_three]
  simp [ex36PertSeq, ex36UnpertSeq]
  ring

end PerturbationExample

end Papers.arxiv_2012_07258
