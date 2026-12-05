module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanling Deng, Victor M. Calo, "A boundary
   penalization technique to remove outliers from isogeometric analysis on tensor-product
   meshes", arXiv:2010.08159 (v1), https://arxiv.org/abs/2010.08159v1, DOI:
   https://doi.org/10.1016/j.cma.2021.113907. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_08159.CubicDirichletSplines
public import Papers.arxiv_2010_08159.QuadraticNeumannSplines
import PaperLib.NumericalAnalysis.Approximation.BSplineRiesz.Stability
import PaperLib.NumericalAnalysis.Approximation.KnotVector
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial

/-!
# Concrete Galerkin Equivalences, Mass Positivity, 2D/3D Eigenpairs, and Joint Witnesses

Concrete B-spline linear independence and mass positive-definiteness for uniform open Dirichlet
and Neumann spaces, instantiation of the variational-to-matrix Galerkin equivalences on
`igaDirichletBasis1D` and `igaBasis1D`, constrained infinite-penalty variational eigenpairs, 2D
boundary-Laplacian variational consistency, 2D and 3D Kronecker analytical eigenpairs, Neumann
boundary dispersion row-order verification, and a joint non-vacuity witness (`arXiv:2010.08159v1`).

## Main declarations

* `Papers.arxiv_2010_08159.igaNeumannMass1D_posDef`,
  `Papers.arxiv_2010_08159.igaDirichletMass1D_posDef`,
  `Papers.arxiv_2010_08159.dcIgaNeumannM1D_posDef`,
  `Papers.arxiv_2010_08159.dcIgaDirichletM1D_posDef`,
  `Papers.arxiv_2010_08159.igaBasis1D_linearIndependent`,
  `Papers.arxiv_2010_08159.igaDirichletBasis1D_linearIndependent`.
* `Papers.arxiv_2010_08159.igaDirichlet_variational_iff_eigenpair`,
  `Papers.arxiv_2010_08159.igaNeumann_variational_iff_eigenpair`,
  `Papers.arxiv_2010_08159.dirichletPenalized_cubic_variational_iff_eigenpair`,
  `Papers.arxiv_2010_08159.neumannPenalized_quad_variational_iff_eigenpair`,
  `Papers.arxiv_2010_08159.cubicReduced_variational_eigenpair`,
  `Papers.arxiv_2010_08159.quadReduced_variational_eigenpair`.
* `Papers.arxiv_2010_08159.energyBilin2D_dirichletEigenfun2D_right`,
  `Papers.arxiv_2010_08159.dirichletBoundaryPenalizedA2D_dirichletEigenfun2D_right`,
  `Papers.arxiv_2010_08159.cubicReduced2D_analytical_eigenpairs`,
  `Papers.arxiv_2010_08159.cubicReduced3D_analytical_eigenpairs`,
  `Papers.arxiv_2010_08159.quadReduced2D_analytical_eigenpairs`,
  `Papers.arxiv_2010_08159.quadReduced3D_analytical_eigenpairs`.
* `Papers.arxiv_2010_08159.not_quadBoundaryDispersionFirst_row0`,
  `Papers.arxiv_2010_08159.joint_dcIga_nonvacuity_witness`.

## Source correspondence

* `or4IGArev.tex` (`arXiv:2010.08159v1`): Sections 2–5, and
  Remark 3 (line 571).

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2010_08159/README.md` for the modified
right-hand-side forms in  and  and the first-two-row
order swap in .
-/

public section

namespace Papers.arxiv_2010_08159

open scoped Matrix Kronecker

/-! ### 1. B-Spline Linear Independence and Mass-Matrix Positive Definiteness -/

/-- Positive definiteness of the standard 1D uniform open B-spline Neumann mass matrix
`igaNeumannMass1D N p` for all `1 ≤ N` and `p : ℕ`. -/
theorem igaNeumannMass1D_posDef {N p : ℕ} (hN : 1 ≤ N) :
    (igaNeumannMass1D N p).PosDef := by
  let n := N + p - 1
  have hpn : p ≤ n := by omega
  have heq : N + p = n + 1 := by omega
  let e : Fin (N + p) ≃ Fin (n + 1) := finCongr heq
  let φ : Fin (n + 1) → ℝ → ℝ :=
    fun i ↦ BSpline.clampedBasis (BSpline.clampedUniformKnot n p 0 1) p n i.1
  have hM : igaNeumannMass1D N p = (MeasureTheory.gramMatrix 0 1 φ).submatrix e e := by
    ext k l
    simp [igaNeumannMass1D_apply, l2Bilin1D_def, igaBasis1D_def, uniformOpenKnot_def,
      MeasureTheory.gramMatrix_apply, φ, e, n]
  rw [hM]
  exact (BSpline.eigenvalues_gramMatrix_clampedUniformKnot hpn zero_lt_one).1.submatrix e.injective

/-- Positive definiteness of the standard 1D homogeneous-Dirichlet B-spline mass matrix
`igaDirichletMass1D N p` for all `1 ≤ N` and `2 ≤ N + p`. -/
theorem igaDirichletMass1D_posDef {N p : ℕ} (hN : 1 ≤ N) (hNp : 2 ≤ N + p) :
    (igaDirichletMass1D N p).PosDef := by
  let emb : Fin (N + p - 2) → Fin (N + p) := fun j ↦ ⟨j.1 + 1, by omega⟩
  have hemb : Function.Injective emb := fun a b h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [emb] at hv; omega)
  have hM : igaDirichletMass1D N p = (igaNeumannMass1D N p).submatrix emb emb := by
    ext k l
    simp [igaDirichletMass1D_apply, igaNeumannMass1D_apply, igaDirichletBasis1D_def,
      igaBasis1D_def, emb]
  rw [hM]
  exact (igaNeumannMass1D_posDef hN).submatrix hemb

/-- Positive definiteness of the boundary-penalized 1D Neumann mass matrix `dcIgaNeumannM1D N p ηb`
whenever `1 ≤ N` and `∀ l, 0 ≤ ηb l`. -/
theorem dcIgaNeumannM1D_posDef {N p : ℕ} (hN : 1 ≤ N) {ηb : ℕ → ℝ} (hη : ∀ l, 0 ≤ ηb l) :
    (dcIgaNeumannM1D N p ηb).PosDef := by
  have hM := igaNeumannMass1D_posDef (p := p) hN
  rw [igaNeumannMass1D_def] at hM
  rw [dcIgaNeumannM1D_def]
  exact (posDef_galerkinMatrix_penalizedB hM p (by positivity) hη).2

/-- Positive definiteness of the boundary-penalized 1D Dirichlet mass matrix
`dcIgaDirichletM1D N p ηb` whenever `1 ≤ N`, `2 ≤ N + p`, and `∀ l, 0 ≤ ηb l`. -/
theorem dcIgaDirichletM1D_posDef {N p : ℕ} (hN : 1 ≤ N) (hNp : 2 ≤ N + p)
    {ηb : ℕ → ℝ} (hη : ∀ l, 0 ≤ ηb l) : (dcIgaDirichletM1D N p ηb).PosDef := by
  have hM := igaDirichletMass1D_posDef hN hNp
  rw [igaDirichletMass1D_def] at hM
  rw [dcIgaDirichletM1D_def]
  exact (posDef_galerkinMatrix_penalizedB hM p (by positivity) hη).1

/-- Linear independence of the full 1D uniform open B-spline basis `igaBasis1D N p` for all
`1 ≤ N` and `p : ℕ`. -/
theorem igaBasis1D_linearIndependent {N p : ℕ} (hN : 1 ≤ N) :
    LinearIndependent ℝ (igaBasis1D N p) := by
  have hk := BSpline.monotone_clampedUniformKnot (N + p - 1) p zero_le_one
  have hint (i j : Fin (N + p)) :
      IntervalIntegrable (fun x ↦ igaBasis1D N p i x * igaBasis1D N p j x)
        MeasureTheory.volume 0 1 := by
    have hm : Measurable fun x ↦ igaBasis1D N p i x * igaBasis1D N p j x := by
      simp_rw [igaBasis1D_apply]
      exact (BSpline.measurable_clampedBasis _ _ _ _).mul (BSpline.measurable_clampedBasis _ _ _ _)
    have hintOn : MeasureTheory.IntegrableOn (fun x ↦ igaBasis1D N p i x * igaBasis1D N p j x)
        (Set.uIcc 0 1) MeasureTheory.volume := by
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      refine MeasureTheory.IntegrableOn.of_bound
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)).measure_lt_top
        (hm.aestronglyMeasurable (μ := MeasureTheory.volume)).restrict 1
        (Filter.Eventually.of_forall fun x ↦ ?_)
      have h0 := mul_nonneg (igaBasis1D_nonneg N p i x) (igaBasis1D_nonneg N p j x)
      have h1 := mul_le_mul
        (BSpline.clampedBasis_le_one hk p (N + p - 1) i.1 x)
        (BSpline.clampedBasis_le_one hk p (N + p - 1) j.1 x)
        (by simpa [igaBasis1D_apply, uniformOpenKnot_def] using igaBasis1D_nonneg N p j x)
        zero_le_one
      simp_rw [igaBasis1D_apply, uniformOpenKnot_def] at h0 ⊢
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; linarith
    exact hintOn.intervalIntegrable
  rw [Fintype.linearIndependent_iff]; intro η hη
  by_contra hne
  have hη0 : η ≠ 0 := fun h ↦ hne fun i ↦ congrFun h i
  have hzero : ∫ x in (0 : ℝ)..1, (∑ i : Fin (N + p), η i * igaBasis1D N p i x) ^ 2 = 0 := by
    simp_rw [show ∀ x, (∑ i : Fin (N + p), η i * igaBasis1D N p i x) = 0 from fun x ↦ by
      simpa [smul_eq_mul] using congrFun hη x, sq, zero_mul, intervalIntegral.integral_zero]
  have hexp : (fun x : ℝ ↦ (∑ i : Fin (N + p), η i * igaBasis1D N p i x) ^ 2) =
      fun x ↦ ∑ i : Fin (N + p), ∑ j : Fin (N + p),
        (η i * η j) * (igaBasis1D N p i x * igaBasis1D N p j x) := funext fun x ↦ by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hs (i : Fin (N + p)) : IntervalIntegrable (fun x ↦ ∑ j : Fin (N + p),
      (η i * η j) * (igaBasis1D N p i x * igaBasis1D N p j x)) MeasureTheory.volume 0 1 := by
    convert IntervalIntegrable.sum Finset.univ
      (f := fun j x ↦ (η i * η j) * (igaBasis1D N p i x * igaBasis1D N p j x))
      fun j _ ↦ (hint i j).const_mul (η i * η j) using 1
    ext x; simp
  rw [hexp, intervalIntegral.integral_finsetSum fun i _ ↦ hs i] at hzero
  have hquad : η ⬝ᵥ (igaNeumannMass1D N p *ᵥ η) = 0 := by
    rw [← hzero, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    simp_rw [igaNeumannMass1D_apply, l2Bilin1D_def]
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hint i j).const_mul (η i * η j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]; ring
  have hpos := (igaNeumannMass1D_posDef (p := p) hN).dotProduct_mulVec_pos hη0
  rw [star_trivial, hquad] at hpos
  exact lt_irrefl 0 hpos

/-- Linear independence of the homogeneous-Dirichlet 1D uniform open B-spline basis
`igaDirichletBasis1D N p` for all `1 ≤ N` and `2 ≤ N + p`. -/
theorem igaDirichletBasis1D_linearIndependent {N p : ℕ} (hN : 1 ≤ N) (hNp : 2 ≤ N + p) :
    LinearIndependent ℝ (igaDirichletBasis1D N p) := by
  let emb : Fin (N + p - 2) → Fin (N + p) := fun j ↦ ⟨j.1 + 1, by omega⟩
  have hemb : Function.Injective emb := fun a b h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [emb] at hv; omega)
  have hcomp : igaDirichletBasis1D N p = igaBasis1D N p ∘ emb := by
    ext j x
    rw [Function.comp_apply, igaDirichletBasis1D_apply, igaBasis1D_apply]
  rw [hcomp]
  exact (igaBasis1D_linearIndependent hN).comp emb hemb

/-! ### 2. Concrete Galerkin Equivalences and Constrained Variational Eigenpairs -/

private lemma uniformOpenKnot_free_elem {N p e : ℕ} (hN : 1 ≤ N) (_hp : 1 ≤ p) (he : e < N)
    (m : ℕ) :
    uniformOpenKnot N p m ≤ (e : ℝ) / N ∨ ((e + 1 : ℕ) : ℝ) / N ≤ uniformOpenKnot N p m := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [uniformOpenKnot_apply, BSpline.clampedUniformKnot_def]
  simp only [show N + p - 1 - p + 1 = N by omega, sub_zero, mul_one, zero_add]
  split_ifs with h1 h2
  · left; positivity
  · right; exact (div_le_one hN0).mpr (by exact_mod_cast (by omega : e + 1 ≤ N))
  · rcases le_or_gt (m - p) e with h | h
    · left; exact div_le_div_of_nonneg_right (by exact_mod_cast h) hN0.le
    · right; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : e + 1 ≤ m - p)) hN0.le

private lemma uniformOpenKnot_top {N p : ℕ} (hN : 1 ≤ N) (hp : 1 ≤ p) :
    uniformOpenKnot N p (N + p) = 1 := by
  rw [uniformOpenKnot_apply, BSpline.clampedUniformKnot_def]
  simp [show N + p - 1 + 1 = N + p by omega, show ¬ N + p ≤ p by omega]

private lemma igaBasis1D_eq_basisPoly {N p e : ℕ} (hN : 1 ≤ N) (hp : 1 ≤ p) (he : e < N)
    (j : Fin (N + p)) {x : ℝ} (hx : x ∈ Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N)) :
    igaBasis1D N p j x = (BSpline.basisPoly (uniformOpenKnot N p) ((e : ℝ) / N)
      (((e + 1 : ℕ) : ℝ) / N) p j.1).eval x := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hx1 : x < uniformOpenKnot N p (N + p - 1 + 1) := by
    rw [show N + p - 1 + 1 = N + p by omega, uniformOpenKnot_top hN hp]
    exact hx.2.trans_le ((div_le_one hN0).mpr (by exact_mod_cast (by omega : e + 1 ≤ N)))
  rw [igaBasis1D_apply, BSpline.clampedBasis_eq_basis_of_lt _ p (N + p - 1) j.1 hx1]
  exact BSpline.basis_eq_eval_basisPoly (uniformOpenKnot_free_elem hN hp he) p j.1 hx

private lemma igaDirichletBasis1D_eq_basisPoly {N p e : ℕ} (hN : 1 ≤ N) (hp : 1 ≤ p) (he : e < N)
    (j : Fin (N + p - 2)) {x : ℝ} (hx : x ∈ Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N)) :
    igaDirichletBasis1D N p j x = (BSpline.basisPoly (uniformOpenKnot N p) ((e : ℝ) / N)
      (((e + 1 : ℕ) : ℝ) / N) p (j.1 + 1)).eval x := by
  simpa [igaDirichletBasis1D_apply, igaBasis1D_apply] using
    igaBasis1D_eq_basisPoly hN hp he ⟨j.1 + 1, by omega⟩ hx

private lemma poly_hasDerivAt (Q : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Q.eval y) (Q.derivative.eval x) x := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add, Polynomial.derivative_add] using hp.fun_add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    cases n with
    | zero => simpa using hasDerivAt_const x a
    | succ k =>
      simpa [Nat.cast_succ, mul_assoc] using (hasDerivAt_pow (k + 1) x).const_mul a

private lemma piecewise_poly_bilin_add_smul {N : ℕ} (hN : 1 ≤ N)
    {f₁ f₂ g : ℝ → ℝ} (c : ℝ)
    (hf₁ : ∀ e < N, ∃ Q : Polynomial ℝ,
      ∀ x ∈ Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N), f₁ x = Q.eval x)
    (hf₂ : ∀ e < N, ∃ Q : Polynomial ℝ,
      ∀ x ∈ Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N), f₂ x = Q.eval x)
    (hg : ∀ e < N, ∃ Q : Polynomial ℝ,
      ∀ x ∈ Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N), g x = Q.eval x) :
    l2Bilin1D (c • f₁ + f₂) g = c * l2Bilin1D f₁ g + l2Bilin1D f₂ g ∧
      energyBilin1D (c • f₁ + f₂) g = c * energyBilin1D f₁ g + energyBilin1D f₂ g := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hle (e : ℕ) : (e : ℝ) / N ≤ ((e + 1 : ℕ) : ℝ) / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ e) hN0.le
  have hsub (e : ℕ) (he : e < N) :
      Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N) ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨(div_nonneg (Nat.cast_nonneg e) hN0.le).trans hx.1.le,
      hx.2.le.trans ((div_le_one hN0).mpr (by exact_mod_cast (by omega : e + 1 ≤ N)))⟩
  have helem (e : ℕ) (he : e < N) :
      IntervalIntegrable (fun x ↦ f₁ x * g x) MeasureTheory.volume
          ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N) ∧
        IntervalIntegrable (fun x ↦ f₂ x * g x) MeasureTheory.volume
          ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N) ∧
        IntervalIntegrable (fun x ↦ (c • f₁ + f₂) x * g x) MeasureTheory.volume
          ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N) ∧
        IntervalIntegrable (fun x ↦ derivWithin f₁ (Set.Icc 0 1) x *
            derivWithin g (Set.Icc 0 1) x) MeasureTheory.volume
          ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N) ∧
        IntervalIntegrable (fun x ↦ derivWithin f₂ (Set.Icc 0 1) x *
            derivWithin g (Set.Icc 0 1) x) MeasureTheory.volume
          ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N) ∧
        IntervalIntegrable (fun x ↦ derivWithin (c • f₁ + f₂) (Set.Icc 0 1) x *
            derivWithin g (Set.Icc 0 1) x) MeasureTheory.volume
          ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N) ∧
        ((∫ x in ((e : ℝ) / N)..(((e + 1 : ℕ) : ℝ) / N), (c • f₁ + f₂) x * g x) =
          c * (∫ x in ((e : ℝ) / N)..(((e + 1 : ℕ) : ℝ) / N), f₁ x * g x) +
            ∫ x in ((e : ℝ) / N)..(((e + 1 : ℕ) : ℝ) / N), f₂ x * g x) ∧
        ((∫ x in ((e : ℝ) / N)..(((e + 1 : ℕ) : ℝ) / N),
            derivWithin (c • f₁ + f₂) (Set.Icc 0 1) x * derivWithin g (Set.Icc 0 1) x) =
          c * (∫ x in ((e : ℝ) / N)..(((e + 1 : ℕ) : ℝ) / N),
              derivWithin f₁ (Set.Icc 0 1) x * derivWithin g (Set.Icc 0 1) x) +
            ∫ x in ((e : ℝ) / N)..(((e + 1 : ℕ) : ℝ) / N),
              derivWithin f₂ (Set.Icc 0 1) x * derivWithin g (Set.Icc 0 1) x) := by
    obtain ⟨Q₁, hQ₁⟩ := hf₁ e he; obtain ⟨Q₂, hQ₂⟩ := hf₂ e he; obtain ⟨Qg, hQg⟩ := hg e he
    let Qs : Polynomial ℝ := Polynomial.C c * Q₁ + Q₂
    have hQs : ∀ x ∈ Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N),
        (c • f₁ + f₂) x = Qs.eval x := fun x hx ↦ by
      simp [Qs, hQ₁ x hx, hQ₂ x hx]
    have hd (u : ℝ → ℝ) (Q : Polynomial ℝ)
        (hQ : ∀ x ∈ Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N), u x = Q.eval x)
        {x : ℝ} (hx : x ∈ Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N)) :
        derivWithin u (Set.Icc 0 1) x = Q.derivative.eval x := by
      have hEv : u =ᶠ[nhds x] fun y ↦ Q.eval y :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hQ
      rw [hEv.derivWithin_eq_of_nhds]
      exact (poly_hasDerivAt Q x).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc_zero_one x (hsub e he hx))
    have hii (u v : ℝ → ℝ) (Qu Qv : Polynomial ℝ)
        (hu : ∀ x ∈ Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N), u x = Qu.eval x)
        (hv : ∀ x ∈ Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N), v x = Qv.eval x) :
        IntervalIntegrable (fun x ↦ u x * v x) MeasureTheory.volume
            ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N) ∧
          IntervalIntegrable (fun x ↦ derivWithin u (Set.Icc 0 1) x *
              derivWithin v (Set.Icc 0 1) x) MeasureTheory.volume
            ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N) :=
      ⟨((by fun_prop : Continuous fun x ↦ Qu.eval x * Qv.eval x).intervalIntegrable _ _).congr_uIoo
          (by rw [Set.uIoo_of_le (hle e)]; exact fun x hx ↦ by dsimp only; rw [hu x hx, hv x hx]),
       ((by fun_prop : Continuous fun x ↦
            Qu.derivative.eval x * Qv.derivative.eval x).intervalIntegrable _ _).congr_uIoo
          (by rw [Set.uIoo_of_le (hle e)]
              exact fun x hx ↦ by dsimp only; rw [hd u Qu hu hx, hd v Qv hv hx])⟩
    obtain ⟨i1, id1⟩ := hii f₁ g Q₁ Qg hQ₁ hQg
    obtain ⟨i2, id2⟩ := hii f₂ g Q₂ Qg hQ₂ hQg
    obtain ⟨is, ids⟩ := hii (c • f₁ + f₂) g Qs Qg hQs hQg
    have hl2_pt : Set.EqOn (fun x ↦ (c • f₁ + f₂) x * g x)
        (fun x ↦ c * (f₁ x * g x) + f₂ x * g x)
        (Set.uIoo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N)) := fun x _ ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hd_pt : Set.EqOn
        (fun x ↦ derivWithin (c • f₁ + f₂) (Set.Icc 0 1) x * derivWithin g (Set.Icc 0 1) x)
        (fun x ↦ c * (derivWithin f₁ (Set.Icc 0 1) x * derivWithin g (Set.Icc 0 1) x) +
          derivWithin f₂ (Set.Icc 0 1) x * derivWithin g (Set.Icc 0 1) x)
        (Set.uIoo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N)) := fun x hx ↦ by
      rw [Set.uIoo_of_le (hle e)] at hx
      dsimp only
      rw [hd (c • f₁ + f₂) Qs hQs hx, hd f₁ Q₁ hQ₁ hx, hd f₂ Q₂ hQ₂ hx]
      simp only [Qs, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      ring
    refine ⟨i1, i2, is, id1, id2, ids, ?_, ?_⟩
    · rw [intervalIntegral.integral_congr_uIoo hl2_pt,
        intervalIntegral.integral_add (i1.const_mul c) i2, intervalIntegral.integral_const_mul]
    · rw [intervalIntegral.integral_congr_uIoo hd_pt,
        intervalIntegral.integral_add (id1.const_mul c) id2, intervalIntegral.integral_const_mul]
  have hsum (F : ℝ → ℝ) (hF : ∀ e < N, IntervalIntegrable F MeasureTheory.volume
      ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N)) :
      ∫ x in (0 : ℝ)..1, F x = ∑ e ∈ Finset.range N,
        ∫ x in ((e : ℝ) / N)..(((e + 1 : ℕ) : ℝ) / N), F x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun e : ℕ ↦ (e : ℝ) / N)
      (n := N) hF
    simpa [div_self hN0.ne'] using h.symm
  refine ⟨?_, ?_⟩
  · rw [l2Bilin1D_def, l2Bilin1D_def, l2Bilin1D_def,
      hsum _ (fun e he ↦ (helem e he).2.2.1), hsum _ (fun e he ↦ (helem e he).1),
      hsum _ (fun e he ↦ (helem e he).2.1), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e he ↦ (helem e (Finset.mem_range.mp he)).2.2.2.2.2.2.1
  · rw [energyBilin1D_def, energyBilin1D_def, energyBilin1D_def,
      hsum _ (fun e he ↦ (helem e he).2.2.2.2.2.1), hsum _ (fun e he ↦ (helem e he).2.2.2.1),
      hsum _ (fun e he ↦ (helem e he).2.2.2.2.1), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e he ↦ (helem e (Finset.mem_range.mp he)).2.2.2.2.2.2.2

private lemma piecewise_poly_bilin_left {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 1 ≤ N) {Φ : ι → ℝ → ℝ} (P : ℕ → ι → Polynomial ℝ)
    (hP : ∀ e < N, ∀ j, ∀ x ∈ Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N),
      Φ j x = (P e j).eval x)
    (U : ι → ℝ) :
    (∀ k, l2Bilin1D (Φ k) (basisExpansion Φ U) = ∑ l, U l * l2Bilin1D (Φ k) (Φ l)) ∧
    (∀ k, energyBilin1D (Φ k) (basisExpansion Φ U) = ∑ l, U l * energyBilin1D (Φ k) (Φ l)) ∧
    (∀ c : ℝ, ∀ w₁ ∈ approxSubspace Φ, ∀ w₂ ∈ approxSubspace Φ,
      l2Bilin1D (c • w₁ + w₂) (basisExpansion Φ U) =
        c * l2Bilin1D w₁ (basisExpansion Φ U) + l2Bilin1D w₂ (basisExpansion Φ U)) ∧
    (∀ c : ℝ, ∀ w₁ ∈ approxSubspace Φ, ∀ w₂ ∈ approxSubspace Φ,
      energyBilin1D (c • w₁ + w₂) (basisExpansion Φ U) =
        c * energyBilin1D w₁ (basisExpansion Φ U) + energyBilin1D w₂ (basisExpansion Φ U)) := by
  classical
  have hmem {w : ℝ → ℝ} (hw : w ∈ approxSubspace Φ) : ∀ e < N, ∃ Q : Polynomial ℝ,
      ∀ x ∈ Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N), w x = Q.eval x := by
    rw [approxSubspace_def] at hw
    refine Submodule.span_induction (fun _ ⟨j, hj⟩ e he ↦ ⟨P e j, fun x hx ↦ hj ▸ hP e he j x hx⟩)
      (fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩) (fun u y _ _ ihu ihy e he ↦ ?_)
      (fun a u _ ihu e he ↦ ?_) hw
    · obtain ⟨Qu, hu⟩ := ihu e he; obtain ⟨Qy, hy⟩ := ihy e he
      exact ⟨Qu + Qy, fun x hx ↦ by simp [hu x hx, hy x hx]⟩
    · obtain ⟨Qu, hu⟩ := ihu e he
      exact ⟨Polynomial.C a * Qu, fun x hx ↦ by simp [hu x hx]⟩
  have hU_mem : basisExpansion Φ U ∈ approxSubspace Φ := by
    rw [approxSubspace_def, show basisExpansion Φ U = ∑ l, U l • Φ l from
      funext fun x ↦ by simp [basisExpansion_apply]]
    exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hexp_l2 (g : ℝ → ℝ) (hg : g ∈ approxSubspace Φ) :
      l2Bilin1D (basisExpansion Φ U) g = ∑ l, U l * l2Bilin1D (Φ l) g := by
    have hs : ∀ s : Finset ι,
        l2Bilin1D (fun x ↦ ∑ l ∈ s, U l * Φ l x) g = ∑ l ∈ s, U l * l2Bilin1D (Φ l) g := by
      intro s; induction s using Finset.induction with
      | empty => simp [l2Bilin1D_def]
      | @insert a t hat ih =>
        have ht_mem : (fun x ↦ ∑ l ∈ t, U l * Φ l x) ∈ approxSubspace Φ := by
          rw [approxSubspace_def, show (fun x ↦ ∑ l ∈ t, U l * Φ l x) = ∑ l ∈ t, U l • Φ l from
            funext fun x ↦ by simp [smul_eq_mul]]
          exact Submodule.sum_mem _ fun l _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
        have hstep := (piecewise_poly_bilin_add_smul hN (U a)
          (fun e he ↦ ⟨P e a, hP e he a⟩) (hmem ht_mem) (hmem hg)).1
        rw [show (U a • Φ a + fun x ↦ ∑ l ∈ t, U l * Φ l x) =
            fun x ↦ ∑ l ∈ insert a t, U l * Φ l x from funext fun x ↦ by
          simp [Finset.sum_insert hat, smul_eq_mul]] at hstep
        rw [hstep, ih, Finset.sum_insert hat]
    rw [basisExpansion_def]; exact hs Finset.univ
  have hexp_en (g : ℝ → ℝ) (hg : g ∈ approxSubspace Φ) :
      energyBilin1D (basisExpansion Φ U) g = ∑ l, U l * energyBilin1D (Φ l) g := by
    have hs : ∀ s : Finset ι,
        energyBilin1D (fun x ↦ ∑ l ∈ s, U l * Φ l x) g =
          ∑ l ∈ s, U l * energyBilin1D (Φ l) g := by
      intro s; induction s using Finset.induction with
      | empty => simp [energyBilin1D_def]
      | @insert a t hat ih =>
        have ht_mem : (fun x ↦ ∑ l ∈ t, U l * Φ l x) ∈ approxSubspace Φ := by
          rw [approxSubspace_def, show (fun x ↦ ∑ l ∈ t, U l * Φ l x) = ∑ l ∈ t, U l • Φ l from
            funext fun x ↦ by simp [smul_eq_mul]]
          exact Submodule.sum_mem _ fun l _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
        have hstep := (piecewise_poly_bilin_add_smul hN (U a)
          (fun e he ↦ ⟨P e a, hP e he a⟩) (hmem ht_mem) (hmem hg)).2
        rw [show (U a • Φ a + fun x ↦ ∑ l ∈ t, U l * Φ l x) =
            fun x ↦ ∑ l ∈ insert a t, U l * Φ l x from funext fun x ↦ by
          simp [Finset.sum_insert hat, smul_eq_mul]] at hstep
        rw [hstep, ih, Finset.sum_insert hat]
    rw [basisExpansion_def]; exact hs Finset.univ
  have hl2_symm (u v : ℝ → ℝ) : l2Bilin1D u v = l2Bilin1D v u := by
    simp only [l2Bilin1D_def]; exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hen_symm (u v : ℝ → ℝ) : energyBilin1D u v = energyBilin1D v u := by
    simp only [energyBilin1D_def]; exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun c w₁ hw₁ w₂ hw₂ ↦ ?_, fun c w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  · rw [hl2_symm, hexp_l2 (Φ k) (approxSubspace_def Φ ▸ Submodule.subset_span ⟨k, rfl⟩)]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hl2_symm]
  · rw [hen_symm, hexp_en (Φ k) (approxSubspace_def Φ ▸ Submodule.subset_span ⟨k, rfl⟩)]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hen_symm]
  · exact (piecewise_poly_bilin_add_smul hN c (hmem hw₁) (hmem hw₂) (hmem hU_mem)).1
  · exact (piecewise_poly_bilin_add_smul hN c (hmem hw₁) (hmem hw₂) (hmem hU_mem)).2

/-- Concrete variational-to-matrix equivalence and bijection with
`FiniteElement.IsGeneralizedEigenpair` for the standard 1D homogeneous-Dirichlet IGA space
(`1 ≤ N`, `1 ≤ p`). -/
theorem igaDirichlet_variational_iff_eigenpair {N p : ℕ} (hN : 1 ≤ N) (hp : 1 ≤ p)
    (lam : ℝ) (U : Fin (N + p - 2) → ℝ) :
    ((∀ w ∈ approxSubspace (igaDirichletBasis1D N p),
        energyBilin1D w (basisExpansion (igaDirichletBasis1D N p) U) =
          lam * l2Bilin1D w (basisExpansion (igaDirichletBasis1D N p) U)) ↔
      igaDirichletStiffness1D N p *ᵥ U = lam • (igaDirichletMass1D N p *ᵥ U)) ∧
    ((basisExpansion (igaDirichletBasis1D N p) U ≠ 0 ∧
        ∀ w ∈ approxSubspace (igaDirichletBasis1D N p),
          energyBilin1D w (basisExpansion (igaDirichletBasis1D N p) U) =
            lam * l2Bilin1D w (basisExpansion (igaDirichletBasis1D N p) U)) ↔
      FiniteElement.IsGeneralizedEigenpair
        (igaDirichletMass1D N p) (igaDirichletStiffness1D N p) lam U) := by
  have hlin := piecewise_poly_bilin_left hN
    (fun e (j : Fin (N + p - 2)) ↦ BSpline.basisPoly (uniformOpenKnot N p) ((e : ℝ) / N)
      (((e + 1 : ℕ) : ℝ) / N) p (j.1 + 1))
    (fun e he j x hx ↦ igaDirichletBasis1D_eq_basisPoly hN hp he j hx) U
  have h := forall_approxSubspace_eq_iff_mulVec (Φ := igaDirichletBasis1D N p)
    (aF := energyBilin1D) (bF := l2Bilin1D) (lam := lam) (U := U)
    hlin.2.1 hlin.1 hlin.2.2.2 hlin.2.2.1
  rw [← igaDirichletStiffness1D_def, ← igaDirichletMass1D_def] at h
  exact ⟨h.1, h.2 (igaDirichletBasis1D_linearIndependent hN (by omega))⟩

/-- Concrete variational-to-matrix equivalence and bijection with
`FiniteElement.IsGeneralizedEigenpair` for the standard 1D Neumann IGA space (`1 ≤ N`,
`1 ≤ p`). -/
theorem igaNeumann_variational_iff_eigenpair {N p : ℕ} (hN : 1 ≤ N) (hp : 1 ≤ p)
    (lam : ℝ) (U : Fin (N + p) → ℝ) :
    ((∀ w ∈ approxSubspace (igaBasis1D N p),
        energyBilin1D w (basisExpansion (igaBasis1D N p) U) =
          lam * l2Bilin1D w (basisExpansion (igaBasis1D N p) U)) ↔
      igaNeumannStiffness1D N p *ᵥ U = lam • (igaNeumannMass1D N p *ᵥ U)) ∧
    ((basisExpansion (igaBasis1D N p) U ≠ 0 ∧
        ∀ w ∈ approxSubspace (igaBasis1D N p),
          energyBilin1D w (basisExpansion (igaBasis1D N p) U) =
            lam * l2Bilin1D w (basisExpansion (igaBasis1D N p) U)) ↔
      FiniteElement.IsGeneralizedEigenpair
        (igaNeumannMass1D N p) (igaNeumannStiffness1D N p) lam U) := by
  have hlin := piecewise_poly_bilin_left hN
    (fun e (j : Fin (N + p)) ↦ BSpline.basisPoly (uniformOpenKnot N p) ((e : ℝ) / N)
      (((e + 1 : ℕ) : ℝ) / N) p j.1)
    (fun e he j x hx ↦ igaBasis1D_eq_basisPoly hN hp he j hx) U
  have h := forall_approxSubspace_eq_iff_mulVec (Φ := igaBasis1D N p)
    (aF := energyBilin1D) (bF := l2Bilin1D) (lam := lam) (U := U)
    hlin.2.1 hlin.1 hlin.2.2.2 hlin.2.2.1
  rw [← igaNeumannStiffness1D_def, ← igaNeumannMass1D_def] at h
  exact ⟨h.1, h.2 (igaBasis1D_linearIndependent hN)⟩

private lemma contDiffWithinAt_igaDirichletBasis1D_cubic_endpoints {N : ℕ} (hN : 3 ≤ N)
    (j : Fin (N + 3 - 2)) :
    ContDiffWithinAt ℝ 2 (igaDirichletBasis1D N 3 j) (Set.Icc 0 1) 0 ∧
      ContDiffWithinAt ℝ 2 (igaDirichletBasis1D N 3 j) (Set.Icc 0 1) 1 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmem0 : Set.Ico (0 : ℝ) (1 / (N : ℝ)) ∈ nhdsWithin (0 : ℝ) (Set.Icc 0 1) :=
    (nhdsWithin_Icc_eq_nhdsGE (zero_lt_one : (0 : ℝ) < 1)).symm ▸ Ico_mem_nhdsGE (by positivity)
  have hpoly0 (m : Fin (N + 3 - 2)) : ∃ P : ℝ → ℝ, ContDiff ℝ 2 P ∧
      ∀ x ∈ Set.Ico (0 : ℝ) (1 / (N : ℝ)), igaDirichletBasis1D N 3 m x = P x := by
    let P : ℝ → ℝ := fun x ↦
      let t := (N : ℝ) * x
      if m.1 = 0 then 3 * t - (9 / 2) * t ^ 2 + (7 / 4) * t ^ 3
      else if m.1 = 1 then (3 / 2) * t ^ 2 - (11 / 12) * t ^ 3
      else if m.1 = 2 then (1 / 6) * t ^ 3 else 0
    refine ⟨P, ?_, fun x hx ↦ igaDirichletBasis1D_cubic_left_elem hN m hx⟩
    dsimp [P]; split_ifs <;> fun_prop
  obtain ⟨P0, hP0_cd, hP0_eq⟩ := hpoly0 j
  have hcd0 : ContDiffWithinAt ℝ 2 (igaDirichletBasis1D N 3 j) (Set.Icc 0 1) 0 :=
    hP0_cd.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem0 hP0_eq)
      (hP0_eq 0 ⟨le_rfl, by positivity⟩)
  obtain ⟨Pr, hPr_cd, hPr_eq⟩ := hpoly0 (Fin.rev j)
  have hmem1 : Set.Ioc (((N - 1 : ℕ) : ℝ) / N) 1 ∈ nhdsWithin (1 : ℝ) (Set.Icc 0 1) :=
    (nhdsWithin_Icc_eq_nhdsLE (zero_lt_one : (0 : ℝ) < 1)).symm ▸
      Ioc_mem_nhdsLE ((div_lt_one hN0).mpr (by exact_mod_cast (by omega : N - 1 < N)))
  have hNm : ((N - 1 : ℕ) : ℝ) / N = 1 - 1 / N := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, sub_div, div_self hN0.ne']
  have hrev_eq : ∀ y ∈ Set.Ioc (((N - 1 : ℕ) : ℝ) / N) 1,
      igaDirichletBasis1D N 3 j y = Pr (1 - y) := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · rw [sub_self, (igaDirichletBasis1D_endpoints (by omega) (by omega) j).2,
        ← hPr_eq 0 ⟨le_rfl, by positivity⟩,
        (igaDirichletBasis1D_endpoints (by omega) (by omega) (Fin.rev j)).1]
    · have h1y : 1 - y ∈ Set.Ioo (((0 : ℕ) : ℝ) / N) (((0 + 1 : ℕ) : ℝ) / N) :=
        ⟨by simpa only [Nat.cast_zero, zero_div] using sub_pos.mpr hy1,
         by simp only [Nat.cast_one, zero_add]; linarith [hy.1, hNm]⟩
      have hr := igaDirichletBasis1D_cubic_rev (by omega) (by omega) (Fin.rev j) h1y
      rw [Fin.rev_rev, sub_sub_cancel] at hr
      rw [hr, hPr_eq (1 - y) ⟨sub_nonneg.mpr hy.2, by linarith [hy.1, hNm]⟩]
  have h1mem : (1 : ℝ) ∈ Set.Ioc (((N - 1 : ℕ) : ℝ) / N) 1 :=
    ⟨(div_lt_one hN0).mpr (by exact_mod_cast (by omega : N - 1 < N)), le_rfl⟩
  have hcd1 : ContDiffWithinAt ℝ 2 (igaDirichletBasis1D N 3 j) (Set.Icc 0 1) 1 :=
    (hPr_cd.comp (contDiff_const.sub contDiff_id)).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem1 hrev_eq) (hrev_eq 1 h1mem)
  exact ⟨hcd0, hcd1⟩

private lemma contDiffWithinAt_igaBasis1D_quad_endpoints {N : ℕ} (hN : 2 ≤ N) (j : Fin (N + 2)) :
    ContDiffWithinAt ℝ 1 (igaBasis1D N 2 j) (Set.Icc 0 1) 0 ∧
      ContDiffWithinAt ℝ 1 (igaBasis1D N 2 j) (Set.Icc 0 1) 1 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmem0 : Set.Ico (0 : ℝ) (1 / (N : ℝ)) ∈ nhdsWithin (0 : ℝ) (Set.Icc 0 1) :=
    (nhdsWithin_Icc_eq_nhdsGE (zero_lt_one : (0 : ℝ) < 1)).symm ▸ Ico_mem_nhdsGE (by positivity)
  let P0 : ℝ → ℝ := fun x ↦
    let t := (N : ℝ) * x
    if j.1 = 0 then (1 - t) ^ 2 else if j.1 = 1 then 2 * t - (3 / 2) * t ^ 2
    else if j.1 = 2 then (1 / 2) * t ^ 2 else 0
  have hP0_cd : ContDiff ℝ 1 P0 := by dsimp [P0]; split_ifs <;> fun_prop
  have hcd0 : ContDiffWithinAt ℝ 1 (igaBasis1D N 2 j) (Set.Icc 0 1) 0 :=
    hP0_cd.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem0 fun x hx ↦ igaBasis1D_quad_left_elem hN j hx)
      (igaBasis1D_quad_left_elem hN j ⟨le_rfl, by positivity⟩)
  have hmem1 : Set.Icc (((N - 1 : ℕ) : ℝ) / N) 1 ∈ nhdsWithin (1 : ℝ) (Set.Icc 0 1) :=
    (nhdsWithin_Icc_eq_nhdsLE (zero_lt_one : (0 : ℝ) < 1)).symm ▸ Filter.mem_of_superset
      (Ioc_mem_nhdsLE ((div_lt_one hN0).mpr (by exact_mod_cast (by omega : N - 1 < N))))
      Set.Ioc_subset_Icc_self
  let P1 : ℝ → ℝ := fun x ↦
    let t := (N : ℝ) * x - ((N - 1 : ℕ) : ℝ)
    if j.1 = N - 1 then (1 / 2) * (1 - t) ^ 2
    else if j.1 = N then (1 / 2) + t - (3 / 2) * t ^ 2 else if j.1 = N + 1 then t ^ 2 else 0
  have hP1_cd : ContDiff ℝ 1 P1 := by dsimp [P1]; split_ifs <;> fun_prop
  have hcd1 : ContDiffWithinAt ℝ 1 (igaBasis1D N 2 j) (Set.Icc 0 1) 1 :=
    hP1_cd.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem1 fun x hx ↦ igaBasis1D_quad_right_elem hN j hx)
      (igaBasis1D_quad_right_elem hN j
        ⟨(div_le_one hN0).mpr (by exact_mod_cast (by omega : N - 1 ≤ N)), le_rfl⟩)
  exact ⟨hcd0, hcd1⟩

private lemma boundaryDerivForm_subspace_linear {ι : Type*} [Fintype ι] {k : ℕ} {Φ : ι → ℝ → ℝ}
    (hΦ : ∀ j, ContDiffWithinAt ℝ k (Φ j) (Set.Icc 0 1) 0 ∧
      ContDiffWithinAt ℝ k (Φ j) (Set.Icc 0 1) 1) (U : ι → ℝ) :
    (∀ w : ℝ → ℝ,
      boundaryDerivForm k w (basisExpansion Φ U) = ∑ l, U l * boundaryDerivForm k w (Φ l)) ∧
    (∀ c : ℝ, ∀ w₁ ∈ approxSubspace Φ, ∀ w₂ ∈ approxSubspace Φ,
      boundaryDerivForm k (c • w₁ + w₂) (basisExpansion Φ U) =
        c * boundaryDerivForm k w₁ (basisExpansion Φ U) +
          boundaryDerivForm k w₂ (basisExpansion Φ U)) := by
  have hmem {w : ℝ → ℝ} (hw : w ∈ approxSubspace Φ) :
      ContDiffWithinAt ℝ k w (Set.Icc 0 1) 0 ∧ ContDiffWithinAt ℝ k w (Set.Icc 0 1) 1 := by
    rw [approxSubspace_def] at hw
    exact Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ hΦ j)
      ⟨contDiffWithinAt_const, contDiffWithinAt_const⟩
      (fun _ _ _ _ ih₁ ih₂ ↦ ⟨ih₁.1.add ih₂.1, ih₁.2.add ih₂.2⟩)
      (fun c _ _ ih ↦ ⟨contDiffWithinAt_const.mul ih.1, contDiffWithinAt_const.mul ih.2⟩) hw
  have hit_right (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
      (hxΦ : ∀ j, ContDiffWithinAt ℝ k (Φ j) (Set.Icc 0 1) x) :
      iteratedDerivWithin k (basisExpansion Φ U) (Set.Icc 0 1) x =
        ∑ l : ι, U l * iteratedDerivWithin k (Φ l) (Set.Icc 0 1) x := by
    rw [basisExpansion_def, iteratedDerivWithin_fun_sum hx uniqueDiffOn_Icc_zero_one
      (fun l _ ↦ contDiffWithinAt_const.mul (hxΦ l))]
    exact Finset.sum_congr rfl fun l _ ↦ iteratedDerivWithin_const_mul_field (U l) (Φ l)
  have hright (w : ℝ → ℝ) :
      boundaryDerivForm k w (basisExpansion Φ U) = ∑ l, U l * boundaryDerivForm k w (Φ l) := by
    simp only [boundaryDerivForm_def,
      hit_right 0 ⟨le_rfl, zero_le_one⟩ (fun j ↦ (hΦ j).1),
      hit_right 1 ⟨zero_le_one, le_rfl⟩ (fun j ↦ (hΦ j).2),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨hright, fun c w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  have hit_pt (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
      (hw1 : ContDiffWithinAt ℝ k w₁ (Set.Icc 0 1) x)
      (hw2 : ContDiffWithinAt ℝ k w₂ (Set.Icc 0 1) x) :
      iteratedDerivWithin k (c • w₁ + w₂) (Set.Icc 0 1) x =
        c * iteratedDerivWithin k w₁ (Set.Icc 0 1) x +
          iteratedDerivWithin k w₂ (Set.Icc 0 1) x := by
    have h1 := iteratedDerivWithin_add hx uniqueDiffOn_Icc_zero_one (hw1.const_smul c) hw2
    have h2 := iteratedDerivWithin_const_smul hx uniqueDiffOn_Icc_zero_one c hw1
    change iteratedDerivWithin k (c • w₁ + w₂) (Set.Icc 0 1) x =
      iteratedDerivWithin k (c • w₁) (Set.Icc 0 1) x +
        iteratedDerivWithin k w₂ (Set.Icc 0 1) x at h1
    rw [h1, h2, smul_eq_mul]
  rw [boundaryDerivForm_def, boundaryDerivForm_def, boundaryDerivForm_def,
    hit_pt 0 ⟨le_rfl, zero_le_one⟩ (hmem hw₁).1 (hmem hw₂).1,
    hit_pt 1 ⟨zero_le_one, le_rfl⟩ (hmem hw₁).2 (hmem hw₂).2]
  ring

/-- Concrete variational-to-matrix equivalence and bijection with
`FiniteElement.IsGeneralizedEigenpair` for the boundary-penalized $C^2$ cubic Dirichlet problem
(`3 ≤ N`). -/
theorem dirichletPenalized_cubic_variational_iff_eigenpair {N : ℕ} (hN : 3 ≤ N)
    (ηa ηb : ℕ → ℝ) (lam : ℝ) (U : Fin (N + 3 - 2) → ℝ) :
    ((∀ w ∈ approxSubspace (igaDirichletBasis1D N 3),
        dirichletPenalizedA 3 (1 / (N : ℝ)) ηa w (basisExpansion (igaDirichletBasis1D N 3) U) =
          lam * dirichletPenalizedB 3 (1 / (N : ℝ)) ηb w
            (basisExpansion (igaDirichletBasis1D N 3) U)) ↔
      dcIgaDirichletK1D N 3 ηa *ᵥ U = lam • (dcIgaDirichletM1D N 3 ηb *ᵥ U)) ∧
    ((basisExpansion (igaDirichletBasis1D N 3) U ≠ 0 ∧
        ∀ w ∈ approxSubspace (igaDirichletBasis1D N 3),
          dirichletPenalizedA 3 (1 / (N : ℝ)) ηa w (basisExpansion (igaDirichletBasis1D N 3) U) =
            lam * dirichletPenalizedB 3 (1 / (N : ℝ)) ηb w
              (basisExpansion (igaDirichletBasis1D N 3) U)) ↔
      FiniteElement.IsGeneralizedEigenpair
        (dcIgaDirichletM1D N 3 ηb) (dcIgaDirichletK1D N 3 ηa) lam U) := by
  have hlin := piecewise_poly_bilin_left (by omega : 1 ≤ N)
    (fun e (j : Fin (N + 3 - 2)) ↦ BSpline.basisPoly (uniformOpenKnot N 3) ((e : ℝ) / N)
      (((e + 1 : ℕ) : ℝ) / N) 3 (j.1 + 1))
    (fun e he j x hx ↦ igaDirichletBasis1D_eq_basisPoly (by omega) (by omega) he j hx) U
  have hb := boundaryDerivForm_subspace_linear
    (contDiffWithinAt_igaDirichletBasis1D_cubic_endpoints hN) U
  have hA_exp : ∀ k, dirichletPenalizedA 3 (1 / (N : ℝ)) ηa (igaDirichletBasis1D N 3 k)
      (basisExpansion (igaDirichletBasis1D N 3) U) =
      ∑ l, U l * dirichletPenalizedA 3 (1 / (N : ℝ)) ηa
        (igaDirichletBasis1D N 3 k) (igaDirichletBasis1D N 3 l) := fun k ↦ by
    simp only [dirichletPenalizedA_def, dirichletPenaltyOrder_def, show (3 - 1) / 2 = 1 by rfl,
      show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, hlin.2.1 k, hb.1,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hB_exp : ∀ k, dirichletPenalizedB 3 (1 / (N : ℝ)) ηb (igaDirichletBasis1D N 3 k)
      (basisExpansion (igaDirichletBasis1D N 3) U) =
      ∑ l, U l * dirichletPenalizedB 3 (1 / (N : ℝ)) ηb
        (igaDirichletBasis1D N 3 k) (igaDirichletBasis1D N 3 l) := fun k ↦ by
    simp only [dirichletPenalizedB_def, dirichletPenaltyOrder_def, show (3 - 1) / 2 = 1 by rfl,
      show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, hlin.1 k, hb.1,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hA_lin : ∀ c : ℝ, ∀ w₁ ∈ approxSubspace (igaDirichletBasis1D N 3),
      ∀ w₂ ∈ approxSubspace (igaDirichletBasis1D N 3),
      dirichletPenalizedA 3 (1 / (N : ℝ)) ηa (c • w₁ + w₂)
        (basisExpansion (igaDirichletBasis1D N 3) U) =
      c * dirichletPenalizedA 3 (1 / (N : ℝ)) ηa w₁
          (basisExpansion (igaDirichletBasis1D N 3) U) +
        dirichletPenalizedA 3 (1 / (N : ℝ)) ηa w₂
          (basisExpansion (igaDirichletBasis1D N 3) U) := fun c w₁ hw₁ w₂ hw₂ ↦ by
    simp only [dirichletPenalizedA_def, dirichletPenaltyOrder_def, show (3 - 1) / 2 = 1 by rfl,
      show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton,
      hlin.2.2.2 c w₁ hw₁ w₂ hw₂, hb.2 c w₁ hw₁ w₂ hw₂]
    ring
  have hB_lin : ∀ c : ℝ, ∀ w₁ ∈ approxSubspace (igaDirichletBasis1D N 3),
      ∀ w₂ ∈ approxSubspace (igaDirichletBasis1D N 3),
      dirichletPenalizedB 3 (1 / (N : ℝ)) ηb (c • w₁ + w₂)
        (basisExpansion (igaDirichletBasis1D N 3) U) =
      c * dirichletPenalizedB 3 (1 / (N : ℝ)) ηb w₁
          (basisExpansion (igaDirichletBasis1D N 3) U) +
        dirichletPenalizedB 3 (1 / (N : ℝ)) ηb w₂
          (basisExpansion (igaDirichletBasis1D N 3) U) := fun c w₁ hw₁ w₂ hw₂ ↦ by
    simp only [dirichletPenalizedB_def, dirichletPenaltyOrder_def, show (3 - 1) / 2 = 1 by rfl,
      show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton,
      hlin.2.2.1 c w₁ hw₁ w₂ hw₂, hb.2 c w₁ hw₁ w₂ hw₂]
    ring
  have h := forall_approxSubspace_eq_iff_mulVec (Φ := igaDirichletBasis1D N 3) (lam := lam)
    hA_exp hB_exp hA_lin hB_lin
  rw [← dcIgaDirichletK1D_def, ← dcIgaDirichletM1D_def] at h
  exact ⟨h.1, h.2 (igaDirichletBasis1D_linearIndependent (by omega) (by omega))⟩

/-- Concrete variational-to-matrix equivalence and bijection with
`FiniteElement.IsGeneralizedEigenpair` for the boundary-penalized $C^1$ quadratic Neumann problem
(`2 ≤ N`). -/
theorem neumannPenalized_quad_variational_iff_eigenpair {N : ℕ} (hN : 2 ≤ N)
    (ηa ηb : ℕ → ℝ) (lam : ℝ) (U : Fin (N + 2) → ℝ) :
    ((∀ w ∈ approxSubspace (igaBasis1D N 2),
        neumannPenalizedA 2 (1 / (N : ℝ)) ηa w (basisExpansion (igaBasis1D N 2) U) =
          lam * neumannPenalizedB 2 (1 / (N : ℝ)) ηb w (basisExpansion (igaBasis1D N 2) U)) ↔
      dcIgaNeumannK1D N 2 ηa *ᵥ U = lam • (dcIgaNeumannM1D N 2 ηb *ᵥ U)) ∧
    ((basisExpansion (igaBasis1D N 2) U ≠ 0 ∧
        ∀ w ∈ approxSubspace (igaBasis1D N 2),
          neumannPenalizedA 2 (1 / (N : ℝ)) ηa w (basisExpansion (igaBasis1D N 2) U) =
            lam * neumannPenalizedB 2 (1 / (N : ℝ)) ηb w (basisExpansion (igaBasis1D N 2) U)) ↔
      FiniteElement.IsGeneralizedEigenpair
        (dcIgaNeumannM1D N 2 ηb) (dcIgaNeumannK1D N 2 ηa) lam U) := by
  have hlin := piecewise_poly_bilin_left (by omega : 1 ≤ N)
    (fun e (j : Fin (N + 2)) ↦ BSpline.basisPoly (uniformOpenKnot N 2) ((e : ℝ) / N)
      (((e + 1 : ℕ) : ℝ) / N) 2 j.1)
    (fun e he j x hx ↦ igaBasis1D_eq_basisPoly (by omega) (by omega) he j hx) U
  have hb := boundaryDerivForm_subspace_linear (contDiffWithinAt_igaBasis1D_quad_endpoints hN) U
  have hA_exp : ∀ k, neumannPenalizedA 2 (1 / (N : ℝ)) ηa (igaBasis1D N 2 k)
      (basisExpansion (igaBasis1D N 2) U) =
      ∑ l, U l * neumannPenalizedA 2 (1 / (N : ℝ)) ηa (igaBasis1D N 2 k) (igaBasis1D N 2 l) :=
    fun k ↦ by
      simp only [neumannPenalizedA_def, neumannPenaltyOrder_def, show 2 / 2 = 1 by rfl,
        show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, show 2 * 1 - 1 = 1 by rfl,
        hlin.2.1 k, hb.1, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hB_exp : ∀ k, neumannPenalizedB 2 (1 / (N : ℝ)) ηb (igaBasis1D N 2 k)
      (basisExpansion (igaBasis1D N 2) U) =
      ∑ l, U l * neumannPenalizedB 2 (1 / (N : ℝ)) ηb (igaBasis1D N 2 k) (igaBasis1D N 2 l) :=
    fun k ↦ by
      simp only [neumannPenalizedB_def, neumannPenaltyOrder_def, show 2 / 2 = 1 by rfl,
        show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, show 2 * 1 - 1 = 1 by rfl,
        hlin.1 k, hb.1, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hA_lin : ∀ c : ℝ, ∀ w₁ ∈ approxSubspace (igaBasis1D N 2),
      ∀ w₂ ∈ approxSubspace (igaBasis1D N 2),
      neumannPenalizedA 2 (1 / (N : ℝ)) ηa (c • w₁ + w₂) (basisExpansion (igaBasis1D N 2) U) =
      c * neumannPenalizedA 2 (1 / (N : ℝ)) ηa w₁ (basisExpansion (igaBasis1D N 2) U) +
        neumannPenalizedA 2 (1 / (N : ℝ)) ηa w₂ (basisExpansion (igaBasis1D N 2) U) :=
    fun c w₁ hw₁ w₂ hw₂ ↦ by
      simp only [neumannPenalizedA_def, neumannPenaltyOrder_def, show 2 / 2 = 1 by rfl,
        show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, show 2 * 1 - 1 = 1 by rfl,
        hlin.2.2.2 c w₁ hw₁ w₂ hw₂, hb.2 c w₁ hw₁ w₂ hw₂]
      ring
  have hB_lin : ∀ c : ℝ, ∀ w₁ ∈ approxSubspace (igaBasis1D N 2),
      ∀ w₂ ∈ approxSubspace (igaBasis1D N 2),
      neumannPenalizedB 2 (1 / (N : ℝ)) ηb (c • w₁ + w₂) (basisExpansion (igaBasis1D N 2) U) =
      c * neumannPenalizedB 2 (1 / (N : ℝ)) ηb w₁ (basisExpansion (igaBasis1D N 2) U) +
        neumannPenalizedB 2 (1 / (N : ℝ)) ηb w₂ (basisExpansion (igaBasis1D N 2) U) :=
    fun c w₁ hw₁ w₂ hw₂ ↦ by
      simp only [neumannPenalizedB_def, neumannPenaltyOrder_def, show 2 / 2 = 1 by rfl,
        show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, show 2 * 1 - 1 = 1 by rfl,
        hlin.2.2.1 c w₁ hw₁ w₂ hw₂, hb.2 c w₁ hw₁ w₂ hw₂]
      ring
  have h := forall_approxSubspace_eq_iff_mulVec (Φ := igaBasis1D N 2) (lam := lam)
    hA_exp hB_exp hA_lin hB_lin
  rw [← dcIgaNeumannK1D_def, ← dcIgaNeumannM1D_def] at h
  exact ⟨h.1, h.2 (igaBasis1D_linearIndependent (by omega))⟩

private lemma approxSubspace_exists_basisExpansion {ι : Type*} [Fintype ι] {Φ : ι → ℝ → ℝ}
    {w : ℝ → ℝ} (hw : w ∈ approxSubspace Φ) : ∃ W : ι → ℝ, w = basisExpansion Φ W := by
  rw [approxSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨W, hW⟩ := hw
  exact ⟨W, funext fun x ↦ by simpa [basisExpansion_apply, smul_eq_mul] using (congrFun hW x).symm⟩

private lemma basisExpansion_sub_subspace {ι : Type*} [Fintype ι] {Φ : ι → ℝ → ℝ}
    {N : ℕ} (hN : 1 ≤ N) (P : ℕ → ι → Polynomial ℝ)
    (hP : ∀ e < N, ∀ j, ∀ x ∈ Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N),
      Φ j x = (P e j).eval x)
    (bilin : (ℝ → ℝ) → (ℝ → ℝ) → ℝ)
    (hbilin : bilin = l2Bilin1D ∨ bilin = energyBilin1D)
    (W U : ι → ℝ) :
    bilin (basisExpansion Φ W) (basisExpansion Φ U) = W ⬝ᵥ (galerkinMatrix bilin Φ *ᵥ U) := by
  classical
  have hlin := piecewise_poly_bilin_left hN P hP U
  have hexp : ∀ k, bilin (Φ k) (basisExpansion Φ U) = ∑ l, U l * bilin (Φ k) (Φ l) := by
    rcases hbilin with rfl | rfl <;> [exact hlin.1; exact hlin.2.1]
  have hs : ∀ s : Finset ι,
      bilin (fun x ↦ ∑ k ∈ s, W k * Φ k x) (basisExpansion Φ U) =
        ∑ k ∈ s, W k * bilin (Φ k) (basisExpansion Φ U) := by
    have hmem {w : ℝ → ℝ} (hw : w ∈ approxSubspace Φ) : ∀ e < N, ∃ Q : Polynomial ℝ,
        ∀ x ∈ Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N), w x = Q.eval x := by
      rw [approxSubspace_def] at hw
      refine Submodule.span_induction (fun _ ⟨j, hj⟩ e he ↦ ⟨P e j, fun x hx ↦ hj ▸ hP e he j x hx⟩)
        (fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩) (fun u y _ _ ihu ihy e he ↦ ?_)
        (fun a u _ ihu e he ↦ ?_) hw
      · obtain ⟨Qu, hu⟩ := ihu e he; obtain ⟨Qy, hy⟩ := ihy e he
        exact ⟨Qu + Qy, fun x hx ↦ by simp [hu x hx, hy x hx]⟩
      · obtain ⟨Qu, hu⟩ := ihu e he
        exact ⟨Polynomial.C a * Qu, fun x hx ↦ by simp [hu x hx]⟩
    have hU_mem : basisExpansion Φ U ∈ approxSubspace Φ := by
      rw [approxSubspace_def, show basisExpansion Φ U = ∑ l, U l • Φ l from
        funext fun x ↦ by simp [basisExpansion_apply]]
      exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    intro s; induction s using Finset.induction with
    | empty =>
      rcases hbilin with rfl | rfl <;> simp [l2Bilin1D_def, energyBilin1D_def]
    | @insert a t hat ih =>
      have ht_mem : (fun x ↦ ∑ k ∈ t, W k * Φ k x) ∈ approxSubspace Φ := by
        rw [approxSubspace_def, show (fun x ↦ ∑ k ∈ t, W k * Φ k x) = ∑ k ∈ t, W k • Φ k from
          funext fun x ↦ by simp [smul_eq_mul]]
        exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      have hstep := piecewise_poly_bilin_add_smul hN (W a)
        (fun e he ↦ ⟨P e a, hP e he a⟩) (hmem ht_mem) (hmem hU_mem)
      have hB : bilin (W a • Φ a + fun x ↦ ∑ k ∈ t, W k * Φ k x) (basisExpansion Φ U) =
          W a * bilin (Φ a) (basisExpansion Φ U) +
            bilin (fun x ↦ ∑ k ∈ t, W k * Φ k x) (basisExpansion Φ U) := by
        rcases hbilin with rfl | rfl <;> [exact hstep.1; exact hstep.2]
      rw [show (W a • Φ a + fun x ↦ ∑ k ∈ t, W k * Φ k x) =
          fun x ↦ ∑ k ∈ insert a t, W k * Φ k x from funext fun x ↦ by
        simp [Finset.sum_insert hat, smul_eq_mul]] at hB
      rw [hB, ih, Finset.sum_insert hat]
  rw [basisExpansion_def, hs Finset.univ, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hexp k, Matrix.mulVec, dotProduct]
  congr 1; exact Finset.sum_congr rfl fun l _ ↦ by simp [galerkinMatrix_apply, mul_comm]

/-- Constrained infinite-penalty variational eigenpairs for $C^2$ cubic Dirichlet splines (`4 ≤ N`):
lifting `case1Eigenvector (N - 1) c j` via `cubicReductionMatrix N` produces a nonzero function
$u_h \in V^h_3$ satisfying $s^{(2)}(u_h, u_h) = 0$ and solving the penalized variational problem
$\tilde a(w, u_h) = \lambda^h_j \tilde b(w, u_h)$ for every $w \in V^h_3$ with $s^{(2)}(w, w) = 0$,
independently of the penalty weights $\eta_a, \eta_b$. -/
theorem cubicReduced_variational_eigenpair {N : ℕ} (hN : 4 ≤ N) (ηa ηb : ℕ → ℝ)
    {c : ℝ} (hc : c ≠ 0) (j : Fin (N - 1)) :
    let e : Fin (N + 1) ≃ Fin (N + 3 - 2) := finCongr (by omega)
    let U : Fin (N + 3 - 2) → ℝ := (cubicReductionMatrix N *ᵥ case1Eigenvector (N - 1) c j) ∘ e.symm
    let uh : ℝ → ℝ := basisExpansion (igaDirichletBasis1D N 3) U
    uh ∈ approxSubspace (igaDirichletBasis1D N 3) ∧ uh ≠ 0 ∧ boundaryDerivForm 2 uh uh = 0 ∧
      ∀ w ∈ approxSubspace (igaDirichletBasis1D N 3), boundaryDerivForm 2 w w = 0 →
        dirichletPenalizedA 3 (1 / (N : ℝ)) ηa w uh =
          cubicReducedEigenvalue N j * dirichletPenalizedB 3 (1 / (N : ℝ)) ηb w uh := by
  intro e U uh
  have huh_mem : uh ∈ approxSubspace (igaDirichletBasis1D N 3) := by
    rw [approxSubspace_def, show uh = ∑ l, U l • igaDirichletBasis1D N 3 l from
      funext fun x ↦ by simp [uh, basisExpansion_apply]]
    exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hU_mem : U ∘ e ∈ LinearMap.range (cubicReductionMatrix N).mulVecLin :=
    ⟨case1Eigenvector (N - 1) c j, by ext k; simp [U]⟩
  have hU_ne : U ≠ 0 := fun h0 ↦ by
    have hvec : (cubicReductionMatrix N *ᵥ case1Eigenvector (N - 1) c j) =
        cubicReductionMatrix N *ᵥ 0 := by
      rw [Matrix.mulVec_zero]; ext k; simpa [U] using congrFun h0 (e k)
    have hcase0 := cubicReductionMatrix_injective N hvec
    have hne := (FiniteElement.isGeneralizedEigenpair_iff _ _ _ _).mp
      (cubicReduced_analytical_eigenpairs (by omega : 2 ≤ N) hc j) |>.1
    exact hne hcase0
  have huh_ne : uh ≠ 0 := fun h0 ↦ hU_ne (funext
    (Fintype.linearIndependent_iff.mp (igaDirichletBasis1D_linearIndependent (by omega) (by omega))
      U (funext fun x ↦ by simpa [uh, basisExpansion_apply, smul_eq_mul] using congrFun h0 x)))
  have hU_bd : 3 * U ⟨0, by omega⟩ - U ⟨1, by omega⟩ = 0 ∧
      3 * U ⟨N, by omega⟩ - U ⟨N - 1, by omega⟩ = 0 := by
    have h := (mem_range_cubicReductionMatrix_iff (by omega : 2 ≤ N) (U ∘ e)).mp hU_mem
    simpa [Function.comp_apply, e] using h
  have huh_bd : boundaryDerivForm 2 uh uh = 0 :=
    (boundaryDerivForm_two_basisExpansion_cubic_eq_zero_iff (by omega) U).mpr hU_bd
  refine ⟨huh_mem, huh_ne, huh_bd, fun w hw hwb ↦ ?_⟩
  obtain ⟨W, rfl⟩ := approxSubspace_exists_basisExpansion hw
  have hW_bd := (boundaryDerivForm_two_basisExpansion_cubic_eq_zero_iff (by omega) W).mp hwb
  have hW_mem : W ∘ e ∈ LinearMap.range (cubicReductionMatrix N).mulVecLin :=
    (mem_range_cubicReductionMatrix_iff (by omega : 2 ≤ N) (W ∘ e)).mpr
      (by simpa [Function.comp_apply, e] using hW_bd)
  obtain ⟨V, hV⟩ := hW_mem
  have hbd_zero (u : ℝ → ℝ) : boundaryDerivForm 2 u uh = 0 := by
    have hu0 := iteratedDerivWithin_two_basisExpansion_cubic_zero (by omega : 3 ≤ N) U
    have hu1 := iteratedDerivWithin_two_basisExpansion_cubic_one (by omega : 3 ≤ N) U
    rw [hU_bd.1, mul_zero] at hu0; rw [hU_bd.2, mul_zero] at hu1
    simp [boundaryDerivForm_def, uh, hu0, hu1]
  rw [dirichletPenalizedA_def, dirichletPenalizedB_def, dirichletPenaltyOrder_def,
    show (3 - 1) / 2 = 1 by rfl, show Finset.Icc 1 1 = {1} by decide,
    Finset.sum_singleton, Finset.sum_singleton]
  simp_rw [hbd_zero, mul_zero, add_zero]
  have heK := basisExpansion_sub_subspace (by omega : 1 ≤ N)
    (fun e' (j' : Fin (N + 3 - 2)) ↦ BSpline.basisPoly (uniformOpenKnot N 3) ((e' : ℝ) / N)
      (((e' + 1 : ℕ) : ℝ) / N) 3 (j'.1 + 1))
    (fun e' he' j' x hx ↦ igaDirichletBasis1D_eq_basisPoly (by omega) (by omega) he' j' hx)
    energyBilin1D (Or.inr rfl) W U
  have heM := basisExpansion_sub_subspace (by omega : 1 ≤ N)
    (fun e' (j' : Fin (N + 3 - 2)) ↦ BSpline.basisPoly (uniformOpenKnot N 3) ((e' : ℝ) / N)
      (((e' + 1 : ℕ) : ℝ) / N) 3 (j'.1 + 1))
    (fun e' he' j' x hx ↦ igaDirichletBasis1D_eq_basisPoly (by omega) (by omega) he' j' hx)
    l2Bilin1D (Or.inl rfl) W U
  rw [← igaDirichletStiffness1D_def] at heK; rw [← igaDirichletMass1D_def] at heM
  rw [heK, heM]
  have hdot (A : Matrix (Fin (N + 3 - 2)) (Fin (N + 3 - 2)) ℝ) :
      W ⬝ᵥ (A *ᵥ U) = V ⬝ᵥ (FiniteElement.congruenceMatrix (cubicReductionMatrix N)
        (A.submatrix e e) *ᵥ case1Eigenvector (N - 1) c j) := by
    have hW' : W ∘ e = cubicReductionMatrix N *ᵥ V := hV.symm
    have hU' : U ∘ e = cubicReductionMatrix N *ᵥ case1Eigenvector (N - 1) c j := by
      ext k; rw [Function.comp_apply]; simp [U]
    have hsub : W ⬝ᵥ (A *ᵥ U) = (W ∘ e) ⬝ᵥ ((A.submatrix e e) *ᵥ (U ∘ e)) := by
      rw [dotProduct, dotProduct, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Function.comp_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
        ← Equiv.sum_comp e]
      rfl
    rw [hsub, hW', hU', FiniteElement.congruenceMatrix_def, ← Matrix.vecMul_transpose,
      Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, ← Matrix.mul_assoc]
  rw [hdot (igaDirichletStiffness1D N 3), hdot (igaDirichletMass1D N 3)]
  have heig := (FiniteElement.isGeneralizedEigenpair_iff _ _ _ _).mp
    (cubicReduced_igaDirichlet_eigenpairs hN hc j) |>.2
  have hcast_e : Fin.cast (by omega : N + 1 = N + 3 - 2) = e := rfl
  rw [← hcast_e, heig, dotProduct_smul, smul_eq_mul]

/-- Constrained infinite-penalty variational eigenpairs for $C^1$ quadratic Neumann splines
(`2 ≤ N`): lifting `case2Eigenvector N c j` via `quadReductionMatrix N` produces a nonzero
function $u_h \in V^h_2$ satisfying $s^{(1)}(u_h, u_h) = 0$ and solving $\hat a(w, u_h) =
\lambda^h_{j+1} \hat b(w, u_h)$ for every $w \in V^h_2$ with $s^{(1)}(w, w) = 0$. -/
theorem quadReduced_variational_eigenpair {N : ℕ} (hN : 2 ≤ N) (ηa ηb : ℕ → ℝ)
    {c : ℝ} (hc : c ≠ 0) (j : Fin N) :
    let U : Fin (N + 2) → ℝ := quadReductionMatrix N *ᵥ case2Eigenvector N c j
    let uh : ℝ → ℝ := basisExpansion (igaBasis1D N 2) U
    uh ∈ approxSubspace (igaBasis1D N 2) ∧ uh ≠ 0 ∧ boundaryDerivForm 1 uh uh = 0 ∧
      ∀ w ∈ approxSubspace (igaBasis1D N 2), boundaryDerivForm 1 w w = 0 →
        neumannPenalizedA 2 (1 / (N : ℝ)) ηa w uh =
          quadReducedEigenvalue N j * neumannPenalizedB 2 (1 / (N : ℝ)) ηb w uh := by
  intro U uh
  have huh_mem : uh ∈ approxSubspace (igaBasis1D N 2) := by
    rw [approxSubspace_def, show uh = ∑ l, U l • igaBasis1D N 2 l from
      funext fun x ↦ by simp [uh, basisExpansion_apply]]
    exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hU_mem : U ∈ LinearMap.range (quadReductionMatrix N).mulVecLin :=
    ⟨case2Eigenvector N c j, rfl⟩
  have hU_ne : U ≠ 0 := fun h0 ↦ by
    have hvec : quadReductionMatrix N *ᵥ case2Eigenvector N c j =
        quadReductionMatrix N *ᵥ 0 := by
      rw [Matrix.mulVec_zero]; exact h0
    have hcase0 := quadReductionMatrix_injective N hvec
    have hne := (FiniteElement.isGeneralizedEigenpair_iff _ _ _ _).mp
      (quadReduced_analytical_eigenpairs hN hc j) |>.1
    exact hne hcase0
  have huh_ne : uh ≠ 0 := fun h0 ↦ hU_ne (funext
    (Fintype.linearIndependent_iff.mp (igaBasis1D_linearIndependent (by omega)) U
      (funext fun x ↦ by simpa [uh, basisExpansion_apply, smul_eq_mul] using congrFun h0 x)))
  have hU_bd : U ⟨0, by omega⟩ - U ⟨1, by omega⟩ = 0 ∧
      U ⟨N + 1, by omega⟩ - U ⟨N, by omega⟩ = 0 :=
    (mem_range_quadReductionMatrix_iff (by omega : 1 ≤ N) U).mp hU_mem
  have huh_bd : boundaryDerivForm 1 uh uh = 0 :=
    (boundaryDerivForm_one_basisExpansion_quad_eq_zero_iff hN U).mpr hU_bd
  refine ⟨huh_mem, huh_ne, huh_bd, fun w hw hwb ↦ ?_⟩
  obtain ⟨W, rfl⟩ := approxSubspace_exists_basisExpansion hw
  have hW_bd := (boundaryDerivForm_one_basisExpansion_quad_eq_zero_iff hN W).mp hwb
  obtain ⟨V, hV⟩ := (mem_range_quadReductionMatrix_iff (by omega : 1 ≤ N) W).mpr hW_bd
  have hbd_zero (u : ℝ → ℝ) : boundaryDerivForm 1 u uh = 0 := by
    have hu0 := iteratedDerivWithin_one_basisExpansion_quad_zero hN U
    have hu1 := iteratedDerivWithin_one_basisExpansion_quad_one hN U
    rw [hU_bd.1, mul_zero] at hu0; rw [hU_bd.2, mul_zero] at hu1
    simp [boundaryDerivForm_def, uh, hu0, hu1]
  rw [neumannPenalizedA_def, neumannPenalizedB_def, neumannPenaltyOrder_def,
    show 2 / 2 = 1 by rfl, show Finset.Icc 1 1 = {1} by decide,
    Finset.sum_singleton, Finset.sum_singleton, show 2 * 1 - 1 = 1 by rfl]
  simp_rw [hbd_zero, mul_zero, add_zero]
  have heK := basisExpansion_sub_subspace (by omega : 1 ≤ N)
    (fun e' (j' : Fin (N + 2)) ↦ BSpline.basisPoly (uniformOpenKnot N 2) ((e' : ℝ) / N)
      (((e' + 1 : ℕ) : ℝ) / N) 2 j'.1)
    (fun e' he' j' x hx ↦ igaBasis1D_eq_basisPoly (by omega) (by omega) he' j' hx)
    energyBilin1D (Or.inr rfl) W U
  have heM := basisExpansion_sub_subspace (by omega : 1 ≤ N)
    (fun e' (j' : Fin (N + 2)) ↦ BSpline.basisPoly (uniformOpenKnot N 2) ((e' : ℝ) / N)
      (((e' + 1 : ℕ) : ℝ) / N) 2 j'.1)
    (fun e' he' j' x hx ↦ igaBasis1D_eq_basisPoly (by omega) (by omega) he' j' hx)
    l2Bilin1D (Or.inl rfl) W U
  rw [← igaNeumannStiffness1D_def] at heK; rw [← igaNeumannMass1D_def] at heM
  rw [heK, heM]
  have hdot (A : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) :
      W ⬝ᵥ (A *ᵥ U) = V ⬝ᵥ (FiniteElement.congruenceMatrix (quadReductionMatrix N) A *ᵥ
        case2Eigenvector N c j) := by
    have hV' : W = quadReductionMatrix N *ᵥ V := by simpa using hV.symm
    rw [hV', FiniteElement.congruenceMatrix_def, ← Matrix.vecMul_transpose,
      Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, ← Matrix.mul_assoc]
  rw [hdot (igaNeumannStiffness1D N 2), hdot (igaNeumannMass1D N 2)]
  have heig := (FiniteElement.isGeneralizedEigenpair_iff _ _ _ _).mp
    (quadReduced_igaNeumann_eigenpairs hN hc j) |>.2
  rw [heig, dotProduct_smul, smul_eq_mul]

/-! ### 3. 2D Variational Consistency and 2D/3D Kronecker Analytical Eigenpairs -/

private lemma partialDeriv_contDiffOn_unitSquare {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) :
    ContinuousOn (fun xy : ℝ × ℝ ↦ derivWithin (fun t ↦ w (t, xy.2)) (Set.Icc 0 1) xy.1)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (fun xy : ℝ × ℝ ↦ derivWithin (fun t ↦ w (xy.1, t)) (Set.Icc 0 1) xy.2)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  let S : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  have hS_uniq : UniqueDiffOn ℝ S := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
  have hfd : ContinuousOn (fderivWithin ℝ w S) S := hw.continuousOn_fderivWithin hS_uniq le_rfl
  have heq_x : Set.EqOn (fun xy : ℝ × ℝ ↦ derivWithin (fun t ↦ w (t, xy.2)) (Set.Icc 0 1) xy.1)
      (fun xy : ℝ × ℝ ↦ fderivWithin ℝ w S xy (1, 0)) S := fun xy hxy ↦ by
    have hwf : HasFDerivWithinAt w (fderivWithin ℝ w S xy) S xy :=
      ((hw xy hxy).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    have hfx := ((hasDerivAt_id' xy.1).hasFDerivAt.prodMk
      (hasDerivAt_const xy.1 xy.2).hasFDerivAt).hasFDerivWithinAt (s := Set.Icc 0 1)
    have hcomp := hwf.comp xy.1 hfx (fun t ht ↦ Set.mk_mem_prod ht hxy.2)
    simpa [Function.comp_def] using
      hcomp.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one xy.1 hxy.1)
  have heq_y : Set.EqOn (fun xy : ℝ × ℝ ↦ derivWithin (fun t ↦ w (xy.1, t)) (Set.Icc 0 1) xy.2)
      (fun xy : ℝ × ℝ ↦ fderivWithin ℝ w S xy (0, 1)) S := fun xy hxy ↦ by
    have hwf : HasFDerivWithinAt w (fderivWithin ℝ w S xy) S xy :=
      ((hw xy hxy).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    have hfy := ((hasDerivAt_const xy.2 xy.1).hasFDerivAt.prodMk
      (hasDerivAt_id' xy.2).hasFDerivAt).hasFDerivWithinAt (s := Set.Icc 0 1)
    have hcomp := hwf.comp xy.2 hfy (fun t ht ↦ Set.mk_mem_prod hxy.1 ht)
    simpa [Function.comp_def] using
      hcomp.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one xy.2 hxy.2)
  exact ⟨(hfd.clm_apply continuousOn_const).congr heq_x,
    (hfd.clm_apply continuousOn_const).congr heq_y⟩

private lemma intervalIntegral_swap_unit {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun xy : ℝ × ℝ ↦ g xy.1 xy.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g x y) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, g x y := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 1)
  have hint_prod : MeasureTheory.Integrable (Function.uncurry g)
      ((MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)).prod μ) := by
    have hint_Icc : MeasureTheory.IntegrableOn (Function.uncurry g) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hint_Ioc : MeasureTheory.IntegrableOn (Function.uncurry g) (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1)
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      hint_Icc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [Set.uIoc_of_le zero_le_one]
    change MeasureTheory.Integrable (Function.uncurry g) (μ.prod μ)
    rw [show μ.prod μ = (MeasureTheory.volume.prod MeasureTheory.volume).restrict
        (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1) from MeasureTheory.Measure.prod_restrict _ _]
    exact hint_Ioc
  have hsw := MeasureTheory.intervalIntegral_integral_swap hint_prod
  simpa only [μ, intervalIntegral.integral_of_le zero_le_one] using hsw

private lemma continuousOn_intervalIntegral_unit {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun xy : ℝ × ℝ ↦ g xy.1 xy.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) :
    ContinuousOn (fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, g x y) (Set.Icc 0 1) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  refine MeasureTheory.continuousOn_of_dominated (μ := MeasureTheory.volume.restrict (Set.Ioc 0 1))
    (bound := fun _ ↦ C) (fun x hx ↦ ?_) (fun x hx ↦ ?_) ?_ ?_
  · exact ((hg.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy ↦ ⟨hx, hy⟩)).aestronglyMeasurable measurableSet_Icc).mono_measure
      (MeasureTheory.Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with y hy
    exact hC (x, y) ⟨hx, Set.Ioc_subset_Icc_self hy⟩
  · exact MeasureTheory.integrableOn_const
      ((MeasureTheory.measure_mono Set.Ioc_subset_Icc_self).trans_lt
        isCompact_Icc.measure_lt_top).ne
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with y hy
    exact hg.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx ↦ ⟨hx, Set.Ioc_subset_Icc_self hy⟩)

/-- Weak 2D Dirichlet variational formulation $a(w, u_{j+1, k+1}) =
\lambda_{j+1, k+1}\,b(w, u_{j+1, k+1})$ for any $C^1$ function $w$ on $[0, 1]^2$ vanishing on
$\partial([0, 1]^2)$. -/
theorem energyBilin2D_dirichletEigenfun2D_right {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hw_tb : ∀ x ∈ Set.Icc (0 : ℝ) 1, w (x, 0) = 0 ∧ w (x, 1) = 0)
    (hw_lr : ∀ y ∈ Set.Icc (0 : ℝ) 1, w (0, y) = 0 ∧ w (1, y) = 0) (j k : ℕ) :
    energyBilin2D w (dirichletEigenfun2D j k) =
      dirichletEigenvalue2D j k * l2Bilin2D w (dirichletEigenfun2D j k) := by
  let sj := MeasureTheory.dirichletSineFun j
  let sk := MeasureTheory.dirichletSineFun k
  have hfac (x y : ℝ) : dirichletEigenfun2D j k (x, y) = sj x * sk y :=
    (dirichletEigenfun2D_factorization j k (x, y)).1
  have hd_x (x y : ℝ) : derivWithin (fun t ↦ dirichletEigenfun2D j k (t, y)) (Set.Icc 0 1) x =
      derivWithin sj (Set.Icc 0 1) x * sk y := by
    simp_rw [hfac]; exact derivWithin_mul_const_field (sk y)
  have hd_y (x y : ℝ) : derivWithin (fun t ↦ dirichletEigenfun2D j k (x, t)) (Set.Icc 0 1) y =
      sj x * derivWithin sk (Set.Icc 0 1) y := by
    simp_rw [hfac]; exact derivWithin_const_mul_field (sj x)
  have hsj_cd : ContDiffOn ℝ 1 sj (Set.Icc 0 1) := by
    dsimp [sj]; rw [funext (MeasureTheory.dirichletSineFun_def j)]; fun_prop
  have hsk_cd : ContDiffOn ℝ 1 sk (Set.Icc 0 1) := by
    dsimp [sk]; rw [funext (MeasureTheory.dirichletSineFun_def k)]; fun_prop
  have hdx_cont := (partialDeriv_contDiffOn_unitSquare hw).1
  have hdy_cont := (partialDeriv_contDiffOn_unitSquare hw).2
  have hfst : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := continuousOn_fst
  have hsnd : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := continuousOn_snd
  have hfx_cont : ContinuousOn (fun xy : ℝ × ℝ ↦
      derivWithin (fun t ↦ w (t, xy.2)) (Set.Icc 0 1) xy.1 *
        (derivWithin sj (Set.Icc 0 1) xy.1 * sk xy.2)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    hdx_cont.mul (((hsj_cd.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl).comp
      hfst (fun _ h ↦ h.1)).mul
      ((MeasureTheory.continuous_dirichletSineFun k).continuousOn.comp hsnd (fun _ h ↦ h.2)))
  have hfy_cont : ContinuousOn (fun xy : ℝ × ℝ ↦
      derivWithin (fun t ↦ w (xy.1, t)) (Set.Icc 0 1) xy.2 *
        (sj xy.1 * derivWithin sk (Set.Icc 0 1) xy.2)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    hdy_cont.mul (((MeasureTheory.continuous_dirichletSineFun j).continuousOn.comp
      hfst (fun _ h ↦ h.1)).mul
      ((hsk_cd.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl).comp
        hsnd (fun _ h ↦ h.2)))
  have hi_x (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : IntervalIntegrable (fun y ↦
      derivWithin (fun t ↦ w (t, y)) (Set.Icc 0 1) x *
        (derivWithin sj (Set.Icc 0 1) x * sk y)) MeasureTheory.volume 0 1 :=
    (hfx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy ↦ ⟨hx, hy⟩)).intervalIntegrable_of_Icc zero_le_one
  have hi_y (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : IntervalIntegrable (fun y ↦
      derivWithin (fun t ↦ w (x, t)) (Set.Icc 0 1) y *
        (sj x * derivWithin sk (Set.Icc 0 1) y)) MeasureTheory.volume 0 1 :=
    (hfy_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy ↦ ⟨hx, hy⟩)).intervalIntegrable_of_Icc zero_le_one
  have hsplit : energyBilin2D w (dirichletEigenfun2D j k) =
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        derivWithin (fun t ↦ w (t, y)) (Set.Icc 0 1) x *
          (derivWithin sj (Set.Icc 0 1) x * sk y)) +
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        derivWithin (fun t ↦ w (x, t)) (Set.Icc 0 1) y *
          (sj x * derivWithin sk (Set.Icc 0 1) y)) := by
    rw [energyBilin2D_def]
    simp_rw [hd_x, hd_y]
    have hx_split : Set.EqOn
        (fun x ↦ ∫ y in (0 : ℝ)..1,
          derivWithin (fun t ↦ w (t, y)) (Set.Icc 0 1) x * (derivWithin sj (Set.Icc 0 1) x * sk y) +
          derivWithin (fun t ↦ w (x, t)) (Set.Icc 0 1) y * (sj x * derivWithin sk (Set.Icc 0 1) y))
        (fun x ↦ (∫ y in (0 : ℝ)..1,
          derivWithin (fun t ↦ w (t, y)) (Set.Icc 0 1) x *
            (derivWithin sj (Set.Icc 0 1) x * sk y)) +
          (∫ y in (0 : ℝ)..1,
          derivWithin (fun t ↦ w (x, t)) (Set.Icc 0 1) y *
            (sj x * derivWithin sk (Set.Icc 0 1) y)))
        (Set.uIcc 0 1) := fun x hx ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact intervalIntegral.integral_add (hi_x x hx) (hi_y x hx)
    rw [intervalIntegral.integral_congr hx_split]
    have hc1 := continuousOn_intervalIntegral_unit (g := fun x y ↦
      derivWithin (fun t ↦ w (t, y)) (Set.Icc 0 1) x *
        (derivWithin sj (Set.Icc 0 1) x * sk y)) hfx_cont
    have hc2 := continuousOn_intervalIntegral_unit (g := fun x y ↦
      derivWithin (fun t ↦ w (x, t)) (Set.Icc 0 1) y *
        (sj x * derivWithin sk (Set.Icc 0 1) y)) hfy_cont
    exact intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc zero_le_one)
      (hc2.intervalIntegrable_of_Icc zero_le_one)
  have hx_term : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      derivWithin (fun t ↦ w (t, y)) (Set.Icc 0 1) x *
        (derivWithin sj (Set.Icc 0 1) x * sk y)) =
      MeasureTheory.dirichletEigenvalue j * l2Bilin2D w (dirichletEigenfun2D j k) := by
    rw [intervalIntegral_swap_unit hfx_cont]
    have hin (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
        (∫ x in (0 : ℝ)..1, derivWithin (fun t ↦ w (t, y)) (Set.Icc 0 1) x *
          (derivWithin sj (Set.Icc 0 1) x * sk y)) =
        MeasureTheory.dirichletEigenvalue j * ∫ x in (0 : ℝ)..1, w (x, y) * (sj x * sk y) := by
      have hw1 : ContDiffOn ℝ 1 (fun t ↦ w (t, y)) (Set.Icc 0 1) :=
        hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ ht ↦ ⟨ht, hy⟩)
      have h1d := energyBilin1D_dirichletSineFun_right hw1 (hw_lr y hy).1 (hw_lr y hy).2 j
      rw [energyBilin1D_def, l2Bilin1D_def] at h1d
      dsimp only [sj, sk]
      simp_rw [show ∀ x, derivWithin (fun t ↦ w (t, y)) (Set.Icc 0 1) x *
          (derivWithin (MeasureTheory.dirichletSineFun j) (Set.Icc 0 1) x *
            MeasureTheory.dirichletSineFun k y) =
          MeasureTheory.dirichletSineFun k y *
            (derivWithin (fun t ↦ w (t, y)) (Set.Icc 0 1) x *
              derivWithin (MeasureTheory.dirichletSineFun j) (Set.Icc 0 1) x)
        from fun _ ↦ by ring, intervalIntegral.integral_const_mul, h1d,
        show ∀ x, w (x, y) * (MeasureTheory.dirichletSineFun j x *
            MeasureTheory.dirichletSineFun k y) =
          MeasureTheory.dirichletSineFun k y * (w (x, y) * MeasureTheory.dirichletSineFun j x)
        from fun _ ↦ by ring, intervalIntegral.integral_const_mul]; ring
    have hc_eq : Set.EqOn
        (fun y ↦ ∫ x in (0 : ℝ)..1, derivWithin (fun t ↦ w (t, y)) (Set.Icc 0 1) x *
          (derivWithin sj (Set.Icc 0 1) x * sk y))
        (fun y ↦ MeasureTheory.dirichletEigenvalue j *
          ∫ x in (0 : ℝ)..1, w (x, y) * (sj x * sk y)) (Set.uIcc 0 1) := fun y hy ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hy; exact hin y hy
    rw [intervalIntegral.integral_congr hc_eq, intervalIntegral.integral_const_mul]
    congr 1
    have hprod_cont : ContinuousOn (fun xy : ℝ × ℝ ↦ w xy * (sj xy.1 * sk xy.2))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      hw.continuousOn.mul (((MeasureTheory.continuous_dirichletSineFun j).continuousOn.comp
        hfst (fun _ h ↦ h.1)).mul
        ((MeasureTheory.continuous_dirichletSineFun k).continuousOn.comp hsnd (fun _ h ↦ h.2)))
    rw [← intervalIntegral_swap_unit hprod_cont, l2Bilin2D_def]
    simp_rw [hfac]
  have hy_term : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      derivWithin (fun t ↦ w (x, t)) (Set.Icc 0 1) y *
        (sj x * derivWithin sk (Set.Icc 0 1) y)) =
      MeasureTheory.dirichletEigenvalue k * l2Bilin2D w (dirichletEigenfun2D j k) := by
    have hin (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
        (∫ y in (0 : ℝ)..1, derivWithin (fun t ↦ w (x, t)) (Set.Icc 0 1) y *
          (sj x * derivWithin sk (Set.Icc 0 1) y)) =
        MeasureTheory.dirichletEigenvalue k * ∫ y in (0 : ℝ)..1, w (x, y) * (sj x * sk y) := by
      have hw1 : ContDiffOn ℝ 1 (fun t ↦ w (x, t)) (Set.Icc 0 1) :=
        hw.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht ↦ ⟨hx, ht⟩)
      have h1d := energyBilin1D_dirichletSineFun_right hw1 (hw_tb x hx).1 (hw_tb x hx).2 k
      rw [energyBilin1D_def, l2Bilin1D_def] at h1d
      dsimp only [sj, sk]
      simp_rw [show ∀ y, derivWithin (fun t ↦ w (x, t)) (Set.Icc 0 1) y *
          (MeasureTheory.dirichletSineFun j x *
            derivWithin (MeasureTheory.dirichletSineFun k) (Set.Icc 0 1) y) =
          MeasureTheory.dirichletSineFun j x *
            (derivWithin (fun t ↦ w (x, t)) (Set.Icc 0 1) y *
              derivWithin (MeasureTheory.dirichletSineFun k) (Set.Icc 0 1) y)
        from fun _ ↦ by ring, intervalIntegral.integral_const_mul, h1d,
        show ∀ y, w (x, y) * (MeasureTheory.dirichletSineFun j x *
            MeasureTheory.dirichletSineFun k y) =
          MeasureTheory.dirichletSineFun j x * (w (x, y) * MeasureTheory.dirichletSineFun k y)
        from fun _ ↦ by ring, intervalIntegral.integral_const_mul]; ring
    have hc_eq : Set.EqOn
        (fun x ↦ ∫ y in (0 : ℝ)..1, derivWithin (fun t ↦ w (x, t)) (Set.Icc 0 1) y *
          (sj x * derivWithin sk (Set.Icc 0 1) y))
        (fun x ↦ MeasureTheory.dirichletEigenvalue k *
          ∫ y in (0 : ℝ)..1, w (x, y) * (sj x * sk y)) (Set.uIcc 0 1) := fun x hx ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hx; exact hin x hx
    rw [intervalIntegral.integral_congr hc_eq, intervalIntegral.integral_const_mul, l2Bilin2D_def]
    congr 1; simp_rw [hfac]
  rw [hsplit, hx_term, hy_term, (dirichletEigenfun2D_factorization j k (0, 0)).2]
  ring

/-- Consistency of the alternative 2D boundary-Laplacian penalized variational form:
$\tilde a(w, u_{j+1, k+1}) = \lambda_{j+1, k+1} \tilde b(w, u_{j+1, k+1})$ for all $C^1$
functions $w$ on $[0, 1]^2$ vanishing on $\partial([0, 1]^2)$. -/
theorem dirichletBoundaryPenalizedA2D_dirichletEigenfun2D_right {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hw_tb : ∀ x ∈ Set.Icc (0 : ℝ) 1, w (x, 0) = 0 ∧ w (x, 1) = 0)
    (hw_lr : ∀ y ∈ Set.Icc (0 : ℝ) 1, w (0, y) = 0 ∧ w (1, y) = 0)
    (p : ℕ) (h : ℝ) (ηa ηb : ℕ → ℝ) (j k : ℕ) :
    dirichletBoundaryPenalizedA2D p h ηa w (dirichletEigenfun2D j k) =
      dirichletEigenvalue2D j k *
        dirichletBoundaryPenalizedB2D p h ηb w (dirichletEigenfun2D j k) := by
  simp only [dirichletBoundaryPenalizedA2D_def, dirichletBoundaryPenalizedB2D_def,
    boundaryLaplacianForm2D_dirichletEigenfun2D_right _ w j k, mul_zero,
    Finset.sum_const_zero, add_zero]
  exact energyBilin2D_dirichletEigenfun2D_right hw hw_tb hw_lr j k

/-- Exact 2D Kronecker analytical eigenpairs for the strongly penalized $C^2$ cubic Dirichlet
system (`2 ≤ Nx`, `2 ≤ Ny`, `cx ≠ 0`, `cy ≠ 0`). -/
theorem cubicReduced2D_analytical_eigenpairs {Nx Ny : ℕ} (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny)
    {cx cy : ℝ} (hcx : cx ≠ 0) (hcy : cy ≠ 0) (jx : Fin (Nx - 1)) (jy : Fin (Ny - 1)) :
    FiniteElement.IsGeneralizedEigenpair
      (kroneckerMass2D (cubicReducedM Nx) (cubicReducedM Ny))
      (kroneckerStiffness2D (cubicReducedK Nx) (cubicReducedM Nx)
        (cubicReducedK Ny) (cubicReducedM Ny))
      (cubicReducedEigenvalue Nx jx + cubicReducedEigenvalue Ny jy)
      (outerVec2D (case1Eigenvector (Nx - 1) cx jx) (case1Eigenvector (Ny - 1) cy jy)) :=
  isGeneralizedEigenpair_kronecker2D
    (cubicReduced_analytical_eigenpairs hNx hcx jx)
    (cubicReduced_analytical_eigenpairs hNy hcy jy)

/-- Exact 3D Kronecker analytical eigenpairs for the strongly penalized $C^2$ cubic Dirichlet
system (`2 ≤ Nx`, `2 ≤ Ny`, `2 ≤ Nz`, `cx, cy, cz ≠ 0`). -/
theorem cubicReduced3D_analytical_eigenpairs {Nx Ny Nz : ℕ} (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny)
    (hNz : 2 ≤ Nz) {cx cy cz : ℝ} (hcx : cx ≠ 0) (hcy : cy ≠ 0) (hcz : cz ≠ 0)
    (jx : Fin (Nx - 1)) (jy : Fin (Ny - 1)) (jz : Fin (Nz - 1)) :
    FiniteElement.IsGeneralizedEigenpair
      (kroneckerMass3D (cubicReducedM Nx) (cubicReducedM Ny) (cubicReducedM Nz))
      (kroneckerStiffness3D (cubicReducedK Nx) (cubicReducedM Nx)
        (cubicReducedK Ny) (cubicReducedM Ny) (cubicReducedK Nz) (cubicReducedM Nz))
      (cubicReducedEigenvalue Nx jx + cubicReducedEigenvalue Ny jy + cubicReducedEigenvalue Nz jz)
      (outerVec3D (case1Eigenvector (Nx - 1) cx jx) (case1Eigenvector (Ny - 1) cy jy)
        (case1Eigenvector (Nz - 1) cz jz)) :=
  isGeneralizedEigenpair_kronecker3D
    (cubicReduced_analytical_eigenpairs hNx hcx jx)
    (cubicReduced_analytical_eigenpairs hNy hcy jy)
    (cubicReduced_analytical_eigenpairs hNz hcz jz)

/-- Exact 2D Kronecker analytical eigenpairs for the strongly penalized $C^1$ quadratic Neumann
system (`2 ≤ Nx`, `2 ≤ Ny`, `cx ≠ 0`, `cy ≠ 0`). -/
theorem quadReduced2D_analytical_eigenpairs {Nx Ny : ℕ} (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny)
    {cx cy : ℝ} (hcx : cx ≠ 0) (hcy : cy ≠ 0) (jx : Fin Nx) (jy : Fin Ny) :
    FiniteElement.IsGeneralizedEigenpair
      (kroneckerMass2D (quadReducedM Nx) (quadReducedM Ny))
      (kroneckerStiffness2D (quadReducedK Nx) (quadReducedM Nx)
        (quadReducedK Ny) (quadReducedM Ny))
      (quadReducedEigenvalue Nx jx + quadReducedEigenvalue Ny jy)
      (outerVec2D (case2Eigenvector Nx cx jx) (case2Eigenvector Ny cy jy)) :=
  isGeneralizedEigenpair_kronecker2D
    (quadReduced_analytical_eigenpairs hNx hcx jx)
    (quadReduced_analytical_eigenpairs hNy hcy jy)

/-- Exact 3D Kronecker analytical eigenpairs for the strongly penalized $C^1$ quadratic Neumann
system (`2 ≤ Nx`, `2 ≤ Ny`, `2 ≤ Nz`, `cx, cy, cz ≠ 0`). -/
theorem quadReduced3D_analytical_eigenpairs {Nx Ny Nz : ℕ} (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny)
    (hNz : 2 ≤ Nz) {cx cy cz : ℝ} (hcx : cx ≠ 0) (hcy : cy ≠ 0) (hcz : cz ≠ 0)
    (jx : Fin Nx) (jy : Fin Ny) (jz : Fin Nz) :
    FiniteElement.IsGeneralizedEigenpair
      (kroneckerMass3D (quadReducedM Nx) (quadReducedM Ny) (quadReducedM Nz))
      (kroneckerStiffness3D (quadReducedK Nx) (quadReducedM Nx)
        (quadReducedK Ny) (quadReducedM Ny) (quadReducedK Nz) (quadReducedM Nz))
      (quadReducedEigenvalue Nx jx + quadReducedEigenvalue Ny jy + quadReducedEigenvalue Nz jz)
      (outerVec3D (case2Eigenvector Nx cx jx) (case2Eigenvector Ny cy jy)
        (case2Eigenvector Nz cz jz)) :=
  isGeneralizedEigenpair_kronecker3D
    (quadReduced_analytical_eigenpairs hNx hcx jx)
    (quadReduced_analytical_eigenpairs hNy hcy jy)
    (quadReduced_analytical_eigenpairs hNz hcz jz)

/-! ### 4. First-Two-Row Dispersion Swap Witness and Joint Non-Vacuity Witness -/

/-- Counterexample witnessing the swapped first-two-row ordering in : at
$N = 3, \theta = \pi / 3$, row `0` of the actual Galerkin system `(igaNeumannStiffness1D 3 2,
igaNeumannMass1D 3 2)` satisfies `quadBoundaryDispersionSecond` and does NOT satisfy
`quadBoundaryDispersionFirst`. -/
theorem not_quadBoundaryDispersionFirst_row0 :
    let θ : ℝ := Real.pi / 3
    (igaNeumannStiffness1D 3 2 *ᵥ quadBlochWave 3 θ) ⟨0, by omega⟩ =
        ((3 : ℝ) ^ 2 * quadBoundaryDispersionSecond θ) *
          (igaNeumannMass1D 3 2 *ᵥ quadBlochWave 3 θ) ⟨0, by omega⟩ ∧
      (igaNeumannStiffness1D 3 2 *ᵥ quadBlochWave 3 θ) ⟨0, by omega⟩ ≠
        ((3 : ℝ) ^ 2 * quadBoundaryDispersionFirst θ) *
          (igaNeumannMass1D 3 2 *ᵥ quadBlochWave 3 θ) ⟨0, by omega⟩ := by
  intro θ
  rw [igaNeumannStiffness1D_quad_eq (by omega : 2 ≤ 3),
    igaNeumannMass1D_quad_eq (by omega : 2 ≤ 3)]
  have hrow := quadBoundaryDispersionSecond_row (N := 3) le_rfl θ
  refine ⟨hrow, ?_⟩
  rw [hrow]
  have hM0 : (quadNeumannMFormula 3 *ᵥ quadBlochWave 3 θ) ⟨0, by omega⟩ =
      (19 / 360 : ℝ) * Real.sqrt 3 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five, quadNeumannMFormula_def]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      bandedToeplitz_apply, quadLeftMassCorr_eq, quadBlochWave_apply]
    norm_num [θ]
    rw [show (1 / 2 : ℝ) * (Real.pi / 3) = Real.pi / 6 by ring, Real.cos_pi_div_six]
    ring
  have hM_ne : (quadNeumannMFormula 3 *ᵥ quadBlochWave 3 θ) ⟨0, by omega⟩ ≠ 0 := by
    rw [hM0]; positivity
  have hdisp : ((3 : ℝ) ^ 2 * quadBoundaryDispersionSecond θ) ≠
      ((3 : ℝ) ^ 2 * quadBoundaryDispersionFirst θ) := by
    rw [quadBoundaryDispersionSecond_def, quadBoundaryDispersionFirst_def]
    simp only [θ, show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three, div_pow, Real.sq_sqrt zero_le_three]
    norm_num
  exact fun h ↦ hdisp ((mul_left_inj' hM_ne).mp h)

/-- Joint non-vacuity witness instantiating the standing assumptions of the paper's Dirichlet
(`N = 4, p = 3, η = 1`), Neumann (`N = 3, p = 2, η = 1`), and 2D/3D tensor-product frameworks
simultaneously on canonical B-spline and Kronecker objects. -/
theorem joint_dcIga_nonvacuity_witness :
    let η : ℕ → ℝ := fun _ ↦ 1
    LinearIndependent ℝ (igaDirichletBasis1D 4 3) ∧
      (igaDirichletMass1D 4 3).PosDef ∧
      (dcIgaDirichletM1D 4 3 η).PosDef ∧
      (cubicReducedM 4).PosDef ∧
      (cubicReducedK 4).PosDef ∧
      (∀ j : Fin 3, FiniteElement.IsGeneralizedEigenpair (cubicReducedM 4) (cubicReducedK 4)
        (cubicReducedEigenvalue 4 j) (case1Eigenvector 3 1 j)) ∧
      (∀ jx jy : Fin 3, FiniteElement.IsGeneralizedEigenpair
        (kroneckerMass2D (cubicReducedM 4) (cubicReducedM 4))
        (kroneckerStiffness2D (cubicReducedK 4) (cubicReducedM 4)
          (cubicReducedK 4) (cubicReducedM 4))
        (cubicReducedEigenvalue 4 jx + cubicReducedEigenvalue 4 jy)
        (outerVec2D (case1Eigenvector 3 1 jx) (case1Eigenvector 3 1 jy))) ∧
      (dirichletBoundaryPenalizedA2D 3 (1 / 4) η (dirichletEigenfun2D 0 0)
          (dirichletEigenfun2D 0 0) =
        dirichletEigenvalue2D 0 0 * dirichletBoundaryPenalizedB2D 3 (1 / 4) η
          (dirichletEigenfun2D 0 0) (dirichletEigenfun2D 0 0)) ∧
      LinearIndependent ℝ (igaBasis1D 3 2) ∧
      (igaNeumannMass1D 3 2).PosDef ∧
      (dcIgaNeumannM1D 3 2 η).PosDef ∧
      (quadReducedM 3).PosDef ∧
      (∀ j : Fin 3, FiniteElement.IsGeneralizedEigenpair (quadReducedM 3) (quadReducedK 3)
        (quadReducedEigenvalue 3 j) (case2Eigenvector 3 1 j)) := by
  refine ⟨igaDirichletBasis1D_linearIndependent (by omega) (by omega),
    igaDirichletMass1D_posDef (by omega) (by omega),
    dcIgaDirichletM1D_posDef (by omega) (by omega) (fun _ ↦ zero_le_one),
    posDef_cubicReducedM (by omega), posDef_cubicReducedK (by omega),
    fun j ↦ cubicReduced_analytical_eigenpairs (N := 4) (by omega) one_ne_zero j,
    fun jx jy ↦ cubicReduced2D_analytical_eigenpairs (Nx := 4) (Ny := 4) (by omega) (by omega)
      one_ne_zero one_ne_zero jx jy,
    ?_,
    igaBasis1D_linearIndependent (by omega),
    igaNeumannMass1D_posDef (by omega),
    dcIgaNeumannM1D_posDef (by omega) (fun _ ↦ zero_le_one),
    posDef_quadReducedM (by omega),
    fun j ↦ quadReduced_analytical_eigenpairs (N := 3) (by omega) one_ne_zero j⟩
  have hcd : ContDiffOn ℝ 1 (dirichletEigenfun2D 0 0) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    rw [dirichletEigenfun2D_def]; fun_prop
  exact dirichletBoundaryPenalizedA2D_dirichletEigenfun2D_right hcd
    (fun x _ ↦ ⟨(dirichletEigenfun2D_edges 0 0 x 0).1, (dirichletEigenfun2D_edges 0 0 x 0).2.1⟩)
    (fun y _ ↦ ⟨(dirichletEigenfun2D_edges 0 0 0 y).2.2.1,
      (dirichletEigenfun2D_edges 0 0 0 y).2.2.2⟩)
    3 (1 / 4) (fun _ ↦ 1) (fun _ ↦ 1) 0 0

end Papers.arxiv_2010_08159
