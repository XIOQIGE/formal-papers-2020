module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Weber, "An *R-based perspective on
   solving ordinary differential equations" (arXiv:2006.08395v2; originally submitted as v1 titled
   "A novel *R-based perspective on solving ordinary differential equations"), arXiv:2006.08395,
   https://arxiv.org/abs/2006.08395. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2006_08395.HyperSolutions

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Algebraically Motivated Choice of the Recipe and the `insola` Algorithm

This module formalizes Section 5, the Conclusion, and the algebraic root-filtering foundations of
the Appendix of Marcus Weber's `arXiv:2006.08395v2` under standard Lean axioms. Rather than
seeking a single global polynomial solution on `ℂ`, the algebraic paradigm evaluates the residual
`F(f'(x), f(x), x)` for every hyper-solution `f ∈ ℂ[X]` on the monad of `0`, extracts its finite
set `T_f(F)` of exact infinitesimal roots `β`, and constructs the hypercomplex solution relation
`s(β) = f(β)` together with its complex scaling discretization `insola`.

## Main declarations

* **Hypercomplex univariate residual polynomial**: `odeEvalPoly`, `odeEvalPoly_eq_map_finSuccEquiv`,
  `eval_odeEvalPoly`, `isFinite_coeff_odeEvalPoly`, `stdPartPoly_odeEvalPoly`,
  `odeEvalPoly_eq_zero_iff`, `natDegree_odeEvalPoly_of_degreeOf_lt`,
  `leadingCoeff_odeEvalPoly_of_degreeOf_lt`, `not_isInfinitesimal_leadingCoeff_odeEvalPoly`.
* **Infinitesimal root sets and algebraic solution relation**: `infinitesimalZeroSet`,
  `algebraicSolutionRel`, `algebraicSolutionRelOn`,
  `infinitelyClose_eval₂_ofComplexHom_of_isInfinitesimal`,
  `algebraicSolutionRelOn_eval_zero_isInfinitesimal`,
  `finite_infinitesimalZeroSet_of_odeEvalPoly_ne_zero`,
  `finite_infinitesimalZeroSet_of_odeResidualPoly_ne_zero`,
  `infinite_infinitesimalZeroSet_varZ_sub_one_X`,
  `algebraicSolutionRel_not_singleValued_odeEx1`, `odeSplitEx`,
  `algebraicSolutionRelOn_eval_zero_not_singleValued`.
* **`insola` foundations and ultrafilter scaling limit**:
  `IsHyperTaylorApprox.zeroSet_eq_infinitesimalZeroSet`,
  `IsHyperTaylorApprox.nonempty_and_finite_infinitesimalZeroSet`, `insolaPoly`, `eval_insolaPoly`,
  `insolaPoly_zero`, `insolaZeroSet`, `insolaRelation`,
  `IsHyperTaylorApprox.nonempty_and_finite_insolaZeroSet`,
  `tendsto_zero_of_insolaZeroSet_filtered_of_isHyperLocalApprox`,
  `tendsto_zero_of_insolaZeroSet_of_isHyperTaylorApprox`.
* **Hyper local approximations and spurious root clustering**:
  `IsHyperLocalApprox.isFinite_and_isRoot_stdPart_of_odeEval_eq_zero`,
  `IsHyperLocalApprox.not_isInfinitesimal_iff_stdPart_ne_zero`,
  `IsHyperLocalApprox.spurious_root_iff_infinitelyClose_insolaPoly_zero_root`, `sinTaylor3`,
  `odeStdPartPoly_odeCircle_sinTaylor3`,
  `isHyperLocalApprox_and_not_isHyperTaylorApprox_sinTaylor3`,
  `exists_infinitesimal_and_spurious_roots_odeCircle_sinTaylor3`,
  `spurious_root_odeCircle_sinTaylor3_infinitelyClose_sqrt_three`,
  `intended_domain_nonvacuity_expTaylor3`.

## Source correspondence

Corresponds to `arXiv:2006.08395v2` (`mycitations.tex`), Section 5, Section 6 (Conclusion),
Figures 1–4, and Appendix (Matlab Code).

## Implementation notes

Finiteness of the infinitesimal zero set `T_f(F)` requires the bivariate residual polynomial
`odeResidualPoly F f` to be nonzero (`finite_infinitesimalZeroSet_of_odeResidualPoly_ne_zero`);
when `F(f', f, x)` vanishes identically (e.g. `F = Z - 1`, `f = X`), `T_f(F)` is the full infinite
ideal of infinitesimals (`infinite_infinitesimalZeroSet_varZ_sub_one_X`). In the `insola` setting
where `f` is a hyper Taylor approximation with `r ≠ 0`, non-vanishing holds automatically
(`IsHyperTaylorApprox.nonempty_and_finite_infinitesimalZeroSet`). See `README.md`
(`## Formalization Notes`) for details.
-/

public section

namespace Papers.arxiv_2006_08395

open Filter Polynomial
open scoped Hyperreal Hypercomplex Topology

noncomputable section

@[norm_cast]
private theorem ofComplex_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((ofNat(n) : ℂ) : ℂ*) = OfNat.ofNat n :=
  Hypercomplex.ofComplex_natCast n

/-! ### Part 1: Hypercomplex Univariate Residual Polynomial `odeEvalPoly` -/

private def evalBivarPoly (G : MvPolynomial (Fin 2) ℂ) (α : ℂ*) : ℂ*[X] :=
  MvPolynomial.eval₂ (Polynomial.C.comp Hypercomplex.ofComplexHom)
    ![Polynomial.X, Polynomial.C α] G

private theorem evalBivarPoly_add (G₁ G₂ : MvPolynomial (Fin 2) ℂ) (α : ℂ*) :
    evalBivarPoly (G₁ + G₂) α = evalBivarPoly G₁ α + evalBivarPoly G₂ α := by
  simp [evalBivarPoly, MvPolynomial.eval₂_add]

private theorem evalBivarPoly_mul (G₁ G₂ : MvPolynomial (Fin 2) ℂ) (α : ℂ*) :
    evalBivarPoly (G₁ * G₂) α = evalBivarPoly G₁ α * evalBivarPoly G₂ α := by
  simp [evalBivarPoly, MvPolynomial.eval₂_mul]

private theorem evalBivarPoly_eq_map_finSuccEquiv (G : MvPolynomial (Fin 2) ℂ) (α : ℂ*) :
    evalBivarPoly G α =
      (MvPolynomial.finSuccEquiv ℂ 1 G).map
        (MvPolynomial.eval₂Hom Hypercomplex.ofComplexHom ![α]) := by
  let ψ₁ : MvPolynomial (Fin 2) ℂ →+* ℂ*[X] :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Hypercomplex.ofComplexHom)
      ![Polynomial.X, Polynomial.C α]
  let ψ₂ : MvPolynomial (Fin 2) ℂ →+* ℂ*[X] :=
    (Polynomial.mapRingHom (MvPolynomial.eval₂Hom Hypercomplex.ofComplexHom ![α])).comp
      (MvPolynomial.finSuccEquiv ℂ 1).toRingHom
  change ψ₁ G = ψ₂ G
  suffices h : ψ₁ = ψ₂ from RingHom.congr_fun h G
  apply MvPolynomial.ringHom_ext'
  · ext1 c; simp [ψ₁, ψ₂, MvPolynomial.finSuccEquiv_apply]
  · intro i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp [ψ₁, ψ₂, MvPolynomial.finSuccEquiv_apply]
    · simp only [ψ₁, ψ₂, RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_X',
        Polynomial.coe_mapRingHom]
      change ![Polynomial.X, Polynomial.C α] (Fin.succ k) =
        Polynomial.map _ (MvPolynomial.finSuccEquiv ℂ 1 (MvPolynomial.X (Fin.succ k)))
      rw [MvPolynomial.finSuccEquiv_X_succ]
      fin_cases k; simp

private theorem eval_evalBivarPoly (G : MvPolynomial (Fin 2) ℂ) (α x : ℂ*) :
    (evalBivarPoly G α).eval x = evalBivar G x α := by
  rw [evalBivar_def]
  let ψ₁ : MvPolynomial (Fin 2) ℂ →+* ℂ* :=
    (Polynomial.evalRingHom x).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp Hypercomplex.ofComplexHom)
        ![Polynomial.X, Polynomial.C α])
  let ψ₂ : MvPolynomial (Fin 2) ℂ →+* ℂ* :=
    MvPolynomial.eval₂Hom Hypercomplex.ofComplexHom ![x, α]
  change ψ₁ G = ψ₂ G
  suffices h : ψ₁ = ψ₂ from RingHom.congr_fun h G
  apply MvPolynomial.ringHom_ext'
  · ext1 c; simp [ψ₁, ψ₂]
  · intro i; fin_cases i <;> simp [ψ₁, ψ₂]

private theorem evalBivarPoly_aeval_bivarX (p : ℂ[X]) (α : ℂ*) :
    evalBivarPoly (Polynomial.aeval bivarX p) α = p.map Hypercomplex.ofComplexHom := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.map_add, evalBivarPoly_add, hp, hq]
  | monomial n c =>
    simp [evalBivarPoly, bivarX_def, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, ← Polynomial.C_mul_X_pow_eq_monomial]

private theorem evalBivarPoly_bivarY (α : ℂ*) :
    evalBivarPoly bivarY α = Polynomial.C α := by simp [evalBivarPoly, bivarY_def]

private theorem isFinite_eval₂_fin1 {α : ℂ*} (hα : Hypercomplex.IsFinite α)
    (p : MvPolynomial (Fin 1) ℂ) :
    Hypercomplex.IsFinite (MvPolynomial.eval₂ Hypercomplex.ofComplexHom ![α] p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add q r hq hr => rw [MvPolynomial.eval₂_add]; exact hq.add hr
  | mul_X q i hq => fin_cases i; rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact hq.mul hα

private theorem isFinite_coeff_evalBivarPoly (G : MvPolynomial (Fin 2) ℂ) {α : ℂ*}
    (hα : Hypercomplex.IsFinite α) (i : ℕ) :
    Hypercomplex.IsFinite ((evalBivarPoly G α).coeff i) := by
  rw [evalBivarPoly_eq_map_finSuccEquiv, Polynomial.coeff_map]
  exact isFinite_eval₂_fin1 hα ((MvPolynomial.finSuccEquiv ℂ 1 G).coeff i)

private theorem natDegree_evalBivarPoly_le (G : MvPolynomial (Fin 2) ℂ) (α : ℂ*) :
    (evalBivarPoly G α).natDegree ≤ G.degreeOf 0 := by
  rw [evalBivarPoly_eq_map_finSuccEquiv]
  by_cases hG : G = 0
  · subst hG; simp
  · exact Polynomial.natDegree_map_le.trans
      (Polynomial.natDegree_eq_of_degree_eq_some (MvPolynomial.degree_finSuccEquiv hG)).le

/-- Univariate polynomial in `ℂ*[X]` obtained from `odeResidualPoly F f ∈ ℂ[X, Y]` by specializing
the step indeterminate `Y` to `α : ℂ*` and mapping `X` to `Polynomial.X`. -/
def odeEvalPoly (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (f : ℂ[X]) : ℂ*[X] :=
  MvPolynomial.eval₂ (Polynomial.C.comp Hypercomplex.ofComplexHom)
    ![Polynomial.X, Polynomial.C α] (odeResidualPoly F f)

theorem odeEvalPoly_def (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (f : ℂ[X]) :
    odeEvalPoly F α f =
      MvPolynomial.eval₂ (Polynomial.C.comp Hypercomplex.ofComplexHom)
        ![Polynomial.X, Polynomial.C α] (odeResidualPoly F f) := by rfl

private theorem odeEvalPoly_eq_evalBivarPoly (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (f : ℂ[X]) :
    odeEvalPoly F α f = evalBivarPoly (odeResidualPoly F f) α := by rfl

/-- Representation of `odeEvalPoly F α f` via `MvPolynomial.finSuccEquiv ℂ 1` followed by
coefficientwise evaluation at `α`. -/
theorem odeEvalPoly_eq_map_finSuccEquiv (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (f : ℂ[X]) :
    odeEvalPoly F α f =
      (MvPolynomial.finSuccEquiv ℂ 1 (odeResidualPoly F f)).map
        (MvPolynomial.eval₂Hom Hypercomplex.ofComplexHom ![α]) :=
  evalBivarPoly_eq_map_finSuccEquiv (odeResidualPoly F f) α

private theorem odeEvalPoly_decomp_poly (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (f : ℂ[X]) :
    odeEvalPoly F α f =
      (odeStdPartPoly F f).map Hypercomplex.ofComplexHom +
        Polynomial.C α * evalBivarPoly (odeInfinitesimalPoly F f) α := by
  rw [odeEvalPoly_eq_evalBivarPoly, odeResidualPoly_eq, evalBivarPoly_add, evalBivarPoly_mul,
    evalBivarPoly_aeval_bivarX, evalBivarPoly_bivarY]

/-- Evaluating `odeEvalPoly F α f` at `x : ℂ*` agrees with `evalBivar (odeResidualPoly F f) x α`.
-/
theorem eval_odeEvalPoly_eq_evalBivar (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (f : ℂ[X]) (x : ℂ*) :
    (odeEvalPoly F α f).eval x = evalBivar (odeResidualPoly F f) x α :=
  eval_evalBivarPoly (odeResidualPoly F f) α x

/-- For `α ≠ 0`, evaluating `odeEvalPoly F α f` at `x : ℂ*` recovers `odeEval F α f x`. -/
@[simp, grind =]
theorem eval_odeEvalPoly (F : MvPolynomial (Fin 3) ℂ) {α : ℂ*} (hα0 : α ≠ 0) (f : ℂ[X])
    (x : ℂ*) : (odeEvalPoly F α f).eval x = odeEval F α f x := by
  rw [eval_odeEvalPoly_eq_evalBivar, ← odeEval_eq_evalBivar F hα0]

/-- For `α ≠ 0`, `x : ℂ*` is a root of `odeEvalPoly F α f` if and only if `odeEval F α f x = 0`. -/
theorem isRoot_odeEvalPoly_iff (F : MvPolynomial (Fin 3) ℂ) {α : ℂ*} (hα0 : α ≠ 0) (f : ℂ[X])
    (x : ℂ*) : (odeEvalPoly F α f).IsRoot x ↔ odeEval F α f x = 0 := by
  rw [Polynomial.IsRoot.def, eval_odeEvalPoly F hα0]

/-- When `α : ℂ*` is finite, every coefficient of `odeEvalPoly F α f` lies in the subring of
finite hypercomplex numbers. -/
theorem isFinite_coeff_odeEvalPoly (F : MvPolynomial (Fin 3) ℂ) {α : ℂ*}
    (hα : Hypercomplex.IsFinite α) (f : ℂ[X]) (i : ℕ) :
    Hypercomplex.IsFinite ((odeEvalPoly F α f).coeff i) :=
  isFinite_coeff_evalBivarPoly (odeResidualPoly F f) hα i

/-- When `α : ℂ*` is infinitesimal, the coefficientwise standard part of `odeEvalPoly F α f` is
`odeStdPartPoly F f`. -/
@[simp]
theorem stdPartPoly_odeEvalPoly (F : MvPolynomial (Fin 3) ℂ) {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (f : ℂ[X]) :
    Hypercomplex.stdPartPoly (odeEvalPoly F α f) = odeStdPartPoly F f := by
  ext i
  rw [Hypercomplex.coeff_stdPartPoly, odeEvalPoly_decomp_poly, Polynomial.coeff_add,
    Polynomial.coeff_map, Polynomial.coeff_C_mul, Hypercomplex.coe_ofComplexHom]
  have hfin1 : Hypercomplex.IsFinite ((odeStdPartPoly F f).coeff i : ℂ*) :=
    Hypercomplex.isFinite_ofComplex _
  have hinf2 : Hypercomplex.IsInfinitesimal
      (α * (evalBivarPoly (odeInfinitesimalPoly F f) α).coeff i) :=
    hα.mul_of_isFinite (isFinite_coeff_evalBivarPoly (odeInfinitesimalPoly F f) hα.isFinite i)
  rw [Hypercomplex.stdPart_add hfin1 hinf2.isFinite, Hypercomplex.stdPart_ofComplex,
    Hypercomplex.stdPart_eq_zero_of_isInfinitesimal hinf2, add_zero]

/-- For a nonzero infinitesimal `α : ℂ*`, `odeEvalPoly F α f` vanishes identically if and only if
the bivariate residual polynomial `odeResidualPoly F f` vanishes. -/
theorem odeEvalPoly_eq_zero_iff (F : MvPolynomial (Fin 3) ℂ) {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) (f : ℂ[X]) :
    odeEvalPoly F α f = 0 ↔ odeResidualPoly F f = 0 := by
  refine ⟨fun h0 ↦ evalBivar_injective_of_isInfinitesimal hα hα0 (funext fun z ↦ ?_), fun h0 ↦ ?_⟩
  · dsimp only; rw [← eval_odeEvalPoly_eq_evalBivar, h0, Polynomial.eval_zero, evalBivar_zero]
  · rw [odeEvalPoly_def, h0, MvPolynomial.eval₂_zero]

private theorem degree_perturbation_lt_of_degreeOf_lt {F : MvPolynomial (Fin 3) ℂ} {f : ℂ[X]}
    (hdeg : (odeInfinitesimalPoly F f).degreeOf 0 < (odeStdPartPoly F f).natDegree) (α : ℂ*) :
    (Polynomial.C α * evalBivarPoly (odeInfinitesimalPoly F f) α).degree <
      ((odeStdPartPoly F f).map Hypercomplex.ofComplexHom).degree := by
  have hpos : 0 < (odeStdPartPoly F f).natDegree := Nat.zero_lt_of_lt hdeg
  have hPne : odeStdPartPoly F f ≠ 0 := fun h ↦ by simp [h] at hpos
  have hmap_ne : (odeStdPartPoly F f).map Hypercomplex.ofComplexHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff Hypercomplex.ofComplexHom_injective).mpr hPne
  rw [Polynomial.degree_eq_natDegree hmap_ne,
    Polynomial.natDegree_map_eq_of_injective Hypercomplex.ofComplexHom_injective]
  set q := Polynomial.C α * evalBivarPoly (odeInfinitesimalPoly F f) α
  by_cases hq : q = 0
  · rw [hq, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree hq, Nat.cast_lt]
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le α _)
      (lt_of_le_of_lt (natDegree_evalBivarPoly_le (odeInfinitesimalPoly F f) α) hdeg)

/-- Whenever `(odeInfinitesimalPoly F f).degreeOf 0 < (odeStdPartPoly F f).natDegree`, the degree
of `odeEvalPoly F α f` equals `(odeStdPartPoly F f).natDegree`. -/
theorem natDegree_odeEvalPoly_of_degreeOf_lt {F : MvPolynomial (Fin 3) ℂ} (α : ℂ*) {f : ℂ[X]}
    (hdeg : (odeInfinitesimalPoly F f).degreeOf 0 < (odeStdPartPoly F f).natDegree) :
    (odeEvalPoly F α f).natDegree = (odeStdPartPoly F f).natDegree := by
  rw [odeEvalPoly_decomp_poly,
    Polynomial.natDegree_add_eq_left_of_degree_lt (degree_perturbation_lt_of_degreeOf_lt hdeg α),
    Polynomial.natDegree_map_eq_of_injective Hypercomplex.ofComplexHom_injective]

/-- Whenever `(odeInfinitesimalPoly F f).degreeOf 0 < (odeStdPartPoly F f).natDegree`, the leading
coefficient of `odeEvalPoly F α f` equals `((odeStdPartPoly F f).leadingCoeff : ℂ*)`. -/
theorem leadingCoeff_odeEvalPoly_of_degreeOf_lt {F : MvPolynomial (Fin 3) ℂ} (α : ℂ*) {f : ℂ[X]}
    (hdeg : (odeInfinitesimalPoly F f).degreeOf 0 < (odeStdPartPoly F f).natDegree) :
    (odeEvalPoly F α f).leadingCoeff = ((odeStdPartPoly F f).leadingCoeff : ℂ*) := by
  rw [odeEvalPoly_decomp_poly,
    Polynomial.leadingCoeff_add_of_degree_lt' (degree_perturbation_lt_of_degreeOf_lt hdeg α),
    Polynomial.leadingCoeff_map_of_injective Hypercomplex.ofComplexHom_injective,
    Hypercomplex.coe_ofComplexHom]

/-- Under `(odeInfinitesimalPoly F f).degreeOf 0 < (odeStdPartPoly F f).natDegree`, the leading
coefficient of `odeEvalPoly F α f` has nonzero standard part `(odeStdPartPoly F f).leadingCoeff`
and is therefore non-infinitesimal. -/
theorem not_isInfinitesimal_leadingCoeff_odeEvalPoly {F : MvPolynomial (Fin 3) ℂ} (α : ℂ*)
    {f : ℂ[X]} (hdeg : (odeInfinitesimalPoly F f).degreeOf 0 < (odeStdPartPoly F f).natDegree) :
    Hypercomplex.stdPart (odeEvalPoly F α f).leadingCoeff = (odeStdPartPoly F f).leadingCoeff ∧
      (odeStdPartPoly F f).leadingCoeff ≠ 0 ∧
      ¬Hypercomplex.IsInfinitesimal (odeEvalPoly F α f).leadingCoeff := by
  have hpos : 0 < (odeStdPartPoly F f).natDegree := Nat.zero_lt_of_lt hdeg
  have hlead_ne : (odeStdPartPoly F f).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr fun h ↦ by simp [h] at hpos
  rw [leadingCoeff_odeEvalPoly_of_degreeOf_lt α hdeg, Hypercomplex.stdPart_ofComplex]
  exact ⟨rfl, hlead_ne, Hypercomplex.not_isInfinitesimal_ofComplex_ne_zero hlead_ne⟩

/-- For any hyper local approximation `f` with nonzero infinitesimal `α : ℂ*`, `odeEvalPoly F α f`
preserves the positive degree of `odeStdPartPoly F f` and has non-infinitesimal leading
coefficient. -/
theorem IsHyperLocalApprox.natDegree_and_leadingCoeff_odeEvalPoly {F : MvPolynomial (Fin 3) ℂ}
    {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f : ℂ[X]}
    (hL : IsHyperLocalApprox F α f) :
    (odeEvalPoly F α f).natDegree = (odeStdPartPoly F f).natDegree ∧
      0 < (odeEvalPoly F α f).natDegree ∧
      Hypercomplex.stdPart (odeEvalPoly F α f).leadingCoeff = (odeStdPartPoly F f).leadingCoeff ∧
      ¬Hypercomplex.IsInfinitesimal (odeEvalPoly F α f).leadingCoeff := by
  obtain ⟨-, hdeg⟩ := (isHyperLocalApprox_iff_canonical hα hα0).mp hL
  have hd := natDegree_odeEvalPoly_of_degreeOf_lt α hdeg
  obtain ⟨hstd, -, hninf⟩ := not_isInfinitesimal_leadingCoeff_odeEvalPoly α hdeg
  exact ⟨hd, hd.symm ▸ Nat.zero_lt_of_lt hdeg, hstd, hninf⟩

/-- For any hyper Taylor approximation `f` that is not a hyper-solution in `ℂ`, `odeEvalPoly F α f`
has positive degree `(odeStdPartPoly F f).natDegree` and non-infinitesimal leading coefficient. -/
theorem IsHyperTaylorApprox.natDegree_and_leadingCoeff_odeEvalPoly {F : MvPolynomial (Fin 3) ℂ}
    {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f : ℂ[X]}
    (hT : IsHyperTaylorApprox F α f)
    (hnsol : ¬IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f) :
    (odeEvalPoly F α f).natDegree = (odeStdPartPoly F f).natDegree ∧
      0 < (odeEvalPoly F α f).natDegree ∧
      ¬Hypercomplex.IsInfinitesimal (odeEvalPoly F α f).leadingCoeff := by
  obtain ⟨hd, hpos, -, hninf⟩ :=
    (hT.isHyperLocalApprox_of_not_isHyperSolution hα hnsol).natDegree_and_leadingCoeff_odeEvalPoly
      hα hα0
  exact ⟨hd, hpos, hninf⟩

/-! ### Part 2: Infinitesimal Root Set `T_f(F)` and Algebraic Solution Relation `s` -/

/-- The set `T_f(F)` of infinitesimal hypercomplex roots `β` of `odeEval F α f β = 0`. -/
def infinitesimalZeroSet (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (f : ℂ[X]) : Set ℂ* :=
  {β : ℂ* | Hypercomplex.IsInfinitesimal β ∧ odeEval F α f β = 0}

theorem infinitesimalZeroSet_def (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (f : ℂ[X]) :
    infinitesimalZeroSet F α f =
      {β : ℂ* | Hypercomplex.IsInfinitesimal β ∧ odeEval F α f β = 0} := by rfl

@[simp, grind =]
theorem mem_infinitesimalZeroSet_iff {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*} {f : ℂ[X]} {β : ℂ*} :
    β ∈ infinitesimalZeroSet F α f ↔ Hypercomplex.IsInfinitesimal β ∧ odeEval F α f β = 0 := by
  rfl

/-- Hypercomplex algebraic solution relation `s` associating each infinitesimal root
`β ∈ T_f(F)` to `w = f(β)` across all hyper-solutions `f ∈ ℂ[X]` on the infinitesimal monad. -/
def algebraicSolutionRel (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (β w : ℂ*) : Prop :=
  ∃ f : ℂ[X],
    IsHyperSolution F α {z : ℂ* | Hypercomplex.IsInfinitesimal z} f ∧
      β ∈ infinitesimalZeroSet F α f ∧
      w = f.eval₂ Hypercomplex.ofComplexHom β

theorem algebraicSolutionRel_def (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (β w : ℂ*) :
    algebraicSolutionRel F α β w ↔
      ∃ f : ℂ[X],
        IsHyperSolution F α {z : ℂ* | Hypercomplex.IsInfinitesimal z} f ∧
          β ∈ infinitesimalZeroSet F α f ∧
          w = f.eval₂ Hypercomplex.ofComplexHom β := by rfl

/-- Feasible-set-restricted algebraic solution relation `s` ranging over hyper-solutions `f ∈ P`
on the infinitesimal monad. -/
def algebraicSolutionRelOn (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (P : Set ℂ[X]) (β w : ℂ*) :
    Prop :=
  ∃ f ∈ P,
    IsHyperSolution F α {z : ℂ* | Hypercomplex.IsInfinitesimal z} f ∧
      β ∈ infinitesimalZeroSet F α f ∧
      w = f.eval₂ Hypercomplex.ofComplexHom β

theorem algebraicSolutionRelOn_def (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (P : Set ℂ[X])
    (β w : ℂ*) :
    algebraicSolutionRelOn F α P β w ↔
      ∃ f ∈ P,
        IsHyperSolution F α {z : ℂ* | Hypercomplex.IsInfinitesimal z} f ∧
          β ∈ infinitesimalZeroSet F α f ∧
          w = f.eval₂ Hypercomplex.ofComplexHom β := by rfl

@[simp]
theorem algebraicSolutionRelOn_univ_iff (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (β w : ℂ*) :
    algebraicSolutionRelOn F α Set.univ β w ↔ algebraicSolutionRel F α β w := by
  simp [algebraicSolutionRelOn_def, algebraicSolutionRel_def]

/-- Monotonicity of `algebraicSolutionRelOn` in the feasible polynomial set `P`. -/
theorem algebraicSolutionRelOn.mono {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*} {P₁ P₂ : Set ℂ[X]}
    {β w : ℂ*} (hsub : P₁ ⊆ P₂) (h : algebraicSolutionRelOn F α P₁ β w) :
    algebraicSolutionRelOn F α P₂ β w := by
  rcases h with ⟨f, hfP, hsol, hβ, hw⟩; exact ⟨f, hsub hfP, hsol, hβ, hw⟩

/-- Evaluating any complex polynomial `f ∈ ℂ[X]` at an infinitesimal `β : ℂ*` produces a value
infinitely close to `((f.eval 0 : ℂ) : ℂ*)`. -/
theorem infinitelyClose_eval₂_ofComplexHom_of_isInfinitesimal (f : ℂ[X]) {β : ℂ*}
    (hβ : Hypercomplex.IsInfinitesimal β) :
    Hypercomplex.InfinitelyClose (f.eval₂ Hypercomplex.ofComplexHom β)
      ((f.eval 0 : ℂ) : ℂ*) := by
  let q : ℂ*[X] := f.map Hypercomplex.ofComplexHom
  have hfin_coeff : ∀ i, Hypercomplex.IsFinite (q.coeff i) := fun i ↦ by
    rw [Polynomial.coeff_map, Hypercomplex.coe_ofComplexHom]
    exact Hypercomplex.isFinite_ofComplex _
  have hfin_val : Hypercomplex.IsFinite (q.eval β) := by
    rw [Polynomial.eval_eq_sum_range]
    exact Hypercomplex.isFinite_sum _ _ fun i _ ↦ (hfin_coeff i).mul (hβ.isFinite.pow i)
  have hstd_q : Hypercomplex.stdPartPoly q = f := by ext i; simp [q]
  have hstd_val : Hypercomplex.stdPart (q.eval β) = f.eval 0 := by
    rw [Hypercomplex.stdPart_eval hfin_coeff hβ.isFinite, hstd_q,
      Hypercomplex.stdPart_eq_zero_of_isInfinitesimal hβ]
  rw [Polynomial.eval₂_eq_eval_map]
  exact (Hypercomplex.stdPart_eq_iff_infinitelyClose hfin_val).mp hstd_val

/-- If `β : ℂ*` is infinitesimal and `f.eval 0 = 0`, then `f(β)` is also infinitesimal. -/
theorem isInfinitesimal_eval₂_ofComplexHom_of_eval_zero {f : ℂ[X]} (hf0 : f.eval 0 = 0) {β : ℂ*}
    (hβ : Hypercomplex.IsInfinitesimal β) :
    Hypercomplex.IsInfinitesimal (f.eval₂ Hypercomplex.ofComplexHom β) := by
  simpa [Hypercomplex.infinitelyClose_def, hf0] using
    infinitelyClose_eval₂_ofComplexHom_of_isInfinitesimal f hβ

/-- For any root `β ∈ infinitesimalZeroSet F α f`, `f(β)` is infinitely close to
`((f.eval 0 : ℂ) : ℂ*)`. -/
theorem infinitelyClose_of_mem_infinitesimalZeroSet {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*}
    {f : ℂ[X]} {β : ℂ*} (hβ : β ∈ infinitesimalZeroSet F α f) :
    Hypercomplex.InfinitelyClose (f.eval₂ Hypercomplex.ofComplexHom β)
      ((f.eval 0 : ℂ) : ℂ*) :=
  infinitelyClose_eval₂_ofComplexHom_of_isInfinitesimal f hβ.1

/-- Under an initial condition `f.eval 0 = y₀`, every pair `(β, w)` in `algebraicSolutionRelOn`
has infinitesimal `β` and `w` infinitely close to `(y₀ : ℂ*)`. -/
theorem algebraicSolutionRelOn_ivp_infinitelyClose {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*}
    {y₀ : ℂ} {β w : ℂ*} (h : algebraicSolutionRelOn F α {f : ℂ[X] | f.eval 0 = y₀} β w) :
    Hypercomplex.IsInfinitesimal β ∧ Hypercomplex.InfinitelyClose w (y₀ : ℂ*) := by
  rcases h with ⟨f, hf0, -, hβ, rfl⟩
  rw [Set.mem_ofPred_eq] at hf0
  exact ⟨hβ.1, hf0 ▸ infinitelyClose_of_mem_infinitesimalZeroSet hβ⟩

/-- Under homogeneous initial condition `f.eval 0 = 0`, `algebraicSolutionRelOn` restricts to a
binary relation on the ideal `{z : ℂ* | Hypercomplex.IsInfinitesimal z}`. -/
theorem algebraicSolutionRelOn_eval_zero_isInfinitesimal {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*}
    {β w : ℂ*} (h : algebraicSolutionRelOn F α {f : ℂ[X] | f.eval 0 = 0} β w) :
    Hypercomplex.IsInfinitesimal β ∧ Hypercomplex.IsInfinitesimal w := by
  obtain ⟨hβ, hw⟩ := algebraicSolutionRelOn_ivp_infinitelyClose h
  exact ⟨hβ, by simpa [Hypercomplex.infinitelyClose_def] using hw⟩

/-- Whenever `α ≠ 0` and `odeEvalPoly F α f ≠ 0`, the infinitesimal root set `T_f(F)` is finite
and contained in a finite set of cardinality at most `(odeEvalPoly F α f).natDegree`. -/
theorem finite_infinitesimalZeroSet_of_odeEvalPoly_ne_zero {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*}
    (hα0 : α ≠ 0) {f : ℂ[X]} (hne : odeEvalPoly F α f ≠ 0) :
    (infinitesimalZeroSet F α f).Finite ∧
      ∃ S : Finset ℂ*, infinitesimalZeroSet F α f ⊆ ↑S ∧
        S.card ≤ (odeEvalPoly F α f).natDegree := by
  classical
  let S : Finset ℂ* := (odeEvalPoly F α f).roots.toFinset
  have hsub : infinitesimalZeroSet F α f ⊆ (S : Set ℂ*) := fun β hβ ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
      isRoot_odeEvalPoly_iff F hα0]
    exact hβ.2
  have hcard : S.card ≤ (odeEvalPoly F α f).natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (odeEvalPoly F α f))
  exact ⟨S.finite_toSet.subset hsub, S, hsub, hcard⟩

/-- When `α` is a nonzero infinitesimal and `odeResidualPoly F f ≠ 0`, the infinitesimal root set
`infinitesimalZeroSet F α f` is finite. -/
theorem finite_infinitesimalZeroSet_of_odeResidualPoly_ne_zero {F : MvPolynomial (Fin 3) ℂ}
    {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f : ℂ[X]}
    (hne : odeResidualPoly F f ≠ 0) :
    (infinitesimalZeroSet F α f).Finite :=
  (finite_infinitesimalZeroSet_of_odeEvalPoly_ne_zero hα0
    (mt (odeEvalPoly_eq_zero_iff F hα hα0 f).mp hne)).1

/-- The set of all infinitesimal hypercomplex numbers is infinite. -/
theorem infinite_isInfinitesimal_set :
    ({β : ℂ* | Hypercomplex.IsInfinitesimal β} : Set ℂ*).Infinite := by
  obtain ⟨hε, hε0⟩ := Hypercomplex.epsilon_hypercomplex_isInfinitesimal
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ*) * (ε : ℂ*))
    (fun m n hmn ↦ Nat.succ_injective (Nat.cast_injective (mul_right_cancel₀ hε0 hmn))) fun n ↦ ?_
  rw [Set.mem_ofPred_eq, ← Hypercomplex.ofComplex_natCast]
  exact (Hypercomplex.isFinite_ofComplex _).mul_of_isInfinitesimal hε

/-- Sharpness of the non-vanishing hypothesis `odeResidualPoly F f ≠ 0`: when `α ≠ 0` and
`odeResidualPoly F f = 0`, `infinitesimalZeroSet F α f` equals the entire infinite ideal of
infinitesimals. -/
theorem infinitesimalZeroSet_eq_and_infinite_of_odeResidualPoly_eq_zero
    {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*} (hα0 : α ≠ 0) {f : ℂ[X]}
    (h0 : odeResidualPoly F f = 0) :
    infinitesimalZeroSet F α f = {β : ℂ* | Hypercomplex.IsInfinitesimal β} ∧
      (infinitesimalZeroSet F α f).Infinite := by
  have heq : infinitesimalZeroSet F α f = {β : ℂ* | Hypercomplex.IsInfinitesimal β} := by
    ext β; simp [odeEval_eq_evalBivar F hα0, h0]
  exact ⟨heq, heq ▸ infinite_isInfinitesimal_set⟩

/-- Concrete sharpness witness for finiteness of `T_f(F)`: for `F = varZ - 1` and `f = X` with
`α ≠ 0`, `odeResidualPoly (varZ - 1) X = 0` and `infinitesimalZeroSet (varZ - 1) α X` is infinite.
-/
theorem infinite_infinitesimalZeroSet_varZ_sub_one_X {α : ℂ*} (hα0 : α ≠ 0) :
    odeResidualPoly (varZ - 1) Polynomial.X = 0 ∧
      infinitesimalZeroSet (varZ - 1) α Polynomial.X =
        {β : ℂ* | Hypercomplex.IsInfinitesimal β} ∧
      (infinitesimalZeroSet (varZ - 1) α Polynomial.X).Infinite := by
  obtain ⟨hε, hε0⟩ := Hypercomplex.epsilon_hypercomplex_isInfinitesimal
  have hres0 : odeResidualPoly (varZ - 1) Polynomial.X = 0 := by
    apply evalBivar_injective_of_isInfinitesimal hε hε0
    funext z; dsimp only; rw [← odeEval_eq_evalBivar _ hε0]
    simp [hyperDeriv_def, add_sub_cancel_left]
  exact ⟨hres0, infinitesimalZeroSet_eq_and_infinite_of_odeResidualPoly_eq_zero hα0 hres0⟩

/-- Multi-valuedness of `algebraicSolutionRel` on `odeEx1 = Z - 3 X ^ 2`: for every nonzero
infinitesimal `α`, the polynomials `X ^ 3` and `X ^ 3 + 1` share the infinitesimal root
`β = -(1 / 3) * α` while producing distinct values `w₁ ≠ w₂`. -/
theorem algebraicSolutionRel_not_singleValued_odeEx1 {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    ∃ β w₁ w₂ : ℂ*, w₁ ≠ w₂ ∧
      algebraicSolutionRel odeEx1 α β w₁ ∧ algebraicSolutionRel odeEx1 α β w₂ := by
  let β : ℂ* := -(1 / 3 : ℂ*) * α
  have hβ_inf : Hypercomplex.IsInfinitesimal β :=
    (by simpa [ofComplex_ofNat] using Hypercomplex.isFinite_ofComplex (-(1 / 3 : ℂ)) :
      Hypercomplex.IsFinite (-(1 / 3 : ℂ*))).mul_of_isInfinitesimal hα
  have hsol₁ : IsHyperSolution odeEx1 α {z : ℂ* | Hypercomplex.IsInfinitesimal z}
      (Polynomial.X ^ 3) :=
    (isHyperSolution_odeEx1_finite hα hα0).mono fun _ hz ↦ hz.isFinite
  have heq_eval : ∀ x : ℂ*,
      odeEval odeEx1 α (Polynomial.X ^ 3 + 1) x = odeEval odeEx1 α (Polynomial.X ^ 3) x := by
    intro x
    simp only [odeEx1_def, odeEval_sub, odeEval_varZ, odeEval_mul, odeEval_ofNat, odeEval_pow,
      odeEval_varX, hyperDeriv_def, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_one]
    congr 1; ring
  have hsol₂ : IsHyperSolution odeEx1 α {z : ℂ* | Hypercomplex.IsInfinitesimal z}
      (Polynomial.X ^ 3 + 1) := by
    rw [isHyperSolution_infinitesimals_iff]; intro x hx; rw [heq_eval]
    exact (isHyperSolution_infinitesimals_iff _ _ _).mp hsol₁ x hx
  have hroot₁ : odeEval odeEx1 α (Polynomial.X ^ 3) β = 0 :=
    (odeEval_odeEx1_X_cube_eq_zero_iff hα0 β).mpr rfl
  refine ⟨β, β ^ 3, β ^ 3 + 1, fun hEq ↦ zero_ne_one (by linear_combination hEq : (0 : ℂ*) = 1),
    ⟨Polynomial.X ^ 3, hsol₁, ⟨hβ_inf, hroot₁⟩, by simp⟩,
    ⟨Polynomial.X ^ 3 + 1, hsol₂, ⟨hβ_inf, by rw [heq_eval]; exact hroot₁⟩, by simp⟩⟩

/-- Split polynomial ODE `F(Z, Y, X) = Z * (Z - 3 X ^ 2)` admitting intersecting root sets under
the homogeneous initial condition `f(0) = 0`. -/
def odeSplitEx : MvPolynomial (Fin 3) ℂ := varZ * (varZ - 3 * varX ^ 2)

theorem odeSplitEx_def : odeSplitEx = varZ * (varZ - 3 * varX ^ 2) := by rfl

/-- Multi-valuedness of the restricted relation `s : *ℝ_i[i] ↔ *ℝ_i[i]` even with fixed initial
value `f(0) = 0`: for every nonzero infinitesimal `α : ℂ*`, the hyper-solutions `0` and `X ^ 3` of
`odeSplitEx` both satisfy `f(0) = 0` and share the infinitesimal root `β = -(1 / 3) * α`, giving
distinct infinitesimal outputs `0 ≠ β ^ 3`. -/
theorem algebraicSolutionRelOn_eval_zero_not_singleValued {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    ∃ β w₁ w₂ : ℂ*, w₁ ≠ w₂ ∧
      Hypercomplex.IsInfinitesimal w₁ ∧ Hypercomplex.IsInfinitesimal w₂ ∧
      algebraicSolutionRelOn odeSplitEx α {f : ℂ[X] | f.eval 0 = 0} β w₁ ∧
      algebraicSolutionRelOn odeSplitEx α {f : ℂ[X] | f.eval 0 = 0} β w₂ := by
  let β : ℂ* := -(1 / 3 : ℂ*) * α
  have hβ_inf : Hypercomplex.IsInfinitesimal β :=
    (by simpa [ofComplex_ofNat] using Hypercomplex.isFinite_ofComplex (-(1 / 3 : ℂ)) :
      Hypercomplex.IsFinite (-(1 / 3 : ℂ*))).mul_of_isInfinitesimal hα
  have hβ_ne : β ≠ 0 := mul_ne_zero (by norm_num) hα0
  have heval0 : ∀ x : ℂ*, odeEval odeSplitEx α 0 x = 0 := fun x ↦ by
    simp [odeSplitEx_def, hyperDeriv_def]
  have hsol0 : IsHyperSolution odeSplitEx α {z : ℂ* | Hypercomplex.IsInfinitesimal z} 0 := by
    rw [isHyperSolution_infinitesimals_iff]; intro x _; simp [heval0 x]
  have heval_cube : ∀ x : ℂ*, odeEval odeSplitEx α (Polynomial.X ^ 3) x =
      hyperDeriv α (Polynomial.X ^ 3) x * odeEval odeEx1 α (Polynomial.X ^ 3) x := fun x ↦ by
    simp [odeSplitEx_def, odeEx1_def]
  have hsol_cube : IsHyperSolution odeSplitEx α {z : ℂ* | Hypercomplex.IsInfinitesimal z}
      (Polynomial.X ^ 3) := by
    rw [isHyperSolution_infinitesimals_iff]; intro x hx; rw [heval_cube]
    exact (isFinite_hyperDeriv hα hα0 (Polynomial.X ^ 3) hx.isFinite).mul_of_isInfinitesimal
      ((isHyperSolution_def _ _ _ _).mp (isHyperSolution_odeEx1_finite hα hα0) x hx.isFinite)
  have hroot_cube : odeEval odeSplitEx α (Polynomial.X ^ 3) β = 0 := by
    rw [heval_cube, (odeEval_odeEx1_X_cube_eq_zero_iff hα0 β).mpr rfl, mul_zero]
  exact ⟨β, 0, β ^ 3, (pow_ne_zero 3 hβ_ne).symm, Hypercomplex.isInfinitesimal_zero,
    hβ_inf.pow (by decide), ⟨0, by simp, hsol0, ⟨hβ_inf, heval0 β⟩, by simp⟩,
    ⟨Polynomial.X ^ 3, by simp, hsol_cube, ⟨hβ_inf, hroot_cube⟩, by simp⟩⟩

/-! ### Part 3: `insola` Algorithm Foundations & Ultrafilter Scaling Limit -/

/-- For a hyper Taylor approximation `f` that is not a hyper-solution of `F` in `ℂ`, every root in
`ℂ*` of `odeEval F α f β = 0` belongs to `infinitesimalZeroSet F α f`. -/
theorem IsHyperTaylorApprox.zeroSet_eq_infinitesimalZeroSet {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) {f : ℂ[X]} (hT : IsHyperTaylorApprox F α f)
    (hnsol : ¬IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f) :
    {β : ℂ* | odeEval F α f β = 0} = infinitesimalZeroSet F α f := by
  ext β; exact ⟨fun h0 ↦ ⟨hT.isInfinitesimal_of_odeEval_eq_zero hα hnsol h0, h0⟩, And.right⟩

/-- For a hyper Taylor approximation `f` that is not a hyper-solution of `F` in `ℂ` (with nonzero
infinitesimal `α : ℂ*`), `infinitesimalZeroSet F α f` is both nonempty and finite. -/
theorem IsHyperTaylorApprox.nonempty_and_finite_infinitesimalZeroSet {F : MvPolynomial (Fin 3) ℂ}
    {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f : ℂ[X]}
    (hT : IsHyperTaylorApprox F α f)
    (hnsol : ¬IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f) :
    (infinitesimalZeroSet F α f).Nonempty ∧ (infinitesimalZeroSet F α f).Finite := by
  obtain ⟨-, hpos, -⟩ := hT.natDegree_and_leadingCoeff_odeEvalPoly hα hα0 hnsol
  obtain ⟨β, hβ⟩ := Hypercomplex.exists_root_of_natDegree_pos (odeEvalPoly F α f) hpos
  rw [isRoot_odeEvalPoly_iff F hα0] at hβ
  have hne : odeEvalPoly F α f ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  exact ⟨⟨β, hT.isInfinitesimal_of_odeEval_eq_zero hα hnsol hβ, hβ⟩,
    (finite_infinitesimalZeroSet_of_odeEvalPoly_ne_zero hα0 hne).1⟩

/-- Discretized complex `insola` residual polynomial `F* ∈ ℂ[X]` obtained by substituting a complex
parameter `αStar : ℂ` for the step indeterminate `Y` in `odeResidualPoly F f`. -/
def insolaPoly (F : MvPolynomial (Fin 3) ℂ) (αStar : ℂ) (f : ℂ[X]) : ℂ[X] :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.C αStar] (odeResidualPoly F f)

theorem insolaPoly_def (F : MvPolynomial (Fin 3) ℂ) (αStar : ℂ) (f : ℂ[X]) :
    insolaPoly F αStar f =
      MvPolynomial.aeval ![Polynomial.X, Polynomial.C αStar] (odeResidualPoly F f) := by rfl

/-- Specializing `odeEvalPoly` to an embedded complex step `(αStar : ℂ*)` agrees with mapping
`insolaPoly F αStar f` along `Hypercomplex.ofComplexHom`. -/
theorem odeEvalPoly_ofComplex (F : MvPolynomial (Fin 3) ℂ) (αStar : ℂ) (f : ℂ[X]) :
    odeEvalPoly F (αStar : ℂ*) f = (insolaPoly F αStar f).map Hypercomplex.ofComplexHom := by
  rw [odeEvalPoly_def, insolaPoly_def]
  let ψ₁ : MvPolynomial (Fin 2) ℂ →+* ℂ*[X] :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Hypercomplex.ofComplexHom)
      ![Polynomial.X, Polynomial.C (αStar : ℂ*)]
  let ψ₂ : MvPolynomial (Fin 2) ℂ →+* ℂ*[X] :=
    (Polynomial.mapRingHom Hypercomplex.ofComplexHom).comp
      (MvPolynomial.aeval ![Polynomial.X, Polynomial.C αStar]).toRingHom
  change ψ₁ (odeResidualPoly F f) = ψ₂ (odeResidualPoly F f)
  suffices h : ψ₁ = ψ₂ from RingHom.congr_fun h (odeResidualPoly F f)
  apply MvPolynomial.ringHom_ext'
  · ext1 c; simp [ψ₁, ψ₂, Polynomial.algebraMap_eq]
  · intro i; fin_cases i <;> simp [ψ₁, ψ₂]

private theorem eval_insolaPoly_eq_mvEval (F : MvPolynomial (Fin 3) ℂ) (αStar : ℂ) (f : ℂ[X])
    (t : ℂ) :
    (insolaPoly F αStar f).eval t = MvPolynomial.eval ![t, αStar] (odeResidualPoly F f) := by
  rw [insolaPoly_def]
  let ψ₁ : MvPolynomial (Fin 2) ℂ →+* ℂ :=
    (Polynomial.evalRingHom t).comp
      (MvPolynomial.aeval ![Polynomial.X, Polynomial.C αStar]).toRingHom
  change ψ₁ (odeResidualPoly F f) = MvPolynomial.eval ![t, αStar] (odeResidualPoly F f)
  suffices h : ψ₁ = MvPolynomial.eval ![t, αStar] from RingHom.congr_fun h (odeResidualPoly F f)
  apply MvPolynomial.ringHom_ext'
  · ext1 c; simp [ψ₁, Polynomial.algebraMap_eq]
  · intro i; fin_cases i <;> simp [ψ₁]

private theorem eval₂_ofComplexHom_ofComplex (p : ℂ[X]) (z : ℂ) :
    p.eval₂ Hypercomplex.ofComplexHom (z : ℂ*) = ((p.eval z : ℂ) : ℂ*) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial n c => simp [Polynomial.eval₂_monomial]

private theorem eval₂_mv_ofComplex (F : MvPolynomial (Fin 3) ℂ) (v : Fin 3 → ℂ) :
    MvPolynomial.eval₂ Hypercomplex.ofComplexHom (fun i ↦ (v i : ℂ*)) F =
      ((MvPolynomial.eval v F : ℂ) : ℂ*) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp => simp [MvPolynomial.eval₂_mul, hp]

/-- For `αStar ≠ 0`, evaluating `insolaPoly F αStar f` at `t : ℂ` computes the finite-difference
residual `F((f(t + αStar) - f(t)) / αStar, f(t), t)`. -/
theorem eval_insolaPoly (F : MvPolynomial (Fin 3) ℂ) {αStar : ℂ} (hαStar : αStar ≠ 0) (f : ℂ[X])
    (t : ℂ) :
    (insolaPoly F αStar f).eval t =
      MvPolynomial.eval ![(f.eval (t + αStar) - f.eval t) / αStar, f.eval t, t] F := by
  apply Hypercomplex.ofComplex_injective
  have hα0 : (αStar : ℂ*) ≠ 0 := by simpa using hαStar
  have lhs_eq : (((insolaPoly F αStar f).eval t : ℂ) : ℂ*) =
      odeEval F (αStar : ℂ*) f (t : ℂ*) := by
    rw [← eval_odeEvalPoly F hα0, odeEvalPoly_ofComplex, Polynomial.eval_map,
      eval₂_ofComplexHom_ofComplex]
  rw [lhs_eq, odeEval_def, ← eval₂_mv_ofComplex]
  congr 1; funext i; fin_cases i
  · simp [hyperDeriv_def, ← Hypercomplex.ofComplex_add, eval₂_ofComplexHom_ofComplex]
  · simp [eval₂_ofComplexHom_ofComplex]
  · rfl

/-- Specializing `insolaPoly F αStar f` at `αStar = 0` recovers `odeStdPartPoly F f`. -/
@[simp]
theorem insolaPoly_zero (F : MvPolynomial (Fin 3) ℂ) (f : ℂ[X]) :
    insolaPoly F 0 f = odeStdPartPoly F f := by
  rw [insolaPoly_def, map_zero, odeResidualPoly_eq, map_add, map_mul]
  have hbY : MvPolynomial.aeval ![Polynomial.X, (0 : ℂ[X])] bivarY = 0 := by simp [bivarY_def]
  rw [hbY, zero_mul, add_zero]
  induction odeStdPartPoly F f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n c =>
    simp [bivarX_def, MvPolynomial.algebraMap_eq, ← Polynomial.C_mul_X_pow_eq_monomial]

/-- Discretized complex root set `T_f* = {t ∈ ℂ | (insolaPoly F αStar f).IsRoot t}`. -/
def insolaZeroSet (F : MvPolynomial (Fin 3) ℂ) (αStar : ℂ) (f : ℂ[X]) : Set ℂ :=
  {t : ℂ | (insolaPoly F αStar f).IsRoot t}

theorem insolaZeroSet_def (F : MvPolynomial (Fin 3) ℂ) (αStar : ℂ) (f : ℂ[X]) :
    insolaZeroSet F αStar f = {t : ℂ | (insolaPoly F αStar f).IsRoot t} := by rfl

@[simp, grind =]
theorem mem_insolaZeroSet_iff {F : MvPolynomial (Fin 3) ℂ} {αStar : ℂ} {f : ℂ[X]} {t : ℂ} :
    t ∈ insolaZeroSet F αStar f ↔ (insolaPoly F αStar f).IsRoot t := by rfl

/-- Discretized complex `insola` relation plotting `(t, f(t))` for complex roots
`t ∈ insolaZeroSet F αStar f` across feasible hyper Taylor approximations `f ∈ P` (with `r ≠ 0`)
of degree at most `nMax`. -/
def insolaRelation (F : MvPolynomial (Fin 3) ℂ) (αStar : ℂ) (P : Set ℂ[X]) (nMax : ℕ)
    (t w : ℂ) : Prop :=
  ∃ f ∈ P, f.natDegree ≤ nMax ∧
    (∀ α : ℂ*, Hypercomplex.IsInfinitesimal α → α ≠ 0 →
      IsHyperTaylorApprox F α f ∧ ¬IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f) ∧
    t ∈ insolaZeroSet F αStar f ∧ w = f.eval t

theorem insolaRelation_def (F : MvPolynomial (Fin 3) ℂ) (αStar : ℂ) (P : Set ℂ[X]) (nMax : ℕ)
    (t w : ℂ) :
    insolaRelation F αStar P nMax t w ↔
      ∃ f ∈ P, f.natDegree ≤ nMax ∧
        (∀ α : ℂ*, Hypercomplex.IsInfinitesimal α → α ≠ 0 →
          IsHyperTaylorApprox F α f ∧
            ¬IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f) ∧
        t ∈ insolaZeroSet F αStar f ∧ w = f.eval t := by rfl

/-- Characterization of `insolaRelation` at any fixed nonzero infinitesimal `α : ℂ*`. -/
theorem insolaRelation_iff_of_isInfinitesimal {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) (αStar : ℂ) (P : Set ℂ[X]) (nMax : ℕ)
    (t w : ℂ) :
    insolaRelation F αStar P nMax t w ↔
      ∃ f ∈ P, f.natDegree ≤ nMax ∧ IsHyperTaylorApprox F α f ∧
        ¬IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f ∧
        t ∈ insolaZeroSet F αStar f ∧ w = f.eval t := by
  refine ⟨fun ⟨f, hfP, hdeg, hAll, ht, hw⟩ ↦ ?_, fun ⟨f, hfP, hdeg, hT, hnsol, ht, hw⟩ ↦ ?_⟩
  · obtain ⟨hT, hnsol⟩ := hAll α hα hα0
    exact ⟨f, hfP, hdeg, hT, hnsol, ht, hw⟩
  · refine ⟨f, hfP, hdeg, fun α' hα' hα'0 ↦ ?_, ht, hw⟩
    rw [isHyperTaylorApprox_iff_canonical hα' hα'0,
      isHyperSolution_range_ofComplex_iff_odeStdPartPoly_eq_zero hα' hα'0]
    exact ⟨(isHyperTaylorApprox_iff_canonical hα hα0).mp hT,
      mt (isHyperSolution_range_ofComplex_iff_odeStdPartPoly_eq_zero hα hα0).mpr hnsol⟩

/-- Under `(odeInfinitesimalPoly F f).degreeOf 0 < (odeStdPartPoly F f).natDegree`, the complex
`insola` polynomial `insolaPoly F αStar f` has degree `(odeStdPartPoly F f).natDegree` for every
`αStar : ℂ`. -/
theorem natDegree_insolaPoly_of_degreeOf_lt {F : MvPolynomial (Fin 3) ℂ} (αStar : ℂ) {f : ℂ[X]}
    (hdeg : (odeInfinitesimalPoly F f).degreeOf 0 < (odeStdPartPoly F f).natDegree) :
    (insolaPoly F αStar f).natDegree = (odeStdPartPoly F f).natDegree := by
  rw [← Polynomial.natDegree_map_eq_of_injective Hypercomplex.ofComplexHom_injective
    (insolaPoly F αStar f), ← odeEvalPoly_ofComplex,
    natDegree_odeEvalPoly_of_degreeOf_lt (αStar : ℂ*) hdeg]

/-- Under `(odeInfinitesimalPoly F f).degreeOf 0 < (odeStdPartPoly F f).natDegree`, the complex
root set `insolaZeroSet F αStar f` is nonempty and finite for every `αStar : ℂ`. -/
theorem nonempty_and_finite_insolaZeroSet_of_degreeOf_lt {F : MvPolynomial (Fin 3) ℂ} (αStar : ℂ)
    {f : ℂ[X]} (hdeg : (odeInfinitesimalPoly F f).degreeOf 0 < (odeStdPartPoly F f).natDegree) :
    (insolaZeroSet F αStar f).Nonempty ∧ (insolaZeroSet F αStar f).Finite := by
  have hd := natDegree_insolaPoly_of_degreeOf_lt αStar hdeg
  have hpos : 0 < (insolaPoly F αStar f).natDegree := hd.symm ▸ Nat.zero_lt_of_lt hdeg
  have hne : insolaPoly F αStar f ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  classical
  let S : Finset ℂ := (insolaPoly F αStar f).roots.toFinset
  have hsub : insolaZeroSet F αStar f ⊆ (S : Set ℂ) := fun t ht ↦ by
    rwa [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
  exact ⟨Complex.exists_root (Polynomial.natDegree_pos_iff_degree_pos.mp hpos),
    S.finite_toSet.subset hsub⟩

/-- For any hyper Taylor approximation `f` with `odeStdPartPoly F f ≠ 0` (`r ≠ 0`),
`insolaPoly F αStar f` has positive degree `(odeStdPartPoly F f).natDegree` and
`insolaZeroSet F αStar f` is nonempty and finite for every `αStar : ℂ`. -/
theorem IsHyperTaylorApprox.nonempty_and_finite_insolaZeroSet {F : MvPolynomial (Fin 3) ℂ}
    {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f : ℂ[X]}
    (hT : IsHyperTaylorApprox F α f) (hP : odeStdPartPoly F f ≠ 0) (αStar : ℂ) :
    (insolaPoly F αStar f).natDegree = (odeStdPartPoly F f).natDegree ∧
      0 < (insolaPoly F αStar f).natDegree ∧
      (insolaZeroSet F αStar f).Nonempty ∧
      (insolaZeroSet F αStar f).Finite := by
  have hnsol : ¬IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f :=
    mt (isHyperSolution_range_ofComplex_iff_odeStdPartPoly_eq_zero hα hα0).mp hP
  obtain ⟨-, hdeg⟩ := (isHyperLocalApprox_iff_canonical hα hα0).mp
    (hT.isHyperLocalApprox_of_not_isHyperSolution hα hnsol)
  have hd := natDegree_insolaPoly_of_degreeOf_lt αStar hdeg
  exact ⟨hd, hd.symm ▸ Nat.zero_lt_of_lt hdeg,
    nonempty_and_finite_insolaZeroSet_of_degreeOf_lt αStar hdeg⟩

/-! ### Part 4: Hyper Local Approximations & Spurious Root Clustering -/

/-- Finite-root theorem for hyper local approximations: if `α : ℂ*` is a nonzero infinitesimal and
`IsHyperLocalApprox F α f` holds, then every hypercomplex root `β` of `odeEval F α f β = 0` is
finite and its standard part `stdPart β` is a root of `odeStdPartPoly F f`. -/
theorem IsHyperLocalApprox.isFinite_and_isRoot_stdPart_of_odeEval_eq_zero
    {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0)
    {f : ℂ[X]} (hL : IsHyperLocalApprox F α f) {β : ℂ*} (hβ : odeEval F α f β = 0) :
    Hypercomplex.IsFinite β ∧ (odeStdPartPoly F f).IsRoot (Hypercomplex.stdPart β) := by
  obtain ⟨-, -, -, hninf⟩ := hL.natDegree_and_leadingCoeff_odeEvalPoly hα hα0
  have hroot : (odeEvalPoly F α f).IsRoot β := (isRoot_odeEvalPoly_iff F hα0 f β).mpr hβ
  obtain ⟨hfin, hstd_root⟩ := Hypercomplex.isFinite_of_isRoot_of_isFinite (odeEvalPoly F α f)
    (isFinite_coeff_odeEvalPoly F hα.isFinite f) hninf hroot
  rw [stdPartPoly_odeEvalPoly F hα f] at hstd_root
  exact ⟨hfin, hstd_root⟩

/-- For a hyper local approximation `f` with nonzero infinitesimal `α`, a root `β` of
`odeEval F α f β = 0` is non-infinitesimal if and only if `Hypercomplex.stdPart β ≠ 0`. -/
theorem IsHyperLocalApprox.not_isInfinitesimal_iff_stdPart_ne_zero {F : MvPolynomial (Fin 3) ℂ}
    {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f : ℂ[X]}
    (hL : IsHyperLocalApprox F α f) {β : ℂ*} (hβ : odeEval F α f β = 0) :
    ¬Hypercomplex.IsInfinitesimal β ↔ Hypercomplex.stdPart β ≠ 0 := by
  have hfin := (hL.isFinite_and_isRoot_stdPart_of_odeEval_eq_zero hα hα0 hβ).1
  exact (Hypercomplex.isInfinitesimal_iff_stdPart_eq_zero hfin).not

/-- Exact halo classification of spurious non-infinitesimal roots for hyper local approximations:
a root `β` of `odeEval F α f β = 0` is non-infinitesimal if and only if `β` is infinitely close to
a nonzero complex root `z₀` of `insolaPoly F 0 f` (`= odeStdPartPoly F f`). -/
theorem IsHyperLocalApprox.spurious_root_iff_infinitelyClose_insolaPoly_zero_root
    {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0)
    {f : ℂ[X]} (hL : IsHyperLocalApprox F α f) {β : ℂ*} (hβ : odeEval F α f β = 0) :
    ¬Hypercomplex.IsInfinitesimal β ↔
      ∃ z₀ : ℂ, z₀ ≠ 0 ∧ (insolaPoly F 0 f).IsRoot z₀ ∧
        Hypercomplex.InfinitelyClose β (z₀ : ℂ*) := by
  obtain ⟨hfin, hroot⟩ := hL.isFinite_and_isRoot_stdPart_of_odeEval_eq_zero hα hα0 hβ
  rw [hL.not_isInfinitesimal_iff_stdPart_ne_zero hα hα0 hβ, insolaPoly_zero]
  constructor
  · exact fun hne ↦ ⟨Hypercomplex.stdPart β, hne, hroot, Hypercomplex.infinitelyClose_stdPart hfin⟩
  · rintro ⟨z₀, hz₀_ne, -, hclose⟩
    rwa [(Hypercomplex.stdPart_eq_iff_infinitelyClose hfin).mpr hclose]

private theorem evalBivar_ofSeq (G : MvPolynomial (Fin 2) ℂ) (u v : ℕ → ℂ) :
    evalBivar G (Hypercomplex.ofSeq u) (Hypercomplex.ofSeq v) =
      Hypercomplex.ofSeq (fun k ↦ MvPolynomial.eval ![u k, v k] G) := by
  rw [evalBivar_def]
  let ψ₁ : MvPolynomial (Fin 2) ℂ →+* ℂ* :=
    MvPolynomial.eval₂Hom Hypercomplex.ofComplexHom ![Hypercomplex.ofSeq u, Hypercomplex.ofSeq v]
  let ψ₂ : MvPolynomial (Fin 2) ℂ →+* ℂ* :=
    Hypercomplex.ofSeqRingHom.comp
      { toFun := fun H k ↦ MvPolynomial.eval ![u k, v k] H
        map_one' := by ext k; simp
        map_mul' := fun _ _ ↦ by ext k; simp
        map_zero' := by ext k; simp
        map_add' := fun _ _ ↦ by ext k; simp }
  have h : ψ₁ = ψ₂ := by
    apply MvPolynomial.ringHom_ext'
    · ext1 c; simp [ψ₁, ψ₂]
    · intro i; fin_cases i <;> simp [ψ₁, ψ₂]
  simpa only [ψ₁, ψ₂, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, Hypercomplex.coe_ofSeqRingHom] using RingHom.congr_fun h G

private theorem isInfinitesimal_ofSeq_of_tendsto_zero {u : ℕ → ℂ}
    (hu : Tendsto u (hyperfilter ℕ) (𝓝 0)) :
    Hypercomplex.IsInfinitesimal (Hypercomplex.ofSeq u) :=
  (Hypercomplex.isInfinitesimal_iff_stdPart_eq_zero
    ((Hypercomplex.isFinite_ofSeq_iff_tendsto u).mpr ⟨0, hu⟩)).mpr
    (Hypercomplex.stdPart_ofSeq_of_tendsto hu)

/-- Ultrafilter convergence of root-filtered `insola` sequences for hyper local approximations:
if `αSeq → 0` with `αSeq k ≠ 0` and `tSeq k ∈ insolaZeroSet F (αSeq k) f` is eventually separated
by some `η > 0` from all nonzero complex roots of `insolaPoly F 0 f`, then `tSeq → 0`. -/
theorem tendsto_zero_of_insolaZeroSet_filtered_of_isHyperLocalApprox
    {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0)
    {f : ℂ[X]} (hL : IsHyperLocalApprox F α f) {αSeq tSeq : ℕ → ℂ}
    (hαSeq : Tendsto αSeq atTop (𝓝 0)) (hαSeq_ne : ∀ k, αSeq k ≠ 0)
    (htSeq : ∀ k, tSeq k ∈ insolaZeroSet F (αSeq k) f) {η : ℝ} (hη : 0 < η)
    (hsep : ∀ z : ℂ, (insolaPoly F 0 f).IsRoot z → z ≠ 0 → ∀ᶠ k in atTop, η ≤ ‖tSeq k - z‖) :
    Tendsto tSeq atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨δ, hδ, hsub⟩ := hnot
  let φ : ℕ → ℕ := fun k ↦ (hsub k).choose
  have hφ_top : Tendsto φ atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hsub k).choose_spec.1) tendsto_id
  let α' : ℂ* := Hypercomplex.ofSeq (αSeq ∘ φ)
  let β' : ℂ* := Hypercomplex.ofSeq (tSeq ∘ φ)
  have hα'_inf : Hypercomplex.IsInfinitesimal α' :=
    isInfinitesimal_ofSeq_of_tendsto_zero
      ((hαSeq.comp hφ_top).mono_left Nat.hyperfilter_le_atTop)
  have hα'_ne : α' ≠ 0 :=
    Hypercomplex.ofSeq_ne_zero_iff.mpr (Eventually.of_forall fun k ↦ hαSeq_ne (φ k))
  have hL' : IsHyperLocalApprox F α' f :=
    (isHyperLocalApprox_iff_canonical hα'_inf hα'_ne).mpr
      ((isHyperLocalApprox_iff_canonical hα hα0).mp hL)
  have hβ'_zero : odeEval F α' f β' = 0 := by
    rw [odeEval_eq_evalBivar F hα'_ne, evalBivar_ofSeq]
    refine Hypercomplex.ofSeq_eq_zero_iff.mpr (Eventually.of_forall fun k ↦ ?_)
    rw [← eval_insolaPoly_eq_mvEval]; exact htSeq (φ k)
  obtain ⟨hβ'_fin, hβ'_root⟩ :=
    hL'.isFinite_and_isRoot_stdPart_of_odeEval_eq_zero hα'_inf hα'_ne hβ'_zero
  set z₀ : ℂ := Hypercomplex.stdPart β'
  have hz₀_eq_zero : z₀ = 0 := by
    by_contra hz₀_ne
    have hroot0 : (insolaPoly F 0 f).IsRoot z₀ := by rwa [insolaPoly_zero]
    have hfar : ∀ᶠ k in hyperfilter ℕ, η ≤ ‖tSeq (φ k) - z₀‖ :=
      (hφ_top.eventually (hsep z₀ hroot0 hz₀_ne)).filter_mono Nat.hyperfilter_le_atTop
    have hnear : ∀ᶠ k in hyperfilter ℕ, dist (tSeq (φ k)) z₀ < η :=
      Metric.tendsto_nhds.mp (Hypercomplex.tendsto_ofSeq_of_isFinite hβ'_fin) η hη
    obtain ⟨k, hk_far, hk_near⟩ := (hfar.and hnear).exists
    rw [dist_eq_norm] at hk_near; linarith
  have hβ'_inf : Hypercomplex.IsInfinitesimal β' :=
    (Hypercomplex.isInfinitesimal_iff_stdPart_eq_zero hβ'_fin).mpr hz₀_eq_zero
  have hlt : β'.abs < (δ : ℝ*) := Hypercomplex.isInfinitesimal_iff_forall_lt.mp hβ'_inf δ hδ
  have hge : (δ : ℝ*) ≤ β'.abs := by
    rw [Hypercomplex.abs_ofSeq]
    exact Filter.Germ.coe_le.mpr (Eventually.of_forall fun k ↦ by
      simpa [φ, dist_zero_right] using (hsub k).choose_spec.2)
  exact not_lt_of_ge hge hlt

/-- Scaling convergence `tSeq → 0` as `αSeq → 0` for `insola` on hyper Taylor approximations:
if `IsHyperTaylorApprox F α f` and `odeStdPartPoly F f ≠ 0` (`r ≠ 0`), then for every sequence
`αSeq : ℕ → ℂ` tending to `0` with `αSeq k ≠ 0` and every root choice
`tSeq k ∈ insolaZeroSet F (αSeq k) f`, `tSeq` converges to `0`. -/
theorem tendsto_zero_of_insolaZeroSet_of_isHyperTaylorApprox {F : MvPolynomial (Fin 3) ℂ}
    {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f : ℂ[X]}
    (hT : IsHyperTaylorApprox F α f) (hP : odeStdPartPoly F f ≠ 0) {αSeq tSeq : ℕ → ℂ}
    (hαSeq : Tendsto αSeq atTop (𝓝 0)) (hαSeq_ne : ∀ k, αSeq k ≠ 0)
    (htSeq : ∀ k, tSeq k ∈ insolaZeroSet F (αSeq k) f) :
    Tendsto tSeq atTop (𝓝 0) := by
  have hnsol : ¬IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f :=
    mt (isHyperSolution_range_ofComplex_iff_odeStdPartPoly_eq_zero hα hα0).mp hP
  have hL : IsHyperLocalApprox F α f := hT.isHyperLocalApprox_of_not_isHyperSolution hα hnsol
  obtain ⟨n, r, hn, -, hmon⟩ := (isHyperTaylorApprox_iff_canonical hα hα0).mp hT
  have hr : r ≠ 0 := by rintro rfl; rw [Polynomial.monomial_zero_right] at hmon; exact hP hmon
  refine tendsto_zero_of_insolaZeroSet_filtered_of_isHyperLocalApprox hα hα0 hL hαSeq hαSeq_ne
    htSeq zero_lt_one fun z hz hz_ne ↦ ?_
  rw [insolaPoly_zero, Polynomial.IsRoot.def, hmon, Polynomial.eval_monomial, mul_eq_zero,
    pow_eq_zero_iff hn.ne'] at hz
  exact absurd (hz.resolve_left hr) hz_ne

/-! ### Concrete Spurious-Root Witness on `odeCircle`: `sinTaylor3` -/

/-- Cubic Taylor polynomial `X - (1 / 6) * X ^ 3` of `sin` at `0`. -/
def sinTaylor3 : ℂ[X] := Polynomial.X - Polynomial.C (1 / 6) * Polynomial.X ^ 3

theorem sinTaylor3_def : sinTaylor3 = Polynomial.X - Polynomial.C (1 / 6) * Polynomial.X ^ 3 := by
  rfl

@[simp]
theorem eval_zero_sinTaylor3 : sinTaylor3.eval 0 = 0 := by simp [sinTaylor3_def]

@[simp]
theorem coeff_one_sinTaylor3 : sinTaylor3.coeff 1 = 1 := by
  simp [sinTaylor3_def, Polynomial.coeff_X_pow]

/-- Exact standard-part polynomial of `odeCircle = Z ^ 2 + Y ^ 2 - 1` at `sinTaylor3`:
`(1 / 36) * X ^ 4 * (X ^ 2 - 3)`. -/
theorem odeStdPartPoly_odeCircle_sinTaylor3 :
    odeStdPartPoly odeCircle sinTaylor3 =
      Polynomial.C (1 / 36) * Polynomial.X ^ 4 * (Polynomial.X ^ 2 - 3) := by
  apply Polynomial.funext; intro z; simp [odeCircle_def, sinTaylor3_def]; ring

private theorem odeStdPartPoly_odeCircle_sinTaylor3_sub :
    odeStdPartPoly odeCircle sinTaylor3 =
      Polynomial.C (1 / 36) * Polynomial.X ^ 6 - Polynomial.C (1 / 12) * Polynomial.X ^ 4 := by
  rw [odeStdPartPoly_odeCircle_sinTaylor3]; apply Polynomial.funext; intro z; simp; ring

private theorem natDegree_odeStdPartPoly_odeCircle_sinTaylor3 :
    (odeStdPartPoly odeCircle sinTaylor3).natDegree = 6 := by
  rw [odeStdPartPoly_odeCircle_sinTaylor3_sub]
  have hc6 : (Polynomial.C (1 / 36 : ℂ) * Polynomial.X ^ 6 -
      Polynomial.C (1 / 12 : ℂ) * Polynomial.X ^ 4).coeff 6 ≠ 0 := by
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  refine le_antisymm ((Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_))
    (Polynomial.le_natDegree_of_ne_zero hc6)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

private theorem degreeOf_zero_le_of_add {G₁ G₂ : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (h₁ : G₁.degreeOf 0 ≤ d) (h₂ : G₂.degreeOf 0 ≤ d) : (G₁ + G₂).degreeOf 0 ≤ d :=
  (MvPolynomial.degreeOf_add_le 0 G₁ G₂).trans (max_le h₁ h₂)

private theorem degreeOf_zero_le_of_sub {G₁ G₂ : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (h₁ : G₁.degreeOf 0 ≤ d) (h₂ : G₂.degreeOf 0 ≤ d) : (G₁ - G₂).degreeOf 0 ≤ d := by
  rw [sub_eq_add_neg]; exact degreeOf_zero_le_of_add h₁ (by simpa using h₂)

/-- For every nonzero infinitesimal `α : ℂ*`, `sinTaylor3` is a hyper local approximation of
`odeCircle` that is NOT a hyper Taylor approximation. -/
theorem isHyperLocalApprox_and_not_isHyperTaylorApprox_sinTaylor3 {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    IsHyperLocalApprox odeCircle α sinTaylor3 ∧ ¬IsHyperTaylorApprox odeCircle α sinTaylor3 := by
  let L : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C (1 / 2) * bivarX + MvPolynomial.C (1 / 6) * bivarY
  let G : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C (-2) * (1 - MvPolynomial.C (1 / 2) * bivarX ^ 2) * L + bivarY * L ^ 2
  have hL_deg : L.degreeOf 0 ≤ 1 :=
    degreeOf_zero_le_of_add ((MvPolynomial.degreeOf_C_mul_le bivarX 0 _).trans (by simp))
      ((MvPolynomial.degreeOf_C_mul_le bivarY 0 _).trans (by simp))
  have hQ_deg : (1 - MvPolynomial.C (1 / 2) * bivarX ^ 2).degreeOf 0 ≤ 2 :=
    degreeOf_zero_le_of_sub (by simp) ((MvPolynomial.degreeOf_C_mul_le (bivarX ^ 2) 0 _).trans
      ((MvPolynomial.degreeOf_pow_le 0 bivarX 2).trans (by simp)))
  have hG_deg : G.degreeOf 0 ≤ 3 := by
    refine degreeOf_zero_le_of_add ?_ ?_
    · have h1 := (MvPolynomial.degreeOf_C_mul_le _ 0 (-2)).trans hQ_deg
      exact (MvPolynomial.degreeOf_mul_le 0 _ L).trans (by omega)
    · have hL2 : (L ^ 2).degreeOf 0 ≤ 2 := (MvPolynomial.degreeOf_pow_le 0 L 2).trans (by omega)
      exact (MvPolynomial.degreeOf_mul_le 0 bivarY (L ^ 2)).trans
        (by rw [degreeOf_zero_bivarY]; omega)
  have hdecomp : ∀ x : ℂ*, odeEval odeCircle α sinTaylor3 x =
      (odeStdPartPoly odeCircle sinTaylor3).eval₂ Hypercomplex.ofComplexHom x +
        α * evalBivar G x α := fun x ↦ by
    have hderiv : hyperDeriv α sinTaylor3 x =
        1 - (1 / 2 : ℂ*) * x ^ 2 - α * ((1 / 2 : ℂ*) * x + (1 / 6 : ℂ*) * α) := by
      simp only [sinTaylor3_def, hyperDeriv_def, Polynomial.eval₂_sub, Polynomial.eval₂_X,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
        Hypercomplex.coe_ofComplexHom, Hypercomplex.ofComplex_div, Hypercomplex.ofComplex_one,
        ofComplex_ofNat]
      rw [div_eq_iff hα0]; ring
    rw [odeStdPartPoly_odeCircle_sinTaylor3, odeCircle_def]
    simp only [odeEval_sub, odeEval_add, odeEval_pow, odeEval_varZ, odeEval_varY, odeEval_one,
      hderiv]
    simp only [sinTaylor3_def, G, L, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_ofNat, evalBivar_add,
      evalBivar_mul, evalBivar_sub, evalBivar_pow, evalBivar_one, evalBivar_C, evalBivar_bivarX,
      evalBivar_bivarY, Hypercomplex.coe_ofComplexHom, Hypercomplex.ofComplex_div,
      Hypercomplex.ofComplex_neg, Hypercomplex.ofComplex_one, ofComplex_ofNat]
    ring
  obtain ⟨-, hG_eq⟩ := eq_odeStdPartPoly_and_odeInfinitesimalPoly hα hα0 hdecomp
  have hP0 : (odeStdPartPoly odeCircle sinTaylor3).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, odeStdPartPoly_odeCircle_sinTaylor3]; norm_num
  refine ⟨(isHyperLocalApprox_iff_canonical hα hα0).mpr
    ⟨hP0, by rw [← hG_eq, natDegree_odeStdPartPoly_odeCircle_sinTaylor3]; omega⟩, ?_⟩
  rw [isHyperTaylorApprox_iff_canonical hα hα0]
  rintro ⟨n, r, -, -, hmon⟩
  have hc4 : (odeStdPartPoly odeCircle sinTaylor3).coeff 4 ≠ 0 := by
    rw [odeStdPartPoly_odeCircle_sinTaylor3_sub]
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hc6 : (odeStdPartPoly odeCircle sinTaylor3).coeff 6 ≠ 0 := by
    rw [odeStdPartPoly_odeCircle_sinTaylor3_sub]
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hn4 : n = 4
  · subst hn4; exact hc6 (by simp [hmon, Polynomial.coeff_monomial])
  · exact hc4 (by simp [hmon, Polynomial.coeff_monomial, hn4])

private theorem isFinite_and_stdPart_multiset_prod (m : Multiset ℂ*)
    (hm : ∀ x ∈ m, Hypercomplex.IsFinite x) :
    Hypercomplex.IsFinite m.prod ∧
      Hypercomplex.stdPart m.prod = (m.map Hypercomplex.stdPart).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : Hypercomplex.IsFinite a := hm a (Multiset.mem_cons_self a s)
    obtain ⟨hs_fin, hs_std⟩ := ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    exact ⟨ha.mul hs_fin, by rw [Hypercomplex.stdPart_mul ha hs_fin, hs_std]⟩

private theorem stdPart_eval_eq_prod_roots_of_isHyperLocalApprox {F : MvPolynomial (Fin 3) ℂ}
    {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f : ℂ[X]}
    (hL : IsHyperLocalApprox F α f) (c : ℂ) :
    (odeStdPartPoly F f).eval c =
      (odeStdPartPoly F f).leadingCoeff *
        ((odeEvalPoly F α f).roots.map fun r ↦ c - Hypercomplex.stdPart r).prod := by
  let q : ℂ*[X] := odeEvalPoly F α f
  obtain ⟨-, hdeg⟩ := (isHyperLocalApprox_iff_canonical hα hα0).mp hL
  have hpos : 0 < q.natDegree :=
    (natDegree_odeEvalPoly_of_degreeOf_lt α hdeg).symm ▸ Nat.zero_lt_of_lt hdeg
  have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  have hfac : q.eval (c : ℂ*) = q.leadingCoeff * (q.roots.map fun r ↦ (c : ℂ*) - r).prod := by
    conv_lhs => rw [(IsAlgClosed.splits q).eq_prod_roots]
    simp [Polynomial.eval_multiset_prod]
  have hroots_fin : ∀ r ∈ q.roots, Hypercomplex.IsFinite r := fun r hr ↦
    (hL.isFinite_and_isRoot_stdPart_of_odeEval_eq_zero hα hα0
      ((isRoot_odeEvalPoly_iff F hα0 f r).mp ((Polynomial.mem_roots hq_ne).mp hr))).1
  have hmap_fin : ∀ u ∈ q.roots.map (fun r ↦ (c : ℂ*) - r), Hypercomplex.IsFinite u := by
    rintro u hu; rcases Multiset.mem_map.mp hu with ⟨r, hr, rfl⟩
    exact (Hypercomplex.isFinite_ofComplex c).sub (hroots_fin r hr)
  obtain ⟨hprod_fin, hprod_std⟩ := isFinite_and_stdPart_multiset_prod _ hmap_fin
  have hlhs : Hypercomplex.stdPart (q.eval (c : ℂ*)) = (odeStdPartPoly F f).eval c := by
    rw [Hypercomplex.stdPart_eval (isFinite_coeff_odeEvalPoly F hα.isFinite f)
      (Hypercomplex.isFinite_ofComplex c), stdPartPoly_odeEvalPoly F hα f,
      Hypercomplex.stdPart_ofComplex]
  rw [← hlhs, hfac, leadingCoeff_odeEvalPoly_of_degreeOf_lt α hdeg,
    Hypercomplex.stdPart_mul (Hypercomplex.isFinite_ofComplex _) hprod_fin,
    Hypercomplex.stdPart_ofComplex, hprod_std, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun r hr ↦ ?_
  rw [Function.comp_apply,
    Hypercomplex.stdPart_sub (Hypercomplex.isFinite_ofComplex c) (hroots_fin r hr),
    Hypercomplex.stdPart_ofComplex]

/-- For every nonzero infinitesimal `α : ℂ*`, `odeEval odeCircle α sinTaylor3` admits both an
exact infinitesimal root `β₀ ∈ infinitesimalZeroSet odeCircle α sinTaylor3` and a finite
non-infinitesimal spurious root `β₁ : ℂ*`. -/
theorem exists_infinitesimal_and_spurious_roots_odeCircle_sinTaylor3 {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    (∃ β₀ : ℂ*, β₀ ∈ infinitesimalZeroSet odeCircle α sinTaylor3) ∧
      ∃ β₁ : ℂ*, odeEval odeCircle α sinTaylor3 β₁ = 0 ∧
        Hypercomplex.IsFinite β₁ ∧ ¬Hypercomplex.IsInfinitesimal β₁ := by
  have hL : IsHyperLocalApprox odeCircle α sinTaylor3 :=
    (isHyperLocalApprox_and_not_isHyperTaylorApprox_sinTaylor3 hα hα0).1
  obtain ⟨-, hpos, -, -⟩ := hL.natDegree_and_leadingCoeff_odeEvalPoly hα hα0
  set q : ℂ*[X] := odeEvalPoly odeCircle α sinTaylor3
  have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  have hlead : (odeStdPartPoly odeCircle sinTaylor3).leadingCoeff = 1 / 36 := by
    rw [Polynomial.leadingCoeff, natDegree_odeStdPartPoly_odeCircle_sinTaylor3,
      odeStdPartPoly_odeCircle_sinTaylor3_sub]
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  refine ⟨?_, ?_⟩
  · have h0 := stdPart_eval_eq_prod_roots_of_isHyperLocalApprox hα hα0 hL 0
    have heval0 : (odeStdPartPoly odeCircle sinTaylor3).eval 0 = 0 := by
      rw [odeStdPartPoly_odeCircle_sinTaylor3]; norm_num
    rw [heval0, hlead, eq_comm, mul_eq_zero] at h0
    have hprod0 := h0.resolve_left (by norm_num)
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod0
    rcases hprod0 with ⟨β₀, hβ₀_mem, hβ₀_std⟩
    have hβ₀_zero : odeEval odeCircle α sinTaylor3 β₀ = 0 :=
      (isRoot_odeEvalPoly_iff odeCircle hα0 sinTaylor3 β₀).mp
        ((Polynomial.mem_roots hq_ne).mp hβ₀_mem)
    have hβ₀_fin : Hypercomplex.IsFinite β₀ :=
      (hL.isFinite_and_isRoot_stdPart_of_odeEval_eq_zero hα hα0 hβ₀_zero).1
    have hstd0 : Hypercomplex.stdPart β₀ = 0 := by linear_combination -hβ₀_std
    exact ⟨β₀, (Hypercomplex.isInfinitesimal_iff_stdPart_eq_zero hβ₀_fin).mpr hstd0, hβ₀_zero⟩
  · by_contra hall; push Not at hall
    have h1 := stdPart_eval_eq_prod_roots_of_isHyperLocalApprox hα hα0 hL 1
    have heval1 : (odeStdPartPoly odeCircle sinTaylor3).eval 1 = -(1 / 18 : ℂ) := by
      rw [odeStdPartPoly_odeCircle_sinTaylor3]; norm_num
    have hprod1 : (q.roots.map fun r ↦ (1 : ℂ) - Hypercomplex.stdPart r).prod = 1 := by
      refine Multiset.prod_eq_one fun u hu ↦ ?_
      rcases Multiset.mem_map.mp hu with ⟨r, hr, rfl⟩
      have hr_zero : odeEval odeCircle α sinTaylor3 r = 0 :=
        (isRoot_odeEvalPoly_iff odeCircle hα0 sinTaylor3 r).mp
          ((Polynomial.mem_roots hq_ne).mp hr)
      have hr_fin : Hypercomplex.IsFinite r :=
        (hL.isFinite_and_isRoot_stdPart_of_odeEval_eq_zero hα hα0 hr_zero).1
      simp [Hypercomplex.stdPart_eq_zero_of_isInfinitesimal (hall r hr_zero hr_fin)]
    rw [heval1, hlead, hprod1, mul_one] at h1; norm_num at h1

/-- Every non-infinitesimal root `β` of `odeEval odeCircle α sinTaylor3 β = 0` clusters infinitely
closely around either `√3` or `-√3`. -/
theorem spurious_root_odeCircle_sinTaylor3_infinitelyClose_sqrt_three {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {β : ℂ*}
    (hβ : odeEval odeCircle α sinTaylor3 β = 0) (hninf : ¬Hypercomplex.IsInfinitesimal β) :
    Hypercomplex.InfinitelyClose β ((Real.sqrt 3 : ℂ) : ℂ*) ∨
      Hypercomplex.InfinitelyClose β (-((Real.sqrt 3 : ℂ) : ℂ*)) := by
  have hL : IsHyperLocalApprox odeCircle α sinTaylor3 :=
    (isHyperLocalApprox_and_not_isHyperTaylorApprox_sinTaylor3 hα hα0).1
  obtain ⟨hfin, hroot⟩ := hL.isFinite_and_isRoot_stdPart_of_odeEval_eq_zero hα hα0 hβ
  have hz_ne : Hypercomplex.stdPart β ≠ 0 :=
    (hL.not_isInfinitesimal_iff_stdPart_ne_zero hα hα0 hβ).mp hninf
  rw [Polynomial.IsRoot.def, odeStdPartPoly_odeCircle_sinTaylor3] at hroot
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_ofNat] at hroot
  have hsq : Hypercomplex.stdPart β ^ 2 - 3 = 0 :=
    (mul_eq_zero.mp hroot).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 4 hz_ne))
  have hs3 : ((Real.sqrt 3 : ℂ)) ^ 2 = (3 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs3.symm ▸ sub_eq_zero.mp hsq) with hpos | hneg
  · exact Or.inl ((Hypercomplex.stdPart_eq_iff_infinitelyClose hfin).mp hpos)
  · exact Or.inr (by
      rw [← Hypercomplex.ofComplex_neg]
      exact (Hypercomplex.stdPart_eq_iff_infinitelyClose hfin).mp hneg)

/-! ### Part 5: Intended-Domain Joint Non-Vacuity -/

/-- Joint intended-domain non-vacuity witness at `α = (Hyperreal.epsilon : ℂ*)`, `F = odeExp`, and
`f = expTaylor3`, simultaneously verifying all hypotheses and conclusions of the algebraic recipe
and `insola` theory on a genuine non-polynomial exponential initial value problem. -/
theorem intended_domain_nonvacuity_expTaylor3 :
    Hypercomplex.IsInfinitesimal (ε : ℂ*) ∧
      (ε : ℂ*) ≠ 0 ∧
      expTaylor3.eval 0 = 1 ∧
      IsHyperTaylorApprox odeExp (ε : ℂ*) expTaylor3 ∧
      ¬IsHyperSolution odeExp (ε : ℂ*) (Set.range Hypercomplex.ofComplex) expTaylor3 ∧
      IsHyperLocalApprox odeExp (ε : ℂ*) expTaylor3 ∧
      IsHyperSolution odeExp (ε : ℂ*) {z : ℂ* | Hypercomplex.IsInfinitesimal z} expTaylor3 ∧
      (infinitesimalZeroSet odeExp (ε : ℂ*) expTaylor3).Nonempty ∧
      (infinitesimalZeroSet odeExp (ε : ℂ*) expTaylor3).Finite := by
  obtain ⟨hε, hε0⟩ := Hypercomplex.epsilon_hypercomplex_isInfinitesimal
  have hf0 : expTaylor3.eval 0 = 1 := by simp [expTaylor3_def]
  have hT : IsHyperTaylorApprox odeExp (ε : ℂ*) expTaylor3 :=
    isHyperTaylorApprox_odeExp_expTaylor3 hε0
  have hnsol : ¬IsHyperSolution odeExp (ε : ℂ*) (Set.range Hypercomplex.ofComplex) expTaylor3 :=
    not_isHyperSolution_odeExp_of_eval_zero_eq_one hε hε0 hf0
  obtain ⟨hne, hfin⟩ := hT.nonempty_and_finite_infinitesimalZeroSet hε hε0 hnsol
  exact ⟨hε, hε0, hf0, hT, hnsol, isHyperLocalApprox_odeExp_expTaylor3 hε0,
    isHyperSolution_odeExp_expTaylor3 hε hε0, hne, hfin⟩

end
end Papers.arxiv_2006_08395
