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

public import PaperLib.Analysis.Complex.Hypercomplex
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Sequences

/-!
# Hyper-Solutions, Hyper Taylor Approximations, and Hyper Local Approximations

This module formalizes Sections 1 and 2 of Marcus Weber's `arXiv:2006.08395v2` in Lean with
standard axioms, developing the nonstandard derivative bridge over `ℝ*` and the algebraic theory
of polynomial ordinary differential equations over the hypercomplex field `ℂ*`.

## Main declarations

* **Section 1**: `continuousAt_iff_mk_map_sub_pos`, `stdPart_hyperreal_diffQuot_of_hasDerivAt`,
  `hasDerivAt_iff_stdPart_diffQuot`.
* **Section 2 — Polynomial ODEs & decomposition**: `varZ`, `varY`, `varX`, `bivarX`, `bivarY`,
  `evalBivar`, `hyperDeriv`, `polyDiffQuot`, `odeEval`, `odeResidualPoly`, `odeStdPartPoly`,
  `odeInfinitesimalPoly`, `odeResidualPoly_eq`, `odeEval_decomp`, `stdPart_odeEval`,
  `eval₂_ofComplexHom_eq_zero_iff_of_isInfinitesimal`, `evalBivar_injective_of_isInfinitesimal`,
  `eq_odeStdPartPoly_and_odeInfinitesimalPoly`.
* **Section 2 — Solution hierarchy & main theorem**: `IsHyperSolution`, `IsHyperTaylorApprox`,
  `IsHyperLocalApprox`, `isHyperTaylorApprox_iff_canonical`, `isHyperLocalApprox_iff_canonical`,
  `theorem1_i_isHyperSolution_iff`, `isInfinitesimal_of_odeEval_eq_zero_of_monomial`,
  `IsHyperTaylorApprox.isInfinitesimal_of_odeEval_eq_zero`,
  `isHyperSolution_infinitesimals_of_constantCoeff_eq_zero`,
  `isHyperSolution_infinitesimals_iff_constantCoeff_eq_zero`,
  `IsHyperSolution.isHyperTaylorApprox`, `isHyperLocalApprox_of_monomial_ne_zero`,
  `IsHyperTaylorApprox.isHyperLocalApprox_of_not_isHyperSolution`.
* **Section 2 — Examples & tables**: `odeEx1`, `example1_epsilon_counterexample`,
  `example1_isHyperTaylorApprox_and_not_isHyperLocalApprox`, `odeExp`, `expTaylor3`,
  `expPerturbed3`, `odeCircle`, `quadTemplate`, `odeLog1`, `odeInvSq`, `odePolyCubic`,
  `odeSinSqrt`, `odeExpInvSq`.

## Source correspondence

Corresponds to `arXiv:2006.08395v2` (`mycitations.tex`), Sections 1 and 2: Equations (1)–(2),
Examples 1–3, Definitions 1–3, Tables 2–3, and Theorem 1(i)–(iv).

## Implementation notes

Under Definition 2, `r = 0` yields `odeStdPartPoly F f = 0`, for which Definition 3's strict degree
bound `(finSuccEquiv ℂ 1 G).degree < P.degree` fails (witnessed on Example 1 by
`example1_isHyperTaylorApprox_and_not_isHyperLocalApprox`). Requiring `r ≠ 0` (equivalently
`¬IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f`, matching Theorem 1(ii)) gives the
implication (`isHyperLocalApprox_of_monomial_ne_zero`,
`IsHyperTaylorApprox.isHyperLocalApprox_of_not_isHyperSolution`). See `README.md`
(`## Formalization Notes`) for full discussion.
-/

public section

namespace Papers.arxiv_2006_08395

open Filter Polynomial
open scoped Hyperreal Hypercomplex Topology

noncomputable section

/-! ### Section 1: Nonstandard Continuity and Derivative Bridge over `ℝ*` -/

private theorem hyperreal_tendsto_zero_of_mk_pos {dx : ℝ*} (hdx : 0 < ArchimedeanClass.mk dx) :
    dx.Tendsto (𝓝 0) :=
  Hyperreal.tendsto_iff_forall.mpr
    ⟨fun _ hs ↦ (ArchimedeanClass.lt_of_neg_of_archimedean Hyperreal.coeRingHom hdx hs).le,
     fun _ hs ↦ (ArchimedeanClass.lt_of_pos_of_archimedean Hyperreal.coeRingHom hdx hs).le⟩

private theorem hyperreal_tendsto_stdPart_of_mk_nonneg {q : ℝ*}
    (hq : 0 ≤ ArchimedeanClass.mk q) :
    q.Tendsto (𝓝 (ArchimedeanClass.stdPart q)) :=
  Hyperreal.tendsto_iff_forall.mpr
    ⟨fun _ hs ↦ (ArchimedeanClass.lt_of_lt_stdPart Hyperreal.coeRingHom hq hs).le,
     fun _ hs ↦ (ArchimedeanClass.lt_of_stdPart_lt Hyperreal.coeRingHom hq hs).le⟩

private theorem ofSeq_ne_zero_eventually {s : ℕ → ℝ} (hs : Hyperreal.ofSeq s ≠ 0) :
    ∀ᶠ n in hyperfilter ℕ, s n ≠ 0 := by
  simp only [ne_eq, Ultrafilter.eventually_not]
  exact fun h0 ↦ hs (Filter.Germ.coe_eq.mpr h0)

private theorem map_add_ofSeq_sub (g : ℝ → ℝ) (x : ℝ) (s : ℕ → ℝ) :
    id (α := ℝ*) (((x : ℝ*) + Hyperreal.ofSeq s).map g) - (g x : ℝ*) =
      Hyperreal.ofSeq (fun n ↦ g (x + s n) - g x) := rfl

private theorem diffQuot_ofSeq_eq (g : ℝ → ℝ) (x : ℝ) (s : ℕ → ℝ) :
    (id (α := ℝ*) (((x : ℝ*) + Hyperreal.ofSeq s).map g) - (g x : ℝ*)) / Hyperreal.ofSeq s =
      Hyperreal.ofSeq (fun n ↦ (g (x + s n) - g x) / s n) := rfl

private theorem seq_tendsto_of_hyperfilter_subseq {v : ℕ → ℝ} {y : ℝ}
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → Tendsto (v ∘ φ) (hyperfilter ℕ) (𝓝 y)) :
    Tendsto v atTop (𝓝 y) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hsub⟩ := hnot
  let φ : ℕ → ℕ := fun k ↦ (hsub k).choose
  have hφ_top : Tendsto φ atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hsub k).choose_spec.1) tendsto_id
  obtain ⟨k, hk1, hk2⟩ := ((Metric.tendsto_nhds.mp (h φ hφ_top) δ hδ).and
    (Eventually.of_forall fun k ↦ (hsub k).choose_spec.2)).exists
  simp only [Function.comp_apply] at hk1
  linarith

/-- A real function `g : ℝ → ℝ` is continuous at `x : ℝ` if and only if for every infinitesimal
hyperreal increment `dx : ℝ*`, `id (α := ℝ*) (((x : ℝ*) + dx).map g) - (g x : ℝ*)` is
infinitesimal. -/
theorem continuousAt_iff_mk_map_sub_pos {g : ℝ → ℝ} {x : ℝ} :
    ContinuousAt g x ↔
      ∀ dx : ℝ*, 0 < ArchimedeanClass.mk dx →
        0 < ArchimedeanClass.mk (id (α := ℝ*) (((x : ℝ*) + dx).map g) - (g x : ℝ*)) := by
  refine ⟨fun hg dx hdx ↦ ?_, fun h ↦ ?_⟩
  · rcases Hyperreal.ofSeq_surjective dx with ⟨s, rfl⟩
    have hs0 : Tendsto s (hyperfilter ℕ) (𝓝 0) :=
      Hyperreal.tendsto_ofSeq.mp (hyperreal_tendsto_zero_of_mk_pos hdx)
    have hadd : Tendsto (fun n ↦ x + s n) (hyperfilter ℕ) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add hs0
    have hlim : Tendsto (fun n ↦ g (x + s n) - g x) (hyperfilter ℕ) (𝓝 0) := by
      simpa [sub_self] using (hg.tendsto.comp hadd).sub (tendsto_const_nhds (x := g x))
    rw [map_add_ofSeq_sub]
    exact Hyperreal.archimedeanClassMk_pos_of_tendsto (Hyperreal.tendsto_ofSeq.mpr hlim)
  · rw [ContinuousAt, tendsto_iff_seq_tendsto]
    intro u hu
    refine seq_tendsto_of_hyperfilter_subseq fun φ hφ ↦ ?_
    let s : ℕ → ℝ := fun k ↦ u (φ k) - x
    have hs : Tendsto s (hyperfilter ℕ) (𝓝 0) :=
      ((by simpa [sub_self] using hu.sub (tendsto_const_nhds (x := x)) :
        Tendsto (fun n ↦ u n - x) atTop (𝓝 0)).comp hφ).mono_left Nat.hyperfilter_le_atTop
    have hpos := h (Hyperreal.ofSeq s)
      (Hyperreal.archimedeanClassMk_pos_of_tendsto (Hyperreal.tendsto_ofSeq.mpr hs))
    rw [map_add_ofSeq_sub] at hpos
    have htend := Hyperreal.tendsto_ofSeq.mp (hyperreal_tendsto_zero_of_mk_pos hpos)
    simpa [Function.comp_def, s] using htend.add (tendsto_const_nhds (x := g x))

/-- Nonstandard derivative formula: if `g : ℝ → ℝ` has derivative `g'` at `x : ℝ`, then for every
nonzero infinitesimal `dx : ℝ*`, the hyperreal difference quotient
`(id (α := ℝ*) (((x : ℝ*) + dx).map g) - (g x : ℝ*)) / dx` is finite and has standard part `g'`. -/
theorem stdPart_hyperreal_diffQuot_of_hasDerivAt {g : ℝ → ℝ} {x g' : ℝ}
    (hg : HasDerivAt g g' x) {dx : ℝ*} (hdx : 0 < ArchimedeanClass.mk dx) (hdx0 : dx ≠ 0) :
    0 ≤ ArchimedeanClass.mk ((id (α := ℝ*) (((x : ℝ*) + dx).map g) - (g x : ℝ*)) / dx) ∧
      ArchimedeanClass.stdPart
        ((id (α := ℝ*) (((x : ℝ*) + dx).map g) - (g x : ℝ*)) / dx) = g' := by
  rcases Hyperreal.ofSeq_surjective dx with ⟨s, rfl⟩
  have hs_nhdsNE : Tendsto s (hyperfilter ℕ) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨Hyperreal.tendsto_ofSeq.mp (hyperreal_tendsto_zero_of_mk_pos hdx),
       ofSeq_ne_zero_eventually hdx0⟩
  have hslope : Tendsto (fun n ↦ (g (x + s n) - g x) / s n) (hyperfilter ℕ) (𝓝 g') :=
    (hg.tendsto_slope_zero.comp hs_nhdsNE).congr fun n ↦ by
      simp [Function.comp_apply, smul_eq_mul, div_eq_inv_mul]
  have hq :
      ((id (α := ℝ*) (((x : ℝ*) + Hyperreal.ofSeq s).map g) - (g x : ℝ*)) /
        Hyperreal.ofSeq s).Tendsto (𝓝 g') := by
    rw [diffQuot_ofSeq_eq]; exact Hyperreal.tendsto_ofSeq.mpr hslope
  exact ⟨Hyperreal.archimedeanClassMk_nonneg_of_tendsto hq, Hyperreal.stdPart_of_tendsto hq⟩

/-- Full nonstandard characterization of the real derivative: `HasDerivAt g g' x` holds if and
only if for every nonzero infinitesimal `dx : ℝ*`, the hyperreal difference quotient
`(id (α := ℝ*) (((x : ℝ*) + dx).map g) - (g x : ℝ*)) / dx` is finite with standard part `g'`. -/
theorem hasDerivAt_iff_stdPart_diffQuot {g : ℝ → ℝ} {x g' : ℝ} :
    HasDerivAt g g' x ↔
      ∀ dx : ℝ*, 0 < ArchimedeanClass.mk dx → dx ≠ 0 →
        0 ≤ ArchimedeanClass.mk ((id (α := ℝ*) (((x : ℝ*) + dx).map g) - (g x : ℝ*)) / dx) ∧
          ArchimedeanClass.stdPart
            ((id (α := ℝ*) (((x : ℝ*) + dx).map g) - (g x : ℝ*)) / dx) = g' := by
  refine ⟨fun hg dx hdx hdx0 ↦ stdPart_hyperreal_diffQuot_of_hasDerivAt hg hdx hdx0, fun h ↦ ?_⟩
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_seq_tendsto]
  intro u hu
  obtain ⟨hu0, hu_ne⟩ := tendsto_nhdsWithin_iff.mp hu
  refine seq_tendsto_of_hyperfilter_subseq fun φ hφ ↦ ?_
  let s : ℕ → ℝ := u ∘ φ
  have hs0 : Tendsto s (hyperfilter ℕ) (𝓝 0) :=
    (hu0.comp hφ).mono_left Nat.hyperfilter_le_atTop
  have hs_ne : ∀ᶠ k in hyperfilter ℕ, s k ≠ 0 :=
    (hφ.eventually hu_ne).filter_mono Nat.hyperfilter_le_atTop
  have hdx0 : Hyperreal.ofSeq s ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk1, hk2⟩ := (hs_ne.and (Filter.Germ.coe_eq.mp h0)).exists
    exact hk1 hk2
  obtain ⟨hfin, hstd⟩ := h (Hyperreal.ofSeq s)
    (Hyperreal.archimedeanClassMk_pos_of_tendsto (Hyperreal.tendsto_ofSeq.mpr hs0)) hdx0
  have hqt := hyperreal_tendsto_stdPart_of_mk_nonneg hfin
  rw [hstd, diffQuot_ofSeq_eq, Hyperreal.tendsto_ofSeq] at hqt
  exact hqt.congr fun k ↦ by simp [s, Function.comp_apply, smul_eq_mul, div_eq_inv_mul]

/-! ### Section 2: Polynomial ODE Variables and Hypercomplex Bivariate Evaluation -/

@[simp, norm_cast]
private theorem ofComplex_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((ofNat(n) : ℂ) : ℂ*) = OfNat.ofNat n :=
  Hypercomplex.ofComplex_natCast n

private theorem stdPart_eval₂_ofComplexHom (p : ℂ[X]) {x : ℂ*} (hx : Hypercomplex.IsFinite x) :
    Hypercomplex.IsFinite (p.eval₂ Hypercomplex.ofComplexHom x) ∧
      Hypercomplex.stdPart (p.eval₂ Hypercomplex.ofComplexHom x) =
        p.eval (Hypercomplex.stdPart x) := by
  have hfin : ∀ i, Hypercomplex.IsFinite ((p.map Hypercomplex.ofComplexHom).coeff i) := fun i ↦ by
    rw [Polynomial.coeff_map, Hypercomplex.coe_ofComplexHom]
    exact Hypercomplex.isFinite_ofComplex _
  rw [Polynomial.eval₂_eq_eval_map]
  refine ⟨?_, ?_⟩
  · rw [Polynomial.eval_eq_sum_range]
    exact Hypercomplex.isFinite_sum _ _ fun i _ ↦ (hfin i).mul (hx.pow i)
  · rw [Hypercomplex.stdPart_eval hfin hx]
    congr 1; ext i; simp

/-- First indeterminate `Z` (representing `f'(x)`) in `MvPolynomial (Fin 3) ℂ`. -/
def varZ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0
/-- Second indeterminate `Y` (representing `f(x)`) in `MvPolynomial (Fin 3) ℂ`. -/
def varY : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1
/-- Third indeterminate `X` (representing `x`) in `MvPolynomial (Fin 3) ℂ`. -/
def varX : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2

theorem varZ_def : varZ = MvPolynomial.X 0 := by rfl
theorem varY_def : varY = MvPolynomial.X 1 := by rfl
theorem varX_def : varX = MvPolynomial.X 2 := by rfl

/-- First indeterminate `X` (representing `x`) in `MvPolynomial (Fin 2) ℂ`. -/
def bivarX : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0
/-- Second indeterminate `Y` (representing the infinitesimal `α`) in `MvPolynomial (Fin 2) ℂ`. -/
def bivarY : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1

theorem bivarX_def : bivarX = MvPolynomial.X 0 := by rfl
theorem bivarY_def : bivarY = MvPolynomial.X 1 := by rfl

@[simp] theorem degreeOf_zero_bivarX : bivarX.degreeOf 0 = 1 := by simp [bivarX_def]
@[simp] theorem degreeOf_zero_bivarY : bivarY.degreeOf 0 = 0 := by
  rw [bivarY_def, MvPolynomial.degreeOf_X_of_ne (by decide)]

/-- Evaluate a complex bivariate polynomial `G ∈ ℂ[X, Y]` at `(x, y) ∈ ℂ* × ℂ*`. -/
def evalBivar (G : MvPolynomial (Fin 2) ℂ) (x y : ℂ*) : ℂ* :=
  MvPolynomial.eval₂ Hypercomplex.ofComplexHom ![x, y] G
theorem evalBivar_def (G : MvPolynomial (Fin 2) ℂ) (x y : ℂ*) :
    evalBivar G x y = MvPolynomial.eval₂ Hypercomplex.ofComplexHom ![x, y] G := by rfl

@[simp, grind =] theorem evalBivar_C (c : ℂ) (x y : ℂ*) :
    evalBivar (MvPolynomial.C c) x y = (c : ℂ*) := by simp [evalBivar_def]
@[simp] theorem evalBivar_zero (x y : ℂ*) : evalBivar 0 x y = 0 := by simp [evalBivar_def]
@[simp] theorem evalBivar_one (x y : ℂ*) : evalBivar 1 x y = 1 := by simp [evalBivar_def]
@[simp, grind =] theorem evalBivar_bivarX (x y : ℂ*) : evalBivar bivarX x y = x := by
  simp [evalBivar_def, bivarX_def]
@[simp, grind =] theorem evalBivar_bivarY (x y : ℂ*) : evalBivar bivarY x y = y := by
  simp [evalBivar_def, bivarY_def]
@[simp] theorem evalBivar_X_zero (x y : ℂ*) : evalBivar (MvPolynomial.X 0) x y = x := by
  simp [evalBivar_def]
@[simp] theorem evalBivar_X_one (x y : ℂ*) : evalBivar (MvPolynomial.X 1) x y = y := by
  simp [evalBivar_def]
@[simp] theorem evalBivar_add (G₁ G₂ : MvPolynomial (Fin 2) ℂ) (x y : ℂ*) :
    evalBivar (G₁ + G₂) x y = evalBivar G₁ x y + evalBivar G₂ x y := by
  simp [evalBivar_def, MvPolynomial.eval₂_add]
@[simp] theorem evalBivar_neg (G : MvPolynomial (Fin 2) ℂ) (x y : ℂ*) :
    evalBivar (-G) x y = -evalBivar G x y := by simp [evalBivar_def, MvPolynomial.eval₂_neg]
@[simp] theorem evalBivar_sub (G₁ G₂ : MvPolynomial (Fin 2) ℂ) (x y : ℂ*) :
    evalBivar (G₁ - G₂) x y = evalBivar G₁ x y - evalBivar G₂ x y := by
  simp [evalBivar_def, MvPolynomial.eval₂_sub]
@[simp] theorem evalBivar_mul (G₁ G₂ : MvPolynomial (Fin 2) ℂ) (x y : ℂ*) :
    evalBivar (G₁ * G₂) x y = evalBivar G₁ x y * evalBivar G₂ x y := by
  simp [evalBivar_def, MvPolynomial.eval₂_mul]
@[simp] theorem evalBivar_pow (G : MvPolynomial (Fin 2) ℂ) (n : ℕ) (x y : ℂ*) :
    evalBivar (G ^ n) x y = evalBivar G x y ^ n := by simp [evalBivar_def, MvPolynomial.eval₂_pow]
@[simp] theorem evalBivar_natCast (n : ℕ) (x y : ℂ*) :
    evalBivar (n : MvPolynomial (Fin 2) ℂ) x y = n := by
  rw [← map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) n, evalBivar_C,
    Hypercomplex.ofComplex_natCast]
@[simp] theorem evalBivar_ofNat (n : ℕ) [n.AtLeastTwo] (x y : ℂ*) :
    evalBivar (ofNat(n) : MvPolynomial (Fin 2) ℂ) x y = OfNat.ofNat n := evalBivar_natCast n x y

private theorem evalBivar_aeval (G : MvPolynomial (Fin 2) ℂ) (p : ℂ[X]) (x y : ℂ*) :
    evalBivar (Polynomial.aeval G p) x y =
      p.eval₂ Hypercomplex.ofComplexHom (evalBivar G x y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, Polynomial.eval₂_add, hp, hq]
  | monomial n c => simp [MvPolynomial.algebraMap_eq, Polynomial.eval₂_monomial]

@[simp] theorem evalBivar_aeval_bivarX (p : ℂ[X]) (x y : ℂ*) :
    evalBivar (Polynomial.aeval bivarX p) x y = p.eval₂ Hypercomplex.ofComplexHom x := by
  simpa using evalBivar_aeval bivarX p x y

@[simp] theorem evalBivar_aeval_bivarY (p : ℂ[X]) (x y : ℂ*) :
    evalBivar (Polynomial.aeval bivarY p) x y = p.eval₂ Hypercomplex.ofComplexHom y := by
  simpa using evalBivar_aeval bivarY p x y

/-- Evaluating a complex bivariate polynomial at finite hypercomplex arguments yields a finite
hypercomplex number. -/
theorem isFinite_evalBivar (G : MvPolynomial (Fin 2) ℂ) {x y : ℂ*}
    (hx : Hypercomplex.IsFinite x) (hy : Hypercomplex.IsFinite y) :
    Hypercomplex.IsFinite (evalBivar G x y) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · simpa using hp.mul hx
    · simpa using hp.mul hy

/-- Standard part commutes with bivariate complex polynomial evaluation on finite arguments. -/
theorem stdPart_evalBivar (G : MvPolynomial (Fin 2) ℂ) {x y : ℂ*}
    (hx : Hypercomplex.IsFinite x) (hy : Hypercomplex.IsFinite y) :
    Hypercomplex.stdPart (evalBivar G x y) =
      MvPolynomial.eval ![Hypercomplex.stdPart x, Hypercomplex.stdPart y] G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [evalBivar_add, Hypercomplex.stdPart_add (isFinite_evalBivar p hx hy)
      (isFinite_evalBivar q hx hy), hp, hq, map_add]
  | mul_X p i hp =>
    fin_cases i
    · change Hypercomplex.stdPart (evalBivar (p * MvPolynomial.X 0) x y) =
        MvPolynomial.eval ![Hypercomplex.stdPart x, Hypercomplex.stdPart y] (p * MvPolynomial.X 0)
      rw [evalBivar_mul, evalBivar_X_zero,
        Hypercomplex.stdPart_mul (isFinite_evalBivar p hx hy) hx, hp, map_mul,
        MvPolynomial.eval_X, Matrix.cons_val_zero]
    · change Hypercomplex.stdPart (evalBivar (p * MvPolynomial.X 1) x y) =
        MvPolynomial.eval ![Hypercomplex.stdPart x, Hypercomplex.stdPart y] (p * MvPolynomial.X 1)
      rw [evalBivar_mul, evalBivar_X_one,
        Hypercomplex.stdPart_mul (isFinite_evalBivar p hx hy) hy, hp, map_mul,
        MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_zero]

/-! ### Formal Bivariate-to-Iterated Decomposition Helpers -/

private def bivarToIter : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial (ℂ[X]) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private def iterToBivar : Polynomial (ℂ[X]) →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  Polynomial.aevalTower (Polynomial.aeval bivarX) bivarY

private theorem iterToBivar_bivarToIter (G : MvPolynomial (Fin 2) ℂ) :
    iterToBivar (bivarToIter G) = G := by
  suffices h : iterToBivar.comp bivarToIter = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) from
    AlgHom.congr_fun h G
  apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [bivarToIter, iterToBivar,
    bivarX_def, bivarY_def]

private theorem iterToBivar_C (p : ℂ[X]) :
    iterToBivar (Polynomial.C p) = Polynomial.aeval bivarX p := by simp [iterToBivar]
private theorem iterToBivar_X : iterToBivar Polynomial.X = bivarY := by simp [iterToBivar]
private theorem bivarToIter_bivarY : bivarToIter bivarY = Polynomial.X := by
  simp [bivarToIter, bivarY_def]

private theorem bivarToIter_aeval_bivarX (p : ℂ[X]) :
    bivarToIter (Polynomial.aeval bivarX p) = Polynomial.C p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    simp [bivarToIter, bivarX_def, MvPolynomial.algebraMap_eq, ← Polynomial.C_mul_X_pow_eq_monomial]

private theorem aeval_X_zero_aeval_bivarX (p : ℂ[X]) :
    MvPolynomial.aeval ![Polynomial.X, (0 : ℂ[X])] (Polynomial.aeval bivarX p) = p := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs => simp [hr, hs]
  | monomial k c =>
    simp [bivarX_def, MvPolynomial.algebraMap_eq, ← Polynomial.C_mul_X_pow_eq_monomial]

private theorem eval_zero_bivarToIter (G : MvPolynomial (Fin 2) ℂ) :
    (bivarToIter G).coeff 0 = MvPolynomial.aeval ![Polynomial.X, 0] G := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  let φ : MvPolynomial (Fin 2) ℂ →+* ℂ[X] :=
    (Polynomial.evalRingHom (0 : ℂ[X])).comp bivarToIter.toRingHom
  change φ G = (MvPolynomial.aeval ![Polynomial.X, (0 : ℂ[X])]).toRingHom G
  suffices h : φ = (MvPolynomial.aeval ![Polynomial.X, (0 : ℂ[X])]).toRingHom from
    RingHom.congr_fun h G
  apply MvPolynomial.ringHom_ext'
  · ext1 c; simp [φ, bivarToIter, Polynomial.algebraMap_eq]
  · intro i; fin_cases i <;> simp [φ, bivarToIter]

private theorem aeval_X_zero_iterToBivar (Q : Polynomial (ℂ[X])) :
    MvPolynomial.aeval ![Polynomial.X, 0] (iterToBivar Q) = Q.coeff 0 := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n p =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, iterToBivar_C, iterToBivar_X,
      map_mul, map_pow, aeval_X_zero_aeval_bivarX]
    have hY : MvPolynomial.aeval ![Polynomial.X, (0 : ℂ[X])] bivarY = 0 := by simp [bivarY_def]
    rw [hY, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [zero_pow hn, hn]

/-! ### Hyper-Derivative and Formal Polynomial Difference Quotient -/

/-- Hypercomplex difference quotient `(f(x + α) - f(x)) / α` of `f ∈ ℂ[X]` with step `α ∈ ℂ*`. -/
def hyperDeriv (α : ℂ*) (f : ℂ[X]) (x : ℂ*) : ℂ* :=
  (f.eval₂ Hypercomplex.ofComplexHom (x + α) - f.eval₂ Hypercomplex.ofComplexHom x) / α

theorem hyperDeriv_def (α : ℂ*) (f : ℂ[X]) (x : ℂ*) :
    hyperDeriv α f x =
      (f.eval₂ Hypercomplex.ofComplexHom (x + α) - f.eval₂ Hypercomplex.ofComplexHom x) / α := by
  rfl

/-- Formal bivariate polynomial difference quotient `(f(X + Y) - f(X)) / Y ∈ ℂ[X, Y]`. -/
def polyDiffQuot (f : ℂ[X]) : MvPolynomial (Fin 2) ℂ :=
  iterToBivar (((f.map Polynomial.C).taylor Polynomial.X).divX)

theorem polyDiffQuot_def (f : ℂ[X]) :
    polyDiffQuot f =
      Polynomial.aevalTower (Polynomial.aeval bivarX) bivarY
        (((f.map Polynomial.C).taylor Polynomial.X).divX) := by rfl

private theorem iterToBivar_taylor_map_C (f : ℂ[X]) :
    iterToBivar ((f.map Polynomial.C).taylor Polynomial.X) =
      Polynomial.aeval (bivarX + bivarY) f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, map_add, hp, hq]
  | monomial n c =>
    simp [Polynomial.taylor_monomial, iterToBivar_C, iterToBivar_X, add_comm bivarX bivarY,
      MvPolynomial.algebraMap_eq]

/-- Exact formal polynomial identity `f(X + Y) - f(X) = Y * polyDiffQuot f` in `ℂ[X, Y]`. -/
theorem aeval_add_sub_aeval_eq_bivarY_mul_polyDiffQuot (f : ℂ[X]) :
    Polynomial.aeval (bivarX + bivarY) f - Polynomial.aeval bivarX f =
      bivarY * polyDiffQuot f := by
  let Q : Polynomial (ℂ[X]) := (f.map Polynomial.C).taylor Polynomial.X
  have hQ0 : Q.coeff 0 = f := by
    simp [Q, Polynomial.taylor_coeff_zero, Polynomial.eval_map, Polynomial.eval₂_C_X]
  have happly := congrArg iterToBivar (show Polynomial.X * Q.divX + Polynomial.C f = Q by
    simpa [hQ0] using Polynomial.X_mul_divX_add Q)
  rw [map_add, map_mul, iterToBivar_X, iterToBivar_C, iterToBivar_taylor_map_C] at happly
  change _ = bivarY * iterToBivar Q.divX
  rw [← happly]; ring

/-- Specializing `Y = 0` in `polyDiffQuot f` recovers the formal derivative `f.derivative`. -/
@[simp]
theorem aeval_X_zero_polyDiffQuot (f : ℂ[X]) :
    MvPolynomial.aeval ![Polynomial.X, 0] (polyDiffQuot f) = f.derivative := by
  change MvPolynomial.aeval ![Polynomial.X, 0]
    (iterToBivar (((f.map Polynomial.C).taylor Polynomial.X).divX)) = f.derivative
  rw [aeval_X_zero_iterToBivar, Polynomial.coeff_divX, zero_add, Polynomial.taylor_coeff_one,
    Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_C_X]

/-- Evaluating `polyDiffQuot f` at `(x, α)` with `α ≠ 0` equals `hyperDeriv α f x`. -/
theorem evalBivar_polyDiffQuot {α : ℂ*} (hα0 : α ≠ 0) (f : ℂ[X]) (x : ℂ*) :
    evalBivar (polyDiffQuot f) x α = hyperDeriv α f x := by
  have hid := congrArg (fun G ↦ evalBivar G x α) (aeval_add_sub_aeval_eq_bivarY_mul_polyDiffQuot f)
  simp only [evalBivar_sub, evalBivar_aeval, evalBivar_add, evalBivar_bivarX, evalBivar_bivarY,
    evalBivar_mul] at hid
  rw [hyperDeriv_def, eq_div_iff hα0, mul_comm]
  exact hid.symm

/-- Evaluating `polyDiffQuot f` at `(x, 0)` recovers the formal derivative `f.derivative` at `x`. -/
@[simp]
theorem evalBivar_polyDiffQuot_zero (f : ℂ[X]) (x : ℂ*) :
    evalBivar (polyDiffQuot f) x 0 = f.derivative.eval₂ Hypercomplex.ofComplexHom x := by
  rw [← aeval_X_zero_polyDiffQuot f]
  let ψ₁ : MvPolynomial (Fin 2) ℂ →+* ℂ* :=
    MvPolynomial.eval₂Hom Hypercomplex.ofComplexHom ![x, 0]
  let ψ₂ : MvPolynomial (Fin 2) ℂ →+* ℂ* :=
    (Polynomial.eval₂RingHom Hypercomplex.ofComplexHom x).comp
      (MvPolynomial.aeval ![Polynomial.X, (0 : ℂ[X])]).toRingHom
  change ψ₁ (polyDiffQuot f) = ψ₂ (polyDiffQuot f)
  suffices heq : ψ₁ = ψ₂ from RingHom.congr_fun heq (polyDiffQuot f)
  apply MvPolynomial.ringHom_ext'
  · ext1 c; simp [ψ₁, ψ₂]
  · intro i; fin_cases i <;> simp [ψ₁, ψ₂]

/-- Decomposition of `polyDiffQuot f` into `f.derivative(X) + Y * H(X, Y)`. -/
theorem polyDiffQuot_decomp (f : ℂ[X]) :
    ∃ H : MvPolynomial (Fin 2) ℂ,
      polyDiffQuot f = Polynomial.aeval bivarX f.derivative + bivarY * H := by
  refine ⟨iterToBivar ((bivarToIter (polyDiffQuot f)).divX), ?_⟩
  have h0 : (bivarToIter (polyDiffQuot f)).coeff 0 = f.derivative := by
    rw [eval_zero_bivarToIter, aeval_X_zero_polyDiffQuot]
  have hdiv := congrArg iterToBivar (Polynomial.X_mul_divX_add (bivarToIter (polyDiffQuot f)))
  rw [iterToBivar_bivarToIter, map_add, map_mul, iterToBivar_X, h0, iterToBivar_C] at hdiv
  exact ((add_comm _ _).trans hdiv).symm

/-- For a nonzero infinitesimal `α : ℂ*` and finite `x : ℂ*`, `hyperDeriv α f x` is finite. -/
theorem isFinite_hyperDeriv {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0)
    (f : ℂ[X]) {x : ℂ*} (hx : Hypercomplex.IsFinite x) :
    Hypercomplex.IsFinite (hyperDeriv α f x) := by
  rw [← evalBivar_polyDiffQuot hα0]; exact isFinite_evalBivar (polyDiffQuot f) hx hα.isFinite

/-- For a nonzero infinitesimal `α : ℂ*` and finite `x : ℂ*`, the standard part of
`hyperDeriv α f x` equals `f.derivative.eval (Hypercomplex.stdPart x)`. -/
theorem stdPart_hyperDeriv {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0)
    (f : ℂ[X]) {x : ℂ*} (hx : Hypercomplex.IsFinite x) :
    Hypercomplex.stdPart (hyperDeriv α f x) = f.derivative.eval (Hypercomplex.stdPart x) := by
  obtain ⟨H, hH⟩ := polyDiffQuot_decomp f
  obtain ⟨hf1, hstd1⟩ := stdPart_eval₂_ofComplexHom f.derivative hx
  have hf2 : Hypercomplex.IsInfinitesimal (α * evalBivar H x α) :=
    hα.mul_of_isFinite (isFinite_evalBivar H hx hα.isFinite)
  rw [← evalBivar_polyDiffQuot hα0, hH, evalBivar_add, evalBivar_aeval_bivarX, evalBivar_mul,
    evalBivar_bivarY, Hypercomplex.stdPart_add hf1 hf2.isFinite,
    Hypercomplex.stdPart_eq_zero_of_isInfinitesimal hf2, add_zero, hstd1]

/-! ### Polynomial ODE Evaluation and Canonical `(P, G)` Decomposition -/

/-- Evaluate a polynomial ODE `F ∈ ℂ[Z, Y, X]` on `f ∈ ℂ[X]` at `x ∈ ℂ*` with step `α ∈ ℂ*`. -/
def odeEval (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (f : ℂ[X]) (x : ℂ*) : ℂ* :=
  MvPolynomial.eval₂ Hypercomplex.ofComplexHom
    ![hyperDeriv α f x, f.eval₂ Hypercomplex.ofComplexHom x, x] F

theorem odeEval_def (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (f : ℂ[X]) (x : ℂ*) :
    odeEval F α f x =
      MvPolynomial.eval₂ Hypercomplex.ofComplexHom
        ![hyperDeriv α f x, f.eval₂ Hypercomplex.ofComplexHom x, x] F := by rfl

section OdeSimp
variable (F F₁ F₂ : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (f : ℂ[X]) (x : ℂ*)
@[simp, grind =] theorem odeEval_varZ : odeEval varZ α f x = hyperDeriv α f x := by
  simp [odeEval_def, varZ_def]
@[simp, grind =] theorem odeEval_varY : odeEval varY α f x = f.eval₂ Hypercomplex.ofComplexHom x :=
  by simp [odeEval_def, varY_def]
@[simp, grind =] theorem odeEval_varX : odeEval varX α f x = x := by simp [odeEval_def, varX_def]
@[simp] theorem odeEval_C (c : ℂ) : odeEval (MvPolynomial.C c) α f x = (c : ℂ*) := by
  simp [odeEval_def]
@[simp] theorem odeEval_zero : odeEval 0 α f x = 0 := by simp [odeEval_def]
@[simp] theorem odeEval_one : odeEval 1 α f x = 1 := by simp [odeEval_def]
@[simp] theorem odeEval_natCast (n : ℕ) : odeEval (n : MvPolynomial (Fin 3) ℂ) α f x = n := by
  rw [← map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ) n, odeEval_C,
    Hypercomplex.ofComplex_natCast]
@[simp] theorem odeEval_ofNat (n : ℕ) [n.AtLeastTwo] :
    odeEval (ofNat(n) : MvPolynomial (Fin 3) ℂ) α f x = OfNat.ofNat n := odeEval_natCast α f x n
@[simp] theorem odeEval_add : odeEval (F₁ + F₂) α f x = odeEval F₁ α f x + odeEval F₂ α f x := by
  simp [odeEval_def, MvPolynomial.eval₂_add]
@[simp] theorem odeEval_neg : odeEval (-F) α f x = -odeEval F α f x := by
  simp [odeEval_def, MvPolynomial.eval₂_neg]
@[simp] theorem odeEval_sub : odeEval (F₁ - F₂) α f x = odeEval F₁ α f x - odeEval F₂ α f x := by
  simp [odeEval_def, MvPolynomial.eval₂_sub]
@[simp] theorem odeEval_mul : odeEval (F₁ * F₂) α f x = odeEval F₁ α f x * odeEval F₂ α f x := by
  simp [odeEval_def, MvPolynomial.eval₂_mul]
@[simp] theorem odeEval_pow (n : ℕ) : odeEval (F ^ n) α f x = odeEval F α f x ^ n := by
  simp [odeEval_def, MvPolynomial.eval₂_pow]
end OdeSimp

/-- Formal bivariate residual `F(polyDiffQuot f, f(X), X) ∈ ℂ[X, Y]`. -/
def odeResidualPoly (F : MvPolynomial (Fin 3) ℂ) (f : ℂ[X]) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval ![polyDiffQuot f, Polynomial.aeval bivarX f, bivarX] F
theorem odeResidualPoly_def (F : MvPolynomial (Fin 3) ℂ) (f : ℂ[X]) :
    odeResidualPoly F f =
      MvPolynomial.aeval ![polyDiffQuot f, Polynomial.aeval bivarX f, bivarX] F := by rfl

/-- Standard-part residual polynomial `F(f.derivative, f, X) ∈ ℂ[X]` obtained at `α = 0`. -/
def odeStdPartPoly (F : MvPolynomial (Fin 3) ℂ) (f : ℂ[X]) : ℂ[X] :=
  MvPolynomial.aeval ![f.derivative, f, Polynomial.X] F
theorem odeStdPartPoly_def (F : MvPolynomial (Fin 3) ℂ) (f : ℂ[X]) :
    odeStdPartPoly F f = MvPolynomial.aeval ![f.derivative, f, Polynomial.X] F := by rfl

section StdPartPolySimp
variable (F F₁ F₂ : MvPolynomial (Fin 3) ℂ) (f : ℂ[X])
@[simp, grind =] theorem odeStdPartPoly_varZ : odeStdPartPoly varZ f = f.derivative := by
  simp [odeStdPartPoly_def, varZ_def]
@[simp, grind =] theorem odeStdPartPoly_varY : odeStdPartPoly varY f = f := by
  simp [odeStdPartPoly_def, varY_def]
@[simp, grind =] theorem odeStdPartPoly_varX : odeStdPartPoly varX f = Polynomial.X := by
  simp [odeStdPartPoly_def, varX_def]
@[simp] theorem odeStdPartPoly_C (c : ℂ) : odeStdPartPoly (MvPolynomial.C c) f = Polynomial.C c :=
  by simp [odeStdPartPoly_def, Polynomial.algebraMap_eq]
@[simp] theorem odeStdPartPoly_zero : odeStdPartPoly 0 f = 0 := by simp [odeStdPartPoly_def]
@[simp] theorem odeStdPartPoly_one : odeStdPartPoly 1 f = 1 := by simp [odeStdPartPoly_def]
@[simp] theorem odeStdPartPoly_natCast (n : ℕ) :
    odeStdPartPoly (n : MvPolynomial (Fin 3) ℂ) f = n := by simp [odeStdPartPoly_def]
@[simp] theorem odeStdPartPoly_ofNat (n : ℕ) [n.AtLeastTwo] :
    odeStdPartPoly (ofNat(n) : MvPolynomial (Fin 3) ℂ) f = OfNat.ofNat n :=
  odeStdPartPoly_natCast f n
@[simp] theorem odeStdPartPoly_add :
    odeStdPartPoly (F₁ + F₂) f = odeStdPartPoly F₁ f + odeStdPartPoly F₂ f := by
  simp [odeStdPartPoly_def]
@[simp] theorem odeStdPartPoly_neg : odeStdPartPoly (-F) f = -odeStdPartPoly F f := by
  simp [odeStdPartPoly_def]
@[simp] theorem odeStdPartPoly_sub :
    odeStdPartPoly (F₁ - F₂) f = odeStdPartPoly F₁ f - odeStdPartPoly F₂ f := by
  simp [odeStdPartPoly_def]
@[simp] theorem odeStdPartPoly_mul :
    odeStdPartPoly (F₁ * F₂) f = odeStdPartPoly F₁ f * odeStdPartPoly F₂ f := by
  simp [odeStdPartPoly_def]
@[simp] theorem odeStdPartPoly_pow (n : ℕ) : odeStdPartPoly (F ^ n) f = odeStdPartPoly F f ^ n :=
  by simp [odeStdPartPoly_def]
end StdPartPolySimp

/-- Infinitesimal cofactor polynomial `G(X, Y) ∈ ℂ[X, Y]` in
`odeResidualPoly F f = P(X) + Y * G(X, Y)`. -/
def odeInfinitesimalPoly (F : MvPolynomial (Fin 3) ℂ) (f : ℂ[X]) : MvPolynomial (Fin 2) ℂ :=
  iterToBivar ((bivarToIter (odeResidualPoly F f)).divX)

@[simp]
private theorem aeval_X_zero_odeResidualPoly (F : MvPolynomial (Fin 3) ℂ) (f : ℂ[X]) :
    MvPolynomial.aeval ![Polynomial.X, 0] (odeResidualPoly F f) = odeStdPartPoly F f := by
  rw [odeResidualPoly_def, odeStdPartPoly_def]
  let φ₁ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ[X] :=
    (MvPolynomial.aeval ![Polynomial.X, (0 : ℂ[X])]).comp
      (MvPolynomial.aeval ![polyDiffQuot f, Polynomial.aeval bivarX f, bivarX])
  change φ₁ F = MvPolynomial.aeval ![f.derivative, f, Polynomial.X] F
  suffices h : φ₁ = MvPolynomial.aeval ![f.derivative, f, Polynomial.X] from AlgHom.congr_fun h F
  apply MvPolynomial.algHom_ext; intro i; fin_cases i
  · simp [φ₁]
  · simpa [φ₁] using aeval_X_zero_aeval_bivarX f
  · simp [φ₁, bivarX_def]

/-- Canonical formal bivariate decomposition
`odeResidualPoly F f = aeval bivarX (odeStdPartPoly F f) + bivarY * odeInfinitesimalPoly F f`. -/
theorem odeResidualPoly_eq (F : MvPolynomial (Fin 3) ℂ) (f : ℂ[X]) :
    odeResidualPoly F f =
      Polynomial.aeval bivarX (odeStdPartPoly F f) + bivarY * odeInfinitesimalPoly F f := by
  have h0 : (bivarToIter (odeResidualPoly F f)).coeff 0 = odeStdPartPoly F f := by
    rw [eval_zero_bivarToIter, aeval_X_zero_odeResidualPoly]
  have hdiv := congrArg iterToBivar (Polynomial.X_mul_divX_add (bivarToIter (odeResidualPoly F f)))
  rw [iterToBivar_bivarToIter, map_add, map_mul, iterToBivar_X, h0, iterToBivar_C] at hdiv
  exact ((add_comm _ _).trans hdiv).symm

/-- Constant term of `odeResidualPoly F f` equals the constant coefficient of `odeStdPartPoly F f`.
-/
@[simp]
theorem constantCoeff_odeResidualPoly (F : MvPolynomial (Fin 3) ℂ) (f : ℂ[X]) :
    MvPolynomial.constantCoeff (odeResidualPoly F f) = (odeStdPartPoly F f).coeff 0 := by
  rw [odeResidualPoly_eq, map_add, map_mul]
  have hbY : MvPolynomial.constantCoeff bivarY = 0 := by simp [bivarY_def]
  have hbX : MvPolynomial.constantCoeff bivarX = 0 := by simp [bivarX_def]
  rw [hbY, zero_mul, add_zero]
  induction odeStdPartPoly F f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, map_pow,
      MvPolynomial.constantCoeff_C, Polynomial.coeff_monomial, hbX]
    rcases eq_or_ne n 0 with rfl | hn <;> simp [*, zero_pow]

/-- For `α ≠ 0`, `odeEval F α f x` equals `evalBivar (odeResidualPoly F f) x α`. -/
theorem odeEval_eq_evalBivar (F : MvPolynomial (Fin 3) ℂ) {α : ℂ*} (hα0 : α ≠ 0) (f : ℂ[X])
    (x : ℂ*) : odeEval F α f x = evalBivar (odeResidualPoly F f) x α := by
  rw [odeEval_def, odeResidualPoly_def, evalBivar_def]
  let ψ₁ : MvPolynomial (Fin 3) ℂ →+* ℂ* :=
    MvPolynomial.eval₂Hom Hypercomplex.ofComplexHom
      ![hyperDeriv α f x, f.eval₂ Hypercomplex.ofComplexHom x, x]
  let ψ₂ : MvPolynomial (Fin 3) ℂ →+* ℂ* :=
    (MvPolynomial.eval₂Hom Hypercomplex.ofComplexHom ![x, α]).comp
      (MvPolynomial.aeval ![polyDiffQuot f, Polynomial.aeval bivarX f, bivarX]).toRingHom
  change ψ₁ F = ψ₂ F
  suffices h : ψ₁ = ψ₂ from RingHom.congr_fun h F
  apply MvPolynomial.ringHom_ext'
  · ext1 c; simp [ψ₁, ψ₂]
  · intro i; fin_cases i <;> simp [ψ₁, ψ₂, ← evalBivar_def, evalBivar_polyDiffQuot hα0]

/-- For `α ≠ 0`, `odeEval F α f x` decomposes as
`(odeStdPartPoly F f)(x) + α * evalBivar (odeInfinitesimalPoly F f) x α`. -/
theorem odeEval_decomp (F : MvPolynomial (Fin 3) ℂ) {α : ℂ*} (hα0 : α ≠ 0) (f : ℂ[X]) (x : ℂ*) :
    odeEval F α f x =
      (odeStdPartPoly F f).eval₂ Hypercomplex.ofComplexHom x +
        α * evalBivar (odeInfinitesimalPoly F f) x α := by
  rw [odeEval_eq_evalBivar F hα0, odeResidualPoly_eq, evalBivar_add, evalBivar_aeval_bivarX,
    evalBivar_mul, evalBivar_bivarY]

/-- For a nonzero infinitesimal `α : ℂ*` and finite `x : ℂ*`, `odeEval F α f x` is finite and its
standard part equals `(odeStdPartPoly F f).eval (Hypercomplex.stdPart x)`. -/
theorem stdPart_odeEval (F : MvPolynomial (Fin 3) ℂ) {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) (f : ℂ[X]) {x : ℂ*}
    (hx : Hypercomplex.IsFinite x) :
    Hypercomplex.IsFinite (odeEval F α f x) ∧
      Hypercomplex.stdPart (odeEval F α f x) =
        (odeStdPartPoly F f).eval (Hypercomplex.stdPart x) := by
  obtain ⟨hf1, hstd1⟩ := stdPart_eval₂_ofComplexHom (odeStdPartPoly F f) hx
  have hf2 : Hypercomplex.IsInfinitesimal (α * evalBivar (odeInfinitesimalPoly F f) x α) :=
    hα.mul_of_isFinite (isFinite_evalBivar (odeInfinitesimalPoly F f) hx hα.isFinite)
  rw [odeEval_decomp F hα0]
  exact ⟨hf1.add hf2.isFinite, by
    rw [Hypercomplex.stdPart_add hf1 hf2.isFinite,
      Hypercomplex.stdPart_eq_zero_of_isInfinitesimal hf2, add_zero, hstd1]⟩

/-! ### Transcendence of Nonzero Infinitesimals and Uniqueness of `(P, G)` -/

/-- Every nonzero infinitesimal `α : ℂ*` is transcendental over `ℂ`: `p(α) = 0 ↔ p = 0`. -/
theorem eval₂_ofComplexHom_eq_zero_iff_of_isInfinitesimal {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) (p : ℂ[X]) :
    p.eval₂ Hypercomplex.ofComplexHom α = 0 ↔ p = 0 := by
  refine ⟨fun hp0 ↦ ?_, fun hp ↦ by simp [hp]⟩
  by_contra hp
  obtain ⟨c, rfl, -⟩ := Hypercomplex.mem_range_ofComplex_of_eval₂_eq_zero hp hp0
  exact Hypercomplex.not_isInfinitesimal_ofComplex_ne_zero (fun hc0 ↦ hα0 (by simp [hc0])) hα

private theorem evalBivar_ofComplex_eq_eval₂_map (G : MvPolynomial (Fin 2) ℂ) (z : ℂ) (α : ℂ*) :
    evalBivar G (z : ℂ*) α =
      ((bivarToIter G).map (Polynomial.evalRingHom z)).eval₂ Hypercomplex.ofComplexHom α := by
  let ψ₁ : MvPolynomial (Fin 2) ℂ →+* ℂ* :=
    MvPolynomial.eval₂Hom Hypercomplex.ofComplexHom ![(z : ℂ*), α]
  let ψ₂ : MvPolynomial (Fin 2) ℂ →+* ℂ* :=
    (Polynomial.eval₂RingHom Hypercomplex.ofComplexHom α).comp
      ((Polynomial.mapRingHom (Polynomial.evalRingHom z)).comp bivarToIter.toRingHom)
  change ψ₁ G = ψ₂ G
  suffices h : ψ₁ = ψ₂ from RingHom.congr_fun h G
  apply MvPolynomial.ringHom_ext'
  · ext1 c; simp [ψ₁, ψ₂, bivarToIter]
  · intro i; fin_cases i <;> simp [ψ₁, ψ₂, bivarToIter]

/-- For any nonzero infinitesimal `α : ℂ*`, `G ↦ (fun z : ℂ ↦ evalBivar G (z : ℂ*) α)` is
injective on `MvPolynomial (Fin 2) ℂ`. -/
theorem evalBivar_injective_of_isInfinitesimal {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    Function.Injective (fun G : MvPolynomial (Fin 2) ℂ ↦ fun z : ℂ ↦ evalBivar G (z : ℂ*) α) := by
  intro G₁ G₂ h
  suffices h0 : G₁ - G₂ = 0 from sub_eq_zero.mp h0
  have hmap_zero : ∀ z : ℂ, (bivarToIter (G₁ - G₂)).map (Polynomial.evalRingHom z) = 0 := fun z ↦ by
    rw [← eval₂_ofComplexHom_eq_zero_iff_of_isInfinitesimal hα hα0,
      ← evalBivar_ofComplex_eq_eval₂_map, evalBivar_sub, sub_eq_zero]
    exact congrFun h z
  have hiter_zero : bivarToIter (G₁ - G₂) = 0 := by
    ext k : 2; apply Polynomial.funext; intro z
    simpa [Polynomial.coeff_map] using congrArg (fun p : ℂ[X] ↦ p.coeff k) (hmap_zero z)
  rw [← iterToBivar_bivarToIter (G₁ - G₂), hiter_zero, map_zero]

/-- Uniqueness of decompositions `P(z) + α * G(z, α)` on `ℂ` for any nonzero infinitesimal `α`. -/
theorem eq_of_eval₂_add_mul_evalBivar_eq {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0)
    {P₁ P₂ : ℂ[X]} {G₁ G₂ : MvPolynomial (Fin 2) ℂ}
    (h : ∀ z : ℂ,
      P₁.eval₂ Hypercomplex.ofComplexHom (z : ℂ*) + α * evalBivar G₁ (z : ℂ*) α =
        P₂.eval₂ Hypercomplex.ofComplexHom (z : ℂ*) + α * evalBivar G₂ (z : ℂ*) α) :
    P₁ = P₂ ∧ G₁ = G₂ := by
  have hpoly :
      Polynomial.aeval bivarX P₁ + bivarY * G₁ = Polynomial.aeval bivarX P₂ + bivarY * G₂ :=
    evalBivar_injective_of_isInfinitesimal hα hα0 (funext fun z ↦ by
      simpa only [evalBivar_add, evalBivar_aeval_bivarX, evalBivar_mul, evalBivar_bivarY] using h z)
  have hiter := congrArg bivarToIter hpoly
  rw [map_add, map_add, map_mul, map_mul, bivarToIter_aeval_bivarX, bivarToIter_aeval_bivarX,
    bivarToIter_bivarY] at hiter
  have hP : P₁ = P₂ := by
    simpa [Polynomial.coeff_C, Polynomial.coeff_X_mul_zero] using
      congrArg (fun Q : Polynomial (ℂ[X]) ↦ Q.coeff 0) hiter
  subst hP
  have hdiv := congrArg Polynomial.divX (add_left_cancel hiter)
  have hXdiv (Q : Polynomial (ℂ[X])) : (Polynomial.X * Q).divX = Q := by
    ext k; rw [Polynomial.coeff_divX, mul_comm, Polynomial.coeff_mul_X]
  rw [hXdiv, hXdiv] at hdiv
  exact ⟨rfl, by rw [← iterToBivar_bivarToIter G₁, ← iterToBivar_bivarToIter G₂, hdiv]⟩

/-- Canonical uniqueness of the ODE residual decomposition: for any nonzero infinitesimal `α : ℂ*`,
if `odeEval F α f x = P(x) + α * G(x, α)` for all `x : ℂ*`, then `P = odeStdPartPoly F f` and
`G = odeInfinitesimalPoly F f`. -/
theorem eq_odeStdPartPoly_and_odeInfinitesimalPoly {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f P : ℂ[X]} {G : MvPolynomial (Fin 2) ℂ}
    (h : ∀ x : ℂ*,
      odeEval F α f x = P.eval₂ Hypercomplex.ofComplexHom x + α * evalBivar G x α) :
    P = odeStdPartPoly F f ∧ G = odeInfinitesimalPoly F f :=
  eq_of_eval₂_add_mul_evalBivar_eq hα hα0 fun z ↦ by
    rw [← h (z : ℂ*), odeEval_decomp F hα0 f (z : ℂ*)]

/-! ### Definitions 1, 2, 3 and Canonical Polynomial Characterizations -/

/-- A polynomial `f ∈ ℂ[X]` is a *hyper-solution* of `F ∈ ℂ[Z, Y, X]` in `D ⊆ ℂ*` with step `α` if
`odeEval F α f x` is infinitesimal for every `x ∈ D`. -/
def IsHyperSolution (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (D : Set ℂ*) (f : ℂ[X]) : Prop :=
  ∀ x ∈ D, Hypercomplex.IsInfinitesimal (odeEval F α f x)
theorem isHyperSolution_def (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (D : Set ℂ*) (f : ℂ[X]) :
    IsHyperSolution F α D f ↔ ∀ x ∈ D, Hypercomplex.IsInfinitesimal (odeEval F α f x) := Iff.rfl

@[simp] theorem isHyperSolution_range_ofComplex_iff (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*)
    (f : ℂ[X]) : IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f ↔
      ∀ z : ℂ, Hypercomplex.IsInfinitesimal (odeEval F α f (z : ℂ*)) := by simp [IsHyperSolution]
@[simp] theorem isHyperSolution_infinitesimals_iff (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*)
    (f : ℂ[X]) : IsHyperSolution F α {x : ℂ* | Hypercomplex.IsInfinitesimal x} f ↔
      ∀ x : ℂ*, Hypercomplex.IsInfinitesimal x → Hypercomplex.IsInfinitesimal (odeEval F α f x) :=
  Iff.rfl

/-- `IsHyperSolution` is antitone in the domain `D`. -/
theorem IsHyperSolution.mono {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*} {D₁ D₂ : Set ℂ*} {f : ℂ[X]}
    (hsub : D₁ ⊆ D₂) (h : IsHyperSolution F α D₂ f) : IsHyperSolution F α D₁ f :=
  fun x hx ↦ h x (hsub hx)

/-- Degree bound equivalence for `finSuccEquiv` in variable `X` (`0 : Fin 2`) when `0 < n`. -/
theorem degree_finSuccEquiv_lt_coe_iff {G : MvPolynomial (Fin 2) ℂ} {n : ℕ} (hn : 0 < n) :
    (MvPolynomial.finSuccEquiv ℂ 1 G).degree < (n : WithBot ℕ) ↔ G.degreeOf 0 < n := by
  by_cases hG : G = 0
  · subst hG; simp [hn]
  · rw [MvPolynomial.degree_finSuccEquiv hG, Nat.cast_lt]

/-- Degree bound equivalence between `(finSuccEquiv ℂ 1 G).degree < P.degree` and
`G.degreeOf 0 < P.natDegree` when `P.coeff 0 = 0`. -/
theorem degree_finSuccEquiv_lt_degree_iff_of_coeff_zero {P : ℂ[X]} (hP0 : P.coeff 0 = 0)
    (G : MvPolynomial (Fin 2) ℂ) :
    (MvPolynomial.finSuccEquiv ℂ 1 G).degree < P.degree ↔ G.degreeOf 0 < P.natDegree := by
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have hPne : P ≠ 0 := by rintro rfl; exact not_lt_bot hlt
    have hpos : 0 < P.natDegree := by
      by_contra h0
      exact hPne ((Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)).trans
        (by simp [hP0]))
    rw [Polynomial.degree_eq_natDegree hPne] at hlt
    exact (degree_finSuccEquiv_lt_coe_iff hpos).mp hlt
  · have hpos : 0 < P.natDegree := Nat.zero_lt_of_lt hlt
    have hPne : P ≠ 0 := fun h ↦ by simp [h] at hpos
    rw [Polynomial.degree_eq_natDegree hPne]
    exact (degree_finSuccEquiv_lt_coe_iff hpos).mpr hlt

/-- Variant of `degree_finSuccEquiv_lt_degree_iff_of_coeff_zero` making `P ≠ 0` explicit. -/
theorem degree_finSuccEquiv_lt_degree_iff_ne_zero_and_degreeOf_lt {P : ℂ[X]} (hP0 : P.coeff 0 = 0)
    (G : MvPolynomial (Fin 2) ℂ) :
    (MvPolynomial.finSuccEquiv ℂ 1 G).degree < P.degree ↔ P ≠ 0 ∧ G.degreeOf 0 < P.natDegree := by
  rw [degree_finSuccEquiv_lt_degree_iff_of_coeff_zero hP0]
  exact ⟨fun h ↦ ⟨fun hP ↦ by simp [hP] at h, h⟩, And.right⟩

/-- A polynomial `f ∈ ℂ[X]` is a *hyper Taylor approximation* of `F ∈ ℂ[Z, Y, X]` with step `α` if
`odeEval F α f x = r * x ^ n + α * G(x, α)` with `0 < n` and `deg_X(G) < n`. -/
def IsHyperTaylorApprox (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (f : ℂ[X]) : Prop :=
  ∃ (G : MvPolynomial (Fin 2) ℂ) (n : ℕ) (r : ℂ),
    0 < n ∧ (MvPolynomial.finSuccEquiv ℂ 1 G).degree < (n : WithBot ℕ) ∧
      ∀ x : ℂ*, odeEval F α f x = (r : ℂ*) * x ^ n + α * evalBivar G x α
theorem isHyperTaylorApprox_def (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (f : ℂ[X]) :
    IsHyperTaylorApprox F α f ↔ ∃ (G : MvPolynomial (Fin 2) ℂ) (n : ℕ) (r : ℂ),
      0 < n ∧ (MvPolynomial.finSuccEquiv ℂ 1 G).degree < (n : WithBot ℕ) ∧
        ∀ x : ℂ*, odeEval F α f x = (r : ℂ*) * x ^ n + α * evalBivar G x α := Iff.rfl

/-- Canonical polynomial characterization of `IsHyperTaylorApprox` for nonzero infinitesimal `α`:
`odeStdPartPoly F f = monomial n r` with `0 < n` and `(odeInfinitesimalPoly F f).degreeOf 0 < n`. -/
theorem isHyperTaylorApprox_iff_canonical {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f : ℂ[X]} :
    IsHyperTaylorApprox F α f ↔ ∃ (n : ℕ) (r : ℂ),
      0 < n ∧ (odeInfinitesimalPoly F f).degreeOf 0 < n ∧
        odeStdPartPoly F f = Polynomial.monomial n r := by
  refine ⟨fun ⟨G, n, r, hn, hdeg, hEq⟩ ↦ ?_, fun ⟨n, r, hn, hdeg, hP⟩ ↦ ?_⟩
  · have hEq' : ∀ x : ℂ*, odeEval F α f x =
        (Polynomial.monomial n r).eval₂ Hypercomplex.ofComplexHom x + α * evalBivar G x α :=
      fun x ↦ by simpa [Polynomial.eval₂_monomial] using hEq x
    obtain ⟨hP, hG⟩ := eq_odeStdPartPoly_and_odeInfinitesimalPoly hα hα0 hEq'
    rw [degree_finSuccEquiv_lt_coe_iff hn, hG] at hdeg; exact ⟨n, r, hn, hdeg, hP.symm⟩
  · refine ⟨odeInfinitesimalPoly F f, n, r, hn, (degree_finSuccEquiv_lt_coe_iff hn).mpr hdeg,
      fun x ↦ ?_⟩
    rw [odeEval_decomp F hα0, hP, Polynomial.eval₂_monomial, Hypercomplex.coe_ofComplexHom]

/-- A polynomial `f ∈ ℂ[X]` is a *hyper local approximation* of `F ∈ ℂ[Z, Y, X]` with step `α` if
`odeEval F α f x = P(x) + α * G(x, α)` with `P.coeff 0 = 0` and `deg_X(G) < P.degree`. -/
def IsHyperLocalApprox (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (f : ℂ[X]) : Prop :=
  ∃ (P : ℂ[X]) (G : MvPolynomial (Fin 2) ℂ),
    P.coeff 0 = 0 ∧ (MvPolynomial.finSuccEquiv ℂ 1 G).degree < P.degree ∧
      ∀ x : ℂ*, odeEval F α f x = P.eval₂ Hypercomplex.ofComplexHom x + α * evalBivar G x α
theorem isHyperLocalApprox_def (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (f : ℂ[X]) :
    IsHyperLocalApprox F α f ↔ ∃ (P : ℂ[X]) (G : MvPolynomial (Fin 2) ℂ),
      P.coeff 0 = 0 ∧ (MvPolynomial.finSuccEquiv ℂ 1 G).degree < P.degree ∧
        ∀ x : ℂ*, odeEval F α f x = P.eval₂ Hypercomplex.ofComplexHom x + α * evalBivar G x α :=
  Iff.rfl

/-- Canonical polynomial characterization of `IsHyperLocalApprox` for nonzero infinitesimal `α`:
`(odeStdPartPoly F f).coeff 0 = 0` and
`(odeInfinitesimalPoly F f).degreeOf 0 < (odeStdPartPoly F f).natDegree`. -/
theorem isHyperLocalApprox_iff_canonical {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f : ℂ[X]} :
    IsHyperLocalApprox F α f ↔
      (odeStdPartPoly F f).coeff 0 = 0 ∧
        (odeInfinitesimalPoly F f).degreeOf 0 < (odeStdPartPoly F f).natDegree := by
  refine ⟨fun ⟨P, G, hP0, hdeg, hEq⟩ ↦ ?_, fun ⟨hP0, hdeg⟩ ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := eq_odeStdPartPoly_and_odeInfinitesimalPoly hα hα0 hEq
    exact ⟨hP0, (degree_finSuccEquiv_lt_degree_iff_of_coeff_zero hP0 _).mp hdeg⟩
  · exact ⟨odeStdPartPoly F f, odeInfinitesimalPoly F f, hP0,
      (degree_finSuccEquiv_lt_degree_iff_of_coeff_zero hP0 _).mpr hdeg, odeEval_decomp F hα0 f⟩

/-! ### Main Structural Theorems for Hyper-Solutions and Approximations -/

/-- A polynomial `f` is a hyper-solution of `F` in `ℂ` if and only if `odeStdPartPoly F f = 0`. -/
theorem isHyperSolution_range_ofComplex_iff_odeStdPartPoly_eq_zero {F : MvPolynomial (Fin 3) ℂ}
    {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f : ℂ[X]} :
    IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f ↔ odeStdPartPoly F f = 0 := by
  refine ⟨fun hsol ↦ Polynomial.funext fun z ↦ ?_, fun h0 ↦ ?_⟩
  · have hinf := hsol (z : ℂ*) ⟨z, rfl⟩
    have hstd := (stdPart_odeEval F hα hα0 f (Hypercomplex.isFinite_ofComplex z)).2
    rw [Hypercomplex.stdPart_eq_zero_of_isInfinitesimal hinf, Hypercomplex.stdPart_ofComplex]
      at hstd
    simpa using hstd.symm
  · rw [isHyperSolution_range_ofComplex_iff]; intro z
    rw [odeEval_decomp F hα0, h0, Polynomial.eval₂_zero, zero_add]
    exact hα.mul_of_isFinite
      (isFinite_evalBivar (odeInfinitesimalPoly F f) (Hypercomplex.isFinite_ofComplex z)
        hα.isFinite)

/-- Being a hyper-solution on all finite hypercomplex numbers is equivalent to being a
hyper-solution on `Set.range Hypercomplex.ofComplex`. -/
theorem isHyperSolution_finite_iff_range_ofComplex {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f : ℂ[X]} :
    IsHyperSolution F α {x : ℂ* | Hypercomplex.IsFinite x} f ↔
      IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f := by
  refine ⟨fun h ↦ h.mono ?_, fun h x hx ↦ ?_⟩
  · rintro _ ⟨z, rfl⟩; exact Hypercomplex.isFinite_ofComplex z
  · have h0 := (isHyperSolution_range_ofComplex_iff_odeStdPartPoly_eq_zero hα hα0).mp h
    rw [odeEval_decomp F hα0, h0, Polynomial.eval₂_zero, zero_add]
    exact hα.mul_of_isFinite (isFinite_evalBivar (odeInfinitesimalPoly F f) hx hα.isFinite)

/-- Factorability characterization of hyper-solutions in `ℂ`: `odeEval F α f x = α * G(x, α)` for
some `G ∈ ℂ[X, Y]` if and only if `f` is a hyper-solution of `F` in `ℂ`. -/
theorem theorem1_i_isHyperSolution_iff {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f : ℂ[X]} :
    (∃ G : MvPolynomial (Fin 2) ℂ, ∀ x : ℂ*, odeEval F α f x = α * evalBivar G x α) ↔
      IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f := by
  rw [isHyperSolution_range_ofComplex_iff_odeStdPartPoly_eq_zero hα hα0]
  refine ⟨fun ⟨G, hG⟩ ↦ ?_, fun h0 ↦ ⟨odeInfinitesimalPoly F f, fun x ↦ ?_⟩⟩
  · have hG' : ∀ x : ℂ*,
        odeEval F α f x = (0 : ℂ[X]).eval₂ Hypercomplex.ofComplexHom x + α * evalBivar G x α :=
      fun x ↦ by simpa using hG x
    exact (eq_odeStdPartPoly_and_odeInfinitesimalPoly hα hα0 hG').1.symm
  · simpa [h0] using odeEval_decomp F hα0 f x

private theorem isFinite_evalBivar_div_pow_of_degreeOf_lt {G : MvPolynomial (Fin 2) ℂ} {n : ℕ}
    (hdeg : G.degreeOf 0 < n) {x α : ℂ*} (hx0 : x ≠ 0) (hxinv : Hypercomplex.IsFinite x⁻¹)
    (hα : Hypercomplex.IsFinite α) :
    Hypercomplex.IsFinite (evalBivar G x α / x ^ n) := by
  classical
  have hexp : evalBivar G x α =
      ∑ m ∈ G.support, (G.coeff m : ℂ*) * x ^ (m 0) * α ^ (m 1) := by
    rw [evalBivar_def, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change Hypercomplex.ofComplexHom (G.coeff m) * m.prod (fun i k ↦ ![x, α] i ^ k) = _
    rw [Finsupp.prod_pow, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, Hypercomplex.coe_ofComplexHom, mul_assoc]
  rw [hexp, div_eq_mul_inv, Finset.sum_mul]
  refine Hypercomplex.isFinite_sum G.support _ fun m hm ↦ ?_
  have hm_le : m 0 ≤ n := (MvPolynomial.le_degreeOf_of_mem_support 0 hm).trans hdeg.le
  have hdiv : (G.coeff m : ℂ*) * x ^ (m 0) * α ^ (m 1) * (x ^ n)⁻¹ =
      (G.coeff m : ℂ*) * (x⁻¹) ^ (n - m 0) * α ^ (m 1) := by
    rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero n hx0)]
    calc (G.coeff m : ℂ*) * x ^ (m 0) * α ^ (m 1)
        = (G.coeff m : ℂ*) * (x ^ (m 0) * (x⁻¹ ^ (n - m 0) * x ^ (n - m 0))) * α ^ (m 1) := by
          rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow, mul_one]
      _ = (G.coeff m : ℂ*) * x⁻¹ ^ (n - m 0) * α ^ (m 1) * (x ^ (m 0) * x ^ (n - m 0)) := by ring
      _ = (G.coeff m : ℂ*) * x⁻¹ ^ (n - m 0) * α ^ (m 1) * x ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hm_le]
  rw [hdiv]
  exact ((Hypercomplex.isFinite_ofComplex _).mul (hxinv.pow _)).mul (hα.pow _)

/-- Every zero `x : ℂ*` of `odeEval F α f` for a hyper Taylor approximation with `r ≠ 0` is
infinitesimal. -/
theorem isInfinitesimal_of_odeEval_eq_zero_of_monomial {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) {f : ℂ[X]} {G : MvPolynomial (Fin 2) ℂ} {n : ℕ} {r : ℂ}
    (hn : 0 < n) (hdeg : (MvPolynomial.finSuccEquiv ℂ 1 G).degree < (n : WithBot ℕ)) (hr : r ≠ 0)
    (hEq : ∀ x : ℂ*, odeEval F α f x = (r : ℂ*) * x ^ n + α * evalBivar G x α) {x : ℂ*}
    (hx0 : odeEval F α f x = 0) :
    Hypercomplex.IsInfinitesimal x := by
  have hzero : (r : ℂ*) * x ^ n + α * evalBivar G x α = 0 := by rwa [← hEq x]
  by_cases hxfin : Hypercomplex.IsFinite x
  · have hinf_lhs : Hypercomplex.IsInfinitesimal ((r : ℂ*) * x ^ n) := by
      rw [eq_neg_of_add_eq_zero_left hzero]
      exact (hα.mul_of_isFinite (isFinite_evalBivar G hxfin hα.isFinite)).neg
    have hstd0 := Hypercomplex.stdPart_eq_zero_of_isInfinitesimal hinf_lhs
    rw [Hypercomplex.stdPart_mul (Hypercomplex.isFinite_ofComplex r) (hxfin.pow n),
      Hypercomplex.stdPart_ofComplex, Hypercomplex.stdPart_pow hxfin, mul_eq_zero,
      pow_eq_zero_iff hn.ne'] at hstd0
    exact (Hypercomplex.isInfinitesimal_iff_stdPart_eq_zero hxfin).mpr (hstd0.resolve_left hr)
  · have hxinf : Hypercomplex.IsInfinite x := Hypercomplex.isInfinite_iff_not_isFinite.mpr hxfin
    have hxne : x ≠ 0 := hxinf.ne_zero
    have hxinv : Hypercomplex.IsInfinitesimal x⁻¹ :=
      (Hypercomplex.isInfinitesimal_inv_iff_isInfinite hxne).mpr hxinf
    have hqfin : Hypercomplex.IsFinite (evalBivar G x α / x ^ n) :=
      isFinite_evalBivar_div_pow_of_degreeOf_lt ((degree_finSuccEquiv_lt_coe_iff hn).mp hdeg) hxne
        hxinv.isFinite hα.isFinite
    have hdiv : (r : ℂ*) + α * (evalBivar G x α / x ^ n) = 0 := by
      simpa [add_div, mul_div_cancel_right₀ _ (pow_ne_zero n hxne), mul_div_assoc] using
        congrArg (fun w : ℂ* ↦ w / x ^ n) hzero
    have hr_inf : Hypercomplex.IsInfinitesimal (r : ℂ*) := by
      rw [eq_neg_of_add_eq_zero_left hdiv]
      exact (hα.mul_of_isFinite hqfin).neg
    exact absurd hr_inf (Hypercomplex.not_isInfinitesimal_ofComplex_ne_zero hr)

/-- Intrinsic formulation of hyper-Taylor root infinitesimality: if `f` is a hyper Taylor
approximation of `F` that is not a hyper-solution of `F` in `ℂ`, then every root `x : ℂ*` of
`odeEval F α f x = 0` is infinitesimal. -/
theorem IsHyperTaylorApprox.isInfinitesimal_of_odeEval_eq_zero {F : MvPolynomial (Fin 3) ℂ}
    {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) {f : ℂ[X]} (hT : IsHyperTaylorApprox F α f)
    (hnsol : ¬IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f) {x : ℂ*}
    (hx0 : odeEval F α f x = 0) :
    Hypercomplex.IsInfinitesimal x := by
  obtain ⟨G, n, r, hn, hdeg, hEq⟩ := hT
  have hr : r ≠ 0 := by
    rintro rfl; apply hnsol; rw [isHyperSolution_range_ofComplex_iff]; intro z
    simpa [hEq (z : ℂ*)] using
      hα.mul_of_isFinite (isFinite_evalBivar G (Hypercomplex.isFinite_ofComplex z) hα.isFinite)
  exact isInfinitesimal_of_odeEval_eq_zero_of_monomial hα hn hdeg hr hEq hx0

/-- If `odeResidualPoly F f` has vanishing constant term, then `f` is a hyper-solution of `F` on
infinitesimal hypercomplex numbers. -/
theorem isHyperSolution_infinitesimals_of_constantCoeff_eq_zero {F : MvPolynomial (Fin 3) ℂ}
    {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f : ℂ[X]}
    (hc : MvPolynomial.constantCoeff (odeResidualPoly F f) = 0) :
    IsHyperSolution F α {x : ℂ* | Hypercomplex.IsInfinitesimal x} f := by
  intro x hx
  obtain ⟨hfin, hstd⟩ := stdPart_odeEval F hα hα0 f hx.isFinite
  rw [Hypercomplex.stdPart_eq_zero_of_isInfinitesimal hx, ← Polynomial.coeff_zero_eq_eval_zero,
    ← constantCoeff_odeResidualPoly, hc] at hstd
  exact (Hypercomplex.isInfinitesimal_iff_stdPart_eq_zero hfin).mpr hstd

/-- Necessary and sufficient condition for `f` to be a hyper-solution on infinitesimals:
`MvPolynomial.constantCoeff (odeResidualPoly F f) = 0`. -/
theorem isHyperSolution_infinitesimals_iff_constantCoeff_eq_zero {F : MvPolynomial (Fin 3) ℂ}
    {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f : ℂ[X]} :
    IsHyperSolution F α {x : ℂ* | Hypercomplex.IsInfinitesimal x} f ↔
      MvPolynomial.constantCoeff (odeResidualPoly F f) = 0 := by
  refine ⟨fun h ↦ ?_, isHyperSolution_infinitesimals_of_constantCoeff_eq_zero hα hα0⟩
  have h0 := h 0 Hypercomplex.isInfinitesimal_zero
  have hstd := (stdPart_odeEval F hα hα0 f Hypercomplex.isFinite_zero).2
  rw [Hypercomplex.stdPart_eq_zero_of_isInfinitesimal h0, Hypercomplex.stdPart_zero,
    ← Polynomial.coeff_zero_eq_eval_zero, ← constantCoeff_odeResidualPoly] at hstd
  exact hstd.symm

/-- Every hyper-solution of `F` in `ℂ` is a hyper Taylor approximation of `F` (with `r = 0`). -/
theorem IsHyperSolution.isHyperTaylorApprox {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f : ℂ[X]}
    (hsol : IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f) :
    IsHyperTaylorApprox F α f := by
  obtain ⟨G, hG⟩ := (theorem1_i_isHyperSolution_iff hα hα0).mpr hsol
  exact ⟨G, G.degreeOf 0 + 1, 0, Nat.succ_pos _,
    (degree_finSuccEquiv_lt_coe_iff (Nat.succ_pos _)).mpr (Nat.lt_succ_self _),
    fun x ↦ by simpa using hG x⟩

/-- Every hyper Taylor approximation with `r ≠ 0` is a hyper local approximation. -/
theorem isHyperLocalApprox_of_monomial_ne_zero {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*} {f : ℂ[X]}
    {G : MvPolynomial (Fin 2) ℂ} {n : ℕ} {r : ℂ} (hn : 0 < n)
    (hdeg : (MvPolynomial.finSuccEquiv ℂ 1 G).degree < (n : WithBot ℕ)) (hr : r ≠ 0)
    (hEq : ∀ x : ℂ*, odeEval F α f x = (r : ℂ*) * x ^ n + α * evalBivar G x α) :
    IsHyperLocalApprox F α f :=
  ⟨Polynomial.monomial n r, G, by simp [Polynomial.coeff_monomial, hn.ne'],
    by rwa [Polynomial.degree_monomial n hr],
    fun x ↦ by simpa [Polynomial.eval₂_monomial] using hEq x⟩

/-- Intrinsic repaired implication from `IsHyperTaylorApprox` to `IsHyperLocalApprox`: any hyper
Taylor approximation that is not a hyper-solution of `F` in `ℂ` is a hyper local approximation. -/
theorem IsHyperTaylorApprox.isHyperLocalApprox_of_not_isHyperSolution {F : MvPolynomial (Fin 3) ℂ}
    {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) {f : ℂ[X]} (hT : IsHyperTaylorApprox F α f)
    (hnsol : ¬IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f) :
    IsHyperLocalApprox F α f := by
  obtain ⟨G, n, r, hn, hdeg, hEq⟩ := hT
  have hr : r ≠ 0 := by
    rintro rfl; apply hnsol; rw [isHyperSolution_range_ofComplex_iff]; intro z
    simpa [hEq (z : ℂ*)] using
      hα.mul_of_isFinite (isFinite_evalBivar G (Hypercomplex.isFinite_ofComplex z) hα.isFinite)
  exact isHyperLocalApprox_of_monomial_ne_zero hn hdeg hr hEq

/-! ### Private Degree and Non-Monomial Helpers for Concrete Benchmarks -/

private theorem degreeOf_zero_bivar_linear (a b c : ℂ) :
    (MvPolynomial.C a * bivarY + MvPolynomial.C b * bivarX + MvPolynomial.C c).degreeOf 0 ≤ 1 := by
  have h1 : (MvPolynomial.C a * bivarY).degreeOf 0 ≤ 0 :=
    (MvPolynomial.degreeOf_C_mul_le bivarY 0 a).trans (by simp)
  have h2 : (MvPolynomial.C b * bivarX).degreeOf 0 ≤ 1 :=
    (MvPolynomial.degreeOf_C_mul_le bivarX 0 b).trans (by simp)
  have h12 : (MvPolynomial.C a * bivarY + MvPolynomial.C b * bivarX).degreeOf 0 ≤ 1 :=
    (MvPolynomial.degreeOf_add_le 0 _ _).trans (max_le (h1.trans zero_le_one) h2)
  exact (MvPolynomial.degreeOf_add_le 0 _ _).trans
    (max_le h12 (by simp [MvPolynomial.degreeOf_C]))

private theorem isHyperTaylor_and_local_of_linear_G {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*}
    {f : ℂ[X]} {n : ℕ} {r a b c : ℂ} (hn : 1 < n) (hr : r ≠ 0)
    (hEq : ∀ x : ℂ*,
      odeEval F α f x = (r : ℂ*) * x ^ n + α * ((a : ℂ*) * α + (b : ℂ*) * x + (c : ℂ*))) :
    IsHyperTaylorApprox F α f ∧ IsHyperLocalApprox F α f := by
  let G : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C a * bivarY + MvPolynomial.C b * bivarX + MvPolynomial.C c
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  have hdeg : (MvPolynomial.finSuccEquiv ℂ 1 G).degree < (n : WithBot ℕ) :=
    (degree_finSuccEquiv_lt_coe_iff hn0).mpr ((degreeOf_zero_bivar_linear a b c).trans_lt hn)
  have hEq' : ∀ x : ℂ*, odeEval F α f x = (r : ℂ*) * x ^ n + α * evalBivar G x α := fun x ↦ by
    simpa [G] using hEq x
  exact ⟨⟨G, n, r, hn0, hdeg, hEq'⟩, isHyperLocalApprox_of_monomial_ne_zero hn0 hdeg hr hEq'⟩

private theorem ne_monomial_of_coeff_ne_zero {P : ℂ[X]} {i j : ℕ} (hij : i ≠ j)
    (hi : P.coeff i ≠ 0) (hj : P.coeff j ≠ 0) (n : ℕ) (r : ℂ) :
    P ≠ Polynomial.monomial n r := by
  intro h
  by_cases hni : n = i
  · subst hni; exact hj (by simp [h, Polynomial.coeff_monomial, hij])
  · exact hi (by simp [h, Polynomial.coeff_monomial, hni])

private theorem odeEval_linear_eq_odeStdPartPoly (F : MvPolynomial (Fin 3) ℂ) {α : ℂ*}
    (hα0 : α ≠ 0) (a b : ℂ) (x : ℂ*) :
    odeEval F α (Polynomial.C a + Polynomial.C b * Polynomial.X) x =
      (odeStdPartPoly F (Polynomial.C a + Polynomial.C b * Polynomial.X)).eval₂
        Hypercomplex.ofComplexHom x := by
  set f : ℂ[X] := Polynomial.C a + Polynomial.C b * Polynomial.X
  have hd : hyperDeriv α f x = (b : ℂ*) := by
    simp only [f, hyperDeriv_def, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, Hypercomplex.coe_ofComplexHom]
    rw [div_eq_iff hα0]; ring
  have hfd : f.derivative = Polynomial.C b := by simp [f]
  rw [odeEval_def, odeStdPartPoly_def, hd, hfd]
  induction F using MvPolynomial.induction_on with
  | C c => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp [MvPolynomial.eval₂_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [MvPolynomial.eval₂_mul, Polynomial.eval₂_mul, hp]

private theorem odeInfinitesimalPoly_linear (F : MvPolynomial (Fin 3) ℂ) (a b : ℂ) :
    odeInfinitesimalPoly F (Polynomial.C a + Polynomial.C b * Polynomial.X) = 0 :=
  (eq_odeStdPartPoly_and_odeInfinitesimalPoly
    Hypercomplex.epsilon_hypercomplex_isInfinitesimal.1
    Hypercomplex.epsilon_hypercomplex_isInfinitesimal.2 fun x ↦ by
      simpa using odeEval_linear_eq_odeStdPartPoly F
        Hypercomplex.epsilon_hypercomplex_isInfinitesimal.2 a b x).2.symm

/-! ### Concrete Examples 1, 2, 3 and Counterexample (`r = 0`) -/

/-- Polynomial ODE `F(Z, Y, X) = Z - 3 X ^ 2` corresponding to `f'(x) = 3 x ^ 2`. -/
def odeEx1 : MvPolynomial (Fin 3) ℂ := varZ - 3 * varX ^ 2
theorem odeEx1_def : odeEx1 = varZ - 3 * varX ^ 2 := by rfl

/-- Exact hypercomplex residual `odeEval odeEx1 α (X ^ 3) x = α * (3 * x + α)` for `α ≠ 0`. -/
theorem odeEval_odeEx1_X_cube {α : ℂ*} (hα0 : α ≠ 0) (x : ℂ*) :
    odeEval odeEx1 α (Polynomial.X ^ 3) x = α * (3 * x + α) := by
  simp only [odeEx1_def, odeEval_sub, odeEval_varZ, odeEval_mul, odeEval_ofNat, odeEval_pow,
    odeEval_varX, hyperDeriv_def, Polynomial.eval₂_X_pow]
  rw [sub_eq_iff_eq_add, div_eq_iff hα0]; ring

/-- For `α ≠ 0`, the unique root in `ℂ*` of `odeEval odeEx1 α (X ^ 3) x = 0` is `-(1 / 3) * α`. -/
theorem odeEval_odeEx1_X_cube_eq_zero_iff {α : ℂ*} (hα0 : α ≠ 0) (x : ℂ*) :
    odeEval odeEx1 α (Polynomial.X ^ 3) x = 0 ↔ x = -(1 / 3 : ℂ*) * α := by
  rw [odeEval_odeEx1_X_cube hα0, mul_eq_zero, or_iff_right hα0]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩
  have h3 : (3 : ℂ*) ≠ 0 := by norm_num
  calc x = (3 : ℂ*)⁻¹ * ((3 * x + α) - α) := by field_simp [h3]; ring
    _ = -(1 / 3 : ℂ*) * α := by rw [h]; ring

/-- `X ^ 3` is a hyper-solution of `odeEx1` on the subring of all finite hypercomplex numbers. -/
theorem isHyperSolution_odeEx1_finite {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α)
    (hα0 : α ≠ 0) :
    IsHyperSolution odeEx1 α {x : ℂ* | Hypercomplex.IsFinite x} (Polynomial.X ^ 3) := by
  intro x hx; rw [odeEval_odeEx1_X_cube hα0]
  have h3 : Hypercomplex.IsFinite (3 : ℂ*) := by
    simpa only [ofComplex_ofNat] using Hypercomplex.isFinite_ofComplex 3
  exact hα.mul_of_isFinite ((h3.mul hx).add hα.isFinite)

/-- Counterexample to the unrestricted implication `IsHyperTaylorApprox → IsHyperLocalApprox` at
`r = 0`: `X ^ 3` on `odeEx1 = Z - 3 X ^ 2` satisfies `IsHyperSolution` and `IsHyperTaylorApprox`,
yet fails `IsHyperLocalApprox` for every nonzero infinitesimal `α : ℂ*`. -/
theorem example1_isHyperTaylorApprox_and_not_isHyperLocalApprox {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    IsHyperSolution odeEx1 α (Set.range Hypercomplex.ofComplex) (Polynomial.X ^ 3) ∧
      IsHyperTaylorApprox odeEx1 α (Polynomial.X ^ 3) ∧
      ¬IsHyperLocalApprox odeEx1 α (Polynomial.X ^ 3) := by
  have hsol : IsHyperSolution odeEx1 α (Set.range Hypercomplex.ofComplex) (Polynomial.X ^ 3) :=
    (isHyperSolution_finite_iff_range_ofComplex hα hα0).mp (isHyperSolution_odeEx1_finite hα hα0)
  refine ⟨hsol, hsol.isHyperTaylorApprox hα hα0, ?_⟩
  rw [isHyperLocalApprox_iff_canonical hα hα0,
    (isHyperSolution_range_ofComplex_iff_odeStdPartPoly_eq_zero hα hα0).mp hsol]
  simp

/-- Concrete unconditional specialization of
`example1_isHyperTaylorApprox_and_not_isHyperLocalApprox` at `α = (Hyperreal.epsilon : ℂ*)`. -/
theorem example1_epsilon_counterexample :
    IsHyperSolution odeEx1 (ε : ℂ*) (Set.range Hypercomplex.ofComplex) (Polynomial.X ^ 3) ∧
      IsHyperTaylorApprox odeEx1 (ε : ℂ*) (Polynomial.X ^ 3) ∧
      ¬IsHyperLocalApprox odeEx1 (ε : ℂ*) (Polynomial.X ^ 3) :=
  example1_isHyperTaylorApprox_and_not_isHyperLocalApprox
    Hypercomplex.epsilon_hypercomplex_isInfinitesimal.1
    Hypercomplex.epsilon_hypercomplex_isInfinitesimal.2

/-- Exponential polynomial ODE `F(Z, Y, X) = Z - Y` corresponding to `f'(x) = f(x)`. -/
def odeExp : MvPolynomial (Fin 3) ℂ := varZ - varY
theorem odeExp_def : odeExp = varZ - varY := by rfl

@[simp] theorem odeStdPartPoly_odeExp (f : ℂ[X]) : odeStdPartPoly odeExp f = f.derivative - f := by
  simp [odeExp_def]

/-- No nonzero complex polynomial `f ∈ ℂ[X]` has `odeStdPartPoly odeExp f = 0`. -/
theorem odeStdPartPoly_odeExp_ne_zero_of_ne_zero {f : ℂ[X]} (hf : f ≠ 0) :
    odeStdPartPoly odeExp f ≠ 0 := by
  rw [odeStdPartPoly_odeExp, sub_ne_zero]; intro heq
  by_cases hd : f.natDegree = 0
  · have hC := Polynomial.eq_C_of_natDegree_eq_zero hd
    rw [hC, Polynomial.derivative_C] at heq; exact hf (hC.trans heq.symm)
  · have hlt := Polynomial.natDegree_derivative_lt hd; rw [heq] at hlt; exact lt_irrefl _ hlt

/-- No polynomial `f ∈ ℂ[X]` with `f.eval 0 = 1` is a hyper-solution of `odeExp` in `ℂ`. -/
theorem not_isHyperSolution_odeExp_of_eval_zero_eq_one {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f : ℂ[X]} (hf0 : f.eval 0 = 1) :
    ¬IsHyperSolution odeExp α (Set.range Hypercomplex.ofComplex) f := by
  rw [isHyperSolution_range_ofComplex_iff_odeStdPartPoly_eq_zero hα hα0]
  exact odeStdPartPoly_odeExp_ne_zero_of_ne_zero (by rintro rfl; simp at hf0)

/-- Cubic Taylor polynomial `1 + X + (1 / 2) X ^ 2 + (1 / 6) X ^ 3` of `exp` at `0`. -/
def expTaylor3 : ℂ[X] :=
  1 + Polynomial.X + Polynomial.C (1 / 2) * Polynomial.X ^ 2 +
    Polynomial.C (1 / 6) * Polynomial.X ^ 3

theorem expTaylor3_def : expTaylor3 = 1 + Polynomial.X +
    Polynomial.C (1 / 2) * Polynomial.X ^ 2 + Polynomial.C (1 / 6) * Polynomial.X ^ 3 := by rfl

/-- Exact residual of `expTaylor3` in `odeExp`:
`-(1 / 6) * x ^ 3 + (1 / 6) * α ^ 2 + (1 / 2) * α * x + (1 / 2) * α`. -/
theorem odeEval_odeExp_expTaylor3 {α : ℂ*} (hα0 : α ≠ 0) (x : ℂ*) :
    odeEval odeExp α expTaylor3 x =
      -(1 / 6 : ℂ*) * x ^ 3 + (1 / 6 : ℂ*) * α ^ 2 + (1 / 2 : ℂ*) * α * x + (1 / 2 : ℂ*) * α := by
  simp only [odeExp_def, odeEval_sub, odeEval_varZ, odeEval_varY, expTaylor3_def, hyperDeriv_def,
    Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Hypercomplex.coe_ofComplexHom,
    Hypercomplex.ofComplex_div, Hypercomplex.ofComplex_one, ofComplex_ofNat]
  rw [sub_eq_iff_eq_add, div_eq_iff hα0]; ring

/-- `expTaylor3` is a hyper Taylor approximation of `odeExp` for every `α ≠ 0`. -/
theorem isHyperTaylorApprox_odeExp_expTaylor3 {α : ℂ*} (hα0 : α ≠ 0) :
    IsHyperTaylorApprox odeExp α expTaylor3 :=
  (isHyperTaylor_and_local_of_linear_G (n := 3) (r := -(1 / 6)) (a := 1 / 6) (b := 1 / 2)
    (c := 1 / 2) (by decide) (by norm_num) fun x ↦ by
      rw [odeEval_odeExp_expTaylor3 hα0]; push_cast; ring).1

/-- `expTaylor3` is a hyper local approximation of `odeExp` for every `α ≠ 0`. -/
theorem isHyperLocalApprox_odeExp_expTaylor3 {α : ℂ*} (hα0 : α ≠ 0) :
    IsHyperLocalApprox odeExp α expTaylor3 :=
  (isHyperTaylor_and_local_of_linear_G (n := 3) (r := -(1 / 6)) (a := 1 / 6) (b := 1 / 2)
    (c := 1 / 2) (by decide) (by norm_num) fun x ↦ by
      rw [odeEval_odeExp_expTaylor3 hα0]; push_cast; ring).2

/-- `expTaylor3` is a hyper-solution of `odeExp` on the set of infinitesimals. -/
theorem isHyperSolution_odeExp_expTaylor3 {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α)
    (hα0 : α ≠ 0) :
    IsHyperSolution odeExp α {x : ℂ* | Hypercomplex.IsInfinitesimal x} expTaylor3 := by
  apply isHyperSolution_infinitesimals_of_constantCoeff_eq_zero hα hα0
  rw [constantCoeff_odeResidualPoly, odeStdPartPoly_odeExp, expTaylor3_def]; simp

/-- Perturbed cubic polynomial `1 + X + (1 / 2) X ^ 2 + X ^ 3`. -/
def expPerturbed3 : ℂ[X] :=
  1 + Polynomial.X + Polynomial.C (1 / 2) * Polynomial.X ^ 2 + Polynomial.X ^ 3
theorem expPerturbed3_def : expPerturbed3 =
    1 + Polynomial.X + Polynomial.C (1 / 2) * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by rfl

/-- Exact residual of `expPerturbed3` in `odeExp`:
`-x ^ 3 + (5 / 2) * x ^ 2 + α ^ 2 + 3 * α * x + (1 / 2) * α`. -/
theorem odeEval_odeExp_expPerturbed3 {α : ℂ*} (hα0 : α ≠ 0) (x : ℂ*) :
    odeEval odeExp α expPerturbed3 x =
      -x ^ 3 + (5 / 2 : ℂ*) * x ^ 2 + α ^ 2 + 3 * α * x + (1 / 2 : ℂ*) * α := by
  simp only [odeExp_def, odeEval_sub, odeEval_varZ, odeEval_varY, expPerturbed3_def, hyperDeriv_def,
    Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Hypercomplex.coe_ofComplexHom,
    Hypercomplex.ofComplex_div, Hypercomplex.ofComplex_one, ofComplex_ofNat]
  rw [sub_eq_iff_eq_add, div_eq_iff hα0]; ring

/-- `expPerturbed3` is a hyper-solution of `odeExp` on the set of infinitesimals. -/
theorem isHyperSolution_odeExp_expPerturbed3 {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α)
    (hα0 : α ≠ 0) :
    IsHyperSolution odeExp α {x : ℂ* | Hypercomplex.IsInfinitesimal x} expPerturbed3 := by
  apply isHyperSolution_infinitesimals_of_constantCoeff_eq_zero hα hα0
  rw [constantCoeff_odeResidualPoly, odeStdPartPoly_odeExp, expPerturbed3_def]; simp

/-- `expPerturbed3` is a hyper local approximation of `odeExp` for every `α ≠ 0`. -/
theorem isHyperLocalApprox_odeExp_expPerturbed3 {α : ℂ*} (hα0 : α ≠ 0) :
    IsHyperLocalApprox odeExp α expPerturbed3 := by
  let P : ℂ[X] := -Polynomial.X ^ 3 + Polynomial.C (5 / 2) * Polynomial.X ^ 2
  let G : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C 1 * bivarY + MvPolynomial.C 3 * bivarX + MvPolynomial.C (1 / 2)
  have hP0 : P.coeff 0 = 0 := by simp [P]
  have hPdeg : 2 ≤ P.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by simp [P, Polynomial.coeff_X_pow])
  refine ⟨P, G, hP0, (degree_finSuccEquiv_lt_degree_iff_of_coeff_zero hP0 G).mpr
    ((degreeOf_zero_bivar_linear _ _ _).trans_lt (Nat.one_lt_two.trans_le hPdeg)), fun x ↦ ?_⟩
  rw [odeEval_odeExp_expPerturbed3 hα0]
  simp only [P, G, Polynomial.eval₂_add, Polynomial.eval₂_neg, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, evalBivar_add, evalBivar_mul, evalBivar_C,
    evalBivar_bivarY, evalBivar_bivarX, Hypercomplex.coe_ofComplexHom]
  push_cast; ring

/-- `expPerturbed3` is NOT a hyper Taylor approximation of `odeExp` for any nonzero infinitesimal
`α : ℂ*`, separating `IsHyperLocalApprox` from `IsHyperTaylorApprox`. -/
theorem not_isHyperTaylorApprox_odeExp_expPerturbed3 {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    ¬IsHyperTaylorApprox odeExp α expPerturbed3 := by
  have hP : odeStdPartPoly odeExp expPerturbed3 =
      -Polynomial.X ^ 3 + Polynomial.C (5 / 2) * Polynomial.X ^ 2 := by
    apply Polynomial.funext; intro z; simp [odeStdPartPoly_odeExp, expPerturbed3_def]; ring
  rw [isHyperTaylorApprox_iff_canonical hα hα0]
  rintro ⟨n, r, -, -, hmon⟩
  refine ne_monomial_of_coeff_ne_zero (i := 2) (j := 3) (by decide) ?_ ?_ n r hmon <;>
    · rw [hP]; simp [Polynomial.coeff_X_pow]

/-- Nonlinear polynomial ODE `F(Z, Y, X) = Z ^ 2 + Y ^ 2 - 1` corresponding to `(f')^2 + f^2 = 1`.
-/
def odeCircle : MvPolynomial (Fin 3) ℂ := varZ ^ 2 + varY ^ 2 - 1
theorem odeCircle_def : odeCircle = varZ ^ 2 + varY ^ 2 - 1 := by rfl

/-- Quadratic template polynomial `a X ^ 2 + b X + c ∈ ℂ[X]`. -/
def quadTemplate (a b c : ℂ) : ℂ[X] :=
  Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
theorem quadTemplate_def (a b c : ℂ) : quadTemplate a b c =
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c := by rfl

@[simp] theorem eval_zero_quadTemplate (a b c : ℂ) : (quadTemplate a b c).eval 0 = c := by
  simp [quadTemplate_def]

/-- Explicit standard-part polynomial of `odeCircle` on `quadTemplate a b c`:
`a^2 X^4 + 2 a b X^3 + (4 a^2 + b^2 + 2 a c) X^2 + (4 a b + 2 b c) X + (b^2 + c^2 - 1)`. -/
theorem odeStdPartPoly_odeCircle_quadTemplate (a b c : ℂ) :
    odeStdPartPoly odeCircle (quadTemplate a b c) =
      Polynomial.C (a ^ 2) * Polynomial.X ^ 4 +
        Polynomial.C (2 * a * b) * Polynomial.X ^ 3 +
        Polynomial.C (4 * a ^ 2 + b ^ 2 + 2 * a * c) * Polynomial.X ^ 2 +
        Polynomial.C (4 * a * b + 2 * b * c) * Polynomial.X +
        Polynomial.C (b ^ 2 + c ^ 2 - 1) := by
  apply Polynomial.funext; intro z; simp [odeCircle_def, quadTemplate_def]; ring

/-- With `c = 0`, `(odeStdPartPoly odeCircle (quadTemplate a b 0)).coeff 0 = 0 ↔ b = 1 ∨ b = -1`.
-/
theorem coeff_zero_odeCircle_quadTemplate_eq_zero_iff (a b : ℂ) :
    (odeStdPartPoly odeCircle (quadTemplate a b 0)).coeff 0 = 0 ↔ b = 1 ∨ b = -1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, odeStdPartPoly_odeCircle_quadTemplate]
  simp [sub_eq_zero, sq_eq_one_iff]

/-- With `b = 1` and `c = 0`, `(odeStdPartPoly odeCircle (quadTemplate a 1 0)).coeff 1 = 0 ↔ a = 0`.
-/
theorem coeff_one_odeCircle_quadTemplate_eq_zero_iff (a : ℂ) :
    (odeStdPartPoly odeCircle (quadTemplate a 1 0)).coeff 1 = 0 ↔ a = 0 := by
  rw [odeStdPartPoly_odeCircle_quadTemplate]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X_one, Polynomial.coeff_C_of_ne_zero one_ne_zero]
  norm_num

/-- At `a = 0, b = 1, c = 0` (`f = X`), `odeEval odeCircle α X x = x ^ 2` for every `α ≠ 0`. -/
theorem odeEval_odeCircle_X {α : ℂ*} (hα0 : α ≠ 0) (x : ℂ*) :
    odeEval odeCircle α Polynomial.X x = x ^ 2 := by
  simp only [odeCircle_def, odeEval_sub, odeEval_add, odeEval_pow, odeEval_varZ, odeEval_varY,
    odeEval_one, hyperDeriv_def, Polynomial.eval₂_X]
  rw [add_sub_cancel_left, div_self hα0]; ring

/-- `Polynomial.X` (`quadTemplate 0 1 0`) is both a hyper Taylor approximation and a hyper local
approximation of `odeCircle` for every `α ≠ 0`. -/
theorem isHyperTaylor_and_local_odeCircle_X {α : ℂ*} (hα0 : α ≠ 0) :
    IsHyperTaylorApprox odeCircle α Polynomial.X ∧ IsHyperLocalApprox odeCircle α Polynomial.X :=
  isHyperTaylor_and_local_of_linear_G (n := 2) (r := 1) (a := 0) (b := 0) (c := 0)
    (by decide) one_ne_zero fun x ↦ by simp [odeEval_odeCircle_X hα0]

/-! ### Remaining Benchmark Equations from Tables 2 and 3 -/

/-- Shifted logarithmic ODE `F(Z, Y, X) = X Z + Z - 1` (`(x + 1) f' - 1 = 0`). -/
def odeLog1 : MvPolynomial (Fin 3) ℂ := varX * varZ + varZ - 1
theorem odeLog1_def : odeLog1 = varX * varZ + varZ - 1 := by rfl

/-- Exact residual of `X - (1 / 2) X ^ 2` in `odeLog1`: `-x ^ 2 - (1 / 2) * α * (x + 1)`. -/
theorem odeEval_odeLog1_taylor2 {α : ℂ*} (hα0 : α ≠ 0) (x : ℂ*) :
    odeEval odeLog1 α (Polynomial.X - Polynomial.C (1 / 2) * Polynomial.X ^ 2) x =
      -x ^ 2 - (1 / 2 : ℂ*) * α * (x + 1) := by
  simp only [odeLog1_def, odeEval_sub, odeEval_add, odeEval_mul, odeEval_varX, odeEval_varZ,
    odeEval_one, hyperDeriv_def, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Hypercomplex.coe_ofComplexHom,
    Hypercomplex.ofComplex_div, Hypercomplex.ofComplex_one, ofComplex_ofNat]
  have hq : ((x + α - 1 / 2 * (x + α) ^ 2 - (x - 1 / 2 * x ^ 2)) / α) =
      1 - x - (1 / 2 : ℂ*) * α := by rw [div_eq_iff hα0]; ring
  rw [hq]; ring

/-- `X - (1 / 2) X ^ 2` is both a hyper Taylor approximation and a hyper local approximation of
`odeLog1`. -/
theorem isHyperTaylorApprox_odeLog1_taylor2 {α : ℂ*} (hα0 : α ≠ 0) :
    IsHyperTaylorApprox odeLog1 α (Polynomial.X - Polynomial.C (1 / 2) * Polynomial.X ^ 2) ∧
      IsHyperLocalApprox odeLog1 α (Polynomial.X - Polynomial.C (1 / 2) * Polynomial.X ^ 2) :=
  isHyperTaylor_and_local_of_linear_G (n := 2) (r := -1) (a := 0) (b := -(1 / 2)) (c := -(1 / 2))
    (by decide) (by norm_num) fun x ↦ by rw [odeEval_odeLog1_taylor2 hα0]; push_cast; ring

/-- Inverse-square ODE `F(Z, Y, X) = (X + 1) Z + 2 Y` (`(x + 1) f' + 2 f = 0`). -/
def odeInvSq : MvPolynomial (Fin 3) ℂ := (varX + 1) * varZ + 2 * varY
theorem odeInvSq_def : odeInvSq = (varX + 1) * varZ + 2 * varY := by rfl

/-- Exact residual of `1 - 2 X + 3 X ^ 2` in `odeInvSq`: `12 * x ^ 2 + α * (3 * x + 3)`. -/
theorem odeEval_odeInvSq_taylor2 {α : ℂ*} (hα0 : α ≠ 0) (x : ℂ*) :
    odeEval odeInvSq α (1 - 2 * Polynomial.X + 3 * Polynomial.X ^ 2) x =
      12 * x ^ 2 + α * (3 * x + 3) := by
  simp only [odeInvSq_def, odeEval_add, odeEval_mul, odeEval_varX, odeEval_one, odeEval_varZ,
    odeEval_ofNat, odeEval_varY, hyperDeriv_def, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_ofNat, Polynomial.eval₂_X,
    Polynomial.eval₂_X_pow]
  have hq : ((1 - 2 * (x + α) + 3 * (x + α) ^ 2 - (1 - 2 * x + 3 * x ^ 2)) / α) =
      -2 + 6 * x + 3 * α := by rw [div_eq_iff hα0]; ring
  rw [hq]; ring

/-- `1 - 2 X + 3 X ^ 2` is both a hyper Taylor approximation and a hyper local approximation of
`odeInvSq`. -/
theorem isHyperTaylorApprox_odeInvSq_taylor2 {α : ℂ*} (hα0 : α ≠ 0) :
    IsHyperTaylorApprox odeInvSq α (1 - 2 * Polynomial.X + 3 * Polynomial.X ^ 2) ∧
      IsHyperLocalApprox odeInvSq α (1 - 2 * Polynomial.X + 3 * Polynomial.X ^ 2) :=
  isHyperTaylor_and_local_of_linear_G (n := 2) (r := 12) (a := 0) (b := 3) (c := 3)
    (by decide) (by norm_num) fun x ↦ by rw [odeEval_odeInvSq_taylor2 hα0]; push_cast; ring

/-- Polynomial ODE `F(Z, Y, X) = Z - 3 X ^ 2 - 2 X` (`f' - 3 x ^ 2 - 2 x = 0`). -/
def odePolyCubic : MvPolynomial (Fin 3) ℂ := varZ - 3 * varX ^ 2 - 2 * varX
theorem odePolyCubic_def : odePolyCubic = varZ - 3 * varX ^ 2 - 2 * varX := by rfl

/-- `X ^ 3 + X ^ 2` is a hyper-solution (and hyper Taylor approximation) of `odePolyCubic` in `ℂ`.
-/
theorem isHyperSolution_odePolyCubic {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    IsHyperSolution odePolyCubic α (Set.range Hypercomplex.ofComplex)
        (Polynomial.X ^ 3 + Polynomial.X ^ 2) ∧
      IsHyperTaylorApprox odePolyCubic α (Polynomial.X ^ 3 + Polynomial.X ^ 2) := by
  have hsol : IsHyperSolution odePolyCubic α (Set.range Hypercomplex.ofComplex)
      (Polynomial.X ^ 3 + Polynomial.X ^ 2) := by
    rw [isHyperSolution_range_ofComplex_iff_odeStdPartPoly_eq_zero hα hα0]
    apply Polynomial.funext; intro z; simp [odePolyCubic_def]; ring
  exact ⟨hsol, hsol.isHyperTaylorApprox hα hα0⟩

private theorem isHyperLocal_and_not_taylor_of_linear_cubic {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {a b c₁ c₂ c₃ : ℂ} (hc₁ : c₁ ≠ 0)
    (hhi : c₂ ≠ 0 ∨ c₃ ≠ 0)
    (hP : odeStdPartPoly F (Polynomial.C a + Polynomial.C b * Polynomial.X) =
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2 +
        Polynomial.C c₃ * Polynomial.X ^ 3) :
    IsHyperLocalApprox F α (Polynomial.C a + Polynomial.C b * Polynomial.X) ∧
      ¬IsHyperTaylorApprox F α (Polynomial.C a + Polynomial.C b * Polynomial.X) := by
  set f : ℂ[X] := Polynomial.C a + Polynomial.C b * Polynomial.X
  have hk1 : (odeStdPartPoly F f).coeff 1 = c₁ := by
    rw [hP]; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hk2 : (odeStdPartPoly F f).coeff 2 = c₂ := by
    rw [hP]; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hk3 : (odeStdPartPoly F f).coeff 3 = c₃ := by
    rw [hP]; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have h0 : (odeStdPartPoly F f).coeff 0 = 0 := by rw [hP]; simp
  rw [isHyperLocalApprox_iff_canonical hα hα0, isHyperTaylorApprox_iff_canonical hα hα0,
    odeInfinitesimalPoly_linear F a b, MvPolynomial.degreeOf_zero]
  rcases hhi with hc₂ | hc₃
  · exact ⟨⟨h0, Nat.zero_lt_of_lt (lt_of_lt_of_le Nat.one_lt_two
        (Polynomial.le_natDegree_of_ne_zero (hk2 ▸ hc₂)))⟩, fun ⟨n, r, _, _, hm⟩ ↦
      ne_monomial_of_coeff_ne_zero (by decide) (hk1 ▸ hc₁) (hk2 ▸ hc₂) n r hm⟩
  · exact ⟨⟨h0, Nat.zero_lt_of_lt (lt_of_lt_of_le (Nat.lt_succ_of_lt Nat.one_lt_two)
        (Polynomial.le_natDegree_of_ne_zero (hk3 ▸ hc₃)))⟩, fun ⟨n, r, _, _, hm⟩ ↦
      ne_monomial_of_coeff_ne_zero (by decide) (hk1 ▸ hc₁) (hk3 ▸ hc₃) n r hm⟩

/-- Nonlinear square-root-sine ODE `F(Z, Y, X) = 4 (X + 1) Z ^ 2 + Y ^ 2 - 1`. -/
def odeSinSqrt : MvPolynomial (Fin 3) ℂ := 4 * (varX + 1) * varZ ^ 2 + varY ^ 2 - 1
theorem odeSinSqrt_def : odeSinSqrt = 4 * (varX + 1) * varZ ^ 2 + varY ^ 2 - 1 := by rfl

/-- Linear Taylor polynomial `C (sin 1) + C (cos 1 / 2) * X` is a hyper local approximation (and
not a hyper Taylor approximation) of `odeSinSqrt` at `0`. -/
theorem isHyperLocalApprox_odeSinSqrt_taylor1 {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α)
    (hα0 : α ≠ 0) :
    IsHyperLocalApprox odeSinSqrt α
        (Polynomial.C (Real.sin 1 : ℂ) + Polynomial.C ((Real.cos 1 : ℂ) / 2) * Polynomial.X) ∧
      ¬IsHyperTaylorApprox odeSinSqrt α
        (Polynomial.C (Real.sin 1 : ℂ) + Polynomial.C ((Real.cos 1 : ℂ) / 2) * Polynomial.X) := by
  set s : ℂ := (Real.sin 1 : ℂ)
  set c : ℂ := (Real.cos 1 : ℂ)
  have hsc : s ^ 2 + c ^ 2 = 1 := by dsimp only [s, c]; exact_mod_cast Real.sin_sq_add_cos_sq 1
  have hs_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  have hc_pos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hc4 : c ^ 2 / 4 ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hc_pos.ne')) (by norm_num)
  have hsc_ne : c ^ 2 + s * c ≠ 0 := by
    have hreal : 0 < Real.cos 1 ^ 2 + Real.sin 1 * Real.cos 1 := by positivity
    simpa only [s, c, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add, ne_eq,
      Complex.ofReal_eq_zero] using hreal.ne'
  refine isHyperLocal_and_not_taylor_of_linear_cubic (c₃ := 0) hα hα0 hsc_ne (Or.inl hc4) ?_
  apply Polynomial.funext; intro z
  simp only [odeSinSqrt_def, odeStdPartPoly_sub, odeStdPartPoly_add, odeStdPartPoly_mul,
    odeStdPartPoly_pow, odeStdPartPoly_ofNat, odeStdPartPoly_varX, odeStdPartPoly_one,
    odeStdPartPoly_varZ, odeStdPartPoly_varY, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X, zero_mul, zero_add, mul_one,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, add_zero]
  linear_combination hsc

/-- Singular-coefficient ODE `F(Z, Y, X) = (X + 1) ^ 3 Z - 2 Y` (`(x + 1)^3 f' - 2 f = 0`). -/
def odeExpInvSq : MvPolynomial (Fin 3) ℂ := (varX + 1) ^ 3 * varZ - 2 * varY
theorem odeExpInvSq_def : odeExpInvSq = (varX + 1) ^ 3 * varZ - 2 * varY := by rfl

/-- Linear polynomial `1 + 2 X` is a hyper local approximation (and not a hyper Taylor
approximation) of `odeExpInvSq` with exact residual `2 * x ^ 3 + 6 * x ^ 2 + 2 * x`. -/
theorem isHyperLocalApprox_odeExpInvSq_linear {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α)
    (hα0 : α ≠ 0) :
    (∀ x : ℂ*, odeEval odeExpInvSq α (1 + 2 * Polynomial.X) x =
      2 * x ^ 3 + 6 * x ^ 2 + 2 * x) ∧
      IsHyperLocalApprox odeExpInvSq α (1 + 2 * Polynomial.X) ∧
      ¬IsHyperTaylorApprox odeExpInvSq α (1 + 2 * Polynomial.X) := by
  have hf : (1 + 2 * Polynomial.X : ℂ[X]) = Polynomial.C 1 + Polynomial.C 2 * Polynomial.X := by
    apply Polynomial.funext; intro z; simp
  have hP : odeStdPartPoly odeExpInvSq (Polynomial.C 1 + Polynomial.C 2 * Polynomial.X) =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 6 * Polynomial.X ^ 2 +
        Polynomial.C 2 * Polynomial.X ^ 3 := by
    apply Polynomial.funext; intro z; simp [odeExpInvSq_def]; ring
  refine ⟨fun x ↦ ?_, by
    rw [hf]
    exact isHyperLocal_and_not_taylor_of_linear_cubic hα hα0 (by norm_num) (Or.inr (by norm_num))
      hP⟩
  rw [hf, odeEval_linear_eq_odeStdPartPoly odeExpInvSq hα0 1 2 x, hP]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Polynomial.eval₂_X_pow, Hypercomplex.coe_ofComplexHom, ofComplex_ofNat]
  ring

end
end Papers.arxiv_2006_08395
