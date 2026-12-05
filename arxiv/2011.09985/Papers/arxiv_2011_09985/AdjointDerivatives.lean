module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peng Chen and Omar Ghattas, "Taylor approximation for chance constrained optimization problems
governed by partial differential equations with high-dimensional random parameters",
arXiv:2011.09985 (v1), https://arxiv.org/abs/2011.09985v1. Original paper copyright (c) 2020 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Adjoint Gradient and Meta-Lagrangian Hessian Action in Banach Spaces

This module formalizes the first- and second-order Fréchet derivative computations for reduced
functionals governed by abstract state equations in real Banach spaces via the Lagrangian and
meta-Lagrangian (adjoint and incremental adjoint) formalisms of Section 3.4 of Chen and Ghattas
(`arXiv:2011.09985v1`).

Given real normed (or Banach) spaces `U`, `V`, `M`, a residual operator
`R : U × M → StrongDual ℝ V` with weak form `r(u, v, m) = R (u, m) v`, and a scalar quantity of
interest `q : U × M → ℝ` (representing either the objective `q(·, ·, z)` or the constraint
`f(·, ·, z)` at a fixed optimization variable `z`), the state equation `R (u, m) = 0` implicitly
determines a state map `uSol : M → U` and reduced functional `qRed m = q (uSol m, m)`.

## Main declarations

* `Papers.arxiv_2011_09985.innerLagrangian`: the Lagrangian functional
  `L(u, v, m) = q(u, m) + R(u, m) v`.
* `Papers.arxiv_2011_09985.innerLagrangian_eq_of_state`: on any state solution `R(u, m) = 0`,
  the Lagrangian coincides with `q(u, m)` for every multiplier `v`.
* `Papers.arxiv_2011_09985.partialFDerivU`, `Papers.arxiv_2011_09985.partialFDerivM`: partial
  Fréchet derivatives on `U × M` with respect to the state and parameter factors.
* `Papers.arxiv_2011_09985.secondPartialUU`, `Papers.arxiv_2011_09985.secondPartialUM`,
  `Papers.arxiv_2011_09985.secondPartialMU`, `Papers.arxiv_2011_09985.secondPartialMM`:
  second-order partial Fréchet derivatives on `U × M`, together with mixed-partial symmetry
  `secondPartialUM_eq_secondPartialMU`.
* `Papers.arxiv_2011_09985.exists_contDiffAt_stateMap`: Banach-space Implicit Function Theorem
  yielding a locally unique `C²` state solution map `uSol : M → U` whenever `R` is `C²` and
  `∂_u R(uBar, mBar)` is invertible.
* `Papers.arxiv_2011_09985.incremental_state_eq`: differentiation of `R(uSol m, m) = 0` yields
  the incremental state equation for `uHat = D uSol(mBar) mHat`.
* `Papers.arxiv_2011_09985.hasFDerivAt_reduced_of_adjoint`,
  `Papers.arxiv_2011_09985.adjoint_gradient_eq`: if `vBar` solves the adjoint equation, the
  total Fréchet derivative of `qRed` equals the partial derivative of the Lagrangian with respect
  to `m`.
* `Papers.arxiv_2011_09985.metaLagrangian`: the second-order meta-Lagrangian functional
  `L^H(u, v, m; uHat, vHat, mHat)` and its exact partial variations with respect to `v`, `u`, and
  `m` (`hasFDerivAt_metaLagrangian_v`, `hasFDerivAt_metaLagrangian_u`,
  `hasFDerivAt_metaLagrangian_m`).
* `Papers.arxiv_2011_09985.hessian_action_eq`,
  `Papers.arxiv_2011_09985.fderiv_fderiv_reduced_eq`: exact second Fréchet derivative (Hessian
  action) of `qRed` via the adjoint, incremental state, and incremental adjoint equations,
  together with Hessian symmetry `Papers.arxiv_2011_09985.hessian_action_symm`.
* `Papers.arxiv_2011_09985.nonlinearWitness_adjoint_gradient_eq`,
  `Papers.arxiv_2011_09985.nonlinearWitness_hessian_action_eq`: concrete nonlinear
  intended-domain verification on `R(u, m) = exp m * u - 1` and `q(u, m) = u ^ 2` under standard
  Lean axioms.

## Source correspondence

Formalizes Section 3.4 of `arXiv:2011.09985v1` (`article.tex`, lines 408–553), covering:
* `eq:adjoint_op` (mixed-partial symmetry / adjoint pairing): `secondPartialUM_eq_secondPartialMU`,
  `weakResidual_secondPartialUM_eq_secondPartialMU`.
* `eq:PDE_strong`, `eq:PDE`, `eq:state` (strong and weak state equations):
  `innerLagrangian_eq_of_state`, `exists_contDiffAt_stateMap`.
* `eq:Lagrangian Inner`, `eq:rq_bar`, `eq:rf_bar` (Lagrangian functional): `innerLagrangian`,
  `innerLagrangian_eq_of_state`.
* `eq:adjoint_q`, `eq:adjoint_f` (adjoint equation) and `eq:gradient_q`, `eq:gradient_f`
  (reduced gradient): `hasFDerivAt_reduced_of_adjoint`, `adjoint_gradient_eq`,
  `hasFDerivAt_innerLagrangian_u_eq_zero_iff`.
* `eq:meta_lag` (meta-Lagrangian): `metaLagrangian`, `hasFDerivAt_metaLagrangian_v`,
  `hasFDerivAt_metaLagrangian_u`, `hasFDerivAt_metaLagrangian_m`.
* `eq:incfwd_q`, `eq:incfwd_f` (incremental state equation): `incremental_state_eq`,
  `hasFDerivAt_metaLagrangian_v_eq_zero_iff`.
* `eq:incadj_q`, `eq:incadj_f` (incremental adjoint equation):
  `hasFDerivAt_metaLagrangian_u_eq_zero_iff`.
* `eq:Hessian_q`, `eq:Hessian_f` (Hessian action): `fderiv_fderiv_reduced_eq`,
  `hessian_action_eq`, `hessian_action_symm`.

## Formalization Notes

None.
-/

public section

open Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2011_09985

section PartialDerivatives

variable {U M F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Partial Fréchet derivative of `g : U × M → F` with respect to the first (state) argument
`u ∈ U` at `(u, m)`, defined as `fderiv ℝ g (u, m) ∘L inl ℝ U M`. -/
noncomputable def partialFDerivU (g : U × M → F) (p : U × M) : U →L[ℝ] F :=
  (fderiv ℝ g p).comp (inl ℝ U M)

/-- Partial Fréchet derivative of `g : U × M → F` with respect to the second (parameter) argument
`m ∈ M` at `(u, m)`, defined as `fderiv ℝ g (u, m) ∘L inr ℝ U M`. -/
noncomputable def partialFDerivM (g : U × M → F) (p : U × M) : M →L[ℝ] F :=
  (fderiv ℝ g p).comp (inr ℝ U M)

theorem partialFDerivU_def (g : U × M → F) (p : U × M) :
    partialFDerivU g p = (fderiv ℝ g p).comp (inl ℝ U M) := by
  rfl

theorem partialFDerivM_def (g : U × M → F) (p : U × M) :
    partialFDerivM g p = (fderiv ℝ g p).comp (inr ℝ U M) := by
  rfl

@[simp]
theorem partialFDerivU_apply (g : U × M → F) (p : U × M) (uTilde : U) :
    partialFDerivU g p uTilde = fderiv ℝ g p (uTilde, 0) := by
  rfl

@[simp]
theorem partialFDerivM_apply (g : U × M → F) (p : U × M) (mTilde : M) :
    partialFDerivM g p mTilde = fderiv ℝ g p (0, mTilde) := by
  rfl

/-- Second-order partial Fréchet derivative `∂_{uu} g(p)(uHat, uTilde)` of `g : U × M → F`. -/
noncomputable def secondPartialUU (g : U × M → F) (p : U × M) (uHat uTilde : U) : F :=
  fderiv ℝ (fderiv ℝ g) p (uHat, 0) (uTilde, 0)

/-- Mixed second-order partial Fréchet derivative `∂_{um} g(p)(mHat, uTilde)` of `g : U × M → F`,
representing the `m`-variation along `mHat` of `uTilde ↦ ∂_u g(p) uTilde`. -/
noncomputable def secondPartialUM (g : U × M → F) (p : U × M) (mHat : M) (uTilde : U) : F :=
  fderiv ℝ (fderiv ℝ g) p (0, mHat) (uTilde, 0)

/-- Mixed second-order partial Fréchet derivative `∂_{mu} g(p)(uHat, mTilde)` of `g : U × M → F`,
representing the `u`-variation along `uHat` of `mTilde ↦ ∂_m g(p) mTilde`. -/
noncomputable def secondPartialMU (g : U × M → F) (p : U × M) (uHat : U) (mTilde : M) : F :=
  fderiv ℝ (fderiv ℝ g) p (uHat, 0) (0, mTilde)

/-- Second-order partial Fréchet derivative `∂_{mm} g(p)(mHat, mTilde)` of `g : U × M → F`. -/
noncomputable def secondPartialMM (g : U × M → F) (p : U × M) (mHat mTilde : M) : F :=
  fderiv ℝ (fderiv ℝ g) p (0, mHat) (0, mTilde)

theorem secondPartialUU_def (g : U × M → F) (p : U × M) (uHat uTilde : U) :
    secondPartialUU g p uHat uTilde = fderiv ℝ (fderiv ℝ g) p (uHat, 0) (uTilde, 0) := by
  rfl

theorem secondPartialUM_def (g : U × M → F) (p : U × M) (mHat : M) (uTilde : U) :
    secondPartialUM g p mHat uTilde = fderiv ℝ (fderiv ℝ g) p (0, mHat) (uTilde, 0) := by
  rfl

theorem secondPartialMU_def (g : U × M → F) (p : U × M) (uHat : U) (mTilde : M) :
    secondPartialMU g p uHat mTilde = fderiv ℝ (fderiv ℝ g) p (uHat, 0) (0, mTilde) := by
  rfl

theorem secondPartialMM_def (g : U × M → F) (p : U × M) (mHat mTilde : M) :
    secondPartialMM g p mHat mTilde = fderiv ℝ (fderiv ℝ g) p (0, mHat) (0, mTilde) := by
  rfl

/-- Symmetry of the mixed second partial Fréchet derivatives for a `C²` map on `U × M`:
`∂_{um} g(p)(mHat, uTilde) = ∂_{mu} g(p)(uTilde, mHat)`. -/
theorem secondPartialUM_eq_secondPartialMU {g : U × M → F} {p : U × M}
    (hg : ContDiffAt ℝ 2 g p) (mHat : M) (uTilde : U) :
    secondPartialUM g p mHat uTilde = secondPartialMU g p uTilde mHat :=
  (hg.isSymmSndFDerivAt (by simp)).eq (0, mHat) (uTilde, 0)

/-- Symmetry of `∂_{uu} g(p)` for a `C²` map on `U × M`. -/
theorem secondPartialUU_symm {g : U × M → F} {p : U × M}
    (hg : ContDiffAt ℝ 2 g p) (u₁ u₂ : U) :
    secondPartialUU g p u₁ u₂ = secondPartialUU g p u₂ u₁ :=
  (hg.isSymmSndFDerivAt (by simp)).eq (u₁, 0) (u₂, 0)

/-- Symmetry of `∂_{mm} g(p)` for a `C²` map on `U × M`. -/
theorem secondPartialMM_symm {g : U × M → F} {p : U × M}
    (hg : ContDiffAt ℝ 2 g p) (m₁ m₂ : M) :
    secondPartialMM g p m₁ m₂ = secondPartialMM g p m₂ m₁ :=
  (hg.isSymmSndFDerivAt (by simp)).eq (0, m₁) (0, m₂)

/-- Bilinear block decomposition of the second Fréchet derivative on `U × M` into its four partial
blocks `∂_{uu}`, `∂_{um}`, `∂_{mu}`, `∂_{mm}`. -/
theorem fderiv_fderiv_prod_apply (g : U × M → F) (p : U × M)
    (u₁ u₂ : U) (m₁ m₂ : M) :
    fderiv ℝ (fderiv ℝ g) p (u₁, m₁) (u₂, m₂) =
      secondPartialUU g p u₁ u₂ + secondPartialUM g p m₁ u₂ +
        secondPartialMU g p u₁ m₂ + secondPartialMM g p m₁ m₂ := by
  have h1 : (u₁, m₁) = (u₁, 0) + (0, m₁) := by ext <;> simp
  have h2 : (u₂, m₂) = (u₂, 0) + (0, m₂) := by ext <;> simp
  rw [h1, h2]
  simp only [ContinuousLinearMap.map_add, add_apply,
    secondPartialUU_def, secondPartialUM_def, secondPartialMU_def, secondPartialMM_def]
  change ((fderiv ℝ (fderiv ℝ g) p) (u₁, 0)) (u₂, 0) + ((fderiv ℝ (fderiv ℝ g) p) (u₁, 0)) (0, m₂) +
      (((fderiv ℝ (fderiv ℝ g) p) (0, m₁)) (u₂, 0) + ((fderiv ℝ (fderiv ℝ g) p) (0, m₁)) (0, m₂)) =
    ((fderiv ℝ (fderiv ℝ g) p) (u₁, 0)) (u₂, 0) + ((fderiv ℝ (fderiv ℝ g) p) (0, m₁)) (u₂, 0) +
      ((fderiv ℝ (fderiv ℝ g) p) (u₁, 0)) (0, m₂) + ((fderiv ℝ (fderiv ℝ g) p) (0, m₁)) (0, m₂)
  abel

/-- Evaluating a `StrongDual ℝ V`-valued map at a fixed test vector `v : V` commutes with its
first Fréchet derivative. -/
private lemma hasFDerivAt_eval_dual {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : E → StrongDual ℝ V} {p : E} (hR : DifferentiableAt ℝ R p) (v : V) :
    HasFDerivAt (fun x ↦ R x v) ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ R p)) p :=
  (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hR.hasFDerivAt

/-- Evaluating a `C²` `StrongDual ℝ V`-valued map at a fixed test vector `v : V` commutes with its
second Fréchet derivative. -/
private lemma fderiv_fderiv_eval_dual_apply {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : E → StrongDual ℝ V} {p : E} (hR : ContDiffAt ℝ 2 R p) (v : V) (w₁ w₂ : E) :
    fderiv ℝ (fderiv ℝ (fun x ↦ R x v)) p w₁ w₂ = fderiv ℝ (fderiv ℝ R) p w₁ w₂ v := by
  have hev : fderiv ℝ (fun x ↦ R x v) =ᶠ[𝓝 p]
      fun x ↦ (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ R x) := by
    have hdiff : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ R x :=
      ((hR.of_le one_le_two).eventually (by simp)).mono fun _ hx ↦
        hx.differentiableAt one_ne_zero
    filter_upwards [hdiff] with x hx
    exact (hasFDerivAt_eval_dual hx v).fderiv
  have hcomp : HasFDerivAt (fun x ↦ (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ R x))
      ((ContinuousLinearMap.compL ℝ E (StrongDual ℝ V) ℝ (ContinuousLinearMap.apply ℝ ℝ v)).comp
        (fderiv ℝ (fderiv ℝ R) p)) p :=
    (ContinuousLinearMap.compL ℝ E (StrongDual ℝ V) ℝ
      (ContinuousLinearMap.apply ℝ ℝ v)).hasFDerivAt.comp p (hR.hasFDerivAt_fderiv le_rfl)
  rw [hev.fderiv_eq, hcomp.fderiv]
  rfl

end PartialDerivatives

section WeakFormAndLagrangianDefs

variable {U V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The parameterized weak form `r(u, v, m) = ⟨v, R(u, m)⟩` associated with the strong residual
operator `R : U × M → StrongDual ℝ V`. -/
def paramWeakResidual (R : U × M → StrongDual ℝ V) (u : U) (v : V) (m : M) : ℝ :=
  R (u, m) v

@[simp]
theorem paramWeakResidual_apply (R : U × M → StrongDual ℝ V) (u : U) (v : V) (m : M) :
    paramWeakResidual R u v m = R (u, m) v := by
  rfl

/-- The inner Lagrangian functional `L(u, v, m) = q(u, m) + R(u, m) v` with adjoint variable
`v ∈ V` acting as Lagrange multiplier for the state equation `R(u, m) = 0`. -/
def innerLagrangian (q : U × M → ℝ) (R : U × M → StrongDual ℝ V)
    (u : U) (v : V) (m : M) : ℝ :=
  q (u, m) + R (u, m) v

theorem innerLagrangian_def (q : U × M → ℝ) (R : U × M → StrongDual ℝ V)
    (u : U) (v : V) (m : M) :
    innerLagrangian q R u v m = q (u, m) + R (u, m) v := by
  rfl

/-- Whenever `(u, m)` satisfies the strong state equation `R (u, m) = 0`, the Lagrangian
coincides with `q (u, m)` for every adjoint variable `v ∈ V`. -/
theorem innerLagrangian_eq_of_state {q : U × M → ℝ} {R : U × M → StrongDual ℝ V}
    {u : U} {m : M} (hstate : R (u, m) = 0) (v : V) :
    innerLagrangian q R u v m = q (u, m) := by
  simp [innerLagrangian, hstate]

/-- The strong state equation `R (u, m) = 0` is equivalent to the vanishing of the weak form
`R (u, m) vTilde = 0` for all test functions `vTilde ∈ V`. -/
theorem state_eq_zero_iff {R : U × M → StrongDual ℝ V} {u : U} {m : M} :
    R (u, m) = 0 ↔ ∀ vTilde : V, paramWeakResidual R u vTilde m = 0 := by
  constructor
  · intro h vTilde
    simp [paramWeakResidual, h]
  · intro h
    ext vTilde
    exact h vTilde

/-- Fréchet derivative of `v ↦ innerLagrangian q R u v m`: since the Lagrangian is affine in `v`,
its `v`-derivative is simply `R (u, m)`. -/
theorem hasFDerivAt_innerLagrangian_v (q : U × M → ℝ) (R : U × M → StrongDual ℝ V)
    (u : U) (v : V) (m : M) :
    HasFDerivAt (fun v' ↦ innerLagrangian q R u v' m) (R (u, m)) v := by
  simpa only [innerLagrangian, zero_add] using
    (hasFDerivAt_const (q (u, m)) v).fun_add (R (u, m)).hasFDerivAt

/-- Setting the first-order variation of the Lagrangian with respect to the adjoint `v` to zero
recovers the state equation `R (u, m) = 0`. -/
theorem hasFDerivAt_innerLagrangian_v_eq_zero_iff (q : U × M → ℝ) (R : U × M → StrongDual ℝ V)
    (u : U) (v : V) (m : M) :
    fderiv ℝ (fun v' ↦ innerLagrangian q R u v' m) v = 0 ↔ ∀ vTilde : V, R (u, m) vTilde = 0 := by
  rw [(hasFDerivAt_innerLagrangian_v q R u v m).fderiv]
  exact state_eq_zero_iff

end WeakFormAndLagrangianDefs

section LagrangianAndFirstOrder

variable {U V M : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- Mixed second partial derivative symmetry for the weak residual `r(u, v, m) = R(u, m) v`. -/
theorem weakResidual_secondPartialUM_eq_secondPartialMU
    {R : U × M → StrongDual ℝ V} {p : U × M} (hR : ContDiffAt ℝ 2 R p)
    (v : V) (mHat : M) (uTilde : U) :
    secondPartialUM (fun x : U × M ↦ R x v) p mHat uTilde =
      secondPartialMU (fun x : U × M ↦ R x v) p uTilde mHat :=
  secondPartialUM_eq_secondPartialMU
    ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp p hR) mHat uTilde

/-- Fréchet derivative of `u ↦ innerLagrangian q R u v m` at `uBar`. -/
theorem hasFDerivAt_innerLagrangian_u {q : U × M → ℝ} {R : U × M → StrongDual ℝ V}
    {uBar : U} {v : V} {mBar : M}
    (hq : DifferentiableAt ℝ q (uBar, mBar)) (hR : DifferentiableAt ℝ R (uBar, mBar)) :
    HasFDerivAt (fun u ↦ innerLagrangian q R u v mBar)
      (partialFDerivU q (uBar, mBar) +
        (ContinuousLinearMap.apply ℝ ℝ v).comp (partialFDerivU R (uBar, mBar))) uBar := by
  have hqU : HasFDerivAt (fun u ↦ q (u, mBar)) (partialFDerivU q (uBar, mBar)) uBar :=
    hq.hasFDerivAt.comp uBar (hasFDerivAt_prodMk_left uBar mBar)
  have hRU : HasFDerivAt (fun u ↦ R (u, mBar) v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (partialFDerivU R (uBar, mBar))) uBar := by
    have h1 := (hasFDerivAt_eval_dual hR v).comp uBar
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) uBar mBar)
    simpa only [Function.comp_def, partialFDerivU_def, ContinuousLinearMap.comp_assoc] using h1
  exact hqU.fun_add hRU

/-- Setting the first-order variation of `innerLagrangian` with respect to the state `u` to zero
is equivalent to the adjoint equation
`∀ uTilde, ∂_u R(uBar, mBar) uTilde vBar = - ∂_u q(uBar, mBar) uTilde`. -/
theorem hasFDerivAt_innerLagrangian_u_eq_zero_iff {q : U × M → ℝ} {R : U × M → StrongDual ℝ V}
    {uBar : U} {vBar : V} {mBar : M}
    (hq : DifferentiableAt ℝ q (uBar, mBar)) (hR : DifferentiableAt ℝ R (uBar, mBar)) :
    fderiv ℝ (fun u ↦ innerLagrangian q R u vBar mBar) uBar = 0 ↔
      ∀ uTilde : U, partialFDerivU R (uBar, mBar) uTilde vBar =
        -partialFDerivU q (uBar, mBar) uTilde := by
  rw [(hasFDerivAt_innerLagrangian_u hq hR).fderiv]
  constructor
  · intro h uTilde
    have hu := congrArg (fun L : U →L[ℝ] ℝ ↦ L uTilde) h
    simp only [add_apply, comp_apply, apply_apply, zero_apply] at hu
    linarith
  · intro h
    ext uTilde
    simp only [add_apply, comp_apply, apply_apply, zero_apply, h uTilde, add_neg_cancel]

/-- Fréchet derivative of `m ↦ innerLagrangian q R uBar vBar m` at `mBar`. -/
theorem hasFDerivAt_innerLagrangian_m {q : U × M → ℝ} {R : U × M → StrongDual ℝ V}
    {uBar : U} {vBar : V} {mBar : M}
    (hq : DifferentiableAt ℝ q (uBar, mBar)) (hR : DifferentiableAt ℝ R (uBar, mBar)) :
    HasFDerivAt (fun m ↦ innerLagrangian q R uBar vBar m)
      (partialFDerivM q (uBar, mBar) +
        (ContinuousLinearMap.apply ℝ ℝ vBar).comp (partialFDerivM R (uBar, mBar))) mBar := by
  have hqM : HasFDerivAt (fun m ↦ q (uBar, m)) (partialFDerivM q (uBar, mBar)) mBar :=
    hq.hasFDerivAt.comp mBar (hasFDerivAt_prodMk_right uBar mBar)
  have hRM : HasFDerivAt (fun m ↦ R (uBar, m) vBar)
      ((ContinuousLinearMap.apply ℝ ℝ vBar).comp (partialFDerivM R (uBar, mBar))) mBar := by
    have h1 := (hasFDerivAt_eval_dual hR vBar).comp mBar
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) uBar mBar)
    simpa only [Function.comp_def, partialFDerivM_def, ContinuousLinearMap.comp_assoc] using h1
  exact hqM.fun_add hRM

/-- **Incremental state equation.**
If `uSol : M → U` solves `R (uSol m, m) = 0` near `mBar` with `HasFDerivAt uSol Du mBar` and
`uSol mBar = uBar`, then for every direction `mHat ∈ M`, the state sensitivity `Du mHat` satisfies
`∂_u R(uBar, mBar)(Du mHat) vTilde = - ∂_m R(uBar, mBar) mHat vTilde` for all `vTilde ∈ V`. -/
theorem incremental_state_eq {R : U × M → StrongDual ℝ V} {uSol : M → U}
    {Du : M →L[ℝ] U} {uBar : U} {mBar : M}
    (huBar : uSol mBar = uBar)
    (hR : DifferentiableAt ℝ R (uBar, mBar))
    (hu : HasFDerivAt uSol Du mBar)
    (hstate : ∀ᶠ m in 𝓝 mBar, R (uSol m, m) = 0)
    (mHat : M) (vTilde : V) :
    partialFDerivU R (uBar, mBar) (Du mHat) vTilde =
      -partialFDerivM R (uBar, mBar) mHat vTilde := by
  have hcomp : HasFDerivAt (fun m ↦ R (uSol m, m))
      ((fderiv ℝ R (uBar, mBar)).comp (Du.prod (ContinuousLinearMap.id ℝ M))) mBar := by
    have hR' : HasFDerivAt R (fderiv ℝ R (uBar, mBar)) (uSol mBar, mBar) := by
      rw [huBar]
      exact hR.hasFDerivAt
    have hg : HasFDerivAt (fun m : M ↦ (uSol m, m))
        (Du.prod (ContinuousLinearMap.id ℝ M)) mBar :=
      hu.prodMk (hasFDerivAt_id mBar)
    exact hR'.comp (f := fun m : M ↦ (uSol m, m)) mBar hg
  have hzero : HasFDerivAt (fun m ↦ R (uSol m, m)) 0 mBar :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : StrongDual ℝ V) mBar).congr_of_eventuallyEq hstate
  have huniq := hcomp.unique hzero
  have hval := congrArg (fun L : M →L[ℝ] StrongDual ℝ V ↦ L mHat vTilde) huniq
  have hsplit : (Du mHat, mHat) = (Du mHat, 0) + (0, mHat) := by ext <;> simp
  simp only [comp_apply, ContinuousLinearMap.prod_apply, id_apply, zero_apply] at hval
  rw [hsplit, map_add, add_apply] at hval
  simp only [partialFDerivU_apply, partialFDerivM_apply]
  linarith

/-- **Strong incremental state operator identity.** Under the hypotheses of `incremental_state_eq`,
`∂_u R(uBar, mBar) ∘ Du = - ∂_m R(uBar, mBar)`. -/
theorem incremental_state_clm_eq {R : U × M → StrongDual ℝ V} {uSol : M → U}
    {Du : M →L[ℝ] U} {uBar : U} {mBar : M}
    (huBar : uSol mBar = uBar)
    (hR : DifferentiableAt ℝ R (uBar, mBar))
    (hu : HasFDerivAt uSol Du mBar)
    (hstate : ∀ᶠ m in 𝓝 mBar, R (uSol m, m) = 0) :
    (partialFDerivU R (uBar, mBar)).comp Du = -partialFDerivM R (uBar, mBar) := by
  ext mHat vTilde
  simpa using incremental_state_eq huBar hR hu hstate mHat vTilde

/-- **First-order adjoint gradient formula as a `HasFDerivAt` statement.**
If `uSol` solves `R (uSol m, m) = 0` near `mBar` and `vBar ∈ V` satisfies the adjoint equation
`∀ uTilde, ∂_u R(uBar, mBar) uTilde vBar = - ∂_u q(uBar, mBar) uTilde`, then the reduced functional
`m ↦ q (uSol m, m)` is Fréchet differentiable at `mBar` with derivative
`∂_m q(uBar, mBar) + (eval vBar) ∘ ∂_m R(uBar, mBar)`. -/
theorem hasFDerivAt_reduced_of_adjoint {q : U × M → ℝ} {R : U × M → StrongDual ℝ V}
    {uSol : M → U} {Du : M →L[ℝ] U} {uBar : U} {vBar : V} {mBar : M}
    (huBar : uSol mBar = uBar)
    (hq : DifferentiableAt ℝ q (uBar, mBar))
    (hR : DifferentiableAt ℝ R (uBar, mBar))
    (hu : HasFDerivAt uSol Du mBar)
    (hstate : ∀ᶠ m in 𝓝 mBar, R (uSol m, m) = 0)
    (hadj : ∀ uTilde : U,
      partialFDerivU R (uBar, mBar) uTilde vBar = -partialFDerivU q (uBar, mBar) uTilde) :
    HasFDerivAt (fun m ↦ q (uSol m, m))
      (partialFDerivM q (uBar, mBar) +
        (ContinuousLinearMap.apply ℝ ℝ vBar).comp (partialFDerivM R (uBar, mBar))) mBar := by
  have hq' : HasFDerivAt q (fderiv ℝ q (uBar, mBar)) (uSol mBar, mBar) := by
    rw [huBar]; exact hq.hasFDerivAt
  have hg : HasFDerivAt (fun m : M ↦ (uSol m, m))
      (Du.prod (ContinuousLinearMap.id ℝ M)) mBar :=
    hu.prodMk (hasFDerivAt_id mBar)
  have hcomp : HasFDerivAt (fun m ↦ q (uSol m, m))
      ((fderiv ℝ q (uBar, mBar)).comp (Du.prod (ContinuousLinearMap.id ℝ M))) mBar :=
    hq'.comp (f := fun m : M ↦ (uSol m, m)) mBar hg
  convert hcomp using 1
  ext mTilde
  have hsplit : (Du mTilde, mTilde) = (Du mTilde, 0) + (0, mTilde) := by ext <;> simp
  simp only [add_apply, comp_apply, apply_apply, ContinuousLinearMap.prod_apply, id_apply]
  rw [hsplit, map_add]
  have hinc := incremental_state_eq huBar hR hu hstate mTilde vBar
  have hadj' := hadj (Du mTilde)
  simp only [partialFDerivU_apply, partialFDerivM_apply] at hinc hadj' ⊢
  linarith

/-- **Adjoint gradient identity.**
Under the state and adjoint equations, the directional derivative of the reduced functional
`qRed m = q (uSol m, m)` at `mBar` in direction `mTilde` equals
`∂_m q(uBar, mBar) mTilde + ∂_m R(uBar, mBar) mTilde vBar`. -/
theorem adjoint_gradient_eq {q : U × M → ℝ} {R : U × M → StrongDual ℝ V}
    {uSol : M → U} {Du : M →L[ℝ] U} {uBar : U} {vBar : V} {mBar : M}
    (huBar : uSol mBar = uBar)
    (hq : DifferentiableAt ℝ q (uBar, mBar))
    (hR : DifferentiableAt ℝ R (uBar, mBar))
    (hu : HasFDerivAt uSol Du mBar)
    (hstate : ∀ᶠ m in 𝓝 mBar, R (uSol m, m) = 0)
    (hadj : ∀ uTilde : U,
      partialFDerivU R (uBar, mBar) uTilde vBar = -partialFDerivU q (uBar, mBar) uTilde)
    (mTilde : M) :
    fderiv ℝ (fun m ↦ q (uSol m, m)) mBar mTilde =
      partialFDerivM q (uBar, mBar) mTilde + partialFDerivM R (uBar, mBar) mTilde vBar := by
  rw [(hasFDerivAt_reduced_of_adjoint huBar hq hR hu hstate hadj).fderiv]
  rfl

end LagrangianAndFirstOrder

section ImplicitStateMap

variable {U V M : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]

/-- **Banach-space Implicit Function Theorem for the state equation.**
If `R : U × M → StrongDual ℝ V` is `C^n` (`n ≠ 0`, in particular `C²`) at `(uBar, mBar)`,
`R (uBar, mBar) = 0`, and the linearized state operator `∂_u R(uBar, mBar) : U →L[ℝ] StrongDual ℝ V`
is invertible, then there exists a locally unique `C^n` state solution map `uSol : M → U` near
`mBar` with `uSol mBar = uBar` and `R (uSol m, m) = 0` on a neighborhood of `mBar`. -/
theorem exists_contDiffAt_stateMap {R : U × M → StrongDual ℝ V} {uBar : U} {mBar : M}
    {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hR : ContDiffAt ℝ n R (uBar, mBar))
    (hstate : R (uBar, mBar) = 0)
    (hinv : (partialFDerivU R (uBar, mBar)).IsInvertible) :
    ∃ uSol : M → U,
      uSol mBar = uBar ∧
      ContDiffAt ℝ n uSol mBar ∧
      (∀ᶠ m in 𝓝 mBar, R (uSol m, m) = 0) ∧
      (∀ᶠ p : U × M in 𝓝 (uBar, mBar), R p = 0 ↔ uSol p.2 = p.1) := by
  let Rswap : M × U → StrongDual ℝ V := fun p ↦ R (p.2, p.1)
  have hswap : ContDiffAt ℝ n Rswap (mBar, uBar) :=
    hR.comp (mBar, uBar) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hdiffR : DifferentiableAt ℝ R (uBar, mBar) := hR.differentiableAt (by exact_mod_cast hn)
  have hderivSwap :
      fderiv ℝ Rswap (mBar, uBar) ∘L inr ℝ M U = partialFDerivU R (uBar, mBar) := by
    have h1 : HasFDerivAt Rswap
        ((fderiv ℝ R (uBar, mBar)).comp ((snd ℝ M U).prod (fst ℝ M U))) (mBar, uBar) :=
      hdiffR.hasFDerivAt.comp (mBar, uBar) (hasFDerivAt_snd.prodMk hasFDerivAt_fst)
    rw [h1.fderiv]
    ext uTilde
    simp [partialFDerivU_apply]
  have hinvSwap : (fderiv ℝ Rswap (mBar, uBar) ∘L inr ℝ M U).IsInvertible := by
    rwa [hderivSwap]
  let uSol : M → U := hswap.implicitFunction hn hinvSwap
  refine ⟨uSol, hswap.implicitFunction_apply_self hn hinvSwap,
    hswap.contDiffAt_implicitFunction hn hinvSwap, ?_, ?_⟩
  · filter_upwards [hswap.eventually_apply_implicitFunction hn hinvSwap] with m hm
    simpa [Rswap, hstate] using hm
  · have heq := hswap.eventually_apply_eq_iff_implicitFunction hn hinvSwap
    have hcont : ContinuousAt (fun p : U × M ↦ (p.2, p.1)) (uBar, mBar) :=
      continuousAt_snd.prodMk continuousAt_fst
    filter_upwards [hcont.eventually heq] with p hp
    simpa [Rswap, hstate, uSol] using hp

end ImplicitStateMap

section MetaLagrangianAndSecondOrder

variable {U V M : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- The second-order meta-Lagrangian functional
`L^H(u, v, m; uHat, vHat, mHat) = (∂_m q(u, m) mHat + ∂_m R(u, m) mHat v) + R(u, m) vHat +`
`(∂_u R(u, m) uHat v + ∂_u q(u, m) uHat)`. -/
noncomputable def metaLagrangian (q : U × M → ℝ) (R : U × M → StrongDual ℝ V)
    (u : U) (v : V) (m : M) (uHat : U) (vHat : V) (mHat : M) : ℝ :=
  (partialFDerivM q (u, m) mHat + partialFDerivM R (u, m) mHat v) +
    R (u, m) vHat +
    (partialFDerivU R (u, m) uHat v + partialFDerivU q (u, m) uHat)

theorem metaLagrangian_def (q : U × M → ℝ) (R : U × M → StrongDual ℝ V)
    (u : U) (v : V) (m : M) (uHat : U) (vHat : V) (mHat : M) :
    metaLagrangian q R u v m uHat vHat mHat =
      (partialFDerivM q (u, m) mHat + partialFDerivM R (u, m) mHat v) +
        R (u, m) vHat +
        (partialFDerivU R (u, m) uHat v + partialFDerivU q (u, m) uHat) := by
  rfl

/-- Helper: Fréchet derivative of `p ↦ partialFDerivM g p mHat` for a `C²` map `g : U × M → F`. -/
private lemma hasFDerivAt_partialFDerivM_apply {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : U × M → F} {p : U × M} (hg : ContDiffAt ℝ 2 g p) (mHat : M) :
    HasFDerivAt (fun x ↦ partialFDerivM g x mHat)
      ((fderiv ℝ (fderiv ℝ g) p).flip (0, mHat)) p :=
  hg.hasFDerivAt_fderiv_apply le_rfl (0, mHat)

/-- Helper: Fréchet derivative of `p ↦ partialFDerivU g p uHat` for a `C²` map `g : U × M → F`. -/
private lemma hasFDerivAt_partialFDerivU_apply {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : U × M → F} {p : U × M} (hg : ContDiffAt ℝ 2 g p) (uHat : U) :
    HasFDerivAt (fun x ↦ partialFDerivU g x uHat)
      ((fderiv ℝ (fderiv ℝ g) p).flip (uHat, 0)) p :=
  hg.hasFDerivAt_fderiv_apply le_rfl (uHat, 0)

/-- Helper: joint Fréchet derivative of `(u, m) ↦ metaLagrangian q R u v m uHat vHat mHat`. -/
private lemma hasFDerivAt_metaLagrangian_prod {q : U × M → ℝ} {R : U × M → StrongDual ℝ V}
    {u : U} {v : V} {m : M} (uHat : U) (vHat : V) (mHat : M)
    (hq : ContDiffAt ℝ 2 q (u, m)) (hR : ContDiffAt ℝ 2 R (u, m)) :
    HasFDerivAt (fun p : U × M ↦ metaLagrangian q R p.1 v p.2 uHat vHat mHat)
      (((fderiv ℝ (fderiv ℝ q) (u, m)).flip (0, mHat) +
          (ContinuousLinearMap.apply ℝ ℝ v).comp
            ((fderiv ℝ (fderiv ℝ R) (u, m)).flip (0, mHat))) +
        (ContinuousLinearMap.apply ℝ ℝ vHat).comp (fderiv ℝ R (u, m)) +
        ((ContinuousLinearMap.apply ℝ ℝ v).comp
            ((fderiv ℝ (fderiv ℝ R) (u, m)).flip (uHat, 0)) +
          (fderiv ℝ (fderiv ℝ q) (u, m)).flip (uHat, 0))) (u, m) := by
  have h1 : HasFDerivAt (fun p : U × M ↦ partialFDerivM q p mHat)
      ((fderiv ℝ (fderiv ℝ q) (u, m)).flip (0, mHat)) (u, m) :=
    hasFDerivAt_partialFDerivM_apply hq mHat
  have h2 : HasFDerivAt (fun p : U × M ↦ partialFDerivM R p mHat v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp
        ((fderiv ℝ (fderiv ℝ R) (u, m)).flip (0, mHat))) (u, m) :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (u, m)
      (hasFDerivAt_partialFDerivM_apply hR mHat)
  have h3 : HasFDerivAt (fun p : U × M ↦ R p vHat)
      ((ContinuousLinearMap.apply ℝ ℝ vHat).comp (fderiv ℝ R (u, m))) (u, m) :=
    hasFDerivAt_eval_dual (hR.differentiableAt (by simp)) vHat
  have h4 : HasFDerivAt (fun p : U × M ↦ partialFDerivU R p uHat v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp
        ((fderiv ℝ (fderiv ℝ R) (u, m)).flip (uHat, 0))) (u, m) :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (u, m)
      (hasFDerivAt_partialFDerivU_apply hR uHat)
  have h5 : HasFDerivAt (fun p : U × M ↦ partialFDerivU q p uHat)
      ((fderiv ℝ (fderiv ℝ q) (u, m)).flip (uHat, 0)) (u, m) :=
    hasFDerivAt_partialFDerivU_apply hq uHat
  exact ((h1.fun_add h2).fun_add h3).fun_add (h4.fun_add h5)

/-- Variation of `metaLagrangian` with respect to the adjoint variable `v`:
`∂_v L^H = ∂_m R(u, m) mHat + ∂_u R(u, m) uHat`. -/
theorem hasFDerivAt_metaLagrangian_v (q : U × M → ℝ) (R : U × M → StrongDual ℝ V)
    (u : U) (v : V) (m : M) (uHat : U) (vHat : V) (mHat : M) :
    HasFDerivAt (fun v' ↦ metaLagrangian q R u v' m uHat vHat mHat)
      (partialFDerivM R (u, m) mHat + partialFDerivU R (u, m) uHat) v := by
  have h1 : HasFDerivAt (fun v' ↦ partialFDerivM q (u, m) mHat + partialFDerivM R (u, m) mHat v')
      (partialFDerivM R (u, m) mHat) v := by
    simpa only [zero_add] using
      (hasFDerivAt_const (partialFDerivM q (u, m) mHat) v).fun_add
        (partialFDerivM R (u, m) mHat).hasFDerivAt
  have h2 : HasFDerivAt (fun _ : V ↦ R (u, m) vHat) (0 : StrongDual ℝ V) v :=
    hasFDerivAt_const (R (u, m) vHat) v
  have h3 : HasFDerivAt (fun v' ↦ partialFDerivU R (u, m) uHat v' + partialFDerivU q (u, m) uHat)
      (partialFDerivU R (u, m) uHat) v := by
    simpa only [add_zero] using
      (partialFDerivU R (u, m) uHat).hasFDerivAt.fun_add
        (hasFDerivAt_const (partialFDerivU q (u, m) uHat) v)
  simpa only [metaLagrangian, add_zero] using (h1.fun_add h2).fun_add h3

/-- Setting the first-order variation of the meta-Lagrangian with respect to `v` to zero recovers
the incremental state equation
`∀ vTilde, ∂_u R(u, m) uHat vTilde = - ∂_m R(u, m) mHat vTilde`. -/
theorem hasFDerivAt_metaLagrangian_v_eq_zero_iff (q : U × M → ℝ) (R : U × M → StrongDual ℝ V)
    (u : U) (v : V) (m : M) (uHat : U) (vHat : V) (mHat : M) :
    fderiv ℝ (fun v' ↦ metaLagrangian q R u v' m uHat vHat mHat) v = 0 ↔
      ∀ vTilde : V, partialFDerivU R (u, m) uHat vTilde = -partialFDerivM R (u, m) mHat vTilde := by
  rw [(hasFDerivAt_metaLagrangian_v q R u v m uHat vHat mHat).fderiv]
  constructor
  · intro h vTilde
    have hv := congrArg (fun L : StrongDual ℝ V ↦ L vTilde) h
    simp only [add_apply, zero_apply] at hv
    linarith
  · intro h
    ext vTilde
    simp only [add_apply, zero_apply, h vTilde, add_neg_cancel]

/-- Variation of `metaLagrangian` with respect to the state variable `u`. -/
theorem hasFDerivAt_metaLagrangian_u {q : U × M → ℝ} {R : U × M → StrongDual ℝ V}
    {u : U} {v : V} {m : M} (uHat : U) (vHat : V) (mHat : M)
    (hq : ContDiffAt ℝ 2 q (u, m)) (hR : ContDiffAt ℝ 2 R (u, m)) :
    HasFDerivAt (fun u' ↦ metaLagrangian q R u' v m uHat vHat mHat)
      ((((fderiv ℝ (fderiv ℝ q) (u, m)).flip (0, mHat) +
          (ContinuousLinearMap.apply ℝ ℝ v).comp
            ((fderiv ℝ (fderiv ℝ R) (u, m)).flip (0, mHat))) +
        (ContinuousLinearMap.apply ℝ ℝ vHat).comp (fderiv ℝ R (u, m)) +
        ((ContinuousLinearMap.apply ℝ ℝ v).comp
            ((fderiv ℝ (fderiv ℝ R) (u, m)).flip (uHat, 0)) +
          (fderiv ℝ (fderiv ℝ q) (u, m)).flip (uHat, 0))).comp (inl ℝ U M)) u :=
  by
    simpa only [Function.comp_def] using
      (hasFDerivAt_metaLagrangian_prod uHat vHat mHat hq hR).comp u
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) u m)

/-- Directional `u`-variation of the meta-Lagrangian expressed in terms of the second partial
derivatives of `q` and `r(·, v, ·)`. -/
theorem fderiv_metaLagrangian_u_apply {q : U × M → ℝ} {R : U × M → StrongDual ℝ V}
    {u : U} {v : V} {m : M} (uHat : U) (vHat : V) (mHat : M)
    (hq : ContDiffAt ℝ 2 q (u, m)) (hR : ContDiffAt ℝ 2 R (u, m)) (uTilde : U) :
    fderiv ℝ (fun u' ↦ metaLagrangian q R u' v m uHat vHat mHat) u uTilde =
      partialFDerivU R (u, m) uTilde vHat +
        secondPartialUU (fun p ↦ R p v) (u, m) uHat uTilde +
        secondPartialUU q (u, m) uHat uTilde +
        secondPartialUM (fun p ↦ R p v) (u, m) mHat uTilde +
        secondPartialUM q (u, m) mHat uTilde := by
  rw [(hasFDerivAt_metaLagrangian_u uHat vHat mHat hq hR).fderiv]
  have hsymq := (hq.isSymmSndFDerivAt (by simp)).eq
  have hsymR := (hR.isSymmSndFDerivAt (by simp)).eq
  simp only [comp_apply, add_apply, flip_apply, apply_apply, inl_apply,
    partialFDerivU_apply, secondPartialUU_def, secondPartialUM_def,
    fderiv_fderiv_eval_dual_apply hR v]
  rw [hsymq (uTilde, 0) (0, mHat), hsymq (uTilde, 0) (uHat, 0),
    hsymR (uTilde, 0) (0, mHat), hsymR (uTilde, 0) (uHat, 0)]
  ring

/-- Setting the first-order variation of the meta-Lagrangian with respect to `u` to zero recovers
the incremental adjoint equation. -/
theorem hasFDerivAt_metaLagrangian_u_eq_zero_iff {q : U × M → ℝ} {R : U × M → StrongDual ℝ V}
    {u : U} {v : V} {m : M} (uHat : U) (vHat : V) (mHat : M)
    (hq : ContDiffAt ℝ 2 q (u, m)) (hR : ContDiffAt ℝ 2 R (u, m)) :
    fderiv ℝ (fun u' ↦ metaLagrangian q R u' v m uHat vHat mHat) u = 0 ↔
      ∀ uTilde : U, partialFDerivU R (u, m) uTilde vHat =
        -(secondPartialUU (fun p ↦ R p v) (u, m) uHat uTilde +
          secondPartialUU q (u, m) uHat uTilde +
          secondPartialUM (fun p ↦ R p v) (u, m) mHat uTilde +
          secondPartialUM q (u, m) mHat uTilde) := by
  constructor
  · intro h uTilde
    have hu := congrArg (fun L : U →L[ℝ] ℝ ↦ L uTilde) h
    rw [fderiv_metaLagrangian_u_apply uHat vHat mHat hq hR uTilde, zero_apply] at hu
    linarith
  · intro h
    ext uTilde
    rw [fderiv_metaLagrangian_u_apply uHat vHat mHat hq hR uTilde, h uTilde, zero_apply]
    ring

/-- Variation of `metaLagrangian` with respect to the parameter `m`. -/
theorem hasFDerivAt_metaLagrangian_m {q : U × M → ℝ} {R : U × M → StrongDual ℝ V}
    {u : U} {v : V} {m : M} (uHat : U) (vHat : V) (mHat : M)
    (hq : ContDiffAt ℝ 2 q (u, m)) (hR : ContDiffAt ℝ 2 R (u, m)) :
    HasFDerivAt (fun m' ↦ metaLagrangian q R u v m' uHat vHat mHat)
      ((((fderiv ℝ (fderiv ℝ q) (u, m)).flip (0, mHat) +
          (ContinuousLinearMap.apply ℝ ℝ v).comp
            ((fderiv ℝ (fderiv ℝ R) (u, m)).flip (0, mHat))) +
        (ContinuousLinearMap.apply ℝ ℝ vHat).comp (fderiv ℝ R (u, m)) +
        ((ContinuousLinearMap.apply ℝ ℝ v).comp
            ((fderiv ℝ (fderiv ℝ R) (u, m)).flip (uHat, 0)) +
          (fderiv ℝ (fderiv ℝ q) (u, m)).flip (uHat, 0))).comp (inr ℝ U M)) m :=
  by
    simpa only [Function.comp_def] using
      (hasFDerivAt_metaLagrangian_prod uHat vHat mHat hq hR).comp m
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) u m)

/-- Directional `m`-variation of the meta-Lagrangian:
`∂_m L^H mTilde = ∂_m R(u, m) mTilde vHat + ∂_{mu} r(uHat, mTilde) + ∂_{mu} q(uHat, mTilde) +`
`∂_{mm} r(mHat, mTilde) + ∂_{mm} q(mHat, mTilde)`. -/
theorem fderiv_metaLagrangian_m_apply {q : U × M → ℝ} {R : U × M → StrongDual ℝ V}
    {u : U} {v : V} {m : M} (uHat : U) (vHat : V) (mHat : M)
    (hq : ContDiffAt ℝ 2 q (u, m)) (hR : ContDiffAt ℝ 2 R (u, m)) (mTilde : M) :
    fderiv ℝ (fun m' ↦ metaLagrangian q R u v m' uHat vHat mHat) m mTilde =
      partialFDerivM R (u, m) mTilde vHat +
        secondPartialMU (fun p ↦ R p v) (u, m) uHat mTilde +
        secondPartialMU q (u, m) uHat mTilde +
        secondPartialMM (fun p ↦ R p v) (u, m) mHat mTilde +
        secondPartialMM q (u, m) mHat mTilde := by
  rw [(hasFDerivAt_metaLagrangian_m uHat vHat mHat hq hR).fderiv]
  have hsymq := (hq.isSymmSndFDerivAt (by simp)).eq
  have hsymR := (hR.isSymmSndFDerivAt (by simp)).eq
  simp only [comp_apply, add_apply, flip_apply, apply_apply, inr_apply,
    partialFDerivM_apply, secondPartialMU_def, secondPartialMM_def,
    fderiv_fderiv_eval_dual_apply hR v]
  rw [hsymq (0, mTilde) (0, mHat), hsymq (0, mTilde) (uHat, 0),
    hsymR (0, mTilde) (0, mHat), hsymR (0, mTilde) (uHat, 0)]
  ring

/-- Helper: second derivative of `p ↦ f p + g p` is the sum of the second derivatives. -/
private lemma fderiv_fderiv_add_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (w₁ w₂ : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f y + g y)) x w₁ w₂ =
      fderiv ℝ (fderiv ℝ f) x w₁ w₂ + fderiv ℝ (fderiv ℝ g) x w₁ w₂ := by
  have hev : fderiv ℝ (fun y ↦ f y + g y) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y + fderiv ℝ g y := by
    have hf1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
      ((hf.of_le one_le_two).eventually (by simp)).mono fun _ hy ↦
        hy.differentiableAt one_ne_zero
    have hg1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
      ((hg.of_le one_le_two).eventually (by simp)).mono fun _ hy ↦
        hy.differentiableAt one_ne_zero
    filter_upwards [hf1, hg1] with y hyf hyg
    exact fderiv_fun_add hyf hyg
  rw [hev.fderiv_eq,
    ((hf.hasFDerivAt_fderiv le_rfl).fun_add (hg.hasFDerivAt_fderiv le_rfl)).fderiv]
  rfl

/-- Helper: second Fréchet derivative of the graph map `m ↦ (uSol m, m)` is `(D² uSol, 0)`. -/
private lemma fderiv_fderiv_graph_apply {uSol : M → U} {mBar : M}
    (hu : ContDiffAt ℝ 2 uSol mBar) (mHat mTilde : M) :
    fderiv ℝ (fderiv ℝ (fun m : M ↦ (uSol m, m))) mBar mHat mTilde =
      (fderiv ℝ (fderiv ℝ uSol) mBar mHat mTilde, 0) := by
  have h1 : fderiv ℝ (fun m : M ↦ (uSol m, m)) =ᶠ[𝓝 mBar]
      fun m ↦ (inl ℝ U M).comp (fderiv ℝ uSol m) + inr ℝ U M := by
    have hu1 : ∀ᶠ m in 𝓝 mBar, DifferentiableAt ℝ uSol m :=
      ((hu.of_le one_le_two).eventually (by simp)).mono fun _ hm ↦
        hm.differentiableAt one_ne_zero
    filter_upwards [hu1] with m hm
    have hid : HasFDerivAt (fun x : M ↦ (uSol x, x))
        ((fderiv ℝ uSol m).prod (ContinuousLinearMap.id ℝ M)) m :=
      hm.hasFDerivAt.prodMk (hasFDerivAt_id m)
    rw [hid.fderiv]
    ext w
    · simp [ContinuousLinearMap.prod_apply]
    · simp [ContinuousLinearMap.prod_apply]
  have h2 : HasFDerivAt (fun m : M ↦ (inl ℝ U M).comp (fderiv ℝ uSol m) + inr ℝ U M)
      ((compL ℝ M U (U × M) (inl ℝ U M)).comp (fderiv ℝ (fderiv ℝ uSol) mBar)) mBar := by
    have hcomp : HasFDerivAt (fun m : M ↦ (inl ℝ U M).comp (fderiv ℝ uSol m))
        ((compL ℝ M U (U × M) (inl ℝ U M)).comp (fderiv ℝ (fderiv ℝ uSol) mBar)) mBar :=
      (compL ℝ M U (U × M) (inl ℝ U M)).hasFDerivAt.comp mBar
        (hu.hasFDerivAt_fderiv le_rfl)
    simpa only [add_zero] using hcomp.fun_add (hasFDerivAt_const (inr ℝ U M) mBar)
  rw [h1.fderiv_eq, h2.fderiv]
  rfl

/-- **Second-order Hessian action theorem via `fderiv ∘ fderiv`.**
Suppose `q` and `R` are `C²` at `(uBar, mBar)`, `uSol` is `C²` at `mBar` with `uSol mBar = uBar`
and `R (uSol m, m) = 0` near `mBar`, `vBar` solves the adjoint equation, `uHat` equals the state
sensitivity `fderiv ℝ uSol mBar mHat`, and `vHat` solves the incremental adjoint equation.
Then the second Fréchet derivative of `qRed m = q (uSol m, m)` at `mBar` acting on `(mHat, mTilde)`
equals `∂_m L^H(uBar, vBar, mBar; uHat, vHat, mHat) mTilde`:
`∂_m R(uBar, mBar) mTilde vHat + ∂_{mu} r(uHat, mTilde) + ∂_{mu} q(uHat, mTilde) +`
`∂_{mm} r(mHat, mTilde) + ∂_{mm} q(mHat, mTilde)`. -/
theorem fderiv_fderiv_reduced_eq {q : U × M → ℝ} {R : U × M → StrongDual ℝ V}
    {uSol : M → U} {uBar : U} {vBar : V} {mBar : M} {uHat : U} {vHat : V} {mHat : M}
    (huBar : uSol mBar = uBar)
    (hq : ContDiffAt ℝ 2 q (uBar, mBar))
    (hR : ContDiffAt ℝ 2 R (uBar, mBar))
    (hu : ContDiffAt ℝ 2 uSol mBar)
    (hstate : ∀ᶠ m in 𝓝 mBar, R (uSol m, m) = 0)
    (hadj : ∀ uTilde : U,
      partialFDerivU R (uBar, mBar) uTilde vBar = -partialFDerivU q (uBar, mBar) uTilde)
    (huHat : uHat = fderiv ℝ uSol mBar mHat)
    (hincAdj : ∀ uTilde : U,
      partialFDerivU R (uBar, mBar) uTilde vHat =
        -(secondPartialUU (fun p ↦ R p vBar) (uBar, mBar) uHat uTilde +
          secondPartialUU q (uBar, mBar) uHat uTilde +
          secondPartialUM (fun p ↦ R p vBar) (uBar, mBar) mHat uTilde +
          secondPartialUM q (uBar, mBar) mHat uTilde))
    (mTilde : M) :
    fderiv ℝ (fderiv ℝ (fun m ↦ q (uSol m, m))) mBar mHat mTilde =
      partialFDerivM R (uBar, mBar) mTilde vHat +
        secondPartialMU (fun p ↦ R p vBar) (uBar, mBar) uHat mTilde +
        secondPartialMU q (uBar, mBar) uHat mTilde +
        secondPartialMM (fun p ↦ R p vBar) (uBar, mBar) mHat mTilde +
        secondPartialMM q (uBar, mBar) mHat mTilde := by
  let L : U × M → ℝ := fun p ↦ q p + R p vBar
  let φ : M → U × M := fun m ↦ (uSol m, m)
  have hRv : ContDiffAt ℝ 2 (fun p : U × M ↦ R p vBar) (uBar, mBar) :=
    (ContinuousLinearMap.apply ℝ ℝ vBar).contDiff.contDiffAt.comp (uBar, mBar) hR
  have hL : ContDiffAt ℝ 2 L (φ mBar) := by
    change ContDiffAt ℝ 2 L (uSol mBar, mBar)
    rw [huBar]
    exact hq.add hRv
  have hφ : ContDiffAt ℝ 2 φ mBar := hu.prodMk contDiffAt_id
  -- Near `mBar`, `q (uSol m, m) = L (φ m)` because `R (uSol m, m) = 0`.
  have hev : (fun m ↦ q (uSol m, m)) =ᶠ[𝓝 mBar] L ∘ φ := by
    filter_upwards [hstate] with m hm
    simp [L, φ, hm]
  have hhev : fderiv ℝ (fun m ↦ q (uSol m, m)) =ᶠ[𝓝 mBar] fderiv ℝ (L ∘ φ) :=
    hev.eventuallyEq_nhds.mono fun m hm ↦ hm.fderiv_eq
  rw [hhev.fderiv_eq, TauCeti.fderiv_fderiv_comp_apply hL hφ mHat mTilde]
  -- Compute `D φ(mBar)` and `D² φ(mBar)`.
  have hφ1_eq : fderiv ℝ φ mBar = (fderiv ℝ uSol mBar).prod (ContinuousLinearMap.id ℝ M) :=
    ((hu.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_id mBar)).fderiv
  have hφ2 : fderiv ℝ (fderiv ℝ φ) mBar mHat mTilde =
      (fderiv ℝ (fderiv ℝ uSol) mBar mHat mTilde, 0) :=
    fderiv_fderiv_graph_apply hu mHat mTilde
  -- The first-order term `D L(uBar, mBar) (D² uSol (mHat, mTilde), 0)` vanishes by `hadj`.
  have hDL_u : ∀ uTilde : U, fderiv ℝ L (uBar, mBar) (uTilde, 0) = 0 := by
    intro uTilde
    have hq1 : DifferentiableAt ℝ q (uBar, mBar) := hq.differentiableAt (by simp)
    have hR1 : DifferentiableAt ℝ R (uBar, mBar) := hR.differentiableAt (by simp)
    have hL1 : HasFDerivAt L
        (fderiv ℝ q (uBar, mBar) +
          (ContinuousLinearMap.apply ℝ ℝ vBar).comp (fderiv ℝ R (uBar, mBar))) (uBar, mBar) :=
      hq1.hasFDerivAt.fun_add (hasFDerivAt_eval_dual hR1 vBar)
    rw [hL1.fderiv]
    have ha := hadj uTilde
    simp only [add_apply, comp_apply, apply_apply, partialFDerivU_apply] at ha ⊢
    linarith
  have hφmBar : φ mBar = (uBar, mBar) := Prod.ext huBar rfl
  rw [hφmBar, hφ1_eq, hφ2, hDL_u, add_zero]
  -- Expand `D² L ((uHat, mHat), (uTilde, mTilde))` into four partial blocks.
  set uTilde : U := fderiv ℝ uSol mBar mTilde
  have huHat' : (fderiv ℝ uSol mBar) mHat = uHat := huHat.symm
  simp only [ContinuousLinearMap.prod_apply, id_apply, huHat']
  rw [fderiv_fderiv_prod_apply L (uBar, mBar) uHat uTilde mHat mTilde]
  -- Split each partial block of `L = q + R · vBar` into `q` and `R · vBar`.
  have hL_uu : secondPartialUU L (uBar, mBar) uHat uTilde =
      secondPartialUU q (uBar, mBar) uHat uTilde +
        secondPartialUU (fun p ↦ R p vBar) (uBar, mBar) uHat uTilde :=
    fderiv_fderiv_add_apply hq hRv (uHat, 0) (uTilde, 0)
  have hL_um : secondPartialUM L (uBar, mBar) mHat uTilde =
      secondPartialUM q (uBar, mBar) mHat uTilde +
        secondPartialUM (fun p ↦ R p vBar) (uBar, mBar) mHat uTilde :=
    fderiv_fderiv_add_apply hq hRv (0, mHat) (uTilde, 0)
  have hL_mu : secondPartialMU L (uBar, mBar) uHat mTilde =
      secondPartialMU q (uBar, mBar) uHat mTilde +
        secondPartialMU (fun p ↦ R p vBar) (uBar, mBar) uHat mTilde :=
    fderiv_fderiv_add_apply hq hRv (uHat, 0) (0, mTilde)
  have hL_mm : secondPartialMM L (uBar, mBar) mHat mTilde =
      secondPartialMM q (uBar, mBar) mHat mTilde +
        secondPartialMM (fun p ↦ R p vBar) (uBar, mBar) mHat mTilde :=
    fderiv_fderiv_add_apply hq hRv (0, mHat) (0, mTilde)
  -- Eliminate `uTilde` via the incremental adjoint and incremental state equations.
  have hAdj := hincAdj uTilde
  have hInc := incremental_state_eq huBar (hR.differentiableAt (by simp))
    (hu.differentiableAt (by simp)).hasFDerivAt hstate mTilde vHat
  rw [hL_uu, hL_um, hL_mu, hL_mm]
  linarith

/-- **Second-order Hessian action theorem via `iteratedFDeriv`.**
Restates `fderiv_fderiv_reduced_eq` directly in terms of
`iteratedFDeriv ℝ 2 (fun m ↦ q (uSol m, m)) mBar ![mHat, mTilde]`. -/
theorem hessian_action_eq {q : U × M → ℝ} {R : U × M → StrongDual ℝ V}
    {uSol : M → U} {uBar : U} {vBar : V} {mBar : M} {uHat : U} {vHat : V} {mHat : M}
    (huBar : uSol mBar = uBar)
    (hq : ContDiffAt ℝ 2 q (uBar, mBar))
    (hR : ContDiffAt ℝ 2 R (uBar, mBar))
    (hu : ContDiffAt ℝ 2 uSol mBar)
    (hstate : ∀ᶠ m in 𝓝 mBar, R (uSol m, m) = 0)
    (hadj : ∀ uTilde : U,
      partialFDerivU R (uBar, mBar) uTilde vBar = -partialFDerivU q (uBar, mBar) uTilde)
    (huHat : uHat = fderiv ℝ uSol mBar mHat)
    (hincAdj : ∀ uTilde : U,
      partialFDerivU R (uBar, mBar) uTilde vHat =
        -(secondPartialUU (fun p ↦ R p vBar) (uBar, mBar) uHat uTilde +
          secondPartialUU q (uBar, mBar) uHat uTilde +
          secondPartialUM (fun p ↦ R p vBar) (uBar, mBar) mHat uTilde +
          secondPartialUM q (uBar, mBar) mHat uTilde))
    (mTilde : M) :
    iteratedFDeriv ℝ 2 (fun m ↦ q (uSol m, m)) mBar ![mHat, mTilde] =
      partialFDerivM R (uBar, mBar) mTilde vHat +
        secondPartialMU (fun p ↦ R p vBar) (uBar, mBar) uHat mTilde +
        secondPartialMU q (uBar, mBar) uHat mTilde +
        secondPartialMM (fun p ↦ R p vBar) (uBar, mBar) mHat mTilde +
        secondPartialMM q (uBar, mBar) mHat mTilde := by
  rw [iteratedFDeriv_two_apply]
  exact fderiv_fderiv_reduced_eq huBar hq hR hu hstate hadj huHat hincAdj mTilde

/-- The Hessian action equals the partial `m`-variation of `metaLagrangian`. -/
theorem hessian_action_eq_fderiv_metaLagrangian_m {q : U × M → ℝ} {R : U × M → StrongDual ℝ V}
    {uSol : M → U} {uBar : U} {vBar : V} {mBar : M} {uHat : U} {vHat : V} {mHat : M}
    (huBar : uSol mBar = uBar)
    (hq : ContDiffAt ℝ 2 q (uBar, mBar))
    (hR : ContDiffAt ℝ 2 R (uBar, mBar))
    (hu : ContDiffAt ℝ 2 uSol mBar)
    (hstate : ∀ᶠ m in 𝓝 mBar, R (uSol m, m) = 0)
    (hadj : ∀ uTilde : U,
      partialFDerivU R (uBar, mBar) uTilde vBar = -partialFDerivU q (uBar, mBar) uTilde)
    (huHat : uHat = fderiv ℝ uSol mBar mHat)
    (hincAdj : ∀ uTilde : U,
      partialFDerivU R (uBar, mBar) uTilde vHat =
        -(secondPartialUU (fun p ↦ R p vBar) (uBar, mBar) uHat uTilde +
          secondPartialUU q (uBar, mBar) uHat uTilde +
          secondPartialUM (fun p ↦ R p vBar) (uBar, mBar) mHat uTilde +
          secondPartialUM q (uBar, mBar) mHat uTilde))
    (mTilde : M) :
    iteratedFDeriv ℝ 2 (fun m ↦ q (uSol m, m)) mBar ![mHat, mTilde] =
      fderiv ℝ (fun m' ↦ metaLagrangian q R uBar vBar m' uHat vHat mHat) mBar mTilde := by
  rw [hessian_action_eq huBar hq hR hu hstate hadj huHat hincAdj mTilde,
    fderiv_metaLagrangian_m_apply uHat vHat mHat hq hR mTilde]

/-- **Symmetry of the reduced Hessian**: for `C²` objective `q` and `C²` state map `uSol`, the
reduced Hessian bilinear form `iteratedFDeriv ℝ 2 (fun m ↦ q (uSol m, m)) mBar` is symmetric. -/
theorem hessian_action_symm {q : U × M → ℝ} {uSol : M → U} {uBar : U} {mBar : M}
    (huBar : uSol mBar = uBar)
    (hq : ContDiffAt ℝ 2 q (uBar, mBar))
    (hu : ContDiffAt ℝ 2 uSol mBar)
    (mHat mTilde : M) :
    iteratedFDeriv ℝ 2 (fun m ↦ q (uSol m, m)) mBar ![mHat, mTilde] =
      iteratedFDeriv ℝ 2 (fun m ↦ q (uSol m, m)) mBar ![mTilde, mHat] := by
  have hcomp : ContDiffAt ℝ 2 (fun m ↦ q (uSol m, m)) mBar := by
    have hq' : ContDiffAt ℝ 2 q (uSol mBar, mBar) := by rwa [huBar]
    have hpair : ContDiffAt ℝ 2 (fun m : M ↦ (uSol m, m)) mBar := hu.prodMk contDiffAt_id
    exact ContDiffAt.comp mBar hq' hpair
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  exact (hcomp.isSymmSndFDerivAt (by simp)).eq mHat mTilde

end MetaLagrangianAndSecondOrder

section NonlinearWitness

/-- Concrete nonlinear residual `R(u, m) = (exp m * u - 1) • id_ℝ` modeling a scalar
parameter-dependent elliptic-type balance law `e^m u = 1`. -/
noncomputable def nonlinearWitnessResidual (p : ℝ × ℝ) : StrongDual ℝ ℝ :=
  (Real.exp p.2 * p.1 - 1) • ContinuousLinearMap.id ℝ ℝ

/-- Concrete nonlinear objective `q(u, m) = u ^ 2` for the witness problem. -/
def nonlinearWitnessObjective (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2

/-- Analytic state solution map `uSol(m) = exp (-m)` for `exp m * u - 1 = 0`. -/
noncomputable def nonlinearWitnessState (m : ℝ) : ℝ :=
  Real.exp (-m)

/-- The witness state map solves `nonlinearWitnessResidual (uSol m, m) = 0` for every `m ∈ ℝ`. -/
theorem nonlinearWitness_state_eq (m : ℝ) :
    nonlinearWitnessResidual (nonlinearWitnessState m, m) = 0 := by
  ext
  simp [nonlinearWitnessResidual, nonlinearWitnessState, ← Real.exp_add]

private lemma hasFDerivAt_nonlinearWitnessObjective (p : ℝ × ℝ) :
    HasFDerivAt nonlinearWitnessObjective ((2 * p.1) • fst ℝ ℝ ℝ) p := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * p.1) p.1 := by
    simpa using hasDerivAt_pow 2 p.1
  have h2 := h1.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  exact h2

private lemma hasFDerivAt_nonlinearWitnessResidual (p : ℝ × ℝ) :
    HasFDerivAt nonlinearWitnessResidual
      (((Real.exp p.2) • fst ℝ ℝ ℝ + (Real.exp p.2 * p.1) • snd ℝ ℝ ℝ).smulRight
        (ContinuousLinearMap.id ℝ ℝ)) p := by
  have hExp : HasFDerivAt (fun x : ℝ × ℝ ↦ Real.exp x.2) (Real.exp p.2 • snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_exp p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hMul := hExp.fun_mul (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hScal : HasFDerivAt (fun x : ℝ × ℝ ↦ Real.exp x.2 * x.1 - 1)
      ((Real.exp p.2) • fst ℝ ℝ ℝ + (Real.exp p.2 * p.1) • snd ℝ ℝ ℝ) p := by
    refine (hMul.sub_const 1).congr_fderiv ?_
    ext
    · simp [smul_eq_mul]
    · simp [smul_eq_mul]; ring
  exact hScal.smul_const (ContinuousLinearMap.id ℝ ℝ)

private lemma hasFDerivAt_nonlinearWitnessState (mBar : ℝ) :
    HasFDerivAt nonlinearWitnessState (toSpanSingleton ℝ (-Real.exp (-mBar))) mBar := by
  have h1 : HasDerivAt (fun m : ℝ ↦ Real.exp (-m)) (-Real.exp (-mBar)) mBar := by
    have hcomp := (Real.hasDerivAt_exp (-mBar)).comp mBar (hasDerivAt_id mBar).neg
    simpa only [Function.comp_def, mul_neg, mul_one] using hcomp
  exact h1.hasFDerivAt

/-- Concrete intended-domain non-vacuity check for `adjoint_gradient_eq`: on the nonlinear system
`R(u, m) = exp m * u - 1 = 0`, `q(u, m) = u ^ 2`, the adjoint multiplier `vBar = -2 exp (-2 mBar)`
satisfies the adjoint equation and `adjoint_gradient_eq` reproduces the exact analytic reduced
gradient `-2 exp (-2 mBar) * mTilde`. -/
theorem nonlinearWitness_adjoint_gradient_eq (mBar mTilde : ℝ) :
    let uBar := nonlinearWitnessState mBar
    let vBar := -2 * Real.exp (-2 * mBar)
    (∀ uTilde : ℝ,
      partialFDerivU nonlinearWitnessResidual (uBar, mBar) uTilde vBar =
        -partialFDerivU nonlinearWitnessObjective (uBar, mBar) uTilde) ∧
    fderiv ℝ (fun m ↦ nonlinearWitnessObjective (nonlinearWitnessState m, m)) mBar mTilde =
      -2 * Real.exp (-2 * mBar) * mTilde := by
  intro uBar vBar
  have hqDiff := hasFDerivAt_nonlinearWitnessObjective (uBar, mBar)
  have hRDiff := hasFDerivAt_nonlinearWitnessResidual (uBar, mBar)
  have huDiff := hasFDerivAt_nonlinearWitnessState mBar
  have hadj : ∀ uTilde : ℝ,
      partialFDerivU nonlinearWitnessResidual (uBar, mBar) uTilde vBar =
        -partialFDerivU nonlinearWitnessObjective (uBar, mBar) uTilde := by
    intro uTilde
    rw [partialFDerivU_apply, partialFDerivU_apply, hRDiff.fderiv, hqDiff.fderiv]
    simp only [smulRight_apply, add_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul,
      mul_zero, add_zero, id_apply, uBar, vBar, nonlinearWitnessState]
    have hexp : Real.exp mBar * Real.exp (-2 * mBar) = Real.exp (-mBar) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp mBar * uTilde * (-2 * Real.exp (-2 * mBar))
          = -2 * (Real.exp mBar * Real.exp (-2 * mBar)) * uTilde := by ring
      _ = -(2 * Real.exp (-mBar) * uTilde) := by rw [hexp]; ring
  refine ⟨hadj, ?_⟩
  have hgrad := adjoint_gradient_eq (uSol := nonlinearWitnessState) (uBar := uBar) (vBar := vBar)
    rfl hqDiff.differentiableAt hRDiff.differentiableAt huDiff
    (Eventually.of_forall nonlinearWitness_state_eq) hadj mTilde
  rw [hgrad, partialFDerivM_apply, partialFDerivM_apply, hqDiff.fderiv, hRDiff.fderiv]
  simp only [smulRight_apply, add_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul,
    mul_zero, zero_add, id_apply, uBar, vBar, nonlinearWitnessState]
  have h1 : Real.exp mBar * Real.exp (-mBar) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h1]
  ring

/-- Concrete intended-domain non-vacuity check for `hessian_action_eq`: on the nonlinear system
`R(u, m) = exp m * u - 1 = 0`, `q(u, m) = u ^ 2`, solving the adjoint, incremental state, and
incremental adjoint equations yields the exact analytic Hessian action
`4 * exp (-2 * mBar) * mHat * mTilde`. -/
theorem nonlinearWitness_hessian_action_eq (mBar mHat mTilde : ℝ) :
    iteratedFDeriv ℝ 2
      (fun m ↦ nonlinearWitnessObjective (nonlinearWitnessState m, m)) mBar ![mHat, mTilde] =
      4 * Real.exp (-2 * mBar) * mHat * mTilde := by
  let uBar := nonlinearWitnessState mBar
  let vBar := -2 * Real.exp (-2 * mBar)
  let uHat := -Real.exp (-mBar) * mHat
  let vHat := 4 * Real.exp (-2 * mBar) * mHat
  have hq : ContDiffAt ℝ 2 nonlinearWitnessObjective (uBar, mBar) := by
    unfold nonlinearWitnessObjective
    exact contDiffAt_fst.pow 2
  have hR : ContDiffAt ℝ 2 nonlinearWitnessResidual (uBar, mBar) := by
    unfold nonlinearWitnessResidual
    have hscal : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Real.exp p.2 * p.1 - 1) (uBar, mBar) :=
      ((Real.contDiff_exp.contDiffAt.comp (uBar, mBar) contDiffAt_snd).mul
        contDiffAt_fst).sub contDiffAt_const
    exact hscal.smul contDiffAt_const
  have hu : ContDiffAt ℝ 2 nonlinearWitnessState mBar := by
    unfold nonlinearWitnessState
    exact Real.contDiff_exp.contDiffAt.comp mBar contDiffAt_id.neg
  -- Compute exact first and second derivatives of `q` and `R · vBar`.
  have hq1_ev : fderiv ℝ nonlinearWitnessObjective =
      fun p : ℝ × ℝ ↦ (2 * p.1) • fst ℝ ℝ ℝ :=
    funext fun p ↦ (hasFDerivAt_nonlinearWitnessObjective p).fderiv
  have hR1_ev : fderiv ℝ nonlinearWitnessResidual =
      fun p : ℝ × ℝ ↦
        ((Real.exp p.2) • fst ℝ ℝ ℝ + (Real.exp p.2 * p.1) • snd ℝ ℝ ℝ).smulRight
          (ContinuousLinearMap.id ℝ ℝ) :=
    funext fun p ↦ (hasFDerivAt_nonlinearWitnessResidual p).fderiv
  have hRv1_ev : fderiv ℝ (fun p : ℝ × ℝ ↦ nonlinearWitnessResidual p vBar) =
      fun p : ℝ × ℝ ↦
        (vBar * Real.exp p.2) • fst ℝ ℝ ℝ + (vBar * Real.exp p.2 * p.1) • snd ℝ ℝ ℝ := by
    funext p
    rw [(hasFDerivAt_eval_dual (hasFDerivAt_nonlinearWitnessResidual p).differentiableAt
      vBar).fderiv, hR1_ev]
    ext <;> simp [smulRight_apply, smul_eq_mul] <;> ring
  have hq2 : fderiv ℝ (fderiv ℝ nonlinearWitnessObjective) (uBar, mBar) =
      ((2 : ℝ) • fst ℝ ℝ ℝ).smulRight (fst ℝ ℝ ℝ) := by
    rw [hq1_ev]
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ 2 * p.1) ((2 : ℝ) • fst ℝ ℝ ℝ) (uBar, mBar) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (uBar, mBar))).const_mul 2
    exact (h1.smul_const (fst ℝ ℝ ℝ)).fderiv
  have hRv2 : fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ nonlinearWitnessResidual p vBar)) (uBar, mBar) =
      ((vBar * Real.exp mBar) • snd ℝ ℝ ℝ).smulRight (fst ℝ ℝ ℝ) +
        ((vBar * Real.exp mBar) • fst ℝ ℝ ℝ +
          (vBar * Real.exp mBar * uBar) • snd ℝ ℝ ℝ).smulRight (snd ℝ ℝ ℝ) := by
    rw [hRv1_ev]
    have hExp : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.exp p.2)
        (Real.exp mBar • snd ℝ ℝ ℝ) (uBar, mBar) := by
      have h1 : HasFDerivAt (Real.exp ∘ Prod.snd) (Real.exp mBar • snd ℝ ℝ ℝ) (uBar, mBar) :=
        (Real.hasDerivAt_exp mBar).comp_hasFDerivAt (uBar, mBar)
          (hasFDerivAt_snd (𝕜 := ℝ) (p := (uBar, mBar)))
      exact h1
    have hA : HasFDerivAt (fun p : ℝ × ℝ ↦ vBar * Real.exp p.2)
        ((vBar * Real.exp mBar) • snd ℝ ℝ ℝ) (uBar, mBar) := by
      simpa [smul_smul] using hExp.const_mul vBar
    have hB : HasFDerivAt (fun p : ℝ × ℝ ↦ vBar * Real.exp p.2 * p.1)
        ((vBar * Real.exp mBar) • fst ℝ ℝ ℝ +
          (vBar * Real.exp mBar * uBar) • snd ℝ ℝ ℝ) (uBar, mBar) := by
      refine (hA.mul (hasFDerivAt_fst (𝕜 := ℝ) (p := (uBar, mBar)))).congr_fderiv ?_
      ext
      · simp [smul_eq_mul]
      · simp [smul_eq_mul]; ring
    exact ((hA.smul_const (fst ℝ ℝ ℝ)).fun_add (hB.smul_const (snd ℝ ℝ ℝ))).fderiv
  have hu1 : fderiv ℝ nonlinearWitnessState mBar mHat = uHat := by
    rw [(hasFDerivAt_nonlinearWitnessState mBar).fderiv]
    simp [uHat, mul_comm]
  have hadj : ∀ uTilde : ℝ,
      partialFDerivU nonlinearWitnessResidual (uBar, mBar) uTilde vBar =
        -partialFDerivU nonlinearWitnessObjective (uBar, mBar) uTilde :=
    (nonlinearWitness_adjoint_gradient_eq mBar mTilde).1
  have hExp1 : Real.exp mBar * Real.exp (-mBar) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hExp2 : Real.exp mBar * Real.exp (-2 * mBar) = Real.exp (-mBar) := by
    rw [← Real.exp_add]; congr 1; ring
  have hincAdj : ∀ uTilde : ℝ,
      partialFDerivU nonlinearWitnessResidual (uBar, mBar) uTilde vHat =
        -(secondPartialUU (fun p ↦ nonlinearWitnessResidual p vBar) (uBar, mBar) uHat uTilde +
          secondPartialUU nonlinearWitnessObjective (uBar, mBar) uHat uTilde +
          secondPartialUM (fun p ↦ nonlinearWitnessResidual p vBar) (uBar, mBar) mHat uTilde +
          secondPartialUM nonlinearWitnessObjective (uBar, mBar) mHat uTilde) := by
    intro uTilde
    simp only [partialFDerivU_apply, secondPartialUU_def, secondPartialUM_def,
      hR1_ev, hq2, hRv2, add_apply, smulRight_apply, smul_apply, coe_fst', coe_snd',
      smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, id_apply]
    dsimp only [uBar, vBar, uHat, vHat, nonlinearWitnessState]
    calc
      Real.exp mBar * uTilde * (4 * Real.exp (-2 * mBar) * mHat)
          = 4 * (Real.exp mBar * Real.exp (-2 * mBar)) * mHat * uTilde := by ring
      _ = 4 * Real.exp (-mBar) * mHat * uTilde := by rw [hExp2]
      _ = -(2 * (-Real.exp (-mBar) * mHat) * uTilde +
          (-2 * Real.exp (-2 * mBar)) * Real.exp mBar * mHat * uTilde) := by
            have h3 : (-2 * Real.exp (-2 * mBar)) * Real.exp mBar = -2 * Real.exp (-mBar) := by
              rw [mul_comm _ (Real.exp mBar), ← mul_assoc, mul_comm (Real.exp mBar) (-2),
                mul_assoc, hExp2]
            rw [h3]; ring
  rw [hessian_action_eq (uSol := nonlinearWitnessState) (uBar := uBar) (vBar := vBar)
    (uHat := uHat) (vHat := vHat) rfl hq hR hu
    (Eventually.of_forall nonlinearWitness_state_eq) hadj hu1.symm hincAdj mTilde]
  simp only [partialFDerivM_apply, secondPartialMU_def, secondPartialMM_def,
    hR1_ev, hq2, hRv2, add_apply, smulRight_apply, smul_apply, coe_fst', coe_snd',
    smul_eq_mul, mul_zero, add_zero, zero_add, id_apply]
  dsimp only [uBar, vBar, uHat, vHat, nonlinearWitnessState]
  have hExp3 : Real.exp mBar * Real.exp (-2 * mBar) * Real.exp (-mBar) = Real.exp (-2 * mBar) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc
    Real.exp mBar * Real.exp (-mBar) * mTilde * (4 * Real.exp (-2 * mBar) * mHat) +
        (-2 * Real.exp (-2 * mBar)) * Real.exp mBar * (-Real.exp (-mBar) * mHat) * mTilde +
        (-2 * Real.exp (-2 * mBar)) * Real.exp mBar * Real.exp (-mBar) * mHat * mTilde
      = 4 * (Real.exp mBar * Real.exp (-mBar)) * Real.exp (-2 * mBar) * mHat * mTilde +
        2 * (Real.exp mBar * Real.exp (-2 * mBar) * Real.exp (-mBar)) * mHat * mTilde -
        2 * (Real.exp mBar * Real.exp (-2 * mBar) * Real.exp (-mBar)) * mHat * mTilde := by ring
    _ = 4 * Real.exp (-2 * mBar) * mHat * mTilde := by rw [hExp1, hExp3]; ring

end NonlinearWitness

end Papers.arxiv_2011_09985
