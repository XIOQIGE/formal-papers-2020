module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoyi Chen, Jiawei Wang, Qing Xu,
   Jianqiang Wang, Keqiang Li, "Mixed platoon control of automated and human-driven vehicles at
   a signalized intersection: dynamical analysis and optimal control", arXiv:2010.16105,
   https://arxiv.org/abs/2010.16105. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2010_16105.PlatoonModel
public import Papers.arxiv_2010_16105.PlatoonStateSpace

import PaperLib.LinearAlgebra.KalmanObservability.RankSupport
import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.Inhomogeneous
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Controllability Analysis of the Linearized $1 + n$ Mixed Platoon

This module formalizes under standard Lean axioms the continuous-time controllability theory and
complete parameter classification of the linearized $1 + n$ mixed vehicle platoon:

1. **Continuous-time state-to-state controllability and Kalman bridge**: continuous-time steering
   controllability `IsContinuousTimeControllable` for $\dot{x}(t) = A x(t) + B u(t)$ with
   continuous control inputs $u$ on arbitrary finite horizons $t_f > 0$, together with its exact
   equivalence `isContinuousTimeControllable_iff_isControllable` with algebraic Kalman
   controllability `Matrix.IsControllable A B` via the continuous-time controllability Gramian and
   variation of constants.
2. **Popov–Belevitch–Hautus (PBH) spectral criteria**: complex left-eigenvector characterization of
   continuous-time uncontrollability
   (`not_isContinuousTimeControllable_iff_exists_left_eigenvector`) and full-row-rank
   characterization $\mathrm{rank}[\lambda I - A,\, B] = |\iota|$ across all
   $\lambda \in \mathbb{C}$ (`isContinuousTimeControllable_iff_forall_rank_fromCols`) and across all
   complex eigenvalues.
3. **Zero-headway-stiffness uncontrollability, invariant conservation law, and smooth car-following
   counterexample**: for every $n \ge 1$ and arbitrary $\alpha_2, \alpha_3 \in \mathbb{R}$, when
   $\alpha_1 = 0$ the pair `(platoonMatrixA n 0 α₂ α₃, platoonMatrixB n)` admits the explicit
   nonzero real left zero-eigenvector `zeroAlpha1LeftEigenvector` orthogonal to `platoonMatrixB n`,
   satisfies the exact trajectory conservation law `platoon_zeroAlpha1_invariant_eq_init` under
   arbitrary controls, and is uncontrollable even when $-\alpha_2 \alpha_3 + \alpha_3^2 \neq 0$, as
   realized by the smooth strictly headway-monotone car-following law `zeroStiffnessCF`.
4. **Sharp bidirectional controllability classification and OVM corollaries**: unconditional
   controllability at $n = 0$, the exact $n \ge 1$ equivalence
   `IsContinuousTimeControllable (platoonMatrixA n α₁ α₂ α₃) (platoonMatrixB n) ↔
   α₁ ≠ 0 ∧ α₁ - α₂ * α₃ + α₃ ^ 2 ≠ 0` (`isContinuousTimeControllable_platoon_iff`), its
   reduction to `α₁ - α₂ * α₃ + α₃ ^ 2 ≠ 0` in the positive headway-stiffness regime $\alpha_1 > 0$,
   and controllability corollaries for the Optimal Velocity Model (OVM), calibrated empirical OVM
   parameters, and stochastic sensitivity-gain OVM.

## Main declarations

- `Papers.arxiv_2010_16105.IsContinuousTimeControllable`,
  `Papers.arxiv_2010_16105.isContinuousTimeControllable_iff_isControllable`.
- `Papers.arxiv_2010_16105.not_isContinuousTimeControllable_iff_exists_left_eigenvector`,
  `Papers.arxiv_2010_16105.isContinuousTimeControllable_iff_forall_rank_fromCols`.
- `Papers.arxiv_2010_16105.zeroAlpha1LeftEigenvector`,
  `Papers.arxiv_2010_16105.not_isControllable_platoon_of_alpha1_eq_zero`,
  `Papers.arxiv_2010_16105.not_isContinuousTimeControllable_platoon_of_alpha1_eq_zero`,
  `Papers.arxiv_2010_16105.platoon_zeroAlpha1_invariant_eq_init`,
  `Papers.arxiv_2010_16105.zeroStiffnessCF`,
  `Papers.arxiv_2010_16105.not_isContinuousTimeControllable_zeroStiffnessCF`.
- `Papers.arxiv_2010_16105.resonantLeftEigenvector`,
  `Papers.arxiv_2010_16105.isContinuousTimeControllable_platoon_zero`,
  `Papers.arxiv_2010_16105.isControllable_platoon_iff`,
  `Papers.arxiv_2010_16105.isContinuousTimeControllable_platoon_iff`,
  `Papers.arxiv_2010_16105.isContinuousTimeControllable_platoon_iff_of_alpha1_pos`,
  `Papers.arxiv_2010_16105.isContinuousTimeControllable_ovmPlatoon_iff`,
  `Papers.arxiv_2010_16105.isContinuousTimeControllable_table2OVMPlatoon`,
  `Papers.arxiv_2010_16105.isContinuousTimeControllable_stochasticOVMPlatoon`.

## Source correspondence

- `elsarticle-template_revised_v2.tex` (`arXiv:2010.16105`):
  - Section 3.2:
    - Definition 2: `IsContinuousTimeControllable`,
      `isContinuousTimeControllable_iff_isControllable`
    - Lemma 2:
      `not_isContinuousTimeControllable_iff_exists_left_eigenvector`,
      `isContinuousTimeControllable_iff_forall_rank_fromCols`,
      `isContinuousTimeControllable_iff_forall_hasEigenvalue_rank_fromCols`
    - Theorem 2:
      `isControllable_platoon_iff`, `isContinuousTimeControllable_platoon_iff`,
      `isContinuousTimeControllable_platoon_iff_of_alpha1_pos`
  - Section 3.3 (, line 754) and Section 4.4:
    `isContinuousTimeControllable_ovmPlatoon_iff`,
    `isContinuousTimeControllable_table2OVMPlatoon`,
    `isContinuousTimeControllable_stochasticOVMPlatoon`

## Formalization Notes

In Section 3.2, Theorem 2 (, eq. `\eqref{equ:ControllabilityCondition}`)
states that the $1 + n$ mixed platoon is controllable when
$\alpha_1 - \alpha_2 \alpha_3 + \alpha_3^2 \neq 0$. Its proof eliminates the HDV velocity covector
entries $\rho_{i2}$ via $-\lambda \rho_{i1} + \alpha_1 \rho_{i2} = 0$
(`\eqref{equ2:1_n:EigenVector}`),
which implicitly requires $\alpha_1 \neq 0$ at $\lambda = 0$. When $\alpha_1 = 0$ and $n \ge 1$,
the pair `(platoonMatrixA n 0 α₂ α₃, platoonMatrixB n)` is uncontrollable for all
$\alpha_2, \alpha_3 \in \mathbb{R}$ (`not_isContinuousTimeControllable_platoon_of_alpha1_eq_zero`),
including when $-\alpha_2 \alpha_3 + \alpha_3^2 \neq 0$ (`zeroStiffnessCF`). For $n \ge 1$, the
sharp necessary and sufficient controllability condition is
$\alpha_1 \neq 0 \wedge \alpha_1 - \alpha_2 \alpha_3 + \alpha_3^2 \neq 0$
(`isContinuousTimeControllable_platoon_iff`), which simplifies to
$\alpha_1 - \alpha_2 \alpha_3 + \alpha_3^2 \neq 0$ whenever $\alpha_1 > 0$; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2010_16105

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Continuous-time state-to-state controllability and Kalman Gramian bridge -/

/-- Continuous-time state-to-state controllability of the linear time-invariant system
$\dot{x}(t) = A x(t) + B u(t)$: for every initial state $x_0$, every positive terminal time
$t_f > 0$, and every desired final state $x_f$, there exist a continuous control input $u$ and a
global differentiable state trajectory $x$ solving $\dot{x}(t) = A x(t) + B u(t)$ with $x(0) = x_0$
and $x(t_f) = x_f$. -/
def IsContinuousTimeControllable {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) : Prop :=
  ∀ (x₀ : ι → ℝ) (t_f : ℝ), 0 < t_f → ∀ (x_f : ι → ℝ),
    ∃ u : ℝ → κ → ℝ, Continuous u ∧
      ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧
        (∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) ∧
        x t_f = x_f

/-- Definitional unfolding of `IsContinuousTimeControllable`. -/
theorem isContinuousTimeControllable_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) :
    IsContinuousTimeControllable A B =
      (∀ (x₀ : ι → ℝ) (t_f : ℝ), 0 < t_f → ∀ (x_f : ι → ℝ),
        ∃ u : ℝ → κ → ℝ, Continuous u ∧
          ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧
            (∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) ∧
            x t_f = x_f) := by rfl

@[simp, grind =]
theorem isContinuousTimeControllable_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) :
    IsContinuousTimeControllable A B ↔
      ∀ (x₀ : ι → ℝ) (t_f : ℝ), 0 < t_f → ∀ (x_f : ι → ℝ),
        ∃ u : ℝ → κ → ℝ, Continuous u ∧
          ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧
            (∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) ∧
            x t_f = x_f := by rfl

private lemma exp_smul_sub_eq_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (t s : ℝ) :
    NormedSpace.exp ((t - s) • A) =
      NormedSpace.exp (t • A) * NormedSpace.exp ((-s) • A) := by
  rw [sub_eq_add_neg, add_smul]
  exact Matrix.exp_add_of_commute (t • A) ((-s) • A)
    (((Commute.refl A).smul_left t).smul_right (-s))

private lemma exp_neg_smul_mul_exp_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (t : ℝ) :
    NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) = 1 := by
  have h := Matrix.exp_add_of_commute ((-t) • A) (t • A)
    (((Commute.refl A).smul_left (-t)).smul_right t)
  rw [← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero] at h
  exact h.symm

private lemma exp_smul_mul_exp_neg_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
  simpa using exp_neg_smul_mul_exp_smul A (-t)

private lemma continuous_exp_neg_smul_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (w : ι → ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • M) *ᵥ w :=
  continuous_iff_continuousAt.mpr fun t ↦
    ((Matrix.hasDerivAt_exp_smul_mulVec M w (-t)).scomp t (hasDerivAt_neg t)).continuousAt

private lemma continuous_exp_neg_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • M) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hcol : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • M) *ᵥ Pi.single j (1 : ℝ) :=
    continuous_exp_neg_smul_mulVec M (Pi.single j 1)
  have heq : (fun s : ℝ ↦ NormedSpace.exp ((-s) • M) i j) =
      fun s : ℝ ↦ (NormedSpace.exp ((-s) • M) *ᵥ Pi.single j (1 : ℝ)) i := by
    ext s
    simp [Matrix.mulVec_single]
  rw [heq]
  exact (continuous_apply i).comp hcol

private lemma transpose_mulVec_exp_neg_smul_eq_zero {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Finite κ]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {v : ι → ℝ}
    (hv : ∀ k : ℕ, (Bᵀ * Aᵀ ^ k) *ᵥ v = 0) (s : ℝ) :
    Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ v) = 0 := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let evalV : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
    ({ toFun := fun M ↦ M *ᵥ v
       map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ v
       map_smul' := fun c M ↦ Matrix.smul_mulVec c M v } :
      Matrix ι ι ℝ →ₗ[ℝ] (ι → ℝ)).toContinuousLinearMap
  let L : Matrix ι ι ℝ →L[ℝ] (κ → ℝ) := Bᵀ.mulVecLin.toContinuousLinearMap.comp evalV
  have hsum : HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • ((-s) • Aᵀ) ^ k)
      (NormedSpace.exp ((-s) • Aᵀ)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) ((-s) • Aᵀ)).congr
      fun k ↦ NormedSpace.expSeries_apply_eq ((-s) • Aᵀ) k).hasSum
  have hmap : HasSum (fun _ : ℕ ↦ (0 : κ → ℝ)) (L (NormedSpace.exp ((-s) • Aᵀ))) := by
    refine (hsum.map L.toAddMonoidHom L.continuous).congr_fun fun k ↦ Eq.symm ?_
    change L ((Nat.factorial k : ℝ)⁻¹ • ((-s) • Aᵀ) ^ k) = 0
    rw [map_smul, smul_pow, map_smul]
    change (Nat.factorial k : ℝ)⁻¹ • ((-s) ^ k • (Bᵀ *ᵥ ((Aᵀ ^ k) *ᵥ v))) = 0
    rw [Matrix.mulVec_mulVec, hv k, smul_zero, smul_zero]
  exact (hasSum_zero.unique hmap).symm

/-- Exact equivalence between continuous-time state-to-state controllability
`IsContinuousTimeControllable A B` and algebraic Kalman controllability `Matrix.IsControllable A B`
for finite-dimensional real linear time-invariant systems. -/
theorem isContinuousTimeControllable_iff_isControllable {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) :
    IsContinuousTimeControllable A B ↔ Matrix.IsControllable A B := by
  rw [isContinuousTimeControllable_iff]
  refine ⟨fun hct ↦ ?_, fun hctrl x₀ t_f ht_f x_f ↦ ?_⟩
  · rw [Matrix.isControllable_iff_isObservable_transpose_field,
      Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    have hBexp : ∀ s : ℝ, Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ v) = 0 :=
      transpose_mulVec_exp_neg_smul_eq_zero hv
    obtain ⟨u, hu_cont, x, hx0, hx_deriv, hx1⟩ :=
      hct 0 1 zero_lt_one (NormedSpace.exp ((1 : ℝ) • A) *ᵥ v)
    have hx_cont : Continuous x :=
      continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
    let f : ℝ → ι → ℝ := fun s ↦ B *ᵥ u s
    have hf_cont : Continuous f := B.mulVecLin.toContinuousLinearMap.continuous.comp hu_cont
    have hvoc := Matrix.eq_linearVariationOfConstants_of_hasDerivAt zero_le_one
      hx_cont.continuousOn (hf_cont.intervalIntegrable 0 1)
      (fun t _ ↦ hx_deriv t) 1 ⟨zero_le_one, le_rfl⟩
    rw [hx0, hx1, Matrix.linearVariationOfConstants_def, Matrix.mulVec_zero, zero_add] at hvoc
    let g : ℝ → ι → ℝ := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ f s
    have hg_cont : Continuous g := by
      refine continuous_pi fun i ↦ ?_
      change Continuous fun s : ℝ ↦ ∑ j : ι, NormedSpace.exp ((-s) • A) i j * f s j
      have hexp := continuous_exp_neg_smul A
      fun_prop
    have hpull : (∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 - s) • A) *ᵥ f s) =
        NormedSpace.exp ((1 : ℝ) • A) *ᵥ ∫ s in (0 : ℝ)..1, g s := by
      have hcongr : (∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 - s) • A) *ᵥ f s) =
          ∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 : ℝ) • A) *ᵥ g s := by
        have hexp_mv : ∀ (s : ℝ) (y : ι → ℝ),
            NormedSpace.exp ((1 - s) • A) *ᵥ y =
              NormedSpace.exp ((1 : ℝ) • A) *ᵥ (NormedSpace.exp ((-s) • A) *ᵥ y) := by
          intro s y
          rw [exp_smul_sub_eq_mul, ← Matrix.mulVec_mulVec]
        exact intervalIntegral.integral_congr fun s _ ↦ hexp_mv s (f s)
      rw [hcongr]
      let E1 := (NormedSpace.exp ((1 : ℝ) • A)).mulVecLin.toContinuousLinearMap
      exact E1.intervalIntegral_comp_comm (hg_cont.intervalIntegrable 0 1)
    rw [hpull] at hvoc
    have hv_eq : v = ∫ s in (0 : ℝ)..1, g s := by
      have hmul := congrArg (NormedSpace.exp ((-1 : ℝ) • A) *ᵥ ·) hvoc
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, exp_neg_smul_mul_exp_smul A 1,
        Matrix.one_mulVec, Matrix.one_mulVec] at hmul
      exact hmul
    let dotV : (ι → ℝ) →L[ℝ] ℝ :=
      ({ toFun := fun y ↦ v ⬝ᵥ y
         map_add' := fun y₁ y₂ ↦ dotProduct_add v y₁ y₂
         map_smul' := fun c y ↦ by simp [dotProduct_smul] } :
        (ι → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
    have hdot : v ⬝ᵥ v = 0 := by
      calc
        v ⬝ᵥ v = dotV (∫ s in (0 : ℝ)..1, g s) := congrArg dotV hv_eq
        _ = ∫ s in (0 : ℝ)..1, dotV (g s) :=
          (dotV.intervalIntegral_comp_comm (hg_cont.intervalIntegrable 0 1)).symm
        _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          change v ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)) = 0
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.exp_transpose,
            Matrix.transpose_smul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            hBexp s, zero_dotProduct]
        _ = 0 := intervalIntegral.integral_zero
    exact dotProduct_self_eq_zero.mp hdot
  · let W : Matrix ι ι ℝ := Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 t_f
    have hW_unit : IsUnit W :=
      Matrix.isUnit_weightedControllabilityGramian_of_isControllable hctrl ht_f
        continuousOn_const (fun _ _ ↦ zero_le_one)
        ⟨t_f / 2, ⟨by linarith, by linarith⟩, zero_lt_one⟩
    have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW_unit
    let Δ : ι → ℝ := NormedSpace.exp ((-t_f) • A) *ᵥ x_f - x₀
    let w : ι → ℝ := W⁻¹ *ᵥ Δ
    let u : ℝ → κ → ℝ := fun s ↦ Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ w)
    have hu_cont : Continuous u :=
      Bᵀ.mulVecLin.toContinuousLinearMap.continuous.comp (continuous_exp_neg_smul_mulVec Aᵀ w)
    let f : ℝ → ι → ℝ := fun s ↦ B *ᵥ u s
    have hf_cont : Continuous f := B.mulVecLin.toContinuousLinearMap.continuous.comp hu_cont
    obtain ⟨x, hx0, hx_deriv⟩ :=
      (A.mulVecLin.toContinuousLinearMap.existsUnique_hasDerivAt_add hf_cont x₀ 0).exists
    refine ⟨u, hu_cont, x, hx0, hx_deriv, ?_⟩
    have hx_cont : Continuous x :=
      continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
    have hvoc := Matrix.eq_linearVariationOfConstants_of_hasDerivAt ht_f.le
      hx_cont.continuousOn (hf_cont.intervalIntegrable 0 t_f)
      (fun t _ ↦ hx_deriv t) t_f ⟨ht_f.le, le_rfl⟩
    rw [hx0, Matrix.linearVariationOfConstants_def, sub_zero] at hvoc
    let M : ℝ → Matrix ι ι ℝ :=
      fun s ↦ NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)
    have hM_eq : M = fun s ↦
        NormedSpace.exp ((-s) • A) * (B * Bᵀ) * NormedSpace.exp ((-s) • Aᵀ) := by
      funext s
      dsimp [M]
      rw [Matrix.mul_assoc (NormedSpace.exp ((-s) • A)) B Bᵀ]
    have hM_cont : Continuous M := by
      rw [hM_eq]
      exact ((continuous_exp_neg_smul A).mul continuous_const).mul (continuous_exp_neg_smul Aᵀ)
    let evalW : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
      ({ toFun := fun N ↦ N *ᵥ w
         map_add' := fun N₁ N₂ ↦ Matrix.add_mulVec N₁ N₂ w
         map_smul' := fun c N ↦ Matrix.smul_mulVec c N w } :
        Matrix ι ι ℝ →ₗ[ℝ] (ι → ℝ)).toContinuousLinearMap
    have hW_eq : ∫ s in (0 : ℝ)..t_f, M s = W := by
      dsimp [W]
      rw [Matrix.weightedControllabilityGramian_def]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [M]
    have hint_eq :
        (∫ s in (0 : ℝ)..t_f, NormedSpace.exp ((t_f - s) • A) *ᵥ f s) =
          NormedSpace.exp (t_f • A) *ᵥ (W *ᵥ w) := by
      have hpt : ∀ (s : ℝ) (y : ι → ℝ),
          NormedSpace.exp ((t_f - s) • A) *ᵥ
              (B *ᵥ (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ y))) =
            NormedSpace.exp (t_f • A) *ᵥ
              ((NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)) *ᵥ y) := by
        intro s y
        rw [exp_smul_sub_eq_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        congr 1
        simp only [Matrix.mul_assoc]
      have hstep1 :
          (∫ s in (0 : ℝ)..t_f, NormedSpace.exp ((t_f - s) • A) *ᵥ f s) =
            ∫ s in (0 : ℝ)..t_f, NormedSpace.exp (t_f • A) *ᵥ (evalW (M s)) :=
        intervalIntegral.integral_congr fun s _ ↦ hpt s w
      have hMw_int : IntervalIntegrable (fun s ↦ evalW (M s)) volume 0 t_f :=
        (evalW.continuous.comp hM_cont).intervalIntegrable 0 t_f
      let Et := (NormedSpace.exp (t_f • A)).mulVecLin.toContinuousLinearMap
      have hcomm1 :
          (∫ s in (0 : ℝ)..t_f, NormedSpace.exp (t_f • A) *ᵥ (evalW (M s))) =
            NormedSpace.exp (t_f • A) *ᵥ ∫ s in (0 : ℝ)..t_f, evalW (M s) :=
        Et.intervalIntegral_comp_comm hMw_int
      have hcomm2 :
          (∫ s in (0 : ℝ)..t_f, evalW (M s)) = evalW (∫ s in (0 : ℝ)..t_f, M s) :=
        evalW.intervalIntegral_comp_comm (hM_cont.intervalIntegrable 0 t_f)
      rw [hstep1, hcomm1, hcomm2, hW_eq]
      rfl
    have hWw : W *ᵥ w = Δ := by
      dsimp [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hW_det, Matrix.one_mulVec]
    rw [hint_eq, hWw] at hvoc
    dsimp [Δ] at hvoc
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, exp_smul_mul_exp_neg_smul,
      Matrix.one_mulVec, add_sub_cancel] at hvoc
    exact hvoc

/-! ### 2. Popov–Belevitch–Hautus (PBH) spectral criteria -/

/-- Complex Popov–Belevitch–Hautus (PBH) left-eigenvector characterization of continuous-time
uncontrollability: `(A, B)` is uncontrollable if and only if there exist $\lambda \in \mathbb{C}$
and a nonzero covector $\rho : \iota \to \mathbb{C}$ satisfying
$\rho^{\top} A = \lambda \rho^{\top}$ and $\rho^{\top} B = 0$. -/
theorem not_isContinuousTimeControllable_iff_exists_left_eigenvector {ι κ : Type*}
    [Fintype ι] [Fintype κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) :
    ¬ IsContinuousTimeControllable A B ↔
      ∃ (lam : ℂ) (ρ : ι → ℂ),
        ρ ≠ 0 ∧ ρ ᵥ* A.map (algebraMap ℝ ℂ) = lam • ρ ∧ ρ ᵥ* B.map (algebraMap ℝ ℂ) = 0 := by
  classical
  rw [isContinuousTimeControllable_iff_isControllable, Matrix.isControllable_real_iff_pbh]
  push Not
  refine ⟨fun ⟨lam, ρ, hρ, hA, hB⟩ ↦ ⟨lam, ρ, hρ, ?_, ?_⟩,
    fun ⟨lam, ρ, hρ, hA, hB⟩ ↦ ⟨lam, ρ, hρ, ?_, ?_⟩⟩
  · rwa [Matrix.transpose_map, Matrix.mulVec_transpose] at hA
  · rwa [Matrix.transpose_map, Matrix.mulVec_transpose] at hB
  · rwa [Matrix.transpose_map, Matrix.mulVec_transpose]
  · rwa [Matrix.transpose_map, Matrix.mulVec_transpose]

/-- Popov–Belevitch–Hautus (PBH) full-row-rank criterion for continuous-time controllability:
`(A, B)` is controllable if and only if for every $\lambda \in \mathbb{C}$, the augmented matrix
$[\lambda I - A,\, B]$ has full row rank $\mathrm{rank}[\lambda I - A,\, B] = |\iota|$. -/
theorem isContinuousTimeControllable_iff_forall_rank_fromCols {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) :
    IsContinuousTimeControllable A B ↔
      ∀ lam : ℂ,
        Matrix.rank
          (Matrix.fromCols (lam • (1 : Matrix ι ι ℂ) - A.map (algebraMap ℝ ℂ))
            (B.map (algebraMap ℝ ℂ))) = Fintype.card ι := by
  have hpoint : ∀ lam : ℂ,
      Matrix.rank
          (Matrix.fromCols (lam • (1 : Matrix ι ι ℂ) - A.map (algebraMap ℝ ℂ))
            (B.map (algebraMap ℝ ℂ))) = Fintype.card ι ↔
        ∀ ρ : ι → ℂ,
          ρ ᵥ* A.map (algebraMap ℝ ℂ) = lam • ρ → ρ ᵥ* B.map (algebraMap ℝ ℂ) = 0 → ρ = 0 := by
    intro lam
    have hdim := Matrix.rank_add_finrank_ker_vecMulLinear
      (Matrix.fromCols (lam • (1 : Matrix ι ι ℂ) - A.map (algebraMap ℝ ℂ))
        (B.map (algebraMap ℝ ℂ)))
    have hrank_iff :
        Matrix.rank
            (Matrix.fromCols (lam • (1 : Matrix ι ι ℂ) - A.map (algebraMap ℝ ℂ))
              (B.map (algebraMap ℝ ℂ))) = Fintype.card ι ↔
          Module.finrank ℂ
            (LinearMap.ker
              (Matrix.fromCols (lam • (1 : Matrix ι ι ℂ) - A.map (algebraMap ℝ ℂ))
                (B.map (algebraMap ℝ ℂ))).vecMulLinear) = 0 :=
      ⟨by omega, by omega⟩
    rw [hrank_iff, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    refine ⟨fun hker ρ hA hB ↦ hker ρ ?_, fun htriv ρ hρM ↦ ?_⟩
    · rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.vecMul_fromCols,
        Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, hA, sub_self, hB]
      ext (i | j) <;> rfl
    · rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.vecMul_fromCols] at hρM
      have hA_sub : ρ ᵥ* (lam • (1 : Matrix ι ι ℂ) - A.map (algebraMap ℝ ℂ)) = 0 := by
        ext i
        simpa using congrFun hρM (Sum.inl i)
      have hB : ρ ᵥ* B.map (algebraMap ℝ ℂ) = 0 := by
        ext j
        simpa using congrFun hρM (Sum.inr j)
      rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, sub_eq_zero] at hA_sub
      exact htriv ρ hA_sub.symm hB
  constructor
  · intro hct lam
    rw [hpoint]
    intro ρ hA hB
    by_contra hρ
    exact (not_isContinuousTimeControllable_iff_exists_left_eigenvector A B).mpr
      ⟨lam, ρ, hρ, hA, hB⟩ hct
  · intro hall
    by_contra hnot
    obtain ⟨lam, ρ, hρ, hA, hB⟩ :=
      (not_isContinuousTimeControllable_iff_exists_left_eigenvector A B).mp hnot
    exact hρ ((hpoint lam).mp (hall lam) ρ hA hB)

/-- Eigenvalue-restricted Popov–Belevitch–Hautus (PBH) rank criterion: `(A, B)` is continuous-time
controllable if and only if $\mathrm{rank}[\lambda I - A,\, B] = |\iota|$ holds for every complex
eigenvalue $\lambda$ of $A$. -/
theorem isContinuousTimeControllable_iff_forall_hasEigenvalue_rank_fromCols {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) :
    IsContinuousTimeControllable A B ↔
      ∀ lam : ℂ,
        Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) lam →
          Matrix.rank
            (Matrix.fromCols (lam • (1 : Matrix ι ι ℂ) - A.map (algebraMap ℝ ℂ))
              (B.map (algebraMap ℝ ℂ))) = Fintype.card ι := by
  rw [isContinuousTimeControllable_iff_forall_rank_fromCols]
  refine ⟨fun hall lam _ ↦ hall lam, fun heig lam ↦ ?_⟩
  by_cases h : Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) lam
  · exact heig lam h
  · let L : Matrix ι ι ℂ := lam • (1 : Matrix ι ι ℂ) - A.map (algebraMap ℝ ℂ)
    have hker : ∀ v : ι → ℂ, L *ᵥ v = 0 → v = 0 := by
      intro v hv
      by_contra hv_ne
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
      refine h (Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩)
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      exact hv.symm
    have hsurj : Function.Surjective L.mulVec := by
      have hinj : Function.Injective L.mulVecLin :=
        (LinearMap.ker_eq_bot).mp ((Submodule.eq_bot_iff _).mpr hker)
      exact LinearMap.injective_iff_surjective.mp hinj
    have hLrank : L.rank = Fintype.card ι :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj
    refine le_antisymm (Matrix.rank_le_card_height _) ?_
    have hrange : LinearMap.range L.mulVecLin ≤
        LinearMap.range (Matrix.fromCols L (B.map (algebraMap ℝ ℂ))).mulVecLin := by
      rintro _ ⟨v, rfl⟩
      refine ⟨Sum.elim v 0, ?_⟩
      simp
    calc
      Fintype.card ι = L.rank := hLrank.symm
      _ ≤ (Matrix.fromCols L (B.map (algebraMap ℝ ℂ))).rank := Submodule.finrank_mono hrange

private lemma not_isControllable_of_real_left_eigenvector {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {lam : ℝ} {ρ : ι → ℝ}
    (hρ : ρ ≠ 0) (hA : Aᵀ *ᵥ ρ = lam • ρ) (hB : Bᵀ *ᵥ ρ = 0) :
    ¬ Matrix.IsControllable A B := by
  rw [Matrix.isControllable_real_iff_pbh]
  push Not
  let ρℂ : ι → ℂ := fun i ↦ (ρ i : ℂ)
  have hρℂ : ρℂ ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hρ
    intro h0
    exact hi (Complex.ofReal_eq_zero.mp (congrFun h0 i))
  refine ⟨(lam : ℂ), ρℂ, hρℂ, ?_, ?_⟩
  · ext i
    have hi := congrArg (algebraMap ℝ ℂ) (congrFun hA i)
    simpa [ρℂ, Matrix.mulVec, dotProduct] using hi
  · ext j
    have hj := congrArg (algebraMap ℝ ℂ) (congrFun hB j)
    simpa [ρℂ, Matrix.mulVec, dotProduct] using hj

/-! ### 3. Zero-headway-stiffness uncontrollability, conservation law, and CF counterexample -/

/-- Explicit real left zero-eigenvector
$\rho = [\alpha_2 - \alpha_3,\, 0,\, -\alpha_2,\, 1,\, 0, \ldots, 0]^{\top}$ of
`platoonMatrixA n 0 α₂ α₃` orthogonal to `platoonMatrixB n` for every $n \ge 1$. -/
def zeroAlpha1LeftEigenvector (n : ℕ) (α₂ α₃ : ℝ) (k : Fin (2 * n + 2)) : ℝ :=
  if k.val = 0 then α₂ - α₃
  else if k.val = 2 then -α₂
  else if k.val = 3 then 1
  else 0

/-- Definitional unfolding of `zeroAlpha1LeftEigenvector`. -/
theorem zeroAlpha1LeftEigenvector_def (n : ℕ) (α₂ α₃ : ℝ) (k : Fin (2 * n + 2)) :
    zeroAlpha1LeftEigenvector n α₂ α₃ k =
      if k.val = 0 then α₂ - α₃
      else if k.val = 2 then -α₂
      else if k.val = 3 then 1
      else 0 := by rfl

@[simp, grind =]
theorem zeroAlpha1LeftEigenvector_zero (n : ℕ) (α₂ α₃ : ℝ) :
    zeroAlpha1LeftEigenvector n α₂ α₃ 0 = α₂ - α₃ := by rfl

@[simp, grind =]
theorem zeroAlpha1LeftEigenvector_one (n : ℕ) (α₂ α₃ : ℝ) :
    zeroAlpha1LeftEigenvector n α₂ α₃ 1 = 0 := by
  simp [zeroAlpha1LeftEigenvector_def]

@[simp, grind =]
theorem zeroAlpha1LeftEigenvector_two {n : ℕ} (α₂ α₃ : ℝ) {h : 2 < 2 * n + 2} :
    zeroAlpha1LeftEigenvector n α₂ α₃ ⟨2, h⟩ = -α₂ := by
  simp [zeroAlpha1LeftEigenvector_def]

@[simp, grind =]
theorem zeroAlpha1LeftEigenvector_three {n : ℕ} (α₂ α₃ : ℝ) {h : 3 < 2 * n + 2} :
    zeroAlpha1LeftEigenvector n α₂ α₃ ⟨3, h⟩ = 1 := by
  simp [zeroAlpha1LeftEigenvector_def]

theorem zeroAlpha1LeftEigenvector_of_four_le {n : ℕ} (α₂ α₃ : ℝ) (k : Fin (2 * n + 2))
    (hk : 4 ≤ k.val) :
    zeroAlpha1LeftEigenvector n α₂ α₃ k = 0 := by
  rw [zeroAlpha1LeftEigenvector_def]
  split_ifs <;> first | rfl | omega

/-- For $n \ge 1$, `zeroAlpha1LeftEigenvector n α₂ α₃` is nonzero since its coordinate at index `3`
equals `1`. -/
theorem zeroAlpha1LeftEigenvector_ne_zero {n : ℕ} (hn : 1 ≤ n) (α₂ α₃ : ℝ) :
    zeroAlpha1LeftEigenvector n α₂ α₃ ≠ 0 := by
  intro h0
  have h3 := congrFun h0 ⟨3, by omega⟩
  simp at h3

/-- For $n \ge 1$ and arbitrary $\alpha_2, \alpha_3 \in \mathbb{R}$,
`zeroAlpha1LeftEigenvector n α₂ α₃` lies in the left kernel of `platoonMatrixA n 0 α₂ α₃`. -/
theorem vecMul_zeroAlpha1LeftEigenvector_platoonMatrixA {n : ℕ} (hn : 1 ≤ n) (α₂ α₃ : ℝ) :
    zeroAlpha1LeftEigenvector n α₂ α₃ ᵥ* platoonMatrixA n 0 α₂ α₃ = 0 := by
  rw [vecMul_platoonMatrixA, platoonVec_eq_zero_iff]
  refine ⟨platoonMatrixA_transpose_mulVec_zero 0 α₂ α₃ _, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [platoonMatrixA_transpose_mulVec_one_of_pos (by omega : 0 < n),
      zeroAlpha1LeftEigenvector_zero, zeroAlpha1LeftEigenvector_two,
      zeroAlpha1LeftEigenvector_three]
    ring
  · rw [platoonMatrixA_transpose_mulVec_even, zero_mul]
  · by_cases hi0 : i.val = 0
    · by_cases hlast : i.val + 1 = n
      · rw [platoonMatrixA_transpose_mulVec_odd_of_eq 0 α₂ α₃ _ i hlast]
        have h2 : (⟨2 * i.val + 2, by omega⟩ : Fin (2 * n + 2)) = ⟨2, by omega⟩ := by
          ext; dsimp; omega
        have h3 : (⟨2 * i.val + 3, by omega⟩ : Fin (2 * n + 2)) = ⟨3, by omega⟩ := by
          ext; dsimp; omega
        rw [h2, h3, zeroAlpha1LeftEigenvector_two, zeroAlpha1LeftEigenvector_three]
        ring
      · rw [platoonMatrixA_transpose_mulVec_odd_of_lt 0 α₂ α₃ _ i (by omega)]
        have h2 : (⟨2 * i.val + 2, by omega⟩ : Fin (2 * n + 2)) = ⟨2, by omega⟩ := by
          ext; dsimp; omega
        have h3 : (⟨2 * i.val + 3, by omega⟩ : Fin (2 * n + 2)) = ⟨3, by omega⟩ := by
          ext; dsimp; omega
        rw [h2, h3, zeroAlpha1LeftEigenvector_two, zeroAlpha1LeftEigenvector_three,
          zeroAlpha1LeftEigenvector_of_four_le α₂ α₃ ⟨2 * i.val + 4, by omega⟩ (by dsimp; omega),
          zeroAlpha1LeftEigenvector_of_four_le α₂ α₃ ⟨2 * i.val + 5, by omega⟩ (by dsimp; omega)]
        ring
    · by_cases hlast : i.val + 1 = n
      · rw [platoonMatrixA_transpose_mulVec_odd_of_eq 0 α₂ α₃ _ i hlast,
          zeroAlpha1LeftEigenvector_of_four_le α₂ α₃ ⟨2 * i.val + 2, by omega⟩ (by dsimp; omega),
          zeroAlpha1LeftEigenvector_of_four_le α₂ α₃ ⟨2 * i.val + 3, by omega⟩ (by dsimp; omega)]
        ring
      · rw [platoonMatrixA_transpose_mulVec_odd_of_lt 0 α₂ α₃ _ i (by omega),
          zeroAlpha1LeftEigenvector_of_four_le α₂ α₃ ⟨2 * i.val + 2, by omega⟩ (by dsimp; omega),
          zeroAlpha1LeftEigenvector_of_four_le α₂ α₃ ⟨2 * i.val + 3, by omega⟩ (by dsimp; omega),
          zeroAlpha1LeftEigenvector_of_four_le α₂ α₃ ⟨2 * i.val + 4, by omega⟩ (by dsimp; omega),
          zeroAlpha1LeftEigenvector_of_four_le α₂ α₃ ⟨2 * i.val + 5, by omega⟩ (by dsimp; omega)]
        ring

/-- `zeroAlpha1LeftEigenvector n α₂ α₃` lies in the left kernel of `platoonMatrixB n`. -/
theorem vecMul_zeroAlpha1LeftEigenvector_platoonMatrixB (n : ℕ) (α₂ α₃ : ℝ) :
    zeroAlpha1LeftEigenvector n α₂ α₃ ᵥ* platoonMatrixB n = 0 := by
  rw [vecMul_platoonMatrixB, platoonMatrixB_transpose_mulVec_eq_zero_iff,
    zeroAlpha1LeftEigenvector_one]

/-- When $\alpha_1 = 0$, the linearized $1 + n$ mixed platoon is Kalman-uncontrollable for every
$n \ge 1$ and every $\alpha_2, \alpha_3 \in \mathbb{R}$. -/
theorem not_isControllable_platoon_of_alpha1_eq_zero {n : ℕ} (hn : 1 ≤ n) (α₂ α₃ : ℝ) :
    ¬ Matrix.IsControllable (platoonMatrixA n 0 α₂ α₃) (platoonMatrixB n) := by
  refine not_isControllable_of_real_left_eigenvector (lam := 0)
    (zeroAlpha1LeftEigenvector_ne_zero hn α₂ α₃) ?_ ?_
  · rw [← vecMul_platoonMatrixA, vecMul_zeroAlpha1LeftEigenvector_platoonMatrixA hn, zero_smul]
  · rw [← vecMul_platoonMatrixB, vecMul_zeroAlpha1LeftEigenvector_platoonMatrixB]

/-- When $\alpha_1 = 0$, the linearized $1 + n$ mixed platoon is continuous-time uncontrollable for
every $n \ge 1$ and every $\alpha_2, \alpha_3 \in \mathbb{R}$. -/
theorem not_isContinuousTimeControllable_platoon_of_alpha1_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (α₂ α₃ : ℝ) :
    ¬ IsContinuousTimeControllable (platoonMatrixA n 0 α₂ α₃) (platoonMatrixB n) := by
  rw [isContinuousTimeControllable_iff_isControllable]
  exact not_isControllable_platoon_of_alpha1_eq_zero hn α₂ α₃

/-- Exact trajectory conservation law when $\alpha_1 = 0$ and $n \ge 1$: along any global solution
$X$ of $\dot{X}(t) = A X(t) + B u(t)$ under any control input $u$ (without regularity assumptions
on $u$), the quantity $(\alpha_2 - \alpha_3) X_0(t) - \alpha_2 X_2(t) + X_3(t)$ has zero time
derivative everywhere. -/
theorem hasDerivAt_platoon_zeroAlpha1_invariant {n : ℕ} (hn : 1 ≤ n) {α₂ α₃ : ℝ}
    {u : ℝ → Fin 1 → ℝ} {X : ℝ → Fin (2 * n + 2) → ℝ} {t : ℝ}
    (hX : HasDerivAt X (platoonMatrixA n 0 α₂ α₃ *ᵥ X t + platoonMatrixB n *ᵥ u t) t) :
    HasDerivAt
      (fun s ↦ (α₂ - α₃) * X s 0 - α₂ * X s ⟨2, by omega⟩ + X s ⟨3, by omega⟩) 0 t := by
  have hpi := hasDerivAt_pi.mp hX
  let i₀ : Fin n := ⟨0, by omega⟩
  have h1_idx : (⟨2 * i₀.val + 1, by omega⟩ : Fin (2 * n + 2)) = 1 :=
    Fin.ext (Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_left 2 (2 * n)))).symm
  have hd0 : HasDerivAt (fun s ↦ X s 0) (X t 1) t := by
    simpa [Pi.add_apply] using hpi 0
  have hd2 : HasDerivAt (fun s ↦ X s ⟨2, by omega⟩) (X t 1 - X t ⟨3, by omega⟩) t := by
    have h := hpi ⟨2 * i₀.val + 2, by omega⟩
    simp only [Pi.add_apply, platoonMatrixA_mulVec_even, platoonMatrixB_mulVec_even,
      add_zero, h1_idx] at h
    exact h
  have hd3 : HasDerivAt (fun s ↦ X s ⟨3, by omega⟩)
      (-α₂ * X t ⟨3, by omega⟩ + α₃ * X t 1) t := by
    have h := hpi ⟨2 * i₀.val + 3, by omega⟩
    simp only [Pi.add_apply, platoonMatrixA_mulVec_odd, platoonMatrixB_mulVec_odd,
      zero_mul, zero_sub, add_zero, h1_idx, ← neg_mul] at h
    exact h
  convert ((hd0.const_mul (α₂ - α₃)).sub (hd2.const_mul α₂)).add hd3 using 1
  ring

/-- Global constancy of the zero-headway-stiffness obstruction functional: when $\alpha_1 = 0$ and
$n \ge 1$, no control input $u$ can alter
$(\alpha_2 - \alpha_3) X_0(t) - \alpha_2 X_2(t) + X_3(t)$ from its initial value at $t = 0$. -/
theorem platoon_zeroAlpha1_invariant_eq_init {n : ℕ} (hn : 1 ≤ n) {α₂ α₃ : ℝ}
    {u : ℝ → Fin 1 → ℝ} {X : ℝ → Fin (2 * n + 2) → ℝ}
    (hX : ∀ t : ℝ, HasDerivAt X (platoonMatrixA n 0 α₂ α₃ *ᵥ X t + platoonMatrixB n *ᵥ u t) t)
    (t : ℝ) :
    (α₂ - α₃) * X t 0 - α₂ * X t ⟨2, by omega⟩ + X t ⟨3, by omega⟩ =
      (α₂ - α₃) * X 0 0 - α₂ * X 0 ⟨2, by omega⟩ + X 0 ⟨3, by omega⟩ := by
  let φ : ℝ → ℝ := fun s ↦ (α₂ - α₃) * X s 0 - α₂ * X s ⟨2, by omega⟩ + X s ⟨3, by omega⟩
  have hφ : ∀ s : ℝ, HasDerivAt φ 0 s := fun s ↦ hasDerivAt_platoon_zeroAlpha1_invariant hn (hX s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hφ s).differentiableAt) (fun s ↦ (hφ s).deriv) t 0

/-- Smooth cubic-headway nonlinear car-following acceleration law
$F(d, \dot{d}, v) = (d - d^*)^3 + 2 \dot{d} - (v - v^*)$ with uniform-flow equilibrium at
$(d^*, v^*)$, strict monotonicity in headway $d$ and relative velocity $\dot{d}$, strict
antitonicity in ego velocity $v$, vanishing linearized headway stiffness $\alpha_1 = 0$, and
$\alpha_1 - \alpha_2 \alpha_3 + \alpha_3^2 = -2 \neq 0$. -/
def zeroStiffnessCF (d_star v_star d dd v : ℝ) : ℝ :=
  (d - d_star) ^ 3 + 2 * dd - (v - v_star)

/-- Definitional unfolding of `zeroStiffnessCF`. -/
theorem zeroStiffnessCF_def (d_star v_star : ℝ) :
    zeroStiffnessCF d_star v_star = fun d dd v ↦ (d - d_star) ^ 3 + 2 * dd - (v - v_star) := by
  rfl

@[simp, grind =]
theorem zeroStiffnessCF_apply (d_star v_star d dd v : ℝ) :
    zeroStiffnessCF d_star v_star d dd v = (d - d_star) ^ 3 + 2 * dd - (v - v_star) := by rfl

/-- Smoothness ($C^\infty$) of `zeroStiffnessCF` jointly in $(d, \dot{d}, v)$. -/
theorem contDiff_zeroStiffnessCF (d_star v_star : ℝ) :
    ContDiff ℝ ⊤
      (fun p : ℝ × ℝ × ℝ ↦ zeroStiffnessCF d_star v_star p.1 p.2.1 p.2.2) := by
  simp only [zeroStiffnessCF_apply]
  fun_prop

/-- Strict headway monotonicity of `zeroStiffnessCF` for fixed $(\dot{d}, v)$. -/
theorem strictMono_headway_zeroStiffnessCF (d_star v_star dd v : ℝ) :
    StrictMono (fun d ↦ zeroStiffnessCF d_star v_star d dd v) := by
  intro d₁ d₂ hd
  simp only [zeroStiffnessCF_apply]
  have hpow : (d₁ - d_star) ^ 3 < (d₂ - d_star) ^ 3 :=
    (Odd.strictMono_pow (by decide : Odd 3)) (by linarith)
  linarith

/-- Uniform-flow car-following equilibrium $F(d^*, 0, v^*) = 0$ for `zeroStiffnessCF`. -/
theorem isCarFollowingEquilibrium_zeroStiffnessCF (d_star v_star : ℝ) :
    IsCarFollowingEquilibrium (zeroStiffnessCF d_star v_star) d_star v_star := by
  rw [isCarFollowingEquilibrium_iff, zeroStiffnessCF_apply]
  norm_num

@[simp, grind =]
theorem cfAlpha1_zeroStiffnessCF (d_star v_star : ℝ) :
    cfAlpha1 (zeroStiffnessCF d_star v_star) d_star v_star = 0 := by
  rw [cfAlpha1_def]
  have heq : (fun d : ℝ ↦ zeroStiffnessCF d_star v_star d 0 v_star) =
      fun d : ℝ ↦ (d - d_star) ^ 3 := by
    ext d
    simp [zeroStiffnessCF_apply]
  rw [heq]
  have hd : HasDerivAt (fun d : ℝ ↦ (d - d_star) ^ 3)
      ((3 : ℕ) * (d_star - d_star) ^ (3 - 1) * 1) d_star :=
    ((hasDerivAt_id d_star).sub_const d_star).pow 3
  rw [hd.deriv]
  simp

@[simp, grind =]
theorem cfAlpha3_zeroStiffnessCF (d_star v_star : ℝ) :
    cfAlpha3 (zeroStiffnessCF d_star v_star) d_star v_star = 2 := by
  rw [cfAlpha3_def]
  have heq : (fun dd : ℝ ↦ zeroStiffnessCF d_star v_star d_star dd v_star) =
      fun dd : ℝ ↦ 2 * dd := by
    ext dd
    simp [zeroStiffnessCF_apply]
  have hd : HasDerivAt (fun dd : ℝ ↦ 2 * dd) (2 * 1) 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_mul 2
  rw [heq, hd.deriv]
  norm_num

@[simp, grind =]
theorem cfAlpha2_zeroStiffnessCF (d_star v_star : ℝ) :
    cfAlpha2 (zeroStiffnessCF d_star v_star) d_star v_star = 3 := by
  rw [cfAlpha2_def, ← cfAlpha3_def, cfAlpha3_zeroStiffnessCF]
  have heq : (fun v : ℝ ↦ zeroStiffnessCF d_star v_star d_star 0 v) =
      fun v : ℝ ↦ v_star - v := by
    ext v
    simp [zeroStiffnessCF_apply]
  have hv : deriv (fun v : ℝ ↦ zeroStiffnessCF d_star v_star d_star 0 v) v_star = -1 := by
    have hd : HasDerivAt (fun v : ℝ ↦ v_star - v) (0 - 1) v_star :=
      (hasDerivAt_const v_star v_star).sub (hasDerivAt_id' v_star)
    rw [heq, hd.deriv]
    norm_num
  rw [hv]
  norm_num

/-- For `zeroStiffnessCF`, the polynomial expression
$\alpha_1 - \alpha_2 \alpha_3 + \alpha_3^2$ evaluates to $-2 \neq 0$. -/
theorem alpha_discriminant_zeroStiffnessCF (d_star v_star : ℝ) :
    cfAlpha1 (zeroStiffnessCF d_star v_star) d_star v_star -
        cfAlpha2 (zeroStiffnessCF d_star v_star) d_star v_star *
          cfAlpha3 (zeroStiffnessCF d_star v_star) d_star v_star +
        cfAlpha3 (zeroStiffnessCF d_star v_star) d_star v_star ^ 2 = -2 := by
  simp
  norm_num

/-- Nonlinear car-following counterexample: for every $n \ge 1$ and every equilibrium pair
$(d^*, v^*)$, `zeroStiffnessCF d_star v_star` is $C^\infty$, strictly headway-monotone, in
car-following equilibrium at $(d^*, v^*)$, and satisfies
$\alpha_1 - \alpha_2 \alpha_3 + \alpha_3^2 = -2 \neq 0$, yet its linearized $1 + n$ mixed platoon
is uncontrollable. -/
theorem not_isContinuousTimeControllable_zeroStiffnessCF {n : ℕ} (hn : 1 ≤ n)
    (d_star v_star : ℝ) :
    IsCarFollowingEquilibrium (zeroStiffnessCF d_star v_star) d_star v_star ∧
      cfAlpha1 (zeroStiffnessCF d_star v_star) d_star v_star -
          cfAlpha2 (zeroStiffnessCF d_star v_star) d_star v_star *
            cfAlpha3 (zeroStiffnessCF d_star v_star) d_star v_star +
          cfAlpha3 (zeroStiffnessCF d_star v_star) d_star v_star ^ 2 ≠ 0 ∧
      ¬ IsContinuousTimeControllable
          (platoonMatrixA n
            (cfAlpha1 (zeroStiffnessCF d_star v_star) d_star v_star)
            (cfAlpha2 (zeroStiffnessCF d_star v_star) d_star v_star)
            (cfAlpha3 (zeroStiffnessCF d_star v_star) d_star v_star))
          (platoonMatrixB n) := by
  refine ⟨isCarFollowingEquilibrium_zeroStiffnessCF d_star v_star, ?_, ?_⟩
  · rw [alpha_discriminant_zeroStiffnessCF]
    norm_num
  · simp only [cfAlpha1_zeroStiffnessCF, cfAlpha2_zeroStiffnessCF, cfAlpha3_zeroStiffnessCF]
    exact not_isContinuousTimeControllable_platoon_of_alpha1_eq_zero hn 3 2

/-! ### 4. Sharp bidirectional controllability classification for the $1 + n$ mixed platoon -/

/-- At platoon size $n = 0$ (leading CAV double integrator alone),
`(platoonMatrixA 0 α₁ α₂ α₃, platoonMatrixB 0)` is Kalman-controllable for all
$\alpha_1, \alpha_2, \alpha_3 \in \mathbb{R}$. -/
theorem isControllable_platoon_zero (α₁ α₂ α₃ : ℝ) :
    Matrix.IsControllable (platoonMatrixA 0 α₁ α₂ α₃) (platoonMatrixB 0) := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro lam ρ hρ hA hB
  apply hρ
  have hρ1 : ρ 1 = 0 := (platoonMatrixB_transpose_map_complex_mulVec_eq_zero_iff ρ).mp hB
  have hρ0 : ρ 0 = 0 := by
    have h1 := congrFun hA 1
    rw [platoonMatrixA_zero_transpose_map_complex_mulVec_one, Pi.smul_apply, smul_eq_mul,
      hρ1, mul_zero] at h1
    exact h1
  exact platoonVec_eq_zero_iff.mpr ⟨hρ0, hρ1, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- At platoon size $n = 0$, the leading-CAV system is continuous-time controllable for all
$\alpha_1, \alpha_2, \alpha_3 \in \mathbb{R}$. -/
theorem isContinuousTimeControllable_platoon_zero (α₁ α₂ α₃ : ℝ) :
    IsContinuousTimeControllable (platoonMatrixA 0 α₁ α₂ α₃) (platoonMatrixB 0) :=
  (isContinuousTimeControllable_iff_isControllable _ _).mpr (isControllable_platoon_zero α₁ α₂ α₃)

/-- Explicit real PBH left eigenvector
$\rho = [0,\, 0,\, 1,\, -1/\alpha_3,\, 0, \ldots, 0]^{\top}$ at eigenvalue
$\lambda = -\alpha_1 / \alpha_3$ when $\alpha_1 \neq 0$ and
$\alpha_1 - \alpha_2 \alpha_3 + \alpha_3^2 = 0$. -/
noncomputable def resonantLeftEigenvector (n : ℕ) (α₃ : ℝ) (k : Fin (2 * n + 2)) : ℝ :=
  if k.val = 2 then 1
  else if k.val = 3 then -1 / α₃
  else 0

/-- Definitional unfolding of `resonantLeftEigenvector`. -/
theorem resonantLeftEigenvector_def (n : ℕ) (α₃ : ℝ) (k : Fin (2 * n + 2)) :
    resonantLeftEigenvector n α₃ k =
      if k.val = 2 then 1
      else if k.val = 3 then -1 / α₃
      else 0 := by rfl

@[simp, grind =]
theorem resonantLeftEigenvector_zero (n : ℕ) (α₃ : ℝ) :
    resonantLeftEigenvector n α₃ 0 = 0 := by rfl

@[simp, grind =]
theorem resonantLeftEigenvector_one (n : ℕ) (α₃ : ℝ) :
    resonantLeftEigenvector n α₃ 1 = 0 := by
  simp [resonantLeftEigenvector_def]

@[simp, grind =]
theorem resonantLeftEigenvector_two {n : ℕ} (α₃ : ℝ) {h : 2 < 2 * n + 2} :
    resonantLeftEigenvector n α₃ ⟨2, h⟩ = 1 := by
  simp [resonantLeftEigenvector_def]

@[simp, grind =]
theorem resonantLeftEigenvector_three {n : ℕ} (α₃ : ℝ) {h : 3 < 2 * n + 2} :
    resonantLeftEigenvector n α₃ ⟨3, h⟩ = -1 / α₃ := by
  simp [resonantLeftEigenvector_def]

theorem resonantLeftEigenvector_of_four_le {n : ℕ} (α₃ : ℝ) (k : Fin (2 * n + 2))
    (hk : 4 ≤ k.val) :
    resonantLeftEigenvector n α₃ k = 0 := by
  rw [resonantLeftEigenvector_def]
  split_ifs <;> first | rfl | omega

/-- For $n \ge 1$, `resonantLeftEigenvector n α₃` is nonzero since its coordinate at index `2`
equals `1`. -/
theorem resonantLeftEigenvector_ne_zero {n : ℕ} (hn : 1 ≤ n) (α₃ : ℝ) :
    resonantLeftEigenvector n α₃ ≠ 0 := by
  intro h0
  have h2 := congrFun h0 ⟨2, by omega⟩
  simp at h2

/-- When $n \ge 1$, $\alpha_3 \neq 0$, and $\alpha_1 - \alpha_2 \alpha_3 + \alpha_3^2 = 0$,
`resonantLeftEigenvector n α₃` is a left eigenvector of `platoonMatrixA n α₁ α₂ α₃` with eigenvalue
$-\alpha_1 / \alpha_3$ and lies in the left kernel of `platoonMatrixB n`. -/
theorem vecMul_resonantLeftEigenvector {n : ℕ} (hn : 1 ≤ n) {α₁ α₂ α₃ : ℝ}
    (hα₃ : α₃ ≠ 0) (hdeg : α₁ - α₂ * α₃ + α₃ ^ 2 = 0) :
    resonantLeftEigenvector n α₃ ᵥ* platoonMatrixA n α₁ α₂ α₃ =
        (-α₁ / α₃) • resonantLeftEigenvector n α₃ ∧
      resonantLeftEigenvector n α₃ ᵥ* platoonMatrixB n = 0 := by
  refine ⟨?_, ?_⟩
  · rw [vecMul_platoonMatrixA]
    refine platoonVec_ext ?_ ?_ (fun i ↦ ?_) (fun i ↦ ?_)
    · simp
    · rw [platoonMatrixA_transpose_mulVec_one_of_pos (by omega : 0 < n),
        resonantLeftEigenvector_zero, resonantLeftEigenvector_two,
        resonantLeftEigenvector_three, Pi.smul_apply, resonantLeftEigenvector_one, smul_zero]
      field_simp [hα₃]
      ring
    · rw [platoonMatrixA_transpose_mulVec_even, Pi.smul_apply, smul_eq_mul]
      by_cases hi0 : i.val = 0
      · have h2 : (⟨2 * i.val + 2, by omega⟩ : Fin (2 * n + 2)) = ⟨2, by omega⟩ := by
          ext; dsimp; omega
        have h3 : (⟨2 * i.val + 3, by omega⟩ : Fin (2 * n + 2)) = ⟨3, by omega⟩ := by
          ext; dsimp; omega
        rw [h2, h3, resonantLeftEigenvector_two, resonantLeftEigenvector_three]
        ring
      · rw [resonantLeftEigenvector_of_four_le α₃ ⟨2 * i.val + 3, by omega⟩ (by dsimp; omega),
          resonantLeftEigenvector_of_four_le α₃ ⟨2 * i.val + 2, by omega⟩ (by dsimp; omega)]
        ring
    · rw [Pi.smul_apply, smul_eq_mul]
      have hα₁_eq : α₁ = α₂ * α₃ - α₃ ^ 2 := by linarith
      by_cases hi0 : i.val = 0
      · have h2 : (⟨2 * i.val + 2, by omega⟩ : Fin (2 * n + 2)) = ⟨2, by omega⟩ := by
          ext; dsimp; omega
        have h3 : (⟨2 * i.val + 3, by omega⟩ : Fin (2 * n + 2)) = ⟨3, by omega⟩ := by
          ext; dsimp; omega
        by_cases hlast : i.val + 1 = n
        · rw [platoonMatrixA_transpose_mulVec_odd_of_eq α₁ α₂ α₃ _ i hlast, h2, h3,
            resonantLeftEigenvector_two, resonantLeftEigenvector_three, hα₁_eq]
          field_simp [hα₃]
          ring
        · rw [platoonMatrixA_transpose_mulVec_odd_of_lt α₁ α₂ α₃ _ i (by omega), h2, h3,
            resonantLeftEigenvector_two, resonantLeftEigenvector_three,
            resonantLeftEigenvector_of_four_le α₃ ⟨2 * i.val + 4, by omega⟩ (by dsimp; omega),
            resonantLeftEigenvector_of_four_le α₃ ⟨2 * i.val + 5, by omega⟩ (by dsimp; omega),
            hα₁_eq]
          field_simp [hα₃]
          ring
      · by_cases hlast : i.val + 1 = n
        · rw [platoonMatrixA_transpose_mulVec_odd_of_eq α₁ α₂ α₃ _ i hlast,
            resonantLeftEigenvector_of_four_le α₃ ⟨2 * i.val + 2, by omega⟩ (by dsimp; omega),
            resonantLeftEigenvector_of_four_le α₃ ⟨2 * i.val + 3, by omega⟩ (by dsimp; omega)]
          ring
        · rw [platoonMatrixA_transpose_mulVec_odd_of_lt α₁ α₂ α₃ _ i (by omega),
            resonantLeftEigenvector_of_four_le α₃ ⟨2 * i.val + 2, by omega⟩ (by dsimp; omega),
            resonantLeftEigenvector_of_four_le α₃ ⟨2 * i.val + 3, by omega⟩ (by dsimp; omega),
            resonantLeftEigenvector_of_four_le α₃ ⟨2 * i.val + 4, by omega⟩ (by dsimp; omega),
            resonantLeftEigenvector_of_four_le α₃ ⟨2 * i.val + 5, by omega⟩ (by dsimp; omega)]
          ring
  · rw [vecMul_platoonMatrixB, platoonMatrixB_transpose_mulVec_eq_zero_iff,
      resonantLeftEigenvector_one]

private lemma isControllable_platoon_of_conditions {n : ℕ} {α₁ α₂ α₃ : ℝ}
    (hα₁ : α₁ ≠ 0) (hcond : α₁ - α₂ * α₃ + α₃ ^ 2 ≠ 0) :
    Matrix.IsControllable (platoonMatrixA n α₁ α₂ α₃) (platoonMatrixB n) := by
  by_cases hn0 : n = 0
  · subst hn0
    exact isControllable_platoon_zero α₁ α₂ α₃
  have hn : 1 ≤ n := by omega
  have hα₁ℂ : (α₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα₁
  have hcondℂ : ((α₁ : ℂ) - (α₂ : ℂ) * (α₃ : ℂ) + (α₃ : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast hcond
  rw [Matrix.isControllable_real_iff_pbh]
  intro lam ρ hρ hA hB
  apply hρ
  have hρ1 : ρ 1 = 0 := (platoonMatrixB_transpose_map_complex_mulVec_eq_zero_iff ρ).mp hB
  have hA0 : lam * ρ 0 = 0 := by
    have h0 := congrFun hA 0
    rw [platoonMatrixA_transpose_map_complex_mulVec_zero, Pi.smul_apply, smul_eq_mul] at h0
    exact h0.symm
  have hA1 : ρ 0 + ρ ⟨2, by omega⟩ + (α₃ : ℂ) * ρ ⟨3, by omega⟩ = 0 := by
    have h1 := congrFun hA 1
    rw [platoonMatrixA_transpose_map_complex_mulVec_one_of_pos (by omega : 0 < n),
      Pi.smul_apply, hρ1, smul_zero] at h1
    exact h1
  have heven : ∀ i : Fin n,
      (α₁ : ℂ) * ρ ⟨2 * i.val + 3, by omega⟩ = lam * ρ ⟨2 * i.val + 2, by omega⟩ := by
    intro i
    have hi := congrFun hA ⟨2 * i.val + 2, by omega⟩
    rwa [platoonMatrixA_transpose_map_complex_mulVec_even, Pi.smul_apply, smul_eq_mul] at hi
  by_cases hlam : lam = 0
  · have hv : ∀ i : Fin n, ρ ⟨2 * i.val + 3, by omega⟩ = 0 := by
      intro i
      have hi := heven i
      rw [hlam, zero_mul] at hi
      exact (mul_eq_zero.mp hi).resolve_left hα₁ℂ
    have hd_aux : ∀ k : ℕ, ∀ i : Fin n, n - 1 - i.val = k →
        ρ ⟨2 * i.val + 2, by omega⟩ = 0 := by
      intro k
      induction k with
      | zero =>
        intro i hk
        have hlast : i.val + 1 = n := by omega
        have hodd := congrFun hA ⟨2 * i.val + 3, by omega⟩
        rw [platoonMatrixA_transpose_map_complex_mulVec_odd_of_eq α₁ α₂ α₃ ρ i hlast,
          Pi.smul_apply, smul_eq_mul, hv i, mul_zero, mul_zero, sub_zero, neg_eq_zero] at hodd
        exact hodd
      | succ k ih =>
        intro i hk
        have hlt : i.val + 1 < n := by omega
        let j : Fin n := ⟨i.val + 1, hlt⟩
        have hj_d : ρ ⟨2 * i.val + 4, by omega⟩ = 0 := ih j (by dsimp [j]; omega)
        have hj_v : ρ ⟨2 * i.val + 5, by omega⟩ = 0 := hv j
        have hodd := congrFun hA ⟨2 * i.val + 3, by omega⟩
        rw [platoonMatrixA_transpose_map_complex_mulVec_odd_of_lt α₁ α₂ α₃ ρ i hlt,
          Pi.smul_apply, smul_eq_mul, hv i, hj_d, hj_v] at hodd
        linear_combination -hodd
    have hd : ∀ i : Fin n, ρ ⟨2 * i.val + 2, by omega⟩ = 0 := fun i ↦ hd_aux _ i rfl
    have hρ0 : ρ 0 = 0 := by
      have hd0 := hd ⟨0, by omega⟩
      have hv0 := hv ⟨0, by omega⟩
      dsimp at hd0 hv0
      rw [hd0, hv0] at hA1
      linear_combination hA1
    exact platoonVec_eq_zero_iff.mpr ⟨hρ0, hρ1, hd, hv⟩
  · have hρ0 : ρ 0 = 0 := (mul_eq_zero.mp hA0).resolve_left hlam
    let P : ℂ := lam ^ 2 + (α₂ : ℂ) * lam + (α₁ : ℂ)
    let Q : ℂ := (α₃ : ℂ) * lam + (α₁ : ℂ)
    have hafter1 : Q * ρ ⟨2, by omega⟩ = 0 := by
      have hev0 := heven ⟨0, by omega⟩
      dsimp at hev0
      dsimp [Q]
      linear_combination (α₁ : ℂ) * hA1 - (α₁ : ℂ) * hρ0 - (α₃ : ℂ) * hev0
    have hafter_step : ∀ (i : Fin n) (hlt : i.val + 1 < n),
        P * ρ ⟨2 * i.val + 2, by omega⟩ = Q * ρ ⟨2 * (i.val + 1) + 2, by omega⟩ := by
      intro i hlt
      let j : Fin n := ⟨i.val + 1, hlt⟩
      have hevi := heven i
      have hevj : (α₁ : ℂ) * ρ ⟨2 * i.val + 5, by omega⟩ =
          lam * ρ ⟨2 * (i.val + 1) + 2, by omega⟩ := heven j
      have hodd := congrFun hA ⟨2 * i.val + 3, by omega⟩
      rw [platoonMatrixA_transpose_map_complex_mulVec_odd_of_lt α₁ α₂ α₃ ρ i hlt,
        Pi.smul_apply, smul_eq_mul] at hodd
      dsimp [P, Q]
      linear_combination -(α₁ : ℂ) * hodd - ((α₂ : ℂ) + lam) * hevi + (α₃ : ℂ) * hevj
    have hafter_last : P * ρ ⟨2 * (n - 1) + 2, by omega⟩ = 0 := by
      let i_last : Fin n := ⟨n - 1, by omega⟩
      have hevl := heven i_last
      have hodd := congrFun hA ⟨2 * i_last.val + 3, by omega⟩
      have hlast_eq : i_last.val + 1 = n := by dsimp [i_last]; omega
      rw [platoonMatrixA_transpose_map_complex_mulVec_odd_of_eq α₁ α₂ α₃ ρ i_last hlast_eq,
        Pi.smul_apply, smul_eq_mul] at hodd
      dsimp [i_last] at hevl hodd
      dsimp [P]
      linear_combination -(α₁ : ℂ) * hodd - ((α₂ : ℂ) + lam) * hevl
    have hnot_both : ¬ (P = 0 ∧ Q = 0) := by
      rintro ⟨hP0, hQ0⟩
      have hres : (α₃ : ℂ) ^ 2 * P -
          ((α₃ : ℂ) * lam + ((α₂ : ℂ) * (α₃ : ℂ) - (α₁ : ℂ))) * Q =
          (α₁ : ℂ) * ((α₁ : ℂ) - (α₂ : ℂ) * (α₃ : ℂ) + (α₃ : ℂ) ^ 2) := by
        dsimp [P, Q]
        ring
      rw [hP0, hQ0, mul_zero, mul_zero, sub_zero] at hres
      exact mul_ne_zero hα₁ℂ hcondℂ hres.symm
    have hd : ∀ i : Fin n, ρ ⟨2 * i.val + 2, by omega⟩ = 0 := by
      by_cases hP : P = 0
      · have hQ : Q ≠ 0 := fun hQ0 ↦ hnot_both ⟨hP, hQ0⟩
        intro i
        rcases i with ⟨m, hm⟩
        cases m with
        | zero =>
          simpa using (mul_eq_zero.mp hafter1).resolve_left hQ
        | succ m =>
          have hstep := hafter_step ⟨m, by omega⟩ hm
          dsimp at hstep
          rw [hP, zero_mul, eq_comm] at hstep
          exact (mul_eq_zero.mp hstep).resolve_left hQ
      · have hd_bwd : ∀ k : ℕ, ∀ i : Fin n, n - 1 - i.val = k →
            ρ ⟨2 * i.val + 2, by omega⟩ = 0 := by
          intro k
          induction k with
          | zero =>
            intro i hk
            have hidx : (⟨2 * i.val + 2, by omega⟩ : Fin (2 * n + 2)) =
                ⟨2 * (n - 1) + 2, by omega⟩ := by ext; dsimp; omega
            rw [hidx]
            exact (mul_eq_zero.mp hafter_last).resolve_left hP
          | succ k ih =>
            intro i hk
            have hlt : i.val + 1 < n := by omega
            have hnext : ρ ⟨2 * (i.val + 1) + 2, by omega⟩ = 0 :=
              ih ⟨i.val + 1, hlt⟩ (by dsimp; omega)
            have hstep := hafter_step i hlt
            rw [hnext, mul_zero] at hstep
            exact (mul_eq_zero.mp hstep).resolve_left hP
        exact fun i ↦ hd_bwd _ i rfl
    have hv : ∀ i : Fin n, ρ ⟨2 * i.val + 3, by omega⟩ = 0 := by
      intro i
      have hi := heven i
      rw [hd i, mul_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left hα₁ℂ
    exact platoonVec_eq_zero_iff.mpr ⟨hρ0, hρ1, hd, hv⟩

/-- Sharp Kalman controllability classification for the linearized $1 + n$ mixed platoon
($n \ge 1$): `(platoonMatrixA n α₁ α₂ α₃, platoonMatrixB n)` is Kalman-controllable if and only if
$\alpha_1 \neq 0$ and $\alpha_1 - \alpha_2 \alpha_3 + \alpha_3^2 \neq 0$. -/
theorem isControllable_platoon_iff {n : ℕ} (hn : 1 ≤ n) (α₁ α₂ α₃ : ℝ) :
    Matrix.IsControllable (platoonMatrixA n α₁ α₂ α₃) (platoonMatrixB n) ↔
      α₁ ≠ 0 ∧ α₁ - α₂ * α₃ + α₃ ^ 2 ≠ 0 := by
  refine ⟨fun hctrl ↦ ?_, fun ⟨hα₁, hcond⟩ ↦ isControllable_platoon_of_conditions hα₁ hcond⟩
  by_contra hnot
  by_cases hα₁ : α₁ = 0
  · subst hα₁
    exact not_isControllable_platoon_of_alpha1_eq_zero hn α₂ α₃ hctrl
  · have hdeg : α₁ - α₂ * α₃ + α₃ ^ 2 = 0 := by
      push Not at hnot
      exact hnot hα₁
    have hα₃ : α₃ ≠ 0 := by
      intro h0
      rw [h0] at hdeg
      apply hα₁
      linarith
    obtain ⟨hA_eig, hB_eig⟩ := vecMul_resonantLeftEigenvector hn hα₃ hdeg
    exact not_isControllable_of_real_left_eigenvector (lam := -α₁ / α₃)
      (resonantLeftEigenvector_ne_zero hn α₃)
      (by rwa [← vecMul_platoonMatrixA])
      (by rwa [← vecMul_platoonMatrixB]) hctrl

/-- Sharp continuous-time controllability classification for the linearized $1 + n$ mixed platoon
($n \ge 1$): the system is continuous-time controllable if and only if $\alpha_1 \neq 0$ and
$\alpha_1 - \alpha_2 \alpha_3 + \alpha_3^2 \neq 0$. -/
theorem isContinuousTimeControllable_platoon_iff {n : ℕ} (hn : 1 ≤ n) (α₁ α₂ α₃ : ℝ) :
    IsContinuousTimeControllable (platoonMatrixA n α₁ α₂ α₃) (platoonMatrixB n) ↔
      α₁ ≠ 0 ∧ α₁ - α₂ * α₃ + α₃ ^ 2 ≠ 0 := by
  rw [isContinuousTimeControllable_iff_isControllable, isControllable_platoon_iff hn]

/-- Uniform controllability classification across all platoon sizes $n \in \mathbb{N}$ (including
$n = 0$ and all $n \ge 1$). -/
theorem isContinuousTimeControllable_platoon_all_iff (n : ℕ) (α₁ α₂ α₃ : ℝ) :
    IsContinuousTimeControllable (platoonMatrixA n α₁ α₂ α₃) (platoonMatrixB n) ↔
      n = 0 ∨ (α₁ ≠ 0 ∧ α₁ - α₂ * α₃ + α₃ ^ 2 ≠ 0) := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ isContinuousTimeControllable_platoon_zero α₁ α₂ α₃⟩
  · rw [isContinuousTimeControllable_platoon_iff (by omega : 1 ≤ n)]
    simp [hn0]

/-- Platoon-size-independent sufficient controllability theorem: whenever $\alpha_1 \neq 0$ and
$\alpha_1 - \alpha_2 \alpha_3 + \alpha_3^2 \neq 0$, the linearized $1 + n$ mixed platoon is
continuous-time controllable for every $n \in \mathbb{N}$. -/
theorem isContinuousTimeControllable_platoon_of_alpha1_ne_zero (n : ℕ) {α₁ α₂ α₃ : ℝ}
    (hα₁ : α₁ ≠ 0) (hcond : α₁ - α₂ * α₃ + α₃ ^ 2 ≠ 0) :
    IsContinuousTimeControllable (platoonMatrixA n α₁ α₂ α₃) (platoonMatrixB n) :=
  (isContinuousTimeControllable_iff_isControllable _ _).mpr
    (isControllable_platoon_of_conditions hα₁ hcond)

/-- Under positive headway stiffness $\alpha_1 > 0$ (in particular throughout the open-loop
car-following stability regime $\alpha_1 > 0 \wedge \alpha_2 > 0$), for every $n \ge 1$ the
linearized $1 + n$ mixed platoon is Kalman-controllable if and only if
$\alpha_1 - \alpha_2 \alpha_3 + \alpha_3^2 \neq 0$. -/
theorem isControllable_platoon_iff_of_alpha1_pos {n : ℕ} (hn : 1 ≤ n) {α₁ : ℝ}
    (hα₁ : 0 < α₁) (α₂ α₃ : ℝ) :
    Matrix.IsControllable (platoonMatrixA n α₁ α₂ α₃) (platoonMatrixB n) ↔
      α₁ - α₂ * α₃ + α₃ ^ 2 ≠ 0 := by
  rw [isControllable_platoon_iff hn]
  simp [hα₁.ne']

/-- Under positive headway stiffness $\alpha_1 > 0$, for every $n \ge 1$ the linearized $1 + n$
mixed platoon is continuous-time controllable if and only if
$\alpha_1 - \alpha_2 \alpha_3 + \alpha_3^2 \neq 0$. -/
theorem isContinuousTimeControllable_platoon_iff_of_alpha1_pos {n : ℕ} (hn : 1 ≤ n) {α₁ : ℝ}
    (hα₁ : 0 < α₁) (α₂ α₃ : ℝ) :
    IsContinuousTimeControllable (platoonMatrixA n α₁ α₂ α₃) (platoonMatrixB n) ↔
      α₁ - α₂ * α₃ + α₃ ^ 2 ≠ 0 := by
  rw [isContinuousTimeControllable_iff_isControllable,
    isControllable_platoon_iff_of_alpha1_pos hn hα₁]

/-! ### 5. OVM, calibrated empirical parameters, and stochastic OVM controllability corollaries -/

/-- For $n \ge 1$, the Optimal Velocity Model (OVM) linearized $1 + n$ mixed platoon with
coefficients $(\alpha_1, \alpha_2, \alpha_3) = (\alpha_{1,\mathrm{OVM}}, \kappa, 0)$ is
Kalman-controllable if and only if $\kappa \neq 0$, $V_2 \neq 0$, and $C_1 \neq 0$. -/
theorem isControllable_ovmPlatoon_iff {n : ℕ} (hn : 1 ≤ n)
    (κ V₂ C₁ C₂ L_veh d_star : ℝ) :
    Matrix.IsControllable
        (platoonMatrixA n (ovmAlpha1 κ V₂ C₁ C₂ L_veh d_star) κ 0)
        (platoonMatrixB n) ↔
      κ ≠ 0 ∧ V₂ ≠ 0 ∧ C₁ ≠ 0 := by
  rw [isControllable_platoon_iff hn]
  have hzero : ovmAlpha1 κ V₂ C₁ C₂ L_veh d_star - κ * 0 + 0 ^ 2 =
      ovmAlpha1 κ V₂ C₁ C₂ L_veh d_star := by ring
  rw [hzero, and_self, ovmAlpha1_ne_zero_iff]

/-- For $n \ge 1$, the Optimal Velocity Model (OVM) linearized $1 + n$ mixed platoon is
continuous-time controllable if and only if $\kappa \neq 0$, $V_2 \neq 0$, and $C_1 \neq 0$. -/
theorem isContinuousTimeControllable_ovmPlatoon_iff {n : ℕ} (hn : 1 ≤ n)
    (κ V₁ V₂ C₁ C₂ L_veh d_star v_star : ℝ) :
    IsContinuousTimeControllable
        (platoonMatrixA n
          (cfAlpha1 (ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh) d_star v_star)
          (cfAlpha2 (ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh) d_star v_star)
          (cfAlpha3 (ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh) d_star v_star))
        (platoonMatrixB n) ↔
      κ ≠ 0 ∧ V₂ ≠ 0 ∧ C₁ ≠ 0 := by
  rw [isContinuousTimeControllable_iff_isControllable, cfAlpha1_ovmCarFollowing,
    cfAlpha2_ovmCarFollowing, cfAlpha3_ovmCarFollowing, isControllable_ovmPlatoon_iff hn]

/-- Under the calibrated empirical OVM parameter setup, the linearized $1 + n$ mixed platoon is
Kalman-controllable for every platoon size $n \in \mathbb{N}$ and every equilibrium point
$(d^*, v^*)$. -/
theorem isControllable_table2OVMPlatoon (n : ℕ) (d_star v_star : ℝ) :
    Matrix.IsControllable
      (platoonMatrixA n
        (cfAlpha1
          (ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh)
          d_star v_star)
        (cfAlpha2
          (ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh)
          d_star v_star)
        (cfAlpha3
          (ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh)
          d_star v_star))
      (platoonMatrixB n) := by
  rw [cfAlpha1_ovmCarFollowing, cfAlpha2_ovmCarFollowing, cfAlpha3_ovmCarFollowing]
  have hα₁ : ovmAlpha1 table2Kappa table2V2 table2C1 table2C2 table2Lveh d_star ≠ 0 :=
    ovmAlpha1_table2_ne_zero d_star
  exact isControllable_platoon_of_conditions hα₁ (by simpa using hα₁)

/-- Under the calibrated empirical OVM parameter setup, the linearized $1 + n$ mixed platoon is
continuous-time controllable for every platoon size $n \in \mathbb{N}$ and every equilibrium point
$(d^*, v^*)$. -/
theorem isContinuousTimeControllable_table2OVMPlatoon (n : ℕ) (d_star v_star : ℝ) :
    IsContinuousTimeControllable
      (platoonMatrixA n
        (cfAlpha1
          (ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh)
          d_star v_star)
        (cfAlpha2
          (ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh)
          d_star v_star)
        (cfAlpha3
          (ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh)
          d_star v_star))
      (platoonMatrixB n) :=
  (isContinuousTimeControllable_iff_isControllable _ _).mpr
    (isControllable_table2OVMPlatoon n d_star v_star)

/-- Under the stochastic sensitivity-gain OVM with $\gamma \in [0.9, 1.1]$, $\kappa > 0$, and
$V_2 C_1 > 0$, the linearized $1 + n$ mixed platoon is continuous-time controllable for every
$n \in \mathbb{N}$ and every $(d^*, v^*)$. -/
theorem isContinuousTimeControllable_stochasticOVMPlatoon (n : ℕ) {γ κ V₂ C₁ : ℝ}
    (hγ : γ ∈ Set.Icc (9 / 10 : ℝ) (11 / 10)) (hκ : 0 < κ) (hVC : 0 < V₂ * C₁)
    (V₁ C₂ L_veh d_star v_star : ℝ) :
    IsContinuousTimeControllable
      (platoonMatrixA n
        (cfAlpha1 (stochasticOVMCarFollowing γ κ V₁ V₂ C₁ C₂ L_veh) d_star v_star)
        (cfAlpha2 (stochasticOVMCarFollowing γ κ V₁ V₂ C₁ C₂ L_veh) d_star v_star)
        (cfAlpha3 (stochasticOVMCarFollowing γ κ V₁ V₂ C₁ C₂ L_veh) d_star v_star))
      (platoonMatrixB n) := by
  obtain ⟨hα₁_pos, _⟩ := stochasticOVM_alpha_pos_of_mem_Icc hγ hκ hVC V₁ C₂ L_veh d_star v_star
  refine isContinuousTimeControllable_platoon_of_alpha1_ne_zero n hα₁_pos.ne' ?_
  rw [cfAlpha3_stochasticOVMCarFollowing]
  simpa using hα₁_pos.ne'

/-- Under the calibrated empirical OVM parameter setup and any stochastic sensitivity factor
$\gamma \in [0.9, 1.1]$, the linearized $1 + n$ mixed platoon is continuous-time controllable for
every $n \in \mathbb{N}$ and every $(d^*, v^*)$. -/
theorem isContinuousTimeControllable_table2StochasticOVMPlatoon (n : ℕ) {γ : ℝ}
    (hγ : γ ∈ Set.Icc (9 / 10 : ℝ) (11 / 10)) (d_star v_star : ℝ) :
    IsContinuousTimeControllable
      (platoonMatrixA n
        (cfAlpha1
          (stochasticOVMCarFollowing γ table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh)
          d_star v_star)
        (cfAlpha2
          (stochasticOVMCarFollowing γ table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh)
          d_star v_star)
        (cfAlpha3
          (stochasticOVMCarFollowing γ table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh)
          d_star v_star))
      (platoonMatrixB n) :=
  isContinuousTimeControllable_stochasticOVMPlatoon n hγ table2Kappa_pos
    (mul_pos table2V2_pos table2C1_pos) table2V1 table2C2 table2Lveh d_star v_star

end Papers.arxiv_2010_16105
