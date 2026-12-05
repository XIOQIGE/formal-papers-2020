module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Kamm, Stefano Pagliarani, Andrea
   Pascucci, "On the Stochastic Magnus Expansion and Its Application to SPDEs",
   arXiv:2001.01098v5 (2022-05-19), https://arxiv.org/abs/2001.01098, DOI:
   https://doi.org/10.1007/s10915-021-01633-6. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2001_01098.ParametricFlowUniqueness

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FiniteDimIto
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Applications to Parabolic Stochastic Partial Differential Equations

This module formalizes Section 3.2 ("Applications to SPDEs", `\label{sec:par_spdes}`) of
Kamm, Pagliarani, and Pascucci, *On the Stochastic Magnus Expansion and Its Application to SPDEs*
(`arXiv:2001.01098v5`):

1. **General 1D parabolic SPDE Cauchy problem (`\label{eq:SPDE}`)**: `spdeEllipticOp`,
   `spdeDiffOp`, `spdeDiffIntegrand`, `IsSPDECauchySolution`, `IsSPDECauchySolutionZero`.
2. **Spatial finite-difference discretization and matrix SDE equivalence**: `spdeMeshPoint`,
   `spdeDiscreteL`, `spdeDiscreteG`, `spdeDriftMatrix`, `spdeDiffMatrix`,
   `IsDiscreteSPDESolution`, `IsVecLinearSDESolution`, `isDiscreteSPDESolution_iff_vecLinearSDE`,
   and `fundamentalMatrix_mulVec_solves_discreteSPDE` (`\label{eq:SPDE_discrete}`, `\label{ae10}`,
   `\label{eq:linear_SDE_SPDE}`, `\label{eq:SDE_linear_bis}`).
3. **Stochastic heat equation example (`\label{sec:spde_numerics}`)**: `spdeHeatFundSol`,
   `spdeHeatFundSol_eq_paper` (`\label{eq:exp_fund_sol}`), `spdeHeatFundSol_solves_spde`,
   `spdeHeatDriftMatrix`, `spdeHeatDiffMatrix`, `spdeHeat_noncommuting`, `spdeFundIntMatrix`
   (`\label{eq:int_fund_sol}`), `spdeCentralError` (`\label{eq:err_spde_def}`), and numerical
   parameters (`\label{eq:parameters_spdes}`).

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`, Section 3.2
  `\label{sec:par_spdes}`, lines 2539–2880).
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-! ### 1. General 1D Parabolic SPDE Cauchy Problem -/

section SPDECauchyProblem

/-- Second-order elliptic drift operator
`L_t u_t(x) = (1/2) a_t(x) ∂_{xx} u_t(x) + b_t(x) ∂_x u_t(x) + c_t(x) u_t(x)`
(`\label{eq:SPDE}`). -/
def spdeEllipticOp (a b c u : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * a t ω x * deriv (deriv (u t ω)) x + b t ω x * deriv (u t ω) x +
    c t ω x * u t ω x
@[simp, grind =] theorem spdeEllipticOp_apply (a b c u : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) (ω : Ω)
    (x : ℝ) : spdeEllipticOp a b c u t ω x = (1 / 2 : ℝ) * a t ω x * deriv (deriv (u t ω)) x +
      b t ω x * deriv (u t ω) x + c t ω x * u t ω x := by unfold spdeEllipticOp; rfl

/-- First-order diffusion operator `G_t u_t(x) = σ_t(x) ∂_x u_t(x) + γ_t(x) u_t(x)`
(`\label{eq:SPDE}`). -/
def spdeDiffOp (σ γ u : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) (x : ℝ) : ℝ :=
  σ t ω x * deriv (u t ω) x + γ t ω x * u t ω x
@[simp, grind =] theorem spdeDiffOp_apply (σ γ u : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) (x : ℝ) :
    spdeDiffOp σ γ u t ω x = σ t ω x * deriv (u t ω) x + γ t ω x * u t ω x := by
  unfold spdeDiffOp; rfl

/-- Time-clamped spatial value `1_{[t₀, ∞)}(s) u_{s ∧ T}(ω, x)`. -/
@[expose] def spdeClampedVal (t₀ T : ℝ≥0) (u : ℝ≥0 → Ω → ℝ → ℝ) (x : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  if t₀ ≤ s then u (min s T) ω x else 0

/-- Time-clamped spatial derivative `1_{[t₀, ∞)}(s) ∂_x u_{s ∧ T}(ω, x)`. -/
@[expose] def spdeClampedDeriv (t₀ T : ℝ≥0) (u : ℝ≥0 → Ω → ℝ → ℝ) (x : ℝ) (s : ℝ≥0) (ω : Ω) :
    ℝ := if t₀ ≤ s then deriv (u (min s T) ω) x else 0

/-- Predictable diffusion integrand `1_{(t₀, T]}(τ) (G_τ u_τ)(x)` on `(t₀, T]`. -/
def spdeDiffIntegrand (ℱ : Filtration ℝ≥0 mΩ) (t₀ T : ℝ≥0) (σ γ u : ℝ≥0 → Ω → ℝ → ℝ) (x : ℝ)
    (τ : ℝ≥0) (ω : Ω) : ℝ :=
  if t₀ < τ ∧ τ ≤ T then
    progToPredReal ℱ (fun s ω' ↦ σ s ω' x) τ ω *
        predictableLeftSample (spdeClampedDeriv t₀ T u x) τ ω +
      progToPredReal ℱ (fun s ω' ↦ γ s ω' x) τ ω *
        predictableLeftSample (spdeClampedVal t₀ T u x) τ ω
  else 0
@[simp, grind =] theorem spdeDiffIntegrand_apply (ℱ : Filtration ℝ≥0 mΩ) (t₀ T : ℝ≥0)
    (σ γ u : ℝ≥0 → Ω → ℝ → ℝ) (x : ℝ) (τ : ℝ≥0) (ω : Ω) :
    spdeDiffIntegrand ℱ t₀ T σ γ u x τ ω = if t₀ < τ ∧ τ ≤ T then
        progToPredReal ℱ (fun s ω' ↦ σ s ω' x) τ ω *
            predictableLeftSample (spdeClampedDeriv t₀ T u x) τ ω +
          progToPredReal ℱ (fun s ω' ↦ γ s ω' x) τ ω *
            predictableLeftSample (spdeClampedVal t₀ T u x) τ ω
      else 0 := by unfold spdeDiffIntegrand; rfl

/-- Classical solution on `[t₀, T]` (`0 ≤ t₀ ≤ T`) to `du_t(x) = L_t u_t(x) dt + G_t u_t(x) dW_t`
(`\label{eq:SPDE}`). -/
structure IsSPDECauchySolution (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (hW : IsFilteredPreBrownianReal ℱ W P) (t₀ T : ℝ≥0)
    (a b c σ γ u : ℝ≥0 → Ω → ℝ → ℝ) : Prop where
  t₀_le_T : t₀ ≤ T
  adapted_on : ∀ x : ℝ, ∀ t ∈ Icc t₀ T, Measurable[ℱ t] (fun ω ↦ u t ω x)
  ae_continuousOn : ∀ x : ℝ, ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ u t ω x) (Icc t₀ T)
  ae_contDiff : ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ContDiff ℝ 2 (u t ω)
  diff_integrable : ∀ x : ℝ, BrownianIntegrable ℱ P (spdeDiffIntegrand ℱ t₀ T σ γ u x)
  ae_integral_eq : ∀ x : ℝ, ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T,
    u t ω x = u t₀ ω x + ∫ τ in Ioc t₀ t, spdeEllipticOp a b c u τ ω x ∂nnvolume +
      (hW.itoIntegral (spdeDiffIntegrand ℱ t₀ T σ γ u x) t ω -
        hW.itoIntegral (spdeDiffIntegrand ℱ t₀ T σ γ u x) t₀ ω)

/-- Classical solution on `[0, T]` with initial datum `u_0 = φ` (`\label{eq:SPDE}`). -/
def IsSPDECauchySolutionZero (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) (a b c σ γ : ℝ≥0 → Ω → ℝ → ℝ)
    (φ : Ω → ℝ → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  IsSPDECauchySolution ℱ P hW 0 T a b c σ γ u ∧ ∀ x : ℝ, ∀ᵐ ω ∂P, u 0 ω x = φ ω x

/-- Specialization of `IsSPDECauchySolution` to `t₀ = 0` with initial datum `φ`. -/
theorem IsSPDECauchySolutionZero.ae_integral_eq {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0} {a b c σ γ : ℝ≥0 → Ω → ℝ → ℝ}
    {φ : Ω → ℝ → ℝ} {u : ℝ≥0 → Ω → ℝ → ℝ}
    (hu : IsSPDECauchySolutionZero ℱ P hW T a b c σ γ φ u) :
    ∀ x : ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T,
      u t ω x = φ ω x + ∫ τ in Ioc 0 t, spdeEllipticOp a b c u τ ω x ∂nnvolume +
        hW.itoIntegral (spdeDiffIntegrand ℱ 0 T σ γ u x) t ω := fun x ↦ by
  filter_upwards [hu.1.ae_integral_eq x, hu.2 x,
    hW.itoIntegral_zero_ae_eq hc (hu.1.diff_integrable x)] with ω hint hphi h0 t ht
  simpa [hphi, h0] using hint t ⟨zero_le, ht⟩

end SPDECauchyProblem

/-! ### 2. Spatial Finite-Difference Discretization and Matrix SDE Equivalence -/

section FiniteDifferenceDiscretization

/-- Uniform spatial step `h = (b - a) / (d + 1)` on `[a, b]` with `d` interior points. -/
def spdeMeshStep (a b : ℝ) (d : ℕ) : ℝ := (b - a) / ((d : ℝ) + 1)
theorem spdeMeshStep_def (a b : ℝ) (d : ℕ) : spdeMeshStep a b d = (b - a) / ((d : ℝ) + 1) := by
  unfold spdeMeshStep; rfl

/-- Equidistant grid point `x^d_i = a + i * ((b - a) / (d + 1))`. -/
def spdeMeshPoint (a b : ℝ) (d i : ℕ) : ℝ := a + (i : ℝ) * ((b - a) / ((d : ℝ) + 1))
theorem spdeMeshPoint_def (a b : ℝ) (d i : ℕ) :
    spdeMeshPoint a b d i = a + (i : ℝ) * ((b - a) / ((d : ℝ) + 1)) := by
  unfold spdeMeshPoint; rfl

/-- Extract the `d` interior components `(v 1, ..., v d)` from `v : Fin (d + 2) → ℝ`. -/
def spdeInteriorVec {d : ℕ} (v : Fin (d + 2) → ℝ) : Fin d → ℝ := fun i ↦ v ⟨i.1 + 1, by omega⟩
@[simp, grind =] theorem spdeInteriorVec_apply {d : ℕ} (v : Fin (d + 2) → ℝ) (i : Fin d) :
    spdeInteriorVec v i = v ⟨i.1 + 1, by omega⟩ := by unfold spdeInteriorVec; rfl

/-- Zero-pad an interior vector `v : Fin d → ℝ` to `Fin (d + 2) → ℝ` with zero Dirichlet BC. -/
def spdeZeroPadVec {d : ℕ} (v : Fin d → ℝ) : Fin (d + 2) → ℝ :=
  fun j ↦ if hj0 : j.1 = 0 then 0 else if hjd : j.1 ≤ d then v ⟨j.1 - 1, by omega⟩ else 0
theorem spdeZeroPadVec_def {d : ℕ} (v : Fin d → ℝ) : spdeZeroPadVec v = fun j ↦
    if hj0 : j.1 = 0 then 0 else if hjd : j.1 ≤ d then v ⟨j.1 - 1, by omega⟩ else 0 := by
  unfold spdeZeroPadVec; rfl
@[simp, grind =] theorem spdeZeroPadVec_zero {d : ℕ} (v : Fin d → ℝ) :
    spdeZeroPadVec v 0 = 0 := by simp [spdeZeroPadVec_def]
@[simp, grind =] theorem spdeZeroPadVec_last {d : ℕ} (v : Fin d → ℝ) :
    spdeZeroPadVec v ⟨d + 1, by omega⟩ = 0 := by simp [spdeZeroPadVec_def]
@[simp, grind =] theorem spdeZeroPadVec_succ {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    spdeZeroPadVec v ⟨i.1 + 1, by omega⟩ = v i := by
  simp [spdeZeroPadVec_def, show i.1 + 1 ≤ d by omega]
@[simp, grind =] theorem spdeInteriorVec_spdeZeroPadVec {d : ℕ} (v : Fin d → ℝ) :
    spdeInteriorVec (spdeZeroPadVec v) = v := by ext i; simp

/-- Discrete finite-difference elliptic operator `(L^d_t v)_i`. -/
def spdeDiscreteL (a₀ b₀ : ℝ) (a b c : ℝ≥0 → Ω → ℝ → ℝ) {d : ℕ} (t : ℝ≥0) (ω : Ω)
    (v : Fin (d + 2) → ℝ) (i : Fin d) : ℝ :=
  let h := spdeMeshStep a₀ b₀ d; let x := spdeMeshPoint a₀ b₀ d (i.1 + 1)
  (1 / 2 : ℝ) * a t ω x *
      ((v ⟨i.1 + 2, by omega⟩ - 2 * v ⟨i.1 + 1, by omega⟩ + v ⟨i.1, by omega⟩) / h ^ 2) +
    b t ω x * ((v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩) / h) + c t ω x * v ⟨i.1 + 1, by omega⟩
@[simp, grind =] theorem spdeDiscreteL_apply (a₀ b₀ : ℝ) (a b c : ℝ≥0 → Ω → ℝ → ℝ) {d : ℕ}
    (t : ℝ≥0) (ω : Ω) (v : Fin (d + 2) → ℝ) (i : Fin d) :
    spdeDiscreteL a₀ b₀ a b c t ω v i =
      let h := spdeMeshStep a₀ b₀ d; let x := spdeMeshPoint a₀ b₀ d (i.1 + 1)
      (1 / 2 : ℝ) * a t ω x *
          ((v ⟨i.1 + 2, by omega⟩ - 2 * v ⟨i.1 + 1, by omega⟩ + v ⟨i.1, by omega⟩) / h ^ 2) +
        b t ω x * ((v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩) / h) +
        c t ω x * v ⟨i.1 + 1, by omega⟩ := by unfold spdeDiscreteL; rfl

/-- Discrete finite-difference diffusion operator `(G^d_t v)_i`. -/
def spdeDiscreteG (a₀ b₀ : ℝ) (σ γ : ℝ≥0 → Ω → ℝ → ℝ) {d : ℕ} (t : ℝ≥0) (ω : Ω)
    (v : Fin (d + 2) → ℝ) (i : Fin d) : ℝ :=
  let h := spdeMeshStep a₀ b₀ d; let x := spdeMeshPoint a₀ b₀ d (i.1 + 1)
  σ t ω x * ((v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩) / h) + γ t ω x * v ⟨i.1 + 1, by omega⟩
@[simp, grind =] theorem spdeDiscreteG_apply (a₀ b₀ : ℝ) (σ γ : ℝ≥0 → Ω → ℝ → ℝ) {d : ℕ}
    (t : ℝ≥0) (ω : Ω) (v : Fin (d + 2) → ℝ) (i : Fin d) :
    spdeDiscreteG a₀ b₀ σ γ t ω v i =
      let h := spdeMeshStep a₀ b₀ d; let x := spdeMeshPoint a₀ b₀ d (i.1 + 1)
      σ t ω x * ((v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩) / h) +
        γ t ω x * v ⟨i.1 + 1, by omega⟩ := by unfold spdeDiscreteG; rfl

/-- Tridiagonal `(d × d)` drift matrix `A^d_t`. -/
def spdeDriftMatrix (a₀ b₀ : ℝ) (a b c : ℝ≥0 → Ω → ℝ → ℝ) {d : ℕ} (t : ℝ≥0) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    let h := spdeMeshStep a₀ b₀ d; let x := spdeMeshPoint a₀ b₀ d (i.1 + 1)
    if j.1 = i.1 then -a t ω x / h ^ 2 + b t ω x / h + c t ω x
    else if j.1 = i.1 + 1 then (1 / 2 : ℝ) * (a t ω x / h ^ 2)
    else if i.1 = j.1 + 1 then (1 / 2 : ℝ) * (a t ω x / h ^ 2) - b t ω x / h else 0
@[simp, grind =] theorem spdeDriftMatrix_apply (a₀ b₀ : ℝ) (a b c : ℝ≥0 → Ω → ℝ → ℝ) {d : ℕ}
    (t : ℝ≥0) (ω : Ω) (i j : Fin d) : spdeDriftMatrix a₀ b₀ a b c t ω i j =
      let h := spdeMeshStep a₀ b₀ d; let x := spdeMeshPoint a₀ b₀ d (i.1 + 1)
      if j.1 = i.1 then -a t ω x / h ^ 2 + b t ω x / h + c t ω x
      else if j.1 = i.1 + 1 then (1 / 2 : ℝ) * (a t ω x / h ^ 2)
      else if i.1 = j.1 + 1 then (1 / 2 : ℝ) * (a t ω x / h ^ 2) - b t ω x / h else 0 := by
  unfold spdeDriftMatrix; rfl

/-- Lower bidiagonal `(d × d)` diffusion matrix `B^d_t`. -/
def spdeDiffMatrix (a₀ b₀ : ℝ) (σ γ : ℝ≥0 → Ω → ℝ → ℝ) {d : ℕ} (t : ℝ≥0) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    let h := spdeMeshStep a₀ b₀ d; let x := spdeMeshPoint a₀ b₀ d (i.1 + 1)
    if j.1 = i.1 then σ t ω x / h + γ t ω x else if i.1 = j.1 + 1 then -σ t ω x / h else 0
@[simp, grind =] theorem spdeDiffMatrix_apply (a₀ b₀ : ℝ) (σ γ : ℝ≥0 → Ω → ℝ → ℝ) {d : ℕ}
    (t : ℝ≥0) (ω : Ω) (i j : Fin d) : spdeDiffMatrix a₀ b₀ σ γ t ω i j =
      let h := spdeMeshStep a₀ b₀ d; let x := spdeMeshPoint a₀ b₀ d (i.1 + 1)
      if j.1 = i.1 then σ t ω x / h + γ t ω x
      else if i.1 = j.1 + 1 then -σ t ω x / h else 0 := by unfold spdeDiffMatrix; rfl

private lemma sum_ite_fin_val (d k : ℕ) (f : Fin d → ℝ) :
    (∑ j : Fin d, if j.1 = k then f j else 0) = if hk : k < d then f ⟨k, hk⟩ else 0 := by
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin d)
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj)
      (fun hm ↦ absurd (Finset.mem_univ _) hm), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ j.isLt) hk

private lemma tridiag_row_mulVec {d : ℕ} {v : Fin (d + 2) → ℝ} (hv0 : v 0 = 0)
    (hvd : v ⟨d + 1, by omega⟩ = 0) (i : Fin d) (c0 cP cM : ℝ) :
    (∑ j : Fin d, (if j.1 = i.1 then c0 else if j.1 = i.1 + 1 then cP
      else if i.1 = j.1 + 1 then cM else 0) * spdeInteriorVec v j) =
      c0 * v ⟨i.1 + 1, by omega⟩ + cP * v ⟨i.1 + 2, by omega⟩ + cM * v ⟨i.1, by omega⟩ := by
  have hrow (j : Fin d) : (if j.1 = i.1 then c0 else if j.1 = i.1 + 1 then cP
      else if i.1 = j.1 + 1 then cM else 0) = (if j.1 = i.1 then c0 else 0) +
      (if j.1 = i.1 + 1 then cP else 0) + (if i.1 = j.1 + 1 then cM else 0) := by
    split_ifs <;> first | omega | ring
  simp_rw [hrow, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, sum_ite_fin_val]
  have s2 : (if hi : i.1 + 1 < d then cP * spdeInteriorVec v ⟨i.1 + 1, hi⟩ else 0) =
      cP * v ⟨i.1 + 2, by omega⟩ := by
    by_cases hi : i.1 + 1 < d
    · simp [hi]
    · simp [hi, show v ⟨i.1 + 2, by omega⟩ = 0 by
        simpa [Fin.ext_iff, show i.1 + 2 = d + 1 by omega] using hvd]
  have s3 : (∑ j : Fin d, if i.1 = j.1 + 1 then cM * spdeInteriorVec v j else 0) =
      cM * v ⟨i.1, by omega⟩ := by
    by_cases hi0 : 0 < i.1
    · simp_rw [show ∀ j : Fin d, (i.1 = j.1 + 1 ↔ j.1 = i.1 - 1) from fun _ ↦ by omega]
      rw [sum_ite_fin_val]; simp [show i.1 - 1 < d by omega, show i.1 - 1 + 1 = i.1 by omega]
    · rw [show v ⟨i.1, by omega⟩ = 0 by simpa [Fin.ext_iff, show i.1 = 0 by omega] using hv0,
        mul_zero]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  rw [s2, s3]; simp [i.isLt]

/-- Under homogeneous Dirichlet BC, `spdeDiscreteL` agrees with `spdeDriftMatrix *ᵥ`. -/
theorem spdeDiscreteL_eq_mulVec (a₀ b₀ : ℝ) (a b c : ℝ≥0 → Ω → ℝ → ℝ) {d : ℕ} (t : ℝ≥0) (ω : Ω)
    {v : Fin (d + 2) → ℝ} (hv0 : v 0 = 0) (hvd : v ⟨d + 1, by omega⟩ = 0) (i : Fin d) :
    spdeDiscreteL a₀ b₀ a b c t ω v i =
      (spdeDriftMatrix a₀ b₀ a b c t ω *ᵥ spdeInteriorVec v) i := by
  rw [Matrix.mulVec, dotProduct]; simp only [spdeDriftMatrix_apply]
  rw [tridiag_row_mulVec hv0 hvd i]; simp only [spdeDiscreteL_apply]; ring

/-- Under homogeneous Dirichlet BC, `spdeDiscreteG` agrees with `spdeDiffMatrix *ᵥ`. -/
theorem spdeDiscreteG_eq_mulVec (a₀ b₀ : ℝ) (σ γ : ℝ≥0 → Ω → ℝ → ℝ) {d : ℕ} (t : ℝ≥0) (ω : Ω)
    {v : Fin (d + 2) → ℝ} (hv0 : v 0 = 0) (hvd : v ⟨d + 1, by omega⟩ = 0) (i : Fin d) :
    spdeDiscreteG a₀ b₀ σ γ t ω v i = (spdeDiffMatrix a₀ b₀ σ γ t ω *ᵥ spdeInteriorVec v) i := by
  let x := spdeMeshPoint a₀ b₀ d (i.1 + 1); let h := spdeMeshStep a₀ b₀ d
  rw [Matrix.mulVec, dotProduct]
  have hrow (j : Fin d) : spdeDiffMatrix a₀ b₀ σ γ t ω i j =
      if j.1 = i.1 then σ t ω x / h + γ t ω x else if j.1 = i.1 + 1 then (0 : ℝ)
      else if i.1 = j.1 + 1 then -σ t ω x / h else 0 := by
    simp only [spdeDiffMatrix_apply]; split_ifs <;> first | omega | rfl
  simp_rw [hrow]; rw [tridiag_row_mulVec hv0 hvd i]; simp only [spdeDiscreteG_apply]; ring

/-- Predictable diffusion integrand `1_{[0, T]}(s) • B_pred(s) *ᵥ v_{s-}` for vector SDEs. -/
def vecRealDiffIntegrand (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) {d : ℕ}
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (v : ℝ≥0 → Ω → Fin d → ℝ) (s : ℝ≥0) (ω : Ω) :
    Fin d → ℝ :=
  if s ≤ T then progToPredMatrix ℱ B s ω *ᵥ predictableLeftSample (fun u ω' ↦ v (min u T) ω') s ω
  else 0
@[simp, grind =] theorem vecRealDiffIntegrand_apply (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) {d : ℕ}
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (v : ℝ≥0 → Ω → Fin d → ℝ) (s : ℝ≥0) (ω : Ω)
    (i : Fin d) : vecRealDiffIntegrand ℱ T B v s ω i = if s ≤ T then
      (progToPredMatrix ℱ B s ω *ᵥ predictableLeftSample (fun u ω' ↦ v (min u T) ω') s ω) i
    else 0 := by unfold vecRealDiffIntegrand; split_ifs <;> rfl

/-- Predictable diffusion integrand for `\label{eq:SPDE_discrete}` on `[0, T]`. -/
def spdeDiscreteDiffIntegrand (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (a₀ b₀ : ℝ)
    (σ γ : ℝ≥0 → Ω → ℝ → ℝ) {d : ℕ} (u : ℝ≥0 → Ω → Fin (d + 2) → ℝ) (s : ℝ≥0) (ω : Ω) :
    Fin d → ℝ :=
  if s ≤ T then fun i : Fin d ↦
    let h := spdeMeshStep a₀ b₀ d; let x := spdeMeshPoint a₀ b₀ d (i.1 + 1)
    let uPred := predictableLeftSample (fun r ω' ↦ u (min r T) ω') s ω
    progToPredReal ℱ (fun r ω' ↦ σ r ω' x) s ω *
        ((uPred ⟨i.1 + 1, by omega⟩ - uPred ⟨i.1, by omega⟩) / h) +
      progToPredReal ℱ (fun r ω' ↦ γ r ω' x) s ω * uPred ⟨i.1 + 1, by omega⟩
  else 0
@[simp, grind =] theorem spdeDiscreteDiffIntegrand_apply (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (a₀ b₀ : ℝ) (σ γ : ℝ≥0 → Ω → ℝ → ℝ) {d : ℕ} (u : ℝ≥0 → Ω → Fin (d + 2) → ℝ) (s : ℝ≥0) (ω : Ω)
    (i : Fin d) : spdeDiscreteDiffIntegrand ℱ T a₀ b₀ σ γ u s ω i = if s ≤ T then
      let h := spdeMeshStep a₀ b₀ d; let x := spdeMeshPoint a₀ b₀ d (i.1 + 1)
      let uPred := predictableLeftSample (fun r ω' ↦ u (min r T) ω') s ω
      progToPredReal ℱ (fun r ω' ↦ σ r ω' x) s ω *
          ((uPred ⟨i.1 + 1, by omega⟩ - uPred ⟨i.1, by omega⟩) / h) +
        progToPredReal ℱ (fun r ω' ↦ γ r ω' x) s ω * uPred ⟨i.1 + 1, by omega⟩
    else 0 := by unfold spdeDiscreteDiffIntegrand; split_ifs <;> rfl

/-- Strong solution on `[0, T]` to `\label{eq:SPDE_discrete}` with Dirichlet BC `\label{ae10}`. -/
structure IsDiscreteSPDESolution (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) (a₀ b₀ : ℝ) (a b c σ γ : ℝ≥0 → Ω → ℝ → ℝ)
    {d : ℕ} (φ : Ω → Fin (d + 2) → ℝ) (u : ℝ≥0 → Ω → Fin (d + 2) → ℝ) : Prop where
  adapted_on : ∀ t ≤ T, Measurable[ℱ t] (u t)
  ae_continuousOn : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ spdeInteriorVec (u t ω)) (Icc 0 T)
  boundary_zero : ∀ᵐ ω ∂P, ∀ t ∈ Ioc 0 T, u t ω 0 = 0 ∧ u t ω ⟨d + 1, by omega⟩ = 0
  ae_integral_eq : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : Fin d,
    u t ω ⟨i.1 + 1, by omega⟩ = φ ω ⟨i.1 + 1, by omega⟩ +
      ∫ s in Ioc 0 t, spdeDiscreteL a₀ b₀ a b c s ω (u s ω) i ∂nnvolume +
      hW.localItoIntegral (fun s ω' ↦ spdeDiscreteDiffIntegrand ℱ T a₀ b₀ σ γ u s ω' i) t ω

/-- Strong solution on `[0, T]` to the vector linear Itô SDE `\label{eq:linear_SDE_SPDE}`:
`dv_t = A_t v_t dt + B_t v_t dW_t, v_0 = phi0`. -/
structure IsVecLinearSDESolution (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) {d : ℕ}
    (A B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (phi0 : Ω → Fin d → ℝ)
    (v : ℝ≥0 → Ω → Fin d → ℝ) : Prop where
  adapted_on : ∀ t ≤ T, Measurable[ℱ t] (v t)
  ae_continuousOn : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ v t ω) (Icc 0 T)
  ae_integral_eq : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : Fin d,
    v t ω i = phi0 ω i + ∫ s in Ioc 0 t, (A s ω *ᵥ v s ω) i ∂nnvolume +
      hW.localItoIntegral (fun s ω' ↦ vecRealDiffIntegrand ℱ T B v s ω' i) t ω

/-- Embed a single filtered real pre-Brownian motion `W` as a `Fin 1`-indexed independent
filtered pre-Brownian motion. -/
theorem isFilteredIndepPreBrownian_finOne (hW : IsFilteredPreBrownianReal ℱ W P) :
    IsFilteredIndepPreBrownian ℱ (fun _ : Fin 1 ↦ W) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨this, fun _ ↦ hW.toIsPreBrownianReal, fun _ ↦ hW.adapted, fun s t hst ↦ ⟨?_, ?_⟩⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S f _
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨x, hx⟩; · simp
    have hS : S = {0} := by
      ext u; fin_cases u; simp [show (0 : Fin 1) ∈ S by fin_cases x; exact hx]
    subst hS; simp only [Finset.mem_singleton, Finset.prod_singleton]; congr 1; ext ω; simp
  · refine indep_of_indep_of_le_left (hW.indep_sub hst) fun A ⟨E, hE, hAE⟩ ↦
      ⟨(fun x _ ↦ x : ℝ → Fin 1 → ℝ) ⁻¹' E, (Measurable.of_eval fun _ ↦ measurable_id) hE, hAE⟩

private lemma cont_cap {E : Type*} [TopologicalSpace E] {T : ℝ≥0} {v : ℝ≥0 → E}
    (hv : ContinuousOn v (Icc 0 T)) : Continuous (fun r : ℝ≥0 ↦ v (min r T)) :=
  hv.comp_continuous (continuous_id.min continuous_const) fun r ↦ ⟨zero_le, min_le_right r T⟩

private lemma isStronglyPredictable_const_initial {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ 0] ξ) :
    IsStronglyPredictable ℱ (fun _ ω ↦ ξ ω) :=
  StronglyAdapted.isStronglyPredictable_of_continuous
    (fun t ↦ hξ.mono (ℱ.mono (bot_le : 0 ≤ t))) fun _ ↦ continuous_const
private lemma locallyBrownianIntegrable_mul_initial {H : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H) (hξ : StronglyMeasurable[ℱ 0] ξ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ ξ ω * H s ω) :=
  ⟨(isStronglyPredictable_const_initial hξ).mul hH.isStronglyPredictable,
    hH.ae_memLp.mono fun ω hω T ↦ (hω T).const_mul (ξ ω)⟩
private lemma brownianIntegrable_mul_bdd_initial {H : ℝ≥0 → Ω → ℝ} {a : Ω → ℝ}
    (ha : StronglyMeasurable[ℱ 0] a) {K : ℝ} (hK : 0 ≤ K) (hbd : ∀ ω, |a ω| ≤ K)
    (hH : BrownianIntegrable ℱ P H) : BrownianIntegrable ℱ P (fun s ω ↦ a ω * H s ω) :=
  have hp := (isStronglyPredictable_const_initial ha).mul hH.isStronglyPredictable
  ⟨hp, fun S ↦ ((hH.memLp S).const_mul K).mono
    (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ by
      change |a p.2 * H p.1 p.2| ≤ |K * H p.1 p.2|; rw [abs_mul, abs_mul, abs_of_nonneg hK]
      exact mul_le_mul_of_nonneg_right (hbd p.2) (abs_nonneg _))⟩
private lemma localItoIntegral_mul_initial_indist {H : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) (hξ : StronglyMeasurable[ℱ 0] ξ) :
    hW.localItoIntegral (fun s ω ↦ ξ ω * H s ω) ≡ᵐ[P]
      fun t ω ↦ ξ ω * hW.localItoIntegral H t ω := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hHξ := locallyBrownianIntegrable_mul_initial hH hξ
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_localItoIntegral hc hHξ)
    ((hW.ae_continuous_localItoIntegral hc hH).mono fun ω hω ↦
      show Continuous (fun t ↦ ξ ω * hW.localItoIntegral H t ω) from continuous_const.mul hω)]
  intro t; obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  let Hm (m : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ m ω then H s ω else 0
  let ξn (n : ℕ) (ω : Ω) : ℝ := {ω' | |ξ ω'| ≤ (n : ℝ)}.indicator ξ ω
  have hξn_sm (n : ℕ) : StronglyMeasurable[ℱ 0] (ξn n) :=
    hξ.indicator (measurableSet_le hξ.norm.measurable measurable_const)
  have hξn_bd (n : ℕ) (ω : Ω) : |ξn n ω| ≤ (n : ℝ) := by
    dsimp only [ξn]; rw [Set.indicator_apply]; split_ifs with h; exacts [h, by simp]
  have hae_mul (m n : ℕ) : hW.itoIntegral (fun s ω ↦ ξn n ω * Hm m s ω) t =ᵐ[P]
      fun ω ↦ ξn n ω * hW.itoIntegral (Hm m) t ω := by
    have haH := brownianIntegrable_mul_bdd_initial (hξn_sm n) n.cast_nonneg (hξn_bd n) (hτ_bi m)
    have hbi :=
      brownianIntegrable_indicator_Ioc_mul t (hξn_sm n) n.cast_nonneg (hξn_bd n) (hτ_bi m)
    filter_upwards [hW.itoIntegral_indicator_Ioc_mul_ae_eq hc zero_le le_rfl (hξn_sm n)
        n.cast_nonneg (hξn_bd n) (hτ_bi m) (T := t),
      (hW.localItoIntegral_eq_itoIntegral_indist hc hbi).ae_eq_eval t,
      (hW.localItoIntegral_eq_itoIntegral_indist hc haH).ae_eq_eval t,
      (hW.localItoIntegral_sub_indist hc hbi.locallyBrownianIntegrable
        haH.locallyBrownianIntegrable).ae_eq_eval t,
      hW.localItoIntegral_eq_zero_on_event_ae hc
        (hbi.locallyBrownianIntegrable.sub haH.locallyBrownianIntegrable) t,
      hW.itoIntegral_zero_ae_eq hc (hτ_bi m)] with ω h1 hl1 hl2 hsub h0 hz
    have := h0 fun s hs ↦ by simp [Pi.sub_apply, indicator_of_mem hs]
    simp only [Pi.sub_apply, Pi.zero_apply] at hsub hz; rw [h1, hz, sub_zero] at hl1; linarith
  filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦
    hW.localItoIntegral_eq_itoIntegral_on_event_ae hc hHξ
      (brownianIntegrable_mul_bdd_initial (hξn_sm n) n.cast_nonneg (hξn_bd n) (hτ_bi m)) t,
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦ hae_mul m n, ae_all_iff.mpr fun m ↦
    (hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH (hτ_loc.isStoppingTime m)
      (hτ_bi m)).ae_eq_eval t] with ω htop hev hmul hstop
  obtain ⟨m, hm⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  obtain ⟨n, hn⟩ := exists_nat_ge |ξ ω|; have hξ_eq : ξn n ω = ξ ω := indicator_of_mem hn _
  have h1 := hev m n fun s hs ↦ by
    rw [hξ_eq]; exact congrArg (ξ ω * ·) (ite_eq_left_iff.mpr
      fun h ↦ absurd ((WithTop.coe_le_coe.mpr hs.2).trans hm.le) h).symm
  have h3 := hstop m; rw [stoppedProcess_eq_of_le hm.le] at h3; rw [h1, hmul m n, hξ_eq, ← h3]
private lemma localItoIntegral_finset_sum_indist {ι : Type*}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (S : Finset ι) (H : ι → ℝ≥0 → Ω → ℝ) (hH : ∀ i ∈ S, LocallyBrownianIntegrable ℱ P (H i)) :
    hW.localItoIntegral (fun s ω ↦ ∑ i ∈ S, H i s ω) ≡ᵐ[P]
      fun t ω ↦ ∑ i ∈ S, hW.localItoIntegral (H i) t ω := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact hW.localItoIntegral_zero_indist hc
  | insert a S ha ih =>
    have hHS : ∀ i ∈ S, LocallyBrownianIntegrable ℱ P (H i) :=
      fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
    have hsum : LocallyBrownianIntegrable ℱ P (fun s ω ↦ ∑ i ∈ S, H i s ω) :=
      ⟨by let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
          exact Finset.stronglyMeasurable_fun_sum S fun i hi ↦ (hHS i hi).isStronglyPredictable,
        ((ae_ball_iff S.countable_toSet).mpr fun i hi ↦ (hHS i hi).ae_memLp).mono
          fun ω hω T ↦ memLp_finsetSum S fun i hi ↦ hω i hi T⟩
    filter_upwards [hW.localItoIntegral_add_indist hc (hH a (Finset.mem_insert_self a S)) hsum,
      ih hHS] with ω h1 h2 t
    rw [show (fun s ω ↦ ∑ i ∈ insert a S, H i s ω) = H a + fun s ω ↦ ∑ i ∈ S, H i s ω from
      funext₂ fun _ _ ↦ Finset.sum_insert ha, h1 t, Pi.add_apply, Pi.add_apply, h2 t,
      Finset.sum_insert ha]
private lemma locallyBrownianIntegrable_of_ite_le_T (T : ℝ≥0) {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H) (hH_zero : ∀ s > T, ∀ ω, H s ω = 0)
    (hH_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ H s ω ^ 2) (Ioc 0 T) nnvolume) :
    LocallyBrownianIntegrable ℱ P H := by
  refine ⟨hH_pred, hH_int.mono fun ω hω S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  refine (memLp_two_iff_integrable_sq ((hH_pred.mono ℱ.predictable_le_prod).measurable.comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr
    ((hω.integrable_indicator measurableSet_Ioc).integrableOn.congr_fun
      (g := fun s ↦ H s ω ^ 2) (fun s (hs : s ∈ Ioc 0 S) ↦ ?_) measurableSet_Ioc)
  by_cases h : s ≤ T
  · exact Set.indicator_of_mem (s := Ioc 0 T) ⟨hs.1, h⟩ _
  · exact (Set.indicator_of_notMem (s := Ioc 0 T) (fun hm ↦ h hm.2) _).trans
      (by dsimp only; rw [hH_zero s (lt_of_not_ge h) ω, sq, mul_zero])
private lemma isStronglyPredictable_spdeDiscreteDiffIntegrand (T : ℝ≥0) (a₀ b₀ : ℝ)
    (σ γ : ℝ≥0 → Ω → ℝ → ℝ) {d : ℕ} {u : ℝ≥0 → Ω → Fin (d + 2) → ℝ}
    (had : ∀ t ≤ T, Measurable[ℱ t] (u t))
    (hσ : ∀ i : Fin d,
      IsStronglyProgressive ℱ (fun t ω ↦ σ t ω (spdeMeshPoint a₀ b₀ d (i.1 + 1))))
    (hγ : ∀ i : Fin d,
      IsStronglyProgressive ℱ (fun t ω ↦ γ t ω (spdeMeshPoint a₀ b₀ d (i.1 + 1)))) (i : Fin d) :
    IsStronglyPredictable ℱ (fun s ω ↦ spdeDiscreteDiffIntegrand ℱ T a₀ b₀ σ γ u s ω i) := by
  have hcoord (k : Fin (d + 2)) :
      IsStronglyPredictable ℱ (fun s ω ↦ predictableLeftSample (fun r ↦ u (min r T)) s ω k) :=
    (continuous_apply k).comp_stronglyMeasurable
      (isStronglyPredictable_predictableLeftSample fun r ↦ ((had (min r T) (min_le_right r T)).mono
        (ℱ.mono (min_le_left r T)) le_rfl).stronglyMeasurable)
  have hdiff : IsStronglyPredictable ℱ (fun s ω ↦
      (predictableLeftSample (fun r ↦ u (min r T)) s ω ⟨i.1 + 1, by omega⟩ -
        predictableLeftSample (fun r ↦ u (min r T)) s ω ⟨i.1, by omega⟩) /
        spdeMeshStep a₀ b₀ d) :=
    (continuous_id.div_const (spdeMeshStep a₀ b₀ d)).comp_stronglyMeasurable
      ((hcoord ⟨i.1 + 1, by omega⟩).sub (hcoord ⟨i.1, by omega⟩))
  simp_rw [spdeDiscreteDiffIntegrand_apply]
  exact isStronglyPredictable_ite_le_const T
    (((isStronglyPredictable_progToPredReal (hσ i)).mul hdiff).add
      ((isStronglyPredictable_progToPredReal (hγ i)).mul (hcoord ⟨i.1 + 1, by omega⟩)))
private lemma isStronglyPredictable_vecRealDiffIntegrand (T : ℝ≥0) {d : ℕ}
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) {v : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsProgressive ℱ B)
    (had : ∀ t ≤ T, Measurable[ℱ t] (v t)) (i : Fin d) :
    IsStronglyPredictable ℱ (fun s ω ↦ vecRealDiffIntegrand ℱ T B v s ω i) := by
  have hvPred := isStronglyPredictable_predictableLeftSample fun r ↦
    ((had (min r T) (min_le_right r T)).mono (ℱ.mono (min_le_left r T)) le_rfl).stronglyMeasurable
  have hcont : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦ (p.1 *ᵥ p.2) i) :=
    continuous_finsetSum Finset.univ fun j _ ↦ ((continuous_apply j).comp
      ((continuous_apply i).comp continuous_fst)).mul ((continuous_apply j).comp continuous_snd)
  simp_rw [vecRealDiffIntegrand_apply]
  exact isStronglyPredictable_ite_le_const T
    (hcont.comp_stronglyMeasurable ((isStronglyPredictable_progToPredMatrix hB).prodMk hvPred))
private lemma isProgressive_spdeDiffMatrix (a₀ b₀ : ℝ) (σ γ : ℝ≥0 → Ω → ℝ → ℝ) {d : ℕ}
    (hσ : ∀ i : Fin d,
      IsStronglyProgressive ℱ (fun t ω ↦ σ t ω (spdeMeshPoint a₀ b₀ d (i.1 + 1))))
    (hγ : ∀ i : Fin d,
      IsStronglyProgressive ℱ (fun t ω ↦ γ t ω (spdeMeshPoint a₀ b₀ d (i.1 + 1)))) :
    IsProgressive ℱ (spdeDiffMatrix a₀ b₀ σ γ (d := d)) := fun t ↦ by
  let : MeasurableSpace Ω := ℱ t
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [spdeDiffMatrix_apply]; split_ifs
  · exact (((continuous_id.div_const _).comp_stronglyMeasurable (hσ i t)).add (hγ i t)).measurable
  · exact ((continuous_id.div_const _).comp_stronglyMeasurable (hσ i t).neg).measurable
  · exact measurable_const
private lemma aemeasurable_of_isStronglyProgressive (T : ℝ≥0) {f : ℝ≥0 → Ω → ℝ}
    (hf : IsStronglyProgressive ℱ f) (ω : Ω) :
    AEStronglyMeasurable (fun s ↦ f s ω) (nnvolume.restrict (Ioc 0 T)) :=
  (((hf T).measurable.comp (((measurable_id.min (measurable_const (a := T))).subtype_mk
    (h := fun _ ↦ min_le_right _ _)).prodMk (measurable_const (a := ω))))
    |>.stronglyMeasurable.aestronglyMeasurable).congr
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by simp [hs.2])
private lemma locallyBrownianIntegrable_vecRealDiffIntegrand_of_entries {T : ℝ≥0} {d : ℕ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {v : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsProgressive ℱ B)
    (hB_int : ∀ i j : Fin d, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ B s ω i j ^ 2) (Ioc 0 T) nnvolume)
    (had : ∀ t ≤ T, Measurable[ℱ t] (v t))
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ v t ω) (Icc 0 T)) (i : Fin d) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ vecRealDiffIntegrand ℱ T B v s ω i) := by
  refine locallyBrownianIntegrable_of_ite_le_T T
    (isStronglyPredictable_vecRealDiffIntegrand T B hB had i)
    (fun s hs ω ↦ by simp [vecRealDiffIntegrand_apply, not_le.mpr hs]) ?_
  filter_upwards [hcont, ae_all_iff.mpr fun j ↦ hB_int i j] with ω hcω hBij
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcω
  refine ((integrable_finsetSum Finset.univ fun j _ ↦ hBij j).const_mul ((d : ℝ) * M ^ 2)).mono'
    ((((isStronglyPredictable_vecRealDiffIntegrand T B hB had i).mono
      ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)).pow_const 2
      |>.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_all_iff.mpr fun j : Fin d ↦
    ((progToPredMatrix_ae_eq_time hB ω).mono fun s hs ↦ congrArg (fun M ↦ M i j) hs).filter_mono
      (ae_mono Measure.restrict_le_self)] with s hs hBs
  rw [vecRealDiffIntegrand_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hs.2 h),
    predictableLeftSample_eq_of_continuous (cont_cap hcω) s, min_eq_left hs.2,
    Real.norm_of_nonneg (sq_nonneg _), Matrix.mulVec, dotProduct,
    Finset.sum_congr rfl fun j _ ↦ by rw [hBs j]]
  have hvs_sq : ∑ j : Fin d, v s ω j ^ 2 ≤ (d : ℝ) * M ^ 2 := (Finset.sum_le_sum fun j _ ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_pi_norm (v s ω) j).trans (hM s ⟨zero_le, hs.2⟩)) 2).trans_eq (by simp)
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans <|
    (mul_le_mul_of_nonneg_left hvs_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq
      (mul_comm _ _)

/-- Equivalence (`\label{eq:SPDE_discrete}` + `\label{ae10}` ↔ `\label{eq:linear_SDE_SPDE}`)
between a Dirichlet discrete SPDE solution and a vector linear SDE solution. -/
theorem isDiscreteSPDESolution_iff_vecLinearSDE (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (T : ℝ≥0) (a₀ b₀ : ℝ)
    (a b c σ γ : ℝ≥0 → Ω → ℝ → ℝ) {d : ℕ} (φ₀ : Ω → Fin (d + 2) → ℝ)
    (u : ℝ≥0 → Ω → Fin (d + 2) → ℝ) (had : ∀ t ≤ T, Measurable[ℱ t] (u t))
    (hbc : ∀ᵐ ω ∂P, ∀ t ∈ Ioc 0 T, u t ω 0 = 0 ∧ u t ω ⟨d + 1, by omega⟩ = 0)
    (hσ : ∀ i : Fin d,
      IsStronglyProgressive ℱ (fun t ω ↦ σ t ω (spdeMeshPoint a₀ b₀ d (i.1 + 1))))
    (hγ : ∀ i : Fin d,
      IsStronglyProgressive ℱ (fun t ω ↦ γ t ω (spdeMeshPoint a₀ b₀ d (i.1 + 1))))
    (hσ_int : ∀ i : Fin d, ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ σ s ω (spdeMeshPoint a₀ b₀ d (i.1 + 1)) ^ 2) (Ioc 0 T) nnvolume)
    (hγ_int : ∀ i : Fin d, ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ γ s ω (spdeMeshPoint a₀ b₀ d (i.1 + 1)) ^ 2) (Ioc 0 T) nnvolume) :
    IsDiscreteSPDESolution ℱ P hW T a₀ b₀ a b c σ γ φ₀ u ↔
      IsVecLinearSDESolution ℱ P hW T (spdeDriftMatrix a₀ b₀ a b c)
        (spdeDiffMatrix a₀ b₀ σ γ) (fun ω ↦ spdeInteriorVec (φ₀ ω))
        (fun t ω ↦ spdeInteriorVec (u t ω)) := by
  classical
  have hB_prog := isProgressive_spdeDiffMatrix a₀ b₀ σ γ hσ hγ
  have hB_int (i j : Fin d) : ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ spdeDiffMatrix a₀ b₀ σ γ s ω i j ^ 2) (Ioc 0 T) nnvolume := by
    let x := spdeMeshPoint a₀ b₀ d (i.1 + 1); let h := spdeMeshStep a₀ b₀ d
    have hBij_sm : IsStronglyProgressive ℱ (fun t ω' ↦ spdeDiffMatrix a₀ b₀ σ γ t ω' i j) :=
      fun t ↦ ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        (hB_prog t))).stronglyMeasurable
    filter_upwards [hσ_int i, hγ_int i] with ω hσω hγω
    refine ((by simp_rw [div_pow]; exact (hσω.div_const _).const_mul 2 :
        IntegrableOn (fun s ↦ 2 * (σ s ω x / h) ^ 2) (Ioc 0 T) nnvolume).add
      (hγω.const_mul 2)).mono' ((aemeasurable_of_isStronglyProgressive T hBij_sm ω).pow 2)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), spdeDiffMatrix_apply]
    change (_ : ℝ) ^ 2 ≤ 2 * (σ s ω x / h) ^ 2 + 2 * γ s ω x ^ 2; split_ifs
    · nlinarith [sq_nonneg (σ s ω x / h - γ s ω x)]
    · rw [neg_div, neg_sq]; nlinarith [sq_nonneg (σ s ω x / h), sq_nonneg (γ s ω x)]
    · nlinarith [sq_nonneg (σ s ω x / h), sq_nonneg (γ s ω x)]
  have hpad_cont : Continuous (spdeZeroPadVec (d := d)) := continuous_pi fun j ↦ by
    simp only [spdeZeroPadVec_def]
    split_ifs <;> first | exact continuous_const | exact continuous_apply _
  have hito_eq (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ spdeInteriorVec (u t ω)) (Icc 0 T))
      (i : Fin d) :
      hW.localItoIntegral (fun s ω' ↦ spdeDiscreteDiffIntegrand ℱ T a₀ b₀ σ γ u s ω' i) ≡ᵐ[P]
        hW.localItoIntegral (fun s ω' ↦ vecRealDiffIntegrand ℱ T (spdeDiffMatrix a₀ b₀ σ γ)
          (fun t ω'' ↦ spdeInteriorVec (u t ω'')) s ω' i) := by
    refine (hW.localItoIntegral_congr_indist hc
      (locallyBrownianIntegrable_vecRealDiffIntegrand_of_entries hB_prog hB_int (fun t ht ↦ by
        let : MeasurableSpace Ω := ℱ t
        exact measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply _).comp (had t ht)) hcont i)
      (isStronglyPredictable_spdeDiscreteDiffIntegrand T a₀ b₀ σ γ had hσ hγ i) fun S ↦ ?_).symm
    filter_upwards [hcont, hbc] with ω hcω hbcω
    have hpad_eq (r : ℝ≥0) (hr : 0 < r) (hrT : r ≤ T) :
        u r ω = spdeZeroPadVec (spdeInteriorVec (u r ω)) := by
      ext k; by_cases hk0 : k.1 = 0
      · rw [show k = 0 from Fin.ext hk0, spdeZeroPadVec_zero, (hbcω r ⟨hr, hrT⟩).1]
      · by_cases hkd : k.1 = d + 1
        · rw [show k = ⟨d + 1, by omega⟩ from Fin.ext hkd, spdeZeroPadVec_last,
            (hbcω r ⟨hr, hrT⟩).2]
        · let k' : Fin d := ⟨k.1 - 1, by omega⟩
          rw [show k = ⟨k'.1 + 1, by omega⟩ from Fin.ext (by dsimp [k']; omega),
            spdeZeroPadVec_succ, spdeInteriorVec_apply]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (progToPredMatrix_ae_eq_time hB_prog ω).filter_mono (ae_mono Measure.restrict_le_self),
      (progToPredReal_ae_eq_time (hσ i) ω).filter_mono (ae_mono Measure.restrict_le_self),
      (progToPredReal_ae_eq_time (hγ i) ω).filter_mono (ae_mono Measure.restrict_le_self)]
      with s hs hBs hσs hγs
    by_cases hsT : s ≤ T
    · have hc_u : ContinuousWithinAt (fun r : ℝ≥0 ↦ u (min r T) ω) (Iic s) s :=
        ((hpad_cont.comp (cont_cap hcω)).continuousAt.continuousWithinAt).congr_of_eventuallyEq
          (Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs.1)) fun r hr ↦
            hpad_eq (min r T) (lt_min hr (hs.1.trans_le hsT)) (min_le_right r T))
          (hpad_eq (min s T) (lt_min hs.1 (hs.1.trans_le hsT)) (min_le_right s T))
      rw [vecRealDiffIntegrand_apply, spdeDiscreteDiffIntegrand_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd hsT h), ite_eq_left_iff.mpr (fun h ↦ absurd hsT h),
        predictableLeftSample_eq_of_continuous (cont_cap hcω) s,
        predictableLeftSample_eq_of_continuousWithinAt hc_u, min_eq_left hsT]
      dsimp only; rw [hBs, hσs, hγs]
      exact (spdeDiscreteG_eq_mulVec a₀ b₀ σ γ s ω
        (hbcω s ⟨hs.1, hsT⟩).1 (hbcω s ⟨hs.1, hsT⟩).2 i).symm
    · simp [vecRealDiffIntegrand_apply, spdeDiscreteDiffIntegrand_apply, hsT]
  have hint_L {ω : Ω} (hbcω : ∀ t ∈ Ioc 0 T, u t ω 0 = 0 ∧ u t ω ⟨d + 1, by omega⟩ = 0)
      {t : ℝ≥0} (ht : t ≤ T) (i : Fin d) :
      ∫ s in Ioc 0 t, spdeDiscreteL a₀ b₀ a b c s ω (u s ω) i ∂nnvolume = ∫ s in Ioc 0 t,
        (spdeDriftMatrix a₀ b₀ a b c s ω *ᵥ spdeInteriorVec (u s ω)) i ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ spdeDiscreteL_eq_mulVec a₀ b₀ a b c s ω
      (hbcω s ⟨hs.1, hs.2.trans ht⟩).1 (hbcω s ⟨hs.1, hs.2.trans ht⟩).2 i
  refine ⟨fun hu ↦ ⟨fun t ht ↦ by
      let : MeasurableSpace Ω := ℱ t
      exact measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).comp (had t ht),
    hu.ae_continuousOn, ?_⟩, fun hv ↦ ⟨had, hv.ae_continuousOn, hbc, ?_⟩⟩
  · filter_upwards [hu.ae_integral_eq, hbc, ae_all_iff.mpr (hito_eq hu.ae_continuousOn)]
      with ω hint hbcω hito t ht i
    rw [spdeInteriorVec_apply, hint t ht i, hito i t, hint_L hbcω ht i]; rfl
  · filter_upwards [hv.ae_integral_eq, hbc, ae_all_iff.mpr (hito_eq hv.ae_continuousOn)]
      with ω hint hbcω hito t ht i
    have heq := hint t ht i; rw [spdeInteriorVec_apply] at heq
    rw [heq, ← hito i t, hint_L hbcω ht i]; rfl

/-- Corollary of `isDiscreteSPDESolution_iff_vecLinearSDE` for zero-padded processes. -/
theorem isDiscreteSPDESolution_zeroPad_iff_vecLinearSDE (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (T : ℝ≥0) (a₀ b₀ : ℝ)
    (a b c σ γ : ℝ≥0 → Ω → ℝ → ℝ) {d : ℕ} (phi0 : Ω → Fin d → ℝ) (v : ℝ≥0 → Ω → Fin d → ℝ)
    (had : ∀ t ≤ T, Measurable[ℱ t] (v t))
    (hσ : ∀ i : Fin d,
      IsStronglyProgressive ℱ (fun t ω ↦ σ t ω (spdeMeshPoint a₀ b₀ d (i.1 + 1))))
    (hγ : ∀ i : Fin d,
      IsStronglyProgressive ℱ (fun t ω ↦ γ t ω (spdeMeshPoint a₀ b₀ d (i.1 + 1))))
    (hσ_int : ∀ i : Fin d, ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ σ s ω (spdeMeshPoint a₀ b₀ d (i.1 + 1)) ^ 2) (Ioc 0 T) nnvolume)
    (hγ_int : ∀ i : Fin d, ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ γ s ω (spdeMeshPoint a₀ b₀ d (i.1 + 1)) ^ 2) (Ioc 0 T) nnvolume) :
    IsDiscreteSPDESolution ℱ P hW T a₀ b₀ a b c σ γ (fun ω ↦ spdeZeroPadVec (phi0 ω))
        (fun t ω ↦ spdeZeroPadVec (v t ω)) ↔
      IsVecLinearSDESolution ℱ P hW T (spdeDriftMatrix a₀ b₀ a b c)
        (spdeDiffMatrix a₀ b₀ σ γ) phi0 v := by
  have had_pad : ∀ t ≤ T, Measurable[ℱ t] (fun ω ↦ spdeZeroPadVec (v t ω)) := fun t ht ↦ by
    let : MeasurableSpace Ω := ℱ t
    exact measurable_pi_iff.mpr fun j ↦ by
      simp only [spdeZeroPadVec_def]
      split_ifs <;> first | exact measurable_const | exact (measurable_pi_apply _).comp (had t ht)
  simpa only [spdeInteriorVec_spdeZeroPadVec] using isDiscreteSPDESolution_iff_vecLinearSDE
    hW hc T a₀ b₀ a b c σ γ (fun ω ↦ spdeZeroPadVec (phi0 ω)) (fun t ω ↦ spdeZeroPadVec (v t ω))
    had_pad (.of_forall fun _ _ _ ↦ ⟨spdeZeroPadVec_zero _, spdeZeroPadVec_last _⟩)
    hσ hγ hσ_int hγ_int

private lemma locallyBrownianIntegrable_realDiffIntegrand [IsProbabilityMeasure P] {T : ℝ≥0}
    {d q : ℕ} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    {X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hX_ad : ∀ t ≤ T, Measurable[ℱ t] (X t))
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc 0 T)) (j : Fin q) (r c : Fin d) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ realDiffIntegrand ℱ T A X j s ω r c) := by
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ realDiffIntegrand ℱ T A X j s ω r c) := by
    simp_rw [realDiffIntegrand_apply]
    exact isStronglyPredictable_ite_le_const T
      (((continuous_apply c).comp ((continuous_apply r).comp
        (continuous_mul (M := Matrix (Fin d) (Fin d) ℝ)))).comp_stronglyMeasurable
      ((isStronglyPredictable_progToPredMatrix (isBoundedProgMatrixProcess_def ℱ P T (A j) ▸
        hA j).1).prodMk (isStronglyPredictable_predictableLeftSample fun u ↦ ((hX_ad (min u T)
        (min_le_right u T)).mono (ℱ.mono (min_le_left u T)) le_rfl).stronglyMeasurable)))
  refine ⟨hpred, ?_⟩
  filter_upwards [hX_cont, ae_progToPred_eq_clamped_and_self (hA j)] with ω hcX hAeq S
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((cont_cap hcX).continuousOn (s := Icc 0 T))
  have := isFiniteMeasure_nnvolume_Ioc S; rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  refine (memLp_top_of_bound (((hpred.mono ℱ.predictable_le_prod).measurable.comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (procFrobSupNorm P T (A j) * M) ?_).mono_exponent le_top
  rw [ae_restrict_iff' measurableSet_Icc] at hAeq
  filter_upwards [hAeq.filter_mono (ae_mono Measure.restrict_le_self)] with s hAs
  change ‖realDiffIntegrand ℱ T A X j s ω r c‖ ≤ procFrobSupNorm P T (A j) * M
  rw [Real.norm_eq_abs, realDiffIntegrand_apply]
  by_cases hs : s ≤ T
  · have ⟨h1, h2⟩ := hAs ⟨zero_le, hs⟩
    have hA_bd : ‖progToPredMatrix ℱ (A j) s ω‖ ≤ procFrobSupNorm P T (A j) :=
      (Matrix.l2_opNorm_le_matrixFrobNorm _).trans (by
        rw [h1, ← h2]; exact (frobNorm_clampedPredMatrix_le ℱ P T (A j) s ω).1)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
      predictableLeftSample_eq_of_continuous (cont_cap hcX) s, min_eq_left hs]
    exact (Matrix.norm_apply_le_l2_opNorm _ r c).trans ((norm_mul_le _ _).trans
      (mul_le_mul hA_bd (by simpa [min_eq_left hs] using hM s ⟨zero_le, hs⟩)
        (norm_nonneg _) (procFrobSupNorm_nonneg P T (A j))))
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs), abs_zero]
    exact mul_nonneg (procFrobSupNorm_nonneg P T (A j))
      ((norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le⟩))

/-- Fundamental matrix representation (`\label{eq:SDE_linear_bis}`): if `X` solves the linear
matrix SDE `dX_t = A_t X_t dt + B_t X_t dW_t, X_0 = I_d`, then `v_t = X_t *ᵥ phi0` solves
`IsVecLinearSDESolution ℱ P hW T A B phi0`. -/
theorem fundamentalMatrix_mulVec_isVecLinearSDESolution (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0} {d : ℕ}
    {A B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hA : IsBoundedProgMatrixProcess ℱ P T A)
    (hB : IsBoundedProgMatrixProcess ℱ P T B) {phi0 : Ω → Fin d → ℝ}
    (hphi : StronglyMeasurable[ℱ 0] phi0) {X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsLinearSDESolution ℱ P (isFilteredIndepPreBrownian_finOne hW) T (fun _ ↦ B) A X) :
    IsVecLinearSDESolution ℱ P hW T A B phi0 (fun t ω ↦ X t ω *ᵥ phi0 ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure; let hW1 := isFilteredIndepPreBrownian_finOne hW
  have had_v : ∀ t ≤ T, Measurable[ℱ t] (fun ω ↦ X t ω *ᵥ phi0 ω) := fun t ht ↦ by
    let : MeasurableSpace Ω := ℱ t
    exact measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hX.adapted_on t ht))).mul
        (((measurable_pi_apply j).comp hphi.measurable).mono (ℱ.mono bot_le) le_rfl)
  have hcont_v : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω *ᵥ phi0 ω) (Icc 0 T) :=
    hX.ae_continuousOn.mono fun ω hcX ↦ continuousOn_pi.mpr fun i ↦ continuousOn_finsetSum
      Finset.univ fun j _ ↦ (((continuous_apply j).comp (continuous_apply i :
        Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i))).comp_continuousOn hcX).mul
        continuousOn_const
  have hito_eq (i : Fin d) : (fun t ω ↦ ∑ j : Fin d, hW.localItoIntegral
      (fun s ω' ↦ realDiffIntegrand ℱ T (fun _ : Fin 1 ↦ B) X 0 s ω' i j) t ω * phi0 ω j) ≡ᵐ[P]
      hW.localItoIntegral (fun s ω' ↦ vecRealDiffIntegrand ℱ T B
        (fun t ω'' ↦ X t ω'' *ᵥ phi0 ω'') s ω' i) := by
    let H (j : Fin d) (s : ℝ≥0) (ω' : Ω) : ℝ :=
      phi0 ω' j * realDiffIntegrand ℱ T (fun _ : Fin 1 ↦ B) X 0 s ω' i j
    have hLBI (j : Fin d) := locallyBrownianIntegrable_realDiffIntegrand (fun _ : Fin 1 ↦ hB)
      hX.adapted_on hX.ae_continuousOn 0 i j
    have hphi_j (j : Fin d) := (continuous_apply j).comp_stronglyMeasurable hphi
    have hLBI_m (j : Fin d) := locallyBrownianIntegrable_mul_initial (hLBI j) (hphi_j j)
    have hLBI_sum : LocallyBrownianIntegrable ℱ P (fun s ω' ↦ ∑ j : Fin d, H j s ω') :=
      ⟨by let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
          exact Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
            (hLBI_m j).isStronglyPredictable,
        (ae_all_iff.mpr fun j ↦ (hLBI_m j).ae_memLp).mono fun ω hω S ↦
          memLp_finsetSum Finset.univ fun j _ ↦ hω j S⟩
    have hcongr := hW.localItoIntegral_congr_indist hc hLBI_sum
      (isStronglyPredictable_vecRealDiffIntegrand T B
        (isBoundedProgMatrixProcess_def ℱ P T B ▸ hB).1 had_v i) fun S ↦ by
      filter_upwards [hX.ae_continuousOn] with ω hcX
      have hv_cap : Continuous (fun u : ℝ≥0 ↦ X (min u T) ω *ᵥ phi0 ω) := continuous_pi fun k ↦
        continuous_finsetSum Finset.univ fun m _ ↦ ((continuous_apply m).comp
          ((continuous_apply k).comp (cont_cap hcX))).mul continuous_const
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      by_cases hsT : s ≤ T
      · simp only [H, realDiffIntegrand_apply, vecRealDiffIntegrand_apply, hsT, ↓reduceIte,
          predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ X (min u T) ω' *ᵥ phi0 ω')
            hv_cap s, predictableLeftSample_eq_of_continuous (cont_cap hcX) s, min_eq_left hsT,
          Matrix.mul_apply, Matrix.mulVec, dotProduct]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      · simp [H, realDiffIntegrand_apply, vecRealDiffIntegrand_apply, hsT]
    filter_upwards [ae_all_iff.mpr fun j ↦ localItoIntegral_mul_initial_indist hW hc (hLBI j)
        (hphi_j j), localItoIntegral_finset_sum_indist hW hc Finset.univ H fun j _ ↦ hLBI_m j,
      hcongr] with ω hmj hs hc_ω t
    rw [← hc_ω t, hs t]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, ← hmj j t]
  refine ⟨had_v, hcont_v, ?_⟩
  filter_upwards [hX.ae_integral_eq, hX.ae_continuousOn, ae_progToPred_eq_clamped_and_self hA,
    ae_all_iff.mpr hito_eq] with ω hint hcX hAω hito t ht i
  have hmul := congrFun (congrArg (fun M ↦ M *ᵥ phi0 ω) (hint t ht)) i
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply] at hmul; rw [hmul, ← hito i t]
  have hint_AX (j : Fin d) :
      IntegrableOn (fun s ↦ (A s ω * X s ω) i j * phi0 ω j) (Iic t) nnvolume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcX
    have haesm : AEStronglyMeasurable (fun s ↦ (A s ω * X s ω) i j)
        (nnvolume.restrict (Iic T)) :=
      (((continuous_apply j).comp ((continuous_apply i).comp
        (continuous_mul (M := Matrix (Fin d) (Fin d) ℝ)))).comp_aestronglyMeasurable
        ((((isBoundedProgMatrixProcess_def ℱ P T A ▸ hA).1 T).comp
          (((measurable_id.min (measurable_const (a := T))).subtype_mk
            (h := fun _ ↦ min_le_right _ _)).prodMk measurable_const)).stronglyMeasurable
          |>.aestronglyMeasurable.prodMk (cont_cap hcX).aestronglyMeasurable)).congr
        ((ae_restrict_mem measurableSet_Iic).mono fun s (hs : s ≤ T) ↦ by
          change (A (min s T) ω * X (min s T) ω) i j = _; rw [min_eq_left hs])
    have := isFiniteMeasure_nnvolume_Iic T
    refine (IntegrableOn.mono_set ((integrable_const (procFrobSupNorm P T A * M)).mono' haesm ?_)
        (Iic_subset_Iic.mpr ht)).mul_const (phi0 ω j)
    filter_upwards [ae_restrict_mem measurableSet_Iic, hAω.filter_mono (ae_mono
      (Measure.restrict_mono (s := Iic T) (s' := Icc 0 T) (fun _ h ↦ ⟨zero_le, h⟩) le_rfl))]
      with s hs hAs
    rw [← hAs.2]
    exact (Matrix.norm_apply_le_l2_opNorm _ i j).trans ((norm_mul_le _ _).trans
      (mul_le_mul ((Matrix.l2_opNorm_le_matrixFrobNorm _).trans
        (frobNorm_clampedPredMatrix_le ℱ P T A s ω).1) (hM s ⟨zero_le, hs⟩)
        (norm_nonneg _) (procFrobSupNorm_nonneg P T A)))
  have hdrift_eq : (matTimeIntegral (fun s ↦ A s ω * X s ω) t *ᵥ phi0 ω) i =
      ∫ s in Ioc 0 t, (A s ω *ᵥ (X s ω *ᵥ phi0 ω)) i ∂nnvolume := by
    rw [Matrix.mulVec, dotProduct]; simp_rw [matTimeIntegral_apply, ← integral_mul_const]
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_AX j,
      show nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) by
        rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_; rw [Matrix.mulVec_mulVec]; rfl
  have hito_entry : (matLocalItoIntegral hW1 (realDiffIntegrand ℱ T (fun _ : Fin 1 ↦ B) X) t ω *ᵥ
      phi0 ω) i = ∑ j : Fin d, hW.localItoIntegral
        (fun s ω' ↦ realDiffIntegrand ℱ T (fun _ : Fin 1 ↦ B) X 0 s ω' i j) t ω * phi0 ω j := by
    rw [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [matLocalItoIntegral_apply, multiLocalItoIntegral_apply, Fin.sum_univ_one]
  rw [hdrift_eq, hito_entry]

/-- Lifting `fundamentalMatrix_mulVec_isVecLinearSDESolution` to `IsDiscreteSPDESolution`. -/
theorem fundamentalMatrix_mulVec_solves_discreteSPDE (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0} (a₀ b₀ : ℝ)
    (a b c σ γ : ℝ≥0 → Ω → ℝ → ℝ) {d : ℕ}
    (hA : IsBoundedProgMatrixProcess ℱ P T (spdeDriftMatrix a₀ b₀ a b c (d := d)))
    (hB : IsBoundedProgMatrixProcess ℱ P T (spdeDiffMatrix a₀ b₀ σ γ (d := d)))
    (hσ : ∀ i : Fin d,
      IsStronglyProgressive ℱ (fun t ω ↦ σ t ω (spdeMeshPoint a₀ b₀ d (i.1 + 1))))
    (hγ : ∀ i : Fin d,
      IsStronglyProgressive ℱ (fun t ω ↦ γ t ω (spdeMeshPoint a₀ b₀ d (i.1 + 1))))
    (hσ_int : ∀ i : Fin d, ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ σ s ω (spdeMeshPoint a₀ b₀ d (i.1 + 1)) ^ 2) (Ioc 0 T) nnvolume)
    (hγ_int : ∀ i : Fin d, ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ γ s ω (spdeMeshPoint a₀ b₀ d (i.1 + 1)) ^ 2) (Ioc 0 T) nnvolume)
    {φ : Ω → Fin (d + 2) → ℝ} (hφ : StronglyMeasurable[ℱ 0] (fun ω ↦ spdeInteriorVec (φ ω)))
    {X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsLinearSDESolution ℱ P (isFilteredIndepPreBrownian_finOne hW) T
      (fun _ ↦ spdeDiffMatrix a₀ b₀ σ γ) (spdeDriftMatrix a₀ b₀ a b c) X) :
    IsDiscreteSPDESolution ℱ P hW T a₀ b₀ a b c σ γ φ
      (fun t ω ↦ spdeZeroPadVec (X t ω *ᵥ spdeInteriorVec (φ ω))) := by
  have hvec := fundamentalMatrix_mulVec_isVecLinearSDESolution hW hc hA hB hφ hX
  have hdisc := (isDiscreteSPDESolution_zeroPad_iff_vecLinearSDE hW hc T a₀ b₀ a b c σ γ
    (fun ω ↦ spdeInteriorVec (φ ω)) (fun t ω ↦ X t ω *ᵥ spdeInteriorVec (φ ω))
    hvec.adapted_on hσ hγ hσ_int hγ_int).mpr hvec
  exact ⟨hdisc.adapted_on, hdisc.ae_continuousOn, hdisc.boundary_zero, by
    simpa [spdeZeroPadVec_succ] using hdisc.ae_integral_eq⟩

end FiniteDifferenceDiscretization

/-! ### 3. Stochastic Heat Equation Fundamental Solution -/

section StochasticHeatEquation

/-- Explicit stochastic fundamental solution `p(t, x; 0, ξ)` of
`du_t = (a/2) ∂_{xx} u_t dt + σ ∂_x u_t dW_t` (`\label{eq:exp_fund_sol}`). -/
def spdeHeatFundSol (a σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x ξ : ℝ) (ω : Ω) : ℝ :=
  gaussianPDFReal (ξ - σ * W t ω) (Real.toNNReal ((a - σ ^ 2) * (t : ℝ))) x
@[simp, grind =] theorem spdeHeatFundSol_apply (a σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x ξ : ℝ)
    (ω : Ω) : spdeHeatFundSol a σ W t x ξ ω =
      gaussianPDFReal (ξ - σ * W t ω) (Real.toNNReal ((a - σ ^ 2) * (t : ℝ))) x := by
  unfold spdeHeatFundSol; rfl
theorem spdeHeatFundSol_nonneg (a σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x ξ : ℝ) (ω : Ω) :
    0 ≤ spdeHeatFundSol a σ W t x ξ ω := gaussianPDFReal_nonneg _ _ _
theorem spdeHeatFundSol_pos (a σ : ℝ) (W : ℝ≥0 → Ω → ℝ) {t : ℝ≥0} (ht : 0 < t) (hσ : σ ^ 2 < a)
    (x ξ : ℝ) (ω : Ω) : 0 < spdeHeatFundSol a σ W t x ξ ω := by
  have hpos := mul_pos (sub_pos.mpr hσ) (NNReal.coe_pos.mpr ht)
  refine gaussianPDFReal_pos _ _ _ fun hz ↦ ?_
  have h1 : (Real.toNNReal ((a - σ ^ 2) * (t : ℝ)) : ℝ) = 0 := by simp [hz]
  rw [Real.coe_toNNReal _ hpos.le] at h1; linarith

/-- Explicit algebraic formula matching `\label{eq:exp_fund_sol}`. -/
theorem spdeHeatFundSol_eq_paper {a σ : ℝ} (W : ℝ≥0 → Ω → ℝ) {t : ℝ≥0} (ht : 0 < t)
    (hσ : σ ^ 2 < a) (x ξ : ℝ) (ω : Ω) : spdeHeatFundSol a σ W t x ξ ω =
      (Real.sqrt (2 * Real.pi * ((a - σ ^ 2) * (t : ℝ))))⁻¹ *
        Real.exp (-(x + σ * W t ω - ξ) ^ 2 / (2 * (a - σ ^ 2) * (t : ℝ))) := by
  have hpos := mul_pos (sub_pos.mpr hσ) (NNReal.coe_pos.mpr ht)
  rw [spdeHeatFundSol_apply, gaussianPDFReal_def, Real.coe_toNNReal _ hpos.le]
  exact congrArg ((Real.sqrt (2 * Real.pi * ((a - σ ^ 2) * (t : ℝ))))⁻¹ * Real.exp ·) (by ring)

private def heatKernel (c x ξ σ : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * (c * y 0)))⁻¹ * Real.exp (-(x + σ * y 1 - ξ) ^ 2 / (2 * c * y 0))
private lemma contDiffOn_heatKernel {c x ξ σ : ℝ} (hc : 0 < c) :
    ContDiffOn ℝ 2 (heatKernel c x ξ σ) {y : Fin 2 → ℝ | 0 < y 0} := by
  let V : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | 0 < y 0}
  have hy0 : ContDiffOn ℝ 2 (fun y : Fin 2 → ℝ ↦ y 0) V := (contDiff_apply ℝ _ 0).contDiffOn
  have hy1 : ContDiffOn ℝ 2 (fun y : Fin 2 → ℝ ↦ y 1) V := (contDiff_apply ℝ _ 1).contDiffOn
  have harg : ∀ y ∈ V, 0 < 2 * Real.pi * (c * y 0) := fun y (hy : 0 < y 0) ↦ by positivity
  exact (((contDiffOn_const.mul (contDiffOn_const.mul hy0)).sqrt fun y hy ↦ (harg y hy).ne').inv
    fun y hy ↦ (Real.sqrt_pos.mpr (harg y hy)).ne').mul
    (((((contDiffOn_const.add (contDiffOn_const.mul hy1)).sub contDiffOn_const).pow 2).neg.div
      (contDiffOn_const.mul hy0) fun y (hy : 0 < y 0) ↦
        (mul_pos (mul_pos two_pos hc) hy).ne').exp)
private lemma continuous_heatKernel_comp {α : Type*} [TopologicalSpace α] {c x ξ σ : ℝ}
    (hc : 0 < c) {g₁ g₂ : α → ℝ} (hg₁ : Continuous g₁) (hg₁_pos : ∀ s, 0 < g₁ s)
    (hg₂ : Continuous g₂) : Continuous (fun s ↦ heatKernel c x ξ σ ![g₁ s, g₂ s]) :=
  (contDiffOn_heatKernel hc).continuousOn.comp_continuous
    (continuous_pi fun i ↦ by fin_cases i <;> assumption) hg₁_pos
private lemma fderiv_eq_of_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {y v : E} {c d : ℝ} (hF : DifferentiableAt ℝ F y)
    (h : HasDerivAt (fun t ↦ F (y + (t - c) • v)) d c) : fderiv ℝ F y v = d :=
  ((by simpa using hF.hasFDerivAt : HasFDerivAt F (fderiv ℝ F y)
    (y + (c - c) • v)).comp_hasDerivAt c (by
      simpa using (((hasDerivAt_id c).sub_const c).smul_const v).const_add y)).unique h
private lemma hasDerivAt_heatKernel_x {c w ξ σ s : ℝ} (hc : 0 < c) (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun x' ↦ heatKernel c x' ξ σ ![s, w])
      (-(x + σ * w - ξ) / (c * s) * heatKernel c x ξ σ ![s, w]) x := by
  refine (((((by simpa using ((hasDerivAt_id x).add_const (σ * w)).sub_const ξ :
      HasDerivAt (fun x' ↦ x' + σ * w - ξ) 1 x).pow 2).neg.div_const (2 * c * s)).exp).const_mul
    (Real.sqrt (2 * Real.pi * (c * s)))⁻¹).congr_deriv ?_
  simp only [Pi.neg_apply, Pi.pow_apply, heatKernel, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hc.ne', hs.ne']; ring
private lemma hasDerivAt_heatKernel_xx {c w ξ σ s : ℝ} (hc : 0 < c) (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun x' ↦ -(x' + σ * w - ξ) / (c * s) * heatKernel c x' ξ σ ![s, w])
      (((x + σ * w - ξ) ^ 2 / (c * s) ^ 2 - 1 / (c * s)) * heatKernel c x ξ σ ![s, w]) x :=
  ((by simpa using (((hasDerivAt_id x).add_const (σ * w)).sub_const ξ).neg.div_const (c * s) :
      HasDerivAt (fun x' ↦ -(x' + σ * w - ξ) / (c * s)) (-(1 : ℝ) / (c * s)) x).mul
    (hasDerivAt_heatKernel_x hc hs x)).congr_deriv (by field_simp [hc.ne', hs.ne']; ring)
private lemma hasDerivAt_heatKernel_w {c x ξ σ s : ℝ} (hc : 0 < c) (hs : 0 < s) (w : ℝ) :
    HasDerivAt (fun w' ↦ heatKernel c x ξ σ ![s, w'])
      ((-σ * (x + σ * w - ξ) / (c * s)) * heatKernel c x ξ σ ![s, w]) w := by
  refine (((((by simpa using (((hasDerivAt_id w).const_mul σ).const_add x).sub_const ξ :
      HasDerivAt (fun w' ↦ x + σ * w' - ξ) σ w).pow 2).neg.div_const (2 * c * s)).exp).const_mul
    (Real.sqrt (2 * Real.pi * (c * s)))⁻¹).congr_deriv ?_
  simp only [Pi.neg_apply, Pi.pow_apply, heatKernel, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hc.ne', hs.ne']; ring
private lemma fderiv_heatKernel_e0 {c x ξ σ : ℝ} (hc : 0 < c) {y : Fin 2 → ℝ} (hy : 0 < y 0) :
    fderiv ℝ (heatKernel c x ξ σ) y ![1, 0] =
      (-(1 / (2 * y 0)) + (x + σ * y 1 - ξ) ^ 2 / (2 * c * y 0 ^ 2)) * heatKernel c x ξ σ y := by
  have hcd := (contDiffOn_heatKernel (x := x) (ξ := ξ) (σ := σ) hc).contDiffAt
    ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hy)
  refine fderiv_eq_of_line (c := y 0) (hcd.differentiableAt (by norm_num)) ?_
  rw [show (fun t ↦ heatKernel c x ξ σ (y + (t - y 0) • ![1, 0])) = fun t ↦
      heatKernel c x ξ σ ![t, y 1] from by ext t; congr 1; ext i; fin_cases i <;> simp]
  have harg : 0 < 2 * Real.pi * (c * y 0) := by positivity
  have hinv : HasDerivAt (fun t ↦ (Real.sqrt (2 * Real.pi * (c * t)))⁻¹)
      (-(1 / (2 * y 0)) * (Real.sqrt (2 * Real.pi * (c * y 0)))⁻¹) (y 0) := by
    refine ((((by simpa [mul_assoc] using (hasDerivAt_id (y 0)).const_mul (2 * Real.pi * c) :
      HasDerivAt (fun t ↦ 2 * Real.pi * (c * t)) _ (y 0)).sqrt harg.ne').inv
      (Real.sqrt_pos.mpr harg).ne')).congr_deriv ?_
    field_simp [hc.ne', hy.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr harg).ne']
    rw [show 2 * Real.pi * c * y 0 = 2 * Real.pi * (c * y 0) by ring, Real.sq_sqrt harg.le]
  have hquo : HasDerivAt (fun t ↦ -(x + σ * y 1 - ξ) ^ 2 / (2 * c * t))
      ((x + σ * y 1 - ξ) ^ 2 / (2 * c * y 0 ^ 2)) (y 0) :=
    ((hasDerivAt_const (y 0) _).div (by simpa using (hasDerivAt_id (y 0)).const_mul (2 * c) :
      HasDerivAt (fun t ↦ 2 * c * t) _ (y 0))
      (mul_pos (mul_pos two_pos hc) hy).ne').congr_deriv (by field_simp [hc.ne', hy.ne']; ring)
  exact (hinv.mul hquo.exp).congr_deriv (by simp [heatKernel]; ring)
private lemma fderiv_heatKernel_e1 {c x ξ σ : ℝ} (hc : 0 < c) {y : Fin 2 → ℝ} (hy : 0 < y 0) :
    fderiv ℝ (heatKernel c x ξ σ) y ![0, 1] =
      (-σ * (x + σ * y 1 - ξ) / (c * y 0)) * heatKernel c x ξ σ y := by
  have hcd := (contDiffOn_heatKernel (x := x) (ξ := ξ) (σ := σ) hc).contDiffAt
    ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hy)
  refine fderiv_eq_of_line (c := y 1) (hcd.differentiableAt (by norm_num)) ?_
  rw [show (fun w ↦ heatKernel c x ξ σ (y + (w - y 1) • ![0, 1])) = fun w ↦
      heatKernel c x ξ σ ![y 0, w] from by ext w; congr 1; ext i; fin_cases i <;> simp,
    show y = ![y 0, y 1] from by ext i; fin_cases i <;> rfl]
  exact hasDerivAt_heatKernel_w hc hy (y 1)
private lemma fderiv2_heatKernel_e11 {c x ξ σ : ℝ} (hc : 0 < c) {y : Fin 2 → ℝ} (hy : 0 < y 0) :
    fderiv ℝ (fderiv ℝ (heatKernel c x ξ σ)) y ![0, 1] ![0, 1] =
      σ ^ 2 * ((x + σ * y 1 - ξ) ^ 2 / (c * y 0) ^ 2 - 1 / (c * y 0)) *
        heatKernel c x ξ σ y := by
  have hcd2 := (contDiffOn_heatKernel (x := x) (ξ := ξ) (σ := σ) hc).contDiffAt
    ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hy)
  have hdiff_fd := (hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hline : HasDerivAt (fun w ↦ y + (w - y 1) • ![0, 1]) ![0, 1] (y 1) := by
    simpa using (((hasDerivAt_id (y 1)).sub_const (y 1)).smul_const
      (![0, 1] : Fin 2 → ℝ)).const_add y
  have hcomp := (ContinuousLinearMap.apply ℝ ℝ (![0, 1] : Fin 2 → ℝ)).hasFDerivAt.comp_hasDerivAt
    (y 1) ((by simpa using hdiff_fd.hasFDerivAt : HasFDerivAt (fderiv ℝ (heatKernel c x ξ σ))
      (fderiv ℝ (fderiv ℝ (heatKernel c x ξ σ)) y) (y + (y 1 - y 1) • ![0, 1])).comp_hasDerivAt
      (y 1) hline)
  dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply] at hcomp
  rw [show (fun w ↦ fderiv ℝ (heatKernel c x ξ σ) (y + (w - y 1) • ![0, 1]) ![0, 1]) =
      fun w ↦ (-σ * (x + σ * w - ξ) / (c * y 0)) * heatKernel c x ξ σ ![y 0, w] from by
    ext w; rw [show y + (w - y 1) • ![0, 1] = ![y 0, w] from by ext i; fin_cases i <;> simp]
    exact fderiv_heatKernel_e1 hc (by simpa using hy)] at hcomp
  have h1 : HasDerivAt (fun w' ↦ -σ * (x + σ * w' - ξ) / (c * y 0)) (-(σ ^ 2 / (c * y 0)))
      (y 1) := (((by simpa using (((hasDerivAt_id (y 1)).const_mul σ).const_add x).sub_const ξ :
    HasDerivAt (fun w' ↦ x + σ * w' - ξ) σ (y 1)).const_mul (-σ)).div_const
    (c * y 0)).congr_deriv (by ring)
  exact hcomp.unique ((h1.mul
    (hasDerivAt_heatKernel_w hc hy (y 1) (x := x) (ξ := ξ) (σ := σ))).congr_deriv <| by
      rw [show (![y 0, y 1] : Fin 2 → ℝ) = y from by ext i; fin_cases i <;> rfl]
      field_simp [hc.ne', hy.ne']; ring)
private lemma abs_heatDeriv_bound {c d s σ : ℝ} (hc : 0 < c) (hs : 0 < s) :
    |σ * (-d / (c * s) * ((Real.sqrt (2 * Real.pi * (c * s)))⁻¹ *
      Real.exp (-(d ^ 2) / (2 * c * s))))| ≤ |σ| * (Real.sqrt (2 * Real.pi) * (c * s))⁻¹ := by
  let v := c * s; have hv : 0 < v := mul_pos hc hs; let z := d / Real.sqrt v
  have hz_bd : |z| * Real.exp (-(z ^ 2 / 2)) ≤ 1 := by
    have h1 : |z| ≤ 1 + z ^ 2 / 2 := by nlinarith [sq_nonneg (|z| - 1), sq_abs z]
    rw [Real.exp_neg]
    exact (mul_le_mul_of_nonneg_right (h1.trans (by linarith [Real.add_one_le_exp (z ^ 2 / 2)]))
      (inv_nonneg.mpr (Real.exp_pos _).le)).trans_eq (mul_inv_cancel₀ (Real.exp_pos _).ne')
  have hE : -(d ^ 2) / (2 * c * s) = -(z ^ 2 / 2) := by
    dsimp [z]; rw [div_pow, Real.sq_sqrt hv.le]; dsimp [v]; field_simp [hc.ne', hs.ne']
  have hval : |σ * (-d / v * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(z ^ 2 / 2))))| =
      |σ| * (Real.sqrt (2 * Real.pi) * v)⁻¹ * (|z| * Real.exp (-(z ^ 2 / 2))) := by
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_neg, abs_inv, abs_of_pos (Real.exp_pos _),
      abs_of_pos hv, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
      Real.sqrt_mul (by positivity) v,
      show |z| = |d| / Real.sqrt v from by rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hv)]]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
      (Real.sqrt_pos.mpr hv).ne', hv.ne']
  rw [hE, hval]; exact (mul_le_mul_of_nonneg_left hz_bd (by positivity)).trans_eq (mul_one _)
private lemma spdeHeat_deriv1 {a σ : ℝ} {t : ℝ≥0} (ht : 0 < t) (hσ : σ ^ 2 < a) (ω : Ω)
    (x ξ : ℝ) : deriv (fun x' ↦ spdeHeatFundSol a σ W t x' ξ ω) x =
      -(x + σ * W t ω - ξ) / ((a - σ ^ 2) * (t : ℝ)) * spdeHeatFundSol a σ W t x ξ ω := by
  rw [show (fun x' ↦ spdeHeatFundSol a σ W t x' ξ ω) = fun x' ↦
      heatKernel (a - σ ^ 2) x' ξ σ ![(t : ℝ), W t ω] from
    funext fun x' ↦ spdeHeatFundSol_eq_paper W ht hσ x' ξ ω,
    spdeHeatFundSol_eq_paper W ht hσ x ξ ω]
  exact (hasDerivAt_heatKernel_x (sub_pos.mpr hσ) (NNReal.coe_pos.mpr ht) x).deriv
private lemma spdeHeat_deriv2 {a σ : ℝ} {t : ℝ≥0} (ht : 0 < t) (hσ : σ ^ 2 < a) (ω : Ω)
    (x ξ : ℝ) : deriv (deriv (fun x' ↦ spdeHeatFundSol a σ W t x' ξ ω)) x =
      ((x + σ * W t ω - ξ) ^ 2 / ((a - σ ^ 2) * (t : ℝ)) ^ 2 -
        1 / ((a - σ ^ 2) * (t : ℝ))) * spdeHeatFundSol a σ W t x ξ ω := by
  rw [show deriv (fun x' ↦ spdeHeatFundSol a σ W t x' ξ ω) = fun x' ↦
      -(x' + σ * W t ω - ξ) / ((a - σ ^ 2) * (t : ℝ)) *
        heatKernel (a - σ ^ 2) x' ξ σ ![(t : ℝ), W t ω] from funext fun x' ↦ by
      rw [spdeHeat_deriv1 ht hσ ω x' ξ, spdeHeatFundSol_eq_paper W ht hσ x' ξ ω]; rfl,
    spdeHeatFundSol_eq_paper W ht hσ x ξ ω]
  exact (hasDerivAt_heatKernel_xx (sub_pos.mpr hσ) (NNReal.coe_pos.mpr ht) x).deriv
private lemma spdeHeat_clampedDeriv_cwa {t₀ T : ℝ≥0} (ht₀ : 0 < t₀) (hle : t₀ ≤ T) {a σ : ℝ}
    (hσ : σ ^ 2 < a) (x ξ : ℝ) {ω : Ω} (hcω : Continuous (fun t ↦ W t ω)) {s : ℝ≥0}
    (hst : t₀ < s) : ContinuousWithinAt
      (spdeClampedDeriv t₀ T (fun t ω x' ↦ spdeHeatFundSol a σ W t x' ξ ω) x · ω) (Iic s) s := by
  let c := a - σ ^ 2; have hc_pos : 0 < c := sub_pos.mpr hσ
  have hmx_pos (r : ℝ≥0) : 0 < max (t₀ : ℝ) (min (r : ℝ) (T : ℝ)) :=
    (NNReal.coe_pos.mpr ht₀).trans_le (le_max_left _ _)
  have hmx_c : Continuous (fun r : ℝ≥0 ↦ max (t₀ : ℝ) (min (r : ℝ) (T : ℝ))) :=
    continuous_const.max (NNReal.continuous_coe.min continuous_const)
  have hcω_min := hcω.comp (continuous_id.min (continuous_const (y := T)))
  have hc_dx : Continuous (fun r : ℝ≥0 ↦
      -(x + σ * W (min r T) ω - ξ) / (c * max (t₀ : ℝ) (min (r : ℝ) (T : ℝ))) *
        heatKernel c x ξ σ ![max (t₀ : ℝ) (min (r : ℝ) (T : ℝ)), W (min r T) ω]) :=
    ((((continuous_const.add (continuous_const.mul hcω_min)).sub continuous_const).neg).div
      (continuous_const.mul hmx_c) fun r ↦ (mul_pos hc_pos (hmx_pos r)).ne').mul
      (continuous_heatKernel_comp hc_pos hmx_c hmx_pos hcω_min)
  refine (hc_dx.continuousAt.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds hst] with r (hr : t₀ < r)
  have hr_pos := lt_min (ht₀.trans hr) (ht₀.trans_le hle); dsimp only [spdeClampedDeriv]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr.le h), spdeHeat_deriv1 hr_pos hσ,
    spdeHeatFundSol_eq_paper W hr_pos hσ,
    max_eq_right (le_min (NNReal.coe_le_coe.mpr hr.le) (NNReal.coe_le_coe.mpr hle))]; rfl
private lemma brownianIntegrable_spdeHeatDiff (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {t₀ T : ℝ≥0} (ht₀ : 0 < t₀) (hle : t₀ ≤ T)
    {a σ : ℝ} (hσ : σ ^ 2 < a) (ξ x : ℝ) :
    BrownianIntegrable ℱ P (spdeDiffIntegrand ℱ t₀ T (fun _ _ _ ↦ σ) 0
      (fun t ω x' ↦ spdeHeatFundSol a σ W t x' ξ ω) x) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let c := a - σ ^ 2; have hc_pos : 0 < c := sub_pos.mpr hσ
  have hσ_sp : IsStronglyProgressive ℱ (fun _ _ ↦ σ) := fun _ ↦ stronglyMeasurable_const
  have h0_sp : IsStronglyProgressive ℱ (fun _ _ ↦ (0 : ℝ)) := fun _ ↦ stronglyMeasurable_const
  let u : ℝ≥0 → Ω → ℝ → ℝ := fun t ω x' ↦ spdeHeatFundSol a σ W t x' ξ ω
  have had_min (s : ℝ≥0) : Measurable[ℱ s] (W (min s T)) :=
    (hW.adapted (min s T)).mono (ℱ.mono (min_le_left s T)) le_rfl
  have hsp_cd : StronglyAdapted ℱ (spdeClampedDeriv t₀ T u x) := fun s ↦ by
    let : MeasurableSpace Ω := ℱ s; by_cases hs : t₀ ≤ s
    · have hs_pos := lt_min (ht₀.trans_le hs) (ht₀.trans_le hle)
      rw [show spdeClampedDeriv t₀ T u x s = fun ω ↦ -(x + σ * W (min s T) ω - ξ) /
          (c * (min s T : ℝ)) * heatKernel c x ξ σ ![(min s T : ℝ), W (min s T) ω] from funext
        fun ω ↦ by
          dsimp only [spdeClampedDeriv, u]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
            spdeHeat_deriv1 hs_pos hσ, spdeHeatFundSol_eq_paper W hs_pos hσ]; rfl]
      exact (((((continuous_const.add (continuous_const.mul continuous_id)).sub
        continuous_const).neg.div_const _).mul (continuous_heatKernel_comp hc_pos continuous_const
          (fun _ ↦ NNReal.coe_pos.mpr hs_pos) continuous_id)).measurable.comp
        (had_min s)).stronglyMeasurable
    · rw [show spdeClampedDeriv t₀ T u x s = 0 from funext fun ω ↦ by simp [spdeClampedDeriv, hs]]
      exact stronglyMeasurable_zero
  have hsp_cv : StronglyAdapted ℱ (spdeClampedVal t₀ T u x) := fun s ↦ by
    let : MeasurableSpace Ω := ℱ s; by_cases hs : t₀ ≤ s
    · have hs_pos := lt_min (ht₀.trans_le hs) (ht₀.trans_le hle)
      rw [show spdeClampedVal t₀ T u x s = fun ω ↦ heatKernel c x ξ σ
          ![(min s T : ℝ), W (min s T) ω] from funext fun ω ↦ by
        dsimp only [spdeClampedVal, u]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), spdeHeatFundSol_eq_paper W hs_pos hσ]; rfl]
      exact ((continuous_heatKernel_comp hc_pos continuous_const
        (fun _ ↦ NNReal.coe_pos.mpr hs_pos) continuous_id).measurable.comp
        (had_min s)).stronglyMeasurable
    · rw [show spdeClampedVal t₀ T u x s = 0 from funext fun ω ↦ by simp [spdeClampedVal, hs]]
      exact stronglyMeasurable_zero
  have hpred : IsStronglyPredictable ℱ (spdeDiffIntegrand ℱ t₀ T (fun _ _ _ ↦ σ) 0 u x) := by
    change StronglyMeasurable[ℱ.predictable] _
    rw [show Function.uncurry (spdeDiffIntegrand ℱ t₀ T (fun _ _ _ ↦ σ) 0 u x) =
        ((Ioc t₀ T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry fun τ ω ↦
          progToPredReal ℱ (fun _ _ ↦ σ) τ ω * predictableLeftSample (spdeClampedDeriv t₀ T u x)
            τ ω + progToPredReal ℱ (fun _ _ ↦ (0 : ℝ)) τ ω *
            predictableLeftSample (spdeClampedVal t₀ T u x) τ ω) from by
      ext ⟨τ, ω⟩; simp [spdeDiffIntegrand_apply, Set.indicator_apply]]
    exact (((isStronglyPredictable_progToPredReal hσ_sp).mul
      (isStronglyPredictable_predictableLeftSample hsp_cd)).add
      ((isStronglyPredictable_progToPredReal h0_sp).mul
        (isStronglyPredictable_predictableLeftSample hsp_cv))).indicator
      (measurableSet_predictable_Ioc_prod t₀ T MeasurableSet.univ)
  let M : ℝ := |σ| * (Real.sqrt (2 * Real.pi) * (c * (t₀ : ℝ)))⁻¹
  refine ⟨hpred, fun S ↦ ?_⟩
  have := isFiniteMeasure_nnvolume_Ioc S; rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hm := measurableSet_le (hpred.mono ℱ.predictable_le_prod).measurable.norm
    (measurable_const (a := M))
  refine (memLp_const M).mono (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
  rw [Real.norm_of_nonneg (by positivity), Measure.ae_prod_iff_ae_ae hm]
  refine (Measure.ae_ae_comm hm).mpr (hc.mono fun ω hcω ↦ ?_)
  filter_upwards [(progToPredReal_ae_eq_time hσ_sp ω).filter_mono
      (ae_mono Measure.restrict_le_self),
    (progToPredReal_ae_eq_time h0_sp ω).filter_mono (ae_mono Measure.restrict_le_self)]
    with s hσs h0s
  change |spdeDiffIntegrand ℱ t₀ T (fun _ _ _ ↦ σ) 0 u x s ω| ≤ M; rw [spdeDiffIntegrand_apply]
  by_cases hs : t₀ < s ∧ s ≤ T
  · simp only [Pi.zero_apply]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), hσs, h0s, zero_mul, add_zero,
      predictableLeftSample_eq_of_continuousWithinAt
        (spdeHeat_clampedDeriv_cwa ht₀ hle hσ x ξ hcω hs.1)]
    dsimp only [spdeClampedDeriv, u]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs.1.le h), min_eq_left hs.2,
      spdeHeat_deriv1 (ht₀.trans hs.1) hσ, spdeHeatFundSol_eq_paper W (ht₀.trans hs.1) hσ]
    exact (abs_heatDeriv_bound hc_pos (NNReal.coe_pos.mpr (ht₀.trans hs.1))).trans
      (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.1.le) hc_pos.le)
        (Real.sqrt_nonneg _))) (abs_nonneg _))
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs), abs_zero]; positivity

/-- **Stochastic heat equation fundamental solution theorem**: for `0 < t₀ ≤ T`, `σ^2 < a`, and
`ξ : ℝ`, `spdeHeatFundSol a σ W` is a classical solution (`IsSPDECauchySolution`) on `[t₀, T]`
(`\label{sec:spde_numerics}`, `\label{eq:exp_fund_sol}`). -/
theorem spdeHeatFundSol_solves_spde (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {t₀ T : ℝ≥0} (ht₀ : 0 < t₀) (hle : t₀ ≤ T)
    {a σ : ℝ} (hσ : σ ^ 2 < a) (ξ : ℝ) :
    IsSPDECauchySolution ℱ P hW t₀ T (fun _ _ _ ↦ a) 0 0 (fun _ _ _ ↦ σ) 0
      (fun t ω x ↦ spdeHeatFundSol a σ W t x ξ ω) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let c := a - σ ^ 2; have hc_pos : 0 < c := sub_pos.mpr hσ
  have hσ_sp : IsStronglyProgressive ℱ (fun _ _ ↦ σ) := fun _ ↦ stronglyMeasurable_const
  have h0_sp : IsStronglyProgressive ℱ (fun _ _ ↦ (0 : ℝ)) := fun _ ↦ stronglyMeasurable_const
  let u : ℝ≥0 → Ω → ℝ → ℝ := fun t ω x ↦ spdeHeatFundSol a σ W t x ξ ω
  have hu_eq {t : ℝ≥0} (ht : 0 < t) (ω : Ω) (x : ℝ) :
      u t ω x = heatKernel c x ξ σ ![(t : ℝ), W t ω] := spdeHeatFundSol_eq_paper W ht hσ x ξ ω
  refine ⟨hle, fun x t ht ↦ by
      simp_rw [spdeHeatFundSol_eq_paper W (ht₀.trans_le ht.1) hσ x ξ]
      exact (continuous_heatKernel_comp hc_pos continuous_const
        (fun _ ↦ NNReal.coe_pos.mpr (ht₀.trans_le ht.1)) continuous_id).measurable.comp
        (hW.adapted t),
    fun x ↦ hc.mono fun ω hcω ↦ ((contDiffOn_heatKernel hc_pos).continuousOn.comp
      (continuous_pi fun i ↦ by fin_cases i; exacts [NNReal.continuous_coe, hcω]).continuousOn
      fun t (ht : t ∈ Icc t₀ T) ↦ NNReal.coe_pos.mpr (ht₀.trans_le ht.1)).congr
      fun t (ht : t ∈ Icc t₀ T) ↦ hu_eq (ht₀.trans_le ht.1) ω x,
    .of_forall fun ω t ht ↦ by
      rw [show (fun x ↦ spdeHeatFundSol a σ W t x ξ ω) = fun x ↦
        (Real.sqrt (2 * Real.pi * (c * (t : ℝ))))⁻¹ *
        Real.exp (-(x + σ * W t ω - ξ) ^ 2 / (2 * c * (t : ℝ))) from
        funext fun x ↦ hu_eq (ht₀.trans_le ht.1) ω x]
      exact contDiff_const.mul
        (((((contDiff_id.add contDiff_const).sub contDiff_const).pow 2).neg.div_const _).exp),
    fun x ↦ brownianIntegrable_spdeHeatDiff hW hc ht₀ hle hσ ξ x, fun x ↦ ?_⟩
  let hB := isFilteredIndepPreBrownian_finOne hW
  let V : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | 0 < y 0}
  have hV : IsOpen V := isOpen_lt continuous_const (continuous_apply 0)
  let F : (Fin 2 → ℝ) → ℝ := heatKernel c x ξ σ
  let X : Fin 2 → ℝ≥0 → Ω → ℝ | 0 => fun s _ ↦ max (t₀ : ℝ) (s : ℝ) | 1 => W
  let b : Fin 2 → ℝ≥0 → Ω → ℝ | 0 => fun s _ ↦ if t₀ < s then 1 else 0 | 1 => fun _ _ ↦ 0
  let σp : Fin 2 → Fin 1 → ℝ≥0 → Ω → ℝ | 0 => fun _ _ _ ↦ 0 | 1 => fun _ _ _ ↦ 1
  have hX_ad : ∀ a' : Fin 2, Adapted ℱ (X a') | 0 => fun _ ↦ measurable_const | 1 => hW.adapted
  have hX_cont : ∀ a' : Fin 2, ∀ᵐ ω ∂P, Continuous (fun s ↦ X a' s ω)
    | 0 => .of_forall fun _ ↦ continuous_const.max NNReal.continuous_coe | 1 => hc
  have hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, (fun a' ↦ X a' t ω) ∈ V :=
    .of_forall fun _ t _ ↦ (NNReal.coe_pos.mpr ht₀).trans_le (le_max_left _ _)
  have hσp : ∀ a' : Fin 2, ∀ i : Fin 1, LocallyBrownianIntegrable ℱ P (σp a' i) := fun a' _ ↦ by
    fin_cases a' <;> exact locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const
  have hb_ind (ω : Ω) : (fun s ↦ b 0 s ω) = (Ioi t₀).indicator (fun _ ↦ (1 : ℝ)) :=
    funext fun s ↦ by by_cases h : t₀ < s <;> simp [b, h]
  have hb_int : ∀ a' : Fin 2, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b a' s ω) (Iic T) nnvolume
    | 0 => .of_forall fun ω ↦ by
      have := isFiniteMeasure_nnvolume_Iic T; rw [hb_ind ω]
      exact (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
    | 1 => .of_forall fun _ ↦ integrableOn_zero
  have hX_eq : ∀ a' : Fin 2, ∀ᵐ ω ∂P, ∀ t ≤ T, X a' t ω = X a' 0 ω +
      multiLocalItoIntegral hB (σp a') t ω + ∫ s in Iic t, b a' s ω ∂nnvolume
    | 0 => (hW.localItoIntegral_zero_indist hc).mono fun ω hω t _ ↦ by
      have hI : ∫ s in Iic t, b 0 s ω ∂nnvolume = max (t₀ : ℝ) (t : ℝ) - (t₀ : ℝ) := by
        rw [hb_ind ω, setIntegral_indicator measurableSet_Ioi,
          show Iic t ∩ Ioi t₀ = Ioc t₀ t by ext s; simp [and_comm]]
        by_cases hlt : t₀ < t
        · rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, nnvolume_Ioc,
            ENNReal.coe_toReal, NNReal.coe_sub hlt.le,
            max_eq_right (NNReal.coe_le_coe.mpr hlt.le)]
        · rw [Ioc_eq_empty_of_le (not_lt.mp hlt), Measure.restrict_empty, integral_zero_measure,
            max_eq_left (NNReal.coe_le_coe.mpr (not_lt.mp hlt)), sub_self]
      rw [multiLocalItoIntegral_apply, Fin.sum_univ_one, show σp 0 0 = 0 from rfl, hω t, hI]
      simp [X]
    | 1 => by
      filter_upwards [hW.localItoIntegral_one_indist hc, hW.eval_zero_ae_eq_zero]
        with ω hω hW0 t _
      rw [multiLocalItoIntegral_apply, Fin.sum_univ_one, show σp 1 0 = 1 from rfl, hω t,
        show X 1 0 ω = 0 from hW0]; simp [X, b]
  have hito := hB.ito_formula_contDiffOn_pi (fun _ ↦ hc) hV (F := F)
    (contDiffOn_heatKernel hc_pos) hX_ad hX_cont hX_mem hσp hb_int hX_eq
  let H_all : ℝ≥0 → Ω → ℝ := fun s ω' ↦ (Iic T).indicator (fun _ ↦
    V.indicator (fderiv ℝ F) (fun a' ↦ predictableLeftSample (X a') s ω')
      (fun a' ↦ σp a' 0 s ω')) s
  let H_lo : ℝ≥0 → Ω → ℝ := fun s ω' ↦ if s ≤ t₀ then H_all s ω' else 0
  let H_hi : ℝ≥0 → Ω → ℝ := fun s ω' ↦ if t₀ < s ∧ s ≤ T then H_all s ω' else 0
  have hH_all := locallyBrownianIntegrable_fderiv_pi_comp_on hV (F := F)
    (contDiffOn_heatKernel hc_pos) hX_ad hX_cont hX_mem (fun a' ↦ hσp a' 0)
  have hH_lo : LocallyBrownianIntegrable ℱ P H_lo := by
    simpa only [WithTop.coe_le_coe] using hH_all.ite_le (isStoppingTime_const ℱ t₀)
  have hH_sub : H_hi = H_all - H_lo := by
    ext s ω'; by_cases hsT : s ≤ T <;> by_cases hst : s ≤ t₀ <;>
      simp [H_hi, H_lo, H_all, hsT, hst, not_lt.mpr, lt_of_not_ge]
  have hdiff_bi := brownianIntegrable_spdeHeatDiff hW hc ht₀ hle hσ ξ x
  have hcongr_hi : hW.localItoIntegral H_hi ≡ᵐ[P]
      hW.itoIntegral (spdeDiffIntegrand ℱ t₀ T (fun _ _ _ ↦ σ) 0 u x) := by
    refine (hW.localItoIntegral_congr_indist hc (hH_sub ▸ hH_all.sub hH_lo)
      hdiff_bi.isStronglyPredictable fun S ↦ ?_).trans
      (hW.localItoIntegral_eq_itoIntegral_indist hc hdiff_bi)
    filter_upwards [hc] with ω hcω
    have hX0_c : Continuous (fun s ↦ X 0 s ω) := continuous_const.max NNReal.continuous_coe
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (progToPredReal_ae_eq_time hσ_sp ω).filter_mono (ae_mono Measure.restrict_le_self),
      (progToPredReal_ae_eq_time h0_sp ω).filter_mono (ae_mono Measure.restrict_le_self)]
      with s _ hσs h0s
    by_cases hst : t₀ < s ∧ s ≤ T
    · have hs_pos : 0 < s := ht₀.trans hst.1
      have hXp : (fun a' : Fin 2 ↦ predictableLeftSample (X a') s ω) = ![(s : ℝ), W s ω] := by
        ext a'; fin_cases a'; exacts [(predictableLeftSample_eq_of_continuous hX0_c s).trans
          (max_eq_right (NNReal.coe_le_coe.mpr hst.1.le)),
          predictableLeftSample_eq_of_continuous hcω s]
      dsimp only [H_hi, H_all]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hst h), indicator_of_mem (hst.2 : s ∈ Iic T), hXp,
        show (fun a' : Fin 2 ↦ σp a' 0 s ω) = ![0, 1] from by ext a'; fin_cases a' <;> rfl,
        indicator_of_mem (NNReal.coe_pos.mpr hs_pos : ![(s : ℝ), W s ω] ∈ V),
        fderiv_heatKernel_e1 hc_pos (NNReal.coe_pos.mpr hs_pos), spdeDiffIntegrand_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd hst h)]
      simp only [Pi.zero_apply]
      rw [hσs, h0s, zero_mul, add_zero, predictableLeftSample_eq_of_continuousWithinAt
        (spdeHeat_clampedDeriv_cwa ht₀ hle hσ x ξ hcω hst.1)]
      dsimp only [spdeClampedDeriv, u]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hst.1.le h), min_eq_left hst.2,
        spdeHeat_deriv1 hs_pos hσ, show spdeHeatFundSol a σ W s x ξ ω =
          heatKernel c x ξ σ ![(s : ℝ), W s ω] from hu_eq hs_pos ω x]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp only [c]; ring
    · simp [H_hi, spdeDiffIntegrand_apply, hst]
  have hito_t0 : hW.itoIntegral (spdeDiffIntegrand ℱ t₀ T (fun _ _ _ ↦ σ) 0 u x) t₀ =ᵐ[P] 0 := by
    filter_upwards [(hW.localItoIntegral_eq_itoIntegral_indist hc hdiff_bi).ae_eq_eval t₀,
      hW.localItoIntegral_eq_zero_on_event_ae hc hdiff_bi.locallyBrownianIntegrable t₀]
      with ω hl hz; rw [← hl]; exact hz fun s hs ↦ by simp [spdeDiffIntegrand_apply, hs.2.not_gt]
  filter_upwards [hito, hc, hW.localItoIntegral_ite_le_indist hc hH_all
      (isStoppingTime_const ℱ t₀), hW.localItoIntegral_sub_indist hc hH_all hH_lo,
    hcongr_hi, hito_t0] with ω hitoω hcω hstoplo hsublo hchi h0ω t ht
  have hsub_eq : F (fun a' ↦ X a' t ω) - F (fun a' ↦ X a' t₀ ω) = u t ω x - u t₀ ω x := by
    rw [show (fun a' : Fin 2 ↦ X a' t ω) = ![(t : ℝ), W t ω] from by
          ext a'; fin_cases a' <;> simp [X, max_eq_right (NNReal.coe_le_coe.mpr ht.1)],
      show (fun a' : Fin 2 ↦ X a' t₀ ω) = ![(t₀ : ℝ), W t₀ ω] from by
          ext a'; fin_cases a' <;> simp [X]]
    dsimp only [F]; rw [← hu_eq (ht₀.trans_le ht.1) ω x, ← hu_eq ht₀ ω x]
  let D (s : ℝ≥0) : ℝ := fderiv ℝ F (fun a' ↦ X a' s ω) (fun a' ↦ b a' s ω) +
    (1 / 2 : ℝ) * ∑ i : Fin 1, fderiv ℝ (fderiv ℝ F) (fun a' ↦ X a' s ω)
      (fun a' ↦ σp a' i s ω) (fun a' ↦ σp a' i s ω)
  have hD_int : IntegrableOn D (Iic T) nnvolume := by
    have hcd1 : ContDiffOn ℝ 1 (fderivWithin ℝ F V) V :=
      (contDiffOn_heatKernel hc_pos).fderivWithin hV.uniqueDiffOn (m := 1) (by norm_cast)
    have hf1 : ContinuousOn (fderiv ℝ F) V :=
      hcd1.continuousOn.congr fun y hy ↦ by rw [fderivWithin_of_isOpen hV hy]
    have hf2 : ContinuousOn (fderiv ℝ (fderiv ℝ F)) V :=
      (hcd1.fderivWithin hV.uniqueDiffOn (m := 0) le_rfl).continuousOn.congr fun y hy ↦ by
        rw [fderivWithin_of_isOpen hV hy]
        exact Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hV.mem_nhds hy) fun _ hz ↦
          (fderivWithin_of_isOpen hV hz).symm)
    have hX_c : Continuous (fun s a' ↦ X a' s ω) := continuous_pi fun a' ↦ by
      fin_cases a'; exacts [continuous_const.max NNReal.continuous_coe, hcω]
    have hmap : MapsTo (fun s a' ↦ X a' s ω) (Icc 0 T) V := fun s _ ↦
      (NNReal.coe_pos.mpr ht₀).trans_le (le_max_left _ _)
    have h1 : IntegrableOn (fun s ↦ fderiv ℝ F (fun a' ↦ X a' s ω) ![1, 0]) (Iic T) nnvolume := by
      rw [← Set.Icc_bot]; exact ((hf1.clm_apply continuousOn_const).comp hX_c.continuousOn
        hmap).integrableOn_Icc
    have h2 : IntegrableOn (fun s ↦ (1 / 2 : ℝ) *
        fderiv ℝ (fderiv ℝ F) (fun a' ↦ X a' s ω) ![0, 1] ![0, 1]) (Iic T) nnvolume := by
      rw [← Set.Icc_bot]; exact (continuousOn_const.mul (((hf2.clm_apply
        continuousOn_const).clm_apply continuousOn_const).comp hX_c.continuousOn
        hmap)).integrableOn_Icc
    refine ((h1.indicator (measurableSet_Ioi (a := t₀))).add h2).congr_fun
      (fun s _ ↦ ?_) measurableSet_Iic
    dsimp only [D, Pi.add_apply]; rw [Fin.sum_univ_one,
      show (fun a' : Fin 2 ↦ σp a' 0 s ω) = ![0, 1] from by ext a'; fin_cases a' <;> rfl]
    congr 1; by_cases hs : t₀ < s
    · rw [Set.indicator_of_mem (hs : s ∈ Ioi t₀),
        show (fun a' : Fin 2 ↦ b a' s ω) = ![1, 0] from by ext a'; fin_cases a' <;> simp [b, hs]]
    · rw [Set.indicator_of_notMem hs, show (fun a' : Fin 2 ↦ b a' s ω) = 0 from by
        ext a'; fin_cases a' <;> simp [b, hs], ContinuousLinearMap.map_zero]
  have hdrift_sub : ∫ s in Iic t, D s ∂nnvolume - ∫ s in Iic t₀, D s ∂nnvolume =
      ∫ s in Ioc t₀ t, spdeEllipticOp (fun _ _ _ ↦ a) 0 0 u s ω x ∂nnvolume := by
    have hIic (r : ℝ≥0) : nnvolume.restrict (Iic r) = nnvolume.restrict (Ioc 0 r) := by
      rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
    rw [hIic t, hIic t₀, ← Ioc_union_Ioc_eq_Ioc zero_le ht.1, setIntegral_union
      (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 t₀) (h2 : _ ∈ Ioc t₀ t) ↦ h1.2.not_gt h2.1)
      measurableSet_Ioc (hD_int.mono_set (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr hle)))
      (hD_int.mono_set (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr ht.2))),
      add_sub_cancel_left]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs_pos : 0 < s := ht₀.trans hs.1; dsimp only [D]
    rw [Fin.sum_univ_one, show (fun a' : Fin 2 ↦ X a' s ω) = ![(s : ℝ), W s ω] from by
        ext a'; fin_cases a' <;> simp [X, max_eq_right (NNReal.coe_le_coe.mpr hs.1.le)],
      show (fun a' : Fin 2 ↦ b a' s ω) = ![1, 0] from by ext a'; fin_cases a' <;> simp [b, hs.1],
      show (fun a' : Fin 2 ↦ σp a' 0 s ω) = ![0, 1] from by ext a'; fin_cases a' <;> rfl,
      fderiv_heatKernel_e0 hc_pos (NNReal.coe_pos.mpr hs_pos),
      fderiv2_heatKernel_e11 hc_pos (NNReal.coe_pos.mpr hs_pos), spdeEllipticOp_apply]
    dsimp only [u]
    rw [spdeHeat_deriv2 hs_pos hσ ω x ξ, show spdeHeatFundSol a σ W s x ξ ω =
      heatKernel c x ξ σ ![(s : ℝ), W s ω] from hu_eq hs_pos ω x]
    simp only [Pi.zero_apply, zero_mul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [c]; field_simp [(sub_pos.mpr hσ).ne', (NNReal.coe_pos.mpr hs_pos).ne']; ring
  have hito_sub : multiLocalItoIntegral hB (fun _ s ω' ↦ H_all s ω') t ω -
      multiLocalItoIntegral hB (fun _ s ω' ↦ H_all s ω') t₀ ω =
      hW.itoIntegral (spdeDiffIntegrand ℱ t₀ T (fun _ _ _ ↦ σ) 0 u x) t ω -
        hW.itoIntegral (spdeDiffIntegrand ℱ t₀ T (fun _ _ _ ↦ σ) 0 u x) t₀ ω := by
    have hst := hstoplo t; have hsub := hsublo t; have ht_hi := hchi t
    rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ (t₀ : WithTop ℝ≥0))
      (WithTop.coe_le_coe.mpr ht.1)] at hst
    simp only [WithTop.coe_le_coe] at hst; rw [Pi.sub_apply, ← hH_sub] at hsub
    simp only [multiLocalItoIntegral_apply, Fin.sum_univ_one]
    change hW.localItoIntegral H_lo t ω = hW.localItoIntegral H_all t₀ ω at hst
    change hW.localItoIntegral H_hi t ω =
      hW.localItoIntegral H_all t ω - hW.localItoIntegral H_lo t ω at hsub
    simp only [Pi.zero_apply] at h0ω; linarith
  have hH_fun : (fun (i : Fin 1) s ω' ↦ (Iic T).indicator (fun _ ↦
      V.indicator (fderiv ℝ F) (fun a' ↦ predictableLeftSample (X a') s ω')
        (fun a' ↦ σp a' i s ω')) s) = fun _ s ω' ↦ H_all s ω' := by ext i s ω'; fin_cases i; rfl
  have hdiff_eq := congrArg₂ (· - ·) (hitoω t ht.2) (hitoω t₀ hle); rw [hH_fun] at hdiff_eq
  dsimp only [D] at hdiff_eq hdrift_sub; dsimp only [u] at hsub_eq hdrift_sub hito_sub; linarith

end StochasticHeatEquation

/-! ### 4. Heat-Equation Matrices, Non-Commutativity, and Numerical Test Parameters -/

section StochasticHeatNumerics

/-- Constant `(d × d)` tridiagonal drift matrix `A^d = (a / h^2) tridiag(1/2, -1, 1/2)`. -/
def spdeHeatDriftMatrix (a₀ b₀ a : ℝ) (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (a / spdeMeshStep a₀ b₀ d ^ 2) • Matrix.of fun i j ↦
    if j.1 = i.1 then (-1 : ℝ) else if j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 then (1 / 2 : ℝ) else 0
@[simp, grind =] theorem spdeHeatDriftMatrix_apply (a₀ b₀ a : ℝ) (d : ℕ) (i j : Fin d) :
    spdeHeatDriftMatrix a₀ b₀ a d i j = (a / spdeMeshStep a₀ b₀ d ^ 2) *
      (if j.1 = i.1 then (-1 : ℝ)
        else if j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 then (1 / 2 : ℝ) else 0) := by
  simp [spdeHeatDriftMatrix]
theorem spdeHeatDriftMatrix_eq_spdeDriftMatrix (a₀ b₀ a : ℝ) (d : ℕ) (t : ℝ≥0) (ω : Ω) :
    spdeDriftMatrix a₀ b₀ (fun _ _ _ ↦ a) 0 0 (d := d) t ω = spdeHeatDriftMatrix a₀ b₀ a d := by
  ext i j; simp only [spdeDriftMatrix_apply, spdeHeatDriftMatrix_apply, Pi.zero_apply]
  split_ifs <;> first | omega | ring

/-- Constant `(d × d)` lower bidiagonal diffusion matrix `B^d = (σ / h) bidiag(-1, 1)`. -/
def spdeHeatDiffMatrix (a₀ b₀ σ : ℝ) (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (σ / spdeMeshStep a₀ b₀ d) • Matrix.of fun i j ↦
    if j.1 = i.1 then (1 : ℝ) else if i.1 = j.1 + 1 then (-1 : ℝ) else 0
@[simp, grind =] theorem spdeHeatDiffMatrix_apply (a₀ b₀ σ : ℝ) (d : ℕ) (i j : Fin d) :
    spdeHeatDiffMatrix a₀ b₀ σ d i j = (σ / spdeMeshStep a₀ b₀ d) *
      (if j.1 = i.1 then (1 : ℝ) else if i.1 = j.1 + 1 then (-1 : ℝ) else 0) := by
  simp [spdeHeatDiffMatrix]
theorem spdeHeatDiffMatrix_eq_spdeDiffMatrix (a₀ b₀ σ : ℝ) (d : ℕ) (t : ℝ≥0) (ω : Ω) :
    spdeDiffMatrix a₀ b₀ (fun _ _ _ ↦ σ) 0 (d := d) t ω = spdeHeatDiffMatrix a₀ b₀ σ d := by
  ext i j; simp only [spdeDiffMatrix_apply, spdeHeatDiffMatrix_apply, Pi.zero_apply]
  split_ifs <;> ring

/-- Non-commutativity of the discrete heat-equation matrices: for `2 ≤ d`, `a₀ < b₀`, `0 < a`,
and `0 < σ`, `[A^d, B^d] ≠ 0` (witnessed at entry `(0, 0)`). -/
theorem spdeHeat_noncommuting {d : ℕ} (hd : 2 ≤ d) {a₀ b₀ a σ : ℝ} (hab : a₀ < b₀)
    (ha : 0 < a) (hσ : 0 < σ) :
    matComm (spdeHeatDriftMatrix a₀ b₀ a d) (spdeHeatDiffMatrix a₀ b₀ σ d) ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  let A := spdeHeatDriftMatrix a₀ b₀ a (m + 2); let B := spdeHeatDiffMatrix a₀ b₀ σ (m + 2)
  let h := spdeMeshStep a₀ b₀ (m + 2)
  have hh : 0 < h := div_pos (sub_pos.mpr hab) (by positivity)
  have hAB : (A * B) 0 0 = -(3 / 2 : ℝ) * (a / h ^ 2) * (σ / h) := by
    have hA0 (k : Fin m) : A 0 k.succ.succ = 0 := by
      simp only [A, spdeHeatDriftMatrix_apply]
      rw [ite_eq_right_iff.mpr (by simp), ite_eq_right_iff.mpr (by simp), mul_zero]
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Finset.sum_eq_zero (fun k _ ↦ by rw [hA0 k, zero_mul]), add_zero]
    simp only [A, B, spdeHeatDriftMatrix_apply, spdeHeatDiffMatrix_apply, Fin.val_zero,
      Fin.val_succ, h]; norm_num; ring
  have hBA : (B * A) 0 0 = -(a / h ^ 2) * (σ / h) := by
    have hB0 (k : Fin (m + 1)) : B 0 k.succ = 0 := by
      simp only [B, spdeHeatDiffMatrix_apply]
      rw [ite_eq_right_iff.mpr (by simp), ite_eq_right_iff.mpr (by simp), mul_zero]
    rw [Matrix.mul_apply, Fin.sum_univ_succ,
      Finset.sum_eq_zero (fun k _ ↦ by rw [hB0 k, zero_mul]), add_zero]
    simp only [A, B, spdeHeatDriftMatrix_apply, spdeHeatDiffMatrix_apply, Fin.val_zero, h]
    norm_num; ring
  intro hzero; have hentry := congrFun (congrFun hzero 0) 0
  simp only [matComm_def, Matrix.sub_apply, Matrix.zero_apply] at hentry; rw [hAB, hBA] at hentry
  linarith [show (0 : ℝ) < (1 / 2 : ℝ) * (a / h ^ 2) * (σ / h) by positivity]

/-- Integrated fundamental-solution matrix `(I^d_t)_{i,j}` (`\label{eq:int_fund_sol}`). -/
def spdeFundIntMatrix (a₀ b₀ : ℝ) (p : ℝ≥0 → ℝ → ℝ → Ω → ℝ) (d : ℕ) (t : ℝ≥0) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦
  ∫ ξ in ((1 / 2 : ℝ) * (spdeMeshPoint a₀ b₀ d j.1 + spdeMeshPoint a₀ b₀ d (j.1 + 1)))..
    ((1 / 2 : ℝ) * (spdeMeshPoint a₀ b₀ d (j.1 + 1) + spdeMeshPoint a₀ b₀ d (j.1 + 2))),
    p t (spdeMeshPoint a₀ b₀ d (i.1 + 1)) ξ ω
@[simp, grind =] theorem spdeFundIntMatrix_apply (a₀ b₀ : ℝ) (p : ℝ≥0 → ℝ → ℝ → Ω → ℝ) (d : ℕ)
    (t : ℝ≥0) (ω : Ω) (i j : Fin d) : spdeFundIntMatrix a₀ b₀ p d t ω i j =
      ∫ ξ in ((1 / 2 : ℝ) * (spdeMeshPoint a₀ b₀ d j.1 + spdeMeshPoint a₀ b₀ d (j.1 + 1)))..
        ((1 / 2 : ℝ) * (spdeMeshPoint a₀ b₀ d (j.1 + 1) + spdeMeshPoint a₀ b₀ d (j.1 + 2))),
        p t (spdeMeshPoint a₀ b₀ d (i.1 + 1)) ξ ω := by unfold spdeFundIntMatrix; rfl

/-- Integrated fundamental-solution matrix `I^d_t` specialized to `spdeHeatFundSol`. -/
def spdeHeatFundIntMatrix (a₀ b₀ a σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (d : ℕ) (t : ℝ≥0) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ := spdeFundIntMatrix a₀ b₀ (spdeHeatFundSol a σ W) d t ω
@[simp, grind =] theorem spdeHeatFundIntMatrix_apply (a₀ b₀ a σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (d : ℕ)
    (t : ℝ≥0) (ω : Ω) (i j : Fin d) : spdeHeatFundIntMatrix a₀ b₀ a σ W d t ω i j =
      spdeFundIntMatrix a₀ b₀ (spdeHeatFundSol a σ W) d t ω i j := by
  unfold spdeHeatFundIntMatrix; rfl
private lemma continuous_spdeHeatFundSol_xi (a σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x : ℝ)
    (ω : Ω) : Continuous (fun ξ ↦ spdeHeatFundSol a σ W t x ξ ω) := by
  simp_rw [spdeHeatFundSol_apply]
  by_cases hv : Real.toNNReal ((a - σ ^ 2) * (t : ℝ)) = 0
  · simp only [hv, gaussianPDFReal_zero_var]; exact continuous_const
  · simp_rw [gaussianPDFReal_def]; exact continuous_const.mul (Real.continuous_exp.comp
      ((((continuous_const.sub (continuous_id.sub continuous_const)).pow 2).neg).div_const _))
theorem intervalIntegrable_spdeHeatFundSol (a σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x : ℝ) (ω : Ω)
    (α β : ℝ) : IntervalIntegrable (fun ξ ↦ spdeHeatFundSol a σ W t x ξ ω) volume α β :=
  (continuous_spdeHeatFundSol_xi a σ W t x ω).intervalIntegrable α β
theorem spdeHeatFundIntMatrix_pos {a₀ b₀ a σ : ℝ} (W : ℝ≥0 → Ω → ℝ) {d : ℕ} (hab : a₀ < b₀)
    {t : ℝ≥0} (ht : 0 < t) (hσ : σ ^ 2 < a) (ω : Ω) (i j : Fin d) :
    0 < spdeHeatFundIntMatrix a₀ b₀ a σ W d t ω i j := by
  rw [spdeHeatFundIntMatrix_apply, spdeFundIntMatrix_apply]
  have hh : 0 < (b₀ - a₀) / ((d : ℝ) + 1) := div_pos (sub_pos.mpr hab) (by positivity)
  have hlt : (1 / 2 : ℝ) * (spdeMeshPoint a₀ b₀ d j.1 + spdeMeshPoint a₀ b₀ d (j.1 + 1)) <
      (1 / 2 : ℝ) * (spdeMeshPoint a₀ b₀ d (j.1 + 1) + spdeMeshPoint a₀ b₀ d (j.1 + 2)) := by
    simp only [spdeMeshPoint_def]; push_cast; linarith
  exact intervalIntegral.integral_pos hlt (continuous_spdeHeatFundSol_xi a σ W t _ ω).continuousOn
    (fun ξ _ ↦ spdeHeatFundSol_nonneg a σ W t _ ξ ω)
    ⟨_, left_mem_Icc.mpr hlt.le, spdeHeatFundSol_pos a σ W ht hσ _ _ ω⟩

/-- Central `κ`-row projection `Matrix (Fin κ) (Fin d) ℝ` (`κ ≤ d`, `magnus_final.tex`
lines 2837–2838). -/
def spdeCentralProj (d κ : ℕ) (hκ : κ ≤ d) (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin κ) (Fin d) ℝ := Matrix.of fun i j ↦ M ⟨(d - κ) / 2 + i.1, by omega⟩ j
@[simp, grind =] theorem spdeCentralProj_apply (d κ : ℕ) (hκ : κ ≤ d)
    (M : Matrix (Fin d) (Fin d) ℝ) (i : Fin κ) (j : Fin d) :
    spdeCentralProj d κ hκ M i j = M ⟨(d - κ) / 2 + i.1, by omega⟩ j := by
  unfold spdeCentralProj; rfl
theorem spdeCentralProj_pos_frobNorm {d κ : ℕ} (hκ_pos : 0 < κ) (hκ : κ ≤ d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i j, 0 < M i j) :
    0 < Matrix.matrixFrobNorm (spdeCentralProj d κ hκ M) := by
  refine lt_of_le_of_ne (Matrix.matrixFrobNorm_nonneg _) fun heq ↦ ?_
  have he := congrFun (congrFun (Matrix.matrixFrobNorm_eq_zero_iff.mp heq.symm)
    ⟨0, hκ_pos⟩) ⟨0, lt_of_lt_of_le hκ_pos hκ⟩
  rw [spdeCentralProj_apply, Matrix.zero_apply] at he; exact (hM _ _).ne' he

/-- Central Frobenius relative error `Err^d` (`\label{eq:err_spde_def}`, `magnus_final.tex`
lines 2824–2839). -/
def spdeCentralError (d κ : ℕ) (hκ : κ ≤ d) (Iref Xapp : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Matrix.matrixFrobNorm (spdeCentralProj d κ hκ Iref - spdeCentralProj d κ hκ Xapp) /
    Matrix.matrixFrobNorm (spdeCentralProj d κ hκ Iref)
theorem spdeCentralError_def (d κ : ℕ) (hκ : κ ≤ d) (Iref Xapp : Matrix (Fin d) (Fin d) ℝ) :
    spdeCentralError d κ hκ Iref Xapp =
      Matrix.matrixFrobNorm (spdeCentralProj d κ hκ Iref - spdeCentralProj d κ hκ Xapp) /
        Matrix.matrixFrobNorm (spdeCentralProj d κ hκ Iref) := by unfold spdeCentralError; rfl
theorem spdeCentralError_nonneg (d κ : ℕ) (hκ : κ ≤ d) (Iref Xapp : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ spdeCentralError d κ hκ Iref Xapp :=
  div_nonneg (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)
@[simp, grind =] theorem spdeCentralError_self (d κ : ℕ) (hκ : κ ≤ d)
    (Iref : Matrix (Fin d) (Fin d) ℝ) : spdeCentralError d κ hκ Iref Iref = 0 := by
  rw [spdeCentralError_def, sub_self, Matrix.matrixFrobNorm_zero, zero_div]

/-- Left domain endpoint `a = -2` (`\label{eq:parameters_spdes}`, line 2848). -/
@[expose] def spdeParamA : ℝ := -2
/-- Right domain endpoint `b = 2` (`\label{eq:parameters_spdes}`, line 2848). -/
@[expose] def spdeParamB : ℝ := 2
/-- Diffusion coefficient `a = 0.2` (`\label{eq:parameters_spdes}`, line 2848). -/
@[expose] def spdeParamDiff : ℝ := 0.2
/-- Stochastic volatility `σ = 0.15` (`\label{eq:parameters_spdes}`, line 2848). -/
@[expose] def spdeParamSigma : ℝ := 0.15
/-- Central row count `κ = ⌊d / 2⌋` (`magnus_final.tex` line 2851). -/
@[expose] def spdeParamKappa (d : ℕ) : ℕ := d / 2
theorem spdeParamA_lt_spdeParamB : spdeParamA < spdeParamB := by norm_num [spdeParamA, spdeParamB]
theorem spdeParamDiff_pos : 0 < spdeParamDiff := by norm_num [spdeParamDiff]
theorem spdeParamSigma_pos : 0 < spdeParamSigma := by norm_num [spdeParamSigma]
theorem spdeParamSigma_sq_lt_spdeParamDiff : spdeParamSigma ^ 2 < spdeParamDiff := by
  norm_num [spdeParamSigma, spdeParamDiff]
theorem spdeHeat_noncommuting_params {d : ℕ} (hd : 2 ≤ d) :
    matComm (spdeHeatDriftMatrix spdeParamA spdeParamB spdeParamDiff d)
      (spdeHeatDiffMatrix spdeParamA spdeParamB spdeParamSigma d) ≠ 0 :=
  spdeHeat_noncommuting hd spdeParamA_lt_spdeParamB spdeParamDiff_pos spdeParamSigma_pos
theorem spdeHeatFundSol_params_solves_spde (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {t₀ T : ℝ≥0} (ht₀ : 0 < t₀) (hle : t₀ ≤ T)
    (ξ : ℝ) : IsSPDECauchySolution ℱ P hW t₀ T (fun _ _ _ ↦ spdeParamDiff) 0 0
      (fun _ _ _ ↦ spdeParamSigma) 0
      (fun t ω x ↦ spdeHeatFundSol spdeParamDiff spdeParamSigma W t x ξ ω) :=
  spdeHeatFundSol_solves_spde hW hc ht₀ hle spdeParamSigma_sq_lt_spdeParamDiff ξ

end StochasticHeatNumerics

end Papers.arxiv_2001_01098

end
