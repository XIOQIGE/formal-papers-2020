module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenzhen Lu, Yongguang Yu, YangQuan Chen,
   Guojian Ren, Conghui Xu, Shuhui Wang, Zhe Yin, "A fractional-order SEIHDR model for COVID-19
   with inter-city networked coupling effects", arXiv:2004.12308 (v1),
   https://arxiv.org/abs/2004.12308. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.MatignonStability
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2004_12308.Model
public import Papers.arxiv_2004_12308.NGMStability
public import Papers.arxiv_2004_12308.Preliminaries

import PaperLib.Analysis.ODE.LocalStability
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import PaperLib.Probability.Queueing.HypoexponentialRate
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Stability Analysis, Sensitivity Indices, and Section 3.2 Notes

Formalizes Section 3.2 (Theorem 3.3, Remark 3.1, Remark 3.2, and all Section 3.2 discrepancy
counterexamples) of Lu et al. (`arXiv:2004.12308v1`).

## Main declarations

* `Papers.arxiv_2004_12308.seihdrToCoord`, `Papers.arxiv_2004_12308.seihdrFromCoord`,
  `Papers.arxiv_2004_12308.seihdrCoordRhs`, `Papers.arxiv_2004_12308.seihdrJacobianAtDFE`,
  `Papers.arxiv_2004_12308.hasFDerivAt_seihdrRhs_at_dfe`: coordinate encoding of the SEIHDR
  vector field, $6n \times 6n$ Jacobian $J^0(t)$ at $E^0$, and exact Fréchet derivative.
* `Papers.arxiv_2004_12308.infectedJacobianEI`,
  `Papers.arxiv_2004_12308.infectedJacobianEIH`,
  `Papers.arxiv_2004_12308.infectedJacobianEI_isHurwitzStable_of_R0_lt_one`,
  `Papers.arxiv_2004_12308.infectedJacobianEI_isMatignonStable_of_R0_lt_one`,
  `Papers.arxiv_2004_12308.infectedJacobianEIH_isHurwitzStable_of_R0_lt_one`,
  `Papers.arxiv_2004_12308.infectedJacobianEIH_isMatignonStable_of_R0_lt_one`,
  `Papers.arxiv_2004_12308.infectedEI_linear_caputo_tendsto_zero`,
  `Papers.arxiv_2004_12308.infectedEI_linear_ode_tendsto_zero`,
  `Papers.arxiv_2004_12308.infectedEI_nonlinear_localExpDecay`,
  `Papers.arxiv_2004_12308.sampleSEIHDR_dfe_stable`: Hurwitz and Matignon stability of the
  infected subsystems for $R_0 < 1$, linear/auxiliary-RHS decay, and concrete $2$-city witness.
* `Papers.arxiv_2004_12308.seihdrJacobianAtDFE_not_isMatignonStable`,
  `Papers.arxiv_2004_12308.not_diseaseFreeEquilibrium_locally_attracting`,
  `Papers.arxiv_2004_12308.not_infectedJacobianEI_isMatignonStable_at_R0_eq_one`,
  `Papers.arxiv_2004_12308.not_paper_s3_mul_s4_formula`,
  `Papers.arxiv_2004_12308.not_paper_J0_RD_signs`: Section 3.2 stability boundary, neutral
  manifold, sign, and algebraic misprint counterexamples.
* `Papers.arxiv_2004_12308.isolatedCityR0`,
  `Papers.arxiv_2004_12308.basicReproductionNumber_of_decoupled`,
  `Papers.arxiv_2004_12308.basicReproductionNumber_fin_one`,
  `Papers.arxiv_2004_12308.isolatedCityJacobianEI_isMatignonStable_iff`: Remark 3.1
  isolated-city reproduction number and sharp threshold characterization $R_0^k < 1$.
* `Papers.arxiv_2004_12308.cityR0`, `Papers.arxiv_2004_12308.sensitivity_beta_eq_one`,
  `Papers.arxiv_2004_12308.sensitivity_mu1_eq`, `Papers.arxiv_2004_12308.sensitivity_mu2_eq`,
  `Papers.arxiv_2004_12308.sensitivity_r_eq`, `Papers.arxiv_2004_12308.sensitivity_delta_eq`,
  `Papers.arxiv_2004_12308.not_paper_sensitivity_mu2`,
  `Papers.arxiv_2004_12308.not_paper_sensitivity_r`,
  `Papers.arxiv_2004_12308.cityR0_mul_beta`, `Papers.arxiv_2004_12308.cityR0_mul_all_rates`,
  `Papers.arxiv_2004_12308.not_paper_individual_rate_scaling`: Remark 3.2 normalized
  sensitivity indices, scaling identities, and counterexamples.

## Source correspondence

* `ND_luzhenzhen-submitted_version.tex` (`arXiv:2004.12308v1`):
  - Section 3.2, Theorem 3.3 (lines 271–295); Remark 3.1 (lines 296–298); Remark 3.2 (300–318).

## Formalization notes

* Line 279 prints $F_1 - V_1$ for $F_1 - V_{10}$; lines 282–283 print $-V_{41}, -V_{51}, -V_{61},
  -V_{71}$ where the exact Fréchet derivative has positive entries (`not_paper_J0_RD_signs`).
* Theorem 3.3 (lines 271–295) claims local asymptotic stability of $E^0$ for $R_0 \le 1$, whereas
  $J^0$ always has zero eigenvalues (`seihdrJacobianAtDFE_not_isMatignonStable`), $E^0$ lies on a
  neutral equilibrium continuum (`not_diseaseFreeEquilibrium_locally_attracting`), and the $(E, I)$
  subsystem is unstable at $R_0 = 1$ (`not_infectedJacobianEI_isMatignonStable_at_R0_eq_one`).
* Line 291 misprints $V_{10} V_{21}$ as $V_{20} V_{21}$ (`not_paper_s3_mul_s4_formula`).
* Remark 3.1 (line 298) claims $R_0^k \le 1$ instead of $R_0^k < 1$
  (`isolatedCityJacobianEI_isMatignonStable_iff`).
* Remark 3.2 prints "dependent from" (line 300) and $\partial \mu_{2k}$ in $A_{\delta_k}$ (line
  315), omits $\mu_{2k}$ in $A_{\mu_{2k}}$ (`not_paper_sensitivity_mu2`), omits $(\mu_{1k} + r_k)$
  in $A_{r_k}$ (`not_paper_sensitivity_r`), and misstates single-rate scaling
  (`not_paper_individual_rate_scaling`).
-/

public section

namespace Papers.arxiv_2004_12308

open Filter Function MeasureTheory Metric Set
open scoped Matrix NNReal Topology

noncomputable section

/-! ### 1. Coordinate Encoding, Full Jacobian $J^0(t)$, and Infected Subsystems -/

section JacobianAndSubsystems

variable {n : ℕ}

/-- Coordinate encoding of `Fin n → CityState` into `Fin 6 × Fin n → ℝ`. -/
def seihdrToCoord (x : Fin n → CityState) : Fin 6 × Fin n → ℝ :=
  fun p ↦ (x p.2).toFin6 p.1

lemma seihdrToCoord_def (x : Fin n → CityState) :
    seihdrToCoord x = fun p ↦ (x p.2).toFin6 p.1 := by rfl

@[simp]
lemma seihdrToCoord_apply (x : Fin n → CityState) (p : Fin 6 × Fin n) :
    seihdrToCoord x p = (x p.2).toFin6 p.1 := by rfl

/-- Coordinate decoding of `Fin 6 × Fin n → ℝ` into `Fin n → CityState`. -/
def seihdrFromCoord (v : Fin 6 × Fin n → ℝ) (k : Fin n) : CityState :=
  CityState.ofFin6 fun i ↦ v (i, k)

lemma seihdrFromCoord_def (v : Fin 6 × Fin n → ℝ) :
    seihdrFromCoord v = fun k ↦ CityState.ofFin6 fun i ↦ v (i, k) := by rfl

@[simp]
lemma seihdrFromCoord_apply (v : Fin 6 × Fin n → ℝ) (k : Fin n) :
    seihdrFromCoord v k = CityState.ofFin6 fun i ↦ v (i, k) := by rfl

@[simp]
lemma seihdrFromCoord_seihdrToCoord (x : Fin n → CityState) :
    seihdrFromCoord (seihdrToCoord x) = x := by
  funext k; exact CityState.ofFin6_toFin6 (x k)

@[simp]
lemma seihdrToCoord_seihdrFromCoord (v : Fin 6 × Fin n → ℝ) :
    seihdrToCoord (seihdrFromCoord v) = v := by
  ext ⟨i, k⟩
  simp only [seihdrToCoord_apply, seihdrFromCoord_apply, CityState.toFin6_ofFin6]

/-- SEIHDR vector field expressed on coordinate vectors `Fin 6 × Fin n → ℝ`. -/
def seihdrCoordRhs (p : SEIHDRParams n) (t : ℝ) (v : Fin 6 × Fin n → ℝ) :
    Fin 6 × Fin n → ℝ :=
  seihdrToCoord (seihdrRhs p t (seihdrFromCoord v))

lemma seihdrCoordRhs_def (p : SEIHDRParams n) (t : ℝ) (v : Fin 6 × Fin n → ℝ) :
    seihdrCoordRhs p t v = seihdrToCoord (seihdrRhs p t (seihdrFromCoord v)) := by rfl

@[simp]
lemma seihdrCoordRhs_apply (p : SEIHDRParams n) (t : ℝ) (v : Fin 6 × Fin n → ℝ)
    (q : Fin 6 × Fin n) :
    seihdrCoordRhs p t v q = (seihdrRhs p t (seihdrFromCoord v) q.2).toFin6 q.1 := by rfl

theorem seihdrCoordRhs_dfe (p : SEIHDRParams n) (t : ℝ) (S₀ : Fin n → ℝ) :
    seihdrCoordRhs p t (seihdrToCoord (diseaseFreeEquilibrium S₀)) = 0 := by
  rw [seihdrCoordRhs_def, seihdrFromCoord_seihdrToCoord, seihdrRhs_diseaseFreeEquilibrium]
  ext ⟨i, k⟩; fin_cases i <;> rfl

/-- Exact $6n \times 6n$ Jacobian matrix $J^0(t)$ of the SEIHDR system at the disease-free
equilibrium $E^0$, indexed by `Fin 6 × Fin n` with blocks `0 = S, 1 = E, 2 = I, 3 = H, 4 = R,
5 = D`. -/
def seihdrJacobianAtDFE (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin 6 × Fin n) (Fin 6 × Fin n) ℝ :=
  Matrix.of fun ⟨i, k⟩ ⟨j, m⟩ ↦
    match i.1, j.1 with
    | 0, 1 => -(dfeInfectionMatrix p S₀ k m)
    | 0, 2 => -(dfeInfectionMatrix p S₀ k m)
    | 1, 1 => dfeInfectionMatrix p S₀ k m - ngmV10 p k m
    | 1, 2 => dfeInfectionMatrix p S₀ k m
    | 2, 1 => -(ngmV20 p k m)
    | 2, 2 => -(ngmV21 p k m)
    | 3, 2 => -(ngmV30 p k m)
    | 3, 3 => -(ngmV31 p t k m)
    | 4, 3 => if k = m then p.lam k t else 0
    | 5, 1 => if k = m then p.μ₁ k else 0
    | 5, 2 => if k = m then p.μ₂ k else 0
    | 5, 3 => if k = m then p.κ k t else 0
    | _, _ => 0

lemma seihdrJacobianAtDFE_def (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (t : ℝ) :
    seihdrJacobianAtDFE p S₀ t = Matrix.of fun ⟨i, k⟩ ⟨j, m⟩ ↦
      match i.1, j.1 with
      | 0, 1 => -(dfeInfectionMatrix p S₀ k m)
      | 0, 2 => -(dfeInfectionMatrix p S₀ k m)
      | 1, 1 => dfeInfectionMatrix p S₀ k m - ngmV10 p k m
      | 1, 2 => dfeInfectionMatrix p S₀ k m
      | 2, 1 => -(ngmV20 p k m)
      | 2, 2 => -(ngmV21 p k m)
      | 3, 2 => -(ngmV30 p k m)
      | 3, 3 => -(ngmV31 p t k m)
      | 4, 3 => if k = m then p.lam k t else 0
      | 5, 1 => if k = m then p.μ₁ k else 0
      | 5, 2 => if k = m then p.μ₂ k else 0
      | 5, 3 => if k = m then p.κ k t else 0
      | _, _ => 0 := by rfl

@[simp]
lemma seihdrJacobianAtDFE_apply (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (t : ℝ)
    (i j : Fin 6) (k m : Fin n) :
    seihdrJacobianAtDFE p S₀ t (i, k) (j, m) =
      match i.1, j.1 with
      | 0, 1 => -(dfeInfectionMatrix p S₀ k m)
      | 0, 2 => -(dfeInfectionMatrix p S₀ k m)
      | 1, 1 => dfeInfectionMatrix p S₀ k m - ngmV10 p k m
      | 1, 2 => dfeInfectionMatrix p S₀ k m
      | 2, 1 => -(ngmV20 p k m)
      | 2, 2 => -(ngmV21 p k m)
      | 3, 2 => -(ngmV30 p k m)
      | 3, 3 => -(ngmV31 p t k m)
      | 4, 3 => if k = m then p.lam k t else 0
      | 5, 1 => if k = m then p.μ₁ k else 0
      | 5, 2 => if k = m then p.μ₂ k else 0
      | 5, 3 => if k = m then p.κ k t else 0
      | _, _ => 0 := by rfl

private lemma toFin6_dfe (S₀ : Fin n → ℝ) (i : Fin 6) (k : Fin n) :
    (diseaseFreeEquilibrium S₀ k).toFin6 i = if i = 0 then S₀ k else 0 := by
  fin_cases i <;> rfl

private lemma hasFDerivAt_forceOfInfection_coord (p : SEIHDRParams n) (S₀ : Fin n → ℝ)
    (k : Fin n) :
    HasFDerivAt (fun v : Fin 6 × Fin n → ℝ ↦ forceOfInfection p (seihdrFromCoord v) k)
      (∑ j : Fin n, dfeInfectionMatrix p S₀ k j •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (1, j) +
         ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (2, j)))
      (seihdrToCoord (diseaseFreeEquilibrium S₀)) := by
  let v₀ := seihdrToCoord (diseaseFreeEquilibrium S₀)
  let pr := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6 × Fin n) (φ := fun _ ↦ ℝ)
  have hterm : ∀ j : Fin n,
      HasFDerivAt (fun v : Fin 6 × Fin n → ℝ ↦
          p.β k j * ((seihdrFromCoord v k).S * (seihdrFromCoord v j).I / p.N k +
            (seihdrFromCoord v k).S * (seihdrFromCoord v j).E / p.N k))
        (dfeInfectionMatrix p S₀ k j • (pr (1, j) + pr (2, j))) v₀ := fun j ↦ by
    have hmulI := ((pr (0, k)).hasFDerivAt (x := v₀)).mul ((pr (2, j)).hasFDerivAt (x := v₀))
    have hmulE := ((pr (0, k)).hasFDerivAt (x := v₀)).mul ((pr (1, j)).hasFDerivAt (x := v₀))
    have hcomb :=
      ((hmulI.mul_const (p.N k)⁻¹).add (hmulE.mul_const (p.N k)⁻¹)).const_mul (p.β k j)
    refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)).congr_fderiv ?_
    · simp only [div_eq_mul_inv]; rfl
    · ext h
      have hv0S : v₀ (0, k) = S₀ k := rfl
      have hv0E : v₀ (1, j) = 0 := rfl
      have hv0I : v₀ (2, j) = 0 := rfl
      simp only [FunLike.coe_smul, Pi.smul_apply, add_apply, ContinuousLinearMap.proj_apply, pr,
        dfeInfectionMatrix_apply, smul_eq_mul, hv0S, hv0E, hv0I, zero_mul, add_zero]
      ring
  simpa only [forceOfInfection_def] using
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j

/-- Exact Fréchet derivative of the $6n$-dimensional SEIHDR vector field at the disease-free
equilibrium $E^0$ equals `(seihdrJacobianAtDFE p S₀ t).mulVecLin.toContinuousLinearMap`. -/
theorem hasFDerivAt_seihdrRhs_at_dfe (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (t : ℝ) :
    HasFDerivAt (seihdrCoordRhs p t)
      (LinearMap.toContinuousLinearMap (seihdrJacobianAtDFE p S₀ t).mulVecLin)
      (seihdrToCoord (diseaseFreeEquilibrium S₀)) := by
  let v₀ := seihdrToCoord (diseaseFreeEquilibrium S₀)
  let pr := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6 × Fin n) (φ := fun _ ↦ ℝ)
  rw [hasFDerivAt_pi']
  intro ⟨i, k⟩
  have hmulVec : ∀ (i₀ : Fin 6) (h : Fin 6 × Fin n → ℝ),
      (LinearMap.toContinuousLinearMap (seihdrJacobianAtDFE p S₀ t).mulVecLin) h (i₀, k) =
        (∑ m : Fin n, seihdrJacobianAtDFE p S₀ t (i₀, k) (0, m) * h (0, m)) +
        (∑ m : Fin n, seihdrJacobianAtDFE p S₀ t (i₀, k) (1, m) * h (1, m)) +
        (∑ m : Fin n, seihdrJacobianAtDFE p S₀ t (i₀, k) (2, m) * h (2, m)) +
        (∑ m : Fin n, seihdrJacobianAtDFE p S₀ t (i₀, k) (3, m) * h (3, m)) +
        (∑ m : Fin n, seihdrJacobianAtDFE p S₀ t (i₀, k) (4, m) * h (4, m)) +
        (∑ m : Fin n, seihdrJacobianAtDFE p S₀ t (i₀, k) (5, m) * h (5, m)) := fun i₀ h ↦ by
    change (seihdrJacobianAtDFE p S₀ t *ᵥ h) (i₀, k) = _
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_six]
  have hfoi := hasFDerivAt_forceOfInfection_coord p S₀ k
  have hd1 := (pr (1, k)).hasFDerivAt (x := v₀)
  have hd2 := (pr (2, k)).hasFDerivAt (x := v₀)
  have hd3 := (pr (3, k)).hasFDerivAt (x := v₀)
  fin_cases i <;> dsimp only
  · refine (hfoi.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext h
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hmulVec]
    simp [Finset.sum_add_distrib]
    ring
  · have hcomp := (hfoi.sub (hd1.const_mul (p.μ₁ k))).sub (hd1.const_mul (p.r k))
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext h
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hmulVec]
    simp [pr, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  · have hcomp :=
      ((hd1.const_mul (p.r k)).sub (hd2.const_mul (p.δ k))).sub (hd2.const_mul (p.μ₂ k))
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext h
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hmulVec]
    simp [pr]
    ring
  · have hcomp :=
      ((hd2.const_mul (p.δ k)).sub (hd3.const_mul (p.lam k t))).sub (hd3.const_mul (p.κ k t))
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext h
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hmulVec]
    simp [pr]
    ring
  · refine ((hd3.const_mul (p.lam k t)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext h
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hmulVec]
    simp [pr]
  · have hcomp :=
      ((hd1.const_mul (p.μ₁ k)).add (hd2.const_mul (p.μ₂ k))).add (hd3.const_mul (p.κ k t))
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext h
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hmulVec]
    simp [pr]

/-- Infected $(E, I)$ subsystem Jacobian $J_{EI} = F_{(2)} - V_{(2)}$ at $E^0$. -/
def infectedJacobianEI (p : SEIHDRParams n) (S₀ : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  ngmF2 p S₀ - ngmV2 p

lemma infectedJacobianEI_def (p : SEIHDRParams n) (S₀ : Fin n → ℝ) :
    infectedJacobianEI p S₀ = ngmF2 p S₀ - ngmV2 p := by rfl

@[simp]
lemma infectedJacobianEI_apply (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (i j : Fin n ⊕ Fin n) :
    infectedJacobianEI p S₀ i j = ngmF2 p S₀ i j - ngmV2 p i j := by rfl

/-- Block-matrix form of `infectedJacobianEI`:
$\begin{pmatrix} F_1 - V_{10} & F_1 \\ -V_{20} & -V_{21} \end{pmatrix}$. -/
theorem infectedJacobianEI_eq_fromBlocks (p : SEIHDRParams n) (S₀ : Fin n → ℝ) :
    infectedJacobianEI p S₀ =
      Matrix.fromBlocks (dfeInfectionMatrix p S₀ - ngmV10 p) (dfeInfectionMatrix p S₀)
        (-ngmV20 p) (-ngmV21 p) := by
  rw [infectedJacobianEI_def, ngmF2_def, ngmV2_def]
  ext i j; rcases i with k | k <;> rcases j with m | m <;> simp

/-- Infected $(E, I, H)$ subsystem Jacobian $J_{EIH}(t) = F - V(t)$ at $E^0$. -/
def infectedJacobianEIH (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin n ⊕ Fin n ⊕ Fin n) (Fin n ⊕ Fin n ⊕ Fin n) ℝ :=
  ngmF3 p S₀ - ngmV3 p t

lemma infectedJacobianEIH_def (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (t : ℝ) :
    infectedJacobianEIH p S₀ t = ngmF3 p S₀ - ngmV3 p t := by rfl

@[simp]
lemma infectedJacobianEIH_apply (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (t : ℝ)
    (i j : Fin n ⊕ Fin n ⊕ Fin n) :
    infectedJacobianEIH p S₀ t i j = ngmF3 p S₀ i j - ngmV3 p t i j := by rfl

/-- Block-matrix form of `infectedJacobianEIH`. -/
theorem infectedJacobianEIH_eq_fromBlocks (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (t : ℝ) :
    infectedJacobianEIH p S₀ t =
      Matrix.fromBlocks (dfeInfectionMatrix p S₀ - ngmV10 p)
        (Matrix.fromCols (dfeInfectionMatrix p S₀) 0)
        (Matrix.fromRows (-ngmV20 p) 0)
        (Matrix.fromBlocks (-ngmV21 p) 0 (-ngmV30 p) (-ngmV31 p t)) := by
  rw [infectedJacobianEIH_def, ngmF3_def, ngmV3_def]
  ext i j; rcases i with k | (k | k) <;> rcases j with m | (m | m) <;> simp

end JacobianAndSubsystems

/-! ### 2. Theorem 3.3: Infected Subsystem Stability for $R_0 < 1$ -/

section Theorem33Stability

variable {n : ℕ}

private lemma le_norm_add_ofReal_of_re_nonneg {z : ℂ} {c : ℝ} (hz : 0 ≤ z.re) :
    c ≤ ‖z + (c : ℂ)‖ := by
  have hre : c ≤ (z + (c : ℂ)).re := by simp [hz]
  exact hre.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))

private lemma mulVec_pow_nonneg_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {u : ι → ℝ} (hu : ∀ i, u i ≤ (A *ᵥ u) i) :
    ∀ (m : ℕ) (i : ι), u i ≤ ((A ^ m) *ᵥ u) i
  | 0, i => by simp
  | m + 1, i => by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hstep : (A *ᵥ u) i ≤ (A *ᵥ ((A ^ m) *ᵥ u)) i := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (mulVec_pow_nonneg_le hA hu m j) (hA i j)
    exact (hu i).trans hstep

/-- **Theorem 3.3 (Hurwitz stability of the $(E, I)$ infected subsystem)**: for valid parameters
with $S_0 \ge 0$ and $R_0 < 1$, the infected $(E, I)$ Jacobian `infectedJacobianEI p S₀` is
Hurwitz stable (every eigenvalue has strictly negative real part). -/
theorem infectedJacobianEI_isHurwitzStable_of_R0_lt_one {p : SEIHDRParams n} {S₀ : Fin n → ℝ}
    (hp : IsValidSEIHDRParams p) (hS₀ : ∀ k, 0 ≤ S₀ k)
    (hR₀ : basicReproductionNumber p S₀ < 1) :
    (infectedJacobianEI p S₀).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z w hw_ne hw_eig
  by_contra hre_not
  have hre : 0 ≤ z.re := not_lt.mp hre_not
  let wE : Fin n → ℂ := fun k ↦ w (Sum.inl k)
  let wI : Fin n → ℂ := fun k ↦ w (Sum.inr k)
  have hE_eq : ∀ k : Fin n, (z + ((p.μ₁ k + p.r k : ℝ) : ℂ)) * wE k =
      ∑ j : Fin n, ((p.β k j * S₀ k / p.N k : ℝ) : ℂ) * (wE j + wI j) := fun k ↦ by
    have hk := congrFun hw_eig (Sum.inl k)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      infectedJacobianEI_apply, ngmF2_apply, ngmV2_apply, Fintype.sum_sum_type, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, dfeInfectionMatrix_apply,
      ngmV10_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero] at hk
    have hdiag : (∑ x : Fin n, ((if k = x then p.μ₁ k + p.r k else 0 : ℝ) : ℂ) *
        w (Sum.inl x)) = ((p.μ₁ k + p.r k : ℝ) : ℂ) * w (Sum.inl k) := by
      rw [Finset.sum_congr rfl fun x _ ↦ show ((if k = x then p.μ₁ k + p.r k else 0 : ℝ) : ℂ) *
          w (Sum.inl x) = if k = x then ((p.μ₁ k + p.r k : ℝ) : ℂ) * w (Sum.inl x) else 0 from
        by split_ifs <;> simp, Finset.sum_ite_eq]
      simp
    rw [hdiag] at hk
    have hsplit : (∑ x : Fin n, ((p.β k x * S₀ k / p.N k : ℝ) : ℂ) * w (Sum.inl x)) +
        ∑ x : Fin n, ((p.β k x * S₀ k / p.N k : ℝ) : ℂ) * w (Sum.inr x) =
        ∑ j : Fin n, ((p.β k j * S₀ k / p.N k : ℝ) : ℂ) * (wE j + wI j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [wE, wI]; ring
    rw [hsplit] at hk; dsimp only [wE, wI]; linear_combination -hk
  have hI_eq : ∀ j : Fin n,
      (z + ((p.δ j + p.μ₂ j : ℝ) : ℂ)) * wI j = ((p.r j : ℝ) : ℂ) * wE j := fun j ↦ by
    have hj := congrFun hw_eig (Sum.inr j)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      infectedJacobianEI_apply, ngmF2_apply, ngmV2_apply, Fintype.sum_sum_type, zero_sub,
      Pi.smul_apply, smul_eq_mul] at hj
    have h20 : (∑ m : Fin n, ((-ngmV20 p j m : ℝ) : ℂ) * w (Sum.inl m)) =
        ((p.r j : ℝ) : ℂ) * w (Sum.inl j) := by
      rw [Finset.sum_congr rfl fun m _ ↦ show ((-ngmV20 p j m : ℝ) : ℂ) * w (Sum.inl m) =
          if j = m then ((p.r j : ℝ) : ℂ) * w (Sum.inl m) else 0 from
        by rw [ngmV20_apply]; split_ifs <;> simp, Finset.sum_ite_eq]
      simp
    have h21 : (∑ m : Fin n, ((-ngmV21 p j m : ℝ) : ℂ) * w (Sum.inr m)) =
        -((p.δ j + p.μ₂ j : ℝ) : ℂ) * w (Sum.inr j) := by
      rw [Finset.sum_congr rfl fun m _ ↦ show ((-ngmV21 p j m : ℝ) : ℂ) * w (Sum.inr m) =
          if j = m then -((p.δ j + p.μ₂ j : ℝ) : ℂ) * w (Sum.inr m) else 0 from
        by rw [ngmV21_apply]; split_ifs <;> simp, Finset.sum_ite_eq]
      simp
    rw [h20, h21] at hj; dsimp only [wE, wI]; linear_combination -hj
  have hwE_ne : wE ≠ 0 := by
    intro h0; apply hw_ne; ext x; rcases x with k | j
    · exact congrFun h0 k
    · have hj := hI_eq j
      have h0j : wE j = 0 := congrFun h0 j
      rw [h0j, mul_zero] at hj
      have hne : z + ((p.δ j + p.μ₂ j : ℝ) : ℂ) ≠ 0 := fun hz0 ↦ by
        have hpos : 0 < p.δ j + p.μ₂ j := add_pos (hp.hδ_pos j) (hp.hμ₂_pos j)
        have hle := le_norm_add_ofReal_of_re_nonneg (c := p.δ j + p.μ₂ j) hre
        rw [hz0, norm_zero] at hle; linarith
      exact (mul_eq_zero.mp hj).resolve_left hne
  have hwI_norm_le : ∀ j : Fin n, ‖wI j‖ ≤ (p.r j / (p.δ j + p.μ₂ j)) * ‖wE j‖ := fun j ↦ by
    have hpos : 0 < p.δ j + p.μ₂ j := add_pos (hp.hδ_pos j) (hp.hμ₂_pos j)
    have hnorm := congrArg norm (hI_eq j)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp.hr_pos j).le] at hnorm
    have hcoef := le_norm_add_ofReal_of_re_nonneg (c := p.δ j + p.μ₂ j) hre
    have hmul : (p.δ j + p.μ₂ j) * ‖wI j‖ ≤ p.r j * ‖wE j‖ :=
      (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans_eq hnorm
    exact ((le_div_iff₀' hpos).mpr hmul).trans_eq (by ring)
  let u : Fin n → ℝ := fun j ↦ (p.μ₁ j + p.r j) * ‖wE j‖
  have hu_nonneg : ∀ j, 0 ≤ u j := fun j ↦
    mul_nonneg (add_pos (hp.hμ₁_pos j) (hp.hr_pos j)).le (norm_nonneg _)
  have hu_le : ∀ k : Fin n, u k ≤ (ngmMatrix p S₀ *ᵥ u) k := fun k ↦ by
    have hnorm := congrArg norm (hE_eq k)
    rw [norm_mul] at hnorm
    have hcoef_k := le_norm_add_ofReal_of_re_nonneg (c := p.μ₁ k + p.r k) hre
    have hsum_le : ‖∑ j : Fin n, ((p.β k j * S₀ k / p.N k : ℝ) : ℂ) * (wE j + wI j)‖ ≤
        ∑ j : Fin n, (p.β k j * S₀ k / p.N k) * (‖wE j‖ + ‖wI j‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hnn := div_nonneg (mul_nonneg (hp.hβ_nonneg k j) (hS₀ k)) (hp.hN_pos k).le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hnn
    calc u k = (p.μ₁ k + p.r k) * ‖wE k‖ := rfl
      _ ≤ ‖z + ((p.μ₁ k + p.r k : ℝ) : ℂ)‖ * ‖wE k‖ :=
          mul_le_mul_of_nonneg_right hcoef_k (norm_nonneg _)
      _ = ‖∑ j : Fin n, ((p.β k j * S₀ k / p.N k : ℝ) : ℂ) * (wE j + wI j)‖ := hnorm
      _ ≤ ∑ j : Fin n, (p.β k j * S₀ k / p.N k) * (‖wE j‖ + ‖wI j‖) := hsum_le
      _ ≤ ∑ j : Fin n, (p.β k j * S₀ k / p.N k) *
            (‖wE j‖ + (p.r j / (p.δ j + p.μ₂ j)) * ‖wE j‖) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (hwI_norm_le j))
            (div_nonneg (mul_nonneg (hp.hβ_nonneg k j) (hS₀ k)) (hp.hN_pos k).le)
      _ = (ngmMatrix p S₀ *ᵥ u) k := by
          simp only [Matrix.mulVec, dotProduct, ngmMatrix_apply, u]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hd : p.δ j + p.μ₂ j ≠ 0 := (add_pos (hp.hδ_pos j) (hp.hμ₂_pos j)).ne'
          have hm : p.μ₁ j + p.r j ≠ 0 := (add_pos (hp.hμ₁_pos j) (hp.hr_pos j)).ne'
          field_simp [hd, hm]
  have hu_pos_sum : 0 < ∑ j : Fin n, u j := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hwE_ne
    have huk := mul_pos (add_pos (hp.hμ₁_pos k) (hp.hr_pos k)) (norm_pos_iff.mpr hk)
    exact huk.trans_le (Finset.single_le_sum (fun j _ ↦ hu_nonneg j) (Finset.mem_univ k))
  have hpow_le : ∀ m : ℕ, 1 ≤ ((ngmMatrix p S₀) ^ m).l1OpNorm := fun m ↦ by
    let A := (ngmMatrix p S₀) ^ m
    have hsum_le : ∑ i : Fin n, u i ≤ ∑ i : Fin n, (A *ᵥ u) i :=
      Finset.sum_le_sum fun i _ ↦ mulVec_pow_nonneg_le (ngmMatrix_nonneg hp hS₀) hu_le m i
    have hcol_le : ∀ j : Fin n, ∑ i : Fin n, |A i j| ≤ A.l1OpNorm := fun j ↦ by
      rw [Matrix.l1OpNorm_eq_sup_sum]
      have hnn : (∑ i : Fin n, |A i j|) = ↑(∑ i : Fin n, ‖A i j‖₊) := by
        simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
      rw [hnn]
      exact NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun c : Fin n ↦ ∑ i : Fin n, ‖A i c‖₊) (Finset.mem_univ j))
    have hmul : ∑ i : Fin n, (A *ᵥ u) i ≤ A.l1OpNorm * ∑ j : Fin n, u j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hu_nonneg j)
      exact (Finset.sum_le_sum fun i _ ↦ le_abs_self (A i j)).trans (hcol_le j)
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hsum_le.trans hmul) hu_pos_sum
  let q : ℝ := (basicReproductionNumber p S₀ + 1) / 2
  have hq_pos : 0 < q := by have hnn := basicReproductionNumber_nonneg p S₀; dsimp [q]; linarith
  have hq_lt : q < 1 := by dsimp [q]; linarith
  have hspec_lt : (ngmMatrix p S₀).realSpectralRadius < q := by
    rw [← basicReproductionNumber_def]; dsimp [q]; linarith
  obtain ⟨N, hN1, hN_bound⟩ :=
    Matrix.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt (ngmMatrix p S₀) hspec_lt
  have hN_pow : q ^ N < 1 := pow_lt_one₀ hq_pos.le hq_lt (by omega)
  linarith [hpow_le N, hN_bound N le_rfl]

/-- **Theorem 3.3 (Matignon stability of the $(E, I)$ infected subsystem)**: for valid parameters
with $S_0 \ge 0$ and $R_0 < 1$, `infectedJacobianEI p S₀` is Matignon stable of order
$p.\alpha \in (0, 1]$. -/
theorem infectedJacobianEI_isMatignonStable_of_R0_lt_one {p : SEIHDRParams n} {S₀ : Fin n → ℝ}
    (hp : IsValidSEIHDRParams p) (hS₀ : ∀ k, 0 ≤ S₀ k)
    (hR₀ : basicReproductionNumber p S₀ < 1) :
    (infectedJacobianEI p S₀).IsMatignonStable p.α :=
  (infectedJacobianEI_isHurwitzStable_of_R0_lt_one hp hS₀ hR₀).isMatignonStable hp.hα_le

/-- **Theorem 3.3 (Hurwitz stability of the $(E, I, H)$ infected subsystem)**: when additionally
$\lambda_k(t) + \kappa_k(t) > 0$ for every city $k$, the $3n \times 3n$ infected Jacobian
`infectedJacobianEIH p S₀ t` is Hurwitz stable for $R_0 < 1$. -/
theorem infectedJacobianEIH_isHurwitzStable_of_R0_lt_one {p : SEIHDRParams n}
    {S₀ : Fin n → ℝ} {t : ℝ} (hp : IsValidSEIHDRParams p) (hS₀ : ∀ k, 0 ≤ S₀ k)
    (hH : ∀ k, 0 < p.lam k t + p.κ k t) (hR₀ : basicReproductionNumber p S₀ < 1) :
    (infectedJacobianEIH p S₀ t).IsHurwitzStable := by
  have hEI := (Matrix.isHurwitzStable_iff_forall_eigenvector (infectedJacobianEI p S₀)).mp
    (infectedJacobianEI_isHurwitzStable_of_R0_lt_one hp hS₀ hR₀)
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z w hw_ne hw_eig
  let wEI : Fin n ⊕ Fin n → ℂ := Sum.elim (fun k ↦ w (Sum.inl k)) (fun k ↦ w (Sum.inr (Sum.inl k)))
  by_cases hEI_zero : wEI = 0
  · have hwH_ne : ∃ k : Fin n, w (Sum.inr (Sum.inr k)) ≠ 0 := by
      by_contra hnone; push Not at hnone; apply hw_ne; ext x
      rcases x with k | (k | k)
      · exact congrFun hEI_zero (Sum.inl k)
      · exact congrFun hEI_zero (Sum.inr k)
      · exact hnone k
    obtain ⟨k, hk_ne⟩ := hwH_ne
    have hrow := congrFun hw_eig (Sum.inr (Sum.inr k))
    have hwI_k : w (Sum.inr (Sum.inl k)) = 0 := congrFun hEI_zero (Sum.inr k)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      infectedJacobianEIH_apply, ngmF3_apply, ngmV3_apply, Fintype.sum_sum_type, zero_sub,
      neg_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add, Pi.smul_apply,
      smul_eq_mul] at hrow
    have h30 : (∑ m : Fin n, ((-ngmV30 p k m : ℝ) : ℂ) * w (Sum.inr (Sum.inl m))) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [ngmV30_apply]; split_ifs with hkm
      · subst hkm; rw [hwI_k, mul_zero]
      · simp
    have h31 : (∑ m : Fin n, ((-ngmV31 p t k m : ℝ) : ℂ) * w (Sum.inr (Sum.inr m))) =
        -((p.lam k t + p.κ k t : ℝ) : ℂ) * w (Sum.inr (Sum.inr k)) := by
      have hite : ∀ m : Fin n, ((-ngmV31 p t k m : ℝ) : ℂ) * w (Sum.inr (Sum.inr m)) =
          if k = m then -((p.lam k t + p.κ k t : ℝ) : ℂ) * w (Sum.inr (Sum.inr m)) else 0 :=
        fun m ↦ by rw [ngmV31_apply]; split_ifs <;> simp
      rw [Finset.sum_congr rfl fun m _ ↦ hite m, Finset.sum_ite_eq]; simp
    rw [h30, h31, zero_add] at hrow
    have hz_eq : z = -((p.lam k t + p.κ k t : ℝ) : ℂ) := mul_right_cancel₀ hk_ne hrow.symm
    rw [hz_eq]; simp only [Complex.neg_re, Complex.ofReal_re, neg_lt_zero]; exact hH k
  · refine hEI z wEI hEI_zero ?_
    ext x
    rcases x with k | k
    · have hk := congrFun hw_eig (Sum.inl k)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        infectedJacobianEIH_apply, ngmF3_apply, ngmV3_apply, Fintype.sum_sum_type, sub_zero,
        Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero, Pi.smul_apply,
        smul_eq_mul] at hk
      simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        infectedJacobianEI_apply, ngmF2_apply, ngmV2_apply, Fintype.sum_sum_type, sub_zero,
        Pi.smul_apply, smul_eq_mul, wEI, Sum.elim_inl, Sum.elim_inr] using hk
    · have hk := congrFun hw_eig (Sum.inr (Sum.inl k))
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        infectedJacobianEIH_apply, ngmF3_apply, ngmV3_apply, Fintype.sum_sum_type, zero_sub,
        neg_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero, Pi.smul_apply,
        smul_eq_mul] at hk
      simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        infectedJacobianEI_apply, ngmF2_apply, ngmV2_apply, Fintype.sum_sum_type, zero_sub,
        Pi.smul_apply, smul_eq_mul, wEI, Sum.elim_inl, Sum.elim_inr] using hk

/-- **Theorem 3.3 (Matignon stability of the $(E, I, H)$ infected subsystem)**: when
$\lambda_k(t) + \kappa_k(t) > 0$ for all $k$ and $R_0 < 1$, `infectedJacobianEIH p S₀ t` is
Matignon stable of order $p.\alpha \in (0, 1]$. -/
theorem infectedJacobianEIH_isMatignonStable_of_R0_lt_one {p : SEIHDRParams n}
    {S₀ : Fin n → ℝ} {t : ℝ} (hp : IsValidSEIHDRParams p) (hS₀ : ∀ k, 0 ≤ S₀ k)
    (hH : ∀ k, 0 < p.lam k t + p.κ k t) (hR₀ : basicReproductionNumber p S₀ < 1) :
    (infectedJacobianEIH p S₀ t).IsMatignonStable p.α :=
  (infectedJacobianEIH_isHurwitzStable_of_R0_lt_one hp hS₀ hH hR₀).isMatignonStable hp.hα_le

/-- Linear Caputo fractional asymptotic decay to $0$ on the $(E, I)$ infected subsystem for
$0 < \alpha < 1$ and $R_0 < 1$. -/
theorem infectedEI_linear_caputo_tendsto_zero {p : SEIHDRParams n} {S₀ : Fin n → ℝ}
    (hp : IsValidSEIHDRParams p) (hα1 : p.α < 1) (hS₀ : ∀ k, 0 ≤ S₀ k)
    (hR₀ : basicReproductionNumber p S₀ < 1) {a : ℝ} {y : ℝ → Fin n ⊕ Fin n → ℝ}
    (hy : (infectedJacobianEI p S₀).IsCaputoLinearSol p.α a y) :
    Tendsto y atTop (𝓝 0) :=
  (infectedJacobianEI_isMatignonStable_of_R0_lt_one hp hS₀ hR₀).tendsto_atTop_zero
    hp.hα_pos hα1 hy

/-- Linear integer-order ($\alpha = 1$) exponential asymptotic decay to $0$ on the $(E, I)$
infected subsystem for $R_0 < 1$. -/
theorem infectedEI_linear_ode_tendsto_zero {p : SEIHDRParams n} {S₀ : Fin n → ℝ}
    (hp : IsValidSEIHDRParams p) (hS₀ : ∀ k, 0 ≤ S₀ k)
    (hR₀ : basicReproductionNumber p S₀ < 1) {y : ℝ → Fin n ⊕ Fin n → ℝ}
    (hy : ∀ s : ℝ, HasDerivAt y ((infectedJacobianEI p S₀) *ᵥ y s) s) :
    Tendsto y atTop (𝓝 0) :=
  (infectedJacobianEI_isHurwitzStable_of_R0_lt_one hp hS₀ hR₀).tendsto_atTop_zero hy

/-- Infected $(E, I)$ vector field with susceptible counts held at $S_0$. -/
def infectedEIRhs (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) :
    Fin n ⊕ Fin n → ℝ :=
  Sum.elim
    (fun k ↦ (seihdrRhs p 0 (fun j ↦ ⟨S₀ j, v (Sum.inl j), v (Sum.inr j), 0, 0, 0⟩) k).E)
    (fun k ↦ (seihdrRhs p 0 (fun j ↦ ⟨S₀ j, v (Sum.inl j), v (Sum.inr j), 0, 0, 0⟩) k).I)

lemma infectedEIRhs_def (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) :
    infectedEIRhs p S₀ v = Sum.elim
      (fun k ↦ (seihdrRhs p 0 (fun j ↦ ⟨S₀ j, v (Sum.inl j), v (Sum.inr j), 0, 0, 0⟩) k).E)
      (fun k ↦ (seihdrRhs p 0 (fun j ↦ ⟨S₀ j, v (Sum.inl j), v (Sum.inr j), 0, 0, 0⟩) k).I) :=
  by rfl

@[simp]
lemma infectedEIRhs_apply (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ)
    (x : Fin n ⊕ Fin n) :
    infectedEIRhs p S₀ v x = match x with
      | Sum.inl k =>
          (seihdrRhs p 0 (fun j ↦ ⟨S₀ j, v (Sum.inl j), v (Sum.inr j), 0, 0, 0⟩) k).E
      | Sum.inr k =>
          (seihdrRhs p 0 (fun j ↦ ⟨S₀ j, v (Sum.inl j), v (Sum.inr j), 0, 0, 0⟩) k).I := by
  cases x <;> rfl

/-- Nonlinear conservation-coupled $(E, I)$ vector field on the $(H, R, D) = (0, 0, 0)$ sector
with $S_k = S_0(k) - E_k - I_k$. -/
def infectedEINonlinearRhs (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) :
    Fin n ⊕ Fin n → ℝ :=
  Sum.elim
    (fun k ↦ (seihdrRhs p 0
      (fun j ↦ ⟨S₀ j - v (Sum.inl j) - v (Sum.inr j), v (Sum.inl j), v (Sum.inr j), 0, 0, 0⟩)
      k).E)
    (fun k ↦ (seihdrRhs p 0
      (fun j ↦ ⟨S₀ j - v (Sum.inl j) - v (Sum.inr j), v (Sum.inl j), v (Sum.inr j), 0, 0, 0⟩)
      k).I)

lemma infectedEINonlinearRhs_def (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) :
    infectedEINonlinearRhs p S₀ v = Sum.elim
      (fun k ↦ (seihdrRhs p 0
        (fun j ↦ ⟨S₀ j - v (Sum.inl j) - v (Sum.inr j), v (Sum.inl j), v (Sum.inr j), 0, 0, 0⟩)
        k).E)
      (fun k ↦ (seihdrRhs p 0
        (fun j ↦ ⟨S₀ j - v (Sum.inl j) - v (Sum.inr j), v (Sum.inl j), v (Sum.inr j), 0, 0, 0⟩)
        k).I) := by rfl

@[simp]
lemma infectedEINonlinearRhs_apply (p : SEIHDRParams n) (S₀ : Fin n → ℝ)
    (v : Fin n ⊕ Fin n → ℝ) (x : Fin n ⊕ Fin n) :
    infectedEINonlinearRhs p S₀ v x = match x with
      | Sum.inl k => (seihdrRhs p 0
          (fun j ↦ ⟨S₀ j - v (Sum.inl j) - v (Sum.inr j),
            v (Sum.inl j), v (Sum.inr j), 0, 0, 0⟩) k).E
      | Sum.inr k => (seihdrRhs p 0
          (fun j ↦ ⟨S₀ j - v (Sum.inl j) - v (Sum.inr j),
            v (Sum.inl j), v (Sum.inr j), 0, 0, 0⟩) k).I := by
  cases x <;> rfl

private lemma hasFDerivAt_infectedEI_with_S (p : SEIHDRParams n) (S₀ : Fin n → ℝ)
    (Sfun : (Fin n ⊕ Fin n → ℝ) → Fin n → ℝ)
    (hS_diff : ∀ k, DifferentiableAt ℝ (fun v ↦ Sfun v k) 0)
    (hS_zero : ∀ k, Sfun 0 k = S₀ k) :
    let f : (Fin n ⊕ Fin n → ℝ) → (Fin n ⊕ Fin n → ℝ) := fun v ↦ Sum.elim
      (fun k ↦ (seihdrRhs p 0 (fun j ↦ ⟨Sfun v j, v (Sum.inl j), v (Sum.inr j), 0, 0, 0⟩) k).E)
      (fun k ↦ (seihdrRhs p 0 (fun j ↦ ⟨Sfun v j, v (Sum.inl j), v (Sum.inr j), 0, 0, 0⟩) k).I)
    f 0 = 0 ∧
      HasFDerivAt f (LinearMap.toContinuousLinearMap (infectedJacobianEI p S₀).mulVecLin) 0 := by
  intro f
  let pr := ContinuousLinearMap.proj (R := ℝ) (ι := Fin n ⊕ Fin n) (φ := fun _ ↦ ℝ)
  have hf0 : f 0 = 0 := by
    ext x; rcases x with k | k <;> simp [f, seihdrRhs_E, seihdrRhs_I, forceOfInfection_def]
  refine ⟨hf0, ?_⟩
  rw [hasFDerivAt_pi']
  intro x; rcases x with k | k
  · have hterm : ∀ j : Fin n,
        HasFDerivAt (fun v : Fin n ⊕ Fin n → ℝ ↦
            p.β k j * (Sfun v k * v (Sum.inr j) / p.N k +
              Sfun v k * v (Sum.inl j) / p.N k))
          (dfeInfectionMatrix p S₀ k j • (pr (Sum.inl j) + pr (Sum.inr j))) 0 := fun j ↦ by
      have hmulI := (hS_diff k).hasFDerivAt.mul ((pr (Sum.inr j)).hasFDerivAt (x := 0))
      have hmulE := (hS_diff k).hasFDerivAt.mul ((pr (Sum.inl j)).hasFDerivAt (x := 0))
      have hcomb :=
        ((hmulI.mul_const (p.N k)⁻¹).add (hmulE.mul_const (p.N k)⁻¹)).const_mul (p.β k j)
      refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)).congr_fderiv ?_
      · simp [pr, div_eq_mul_inv]
      · ext h
        simp only [FunLike.coe_smul, Pi.smul_apply, add_apply, ContinuousLinearMap.proj_apply, pr,
          dfeInfectionMatrix_apply, smul_eq_mul, hS_zero k, Pi.zero_apply, zero_mul, add_zero]
        ring
    have hfoi := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
    have hdEk := (pr (Sum.inl k)).hasFDerivAt (x := 0)
    have hfull := (hfoi.sub (hdEk.const_mul (p.μ₁ k))).sub (hdEk.const_mul (p.r k))
    refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)).congr_fderiv ?_
    · simp [pr, f, seihdrRhs_E, forceOfInfection_def]
    · ext h
      change _ = (infectedJacobianEI p S₀ *ᵥ h) (Sum.inl k)
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      simp [pr, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
  · have hdEk := (pr (Sum.inl k)).hasFDerivAt (x := 0)
    have hdIk := (pr (Sum.inr k)).hasFDerivAt (x := 0)
    have hfull :=
      ((hdEk.const_mul (p.r k)).sub (hdIk.const_mul (p.δ k))).sub (hdIk.const_mul (p.μ₂ k))
    refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)).congr_fderiv ?_
    · simp [pr, f, seihdrRhs_I]
    · ext h
      change _ = (infectedJacobianEI p S₀ *ᵥ h) (Sum.inr k)
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      simp [pr, Finset.sum_neg_distrib, ite_mul]
      ring

/-- Local nonlinear exponential decay on the conservation-coupled $(E, I)$ subsystem around $E^0$
when $R_0 < 1$ and $\alpha = 1$. -/
theorem infectedEI_nonlinear_localExpDecay {p : SEIHDRParams n} {S₀ : Fin n → ℝ}
    (hp : IsValidSEIHDRParams p) (hS₀ : ∀ k, 0 ≤ S₀ k)
    (hR₀ : basicReproductionNumber p S₀ < 1) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ a > (0 : ℝ),
      ∀ y : ℝ → Fin n ⊕ Fin n → ℝ, ContinuousOn y (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt y (infectedEINonlinearRhs p S₀ (y t)) (Set.Ici 0) t) →
        ‖y 0‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖y t‖ < r ∧ ‖y t‖ ≤ K * Real.exp (-a * t) * ‖y 0‖ := by
  have hS_diff : ∀ k : Fin n,
      DifferentiableAt ℝ (fun v : Fin n ⊕ Fin n → ℝ ↦ S₀ k - v (Sum.inl k) - v (Sum.inr k)) 0 :=
    fun k ↦ ((differentiableAt_const (S₀ k)).sub
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inl k)).differentiableAt).sub
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inr k)).differentiableAt
  obtain ⟨hf0, hfderiv⟩ := hasFDerivAt_infectedEI_with_S p S₀
    (fun v k ↦ S₀ k - v (Sum.inl k) - v (Sum.inr k)) hS_diff (fun k ↦ by simp)
  change infectedEINonlinearRhs p S₀ 0 = 0 at hf0
  change HasFDerivAt (infectedEINonlinearRhs p S₀) _ 0 at hfderiv
  simpa only [sub_zero] using
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr hf0 hfderiv
      (infectedJacobianEI_isHurwitzStable_of_R0_lt_one hp hS₀ hR₀)

/-- Local exponential decay on the fixed-$S_0$ $(E, I)$ subsystem when $R_0 < 1$ and
$\alpha = 1$. -/
theorem infectedEI_fixedS_localExpDecay {p : SEIHDRParams n} {S₀ : Fin n → ℝ}
    (hp : IsValidSEIHDRParams p) (hS₀ : ∀ k, 0 ≤ S₀ k)
    (hR₀ : basicReproductionNumber p S₀ < 1) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ a > (0 : ℝ),
      ∀ y : ℝ → Fin n ⊕ Fin n → ℝ, ContinuousOn y (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt y (infectedEIRhs p S₀ (y t)) (Set.Ici 0) t) →
        ‖y 0‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖y t‖ < r ∧ ‖y t‖ ≤ K * Real.exp (-a * t) * ‖y 0‖ := by
  obtain ⟨hf0, hfderiv⟩ := hasFDerivAt_infectedEI_with_S p S₀ (fun _ ↦ S₀)
    (fun k ↦ differentiableAt_const (S₀ k)) (fun _ ↦ rfl)
  change infectedEIRhs p S₀ 0 = 0 at hf0
  change HasFDerivAt (infectedEIRhs p S₀) _ 0 at hfderiv
  simpa only [sub_zero] using
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr hf0 hfderiv
      (infectedJacobianEI_isHurwitzStable_of_R0_lt_one hp hS₀ hR₀)

private lemma sample_beta (k j : Fin 2) :
    sampleSEIHDRParams.β k j = if k = j then 1 / 4 else 1 / 20 := rfl

private lemma sample_N (k : Fin 2) : sampleSEIHDRParams.N k = 1000 := rfl

private lemma sample_mu1 (k : Fin 2) : sampleSEIHDRParams.μ₁ k = 1 / 100 := rfl

private lemma sample_mu2 (k : Fin 2) : sampleSEIHDRParams.μ₂ k = 1 / 50 := rfl

private lemma sample_r (k : Fin 2) : sampleSEIHDRParams.r k = 1 / 5 := rfl

private lemma sample_delta (k : Fin 2) : sampleSEIHDRParams.δ k = 1 / 4 := rfl

private lemma sample_kappa (k : Fin 2) (t : ℝ) :
    sampleSEIHDRParams.κ k t = (1 / 50) * Real.exp (-(1 / 10) * t) := rfl

/-- Non-vacuous stability witness on `sampleSEIHDRParams`: with $S_0 \equiv 300$, we have
$R_0 = 47 / 63 < 1$ and both `infectedJacobianEI` and `infectedJacobianEIH` are Hurwitz and
Matignon stable for all $t \ge 0$. -/
theorem sampleSEIHDR_dfe_stable :
    let S₀ : Fin 2 → ℝ := fun _ ↦ 300
    basicReproductionNumber sampleSEIHDRParams S₀ = 47 / 63 ∧
      basicReproductionNumber sampleSEIHDRParams S₀ < 1 ∧
      (infectedJacobianEI sampleSEIHDRParams S₀).IsHurwitzStable ∧
      (infectedJacobianEI sampleSEIHDRParams S₀).IsMatignonStable sampleSEIHDRParams.α ∧
      ∀ t ≥ (0 : ℝ), (infectedJacobianEIH sampleSEIHDRParams S₀ t).IsHurwitzStable ∧
        (infectedJacobianEIH sampleSEIHDRParams S₀ t).IsMatignonStable sampleSEIHDRParams.α := by
  intro S₀
  have hS₀ : ∀ k : Fin 2, 0 ≤ S₀ k := fun _ ↦ by norm_num [S₀]
  have hR0_eq : basicReproductionNumber sampleSEIHDRParams S₀ = 47 / 63 := by
    rw [basicReproductionNumber_def]
    refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
      (ngmMatrix_nonneg sampleValidSEIHDRParams hS₀) (v := fun _ ↦ 1) (fun _ ↦ zero_lt_one) ?_
    ext k
    fin_cases k <;> simp [ngmMatrix_apply, sample_beta, sample_N, sample_mu1, sample_mu2,
      sample_r, sample_delta, S₀, Matrix.mulVec, dotProduct] <;> norm_num
  have hR0_lt : basicReproductionNumber sampleSEIHDRParams S₀ < 1 := by rw [hR0_eq]; norm_num
  have hH : ∀ t ≥ (0 : ℝ), ∀ k : Fin 2,
      0 < sampleSEIHDRParams.lam k t + sampleSEIHDRParams.κ k t := fun t ht k ↦ by
    have hl := sampleValidSEIHDRParams.hlam_nonneg k t ht
    have hk : 0 < sampleSEIHDRParams.κ k t := by
      rw [sample_kappa]; exact mul_pos (by norm_num) (Real.exp_pos _)
    linarith
  refine ⟨hR0_eq, hR0_lt,
    infectedJacobianEI_isHurwitzStable_of_R0_lt_one sampleValidSEIHDRParams hS₀ hR0_lt,
    infectedJacobianEI_isMatignonStable_of_R0_lt_one sampleValidSEIHDRParams hS₀ hR0_lt,
    fun t ht ↦ ⟨infectedJacobianEIH_isHurwitzStable_of_R0_lt_one sampleValidSEIHDRParams hS₀
      (hH t ht) hR0_lt,
      infectedJacobianEIH_isMatignonStable_of_R0_lt_one sampleValidSEIHDRParams hS₀
      (hH t ht) hR0_lt⟩⟩

end Theorem33Stability

/-! ### 3. Theorem 3.3 Formalization Note Counterexamples -/

section Theorem33Notes

private def oneCityUnitParams (β₀ : ℝ) : SEIHDRParams 1 where
  α := 1 / 2
  β := Matrix.of fun _ _ ↦ β₀
  N := fun _ ↦ 1
  μ₁ := fun _ ↦ 1
  μ₂ := fun _ ↦ 1
  r := fun _ ↦ 1
  δ := fun _ ↦ 1
  lam := fun _ _ ↦ 1
  κ := fun _ _ ↦ 1
  M₁ := fun _ ↦ 1
  M₂ := fun _ ↦ 1

private lemma isValid_oneCityUnit {β₀ : ℝ} (hβ : 0 ≤ β₀) :
    IsValidSEIHDRParams (oneCityUnitParams β₀) :=
  { hα_pos := by norm_num [oneCityUnitParams], hα_le := by norm_num [oneCityUnitParams],
    hβ_nonneg := fun _ _ ↦ hβ, hN_pos := fun _ ↦ zero_lt_one,
    hμ₁_pos := fun _ ↦ zero_lt_one, hμ₂_pos := fun _ ↦ zero_lt_one,
    hr_pos := fun _ ↦ zero_lt_one, hδ_pos := fun _ ↦ zero_lt_one,
    hM₁_pos := fun _ ↦ zero_lt_one, hM₂_pos := fun _ ↦ zero_lt_one,
    hlam_cont := fun _ ↦ continuous_const, hκ_cont := fun _ ↦ continuous_const,
    hlam_nonneg := fun _ _ _ ↦ zero_le_one, hκ_nonneg := fun _ _ _ ↦ zero_le_one,
    hlam_bound := fun _ _ _ ↦ by norm_num [oneCityUnitParams],
    hκ_bound := fun _ _ _ ↦ by norm_num [oneCityUnitParams] }

/-- **Theorem 3.3 Note (full $J^0$ always has zero eigenvalues)**: for any $n \ge 1$ and any
valid parameters (even when $R_0 < 1$), `seihdrJacobianAtDFE p S₀ t` annihilates the susceptible
coordinate vector `Pi.single (0, 0) 1`, so it is neither Matignon stable nor Hurwitz stable. -/
theorem seihdrJacobianAtDFE_not_isMatignonStable {n : ℕ} [NeZero n] {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) (S₀ : Fin n → ℝ) (t : ℝ) :
    (∃ v : Fin 6 × Fin n → ℝ, v ≠ 0 ∧ (seihdrJacobianAtDFE p S₀ t) *ᵥ v = 0) ∧
      ¬ (seihdrJacobianAtDFE p S₀ t).IsMatignonStable p.α ∧
      ¬ (seihdrJacobianAtDFE p S₀ t).IsHurwitzStable := by
  let v : Fin 6 × Fin n → ℝ := Pi.single ((0 : Fin 6), (0 : Fin n)) 1
  have hv_ne : v ≠ 0 := fun h0 ↦ by have h := congrFun h0 ((0 : Fin 6), (0 : Fin n)); simp [v] at h
  have hmv : (seihdrJacobianAtDFE p S₀ t) *ᵥ v = (0 : ℝ) • v := by
    rw [zero_smul]; ext ⟨i, k⟩; rw [Matrix.mulVec, dotProduct]
    have hite : ∀ q : Fin 6 × Fin n, seihdrJacobianAtDFE p S₀ t (i, k) q * v q =
        if q = ((0 : Fin 6), (0 : Fin n)) then seihdrJacobianAtDFE p S₀ t (i, k) q else 0 :=
      fun q ↦ by by_cases hq : q = ((0 : Fin 6), (0 : Fin n)) <;> simp [v, hq]
    rw [Finset.sum_congr rfl fun q _ ↦ hite q, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, seihdrJacobianAtDFE_apply]
    fin_cases i <;> simp
  have hnm := Matrix.not_isMatignonStable_of_nonneg_eigenvalue hp.hα_pos le_rfl hv_ne hmv
  have hnh : ¬ (seihdrJacobianAtDFE p S₀ t).IsHurwitzStable := by
    rw [← Matrix.isMatignonStable_one_iff_isHurwitzStable]
    exact Matrix.not_isMatignonStable_of_nonneg_eigenvalue zero_lt_one le_rfl hv_ne hmv
  exact ⟨⟨v, hv_ne, by simpa only [zero_smul] using hmv⟩, hnm, hnh⟩

/-- **Theorem 3.3 Note ($E^0$ is not locally attracting)**: for any $n \ge 1$, any parameters
`p` (in particular all valid parameters), and any $\varepsilon > 0$, every
$\varepsilon$-neighborhood of `diseaseFreeEquilibrium S₀` contains another constant disease-free
equilibrium solving the full nonautonomous Volterra–Caputo system and ODE that fails to converge to
$E^0$. -/
theorem not_diseaseFreeEquilibrium_locally_attracting {n : ℕ} [NeZero n] (p : SEIHDRParams n)
    (S₀ : Fin n → ℝ) :
    ∀ ε > 0, ∃ y : ℝ → Fin 6 × Fin n → ℝ,
      0 < ‖y 0 - seihdrToCoord (diseaseFreeEquilibrium S₀)‖ ∧
      ‖y 0 - seihdrToCoord (diseaseFreeEquilibrium S₀)‖ < ε ∧
      IsNonautonomousVolterraSolOn p.α 0 (Set.Ici 0) Set.univ
        (fun t v ↦ seihdrCoordRhs p t v) (y 0) y ∧
      (∀ t : ℝ, HasDerivAt y (seihdrCoordRhs p t (y t)) t) ∧
      ¬ Tendsto y atTop (𝓝 (seihdrToCoord (diseaseFreeEquilibrium S₀))) := by
  intro ε hε
  let S₁ : Fin n → ℝ := fun k ↦ S₀ k + ε / 2
  let c : Fin 6 × Fin n → ℝ := seihdrToCoord (diseaseFreeEquilibrium S₁)
  let x₀ : Fin 6 × Fin n → ℝ := seihdrToCoord (diseaseFreeEquilibrium S₀)
  let y : ℝ → Fin 6 × Fin n → ℝ := fun _ ↦ c
  have hdiff_coord : ∀ q : Fin 6 × Fin n, (c - x₀) q = if q.1 = 0 then ε / 2 else 0 :=
    fun ⟨i, k⟩ ↦ by
      change (diseaseFreeEquilibrium S₁ k).toFin6 i - (diseaseFreeEquilibrium S₀ k).toFin6 i = _
      rw [toFin6_dfe, toFin6_dfe]; fin_cases i <;> simp [S₁]
  have hpos : 0 < ‖y 0 - x₀‖ := by
    have h00 : ‖(c - x₀) ((0 : Fin 6), (0 : Fin n))‖ = ε / 2 := by
      rw [hdiff_coord, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        Real.norm_of_nonneg (half_pos hε).le]
    have hle := norm_le_pi_norm (c - x₀) ((0 : Fin 6), (0 : Fin n))
    change 0 < ‖c - x₀‖; linarith [half_pos hε]
  have hlt : ‖y 0 - x₀‖ < ε := by
    have hle : ‖c - x₀‖ ≤ ε / 2 := by
      rw [pi_norm_le_iff_of_nonneg (half_pos hε).le]
      intro q; rw [hdiff_coord]; split_ifs
      · rw [Real.norm_of_nonneg (half_pos hε).le]
      · rw [norm_zero]; exact (half_pos hε).le
    change ‖c - x₀‖ < ε; linarith
  have hrhs_zero : ∀ t : ℝ, seihdrCoordRhs p t c = 0 := fun t ↦ seihdrCoordRhs_dfe p t S₁
  have hvol : IsNonautonomousVolterraSolOn p.α 0 (Set.Ici 0) Set.univ
      (fun t v ↦ seihdrCoordRhs p t v) (y 0) y := by
    rw [isNonautonomousVolterraSolOn_iff]
    refine ⟨continuousOn_const, rfl, mapsTo_univ _ _, fun t _ _ ↦ ?_⟩
    have hcongr : riemannLiouvilleIntegral p.α 0 (fun s ↦ seihdrCoordRhs p s (y s)) t =
        riemannLiouvilleIntegral p.α 0 (0 : ℝ → Fin 6 × Fin n → ℝ) t :=
      riemannLiouvilleIntegral_congr fun s _ ↦ hrhs_zero s
    rw [hcongr, riemannLiouvilleIntegral_zero, add_zero]
  have hderiv : ∀ t : ℝ, HasDerivAt y (seihdrCoordRhs p t (y t)) t := fun t ↦ by
    rw [hrhs_zero t]; exact hasDerivAt_const t c
  have hnot_tend : ¬ Tendsto y atTop (𝓝 x₀) := fun htend ↦ by
    have : ‖c - x₀‖ = 0 := by rw [tendsto_const_nhds_iff.mp htend, sub_self, norm_zero]
    linarith
  exact ⟨y, hpos, hlt, hvol, hderiv, hnot_tend⟩

/-- **Theorem 3.3 Note ($R_0 = 1$ boundary fails asymptotic stability)**: explicit $1$-city
valid witness with $R_0 = 1$ where `infectedJacobianEI` has eigenvalue $0$, fails both Matignon
and Hurwitz stability, and admits nonzero non-decaying Caputo and ODE solutions. -/
theorem not_infectedJacobianEI_isMatignonStable_at_R0_eq_one :
    ∃ (p : SEIHDRParams 1) (S₀ : Fin 1 → ℝ),
      IsValidSEIHDRParams p ∧ (∀ k, 0 ≤ S₀ k) ∧
      basicReproductionNumber p S₀ = 1 ∧
      ¬ (infectedJacobianEI p S₀).IsMatignonStable p.α ∧
      ¬ (infectedJacobianEI p S₀).IsHurwitzStable ∧
      (∃ y : ℝ → Fin 1 ⊕ Fin 1 → ℝ, y 0 ≠ 0 ∧
        (infectedJacobianEI p S₀).IsCaputoLinearSol p.α 0 y ∧ ¬ Tendsto y atTop (𝓝 0)) ∧
      (∃ y : ℝ → Fin 1 ⊕ Fin 1 → ℝ, y 0 ≠ 0 ∧
        (∀ t : ℝ, HasDerivAt y ((infectedJacobianEI p S₀) *ᵥ y t) t) ∧
        ¬ Tendsto y atTop (𝓝 0)) := by
  let p := oneCityUnitParams (4 / 3)
  have hp : IsValidSEIHDRParams p := isValid_oneCityUnit (by norm_num)
  let S₀ : Fin 1 → ℝ := fun _ ↦ 1
  have hS₀ : ∀ k : Fin 1, 0 ≤ S₀ k := fun _ ↦ zero_le_one
  have hR0 : basicReproductionNumber p S₀ = 1 := by
    rw [basicReproductionNumber_def]
    refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
      (ngmMatrix_nonneg hp hS₀) (v := fun _ ↦ 1) (fun _ ↦ zero_lt_one) ?_
    ext k; fin_cases k
    simp [ngmMatrix_apply, p, oneCityUnitParams, S₀, Matrix.mulVec, dotProduct]; norm_num
  let v : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 2) (fun _ ↦ 1)
  have hv_ne : v ≠ 0 := fun h0 ↦ by have h := congrFun h0 (Sum.inl 0); simp [v] at h
  have hmv : (infectedJacobianEI p S₀) *ᵥ v = (0 : ℝ) • v := by
    rw [zero_smul]; ext x; rcases x with k | k <;> fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, infectedJacobianEI_apply,
        ngmF2_apply, ngmV2_apply, dfeInfectionMatrix_apply, ngmV10_apply, ngmV20_apply,
        ngmV21_apply, p, oneCityUnitParams, S₀, v] <;> norm_num
  have hnm := Matrix.not_isMatignonStable_of_nonneg_eigenvalue hp.hα_pos le_rfl hv_ne hmv
  have hnh : ¬ (infectedJacobianEI p S₀).IsHurwitzStable := by
    rw [← Matrix.isMatignonStable_one_iff_isHurwitzStable]
    exact Matrix.not_isMatignonStable_of_nonneg_eigenvalue zero_lt_one le_rfl hv_ne hmv
  obtain ⟨y, hy0, hysol, hynot⟩ :=
    Matrix.exists_isCaputoLinearSol_not_tendsto_zero_of_nonneg_eigenvector hp.hα_pos
      (by norm_num [p, oneCityUnitParams] : p.α < 1) le_rfl hv_ne hmv
  refine ⟨p, S₀, hp, hS₀, hR0, hnm, hnh, ⟨y, by rw [hy0]; exact hv_ne, hysol, hynot⟩,
    ⟨fun _ ↦ v, hv_ne, fun t ↦ by rw [hmv, zero_smul]; exact hasDerivAt_const t v,
      fun htend ↦ hv_ne (tendsto_const_nhds_iff.mp htend)⟩⟩

/-- Exact determinant formula for `infectedJacobianEI` in the $1$-city case:
$\det(J_{EI}) = F_1 (V_{20} - V_{21}) + V_{10} V_{21}$ (correcting $V_{20} V_{21}$ in line 291). -/
theorem infectedJacobianEI_fin_one_det (p : SEIHDRParams 1) (S₀ : Fin 1 → ℝ) :
    (infectedJacobianEI p S₀).det =
      (dfeInfectionMatrix p S₀ * (ngmV20 p - ngmV21 p) + ngmV10 p * ngmV21 p) 0 0 := by
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
  have he0 : e.symm 0 = Sum.inl 0 := rfl
  have he1 : e.symm 1 = Sum.inr 0 := rfl
  rw [← Matrix.det_reindex_self e (infectedJacobianEI p S₀), Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, he0, he1, Fin.sum_univ_one,
    infectedJacobianEI_apply, ngmF2_apply, ngmV2_apply, dfeInfectionMatrix_apply, ngmV10_apply,
    ngmV20_apply, ngmV21_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, ↓reduceIte,
    sub_zero, zero_sub]
  ring

/-- **Theorem 3.3 Note (line 291 $V_{20} V_{21}$ misprint)**: explicit $1$-city valid witness
with $R_0 = 3 / 16 < 1$ where `infectedJacobianEI` is Hurwitz stable with positive determinant
$13 / 4$, whereas line 291's $F_1 (V_{20} - V_{21}) + V_{20} V_{21}$ equals $-11 / 4 < 0$. -/
theorem not_paper_s3_mul_s4_formula :
    ∃ (p : SEIHDRParams 1) (S₀ : Fin 1 → ℝ),
      IsValidSEIHDRParams p ∧
      basicReproductionNumber p S₀ = 3 / 16 ∧
      (infectedJacobianEI p S₀).IsHurwitzStable ∧
      (infectedJacobianEI p S₀).det = 13 / 4 ∧
      (dfeInfectionMatrix p S₀ * (ngmV20 p - ngmV21 p) + ngmV20 p * ngmV21 p) 0 0 = -11 / 4 ∧
      (dfeInfectionMatrix p S₀ * (ngmV20 p - ngmV21 p) + ngmV20 p * ngmV21 p) 0 0 ≠
        (infectedJacobianEI p S₀).det := by
  let p := oneCityUnitParams (1 / 4)
  have hp : IsValidSEIHDRParams p := isValid_oneCityUnit (by norm_num)
  let S₀ : Fin 1 → ℝ := fun _ ↦ 1
  have hS₀ : ∀ k : Fin 1, 0 ≤ S₀ k := fun _ ↦ zero_le_one
  have hR0 : basicReproductionNumber p S₀ = 3 / 16 := by
    rw [basicReproductionNumber_def]
    refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
      (ngmMatrix_nonneg hp hS₀) (v := fun _ ↦ 1) (fun _ ↦ zero_lt_one) ?_
    ext k; fin_cases k
    simp [ngmMatrix_apply, p, oneCityUnitParams, S₀, Matrix.mulVec, dotProduct]; norm_num
  have hdet : (infectedJacobianEI p S₀).det = 13 / 4 := by
    rw [infectedJacobianEI_fin_one_det]
    simp [Matrix.mul_apply, dfeInfectionMatrix_apply, ngmV10_apply, ngmV20_apply, ngmV21_apply,
      p, oneCityUnitParams, S₀]; norm_num
  have hpaper :
      (dfeInfectionMatrix p S₀ * (ngmV20 p - ngmV21 p) + ngmV20 p * ngmV21 p) 0 0 = -11 / 4 := by
    simp [Matrix.mul_apply, dfeInfectionMatrix_apply, ngmV20_apply, ngmV21_apply,
      p, oneCityUnitParams, S₀]; norm_num
  refine ⟨p, S₀, hp, hR0,
    infectedJacobianEI_isHurwitzStable_of_R0_lt_one hp hS₀ (by rw [hR0]; norm_num),
    hdet, hpaper, by rw [hpaper, hdet]; norm_num⟩

/-- **Theorem 3.3 Note (lines 282–283 $R, D$-row signs in $J^0$)**: the exact Fréchet
derivative entries of eq. (1) at $E^0$ in the $R$ and $D$ rows are $+\lambda_k(t), +\mu_{1k},
+\mu_{2k}, +\kappa_k(t) > 0$, contradicting the printed blocks $-V_{41}, -V_{51}, -V_{61},
-V_{71}$ when the rates are positive. -/
theorem not_paper_J0_RD_signs {n : ℕ} {p : SEIHDRParams n} (hp : IsValidSEIHDRParams p)
    (S₀ : Fin n → ℝ) {t : ℝ} (k : Fin n) (hlam : 0 < p.lam k t) (hκ : 0 < p.κ k t) :
    seihdrJacobianAtDFE p S₀ t (4, k) (3, k) = p.lam k t ∧
      seihdrJacobianAtDFE p S₀ t (5, k) (1, k) = p.μ₁ k ∧
      seihdrJacobianAtDFE p S₀ t (5, k) (2, k) = p.μ₂ k ∧
      seihdrJacobianAtDFE p S₀ t (5, k) (3, k) = p.κ k t ∧
      seihdrJacobianAtDFE p S₀ t (4, k) (3, k) ≠ -(p.lam k t) ∧
      seihdrJacobianAtDFE p S₀ t (5, k) (1, k) ≠ -(p.μ₁ k) ∧
      seihdrJacobianAtDFE p S₀ t (5, k) (2, k) ≠ -(p.μ₂ k) ∧
      seihdrJacobianAtDFE p S₀ t (5, k) (3, k) ≠ -(p.κ k t) := by
  simp only [seihdrJacobianAtDFE_apply, Fin.coe_ofNat_eq_mod, Nat.mod_succ, ↓reduceIte,
    ne_eq, true_and]
  refine ⟨by linarith, by linarith [hp.hμ₁_pos k], by linarith [hp.hμ₂_pos k], by linarith⟩

end Theorem33Notes

/-! ### 4. Remark 3.1: Isolated-City $R_0^k$ and Threshold Characterization -/

section Remark31

variable {n : ℕ}

/-- Isolated-city basic reproduction number
$R_0^k = \frac{\beta_{kk} S_k(0) (\delta_k + \mu_{2k} + r_k)}{(\delta_k + \mu_{2k})
(\mu_{1k} + r_k) N_k}$ for city $k$. -/
def isolatedCityR0 (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (k : Fin n) : ℝ :=
  p.β k k * S₀ k * (p.δ k + p.μ₂ k + p.r k) / ((p.δ k + p.μ₂ k) * (p.μ₁ k + p.r k) * p.N k)

lemma isolatedCityR0_def (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (k : Fin n) :
    isolatedCityR0 p S₀ k =
      p.β k k * S₀ k * (p.δ k + p.μ₂ k + p.r k) /
        ((p.δ k + p.μ₂ k) * (p.μ₁ k + p.r k) * p.N k) := by rfl

@[simp]
lemma isolatedCityR0_apply (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (k : Fin n) :
    isolatedCityR0 p S₀ k =
      p.β k k * S₀ k * (p.δ k + p.μ₂ k + p.r k) /
        ((p.δ k + p.μ₂ k) * (p.μ₁ k + p.r k) * p.N k) := by rfl

lemma isolatedCityR0_nonneg {p : SEIHDRParams n} (hp : IsValidSEIHDRParams p)
    {S₀ : Fin n → ℝ} (hS₀ : ∀ k, 0 ≤ S₀ k) (k : Fin n) :
    0 ≤ isolatedCityR0 p S₀ k := by
  rw [isolatedCityR0_apply]
  have hnum : 0 ≤ p.β k k * S₀ k * (p.δ k + p.μ₂ k + p.r k) :=
    mul_nonneg (mul_nonneg (hp.hβ_nonneg k k) (hS₀ k))
      (by linarith [hp.hδ_pos k, hp.hμ₂_pos k, hp.hr_pos k])
  have hden : 0 ≤ (p.δ k + p.μ₂ k) * (p.μ₁ k + p.r k) * p.N k :=
    mul_nonneg (mul_nonneg (add_pos (hp.hδ_pos k) (hp.hμ₂_pos k)).le
      (add_pos (hp.hμ₁_pos k) (hp.hr_pos k)).le) (hp.hN_pos k).le
  exact div_nonneg hnum hden

/-- When inter-city transmission vanishes ($\beta_{kj} = 0$ for $k \ne j$), the next-generation
matrix `ngmMatrix p S₀` is diagonal with entries `isolatedCityR0 p S₀ k`. -/
theorem ngmMatrix_of_decoupled (p : SEIHDRParams n) (S₀ : Fin n → ℝ)
    (hdec : ∀ k j : Fin n, k ≠ j → p.β k j = 0) :
    ngmMatrix p S₀ = Matrix.diagonal (isolatedCityR0 p S₀) := by
  ext k j
  by_cases hkj : k = j
  · subst hkj
    simp only [ngmMatrix_apply, Matrix.diagonal_apply_eq, isolatedCityR0_apply,
      div_eq_mul_inv, mul_inv]
    ring
  · simp [ngmMatrix_apply, Matrix.diagonal_apply_ne _ hkj, hdec k j hkj]

/-- **Remark 3.1**: for a decoupled network ($\beta_{kj} = 0$ for $k \ne j$) with $n \ge 1$,
`basicReproductionNumber p S₀` equals the maximum of the isolated-city numbers
`isolatedCityR0 p S₀ k`. -/
theorem basicReproductionNumber_of_decoupled [NeZero n] {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {S₀ : Fin n → ℝ} (hS₀ : ∀ k, 0 ≤ S₀ k)
    (hdec : ∀ k j : Fin n, k ≠ j → p.β k j = 0) :
    basicReproductionNumber p S₀ =
      Finset.univ.sup' Finset.univ_nonempty (isolatedCityR0 p S₀) := by
  rw [basicReproductionNumber_def, ngmMatrix_of_decoupled p S₀ hdec]
  let d : Fin n → ℝ := isolatedCityR0 p S₀
  let m : ℝ := Finset.univ.sup' Finset.univ_nonempty d
  have hm_nonneg : 0 ≤ m := by
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
    dsimp [m]; rw [hk₀]; exact isolatedCityR0_nonneg hp hS₀ k₀
  have hle : m ≤ (Matrix.diagonal d).realSpectralRadius := by
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
    let v : Fin n → ℝ := Pi.single k₀ 1
    have hv : v ≠ 0 := fun h0 ↦ by have h := congrFun h0 k₀; simp [v] at h
    have hmv : Matrix.diagonal d *ᵥ v = d k₀ • v := by
      ext i; by_cases hi : i = k₀
      · subst hi; simp [v]
      · simp [v, hi]
    have habs := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hv hmv
    rwa [← hk₀, abs_of_nonneg hm_nonneg] at habs
  have hge : (Matrix.diagonal d).realSpectralRadius ≤ m := by
    rw [Matrix.realSpectralRadius_def]
    have hspec : spectralRadius ℂ ((Matrix.diagonal d).map Complex.ofRealHom) ≤
        ENNReal.ofReal m := by
      rw [spectralRadius_eq_of_unital]
      refine iSup₂_le fun z hz ↦ ?_
      obtain ⟨v, hv_ne, hv_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hv_ne
      have hrow := congrFun hv_eig k
      have hdiag : (Matrix.diagonal d).map Complex.ofRealHom =
          Matrix.diagonal (fun j ↦ Complex.ofRealHom (d j)) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mulVec_diagonal] at hrow
      simp only [Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul] at hrow
      have hz_eq : z = (d k : ℂ) := mul_right_cancel₀ hk hrow.symm
      rw [hz_eq, Complex.nnNorm_real, Real.nnNorm_of_nonneg (isolatedCityR0_nonneg hp hS₀ k),
        ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (Finset.le_sup' d (Finset.mem_univ k))
    exact ENNReal.toReal_le_of_le_ofReal hm_nonneg hspec
  exact le_antisymm hge hle

/-- **Remark 3.1 ($n = 1$ case)**: for a single city, `basicReproductionNumber p S₀` equals
`isolatedCityR0 p S₀ 0`. -/
theorem basicReproductionNumber_fin_one {p : SEIHDRParams 1} (hp : IsValidSEIHDRParams p)
    {S₀ : Fin 1 → ℝ} (hS₀ : ∀ k, 0 ≤ S₀ k) :
    basicReproductionNumber p S₀ = isolatedCityR0 p S₀ 0 := by
  rw [basicReproductionNumber_def]
  refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (ngmMatrix_nonneg hp hS₀) (v := fun _ ↦ 1) (fun _ ↦ zero_lt_one) ?_
  ext k; fin_cases k
  simp [ngmMatrix_apply, isolatedCityR0_apply, Matrix.mulVec, dotProduct, div_eq_mul_inv]
  ring

/-- Isolated $2 \times 2$ $(E_k, I_k)$ Jacobian matrix for city $k$. -/
def isolatedCityJacobianEI (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (k : Fin n) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![dfeInfectionMatrix p S₀ k k - ngmV10 p k k, dfeInfectionMatrix p S₀ k k],
    ![-ngmV20 p k k, -ngmV21 p k k]]

lemma isolatedCityJacobianEI_def (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (k : Fin n) :
    isolatedCityJacobianEI p S₀ k =
      Matrix.of ![![dfeInfectionMatrix p S₀ k k - ngmV10 p k k, dfeInfectionMatrix p S₀ k k],
        ![-ngmV20 p k k, -ngmV21 p k k]] := by rfl

@[simp]
lemma isolatedCityJacobianEI_apply (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (k : Fin n)
    (i j : Fin 2) :
    isolatedCityJacobianEI p S₀ k i j =
      ![![dfeInfectionMatrix p S₀ k k - ngmV10 p k k, dfeInfectionMatrix p S₀ k k],
        ![-ngmV20 p k k, -ngmV21 p k k]] i j := by rfl

private lemma isolatedCityJacobianEI_det_eq (p : SEIHDRParams n) (hp : IsValidSEIHDRParams p)
    (S₀ : Fin n → ℝ) (k : Fin n) :
    (isolatedCityJacobianEI p S₀ k).det =
      (p.μ₁ k + p.r k) * (p.δ k + p.μ₂ k) * (1 - isolatedCityR0 p S₀ k) := by
  rw [Matrix.det_fin_two]
  simp only [isolatedCityJacobianEI_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    dfeInfectionMatrix_apply, ngmV10_apply, ngmV20_apply, ngmV21_apply, ↓reduceIte,
    isolatedCityR0_apply]
  field_simp [(add_pos (hp.hδ_pos k) (hp.hμ₂_pos k)).ne',
    (add_pos (hp.hμ₁_pos k) (hp.hr_pos k)).ne', (hp.hN_pos k).ne']
  ring

/-- **Remark 3.1 (Sharp Hurwitz threshold for an isolated city)**: `isolatedCityJacobianEI p S₀ k`
is Hurwitz stable if and only if `isolatedCityR0 p S₀ k < 1`. -/
theorem isolatedCityJacobianEI_isHurwitzStable_iff {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {S₀ : Fin n → ℝ} {k : Fin n} (hS₀ : 0 ≤ S₀ k) :
    (isolatedCityJacobianEI p S₀ k).IsHurwitzStable ↔ isolatedCityR0 p S₀ k < 1 := by
  rw [Matrix.isHurwitzStable_fin_two_iff, isolatedCityJacobianEI_det_eq p hp S₀ k]
  have hpos := mul_pos (add_pos (hp.hμ₁_pos k) (hp.hr_pos k)) (add_pos (hp.hδ_pos k) (hp.hμ₂_pos k))
  constructor
  · rintro ⟨_, hdet⟩; linarith [(mul_pos_iff_of_pos_left hpos).mp hdet]
  · intro hR0
    refine ⟨?_, mul_pos hpos (sub_pos.mpr hR0)⟩
    rw [Matrix.trace_fin_two]
    simp only [isolatedCityJacobianEI_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      dfeInfectionMatrix_apply, ngmV10_apply, ngmV21_apply, ↓reduceIte]
    have hlt_b : p.β k k * S₀ k / p.N k < p.μ₁ k + p.r k := by
      have hden : 0 < (p.δ k + p.μ₂ k) * (p.μ₁ k + p.r k) * p.N k :=
        mul_pos (mul_pos (add_pos (hp.hδ_pos k) (hp.hμ₂_pos k))
          (add_pos (hp.hμ₁_pos k) (hp.hr_pos k))) (hp.hN_pos k)
      rw [isolatedCityR0_apply] at hR0
      have h1 := (div_lt_one hden).mp hR0
      have hnum : (p.β k k * S₀ k / p.N k) * (p.δ k + p.μ₂ k + p.r k) <
          (p.μ₁ k + p.r k) * (p.δ k + p.μ₂ k) := by
        calc (p.β k k * S₀ k / p.N k) * (p.δ k + p.μ₂ k + p.r k)
            = p.β k k * S₀ k * (p.δ k + p.μ₂ k + p.r k) / p.N k := by ring
          _ < ((p.δ k + p.μ₂ k) * (p.μ₁ k + p.r k) * p.N k) / p.N k :=
              div_lt_div_of_pos_right h1 (hp.hN_pos k)
          _ = (p.μ₁ k + p.r k) * (p.δ k + p.μ₂ k) := by field_simp [(hp.hN_pos k).ne']
      have hprod_le : (p.β k k * S₀ k / p.N k) * (p.δ k + p.μ₂ k) ≤
          (p.β k k * S₀ k / p.N k) * (p.δ k + p.μ₂ k + p.r k) :=
        mul_le_mul_of_nonneg_left (by linarith [hp.hr_pos k])
          (div_nonneg (mul_nonneg (hp.hβ_nonneg k k) hS₀) (hp.hN_pos k).le)
      exact lt_of_mul_lt_mul_right (hprod_le.trans_lt hnum)
        (add_pos (hp.hδ_pos k) (hp.hμ₂_pos k)).le
    linarith [add_pos (hp.hδ_pos k) (hp.hμ₂_pos k)]

/-- **Remark 3.1 (Sharp Matignon threshold for an isolated city)**: for any $0 < \alpha \le 1$,
`isolatedCityJacobianEI p S₀ k` is Matignon stable of order $\alpha$ if and only if
`isolatedCityR0 p S₀ k < 1` (refuting the boundary claim $R_0^k \le 1$ at $R_0^k = 1$). -/
theorem isolatedCityJacobianEI_isMatignonStable_iff {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {S₀ : Fin n → ℝ} {k : Fin n} (hS₀ : 0 ≤ S₀ k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (isolatedCityJacobianEI p S₀ k).IsMatignonStable α ↔ isolatedCityR0 p S₀ k < 1 := by
  constructor
  · intro hMat
    by_contra hnot
    have hge : 1 ≤ isolatedCityR0 p S₀ k := not_lt.mp hnot
    let M := isolatedCityJacobianEI p S₀ k
    have hpos :=
      mul_pos (add_pos (hp.hμ₁_pos k) (hp.hr_pos k)) (add_pos (hp.hδ_pos k) (hp.hμ₂_pos k))
    have hdet_le : M.det ≤ 0 := by
      dsimp [M]; rw [isolatedCityJacobianEI_det_eq p hp S₀ k]
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
    let disc : ℝ := M.trace ^ 2 - 4 * M.det
    have hdisc_ge : M.trace ^ 2 ≤ disc := by dsimp [disc]; linarith
    have hdisc_nn : 0 ≤ disc := (sq_nonneg _).trans hdisc_ge
    let r : ℝ := (M.trace + Real.sqrt disc) / 2
    have hr_nn : 0 ≤ r := by
      have hsqrt : |M.trace| ≤ Real.sqrt disc := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hdisc_ge
      have hneg := neg_le_abs M.trace
      dsimp [r]; linarith
    have hr_root : r ^ 2 - M.trace * r + M.det = 0 := by
      have hsq := Real.sq_sqrt hdisc_nn
      dsimp [r]; linear_combination (hsq / 4)
    have hchar : Polynomial.aeval (r : ℂ) M.charpoly = 0 := by
      rw [Matrix.charpoly_fin_two]
      simp only [map_add, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_mul,
        Polynomial.aeval_C, Complex.coe_algebraMap]
      exact_mod_cast hr_root
    have harg := (Matrix.isMatignonStable_iff.mp hMat) (r : ℂ) hchar
    rw [Complex.arg_ofReal_of_nonneg hr_nn, abs_zero] at harg
    linarith [Real.pi_pos, mul_pos Real.pi_pos hα0]
  · intro hlt
    exact ((isolatedCityJacobianEI_isHurwitzStable_iff hp hS₀).mpr hlt).isMatignonStable hα1

end Remark31

/-! ### 5. Remark 3.2: Normalized Sensitivity Indices and Parameter Scaling -/

section Remark32

/-- Single-city basic reproduction number $R_0^k$ as a function of the scalar parameters
$(\beta, S_0, N, \mu_1, \mu_2, r, \delta)$. -/
def cityR0 (β S₀ N μ₁ μ₂ r δ : ℝ) : ℝ :=
  β * S₀ * (δ + μ₂ + r) / ((δ + μ₂) * (μ₁ + r) * N)

lemma cityR0_def (β S₀ N μ₁ μ₂ r δ : ℝ) :
    cityR0 β S₀ N μ₁ μ₂ r δ = β * S₀ * (δ + μ₂ + r) / ((δ + μ₂) * (μ₁ + r) * N) := by rfl

theorem isolatedCityR0_eq_cityR0 {n : ℕ} (p : SEIHDRParams n) (S₀ : Fin n → ℝ) (k : Fin n) :
    isolatedCityR0 p S₀ k =
      cityR0 (p.β k k) (S₀ k) (p.N k) (p.μ₁ k) (p.μ₂ k) (p.r k) (p.δ k) := by rfl

lemma cityR0_pos {β S₀ N μ₁ μ₂ r δ : ℝ} (hβ : 0 < β) (hS₀ : 0 < S₀) (hN : 0 < N)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : 0 < r) (hδ : 0 < δ) :
    0 < cityR0 β S₀ N μ₁ μ₂ r δ := by rw [cityR0_def]; positivity

theorem hasDerivAt_cityR0_beta (β S₀ N μ₁ μ₂ r δ : ℝ) :
    HasDerivAt (fun x ↦ cityR0 x S₀ N μ₁ μ₂ r δ)
      (S₀ * (δ + μ₂ + r) / ((δ + μ₂) * (μ₁ + r) * N)) β := by
  have hd := (hasDerivAt_id' β).mul_const (S₀ * (δ + μ₂ + r) / ((δ + μ₂) * (μ₁ + r) * N))
  rw [one_mul] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [cityR0_def]; ring)

theorem hasDerivAt_cityR0_mu1 {β S₀ N μ₁ μ₂ r δ : ℝ} (hN : N ≠ 0) (hμ₁r : μ₁ + r ≠ 0)
    (hδμ₂ : δ + μ₂ ≠ 0) :
    HasDerivAt (fun x ↦ cityR0 β S₀ N x μ₂ r δ)
      (-β * S₀ * (δ + μ₂ + r) / ((δ + μ₂) * (μ₁ + r) ^ 2 * N)) μ₁ := by
  have hden := (((hasDerivAt_id' μ₁).add_const r).const_mul (δ + μ₂)).mul_const N
  have hq := (hasDerivAt_const μ₁ (β * S₀ * (δ + μ₂ + r))).div hden
    (mul_ne_zero (mul_ne_zero hδμ₂ hμ₁r) hN)
  refine (hq.congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [cityR0_def])
  field_simp [hN, hμ₁r, hδμ₂]; ring

theorem hasDerivAt_cityR0_mu2 {β S₀ N μ₁ μ₂ r δ : ℝ} (hN : N ≠ 0) (hμ₁r : μ₁ + r ≠ 0)
    (hδμ₂ : δ + μ₂ ≠ 0) :
    HasDerivAt (fun x ↦ cityR0 β S₀ N μ₁ x r δ)
      (-β * S₀ * r / ((δ + μ₂) ^ 2 * (μ₁ + r) * N)) μ₂ := by
  have hnum := ((((hasDerivAt_id' μ₂).const_add δ).add_const r).const_mul (β * S₀))
  have hden := (((hasDerivAt_id' μ₂).const_add δ).mul_const (μ₁ + r)).mul_const N
  have hq := hnum.div hden (mul_ne_zero (mul_ne_zero hδμ₂ hμ₁r) hN)
  refine (hq.congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [cityR0_def])
  field_simp [hN, hμ₁r, hδμ₂]; ring

theorem hasDerivAt_cityR0_r {β S₀ N μ₁ μ₂ r δ : ℝ} (hN : N ≠ 0) (hμ₁r : μ₁ + r ≠ 0)
    (hδμ₂ : δ + μ₂ ≠ 0) :
    HasDerivAt (fun x ↦ cityR0 β S₀ N μ₁ μ₂ x δ)
      (β * S₀ * (μ₁ - μ₂ - δ) / ((δ + μ₂) * (μ₁ + r) ^ 2 * N)) r := by
  have hnum := ((hasDerivAt_id' r).const_add (δ + μ₂)).const_mul (β * S₀)
  have hden := (((hasDerivAt_id' r).const_add μ₁).const_mul (δ + μ₂)).mul_const N
  have hq := hnum.div hden (mul_ne_zero (mul_ne_zero hδμ₂ hμ₁r) hN)
  refine (hq.congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [cityR0_def])
  field_simp [hN, hμ₁r, hδμ₂]; ring

theorem hasDerivAt_cityR0_delta {β S₀ N μ₁ μ₂ r δ : ℝ} (hN : N ≠ 0) (hμ₁r : μ₁ + r ≠ 0)
    (hδμ₂ : δ + μ₂ ≠ 0) :
    HasDerivAt (fun x ↦ cityR0 β S₀ N μ₁ μ₂ r x)
      (-β * S₀ * r / ((δ + μ₂) ^ 2 * (μ₁ + r) * N)) δ := by
  have hnum := ((((hasDerivAt_id' δ).add_const μ₂).add_const r).const_mul (β * S₀))
  have hden := (((hasDerivAt_id' δ).add_const μ₂).mul_const (μ₁ + r)).mul_const N
  have hq := hnum.div hden (mul_ne_zero (mul_ne_zero hδμ₂ hμ₁r) hN)
  refine (hq.congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [cityR0_def])
  field_simp [hN, hμ₁r, hδμ₂]; ring

/-- **Remark 3.2**: normalized sensitivity index $A_{\beta_{kk}} = 1$. -/
theorem sensitivity_beta_eq_one {β S₀ N μ₁ μ₂ r δ : ℝ} (hβ : 0 < β) (hS₀ : 0 < S₀)
    (hN : 0 < N) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : 0 < r) (hδ : 0 < δ) :
    (β / cityR0 β S₀ N μ₁ μ₂ r δ) * deriv (fun x ↦ cityR0 x S₀ N μ₁ μ₂ r δ) β = 1 := by
  rw [(hasDerivAt_cityR0_beta β S₀ N μ₁ μ₂ r δ).deriv, cityR0_def]
  field_simp [hβ.ne', hS₀.ne', hN.ne', (by linarith : δ + μ₂ + r ≠ 0),
    (by linarith : δ + μ₂ ≠ 0), (by linarith : μ₁ + r ≠ 0)]

/-- **Remark 3.2**: normalized sensitivity index $A_{\mu_{1k}} = -\frac{\mu_{1k}}{\mu_{1k} + r_k}$.
-/
theorem sensitivity_mu1_eq {β S₀ N μ₁ μ₂ r δ : ℝ} (hβ : 0 < β) (hS₀ : 0 < S₀) (hN : 0 < N)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : 0 < r) (hδ : 0 < δ) :
    (μ₁ / cityR0 β S₀ N μ₁ μ₂ r δ) * deriv (fun x ↦ cityR0 β S₀ N x μ₂ r δ) μ₁ =
      -μ₁ / (μ₁ + r) := by
  rw [(hasDerivAt_cityR0_mu1 hN.ne' (by linarith) (by linarith)).deriv, cityR0_def]
  field_simp [hβ.ne', hS₀.ne', hN.ne', (by linarith : δ + μ₂ + r ≠ 0),
    (by linarith : δ + μ₂ ≠ 0), (by linarith : μ₁ + r ≠ 0)]

/-- **Remark 3.2 (corrected $A_{\mu_{2k}}$)**: the true normalized sensitivity index with respect
to $\mu_{2k}$ is $-\frac{r_k \mu_{2k}}{(\delta_k + \mu_{2k})(\delta_k + \mu_{2k} + r_k)}$. -/
theorem sensitivity_mu2_eq {β S₀ N μ₁ μ₂ r δ : ℝ} (hβ : 0 < β) (hS₀ : 0 < S₀) (hN : 0 < N)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : 0 < r) (hδ : 0 < δ) :
    (μ₂ / cityR0 β S₀ N μ₁ μ₂ r δ) * deriv (fun x ↦ cityR0 β S₀ N μ₁ x r δ) μ₂ =
      -(r * μ₂) / ((δ + μ₂) * (δ + μ₂ + r)) := by
  rw [(hasDerivAt_cityR0_mu2 hN.ne' (by linarith) (by linarith)).deriv, cityR0_def]
  field_simp [hβ.ne', hS₀.ne', hN.ne', (by linarith : δ + μ₂ + r ≠ 0),
    (by linarith : δ + μ₂ ≠ 0), (by linarith : μ₁ + r ≠ 0)]

/-- **Remark 3.2 (corrected $A_{r_k}$)**: the true normalized sensitivity index with respect to
$r_k$ is $\frac{r_k (\mu_{1k} - \mu_{2k} - \delta_k)}{(\mu_{1k} + r_k)
(\delta_k + \mu_{2k} + r_k)}$. -/
theorem sensitivity_r_eq {β S₀ N μ₁ μ₂ r δ : ℝ} (hβ : 0 < β) (hS₀ : 0 < S₀) (hN : 0 < N)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : 0 < r) (hδ : 0 < δ) :
    (r / cityR0 β S₀ N μ₁ μ₂ r δ) * deriv (fun x ↦ cityR0 β S₀ N μ₁ μ₂ x δ) r =
      r * (μ₁ - μ₂ - δ) / ((μ₁ + r) * (δ + μ₂ + r)) := by
  rw [(hasDerivAt_cityR0_r hN.ne' (by linarith) (by linarith)).deriv, cityR0_def]
  field_simp [hβ.ne', hS₀.ne', hN.ne', (by linarith : δ + μ₂ + r ≠ 0),
    (by linarith : δ + μ₂ ≠ 0), (by linarith : μ₁ + r ≠ 0)]

/-- **Remark 3.2**: normalized sensitivity index $A_{\delta_k} =
-\frac{r_k \delta_k}{(\delta_k + \mu_{2k})(\delta_k + \mu_{2k} + r_k)}$. -/
theorem sensitivity_delta_eq {β S₀ N μ₁ μ₂ r δ : ℝ} (hβ : 0 < β) (hS₀ : 0 < S₀)
    (hN : 0 < N) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : 0 < r) (hδ : 0 < δ) :
    (δ / cityR0 β S₀ N μ₁ μ₂ r δ) * deriv (fun x ↦ cityR0 β S₀ N μ₁ μ₂ r x) δ =
      -(r * δ) / ((δ + μ₂) * (δ + μ₂ + r)) := by
  rw [(hasDerivAt_cityR0_delta hN.ne' (by linarith) (by linarith)).deriv, cityR0_def]
  field_simp [hβ.ne', hS₀.ne', hN.ne', (by linarith : δ + μ₂ + r ≠ 0),
    (by linarith : δ + μ₂ ≠ 0), (by linarith : μ₁ + r ≠ 0)]

/-- **Remark 3.2 Note (misprinted $A_{\mu_{2k}}$)**: line 310 omits $\mu_{2k}$ in the numerator,
failing on every positive parameter choice with $\mu_{2k} \ne 1$ (including `sampleSEIHDRParams`).
-/
theorem not_paper_sensitivity_mu2 :
    (¬ ∀ (β S₀ N μ₁ μ₂ r δ : ℝ), 0 < β → 0 < S₀ → 0 < N → 0 < μ₁ → 0 < μ₂ → 0 < r → 0 < δ →
      (μ₂ / cityR0 β S₀ N μ₁ μ₂ r δ) * deriv (fun x ↦ cityR0 β S₀ N μ₁ x r δ) μ₂ =
        -r / ((δ + μ₂) * (δ + μ₂ + r))) ∧
      (let p := sampleSEIHDRParams
       (p.μ₂ 0 / cityR0 (p.β 0 0) 300 (p.N 0) (p.μ₁ 0) (p.μ₂ 0) (p.r 0) (p.δ 0)) *
         deriv (fun x ↦ cityR0 (p.β 0 0) 300 (p.N 0) (p.μ₁ 0) x (p.r 0) (p.δ 0)) (p.μ₂ 0) ≠
         -p.r 0 / ((p.δ 0 + p.μ₂ 0) * (p.δ 0 + p.μ₂ 0 + p.r 0))) := by
  let p := sampleSEIHDRParams
  have hβ0 : 0 < p.β 0 0 := by dsimp [p]; rw [sample_beta]; norm_num
  have hsample : (p.μ₂ 0 / cityR0 (p.β 0 0) 300 (p.N 0) (p.μ₁ 0) (p.μ₂ 0) (p.r 0) (p.δ 0)) *
      deriv (fun x ↦ cityR0 (p.β 0 0) 300 (p.N 0) (p.μ₁ 0) x (p.r 0) (p.δ 0)) (p.μ₂ 0) ≠
      -p.r 0 / ((p.δ 0 + p.μ₂ 0) * (p.δ 0 + p.μ₂ 0 + p.r 0)) := by
    rw [sensitivity_mu2_eq hβ0 (by norm_num) (sampleValidSEIHDRParams.hN_pos 0)
      (sampleValidSEIHDRParams.hμ₁_pos 0) (sampleValidSEIHDRParams.hμ₂_pos 0)
      (sampleValidSEIHDRParams.hr_pos 0) (sampleValidSEIHDRParams.hδ_pos 0)]
    dsimp [p]; rw [sample_mu2, sample_r, sample_delta]; norm_num
  exact ⟨fun h ↦ hsample (h _ _ _ _ _ _ _ hβ0 (by norm_num) (sampleValidSEIHDRParams.hN_pos 0)
    (sampleValidSEIHDRParams.hμ₁_pos 0) (sampleValidSEIHDRParams.hμ₂_pos 0)
    (sampleValidSEIHDRParams.hr_pos 0) (sampleValidSEIHDRParams.hδ_pos 0)), hsample⟩

/-- **Remark 3.2 Note (misprinted $A_{r_k}$)**: line 313 omits $(\mu_{1k} + r_k)$ in the
denominator, failing whenever $\mu_{1k} \ne \mu_{2k} + \delta_k$ and $\mu_{1k} + r_k \ne 1$
(including `sampleSEIHDRParams`). -/
theorem not_paper_sensitivity_r :
    (¬ ∀ (β S₀ N μ₁ μ₂ r δ : ℝ), 0 < β → 0 < S₀ → 0 < N → 0 < μ₁ → 0 < μ₂ → 0 < r → 0 < δ →
      (r / cityR0 β S₀ N μ₁ μ₂ r δ) * deriv (fun x ↦ cityR0 β S₀ N μ₁ μ₂ x δ) r =
        r * (μ₁ - μ₂ - δ) / (δ + μ₂ + r)) ∧
      (let p := sampleSEIHDRParams
       (p.r 0 / cityR0 (p.β 0 0) 300 (p.N 0) (p.μ₁ 0) (p.μ₂ 0) (p.r 0) (p.δ 0)) *
         deriv (fun x ↦ cityR0 (p.β 0 0) 300 (p.N 0) (p.μ₁ 0) (p.μ₂ 0) x (p.δ 0)) (p.r 0) ≠
         p.r 0 * (p.μ₁ 0 - p.μ₂ 0 - p.δ 0) / (p.δ 0 + p.μ₂ 0 + p.r 0)) := by
  let p := sampleSEIHDRParams
  have hβ0 : 0 < p.β 0 0 := by dsimp [p]; rw [sample_beta]; norm_num
  have hsample : (p.r 0 / cityR0 (p.β 0 0) 300 (p.N 0) (p.μ₁ 0) (p.μ₂ 0) (p.r 0) (p.δ 0)) *
      deriv (fun x ↦ cityR0 (p.β 0 0) 300 (p.N 0) (p.μ₁ 0) (p.μ₂ 0) x (p.δ 0)) (p.r 0) ≠
      p.r 0 * (p.μ₁ 0 - p.μ₂ 0 - p.δ 0) / (p.δ 0 + p.μ₂ 0 + p.r 0) := by
    rw [sensitivity_r_eq hβ0 (by norm_num) (sampleValidSEIHDRParams.hN_pos 0)
      (sampleValidSEIHDRParams.hμ₁_pos 0) (sampleValidSEIHDRParams.hμ₂_pos 0)
      (sampleValidSEIHDRParams.hr_pos 0) (sampleValidSEIHDRParams.hδ_pos 0)]
    dsimp [p]; rw [sample_mu1, sample_mu2, sample_r, sample_delta]; norm_num
  exact ⟨fun h ↦ hsample (h _ _ _ _ _ _ _ hβ0 (by norm_num) (sampleValidSEIHDRParams.hN_pos 0)
    (sampleValidSEIHDRParams.hμ₁_pos 0) (sampleValidSEIHDRParams.hμ₂_pos 0)
    (sampleValidSEIHDRParams.hr_pos 0) (sampleValidSEIHDRParams.hδ_pos 0)), hsample⟩

/-- **Remark 3.2**: multiplying $\beta_{kk}$ by $m$ scales $R_0^k$ by $m$. -/
theorem cityR0_mul_beta (m β S₀ N μ₁ μ₂ r δ : ℝ) :
    cityR0 (m * β) S₀ N μ₁ μ₂ r δ = m * cityR0 β S₀ N μ₁ μ₂ r δ := by
  simp only [cityR0_def]; ring

/-- **Remark 3.2**: simultaneously multiplying all four exit/transition rates
$(\mu_{1k}, \mu_{2k}, r_k, \delta_k)$ by $m \ne 0$ scales $R_0^k$ by $1 / m$. -/
theorem cityR0_mul_all_rates {m : ℝ} (hm : m ≠ 0) (β S₀ N μ₁ μ₂ r δ : ℝ) :
    cityR0 β S₀ N (m * μ₁) (m * μ₂) (m * r) (m * δ) = cityR0 β S₀ N μ₁ μ₂ r δ / m := by
  simp only [cityR0_def]; field_simp [hm]

/-- **Remark 3.2 Note (individual-rate scaling and monotonicity inversion)**: multiplying any
single rate $\mu_{1k}, \mu_{2k}, \delta_k$, or $r_k$ by $m > 1$ does NOT scale $R_0^k$ by $1 / m$;
moreover, when $\mu_{2k} + \delta_k < \mu_{1k}$, increasing $r_k$ to $m r_k$ ($m > 1$) strictly
*increases* $R_0^k$. -/
theorem not_paper_individual_rate_scaling {m β S₀ N μ₁ μ₂ r δ : ℝ} (hm : 1 < m) (hβ : 0 < β)
    (hS₀ : 0 < S₀) (hN : 0 < N) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : 0 < r) (hδ : 0 < δ) :
    cityR0 β S₀ N (m * μ₁) μ₂ r δ ≠ cityR0 β S₀ N μ₁ μ₂ r δ / m ∧
      cityR0 β S₀ N μ₁ (m * μ₂) r δ ≠ cityR0 β S₀ N μ₁ μ₂ r δ / m ∧
      cityR0 β S₀ N μ₁ μ₂ r (m * δ) ≠ cityR0 β S₀ N μ₁ μ₂ r δ / m ∧
      cityR0 β S₀ N μ₁ μ₂ (m * r) δ ≠ cityR0 β S₀ N μ₁ μ₂ r δ / m ∧
      (μ₂ + δ < μ₁ → cityR0 β S₀ N μ₁ μ₂ r δ < cityR0 β S₀ N μ₁ μ₂ (m * r) δ) := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hμ₁r : μ₁ + r ≠ 0 := by positivity
  have hmμ₁r : m * μ₁ + r ≠ 0 := by positivity
  have hδμ₂ : δ + μ₂ ≠ 0 := by positivity
  have hmμ₂ : δ + m * μ₂ ≠ 0 := by positivity
  have hmδ : m * δ + μ₂ ≠ 0 := by positivity
  have hμ₁mr : μ₁ + m * r ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hdiff : cityR0 β S₀ N (m * μ₁) μ₂ r δ - cityR0 β S₀ N μ₁ μ₂ r δ / m =
        β * S₀ * (δ + μ₂ + r) * (m - 1) * r / (m * (δ + μ₂) * (m * μ₁ + r) * (μ₁ + r) * N) :=
      by rw [cityR0_def, cityR0_def]; field_simp [hm0.ne', hN.ne', hδμ₂, hμ₁r, hmμ₁r]; ring
    linarith [show 0 < β * S₀ * (δ + μ₂ + r) * (m - 1) * r /
      (m * (δ + μ₂) * (m * μ₁ + r) * (μ₁ + r) * N) from by positivity]
  · intro heq
    have hdiff : cityR0 β S₀ N μ₁ (m * μ₂) r δ - cityR0 β S₀ N μ₁ μ₂ r δ / m =
        β * S₀ * (m - 1) * ((δ + m * μ₂) * (δ + μ₂) + r * δ) /
          (m * (δ + m * μ₂) * (δ + μ₂) * (μ₁ + r) * N) :=
      by rw [cityR0_def, cityR0_def]; field_simp [hm0.ne', hN.ne', hδμ₂, hμ₁r, hmμ₂]; ring
    linarith [show 0 < β * S₀ * (m - 1) * ((δ + m * μ₂) * (δ + μ₂) + r * δ) /
      (m * (δ + m * μ₂) * (δ + μ₂) * (μ₁ + r) * N) from by positivity]
  · intro heq
    have hdiff : cityR0 β S₀ N μ₁ μ₂ r (m * δ) - cityR0 β S₀ N μ₁ μ₂ r δ / m =
        β * S₀ * (m - 1) * ((m * δ + μ₂) * (δ + μ₂) + r * μ₂) /
          (m * (m * δ + μ₂) * (δ + μ₂) * (μ₁ + r) * N) :=
      by rw [cityR0_def, cityR0_def]; field_simp [hm0.ne', hN.ne', hδμ₂, hμ₁r, hmδ]; ring
    linarith [show 0 < β * S₀ * (m - 1) * ((m * δ + μ₂) * (δ + μ₂) + r * μ₂) /
      (m * (m * δ + μ₂) * (δ + μ₂) * (μ₁ + r) * N) from by positivity]
  · intro heq
    have hdiff : cityR0 β S₀ N μ₁ μ₂ (m * r) δ - cityR0 β S₀ N μ₁ μ₂ r δ / m =
        β * S₀ * (m - 1) * ((δ + μ₂) * μ₁ + r * ((m + 1) * μ₁ + m * r)) /
          (m * (δ + μ₂) * (μ₁ + m * r) * (μ₁ + r) * N) :=
      by rw [cityR0_def, cityR0_def]; field_simp [hm0.ne', hN.ne', hδμ₂, hμ₁r, hμ₁mr]; ring
    linarith [show 0 < β * S₀ * (m - 1) * ((δ + μ₂) * μ₁ + r * ((m + 1) * μ₁ + m * r)) /
      (m * (δ + μ₂) * (μ₁ + m * r) * (μ₁ + r) * N) from by positivity]
  · intro hinv
    have hdiff : cityR0 β S₀ N μ₁ μ₂ (m * r) δ - cityR0 β S₀ N μ₁ μ₂ r δ =
        β * S₀ * (m - 1) * r * (μ₁ - μ₂ - δ) / ((δ + μ₂) * (μ₁ + m * r) * (μ₁ + r) * N) :=
      by rw [cityR0_def, cityR0_def]; field_simp [hN.ne', hδμ₂, hμ₁r, hμ₁mr]; ring
    have hgap : 0 < μ₁ - μ₂ - δ := by linarith
    linarith [show 0 < β * S₀ * (m - 1) * r * (μ₁ - μ₂ - δ) /
      ((δ + μ₂) * (μ₁ + m * r) * (μ₁ + r) * N) from by positivity]

end Remark32

end

end Papers.arxiv_2004_12308

end
