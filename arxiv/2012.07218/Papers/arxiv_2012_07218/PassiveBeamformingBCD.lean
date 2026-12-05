module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunlong Cai, Ming-Min Zhao, Kaidi Xu, Rui
   Zhang, "Intelligent Reflecting Surface Aided Full-Duplex Communication: Passive Beamforming
   and Deployment Design", arXiv:2012.07218 (v1), https://arxiv.org/abs/2012.07218, DOI:
   https://doi.org/10.1109/TWC.2021.3095939. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07218.SystemModel
public import PaperLib.Optimization.NonlinearProgramming.ComplexQuadraticTransform
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# BCD-Based Passive Beamforming Design, Quadratic Transform, and KKT Stationarity

Formalizes Section IV and Appendix D of Cai, Zhao, Xu, and Zhang (`arXiv:2012.07218v1`) under
standard Lean axioms:

1. **Phase-shift parameterization and fractional reformulation**: `phaseVec`
   ($\boldsymbol{\psi} = \exp(j \boldsymbol{\phi})$), equivalence between the unit-modulus
   passive beamforming problem and unconstrained phase optimization (`isUnitModulus_phaseVec`,
   `exists_phaseVec_of_isUnitModulus`, `isMinOn_L1_unitModulus_iff`), numerator amplitude
   `numerAmp1`, denominator power `denomPow1`, and reciprocal equivalence with `L1`
   (`L1_eq_denomPow1_div`, `fracObj1_eq_inv_L1`, `isMinOn_L1_iff_isMaxOn_fracObj1`).
2. **Quadratic transform equivalence**: `quadTransformObj1` and `theorem4_quadratic_transform`,
   establishing global optimality equivalence via the complex Shen--Yu quadratic transform.
3. **Closed-form block coordinate descent (BCD) updates**:
   - Step 1: auxiliary multiplier update `bcdUpdateV` and global optimality
     `quadTransformObj1_bcdUpdateV_le`.
   - Step 2: positive semidefinite Hermitian matrix `matrixAU`, linear term `vecBU`,
     block-quadratic expansion `quadTransformObj1_eq_quadFormU`, coordinate coefficient
     `coeffBarBU`, and global coordinate update `bcdUpdatePhiUCoord`
     (`quadTransformObj1_bcdUpdatePhiUCoord_le`).
   - Step 3: symmetric IRS 2 quantities `matrixAD`, `vecBD`, `coeffBarBD`, `bcdUpdatePhiDCoord`,
     and `quadTransformObj1_bcdUpdatePhiDCoord_le`, together with centralized Case 2 and Case 3
     specializations (`case2BeamformingObj`, `case3BeamformingObj`).
4. **Algorithm 1 monotonic descent and KKT stationarity**: full sweep `bcdSweep` and multi-step
   iteration `bcdIterate`, monotonic non-increase of `quadTransformObj1` and the true transmit
   power objective `L1` (`bcdSweep_quadTransformObj1_le`, `bcdSweep_L1_le`,
   `bcdIterate_L1_le`), and fixed-point first-order KKT stationarity across all three
   reformulations (`bcdSweep_fixedPoint_stationarity`, `bcdSweep_fixedPoint_kkt_L1`).

## Main declarations

- `Papers.arxiv_2012_07218.phaseVec`, `isUnitModulus_phaseVec`,
  `exists_phaseVec_of_isUnitModulus`.
- `Papers.arxiv_2012_07218.numerAmp1`, `denomPow1`, `L1_eq_denomPow1_div`,
  `fracObj1_eq_inv_L1`.
- `Papers.arxiv_2012_07218.quadTransformObj1`, `theorem4_quadratic_transform`.
- `Papers.arxiv_2012_07218.bcdUpdateV`, `quadTransformObj1_bcdUpdateV_le`.
- `Papers.arxiv_2012_07218.matrixAU`, `vecBU`, `matrixAU_isHermitian`, `matrixAU_posSemidef`,
  `quadTransformObj1_eq_quadFormU`, `coeffBarBU`, `bcdUpdatePhiUCoord`,
  `quadTransformObj1_bcdUpdatePhiUCoord_le`.
- `Papers.arxiv_2012_07218.matrixAD`, `vecBD`, `matrixAD_isHermitian`, `matrixAD_posSemidef`,
  `quadTransformObj1_eq_quadFormD`, `coeffBarBD`, `bcdUpdatePhiDCoord`,
  `quadTransformObj1_bcdUpdatePhiDCoord_le`.
- `Papers.arxiv_2012_07218.bcdSweep`, `bcdIterate`, `bcdSweep_quadTransformObj1_le`,
  `bcdSweep_L1_le`, `bcdSweep_fixedPoint_stationarity`, `bcdSweep_fixedPoint_kkt_L1`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2012.07218v1`):
- `\label{Section4:passivebeamformingalgorithm}` (`problemtheta1`, `eq_problemtheta2222`,
  `trans_prob`, `phi1_subproblem`--`phi2_subproblem`, `tab:table1`, `problemtheta12222`,
  `problemtheta13333`): phase parameterization, Theorem 4, BCD Steps 1--3, Algorithm 1,
  Case 2/3 specializations, and Section IV-B KKT convergence analysis.
- `\label{appendixB}` (`appendixCCCCC1`, `eq_problemtheta2222appendix`): Appendix D proof of
  Theorem 4.

## Formalization Notes

In Theorem 4 and Appendix D, the manuscript
writes $v \in \mathbb{R}$ and $v^2$ (and modulus numerators in Eq. (57)), whereas Step 1 uses
$v^* = b / a \in \mathbb{C}$ and Step 2 uses $|v|^2$; see `README.md#formalization-notes`
for the complex auxiliary variable requirement $v \in \mathbb{C}$ and minor typographic notes on
Eqs. (31) and (33).
-/

public section

open Matrix Real Set
open scoped ComplexOrder

namespace Papers.arxiv_2012_07218

/-! ### Phase Parameterization and Fractional Objective Equivalence -/

/-- Elementwise unit-modulus phase parameterization $\boldsymbol{\psi}(\boldsymbol{\phi})_i =
\exp(j \phi_i)$ mapping unconstrained phase angles $\boldsymbol{\phi} \in \mathbb{R}^n$ onto the
unit-modulus torus. -/
noncomputable def phaseVec {n : ℕ} (φ : Fin n → ℝ) : Fin n → ℂ :=
  fun i ↦ Complex.exp ((φ i : ℂ) * Complex.I)

theorem phaseVec_def {n : ℕ} (φ : Fin n → ℝ) :
    phaseVec φ = fun i ↦ Complex.exp ((φ i : ℂ) * Complex.I) := by rfl

@[simp, grind =]
theorem phaseVec_apply {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) :
    phaseVec φ i = Complex.exp ((φ i : ℂ) * Complex.I) := by rfl

theorem phaseVec_update {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    phaseVec (Function.update φ i t) =
      Function.update (phaseVec φ) i (Complex.exp ((t : ℂ) * Complex.I)) := by
  ext j
  by_cases hj : j = i <;> simp [hj]

/-- Every phase-parameterized beamforming vector has unit-modulus entries. -/
theorem isUnitModulus_phaseVec {n : ℕ} (φ : Fin n → ℝ) :
    IsUnitModulus (phaseVec φ) := by
  intro i
  simp [Complex.norm_exp_ofReal_mul_I]

/-- Every unit-modulus passive beamforming vector arises as `phaseVec φ` for $\phi_i =
\arg(\theta_i)$. -/
theorem exists_phaseVec_of_isUnitModulus {n : ℕ} {θ : Fin n → ℂ} (hθ : IsUnitModulus θ) :
    ∃ φ : Fin n → ℝ, phaseVec φ = θ := by
  refine ⟨fun i ↦ Complex.arg (θ i), ?_⟩
  ext i
  have harg := Complex.norm_mul_exp_arg_mul_I (θ i)
  rw [hθ i, Complex.ofReal_one, one_mul] at harg
  simpa only [phaseVec_apply] using harg

/-- Equivalence between unit-modulus minimization of $L_1$ and unconstrained phase-angle
minimization. -/
theorem isMinOn_L1_unitModulus_iff {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) :
    IsMinOn (fun p : (Fin N₁ → ℂ) × (Fin N₂ → ℂ) ↦ L1 P C p.1 p.2)
        {p | IsUnitModulus p.1 ∧ IsUnitModulus p.2} (phaseVec φU, phaseVec φD) ↔
      IsMinOn (fun p : (Fin N₁ → ℝ) × (Fin N₂ → ℝ) ↦ L1 P C (phaseVec p.1) (phaseVec p.2))
        univ (φU, φD) := by
  rw [isMinOn_iff, isMinOn_univ_iff]
  constructor
  · intro hmin p
    exact hmin (phaseVec p.1, phaseVec p.2) ⟨isUnitModulus_phaseVec p.1, isUnitModulus_phaseVec p.2⟩
  · rintro hmin ⟨θU, θD⟩ ⟨hθU, hθD⟩
    rcases exists_phaseVec_of_isUnitModulus hθU with ⟨ψU, rfl⟩
    rcases exists_phaseVec_of_isUnitModulus hθD with ⟨ψD, rfl⟩
    exact hmin (ψU, ψD)

/-- Numerator complex signal amplitude
$b(\boldsymbol{\theta}_U, \boldsymbol{\theta}_D) \triangleq
(h_{DA} + \mathbf{g}_{DA}^H \boldsymbol{\theta}_D)
(h_{AU} + \mathbf{f}_{AU}^H \boldsymbol{\theta}_U)$. -/
noncomputable def numerAmp1 {N₁ N₂ : ℕ} (C : Case1Channels N₁ N₂)
    (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) : ℂ :=
  (C.hDA + star C.gDA ⬝ᵥ θD) * (C.hAU + star C.fAU ⬝ᵥ θU)

theorem numerAmp1_def {N₁ N₂ : ℕ} (C : Case1Channels N₁ N₂)
    (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) :
    numerAmp1 C θU θD = (C.hDA + star C.gDA ⬝ᵥ θD) * (C.hAU + star C.fAU ⬝ᵥ θU) := by rfl

theorem norm_numerAmp1_sq {N₁ N₂ : ℕ} (C : Case1Channels N₁ N₂)
    (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) :
    ‖numerAmp1 C θU θD‖ ^ 2 = C.lambdaD θD * C.lambdaU θU := by
  rw [numerAmp1_def, norm_mul, mul_pow, C.lambdaD_def, C.lambdaU_def]

theorem numerAmp1_ne_zero_iff {N₁ N₂ : ℕ} (C : Case1Channels N₁ N₂)
    (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) :
    numerAmp1 C θU θD ≠ 0 ↔ 0 < C.lambdaU θU ∧ 0 < C.lambdaD θD := by
  rw [numerAmp1_def, mul_ne_zero_iff, C.lambdaU_def, C.lambdaD_def]
  constructor
  · rintro ⟨hD, hU⟩
    exact ⟨sq_pos_of_pos (norm_pos_iff.mpr hU), sq_pos_of_pos (norm_pos_iff.mpr hD)⟩
  · rintro ⟨hU, hD⟩
    refine ⟨?_, ?_⟩
    · intro h0
      simp [h0] at hD
    · intro h0
      simp [h0] at hU

/-- Denominator interference-plus-noise power combination
$a(\boldsymbol{\theta}_U, \boldsymbol{\theta}_D) \triangleq
\bar{\gamma}_1 \lambda_{DU}(\boldsymbol{\theta}_U, \boldsymbol{\theta}_D) +
\bar{\gamma}_2 \lambda_U(\boldsymbol{\theta}_U) +
\bar{\gamma}_3 \lambda_D(\boldsymbol{\theta}_D)$. -/
noncomputable def denomPow1 {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) : ℝ :=
  γBar1 P * C.lambdaDU θU θD + γBar2 P * C.lambdaU θU + γBar3 P * C.lambdaD θD

theorem denomPow1_def {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) :
    denomPow1 P C θU θD =
      γBar1 P * C.lambdaDU θU θD + γBar2 P * C.lambdaU θU + γBar3 P * C.lambdaD θD := by rfl

theorem denomPow1_nonneg {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) :
    0 ≤ denomPow1 P C θU θD := by
  rw [denomPow1_def]
  have h1 := γBar1_pos P
  have h2 := γBar2_pos P
  have h3 := γBar3_pos P
  have hDU := C.lambdaDU_nonneg θU θD
  have hU := C.lambdaU_nonneg θU
  have hD := C.lambdaD_nonneg θD
  positivity

theorem denomPow1_pos_of_lambdaU_pos {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    {θU : Fin N₁ → ℂ} (θD : Fin N₂ → ℂ) (hU : 0 < C.lambdaU θU) :
    0 < denomPow1 P C θU θD := by
  rw [denomPow1_def]
  have h1 := γBar1_pos P
  have h2 := γBar2_pos P
  have h3 := γBar3_pos P
  have hDU := C.lambdaDU_nonneg θU θD
  have hD := C.lambdaD_nonneg θD
  positivity

theorem denomPow1_pos_of_numerAmp1_ne_zero {N₁ N₂ : ℕ} (P : SystemParams)
    (C : Case1Channels N₁ N₂) {θU : Fin N₁ → ℂ} {θD : Fin N₂ → ℂ}
    (hnum : numerAmp1 C θU θD ≠ 0) :
    0 < denomPow1 P C θU θD := by
  exact denomPow1_pos_of_lambdaU_pos P C θD ((numerAmp1_ne_zero_iff C θU θD).mp hnum).1

/-- Common-denominator identity expressing $L_1$ as `denomPow1 / ‖numerAmp1‖ ^ 2` when the
uplink and downlink effective channel power gains are positive. -/
theorem L1_eq_denomPow1_div {N₁ N₂ : ℕ} {P : SystemParams} {C : Case1Channels N₁ N₂}
    {θU : Fin N₁ → ℂ} {θD : Fin N₂ → ℂ} (hU : 0 < C.lambdaU θU) (hD : 0 < C.lambdaD θD) :
    L1 P C θU θD = denomPow1 P C θU θD / ‖numerAmp1 C θU θD‖ ^ 2 := by
  rw [L1_def, denomPow1_def, norm_numerAmp1_sq]
  field_simp [hU.ne', hD.ne']

/-- Reciprocal identity connecting the single-ratio maximization objective
(`eq_problemtheta2222`) to $(L_1)^{-1}$. -/
theorem fracObj1_eq_inv_L1 {N₁ N₂ : ℕ} {P : SystemParams} {C : Case1Channels N₁ N₂}
    {θU : Fin N₁ → ℂ} {θD : Fin N₂ → ℂ} (hU : 0 < C.lambdaU θU) (hD : 0 < C.lambdaD θD) :
    ‖numerAmp1 C θU θD‖ ^ 2 / denomPow1 P C θU θD = (L1 P C θU θD)⁻¹ := by
  rw [L1_eq_denomPow1_div hU hD, inv_div]

/-- Minimizing $L_1$ over phases with positive channel gains is equivalent to maximizing the
single-ratio objective `‖numerAmp1‖ ^ 2 / denomPow1`. -/
theorem isMinOn_L1_iff_isMaxOn_fracObj1 {N₁ N₂ : ℕ} {P : SystemParams} {C : Case1Channels N₁ N₂}
    {S : Set ((Fin N₁ → ℝ) × (Fin N₂ → ℝ))}
    (hpos : ∀ p ∈ S, 0 < C.lambdaU (phaseVec p.1) ∧ 0 < C.lambdaD (phaseVec p.2))
    {pStar : (Fin N₁ → ℝ) × (Fin N₂ → ℝ)} (hpStar : pStar ∈ S) :
    IsMinOn (fun p ↦ L1 P C (phaseVec p.1) (phaseVec p.2)) S pStar ↔
      IsMaxOn (fun p ↦ ‖numerAmp1 C (phaseVec p.1) (phaseVec p.2)‖ ^ 2 /
        denomPow1 P C (phaseVec p.1) (phaseVec p.2)) S pStar := by
  rw [isMinOn_iff, isMaxOn_iff]
  rcases hpos pStar hpStar with ⟨hUStar, hDStar⟩
  have hdenStar : 0 < denomPow1 P C (phaseVec pStar.1) (phaseVec pStar.2) :=
    denomPow1_pos_of_lambdaU_pos P C _ hUStar
  have hLStar_pos : 0 < L1 P C (phaseVec pStar.1) (phaseVec pStar.2) := by
    rw [L1_eq_denomPow1_div hUStar hDStar, norm_numerAmp1_sq]
    positivity
  constructor
  · intro hmin p hp
    rcases hpos p hp with ⟨hU, hD⟩
    rw [fracObj1_eq_inv_L1 hU hD, fracObj1_eq_inv_L1 hUStar hDStar]
    exact inv_anti₀ hLStar_pos (hmin p hp)
  · intro hmax p hp
    rcases hpos p hp with ⟨hU, hD⟩
    have hden : 0 < denomPow1 P C (phaseVec p.1) (phaseVec p.2) :=
      denomPow1_pos_of_lambdaU_pos P C _ hU
    have hLP_pos : 0 < L1 P C (phaseVec p.1) (phaseVec p.2) := by
      rw [L1_eq_denomPow1_div hU hD, norm_numerAmp1_sq]
      positivity
    have hstep := hmax p hp
    rw [fracObj1_eq_inv_L1 hU hD, fracObj1_eq_inv_L1 hUStar hDStar] at hstep
    exact (inv_le_inv₀ hLP_pos hLStar_pos).mp hstep

/-! ### Complex Quadratic Transform Equivalence (Theorem 4) -/

/-- Transformed quadratic objective obtained by applying the complex
Shen--Yu quadratic transform to `numerAmp1` and `denomPow1`. -/
noncomputable def quadTransformObj1 {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) : ℝ :=
  Optimization.complexQuadraticTransform
    (fun p : (Fin N₁ → ℝ) × (Fin N₂ → ℝ) ↦ numerAmp1 C (phaseVec p.1) (phaseVec p.2))
    (fun p ↦ denomPow1 P C (phaseVec p.1) (phaseVec p.2)) v (φU, φD)

theorem quadTransformObj1_def {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) :
    quadTransformObj1 P C v φU φD =
      Optimization.complexQuadraticTransform
        (fun p : (Fin N₁ → ℝ) × (Fin N₂ → ℝ) ↦ numerAmp1 C (phaseVec p.1) (phaseVec p.2))
        (fun p ↦ denomPow1 P C (phaseVec p.1) (phaseVec p.2)) v (φU, φD) := by rfl

theorem quadTransformObj1_eq {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) :
    quadTransformObj1 P C v φU φD =
      ‖v‖ ^ 2 * denomPow1 P C (phaseVec φU) (phaseVec φD) -
        2 * (star v * numerAmp1 C (phaseVec φU) (phaseVec φD)).re := by rfl

/-- **Global optimality equivalence via the complex quadratic transform.** Whenever `denomPow1`
is strictly positive for all phase pairs,
$(\boldsymbol{\phi}_U^*, \boldsymbol{\phi}_D^*)$ globally maximizes the fractional objective
`‖numerAmp1‖ ^ 2 / denomPow1` if and only if $(v^*, (\boldsymbol{\phi}_U^*,
\boldsymbol{\phi}_D^*))$ with $v^* = \text{numerAmp1} / \text{denomPow1}$ globally minimizes
`quadTransformObj1` over $\mathbb{C} \times (\mathbb{R}^{N_1} \times \mathbb{R}^{N_2})$. -/
theorem theorem4_quadratic_transform {N₁ N₂ : ℕ} {P : SystemParams} {C : Case1Channels N₁ N₂}
    (hden : ∀ (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ),
      0 < denomPow1 P C (phaseVec φU) (phaseVec φD))
    (φUStar : Fin N₁ → ℝ) (φDStar : Fin N₂ → ℝ) :
    IsMaxOn (fun p : (Fin N₁ → ℝ) × (Fin N₂ → ℝ) ↦
        ‖numerAmp1 C (phaseVec p.1) (phaseVec p.2)‖ ^ 2 /
          denomPow1 P C (phaseVec p.1) (phaseVec p.2))
      univ (φUStar, φDStar) ↔
    IsMinOn (fun q : ℂ × ((Fin N₁ → ℝ) × (Fin N₂ → ℝ)) ↦
        quadTransformObj1 P C q.1 q.2.1 q.2.2)
      univ
      (numerAmp1 C (phaseVec φUStar) (phaseVec φDStar) /
        (denomPow1 P C (phaseVec φUStar) (phaseVec φDStar) : ℂ),
       (φUStar, φDStar)) := by
  have h := Optimization.isMaxOn_norm_sq_div_iff_isMinOn_complexQuadraticTransform
    (fun p : (Fin N₁ → ℝ) × (Fin N₂ → ℝ) ↦ numerAmp1 C (phaseVec p.1) (phaseVec p.2))
    (fun p ↦ denomPow1 P C (phaseVec p.1) (phaseVec p.2))
    (S := univ) (fun p _ ↦ hden p.1 p.2) (mem_univ (φUStar, φDStar))
  simpa only [univ_prod_univ, quadTransformObj1_def] using h

/-! ### BCD Subproblems (Steps 1, 2, and 3) -/

/-- **Step 1 closed-form update** $v^* = b / a$ minimizing `quadTransformObj1` with respect to
$v \in \mathbb{C}$ for fixed $(\boldsymbol{\phi}_U, \boldsymbol{\phi}_D)$. -/
noncomputable def bcdUpdateV {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) : ℂ :=
  numerAmp1 C (phaseVec φU) (phaseVec φD) /
    (denomPow1 P C (phaseVec φU) (phaseVec φD) : ℂ)

theorem bcdUpdateV_def {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) :
    bcdUpdateV P C φU φD =
      numerAmp1 C (phaseVec φU) (phaseVec φD) /
        (denomPow1 P C (phaseVec φU) (phaseVec φD) : ℂ) := by rfl

theorem quadTransformObj1_bcdUpdateV {N₁ N₂ : ℕ} {P : SystemParams} {C : Case1Channels N₁ N₂}
    {φU : Fin N₁ → ℝ} {φD : Fin N₂ → ℝ}
    (hden : denomPow1 P C (phaseVec φU) (phaseVec φD) ≠ 0) :
    quadTransformObj1 P C (bcdUpdateV P C φU φD) φU φD =
      -(‖numerAmp1 C (phaseVec φU) (phaseVec φD)‖ ^ 2 /
        denomPow1 P C (phaseVec φU) (phaseVec φD)) := by
  rw [quadTransformObj1_def, bcdUpdateV_def]
  exact Optimization.complexQuadraticTransform_minimizer
    (fun p : (Fin N₁ → ℝ) × (Fin N₂ → ℝ) ↦ numerAmp1 C (phaseVec p.1) (phaseVec p.2))
    (fun p ↦ denomPow1 P C (phaseVec p.1) (phaseVec p.2)) (x := (φU, φD)) hden

/-- Global optimality of `bcdUpdateV` in Step 1 whenever `0 < denomPow1`. -/
theorem quadTransformObj1_bcdUpdateV_le {N₁ N₂ : ℕ} {P : SystemParams} {C : Case1Channels N₁ N₂}
    {φU : Fin N₁ → ℝ} {φD : Fin N₂ → ℝ}
    (hden : 0 < denomPow1 P C (phaseVec φU) (phaseVec φD)) (v : ℂ) :
    quadTransformObj1 P C (bcdUpdateV P C φU φD) φU φD ≤ quadTransformObj1 P C v φU φD := by
  rw [quadTransformObj1_bcdUpdateV hden.ne', quadTransformObj1_def]
  exact Optimization.neg_norm_sq_div_le_complexQuadraticTransform
    (fun p : (Fin N₁ → ℝ) × (Fin N₂ → ℝ) ↦ numerAmp1 C (phaseVec p.1) (phaseVec p.2))
    (fun p ↦ denomPow1 P C (phaseVec p.1) (phaseVec p.2)) v (x := (φU, φD)) hden

/-- Uniqueness of the Step 1 minimizer when `0 < denomPow1`. -/
theorem eq_bcdUpdateV_of_quadTransformObj1_le {N₁ N₂ : ℕ} {P : SystemParams}
    {C : Case1Channels N₁ N₂} {v : ℂ} {φU : Fin N₁ → ℝ} {φD : Fin N₂ → ℝ}
    (hden : 0 < denomPow1 P C (phaseVec φU) (phaseVec φD))
    (hle : quadTransformObj1 P C v φU φD ≤
      quadTransformObj1 P C (bcdUpdateV P C φU φD) φU φD) :
    v = bcdUpdateV P C φU φD := by
  rw [quadTransformObj1_bcdUpdateV hden.ne', quadTransformObj1_def] at hle
  rw [bcdUpdateV_def]
  exact Optimization.eq_div_of_complexQuadraticTransform_le
    (fun p : (Fin N₁ → ℝ) × (Fin N₂ → ℝ) ↦ numerAmp1 C (phaseVec p.1) (phaseVec p.2))
    (fun p ↦ denomPow1 P C (phaseVec p.1) (phaseVec p.2)) (x := (φU, φD)) hden hle

/-! #### Internal Algebraic Helpers for Hermitian Coordinate Updates -/

private theorem star_mul_exp_arg_mul_I (w : ℂ) :
    star w * Complex.exp ((Complex.arg w : ℂ) * Complex.I) = (‖w‖ : ℂ) := by
  by_cases hw : w = 0
  · simp [hw]
  · have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    have hexp := Complex.norm_mul_exp_arg_mul_I w
    have hconj : star w * w = (‖w‖ : ℂ) * (‖w‖ : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow, sq]
    apply mul_left_cancel₀ hnw
    calc
      (‖w‖ : ℂ) * (star w * Complex.exp ((Complex.arg w : ℂ) * Complex.I))
        = star w * ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) := by ring
      _ = star w * w := by rw [hexp]
      _ = (‖w‖ : ℂ) * (‖w‖ : ℂ) := hconj

private theorem re_star_mul_exp_le_norm (w : ℂ) (t : ℝ) :
    (star w * Complex.exp ((t : ℂ) * Complex.I)).re ≤ ‖w‖ := by
  calc
    (star w * Complex.exp ((t : ℂ) * Complex.I)).re
      ≤ ‖star w * Complex.exp ((t : ℂ) * Complex.I)‖ := Complex.re_le_norm _
    _ = ‖w‖ := by rw [norm_mul, norm_star, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem norm_sq_add_star_dotProduct_expand {m : ℕ} (c : ℂ) (f ψ : Fin m → ℂ) :
    ‖c + star f ⬝ᵥ ψ‖ ^ 2 =
      ‖c‖ ^ 2 + ‖star f ⬝ᵥ ψ‖ ^ 2 + 2 * (star ψ ⬝ᵥ fun i ↦ f i * c).re := by
  have h1 : ‖c + star f ⬝ᵥ ψ‖ ^ 2 =
      ‖c‖ ^ 2 + ‖star f ⬝ᵥ ψ‖ ^ 2 + 2 * (star (star f ⬝ᵥ ψ) * c).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have h2 : star (star f ⬝ᵥ ψ) * c = star ψ ⬝ᵥ fun i ↦ f i * c := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h1, h2]

private theorem re_mul_add_star_dotProduct_expand {m : ℕ} (w c : ℂ) (f ψ : Fin m → ℂ) :
    (w * (c + star f ⬝ᵥ ψ)).re =
      (w * c).re + (star ψ ⬝ᵥ fun i ↦ star w * f i).re := by
  rw [mul_add, Complex.add_re]
  congr 1
  have hconj : star (w * (star f ⬝ᵥ ψ)) = star ψ ⬝ᵥ fun i ↦ star w * f i := by
    simp only [dotProduct, Pi.star_apply, Finset.mul_sum, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [← Complex.conj_re, ← Complex.star_def, hconj]

private theorem rankTwo_quadForm_eq {m : ℕ} (v : ℂ) (γ₁ γ₂ : ℝ) (f₁ f₂ x : Fin m → ℂ) :
    (star x ⬝ᵥ
      (Matrix.of (fun i k ↦
        ((‖v‖ ^ 2 : ℝ) : ℂ) *
          ((γ₁ : ℂ) * (f₁ i * star (f₁ k)) + (γ₂ : ℂ) * (f₂ i * star (f₂ k)))) *ᵥ x)) =
      ((‖v‖ ^ 2 * (γ₁ * ‖star f₁ ⬝ᵥ x‖ ^ 2 + γ₂ * ‖star f₂ ⬝ᵥ x‖ ^ 2) : ℝ) : ℂ) := by
  have hnorm : ∀ f : Fin m → ℂ,
      (∑ i : Fin m, star (x i) * f i) * (∑ k : Fin m, star (f k) * x k) =
        ((‖star f ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
    intro f
    have hconj : (∑ i : Fin m, star (x i) * f i) = star (star f ⬝ᵥ x) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hconj]
    change star (star f ⬝ᵥ x) * (star f ⬝ᵥ x) = _
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  have hexpand :
      (star x ⬝ᵥ
        (Matrix.of (fun i k ↦
          ((‖v‖ ^ 2 : ℝ) : ℂ) *
            ((γ₁ : ℂ) * (f₁ i * star (f₁ k)) + (γ₂ : ℂ) * (f₂ i * star (f₂ k)))) *ᵥ x)) =
      ((‖v‖ ^ 2 : ℝ) : ℂ) *
        ((γ₁ : ℂ) * ((∑ i : Fin m, star (x i) * f₁ i) * (∑ k : Fin m, star (f₁ k) * x k)) +
          (γ₂ : ℂ) * ((∑ i : Fin m, star (x i) * f₂ i) * (∑ k : Fin m, star (f₂ k) * x k))) := by
    simp only [dotProduct, mulVec, of_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul,
      add_mul, mul_add, Finset.sum_add_distrib]
    congr 1 <;>
      { rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring }
  rw [hexpand, hnorm f₁, hnorm f₂]
  push_cast
  ring

private theorem update_eq_add_single_sub {ι α : Type*} [DecidableEq ι] [AddCommGroup α]
    (θ : ι → α) (n : ι) (z : α) :
    Function.update θ n z = θ + Pi.single n (z - θ n) := by
  ext i
  by_cases hi : i = n <;> simp [hi]

private theorem hermitian_quadForm_update_sub {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (b θ : Fin m → ℂ) (n : Fin m) (z : ℂ) :
    (star (Function.update θ n z) ⬝ᵥ (A *ᵥ Function.update θ n z) -
        2 * (star (Function.update θ n z) ⬝ᵥ b)).re -
      (star θ ⬝ᵥ (A *ᵥ θ) - 2 * (star θ ⬝ᵥ b)).re =
    (A n n).re * (‖z‖ ^ 2 - ‖θ n‖ ^ 2) -
      2 * (star (A n n * θ n - (∑ k : Fin m, A n k * θ k) + b n) * z).re +
      2 * (star (A n n * θ n - (∑ k : Fin m, A n k * θ k) + b n) * θ n).re := by
  set δ : ℂ := z - θ n
  set e : Fin m → ℂ := Pi.single n δ
  have hupd : Function.update θ n z = θ + e := update_eq_add_single_sub θ n z
  have hAe : A *ᵥ e = fun i ↦ A i n * δ := by
    ext i
    simp [e, Matrix.mulVec_single]
  have hstare : star e = Pi.single n (star δ) := by
    ext i
    by_cases hi : i = n <;> simp [e, hi]
  have hdiag_im : (A n n).im = 0 := by
    have hnn : star (A n n) = A n n := congr_fun (congr_fun hA n) n
    have him := congr_arg Complex.im hnn
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hee : (star e ⬝ᵥ (A *ᵥ e)).re = (A n n).re * ‖δ‖ ^ 2 := by
    rw [hstare, hAe, single_dotProduct]
    have hδ : star δ * (A n n * δ) = A n n * ((‖δ‖ ^ 2 : ℝ) : ℂ) := by
      have hconj : star δ * δ = ((‖δ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      calc
        star δ * (A n n * δ) = A n n * (star δ * δ) := by ring
        _ = A n n * ((‖δ‖ ^ 2 : ℝ) : ℂ) := by rw [hconj]
    rw [hδ]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hdiag_im]
    ring
  have heθ : (star e ⬝ᵥ (A *ᵥ θ)).re = (star ((A *ᵥ θ) n) * δ).re := by
    rw [hstare, single_dotProduct, ← Complex.conj_re, ← Complex.star_def, star_mul',
      star_star, mul_comm]
  have hθe : (star θ ⬝ᵥ (A *ᵥ e)).re = (star ((A *ᵥ θ) n) * δ).re := by
    rw [hAe]
    have hsum : (star θ ⬝ᵥ fun i ↦ A i n * δ) = star ((A *ᵥ θ) n) * δ := by
      simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hAni : A i n = star (A n i) := by
        have := congr_fun (congr_fun hA i) n
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hAni]
      ring
    rw [hsum]
  have heb : (star e ⬝ᵥ b).re = (star (b n) * δ).re := by
    rw [hstare, single_dotProduct, ← Complex.conj_re, ← Complex.star_def, star_mul',
      star_star, mul_comm]
  have hAθn : (A *ᵥ θ) n = ∑ k : Fin m, A n k * θ k := rfl
  have hexp :
      star (θ + e) ⬝ᵥ (A *ᵥ (θ + e)) - 2 * (star (θ + e) ⬝ᵥ b) -
        (star θ ⬝ᵥ (A *ᵥ θ) - 2 * (star θ ⬝ᵥ b)) =
      star e ⬝ᵥ (A *ᵥ e) + star e ⬝ᵥ (A *ᵥ θ) + star θ ⬝ᵥ (A *ᵥ e) - 2 * (star e ⬝ᵥ b) := by
    simp only [mulVec_add, star_add, add_dotProduct, dotProduct_add]
    ring
  rw [hupd, ← Complex.sub_re, hexp]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero]
  rw [hee, heθ, hθe, heb, hAθn]
  simp only [δ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, hdiag_im]
  ring

/-! #### Step 2: IRS 1 Quadratic Subproblem and Closed-Form Coordinate Update -/

/-- Positive semidefinite quadratic matrix $\mathbf{A}_{\psi_U} \triangleq
|v|^2 (\bar{\gamma}_1 \mathbf{f}_{DU} \mathbf{f}_{DU}^H +
\bar{\gamma}_2 \mathbf{f}_{AU} \mathbf{f}_{AU}^H)$. -/
noncomputable def matrixAU {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) (v : ℂ) :
    Matrix (Fin N₁) (Fin N₁) ℂ :=
  Matrix.of fun i k ↦
    ((‖v‖ ^ 2 : ℝ) : ℂ) *
      ((γBar1 P : ℂ) * (C.fDU i * star (C.fDU k)) +
        (γBar2 P : ℂ) * (C.fAU i * star (C.fAU k)))

@[simp, grind =]
theorem matrixAU_apply {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) (v : ℂ)
    (i k : Fin N₁) :
    matrixAU P C v i k =
      ((‖v‖ ^ 2 : ℝ) : ℂ) *
        ((γBar1 P : ℂ) * (C.fDU i * star (C.fDU k)) +
          (γBar2 P : ℂ) * (C.fAU i * star (C.fAU k))) := by rfl

/-- Linear coefficient vector $\mathbf{b}_{\psi_U}$ in the IRS 1 quadratic subproblem. -/
noncomputable def vecBU {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) (v : ℂ)
    (θD : Fin N₂ → ℂ) : Fin N₁ → ℂ :=
  fun i ↦
    v * (star C.hDA + star θD ⬝ᵥ C.gDA) * C.fAU i -
      ((‖v‖ ^ 2 : ℝ) : ℂ) *
        ((γBar1 P : ℂ) * C.fDU i * (C.g + star C.gDU ⬝ᵥ θD) +
          (γBar2 P : ℂ) * C.fAU i * C.hAU)

@[simp, grind =]
theorem vecBU_apply {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) (v : ℂ)
    (θD : Fin N₂ → ℂ) (i : Fin N₁) :
    vecBU P C v θD i =
      v * (star C.hDA + star θD ⬝ᵥ C.gDA) * C.fAU i -
        ((‖v‖ ^ 2 : ℝ) : ℂ) *
          ((γBar1 P : ℂ) * C.fDU i * (C.g + star C.gDU ⬝ᵥ θD) +
            (γBar2 P : ℂ) * C.fAU i * C.hAU) := by rfl

/-- `matrixAU P C v` is Hermitian for all $v \in \mathbb{C}$. -/
theorem matrixAU_isHermitian {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) (v : ℂ) :
    (matrixAU P C v).IsHermitian := by
  ext i k
  rw [conjTranspose_apply, matrixAU_apply, matrixAU_apply]
  simp only [star_mul', star_add, star_star]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

/-- `matrixAU P C v` is positive semidefinite for all $v \in \mathbb{C}$. -/
theorem matrixAU_posSemidef {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) (v : ℂ) :
    (matrixAU P C v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (matrixAU_isHermitian P C v) fun x ↦ ?_
  rw [matrixAU, rankTwo_quadForm_eq, Complex.zero_le_real]
  exact mul_nonneg (sq_nonneg _)
    (add_nonneg (mul_nonneg (γBar1_pos P).le (sq_nonneg _))
      (mul_nonneg (γBar2_pos P).le (sq_nonneg _)))

/-- Exact block-quadratic expansion of `quadTransformObj1` with respect to $\boldsymbol{\psi}_U =
\text{phaseVec }\boldsymbol{\phi}_U$. -/
theorem quadTransformObj1_eq_quadFormU {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) :
    quadTransformObj1 P C v φU φD =
      (star (phaseVec φU) ⬝ᵥ (matrixAU P C v *ᵥ phaseVec φU) -
          2 * (star (phaseVec φU) ⬝ᵥ vecBU P C v (phaseVec φD))).re +
        ‖v‖ ^ 2 * (γBar1 P * ‖C.g + star C.gDU ⬝ᵥ phaseVec φD‖ ^ 2 +
          γBar2 P * ‖C.hAU‖ ^ 2 + γBar3 P * C.lambdaD (phaseVec φD)) -
        2 * (star v * (C.hDA + star C.gDA ⬝ᵥ phaseVec φD) * C.hAU).re := by
  set ψU := phaseVec φU
  set ψD := phaseVec φD
  have hDU_rearr : C.g + star C.fDU ⬝ᵥ ψU + star C.gDU ⬝ᵥ ψD =
      (C.g + star C.gDU ⬝ᵥ ψD) + star C.fDU ⬝ᵥ ψU := by ring
  have hlamDU : C.lambdaDU ψU ψD =
      ‖C.g + star C.gDU ⬝ᵥ ψD‖ ^ 2 + ‖star C.fDU ⬝ᵥ ψU‖ ^ 2 +
        2 * (star ψU ⬝ᵥ fun i ↦ C.fDU i * (C.g + star C.gDU ⬝ᵥ ψD)).re := by
    rw [C.lambdaDU_def, hDU_rearr, norm_sq_add_star_dotProduct_expand]
  have hlamU : C.lambdaU ψU =
      ‖C.hAU‖ ^ 2 + ‖star C.fAU ⬝ᵥ ψU‖ ^ 2 +
        2 * (star ψU ⬝ᵥ fun i ↦ C.fAU i * C.hAU).re := by
    rw [C.lambdaU_def, norm_sq_add_star_dotProduct_expand]
  have hnum : (star v * numerAmp1 C ψU ψD).re =
      (star v * (C.hDA + star C.gDA ⬝ᵥ ψD) * C.hAU).re +
        (star ψU ⬝ᵥ fun i ↦ v * (star C.hDA + star ψD ⬝ᵥ C.gDA) * C.fAU i).re := by
    rw [numerAmp1_def, ← mul_assoc, re_mul_add_star_dotProduct_expand]
    have hdot : star (star C.gDA ⬝ᵥ ψD) = star ψD ⬝ᵥ C.gDA := by
      simp [dotProduct, mul_comm]
    have hfn : (fun i ↦ star (star v * (C.hDA + star C.gDA ⬝ᵥ ψD)) * C.fAU i) =
        fun i ↦ v * (star C.hDA + star ψD ⬝ᵥ C.gDA) * C.fAU i := by
      funext i
      simp only [star_mul', star_add, star_star, hdot]
    rw [hfn]
  have hquad : (star ψU ⬝ᵥ (matrixAU P C v *ᵥ ψU)).re =
      ‖v‖ ^ 2 * (γBar1 P * ‖star C.fDU ⬝ᵥ ψU‖ ^ 2 + γBar2 P * ‖star C.fAU ⬝ᵥ ψU‖ ^ 2) := by
    rw [matrixAU, rankTwo_quadForm_eq, Complex.ofReal_re]
  have hlin : (star ψU ⬝ᵥ vecBU P C v ψD).re =
      (star ψU ⬝ᵥ fun i ↦ v * (star C.hDA + star ψD ⬝ᵥ C.gDA) * C.fAU i).re -
        ‖v‖ ^ 2 * (γBar1 P * (star ψU ⬝ᵥ fun i ↦ C.fDU i * (C.g + star C.gDU ⬝ᵥ ψD)).re +
          γBar2 P * (star ψU ⬝ᵥ fun i ↦ C.fAU i * C.hAU).re) := by
    have hsplit : star ψU ⬝ᵥ vecBU P C v ψD =
        (star ψU ⬝ᵥ fun i ↦ v * (star C.hDA + star ψD ⬝ᵥ C.gDA) * C.fAU i) -
          ((‖v‖ ^ 2 : ℝ) : ℂ) *
            ((γBar1 P : ℂ) * (star ψU ⬝ᵥ fun i ↦ C.fDU i * (C.g + star C.gDU ⬝ᵥ ψD)) +
              (γBar2 P : ℂ) * (star ψU ⬝ᵥ fun i ↦ C.fAU i * C.hAU)) := by
      simp only [dotProduct, vecBU_apply, Finset.mul_sum, mul_sub, mul_add]
      rw [Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have h2re : (star ψU ⬝ᵥ (matrixAU P C v *ᵥ ψU) - 2 * (star ψU ⬝ᵥ vecBU P C v ψD)).re =
      (star ψU ⬝ᵥ (matrixAU P C v *ᵥ ψU)).re - 2 * (star ψU ⬝ᵥ vecBU P C v ψD).re := by
    simp [Complex.sub_re, Complex.mul_re]
  rw [quadTransformObj1_eq, denomPow1_def, hlamDU, hlamU, hnum, h2re, hquad, hlin]
  ring

/-- Scalar coordinate coefficient $\bar{b}_{\psi_{U, n}} = \mathbf{A}_{\psi_U}(n, n)\psi_U(n) -
\mathbf{A}_{\psi_U}(n, :)\boldsymbol{\psi}_U + \mathbf{b}_{\psi_U}(n)$. -/
noncomputable def coeffBarBU {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) (v : ℂ)
    (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) (n : Fin N₁) : ℂ :=
  matrixAU P C v n n * θU n - (∑ m : Fin N₁, matrixAU P C v n m * θU m) + vecBU P C v θD n

theorem coeffBarBU_def {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) (v : ℂ)
    (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) (n : Fin N₁) :
    coeffBarBU P C v θU θD n =
      matrixAU P C v n n * θU n - (∑ m : Fin N₁, matrixAU P C v n m * θU m) +
        vecBU P C v θD n := by rfl

/-- Exact single-coordinate difference identity for `quadTransformObj1` along coordinate `n` of
$\boldsymbol{\phi}_U$. -/
theorem quadTransformObj1_updatePhiU_sub {N₁ N₂ : ℕ} (P : SystemParams)
    (C : Case1Channels N₁ N₂) (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ)
    (n : Fin N₁) (t : ℝ) :
    quadTransformObj1 P C v (Function.update φU n t) φD - quadTransformObj1 P C v φU φD =
      -2 * (star (coeffBarBU P C v (phaseVec φU) (phaseVec φD) n) *
          Complex.exp ((t : ℂ) * Complex.I)).re +
        2 * (star (coeffBarBU P C v (phaseVec φU) (phaseVec φD) n) * phaseVec φU n).re := by
  rw [quadTransformObj1_eq_quadFormU P C v (Function.update φU n t) φD,
    quadTransformObj1_eq_quadFormU P C v φU φD]
  have hsub := hermitian_quadForm_update_sub (matrixAU_isHermitian P C v)
    (vecBU P C v (phaseVec φD)) (phaseVec φU) n (Complex.exp ((t : ℂ) * Complex.I))
  rw [phaseVec_update]
  have hnorm : ‖Complex.exp ((t : ℂ) * Complex.I)‖ ^ 2 - ‖phaseVec φU n‖ ^ 2 = 0 := by
    simp [Complex.norm_exp_ofReal_mul_I]
  rw [hnorm, mul_zero, zero_sub, ← coeffBarBU_def] at hsub
  rw [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub, hsub]
  ring

/-- **Step 2 closed-form coordinate update** setting $\phi_U(n) \leftarrow
\arg(\bar{b}_{\psi_{U, n}})$. -/
noncomputable def bcdUpdatePhiUCoord {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) (n : Fin N₁) : Fin N₁ → ℝ :=
  Function.update φU n (Complex.arg (coeffBarBU P C v (phaseVec φU) (phaseVec φD) n))

theorem bcdUpdatePhiUCoord_def {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) (n : Fin N₁) :
    bcdUpdatePhiUCoord P C v φU φD n =
      Function.update φU n (Complex.arg (coeffBarBU P C v (phaseVec φU) (phaseVec φD) n)) := by rfl

/-- Global optimality of `bcdUpdatePhiUCoord` over all single-coordinate angles $t \in \mathbb{R}$.
-/
theorem quadTransformObj1_bcdUpdatePhiUCoord_le {N₁ N₂ : ℕ} (P : SystemParams)
    (C : Case1Channels N₁ N₂) (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ)
    (n : Fin N₁) (t : ℝ) :
    quadTransformObj1 P C v (bcdUpdatePhiUCoord P C v φU φD n) φD ≤
      quadTransformObj1 P C v (Function.update φU n t) φD := by
  set bBar := coeffBarBU P C v (phaseVec φU) (phaseVec φD) n
  have h1 := quadTransformObj1_updatePhiU_sub P C v φU φD n (Complex.arg bBar)
  have h2 := quadTransformObj1_updatePhiU_sub P C v φU φD n t
  have hopt : (star bBar * Complex.exp ((Complex.arg bBar : ℂ) * Complex.I)).re = ‖bBar‖ := by
    rw [star_mul_exp_arg_mul_I, Complex.ofReal_re]
  have hle : (star bBar * Complex.exp ((t : ℂ) * Complex.I)).re ≤ ‖bBar‖ :=
    re_star_mul_exp_le_norm bBar t
  rw [bcdUpdatePhiUCoord_def]
  linarith

/-! #### Step 3: IRS 2 Quadratic Subproblem and Closed-Form Coordinate Update -/

/-- Positive semidefinite quadratic matrix $\mathbf{A}_{\psi_D} \triangleq
|v|^2 (\bar{\gamma}_1 \mathbf{g}_{DU} \mathbf{g}_{DU}^H +
\bar{\gamma}_3 \mathbf{g}_{DA} \mathbf{g}_{DA}^H)$ for the IRS 2 subproblem. -/
noncomputable def matrixAD {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) (v : ℂ) :
    Matrix (Fin N₂) (Fin N₂) ℂ :=
  Matrix.of fun i k ↦
    ((‖v‖ ^ 2 : ℝ) : ℂ) *
      ((γBar1 P : ℂ) * (C.gDU i * star (C.gDU k)) +
        (γBar3 P : ℂ) * (C.gDA i * star (C.gDA k)))

@[simp, grind =]
theorem matrixAD_apply {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) (v : ℂ)
    (i k : Fin N₂) :
    matrixAD P C v i k =
      ((‖v‖ ^ 2 : ℝ) : ℂ) *
        ((γBar1 P : ℂ) * (C.gDU i * star (C.gDU k)) +
          (γBar3 P : ℂ) * (C.gDA i * star (C.gDA k))) := by rfl

/-- Linear coefficient vector $\mathbf{b}_{\psi_D}$ in the IRS 2 quadratic subproblem. -/
noncomputable def vecBD {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) (v : ℂ)
    (θU : Fin N₁ → ℂ) : Fin N₂ → ℂ :=
  fun i ↦
    v * (star C.hAU + star θU ⬝ᵥ C.fAU) * C.gDA i -
      ((‖v‖ ^ 2 : ℝ) : ℂ) *
        ((γBar1 P : ℂ) * C.gDU i * (C.g + star C.fDU ⬝ᵥ θU) +
          (γBar3 P : ℂ) * C.gDA i * C.hDA)

@[simp, grind =]
theorem vecBD_apply {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) (v : ℂ)
    (θU : Fin N₁ → ℂ) (i : Fin N₂) :
    vecBD P C v θU i =
      v * (star C.hAU + star θU ⬝ᵥ C.fAU) * C.gDA i -
        ((‖v‖ ^ 2 : ℝ) : ℂ) *
          ((γBar1 P : ℂ) * C.gDU i * (C.g + star C.fDU ⬝ᵥ θU) +
            (γBar3 P : ℂ) * C.gDA i * C.hDA) := by rfl

/-- `matrixAD P C v` is Hermitian for all $v \in \mathbb{C}$. -/
theorem matrixAD_isHermitian {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) (v : ℂ) :
    (matrixAD P C v).IsHermitian := by
  ext i k
  rw [conjTranspose_apply, matrixAD_apply, matrixAD_apply]
  simp only [star_mul', star_add, star_star]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

/-- `matrixAD P C v` is positive semidefinite for all $v \in \mathbb{C}$. -/
theorem matrixAD_posSemidef {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) (v : ℂ) :
    (matrixAD P C v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (matrixAD_isHermitian P C v) fun x ↦ ?_
  rw [matrixAD, rankTwo_quadForm_eq, Complex.zero_le_real]
  exact mul_nonneg (sq_nonneg _)
    (add_nonneg (mul_nonneg (γBar1_pos P).le (sq_nonneg _))
      (mul_nonneg (γBar3_pos P).le (sq_nonneg _)))

/-- Exact block-quadratic expansion of `quadTransformObj1` with respect to $\boldsymbol{\psi}_D =
\text{phaseVec }\boldsymbol{\phi}_D$. -/
theorem quadTransformObj1_eq_quadFormD {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) :
    quadTransformObj1 P C v φU φD =
      (star (phaseVec φD) ⬝ᵥ (matrixAD P C v *ᵥ phaseVec φD) -
          2 * (star (phaseVec φD) ⬝ᵥ vecBD P C v (phaseVec φU))).re +
        ‖v‖ ^ 2 * (γBar1 P * ‖C.g + star C.fDU ⬝ᵥ phaseVec φU‖ ^ 2 +
          γBar2 P * C.lambdaU (phaseVec φU) + γBar3 P * ‖C.hDA‖ ^ 2) -
        2 * (star v * C.hDA * (C.hAU + star C.fAU ⬝ᵥ phaseVec φU)).re := by
  set ψU := phaseVec φU
  set ψD := phaseVec φD
  have hlamDU : C.lambdaDU ψU ψD =
      ‖C.g + star C.fDU ⬝ᵥ ψU‖ ^ 2 + ‖star C.gDU ⬝ᵥ ψD‖ ^ 2 +
        2 * (star ψD ⬝ᵥ fun i ↦ C.gDU i * (C.g + star C.fDU ⬝ᵥ ψU)).re := by
    rw [C.lambdaDU_def, norm_sq_add_star_dotProduct_expand]
  have hlamD : C.lambdaD ψD =
      ‖C.hDA‖ ^ 2 + ‖star C.gDA ⬝ᵥ ψD‖ ^ 2 +
        2 * (star ψD ⬝ᵥ fun i ↦ C.gDA i * C.hDA).re := by
    rw [C.lambdaD_def, norm_sq_add_star_dotProduct_expand]
  have hnum : (star v * numerAmp1 C ψU ψD).re =
      (star v * C.hDA * (C.hAU + star C.fAU ⬝ᵥ ψU)).re +
        (star ψD ⬝ᵥ fun i ↦ v * (star C.hAU + star ψU ⬝ᵥ C.fAU) * C.gDA i).re := by
    have hcomm : star v * numerAmp1 C ψU ψD =
        (star v * (C.hAU + star C.fAU ⬝ᵥ ψU)) * (C.hDA + star C.gDA ⬝ᵥ ψD) := by
      rw [numerAmp1_def]
      ring
    have hdot : star (star C.fAU ⬝ᵥ ψU) = star ψU ⬝ᵥ C.fAU := by
      simp [dotProduct, mul_comm]
    have hfn : (fun i ↦ star (star v * (C.hAU + star C.fAU ⬝ᵥ ψU)) * C.gDA i) =
        fun i ↦ v * (star C.hAU + star ψU ⬝ᵥ C.fAU) * C.gDA i := by
      funext i
      simp only [star_mul', star_add, star_star, hdot]
    rw [hcomm, re_mul_add_star_dotProduct_expand, hfn]
    congr 2
    ring
  have hquad : (star ψD ⬝ᵥ (matrixAD P C v *ᵥ ψD)).re =
      ‖v‖ ^ 2 * (γBar1 P * ‖star C.gDU ⬝ᵥ ψD‖ ^ 2 + γBar3 P * ‖star C.gDA ⬝ᵥ ψD‖ ^ 2) := by
    rw [matrixAD, rankTwo_quadForm_eq, Complex.ofReal_re]
  have hlin : (star ψD ⬝ᵥ vecBD P C v ψU).re =
      (star ψD ⬝ᵥ fun i ↦ v * (star C.hAU + star ψU ⬝ᵥ C.fAU) * C.gDA i).re -
        ‖v‖ ^ 2 * (γBar1 P * (star ψD ⬝ᵥ fun i ↦ C.gDU i * (C.g + star C.fDU ⬝ᵥ ψU)).re +
          γBar3 P * (star ψD ⬝ᵥ fun i ↦ C.gDA i * C.hDA).re) := by
    have hsplit : star ψD ⬝ᵥ vecBD P C v ψU =
        (star ψD ⬝ᵥ fun i ↦ v * (star C.hAU + star ψU ⬝ᵥ C.fAU) * C.gDA i) -
          ((‖v‖ ^ 2 : ℝ) : ℂ) *
            ((γBar1 P : ℂ) * (star ψD ⬝ᵥ fun i ↦ C.gDU i * (C.g + star C.fDU ⬝ᵥ ψU)) +
              (γBar3 P : ℂ) * (star ψD ⬝ᵥ fun i ↦ C.gDA i * C.hDA)) := by
      simp only [dotProduct, vecBD_apply, Finset.mul_sum, mul_sub, mul_add]
      rw [Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have h2re : (star ψD ⬝ᵥ (matrixAD P C v *ᵥ ψD) - 2 * (star ψD ⬝ᵥ vecBD P C v ψU)).re =
      (star ψD ⬝ᵥ (matrixAD P C v *ᵥ ψD)).re - 2 * (star ψD ⬝ᵥ vecBD P C v ψU).re := by
    simp [Complex.sub_re, Complex.mul_re]
  rw [quadTransformObj1_eq, denomPow1_def, hlamDU, hlamD, hnum, h2re, hquad, hlin]
  ring

/-- Scalar coordinate coefficient $\bar{b}_{\psi_{D, n}} = \mathbf{A}_{\psi_D}(n, n)\psi_D(n) -
\mathbf{A}_{\psi_D}(n, :)\boldsymbol{\psi}_D + \mathbf{b}_{\psi_D}(n)$ for IRS 2. -/
noncomputable def coeffBarBD {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) (v : ℂ)
    (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) (n : Fin N₂) : ℂ :=
  matrixAD P C v n n * θD n - (∑ m : Fin N₂, matrixAD P C v n m * θD m) + vecBD P C v θU n

theorem coeffBarBD_def {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) (v : ℂ)
    (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) (n : Fin N₂) :
    coeffBarBD P C v θU θD n =
      matrixAD P C v n n * θD n - (∑ m : Fin N₂, matrixAD P C v n m * θD m) +
        vecBD P C v θU n := by rfl

/-- Exact single-coordinate difference identity for `quadTransformObj1` along coordinate `n` of
$\boldsymbol{\phi}_D$. -/
theorem quadTransformObj1_updatePhiD_sub {N₁ N₂ : ℕ} (P : SystemParams)
    (C : Case1Channels N₁ N₂) (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ)
    (n : Fin N₂) (t : ℝ) :
    quadTransformObj1 P C v φU (Function.update φD n t) - quadTransformObj1 P C v φU φD =
      -2 * (star (coeffBarBD P C v (phaseVec φU) (phaseVec φD) n) *
          Complex.exp ((t : ℂ) * Complex.I)).re +
        2 * (star (coeffBarBD P C v (phaseVec φU) (phaseVec φD) n) * phaseVec φD n).re := by
  rw [quadTransformObj1_eq_quadFormD P C v φU (Function.update φD n t),
    quadTransformObj1_eq_quadFormD P C v φU φD]
  have hsub := hermitian_quadForm_update_sub (matrixAD_isHermitian P C v)
    (vecBD P C v (phaseVec φU)) (phaseVec φD) n (Complex.exp ((t : ℂ) * Complex.I))
  rw [phaseVec_update]
  have hnorm : ‖Complex.exp ((t : ℂ) * Complex.I)‖ ^ 2 - ‖phaseVec φD n‖ ^ 2 = 0 := by
    simp [Complex.norm_exp_ofReal_mul_I]
  rw [hnorm, mul_zero, zero_sub, ← coeffBarBD_def] at hsub
  rw [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub, hsub]
  ring

/-- **Step 3 closed-form coordinate update** setting $\phi_D(n) \leftarrow
\arg(\bar{b}_{\psi_{D, n}})$. -/
noncomputable def bcdUpdatePhiDCoord {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) (n : Fin N₂) : Fin N₂ → ℝ :=
  Function.update φD n (Complex.arg (coeffBarBD P C v (phaseVec φU) (phaseVec φD) n))

theorem bcdUpdatePhiDCoord_def {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) (n : Fin N₂) :
    bcdUpdatePhiDCoord P C v φU φD n =
      Function.update φD n (Complex.arg (coeffBarBD P C v (phaseVec φU) (phaseVec φD) n)) := by rfl

/-- Global optimality of `bcdUpdatePhiDCoord` over all single-coordinate angles $t \in \mathbb{R}$.
-/
theorem quadTransformObj1_bcdUpdatePhiDCoord_le {N₁ N₂ : ℕ} (P : SystemParams)
    (C : Case1Channels N₁ N₂) (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ)
    (n : Fin N₂) (t : ℝ) :
    quadTransformObj1 P C v φU (bcdUpdatePhiDCoord P C v φU φD n) ≤
      quadTransformObj1 P C v φU (Function.update φD n t) := by
  set bBar := coeffBarBD P C v (phaseVec φU) (phaseVec φD) n
  have h1 := quadTransformObj1_updatePhiD_sub P C v φU φD n (Complex.arg bBar)
  have h2 := quadTransformObj1_updatePhiD_sub P C v φU φD n t
  have hopt : (star bBar * Complex.exp ((Complex.arg bBar : ℂ) * Complex.I)).re = ‖bBar‖ := by
    rw [star_mul_exp_arg_mul_I, Complex.ofReal_re]
  have hle : (star bBar * Complex.exp ((t : ℂ) * Complex.I)).re ≤ ‖bBar‖ :=
    re_star_mul_exp_le_norm bBar t
  rw [bcdUpdatePhiDCoord_def]
  linarith

/-! #### Centralized Case 2 and Case 3 Phase-Optimization Specializations -/

/-- Reduced Case 2 passive beamforming objective, obtained from
$L_2(\boldsymbol{\psi}_{DU})$ by dropping the constant term $\bar{\gamma}_3 / \|h_{AU}\|^2$. -/
noncomputable def case2BeamformingObj {N : ℕ} (P : SystemParams) (C : Case2Channels N)
    (φDU : Fin N → ℝ) : ℝ :=
  γBar1 P * C.omegaDU (phaseVec φDU) / (‖C.hAU‖ ^ 2 * C.omegaD (phaseVec φDU)) +
    γBar2 P / C.omegaD (phaseVec φDU)

/-- Reduced Case 3 passive beamforming objective, obtained from
$L_3(\tilde{\boldsymbol{\psi}}_{DU})$ by dropping the constant term
$\bar{\gamma}_2 / \|h_{DA}\|^2$. -/
noncomputable def case3BeamformingObj {N : ℕ} (P : SystemParams) (C : Case3Channels N)
    (φDU : Fin N → ℝ) : ℝ :=
  γBar1 P * C.xiDU (phaseVec φDU) / (‖C.hDA‖ ^ 2 * C.xiU (phaseVec φDU)) +
    γBar3 P / C.xiU (phaseVec φDU)

theorem isMinOn_L2_phaseVec_iff {N : ℕ} (P : SystemParams) (C : Case2Channels N)
    (φDUStar : Fin N → ℝ) :
    IsMinOn (fun φDU ↦ L2 P C (phaseVec φDU)) univ φDUStar ↔
      IsMinOn (case2BeamformingObj P C) univ φDUStar := by
  rw [isMinOn_univ_iff, isMinOn_univ_iff]
  constructor <;> intro hmin φDU <;>
    simpa [L2_def, case2BeamformingObj] using hmin φDU

theorem isMinOn_L3_phaseVec_iff {N : ℕ} (P : SystemParams) (C : Case3Channels N)
    (φDUStar : Fin N → ℝ) :
    IsMinOn (fun φDU ↦ L3 P C (phaseVec φDU)) univ φDUStar ↔
      IsMinOn (case3BeamformingObj P C) univ φDUStar := by
  rw [isMinOn_univ_iff, isMinOn_univ_iff]
  constructor <;> intro hmin φDU <;>
    simpa [L3_def, case3BeamformingObj] using hmin φDU

/-! ### Algorithm 1 Sweep, Monotonic Descent, and KKT Stationarity -/

/-- Sequential coordinate sweep over all $N_1$ phase shifts of IRS 1 (Step 2 of Algorithm 1). -/
noncomputable def bcdSweepPhiU {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) : Fin N₁ → ℝ :=
  Fin.foldl N₁ (fun φ n ↦ bcdUpdatePhiUCoord P C v φ φD n) φU

/-- Sequential coordinate sweep over all $N_2$ phase shifts of IRS 2 (Step 3 of Algorithm 1). -/
noncomputable def bcdSweepPhiD {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) : Fin N₂ → ℝ :=
  Fin.foldl N₂ (fun φ n ↦ bcdUpdatePhiDCoord P C v φU φ n) φD

/-- One full iteration of **Algorithm 1**, sequentially executing Step 1
(`bcdUpdateV`), Step 2 (`bcdSweepPhiU`), and Step 3 (`bcdSweepPhiD`). -/
noncomputable def bcdSweep {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (state : ℂ × (Fin N₁ → ℝ) × (Fin N₂ → ℝ)) : ℂ × (Fin N₁ → ℝ) × (Fin N₂ → ℝ) :=
  let v' := bcdUpdateV P C state.2.1 state.2.2
  let φU' := bcdSweepPhiU P C v' state.2.1 state.2.2
  let φD' := bcdSweepPhiD P C v' φU' state.2.2
  (v', φU', φD')

/-- $k$-step iterate of Algorithm 1. -/
noncomputable def bcdIterate {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (k : ℕ) (state : ℂ × (Fin N₁ → ℝ) × (Fin N₂ → ℝ)) :
    ℂ × (Fin N₁ → ℝ) × (Fin N₂ → ℝ) :=
  (bcdSweep P C)^[k] state

theorem bcdSweepPhiU_def {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) :
    bcdSweepPhiU P C v φU φD =
      Fin.foldl N₁ (fun φ n ↦ bcdUpdatePhiUCoord P C v φ φD n) φU := by rfl

theorem bcdSweepPhiD_def {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) :
    bcdSweepPhiD P C v φU φD =
      Fin.foldl N₂ (fun φ n ↦ bcdUpdatePhiDCoord P C v φU φ n) φD := by rfl

theorem bcdSweep_def {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (state : ℂ × (Fin N₁ → ℝ) × (Fin N₂ → ℝ)) :
    bcdSweep P C state =
      let v' := bcdUpdateV P C state.2.1 state.2.2
      let φU' := bcdSweepPhiU P C v' state.2.1 state.2.2
      let φD' := bcdSweepPhiD P C v' φU' state.2.2
      (v', φU', φD') := by rfl

theorem bcdIterate_def {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (k : ℕ) (state : ℂ × (Fin N₁ → ℝ) × (Fin N₂ → ℝ)) :
    bcdIterate P C k state = (bcdSweep P C)^[k] state := by rfl

@[simp, grind =]
theorem bcdIterate_zero {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (state : ℂ × (Fin N₁ → ℝ) × (Fin N₂ → ℝ)) :
    bcdIterate P C 0 state = state := by rfl

private theorem foldl_noninc {α : Type*} (J : α → ℝ) :
    ∀ (m : ℕ) (step : α → Fin m → α), (∀ x i, J (step x i) ≤ J x) →
      ∀ x, J (Fin.foldl m step x) ≤ J x
  | 0, _, _, x => by simp
  | m + 1, step, hstep, x => by
      rw [Fin.foldl_succ]
      exact (foldl_noninc J m (fun y i ↦ step y i.succ) (fun y i ↦ hstep y i.succ)
        (step x 0)).trans (hstep x 0)

theorem quadTransformObj1_bcdSweepPhiU_le {N₁ N₂ : ℕ} (P : SystemParams)
    (C : Case1Channels N₁ N₂) (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) :
    quadTransformObj1 P C v (bcdSweepPhiU P C v φU φD) φD ≤
      quadTransformObj1 P C v φU φD := by
  refine foldl_noninc (fun φ ↦ quadTransformObj1 P C v φ φD) N₁ _ (fun φ n ↦ ?_) φU
  simpa only [Function.update_eq_self] using
    quadTransformObj1_bcdUpdatePhiUCoord_le P C v φ φD n (φ n)

theorem quadTransformObj1_bcdSweepPhiD_le {N₁ N₂ : ℕ} (P : SystemParams)
    (C : Case1Channels N₁ N₂) (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) :
    quadTransformObj1 P C v φU (bcdSweepPhiD P C v φU φD) ≤
      quadTransformObj1 P C v φU φD := by
  refine foldl_noninc (fun φ ↦ quadTransformObj1 P C v φU φ) N₂ _ (fun φ n ↦ ?_) φD
  simpa only [Function.update_eq_self] using
    quadTransformObj1_bcdUpdatePhiDCoord_le P C v φU φ n (φ n)

/-- **Monotonic descent of `quadTransformObj1` along Algorithm 1.** Whenever `0 < denomPow1` at
the current phases, one full sweep `bcdSweep` does not increase `quadTransformObj1`. -/
theorem bcdSweep_quadTransformObj1_le {N₁ N₂ : ℕ} {P : SystemParams} {C : Case1Channels N₁ N₂}
    {state : ℂ × (Fin N₁ → ℝ) × (Fin N₂ → ℝ)}
    (hden : 0 < denomPow1 P C (phaseVec state.2.1) (phaseVec state.2.2)) :
    quadTransformObj1 P C (bcdSweep P C state).1 (bcdSweep P C state).2.1
        (bcdSweep P C state).2.2 ≤
      quadTransformObj1 P C state.1 state.2.1 state.2.2 := by
  rw [bcdSweep_def]
  have h1 := quadTransformObj1_bcdUpdateV_le hden state.1
  have h2 := quadTransformObj1_bcdSweepPhiU_le P C
    (bcdUpdateV P C state.2.1 state.2.2) state.2.1 state.2.2
  have h3 := quadTransformObj1_bcdSweepPhiD_le P C
    (bcdUpdateV P C state.2.1 state.2.2)
    (bcdSweepPhiU P C (bcdUpdateV P C state.2.1 state.2.2) state.2.1 state.2.2) state.2.2
  exact h3.trans (h2.trans h1)

/-- Invariance of nonvanishing effective signal amplitude (`numerAmp1 ≠ 0`) across `bcdSweep`. -/
theorem bcdSweep_preserves_numerAmp1_ne_zero {N₁ N₂ : ℕ} {P : SystemParams}
    {C : Case1Channels N₁ N₂} {state : ℂ × (Fin N₁ → ℝ) × (Fin N₂ → ℝ)}
    (hnum : numerAmp1 C (phaseVec state.2.1) (phaseVec state.2.2) ≠ 0) :
    numerAmp1 C (phaseVec (bcdSweep P C state).2.1) (phaseVec (bcdSweep P C state).2.2) ≠ 0 := by
  have hden : 0 < denomPow1 P C (phaseVec state.2.1) (phaseVec state.2.2) :=
    denomPow1_pos_of_numerAmp1_ne_zero P C hnum
  have hneg : quadTransformObj1 P C (bcdUpdateV P C state.2.1 state.2.2)
      state.2.1 state.2.2 < 0 := by
    rw [quadTransformObj1_bcdUpdateV hden.ne']
    have hnum_pos : 0 < ‖numerAmp1 C (phaseVec state.2.1) (phaseVec state.2.2)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hnum)
    have hdiv_pos : 0 < ‖numerAmp1 C (phaseVec state.2.1) (phaseVec state.2.2)‖ ^ 2 /
        denomPow1 P C (phaseVec state.2.1) (phaseVec state.2.2) :=
      div_pos hnum_pos hden
    linarith
  have hle : quadTransformObj1 P C (bcdSweep P C state).1 (bcdSweep P C state).2.1
      (bcdSweep P C state).2.2 ≤
        quadTransformObj1 P C (bcdUpdateV P C state.2.1 state.2.2) state.2.1 state.2.2 := by
    rw [bcdSweep_def]
    exact (quadTransformObj1_bcdSweepPhiD_le _ _ _ _ _).trans
      (quadTransformObj1_bcdSweepPhiU_le _ _ _ _ _)
  have hlt0 : quadTransformObj1 P C (bcdSweep P C state).1 (bcdSweep P C state).2.1
      (bcdSweep P C state).2.2 < 0 := hle.trans_lt hneg
  intro hzero
  rw [quadTransformObj1_eq, hzero, mul_zero, Complex.zero_re, mul_zero, sub_zero] at hlt0
  have hnonneg : 0 ≤ ‖(bcdSweep P C state).1‖ ^ 2 *
      denomPow1 P C (phaseVec (bcdSweep P C state).2.1)
        (phaseVec (bcdSweep P C state).2.2) :=
    mul_nonneg (sq_nonneg _) (denomPow1_nonneg P C _ _)
  linarith

/-- **Monotonic descent of the true transmit power objective `L1` along Algorithm 1.** Whenever
`numerAmp1 ≠ 0` at `state` (positive UL and DL effective channel gains), `bcdSweep` preserves
positive channel gains and monotonically decreases `L1`. -/
theorem bcdSweep_L1_le {N₁ N₂ : ℕ} {P : SystemParams} {C : Case1Channels N₁ N₂}
    {state : ℂ × (Fin N₁ → ℝ) × (Fin N₂ → ℝ)}
    (hnum : numerAmp1 C (phaseVec state.2.1) (phaseVec state.2.2) ≠ 0) :
    L1 P C (phaseVec (bcdSweep P C state).2.1) (phaseVec (bcdSweep P C state).2.2) ≤
      L1 P C (phaseVec state.2.1) (phaseVec state.2.2) := by
  have hnum' : numerAmp1 C (phaseVec (bcdSweep P C state).2.1)
      (phaseVec (bcdSweep P C state).2.2) ≠ 0 :=
    bcdSweep_preserves_numerAmp1_ne_zero hnum
  rcases (numerAmp1_ne_zero_iff C _ _).mp hnum with ⟨hU, hD⟩
  rcases (numerAmp1_ne_zero_iff C _ _).mp hnum' with ⟨hU', hD'⟩
  have hden := denomPow1_pos_of_numerAmp1_ne_zero P C hnum
  have hden' := denomPow1_pos_of_numerAmp1_ne_zero P C hnum'
  have hlow := Optimization.neg_norm_sq_div_le_complexQuadraticTransform
    (fun p : (Fin N₁ → ℝ) × (Fin N₂ → ℝ) ↦ numerAmp1 C (phaseVec p.1) (phaseVec p.2))
    (fun p ↦ denomPow1 P C (phaseVec p.1) (phaseVec p.2))
    (bcdSweep P C state).1 (x := ((bcdSweep P C state).2.1, (bcdSweep P C state).2.2)) hden'
  have hdesc : quadTransformObj1 P C (bcdSweep P C state).1 (bcdSweep P C state).2.1
      (bcdSweep P C state).2.2 ≤
        -(‖numerAmp1 C (phaseVec state.2.1) (phaseVec state.2.2)‖ ^ 2 /
          denomPow1 P C (phaseVec state.2.1) (phaseVec state.2.2)) := by
    rw [← quadTransformObj1_bcdUpdateV hden.ne', bcdSweep_def]
    exact (quadTransformObj1_bcdSweepPhiD_le _ _ _ _ _).trans
      (quadTransformObj1_bcdSweepPhiU_le _ _ _ _ _)
  have hfrac_le :
      ‖numerAmp1 C (phaseVec state.2.1) (phaseVec state.2.2)‖ ^ 2 /
          denomPow1 P C (phaseVec state.2.1) (phaseVec state.2.2) ≤
        ‖numerAmp1 C (phaseVec (bcdSweep P C state).2.1)
            (phaseVec (bcdSweep P C state).2.2)‖ ^ 2 /
          denomPow1 P C (phaseVec (bcdSweep P C state).2.1)
            (phaseVec (bcdSweep P C state).2.2) := by
    rw [← quadTransformObj1_def] at hlow
    linarith
  have hL_pos : 0 < L1 P C (phaseVec state.2.1) (phaseVec state.2.2) := by
    rw [L1_eq_denomPow1_div hU hD, norm_numerAmp1_sq]
    positivity
  have hL'_pos : 0 < L1 P C (phaseVec (bcdSweep P C state).2.1)
      (phaseVec (bcdSweep P C state).2.2) := by
    rw [L1_eq_denomPow1_div hU' hD', norm_numerAmp1_sq]
    positivity
  rw [fracObj1_eq_inv_L1 hU hD, fracObj1_eq_inv_L1 hU' hD'] at hfrac_le
  exact (inv_le_inv₀ hL_pos hL'_pos).mp hfrac_le

/-- Multi-step monotonic power descent of Algorithm 1 across arbitrary iteration count $k$. -/
theorem bcdIterate_L1_le {N₁ N₂ : ℕ} {P : SystemParams} {C : Case1Channels N₁ N₂}
    {state : ℂ × (Fin N₁ → ℝ) × (Fin N₂ → ℝ)}
    (hnum : numerAmp1 C (phaseVec state.2.1) (phaseVec state.2.2) ≠ 0) (k : ℕ) :
    numerAmp1 C (phaseVec (bcdIterate P C k state).2.1)
        (phaseVec (bcdIterate P C k state).2.2) ≠ 0 ∧
      L1 P C (phaseVec (bcdIterate P C k state).2.1)
          (phaseVec (bcdIterate P C k state).2.2) ≤
        L1 P C (phaseVec state.2.1) (phaseVec state.2.2) := by
  induction k with
  | zero =>
      rw [bcdIterate_zero]
      exact ⟨hnum, le_rfl⟩
  | succ k ih =>
      have hk : bcdIterate P C (k + 1) state = bcdSweep P C (bcdIterate P C k state) := by
        rw [bcdIterate_def, bcdIterate_def]
        exact Function.iterate_succ_apply' (bcdSweep P C) k state
      rw [hk]
      exact ⟨bcdSweep_preserves_numerAmp1_ne_zero ih.1, (bcdSweep_L1_le ih.1).trans ih.2⟩

/-! #### Fixed-Point Characterization and KKT Equivalence -/

private theorem foldl_update_apply_of_ne {ι α : Type*} [DecidableEq ι] :
    ∀ (k : ℕ) (e : Fin k → ι) (g : (ι → α) → Fin k → α) (φ : ι → α) (j : ι),
      (∀ i : Fin k, e i ≠ j) →
      Fin.foldl k (fun ψ i ↦ Function.update ψ (e i) (g ψ i)) φ j = φ j
  | 0, _, _, φ, _, _ => rfl
  | k + 1, e, g, φ, j, hne => by
      rw [Fin.foldl_succ]
      rw [foldl_update_apply_of_ne k (fun i ↦ e i.succ) (fun ψ i ↦ g ψ i.succ) _ j
        (fun i ↦ hne i.succ)]
      exact Function.update_of_ne (hne 0).symm _ _

private theorem foldl_update_fixedPoint {ι α : Type*} [DecidableEq ι] :
    ∀ (k : ℕ) (e : Fin k → ι), Function.Injective e →
      ∀ (g : (ι → α) → Fin k → α) (φ : ι → α),
        Fin.foldl k (fun ψ i ↦ Function.update ψ (e i) (g ψ i)) φ = φ →
        ∀ i : Fin k, φ (e i) = g φ i
  | 0, _, _, _, _, _ => fun i ↦ i.elim0
  | k + 1, e, he, g, φ, hfp => by
      have h0 : φ (e 0) = g φ 0 := by
        have hval := congr_fun hfp (e 0)
        rw [Fin.foldl_succ, foldl_update_apply_of_ne k (fun i ↦ e i.succ)
          (fun ψ i ↦ g ψ i.succ) _ (e 0)
          (fun i h ↦ Fin.succ_ne_zero i (he h)), Function.update_self] at hval
        exact hval.symm
      have hstep0 : Function.update φ (e 0) (g φ 0) = φ := by
        rw [← h0, Function.update_eq_self]
      rw [Fin.foldl_succ, hstep0] at hfp
      have htail := foldl_update_fixedPoint k (fun i ↦ e i.succ)
        (he.comp (Fin.succ_injective k)) (fun ψ i ↦ g ψ i.succ) φ hfp
      intro i
      refine Fin.cases h0 (fun j ↦ htail j) i

/-- **First-order KKT stationarity at fixed points of Algorithm 1.** At any fixed point
`(vStar, φUStar, φDStar)` of `bcdSweep`, `vStar = bcdUpdateV P C φUStar φDStar`, every phase
angle equals `arg` of its coordinate coefficient, and the imaginary-part phase derivatives
$\Im(\overline{\bar{b}_{\psi_{U, n}}} \psi_U^*(n))$ and
$\Im(\overline{\bar{b}_{\psi_{D, n}}} \psi_D^*(n))$ vanish identically. -/
theorem bcdSweep_fixedPoint_stationarity {N₁ N₂ : ℕ} {P : SystemParams}
    {C : Case1Channels N₁ N₂} {vStar : ℂ} {φUStar : Fin N₁ → ℝ} {φDStar : Fin N₂ → ℝ}
    (hfp : bcdSweep P C (vStar, φUStar, φDStar) = (vStar, φUStar, φDStar)) :
    vStar = bcdUpdateV P C φUStar φDStar ∧
      (∀ n : Fin N₁,
        φUStar n = Complex.arg (coeffBarBU P C vStar (phaseVec φUStar) (phaseVec φDStar) n) ∧
        (star (coeffBarBU P C vStar (phaseVec φUStar) (phaseVec φDStar) n) *
          phaseVec φUStar n).im = 0) ∧
      (∀ n : Fin N₂,
        φDStar n = Complex.arg (coeffBarBD P C vStar (phaseVec φUStar) (phaseVec φDStar) n) ∧
        (star (coeffBarBD P C vStar (phaseVec φUStar) (phaseVec φDStar) n) *
          phaseVec φDStar n).im = 0) := by
  rw [bcdSweep_def] at hfp
  have hv : vStar = bcdUpdateV P C φUStar φDStar := (Prod.ext_iff.mp hfp).1.symm
  have hrest := Prod.ext_iff.mp (Prod.ext_iff.mp hfp).2
  have hUfp : bcdSweepPhiU P C vStar φUStar φDStar = φUStar := by
    simpa only [← hv] using hrest.1
  have hDfp : bcdSweepPhiD P C vStar φUStar φDStar = φDStar := by
    simpa only [← hv, hUfp] using hrest.2
  have hUcoord := foldl_update_fixedPoint N₁ id Function.injective_id
    (fun φ n ↦ Complex.arg (coeffBarBU P C vStar (phaseVec φ) (phaseVec φDStar) n)) φUStar hUfp
  have hDcoord := foldl_update_fixedPoint N₂ id Function.injective_id
    (fun φ n ↦ Complex.arg (coeffBarBD P C vStar (phaseVec φUStar) (phaseVec φ) n)) φDStar hDfp
  dsimp only [id] at hUcoord hDcoord
  refine ⟨hv, fun n ↦ ⟨hUcoord n, ?_⟩, fun n ↦ ⟨hDcoord n, ?_⟩⟩
  · rw [phaseVec_apply, hUcoord n, star_mul_exp_arg_mul_I, Complex.ofReal_im]
  · rw [phaseVec_apply, hDcoord n, star_mul_exp_arg_mul_I, Complex.ofReal_im]

private theorem hasDerivAt_re_star_mul_exp (w : ℂ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (star w * Complex.exp ((t : ℂ) * Complex.I)).re)
      (-(star w * Complex.exp ((t₀ : ℂ) * Complex.I)).im) t₀ := by
  have hfn : (fun t : ℝ ↦ (star w * Complex.exp ((t : ℂ) * Complex.I)).re) =
      fun t : ℝ ↦ w.re * Real.cos t + w.im * Real.sin t := by
    ext t
    rw [Complex.exp_mul_I]
    simp [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.cos_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  have hval : w.re * (-Real.sin t₀) + w.im * Real.cos t₀ =
      -(star w * Complex.exp ((t₀ : ℂ) * Complex.I)).im := by
    rw [Complex.exp_mul_I]
    simp [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.cos_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    ring
  rw [hfn, ← hval]
  exact ((Real.hasDerivAt_cos t₀).const_mul w.re).add ((Real.hasDerivAt_sin t₀).const_mul w.im)

/-- Exact coordinate derivative of `quadTransformObj1` with respect to $\phi_U(n)$. -/
theorem hasDerivAt_quadTransformObj1_coordU {N₁ N₂ : ℕ} (P : SystemParams)
    (C : Case1Channels N₁ N₂) (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) (n : Fin N₁) :
    HasDerivAt (fun t ↦ quadTransformObj1 P C v (Function.update φU n t) φD)
      (2 * (star (coeffBarBU P C v (phaseVec φU) (phaseVec φD) n) * phaseVec φU n).im)
      (φU n) := by
  set bBar := coeffBarBU P C v (phaseVec φU) (phaseVec φD) n
  have hfn : (fun t : ℝ ↦ quadTransformObj1 P C v (Function.update φU n t) φD) =
      fun t : ℝ ↦ (-2 : ℝ) * (star bBar * Complex.exp ((t : ℂ) * Complex.I)).re +
        (quadTransformObj1 P C v φU φD + 2 * (star bBar * phaseVec φU n).re) := by
    ext t
    have hsub := quadTransformObj1_updatePhiU_sub P C v φU φD n t
    linarith
  rw [hfn]
  have hd := ((hasDerivAt_re_star_mul_exp bBar (φU n)).const_mul (-2 : ℝ)).add_const
    (quadTransformObj1 P C v φU φD + 2 * (star bBar * phaseVec φU n).re)
  convert hd using 1
  simp only [phaseVec_apply]
  ring

/-- Exact coordinate derivative of `quadTransformObj1` with respect to $\phi_D(n)$. -/
theorem hasDerivAt_quadTransformObj1_coordD {N₁ N₂ : ℕ} (P : SystemParams)
    (C : Case1Channels N₁ N₂) (v : ℂ) (φU : Fin N₁ → ℝ) (φD : Fin N₂ → ℝ) (n : Fin N₂) :
    HasDerivAt (fun t ↦ quadTransformObj1 P C v φU (Function.update φD n t))
      (2 * (star (coeffBarBD P C v (phaseVec φU) (phaseVec φD) n) * phaseVec φD n).im)
      (φD n) := by
  set bBar := coeffBarBD P C v (phaseVec φU) (phaseVec φD) n
  have hfn : (fun t : ℝ ↦ quadTransformObj1 P C v φU (Function.update φD n t)) =
      fun t : ℝ ↦ (-2 : ℝ) * (star bBar * Complex.exp ((t : ℂ) * Complex.I)).re +
        (quadTransformObj1 P C v φU φD + 2 * (star bBar * phaseVec φD n).re) := by
    ext t
    have hsub := quadTransformObj1_updatePhiD_sub P C v φU φD n t
    linarith
  rw [hfn]
  have hd := ((hasDerivAt_re_star_mul_exp bBar (φD n)).const_mul (-2 : ℝ)).add_const
    (quadTransformObj1 P C v φU φD + 2 * (star bBar * phaseVec φD n).re)
  convert hd using 1
  simp only [phaseVec_apply]
  ring

theorem hasDerivAt_star_dotProduct_update {m : ℕ} (w : Fin m → ℂ) (φ : Fin m → ℝ)
    (n : Fin m) :
    HasDerivAt (fun t : ℝ ↦ star w ⬝ᵥ phaseVec (Function.update φ n t))
      (star (w n) * (Complex.exp ((φ n : ℂ) * Complex.I) * Complex.I)) (φ n) := by
  have hfn : (fun t : ℝ ↦ star w ⬝ᵥ phaseVec (Function.update φ n t)) =
      fun t : ℝ ↦ star (w n) * Complex.exp ((t : ℂ) * Complex.I) +
        (star w ⬝ᵥ phaseVec φ - star (w n) * phaseVec φ n) := by
    ext t
    rw [phaseVec_update, update_eq_add_single_sub, dotProduct_add, dotProduct_single]
    simp only [Pi.star_apply]
    ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
      (Complex.exp ((φ n : ℂ) * Complex.I) * Complex.I) (φ n) := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I (φ n) := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (φ n)
        (hasDerivAt_id (φ n))).mul_const Complex.I
    exact (Complex.hasDerivAt_exp ((φ n : ℂ) * Complex.I)).comp (φ n) hlin
  rw [hfn]
  exact (hexp.const_mul (star (w n))).add_const _

private theorem hasDerivAt_norm_sq_zero_of_eq_zero {h : ℝ → ℂ} {h' : ℂ} {t₀ : ℝ}
    (hh : HasDerivAt h h' t₀) (h0 : h t₀ = 0) :
    HasDerivAt (fun t ↦ ‖h t‖ ^ 2) 0 t₀ := by
  have hre : HasDerivAt (fun t ↦ (h t).re) h'.re t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hh
  have him : HasDerivAt (fun t ↦ (h t).im) h'.im t₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hh
  have hfn : (fun t ↦ ‖h t‖ ^ 2) = fun t ↦ (h t).re * (h t).re + (h t).im * (h t).im := by
    ext t
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [hfn]
  have hd := (hre.mul hre).add (him.mul him)
  convert hd using 1
  simp [h0]

theorem hasDerivAt_qt_kkt_transfer {f : ℝ → ℂ} {g L : ℝ → ℝ} {f' : ℂ} {g' d t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀)
    (hqt : HasDerivAt (fun t ↦ Optimization.complexQuadraticTransform f g
      (f t₀ / (g t₀ : ℂ)) t) d t₀)
    (hf0 : f t₀ ≠ 0) (hg0 : 0 < g t₀)
    (hL : ∀ t, f t ≠ 0 → 0 < g t → L t = (‖f t‖ ^ 2 / g t)⁻¹) :
    HasDerivAt (fun t ↦ ‖f t‖ ^ 2 / g t) (-d) t₀ ∧
      HasDerivAt L (d / (‖f t₀‖ ^ 2 / g t₀) ^ 2) t₀ := by
  set vStar : ℂ := f t₀ / (g t₀ : ℂ)
  set resid : ℝ → ℂ := fun t ↦ (g t : ℂ) * vStar - f t
  have hresid0 : resid t₀ = 0 := by
    simp only [resid, vStar]
    have hgnz : (g t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg0.ne'
    field_simp [hgnz]
    ring
  have hgc : HasDerivAt (fun t ↦ (g t : ℂ)) (g' : ℂ) t₀ :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t₀ hg
  have hresid_d : HasDerivAt resid ((g' : ℂ) * vStar - f') t₀ :=
    (hgc.mul_const vStar).sub hf
  have hsq_d : HasDerivAt (fun t ↦ ‖resid t‖ ^ 2) 0 t₀ :=
    hasDerivAt_norm_sq_zero_of_eq_zero hresid_d hresid0
  have hdiv_d : HasDerivAt (fun t ↦ ‖resid t‖ ^ 2 / g t) 0 t₀ := by
    have hd := hsq_d.div hg hg0.ne'
    convert hd using 1
    simp [hresid0]
  have hev_g : ∀ᶠ t in nhds t₀, 0 < g t :=
    hg.continuousAt.tendsto.eventually (lt_mem_nhds hg0)
  have hev_f : ∀ᶠ t in nhds t₀, f t ≠ 0 :=
    hf.continuousAt.tendsto.eventually_ne hf0
  have hev_eq : (fun t ↦ ‖resid t‖ ^ 2 / g t -
      Optimization.complexQuadraticTransform f g vStar t) =ᶠ[nhds t₀]
      fun t ↦ ‖f t‖ ^ 2 / g t := by
    filter_upwards [hev_g] with t hgt
    rw [Optimization.complexQuadraticTransform_eq_sub_sq f g vStar hgt.ne']
    have hrew : ‖resid t‖ ^ 2 / g t = g t * ‖vStar - f t / (g t : ℂ)‖ ^ 2 := by
      have hgt_ne : (g t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt.ne'
      have hmul : resid t = (g t : ℂ) * (vStar - f t / (g t : ℂ)) := by
        simp only [resid]
        field_simp [hgt_ne]
      rw [hmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hgt.le, mul_pow]
      field_simp [hgt.ne']
    linarith
  have hfrac_d : HasDerivAt (fun t ↦ ‖f t‖ ^ 2 / g t) (-d) t₀ := by
    have hsub := hdiv_d.sub hqt
    rw [zero_sub] at hsub
    exact hsub.congr_of_eventuallyEq hev_eq.symm
  have hfrac0_ne : ‖f t₀‖ ^ 2 / g t₀ ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hf0)) hg0.ne'
  have hinv_d : HasDerivAt (fun t ↦ (1 : ℝ) / (‖f t‖ ^ 2 / g t))
      (d / (‖f t₀‖ ^ 2 / g t₀) ^ 2) t₀ := by
    have hd := (hasDerivAt_const t₀ (1 : ℝ)).div hfrac_d hfrac0_ne
    convert hd using 1
    ring
  have hev_L : L =ᶠ[nhds t₀] fun t ↦ (1 : ℝ) / (‖f t‖ ^ 2 / g t) := by
    filter_upwards [hev_f, hev_g] with t hft hgt
    rw [hL t hft hgt, one_div]
  exact ⟨hfrac_d, hinv_d.congr_of_eventuallyEq hev_L⟩

private theorem bcd_slice_kkt {f : ℝ → ℂ} {g L : ℝ → ℝ} {vStar : ℂ} {t₀ : ℝ}
    (hf : DifferentiableAt ℝ f t₀)
    (hqt1 : DifferentiableAt ℝ (fun t ↦ 1 * g t - 2 * (1 * f t).re) t₀)
    (hqt0 : HasDerivAt (fun t ↦ ‖vStar‖ ^ 2 * g t - 2 * (star vStar * f t).re) 0 t₀)
    (hv : vStar = f t₀ / (g t₀ : ℂ)) (hf0 : f t₀ ≠ 0) (hg0 : 0 < g t₀)
    (hL : ∀ t, f t ≠ 0 → 0 < g t → L t = (‖f t‖ ^ 2 / g t)⁻¹) :
    HasDerivAt (fun t ↦ ‖f t‖ ^ 2 / g t) 0 t₀ ∧ HasDerivAt L 0 t₀ := by
  have hg : DifferentiableAt ℝ g t₀ := by
    have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hf.hasDerivAt).differentiableAt
    have heq : g = fun t ↦ (1 * g t - 2 * (1 * f t).re) + 2 * (f t).re := by
      ext t; simp
    rw [heq]
    exact hqt1.add (hre.const_mul 2)
  have hqt0' : HasDerivAt (fun t ↦ Optimization.complexQuadraticTransform f g
      (f t₀ / (g t₀ : ℂ)) t) 0 t₀ := by
    simpa only [Optimization.complexQuadraticTransform_def, ← hv] using hqt0
  have htr := hasDerivAt_qt_kkt_transfer hf.hasDerivAt hg.hasDerivAt hqt0' hf0 hg0 hL
  exact ⟨by simpa using htr.1, by simpa using htr.2⟩

/-- **KKT stationarity transfer from Algorithm 1 fixed points to the fractional and reduced power
problems.** At any fixed point
`(vStar, φUStar, φDStar)` of `bcdSweep` with nonvanishing `numerAmp1`, every coordinate partial
derivative of `quadTransformObj1`, of `‖numerAmp1‖ ^ 2 / denomPow1`, and of `L1` vanishes at
`(φUStar, φDStar)`. -/
theorem bcdSweep_fixedPoint_kkt_L1 {N₁ N₂ : ℕ} {P : SystemParams} {C : Case1Channels N₁ N₂}
    {vStar : ℂ} {φUStar : Fin N₁ → ℝ} {φDStar : Fin N₂ → ℝ}
    (hfp : bcdSweep P C (vStar, φUStar, φDStar) = (vStar, φUStar, φDStar))
    (hnum : numerAmp1 C (phaseVec φUStar) (phaseVec φDStar) ≠ 0) :
    (∀ n : Fin N₁,
      HasDerivAt (fun t ↦ quadTransformObj1 P C vStar (Function.update φUStar n t) φDStar)
        0 (φUStar n) ∧
      HasDerivAt (fun t ↦
          ‖numerAmp1 C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar)‖ ^ 2 /
            denomPow1 P C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar))
        0 (φUStar n) ∧
      HasDerivAt (fun t ↦ L1 P C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar))
        0 (φUStar n)) ∧
    (∀ n : Fin N₂,
      HasDerivAt (fun t ↦ quadTransformObj1 P C vStar φUStar (Function.update φDStar n t))
        0 (φDStar n) ∧
      HasDerivAt (fun t ↦
          ‖numerAmp1 C (phaseVec φUStar) (phaseVec (Function.update φDStar n t))‖ ^ 2 /
            denomPow1 P C (phaseVec φUStar) (phaseVec (Function.update φDStar n t)))
        0 (φDStar n) ∧
      HasDerivAt (fun t ↦ L1 P C (phaseVec φUStar) (phaseVec (Function.update φDStar n t)))
        0 (φDStar n)) := by
  rcases bcdSweep_fixedPoint_stationarity hfp with ⟨hv, hUstat, hDstat⟩
  have hden0 : 0 < denomPow1 P C (phaseVec φUStar) (phaseVec φDStar) :=
    denomPow1_pos_of_numerAmp1_ne_zero P C hnum
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · have hqt0 : HasDerivAt
        (fun t ↦ quadTransformObj1 P C vStar (Function.update φUStar n t) φDStar) 0 (φUStar n) := by
      simpa only [(hUstat n).2, mul_zero] using
        hasDerivAt_quadTransformObj1_coordU P C vStar φUStar φDStar n
    have hfU : DifferentiableAt ℝ
        (fun t ↦ numerAmp1 C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar))
        (φUStar n) := by
      have hfn : (fun t ↦ numerAmp1 C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar)) =
          fun t ↦ (C.hDA + star C.gDA ⬝ᵥ phaseVec φDStar) *
            (C.hAU + star C.fAU ⬝ᵥ phaseVec (Function.update φUStar n t)) := by
        ext t; rw [numerAmp1_def]
      rw [hfn]
      exact (((hasDerivAt_star_dotProduct_update C.fAU φUStar n).const_add C.hAU).const_mul
        _).differentiableAt
    have h1U : DifferentiableAt ℝ
        (fun t ↦ 1 * denomPow1 P C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar) -
          2 * (1 * numerAmp1 C (phaseVec (Function.update φUStar n t)) (phaseVec φDStar)).re)
        (φUStar n) := by
      simpa [quadTransformObj1_eq] using
        (hasDerivAt_quadTransformObj1_coordU P C 1 φUStar φDStar n).differentiableAt
    have htr := bcd_slice_kkt hfU h1U (by simpa only [quadTransformObj1_eq] using hqt0)
      (by simpa only [Function.update_eq_self, ← bcdUpdateV_def] using hv)
      (by simpa only [Function.update_eq_self] using hnum)
      (by simpa only [Function.update_eq_self] using hden0)
      (fun t hft _ ↦ by
        rcases (numerAmp1_ne_zero_iff C _ _).mp hft with ⟨hUt, hDt⟩
        rw [fracObj1_eq_inv_L1 (P := P) hUt hDt, inv_inv])
    exact ⟨hqt0, htr.1, htr.2⟩
  · have hqt0 : HasDerivAt
        (fun t ↦ quadTransformObj1 P C vStar φUStar (Function.update φDStar n t)) 0 (φDStar n) := by
      simpa only [(hDstat n).2, mul_zero] using
        hasDerivAt_quadTransformObj1_coordD P C vStar φUStar φDStar n
    have hfD : DifferentiableAt ℝ
        (fun t ↦ numerAmp1 C (phaseVec φUStar) (phaseVec (Function.update φDStar n t)))
        (φDStar n) := by
      have hfn : (fun t ↦ numerAmp1 C (phaseVec φUStar) (phaseVec (Function.update φDStar n t))) =
          fun t ↦ (C.hDA + star C.gDA ⬝ᵥ phaseVec (Function.update φDStar n t)) *
            (C.hAU + star C.fAU ⬝ᵥ phaseVec φUStar) := by
        ext t; rw [numerAmp1_def]
      rw [hfn]
      exact (((hasDerivAt_star_dotProduct_update C.gDA φDStar n).const_add C.hDA).mul_const
        _).differentiableAt
    have h1D : DifferentiableAt ℝ
        (fun t ↦ 1 * denomPow1 P C (phaseVec φUStar) (phaseVec (Function.update φDStar n t)) -
          2 * (1 * numerAmp1 C (phaseVec φUStar) (phaseVec (Function.update φDStar n t))).re)
        (φDStar n) := by
      simpa [quadTransformObj1_eq] using
        (hasDerivAt_quadTransformObj1_coordD P C 1 φUStar φDStar n).differentiableAt
    have htr := bcd_slice_kkt hfD h1D (by simpa only [quadTransformObj1_eq] using hqt0)
      (by simpa only [Function.update_eq_self, ← bcdUpdateV_def] using hv)
      (by simpa only [Function.update_eq_self] using hnum)
      (by simpa only [Function.update_eq_self] using hden0)
      (fun t hft _ ↦ by
        rcases (numerAmp1_ne_zero_iff C _ _).mp hft with ⟨hUt, hDt⟩
        rw [fracObj1_eq_inv_L1 (P := P) hUt hDt, inv_inv])
    exact ⟨hqt0, htr.1, htr.2⟩

end Papers.arxiv_2012_07218
