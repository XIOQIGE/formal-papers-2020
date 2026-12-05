module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Longfei Gao, Omar Ghattas, and David Keyes, "Nonuniform 3D finite difference elastic wave
simulation on staggered grids", arXiv:2012.13863 (v1), https://arxiv.org/abs/2012.13863v1.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2012_13863.InterfaceCoupling

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2.5 Columnwise Implementation, 10-Term Cancellation, Two-Layer Stability, and Errata

Formalization of the remaining analytical results and boundary-superscript errata in Section 2.5
of Longfei Gao, Omar Ghattas, and David Keyes,
*"Nonuniform 3D finite difference elastic wave simulation on staggered grids"*,
`arXiv:2012.13863v1`, proved under standard Lean axioms.

## Main declarations

* **Practical five-step columnwise implementation (`main.tex` lines 1366–1381)**:
  `step1ColumnDiffVz`, `step2ProjectMinusVz`, `step3ProjectPlusVz`, `step4InterpolateVz`,
  `step5ColumnPenaltyVz`, `step2ProjectMinusVz_eq_trace3D3`, `step3ProjectPlusVz_eq_trace3D3`,
  `step1ColumnDiffVz_eq_diff3DVzZ`, `interfaceMinusVz_eq_fiveStep`, and `fiveStep_order_comm`.
* **Ten-term $\Sigma_{zz}$–$V_z$ interface cancellation
  (`\eqref{3D_energy_conserving_illustration_Szz_Vz}`)**:
  `szzVzTermA` through `szzVzTermJ`, `szzVz_uline_cancel`, `szzVz_uwave_cancel`,
  `szzVz_dashuline_cancel`, `szzVz_dotuline_cancel`, and `szzVz_tenTerm_sum_eq_zero`.
* **Two-layer nonconforming 3D semi-discrete elastic wave energy conservation**:
  `twoLayerPlusZDeriv`, `twoLayerMinusZDeriv`, `twoLayerEnergy3D`,
  `hasDerivAt_twoLayerEnergy3D_freeSurface`, `hasDerivAt_twoLayerEnergy3D_freeSurface_periodicXY`,
  and `twoLayerEnergy3D_eq_of_freeSurface_periodicXY`.
* **Counterexamples to printed minus-side `L` superscripts**:
  `printedUnpenalizedMinusFluxL`, `printedUwaveSumL`,
  `erratum_sec25_unpenalized_minus_flux_L_ne`, and `erratum_sec25_uwave_L_ne_zero`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.13863v1`), Section 2.5:

* Practical 5-step columnwise implementation for
  `\eqref{3D_modified_spatial_derivative_approximations_minus_Vz}` (lines 1366–1381):
  `step1ColumnDiffVz` through `step5ColumnPenaltyVz`, `interfaceMinusVz_eq_fiveStep`, and
  `fiveStep_order_comm`.
* Ten-term energy-cancellation illustration `\eqref{3D_energy_conserving_illustration_Szz_Vz}`
  (equations `\eqref{3D_energy_conserving_illustration_Szz_Vz_a}` through
  `\eqref{3D_energy_conserving_illustration_Szz_Vz_j}`, lines 1247–1357): `szzVzTermA` through
  `szzVzTermJ` and the four underline-style cancellation identities (`szzVz_uline_cancel`,
  `szzVz_uwave_cancel`, `szzVz_dashuline_cancel`, `szzVz_dotuline_cancel`,
  `szzVz_tenTerm_sum_eq_zero`).
* Coupled two-layer 3D semi-discrete energy balance across a horizontal nonconforming interface
  with outer free-surface SATs and horizontal periodic boundary conditions:
  `hasDerivAt_twoLayerEnergy3D_freeSurface`, `hasDerivAt_twoLayerEnergy3D_freeSurface_periodicXY`,
  and `twoLayerEnergy3D_eq_of_freeSurface_periodicXY`.

## Formalization Notes

* **Typographical `L`-superscripts on minus-side boundary vectors (`main.tex` lines 1215, 1222,
  1229 and lines 1265, 1308, 1310, 1326, 1328)**:
  Because the minus (`-`) layer occupies $z \in [z^-_L, z^-_R]$ with the interface at $z = z^-_R$,
  all minus-side interface traces use the right-endpoint vectors $\mathcal E^R_{z^-}$ and
  $\mathcal P^R_{z^-}$ (as in `\eqref{3D_modified_spatial_derivative_approximations_minus}`).
  In `\eqref{3D_discrete_energy_time_derivative_interface}` (`main.tex` lines 1215, 1222, 1229) and
  `\eqref{3D_energy_conserving_illustration_Szz_Vz}` (`main.tex` lines 1265, 1308, 1310, 1326,
  1328), several minus-side vectors are printed with left-endpoint `L` superscripts
  ($\mathcal E^L_{z^-}$, $\mathcal P^L_{z^-}$). We construct an explicit wave field on the
  genuine 3D staggered operator bundle `periodicGaoGrid3D 5 5 8 1 1 1` refuting both the
  printed unpenalized minus-side flux formula (`erratum_sec25_unpenalized_minus_flux_L_ne`) and
  the printed wavy-underlined three-term sum (`erratum_sec25_uwave_L_ne_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2012_13863

open scoped Matrix
open NumericalAnalysis.SummationByParts

/-! ### 1. Five-Step Practical Columnwise Implementation Equivalence -/

section FiveStepColumnwise
variable {nxP mxP nyP myP nzP mzP nxM mxM nyM myM nzM mzM : ℕ}

/-- Step 1 of the practical columnwise procedure (`main.tex` line 1369): apply the 1D vertical
difference operator `D^M_{z^-}` along each `z`-column of `V^-_z`. -/
def step1ColumnDiffVz (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    Fin nxM × Fin nyM × Fin nzM → ℝ :=
  fun p ↦ (GMinus.oz.DM *ᵥ fun j ↦ UMinus.vz (p.1, p.2.1, j)) p.2.2
theorem step1ColumnDiffVz_def (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    step1ColumnDiffVz GMinus UMinus =
      fun p ↦ (GMinus.oz.DM *ᵥ fun j ↦ UMinus.vz (p.1, p.2.1, j)) p.2.2 := rfl

/-- Step 2 of the practical columnwise procedure (`main.tex` line 1371): project `V^-_z` to the
interface `z = z^-_R` by applying the 1D extrapolation vector `P^R_{z^-}` along each `z`-column. -/
def step2ProjectMinusVz (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    Fin nxM × Fin nyM → ℝ :=
  fun q ↦ GMinus.oz.pR ⬝ᵥ fun j ↦ UMinus.vz (q.1, q.2, j)
theorem step2ProjectMinusVz_def (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    step2ProjectMinusVz GMinus UMinus =
      fun q ↦ GMinus.oz.pR ⬝ᵥ fun j ↦ UMinus.vz (q.1, q.2, j) := rfl

/-- Step 3 of the practical columnwise procedure (`main.tex` line 1373): project `V^+_z` to the
interface `z = z^+_L` by applying the 1D extrapolation vector `P^L_{z^+}` along each `z`-column. -/
def step3ProjectPlusVz (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP) :
    Fin nxP × Fin nyP → ℝ :=
  fun q ↦ GPlus.oz.pL ⬝ᵥ fun j ↦ UPlus.vz (q.1, q.2, j)
theorem step3ProjectPlusVz_def (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP) :
    step3ProjectPlusVz GPlus UPlus =
      fun q ↦ GPlus.oz.pL ⬝ᵥ fun j ↦ UPlus.vz (q.1, q.2, j) := rfl

/-- Step 4 of the practical columnwise procedure (`main.tex` line 1375): interpolate the
plus-side projected values from Step 3 onto the minus-side interface lattice via `T^{V^+_z}`. -/
def step4InterpolateVz (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP) :
    Fin nxM × Fin nyM → ℝ :=
  B.tzzPlus *ᵥ step3ProjectPlusVz GPlus UPlus
theorem step4InterpolateVz_def (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP) :
    step4InterpolateVz GPlus B UPlus = B.tzzPlus *ᵥ step3ProjectPlusVz GPlus UPlus := rfl

/-- Step 5 of the practical columnwise procedure (`main.tex` line 1377): penalize the jump
between Steps 2 and 4 along each minus-side `z`-column using `-(1/2) (A^N_{z^-})^{-1} E^R_{z^-}`. -/
noncomputable def step5ColumnPenaltyVz (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    Fin nxM × Fin nyM × Fin nzM → ℝ :=
  fun p ↦ -(1 / 2 : ℝ) * (((Matrix.diagonal GMinus.oz.aN)⁻¹ *ᵥ GMinus.oz.eR) p.2.2) *
    (step2ProjectMinusVz GMinus UMinus (p.1, p.2.1) -
      step4InterpolateVz GPlus B UPlus (p.1, p.2.1))
theorem step5ColumnPenaltyVz_def (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    step5ColumnPenaltyVz GPlus GMinus B UPlus UMinus =
      fun p ↦ -(1 / 2 : ℝ) * (((Matrix.diagonal GMinus.oz.aN)⁻¹ *ᵥ GMinus.oz.eR) p.2.2) *
        (step2ProjectMinusVz GMinus UMinus (p.1, p.2.1) -
          step4InterpolateVz GPlus B UPlus (p.1, p.2.1)) := rfl

/-- Step 2 coincides with the 3D `z`-face trace `trace3D3 GMinus.oz.pR UMinus.vz`. -/
theorem step2ProjectMinusVz_eq_trace3D3
    (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    step2ProjectMinusVz GMinus UMinus = trace3D3 GMinus.oz.pR UMinus.vz := by
  rw [step2ProjectMinusVz_def, trace3D3_def]

/-- Step 3 coincides with the 3D `z`-face trace `trace3D3 GPlus.oz.pL UPlus.vz`. -/
theorem step3ProjectPlusVz_eq_trace3D3
    (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP) :
    step3ProjectPlusVz GPlus UPlus = trace3D3 GPlus.oz.pL UPlus.vz := by
  rw [step3ProjectPlusVz_def, trace3D3_def]

/-- Step 1 coincides with the 3D tensor-product derivative `diff3DVzZ GMinus *ᵥ UMinus.vz`. -/
theorem step1ColumnDiffVz_eq_diff3DVzZ
    (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    step1ColumnDiffVz GMinus UMinus = diff3DVzZ GMinus *ᵥ UMinus.vz := by
  ext p; rw [step1ColumnDiffVz_def, diff3DVzZ_def, kronecker3_one_one_mulVec]

/-- Exact equivalence between the 3D Kronecker formula
`\eqref{3D_modified_spatial_derivative_approximations_minus_Vz}` and the sum of Steps 1 and 5
of the columnwise procedure (`main.tex` lines 1366–1381). -/
theorem interfaceMinusVz_eq_fiveStep
    (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    (standardZDerivApprox GMinus UMinus +
      interfaceMinusZPenalty GPlus GMinus B UPlus UMinus).dzVz =
      step1ColumnDiffVz GMinus UMinus +
        step5ColumnPenaltyVz GPlus GMinus B UPlus UMinus := by
  change diff3DVzZ GMinus *ᵥ UMinus.vz +
      -(1 / 2 : ℝ) • (kronecker3 (1 : Matrix (Fin nxM) (Fin nxM) ℝ)
        (1 : Matrix (Fin nyM) (Fin nyM) ℝ)
        (Matrix.replicateCol Unit ((Matrix.diagonal GMinus.oz.aN)⁻¹ *ᵥ GMinus.oz.eR)) *ᵥ
          fun q : Fin nxM × Fin nyM × Unit ↦
            (trace3D3 GMinus.oz.pR UMinus.vz - B.tzzPlus *ᵥ trace3D3 GPlus.oz.pL UPlus.vz)
              (q.1, q.2.1)) = _
  rw [← step1ColumnDiffVz_eq_diff3DVzZ GMinus UMinus]
  congr 1; ext p
  rw [Pi.smul_apply, smul_eq_mul, kronecker3_one_one_mulVec, step5ColumnPenaltyVz_def,
    step2ProjectMinusVz_eq_trace3D3, step4InterpolateVz_def, step3ProjectPlusVz_eq_trace3D3]
  have hrep : (Matrix.replicateCol Unit ((Matrix.diagonal GMinus.oz.aN)⁻¹ *ᵥ GMinus.oz.eR) *ᵥ
      fun _ : Unit ↦ (trace3D3 GMinus.oz.pR UMinus.vz -
        B.tzzPlus *ᵥ trace3D3 GPlus.oz.pL UPlus.vz) (p.1, p.2.1)) p.2.2 =
      ((Matrix.diagonal GMinus.oz.aN)⁻¹ *ᵥ GMinus.oz.eR) p.2.2 *
        (trace3D3 GMinus.oz.pR UMinus.vz -
          B.tzzPlus *ᵥ trace3D3 GPlus.oz.pL UPlus.vz) (p.1, p.2.1) := by
    simp [Matrix.mulVec, dotProduct, Matrix.replicateCol]
  dsimp only; rw [hrep, Pi.sub_apply, mul_assoc]

/-- Parallel-execution commutativity (`main.tex` line 1380): Step 1 and Steps 2–5 commute and
may be scheduled in either order. -/
theorem fiveStep_order_comm
    (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    step1ColumnDiffVz GMinus UMinus +
        step5ColumnPenaltyVz GPlus GMinus B UPlus UMinus =
      step5ColumnPenaltyVz GPlus GMinus B UPlus UMinus +
        step1ColumnDiffVz GMinus UMinus :=
  add_comm _ _

end FiveStepColumnwise

/-! ### 2. Ten-Term $\Sigma_{zz}$–$V_z$ Interface Cancellation Illustration -/

section TenTermIllustration
variable {nxP mxP nyP myP nzP mzP nxM mxM nyM myM nzM mzM : ℕ}

/-- Term `(a)` of `\eqref{3D_energy_conserving_illustration_Szz_Vz}` (solid underline). -/
def szzVzTermA (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP) : ℝ :=
  -wInner (faceWeight2D GPlus.ox.aN GPlus.oy.aN)
    (trace3D3 GPlus.oz.eL UPlus.szz) (trace3D3 GPlus.oz.pL UPlus.vz)
theorem szzVzTermA_def (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP) :
    szzVzTermA GPlus UPlus = -wInner (faceWeight2D GPlus.ox.aN GPlus.oy.aN)
      (trace3D3 GPlus.oz.eL UPlus.szz) (trace3D3 GPlus.oz.pL UPlus.vz) := rfl

/-- Term `(b)` of `\eqref{3D_energy_conserving_illustration_Szz_Vz}` with right-endpoint
minus-side extrapolation `pR` (wavy underline). -/
def szzVzTermB (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) : ℝ :=
  wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
    (trace3D3 GMinus.oz.eR UMinus.szz) (trace3D3 GMinus.oz.pR UMinus.vz)
theorem szzVzTermB_def (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    szzVzTermB GMinus UMinus = wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
      (trace3D3 GMinus.oz.eR UMinus.szz) (trace3D3 GMinus.oz.pR UMinus.vz) := rfl

/-- Term `(c)` of `\eqref{3D_energy_conserving_illustration_Szz_Vz}` (solid underline). -/
noncomputable def szzVzTermC (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP) : ℝ :=
  (1 / 2 : ℝ) * wInner (faceWeight2D GPlus.ox.aN GPlus.oy.aN)
    (trace3D3 GPlus.oz.pL UPlus.vz) (trace3D3 GPlus.oz.eL UPlus.szz)
theorem szzVzTermC_def (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP) :
    szzVzTermC GPlus UPlus = (1 / 2 : ℝ) * wInner (faceWeight2D GPlus.ox.aN GPlus.oy.aN)
      (trace3D3 GPlus.oz.pL UPlus.vz) (trace3D3 GPlus.oz.eL UPlus.szz) := rfl

/-- Term `(d)` of `\eqref{3D_energy_conserving_illustration_Szz_Vz}` with right-endpoint
minus-side trace `eR` (dashed underline). -/
noncomputable def szzVzTermD (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) : ℝ :=
  -(1 / 2 : ℝ) * wInner (faceWeight2D GPlus.ox.aN GPlus.oy.aN)
    (trace3D3 GPlus.oz.pL UPlus.vz) (B.tzzMinus *ᵥ trace3D3 GMinus.oz.eR UMinus.szz)
theorem szzVzTermD_def (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    szzVzTermD GPlus GMinus B UPlus UMinus =
      -(1 / 2 : ℝ) * wInner (faceWeight2D GPlus.ox.aN GPlus.oy.aN)
        (trace3D3 GPlus.oz.pL UPlus.vz) (B.tzzMinus *ᵥ trace3D3 GMinus.oz.eR UMinus.szz) := rfl

/-- Term `(e)` of `\eqref{3D_energy_conserving_illustration_Szz_Vz}` (solid underline). -/
noncomputable def szzVzTermE (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP) : ℝ :=
  (1 / 2 : ℝ) * wInner (faceWeight2D GPlus.ox.aN GPlus.oy.aN)
    (trace3D3 GPlus.oz.eL UPlus.szz) (trace3D3 GPlus.oz.pL UPlus.vz)
theorem szzVzTermE_def (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP) :
    szzVzTermE GPlus UPlus = (1 / 2 : ℝ) * wInner (faceWeight2D GPlus.ox.aN GPlus.oy.aN)
      (trace3D3 GPlus.oz.eL UPlus.szz) (trace3D3 GPlus.oz.pL UPlus.vz) := rfl

/-- Term `(f)` of `\eqref{3D_energy_conserving_illustration_Szz_Vz}` with right-endpoint
minus-side extrapolation `pR` (dotted underline). -/
noncomputable def szzVzTermF (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) : ℝ :=
  -(1 / 2 : ℝ) * wInner (faceWeight2D GPlus.ox.aN GPlus.oy.aN)
    (trace3D3 GPlus.oz.eL UPlus.szz) (B.tzzMinus *ᵥ trace3D3 GMinus.oz.pR UMinus.vz)
theorem szzVzTermF_def (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    szzVzTermF GPlus GMinus B UPlus UMinus =
      -(1 / 2 : ℝ) * wInner (faceWeight2D GPlus.ox.aN GPlus.oy.aN)
        (trace3D3 GPlus.oz.eL UPlus.szz) (B.tzzMinus *ᵥ trace3D3 GMinus.oz.pR UMinus.vz) := rfl

/-- Term `(g)` of `\eqref{3D_energy_conserving_illustration_Szz_Vz}` with right-endpoint
minus-side vectors `pR`, `eR` (wavy underline). -/
noncomputable def szzVzTermG (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) : ℝ :=
  -(1 / 2 : ℝ) * wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
    (trace3D3 GMinus.oz.pR UMinus.vz) (trace3D3 GMinus.oz.eR UMinus.szz)
theorem szzVzTermG_def (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    szzVzTermG GMinus UMinus = -(1 / 2 : ℝ) * wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
      (trace3D3 GMinus.oz.pR UMinus.vz) (trace3D3 GMinus.oz.eR UMinus.szz) := rfl

/-- Term `(h)` of `\eqref{3D_energy_conserving_illustration_Szz_Vz}` with right-endpoint
minus-side extrapolation `pR` (dotted underline). -/
noncomputable def szzVzTermH (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) : ℝ :=
  (1 / 2 : ℝ) * wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
    (trace3D3 GMinus.oz.pR UMinus.vz) (B.tzzPlus *ᵥ trace3D3 GPlus.oz.eL UPlus.szz)
theorem szzVzTermH_def (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    szzVzTermH GPlus GMinus B UPlus UMinus =
      (1 / 2 : ℝ) * wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
        (trace3D3 GMinus.oz.pR UMinus.vz) (B.tzzPlus *ᵥ trace3D3 GPlus.oz.eL UPlus.szz) := rfl

/-- Term `(i)` of `\eqref{3D_energy_conserving_illustration_Szz_Vz}` with right-endpoint
minus-side vectors `eR`, `pR` (wavy underline). -/
noncomputable def szzVzTermI (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) : ℝ :=
  -(1 / 2 : ℝ) * wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
    (trace3D3 GMinus.oz.eR UMinus.szz) (trace3D3 GMinus.oz.pR UMinus.vz)
theorem szzVzTermI_def (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    szzVzTermI GMinus UMinus = -(1 / 2 : ℝ) * wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
      (trace3D3 GMinus.oz.eR UMinus.szz) (trace3D3 GMinus.oz.pR UMinus.vz) := rfl

/-- Term `(j)` of `\eqref{3D_energy_conserving_illustration_Szz_Vz}` with right-endpoint
minus-side trace `eR` (dashed underline). -/
noncomputable def szzVzTermJ (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) : ℝ :=
  (1 / 2 : ℝ) * wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
    (trace3D3 GMinus.oz.eR UMinus.szz) (B.tzzPlus *ᵥ trace3D3 GPlus.oz.pL UPlus.vz)
theorem szzVzTermJ_def (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    szzVzTermJ GPlus GMinus B UPlus UMinus =
      (1 / 2 : ℝ) * wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
        (trace3D3 GMinus.oz.eR UMinus.szz) (B.tzzPlus *ᵥ trace3D3 GPlus.oz.pL UPlus.vz) := rfl

/-- Solid-underline (`\uline`) group cancellation: `(a) + (c) + (e) = 0`. -/
theorem szzVz_uline_cancel (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP) :
    szzVzTermA GPlus UPlus + szzVzTermC GPlus UPlus + szzVzTermE GPlus UPlus = 0 := by
  rw [szzVzTermA_def, szzVzTermC_def, szzVzTermE_def,
    wInner_comm (faceWeight2D GPlus.ox.aN GPlus.oy.aN)
      (trace3D3 GPlus.oz.pL UPlus.vz) (trace3D3 GPlus.oz.eL UPlus.szz)]
  ring

/-- Wavy-underline (`\uwave`) group cancellation: `(b) + (g) + (i) = 0`. -/
theorem szzVz_uwave_cancel (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    szzVzTermB GMinus UMinus + szzVzTermG GMinus UMinus + szzVzTermI GMinus UMinus = 0 := by
  rw [szzVzTermB_def, szzVzTermG_def, szzVzTermI_def,
    wInner_comm (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
      (trace3D3 GMinus.oz.pR UMinus.vz) (trace3D3 GMinus.oz.eR UMinus.szz)]
  ring

/-- Dashed-underline (`\dashuline`) group cancellation under `B.IsCompatible1D`: `(d) + (j) = 0`. -/
theorem szzVz_dashuline_cancel {GPlus : Grid3DOps nxP mxP nyP myP nzP mzP}
    {GMinus : Grid3DOps nxM mxM nyM myM nzM mzM}
    {B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM}
    (hCompat : B.IsCompatible1D GPlus.ox.aN GPlus.ox.aM GPlus.oy.aN GPlus.oy.aM
      GMinus.ox.aN GMinus.ox.aM GMinus.oy.aN GMinus.oy.aM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    szzVzTermD GPlus GMinus B UPlus UMinus + szzVzTermJ GPlus GMinus B UPlus UMinus = 0 := by
  have hadj := hCompat.isCompatibleTransfer_tzz.wInner_mulVec
    (trace3D3 GPlus.oz.pL UPlus.vz) (trace3D3 GMinus.oz.eR UMinus.szz)
  rw [szzVzTermD_def, szzVzTermJ_def, hadj]; ring

/-- Dotted-underline (`\dotuline`) group cancellation under `B.IsCompatible1D`: `(f) + (h) = 0`. -/
theorem szzVz_dotuline_cancel {GPlus : Grid3DOps nxP mxP nyP myP nzP mzP}
    {GMinus : Grid3DOps nxM mxM nyM myM nzM mzM}
    {B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM}
    (hCompat : B.IsCompatible1D GPlus.ox.aN GPlus.ox.aM GPlus.oy.aN GPlus.oy.aM
      GMinus.ox.aN GMinus.ox.aM GMinus.oy.aN GMinus.oy.aM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    szzVzTermF GPlus GMinus B UPlus UMinus + szzVzTermH GPlus GMinus B UPlus UMinus = 0 := by
  have hadj := hCompat.isCompatibleTransfer_tzz.wInner_mulVec
    (trace3D3 GPlus.oz.eL UPlus.szz) (trace3D3 GMinus.oz.pR UMinus.vz)
  rw [szzVzTermF_def, szzVzTermH_def, hadj]; ring

/-- Complete ten-term cancellation for `\eqref{3D_energy_conserving_illustration_Szz_Vz}` under
`B.IsCompatible1D`: `(a) + (b) + (c) + (d) + (e) + (f) + (g) + (h) + (i) + (j) = 0`. -/
theorem szzVz_tenTerm_sum_eq_zero {GPlus : Grid3DOps nxP mxP nyP myP nzP mzP}
    {GMinus : Grid3DOps nxM mxM nyM myM nzM mzM}
    {B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM}
    (hCompat : B.IsCompatible1D GPlus.ox.aN GPlus.ox.aM GPlus.oy.aN GPlus.oy.aM
      GMinus.ox.aN GMinus.ox.aM GMinus.oy.aN GMinus.oy.aM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    szzVzTermA GPlus UPlus + szzVzTermB GMinus UMinus + szzVzTermC GPlus UPlus +
      szzVzTermD GPlus GMinus B UPlus UMinus + szzVzTermE GPlus UPlus +
      szzVzTermF GPlus GMinus B UPlus UMinus + szzVzTermG GMinus UMinus +
      szzVzTermH GPlus GMinus B UPlus UMinus + szzVzTermI GMinus UMinus +
      szzVzTermJ GPlus GMinus B UPlus UMinus = 0 := by
  linarith [szzVz_uline_cancel GPlus UPlus, szzVz_uwave_cancel GMinus UMinus,
    szzVz_dashuline_cancel hCompat UPlus UMinus, szzVz_dotuline_cancel hCompat UPlus UMinus]

end TenTermIllustration

/-! ### 3. Two-Layer Nonconforming 3D Semi-Discrete Elastic Wave Energy Conservation -/

section TwoLayerConservation
variable {nxP mxP nyP myP nzP mzP nxM mxM nyM myM nzM mzM : ℕ}

/-- Modified `z`-derivative approximation on the upper (`+`) layer combining the standard `z`
difference, the top (`z = z^+_L`) nonconforming interface SAT, and the outer bottom
(`z = z^+_R`) free-surface SAT. -/
noncomputable def twoLayerPlusZDeriv
    (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP) (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    ZDerivApprox nxP mxP nyP myP nzP mzP :=
  standardZDerivApprox GPlus UPlus +
    interfacePlusZPenalty GPlus GMinus B UPlus UMinus +
    freeSurfaceBottomZPenalty GPlus UPlus
theorem twoLayerPlusZDeriv_def
    (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP) (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    twoLayerPlusZDeriv GPlus GMinus B UPlus UMinus =
      standardZDerivApprox GPlus UPlus +
        interfacePlusZPenalty GPlus GMinus B UPlus UMinus +
        freeSurfaceBottomZPenalty GPlus UPlus := rfl

/-- Modified `z`-derivative approximation on the lower (`-`) layer combining the standard `z`
difference, the outer top (`z = z^-_L`) free-surface SAT, and the bottom (`z = z^-_R`)
nonconforming interface SAT. -/
noncomputable def twoLayerMinusZDeriv
    (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP) (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    ZDerivApprox nxM mxM nyM myM nzM mzM :=
  standardZDerivApprox GMinus UMinus +
    freeSurfaceTopZPenalty GMinus UMinus +
    interfaceMinusZPenalty GPlus GMinus B UPlus UMinus
theorem twoLayerMinusZDeriv_def
    (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP) (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    twoLayerMinusZDeriv GPlus GMinus B UPlus UMinus =
      standardZDerivApprox GMinus UMinus +
        freeSurfaceTopZPenalty GMinus UMinus +
        interfaceMinusZPenalty GPlus GMinus B UPlus UMinus := rfl

/-- Total discrete elastic mechanical energy of a coupled two-layer 3D staggered wave state. -/
noncomputable def twoLayerEnergy3D
    (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP) (PPlus : IsotropicMedium3D nxP mxP nyP myP nzP mzP)
    (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (PMinus : IsotropicMedium3D nxM mxM nyM myM nzM mzM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) : ℝ :=
  discreteElasticEnergy3D GPlus PPlus UPlus + discreteElasticEnergy3D GMinus PMinus UMinus
theorem twoLayerEnergy3D_def
    (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP) (PPlus : IsotropicMedium3D nxP mxP nyP myP nzP mzP)
    (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (PMinus : IsotropicMedium3D nxM mxM nyM myM nzM mzM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    twoLayerEnergy3D GPlus PPlus GMinus PMinus UPlus UMinus =
      discreteElasticEnergy3D GPlus PPlus UPlus +
        discreteElasticEnergy3D GMinus PMinus UMinus := rfl

private lemma twoLayer_zVolumePower_cancel
    {GPlus : Grid3DOps nxP mxP nyP myP nzP mzP} (hGP : GPlus.IsSBP)
    {GMinus : Grid3DOps nxM mxM nyM myM nzM mzM} (hGM : GMinus.IsSBP)
    {B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM}
    (hCompat : B.IsCompatible1D GPlus.ox.aN GPlus.ox.aM GPlus.oy.aN GPlus.oy.aM
      GMinus.ox.aN GMinus.ox.aM GMinus.oy.aN GMinus.oy.aM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    zVolumePower3D GPlus UPlus (twoLayerPlusZDeriv GPlus GMinus B UPlus UMinus) +
      zVolumePower3D GMinus UMinus (twoLayerMinusZDeriv GPlus GMinus B UPlus UMinus) = 0 := by
  rw [twoLayerPlusZDeriv_def, twoLayerMinusZDeriv_def, zVolumePower3D_add, zVolumePower3D_add,
    zVolumePower3D_add, zVolumePower3D_add, zVolumePower3D_standard hGP,
    zVolumePower3D_standard hGM, xyFaceFlux3D_eq_top_add_bottom, xyFaceFlux3D_eq_top_add_bottom,
    zVolumePower3D_freeSurfaceBottom hGP, zVolumePower3D_freeSurfaceTop hGM]
  linarith [zVolumePower3D_interface_sat_cancel hGP hGM hCompat UPlus UMinus]

/-- Time derivative of total two-layer discrete elastic energy with outer free-surface SATs and
norm-compatible nonconforming interface SATs: all `xy`-face free-surface and interface terms
cancel, leaving only the lateral `yz`- and `xz`-face fluxes of both layers. -/
theorem hasDerivAt_twoLayerEnergy3D_freeSurface
    {GPlus : Grid3DOps nxP mxP nyP myP nzP mzP} (hGP : GPlus.IsSBP)
    (PPlus : IsotropicMedium3D nxP mxP nyP myP nzP mzP)
    {GMinus : Grid3DOps nxM mxM nyM myM nzM mzM} (hGM : GMinus.IsSBP)
    (PMinus : IsotropicMedium3D nxM mxM nyM myM nzM mzM)
    {B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM}
    (hCompat : B.IsCompatible1D GPlus.ox.aN GPlus.ox.aM GPlus.oy.aN GPlus.oy.aM
      GMinus.ox.aN GMinus.ox.aM GMinus.oy.aN GMinus.oy.aM)
    {UPlus : ℝ → StaggeredWaveField nxP mxP nyP myP nzP mzP}
    {UPlus' : StaggeredWaveField nxP mxP nyP myP nzP mzP}
    {UMinus : ℝ → StaggeredWaveField nxM mxM nyM myM nzM mzM}
    {UMinus' : StaggeredWaveField nxM mxM nyM myM nzM mzM} {t : ℝ}
    (hVxP : ∀ p, HasDerivAt (fun s ↦ (UPlus s).vx p) (UPlus'.vx p) t)
    (hVyP : ∀ p, HasDerivAt (fun s ↦ (UPlus s).vy p) (UPlus'.vy p) t)
    (hVzP : ∀ p, HasDerivAt (fun s ↦ (UPlus s).vz p) (UPlus'.vz p) t)
    (hSxxP : ∀ p, HasDerivAt (fun s ↦ (UPlus s).sxx p) (UPlus'.sxx p) t)
    (hSyyP : ∀ p, HasDerivAt (fun s ↦ (UPlus s).syy p) (UPlus'.syy p) t)
    (hSzzP : ∀ p, HasDerivAt (fun s ↦ (UPlus s).szz p) (UPlus'.szz p) t)
    (hSxyP : ∀ p, HasDerivAt (fun s ↦ (UPlus s).sxy p) (UPlus'.sxy p) t)
    (hSyzP : ∀ p, HasDerivAt (fun s ↦ (UPlus s).syz p) (UPlus'.syz p) t)
    (hSxzP : ∀ p, HasDerivAt (fun s ↦ (UPlus s).sxz p) (UPlus'.sxz p) t)
    (hVxM : ∀ p, HasDerivAt (fun s ↦ (UMinus s).vx p) (UMinus'.vx p) t)
    (hVyM : ∀ p, HasDerivAt (fun s ↦ (UMinus s).vy p) (UMinus'.vy p) t)
    (hVzM : ∀ p, HasDerivAt (fun s ↦ (UMinus s).vz p) (UMinus'.vz p) t)
    (hSxxM : ∀ p, HasDerivAt (fun s ↦ (UMinus s).sxx p) (UMinus'.sxx p) t)
    (hSyyM : ∀ p, HasDerivAt (fun s ↦ (UMinus s).syy p) (UMinus'.syy p) t)
    (hSzzM : ∀ p, HasDerivAt (fun s ↦ (UMinus s).szz p) (UMinus'.szz p) t)
    (hSxyM : ∀ p, HasDerivAt (fun s ↦ (UMinus s).sxy p) (UMinus'.sxy p) t)
    (hSyzM : ∀ p, HasDerivAt (fun s ↦ (UMinus s).syz p) (UMinus'.syz p) t)
    (hSxzM : ∀ p, HasDerivAt (fun s ↦ (UMinus s).sxz p) (UMinus'.sxz p) t)
    (hODEPlus : IsElasticODEStep GPlus PPlus (UPlus t)
      (twoLayerPlusZDeriv GPlus GMinus B (UPlus t) (UMinus t)) UPlus')
    (hODEMinus : IsElasticODEStep GMinus PMinus (UMinus t)
      (twoLayerMinusZDeriv GPlus GMinus B (UPlus t) (UMinus t)) UMinus') :
    HasDerivAt (fun s ↦ twoLayerEnergy3D GPlus PPlus GMinus PMinus (UPlus s) (UMinus s))
      ((yzFaceFlux3D GPlus (UPlus t) + xzFaceFlux3D GPlus (UPlus t)) +
        (yzFaceFlux3D GMinus (UMinus t) + xzFaceFlux3D GMinus (UMinus t))) t := by
  have hdP := hasDerivAt_discreteElasticEnergy3D_with_zDeriv hGP PPlus
    hVxP hVyP hVzP hSxxP hSyyP hSzzP hSxyP hSyzP hSxzP hODEPlus
  have hdM := hasDerivAt_discreteElasticEnergy3D_with_zDeriv hGM PMinus
    hVxM hVyM hVzM hSxxM hSyyM hSzzM hSxyM hSyzM hSxzM hODEMinus
  have hdSum := hdP.fun_add hdM
  have hrhs :
      (yzFaceFlux3D GPlus (UPlus t) + xzFaceFlux3D GPlus (UPlus t) +
        zVolumePower3D GPlus (UPlus t) (twoLayerPlusZDeriv GPlus GMinus B (UPlus t) (UMinus t))) +
      (yzFaceFlux3D GMinus (UMinus t) + xzFaceFlux3D GMinus (UMinus t) +
        zVolumePower3D GMinus (UMinus t)
          (twoLayerMinusZDeriv GPlus GMinus B (UPlus t) (UMinus t))) =
      (yzFaceFlux3D GPlus (UPlus t) + xzFaceFlux3D GPlus (UPlus t)) +
        (yzFaceFlux3D GMinus (UMinus t) + xzFaceFlux3D GMinus (UMinus t)) := by
    linarith [twoLayer_zVolumePower_cancel hGP hGM hCompat (UPlus t) (UMinus t)]
  rwa [hrhs] at hdSum

/-- Zero time derivative of `twoLayerEnergy3D` under outer free-surface SATs, norm-compatible
nonconforming interface SATs, and periodic horizontal `(x, y)` operators on both layers. -/
theorem hasDerivAt_twoLayerEnergy3D_freeSurface_periodicXY
    {GPlus : Grid3DOps nxP mxP nyP myP nzP mzP}
    (hxP : GPlus.ox.IsPeriodic) (hyP : GPlus.oy.IsPeriodic) (hzP : GPlus.oz.IsSBP)
    (PPlus : IsotropicMedium3D nxP mxP nyP myP nzP mzP)
    {GMinus : Grid3DOps nxM mxM nyM myM nzM mzM}
    (hxM : GMinus.ox.IsPeriodic) (hyM : GMinus.oy.IsPeriodic) (hzM : GMinus.oz.IsSBP)
    (PMinus : IsotropicMedium3D nxM mxM nyM myM nzM mzM)
    {B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM}
    (hCompat : B.IsCompatible1D GPlus.ox.aN GPlus.ox.aM GPlus.oy.aN GPlus.oy.aM
      GMinus.ox.aN GMinus.ox.aM GMinus.oy.aN GMinus.oy.aM)
    {UPlus : ℝ → StaggeredWaveField nxP mxP nyP myP nzP mzP}
    {UPlus' : StaggeredWaveField nxP mxP nyP myP nzP mzP}
    {UMinus : ℝ → StaggeredWaveField nxM mxM nyM myM nzM mzM}
    {UMinus' : StaggeredWaveField nxM mxM nyM myM nzM mzM} {t : ℝ}
    (hVxP : ∀ p, HasDerivAt (fun s ↦ (UPlus s).vx p) (UPlus'.vx p) t)
    (hVyP : ∀ p, HasDerivAt (fun s ↦ (UPlus s).vy p) (UPlus'.vy p) t)
    (hVzP : ∀ p, HasDerivAt (fun s ↦ (UPlus s).vz p) (UPlus'.vz p) t)
    (hSxxP : ∀ p, HasDerivAt (fun s ↦ (UPlus s).sxx p) (UPlus'.sxx p) t)
    (hSyyP : ∀ p, HasDerivAt (fun s ↦ (UPlus s).syy p) (UPlus'.syy p) t)
    (hSzzP : ∀ p, HasDerivAt (fun s ↦ (UPlus s).szz p) (UPlus'.szz p) t)
    (hSxyP : ∀ p, HasDerivAt (fun s ↦ (UPlus s).sxy p) (UPlus'.sxy p) t)
    (hSyzP : ∀ p, HasDerivAt (fun s ↦ (UPlus s).syz p) (UPlus'.syz p) t)
    (hSxzP : ∀ p, HasDerivAt (fun s ↦ (UPlus s).sxz p) (UPlus'.sxz p) t)
    (hVxM : ∀ p, HasDerivAt (fun s ↦ (UMinus s).vx p) (UMinus'.vx p) t)
    (hVyM : ∀ p, HasDerivAt (fun s ↦ (UMinus s).vy p) (UMinus'.vy p) t)
    (hVzM : ∀ p, HasDerivAt (fun s ↦ (UMinus s).vz p) (UMinus'.vz p) t)
    (hSxxM : ∀ p, HasDerivAt (fun s ↦ (UMinus s).sxx p) (UMinus'.sxx p) t)
    (hSyyM : ∀ p, HasDerivAt (fun s ↦ (UMinus s).syy p) (UMinus'.syy p) t)
    (hSzzM : ∀ p, HasDerivAt (fun s ↦ (UMinus s).szz p) (UMinus'.szz p) t)
    (hSxyM : ∀ p, HasDerivAt (fun s ↦ (UMinus s).sxy p) (UMinus'.sxy p) t)
    (hSyzM : ∀ p, HasDerivAt (fun s ↦ (UMinus s).syz p) (UMinus'.syz p) t)
    (hSxzM : ∀ p, HasDerivAt (fun s ↦ (UMinus s).sxz p) (UMinus'.sxz p) t)
    (hODEPlus : IsElasticODEStep GPlus PPlus (UPlus t)
      (twoLayerPlusZDeriv GPlus GMinus B (UPlus t) (UMinus t)) UPlus')
    (hODEMinus : IsElasticODEStep GMinus PMinus (UMinus t)
      (twoLayerMinusZDeriv GPlus GMinus B (UPlus t) (UMinus t)) UMinus') :
    HasDerivAt (fun s ↦ twoLayerEnergy3D GPlus PPlus GMinus PMinus (UPlus s) (UMinus s)) 0 t := by
  have hd := hasDerivAt_twoLayerEnergy3D_freeSurface ⟨hxP.isSBP, hyP.isSBP, hzP⟩ PPlus
    ⟨hxM.isSBP, hyM.isSBP, hzM⟩ PMinus hCompat
    hVxP hVyP hVzP hSxxP hSyyP hSzzP hSxyP hSyzP hSxzP
    hVxM hVyM hVzM hSxxM hSyyM hSzzM hSxyM hSyzM hSxzM hODEPlus hODEMinus
  rwa [yzFaceFlux3D_eq_zero_of_periodic hxP, xzFaceFlux3D_eq_zero_of_periodic hyP,
    yzFaceFlux3D_eq_zero_of_periodic hxM, xzFaceFlux3D_eq_zero_of_periodic hyM,
    add_zero, add_zero] at hd

/-- Global-in-time conservation of `twoLayerEnergy3D` across a nonconforming horizontal interface
with outer free-surface SATs and periodic horizontal boundary conditions. -/
theorem twoLayerEnergy3D_eq_of_freeSurface_periodicXY
    {GPlus : Grid3DOps nxP mxP nyP myP nzP mzP}
    (hxP : GPlus.ox.IsPeriodic) (hyP : GPlus.oy.IsPeriodic) (hzP : GPlus.oz.IsSBP)
    (PPlus : IsotropicMedium3D nxP mxP nyP myP nzP mzP)
    {GMinus : Grid3DOps nxM mxM nyM myM nzM mzM}
    (hxM : GMinus.ox.IsPeriodic) (hyM : GMinus.oy.IsPeriodic) (hzM : GMinus.oz.IsSBP)
    (PMinus : IsotropicMedium3D nxM mxM nyM myM nzM mzM)
    {B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM}
    (hCompat : B.IsCompatible1D GPlus.ox.aN GPlus.ox.aM GPlus.oy.aN GPlus.oy.aM
      GMinus.ox.aN GMinus.ox.aM GMinus.oy.aN GMinus.oy.aM)
    {UPlus UPlus' : ℝ → StaggeredWaveField nxP mxP nyP myP nzP mzP}
    {UMinus UMinus' : ℝ → StaggeredWaveField nxM mxM nyM myM nzM mzM}
    (hVxP : ∀ t p, HasDerivAt (fun s ↦ (UPlus s).vx p) ((UPlus' t).vx p) t)
    (hVyP : ∀ t p, HasDerivAt (fun s ↦ (UPlus s).vy p) ((UPlus' t).vy p) t)
    (hVzP : ∀ t p, HasDerivAt (fun s ↦ (UPlus s).vz p) ((UPlus' t).vz p) t)
    (hSxxP : ∀ t p, HasDerivAt (fun s ↦ (UPlus s).sxx p) ((UPlus' t).sxx p) t)
    (hSyyP : ∀ t p, HasDerivAt (fun s ↦ (UPlus s).syy p) ((UPlus' t).syy p) t)
    (hSzzP : ∀ t p, HasDerivAt (fun s ↦ (UPlus s).szz p) ((UPlus' t).szz p) t)
    (hSxyP : ∀ t p, HasDerivAt (fun s ↦ (UPlus s).sxy p) ((UPlus' t).sxy p) t)
    (hSyzP : ∀ t p, HasDerivAt (fun s ↦ (UPlus s).syz p) ((UPlus' t).syz p) t)
    (hSxzP : ∀ t p, HasDerivAt (fun s ↦ (UPlus s).sxz p) ((UPlus' t).sxz p) t)
    (hVxM : ∀ t p, HasDerivAt (fun s ↦ (UMinus s).vx p) ((UMinus' t).vx p) t)
    (hVyM : ∀ t p, HasDerivAt (fun s ↦ (UMinus s).vy p) ((UMinus' t).vy p) t)
    (hVzM : ∀ t p, HasDerivAt (fun s ↦ (UMinus s).vz p) ((UMinus' t).vz p) t)
    (hSxxM : ∀ t p, HasDerivAt (fun s ↦ (UMinus s).sxx p) ((UMinus' t).sxx p) t)
    (hSyyM : ∀ t p, HasDerivAt (fun s ↦ (UMinus s).syy p) ((UMinus' t).syy p) t)
    (hSzzM : ∀ t p, HasDerivAt (fun s ↦ (UMinus s).szz p) ((UMinus' t).szz p) t)
    (hSxyM : ∀ t p, HasDerivAt (fun s ↦ (UMinus s).sxy p) ((UMinus' t).sxy p) t)
    (hSyzM : ∀ t p, HasDerivAt (fun s ↦ (UMinus s).syz p) ((UMinus' t).syz p) t)
    (hSxzM : ∀ t p, HasDerivAt (fun s ↦ (UMinus s).sxz p) ((UMinus' t).sxz p) t)
    (hODEPlus : ∀ t, IsElasticODEStep GPlus PPlus (UPlus t)
      (twoLayerPlusZDeriv GPlus GMinus B (UPlus t) (UMinus t)) (UPlus' t))
    (hODEMinus : ∀ t, IsElasticODEStep GMinus PMinus (UMinus t)
      (twoLayerMinusZDeriv GPlus GMinus B (UPlus t) (UMinus t)) (UMinus' t))
    (t s : ℝ) :
    twoLayerEnergy3D GPlus PPlus GMinus PMinus (UPlus t) (UMinus t) =
      twoLayerEnergy3D GPlus PPlus GMinus PMinus (UPlus s) (UMinus s) := by
  have hd := fun r ↦ hasDerivAt_twoLayerEnergy3D_freeSurface_periodicXY
    hxP hyP hzP PPlus hxM hyM hzM PMinus hCompat
    (hVxP r) (hVyP r) (hVzP r) (hSxxP r) (hSyyP r) (hSzzP r) (hSxyP r) (hSyzP r) (hSxzP r)
    (hVxM r) (hVyM r) (hVzM r) (hSxxM r) (hSyyM r) (hSzzM r) (hSxyM r) (hSyzM r) (hSxzM r)
    (hODEPlus r) (hODEMinus r)
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) t s

end TwoLayerConservation

/-! ### 4. Counterexamples to Printed Minus-Side `L` Superscripts -/

section SuperscriptErrata
variable {nxM mxM nyM myM nzM mzM : ℕ}

/-- Literal printed minus-side boundary flux in
`\eqref{3D_discrete_energy_time_derivative_interface}` (`main.tex` lines 1210–1230), where `eL`
appears on `vx⁻, vy⁻` and `pL` appears on `vz⁻` instead of `eR, eR, pR`. -/
def printedUnpenalizedMinusFluxL (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) : ℝ :=
  wInner (faceWeight2D GMinus.ox.aM GMinus.oy.aN)
    (trace3D3 GMinus.oz.pR UMinus.sxz) (trace3D3 GMinus.oz.eL UMinus.vx) +
  wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aM)
    (trace3D3 GMinus.oz.pR UMinus.syz) (trace3D3 GMinus.oz.eL UMinus.vy) +
  wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
    (trace3D3 GMinus.oz.eR UMinus.szz) (trace3D3 GMinus.oz.pL UMinus.vz)
theorem printedUnpenalizedMinusFluxL_def (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    printedUnpenalizedMinusFluxL GMinus UMinus =
      wInner (faceWeight2D GMinus.ox.aM GMinus.oy.aN)
        (trace3D3 GMinus.oz.pR UMinus.sxz) (trace3D3 GMinus.oz.eL UMinus.vx) +
      wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aM)
        (trace3D3 GMinus.oz.pR UMinus.syz) (trace3D3 GMinus.oz.eL UMinus.vy) +
      wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
        (trace3D3 GMinus.oz.eR UMinus.szz) (trace3D3 GMinus.oz.pL UMinus.vz) := rfl

/-- Literal printed wavy-underlined sum `(b) + (g) + (i)` in
`\eqref{3D_energy_conserving_illustration_Szz_Vz}` (`main.tex` lines 1262–1266, 1307–1311,
1325–1329), pairing `eR` with `pL` in `(b)` and `pL` with `eL` in `(g)` and `(i)`. -/
noncomputable def printedUwaveSumL (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) : ℝ :=
  wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
    (trace3D3 GMinus.oz.eR UMinus.szz) (trace3D3 GMinus.oz.pL UMinus.vz) -
  (1 / 2 : ℝ) * wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
    (trace3D3 GMinus.oz.pL UMinus.vz) (trace3D3 GMinus.oz.eL UMinus.szz) -
  (1 / 2 : ℝ) * wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
    (trace3D3 GMinus.oz.eL UMinus.szz) (trace3D3 GMinus.oz.pL UMinus.vz)
theorem printedUwaveSumL_def (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    printedUwaveSumL GMinus UMinus =
      wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
        (trace3D3 GMinus.oz.eR UMinus.szz) (trace3D3 GMinus.oz.pL UMinus.vz) -
      (1 / 2 : ℝ) * wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
        (trace3D3 GMinus.oz.pL UMinus.vz) (trace3D3 GMinus.oz.eL UMinus.szz) -
      (1 / 2 : ℝ) * wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
        (trace3D3 GMinus.oz.eL UMinus.szz) (trace3D3 GMinus.oz.pL UMinus.vz) := rfl

private noncomputable def erratumWitnessField : StaggeredWaveField 5 5 5 5 8 7 where
  vx := 0; vy := 0; sxx := 0; syy := 0; sxy := 0; syz := 0; sxz := 0
  vz := fun p ↦ if p = (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩) then 1 else 0
  szz := fun p ↦ if p = (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩) then 1 else 0

private lemma witness_trace_eR_szz (q : Fin 5 × Fin 5) :
    trace3D3 (periodicGaoGrid3D 5 5 8 1 1 1).oz.eR erratumWitnessField.szz q =
      if q = (⟨0, by decide⟩, ⟨0, by decide⟩) then 1 else 0 := by
  change gaoER 8 ⬝ᵥ (fun iz ↦ erratumWitnessField.szz (q.1, q.2, iz)) = _
  rw [gaoER_dotProduct (by decide : 0 < 8)]
  change (if (q.1, q.2, (⟨7, by decide⟩ : Fin 8)) =
      (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩) then (1 : ℝ) else 0) = _
  by_cases hq : q = (⟨0, by decide⟩, ⟨0, by decide⟩)
  · subst hq; simp
  · have hp : (q.1, q.2, (⟨7, by decide⟩ : Fin 8)) ≠
        (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩) := fun h ↦
      hq (Prod.ext (congrArg (fun x ↦ x.1) h) (congrArg (fun x ↦ x.2.1) h))
    rw [ite_eq_right (fun h ↦ absurd h hp), ite_eq_right (fun h ↦ absurd h hq)]

private lemma witness_trace_eL_szz (q : Fin 5 × Fin 5) :
    trace3D3 (periodicGaoGrid3D 5 5 8 1 1 1).oz.eL erratumWitnessField.szz q = 0 := by
  change gaoEL 8 ⬝ᵥ (fun iz ↦ erratumWitnessField.szz (q.1, q.2, iz)) = 0
  rw [gaoEL_dotProduct (by decide : 0 < 8)]
  change (if (q.1, q.2, (⟨0, by decide⟩ : Fin 8)) =
      (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩) then (1 : ℝ) else 0) = 0
  have hp : (⟨0, by decide⟩ : Fin 8) ≠ ⟨7, by decide⟩ := by decide
  exact ite_eq_right (fun h ↦ absurd (congrArg (fun x ↦ x.2.2) h) hp)

private lemma witness_trace_pL_vz_zero :
    trace3D3 (periodicGaoGrid3D 5 5 8 1 1 1).oz.pL erratumWitnessField.vz
      (⟨0, by decide⟩, ⟨0, by decide⟩) = 15 / 8 := by
  change gaoPL 8 ⬝ᵥ (fun jz ↦ erratumWitnessField.vz (⟨0, by decide⟩, ⟨0, by decide⟩, jz)) =
    15 / 8
  simp only [dotProduct]
  rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin 7)]
  · change gaoPL 8 ⟨0, by decide⟩ * 1 = 15 / 8
    rw [gaoPL_def]; norm_num
  · intro b _ hb
    have hp : ((⟨0, by decide⟩ : Fin 5), (⟨0, by decide⟩ : Fin 5), b) ≠
        (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩) := fun h ↦
      hb (congrArg (fun x ↦ x.2.2) h)
    change gaoPL 8 b * (if ((⟨0, by decide⟩ : Fin 5), (⟨0, by decide⟩ : Fin 5), b) =
        (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩) then (1 : ℝ) else 0) = 0
    rw [ite_eq_right (fun h ↦ absurd h hp), mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma witness_trace_pR_vz (q : Fin 5 × Fin 5) :
    trace3D3 (periodicGaoGrid3D 5 5 8 1 1 1).oz.pR erratumWitnessField.vz q = 0 := by
  change gaoPR 8 ⬝ᵥ (fun jz ↦ erratumWitnessField.vz (q.1, q.2, jz)) = 0
  simp only [dotProduct]
  refine Finset.sum_eq_zero fun jz _ ↦ ?_
  by_cases hjz : jz.1 = 0
  · have hpr : gaoPR 8 jz = 0 := by
      rw [gaoPR_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hpr, zero_mul]
  · have hp : (q.1, q.2, jz) ≠ (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩) := fun h ↦
      hjz (congrArg Fin.val (congrArg (fun x ↦ x.2.2) h))
    change gaoPR 8 jz * (if (q.1, q.2, jz) =
        (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩) then (1 : ℝ) else 0) = 0
    rw [ite_eq_right (fun h ↦ absurd h hp), mul_zero]

private lemma witness_szz_vz_inner_pL :
    wInner (faceWeight2D (periodicGaoGrid3D 5 5 8 1 1 1).ox.aN
        (periodicGaoGrid3D 5 5 8 1 1 1).oy.aN)
      (trace3D3 (periodicGaoGrid3D 5 5 8 1 1 1).oz.eR erratumWitnessField.szz)
      (trace3D3 (periodicGaoGrid3D 5 5 8 1 1 1).oz.pL erratumWitnessField.vz) = 15 / 8 := by
  rw [wInner_def, Finset.sum_eq_single ((⟨0, by decide⟩ : Fin 5), (⟨0, by decide⟩ : Fin 5))]
  · rw [witness_trace_eR_szz, ite_eq_left rfl, witness_trace_pL_vz_zero, faceWeight2D_apply]
    change (1 : ℝ) * 1 * 1 * (15 / 8) = 15 / 8
    ring
  · intro q _ hq
    rw [witness_trace_eR_szz q, ite_eq_right (fun h ↦ absurd h hq), mul_zero, zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Genuine-carrier counterexample refuting the literal printed `L`-superscript unpenalized
minus-side boundary flux in `\eqref{3D_discrete_energy_time_derivative_interface}` (`main.tex`
lines 1215, 1222, 1229): on `periodicGaoGrid3D 5 5 8 1 1 1`, `printedUnpenalizedMinusFluxL`
evaluates to `15 / 8` whereas `xyFaceFlux3DBottom` evaluates to `0`. -/
theorem erratum_sec25_unpenalized_minus_flux_L_ne :
    let GMinus := periodicGaoGrid3D 5 5 8 1 1 1
    GMinus.IsSBP ∧ GMinus.ox.IsPeriodic ∧ GMinus.oy.IsPeriodic ∧
    ∃ UMinus : StaggeredWaveField 5 5 5 5 8 7,
      printedUnpenalizedMinusFluxL GMinus UMinus ≠ xyFaceFlux3DBottom GMinus UMinus := by
  refine ⟨isSBP_periodicGaoGrid3D (by decide) zero_lt_one zero_lt_one zero_lt_one,
    isPeriodic_periodicLevanderDir1D zero_lt_one,
    isPeriodic_periodicLevanderDir1D zero_lt_one, erratumWitnessField, ?_⟩
  have h1 : trace3D3 (periodicGaoGrid3D 5 5 8 1 1 1).oz.pR erratumWitnessField.sxz = 0 := by
    rw [trace3D3_def]; ext q; change _ ⬝ᵥ (0 : Fin 7 → ℝ) = 0; simp
  have h2 : trace3D3 (periodicGaoGrid3D 5 5 8 1 1 1).oz.pR erratumWitnessField.syz = 0 := by
    rw [trace3D3_def]; ext q; change _ ⬝ᵥ (0 : Fin 7 → ℝ) = 0; simp
  have h3 : trace3D3 (periodicGaoGrid3D 5 5 8 1 1 1).oz.pR erratumWitnessField.vz = 0 :=
    funext witness_trace_pR_vz
  rw [printedUnpenalizedMinusFluxL_def, xyFaceFlux3DBottom_def, h1, h2, h3,
    wInner_zero_left, wInner_zero_left, wInner_zero_right, witness_szz_vz_inner_pL]
  norm_num

/-- Genuine-carrier counterexample refuting the literal printed `L`-superscript wavy-underlined
sum `(b) + (g) + (i)` in `\eqref{3D_energy_conserving_illustration_Szz_Vz}` (`main.tex` lines 1265,
1308, 1310, 1326, 1328): on `periodicGaoGrid3D 5 5 8 1 1 1`, `printedUwaveSumL` evaluates to
`15 / 8 ≠ 0`. -/
theorem erratum_sec25_uwave_L_ne_zero :
    let GMinus := periodicGaoGrid3D 5 5 8 1 1 1
    GMinus.IsSBP ∧ GMinus.ox.IsPeriodic ∧ GMinus.oy.IsPeriodic ∧
    ∃ UMinus : StaggeredWaveField 5 5 5 5 8 7,
      printedUwaveSumL GMinus UMinus ≠ 0 := by
  refine ⟨isSBP_periodicGaoGrid3D (by decide) zero_lt_one zero_lt_one zero_lt_one,
    isPeriodic_periodicLevanderDir1D zero_lt_one,
    isPeriodic_periodicLevanderDir1D zero_lt_one, erratumWitnessField, ?_⟩
  have heL : trace3D3 (periodicGaoGrid3D 5 5 8 1 1 1).oz.eL erratumWitnessField.szz = 0 :=
    funext witness_trace_eL_szz
  rw [printedUwaveSumL_def, heL, wInner_zero_right, wInner_zero_left, witness_szz_vz_inner_pL]
  norm_num

end SuperscriptErrata

end Papers.arxiv_2012_13863
