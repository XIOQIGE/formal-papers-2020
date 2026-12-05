module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir A. Sharafutdinov, "Killing tensor
   fields of third rank on a two-dimensional Riemannian torus", arXiv:2011.09603v1,
   https://arxiv.org/abs/2011.09603. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09603.FourierKilling
public import Papers.arxiv_2011_09603.IsothermalTorus
public import Papers.arxiv_2011_09603.Proposition21
public import Papers.arxiv_2011_09603.Theorem12

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Theorem 1.1, Geometric Killing Corollaries, and Non-Vacuity Witness

Formalization of the Cauchy–Riemann reduction (Eqs. (2.2)–(2.5)), Theorem 1.1
(Eqs. (1.6) and (1.8)), the geometric Killing vector
field corollaries combining Theorems 1.1 and 1.2, and a concrete non-degenerate intended-domain
witness for `arXiv:2011.09603v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_09603.theorem_1_1`, `Papers.arxiv_2011_09603.theorem_1_1_pseudodiff`:
  Theorem 1.1 for Eqs. (1.6) and (1.8).
* `Papers.arxiv_2011_09603.exists_nonzero_killingField_of_shifted_killing_eq`,
  `Papers.arxiv_2011_09603.exists_nonzero_killingField_of_shifted_pseudodiff_eq`: geometric
  Killing vector field corollaries combining Theorems 1.1 and 1.2.
* `Papers.arxiv_2011_09603.nonvacuity_isothermalTorus_witness`: non-degenerate witness showing
  joint consistency of all main hypotheses.

## Source correspondence

* Eqs. (2.2)–(2.5) and Theorem 1.1: `theorem_1_1`,
  `theorem_1_1_pseudodiff`.
* Abstract + Theorems 1.1 & 1.2: `exists_nonzero_killingField_of_shifted_killing_eq`,
  `exists_nonzero_killingField_of_shifted_pseudodiff_eq`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Module Set Submodule TauCeti TauCeti.Manifold Topology
open scoped ContDiff ComplexConjugate Manifold Real RealInnerProductSpace

namespace Papers.arxiv_2011_09603

private theorem fderiv_ofReal_comp (f : ℂ → ℝ) (z v : ℂ) :
    _root_.fderiv ℝ (⇑Complex.ofRealCLM ∘ f) z v = ((_root_.fderiv ℝ f z v : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f z
  · rw [fderiv_comp z Complex.ofRealCLM.differentiableAt hf]
    simp [Complex.ofRealCLM.fderiv]
  · have hnc : ¬ DifferentiableAt ℝ (⇑Complex.ofRealCLM ∘ f) z := fun hc ↦
      hf (by simpa [Function.comp_def] using Complex.reCLM.differentiableAt.comp z hc)
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hnc]; simp

private theorem partialX_ofReal_comp (f : ℂ → ℝ) (z : ℂ) :
    _root_.fderiv ℝ (⇑Complex.ofRealCLM ∘ f) z 1 = (partialX f z : ℂ) := by
  rw [fderiv_ofReal_comp, partialX_def]

private theorem partialY_ofReal_comp (f : ℂ → ℝ) (z : ℂ) :
    _root_.fderiv ℝ (⇑Complex.ofRealCLM ∘ f) z Complex.I = (partialY f z : ℂ) := by
  rw [fderiv_ofReal_comp, partialY_def]

/-! ### Part 3: Cauchy–Riemann reduction (Eqs. (2.2)–(2.5)) and Theorem 1.1 -/

private theorem partialX_mul {f g : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    partialX (fun y ↦ f y * g y) z = partialX f z * g z + f z * partialX g z := by
  simp only [partialX_def, show (fun y ↦ f y * g y) = f * g from rfl,
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv, add_apply, smul_apply, smul_eq_mul]; ring
private theorem partialY_mul {f g : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    partialY (fun y ↦ f y * g y) z = partialY f z * g z + f z * partialY g z := by
  simp only [partialY_def, show (fun y ↦ f y * g y) = f * g from rfl,
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv, add_apply, smul_apply, smul_eq_mul]; ring
private theorem exists_vw_of_tracelessHessian_iff (Γ : Submodule ℤ ℂ)
    {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hpos : ∀ z, 0 < lam z)
    (hper : IsLatticePeriodic Γ lam) (c₁ c₂ : ℝ) :
    (∃ (u : ℂ → ℝ) (hu : ContDiff ℝ ∞ u),
      IsLatticePeriodic Γ (partialX u) ∧
      IsLatticePeriodic Γ (partialY u) ∧
      tracelessHessianPlane (hlam := hlam) (hpos := hpos) hu =
        sourceTensorTc hlam hpos c₁ c₂) ↔
    (∃ (v w : ℂ → ℝ), ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ w ∧
      IsLatticePeriodic Γ v ∧ IsLatticePeriodic Γ w ∧
      ∀ z : ℂ,
        (partialX v z - partialY w z = -c₂ * partialX lam z + c₁ * partialY lam z) ∧
        (partialY v z + partialX w z = c₁ * partialX lam z + c₂ * partialY lam z) ∧
        (partialY (fun y ↦ lam y * v y) z - partialX (fun y ↦ lam y * w y) z = 0)) := by
  have hlinv_per : IsLatticePeriodic Γ (fun z ↦ (lam z)⁻¹) :=
    isLatticePeriodic_iff.mpr fun γ hγ z ↦ by simp [(isLatticePeriodic_iff.mp hper) γ hγ z]
  have hpX_l {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (z : ℂ) :
      partialX (fun y ↦ lam y * g y) z = partialX lam z * g z + lam z * partialX g z :=
    partialX_mul (hlam.differentiable (by simp) z) (hg.differentiable (by simp) z)
  have hpY_l {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (z : ℂ) :
      partialY (fun y ↦ lam y * g y) z = partialY lam z * g z + lam z * partialY g z :=
    partialY_mul (hlam.differentiable (by simp) z) (hg.differentiable (by simp) z)
  constructor
  · rintro ⟨u, hu, hux_per, huy_per, heq⟩
    let v : ℂ → ℝ := fun z ↦ partialX u z / lam z
    let w : ℂ → ℝ := fun z ↦ partialY u z / lam z
    have hv_sm : ContDiff ℝ ∞ v := (contDiff_partialX hu).div hlam fun z ↦ (hpos z).ne'
    have hw_sm : ContDiff ℝ ∞ w := (contDiff_partialY hu).div hlam fun z ↦ (hpos z).ne'
    have hv_per : IsLatticePeriodic Γ v := by
      simpa [v, div_eq_mul_inv] using hux_per.fun_mul hlinv_per
    have hw_per : IsLatticePeriodic Γ w := by
      simpa [w, div_eq_mul_inv] using huy_per.fun_mul hlinv_per
    have hlv : (fun y ↦ lam y * v y) = partialX u :=
      funext fun y ↦ mul_div_cancel₀ _ (hpos y).ne'
    have hlw : (fun y ↦ lam y * w y) = partialY u :=
      funext fun y ↦ mul_div_cancel₀ _ (hpos y).ne'
    refine ⟨v, w, hv_sm, hw_sm, hv_per, hw_per, fun z ↦ ?_⟩
    obtain ⟨heq1, heq2⟩ := (tracelessHessianPlane_eq_sourceTensorTc_iff hu c₁ c₂).mp heq z
    have hcomm := partialX_partialY_comm ((hu.of_le (by simp)).contDiffAt (x := z))
    rw [← hlv, ← hlw, hpX_l hv_sm z, hpY_l hw_sm z] at heq1; rw [← hlw, hpX_l hw_sm z] at heq2
    have hlvz : lam z * v z = partialX u z := congrFun hlv z
    rw [← hlvz] at heq2
    dsimp only at heq1 heq2
    field_simp [(hpos z).ne'] at heq1 heq2
    refine ⟨by apply mul_left_cancel₀ (hpos z).ne'; linear_combination heq1,
      ?_, by rw [hlv, hlw, hcomm, sub_self]⟩
    rw [← hlw, ← hlv, hpX_l hw_sm z, hpY_l hv_sm z] at hcomm
    apply mul_left_cancel₀ (hpos z).ne'
    linear_combination heq2 - hcomm
  · rintro ⟨v, w, hv_sm, hw_sm, hv_per, hw_per, hsys⟩
    obtain ⟨u, hu, hux, huy⟩ := exists_smooth_potential_of_closed (hlam.mul hv_sm) (hlam.mul hw_sm)
      fun z ↦ sub_eq_zero.mp (hsys z).2.2
    refine ⟨u, hu, hux ▸ hper.fun_mul hv_per, huy ▸ hper.fun_mul hw_per,
      (tracelessHessianPlane_eq_sourceTensorTc_iff hu c₁ c₂).mpr fun z ↦ ?_⟩
    obtain ⟨h1, h2, -⟩ := hsys z
    have hcomm := partialX_partialY_comm ((hu.of_le (by simp)).contDiffAt (x := z))
    simp only [hux, huy, hpX_l hv_sm z, hpY_l hw_sm z, hpX_l hw_sm z]
    refine ⟨by field_simp [(hpos z).ne']; linear_combination lam z * h1, ?_⟩
    simp only [huy, hux, hpX_l hw_sm z, hpY_l hv_sm z] at hcomm
    field_simp [(hpos z).ne']; linear_combination lam z * h2 + hcomm
private theorem fourierCoeffLattice_partialX {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hper : IsLatticePeriodic Γ f)
    (n : dualLattice2Pi Γ) :
    fourierCoeffLattice Γ (fun z ↦ (partialX f z : ℂ)) n =
      Complex.I * (n.1.re : ℂ) * fourierCoeffLattice Γ (fun z ↦ (f z : ℂ)) n := by
  rw [show (fun z ↦ (partialX f z : ℂ)) =
        fun z ↦ _root_.fderiv ℝ (⇑Complex.ofRealCLM ∘ f) z 1 from
      funext fun z ↦ (partialX_ofReal_comp f z).symm,
    fourierCoeffLattice_fderiv (Complex.ofRealCLM.contDiff.comp hf) hper.ofReal 1 n.2]
  simp [Complex.inner, Function.comp_def, Complex.ofRealCLM_apply]
private theorem fourierCoeffLattice_partialY {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hper : IsLatticePeriodic Γ f)
    (n : dualLattice2Pi Γ) :
    fourierCoeffLattice Γ (fun z ↦ (partialY f z : ℂ)) n =
      Complex.I * (n.1.im : ℂ) * fourierCoeffLattice Γ (fun z ↦ (f z : ℂ)) n := by
  rw [show (fun z ↦ (partialY f z : ℂ)) =
        fun z ↦ _root_.fderiv ℝ (⇑Complex.ofRealCLM ∘ f) z Complex.I from
      funext fun z ↦ (partialY_ofReal_comp f z).symm,
    fourierCoeffLattice_fderiv (Complex.ofRealCLM.contDiff.comp hf) hper.ofReal Complex.I n.2]
  simp [Complex.inner, Function.comp_def, Complex.ofRealCLM_apply]
private theorem exists_fourierKilling_of_vw_iff (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam)
    (hper : IsLatticePeriodic Γ lam) (c₁ c₂ : ℝ) :
    (∃ (v w : ℂ → ℝ), ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ w ∧
      IsLatticePeriodic Γ v ∧ IsLatticePeriodic Γ w ∧
      ∀ z : ℂ,
        (partialX v z - partialY w z = -c₂ * partialX lam z + c₁ * partialY lam z) ∧
        (partialY v z + partialX w z = c₁ * partialX lam z + c₂ * partialY lam z) ∧
        (partialY (fun y ↦ lam y * v y) z - partialX (fun y ↦ lam y * w y) z = 0)) ↔
    ∃ a₁ a₂ : ℝ, SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ lam := by
  classical
  let Λ : ℂ → ℂ := fun z ↦ (lam z : ℂ)
  have hΛ_sm : ContDiff ℝ ∞ Λ := Complex.ofRealCLM.contDiff.comp hlam
  have hΛ_per : IsLatticePeriodic Γ Λ := hper.ofReal
  let mV (k : ℂ) : ℝ :=
    (c₁ * (2 * k.re * k.im) + c₂ * (k.im ^ 2 - k.re ^ 2)) / (k.re ^ 2 + k.im ^ 2)
  let mW (k : ℂ) : ℝ :=
    (c₁ * (k.re ^ 2 - k.im ^ 2) + c₂ * (2 * k.re * k.im)) / (k.re ^ 2 + k.im ^ 2)
  have hmV_even (k : ℂ) : mV (-k) = mV k := by dsimp only [mV]; simp
  have hmW_even (k : ℂ) : mW (-k) = mW k := by dsimp only [mW]; simp
  have hkern_rel (n k : ℂ) : n.im * mV k - n.re * mW k = fourierKillingKernel c₁ c₂ n k := by
    dsimp only [mV, mW]; rw [fourierKillingKernel_def]; ring
  have hden_pos {k : ℂ} (hk : k ≠ 0) : 0 < k.re ^ 2 + k.im ^ 2 := by
    have h := Complex.normSq_pos.mpr hk; rw [Complex.normSq_apply] at h; nlinarith
  have hdenC {k : ℂ} (hk : k ≠ 0) : (k.re : ℂ) ^ 2 + (k.im : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (hden_pos hk).ne'
  have hof_c {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) : Continuous (fun z ↦ (g z : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp hg).continuous
  have hsub_xy_coeff {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
      (hpf : IsLatticePeriodic Γ f) (hpg : IsLatticePeriodic Γ g) (n : dualLattice2Pi Γ) :
      fourierCoeffLattice Γ (fun z ↦ (partialX f z - partialY g z : ℂ)) n =
        Complex.I * ((n.1.re : ℂ) * fourierCoeffLattice Γ (fun z ↦ (f z : ℂ)) n -
          (n.1.im : ℂ) * fourierCoeffLattice Γ (fun z ↦ (g z : ℂ)) n) := by
    change fourierCoeffLattice Γ
      ((fun z ↦ (partialX f z : ℂ)) - (fun z ↦ (partialY g z : ℂ))) n = _
    rw [fourierCoeffLattice_sub (hof_c (contDiff_partialX hf)) (hof_c (contDiff_partialY hg)),
      fourierCoeffLattice_partialX (hf.of_le (by simp)) hpf n,
      fourierCoeffLattice_partialY (hg.of_le (by simp)) hpg n]; ring
  have hcr2_coeff {v w : ℂ → ℝ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
      (hpv : IsLatticePeriodic Γ v) (hpw : IsLatticePeriodic Γ w) (n : dualLattice2Pi Γ) :
      fourierCoeffLattice Γ (fun z ↦ (partialY v z + partialX w z : ℂ)) n =
        Complex.I * ((n.1.im : ℂ) * fourierCoeffLattice Γ (fun z ↦ (v z : ℂ)) n +
          (n.1.re : ℂ) * fourierCoeffLattice Γ (fun z ↦ (w z : ℂ)) n) := by
    change fourierCoeffLattice Γ
      ((fun z ↦ (partialY v z : ℂ)) + (fun z ↦ (partialX w z : ℂ))) n = _
    rw [fourierCoeffLattice_add (hof_c (contDiff_partialY hv)) (hof_c (contDiff_partialX hw)),
      fourierCoeffLattice_partialY (hv.of_le (by simp)) hpv n,
      fourierCoeffLattice_partialX (hw.of_le (by simp)) hpw n]; ring
  have hrhs_coeff (α β : ℝ) (n : dualLattice2Pi Γ) :
      fourierCoeffLattice Γ (fun z ↦ ((α * partialX lam z + β * partialY lam z : ℝ) : ℂ)) n =
        Complex.I * ((α * n.1.re + β * n.1.im : ℝ) : ℂ) * fourierCoeffLattice Γ Λ n := by
    rw [show (fun z ↦ ((α * partialX lam z + β * partialY lam z : ℝ) : ℂ)) =
          (α : ℂ) • (fun z ↦ (partialX lam z : ℂ)) +
            (β : ℂ) • (fun z ↦ (partialY lam z : ℂ)) from funext fun z ↦ by simp,
      fourierCoeffLattice_add ((hof_c (contDiff_partialX hlam)).const_smul _)
        ((hof_c (contDiff_partialY hlam)).const_smul _),
      fourierCoeffLattice_smul, fourierCoeffLattice_smul,
      fourierCoeffLattice_partialX (hlam.of_le (by simp)) hper n,
      fourierCoeffLattice_partialY (hlam.of_le (by simp)) hper n]; push_cast; ring
  have hdiv_coeff {v w : ℂ → ℝ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
      (hpv : IsLatticePeriodic Γ v) (hpw : IsLatticePeriodic Γ w) (n : dualLattice2Pi Γ) :
      fourierCoeffLattice Γ
          (fun z ↦ (partialY (fun y ↦ lam y * v y) z - partialX (fun y ↦ lam y * w y) z : ℂ)) n =
        Complex.I * ((n.1.im : ℂ) * fourierCoeffLattice Γ ((fun z ↦ (v z : ℂ)) * Λ) n -
          (n.1.re : ℂ) * fourierCoeffLattice Γ ((fun z ↦ (w z : ℂ)) * Λ) n) := by
    have hneg := congrArg Neg.neg
      (hsub_xy_coeff (hlam.mul hw) (hlam.mul hv) (hper.fun_mul hpw) (hper.fun_mul hpv) n)
    rw [← fourierCoeffLattice_neg Γ _] at hneg
    rw [show (fun z ↦ (partialY (fun y ↦ lam y * v y) z -
            partialX (fun y ↦ lam y * w y) z : ℂ)) =
          -(fun z ↦ (partialX (fun y ↦ lam y * w y) z -
            partialY (fun y ↦ lam y * v y) z : ℂ)) from funext fun z ↦ by simp,
      hneg,
      show (fun z ↦ ((lam z * v z : ℝ) : ℂ)) = (fun z ↦ (v z : ℂ)) * Λ from
        funext fun z ↦ by simp [Λ, mul_comm],
      show (fun z ↦ ((lam z * w z : ℝ) : ℂ)) = (fun z ↦ (w z : ℂ)) * Λ from
        funext fun z ↦ by simp [Λ, mul_comm] ]
    ring
  constructor
  · rintro ⟨v, w, hv_sm, hw_sm, hv_per, hw_per, hsys⟩
    let V : ℂ → ℂ := fun z ↦ (v z : ℂ); let W : ℂ → ℂ := fun z ↦ (w z : ℂ)
    have hV_sm : ContDiff ℝ ∞ V := Complex.ofRealCLM.contDiff.comp hv_sm
    have hW_sm : ContDiff ℝ ∞ W := Complex.ofRealCLM.contDiff.comp hw_sm
    have h0_im (f : ℂ → ℝ) :
        fourierCoeffLattice Γ (fun z ↦ (f z : ℂ)) 0 =
          ((fourierCoeffLattice Γ (fun z ↦ (f z : ℂ)) 0).re : ℂ) :=
      Complex.ext rfl (Complex.conj_eq_iff_im.mp
        (by simpa using (fourierCoeffLattice_neg_ofReal Γ f 0).symm))
    have hVW_coeff (k : {k : dualLattice2Pi Γ // k ≠ 0}) :
        fourierCoeffLattice Γ V k.1.1 = (mV k.1.1 : ℂ) * fourierCoeffLattice Γ Λ k.1.1 ∧
        fourierCoeffLattice Γ W k.1.1 = (mW k.1.1 : ℂ) * fourierCoeffLattice Γ Λ k.1.1 := by
      have hc1 : fourierCoeffLattice Γ (fun z ↦ (partialX v z - partialY w z : ℂ)) k.1 =
          fourierCoeffLattice Γ (fun z ↦ ((-c₂ * partialX lam z + c₁ * partialY lam z : ℝ) : ℂ))
            k.1 := by
        congr 1; funext z; exact_mod_cast (hsys z).1
      have hc2 : fourierCoeffLattice Γ (fun z ↦ (partialY v z + partialX w z : ℂ)) k.1 =
          fourierCoeffLattice Γ (fun z ↦ ((c₁ * partialX lam z + c₂ * partialY lam z : ℝ) : ℂ))
            k.1 := by
        congr 1; funext z; exact_mod_cast (hsys z).2.1
      rw [hsub_xy_coeff hv_sm hw_sm hv_per hw_per k.1, hrhs_coeff (-c₂) c₁ k.1, mul_assoc] at hc1
      rw [hcr2_coeff hv_sm hw_sm hv_per hw_per k.1, hrhs_coeff c₁ c₂ k.1, mul_assoc] at hc2
      have he1 := mul_left_cancel₀ Complex.I_ne_zero hc1
      have he2 := mul_left_cancel₀ Complex.I_ne_zero hc2
      push_cast at he1 he2
      have hkne : (k.1 : ℂ) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr k.2
      refine ⟨?_, ?_⟩ <;>
        (dsimp only [mV, mW, V, W]; push_cast
         apply mul_left_cancel₀ (hdenC hkne); field_simp [hdenC hkne])
      · linear_combination (k.1.1.re : ℂ) * he1 + (k.1.1.im : ℂ) * he2
      · linear_combination -(k.1.1.im : ℂ) * he1 + (k.1.1.re : ℂ) * he2
    refine ⟨(fourierCoeffLattice Γ W 0).re, -(fourierCoeffLattice Γ V 0).re,
      (satisfiesFourierKillingSystem_def _ _ _ _ _ _).mpr fun n ↦ ?_⟩
    have h0fn : (fun z ↦ (partialY (fun y ↦ lam y * v y) z -
        partialX (fun y ↦ lam y * w y) z : ℂ)) = 0 :=
      funext fun z ↦ by simp only [Pi.zero_apply]; exact_mod_cast (hsys z).2.2
    have hc3 := congrArg (fun g ↦ fourierCoeffLattice Γ g n) h0fn
    rw [hdiv_coeff hv_sm hw_sm hv_per hw_per n, fourierCoeffLattice_zero] at hc3
    have hconv0 : (n.1.im : ℂ) * fourierCoeffLattice Γ (V * Λ) n -
        (n.1.re : ℂ) * fourierCoeffLattice Γ (W * Λ) n = 0 :=
      mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hc3)
    let g : dualLattice2Pi Γ → ℂ := fun k ↦
      ((n.1.im : ℂ) * fourierCoeffLattice Γ V k - (n.1.re : ℂ) * fourierCoeffLattice Γ W k) *
        fourierCoeffLattice Γ Λ ((n : ℂ) - (k : ℂ))
    have hg_sum : HasSum g 0 := by
      rw [← hconv0]
      exact (((hasSum_fourierCoeffLattice_mul hV_sm.continuous hΛ_sm.continuous hv_per.ofReal
        hΛ_per n).mul_left (n.1.im : ℂ)).sub
        ((hasSum_fourierCoeffLattice_mul hW_sm.continuous hΛ_sm.continuous hw_per.ofReal
          hΛ_per n).mul_left (n.1.re : ℂ))).congr_fun fun k ↦ by dsimp only [g]; ring
    have hg0 : g 0 = -((((fourierCoeffLattice Γ W 0).re * n.1.re +
        -(fourierCoeffLattice Γ V 0).re * n.1.im : ℝ) : ℂ) * fourierCoeffLattice Γ Λ n.1) := by
      dsimp only [g, V, W]; simp only [Submodule.coe_zero, sub_zero]
      rw [h0_im v, h0_im w]; simp only [Complex.ofReal_re]; push_cast; ring
    have h0sum : HasSum (fun k : dualLattice2Pi Γ ↦ if k = 0 then g 0 else 0) (g 0) :=
      hasSum_ite_eq (0 : dualLattice2Pi Γ) (g 0)
    have hg_sub := hg_sum.sub h0sum
    have hupd_eq : (fun k : dualLattice2Pi Γ ↦ g k - if k = 0 then g 0 else 0) =
        Function.update g 0 0 := funext fun k ↦ by by_cases hk : k = 0 <;> simp [hk]
    rw [hupd_eq, zero_sub, hg0, neg_neg] at hg_sub
    refine ((hasSum_subtype_iff_of_support_subset (s := {k : dualLattice2Pi Γ | k ≠ 0})
      fun k hk ↦ by
        by_contra hk0; simp only [Set.mem_ofPred_eq, not_not] at hk0
        exact hk (by simp [hk0])).mpr hg_sub).congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, Function.update_of_ne k.2, g]
    rw [(hVW_coeff k).1, (hVW_coeff k).2, ← hkern_rel n.1 k.1.1, ofReal_sub, ofReal_mul,
      ofReal_mul]; ring
  · rintro ⟨a₁, a₂, hsys⟩
    rw [satisfiesFourierKillingSystem_def] at hsys
    let cV : dualLattice2Pi Γ → ℂ := fun k ↦
      if k = 0 then ((-a₂ : ℝ) : ℂ) else (mV k.1 : ℂ) * fourierCoeffLattice Γ Λ k.1
    let cW : dualLattice2Pi Γ → ℂ := fun k ↦
      if k = 0 then ((a₁ : ℝ) : ℂ) else (mW k.1 : ℂ) * fourierCoeffLattice Γ Λ k.1
    have hm_bound (α β : ℝ) {k : ℂ} (hk : k ≠ 0) :
        |(α * (2 * k.re * k.im) + β * (k.im ^ 2 - k.re ^ 2)) / (k.re ^ 2 + k.im ^ 2)| ≤
          |α| + |β| := by
      have hd := hden_pos hk
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
      have h1 : |2 * k.re * k.im| ≤ k.re ^ 2 + k.im ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (k.re - k.im), sq_nonneg (k.re + k.im)]
      have h2 : |k.im ^ 2 - k.re ^ 2| ≤ k.re ^ 2 + k.im ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg k.re, sq_nonneg k.im]
      calc |α * (2 * k.re * k.im) + β * (k.im ^ 2 - k.re ^ 2)|
          ≤ |α| * |2 * k.re * k.im| + |β| * |k.im ^ 2 - k.re ^ 2| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul α, abs_mul β])
        _ ≤ (|α| + |β|) * (k.re ^ 2 + k.im ^ 2) := by nlinarith [abs_nonneg α, abs_nonneg β]
    have hmW_le {k : ℂ} (hk : k ≠ 0) : |mW k| ≤ |c₁| + |c₂| := by
      have h := hm_bound c₂ (-c₁) hk; rw [abs_neg] at h
      exact le_of_eq_of_le (by dsimp only [mW]; congr 1; ring) (h.trans_eq (add_comm _ _))
    have synth_real (c : dualLattice2Pi Γ → ℂ) (m : ℂ → ℝ) (c₀ : ℝ)
        (hcdef : ∀ k : dualLattice2Pi Γ,
          c k = if k = 0 then (c₀ : ℂ) else (m k.1 : ℂ) * fourierCoeffLattice Γ Λ k.1)
        (hm_le : ∀ {k : ℂ}, k ≠ 0 → |m k| ≤ |c₁| + |c₂|)
        (hmev : ∀ z, m (-z) = m z) :
        ∃ (f : ℂ → ℝ), ContDiff ℝ ∞ f ∧ IsLatticePeriodic Γ f ∧
          (fun z ↦ (f z : ℂ)) = latticeFourierSeries Γ c ∧
          ∀ n : dualLattice2Pi Γ, fourierCoeffLattice Γ (latticeFourierSeries Γ c) n = c n := by
      have hc_sum (N : ℕ) : Summable (fun k : dualLattice2Pi Γ ↦ ‖c k‖ * ‖(k : ℂ)‖ ^ N) := by
        have h0 := (summable_pow_mul_norm_fourierCoeffLattice hΛ_sm hΛ_per N).mul_left (|c₁| + |c₂|)
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
          (h0.add (hasSum_ite_eq (0 : dualLattice2Pi Γ) ‖c 0‖).summable)
        by_cases hk : k = 0
        · subst hk; simp only [Submodule.coe_zero, norm_zero, ↓reduceIte]
          cases N with
          | zero => simp only [pow_zero, mul_one]; exact le_add_of_nonneg_left (by positivity)
          | succ n => simp only [zero_pow (Nat.succ_ne_zero n), mul_zero]; positivity
        · simp only [hk, ↓reduceIte, add_zero, hcdef k, norm_mul,
            Complex.norm_real, Real.norm_eq_abs]
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hm_le (ZeroMemClass.coe_eq_zero.not.mpr hk))
              (norm_nonneg (fourierCoeffLattice Γ Λ k.1))) (pow_nonneg (norm_nonneg (k : ℂ)) N)
          linarith [show (|c₁| + |c₂|) * ‖fourierCoeffLattice Γ Λ k.1‖ * ‖(k : ℂ)‖ ^ N =
            (|c₁| + |c₂|) * (‖(k : ℂ)‖ ^ N * ‖fourierCoeffLattice Γ Λ k.1‖) by ring]
      obtain ⟨hfs_sm, hfs_per, hfs_coeff⟩ := smooth_synthesis_of_summable hc_sum
      have hc_par (k : dualLattice2Pi Γ) : c (-k) = conj (c k) := by
        rw [hcdef, hcdef]; by_cases hk : k = 0
        · subst hk; simp
        · dsimp only [Λ]; simp only [hk, neg_ne_zero.mpr hk, ↓reduceIte, Submodule.coe_neg,
            hmev, map_mul, conj_ofReal, fourierCoeffLattice_neg_ofReal]
      exact ⟨fun z ↦ (latticeFourierSeries Γ c z).re, Complex.reCLM.contDiff.comp hfs_sm,
        isLatticePeriodic_iff.mpr fun γ hγ z ↦
          congrArg Complex.re ((isLatticePeriodic_iff.mp hfs_per) γ hγ z),
        funext fun z ↦ Complex.ext rfl (im_latticeFourierSeries_eq_zero hc_par z).symm, hfs_coeff⟩
    obtain ⟨v, hv_sm, hv_per, hv_coe, hVs_coeff⟩ := synth_real cV mV (-a₂) (fun _ ↦ rfl)
      (fun hk ↦ hm_bound c₁ c₂ hk) hmV_even
    obtain ⟨w, hw_sm, hw_per, hw_coe, hWs_coeff⟩ := synth_real cW mW a₁ (fun _ ↦ rfl)
      (fun hk ↦ hmW_le hk) hmW_even
    have hcr_coeff_eq {f1 : ℂ → ℂ} {α β : ℝ}
        (hf1 : Continuous f1) (hp1 : IsLatticePeriodic Γ f1)
        (h_eq : ∀ n : dualLattice2Pi Γ,
          fourierCoeffLattice Γ f1 n =
            Complex.I * ((α * n.1.re + β * n.1.im : ℝ) : ℂ) * fourierCoeffLattice Γ Λ n) :
        f1 = fun z ↦ ((α * partialX lam z + β * partialY lam z : ℝ) : ℂ) := by
      refine eq_of_fourierCoeffLattice_eq (Γ := Γ) hf1
        (hof_c ((contDiff_const.mul (contDiff_partialX hlam)).add
          (contDiff_const.mul (contDiff_partialY hlam))))
        hp1 (((hper.partialX.const_smul α).fun_add (hper.partialY.const_smul β)).ofReal) fun n ↦ ?_
      rw [h_eq n, hrhs_coeff α β n]
    have hcr_step {n : dualLattice2Pi Γ} (hn : n ≠ 0) :
        ((n.1.re : ℂ) * (mV n.1 : ℂ) - (n.1.im : ℂ) * (mW n.1 : ℂ) =
          ((-c₂ * n.1.re + c₁ * n.1.im : ℝ) : ℂ)) ∧
        ((n.1.im : ℂ) * (mV n.1 : ℂ) + (n.1.re : ℂ) * (mW n.1 : ℂ) =
          ((c₁ * n.1.re + c₂ * n.1.im : ℝ) : ℂ)) := by
      have hnne : (n : ℂ) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr hn
      refine ⟨?_, ?_⟩ <;>
        (simp only [mV, mW, ofReal_div, ofReal_add, ofReal_pow];
         apply mul_left_cancel₀ (hdenC hnne); field_simp [hdenC hnne]; push_cast; ring)
    have hper_sub {f₁ f₂ : ℂ → ℂ} (h₁ : IsLatticePeriodic Γ f₁) (h₂ : IsLatticePeriodic Γ f₂) :
        IsLatticePeriodic Γ (f₁ - f₂) :=
      isLatticePeriodic_iff.mpr fun γ hγ z ↦ by
        simp [Pi.sub_apply, (isLatticePeriodic_iff.mp h₁) γ hγ z,
          (isLatticePeriodic_iff.mp h₂) γ hγ z]
    have heq_cr1 : (fun z ↦ (partialX v z : ℂ)) - (fun z ↦ (partialY w z : ℂ)) =
        fun z ↦ ((-c₂ * partialX lam z + c₁ * partialY lam z : ℝ) : ℂ) := by
      refine hcr_coeff_eq ((hof_c (contDiff_partialX hv_sm)).sub (hof_c (contDiff_partialY hw_sm)))
        (hper_sub hv_per.partialX.ofReal hw_per.partialY.ofReal) fun n ↦ ?_
      change fourierCoeffLattice Γ (fun z ↦ (partialX v z - partialY w z : ℂ)) n = _
      rw [hsub_xy_coeff hv_sm hw_sm hv_per hw_per n, hv_coe, hw_coe, hVs_coeff n, hWs_coeff n]
      by_cases hn : n = 0
      · subst hn; simp
      · simp only [cV, cW, hn, ↓reduceIte]; linear_combination
          Complex.I * fourierCoeffLattice Γ Λ n.1 * (hcr_step hn).1
    have heq_cr2 : (fun z ↦ (partialY v z : ℂ)) + (fun z ↦ (partialX w z : ℂ)) =
        fun z ↦ ((c₁ * partialX lam z + c₂ * partialY lam z : ℝ) : ℂ) := by
      refine hcr_coeff_eq ((hof_c (contDiff_partialY hv_sm)).add (hof_c (contDiff_partialX hw_sm)))
        (hv_per.partialY.ofReal.fun_add hw_per.partialX.ofReal) fun n ↦ ?_
      change fourierCoeffLattice Γ (fun z ↦ (partialY v z + partialX w z : ℂ)) n = _
      rw [hcr2_coeff hv_sm hw_sm hv_per hw_per n, hv_coe, hw_coe, hVs_coeff n, hWs_coeff n]
      by_cases hn : n = 0
      · subst hn; simp
      · simp only [cV, cW, hn, ↓reduceIte]; linear_combination
          Complex.I * fourierCoeffLattice Γ Λ n.1 * (hcr_step hn).2
    have heq_cr3 : (fun z ↦ (partialY (fun y ↦ lam y * v y) z : ℂ)) -
          (fun z ↦ (partialX (fun y ↦ lam y * w y) z : ℂ)) = 0 := by
      refine eq_zero_of_fourierCoeffLattice_eq_zero (Γ := Γ)
        ((hof_c (contDiff_partialY (hlam.mul hv_sm))).sub
          (hof_c (contDiff_partialX (hlam.mul hw_sm))))
        (hper_sub (hper.fun_mul hv_per).partialY.ofReal
          (hper.fun_mul hw_per).partialX.ofReal) fun n ↦ ?_
      change fourierCoeffLattice Γ
        (fun z ↦ (partialY (fun y ↦ lam y * v y) z - partialX (fun y ↦ lam y * w y) z : ℂ)) n = 0
      rw [hdiv_coeff hv_sm hw_sm hv_per hw_per n]
      let g : dualLattice2Pi Γ → ℂ := fun k ↦
        ((n.1.im : ℂ) * cV k - (n.1.re : ℂ) * cW k) * fourierCoeffLattice Γ Λ ((n : ℂ) - (k : ℂ))
      have hg_sum : HasSum g ((n.1.im : ℂ) * fourierCoeffLattice Γ ((fun z ↦ (v z : ℂ)) * Λ) n -
          (n.1.re : ℂ) * fourierCoeffLattice Γ ((fun z ↦ (w z : ℂ)) * Λ) n) :=
        (((hasSum_fourierCoeffLattice_mul (hof_c hv_sm) hΛ_sm.continuous
          hv_per.ofReal hΛ_per n).mul_left (n.1.im : ℂ)).sub
          ((hasSum_fourierCoeffLattice_mul (hof_c hw_sm) hΛ_sm.continuous
            hw_per.ofReal hΛ_per n).mul_left (n.1.re : ℂ))).congr_fun fun k ↦ by
          dsimp only [g]; rw [hv_coe, hw_coe, hVs_coeff k, hWs_coeff k]; ring
      have hg0 : g 0 =
          -((((a₁ * n.1.re + a₂ * n.1.im : ℝ) : ℂ) * fourierCoeffLattice Γ Λ n.1)) := by
        simp only [g, cV, cW, ↓reduceIte, Submodule.coe_zero, sub_zero]; push_cast; ring
      have hsub_tot : HasSum (Function.update g 0 0) (-g 0) := by
        rw [hg0, neg_neg]
        exact ((hasSum_subtype_iff_of_support_subset (s := {k : dualLattice2Pi Γ | k ≠ 0})
          fun k hk ↦ by_contra fun hk0 ↦ hk <| by
            simp only [Set.mem_ofPred_eq, not_not] at hk0; simp [hk0]).mp
          ((hsys n).congr_fun fun k ↦ by
            simp only [Function.comp_apply, Function.update_of_ne k.2, g, cV, cW, k.2, ↓reduceIte,
              ← hkern_rel n.1 k.1.1, ofReal_sub, ofReal_mul]; ring))
      have hg_sum2 : HasSum g 0 := by
        have hadd := hsub_tot.add (hasSum_ite_eq (0 : dualLattice2Pi Γ) (g 0))
        rw [neg_add_cancel] at hadd
        exact hadd.congr_fun fun k ↦ by by_cases hk : k = 0 <;> simp [hk]
      linear_combination Complex.I * hg_sum.unique hg_sum2
    exact ⟨v, w, hv_sm, hw_sm, hv_per, hw_per, fun z ↦
      ⟨Complex.ofReal_injective (by simpa using congrFun heq_cr1 z),
       Complex.ofReal_injective (by simpa using congrFun heq_cr2 z),
       Complex.ofReal_injective (by simpa using congrFun heq_cr3 z)⟩⟩

/-- Spectral characterization of third-rank Killing tensor fields on a two-dimensional isothermal
Riemannian torus: `(ℂ / Γ, λ |dz|²)` admits a non-zero rank-`3` Killing tensor field if and only
if there exist real constants `a₁, a₂, c₁, c₂` with `(c₁, c₂) ≠ (0, 0)` solving the quadratic
Fourier Killing system for `λ`. -/
theorem theorem_1_1 (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hpos : ∀ z, 0 < lam z)
    (hper : IsLatticePeriodic Γ lam) :
    (∃ F : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalRiemannianTorus Γ hlam hpos hper) 3,
      IsKillingTensor F ∧ F ≠ 0) ↔
    ∃ a₁ a₂ c₁ c₂ : ℝ, (c₁, c₂) ≠ (0, 0) ∧
      SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ lam := by
  rw [proposition_2_1 Γ hlam hpos hper]; constructor
  · rintro ⟨c₁, c₂, u, hu, hc, hux, huy, heq⟩
    obtain ⟨a₁, a₂, hsys⟩ := (exists_fourierKilling_of_vw_iff Γ hlam hper c₁ c₂).mp
      ((exists_vw_of_tracelessHessian_iff Γ hlam hpos hper c₁ c₂).mp ⟨u, hu, hux, huy, heq⟩)
    exact ⟨a₁, a₂, c₁, c₂, hc, hsys⟩
  · rintro ⟨a₁, a₂, c₁, c₂, hc, hsys⟩
    obtain ⟨u, hu, hux, huy, heq⟩ := (exists_vw_of_tracelessHessian_iff Γ hlam hpos hper c₁ c₂).mpr
      ((exists_fourierKilling_of_vw_iff Γ hlam hper c₁ c₂).mpr ⟨a₁, a₂, hsys⟩)
    exact ⟨c₁, c₂, u, hu, hc, hux, huy, heq⟩

/-- Nonlocal pseudodifferential characterization of third-rank Killing tensor fields on a
two-dimensional isothermal Riemannian torus: `(ℂ / Γ, λ |dz|²)` admits a non-zero rank-`3`
Killing tensor field if and only if there exist `a, c ∈ ℂ` with `c ≠ 0` solving the nonlocal
Wirtinger Killing equation for `λ`. -/
theorem theorem_1_1_pseudodiff (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hpos : ∀ z, 0 < lam z)
    (hper : IsLatticePeriodic Γ lam) :
    (∃ F : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalRiemannianTorus Γ hlam hpos hper) 3,
      IsKillingTensor F ∧ F ≠ 0) ↔
    ∃ a c : ℂ, c ≠ 0 ∧ SatisfiesPseudodiffKillingEq Γ a c lam := by
  rw [theorem_1_1 Γ hlam hpos hper]; constructor
  · rintro ⟨a₁, a₂, c₁, c₂, hc, hsys⟩
    exact ⟨((a₁ : ℂ) + Complex.I * a₂) / 4, (c₁ : ℂ) + Complex.I * c₂,
      fun h0 ↦ hc (Prod.ext (by simpa using congrArg Complex.re h0)
        (by simpa using congrArg Complex.im h0)),
      (satisfiesPseudodiffKillingEq_iff_satisfiesFourierKillingSystem
        (hlam.of_le (by simp)) hper a₁ a₂ c₁ c₂).mpr hsys⟩
  · rintro ⟨a, c, hc, hpseud⟩
    refine ⟨4 * a.re, 4 * a.im, c.re, c.im,
      fun h0 ↦ hc (Complex.ext (Prod.mk.inj h0).1 (Prod.mk.inj h0).2),
      (satisfiesPseudodiffKillingEq_iff_satisfiesFourierKillingSystem
        (hlam.of_le (by simp)) hper (4 * a.re) (4 * a.im) c.re c.im).mp ?_⟩
    have ha_eq : (((4 * a.re : ℝ) : ℂ) + Complex.I * ((4 * a.im : ℝ) : ℂ)) / 4 = a := by
      apply Complex.ext <;> simp [div_eq_mul_inv] <;> ring
    have hc_eq : (c.re : ℂ) + Complex.I * (c.im : ℂ) = c := by
      rw [mul_comm Complex.I, Complex.re_add_im]
    rwa [ha_eq, hc_eq]
/-! ### Part 4: Geometric Killing vector field corollaries and non-vacuity witness -/
/-- Geometric Killing vector field corollary (Fourier-system form): if a smooth positive
`Γ`-periodic conformal factor `λ` and its non-zero constant shift `λ + λ₀` both solve the
quadratic Fourier Killing system with the same parameters `(a₁, a₂, c₁, c₂)` and `(c₁, c₂) ≠ 0`,
then the isothermal Riemannian torus `(ℂ / Γ, λ |dz|²)` admits a non-zero Killing vector field. -/
theorem exists_nonzero_killingField_of_shifted_killing_eq (Γ : Submodule ℤ ℂ)
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam)
    (hpos : ∀ z, 0 < lam z) (hper : IsLatticePeriodic Γ lam) {a₁ a₂ c₁ c₂ : ℝ}
    (hc : (c₁, c₂) ≠ (0, 0)) (hsol : SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ lam)
    {lam₀ : ℝ} (hlam₀ : lam₀ ≠ 0)
    (hshift : SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ (fun z ↦ lam z + lam₀)) :
    ∃ X : Π y : IsothermalRiemannianTorus Γ hlam hpos hper, TangentSpace 𝓘(ℝ, ℂ) y,
      IsKillingField 𝓘(ℝ, ℂ) X ∧ X ≠ 0 :=
  exists_nonzero_killingField_of_isOneDimensionalPeriodic
    (theorem_1_2 Γ hlam hper hc hsol hlam₀ hshift)
/-- Geometric Killing vector field corollary (pseudodifferential form): if a smooth positive
`Γ`-periodic conformal factor `λ` and its non-zero constant shift `λ + λ₀` both solve the
nonlocal Wirtinger Killing equation with the same parameters `(a, c)` and `c ≠ 0`, then the
isothermal Riemannian torus `(ℂ / Γ, λ |dz|²)` admits a non-zero Killing vector field. -/
theorem exists_nonzero_killingField_of_shifted_pseudodiff_eq (Γ : Submodule ℤ ℂ)
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam)
    (hpos : ∀ z, 0 < lam z) (hper : IsLatticePeriodic Γ lam) {a c : ℂ} (hc : c ≠ 0)
    (hsol : SatisfiesPseudodiffKillingEq Γ a c lam) {lam₀ : ℝ} (hlam₀ : lam₀ ≠ 0)
    (hshift : SatisfiesPseudodiffKillingEq Γ a c (fun z ↦ lam z + lam₀)) :
    ∃ X : Π y : IsothermalRiemannianTorus Γ hlam hpos hper, TangentSpace 𝓘(ℝ, ℂ) y,
      IsKillingField 𝓘(ℝ, ℂ) X ∧ X ≠ 0 :=
  exists_nonzero_killingField_of_isOneDimensionalPeriodic
    (theorem_1_2_pseudodiff Γ hlam hper hc hsol hlam₀ hshift)
/-- Non-vacuity witness on a non-flat isothermal torus: for `Γ = 2π ℤ ⊕ 2π i ℤ` and
`λ(x + i y) = 2 + cos x`, the hypotheses of the traceless Hessian characterization, the
third-rank Killing tensor characterizations, and the shift-rigidity theorem are jointly
inhabited. -/
theorem nonvacuity_isothermalTorus_witness :
    let b := Complex.basisOneI.unitsSMul fun _ ↦ Units.mk0 (2 * Real.pi) (by positivity)
    let Γ : Submodule ℤ ℂ := Submodule.span ℤ (Set.range b)
    let lam : ℂ → ℝ := fun z ↦ 2 + Real.cos z.re
    ∃ (hlam : ContDiff ℝ ∞ lam) (hpos : ∀ z, 0 < lam z) (hper : IsLatticePeriodic Γ lam),
      IsOneDimensionalPeriodic Γ lam ∧
      (¬ ∃ r : ℝ, ∀ z, lam z = r) ∧
      (∃ a₁ a₂ c₁ c₂ : ℝ, (c₁, c₂) ≠ (0, 0) ∧
        SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ lam ∧
        SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ (fun z ↦ lam z + 1)) ∧
      (∃ a c : ℂ, c ≠ 0 ∧
        SatisfiesPseudodiffKillingEq Γ a c lam ∧
        SatisfiesPseudodiffKillingEq Γ a c (fun z ↦ lam z + 1)) ∧
      (∃ (c₁ c₂ : ℝ) (u : ℂ → ℝ) (hu : ContDiff ℝ ∞ u), (c₁, c₂) ≠ (0, 0) ∧
        IsLatticePeriodic Γ (partialX u) ∧ IsLatticePeriodic Γ (partialY u) ∧
        tracelessHessianPlane (hlam := hlam) (hpos := hpos) hu =
          sourceTensorTc hlam hpos c₁ c₂) ∧
      (∃ F : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalRiemannianTorus Γ hlam hpos hper) 3,
        IsKillingTensor F ∧ F ≠ 0) ∧
      (∃ X : Π y : IsothermalRiemannianTorus Γ hlam hpos hper, TangentSpace 𝓘(ℝ, ℂ) y,
        IsKillingField 𝓘(ℝ, ℂ) X ∧ X ≠ 0) := by
  intro b Γ lam
  have hlam : ContDiff ℝ ∞ lam := contDiff_const.add (Real.contDiff_cos.comp Complex.reCLM.contDiff)
  have hpos : ∀ z, 0 < lam z := fun z ↦ by dsimp only [lam]; linarith [Real.neg_one_le_cos z.re]
  have hper : IsLatticePeriodic Γ lam := isLatticePeriodic_iff.mpr fun γ hγ z ↦ by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, γ.re = m * (2 * Real.pi) := by
      refine Submodule.span_induction (fun x hx ↦ ?_) ⟨0, by simp⟩
        (fun _ _ _ _ ⟨mx, hmx⟩ ⟨my, hmy⟩ ↦ ⟨mx + my, by simp [hmx, hmy]; ring⟩)
        (fun a _ _ ⟨mx, hmx⟩ ↦ ⟨a * mx, by simp [zsmul_eq_mul, hmx]; ring⟩) hγ
      rcases hx with ⟨i, rfl⟩; refine ⟨if i = 0 then 1 else 0, ?_⟩
      fin_cases i <;> simp [b, Complex.basisOneI, Module.Basis.unitsSMul_apply,
        Units.smul_def, Complex.real_smul]
    dsimp only [lam]; rw [Complex.add_re, hm, Real.cos_add_int_mul_two_pi]
  have h1D : IsOneDimensionalPeriodic Γ lam := isOneDimensionalPeriodic_iff.mpr
    ⟨hper, fun t ↦ 2 + Real.cos t, 1, 0, contDiff_const.add Real.contDiff_cos,
      fun _ ↦ by simp [lam]⟩
  have hnonconst : ¬ ∃ r : ℝ, ∀ z, lam z = r := by
    rintro ⟨r, hr⟩
    have h0 := hr 0; have hpi := hr (Real.pi : ℂ)
    simp only [lam, Complex.zero_re, Real.cos_zero, Complex.ofReal_re, Real.cos_pi] at h0 hpi
    linarith
  have hsol_const_im (f : ℂ → ℝ) (hf_sm : ContDiff ℝ ∞ f) (hf_per : IsLatticePeriodic Γ f)
      (hf_y : ∀ z (t : ℝ), f (z + t • Complex.I) = f z) :
      SatisfiesFourierKillingSystem Γ 0 0 0 1 f := by
    set F : ℂ → ℂ := fun z ↦ (f z : ℂ)
    have hF_sm : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hf_sm
    have hF_per : IsLatticePeriodic Γ F := hf_per.ofReal
    have hfd0 (z : ℂ) : _root_.fderiv ℝ F z Complex.I = 0 := by
      have hf0 : HasFDerivAt F (_root_.fderiv ℝ F z) (z + (0 : ℝ) • Complex.I) := by
        simpa using (hF_sm.differentiable (by simp) z).hasFDerivAt
      have hd1 : HasDerivAt (fun t : ℝ ↦ F (z + t • Complex.I))
          (_root_.fderiv ℝ F z Complex.I) 0 := by
        simpa only [Function.comp_def, id_eq, one_smul] using
          hf0.comp_hasDerivAt (0 : ℝ)
            (((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add z)
      rw [show (fun t : ℝ ↦ F (z + t • Complex.I)) = fun _ ↦ F z from
        funext fun t ↦ by simp only [F, hf_y]] at hd1
      exact hd1.unique (hasDerivAt_const 0 (F z))
    have him0 (k : ℂ) (hk_mem : k ∈ dualLattice2Pi Γ) (hk : k.im ≠ 0) :
        fourierCoeffLattice Γ F k = 0 := by
      have hcf := fourierCoeffLattice_fderiv (hF_sm.of_le (by simp)) hF_per Complex.I hk_mem
      simp only [hfd0, Pi.zero_def.symm, fourierCoeffLattice_zero] at hcf
      have hinner : (⟪k, Complex.I⟫ : ℂ) ≠ 0 := by
        simpa [Complex.inner] using Complex.ofReal_ne_zero.mpr hk
      exact (mul_eq_zero.mp hcf.symm).resolve_left (mul_ne_zero Complex.I_ne_zero hinner)
    rw [satisfiesFourierKillingSystem_def]
    intro n
    have hterm (k : {k : dualLattice2Pi Γ // k ≠ 0}) :
        (fourierKillingKernel 0 1 n.1 k.1.1 : ℂ) *
          fourierCoeffLattice Γ F k.1.1 * fourierCoeffLattice Γ F (n.1 - k.1.1) = 0 := by
      by_cases hk : k.1.1.im = 0
      · by_cases hnk : (n.1 - k.1.1).im = 0
        · have hn : n.1.im = 0 := by
            have h := hnk; simp only [Complex.sub_im, hk, sub_zero] at h; exact h
          simp [fourierKillingKernel_def, hk, hn]
        · rw [him0 (n.1 - k.1.1) (Submodule.sub_mem _ n.2 k.1.2) hnk]; ring
      · rw [him0 k.1.1 k.1.2 hk]; ring
    simp [F, hterm]
  have hsys0 := hsol_const_im lam hlam hper fun z t ↦ by simp [lam, Complex.real_smul]
  have hper1 : IsLatticePeriodic Γ (fun z ↦ lam z + 1) :=
    hper.fun_add (isLatticePeriodic_const Γ 1)
  have hlam1 : ContDiff ℝ ∞ (fun z ↦ lam z + 1) := hlam.add contDiff_const
  have hsys1 := hsol_const_im (fun z ↦ lam z + 1) hlam1 hper1 fun z t ↦ by
    simp [lam, Complex.real_smul]
  have hpseud0 : SatisfiesPseudodiffKillingEq Γ 0 Complex.I lam := by
    simpa using (satisfiesPseudodiffKillingEq_iff_satisfiesFourierKillingSystem
      (hlam.of_le (by simp)) hper 0 0 0 1).mpr hsys0
  have hpseud1 : SatisfiesPseudodiffKillingEq Γ 0 Complex.I (fun z ↦ lam z + 1) := by
    simpa using (satisfiesPseudodiffKillingEq_iff_satisfiesFourierKillingSystem
      (hlam1.of_le (by simp)) hper1 0 0 0 1).mpr hsys1
  obtain ⟨F, hKF, hFne, _⟩ :=
    exists_reducible_rank3_killingTensor_of_isOneDimensionalPeriodic (hper := hper) h1D
  exact ⟨hlam, hpos, hper, h1D, hnonconst, ⟨0, 0, 0, 1, by simp, hsys0, hsys1⟩,
    ⟨0, Complex.I, Complex.I_ne_zero, hpseud0, hpseud1⟩,
    (proposition_2_1 Γ hlam hpos hper).mp ⟨F, hKF, hFne⟩, ⟨F, hKF, hFne⟩,
    exists_nonzero_killingField_of_isOneDimensionalPeriodic (hper := hper) h1D⟩
end Papers.arxiv_2011_09603
