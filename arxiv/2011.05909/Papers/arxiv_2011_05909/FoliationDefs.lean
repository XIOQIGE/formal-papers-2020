module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Chen, "Directed harmonic currents
   near non-hyperbolic linearized singularities", arXiv:2011.05909v1,
   https://arxiv.org/abs/2011.05909, DOI: https://doi.org/10.1017/etds.2022.46. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Foliation Definitions, Holomorphic Vector Fields, and Singularity Regimes

Foundational definitions and basic results formalized under standard Lean axioms for singular
holomorphic foliations on open domains in `ℂ²`, holomorphic vector fields near the origin, and
eigenvalue-ratio regimes (hyperbolic, non-hyperbolic, Poincaré, Siegel, resonances, and small
divisors), corresponding to `lelong.tex`, Sections 1–3.
-/

public section

open Filter Function Metric Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2011_05909

/-! ### 1. Ambient `ℂ²` Carrier, Bidiscs, Separatrices, and Slit Domains -/

/-- Ambient complex Euclidean plane `ℂ² = EuclideanSpace ℂ (Fin 2)`. -/
abbrev AmbientSpace : Type := EuclideanSpace ℂ (Fin 2)

/-- Pair constructor `(z, w) ∈ ℂ²` on `AmbientSpace`. -/
@[expose] def mkVec2 (z w : ℂ) : AmbientSpace := WithLp.toLp 2 ![z, w]
lemma mkVec2_def : mkVec2 = fun z w : ℂ ↦ WithLp.toLp 2 ![z, w] := by rfl

/-- First complex coordinate `z` of a point in `AmbientSpace`. -/
@[expose] def zCoord (p : AmbientSpace) : ℂ := p 0
lemma zCoord_def : zCoord = fun p : AmbientSpace ↦ p 0 := by rfl

/-- Second complex coordinate `w` of a point in `AmbientSpace`. -/
@[expose] def wCoord (p : AmbientSpace) : ℂ := p 1
lemma wCoord_def : wCoord = fun p : AmbientSpace ↦ p 1 := by rfl

/-- Continuous `ℂ`-linear projection onto the first coordinate of `AmbientSpace`. -/
noncomputable def zCoordCLM : AmbientSpace →L[ℂ] ℂ := EuclideanSpace.proj 0
lemma zCoordCLM_def : zCoordCLM = EuclideanSpace.proj 0 := by rfl

/-- Continuous `ℂ`-linear projection onto the second coordinate of `AmbientSpace`. -/
noncomputable def wCoordCLM : AmbientSpace →L[ℂ] ℂ := EuclideanSpace.proj 1
lemma wCoordCLM_def : wCoordCLM = EuclideanSpace.proj 1 := by rfl

@[simp, grind =] lemma zCoordCLM_apply (p : AmbientSpace) : zCoordCLM p = zCoord p := by rfl
@[simp, grind =] lemma wCoordCLM_apply (p : AmbientSpace) : wCoordCLM p = wCoord p := by rfl
@[scoped ext] theorem ambientSpace_ext {p q : AmbientSpace} (hz : zCoord p = zCoord q)
    (hw : wCoord p = wCoord q) : p = q := by
  ext i; fin_cases i <;> assumption
@[simp, grind =] lemma zCoord_mkVec2 (z w : ℂ) : zCoord (mkVec2 z w) = z := by rfl
@[simp, grind =] lemma wCoord_mkVec2 (z w : ℂ) : wCoord (mkVec2 z w) = w := by rfl
@[simp, grind =] lemma mkVec2_zCoord_wCoord (p : AmbientSpace) :
    mkVec2 (zCoord p) (wCoord p) = p := ambientSpace_ext rfl rfl
@[simp, grind =] lemma zCoord_zero : zCoord 0 = 0 := by rfl
@[simp, grind =] lemma wCoord_zero : wCoord 0 = 0 := by rfl
@[simp, grind =] lemma zCoord_add (p q : AmbientSpace) :
    zCoord (p + q) = zCoord p + zCoord q := by rfl
@[simp, grind =] lemma wCoord_add (p q : AmbientSpace) :
    wCoord (p + q) = wCoord p + wCoord q := by rfl
@[simp, grind =] lemma zCoord_sub (p q : AmbientSpace) :
    zCoord (p - q) = zCoord p - zCoord q := by rfl
@[simp, grind =] lemma wCoord_sub (p q : AmbientSpace) :
    wCoord (p - q) = wCoord p - wCoord q := by rfl
@[simp, grind =] lemma zCoord_neg (p : AmbientSpace) : zCoord (-p) = -zCoord p := by rfl
@[simp, grind =] lemma wCoord_neg (p : AmbientSpace) : wCoord (-p) = -wCoord p := by rfl
@[simp, grind =] lemma zCoord_smul (c : ℂ) (p : AmbientSpace) :
    zCoord (c • p) = c * zCoord p := by rfl
@[simp, grind =] lemma wCoord_smul (c : ℂ) (p : AmbientSpace) :
    wCoord (c • p) = c * wCoord p := by rfl
@[simp, grind =] lemma mkVec2_zero_zero : mkVec2 0 0 = 0 := ambientSpace_ext rfl rfl
@[simp, grind =] lemma mkVec2_eq_zero_iff {z w : ℂ} : mkVec2 z w = 0 ↔ z = 0 ∧ w = 0 :=
  ⟨fun h ↦ ⟨by simpa using congrArg zCoord h, by simpa using congrArg wCoord h⟩,
   fun ⟨hz, hw⟩ ↦ by subst hz hw; exact mkVec2_zero_zero⟩

theorem norm_sq_ambientSpace (p : AmbientSpace) :
    ‖p‖ ^ 2 = ‖zCoord p‖ ^ 2 + ‖wCoord p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, zCoord, wCoord]
theorem norm_zCoord_le (p : AmbientSpace) : ‖zCoord p‖ ≤ ‖p‖ := PiLp.norm_apply_le p 0
theorem norm_wCoord_le (p : AmbientSpace) : ‖wCoord p‖ ≤ ‖p‖ := PiLp.norm_apply_le p 1
theorem norm_le_norm_zCoord_add_norm_wCoord (p : AmbientSpace) :
    ‖p‖ ≤ ‖zCoord p‖ + ‖wCoord p‖ := by
  rw [← sq_le_sq₀ (norm_nonneg p) (by positivity), norm_sq_ambientSpace]
  nlinarith [norm_nonneg (zCoord p), norm_nonneg (wCoord p)]

/-- Continuous `ℂ`-linear equivalence identifying `ℂ × ℂ` with `AmbientSpace`. -/
@[expose] noncomputable def prodCLE : (ℂ × ℂ) ≃L[ℂ] AmbientSpace :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q ↦ mkVec2 q.1 q.2
      map_add' := fun _ _ ↦ ambientSpace_ext rfl rfl
      map_smul' := fun _ _ ↦ ambientSpace_ext rfl rfl
      invFun := fun p ↦ (zCoord p, wCoord p)
      left_inv := fun _ ↦ by rfl
      right_inv := by exact mkVec2_zCoord_wCoord }
@[simp, grind =] lemma prodCLE_apply (q : ℂ × ℂ) : prodCLE q = mkVec2 q.1 q.2 := by rfl
@[simp, grind =] lemma prodCLE_symm_apply (p : AmbientSpace) :
    prodCLE.symm p = (zCoord p, wCoord p) := by rfl

theorem differentiable_zCoord : Differentiable ℂ zCoord := zCoordCLM.differentiable
theorem differentiable_wCoord : Differentiable ℂ wCoord := wCoordCLM.differentiable
theorem continuous_zCoord : Continuous zCoord := zCoordCLM.continuous
theorem continuous_wCoord : Continuous wCoord := wCoordCLM.continuous
theorem Differentiable.mkVec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    Differentiable ℂ (fun y ↦ mkVec2 (f y) (g y)) :=
  fun x ↦ prodCLE.toContinuousLinearMap.differentiableAt.comp x ((hf x).prodMk (hg x))
theorem HasDerivAt.mkVec2 {f g : ℂ → ℂ} {f' g' ζ : ℂ} (hf : HasDerivAt f f' ζ)
    (hg : HasDerivAt g g' ζ) : HasDerivAt (fun z ↦ mkVec2 (f z) (g z)) (mkVec2 f' g') ζ := by
  simpa [Function.comp_def] using (prodCLE.toContinuousLinearMap.hasFDerivAt.comp ζ
    (hf.hasFDerivAt.prodMk hg.hasFDerivAt)).hasDerivAt
theorem HasFDerivAt.mkVec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ}
    {f' g' : E →L[ℂ] ℂ} {x : E} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ mkVec2 (f y) (g y))
      (prodCLE.toContinuousLinearMap.comp (f'.prod g')) x :=
  prodCLE.toContinuousLinearMap.hasFDerivAt.comp x (hf.prodMk hg)

/-- Complex-linear isometric involution swapping the coordinates `(z, w) ↦ (w, z)`. -/
@[expose] noncomputable def coordSwapLIE : AmbientSpace ≃ₗᵢ[ℂ] AmbientSpace where
  toFun p := mkVec2 (wCoord p) (zCoord p)
  map_add' _ _ := ambientSpace_ext rfl rfl
  map_smul' _ _ := ambientSpace_ext rfl rfl
  invFun p := mkVec2 (wCoord p) (zCoord p)
  left_inv _ := ambientSpace_ext rfl rfl
  right_inv _ := ambientSpace_ext rfl rfl
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_ambientSpace, norm_sq_ambientSpace]
    simp [add_comm]
@[simp, grind =] lemma coordSwapLIE_apply (p : AmbientSpace) :
    coordSwapLIE p = mkVec2 (wCoord p) (zCoord p) := by rfl
@[simp, grind =] lemma coordSwapLIE_symm_apply (p : AmbientSpace) :
    coordSwapLIE.symm p = mkVec2 (wCoord p) (zCoord p) := by rfl

/-- Continuous `ℂ`-linear equivalence swapping the coordinates `(z, w) ↦ (w, z)`. -/
@[expose] noncomputable def coordSwapCLE : AmbientSpace ≃L[ℂ] AmbientSpace :=
  coordSwapLIE.toContinuousLinearEquiv
lemma coordSwapCLE_def : coordSwapCLE = coordSwapLIE.toContinuousLinearEquiv := by rfl
lemma coordSwapCLE_apply (p : AmbientSpace) :
    coordSwapCLE p = mkVec2 (wCoord p) (zCoord p) := by rfl
@[simp, grind =] lemma zCoord_coordSwapCLE (p : AmbientSpace) :
    zCoord (coordSwapCLE p) = wCoord p := by rfl
@[simp, grind =] lemma wCoord_coordSwapCLE (p : AmbientSpace) :
    wCoord (coordSwapCLE p) = zCoord p := by rfl
@[simp, grind =] lemma coordSwapCLE_symm : coordSwapCLE.symm = coordSwapCLE := by ext p <;> rfl
@[simp, grind =] lemma coordSwapCLE_coordSwapCLE (p : AmbientSpace) :
    coordSwapCLE (coordSwapCLE p) = p := ambientSpace_ext rfl rfl
@[simp, grind =] lemma norm_coordSwapCLE (p : AmbientSpace) :
    ‖coordSwapCLE p‖ = ‖p‖ := coordSwapLIE.norm_map p

/-- Nonzero scalar homothety `p ↦ ρ • p` as a continuous `ℂ`-linear equivalence on `ℂ²`. -/
noncomputable def scaleCLE (ρ : ℂ) (hρ : ρ ≠ 0) : AmbientSpace ≃L[ℂ] AmbientSpace :=
  ContinuousLinearEquiv.equivOfInverse (ρ • ContinuousLinearMap.id ℂ AmbientSpace)
    (ρ⁻¹ • ContinuousLinearMap.id ℂ AmbientSpace)
    (fun p ↦ by simp [smul_smul, hρ]) (fun p ↦ by simp [smul_smul, hρ])
@[simp, grind =] lemma scaleCLE_apply (ρ : ℂ) (hρ : ρ ≠ 0) (p : AmbientSpace) :
    scaleCLE ρ hρ p = ρ • p := by rfl
@[simp, grind =] lemma scaleCLE_symm_apply (ρ : ℂ) (hρ : ρ ≠ 0) (p : AmbientSpace) :
    (scaleCLE ρ hρ).symm p = ρ⁻¹ • p := by rfl

/-- Open bidisc `r 𝔻² = {(z, w) ∈ ℂ² : |z| < r ∧ |w| < r}` of polyradius `(r, r)`. -/
@[expose] def bidisc (r : ℝ) : Set AmbientSpace := {p | ‖zCoord p‖ < r ∧ ‖wCoord p‖ < r}
lemma bidisc_def (r : ℝ) : bidisc r = {p | ‖zCoord p‖ < r ∧ ‖wCoord p‖ < r} := by rfl
@[simp, grind =] lemma mem_bidisc_iff {r : ℝ} {p : AmbientSpace} :
    p ∈ bidisc r ↔ ‖zCoord p‖ < r ∧ ‖wCoord p‖ < r := Iff.rfl
theorem isOpen_bidisc (r : ℝ) : IsOpen (bidisc r) :=
  (isOpen_lt continuous_zCoord.norm continuous_const).inter
    (isOpen_lt continuous_wCoord.norm continuous_const)

/-- The open bidisc `r 𝔻²` bundled as an element of `TopologicalSpace.Opens AmbientSpace`. -/
def bidiscOpens (r : ℝ) : Opens AmbientSpace := ⟨bidisc r, isOpen_bidisc r⟩
lemma bidiscOpens_def (r : ℝ) : bidiscOpens r = ⟨bidisc r, isOpen_bidisc r⟩ := by rfl
@[simp, grind =] lemma coe_bidiscOpens (r : ℝ) :
    (bidiscOpens r : Set AmbientSpace) = bidisc r := by rfl

/-- The open unit bidisc `𝔻² = {(z, w) ∈ ℂ² : |z| < 1 ∧ |w| < 1}`. -/
@[expose] def unitBidisc : Set AmbientSpace := bidisc 1
lemma unitBidisc_def : unitBidisc = bidisc 1 := by rfl
@[simp, grind =] lemma mem_unitBidisc_iff {p : AmbientSpace} :
    p ∈ unitBidisc ↔ ‖zCoord p‖ < 1 ∧ ‖wCoord p‖ < 1 := Iff.rfl
theorem isOpen_unitBidisc : IsOpen unitBidisc := isOpen_bidisc 1

/-- Punctured unit bidisc `𝔻² \ {0}`. -/
@[expose] def puncturedBidisc : Set AmbientSpace := unitBidisc \ {0}
lemma puncturedBidisc_def : puncturedBidisc = unitBidisc \ {0} := by rfl
@[simp, grind =] lemma mem_puncturedBidisc_iff {p : AmbientSpace} :
    p ∈ puncturedBidisc ↔ p ∈ unitBidisc ∧ p ≠ 0 := Iff.rfl
theorem isOpen_puncturedBidisc : IsOpen puncturedBidisc :=
  isOpen_unitBidisc.sdiff isClosed_singleton

/-- Punctured unit bidisc bundled as an element of `TopologicalSpace.Opens AmbientSpace`. -/
def puncturedBidiscOpens : Opens AmbientSpace := ⟨puncturedBidisc, isOpen_puncturedBidisc⟩
lemma puncturedBidiscOpens_def :
    puncturedBidiscOpens = ⟨puncturedBidisc, isOpen_puncturedBidisc⟩ := by rfl
@[simp, grind =] lemma coe_puncturedBidiscOpens :
    (puncturedBidiscOpens : Set AmbientSpace) = puncturedBidisc := by rfl

/-- Punctured scaled bidisc `(r 𝔻²) \ {0}`. -/
@[expose] def puncturedScaledBidisc (R : ℝ) : Set AmbientSpace := bidisc R \ {0}
lemma puncturedScaledBidisc_def (R : ℝ) : puncturedScaledBidisc R = bidisc R \ {0} := by rfl
@[simp, grind =] lemma mem_puncturedScaledBidisc_iff {R : ℝ} {p : AmbientSpace} :
    p ∈ puncturedScaledBidisc R ↔ p ∈ bidisc R ∧ p ≠ 0 := Iff.rfl
theorem isOpen_puncturedScaledBidisc (R : ℝ) : IsOpen (puncturedScaledBidisc R) :=
  (isOpen_bidisc R).sdiff isClosed_singleton
theorem bidisc_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : bidisc r₁ ⊆ bidisc r₂ :=
  fun _ hp ↦ ⟨hp.1.trans_le h, hp.2.trans_le h⟩
lemma zero_mem_bidisc_iff {r : ℝ} :
    (0 : AmbientSpace) ∈ bidisc r ↔ 0 < r := by simp
theorem coordSwapCLE_mem_bidisc_iff {r : ℝ} {p : AmbientSpace} :
    coordSwapCLE p ∈ bidisc r ↔ p ∈ bidisc r := by simp [and_comm]
theorem scaleCLE_mem_bidisc_iff {ρ : ℂ} (hρ : ρ ≠ 0) {r : ℝ}
    {p : AmbientSpace} : scaleCLE ρ hρ p ∈ bidisc (‖ρ‖ * r) ↔ p ∈ bidisc r := by
  simp [mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hρ)]

/-- Vertical separatrix `{z = 0}` inside the punctured unit bidisc `𝔻² \ {0}`. -/
@[expose] def zSeparatrix : Set AmbientSpace := {p ∈ puncturedBidisc | zCoord p = 0}
lemma zSeparatrix_def : zSeparatrix = {p ∈ puncturedBidisc | zCoord p = 0} := by rfl
@[simp, grind =] lemma mem_zSeparatrix_iff {p : AmbientSpace} :
    p ∈ zSeparatrix ↔ p ∈ puncturedBidisc ∧ zCoord p = 0 := Iff.rfl

/-- Horizontal separatrix `{w = 0}` inside the punctured unit bidisc `𝔻² \ {0}`. -/
@[expose] def wSeparatrix : Set AmbientSpace := {p ∈ puncturedBidisc | wCoord p = 0}
lemma wSeparatrix_def : wSeparatrix = {p ∈ puncturedBidisc | wCoord p = 0} := by rfl
@[simp, grind =] lemma mem_wSeparatrix_iff {p : AmbientSpace} :
    p ∈ wSeparatrix ↔ p ∈ puncturedBidisc ∧ wCoord p = 0 := Iff.rfl
theorem disjoint_zSeparatrix_wSeparatrix : Disjoint zSeparatrix wSeparatrix :=
  Set.disjoint_left.mpr fun _ hpz hpw ↦ hpz.1.2 (ambientSpace_ext hpz.2 hpw.2)

/-- Closed nonnegative real ray `ℝ_{≥ 0} = {z ∈ ℂ : Im z = 0 ∧ 0 ≤ Re z}`. -/
@[expose] def nonnegRealRay : Set ℂ := {z | z.im = 0 ∧ 0 ≤ z.re}
lemma nonnegRealRay_def : nonnegRealRay = {z | z.im = 0 ∧ 0 ≤ z.re} := by rfl
@[simp, grind =] lemma mem_nonnegRealRay_iff {z : ℂ} :
    z ∈ nonnegRealRay ↔ z.im = 0 ∧ 0 ≤ z.re := Iff.rfl
theorem notMem_nonnegRealRay_iff {z : ℂ} :
    z ∉ nonnegRealRay ↔ -z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, mem_nonnegRealRay_iff]
  simp only [Complex.neg_re, Complex.neg_im, Left.neg_pos_iff]
  refine ⟨fun h ↦ ?_, fun h ⟨him, hre⟩ ↦ ?_⟩
  · by_cases him : z.im = 0
    · left; by_contra hle; push Not at hle; exact h ⟨him, hle⟩
    · right; exact neg_ne_zero.mpr him
  · rcases h with hlt | hne <;> [linarith; exact hne (neg_eq_zero.mpr him)]
theorem ne_zero_of_notMem_nonnegRealRay {z : ℂ} (hz : z ∉ nonnegRealRay) : z ≠ 0 :=
  fun h0 ↦ hz ⟨by simp [h0], by simp [h0]⟩
theorem isClosed_nonnegRealRay : IsClosed nonnegRealRay := by
  rw [← isOpen_compl_iff, show nonnegRealRayᶜ = Neg.neg ⁻¹' Complex.slitPlane from
    Set.ext fun _ ↦ notMem_nonnegRealRay_iff]
  exact Complex.isOpen_slitPlane.preimage continuous_neg

/-- Branch of the argument on `ℂ \ ℝ_{≥ 0}` taking values in `(0, 2π)`. -/
noncomputable def posAngle (z : ℂ) : ℝ := Real.pi + (-z).arg
lemma posAngle_def (z : ℂ) : posAngle z = Real.pi + (-z).arg := by rfl
theorem posAngle_mem_Ioo {z : ℂ} (hz : z ∉ nonnegRealRay) :
    posAngle z ∈ Set.Ioo 0 (2 * Real.pi) := by
  have hlt := lt_of_le_of_ne (Complex.arg_le_pi (-z))
    (Complex.slitPlane_arg_ne_pi (notMem_nonnegRealRay_iff.mp hz))
  simp only [posAngle_def, Set.mem_Ioo]
  constructor <;> linarith [Complex.neg_pi_lt_arg (-z)]
theorem continuousAt_posAngle {z : ℂ} (hz : z ∉ nonnegRealRay) : ContinuousAt posAngle z :=
  continuousAt_const.add
    ((Complex.continuousAt_arg (notMem_nonnegRealRay_iff.mp hz)).comp continuous_neg.continuousAt)
theorem log_neg_exp_mul_I {k₀ : ℤ} {ζ : ℂ}
    (hζ : ζ.re ∈ Set.Ioo (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi)) :
    Complex.log (-Complex.exp (Complex.I * ζ)) =
      -(ζ.im : ℂ) + ((ζ.re - (2 * (k₀ : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I := by
  set θ : ℝ := ζ.re - (2 * (k₀ : ℝ) + 1) * Real.pi
  have hexp :
      -Complex.exp (Complex.I * ζ) = Complex.exp (-(ζ.im : ℂ) + (θ : ℂ) * Complex.I) := by
    have h1 : -(ζ.im : ℂ) + (θ : ℂ) * Complex.I = Complex.I * ζ +
        ((-k₀ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
        ((-1 : ℤ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I) := by
      apply Complex.ext <;> simp [θ]; ring
    rw [h1, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
    ring
  rw [hexp, Complex.log_exp (by simp; grind) (by simp; grind)]
theorem exp_notMem_nonnegRealRay_and_posAngle {k₀ : ℤ} {ζ : ℂ}
    (hζ : ζ.re ∈ Set.Ioo (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi)) :
    Complex.exp (Complex.I * ζ) ∉ nonnegRealRay ∧
      posAngle (Complex.exp (Complex.I * ζ)) = ζ.re - 2 * (k₀ : ℝ) * Real.pi := by
  have harg : (-Complex.exp (Complex.I * ζ)).arg = ζ.re - (2 * (k₀ : ℝ) + 1) * Real.pi := by
    simpa [Complex.log_im] using congrArg Complex.im (log_neg_exp_mul_I hζ)
  exact ⟨notMem_nonnegRealRay_iff.mpr (Complex.mem_slitPlane_iff_arg.mpr
    ⟨by linarith [hζ.2], neg_ne_zero.mpr (Complex.exp_ne_zero _)⟩),
    by rw [posAngle_def, harg]; ring⟩

/-- Slit bidisc `{(z, w) ∈ R 𝔻² : z ∉ ℝ_{≥ 0} ∧ w ≠ 0}` of radius `R`. -/
@[expose] def slitBidisc (R : ℝ) : Set AmbientSpace :=
  {p ∈ bidisc R | zCoord p ∉ nonnegRealRay ∧ wCoord p ≠ 0}
lemma slitBidisc_def (R : ℝ) :
    slitBidisc R = {p ∈ bidisc R | zCoord p ∉ nonnegRealRay ∧ wCoord p ≠ 0} := by rfl
@[simp, grind =] lemma mem_slitBidisc_iff {R : ℝ} {p : AmbientSpace} :
    p ∈ slitBidisc R ↔ p ∈ bidisc R ∧ zCoord p ∉ nonnegRealRay ∧ wCoord p ≠ 0 := Iff.rfl

/-- Unit slit bidisc `U = {(z, w) ∈ 𝔻² : z ∉ ℝ_{≥ 0} ∧ w ≠ 0}`. -/
@[expose] def unitSlitBidisc : Set AmbientSpace := slitBidisc 1
lemma unitSlitBidisc_def : unitSlitBidisc = slitBidisc 1 := by rfl
@[simp, grind =] lemma mem_unitSlitBidisc_iff {p : AmbientSpace} :
    p ∈ unitSlitBidisc ↔ p ∈ unitBidisc ∧ zCoord p ∉ nonnegRealRay ∧ wCoord p ≠ 0 := Iff.rfl
theorem isOpen_slitBidisc (R : ℝ) : IsOpen (slitBidisc R) :=
  (isOpen_bidisc R).inter ((isClosed_nonnegRealRay.isOpen_compl.preimage continuous_zCoord).inter
    (isOpen_compl_singleton.preimage continuous_wCoord))

/-- Trimmed unit slit bidisc `U_ε = {(z, w) ∈ U : posAngle z < 2π - ε}`. -/
noncomputable def slitBidiscEps (ε : ℝ) : Set AmbientSpace :=
  {p ∈ unitSlitBidisc | posAngle (zCoord p) < 2 * Real.pi - ε}
lemma slitBidiscEps_def (ε : ℝ) :
    slitBidiscEps ε = {p ∈ unitSlitBidisc | posAngle (zCoord p) < 2 * Real.pi - ε} := by rfl
@[simp, grind =] lemma mem_slitBidiscEps_iff {ε : ℝ} {p : AmbientSpace} :
    p ∈ slitBidiscEps ε ↔ p ∈ unitBidisc ∧ zCoord p ∉ nonnegRealRay ∧
      posAngle (zCoord p) < 2 * Real.pi - ε ∧ wCoord p ≠ 0 := by
  simp only [slitBidiscEps, Set.mem_ofPred_eq, mem_unitSlitBidisc_iff]; tauto
@[simp, grind =] theorem slitBidiscEps_zero : slitBidiscEps 0 = unitSlitBidisc := by
  ext p; simp only [slitBidiscEps, Set.mem_ofPred_eq, sub_zero, and_iff_left_iff_imp]
  exact fun hp ↦ (posAngle_mem_Ioo hp.2.1).2
theorem isOpen_slitBidiscEps (ε : ℝ) : IsOpen (slitBidiscEps ε) := by
  rw [isOpen_iff_mem_nhds]; intro p hp
  exact Filter.inter_mem ((isOpen_slitBidisc 1).mem_nhds hp.1)
    (((continuousAt_posAngle hp.1.2.1).comp continuous_zCoord.continuousAt).eventually
      (gt_mem_nhds hp.2))

/-! ### 2. Singular Holomorphic Foliations on Complex Surface Domains -/

/-- A holomorphic flow-box chart biholomorphic to a product of connected open subsets of `ℂ`. -/
structure FlowBoxChart where
  /-- Open flow-box domain in `ℂ²`. -/
  dom : Set AmbientSpace
  /-- Connected open leafwise base domain in `ℂ`. -/
  base : Set ℂ
  /-- Connected open transverse domain in `ℂ`. -/
  trans : Set ℂ
  /-- Forward holomorphic coordinate map `dom → base × trans`. -/
  chart : AmbientSpace → ℂ × ℂ
  /-- Inverse holomorphic parametrization `base × trans → dom`. -/
  invChart : ℂ × ℂ → AmbientSpace
  /-- Openness of the chart domain in `ℂ²`. -/
  isOpen_dom : IsOpen dom
  /-- Openness of the leafwise base domain in `ℂ`. -/
  isOpen_base : IsOpen base
  /-- Connectedness of the leafwise base domain in `ℂ`. -/
  isConnected_base : IsConnected base
  /-- Openness of the transverse parameter domain in `ℂ`. -/
  isOpen_trans : IsOpen trans
  /-- Connectedness of the transverse parameter domain in `ℂ`. -/
  isConnected_trans : IsConnected trans
  /-- Forward image condition sending `dom` into `base ×ˢ trans`. -/
  mapsTo_chart : Set.MapsTo chart dom (base ×ˢ trans)
  /-- Inverse image condition sending `base ×ˢ trans` into `dom`. -/
  mapsTo_invChart : Set.MapsTo invChart (base ×ˢ trans) dom
  /-- Left-inverse identity on `dom`. -/
  leftInvOn : Set.LeftInvOn invChart chart dom
  /-- Right-inverse identity on `base ×ˢ trans`. -/
  rightInvOn : Set.RightInvOn invChart chart (base ×ˢ trans)
  /-- Holomorphicity of `chart` on `dom`. -/
  differentiableOn_chart : DifferentiableOn ℂ chart dom
  /-- Holomorphicity of `invChart` on `base ×ˢ trans`. -/
  differentiableOn_invChart : DifferentiableOn ℂ invChart (base ×ˢ trans)

namespace FlowBoxChart

/-- View a `FlowBoxChart` as a `Complex.PartialBiholomorphism` from `AmbientSpace` to `ℂ × ℂ`. -/
noncomputable def toPartialBiholomorphism (C : FlowBoxChart) :
    Complex.PartialBiholomorphism AmbientSpace (ℂ × ℂ) :=
  Complex.PartialBiholomorphism.mkOfOpen C.chart C.invChart C.dom (C.base ×ˢ C.trans)
    C.isOpen_dom (C.isOpen_base.prod C.isOpen_trans) C.mapsTo_chart C.mapsTo_invChart
    C.leftInvOn C.rightInvOn C.differentiableOn_chart C.differentiableOn_invChart
@[simp, grind =] lemma toPartialBiholomorphism_source (C : FlowBoxChart) :
    C.toPartialBiholomorphism.source = C.dom := by simp [toPartialBiholomorphism]
@[simp, grind =] lemma toPartialBiholomorphism_target (C : FlowBoxChart) :
    C.toPartialBiholomorphism.target = C.base ×ˢ C.trans := by simp [toPartialBiholomorphism]
@[simp, grind =] lemma toPartialBiholomorphism_apply (C : FlowBoxChart) (p : AmbientSpace) :
    C.toPartialBiholomorphism p = C.chart p := by simp [toPartialBiholomorphism]
@[simp, grind =] lemma toPartialBiholomorphism_symm_apply (C : FlowBoxChart) (q : ℂ × ℂ) :
    C.toPartialBiholomorphism.symm q = C.invChart q := by simp [toPartialBiholomorphism]
theorem toIsBiholomorphicOn (C : FlowBoxChart) :
    Complex.IsBiholomorphicOn C.chart C.dom (C.base ×ˢ C.trans) :=
  Complex.IsBiholomorphicOn.of_inv C.differentiableOn_chart C.differentiableOn_invChart
    C.mapsTo_chart C.mapsTo_invChart C.leftInvOn C.rightInvOn

/-- Pull back a `FlowBoxChart` along a continuous `ℂ`-linear equivalence of `AmbientSpace`. -/
@[expose] noncomputable def compCLE (C : FlowBoxChart) (L : AmbientSpace ≃L[ℂ] AmbientSpace) :
    FlowBoxChart where
  dom := L ⁻¹' C.dom
  base := C.base
  trans := C.trans
  chart := C.chart ∘ L
  invChart := L.symm ∘ C.invChart
  isOpen_dom := by exact C.isOpen_dom.preimage L.continuous
  isOpen_base := C.isOpen_base
  isConnected_base := C.isConnected_base
  isOpen_trans := C.isOpen_trans
  isConnected_trans := C.isConnected_trans
  mapsTo_chart := by exact fun _ hp ↦ C.mapsTo_chart hp
  mapsTo_invChart := fun _ hq ↦ by simpa [L.apply_symm_apply] using C.mapsTo_invChart hq
  leftInvOn := fun p hp ↦ by simp [C.leftInvOn hp]
  rightInvOn := fun q hq ↦ by simp [C.rightInvOn hq]
  differentiableOn_chart := by
    exact C.differentiableOn_chart.comp L.toContinuousLinearMap.differentiable.differentiableOn
      fun _ hp ↦ hp
  differentiableOn_invChart := by
    exact L.symm.toContinuousLinearMap.differentiable.comp_differentiableOn
      C.differentiableOn_invChart
@[simp, grind =] lemma compCLE_dom (C : FlowBoxChart) (L : AmbientSpace ≃L[ℂ] AmbientSpace) :
    (C.compCLE L).dom = L ⁻¹' C.dom := by rfl
@[simp, grind =] lemma compCLE_base (C : FlowBoxChart) (L : AmbientSpace ≃L[ℂ] AmbientSpace) :
    (C.compCLE L).base = C.base := by rfl
@[simp, grind =] lemma compCLE_trans (C : FlowBoxChart) (L : AmbientSpace ≃L[ℂ] AmbientSpace) :
    (C.compCLE L).trans = C.trans := by rfl
lemma compCLE_chart (C : FlowBoxChart) (L : AmbientSpace ≃L[ℂ] AmbientSpace) :
    (C.compCLE L).chart = C.chart ∘ L := by rfl
@[simp, grind =] lemma compCLE_chart_apply (C : FlowBoxChart)
    (L : AmbientSpace ≃L[ℂ] AmbientSpace) (p : AmbientSpace) :
    (C.compCLE L).chart p = C.chart (L p) := by rfl
lemma compCLE_invChart (C : FlowBoxChart) (L : AmbientSpace ≃L[ℂ] AmbientSpace) :
    (C.compCLE L).invChart = L.symm ∘ C.invChart := by rfl
@[simp, grind =] lemma compCLE_invChart_apply (C : FlowBoxChart)
    (L : AmbientSpace ≃L[ℂ] AmbientSpace) (q : ℂ × ℂ) :
    (C.compCLE L).invChart q = L.symm (C.invChart q) := by rfl

/-- Plaque `{p ∈ C.dom : (C.chart p).2 = c}` corresponding to transverse parameter `c`. -/
@[expose] def plaque (C : FlowBoxChart) (c : ℂ) : Set AmbientSpace :=
  {p ∈ C.dom | (C.chart p).2 = c}
lemma plaque_def (C : FlowBoxChart) (c : ℂ) :
    C.plaque c = {p ∈ C.dom | (C.chart p).2 = c} := by rfl
@[simp, grind =] lemma mem_plaque_iff {C : FlowBoxChart} {c : ℂ} {p : AmbientSpace} :
    p ∈ C.plaque c ↔ p ∈ C.dom ∧ (C.chart p).2 = c := Iff.rfl
@[simp, grind =] lemma compCLE_plaque (C : FlowBoxChart) (L : AmbientSpace ≃L[ℂ] AmbientSpace)
    (c : ℂ) : (C.compCLE L).plaque c = L ⁻¹' C.plaque c := by rfl
theorem plaque_eq_image (C : FlowBoxChart) {c : ℂ} (hc : c ∈ C.trans) :
    C.plaque c = (fun b : ℂ ↦ C.invChart (b, c)) '' C.base := by
  ext p; constructor
  · rintro ⟨hp, hsnd⟩; refine ⟨(C.chart p).1, (C.mapsTo_chart hp).1, ?_⟩
    calc C.invChart ((C.chart p).1, c) = C.invChart (C.chart p) := by rw [← hsnd]
      _ = p := C.leftInvOn hp
  · rintro ⟨b, hb, rfl⟩; exact ⟨C.mapsTo_invChart ⟨hb, hc⟩, by rw [C.rightInvOn ⟨hb, hc⟩]⟩
theorem isConnected_plaque (C : FlowBoxChart) {c : ℂ} (hc : c ∈ C.trans) :
    IsConnected (C.plaque c) :=
  C.plaque_eq_image hc ▸ C.isConnected_base.image _ (C.differentiableOn_invChart.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hb ↦ ⟨hb, hc⟩))

end FlowBoxChart

/-- Singular holomorphic foliation by curves on an open domain `M ⊆ ℂ²` with singular set `E`. -/
structure SingularHolomorphicFoliation (M E : Set AmbientSpace) : Type 1 where
  /-- Openness of the ambient domain `M ⊆ ℂ²`. -/
  isOpen_ambient : IsOpen M
  /-- Inclusion of the singular locus `E` in `M`. -/
  sing_subset : E ⊆ M
  /-- Openness of the regular complement `M \ E`. -/
  isOpen_reg : IsOpen (M \ E)
  /-- Density of the regular locus `M \ E` inside `M`. -/
  dense_reg : M ⊆ closure (M \ E)
  /-- Index type of the foliated atlas covering `M \ E`. -/
  Idx : Type
  /-- Family of holomorphic flow-box charts indexed by `Idx`. -/
  charts : Idx → FlowBoxChart
  /-- The flow-box domains cover the regular locus `M \ E`. -/
  iUnion_dom : (⋃ i : Idx, (charts i).dom) = M \ E
  /-- Transverse transition maps depend holomorphically only on the second coordinate. -/
  transition_indep : ∀ i j : Idx, ((charts i).dom ∩ (charts j).dom).Nonempty →
    ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ
        (Prod.snd '' ((charts j).chart '' ((charts i).dom ∩ (charts j).dom))) ∧
      ∀ q ∈ (charts j).chart '' ((charts i).dom ∩ (charts j).dom),
        ((charts i).chart ((charts j).invChart q)).2 = Λ q.2

namespace SingularHolomorphicFoliation

variable {M E : Set AmbientSpace}

theorem dom_subset_reg (F : SingularHolomorphicFoliation M E) (i : F.Idx) :
    (F.charts i).dom ⊆ M \ E :=
  F.iUnion_dom ▸ subset_iUnion (fun k ↦ (F.charts k).dom) i

theorem plaque_inter_subset_plaque (F : SingularHolomorphicFoliation M E) (i j : F.Idx)
    {c : ℂ} {p : AmbientSpace} (hp : p ∈ (F.charts j).plaque c ∩ (F.charts i).dom) :
    (F.charts j).plaque c ∩ (F.charts i).dom ⊆ (F.charts i).plaque ((F.charts i).chart p).2 := by
  obtain ⟨Λ, _, hΛ⟩ := F.transition_indep i j ⟨p, hp.2, hp.1.1⟩
  intro p' hp'; refine ⟨hp'.2, ?_⟩
  have hq := hΛ _ ⟨p, ⟨hp.2, hp.1.1⟩, rfl⟩
  have hq' := hΛ _ ⟨p', ⟨hp'.2, hp'.1.1⟩, rfl⟩
  rw [(F.charts j).leftInvOn hp.1.1, hp.1.2] at hq
  rw [(F.charts j).leftInvOn hp'.1.1, hp'.1.2] at hq'
  exact hq'.trans hq.symm

theorem fderiv_snd_transition_eq_zero (F : SingularHolomorphicFoliation M E) (i j : F.Idx)
    {q : ℂ × ℂ} (hq : q ∈ (F.charts j).chart '' ((F.charts i).dom ∩ (F.charts j).dom)) :
    fderiv ℂ (fun x : ℂ × ℂ ↦ ((F.charts i).chart ((F.charts j).invChart x)).2) q (1, 0) = 0 := by
  obtain ⟨p, ⟨hpi, hpj⟩, rfl⟩ := hq
  obtain ⟨Λ, hΛd, hΛ⟩ := F.transition_indep i j ⟨p, hpi, hpj⟩
  set W := (F.charts j).chart '' ((F.charts i).dom ∩ (F.charts j).dom)
  have hW_open : IsOpen W := by
    have hsub : (F.charts i).dom ∩ (F.charts j).dom ⊆
        (F.charts j).toPartialBiholomorphism.source := by
      simp only [FlowBoxChart.toPartialBiholomorphism_source]; exact inter_subset_right
    simpa [W] using
      (F.charts j).toPartialBiholomorphism.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        ((F.charts i).isOpen_dom.inter (F.charts j).isOpen_dom) hsub
  have hev : (fun x : ℂ × ℂ ↦ ((F.charts i).chart ((F.charts j).invChart x)).2) =ᶠ[𝓝
      ((F.charts j).chart p)] (fun x : ℂ × ℂ ↦ Λ x.2) :=
    Filter.eventually_of_mem (hW_open.mem_nhds ⟨p, ⟨hpi, hpj⟩, rfl⟩) hΛ
  have hΛ_at := hΛd.differentiableAt ((isOpenMap_snd _ hW_open).mem_nhds
    ⟨_, ⟨p, ⟨hpi, hpj⟩, rfl⟩, rfl⟩)
  rw [(hΛ_at.hasFDerivAt.comp ((F.charts j).chart p)
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt).congr_of_eventuallyEq hev |>.fderiv]
  simp

/-- Predicate that `S` contains every flow-box plaque that it intersects. -/
def IsPlaqueClosed (F : SingularHolomorphicFoliation M E) (S : Set AmbientSpace) : Prop :=
  ∀ (i : F.Idx) (c : ℂ), c ∈ (F.charts i).trans →
    (S ∩ (F.charts i).plaque c).Nonempty → (F.charts i).plaque c ⊆ S
lemma isPlaqueClosed_def (F : SingularHolomorphicFoliation M E) (S : Set AmbientSpace) :
    F.IsPlaqueClosed S = ∀ (i : F.Idx) (c : ℂ), c ∈ (F.charts i).trans →
      (S ∩ (F.charts i).plaque c).Nonempty → (F.charts i).plaque c ⊆ S := by rfl
@[simp, grind =] lemma isPlaqueClosed_iff {F : SingularHolomorphicFoliation M E}
    {S : Set AmbientSpace} :
    F.IsPlaqueClosed S ↔ ∀ (i : F.Idx) (c : ℂ), c ∈ (F.charts i).trans →
      (S ∩ (F.charts i).plaque c).Nonempty → (F.charts i).plaque c ⊆ S := Iff.rfl

/-- Minimal nonempty connected plaque-closed subset of `M \ E`, i.e., a leaf of `F`. -/
def IsLeafOf (F : SingularHolomorphicFoliation M E) (L : Set AmbientSpace) : Prop :=
  L ⊆ M \ E ∧ IsConnected L ∧ F.IsPlaqueClosed L ∧
    ∀ L' : Set AmbientSpace, L' ⊆ L → L' ⊆ M \ E → IsConnected L' → F.IsPlaqueClosed L' → L' = L
lemma isLeafOf_def (F : SingularHolomorphicFoliation M E) (L : Set AmbientSpace) :
    F.IsLeafOf L = (L ⊆ M \ E ∧ IsConnected L ∧ F.IsPlaqueClosed L ∧
      ∀ L' : Set AmbientSpace, L' ⊆ L → L' ⊆ M \ E → IsConnected L' →
        F.IsPlaqueClosed L' → L' = L) := by rfl
@[simp, grind =] lemma isLeafOf_iff {F : SingularHolomorphicFoliation M E}
    {L : Set AmbientSpace} :
    F.IsLeafOf L ↔ L ⊆ M \ E ∧ IsConnected L ∧ F.IsPlaqueClosed L ∧
      ∀ L' : Set AmbientSpace, L' ⊆ L → L' ⊆ M \ E → IsConnected L' →
        F.IsPlaqueClosed L' → L' = L := Iff.rfl

/-- Adjacency relation joining two points that lie in a common flow-box plaque of `F`. -/
def PlaqueAdj (F : SingularHolomorphicFoliation M E) (x y : AmbientSpace) : Prop :=
  ∃ (i : F.Idx) (c : ℂ),
    c ∈ (F.charts i).trans ∧ x ∈ (F.charts i).plaque c ∧ y ∈ (F.charts i).plaque c
lemma plaqueAdj_def (F : SingularHolomorphicFoliation M E) (x y : AmbientSpace) :
    F.PlaqueAdj x y = ∃ (i : F.Idx) (c : ℂ),
      c ∈ (F.charts i).trans ∧ x ∈ (F.charts i).plaque c ∧ y ∈ (F.charts i).plaque c := by rfl
@[simp, grind =] lemma plaqueAdj_iff {F : SingularHolomorphicFoliation M E}
    {x y : AmbientSpace} :
    F.PlaqueAdj x y ↔ ∃ (i : F.Idx) (c : ℂ),
      c ∈ (F.charts i).trans ∧ x ∈ (F.charts i).plaque c ∧ y ∈ (F.charts i).plaque c := Iff.rfl
theorem plaqueAdj_symm (F : SingularHolomorphicFoliation M E) : Std.Symm F.PlaqueAdj :=
  ⟨fun _ _ ⟨i, c, hc, hx, hy⟩ ↦ ⟨i, c, hc, hy, hx⟩⟩

/-- Leaf of `F` passing through `p`, defined as the plaque-chain equivalence class of `p`. -/
def leafThrough (F : SingularHolomorphicFoliation M E) (p : AmbientSpace) : Set AmbientSpace :=
  {q | Relation.ReflTransGen F.PlaqueAdj p q}
lemma leafThrough_def (F : SingularHolomorphicFoliation M E) (p : AmbientSpace) :
    F.leafThrough p = {q | Relation.ReflTransGen F.PlaqueAdj p q} := by rfl
@[simp, grind =] lemma mem_leafThrough_iff {F : SingularHolomorphicFoliation M E}
    {p q : AmbientSpace} :
    q ∈ F.leafThrough p ↔ Relation.ReflTransGen F.PlaqueAdj p q := Iff.rfl

theorem isLeafOf_leafThrough (F : SingularHolomorphicFoliation M E) {p : AmbientSpace}
    (hp : p ∈ M \ E) : F.IsLeafOf (F.leafThrough p) := by
  let _ : Std.Symm F.PlaqueAdj := F.plaqueAdj_symm
  have hsub : F.leafThrough p ⊆ M \ E := fun q hq ↦ by
    induction hq with
    | refl => exact hp
    | tail _ h _ =>
      obtain ⟨i, _, _, _, hy⟩ := h
      exact F.dom_subset_reg i hy.1
  have hclosed : F.IsPlaqueClosed (F.leafThrough p) :=
    fun i c hc ⟨_, hxL, hxp⟩ _ hyp ↦ Relation.ReflTransGen.tail hxL ⟨i, c, hc, hxp, hyp⟩
  have hreach : ∀ {a b}, Relation.ReflTransGen F.PlaqueAdj a b →
      ∀ {S}, F.IsPlaqueClosed S → a ∈ S → b ∈ S := by
    intro a b hab S hSc ha
    induction hab with
    | refl => exact ha
    | tail _ h ih =>
      obtain ⟨i, c, hc, hx, hy⟩ := h
      exact hSc i c hc ⟨_, ih, hx⟩ hy
  have hconn : IsConnected (F.leafThrough p) := by
    let fam : Set (Set AmbientSpace) := {S | S ⊆ F.leafThrough p ∧ p ∈ S ∧ IsPreconnected S}
    have hmem : ∀ q ∈ F.leafThrough p, ∃ S ∈ fam, q ∈ S := fun q hq ↦ by
      induction hq with
      | refl =>
        exact ⟨{p}, ⟨singleton_subset_iff.mpr Relation.ReflTransGen.refl,
          mem_singleton p, isPreconnected_singleton⟩, mem_singleton p⟩
      | @tail x y hpx hadj ih =>
        obtain ⟨S, ⟨hSL, hpS, hSpre⟩, hxS⟩ := ih
        obtain ⟨i, c, hc, hxp, hyp⟩ := hadj
        exact ⟨S ∪ (F.charts i).plaque c, ⟨union_subset hSL (hclosed i c hc ⟨x, hpx, hxp⟩),
          Or.inl hpS, hSpre.union x hxS hxp ((F.charts i).isConnected_plaque hc).isPreconnected⟩,
          Or.inr hyp⟩
    have hsU : ⋃₀ fam = F.leafThrough p := by
      ext q; exact ⟨fun ⟨_, hS, hqS⟩ ↦ hS.1 hqS,
        fun hq ↦ let ⟨S, hS, hqS⟩ := hmem q hq; ⟨S, hS, hqS⟩⟩
    exact ⟨⟨p, Relation.ReflTransGen.refl⟩,
      hsU ▸ isPreconnected_sUnion p fam (fun _ hS ↦ hS.2.1) (fun _ hS ↦ hS.2.2)⟩
  refine ⟨hsub, hconn, hclosed, fun L' hL'sub _ hL'conn hL'closed ↦ Subset.antisymm hL'sub ?_⟩
  obtain ⟨q₀, hq₀⟩ := hL'conn.nonempty
  exact fun q hq ↦ hreach ((symm (hL'sub hq₀)).trans hq) hL'closed hq₀

/-- Holomorphic disc `γ : D → M \ E` immersed transversely to the plaques of `F`. -/
def IsTransversal (F : SingularHolomorphicFoliation M E) (D : Set ℂ) (γ : ℂ → AmbientSpace) :
    Prop :=
  IsOpen D ∧ DifferentiableOn ℂ γ D ∧ Set.MapsTo γ D (M \ E) ∧
    (∀ w ∈ D, deriv γ w ≠ 0) ∧ ∀ (i : F.Idx) (w : ℂ), w ∈ D → γ w ∈ (F.charts i).dom →
      deriv (fun z : ℂ ↦ ((F.charts i).chart (γ z)).2) w ≠ 0
lemma isTransversal_def (F : SingularHolomorphicFoliation M E) (D : Set ℂ)
    (γ : ℂ → AmbientSpace) :
    F.IsTransversal D γ = (IsOpen D ∧ DifferentiableOn ℂ γ D ∧ Set.MapsTo γ D (M \ E) ∧
      (∀ w ∈ D, deriv γ w ≠ 0) ∧ ∀ (i : F.Idx) (w : ℂ), w ∈ D → γ w ∈ (F.charts i).dom →
        deriv (fun z : ℂ ↦ ((F.charts i).chart (γ z)).2) w ≠ 0) := by rfl
@[simp, grind =] lemma isTransversal_iff {F : SingularHolomorphicFoliation M E} {D : Set ℂ}
    {γ : ℂ → AmbientSpace} :
    F.IsTransversal D γ ↔ IsOpen D ∧ DifferentiableOn ℂ γ D ∧ Set.MapsTo γ D (M \ E) ∧
      (∀ w ∈ D, deriv γ w ≠ 0) ∧ ∀ (i : F.Idx) (w : ℂ), w ∈ D → γ w ∈ (F.charts i).dom →
        deriv (fun z : ℂ ↦ ((F.charts i).chart (γ z)).2) w ≠ 0 := Iff.rfl

end SingularHolomorphicFoliation

/-! ### 3. Holomorphic Vector Fields and Singularity Classification in `ℂ²` -/

/-- Holomorphic vector field defined on an open neighborhood `U` of the origin in `ℂ²`. -/
structure HolomorphicVecField2 where
  /-- Open domain of definition in `ℂ²`. -/
  U : Set AmbientSpace
  /-- Underlying vector-valued map `U → ℂ²`. -/
  vec : AmbientSpace → AmbientSpace
  /-- Openness of `U`. -/
  isOpen_U : IsOpen U
  /-- The origin lies in `U`. -/
  zero_mem_U : (0 : AmbientSpace) ∈ U
  /-- Complex differentiability of `vec` on `U`. -/
  differentiableOn_vec : DifferentiableOn ℂ vec U

/-- Diagonal linear vector field `(z, w) ↦ (μ₁ z, μ₂ w)` as a continuous `ℂ`-linear map. -/
noncomputable def linearVecField (μ₁ μ₂ : ℂ) : AmbientSpace →L[ℂ] AmbientSpace :=
  prodCLE.toContinuousLinearMap.comp ((μ₁ • zCoordCLM).prod (μ₂ • wCoordCLM))
lemma linearVecField_def (μ₁ μ₂ : ℂ) :
    linearVecField μ₁ μ₂ =
      prodCLE.toContinuousLinearMap.comp ((μ₁ • zCoordCLM).prod (μ₂ • wCoordCLM)) := by rfl
lemma linearVecField_apply (μ₁ μ₂ : ℂ) (p : AmbientSpace) :
    linearVecField μ₁ μ₂ p = mkVec2 (μ₁ * zCoord p) (μ₂ * wCoord p) := by rfl
@[simp, grind =] lemma zCoord_linearVecField (μ₁ μ₂ : ℂ) (p : AmbientSpace) :
    zCoord (linearVecField μ₁ μ₂ p) = μ₁ * zCoord p := by rfl
@[simp, grind =] lemma wCoord_linearVecField (μ₁ μ₂ : ℂ) (p : AmbientSpace) :
    wCoord (linearVecField μ₁ μ₂ p) = μ₂ * wCoord p := by rfl

namespace HolomorphicVecField2

/-- Global diagonal linear holomorphic vector field `(z, w) ↦ (μ₁ z, μ₂ w)` on `ℂ²`. -/
noncomputable def ofLinear (μ₁ μ₂ : ℂ) : HolomorphicVecField2 where
  U := Set.univ
  vec := linearVecField μ₁ μ₂
  isOpen_U := isOpen_univ
  zero_mem_U := mem_univ 0
  differentiableOn_vec := (linearVecField μ₁ μ₂).differentiable.differentiableOn
@[simp, grind =] lemma ofLinear_U (μ₁ μ₂ : ℂ) : (ofLinear μ₁ μ₂).U = Set.univ := by rfl
lemma ofLinear_vec (μ₁ μ₂ : ℂ) : (ofLinear μ₁ μ₂).vec = linearVecField μ₁ μ₂ := by rfl
@[simp, grind =] lemma ofLinear_vec_apply (μ₁ μ₂ : ℂ) (p : AmbientSpace) :
    (ofLinear μ₁ μ₂).vec p = linearVecField μ₁ μ₂ p := by rfl

/-- Predicate that `Z` has a singularity (vanishes) at the origin `0 ∈ ℂ²`. -/
def IsSingularAtZero (Z : HolomorphicVecField2) : Prop := Z.vec 0 = 0
lemma isSingularAtZero_def (Z : HolomorphicVecField2) :
    Z.IsSingularAtZero = (Z.vec 0 = 0) := by rfl
@[simp, grind =] lemma isSingularAtZero_iff {Z : HolomorphicVecField2} :
    Z.IsSingularAtZero ↔ Z.vec 0 = 0 := Iff.rfl

/-- Predicate that `Z` coincides on `Z.U` with a nonzero diagonal linear vector field. -/
def IsLinearVecField (Z : HolomorphicVecField2) : Prop :=
  ∃ μ₁ μ₂ : ℂ, (μ₁, μ₂) ≠ (0, 0) ∧ ∀ p ∈ Z.U, Z.vec p = linearVecField μ₁ μ₂ p
lemma isLinearVecField_def (Z : HolomorphicVecField2) :
    Z.IsLinearVecField =
      ∃ μ₁ μ₂ : ℂ, (μ₁, μ₂) ≠ (0, 0) ∧ ∀ p ∈ Z.U, Z.vec p = linearVecField μ₁ μ₂ p := by rfl
@[simp, grind =] lemma isLinearVecField_iff {Z : HolomorphicVecField2} :
    Z.IsLinearVecField ↔
      ∃ μ₁ μ₂ : ℂ, (μ₁, μ₂) ≠ (0, 0) ∧ ∀ p ∈ Z.U, Z.vec p = linearVecField μ₁ μ₂ p := Iff.rfl

/-- Holomorphic linearizability of `Z` near `0` to a nonzero diagonal linear vector field. -/
def IsLinearizableAtZero (Z : HolomorphicVecField2) : Prop :=
  ∃ (μ₁ μ₂ : ℂ) (Φ : Complex.PartialBiholomorphism AmbientSpace AmbientSpace),
    (μ₁, μ₂) ≠ (0, 0) ∧ (0 : AmbientSpace) ∈ Φ.source ∧ Φ.source ⊆ Z.U ∧ Φ 0 = 0 ∧
      ∀ p ∈ Φ.source, fderiv ℂ Φ p (Z.vec p) = linearVecField μ₁ μ₂ (Φ p)
lemma isLinearizableAtZero_def (Z : HolomorphicVecField2) :
    Z.IsLinearizableAtZero =
      ∃ (μ₁ μ₂ : ℂ) (Φ : Complex.PartialBiholomorphism AmbientSpace AmbientSpace),
        (μ₁, μ₂) ≠ (0, 0) ∧ (0 : AmbientSpace) ∈ Φ.source ∧ Φ.source ⊆ Z.U ∧ Φ 0 = 0 ∧
          ∀ p ∈ Φ.source, fderiv ℂ Φ p (Z.vec p) = linearVecField μ₁ μ₂ (Φ p) := by rfl
@[simp, grind =] lemma isLinearizableAtZero_iff {Z : HolomorphicVecField2} :
    Z.IsLinearizableAtZero ↔
      ∃ (μ₁ μ₂ : ℂ) (Φ : Complex.PartialBiholomorphism AmbientSpace AmbientSpace),
        (μ₁, μ₂) ≠ (0, 0) ∧ (0 : AmbientSpace) ∈ Φ.source ∧ Φ.source ⊆ Z.U ∧ Φ 0 = 0 ∧
          ∀ p ∈ Φ.source, fderiv ℂ Φ p (Z.vec p) = linearVecField μ₁ μ₂ (Φ p) := Iff.rfl

theorem IsLinearVecField.isLinearizableAtZero {Z : HolomorphicVecField2}
    (hZ : Z.IsLinearVecField) : Z.IsLinearizableAtZero := by
  obtain ⟨μ₁, μ₂, hne, heq⟩ := hZ
  refine ⟨μ₁, μ₂, Complex.PartialBiholomorphism.ofSet Z.U Z.isOpen_U, hne,
    by simp [Z.zero_mem_U], by simp, by simp, fun p hp ↦ ?_⟩
  have hev : (Complex.PartialBiholomorphism.ofSet Z.U Z.isOpen_U :
      AmbientSpace → AmbientSpace) =ᶠ[𝓝 p] id :=
    Filter.eventually_of_mem (Z.isOpen_U.mem_nhds (by simpa using hp))
      fun _ _ ↦ Complex.PartialBiholomorphism.ofSet_apply _ _ _
  simp [hev.fderiv_eq, heq p (by simpa using hp)]

/-- Complex Fréchet derivative `DZ(0)` of `Z` at the origin. -/
noncomputable def jacobianAtZero (Z : HolomorphicVecField2) : AmbientSpace →L[ℂ] AmbientSpace :=
  fderiv ℂ Z.vec 0
lemma jacobianAtZero_def (Z : HolomorphicVecField2) : Z.jacobianAtZero = fderiv ℂ Z.vec 0 := by rfl
theorem differentiableAt_zero (Z : HolomorphicVecField2) : DifferentiableAt ℂ Z.vec 0 :=
  Z.differentiableOn_vec.differentiableAt (Z.isOpen_U.mem_nhds Z.zero_mem_U)

/-- Standard `2 × 2` complex matrix of a `ℂ`-linear endomorphism of `AmbientSpace`. -/
def toMatrix2 (L : AmbientSpace →ₗ[ℂ] AmbientSpace) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![zCoord (L (mkVec2 1 0)), zCoord (L (mkVec2 0 1))],
    ![wCoord (L (mkVec2 1 0)), wCoord (L (mkVec2 0 1))]]
lemma toMatrix2_def (L : AmbientSpace →ₗ[ℂ] AmbientSpace) :
    toMatrix2 L = Matrix.of ![![zCoord (L (mkVec2 1 0)), zCoord (L (mkVec2 0 1))],
      ![wCoord (L (mkVec2 1 0)), wCoord (L (mkVec2 0 1))]] := by rfl
@[simp, grind =] lemma toMatrix2_zero_zero (L : AmbientSpace →ₗ[ℂ] AmbientSpace) :
    toMatrix2 L 0 0 = zCoord (L (mkVec2 1 0)) := by rfl
@[simp, grind =] lemma toMatrix2_zero_one (L : AmbientSpace →ₗ[ℂ] AmbientSpace) :
    toMatrix2 L 0 1 = zCoord (L (mkVec2 0 1)) := by rfl
@[simp, grind =] lemma toMatrix2_one_zero (L : AmbientSpace →ₗ[ℂ] AmbientSpace) :
    toMatrix2 L 1 0 = wCoord (L (mkVec2 1 0)) := by rfl
@[simp, grind =] lemma toMatrix2_one_one (L : AmbientSpace →ₗ[ℂ] AmbientSpace) :
    toMatrix2 L 1 1 = wCoord (L (mkVec2 0 1)) := by rfl

/-- The `2 × 2` complex Jacobian matrix of `Z` at the origin. -/
noncomputable def jacobianMatrixAtZero (Z : HolomorphicVecField2) : Matrix (Fin 2) (Fin 2) ℂ :=
  toMatrix2 Z.jacobianAtZero.toLinearMap
lemma jacobianMatrixAtZero_def (Z : HolomorphicVecField2) :
    Z.jacobianMatrixAtZero = toMatrix2 Z.jacobianAtZero.toLinearMap := by rfl
private lemma euclideanBasis_eq (i : Fin 2) :
    (PiLp.basisFun 2 ℂ (Fin 2)) i = ![mkVec2 1 0, mkVec2 0 1] i := by
  rw [PiLp.basisFun_apply]
  fin_cases i <;> refine PiLp.ext fun j ↦ ?_ <;> fin_cases j <;> simp <;> rfl
theorem toMatrix2_eq_toMatrix (L : AmbientSpace →ₗ[ℂ] AmbientSpace) :
    toMatrix2 L =
      LinearMap.toMatrix (PiLp.basisFun 2 ℂ (Fin 2)) (PiLp.basisFun 2 ℂ (Fin 2)) L := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [toMatrix2, Matrix.of_apply, LinearMap.toMatrix_apply, PiLp.basisFun_repr,
      euclideanBasis_eq] <;> rfl
theorem det_toMatrix2 (L : AmbientSpace →ₗ[ℂ] AmbientSpace) :
    (toMatrix2 L).det = LinearMap.det L := by
  rw [toMatrix2_eq_toMatrix, LinearMap.det_toMatrix]
theorem toMatrix2_comp (L₁ L₂ : AmbientSpace →ₗ[ℂ] AmbientSpace) :
    toMatrix2 (L₁.comp L₂) = toMatrix2 L₁ * toMatrix2 L₂ := by
  rw [toMatrix2_eq_toMatrix, toMatrix2_eq_toMatrix, toMatrix2_eq_toMatrix,
    LinearMap.toMatrix_comp (PiLp.basisFun 2 ℂ (Fin 2)) (PiLp.basisFun 2 ℂ (Fin 2))
      (PiLp.basisFun 2 ℂ (Fin 2))]
@[simp, grind =] lemma jacobianAtZero_ofLinear (μ₁ μ₂ : ℂ) :
    (ofLinear μ₁ μ₂).jacobianAtZero = linearVecField μ₁ μ₂ :=
  (linearVecField μ₁ μ₂).fderiv
theorem toMatrix2_linearVecField (μ₁ μ₂ : ℂ) :
    toMatrix2 (linearVecField μ₁ μ₂).toLinearMap = Matrix.of ![![μ₁, 0], ![0, μ₂]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem det_linearVecField (μ₁ μ₂ : ℂ) :
    LinearMap.det (linearVecField μ₁ μ₂).toLinearMap = μ₁ * μ₂ := by
  rw [← det_toMatrix2, toMatrix2_linearVecField, Matrix.det_fin_two]; simp
@[simp, grind =] theorem trace_toMatrix2_linearVecField (μ₁ μ₂ : ℂ) :
    (toMatrix2 (linearVecField μ₁ μ₂).toLinearMap).trace = μ₁ + μ₂ := by
  rw [toMatrix2_linearVecField]; simp [Matrix.trace, Fin.sum_univ_two]

/-- Non-degeneracy of a singular point at `0`: `Z(0) = 0` and `det DZ(0) ≠ 0`. -/
def IsNonDegenerateAtZero (Z : HolomorphicVecField2) : Prop :=
  Z.IsSingularAtZero ∧ LinearMap.det Z.jacobianAtZero.toLinearMap ≠ 0
lemma isNonDegenerateAtZero_def (Z : HolomorphicVecField2) :
    Z.IsNonDegenerateAtZero =
      (Z.IsSingularAtZero ∧ LinearMap.det Z.jacobianAtZero.toLinearMap ≠ 0) := by rfl
@[simp, grind =] lemma isNonDegenerateAtZero_iff {Z : HolomorphicVecField2} :
    Z.IsNonDegenerateAtZero ↔
      Z.IsSingularAtZero ∧ LinearMap.det Z.jacobianAtZero.toLinearMap ≠ 0 := Iff.rfl
lemma isNonDegenerateAtZero_ofLinear_iff {μ₁ μ₂ : ℂ} :
    (ofLinear μ₁ μ₂).IsNonDegenerateAtZero ↔ μ₁ ≠ 0 ∧ μ₂ ≠ 0 := by
  rw [isNonDegenerateAtZero_iff, isSingularAtZero_iff, jacobianAtZero_ofLinear, det_linearVecField]
  simp

/-- Pushforward `Φ_* Z` of a holomorphic vector field `Z` under a local biholomorphism `Φ`. -/
noncomputable def pushforward (Z : HolomorphicVecField2)
    (Φ : Complex.PartialBiholomorphism AmbientSpace AmbientSpace)
    (h0 : (0 : AmbientSpace) ∈ Φ.source) (hsub : Φ.source ⊆ Z.U) (hfix : Φ 0 = 0) :
    HolomorphicVecField2 where
  U := Φ.target
  vec q := fderiv ℂ Φ (Φ.symm q) (Z.vec (Φ.symm q))
  isOpen_U := Φ.open_target
  zero_mem_U := hfix ▸ Φ.map_source h0
  differentiableOn_vec := by
    intro q hq; have hsq := Φ.map_target hq
    have hfd := (((Φ.differentiableOn.contDiffOn_of_finiteDimensional Φ.open_source
      (n := 2)).contDiffAt (Φ.open_source.mem_nhds hsq)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
    exact ((hfd.comp q (Φ.differentiableAt_symm hq)).clm_apply
      ((Z.differentiableOn_vec.differentiableAt (Z.isOpen_U.mem_nhds (hsub hsq))).comp q
        (Φ.differentiableAt_symm hq))).differentiableWithinAt
@[simp, grind =] lemma pushforward_U (Z : HolomorphicVecField2)
    (Φ : Complex.PartialBiholomorphism AmbientSpace AmbientSpace)
    (h0 : (0 : AmbientSpace) ∈ Φ.source) (hsub : Φ.source ⊆ Z.U) (hfix : Φ 0 = 0) :
    (Z.pushforward Φ h0 hsub hfix).U = Φ.target := by rfl
@[simp, grind =] lemma pushforward_vec_apply (Z : HolomorphicVecField2)
    (Φ : Complex.PartialBiholomorphism AmbientSpace AmbientSpace)
    (h0 : (0 : AmbientSpace) ∈ Φ.source) (hsub : Φ.source ⊆ Z.U) (hfix : Φ 0 = 0)
    (q : AmbientSpace) :
    (Z.pushforward Φ h0 hsub hfix).vec q = fderiv ℂ Φ (Φ.symm q) (Z.vec (Φ.symm q)) := by rfl

theorem jacobianAtZero_pushforward {Z : HolomorphicVecField2} (hZ0 : Z.IsSingularAtZero)
    (Φ : Complex.PartialBiholomorphism AmbientSpace AmbientSpace)
    (h0 : (0 : AmbientSpace) ∈ Φ.source) (hsub : Φ.source ⊆ Z.U) (hfix : Φ 0 = 0) :
    (Z.pushforward Φ h0 hsub hfix).jacobianAtZero =
      (Φ.fderivEquiv h0 : AmbientSpace →L[ℂ] AmbientSpace).comp
        (Z.jacobianAtZero.comp ((Φ.fderivEquiv h0).symm : AmbientSpace →L[ℂ] AmbientSpace)) := by
  have h0t : (0 : AmbientSpace) ∈ Φ.target := hfix ▸ Φ.map_source h0
  have hsymm0 : Φ.symm 0 = 0 := by simpa [hfix] using Φ.left_inv h0
  have hZsymm0 : Z.vec (Φ.symm 0) = 0 := by rw [hsymm0, isSingularAtZero_iff.mp hZ0]
  have hfd := (((Φ.differentiableOn.contDiffOn_of_finiteDimensional Φ.open_source
    (n := 2)).contDiffAt (Φ.open_source.mem_nhds (hsymm0.symm ▸ h0))).fderiv_right (m := 1)
    (by norm_num)).differentiableAt one_ne_zero
  have hsymm_diff := Φ.differentiableAt_symm h0t
  have h1 : HasFDerivAt Z.vec Z.jacobianAtZero (Φ.symm 0) := by
    rw [hsymm0]; exact Z.differentiableAt_zero.hasFDerivAt
  have hprod : HasFDerivAt (fun q ↦ fderiv ℂ Φ (Φ.symm q) (Z.vec (Φ.symm q)))
      ((fderiv ℂ Φ (Φ.symm 0)).comp (Z.jacobianAtZero.comp (fderiv ℂ Φ.symm 0)) +
        (fderiv ℂ (fun q ↦ fderiv ℂ Φ (Φ.symm q)) 0).flip (Z.vec (Φ.symm 0))) 0 :=
    (hfd.comp 0 hsymm_diff).hasFDerivAt.clm_apply (h1.comp 0 hsymm_diff.hasFDerivAt)
  rw [jacobianAtZero_def, show (Z.pushforward Φ h0 hsub hfix).vec =
      fun q ↦ fderiv ℂ Φ (Φ.symm q) (Z.vec (Φ.symm q)) from rfl, hprod.fderiv, hZsymm0]
  ext v <;> simp [hsymm0, hfix]

theorem jacobianAtZero_conj_of_pushforward_eq {Z₁ Z₂ : HolomorphicVecField2}
    (hZ₁ : Z₁.IsSingularAtZero)
    (Φ : Complex.PartialBiholomorphism AmbientSpace AmbientSpace)
    (h0 : (0 : AmbientSpace) ∈ Φ.source) (hsub : Φ.source ⊆ Z₁.U) (hfix : Φ 0 = 0)
    (hrel : ∀ p ∈ Φ.source, fderiv ℂ Φ p (Z₁.vec p) = Z₂.vec (Φ p)) :
    Z₂.jacobianAtZero.comp (Φ.fderivEquiv h0 : AmbientSpace →L[ℂ] AmbientSpace) =
      (Φ.fderivEquiv h0 : AmbientSpace →L[ℂ] AmbientSpace).comp Z₁.jacobianAtZero := by
  have hev : (Z₁.pushforward Φ h0 hsub hfix).vec =ᶠ[𝓝 0] Z₂.vec := by
    filter_upwards [Φ.open_target.mem_nhds (hfix ▸ Φ.map_source h0)] with q hq
    simp only [pushforward_vec_apply]
    rw [hrel (Φ.symm q) (Φ.map_target hq), Φ.right_inv hq]
  rw [jacobianAtZero_def, ← Filter.EventuallyEq.fderiv_eq hev, ← jacobianAtZero_def,
    jacobianAtZero_pushforward hZ₁ Φ h0 hsub hfix]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change (Φ.fderivEquiv h0) (Z₁.jacobianAtZero ((Φ.fderivEquiv h0).symm ((Φ.fderivEquiv h0) v))) =
    (Φ.fderivEquiv h0) (Z₁.jacobianAtZero v)
  rw [(Φ.fderivEquiv h0).symm_apply_apply]

theorem isNonDegenerateAtZero_pushforward_iff {Z : HolomorphicVecField2}
    (Φ : Complex.PartialBiholomorphism AmbientSpace AmbientSpace)
    (h0 : (0 : AmbientSpace) ∈ Φ.source) (hsub : Φ.source ⊆ Z.U) (hfix : Φ 0 = 0) :
    (Z.pushforward Φ h0 hsub hfix).IsNonDegenerateAtZero ↔ Z.IsNonDegenerateAtZero := by
  have hsymm0 : Φ.symm 0 = 0 := by simpa [hfix] using Φ.left_inv h0
  have hsing : (Z.pushforward Φ h0 hsub hfix).IsSingularAtZero ↔ Z.IsSingularAtZero := by
    simp only [isSingularAtZero_iff, pushforward_vec_apply, hsymm0]
    exact ⟨fun h ↦ (Φ.fderivEquiv h0).injective (by simpa using h), fun h ↦ by simp [h]⟩
  have hdet_eq : ∀ (hZ : Z.IsSingularAtZero),
      LinearMap.det (Z.pushforward Φ h0 hsub hfix).jacobianAtZero.toLinearMap =
        LinearMap.det Z.jacobianAtZero.toLinearMap := fun hZ ↦ by
    rw [jacobianAtZero_pushforward hZ Φ h0 hsub hfix]
    have hc : ((Φ.fderivEquiv h0 : AmbientSpace →L[ℂ] AmbientSpace).comp (Z.jacobianAtZero.comp
        ((Φ.fderivEquiv h0).symm : AmbientSpace →L[ℂ] AmbientSpace))).toLinearMap =
        (Φ.fderivEquiv h0).toLinearEquiv.toLinearMap.comp (Z.jacobianAtZero.toLinearMap.comp
          (Φ.fderivEquiv h0).toLinearEquiv.symm.toLinearMap) := LinearMap.ext fun _ ↦ rfl
    rw [hc, LinearMap.det_conj]
  exact ⟨fun ⟨hs, hd⟩ ↦ ⟨hsing.mp hs, hdet_eq (hsing.mp hs) ▸ hd⟩,
    fun ⟨hs, hd⟩ ↦ ⟨hsing.mpr hs, (hdet_eq hs).symm ▸ hd⟩⟩

/-- Multiplication `g • Z` of a holomorphic vector field `Z` by a holomorphic scalar function. -/
noncomputable def smulHolomorphic (Z : HolomorphicVecField2) (g : AmbientSpace → ℂ)
    (hg : DifferentiableOn ℂ g Z.U) : HolomorphicVecField2 where
  U := Z.U
  vec p := g p • Z.vec p
  isOpen_U := Z.isOpen_U
  zero_mem_U := Z.zero_mem_U
  differentiableOn_vec := fun p hp ↦ (hg p hp).smul (Z.differentiableOn_vec p hp)
@[simp, grind =] lemma smulHolomorphic_U (Z : HolomorphicVecField2) (g : AmbientSpace → ℂ)
    (hg : DifferentiableOn ℂ g Z.U) : (Z.smulHolomorphic g hg).U = Z.U := by rfl
@[simp, grind =] lemma smulHolomorphic_vec_apply (Z : HolomorphicVecField2) (g : AmbientSpace → ℂ)
    (hg : DifferentiableOn ℂ g Z.U) (p : AmbientSpace) :
    (Z.smulHolomorphic g hg).vec p = g p • Z.vec p := by rfl
theorem jacobianAtZero_smulHolomorphic {Z : HolomorphicVecField2} (hZ0 : Z.IsSingularAtZero)
    {g : AmbientSpace → ℂ} (hg : DifferentiableOn ℂ g Z.U) :
    (Z.smulHolomorphic g hg).jacobianAtZero = g 0 • Z.jacobianAtZero := by
  have hsmul := (hg.differentiableAt (Z.isOpen_U.mem_nhds Z.zero_mem_U)).hasFDerivAt.smul
    Z.differentiableAt_zero.hasFDerivAt
  rw [jacobianAtZero_def]
  change fderiv ℂ (g • Z.vec) 0 = g 0 • Z.jacobianAtZero
  rw [hsmul.fderiv, isSingularAtZero_iff.mp hZ0]
  ext v <;> simp [jacobianAtZero_def]

end HolomorphicVecField2

theorem eigenvalueRatio_mul_left {c : ℂ} (hc : c ≠ 0) (μ₁ μ₂ : ℂ) :
    (c * μ₁) / (c * μ₂) = μ₁ / μ₂ := mul_div_mul_left μ₁ μ₂ hc

/-- Hyperbolic eigenvalue-ratio condition `λ ∈ ℂ \ ℝ` (equivalently `Im λ ≠ 0`). -/
def IsHyperbolicRatio (lam : ℂ) : Prop := lam ≠ 0 ∧ ∀ r : ℝ, lam ≠ (r : ℂ)
lemma isHyperbolicRatio_def (lam : ℂ) :
    IsHyperbolicRatio lam = (lam ≠ 0 ∧ ∀ r : ℝ, lam ≠ (r : ℂ)) := by rfl
@[simp, grind =] lemma isHyperbolicRatio_iff {lam : ℂ} :
    IsHyperbolicRatio lam ↔ lam ≠ 0 ∧ ∀ r : ℝ, lam ≠ (r : ℂ) := Iff.rfl

/-- Non-hyperbolic eigenvalue-ratio condition `λ ∈ ℝ \ {0}`. -/
def IsNonHyperbolicRatio (lam : ℂ) : Prop := ∃ r : ℝ, r ≠ 0 ∧ lam = (r : ℂ)
lemma isNonHyperbolicRatio_def (lam : ℂ) :
    IsNonHyperbolicRatio lam = ∃ r : ℝ, r ≠ 0 ∧ lam = (r : ℂ) := by rfl
@[simp, grind =] lemma isNonHyperbolicRatio_iff {lam : ℂ} :
    IsNonHyperbolicRatio lam ↔ ∃ r : ℝ, r ≠ 0 ∧ lam = (r : ℂ) := Iff.rfl

/-- Poincaré domain condition `λ ∈ ℂ \ ℝ_{≤ 0}` on the eigenvalue ratio. -/
def InPoincareDomain (lam : ℂ) : Prop := lam ≠ 0 ∧ ¬ ∃ r : ℝ, r ≤ 0 ∧ lam = (r : ℂ)
lemma inPoincareDomain_def (lam : ℂ) :
    InPoincareDomain lam = (lam ≠ 0 ∧ ¬ ∃ r : ℝ, r ≤ 0 ∧ lam = (r : ℂ)) := by rfl
@[simp, grind =] lemma inPoincareDomain_iff {lam : ℂ} :
    InPoincareDomain lam ↔ lam ≠ 0 ∧ ¬ ∃ r : ℝ, r ≤ 0 ∧ lam = (r : ℂ) := Iff.rfl

/-- Siegel domain condition `λ ∈ ℝ_{< 0}` on the eigenvalue ratio. -/
def InSiegelDomain (lam : ℂ) : Prop := ∃ r : ℝ, r < 0 ∧ lam = (r : ℂ)
lemma inSiegelDomain_def (lam : ℂ) :
    InSiegelDomain lam = ∃ r : ℝ, r < 0 ∧ lam = (r : ℂ) := by rfl
@[simp, grind =] lemma inSiegelDomain_iff {lam : ℂ} :
    InSiegelDomain lam ↔ ∃ r : ℝ, r < 0 ∧ lam = (r : ℂ) := Iff.rfl

theorem isHyperbolicRatio_inv_iff {lam : ℂ} :
    IsHyperbolicRatio lam⁻¹ ↔ IsHyperbolicRatio lam :=
  ⟨fun ⟨h, hr⟩ ↦ ⟨fun h0 ↦ h (by simp [h0]), fun r eq ↦ hr r⁻¹ (by rw [eq, Complex.ofReal_inv])⟩,
   fun ⟨h, hr⟩ ↦ ⟨inv_ne_zero h, fun r eq ↦ hr r⁻¹ (by rw [Complex.ofReal_inv, ← eq, inv_inv])⟩⟩
theorem isNonHyperbolicRatio_inv_iff {lam : ℂ} :
    IsNonHyperbolicRatio lam⁻¹ ↔ IsNonHyperbolicRatio lam :=
  ⟨fun ⟨r, hr, h⟩ ↦ ⟨r⁻¹, inv_ne_zero hr, by rw [Complex.ofReal_inv, ← h, inv_inv]⟩,
   fun ⟨r, hr, h⟩ ↦ ⟨r⁻¹, inv_ne_zero hr, by rw [h, Complex.ofReal_inv]⟩⟩
theorem inPoincareDomain_inv_iff {lam : ℂ} :
    InPoincareDomain lam⁻¹ ↔ InPoincareDomain lam := by
  constructor <;> rintro ⟨hne, hnr⟩
  · refine ⟨fun h0 ↦ hne (by simp [h0]), fun ⟨r, hr, h⟩ ↦ hnr ⟨r⁻¹, (inv_lt_zero.mpr
      (lt_of_le_of_ne hr (fun h0 ↦ hne (by simpa [h0] using h)))).le,
      by rw [h, Complex.ofReal_inv]⟩⟩
  · refine ⟨inv_ne_zero hne, fun ⟨r, hr, h⟩ ↦ hnr ⟨r⁻¹, (inv_lt_zero.mpr
      (lt_of_le_of_ne hr (fun h0 ↦ hne (inv_eq_zero.mp (by simpa [h0] using h))))).le,
      by rw [Complex.ofReal_inv, ← h, inv_inv]⟩⟩
theorem inSiegelDomain_inv_iff {lam : ℂ} :
    InSiegelDomain lam⁻¹ ↔ InSiegelDomain lam :=
  ⟨fun ⟨r, hr, h⟩ ↦ ⟨r⁻¹, inv_lt_zero.mpr hr, by rw [Complex.ofReal_inv, ← h, inv_inv]⟩,
   fun ⟨r, hr, h⟩ ↦ ⟨r⁻¹, inv_lt_zero.mpr hr, by rw [h, Complex.ofReal_inv]⟩⟩

theorem sym2_eigenvalueRatio_eq_of_conj {μ₁ μ₂ ν₁ ν₂ : ℂ}
    (E : AmbientSpace ≃ₗ[ℂ] AmbientSpace)
    (hconj : (linearVecField ν₁ ν₂).toLinearMap.comp E.toLinearMap =
      E.toLinearMap.comp (linearVecField μ₁ μ₂).toLinearMap) :
    s(μ₁ / μ₂, μ₂ / μ₁) = s(ν₁ / ν₂, ν₂ / ν₁) := by
  have heq : E.symm.toLinearMap.comp ((linearVecField ν₁ ν₂).toLinearMap.comp E.toLinearMap) =
      (linearVecField μ₁ μ₂).toLinearMap := LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [show (linearVecField ν₁ ν₂).toLinearMap (E v) = E ((linearVecField μ₁ μ₂).toLinearMap v)
      from LinearMap.congr_fun hconj v, E.symm_apply_apply]
  have hdet : ν₁ * ν₂ = μ₁ * μ₂ := by
    have hd := congrArg LinearMap.det heq
    rw [show E.toLinearMap = E.symm.symm.toLinearMap from rfl, LinearMap.det_conj,
      HolomorphicVecField2.det_linearVecField, HolomorphicVecField2.det_linearVecField] at hd
    exact hd
  have htr : ν₁ + ν₂ = μ₁ + μ₂ := by
    have hm := congrArg HolomorphicVecField2.toMatrix2 heq
    rw [HolomorphicVecField2.toMatrix2_comp, HolomorphicVecField2.toMatrix2_comp] at hm
    have htr_m := congrArg Matrix.trace hm
    rw [Matrix.trace_mul_comm, mul_assoc, ← HolomorphicVecField2.toMatrix2_comp,
      show E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id from LinearMap.ext (by simp),
      HolomorphicVecField2.toMatrix2_eq_toMatrix LinearMap.id, LinearMap.toMatrix_id, mul_one,
      HolomorphicVecField2.trace_toMatrix2_linearVecField,
      HolomorphicVecField2.trace_toMatrix2_linearVecField] at htr_m
    exact htr_m
  rcases mul_eq_zero.mp (by linear_combination ν₁ * htr - hdet : (ν₁ - μ₁) * (ν₁ - μ₂) = 0)
    with h1 | h2
  · have hν₁ : ν₁ = μ₁ := sub_eq_zero.mp h1
    rw [hν₁, show ν₂ = μ₂ by linear_combination htr - hν₁]
  · have hν₁ : ν₁ = μ₂ := sub_eq_zero.mp h2
    rw [hν₁, show ν₂ = μ₁ by linear_combination htr - hν₁, Sym2.eq_swap]

/-- Set of Poincaré–Dulac resonance multi-indices `(m₁, m₂, j)` with `m₁, m₂ ≥ 1` and
`m₁ μ₁ + m₂ μ₂ - μ_j = 0`. -/
def resonanceSet (μ₁ μ₂ : ℂ) : Set (ℕ × ℕ × Fin 2) :=
  {p | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ (p.1 : ℂ) * μ₁ + (p.2.1 : ℂ) * μ₂ - ![μ₁, μ₂] p.2.2 = 0}
lemma resonanceSet_def (μ₁ μ₂ : ℂ) :
    resonanceSet μ₁ μ₂ =
      {p | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧
        (p.1 : ℂ) * μ₁ + (p.2.1 : ℂ) * μ₂ - ![μ₁, μ₂] p.2.2 = 0} := by rfl
@[simp, grind =] lemma mem_resonanceSet_iff {μ₁ μ₂ : ℂ} {p : ℕ × ℕ × Fin 2} :
    p ∈ resonanceSet μ₁ μ₂ ↔
      1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ (p.1 : ℂ) * μ₁ + (p.2.1 : ℂ) * μ₂ - ![μ₁, μ₂] p.2.2 = 0 := Iff.rfl

/-- Set of Poincaré–Siegel denominators `m₁ μ₁ + m₂ μ₂ - μ_j` with `m₁, m₂ ≥ 1`. -/
def smallDivisorSet (μ₁ μ₂ : ℂ) : Set ℂ :=
  {w | ∃ (m₁ m₂ : ℕ) (j : Fin 2),
    1 ≤ m₁ ∧ 1 ≤ m₂ ∧ w = (m₁ : ℂ) * μ₁ + (m₂ : ℂ) * μ₂ - ![μ₁, μ₂] j}
lemma smallDivisorSet_def (μ₁ μ₂ : ℂ) :
    smallDivisorSet μ₁ μ₂ = {w | ∃ (m₁ m₂ : ℕ) (j : Fin 2),
      1 ≤ m₁ ∧ 1 ≤ m₂ ∧ w = (m₁ : ℂ) * μ₁ + (m₂ : ℂ) * μ₂ - ![μ₁, μ₂] j} := by rfl
@[simp, grind =] lemma mem_smallDivisorSet_iff {μ₁ μ₂ w : ℂ} :
    w ∈ smallDivisorSet μ₁ μ₂ ↔ ∃ (m₁ m₂ : ℕ) (j : Fin 2),
      1 ≤ m₁ ∧ 1 ≤ m₂ ∧ w = (m₁ : ℂ) * μ₁ + (m₂ : ℂ) * μ₂ - ![μ₁, μ₂] j := Iff.rfl

theorem zero_mem_closure_smallDivisorSet_iff {μ₁ μ₂ : ℂ} (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) :
    (0 : ℂ) ∈ closure (smallDivisorSet μ₁ μ₂) ↔ InSiegelDomain (μ₁ / μ₂) := by
  set lam : ℂ := μ₁ / μ₂
  have hlam0 : lam ≠ 0 := div_ne_zero hμ₁ hμ₂
  have hμ₁_eq : μ₁ = lam * μ₂ := (div_mul_cancel₀ μ₁ hμ₂).symm
  constructor
  · intro hcl; by_contra hns
    have hgt : -‖lam‖ < lam.re := by
      by_contra hle; push Not at hle
      have him0 : lam.im = 0 := sq_eq_zero_iff.mp (le_antisymm (by
        have := Complex.normSq_apply lam; rw [Complex.normSq_eq_norm_sq] at this
        nlinarith [norm_nonneg lam]) (sq_nonneg _))
      exact hns ⟨lam.re, lt_of_le_of_ne (by linarith [norm_nonneg lam])
        fun h0 ↦ hlam0 (Complex.ext (by simp [h0]) him0), Complex.ext rfl (by simp [him0])⟩
    set u : ℂ := lam / (‖lam‖ : ℂ) + 1
    have hu_re : (starRingEnd ℂ u).re = lam.re / ‖lam‖ + 1 := by simp [u, Complex.div_ofReal_re]
    have hu_pos : 0 < lam.re / ‖lam‖ + 1 := by
      have hn := norm_pos_iff.mpr hlam0
      rw [div_add_one hn.ne', div_pos_iff_of_pos_right hn]; linarith
    have hul_re : (starRingEnd ℂ u * lam).re = ‖lam‖ + lam.re := by
      have h1 : starRingEnd ℂ u * lam = (‖lam‖ : ℂ) + lam := by
        simp only [u, map_add, map_div₀, Complex.conj_ofReal, map_one, add_mul,
          div_mul_eq_mul_div, one_mul]
        rw [mul_comm (starRingEnd ℂ lam), Complex.mul_conj', ← Complex.ofReal_pow, sq,
          ← Complex.ofReal_div, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hlam0)]
      simp [h1]
    set δ : ℝ := min (lam.re / ‖lam‖ + 1) (‖lam‖ + lam.re)
    have hδ_pos : 0 < δ := lt_min hu_pos (by linarith)
    have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun hu0 ↦ by
      have h0 : (starRingEnd ℂ u).re = 0 := by simp [hu0]
      linarith [hu_re ▸ h0]
    obtain ⟨_, ⟨m₁, m₂, j, hm₁, hm₂, rfl⟩, hw_dist⟩ :=
      Metric.mem_closure_iff.mp hcl (δ * ‖μ₂‖ / (2 * ‖u‖)) (by positivity)
    have hre_add : ∀ a b : ℝ, (starRingEnd ℂ u * ((a : ℂ) * lam + (b : ℂ))).re =
        a * (‖lam‖ + lam.re) + b * (lam.re / ‖lam‖ + 1) := fun a b ↦ by
      rw [mul_add, Complex.add_re, show starRingEnd ℂ u * ((a : ℂ) * lam) =
        (a : ℂ) * (starRingEnd ℂ u * lam) by ring, Complex.re_ofReal_mul,
        mul_comm (starRingEnd ℂ u) (b : ℂ), Complex.re_ofReal_mul, hul_re, hu_re]
    set q : ℂ := if j = 0 then ((m₁ - 1 : ℕ) : ℂ) * lam + (m₂ : ℂ)
      else (m₁ : ℂ) * lam + ((m₂ - 1 : ℕ) : ℂ)
    have hfactor : (m₁ : ℂ) * μ₁ + (m₂ : ℂ) * μ₂ - ![μ₁, μ₂] j = μ₂ * q := by
      fin_cases j <;> simp [q, Nat.cast_sub, hm₁, hm₂, hμ₁_eq] <;> ring
    have hq_re : δ ≤ (starRingEnd ℂ u * q).re := by
      have hml := min_le_left (lam.re / ‖lam‖ + 1) (‖lam‖ + lam.re)
      have hmr := min_le_right (lam.re / ‖lam‖ + 1) (‖lam‖ + lam.re)
      fin_cases j
      · dsimp [q]
        rw [show ((↑(m₁ - 1) : ℂ) * lam + (m₂ : ℂ)) =
          (((m₁ - 1 : ℕ) : ℝ) : ℂ) * lam + ((m₂ : ℝ) : ℂ) by norm_cast, hre_add]
        have : (0 : ℝ) ≤ ((m₁ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have : (1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm₂
        nlinarith
      · dsimp [q]
        rw [show ((m₁ : ℂ) * lam + (↑(m₂ - 1) : ℂ)) =
          ((m₁ : ℝ) : ℂ) * lam + (((m₂ - 1 : ℕ) : ℝ) : ℂ) by norm_cast, hre_add]
        have : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁
        have : (0 : ℝ) ≤ ((m₂ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
    have hw_norm : δ * ‖μ₂‖ / ‖u‖ ≤ ‖(m₁ : ℂ) * μ₁ + (m₂ : ℂ) * μ₂ - ![μ₁, μ₂] j‖ := by
      rw [hfactor, norm_mul, mul_comm ‖μ₂‖, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hu_norm_pos).mpr
        (hq_re.trans ((Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj]))))
        (norm_nonneg μ₂)
    rw [dist_zero_left] at hw_dist
    have hpos : 0 < δ * ‖μ₂‖ / ‖u‖ := by
      have := norm_pos_iff.mpr hμ₂
      positivity
    have hlt := lt_of_le_of_lt hw_norm hw_dist
    rw [show δ * ‖μ₂‖ / (2 * ‖u‖) = (δ * ‖μ₂‖ / ‖u‖) / 2 by ring] at hlt
    linarith
  · rintro ⟨r, hr_neg, hrlam⟩; rw [Metric.mem_closure_iff]; intro ε hε
    set ξ : ℝ := -r
    have hξ_pos : 0 < ξ := neg_pos.mpr hr_neg
    obtain ⟨q₀, hq₀⟩ := exists_nat_gt (2 / ξ)
    obtain ⟨N, hN⟩ := exists_nat_gt (‖μ₂‖ / ε)
    have hqξ : 2 < (q₀ : ℝ) * ξ := (div_lt_iff₀ hξ_pos).mp hq₀
    obtain ⟨j, k, hk_pos, _, happrox⟩ :=
      Real.exists_int_int_abs_mul_sub_le ((q₀ : ℝ) * ξ) (Nat.succ_pos N)
    lift k to ℕ using hk_pos.le
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by exact_mod_cast hk_pos : 0 < k)
    have hj_gt1 : (1 : ℝ) < (j : ℝ) := by
      have h1 : |(k : ℝ) * ((q₀ : ℝ) * ξ) - (j : ℝ)| ≤ 1 := le_trans happrox
        (div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_left 1 (N.succ)) (by positivity))
      nlinarith [(abs_le.mp h1).2]
    lift j to ℕ using (by exact_mod_cast (by linarith : (0 : ℝ) < (j : ℝ)).le : 0 ≤ j)
    refine ⟨(k * q₀ + 1 : ℕ) * μ₁ + (j : ℕ) * μ₂ - ![μ₁, μ₂] 0,
      ⟨k * q₀ + 1, j, 0, Nat.le_add_left 1 _, by exact_mod_cast hj_gt1.le, rfl⟩, ?_⟩
    have hw_eq : ((k * q₀ + 1 : ℕ) : ℂ) * μ₁ + (j : ℂ) * μ₂ - ![μ₁, μ₂] 0 =
        μ₂ * (((-(k : ℝ) * ((q₀ : ℝ) * ξ) + (j : ℝ)) : ℝ) : ℂ) := by
      simp only [Matrix.cons_val_zero, hμ₁_eq, hrlam, ξ]; push_cast; ring
    rw [dist_zero_left, hw_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show -(k : ℝ) * ((q₀ : ℝ) * ξ) + (j : ℝ) = -((k : ℝ) * ((q₀ : ℝ) * ξ) - (j : ℝ)) by ring,
      abs_neg]
    have hμ₂_pos : 0 < ‖μ₂‖ := norm_pos_iff.mpr hμ₂
    have hN_lt : ‖μ₂‖ / ε < ((N + 1 : ℕ) + 1 : ℝ) := by push_cast at *; linarith
    calc ‖μ₂‖ * |(k : ℝ) * ((q₀ : ℝ) * ξ) - (j : ℝ)|
        ≤ ‖μ₂‖ * (1 / ((N + 1 : ℕ) + 1 : ℝ)) := mul_le_mul_of_nonneg_left happrox hμ₂_pos.le
      _ < ‖μ₂‖ * (ε / ‖μ₂‖) := mul_lt_mul_of_pos_left
          (by simpa using inv_strictAnti₀ (div_pos hμ₂_pos hε) hN_lt) hμ₂_pos
      _ = ε := mul_div_cancel₀ ε hμ₂_pos.ne'

theorem accPt_zero_smallDivisorSet_iff_of_nonresonant {μ₁ μ₂ : ℂ}
    (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (hres : resonanceSet μ₁ μ₂ = ∅) :
    AccPt (0 : ℂ) (𝓟 (smallDivisorSet μ₁ μ₂)) ↔ InSiegelDomain (μ₁ / μ₂) := by
  have h0_notMem : (0 : ℂ) ∉ smallDivisorSet μ₁ μ₂ := fun ⟨m₁, m₂, j, hm₁, hm₂, h0⟩ ↦ by
    have hmem : (m₁, m₂, j) ∈ resonanceSet μ₁ μ₂ := ⟨hm₁, hm₂, h0.symm⟩
    rw [hres] at hmem; exact hmem
  rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt,
    sdiff_singleton_eq_self h0_notMem, zero_mem_closure_smallDivisorSet_iff hμ₁ hμ₂]

end Papers.arxiv_2011_05909
end
