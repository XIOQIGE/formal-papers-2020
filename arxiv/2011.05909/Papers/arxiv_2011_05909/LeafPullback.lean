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

public import Papers.arxiv_2011_05909.DirectedHarmonicCurrents
public import Papers.arxiv_2011_05909.FlowBoxDisintegration
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Distribution.TestFunction.Pullback

/-!
# Leaf Pullbacks, `dd^c` Harmonicity, and Linear Coordinate Reductions

This module bridges directed harmonic currents on `linearFoliation lam hlam 1` to
Berndtsson–Sibony leafwise harmonic disintegration and establishes the coordinate-swap equivalence
reducing `|λ| > 1` to `0 < |λ| ≤ 1`:

1. Plaque-tangent collinearity (`covector_apply_smul_complexLine`,
   `isPlaqueNonnegForm_linearFoliation_iff`, `apply_punctured_eq_of_eq_on_linearVecField`).
2. The leaf Jacobian `leafJacobian`, the Radon–Nikodym relation between `kahlerMeasure T` and
   `posCovectorMeasure T zCoordCLM` away from `{z = 0}`, and the pullback of `dd^c`-closedness
   along any partial biholomorphism restricting `coveringMap lam` (`harmPullbackMeasure`,
   `integral_laplacian_mul_harmPullbackMeasure_eq_zero`, `kahlerMeasure_map_symm_eq_withDensity`).
3. Varying-basepoint uniqueness (`unique_flowBox_harmonic_disintegration_varying`) and existence
   (`exists_flowBox_harmonic_disintegration_varying`) for gluing across open covers.
4. Transfer of directed harmonicity, finite mass, separatrix non-concentration, trivial-extension
   `dd^c`-closedness, and Lelong numbers under `coordSwapCLE : (z, w) ↦ (w, z)`.
-/

public section
noncomputable section

open Complex Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal

namespace Papers.arxiv_2011_05909

/-! ### 1. Complex-Line Scaling and Plaque-Tangent Uniqueness -/

/-- Canonical equality between `(linearFoliation lam hlam 1 zero_lt_one).regOpens` and
`puncturedBidiscOpens`. -/
theorem linearFoliation_regOpens_eq (lam : ℂ) (hlam : lam ≠ 0) :
    (linearFoliation lam hlam 1 zero_lt_one).regOpens = puncturedBidiscOpens := by
  ext p; simp [unitBidisc_def, puncturedBidisc_def]

/-- A `2`-covector on `AmbientSpace` scales by `‖c‖²` on `![c • u, I • (c • u)]`. -/
theorem covector_apply_smul_complexLine (A : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) (c : ℂ)
    (u : AmbientSpace) :
    A ![c • u, Complex.I • (c • u)] = ((‖c‖ ^ 2 : ℝ) : ℂ) • A ![u, Complex.I • u] := by
  have hc1 : c • u = c.re • u + c.im • (Complex.I • u) := by
    have h1 : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    conv_lhs => rw [h1, add_smul, mul_smul]
    rfl
  have hc2 : Complex.I • (c • u) = (-c.im) • u + c.re • (Complex.I • u) := by
    have h1 : Complex.I * c = ((-c.im : ℝ) : ℂ) + (c.re : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [← mul_smul, h1, add_smul, mul_smul]
    rfl
  have hswap : A ![Complex.I • u, u] = -A ![u, Complex.I • u] := by
    have hp : (![Complex.I • u, u] : Fin 2 → AmbientSpace) =
        ![u, Complex.I • u] ∘ Equiv.swap 0 1 := funext fun i ↦ by fin_cases i <;> rfl
    rw [hp]
    exact A.toAlternatingMap.map_swap (v := ![u, Complex.I • u]) (by decide : (0 : Fin 2) ≠ 1)
  have hdiag : ∀ v : AmbientSpace, A ![v, v] = 0 := fun v ↦
    A.map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl (by decide)
  rw [show (![c • u, Complex.I • (c • u)] : Fin 2 → AmbientSpace) =
    ![c.re • u + c.im • (Complex.I • u), (-c.im) • u + c.re • (Complex.I • u)] from
    funext fun i ↦ by fin_cases i <;> [exact hc1; exact hc2]]
  have hsplit : A ![c.re • u + c.im • (Complex.I • u),
      (-c.im) • u + c.re • (Complex.I • u)] =
      c.re • (A ![u, (-c.im) • u + c.re • (Complex.I • u)]) +
        c.im • (A ![Complex.I • u, (-c.im) • u + c.re • (Complex.I • u)]) := by
    change A.toAlternatingMap.curryLeft (c.re • u + c.im • (Complex.I • u))
      ![(-c.im) • u + c.re • (Complex.I • u)] = _
    rw [map_add, map_smul, map_smul]; rfl
  have h2_add (v0 x y : AmbientSpace) : A ![v0, x + y] = A ![v0, x] + A ![v0, y] := by
    have h := A.toAlternatingMap.map_update_add ![v0, 0] 1 x y
    simpa [show ∀ z, Function.update ![v0, 0] 1 z = ![v0, z] from fun z ↦
      funext fun i ↦ by fin_cases i <;> rfl] using h
  have h2_smul (v0 : AmbientSpace) (r : ℝ) (x : AmbientSpace) :
      A ![v0, r • x] = r • A ![v0, x] := by
    have h := A.toAlternatingMap.map_update_smul ![v0, 0] 1 r x
    simpa [show ∀ z, Function.update ![v0, 0] 1 z = ![v0, z] from fun z ↦
      funext fun i ↦ by fin_cases i <;> rfl] using h
  have hsplit1 : A ![u, (-c.im) • u + c.re • (Complex.I • u)] =
      (-c.im) • A ![u, u] + c.re • A ![u, Complex.I • u] := by
    rw [h2_add, h2_smul, h2_smul]
  have hsplit2 : A ![Complex.I • u, (-c.im) • u + c.re • (Complex.I • u)] =
      (-c.im) • A ![Complex.I • u, u] + c.re • A ![Complex.I • u, Complex.I • u] := by
    rw [h2_add, h2_smul, h2_smul]
  rw [hsplit, hsplit1, hsplit2, hdiag u, hdiag (Complex.I • u), hswap]
  have hre_sq : c.re * c.re + c.im * c.im = ‖c‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [smul_zero, zero_add, add_zero, smul_neg, neg_smul, neg_neg, smul_smul,
    ← add_smul, hre_sq]
  rw [Complex.real_smul, smul_eq_mul]

lemma deriv_zLinearInvChart_eq (lam z₀ b t : ℂ) :
    deriv (fun z ↦ zLinearInvChart lam z₀ (z, t)) b =
      linearVecField 1 lam (zLinearInvChart lam z₀ (b, t)) := by
  have hd1 : HasDerivAt (fun z : ℂ ↦ z₀ * Complex.exp z) (z₀ * Complex.exp b) b := by
    simpa using (Complex.hasDerivAt_exp b).const_mul z₀
  have hd2 : HasDerivAt (fun z : ℂ ↦ t * Complex.exp (lam * z))
      (lam * (t * Complex.exp (lam * b))) b := by
    have hmul : HasDerivAt (fun z : ℂ ↦ lam * z) lam b := by
      simpa using (hasDerivAt_id b).const_mul lam
    simpa [mul_assoc, mul_left_comm, mul_comm] using (hmul.cexp).const_mul t
  rw [zLinearInvChart_def, (HasDerivAt.mkVec2 hd1 hd2).deriv]
  apply ambientSpace_ext <;> simp [linearVecField_apply]

lemma deriv_linearAtlasChart_invChart {lam : ℂ} (hlam : lam ≠ 0) {R : ℝ}
    (i : LinearAtlasIdx lam R) (b t : ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ deriv (fun z ↦ (linearAtlasChart lam i).invChart (z, t)) b =
      c • linearVecField 1 lam ((linearAtlasChart lam i).invChart (b, t)) := by
  cases i with
  | inl P =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [linearAtlasChart_inl, zLinearFlowBox_invChart, one_smul] using
      deriv_zLinearInvChart_eq lam P.z₀ b t
  | inr Q =>
    refine ⟨lam⁻¹, inv_ne_zero hlam, ?_⟩
    have hd1 : HasDerivAt (fun z : ℂ ↦ Q.z₀ * Complex.exp z) (Q.z₀ * Complex.exp b) b := by
      simpa using (Complex.hasDerivAt_exp b).const_mul Q.z₀
    have hd2 : HasDerivAt (fun z : ℂ ↦ t * Complex.exp (lam⁻¹ * z))
        (lam⁻¹ * (t * Complex.exp (lam⁻¹ * b))) b := by
      have hmul : HasDerivAt (fun z : ℂ ↦ lam⁻¹ * z) lam⁻¹ b := by
        simpa using (hasDerivAt_id b).const_mul lam⁻¹
      simpa [mul_assoc, mul_left_comm, mul_comm] using (hmul.cexp).const_mul t
    have heq_fn : (fun z ↦ (linearAtlasChart lam (Sum.inr Q)).invChart (z, t)) =
        fun z ↦ mkVec2 (t * Complex.exp (lam⁻¹ * z)) (Q.z₀ * Complex.exp z) := by
      ext z <;> simp
    rw [heq_fn, (HasDerivAt.mkVec2 hd2 hd1).deriv]
    apply ambientSpace_ext
    · simp [linearVecField_apply]
    · simp [linearVecField_apply, hlam]

lemma deriv_leafParam_eq_smul_linearVecField (lam α ζ : ℂ) :
    deriv (leafParam lam α) ζ = Complex.I • linearVecField 1 lam (leafParam lam α ζ) := by
  rw [(hasDerivAt_leafParam lam α ζ).deriv]
  apply ambientSpace_ext
  · simp [linearVecField_apply, zCoord_leafParam]
  · simp [linearVecField_apply, wCoord_leafParam]; ring

/-- On the regular locus `puncturedBidisc` of `linearFoliation lam hlam 1`, a test `2`-form is
plaque-nonnegative iff it evaluates real-nonnegatively along `![Z(p), i Z(p)]` for
`Z = linearVecField 1 lam` at every `p ∈ puncturedBidisc`. -/
theorem isPlaqueNonnegForm_linearFoliation_iff {lam : ℂ} (hlam : lam ≠ 0)
    (ω : 𝓓((linearFoliation lam hlam 1 zero_lt_one).regOpens,
      AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)) :
    IsPlaqueNonnegForm (linearFoliation lam hlam 1 zero_lt_one) ω ↔
      ∀ p ∈ puncturedBidisc,
        (ω p ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p]).im = 0 ∧
          0 ≤ (ω p ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p]).re := by
  set F := linearFoliation lam hlam 1 zero_lt_one
  rw [isPlaqueNonnegForm_iff]; constructor
  · intro hω p hp
    have hp_dom : p ∈ bidisc 1 \ {0} := by
      simpa [unitBidisc_def, puncturedBidisc_def] using hp
    rw [← F.iUnion_dom, mem_iUnion] at hp_dom
    obtain ⟨i, hi⟩ := hp_dom
    set b := ((F.charts i).chart p).1
    set t := ((F.charts i).chart p).2
    have hbt := (F.charts i).mapsTo_chart hi
    have hinv : (F.charts i).invChart (b, t) = p := (F.charts i).leftInvOn hi
    obtain ⟨c, hc0, hv⟩ := deriv_linearAtlasChart_invChart hlam (R := 1) i b t
    have hc_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc0)
    have hpl := hω i b hbt.1 t hbt.2
    dsimp only at hpl
    have hv' : deriv (fun z ↦ (F.charts i).invChart (z, t)) b =
        c • linearVecField 1 lam p := by
      dsimp only [F] at hv ⊢
      rw [linearFoliation_charts] at *
      rw [hinv] at hv
      exact hv
    rw [hinv, hv', covector_apply_smul_complexLine, smul_eq_mul] at hpl
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.mul_re, sub_zero, mul_eq_zero, mul_nonneg_iff_of_pos_left hc_pos,
      hc_pos.ne', false_or] at hpl
    exact hpl
  · intro hω i b hb t ht
    dsimp only
    set p := (F.charts i).invChart (b, t)
    have hp_dom : p ∈ (F.charts i).dom := (F.charts i).mapsTo_invChart ⟨hb, ht⟩
    have hp_punc : p ∈ puncturedBidisc := by
      have hp_reg := F.dom_subset_reg i hp_dom
      simpa [unitBidisc_def, puncturedBidisc_def] using hp_reg
    obtain ⟨c, _, hv⟩ := deriv_linearAtlasChart_invChart hlam (R := 1) i b t
    have hp' : (linearAtlasChart lam (R := 1) i).invChart (b, t) = p := rfl
    have hv' : deriv (fun z ↦ (F.charts i).invChart (z, t)) b =
        c • linearVecField 1 lam p := by
      dsimp only [F]
      rw [linearFoliation_charts, ← hp']
      exact hv
    rw [hv', covector_apply_smul_complexLine, smul_eq_mul]
    have h0 := hω p hp_punc
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.mul_re, sub_zero]
    exact ⟨by simp [h0.1], mul_nonneg (sq_nonneg _) h0.2⟩

/-- Any two test `2`-forms on `F.regOpens` agreeing pointwise along `![Z(p), i Z(p)]`
(`Z = linearVecField 1 lam`) receive equal pairing against a directed harmonic current `T`. -/
theorem IsDirectedHarmonicCurrent.apply_eq_of_eq_on_linearVecField {lam : ℂ} (hlam : lam ≠ 0)
    {T : Distribution.CurrentDim (linearFoliation lam hlam 1 zero_lt_one).regOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation lam hlam 1 zero_lt_one) T)
    {ω₁ ω₂ : 𝓓((linearFoliation lam hlam 1 zero_lt_one).regOpens,
      AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)}
    (heq : ∀ p ∈ puncturedBidisc,
      ω₁ p ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p] =
        ω₂ p ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p]) :
    T ω₁ = T ω₂ := by
  let F := linearFoliation lam hlam 1 zero_lt_one
  set δ := ω₁ - ω₂
  let δ₁₁ : 𝓓(F.regOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) :=
    ∑ k : Fin 4, smulConstCovectorCLM F.regOpens (pos11Covector (pos11BasisLinForm k))
      (TestFunction.postcompCLMℂ (covectorCoeffPos k) δ)
  have hδ_split : δ =
      smulConstCovectorCLM F.regOpens hol20Covector
        (TestFunction.postcompCLMℂ covectorCoeffHol20 δ) +
      smulConstCovectorCLM F.regOpens antihol02Covector
        (TestFunction.postcompCLMℂ covectorCoeffAntihol02 δ) + δ₁₁ :=
    testForm2_eq_basis_sum δ
  have hT_and := isDirectedHarmonicCurrent_iff.mp hT
  have hbi : IsBidegree11 T := hT_and.1
  have hTδ : T δ = T δ₁₁ := by
    rw [hδ_split, map_add, map_add, (isBidegree11_iff.mp hbi _).1,
      (isBidegree11_iff.mp hbi _).2, add_zero, zero_add]
  have hδ₁₁_zero : ∀ p ∈ puncturedBidisc,
      δ₁₁ p ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p] = 0 := fun p hp ↦ by
    have hpt := congrArg (fun ω : 𝓓(F.regOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) ↦
      ω p ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p]) hδ_split
    have hδp : δ p ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p] = 0 := by
      dsimp only [δ]
      rw [FunLike.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply, heq p hp, sub_self]
    simpa [smulConstCovectorCLM_apply] using hpt.symm.trans hδp
  have hpl_pos : IsPlaqueNonnegForm F δ₁₁ :=
    (isPlaqueNonnegForm_linearFoliation_iff hlam δ₁₁).mpr fun p hp ↦ by
      rw [hδ₁₁_zero p hp]; simp
  have hpl_neg : IsPlaqueNonnegForm F (-δ₁₁) :=
    (isPlaqueNonnegForm_linearFoliation_iff hlam (-δ₁₁)).mpr fun p hp ↦ by
      simp [hδ₁₁_zero p hp]
  have h1 := hT_and.2.1 δ₁₁ hpl_pos
  have h2 := hT_and.2.1 (-δ₁₁) hpl_neg
  rw [map_neg, Complex.neg_re] at h2
  have hre0 : (T δ₁₁).re = 0 := le_antisymm (by linarith) h1.2
  have hT_zero : T δ₁₁ = 0 := Complex.ext (by simp [hre0]) h1.1
  have hT_sub : T δ = 0 := hTδ.trans hT_zero
  rw [show δ = ω₁ - ω₂ from rfl, map_sub] at hT_sub
  exact sub_eq_zero.mp hT_sub

private lemma eq_rec_symm_apply {Ω₁ Ω₂ : Opens AmbientSpace} (h : Ω₁ = Ω₂)
    (T : Distribution.CurrentDim Ω₂ 2) (ω : 𝓓(Ω₁, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)) :
    (h.symm ▸ T) ω = T (TestFunction.monoCLMℂ ω) := by
  cases h; simp

private lemma eq_rec_symm_isPositiveCurrent11 {Ω₁ Ω₂ : Opens AmbientSpace} (h : Ω₁ = Ω₂)
    {T : Distribution.CurrentDim Ω₂ 2} (hpos : IsPositiveCurrent11 (h.symm ▸ T)) :
    IsPositiveCurrent11 T := by
  cases h; exact hpos

private lemma eq_rec_symm_isDdcClosed {Ω₁ Ω₂ : Opens AmbientSpace} (h : Ω₁ = Ω₂)
    {T : Distribution.CurrentDim Ω₂ 2} (hddc : IsDdcClosed (h.symm ▸ T)) :
    IsDdcClosed T := by
  cases h; exact hddc

/-- A directed harmonic current on `linearFoliation lam hlam 1` transported to
`puncturedBidiscOpens` is a positive `(1,1)`-current. -/
theorem IsDirectedHarmonicCurrent.isPositiveCurrent11_punctured {lam : ℂ} (hlam : lam ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation lam hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq lam hlam).symm ▸ T)) :
    IsPositiveCurrent11 T :=
  eq_rec_symm_isPositiveCurrent11 (linearFoliation_regOpens_eq lam hlam) hT.isPositiveCurrent11

/-- A directed harmonic current on `linearFoliation lam hlam 1` transported to
`puncturedBidiscOpens` is `dd^c`-closed. -/
theorem IsDirectedHarmonicCurrent.isDdcClosed_punctured {lam : ℂ} (hlam : lam ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation lam hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq lam hlam).symm ▸ T)) :
    IsDdcClosed T :=
  eq_rec_symm_isDdcClosed (linearFoliation_regOpens_eq lam hlam)
    (isDirectedHarmonicCurrent_iff.mp hT).2.2

/-- Transported version of `apply_eq_of_eq_on_linearVecField` for `T` typed over
`puncturedBidiscOpens`. -/
theorem IsDirectedHarmonicCurrent.apply_punctured_eq_of_eq_on_linearVecField
    {lam : ℂ} (hlam : lam ≠ 0) {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation lam hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq lam hlam).symm ▸ T))
    {ω₁ ω₂ : 𝓓(puncturedBidiscOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)}
    (heq : ∀ p ∈ puncturedBidisc,
      ω₁ p ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p] =
        ω₂ p ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p]) :
    T ω₁ = T ω₂ := by
  have hreg := linearFoliation_regOpens_eq lam hlam
  have hι : ∀ ω : 𝓓(puncturedBidiscOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ),
      ((hreg.symm ▸ T) : Distribution.CurrentDim
        (linearFoliation lam hlam 1 zero_lt_one).regOpens 2) (TestFunction.monoCLMℂ ω) = T ω :=
    fun ω ↦ by
      rw [eq_rec_symm_apply hreg]
      congr 1; ext p v
      rw [TestFunction.monoCLMℂ_apply (le_of_eq hreg),
        TestFunction.monoCLMℂ_apply (le_of_eq hreg.symm)]
  rw [← hι ω₁, ← hι ω₂]
  refine hT.apply_eq_of_eq_on_linearVecField hlam fun p hp ↦ ?_
  simp only [TestFunction.monoCLMℂ_apply (le_of_eq hreg.symm)]
  exact heq p hp

/-! ### 2. Leaf Jacobian and Kähler vs `zCoord` Radon–Nikodym Density -/

/-- Leafwise Kähler area Jacobian `‖ψ_α'(u + i v)‖² = 2 (e^{-2v} + λ² |α|² e^{-2λv})`
(`lelong.tex`, lines 518 and 685). -/
@[expose] def leafJacobian (lam : ℝ) (α : ℂ) (v : ℝ) : ℝ :=
  2 * (Real.exp (-2 * v) + lam ^ 2 * ‖α‖ ^ 2 * Real.exp (-2 * lam * v))

lemma leafJacobian_def (lam : ℝ) (α : ℂ) (v : ℝ) :
    leafJacobian lam α v =
      2 * (Real.exp (-2 * v) + lam ^ 2 * ‖α‖ ^ 2 * Real.exp (-2 * lam * v)) := by rfl

lemma leafJacobian_nonneg (lam : ℝ) (α : ℂ) (v : ℝ) : 0 ≤ leafJacobian lam α v := by
  dsimp [leafJacobian]; positivity

lemma leafJacobian_pos (lam : ℝ) (α : ℂ) (v : ℝ) : 0 < leafJacobian lam α v := by
  dsimp [leafJacobian]; positivity

lemma measurable_leafJacobian (lam : ℝ) :
    Measurable (fun q : ℂ × ℂ ↦ leafJacobian lam q.2 q.1.im) := by
  dsimp [leafJacobian]; fun_prop

theorem kahlerForm_deriv_leafParam (lam : ℝ) (α : ℂ) (u v : ℝ) :
    kahlerForm ![deriv (leafParam (lam : ℂ) α) ((u : ℂ) + (v : ℂ) * Complex.I),
      Complex.I • deriv (leafParam (lam : ℂ) α) ((u : ℂ) + (v : ℂ) * Complex.I)] =
      (leafJacobian lam α v : ℂ) := by
  rw [kahlerForm_apply_complexLine, (hasDerivAt_leafParam (lam : ℂ) α _).deriv,
    norm_sq_ambientSpace, zCoord_mkVec2, wCoord_mkVec2]
  simp_rw [norm_mul, mul_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Complex.norm_exp]
  have hre1 : (Complex.I * ((u : ℂ) + (v : ℂ) * Complex.I)).re = -v := by simp
  have hre2 : (Complex.I * (lam : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I)).re = -lam * v := by
    simp [Complex.mul_re]
  rw [hre1, hre2, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (-v) = -2 * v by push_cast; ring,
    show ((2 : ℕ) : ℝ) * (-lam * v) = -2 * lam * v by push_cast; ring]
  push_cast [leafJacobian]; ring

theorem pos11Covector_zCoord_deriv_leafParam (lam : ℂ) (α : ℂ) (u v : ℝ) :
    pos11Covector zCoordCLM ![deriv (leafParam lam α) ((u : ℂ) + (v : ℂ) * Complex.I),
      Complex.I • deriv (leafParam lam α) ((u : ℂ) + (v : ℂ) * Complex.I)] =
      ((2 * Real.exp (-2 * v) : ℝ) : ℂ) := by
  rw [pos11Covector_apply_complexLine, (hasDerivAt_leafParam lam α _).deriv, zCoordCLM_apply,
    zCoord_mkVec2, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
  have hre1 : (Complex.I * ((u : ℂ) + (v : ℂ) * Complex.I)).re = -v := by simp
  rw [hre1, sq, ← Real.exp_add, show -v + -v = -2 * v by ring]

private lemma contDiff_norm_zCoord_sq :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : AmbientSpace ↦ ‖zCoord p‖ ^ 2) := by
  have h : (fun p : AmbientSpace ↦ ‖zCoord p‖ ^ 2) =
      (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ ⇑(zCoordCLM.restrictScalars ℝ) := by
    ext p; simp
  rw [h]
  exact (contDiff_norm_sq ℝ (E := ℂ)).comp
    ((zCoordCLM.restrictScalars ℝ).contDiff (n := (⊤ : ℕ∞)))

private lemma contDiff_norm_wCoord_sq :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : AmbientSpace ↦ ‖wCoord p‖ ^ 2) := by
  have h : (fun p : AmbientSpace ↦ ‖wCoord p‖ ^ 2) =
      (fun w : ℂ ↦ ‖w‖ ^ 2) ∘ ⇑(wCoordCLM.restrictScalars ℝ) := by
    ext p; simp
  rw [h]
  exact (contDiff_norm_sq ℝ (E := ℂ)).comp
    ((wCoordCLM.restrictScalars ℝ).contDiff (n := (⊤ : ℕ∞)))

private def mulSmoothTestFun {Ω : Opens AmbientSpace} {g : AmbientSpace → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) where
  toFun p := g p * φ p
  contDiff' := hg.mul φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport.mul_left
  tsupport_subset' := (tsupport_mul_subset_right (f := g) (g := φ)).trans φ.tsupport_subset

@[simp] private lemma mulSmoothTestFun_apply {Ω : Opens AmbientSpace} {g : AmbientSpace → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (φ : 𝓓(Ω, ℝ)) (p : AmbientSpace) :
    mulSmoothTestFun hg φ p = g p * φ p := by rfl

/-- Global Radon–Nikodym weight identity relating `kahlerMeasure T` and
`posCovectorMeasure T zCoordCLM` for any directed harmonic current `T` on the linear foliation. -/
theorem kahlerMeasure_withDensity_norm_zCoord_sq {lam : ℂ} (hlam : lam ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation lam hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq lam hlam).symm ▸ T)) :
    (kahlerMeasure T).withDensity (fun p ↦ ENNReal.ofReal (‖zCoord p‖ ^ 2)) =
      (posCovectorMeasure T zCoordCLM).withDensity
        (fun p ↦ ENNReal.ofReal (‖zCoord p‖ ^ 2 + ‖lam‖ ^ 2 * ‖wCoord p‖ ^ 2)) := by
  have hT_pos : IsPositiveCurrent11 T := hT.isPositiveCurrent11_punctured hlam
  have hg1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : AmbientSpace ↦ ‖zCoord p‖ ^ 2) :=
    contDiff_norm_zCoord_sq
  have hg2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : AmbientSpace ↦ ‖zCoord p‖ ^ 2 + ‖lam‖ ^ 2 * ‖wCoord p‖ ^ 2) :=
    contDiff_norm_zCoord_sq.add (contDiff_const.mul contDiff_norm_wCoord_sq)
  have hm1 : Measurable (fun p : AmbientSpace ↦ ENNReal.ofReal (‖zCoord p‖ ^ 2)) :=
    (ENNReal.continuous_ofReal.comp hg1.continuous).measurable
  have hm2 : Measurable (fun p : AmbientSpace ↦
      ENNReal.ofReal (‖zCoord p‖ ^ 2 + ‖lam‖ ^ 2 * ‖wCoord p‖ ^ 2)) :=
    (ENNReal.continuous_ofReal.comp hg2.continuous).measurable
  have hc_k : ((kahlerMeasure T).withDensity (fun p ↦ ENNReal.ofReal (‖zCoord p‖ ^ 2)))
      (puncturedBidiscOpens : Set AmbientSpace)ᶜ = 0 := by
    rw [withDensity_apply _ puncturedBidiscOpens.isOpen.measurableSet.compl]
    exact setLIntegral_measure_zero _ _ (kahlerMeasure_compl T)
  have hc_z : ((posCovectorMeasure T zCoordCLM).withDensity
      (fun p ↦ ENNReal.ofReal (‖zCoord p‖ ^ 2 + ‖lam‖ ^ 2 * ‖wCoord p‖ ^ 2)))
      (puncturedBidiscOpens : Set AmbientSpace)ᶜ = 0 := by
    rw [withDensity_apply _ puncturedBidiscOpens.isOpen.measurableSet.compl]
    exact setLIntegral_measure_zero _ _ (posCovectorMeasure_compl T zCoordCLM)
  have hf_k : ∀ K : Set AmbientSpace, IsCompact K → K ⊆ (puncturedBidiscOpens : Set AmbientSpace) →
      ((kahlerMeasure T).withDensity (fun p ↦ ENNReal.ofReal (‖zCoord p‖ ^ 2))) K < ⊤ :=
    fun K hK hKΩ ↦ by
      rw [withDensity_apply _ hK.measurableSet]
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      refine (setLIntegral_mono' hK.measurableSet fun p hp ↦
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
          ((norm_zCoord_le p).trans (mem_closedBall_zero_iff.mp (hR hp))) 2)).trans_lt ?_
      rw [setLIntegral_const, ENNReal.mul_lt_top_iff]
      exact Or.inl ⟨ENNReal.ofReal_lt_top, kahlerMeasure_compact_lt_top T hK hKΩ⟩
  have hf_z : ∀ K : Set AmbientSpace, IsCompact K → K ⊆ (puncturedBidiscOpens : Set AmbientSpace) →
      ((posCovectorMeasure T zCoordCLM).withDensity
        (fun p ↦ ENNReal.ofReal (‖zCoord p‖ ^ 2 + ‖lam‖ ^ 2 * ‖wCoord p‖ ^ 2))) K < ⊤ :=
    fun K hK hKΩ ↦ by
      rw [withDensity_apply _ hK.measurableSet]
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      refine (setLIntegral_mono' hK.measurableSet (g := fun _ ↦
        ENNReal.ofReal ((max R 0) ^ 2 + ‖lam‖ ^ 2 * (max R 0) ^ 2)) fun p hp ↦
        ENNReal.ofReal_le_ofReal ?_).trans_lt ?_
      · have hRp : ‖p‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hp)).trans (le_max_left R 0)
        exact add_le_add
          (pow_le_pow_left₀ (norm_nonneg _) ((norm_zCoord_le p).trans hRp) 2)
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) ((norm_wCoord_le p).trans hRp) 2) (sq_nonneg _))
      · rw [setLIntegral_const, ENNReal.mul_lt_top_iff]
        exact Or.inl ⟨ENNReal.ofReal_lt_top,
          posCovectorMeasure_compact_lt_top T zCoordCLM hK hKΩ⟩
  refine measure_eq_of_eq_on_testFun hc_k hc_z hf_k hf_z fun φ ↦ ?_
  rw [integral_withDensity_eq_integral_toReal_smul hm1
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hm2
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ ‖zCoord _‖ ^ 2 + ‖lam‖ ^ 2 * ‖wCoord _‖ ^ 2),
    smul_eq_mul, ← mulSmoothTestFun_apply hg1 φ, ← mulSmoothTestFun_apply hg2 φ]
  rw [integral_kahlerMeasure_ofReal hT_pos (mulSmoothTestFun hg1 φ),
    integral_posCovectorMeasure_ofReal hT_pos zCoordCLM (mulSmoothTestFun hg2 φ)]
  congr 1
  refine hT.apply_punctured_eq_of_eq_on_linearVecField hlam fun p _ ↦ ?_
  simp only [smulConstCovectorCLM_apply, ofRealTestFun_apply, mulSmoothTestFun_apply,
    ContinuousAlternatingMap.smul_apply, kahlerForm_apply_complexLine,
    pos11Covector_apply_complexLine, zCoordCLM_apply, zCoord_linearVecField, one_mul,
    wCoord_linearVecField, smul_eq_mul, norm_sq_ambientSpace, norm_mul]
  push_cast; ring

/-- On any measurable subset `S ⊆ {p | zCoord p ≠ 0}`, `kahlerMeasure T` agrees with the
Radon–Nikodym density `1 + ‖lam‖² ‖w‖² / ‖z‖²` relative to `posCovectorMeasure T zCoordCLM`. -/
theorem kahlerMeasure_restrict_eq_withDensity_of_zCoord_ne_zero {lam : ℂ} (hlam : lam ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation lam hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq lam hlam).symm ▸ T))
    {S : Set AmbientSpace} (hS_meas : MeasurableSet S) (hS_ne : ∀ p ∈ S, zCoord p ≠ 0) :
    (kahlerMeasure T).restrict S =
      ((posCovectorMeasure T zCoordCLM).restrict S).withDensity
        (fun p ↦ ENNReal.ofReal (1 + ‖lam‖ ^ 2 * ‖wCoord p‖ ^ 2 / ‖zCoord p‖ ^ 2)) := by
  have hm_z : Measurable (fun p : AmbientSpace ↦ ENNReal.ofReal (‖zCoord p‖ ^ 2)) :=
    (ENNReal.continuous_ofReal.comp contDiff_norm_zCoord_sq.continuous).measurable
  have hm_inv : Measurable (fun p : AmbientSpace ↦ ENNReal.ofReal ((‖zCoord p‖ ^ 2)⁻¹)) :=
    ENNReal.continuous_ofReal.measurable.comp contDiff_norm_zCoord_sq.continuous.measurable.inv
  have hm_num : Measurable (fun p : AmbientSpace ↦
      ENNReal.ofReal (‖zCoord p‖ ^ 2 + ‖lam‖ ^ 2 * ‖wCoord p‖ ^ 2)) :=
    (ENNReal.continuous_ofReal.comp (contDiff_norm_zCoord_sq.continuous.add
      (continuous_const.mul contDiff_norm_wCoord_sq.continuous))).measurable
  have hbase := kahlerMeasure_withDensity_norm_zCoord_sq hlam hT
  have hrest := congrArg (fun μ : Measure AmbientSpace ↦
    (μ.restrict S).withDensity (fun p ↦ ENNReal.ofReal ((‖zCoord p‖ ^ 2)⁻¹))) hbase
  simp_rw [restrict_withDensity hS_meas] at hrest
  rw [← withDensity_mul _ hm_z hm_inv, ← withDensity_mul _ hm_num hm_inv] at hrest
  have hlhs : ((kahlerMeasure T).restrict S).withDensity
      (fun p ↦ ENNReal.ofReal (‖zCoord p‖ ^ 2) * ENNReal.ofReal ((‖zCoord p‖ ^ 2)⁻¹)) =
      (kahlerMeasure T).restrict S := by
    conv_rhs => rw [← withDensity_one (μ := (kahlerMeasure T).restrict S)]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hS_meas] with p hpS
    have hpz : ‖zCoord p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hS_ne p hpS))
    rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_inv_cancel₀ hpz, ENNReal.ofReal_one]; rfl
  have hrhs : ((posCovectorMeasure T zCoordCLM).restrict S).withDensity
      (fun p ↦ ENNReal.ofReal (‖zCoord p‖ ^ 2 + ‖lam‖ ^ 2 * ‖wCoord p‖ ^ 2) *
        ENNReal.ofReal ((‖zCoord p‖ ^ 2)⁻¹)) =
      ((posCovectorMeasure T zCoordCLM).restrict S).withDensity
        (fun p ↦ ENNReal.ofReal (1 + ‖lam‖ ^ 2 * ‖wCoord p‖ ^ 2 / ‖zCoord p‖ ^ 2)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hS_meas] with p hpS
    have hpz : ‖zCoord p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hS_ne p hpS))
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [add_mul, mul_inv_cancel₀ hpz, mul_assoc, ← div_eq_mul_inv, ← mul_div_assoc]
  change ((kahlerMeasure T).restrict S).withDensity
      (fun p ↦ ENNReal.ofReal (‖zCoord p‖ ^ 2) * ENNReal.ofReal ((‖zCoord p‖ ^ 2)⁻¹)) =
    ((posCovectorMeasure T zCoordCLM).restrict S).withDensity
      (fun p ↦ ENNReal.ofReal (‖zCoord p‖ ^ 2 + ‖lam‖ ^ 2 * ‖wCoord p‖ ^ 2) *
        ENNReal.ofReal ((‖zCoord p‖ ^ 2)⁻¹)) at hrest
  rw [hlhs, hrhs] at hrest
  exact hrest

/-! ### 3. Pullback Measures, `dd^c` Harmonicity, and Kähler Density Along `coveringMap` -/

/-- Globally measurable version of `P.symm` extended by `0` outside `P.target`. -/
def symmMeas (P : Complex.PartialBiholomorphism (ℂ × ℂ) AmbientSpace) :
    AmbientSpace → ℂ × ℂ := by
  classical exact P.target.piecewise P.symm 0

lemma symmMeas_apply_of_mem (P : Complex.PartialBiholomorphism (ℂ × ℂ) AmbientSpace)
    {p : AmbientSpace} (hp : p ∈ P.target) : symmMeas P p = P.symm p := by
  classical exact Set.piecewise_eq_of_mem P.target P.symm 0 hp

lemma symmMeas_mapsTo_source (P : Complex.PartialBiholomorphism (ℂ × ℂ) AmbientSpace)
    {p : AmbientSpace} (hp : p ∈ P.target) : symmMeas P p ∈ P.source := by
  rw [symmMeas_apply_of_mem P hp]; exact P.map_target hp

lemma measurable_symmMeas (P : Complex.PartialBiholomorphism (ℂ × ℂ) AmbientSpace) :
    Measurable (symmMeas P) := by
  classical
  exact P.differentiableOn_symm.continuousOn.measurable_piecewise continuousOn_const
    P.open_target.measurableSet

/-- Leafwise harmonic pullback measure `ν_P` on `ℂ × ℂ` associated with `P` and `T`:
`(e^{2v}/2) P.symm_* ((posCovectorMeasure T zCoordCLM)|_{P.target})`. -/
def harmPullbackMeasure (T : Distribution.CurrentDim puncturedBidiscOpens 2)
    (P : Complex.PartialBiholomorphism (ℂ × ℂ) AmbientSpace) : Measure (ℂ × ℂ) :=
  (((posCovectorMeasure T zCoordCLM).restrict P.target).map (symmMeas P)).withDensity
    (fun q ↦ ENNReal.ofReal (Real.exp (2 * q.1.im) / 2))

lemma harmPullbackMeasure_def (T : Distribution.CurrentDim puncturedBidiscOpens 2)
    (P : Complex.PartialBiholomorphism (ℂ × ℂ) AmbientSpace) :
    harmPullbackMeasure T P =
      (((posCovectorMeasure T zCoordCLM).restrict P.target).map (symmMeas P)).withDensity
        (fun q ↦ ENNReal.ofReal (Real.exp (2 * q.1.im) / 2)) := by rfl

private lemma measurable_exp_half :
    Measurable (fun q : ℂ × ℂ ↦ ENNReal.ofReal (Real.exp (2 * q.1.im) / 2)) :=
  (ENNReal.continuous_ofReal.comp
    (((Real.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_im.comp continuous_fst))).div_const 2))).measurable

theorem harmPullbackMeasure_compl (T : Distribution.CurrentDim puncturedBidiscOpens 2)
    (P : Complex.PartialBiholomorphism (ℂ × ℂ) AmbientSpace) :
    harmPullbackMeasure T P P.sourceᶜ = 0 := by
  rw [harmPullbackMeasure, withDensity_apply _ P.open_source.measurableSet.compl]
  refine setLIntegral_measure_zero _ _ ?_
  rw [Measure.map_apply (measurable_symmMeas P) P.open_source.measurableSet.compl,
    Measure.restrict_apply ((measurable_symmMeas P) P.open_source.measurableSet.compl)]
  convert measure_empty (μ := posCovectorMeasure T zCoordCLM)
  ext p; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false,
    not_and]
  intro hp hpt; exact hp (symmMeas_mapsTo_source P hpt)

theorem isFiniteMeasure_harmPullbackMeasure_restrict_of_im_le
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} (hfin : HasFiniteMass T)
    (P : Complex.PartialBiholomorphism (ℂ × ℂ) AmbientSpace) {S : Set (ℂ × ℂ)}
    {N : ℝ} (hS_le : ∀ q ∈ S, q.1.im ≤ N) :
    IsFiniteMeasure ((harmPullbackMeasure T P).restrict S) := by
  have : IsFiniteMeasure (posCovectorMeasure T zCoordCLM) :=
    isFiniteMeasure_posCovectorMeasure_of_hasFiniteMass hfin zCoordCLM
  have : IsFiniteMeasure (((posCovectorMeasure T zCoordCLM).restrict P.target).map (symmMeas P)) :=
    ⟨by rw [Measure.map_apply (measurable_symmMeas P) MeasurableSet.univ]
        exact measure_lt_top _ _⟩
  let H : Set (ℂ × ℂ) := {q | q.1.im ≤ N}
  have hH_meas : MeasurableSet H :=
    isClosed_le (Complex.continuous_im.comp continuous_fst) continuous_const |>.measurableSet
  have hS_le_H : harmPullbackMeasure T P S ≤ harmPullbackMeasure T P H :=
    measure_mono fun q hq ↦ hS_le q hq
  have h_res : ((harmPullbackMeasure T P).restrict S) univ = harmPullbackMeasure T P S :=
    Measure.restrict_apply_univ S
  refine ⟨lt_of_le_of_lt (h_res ▸ hS_le_H) ?_⟩
  rw [harmPullbackMeasure, withDensity_apply _ hH_meas]
  refine (setLIntegral_mono' hH_meas (g := fun _ ↦ ENNReal.ofReal (Real.exp (2 * N) / 2))
    fun q hq ↦ ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [show q.1.im ≤ N from hq])) two_pos.le)).trans_lt ?_
  rw [setLIntegral_const, ENNReal.mul_lt_top_iff]
  exact Or.inl ⟨ENNReal.ofReal_lt_top, measure_lt_top _ _⟩

/-- Relates the pullback of `kahlerMeasure T` along `P.symm` to `harmPullbackMeasure T P` weighted
by `leafJacobian lam q.2 q.1.im`. -/
theorem kahlerMeasure_map_symm_eq_withDensity {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (P : Complex.PartialBiholomorphism (ℂ × ℂ) AmbientSpace)
    (hP_cov : ∀ q ∈ P.source, P q = coveringMap (lam : ℂ) q) :
    ((kahlerMeasure T).restrict P.target).map (symmMeas P) =
      (harmPullbackMeasure T P).withDensity
        (fun q ↦ ENNReal.ofReal (leafJacobian lam q.2 q.1.im)) := by
  have hP_ne : ∀ p ∈ P.target, zCoord p ≠ 0 := fun p hp ↦ by
    have hq := P.map_target hp
    have heq : p = coveringMap (lam : ℂ) (P.symm p) :=
      (P.right_inv hp).symm.trans (hP_cov _ hq)
    rw [heq, coveringMap_apply, zCoord_leafParam]
    exact Complex.exp_ne_zero _
  have hm_jac : Measurable (fun q : ℂ × ℂ ↦ ENNReal.ofReal (leafJacobian lam q.2 q.1.im)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_leafJacobian lam)
  have hm_k : Measurable (fun p : AmbientSpace ↦
      ENNReal.ofReal (1 + ‖(lam : ℂ)‖ ^ 2 * ‖wCoord p‖ ^ 2 / ‖zCoord p‖ ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_const.add
      ((measurable_const.mul (continuous_wCoord.norm.measurable.pow_const 2)).div
        (continuous_zCoord.norm.measurable.pow_const 2)))
  let μ_P := (posCovectorMeasure T zCoordCLM).restrict P.target
  rw [kahlerMeasure_restrict_eq_withDensity_of_zCoord_ne_zero hlam hT P.open_target.measurableSet
    hP_ne, harmPullbackMeasure, ← withDensity_mul _ measurable_exp_half hm_jac]
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply (measurable_symmMeas P) hS,
    withDensity_apply _ ((measurable_symmMeas P) hS),
    withDensity_apply _ hS, ← lintegral_indicator ((measurable_symmMeas P) hS),
    ← lintegral_indicator hS, lintegral_map (Measurable.indicator
      (measurable_exp_half.mul hm_jac) hS) (measurable_symmMeas P)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem P.open_target.measurableSet] with p hp
  by_cases hpS : symmMeas P p ∈ S
  · have hmem : p ∈ symmMeas P ⁻¹' S := hpS
    simp only [indicator_of_mem hmem, indicator_of_mem hpS]
    set q := symmMeas P p
    have hq_src : q ∈ P.source := symmMeas_mapsTo_source P hp
    have hp_eq : p = leafParam (lam : ℂ) q.2 q.1 := by
      have h1 : P (P.symm p) = p := P.right_inv hp
      rw [← h1, ← symmMeas_apply_of_mem P hp, hP_cov _ hq_src, coveringMap_apply]
    have hz_norm : ‖zCoord p‖ = Real.exp (-q.1.im) := by
      rw [hp_eq]; conv_lhs => rw [← Complex.re_add_im q.1]
      exact norm_zCoord_leafParam lam q.2 q.1.re q.1.im
    have hw_norm : ‖wCoord p‖ = ‖q.2‖ * Real.exp (-lam * q.1.im) := by
      rw [hp_eq]; conv_lhs => rw [← Complex.re_add_im q.1]
      exact norm_wCoord_leafParam lam q.2 q.1.re q.1.im
    have hlam_norm : ‖(lam : ℂ)‖ ^ 2 = lam ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le two_pos.le)]
    congr 1
    rw [hz_norm, hw_norm, hlam_norm, leafJacobian_def]
    have he1 : Real.exp (-q.1.im) ^ 2 = Real.exp (-2 * q.1.im) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-lam * q.1.im) ^ 2 = Real.exp (-2 * lam * q.1.im) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (2 * q.1.im) * Real.exp (-2 * q.1.im) = 1 := by
      rw [← Real.exp_add, show 2 * q.1.im + -2 * q.1.im = 0 by ring, Real.exp_zero]
    have he4 : (Real.exp (-2 * q.1.im))⁻¹ = Real.exp (2 * q.1.im) := by
      rw [show (-2 : ℝ) * q.1.im = -(2 * q.1.im) by ring, ← Real.exp_neg, neg_neg]
    rw [mul_pow, he1, he2, div_eq_mul_inv, he4]
    calc
      1 + lam ^ 2 * (‖q.2‖ ^ 2 * Real.exp (-2 * lam * q.1.im)) * Real.exp (2 * q.1.im)
        = Real.exp (2 * q.1.im) * Real.exp (-2 * q.1.im) +
            lam ^ 2 * (‖q.2‖ ^ 2 * Real.exp (-2 * lam * q.1.im)) * Real.exp (2 * q.1.im) := by
            rw [he3]
      _ = Real.exp (2 * q.1.im) / 2 *
            (2 * (Real.exp (-2 * q.1.im) +
              lam ^ 2 * ‖q.2‖ ^ 2 * Real.exp (-2 * lam * q.1.im))) := by
            ring
  · have hmem : p ∉ symmMeas P ⁻¹' S := hpS
    simp only [indicator_of_notMem hmem, indicator_of_notMem hpS]

/-- Any directed harmonic current `T` on `linearFoliation lam hlam 1` induces weak `ℂ`-slice
harmonicity `∫ q, χ q.2 * Δ ψ q.1 ∂(harmPullbackMeasure T P) = 0` for all smooth compactly
supported product test functions `ψ, χ : ℂ → ℝ` with `tsupport ψ ×ˢ tsupport χ ⊆ P.source`. -/
theorem integral_laplacian_mul_harmPullbackMeasure_eq_zero {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (P : Complex.PartialBiholomorphism (ℂ × ℂ) AmbientSpace)
    (hP_target : P.target ⊆ puncturedBidisc)
    (hP_cov : ∀ q ∈ P.source, P q = coveringMap (lam : ℂ) q)
    {ψ χ : ℂ → ℝ} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hψ_cs : HasCompactSupport ψ) (hχ_cs : HasCompactSupport χ)
    (h_sub : tsupport ψ ×ˢ tsupport χ ⊆ P.source) :
    ∫ q, χ q.2 * Δ ψ q.1 ∂(harmPullbackMeasure T P) = 0 := by
  classical
  let K_src : Set (ℂ × ℂ) := tsupport ψ ×ˢ tsupport χ
  have hK_src_comp : IsCompact K_src := hψ_cs.isCompact.prod hχ_cs.isCompact
  have hK_comp : IsCompact (P '' K_src) :=
    hK_src_comp.image_of_continuousOn (P.differentiableOn.continuousOn.mono h_sub)
  have hK_sub_target : P '' K_src ⊆ P.target := by
    rintro _ ⟨q, hq, rfl⟩; exact P.map_source (h_sub hq)
  have hP_symm_cd : ContDiffOn ℝ (⊤ : ℕ∞) P.symm P.target :=
    (P.differentiableOn_symm.contDiffOn_of_finiteDimensional P.open_target).restrict_scalars ℝ
  let liftFun (F : ℂ × ℂ → ℝ) (hF_cd : ContDiff ℝ (⊤ : ℕ∞) F)
      (hF_supp : Function.support F ⊆ K_src) : 𝓓(puncturedBidiscOpens, ℝ) :=
    { toFun := fun p ↦ if p ∈ P.target then F (P.symm p) else 0
      contDiff' := by
        rw [contDiff_iff_contDiffAt]; intro p
        by_cases hp : p ∈ P.target
        · refine ((hF_cd.comp_contDiffOn hP_symm_cd).contDiffAt
            (P.open_target.mem_nhds hp)).congr_of_eventuallyEq ?_
          filter_upwards [P.open_target.mem_nhds hp] with y hy
          exact ite_eq_left_iff.mpr fun hn ↦ absurd hy hn
        · have hpK : p ∉ P '' K_src := fun hpK ↦ hp (hK_sub_target hpK)
          refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hpK] with y hy
          split_ifs with hy_t
          · by_contra hne
            exact hy ⟨P.symm y, hF_supp (Function.mem_support.mpr hne), P.right_inv hy_t⟩
          · rfl
      hasCompactSupport' := by
        refine hK_comp.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun p hp ↦ ?_)
          hK_comp.isClosed)
        rw [Function.mem_support] at hp
        change (if p ∈ P.target then F (P.symm p) else 0) ≠ 0 at hp
        split_ifs at hp with hp_t
        · exact ⟨P.symm p, hF_supp (Function.mem_support.mpr hp), P.right_inv hp_t⟩
        · exact absurd rfl hp
      tsupport_subset' := by
        refine (closure_minimal (fun p hp ↦ ?_) hK_comp.isClosed).trans
          (by rw [coe_puncturedBidiscOpens]; exact hK_sub_target.trans hP_target)
        rw [Function.mem_support] at hp
        change (if p ∈ P.target then F (P.symm p) else 0) ≠ 0 at hp
        split_ifs at hp with hp_t
        · exact ⟨P.symm p, hF_supp (Function.mem_support.mpr hp), P.right_inv hp_t⟩
        · exact absurd rfl hp }
  let f_coord : ℂ × ℂ → ℝ := fun q ↦ χ q.2 * ψ q.1
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f_coord :=
    (hχ_cd.comp contDiff_snd).mul (hψ_cd.comp contDiff_fst)
  have hf_supp : Function.support f_coord ⊆ K_src := fun ⟨ζ, α⟩ h ↦ by
    rw [Function.mem_support] at h
    exact ⟨subset_tsupport ψ (Function.mem_support.mpr (right_ne_zero_of_mul h)),
      subset_tsupport χ (Function.mem_support.mpr (left_ne_zero_of_mul h))⟩
  let g_coord : ℂ × ℂ → ℝ := fun q ↦ (1 / 4 : ℝ) * Real.exp (2 * q.1.im) * (χ q.2 * Δ ψ q.1)
  have hΔψ_cd : ContDiff ℝ (⊤ : ℕ∞) (Δ ψ) := hψ_cd.laplacian (by simp)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g_coord :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul
      (Complex.imCLM.contDiff.comp contDiff_fst)))).mul
        ((hχ_cd.comp contDiff_snd).mul (hΔψ_cd.comp contDiff_fst))
  have hg_supp : Function.support g_coord ⊆ K_src := fun ⟨ζ, α⟩ h ↦ by
    rw [Function.mem_support] at h
    have hmul : χ α * Δ ψ ζ ≠ 0 := right_ne_zero_of_mul h
    exact ⟨TauCeti.tsupport_laplacian_subset ψ
        (subset_tsupport (Δ ψ) (Function.mem_support.mpr (right_ne_zero_of_mul hmul))),
      subset_tsupport χ (Function.mem_support.mpr (left_ne_zero_of_mul hmul))⟩
  let Φ : 𝓓(puncturedBidiscOpens, ℝ) := liftFun f_coord hf_cd hf_supp
  let H_fun : 𝓓(puncturedBidiscOpens, ℝ) := liftFun g_coord hg_cd hg_supp
  let ω₁ := ddcTestFormCLM puncturedBidiscOpens (ofRealTestFun puncturedBidiscOpens Φ)
  let ω₂ := smulConstCovectorCLM puncturedBidiscOpens (pos11Covector zCoordCLM)
    (ofRealTestFun puncturedBidiscOpens H_fun)
  have hω_eq : ∀ p ∈ puncturedBidisc,
      ω₁ p ![linearVecField 1 (lam : ℂ) p, Complex.I • linearVecField 1 (lam : ℂ) p] =
        ω₂ p ![linearVecField 1 (lam : ℂ) p, Complex.I • linearVecField 1 (lam : ℂ) p] := by
    intro p _
    by_cases hpK : p ∈ P '' K_src
    · have hp_t : p ∈ P.target := hK_sub_target hpK
      set q := P.symm p
      have hq_src : q ∈ P.source := P.map_target hp_t
      have hp_leaf : leafParam (lam : ℂ) q.2 q.1 = p := by
        rw [← coveringMap_apply (lam : ℂ) q.1 q.2, ← hP_cov q hq_src]; exact P.right_inv hp_t
      have h_nhds : ((Φ : AmbientSpace → ℝ) ∘ leafParam (lam : ℂ) q.2) =ᶠ[𝓝 q.1]
          fun z ↦ χ q.2 * ψ z := by
        have hcont : ContinuousAt (fun z : ℂ ↦ (z, q.2)) q.1 :=
          (continuous_id.prodMk continuous_const).continuousAt
        filter_upwards [hcont.preimage_mem_nhds (P.open_source.mem_nhds hq_src)] with z hz
        have hcov : leafParam (lam : ℂ) q.2 z = P (z, q.2) := (hP_cov (z, q.2) hz).symm
        change (if leafParam (lam : ℂ) q.2 z ∈ P.target then
          f_coord (P.symm (leafParam (lam : ℂ) q.2 z)) else 0) = χ q.2 * ψ z
        split_ifs with hm
        · rw [hcov, P.left_inv hz]
        · exact absurd (by rw [hcov]; exact P.map_source hz) hm
      have hΔ_eq : Δ ((Φ : AmbientSpace → ℝ) ∘ leafParam (lam : ℂ) q.2) q.1 =
          χ q.2 * Δ ψ q.1 := by
        rw [(laplacian_congr_nhds h_nhds).eq_of_nhds]
        exact InnerProductSpace.laplacian_smul (χ q.2) (hψ_cd.contDiffAt.of_le (by norm_num))
      have hddc := ddcTestFormCLM_ofReal_comp_holomorphic Φ
        ((differentiable_leafParam (lam : ℂ) q.2).contDiff.contDiffAt (x := q.1))
      rw [hp_leaf, hΔ_eq, deriv_leafParam_eq_smul_linearVecField, hp_leaf,
        covector_apply_smul_complexLine] at hddc
      simp only [Complex.norm_I, one_pow, Complex.ofReal_one, one_smul] at hddc
      have hH_val : H_fun p = g_coord q := by
        change (if p ∈ P.target then g_coord (P.symm p) else 0) = g_coord q
        exact ite_eq_left_iff.mpr fun hn ↦ absurd hp_t hn
      have hz_norm : ‖zCoord p‖ = Real.exp (-q.1.im) := by
        rw [← hp_leaf]; conv_lhs => rw [← Complex.re_add_im q.1]
        exact norm_zCoord_leafParam lam q.2 q.1.re q.1.im
      have hω₂ : ω₂ p ![linearVecField 1 (lam : ℂ) p,
          Complex.I • linearVecField 1 (lam : ℂ) p] =
          (((1 / 2 : ℝ) * (χ q.2 * Δ ψ q.1) : ℝ) : ℂ) := by
        simp only [ω₂, smulConstCovectorCLM_apply, ofRealTestFun_apply,
          ContinuousAlternatingMap.smul_apply, pos11Covector_apply_complexLine, zCoordCLM_apply,
          zCoord_linearVecField, one_mul, hH_val, g_coord, hz_norm, smul_eq_mul]
        norm_cast
        have he : Real.exp (-q.1.im) ^ 2 * Real.exp (2 * q.1.im) = 1 := by
          rw [sq, ← Real.exp_add, ← Real.exp_add,
            show -q.1.im + -q.1.im + 2 * q.1.im = 0 by ring, Real.exp_zero]
        calc
          1 / 4 * Real.exp (2 * q.1.im) * (χ q.2 * Δ ψ q.1) * (2 * Real.exp (-q.1.im) ^ 2)
            = (1 / 2 * (χ q.2 * Δ ψ q.1)) * (Real.exp (-q.1.im) ^ 2 * Real.exp (2 * q.1.im)) := by
              ring
          _ = 1 / 2 * (χ q.2 * Δ ψ q.1) := by rw [he, mul_one]
      exact hddc.trans hω₂.symm
    · have hΦ_zero : (Φ : AmbientSpace → ℝ) =ᶠ[𝓝 p] 0 := by
        filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hpK] with y hy
        change (if y ∈ P.target then f_coord (P.symm y) else 0) = 0; split_ifs with hy_t
        · by_contra hne
          exact hy ⟨P.symm y, hf_supp (Function.mem_support.mpr hne), P.right_inv hy_t⟩
        · rfl
      have hp_notsupp : p ∉ tsupport (Φ : AmbientSpace → ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mpr hΦ_zero
      have hω₁_zero : ω₁ p = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h ↦ hp_notsupp ?_
        have h1 := tsupport_ddcTestFormCLM_subset (ofRealTestFun puncturedBidiscOpens Φ) h
        have hcomp : ((ofRealTestFun puncturedBidiscOpens Φ : 𝓓(puncturedBidiscOpens, ℂ)) :
            AmbientSpace → ℂ) = Complex.ofRealCLM ∘ (Φ : AmbientSpace → ℝ) := by
          ext q; simp
        rw [hcomp] at h1
        exact tsupport_comp_subset Complex.ofRealCLM.map_zero _ h1
      have hH_zero : H_fun p = 0 := by
        change (if p ∈ P.target then g_coord (P.symm p) else 0) = 0; split_ifs with hp_t
        · by_contra hne
          exact hpK ⟨P.symm p, hg_supp (Function.mem_support.mpr hne), P.right_inv hp_t⟩
        · rfl
      simp [ω₁, hω₁_zero, ω₂, hH_zero]
  have hT_ddc0 : (T ω₁).re = 0 := by
    have hddc := isDdcClosed_iff.mp (hT.isDdcClosed_punctured hlam)
    have h0 := congrArg (fun S : 𝓓(puncturedBidiscOpens, ℂ) →L[ℂ] ℂ ↦
      S (ofRealTestFun puncturedBidiscOpens Φ)) hddc
    simp only [ddcCurrent_apply, zero_apply] at h0
    rw [show T ω₁ = 0 from h0, Complex.zero_re]
  have hTω₂_re : (T ω₂).re = 0 := by
    rw [← hT.apply_punctured_eq_of_eq_on_linearVecField hlam hω_eq]; exact hT_ddc0
  dsimp only [ω₂] at hTω₂_re
  rw [← integral_posCovectorMeasure_ofReal (hT.isPositiveCurrent11_punctured hlam) zCoordCLM H_fun]
    at hTω₂_re
  let μ_P := (posCovectorMeasure T zCoordCLM).restrict P.target
  have hH_int_eq : ∫ p, H_fun p ∂(posCovectorMeasure T zCoordCLM) =
      ∫ p, g_coord (symmMeas P p) ∂μ_P := by
    have hts : tsupport (H_fun : AmbientSpace → ℝ) ⊆ P.target := by
      refine (closure_minimal (fun p hp ↦ ?_) hK_comp.isClosed).trans hK_sub_target
      rw [Function.mem_support] at hp
      change (if p ∈ P.target then g_coord (P.symm p) else 0) ≠ 0 at hp
      split_ifs at hp with hp_t
      · exact ⟨P.symm p, hg_supp (Function.mem_support.mpr hp), P.right_inv hp_t⟩
      · exact absurd rfl hp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hts hm)]
    refine setIntegral_congr_fun P.open_target.measurableSet fun p hp ↦ ?_
    change (if p ∈ P.target then g_coord (P.symm p) else 0) = g_coord (symmMeas P p)
    rw [symmMeas_apply_of_mem P hp]; exact ite_eq_left_iff.mpr fun hn ↦ absurd hp hn
  have hK_map_lt : (μ_P.map (symmMeas P)) K_src < ⊤ := by
    rw [Measure.map_apply (measurable_symmMeas P) hK_src_comp.measurableSet]
    dsimp only [μ_P]
    rw [Measure.restrict_apply ((measurable_symmMeas P) hK_src_comp.measurableSet)]
    refine lt_of_le_of_lt (measure_mono fun p hp ↦ ?_)
      (posCovectorMeasure_compact_lt_top T zCoordCLM hK_comp
        (by rw [coe_puncturedBidiscOpens]; exact hK_sub_target.trans hP_target))
    exact ⟨P.symm p, by simpa [symmMeas_apply_of_mem P hp.2] using hp.1, P.right_inv hp.2⟩
  have hharm_K_lt : harmPullbackMeasure T P K_src < ⊤ := by
    rw [harmPullbackMeasure, withDensity_apply _ hK_src_comp.measurableSet]
    have hcont_exp : ContinuousOn (fun q : ℂ × ℂ ↦ Real.exp (2 * q.1.im) / 2) K_src :=
      ((Real.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_im.comp continuous_fst))).div_const 2).continuousOn
    obtain ⟨M, hM⟩ := hK_src_comp.exists_bound_of_continuousOn hcont_exp
    refine (setLIntegral_mono' hK_src_comp.measurableSet (g := fun _ ↦ ENNReal.ofReal M)
      fun q hq ↦ ENNReal.ofReal_le_ofReal
        ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hM q hq))).trans_lt ?_
    rw [setLIntegral_const, ENNReal.mul_lt_top_iff]
    exact Or.inl ⟨ENNReal.ofReal_lt_top, hK_map_lt⟩
  have h_int_of_supp : ∀ (m : Measure (ℂ × ℂ)) (F : ℂ × ℂ → ℝ), m K_src < ⊤ →
      Continuous F → Function.support F ⊆ K_src → Integrable F m := by
    intro m F hm_lt hF_cont hF_supp
    obtain ⟨C, hC⟩ := hK_src_comp.exists_bound_of_continuousOn hF_cont.continuousOn
    refine (integrableOn_iff_integrable_of_support_subset hF_supp).mp ?_
    exact (integrableOn_const (C := C) (hs := hm_lt.ne)).mono'
      hF_cont.aestronglyMeasurable.restrict (ae_restrict_of_forall_mem hK_src_comp.measurableSet hC)
  have hg_int_map : Integrable g_coord (μ_P.map (symmMeas P)) :=
    h_int_of_supp _ g_coord hK_map_lt hg_cd.continuous hg_supp
  have hφ_supp : Function.support (fun q : ℂ × ℂ ↦ χ q.2 * Δ ψ q.1) ⊆ K_src := fun ⟨ζ, α⟩ h ↦ by
    rw [Function.mem_support] at h
    exact ⟨TauCeti.tsupport_laplacian_subset ψ
        (subset_tsupport (Δ ψ) (Function.mem_support.mpr (right_ne_zero_of_mul h))),
      subset_tsupport χ (Function.mem_support.mpr (left_ne_zero_of_mul h))⟩
  have hφ_cont : Continuous (fun q : ℂ × ℂ ↦ χ q.2 * Δ ψ q.1) :=
    (hχ_cd.continuous.comp continuous_snd).mul (hΔψ_cd.continuous.comp continuous_fst)
  have hφ_int_harm : Integrable (fun q : ℂ × ℂ ↦ χ q.2 * Δ ψ q.1) (harmPullbackMeasure T P) :=
    h_int_of_supp _ _ hharm_K_lt hφ_cont hφ_supp
  rw [harmPullbackMeasure, integral_withDensity_eq_integral_toReal_smul measurable_exp_half
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq_mul : (fun q : ℂ × ℂ ↦
      (ENNReal.ofReal (Real.exp (2 * q.1.im) / 2)).toReal • (χ q.2 * Δ ψ q.1)) =
      fun q : ℂ × ℂ ↦ 2 * g_coord q := by
    ext q
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le two_pos.le), smul_eq_mul]
    dsimp only [g_coord]; ring
  rw [heq_mul, integral_const_mul, integral_map (measurable_symmMeas P).aemeasurable
    hg_int_map.aestronglyMeasurable, ← hH_int_eq, hTω₂_re, mul_zero]

/-- If a measurable set `S ⊆ P.target` is mapped by `P.symm` into a measurable
`harmPullbackMeasure T P`-null set `E`, then `kahlerMeasure T S = 0`. -/
theorem kahlerMeasure_null_of_harmPullbackMeasure_null {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (P : Complex.PartialBiholomorphism (ℂ × ℂ) AmbientSpace)
    (hP_cov : ∀ q ∈ P.source, P q = coveringMap (lam : ℂ) q)
    {E : Set (ℂ × ℂ)} (hE_meas : MeasurableSet E) (hE_null : harmPullbackMeasure T P E = 0)
    {S : Set AmbientSpace} (hS_target : S ⊆ P.target)
    (hS_pre : ∀ p ∈ S, P.symm p ∈ E) :
    kahlerMeasure T S = 0 := by
  have hmap := kahlerMeasure_map_symm_eq_withDensity hlam hT P hP_cov
  have hE_k : (((kahlerMeasure T).restrict P.target).map (symmMeas P)) E = 0 := by
    rw [hmap, withDensity_apply _ hE_meas]
    exact setLIntegral_measure_zero _ _ hE_null
  rw [Measure.map_apply (measurable_symmMeas P) hE_meas,
    Measure.restrict_apply ((measurable_symmMeas P) hE_meas)] at hE_k
  refine measure_mono_null (t := symmMeas P ⁻¹' E ∩ P.target) (fun p hp ↦ ?_) hE_k
  refine ⟨?_, hS_target hp⟩
  rw [mem_preimage, symmMeas_apply_of_mem P (hS_target hp)]
  exact hS_pre p hp

/-! ### 4. Coordinate-Swap Reduction `|λ| > 1 ↦ 0 < |λ| ≤ 1` -/

/-- `coordSwapCLE` maps `puncturedBidiscOpens` onto itself. -/
theorem coordSwapCLE_image_puncturedBidisc :
    coordSwapCLE '' (puncturedBidiscOpens : Set AmbientSpace) =
      (puncturedBidiscOpens : Set AmbientSpace) := by
  ext p; rw [coe_puncturedBidiscOpens]; constructor
  · rintro ⟨q, hq, rfl⟩; rw [mem_puncturedBidisc_iff] at hq ⊢
    exact ⟨coordSwapCLE_mem_bidisc_iff.mpr hq.1, fun h0 ↦
      hq.2 (coordSwapCLE.injective (h0.trans (map_zero _).symm))⟩
  · intro hp; rw [mem_puncturedBidisc_iff] at hp
    refine ⟨coordSwapCLE p, ⟨coordSwapCLE_mem_bidisc_iff.mpr hp.1, fun h0 ↦
      hp.2 (coordSwapCLE.injective (h0.trans (map_zero _).symm))⟩, coordSwapCLE_coordSwapCLE p⟩

/-- `coordSwapCLE` maps `bidiscOpens 1` onto itself. -/
theorem coordSwapCLE_image_unitBidisc :
    coordSwapCLE '' (bidiscOpens 1 : Set AmbientSpace) = (bidiscOpens 1 : Set AmbientSpace) := by
  ext p; rw [coe_bidiscOpens]; constructor
  · rintro ⟨q, hq, rfl⟩; exact coordSwapCLE_mem_bidisc_iff.mpr hq
  · intro hp; exact ⟨coordSwapCLE p, coordSwapCLE_mem_bidisc_iff.mpr hp,
      coordSwapCLE_coordSwapCLE p⟩

private lemma coordSwapCLE_linearVecField {lam : ℂ} (hlam : lam ≠ 0) (p : AmbientSpace) :
    coordSwapCLE (linearVecField 1 lam p) = lam • linearVecField 1 lam⁻¹ (coordSwapCLE p) := by
  apply ambientSpace_ext <;> simp [linearVecField_apply, hlam]

private lemma eq_rec_symm_isBidegree11 {Ω₁ Ω₂ : Opens AmbientSpace} (h : Ω₁ = Ω₂)
    {T : Distribution.CurrentDim Ω₂ 2} (hbi : IsBidegree11 T) :
    IsBidegree11 (h.symm ▸ T) := by
  cases h; exact hbi

private lemma eq_rec_symm_isDdcClosed' {Ω₁ Ω₂ : Opens AmbientSpace} (h : Ω₁ = Ω₂)
    {T : Distribution.CurrentDim Ω₂ 2} (hddc : IsDdcClosed T) :
    IsDdcClosed (h.symm ▸ T) := by
  cases h; exact hddc

/-- Pushing forward a directed harmonic current for `linearFoliation lam hlam 1` along
`coordSwapCLE` yields a directed harmonic current for `linearFoliation lam⁻¹ (inv_ne_zero hlam) 1`.
-/
theorem isDirectedHarmonicCurrent_currentPushforwardCLE_coordSwap {lam : ℂ} (hlam : lam ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation lam hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq lam hlam).symm ▸ T)) :
    IsDirectedHarmonicCurrent (linearFoliation lam⁻¹ (inv_ne_zero hlam) 1 zero_lt_one)
      ((linearFoliation_regOpens_eq lam⁻¹ (inv_ne_zero hlam)).symm ▸
        currentPushforwardCLE coordSwapCLE coordSwapCLE_image_puncturedBidisc T) := by
  set T' := currentPushforwardCLE coordSwapCLE coordSwapCLE_image_puncturedBidisc T
  have hpos_T : IsPositiveCurrent11 T := hT.isPositiveCurrent11_punctured hlam
  have hddc_T : IsDdcClosed T := hT.isDdcClosed_punctured hlam
  have hpos_T' : IsPositiveCurrent11 T' :=
    isPositiveCurrent11_currentPushforwardCLE coordSwapCLE coordSwapCLE_image_puncturedBidisc hpos_T
  have hddc_T' : IsDdcClosed T' :=
    isDdcClosed_currentPushforwardCLE coordSwapCLE coordSwapCLE_image_puncturedBidisc hddc_T
  have hreg1 := linearFoliation_regOpens_eq lam hlam
  have hreg2 := linearFoliation_regOpens_eq lam⁻¹ (inv_ne_zero hlam)
  rw [isDirectedHarmonicCurrent_iff]
  refine ⟨eq_rec_symm_isBidegree11 hreg2 (isPositiveCurrent11_iff.mp hpos_T').1,
    fun ω hω ↦ ?_, eq_rec_symm_isDdcClosed' hreg2 hddc_T'⟩
  let ω' : 𝓓(puncturedBidiscOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) :=
    TestFunction.monoCLMℂ ω
  rw [eq_rec_symm_apply hreg2 T' ω, show (TestFunction.monoCLMℂ ω :
      𝓓(puncturedBidiscOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)) = ω' from rfl,
    currentPushforwardCLE_apply]
  let ω'' : 𝓓((linearFoliation lam hlam 1 zero_lt_one).regOpens,
      AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) :=
    TestFunction.monoCLMℂ
      (pullbackTestFormCLM coordSwapCLE coordSwapCLE_image_puncturedBidisc ω')
  have hT_eval : T (pullbackTestFormCLM coordSwapCLE coordSwapCLE_image_puncturedBidisc ω') =
      (hreg1.symm ▸ T) ω'' := by
    rw [eq_rec_symm_apply hreg1 T ω'']
    congr 1; ext p v
    simp only [ω'', TestFunction.monoCLMℂ_apply (le_of_eq hreg1),
      TestFunction.monoCLMℂ_apply (le_of_eq hreg1.symm)]
  rw [hT_eval]
  have hT_pl := (isDirectedHarmonicCurrent_iff.mp hT).2.1
  refine hT_pl ω'' ((isPlaqueNonnegForm_linearFoliation_iff hlam ω'').mpr fun p hp ↦ ?_)
  have hswp : coordSwapCLE p ∈ puncturedBidisc := by
    rw [mem_puncturedBidisc_iff] at hp ⊢
    exact ⟨coordSwapCLE_mem_bidisc_iff.mpr hp.1, fun h0 ↦
      hp.2 (coordSwapCLE.injective (h0.trans (map_zero _).symm))⟩
  have hpl := (isPlaqueNonnegForm_linearFoliation_iff (inv_ne_zero hlam) ω).mp hω
    (coordSwapCLE p) hswp
  change ((ω'' p) ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p]).im = 0 ∧
    0 ≤ ((ω'' p) ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p]).re
  have hω''_pt : ω'' p = (ω (coordSwapCLE p)).compContinuousLinearMap
      (coordSwapCLE.toContinuousLinearMap.restrictScalars ℝ) := by
    simp only [ω'', ω', TestFunction.monoCLMℂ_apply (le_of_eq hreg1.symm),
      pullbackTestFormCLM_apply, TestFunction.monoCLMℂ_apply (le_of_eq hreg2)]
  rw [hω''_pt, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    show ((coordSwapCLE.toContinuousLinearMap.restrictScalars ℝ : AmbientSpace → AmbientSpace) ∘
      ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p]) =
      ![lam • linearVecField 1 lam⁻¹ (coordSwapCLE p),
        Complex.I • (lam • linearVecField 1 lam⁻¹ (coordSwapCLE p))] by
      funext i; fin_cases i
      · exact coordSwapCLE_linearVecField hlam p
      · change coordSwapCLE (Complex.I • linearVecField 1 lam p) = _
        rw [coordSwapCLE.map_smul, coordSwapCLE_linearVecField hlam p]; rfl,
    covector_apply_smul_complexLine, smul_eq_mul]
  have hlam_pos : 0 ≤ ‖lam‖ ^ 2 := sq_nonneg _
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.mul_re, sub_zero]
  exact ⟨by simp [hpl.1], mul_nonneg hlam_pos hpl.2⟩

/-- `currentPushforwardCLE coordSwapCLE` preserves `HasFiniteMass`. -/
theorem hasFiniteMass_currentPushforwardCLE_coordSwap
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} (hT : IsPositiveCurrent11 T)
    (hfin : HasFiniteMass T) :
    HasFiniteMass (currentPushforwardCLE coordSwapCLE coordSwapCLE_image_puncturedBidisc T) := by
  rw [hasFiniteMass_iff] at hfin ⊢
  rw [kahlerMass_currentPushforwardCLE_of_norm_eq coordSwapCLE
    coordSwapCLE_image_puncturedBidisc norm_coordSwapCLE hT, coe_puncturedBidiscOpens,
    show coordSwapCLE ⁻¹' puncturedBidisc = (puncturedBidiscOpens : Set AmbientSpace) by
      ext p; simp [mem_puncturedBidisc_iff, mem_unitBidisc_iff, and_comm,
        coordSwapCLE.injective.eq_iff' (map_zero _)]]
  exact hfin

/-- `currentPushforwardCLE coordSwapCLE` preserves `NoSeparatrixMass`. -/
theorem noSeparatrixMass_currentPushforwardCLE_coordSwap
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} (hT : IsPositiveCurrent11 T)
    (hnosep : NoSeparatrixMass T) :
    NoSeparatrixMass (currentPushforwardCLE coordSwapCLE coordSwapCLE_image_puncturedBidisc T) := by
  rw [noSeparatrixMass_iff] at hnosep ⊢
  rw [kahlerMass_currentPushforwardCLE_of_norm_eq coordSwapCLE coordSwapCLE_image_puncturedBidisc
      norm_coordSwapCLE hT,
    kahlerMass_currentPushforwardCLE_of_norm_eq coordSwapCLE coordSwapCLE_image_puncturedBidisc
      norm_coordSwapCLE hT]
  have h1 : coordSwapCLE ⁻¹' zSeparatrix = wSeparatrix := by
    ext p; simp [mem_zSeparatrix_iff, mem_wSeparatrix_iff, mem_puncturedBidisc_iff,
      mem_unitBidisc_iff, and_comm, coordSwapCLE.injective.eq_iff' (map_zero _)]
  have h2 : coordSwapCLE ⁻¹' wSeparatrix = zSeparatrix := by
    ext p; simp [mem_zSeparatrix_iff, mem_wSeparatrix_iff, mem_puncturedBidisc_iff,
      mem_unitBidisc_iff, and_comm, coordSwapCLE.injective.eq_iff' (map_zero _)]
  rw [h1, h2]; exact ⟨hnosep.2, hnosep.1⟩

/-- Pushforward of `posCovectorMeasure T ℓ` along any `L : AmbientSpace ≃L[ℂ] AmbientSpace`. -/
theorem posCovectorMeasure_currentPushforwardCLE (L : AmbientSpace ≃L[ℂ] AmbientSpace)
    {Ω₁ Ω₂ : Opens AmbientSpace} (hΩ : L '' (Ω₁ : Set AmbientSpace) = (Ω₂ : Set AmbientSpace))
    {T : Distribution.CurrentDim Ω₁ 2} (hT : IsPositiveCurrent11 T) (ℓ : AmbientSpace →L[ℂ] ℂ) :
    posCovectorMeasure (currentPushforwardCLE L hΩ T) ℓ =
      (posCovectorMeasure T (ℓ.comp L.toContinuousLinearMap)).map L := by
  let e := L.toHomeomorph.toMeasurableEquiv
  change posCovectorMeasure (currentPushforwardCLE L hΩ T) ℓ =
    (posCovectorMeasure T (ℓ.comp L.toContinuousLinearMap)).map e
  have hc_map : ((posCovectorMeasure T (ℓ.comp L.toContinuousLinearMap)).map e)
      (Ω₂ : Set AmbientSpace)ᶜ = 0 := by
    rw [MeasurableEquiv.map_apply]
    change (posCovectorMeasure T (ℓ.comp L.toContinuousLinearMap))
      (L ⁻¹' (Ω₂ : Set AmbientSpace)ᶜ) = 0
    rw [preimage_compl, ← hΩ, preimage_image_eq _ L.injective]
    exact posCovectorMeasure_compl T _
  have hfin_map : ∀ K : Set AmbientSpace, IsCompact K → K ⊆ (Ω₂ : Set AmbientSpace) →
      ((posCovectorMeasure T (ℓ.comp L.toContinuousLinearMap)).map e) K < ⊤ := fun K hK hKΩ ↦ by
    rw [MeasurableEquiv.map_apply, show e ⁻¹' K = L.symm '' K by
      ext x; exact ⟨fun hx ↦ ⟨L x, hx, L.symm_apply_apply x⟩,
        by rintro ⟨y, hy, rfl⟩; change L (L.symm y) ∈ K; simpa using hy⟩]
    refine posCovectorMeasure_compact_lt_top T _ (hK.image L.symm.continuous) ?_
    rintro x ⟨y, hy, rfl⟩
    have hy2 := hKΩ hy; rw [← hΩ] at hy2
    obtain ⟨z, hz, hz_eq⟩ := hy2
    rw [← hz_eq, L.symm_apply_apply]; exact hz
  refine measure_eq_of_eq_on_testFun (posCovectorMeasure_compl _ ℓ) hc_map
    (fun K hK hKΩ ↦ posCovectorMeasure_compact_lt_top _ ℓ hK hKΩ) hfin_map fun φ ↦ ?_
  let pbφ : 𝓓(Ω₁, ℝ) :=
    { toFun := fun x ↦ φ (L x)
      contDiff' := φ.contDiff.comp (L.toContinuousLinearMap.restrictScalars ℝ).contDiff
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
        (φ.hasCompactSupport.isCompact.image L.symm.continuous) fun x hx ↦
          ⟨L x, subset_tsupport (φ : AmbientSpace → ℝ) (Function.mem_support.mpr hx),
            L.symm_apply_apply x⟩
      tsupport_subset' := by
        rw [← preimage_image_eq (Ω₁ : Set AmbientSpace) L.injective, hΩ]
        exact (closure_minimal (fun x hx ↦ show L x ∈ tsupport (φ : AmbientSpace → ℝ) from
            subset_tsupport _ (Function.mem_support.mpr hx))
          ((isClosed_tsupport (φ : AmbientSpace → ℝ)).preimage L.continuous)).trans
          (preimage_mono φ.tsupport_subset) }
  rw [integral_posCovectorMeasure_ofReal (isPositiveCurrent11_currentPushforwardCLE L hΩ hT) ℓ φ,
    MeasureTheory.integral_map_equiv e, show (∫ x, φ (e x) ∂posCovectorMeasure T _) =
      ∫ x, pbφ x ∂posCovectorMeasure T _ from rfl,
    integral_posCovectorMeasure_ofReal hT (ℓ.comp L.toContinuousLinearMap) pbφ,
    currentPushforwardCLE_apply]
  congr 1; congr 1; ext x v
  simp [pbφ, pos11Covector_apply]

/-- `trivialExtension` preserves `posCovectorMeasure T ℓ` for every `ℓ : AmbientSpace →L[ℂ] ℂ`. -/
theorem posCovectorMeasure_trivialExtension
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} (hpos : IsPositiveCurrent11 T)
    (hfin : HasFiniteMass T) (ℓ : AmbientSpace →L[ℂ] ℂ) :
    posCovectorMeasure (trivialExtension T) ℓ = posCovectorMeasure T ℓ := by
  have hpos_ext : IsPositiveCurrent11 (trivialExtension T) :=
    isPositiveCurrent11_trivialExtension T
  have h0_ext : posCovectorMeasure (trivialExtension T) ℓ ({0} : Set AmbientSpace) = 0 := by
    have hle :=
      posCovectorMeasure_le_smul_kahlerMeasure (trivialExtension T) ℓ ({0} : Set AmbientSpace)
    rw [kahlerMeasure_trivialExtension hpos hfin] at hle
    have hk0 : kahlerMeasure T ({0} : Set AmbientSpace) = 0 :=
      measure_mono_null (t := (puncturedBidiscOpens : Set AmbientSpace)ᶜ)
        (fun p hp hp' ↦ by
          rw [coe_puncturedBidiscOpens] at hp'; exact hp'.2 (mem_singleton_iff.mp hp))
        (kahlerMeasure_compl T)
    exact le_antisymm (hle.trans_eq (by simp [hk0])) bot_le
  have h0_T : posCovectorMeasure T ℓ ({0} : Set AmbientSpace) = 0 :=
    measure_mono_null (t := (puncturedBidiscOpens : Set AmbientSpace)ᶜ)
      (fun p hp hp' ↦ by
        rw [coe_puncturedBidiscOpens] at hp'; exact hp'.2 (mem_singleton_iff.mp hp))
      (posCovectorMeasure_compl T ℓ)
  have hc_T : posCovectorMeasure T ℓ (bidiscOpens 1 : Set AmbientSpace)ᶜ = 0 :=
    measure_mono_null (t := (puncturedBidiscOpens : Set AmbientSpace)ᶜ)
      (fun p hp hp' ↦ by
        rw [coe_puncturedBidiscOpens] at hp'; rw [coe_bidiscOpens] at hp; exact hp hp'.1)
      (posCovectorMeasure_compl T ℓ)
  have h_punc : (posCovectorMeasure (trivialExtension T) ℓ).restrict puncturedBidisc =
      (posCovectorMeasure T ℓ).restrict puncturedBidisc := by
    have hc1 : ((posCovectorMeasure (trivialExtension T) ℓ).restrict puncturedBidisc)
        (puncturedBidiscOpens : Set AmbientSpace)ᶜ = 0 := by
      rw [coe_puncturedBidiscOpens,
        Measure.restrict_apply isOpen_puncturedBidisc.measurableSet.compl,
        compl_inter_self, measure_empty]
    have hc2 : ((posCovectorMeasure T ℓ).restrict puncturedBidisc)
        (puncturedBidiscOpens : Set AmbientSpace)ᶜ = 0 := by
      rw [coe_puncturedBidiscOpens,
        Measure.restrict_apply isOpen_puncturedBidisc.measurableSet.compl,
        compl_inter_self, measure_empty]
    refine measure_eq_of_eq_on_testFun hc1 hc2
      (fun K hK hKΩ ↦ (Measure.restrict_le_self _).trans_lt
        (posCovectorMeasure_compact_lt_top _ _ hK (by
          rw [coe_puncturedBidiscOpens] at hKΩ; rw [coe_bidiscOpens]
          exact fun p hp ↦ (hKΩ hp).1)))
      (fun K hK hKΩ ↦ (Measure.restrict_le_self _).trans_lt
        (posCovectorMeasure_compact_lt_top _ _ hK hKΩ)) fun φ ↦ ?_
    have hts := φ.tsupport_subset
    rw [coe_puncturedBidiscOpens] at hts
    have h_res_eq : ∀ μ : Measure AmbientSpace,
        ∫ p, φ p ∂(μ.restrict puncturedBidisc) = ∫ p, φ p ∂μ := fun μ ↦ by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ.restrict puncturedBidisc)
          fun p hp ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hts hm),
        Measure.restrict_restrict isOpen_puncturedBidisc.measurableSet, inter_self,
        setIntegral_eq_integral_of_forall_compl_eq_zero
          fun p hp ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hts hm)]
    rw [h_res_eq, h_res_eq]
    have hle : puncturedBidiscOpens ≤ bidiscOpens 1 := fun p hp ↦ by
      rw [← SetLike.mem_coe, coe_puncturedBidiscOpens] at hp
      rw [← SetLike.mem_coe, coe_bidiscOpens]; exact hp.1
    let φ' : 𝓓(bidiscOpens 1, ℝ) := TestFunction.monoCLM ℝ φ
    have hφ'_eq : (φ' : AmbientSpace → ℝ) = φ := by
      ext p; simp [φ', TestFunction.monoCLM_apply, hle]
    have hω_eq : smulConstCovectorCLM (bidiscOpens 1) (pos11Covector ℓ)
        (ofRealTestFun (bidiscOpens 1) φ') =
        (TestFunction.monoCLMℂ
          (smulConstCovectorCLM puncturedBidiscOpens (pos11Covector ℓ)
            (ofRealTestFun puncturedBidiscOpens φ)) :
          𝓓(bidiscOpens 1, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)) := by
      ext p v
      rw [TestFunction.monoCLMℂ_apply hle]
      simp [smulConstCovectorCLM_apply, ofRealTestFun_apply, congrFun hφ'_eq p]
    rw [show ∫ p, φ p ∂posCovectorMeasure (trivialExtension T) ℓ =
        ∫ p, φ' p ∂posCovectorMeasure (trivialExtension T) ℓ from by simp [hφ'_eq],
      integral_posCovectorMeasure_ofReal hpos_ext ℓ φ',
      integral_posCovectorMeasure_ofReal hpos ℓ φ, hω_eq,
      ← Distribution.currentRestrictCLM_apply, currentRestrictCLM_trivialExtension hpos hfin]
  ext S hS
  rw [← measure_inter_add_sdiff S isOpen_puncturedBidisc.measurableSet,
    ← measure_inter_add_sdiff (μ := posCovectorMeasure T ℓ) S isOpen_puncturedBidisc.measurableSet]
  have h_punc_S : posCovectorMeasure (trivialExtension T) ℓ (S ∩ puncturedBidisc) =
      posCovectorMeasure T ℓ (S ∩ puncturedBidisc) := by
    have := congrArg (fun m : Measure AmbientSpace ↦ m S) h_punc
    simpa [Measure.restrict_apply hS] using this
  have h_diff1 : posCovectorMeasure (trivialExtension T) ℓ (S \ puncturedBidisc) = 0 := by
    have hsub : S \ puncturedBidisc ⊆ {0} ∪ (bidiscOpens 1 : Set AmbientSpace)ᶜ := by
      rintro p ⟨_, hnp⟩
      rw [mem_puncturedBidisc_iff, not_and_or, not_not] at hnp
      rcases hnp with h1 | h0
      · exact Or.inr (by rw [coe_bidiscOpens]; exact h1)
      · exact Or.inl h0
    exact measure_mono_null hsub (measure_union_null h0_ext
      (posCovectorMeasure_compl (trivialExtension T) ℓ))
  have h_diff2 : posCovectorMeasure T ℓ (S \ puncturedBidisc) = 0 := by
    have hsub : S \ puncturedBidisc ⊆ {0} ∪ (bidiscOpens 1 : Set AmbientSpace)ᶜ := by
      rintro p ⟨_, hnp⟩
      rw [mem_puncturedBidisc_iff, not_and_or, not_not] at hnp
      rcases hnp with h1 | h0
      · exact Or.inr (by rw [coe_bidiscOpens]; exact h1)
      · exact Or.inl h0
    exact measure_mono_null hsub (measure_union_null h0_T hc_T)
  rw [h_punc_S, h_diff1, h_diff2]

/-- `trivialExtension` commutes with `currentPushforwardCLE coordSwapCLE`. -/
theorem trivialExtension_currentPushforwardCLE_coordSwap
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} (hpos : IsPositiveCurrent11 T)
    (hfin : HasFiniteMass T) :
    trivialExtension (currentPushforwardCLE coordSwapCLE coordSwapCLE_image_puncturedBidisc T) =
      currentPushforwardCLE coordSwapCLE coordSwapCLE_image_unitBidisc (trivialExtension T) := by
  set T' := currentPushforwardCLE coordSwapCLE coordSwapCLE_image_puncturedBidisc T
  set S₁ := trivialExtension T'
  set S₂ := currentPushforwardCLE coordSwapCLE coordSwapCLE_image_unitBidisc (trivialExtension T)
  have hpos_T' : IsPositiveCurrent11 T' :=
    isPositiveCurrent11_currentPushforwardCLE coordSwapCLE coordSwapCLE_image_puncturedBidisc hpos
  have hfin_T' : HasFiniteMass T' := hasFiniteMass_currentPushforwardCLE_coordSwap hpos hfin
  have hpos_ext : IsPositiveCurrent11 (trivialExtension T) :=
    isPositiveCurrent11_trivialExtension T
  have hpos_S₂ : IsPositiveCurrent11 S₂ :=
    isPositiveCurrent11_currentPushforwardCLE coordSwapCLE coordSwapCLE_image_unitBidisc hpos_ext
  have hpos_S₁ : IsPositiveCurrent11 S₁ := isPositiveCurrent11_trivialExtension T'
  ext ω
  rw [apply_eq_sum_integral_posCovectorMeasure hpos_S₁ ω,
    apply_eq_sum_integral_posCovectorMeasure hpos_S₂ ω]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [posCovectorMeasure_trivialExtension hpos_T' hfin_T' (pos11BasisLinForm k),
    posCovectorMeasure_currentPushforwardCLE coordSwapCLE coordSwapCLE_image_puncturedBidisc
      hpos (pos11BasisLinForm k),
    posCovectorMeasure_currentPushforwardCLE coordSwapCLE coordSwapCLE_image_unitBidisc
      hpos_ext (pos11BasisLinForm k),
    posCovectorMeasure_trivialExtension hpos hfin _]

/-- `currentPushforwardCLE coordSwapCLE` preserves `IsDdcClosed (trivialExtension T)`. -/
theorem isDdcClosed_trivialExtension_currentPushforwardCLE_coordSwap
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} (hpos : IsPositiveCurrent11 T)
    (hfin : HasFiniteMass T) (hddc : IsDdcClosed (trivialExtension T)) :
    IsDdcClosed (trivialExtension
      (currentPushforwardCLE coordSwapCLE coordSwapCLE_image_puncturedBidisc T)) := by
  rw [trivialExtension_currentPushforwardCLE_coordSwap hpos hfin]
  exact isDdcClosed_currentPushforwardCLE coordSwapCLE coordSwapCLE_image_unitBidisc hddc

/-- `currentPushforwardCLE coordSwapCLE` preserves `lelongNumberAtZero`. -/
theorem lelongNumberAtZero_currentPushforwardCLE_coordSwap
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} (hpos : IsPositiveCurrent11 T) :
    lelongNumberAtZero
        (currentPushforwardCLE coordSwapCLE coordSwapCLE_image_puncturedBidisc T) =
      lelongNumberAtZero T :=
  lelongNumberAtZero_currentPushforwardCLE_of_norm_eq coordSwapCLE
    coordSwapCLE_image_puncturedBidisc norm_coordSwapCLE
    (fun _ _ ↦ by ext p; simp [mem_bidisc_iff, and_comm]) hpos

/-- `currentPushforwardCLE coordSwapCLE T ≠ 0 ↔ T ≠ 0`. -/
theorem currentPushforwardCLE_coordSwap_ne_zero_iff
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) :
    currentPushforwardCLE coordSwapCLE coordSwapCLE_image_puncturedBidisc T ≠ 0 ↔ T ≠ 0 := by
  rw [ne_eq, ne_eq, not_iff_not]
  exact (currentPushforwardCLE coordSwapCLE coordSwapCLE_image_puncturedBidisc).map_eq_zero_iff

end Papers.arxiv_2011_05909
end
