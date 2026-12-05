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

public import Papers.arxiv_2011_05909.Witnesses

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Negative-`λ` Joint Non-Vacuity Witness (Theorem 1.5)

This module constructs an explicit nonzero finite-mass directed harmonic current `T` for the
resonant negative saddle `λ = -1` (`z ∂_z - w ∂_w`), namely the current of integration along the
holomorphic hyperbola leaf `z w = 1 / 2` inside `𝔻² \ {0}`.

The main theorem `witness_hyperbola_neg_one` certifies under standard Lean axioms that `T` jointly
satisfies every hypothesis of Theorem 1.5 (`zero_lelongNumberAtZero_of_periodic_of_neg` and
`mainTheorem_lelongNumberAtZero`): `IsDirectedHarmonicCurrent`, `HasFiniteMass T`,
`NoSeparatrixMass T`, `IsPeriodicCurrent (-1) T`, `IsDdcClosed (trivialExtension T)`, `T ≠ 0`,
and `lelongNumberAtZero T = 0`.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal Real Interval

namespace Papers.arxiv_2011_05909

private lemma integral_iteratedDeriv_two_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) : ∫ x : ℝ, iteratedDeriv 2 f x = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hR' : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let M : ℝ := max R 1 + 1
  have hzero : ∀ x : ℝ, max R 1 < |x| → f x = 0 := fun x hx ↦ by
    by_contra hne
    have hmem := hR (subset_tsupport f (Function.mem_support.mpr hne))
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    linarith [le_max_left R 1]
  have hderiv_zero : ∀ x : ℝ, max R 1 < |x| → deriv f x = 0 := fun x hx ↦ by
    have hev : f =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen {y : ℝ | max R 1 < |y|} := isOpen_lt continuous_const continuous_abs
      exact Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ hzero y hy
    simpa using hev.deriv_eq
  have hd2_zero : ∀ x : ℝ, max R 1 < |x| → iteratedDeriv 2 f x = 0 := fun x hx ↦ by
    have hev : deriv f =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen {y : ℝ | max R 1 < |y|} := isOpen_lt continuous_const continuous_abs
      exact Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ hderiv_zero y hy
    rw [iteratedDeriv_succ, iteratedDeriv_one]; simpa using hev.deriv_eq
  have hM_lt : max R 1 < M := by dsimp [M]; linarith
  have hM_neg : max R 1 < |-M| := by rw [abs_neg, abs_of_pos (by linarith)]; exact hM_lt
  have hM_pos : max R 1 < |M| := by rw [abs_of_pos (by linarith)]; exact hM_lt
  have hset : ∫ x : ℝ, iteratedDeriv 2 f x = ∫ x in Ioc (-M) M, iteratedDeriv 2 f x := by
    symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hd2_zero x ?_
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with h1 | h2
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [hset, ← intervalIntegral.integral_of_le (by linarith)]
  have hd1 : Differentiable ℝ (deriv f) := by
    simpa [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -M) (b := M)
    (f := deriv f) (f' := iteratedDeriv 2 f)
    (fun x _ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hd1 x).hasDerivAt)
    ((hf.continuous_iteratedDeriv 2 le_rfl).intervalIntegrable (-M) M)
  rw [hftc, hderiv_zero M hM_pos, hderiv_zero (-M) hM_neg, sub_self]

private lemma laplacian_congr_of_eventuallyEq {f₁ f₂ : ℂ → ℝ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    Laplacian.laplacian f₁ z = Laplacian.laplacian f₂ z := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [(h.iteratedFDeriv ℝ 2).self_of_nhds]

private lemma integral_laplacian_eq_zero {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hsupp : HasCompactSupport ψ) : ∫ z : ℂ, Laplacian.laplacian ψ z = 0 := by
  have hm := (Complex.measurePreserving_measurableEquivRealProd_reProdIm (s := univ) (t := univ)
    MeasurableSet.univ MeasurableSet.univ).symm
  have huniv : (univ : Set ℝ) ×ℂ (univ : Set ℝ) = univ := by ext z; simp [Complex.mem_reProdIm]
  rw [huniv, Measure.restrict_univ, Measure.restrict_univ] at hm
  rw [← hm.integral_comp']
  have hsymm (x y : ℝ) : Complex.measurableEquivRealProd.symm (x, y) =
      (x : ℂ) + (y : ℂ) * Complex.I := Complex.ext (by simp) (by simp)
  have hmap : Continuous (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) := by fun_prop
  have hint_g : Integrable (fun q : ℝ × ℝ ↦
      Laplacian.laplacian ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) (volume.prod volume) :=
    (hψ.continuous_laplacian.comp hmap).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (hsupp.isCompact.image Complex.equivRealProdCLM.continuous) fun q hq ↦
          ⟨(q.1 : ℂ) + (q.2 : ℂ) * Complex.I,
            TauCeti.tsupport_laplacian_subset ψ (subset_tsupport _ (Function.mem_support.mp hq)),
            by ext <;> simp [Complex.equivRealProdCLM_apply]⟩)
  have heq : (fun q : ℝ × ℝ ↦ Laplacian.laplacian ψ (Complex.measurableEquivRealProd.symm q)) =
      fun q : ℝ × ℝ ↦ Laplacian.laplacian ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) := by
    ext ⟨x, y⟩; simp [hsymm]
  rw [heq]
  have hcomp_x (y : ℝ) : ContDiff ℝ 2 (fun x : ℝ ↦ ψ ((x : ℂ) + (y : ℂ) * Complex.I)) :=
    hψ.comp (Complex.ofRealCLM.contDiff.add contDiff_const)
  have hcomp_y (x : ℝ) : ContDiff ℝ 2 (fun y : ℝ ↦ ψ ((x : ℂ) + (y : ℂ) * Complex.I)) :=
    hψ.comp (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have hsupp_x (y : ℝ) : HasCompactSupport (fun x : ℝ ↦ ψ ((x : ℂ) + (y : ℂ) * Complex.I)) :=
    HasCompactSupport.of_support_subset_isCompact
      (hsupp.isCompact.image Complex.continuous_re) fun x hx ↦
        ⟨(x : ℂ) + (y : ℂ) * Complex.I, subset_tsupport _ (Function.mem_support.mp hx), by simp⟩
  have hsupp_y (x : ℝ) : HasCompactSupport (fun y : ℝ ↦ ψ ((x : ℂ) + (y : ℂ) * Complex.I)) :=
    HasCompactSupport.of_support_subset_isCompact
      (hsupp.isCompact.image Complex.continuous_im) fun y hy ↦
        ⟨(x : ℂ) + (y : ℂ) * Complex.I, subset_tsupport _ (Function.mem_support.mp hy), by simp⟩
  have h1 : Integrable (fun q : ℝ × ℝ ↦
      iteratedDeriv 2 (fun t : ℝ ↦ ψ ((t : ℂ) + (q.2 : ℂ) * Complex.I)) q.1)
      (volume.prod volume) := by
    have heq1 : (fun q : ℝ × ℝ ↦
        iteratedDeriv 2 (fun t : ℝ ↦ ψ ((t : ℂ) + (q.2 : ℂ) * Complex.I)) q.1) =
        fun q : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ ψ) ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) 1 1 := by
      ext ⟨x, y⟩
      let fx : ℝ → ℝ := fun u ↦ ψ ((u : ℂ) + (y : ℂ) * Complex.I)
      have hline := iteratedFDeriv_two_line_eq hψ ((x : ℂ) + (y : ℂ) * Complex.I) 1
      have hsh : (fun t : ℝ ↦ ψ (((x : ℂ) + (y : ℂ) * Complex.I) + t • (1 : ℂ))) =
          fun t : ℝ ↦ fx (t + x) := by ext t; simp [fx, Complex.real_smul]; ring_nf
      rw [hsh, iteratedDeriv_comp_add_const 2 fx x] at hline
      simpa [fx, iteratedFDeriv_two_apply] using hline.symm
    rw [heq1]
    have hcont_fd2 : Continuous (fderiv ℝ (fderiv ℝ ψ)) :=
      (hψ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
    have hcont1 : Continuous (fun q : ℝ × ℝ ↦
        fderiv ℝ (fderiv ℝ ψ) ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) 1 1) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp
        ((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) (1 : ℂ)).continuous.comp
          (hcont_fd2.comp hmap))
    refine hcont1.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (hsupp.isCompact.image Complex.equivRealProdCLM.continuous) fun q hq ↦ ?_)
    have hz : (q.1 : ℂ) + (q.2 : ℂ) * Complex.I ∈ tsupport ψ := by
      by_contra hnot
      have hev : ψ =ᶠ[𝓝 ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hnot
      have h0 : iteratedFDeriv ℝ 2 ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) = 0 := by
        simpa using (hev.iteratedFDeriv ℝ 2).self_of_nhds
      have h0' : fderiv ℝ (fderiv ℝ ψ) ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) 1 1 = 0 := by
        have := congrArg (fun M ↦ M ![1, 1]) h0
        simpa [iteratedFDeriv_two_apply] using this
      exact Function.mem_support.mp hq h0'
    exact ⟨(q.1 : ℂ) + (q.2 : ℂ) * Complex.I, hz, by
      ext <;> simp [Complex.equivRealProdCLM_apply]⟩
  have h2 : Integrable (fun q : ℝ × ℝ ↦
      iteratedDeriv 2 (fun s : ℝ ↦ ψ ((q.1 : ℂ) + (s : ℂ) * Complex.I)) q.2)
      (volume.prod volume) := by
    have hdiff : (fun q : ℝ × ℝ ↦
        iteratedDeriv 2 (fun s : ℝ ↦ ψ ((q.1 : ℂ) + (s : ℂ) * Complex.I)) q.2) =
        fun q : ℝ × ℝ ↦ Laplacian.laplacian ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) -
          iteratedDeriv 2 (fun t : ℝ ↦ ψ ((t : ℂ) + (q.2 : ℂ) * Complex.I)) q.1 := by
      ext ⟨x, y⟩; rw [laplacian_eq_sum_second_derivs hψ x y]; ring
    rw [hdiff]; exact hint_g.sub h1
  have hsplit : (fun q : ℝ × ℝ ↦ Laplacian.laplacian ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) =
      fun q : ℝ × ℝ ↦ iteratedDeriv 2 (fun t : ℝ ↦ ψ ((t : ℂ) + (q.2 : ℂ) * Complex.I)) q.1 +
        iteratedDeriv 2 (fun s : ℝ ↦ ψ ((q.1 : ℂ) + (s : ℂ) * Complex.I)) q.2 := by
    ext ⟨x, y⟩; exact laplacian_eq_sum_second_derivs hψ x y
  rw [hsplit, integral_add h1 h2, MeasureTheory.integral_prod_symm _ h1,
    MeasureTheory.integral_prod _ h2]
  simp_rw [integral_iteratedDeriv_two_eq_zero (hcomp_x _) (hsupp_x _),
    integral_iteratedDeriv_two_eq_zero (hcomp_y _) (hsupp_y _), integral_zero, add_zero]

/-- **Joint non-vacuity witness for Theorem 1.5 (`λ = -1`)**: the current of integration along
the holomorphic hyperbola leaf `z w = 1 / 2` inside `𝔻² \ {0}` jointly satisfies every hypothesis
of `zero_lelongNumberAtZero_of_periodic_of_neg` and `mainTheorem_lelongNumberAtZero` —
`IsDirectedHarmonicCurrent`, `HasFiniteMass T`, `NoSeparatrixMass T`, `IsPeriodicCurrent (-1) T`,
`IsDdcClosed (trivialExtension T)`, and `T ≠ 0` — and has vanishing Lelong number
`lelongNumberAtZero T = 0`. -/
theorem witness_hyperbola_neg_one :
    ∃ T : Distribution.CurrentDim puncturedBidiscOpens 2,
      IsDirectedHarmonicCurrent
        (linearFoliation ((-1 : ℝ) : ℂ) (by norm_num) 1 zero_lt_one)
        ((linearFoliation_regOpens_eq ((-1 : ℝ) : ℂ) (by norm_num)).symm ▸ T) ∧
      HasFiniteMass T ∧ NoSeparatrixMass T ∧ IsPeriodicCurrent (-1 : ℝ) T ∧
      IsDdcClosed (trivialExtension T) ∧ T ≠ 0 ∧ lelongNumberAtZero T = 0 := by
  have hlam : ((-1 : ℝ) : ℂ) ≠ 0 := by norm_num
  let A : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 1}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA_meas : MeasurableSet A := hA_open.measurableSet
  have hA_ne0 : ∀ z ∈ A, z ≠ 0 := fun z hz h0 ↦ by
    have : (1 / 2 : ℝ) < 0 := by simpa [h0] using hz.1
    linarith
  let g : ℂ → AmbientSpace := fun z ↦ mkVec2 z ((2 * z)⁻¹)
  let v : ℂ → AmbientSpace := fun z ↦ mkVec2 1 (-((2 : ℂ) * z ^ 2)⁻¹)
  have hg_contAt : ∀ z : ℂ, z ≠ 0 → ContinuousAt g z := fun z hz ↦
    prodCLE.continuous.continuousAt.comp
      (continuousAt_id.prodMk
        ((continuousAt_const.mul continuousAt_id).inv₀ (mul_ne_zero two_ne_zero hz)))
  have hg_holoAt : ∀ z : ℂ, z ≠ 0 → ContDiffAt ℂ 2 g z := fun z hz ↦ by
    have hinv : ContDiffAt ℂ 2 (fun w : ℂ ↦ (2 * w)⁻¹) z :=
      (contDiffAt_const.mul contDiffAt_id).inv (mul_ne_zero two_ne_zero hz)
    exact prodCLE.toContinuousLinearMap.contDiff.contDiffAt.comp z (contDiffAt_id.prodMk hinv)
  have hg_deriv : ∀ z : ℂ, z ≠ 0 → deriv g z = v z := fun z hz ↦ by
    have hd_inv : HasDerivAt (fun w : ℂ ↦ (2 * w)⁻¹) (-((2 : ℂ) * z ^ 2)⁻¹) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) * w) 2 z := by
        simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
      have h2 := h1.inv (mul_ne_zero two_ne_zero hz)
      convert h2 using 1; field_simp [hz]
    exact (HasDerivAt.mkVec2 (hasDerivAt_id z) hd_inv).deriv
  have hg_meas : Measurable g :=
    prodCLE.continuous.measurable.comp
      (measurable_id.prodMk ((measurable_const.mul measurable_id).inv))
  have hv_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖v z‖ ^ 2)) :=
    ((prodCLE.continuous.measurable.comp
      (measurable_const.prodMk
        (((measurable_const.mul (measurable_id.pow_const 2)).inv).neg))).norm.pow_const
      2).ennreal_ofReal
  have hv_ge : ∀ z : ℂ, 1 ≤ ‖v z‖ ^ 2 := fun z ↦ by
    have hnorm : ‖v z‖ ^ 2 = ‖(1 : ℂ)‖ ^ 2 + ‖-((2 : ℂ) * z ^ 2)⁻¹‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, v, mkVec2]
    rw [hnorm, norm_one, one_pow]; linarith [sq_nonneg ‖-((2 : ℂ) * z ^ 2)⁻¹‖]
  have hv_le : ∀ z ∈ A, ‖v z‖ ^ 2 ≤ 5 := fun z hz ↦ by
    have hnorm : ‖v z‖ ^ 2 = ‖(1 : ℂ)‖ ^ 2 + ‖-((2 : ℂ) * z ^ 2)⁻¹‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, v, mkVec2]
    rw [hnorm, norm_one, one_pow, norm_neg, norm_inv, norm_mul, norm_pow, Complex.norm_ofNat]
    have hpow : (1 / 4 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith [hz.1]
    have h4 : (1 / 2 : ℝ) ≤ 2 * ‖z‖ ^ 2 := by linarith
    have hinv_nn : 0 ≤ (2 * ‖z‖ ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
    have hinv : (2 * ‖z‖ ^ 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  let ν : Measure ℂ := ((volume : Measure ℂ).restrict A).withDensity
    (fun z ↦ ENNReal.ofReal (‖v z‖ ^ 2))
  let κ : Measure AmbientSpace := ν.map g
  have hκ_fin : IsFiniteMeasure κ := ⟨by
    rw [Measure.map_apply hg_meas MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (setLIntegral_mono' hA_meas fun z hz ↦
      ENNReal.ofReal_le_ofReal (hv_le z hz)) ?_
    rw [setLIntegral_const]
    have hsub : A ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by rw [mem_ball, dist_zero_right]; exact hz.2
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (measure_mono hsub) measure_ball_lt_top)⟩
  have hg_mem_punc : ∀ z ∈ A, g z ∈ puncturedBidisc := fun z hz ↦ by
    rw [mem_puncturedBidisc_iff, mem_unitBidisc_iff]
    have hz0 : z ≠ 0 := hA_ne0 z hz
    have hw_lt : ‖(2 * z)⁻¹‖ < 1 := by
      rw [norm_inv, norm_mul, Complex.norm_ofNat, inv_lt_one_iff₀]
      right; linarith [hz.1]
    refine ⟨⟨by simpa [g] using hz.2, by simpa [g] using hw_lt⟩, fun h0 ↦ hz0 ?_⟩
    have := congrArg zCoord h0; simpa [g] using this
  have hκc : κ puncturedBidiscᶜ = 0 := by
    rw [Measure.map_apply hg_meas isOpen_puncturedBidisc.measurableSet.compl,
      withDensity_apply _ (isOpen_puncturedBidisc.measurableSet.compl.preimage hg_meas),
      Measure.restrict_restrict (isOpen_puncturedBidisc.measurableSet.compl.preimage hg_meas)]
    have hemp : g ⁻¹' puncturedBidiscᶜ ∩ A = ∅ := by
      ext z; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro hnot hzA; exact hnot (hg_mem_punc z hzA)
    rw [hemp, setLIntegral_empty]
  let T := unitDirectedCurrent ((-1 : ℝ) : ℂ) κ
  have hddc_bid : ∀ φ : 𝓓(bidiscOpens 1, ℝ), ∫ p, (‖linearVecField 1 ((-1 : ℝ) : ℂ) p‖ ^ 2)⁻¹ *
      (TauCeti.leviForm (φ : AmbientSpace → ℝ) p (linearVecField 1 ((-1 : ℝ) : ℂ) p)
        (linearVecField 1 ((-1 : ℝ) : ℂ) p)).re ∂κ = 0 := fun φ ↦ by
    let ψ : ℂ → ℝ := fun z ↦ if z ∈ A then φ (g z) else 0
    have hψ_ev_in : ∀ z ∈ A, ψ =ᶠ[𝓝 z] ((φ : AmbientSpace → ℝ) ∘ g) := fun z hz ↦
      Filter.eventually_of_mem (hA_open.mem_nhds hz) fun w hw ↦ by simp [ψ, hw]
    have hψ_ev_out : ∀ z ∉ A, ψ =ᶠ[𝓝 z] 0 := fun z hz ↦ by
      by_cases hlt : ‖z‖ < 1 / 2
      · refine Filter.eventually_of_mem
          ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt) fun w hw ↦ ?_
        have hw' : ‖w‖ < 1 / 2 := hw
        have hwA : w ∉ A := fun hA ↦ by linarith [hA.1, hw']
        simp [ψ, hwA]
      · push Not at hlt
        have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hlt; linarith
        have hnot_bid : g z ∉ bidisc 1 := by
          intro hbid; rw [mem_bidisc_iff] at hbid
          have hz_lt1 : ‖z‖ < 1 := by simpa [g] using hbid.1
          have hw_lt1 : ‖(2 * z)⁻¹‖ < 1 := by simpa [g] using hbid.2
          rw [norm_inv, norm_mul, Complex.norm_ofNat] at hw_lt1
          have hgt : 1 < 2 * ‖z‖ := (inv_lt_one_iff₀.mp hw_lt1).resolve_left
            (not_le.mpr (by positivity))
          exact hz ⟨by linarith, hz_lt1⟩
        have hnot_supp : g z ∉ tsupport (φ : AmbientSpace → ℝ) := fun hmem ↦
          hnot_bid (by simpa [coe_bidiscOpens] using φ.tsupport_subset hmem)
        have hnhds : g ⁻¹' (tsupport (φ : AmbientSpace → ℝ))ᶜ ∈ 𝓝 z :=
          (hg_contAt z hz0).preimage_mem_nhds
            ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot_supp)
        refine Filter.eventually_of_mem hnhds fun w hw ↦ ?_
        have hφ0 : φ (g w) = 0 := image_eq_zero_of_notMem_tsupport hw
        simp [ψ, hφ0]
    have hψ_cd : ContDiff ℝ 2 ψ := contDiff_iff_contDiffAt.mpr fun z ↦ by
      by_cases hz : z ∈ A
      · exact ((φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp z
          ((hg_holoAt z (hA_ne0 z hz)).restrict_scalars ℝ)).congr_of_eventuallyEq (hψ_ev_in z hz)
      · exact contDiffAt_const.congr_of_eventuallyEq (hψ_ev_out z hz)
    have hψ_supp : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 1) fun z hz ↦ by
        rw [mem_closedBall, dist_zero_right]
        by_contra hgt; push Not at hgt
        have hzA : z ∉ A := fun h ↦ by linarith [h.2]
        exact Function.mem_support.mp hz (by simp [ψ, hzA])
    have h_meas : AEStronglyMeasurable (fun p : AmbientSpace ↦
        (‖linearVecField 1 ((-1 : ℝ) : ℂ) p‖ ^ 2)⁻¹ *
          (TauCeti.leviForm (φ : AmbientSpace → ℝ) p (linearVecField 1 ((-1 : ℝ) : ℂ) p)
            (linearVecField 1 ((-1 : ℝ) : ℂ) p)).re) κ :=
      (((linearVecField 1 ((-1 : ℝ) : ℂ)).continuous.norm.pow 2).measurable.inv.mul
        (continuous_re_leviForm_linearVecField ((-1 : ℝ) : ℂ) φ).measurable).aestronglyMeasurable
    rw [MeasureTheory.integral_map hg_meas.aemeasurable h_meas,
      integral_withDensity_eq_integral_toReal_smul hv_meas
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have h_eq_on : ∀ z ∈ A, ENNReal.toReal (ENNReal.ofReal (‖v z‖ ^ 2)) •
        ((‖linearVecField 1 ((-1 : ℝ) : ℂ) (g z)‖ ^ 2)⁻¹ *
          (TauCeti.leviForm (φ : AmbientSpace → ℝ) (g z) (linearVecField 1 ((-1 : ℝ) : ℂ) (g z))
            (linearVecField 1 ((-1 : ℝ) : ℂ) (g z))).re) =
        (4 : ℝ)⁻¹ * Laplacian.laplacian ψ z := fun z hz ↦ by
      have hz0 : z ≠ 0 := hA_ne0 z hz
      have hcol : linearVecField 1 ((-1 : ℝ) : ℂ) (g z) = z • v z := by
        apply ambientSpace_ext <;> simp [g, v, linearVecField_apply]
        field_simp [hz0]
      have hddc_c := ddcTestFormCLM_ofReal_comp_holomorphic φ (hg_holoAt z hz0)
      rw [ddcTestFormCLM_ofReal_apply_complexLine, hg_deriv z hz0] at hddc_c
      have hscale := covector_apply_smul_complexLine
        (ddcTestFormCLM (bidiscOpens 1) (ofRealTestFun (bidiscOpens 1) φ) (g z)) z (v z)
      rw [← hcol, ddcTestFormCLM_ofReal_apply_complexLine,
        ddcTestFormCLM_ofReal_apply_complexLine] at hscale
      have hre1 := congrArg Complex.re hddc_c
      have hre2 := congrArg Complex.re hscale
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
        smul_eq_mul] at hre1 hre2
      have hlap_eq : Laplacian.laplacian ψ z = Laplacian.laplacian ((φ : AmbientSpace → ℝ) ∘ g) z :=
        laplacian_congr_of_eventuallyEq (hψ_ev_in z hz)
      rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, hcol, norm_smul, mul_pow, hlap_eq]
      have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      have hvn : ‖v z‖ ≠ 0 := by
        have : (0 : ℝ) < ‖v z‖ ^ 2 := lt_of_lt_of_le zero_lt_one (hv_ge z)
        exact (sq_pos_iff.mp this)
      have hre3 : (TauCeti.leviForm (φ : AmbientSpace → ℝ) (g z) (z • v z) (z • v z)).re =
          ‖z‖ ^ 2 * (1 / 4 * Laplacian.laplacian ((φ : AmbientSpace → ℝ) ∘ g) z) := by
        rw [← hcol]; nlinarith
      rw [hre3]; field_simp [hzn, hvn]
    rw [setIntegral_congr_fun hA_meas h_eq_on, integral_const_mul,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [integral_laplacian_eq_zero hψ_cd hψ_supp, mul_zero]
    · intro z hz
      rw [laplacian_congr_of_eventuallyEq (hψ_ev_out z hz),
        InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
      simp
  have hT_dir : IsDirectedHarmonicCurrent (linearFoliation ((-1 : ℝ) : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq ((-1 : ℝ) : ℂ) hlam).symm ▸ T) := by
    refine isDirectedHarmonicCurrent_unitDirectedCurrent hlam κ hκc fun φ ↦ ?_
    have hle : puncturedBidiscOpens ≤ bidiscOpens 1 := fun p hp ↦ by
      rw [← SetLike.mem_coe, coe_puncturedBidiscOpens] at hp
      rw [← SetLike.mem_coe, coe_bidiscOpens]; exact hp.1
    let φ' : 𝓓(bidiscOpens 1, ℝ) := TestFunction.monoCLM ℝ φ
    have hφ'_eq : (φ' : AmbientSpace → ℝ) = φ := by
      ext p; simp [φ', TestFunction.monoCLM_apply, hle]
    simpa [hφ'_eq] using hddc_bid φ'
  have hT_fin := hasFiniteMass_unitDirectedCurrent hlam κ hκc
  have hT_ddc_ext := isDdcClosed_trivialExtension_unitDirectedCurrent hlam κ hκc hddc_bid
  have hT_per : IsPeriodicCurrent (-1 : ℝ) T :=
    isPeriodicCurrent_of_rat (by rw [Irrational, not_not]; exact ⟨-1, by norm_num⟩) T
  have hT_nosep : NoSeparatrixMass T := by
    rw [noSeparatrixMass_iff, kahlerMass_def, kahlerMass_def,
      kahlerMeasure_unitDirectedCurrent hlam κ hκc]
    have hm_z : MeasurableSet zSeparatrix := isOpen_puncturedBidisc.measurableSet.inter
      (isClosed_singleton.preimage continuous_zCoord).measurableSet
    have hm_w : MeasurableSet wSeparatrix := isOpen_puncturedBidisc.measurableSet.inter
      (isClosed_singleton.preimage continuous_wCoord).measurableSet
    refine ⟨?_, ?_⟩
    · rw [Measure.map_apply hg_meas hm_z, withDensity_apply _ (hm_z.preimage hg_meas),
        Measure.restrict_restrict (hm_z.preimage hg_meas),
        show g ⁻¹' zSeparatrix ∩ A = ∅ by
          ext z; simp only [mem_inter_iff, mem_preimage, mem_zSeparatrix_iff, mem_empty_iff_false,
            iff_false, not_and, g, zCoord_mkVec2]
          intro hz0 hzA; exact hA_ne0 z hzA hz0.2,
        setLIntegral_empty]
    · rw [Measure.map_apply hg_meas hm_w, withDensity_apply _ (hm_w.preimage hg_meas),
        Measure.restrict_restrict (hm_w.preimage hg_meas),
        show g ⁻¹' wSeparatrix ∩ A = ∅ by
          ext z; simp only [mem_inter_iff, mem_preimage, mem_wSeparatrix_iff, mem_empty_iff_false,
            iff_false, not_and, g, wCoord_mkVec2]
          intro hw0 hzA; exact (inv_ne_zero (mul_ne_zero two_ne_zero (hA_ne0 z hzA))) hw0.2,
        setLIntegral_empty]
  have hT_ne0 : T ≠ 0 := by
    refine ne_zero_unitDirectedCurrent_of_pos hlam κ hκc ?_
    rw [Measure.map_apply hg_meas isOpen_puncturedBidisc.measurableSet,
      withDensity_apply _ (isOpen_puncturedBidisc.measurableSet.preimage hg_meas),
      Measure.restrict_restrict (isOpen_puncturedBidisc.measurableSet.preimage hg_meas),
      show g ⁻¹' puncturedBidisc ∩ A = A from inter_eq_right.mpr hg_mem_punc]
    have hball_sub : ball ((3 / 4 : ℝ) : ℂ) (1 / 8) ⊆ A := fun z hz ↦ by
      rw [mem_ball, dist_eq_norm] at hz
      have hc : ‖((3 / 4 : ℝ) : ℂ)‖ = 3 / 4 := by simp
      have h1 : 1 / 2 < ‖z‖ := by
        have := norm_sub_norm_le ((3 / 4 : ℝ) : ℂ) z
        rw [norm_sub_rev] at this; linarith
      have h2 : ‖z‖ < 1 := by
        have := norm_le_norm_sub_add z ((3 / 4 : ℝ) : ℂ)
        linarith
      exact ⟨h1, h2⟩
    have hpos : (0 : ℝ≥0∞) < ∫⁻ z in A, ENNReal.ofReal (‖v z‖ ^ 2) ∂volume := by
      calc (0 : ℝ≥0∞)
          < volume (ball ((3 / 4 : ℝ) : ℂ) (1 / 8)) :=
              Metric.measure_ball_pos volume _ (by norm_num)
        _ = ∫⁻ _ in ball ((3 / 4 : ℝ) : ℂ) (1 / 8), (1 : ℝ≥0∞) ∂volume := by
              rw [setLIntegral_const, one_mul]
        _ ≤ ∫⁻ z in ball ((3 / 4 : ℝ) : ℂ) (1 / 8), ENNReal.ofReal (‖v z‖ ^ 2) ∂volume :=
              setLIntegral_mono' measurableSet_ball fun z _ ↦ ENNReal.one_le_ofReal.mpr (hv_ge z)
        _ ≤ ∫⁻ z in A, ENNReal.ofReal (‖v z‖ ^ 2) ∂volume := lintegral_mono_set hball_sub
    exact hpos.ne'
  exact ⟨T, hT_dir, hT_fin, hT_nosep, hT_per, hT_ddc_ext, hT_ne0,
    zero_lelongNumberAtZero_of_periodic_of_neg (by norm_num) hT_dir hT_fin hT_nosep hT_per⟩

end Papers.arxiv_2011_05909
end
