/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajan Puri, "Non-uniqueness for the ab
   family of equations in periodic case", arXiv:2003.09250v1, https://arxiv.org/abs/2003.09250v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_09250.PeakonPairing
public import Papers.arxiv_2003_09250.SobolevLimit

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Periodic Two-Peakon ODE Equivalence and Traveling One-Peakon Weak Solutions

Proves almost-everywhere uniqueness of periodic spatial weak derivatives
(`HasPeriodicWeakDeriv.ae_eq`), establishes the distributional equivalence between the periodic
two-peakon ansatz and the `4 × 4` ODE system (`periodic_case.tex` Lemma 2.1,
Eqs. (4)–(5)), and proves global weak solutions for periodic traveling one-peakons
(`travelingPeakon`, `onePeakonWave`) together with time-translation invariance of `IsABWeakSolution`
for Rajan Puri, *Non-uniqueness for the ab-family of equations in Periodic case*
(`arXiv:2003.09250v1`).

## Main declarations

* `Papers.arxiv_2003_09250.HasPeriodicWeakDeriv.ae_eq`: almost-everywhere uniqueness of periodic
  spatial weak derivatives on `AddCircle (2 * π)`.
* `Papers.arxiv_2003_09250.twoPeakon_isABWeakSolution_of_ode`,
  `Papers.arxiv_2003_09250.twoPeakon_ode_of_isABWeakSolution`,
  `Papers.arxiv_2003_09250.twoPeakon_isABWeakSolution_iff_ode`: Lemma 2.1
  (Eqs. (4)–(5)).
* `Papers.arxiv_2003_09250.travelingPeakon_isABWeakSolution`,
  `Papers.arxiv_2003_09250.onePeakonWave_isABWeakSolution`,
  `Papers.arxiv_2003_09250.isABWeakSolution_time_shift`: periodic traveling single-peakons and
  time-shift invariance.

## Source correspondence

* `periodic_case.tex` (`arXiv:2003.09250v1`): Section 1 one-peakon
  formula (lines 129–135) and Section 2 Lemma 2.1 (Eqs. (4)–(5), lines 148–162).

## Formalization notes

* Lemma 2.1 omits $q_2(t) - q_1(t) \notin 2\pi\mathbb{Z}$ (both directions) and $C^1$ regularity
  with $p_1(t) \neq 0, p_2(t) \neq 0$ ("only if"); line 130 requires $1 + (1 - a)\sinh^2\pi > 0$.
  See `## Formalization Notes` in `README.md`.
-/

public noncomputable section

namespace Papers.arxiv_2003_09250

open Filter intervalIntegral MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Real Topology

local instance instFactTwoPiPosODE : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩

/-! ### Uniqueness of Periodic Spatial Weak Derivatives -/

/-- Two periodic spatial weak derivatives of the same function on `AddCircle (2 * π)` agree almost
everywhere with respect to normalized Haar measure. -/
theorem HasPeriodicWeakDeriv.ae_eq {u ux₁ ux₂ : AddCircle (2 * Real.pi) → ℝ}
    (h₁ : HasPeriodicWeakDeriv u ux₁) (h₂ : HasPeriodicWeakDeriv u ux₂) :
    ux₁ =ᵐ[AddCircle.haarAddCircle] ux₂ := by
  have hi₁ : Integrable (fun x ↦ (ux₁ x : ℂ)) AddCircle.haarAddCircle :=
    (hasPeriodicWeakDeriv_def u ux₁ ▸ h₁).2.1.ofReal
  have hi₂ : Integrable (fun x ↦ (ux₂ x : ℂ)) AddCircle.haarAddCircle :=
    (hasPeriodicWeakDeriv_def u ux₂ ▸ h₂).2.1.ofReal
  filter_upwards [hi₁.ae_eq_of_forall_fourierCoeff_eq hi₂
    fun n ↦ by rw [h₁.fourierCoeff_eq n, h₂.fourierCoeff_eq n]] with x hx
  exact Complex.ofReal_injective hx

/-! ### Compact-Support Integration by Parts & Smoothness Helpers -/

private abbrev evalC3 (ψ : TauCeti.CircleSobolev 3 ℂ) : C(AddCircle (2 * Real.pi), ℂ) :=
  TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num)
    (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) ψ)

private abbrev evalD3 (ψ : TauCeti.CircleSobolev 3 ℂ) : C(AddCircle (2 * Real.pi), ℂ) :=
  TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num)
    (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
      (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (2 : ℝ) + 1 ≤ 3) ψ))

private abbrev twoPeakonJet (ψ : TauCeti.CircleSobolev 3 ℂ) (q₁ q₂ dp₁ dq₁ dp₂ dq₂ : ℝ) : ℂ :=
  (dp₁ : ℂ) * evalC3 ψ (q₁ : AddCircle (2 * Real.pi)) +
    (dq₁ : ℂ) * evalD3 ψ (q₁ : AddCircle (2 * Real.pi)) +
    (dp₂ : ℂ) * evalC3 ψ (q₂ : AddCircle (2 * Real.pi)) +
    (dq₂ : ℂ) * evalD3 ψ (q₂ : AddCircle (2 * Real.pi))

private abbrev twoPeakonABRHS (a b : ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ)
    (ψ : TauCeti.CircleSobolev 3 ℂ) (t : ℝ) : ℂ :=
  twoPeakonJet ψ (q₁ t) (q₂ t) (twoPeakonP1RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t))
    (p₁ t * twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t))
    (twoPeakonP2RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t))
    (p₂ t * twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t))

private lemma deriv_eq_zero_of_notMem_tsupport {η : ℝ → ℝ} {t : ℝ} (h : t ∉ tsupport η) :
    deriv η t = 0 := by simpa using (notMem_tsupport_iff_eventuallyEq.mp h).deriv_eq

private lemma continuous_mul_compactSupport {I : Set ℝ} (hI : IsOpen I) {F : ℝ → ℂ} {ζ : ℝ → ℝ}
    (hF : ContinuousOn F I) (hζc : Continuous ζ) (hζI : tsupport ζ ⊆ I) :
    Continuous (fun t : ℝ ↦ F t * (ζ t : ℂ)) :=
  continuous_iff_continuousAt.mpr fun t ↦ by
    by_cases ht : t ∈ I
    · exact (hF.continuousAt (hI.mem_nhds ht)).mul
        (Complex.continuous_ofReal.continuousAt.comp hζc.continuousAt)
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℂ)) t).congr ?_
      filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds fun hm ↦ ht (hζI hm)] with s hs
      simp [image_eq_zero_of_notMem_tsupport hs]

private lemma continuousAt_peakonDerivKernel {x : ℝ} (hx : ∀ k : ℤ, x ≠ 2 * Real.pi * k) :
    ContinuousAt peakonDerivKernel x := by
  set k : ℤ := ⌊x / (2 * Real.pi)⌋
  have hlo : 2 * Real.pi * k < x := lt_of_le_of_ne (by
    have hm := mul_le_mul_of_nonneg_left (Int.floor_le (x / (2 * Real.pi))) two_pi_pos.le
    rwa [mul_div_cancel₀ _ two_pi_pos.ne'] at hm) (hx k).symm
  have hhi : x < 2 * Real.pi * (k + 1) := by
    have hm := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x / (2 * Real.pi))) two_pi_pos
    rwa [mul_div_cancel₀ _ two_pi_pos.ne'] at hm
  refine (by fun_prop : ContinuousAt (fun y ↦ Real.sinh (y - 2 * Real.pi * k - Real.pi)) x).congr
    ?_
  filter_upwards [Ioo_mem_nhds hlo hhi] with y hy
  rw [peakonDerivKernel_def, ← periodicWrap_add_two_pi_mul_int y (-k),
    periodicWrap_eq_self (by push_cast; linarith [hy.1]) (by push_cast; linarith [hy.2])]
  push_cast; ring_nf

private lemma integral_eq_zero_of_hasDerivAt_compactSupport {F f : ℝ → ℂ}
    (hf_cont : Continuous f) (hF_cpt : HasCompactSupport F)
    (hd : ∀ t : ℝ, HasDerivAt F (f t) t) : (∫ t : ℝ, f t) = 0 := by
  obtain ⟨R, hR⟩ := hF_cpt.isBounded.subset_closedBall (0 : ℝ); let M : ℝ := max R 0 + 1
  have hsub : tsupport F ⊆ Set.Ioo (-M) M := fun t ht ↦
    have hb := abs_le.mp (by simpa [Real.dist_eq] using hR ht)
    ⟨by dsimp [M]; linarith [le_max_left R 0], by dsimp [M]; linarith [le_max_left R 0]⟩
  have hf_zero : ∀ t, t ∉ Set.Ioo (-M) M → f t = 0 := fun t ht ↦
    (hd t).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq (Filter.eventually_of_mem
      ((isClosed_tsupport F).isOpen_compl.mem_nhds fun hm ↦ ht (hsub hm))
      fun _ hs ↦ image_eq_zero_of_notMem_tsupport hs))
  rw [show (∫ t : ℝ, f t) = ∫ t in (-M)..M, f t by
      rw [intervalIntegral.integral_of_le (by dsimp [M]; linarith [le_max_right R 0]),
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (.of_forall fun t ↦ ?_)
      by_cases hm : t ∈ Set.Ioc (-M) M
      · simp [hm]
      · simp [hm, hf_zero t fun h ↦ hm ⟨h.1, h.2.le⟩],
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      (hf_cont.intervalIntegrable (-M) M),
    image_eq_zero_of_notMem_tsupport fun hm ↦ (hsub hm).2.false,
    image_eq_zero_of_notMem_tsupport fun hm ↦ (hsub hm).1.false, sub_self]

private lemma weak_time_integral_of_hasDerivAt {I : Set ℝ} (hI : IsOpen I)
    {A B g : ℝ → ℂ} {η : ℝ → ℝ}
    (hηs : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηI : tsupport η ⊆ I)
    (hA_eq : ∀ t ∈ I, A t = g t) (hB_cont : ContinuousOn B I)
    (hg_deriv : ∀ t ∈ I, HasDerivAt g (-B t) t) :
    Integrable (fun t : ℝ ↦ -A t * ((deriv η t : ℝ) : ℂ)) volume ∧
      Integrable (fun t : ℝ ↦ B t * (η t : ℂ)) volume ∧
      (∫ t : ℝ, (-A t * ((deriv η t : ℝ) : ℂ) + B t * (η t : ℂ))) = 0 := by
  have hA_cont : ContinuousOn A I := fun t ht ↦ ((hg_deriv t ht).continuousAt.congr
    (Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ (hA_eq s hs).symm)).continuousWithinAt
  have hf₁ := continuous_mul_compactSupport hI hA_cont.neg (hηs.continuous_deriv (by simp))
    ((tsupport_deriv_subset (f := η)).trans hηI)
  have hf₂ := continuous_mul_compactSupport hI hB_cont hηs.continuous hηI
  refine ⟨hf₁.integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hηc.deriv.comp_left Complex.ofReal_zero)),
    hf₂.integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hηc.comp_left Complex.ofReal_zero)),
    integral_eq_zero_of_hasDerivAt_compactSupport (F := fun t : ℝ ↦ -A t * (η t : ℂ))
      (hf₁.add hf₂) (HasCompactSupport.mul_left (hηc.comp_left Complex.ofReal_zero)) fun t ↦ ?_⟩
  by_cases ht : t ∈ I
  · have hdη := ((hηs.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt.ofReal_comp
    exact ((((hg_deriv t ht).neg.congr_deriv (neg_neg _)).fun_mul hdη).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ by simp [hA_eq s hs])).congr_deriv
      (by rw [Pi.neg_apply, hA_eq t ht]; ring)
  · have hnot : t ∉ tsupport η := fun hm ↦ ht (hηI hm)
    refine ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq (Filter.eventually_of_mem
      ((isClosed_tsupport η).isOpen_compl.mem_nhds hnot)
      fun s hs ↦ by simp [image_eq_zero_of_notMem_tsupport hs])).congr_deriv ?_
    simp [deriv_eq_zero_of_notMem_tsupport hnot, image_eq_zero_of_notMem_tsupport hnot]

private lemma circlePairing_twoPeakon_eq (q₁ q₂ p₁ p₂ : ℝ → ℝ) (t : ℝ)
    (hu : MemLp (circleTwoPeakonProfile q₁ q₂ p₁ p₂ t) 3 AddCircle.haarAddCircle)
    (ψ : TauCeti.CircleSobolev 3 ℂ) :
    circlePairing (circleL1ToSobolev (hu.integrable (by norm_num)))
        (circleHelmholtzOp 1 3 (by norm_num) ψ) =
      ((Real.sinh Real.pi / Real.pi : ℝ) : ℂ) *
        ((p₁ t : ℂ) * evalC3 ψ (q₁ t : AddCircle (2 * Real.pi)) +
          (p₂ t : ℂ) * evalC3 ψ (q₂ t : AddCircle (2 * Real.pi))) := by
  have hi1 := (memLp_three_circlePeakonProfile (p₁ t) (q₁ t)).integrable (by norm_num)
  have hi2 := (memLp_three_circlePeakonProfile (p₂ t) (q₂ t)).integrable (by norm_num)
  have hcongr : circleL1ToSobolev (hu.integrable (by norm_num)) =
      circleL1ToSobolev hi1 + circleL1ToSobolev hi2 := by
    rw [← circleL1ToSobolev_add hi1 hi2]
    exact circleL1ToSobolev_congr_ae _ _ (.of_forall fun x ↦
      circleTwoPeakonProfile_def q₁ q₂ p₁ p₂ t x)
  rw [hcongr, map_add, add_apply, circlePairing_circlePeakonProfile_sub_deriv_two,
    circlePairing_circlePeakonProfile_sub_deriv_two]; push_cast; ring

private lemma circlePairing_abSpatialOp_twoPeakon_eq (a b : ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ) (t : ℝ)
    (hu : MemLp (circleTwoPeakonProfile q₁ q₂ p₁ p₂ t) 3 AddCircle.haarAddCircle)
    (hux : MemLp (circleTwoPeakonProfileDeriv q₁ q₂ p₁ p₂ t) 3 AddCircle.haarAddCircle)
    (hne : ∀ k : ℤ, q₂ t - q₁ t ≠ 2 * Real.pi * k) (ψ : TauCeti.CircleSobolev 3 ℂ) :
    circlePairing (abSpatialOp a b hu hux) (circleHelmholtzOp 1 3 (by norm_num) ψ) =
      ((Real.sinh Real.pi / Real.pi : ℝ) : ℂ) * (-twoPeakonABRHS a b q₁ q₂ p₁ p₂ ψ t) := by
  rw [abSpatialOp_congr_ae a b hu (memLp_three_circleTwoPeakonProfile
        (fun _ ↦ q₁ t) (fun _ ↦ q₂ t) (fun _ ↦ p₁ t) (fun _ ↦ p₂ t) 0) hux
      (memLp_three_circleTwoPeakonProfileDeriv
        (fun _ ↦ q₁ t) (fun _ ↦ q₂ t) (fun _ ↦ p₁ t) (fun _ ↦ p₂ t) 0)
      (.of_forall fun _ ↦ by rw [circleTwoPeakonProfile_def, circleTwoPeakonProfile_def])
      (.of_forall fun _ ↦ by rw [circleTwoPeakonProfileDeriv_def, circleTwoPeakonProfileDeriv_def]),
    circlePairing_abSpatialOp_twoPeakon_sub_deriv_two a b (q₁ t) (q₂ t) (p₁ t) (p₂ t) hne ψ]
  dsimp only [twoPeakonABRHS, twoPeakonJet, evalC3, evalD3]; push_cast; ring

private lemma hasDerivAt_ψc_coe (ψ : TauCeti.CircleSobolev 3 ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ evalC3 ψ (y : AddCircle (2 * Real.pi)))
      (evalD3 ψ (x : AddCircle (2 * Real.pi))) x := by
  dsimp only [evalC3, evalD3]
  rw [TauCeti.CircleSobolev.toContinuousMap_inclusion (2 * Real.pi) (by norm_num)
      (by norm_num : (1 : ℝ) ≤ 3) ψ,
    TauCeti.CircleSobolev.toContinuousMap_inclusion (2 * Real.pi) (by norm_num)
      (by norm_num : (1 : ℝ) ≤ 2) _]
  exact TauCeti.CircleSobolev.hasDerivAt_toContinuousMap (2 * Real.pi)
    (by norm_num : (1 / 2 : ℝ) < 2) (by norm_num : (2 : ℝ) + 1 ≤ 3) ψ x

private lemma hasDerivAt_twoPeakon_pairing (ψ : TauCeti.CircleSobolev 3 ℂ)
    {q₁ q₂ p₁ p₂ : ℝ → ℝ} {t q₁' q₂' p₁' p₂' : ℝ}
    (hq₁ : HasDerivAt q₁ q₁' t) (hq₂ : HasDerivAt q₂ q₂' t)
    (hp₁ : HasDerivAt p₁ p₁' t) (hp₂ : HasDerivAt p₂ p₂' t) :
    HasDerivAt
      (fun s : ℝ ↦ ((Real.sinh Real.pi / Real.pi : ℝ) : ℂ) *
        ((p₁ s : ℂ) * evalC3 ψ (q₁ s : AddCircle (2 * Real.pi)) +
          (p₂ s : ℂ) * evalC3 ψ (q₂ s : AddCircle (2 * Real.pi))))
      (((Real.sinh Real.pi / Real.pi : ℝ) : ℂ) *
        twoPeakonJet ψ (q₁ t) (q₂ t) p₁' (p₁ t * q₁') p₂' (p₂ t * q₂')) t := by
  refine (((hp₁.ofReal_comp.fun_mul ((hasDerivAt_ψc_coe ψ (q₁ t)).scomp t hq₁)).fun_add
    (hp₂.ofReal_comp.fun_mul ((hasDerivAt_ψc_coe ψ (q₂ t)).scomp t hq₂))).const_mul _).congr_deriv
    ?_
  dsimp only [twoPeakonJet]; simp only [Function.comp_def, Complex.real_smul]; push_cast; ring

private lemma continuousWithinAt_twoPeakonJet {I : Set ℝ} {t : ℝ}
    (ψ : TauCeti.CircleSobolev 3 ℂ) {q₁ q₂ dp₁ dq₁ dp₂ dq₂ : ℝ → ℝ}
    (hq₁ : ContinuousWithinAt q₁ I t) (hq₂ : ContinuousWithinAt q₂ I t)
    (hdp₁ : ContinuousWithinAt dp₁ I t) (hdq₁ : ContinuousWithinAt dq₁ I t)
    (hdp₂ : ContinuousWithinAt dp₂ I t) (hdq₂ : ContinuousWithinAt dq₂ I t) :
    ContinuousWithinAt (fun s ↦ twoPeakonJet ψ (q₁ s) (q₂ s) (dp₁ s) (dq₁ s) (dp₂ s) (dq₂ s))
      I t := by
  have hcC : Continuous (fun s : ℝ ↦ evalC3 ψ (s : AddCircle (2 * Real.pi))) :=
    (evalC3 ψ).continuous.comp continuous_quotient_mk'
  have hcD : Continuous (fun s : ℝ ↦ evalD3 ψ (s : AddCircle (2 * Real.pi))) :=
    (evalD3 ψ).continuous.comp continuous_quotient_mk'
  exact (((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hdp₁).mul
      (hcC.continuousAt.comp_continuousWithinAt hq₁)).add
    ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hdq₁).mul
      (hcD.continuousAt.comp_continuousWithinAt hq₁))).add
    ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hdp₂).mul
      (hcC.continuousAt.comp_continuousWithinAt hq₂)) |>.add
    ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hdq₂).mul
      (hcD.continuousAt.comp_continuousWithinAt hq₂))

private lemma continuousOn_twoPeakon_abPairing {a b : ℝ} {I : Set ℝ}
    {q₁ q₂ p₁ p₂ : ℝ → ℝ} {B : ℝ → ℂ} (ψ : TauCeti.CircleSobolev 3 ℂ)
    (hcq₁ : ∀ t ∈ I, ContinuousAt q₁ t) (hcq₂ : ∀ t ∈ I, ContinuousAt q₂ t)
    (hcp₁ : ∀ t ∈ I, ContinuousAt p₁ t) (hcp₂ : ∀ t ∈ I, ContinuousAt p₂ t)
    (hne : ∀ t ∈ I, ∀ k : ℤ, q₂ t - q₁ t ≠ 2 * Real.pi * k)
    (hB_eq : ∀ t ∈ I,
      B t = ((Real.sinh Real.pi / Real.pi : ℝ) : ℂ) * (-twoPeakonABRHS a b q₁ q₂ p₁ p₂ ψ t)) :
    ContinuousOn B I := fun t ht ↦ by
  have hpk12 := continuous_peakonKernel.continuousAt.comp (f := fun s ↦ q₁ s - q₂ s)
    ((hcq₁ t ht).sub (hcq₂ t ht))
  have hpk21 := continuous_peakonKernel.continuousAt.comp (f := fun s ↦ q₂ s - q₁ s)
    ((hcq₂ t ht).sub (hcq₁ t ht))
  have hpdk12 := (continuousAt_peakonDerivKernel fun k hk ↦ hne t ht (-k)
    (by push_cast; linarith)).comp (f := fun s ↦ q₁ s - q₂ s) ((hcq₁ t ht).sub (hcq₂ t ht))
  have hpdk21 := (continuousAt_peakonDerivKernel (hne t ht)).comp (f := fun s ↦ q₂ s - q₁ s)
    ((hcq₂ t ht).sub (hcq₁ t ht))
  have hq1 := hcq₁ t ht; have hq2 := hcq₂ t ht; have hp1 := hcp₁ t ht; have hp2 := hcp₂ t ht
  simp only [twoPeakonABRHS] at hB_eq
  refine (continuousWithinAt_const.mul (continuousWithinAt_twoPeakonJet ψ
    hq1.continuousWithinAt hq2.continuousWithinAt
    (by simp_rw [twoPeakonP1RHS_def]; fun_prop) (by simp_rw [twoPeakonQ1RHS_def]; fun_prop)
    (by simp_rw [twoPeakonP2RHS_def]; fun_prop)
    (by simp_rw [twoPeakonQ2RHS_def]; fun_prop)).neg).congr
    (fun s hs ↦ hB_eq s hs) (hB_eq t ht)

/-! ### Lemma 2.1 ("If" Direction) & Traveling Single-Peakon Solutions -/

/-- Lemma 2.1 ("if" direction): if `(q₁, q₂, p₁, p₂)` solves the `4 × 4` periodic two-peakon ODE
system on an open time set `I` without collisions modulo `2πℤ` (`q₂ t - q₁ t ∉ 2πℤ`), then
`circleTwoPeakonProfile q₁ q₂ p₁ p₂` is a distributional weak solution of the periodic `ab`-equation
on `I`. -/
theorem twoPeakon_isABWeakSolution_of_ode {a b : ℝ} {I : Set ℝ} (hI : IsOpen I)
    {q₁ q₂ p₁ p₂ : ℝ → ℝ} (hode : IsTwoPeakonODESol a b I q₁ q₂ p₁ p₂)
    (hne : ∀ t ∈ I, ∀ k : ℤ, q₂ t - q₁ t ≠ 2 * Real.pi * k) :
    IsABWeakSolution a b I (circleTwoPeakonProfile q₁ q₂ p₁ p₂) := by
  classical
  rw [isABWeakSolution_iff]
  let hu := fun t (_ : t ∈ I) ↦ memLp_three_circleTwoPeakonProfile q₁ q₂ p₁ p₂ t
  let hux := fun t (_ : t ∈ I) ↦ memLp_three_circleTwoPeakonProfileDeriv q₁ q₂ p₁ p₂ t
  refine ⟨circleTwoPeakonProfileDeriv q₁ q₂ p₁ p₂,
    fun t _ ↦ hasPeriodicWeakDeriv_circleTwoPeakonProfile q₁ q₂ p₁ p₂ t,
    hu, hux, fun φ η hηs hηc hηI ↦ ?_⟩
  set ψ := circleHelmholtzInv 1 3 (by norm_num) φ
  have hφ := circleHelmholtzOp_circleHelmholtzInv 1 3 (by norm_num) φ
  let A : ℝ → ℂ := fun t ↦ @dite ℂ (t ∈ I) (Classical.propDecidable _)
    (fun ht ↦ circlePairing (circleL1ToSobolev ((hu t ht).integrable (by norm_num))) φ) (fun _ ↦ 0)
  let B : ℝ → ℂ := fun t ↦ @dite ℂ (t ∈ I) (Classical.propDecidable _)
    (fun ht ↦ circlePairing (abSpatialOp a b (hu t ht) (hux t ht)) φ) (fun _ ↦ 0)
  have hA_eq : ∀ t ∈ I, A t = ((Real.sinh Real.pi / Real.pi : ℝ) : ℂ) *
      ((p₁ t : ℂ) * evalC3 ψ (q₁ t : AddCircle (2 * Real.pi)) +
        (p₂ t : ℂ) * evalC3 ψ (q₂ t : AddCircle (2 * Real.pi))) := fun t ht ↦ by
    dsimp only [A]; rw [dite_eq_left_of_eq_true (eq_true ht), ← hφ]
    exact circlePairing_twoPeakon_eq q₁ q₂ p₁ p₂ t (hu t ht) ψ
  have hB_eq : ∀ t ∈ I,
      B t = ((Real.sinh Real.pi / Real.pi : ℝ) : ℂ) * (-twoPeakonABRHS a b q₁ q₂ p₁ p₂ ψ t) :=
    fun t ht ↦ by
      dsimp only [B]; rw [dite_eq_left_of_eq_true (eq_true ht), ← hφ]
      exact circlePairing_abSpatialOp_twoPeakon_eq a b q₁ q₂ p₁ p₂ t (hu t ht) (hux t ht)
        (hne t ht) ψ
  have hB_cont := continuousOn_twoPeakon_abPairing ψ
    (fun t ht ↦ (isTwoPeakonODESol_iff.mp hode t ht).1.continuousAt)
    (fun t ht ↦ (isTwoPeakonODESol_iff.mp hode t ht).2.1.continuousAt)
    (fun t ht ↦ (isTwoPeakonODESol_iff.mp hode t ht).2.2.1.continuousAt)
    (fun t ht ↦ (isTwoPeakonODESol_iff.mp hode t ht).2.2.2.continuousAt) hne hB_eq
  refine weak_time_integral_of_hasDerivAt hI hηs hηc hηI hA_eq hB_cont fun t ht ↦ ?_
  obtain ⟨hdq₁, hdq₂, hdp₁, hdp₂⟩ := isTwoPeakonODESol_iff.mp hode t ht
  refine (hasDerivAt_twoPeakon_pairing ψ hdq₁ hdq₂ hdp₁ hdp₂).congr_deriv ?_
  change _ = -B t; rw [hB_eq t ht]; ring

/-- Every periodic traveling single-peakon `travelingPeakon a p_star q_star` is a global
distributional weak solution of the periodic `ab`-equation on `ℝ`. -/
theorem travelingPeakon_isABWeakSolution (a b p_star q_star : ℝ) :
    IsABWeakSolution a b Set.univ (travelingPeakon a p_star q_star) := by
  classical
  rw [isABWeakSolution_iff]
  let q : ℝ → ℝ := fun t ↦ q_star + p_star ^ 2 * (1 + (1 - a) * Real.sinh Real.pi ^ 2) * t
  have hu_eq : ∀ t, travelingPeakon a p_star q_star t = circlePeakonProfile p_star (q t) :=
    fun t ↦ funext fun x ↦ travelingPeakon_def a p_star q_star t x
  let hu := fun t (_ : t ∈ (Set.univ : Set ℝ)) ↦
    hu_eq t ▸ memLp_three_circlePeakonProfile p_star (q t)
  let hux := fun t (_ : t ∈ (Set.univ : Set ℝ)) ↦ memLp_three_circlePeakonProfileDeriv p_star (q t)
  refine ⟨fun t ↦ circlePeakonProfileDeriv p_star (q t),
    fun t _ ↦ hu_eq t ▸ hasPeriodicWeakDeriv_circlePeakonProfile p_star (q t),
    hu, hux, fun φ η hηs hηc hηI ↦ ?_⟩
  set ψ := circleHelmholtzInv 1 3 (by norm_num) φ
  have hφ := circleHelmholtzOp_circleHelmholtzInv 1 3 (by norm_num) φ
  let A : ℝ → ℂ := fun t ↦ @dite ℂ (t ∈ (Set.univ : Set ℝ)) (Classical.propDecidable _)
    (fun ht ↦ circlePairing (circleL1ToSobolev ((hu t ht).integrable (by norm_num))) φ) (fun _ ↦ 0)
  let B : ℝ → ℂ := fun t ↦ @dite ℂ (t ∈ (Set.univ : Set ℝ)) (Classical.propDecidable _)
    (fun ht ↦ circlePairing (abSpatialOp a b (hu t ht) (hux t ht)) φ) (fun _ ↦ 0)
  have hA_eq : ∀ t ∈ (Set.univ : Set ℝ), A t =
      ((p_star * Real.sinh Real.pi / Real.pi : ℝ) : ℂ) *
        evalC3 ψ (q t : AddCircle (2 * Real.pi)) := fun t ht ↦ by
    dsimp only [A]; rw [dite_eq_left_of_eq_true (eq_true ht), ← hφ, circleL1ToSobolev_congr_ae _
      ((memLp_three_circlePeakonProfile p_star (q t)).integrable (by norm_num))
      (.of_forall fun x ↦ congrFun (hu_eq t) x),
      circlePairing_circlePeakonProfile_sub_deriv_two]
  have hB_eq : ∀ t ∈ (Set.univ : Set ℝ), B t =
      ((Real.sinh Real.pi / Real.pi : ℝ) : ℂ) *
        (-((p_star ^ 3 * (1 + (1 - a) * Real.sinh Real.pi ^ 2) : ℝ) : ℂ) *
          evalD3 ψ (q t : AddCircle (2 * Real.pi))) := fun t ht ↦ by
    dsimp only [B]; rw [dite_eq_left_of_eq_true (eq_true ht), ← hφ, abSpatialOp_congr_ae a b
      (hu t ht) (memLp_three_circlePeakonProfile p_star (q t)) (hux t ht)
      (memLp_three_circlePeakonProfileDeriv p_star (q t))
      (.of_forall fun x ↦ congrFun (hu_eq t) x) (.of_forall fun _ ↦ rfl),
      circlePairing_abSpatialOp_peakon_sub_deriv_two]
  have hB_cont : ContinuousOn B Set.univ := by
    rw [show B = _ from funext fun t ↦ hB_eq t (Set.mem_univ t)]
    exact (continuous_const.mul (continuous_const.mul
      (((evalD3 ψ).continuous.comp continuous_quotient_mk').comp (by dsimp [q]; fun_prop))
      )).continuousOn
  refine weak_time_integral_of_hasDerivAt isOpen_univ hηs hηc hηI hA_eq hB_cont fun t ht ↦ ?_
  have hdq : HasDerivAt q (p_star ^ 2 * (1 + (1 - a) * Real.sinh Real.pi ^ 2)) t := by
    dsimp [q]; exact (((hasDerivAt_id' t).const_mul _).const_add q_star).congr_deriv (by ring)
  refine (((hasDerivAt_ψc_coe ψ (q t)).scomp t hdq).const_mul _).congr_deriv ?_
  change _ = -B t; rw [hB_eq t ht, Complex.real_smul]; push_cast; ring

/-- Normalized periodic one-peakon traveling wave (`periodic_case.tex` line 130): when `0 ≤ c`,
`sgn ^ 2 = 1`, and `0 < 1 + (1 - a) * sinh² π`, `onePeakonWave a c sgn` is a global weak solution
of the periodic `ab`-equation on `ℝ`. -/
theorem onePeakonWave_isABWeakSolution {a b c sgn : ℝ} (hc : 0 ≤ c) (hsgn : sgn ^ 2 = 1)
    (hdenom : 0 < 1 + (1 - a) * Real.sinh Real.pi ^ 2) :
    IsABWeakSolution a b Set.univ (onePeakonWave a c sgn) := by
  let p_star := sgn * Real.sqrt c * (1 + (1 - a) * Real.sinh Real.pi ^ 2) ^ (-(1 / 2 : ℝ))
  exact (show onePeakonWave a c sgn = travelingPeakon a p_star 0 from by
    ext t x; rw [onePeakonWave_def, travelingPeakon_def, zero_add,
      onePeakonWave_speed_eq hc hsgn hdenom]) ▸ travelingPeakon_isABWeakSolution a b p_star 0

/-- Time-translation invariance of `IsABWeakSolution`. -/
theorem isABWeakSolution_time_shift {a b : ℝ} {I : Set ℝ} (t₀ : ℝ)
    {u : ℝ → AddCircle (2 * Real.pi) → ℝ} (hu : IsABWeakSolution a b I u) :
    IsABWeakSolution a b {t : ℝ | t - t₀ ∈ I} (fun t x ↦ u (t - t₀) x) := by
  classical
  rw [isABWeakSolution_iff] at hu ⊢; obtain ⟨ux, hw, hum, huxm, hpair⟩ := hu
  refine ⟨fun t x ↦ ux (t - t₀) x, fun t ht ↦ hw (t - t₀) ht,
    fun t ht ↦ hum (t - t₀) ht, fun t ht ↦ huxm (t - t₀) ht, fun φ η hηs hηc hηI ↦ ?_⟩
  let ηs : ℝ → ℝ := fun s ↦ η (s + t₀)
  obtain ⟨hi1, hi2, hint⟩ := hpair φ ηs (hηs.comp (contDiff_id.add contDiff_const))
    (hηc.comp_homeomorph (Homeomorph.addRight t₀)) fun s hs ↦ by
      simpa [ηs] using hηI (tsupport_comp_subset_preimage η (continuous_id.add continuous_const) hs)
  have hdηs : ∀ t : ℝ, deriv η t = deriv ηs (t - t₀) := fun t ↦ by
    have hd1 : HasDerivAt η (deriv η t) ((t - t₀) + t₀) := by
      rw [sub_add_cancel]; exact (hηs.differentiable (by simp)).differentiableAt.hasDerivAt
    exact ((hd1.comp (t - t₀) ((hasDerivAt_id' (t - t₀)).add_const t₀)).congr_deriv
      (mul_one _)).deriv.symm
  let τ : ℝ ≃ᵐ ℝ := MeasurableEquiv.subRight t₀
  have hmp : MeasurePreserving τ volume volume := measurePreserving_sub_right volume t₀
  let f₁ : ℝ → ℂ := fun s ↦ -(if hs : s ∈ I then
    circlePairing (circleL1ToSobolev ((hum s hs).integrable (by norm_num))) φ else 0) *
    ((deriv ηs s : ℝ) : ℂ)
  let f₂ : ℝ → ℂ := fun s ↦ (if hs : s ∈ I then
    circlePairing (abSpatialOp a b (hum s hs) (huxm s hs)) φ else 0) * (ηs s : ℂ)
  have hf1_eq : (fun t : ℝ ↦ -(if ht : t ∈ {t : ℝ | t - t₀ ∈ I} then
      circlePairing (circleL1ToSobolev ((hum (t - t₀) ht).integrable (by norm_num))) φ else 0) *
      ((deriv η t : ℝ) : ℂ)) = f₁ ∘ τ := by ext t; dsimp [f₁, τ]; rw [hdηs t]; rfl
  have hf2_eq : (fun t : ℝ ↦ (if ht : t ∈ {t : ℝ | t - t₀ ∈ I} then
      circlePairing (abSpatialOp a b (hum (t - t₀) ht) (huxm (t - t₀) ht)) φ else 0) *
      (η t : ℂ)) = f₂ ∘ τ := by
    ext t; change _ = (if hs : t - t₀ ∈ I then _ else 0) * (η (t - t₀ + t₀) : ℂ)
    rw [sub_add_cancel]; rfl
  rw [hf1_eq, hf2_eq]
  refine ⟨(hmp.integrable_comp_emb τ.measurableEmbedding).mpr hi1,
    (hmp.integrable_comp_emb τ.measurableEmbedding).mpr hi2,
    (MeasureTheory.integral_congr_ae (.of_forall fun t ↦
      congrArg₂ (· + ·) (congrFun hf1_eq t) (congrFun hf2_eq t))).trans
      ((hmp.integral_comp τ.measurableEmbedding (fun s ↦ f₁ s + f₂ s)).trans hint)⟩

/-! ### Smooth Temporal Localization & Fourier Jet Polynomials (Lemma 2.1 "Only If") -/

private lemma eq_zero_of_continuousOn_integral_bump_pos {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → ℝ} (hf : ContinuousOn f I)
    (hint : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
      (∫ t : ℝ, f t * η t) = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hpos : 0 < f t₀) : False := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hI.mem_nhds ht₀)
    ((hf.continuousAt (hI.mem_nhds ht₀)).tendsto (Ioi_mem_nhds hpos)))
  have hsub : Metric.closedBall t₀ (r / 2) ⊆ I ∩ {t : ℝ | 0 < f t} :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  let β : ContDiffBump t₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hβI : tsupport β ⊆ I := β.tsupport_eq.trans_subset fun t ht ↦ (hsub ht).1
  let g : ℝ → ℝ := fun t ↦ f t * β t
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ by
    by_cases ht : t ∈ I
    · exact (hf.continuousAt (hI.mem_nhds ht)).mul β.continuous.continuousAt
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) t).congr ?_
      filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds fun hm ↦ ht (hβI hm)] with s hs
      dsimp only [g]; simp [image_eq_zero_of_notMem_tsupport hs]
  have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun t ↦ by
      by_cases ht : t ∈ Metric.closedBall t₀ (r / 2)
      · exact mul_nonneg (hsub ht).2.le β.nonneg
      · dsimp only [g]; simp [image_eq_zero_of_notMem_tsupport (by rwa [β.tsupport_eq])])
    (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.mul_left β.hasCompactSupport))).mp
    (hint β β.contDiff β.hasCompactSupport hβI)
  have hgt0 : g t₀ = 0 := congrFun ((hg_cont.ae_eq_iff_eq volume continuous_zero).mp hae) t₀
  dsimp only [g] at hgt0
  rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le), mul_one] at hgt0; linarith

private lemma eq_zero_of_continuousOn_complex_integral_bump {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → ℂ} (hH : ContinuousOn H I)
    (hint : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
      (∫ t : ℝ, H t * (η t : ℂ)) = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) : H t₀ = 0 := by
  have hreal_zero : ∀ f : ℝ → ℝ, ContinuousOn f I →
      (∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
        (∫ t : ℝ, f t * η t) = 0) → f t₀ = 0 := fun f hf hf_int ↦ by
    rcases lt_trichotomy (f t₀) 0 with hlt | heq | hgt
    · exact (eq_zero_of_continuousOn_integral_bump_pos hI hf.neg (fun η h1 h2 h3 ↦ by
        rw [show (fun t : ℝ ↦ (-f) t * η t) = fun t ↦ -(f t * η t) from by ext; simp,
          MeasureTheory.integral_neg, hf_int η h1 h2 h3, neg_zero]) ht₀
        (neg_pos.mpr hlt)).elim
    · exact heq
    · exact (eq_zero_of_continuousOn_integral_bump_pos hI hf hf_int ht₀ hgt).elim
  have hint_prod : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
      Integrable (fun t : ℝ ↦ H t * (η t : ℂ)) volume := fun η hηs hηc hηI ↦
    (continuous_mul_compactSupport hI hH hηs.continuous hηI).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hηc.comp_left Complex.ofReal_zero))
  refine Complex.ext
    (hreal_zero (fun t ↦ (H t).re) (Complex.continuous_re.comp_continuousOn hH) fun η h1 h2 h3 ↦ by
      have hc := congrArg Complex.re (hint η h1 h2 h3)
      rw [Complex.zero_re, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (hint_prod η h1 h2 h3)] at hc
      exact (MeasureTheory.integral_congr_ae (.of_forall fun _ ↦ by simp)).trans hc)
    (hreal_zero (fun t ↦ (H t).im) (Complex.continuous_im.comp_continuousOn hH) fun η h1 h2 h3 ↦ by
      have hc := congrArg Complex.im (hint η h1 h2 h3)
      rw [Complex.zero_im, ← Complex.imCLM_apply,
        ← Complex.imCLM.integral_comp_comm (hint_prod η h1 h2 h3)] at hc
      exact (MeasureTheory.integral_congr_ae (.of_forall fun _ ↦ by simp)).trans hc)

private lemma fourier_one_coe_ne_of_ne_two_pi_mul_int {q₁ q₂ : ℝ}
    (hne : ∀ k : ℤ, q₂ - q₁ ≠ 2 * Real.pi * k) :
    (fourier 1 (q₁ : AddCircle (2 * Real.pi)) : ℂ) ≠
      (fourier 1 (q₂ : AddCircle (2 * Real.pi)) : ℂ) := fun heq ↦ by
  rw [fourier_coe_apply, fourier_coe_apply] at heq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha : ∀ q : ℝ,
      (2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * (q : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) =
        Complex.I * (q : ℂ) := fun _ ↦ by push_cast; field_simp [hpi]
  rw [ha q₁, ha q₂] at heq; obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hreal : q₁ = q₂ + 2 * Real.pi * k := Complex.ofReal_injective
    (mul_left_cancel₀ Complex.I_ne_zero (by push_cast; linear_combination hk))
  exact hne (-k) (by push_cast; linarith)

private lemma eval_single_three (k : ℤ) (c : ℂ) (x : AddCircle (2 * Real.pi)) :
    evalC3 (TauCeti.CircleSobolev.single k c) x = (fourier k x : ℂ) * c ∧
      evalD3 (TauCeti.CircleSobolev.single k c) x =
        Complex.I * (k : ℂ) * (fourier k x : ℂ) * c := by
  dsimp only [evalC3, evalD3]
  refine ⟨by rw [TauCeti.CircleSobolev.inclusion_single,
      TauCeti.CircleSobolev.toContinuousMap_single]; simp [smul_eq_mul], ?_⟩
  rw [TauCeti.CircleSobolev.derivative_single, TauCeti.CircleSobolev.inclusion_single,
    TauCeti.CircleSobolev.toContinuousMap_single]
  change (fourier k x : ℂ) • ((2 * Real.pi * Complex.I * k / ((2 * Real.pi : ℝ) : ℂ)) • c) = _
  simp only [smul_eq_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]

private def jetDerivSobolev (x₁ x₂ : AddCircle (2 * Real.pi)) : TauCeti.CircleSobolev 3 ℂ :=
  let a₀ : ℂ := fourier 1 x₁; let b₀ : ℂ := fourier 1 x₂
  TauCeti.CircleSobolev.single 3 1 - TauCeti.CircleSobolev.single 2 (a₀ + 2 * b₀) +
    TauCeti.CircleSobolev.single 1 (b₀ * (2 * a₀ + b₀)) -
    TauCeti.CircleSobolev.single 0 (a₀ * b₀ ^ 2)

private def jetValSobolev (x₂ : AddCircle (2 * Real.pi)) : TauCeti.CircleSobolev 3 ℂ :=
  let b₀ : ℂ := fourier 1 x₂
  TauCeti.CircleSobolev.single 2 1 - TauCeti.CircleSobolev.single 1 (2 * b₀) +
    TauCeti.CircleSobolev.single 0 (b₀ ^ 2)

private lemma eval_jetDerivSobolev (x₁ x₂ x : AddCircle (2 * Real.pi)) :
    evalC3 (jetDerivSobolev x₁ x₂) x = ((fourier 1 x : ℂ) - (fourier 1 x₁ : ℂ)) *
        ((fourier 1 x : ℂ) - (fourier 1 x₂ : ℂ)) ^ 2 ∧
      evalD3 (jetDerivSobolev x₁ x₂) x = Complex.I * (fourier 1 x : ℂ) *
        (((fourier 1 x : ℂ) - (fourier 1 x₂ : ℂ)) ^ 2 +
          2 * ((fourier 1 x : ℂ) - (fourier 1 x₁ : ℂ)) *
            ((fourier 1 x : ℂ) - (fourier 1 x₂ : ℂ))) := by
  have h2 : (fourier 2 x : ℂ) = (fourier 1 x : ℂ) ^ 2 := by
    rw [show (2 : ℤ) = 1 + 1 by norm_num, fourier_add, sq]
  have h3 : (fourier 3 x : ℂ) = (fourier 1 x : ℂ) ^ 3 := by
    rw [show (3 : ℤ) = 2 + 1 by norm_num, fourier_add, h2]; ring
  dsimp only [jetDerivSobolev]
  have e3 := eval_single_three 3 1 x
  have e2 := eval_single_three 2 ((fourier 1 x₁ : ℂ) + 2 * (fourier 1 x₂ : ℂ)) x
  have e1 := eval_single_three 1
    ((fourier 1 x₂ : ℂ) * (2 * (fourier 1 x₁ : ℂ) + (fourier 1 x₂ : ℂ))) x
  have e0 := eval_single_three 0 ((fourier 1 x₁ : ℂ) * (fourier 1 x₂ : ℂ) ^ 2) x
  simp only [evalC3, evalD3, map_sub, map_add, ContinuousMap.sub_apply,
    ContinuousMap.add_apply] at e3 e2 e1 e0 ⊢
  rw [e3.1, e2.1, e1.1, e0.1, e3.2, e2.2, e1.2, e0.2, h2, h3, fourier_zero]
  push_cast; exact ⟨by ring, by ring⟩

private lemma eval_jetValSobolev (x₂ x : AddCircle (2 * Real.pi)) :
    evalC3 (jetValSobolev x₂) x = ((fourier 1 x : ℂ) - (fourier 1 x₂ : ℂ)) ^ 2 ∧
      evalD3 (jetValSobolev x₂) x = 2 * Complex.I * (fourier 1 x : ℂ) *
        ((fourier 1 x : ℂ) - (fourier 1 x₂ : ℂ)) := by
  have h2 : (fourier 2 x : ℂ) = (fourier 1 x : ℂ) ^ 2 := by
    rw [show (2 : ℤ) = 1 + 1 by norm_num, fourier_add, sq]
  dsimp only [jetValSobolev]
  have e2 := eval_single_three 2 1 x; have e1 := eval_single_three 1 (2 * (fourier 1 x₂ : ℂ)) x
  have e0 := eval_single_three 0 ((fourier 1 x₂ : ℂ) ^ 2) x
  simp only [evalC3, evalD3, map_sub, map_add, ContinuousMap.sub_apply,
    ContinuousMap.add_apply] at e2 e1 e0 ⊢
  rw [e2.1, e1.1, e0.1, e2.2, e1.2, e0.2, h2, fourier_zero]; push_cast; exact ⟨by ring, by ring⟩

private lemma contDiffOn_one_hasDerivAt_and_continuousOn {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f I) :
    (∀ t ∈ I, HasDerivAt f (deriv f t) t) ∧ ContinuousOn (deriv f) I :=
  ⟨fun _ ht ↦ ((hf.contDiffAt (hI.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt,
   (hf.continuousOn_derivWithin hI.uniqueDiffOn le_rfl).congr fun _ ht ↦
     (derivWithin_of_isOpen hI ht).symm⟩

private lemma twoPeakon_jet_vanish {a b : ℝ} {I : Set ℝ} (hI : IsOpen I)
    {q₁ q₂ p₁ p₂ : ℝ → ℝ} (hq₁ : ContDiffOn ℝ 1 q₁ I) (hq₂ : ContDiffOn ℝ 1 q₂ I)
    (hp₁ : ContDiffOn ℝ 1 p₁ I) (hp₂ : ContDiffOn ℝ 1 p₂ I)
    (hne : ∀ t ∈ I, ∀ k : ℤ, q₂ t - q₁ t ≠ 2 * Real.pi * k)
    (hweak : IsABWeakSolution a b I (circleTwoPeakonProfile q₁ q₂ p₁ p₂))
    (ψ : TauCeti.CircleSobolev 3 ℂ) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    twoPeakonJet ψ (q₁ t₀) (q₂ t₀)
      (deriv p₁ t₀ - twoPeakonP1RHS b (q₁ t₀) (q₂ t₀) (p₁ t₀) (p₂ t₀))
      (p₁ t₀ * (deriv q₁ t₀ - twoPeakonQ1RHS a (q₁ t₀) (q₂ t₀) (p₁ t₀) (p₂ t₀)))
      (deriv p₂ t₀ - twoPeakonP2RHS b (q₁ t₀) (q₂ t₀) (p₁ t₀) (p₂ t₀))
      (p₂ t₀ * (deriv q₂ t₀ - twoPeakonQ2RHS a (q₁ t₀) (q₂ t₀) (p₁ t₀) (p₂ t₀))) = 0 := by
  classical
  obtain ⟨hdq₁, hcq₁'⟩ := contDiffOn_one_hasDerivAt_and_continuousOn hI hq₁
  obtain ⟨hdq₂, hcq₂'⟩ := contDiffOn_one_hasDerivAt_and_continuousOn hI hq₂
  obtain ⟨hdp₁, hcp₁'⟩ := contDiffOn_one_hasDerivAt_and_continuousOn hI hp₁
  obtain ⟨hdp₂, hcp₂'⟩ := contDiffOn_one_hasDerivAt_and_continuousOn hI hp₂
  obtain ⟨ux, hw, hu, hux, hpair⟩ := isABWeakSolution_iff.mp hweak
  set φ := circleHelmholtzOp 1 3 (by norm_num) ψ
  let κ : ℂ := ((Real.sinh Real.pi / Real.pi : ℝ) : ℂ)
  let D : ℝ → ℂ := fun t ↦ κ * twoPeakonJet ψ (q₁ t) (q₂ t)
    (deriv p₁ t) (p₁ t * deriv q₁ t) (deriv p₂ t) (p₂ t * deriv q₂ t)
  let A : ℝ → ℂ := fun t ↦ @dite ℂ (t ∈ I) (Classical.propDecidable _)
    (fun ht ↦ circlePairing (circleL1ToSobolev ((hu t ht).integrable (by norm_num))) φ) (fun _ ↦ 0)
  let B : ℝ → ℂ := fun t ↦ @dite ℂ (t ∈ I) (Classical.propDecidable _)
    (fun ht ↦ circlePairing (abSpatialOp a b (hu t ht) (hux t ht)) φ) (fun _ ↦ 0)
  have hA_eq : ∀ t ∈ I, A t = κ * ((p₁ t : ℂ) * evalC3 ψ (q₁ t : AddCircle (2 * Real.pi)) +
      (p₂ t : ℂ) * evalC3 ψ (q₂ t : AddCircle (2 * Real.pi))) := fun t ht ↦ by
    dsimp only [A, κ, φ]; rw [dite_eq_left_of_eq_true (eq_true ht)]
    exact circlePairing_twoPeakon_eq q₁ q₂ p₁ p₂ t (hu t ht) ψ
  have hB_eq : ∀ t ∈ I, B t = κ * (-twoPeakonABRHS a b q₁ q₂ p₁ p₂ ψ t) := fun t ht ↦ by
    dsimp only [B, κ, φ]; rw [dite_eq_left_of_eq_true (eq_true ht),
      abSpatialOp_congr_ae a b (hu t ht) (hu t ht) (hux t ht)
        (memLp_three_circleTwoPeakonProfileDeriv q₁ q₂ p₁ p₂ t) .rfl
        ((hw t ht).ae_eq (hasPeriodicWeakDeriv_circleTwoPeakonProfile q₁ q₂ p₁ p₂ t))]
    exact circlePairing_abSpatialOp_twoPeakon_eq a b q₁ q₂ p₁ p₂ t _ _ (hne t ht) ψ
  have hD_cont : ContinuousOn D I := fun t ht ↦ continuousWithinAt_const.mul
    (continuousWithinAt_twoPeakonJet ψ (hq₁.continuousOn t ht) (hq₂.continuousOn t ht)
      (hcp₁' t ht) ((hp₁.continuousOn t ht).mul (hcq₁' t ht))
      (hcp₂' t ht) ((hp₂.continuousOn t ht).mul (hcq₂' t ht)))
  have hB_cont := continuousOn_twoPeakon_abPairing ψ
    (fun t ht ↦ (hdq₁ t ht).continuousAt) (fun t ht ↦ (hdq₂ t ht).continuousAt)
    (fun t ht ↦ (hdp₁ t ht).continuousAt) (fun t ht ↦ (hdp₂ t ht).continuousAt) hne hB_eq
  have hDB0 : D t₀ + B t₀ = 0 := eq_zero_of_continuousOn_complex_integral_bump hI
    (hD_cont.add hB_cont) (fun η hηs hηc hηI ↦ by
      obtain ⟨hi1_D, hi2_D, hint_D⟩ := weak_time_integral_of_hasDerivAt hI hηs hηc hηI
        hA_eq hD_cont.neg fun t ht ↦ (hasDerivAt_twoPeakon_pairing ψ (hdq₁ t ht) (hdq₂ t ht)
          (hdp₁ t ht) (hdp₂ t ht)).congr_deriv (neg_neg _).symm
      obtain ⟨hi1_B, hi2_B, hint_B⟩ := hpair φ η hηs hηc hηI
      have hdiff := congrArg₂ (· - ·) hint_B hint_D
      have hsub_eq := integral_sub (hi1_B.add hi2_B) (hi1_D.add hi2_D)
      simp only [Pi.add_apply] at hsub_eq; rw [sub_self, ← hsub_eq] at hdiff
      exact (MeasureTheory.integral_congr_ae (.of_forall fun _ ↦ by
        simp only [Pi.add_apply, Pi.neg_apply]; dsimp only [A, B]; ring)).trans hdiff) ht₀
  dsimp only [D] at hDB0; rw [hB_eq t₀ ht₀] at hDB0
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (div_pos (Real.sinh_pos_iff.mpr Real.pi_pos) Real.pi_pos).ne') ?_
  rw [mul_zero]; dsimp only [twoPeakonABRHS, twoPeakonJet] at hDB0 ⊢
  exact (by push_cast; ring : κ * _ = _).trans hDB0

private lemma extract_jet_pair {x y : AddCircle (2 * Real.pi)} {p dp dq : ℝ} {dp2 dq2 : ℂ}
    (hne : (fourier 1 x : ℂ) ≠ (fourier 1 y : ℂ)) (hp : p ≠ 0)
    (hjet : ∀ ψ : TauCeti.CircleSobolev 3 ℂ,
      (dp : ℂ) * evalC3 ψ x + ((p * dq : ℝ) : ℂ) * evalD3 ψ x +
        dp2 * evalC3 ψ y + dq2 * evalD3 ψ y = 0) :
    dq = 0 ∧ dp = 0 := by
  have he_nz : (fourier 1 x : ℂ) ≠ 0 := fun h0 ↦ by
    have hn : ‖(fourier 1 x : ℂ)‖ = 1 := by simp [fourier_apply]
    simp [h0] at hn
  have h1 := hjet (jetDerivSobolev x y)
  obtain ⟨hv1, hd1⟩ := eval_jetDerivSobolev x y x; obtain ⟨hv2, hd2⟩ := eval_jetDerivSobolev x y y
  rw [hv1, hd1, hv2, hd2] at h1
  simp only [sub_self, zero_mul, sq, mul_zero, add_zero, zero_add] at h1
  have hdq : dq = 0 := (mul_eq_zero.mp (Complex.ofReal_eq_zero.mp (mul_right_cancel₀
    (mul_ne_zero (mul_ne_zero Complex.I_ne_zero he_nz)
      (mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hne)))
    (h1.trans (zero_mul _).symm)))).resolve_left hp
  have h2 := hjet (jetValSobolev y)
  obtain ⟨hw1, _⟩ := eval_jetValSobolev y x; obtain ⟨hw2, hwd2⟩ := eval_jetValSobolev y y
  rw [hdq, mul_zero, Complex.ofReal_zero, zero_mul, add_zero, hw1, hw2, hwd2] at h2
  simp only [sub_self, sq, mul_zero, add_zero] at h2
  exact ⟨hdq, Complex.ofReal_eq_zero.mp (mul_right_cancel₀
    (mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hne)) (h2.trans (zero_mul _).symm))⟩

/-- Sharp "only if" direction of Lemma 2.1: if a $C^1$ two-peakon ansatz with non-vanishing momenta
`p₁ t ≠ 0`, `p₂ t ≠ 0` and non-colliding positions `q₂ t - q₁ t ∉ 2πℤ` on an open set `I` is a
weak solution of the periodic `ab`-equation, then `(q₁, q₂, p₁, p₂)` solves the `4 × 4` ODE system
`IsTwoPeakonODESol` on `I`. -/
theorem twoPeakon_ode_of_isABWeakSolution {a b : ℝ} {I : Set ℝ} (hI : IsOpen I)
    {q₁ q₂ p₁ p₂ : ℝ → ℝ} (hq₁ : ContDiffOn ℝ 1 q₁ I) (hq₂ : ContDiffOn ℝ 1 q₂ I)
    (hp₁ : ContDiffOn ℝ 1 p₁ I) (hp₂ : ContDiffOn ℝ 1 p₂ I)
    (hp₁_ne : ∀ t ∈ I, p₁ t ≠ 0) (hp₂_ne : ∀ t ∈ I, p₂ t ≠ 0)
    (hne : ∀ t ∈ I, ∀ k : ℤ, q₂ t - q₁ t ≠ 2 * Real.pi * k)
    (hweak : IsABWeakSolution a b I (circleTwoPeakonProfile q₁ q₂ p₁ p₂)) :
    IsTwoPeakonODESol a b I q₁ q₂ p₁ p₂ := by
  obtain ⟨hdq₁, _⟩ := contDiffOn_one_hasDerivAt_and_continuousOn hI hq₁
  obtain ⟨hdq₂, _⟩ := contDiffOn_one_hasDerivAt_and_continuousOn hI hq₂
  obtain ⟨hdp₁, _⟩ := contDiffOn_one_hasDerivAt_and_continuousOn hI hp₁
  obtain ⟨hdp₂, _⟩ := contDiffOn_one_hasDerivAt_and_continuousOn hI hp₂
  rw [isTwoPeakonODESol_iff]; intro t₀ ht₀
  have he_ne := fourier_one_coe_ne_of_ne_two_pi_mul_int (hne t₀ ht₀)
  have hjet := fun ψ ↦ twoPeakon_jet_vanish hI hq₁ hq₂ hp₁ hp₂ hne hweak ψ ht₀
  obtain ⟨hq1, hp1⟩ := extract_jet_pair he_ne (hp₁_ne t₀ ht₀) fun ψ ↦ by
    simpa only [twoPeakonJet, add_assoc] using hjet ψ
  obtain ⟨hq2, hp2⟩ := extract_jet_pair he_ne.symm (hp₂_ne t₀ ht₀) fun ψ ↦ by
    have h := hjet ψ; dsimp only [twoPeakonJet] at h
    rwa [add_assoc (_ + _), add_comm (_ + _), ← add_assoc] at h
  exact ⟨(sub_eq_zero.mp hq1).symm ▸ hdq₁ t₀ ht₀, (sub_eq_zero.mp hq2).symm ▸ hdq₂ t₀ ht₀,
    (sub_eq_zero.mp hp1).symm ▸ hdp₁ t₀ ht₀, (sub_eq_zero.mp hp2).symm ▸ hdp₂ t₀ ht₀⟩

/-- Sharp non-degenerate characterization of Lemma 2.1
(`periodic_case.tex`, Eqs. (4)–(5)): for $C^1$ positions `q₁, q₂` and non-vanishing
$C^1$ momenta `p₁, p₂` without collisions modulo `2πℤ` on an open time set `I`,
`circleTwoPeakonProfile q₁ q₂ p₁ p₂` is a weak solution of the periodic `ab`-equation on `I` if and
only if `(q₁, q₂, p₁, p₂)` solves `IsTwoPeakonODESol` on `I`. -/
theorem twoPeakon_isABWeakSolution_iff_ode {a b : ℝ} {I : Set ℝ} (hI : IsOpen I)
    {q₁ q₂ p₁ p₂ : ℝ → ℝ} (hq₁ : ContDiffOn ℝ 1 q₁ I) (hq₂ : ContDiffOn ℝ 1 q₂ I)
    (hp₁ : ContDiffOn ℝ 1 p₁ I) (hp₂ : ContDiffOn ℝ 1 p₂ I)
    (hp₁_ne : ∀ t ∈ I, p₁ t ≠ 0) (hp₂_ne : ∀ t ∈ I, p₂ t ≠ 0)
    (hne : ∀ t ∈ I, ∀ k : ℤ, q₂ t - q₁ t ≠ 2 * Real.pi * k) :
    IsABWeakSolution a b I (circleTwoPeakonProfile q₁ q₂ p₁ p₂) ↔
      IsTwoPeakonODESol a b I q₁ q₂ p₁ p₂ :=
  ⟨twoPeakon_ode_of_isABWeakSolution hI hq₁ hq₂ hp₁ hp₂ hp₁_ne hp₂_ne hne,
   fun hode ↦ twoPeakon_isABWeakSolution_of_ode hI hode hne⟩

end Papers.arxiv_2003_09250

end
