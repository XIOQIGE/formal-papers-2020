module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Li, David Sauzin, Shanzhong Sun,
   "Hadamard Product and Resurgence Theory", arXiv:2012.14175v1, https://arxiv.org/abs/2012.14175v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2012_14175.HadamardProduct
public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.Conformal.GlobalBranch

/-!
# `Ω`-Continuability, `Ω`-Resurgence, and Closed Discrete Singular Sets

This module formalizes Eq. `(2.3)`, Lemma 2.1 (Eq. `(1.3)`), Definition 1.1 (`IsOmContinuable`),
`Ω`-resurgence (`IsOmResurgent`), and the slit-plane radius lower bounds for `Ω`-continuable germs
from Sections 1–2 of *Hadamard Product and Resurgence Theory* (`arXiv:2012.14175v1`).

## Main declarations

* `Papers.«arxiv-2012.14175».isClosed_and_discreteTopology_iff_finite_inter_closedBall`:
  characterization Eq. `(2.3)` of closed discrete subsets of `ℂ` via finite intersections with
  closed discs.
* `Papers.«arxiv-2012.14175».exists_min_norm_of_closed_discrete`: minimum nonzero modulus Eq.
  `(2.1)`
  in a closed discrete subset of `ℂ`.
* `Papers.«arxiv-2012.14175».closed_discrete_zero_union_mul`: Lemma 2.1, proving `{0} ∪ A * B` is
  nonempty, closed, and discrete whenever `A` and `B` are closed and discrete.
* `Papers.«arxiv-2012.14175».IsOmContinuable`, `Papers.«arxiv-2012.14175».isOmContinuable_def`:
  Definition 1.1, `Ω`-continuability of a convergent power series germ.
* `Papers.«arxiv-2012.14175».IsOmResurgent`, `Papers.«arxiv-2012.14175».isOmResurgent_def`:
  `Ω`-resurgence of a formal power series `f ∈ t * ℂ[[t]]`.
* `Papers.«arxiv-2012.14175».le_radius_of_isOmContinuable`,
  `Papers.«arxiv-2012.14175».radius_eq_top_of_isOmContinuable_subset_singleton_zero`,
  `Papers.«arxiv-2012.14175».le_radius_of_isOmContinuable_of_forall_norm_le`: slit-plane
  monodromy radius bounds for `Ω`-continuable germs.

## Source correspondence

* Section 1 (`arXiv:2012.14175v1`, lines 896–904, 995–1025) and Section 2 (lines 1288–1345).
-/

public section

open Complex Filter Metric PowerSeries Set Topology unitInterval
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2012_14175

section ClosedDiscrete

/-- **Equivalence Eq. `(2.3)`**: a subset `Ω ⊆ ℂ` is closed and discrete if and only if its
intersection with every closed disc `closedBall 0 R` (`R > 0`) is finite. -/
theorem isClosed_and_discreteTopology_iff_finite_inter_closedBall (Ω : Set ℂ) :
    (IsClosed Ω ∧ DiscreteTopology Ω) ↔
      ∀ R : ℝ, 0 < R → (Ω ∩ closedBall (0 : ℂ) R).Finite := by
  constructor
  · rintro ⟨hΩc, hΩd⟩ R _
    have : DiscreteTopology Ω := hΩd
    have hcl : IsClosed (Ω ∩ closedBall (0 : ℂ) R) := hΩc.inter isClosed_closedBall
    have hbd : Bornology.IsBounded (Ω ∩ closedBall (0 : ℂ) R) :=
      isBounded_closedBall.subset inter_subset_right
    have hcomp : IsCompact (Ω ∩ closedBall (0 : ℂ) R) :=
      Metric.isCompact_of_isClosed_isBounded hcl hbd
    have hdisc : IsDiscrete (Ω ∩ closedBall (0 : ℂ) R) :=
      isDiscrete_iff_discreteTopology.mpr
        ((Topology.IsEmbedding.inclusion
          (inter_subset_left : Ω ∩ closedBall (0 : ℂ) R ⊆ Ω)).discreteTopology)
    exact hcomp.finite hdisc
  · intro hfin
    have hcl : IsClosed Ω := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro z hz
      have hF : IsClosed (Ω ∩ closedBall (0 : ℂ) (‖z‖ + 1)) :=
        (hfin (‖z‖ + 1) (by positivity)).isClosed
      have hz_mem : z ∈ ball (0 : ℂ) (‖z‖ + 1) \ (Ω ∩ closedBall (0 : ℂ) (‖z‖ + 1)) := by
        refine ⟨by simp [mem_ball], fun h ↦ hz h.1⟩
      refine Filter.mem_of_superset ((isOpen_ball.sdiff hF).mem_nhds hz_mem) ?_
      intro w hw hwΩ
      exact hw.2 ⟨hwΩ, mem_closedBall.mpr (by
        simpa [dist_zero_right] using (mem_ball.mp hw.1).le.trans (by simp))⟩
    have hdisc : DiscreteTopology Ω := by
      rw [discreteTopology_iff_isOpen_singleton]
      rintro ⟨z, hz⟩
      have hF : IsClosed ((Ω ∩ closedBall (0 : ℂ) (‖z‖ + 1)) \ {z}) :=
        ((hfin (‖z‖ + 1) (by positivity)).subset sdiff_subset).isClosed
      let U : Set ℂ := ball (0 : ℂ) (‖z‖ + 1) \ ((Ω ∩ closedBall (0 : ℂ) (‖z‖ + 1)) \ {z})
      have hU_open : IsOpen U := isOpen_ball.sdiff hF
      have hpre : ((↑) : Ω → ℂ) ⁻¹' U = {⟨z, hz⟩} := by
        ext ⟨w, hw⟩
        simp only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq, U]
        constructor
        · rintro ⟨hw_ball, hw_n⟩
          by_contra hne
          exact hw_n ⟨⟨hw, mem_closedBall.mpr (by
            simpa [dist_zero_right] using (mem_ball.mp hw_ball).le.trans (by simp))⟩,
            fun h ↦ hne (mem_singleton_iff.mp h)⟩
        · rintro rfl
          exact ⟨by simp [mem_ball], fun h ↦ h.2 rfl⟩
      rw [← hpre]
      exact hU_open.preimage continuous_subtype_val
    exact ⟨hcl, hdisc⟩

/-- **Minimum nonzero modulus in a closed discrete set (Eq. `(2.1)`)**: if `A' = A \ {0}` is
nonempty and `A` is closed and discrete, then `‖·‖` attains a strictly positive minimum `a` on
`A'`. -/
theorem exists_min_norm_of_closed_discrete {A : Set ℂ} (hA : IsClosed A)
    (hAd : DiscreteTopology A) (hA' : (A \ {0}).Nonempty) :
    ∃ a : ℝ, 0 < a ∧ (∃ α ∈ A \ {0}, ‖α‖ = a) ∧ ∀ α ∈ A \ {0}, a ≤ ‖α‖ := by
  obtain ⟨α₀, hα₀⟩ := hA'
  let S : Set ℂ := A ∩ closedBall (0 : ℂ) (‖α₀‖ + 1)
  have hSfin : S.Finite :=
    (isClosed_and_discreteTopology_iff_finite_inter_closedBall A).mp ⟨hA, hAd⟩ (‖α₀‖ + 1)
      (by positivity)
  let F : Finset ℂ := (hSfin.toFinset).erase 0
  have hFne : F.Nonempty := ⟨α₀, Finset.mem_erase.mpr
    ⟨hα₀.2, hSfin.mem_toFinset.mpr ⟨hα₀.1, mem_closedBall_zero_iff.mpr (by linarith)⟩⟩⟩
  obtain ⟨α₁, hα₁F, hα₁_min⟩ := F.exists_min_image norm hFne
  have hα₁_mem : α₁ ∈ A \ {0} := by
    rcases Finset.mem_erase.mp hα₁F with ⟨h0, hS⟩
    exact ⟨(hSfin.mem_toFinset.mp hS).1, h0⟩
  refine ⟨‖α₁‖, norm_pos_iff.mpr hα₁_mem.2, ⟨α₁, hα₁_mem, rfl⟩, fun α hα ↦ ?_⟩
  by_cases hle : ‖α‖ ≤ ‖α₀‖ + 1
  · exact hα₁_min α (Finset.mem_erase.mpr
      ⟨hα.2, hSfin.mem_toFinset.mpr ⟨hα.1, mem_closedBall_zero_iff.mpr hle⟩⟩)
  · have h1 : ‖α₁‖ ≤ ‖α₀‖ := hα₁_min α₀ (Finset.mem_erase.mpr
      ⟨hα₀.2, hSfin.mem_toFinset.mpr ⟨hα₀.1, mem_closedBall_zero_iff.mpr (by linarith)⟩⟩)
    linarith

/-- **Lemma 2.1 (Eq. `(1.3)`)**: if `A` and `B` are closed discrete subsets of `ℂ`, then
`Ω = {0} ∪ A * B` is nonempty, closed, and discrete. -/
theorem closed_discrete_zero_union_mul {A B : Set ℂ} (hA : IsClosed A) (hAd : DiscreteTopology A)
    (hB : IsClosed B) (hBd : DiscreteTopology B) :
    ({(0 : ℂ)} ∪ A * B).Nonempty ∧ IsClosed ({(0 : ℂ)} ∪ A * B) ∧
      DiscreteTopology ↥({(0 : ℂ)} ∪ A * B) := by
  refine ⟨⟨0, Or.inl rfl⟩, ?_⟩
  rw [isClosed_and_discreteTopology_iff_finite_inter_closedBall]
  intro R hR
  by_cases hA' : (A \ {0}).Nonempty
  · by_cases hB' : (B \ {0}).Nonempty
    · obtain ⟨a, ha_pos, -, ha_le⟩ := exists_min_norm_of_closed_discrete hA hAd hA'
      obtain ⟨b, hb_pos, -, hb_le⟩ := exists_min_norm_of_closed_discrete hB hBd hB'
      have hAfin : (A ∩ closedBall (0 : ℂ) (R / b)).Finite :=
        (isClosed_and_discreteTopology_iff_finite_inter_closedBall A).mp ⟨hA, hAd⟩ (R / b)
          (div_pos hR hb_pos)
      have hBfin : (B ∩ closedBall (0 : ℂ) (R / a)).Finite :=
        (isClosed_and_discreteTopology_iff_finite_inter_closedBall B).mp ⟨hB, hBd⟩ (R / a)
          (div_pos hR ha_pos)
      have hPfin : ((A ∩ closedBall (0 : ℂ) (R / b)) ×ˢ (B ∩ closedBall (0 : ℂ) (R / a))).Finite :=
        hAfin.prod hBfin
      have hsub : ({0} ∪ A * B) ∩ closedBall (0 : ℂ) R ⊆
          insert (0 : ℂ)
            ((fun p : ℂ × ℂ ↦ p.1 * p.2) ''
              ((A ∩ closedBall (0 : ℂ) (R / b)) ×ˢ (B ∩ closedBall (0 : ℂ) (R / a)))) := by
        rintro z ⟨hzΩ, hzR⟩
        rcases hzΩ with rfl | ⟨α, hα, β, hβ, rfl⟩
        · exact mem_insert 0 _
        · by_cases hα0 : α = 0
          · subst hα0; simp
          by_cases hβ0 : β = 0
          · subst hβ0; simp
          refine mem_insert_of_mem _ ⟨(α, β), ⟨⟨hα, ?_⟩, ⟨hβ, ?_⟩⟩, rfl⟩
          · rw [mem_closedBall_zero_iff, le_div_iff₀ hb_pos]
            have hmul : ‖α‖ * b ≤ ‖α * β‖ := by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hb_le β ⟨hβ, hβ0⟩) (norm_nonneg _)
            exact hmul.trans (mem_closedBall_zero_iff.mp hzR)
          · rw [mem_closedBall_zero_iff, le_div_iff₀ ha_pos]
            have hmul : a * ‖β‖ ≤ ‖α * β‖ := by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (ha_le α ⟨hα, hα0⟩) (norm_nonneg _)
            linarith [mem_closedBall_zero_iff.mp hzR]
      exact (hPfin.image (fun p : ℂ × ℂ ↦ p.1 * p.2)).insert 0 |>.subset hsub
    · have hsub : ({0} ∪ A * B) ∩ closedBall (0 : ℂ) R ⊆ {0} := by
        rintro z ⟨hzΩ, _⟩
        rcases hzΩ with rfl | ⟨α, -, β, hβ, rfl⟩
        · rfl
        · have hβ0 : β = 0 := by_contra fun h ↦ hB' ⟨β, hβ, h⟩
          simp [hβ0]
      exact (finite_singleton (0 : ℂ)).subset hsub
  · have hsub : ({0} ∪ A * B) ∩ closedBall (0 : ℂ) R ⊆ {0} := by
      rintro z ⟨hzΩ, _⟩
      rcases hzΩ with rfl | ⟨α, hα, β, -, rfl⟩
      · rfl
      · have hα0 : α = 0 := by_contra fun h ↦ hA' ⟨α, hα, h⟩
        simp [hα0]
    exact (finite_singleton (0 : ℂ)).subset hsub

end ClosedDiscrete

section OmContinuableAndResurgent

/-- **Definition 1.1**: a formal power series `f ∈ ℂ[[ξ]]` is an
`Ω`-continuable germ at `0` if it has positive radius of convergence and its evaluation germ
`PowerSeries.evalAt f` admits analytic continuation (`TauCeti.ContinuesAlong`) along every
continuous path `γ : [0, 1] → ℂ \ Ω` starting inside `openDiscOfConvergence f`. -/
@[expose] def IsOmContinuable (Ω : Set ℂ) (f : PowerSeries ℂ) : Prop :=
  0 < f.radius ∧
    ∀ γ : I → ℂ, Continuous γ → (∀ t, γ t ∉ Ω) → γ 0 ∈ openDiscOfConvergence f →
      TauCeti.ContinuesAlong f.evalAt γ

/-- Defining equation for `IsOmContinuable`. -/
theorem isOmContinuable_def (Ω : Set ℂ) (f : PowerSeries ℂ) :
    IsOmContinuable Ω f =
      (0 < f.radius ∧
        ∀ γ : I → ℂ, Continuous γ → (∀ t, γ t ∉ Ω) → γ 0 ∈ openDiscOfConvergence f →
          TauCeti.ContinuesAlong f.evalAt γ) :=
  rfl

/-- An `Ω₁`-continuable germ is also `Ω₂`-continuable whenever `Ω₁ ⊆ Ω₂`. -/
theorem IsOmContinuable.mono {Ω₁ Ω₂ : Set ℂ} (hsub : Ω₁ ⊆ Ω₂) {f : PowerSeries ℂ}
    (hf : IsOmContinuable Ω₁ f) : IsOmContinuable Ω₂ f :=
  ⟨hf.1, fun γ hγc hγΩ hγ0 ↦ hf.2 γ hγc (fun t h ↦ hγΩ t (hsub h)) hγ0⟩

/-- Elimination rule for `IsOmContinuable`. -/
theorem IsOmContinuable.continuesAlong {Ω : Set ℂ} {f : PowerSeries ℂ} (hf : IsOmContinuable Ω f)
    {γ : I → ℂ} (hγc : Continuous γ) (hγΩ : ∀ t, γ t ∉ Ω)
    (hγ0 : γ 0 ∈ openDiscOfConvergence f) :
    TauCeti.ContinuesAlong f.evalAt γ :=
  hf.2 γ hγc hγΩ hγ0

/-- **`Ω`-resurgence**: a formal power series `f ∈ t * ℂ[[t]]` (`coeff 0 f = 0`) is `Ω`-resurgent
if its shifted formal Borel transform `shiftedBorelTransform f` is `Ω`-continuable. -/
@[expose] def IsOmResurgent (Ω : Set ℂ) (f : PowerSeries ℂ) : Prop :=
  coeff 0 f = 0 ∧ IsOmContinuable Ω (shiftedBorelTransform f)

/-- Defining equation for `IsOmResurgent`. -/
theorem isOmResurgent_def (Ω : Set ℂ) (f : PowerSeries ℂ) :
    IsOmResurgent Ω f = (coeff 0 f = 0 ∧ IsOmContinuable Ω (shiftedBorelTransform f)) :=
  rfl

private lemma starConvex_ball_inter_slitPlane {R : ℝ} (hR : 0 < R) :
    StarConvex ℝ ((R / 2 : ℝ) : ℂ) (ball (0 : ℂ) R ∩ slitPlane) := by
  intro z hz a b ha hb hab
  refine ⟨convex_ball (0 : ℂ) R (by simp [abs_of_pos hR]; linarith) hz.1 ha hb hab, ?_⟩
  rw [Complex.mem_slitPlane_iff]
  simp only [Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im,
    mul_zero, add_zero, zero_add]
  rcases Complex.mem_slitPlane_iff.mp hz.2 with hz_re | hz_im
  · left
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (by positivity)) (mul_pos hb_pos hz_re)
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · left
      have ha1 : a = 1 := by linarith
      subst ha1; linarith
    · right
      exact mul_ne_zero hb_pos.ne' hz_im

private lemma starConvex_ball_inter_neg_slitPlane {R : ℝ} (hR : 0 < R) :
    StarConvex ℝ ((-(R / 2) : ℝ) : ℂ) (ball (0 : ℂ) R ∩ {z : ℂ | -z ∈ slitPlane}) := by
  intro z hz a b ha hb hab
  refine ⟨convex_ball (0 : ℂ) R (by simp [abs_of_pos hR]; linarith) hz.1 ha hb hab, ?_⟩
  change -(a • ((-(R / 2) : ℝ) : ℂ) + b • z) ∈ slitPlane
  have heq : -(a • ((-(R / 2) : ℝ) : ℂ) + b • z) = a • ((R / 2 : ℝ) : ℂ) + b • (-z) := by
    simp only [Complex.real_smul, ofReal_neg, ofReal_div, ofReal_ofNat]
    ring
  rw [heq]
  have hnegz : -z ∈ ball (0 : ℂ) R ∩ slitPlane := ⟨by simpa using hz.1, hz.2⟩
  exact (starConvex_ball_inter_slitPlane hR hnegz ha hb hab).2

private lemma le_radius_of_analyticOnNhd_eventuallyEq {f : PowerSeries ℂ} {F : ℂ → ℂ} {R : ℝ≥0}
    (_hR : 0 < R) (hf0 : 0 < f.radius) (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) R))
    (hFeq : F =ᶠ[𝓝 (0 : ℂ)] f.evalAt) :
    (R : ℝ≥0∞) ≤ f.radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · exact bot_le
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
  have hrR : (r : ℝ) < (R : ℝ) := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hr)
  have hdiff : DifferentiableOn ℂ F (closedBall (0 : ℂ) r) :=
    (hF.differentiableOn).mono (closedBall_subset_ball hrR)
  have hps_F : HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 r) 0 r :=
    hdiff.hasFPowerSeriesOnBall hr_pos
  obtain ⟨r₁, hr₁pos, hr₁f⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hf0
  have hr₁pos' : 0 < (r₁ : ℝ) := NNReal.coe_pos.mpr (by exact_mod_cast hr₁pos)
  have hps_f : HasFPowerSeriesOnBall f.evalAt
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f) 0 r₁ := by
    refine ⟨?_, by exact_mod_cast hr₁pos', fun {y} hy ↦ ?_⟩
    · rw [← radius_eq_radius_ofScalars ℂ f]
      exact hr₁f.le
    · have hy_disc : y ∈ openDiscOfConvergence f := by
        rw [mem_openDiscOfConvergence]
        have hy_nn : (‖y‖₊ : ℝ≥0∞) < (r₁ : ℝ≥0∞) := by
          simpa [eNorm_eq_nnNorm] using mem_eball_zero_iff.mp hy
        exact hy_nn.trans hr₁f
      simpa [smul_eq_mul, mul_comm] using hasSum_evalAt_of_mem_openDisc hy_disc
  have hser : cauchyPowerSeries F 0 r =
      FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f :=
    (hps_F.hasFPowerSeriesAt.congr hFeq).eq_formalMultilinearSeries hps_f.hasFPowerSeriesAt
  calc
    (r : ℝ≥0∞) ≤ (cauchyPowerSeries F 0 r).radius := hps_F.r_le
    _ = (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f).radius := by rw [hser]
    _ = f.radius := (radius_eq_radius_ofScalars ℂ f).symm

/-- **Radius lower bound for `Ω`-continuable germs**: if `f` is `Ω`-continuable and
`Ω ∩ ball 0 R ⊆ {0}` (`R > 0`), then `R ≤ f.radius`. Proved by slit-plane gluing on
`ball 0 R ∩ slitPlane` and `ball 0 R ∩ (-slitPlane)`. -/
theorem le_radius_of_isOmContinuable {Ω : Set ℂ} {f : PowerSeries ℂ} (hf : IsOmContinuable Ω f)
    {R : ℝ≥0} (hR : 0 < R) (hΩ : ∀ z ∈ ball (0 : ℂ) R, z ≠ 0 → z ∉ Ω) :
    (R : ℝ≥0∞) ≤ f.radius := by
  have hR' : (0 : ℝ) < R := hR
  obtain ⟨r₀_nn, hr₀_pos_nn, hr₀_f⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hf.1
  let r₀ : ℝ := min (r₀_nn : ℝ) ((R : ℝ) / 2)
  have hr₀_pos : 0 < r₀ :=
    lt_min (NNReal.coe_pos.mpr (by exact_mod_cast hr₀_pos_nn)) (by positivity)
  have hr₀_lt_R : r₀ < R := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR')
  have hball_r₀_sub : ball (0 : ℂ) r₀ ⊆ openDiscOfConvergence f := fun z hz ↦ by
    rw [mem_openDiscOfConvergence]
    have h1 : (‖z‖₊ : ℝ≥0∞) < (r₀_nn : ℝ≥0∞) := by
      rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm]
      exact (mem_ball_zero_iff.mp hz).trans_le (min_le_left _ _)
    exact h1.trans hr₀_f
  let U₁ : Set ℂ := ball (0 : ℂ) R ∩ slitPlane
  let U₂ : Set ℂ := ball (0 : ℂ) R ∩ {z : ℂ | -z ∈ slitPlane}
  have hU₁_open : IsOpen U₁ := isOpen_ball.inter isOpen_slitPlane
  have hU₂_open : IsOpen U₂ := isOpen_ball.inter (isOpen_slitPlane.preimage continuous_neg)
  have hp₁ : ((R / 2 : ℝ) : ℂ) ∈ U₁ := by
    refine ⟨mem_ball_zero_iff.mpr ?_, Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hR']))⟩
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hR', abs_two]
    exact half_lt_self hR'
  have hp₂ : ((-(R / 2) : ℝ) : ℂ) ∈ U₂ := by
    refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
    · simp only [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos hR', abs_two]
      exact half_lt_self hR'
    · rw [mem_ofPred_eq, ← ofReal_neg, neg_neg]
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hR']))
  have hU₁_sc : IsSimplyConnected U₁ :=
    have : ContractibleSpace U₁ := (starConvex_ball_inter_slitPlane hR').contractibleSpace ⟨_, hp₁⟩
    SimplyConnectedSpace.ofContractible U₁
  have hU₂_sc : IsSimplyConnected U₂ :=
    have : ContractibleSpace U₂ :=
      (starConvex_ball_inter_neg_slitPlane hR').contractibleSpace ⟨_, hp₂⟩
    SimplyConnectedSpace.ofContractible U₂
  let z₁ : ℂ := ((r₀ / 2 : ℝ) : ℂ)
  let z₂ : ℂ := ((-(r₀ / 2) : ℝ) : ℂ)
  have hz₁_r₀ : z₁ ∈ ball (0 : ℂ) r₀ := mem_ball_zero_iff.mpr (by
    simp only [z₁, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hr₀_pos, abs_two]
    exact half_lt_self hr₀_pos)
  have hz₂_r₀ : z₂ ∈ ball (0 : ℂ) r₀ := mem_ball_zero_iff.mpr (by
    simp only [z₂, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos hr₀_pos,
      abs_two]
    exact half_lt_self hr₀_pos)
  have hz₁_U₁ : z₁ ∈ U₁ :=
    ⟨ball_subset_ball hr₀_lt_R.le hz₁_r₀,
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [z₁, hr₀_pos]))⟩
  have hz₂_U₂ : z₂ ∈ U₂ := by
    refine ⟨ball_subset_ball hr₀_lt_R.le hz₂_r₀, ?_⟩
    change -z₂ ∈ slitPlane
    simp only [z₂, ofReal_neg, neg_neg]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hr₀_pos]))
  have hU₁_compl : ∀ z ∈ U₁, z ∉ Ω := fun z hz ↦
    hΩ z hz.1 (Complex.slitPlane_ne_zero hz.2)
  have hU₂_compl : ∀ z ∈ U₂, z ∉ Ω := fun z hz ↦
    hΩ z hz.1 (neg_ne_zero.mp (Complex.slitPlane_ne_zero hz.2))
  have hcont₁ : TauCeti.ContinuesInside f.evalAt U₁ z₁ :=
    TauCeti.ContinuesInside.of_forall fun c hc hcU hc0 ↦
      hf.continuesAlong hc (fun t ↦ hU₁_compl _ (hcU t)) (hc0 ▸ hball_r₀_sub hz₁_r₀)
  have hcont₂ : TauCeti.ContinuesInside f.evalAt U₂ z₂ :=
    TauCeti.ContinuesInside.of_forall fun c hc hcU hc0 ↦
      hf.continuesAlong hc (fun t ↦ hU₂_compl _ (hcU t)) (hc0 ▸ hball_r₀_sub hz₂_r₀)
  obtain ⟨F₁, hF₁, hF₁_eq⟩ := hcont₁.exists_analyticOnNhd hU₁_open hU₁_sc hz₁_U₁
  obtain ⟨F₂, hF₂, hF₂_eq⟩ := hcont₂.exists_analyticOnNhd hU₂_open hU₂_sc hz₂_U₂
  have hF_disc : AnalyticOnNhd ℂ f.evalAt (ball (0 : ℂ) r₀) :=
    (analyticOnNhd_evalAt_openDiscOfConvergence f).mono hball_r₀_sub
  have hU₁_r₀_sc : StarConvex ℝ z₁ (ball (0 : ℂ) r₀ ∩ slitPlane) :=
    by simpa [z₁] using starConvex_ball_inter_slitPlane hr₀_pos
  have hU₂_r₀_sc : StarConvex ℝ z₂ (ball (0 : ℂ) r₀ ∩ {z : ℂ | -z ∈ slitPlane}) :=
    by simpa [z₂] using starConvex_ball_inter_neg_slitPlane hr₀_pos
  have hF₁_disc : EqOn F₁ f.evalAt (ball (0 : ℂ) r₀ ∩ slitPlane) :=
    (hF₁.mono fun z (hz : z ∈ ball 0 r₀ ∩ slitPlane) ↦
      ⟨ball_subset_ball hr₀_lt_R.le hz.1, hz.2⟩).eqOn_of_preconnected_of_eventuallyEq
      (hF_disc.mono inter_subset_left)
      (StarConvex.isPathConnected hU₁_r₀_sc ⟨hz₁_r₀, hz₁_U₁.2⟩).isConnected.isPreconnected
      ⟨hz₁_r₀, hz₁_U₁.2⟩ hF₁_eq
  have hF₂_disc : EqOn F₂ f.evalAt (ball (0 : ℂ) r₀ ∩ {z : ℂ | -z ∈ slitPlane}) :=
    (hF₂.mono fun z (hz : z ∈ ball 0 r₀ ∩ {z : ℂ | -z ∈ slitPlane}) ↦
      ⟨ball_subset_ball hr₀_lt_R.le hz.1, hz.2⟩).eqOn_of_preconnected_of_eventuallyEq
      (hF_disc.mono inter_subset_left)
      (StarConvex.isPathConnected hU₂_r₀_sc ⟨hz₂_r₀, hz₂_U₂.2⟩).isConnected.isPreconnected
      ⟨hz₂_r₀, hz₂_U₂.2⟩ hF₂_eq
  let H_pos : Set ℂ := ball (0 : ℂ) R ∩ {z : ℂ | 0 < z.im}
  let H_neg : Set ℂ := ball (0 : ℂ) R ∩ {z : ℂ | z.im < 0}
  have hH_pos_conv : Convex ℝ H_pos :=
    (convex_ball (0 : ℂ) R).inter (convex_halfSpace_im_gt 0)
  have hH_neg_conv : Convex ℝ H_neg :=
    (convex_ball (0 : ℂ) R).inter (convex_halfSpace_im_lt 0)
  have hH_pos_sub₁ : H_pos ⊆ U₁ := fun z hz ↦
    ⟨hz.1, Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hz.2))⟩
  have hH_pos_sub₂ : H_pos ⊆ U₂ := fun z hz ↦
    ⟨hz.1, Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using ne_of_gt hz.2))⟩
  have hH_neg_sub₁ : H_neg ⊆ U₁ := fun z hz ↦
    ⟨hz.1, Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_lt hz.2))⟩
  have hH_neg_sub₂ : H_neg ⊆ U₂ := fun z hz ↦
    ⟨hz.1, Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using ne_of_lt hz.2))⟩
  let w_pos : ℂ := ((r₀ / 2 : ℝ) : ℂ) * Complex.I
  let w_neg : ℂ := ((-(r₀ / 2) : ℝ) : ℂ) * Complex.I
  have hw_pos_r₀ : w_pos ∈ ball (0 : ℂ) r₀ := by
    rw [mem_ball_zero_iff]
    dsimp [w_pos]
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by positivity : 0 ≤ r₀ / 2)]
    exact half_lt_self hr₀_pos
  have hw_neg_r₀ : w_neg ∈ ball (0 : ℂ) r₀ := by
    rw [mem_ball_zero_iff]
    dsimp [w_neg]
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, norm_neg,
      Real.norm_of_nonneg (by positivity : 0 ≤ r₀ / 2)]
    exact half_lt_self hr₀_pos
  have hw_pos_H : w_pos ∈ H_pos :=
    ⟨ball_subset_ball hr₀_lt_R.le hw_pos_r₀,
      by dsimp [w_pos]; simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
        add_zero, mul_one]; positivity⟩
  have hw_neg_H : w_neg ∈ H_neg :=
    ⟨ball_subset_ball hr₀_lt_R.le hw_neg_r₀,
      by dsimp [w_neg]; simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
        add_zero, mul_one]; linarith⟩
  have hF₁₂_pos : EqOn F₁ F₂ H_pos := by
    refine (hF₁.mono hH_pos_sub₁).eqOn_of_preconnected_of_eventuallyEq
      (hF₂.mono hH_pos_sub₂) hH_pos_conv.isPreconnected hw_pos_H ?_
    have hopen : IsOpen (ball (0 : ℂ) r₀ ∩ {z : ℂ | 0 < z.im}) :=
      isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
    have hw_in : w_pos ∈ ball (0 : ℂ) r₀ ∩ {z : ℂ | 0 < z.im} :=
      ⟨hw_pos_r₀, hw_pos_H.2⟩
    refine eventuallyEq_of_mem (hopen.mem_nhds hw_in) fun z hz ↦ ?_
    have hzim : (0 : ℝ) < z.im := hz.2
    rw [hF₁_disc ⟨hz.1, Complex.mem_slitPlane_iff.mpr (Or.inr hzim.ne')⟩,
      hF₂_disc ⟨hz.1, Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hzim.ne']))⟩]
  have hF₁₂_neg : EqOn F₁ F₂ H_neg := by
    refine (hF₁.mono hH_neg_sub₁).eqOn_of_preconnected_of_eventuallyEq
      (hF₂.mono hH_neg_sub₂) hH_neg_conv.isPreconnected hw_neg_H ?_
    have hopen : IsOpen (ball (0 : ℂ) r₀ ∩ {z : ℂ | z.im < 0}) :=
      isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const)
    have hw_in : w_neg ∈ ball (0 : ℂ) r₀ ∩ {z : ℂ | z.im < 0} :=
      ⟨hw_neg_r₀, hw_neg_H.2⟩
    refine eventuallyEq_of_mem (hopen.mem_nhds hw_in) fun z hz ↦ ?_
    have hzim : z.im < 0 := hz.2
    rw [hF₁_disc ⟨hz.1, Complex.mem_slitPlane_iff.mpr (Or.inr hzim.ne)⟩,
      hF₂_disc ⟨hz.1, Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hzim.ne]))⟩]
  have hF₁₂_inter : EqOn F₁ F₂ (U₁ ∩ U₂) := fun z ⟨hz₁, hz₂⟩ ↦ by
    have him : z.im ≠ 0 := by
      intro him0
      have h1 := Complex.mem_slitPlane_iff.mp hz₁.2
      have h2 := Complex.mem_slitPlane_iff.mp hz₂.2
      simp only [him0, neg_im, neg_zero, neg_re, ne_eq, not_true_eq_false, or_false] at h1 h2
      linarith
    rcases lt_or_gt_of_ne him with hneg | hpos
    · exact hF₁₂_neg ⟨hz₁.1, hneg⟩
    · exact hF₁₂_pos ⟨hz₁.1, hpos⟩
  classical
  let F : ℂ → ℂ := fun z ↦
    if z ∈ ball (0 : ℂ) r₀ then f.evalAt z else if z ∈ U₁ then F₁ z else F₂ z
  have hF_eq_disc : EqOn F f.evalAt (ball (0 : ℂ) r₀) := fun z hz ↦ ite_eq_left hz
  have hF_eq_U₁ : EqOn F F₁ U₁ := fun z hz ↦ by
    dsimp [F]
    split_ifs with h0
    · exact (hF₁_disc ⟨h0, hz.2⟩).symm
    · rfl
  have hF_eq_U₂ : EqOn F F₂ U₂ := fun z hz ↦ by
    dsimp [F]
    split_ifs with h0 h1
    · exact (hF₂_disc ⟨h0, hz.2⟩).symm
    · exact hF₁₂_inter ⟨h1, hz⟩
    · rfl
  have hF_ana : AnalyticOnNhd ℂ F (ball (0 : ℂ) R) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      exact (hF_disc 0 (mem_ball_self hr₀_pos)).congr
        (eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr₀_pos))
          fun w hw ↦ (hF_eq_disc hw).symm)
    · by_cases hz1 : z ∈ slitPlane
      · have hzU₁ : z ∈ U₁ := ⟨hz, hz1⟩
        exact (hF₁ z hzU₁).congr
          (eventuallyEq_of_mem (hU₁_open.mem_nhds hzU₁) fun w hw ↦ (hF_eq_U₁ hw).symm)
      · have hz2 : -z ∈ slitPlane := by
          rw [Complex.mem_slitPlane_iff] at hz1 ⊢
          push Not at hz1
          rcases hz1 with ⟨hre, him⟩
          have hne : z.re ≠ 0 := fun h ↦ hz0 (Complex.ext h him)
          left
          simp [lt_of_le_of_ne hre hne]
        have hzU₂ : z ∈ U₂ := ⟨hz, hz2⟩
        exact (hF₂ z hzU₂).congr
          (eventuallyEq_of_mem (hU₂_open.mem_nhds hzU₂) fun w hw ↦ (hF_eq_U₂ hw).symm)
  have hF_nhds0 : F =ᶠ[𝓝 (0 : ℂ)] f.evalAt :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr₀_pos)) hF_eq_disc
  exact le_radius_of_analyticOnNhd_eventuallyEq hR hf.1 hF_ana hF_nhds0

/-- If `Ω ⊆ {0}` and `f` is `Ω`-continuable, then `f` has infinite radius of convergence (`⊤`). -/
theorem radius_eq_top_of_isOmContinuable_subset_singleton_zero {Ω : Set ℂ} {f : PowerSeries ℂ}
    (hf : IsOmContinuable Ω f) (hΩ : Ω ⊆ {0}) : f.radius = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun R ↦ ?_
  rcases eq_or_ne R 0 with rfl | hR0
  · exact bot_le
  exact le_radius_of_isOmContinuable hf (pos_iff_ne_zero.mpr hR0) fun z _ hz0 hzΩ ↦
    hz0 (hΩ hzΩ)

/-- If `f` is `A`-continuable and `a > 0` satisfies `a ≤ ‖α‖` for all `α ∈ A \ {0}`, then
`a ≤ f.radius` in `ℝ≥0∞`. -/
theorem le_radius_of_isOmContinuable_of_forall_norm_le {A : Set ℂ} {f : PowerSeries ℂ}
    (hf : IsOmContinuable A f) {a : ℝ} (ha : 0 < a) (hA : ∀ α ∈ A \ {0}, a ≤ ‖α‖) :
    (Real.toNNReal a : ℝ≥0∞) ≤ f.radius := by
  refine le_radius_of_isOmContinuable hf (Real.toNNReal_pos.mpr ha) fun z hz hz0 hzA ↦ ?_
  have h1 : a ≤ ‖z‖ := hA z ⟨hzA, hz0⟩
  have h2 : ‖z‖ < a := by
    have := mem_ball_zero_iff.mp hz
    rwa [Real.coe_toNNReal a ha.le] at this
  linarith

end OmContinuableAndResurgent

end Papers.arxiv_2012_14175
