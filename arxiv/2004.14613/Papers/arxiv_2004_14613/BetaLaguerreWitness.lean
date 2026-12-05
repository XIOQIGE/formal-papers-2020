/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Dung Trinh, Khanh Duy Trinh, "Beta
   Laguerre processes in a high temperature regime", arXiv:2004.14613,
   https://arxiv.org/abs/2004.14613, DOI: https://doi.org/10.1016/j.spa.2021.03.002. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_14613.BetaLaguerreProcess

import PaperLib.Probability.Diffusion.BakryEmery
import PaperLib.Probability.StochasticCalculus.LevyCharacterization.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.TwoDimIto
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.StochasticInterval

/-!
# Concrete Non-Vacuity Witnesses for Type-B Radial Dunkl and β-Laguerre Processes

Constructs concrete `[Nontrivial]` inhabitation witnesses for
`Papers.arxiv_2004_14613.IsRadialDunklTypeBProcess` and
`Papers.arxiv_2004_14613.IsBetaLaguerreProcess` at `N = 1`:
taking two independent one-dimensional Ornstein–Uhlenbeck processes `(U₀, U₁)` driven by
`piGluedWienerProcess (Fin 2)` starting at `(1, 0)`, we prove by two-dimensional Itô calculus and
logarithmic-Lyapunov polarity that `U₀(t)² + U₁(t)² > 0` for all `t ≥ 0` almost surely, identify
the polar Brownian motion via Paul Lévy's martingale characterization, and deduce that
`R_t = √(U₀(t)² + U₁(t)²)` solves the `N = 1` type-B radial Dunkl SDE with `k₁ = 1 / 2` and any
`k₂ > 0`, and `Λ_t = R_t² / 2` solves the `N = 1` β-Laguerre SDE with `α = 1` and any `β > 0`.
Because `Finset.univ.erase (0 : Fin 1) = ∅`, the pairwise interaction sum vanishes identically at
`N = 1` (so `k₂` and `β` do not enter the `N = 1` drift and Weyl-chamber monotonicity is vacuous);
this witness validates the 1D Bessel-OU singularity and diffusion, while `N ≥ 2` repulsion with
`α > 1/2, β > 0` follows from Cépa–Lépingle (1997) / Demni (2007).

## Main declarations

* `Papers.arxiv_2004_14613.exists_nontrivial_isRadialDunklTypeBProcess`,
  `Papers.arxiv_2004_14613.exists_nontrivial_isBetaLaguerreProcess`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2004_14613

private lemma integrableOn_Iic_of_continuous_w {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    IntegrableOn g (Iic t) nnvolume :=
  (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    fun _ (hs : _ ∈ Iic t) ↦ Set.mem_Icc.mpr ⟨zero_le, hs⟩

private lemma locallyBrownianIntegrable_of_continuous_w {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {Y : ℝ≥0 → Ω → ℝ}
    (hY_pred : IsStronglyPredictable ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) :
    LocallyBrownianIntegrable ℱ P Y := by
  refine ⟨hY_pred, hY_cont.mono fun ω hcω T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hcω.continuousOn
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  exact MemLp.of_bound hcω.aestronglyMeasurable M
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hM s ⟨hs.1.le, hs.2⟩)

private lemma nnvolume_restrict_Iic_eq_Ioc_witness (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  refine Measure.restrict_congr_set ?_
  rw [← Iic_union_Ioc_eq_Iic (zero_le : (0 : ℝ≥0) ≤ t)]
  exact union_ae_eq_right.mpr (measure_mono_null Set.sdiff_subset (by
    rw [show (Iic (0 : ℝ≥0)) = {0} from by ext x; simp]
    exact measure_singleton (μ := nnvolume) (0 : ℝ≥0)))

private lemma integral_nnvolume_Iic_eq_intervalIntegral_witness (t : ℝ≥0)
    {f : ℝ≥0 → ℝ} {g : ℝ → ℝ} (hfg : ∀ s : ℝ≥0, g (s : ℝ) = f s) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in (0 : ℝ)..(t : ℝ), g s := by
  have hmap : ∫ s in Ioc 0 t, f s ∂nnvolume =
      ∫ x in Ioc (0 : ℝ) (t : ℝ), g x ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    have hmem : (s : ℝ) ∈ Ioc (0 : ℝ) (t : ℝ) ↔ s ∈ Ioc 0 t := by simp [NNReal.coe_pos]
    by_cases hs : s ∈ Ioc 0 t
    · simp only [Set.indicator_of_mem (hmem.mpr hs), Set.indicator_of_mem hs, hfg s]
    · simp only [Set.indicator_of_notMem (mt hmem.mp hs), Set.indicator_of_notMem hs]
  rw [nnvolume_restrict_Iic_eq_Ioc_witness, hmap, map_coe_nnvolume,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (show Ioc (0 : ℝ) (t : ℝ) ⊆ Ici 0 from fun _ hx ↦ hx.1.le)]
  exact (intervalIntegral.integral_of_le (NNReal.coe_nonneg t)).symm

private lemma brownianIntegrable_of_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable ℱ H) {C : ℝ} (hC : ∀ t ω, |H t ω| ≤ C) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  exact MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable C
    (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hC p.1 p.2)

private lemma isFilteredIndepPreBrownian_finOne {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) :
    IsFilteredIndepPreBrownian ℱ (fun _ : Fin 1 ↦ W) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [isFilteredIndepPreBrownian_iff]
  refine ⟨this, fun _ ↦ hW.1, fun _ ↦ hW.adapted, fun s t hst ↦ ⟨?_, ?_⟩⟩
  · rw [iIndepFun_iff]; intro S f' _
    by_cases h0 : (0 : Fin 1) ∈ S
    · have hS : S = {0} := by ext i; fin_cases i; simp [h0]
      subst hS; simp
    · have hS : S = ∅ := by ext i; fin_cases i; simp [h0]
      subst hS; simp
  · have hcomap : MeasurableSpace.comap (fun ω (_ : Fin 1) ↦ W t ω - W s ω) inferInstance =
        MeasurableSpace.comap (W t - W s) inferInstance := by
      let e : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
      have he : (fun ω (_ : Fin 1) ↦ W t ω - W s ω) = e ∘ (W t - W s) := by ext ω i; simp [e]
      rw [he, ← MeasurableSpace.comap_comp]; exact congrArg _ e.measurableEmbedding.comap_eq
    rw [hcomap]; exact hW.indep_sub hst

private lemma deriv_neg_log_add_sq_witness {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    let F : ℝ × ℝ → ℝ := fun p ↦ -Real.log (p.1 ^ 2 + p.2 ^ 2 + ε ^ 2)
    let r2 : ℝ := x ^ 2 + y ^ 2 + ε ^ 2
    deriv (fun u ↦ F (u, y)) x = -2 * x / r2 ∧
    deriv (fun v ↦ F (x, v)) y = -2 * y / r2 ∧
    deriv (fun u ↦ deriv (fun u' ↦ F (u', y)) u) x = (-2 * r2 + 4 * x ^ 2) / r2 ^ 2 ∧
    deriv (fun v ↦ deriv (fun v' ↦ F (x, v')) v) y = (-2 * r2 + 4 * y ^ 2) / r2 ^ 2 := by
  intro F r2
  have hr2 (u v : ℝ) : 0 < u ^ 2 + v ^ 2 + ε ^ 2 := by positivity
  have hdx (u : ℝ) : HasDerivAt (fun w ↦ F (w, y)) (-2 * u / (u ^ 2 + y ^ 2 + ε ^ 2)) u := by
    have h1 : HasDerivAt (fun w : ℝ ↦ w ^ 2 + y ^ 2 + ε ^ 2) (2 * u) u := by
      simpa using (((hasDerivAt_pow 2 u).add_const (y ^ 2)).add_const (ε ^ 2))
    convert (h1.log (hr2 u y).ne').neg using 1; ring
  have hdy (v : ℝ) : HasDerivAt (fun w ↦ F (x, w)) (-2 * v / (x ^ 2 + v ^ 2 + ε ^ 2)) v := by
    have h1 : HasDerivAt (fun w : ℝ ↦ x ^ 2 + w ^ 2 + ε ^ 2) (2 * v) v := by
      simpa using (((hasDerivAt_pow 2 v).const_add (x ^ 2)).add_const (ε ^ 2))
    convert (h1.log (hr2 x v).ne').neg using 1; ring
  refine ⟨(hdx x).deriv, (hdy y).deriv, ?_, ?_⟩
  · rw [show (fun u ↦ deriv (fun u' ↦ F (u', y)) u) = fun u ↦ -2 * u / (u ^ 2 + y ^ 2 + ε ^ 2)
      from funext fun u ↦ (hdx u).deriv]
    have hnum : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) x := by
      simpa using (hasDerivAt_id x).const_mul (-2)
    have hden : HasDerivAt (fun u : ℝ ↦ u ^ 2 + y ^ 2 + ε ^ 2) (2 * x) x := by
      simpa using (((hasDerivAt_pow 2 x).add_const (y ^ 2)).add_const (ε ^ 2))
    convert (hnum.div hden (hr2 x y).ne').deriv using 1; dsimp only [r2]; ring
  · rw [show (fun v ↦ deriv (fun v' ↦ F (x, v')) v) = fun v ↦ -2 * v / (x ^ 2 + v ^ 2 + ε ^ 2)
      from funext fun v ↦ (hdy v).deriv]
    have hnum : HasDerivAt (fun v : ℝ ↦ -2 * v) (-2) y := by
      simpa using (hasDerivAt_id y).const_mul (-2)
    have hden : HasDerivAt (fun v : ℝ ↦ x ^ 2 + v ^ 2 + ε ^ 2) (2 * y) y := by
      simpa using (((hasDerivAt_pow 2 y).const_add (x ^ 2)).add_const (ε ^ 2))
    convert (hnum.div hden (hr2 x y).ne').deriv using 1; dsimp only [r2]; ring

private lemma deriv_sqrt_sum_sq_witness {x y : ℝ} (hpos : 0 < x ^ 2 + y ^ 2) :
    let F : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
    let r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
    deriv (fun u ↦ F (u, y)) x = x / r ∧
    deriv (fun v ↦ F (x, v)) y = y / r ∧
    deriv (fun u ↦ deriv (fun u' ↦ F (u', y)) u) x = y ^ 2 / r ^ 3 ∧
    deriv (fun v ↦ deriv (fun v' ↦ F (x, v')) v) y = x ^ 2 / r ^ 3 := by
  intro F r
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hpos.le
  have hdx {u : ℝ} (hu : 0 < u ^ 2 + y ^ 2) :
      HasDerivAt (fun w ↦ F (w, y)) (u / Real.sqrt (u ^ 2 + y ^ 2)) u := by
    have h1 : HasDerivAt (fun w : ℝ ↦ w ^ 2 + y ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const (y ^ 2)
    convert h1.sqrt hu.ne' using 1; field_simp [Real.sqrt_pos.mpr hu]
  have hdy {v : ℝ} (hv : 0 < x ^ 2 + v ^ 2) :
      HasDerivAt (fun w ↦ F (x, w)) (v / Real.sqrt (x ^ 2 + v ^ 2)) v := by
    have h1 : HasDerivAt (fun w : ℝ ↦ x ^ 2 + w ^ 2) (2 * v) v := by
      simpa using (hasDerivAt_pow 2 v).const_add (x ^ 2)
    convert h1.sqrt hv.ne' using 1; field_simp [Real.sqrt_pos.mpr hv]
  refine ⟨(hdx hpos).deriv, (hdy hpos).deriv, ?_, ?_⟩
  · have hev : (fun u ↦ deriv (fun u' ↦ F (u', y)) u) =ᶠ[𝓝 x] fun u ↦ u / F (u, y) := by
      have hop : IsOpen {u : ℝ | 0 < u ^ 2 + y ^ 2} :=
        isOpen_lt continuous_const ((continuous_id.pow 2).add continuous_const)
      filter_upwards [hop.mem_nhds hpos] with u hu; exact (hdx hu).deriv
    have hq : HasDerivAt (fun u ↦ u / F (u, y)) ((1 * r - x * (x / r)) / r ^ 2) x :=
      (hasDerivAt_id x).div (hdx hpos) hr.ne'
    rw [hev.deriv_eq, hq.deriv]; field_simp [hr.ne']; nlinarith
  · have hev : (fun v ↦ deriv (fun v' ↦ F (x, v')) v) =ᶠ[𝓝 y] fun v ↦ v / F (x, v) := by
      have hop : IsOpen {v : ℝ | 0 < x ^ 2 + v ^ 2} :=
        isOpen_lt continuous_const (continuous_const.add (continuous_id.pow 2))
      filter_upwards [hop.mem_nhds hpos] with v hv; exact (hdy hv).deriv
    have hq : HasDerivAt (fun v ↦ v / F (x, v)) ((1 * r - y * (y / r)) / r ^ 2) y :=
      (hasDerivAt_id y).div (hdy hpos) hr.ne'
    rw [hev.deriv_eq, hq.deriv]; field_simp [hr.ne']; nlinarith

private lemma ou_2d_never_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ i ω, Continuous (fun t ↦ W i t ω)) (hW_zero : ∀ i ω, W i 0 ω = 0) :
    let U0 := ornsteinUhlenbeckPathwise (1 / 2) 0 1 1 (W 0)
    let U1 := ornsteinUhlenbeckPathwise (1 / 2) 0 1 0 (W 1)
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < U0 t ω ^ 2 + U1 t ω ^ 2 := by
  classical
  intro U0 U1
  have hP := hW.isProbabilityMeasure
  have hU0_cont (ω : Ω) : Continuous (fun t ↦ U0 t ω) :=
    continuous_ornsteinUhlenbeckPathwise (1 / 2) 0 1 1 (hW_cont 0 ω)
  have hU1_cont (ω : Ω) : Continuous (fun t ↦ U1 t ω) :=
    continuous_ornsteinUhlenbeckPathwise (1 / 2) 0 1 0 (hW_cont 1 ω)
  have hU0_adap : StronglyAdapted ℱ U0 := stronglyAdapted_ornsteinUhlenbeckPathwise (1 / 2) 0 1 1
    (hW.coord_isFilteredPreBrownianReal 0).adapted.stronglyAdapted (hW_cont 0)
  have hU1_adap : StronglyAdapted ℱ U1 := stronglyAdapted_ornsteinUhlenbeckPathwise (1 / 2) 0 1 0
    (hW.coord_isFilteredPreBrownianReal 1).adapted.stronglyAdapted (hW_cont 1)
  have hU0_pred : IsStronglyPredictable ℱ U0 :=
    hU0_adap.isStronglyPredictable_of_continuous hU0_cont
  have hU1_pred : IsStronglyPredictable ℱ U1 :=
    hU1_adap.isStronglyPredictable_of_continuous hU1_cont
  have hU_sde (i : Fin 2) (x0 : ℝ) :
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ornsteinUhlenbeckPathwise (1 / 2) 0 1 x0 (W i) t ω =
          ornsteinUhlenbeckPathwise (1 / 2) 0 1 x0 (W i) 0 ω +
            (hW.coord_isFilteredPreBrownianReal i).localItoIntegral (fun _ _ ↦ (1 : ℝ)) t ω +
            ∫ s in Iic t,
              (-(1 / 2 : ℝ) * ornsteinUhlenbeckPathwise (1 / 2) 0 1 x0 (W i) s ω) ∂nnvolume := by
    filter_upwards [(hW.coord_isFilteredPreBrownianReal i).localItoIntegral_one_indist
      (.of_forall (hW_cont i))] with ω h1 t
    rw [show (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) = (1 : ℝ≥0 → Ω → ℝ) from rfl, h1 t,
      ornsteinUhlenbeckPathwise_zero]
    have heq := ornsteinUhlenbeckPathwise_eq_integral (1 / 2) 0 1 x0 (hW_cont i ω) t
    rw [hW_zero i ω, sub_zero, one_mul] at heq
    have hint : ∫ s in Iic t,
          (-(1 / 2 : ℝ) * ornsteinUhlenbeckPathwise (1 / 2) 0 1 x0 (W i) s ω) ∂nnvolume =
        -(1 / 2 : ℝ) * ∫ (s : ℝ) in (0 : ℝ)..(t : ℝ),
          ornsteinUhlenbeckPathwise (1 / 2) 0 1 x0 (W i) s.toNNReal ω := by
      rw [integral_const_mul]; congr 1
      exact integral_nnvolume_Iic_eq_intervalIntegral_witness t fun s ↦ by rw [Real.toNNReal_coe]
    simp only [sub_zero] at heq; linarith
  suffices hT : ∀ T : ℕ, P {ω | ∃ t ≤ (T : ℝ≥0), U0 t ω ^ 2 + U1 t ω ^ 2 = 0} = 0 by
    rw [ae_iff]; refine measure_mono_null (fun ω hω ↦ ?_) (measure_iUnion_null hT)
    push Not at hω; obtain ⟨t, ht⟩ := hω; obtain ⟨T, hle⟩ := exists_nat_ge (t : ℝ)
    exact mem_iUnion.mpr ⟨T, t, NNReal.coe_le_coe.mp hle,
      le_antisymm ht (add_nonneg (sq_nonneg _) (sq_nonneg _))⟩
  intro T
  let R2 : ℝ≥0 → Ω → ℝ := fun t ω ↦ U0 t ω ^ 2 + U1 t ω ^ 2
  have hR2_cont (ω : Ω) : Continuous (fun t ↦ R2 t ω) :=
    ((hU0_cont ω).pow 2).add ((hU1_cont ω).pow 2)
  have hR2_adap : Adapted ℱ R2 := fun t ↦
    (((hU0_adap t).pow 2).add ((hU1_adap t).pow 2)).measurable
  have hR2_pred : IsStronglyPredictable ℱ R2 := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hU0_pred.pow 2).add (hU1_pred.pow 2)
  have hR2_zero (ω : Ω) : R2 0 ω = 1 := by simp [R2, U0, U1]
  have hσ1 : LocallyBrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  have hb0 (ω : Ω) : IntegrableOn (fun s ↦ -(1 / 2 : ℝ) * U0 s ω) (Iic (T : ℝ≥0)) nnvolume :=
    integrableOn_Iic_of_continuous_w (continuous_const.mul (hU0_cont ω)) (T : ℝ≥0)
  have hb1 (ω : Ω) : IntegrableOn (fun s ↦ -(1 / 2 : ℝ) * U1 s ω) (Iic (T : ℝ≥0)) nnvolume :=
    integrableOn_Iic_of_continuous_w (continuous_const.mul (hU1_cont ω)) (T : ℝ≥0)
  have htail (M : ℝ) (hM : 2 ≤ M) :
      P {ω | hittingAfter R2 (Ici M) 0 ω ≤ (T : ℝ≥0)} ≤
        ENNReal.ofReal ((1 + 2 * (T : ℝ)) / M) := by
    let τM : Ω → WithTop ℝ≥0 := hittingAfter R2 (Ici M) 0
    have hτM_stop : IsStoppingTime ℱ τM :=
      hR2_adap.isStoppingTime_hittingAfter_of_isClosed hR2_cont isClosed_Ici 0
    have hR2_le (t : ℝ≥0) (ω : Ω) (ht : (t : WithTop ℝ≥0) ≤ τM ω) : R2 t ω ≤ M := by
      by_contra hgt; push Not at hgt
      have ht0 : (0 : ℝ≥0) < t := by
        by_contra h0; have : t = 0 := le_antisymm (not_lt.mp h0) zero_le
        subst this; rw [hR2_zero] at hgt; linarith
      have hivt := intermediate_value_Ioo ht0.le (hR2_cont ω).continuousOn
      rw [hR2_zero] at hivt
      obtain ⟨u, hu, hRu⟩ := hivt ⟨by linarith, hgt⟩
      exact not_lt_of_ge ht ((hittingAfter_le_of_mem zero_le
        (show R2 u ω ∈ Ici M from hRu.ge)).trans_lt (WithTop.coe_lt_coe.mpr hu.2))
    let G : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2 ^ 2
    have hG_dx (x y : ℝ) : deriv (fun u ↦ G (u, y)) x = 2 * x := by
      have h : HasDerivAt (fun u ↦ G (u, y)) (2 * x) x := by
        convert (hasDerivAt_pow 2 x).add_const (y ^ 2) using 1; ring
      exact h.deriv
    have hG_dy (x y : ℝ) : deriv (fun v ↦ G (x, v)) y = 2 * y := by
      have h : HasDerivAt (fun v ↦ G (x, v)) (2 * y) y := by
        convert (hasDerivAt_pow 2 y).const_add (x ^ 2) using 1; ring
      exact h.deriv
    have hG_dxx (x y : ℝ) : deriv (fun u ↦ deriv (fun u' ↦ G (u', y)) u) x = 2 := by
      rw [show (fun u ↦ deriv (fun u' ↦ G (u', y)) u) = fun u ↦ 2 * u from
        funext fun u ↦ hG_dx u y]
      simp
    have hG_dyy (x y : ℝ) : deriv (fun v ↦ deriv (fun v' ↦ G (x, v')) v) y = 2 := by
      rw [show (fun v ↦ deriv (fun v' ↦ G (x, v')) v) = fun v ↦ 2 * v from
        funext fun v ↦ hG_dy x v]
      simp
    have hito := hW.ito_formula_contDiff_twoDim_predictable (i := 0) (j := 1) (by decide)
      (.of_forall (hW_cont 0)) (.of_forall (hW_cont 1))
      ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))
      (T := (T : ℝ≥0)) hU0_pred (.of_forall hU0_cont) hU1_pred (.of_forall hU1_cont) hσ1 hσ1
      (.of_forall hb0) (.of_forall hb1)
      ((hU_sde 0 1).mono fun _ h t _ ↦ h t) ((hU_sde 1 0).mono fun _ h t _ ↦ h t)
    let H0 : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τM ω then 2 * U0 s ω else 0
    let H1 : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τM ω then 2 * U1 s ω else 0
    have hH0_pred : IsStronglyPredictable ℱ H0 := by
      have h0 : IsStronglyPredictable ℱ (fun s ω ↦ 2 * U0 s ω) := by
        let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; exact hU0_pred.const_mul 2
      exact IsStronglyPredictable.ite_le h0 hτM_stop
    have hH1_pred : IsStronglyPredictable ℱ H1 := by
      have h1 : IsStronglyPredictable ℱ (fun s ω ↦ 2 * U1 s ω) := by
        let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; exact hU1_pred.const_mul 2
      exact IsStronglyPredictable.ite_le h1 hτM_stop
    have hH0_bi : BrownianIntegrable ℱ P H0 :=
      brownianIntegrable_of_abs_le (C := 2 * Real.sqrt M) hH0_pred fun s ω ↦ by
        dsimp only [H0]; split_ifs with h
        · rw [abs_mul, abs_of_nonneg zero_le_two]
          exact mul_le_mul_of_nonneg_left (by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt
              ((le_add_of_nonneg_right (sq_nonneg (U1 s ω))).trans (hR2_le s ω h))) zero_le_two
        · rw [abs_zero]; exact mul_nonneg zero_le_two (Real.sqrt_nonneg M)
    have hH1_bi : BrownianIntegrable ℱ P H1 :=
      brownianIntegrable_of_abs_le (C := 2 * Real.sqrt M) hH1_pred fun s ω ↦ by
        dsimp only [H1]; split_ifs with h
        · rw [abs_mul, abs_of_nonneg zero_le_two]
          exact mul_le_mul_of_nonneg_left (by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt
              ((le_add_of_nonneg_left (sq_nonneg (U0 s ω))).trans (hR2_le s ω h))) zero_le_two
        · rw [abs_zero]; exact mul_nonneg zero_le_two (Real.sqrt_nonneg M)
    have hloc0 : LocallyBrownianIntegrable ℱ P
        (fun s ω ↦ deriv (fun u ↦ G (u, U1 s ω)) (U0 s ω) * 1) := by
      simp_rw [hG_dx, mul_one]
      exact locallyBrownianIntegrable_of_continuous_w
        (by let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; exact hU0_pred.const_mul 2)
        (.of_forall fun ω ↦ continuous_const.mul (hU0_cont ω))
    have hloc1 : LocallyBrownianIntegrable ℱ P
        (fun s ω ↦ deriv (fun v ↦ G (U0 s ω, v)) (U1 s ω) * 1) := by
      simp_rw [hG_dy, mul_one]
      exact locallyBrownianIntegrable_of_continuous_w
        (by let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; exact hU1_pred.const_mul 2)
        (.of_forall fun ω ↦ continuous_const.mul (hU1_cont ω))
    have hstop0 := (hW.coord_isFilteredPreBrownianReal
      0).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
      (.of_forall (hW_cont 0)) hloc0 hτM_stop (by simpa only [hG_dx, mul_one] using hH0_bi)
    have hstop1 := (hW.coord_isFilteredPreBrownianReal
      1).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
      (.of_forall (hW_cont 1)) hloc1 hτM_stop (by simpa only [hG_dy, mul_one] using hH1_bi)
    have hpt : stoppedProcess R2 τM (T : ℝ≥0) ≤ᵐ[P] fun ω ↦
        1 + (hW.coord_isFilteredPreBrownianReal 0).itoIntegral H0 (T : ℝ≥0) ω +
        (hW.coord_isFilteredPreBrownianReal 1).itoIntegral H1 (T : ℝ≥0) ω + 2 * (T : ℝ) := by
      filter_upwards [hito, hstop0, hstop1] with ω hitoω hs0 hs1
      have hmin_le : (min ((T : ℝ≥0) : WithTop ℝ≥0) (τM ω)).untopA ≤ (T : ℝ≥0) := by
        cases hτ : τM ω with
        | top => rw [min_eq_left le_top]; rfl
        | coe r => rw [← WithTop.coe_min]; exact min_le_left _ _
      have heq := hitoω _ hmin_le
      have h0 : (hW.coord_isFilteredPreBrownianReal 0).localItoIntegral
          (fun s ω' ↦ deriv (fun u ↦ G (u, U1 s ω')) (U0 s ω') * 1)
          (min ((T : ℝ≥0) : WithTop ℝ≥0) (τM ω)).untopA ω =
          (hW.coord_isFilteredPreBrownianReal 0).itoIntegral H0 (T : ℝ≥0) ω := by
        simpa only [stoppedProcess, hG_dx, mul_one] using hs0 (T : ℝ≥0)
      have h1 : (hW.coord_isFilteredPreBrownianReal 1).localItoIntegral
          (fun s ω' ↦ deriv (fun v ↦ G (U0 s ω', v)) (U1 s ω') * 1)
          (min ((T : ℝ≥0) : WithTop ℝ≥0) (τM ω)).untopA ω =
          (hW.coord_isFilteredPreBrownianReal 1).itoIntegral H1 (T : ℝ≥0) ω := by
        simpa only [stoppedProcess, hG_dy, mul_one] using hs1 (T : ℝ≥0)
      rw [h0, h1] at heq
      have hdrift : ∫ s in Iic (min ((T : ℝ≥0) : WithTop ℝ≥0) (τM ω)).untopA,
          (deriv (fun u ↦ G (u, U1 s ω)) (U0 s ω) * (-(1 / 2 : ℝ) * U0 s ω) +
            deriv (fun v ↦ G (U0 s ω, v)) (U1 s ω) * (-(1 / 2 : ℝ) * U1 s ω) +
            1 / 2 * deriv (fun u ↦ deriv (fun u' ↦ G (u', U1 s ω)) u) (U0 s ω) * 1 ^ 2 +
            1 / 2 * deriv (fun v ↦ deriv (fun v' ↦ G (U0 s ω, v')) v) (U1 s ω) * 1 ^ 2)
          ∂nnvolume ≤ 2 * (T : ℝ) := by
        have hcongr : ∫ s in Iic (min ((T : ℝ≥0) : WithTop ℝ≥0) (τM ω)).untopA,
            (deriv (fun u ↦ G (u, U1 s ω)) (U0 s ω) * (-(1 / 2 : ℝ) * U0 s ω) +
              deriv (fun v ↦ G (U0 s ω, v)) (U1 s ω) * (-(1 / 2 : ℝ) * U1 s ω) +
              1 / 2 * deriv (fun u ↦ deriv (fun u' ↦ G (u', U1 s ω)) u) (U0 s ω) * 1 ^ 2 +
              1 / 2 * deriv (fun v ↦ deriv (fun v' ↦ G (U0 s ω, v')) v) (U1 s ω) * 1 ^ 2)
            ∂nnvolume =
            ∫ s in Iic (min ((T : ℝ≥0) : WithTop ℝ≥0) (τM ω)).untopA, (2 - R2 s ω) ∂nnvolume :=
          setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
            rw [hG_dx, hG_dy, hG_dxx, hG_dyy]; dsimp only [R2]; ring
        rw [hcongr]
        have hle := setIntegral_mono_on
          (integrableOn_Iic_of_continuous_w
            ((continuous_const (y := (2 : ℝ))).sub (hR2_cont ω))
            (min ((T : ℝ≥0) : WithTop ℝ≥0) (τM ω)).untopA)
          (integrableOn_Iic_of_continuous_w (continuous_const (y := (2 : ℝ)))
            (min ((T : ℝ≥0) : WithTop ℝ≥0) (τM ω)).untopA)
          measurableSet_Iic fun s _ ↦ by
            change 2 - R2 s ω ≤ 2
            dsimp only [R2]; nlinarith [sq_nonneg (U0 s ω), sq_nonneg (U1 s ω)]
        rw [setIntegral_const, Measure.real, nnvolume_Iic, ENNReal.coe_toReal, smul_eq_mul] at hle
        exact hle.trans (by
          have : ((min ((T : ℝ≥0) : WithTop ℝ≥0) (τM ω)).untopA : ℝ) ≤ (T : ℝ) := by
            exact_mod_cast hmin_le
          linarith)
      have hG0 : G (U0 0 ω, U1 0 ω) = 1 := hR2_zero ω
      change G (U0 _ ω, U1 _ ω) ≤ _; linarith
    have hR2_stop_le (ω : Ω) : stoppedProcess R2 τM (T : ℝ≥0) ω ≤ M := hR2_le _ ω (by
      cases hτ : τM ω with
      | top => exact le_top
      | coe r => rw [← WithTop.coe_min]; exact WithTop.coe_le_coe.mpr (min_le_right _ _))
    have hR2_stop_int : Integrable (stoppedProcess R2 τM (T : ℝ≥0)) P :=
      Integrable.of_bound (hR2_pred.isStronglyProgressive.stronglyMeasurable_stoppedProcess
        hτM_stop (T : ℝ≥0)).aestronglyMeasurable M (.of_forall fun ω ↦ by
          change ‖R2 _ ω‖ ≤ M
          rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
          exact hR2_stop_le ω)
    have hI0_int := ((hW.coord_isFilteredPreBrownianReal 0).martingale_itoIntegral
      (.of_forall (hW_cont 0)) hH0_bi).integrable (T : ℝ≥0)
    have hI1_int := ((hW.coord_isFilteredPreBrownianReal 1).martingale_itoIntegral
      (.of_forall (hW_cont 1)) hH1_bi).integrable (T : ℝ≥0)
    have hE_le : ∫ ω, stoppedProcess R2 τM (T : ℝ≥0) ω ∂P ≤ 1 + 2 * (T : ℝ) := by
      have h10 : Integrable (fun ω ↦
          1 + (hW.coord_isFilteredPreBrownianReal 0).itoIntegral H0 (T : ℝ≥0) ω) P :=
        (integrable_const (1 : ℝ)).add hI0_int
      have h101 : Integrable (fun ω ↦
          1 + (hW.coord_isFilteredPreBrownianReal 0).itoIntegral H0 (T : ℝ≥0) ω +
          (hW.coord_isFilteredPreBrownianReal 1).itoIntegral H1 (T : ℝ≥0) ω) P := h10.add hI1_int
      have hm := integral_mono_ae hR2_stop_int (h101.add (integrable_const (2 * (T : ℝ)))) hpt
      have hI0_zero :
          ∫ ω, (hW.coord_isFilteredPreBrownianReal 0).itoIntegral H0 (T : ℝ≥0) ω ∂P = 0 :=
        (hW.coord_isFilteredPreBrownianReal 0).integral_itoIntegral_eq_zero
          (.of_forall (hW_cont 0)) hH0_bi (T : ℝ≥0)
      have hI1_zero :
          ∫ ω, (hW.coord_isFilteredPreBrownianReal 1).itoIntegral H1 (T : ℝ≥0) ω ∂P = 0 :=
        (hW.coord_isFilteredPreBrownianReal 1).integral_itoIntegral_eq_zero
          (.of_forall (hW_cont 1)) hH1_bi (T : ℝ≥0)
      have h_rhs : ∫ ω, (1 + (hW.coord_isFilteredPreBrownianReal 0).itoIntegral H0 (T : ℝ≥0) ω +
          (hW.coord_isFilteredPreBrownianReal 1).itoIntegral H1 (T : ℝ≥0) ω + 2 * (T : ℝ)) ∂P =
          1 + 2 * (T : ℝ) := by
        rw [integral_add h101 (integrable_const _), integral_add h10 hI1_int,
          integral_add (integrable_const (1 : ℝ)) hI0_int,
          hI0_zero, hI1_zero, integral_const, integral_const, probReal_univ, one_smul, one_smul]
        ring
      exact hm.trans_eq h_rhs
    have hsub : {ω | τM ω ≤ (T : ℝ≥0)} ⊆
        {ω | ENNReal.ofReal M ≤ ENNReal.ofReal (stoppedProcess R2 τM (T : ℝ≥0) ω)} := by
      intro ω hω; apply ENNReal.ofReal_le_ofReal
      obtain ⟨u, hu_eq, _, hu_mem⟩ := isClosed_Ici.exists_hittingAfter_eq (hR2_cont ω)
        (ne_top_of_le_ne_top WithTop.coe_ne_top hω)
      have hmin : (min ((T : ℝ≥0) : WithTop ℝ≥0) (τM ω)).untopA = u := by
        change (min ((T : ℝ≥0) : WithTop ℝ≥0) (hittingAfter R2 (Ici M) 0 ω)).untopA = u
        rw [hu_eq, ← WithTop.coe_min, min_eq_right (WithTop.coe_le_coe.mp (hu_eq ▸ hω))]; rfl
      change M ≤ R2 (min ((T : ℝ≥0) : WithTop ℝ≥0) (τM ω)).untopA ω
      rw [hmin]; exact hu_mem
    have hmark := mul_meas_ge_le_lintegral₀ (μ := P) hR2_stop_int.aemeasurable.ennreal_ofReal
      (ENNReal.ofReal M)
    rw [← ofReal_integral_eq_lintegral_ofReal hR2_stop_int
      (.of_forall fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))] at hmark
    have hMpos : 0 < M := by linarith
    have hmul := mul_le_mul' (le_refl (ENNReal.ofReal M)⁻¹)
      ((mul_le_mul' (le_refl _) (measure_mono hsub)).trans hmark)
    rw [← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hMpos).ne' ENNReal.ofReal_ne_top,
      one_mul, ← ENNReal.ofReal_inv_of_pos hMpos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hMpos.le)] at hmul
    exact hmul.trans (ENNReal.ofReal_le_ofReal (by
      rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right hE_le hMpos.le))
  have hbound (M : ℝ) (hM : 2 ≤ M) (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
      P {ω | ∃ t ≤ (T : ℝ≥0), R2 t ω = 0} ≤
        ENNReal.ofReal (((T : ℝ) + Real.log (M + ε ^ 2)) / (-Real.log (2 * ε ^ 2))) +
          ENNReal.ofReal ((1 + 2 * (T : ℝ)) / M) := by
    let τM : Ω → WithTop ℝ≥0 := hittingAfter R2 (Ici M) 0
    let τε : Ω → WithTop ℝ≥0 := hittingAfter R2 (Iic (ε ^ 2)) 0
    let τ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τε ω) (τM ω)
    have hτM_stop : IsStoppingTime ℱ τM :=
      hR2_adap.isStoppingTime_hittingAfter_of_isClosed hR2_cont isClosed_Ici 0
    have hτε_stop : IsStoppingTime ℱ τε :=
      hR2_adap.isStoppingTime_hittingAfter_of_isClosed hR2_cont isClosed_Iic 0
    have hτ_stop : IsStoppingTime ℱ τ := hτε_stop.min hτM_stop
    have hR2_le_M (t : ℝ≥0) (ω : Ω) (ht : (t : WithTop ℝ≥0) ≤ τ ω) : R2 t ω ≤ M := by
      have htM : (t : WithTop ℝ≥0) ≤ τM ω := ht.trans (min_le_right _ _)
      by_contra hgt; push Not at hgt
      have ht0 : (0 : ℝ≥0) < t := by
        by_contra h0; have : t = 0 := le_antisymm (not_lt.mp h0) zero_le
        subst this; rw [hR2_zero] at hgt; linarith
      have hivt := intermediate_value_Ioo ht0.le (hR2_cont ω).continuousOn
      rw [hR2_zero] at hivt
      obtain ⟨u, hu, hRu⟩ := hivt ⟨by linarith, hgt⟩
      exact not_lt_of_ge htM ((hittingAfter_le_of_mem zero_le
        (show R2 u ω ∈ Ici M from hRu.ge)).trans_lt (WithTop.coe_lt_coe.mpr hu.2))
    let F : ℝ × ℝ → ℝ := fun p ↦ -Real.log (p.1 ^ 2 + p.2 ^ 2 + ε ^ 2)
    have hF_cd : ContDiff ℝ 2 F :=
      ((((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).add contDiff_const).log
        fun _ ↦ by positivity).neg
    have hito := hW.ito_formula_contDiff_twoDim_predictable (i := 0) (j := 1) (by decide)
      (.of_forall (hW_cont 0)) (.of_forall (hW_cont 1)) hF_cd (T := (T : ℝ≥0))
      hU0_pred (.of_forall hU0_cont) hU1_pred (.of_forall hU1_cont) hσ1 hσ1
      (.of_forall hb0) (.of_forall hb1)
      ((hU_sde 0 1).mono fun _ h t _ ↦ h t) ((hU_sde 1 0).mono fun _ h t _ ↦ h t)
    have h2x_le (x y : ℝ) : |(-2 * x) / (x ^ 2 + y ^ 2 + ε ^ 2)| ≤ 1 / ε := by
      have hr2 : 0 < x ^ 2 + y ^ 2 + ε ^ 2 := by positivity
      rw [abs_div, abs_of_pos hr2, div_le_div_iff₀ hr2 hε]
      have : |(-2 : ℝ) * x| = 2 * |x| := by rw [abs_mul]; norm_num
      rw [this, one_mul]
      nlinarith [sq_nonneg (|x| - ε), sq_abs x, sq_nonneg y]
    have h2y_le (x y : ℝ) : |(-2 * y) / (x ^ 2 + y ^ 2 + ε ^ 2)| ≤ 1 / ε := by
      simpa only [add_comm (x ^ 2) (y ^ 2)] using h2x_le y x
    let K0 : ℝ≥0 → Ω → ℝ := fun s ω ↦ -2 * U0 s ω / (R2 s ω + ε ^ 2)
    let K1 : ℝ≥0 → Ω → ℝ := fun s ω ↦ -2 * U1 s ω / (R2 s ω + ε ^ 2)
    have hR2_eps_pred : IsStronglyPredictable ℱ (fun s ω ↦ R2 s ω + ε ^ 2) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact StronglyMeasurable.add hR2_pred stronglyMeasurable_const
    have hK0_bi : BrownianIntegrable ℱ P K0 := brownianIntegrable_of_abs_le (C := 1 / ε)
      (by let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
          exact (hU0_pred.const_mul (-2)).div hR2_eps_pred)
      fun s ω ↦ h2x_le (U0 s ω) (U1 s ω)
    have hK1_bi : BrownianIntegrable ℱ P K1 := brownianIntegrable_of_abs_le (C := 1 / ε)
      (by let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
          exact (hU1_pred.const_mul (-2)).div hR2_eps_pred)
      fun s ω ↦ h2y_le (U0 s ω) (U1 s ω)
    let K0τ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then K0 s ω else 0
    let K1τ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then K1 s ω else 0
    have hK0τ_bi : BrownianIntegrable ℱ P K0τ := brownianIntegrable_of_abs_le (C := 1 / ε)
      (IsStronglyPredictable.ite_le hK0_bi.isStronglyPredictable hτ_stop) fun s ω ↦ by
        dsimp only [K0τ]; split_ifs
        · exact h2x_le (U0 s ω) (U1 s ω)
        · rw [abs_zero]; positivity
    have hK1τ_bi : BrownianIntegrable ℱ P K1τ := brownianIntegrable_of_abs_le (C := 1 / ε)
      (IsStronglyPredictable.ite_le hK1_bi.isStronglyPredictable hτ_stop) fun s ω ↦ by
        dsimp only [K1τ]; split_ifs
        · exact h2y_le (U0 s ω) (U1 s ω)
        · rw [abs_zero]; positivity
    have hK0_eq : (fun s ω ↦ deriv (fun u ↦ F (u, U1 s ω)) (U0 s ω) * 1) = K0 := by
      ext s ω; rw [mul_one]; exact (deriv_neg_log_add_sq_witness hε (U0 s ω) (U1 s ω)).1
    have hK1_eq : (fun s ω ↦ deriv (fun v ↦ F (U0 s ω, v)) (U1 s ω) * 1) = K1 := by
      ext s ω; rw [mul_one]; exact (deriv_neg_log_add_sq_witness hε (U0 s ω) (U1 s ω)).2.1
    have hstop0 := (hW.coord_isFilteredPreBrownianReal
      0).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
      (.of_forall (hW_cont 0)) (hK0_eq.symm ▸ hK0_bi.locallyBrownianIntegrable) hτ_stop (by
        have heq : (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then
            deriv (fun u ↦ F (u, U1 s ω)) (U0 s ω) * 1 else 0) = K0τ := by
          ext s ω; dsimp only [K0τ]; split_ifs <;> [rw [mul_one]; rfl]
          exact (deriv_neg_log_add_sq_witness hε (U0 s ω) (U1 s ω)).1
        rw [heq]; exact hK0τ_bi)
    have hstop1 := (hW.coord_isFilteredPreBrownianReal
      1).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
      (.of_forall (hW_cont 1)) (hK1_eq.symm ▸ hK1_bi.locallyBrownianIntegrable) hτ_stop (by
        have heq : (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then
            deriv (fun v ↦ F (U0 s ω, v)) (U1 s ω) * 1 else 0) = K1τ := by
          ext s ω; dsimp only [K1τ]; split_ifs <;> [rw [mul_one]; rfl]
          exact (deriv_neg_log_add_sq_witness hε (U0 s ω) (U1 s ω)).2.1
        rw [heq]; exact hK1τ_bi)
    let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ F (U0 t ω, U1 t ω)
    have hZ_pred : IsStronglyPredictable ℱ Z := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (Real.measurable_log.comp hR2_eps_pred.measurable).stronglyMeasurable.neg
    have hZ_stop_int : Integrable (stoppedProcess Z τ (T : ℝ≥0)) P := by
      have hsm := hZ_pred.isStronglyProgressive.stronglyMeasurable_stoppedProcess hτ_stop (T : ℝ≥0)
      refine Integrable.of_bound hsm.aestronglyMeasurable
        (max (Real.log (M + ε ^ 2)) (-Real.log (ε ^ 2))) (.of_forall fun ω ↦ ?_)
      change |-Real.log (R2 (min ((T : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA ω + ε ^ 2)| ≤ _
      have hr_lo : ε ^ 2 ≤ R2 (min ((T : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA ω + ε ^ 2 :=
        le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hr_hi : R2 (min ((T : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA ω + ε ^ 2 ≤ M + ε ^ 2 := by
        have hle := hR2_le_M (min ((T : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA ω (by
          cases hτ : τ ω with
          | top => exact le_top
          | coe r => rw [← WithTop.coe_min]; exact WithTop.coe_le_coe.mpr (min_le_right _ _))
        linarith
      have hlog_lo : Real.log (ε ^ 2) ≤ Real.log (R2 _ ω + ε ^ 2) :=
        Real.log_le_log (sq_pos_of_pos hε) hr_lo
      have hlog_hi : Real.log (R2 _ ω + ε ^ 2) ≤ Real.log (M + ε ^ 2) :=
        Real.log_le_log (by positivity) hr_hi
      rw [abs_neg, abs_le]
      constructor <;> linarith [le_max_left (Real.log (M + ε ^ 2)) (-Real.log (ε ^ 2)),
        le_max_right (Real.log (M + ε ^ 2)) (-Real.log (ε ^ 2))]
    have hptF : stoppedProcess Z τ (T : ℝ≥0) ≤ᵐ[P] fun ω ↦
        (hW.coord_isFilteredPreBrownianReal 0).itoIntegral K0τ (T : ℝ≥0) ω +
        (hW.coord_isFilteredPreBrownianReal 1).itoIntegral K1τ (T : ℝ≥0) ω + (T : ℝ) := by
      filter_upwards [hito, hstop0, hstop1] with ω hitoω hs0 hs1
      have hmin_le : (min ((T : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA ≤ (T : ℝ≥0) := by
        cases hτ : τ ω with
        | top => rw [min_eq_left le_top]; rfl
        | coe r => rw [← WithTop.coe_min]; exact min_le_left _ _
      have heq := hitoω _ hmin_le
      have h0 : (hW.coord_isFilteredPreBrownianReal 0).localItoIntegral
          (fun s ω' ↦ deriv (fun u ↦ F (u, U1 s ω')) (U0 s ω') * 1)
          (min ((T : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA ω =
          (hW.coord_isFilteredPreBrownianReal 0).itoIntegral K0τ (T : ℝ≥0) ω := by
        have h := hs0 (T : ℝ≥0)
        rw [show (fun (t : ℝ≥0) ω' ↦ if (t : WithTop ℝ≥0) ≤ τ ω' then
            deriv (fun u ↦ F (u, U1 t ω')) (U0 t ω') * 1 else 0) = K0τ from by
          ext s ω'; dsimp only [K0τ]; split_ifs <;> [rw [mul_one]; rfl]
          exact (deriv_neg_log_add_sq_witness hε (U0 s ω') (U1 s ω')).1] at h
        exact h
      have h1 : (hW.coord_isFilteredPreBrownianReal 1).localItoIntegral
          (fun s ω' ↦ deriv (fun v ↦ F (U0 s ω', v)) (U1 s ω') * 1)
          (min ((T : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA ω =
          (hW.coord_isFilteredPreBrownianReal 1).itoIntegral K1τ (T : ℝ≥0) ω := by
        have h := hs1 (T : ℝ≥0)
        rw [show (fun (t : ℝ≥0) ω' ↦ if (t : WithTop ℝ≥0) ≤ τ ω' then
            deriv (fun v ↦ F (U0 t ω', v)) (U1 t ω') * 1 else 0) = K1τ from by
          ext s ω'; dsimp only [K1τ]; split_ifs <;> [rw [mul_one]; rfl]
          exact (deriv_neg_log_add_sq_witness hε (U0 s ω') (U1 s ω')).2.1] at h
        exact h
      rw [h0, h1] at heq
      have hF0 : F (U0 0 ω, U1 0 ω) ≤ 0 := by
        dsimp only [F]; rw [show U0 0 ω ^ 2 + U1 0 ω ^ 2 = 1 from hR2_zero ω]
        have : 0 ≤ Real.log (1 + ε ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg ε])
        linarith
      have hdrift : ∫ s in Iic (min ((T : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA,
          (deriv (fun u ↦ F (u, U1 s ω)) (U0 s ω) * (-(1 / 2 : ℝ) * U0 s ω) +
            deriv (fun v ↦ F (U0 s ω, v)) (U1 s ω) * (-(1 / 2 : ℝ) * U1 s ω) +
            1 / 2 * deriv (fun u ↦ deriv (fun u' ↦ F (u', U1 s ω)) u) (U0 s ω) * 1 ^ 2 +
            1 / 2 * deriv (fun v ↦ deriv (fun v' ↦ F (U0 s ω, v')) v) (U1 s ω) * 1 ^ 2)
          ∂nnvolume ≤ (T : ℝ) := by
        have hcongr : ∫ s in Iic (min ((T : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA,
            (deriv (fun u ↦ F (u, U1 s ω)) (U0 s ω) * (-(1 / 2 : ℝ) * U0 s ω) +
              deriv (fun v ↦ F (U0 s ω, v)) (U1 s ω) * (-(1 / 2 : ℝ) * U1 s ω) +
              1 / 2 * deriv (fun u ↦ deriv (fun u' ↦ F (u', U1 s ω)) u) (U0 s ω) * 1 ^ 2 +
              1 / 2 * deriv (fun v ↦ deriv (fun v' ↦ F (U0 s ω, v')) v) (U1 s ω) * 1 ^ 2)
            ∂nnvolume =
            ∫ s in Iic (min ((T : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA,
              (R2 s ω / (R2 s ω + ε ^ 2) - 2 * ε ^ 2 / (R2 s ω + ε ^ 2) ^ 2) ∂nnvolume :=
          setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
            obtain ⟨h1, h2, h3, h4⟩ := deriv_neg_log_add_sq_witness hε (U0 s ω) (U1 s ω)
            rw [h1, h2, h3, h4]
            have hr2 : 0 < R2 s ω + ε ^ 2 := by dsimp only [R2]; positivity
            dsimp only [R2] at hr2 ⊢; field_simp [hr2.ne']; ring
        rw [hcongr]
        have hcont_dr : Continuous
            (fun s ↦ R2 s ω / (R2 s ω + ε ^ 2) - 2 * ε ^ 2 / (R2 s ω + ε ^ 2) ^ 2) :=
          ((hR2_cont ω).div ((hR2_cont ω).add continuous_const) fun s ↦ by
            have : 0 < R2 s ω + ε ^ 2 := by dsimp only [R2]; positivity
            exact this.ne').sub
          (continuous_const.div (((hR2_cont ω).add continuous_const).pow 2) fun s ↦ by
            have : 0 < (R2 s ω + ε ^ 2) ^ 2 := by dsimp only [R2]; positivity
            exact this.ne')
        have hle := setIntegral_mono_on
          (integrableOn_Iic_of_continuous_w hcont_dr
            (min ((T : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA)
          (integrableOn_Iic_of_continuous_w (continuous_const (y := (1 : ℝ)))
            (min ((T : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA)
          measurableSet_Iic fun s _ ↦ by
            have hr2 : 0 < R2 s ω + ε ^ 2 := by dsimp only [R2]; positivity
            have h1 : R2 s ω / (R2 s ω + ε ^ 2) ≤ 1 := by
              rw [div_le_one hr2]; linarith [sq_nonneg ε]
            have h2 : 0 ≤ 2 * ε ^ 2 / (R2 s ω + ε ^ 2) ^ 2 := by positivity
            linarith
        rw [setIntegral_const, Measure.real, nnvolume_Iic, ENNReal.coe_toReal, smul_eq_mul,
          mul_one] at hle
        exact hle.trans (by exact_mod_cast hmin_le)
      change Z _ ω ≤ _; dsimp only [Z]; linarith
    have hEZ_le : ∫ ω, stoppedProcess Z τ (T : ℝ≥0) ω ∂P ≤ (T : ℝ) := by
      have h0i := ((hW.coord_isFilteredPreBrownianReal 0).martingale_itoIntegral
        (.of_forall (hW_cont 0)) hK0τ_bi).integrable (T : ℝ≥0)
      have h1i := ((hW.coord_isFilteredPreBrownianReal 1).martingale_itoIntegral
        (.of_forall (hW_cont 1)) hK1τ_bi).integrable (T : ℝ≥0)
      have h01i : Integrable (fun ω ↦
          (hW.coord_isFilteredPreBrownianReal 0).itoIntegral K0τ (T : ℝ≥0) ω +
          (hW.coord_isFilteredPreBrownianReal 1).itoIntegral K1τ (T : ℝ≥0) ω) P := h0i.add h1i
      have hm := integral_mono_ae hZ_stop_int (h01i.add (integrable_const (T : ℝ))) hptF
      have h0z := (hW.coord_isFilteredPreBrownianReal 0).integral_itoIntegral_eq_zero
        (.of_forall (hW_cont 0)) hK0τ_bi (T : ℝ≥0)
      have h1z := (hW.coord_isFilteredPreBrownianReal 1).integral_itoIntegral_eq_zero
        (.of_forall (hW_cont 1)) hK1τ_bi (T : ℝ≥0)
      have hrhs : ∫ ω, ((hW.coord_isFilteredPreBrownianReal 0).itoIntegral K0τ (T : ℝ≥0) ω +
          (hW.coord_isFilteredPreBrownianReal 1).itoIntegral K1τ (T : ℝ≥0) ω + (T : ℝ)) ∂P =
          (T : ℝ) := by
        rw [integral_add h01i (integrable_const _), integral_add h0i h1i,
          h0z, h1z, integral_const, probReal_univ, one_smul]; ring
      exact hm.trans_eq hrhs
    let A : Set Ω := {ω | τε ω ≤ (T : ℝ≥0)} \ {ω | τM ω ≤ (T : ℝ≥0)}
    have hlog_pos : 0 < -Real.log (2 * ε ^ 2) := by
      rw [neg_pos]; exact Real.log_neg (by positivity) (by nlinarith)
    have hlogM_nn : 0 ≤ Real.log (M + ε ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg ε])
    have hZ_shift_nn (ω : Ω) : 0 ≤ stoppedProcess Z τ (T : ℝ≥0) ω + Real.log (M + ε ^ 2) := by
      change 0 ≤ -Real.log (R2 (min ((T : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA ω + ε ^ 2) +
        Real.log (M + ε ^ 2)
      have hle := hR2_le_M (min ((T : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA ω (by
        cases hτ : τ ω with
        | top => exact le_top
        | coe r => rw [← WithTop.coe_min]; exact WithTop.coe_le_coe.mpr (min_le_right _ _))
      linarith [Real.log_le_log (show 0 < R2 _ ω + ε ^ 2 by dsimp only [R2]; positivity)
        (by linarith : R2 _ ω + ε ^ 2 ≤ M + ε ^ 2)]
    have hA_sub : A ⊆ {ω | ENNReal.ofReal (-Real.log (2 * ε ^ 2)) ≤
        ENNReal.ofReal (stoppedProcess Z τ (T : ℝ≥0) ω + Real.log (M + ε ^ 2))} := by
      intro ω ⟨hωε, hωM⟩
      apply ENNReal.ofReal_le_ofReal
      have hlt : τε ω < τM ω := lt_of_le_of_lt hωε (lt_of_not_ge hωM)
      obtain ⟨u, hu_eq, _, hu_mem⟩ := isClosed_Iic.exists_hittingAfter_eq (hR2_cont ω)
        (ne_top_of_le_ne_top WithTop.coe_ne_top hωε)
      have hτε_eq : τε ω = u := hu_eq
      have hτ_eq : τ ω = u := by dsimp only [τ]; rw [min_eq_left hlt.le, hτε_eq]
      have hmin : (min ((T : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA = u := by
        rw [hτ_eq, ← WithTop.coe_min, min_eq_right (WithTop.coe_le_coe.mp (hτε_eq ▸ hωε))]; rfl
      change -Real.log (2 * ε ^ 2) ≤
        -Real.log (R2 (min ((T : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA ω + ε ^ 2) +
          Real.log (M + ε ^ 2)
      rw [hmin]
      have hRu : R2 u ω ≤ ε ^ 2 := hu_mem
      have hlog_le := Real.log_le_log (show 0 < R2 u ω + ε ^ 2 by dsimp only [R2]; positivity)
        (show R2 u ω + ε ^ 2 ≤ 2 * ε ^ 2 by linarith)
      linarith
    have hPA_le :
        P A ≤ ENNReal.ofReal (((T : ℝ) + Real.log (M + ε ^ 2)) / (-Real.log (2 * ε ^ 2))) := by
      have hint_s : Integrable (fun ω ↦ stoppedProcess Z τ (T : ℝ≥0) ω + Real.log (M + ε ^ 2)) P :=
        hZ_stop_int.add (integrable_const (Real.log (M + ε ^ 2)))
      have hmark := mul_meas_ge_le_lintegral₀ (μ := P) hint_s.aemeasurable.ennreal_ofReal
        (ENNReal.ofReal (-Real.log (2 * ε ^ 2)))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_s (.of_forall hZ_shift_nn),
        integral_add hZ_stop_int (integrable_const _), integral_const, probReal_univ, one_smul]
        at hmark
      have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (-Real.log (2 * ε ^ 2)))⁻¹)
        ((mul_le_mul' (le_refl _) (measure_mono hA_sub)).trans hmark)
      rw [← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hlog_pos).ne' ENNReal.ofReal_ne_top,
        one_mul, ← ENNReal.ofReal_inv_of_pos hlog_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hlog_pos.le)] at hmul
      exact hmul.trans (ENNReal.ofReal_le_ofReal (by
        rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le))
    have hzero_sub : {ω | ∃ t ≤ (T : ℝ≥0), R2 t ω = 0} ⊆ A ∪ {ω | τM ω ≤ (T : ℝ≥0)} := by
      rintro ω ⟨t, ht, h0⟩
      have hτε_le : τε ω ≤ (T : ℝ≥0) :=
        (hittingAfter_le_of_mem zero_le
          (show R2 t ω ≤ ε ^ 2 by rw [h0]; positivity)).trans (WithTop.coe_le_coe.mpr ht)
      by_cases hMω : τM ω ≤ (T : ℝ≥0)
      · exact Or.inr hMω
      · exact Or.inl ⟨hτε_le, hMω⟩
    exact (measure_mono hzero_sub).trans ((measure_union_le _ _).trans
      (add_le_add hPA_le (htail M hM)))
  have hle_tail (M : ℝ) (hM : 2 ≤ M) :
      P {ω | ∃ t ≤ (T : ℝ≥0), R2 t ω = 0} ≤ ENNReal.ofReal ((1 + 2 * (T : ℝ)) / M) := by
    have hlim : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (((T : ℝ) + Real.log (M + (1 / ((n : ℝ) + 3)) ^ 2)) /
          (-Real.log (2 * (1 / ((n : ℝ) + 3)) ^ 2))) +
        ENNReal.ofReal ((1 + 2 * (T : ℝ)) / M)) atTop
        (𝓝 (ENNReal.ofReal ((1 + 2 * (T : ℝ)) / M))) := by
      have hnum : Tendsto (fun n : ℕ ↦ (T : ℝ) + Real.log (M + (1 / ((n : ℝ) + 3)) ^ 2)) atTop
          (𝓝 ((T : ℝ) + Real.log M)) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr fun n ↦ by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]; ring
        have hsq : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 3)) ^ 2) atTop (𝓝 0) := by
          simpa using h1.pow 2
        have hM_pos : M ≠ 0 := by linarith
        have hadd : Tendsto (fun n : ℕ ↦ M + (1 / ((n : ℝ) + 3)) ^ 2) atTop (𝓝 M) := by
          simpa using tendsto_const_nhds.add hsq
        exact tendsto_const_nhds.add ((Real.continuousAt_log hM_pos).tendsto.comp hadd)
      have hden : Tendsto (fun n : ℕ ↦ -Real.log (2 * (1 / ((n : ℝ) + 3)) ^ 2)) atTop atTop := by
        have hinv : Tendsto (fun n : ℕ ↦ (2 * (1 / ((n : ℝ) + 3)) ^ 2)⁻¹) atTop atTop := by
          refine Filter.tendsto_atTop_mono (fun n ↦ ?_)
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ))))
          have hn : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          rw [show (2 * (1 / ((n : ℝ) + 3)) ^ 2)⁻¹ = ((n : ℝ) + 3) ^ 2 / 2 by field_simp]
          nlinarith
        exact (Real.tendsto_log_atTop.comp hinv).congr fun n ↦ by
          dsimp only [Function.comp_apply]; rw [Real.log_inv]
      have hq : Tendsto (fun n : ℕ ↦ ((T : ℝ) + Real.log (M + (1 / ((n : ℝ) + 3)) ^ 2)) /
          (-Real.log (2 * (1 / ((n : ℝ) + 3)) ^ 2))) atTop (𝓝 0) :=
        hnum.div_atTop hden
      simpa using ((ENNReal.continuous_ofReal.tendsto 0).comp hq).add tendsto_const_nhds
    exact ge_of_tendsto hlim (.of_forall fun n ↦ hbound M hM (1 / ((n : ℝ) + 3)) (by positivity)
      (by rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hlimM :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 + 2 * (T : ℝ)) / ((n : ℝ) + 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact le_antisymm (ge_of_tendsto hlimM (.of_forall fun n ↦ hle_tail ((n : ℝ) + 2) (by linarith)))
    zero_le

private lemma exists_radialDunkl_of_twoDimBM {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ i ω, Continuous (fun t ↦ W i t ω)) (hW_zero : ∀ i ω, W i 0 ω = 0)
    {k₂ : ℝ} (hk₂ : 0 < k₂) :
    ∃ (B : Fin 1 → ℝ≥0 → Ω → ℝ) (X : Fin 1 → ℝ≥0 → Ω → ℝ),
      IsFilteredIndepPreBrownian ℱ B P ∧ (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) ∧
      IsRadialDunklTypeBProcess ℱ B P (1 / 2) k₂ X := by
  classical
  have hP := hW.isProbabilityMeasure
  let U0 := ornsteinUhlenbeckPathwise (1 / 2) 0 1 1 (W 0)
  let U1 := ornsteinUhlenbeckPathwise (1 / 2) 0 1 0 (W 1)
  have hU0_cont (ω : Ω) : Continuous (fun t ↦ U0 t ω) :=
    continuous_ornsteinUhlenbeckPathwise (1 / 2) 0 1 1 (hW_cont 0 ω)
  have hU1_cont (ω : Ω) : Continuous (fun t ↦ U1 t ω) :=
    continuous_ornsteinUhlenbeckPathwise (1 / 2) 0 1 0 (hW_cont 1 ω)
  have hU0_pred : IsStronglyPredictable ℱ U0 :=
    (stronglyAdapted_ornsteinUhlenbeckPathwise (1 / 2) 0 1 1
      (hW.coord_isFilteredPreBrownianReal 0).adapted.stronglyAdapted
      (hW_cont 0)).isStronglyPredictable_of_continuous hU0_cont
  have hU1_pred : IsStronglyPredictable ℱ U1 :=
    (stronglyAdapted_ornsteinUhlenbeckPathwise (1 / 2) 0 1 0
      (hW.coord_isFilteredPreBrownianReal 1).adapted.stronglyAdapted
      (hW_cont 1)).isStronglyPredictable_of_continuous hU1_cont
  have hpos_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < U0 t ω ^ 2 + U1 t ω ^ 2 :=
    ou_2d_never_zero hW hW_cont hW_zero
  let R : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.sqrt (U0 t ω ^ 2 + U1 t ω ^ 2)
  have hR_cont (ω : Ω) : Continuous (fun t ↦ R t ω) :=
    Real.continuous_sqrt.comp (((hU0_cont ω).pow 2).add ((hU1_cont ω).pow 2))
  have hR_pred : IsStronglyPredictable ℱ R := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact Real.continuous_sqrt.stronglyMeasurable.comp_measurable
      ((hU0_pred.pow 2).add (hU1_pred.pow 2)).measurable
  let H : Fin 2 → ℝ≥0 → Ω → ℝ := fun i s ω ↦
    if i = 0 then (if U0 s ω ^ 2 + U1 s ω ^ 2 = 0 then 1 else U0 s ω / R s ω)
    else (if U0 s ω ^ 2 + U1 s ω ^ 2 = 0 then 0 else U1 s ω / R s ω)
  have hH0_def (s : ℝ≥0) (ω : Ω) :
      H 0 s ω = if U0 s ω ^ 2 + U1 s ω ^ 2 = 0 then 1 else U0 s ω / R s ω := by simp [H]
  have hH1_def (s : ℝ≥0) (ω : Ω) :
      H 1 s ω = if U0 s ω ^ 2 + U1 s ω ^ 2 = 0 then 0 else U1 s ω / R s ω := by simp [H]
  have hH_sq_sum (s : ℝ≥0) (ω : Ω) : H 0 s ω ^ 2 + H 1 s ω ^ 2 = 1 := by
    rw [hH0_def, hH1_def]
    by_cases h0 : U0 s ω ^ 2 + U1 s ω ^ 2 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, div_pow, ← add_div]
      have hpos : 0 < U0 s ω ^ 2 + U1 s ω ^ 2 :=
        lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h0)
      rw [show R s ω ^ 2 = U0 s ω ^ 2 + U1 s ω ^ 2 from Real.sq_sqrt hpos.le, div_self h0]
  have hH_abs_le (i : Fin 2) (s : ℝ≥0) (ω : Ω) : |H i s ω| ≤ 1 := by
    have hle : H i s ω ^ 2 ≤ 1 := by
      fin_cases i
      · change H 0 s ω ^ 2 ≤ 1; nlinarith [hH_sq_sum s ω, sq_nonneg (H 1 s ω)]
      · change H 1 s ω ^ 2 ≤ 1; nlinarith [hH_sq_sum s ω, sq_nonneg (H 0 s ω)]
    nlinarith [sq_abs (H i s ω), abs_nonneg (H i s ω)]
  have hH_bi (i : Fin 2) : BrownianIntegrable ℱ P (H i) := by
    refine brownianIntegrable_of_abs_le (C := 1) ?_ (hH_abs_le i)
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hm0 : MeasurableSet {p : ℝ≥0 × Ω | U0 p.1 p.2 ^ 2 + U1 p.1 p.2 ^ 2 = 0} :=
      measurableSet_eq_fun ((hU0_pred.pow 2).add (hU1_pred.pow 2)).measurable measurable_const
    fin_cases i
    · change IsStronglyPredictable ℱ (H 0)
      rw [show H 0 = fun s ω ↦ if U0 s ω ^ 2 + U1 s ω ^ 2 = 0 then 1 else U0 s ω / R s ω from
        funext fun s ↦ funext fun ω ↦ hH0_def s ω]
      exact StronglyMeasurable.ite hm0 stronglyMeasurable_const (hU0_pred.div hR_pred)
    · change IsStronglyPredictable ℱ (H 1)
      rw [show H 1 = fun s ω ↦ if U0 s ω ^ 2 + U1 s ω ^ 2 = 0 then 0 else U1 s ω / R s ω from
        funext fun s ↦ funext fun ω ↦ hH1_def s ω]
      exact StronglyMeasurable.ite hm0 stronglyMeasurable_const (hU1_pred.div hR_pred)
  let B0 : ℝ≥0 → Ω → ℝ := indepMultiIto hW H
  have hB0_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ B0 t ω) :=
    hW.ae_continuous_indepMultiIto (fun i ↦ .of_forall (hW_cont i)) hH_bi
  have hB0_qv (t : ℝ≥0) (ω : Ω) : multiItoQuadVar H t ω = (t : ℝ) := by
    rw [multiItoQuadVar_apply, Fin.sum_univ_two, itoQuadVar_apply, itoQuadVar_apply]
    have hm0 : MeasurableSet {s : ℝ≥0 | U0 s ω ^ 2 + U1 s ω ^ 2 = 0} :=
      measurableSet_eq_fun (((hU0_cont ω).pow 2).add ((hU1_cont ω).pow 2)).measurable
        measurable_const
    have hmeas (j : Fin 2) : Measurable (fun s : ℝ≥0 ↦ H j s ω) := by
      fin_cases j
      · change Measurable (fun s ↦ H 0 s ω)
        rw [show (fun s ↦ H 0 s ω) =
            fun s ↦ if U0 s ω ^ 2 + U1 s ω ^ 2 = 0 then 1 else U0 s ω / R s ω from
          funext fun s ↦ hH0_def s ω]
        exact Measurable.ite hm0 measurable_const
          ((hU0_cont ω).measurable.div (hR_cont ω).measurable)
      · change Measurable (fun s ↦ H 1 s ω)
        rw [show (fun s ↦ H 1 s ω) =
            fun s ↦ if U0 s ω ^ 2 + U1 s ω ^ 2 = 0 then 0 else U1 s ω / R s ω from
          funext fun s ↦ hH1_def s ω]
        exact Measurable.ite hm0 measurable_const
          ((hU1_cont ω).measurable.div (hR_cont ω).measurable)
    have hi (j : Fin 2) : IntegrableOn (fun s ↦ H j s ω ^ 2) (Ioc 0 t) nnvolume :=
      IntegrableOn.of_bound (by rw [nnvolume_Ioc, tsub_zero]; exact ENNReal.coe_lt_top)
        ((hmeas j).pow_const 2).aestronglyMeasurable 1 (.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [hH_abs_le j s ω, sq_abs (H j s ω), abs_nonneg (H j s ω)])
    rw [← integral_add (hi 0) (hi 1),
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hH_sq_sum s ω,
      setIntegral_const, Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, smul_eq_mul,
      mul_one]
  have hB0_sq_mart : Martingale (fun t ω ↦ B0 t ω ^ 2 - (t : ℝ)) ℱ P := by
    simpa only [hB0_qv] using hW.martingale_sq_indepMultiIto_sub_quadVar
      (fun i ↦ .of_forall (hW_cont i)) hH_bi
  have hB0_bm : IsFilteredPreBrownianReal ℱ B0 P :=
    (isFilteredPreBrownianReal_iff_martingale_and_sq_sub
      (hW.isStronglyPredictable_indepMultiIto (fun i ↦ .of_forall (hW_cont i))
        hH_bi).stronglyAdapted.adapted
      hB0_cont (hW.indepMultiIto_zero_time_ae_eq (fun i ↦ .of_forall (hW_cont i)) hH_bi)).mpr
      ⟨hW.martingale_indepMultiIto (fun i ↦ .of_forall (hW_cont i)) hH_bi,
       hW.memLp_indepMultiIto (fun i ↦ .of_forall (hW_cont i)) hH_bi, hB0_sq_mart⟩
  let V : Set (ℝ × ℝ) := {p | 0 < p.1 ^ 2 + p.2 ^ 2}
  have hV_open : IsOpen V :=
    isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  have hF_cd : ContDiffOn ℝ 2 F V :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffOn.sqrt fun _ hp ↦ ne_of_gt hp
  have hU_sde (i : Fin 2) (x0 : ℝ) :
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ornsteinUhlenbeckPathwise (1 / 2) 0 1 x0 (W i) t ω =
          ornsteinUhlenbeckPathwise (1 / 2) 0 1 x0 (W i) 0 ω +
            (hW.coord_isFilteredPreBrownianReal i).localItoIntegral (fun _ _ ↦ (1 : ℝ)) t ω +
            ∫ s in Iic t,
              (-(1 / 2 : ℝ) * ornsteinUhlenbeckPathwise (1 / 2) 0 1 x0 (W i) s ω) ∂nnvolume := by
    filter_upwards [(hW.coord_isFilteredPreBrownianReal i).localItoIntegral_one_indist
      (.of_forall (hW_cont i))] with ω h1 t
    rw [show (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) = (1 : ℝ≥0 → Ω → ℝ) from rfl, h1 t,
      ornsteinUhlenbeckPathwise_zero]
    have heq := ornsteinUhlenbeckPathwise_eq_integral (1 / 2) 0 1 x0 (hW_cont i ω) t
    rw [hW_zero i ω, sub_zero, one_mul] at heq
    have hint : ∫ s in Iic t,
          (-(1 / 2 : ℝ) * ornsteinUhlenbeckPathwise (1 / 2) 0 1 x0 (W i) s ω) ∂nnvolume =
        -(1 / 2 : ℝ) * ∫ (s : ℝ) in (0 : ℝ)..(t : ℝ),
          ornsteinUhlenbeckPathwise (1 / 2) 0 1 x0 (W i) s.toNNReal ω := by
      rw [integral_const_mul]; congr 1
      exact integral_nnvolume_Iic_eq_intervalIntegral_witness t fun s ↦ by rw [Real.toNNReal_coe]
    simp only [sub_zero] at heq; linarith
  have hR_sde_n (n : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (n : ℝ≥0),
      R t ω = R 0 ω + B0 t ω +
        ∫ s in Iic t, radialDunklDrift 1 (1 / 2) k₂ 0 (fun _ ↦ R s ω) ∂nnvolume := by
    have hito := hW.ito_formula_contDiffOn_twoDim_predictable (i := 0) (j := 1) (by decide)
      (.of_forall (hW_cont 0)) (.of_forall (hW_cont 1)) hV_open hF_cd (T := (n : ℝ≥0))
      hU0_pred (.of_forall hU0_cont) hU1_pred (.of_forall hU1_cont)
      (hpos_ae.mono fun ω hω t _ ↦ hω t)
      ((locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const)
      ((locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const)
      (.of_forall fun ω ↦ integrableOn_Iic_of_continuous_w (continuous_const.mul (hU0_cont ω)) _)
      (.of_forall fun ω ↦ integrableOn_Iic_of_continuous_w (continuous_const.mul (hU1_cont ω)) _)
      ((hU_sde 0 1).mono fun _ h t _ ↦ h t) ((hU_sde 1 0).mono fun _ h t _ ↦ h t)
    let G0 : ℝ≥0 → Ω → ℝ := fun s ω ↦ (Iic (n : ℝ≥0)).indicator
      (fun _ ↦ V.indicator (fun p ↦ deriv (fun u ↦ F (u, p.2)) p.1) (U0 s ω, U1 s ω) * 1) s
    let G1 : ℝ≥0 → Ω → ℝ := fun s ω ↦ (Iic (n : ℝ≥0)).indicator
      (fun _ ↦ V.indicator (fun p ↦ deriv (fun v ↦ F (p.1, v)) p.2) (U0 s ω, U1 s ω) * 1) s
    have hV_pred : MeasurableSet[ℱ.predictable]
        {p : ℝ≥0 × Ω | (U0 p.1 p.2, U1 p.1 p.2) ∈ V} := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact measurableSet_lt measurable_const ((hU0_pred.pow 2).add (hU1_pred.pow 2)).measurable
    have hG0_pred : IsStronglyPredictable ℱ G0 := by
      have heq : G0 = fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0) then
          (if (U0 s ω, U1 s ω) ∈ V then U0 s ω / R s ω else 0) else 0 := by
        ext s ω; dsimp only [G0]
        by_cases hsn : s ≤ (n : ℝ≥0)
        · rw [Set.indicator_of_mem hsn, ite_eq_left (WithTop.coe_le_coe.mpr hsn), mul_one]
          by_cases hv : (U0 s ω, U1 s ω) ∈ V
          · rw [Set.indicator_of_mem hv, ite_eq_left hv]
            exact (deriv_sqrt_sum_sq_witness hv).1
          · rw [Set.indicator_of_notMem hv, ite_eq_right hv]
        · rw [Set.indicator_of_notMem hsn, ite_eq_right (mt WithTop.coe_le_coe.mp hsn)]
      rw [heq]
      have hinner : IsStronglyPredictable ℱ
          (fun (s : ℝ≥0) ω ↦ if (U0 s ω, U1 s ω) ∈ V then U0 s ω / R s ω else 0) := by
        let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        exact StronglyMeasurable.ite hV_pred (hU0_pred.div hR_pred) stronglyMeasurable_const
      exact IsStronglyPredictable.ite_le hinner (isStoppingTime_const ℱ (n : ℝ≥0))
    have hG1_pred : IsStronglyPredictable ℱ G1 := by
      have heq : G1 = fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0) then
          (if (U0 s ω, U1 s ω) ∈ V then U1 s ω / R s ω else 0) else 0 := by
        ext s ω; dsimp only [G1]
        by_cases hsn : s ≤ (n : ℝ≥0)
        · rw [Set.indicator_of_mem hsn, ite_eq_left (WithTop.coe_le_coe.mpr hsn), mul_one]
          by_cases hv : (U0 s ω, U1 s ω) ∈ V
          · rw [Set.indicator_of_mem hv, ite_eq_left hv]
            exact (deriv_sqrt_sum_sq_witness hv).2.1
          · rw [Set.indicator_of_notMem hv, ite_eq_right hv]
        · rw [Set.indicator_of_notMem hsn, ite_eq_right (mt WithTop.coe_le_coe.mp hsn)]
      rw [heq]
      have hinner : IsStronglyPredictable ℱ
          (fun (s : ℝ≥0) ω ↦ if (U0 s ω, U1 s ω) ∈ V then U1 s ω / R s ω else 0) := by
        let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        exact StronglyMeasurable.ite hV_pred (hU1_pred.div hR_pred) stronglyMeasurable_const
      exact IsStronglyPredictable.ite_le hinner (isStoppingTime_const ℱ (n : ℝ≥0))
    let H0n : ℝ≥0 → Ω → ℝ :=
      fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0) then H 0 s ω else 0
    let H1n : ℝ≥0 → Ω → ℝ :=
      fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0) then H 1 s ω else 0
    have hH0n_bi : BrownianIntegrable ℱ P H0n := brownianIntegrable_of_abs_le (C := 1)
      (IsStronglyPredictable.ite_le (hH_bi 0).isStronglyPredictable
        (isStoppingTime_const ℱ (n : ℝ≥0))) fun s ω ↦ by
        dsimp only [H0n]; split_ifs
        · exact hH_abs_le 0 s ω
        · simp
    have hH1n_bi : BrownianIntegrable ℱ P H1n := brownianIntegrable_of_abs_le (C := 1)
      (IsStronglyPredictable.ite_le (hH_bi 1).isStronglyPredictable
        (isStoppingTime_const ℱ (n : ℝ≥0))) fun s ω ↦ by
        dsimp only [H1n]; split_ifs
        · exact hH_abs_le 1 s ω
        · simp
    have hG0_eq : (hW.coord_isFilteredPreBrownianReal 0).localItoIntegral G0 ≡ᵐ[P]
        (hW.coord_isFilteredPreBrownianReal 0).itoIntegral H0n := by
      have h1 := ((hW.coord_isFilteredPreBrownianReal 0).localItoIntegral_congr_indist
        (.of_forall (hW_cont 0)) hH0n_bi.locallyBrownianIntegrable
        hG0_pred fun _ ↦ hpos_ae.mono fun ω hω ↦ .of_forall fun s ↦ by
          dsimp only [H0n, G0]; rw [hH0_def]
          by_cases hsn : s ≤ (n : ℝ≥0)
          · rw [ite_eq_left (WithTop.coe_le_coe.mpr hsn), Set.indicator_of_mem hsn, mul_one,
              Set.indicator_of_mem (hω s), ite_eq_right (hω s).ne']
            exact (deriv_sqrt_sum_sq_witness (hω s)).1.symm
          · rw [ite_eq_right (mt WithTop.coe_le_coe.mp hsn), Set.indicator_of_notMem hsn]).symm
      exact h1.trans ((hW.coord_isFilteredPreBrownianReal 0).localItoIntegral_eq_itoIntegral_indist
        (.of_forall (hW_cont 0)) hH0n_bi)
    have hG1_eq : (hW.coord_isFilteredPreBrownianReal 1).localItoIntegral G1 ≡ᵐ[P]
        (hW.coord_isFilteredPreBrownianReal 1).itoIntegral H1n := by
      have h1 := ((hW.coord_isFilteredPreBrownianReal 1).localItoIntegral_congr_indist
        (.of_forall (hW_cont 1)) hH1n_bi.locallyBrownianIntegrable
        hG1_pred fun _ ↦ hpos_ae.mono fun ω hω ↦ .of_forall fun s ↦ by
          dsimp only [H1n, G1]; rw [hH1_def]
          by_cases hsn : s ≤ (n : ℝ≥0)
          · rw [ite_eq_left (WithTop.coe_le_coe.mpr hsn), Set.indicator_of_mem hsn, mul_one,
              Set.indicator_of_mem (hω s), ite_eq_right (hω s).ne']
            exact (deriv_sqrt_sum_sq_witness (hω s)).2.1.symm
          · rw [ite_eq_right (mt WithTop.coe_le_coe.mp hsn), Set.indicator_of_notMem hsn]).symm
      exact h1.trans ((hW.coord_isFilteredPreBrownianReal 1).localItoIntegral_eq_itoIntegral_indist
        (.of_forall (hW_cont 1)) hH1n_bi)
    have hstop0 := (hW.coord_isFilteredPreBrownianReal 0).stoppedProcess_itoIntegral_indist
      (.of_forall (hW_cont 0)) (hH_bi 0) (isStoppingTime_const ℱ (n : ℝ≥0))
    have hstop1 := (hW.coord_isFilteredPreBrownianReal 1).stoppedProcess_itoIntegral_indist
      (.of_forall (hW_cont 1)) (hH_bi 1) (isStoppingTime_const ℱ (n : ℝ≥0))
    filter_upwards [hito, hpos_ae, hG0_eq, hG1_eq, hstop0, hstop1]
      with ω hitoω hposω hg0 hg1 hs0 hs1 t ht
    have heq := hitoω t ht
    have hb0_t : (hW.coord_isFilteredPreBrownianReal 0).localItoIntegral G0 t ω =
        (hW.coord_isFilteredPreBrownianReal 0).itoIntegral (H 0) t ω := by
      have hst : stoppedProcess ((hW.coord_isFilteredPreBrownianReal 0).itoIntegral (H 0))
          (fun _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) t ω =
          (hW.coord_isFilteredPreBrownianReal 0).itoIntegral (H 0) t ω :=
        stoppedProcess_eq_of_le (WithTop.coe_le_coe.mpr ht)
      rw [hg0 t, ← hs0 t, hst]
    have hb1_t : (hW.coord_isFilteredPreBrownianReal 1).localItoIntegral G1 t ω =
        (hW.coord_isFilteredPreBrownianReal 1).itoIntegral (H 1) t ω := by
      have hst : stoppedProcess ((hW.coord_isFilteredPreBrownianReal 1).itoIntegral (H 1))
          (fun _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) t ω =
          (hW.coord_isFilteredPreBrownianReal 1).itoIntegral (H 1) t ω :=
        stoppedProcess_eq_of_le (WithTop.coe_le_coe.mpr ht)
      rw [hg1 t, ← hs1 t, hst]
    change R t ω - R 0 ω = (hW.coord_isFilteredPreBrownianReal 0).localItoIntegral G0 t ω +
      (hW.coord_isFilteredPreBrownianReal 1).localItoIntegral G1 t ω +
      ∫ s in Iic t,
        (deriv (fun u ↦ F (u, U1 s ω)) (U0 s ω) * (-(1 / 2 : ℝ) * U0 s ω) +
          deriv (fun v ↦ F (U0 s ω, v)) (U1 s ω) * (-(1 / 2 : ℝ) * U1 s ω) +
          1 / 2 * deriv (fun u ↦ deriv (fun u' ↦ F (u', U1 s ω)) u) (U0 s ω) * 1 ^ 2 +
          1 / 2 * deriv (fun v ↦ deriv (fun v' ↦ F (U0 s ω, v')) v) (U1 s ω) * 1 ^ 2) ∂nnvolume
      at heq
    rw [hb0_t, hb1_t] at heq
    have hB0_t : B0 t ω = (hW.coord_isFilteredPreBrownianReal 0).itoIntegral (H 0) t ω +
        (hW.coord_isFilteredPreBrownianReal 1).itoIntegral (H 1) t ω := by
      rw [show B0 t ω = indepMultiIto hW H t ω from rfl, indepMultiIto_apply, Fin.sum_univ_two]
    have hdrift : ∫ s in Iic t,
        (deriv (fun u ↦ F (u, U1 s ω)) (U0 s ω) * (-(1 / 2 : ℝ) * U0 s ω) +
          deriv (fun v ↦ F (U0 s ω, v)) (U1 s ω) * (-(1 / 2 : ℝ) * U1 s ω) +
          1 / 2 * deriv (fun u ↦ deriv (fun u' ↦ F (u', U1 s ω)) u) (U0 s ω) * 1 ^ 2 +
          1 / 2 * deriv (fun v ↦ deriv (fun v' ↦ F (U0 s ω, v')) v) (U1 s ω) * 1 ^ 2) ∂nnvolume =
        ∫ s in Iic t, radialDunklDrift 1 (1 / 2) k₂ 0 (fun _ ↦ R s ω) ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
      obtain ⟨h1, h2, h3, h4⟩ := deriv_sqrt_sum_sq_witness (hposω s)
      rw [h1, h2, h3, h4, radialDunklDrift_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton, Finset.sum_empty,
        mul_zero, add_zero]
      have hr : 0 < R s ω := Real.sqrt_pos.mpr (hposω s)
      have hr2 : R s ω ^ 2 = U0 s ω ^ 2 + U1 s ω ^ 2 := Real.sq_sqrt (hposω s).le
      change U0 s ω / R s ω * (-(1 / 2) * U0 s ω) + U1 s ω / R s ω * (-(1 / 2) * U1 s ω) +
          1 / 2 * (U1 s ω ^ 2 / R s ω ^ 3) * 1 ^ 2 + 1 / 2 * (U0 s ω ^ 2 / R s ω ^ 3) * 1 ^ 2 =
        1 / 2 / R s ω - R s ω / 2
      field_simp [hr.ne']; nlinarith
    rw [← hB0_t, hdrift] at heq; linarith
  exact ⟨fun _ ↦ B0, fun _ ↦ R, isFilteredIndepPreBrownian_finOne hB0_bm, fun _ ↦ hB0_cont,
    by norm_num, hk₂, fun _ ↦ hR_pred, fun _ ↦ .of_forall hR_cont,
    .of_forall fun ω t ↦ ⟨fun _ ↦ Real.sqrt_nonneg _, fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩,
    hpos_ae.mono fun ω hω ↦ .of_forall fun s ↦
      ⟨fun _ ↦ Real.sqrt_pos.mpr (hω s), fun i j hij ↦ by fin_cases i; fin_cases j; cases hij⟩,
    fun i T ↦ hpos_ae.mono fun ω hω ↦ by
      fin_cases i; dsimp
      have hdr : (fun s ↦ radialDunklDrift 1 (1 / 2) k₂ 0 (fun _ ↦ R s ω)) =
          fun s ↦ (1 / 2 : ℝ) / R s ω - R s ω / 2 := by
        ext s; simp [radialDunklDrift_def]
      rw [hdr]
      exact integrableOn_Iic_of_continuous_w ((continuous_const.div (hR_cont ω)
        fun s ↦ (Real.sqrt_pos.mpr (hω s)).ne').sub ((hR_cont ω).div_const 2)) T,
    fun i ↦ by
      fin_cases i; dsimp
      filter_upwards [ae_all_iff.mpr hR_sde_n] with ω hω t
      obtain ⟨n, hle⟩ := exists_nat_ge (t : ℝ)
      exact hω n t (NNReal.coe_le_coe.mp hle)⟩

/-- **Concrete `[Nontrivial]` non-vacuity witness for `IsRadialDunklTypeBProcess`** at `N = 1`,
`k₁ = 1 / 2`, and any `k₂ > 0`, realized by the radial norm `R_t = √(U₀(t)² + U₁(t)²)` of two
independent one-dimensional Ornstein–Uhlenbeck processes driven by `piGluedWienerProcess (Fin 2)`
and its polar Brownian motion characterized by Paul Lévy's martingale theorem. -/
theorem exists_nontrivial_isRadialDunklTypeBProcess {k₂ : ℝ} (hk₂ : 0 < k₂) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 1 → ℝ≥0 → Ω → ℝ) (X : Fin 1 → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredIndepPreBrownian ℱ B P ∧
      (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) ∧
      IsRadialDunklTypeBProcess ℱ B P (1 / 2) k₂ X := by
  have hΩ_nontriv : Nontrivial (Fin 2 → ℕ → C(unitInterval, ℝ)) := by
    refine ⟨⟨fun _ _ ↦ ContinuousMap.const _ 0, fun _ _ ↦ ContinuousMap.const _ 1, fun h ↦ ?_⟩⟩
    have h0 := DFunLike.congr_fun (congrFun (congrFun h 0) 0) (0 : unitInterval); norm_num at h0
  obtain ⟨B, X, hB, hcB, hX⟩ := exists_radialDunkl_of_twoDimBM
    (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2))
    (fun i ω ↦ continuous_gluedWienerProcess (ω i)) (fun i ω ↦ gluedWienerProcess_zero (ω i)) hk₂
  exact ⟨_, _, _, _, B, X, hΩ_nontriv, hB, hcB, hX⟩

/-- **Concrete `[Nontrivial]` non-vacuity witness for `IsBetaLaguerreProcess`** at `N = 1`,
`α = 1`, and any `β > 0`. -/
theorem exists_nontrivial_isBetaLaguerreProcess {β : ℝ} (hβ : 0 < β) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 1 → ℝ≥0 → Ω → ℝ)
      (hB : IsFilteredIndepPreBrownian ℱ B P) (Λ : Fin 1 → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) ∧
      IsBetaLaguerreProcess hB 1 β Λ := by
  obtain ⟨Ω, mΩ, P, ℱ, B, X, hΩ, hB, hcB, hX⟩ :=
    exists_nontrivial_isRadialDunklTypeBProcess (k₂ := β / 2) (by linarith)
  refine ⟨Ω, mΩ, P, ℱ, B, hB, fun i t ω ↦ (X i t ω) ^ 2 / 2, hΩ, hcB, ?_⟩
  simpa only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    show 2 * (β / 2) = β by ring] using
    isBetaLaguerreProcess_half_sq_of_isRadialDunklTypeBProcess hB hcB hX

end Papers.arxiv_2004_14613
end
end
