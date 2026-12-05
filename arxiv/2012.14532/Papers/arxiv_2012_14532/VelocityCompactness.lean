module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyang Lu, Dejan Slepcev,
   "Average-distance problem with curvature penalization for data parameterization: regularity
   of minimizers", arXiv:2012.14532v1, https://arxiv.org/abs/2012.14532. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HolderNorm
public import Papers.arxiv_2012_14532.CurveReparam
import PaperLib.Analysis.BoundedVariation.Helly.Selection
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Velocity BV Compactness on `𝒞*` and Shrinking-Length Counterexample (Lemma 2.1)

Velocity bounded-variation predicate `HasVelocityVariationBound`, velocity BV bound for `H²`
constant-speed curves, Helly–BV subsequential compactness
(`exists_subseq_constSpeedCurve_of_velocity_bv`, Lemma 2.1 / `\label{conv}`), and the shrinking-arc
counterexample (`L(γ_n) → 0`).

## Main declarations

- `Papers.«arxiv-2012.14532».HasVelocityVariationBound`: `‖γ'‖_{TV([0,1])} ≤ V` via an a.e.
  derivative representative.
- `Papers.«arxiv-2012.14532».ConstSpeedCurve.hasVelocityVariationBound_of_memH2`: `H²` curves
  satisfy `HasVelocityVariationBound γ (L(γ)^2 √(∫ |κ_γ|²))`.
- `Papers.«arxiv-2012.14532».exists_subseq_constSpeedCurve_of_velocity_bv`: Lemma 2.1
  (`\label{conv}`), extracting uniform, `C^α`, `L^p` velocity, length, and weak derivative limits.
- `Papers.«arxiv-2012.14532».shrinkingArcSeq_curvatureVec_unbounded`: counterexample showing
  weak-* curvature convergence fails if `L(γ_n) → 0`.

## Source correspondence

- `curve-pen-arXiv.tex`, Lemma 2.1 (`\label{conv}`, lines 643–666)

-/

public section

namespace Papers.arxiv_2012_14532

open MeasureTheory Metric Set Filter TauCeti TopologicalSpace
open scoped ENNReal NNReal Real InnerProductSpace Topology

private theorem tendsto_apply_of_tendsto_continuousMap {α X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [SeminormedAddCommGroup Y] {l : Filter α} {F : α → C(X, Y)} {f : C(X, Y)}
    (h : Tendsto F l (𝓝 f)) (x : X) : Tendsto (fun n ↦ F n x) l (𝓝 (f x)) :=
  tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ ContinuousMap.norm_coe_le_norm (F n - f) x) (tendsto_iff_norm_sub_tendsto_zero.1 h)

/-! ### Velocity bounded-variation predicate and compactness on `𝒞*` -/

/-- Velocity total variation bound on `[0, 1]` via an a.e. derivative representative. -/
def HasVelocityVariationBound {d : ℕ} (γ : ConstSpeedCurve d) (V : ℝ) : Prop :=
  ∃ v : ℝ → EuclideanSpace ℝ (Fin d),
    (deriv γ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v) ∧
    eVariationOn v (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal V

theorem hasVelocityVariationBound_def {d : ℕ} (γ : ConstSpeedCurve d) (V : ℝ) :
    HasVelocityVariationBound γ V = ∃ v : ℝ → EuclideanSpace ℝ (Fin d),
      (deriv γ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v) ∧
      eVariationOn v (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal V := by rfl

@[simp]
theorem hasVelocityVariationBound_iff {d : ℕ} {γ : ConstSpeedCurve d} {V : ℝ} :
    HasVelocityVariationBound γ V ↔ ∃ v : ℝ → EuclideanSpace ℝ (Fin d),
      (deriv γ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v) ∧
      eVariationOn v (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal V := by rfl

/-- Every `H²` constant-speed curve `γ ∈ 𝒞*` has velocity total variation bounded by
`γ.length ^ 2 * √(γ.curvatureSqIntegral)`. -/
theorem ConstSpeedCurve.hasVelocityVariationBound_of_memH2 {d : ℕ}
    (γ : ConstSpeedCurve d) (hH2 : γ.MemH2) :
    HasVelocityVariationBound γ (γ.length ^ 2 * Real.sqrt γ.curvatureSqIntegral) := by
  rcases eq_or_lt_of_le γ.length_nonneg with hL0 | hL
  · refine ⟨0, γ.ae_norm_deriv_eq_length.mono fun _ ht ↦ ?_, by simp [eVariationOn]⟩
    rwa [← hL0, norm_eq_zero] at ht
  · let v : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun s ↦ constSpeedVelMap γ hL hH2 (projIcc 0 1 zero_le_one s)
    let g : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ γ.length ^ 2 • γ.curvatureVec r
    have hint_g : IntervalIntegrable g volume 0 1 :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
        (integrableOn_curvatureVec_constSpeed γ hL hH2)).smul (γ.length ^ 2)
    have hftc : ∀ t ∈ Icc (0 : ℝ) 1, v t = v 0 + ∫ s in (0 : ℝ)..t, g s := fun t ht ↦ by
      have hu := congrArg (γ.length • ·) (unitTangent_ftc_constSpeed γ hL hH2 ht)
      simp only [smul_add, smul_inv_smul₀ hL.ne', ← intervalIntegral.integral_smul,
        smul_smul, ← sq] at hu
      simpa only [v, g, projIcc_of_mem zero_le_one ht,
        projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)] using hu
    have hint_Ioc : IntegrableOn g (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hint_g
    have heq : EqOn v (fun t ↦ v 0 + ∫ s in Ioc 0 t, g s) (Icc (0 : ℝ) 1) :=
      fun t ht ↦ (hftc t ht).trans (by rw [intervalIntegral.integral_of_le ht.1])
    have hvar : eVariationOn v (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (∫ s in Ioc 0 1, ‖g s‖) := by
      rw [eVariationOn.congr heq,
        show (fun t ↦ v 0 + ∫ s in Ioc 0 t, g s) =
          (fun x ↦ v 0 + x) ∘ fun t ↦ ∫ s in Ioc 0 t, g s from rfl,
        eVariationOn.comp_eq_of_edist_eq (fun _ _ _ _ ↦ edist_add_left _ _ _)]
      exact (eVariationOn.mono _ Icc_subset_Iic_self).trans hint_Ioc.eVariationOn_integral_Ioc_le
    refine ⟨v, (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs ↦ ?_),
      hvar.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · rw [deriv_constSpeed_of_memH2 γ hL hH2 hs]
      dsimp [v]; rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)]
    · simp only [g, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg γ.length),
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_norm_curvatureVec_constSpeed_le γ hL hH2) (sq_nonneg _)

/-- Subsequential compactness of constant-speed curves under bounded velocity total variation. -/
theorem exists_subseq_constSpeedCurve_of_velocity_bv {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {γs : ℕ → ConstSpeedCurve d} (hmem : ∀ n, (γs n).curveImage ⊆ K)
    {B V : ℝ} (hlen : ∀ n, (γs n).length ≤ B)
    (hbv : ∀ n, HasVelocityVariationBound (γs n) V) :
    ∃ (σ : ℕ → ℕ) (γ : ConstSpeedCurve d), StrictMono σ ∧ γ.curveImage ⊆ K ∧
      Tendsto (fun k ↦ (γs (σ k)).toContinuousMap) atTop (𝓝 γ.toContinuousMap) ∧
      (∀ α : ℝ≥0, (α : ℝ) < 1 →
        Tendsto (fun k ↦ nnHolderNorm α (fun t : Icc (0 : ℝ) 1 ↦ γs (σ k) t.1 - γ t.1))
          atTop (𝓝 0)) ∧
      (∀ p : ℝ, 1 ≤ p →
        Tendsto (fun k ↦ eLpNorm (fun t ↦ deriv (γs (σ k)) t - deriv γ t) (ENNReal.ofReal p)
          (volume.restrict (Ioo (0 : ℝ) 1))) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ (γs (σ k)).length) atTop (𝓝 γ.length) ∧
      (∀ χ : ℝ → EuclideanSpace ℝ (Fin d), ContDiff ℝ 1 χ → χ 0 = 0 → χ 1 = 0 →
        Tendsto (fun k ↦ ∫ t in Ioo (0 : ℝ) 1, ⟪deriv (γs (σ k)) t, deriv χ t⟫_ℝ)
          atTop (𝓝 (∫ t in Ioo (0 : ℝ) 1, ⟪deriv γ t, deriv χ t⟫_ℝ))) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have : NeZero (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨fun h0 ↦ by
    have := congrArg (fun m : Measure ℝ ↦ m univ) h0; simp at this⟩
  choose v hv_ae hv_var using hbv
  set V₀ : ℝ≥0 := Real.toNNReal V; set B₀ : ℝ := max B 0; set M : ℝ := B₀ + (V₀ : ℝ)
  have hv_bdd : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ‖v n t‖ ≤ M := fun n t ht ↦ by
    have hae : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        s ∈ Ioo (0 : ℝ) 1 ∧ deriv (γs n) s = v n s ∧ ‖deriv (γs n) s‖ = (γs n).length := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hv_ae n, (γs n).ae_norm_deriv_eq_length]
        with s h1 h2 h3 using ⟨h1, h2, h3⟩
    obtain ⟨t₀, ht₀_mem, ht₀_eq, ht₀_norm⟩ := hae.exists
    have hvt₀ : ‖v n t₀‖ ≤ B₀ := by rw [← ht₀_eq, ht₀_norm]; exact (hlen n).trans (le_max_left B 0)
    have hdist : ‖v n t - v n t₀‖ ≤ (V₀ : ℝ) := by
      rw [← dist_eq_norm, ← ENNReal.ofReal_le_ofReal_iff V₀.coe_nonneg, ← edist_dist]
      exact ((eVariationOn.edist_le (v n) ht (Ioo_subset_Icc_self ht₀_mem)).trans (hv_var n)).trans
        (by rw [Real.coe_toNNReal' V]; exact ENNReal.ofReal_le_ofReal (le_max_left V 0))
    have htri : ‖v n t‖ ≤ ‖v n t₀‖ + ‖v n t - v n t₀‖ := by
      simpa [add_comm] using norm_le_norm_add_norm_sub' (v n t) (v n t₀)
    exact htri.trans (add_le_add hvt₀ hdist)
  obtain ⟨σ₁, w, hσ₁, -, hw_lim, -, -⟩ := BoundedVariationOn.exists_subseq_tendsto_Icc
    (a := (0 : ℝ)) (b := 1) (M := M) (V := V₀) (fun n ↦ hv_bdd n 0 (left_mem_Icc.2 zero_le_one))
    (fun n ↦ (hv_var n).trans (by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal']
      exact ENNReal.ofReal_le_ofReal (le_max_left V 0)))
  obtain ⟨⟨z₀, L⟩, ⟨_, hL_nn, hL_le⟩, σ₂, hσ₂, hpair_lim⟩ :=
    (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := B₀))).tendsto_subseq
      (x := fun k ↦ (γs (σ₁ k) 0, (γs (σ₁ k)).length)) fun k ↦
        ⟨hmem (σ₁ k) (by rw [ConstSpeedCurve.curveImage_def]
                         exact ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩),
          (γs (σ₁ k)).length_nonneg, (hlen (σ₁ k)).trans (le_max_left B 0)⟩
  let σ : ℕ → ℕ := σ₁ ∘ σ₂
  have hσ : StrictMono σ := hσ₁.comp hσ₂
  have hz₀_lim : Tendsto (fun k ↦ γs (σ k) 0) atTop (𝓝 z₀) :=
    (continuous_fst.tendsto _).comp hpair_lim
  have hL_lim : Tendsto (fun k ↦ (γs (σ k)).length) atTop (𝓝 L) :=
    (continuous_snd.tendsto _).comp hpair_lim
  have hw_pt : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun k ↦ v (σ k) t) atTop (𝓝 (w t)) :=
    fun t ht ↦ (hw_lim t ht).comp hσ₂.tendsto_atTop
  have hw_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ M := fun t ht ↦
    le_of_tendsto (hw_pt t ht).norm (Eventually.of_forall fun k ↦ hv_bdd (σ k) t ht)
  have hv_aesm : ∀ k, AEStronglyMeasurable (v (σ k)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    fun k ↦ (aestronglyMeasurable_deriv (γs (σ k)) _).congr (hv_ae (σ k))
  have hw_aesm : AEStronglyMeasurable w (volume.restrict (Ioo (0 : ℝ) 1)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hv_aesm ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ hw_pt t (Ioo_subset_Icc_self ht)))
  have hv_int : ∀ k, IntegrableOn (v (σ k)) (Ioo (0 : ℝ) 1) volume := fun k ↦
    Integrable.of_bound (hv_aesm k) M ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ hv_bdd (σ k) t (Ioo_subset_Icc_self ht)))
  have hw_int : IntegrableOn w (Ioo (0 : ℝ) 1) volume :=
    Integrable.of_bound hw_aesm M ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ hw_bdd t (Ioo_subset_Icc_self ht)))
  have hw_norm_ae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖w t‖ = L := by
    have hall : ∀ k, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        ‖v (σ k) t‖ = (γs (σ k)).length := fun k ↦ by
      filter_upwards [hv_ae (σ k), (γs (σ k)).ae_norm_deriv_eq_length] with _ h1 h2 using h1 ▸ h2
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_all_iff.2 hall] with t ht hk
    exact tendsto_nhds_unique (hw_pt t (Ioo_subset_Icc_self ht)).norm
      (by simpa only [hk] using hL_lim)
  let P : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ z₀ + ∫ s in (0 : ℝ)..t, w s
  let γFun : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ P (projIcc 0 1 zero_le_one t)
  have hint_w_ivl : IntervalIntegrable w volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hw_int
  have hP_weak : HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ P w 1 := by
    simpa only [P, Pi.add_def, zero_add] using
      (hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
        (v := (1 : ℝ)) z₀).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hw_int)
  have hP_cont : ContinuousOn P (Icc (0 : ℝ) 1) := continuousOn_const.add
    (by simpa [uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval' hint_w_ivl left_mem_uIcc)
  have hγ_deriv_ae : deriv γFun =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] w := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hP_weak.ae_hasDerivAt (hP_cont.mono Ioo_subset_Icc_self) EventuallyEq.rfl
      zero_le_one] with t ht ht_mem
    have heq : γFun =ᶠ[𝓝 t] P := by
      filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
      simp only [γFun, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)]
    rw [heq.deriv_eq, (ht (by rw [uIoc_of_le zero_le_one]; exact Ioo_subset_Ioc_self ht_mem)).deriv]
  let γ : ConstSpeedCurve d :=
    { toFun := γFun
      eq_projIcc := fun t ↦ by
        simp only [γFun,
          congrArg Subtype.val (projIcc_of_mem zero_le_one (projIcc 0 1 zero_le_one t).2)]
      lipschitzOn := ⟨Real.toNNReal L, fun s hs t ht ↦ by
        wlog hst : s ≤ t generalizing s t
        · rw [edist_comm, edist_comm s t]; exact this t ht s hs (le_of_not_ge hst)
        have hsub : γFun t - γFun s = ∫ r in s..t, w r := by
          simp only [γFun, P, projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht,
            add_sub_add_left_eq_sub]
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hint_w_ivl.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le zero_le_one]
                                     exact Icc_subset_Icc le_rfl hs.2))
            (hint_w_ivl.mono_set (by rw [uIcc_of_le hst, uIcc_of_le zero_le_one]
                                     exact Icc_subset_Icc hs.1 ht.2)), add_sub_cancel_left]
        have hnorm : ‖γFun t - γFun s‖ ≤ L * (t - s) := by
          rw [hsub, intervalIntegral.integral_of_le hst,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          refine (norm_integral_le_integral_norm _).trans ?_
          rw [integral_congr_ae
              (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hs.1 ht.2) le_rfl) hw_norm_ae),
            integral_const, measureReal_restrict_apply_univ, measureReal_def, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_nonneg.2 hst), smul_eq_mul, mul_comm]
        rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq, norm_sub_rev, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 hst)]
        change ENNReal.ofReal ‖γFun t - γFun s‖ ≤ ENNReal.ofReal L * ENNReal.ofReal (t - s)
        rw [← ENNReal.ofReal_mul hL_nn]; exact ENNReal.ofReal_le_ofReal hnorm⟩
      const_speed := ⟨L, hL_nn, by
        filter_upwards [hγ_deriv_ae, hw_norm_ae] with _ h1 h2 using h1.symm ▸ h2⟩ }
  have hγ_len : γ.length = L := γ.length_eq_of_ae_speed hL_nn (by
    filter_upwards [hγ_deriv_ae, hw_norm_ae] with _ h1 h2 using h1.symm ▸ h2)
  have hderiv_sub_ae : ∀ k,
      (fun t ↦ deriv (γs (σ k)) t - deriv γ t) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun t ↦ v (σ k) t - w t := fun k ↦ by
    filter_upwards [hv_ae (σ k), hγ_deriv_ae] with _ h1 h2 using by rw [h1, h2]
  have hrpow_lim : ∀ p : ℝ, 0 < p →
      Tendsto (fun k ↦ ∫ t in Ioo (0 : ℝ) 1, ‖v (σ k) t - w t‖ ^ p) atTop (𝓝 0) := fun p hp0 ↦ by
    have h0 : (0 : ℝ) = ∫ _t in Ioo (0 : ℝ) 1, (0 : ℝ) := by simp
    conv_rhs => rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * M) ^ p)
      (fun k ↦ (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable
        ((hv_aesm k).sub hw_aesm).norm) (integrable_const _)
      (fun k ↦ (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        exact Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans (by
          linarith [hv_bdd (σ k) t (Ioo_subset_Icc_self ht),
            hw_bdd t (Ioo_subset_Icc_self ht)])) hp0.le))
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ by
        simpa [Real.zero_rpow hp0.ne'] using
          (((hw_pt t (Ioo_subset_Icc_self ht)).sub_const (w t)).norm).rpow_const (Or.inr hp0.le)))
  have hLp : ∀ p : ℝ, 1 ≤ p →
      Tendsto (fun k ↦ eLpNorm (fun t ↦ deriv (γs (σ k)) t - deriv γ t) (ENNReal.ofReal p)
        (volume.restrict (Ioo (0 : ℝ) 1))) atTop (𝓝 0) := fun p hp ↦ by
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
    have hlint : Tendsto (fun k ↦ ∫⁻ t in Ioo (0 : ℝ) 1, ‖v (σ k) t - w t‖ₑ ^ p) atTop (𝓝 0) := by
      have heq_l : ∀ k, (∫⁻ t in Ioo (0 : ℝ) 1, ‖v (σ k) t - w t‖ₑ ^ p) =
          ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, ‖v (σ k) t - w t‖ ^ p) := fun k ↦ by
        have haesm_p : AEStronglyMeasurable (fun t ↦ ‖v (σ k) t - w t‖ ^ p)
            (volume.restrict (Ioo (0 : ℝ) 1)) :=
          (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable
            ((hv_aesm k).sub hw_aesm).norm
        have hbdd_p : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
            ‖‖v (σ k) t - w t‖ ^ p‖ ≤ (2 * M) ^ p :=
          (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
            exact Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans (by
              linarith [hv_bdd (σ k) t (Ioo_subset_Icc_self ht),
                hw_bdd t (Ioo_subset_Icc_self ht)])) hp0.le)
        rw [ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound haesm_p _ hbdd_p)
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        exact lintegral_congr fun _ ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      simp_rw [heq_l]; simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hrpow_lim p hp0)
    have heq_lp : ∀ k, eLpNorm (fun t ↦ deriv (γs (σ k)) t - deriv γ t) (ENNReal.ofReal p)
        (volume.restrict (Ioo (0 : ℝ) 1)) =
        (∫⁻ t in Ioo (0 : ℝ) 1, ‖v (σ k) t - w t‖ₑ ^ p) ^ (1 / p) := fun k ↦ by
      rw [eLpNorm_congr_ae (hderiv_sub_ae k)]
      change eLpNorm (v (σ k) - w) (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) = _
      simpa only [Pi.sub_apply, ENNReal.toReal_ofReal hp0.le] using
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := v (σ k) - w) (p := ENNReal.ofReal p)
          (μ := volume.restrict (Ioo (0 : ℝ) 1)) (ENNReal.ofReal_pos.2 hp0).ne'
          ENNReal.ofReal_ne_top ((hv_aesm k).sub hw_aesm)
    simp_rw [heq_lp]; simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0)]
      using (ENNReal.continuous_rpow_const (y := 1 / p)).tendsto (0 : ℝ≥0∞) |>.comp hlint
  have hL1_int : Tendsto (fun k ↦ ∫ s in Ioo (0 : ℝ) 1, ‖v (σ k) s - w s‖) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using hrpow_lim 1 zero_lt_one
  have hunif : Tendsto (fun k ↦ (γs (σ k)).toContinuousMap) atTop (𝓝 γ.toContinuousMap) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hz₀_lim).add hL1_int)
    rw [ContinuousMap.norm_le _
      (add_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))]; intro t
    have hsub_k := constSpeedCurve_sub_eq_intervalIntegral_deriv (γs (σ k)) t.2
    have hsub_γ : γ t.1 - z₀ = ∫ s in (0 : ℝ)..t.1, w s := by
      change (z₀ + ∫ s in (0 : ℝ)..(projIcc 0 1 zero_le_one t.1 : ℝ), w s) - z₀ = _
      rw [projIcc_of_mem zero_le_one t.2, add_sub_cancel_left]
    have hsub_ivl : uIcc 0 t.1 ⊆ uIcc 0 1 := by
      rw [uIcc_of_le t.2.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl t.2.2
    have hdiff : γs (σ k) t.1 - γ t.1 =
        (γs (σ k) 0 - z₀) + ∫ s in (0 : ℝ)..t.1, (deriv (γs (σ k)) s - w s) := by
      rw [intervalIntegral.integral_sub
        (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
          ((hv_int k).congr (hv_ae (σ k)).symm)).mono_set hsub_ivl)
        (hint_w_ivl.mono_set hsub_ivl), ← hsub_k, ← hsub_γ]; abel
    calc
      ‖((γs (σ k)).toContinuousMap - γ.toContinuousMap) t‖ = ‖γs (σ k) t.1 - γ t.1‖ := by
        simp [ConstSpeedCurve.toContinuousMap_apply]
      _ ≤ ‖γs (σ k) 0 - z₀‖ + ‖∫ s in (0 : ℝ)..t.1, (deriv (γs (σ k)) s - w s)‖ :=
        hdiff ▸ norm_add_le _ _
      _ ≤ ‖γs (σ k) 0 - z₀‖ + ∫ s in Ioo (0 : ℝ) 1, ‖v (σ k) s - w s‖ := by
        gcongr
        rw [intervalIntegral.integral_of_le t.2.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
          integral_congr_ae (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl t.2.2) le_rfl)
            ((hv_ae (σ k)).mono fun _ h ↦ congrArg (· - _) h))]
        exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set
          ((hv_int k).sub hw_int).norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall (Ioo_subset_Ioo le_rfl t.2.2)))
  have hγ_K : γ.curveImage ⊆ K := by
    rw [ConstSpeedCurve.curveImage_def]; rintro _ ⟨t, ht, rfl⟩
    have hpt := tendsto_apply_of_tendsto_continuousMap hunif ⟨t, ht⟩
    simp only [ConstSpeedCurve.toContinuousMap_apply] at hpt
    exact hK.isClosed.mem_of_tendsto hpt (Eventually.of_forall fun k ↦
      hmem (σ k) (by rw [ConstSpeedCurve.curveImage_def]; exact ⟨t, ht, rfl⟩))
  refine ⟨σ, γ, hσ, hγ_K, hunif, ?_, hLp, by rwa [hγ_len], ?_⟩
  · intro α hα
    have hα_pos : 0 < 1 - (α : ℝ) := sub_pos.2 hα
    rw [← NNReal.tendsto_coe, NNReal.coe_zero]
    have hmul : Tendsto (fun k ↦ (2 * B₀) ^ (α : ℝ) *
        (2 * ‖(γs (σ k)).toContinuousMap - γ.toContinuousMap‖) ^ (1 - (α : ℝ))) atTop (𝓝 0) := by
      have hU : Tendsto (fun k ↦ 2 * ‖(γs (σ k)).toContinuousMap - γ.toContinuousMap‖)
          atTop (𝓝 0) := by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hunif).const_mul 2
      simpa [Real.zero_rpow hα_pos.ne'] using
        (hU.rpow_const (Or.inr hα_pos.le)).const_mul ((2 * B₀) ^ (α : ℝ))
    refine squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
      (fun k ↦ NNReal.coe_le_coe.2 (HolderWith.nnholderNorm_le
        (C := Real.toNNReal ((2 * B₀) ^ (α : ℝ) *
          (2 * ‖(γs (σ k)).toContinuousMap - γ.toContinuousMap‖) ^ (1 - (α : ℝ)))) fun s t ↦ ?_))
      (by simpa only [Function.comp_def, Real.toNNReal_zero, NNReal.coe_zero] using
        (NNReal.continuous_coe.comp continuous_real_toNNReal).continuousAt.tendsto.comp hmul)
    set Δ : Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) := fun r ↦ γs (σ k) r.1 - γ r.1
    set U := 2 * ‖(γs (σ k)).toContinuousMap - γ.toContinuousMap‖
    have hlip : ‖Δ s - Δ t‖ ≤ (2 * B₀) * dist s t := by
      have h1 : ‖γs (σ k) s.1 - γs (σ k) t.1‖ ≤ B₀ * dist s t := by
        have h := (γs (σ k)).lipschitzWith_length.dist_le_mul s.1 t.1
        rw [dist_eq_norm, Real.coe_toNNReal _ (γs (σ k)).length_nonneg] at h
        exact h.trans
          (mul_le_mul_of_nonneg_right ((hlen (σ k)).trans (le_max_left B 0)) dist_nonneg)
      have h2 : ‖γ s.1 - γ t.1‖ ≤ B₀ * dist s t := by
        have h := γ.lipschitzWith_length.dist_le_mul s.1 t.1
        rw [dist_eq_norm, Real.coe_toNNReal _ γ.length_nonneg, hγ_len] at h
        exact h.trans (mul_le_mul_of_nonneg_right hL_le dist_nonneg)
      rw [show Δ s - Δ t = (γs (σ k) s.1 - γs (σ k) t.1) - (γ s.1 - γ t.1) by dsimp [Δ]; abel]
      linarith [norm_sub_le (γs (σ k) s.1 - γs (σ k) t.1) (γ s.1 - γ t.1)]
    have hsup : ‖Δ s - Δ t‖ ≤ U := by
      have hle_pt : ∀ r, ‖Δ r‖ ≤ ‖(γs (σ k)).toContinuousMap - γ.toContinuousMap‖ := fun r ↦ by
        simpa [Δ, ConstSpeedCurve.toContinuousMap_apply] using
          ContinuousMap.norm_coe_le_norm ((γs (σ k)).toContinuousMap - γ.toContinuousMap) r
      linarith [norm_sub_le (Δ s) (Δ t), hle_pt s, hle_pt t]
    have hbound : ‖Δ s - Δ t‖ ≤ ((2 * B₀) ^ (α : ℝ) * U ^ (1 - (α : ℝ))) * dist s t ^ (α : ℝ) := by
      rcases eq_or_lt_of_le (norm_nonneg (Δ s - Δ t)) with h0 | hpos
      · rw [← h0]; positivity
      · have hmul_le := mul_le_mul (Real.rpow_le_rpow hpos.le hlip α.coe_nonneg)
          (Real.rpow_le_rpow hpos.le hsup hα_pos.le) (Real.rpow_nonneg hpos.le _)
          (Real.rpow_nonneg (mul_nonneg (by positivity) dist_nonneg) _)
        rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one,
          Real.mul_rpow (by positivity) dist_nonneg] at hmul_le; linarith
    rw [edist_dist, edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (by positivity), ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hbound
  · intro χ hχ _ _
    obtain ⟨C₀, _, hC₀⟩ := bdd_of_continuousOn_Icc (a := (0 : ℝ)) (b := 1)
      (hχ.continuous_deriv le_rfl).continuousOn
    have hint_in : ∀ (f : ℝ → EuclideanSpace ℝ (Fin d)) (K₀ : ℝ),
        AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1)) →
        (∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖f t‖ ≤ K₀) →
        IntegrableOn (fun t ↦ ⟪f t, deriv χ t⟫_ℝ) (Ioo (0 : ℝ) 1) volume := fun f K₀ hf hfb ↦
      Integrable.of_bound (hf.inner (hχ.continuous_deriv le_rfl).aestronglyMeasurable) (K₀ * C₀)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo, hfb] with t ht hfn
            rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul hfn (hC₀ t (Ioo_subset_Icc_self ht))
                (norm_nonneg _) ((norm_nonneg _).trans hfn)))
    have hint_k : ∀ k, IntegrableOn (fun t ↦ ⟪deriv (γs (σ k)) t, deriv χ t⟫_ℝ)
        (Ioo (0 : ℝ) 1) volume := fun k ↦
      hint_in _ (γs (σ k)).length (aestronglyMeasurable_deriv _ _)
        ((γs (σ k)).ae_norm_deriv_eq_length.mono fun _ h ↦ h.le)
    have hint_γ := hint_in _ γ.length (aestronglyMeasurable_deriv _ _)
      (γ.ae_norm_deriv_eq_length.mono fun _ h ↦ h.le)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hL1_int.const_mul C₀)
    have hae_sub : (fun t ↦ ⟪deriv (γs (σ k)) t, deriv χ t⟫_ℝ - ⟪deriv γ t, deriv χ t⟫_ℝ)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ ⟪v (σ k) t - w t, deriv χ t⟫_ℝ := by
      filter_upwards [hv_ae (σ k), hγ_deriv_ae] with _ h1 h2 using by rw [h1, h2, ← inner_sub_left]
    rw [← integral_sub (hint_k k) hint_γ, integral_congr_ae hae_sub]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae (((hint_k k).sub hint_γ).congr hae_sub).norm
      (((hv_int k).sub hw_int).norm.const_mul C₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, mul_comm]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hC₀ t (Ioo_subset_Icc_self ht)) (norm_nonneg _))

/-! ### Shrinking-arc counterexample when `L(γ_n) → 0` -/

private theorem hasDerivAt_fin2 {f g : ℝ → ℝ} {f' g' s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun r : ℝ ↦ WithLp.toLp 2 ![f r, g r]) (WithLp.toLp 2 ![f', g']) s := by
  have hsum := (hf.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (hg.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have hfun : ((fun r : ℝ ↦ f r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      fun r : ℝ ↦ g r • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      fun r ↦ WithLp.toLp 2 ![f r, g r] := funext fun r ↦ by ext i; fin_cases i <;> simp
  have hv : f' • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      g' • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = WithLp.toLp 2 ![f', g'] := by
    ext i; fin_cases i <;> simp
  rwa [hfun, hv] at hsum

private theorem norm_fin2_unit {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ‖WithLp.toLp 2 ![a, b]‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 ![a, b]‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs] using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b])]

private theorem deriv_shrinkingArc_raw (n : ℕ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    deriv (fun r : ℝ ↦ ((n + 1 : ℝ))⁻¹ • WithLp.toLp 2
      ![Real.cos (projIcc 0 1 zero_le_one r), Real.sin (projIcc 0 1 zero_le_one r)]) s =
      ((n + 1 : ℝ))⁻¹ • WithLp.toLp 2 ![-Real.sin s, Real.cos s] := by
  have heq : (fun r : ℝ ↦ ((n + 1 : ℝ))⁻¹ • WithLp.toLp 2
      ![Real.cos (projIcc 0 1 zero_le_one r), Real.sin (projIcc 0 1 zero_le_one r)]) =ᶠ[𝓝 s]
      fun r : ℝ ↦ ((n + 1 : ℝ))⁻¹ • WithLp.toLp 2 ![Real.cos r, Real.sin r] := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    simp only [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hr)]
  have hd : HasDerivAt (fun r : ℝ ↦ ((n + 1 : ℝ))⁻¹ • WithLp.toLp 2 ![Real.cos r, Real.sin r])
      (((n + 1 : ℝ))⁻¹ • WithLp.toLp 2 ![-Real.sin s, Real.cos s]) s :=
    (hasDerivAt_fin2 (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s)).const_smul ((n + 1 : ℝ))⁻¹
  rw [heq.deriv_eq, hd.deriv]

/-- Shrinking unit-radian circular arcs `γ_n(s) = (n + 1)⁻¹ (cos s, sin s)` in `ℝ²`. -/
noncomputable def shrinkingArcSeq (n : ℕ) : ConstSpeedCurve 2 where
  toFun s := ((n + 1 : ℝ))⁻¹ •
    WithLp.toLp 2 ![Real.cos (projIcc 0 1 zero_le_one s), Real.sin (projIcc 0 1 zero_le_one s)]
  eq_projIcc s := by
    simp only [congrArg Subtype.val (projIcc_of_mem zero_le_one (projIcc 0 1 zero_le_one s).2)]
  lipschitzOn := ⟨Real.toNNReal ((n + 1 : ℝ)⁻¹), fun s hs t ht ↦ by
    simp only [projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht,
      edist_dist, dist_eq_norm]
    have hnpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hnpos]
    change ENNReal.ofReal ((n + 1 : ℝ)⁻¹ * _) ≤ ENNReal.ofReal ((n + 1 : ℝ)⁻¹) * ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul hnpos.le]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hnpos.le)
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r : ℝ ↦ WithLp.toLp 2 ![Real.cos r, Real.sin r])
      (f' := fun r : ℝ ↦ WithLp.toLp 2 ![-Real.sin r, Real.cos r]) (s := univ) (C := 1)
      (fun r _ ↦ (hasDerivAt_fin2 (Real.hasDerivAt_cos r) (Real.hasDerivAt_sin r)).hasDerivWithinAt)
      (fun r _ ↦ (norm_fin2_unit (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq r)).le)
      convex_univ (mem_univ t) (mem_univ s)⟩
  const_speed := ⟨((n + 1 : ℝ))⁻¹, by positivity, (ae_restrict_iff' measurableSet_Ioo).2
    (Eventually.of_forall fun s hs ↦ by
      rw [deriv_shrinkingArc_raw n hs, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        norm_fin2_unit (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq s), mul_one])⟩

/-- Counterexample showing weak-* curvature convergence fails when `L(γ_n) → 0`. -/
theorem shrinkingArcSeq_curvatureVec_unbounded :
    (∀ n, (shrinkingArcSeq n).curveImage ⊆ closedBall 0 1) ∧
    (∀ n, (shrinkingArcSeq n).length = ((n + 1 : ℝ))⁻¹ ∧ (shrinkingArcSeq n).length ≤ 1) ∧
    (∀ n, HasVelocityVariationBound (shrinkingArcSeq n) 1) ∧
    (∀ n, (shrinkingArcSeq n).MemH2) ∧
    ∃ f₀ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)),
      ∀ σ : ℕ → ℕ, StrictMono σ →
        ¬ ∃ L : ℝ, Tendsto (fun k ↦ ∫ t in Ioo (0 : ℝ) 1,
          ⟪f₀ (projIcc 0 1 zero_le_one t), (shrinkingArcSeq (σ k)).curvatureVec t⟫_ℝ)
          atTop (𝓝 L) := by
  have hderiv : ∀ n, ∀ s ∈ Ioo (0 : ℝ) 1,
      deriv (shrinkingArcSeq n) s =
        ((n + 1 : ℝ))⁻¹ • WithLp.toLp 2 ![-Real.sin s, Real.cos s] := fun n s hs ↦ by
    change deriv (fun r : ℝ ↦ ((n + 1 : ℝ))⁻¹ • WithLp.toLp 2
      ![Real.cos (projIcc 0 1 zero_le_one r), Real.sin (projIcc 0 1 zero_le_one r)]) s = _
    exact deriv_shrinkingArc_raw n hs
  have hnorm_d : ∀ n, ∀ s ∈ Ioo (0 : ℝ) 1, ‖deriv (shrinkingArcSeq n) s‖ = ((n + 1 : ℝ))⁻¹ :=
    fun n s hs ↦ by
      rw [hderiv n s hs, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        norm_fin2_unit (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq s), mul_one]
  have hlen_eq : ∀ n, (shrinkingArcSeq n).length = ((n + 1 : ℝ))⁻¹ := fun n ↦
    (shrinkingArcSeq n).length_eq_of_ae_speed (by positivity)
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall (hnorm_d n)))
  have hcurv : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 1,
      (shrinkingArcSeq n).curvatureVec t =
        (n + 1 : ℝ) • WithLp.toLp 2 ![-Real.cos t, -Real.sin t] := fun n t ht ↦ by
    rw [ConstSpeedCurve.curvatureVec_def, hnorm_d n t ht, inv_inv]
    have heq : (fun s ↦ ‖deriv (shrinkingArcSeq n) s‖⁻¹ • deriv (shrinkingArcSeq n) s) =ᶠ[𝓝 t]
        fun s ↦ WithLp.toLp 2 ![-Real.sin s, Real.cos s] := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [hnorm_d n s hs, inv_inv, hderiv n s hs, smul_smul, mul_inv_cancel₀ (by positivity),
        one_smul]
    have hdu := hasDerivAt_fin2 (Real.hasDerivAt_sin t).neg (Real.hasDerivAt_cos t)
    rw [heq.deriv_eq]
    change (n + 1 : ℝ) • deriv (fun r ↦ WithLp.toLp 2 ![-Real.sin r, Real.cos r]) t = _
    rw [show (fun r : ℝ ↦ WithLp.toLp 2 ![-Real.sin r, Real.cos r]) =
      fun r ↦ WithLp.toLp 2 ![(-Real.sin) r, Real.cos r] from rfl, hdu.deriv]
  have hH2 : ∀ n, (shrinkingArcSeq n).MemH2 := fun n ↦ by
    rw [ConstSpeedCurve.memH2_def]; intro i
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    let g : ℝ → ℝ := fun s ↦ if i = 0 then ((n + 1 : ℝ))⁻¹ * Real.cos s
      else ((n + 1 : ℝ))⁻¹ * Real.sin s
    have hg : ContDiff ℝ 2 g := by
      fin_cases i
      · exact contDiff_const.mul Real.contDiff_cos
      · exact contDiff_const.mul Real.contDiff_sin
    obtain ⟨w, hw, -, -⟩ := Wkp.exists_two_of_contDiffOn hg.contDiffOn
      (memLp_of_continuousOn_Icc hg.continuous.continuousOn 2)
      (memLp_of_continuousOn_Icc (hg.continuous_deriv (by norm_num)).continuousOn 2)
      (memLp_of_continuousOn_Icc (hg.continuous_iteratedDeriv 2 le_rfl).continuousOn 2)
    refine ⟨w, hw.trans ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun s hs ↦ ?_))⟩
    fin_cases i <;> [
      (change ((n + 1 : ℝ))⁻¹ * Real.cos s = ((n + 1 : ℝ))⁻¹ * Real.cos (projIcc 0 1 zero_le_one s)
       rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)]);
      (change ((n + 1 : ℝ))⁻¹ * Real.sin s = ((n + 1 : ℝ))⁻¹ * Real.sin (projIcc 0 1 zero_le_one s)
       rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)])]
  have hbv : ∀ n, HasVelocityVariationBound (shrinkingArcSeq n) 1 := fun n ↦ by
    obtain ⟨v, hv_ae, hv_var⟩ := (shrinkingArcSeq n).hasVelocityVariationBound_of_memH2 (hH2 n)
    have hcsq : (shrinkingArcSeq n).curvatureSqIntegral = (n + 1 : ℝ) ^ 2 := by
      rw [ConstSpeedCurve.curvatureSqIntegral_def]
      have hae : (fun t ↦ ‖(shrinkingArcSeq n).curvatureVec t‖ ^ 2)
          =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (n + 1 : ℝ) ^ 2 :=
        (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ by
          dsimp only; rw [hcurv n t ht, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
            norm_fin2_unit (by rw [neg_sq, neg_sq]; exact Real.cos_sq_add_sin_sq t), mul_one])
      rw [integral_congr_ae hae, integral_const, measureReal_restrict_apply_univ, measureReal_def,
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, one_mul]
    refine ⟨v, hv_ae, hv_var.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [hlen_eq n, hcsq, Real.sqrt_sq (by positivity), sq, inv_mul_cancel_right₀ (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  refine ⟨fun n _ hmem ↦ ?_,
    fun n ↦ ⟨hlen_eq n, (hlen_eq n).trans_le (inv_le_one_of_one_le₀ (by linarith))⟩, hbv, hH2, ?_⟩
  · rw [ConstSpeedCurve.curveImage_def] at hmem; rcases hmem with ⟨s, _, rfl⟩
    rw [mem_closedBall_zero_iff]
    change ‖((n + 1 : ℝ))⁻¹ • WithLp.toLp 2
      ![Real.cos (projIcc 0 1 zero_le_one s), Real.sin (projIcc 0 1 zero_le_one s)]‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      norm_fin2_unit (Real.cos_sq_add_sin_sq _), mul_one]
    exact inv_le_one_of_one_le₀ (by linarith)
  · let f₀ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) :=
      ⟨fun t ↦ WithLp.toLp 2 ![Real.cos t.1, 0],
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
          fin_cases i
          · exact Real.continuous_cos.comp continuous_subtype_val
          · exact continuous_const)⟩
    refine ⟨f₀, fun σ hσ ⟨L, hL⟩ ↦ ?_⟩
    set c : ℝ := ∫ t in Ioo (0 : ℝ) 1, Real.cos t ^ 2
    have hcos_pos : 0 < Real.cos 1 :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hc_pos : 0 < c := by
      have hconst : ∫ _t in Ioo (0 : ℝ) 1, Real.cos 1 ^ 2 = Real.cos 1 ^ 2 := by
        rw [integral_const, measureReal_restrict_apply_univ, measureReal_def, Real.volume_Ioo,
          sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, one_mul]
      refine lt_of_lt_of_le (sq_pos_of_pos hcos_pos) (hconst ▸ integral_mono_ae (integrable_const _)
        ((Real.continuous_cos.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦
          pow_le_pow_left₀ hcos_pos.le ((Real.strictAntiOn_cos
            (Ioo_subset_Icc_self ⟨ht.1, ht.2.trans (by linarith [Real.pi_gt_three])⟩)
            ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩ ht.2).le) 2)))
    have heval : ∀ k, ∫ t in Ioo (0 : ℝ) 1,
        ⟪f₀ (projIcc 0 1 zero_le_one t), (shrinkingArcSeq (σ k)).curvatureVec t⟫_ℝ =
          -((σ k + 1 : ℝ) * c) := fun k ↦ by
      rw [integral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall
        fun t ht ↦ by
          change ⟪WithLp.toLp 2 ![Real.cos (projIcc 0 1 zero_le_one t), 0],
            (shrinkingArcSeq (σ k)).curvatureVec t⟫_ℝ = -((σ k + 1 : ℝ) * Real.cos t ^ 2)
          rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht), hcurv (σ k) t ht,
            inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
          ring)), integral_neg, integral_const_mul]
    have hL' : Tendsto (fun k ↦ -((σ k + 1 : ℝ) * c)) atTop (𝓝 L) := by simpa only [heval] using hL
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hL').1 (L - 1) (by linarith))
    obtain ⟨m, hm⟩ := exists_nat_gt ((1 - L) / c)
    set k := max N m
    have hkbig : (1 - L) / c < (σ k + 1 : ℝ) := hm.trans_le (by
      have h1 : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right N m
      have h2 : (k : ℝ) ≤ (σ k : ℝ) := by exact_mod_cast hσ.id_le k
      linarith)
    linarith [hN k (le_max_left N m), (div_lt_iff₀ hc_pos).1 hkbig]

end Papers.arxiv_2012_14532
