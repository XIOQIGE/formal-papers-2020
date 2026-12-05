module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Tong, Kei Kobayashi,
   "Entropy-regularized optimal transport on multivariate normal and q-normal distributions",
   arXiv:2012.10623 (submitted 2020-12-19, updated 2021-03-09), https://arxiv.org/abs/2012.10623.
   Original paper copyright (c) 2020-2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2012_10623.GaussianEntropicOT
public import Papers.arxiv_2012_10623.KantorovichEstimator
import PaperLib.InformationTheory.Entropy.Differential
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Entropic.SchroedingerSystem

/-!
# General Entropic Strong Duality for Squared Euclidean Transport

This module proves unconditional strong Legendre--Fenchel duality (Lemma 5.2 in `paper_eng.tex`)
for general
square-integrable probability measures `P, Q` on `EuclideanSpace ℝ ι` with finite differential
entropy, together with the general `-lam` duality gap formula for the unshifted functional
`paperEntropicDualObj`.

## Main declarations

- `entropicTransportCost_sqDistCost_eq_iSup_min`: monotone cost-truncation limit for
  `TauCeti.entropicTransportCost` via weak compactness of couplings and lower semicontinuity.
- `sSup_entropicDualValue_sqDistCost`: strong duality on `TauCeti.entropicDualValue` for the
  unbounded quadratic cost `sqDistCost`.
- `entropicOTCost_ne_bot_of_memLp_two`, `entropicOTCost_ne_top_of_memLp_two`: finiteness of
  `entropicOTCost` for square-integrable probability measures with `relDiffEntropy volume ≠ ⊥`.
- `sSup_correctedEntropicDualObj`, `entropicOTCost_eq_sSup_correctedEntropicDualObj`: unconditional
  general `(P, Q)` strong entropic duality `𝒜_λ(P, Q) = C_λ(P, Q)` under `relDiffEntropy ≠ ⊥`.
- `sSup_paperEntropicDualObj_eq_sub_lam`: exact `-lam` offset for the unshifted functional
  `paperEntropicDualObj` on general `(P, Q)`.

## Source correspondence

- `paper_eng.tex`, Section 5, Lemma 5.2 (L768--778) and
  `README.md#formalization-notes`: `sSup_correctedEntropicDualObj`,
  `entropicOTCost_eq_sSup_correctedEntropicDualObj`, `sSup_paperEntropicDualObj_eq_sub_lam`.
-/

public section

noncomputable section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix.Norms.L2Operator MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2012_10623

/-! ### 1. Monotone Cost Truncation and Unbounded `TauCeti.entropicDualValue` Duality -/

section TruncatedEntropicDuality

private lemma continuous_sqDistCost {ι : Type*} [Fintype ι] :
    Continuous (sqDistCost : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞) := by
  rw [sqDistCost_def]
  exact ENNReal.continuous_ofReal.comp ((continuous_fst.sub continuous_snd).norm.pow 2)

private lemma truncSqDistCost_continuous {ι : Type*} [Fintype ι] (k : ℕ) :
    Continuous (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      min (sqDistCost z) (k : ℝ≥0∞)) :=
  continuous_sqDistCost.min continuous_const

private lemma truncSqDistCost_le_coe {ι : Type*} [Fintype ι] (k : ℕ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    min (sqDistCost z) (k : ℝ≥0∞) ≤ ((k : ℝ≥0) : ℝ≥0∞) := by
  simp

private lemma iSup_truncSqDistCost {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (⨆ k : ℕ, min (sqDistCost z) (k : ℝ≥0∞)) = sqDistCost z := by
  refine le_antisymm (iSup_le fun k ↦ min_le_left _ _) ?_
  obtain ⟨k, hk⟩ := exists_nat_ge (‖z.1 - z.2‖ ^ 2)
  have hle : sqDistCost z ≤ (k : ℝ≥0∞) := by
    rw [sqDistCost_def]
    simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hk
  exact (le_of_eq (min_eq_left hle).symm).trans (le_iSup (fun m : ℕ ↦ min (sqDistCost z) m) k)

/-- Monotone cost-truncation limit for `TauCeti.entropicTransportCost`: for probability measures
`P, Q` on `EuclideanSpace ℝ ι` and `ε > 0`, the unbounded quadratic cost problem equals the
supremum of the bounded truncated problems `z ↦ min (sqDistCost z) (k : ℝ≥0∞)`. -/
theorem entropicTransportCost_sqDistCost_eq_iSup_min {ι : Type*} [Fintype ι]
    (P Q : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε : ℝ≥0} (hε : ε ≠ 0) :
    TauCeti.entropicTransportCost sqDistCost ε P Q =
      ⨆ k : ℕ, TauCeti.entropicTransportCost
        (fun z ↦ min (sqDistCost z) (k : ℝ≥0∞)) ε P Q := by
  let _ : PseudoMetricSpace (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
  let c : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ :=
    fun k z ↦ min (sqDistCost z) (k : ℝ≥0∞)
  have hc_mono : Monotone c := fun k m hkm z ↦
    min_le_min le_rfl (Nat.cast_le.mpr hkm)
  refine le_antisymm ?_ (iSup_le fun k ↦
    TauCeti.entropicTransportCost_mono (fun z ↦ min_le_left _ _) le_rfl)
  set S : ℝ≥0∞ := ⨆ k : ℕ, TauCeti.entropicTransportCost (c k) ε P Q
  let K : Set (ProbabilityMeasure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :=
    {γ | TauCeti.IsCoupling γ.toMeasure P Q}
  have hK_compact : IsCompact K :=
    TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace
      P.toProbabilityMeasure Q.toProbabilityMeasure
  have hK_closed : IsClosed K := hK_compact.isClosed
  let F : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) → ℝ≥0∞ :=
    fun m γ ↦ ∫⁻ z, c m z ∂γ.toMeasure + ε * klDiv γ.toMeasure (P.prod Q)
  have hF_lsc : ∀ m : ℕ, LowerSemicontinuous (F m) := fun m ↦ by
    have h1 : LowerSemicontinuous
        (fun γ : ProbabilityMeasure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
          ∫⁻ z, c m z ∂γ.toMeasure) :=
      TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure
        (truncSqDistCost_continuous m).lowerSemicontinuous
    have hkl : LowerSemicontinuous
        (fun γ : ProbabilityMeasure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
          klDiv γ.toMeasure (P.prod Q)) := by
      have hprod_eq :
          (P.toProbabilityMeasure.prod Q.toProbabilityMeasure).toMeasure = P.prod Q := by
        simp [MeasureTheory.ProbabilityMeasure.toMeasure_prod]
      rw [← hprod_eq]
      exact TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
        (continuous_id.prodMk (continuous_const (y :=
          P.toProbabilityMeasure.prod Q.toProbabilityMeasure)))
    have h2 : LowerSemicontinuous
        (fun γ : ProbabilityMeasure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
          (ε : ℝ≥0∞) * klDiv γ.toMeasure (P.prod Q)) :=
      (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous hkl
        fun _ _ h ↦ mul_le_mul_right h _
    exact h1.add h2
  let A : ℕ → Set (ProbabilityMeasure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :=
    fun m ↦ K ∩ {γ | F m γ ≤ S}
  have hA_anti : ∀ m : ℕ, A (m + 1) ⊆ A m := fun m γ ⟨hγK, hγF⟩ ↦ by
    refine ⟨hγK, ?_⟩
    change F (m + 1) γ ≤ S at hγF
    change F m γ ≤ S
    dsimp only [F] at hγF ⊢
    exact le_trans (add_le_add (lintegral_mono fun z ↦ hc_mono (Nat.le_succ m) z) le_rfl) hγF
  have hA_ne : ∀ m : ℕ, (A m).Nonempty := fun m ↦ by
    obtain ⟨γm, hγm, hopt, _⟩ :=
      TauCeti.exists_isCoupling_lintegral_add_mul_klDiv_eq_entropicTransportCost
        (μ := P) (ν := Q) (truncSqDistCost_continuous m).measurable
        (truncSqDistCost_le_coe m) hε
    have _ : IsProbabilityMeasure γm := hγm.isProbabilityMeasure
    refine ⟨γm.toProbabilityMeasure, hγm, ?_⟩
    change F m γm.toProbabilityMeasure ≤ S
    have hFm : F m γm.toProbabilityMeasure = TauCeti.entropicTransportCost (c m) ε P Q := hopt
    rw [hFm]
    exact le_iSup (fun k : ℕ ↦ TauCeti.entropicTransportCost (c k) ε P Q) m
  have hA_closed : ∀ m : ℕ, IsClosed (A m) := fun m ↦
    hK_closed.inter ((hF_lsc m).isClosed_preimage S)
  have hA0_compact : IsCompact (A 0) :=
    hK_compact.inter_right ((hF_lsc 0).isClosed_preimage S)
  obtain ⟨γ, hγ_inter⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      A hA_anti hA_ne hA0_compact hA_closed
  have hγ0 : γ ∈ A 0 := Set.mem_iInter.mp hγ_inter 0
  have hγK : TauCeti.IsCoupling γ.toMeasure P Q := hγ0.1
  have hF_le : ∀ m : ℕ, F m γ ≤ S := fun m ↦ (Set.mem_iInter.mp hγ_inter m).2
  have hsup_lint : (⨆ m : ℕ, ∫⁻ z, c m z ∂γ.toMeasure) = ∫⁻ z, sqDistCost z ∂γ.toMeasure := by
    rw [← lintegral_iSup (fun m ↦ (truncSqDistCost_continuous m).measurable)
      (fun k m hkm z ↦ hc_mono hkm z)]
    exact lintegral_congr fun z ↦ iSup_truncSqDistCost z
  have hlim_le : ∫⁻ z, sqDistCost z ∂γ.toMeasure + ε * klDiv γ.toMeasure (P.prod Q) ≤ S := by
    rw [← hsup_lint, ENNReal.iSup_add]
    exact iSup_le hF_le
  exact (TauCeti.entropicTransportCost_le hγK sqDistCost ε).trans hlim_le

private lemma integrable_sqDist_prod_of_memLp_two {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) :
    Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2)
      (P.prod Q) := by
  have hsub : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 - z.2) 2 (P.prod Q) :=
    (hP2.comp_measurePreserving MeasureTheory.measurePreserving_fst).sub
      (hQ2.comp_measurePreserving MeasureTheory.measurePreserving_snd)
  exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub

private lemma entropicTransportCost_sqDistCost_ne_top {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) (ε : ℝ≥0) :
    TauCeti.entropicTransportCost sqDistCost ε P Q ≠ ⊤ := by
  refine TauCeti.entropicTransportCost_ne_top_of_lintegral_ne_top ?_ ε
  have h_int := integrable_sqDist_prod_of_memLp_two hP2 hQ2
  rw [sqDistCost_def, ← ofReal_integral_eq_lintegral_ofReal h_int
    (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

private lemma exists_bounded_entropicDualValue_sqDistCost_gt {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) {ε : ℝ≥0} (hε : ε ≠ 0)
    {r : ℝ} (hr : r < (TauCeti.entropicTransportCost sqDistCost ε P Q).toReal) :
    ∃ (φ ψ : EuclideanSpace ℝ ι → ℝ) (C : ℝ),
      Measurable φ ∧ Measurable ψ ∧ (∀ x, |φ x| ≤ C) ∧ (∀ y, |ψ y| ≤ C) ∧
      r < TauCeti.entropicDualValue sqDistCost ε P Q φ ψ := by
  let c : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ :=
    fun k z ↦ min (sqDistCost z) (k : ℝ≥0∞)
  have htop := entropicTransportCost_sqDistCost_ne_top hP2 hQ2 ε
  have hk_ex : ∃ k : ℕ, r < (TauCeti.entropicTransportCost (c k) ε P Q).toReal := by
    rcases lt_or_ge r 0 with hr0 | hr0
    · exact ⟨0, hr0.trans_le ENNReal.toReal_nonneg⟩
    · have hof : ENNReal.ofReal r < TauCeti.entropicTransportCost sqDistCost ε P Q :=
        (ENNReal.ofReal_lt_iff_lt_toReal hr0 htop).2 hr
      rw [entropicTransportCost_sqDistCost_eq_iSup_min P Q hε] at hof
      obtain ⟨k, hk⟩ := lt_iSup_iff.mp hof
      have hkt : TauCeti.entropicTransportCost (c k) ε P Q ≠ ⊤ :=
        TauCeti.entropicTransportCost_ne_top_of_ae_le
          (ae_of_all _ (truncSqDistCost_le_coe k)) ε
      exact ⟨k, (ENNReal.ofReal_lt_iff_lt_toReal hr0 hkt).1 hk⟩
  obtain ⟨k, hk⟩ := hk_ex
  obtain ⟨φ, ψ, C, hφ_meas, hψ_meas, hφC, hψC, hdual_eq⟩ :=
    TauCeti.exists_entropicDualValue_eq_toReal_entropicTransportCost (μ := P) (ν := Q)
      (truncSqDistCost_continuous k).measurable (truncSqDistCost_le_coe k) hε
  have hφ_int : Integrable φ P := .of_bound hφ_meas.aestronglyMeasurable C (ae_of_all _ hφC)
  have hψ_int : Integrable ψ Q := .of_bound hψ_meas.aestronglyMeasurable C (ae_of_all _ hψC)
  have hgibbs_sq : Integrable (TauCeti.entropicGibbsFactor sqDistCost ε φ ψ) (P.prod Q) :=
    TauCeti.integrable_entropicGibbsFactor_of_le measurable_sqDistCost hφ_meas hψ_meas
      (fun x ↦ le_of_abs_le (hφC x)) (fun y ↦ le_of_abs_le (hψC y))
  have hgibbs_ck : Integrable (TauCeti.entropicGibbsFactor (c k) ε φ ψ) (P.prod Q) :=
    TauCeti.integrable_entropicGibbsFactor_of_le (truncSqDistCost_continuous k).measurable
      hφ_meas hψ_meas (fun x ↦ le_of_abs_le (hφC x)) (fun y ↦ le_of_abs_le (hψC y))
  have hgibbs_le : ∫ z, (TauCeti.entropicGibbsFactor sqDistCost ε φ ψ z - 1) ∂P.prod Q ≤
      ∫ z, (TauCeti.entropicGibbsFactor (c k) ε φ ψ z - 1) ∂P.prod Q := by
    refine integral_mono (hgibbs_sq.sub (integrable_const 1))
      (hgibbs_ck.sub (integrable_const 1)) fun z ↦ sub_le_sub_right ?_ 1
    have hck_ne : c k z ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (truncSqDistCost_le_coe k z)
    rw [TauCeti.entropicGibbsFactor_of_ne_top (sqDistCost_ne_top z),
      TauCeti.entropicGibbsFactor_of_ne_top hck_ne]
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ ε.coe_nonneg)
    exact sub_le_sub_left (ENNReal.toReal_mono (sqDistCost_ne_top z) (min_le_left _ _)) _
  have hdual_le : TauCeti.entropicDualValue (c k) ε P Q φ ψ ≤
      TauCeti.entropicDualValue sqDistCost ε P Q φ ψ := by
    rw [TauCeti.entropicDualValue_def, TauCeti.entropicDualValue_def]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hgibbs_le ε.coe_nonneg) _
  exact ⟨φ, ψ, C, hφ_meas, hψ_meas, hφC, hψC, hk.trans_le (hdual_eq.symm.trans_le hdual_le)⟩

/-- Strong duality on canonical `TauCeti.entropicDualValue` for the unbounded quadratic cost
`sqDistCost` and square-integrable probability measures `P, Q`. -/
theorem sSup_entropicDualValue_sqDistCost {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) {ε : ℝ≥0} (hε : ε ≠ 0) :
    sSup {r : ℝ | ∃ (φ ψ : EuclideanSpace ℝ ι → ℝ), Integrable φ P ∧ Integrable ψ Q ∧
        Integrable (TauCeti.entropicGibbsFactor sqDistCost ε φ ψ) (P.prod Q) ∧
        TauCeti.entropicDualValue sqDistCost ε P Q φ ψ = r} =
      (TauCeti.entropicTransportCost sqDistCost ε P Q).toReal := by
  have htop := entropicTransportCost_sqDistCost_ne_top hP2 hQ2 ε
  have h0_mem : TauCeti.entropicDualValue sqDistCost ε P Q 0 0 ∈
      {r : ℝ | ∃ (φ ψ : EuclideanSpace ℝ ι → ℝ), Integrable φ P ∧ Integrable ψ Q ∧
        Integrable (TauCeti.entropicGibbsFactor sqDistCost ε φ ψ) (P.prod Q) ∧
        TauCeti.entropicDualValue sqDistCost ε P Q φ ψ = r} :=
    ⟨0, 0, integrable_zero _ _ _, integrable_zero _ _ _,
      TauCeti.integrable_entropicGibbsFactor_of_le measurable_sqDistCost
        measurable_const measurable_const (fun _ ↦ le_refl 0) (fun _ ↦ le_refl 0), rfl⟩
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, h0_mem⟩ ?_ fun r hr ↦ ?_
  · rintro _ ⟨φ, ψ, hφ, hψ, hexp, rfl⟩
    exact TauCeti.entropicDualValue_le_toReal_entropicTransportCost htop
      measurable_sqDistCost.aemeasurable hε hφ hψ hexp
  · obtain ⟨φ, ψ, C, hφ_meas, hψ_meas, hφC, hψC, hgt⟩ :=
      exists_bounded_entropicDualValue_sqDistCost_gt hP2 hQ2 hε hr
    have hφ_int : Integrable φ P := .of_bound hφ_meas.aestronglyMeasurable C (ae_of_all _ hφC)
    have hψ_int : Integrable ψ Q := .of_bound hψ_meas.aestronglyMeasurable C (ae_of_all _ hψC)
    have hgibbs : Integrable (TauCeti.entropicGibbsFactor sqDistCost ε φ ψ) (P.prod Q) :=
      TauCeti.integrable_entropicGibbsFactor_of_le measurable_sqDistCost hφ_meas hψ_meas
        (fun x ↦ le_of_abs_le (hφC x)) (fun y ↦ le_of_abs_le (hψC y))
    exact ⟨_, ⟨φ, ψ, hφ_int, hψ_int, hgibbs, rfl⟩, hgt⟩

end TruncatedEntropicDuality

/-! ### 2. General Strong Entropic Duality Relative to Lebesgue Measure (Lemma 5.2) -/

section GeneralLebesgueDuality

private lemma integrable_exp_neg_norm_sq {ι : Type*} [Fintype ι] :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-‖x‖ ^ 2)) volume := by
  have h1 : Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp 1 * Real.exp (-(1 * ‖x‖))) volume :=
    (TauCeti.integrable_exp_neg_mul_norm (volume : Measure (EuclideanSpace ℝ ι))
      zero_lt_one).const_mul (Real.exp 1)
  refine Integrable.mono' h1 (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hnn : 0 ≤ ‖x‖ := norm_nonneg x
  have hsq : 0 ≤ (‖x‖ - 1) ^ 2 := sq_nonneg _
  linarith

private lemma relDiffEntropy_ne_top_of_memLp_two {ι : Type*} [Fintype ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP2 : MemLp id 2 P) :
    relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P ≠ ⊤ := by
  classical
  intro htop
  have hbridge := klDiv_multivariateGaussian_eq_neg_relDiffEntropy_add
    hP2 (0 : EuclideanSpace ℝ ι) (Matrix.PosDef.one (n := ι))
  rw [htop, EReal.neg_top, EReal.bot_add] at hbridge
  exact EReal.coe_ennreal_ne_bot _ hbridge

private lemma integrable_rnDeriv_mul_log_of_ne_bot {ι : Type*} [Fintype ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP2 : MemLp id 2 P)
    (hH : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P ≠ ⊥) :
    P ≪ volume ∧ Integrable
      (fun x ↦ (P.rnDeriv volume x).toReal * Real.log (P.rnDeriv volume x).toReal) volume := by
  have hPac : P ≪ volume := by
    by_contra hnot
    exact hH (relDiffEntropy_of_not_absolutelyContinuous hnot)
  have hne_top := relDiffEntropy_ne_top_of_memLp_two hP2
  rw [relDiffEntropy_def] at hH hne_top
  exact ⟨hPac, (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hPac).mpr
    ⟨fun h ↦ hH (by rw [h]; rfl), fun h ↦ hne_top (by rw [h]; rfl)⟩⟩

/-- For square-integrable probability measures `P, Q` with `relDiffEntropy volume ≠ ⊥` and
`0 < lam`, `entropicOTCost` is strictly greater than `⊥`. -/
theorem entropicOTCost_ne_bot_of_memLp_two {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) {lam : ℝ} (hlam : 0 < lam)
    (hHP : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P ≠ ⊥)
    (hHQ : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) Q ≠ ⊥) :
    entropicOTCost (volume.prod volume) sqDistCost lam P Q ≠ ⊥ := by
  obtain ⟨hPac, _⟩ := integrable_rnDeriv_mul_log_of_ne_bot hP2 hHP
  obtain ⟨hQac, _⟩ := integrable_rnDeriv_mul_log_of_ne_bot hQ2 hHQ
  have hP_top := relDiffEntropy_ne_top_of_memLp_two hP2
  have hQ_top := relDiffEntropy_ne_top_of_memLp_two hQ2
  have hbridge := entropicTransportCost_eq_entropicOTCost_add hPac hQac hHP hP_top hHQ hQ_top hlam
  set a : ℝ := lam * ((relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P).toReal +
    (relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) Q).toReal)
  have ha : (lam : EReal) * (relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P +
      relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) Q) = (a : EReal) := by
    rw [← EReal.coe_toReal hP_top hHP, ← EReal.coe_toReal hQ_top hHQ, ← EReal.coe_add,
      ← EReal.coe_mul]
  intro hbot
  rw [hbot, ha, EReal.bot_add] at hbridge
  exact EReal.coe_ennreal_ne_bot _ hbridge

/-- For square-integrable probability measures `P, Q` with `relDiffEntropy volume ≠ ⊥` and
`0 < lam`, `entropicOTCost` is strictly less than `⊤`. -/
theorem entropicOTCost_ne_top_of_memLp_two {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) {lam : ℝ} (hlam : 0 < lam)
    (hHP : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P ≠ ⊥)
    (hHQ : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) Q ≠ ⊥) :
    entropicOTCost (volume.prod volume) sqDistCost lam P Q ≠ ⊤ := by
  obtain ⟨hPac, _⟩ := integrable_rnDeriv_mul_log_of_ne_bot hP2 hHP
  obtain ⟨hQac, _⟩ := integrable_rnDeriv_mul_log_of_ne_bot hQ2 hHQ
  have hP_top := relDiffEntropy_ne_top_of_memLp_two hP2
  have hQ_top := relDiffEntropy_ne_top_of_memLp_two hQ2
  have hle := entropicOTCost_le_lintegral_prod_sub hPac hQac hHP hP_top hHQ hQ_top hlam
  have hprod_ne : ∫⁻ z, sqDistCost z ∂(P.prod Q) ≠ ⊤ := by
    rw [sqDistCost_def, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_sqDist_prod_of_memLp_two hP2 hQ2) (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top ?_ hle
  set a : ℝ := lam * ((relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P).toReal +
    (relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) Q).toReal)
  have ha : (lam : EReal) * (relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P +
      relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) Q) = (a : EReal) := by
    rw [← EReal.coe_toReal hP_top hHP, ← EReal.coe_toReal hQ_top hHQ, ← EReal.coe_add,
      ← EReal.coe_mul]
  rw [ha]
  set m := ∫⁻ z, sqDistCost z ∂(P.prod Q)
  cases hm : m with
  | top => exact absurd hm hprod_ne
  | coe x =>
    rw [show ((x : ℝ≥0∞) : EReal) = ((x : ℝ) : EReal) from rfl, ← EReal.coe_sub]
    exact EReal.coe_ne_top _

private lemma correctedEntropicDualObj_damping_lower_bound {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPac : P ≪ volume) (hQac : Q ≪ volume)
    (hPllr : Integrable (llr P volume) P) (hQllr : Integrable (llr Q volume) Q)
    {lam : ℝ} (hlam : 0 < lam)
    {φ ψ : EuclideanSpace ℝ ι → ℝ} {C : ℝ} (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hφC : ∀ x, |φ x| ≤ C) (hψC : ∀ y, |ψ y| ≤ C)
    (M : ℝ) (hM : 0 ≤ M) :
    let p : EuclideanSpace ℝ ι → ℝ := fun x ↦ (P.rnDeriv volume x).toReal
    let q : EuclideanSpace ℝ ι → ℝ := fun y ↦ (Q.rnDeriv volume y).toReal
    let αM : EuclideanSpace ℝ ι → ℝ := fun x ↦
      if 0 < p x then φ x + lam * Real.log (p x) + lam / 2
      else φ x - lam * (M + ‖x‖ ^ 2) + lam / 2
    let βM : EuclideanSpace ℝ ι → ℝ := fun y ↦
      if 0 < q y then ψ y + lam * Real.log (q y) + lam / 2
      else ψ y - lam * (M + ‖y‖ ^ 2) + lam / 2
    let tail : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun z ↦
      p z.1 * Real.exp (-‖z.2‖ ^ 2) + Real.exp (-‖z.1‖ ^ 2) * q z.2 +
        Real.exp (-‖z.1‖ ^ 2) * Real.exp (-‖z.2‖ ^ 2)
    Integrable αM P ∧ Integrable βM Q ∧
      Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        Real.exp ((αM z.1 + βM z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1)) (volume.prod volume) ∧
      TauCeti.entropicDualValue sqDistCost lam.toNNReal P Q φ ψ +
          lam * ((∫ x, llr P volume x ∂P) + ∫ y, llr Q volume y ∂Q) -
          lam * Real.exp (-M) * Real.exp (2 * C / lam) * ∫ z, tail z ∂(volume.prod volume) ≤
        correctedEntropicDualObj lam P Q αM βM := by
  intro p q αM βM tail
  have hp_meas : Measurable p := (Measure.measurable_rnDeriv P volume).ennreal_toReal
  have hq_meas : Measurable q := (Measure.measurable_rnDeriv Q volume).ennreal_toReal
  have hp_int : Integrable p volume := Measure.integrable_toReal_rnDeriv
  have hq_int : Integrable q volume := Measure.integrable_toReal_rnDeriv
  have hexp1 : Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-‖x‖ ^ 2)) volume :=
    integrable_exp_neg_norm_sq
  have hφ_int : Integrable φ P := .of_bound hφ_meas.aestronglyMeasurable C (ae_of_all _ hφC)
  have hψ_int : Integrable ψ Q := .of_bound hψ_meas.aestronglyMeasurable C (ae_of_all _ hψC)
  have hαM_meas : Measurable αM := Measurable.ite (measurableSet_lt measurable_const hp_meas)
    ((hφ_meas.add (hp_meas.log.const_mul lam)).add measurable_const)
    ((hφ_meas.sub ((measurable_const.add (by fun_prop)).const_mul lam)).add measurable_const)
  have hβM_meas : Measurable βM := Measurable.ite (measurableSet_lt measurable_const hq_meas)
    ((hψ_meas.add (hq_meas.log.const_mul lam)).add measurable_const)
    ((hψ_meas.sub ((measurable_const.add (by fun_prop)).const_mul lam)).add measurable_const)
  have hp_pos_P : ∀ᵐ x ∂P, 0 < p x :=
    ((Measure.rnDeriv_pos hPac).and (hPac (Measure.rnDeriv_lt_top P volume))).mono
      fun x ⟨h1, h2⟩ ↦ ENNReal.toReal_pos h1.ne' h2.ne
  have hq_pos_Q : ∀ᵐ y ∂Q, 0 < q y :=
    ((Measure.rnDeriv_pos hQac).and (hQac (Measure.rnDeriv_lt_top Q volume))).mono
      fun y ⟨h1, h2⟩ ↦ ENNReal.toReal_pos h1.ne' h2.ne
  have hαM_ae : αM =ᵐ[P] fun x ↦ φ x + lam * llr P volume x + lam / 2 :=
    hp_pos_P.mono fun x hpx ↦ by simp only [αM, llr_def, p, hpx, ↓reduceIte]
  have hβM_ae : βM =ᵐ[Q] fun y ↦ ψ y + lam * llr Q volume y + lam / 2 :=
    hq_pos_Q.mono fun y hqy ↦ by simp only [βM, llr_def, q, hqy, ↓reduceIte]
  have hαM_int : Integrable αM P :=
    (((hφ_int.add (hPllr.const_mul lam)).add (integrable_const _)).congr hαM_ae.symm)
  have hβM_int : Integrable βM Q :=
    (((hψ_int.add (hQllr.const_mul lam)).add (integrable_const _)).congr hβM_ae.symm)
  have hαM_val : ∫ x, αM x ∂P =
      (∫ x, φ x ∂P) + lam * (∫ x, llr P volume x ∂P) + lam / 2 := by
    rw [integral_congr_ae hαM_ae]
    have h1 := integral_add (μ := P) (hφ_int.add (hPllr.const_mul lam)) (integrable_const (lam / 2))
    have h2 := integral_add (μ := P) hφ_int (hPllr.const_mul lam)
    dsimp only [Pi.add_apply] at h1 h2
    rw [h1, h2, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hβM_val : ∫ y, βM y ∂Q =
      (∫ y, ψ y ∂Q) + lam * (∫ y, llr Q volume y ∂Q) + lam / 2 := by
    rw [integral_congr_ae hβM_ae]
    have h1 := integral_add (μ := Q) (hψ_int.add (hQllr.const_mul lam)) (integrable_const (lam / 2))
    have h2 := integral_add (μ := Q) hψ_int (hQllr.const_mul lam)
    dsimp only [Pi.add_apply] at h1 h2
    rw [h1, h2, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  let K : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    TauCeti.entropicGibbsFactor sqDistCost lam.toNNReal φ ψ
  have hK_eq : ∀ z, K z = Real.exp ((φ z.1 + ψ z.2 - ‖z.1 - z.2‖ ^ 2) / lam) := fun z ↦ by
    dsimp only [K]
    rw [TauCeti.entropicGibbsFactor_of_ne_top (sqDistCost_ne_top z), toReal_sqDistCost,
      Real.coe_toNNReal lam hlam.le]
  have hK_le : ∀ z, K z ≤ Real.exp (2 * C / lam) := fun z ↦ by
    rw [hK_eq]
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hlam.le)
    have h1 := (le_abs_self (φ z.1)).trans (hφC z.1)
    have h2 := (le_abs_self (ψ z.2)).trans (hψC z.2)
    have h3 : 0 ≤ ‖z.1 - z.2‖ ^ 2 := sq_nonneg _
    linarith
  have hK_meas : Measurable K :=
    TauCeti.measurable_entropicGibbsFactor measurable_sqDistCost hφ_meas hψ_meas
  have hK_int_PQ : Integrable K (P.prod Q) :=
    TauCeti.integrable_entropicGibbsFactor_of_le measurable_sqDistCost hφ_meas hψ_meas
      (fun x ↦ le_of_abs_le (hφC x)) (fun y ↦ le_of_abs_le (hψC y))
  have hpqK_int : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      p z.1 * q z.2 * K z) (volume.prod volume) := by
    refine Integrable.mono' ((hp_int.mul_prod hq_int).const_mul (Real.exp (2 * C / lam)))
      (((hp_meas.comp measurable_fst).mul (hq_meas.comp measurable_snd)).mul
        hK_meas).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    have hnn : 0 ≤ p z.1 * q z.2 * K z := mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg) (TauCeti.entropicGibbsFactor_nonneg z)
    rw [Real.norm_of_nonneg hnn]
    calc p z.1 * q z.2 * K z ≤ p z.1 * q z.2 * Real.exp (2 * C / lam) :=
          mul_le_mul_of_nonneg_left (hK_le z) (mul_nonneg ENNReal.toReal_nonneg
            ENNReal.toReal_nonneg)
      _ = Real.exp (2 * C / lam) * (p z.1 * q z.2) := by ring
  have htail_int : Integrable tail (volume.prod volume) :=
    ((hp_int.mul_prod hexp1).add (hexp1.mul_prod hq_int)).add (hexp1.mul_prod hexp1)
  let gM : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun z ↦ Real.exp ((αM z.1 + βM z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1)
  have hgM_meas : Measurable gM := by
    dsimp only [gM]
    exact (((((hαM_meas.comp measurable_fst).add (hβM_meas.comp measurable_snd)).sub
      (by fun_prop)).div_const lam).sub measurable_const).exp
  let uM : EuclideanSpace ℝ ι → ℝ := fun x ↦ if 0 < p x then p x else Real.exp (-M - ‖x‖ ^ 2)
  let vM : EuclideanSpace ℝ ι → ℝ := fun y ↦ if 0 < q y then q y else Real.exp (-M - ‖y‖ ^ 2)
  have hgM_eq : ∀ z, gM z = uM z.1 * vM z.2 * K z := fun z ↦ by
    have hu_pos : 0 < uM z.1 := by
      dsimp only [uM]
      split_ifs with h
      · exact h
      · exact Real.exp_pos _
    have hv_pos : 0 < vM z.2 := by
      dsimp only [vM]
      split_ifs with h
      · exact h
      · exact Real.exp_pos _
    have hu_α : αM z.1 = φ z.1 + lam * Real.log (uM z.1) + lam / 2 := by
      dsimp only [αM, uM]
      split_ifs
      · rfl
      · rw [Real.log_exp]; ring
    have hv_β : βM z.2 = ψ z.2 + lam * Real.log (vM z.2) + lam / 2 := by
      dsimp only [βM, vM]
      split_ifs
      · rfl
      · rw [Real.log_exp]; ring
    have harg : (αM z.1 + βM z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1 =
        Real.log (uM z.1) + Real.log (vM z.2) + (φ z.1 + ψ z.2 - ‖z.1 - z.2‖ ^ 2) / lam := by
      rw [hu_α, hv_β]; field_simp [hlam.ne']; ring
    dsimp only [gM]
    rw [harg, Real.exp_add, Real.exp_add, Real.exp_log hu_pos, Real.exp_log hv_pos, ← hK_eq]
  have hgM_bound : ∀ z, gM z ≤
      p z.1 * q z.2 * K z + Real.exp (-M) * Real.exp (2 * C / lam) * tail z := fun z ↦ by
    rw [hgM_eq]
    have htail_nn : 0 ≤ tail z := by
      dsimp only [tail]
      positivity [ENNReal.toReal_nonneg (a := P.rnDeriv volume z.1),
        ENNReal.toReal_nonneg (a := Q.rnDeriv volume z.2)]
    have hK_nn : 0 ≤ K z := TauCeti.entropicGibbsFactor_nonneg z
    have hM_le_one : Real.exp (-M) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hM)
    by_cases hp : 0 < p z.1 <;> by_cases hq : 0 < q z.2
    · simp only [uM, vM, hp, hq, ↓reduceIte]
      have : 0 ≤ Real.exp (-M) * Real.exp (2 * C / lam) * tail z := by positivity
      linarith
    · have hq0 : q z.2 = 0 := le_antisymm (not_lt.mp hq) ENNReal.toReal_nonneg
      simp only [uM, vM, hp, hq, ↓reduceIte]
      have hterm : p z.1 * Real.exp (-M - ‖z.2‖ ^ 2) * K z ≤
          Real.exp (-M) * Real.exp (2 * C / lam) * (p z.1 * Real.exp (-‖z.2‖ ^ 2)) := by
        rw [show -M - ‖z.2‖ ^ 2 = -M + -‖z.2‖ ^ 2 by ring, Real.exp_add]
        calc p z.1 * (Real.exp (-M) * Real.exp (-‖z.2‖ ^ 2)) * K z
            ≤ p z.1 * (Real.exp (-M) * Real.exp (-‖z.2‖ ^ 2)) * Real.exp (2 * C / lam) :=
              mul_le_mul_of_nonneg_left (hK_le z) (by positivity)
          _ = Real.exp (-M) * Real.exp (2 * C / lam) * (p z.1 * Real.exp (-‖z.2‖ ^ 2)) := by ring
      have hrest : 0 ≤ Real.exp (-M) * Real.exp (2 * C / lam) *
          (Real.exp (-‖z.1‖ ^ 2) * 0 + Real.exp (-‖z.1‖ ^ 2) * Real.exp (-‖z.2‖ ^ 2)) := by
        positivity
      dsimp only [tail]; rw [hq0]; linarith
    · have hp0 : p z.1 = 0 := le_antisymm (not_lt.mp hp) ENNReal.toReal_nonneg
      simp only [uM, vM, hp, hq, ↓reduceIte]
      have hterm : Real.exp (-M - ‖z.1‖ ^ 2) * q z.2 * K z ≤
          Real.exp (-M) * Real.exp (2 * C / lam) * (Real.exp (-‖z.1‖ ^ 2) * q z.2) := by
        rw [show -M - ‖z.1‖ ^ 2 = -M + -‖z.1‖ ^ 2 by ring, Real.exp_add]
        calc Real.exp (-M) * Real.exp (-‖z.1‖ ^ 2) * q z.2 * K z
            ≤ Real.exp (-M) * Real.exp (-‖z.1‖ ^ 2) * q z.2 * Real.exp (2 * C / lam) :=
              mul_le_mul_of_nonneg_left (hK_le z) (by positivity)
          _ = Real.exp (-M) * Real.exp (2 * C / lam) * (Real.exp (-‖z.1‖ ^ 2) * q z.2) := by ring
      have hrest : 0 ≤ Real.exp (-M) * Real.exp (2 * C / lam) *
          (0 * Real.exp (-‖z.2‖ ^ 2) + Real.exp (-‖z.1‖ ^ 2) * Real.exp (-‖z.2‖ ^ 2)) := by
        positivity
      dsimp only [tail]; rw [hp0]; linarith
    · have hp0 : p z.1 = 0 := le_antisymm (not_lt.mp hp) ENNReal.toReal_nonneg
      have hq0 : q z.2 = 0 := le_antisymm (not_lt.mp hq) ENNReal.toReal_nonneg
      simp only [uM, vM, hp, hq, ↓reduceIte]
      have hterm : Real.exp (-M - ‖z.1‖ ^ 2) * Real.exp (-M - ‖z.2‖ ^ 2) * K z ≤
          Real.exp (-M) * Real.exp (2 * C / lam) *
            (Real.exp (-‖z.1‖ ^ 2) * Real.exp (-‖z.2‖ ^ 2)) := by
        rw [show -M - ‖z.1‖ ^ 2 = -M + -‖z.1‖ ^ 2 by ring,
          show -M - ‖z.2‖ ^ 2 = -M + -‖z.2‖ ^ 2 by ring, Real.exp_add, Real.exp_add]
        calc Real.exp (-M) * Real.exp (-‖z.1‖ ^ 2) *
              (Real.exp (-M) * Real.exp (-‖z.2‖ ^ 2)) * K z
            ≤ Real.exp (-M) * Real.exp (-‖z.1‖ ^ 2) *
                (1 * Real.exp (-‖z.2‖ ^ 2)) * Real.exp (2 * C / lam) := by
              refine mul_le_mul ?_ (hK_le z) hK_nn (by positivity)
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM_le_one
                (Real.exp_pos _).le) (by positivity)
          _ = Real.exp (-M) * Real.exp (2 * C / lam) *
                (Real.exp (-‖z.1‖ ^ 2) * Real.exp (-‖z.2‖ ^ 2)) := by ring
      dsimp only [tail]; rw [hp0, hq0]; simp only [zero_mul, mul_zero, add_zero, zero_add]
      exact hterm
  have hgM_int : Integrable gM (volume.prod volume) := by
    refine Integrable.mono'
      (hpqK_int.add (htail_int.const_mul (Real.exp (-M) * Real.exp (2 * C / lam))))
      hgM_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hgM_bound z
  have hPQ_wd : P.prod Q = ((volume : Measure (EuclideanSpace ℝ ι)).prod volume).withDensity
      (fun z ↦ P.rnDeriv volume z.1 * Q.rnDeriv volume z.2) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P volume hPac,
      ← Measure.withDensity_rnDeriv_eq Q volume hQac]
    exact prod_withDensity (Measure.measurable_rnDeriv P volume)
      (Measure.measurable_rnDeriv Q volume)
  have hdens_meas : Measurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      P.rnDeriv volume z.1 * Q.rnDeriv volume z.2) :=
    ((Measure.measurable_rnDeriv P volume).comp measurable_fst).mul
      ((Measure.measurable_rnDeriv Q volume).comp measurable_snd)
  have hdens_lt_top : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ ι)).prod volume,
      P.rnDeriv volume z.1 * Q.rnDeriv volume z.2 < ⊤ :=
    ((MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (Measure.rnDeriv_lt_top P volume)).and
      (MeasureTheory.Measure.quasiMeasurePreserving_snd.ae
        (Measure.rnDeriv_lt_top Q volume))).mono fun _ ⟨h1, h2⟩ ↦ ENNReal.mul_lt_top h1 h2
  have hpqK_eq : ∫ z, p z.1 * q z.2 * K z ∂volume.prod volume = ∫ z, K z ∂P.prod Q := by
    rw [hPQ_wd, integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt_top]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [p, q]
    rw [ENNReal.toReal_mul, smul_eq_mul]
  have hgM_int_le : ∫ z, gM z ∂volume.prod volume ≤
      (∫ z, K z ∂P.prod Q) +
        Real.exp (-M) * Real.exp (2 * C / lam) * ∫ z, tail z ∂volume.prod volume := by
    calc ∫ z, gM z ∂volume.prod volume
        ≤ ∫ z, (p z.1 * q z.2 * K z +
            Real.exp (-M) * Real.exp (2 * C / lam) * tail z) ∂volume.prod volume :=
          integral_mono hgM_int (hpqK_int.add (htail_int.const_mul _)) hgM_bound
      _ = (∫ z, p z.1 * q z.2 * K z ∂volume.prod volume) +
            Real.exp (-M) * Real.exp (2 * C / lam) * ∫ z, tail z ∂volume.prod volume := by
          rw [integral_add hpqK_int (htail_int.const_mul _), integral_const_mul]
      _ = (∫ z, K z ∂P.prod Q) +
            Real.exp (-M) * Real.exp (2 * C / lam) * ∫ z, tail z ∂volume.prod volume := by
          rw [hpqK_eq]
  have hdual_val : TauCeti.entropicDualValue sqDistCost lam.toNNReal P Q φ ψ =
      (∫ x, φ x ∂P) + (∫ y, ψ y ∂Q) - lam * (∫ z, K z ∂P.prod Q) + lam := by
    rw [TauCeti.entropicDualValue_def, TauCeti.kantorovichDualValue_def,
      Real.coe_toNNReal lam hlam.le, integral_sub hK_int_PQ (integrable_const 1),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  refine ⟨hαM_int, hβM_int, hgM_int, ?_⟩
  rw [correctedEntropicDualObj_def, Measure.volume_eq_prod, hαM_val, hβM_val, hdual_val]
  have hmul_le := mul_le_mul_of_nonneg_left hgM_int_le hlam.le
  linarith

/-- **General strong entropic duality (Lemma 5.2, `.toReal` form)**: for arbitrary
square-integrable probability measures `P, Q` on `EuclideanSpace ℝ ι` with finite differential
entropy (`relDiffEntropy volume ≠ ⊥`) and `0 < lam`, the supremum of `correctedEntropicDualObj`
over `α ∈ L¹(P)` and `β ∈ L¹(Q)` with Lebesgue-integrable Gibbs density equals
`(entropicOTCost (volume.prod volume) sqDistCost lam P Q).toReal`. -/
theorem sSup_correctedEntropicDualObj {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) {lam : ℝ} (hlam : 0 < lam)
    (hHP : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P ≠ ⊥)
    (hHQ : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) Q ≠ ⊥) :
    sSup {r : ℝ | ∃ (α β : EuclideanSpace ℝ ι → ℝ), Integrable α P ∧ Integrable β Q ∧
        Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1)) (volume.prod volume) ∧
        correctedEntropicDualObj lam P Q α β = r} =
      (entropicOTCost (volume.prod volume) sqDistCost lam P Q).toReal := by
  obtain ⟨hPac, hPint⟩ := integrable_rnDeriv_mul_log_of_ne_bot hP2 hHP
  obtain ⟨hQac, hQint⟩ := integrable_rnDeriv_mul_log_of_ne_bot hQ2 hHQ
  have hP_top := relDiffEntropy_ne_top_of_memLp_two hP2
  have hQ_top := relDiffEntropy_ne_top_of_memLp_two hQ2
  have hPllr : Integrable (llr P volume) P := by
    rw [← integrable_rnDeriv_smul_iff hPac]; simpa [llr_def, smul_eq_mul] using hPint
  have hQllr : Integrable (llr Q volume) Q := by
    rw [← integrable_rnDeriv_smul_iff hQac]; simpa [llr_def, smul_eq_mul] using hQint
  have hc_ne_bot := entropicOTCost_ne_bot_of_memLp_two hP2 hQ2 hlam hHP hHQ
  have hc_ne_top := entropicOTCost_ne_top_of_memLp_two hP2 hQ2 hlam hHP hHQ
  have h0_mem : ∃ r, r ∈ {r : ℝ | ∃ (α β : EuclideanSpace ℝ ι → ℝ),
      Integrable α P ∧ Integrable β Q ∧
      Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1)) (volume.prod volume) ∧
      correctedEntropicDualObj lam P Q α β = r} := by
    obtain ⟨hα0, hβ0, hexp0, _⟩ := correctedEntropicDualObj_damping_lower_bound
      hPac hQac hPllr hQllr hlam (φ := 0) (ψ := 0) (C := 0) measurable_const measurable_const
      (fun _ ↦ by simp) (fun _ ↦ by simp) 0 le_rfl
    exact ⟨_, _, _, hα0, hβ0, hexp0, rfl⟩
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt h0_mem ?_ fun r hr ↦ ?_
  · rintro _ ⟨α, β, hα, hβ, hexp, rfl⟩
    have hle := correctedEntropicDualObj_le_entropicOTCost hlam hα hβ hexp
    rw [← EReal.coe_toReal hc_ne_top hc_ne_bot] at hle
    exact EReal.coe_le_coe_iff.mp hle
  · have hbridge := entropicTransportCost_eq_entropicOTCost_add hPac hQac hHP hP_top hHQ hQ_top hlam
    have hP_llr_eq : (relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P).toReal =
        -(∫ x, llr P volume x ∂P) := by
      have h2 := congrArg EReal.toReal (relDiffEntropy_eq_neg_integral_llr hPac hPint)
      rw [EReal.toReal_coe] at h2
      exact h2
    have hQ_llr_eq : (relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) Q).toReal =
        -(∫ y, llr Q volume y ∂Q) := by
      have h2 := congrArg EReal.toReal (relDiffEntropy_eq_neg_integral_llr hQac hQint)
      rw [EReal.toReal_coe] at h2
      exact h2
    have hε : lam.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hlam)
    have ht_ne_top := entropicTransportCost_sqDistCost_ne_top hP2 hQ2 lam.toNNReal
    have htoReal_eq : (TauCeti.entropicTransportCost sqDistCost lam.toNNReal P Q).toReal =
        (entropicOTCost (volume.prod volume) sqDistCost lam P Q).toReal -
          lam * ((∫ x, llr P volume x ∂P) + ∫ y, llr Q volume y ∂Q) := by
      have ht_eq :
          ((TauCeti.entropicTransportCost sqDistCost lam.toNNReal P Q).toReal : EReal) =
            (TauCeti.entropicTransportCost sqDistCost lam.toNNReal P Q : EReal) := by
        rw [← max_eq_left (ENNReal.toReal_nonneg (a :=
            TauCeti.entropicTransportCost sqDistCost lam.toNNReal P Q)),
          ← EReal.coe_ennreal_ofReal, ENNReal.ofReal_toReal ht_ne_top]
      set c : ℝ := (entropicOTCost (volume.prod volume) sqDistCost lam P Q).toReal
      have hc_eq : (c : EReal) = entropicOTCost (volume.prod volume) sqDistCost lam P Q :=
        EReal.coe_toReal hc_ne_top hc_ne_bot
      have hP_eq : ((relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P).toReal : EReal) =
          relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P :=
        EReal.coe_toReal hP_top hHP
      have hQ_eq : ((relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) Q).toReal : EReal) =
          relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) Q :=
        EReal.coe_toReal hQ_top hHQ
      have hring :
          c + lam * (-(∫ x, llr P volume x ∂P) + -(∫ y, llr Q volume y ∂Q)) =
            c - lam * ((∫ x, llr P volume x ∂P) + ∫ y, llr Q volume y ∂Q) := by
        ring
      have hL : ((TauCeti.entropicTransportCost sqDistCost lam.toNNReal P Q).toReal : EReal) =
          ((c - lam * ((∫ x, llr P volume x ∂P) + ∫ y, llr Q volume y ∂Q) : ℝ) : EReal) := by
        conv_lhs =>
          rw [ht_eq, hbridge, ← hc_eq, ← hP_eq, ← hQ_eq, hP_llr_eq, hQ_llr_eq,
            ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add, hring]
      simpa only [EReal.toReal_coe] using congrArg EReal.toReal hL
    have hr' : r - lam * ((∫ x, llr P volume x ∂P) + ∫ y, llr Q volume y ∂Q) <
        (TauCeti.entropicTransportCost sqDistCost lam.toNNReal P Q).toReal := by
      rw [htoReal_eq]; linarith
    obtain ⟨φ, ψ, C, hφ_meas, hψ_meas, hφC, hψC, hgt⟩ :=
      exists_bounded_entropicDualValue_sqDistCost_gt hP2 hQ2 hε hr'
    set S_val := TauCeti.entropicDualValue sqDistCost lam.toNNReal P Q φ ψ +
      lam * ((∫ x, llr P volume x ∂P) + ∫ y, llr Q volume y ∂Q)
    have hgap : 0 < S_val - r := by dsimp only [S_val]; linarith
    let p : EuclideanSpace ℝ ι → ℝ := fun x ↦ (P.rnDeriv volume x).toReal
    let q : EuclideanSpace ℝ ι → ℝ := fun y ↦ (Q.rnDeriv volume y).toReal
    let I_tail : ℝ := ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      (p z.1 * Real.exp (-‖z.2‖ ^ 2) + Real.exp (-‖z.1‖ ^ 2) * q z.2 +
        Real.exp (-‖z.1‖ ^ 2) * Real.exp (-‖z.2‖ ^ 2)) ∂(volume.prod volume)
    let B : ℝ := lam * Real.exp (2 * C / lam) * I_tail
    have hexp_lim : Tendsto (fun M : ℕ ↦ Real.exp (-(M : ℝ)) * B) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).mul_const B
    obtain ⟨M, hM_lt⟩ := (hexp_lim.eventually (gt_mem_nhds hgap)).exists
    obtain ⟨hαM, hβM, hexpM, hlb⟩ := correctedEntropicDualObj_damping_lower_bound
      hPac hQac hPllr hQllr hlam hφ_meas hψ_meas hφC hψC (M : ℝ) (Nat.cast_nonneg M)
    have hlb' : r < S_val - Real.exp (-(M : ℝ)) * B := by linarith
    have hcorr_gt : r < correctedEntropicDualObj lam P Q _ _ :=
      hlb'.trans_le (by
        refine le_trans (le_of_eq ?_) hlb
        dsimp only [S_val, B, I_tail, p, q]; ring)
    exact ⟨_, ⟨_, _, hαM, hβM, hexpM, rfl⟩, hcorr_gt⟩

/-- **General strong entropic duality (Lemma 5.2, `EReal` form)**:
`entropicOTCost (volume.prod volume) sqDistCost lam P Q = 𝒜_λ(P, Q)`. -/
theorem entropicOTCost_eq_sSup_correctedEntropicDualObj {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) {lam : ℝ} (hlam : 0 < lam)
    (hHP : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P ≠ ⊥)
    (hHQ : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) Q ≠ ⊥) :
    entropicOTCost (volume.prod volume) sqDistCost lam P Q =
      ((sSup {r : ℝ | ∃ (α β : EuclideanSpace ℝ ι → ℝ), Integrable α P ∧ Integrable β Q ∧
        Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1)) (volume.prod volume) ∧
        correctedEntropicDualObj lam P Q α β = r} : ℝ) : EReal) := by
  rw [sSup_correctedEntropicDualObj hP2 hQ2 hlam hHP hHQ,
    EReal.coe_toReal (entropicOTCost_ne_top_of_memLp_two hP2 hQ2 hlam hHP hHQ)
      (entropicOTCost_ne_bot_of_memLp_two hP2 hQ2 hlam hHP hHQ)]

/-- General duality shift identity for the unshifted dual functional `paperEntropicDualObj`
relative to Lebesgue measure: for all square-integrable probability measures `P, Q` with finite
differential entropy and `0 < lam`, its supremum equals `C_λ(P, Q) - λ`. -/
theorem sSup_paperEntropicDualObj_eq_sub_lam {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) {lam : ℝ} (hlam : 0 < lam)
    (hHP : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P ≠ ⊥)
    (hHQ : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) Q ≠ ⊥) :
    sSup {r : ℝ | ∃ (α β : EuclideanSpace ℝ ι → ℝ), Integrable α P ∧ Integrable β Q ∧
        Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam)) (volume.prod volume) ∧
        paperEntropicDualObj lam P Q α β = r} =
      (entropicOTCost (volume.prod volume) sqDistCost lam P Q).toReal - lam := by
  let S_paper : Set ℝ :=
    {r : ℝ | ∃ (α β : EuclideanSpace ℝ ι → ℝ), Integrable α P ∧ Integrable β Q ∧
      Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam)) (volume.prod volume) ∧
      paperEntropicDualObj lam P Q α β = r}
  let S_corr : Set ℝ :=
    {r : ℝ | ∃ (α β : EuclideanSpace ℝ ι → ℝ), Integrable α P ∧ Integrable β Q ∧
      Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1)) (volume.prod volume) ∧
      correctedEntropicDualObj lam P Q α β = r}
  have hset : S_paper = (fun r ↦ r - lam) '' S_corr := by
    ext r
    constructor
    · rintro ⟨α, β, hα, hβ, hexp, rfl⟩
      have hshift : ∀ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          (α z.1 + lam + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1 =
            (α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam := fun z ↦ by field_simp [hlam.ne']; ring
      refine ⟨correctedEntropicDualObj lam P Q (fun x ↦ α x + lam) β,
        ⟨fun x ↦ α x + lam, β, hα.add (integrable_const lam), hβ, by simpa [hshift] using hexp,
          rfl⟩, (paperEntropicDualObj_eq_correctedEntropicDualObj_sub hlam.ne' hα).symm⟩
    · rintro ⟨s, ⟨α, β, hα, hβ, hexp, rfl⟩, rfl⟩
      have hshift : ∀ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          ((α z.1 - lam) + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam =
            (α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1 := fun z ↦ by field_simp [hlam.ne']; ring
      have hα' : Integrable (fun x ↦ α x - lam) P := hα.sub (integrable_const lam)
      refine ⟨fun x ↦ α x - lam, β, hα', hβ, by simpa [hshift] using hexp, ?_⟩
      dsimp only
      rw [paperEntropicDualObj_eq_correctedEntropicDualObj_sub (Q := Q) hlam.ne' hα',
        show (fun x ↦ α x - lam + lam) = α from funext fun x ↦ sub_add_cancel _ _]
  rw [show {r : ℝ | ∃ (α β : EuclideanSpace ℝ ι → ℝ), Integrable α P ∧ Integrable β Q ∧
      Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam)) (volume.prod volume) ∧
      paperEntropicDualObj lam P Q α β = r} = S_paper from rfl, hset]
  have hcorr_eq : sSup S_corr = (entropicOTCost (volume.prod volume) sqDistCost lam P Q).toReal :=
    sSup_correctedEntropicDualObj hP2 hQ2 hlam hHP hHQ
  have hc_ne_bot := entropicOTCost_ne_bot_of_memLp_two hP2 hQ2 hlam hHP hHQ
  have hc_ne_top := entropicOTCost_ne_top_of_memLp_two hP2 hQ2 hlam hHP hHQ
  have hS_corr_ne : S_corr.Nonempty := by
    obtain ⟨hPac, hPint⟩ := integrable_rnDeriv_mul_log_of_ne_bot hP2 hHP
    obtain ⟨hQac, hQint⟩ := integrable_rnDeriv_mul_log_of_ne_bot hQ2 hHQ
    have hPllr : Integrable (llr P volume) P := by
      rw [← integrable_rnDeriv_smul_iff hPac]; simpa [llr_def, smul_eq_mul] using hPint
    have hQllr : Integrable (llr Q volume) Q := by
      rw [← integrable_rnDeriv_smul_iff hQac]; simpa [llr_def, smul_eq_mul] using hQint
    obtain ⟨hα0, hβ0, hexp0, _⟩ := correctedEntropicDualObj_damping_lower_bound
      hPac hQac hPllr hQllr hlam (φ := 0) (ψ := 0) (C := 0) measurable_const measurable_const
      (fun _ ↦ by simp) (fun _ ↦ by simp) 0 le_rfl
    exact ⟨_, _, _, hα0, hβ0, hexp0, rfl⟩
  have hS_corr_bdd : BddAbove S_corr :=
    ⟨(entropicOTCost (volume.prod volume) sqDistCost lam P Q).toReal,
      fun s ⟨α, β, hα, hβ, hexp, hs⟩ ↦ by
        have hle := correctedEntropicDualObj_le_entropicOTCost hlam hα hβ hexp
        rw [← EReal.coe_toReal hc_ne_top hc_ne_bot] at hle
        exact hs ▸ EReal.coe_le_coe_iff.mp hle⟩
  have himg_ne : ((fun r ↦ r - lam) '' S_corr).Nonempty := hS_corr_ne.image _
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt himg_ne ?_ fun w hw ↦ ?_
  · rintro _ ⟨s, hs, rfl⟩
    rw [← hcorr_eq]
    exact sub_le_sub_right (le_csSup hS_corr_bdd hs) lam
  · have hw' : w + lam < sSup S_corr := by linarith
    obtain ⟨s, hs, hgt⟩ := exists_lt_of_lt_csSup hS_corr_ne hw'
    exact ⟨s - lam, ⟨s, hs, rfl⟩, by linarith⟩

end GeneralLebesgueDuality

end Papers.arxiv_2012_10623
