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

public import Papers.arxiv_2012_10623.Defs
public import Papers.arxiv_2012_10623.MatrixLogMajorization

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Entropy-Regularized Optimal Transport Between Multivariate Normal Distributions

This module formalizes Sections 2.6 and 3 (through Corollaries 3.3.1 and 3.3.2) of Qijun Tong and
Kei Kobayashi, *Entropy-regularized optimal transport on multivariate normal and $q$-normal
distributions* (`arXiv:2012.10623`), on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers under standard Lean axioms.

## Main declarations

- **Section 2.6 bridge**: `klDiv_prod_eq_boltzmannEntropy_add`,
  `entropicOTPlanObj_add_relDiffEntropy_eq`, `entropicTransportCost_eq_entropicOTCost_add`,
  `entropicOTPlanObj_eq_entropicOTCost_iff_entropicTransportCost`,
  `entropicTransportCost_le_lintegral_prod_sqDist`, `entropicOTCost_le_lintegral_prod_sub`.
- **Quadratic coupling cost & Gaussian max-entropy**: `integral_sqDist_coupling_eq_trace`,
  `lintegral_sqDistCost_eq_ofReal_trace`, `lintegral_sqDistCost_ne_top`,
  `klDiv_multivariateGaussian_eq_neg_relDiffEntropy_add`, `relDiffEntropy_multivariateGaussian`,
  `relDiffEntropy_le_multivariateGaussian`, `relDiffEntropy_eq_multivariateGaussian_iff`.
- **Gaussian entropic OT solution & relative-entropy cost**:
  `instIsProbabilityMeasureJointGaussianCoupling`, `isCoupling_jointGaussianCoupling`,
  `crossCovMatrix_jointGaussianCoupling`, `relDiffEntropy_jointGaussianCoupling`,
  `entropicOTPlanObj_jointGaussianCoupling`,
  `entropicOTPlanObj_eq_add_klDiv_jointGaussianCoupling`,
  `entropicOTPlanObj_jointGaussianCoupling_add_klDiv_le`, `entropicOTCost_multivariateGaussian`,
  `entropicOTPlanObj_eq_entropicOTCost_multivariateGaussian_iff`,
  `entropicTransportCost_multivariateGaussian_eq_entropicOTCost_add`,
  `entropicTransportCost_multivariateGaussian`,
  `entropicTransportCost_multivariateGaussian_eq_sub_log_det`,
  `lintegral_add_mul_klDiv_eq_entropicTransportCost_multivariateGaussian_iff`.
- **Erratum counterexample & spectral/asymptotic/alignment corollaries**:
  `paperGaussianEntropicClosedForm_eq_sub`, `paperGaussianEntropicClosedForm_ne_counterexample`,
  `charpoly_crossCovMatrix_jointGaussianCoupling`,
  `isRoot_charpoly_crossCovMatrix_jointGaussianCoupling`,
  `isRoot_charpoly_crossCovMatrix_strictAnti`,
  `tendsto_crossCovMatrix_jointGaussianCoupling_nhdsWithin_zero`,
  `tendsto_crossCovMatrix_jointGaussianCoupling_atTop`,
  `tendsto_two_mul_smul_crossCovMatrix_jointGaussianCoupling_atTop`,
  `integral_sqDist_jointGaussianCoupling_le`, `gelbrich_le_integral_sqDist_jointGaussianCoupling`,
  `entropicOTCost_multivariateGaussian_aligned_bounds`,
  `entropicTransportCost_multivariateGaussian_aligned_bounds`.

## Source correspondence

- `paper_eng.tex`, Section 2.6 (L220--228 & L459): `klDiv_prod_eq_boltzmannEntropy_add`,
  `entropicOTPlanObj_add_relDiffEntropy_eq`, `entropicTransportCost_eq_entropicOTCost_add`,
  `entropicOTPlanObj_eq_entropicOTCost_iff_entropicTransportCost`,
  `entropicTransportCost_le_lintegral_prod_sqDist`, `entropicOTCost_le_lintegral_prod_sub`.
- `paper_eng.tex`, Lemma 3.1 (L234--252): `integral_sqDist_coupling_eq_trace`.
- `paper_eng.tex`, Lemma 3.2 (L257--261):
  `relDiffEntropy_le_multivariateGaussian`, `relDiffEntropy_eq_multivariateGaussian_iff`.
- `paper_eng.tex`, Theorem 3.3 (L263--414 & L299): `isCoupling_jointGaussianCoupling`,
  `crossCovMatrix_jointGaussianCoupling`, `entropicOTPlanObj_jointGaussianCoupling`,
  `entropicOTPlanObj_jointGaussianCoupling_add_klDiv_le`, `entropicOTCost_multivariateGaussian`,
  `entropicOTPlanObj_eq_entropicOTCost_multivariateGaussian_iff`,
  `entropicTransportCost_multivariateGaussian`, `paperGaussianEntropicClosedForm_ne_counterexample`.
- `paper_eng.tex`, Corollary 3.3.1 and noise-limit remarks (L416--440 & L458--459):
  `charpoly_crossCovMatrix_jointGaussianCoupling`,
  `isRoot_charpoly_crossCovMatrix_jointGaussianCoupling`,
  `isRoot_charpoly_crossCovMatrix_strictAnti`,
  `tendsto_crossCovMatrix_jointGaussianCoupling_nhdsWithin_zero`,
  `tendsto_crossCovMatrix_jointGaussianCoupling_atTop`,
  `tendsto_two_mul_smul_crossCovMatrix_jointGaussianCoupling_atTop`,
  `integral_sqDist_jointGaussianCoupling_le`, `gelbrich_le_integral_sqDist_jointGaussianCoupling`.
- `paper_eng.tex`, Corollary 3.3.2 (L512--583):
  `entropicOTCost_multivariateGaussian_aligned_bounds`,
  `entropicTransportCost_multivariateGaussian_aligned_bounds`.

## Formalization notes

See `README.md#formalization-notes` for the discrepancy in `arXiv:2012.10623` Theorem 3.3
(`paperGaussianEntropicClosedForm_ne_counterexample`).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix.Norms.L2Operator MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2012_10623

/-! ### 1. Section 2.6 Bridge: Shannon-Regularized vs. Relative-Entropy Optimal Transport -/

section Section26Bridge

private lemma ereal_coe_mul_add_coe {ε : ℝ} (hε : 0 < ε) (a : EReal) (r : ℝ) :
    (ε : EReal) * (a + (r : EReal)) = (ε : EReal) * a + ((ε * r : ℝ) : EReal) := by
  induction a using EReal.rec with
  | bot => simp [EReal.coe_mul_bot_of_pos hε]
  | coe x => norm_cast; ring
  | top => rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hε, EReal.top_add_coe]

private lemma ereal_add_coe_sub_coe (a : EReal) (r : ℝ) :
    a + (r : EReal) - (r : EReal) = a := by
  induction a using EReal.rec with
  | bot => simp
  | coe x => norm_cast; ring
  | top => simp

private lemma ereal_le_add_coe_iff {a b : EReal} {r : ℝ} :
    a ≤ b + (r : EReal) ↔ a - (r : EReal) ≤ b := by
  induction a using EReal.rec with
  | bot => simp [EReal.bot_sub]
  | top =>
    induction b using EReal.rec with
    | bot => simp
    | coe y => simp
    | top => simp
  | coe x =>
    induction b using EReal.rec with
    | bot =>
      rw [EReal.bot_add]
      exact iff_of_false (not_le_of_gt (EReal.bot_lt_coe _))
        (by rw [← EReal.coe_sub]; exact not_le_of_gt (EReal.bot_lt_coe _))
    | coe y => norm_cast; constructor <;> intro h <;> linarith
    | top => simp

private lemma ereal_le_sub_coe_iff {a b : EReal} {r : ℝ} :
    a ≤ b - (r : EReal) ↔ a + (r : EReal) ≤ b := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, ereal_le_add_coe_iff, sub_eq_add_neg,
    ← EReal.coe_neg, neg_neg]

private lemma ereal_add_coe_inj {a b : EReal} {r : ℝ} :
    a + (r : EReal) = b + (r : EReal) ↔ a = b :=
  ⟨fun h ↦ by simpa [ereal_add_coe_sub_coe] using congrArg (· - (r : EReal)) h, fun h ↦ h ▸ rfl⟩

private lemma klDiv_prod_eq_boltzmannEntropy_add_general {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {m₁ : Measure X} {m₂ : Measure Y}
    [SigmaFinite m₁] [SigmaFinite m₂] {P : Measure X} {Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP_ac : P ≪ m₁) (hQ_ac : Q ≪ m₂)
    (hP_bot : InformationTheory.relDiffEntropy m₁ P ≠ ⊥)
    (hP_top : InformationTheory.relDiffEntropy m₁ P ≠ ⊤)
    (hQ_bot : InformationTheory.relDiffEntropy m₂ Q ≠ ⊥)
    (hQ_top : InformationTheory.relDiffEntropy m₂ Q ≠ ⊤)
    {γ : Measure (X × Y)} (hγ : TauCeti.IsCoupling γ P Q) :
    (InformationTheory.klDiv γ (P.prod Q) : EReal) =
      TauCeti.boltzmannEntropy (m₁.prod m₂) γ +
        InformationTheory.relDiffEntropy m₁ P + InformationTheory.relDiffEntropy m₂ Q := by
  have := hγ.isProbabilityMeasure
  have hbP : TauCeti.boltzmannEntropy m₁ P ≠ ⊤ ∧ TauCeti.boltzmannEntropy m₁ P ≠ ⊥ := by
    rw [InformationTheory.relDiffEntropy_def] at hP_bot hP_top
    exact ⟨fun h ↦ hP_bot (by simp [h]), fun h ↦ hP_top (by simp [h])⟩
  have hbQ : TauCeti.boltzmannEntropy m₂ Q ≠ ⊤ ∧ TauCeti.boltzmannEntropy m₂ Q ≠ ⊥ := by
    rw [InformationTheory.relDiffEntropy_def] at hQ_bot hQ_top
    exact ⟨fun h ↦ hQ_bot (by simp [h]), fun h ↦ hQ_top (by simp [h])⟩
  have hiP := (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hP_ac).mpr hbP
  have hiQ := (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hQ_ac).mpr hbQ
  have hllrP : Integrable (llr P m₁) P :=
    (MeasureTheory.integrable_rnDeriv_mul_log_iff hP_ac).mp hiP
  have hllrQ : Integrable (llr Q m₂) Q :=
    (MeasureTheory.integrable_rnDeriv_mul_log_iff hQ_ac).mp hiQ
  have heP : InformationTheory.relDiffEntropy m₁ P = ((-∫ x, llr P m₁ x ∂P : ℝ) : EReal) :=
    InformationTheory.relDiffEntropy_eq_neg_integral_llr hP_ac hiP
  have heQ : InformationTheory.relDiffEntropy m₂ Q = ((-∫ y, llr Q m₂ y ∂Q : ℝ) : EReal) :=
    InformationTheory.relDiffEntropy_eq_neg_integral_llr hQ_ac hiQ
  have hwd : P.prod Q =
      (m₁.prod m₂).withDensity (fun z ↦ P.rnDeriv m₁ z.1 * Q.rnDeriv m₂ z.2) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P m₁ hP_ac,
      ← Measure.withDensity_rnDeriv_eq Q m₂ hQ_ac]
    exact prod_withDensity (Measure.measurable_rnDeriv P m₁) (Measure.measurable_rnDeriv Q m₂)
  have hac_equiv : γ ≪ P.prod Q ↔ γ ≪ m₁.prod m₂ := by
    refine ⟨fun h ↦ h.trans (hP_ac.prod hQ_ac), fun hγm ↦ Measure.AbsolutelyContinuous.mk ?_⟩
    intro s hs hPQ
    have hm_rn : Measurable fun z : X × Y ↦ P.rnDeriv m₁ z.1 * Q.rnDeriv m₂ z.2 :=
      ((Measure.measurable_rnDeriv P m₁).comp measurable_fst).mul
        ((Measure.measurable_rnDeriv Q m₂).comp measurable_snd)
    rw [hwd, withDensity_apply _ hs] at hPQ
    rw [setLIntegral_eq_zero_iff' hs hm_rn.aemeasurable] at hPQ
    have hzero_γ : ∀ᵐ z ∂γ, z ∈ s → P.rnDeriv m₁ z.1 * Q.rnDeriv m₂ z.2 = 0 := hγm.ae_le hPQ
    have hpos₁ : ∀ᵐ z ∂γ, 0 < P.rnDeriv m₁ z.1 :=
      hγ.measurePreserving_fst.quasiMeasurePreserving.ae (Measure.rnDeriv_pos hP_ac)
    have hpos₂ : ∀ᵐ z ∂γ, 0 < Q.rnDeriv m₂ z.2 :=
      hγ.measurePreserving_snd.quasiMeasurePreserving.ae (Measure.rnDeriv_pos hQ_ac)
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [hzero_γ, hpos₁, hpos₂] with z hzs h1 h2 hmem
    exact (mul_ne_zero h1.ne' h2.ne') (hzs hmem)
  by_cases hγpq : γ ≪ P.prod Q
  · have hγm : γ ≪ m₁.prod m₂ := hac_equiv.mp hγpq
    have hrn_prod : (P.prod Q).rnDeriv (m₁.prod m₂) =ᵐ[m₁.prod m₂]
        fun z ↦ P.rnDeriv m₁ z.1 * Q.rnDeriv m₂ z.2 :=
      hwd ▸ Measure.rnDeriv_withDensity (m₁.prod m₂)
        (((Measure.measurable_rnDeriv P m₁).comp measurable_fst).mul
          ((Measure.measurable_rnDeriv Q m₂).comp measurable_snd))
    have hpos₁ : ∀ᵐ z ∂γ, 0 < P.rnDeriv m₁ z.1 :=
      hγ.measurePreserving_fst.quasiMeasurePreserving.ae (Measure.rnDeriv_pos hP_ac)
    have hpos₂ : ∀ᵐ z ∂γ, 0 < Q.rnDeriv m₂ z.2 :=
      hγ.measurePreserving_snd.quasiMeasurePreserving.ae (Measure.rnDeriv_pos hQ_ac)
    have hlt₁ : ∀ᵐ z ∂γ, P.rnDeriv m₁ z.1 < ∞ :=
      hγ.measurePreserving_fst.quasiMeasurePreserving.ae
        (hP_ac.ae_le (Measure.rnDeriv_lt_top P m₁))
    have hlt₂ : ∀ᵐ z ∂γ, Q.rnDeriv m₂ z.2 < ∞ :=
      hγ.measurePreserving_snd.quasiMeasurePreserving.ae
        (hQ_ac.ae_le (Measure.rnDeriv_lt_top Q m₂))
    have hllr_prod : llr (P.prod Q) (m₁.prod m₂) =ᵐ[γ]
        fun z ↦ llr P m₁ z.1 + llr Q m₂ z.2 := by
      filter_upwards [hγm.ae_le hrn_prod, hpos₁, hpos₂, hlt₁, hlt₂] with z hprod h1 h2 ht1 ht2
      have h1r : 0 < (P.rnDeriv m₁ z.1).toReal := ENNReal.toReal_pos h1.ne' ht1.ne
      have h2r : 0 < (Q.rnDeriv m₂ z.2).toReal := ENNReal.toReal_pos h2.ne' ht2.ne
      simp only [llr, hprod, ENNReal.toReal_mul]
      exact Real.log_mul h1r.ne' h2r.ne'
    have hllr_add : llr γ (m₁.prod m₂) =ᵐ[γ]
        fun z ↦ llr γ (P.prod Q) z + (llr P m₁ z.1 + llr Q m₂ z.2) := by
      filter_upwards [TauCeti.llr_add_llr hγpq hγm, hllr_prod] with z hz1 hz2
      change llr γ (P.prod Q) z + llr (P.prod Q) (m₁.prod m₂) z = llr γ (m₁.prod m₂) z at hz1
      linarith
    have hW_int : Integrable (fun z : X × Y ↦ llr P m₁ z.1 + llr Q m₂ z.2) γ :=
      hγ.integrable_add_split hllrP hllrQ
    have hW_val : ∫ z, (llr P m₁ z.1 + llr Q m₂ z.2) ∂γ =
        ∫ x, llr P m₁ x ∂P + ∫ y, llr Q m₂ y ∂Q := by
      rw [integral_add (hγ.integrable_comp_fst hllrP) (hγ.integrable_comp_snd hllrQ),
        hγ.integral_comp_fst hllrP.aestronglyMeasurable,
        hγ.integral_comp_snd hllrQ.aestronglyMeasurable]
    have hboltz : TauCeti.boltzmannEntropy (m₁.prod m₂) γ =
        (InformationTheory.klDiv γ (P.prod Q) : EReal) +
          ((∫ x, llr P m₁ x ∂P + ∫ y, llr Q m₂ y ∂Q : ℝ) : EReal) := by
      rw [TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hγm,
        TauCeti.potentialEnergy_congr_ae hllr_add,
        TauCeti.potentialEnergy_add_of_integrable
          (measurable_llr γ (P.prod Q)).aestronglyMeasurable hW_int,
        ← TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hγpq,
        ← TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by simp), hW_val]
    rw [hboltz, heP, heQ]
    have hadd : ∀ a : EReal, ∀ x y : ℝ, a + ((x + y : ℝ) : EReal) +
        ((-x : ℝ) : EReal) + ((-y : ℝ) : EReal) = a := fun a x y ↦ by
      induction a using EReal.rec with
      | bot => simp
      | coe z => norm_cast; ring
      | top => simp
    exact (hadd (InformationTheory.klDiv γ (P.prod Q) : EReal) _ _).symm
  · have hγm : ¬ γ ≪ m₁.prod m₂ := fun h ↦ hγpq (hac_equiv.mpr h)
    rw [InformationTheory.klDiv_of_not_ac hγpq,
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hγm, heP, heQ]
    simp

/-- Decomposition of the joint KL divergence against `P.prod Q` into joint Boltzmann entropy and
the marginal differential entropies of `P` and `Q`. -/
theorem klDiv_prod_eq_boltzmannEntropy_add {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP_ac : P ≪ volume) (hQ_ac : Q ≪ volume)
    (hP_bot : InformationTheory.relDiffEntropy volume P ≠ ⊥)
    (hP_top : InformationTheory.relDiffEntropy volume P ≠ ⊤)
    (hQ_bot : InformationTheory.relDiffEntropy volume Q ≠ ⊥)
    (hQ_top : InformationTheory.relDiffEntropy volume Q ≠ ⊤)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hγ : TauCeti.IsCoupling γ P Q) :
    (InformationTheory.klDiv γ (P.prod Q) : EReal) =
      TauCeti.boltzmannEntropy (volume.prod volume) γ +
        InformationTheory.relDiffEntropy volume P + InformationTheory.relDiffEntropy volume Q :=
  klDiv_prod_eq_boltzmannEntropy_add_general hP_ac hQ_ac hP_bot hP_top hQ_bot hQ_top hγ

private lemma sum_relDiffEntropy_eq {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)}
    (hP_bot : InformationTheory.relDiffEntropy volume P ≠ ⊥)
    (hP_top : InformationTheory.relDiffEntropy volume P ≠ ⊤)
    (hQ_bot : InformationTheory.relDiffEntropy volume Q ≠ ⊥)
    (hQ_top : InformationTheory.relDiffEntropy volume Q ≠ ⊤) :
    InformationTheory.relDiffEntropy volume P + InformationTheory.relDiffEntropy volume Q =
      (((InformationTheory.relDiffEntropy volume P).toReal +
        (InformationTheory.relDiffEntropy volume Q).toReal : ℝ) : EReal) := by
  nth_rw 1 [← EReal.coe_toReal hP_top hP_bot, ← EReal.coe_toReal hQ_top hQ_bot]
  rw [← EReal.coe_add]

private lemma mul_sum_relDiffEntropy_eq {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)}
    (hP_bot : InformationTheory.relDiffEntropy volume P ≠ ⊥)
    (hP_top : InformationTheory.relDiffEntropy volume P ≠ ⊤)
    (hQ_bot : InformationTheory.relDiffEntropy volume Q ≠ ⊥)
    (hQ_top : InformationTheory.relDiffEntropy volume Q ≠ ⊤) (ε : ℝ) :
    (ε : EReal) *
        (InformationTheory.relDiffEntropy volume P +
          InformationTheory.relDiffEntropy volume Q) =
      ((ε * ((InformationTheory.relDiffEntropy volume P).toReal +
        (InformationTheory.relDiffEntropy volume Q).toReal) : ℝ) : EReal) := by
  rw [sum_relDiffEntropy_eq hP_bot hP_top hQ_bot hQ_top, ← EReal.coe_mul]

/-- Plan-level equivalence between relative-entropy optimal transport and Shannon-entropy
regularized optimal transport for absolutely continuous probability marginals with finite
differential entropies and positive regularization `ε`. -/
theorem entropicOTPlanObj_add_relDiffEntropy_eq {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP_ac : P ≪ volume) (hQ_ac : Q ≪ volume)
    (hP_bot : InformationTheory.relDiffEntropy volume P ≠ ⊥)
    (hP_top : InformationTheory.relDiffEntropy volume P ≠ ⊤)
    (hQ_bot : InformationTheory.relDiffEntropy volume Q ≠ ⊥)
    (hQ_top : InformationTheory.relDiffEntropy volume Q ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hγ : TauCeti.IsCoupling γ P Q) :
    ((∫⁻ z, sqDistCost z ∂γ + ε.toNNReal * InformationTheory.klDiv γ (P.prod Q) : ℝ≥0∞) : EReal) =
      entropicOTPlanObj (volume.prod volume) sqDistCost ε γ +
        (ε : EReal) * (InformationTheory.relDiffEntropy volume P +
          InformationTheory.relDiffEntropy volume Q) := by
  by_cases hcost : ∫⁻ z, sqDistCost z ∂γ = ⊤
  · rw [entropicOTPlanObj_def, hcost]
    simp only [ite_true, top_add, EReal.coe_ennreal_top,
      mul_sum_relDiffEntropy_eq hP_bot hP_top hQ_bot hQ_top ε, EReal.top_add_coe]
  · have hε_eq : ((ε.toNNReal : ℝ≥0∞) : EReal) = (ε : EReal) := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal ε hε.le,
        EReal.coe_ennreal_ofReal, max_eq_left hε.le]
    rw [EReal.coe_ennreal_add, EReal.coe_ennreal_mul, hε_eq,
      klDiv_prod_eq_boltzmannEntropy_add hP_ac hQ_ac hP_bot hP_top hQ_bot hQ_top hγ,
      entropicOTPlanObj_eq_add_boltzmannEntropy _ _ _ hcost,
      add_assoc (TauCeti.boltzmannEntropy _ _),
      sum_relDiffEntropy_eq hP_bot hP_top hQ_bot hQ_top, ereal_coe_mul_add_coe hε,
      ← EReal.coe_mul, add_assoc]

/-- Infimum identity relating relative-entropy optimal transport `TauCeti.entropicTransportCost`
and Shannon-entropy regularized optimal transport `entropicOTCost`. -/
theorem entropicTransportCost_eq_entropicOTCost_add {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP_ac : P ≪ volume) (hQ_ac : Q ≪ volume)
    (hP_bot : InformationTheory.relDiffEntropy volume P ≠ ⊥)
    (hP_top : InformationTheory.relDiffEntropy volume P ≠ ⊤)
    (hQ_bot : InformationTheory.relDiffEntropy volume Q ≠ ⊥)
    (hQ_top : InformationTheory.relDiffEntropy volume Q ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    (TauCeti.entropicTransportCost sqDistCost ε.toNNReal P Q : EReal) =
      entropicOTCost (volume.prod volume) sqDistCost ε P Q +
        (ε : EReal) * (InformationTheory.relDiffEntropy volume P +
          InformationTheory.relDiffEntropy volume Q) := by
  have hc₀ := mul_sum_relDiffEntropy_eq hP_bot hP_top hQ_bot hQ_top ε
  rw [hc₀]
  refine le_antisymm ?_ ?_
  · rw [ereal_le_add_coe_iff]
    refine le_entropicOTCost _ _ _ fun γ hγ ↦ ?_
    rw [← ereal_le_add_coe_iff, ← hc₀,
      ← entropicOTPlanObj_add_relDiffEntropy_eq hP_ac hQ_ac hP_bot hP_top hQ_bot hQ_top hε hγ]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (TauCeti.entropicTransportCost_le hγ sqDistCost ε.toNNReal)
  · set c₀ : ℝ := ε * ((InformationTheory.relDiffEntropy volume P).toReal +
      (InformationTheory.relDiffEntropy volume Q).toReal)
    set R := entropicOTCost (volume.prod volume) sqDistCost ε P Q + (c₀ : EReal)
    have hlow : ∀ γ, TauCeti.IsCoupling γ P Q →
        R ≤ ((∫⁻ z, sqDistCost z ∂γ + ε.toNNReal * InformationTheory.klDiv γ (P.prod Q) :
          ℝ≥0∞) : EReal) := fun γ hγ ↦ by
      rw [entropicOTPlanObj_add_relDiffEntropy_eq hP_ac hQ_ac hP_bot hP_top hQ_bot hQ_top hε hγ,
        hc₀]
      exact ereal_le_add_coe_iff.mpr
        (by rw [ereal_add_coe_sub_coe]; exact entropicOTCost_le _ _ _ hγ)
    cases hR : R using EReal.rec with
    | bot => exact bot_le
    | top =>
      have htop : ∀ γ, TauCeti.IsCoupling γ P Q →
          ⊤ ≤ ∫⁻ z, sqDistCost z ∂γ + ε.toNNReal * InformationTheory.klDiv γ (P.prod Q) :=
        fun γ hγ ↦ by
          have h1 := hR ▸ hlow γ hγ
          rw [top_le_iff, ← EReal.coe_ennreal_top, EReal.coe_ennreal_eq_coe_ennreal_iff] at h1
          exact h1.ge
      have hcost_top : TauCeti.entropicTransportCost sqDistCost ε.toNNReal P Q = ⊤ :=
        top_le_iff.mp (TauCeti.le_entropicTransportCost htop)
      rw [hcost_top, EReal.coe_ennreal_top]
    | coe r =>
      rcases le_or_gt r 0 with hr | hr
      · exact (EReal.coe_le_coe_iff.mpr hr).trans (EReal.coe_ennreal_nonneg _)
      · have hr' : ((r.toNNReal : ℝ≥0∞) : EReal) = (r : EReal) := by
          rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal r hr.le,
            EReal.coe_ennreal_ofReal, max_eq_left hr.le]
        rw [← hr', EReal.coe_ennreal_le_coe_ennreal_iff]
        refine TauCeti.le_entropicTransportCost fun γ hγ ↦ ?_
        have h1 := hR ▸ hlow γ hγ
        rwa [← hr', EReal.coe_ennreal_le_coe_ennreal_iff] at h1

/-- A coupling minimizes the Shannon-regularized objective `entropicOTPlanObj` if and only if it
minimizes the relative-entropy regularized objective `TauCeti.entropicTransportCost`. -/
theorem entropicOTPlanObj_eq_entropicOTCost_iff_entropicTransportCost {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP_ac : P ≪ volume) (hQ_ac : Q ≪ volume)
    (hP_bot : InformationTheory.relDiffEntropy volume P ≠ ⊥)
    (hP_top : InformationTheory.relDiffEntropy volume P ≠ ⊤)
    (hQ_bot : InformationTheory.relDiffEntropy volume Q ≠ ⊥)
    (hQ_top : InformationTheory.relDiffEntropy volume Q ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hγ : TauCeti.IsCoupling γ P Q) :
    entropicOTPlanObj (volume.prod volume) sqDistCost ε γ =
        entropicOTCost (volume.prod volume) sqDistCost ε P Q ↔
      ∫⁻ z, sqDistCost z ∂γ + ε.toNNReal * InformationTheory.klDiv γ (P.prod Q) =
        TauCeti.entropicTransportCost sqDistCost ε.toNNReal P Q := by
  have hc₀ := mul_sum_relDiffEntropy_eq hP_bot hP_top hQ_bot hQ_top ε
  rw [← ereal_add_coe_inj (r := ε * ((InformationTheory.relDiffEntropy volume P).toReal +
      (InformationTheory.relDiffEntropy volume Q).toReal)), ← hc₀,
    ← entropicOTPlanObj_add_relDiffEntropy_eq hP_ac hQ_ac hP_bot hP_top hQ_bot hQ_top hε hγ,
    ← entropicTransportCost_eq_entropicOTCost_add hP_ac hQ_ac hP_bot hP_top hQ_bot hQ_top hε,
    EReal.coe_ennreal_eq_coe_ennreal_iff]

/-- Relative-entropy optimal transport cost is upper-bounded by the transport cost of the
independent product coupling `P.prod Q`. -/
theorem entropicTransportCost_le_lintegral_prod_sqDist {ι : Type*} [Fintype ι]
    (P Q : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ε : ℝ≥0) :
    TauCeti.entropicTransportCost sqDistCost ε P Q ≤ ∫⁻ z, sqDistCost z ∂(P.prod Q) :=
  TauCeti.entropicTransportCost_le_lintegral_prod sqDistCost ε

/-- Shannon-regularized optimal transport cost is upper-bounded by the independent product cost
shifted by the marginal differential entropies. -/
theorem entropicOTCost_le_lintegral_prod_sub {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP_ac : P ≪ volume) (hQ_ac : Q ≪ volume)
    (hP_bot : InformationTheory.relDiffEntropy volume P ≠ ⊥)
    (hP_top : InformationTheory.relDiffEntropy volume P ≠ ⊤)
    (hQ_bot : InformationTheory.relDiffEntropy volume Q ≠ ⊥)
    (hQ_top : InformationTheory.relDiffEntropy volume Q ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    entropicOTCost (volume.prod volume) sqDistCost ε P Q ≤
      ((∫⁻ z, sqDistCost z ∂(P.prod Q) : ℝ≥0∞) : EReal) -
        (ε : EReal) * (InformationTheory.relDiffEntropy volume P +
          InformationTheory.relDiffEntropy volume Q) := by
  have hc₀ := mul_sum_relDiffEntropy_eq hP_bot hP_top hQ_bot hQ_top ε
  rw [hc₀, ereal_le_sub_coe_iff, ← hc₀,
    ← entropicTransportCost_eq_entropicOTCost_add hP_ac hQ_ac hP_bot hP_top hQ_bot hQ_top hε]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (entropicTransportCost_le_lintegral_prod_sqDist P Q ε.toNNReal)

end Section26Bridge

/-! ### 2. Quadratic Coupling Cost Decomposition -/

section QuadraticCouplingCost

/-- Exact trace identity for the expected squared Euclidean distance of any coupling of two
finite-second-moment probability measures on `EuclideanSpace ℝ ι`. -/
theorem integral_sqDist_coupling_eq_trace {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : MemLp id 2 P) (hQ : MemLp id 2 Q)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hγ : TauCeti.IsCoupling γ P Q) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ =
      ‖(∫ x, x ∂P) - (∫ y, y ∂Q)‖ ^ 2 +
        (TauCeti.covMatrix P + TauCeti.covMatrix Q -
          (2 : ℝ) • ProbabilityTheory.crossCovMatrix γ Prod.fst Prod.snd).trace := by
  classical
  rw [MeasureTheory.integral_norm_sub_sq_eq_of_isCoupling hγ hP hQ, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Extended-nonnegative squared-distance integral of a coupling of finite-second-moment
probability measures on `EuclideanSpace ℝ ι`. -/
theorem lintegral_sqDistCost_eq_ofReal_trace {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : MemLp id 2 P) (hQ : MemLp id 2 Q)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hγ : TauCeti.IsCoupling γ P Q) :
    ∫⁻ z, sqDistCost z ∂γ =
      ENNReal.ofReal (‖(∫ x, x ∂P) - (∫ y, y ∂Q)‖ ^ 2 +
        (TauCeti.covMatrix P + TauCeti.covMatrix Q -
          (2 : ℝ) • ProbabilityTheory.crossCovMatrix γ Prod.fst Prod.snd).trace) := by
  have _ := hγ.isProbabilityMeasure
  have hsub : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 - z.2) 2 γ :=
    (hP.comp_measurePreserving hγ.measurePreserving_fst).sub
      (hQ.comp_measurePreserving hγ.measurePreserving_snd)
  have hint : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  simp_rw [sqDistCost_def]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _),
    integral_sqDist_coupling_eq_trace hP hQ hγ]

/-- Every coupling of two finite-second-moment probability measures on `EuclideanSpace ℝ ι` has
finite squared-distance transport integral. -/
theorem lintegral_sqDistCost_ne_top {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : MemLp id 2 P) (hQ : MemLp id 2 Q)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hγ : TauCeti.IsCoupling γ P Q) :
    ∫⁻ z, sqDistCost z ∂γ ≠ ⊤ := by
  rw [lintegral_sqDistCost_eq_ofReal_trace hP hQ hγ]
  exact ENNReal.ofReal_ne_top

end QuadraticCouplingCost

/-! ### 3. Multivariate Normal Differential Entropy and Maximum-Entropy Principle -/

section GaussianMaxEntropy

private lemma neZero_volume_euclideanSpace (ι : Type*) [Fintype ι] :
    NeZero (volume : Measure (EuclideanSpace ℝ ι)) :=
  ⟨fun h ↦ isOpen_univ.measure_ne_zero volume Set.univ_nonempty (by rw [h]; rfl)⟩

private lemma tilted_volume_eq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    let f : EuclideanSpace ℝ ι → ℝ :=
      fun x ↦ -⟪x - μ₀, S₀⁻¹.toEuclideanLin (x - μ₀)⟫ / 2
    Integrable (fun x ↦ Real.exp (f x)) volume ∧
      Real.log (∫ x, Real.exp (f x)) =
        (Fintype.card ι : ℝ) / 2 * Real.log (2 * π) + 2⁻¹ * Real.log S₀.det ∧
      (volume : Measure (EuclideanSpace ℝ ι)).tilted f = multivariateGaussian μ₀ S₀ := by
  intro f
  set c : ℝ := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2)
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos hS₀.det_pos _)
  have hpdf_eq (x : EuclideanSpace ℝ ι) :
      TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀ x = c * Real.exp (f x) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hpdf_lint : ∫⁻ x, TauCeti.Probability.multivariateGaussianPDF μ₀ S₀ x ∂volume = 1 := by
    have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hS₀ μ₀
    have huniv : (multivariateGaussian μ₀ S₀) Set.univ = 1 := measure_univ
    rw [hm, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
    exact huniv
  have hpdf_int : Integrable (TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀) volume :=
    (lintegral_ofReal_ne_top_iff_integrable
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ₀ S₀).aestronglyMeasurable
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ₀ S₀))).mp <| by
      simpa [TauCeti.Probability.multivariateGaussianPDF_def] using
        (hpdf_lint.trans_ne ENNReal.one_ne_top)
  have hpdf_one : ∫ x, TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀ x = 1 := by
    have hof :
        ENNReal.ofReal (∫ x, TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀ x) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hpdf_int
        (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ₀ S₀))]
      simpa [TauCeti.Probability.multivariateGaussianPDF_def] using hpdf_lint
    have hnn : 0 ≤ ∫ x, TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀ x :=
      integral_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ₀ S₀)
    simpa [ENNReal.ofReal_eq_one] using hof
  have hexp_eq : (fun x ↦ Real.exp (f x)) =
      fun x ↦ c⁻¹ * TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀ x :=
    funext fun x ↦ by
      rw [hpdf_eq, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have hf_exp : Integrable (fun x ↦ Real.exp (f x)) volume :=
    hexp_eq ▸ hpdf_int.const_mul c⁻¹
  have hZ : ∫ x, Real.exp (f x) = c⁻¹ := by
    rw [hexp_eq, integral_const_mul, hpdf_one, mul_one]
  refine ⟨hf_exp, ?_, ?_⟩
  · rw [hZ, Real.log_inv]
    dsimp only [c]
    rw [Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
        (Real.rpow_pos_of_pos hS₀.det_pos _).ne',
      Real.log_rpow (by positivity), Real.log_rpow hS₀.det_pos]
    ring
  · rw [Measure.tilted, hZ, TauCeti.Probability.multivariateGaussian_eq_withDensity hS₀ μ₀]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
    dsimp only
    rw [hpdf_eq, div_inv_eq_mul, mul_comm]

/-- **Multivariate Gaussian Boltzmann--KL bridge**: for any square-integrable probability measure
`R` on `EuclideanSpace ℝ ι` and nondegenerate reference Gaussian `multivariateGaussian μ₀ S₀`,
`klDiv R (multivariateGaussian μ₀ S₀)` equals `-relDiffEntropy volume R` plus the cross-entropy
expectation of `-log (pdf_{μ₀, S₀})` under `R`. -/
theorem klDiv_multivariateGaussian_eq_neg_relDiffEntropy_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure R] (hR : MemLp id 2 R)
    (μ₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    (InformationTheory.klDiv R (multivariateGaussian μ₀ S₀) : EReal) =
      -InformationTheory.relDiffEntropy volume R +
        ((2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * π) + Real.log S₀.det +
          (S₀⁻¹ * TauCeti.covMatrix R).trace +
          ⟪(∫ x, x ∂R) - μ₀, S₀⁻¹.toEuclideanLin ((∫ x, x ∂R) - μ₀)⟫) : ℝ) : EReal) := by
  have := neZero_volume_euclideanSpace ι
  obtain ⟨hf_exp, hZ, htilt⟩ := tilted_volume_eq_multivariateGaussian μ₀ hS₀
  set f : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ -⟪x - μ₀, S₀⁻¹.toEuclideanLin (x - μ₀)⟫ / 2
  have hf_int : Integrable f R :=
    (InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two hR S₀⁻¹ μ₀).neg.div_const 2
  have hbridge := TauCeti.klDiv_tilted_eq_boltzmannEntropy (m := (volume : Measure _)) (μ := R)
    hf_exp hf_int
  have hint_eq : ∫ x, f x ∂R =
      -2⁻¹ * ((S₀⁻¹ * TauCeti.covMatrix R).trace +
        ⟪(∫ y, y ∂R) - μ₀, S₀⁻¹.toEuclideanLin ((∫ y, y ∂R) - μ₀)⟫) := by
    have hf' : f = fun x ↦ -2⁻¹ * ⟪x - μ₀, S₀⁻¹.toEuclideanLin (x - μ₀)⟫ :=
      funext fun _ ↦ by dsimp only [f]; ring
    rw [hf', integral_const_mul,
      InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add hR hS₀.inv.isHermitian μ₀]
  rw [htilt, hZ, hint_eq, probReal_univ, one_mul,
    show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.add_sub_cancel_right,
    show TauCeti.boltzmannEntropy (volume : Measure _) R =
      -InformationTheory.relDiffEntropy volume R from by
      rw [InformationTheory.relDiffEntropy_def, neg_neg],
    sub_eq_add_neg, ← EReal.coe_neg, add_assoc, ← EReal.coe_add] at hbridge
  rw [hbridge]; congr 2; ring

/-- Closed-form Shannon differential entropy of a nondegenerate multivariate normal distribution
`N(μ, S)` on `EuclideanSpace ℝ ι`:
`relDiffEntropy volume (multivariateGaussian μ S) = (card ι / 2) * (log(2π) + 1) + 2⁻¹ * log det S`.
-/
theorem relDiffEntropy_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    InformationTheory.relDiffEntropy volume (multivariateGaussian μ S) =
      (((Fintype.card ι : ℝ) / 2 * (Real.log (2 * π) + 1) + 2⁻¹ * Real.log S.det : ℝ) : EReal) := by
  have hbridge := klDiv_multivariateGaussian_eq_neg_relDiffEntropy_add
    (R := multivariateGaussian μ S) IsGaussian.memLp_two_id μ hS
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  rw [InformationTheory.klDiv_self, EReal.coe_ennreal_zero,
    TauCeti.Probability.covMatrix_multivariateGaussian μ hS.posSemidef,
    integral_id_multivariateGaussian, hinv, Matrix.trace_one, sub_self, map_zero,
    inner_zero_right, add_zero] at hbridge
  have hneg := congrArg Neg.neg (EReal.sub_coe_eq_iff_eq_add_coe.mpr hbridge)
  rw [EReal.neg_sub_coe, neg_neg, sub_zero] at hneg
  rw [← hneg]; congr 1; ring

private lemma klDiv_multivariateGaussian_eq_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure R] (hR : MemLp id 2 R)
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hmean : ∫ x, x ∂R = μ) (hcov : TauCeti.covMatrix R = S) :
    InformationTheory.relDiffEntropy volume R =
      InformationTheory.relDiffEntropy volume (multivariateGaussian μ S) -
        (InformationTheory.klDiv R (multivariateGaussian μ S) : EReal) := by
  have hbridge := klDiv_multivariateGaussian_eq_neg_relDiffEntropy_add hR μ hS
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  rw [hmean, hcov, hinv, Matrix.trace_one, sub_self, map_zero, inner_zero_right,
    add_zero] at hbridge
  have hneg := congrArg Neg.neg (EReal.sub_coe_eq_iff_eq_add_coe.mpr hbridge)
  have hcoeff : 2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * π) + Real.log S.det +
      (Fintype.card ι : ℝ)) =
      (Fintype.card ι : ℝ) / 2 * (Real.log (2 * π) + 1) + 2⁻¹ * Real.log S.det := by ring
  rw [EReal.neg_sub_coe, neg_neg, hcoeff, ← relDiffEntropy_multivariateGaussian μ hS] at hneg
  exact hneg.symm

/-- **Multivariate Gaussian maximum-entropy inequality**: among all square-integrable probability
measures `R` on `EuclideanSpace ℝ ι` with mean `μ` and positive-definite covariance `S`,
`multivariateGaussian μ S` maximizes Shannon differential entropy. -/
theorem relDiffEntropy_le_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure R] (hR : MemLp id 2 R)
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hmean : ∫ x, x ∂R = μ) (hcov : TauCeti.covMatrix R = S) :
    InformationTheory.relDiffEntropy volume R ≤
      InformationTheory.relDiffEntropy volume (multivariateGaussian μ S) := by
  rw [klDiv_multivariateGaussian_eq_sub hR hS hmean hcov]
  exact EReal.sub_le_of_le_add (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))

/-- **Equality characterization for multivariate Gaussian maximum entropy**: under fixed mean `μ`
and positive-definite covariance `S`, `relDiffEntropy volume R` attains the Gaussian maximum if
and only if `R = multivariateGaussian μ S`. -/
theorem relDiffEntropy_eq_multivariateGaussian_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure R] (hR : MemLp id 2 R)
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hmean : ∫ x, x ∂R = μ) (hcov : TauCeti.covMatrix R = S) :
    InformationTheory.relDiffEntropy volume R =
        InformationTheory.relDiffEntropy volume (multivariateGaussian μ S) ↔
      R = multivariateGaussian μ S := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
  rw [klDiv_multivariateGaussian_eq_sub hR hS hmean hcov,
    relDiffEntropy_multivariateGaussian μ hS] at heq
  set c : ℝ := (Fintype.card ι : ℝ) / 2 * (Real.log (2 * π) + 1) + 2⁻¹ * Real.log S.det
  set D := InformationTheory.klDiv R (multivariateGaussian μ S)
  rcases eq_or_ne D ∞ with hD | hD
  · rw [hD, EReal.coe_ennreal_top, EReal.sub_top] at heq
    exact absurd heq (EReal.bot_lt_coe c).ne
  · rw [← EReal.coe_ennreal_toReal hD, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at heq
    have hD0 : D = 0 := by
      rw [← ENNReal.ofReal_toReal hD, show D.toReal = 0 by linarith, ENNReal.ofReal_zero]
    exact InformationTheory.klDiv_eq_zero_iff.mp hD0

end GaussianMaxEntropy

/-! ### 4. Theorem 3.3: Optimal Gaussian Coupling, Closed Form, Uniqueness, and Counterexample -/

section GaussianOptimalCoupling

/-- The optimal joint Gaussian coupling `jointGaussianCoupling lam μ₁ μ₂ S₁ S₂` is a probability
measure. -/
instance instIsProbabilityMeasureJointGaussianCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) :
    IsProbabilityMeasure (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) := by
  rw [jointGaussianCoupling_def]
  infer_instance

private lemma isGaussian_jointGaussianCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) :
    IsGaussian (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) := by
  rw [jointGaussianCoupling_def]
  change IsGaussian ((multivariateGaussian _ _).map (EuclideanSpace.sumEquivProd :
    EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
  infer_instance

/-- For `0 < lam` and positive definite `S₁, S₂`, `jointGaussianCoupling lam μ₁ μ₂ S₁ S₂` is a
valid coupling of `multivariateGaussian μ₁ S₁` and `multivariateGaussian μ₂ S₂`. -/
theorem isCoupling_jointGaussianCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : 0 < lam) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    TauCeti.IsCoupling (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂)
      (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) := by
  have hpsd : (jointCovOpt lam S₁ S₂).PosSemidef := (posDef_jointCovOpt hlam hS₁ hS₂).posSemidef
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, jointGaussianCoupling_def, Measure.map_map (by fun_prop) (by fun_prop)]
    change (multivariateGaussian _ _).map (fun x ↦ WithLp.toLp 2 fun k ↦ x (Sum.inl k)) = _
    rw [TauCeti.Probability.map_comp_multivariateGaussian _ hpsd Sum.inl]
    congr 1; ext i j; simp [jointCovOpt_def]
  · rw [Measure.snd, jointGaussianCoupling_def, Measure.map_map (by fun_prop) (by fun_prop)]
    change (multivariateGaussian _ _).map (fun x ↦ WithLp.toLp 2 fun k ↦ x (Sum.inr k)) = _
    rw [TauCeti.Probability.map_comp_multivariateGaussian _ hpsd Sum.inr]
    congr 1; ext i j; simp [jointCovOpt_def]

/-- The cross-covariance matrix of `jointGaussianCoupling lam μ₁ μ₂ S₁ S₂` equals
`crossCovOpt lam S₁ S₂`. -/
theorem crossCovMatrix_jointGaussianCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : 0 < lam) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ProbabilityTheory.crossCovMatrix
        (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) Prod.fst Prod.snd =
      crossCovOpt lam S₁ S₂ := by
  have hpsd : (jointCovOpt lam S₁ S₂).PosSemidef := (posDef_jointCovOpt hlam hS₁ hS₂).posSemidef
  ext i j
  have hfst_eq : (fun ω : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ω.1.ofLp i) ∘
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)) =
      fun x ↦ x.ofLp (Sum.inl i) := rfl
  have hsnd_eq : (fun ω : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ω.2.ofLp j) ∘
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)) =
      fun x ↦ x.ofLp (Sum.inr j) := rfl
  rw [ProbabilityTheory.crossCovMatrix_apply, jointGaussianCoupling_def,
    covariance_map (by fun_prop) (by fun_prop) (by fun_prop), hfst_eq, hsnd_eq,
    covariance_eval_multivariateGaussian
      (μ := EuclideanSpace.sumEquivProd.symm (μ₁, μ₂)) hpsd (Sum.inl i) (Sum.inr j)]
  simp [jointCovOpt_def]

private lemma measurePreserving_sumEquivProd {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] :
    MeasurePreserving (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂))
      volume (volume.prod volume) :=
  (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ ι₁) (EuclideanSpace ℝ ι₂)).comp
    (LinearIsometryEquiv.measurePreserving
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : ι₁ ⊕ ι₂ ↦ ℝ)))

private lemma relDiffEntropy_map_measurableEquiv {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {m : Measure X} {μ : Measure X} [SigmaFinite m] [SigmaFinite μ]
    (e : X ≃ᵐ Y) (hac : μ ≪ m) :
    InformationTheory.relDiffEntropy (m.map e) (μ.map e) =
      InformationTheory.relDiffEntropy m μ := by
  have _ := e.measurableEmbedding.sigmaFinite_map (μ := m)
  have _ := e.measurableEmbedding.sigmaFinite_map (μ := μ)
  rw [InformationTheory.relDiffEntropy_def, InformationTheory.relDiffEntropy_def,
    TauCeti.boltzmannEntropy_of_absolutelyContinuous
      (e.measurableEmbedding.absolutelyContinuous_map hac),
    TauCeti.boltzmannEntropy_of_absolutelyContinuous hac,
    TauCeti.potentialEnergy_map (by fun_prop) e.measurable.aemeasurable]
  congr 1
  exact TauCeti.potentialEnergy_congr_ae
    ((e.measurableEmbedding.rnDeriv_map μ m).mono fun x hx ↦ by simp [hx])

/-- Differential entropy of `jointGaussianCoupling lam μ₁ μ₂ S₁ S₂` relative to Lebesgue product
measure `volume.prod volume`. -/
theorem relDiffEntropy_jointGaussianCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : 0 < lam) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    InformationTheory.relDiffEntropy (volume.prod volume)
        (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) =
      (((Fintype.card ι : ℝ) * (Real.log (2 * π) + 1) +
        2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * lam) +
          Real.log (symCrossCovOpt lam S₁ S₂).det) : ℝ) : EReal) := by
  set e : EuclideanSpace ℝ (ι ⊕ ι) ≃ᵐ EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)).toHomeomorph.toMeasurableEquiv
  have he_mp : MeasurePreserving e volume (volume.prod volume) := measurePreserving_sumEquivProd
  have hJ : (jointCovOpt lam S₁ S₂).PosDef := posDef_jointCovOpt hlam hS₁ hS₂
  have hac : multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ₁, μ₂))
      (jointCovOpt lam S₁ S₂) ≪ volume :=
    InformationTheory.multivariateGaussian_absolutelyContinuous_volume _ hJ
  have hrel : InformationTheory.relDiffEntropy (volume.prod volume)
      (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) =
      InformationTheory.relDiffEntropy volume
        (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ₁, μ₂))
          (jointCovOpt lam S₁ S₂)) := by
    rw [jointGaussianCoupling_def, ← he_mp.map_eq]
    exact relDiffEntropy_map_measurableEquiv e hac
  rw [hrel, relDiffEntropy_multivariateGaussian _ hJ, det_jointCovOpt lam hS₁ hS₂,
    Real.log_mul (pow_ne_zero _ (by positivity))
      (posDef_symCrossCovOpt hlam.le hS₁ hS₂).det_pos.ne',
    Real.log_pow, Fintype.card_sum]
  congr 1; push_cast; ring

/-- Exact closed-form evaluation of `entropicOTPlanObj` on `jointGaussianCoupling lam μ₁ μ₂ S₁ S₂`.
-/
theorem entropicOTPlanObj_jointGaussianCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : 0 < lam) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    entropicOTPlanObj (volume.prod volume) sqDistCost (4 * lam)
        (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) =
      (gaussianEntropicClosedForm lam μ₁ μ₂ S₁ S₂ : EReal) := by
  have hP : MemLp id 2 (multivariateGaussian μ₁ S₁) := IsGaussian.memLp_two_id
  have hQ : MemLp id 2 (multivariateGaussian μ₂ S₂) := IsGaussian.memLp_two_id
  have hγ := isCoupling_jointGaussianCoupling hlam μ₁ μ₂ hS₁ hS₂
  have hcost_eq := lintegral_sqDistCost_eq_ofReal_trace hP hQ hγ
  have hcost_ne : ∫⁻ z, sqDistCost z ∂(jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) ≠ ⊤ :=
    lintegral_sqDistCost_ne_top hP hQ hγ
  rw [integral_id_multivariateGaussian, integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian μ₁ hS₁.posSemidef,
    TauCeti.Probability.covMatrix_multivariateGaussian μ₂ hS₂.posSemidef,
    crossCovMatrix_jointGaussianCoupling hlam μ₁ μ₂ hS₁ hS₂] at hcost_eq
  have htr_sub : (S₁ + S₂ - (2 : ℝ) • crossCovOpt lam S₁ S₂).trace =
      (S₁ + S₂ - (2 : ℝ) • buresInnerMatrix lam S₁ S₂).trace + 2 * lam * Fintype.card ι := by
    rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, trace_crossCovOpt lam hS₁]
    ring
  rw [htr_sub] at hcost_eq
  have hnn : 0 ≤ ‖μ₁ - μ₂‖ ^ 2 +
      ((S₁ + S₂ - (2 : ℝ) • buresInnerMatrix lam S₁ S₂).trace + 2 * lam * Fintype.card ι) := by
    have h0 := integral_sqDist_coupling_eq_trace hP hQ hγ
    rw [integral_id_multivariateGaussian, integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian μ₁ hS₁.posSemidef,
      TauCeti.Probability.covMatrix_multivariateGaussian μ₂ hS₂.posSemidef,
      crossCovMatrix_jointGaussianCoupling hlam μ₁ μ₂ hS₁ hS₂, htr_sub] at h0
    rw [← h0]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  rw [entropicOTPlanObj_of_ne_top _ _ _ hcost_ne, hcost_eq,
    EReal.coe_ennreal_ofReal, max_eq_left hnn,
    relDiffEntropy_jointGaussianCoupling hlam μ₁ μ₂ hS₁ hS₂,
    ← EReal.coe_mul, ← EReal.coe_sub, gaussianEntropicClosedForm_def]
  congr 1
  dsimp only
  ring

private noncomputable def optAlpha {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  -(2⁻¹ : ℝ) * jointInvQuadLeft lam S₁ S₂ (x - μ₁) + (2 * lam)⁻¹ * ⟪x, μ₁ - μ₂⟫

private noncomputable def optBeta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) : ℝ :=
  -(2⁻¹ : ℝ) * jointInvQuadRight lam S₁ S₂ (y - μ₂) - (2 * lam)⁻¹ * ⟪y, μ₁ - μ₂⟫

private lemma neZero_volume_prod_euclideanSpace (ι : Type*) [Fintype ι] :
    NeZero ((volume : Measure (EuclideanSpace ℝ ι)).prod
      (volume : Measure (EuclideanSpace ℝ ι))) := by
  have _ := neZero_volume_euclideanSpace ι
  refine ⟨fun h ↦ ?_⟩
  have huniv : ((volume : Measure (EuclideanSpace ℝ ι)).prod
      (volume : Measure (EuclideanSpace ℝ ι))) (Set.univ ×ˢ Set.univ) = 0 := by
    simp [Set.univ_prod_univ, h]
  rw [Measure.prod_prod, mul_eq_zero] at huniv
  rcases huniv with h1 | h1
  · exact NeZero.ne (volume : Measure (EuclideanSpace ℝ ι)) (Measure.measure_univ_eq_zero.mp h1)
  · exact NeZero.ne (volume : Measure (EuclideanSpace ℝ ι)) (Measure.measure_univ_eq_zero.mp h1)

private noncomputable def optTiltConst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) : ℝ :=
  Real.log ((2 * π) ^ (-(Fintype.card (ι ⊕ ι) : ℝ) / 2) *
      (jointCovOpt lam S₁ S₂).det ^ (-(1 : ℝ) / 2)) -
    (4 * lam)⁻¹ * ‖μ₁ - μ₂‖ ^ 2

private noncomputable def optTiltFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  optAlpha lam μ₁ μ₂ S₁ S₂ z.1 + optBeta lam μ₁ μ₂ S₁ S₂ z.2 +
    optTiltConst lam μ₁ μ₂ S₁ S₂ - (4 * lam)⁻¹ * ‖z.1 - z.2‖ ^ 2

private lemma jointGaussianCoupling_eq_tilted {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : 0 < lam) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    Integrable (fun z ↦ Real.exp (optTiltFun lam μ₁ μ₂ S₁ S₂ z)) (volume.prod volume) ∧
      Real.log (∫ z, Real.exp (optTiltFun lam μ₁ μ₂ S₁ S₂ z) ∂(volume.prod volume)) = 0 ∧
      (volume.prod volume).tilted (optTiltFun lam μ₁ μ₂ S₁ S₂) =
        jointGaussianCoupling lam μ₁ μ₂ S₁ S₂ := by
  set J := jointCovOpt lam S₁ S₂
  set f_opt := optTiltFun lam μ₁ μ₂ S₁ S₂
  have hJ : J.PosDef := posDef_jointCovOpt hlam hS₁ hS₂
  set m_joint : EuclideanSpace ℝ (ι ⊕ ι) := EuclideanSpace.sumEquivProd.symm (μ₁, μ₂)
  set e : EuclideanSpace ℝ (ι ⊕ ι) ≃ᵐ EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)).toHomeomorph.toMeasurableEquiv
  have he_mp : MeasurePreserving e volume (volume.prod volume) := measurePreserving_sumEquivProd
  have hconst_pos : 0 < (2 * π) ^ (-(Fintype.card (ι ⊕ ι) : ℝ) / 2) * J.det ^ (-(1 : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hJ.det_pos _)
  have hpdf_eq (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
      TauCeti.Probability.multivariateGaussianPDFReal m_joint J (e.symm z) =
        Real.exp (f_opt z) := by
    have hdiff : e.symm z - m_joint = EuclideanSpace.sumEquivProd.symm (z.1 - μ₁, z.2 - μ₂) := by
      ext (i | j) <;> rfl
    have hquad := inner_jointCovOpt_inv_sumEquivProd_symm hlam hS₁ hS₂ (z.1 - μ₁) (z.2 - μ₂)
    have hnorm : ‖(z.1 - μ₁) - (z.2 - μ₂)‖ ^ 2 =
        ‖z.1 - z.2‖ ^ 2 - 2 * (⟪z.1, μ₁ - μ₂⟫ - ⟪z.2, μ₁ - μ₂⟫) + ‖μ₁ - μ₂‖ ^ 2 := by
      rw [show (z.1 - μ₁) - (z.2 - μ₂) = (z.1 - z.2) - (μ₁ - μ₂) by abel,
        norm_sub_sq_real, inner_sub_left]
    have hpre : (2 * π) ^ (-(Fintype.card (ι ⊕ ι) : ℝ) / 2) * J.det ^ (-(1 : ℝ) / 2) =
        Real.exp (Real.log
          ((2 * π) ^ (-(Fintype.card (ι ⊕ ι) : ℝ) / 2) * J.det ^ (-(1 : ℝ) / 2))) :=
      (Real.exp_log hconst_pos).symm
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only [f_opt, optTiltFun, optAlpha, optBeta, optTiltConst]
    rw [hdiff, hquad, hnorm]
    nth_rw 1 [hpre]
    rw [← Real.exp_add]
    congr 1
    field_simp [hlam.ne']
    ring
  have hpi_eq : jointGaussianCoupling lam μ₁ μ₂ S₁ S₂ =
      (volume.prod volume).withDensity (fun z ↦ ENNReal.ofReal (Real.exp (f_opt z))) := by
    rw [jointGaussianCoupling_def,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hJ m_joint]
    change ((volume : Measure _).withDensity
      (TauCeti.Probability.multivariateGaussianPDF m_joint J)).map e = _
    rw [e.map_withDensity, he_mp.map_eq]
    refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
    dsimp only
    rw [hpdf_eq z]
  have hf_meas : Measurable f_opt := by
    have h1 : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        jointInvQuadLeft lam S₁ S₂ (z.1 - μ₁) :=
      (measurable_jointInvQuadLeft lam S₁ S₂).comp (measurable_fst.sub measurable_const)
    have h2 : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        jointInvQuadRight lam S₁ S₂ (z.2 - μ₂) :=
      (measurable_jointInvQuadRight lam S₁ S₂).comp (measurable_snd.sub measurable_const)
    change Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (-(2⁻¹ : ℝ) * jointInvQuadLeft lam S₁ S₂ (z.1 - μ₁) + (2 * lam)⁻¹ * ⟪z.1, μ₁ - μ₂⟫) +
        (-(2⁻¹ : ℝ) * jointInvQuadRight lam S₁ S₂ (z.2 - μ₂) - (2 * lam)⁻¹ * ⟪z.2, μ₁ - μ₂⟫) +
        optTiltConst lam μ₁ μ₂ S₁ S₂ - (4 * lam)⁻¹ * ‖z.1 - z.2‖ ^ 2
    fun_prop
  have hl_one : ∫⁻ z, ENNReal.ofReal (Real.exp (f_opt z)) ∂(volume.prod volume) = 1 := by
    have huniv : (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) Set.univ = 1 := measure_univ
    rwa [hpi_eq, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
  have hf_exp : Integrable (fun z ↦ Real.exp (f_opt z)) (volume.prod volume) :=
    (lintegral_ofReal_ne_top_iff_integrable hf_meas.exp.aestronglyMeasurable
      (ae_of_all _ fun z ↦ (Real.exp_pos _).le)).mp (by rw [hl_one]; exact ENNReal.one_ne_top)
  have hZ : ∫ z, Real.exp (f_opt z) ∂(volume.prod volume) = 1 := by
    have hof : ENNReal.ofReal (∫ z, Real.exp (f_opt z) ∂(volume.prod volume)) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hf_exp (ae_of_all _ fun z ↦ (Real.exp_pos _).le),
        hl_one]
    have hnn : 0 ≤ ∫ z, Real.exp (f_opt z) ∂(volume.prod volume) :=
      integral_nonneg fun z ↦ (Real.exp_pos _).le
    simpa [ENNReal.ofReal_eq_one] using hof
  refine ⟨hf_exp, by rw [hZ, Real.log_one], ?_⟩
  rw [Measure.tilted, hZ, hpi_eq]
  simp

private lemma integrable_optAlpha {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ)
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP : MemLp id 2 P) :
    Integrable (optAlpha lam μ₁ μ₂ S₁ S₂) P := by
  have h1 : Integrable (fun x ↦ jointInvQuadLeft lam S₁ S₂ (x - μ₁)) P := by
    simpa only [jointInvQuadLeft_apply] using
      InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two hP _ μ₁
  have h2 : Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪x, μ₁ - μ₂⟫) P :=
    (hP.integrable one_le_two).inner_const (μ₁ - μ₂)
  exact (h1.const_mul (-(2⁻¹ : ℝ))).add (h2.const_mul (2 * lam)⁻¹)

private lemma integrable_optBeta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ)
    {Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q) :
    Integrable (optBeta lam μ₁ μ₂ S₁ S₂) Q := by
  have h1 : Integrable (fun y ↦ jointInvQuadRight lam S₁ S₂ (y - μ₂)) Q := by
    simpa only [jointInvQuadRight_apply] using
      InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two hQ _ μ₂
  have h2 : Integrable (fun y : EuclideanSpace ℝ ι ↦ ⟪y, μ₁ - μ₂⟫) Q :=
    (hQ.integrable one_le_two).inner_const (μ₁ - μ₂)
  exact (h1.const_mul (-(2⁻¹ : ℝ))).sub (h2.const_mul (2 * lam)⁻¹)

/-- **Quantitative Gibbs/KL gap for every coupling**: for any coupling `γ` of
`multivariateGaussian μ₁ S₁` and `multivariateGaussian μ₂ S₂`, its objective equals the optimal
value `entropicOTPlanObj ... (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂)` plus
`4 * lam * klDiv γ (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂)`. -/
theorem entropicOTPlanObj_eq_add_klDiv_jointGaussianCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : 0 < lam) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hγ : TauCeti.IsCoupling γ (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)) :
    entropicOTPlanObj (volume.prod volume) sqDistCost (4 * lam) γ =
      entropicOTPlanObj (volume.prod volume) sqDistCost (4 * lam)
          (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) +
        (4 * lam : EReal) *
          (InformationTheory.klDiv γ (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) : EReal) := by
  have _ := neZero_volume_prod_euclideanSpace ι
  obtain ⟨hf_exp, hZ0, htilt⟩ := jointGaussianCoupling_eq_tilted hlam μ₁ μ₂ hS₁ hS₂
  have hP : MemLp id 2 (multivariateGaussian μ₁ S₁) := IsGaussian.memLp_two_id
  have hQ : MemLp id 2 (multivariateGaussian μ₂ S₂) := IsGaussian.memLp_two_id
  have hα_int := integrable_optAlpha lam μ₁ μ₂ S₁ S₂ hP
  have hβ_int := integrable_optBeta lam μ₁ μ₂ S₁ S₂ hQ
  set α := optAlpha lam μ₁ μ₂ S₁ S₂
  set β := optBeta lam μ₁ μ₂ S₁ S₂
  set c₀ := optTiltConst lam μ₁ μ₂ S₁ S₂
  set K : ℝ := (∫ x, α x ∂multivariateGaussian μ₁ S₁) +
    (∫ y, β y ∂multivariateGaussian μ₂ S₂) + c₀
  have hobj_eval : ∀ σ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
      TauCeti.IsCoupling σ (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) →
      entropicOTPlanObj (volume.prod volume) sqDistCost (4 * lam) σ =
        ((4 * lam * K : ℝ) : EReal) +
          (4 * lam : EReal) *
            (InformationTheory.klDiv σ (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) : EReal) := by
    intro σ hσ
    have _ := hσ.isProbabilityMeasure
    have hsub : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 - z.2) 2 σ :=
      (hP.comp_measurePreserving hσ.measurePreserving_fst).sub
        (hQ.comp_measurePreserving hσ.measurePreserving_snd)
    have hnorm_int : Integrable
        (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2) σ :=
      (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
    have hf_eq : optTiltFun lam μ₁ μ₂ S₁ S₂ =
        fun z ↦ (α z.1 + β z.2 + c₀) - (4 * lam)⁻¹ * ‖z.1 - z.2‖ ^ 2 := rfl
    have h12 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ α z.1 + β z.2) σ :=
      (hσ.integrable_comp_fst hα_int).add (hσ.integrable_comp_snd hβ_int)
    have h12c : Integrable
        (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ α z.1 + β z.2 + c₀) σ :=
      h12.add (integrable_const c₀)
    have hf_σ : Integrable (optTiltFun lam μ₁ μ₂ S₁ S₂) σ := by
      rw [hf_eq]
      exact h12c.sub (hnorm_int.const_mul (4 * lam)⁻¹)
    have hint_12 : ∫ z, (α z.1 + β z.2) ∂σ =
        (∫ x, α x ∂multivariateGaussian μ₁ S₁) + (∫ y, β y ∂multivariateGaussian μ₂ S₂) := by
      rw [integral_add (hσ.integrable_comp_fst hα_int) (hσ.integrable_comp_snd hβ_int),
        hσ.integral_comp_fst hα_int.aestronglyMeasurable,
        hσ.integral_comp_snd hβ_int.aestronglyMeasurable]
    have hint_12c : ∫ z, (α z.1 + β z.2 + c₀) ∂σ = K := by
      rw [integral_add h12 (integrable_const c₀), hint_12, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    have hf_apply (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
        optTiltFun lam μ₁ μ₂ S₁ S₂ z = (α z.1 + β z.2 + c₀) - (4 * lam)⁻¹ * ‖z.1 - z.2‖ ^ 2 := rfl
    have hint_f : ∫ z, optTiltFun lam μ₁ μ₂ S₁ S₂ z ∂σ =
        K - (4 * lam)⁻¹ * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂σ := by
      simp_rw [hf_apply]
      rw [integral_sub h12c (hnorm_int.const_mul (4 * lam)⁻¹), hint_12c, integral_const_mul]
    have hbridge := TauCeti.klDiv_tilted_eq_boltzmannEntropy
      (m := ((volume : Measure _).prod (volume : Measure _))) (μ := σ) hf_exp hf_σ
    rw [htilt, hZ0, probReal_univ, mul_zero, EReal.coe_zero, add_zero,
      show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.add_sub_cancel_right] at hbridge
    have hboltz : TauCeti.boltzmannEntropy (volume.prod volume) σ =
        (InformationTheory.klDiv σ (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) : EReal) +
          ((∫ z, optTiltFun lam μ₁ μ₂ S₁ S₂ z ∂σ : ℝ) : EReal) := by
      rw [hbridge, sub_eq_add_neg, add_assoc]
      have hcancel : -((∫ z, optTiltFun lam μ₁ μ₂ S₁ S₂ z ∂σ : ℝ) : EReal) +
          ((∫ z, optTiltFun lam μ₁ μ₂ S₁ S₂ z ∂σ : ℝ) : EReal) = 0 := by norm_cast; ring
      rw [hcancel, add_zero]
    have hcost_ne : ∫⁻ z, sqDistCost z ∂σ ≠ ⊤ := lintegral_sqDistCost_ne_top hP hQ hσ
    have hcost_eq : ∫⁻ z, sqDistCost z ∂σ = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂σ) := by
      simp_rw [sqDistCost_def]
      exact (ofReal_integral_eq_lintegral_ofReal hnorm_int
        (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    have hnn_int : 0 ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂σ := integral_nonneg fun _ ↦ sq_nonneg _
    have h4e : (4 : EReal) * (lam : EReal) = ((4 * lam : ℝ) : EReal) := by norm_cast
    rw [entropicOTPlanObj_eq_add_boltzmannEntropy _ _ _ hcost_ne, hcost_eq,
      EReal.coe_ennreal_ofReal, max_eq_left hnn_int, hboltz,
      ereal_coe_mul_add_coe (mul_pos (by norm_num) hlam), hint_f, ← add_assoc, add_comm
      ((∫ z, ‖z.1 - z.2‖ ^ 2 ∂σ : ℝ) : EReal), add_assoc, ← EReal.coe_add]
    have harith : (∫ z, ‖z.1 - z.2‖ ^ 2 ∂σ) +
        (4 * lam) * (K - (4 * lam)⁻¹ * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂σ) = 4 * lam * K := by
      have h4 : (4 * lam : ℝ) ≠ 0 := by positivity
      field_simp [h4]; ring
    rw [harith, h4e, add_comm]
  have hopt := hobj_eval (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂)
    (isCoupling_jointGaussianCoupling hlam μ₁ μ₂ hS₁ hS₂)
  rw [InformationTheory.klDiv_self, EReal.coe_ennreal_zero, mul_zero, add_zero] at hopt
  rw [hobj_eval γ hγ, ← hopt]

/-- Lower bound form of the quantitative KL gap:
`Obj(π_opt) + 4λ KL(γ ‖ π_opt) ≤ Obj(γ)` for every coupling `γ` of `N(μ₁, S₁)` and `N(μ₂, S₂)`.
-/
theorem entropicOTPlanObj_jointGaussianCoupling_add_klDiv_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : 0 < lam) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hγ : TauCeti.IsCoupling γ (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)) :
    entropicOTPlanObj (volume.prod volume) sqDistCost (4 * lam)
          (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) +
        (4 * lam : EReal) *
          (InformationTheory.klDiv γ (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) : EReal) ≤
      entropicOTPlanObj (volume.prod volume) sqDistCost (4 * lam) γ :=
  (entropicOTPlanObj_eq_add_klDiv_jointGaussianCoupling hlam μ₁ μ₂ hS₁ hS₂ hγ).ge

/-- **Closed-form Shannon-regularized Gaussian optimal transport cost**: for `0 < lam` and positive
definite `S₁, S₂`,
`entropicOTCost (volume.prod volume) sqDistCost (4 * lam) (N(μ₁, S₁)) (N(μ₂, S₂))` equals
`gaussianEntropicClosedForm lam μ₁ μ₂ S₁ S₂`. -/
theorem entropicOTCost_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : 0 < lam) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    entropicOTCost (volume.prod volume) sqDistCost (4 * lam)
        (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) =
      (gaussianEntropicClosedForm lam μ₁ μ₂ S₁ S₂ : EReal) := by
  have hπ := isCoupling_jointGaussianCoupling hlam μ₁ μ₂ hS₁ hS₂
  rw [← entropicOTPlanObj_jointGaussianCoupling hlam μ₁ μ₂ hS₁ hS₂]
  refine le_antisymm (entropicOTCost_le _ _ _ hπ) (le_entropicOTCost _ _ _ fun γ hγ ↦ ?_)
  have hgap := entropicOTPlanObj_jointGaussianCoupling_add_klDiv_le hlam μ₁ μ₂ hS₁ hS₂ hγ
  have hnn : 0 ≤ (4 * lam : EReal) *
      (InformationTheory.klDiv γ (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) : EReal) :=
    mul_nonneg (EReal.coe_nonneg.mpr (by positivity)) (EReal.coe_ennreal_nonneg _)
  exact (le_add_of_nonneg_right hnn).trans hgap

/-- **Strict uniqueness of the optimal Gaussian coupling**: a coupling `γ` attains
`entropicOTCost (volume.prod volume) sqDistCost (4 * lam)` between `N(μ₁, S₁)` and `N(μ₂, S₂)`
if and only if `γ = jointGaussianCoupling lam μ₁ μ₂ S₁ S₂`. -/
theorem entropicOTPlanObj_eq_entropicOTCost_multivariateGaussian_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] {lam : ℝ} (hlam : 0 < lam) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hγ : TauCeti.IsCoupling γ (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)) :
    entropicOTPlanObj (volume.prod volume) sqDistCost (4 * lam) γ =
        entropicOTCost (volume.prod volume) sqDistCost (4 * lam)
          (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) ↔
      γ = jointGaussianCoupling lam μ₁ μ₂ S₁ S₂ := by
  have _ := hγ.isProbabilityMeasure
  rw [entropicOTCost_multivariateGaussian hlam μ₁ μ₂ hS₁ hS₂,
    ← entropicOTPlanObj_jointGaussianCoupling hlam μ₁ μ₂ hS₁ hS₂,
    entropicOTPlanObj_eq_add_klDiv_jointGaussianCoupling hlam μ₁ μ₂ hS₁ hS₂ hγ,
    entropicOTPlanObj_jointGaussianCoupling hlam μ₁ μ₂ hS₁ hS₂]
  set c : ℝ := gaussianEntropicClosedForm lam μ₁ μ₂ S₁ S₂
  set D := InformationTheory.klDiv γ (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂)
  have h4e : (4 : EReal) * (lam : EReal) = ((4 * lam : ℝ) : EReal) := by norm_cast
  constructor
  · intro heq
    have h4 : 0 < (4 * lam : ℝ) := by positivity
    rcases eq_or_ne D ∞ with hD | hD
    · rw [hD, EReal.coe_ennreal_top, h4e, EReal.coe_mul_top_of_pos h4,
        EReal.coe_add_top] at heq
      exact absurd heq (EReal.coe_ne_top c).symm
    · rw [← EReal.coe_ennreal_toReal hD, h4e, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_eq_coe_iff] at heq
      have hD0 : D = 0 := by
        rw [← ENNReal.ofReal_toReal hD, show D.toReal = 0 by nlinarith, ENNReal.ofReal_zero]
      exact InformationTheory.klDiv_eq_zero_iff.mp hD0
  · intro h_eq
    dsimp only [D]
    rw [h_eq, InformationTheory.klDiv_self, EReal.coe_ennreal_zero, mul_zero, add_zero]

/-- **Relative-entropy Gaussian optimal transport cost in terms of `entropicOTCost`**:
`(TauCeti.entropicTransportCost sqDistCost (4 * lam).toNNReal P Q : EReal)` equals
`entropicOTCost (volume.prod volume) sqDistCost (4 * lam) P Q` plus
`2 * lam * log (S₁.det * S₂.det) + 4 * lam * card ι * (log (2π) + 1)`. -/
theorem entropicTransportCost_multivariateGaussian_eq_entropicOTCost_add {ι : Type*} [Fintype ι]
    [DecidableEq ι] {lam : ℝ} (hlam : 0 < lam) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (TauCeti.entropicTransportCost sqDistCost (4 * lam).toNNReal
        (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) : EReal) =
      entropicOTCost (volume.prod volume) sqDistCost (4 * lam)
          (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) +
        ((2 * lam * Real.log (S₁.det * S₂.det) +
          4 * lam * (Fintype.card ι : ℝ) * (Real.log (2 * π) + 1) : ℝ) : EReal) := by
  have hP_ac := InformationTheory.multivariateGaussian_absolutelyContinuous_volume μ₁ hS₁
  have hQ_ac := InformationTheory.multivariateGaussian_absolutelyContinuous_volume μ₂ hS₂
  have hP_ent := relDiffEntropy_multivariateGaussian μ₁ hS₁
  have hQ_ent := relDiffEntropy_multivariateGaussian μ₂ hS₂
  have hbridge := entropicTransportCost_eq_entropicOTCost_add hP_ac hQ_ac
    (hP_ent ▸ EReal.coe_ne_bot _) (hP_ent ▸ EReal.coe_ne_top _)
    (hQ_ent ▸ EReal.coe_ne_bot _) (hQ_ent ▸ EReal.coe_ne_top _)
    (by positivity : 0 < 4 * lam)
  rw [hbridge, hP_ent, hQ_ent, ← EReal.coe_add, ← EReal.coe_mul]
  congr 2; rw [Real.log_mul hS₁.det_pos.ne' hS₂.det_pos.ne']; ring

/-- **Explicit closed-form relative-entropy Gaussian optimal transport cost** via the joint
covariance determinant `(jointCovOpt lam S₁ S₂).det`. -/
theorem entropicTransportCost_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : 0 < lam) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (TauCeti.entropicTransportCost sqDistCost (4 * lam).toNNReal
        (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) : EReal) =
      ((2 * lam * (Fintype.card ι : ℝ) + ‖μ₁ - μ₂‖ ^ 2 +
        (S₁ + S₂ - (2 : ℝ) • buresInnerMatrix lam S₁ S₂).trace -
        2 * lam * Real.log ((S₁.det * S₂.det)⁻¹ * (jointCovOpt lam S₁ S₂).det) : ℝ) : EReal) := by
  rw [entropicTransportCost_multivariateGaussian_eq_entropicOTCost_add hlam μ₁ μ₂ hS₁ hS₂,
    entropicOTCost_multivariateGaussian hlam μ₁ μ₂ hS₁ hS₂, gaussianEntropicClosedForm_def,
    ← EReal.coe_add, det_jointCovOpt lam hS₁ hS₂]
  congr 1
  have hdet12 : 0 < S₁.det * S₂.det := mul_pos hS₁.det_pos hS₂.det_pos
  have hdet_sym : 0 < (symCrossCovOpt lam S₁ S₂).det :=
    (posDef_symCrossCovOpt hlam.le hS₁ hS₂).det_pos
  have hpow : 0 < (2 * lam) ^ Fintype.card ι := pow_pos (by positivity) _
  rw [Real.log_mul (inv_pos.mpr hdet12).ne' (mul_pos hpow hdet_sym).ne',
    Real.log_mul hpow.ne' hdet_sym.ne', Real.log_inv, Real.log_pow]
  dsimp only; ring

/-- **Explicit closed-form relative-entropy Gaussian optimal transport cost** expanded in terms of
`(symCrossCovOpt lam S₁ S₂).det` and `Real.log (2 * lam)`. -/
theorem entropicTransportCost_multivariateGaussian_eq_sub_log_det {ι : Type*} [Fintype ι]
    [DecidableEq ι] {lam : ℝ} (hlam : 0 < lam) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (TauCeti.entropicTransportCost sqDistCost (4 * lam).toNNReal
        (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) : EReal) =
      ((2 * lam * (Fintype.card ι : ℝ) + ‖μ₁ - μ₂‖ ^ 2 +
        (S₁ + S₂ - (2 : ℝ) • buresInnerMatrix lam S₁ S₂).trace -
        2 * lam * Real.log ((S₁.det * S₂.det)⁻¹ * (symCrossCovOpt lam S₁ S₂).det) -
        2 * lam * (Fintype.card ι : ℝ) * Real.log (2 * lam) : ℝ) : EReal) := by
  rw [entropicTransportCost_multivariateGaussian hlam μ₁ μ₂ hS₁ hS₂, det_jointCovOpt lam hS₁ hS₂]
  congr 1
  have hdet12 : 0 < S₁.det * S₂.det := mul_pos hS₁.det_pos hS₂.det_pos
  have hdet_sym : 0 < (symCrossCovOpt lam S₁ S₂).det :=
    (posDef_symCrossCovOpt hlam.le hS₁ hS₂).det_pos
  have hpow : 0 < (2 * lam) ^ Fintype.card ι := pow_pos (by positivity) _
  rw [Real.log_mul (inv_pos.mpr hdet12).ne' (mul_pos hpow hdet_sym).ne',
    Real.log_mul (inv_pos.mpr hdet12).ne' hdet_sym.ne',
    Real.log_mul hpow.ne' hdet_sym.ne', Real.log_pow]
  ring

/-- Strict uniqueness of the minimizing coupling for `TauCeti.entropicTransportCost` between
nondegenerate multivariate Gaussians. -/
theorem lintegral_add_mul_klDiv_eq_entropicTransportCost_multivariateGaussian_iff {ι : Type*}
    [Fintype ι] [DecidableEq ι] {lam : ℝ} (hlam : 0 < lam) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hγ : TauCeti.IsCoupling γ (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)) :
    ∫⁻ z, sqDistCost z ∂γ +
        (4 * lam).toNNReal *
          InformationTheory.klDiv γ
            ((multivariateGaussian μ₁ S₁).prod (multivariateGaussian μ₂ S₂)) =
        TauCeti.entropicTransportCost sqDistCost (4 * lam).toNNReal
          (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) ↔
      γ = jointGaussianCoupling lam μ₁ μ₂ S₁ S₂ := by
  have hP_ac := InformationTheory.multivariateGaussian_absolutelyContinuous_volume μ₁ hS₁
  have hQ_ac := InformationTheory.multivariateGaussian_absolutelyContinuous_volume μ₂ hS₂
  have hP_ent := relDiffEntropy_multivariateGaussian μ₁ hS₁
  have hQ_ent := relDiffEntropy_multivariateGaussian μ₂ hS₂
  rw [← entropicOTPlanObj_eq_entropicOTCost_iff_entropicTransportCost hP_ac hQ_ac
      (hP_ent ▸ EReal.coe_ne_bot _) (hP_ent ▸ EReal.coe_ne_top _)
      (hQ_ent ▸ EReal.coe_ne_bot _) (hQ_ent ▸ EReal.coe_ne_top _)
      (by positivity : 0 < 4 * lam) hγ,
    entropicOTPlanObj_eq_entropicOTCost_multivariateGaussian_iff hlam μ₁ μ₂ hS₁ hS₂ hγ]

/-- Exact gap `-2 λ n log π` between `paperGaussianEntropicClosedForm` and the true optimal
value `gaussianEntropicClosedForm`. -/
theorem paperGaussianEntropicClosedForm_eq_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : 0 < lam) (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) :
    paperGaussianEntropicClosedForm lam μ₁ μ₂ S₁ S₂ =
      gaussianEntropicClosedForm lam μ₁ μ₂ S₁ S₂ - 2 * lam * (Fintype.card ι : ℝ) * Real.log π := by
  rw [paperGaussianEntropicClosedForm_def, gaussianEntropicClosedForm_def]
  dsimp only
  have hlog : Real.log (2 * π * lam) = Real.log (2 * lam) + Real.log π := by
    rw [show 2 * π * lam = (2 * lam) * π by ring, Real.log_mul (by positivity) Real.pi_ne_zero]
  rw [hlog]; ring

/-- Genuine-carrier counterexample showing that the unrepaired formula
`paperGaussianEntropicClosedForm` differs from `entropicOTCost` on `EuclideanSpace ℝ (Fin 1)`
with `lam = 1`, `μ₁ = μ₂ = 0`, and `S₁ = S₂ = 1`. -/
theorem paperGaussianEntropicClosedForm_ne_counterexample :
    (paperGaussianEntropicClosedForm (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 1)) 0 1 1 : EReal) ≠
      entropicOTCost (volume.prod volume) sqDistCost (4 * 1)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  rw [entropicOTCost_multivariateGaussian zero_lt_one (0 : EuclideanSpace ℝ (Fin 1)) 0
      Matrix.PosDef.one Matrix.PosDef.one,
    paperGaussianEntropicClosedForm_eq_sub zero_lt_one, ne_eq, EReal.coe_eq_coe_iff]
  simp only [Fintype.card_fin, Nat.cast_one, mul_one]
  have hpi : 0 < Real.log π := Real.log_pos (by linarith [Real.two_le_pi])
  linarith

end GaussianOptimalCoupling

/-! ### 5. Measure-Level Corollary 3.3.1: Eigenvalue Monotonicity and Noise Limits -/

section MeasureLevelCorollary331

/-- Characteristic polynomial of the cross-covariance matrix of the unique optimal Gaussian
coupling `jointGaussianCoupling lam μ₁ μ₂ S₁ S₂` factored into its ascending eigenvalues
`ν_{λ, i} = √(ν_{0, i} + λ²) - λ`. -/
theorem charpoly_crossCovMatrix_jointGaussianCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : 0 < lam) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hSym : (symCrossCovOpt lam S₁ S₂).IsHermitian := isHermitian_symCrossCovOpt lam hS₁ hS₂) :
    (ProbabilityTheory.crossCovMatrix
        (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) Prod.fst Prod.snd).charpoly =
      ∏ i : Fin (Fintype.card ι), (Polynomial.X - Polynomial.C (hSym.eigenvaluesInc i)) := by
  rw [crossCovMatrix_jointGaussianCoupling hlam μ₁ μ₂ hS₁ hS₂,
    charpoly_crossCovOpt_eq_prod_eigenvaluesInc lam hS₁ hS₂ hSym]

/-- Every ascending eigenvalue `hSym.eigenvaluesInc i` (`= √(hProd.eigenvaluesInc i + λ²) - λ`,
strictly decreasing in `lam` on `[0, ∞)`) is a root of the characteristic polynomial of the
optimal coupling's cross-covariance matrix. -/
theorem isRoot_charpoly_crossCovMatrix_jointGaussianCoupling {ι : Type*} [Fintype ι]
    [DecidableEq ι] {lam : ℝ} (hlam : 0 < lam) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hSym : (symCrossCovOpt lam S₁ S₂).IsHermitian := isHermitian_symCrossCovOpt lam hS₁ hS₂)
    (i : Fin (Fintype.card ι)) :
    (ProbabilityTheory.crossCovMatrix
        (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) Prod.fst Prod.snd).charpoly.IsRoot
      (hSym.eigenvaluesInc i) := by
  rw [charpoly_crossCovMatrix_jointGaussianCoupling hlam μ₁ μ₂ hS₁ hS₂ hSym,
    Polynomial.IsRoot, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- For `0 < lam₁ < lam₂`, the `i`-th ascending eigenvalue roots of the characteristic polynomial
of `ProbabilityTheory.crossCovMatrix (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂)` strictly decrease
with `lam`. -/
theorem isRoot_charpoly_crossCovMatrix_strictAnti {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlt : lam₁ < lam₂) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (i : Fin (Fintype.card ι))
    (hSym₁ : (symCrossCovOpt lam₁ S₁ S₂).IsHermitian :=
      isHermitian_symCrossCovOpt lam₁ hS₁ hS₂)
    (hSym₂ : (symCrossCovOpt lam₂ S₁ S₂).IsHermitian :=
      isHermitian_symCrossCovOpt lam₂ hS₁ hS₂) :
    (ProbabilityTheory.crossCovMatrix
        (jointGaussianCoupling lam₁ μ₁ μ₂ S₁ S₂) Prod.fst Prod.snd).charpoly.IsRoot
        (hSym₁.eigenvaluesInc i) ∧
      (ProbabilityTheory.crossCovMatrix
        (jointGaussianCoupling lam₂ μ₁ μ₂ S₁ S₂) Prod.fst Prod.snd).charpoly.IsRoot
        (hSym₂.eigenvaluesInc i) ∧
      hSym₂.eigenvaluesInc i < hSym₁.eigenvaluesInc i :=
  ⟨isRoot_charpoly_crossCovMatrix_jointGaussianCoupling hlam₁ μ₁ μ₂ hS₁ hS₂ hSym₁ i,
    isRoot_charpoly_crossCovMatrix_jointGaussianCoupling (hlam₁.trans hlt) μ₁ μ₂ hS₁ hS₂ hSym₂ i,
    strictAntiOn_eigenvaluesInc_symCrossCovOpt hS₁ hS₂ i hlam₁.le (hlam₁.trans hlt).le hlt⟩

/-- Zero-noise limit of the optimal coupling's cross-covariance matrix as `lam → 0⁺`, recovering
the unregularized Brenier-Bures cross-covariance `S₁^{1/2} (S₁^{1/2} S₂ S₁^{1/2})^{1/2} S₁^{-1/2}`.
-/
theorem tendsto_crossCovMatrix_jointGaussianCoupling_nhdsWithin_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    Tendsto
      (fun lam : ℝ ↦ ProbabilityTheory.crossCovMatrix
        (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) Prod.fst Prod.snd)
      (𝓝[>] 0)
      (𝓝 (CFC.sqrt S₁ * CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁) * (CFC.sqrt S₁)⁻¹)) := by
  refine (tendsto_crossCovOpt_nhdsWithin_zero hS₁ hS₂).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  exact (crossCovMatrix_jointGaussianCoupling hlam μ₁ μ₂ hS₁ hS₂).symm

/-- Infinite-noise limit of the optimal coupling's cross-covariance matrix as `lam → ∞`: the
optimal coupling becomes asymptotically uncorrelated (`crossCovMatrix → 0`). -/
theorem tendsto_crossCovMatrix_jointGaussianCoupling_atTop {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    Tendsto
      (fun lam : ℝ ↦ ProbabilityTheory.crossCovMatrix
        (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) Prod.fst Prod.snd)
      atTop (𝓝 0) := by
  refine (tendsto_crossCovOpt_atTop hS₁ hS₂).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact (crossCovMatrix_jointGaussianCoupling hlam μ₁ μ₂ hS₁ hS₂).symm

/-- First-order infinite-noise asymptotic `(2 * lam) • crossCovMatrix → S₁ * S₂` as `lam → ∞`. -/
theorem tendsto_two_mul_smul_crossCovMatrix_jointGaussianCoupling_atTop {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    Tendsto
      (fun lam : ℝ ↦ (2 * lam) • ProbabilityTheory.crossCovMatrix
        (jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) Prod.fst Prod.snd)
      atTop (𝓝 (S₁ * S₂)) := by
  refine (tendsto_two_mul_smul_crossCovOpt_atTop hS₁ hS₂).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [crossCovMatrix_jointGaussianCoupling hlam μ₁ μ₂ hS₁ hS₂]

/-- Uniform upper bound on the quadratic transport cost of `jointGaussianCoupling lam μ₁ μ₂ S₁ S₂`
by the independent product cost `‖μ₁ - μ₂‖² + tr(S₁ + S₂)`. -/
theorem integral_sqDist_jointGaussianCoupling_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : 0 < lam) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) ≤
      ‖μ₁ - μ₂‖ ^ 2 + (S₁ + S₂).trace := by
  have hγ := isCoupling_jointGaussianCoupling hlam μ₁ μ₂ hS₁ hS₂
  rw [integral_sqDist_coupling_eq_trace IsGaussian.memLp_two_id IsGaussian.memLp_two_id hγ,
    integral_id_multivariateGaussian, integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian μ₁ hS₁.posSemidef,
    TauCeti.Probability.covMatrix_multivariateGaussian μ₂ hS₂.posSemidef,
    crossCovMatrix_jointGaussianCoupling hlam μ₁ μ₂ hS₁ hS₂, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul, trace_crossCovOpt_eq_symCrossCovOpt lam hS₁]
  have htr : 0 ≤ (symCrossCovOpt lam S₁ S₂).trace :=
    (posDef_symCrossCovOpt hlam.le hS₁ hS₂).posSemidef.trace_nonneg
  linarith

/-- Gelbrich lower bound on the quadratic transport cost of `jointGaussianCoupling lam μ₁ μ₂ S₁ S₂`.
-/
theorem gelbrich_le_integral_sqDist_jointGaussianCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : 0 < lam) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ‖μ₁ - μ₂‖ ^ 2 + (S₁ + S₂).trace -
        2 * (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)).trace ≤
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(jointGaussianCoupling lam μ₁ μ₂ S₁ S₂) := by
  have hγ := isCoupling_jointGaussianCoupling hlam μ₁ μ₂ hS₁ hS₂
  have hgel := MeasureTheory.gelbrich_le_integral_norm_sub_sq hγ
    IsGaussian.memLp_two_id IsGaussian.memLp_two_id
  rwa [TauCeti.gaussianWassersteinSq_def, integral_id_multivariateGaussian,
    integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian μ₁ hS₁.posSemidef,
    TauCeti.Probability.covMatrix_multivariateGaussian μ₂ hS₂.posSemidef,
    add_assoc (‖μ₁ - μ₂‖ ^ 2), ← Matrix.trace_add] at hgel

end MeasureLevelCorollary331

/-! ### 6. Measure-Level Corollary 3.3.2: Spectral Alignment Extremality -/

section MeasureLevelCorollary332

private lemma posDef_orthogonal_conj_diagonal_aux {n : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (Γᵀ * Matrix.diagonal d * Γ).PosDef := by
  have hΓΓ : Γ * Γᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hΓ
  have hU : IsUnit Γ := (Matrix.isUnit_iff_isUnit_det _).mpr <| isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have h1 := congrArg Matrix.det hΓΓ
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hstar : star Γ = Γᵀ := rfl
  rw [← hstar]
  exact hU.posDef_star_left_conjugate_iff.mpr (posDef_diagonal_iff.mpr hd)

private lemma det_orthogonal_conj_diagonal_aux {n : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (d : Fin n → ℝ) :
    (Γᵀ * Matrix.diagonal d * Γ).det = ∏ i : Fin n, d i := by
  have hΓΓ : Γ * Γᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hΓ
  calc (Γᵀ * Matrix.diagonal d * Γ).det
      = (Matrix.diagonal d).det * (Γ * Γᵀ).det := by
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]; ring
    _ = ∏ i : Fin n, d i := by rw [hΓΓ, Matrix.det_one, mul_one, Matrix.det_diagonal]

private lemma det_eq_prod_eigenvalues₀_aux {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {d : Fin n → ℝ}
    (heig : ∀ i : Fin n,
      hS.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) = d i) :
    S.det = ∏ i : Fin n, d i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let c : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  rw [hS.isHermitian.det_eq_prod_eigenvalues, ← Equiv.prod_comp e, ← Equiv.prod_comp c]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [RCLike.ofReal_real_eq_id, id_eq, hS.isHermitian.eigenvalues_apply_equivOfCardEq]
  exact heig i

private lemma aligned_posDef_triple {n : ℕ} {Γ S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    {d₁ d₂ : Fin n → ℝ} (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hd₁_pos : ∀ i, 0 < d₁ i) (hS₁_eq : S₁ = Γᵀ * Matrix.diagonal d₁ * Γ) (hS₂ : S₂.PosDef)
    (heig₂ : ∀ i : Fin n,
      hS₂.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) = d₂ i) :
    S₁.PosDef ∧ (Γᵀ * Matrix.diagonal d₂ * Γ).PosDef ∧
      (Γᵀ * Matrix.diagonal (d₂ ∘ Fin.rev) * Γ).PosDef := by
  have hd₂_pos : ∀ i : Fin n, 0 < d₂ i := fun i ↦ by
    rw [← heig₂ i, ← hS₂.isHermitian.eigenvalues_apply_equivOfCardEq]
    exact hS₂.eigenvalues_pos _
  exact ⟨hS₁_eq ▸ posDef_orthogonal_conj_diagonal_aux hΓ hd₁_pos,
    posDef_orthogonal_conj_diagonal_aux hΓ hd₂_pos,
    posDef_orthogonal_conj_diagonal_aux hΓ fun i ↦ hd₂_pos i.rev⟩

/-- **Measure-level spectral alignment extremality for Shannon-regularized Gaussian OT**:
for `0 < lam`, fixed means `μ₁, μ₂`, `S₁ = Γᵀ * diagonal d₁ * Γ` (`Γ` orthogonal, `d₁` antitone
and positive), and positive definite `S₂` with descending eigenvalues `d₂`,
`entropicOTCost (volume.prod volume) sqDistCost (4 * lam)` is minimized at the aligned covariance
`Γᵀ * diagonal d₂ * Γ` and maximized at the anti-aligned covariance
`Γᵀ * diagonal (d₂ ∘ Fin.rev) * Γ`. -/
theorem entropicOTCost_multivariateGaussian_aligned_bounds {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) {Γ S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    {d₁ d₂ : Fin n → ℝ} (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hd₁_anti : Antitone d₁) (hd₁_pos : ∀ i, 0 < d₁ i)
    (hS₁_eq : S₁ = Γᵀ * Matrix.diagonal d₁ * Γ) (hS₂ : S₂.PosDef)
    (heig₂ : ∀ i : Fin n,
      hS₂.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) = d₂ i) :
    entropicOTCost (volume.prod volume) sqDistCost (4 * lam)
          (multivariateGaussian μ₁ S₁)
          (multivariateGaussian μ₂ (Γᵀ * Matrix.diagonal d₂ * Γ)) ≤
        entropicOTCost (volume.prod volume) sqDistCost (4 * lam)
          (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) ∧
      entropicOTCost (volume.prod volume) sqDistCost (4 * lam)
          (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) ≤
        entropicOTCost (volume.prod volume) sqDistCost (4 * lam)
          (multivariateGaussian μ₁ S₁)
          (multivariateGaussian μ₂ (Γᵀ * Matrix.diagonal (d₂ ∘ Fin.rev) * Γ)) := by
  obtain ⟨hS₁, hS₂_min, hS₂_max⟩ := aligned_posDef_triple hΓ hd₁_pos hS₁_eq hS₂ heig₂
  rw [entropicOTCost_multivariateGaussian hlam μ₁ μ₂ hS₁ hS₂_min,
    entropicOTCost_multivariateGaussian hlam μ₁ μ₂ hS₁ hS₂,
    entropicOTCost_multivariateGaussian hlam μ₁ μ₂ hS₁ hS₂_max,
    EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  exact gaussianEntropicClosedForm_aligned_bounds hlam.le μ₁ μ₂ hΓ hd₁_anti hd₁_pos hS₁_eq hS₂
    heig₂

/-- **Measure-level spectral alignment extremality for relative-entropy Gaussian OT**: under the
same alignment hypotheses, `TauCeti.entropicTransportCost sqDistCost (4 * lam).toNNReal` is
minimized at `Γᵀ * diagonal d₂ * Γ` and maximized at `Γᵀ * diagonal (d₂ ∘ Fin.rev) * Γ`. -/
theorem entropicTransportCost_multivariateGaussian_aligned_bounds {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) {Γ S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    {d₁ d₂ : Fin n → ℝ} (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hd₁_anti : Antitone d₁) (hd₁_pos : ∀ i, 0 < d₁ i)
    (hS₁_eq : S₁ = Γᵀ * Matrix.diagonal d₁ * Γ) (hS₂ : S₂.PosDef)
    (heig₂ : ∀ i : Fin n,
      hS₂.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) = d₂ i) :
    TauCeti.entropicTransportCost sqDistCost (4 * lam).toNNReal
          (multivariateGaussian μ₁ S₁)
          (multivariateGaussian μ₂ (Γᵀ * Matrix.diagonal d₂ * Γ)) ≤
        TauCeti.entropicTransportCost sqDistCost (4 * lam).toNNReal
          (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) ∧
      TauCeti.entropicTransportCost sqDistCost (4 * lam).toNNReal
          (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) ≤
        TauCeti.entropicTransportCost sqDistCost (4 * lam).toNNReal
          (multivariateGaussian μ₁ S₁)
          (multivariateGaussian μ₂ (Γᵀ * Matrix.diagonal (d₂ ∘ Fin.rev) * Γ)) := by
  obtain ⟨hS₁, hS₂_min, hS₂_max⟩ := aligned_posDef_triple hΓ hd₁_pos hS₁_eq hS₂ heig₂
  have hdet_S₂ : S₂.det = ∏ i : Fin n, d₂ i := det_eq_prod_eigenvalues₀_aux hS₂ heig₂
  have hdet_min : (Γᵀ * Matrix.diagonal d₂ * Γ).det = S₂.det := by
    rw [det_orthogonal_conj_diagonal_aux hΓ d₂, hdet_S₂]
  have hdet_max : (Γᵀ * Matrix.diagonal (d₂ ∘ Fin.rev) * Γ).det = S₂.det := by
    rw [det_orthogonal_conj_diagonal_aux hΓ (d₂ ∘ Fin.rev), hdet_S₂]
    exact Equiv.prod_comp Fin.revPerm d₂
  obtain ⟨hmin, hmax⟩ := entropicOTCost_multivariateGaussian_aligned_bounds hlam μ₁ μ₂ hΓ
    hd₁_anti hd₁_pos hS₁_eq hS₂ heig₂
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, ← EReal.coe_ennreal_le_coe_ennreal_iff,
    entropicTransportCost_multivariateGaussian_eq_entropicOTCost_add hlam μ₁ μ₂ hS₁ hS₂_min,
    entropicTransportCost_multivariateGaussian_eq_entropicOTCost_add hlam μ₁ μ₂ hS₁ hS₂,
    entropicTransportCost_multivariateGaussian_eq_entropicOTCost_add hlam μ₁ μ₂ hS₁ hS₂_max,
    hdet_min, hdet_max]
  exact ⟨add_le_add_left hmin _, add_le_add_left hmax _⟩

end MeasureLevelCorollary332

end Papers.arxiv_2012_10623
