module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruida Zhou, Chao Tian, Tie Liu,
   "Individually Conditional Individual Mutual Information Bound on Generalization Error",
   arXiv:2012.09922 (v2), https://arxiv.org/abs/2012.09922v2, DOI:
   https://doi.org/10.1109/tit.2022.3144615. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalDecoupling
public import Papers.arxiv_2012_09922.GeneralizationSetup

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Papers.arxiv_2012_09922.UnifiedBounds

/-!
# Bounded-Loss and Variance-Difference Generalization Bounds

Formalizes the bounded-loss and variance-difference specializations of the unified conditional
decoupling framework from Zhou, Tian, and Liu (`arXiv:2012.09922v2`, Sections III-B, IV-C, and
IV-D, Table I): the variance-difference CMI bound, `[0, 1]` CIMI bound, `[a, b]` ICIMI bound, and
the `[0, 1]` unit-interval specializations for MI, IMI, CMI, and ICIMI.

## Main declarations

* **Bounded CMI, CIMI, and ICIMI bounds**: `Papers.arxiv_2012_09922.cmi_bound`,
  `Papers.arxiv_2012_09922.cimi_bound`, `Papers.arxiv_2012_09922.icimi_bound_bounded`.
* **Unit-interval `[0, 1]` specializations**: `Papers.arxiv_2012_09922.mi_bound_unit_interval`,
  `Papers.arxiv_2012_09922.imi_bound_unit_interval`,
  `Papers.arxiv_2012_09922.cmi_bound_unit_interval`,
  `Papers.arxiv_2012_09922.icimi_bound_unit_interval`.

## Source correspondence

* `main.tex` (`arXiv:2012.09922v2`):
  * ,  (lines 158–164): `cmi_bound`.
  * , ,  (lines 172–178): `cimi_bound`.
  * ,  (lines 300–306): `icimi_bound_bounded`.
  *  (lines 316–336): `mi_bound_unit_interval`, `imi_bound_unit_interval`,
    `cmi_bound_unit_interval`, `icimi_bound_unit_interval`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_09922

section Helpers

private lemma integrable_eval_pi {n : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Integrable g μ) (i : Fin n) :
    Integrable (fun v : Fin n → α ↦ g (v i)) (Measure.pi fun _ : Fin n ↦ μ) := by
  have hg' : Integrable g ((Measure.pi fun _ : Fin n ↦ μ).map (Function.eval i)) := by
    rwa [(measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq]
  exact hg'.comp_measurable (measurable_pi_apply i)

private lemma integral_eval_pi {n : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Integrable g μ) (i : Fin n) :
    ∫ v : Fin n → α, g (v i) ∂(Measure.pi fun _ : Fin n ↦ μ) = ∫ a, g a ∂μ := by
  have hmp := (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
  have hg' : AEStronglyMeasurable g ((Measure.pi fun _ : Fin n ↦ μ).map (Function.eval i)) := by
    rw [hmp]; exact hg.aestronglyMeasurable
  have h := (integral_map (μ := Measure.pi fun _ : Fin n ↦ μ)
    (measurable_pi_apply i).aemeasurable hg').symm
  rwa [hmp] at h

private lemma integrable_joint_of_mem_Icc {n : ℕ} {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ] (alg : Kernel (Fin n → 𝒵) 𝒲)
    [IsMarkovKernel alg] {loss : 𝒲 → 𝒵 → ℝ} {a b : ℝ} (hm : Measurable (Function.uncurry loss))
    (hb : ∀ w z, loss w z ∈ Set.Icc a b) (i : Fin n) :
    Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i)) (jointSampleLaw ξ alg) :=
  Integrable.of_mem_Icc a b
    (hm.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))).aemeasurable
    (ae_of_all _ fun p ↦ hb p.2 (p.1 i))

private lemma integrable_decoupled_of_mem_Icc {n : ℕ} {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ] (alg : Kernel (Fin n → 𝒵) 𝒲)
    [IsMarkovKernel alg] {loss : 𝒲 → 𝒵 → ℝ} {a b : ℝ} (hm : Measurable (Function.uncurry loss))
    (hb : ∀ w z, loss w z ∈ Set.Icc a b) (i : Fin n) :
    Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i)) (decoupledSampleLaw ξ alg) :=
  Integrable.of_mem_Icc a b
    (hm.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))).aemeasurable
    (ae_of_all _ fun p ↦ hb p.2 (p.1 i))

private lemma integrable_popLoss_of_mem_Icc {n : ℕ} {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ] (alg : Kernel (Fin n → 𝒵) 𝒲)
    [IsMarkovKernel alg] {loss : 𝒲 → 𝒵 → ℝ} {a b : ℝ} (hm : Measurable (Function.uncurry loss))
    (hb : ∀ w z, loss w z ∈ Set.Icc a b) :
    Integrable (popLoss ξ loss) (alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ) := by
  refine Integrable.of_mem_Icc a b (measurable_popLoss ξ hm).aemeasurable (ae_of_all _ fun w ↦ ?_)
  have hw := Integrable.of_mem_Icc (μ := ξ) a b (hm.comp measurable_prodMk_left).aemeasurable
    (ae_of_all _ fun z ↦ hb w z)
  have ha : ∫ _ : 𝒵, a ∂ξ = a := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hbi : ∫ _ : 𝒵, b ∂ξ = b := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [popLoss_def]
  exact ⟨ha ▸ integral_mono (integrable_const a) hw fun z ↦ (hb w z).1,
    hbi ▸ integral_mono hw (integrable_const b) fun z ↦ (hb w z).2⟩

private lemma hasSubgaussianMGF_rademacherSign_mul (d : ℝ) :
    HasSubgaussianMGF (fun b : Bool ↦ rademacherSign b * d) ⟨d ^ 2, sq_nonneg d⟩
      uniformBoolMeasure where
  integrable_exp_mul _ := Integrable.of_finite
  mgf_le t := by
    rw [mgf, integral_uniformBoolMeasure, rademacherSign_true, rademacherSign_false, one_mul,
      neg_one_mul, mul_neg, ← Real.cosh_eq]
    calc Real.cosh (t * d) ≤ Real.exp ((t * d) ^ 2 / 2) := Real.cosh_le_exp_half_sq (t * d)
      _ = Real.exp (↑(⟨d ^ 2, sq_nonneg d⟩ : ℝ≥0) * t ^ 2 / 2) := by congr 1; dsimp; ring

private lemma integral_rademacher_avg_eq_zero {n : ℕ} (d : Fin n → ℝ) :
    ∫ rVec : Fin n → Bool, (n : ℝ)⁻¹ * ∑ i : Fin n, rademacherSign (rVec i) * d i
      ∂(Measure.pi fun _ : Fin n ↦ uniformBoolMeasure) = 0 := by
  let μR : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ uniformBoolMeasure
  have h0 : ∀ i : Fin n, ∫ rVec : Fin n → Bool, rademacherSign (rVec i) * d i ∂μR = 0 := fun i ↦ by
    have hmp := (measurePreserving_eval (fun _ : Fin n ↦ uniformBoolMeasure) i).map_eq
    rw [integral_mul_const, ← integral_map (μ := μR) (measurable_pi_apply i).aemeasurable
      measurable_rademacherSign.aestronglyMeasurable, hmp,
      integral_rademacherSign_uniformBoolMeasure, zero_mul]
  change (∫ rVec, (n : ℝ)⁻¹ * ∑ i : Fin n, rademacherSign (rVec i) * d i ∂μR) = 0
  rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  simp_rw [h0, Finset.sum_const_zero, mul_zero]

private lemma hasSubgaussianMGF_rademacher_avg {n : ℕ} (d B : Fin n → ℝ) (hB : ∀ i, |d i| ≤ B i) :
    HasSubgaussianMGF (fun rVec : Fin n → Bool ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        rademacherSign (rVec i) * d i)
      ⟨(n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, B i ^ 2,
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
      (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure) := by
  let μR : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ uniformBoolMeasure
  let g_i : Fin n → Bool → ℝ := fun i r ↦ rademacherSign r * d i
  have hind := iIndepFun_pi (μ := fun _ : Fin n ↦ uniformBoolMeasure)
    (X := g_i) fun _ ↦ Measurable.of_discrete.aemeasurable
  let c : Fin n → ℝ≥0 := fun i ↦ ⟨B i ^ 2, sq_nonneg (B i)⟩
  have h_coord : ∀ i : Fin n, HasSubgaussianMGF (fun rVec : Fin n → Bool ↦ g_i i (rVec i))
      (c i) μR := fun i ↦ by
    have hbase : HasSubgaussianMGF (g_i i) (c i) uniformBoolMeasure := by
      refine ⟨fun _ ↦ Integrable.of_finite, fun t ↦ ((hasSubgaussianMGF_rademacherSign_mul
        (d i)).mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
      have hB0 : 0 ≤ B i := (abs_nonneg _).trans (hB i)
      have hsq : d i ^ 2 ≤ B i ^ 2 := by
        simpa [abs_of_nonneg hB0] using sq_le_sq.mpr (by simpa [abs_of_nonneg hB0] using hB i)
      change d i ^ 2 * t ^ 2 / 2 ≤ B i ^ 2 * t ^ 2 / 2; gcongr
    have hbase' : HasSubgaussianMGF (g_i i) (c i) (μR.map (Function.eval i)) := by
      dsimp only [μR]; rwa [(measurePreserving_eval (fun _ : Fin n ↦ uniformBoolMeasure) i).map_eq]
    exact hbase'.of_map (μ := μR) (Y := Function.eval i) (measurable_pi_apply i).aemeasurable
  have hmul := (HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) hind
    fun i _ ↦ h_coord i).const_mul (n : ℝ)⁻¹
  refine ⟨hmul.integrable_exp_mul, fun t ↦ (hmul.mgf_le t).trans_eq
    (congrArg (fun x : ℝ ↦ Real.exp (x * t ^ 2 / 2)) ?_)⟩
  change (n : ℝ)⁻¹ ^ 2 * ((∑ i : Fin n, c i : ℝ≥0) : ℝ) = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, B i ^ 2
  rw [NNReal.coe_sum]; rfl

private lemma integrable_sqrt_sampleCondMutualInfo_of_finite {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [Finite β] [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (U : Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P] :
    Integrable (fun u ↦ Real.sqrt (2 * (sampleCondMutualInfo X Y U P u).toReal)) (P.map U) ∧
      Integrable (fun u ↦ (Real.sqrt (2 * (sampleCondMutualInfo X Y U P u).toReal)) ^ 2)
        (P.map U) := by
  let _ : Fintype β := Fintype.ofFinite β
  have hm := (measurable_sampleCondMutualInfo (X := X) (Y := Y) (U := U) (P := P)).ennreal_toReal
  have hle : ∀ u, (sampleCondMutualInfo X Y U P u).toReal ≤ Real.log (Fintype.card β) := fun u ↦
    ENNReal.toReal_le_of_le_ofReal (Real.log_natCast_nonneg _)
      (sampleCondMutualInfo_le_log_card X Y U P u)
  refine ⟨Integrable.of_mem_Icc 0 (Real.sqrt (2 * Real.log (Fintype.card β)))
    ((hm.const_mul 2).sqrt).aemeasurable (ae_of_all _ fun u ↦
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (by gcongr; exact hle u)⟩),
    Integrable.of_mem_Icc 0 (2 * Real.log (Fintype.card β))
      (((hm.const_mul 2).sqrt).pow_const 2).aemeasurable (ae_of_all _ fun u ↦ ?_)⟩
  rw [Real.sq_sqrt (mul_nonneg zero_le_two ENNReal.toReal_nonneg)]
  exact ⟨mul_nonneg zero_le_two ENNReal.toReal_nonneg, by gcongr; exact hle u⟩

private lemma integral_sqrt_sampleCondMutualInfo_le {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [Finite β] [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (U : Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    ∫ u, Real.sqrt (2 * (sampleCondMutualInfo X Y U P u).toReal) ∂(P.map U) ≤
      Real.sqrt (2 * (condMutualInfoRV X Y U P).toReal) := by
  have ⟨h1, h2⟩ := integrable_sqrt_sampleCondMutualInfo_of_finite X Y U P
  have hj := (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
    (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) h1 h2
  have hcongr : (fun u ↦ (Real.sqrt (2 * (sampleCondMutualInfo X Y U P u).toReal)) ^ 2) =
      fun u ↦ 2 * (sampleCondMutualInfo X Y U P u).toReal := by
    ext u; exact Real.sq_sqrt (mul_nonneg zero_le_two ENNReal.toReal_nonneg)
  rw [hcongr, integral_const_mul] at hj
  have h_eq : ∫ u, (sampleCondMutualInfo X Y U P u).toReal ∂(P.map U) =
      (condMutualInfoRV X Y U P).toReal := by
    rw [condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hX hY hU]
    exact integral_toReal measurable_sampleCondMutualInfo.aemeasurable
      (ae_of_all _ fun u ↦ (sampleCondMutualInfo_ne_top_of_finite_right X Y U P u).lt_top)
  rw [h_eq] at hj
  rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt hj

private lemma bounded_cond_lintegral_le {n : ℕ} {𝒵 𝒲 γ : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲] [Nonempty 𝒲]
    [MeasurableSpace γ] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (loss : 𝒲 → 𝒵 → ℝ) {a b : ℝ} (hab : a < b)
    (h_meas : Measurable (Function.uncurry loss)) (h_bound : ∀ w z, loss w z ∈ Set.Icc a b)
    (i : Fin n) (U : (((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲) → γ) (hU : Measurable U)
    (φ : γ → 𝒵 × 𝒵) (hφ : Measurable φ)
    (h_indep : (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.2 i)
      ⟂ᵢ[supersampleLaw ξ alg] U) :
    ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
        (fun q : γ × 𝒲 × Bool ↦ rademacherSign q.2.2 *
          (loss q.2.1 (φ q.1).1 - loss q.2.1 (φ q.1).2)) Prod.fst
        (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) U (supersampleLaw ξ alg)) lam u)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) U (supersampleLaw ξ alg) u)
        ∂((supersampleLaw ξ alg).map U) ≤
      ENNReal.ofReal ((b - a) * ∫ p, Real.sqrt (2 * (sampleCondMutualInfo
        (fun q ↦ q.2) (fun q ↦ q.1.2 i) U (supersampleLaw ξ alg) (U p)).toReal)
        ∂(supersampleLaw ξ alg)) := by
  let P := supersampleLaw ξ alg
  let P' := condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) U P
  let f : 𝒲 → Bool → γ → ℝ := fun w r u ↦ rademacherSign r * (loss w (φ u).1 - loss w (φ u).2)
  have hf_meas : Measurable (fun p : 𝒲 × Bool × γ ↦ f p.1 p.2.1 p.2.2) :=
    (measurable_rademacherSign.comp (measurable_fst.comp measurable_snd)).mul
      ((h_meas.comp (measurable_fst.prodMk (measurable_fst.comp (hφ.comp
        (measurable_snd.comp measurable_snd))))).sub (h_meas.comp (measurable_fst.prodMk
        (measurable_snd.comp (hφ.comp (measurable_snd.comp measurable_snd))))))
  have hcd := condDistrib_comp_condDecoupledLaw_ae (P := P) (X := fun p ↦ p.2)
    (Y := fun p ↦ p.1.2 i) (U := U)
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).aemeasurable
    hU.aemeasurable h_indep (map_supersample_rVec_eval ξ alg i) hf_meas
  have hae : ∀ᵐ u ∂(P.map U), invFenchelConj (fun lam ↦ sampleCondCGF
        (fun q : γ × 𝒲 × Bool ↦ f q.2.1 q.2.2 q.1) Prod.fst P' lam u)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) U P u) ≤
      ENNReal.ofReal ((b - a) * Real.sqrt (2 * (sampleCondMutualInfo
        (fun q ↦ q.2) (fun q ↦ q.1.2 i) U P u).toReal)) := by
    filter_upwards [hcd] with u hu
    let c : ℝ≥0 := ⟨(b - a) ^ 2, sq_nonneg _⟩
    have hcgf : ∀ lam > 0, sampleCondCGF (fun q : γ × 𝒲 × Bool ↦ f q.2.1 q.2.2 q.1)
        Prod.fst P' lam u ≤ ENNReal.ofReal ((c : ℝ) * lam ^ 2 / 2) := fun lam _ ↦ by
      have hfu : Measurable (fun xy : 𝒲 × Bool ↦ f xy.1 xy.2 u) :=
        hf_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
      have hfu_int : Integrable (fun xy : 𝒲 × Bool ↦ f xy.1 xy.2 u)
          ((condDistrib (fun p ↦ p.2) U P u).prod uniformBoolMeasure) := by
        refine Integrable.of_mem_Icc (a - b) (b - a) hfu.aemeasurable
          (ae_of_all _ fun ⟨w, r⟩ ↦ ?_)
        have h1 := h_bound w (φ u).1; have h2 := h_bound w (φ u).2
        cases r
        · rw [show f w false u = -(loss w (φ u).1 - loss w (φ u).2) by
            simp [f, rademacherSign_false]]
          exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
        · rw [show f w true u = loss w (φ u).1 - loss w (φ u).2 by simp [f, rademacherSign_true]]
          exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      rw [sampleCondCGF_def, hu,
        ← centeredCGF_map hfu.aemeasurable measurable_id.aestronglyMeasurable lam]
      change centeredCGF (Function.uncurry (fun w r ↦ f w r u)) _ lam ≤ _
      refine centeredCGF_prod_le_of_hasSubgaussianMGF hfu hfu_int (fun w ↦ ?_) (fun w ↦ ?_) lam
      · dsimp only [f]
        rw [integral_mul_const, integral_rademacherSign_uniformBoolMeasure, zero_mul]
      · have h1 := h_bound w (φ u).1; have h2 := h_bound w (φ u).2
        have hd : |loss w (φ u).1 - loss w (φ u).2| ≤ b - a :=
          abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
        have hsub := hasSubgaussianMGF_rademacherSign_mul (loss w (φ u).1 - loss w (φ u).2)
        refine ⟨hsub.integrable_exp_mul, fun t ↦ (hsub.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
        have hsq : (loss w (φ u).1 - loss w (φ u).2) ^ 2 ≤ (b - a) ^ 2 := by
          simpa [abs_of_nonneg (sub_nonneg.mpr hab.le)] using sq_le_sq.mpr
            (by simpa [abs_of_nonneg (sub_nonneg.mpr hab.le)] using hd)
        change (loss w (φ u).1 - loss w (φ u).2) ^ 2 * t ^ 2 / 2 ≤ (b - a) ^ 2 * t ^ 2 / 2
        gcongr
    have hI_ne : sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) U P u ≠ ⊤ :=
      sampleCondMutualInfo_ne_top_of_finite_right _ _ _ _ _
    refine ((invFenchelConj_le_invFenchelConj hcgf _).trans
      (invFenchelConj_le_of_le_mul_sq c.coe_nonneg ENNReal.toReal_nonneg
        (ENNReal.ofReal_toReal hI_ne).ge fun lam _ ↦ le_rfl)).trans_eq ?_
    congr 1
    have hmul : 2 * (c : ℝ) * (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i)
        U P u).toReal = (b - a) ^ 2 * (2 * (sampleCondMutualInfo (fun p ↦ p.2)
          (fun p ↦ p.1.2 i) U P u).toReal) := by
      change 2 * (b - a) ^ 2 * _ = _; ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hab.le)]
  have hint := (integrable_sqrt_sampleCondMutualInfo_of_finite
    (fun q ↦ q.2) (fun q ↦ q.1.2 i) U P).1
  calc ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
        (fun q : γ × 𝒲 × Bool ↦ f q.2.1 q.2.2 q.1) Prod.fst P' lam u)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) U P u) ∂(P.map U)
      ≤ ∫⁻ u, ENNReal.ofReal ((b - a) * Real.sqrt (2 * (sampleCondMutualInfo
          (fun q ↦ q.2) (fun q ↦ q.1.2 i) U P u).toReal)) ∂(P.map U) := lintegral_mono_ae hae
    _ = ENNReal.ofReal (∫ u, (b - a) * Real.sqrt (2 * (sampleCondMutualInfo
          (fun q ↦ q.2) (fun q ↦ q.1.2 i) U P u).toReal) ∂(P.map U)) :=
        (ofReal_integral_eq_lintegral_ofReal (hint.const_mul (b - a))
          (ae_of_all _ fun _ ↦ mul_nonneg (sub_nonneg.mpr hab.le) (Real.sqrt_nonneg _))).symm
    _ = ENNReal.ofReal ((b - a) * ∫ p, Real.sqrt (2 * (sampleCondMutualInfo
          (fun q ↦ q.2) (fun q ↦ q.1.2 i) U P (U p)).toReal) ∂P) := by
        rw [integral_const_mul, (integral_map hU.aemeasurable hint.aestronglyMeasurable).symm]

private lemma bounded_cond_bound_finish {n : ℕ} [NeZero n] {𝒵 𝒲 γ : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲] [Nonempty 𝒲]
    [MeasurableSpace γ] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (loss : 𝒲 → 𝒵 → ℝ) {a b : ℝ} (hab : a < b)
    (U : Fin n → (((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲) → γ) (hU : ∀ i, Measurable (U i))
    (h1_enn : ENNReal.ofReal (expectedGenError ξ alg loss) ≤ (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n,
      ENNReal.ofReal ((b - a) * ∫ p, Real.sqrt (2 * (sampleCondMutualInfo
        (fun q ↦ q.2) (fun q ↦ q.1.2 i) (U i) (supersampleLaw ξ alg) (U i p)).toReal)
        ∂(supersampleLaw ξ alg))) :
    expectedGenError ξ alg loss ≤
        (b - a) / n * ∑ i : Fin n, ∫ p, Real.sqrt (2 * (sampleCondMutualInfo
          (fun q ↦ q.2) (fun q ↦ q.1.2 i) (U i) (supersampleLaw ξ alg) (U i p)).toReal)
          ∂(supersampleLaw ξ alg) ∧
      (b - a) / n * ∑ i : Fin n, ∫ p, Real.sqrt (2 * (sampleCondMutualInfo
          (fun q ↦ q.2) (fun q ↦ q.1.2 i) (U i) (supersampleLaw ξ alg) (U i p)).toReal)
          ∂(supersampleLaw ξ alg) ≤
        (b - a) / n * ∑ i : Fin n, Real.sqrt (2 * (condMutualInfoRV
          (fun q ↦ q.2) (fun q ↦ q.1.2 i) (U i) (supersampleLaw ξ alg)).toReal) := by
  let P := supersampleLaw ξ alg
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
      mul_nonneg (sub_nonneg.mpr hab.le) (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (NeZero.pos n)),
    ← ENNReal.ofReal_mul (by positivity), ← Finset.mul_sum,
    show (n : ℝ)⁻¹ * ((b - a) * ∑ i : Fin n, ∫ p, Real.sqrt (2 * (sampleCondMutualInfo
      (fun q ↦ q.2) (fun q ↦ q.1.2 i) (U i) P (U i p)).toReal) ∂P) =
      (b - a) / n * ∑ i : Fin n, ∫ p, Real.sqrt (2 * (sampleCondMutualInfo
        (fun q ↦ q.2) (fun q ↦ q.1.2 i) (U i) P (U i p)).toReal) ∂P by ring] at h1_enn
  refine ⟨ENNReal.ofReal_le_ofReal_iff (mul_nonneg (div_nonneg (sub_nonneg.mpr hab.le)
    (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ Real.sqrt_nonneg _)) |>.mp h1_enn,
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (div_nonneg (sub_nonneg.mpr hab.le) (Nat.cast_nonneg n))⟩
  have hint := (integrable_sqrt_sampleCondMutualInfo_of_finite
    (fun q ↦ q.2) (fun q ↦ q.1.2 i) (U i) P).1
  rw [← integral_map (hU i).aemeasurable hint.aestronglyMeasurable]
  exact integral_sqrt_sampleCondMutualInfo_le _ _ _ P
    (by fun_prop) (by fun_prop) (hU i).aemeasurable

end Helpers

section BoundedBounds

variable {n : ℕ} [NeZero n] {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
  [StandardBorelSpace 𝒲] [Nonempty 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
  (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (loss : 𝒲 → 𝒵 → ℝ)

/-- **Bounded ICIMI generalization bound**: for $\ell(w, z) \in [a, b]$ with $a < b$,
$\mathrm{gen}(\xi, P_{W \mid Z_{[n]}}) \le \frac{b-a}{n} \sum_{i=1}^n
\mathbb{E}[\sqrt{2 I_{Z_i^\pm}(W; R_i)}] \le \frac{b-a}{n} \sum_{i=1}^n
\sqrt{2 I(W; R_i \mid Z_i^\pm)}$. -/
theorem icimi_bound_bounded {a b : ℝ} (hab : a < b)
    (h_meas : Measurable (Function.uncurry loss)) (h_bound : ∀ w z, loss w z ∈ Set.Icc a b) :
    expectedGenError ξ alg loss ≤
        (b - a) / n * ∑ i : Fin n, ∫ p, Real.sqrt (2 * (sampleCondMutualInfo
          (fun q ↦ q.2) (fun q ↦ q.1.2 i) (fun q ↦ q.1.1 i)
          (supersampleLaw ξ alg) (p.1.1 i)).toReal) ∂(supersampleLaw ξ alg) ∧
      (b - a) / n * ∑ i : Fin n, ∫ p, Real.sqrt (2 * (sampleCondMutualInfo
          (fun q ↦ q.2) (fun q ↦ q.1.2 i) (fun q ↦ q.1.1 i)
          (supersampleLaw ξ alg) (p.1.1 i)).toReal) ∂(supersampleLaw ξ alg) ≤
        (b - a) / n * ∑ i : Fin n, Real.sqrt (2 * (condMutualInfoRV
          (fun q ↦ q.2) (fun q ↦ q.1.2 i) (fun q ↦ q.1.1 i)
          (supersampleLaw ξ alg)).toReal) := by
  have henn := (icimi_bound_ennreal ξ alg loss h_meas
    (integrable_joint_of_mem_Icc ξ alg h_meas h_bound)
    (integrable_decoupled_of_mem_Icc ξ alg h_meas h_bound)).1
  have hpt : ∀ i : Fin n, ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
        (fun q : (𝒵 × 𝒵) × 𝒲 × Bool ↦ rademacherSign q.2.2 *
          (loss q.2.1 q.1.1 - loss q.2.1 q.1.2)) Prod.fst
        (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
          (supersampleLaw ξ alg)) lam u)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
          (supersampleLaw ξ alg) u) ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1 i)) ≤
      ENNReal.ofReal ((b - a) * ∫ p, Real.sqrt (2 * (sampleCondMutualInfo
        (fun q ↦ q.2) (fun q ↦ q.1.2 i) (fun q ↦ q.1.1 i) (supersampleLaw ξ alg)
          (p.1.1 i)).toReal) ∂(supersampleLaw ξ alg)) := fun i ↦
    bounded_cond_lintegral_le ξ alg loss hab h_meas h_bound i (fun p ↦ p.1.1 i)
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)) id measurable_id
      (indepFun_supersample_rVec_eval_zTable_eval ξ alg i)
  exact bounded_cond_bound_finish ξ alg loss hab (fun i p ↦ p.1.1 i)
    (fun i ↦ (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
    (henn.trans (by gcongr with i; exact hpt i))

/-- **CIMI generalization bound for `[0, 1]`-bounded losses**: for $\ell(w, z) \in [0, 1]$,
$\mathrm{gen}(\xi, P_{W \mid Z_{[n]}}) \le n^{-1} \sum_{i=1}^n
\mathbb{E}[\sqrt{2 I_{Z_{[n]}^\pm}(W; R_i)}] \le n^{-1} \sum_{i=1}^n
\sqrt{2 I(W; R_i \mid Z_{[n]}^\pm)}$. -/
theorem cimi_bound (h_meas : Measurable (Function.uncurry loss))
    (h_bound : ∀ w z, loss w z ∈ Set.Icc (0 : ℝ) 1) :
    expectedGenError ξ alg loss ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ p, Real.sqrt (2 * (sampleCondMutualInfo
          (fun q ↦ q.2) (fun q ↦ q.1.2 i) (fun q ↦ q.1.1)
          (supersampleLaw ξ alg) p.1.1).toReal) ∂(supersampleLaw ξ alg) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ p, Real.sqrt (2 * (sampleCondMutualInfo
          (fun q ↦ q.2) (fun q ↦ q.1.2 i) (fun q ↦ q.1.1)
          (supersampleLaw ξ alg) p.1.1).toReal) ∂(supersampleLaw ξ alg) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, Real.sqrt (2 * (condMutualInfoRV
          (fun q ↦ q.2) (fun q ↦ q.1.2 i) (fun q ↦ q.1.1)
          (supersampleLaw ξ alg)).toReal) := by
  have henn := (cimi_general_bound_ennreal ξ alg loss h_meas
    (integrable_joint_of_mem_Icc ξ alg h_meas h_bound)
    (integrable_decoupled_of_mem_Icc ξ alg h_meas h_bound)).1
  have hpt : ∀ i : Fin n, ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
        (fun q : (Fin n → 𝒵 × 𝒵) × 𝒲 × Bool ↦ rademacherSign q.2.2 *
          (loss q.2.1 (q.1 i).1 - loss q.2.1 (q.1 i).2)) Prod.fst
        (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg)) lam u)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg) u) ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ≤
      ENNReal.ofReal ((1 - 0 : ℝ) * ∫ p, Real.sqrt (2 * (sampleCondMutualInfo
        (fun q ↦ q.2) (fun q ↦ q.1.2 i) (fun q ↦ q.1.1) (supersampleLaw ξ alg)
          p.1.1).toReal) ∂(supersampleLaw ξ alg)) := fun i ↦
    bounded_cond_lintegral_le ξ alg loss zero_lt_one h_meas h_bound i (fun p ↦ p.1.1)
      (measurable_fst.comp measurable_fst) (Function.eval i) (measurable_pi_apply i)
      (indepFun_supersample_rVec_eval_zTable ξ alg i)
  have h := bounded_cond_bound_finish ξ alg loss zero_lt_one (fun _ p ↦ p.1.1)
    (fun _ ↦ measurable_fst.comp measurable_fst) (henn.trans (by gcongr with i; exact hpt i))
  rw [sub_zero, one_div] at h; exact h

/-- **CMI generalization bound under pairwise loss-difference domination**:
if $|\ell(w, z_1) - \ell(w, z_2)| \le \Delta(z_1, z_2)$ and $\Delta(Z_1, Z_2)^2$ is integrable
under $\xi \otimes \xi$, then $\mathrm{gen}(\xi, P_{W \mid Z_{[n]}}) \le
\sqrt{\frac{2}{n} \mathbb{E}[\Delta(Z_1, Z_2)^2]\, I(W; R_{[n]} \mid Z_{[n]}^\pm)}$. -/
theorem cmi_bound (h_meas : Measurable (Function.uncurry loss))
    (h_int_joint : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (jointSampleLaw ξ alg))
    (h_int_dec : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg))
    (Δ : 𝒵 → 𝒵 → ℝ) (hΔ_bound : ∀ w z₁ z₂, |loss w z₁ - loss w z₂| ≤ Δ z₁ z₂)
    (hΔ_sq_int : Integrable (fun p : 𝒵 × 𝒵 ↦ Δ p.1 p.2 ^ 2) (ξ.prod ξ)) :
    expectedGenError ξ alg loss ≤
      Real.sqrt (2 / n * (∫ p, Δ p.1 p.2 ^ 2 ∂(ξ.prod ξ)) *
        (condMutualInfoRV (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.2)
          (fun p ↦ p.1.2) (fun p ↦ p.1.1) (supersampleLaw ξ alg)).toReal) := by
  let P := supersampleLaw ξ alg
  let X : (((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲) → 𝒲 := fun p ↦ p.2
  let Y : (((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲) → Fin n → Bool := fun p ↦ p.1.2
  let U : (((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲) → Fin n → 𝒵 × 𝒵 := fun p ↦ p.1.1
  let Q := condDecoupledLaw X Y U P
  let μR : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ uniformBoolMeasure
  let f : 𝒲 → (Fin n → Bool) → (Fin n → 𝒵 × 𝒵) → ℝ := fun w rVec u ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n, rademacherSign (rVec i) * (loss w (u i).1 - loss w (u i).2)
  have hf_meas : Measurable (fun p : 𝒲 × (Fin n → Bool) × (Fin n → 𝒵 × 𝒵) ↦
      f p.1 p.2.1 p.2.2) := by
    refine (Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_).const_mul _
    exact (measurable_rademacherSign.comp ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_snd))).mul
      ((h_meas.comp (measurable_fst.prodMk (measurable_fst.comp
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))).sub
      (h_meas.comp (measurable_fst.prodMk (measurable_snd.comp
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))))
  have hcd := condDistrib_comp_condDecoupledLaw_ae (P := P) (X := X) (Y := Y) (U := U)
    (measurable_snd.comp measurable_fst).aemeasurable
    (measurable_fst.comp measurable_fst).aemeasurable
    (indepFun_supersample_rVec_zTable ξ alg) (map_supersample_rVec ξ alg) hf_meas
  let v : (Fin n → 𝒵 × 𝒵) → ℝ := fun u ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, Δ (u i).1 (u i).2 ^ 2
  have hv_nonneg : ∀ u, 0 ≤ v u := fun u ↦
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsample_le : ∀ lam : ℝ, ∀ᵐ u ∂(P.map U),
      sampleCondCGF (fun q ↦ f q.2.1 q.2.2 q.1) Prod.fst Q lam u ≤
        ENNReal.ofReal (v u * lam ^ 2 / 2) := fun lam ↦ by
    filter_upwards [hcd] with u hu
    have hfu_meas : Measurable (fun wr : 𝒲 × (Fin n → Bool) ↦ f wr.1 wr.2 u) :=
      hf_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    have hfu_int : Integrable (fun wr : 𝒲 × (Fin n → Bool) ↦ f wr.1 wr.2 u)
        ((condDistrib X U P u).prod μR) := by
      let B : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, Δ (u i).1 (u i).2
      refine Integrable.of_mem_Icc (-B) B hfu_meas.aemeasurable (ae_of_all _ fun ⟨w, rVec⟩ ↦ ?_)
      refine abs_le.mp ?_
      dsimp only [f, B]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)) (by positivity)
      rw [abs_mul, abs_rademacherSign, one_mul]
      exact hΔ_bound w (u i).1 (u i).2
    rw [sampleCondCGF_def, hu,
      ← centeredCGF_map hfu_meas.aemeasurable measurable_id.aestronglyMeasurable lam]
    change centeredCGF (Function.uncurry (fun w rVec ↦ f w rVec u))
      ((condDistrib X U P u).prod μR) lam ≤
      ENNReal.ofReal (↑(⟨v u, hv_nonneg u⟩ : ℝ≥0) * lam ^ 2 / 2)
    exact centeredCGF_prod_le_of_hasSubgaussianMGF hfu_meas hfu_int
      (fun w ↦ integral_rademacher_avg_eq_zero (fun i ↦ loss w (u i).1 - loss w (u i).2))
      (fun w ↦ hasSubgaussianMGF_rademacher_avg (fun i ↦ loss w (u i).1 - loss w (u i).2)
        (fun i ↦ Δ (u i).1 (u i).2) (fun i ↦ hΔ_bound w (u i).1 (u i).2)) lam
  have hv_int : Integrable v (P.map U) := by
    rw [show P.map U = Measure.pi fun _ : Fin n ↦ ξ.prod ξ from map_supersample_zTable ξ alg]
    exact (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_eval_pi (ξ.prod ξ) hΔ_sq_int i).const_mul _
  have hv_val : ∫ u, v u ∂(P.map U) = (n : ℝ)⁻¹ * ∫ p, Δ p.1 p.2 ^ 2 ∂(ξ.prod ξ) := by
    rw [show P.map U = Measure.pi fun _ : Fin n ↦ ξ.prod ξ from map_supersample_zTable ξ alg]
    dsimp only [v]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_eval_pi (ξ.prod ξ) hΔ_sq_int i]
    simp_rw [integral_eval_pi (ξ.prod ξ) hΔ_sq_int, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n); field_simp [hn]
  let c : ℝ := (n : ℝ)⁻¹ * ∫ p, Δ p.1 p.2 ^ 2 ∂(ξ.prod ξ)
  have hc_nonneg : 0 ≤ c := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hcondCGF_le : ∀ lam > 0, condCGF (fun q ↦ f q.2.1 q.2.2 q.1) Prod.fst Q lam ≤
      ENNReal.ofReal (c * lam ^ 2 / 2) := fun lam _ ↦ by
    rw [condCGF_def, ← Measure.fst, fst_condDecoupledLaw]
    calc ∫⁻ u, sampleCondCGF (fun q ↦ f q.2.1 q.2.2 q.1) Prod.fst Q lam u ∂(P.map U)
        ≤ ∫⁻ u, ENNReal.ofReal (v u * lam ^ 2 / 2) ∂(P.map U) :=
          lintegral_mono_ae (hsample_le lam)
      _ = ENNReal.ofReal (∫ u, v u * lam ^ 2 / 2 ∂(P.map U)) :=
          (ofReal_integral_eq_lintegral_ofReal ((hv_int.mul_const _).div_const _)
            (ae_of_all _ fun u ↦
              div_nonneg (mul_nonneg (hv_nonneg u) (sq_nonneg _)) zero_le_two)).symm
      _ = ENNReal.ofReal (c * lam ^ 2 / 2) := by rw [integral_div, integral_mul_const, hv_val]
  have hI_ne : condMutualInfoRV X Y U P ≠ ⊤ := condMutualInfoRV_ne_top_of_finite_right X Y U P
  have hinv_le : invFenchelConj (condCGF (fun q ↦ f q.2.1 q.2.2 q.1) Prod.fst Q)
      (condMutualInfoRV X Y U P) ≤
      ENNReal.ofReal (Real.sqrt (2 * c * (condMutualInfoRV X Y U P).toReal)) :=
    (invFenchelConj_le_invFenchelConj hcondCGF_le _).trans
      (invFenchelConj_le_of_le_mul_sq hc_nonneg ENNReal.toReal_nonneg
        (ENNReal.ofReal_toReal hI_ne).ge fun lam _ ↦ le_rfl)
  have hcmi := cmi_general_bound ξ alg loss h_meas h_int_joint h_int_dec
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hinv_le)
  refine (hcmi.1.trans hcmi.2).trans
    ((ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) hinv_le).trans_eq ?_)
  rw [show 2 * c * (condMutualInfoRV X Y U P).toReal =
    2 / n * (∫ p, Δ p.1 p.2 ^ 2 ∂(ξ.prod ξ)) * (condMutualInfoRV X Y U P).toReal by
      dsimp only [c]; ring]

/-- **CMI generalization bound for `[0, 1]`-bounded losses**:
if $\ell(w, z) \in [0, 1]$, then
$\mathrm{gen}(\xi, P_{W \mid Z_{[n]}}) \le \sqrt{2 I(W; R_{[n]} \mid Z_{[n]}^\pm)}$. -/
theorem cmi_bound_unit_interval (h_meas : Measurable (Function.uncurry loss))
    (h_bound : ∀ w z, loss w z ∈ Set.Icc (0 : ℝ) 1) :
    expectedGenError ξ alg loss ≤
      Real.sqrt (2 *
        (condMutualInfoRV (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.2)
          (fun p ↦ p.1.2) (fun p ↦ p.1.1) (supersampleLaw ξ alg)).toReal) := by
  have hcmi := cmi_bound ξ alg loss h_meas
    (integrable_joint_of_mem_Icc ξ alg h_meas h_bound)
    (integrable_decoupled_of_mem_Icc ξ alg h_meas h_bound) (fun _ _ ↦ 1)
    (fun w z₁ z₂ ↦ by
      obtain ⟨h1a, h1b⟩ := h_bound w z₁; obtain ⟨h2a, h2b⟩ := h_bound w z₂
      rw [abs_le]; exact ⟨by linarith, by linarith⟩)
    (integrable_const _)
  refine hcmi.trans (Real.sqrt_le_sqrt ?_)
  have h2_le : 2 / (n : ℝ) ≤ 2 := div_le_self zero_le_two (Nat.one_le_cast.mpr (NeZero.pos n))
  simp only [one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one]
  exact mul_le_mul_of_nonneg_right h2_le ENNReal.toReal_nonneg

/-- **ICIMI generalization bound for `[0, 1]`-bounded losses**:
if $\ell(w, z) \in [0, 1]$, then
$\mathrm{gen}(\xi, P_{W \mid Z_{[n]}}) \le n^{-1} \sum_{i=1}^n
\mathbb{E}[\sqrt{2 I_{Z_i^\pm}(W; R_i)}] \le n^{-1} \sum_{i=1}^n
\sqrt{2 I(W; R_i \mid Z_i^\pm)}$. -/
theorem icimi_bound_unit_interval (h_meas : Measurable (Function.uncurry loss))
    (h_bound : ∀ w z, loss w z ∈ Set.Icc (0 : ℝ) 1) :
    expectedGenError ξ alg loss ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ p, Real.sqrt (2 * (sampleCondMutualInfo
          (fun q ↦ q.2) (fun q ↦ q.1.2 i) (fun q ↦ q.1.1 i)
          (supersampleLaw ξ alg) (p.1.1 i)).toReal) ∂(supersampleLaw ξ alg) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ p, Real.sqrt (2 * (sampleCondMutualInfo
          (fun q ↦ q.2) (fun q ↦ q.1.2 i) (fun q ↦ q.1.1 i)
          (supersampleLaw ξ alg) (p.1.1 i)).toReal) ∂(supersampleLaw ξ alg) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, Real.sqrt (2 * (condMutualInfoRV
          (fun q ↦ q.2) (fun q ↦ q.1.2 i) (fun q ↦ q.1.1 i)
          (supersampleLaw ξ alg)).toReal) := by
  have h := icimi_bound_bounded ξ alg loss zero_lt_one h_meas h_bound
  rw [sub_zero, one_div] at h; exact h

end BoundedBounds

section UnitIntervalUnconditional

variable {n : ℕ} [NeZero n] {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
  (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
  (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (loss : 𝒲 → 𝒵 → ℝ)

/-- **MI generalization bound for `[0, 1]`-bounded losses**:
if $\ell(w, z) \in [0, 1]$ and $I(W; Z_{[n]}) < \infty$, then
$\mathrm{gen}(\xi, P_{W \mid Z_{[n]}}) \le \sqrt{(2n)^{-1} I(W; Z_{[n]})}$. -/
theorem mi_bound_unit_interval (h_meas : Measurable (Function.uncurry loss))
    (h_bound : ∀ w z, loss w z ∈ Set.Icc (0 : ℝ) 1)
    (hfin : mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1)
      (jointSampleLaw ξ alg) ≠ ⊤) :
    expectedGenError ξ alg loss ≤
      Real.sqrt ((2 * (n : ℝ))⁻¹ *
        (mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1)
          (jointSampleLaw ξ alg)).toReal) := by
  have h_sub : ∀ w : 𝒲, HasSubgaussianMGF (fun z ↦ loss w z - popLoss ξ loss w) (4⁻¹ : ℝ≥0) ξ :=
    fun w ↦ by
      have hsg := hasSubgaussianMGF_of_mem_Icc (μ := ξ) (X := fun z ↦ loss w z)
        (h_meas.comp measurable_prodMk_left).aemeasurable (ae_of_all _ fun z ↦ h_bound w z)
      have hσ : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = 4⁻¹ := by ext; norm_num
      rw [hσ] at hsg
      change HasSubgaussianMGF (fun z ↦ loss w z - popLoss ξ loss w) 4⁻¹ ξ
      simpa only [popLoss_def] using hsg
  refine (mi_bound ξ alg loss (4⁻¹ : ℝ≥0) h_meas h_sub
    (integrable_joint_of_mem_Icc ξ alg h_meas h_bound)
    (integrable_popLoss_of_mem_Icc ξ alg h_meas h_bound) hfin).trans_eq ?_
  congr 1; simp only [NNReal.coe_inv, NNReal.coe_ofNat]; ring

/-- **IMI generalization bound for `[0, 1]`-bounded losses**:
if $\ell(w, z) \in [0, 1]$ and $I(W; Z_i) < \infty$ for every $i$, then
$\mathrm{gen}(\xi, P_{W \mid Z_{[n]}}) \le n^{-1} \sum_{i=1}^n \sqrt{2^{-1} I(W; Z_i)}$. -/
theorem imi_bound_unit_interval (h_meas : Measurable (Function.uncurry loss))
    (h_bound : ∀ w z, loss w z ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ i : Fin n, mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1 i)
      (jointSampleLaw ξ alg) ≠ ⊤) :
    expectedGenError ξ alg loss ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, Real.sqrt (2⁻¹ *
        (mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1 i)
          (jointSampleLaw ξ alg)).toReal) := by
  let ψNeg : ℝ → ℝ≥0∞ := fun lam ↦ ENNReal.ofReal ((4⁻¹ : ℝ) * lam ^ 2 / 2)
  have hψ : ∀ i : Fin n, ∀ lam > 0,
      centeredCGF (fun p : (Fin n → 𝒵) × 𝒲 ↦ -loss p.2 (p.1 i))
        (decoupledSampleLaw ξ alg) lam ≤ ψNeg lam := fun i lam _ ↦ by
    have hm : Measurable (fun p : (Fin n → 𝒵) × 𝒲 ↦ -loss p.2 (p.1 i)) :=
      (h_meas.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))).neg
    have hsg := hasSubgaussianMGF_of_mem_Icc (μ := decoupledSampleLaw ξ alg)
      (X := fun p : (Fin n → 𝒵) × 𝒲 ↦ -loss p.2 (p.1 i)) (a := -1) (b := 0) hm.aemeasurable
      (ae_of_all _ fun p ↦ ⟨neg_le_neg (h_bound p.2 (p.1 i)).2,
        neg_nonpos.mpr (h_bound p.2 (p.1 i)).1⟩)
    have hσ : ((‖(0 : ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) = 4⁻¹ := by ext; norm_num
    rw [hσ] at hsg; exact centeredCGF_le_of_hasSubgaussianMGF hsg lam
  have hfin_conj : ∀ i : Fin n, invFenchelConj ψNeg
      (mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1 i)
        (jointSampleLaw ξ alg)) ≠ ⊤ := fun i ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (invFenchelConj_le_of_le_mul_sq (by positivity) ENNReal.toReal_nonneg
        (ENNReal.ofReal_toReal (hfin i)).ge fun lam _ ↦ le_rfl)
  refine (imi_bound ξ alg loss ψNeg h_meas
    (integrable_joint_of_mem_Icc ξ alg h_meas h_bound)
    (integrable_decoupled_of_mem_Icc ξ alg h_meas h_bound) hψ hfin_conj).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity))
  refine (toReal_invFenchelConj_le_sqrt (ψ := ψNeg)
    (η := mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg))
    (by positivity) (hfin i) fun lam _ ↦ le_rfl).trans_eq ?_
  congr 1; ring

end UnitIntervalUnconditional

end Papers.arxiv_2012_09922
