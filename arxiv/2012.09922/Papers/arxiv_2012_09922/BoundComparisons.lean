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

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Information-Theoretic Generalization Bound Comparisons

This module formalizes the information-measure inequalities, common inverse Fenchel conjugate
comparisons, bounded-loss square-root comparisons, and concrete strict-gap witnesses of the
generalization-bound dominance lattice (MI, IMI, CMI, CIMI, and ICIMI) on arbitrary measurable
sample spaces `𝒵` and standard Borel nonempty parameter spaces `𝒲` (`arXiv:2012.09922v2`).

## Main declarations

* **Core information-measure comparisons**:
  `Papers.arxiv_2012_09922.icimi_condMutualInfo_le_cimi`,
  `Papers.arxiv_2012_09922.icimi_condMutualInfo_le_imi`,
  `Papers.arxiv_2012_09922.imi_mutualInfo_le_mi`,
  `Papers.arxiv_2012_09922.cimi_condMutualInfo_le_cmi`,
  `Papers.arxiv_2012_09922.cmi_condMutualInfo_le_mi`,
  `Papers.arxiv_2012_09922.sum_cimi_condMutualInfo_le_cmi`.
* **Finiteness and real-valued comparisons**:
  `Papers.arxiv_2012_09922.icimi_condMutualInfo_le_log_two`,
  `Papers.arxiv_2012_09922.icimi_condMutualInfo_ne_top`,
  `Papers.arxiv_2012_09922.cimi_condMutualInfo_le_log_two`,
  `Papers.arxiv_2012_09922.cimi_condMutualInfo_ne_top`,
  `Papers.arxiv_2012_09922.cmi_condMutualInfo_le_log_card`,
  `Papers.arxiv_2012_09922.cmi_condMutualInfo_ne_top`,
  `Papers.arxiv_2012_09922.toReal_icimi_condMutualInfo_le_cimi`,
  `Papers.arxiv_2012_09922.toReal_icimi_condMutualInfo_le_imi`,
  `Papers.arxiv_2012_09922.toReal_imi_mutualInfo_le_mi`,
  `Papers.arxiv_2012_09922.toReal_cimi_condMutualInfo_le_cmi`,
  `Papers.arxiv_2012_09922.toReal_cmi_condMutualInfo_le_mi`,
  `Papers.arxiv_2012_09922.sum_toReal_cimi_condMutualInfo_le_cmi`.
* **Common inverse Fenchel conjugate lattice**:
  `Papers.arxiv_2012_09922.icimi_invFenchelConj_le_cimi`,
  `Papers.arxiv_2012_09922.cimi_invFenchelConj_le_cmi`,
  `Papers.arxiv_2012_09922.cmi_invFenchelConj_le_mi`,
  `Papers.arxiv_2012_09922.icimi_invFenchelConj_le_imi`,
  `Papers.arxiv_2012_09922.imi_invFenchelConj_le_mi`,
  `Papers.arxiv_2012_09922.toReal_icimi_invFenchelConj_le_cimi`,
  `Papers.arxiv_2012_09922.toReal_cimi_invFenchelConj_le_cmi`,
  `Papers.arxiv_2012_09922.toReal_cmi_invFenchelConj_le_mi`,
  `Papers.arxiv_2012_09922.toReal_icimi_invFenchelConj_le_imi`,
  `Papers.arxiv_2012_09922.toReal_imi_invFenchelConj_le_mi`.
* **Bounded-loss `[0, 1]` square-root bound comparisons**:
  `Papers.arxiv_2012_09922.icimi_sqrt_bound_le_cimi_sqrt_bound`,
  `Papers.arxiv_2012_09922.cimi_sqrt_bound_le_cmi_sqrt_bound`,
  `Papers.arxiv_2012_09922.cimi_sqrt_bound_le_cmi_table_sqrt_bound`,
  `Papers.arxiv_2012_09922.icimi_sqrt_bound_le_imi_sqrt_bound`.
* **Concrete strict-gap witnesses**:
  `Papers.arxiv_2012_09922.exists_strict_icimi_lt_cimi_witness`,
  `Papers.arxiv_2012_09922.exists_strict_icimi_lt_imi_witness`.

## Source correspondence

* `main.tex` (`arXiv:2012.09922v2`):
  *  (line 348): module scope comparing MI, IMI, CMI, CIMI, and ICIMI.
  *  (line 351): `Papers.arxiv_2012_09922.icimi_condMutualInfo_le_cimi`,
    `Papers.arxiv_2012_09922.toReal_icimi_condMutualInfo_le_cimi`.
  *  (line 370) and common inverse Fenchel conjugate dominance lattice (line 395):
    `Papers.arxiv_2012_09922.imi_mutualInfo_le_mi`,
    `Papers.arxiv_2012_09922.cimi_condMutualInfo_le_cmi`,
    `Papers.arxiv_2012_09922.cmi_condMutualInfo_le_mi`,
    `Papers.arxiv_2012_09922.icimi_invFenchelConj_le_cimi`,
    `Papers.arxiv_2012_09922.cimi_invFenchelConj_le_cmi`,
    `Papers.arxiv_2012_09922.cmi_invFenchelConj_le_mi`,
    `Papers.arxiv_2012_09922.icimi_invFenchelConj_le_imi`,
    `Papers.arxiv_2012_09922.imi_invFenchelConj_le_mi`, and guarded `.toReal` counterparts.
  *  (line 396): `Papers.arxiv_2012_09922.icimi_condMutualInfo_le_imi`,
    `Papers.arxiv_2012_09922.toReal_icimi_condMutualInfo_le_imi`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Papers.arxiv_2012_09922

private def pairSplitEquiv (𝒵 : Type*) [MeasurableSpace 𝒵] :
    ((𝒵 × 𝒵) × Bool) ≃ᵐ (𝒵 × (𝒵 × Bool)) where
  toFun q := (pickPair q.1 q.2, (pickPair q.1 (!q.2), q.2))
  invFun r := (if r.2.2 then (r.2.1, r.1) else (r.1, r.2.1), r.2.2)
  left_inv q := by
    rcases q with ⟨⟨z0, z1⟩, b⟩
    cases b <;> simp [pickPair_def]
  right_inv r := by
    rcases r with ⟨zTr, ⟨zTe, b⟩⟩
    cases b <;> simp [pickPair_def]
  measurable_toFun :=
    measurable_pickPair.prodMk
      ((measurable_pickPair.comp
        (measurable_fst.prodMk ((measurable_of_finite (f := Bool.not)).comp measurable_snd))).prodMk
        measurable_snd)
  measurable_invFun := by
    have hcond : MeasurableSet {r : 𝒵 × (𝒵 × Bool) | r.2.2 = true} :=
      measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const
    refine (Measurable.ite hcond
      ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)

section MutualInfoComparisons

variable {n : ℕ} {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
  (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
  (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg]

private lemma indepFun_supersample_W_train_test_rVec :
    (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
        (p.2, trainSample p.1.1 p.1.2))
      ⟂ᵢ[supersampleLaw ξ alg]
      (fun p ↦ (testSample p.1.1 p.1.2, p.1.2)) := by
  let splitMap : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 →
      ((Fin n → 𝒵) × 𝒲) × ((Fin n → 𝒵) × (Fin n → Bool)) :=
    fun p ↦ ((trainSample p.1.1 p.1.2, p.2), (testSample p.1.1 p.1.2, p.1.2))
  have hmp := measurePreserving_supersampleLaw_split ξ alg
  have hind_split :
      (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ (trainSample p.1.1 p.1.2, p.2))
        ⟂ᵢ[supersampleLaw ξ alg]
        (fun p ↦ (testSample p.1.1 p.1.2, p.1.2)) := by
    refine (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp hmp.measurable).aemeasurable
      (measurable_snd.comp hmp.measurable).aemeasurable).mpr ?_
    change Measure.map splitMap (supersampleLaw ξ alg) =
      ((supersampleLaw ξ alg).map (Prod.fst ∘ splitMap)).prod
        ((supersampleLaw ξ alg).map (Prod.snd ∘ splitMap))
    rw [← Measure.map_map measurable_fst hmp.measurable,
      ← Measure.map_map measurable_snd hmp.measurable, hmp.map_eq,
      ← Measure.fst, ← Measure.snd, Measure.fst_prod, Measure.snd_prod]
  exact hind_split.comp measurable_swap measurable_id

/-- **IMI is bounded above by MI**: for every coordinate `i`, `I(W; Z_i) ≤ I(W; Z_{[n]})`. -/
theorem imi_mutualInfo_le_mi (i : Fin n) :
    mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg) ≤
      mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1) (jointSampleLaw ξ alg) := by
  simpa [Function.comp_def] using
    mutualInfoRV_comp_le (P := jointSampleLaw ξ alg)
      (X := fun p ↦ p.2) (Y := fun p ↦ p.1)
      measurable_snd.aemeasurable measurable_fst.aemeasurable
      measurable_id (measurable_pi_apply i)

/-- Guarded `.toReal` version of `imi_mutualInfo_le_mi` when `I(W; Z_{[n]})` is finite. -/
theorem toReal_imi_mutualInfo_le_mi (i : Fin n)
    (hfin : mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1) (jointSampleLaw ξ alg) ≠ ∞) :
    (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg)).toReal ≤
      (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1) (jointSampleLaw ξ alg)).toReal :=
  ENNReal.toReal_mono hfin (imi_mutualInfo_le_mi ξ alg i)

end MutualInfoComparisons

section ConditionalComparisons

variable {n : ℕ} {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵]
  [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲] [Nonempty 𝒲]
  (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
  (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg]

/-- **ICIMI is bounded above by CIMI**: conditioning on the single supersample pair `Z_i^±`
never yields larger conditional mutual information than conditioning on the full supersample table
`Z_{[n]}^±`. -/
theorem icimi_condMutualInfo_le_cimi (i : Fin n) :
    condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
        (supersampleLaw ξ alg) ≤
      condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg) := by
  have hW : AEMeasurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.2)
      (supersampleLaw ξ alg) := measurable_snd.aemeasurable
  have hRi : AEMeasurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.2 i)
      (supersampleLaw ξ alg) :=
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).aemeasurable
  have hZ : AEMeasurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.1)
      (supersampleLaw ξ alg) :=
    (measurable_fst.comp measurable_fst).aemeasurable
  exact condMutualInfoRV_comp_cond_le_of_indepFun hW hRi hZ
    (indepFun_supersample_rVec_eval_zTable ξ alg i) (measurable_pi_apply i)

/-- **ICIMI is bounded above by IMI**: for every coordinate `i`, the individually conditional
individual mutual information `I(W; R_i | Z_i^±)` is at most the individual mutual information
`I(W; Z_i)`. -/
theorem icimi_condMutualInfo_le_imi (i : Fin n) :
    condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
        (supersampleLaw ξ alg) ≤
      mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg) := by
  let P := supersampleLaw ξ alg
  have hW : AEMeasurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.2) P :=
    measurable_snd.aemeasurable
  have hRi : AEMeasurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.2 i) P :=
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).aemeasurable
  have hZi_pair : AEMeasurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.1 i) P :=
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).aemeasurable
  have h_train_i :
      AEMeasurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
        trainSample p.1.1 p.1.2 i) P :=
    ((measurable_pi_apply i).comp (measurable_trainSample.comp measurable_fst)).aemeasurable
  have h_test_i :
      AEMeasurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
        (testSample p.1.1 p.1.2 i, p.1.2 i)) P :=
    (((measurable_pi_apply i).comp (measurable_testSample.comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))).aemeasurable
  let e := pairSplitEquiv 𝒵
  have h_comp_eq :
      (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ (p.1.1 i, p.1.2 i)) =
        e.symm ∘ (fun p ↦ (trainSample p.1.1 p.1.2 i, (testSample p.1.1 p.1.2 i, p.1.2 i))) := by
    funext p
    have hinv := (e.left_inv (p.1.1 i, p.1.2 i)).symm
    simpa [e, pairSplitEquiv, trainSample_def, testSample_def] using hinv
  have h_map_eq :
      mutualInfoRV (fun p ↦ p.2) (fun p ↦ trainSample p.1.1 p.1.2 i) P =
        mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg) := by
    rw [mutualInfoRV_comm hW h_train_i, mutualInfoRV_def, map_trainSample_i_W_supersampleLaw,
      ← mutualInfoRV_def]
    exact mutualInfoRV_comm (P := jointSampleLaw ξ alg)
      ((measurable_pi_apply i).comp
        (measurable_fst : Measurable (Prod.fst : (Fin n → 𝒵) × 𝒲 → _))).aemeasurable
      measurable_snd.aemeasurable
  calc condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i) P
      ≤ mutualInfoRV (fun p ↦ p.2) (fun p ↦ (p.1.1 i, p.1.2 i)) P :=
        condMutualInfoRV_le_mutualInfoRV_prod_right hW hRi hZi_pair
    _ ≤ mutualInfoRV (fun p ↦ p.2)
          (fun p ↦ (trainSample p.1.1 p.1.2 i, (testSample p.1.1 p.1.2 i, p.1.2 i))) P := by
        rw [h_comp_eq]
        simpa [Function.comp_def] using
          mutualInfoRV_comp_le hW (h_train_i.prodMk h_test_i) measurable_id e.symm.measurable
    _ = mutualInfoRV (fun p ↦ p.2) (fun p ↦ trainSample p.1.1 p.1.2 i) P :=
        mutualInfoRV_prod_right_of_indepFun hW h_test_i h_train_i
          (indepFun_supersample_W_train_eval_test_eval_rVec_eval ξ alg i)
    _ = mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg) := h_map_eq

/-- **CIMI is bounded above by CMI**: for every coordinate `i`,
`I(W; R_i | Z_{[n]}^±) ≤ I(W; R_{[n]} | Z_{[n]}^±)`. -/
theorem cimi_condMutualInfo_le_cmi (i : Fin n) :
    condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg) ≤
      condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg) := by
  have hW : AEMeasurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.2)
      (supersampleLaw ξ alg) := measurable_snd.aemeasurable
  have hR : AEMeasurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.2)
      (supersampleLaw ξ alg) := (measurable_snd.comp measurable_fst).aemeasurable
  have hZ : AEMeasurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.1)
      (supersampleLaw ξ alg) := (measurable_fst.comp measurable_fst).aemeasurable
  simpa [Function.comp_def] using
    condMutualInfoRV_comp_le hW hR hZ measurable_id (measurable_pi_apply i)

/-- **CMI is bounded above by MI**: the conditional mutual information `I(W; R_{[n]} | Z_{[n]}^±)`
is at most the full mutual information `I(W; Z_{[n]})`. -/
theorem cmi_condMutualInfo_le_mi :
    condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg) ≤
      mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1) (jointSampleLaw ξ alg) := by
  let P := supersampleLaw ξ alg
  have hW : AEMeasurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.2) P :=
    measurable_snd.aemeasurable
  have hR : AEMeasurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.2) P :=
    (measurable_snd.comp measurable_fst).aemeasurable
  have hZ : AEMeasurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.1) P :=
    (measurable_fst.comp measurable_fst).aemeasurable
  have h_train :
      AEMeasurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
        trainSample p.1.1 p.1.2) P :=
    (measurable_trainSample.comp measurable_fst).aemeasurable
  have h_test :
      AEMeasurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
        (testSample p.1.1 p.1.2, p.1.2)) P :=
    ((measurable_testSample.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_fst)).aemeasurable
  let e := supersampleSplitEquiv 𝒵 n
  have h_comp_eq :
      (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ (p.1.1, p.1.2)) =
        e.symm ∘ (fun p ↦ (trainSample p.1.1 p.1.2, (testSample p.1.1 p.1.2, p.1.2))) := by
    funext p
    have hinv := (e.left_inv (p.1.1, p.1.2)).symm
    simpa [e, supersampleSplitEquiv_apply] using hinv
  have h_map_eq :
      mutualInfoRV (fun p ↦ p.2) (fun p ↦ trainSample p.1.1 p.1.2) P =
        mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1) (jointSampleLaw ξ alg) := by
    have h_id : jointSampleLaw ξ alg = (jointSampleLaw ξ alg).map fun p ↦ (p.1, p.2) :=
      Measure.map_id.symm
    rw [mutualInfoRV_comm hW h_train, mutualInfoRV_def, map_trainSample_W_supersampleLaw]
    conv_lhs => rw [h_id]
    rw [← mutualInfoRV_def]
    exact mutualInfoRV_comm (P := jointSampleLaw ξ alg)
      (measurable_fst : Measurable (Prod.fst : (Fin n → 𝒵) × 𝒲 → _)).aemeasurable
      measurable_snd.aemeasurable
  calc condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
      ≤ mutualInfoRV (fun p ↦ p.2) (fun p ↦ (p.1.1, p.1.2)) P :=
        condMutualInfoRV_le_mutualInfoRV_prod_right hW hR hZ
    _ ≤ mutualInfoRV (fun p ↦ p.2)
          (fun p ↦ (trainSample p.1.1 p.1.2, (testSample p.1.1 p.1.2, p.1.2))) P := by
        rw [h_comp_eq]
        simpa [Function.comp_def] using
          mutualInfoRV_comp_le hW (h_train.prodMk h_test) measurable_id e.symm.measurable
    _ = mutualInfoRV (fun p ↦ p.2) (fun p ↦ trainSample p.1.1 p.1.2) P :=
        mutualInfoRV_prod_right_of_indepFun hW h_test h_train
          (indepFun_supersample_W_train_test_rVec ξ alg)
    _ = mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1) (jointSampleLaw ξ alg) := h_map_eq

/-- **Coordinate sum of CIMI terms is at most CMI**:
`∑ i, I(W; R_i | Z_{[n]}^±) ≤ I(W; R_{[n]} | Z_{[n]}^±)`. -/
theorem sum_cimi_condMutualInfo_le_cmi :
    ∑ i : Fin n,
        condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg) ≤
      condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg) := by
  let P := supersampleLaw ξ alg
  let Y : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 → (Fin n → 𝒵 × 𝒵) × 𝒲 :=
    fun p ↦ (p.1.1, p.2)
  let R : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 → Fin n → Bool := fun p ↦ p.1.2
  have hW : AEMeasurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.2) P :=
    measurable_snd.aemeasurable
  have hZ : AEMeasurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.1) P :=
    (measurable_fst.comp measurable_fst).aemeasurable
  have hR : AEMeasurable R P := (measurable_snd.comp measurable_fst).aemeasurable
  have hY : AEMeasurable Y P := hZ.prodMk hW
  have hRi : ∀ i : Fin n, AEMeasurable (fun p ↦ p.1.2 i) P := fun i ↦
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).aemeasurable
  have h_cimi_eq : ∀ i : Fin n,
      condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P =
        ∫⁻ y, klDiv (condDistrib (fun p ↦ p.1.2 i) Y P y) uniformBoolMeasure ∂(P.map Y) := by
    intro i
    rw [condMutualInfoRV_eq_mutualInfoRV_prod_of_indepFun hW (hRi i) hZ
        (indepFun_supersample_rVec_eval_zTable ξ alg i),
      mutualInfoRV_comm (hRi i) hY, mutualInfoRV_def, mutualInfo_def,
      Measure.fst_map_prodMk₀ hY (hRi i), Measure.snd_map_prodMk₀ hY (hRi i),
      map_supersample_rVec_eval ξ alg i,
      ← compProd_map_condDistrib hY (hRi i), ← Measure.compProd_const]
    exact TauCeti.klDiv_compProd_right
  have h_cmi_eq :
      condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P =
        ∫⁻ y, klDiv (condDistrib R Y P y) (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure)
          ∂(P.map Y) := by
    rw [condMutualInfoRV_eq_mutualInfoRV_prod_of_indepFun hW hR hZ
        (indepFun_supersample_rVec_zTable ξ alg),
      mutualInfoRV_comm hR hY, mutualInfoRV_def, mutualInfo_def,
      Measure.fst_map_prodMk₀ hY hR, Measure.snd_map_prodMk₀ hY hR,
      map_supersample_rVec ξ alg,
      ← compProd_map_condDistrib hY hR, ← Measure.compProd_const]
    exact TauCeti.klDiv_compProd_right
  have h_term_ae : ∀ i : Fin n, ∀ᵐ y ∂(P.map Y),
      klDiv (condDistrib (fun p ↦ p.1.2 i) Y P y) uniformBoolMeasure =
        klDiv ((condDistrib R Y P y).map (Function.eval i)) uniformBoolMeasure := by
    intro i
    filter_upwards [condDistrib_comp (μ := P) hY hR (measurable_pi_apply i)] with y hy
    rw [show (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.2 i) =
        Function.eval i ∘ R from rfl, hy, Kernel.map_apply _ (measurable_pi_apply i)]
  have h_sum_ae : ∀ᵐ y ∂(P.map Y),
      (∑ i : Fin n, klDiv (condDistrib (fun p ↦ p.1.2 i) Y P y) uniformBoolMeasure) ≤
        klDiv (condDistrib R Y P y) (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure) := by
    filter_upwards [ae_all_iff.mpr h_term_ae] with y hy
    calc ∑ i : Fin n, klDiv (condDistrib (fun p ↦ p.1.2 i) Y P y) uniformBoolMeasure
        = ∑ i : Fin n, klDiv ((condDistrib R Y P y).map (Function.eval i)) uniformBoolMeasure :=
          Finset.sum_congr rfl fun i _ ↦ hy i
      _ ≤ klDiv (condDistrib R Y P y) (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure) :=
          sum_klDiv_eval_le_klDiv_pi (α := fun _ : Fin n ↦ Bool) (condDistrib R Y P y)
            (fun _ : Fin n ↦ uniformBoolMeasure)
  calc ∑ i : Fin n, condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P
      = ∑ i : Fin n,
          ∫⁻ y, klDiv (condDistrib (fun p ↦ p.1.2 i) Y P y) uniformBoolMeasure ∂(P.map Y) :=
        Finset.sum_congr rfl fun i _ ↦ h_cimi_eq i
    _ = ∫⁻ y, (∑ i : Fin n, klDiv (condDistrib (fun p ↦ p.1.2 i) Y P y) uniformBoolMeasure)
          ∂(P.map Y) := by
        refine (lintegral_finsetSum _ fun i _ ↦ ?_).symm
        exact Kernel.measurable_klDiv (condDistrib (fun p ↦ p.1.2 i) Y P)
          (Kernel.const _ uniformBoolMeasure)
    _ ≤ ∫⁻ y, klDiv (condDistrib R Y P y) (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure)
          ∂(P.map Y) := lintegral_mono_ae h_sum_ae
    _ = condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P := h_cmi_eq.symm

end ConditionalComparisons

section FinitenessAndToReal

variable {n : ℕ} {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵]
  [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲] [Nonempty 𝒲]
  (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
  (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg]

/-- Every ICIMI term is bounded above by `ENNReal.ofReal (Real.log 2)`. -/
theorem icimi_condMutualInfo_le_log_two (i : Fin n) :
    condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
        (supersampleLaw ξ alg) ≤ ENNReal.ofReal (Real.log 2) := by
  simpa [Fintype.card_bool] using
    condMutualInfoRV_le_log_card (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
      (supersampleLaw ξ alg)

/-- Every ICIMI term is finite (`≠ ∞`). -/
theorem icimi_condMutualInfo_ne_top (i : Fin n) :
    condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
        (supersampleLaw ξ alg) ≠ ∞ :=
  condMutualInfoRV_ne_top_of_finite_right (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
    (supersampleLaw ξ alg)

/-- Every CIMI term is bounded above by `ENNReal.ofReal (Real.log 2)`. -/
theorem cimi_condMutualInfo_le_log_two (i : Fin n) :
    condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg) ≤ ENNReal.ofReal (Real.log 2) := by
  simpa [Fintype.card_bool] using
    condMutualInfoRV_le_log_card (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
      (supersampleLaw ξ alg)

/-- Every CIMI term is finite (`≠ ∞`). -/
theorem cimi_condMutualInfo_ne_top (i : Fin n) :
    condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg) ≠ ∞ :=
  condMutualInfoRV_ne_top_of_finite_right (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
    (supersampleLaw ξ alg)

/-- The CMI term is bounded above by `ENNReal.ofReal (Real.log (2 ^ n))`. -/
theorem cmi_condMutualInfo_le_log_card :
    condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg) ≤ ENNReal.ofReal (Real.log (2 ^ n : ℕ)) := by
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    condMutualInfoRV_le_log_card (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
      (supersampleLaw ξ alg)

/-- The CMI term is finite (`≠ ∞`). -/
theorem cmi_condMutualInfo_ne_top :
    condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg) ≠ ∞ :=
  condMutualInfoRV_ne_top_of_finite_right (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
    (supersampleLaw ξ alg)

/-- Real-valued comparison `I(W; R_i | Z_i^±) ≤ I(W; R_i | Z_{[n]}^±)` (unconditional since both
terms are at most `log 2 < ∞`). -/
theorem toReal_icimi_condMutualInfo_le_cimi (i : Fin n) :
    (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
        (supersampleLaw ξ alg)).toReal ≤
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg)).toReal :=
  ENNReal.toReal_mono (cimi_condMutualInfo_ne_top ξ alg i) (icimi_condMutualInfo_le_cimi ξ alg i)

/-- Guarded real-valued comparison `I(W; R_i | Z_i^±) ≤ I(W; Z_i)` when `I(W; Z_i) ≠ ∞`. -/
theorem toReal_icimi_condMutualInfo_le_imi (i : Fin n)
    (hfin : mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg) ≠ ∞) :
    (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
        (supersampleLaw ξ alg)).toReal ≤
      (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg)).toReal :=
  ENNReal.toReal_mono hfin (icimi_condMutualInfo_le_imi ξ alg i)

/-- Real-valued comparison `I(W; R_i | Z_{[n]}^±) ≤ I(W; R_{[n]} | Z_{[n]}^±)`. -/
theorem toReal_cimi_condMutualInfo_le_cmi (i : Fin n) :
    (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg)).toReal ≤
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg)).toReal :=
  ENNReal.toReal_mono (cmi_condMutualInfo_ne_top ξ alg) (cimi_condMutualInfo_le_cmi ξ alg i)

/-- Guarded real-valued comparison `I(W; R_{[n]} | Z_{[n]}^±) ≤ I(W; Z_{[n]})` when
`I(W; Z_{[n]}) ≠ ∞`. -/
theorem toReal_cmi_condMutualInfo_le_mi
    (hfin : mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1) (jointSampleLaw ξ alg) ≠ ∞) :
    (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg)).toReal ≤
      (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1) (jointSampleLaw ξ alg)).toReal :=
  ENNReal.toReal_mono hfin (cmi_condMutualInfo_le_mi ξ alg)

/-- Real-valued coordinate-sum comparison `∑ i, I(W; R_i | Z_{[n]}^±) ≤ I(W; R_{[n]} | Z_{[n]}^±)`.
-/
theorem sum_toReal_cimi_condMutualInfo_le_cmi :
    ∑ i : Fin n,
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg)).toReal ≤
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg)).toReal := by
  rw [← ENNReal.toReal_sum fun i _ ↦ cimi_condMutualInfo_ne_top ξ alg i]
  exact ENNReal.toReal_mono (cmi_condMutualInfo_ne_top ξ alg)
    (sum_cimi_condMutualInfo_le_cmi ξ alg)

end FinitenessAndToReal

section InvFenchelConjLattice

private lemma ennreal_avg_le_of_forall_le {n : ℕ} [NeZero n] {f : Fin n → ℝ≥0∞} {c : ℝ≥0∞}
    (hf : ∀ i : Fin n, f i ≤ c) :
    (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, f i ≤ c := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  calc (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, f i
      ≤ (n : ℝ≥0∞)⁻¹ * ∑ _i : Fin n, c := by
        gcongr with i
        exact hf i
    _ = ((n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)) * c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ = c := by rw [ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n), one_mul]

private lemma real_avg_le_of_forall_le {n : ℕ} [NeZero n] {f : Fin n → ℝ} {c : ℝ}
    (hf : ∀ i : Fin n, f i ≤ c) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, f i ≤ c := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, f i
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, c := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hf i) (by positivity)
    _ = ((n : ℝ)⁻¹ * (n : ℝ)) * c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ = c := by rw [inv_mul_cancel₀ hn0, one_mul]

section ArbitraryW

variable {n : ℕ} [NeZero n] {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
  (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
  (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (ψ : ℝ → ℝ≥0∞)

/-- Common inverse Fenchel conjugate comparison `IMI ≤ MI` in `ℝ≥0∞`. -/
theorem imi_invFenchelConj_le_mi :
    (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, invFenchelConj ψ
        (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg)) ≤
      invFenchelConj ψ
        (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1) (jointSampleLaw ξ alg)) :=
  ennreal_avg_le_of_forall_le fun i ↦
    invFenchelConj_monotone ψ (imi_mutualInfo_le_mi ξ alg i)

/-- Guarded real-valued common inverse Fenchel conjugate comparison `IMI ≤ MI`. -/
theorem toReal_imi_invFenchelConj_le_mi
    (hfin : invFenchelConj ψ
      (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1) (jointSampleLaw ξ alg)) ≠ ∞) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (invFenchelConj ψ
        (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg))).toReal ≤
      (invFenchelConj ψ
        (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1) (jointSampleLaw ξ alg))).toReal :=
  real_avg_le_of_forall_le fun i ↦
    ENNReal.toReal_mono hfin (invFenchelConj_monotone ψ (imi_mutualInfo_le_mi ξ alg i))

end ArbitraryW

section StandardBorelW

variable {n : ℕ} {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵]
  [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲] [Nonempty 𝒲]
  (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
  (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (ψ : ℝ → ℝ≥0∞)

/-- Common inverse Fenchel conjugate comparison `ICIMI ≤ CIMI` in `ℝ≥0∞`. -/
theorem icimi_invFenchelConj_le_cimi :
    (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, invFenchelConj ψ
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
          (supersampleLaw ξ alg)) ≤
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, invFenchelConj ψ
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg)) := by
  gcongr with i
  exact invFenchelConj_monotone ψ (icimi_condMutualInfo_le_cimi ξ alg i)

/-- Common inverse Fenchel conjugate comparison `CMI ≤ MI` in `ℝ≥0∞`. -/
theorem cmi_invFenchelConj_le_mi :
    invFenchelConj ψ
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg)) ≤
      invFenchelConj ψ
        (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1) (jointSampleLaw ξ alg)) :=
  invFenchelConj_monotone ψ (cmi_condMutualInfo_le_mi ξ alg)

/-- Common inverse Fenchel conjugate comparison `ICIMI ≤ IMI` in `ℝ≥0∞`. -/
theorem icimi_invFenchelConj_le_imi :
    (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, invFenchelConj ψ
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
          (supersampleLaw ξ alg)) ≤
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, invFenchelConj ψ
        (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg)) := by
  gcongr with i
  exact invFenchelConj_monotone ψ (icimi_condMutualInfo_le_imi ξ alg i)

/-- Guarded real-valued common inverse Fenchel conjugate comparison `ICIMI ≤ CIMI`. -/
theorem toReal_icimi_invFenchelConj_le_cimi
    (hfin : ∀ i : Fin n, invFenchelConj ψ
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg)) ≠ ∞) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (invFenchelConj ψ
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
          (supersampleLaw ξ alg))).toReal ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (invFenchelConj ψ
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg))).toReal := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  exact ENNReal.toReal_mono (hfin i)
    (invFenchelConj_monotone ψ (icimi_condMutualInfo_le_cimi ξ alg i))

/-- Guarded real-valued common inverse Fenchel conjugate comparison `CMI ≤ MI`. -/
theorem toReal_cmi_invFenchelConj_le_mi
    (hfin : invFenchelConj ψ
      (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1) (jointSampleLaw ξ alg)) ≠ ∞) :
    (invFenchelConj ψ
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg))).toReal ≤
      (invFenchelConj ψ
        (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1) (jointSampleLaw ξ alg))).toReal :=
  ENNReal.toReal_mono hfin (cmi_invFenchelConj_le_mi ξ alg ψ)

/-- Guarded real-valued common inverse Fenchel conjugate comparison `ICIMI ≤ IMI`. -/
theorem toReal_icimi_invFenchelConj_le_imi
    (hfin : ∀ i : Fin n, invFenchelConj ψ
      (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg)) ≠ ∞) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (invFenchelConj ψ
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
          (supersampleLaw ξ alg))).toReal ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (invFenchelConj ψ
        (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg))).toReal := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  exact ENNReal.toReal_mono (hfin i)
    (invFenchelConj_monotone ψ (icimi_condMutualInfo_le_imi ξ alg i))

variable [NeZero n]

/-- Common inverse Fenchel conjugate comparison `CIMI ≤ CMI` in `ℝ≥0∞`. -/
theorem cimi_invFenchelConj_le_cmi :
    (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, invFenchelConj ψ
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg)) ≤
      invFenchelConj ψ
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg)) :=
  ennreal_avg_le_of_forall_le fun i ↦
    invFenchelConj_monotone ψ (cimi_condMutualInfo_le_cmi ξ alg i)

/-- Guarded real-valued common inverse Fenchel conjugate comparison `CIMI ≤ CMI`. -/
theorem toReal_cimi_invFenchelConj_le_cmi
    (hfin : invFenchelConj ψ
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg)) ≠ ∞) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (invFenchelConj ψ
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg))).toReal ≤
      (invFenchelConj ψ
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg))).toReal :=
  real_avg_le_of_forall_le fun i ↦
    ENNReal.toReal_mono hfin (invFenchelConj_monotone ψ (cimi_condMutualInfo_le_cmi ξ alg i))

end StandardBorelW

end InvFenchelConjLattice

section BoundedLossSqrtBounds

variable {n : ℕ} {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵]
  [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲] [Nonempty 𝒲]
  (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
  (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg]

/-- For `[0, 1]`-bounded loss, the ICIMI square-root bound is at most the CIMI square-root bound:
`n⁻¹ * ∑ i, √(2 * I(W; R_i | Z_i^±)) ≤ n⁻¹ * ∑ i, √(2 * I(W; R_i | Z_{[n]}^±))`. -/
theorem icimi_sqrt_bound_le_cimi_sqrt_bound :
    (n : ℝ)⁻¹ * ∑ i : Fin n, Real.sqrt (2 *
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
          (supersampleLaw ξ alg)).toReal) ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, Real.sqrt (2 *
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg)).toReal) := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (toReal_icimi_condMutualInfo_le_cimi ξ alg i) zero_le_two)

/-- For `[0, 1]`-bounded loss, under `∀ i, I(W; Z_i) ≠ ∞`, the ICIMI square-root bound satisfies
`n⁻¹ * ∑ i, √(2 * I(W; R_i | Z_i^±)) ≤ 2 * (n⁻¹ * ∑ i, √(2⁻¹ * I(W; Z_i)))` (the factor `2`
accounts for the `√(2 I)` vs `√(I / 2)` constants in `[0, 1]`). -/
theorem icimi_sqrt_bound_le_imi_sqrt_bound
    (hfin : ∀ i : Fin n,
      mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg) ≠ ∞) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, Real.sqrt (2 *
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
          (supersampleLaw ξ alg)).toReal) ≤
      2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, Real.sqrt (2⁻¹ *
        (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg)).toReal)) := by
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h2 : 2 * Real.sqrt (2⁻¹ *
      (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg)).toReal) =
      Real.sqrt (2 *
        (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg)).toReal) := by
    rw [show (2 : ℝ) * Real.sqrt (2⁻¹ *
        (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg)).toReal) =
        Real.sqrt (2 ^ 2) * Real.sqrt (2⁻¹ *
          (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg)).toReal) by
          rw [Real.sqrt_sq zero_le_two],
      ← Real.sqrt_mul (sq_nonneg 2)]
    congr 1
    ring
  rw [h2]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (toReal_icimi_condMutualInfo_le_imi ξ alg i (hfin i)) zero_le_two)

variable [NeZero n]

/-- Stronger square-root comparison `CIMI ≤ CMI` with the `1 / n` factor:
`n⁻¹ * ∑ i, √(2 * I(W; R_i | Z_{[n]}^±)) ≤ √((2 / n) * I(W; R_{[n]} | Z_{[n]}^±))`. -/
theorem cimi_sqrt_bound_le_cmi_sqrt_bound :
    (n : ℝ)⁻¹ * ∑ i : Fin n, Real.sqrt (2 *
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg)).toReal) ≤
      Real.sqrt ((2 / (n : ℝ)) *
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg)).toReal) := by
  let a : Fin n → ℝ := fun i ↦
    Real.sqrt (2 * (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
      (supersampleLaw ξ alg)).toReal)
  have ha_sq : ∀ i : Fin n, a i ^ 2 = 2 *
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg)).toReal := fun i ↦
    Real.sq_sqrt (mul_nonneg zero_le_two ENNReal.toReal_nonneg)
  have hsq : (∑ i : Fin n, a i) ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n, 2 *
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg)).toReal := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    simp_rw [ha_sq] at hcs
    exact hcs
  have hsum : ∑ i : Fin n, 2 *
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg)).toReal ≤
      2 * (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg)).toReal := by
    rw [← Finset.mul_sum]
    gcongr
    exact sum_toReal_cimi_condMutualInfo_le_cmi ξ alg
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hdiv : ((n : ℝ)⁻¹ * ∑ i : Fin n, a i) ^ 2 ≤
      (2 / (n : ℝ)) * (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg)).toReal := by
    calc ((n : ℝ)⁻¹ * ∑ i : Fin n, a i) ^ 2
        = ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, a i) ^ 2 := by ring
      _ ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * (2 *
            (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
              (supersampleLaw ξ alg)).toReal)) := by
          gcongr
          exact hsq.trans (mul_le_mul_of_nonneg_left hsum hn_pos.le)
      _ = (2 / (n : ℝ)) * (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg)).toReal := by
          field_simp [hn_pos.ne']
  exact Real.le_sqrt_of_sq_le hdiv

/-- For `[0, 1]`-bounded loss, the CIMI square-root bound is at most the table CMI square-root
bound: `n⁻¹ * ∑ i, √(2 * I(W; R_i | Z_{[n]}^±)) ≤ √(2 * I(W; R_{[n]} | Z_{[n]}^±))`. -/
theorem cimi_sqrt_bound_le_cmi_table_sqrt_bound :
    (n : ℝ)⁻¹ * ∑ i : Fin n, Real.sqrt (2 *
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg)).toReal) ≤
      Real.sqrt (2 *
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg)).toReal) :=
  real_avg_le_of_forall_le fun i ↦
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (toReal_cimi_condMutualInfo_le_cmi ξ alg i)
      zero_le_two)

end BoundedLossSqrtBounds

section StrictGapWitnesses

private lemma ennreal_inv_four_mul_two : (4 : ℝ≥0∞)⁻¹ * 2 = (2 : ℝ≥0∞)⁻¹ := by
  have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  rw [h4, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

private lemma ennreal_two_mul_inv_four : (2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  rw [mul_comm]
  exact ennreal_inv_four_mul_two

private lemma ennreal_eight_mul_inv_sixty_four : (8 : ℝ≥0∞) * (64 : ℝ≥0∞)⁻¹ = (8 : ℝ≥0∞)⁻¹ := by
  have h64 : (64 : ℝ≥0∞) = 8 * 8 := by norm_num
  rw [h64, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

private lemma uniformBoolPair_singleton (q : Bool × Bool) :
    (uniformBoolMeasure.prod uniformBoolMeasure) {q} = (4 : ℝ≥0∞)⁻¹ := by
  rcases q with ⟨a, b⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

private lemma pi_uniformBoolMeasure_finTwo_singleton (z : Fin 2 → Bool) :
    (Measure.pi fun _ : Fin 2 ↦ uniformBoolMeasure) {z} = (4 : ℝ≥0∞)⁻¹ := by
  rw [← Set.univ_pi_singleton, Measure.pi_pi]
  simp only [Fin.prod_univ_two, uniformBoolMeasure_singleton]
  rw [← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

private lemma pi_uniformBoolPair_finTwo_singleton (z : Fin 2 → Bool × Bool) :
    (Measure.pi fun _ : Fin 2 ↦ uniformBoolMeasure.prod uniformBoolMeasure) {z} =
      (16 : ℝ≥0∞)⁻¹ := by
  rw [← Set.univ_pi_singleton, Measure.pi_pi]
  simp only [Fin.prod_univ_two, uniformBoolPair_singleton]
  rw [← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

private lemma supersampleBaseLaw_bool_finTwo_singleton
    (z : Fin 2 → Bool × Bool) (r : Fin 2 → Bool) :
    supersampleBaseLaw uniformBoolMeasure 2 {(z, r)} = (64 : ℝ≥0∞)⁻¹ := by
  rw [supersampleBaseLaw_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
    pi_uniformBoolPair_finTwo_singleton, pi_uniformBoolMeasure_finTwo_singleton,
    ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

private lemma compProd_singleton_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ] (a : α) (b : β) :
    (μ ⊗ₘ κ) {(a, b)} = μ {a} * κ a {b} := by
  rw [← Set.singleton_prod_singleton,
    Measure.compProd_apply ((measurableSet_singleton a).prod (measurableSet_singleton b))]
  have hind : (fun x : α ↦ κ x (Prod.mk x ⁻¹' ({a} ×ˢ {b}))) =
      Set.indicator {a} (fun _ ↦ κ a {b}) := by
    ext x
    rw [Set.singleton_prod_singleton]
    by_cases hx : x = a
    · subst hx
      have hpre : Prod.mk x ⁻¹' {(x, b)} = {b} := by ext y; simp
      rw [hpre, Set.indicator_of_mem rfl]
    · have hpre : Prod.mk x ⁻¹' {(a, b)} = ∅ := by ext y; simp [hx]
      rw [hpre, measure_empty, Set.indicator_of_notMem (by simp [hx])]
  rw [hind, lintegral_indicator_const (measurableSet_singleton a), mul_comm]

private lemma map_jointSampleLaw_xor_eval (i : Fin 2) :
    let alg : Kernel (Fin 2 → Bool) Bool :=
      Kernel.deterministic (fun z : Fin 2 → Bool ↦ xor (z 0) (z 1)) Measurable.of_discrete
    (jointSampleLaw uniformBoolMeasure alg).map (fun p ↦ (p.2, p.1 i)) =
      uniformBoolMeasure.prod uniformBoolMeasure := by
  intro alg
  refine Measure.ext_of_singleton fun ⟨w, zi⟩ ↦ ?_
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _), jointSampleLaw_def,
    Measure.compProd_apply ((measurableSet_singleton _).preimage (by fun_prop)),
    lintegral_fintype, uniformBoolPair_singleton]
  have hsum : ∀ z : Fin 2 → Bool,
      alg z (Prod.mk z ⁻¹' ((fun p : (Fin 2 → Bool) × Bool ↦ (p.2, p.1 i)) ⁻¹' {(w, zi)})) *
        (Measure.pi fun _ : Fin 2 ↦ uniformBoolMeasure) {z} =
      (if xor (z 0) (z 1) = w ∧ z i = zi then (4 : ℝ≥0∞)⁻¹ else 0) := by
    intro z
    rw [pi_uniformBoolMeasure_finTwo_singleton]
    change (Measure.dirac (xor (z 0) (z 1)))
        (Prod.mk z ⁻¹' ((fun p : (Fin 2 → Bool) × Bool ↦ (p.2, p.1 i)) ⁻¹' {(w, zi)})) *
        (4 : ℝ≥0∞)⁻¹ = _
    rw [Measure.dirac_apply' _ .of_discrete]
    by_cases h : xor (z 0) (z 1) = w ∧ z i = zi <;> simp [h]
  simp_rw [hsum]
  rw [Fintype.sum_equiv (MeasurableEquiv.finTwoArrow.toEquiv) _
      (fun q : Bool × Bool ↦
        let z := MeasurableEquiv.finTwoArrow.symm q
        if xor (z 0) (z 1) = w ∧ z i = zi then (4 : ℝ≥0∞)⁻¹ else 0)
      (fun z ↦ by fin_cases i <;> simp)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  fin_cases i <;> cases w <;> cases zi <;> simp

/-- **Concrete strict-gap witness (`ICIMI < CIMI`)**: for sample size `n = 2` on `Bool` with
uniform data distribution and deterministic parity learner `W = xor Z₀ Z₁`, every ICIMI term is
`0`, while the CIMI term `I(W; R₀ | Z_{[2]}^±)` is strictly positive (hence both coordinatewise
and averaged `ICIMI < CIMI` hold strictly). -/
theorem exists_strict_icimi_lt_cimi_witness :
    ∃ (ξ : Measure Bool) (_ : IsProbabilityMeasure ξ)
      (alg : Kernel (Fin 2 → Bool) Bool) (_ : IsMarkovKernel alg),
      condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 0) (fun p ↦ p.1.1 0)
          (supersampleLaw ξ alg) = 0 ∧
        0 < condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 0) (fun p ↦ p.1.1)
          (supersampleLaw ξ alg) ∧
        (2 : ℝ≥0∞)⁻¹ * ∑ i : Fin 2,
            condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
              (supersampleLaw ξ alg) <
          (2 : ℝ≥0∞)⁻¹ * ∑ i : Fin 2,
            condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
              (supersampleLaw ξ alg) := by
  let ξ := uniformBoolMeasure
  let alg : Kernel (Fin 2 → Bool) Bool :=
    Kernel.deterministic (fun z : Fin 2 → Bool ↦ xor (z 0) (z 1)) Measurable.of_discrete
  let P := supersampleLaw ξ alg
  have h_icimi_zero : ∀ i : Fin 2,
      condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i) P = 0 := by
    intro i
    have h_imi_zero : mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg) = 0 := by
      rw [mutualInfoRV_def, map_jointSampleLaw_xor_eval i]
      exact mutualInfo_prod uniformBoolMeasure uniformBoolMeasure
    exact le_antisymm ((icimi_condMutualInfo_le_imi ξ alg i).trans_eq h_imi_zero) bot_le
  have h_cimi_pos :
      0 < condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 0) (fun p ↦ p.1.1) P := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    let X : ((Fin 2 → Bool × Bool) × (Fin 2 → Bool)) × Bool → Bool := fun p ↦ p.2
    let Y : ((Fin 2 → Bool × Bool) × (Fin 2 → Bool)) × Bool → Bool := fun p ↦ p.1.2 0
    let U : ((Fin 2 → Bool × Bool) × (Fin 2 → Bool)) × Bool → (Fin 2 → Bool × Bool) :=
      fun p ↦ p.1.1
    have hmap_eq := (condMutualInfoRV_eq_zero_iff_map_eq (X := X) (Y := Y) (U := U) (P := P)
      measurable_snd.aemeasurable
      ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_fst)).aemeasurable
      (measurable_fst.comp measurable_fst).aemeasurable).mp h0
    let z₀ : Fin 2 → Bool × Bool := fun k ↦ if k = 0 then (false, true) else (false, false)
    have happ := congrArg (fun ν : Measure ((Fin 2 → Bool × Bool) × Bool × Bool) ↦
      ν {(z₀, (true, false))}) hmap_eq
    have hlhs : P.map (fun p ↦ (U p, (X p, Y p))) {(z₀, (true, false))} = 0 := by
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
      dsimp only [P]
      rw [supersampleLaw_def,
        Measure.compProd_apply ((measurableSet_singleton _).preimage (by fun_prop))]
      refine lintegral_eq_zero_iff' (by fun_prop) |>.mpr (ae_of_all _ fun ⟨z, r⟩ ↦ ?_)
      by_cases hzr : z = z₀ ∧ r 0 = false
      · have htr0 : trainSample z r 0 = false := by
          simp [trainSample_def, hzr.1, hzr.2, z₀, pickPair_def]
        have htr1 : trainSample z r 1 = false := by
          cases r 1 <;> simp [trainSample_def, hzr.1, z₀, pickPair_def]
        have hker : (alg.comap (fun zr : (Fin 2 → Bool × Bool) × (Fin 2 → Bool) ↦
            trainSample zr.1 zr.2) measurable_trainSample) (z, r)
            (Prod.mk (z, r) ⁻¹' ((fun p ↦ (U p, (X p, Y p))) ⁻¹' {(z₀, (true, false))})) = 0 := by
          rw [Kernel.comap_apply]
          change (Measure.dirac (xor (trainSample z r 0) (trainSample z r 1))) _ = 0
          rw [htr0, htr1, Bool.xor_false, Measure.dirac_apply' _ .of_discrete,
            Set.indicator_of_notMem (by simp [X])]
        exact hker
      · dsimp only
        have hempty : Prod.mk (z, r) ⁻¹'
            ((fun p ↦ (U p, (X p, Y p))) ⁻¹' {(z₀, (true, false))}) = ∅ := by
          ext w
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, U, X, Y,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hz, _, hr⟩
          exact hzr ⟨hz, hr⟩
        rw [hempty, measure_empty]
        rfl
    have hU_ne : (P.map U) {z₀} ≠ 0 := by
      dsimp only [U]
      rw [map_supersample_zTable, pi_uniformBoolPair_finTwo_singleton]
      simp
    have hX_ne : condDistrib X U P z₀ {true} ≠ 0 := by
      intro hX0
      have hcomp := congrArg (fun ν : Measure ((Fin 2 → Bool × Bool) × Bool) ↦ ν {(z₀, true)})
        (compProd_map_condDistrib (μ := P) (X := U) (Y := X)
          (measurable_fst.comp measurable_fst).aemeasurable measurable_snd.aemeasurable)
      rw [compProd_singleton_apply, hX0, mul_zero] at hcomp
      have hpos : (64 : ℝ≥0∞)⁻¹ ≤ P.map (fun p ↦ (U p, X p)) {(z₀, true)} := by
        let r₁ : Fin 2 → Bool := fun _ ↦ true
        rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
        dsimp only [P]
        rw [supersampleLaw_def,
          Measure.compProd_apply ((measurableSet_singleton _).preimage (by fun_prop))]
        calc (64 : ℝ≥0∞)⁻¹ = supersampleBaseLaw ξ 2 {(z₀, r₁)} :=
              (supersampleBaseLaw_bool_finTwo_singleton z₀ r₁).symm
          _ = ∫⁻ zr : (Fin 2 → Bool × Bool) × (Fin 2 → Bool),
                ({(z₀, r₁)} : Set _).indicator (fun _ ↦ 1) zr ∂supersampleBaseLaw ξ 2 := by
              rw [lintegral_indicator_const (measurableSet_singleton _), one_mul]
          _ ≤ ∫⁻ zr, (alg.comap (fun p ↦ trainSample p.1 p.2) measurable_trainSample) zr
                (Prod.mk zr ⁻¹' ((fun p ↦ (U p, X p)) ⁻¹' {(z₀, true)}))
                ∂supersampleBaseLaw ξ 2 := by
              refine lintegral_mono fun ⟨z, r⟩ ↦ ?_
              by_cases h : (z, r) = (z₀, r₁)
              · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
                have htr0 : trainSample z₀ r₁ 0 = true := by
                  simp [trainSample_def, z₀, r₁, pickPair_def]
                have htr1 : trainSample z₀ r₁ 1 = false := by
                  simp [trainSample_def, z₀, r₁, pickPair_def]
                rw [Set.indicator_of_mem rfl, Kernel.comap_apply]
                change 1 ≤ (Measure.dirac (xor (trainSample z₀ r₁ 0) (trainSample z₀ r₁ 1))) _
                rw [htr0, htr1, Bool.xor_false, Measure.dirac_apply_of_mem (by simp [U, X])]
              · rw [Set.indicator_of_notMem h]
                exact bot_le
      rw [← hcomp] at hpos
      exact absurd (le_antisymm hpos bot_le) (by simp)
    have hY_ne : condDistrib Y U P z₀ {false} ≠ 0 := by
      intro hY0
      have hcomp := congrArg (fun ν : Measure ((Fin 2 → Bool × Bool) × Bool) ↦ ν {(z₀, false)})
        (compProd_map_condDistrib (μ := P) (X := U) (Y := Y)
          (measurable_fst.comp measurable_fst).aemeasurable
          ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_fst)).aemeasurable)
      rw [compProd_singleton_apply, hY0, mul_zero] at hcomp
      have hpos : (64 : ℝ≥0∞)⁻¹ ≤ P.map (fun p ↦ (U p, Y p)) {(z₀, false)} := by
        let r₀ : Fin 2 → Bool := fun _ ↦ false
        rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
        dsimp only [P]
        rw [supersampleLaw_def,
          Measure.compProd_apply ((measurableSet_singleton _).preimage (by fun_prop))]
        calc (64 : ℝ≥0∞)⁻¹ = supersampleBaseLaw ξ 2 {(z₀, r₀)} :=
              (supersampleBaseLaw_bool_finTwo_singleton z₀ r₀).symm
          _ = ∫⁻ zr : (Fin 2 → Bool × Bool) × (Fin 2 → Bool),
                ({(z₀, r₀)} : Set _).indicator (fun _ ↦ 1) zr ∂supersampleBaseLaw ξ 2 := by
              rw [lintegral_indicator_const (measurableSet_singleton _), one_mul]
          _ ≤ ∫⁻ zr, (alg.comap (fun p ↦ trainSample p.1 p.2) measurable_trainSample) zr
                (Prod.mk zr ⁻¹' ((fun p ↦ (U p, Y p)) ⁻¹' {(z₀, false)}))
                ∂supersampleBaseLaw ξ 2 := by
              refine lintegral_mono fun ⟨z, r⟩ ↦ ?_
              by_cases h : (z, r) = (z₀, r₀)
              · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
                rw [Set.indicator_of_mem rfl, Kernel.comap_apply]
                change 1 ≤ (Measure.dirac (xor (trainSample z₀ r₀ 0) (trainSample z₀ r₀ 1))) _
                rw [Measure.dirac_apply_of_mem (by simp [U, Y, r₀])]
              · rw [Set.indicator_of_notMem h]
                exact bot_le
      rw [← hcomp] at hpos
      exact absurd (le_antisymm hpos bot_le) (by simp)
    have hrhs_ne : ((P.map U) ⊗ₘ (condDistrib X U P ×ₖ condDistrib Y U P))
        {(z₀, (true, false))} ≠ 0 := by
      rw [compProd_singleton_apply, Kernel.prod_apply, ← Set.singleton_prod_singleton,
        Measure.prod_prod]
      exact mul_ne_zero hU_ne (mul_ne_zero hX_ne hY_ne)
    exact hrhs_ne (hlhs.symm.trans happ).symm
  refine ⟨ξ, inferInstance, alg, inferInstance, h_icimi_zero 0, h_cimi_pos, ?_⟩
  rw [Fin.sum_univ_two, h_icimi_zero 0, h_icimi_zero 1, add_zero, mul_zero]
  exact ENNReal.mul_pos (by simp) (ne_of_gt (add_pos_of_pos_of_nonneg h_cimi_pos bot_le))

private lemma map_jointSampleLaw_proj0 :
    let alg : Kernel (Fin 2 → Bool) Bool :=
      Kernel.deterministic (fun z : Fin 2 → Bool ↦ z 0) Measurable.of_discrete
    (jointSampleLaw uniformBoolMeasure alg).map (fun p ↦ (p.2, p.1 0)) =
      diagonalBoolMeasure := by
  intro alg
  refine Measure.ext_of_singleton fun ⟨w, z0⟩ ↦ ?_
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _), jointSampleLaw_def,
    Measure.compProd_apply ((measurableSet_singleton _).preimage (by fun_prop)),
    lintegral_fintype, diagonalBoolMeasure_singleton]
  have hsum : ∀ z : Fin 2 → Bool,
      alg z (Prod.mk z ⁻¹' ((fun p : (Fin 2 → Bool) × Bool ↦ (p.2, p.1 0)) ⁻¹' {(w, z0)})) *
        (Measure.pi fun _ : Fin 2 ↦ uniformBoolMeasure) {z} =
      (if z 0 = w ∧ z 0 = z0 then (4 : ℝ≥0∞)⁻¹ else 0) := by
    intro z
    rw [pi_uniformBoolMeasure_finTwo_singleton]
    change (Measure.dirac (z 0))
        (Prod.mk z ⁻¹' ((fun p : (Fin 2 → Bool) × Bool ↦ (p.2, p.1 0)) ⁻¹' {(w, z0)})) *
        (4 : ℝ≥0∞)⁻¹ = _
    rw [Measure.dirac_apply' _ .of_discrete]
    by_cases h : z 0 = w ∧ z 0 = z0
    · have hwz : w = z0 := h.1.symm.trans h.2
      simp [h, hwz]
    · simp [h]
  simp_rw [hsum]
  rw [Fintype.sum_equiv (MeasurableEquiv.finTwoArrow.toEquiv) _
      (fun q : Bool × Bool ↦
        let z := MeasurableEquiv.finTwoArrow.symm q
        if z 0 = w ∧ z 0 = z0 then (4 : ℝ≥0∞)⁻¹ else 0)
      (fun z ↦ by simp)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases w <;> cases z0 <;> simp [← two_mul, ennreal_two_mul_inv_four]

/-- **Concrete strict-gap witness (`ICIMI < IMI`)**: for sample size `n = 2` on `Bool` with
uniform data distribution and deterministic coordinate selector `W = Z₀`, we have
`I(W; R₀ | Z₀^±) ≤ (1/2) log 2 < log 2 = I(W; Z₀)` (hence both coordinatewise and averaged
`ICIMI < IMI` hold strictly). -/
theorem exists_strict_icimi_lt_imi_witness :
    ∃ (ξ : Measure Bool) (_ : IsProbabilityMeasure ξ)
      (alg : Kernel (Fin 2 → Bool) Bool) (_ : IsMarkovKernel alg),
      condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 0) (fun p ↦ p.1.1 0)
          (supersampleLaw ξ alg) <
        mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 0) (jointSampleLaw ξ alg) ∧
      (2 : ℝ≥0∞)⁻¹ * ∑ i : Fin 2,
          condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
            (supersampleLaw ξ alg) <
        (2 : ℝ≥0∞)⁻¹ * ∑ i : Fin 2,
          mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg) := by
  let ξ := uniformBoolMeasure
  let alg : Kernel (Fin 2 → Bool) Bool :=
    Kernel.deterministic (fun z : Fin 2 → Bool ↦ z 0) Measurable.of_discrete
  let P := supersampleLaw ξ alg
  let U : ((Fin 2 → Bool × Bool) × (Fin 2 → Bool)) × Bool → Bool × Bool := fun p ↦ p.1.1 0
  let XY : ((Fin 2 → Bool × Bool) × (Fin 2 → Bool)) × Bool → Bool × Bool := fun p ↦ (p.2, p.1.2 0)
  have h_imi0 : mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 0) (jointSampleLaw ξ alg) =
      ENNReal.ofReal (Real.log 2) := by
    rw [mutualInfoRV_def, map_jointSampleLaw_proj0, mutualInfo_diagonalBoolMeasure]
  have hmapU : P.map U = uniformBoolMeasure.prod uniformBoolMeasure :=
    map_supersample_zTable_eval ξ alg 0
  have hdiag_zero : ∀ b : Bool,
      sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 0) U P (b, b) = 0 := by
    intro b
    have hcd : condDistrib XY U P (b, b) = (Measure.dirac b).prod uniformBoolMeasure := by
      refine Measure.ext_of_singleton fun ⟨w, r0⟩ ↦ ?_
      have hcomp := congrArg (fun ν : Measure ((Bool × Bool) × (Bool × Bool)) ↦
        ν {((b, b), (w, r0))})
        (compProd_map_condDistrib (μ := P) (X := U) (Y := XY)
          ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_fst)).aemeasurable
          (measurable_snd.prodMk
            ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_fst))).aemeasurable)
      rw [compProd_singleton_apply, hmapU, uniformBoolPair_singleton] at hcomp
      have hlhs : P.map (fun p ↦ (U p, XY p)) {((b, b), (w, r0))} =
          if w = b then (8 : ℝ≥0∞)⁻¹ else 0 := by
        rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
        dsimp only [P]
        rw [supersampleLaw_def,
          Measure.compProd_apply ((measurableSet_singleton _).preimage (by fun_prop)),
          lintegral_fintype]
        have hsum : ∀ zr : (Fin 2 → Bool × Bool) × (Fin 2 → Bool),
            (alg.comap (fun q ↦ trainSample q.1 q.2) measurable_trainSample) zr
                (Prod.mk zr ⁻¹' ((fun p ↦ (U p, XY p)) ⁻¹' {((b, b), (w, r0))})) *
              supersampleBaseLaw ξ 2 {zr} =
            if zr.1 0 = (b, b) ∧ zr.2 0 = r0 ∧ b = w then (64 : ℝ≥0∞)⁻¹ else 0 := by
          intro ⟨z, r⟩
          rw [supersampleBaseLaw_bool_finTwo_singleton, Kernel.comap_apply]
          change (Measure.dirac (trainSample z r 0)) _ * (64 : ℝ≥0∞)⁻¹ = _
          rw [Measure.dirac_apply' _ .of_discrete]
          by_cases h : z 0 = (b, b) ∧ r 0 = r0 ∧ b = w
          · have htr0 : trainSample z r 0 = b := by
              cases r 0 <;> simp [trainSample_def, h.1, pickPair_def]
            have hmem : trainSample z r 0 ∈ Prod.mk (z, r) ⁻¹'
                ((fun p ↦ (U p, XY p)) ⁻¹' {((b, b), (w, r0))}) := by
              simp [U, XY, htr0, h.1, h.2.1, h.2.2]
            rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
            simp [h]
          · have hnmem : trainSample z r 0 ∉ Prod.mk (z, r) ⁻¹'
                ((fun p ↦ (U p, XY p)) ⁻¹' {((b, b), (w, r0))}) := by
              intro hmem
              simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, U, XY] at hmem
              have hz0 : z 0 = (b, b) := Prod.ext hmem.1.1 hmem.1.2
              have htr0 : trainSample z r 0 = b := by
                cases r 0 <;> simp [trainSample_def, hz0, pickPair_def]
              exact h ⟨hz0, hmem.2.2, htr0.symm.trans hmem.2.1⟩
            rw [Set.indicator_of_notMem hnmem, zero_mul]
            simp [h]
        simp_rw [hsum]
        have hcount : ∀ _ : w = b,
            ∑ zr : (Fin 2 → Bool × Bool) × (Fin 2 → Bool),
                (if zr.1 0 = (b, b) ∧ zr.2 0 = r0 ∧ b = w then (64 : ℝ≥0∞)⁻¹ else 0) =
              (8 : ℝ≥0∞)⁻¹ := by
          intro hw
          rw [hw]
          let countPred : (Fin 2 → Bool × Bool) × (Fin 2 → Bool) → ℕ := fun zr ↦
            if zr.1 0 = (b, b) ∧ zr.2 0 = r0 then 1 else 0
          have hcard : ∑ zr : (Fin 2 → Bool × Bool) × (Fin 2 → Bool), countPred zr = 8 := by
            cases b <;> cases r0 <;> decide
          calc ∑ zr : (Fin 2 → Bool × Bool) × (Fin 2 → Bool),
                (if zr.1 0 = (b, b) ∧ zr.2 0 = r0 ∧ b = b then (64 : ℝ≥0∞)⁻¹ else 0)
              = ∑ zr : (Fin 2 → Bool × Bool) × (Fin 2 → Bool),
                  ((countPred zr : ℕ) : ℝ≥0∞) * (64 : ℝ≥0∞)⁻¹ := by
                refine Finset.sum_congr rfl fun zr _ ↦ ?_
                simp [countPred]
            _ = ((∑ zr, countPred zr : ℕ) : ℝ≥0∞) * (64 : ℝ≥0∞)⁻¹ := by
                rw [← Finset.sum_mul, Nat.cast_sum]
            _ = (8 : ℝ≥0∞) * (64 : ℝ≥0∞)⁻¹ := by rw [hcard]; norm_num
            _ = (8 : ℝ≥0∞)⁻¹ := ennreal_eight_mul_inv_sixty_four
        by_cases hw : w = b
        · simp only [hw, ↓reduceIte]
          simpa [hw] using hcount hw
        · simp only [hw, ↓reduceIte]
          exact Finset.sum_eq_zero fun zr _ ↦ by simp [Ne.symm hw]
      rw [hlhs] at hcomp
      rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton]
      by_cases hw : w = b
      · simp only [hw, ↓reduceIte] at hcomp
        rw [Set.singleton_prod_singleton, hw, Measure.dirac_apply_of_mem rfl, one_mul]
        have hmul8 : (4 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (8 : ℝ≥0∞)⁻¹ := by
          rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
        rw [← hmul8] at hcomp
        exact (ENNReal.mul_right_inj (a := (4 : ℝ≥0∞)⁻¹) (by simp) (by simp)).mp hcomp
      · simp only [hw, ↓reduceIte] at hcomp
        rw [Set.singleton_prod_singleton, Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (by simp [Ne.symm hw]), zero_mul]
        exact (mul_eq_zero.mp hcomp).resolve_left (by simp)
    rw [sampleCondMutualInfo_def]
    change mutualInfo (condDistrib XY U P (b, b)) = 0
    rw [hcd]
    exact mutualInfo_prod _ _
  have h_icimi0_le :
      condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 0) (fun p ↦ p.1.1 0) P ≤
        (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.log 2) := by
    rw [condMutualInfoRV_eq_lintegral_sampleCondMutualInfo
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable,
      hmapU, lintegral_fintype]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, uniformBoolPair_singleton]
    have hle_tf : sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 0) U P (true, false) ≤
        ENNReal.ofReal (Real.log 2) := by
      simpa [Fintype.card_bool] using
        sampleCondMutualInfo_le_log_card (fun p ↦ p.2) (fun p ↦ p.1.2 0) U P (true, false)
    have hle_ft : sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 0) U P (false, true) ≤
        ENNReal.ofReal (Real.log 2) := by
      simpa [Fintype.card_bool] using
        sampleCondMutualInfo_le_log_card (fun p ↦ p.2) (fun p ↦ p.1.2 0) U P (false, true)
    change sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 0) U P (true, true) * (4 : ℝ≥0∞)⁻¹ +
        sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 0) U P (true, false) * (4 : ℝ≥0∞)⁻¹ +
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 0) U P (false, true) * (4 : ℝ≥0∞)⁻¹ +
          sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 0) U P (false, false) *
            (4 : ℝ≥0∞)⁻¹) ≤ _
    rw [hdiag_zero true, hdiag_zero false]
    simp only [zero_mul, zero_add, add_zero]
    calc sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 0) U P (true, false) * (4 : ℝ≥0∞)⁻¹ +
          sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 0) U P (false, true) * (4 : ℝ≥0∞)⁻¹
        ≤ ENNReal.ofReal (Real.log 2) * (4 : ℝ≥0∞)⁻¹ +
            ENNReal.ofReal (Real.log 2) * (4 : ℝ≥0∞)⁻¹ := by gcongr
      _ = ((4 : ℝ≥0∞)⁻¹ * 2) * ENNReal.ofReal (Real.log 2) := by ring
      _ = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.log 2) := by rw [ennreal_inv_four_mul_two]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_icimi0_ne_top :
      condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 0) (fun p ↦ p.1.1 0) P ≠ ∞ :=
    icimi_condMutualInfo_ne_top ξ alg 0
  have h_imi0_ne_top :
      mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 0) (jointSampleLaw ξ alg) ≠ ∞ := by
    rw [h_imi0]
    exact ENNReal.ofReal_ne_top
  have h_strict0 :
      condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 0) (fun p ↦ p.1.1 0) P <
        mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 0) (jointSampleLaw ξ alg) := by
    rw [← ENNReal.toReal_lt_toReal h_icimi0_ne_top h_imi0_ne_top]
    have hle_real :
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 0) (fun p ↦ p.1.1 0) P).toReal ≤
          2⁻¹ * Real.log 2 := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) h_icimi0_le
      simpa [ENNReal.toReal_ofReal hlog2_pos.le] using h
    rw [h_imi0, ENNReal.toReal_ofReal hlog2_pos.le]
    linarith
  have h_icimi1_ne_top :
      condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 1) (fun p ↦ p.1.1 1) P ≠ ∞ :=
    icimi_condMutualInfo_ne_top ξ alg 1
  have h_imi1_ne_top :
      mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 1) (jointSampleLaw ξ alg) ≠ ∞ := by
    rw [mutualInfoRV_def]
    exact mutualInfo_ne_top_of_finite_right _
  have h_icimi1_le_real :
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 1) (fun p ↦ p.1.1 1) P).toReal ≤
        (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 1) (jointSampleLaw ξ alg)).toReal :=
    toReal_icimi_condMutualInfo_le_imi ξ alg 1 h_imi1_ne_top
  refine ⟨ξ, inferInstance, alg, inferInstance, h_strict0, ?_⟩
  have h_lhs_ne : (2 : ℝ≥0∞)⁻¹ * ∑ i : Fin 2,
      condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i) P ≠ ∞ :=
    ENNReal.mul_ne_top (by simp)
      (ENNReal.sum_ne_top.mpr fun i _ ↦ icimi_condMutualInfo_ne_top ξ alg i)
  have h_rhs_ne : (2 : ℝ≥0∞)⁻¹ * ∑ i : Fin 2,
      mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg) ≠ ∞ := by
    refine ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.mpr fun i _ ↦ ?_)
    fin_cases i
    · exact h_imi0_ne_top
    · exact h_imi1_ne_top
  rw [← ENNReal.toReal_lt_toReal h_lhs_ne h_rhs_ne]
  have h_lt0 :
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 0) (fun p ↦ p.1.1 0) P).toReal <
        (mutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1 0) (jointSampleLaw ξ alg)).toReal :=
    (ENNReal.toReal_lt_toReal h_icimi0_ne_top h_imi0_ne_top).mpr h_strict0
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sum fun i _ ↦ icimi_condMutualInfo_ne_top ξ alg i,
    ENNReal.toReal_sum fun i _ ↦ by fin_cases i <;> assumption,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  linarith

end StrictGapWitnesses

end Papers.arxiv_2012_09922
