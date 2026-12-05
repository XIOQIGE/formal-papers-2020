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

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Unified Information-Theoretic Generalization Bounds via Conditional Decoupling

Formalizes the unified information-theoretic generalization error bounds of Zhou, Tian, and Liu
(`arXiv:2012.09922v2`, Sections III-A, IV-C, and IV-D, Table I) over `GeneralizationSetup` and
`ConditionalDecoupling`: the general and sub-Gaussian MI bounds, the general and upper-bounded IMI
bounds, the ICIMI bound (for arbitrary decoupled triples and `condDecoupledLaw`), and the
strengthened CMI and CIMI bounds. Bounded-loss specializations are in `BoundedBounds`.

## Main declarations

* **MI and IMI bounds**: `Papers.arxiv_2012_09922.mi_general_bound_ennreal`,
  `Papers.arxiv_2012_09922.mi_general_bound`, `Papers.arxiv_2012_09922.mi_bound_ennreal`,
  `Papers.arxiv_2012_09922.mi_bound`, `Papers.arxiv_2012_09922.imi_general_bound_ennreal`,
  `Papers.arxiv_2012_09922.imi_general_bound`, `Papers.arxiv_2012_09922.imi_bound_ennreal`,
  `Papers.arxiv_2012_09922.imi_bound`.
* **ICIMI bounds**: `Papers.arxiv_2012_09922.integral_decoupled_signed_loss_sub_eq_zero`,
  `Papers.arxiv_2012_09922.icimi_bound_of_isCondDecoupled_ennreal`,
  `Papers.arxiv_2012_09922.icimi_bound_of_isCondDecoupled`,
  `Papers.arxiv_2012_09922.icimi_bound_ennreal`, `Papers.arxiv_2012_09922.icimi_bound`.
* **Strengthened CMI and CIMI bounds**:
  `Papers.arxiv_2012_09922.cmi_general_bound_of_isCondDecoupled_ennreal`,
  `Papers.arxiv_2012_09922.cmi_general_bound_of_isCondDecoupled`,
  `Papers.arxiv_2012_09922.cmi_general_bound_ennreal`,
  `Papers.arxiv_2012_09922.cmi_general_bound`,
  `Papers.arxiv_2012_09922.cimi_general_bound_of_isCondDecoupled_ennreal`,
  `Papers.arxiv_2012_09922.cimi_general_bound_of_isCondDecoupled`,
  `Papers.arxiv_2012_09922.cimi_general_bound_of_joint_isCondDecoupled`,
  `Papers.arxiv_2012_09922.cimi_general_bound_ennreal`,
  `Papers.arxiv_2012_09922.cimi_general_bound`.
* **Conditional CGF and decoupling helpers**:
  `Papers.arxiv_2012_09922.centeredCGF_prod_le_of_hasSubgaussianMGF`,
  `Papers.arxiv_2012_09922.condDistrib_comp_condDecoupledLaw_ae`.

## Source correspondence

* `main.tex` (`arXiv:2012.09922v2`):
  * ,  (lines 120–125): `mi_bound_ennreal`, `mi_bound`.
  *  (lines 141–147): `imi_bound_ennreal`, `imi_bound`.
  *  (lines 265–272): `icimi_bound_of_isCondDecoupled_ennreal`,
    `icimi_bound_of_isCondDecoupled`, `icimi_bound_ennreal`, `icimi_bound`.
  * , ,  (lines 316–346):
    `mi_general_bound_ennreal`, `mi_general_bound`, `imi_general_bound_ennreal`,
    `imi_general_bound`, `cmi_general_bound_of_isCondDecoupled_ennreal`,
    `cmi_general_bound_of_isCondDecoupled`, `cmi_general_bound_ennreal`, `cmi_general_bound`,
    `cimi_general_bound_of_isCondDecoupled_ennreal`, `cimi_general_bound_of_isCondDecoupled`,
    `cimi_general_bound_of_joint_isCondDecoupled`, `cimi_general_bound_ennreal`,
    `cimi_general_bound`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_09922

section Helpers

private lemma ofReal_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ENNReal.ofReal_add_le.trans (add_le_add_right ih _)

private lemma abs_le_exp_add_exp_neg (y : ℝ) : |y| ≤ Real.exp y + Real.exp (-y) := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]; linarith [Real.add_one_le_exp y, Real.exp_pos (-y)]
  · rw [abs_of_nonpos hy]; linarith [Real.add_one_le_exp (-y), Real.exp_pos y]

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

private lemma integrable_prod_of_hasSubgaussianMGF {n : ℕ} {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ] (alg : Kernel (Fin n → 𝒵) 𝒲)
    [IsMarkovKernel alg] {loss : 𝒲 → 𝒵 → ℝ} {σ2 : ℝ≥0} (h_meas : Measurable (Function.uncurry loss))
    (h_sub : ∀ w : 𝒲, HasSubgaussianMGF (fun z ↦ loss w z - popLoss ξ loss w) σ2 ξ)
    (h_int_pop : Integrable (popLoss ξ loss) (alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ)) :
    Integrable (fun q : 𝒵 × 𝒲 ↦ loss q.2 q.1)
      (ξ.prod (alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ)) := by
  suffices h : Integrable (Function.uncurry loss)
      ((alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ).prod ξ) from h.swap
  rw [MeasureTheory.integrable_prod_iff h_meas.aestronglyMeasurable]
  have hloss : ∀ w : 𝒲, Integrable (fun z ↦ loss w z) ξ := fun w ↦ by
    convert (h_sub w).integrable.add (integrable_const (popLoss ξ loss w)) using 1
    ext z; dsimp; ring
  refine ⟨ae_of_all _ hloss, Integrable.mono'
    ((integrable_const (2 * Real.exp ((σ2 : ℝ) / 2))).add h_int_pop.norm)
    h_meas.norm.stronglyMeasurable.integral_prod_right.measurable.aestronglyMeasurable
    (ae_of_all _ fun w ↦ ?_)⟩
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have h1 := (h_sub w).integrable_exp_mul 1; have h2 := (h_sub w).integrable_exp_mul (-1)
  have hsum : Integrable (fun z ↦ Real.exp (1 * (loss w z - popLoss ξ loss w)) +
      Real.exp ((-1) * (loss w z - popLoss ξ loss w))) ξ := h1.add h2
  calc ∫ z : 𝒵, ‖loss w z‖ ∂ξ
      ≤ ∫ z : 𝒵, (Real.exp (1 * (loss w z - popLoss ξ loss w)) +
          Real.exp ((-1) * (loss w z - popLoss ξ loss w)) + |popLoss ξ loss w|) ∂ξ := by
        refine integral_mono (hloss w).norm (hsum.add (integrable_const _)) fun z ↦ ?_
        rw [Real.norm_eq_abs, one_mul, neg_one_mul]
        have htri : |loss w z| ≤ |loss w z - popLoss ξ loss w| + |popLoss ξ loss w| := by
          simpa [sub_add_cancel] using abs_add_le (loss w z - popLoss ξ loss w) (popLoss ξ loss w)
        exact htri.trans (by gcongr; exact abs_le_exp_add_exp_neg _)
    _ = mgf (fun z ↦ loss w z - popLoss ξ loss w) ξ 1 +
          mgf (fun z ↦ loss w z - popLoss ξ loss w) ξ (-1) + |popLoss ξ loss w| := by
        rw [integral_add hsum (integrable_const _), integral_add h1 h2, integral_const,
          probReal_univ, smul_eq_mul, one_mul]; rfl
    _ ≤ Real.exp ((σ2 : ℝ) * 1 ^ 2 / 2) + Real.exp ((σ2 : ℝ) * (-1) ^ 2 / 2) +
          ‖popLoss ξ loss w‖ := by
        rw [Real.norm_eq_abs]; gcongr; exacts [(h_sub w).mgf_le 1, (h_sub w).mgf_le (-1)]
    _ = 2 * Real.exp ((σ2 : ℝ) / 2) + ‖popLoss ξ loss w‖ := by norm_num [two_mul]

private lemma integrable_supersampleLaw_loss_sub {n : ℕ} {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ] (alg : Kernel (Fin n → 𝒵) 𝒲)
    [IsMarkovKernel alg] {loss : 𝒲 → 𝒵 → ℝ} (i : Fin n)
    (h_meas : Measurable (Function.uncurry loss))
    (h_int_joint : Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i)) (jointSampleLaw ξ alg))
    (h_int_dec : Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg)) :
    Integrable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
      loss p.2 (p.1.1 i).1 - loss p.2 (p.1.1 i).2) (supersampleLaw ξ alg) := by
  have hpi : Measurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have hm := (h_meas.comp (measurable_snd.prodMk (measurable_fst.comp hpi))).sub
    (h_meas.comp (measurable_snd.prodMk (measurable_snd.comp hpi)))
  refine Integrable.mono (integrable_supersampleLaw_rademacher_mul_loss_sub ξ alg i
    h_int_joint h_int_dec) hm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_rademacherSign, one_mul]

private lemma isCondDecoupled_eval_of_isCondDecoupled {n : ℕ} {𝒵 𝒲 Ω' : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲] [Nonempty 𝒲]
    [MeasurableSpace Ω'] {ξ : Measure 𝒵} {alg : Kernel (Fin n → 𝒵) 𝒲}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {W' : Ω' → 𝒲}
    {RVec' : Ω' → Fin n → Bool} {ZTable' : Ω' → Fin n → 𝒵 × 𝒵} (hW' : AEMeasurable W' P')
    (hRVec' : AEMeasurable RVec' P') (hZTable' : AEMeasurable ZTable' P')
    (hdec : IsCondDecoupled (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
      (supersampleLaw ξ alg) W' RVec' ZTable' P') (i : Fin n) :
    IsCondDecoupled (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
      (supersampleLaw ξ alg) W' (fun ω' ↦ RVec' ω' i) ZTable' P' := by
  let P := supersampleLaw ξ alg
  rw [isCondDecoupled_def] at hdec ⊢
  refine ⟨hdec.1, ?_, ?_⟩
  · have hm : Measurable (Prod.map (Function.eval i : (Fin n → Bool) → Bool)
        (id : (Fin n → 𝒵 × 𝒵) → (Fin n → 𝒵 × 𝒵))) := (measurable_pi_apply i).prodMap measurable_id
    rw [show P'.map (fun ω' ↦ (RVec' ω' i, ZTable' ω')) =
          (P'.map fun ω' ↦ (RVec' ω', ZTable' ω')).map (Prod.map (Function.eval i) id) from
          (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hRVec'.prodMk hZTable')).symm,
      show P.map (fun p ↦ (p.1.2 i, p.1.1)) =
          (P.map fun p ↦ (p.1.2, p.1.1)).map (Prod.map (Function.eval i) id) from
          (Measure.map_map hm ((measurable_snd.comp measurable_fst).prodMk
            (measurable_fst.comp measurable_fst))).symm, hdec.2.1]
  · have hf_meas : Measurable (Prod.map (id : (Fin n → 𝒵 × 𝒵) → (Fin n → 𝒵 × 𝒵))
        (Prod.map (id : 𝒲 → 𝒲) (Function.eval i : (Fin n → Bool) → Bool))) :=
      measurable_id.prodMap (measurable_id.prodMap (measurable_pi_apply i))
    have h_lhs : P'.map (fun ω' ↦ (ZTable' ω', (W' ω', RVec' ω' i))) =
        (P'.map fun ω' ↦ (ZTable' ω', (W' ω', RVec' ω'))).map
          (Prod.map id (Prod.map id (Function.eval i))) :=
      (AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable
        (hZTable'.prodMk (hW'.prodMk hRVec'))).symm
    have h_ker : (condDistrib W' ZTable' P' ×ₖ condDistrib RVec' ZTable' P').map
          (Prod.map id (Function.eval i)) =ᵐ[P'.map ZTable']
        condDistrib W' ZTable' P' ×ₖ condDistrib (fun ω' ↦ RVec' ω' i) ZTable' P' := by
      filter_upwards [condDistrib_comp (μ := P') hZTable' hRVec' (measurable_pi_apply i)] with u hu
      have hu' : condDistrib (fun ω' ↦ RVec' ω' i) ZTable' P' u =
          ((condDistrib RVec' ZTable' P').map (Function.eval i)) u := hu
      rw [Kernel.map_apply _ (measurable_id.prodMap (measurable_pi_apply i)), Kernel.prod_apply,
        Kernel.prod_apply, hu', Kernel.map_apply _ (measurable_pi_apply i),
        ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply i), Measure.map_id]
    rw [h_lhs, hdec.2.2, ← Measure.compProd_map (measurable_id.prodMap (measurable_pi_apply i)),
      Measure.compProd_congr h_ker]

private lemma integrable_rademacher_mul_loss_sub_of_isCondDecoupled {n : ℕ} {𝒵 𝒲 γ Ω' : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲] [Nonempty 𝒲]
    [MeasurableSpace γ] [MeasurableSpace Ω'] {ξ : Measure 𝒵} {alg : Kernel (Fin n → 𝒵) 𝒲}
    {loss : 𝒲 → 𝒵 → ℝ} (h_meas : Measurable (Function.uncurry loss))
    {U : (((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲) → γ} (hU : Measurable U)
    {φ : γ → 𝒵 × 𝒵} (hφ : Measurable φ) (i : Fin n)
    (h_U_pair : ∀ p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲, φ (U p) = p.1.1 i)
    (h_int_sub : Integrable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
      loss p.2 (p.1.1 i).1 - loss p.2 (p.1.1 i).2) (supersampleLaw ξ alg))
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {W' : Ω' → 𝒲} {R' : Ω' → Bool} {U' : Ω' → γ}
    (hW' : AEMeasurable W' P') (hR' : AEMeasurable R' P') (hU' : AEMeasurable U' P')
    (hdec : IsCondDecoupled (fun p ↦ p.2) (fun p ↦ p.1.2 i) U
      (supersampleLaw ξ alg) W' R' U' P') :
    Integrable (fun ω' ↦ rademacherSign (R' ω') *
      (loss (W' ω') (φ (U' ω')).1 - loss (W' ω') (φ (U' ω')).2)) P' := by
  let g : 𝒲 × γ → ℝ := fun q ↦ loss q.1 (φ q.2).1 - loss q.1 (φ q.2).2
  have hg_meas : Measurable g :=
    (h_meas.comp (measurable_fst.prodMk (measurable_fst.comp (hφ.comp measurable_snd)))).sub
      (h_meas.comp (measurable_fst.prodMk (measurable_snd.comp (hφ.comp measurable_snd))))
  have hg_P : Integrable g ((supersampleLaw ξ alg).map fun p ↦ (p.2, U p)) := by
    refine (integrable_map_measure hg_meas.aestronglyMeasurable
      (measurable_snd.prodMk hU).aemeasurable).mpr ?_
    change Integrable (fun p ↦ g (p.2, U p)) (supersampleLaw ξ alg)
    have h_eq : (fun p ↦ g (p.2, U p)) = fun p ↦ loss p.2 (p.1.1 i).1 - loss p.2 (p.1.1 i).2 := by
      ext p; simp [g, h_U_pair p]
    rwa [h_eq]
  rw [isCondDecoupled_def] at hdec; rw [← hdec.1] at hg_P
  have hsub := (integrable_map_measure hg_meas.aestronglyMeasurable (hW'.prodMk hU')).mp hg_P
  refine Integrable.mono hsub ((measurable_rademacherSign.comp_aemeasurable
    hR').aestronglyMeasurable.mul hsub.aestronglyMeasurable) (ae_of_all _ fun ω' ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_rademacherSign, one_mul]
  exact le_rfl

private lemma integral_signed_loss_sub_eq_zero_general {n : ℕ} {𝒵 𝒲 γ Ω' : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲] [Nonempty 𝒲]
    [MeasurableSpace γ] [MeasurableSpace Ω'] {ξ : Measure 𝒵} [IsProbabilityMeasure ξ]
    {alg : Kernel (Fin n → 𝒵) 𝒲} [IsMarkovKernel alg] {loss : 𝒲 → 𝒵 → ℝ}
    (h_meas : Measurable (Function.uncurry loss))
    {U : (((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲) → γ} (hU : Measurable U)
    {φ : γ → 𝒵 × 𝒵} (hφ : Measurable φ) (i : Fin n)
    (h_U_pair : ∀ p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲, φ (U p) = p.1.1 i)
    (h_indep : (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.2 i)
      ⟂ᵢ[supersampleLaw ξ alg] U)
    (h_int_sub : Integrable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
      loss p.2 (p.1.1 i).1 - loss p.2 (p.1.1 i).2) (supersampleLaw ξ alg))
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {W' : Ω' → 𝒲} {R' : Ω' → Bool} {U' : Ω' → γ}
    (hW' : AEMeasurable W' P') (hR' : AEMeasurable R' P') (hU' : AEMeasurable U' P')
    (hdec : IsCondDecoupled (fun p ↦ p.2) (fun p ↦ p.1.2 i) U
      (supersampleLaw ξ alg) W' R' U' P') :
    ∫ ω', rademacherSign (R' ω') *
      (loss (W' ω') (φ (U' ω')).1 - loss (W' ω') (φ (U' ω')).2) ∂P' = 0 := by
  let P := supersampleLaw ξ alg
  have hF'_int := integrable_rademacher_mul_loss_sub_of_isCondDecoupled h_meas hU hφ i h_U_pair
    h_int_sub hW' hR' hU' hdec
  have h_R_U_prod : P.map (fun p ↦ (p.1.2 i, U p)) = uniformBoolMeasure.prod (P.map U) := by
    have hmp := h_indep.map_prod_eq_prod_map_map
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).aemeasurable
      hU.aemeasurable
    dsimp only [Function.comp_def] at hmp; rwa [map_supersample_rVec_eval ξ alg i] at hmp
  have hdec' := (isCondDecoupled_def _ _ _ _ _ _ _ _).mp hdec
  have h_U'_R'_prod : P'.map (fun ω' ↦ (U' ω', R' ω')) = (P'.map U').prod uniformBoolMeasure := by
    rw [show (fun ω' ↦ (U' ω', R' ω')) = Prod.swap ∘ (fun ω' ↦ (R' ω', U' ω')) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hR'.prodMk hU'),
      hdec'.2.1, h_R_U_prod, Measure.prod_swap,
      hdec.map_cond_eq measurable_snd.aemeasurable hU.aemeasurable hW' hU']
  have hcd_R' : condDistrib R' U' P' =ᵐ[P'.map U'] Kernel.const γ uniformBoolMeasure :=
    condDistrib_ae_eq_of_measure_eq_compProd hU' hR' (by rw [Measure.compProd_const, h_U'_R'_prod])
  have hker_congr : condDistrib W' U' P' ×ₖ condDistrib R' U' P' =ᵐ[P'.map U']
      condDistrib W' U' P' ×ₖ Kernel.const γ uniformBoolMeasure := by
    filter_upwards [hcd_R'] with u hu; rw [Kernel.prod_apply, Kernel.prod_apply, hu]
  have h_joint_eq : P'.map (fun ω' ↦ (U' ω', (W' ω', R' ω'))) =
      (P'.map U') ⊗ₘ (condDistrib W' U' P' ×ₖ Kernel.const γ uniformBoolMeasure) := by
    rw [hdec'.2.2, Measure.compProd_congr hker_congr]
  let g : γ × 𝒲 × Bool → ℝ := fun q ↦
    rademacherSign q.2.2 * (loss q.2.1 (φ q.1).1 - loss q.2.1 (φ q.1).2)
  have hg_meas : Measurable g :=
    (measurable_rademacherSign.comp (measurable_snd.comp measurable_snd)).mul
      ((h_meas.comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (hφ.comp measurable_fst)))).sub
      (h_meas.comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp (hφ.comp measurable_fst)))))
  have hg_int : Integrable g
      ((P'.map U') ⊗ₘ (condDistrib W' U' P' ×ₖ Kernel.const γ uniformBoolMeasure)) := by
    rw [← h_joint_eq]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable
      (hU'.prodMk (hW'.prodMk hR'))).mpr hF'_int
  have hg_fiber := (Measure.integrable_compProd_iff hg_meas.aestronglyMeasurable).mp hg_int
  calc ∫ ω', rademacherSign (R' ω') *
        (loss (W' ω') (φ (U' ω')).1 - loss (W' ω') (φ (U' ω')).2) ∂P'
      = ∫ q, g q ∂(P'.map fun ω' ↦ (U' ω', (W' ω', R' ω'))) :=
        (integral_map (hU'.prodMk (hW'.prodMk hR')) hg_meas.aestronglyMeasurable).symm
    _ = ∫ u, (∫ wr : 𝒲 × Bool, g (u, wr)
          ∂((condDistrib W' U' P' u).prod uniformBoolMeasure)) ∂(P'.map U') := by
        rw [h_joint_eq, Measure.integral_compProd hg_int]
        simp only [Kernel.prod_apply, Kernel.const_apply]
    _ = ∫ u, (0 : ℝ) ∂(P'.map U') := by
        refine integral_congr_ae ?_
        filter_upwards [hg_fiber.1] with u hu
        have hu' : Integrable (fun wr ↦ g (u, wr))
            ((condDistrib W' U' P' u).prod uniformBoolMeasure) := by
          simpa [Kernel.prod_apply, Kernel.const_apply] using hu
        rw [integral_prod_symm _ hu']
        have h_in : ∀ b : Bool, ∫ w : 𝒲, g (u, (w, b)) ∂(condDistrib W' U' P' u) =
            rademacherSign b * ∫ w : 𝒲, (loss w (φ u).1 - loss w (φ u).2)
              ∂(condDistrib W' U' P' u) := fun b ↦ by dsimp only [g]; rw [integral_const_mul]
        simp_rw [h_in, integral_mul_const, integral_rademacherSign_uniformBoolMeasure, zero_mul]
    _ = 0 := integral_zero _ _

/-- Conditional distribution of `f X' Y' U'` given `U'` under `condDecoupledLaw X Y U P` when
`Y` is independent of `U` with marginal law `μY`. -/
theorem condDistrib_comp_condDecoupledLaw_ae {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hU : AEMeasurable U P)
    {μY : Measure β} [IsProbabilityMeasure μY] (hYU : Y ⟂ᵢ[P] U) (hmapY : P.map Y = μY)
    {f : α → β → γ → ℝ} (hf : Measurable (fun p : α × β × γ ↦ f p.1 p.2.1 p.2.2)) :
    ∀ᵐ u ∂(P.map U), condDistrib (fun q : γ × α × β ↦ f q.2.1 q.2.2 q.1) Prod.fst
        (condDecoupledLaw X Y U P) u =
      ((condDistrib X U P u).prod μY).map (fun xy : α × β ↦ f xy.1 xy.2 u) := by
  let Q := condDecoupledLaw X Y U P; let κ := condDistrib X U P ×ₖ condDistrib Y U P
  let g : γ × α × β → ℝ := fun q ↦ f q.2.1 q.2.2 q.1
  have hg : Measurable g := hf.comp ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  let η : Kernel γ ℝ := (Kernel.id ×ₖ κ).map g
  have hη_apply : ∀ u : γ, η u = (κ u).map (fun xy : α × β ↦ f xy.1 xy.2 u) := fun u ↦ by
    rw [Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hg measurable_prodMk_left]; rfl
  have hcd_F : condDistrib g Prod.fst Q =ᵐ[Q.map Prod.fst] η := by
    refine condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable hg.aemeasurable ?_
    ext s hs
    rw [Measure.map_apply (measurable_fst.prodMk hg) hs,
      ← lintegral_indicator_one (hs.preimage (measurable_fst.prodMk hg)),
      Measure.compProd_apply hs, ← Measure.fst, fst_condDecoupledLaw]
    have h_inner : ∀ u : γ,
        η u (Prod.mk u ⁻¹' s) = ∫⁻ xy : α × β, s.indicator 1 (u, f xy.1 xy.2 u) ∂(κ u) :=
      fun u ↦ by
        have hfu : Measurable (fun xy : α × β ↦ f xy.1 xy.2 u) := hg.comp measurable_prodMk_left
        rw [hη_apply u, Measure.map_apply hfu (measurable_prodMk_left hs),
          ← lintegral_indicator_one ((measurable_prodMk_left hs).preimage hfu)]; rfl
    simp_rw [h_inner]; change ∫⁻ q : γ × α × β, s.indicator 1 (q.1, g q) ∂Q = _
    dsimp only [Q]; rw [condDecoupledLaw_def]
    exact Measure.lintegral_compProd
      ((measurable_indicator_const_iff 1).mpr (hs.preimage (measurable_fst.prodMk hg)))
  have hcd_Y : condDistrib Y U P =ᵐ[P.map U] Kernel.const γ μY :=
    condDistrib_ae_eq_of_measure_eq_compProd hU hY
      (by rw [Measure.compProd_const, ← hmapY, (hYU.symm).map_prod_eq_prod_map_map hU hY])
  rw [← Measure.fst, fst_condDecoupledLaw] at hcd_F
  filter_upwards [hcd_F, hcd_Y] with u hu1 hu2
  rw [hu1, hη_apply u]; simp only [κ, Kernel.prod_apply, hu2, Kernel.const_apply]

/-- Fiberwise zero-mean sub-Gaussian bound implies a product-measure centered CGF bound. -/
theorem centeredCGF_prod_le_of_hasSubgaussianMGF {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {ν₁ : Measure α} {ν₂ : Measure β}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {h : α → β → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh_int : Integrable (Function.uncurry h) (ν₁.prod ν₂))
    (hh_mean : ∀ x : α, ∫ y : β, h x y ∂ν₂ = 0) {c : ℝ≥0}
    (hh_sub : ∀ x : α, HasSubgaussianMGF (fun y ↦ h x y) c ν₂) (lam : ℝ) :
    centeredCGF (Function.uncurry h) (ν₁.prod ν₂) lam ≤ ENNReal.ofReal ((c : ℝ) * lam ^ 2 / 2) := by
  have hmean : ∫ q : α × β, Function.uncurry h q ∂(ν₁.prod ν₂) = 0 := by
    rw [integral_prod _ hh_int]; simp [hh_mean]
  have hlin : ∫⁻ q : α × β, ENNReal.ofReal (Real.exp (lam * (Function.uncurry h q -
        ∫ q', Function.uncurry h q' ∂(ν₁.prod ν₂)))) ∂(ν₁.prod ν₂) ≤
      ENNReal.ofReal (Real.exp ((c : ℝ) * lam ^ 2 / 2)) := by
    rw [hmean]; simp_rw [sub_zero]
    have hm : Measurable (fun q : α × β ↦ ENNReal.ofReal (Real.exp (lam * h q.1 q.2))) :=
      ((hh_meas.const_mul lam).exp).ennreal_ofReal
    change ∫⁻ q : α × β, ENNReal.ofReal (Real.exp (lam * h q.1 q.2)) ∂(ν₁.prod ν₂) ≤ _
    rw [lintegral_prod _ hm.aemeasurable]
    calc ∫⁻ x : α, ∫⁻ y : β, ENNReal.ofReal (Real.exp (lam * h x y)) ∂ν₂ ∂ν₁
        ≤ ∫⁻ _ : α, ENNReal.ofReal (Real.exp ((c : ℝ) * lam ^ 2 / 2)) ∂ν₁ := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ofReal_integral_eq_lintegral_ofReal ((hh_sub x).integrable_exp_mul lam)
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
          exact ENNReal.ofReal_le_ofReal ((hh_sub x).mgf_le lam)
      _ = ENNReal.ofReal (Real.exp ((c : ℝ) * lam ^ 2 / 2)) := by
          rw [lintegral_const, measure_univ, mul_one]
  rw [centeredCGF_def]
  calc (ENNReal.log (∫⁻ q, ENNReal.ofReal (Real.exp (lam * (Function.uncurry h q -
        ∫ q', Function.uncurry h q' ∂(ν₁.prod ν₂)))) ∂(ν₁.prod ν₂))).toENNReal
      ≤ (ENNReal.log (ENNReal.ofReal (Real.exp ((c : ℝ) * lam ^ 2 / 2)))).toENNReal :=
        EReal.toENNReal_le_toENNReal (ENNReal.log_le_log hlin)
    _ = ENNReal.ofReal ((c : ℝ) * lam ^ 2 / 2) := by
        rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, EReal.real_coe_toENNReal]

private lemma integral_empLoss_sub_popLoss_eq_zero {n : ℕ} [NeZero n] {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ] {loss : 𝒲 → 𝒵 → ℝ} {w : 𝒲}
    (h_int : Integrable (fun z ↦ loss w z) ξ) :
    ∫ zVec : Fin n → 𝒵, (empLoss loss zVec w - popLoss ξ loss w)
        ∂(Measure.pi fun _ : Fin n ↦ ξ) = 0 := by
  let μZ : Measure (Fin n → 𝒵) := Measure.pi fun _ : Fin n ↦ ξ
  have h_eval : ∀ i : Fin n, Integrable (fun zVec : Fin n → 𝒵 ↦ loss w (zVec i)) μZ :=
    fun i ↦ integrable_eval_pi ξ h_int i
  have hemp_int : Integrable (fun zVec : Fin n → 𝒵 ↦ empLoss loss zVec w) μZ := by
    simp_rw [empLoss_def]; exact (integrable_finsetSum Finset.univ fun i _ ↦ h_eval i).const_mul _
  have hemp_val : ∫ zVec : Fin n → 𝒵, empLoss loss zVec w ∂μZ = popLoss ξ loss w := by
    simp_rw [empLoss_def]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ h_eval i]
    have h_each : ∀ i : Fin n, ∫ zVec : Fin n → 𝒵, loss w (zVec i) ∂μZ = popLoss ξ loss w :=
      fun i ↦ (integral_eval_pi ξ h_int i).trans (popLoss_def ξ loss w).symm
    simp_rw [h_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (NeZero.ne n)), one_mul]
  rw [integral_sub hemp_int (integrable_const _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, hemp_val, sub_self]

private lemma toReal_avg_lintegral_bound {n : ℕ} [NeZero n] {γ : Type*} [MeasurableSpace γ]
    {μ : Fin n → Measure γ} {g : Fin n → γ → ℝ≥0∞} {c : Fin n → ℝ≥0∞} {lhs : ℝ}
    (h_meas : ∀ i, Measurable (g i))
    (h_top : ENNReal.ofReal lhs ≤ (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ u, g i u ∂(μ i))
    (h_pt : ∀ i : Fin n, ∫⁻ u, g i u ∂(μ i) ≤ c i) (hfin : ∀ i : Fin n, c i ≠ ⊤) :
    lhs ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ u, (g i u).toReal ∂(μ i) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ u, (g i u).toReal ∂(μ i) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, (c i).toReal := by
  have hg_ne : ∀ i : Fin n, ∫⁻ u, g i u ∂(μ i) ≠ ⊤ := fun i ↦ ne_top_of_le_ne_top (hfin i) (h_pt i)
  have h_eq : ∀ i : Fin n, ∫ u, (g i u).toReal ∂(μ i) = (∫⁻ u, g i u ∂(μ i)).toReal :=
    fun i ↦ integral_toReal (h_meas i).aemeasurable (ae_lt_top (h_meas i) (hg_ne i))
  have h_ne_top : (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ u, g i u ∂(μ i) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n)))
      (ENNReal.sum_ne_top.mpr fun i _ ↦ hg_ne i)
  refine ⟨(ENNReal.ofReal_le_iff_le_toReal h_ne_top).mp h_top |>.trans_eq ?_,
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)⟩
  · rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum fun i _ ↦ hg_ne i]; simp_rw [h_eq]
  · rw [h_eq]; exact ENNReal.toReal_mono (hfin i) (h_pt i)

private lemma cond_ind_bound_of_isCondDecoupled_ennreal {n : ℕ} [NeZero n] {𝒵 𝒲 γ Ω' : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲] [Nonempty 𝒲]
    [MeasurableSpace γ] [MeasurableSpace Ω'] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (loss : 𝒲 → 𝒵 → ℝ)
    (h_meas : Measurable (Function.uncurry loss))
    (h_int_joint : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (jointSampleLaw ξ alg))
    (h_int_dec : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg))
    (U : Fin n → (((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲) → γ) (hU : ∀ i, Measurable (U i))
    (φ : Fin n → γ → 𝒵 × 𝒵) (hφ : ∀ i, Measurable (φ i)) (h_U_pair : ∀ i p, φ i (U i p) = p.1.1 i)
    (h_indep : ∀ i, (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.2 i)
      ⟂ᵢ[supersampleLaw ξ alg] U i)
    (P' : Fin n → Measure Ω') [∀ i, IsProbabilityMeasure (P' i)]
    (W' : Fin n → Ω' → 𝒲) (R' : Fin n → Ω' → Bool) (U' : Fin n → Ω' → γ)
    (hW' : ∀ i, AEMeasurable (W' i) (P' i)) (hR' : ∀ i, AEMeasurable (R' i) (P' i))
    (hU' : ∀ i, AEMeasurable (U' i) (P' i))
    (hdec : ∀ i, IsCondDecoupled (fun p ↦ p.2) (fun p ↦ p.1.2 i) (U i)
      (supersampleLaw ξ alg) (W' i) (R' i) (U' i) (P' i)) :
    ENNReal.ofReal (expectedGenError ξ alg loss) ≤
        (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun ω' ↦ rademacherSign (R' i ω') * (loss (W' i ω') (φ i (U' i ω')).1 -
            loss (W' i ω') (φ i (U' i ω')).2)) (U' i) (P' i) lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (U i)
            (supersampleLaw ξ alg) u) ∂((supersampleLaw ξ alg).map (U i)) ∧
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun ω' ↦ rademacherSign (R' i ω') * (loss (W' i ω') (φ i (U' i ω')).1 -
            loss (W' i ω') (φ i (U' i ω')).2)) (U' i) (P' i) lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (U i)
            (supersampleLaw ξ alg) u) ∂((supersampleLaw ξ alg).map (U i)) ≤
        (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, invFenchelConj (condCGF (fun ω' ↦ rademacherSign (R' i ω') *
            (loss (W' i ω') (φ i (U' i ω')).1 - loss (W' i ω') (φ i (U' i ω')).2)) (U' i) (P' i))
          (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (U i) (supersampleLaw ξ alg)) := by
  let P := supersampleLaw ξ alg
  have h_cd : ∀ i : Fin n, ENNReal.ofReal (∫ p, rademacherSign (p.1.2 i) *
        (loss p.2 (p.1.1 i).1 - loss p.2 (p.1.1 i).2) ∂P) ≤
      ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF (fun ω' ↦ rademacherSign (R' i ω') *
        (loss (W' i ω') (φ i (U' i ω')).1 - loss (W' i ω') (φ i (U' i ω')).2)) (U' i) (P' i) lam u)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (U i) P u) ∂(P.map (U i)) ∧
      ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF (fun ω' ↦ rademacherSign (R' i ω') *
        (loss (W' i ω') (φ i (U' i ω')).1 - loss (W' i ω') (φ i (U' i ω')).2)) (U' i) (P' i) lam u)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (U i) P u) ∂(P.map (U i)) ≤
      invFenchelConj (condCGF (fun ω' ↦ rademacherSign (R' i ω') *
        (loss (W' i ω') (φ i (U' i ω')).1 - loss (W' i ω') (φ i (U' i ω')).2)) (U' i) (P' i))
        (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (U i) P) := fun i ↦ by
    let f : 𝒲 → Bool → γ → ℝ := fun w r u ↦ rademacherSign r * (loss w (φ i u).1 - loss w (φ i u).2)
    have hf_meas : Measurable (fun p : 𝒲 × Bool × γ ↦ f p.1 p.2.1 p.2.2) :=
      (measurable_rademacherSign.comp (measurable_fst.comp measurable_snd)).mul
        ((h_meas.comp (measurable_fst.prodMk (measurable_fst.comp ((hφ i).comp
          (measurable_snd.comp measurable_snd))))).sub (h_meas.comp (measurable_fst.prodMk
          (measurable_snd.comp ((hφ i).comp (measurable_snd.comp measurable_snd))))))
    have hF_int : Integrable (fun p ↦ f p.2 (p.1.2 i) (U i p)) P := by
      have heq : (fun p ↦ f p.2 (p.1.2 i) (U i p)) =
          fun p ↦ rademacherSign (p.1.2 i) * (loss p.2 (p.1.1 i).1 - loss p.2 (p.1.1 i).2) := by
        ext p; simp [f, h_U_pair i p]
      rw [heq]; exact integrable_supersampleLaw_rademacher_mul_loss_sub ξ alg i
        (h_int_joint i) (h_int_dec i)
    have hF'_int := integrable_rademacher_mul_loss_sub_of_isCondDecoupled h_meas (hU i) (hφ i) i
      (h_U_pair i) (integrable_supersampleLaw_loss_sub ξ alg i h_meas (h_int_joint i) (h_int_dec i))
      (hW' i) (hR' i) (hU' i) (hdec i)
    have hzero := integral_signed_loss_sub_eq_zero_general h_meas (hU i) (hφ i) i (h_U_pair i)
      (h_indep i) (integrable_supersampleLaw_loss_sub ξ alg i h_meas (h_int_joint i) (h_int_dec i))
      (hW' i) (hR' i) (hU' i) (hdec i)
    have hY_m : AEMeasurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.2 i) P :=
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).aemeasurable
    have h3 := conditionalDecoupling_three_pos (X := fun p ↦ p.2) (Y := fun p ↦ p.1.2 i) (U := U i)
      (P := P) (X' := W' i) (Y' := R' i) (U' := U' i) (P' := P' i) (f := f)
      measurable_snd.aemeasurable hY_m (hU i).aemeasurable (hW' i) (hR' i) (hU' i) (hdec i)
      hf_meas hF_int hF'_int
    have h_lhs : (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ f p.2 (p.1.2 i) (U i p)) =
        fun p ↦ rademacherSign (p.1.2 i) * (loss p.2 (p.1.1 i).1 - loss p.2 (p.1.1 i).2) := by
      ext p; simp [f, h_U_pair i p]
    rw [h_lhs, show ∫ ω', f (W' i ω') (R' i ω') (U' i ω') ∂P' i = 0 from hzero, sub_zero] at h3
    exact h3
  refine ⟨?_, by gcongr with i; exact (h_cd i).2⟩
  rw [expectedGenError_eq_avg_supersample ξ alg loss h_meas.aestronglyMeasurable
    h_int_joint h_int_dec, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (NeZero.pos n)), ENNReal.ofReal_natCast]
  gcongr; exact (ofReal_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ (h_cd i).1)

private lemma cond_ind_bound_of_isCondDecoupled {n : ℕ} [NeZero n] {𝒵 𝒲 γ Ω' : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲] [Nonempty 𝒲]
    [MeasurableSpace γ] [MeasurableSpace Ω'] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (loss : 𝒲 → 𝒵 → ℝ)
    (h_meas : Measurable (Function.uncurry loss))
    (h_int_joint : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (jointSampleLaw ξ alg))
    (h_int_dec : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg))
    (U : Fin n → (((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲) → γ) (hU : ∀ i, Measurable (U i))
    (φ : Fin n → γ → 𝒵 × 𝒵) (hφ : ∀ i, Measurable (φ i)) (h_U_pair : ∀ i p, φ i (U i p) = p.1.1 i)
    (h_indep : ∀ i, (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.2 i)
      ⟂ᵢ[supersampleLaw ξ alg] U i)
    (P' : Fin n → Measure Ω') [∀ i, IsProbabilityMeasure (P' i)]
    (W' : Fin n → Ω' → 𝒲) (R' : Fin n → Ω' → Bool) (U' : Fin n → Ω' → γ)
    (hW' : ∀ i, AEMeasurable (W' i) (P' i)) (hR' : ∀ i, AEMeasurable (R' i) (P' i))
    (hU' : ∀ i, AEMeasurable (U' i) (P' i))
    (hdec : ∀ i, IsCondDecoupled (fun p ↦ p.2) (fun p ↦ p.1.2 i) (U i)
      (supersampleLaw ξ alg) (W' i) (R' i) (U' i) (P' i))
    (hfin : ∀ i : Fin n, invFenchelConj (condCGF (fun ω' ↦ rademacherSign (R' i ω') *
        (loss (W' i ω') (φ i (U' i ω')).1 - loss (W' i ω') (φ i (U' i ω')).2)) (U' i) (P' i))
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (U i) (supersampleLaw ξ alg)) ≠ ⊤) :
    expectedGenError ξ alg loss ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun ω' ↦ rademacherSign (R' i ω') * (loss (W' i ω') (φ i (U' i ω')).1 -
            loss (W' i ω') (φ i (U' i ω')).2)) (U' i) (P' i) lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (U i)
            (supersampleLaw ξ alg) u)).toReal ∂((supersampleLaw ξ alg).map (U i)) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun ω' ↦ rademacherSign (R' i ω') * (loss (W' i ω') (φ i (U' i ω')).1 -
            loss (W' i ω') (φ i (U' i ω')).2)) (U' i) (P' i) lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (U i)
            (supersampleLaw ξ alg) u)).toReal ∂((supersampleLaw ξ alg).map (U i)) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, (invFenchelConj (condCGF (fun ω' ↦ rademacherSign (R' i ω') *
            (loss (W' i ω') (φ i (U' i ω')).1 - loss (W' i ω') (φ i (U' i ω')).2)) (U' i) (P' i))
          (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (U i)
            (supersampleLaw ξ alg))).toReal := by
  have henn := cond_ind_bound_of_isCondDecoupled_ennreal ξ alg loss h_meas h_int_joint h_int_dec
    U hU φ hφ h_U_pair h_indep P' W' R' U' hW' hR' hU' hdec
  refine toReal_avg_lintegral_bound (fun i ↦ measurable_invFenchelConj_sampleCondCGF
      measurable_sampleCondMutualInfo) henn.1 (fun i ↦ ?_) hfin
  have h_mapU := (hdec i).map_cond_eq measurable_snd.aemeasurable (hU i).aemeasurable
    (hW' i) (hU' i)
  rw [← h_mapU]
  refine (lintegral_invFenchelConj_sampleCondCGF_le (P := P' i) (U := U' i)
    (F := fun ω' ↦ rademacherSign (R' i ω') * (loss (W' i ω') (φ i (U' i ω')).1 -
      loss (W' i ω') (φ i (U' i ω')).2))
    (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (U i) (supersampleLaw ξ alg))).trans_eq
    ?_
  rw [h_mapU]
  congr 1
  exact (condMutualInfoRV_eq_lintegral_sampleCondMutualInfo
    (by fun_prop) (by fun_prop) (hU i).aemeasurable).symm

end Helpers

section MutualInformationBounds

variable {n : ℕ} [NeZero n] {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
  (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
  (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (loss : 𝒲 → 𝒵 → ℝ)

/-- **General MI generalization bound (extended-nonnegative form)**:
$\mathrm{gen}(\xi, P_{W \mid Z_{[n]}}) \le
\psi_{-L_{\tilde Z_{[n]}}(\tilde W)}^{*-1}(I(W; Z_{[n]}))$. -/
theorem mi_general_bound_ennreal (h_meas : Measurable (Function.uncurry loss))
    (h_int_joint : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (jointSampleLaw ξ alg))
    (h_int_dec : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg)) :
    ENNReal.ofReal (expectedGenError ξ alg loss) ≤
      invFenchelConj
        (centeredCGF (fun p : (Fin n → 𝒵) × 𝒲 ↦ -empLoss loss p.1 p.2)
          (decoupledSampleLaw ξ alg))
        (mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1)
          (jointSampleLaw ξ alg)) := by
  let P := jointSampleLaw ξ alg
  let f : 𝒲 → (Fin n → 𝒵) → ℝ := fun w zVec ↦ empLoss loss zVec w
  have hf_meas : Measurable (Function.uncurry f) := by
    simp_rw [f, empLoss_def]
    exact (Finset.measurable_fun_sum Finset.univ fun i _ ↦ h_meas.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).const_mul _
  have h_emp : Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ empLoss loss p.1 p.2) P := by
    simp_rw [empLoss_def]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ h_int_joint i).const_mul _
  have h_emp_dec : Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ empLoss loss p.1 p.2)
      (decoupledSampleLaw ξ alg) := by
    simp_rw [empLoss_def]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ h_int_dec i).const_mul _
  have hmp : MeasurePreserving (fun p : (Fin n → 𝒵) × 𝒲 ↦ (p.2, p.1))
      (decoupledSampleLaw ξ alg) ((P.map fun p ↦ p.2).prod (P.map fun p ↦ p.1)) := by
    have hW : P.map (fun p ↦ p.2) = alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ := by
      rw [← Measure.snd, snd_jointSampleLaw]
    have hZ : P.map (fun p ↦ p.1) = Measure.pi fun _ : Fin n ↦ ξ := by
      rw [← Measure.fst, fst_jointSampleLaw]
    rw [hW, hZ, decoupledSampleLaw_def]
    exact Measure.measurePreserving_swap
  have hF_dec : Integrable (fun q : 𝒲 × (Fin n → 𝒵) ↦ f q.1 q.2)
      ((P.map fun p ↦ p.2).prod (P.map fun p ↦ p.1)) := by
    rw [← hmp.map_eq]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable hmp.measurable.aemeasurable).mpr
      h_emp_dec
  have h_dec := unconditionedDecoupling_neg (X := fun p ↦ p.2) (Y := fun p ↦ p.1) (P := P)
    measurable_snd.aemeasurable measurable_fst.aemeasurable hf_meas h_emp hF_dec
  have hint_eq : ∫ q, f q.1 q.2 ∂((P.map fun p ↦ p.2).prod (P.map fun p ↦ p.1)) =
      ∫ p, empLoss loss p.1 p.2 ∂decoupledSampleLaw ξ alg := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hF_dec.aestronglyMeasurable)]
  have hcgf_eq : centeredCGF (Function.uncurry (fun w zVec ↦ -f w zVec))
      ((P.map fun p ↦ p.2).prod (P.map fun p ↦ p.1)) =
      centeredCGF (fun p : (Fin n → 𝒵) × 𝒲 ↦ -empLoss loss p.1 p.2)
        (decoupledSampleLaw ξ alg) := by
    funext lam; rw [← hmp.map_eq]
    exact (centeredCGF_map hmp.measurable.aemeasurable hf_meas.neg.aestronglyMeasurable lam).symm
  rw [hint_eq, ← expectedGenError_eq_decoupled_sub ξ alg loss h_meas.aestronglyMeasurable
    h_int_joint h_int_dec, hcgf_eq] at h_dec
  exact h_dec

/-- **General MI generalization bound**: guarded real-valued form of
`mi_general_bound_ennreal`. -/
theorem mi_general_bound (h_meas : Measurable (Function.uncurry loss))
    (h_int_joint : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (jointSampleLaw ξ alg))
    (h_int_dec : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg))
    (hfin : invFenchelConj
      (centeredCGF (fun p : (Fin n → 𝒵) × 𝒲 ↦ -empLoss loss p.1 p.2)
        (decoupledSampleLaw ξ alg))
      (mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1)
        (jointSampleLaw ξ alg)) ≠ ⊤) :
    expectedGenError ξ alg loss ≤
      (invFenchelConj
        (centeredCGF (fun p : (Fin n → 𝒵) × 𝒲 ↦ -empLoss loss p.1 p.2)
          (decoupledSampleLaw ξ alg))
        (mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1)
          (jointSampleLaw ξ alg))).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (mi_general_bound_ennreal ξ alg loss h_meas h_int_joint h_int_dec)

/-- **Sub-Gaussian MI generalization bound (extended-nonnegative form)**: under per-hypothesis
$\sigma^2$-sub-Gaussianity of $\ell(w, Z) - L_\xi(w)$ and
$0 < \sigma^2 \lor I(W; Z_{[n]}) \neq \infty$,
$\mathrm{gen}(\xi, P_{W \mid Z_{[n]}}) \le \left(\frac{2\sigma^2}{n} I(W; Z_{[n]})\right)^{1/2}$. -/
theorem mi_bound_ennreal (σ2 : ℝ≥0) (h_meas : Measurable (Function.uncurry loss))
    (h_sub : ∀ w : 𝒲, HasSubgaussianMGF (fun z ↦ loss w z - popLoss ξ loss w) σ2 ξ)
    (h_int_joint : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (jointSampleLaw ξ alg))
    (h_int_pop : Integrable (popLoss ξ loss) (alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ))
    (h_guard : 0 < σ2 ∨
      mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1) (jointSampleLaw ξ alg) ≠ ⊤) :
    ENNReal.ofReal (expectedGenError ξ alg loss) ≤
      (ENNReal.ofReal (2 * (σ2 : ℝ) / n) *
        mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1)
          (jointSampleLaw ξ alg)) ^ (2⁻¹ : ℝ) := by
  let I := mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1) (jointSampleLaw ξ alg)
  by_cases hI : I = ⊤
  · rcases h_guard with hσ | hfin
    · have hpos : 0 < 2 * (σ2 : ℝ) / n :=
        div_pos (mul_pos two_pos (NNReal.coe_pos.mpr hσ)) (Nat.cast_pos.mpr (NeZero.pos n))
      change ENNReal.ofReal (expectedGenError ξ alg loss) ≤
        (ENNReal.ofReal (2 * (σ2 : ℝ) / n) * I) ^ (2⁻¹ : ℝ)
      rw [hI, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne',
        ENNReal.top_rpow_of_pos (by positivity)]; exact le_top
    · exact absurd hI hfin
  have h_prod := integrable_prod_of_hasSubgaussianMGF ξ alg h_meas h_sub h_int_pop
  have h_int_dec : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg) :=
    fun i ↦ integrable_decoupledSampleLaw_of_integrable_prod ξ alg h_prod i
  let P := jointSampleLaw ξ alg; let μZ : Measure (Fin n → 𝒵) := Measure.pi fun _ : Fin n ↦ ξ
  let μW : Measure 𝒲 := alg ∘ₘ μZ
  let f : 𝒲 → (Fin n → 𝒵) → ℝ := fun w zVec ↦ empLoss loss zVec w - popLoss ξ loss w
  have hf_meas : Measurable (Function.uncurry f) := by
    have hemp : Measurable (fun q : 𝒲 × (Fin n → 𝒵) ↦ empLoss loss q.2 q.1) := by
      simp_rw [empLoss_def]
      exact (Finset.measurable_fun_sum Finset.univ fun i _ ↦ h_meas.comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).const_mul _
    exact hemp.sub ((measurable_popLoss ξ h_meas).comp measurable_fst)
  have h_emp : Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ empLoss loss p.1 p.2) P := by
    simp_rw [empLoss_def]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ h_int_joint i).const_mul _
  have h_pop : Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ popLoss ξ loss p.2) P := by
    change Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ popLoss ξ loss p.2) (jointSampleLaw ξ alg)
    rw [jointSampleLaw_def, Measure.integrable_compProd_snd_iff h_int_pop.aestronglyMeasurable]
    exact h_int_pop
  have hmap_W : P.map (fun p ↦ p.2) = μW := by rw [← Measure.snd, snd_jointSampleLaw]
  have hmap_Z : P.map (fun p ↦ p.1) = μZ := by rw [← Measure.fst, fst_jointSampleLaw]
  have hF_dec : Integrable (fun q : 𝒲 × (Fin n → 𝒵) ↦ f q.1 q.2)
      ((P.map fun p ↦ p.2).prod (P.map fun p ↦ p.1)) := by
    rw [hmap_W, hmap_Z]
    have hemp_dec : Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ empLoss loss p.1 p.2)
        (decoupledSampleLaw ξ alg) := by
      simp_rw [empLoss_def]
      exact (integrable_finsetSum Finset.univ fun i _ ↦ h_int_dec i).const_mul _
    have h_snd_dec : (decoupledSampleLaw ξ alg).map Prod.snd = μW := by
      rw [decoupledSampleLaw_def, Measure.map_snd_prod, measure_univ, one_smul]
    have hpop_dec : Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ popLoss ξ loss p.2)
        (decoupledSampleLaw ξ alg) :=
      (show Integrable (popLoss ξ loss) ((decoupledSampleLaw ξ alg).map Prod.snd) from by
        rwa [h_snd_dec]).comp_measurable measurable_snd
    dsimp only [μZ, μW]
    rw [← (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin n ↦ ξ)
      (ν := alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ)).map_eq, ← decoupledSampleLaw_def]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable
      measurable_swap.aemeasurable).mpr (hemp_dec.sub hpop_dec)
  have h_loss_int : ∀ w : 𝒲, Integrable (fun z ↦ loss w z) ξ := fun w ↦ by
    convert (h_sub w).integrable.add (integrable_const (popLoss ξ loss w)) using 1; ext z; dsimp
    ring
  have h_gen_eq : ∫ q, f q.1 q.2 ∂((P.map fun p ↦ p.2).prod (P.map fun p ↦ p.1)) -
      ∫ p, f p.2 p.1 ∂P = expectedGenError ξ alg loss := by
    have h1 : ∫ q, f q.1 q.2 ∂((P.map fun p ↦ p.2).prod (P.map fun p ↦ p.1)) = 0 := by
      rw [integral_prod _ hF_dec, hmap_W, hmap_Z]
      exact integral_eq_zero_of_ae (ae_of_all _ fun w ↦
        integral_empLoss_sub_popLoss_eq_zero ξ (h_loss_int w))
    have h2 : ∫ p, f p.2 p.1 ∂P = -expectedGenError ξ alg loss := by
      rw [expectedGenError_def]; dsimp only [f]
      rw [integral_sub h_emp h_pop, integral_sub h_pop h_emp, neg_sub]
    rw [h1, h2, zero_sub, neg_neg]
  have h_dec := unconditionedDecoupling_neg measurable_snd.aemeasurable measurable_fst.aemeasurable
    hf_meas (h_emp.sub h_pop) hF_dec
  rw [h_gen_eq] at h_dec
  let c : ℝ≥0 := ⟨(σ2 : ℝ) / n, div_nonneg σ2.coe_nonneg (Nat.cast_nonneg n)⟩
  have hcgf_le : ∀ lam > 0, centeredCGF (Function.uncurry (fun w zVec ↦ -f w zVec))
      ((P.map fun p ↦ p.2).prod (P.map fun p ↦ p.1)) lam ≤ ENNReal.ofReal ((c : ℝ) * lam ^ 2 / 2) :=
    fun lam _ ↦ by
      have hF_dec_prod : Integrable (Function.uncurry fun w zVec ↦ -f w zVec) (μW.prod μZ) := by
        rw [← hmap_W, ← hmap_Z]; exact hF_dec.neg
      rw [hmap_W, hmap_Z]
      refine centeredCGF_prod_le_of_hasSubgaussianMGF hf_meas.neg hF_dec_prod (fun w ↦ by
        rw [show (fun zVec ↦ -f w zVec) = fun zVec ↦ -(empLoss loss zVec w - popLoss ξ loss w)
          from rfl, integral_neg, integral_empLoss_sub_popLoss_eq_zero ξ (h_loss_int w), neg_zero])
        (fun w ↦ ?_) lam
      let g_w : Fin n → 𝒵 → ℝ := fun _ z ↦ -(loss w z - popLoss ξ loss w)
      have hind : iIndepFun (fun i (zVec : Fin n → 𝒵) ↦ g_w i (zVec i)) μZ :=
        iIndepFun_pi fun _ ↦ ((h_meas.comp measurable_prodMk_left).sub_const _).neg.aemeasurable
      have h_coord : ∀ i : Fin n, HasSubgaussianMGF (fun zVec : Fin n → 𝒵 ↦ g_w i (zVec i))
          σ2 μZ := fun i ↦ by
        have hm : HasSubgaussianMGF (g_w i) σ2 (μZ.map (Function.eval i)) := by
          rw [(measurePreserving_eval (fun _ : Fin n ↦ ξ) i).map_eq]; exact (h_sub w).neg
        exact hm.of_map (μ := μZ) (Y := Function.eval i) (measurable_pi_apply i).aemeasurable
      have hmul := (HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) hind
        fun i _ ↦ h_coord i).const_mul (n : ℝ)⁻¹
      have hfn_eq : (fun zVec : Fin n → 𝒵 ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, g_w i (zVec i)) =
          fun zVec ↦ -f w zVec := by
        ext zVec; simp only [f, g_w, empLoss_def]
        have h_avg : (n : ℝ)⁻¹ * ∑ _ : Fin n, popLoss ξ loss w = popLoss ξ loss w := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_mul]
        simp_rw [neg_sub, Finset.sum_sub_distrib, mul_sub, h_avg]
      rw [hfn_eq] at hmul
      refine ⟨hmul.integrable_exp_mul, fun t ↦ (hmul.mgf_le t).trans_eq
        (congrArg (fun x : ℝ ↦ Real.exp (x * t ^ 2 / 2)) ?_)⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * (σ2 : ℝ)) = (σ2 : ℝ) / n
      have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n); field_simp [hn]
  have hinv_le := (invFenchelConj_le_invFenchelConj hcgf_le I).trans
    (invFenchelConj_le_of_le_mul_sq c.coe_nonneg ENNReal.toReal_nonneg
      (ENNReal.ofReal_toReal hI).ge fun lam _ ↦ le_rfl)
  refine (h_dec.trans hinv_le).trans_eq ?_
  have hσ_nonneg : (0 : ℝ) ≤ σ2 := σ2.coe_nonneg
  have hmul_eq : 2 * (c : ℝ) * I.toReal = (2 * (σ2 : ℝ) / n) * I.toReal := by
    change 2 * ((σ2 : ℝ) / n) * I.toReal = _; ring
  rw [hmul_eq, Real.sqrt_eq_rpow, one_div]
  change ENNReal.ofReal ((2 * (σ2 : ℝ) / n * I.toReal) ^ (2⁻¹ : ℝ)) =
    (ENNReal.ofReal (2 * (σ2 : ℝ) / n) * I) ^ (2⁻¹ : ℝ)
  rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hI]

/-- **Sub-Gaussian MI generalization bound**: if $\ell(w, Z) - L_\xi(w)$ is $\sigma^2$-sub-Gaussian
under $\xi$ and $I(W; Z_{[n]}) < \infty$, then
$\mathrm{gen}(\xi, P_{W \mid Z_{[n]}}) \le \sqrt{\frac{2\sigma^2}{n} I(W; Z_{[n]})}$. -/
theorem mi_bound (σ2 : ℝ≥0) (h_meas : Measurable (Function.uncurry loss))
    (h_sub : ∀ w : 𝒲, HasSubgaussianMGF (fun z ↦ loss w z - popLoss ξ loss w) σ2 ξ)
    (h_int_joint : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (jointSampleLaw ξ alg))
    (h_int_pop : Integrable (popLoss ξ loss) (alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ))
    (hfin : mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1)
      (jointSampleLaw ξ alg) ≠ ⊤) :
    expectedGenError ξ alg loss ≤
      Real.sqrt (2 * (σ2 : ℝ) / n *
        (mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1)
          (jointSampleLaw ξ alg)).toReal) := by
  have h := mi_bound_ennreal ξ alg loss σ2 h_meas h_sub h_int_joint h_int_pop (Or.inr hfin)
  have h_ne_top : (ENNReal.ofReal (2 * (σ2 : ℝ) / n) *
      mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1)
        (jointSampleLaw ξ alg)) ^ (2⁻¹ : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
  refine (ENNReal.ofReal_le_iff_le_toReal h_ne_top).mp h |>.trans_eq ?_
  have hσ_nonneg : (0 : ℝ) ≤ σ2 := σ2.coe_nonneg
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow, one_div]

/-- **General IMI generalization bound (extended-nonnegative form)**:
$\mathrm{gen}(\xi, P_{W \mid Z_{[n]}}) \le n^{-1} \sum_{i=1}^n
\psi_{-\ell(\tilde W, \tilde Z_i)}^{*-1}(I(W; Z_i))$. -/
theorem imi_general_bound_ennreal (h_meas : Measurable (Function.uncurry loss))
    (h_int_joint : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (jointSampleLaw ξ alg))
    (h_int_dec : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg)) :
    ENNReal.ofReal (expectedGenError ξ alg loss) ≤
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, invFenchelConj
        (centeredCGF (fun p : (Fin n → 𝒵) × 𝒲 ↦ -loss p.2 (p.1 i))
          (decoupledSampleLaw ξ alg))
        (mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1 i)
          (jointSampleLaw ξ alg)) := by
  let P := jointSampleLaw ξ alg
  rw [expectedGenError_eq_avg_ind ξ alg loss h_meas.aestronglyMeasurable h_int_joint h_int_dec,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (NeZero.pos n)),
    ENNReal.ofReal_natCast]
  gcongr
  refine (ofReal_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hmp : MeasurePreserving (fun p : (Fin n → 𝒵) × 𝒲 ↦ (p.2, p.1 i))
      (decoupledSampleLaw ξ alg) ((P.map fun p ↦ p.2).prod (P.map fun p ↦ p.1 i)) := by
    have hW : P.map (fun p ↦ p.2) = alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ := by
      rw [← Measure.snd, snd_jointSampleLaw]
    have hZi : P.map (fun p ↦ p.1 i) = ξ := by
      have h1 : P.map (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.1) = Measure.pi fun _ : Fin n ↦ ξ := by
        rw [← Measure.fst, fst_jointSampleLaw]
      change P.map (Function.eval i ∘ Prod.fst) = ξ
      rw [← Measure.map_map (measurable_pi_apply i) measurable_fst, h1,
        (measurePreserving_eval (fun _ : Fin n ↦ ξ) i).map_eq]
    rw [hW, hZi, decoupledSampleLaw_def]
    exact Measure.measurePreserving_swap.comp ((measurePreserving_eval (fun _ : Fin n ↦ ξ) i).prod
      (MeasurePreserving.id (alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ)))
  have hF_dec : Integrable (fun q : 𝒲 × 𝒵 ↦ loss q.1 q.2)
      ((P.map fun p ↦ p.2).prod (P.map fun p ↦ p.1 i)) := by
    rw [← hmp.map_eq]
    exact (integrable_map_measure h_meas.aestronglyMeasurable hmp.measurable.aemeasurable).mpr
      (h_int_dec i)
  have h_dec := unconditionedDecoupling_neg (X := fun p ↦ p.2) (Y := fun p ↦ p.1 i) (P := P)
    measurable_snd.aemeasurable ((measurable_pi_apply i).comp measurable_fst).aemeasurable
    h_meas (h_int_joint i) hF_dec
  have hint_eq : ∫ q, loss q.1 q.2 ∂((P.map fun p ↦ p.2).prod (P.map fun p ↦ p.1 i)) =
      ∫ p, loss p.2 (p.1 i) ∂decoupledSampleLaw ξ alg := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hF_dec.aestronglyMeasurable)]
  have hcgf_eq : centeredCGF (Function.uncurry (fun x y ↦ -loss x y))
      ((P.map fun p ↦ p.2).prod (P.map fun p ↦ p.1 i)) =
      centeredCGF (fun p : (Fin n → 𝒵) × 𝒲 ↦ -loss p.2 (p.1 i)) (decoupledSampleLaw ξ alg) := by
    funext lam; rw [← hmp.map_eq]
    exact (centeredCGF_map hmp.measurable.aemeasurable h_meas.neg.aestronglyMeasurable lam).symm
  rw [hint_eq, hcgf_eq] at h_dec
  exact h_dec

/-- **General IMI generalization bound**: guarded real-valued form of
`imi_general_bound_ennreal`. -/
theorem imi_general_bound (h_meas : Measurable (Function.uncurry loss))
    (h_int_joint : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (jointSampleLaw ξ alg))
    (h_int_dec : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg))
    (hfin : ∀ i : Fin n, invFenchelConj
      (centeredCGF (fun p : (Fin n → 𝒵) × 𝒲 ↦ -loss p.2 (p.1 i)) (decoupledSampleLaw ξ alg))
      (mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1 i)
        (jointSampleLaw ξ alg)) ≠ ⊤) :
    expectedGenError ξ alg loss ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (invFenchelConj
        (centeredCGF (fun p : (Fin n → 𝒵) × 𝒲 ↦ -loss p.2 (p.1 i)) (decoupledSampleLaw ξ alg))
        (mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1 i)
          (jointSampleLaw ξ alg))).toReal := by
  have h := imi_general_bound_ennreal ξ alg loss h_meas h_int_joint h_int_dec
  have h_ne_top : (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, invFenchelConj
      (centeredCGF (fun p : (Fin n → 𝒵) × 𝒲 ↦ -loss p.2 (p.1 i)) (decoupledSampleLaw ξ alg))
      (mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1 i)
        (jointSampleLaw ξ alg)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n)))
      (ENNReal.sum_ne_top.mpr fun i _ ↦ hfin i)
  refine (ENNReal.ofReal_le_iff_le_toReal h_ne_top).mp h |>.trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun i _ ↦ hfin i]

/-- **IMI generalization bound (extended-nonnegative form)**: if $\psi_-$ upper-bounds the
centered CGF of $-\ell(\tilde W, \tilde Z_i)$ on $(0, \infty)$, then
$\mathrm{gen}(\xi, P_{W \mid Z_{[n]}}) \le n^{-1} \sum_{i=1}^n \psi_-^{*-1}(I(W; Z_i))$. -/
theorem imi_bound_ennreal (ψNeg : ℝ → ℝ≥0∞) (h_meas : Measurable (Function.uncurry loss))
    (h_int_joint : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (jointSampleLaw ξ alg))
    (h_int_dec : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg))
    (hψ : ∀ i : Fin n, ∀ lam > 0, centeredCGF (fun p : (Fin n → 𝒵) × 𝒲 ↦ -loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg) lam ≤ ψNeg lam) :
    ENNReal.ofReal (expectedGenError ξ alg loss) ≤
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, invFenchelConj ψNeg
        (mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1 i) (jointSampleLaw ξ alg)) := by
  refine (imi_general_bound_ennreal ξ alg loss h_meas h_int_joint h_int_dec).trans ?_
  gcongr with i
  exact invFenchelConj_le_invFenchelConj (hψ i) _

/-- **IMI generalization bound**: if $\psi_-$ upper-bounds the centered CGF of
$-\ell(\tilde W, \tilde Z_i)$ on $(0, \infty)$ and $\psi_-^{*-1}(I(W; Z_i)) < \infty$, then
$\mathrm{gen}(\xi, P_{W \mid Z_{[n]}}) \le n^{-1} \sum_{i=1}^n \psi_-^{*-1}(I(W; Z_i))$. -/
theorem imi_bound (ψNeg : ℝ → ℝ≥0∞) (h_meas : Measurable (Function.uncurry loss))
    (h_int_joint : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (jointSampleLaw ξ alg))
    (h_int_dec : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg))
    (hψ : ∀ i : Fin n, ∀ lam > 0, centeredCGF (fun p : (Fin n → 𝒵) × 𝒲 ↦ -loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg) lam ≤ ψNeg lam)
    (hfin : ∀ i : Fin n, invFenchelConj ψNeg
      (mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1 i)
        (jointSampleLaw ξ alg)) ≠ ⊤) :
    expectedGenError ξ alg loss ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (invFenchelConj ψNeg
        (mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1 i)
          (jointSampleLaw ξ alg))).toReal := by
  have h := imi_bound_ennreal ξ alg loss ψNeg h_meas h_int_joint h_int_dec hψ
  have h_ne_top : (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, invFenchelConj ψNeg
      (mutualInfoRV (fun p : (Fin n → 𝒵) × 𝒲 ↦ p.2) (fun p ↦ p.1 i)
        (jointSampleLaw ξ alg)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n)))
      (ENNReal.sum_ne_top.mpr fun i _ ↦ hfin i)
  refine (ENNReal.ofReal_le_iff_le_toReal h_ne_top).mp h |>.trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun i _ ↦ hfin i]

end MutualInformationBounds

section ConditionalMutualInformationBounds

variable {n : ℕ} {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
  [StandardBorelSpace 𝒲] [Nonempty 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
  (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (loss : 𝒲 → 𝒵 → ℝ)

/-- For any conditionally decoupled triple `(W', R', Z')` of `(W, R_i, Z_i^\pm)` under
`supersampleLaw ξ alg`, $\tilde R_i(\ell(\tilde W_i, Z_i^-) - \ell(\tilde W_i, Z_i^+))$ has
zero expectation. -/
theorem integral_decoupled_signed_loss_sub_eq_zero {Ω' : Type*} [MeasurableSpace Ω'] (i : Fin n)
    (h_meas : Measurable (Function.uncurry loss))
    (h_int_joint : Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i)) (jointSampleLaw ξ alg))
    (h_int_dec : Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i)) (decoupledSampleLaw ξ alg))
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {W' : Ω' → 𝒲} {R' : Ω' → Bool} {Z' : Ω' → 𝒵 × 𝒵}
    (hW' : AEMeasurable W' P') (hR' : AEMeasurable R' P') (hZ' : AEMeasurable Z' P')
    (hdec : IsCondDecoupled (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
      (supersampleLaw ξ alg) W' R' Z' P') :
    ∫ ω', rademacherSign (R' ω') * (loss (W' ω') (Z' ω').1 - loss (W' ω') (Z' ω').2) ∂P' = 0 :=
  integral_signed_loss_sub_eq_zero_general h_meas
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)) measurable_id i
    (fun _ ↦ rfl) (indepFun_supersample_rVec_eval_zTable_eval ξ alg i)
    (integrable_supersampleLaw_loss_sub ξ alg i h_meas h_int_joint h_int_dec) hW' hR' hZ' hdec

section FiniteSample

variable [NeZero n]

section IntegrableHypotheses

variable (h_meas : Measurable (Function.uncurry loss))
  (h_int_joint : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
    (jointSampleLaw ξ alg))
  (h_int_dec : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
    (decoupledSampleLaw ξ alg))

include h_meas h_int_joint h_int_dec

/-- **ICIMI generalization bound for arbitrary decoupled pairs (extended-nonnegative form)**:
bounds $\mathrm{gen}(\xi, P_{W \mid Z_{[n]}})$ via sample-conditioned and conditioned inverse
Fenchel conjugates. -/
theorem icimi_bound_of_isCondDecoupled_ennreal {Ω' : Type*} [MeasurableSpace Ω']
    (P' : Fin n → Measure Ω') [∀ i, IsProbabilityMeasure (P' i)]
    (W' : Fin n → Ω' → 𝒲) (R' : Fin n → Ω' → Bool) (Z' : Fin n → Ω' → 𝒵 × 𝒵)
    (hW' : ∀ i, AEMeasurable (W' i) (P' i)) (hR' : ∀ i, AEMeasurable (R' i) (P' i))
    (hZ' : ∀ i, AEMeasurable (Z' i) (P' i))
    (hdec : ∀ i, IsCondDecoupled (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
      (supersampleLaw ξ alg) (W' i) (R' i) (Z' i) (P' i)) :
    ENNReal.ofReal (expectedGenError ξ alg loss) ≤
        (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun ω' ↦ rademacherSign (R' i ω') * (loss (W' i ω') (Z' i ω').1 -
            loss (W' i ω') (Z' i ω').2)) (Z' i) (P' i) lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
            (supersampleLaw ξ alg) u) ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1 i)) ∧
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun ω' ↦ rademacherSign (R' i ω') * (loss (W' i ω') (Z' i ω').1 -
            loss (W' i ω') (Z' i ω').2)) (Z' i) (P' i) lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
            (supersampleLaw ξ alg) u) ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1 i)) ≤
        (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, invFenchelConj (condCGF (fun ω' ↦ rademacherSign (R' i ω') *
            (loss (W' i ω') (Z' i ω').1 - loss (W' i ω') (Z' i ω').2)) (Z' i) (P' i))
          (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
            (supersampleLaw ξ alg)) :=
  cond_ind_bound_of_isCondDecoupled_ennreal ξ alg loss h_meas h_int_joint h_int_dec
    (fun i p ↦ p.1.1 i) (fun i ↦ (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
    (fun _ ↦ id) (fun _ ↦ measurable_id) (fun _ _ ↦ rfl)
    (fun i ↦ indepFun_supersample_rVec_eval_zTable_eval ξ alg i) P' W' R' Z' hW' hR' hZ' hdec

/-- **ICIMI generalization bound for arbitrary decoupled pairs**:
guarded real-valued form of `icimi_bound_of_isCondDecoupled_ennreal`. -/
theorem icimi_bound_of_isCondDecoupled {Ω' : Type*} [MeasurableSpace Ω']
    (P' : Fin n → Measure Ω') [∀ i, IsProbabilityMeasure (P' i)]
    (W' : Fin n → Ω' → 𝒲) (R' : Fin n → Ω' → Bool) (Z' : Fin n → Ω' → 𝒵 × 𝒵)
    (hW' : ∀ i, AEMeasurable (W' i) (P' i)) (hR' : ∀ i, AEMeasurable (R' i) (P' i))
    (hZ' : ∀ i, AEMeasurable (Z' i) (P' i))
    (hdec : ∀ i, IsCondDecoupled (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
      (supersampleLaw ξ alg) (W' i) (R' i) (Z' i) (P' i))
    (hfin : ∀ i : Fin n, invFenchelConj (condCGF (fun ω' ↦ rademacherSign (R' i ω') *
        (loss (W' i ω') (Z' i ω').1 - loss (W' i ω') (Z' i ω').2)) (Z' i) (P' i))
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
        (supersampleLaw ξ alg)) ≠ ⊤) :
    expectedGenError ξ alg loss ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun ω' ↦ rademacherSign (R' i ω') * (loss (W' i ω') (Z' i ω').1 -
            loss (W' i ω') (Z' i ω').2)) (Z' i) (P' i) lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
            (supersampleLaw ξ alg) u)).toReal ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1 i)) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun ω' ↦ rademacherSign (R' i ω') * (loss (W' i ω') (Z' i ω').1 -
            loss (W' i ω') (Z' i ω').2)) (Z' i) (P' i) lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
            (supersampleLaw ξ alg) u)).toReal ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1 i)) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, (invFenchelConj (condCGF (fun ω' ↦ rademacherSign (R' i ω') *
            (loss (W' i ω') (Z' i ω').1 - loss (W' i ω') (Z' i ω').2)) (Z' i) (P' i))
          (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
            (supersampleLaw ξ alg))).toReal :=
  cond_ind_bound_of_isCondDecoupled ξ alg loss h_meas h_int_joint h_int_dec
    (fun i p ↦ p.1.1 i) (fun i ↦ (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
    (fun _ ↦ id) (fun _ ↦ measurable_id) (fun _ _ ↦ rfl)
    (fun i ↦ indepFun_supersample_rVec_eval_zTable_eval ξ alg i) P' W' R' Z' hW' hR' hZ' hdec hfin

/-- **ICIMI generalization bound on `condDecoupledLaw` (extended-nonnegative form)**:
canonical instantiation of `icimi_bound_of_isCondDecoupled_ennreal`. -/
theorem icimi_bound_ennreal :
    ENNReal.ofReal (expectedGenError ξ alg loss) ≤
        (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (𝒵 × 𝒵) × 𝒲 × Bool ↦ rademacherSign q.2.2 *
            (loss q.2.1 q.1.1 - loss q.2.1 q.1.2)) Prod.fst
          (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
            (supersampleLaw ξ alg)) lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
            (supersampleLaw ξ alg) u) ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1 i)) ∧
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (𝒵 × 𝒵) × 𝒲 × Bool ↦ rademacherSign q.2.2 *
            (loss q.2.1 q.1.1 - loss q.2.1 q.1.2)) Prod.fst
          (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
            (supersampleLaw ξ alg)) lam u) (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i)
              (fun p ↦ p.1.1 i) (supersampleLaw ξ alg) u)
          ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1 i)) ≤
        (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, invFenchelConj (condCGF
          (fun q : (𝒵 × 𝒵) × 𝒲 × Bool ↦ rademacherSign q.2.2 *
            (loss q.2.1 q.1.1 - loss q.2.1 q.1.2)) Prod.fst
          (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
            (supersampleLaw ξ alg)))
          (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
            (supersampleLaw ξ alg)) :=
  icimi_bound_of_isCondDecoupled_ennreal ξ alg loss h_meas h_int_joint h_int_dec
    (P' := fun i ↦ condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
      (supersampleLaw ξ alg))
    (W' := fun _ q ↦ q.2.1) (R' := fun _ q ↦ q.2.2) (Z' := fun _ q ↦ q.1)
    (fun _ ↦ (measurable_fst.comp measurable_snd).aemeasurable)
    (fun _ ↦ (measurable_snd.comp measurable_snd).aemeasurable)
    (fun _ ↦ measurable_fst.aemeasurable)
    (fun i ↦ isCondDecoupled_condDecoupledLaw (P := supersampleLaw ξ alg) (X := fun p ↦ p.2)
      (Y := fun p ↦ p.1.2 i) (U := fun p ↦ p.1.1 i) measurable_snd.aemeasurable
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).aemeasurable
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).aemeasurable)

/-- **ICIMI generalization bound on `condDecoupledLaw`**:
guarded real-valued form of `icimi_bound_ennreal`. -/
theorem icimi_bound
    (hfin : ∀ i : Fin n, invFenchelConj (condCGF
      (fun q : (𝒵 × 𝒵) × 𝒲 × Bool ↦ rademacherSign q.2.2 *
        (loss q.2.1 q.1.1 - loss q.2.1 q.1.2)) Prod.fst
      (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
        (supersampleLaw ξ alg)))
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
        (supersampleLaw ξ alg)) ≠ ⊤) :
    expectedGenError ξ alg loss ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (𝒵 × 𝒵) × 𝒲 × Bool ↦ rademacherSign q.2.2 *
            (loss q.2.1 q.1.1 - loss q.2.1 q.1.2)) Prod.fst
          (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
            (supersampleLaw ξ alg)) lam u) (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i)
              (fun p ↦ p.1.1 i) (supersampleLaw ξ alg) u)).toReal
          ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1 i)) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (𝒵 × 𝒵) × 𝒲 × Bool ↦ rademacherSign q.2.2 *
            (loss q.2.1 q.1.1 - loss q.2.1 q.1.2)) Prod.fst
          (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
            (supersampleLaw ξ alg)) lam u) (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i)
              (fun p ↦ p.1.1 i) (supersampleLaw ξ alg) u)).toReal
          ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1 i)) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, (invFenchelConj (condCGF
          (fun q : (𝒵 × 𝒵) × 𝒲 × Bool ↦ rademacherSign q.2.2 *
            (loss q.2.1 q.1.1 - loss q.2.1 q.1.2)) Prod.fst
          (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
            (supersampleLaw ξ alg)))
          (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
            (supersampleLaw ξ alg))).toReal :=
  icimi_bound_of_isCondDecoupled ξ alg loss h_meas h_int_joint h_int_dec
    (P' := fun i ↦ condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
      (supersampleLaw ξ alg))
    (W' := fun _ q ↦ q.2.1) (R' := fun _ q ↦ q.2.2) (Z' := fun _ q ↦ q.1)
    (fun _ ↦ (measurable_fst.comp measurable_snd).aemeasurable)
    (fun _ ↦ (measurable_snd.comp measurable_snd).aemeasurable)
    (fun _ ↦ measurable_fst.aemeasurable)
    (fun i ↦ isCondDecoupled_condDecoupledLaw (P := supersampleLaw ξ alg) (X := fun p ↦ p.2)
      (Y := fun p ↦ p.1.2 i) (U := fun p ↦ p.1.1 i) measurable_snd.aemeasurable
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).aemeasurable
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).aemeasurable)
    hfin

/-- **Strengthened CMI generalization bound for arbitrary decoupled pairs (extended-nonnegative
form)**. -/
theorem cmi_general_bound_of_isCondDecoupled_ennreal {Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsProbabilityMeasure P']
    (W' : Ω' → 𝒲) (RVec' : Ω' → Fin n → Bool) (ZTable' : Ω' → Fin n → 𝒵 × 𝒵)
    (hW' : AEMeasurable W' P') (hRVec' : AEMeasurable RVec' P') (hZTable' : AEMeasurable ZTable' P')
    (hdec : IsCondDecoupled (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
      (supersampleLaw ξ alg) W' RVec' ZTable' P') :
    ENNReal.ofReal (expectedGenError ξ alg loss) ≤
        ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun ω' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, rademacherSign (RVec' ω' i) *
            (loss (W' ω') (ZTable' ω' i).1 - loss (W' ω') (ZTable' ω' i).2)) ZTable' P' lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg) u) ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ∧
      ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun ω' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, rademacherSign (RVec' ω' i) *
            (loss (W' ω') (ZTable' ω' i).1 - loss (W' ω') (ZTable' ω' i).2)) ZTable' P' lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg) u) ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ≤
        invFenchelConj (condCGF
          (fun ω' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, rademacherSign (RVec' ω' i) *
            (loss (W' ω') (ZTable' ω' i).1 - loss (W' ω') (ZTable' ω' i).2)) ZTable' P')
          (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg)) := by
  let P := supersampleLaw ξ alg
  let f : 𝒲 → (Fin n → Bool) → (Fin n → 𝒵 × 𝒵) → ℝ := fun w rVec zTable ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n, rademacherSign (rVec i) * (loss w (zTable i).1 - loss w (zTable i).2)
  have hf_meas : Measurable (fun p : 𝒲 × (Fin n → Bool) × (Fin n → 𝒵 × 𝒵) ↦
      f p.1 p.2.1 p.2.2) := by
    refine (Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_).const_mul _
    exact (measurable_rademacherSign.comp ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_snd))).mul
      ((h_meas.comp (measurable_fst.prodMk (measurable_fst.comp
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))).sub
      (h_meas.comp (measurable_fst.prodMk (measurable_snd.comp
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))))
  have hF_int : Integrable (fun p ↦ f p.2 p.1.2 p.1.1) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_supersampleLaw_rademacher_mul_loss_sub ξ alg i
        (h_int_joint i) (h_int_dec i)).const_mul _
  have hF'_each : ∀ i : Fin n, Integrable (fun ω' ↦ rademacherSign (RVec' ω' i) *
      (loss (W' ω') (ZTable' ω' i).1 - loss (W' ω') (ZTable' ω' i).2)) P' := fun i ↦
    integrable_rademacher_mul_loss_sub_of_isCondDecoupled h_meas
      (measurable_fst.comp measurable_fst) (measurable_pi_apply i) i (fun _ ↦ rfl)
      (integrable_supersampleLaw_loss_sub ξ alg i h_meas (h_int_joint i) (h_int_dec i))
      hW' ((measurable_pi_apply i).comp_aemeasurable hRVec') hZTable'
      (isCondDecoupled_eval_of_isCondDecoupled hW' hRVec' hZTable' hdec i)
  have hF'_int : Integrable (fun ω' ↦ f (W' ω') (RVec' ω') (ZTable' ω')) P' :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hF'_each i).const_mul _
  have hzero_each : ∀ i : Fin n, ∫ ω', rademacherSign (RVec' ω' i) *
      (loss (W' ω') (ZTable' ω' i).1 - loss (W' ω') (ZTable' ω' i).2) ∂P' = 0 := fun i ↦
    integral_signed_loss_sub_eq_zero_general h_meas (measurable_fst.comp measurable_fst)
      (measurable_pi_apply i) i (fun _ ↦ rfl) (indepFun_supersample_rVec_eval_zTable ξ alg i)
      (integrable_supersampleLaw_loss_sub ξ alg i h_meas (h_int_joint i) (h_int_dec i))
      hW' ((measurable_pi_apply i).comp_aemeasurable hRVec') hZTable'
      (isCondDecoupled_eval_of_isCondDecoupled hW' hRVec' hZTable' hdec i)
  have hzero : ∫ ω', f (W' ω') (RVec' ω') (ZTable' ω') ∂P' = 0 := by
    dsimp only [f]; rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hF'_each i]
    simp [hzero_each]
  have h3 := conditionalDecoupling_three_pos (X := fun p ↦ p.2) (Y := fun p ↦ p.1.2)
    (U := fun p ↦ p.1.1) (P := P) (X' := W') (Y' := RVec') (U' := ZTable') (P' := P') (f := f)
    measurable_snd.aemeasurable (measurable_snd.comp measurable_fst).aemeasurable
    (measurable_fst.comp measurable_fst).aemeasurable hW' hRVec' hZTable' hdec
    hf_meas hF_int hF'_int
  rw [hzero, sub_zero, ← expectedGenError_eq_supersample ξ alg loss h_meas.aestronglyMeasurable
    h_int_joint h_int_dec] at h3
  exact h3

/-- **Strengthened CMI generalization bound for arbitrary decoupled pairs**:
guarded real-valued form of `cmi_general_bound_of_isCondDecoupled_ennreal`. -/
theorem cmi_general_bound_of_isCondDecoupled {Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsProbabilityMeasure P']
    (W' : Ω' → 𝒲) (RVec' : Ω' → Fin n → Bool) (ZTable' : Ω' → Fin n → 𝒵 × 𝒵)
    (hW' : AEMeasurable W' P') (hRVec' : AEMeasurable RVec' P') (hZTable' : AEMeasurable ZTable' P')
    (hdec : IsCondDecoupled (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
      (supersampleLaw ξ alg) W' RVec' ZTable' P')
    (hfin : invFenchelConj (condCGF
      (fun ω' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, rademacherSign (RVec' ω' i) *
        (loss (W' ω') (ZTable' ω' i).1 - loss (W' ω') (ZTable' ω' i).2)) ZTable' P')
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg)) ≠ ⊤) :
    expectedGenError ξ alg loss ≤
        ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun ω' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, rademacherSign (RVec' ω' i) *
            (loss (W' ω') (ZTable' ω' i).1 - loss (W' ω') (ZTable' ω' i).2)) ZTable' P' lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg) u)).toReal ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ∧
      ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun ω' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, rademacherSign (RVec' ω' i) *
            (loss (W' ω') (ZTable' ω' i).1 - loss (W' ω') (ZTable' ω' i).2)) ZTable' P' lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg) u)).toReal ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ≤
        (invFenchelConj (condCGF
          (fun ω' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, rademacherSign (RVec' ω' i) *
            (loss (W' ω') (ZTable' ω' i).1 - loss (W' ω') (ZTable' ω' i).2)) ZTable' P')
          (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg))).toReal := by
  have henn := cmi_general_bound_of_isCondDecoupled_ennreal ξ alg loss h_meas h_int_joint h_int_dec
    P' W' RVec' ZTable' hW' hRVec' hZTable' hdec
  have hfin_s : ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
      (fun ω' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, rademacherSign (RVec' ω' i) *
        (loss (W' ω') (ZTable' ω' i).1 - loss (W' ω') (ZTable' ω' i).2)) ZTable' P' lam u)
      (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg) u) ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin henn.2
  have hm := measurable_invFenchelConj_sampleCondCGF (P := P') (U := ZTable')
    (F := fun ω' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, rademacherSign (RVec' ω' i) *
      (loss (W' ω') (ZTable' ω' i).1 - loss (W' ω') (ZTable' ω' i).2))
    (measurable_sampleCondMutualInfo (X := fun p ↦ p.2) (Y := fun p ↦ p.1.2)
      (U := fun p ↦ p.1.1) (P := supersampleLaw ξ alg))
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hfin_s)]
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal hfin_s).mp henn.1, ENNReal.toReal_mono hfin henn.2⟩

/-- **Strengthened CMI generalization bound on `condDecoupledLaw` (extended-nonnegative form)**:
canonical instantiation of `cmi_general_bound_of_isCondDecoupled_ennreal`. -/
theorem cmi_general_bound_ennreal :
    ENNReal.ofReal (expectedGenError ξ alg loss) ≤
        ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → 𝒵 × 𝒵) × 𝒲 × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
            rademacherSign (q.2.2 i) * (loss q.2.1 (q.1 i).1 - loss q.2.1 (q.1 i).2)) Prod.fst
          (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) (supersampleLaw ξ alg))
          lam u) (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg) u) ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ∧
      ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → 𝒵 × 𝒵) × 𝒲 × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
            rademacherSign (q.2.2 i) * (loss q.2.1 (q.1 i).1 - loss q.2.1 (q.1 i).2)) Prod.fst
          (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) (supersampleLaw ξ alg))
          lam u) (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg) u) ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ≤
        invFenchelConj (condCGF
          (fun q : (Fin n → 𝒵 × 𝒵) × 𝒲 × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
            rademacherSign (q.2.2 i) * (loss q.2.1 (q.1 i).1 - loss q.2.1 (q.1 i).2)) Prod.fst
          (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) (supersampleLaw ξ alg)))
          (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg)) :=
  cmi_general_bound_of_isCondDecoupled_ennreal ξ alg loss h_meas h_int_joint h_int_dec
    (P' := condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) (supersampleLaw ξ alg))
    (W' := fun q ↦ q.2.1) (RVec' := fun q ↦ q.2.2) (ZTable' := Prod.fst)
    (measurable_fst.comp measurable_snd).aemeasurable
    (measurable_snd.comp measurable_snd).aemeasurable measurable_fst.aemeasurable
    (isCondDecoupled_condDecoupledLaw (P := supersampleLaw ξ alg) (X := fun p ↦ p.2)
      (Y := fun p ↦ p.1.2) (U := fun p ↦ p.1.1) measurable_snd.aemeasurable
      (measurable_snd.comp measurable_fst).aemeasurable
      (measurable_fst.comp measurable_fst).aemeasurable)

/-- **Strengthened CMI generalization bound on `condDecoupledLaw`**:
guarded real-valued form of `cmi_general_bound_ennreal`. -/
theorem cmi_general_bound
    (hfin : invFenchelConj (condCGF
      (fun q : (Fin n → 𝒵 × 𝒵) × 𝒲 × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        rademacherSign (q.2.2 i) * (loss q.2.1 (q.1 i).1 - loss q.2.1 (q.1 i).2)) Prod.fst
      (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) (supersampleLaw ξ alg)))
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg)) ≠ ⊤) :
    expectedGenError ξ alg loss ≤
        ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → 𝒵 × 𝒵) × 𝒲 × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
            rademacherSign (q.2.2 i) * (loss q.2.1 (q.1 i).1 - loss q.2.1 (q.1 i).2)) Prod.fst
          (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) (supersampleLaw ξ alg))
          lam u) (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg) u)).toReal ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ∧
      ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → 𝒵 × 𝒵) × 𝒲 × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
            rademacherSign (q.2.2 i) * (loss q.2.1 (q.1 i).1 - loss q.2.1 (q.1 i).2)) Prod.fst
          (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) (supersampleLaw ξ alg))
          lam u) (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg) u)).toReal ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ≤
        (invFenchelConj (condCGF
          (fun q : (Fin n → 𝒵 × 𝒵) × 𝒲 × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
            rademacherSign (q.2.2 i) * (loss q.2.1 (q.1 i).1 - loss q.2.1 (q.1 i).2)) Prod.fst
          (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) (supersampleLaw ξ alg)))
          (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg))).toReal :=
  cmi_general_bound_of_isCondDecoupled ξ alg loss h_meas h_int_joint h_int_dec
    (P' := condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) (supersampleLaw ξ alg))
    (W' := fun q ↦ q.2.1) (RVec' := fun q ↦ q.2.2) (ZTable' := Prod.fst)
    (measurable_fst.comp measurable_snd).aemeasurable
    (measurable_snd.comp measurable_snd).aemeasurable measurable_fst.aemeasurable
    (isCondDecoupled_condDecoupledLaw (P := supersampleLaw ξ alg) (X := fun p ↦ p.2)
      (Y := fun p ↦ p.1.2) (U := fun p ↦ p.1.1) measurable_snd.aemeasurable
      (measurable_snd.comp measurable_fst).aemeasurable
      (measurable_fst.comp measurable_fst).aemeasurable)
    hfin

/-- **Strengthened CIMI generalization bound for arbitrary per-coordinate decoupled pairs
(extended-nonnegative form)**. -/
theorem cimi_general_bound_of_isCondDecoupled_ennreal {Ω' : Type*} [MeasurableSpace Ω']
    (P' : Fin n → Measure Ω') [∀ i, IsProbabilityMeasure (P' i)]
    (W' : Fin n → Ω' → 𝒲) (R' : Fin n → Ω' → Bool) (ZTable' : Fin n → Ω' → Fin n → 𝒵 × 𝒵)
    (hW' : ∀ i, AEMeasurable (W' i) (P' i)) (hR' : ∀ i, AEMeasurable (R' i) (P' i))
    (hZTable' : ∀ i, AEMeasurable (ZTable' i) (P' i))
    (hdec : ∀ i, IsCondDecoupled (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
      (supersampleLaw ξ alg) (W' i) (R' i) (ZTable' i) (P' i)) :
    ENNReal.ofReal (expectedGenError ξ alg loss) ≤
        (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun ω' ↦ rademacherSign (R' i ω') * (loss (W' i ω') (ZTable' i ω' i).1 -
            loss (W' i ω') (ZTable' i ω' i).2)) (ZTable' i) (P' i) lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg) u) ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ∧
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun ω' ↦ rademacherSign (R' i ω') * (loss (W' i ω') (ZTable' i ω' i).1 -
            loss (W' i ω') (ZTable' i ω' i).2)) (ZTable' i) (P' i) lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg) u) ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ≤
        (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, invFenchelConj (condCGF (fun ω' ↦ rademacherSign (R' i ω') *
            (loss (W' i ω') (ZTable' i ω' i).1 - loss (W' i ω') (ZTable' i ω' i).2))
            (ZTable' i) (P' i))
          (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg)) :=
  cond_ind_bound_of_isCondDecoupled_ennreal ξ alg loss h_meas h_int_joint h_int_dec
    (fun _ p ↦ p.1.1) (fun _ ↦ measurable_fst.comp measurable_fst)
    Function.eval (fun i ↦ measurable_pi_apply i) (fun _ _ ↦ rfl)
    (fun i ↦ indepFun_supersample_rVec_eval_zTable ξ alg i) P' W' R' ZTable' hW' hR' hZTable' hdec

/-- **Strengthened CIMI generalization bound for arbitrary per-coordinate decoupled pairs**:
guarded real-valued form of `cimi_general_bound_of_isCondDecoupled_ennreal`. -/
theorem cimi_general_bound_of_isCondDecoupled {Ω' : Type*} [MeasurableSpace Ω']
    (P' : Fin n → Measure Ω') [∀ i, IsProbabilityMeasure (P' i)]
    (W' : Fin n → Ω' → 𝒲) (R' : Fin n → Ω' → Bool) (ZTable' : Fin n → Ω' → Fin n → 𝒵 × 𝒵)
    (hW' : ∀ i, AEMeasurable (W' i) (P' i)) (hR' : ∀ i, AEMeasurable (R' i) (P' i))
    (hZTable' : ∀ i, AEMeasurable (ZTable' i) (P' i))
    (hdec : ∀ i, IsCondDecoupled (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
      (supersampleLaw ξ alg) (W' i) (R' i) (ZTable' i) (P' i))
    (hfin : ∀ i : Fin n, invFenchelConj (condCGF (fun ω' ↦ rademacherSign (R' i ω') *
        (loss (W' i ω') (ZTable' i ω' i).1 - loss (W' i ω') (ZTable' i ω' i).2))
        (ZTable' i) (P' i))
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg)) ≠ ⊤) :
    expectedGenError ξ alg loss ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun ω' ↦ rademacherSign (R' i ω') * (loss (W' i ω') (ZTable' i ω' i).1 -
            loss (W' i ω') (ZTable' i ω' i).2)) (ZTable' i) (P' i) lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg) u)).toReal ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun ω' ↦ rademacherSign (R' i ω') * (loss (W' i ω') (ZTable' i ω' i).1 -
            loss (W' i ω') (ZTable' i ω' i).2)) (ZTable' i) (P' i) lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg) u)).toReal ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, (invFenchelConj (condCGF (fun ω' ↦ rademacherSign (R' i ω') *
            (loss (W' i ω') (ZTable' i ω' i).1 - loss (W' i ω') (ZTable' i ω' i).2))
            (ZTable' i) (P' i))
          (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg))).toReal :=
  cond_ind_bound_of_isCondDecoupled ξ alg loss h_meas h_int_joint h_int_dec
    (fun _ p ↦ p.1.1) (fun _ ↦ measurable_fst.comp measurable_fst)
    Function.eval (fun i ↦ measurable_pi_apply i) (fun _ _ ↦ rfl)
    (fun i ↦ indepFun_supersample_rVec_eval_zTable ξ alg i) P' W' R' ZTable' hW' hR' hZTable'
    hdec hfin

/-- **Strengthened CIMI generalization bound from a jointly decoupled vector**:
derives the per-coordinate CIMI bound from a single jointly decoupled `(W', RVec', ZTable')`
satisfying `IsCondDecoupled W R_{[n]} Z_{[n]}^\pm`. -/
theorem cimi_general_bound_of_joint_isCondDecoupled {Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsProbabilityMeasure P']
    (W' : Ω' → 𝒲) (RVec' : Ω' → Fin n → Bool) (ZTable' : Ω' → Fin n → 𝒵 × 𝒵)
    (hW' : AEMeasurable W' P') (hRVec' : AEMeasurable RVec' P') (hZTable' : AEMeasurable ZTable' P')
    (hdec : IsCondDecoupled (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1)
      (supersampleLaw ξ alg) W' RVec' ZTable' P')
    (hfin : ∀ i : Fin n, invFenchelConj (condCGF (fun ω' ↦ rademacherSign (RVec' ω' i) *
        (loss (W' ω') (ZTable' ω' i).1 - loss (W' ω') (ZTable' ω' i).2)) ZTable' P')
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg)) ≠ ⊤) :
    expectedGenError ξ alg loss ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun ω' ↦ rademacherSign (RVec' ω' i) * (loss (W' ω') (ZTable' ω' i).1 -
            loss (W' ω') (ZTable' ω' i).2)) ZTable' P' lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg) u)).toReal ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun ω' ↦ rademacherSign (RVec' ω' i) * (loss (W' ω') (ZTable' ω' i).1 -
            loss (W' ω') (ZTable' ω' i).2)) ZTable' P' lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg) u)).toReal ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, (invFenchelConj (condCGF (fun ω' ↦ rademacherSign (RVec' ω' i) *
            (loss (W' ω') (ZTable' ω' i).1 - loss (W' ω') (ZTable' ω' i).2)) ZTable' P')
          (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg))).toReal :=
  cimi_general_bound_of_isCondDecoupled ξ alg loss h_meas h_int_joint h_int_dec
    (fun _ ↦ P') (fun _ ↦ W') (fun i ω' ↦ RVec' ω' i) (fun _ ↦ ZTable')
    (fun _ ↦ hW') (fun i ↦ (measurable_pi_apply i).comp_aemeasurable hRVec') (fun _ ↦ hZTable')
    (fun i ↦ isCondDecoupled_eval_of_isCondDecoupled hW' hRVec' hZTable' hdec i) hfin

/-- **Strengthened CIMI generalization bound on `condDecoupledLaw` (extended-nonnegative form)**:
canonical instantiation of `cimi_general_bound_of_isCondDecoupled_ennreal`. -/
theorem cimi_general_bound_ennreal :
    ENNReal.ofReal (expectedGenError ξ alg loss) ≤
        (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → 𝒵 × 𝒵) × 𝒲 × Bool ↦ rademacherSign q.2.2 *
            (loss q.2.1 (q.1 i).1 - loss q.2.1 (q.1 i).2)) Prod.fst
          (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg)) lam u) (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i)
              (fun p ↦ p.1.1) (supersampleLaw ξ alg) u)
          ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ∧
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → 𝒵 × 𝒵) × 𝒲 × Bool ↦ rademacherSign q.2.2 *
            (loss q.2.1 (q.1 i).1 - loss q.2.1 (q.1 i).2)) Prod.fst
          (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg)) lam u) (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i)
              (fun p ↦ p.1.1) (supersampleLaw ξ alg) u)
          ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ≤
        (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, invFenchelConj (condCGF
          (fun q : (Fin n → 𝒵 × 𝒵) × 𝒲 × Bool ↦ rademacherSign q.2.2 *
            (loss q.2.1 (q.1 i).1 - loss q.2.1 (q.1 i).2)) Prod.fst
          (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg)))
          (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg)) :=
  cimi_general_bound_of_isCondDecoupled_ennreal ξ alg loss h_meas h_int_joint h_int_dec
    (P' := fun i ↦ condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
      (supersampleLaw ξ alg))
    (W' := fun _ q ↦ q.2.1) (R' := fun _ q ↦ q.2.2) (ZTable' := fun _ q ↦ q.1)
    (fun _ ↦ (measurable_fst.comp measurable_snd).aemeasurable)
    (fun _ ↦ (measurable_snd.comp measurable_snd).aemeasurable)
    (fun _ ↦ measurable_fst.aemeasurable)
    (fun i ↦ isCondDecoupled_condDecoupledLaw (P := supersampleLaw ξ alg) (X := fun p ↦ p.2)
      (Y := fun p ↦ p.1.2 i) (U := fun p ↦ p.1.1) measurable_snd.aemeasurable
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).aemeasurable
      (measurable_fst.comp measurable_fst).aemeasurable)

/-- **Strengthened CIMI generalization bound on `condDecoupledLaw`**:
guarded real-valued form of `cimi_general_bound_ennreal`. -/
theorem cimi_general_bound
    (hfin : ∀ i : Fin n, invFenchelConj (condCGF
      (fun q : (Fin n → 𝒵 × 𝒵) × 𝒲 × Bool ↦ rademacherSign q.2.2 *
        (loss q.2.1 (q.1 i).1 - loss q.2.1 (q.1 i).2)) Prod.fst
      (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) (supersampleLaw ξ alg)))
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
        (supersampleLaw ξ alg)) ≠ ⊤) :
    expectedGenError ξ alg loss ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → 𝒵 × 𝒵) × 𝒲 × Bool ↦ rademacherSign q.2.2 *
            (loss q.2.1 (q.1 i).1 - loss q.2.1 (q.1 i).2)) Prod.fst
          (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg)) lam u) (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i)
              (fun p ↦ p.1.1) (supersampleLaw ξ alg) u)).toReal
          ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → 𝒵 × 𝒵) × 𝒲 × Bool ↦ rademacherSign q.2.2 *
            (loss q.2.1 (q.1 i).1 - loss q.2.1 (q.1 i).2)) Prod.fst
          (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg)) lam u) (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i)
              (fun p ↦ p.1.1) (supersampleLaw ξ alg) u)).toReal
          ∂((supersampleLaw ξ alg).map (fun p ↦ p.1.1)) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, (invFenchelConj (condCGF
          (fun q : (Fin n → 𝒵 × 𝒵) × 𝒲 × Bool ↦ rademacherSign q.2.2 *
            (loss q.2.1 (q.1 i).1 - loss q.2.1 (q.1 i).2)) Prod.fst
          (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg)))
          (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
            (supersampleLaw ξ alg))).toReal :=
  cimi_general_bound_of_isCondDecoupled ξ alg loss h_meas h_int_joint h_int_dec
    (P' := fun i ↦ condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1)
      (supersampleLaw ξ alg))
    (W' := fun _ q ↦ q.2.1) (R' := fun _ q ↦ q.2.2) (ZTable' := fun _ q ↦ q.1)
    (fun _ ↦ (measurable_fst.comp measurable_snd).aemeasurable)
    (fun _ ↦ (measurable_snd.comp measurable_snd).aemeasurable)
    (fun _ ↦ measurable_fst.aemeasurable)
    (fun i ↦ isCondDecoupled_condDecoupledLaw (P := supersampleLaw ξ alg) (X := fun p ↦ p.2)
      (Y := fun p ↦ p.1.2 i) (U := fun p ↦ p.1.1) measurable_snd.aemeasurable
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).aemeasurable
      (measurable_fst.comp measurable_fst).aemeasurable)
    hfin

end IntegrableHypotheses

end FiniteSample

end ConditionalMutualInformationBounds

end Papers.arxiv_2012_09922
