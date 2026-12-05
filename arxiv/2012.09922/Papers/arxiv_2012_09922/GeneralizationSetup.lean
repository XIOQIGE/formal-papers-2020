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

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Generalization Error Setup, Decoupling Identities, and Supersample Coupling

This module formalizes the supervised statistical learning generalization framework and the
supersample-Rademacher construction used in information-theoretic generalization bounds
(`arXiv:2012.09922v2`).

Given a sample space $\mathcal{Z}$, parameter space $\mathcal{W}$, sample size $n$, data
distribution $\xi$ on $\mathcal{Z}$, randomized learning algorithm $P_{W \mid Z_{[n]}}$ modeled
as a Markov kernel `alg : Kernel (Fin n → 𝒵) 𝒲`, and loss function $\ell : \mathcal{W} \times
\mathcal{Z} \to \mathbb{R}$, we define the population loss, empirical loss, joint sample law,
decoupled sample law, expected generalization error, and supersample-Rademacher law. We prove the
decoupled and coordinatewise representations of expected generalization error as well as the
measure-preserving splitting isomorphism of the supersample space, the resulting `IndepFun` and
marginal-law corollaries, and both conditioned and unconditioned supersample-Rademacher identities.

## Main declarations

* **Losses and sample laws**: `Papers.arxiv_2012_09922.popLoss`,
  `Papers.arxiv_2012_09922.popLoss_def`,
  `Papers.arxiv_2012_09922.measurable_popLoss`, `Papers.arxiv_2012_09922.empLoss`,
  `Papers.arxiv_2012_09922.empLoss_def`, `Papers.arxiv_2012_09922.jointSampleLaw`,
  `Papers.arxiv_2012_09922.jointSampleLaw_def`,
  `Papers.arxiv_2012_09922.isProbabilityMeasure_jointSampleLaw`,
  `Papers.arxiv_2012_09922.decoupledSampleLaw`,
  `Papers.arxiv_2012_09922.decoupledSampleLaw_def`,
  `Papers.arxiv_2012_09922.isProbabilityMeasure_decoupledSampleLaw`,
  `Papers.arxiv_2012_09922.expectedGenError`, `Papers.arxiv_2012_09922.expectedGenError_def`.
* **Decoupling and coordinatewise representations**:
  `Papers.arxiv_2012_09922.integrable_popLoss_of_integrable_prod`,
  `Papers.arxiv_2012_09922.integrable_decoupledSampleLaw_of_integrable_prod`,
  `Papers.arxiv_2012_09922.integral_decoupledSampleLaw_eval_eq_integral_popLoss`,
  `Papers.arxiv_2012_09922.integrable_prod_of_integrable_decoupledSampleLaw`,
  `Papers.arxiv_2012_09922.expectedGenError_eq_decoupled_sub`,
  `Papers.arxiv_2012_09922.expectedGenError_eq_avg_ind`.
* **Rademacher signs and supersample selection**: `Papers.arxiv_2012_09922.rademacherSign`,
  `Papers.arxiv_2012_09922.rademacherSign_def`, `Papers.arxiv_2012_09922.rademacherSign_true`,
  `Papers.arxiv_2012_09922.rademacherSign_false`, `Papers.arxiv_2012_09922.abs_rademacherSign`,
  `Papers.arxiv_2012_09922.sq_rademacherSign`,
  `Papers.arxiv_2012_09922.measurable_rademacherSign`,
  `Papers.arxiv_2012_09922.integral_rademacherSign_uniformBoolMeasure`,
  `Papers.arxiv_2012_09922.pickPair`, `Papers.arxiv_2012_09922.pickPair_def`,
  `Papers.arxiv_2012_09922.pickPair_true`, `Papers.arxiv_2012_09922.pickPair_false`,
  `Papers.arxiv_2012_09922.measurable_pickPair`, `Papers.arxiv_2012_09922.trainSample`,
  `Papers.arxiv_2012_09922.trainSample_def`, `Papers.arxiv_2012_09922.measurable_trainSample`,
  `Papers.arxiv_2012_09922.testSample`, `Papers.arxiv_2012_09922.testSample_def`,
  `Papers.arxiv_2012_09922.measurable_testSample`,
  `Papers.arxiv_2012_09922.rademacherSign_mul_loss_sub`.
* **Supersample law, splitting, and independence**:
  `Papers.arxiv_2012_09922.supersampleBaseLaw`,
  `Papers.arxiv_2012_09922.supersampleBaseLaw_def`,
  `Papers.arxiv_2012_09922.isProbabilityMeasure_supersampleBaseLaw`,
  `Papers.arxiv_2012_09922.supersampleLaw`, `Papers.arxiv_2012_09922.supersampleLaw_def`,
  `Papers.arxiv_2012_09922.isProbabilityMeasure_supersampleLaw`,
  `Papers.arxiv_2012_09922.supersampleSplitEquiv`,
  `Papers.arxiv_2012_09922.measurePreserving_supersampleSplitEquiv`,
  `Papers.arxiv_2012_09922.measurePreserving_supersampleLaw_split`,
  `Papers.arxiv_2012_09922.map_trainSample_W_supersampleLaw`,
  `Papers.arxiv_2012_09922.map_testSample_W_supersampleLaw`,
  `Papers.arxiv_2012_09922.map_trainSample_i_W_supersampleLaw`,
  `Papers.arxiv_2012_09922.map_testSample_i_W_supersampleLaw`,
  `Papers.arxiv_2012_09922.map_supersample_W`,
  `Papers.arxiv_2012_09922.indepFun_supersample_rVec_zTable`,
  `Papers.arxiv_2012_09922.indepFun_supersample_rVec_eval_zTable`,
  `Papers.arxiv_2012_09922.indepFun_supersample_rVec_eval_zTable_eval`,
  `Papers.arxiv_2012_09922.indepFun_supersample_W_train_eval_test_eval_rVec_eval`,
  `Papers.arxiv_2012_09922.map_supersample_rVec`,
  `Papers.arxiv_2012_09922.map_supersample_rVec_eval`,
  `Papers.arxiv_2012_09922.map_supersample_zTable`,
  `Papers.arxiv_2012_09922.map_supersample_zTable_eval`.
* **Supersample generalization identities**:
  `Papers.arxiv_2012_09922.expectedGenError_eq_supersample`,
  `Papers.arxiv_2012_09922.expectedGenError_eq_avg_supersample`,
  `Papers.arxiv_2012_09922.expectedGenError_eq_supersample_cond`,
  `Papers.arxiv_2012_09922.expectedGenError_eq_avg_supersample_cond`.

## Source correspondence

* `main.tex` (`arXiv:2012.09922v2`):
  *  (line 101): `Papers.arxiv_2012_09922.popLoss`.
  *  (line 105): `Papers.arxiv_2012_09922.empLoss`.
  *  (line 109): `Papers.arxiv_2012_09922.jointSampleLaw`,
    `Papers.arxiv_2012_09922.expectedGenError`.
  *  (line 129): `Papers.arxiv_2012_09922.decoupledSampleLaw`,
    `Papers.arxiv_2012_09922.expectedGenError_eq_decoupled_sub`.
  *  (line 130): `Papers.arxiv_2012_09922.expectedGenError_eq_avg_ind`.
  *  (line 155): `Papers.arxiv_2012_09922.supersampleBaseLaw`,
    `Papers.arxiv_2012_09922.supersampleLaw`,
    `Papers.arxiv_2012_09922.expectedGenError_eq_supersample`,
    `Papers.arxiv_2012_09922.expectedGenError_eq_supersample_cond`.
  *  (line 282):
    `Papers.arxiv_2012_09922.expectedGenError_eq_avg_supersample`,
    `Papers.arxiv_2012_09922.expectedGenError_eq_avg_supersample_cond`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Papers.arxiv_2012_09922

section GeneralizationBasics

/-- The population loss $L_\xi(w) = \int_{\mathcal{Z}} \ell(w, z)\, \xi(dz)$ of parameter $w$
under data distribution $\xi$. -/
noncomputable def popLoss {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵]
    (ξ : Measure 𝒵) (loss : 𝒲 → 𝒵 → ℝ) (w : 𝒲) : ℝ :=
  ∫ z, loss w z ∂ξ

/-- Definitional unfolding of `popLoss`. -/
theorem popLoss_def {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵]
    (ξ : Measure 𝒵) (loss : 𝒲 → 𝒵 → ℝ) (w : 𝒲) :
    popLoss ξ loss w = ∫ z, loss w z ∂ξ :=
  (rfl)

/-- If `(w, z) ↦ loss w z` is jointly measurable and `ξ` is s-finite, then `popLoss ξ loss` is
measurable. -/
@[fun_prop]
theorem measurable_popLoss {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
    (ξ : Measure 𝒵) [SFinite ξ] {loss : 𝒲 → 𝒵 → ℝ}
    (h_meas : Measurable (Function.uncurry loss)) :
    Measurable (popLoss ξ loss) := by
  have h_eq : popLoss ξ loss = fun w ↦ ∫ z, loss w z ∂ξ := funext fun w ↦ popLoss_def ξ loss w
  rw [h_eq]
  exact h_meas.stronglyMeasurable.integral_prod_right.measurable

/-- The empirical loss $L_{z_{[n]}}(w) = \frac{1}{n} \sum_{i=1}^n \ell(w, z_i)$ of parameter $w$
on sample vector $z_{[n]}$. -/
noncomputable def empLoss {n : ℕ} {𝒵 𝒲 : Type*}
    (loss : 𝒲 → 𝒵 → ℝ) (zVec : Fin n → 𝒵) (w : 𝒲) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, loss w (zVec i)

/-- Definitional unfolding of `empLoss`. -/
theorem empLoss_def {n : ℕ} {𝒵 𝒲 : Type*}
    (loss : 𝒲 → 𝒵 → ℝ) (zVec : Fin n → 𝒵) (w : 𝒲) :
    empLoss loss zVec w = (n : ℝ)⁻¹ * ∑ i : Fin n, loss w (zVec i) :=
  (rfl)

/-- The joint distribution $\xi^{\otimes n} \otimes P_{W \mid Z_{[n]}}$ of training samples and
learned parameters on $\mathcal{Z}^n \times \mathcal{W}$. -/
noncomputable def jointSampleLaw {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
    (ξ : Measure 𝒵) (alg : Kernel (Fin n → 𝒵) 𝒲) : Measure ((Fin n → 𝒵) × 𝒲) :=
  (Measure.pi fun _ : Fin n ↦ ξ) ⊗ₘ alg

/-- Definitional unfolding of `jointSampleLaw`. -/
theorem jointSampleLaw_def {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
    (ξ : Measure 𝒵) (alg : Kernel (Fin n → 𝒵) 𝒲) :
    jointSampleLaw ξ alg = (Measure.pi fun _ : Fin n ↦ ξ) ⊗ₘ alg :=
  (rfl)

/-- `jointSampleLaw ξ alg` is a probability measure whenever `ξ` is a probability measure and
`alg` is a Markov kernel. -/
theorem isProbabilityMeasure_jointSampleLaw {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] :
    IsProbabilityMeasure (jointSampleLaw ξ alg) := by
  rw [jointSampleLaw_def]
  infer_instance

/-- `IsProbabilityMeasure` instance for `jointSampleLaw ξ alg`. -/
instance instIsProbabilityMeasureJointSampleLaw {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] :
    IsProbabilityMeasure (jointSampleLaw ξ alg) :=
  isProbabilityMeasure_jointSampleLaw ξ alg

@[simp]
theorem fst_jointSampleLaw {n : ℕ} {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
    (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] :
    (jointSampleLaw ξ alg).fst = Measure.pi fun _ : Fin n ↦ ξ := by
  rw [jointSampleLaw_def, Measure.fst_compProd]

@[simp]
theorem snd_jointSampleLaw {n : ℕ} {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
    (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] :
    (jointSampleLaw ξ alg).snd = alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ := by
  rw [jointSampleLaw_def, Measure.snd_compProd]

/-- The decoupled product distribution $\xi^{\otimes n} \otimes P_W$ pairing an independent sample
vector with the marginal parameter law $P_W = P_{W \mid Z_{[n]}} \circ \xi^{\otimes n}$. -/
noncomputable def decoupledSampleLaw {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
    (ξ : Measure 𝒵) (alg : Kernel (Fin n → 𝒵) 𝒲) : Measure ((Fin n → 𝒵) × 𝒲) :=
  (Measure.pi fun _ : Fin n ↦ ξ).prod (alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ)

/-- Definitional unfolding of `decoupledSampleLaw`. -/
theorem decoupledSampleLaw_def {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
    (ξ : Measure 𝒵) (alg : Kernel (Fin n → 𝒵) 𝒲) :
    decoupledSampleLaw ξ alg =
      (Measure.pi fun _ : Fin n ↦ ξ).prod (alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ) :=
  (rfl)

/-- `decoupledSampleLaw ξ alg` is a probability measure whenever `ξ` is a probability measure and
`alg` is a Markov kernel. -/
theorem isProbabilityMeasure_decoupledSampleLaw {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] :
    IsProbabilityMeasure (decoupledSampleLaw ξ alg) := by
  rw [decoupledSampleLaw_def]
  infer_instance

/-- `IsProbabilityMeasure` instance for `decoupledSampleLaw ξ alg`. -/
instance instIsProbabilityMeasureDecoupledSampleLaw {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] :
    IsProbabilityMeasure (decoupledSampleLaw ξ alg) :=
  isProbabilityMeasure_decoupledSampleLaw ξ alg

@[simp]
theorem fst_decoupledSampleLaw {n : ℕ} {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
    (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] :
    (decoupledSampleLaw ξ alg).fst = Measure.pi fun _ : Fin n ↦ ξ := by
  rw [decoupledSampleLaw_def, Measure.fst_prod]

@[simp]
theorem snd_decoupledSampleLaw {n : ℕ} {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
    (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] :
    (decoupledSampleLaw ξ alg).snd = alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ := by
  rw [decoupledSampleLaw_def, Measure.snd_prod]

/-- The expected generalization error $\mathbb{E}[L_\xi(W) - L_{Z_{[n]}}(W)]$ under the joint
sample law $\xi^{\otimes n} \otimes P_{W \mid Z_{[n]}}$. -/
noncomputable def expectedGenError {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
    (ξ : Measure 𝒵) (alg : Kernel (Fin n → 𝒵) 𝒲) (loss : 𝒲 → 𝒵 → ℝ) : ℝ :=
  ∫ p, (popLoss ξ loss p.2 - empLoss loss p.1 p.2) ∂jointSampleLaw ξ alg

/-- Definitional unfolding of `expectedGenError`. -/
theorem expectedGenError_def {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
    (ξ : Measure 𝒵) (alg : Kernel (Fin n → 𝒵) 𝒲) (loss : 𝒲 → 𝒵 → ℝ) :
    expectedGenError ξ alg loss =
      ∫ p, (popLoss ξ loss p.2 - empLoss loss p.1 p.2) ∂jointSampleLaw ξ alg :=
  (rfl)

end GeneralizationBasics

section DecouplingIdentities

private lemma measurePreserving_decoupled_eval_prod_snd {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (i : Fin n) :
    MeasurePreserving (fun p : (Fin n → 𝒵) × 𝒲 ↦ (p.1 i, p.2))
      (decoupledSampleLaw ξ alg) (ξ.prod (alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ)) := by
  rw [decoupledSampleLaw_def]
  exact (measurePreserving_eval (fun _ : Fin n ↦ ξ) i).prod
    (MeasurePreserving.id (alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ))

private lemma measurePreserving_decoupled_snd_eval {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (i : Fin n) :
    MeasurePreserving (fun p : (Fin n → 𝒵) × 𝒲 ↦ (p.2, p.1 i))
      (decoupledSampleLaw ξ alg) ((alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ).prod ξ) :=
  Measure.measurePreserving_swap.comp (measurePreserving_decoupled_eval_prod_snd ξ alg i)

/-- If `(z, w) ↦ loss w z` is integrable under `ξ.prod (alg ∘ₘ Measure.pi fun _ ↦ ξ)`, then the
population loss `popLoss ξ loss` is integrable under the marginal parameter law
`alg ∘ₘ Measure.pi fun _ ↦ ξ`. -/
theorem integrable_popLoss_of_integrable_prod {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] {loss : 𝒲 → 𝒵 → ℝ}
    (h_int : Integrable (fun q : 𝒵 × 𝒲 ↦ loss q.2 q.1)
      (ξ.prod (alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ))) :
    Integrable (popLoss ξ loss) (alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ) := by
  have h_sw : Integrable (Function.uncurry loss) ((alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ).prod ξ) :=
    h_int.swap
  have h_eq : popLoss ξ loss = fun w ↦ ∫ z, loss w z ∂ξ := funext fun w ↦ popLoss_def ξ loss w
  rw [h_eq]
  exact h_sw.integral_prod_left

/-- If `(z, w) ↦ loss w z` is integrable under `ξ.prod (alg ∘ₘ Measure.pi fun _ ↦ ξ)`, then each
coordinate loss `p ↦ loss p.2 (p.1 i)` is integrable under `decoupledSampleLaw ξ alg`. -/
theorem integrable_decoupledSampleLaw_of_integrable_prod {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] {loss : 𝒲 → 𝒵 → ℝ}
    (h_int : Integrable (fun q : 𝒵 × 𝒲 ↦ loss q.2 q.1)
      (ξ.prod (alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ))) (i : Fin n) :
    Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i)) (decoupledSampleLaw ξ alg) := by
  have hmp := measurePreserving_decoupled_eval_prod_snd ξ alg i
  rw [← hmp.map_eq] at h_int
  exact (integrable_map_measure h_int.aestronglyMeasurable hmp.measurable.aemeasurable).mp h_int

/-- If `Function.uncurry loss` is a.e.-strongly measurable on `(alg ∘ₘ Measure.pi fun _ ↦ ξ).prod ξ`
and `p ↦ loss p.2 (p.1 i)` is integrable under `decoupledSampleLaw ξ alg` for some index `i`, then
`(z, w) ↦ loss w z` is integrable under `ξ.prod (alg ∘ₘ Measure.pi fun _ ↦ ξ)`. -/
theorem integrable_prod_of_integrable_decoupledSampleLaw {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] {loss : 𝒲 → 𝒵 → ℝ}
    (i : Fin n)
    (h_meas : AEStronglyMeasurable (Function.uncurry loss)
      ((alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ).prod ξ))
    (h_dec : Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg)) :
    Integrable (fun q : 𝒵 × 𝒲 ↦ loss q.2 q.1)
      (ξ.prod (alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ)) := by
  have hmp := measurePreserving_decoupled_snd_eval ξ alg i
  have h_uncurry : Integrable (Function.uncurry loss)
      ((alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ).prod ξ) := by
    rw [← hmp.map_eq]
    exact (integrable_map_measure (hmp.map_eq.symm ▸ h_meas) hmp.measurable.aemeasurable).mpr h_dec
  exact h_uncurry.swap

/-- For each coordinate `i : Fin n`, the decoupled coordinate expectation equals the expected
population loss under `jointSampleLaw ξ alg`. -/
theorem integral_decoupledSampleLaw_eval_eq_integral_popLoss {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] {loss : 𝒲 → 𝒵 → ℝ}
    (h_int : Integrable (fun q : 𝒵 × 𝒲 ↦ loss q.2 q.1)
      (ξ.prod (alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ))) (i : Fin n) :
    ∫ p, loss p.2 (p.1 i) ∂decoupledSampleLaw ξ alg =
      ∫ p, popLoss ξ loss p.2 ∂jointSampleLaw ξ alg := by
  have hmp := measurePreserving_decoupled_snd_eval ξ alg i
  have hpop_int : Integrable (popLoss ξ loss) (alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ) :=
    integrable_popLoss_of_integrable_prod ξ alg h_int
  have h_sw : Integrable (Function.uncurry loss) ((alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ).prod ξ) :=
    h_int.swap
  have h_eq1 : ∫ p, loss p.2 (p.1 i) ∂decoupledSampleLaw ξ alg =
      ∫ q, Function.uncurry loss q ∂((alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ).prod ξ) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ h_sw.aestronglyMeasurable)]
    rfl
  have h_eq2 : ∫ q, Function.uncurry loss q ∂((alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ).prod ξ) =
      ∫ w, popLoss ξ loss w ∂(alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ) := by
    rw [integral_prod _ h_sw]
    rfl
  have h_eq3 : ∫ p, popLoss ξ loss p.2 ∂jointSampleLaw ξ alg =
      ∫ w, popLoss ξ loss w ∂(alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ) := by
    have hsnd : (jointSampleLaw ξ alg).map Prod.snd = alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ := by
      rw [← Measure.snd, snd_jointSampleLaw]
    rw [← integral_map measurable_snd.aemeasurable (hsnd.symm ▸ hpop_int.aestronglyMeasurable),
      hsnd]
  exact h_eq1.trans (h_eq2.trans h_eq3.symm)

private lemma integrable_empLoss_of_forall_integrable {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] {loss : 𝒲 → 𝒵 → ℝ}
    {μ : Measure ((Fin n → 𝒵) × 𝒲)}
    (h_int : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i)) μ) :
    Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ empLoss loss p.1 p.2) μ := by
  simp_rw [empLoss_def]
  exact (integrable_finsetSum Finset.univ fun i _ ↦ h_int i).const_mul (n : ℝ)⁻¹

private lemma integral_empLoss_eq_avg {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] {loss : 𝒲 → 𝒵 → ℝ}
    {μ : Measure ((Fin n → 𝒵) × 𝒲)}
    (h_int : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i)) μ) :
    ∫ p, empLoss loss p.1 p.2 ∂μ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ p, loss p.2 (p.1 i) ∂μ := by
  simp_rw [empLoss_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ h_int i]

/-- **Decoupled representation of expected generalization error**:
`gen(ξ, P_{W|Z_{[n]}}) = E[L_{\tilde Z_{[n]}}(\tilde W)] - E[L_{Z_{[n]}}(W)]`. -/
theorem expectedGenError_eq_decoupled_sub {n : ℕ} [NeZero n] {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (loss : 𝒲 → 𝒵 → ℝ)
    (h_meas : AEStronglyMeasurable (Function.uncurry loss)
      ((alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ).prod ξ))
    (h_int_joint : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (jointSampleLaw ξ alg))
    (h_int_dec : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg)) :
    expectedGenError ξ alg loss =
      ∫ p, empLoss loss p.1 p.2 ∂decoupledSampleLaw ξ alg -
        ∫ p, empLoss loss p.1 p.2 ∂jointSampleLaw ξ alg := by
  have h_prod : Integrable (fun q : 𝒵 × 𝒲 ↦ loss q.2 q.1)
      (ξ.prod (alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ)) :=
    integrable_prod_of_integrable_decoupledSampleLaw ξ alg 0 h_meas (h_int_dec 0)
  have h_pop_w : Integrable (popLoss ξ loss) (alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ) :=
    integrable_popLoss_of_integrable_prod ξ alg h_prod
  have h_pop_joint : Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ popLoss ξ loss p.2)
      (jointSampleLaw ξ alg) := by
    rw [jointSampleLaw_def, Measure.integrable_compProd_snd_iff h_pop_w.aestronglyMeasurable]
    exact h_pop_w
  have h_emp_joint : Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ empLoss loss p.1 p.2)
      (jointSampleLaw ξ alg) :=
    integrable_empLoss_of_forall_integrable h_int_joint
  have h_dec_eq : ∫ p, empLoss loss p.1 p.2 ∂decoupledSampleLaw ξ alg =
      ∫ p, popLoss ξ loss p.2 ∂jointSampleLaw ξ alg := by
    rw [integral_empLoss_eq_avg h_int_dec]
    simp_rw [integral_decoupledSampleLaw_eval_eq_integral_popLoss ξ alg h_prod]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_mul]
  rw [expectedGenError_def, integral_sub h_pop_joint h_emp_joint, h_dec_eq]

/-- **Coordinatewise decoupled representation of expected generalization error**:
`gen(ξ, P_{W|Z_{[n]}}) = n⁻¹ * ∑ i, (E[ℓ(\tilde W, \tilde Z_i)] - E[ℓ(W, Z_i)])`. -/
theorem expectedGenError_eq_avg_ind {n : ℕ} [NeZero n] {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (loss : 𝒲 → 𝒵 → ℝ)
    (h_meas : AEStronglyMeasurable (Function.uncurry loss)
      ((alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ).prod ξ))
    (h_int_joint : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (jointSampleLaw ξ alg))
    (h_int_dec : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg)) :
    expectedGenError ξ alg loss =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (∫ p, loss p.2 (p.1 i) ∂decoupledSampleLaw ξ alg -
          ∫ p, loss p.2 (p.1 i) ∂jointSampleLaw ξ alg) := by
  rw [expectedGenError_eq_decoupled_sub ξ alg loss h_meas h_int_joint h_int_dec,
    integral_empLoss_eq_avg h_int_dec, integral_empLoss_eq_avg h_int_joint,
    ← mul_sub, Finset.sum_sub_distrib]

end DecouplingIdentities

section RademacherAndSelection

/-- Rademacher sign `{1, -1}` associated to a Boolean coin (`true ↦ 1`, `false ↦ -1`). -/
def rademacherSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional unfolding of `rademacherSign`. -/
theorem rademacherSign_def (b : Bool) :
    rademacherSign b = if b then 1 else -1 :=
  (rfl)

@[simp, grind =]
theorem rademacherSign_true : rademacherSign true = 1 :=
  (rfl)

@[simp, grind =]
theorem rademacherSign_false : rademacherSign false = -1 :=
  (rfl)

@[simp]
theorem abs_rademacherSign (b : Bool) : |rademacherSign b| = 1 := by
  cases b <;> simp

@[simp]
theorem sq_rademacherSign (b : Bool) : rademacherSign b ^ 2 = 1 := by
  cases b <;> simp

theorem rademacherSign_not (b : Bool) : rademacherSign (!b) = -rademacherSign b := by
  cases b <;> simp

@[fun_prop]
theorem measurable_rademacherSign : Measurable rademacherSign :=
  measurable_of_finite _

/-- The expectation of any real function against `uniformBoolMeasure` is the average of its
values on `true` and `false`. -/
theorem integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂uniformBoolMeasure = (f true + f false) / 2 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [Measure.real, uniformBoolMeasure_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- A uniform Boolean Rademacher sign has zero expectation. -/
theorem integral_rademacherSign_uniformBoolMeasure :
    ∫ b, rademacherSign b ∂uniformBoolMeasure = 0 := by
  rw [integral_uniformBoolMeasure]
  norm_num

/-- Select one component of a sample pair `p : 𝒵 × 𝒵` using a Boolean selector
(`false ↦ p.1` corresponding to $z^-$, `true ↦ p.2` corresponding to $z^+$). -/
def pickPair {𝒵 : Type*} (p : 𝒵 × 𝒵) (b : Bool) : 𝒵 :=
  if b then p.2 else p.1

/-- Definitional unfolding of `pickPair`. -/
theorem pickPair_def {𝒵 : Type*} (p : 𝒵 × 𝒵) (b : Bool) :
    pickPair p b = if b then p.2 else p.1 :=
  (rfl)

@[simp, grind =]
theorem pickPair_true {𝒵 : Type*} (p : 𝒵 × 𝒵) : pickPair p true = p.2 :=
  (rfl)

@[simp, grind =]
theorem pickPair_false {𝒵 : Type*} (p : 𝒵 × 𝒵) : pickPair p false = p.1 :=
  (rfl)

@[fun_prop]
theorem measurable_pickPair {𝒵 : Type*} [MeasurableSpace 𝒵] :
    Measurable (fun q : (𝒵 × 𝒵) × Bool ↦ pickPair q.1 q.2) := by
  change Measurable (fun q : (𝒵 × 𝒵) × Bool ↦ if q.2 = true then q.1.2 else q.1.1)
  exact Measurable.ite (measurable_snd (measurableSet_singleton true))
    (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_fst)

/-- The training sample vector $Z_{[n]}^{R} = (Z_1^{R_1}, \ldots, Z_n^{R_n})$ selected from the
supersample table `zTable` by the Rademacher vector `rVec`. -/
def trainSample {n : ℕ} {𝒵 : Type*} (zTable : Fin n → 𝒵 × 𝒵) (rVec : Fin n → Bool)
    (i : Fin n) : 𝒵 :=
  pickPair (zTable i) (rVec i)

/-- Definitional unfolding of `trainSample`. -/
theorem trainSample_def {n : ℕ} {𝒵 : Type*} (zTable : Fin n → 𝒵 × 𝒵) (rVec : Fin n → Bool)
    (i : Fin n) :
    trainSample zTable rVec i = pickPair (zTable i) (rVec i) :=
  (rfl)

@[fun_prop]
theorem measurable_trainSample {n : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] :
    Measurable (fun zr : (Fin n → 𝒵 × 𝒵) × (Fin n → Bool) ↦ trainSample zr.1 zr.2) := by
  rw [measurable_pi_iff]
  intro i
  simp_rw [trainSample_def]
  have h_pair : Measurable (fun zr : (Fin n → 𝒵 × 𝒵) × (Fin n → Bool) ↦ (zr.1 i, zr.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact measurable_pickPair.comp h_pair

/-- The held-out test sample vector $Z_{[n]}^{-R} = (Z_1^{-R_1}, \ldots, Z_n^{-R_n})$
complementary to `trainSample zTable rVec`. -/
def testSample {n : ℕ} {𝒵 : Type*} (zTable : Fin n → 𝒵 × 𝒵) (rVec : Fin n → Bool)
    (i : Fin n) : 𝒵 :=
  pickPair (zTable i) (!(rVec i))

/-- Definitional unfolding of `testSample`. -/
theorem testSample_def {n : ℕ} {𝒵 : Type*} (zTable : Fin n → 𝒵 × 𝒵) (rVec : Fin n → Bool)
    (i : Fin n) :
    testSample zTable rVec i = pickPair (zTable i) (!(rVec i)) :=
  (rfl)

@[fun_prop]
theorem measurable_testSample {n : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] :
    Measurable (fun zr : (Fin n → 𝒵 × 𝒵) × (Fin n → Bool) ↦ testSample zr.1 zr.2) := by
  rw [measurable_pi_iff]
  intro i
  simp_rw [testSample_def]
  have h_pair : Measurable (fun zr : (Fin n → 𝒵 × 𝒵) × (Fin n → Bool) ↦ (zr.1 i, !(zr.2 i))) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_of_finite (f := Bool.not)).comp ((measurable_pi_apply i).comp measurable_snd))
  exact measurable_pickPair.comp h_pair

/-- Algebraic Rademacher sign identity equating `rademacherSign b * (loss w p.1 - loss w p.2)` to
the test-minus-train loss difference `loss w (pickPair p (!b)) - loss w (pickPair p b)`. -/
theorem rademacherSign_mul_loss_sub {𝒵 𝒲 : Type*} (loss : 𝒲 → 𝒵 → ℝ)
    (w : 𝒲) (p : 𝒵 × 𝒵) (b : Bool) :
    rademacherSign b * (loss w p.1 - loss w p.2) =
      loss w (pickPair p (!b)) - loss w (pickPair p b) := by
  cases b <;> simp [rademacherSign, pickPair]

end RademacherAndSelection

section SupersampleLaw

/-- The joint distribution of the i.i.d. $2 \times n$ supersample table `zTable` and the
independent uniform Rademacher selector vector `rVec`. -/
noncomputable def supersampleBaseLaw {𝒵 : Type*} [MeasurableSpace 𝒵]
    (ξ : Measure 𝒵) (n : ℕ) : Measure ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) :=
  (Measure.pi fun _ : Fin n ↦ ξ.prod ξ).prod (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure)

/-- Definitional unfolding of `supersampleBaseLaw`. -/
theorem supersampleBaseLaw_def {𝒵 : Type*} [MeasurableSpace 𝒵]
    (ξ : Measure 𝒵) (n : ℕ) :
    supersampleBaseLaw ξ n =
      (Measure.pi fun _ : Fin n ↦ ξ.prod ξ).prod
        (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure) :=
  (rfl)

/-- `supersampleBaseLaw ξ n` is a probability measure whenever `ξ` is a probability measure. -/
theorem isProbabilityMeasure_supersampleBaseLaw {𝒵 : Type*} [MeasurableSpace 𝒵]
    (ξ : Measure 𝒵) [IsProbabilityMeasure ξ] (n : ℕ) :
    IsProbabilityMeasure (supersampleBaseLaw ξ n) := by
  rw [supersampleBaseLaw_def]
  infer_instance

/-- `IsProbabilityMeasure` instance for `supersampleBaseLaw ξ n`. -/
instance instIsProbabilityMeasureSupersampleBaseLaw {𝒵 : Type*} [MeasurableSpace 𝒵]
    (ξ : Measure 𝒵) [IsProbabilityMeasure ξ] (n : ℕ) :
    IsProbabilityMeasure (supersampleBaseLaw ξ n) :=
  isProbabilityMeasure_supersampleBaseLaw ξ n

/-- The joint distribution of `((zTable, rVec), w)` where `(zTable, rVec)` follows
`supersampleBaseLaw ξ n` and `w` is drawn from `alg` evaluated on `trainSample zTable rVec`. -/
noncomputable def supersampleLaw {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
    (ξ : Measure 𝒵) (alg : Kernel (Fin n → 𝒵) 𝒲) :
    Measure (((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲) :=
  supersampleBaseLaw ξ n ⊗ₘ alg.comap (fun zr ↦ trainSample zr.1 zr.2) measurable_trainSample

/-- Definitional unfolding of `supersampleLaw`. -/
theorem supersampleLaw_def {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
    (ξ : Measure 𝒵) (alg : Kernel (Fin n → 𝒵) 𝒲) :
    supersampleLaw ξ alg =
      supersampleBaseLaw ξ n ⊗ₘ
        alg.comap (fun zr ↦ trainSample zr.1 zr.2) measurable_trainSample :=
  (rfl)

/-- `supersampleLaw ξ alg` is a probability measure whenever `ξ` is a probability measure and `alg`
is a Markov kernel. -/
theorem isProbabilityMeasure_supersampleLaw {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] :
    IsProbabilityMeasure (supersampleLaw ξ alg) := by
  rw [supersampleLaw_def]
  infer_instance

/-- `IsProbabilityMeasure` instance for `supersampleLaw ξ alg`. -/
instance instIsProbabilityMeasureSupersampleLaw {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] :
    IsProbabilityMeasure (supersampleLaw ξ alg) :=
  isProbabilityMeasure_supersampleLaw ξ alg

/-- Measurable equivalence splitting `((zTable, rVec))` into
`(trainSample zTable rVec, testSample zTable rVec, rVec)`. -/
def supersampleSplitEquiv (𝒵 : Type*) [MeasurableSpace 𝒵] (n : ℕ) :
    ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) ≃ᵐ
      ((Fin n → 𝒵) × (Fin n → 𝒵) × (Fin n → Bool)) where
  toFun p := (trainSample p.1 p.2, testSample p.1 p.2, p.2)
  invFun q := (fun i ↦ if q.2.2 i then (q.2.1 i, q.1 i) else (q.1 i, q.2.1 i), q.2.2)
  left_inv p := by
    rcases p with ⟨zTable, rVec⟩
    ext i <;> by_cases h : rVec i = true <;> simp [trainSample, testSample, pickPair, h]
  right_inv q := by
    rcases q with ⟨zTrain, zTest, rVec⟩
    ext i <;> by_cases h : rVec i = true <;> simp [trainSample, testSample, pickPair, h]
  measurable_toFun :=
    measurable_trainSample.prodMk (measurable_testSample.prodMk measurable_snd)
  measurable_invFun := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun i ↦ ?_) (measurable_snd.comp measurable_snd)
    have hcond : MeasurableSet {q : (Fin n → 𝒵) × (Fin n → 𝒵) × (Fin n → Bool) | q.2.2 i = true} :=
      measurableSet_eq_fun ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
        measurable_const
    exact Measurable.ite hcond
      (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply i).comp measurable_fst))
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))

@[simp]
theorem supersampleSplitEquiv_apply {𝒵 : Type*} [MeasurableSpace 𝒵] {n : ℕ}
    (p : (Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) :
    supersampleSplitEquiv 𝒵 n p = (trainSample p.1 p.2, testSample p.1 p.2, p.2) :=
  (rfl)

@[simp]
theorem supersampleSplitEquiv_symm_apply {𝒵 : Type*} [MeasurableSpace 𝒵] {n : ℕ}
    (q : (Fin n → 𝒵) × (Fin n → 𝒵) × (Fin n → Bool)) :
    (supersampleSplitEquiv 𝒵 n).symm q =
      (fun i ↦ if q.2.2 i then (q.2.1 i, q.1 i) else (q.1 i, q.2.1 i), q.2.2) :=
  (rfl)

/-- `supersampleSplitEquiv 𝒵 n` pushes `supersampleBaseLaw ξ n` forward to the product of two
independent copies of `Measure.pi fun _ ↦ ξ` and the Rademacher selector law. -/
theorem measurePreserving_supersampleSplitEquiv {𝒵 : Type*} [MeasurableSpace 𝒵]
    (ξ : Measure 𝒵) [IsProbabilityMeasure ξ] (n : ℕ) :
    MeasurePreserving (supersampleSplitEquiv 𝒵 n) (supersampleBaseLaw ξ n)
      ((Measure.pi fun _ : Fin n ↦ ξ).prod
        ((Measure.pi fun _ : Fin n ↦ ξ).prod (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure))) := by
  let μZ : Measure (Fin n → 𝒵) := Measure.pi fun _ : Fin n ↦ ξ
  let μZZ : Measure (Fin n → 𝒵 × 𝒵) := Measure.pi fun _ : Fin n ↦ ξ.prod ξ
  let μR : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ uniformBoolMeasure
  let swapStep : (Fin n → 𝒵 × 𝒵) × (Fin n → Bool) → (Fin n → Bool) × (Fin n → 𝒵 × 𝒵) :=
    Prod.swap
  let flipByR : (Fin n → Bool) → (Fin n → 𝒵 × 𝒵) → (Fin n → 𝒵 × 𝒵) :=
    fun r zTable i ↦ if r i then (zTable i).swap else zTable i
  have h_flip_meas : Measurable (Function.uncurry flipByR) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have hcond : MeasurableSet {q : (Fin n → Bool) × (Fin n → 𝒵 × 𝒵) | q.1 i = true} :=
      measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_const
    exact Measurable.ite hcond
      (measurable_swap.comp ((measurable_pi_apply i).comp measurable_snd))
      ((measurable_pi_apply i).comp measurable_snd)
  have h_flip_mp : ∀ r : Fin n → Bool, MeasurePreserving (flipByR r) μZZ μZZ := by
    intro r
    have h_eq : flipByR r = fun a i ↦ (if r i then Prod.swap else id) (a i) := by
      ext a i <;> cases hr : r i <;> simp [flipByR, hr]
    rw [h_eq]
    refine MeasureTheory.measurePreserving_pi (fun _ ↦ ξ.prod ξ) (fun _ ↦ ξ.prod ξ) fun i ↦ ?_
    cases r i
    · exact MeasurePreserving.id (ξ.prod ξ)
    · exact Measure.measurePreserving_swap
  have h1 : MeasurePreserving swapStep (supersampleBaseLaw ξ n) (μR.prod μZZ) := by
    rw [supersampleBaseLaw_def]
    exact Measure.measurePreserving_swap
  have h2 : MeasurePreserving (fun p : (Fin n → Bool) × (Fin n → 𝒵 × 𝒵) ↦ (p.1, flipByR p.1 p.2))
      (μR.prod μZZ) (μR.prod μZZ) :=
    (MeasurePreserving.id μR).skew_product h_flip_meas
      (Filter.Eventually.of_forall fun r ↦ (h_flip_mp r).map_eq)
  have h3 : MeasurePreserving
      (Prod.map id (MeasurableEquiv.arrowProdEquivProdArrow 𝒵 𝒵 (Fin n)))
      (μR.prod μZZ) (μR.prod (μZ.prod μZ)) :=
    (MeasurePreserving.id μR).prod
      (measurePreserving_arrowProdEquivProdArrow 𝒵 𝒵 (Fin n) (fun _ ↦ ξ) (fun _ ↦ ξ))
  have h4 : MeasurePreserving
      (MeasurableEquiv.prodAssoc ∘ Prod.swap)
      (μR.prod (μZ.prod μZ)) (μZ.prod (μZ.prod μR)) :=
    (measurePreserving_prodAssoc μZ μZ μR).comp Measure.measurePreserving_swap
  have hcomp : ((MeasurableEquiv.prodAssoc ∘ Prod.swap) ∘
      (Prod.map id (MeasurableEquiv.arrowProdEquivProdArrow 𝒵 𝒵 (Fin n))) ∘
      (fun p : (Fin n → Bool) × (Fin n → 𝒵 × 𝒵) ↦ (p.1, flipByR p.1 p.2)) ∘ swapStep) =
      supersampleSplitEquiv 𝒵 n := by
    ext ⟨zTable, rVec⟩ i <;> by_cases h : rVec i = true <;>
      simp [swapStep, flipByR, trainSample, testSample, pickPair,
        MeasurableEquiv.arrowProdEquivProdArrow, MeasurableEquiv.prodAssoc, h]
  rw [← hcomp]
  exact h4.comp (h3.comp (h2.comp h1))

/-- Pushing `supersampleLaw ξ alg` forward along the split
`p ↦ ((trainSample p.1.1 p.1.2, p.2), (testSample p.1.1 p.1.2, p.1.2))` yields the product of
`jointSampleLaw ξ alg` with the independent test-sample and Rademacher law. -/
theorem measurePreserving_supersampleLaw_split {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] :
    MeasurePreserving
      (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
        ((trainSample p.1.1 p.1.2, p.2), (testSample p.1.1 p.1.2, p.1.2)))
      (supersampleLaw ξ alg)
      ((jointSampleLaw ξ alg).prod
        ((Measure.pi fun _ : Fin n ↦ ξ).prod (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure))) := by
  let μZ : Measure (Fin n → 𝒵) := Measure.pi fun _ : Fin n ↦ ξ
  let μR : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ uniformBoolMeasure
  let R : Measure ((Fin n → 𝒵) × (Fin n → Bool)) := μZ.prod μR
  let splitMap : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 →
      ((Fin n → 𝒵) × 𝒲) × ((Fin n → 𝒵) × (Fin n → Bool)) :=
    fun p ↦ ((trainSample p.1.1 p.1.2, p.2), (testSample p.1.1 p.1.2, p.1.2))
  have hsplit_meas : Measurable splitMap :=
    ((measurable_trainSample.comp measurable_fst).prodMk measurable_snd).prodMk
      ((measurable_testSample.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_fst))
  refine ⟨hsplit_meas, ?_⟩
  let e := supersampleSplitEquiv 𝒵 n
  let swap23 : ((Fin n → 𝒵) × ((Fin n → 𝒵) × (Fin n → Bool))) × 𝒲 →
      ((Fin n → 𝒵) × 𝒲) × ((Fin n → 𝒵) × (Fin n → Bool)) :=
    fun q ↦ ((q.1.1, q.2), q.1.2)
  have hswap23_meas : Measurable swap23 :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  let fstSplit : (Fin n → 𝒵) × ((Fin n → 𝒵) × (Fin n → Bool)) → (Fin n → 𝒵) := Prod.fst
  have hfstSplit_meas : Measurable fstSplit := measurable_fst
  let κ' : Kernel ((Fin n → 𝒵) × ((Fin n → 𝒵) × (Fin n → Bool))) 𝒲 :=
    alg.comap fstSplit hfstSplit_meas
  have hsplit_eq : splitMap = swap23 ∘ Prod.map e id := by
    ext p <;> rfl
  have hmap_e : (supersampleLaw ξ alg).map (Prod.map e id) = (μZ.prod R) ⊗ₘ κ' := by
    ext s hs
    rw [supersampleLaw_def, Measure.map_apply (e.measurable.prodMap measurable_id) hs,
      Measure.compProd_apply (hs.preimage (e.measurable.prodMap measurable_id)),
      Measure.compProd_apply hs]
    have he := measurePreserving_supersampleSplitEquiv ξ n
    rw [← he.lintegral_comp (Kernel.measurable_kernel_prodMk_left hs)]
    refine lintegral_congr fun zr ↦ ?_
    have hpre : Prod.mk zr ⁻¹' (Prod.map e id ⁻¹' s) = Prod.mk (e zr) ⁻¹' s := by
      ext w; rfl
    have hker : (alg.comap (fun p ↦ trainSample p.1 p.2) measurable_trainSample) zr =
        κ' (e zr) := rfl
    rw [hpre, hker]
  change Measure.map splitMap (supersampleLaw ξ alg) = (jointSampleLaw ξ alg).prod R
  rw [hsplit_eq, ← Measure.map_map hswap23_meas (e.measurable.prodMap measurable_id), hmap_e]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hswap23_meas (hs.prod ht),
    Measure.compProd_apply ((hs.prod ht).preimage hswap23_meas)]
  have h_integrand : ∀ q : (Fin n → 𝒵) × ((Fin n → 𝒵) × (Fin n → Bool)),
      κ' q (Prod.mk q ⁻¹' (swap23 ⁻¹' (s ×ˢ t))) =
        alg q.1 (Prod.mk q.1 ⁻¹' s) * t.indicator (fun _ ↦ 1) q.2 := by
    rintro ⟨zTrain, u⟩
    by_cases hu : u ∈ t
    · simp only [Set.indicator_of_mem hu, mul_one, κ', ProbabilityTheory.Kernel.comap_apply,
        fstSplit]
      congr 1
      ext w
      simp [swap23, hu]
    · simp only [Set.indicator_of_notMem hu, mul_zero]
      have hempty : Prod.mk (zTrain, u) ⁻¹' (swap23 ⁻¹' (s ×ˢ t)) = ∅ := by
        ext w
        simp [swap23, hu]
      rw [hempty, measure_empty]
  simp_rw [h_integrand]
  have hf_meas : Measurable (fun q : (Fin n → 𝒵) × ((Fin n → 𝒵) × (Fin n → Bool)) ↦
      alg q.1 (Prod.mk q.1 ⁻¹' s) * t.indicator (fun _ ↦ 1) q.2) :=
    ((Kernel.measurable_kernel_prodMk_left hs).comp measurable_fst).mul
      ((measurable_const.indicator ht).comp measurable_snd)
  rw [lintegral_prod _ hf_meas.aemeasurable]
  have h_inner : ∀ a : Fin n → 𝒵,
      ∫⁻ b : (Fin n → 𝒵) × (Fin n → Bool),
        alg a (Prod.mk a ⁻¹' s) * t.indicator (fun _ ↦ 1) b ∂R =
        alg a (Prod.mk a ⁻¹' s) * R t := fun a ↦ by
    rw [lintegral_const_mul _ (measurable_const.indicator ht), lintegral_indicator ht,
      lintegral_const, Measure.restrict_apply_univ, one_mul]
  simp_rw [h_inner]
  rw [lintegral_mul_const _ (Kernel.measurable_kernel_prodMk_left hs),
    jointSampleLaw_def, Measure.compProd_apply hs]

/-- Under `supersampleLaw ξ alg`, the pair `(trainSample zTable rVec, W)` is distributed as
`jointSampleLaw ξ alg`. -/
theorem map_trainSample_W_supersampleLaw {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] :
    (supersampleLaw ξ alg).map (fun p ↦ (trainSample p.1.1 p.1.2, p.2)) =
      jointSampleLaw ξ alg :=
  (measurePreserving_fst.comp (measurePreserving_supersampleLaw_split ξ alg)).map_eq

/-- Under `supersampleLaw ξ alg`, the pair `(testSample zTable rVec, W)` is distributed as
`decoupledSampleLaw ξ alg`. -/
theorem map_testSample_W_supersampleLaw {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] :
    (supersampleLaw ξ alg).map (fun p ↦ (testSample p.1.1 p.1.2, p.2)) =
      decoupledSampleLaw ξ alg := by
  have hmp1 := measurePreserving_supersampleLaw_split ξ alg
  have hmp2 : MeasurePreserving
      (fun q : ((Fin n → 𝒵) × 𝒲) × ((Fin n → 𝒵) × (Fin n → Bool)) ↦ (q.2.1, q.1.2))
      ((jointSampleLaw ξ alg).prod
        ((Measure.pi fun _ : Fin n ↦ ξ).prod (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure)))
      (decoupledSampleLaw ξ alg) := by
    rw [decoupledSampleLaw_def, ← snd_jointSampleLaw ξ alg]
    have h_fst_test : MeasurePreserving
        (fun u : (Fin n → 𝒵) × (Fin n → Bool) ↦ u.1)
        ((Measure.pi fun _ : Fin n ↦ ξ).prod (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure))
        (Measure.pi fun _ : Fin n ↦ ξ) := measurePreserving_fst
    have h_snd_w : MeasurePreserving
        (fun q : (Fin n → 𝒵) × 𝒲 ↦ q.2)
        (jointSampleLaw ξ alg) (jointSampleLaw ξ alg).snd := ⟨measurable_snd, rfl⟩
    exact Measure.measurePreserving_swap.comp (h_snd_w.prod h_fst_test)
  exact (hmp2.comp hmp1).map_eq

/-- Under `supersampleLaw ξ alg`, the coordinate training pair `(trainSample zTable rVec i, W)`
has the same law as `(p.1 i, p.2)` under `jointSampleLaw ξ alg`. -/
theorem map_trainSample_i_W_supersampleLaw {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (i : Fin n) :
    (supersampleLaw ξ alg).map (fun p ↦ (trainSample p.1.1 p.1.2 i, p.2)) =
      (jointSampleLaw ξ alg).map (fun p ↦ (p.1 i, p.2)) := by
  have hmeas : Measurable (Prod.map (Function.eval i : (Fin n → 𝒵) → 𝒵) (id : 𝒲 → 𝒲)) :=
    (measurable_pi_apply i).prodMap measurable_id
  have h_tr : Measurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
      (trainSample p.1.1 p.1.2, p.2)) :=
    (measurable_trainSample.comp measurable_fst).prodMk measurable_snd
  have hcomp : (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
      (trainSample p.1.1 p.1.2 i, p.2)) =
      Prod.map (Function.eval i) id ∘ (fun p ↦ (trainSample p.1.1 p.1.2, p.2)) := rfl
  rw [hcomp, ← Measure.map_map hmeas h_tr, map_trainSample_W_supersampleLaw]
  rfl

/-- Under `supersampleLaw ξ alg`, the coordinate test pair `(testSample zTable rVec i, W)` is
distributed as `ξ.prod (alg ∘ₘ Measure.pi fun _ ↦ ξ)`. -/
theorem map_testSample_i_W_supersampleLaw {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (i : Fin n) :
    (supersampleLaw ξ alg).map (fun p ↦ (testSample p.1.1 p.1.2 i, p.2)) =
      ξ.prod (alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ) := by
  have hmeas : Measurable (Prod.map (Function.eval i : (Fin n → 𝒵) → 𝒵) (id : 𝒲 → 𝒲)) :=
    (measurable_pi_apply i).prodMap measurable_id
  have h_te : Measurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
      (testSample p.1.1 p.1.2, p.2)) :=
    (measurable_testSample.comp measurable_fst).prodMk measurable_snd
  have hcomp : (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
      (testSample p.1.1 p.1.2 i, p.2)) =
      Prod.map (Function.eval i) id ∘ (fun p ↦ (testSample p.1.1 p.1.2, p.2)) := rfl
  rw [hcomp, ← Measure.map_map hmeas h_te, map_testSample_W_supersampleLaw]
  exact (measurePreserving_decoupled_eval_prod_snd ξ alg i).map_eq

private lemma map_supersample_base {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] :
    (supersampleLaw ξ alg).map Prod.fst = supersampleBaseLaw ξ n := by
  rw [← Measure.fst, supersampleLaw_def, Measure.fst_compProd]

/-- Under `supersampleLaw ξ alg`, the output parameter `W` is distributed as
`alg ∘ₘ Measure.pi fun _ ↦ ξ`. -/
theorem map_supersample_W {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] :
    (supersampleLaw ξ alg).map (fun p ↦ p.2) = alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ := by
  have h_tr : Measurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
      (trainSample p.1.1 p.1.2, p.2)) :=
    (measurable_trainSample.comp measurable_fst).prodMk measurable_snd
  have hcomp : (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.2) =
      Prod.snd ∘ (fun p ↦ (trainSample p.1.1 p.1.2, p.2)) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd h_tr, map_trainSample_W_supersampleLaw,
    ← Measure.snd, snd_jointSampleLaw]

/-- Under `supersampleLaw ξ alg`, the full Rademacher selector vector `rVec` is distributed as
`Measure.pi fun _ ↦ uniformBoolMeasure`. -/
theorem map_supersample_rVec {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] :
    (supersampleLaw ξ alg).map (fun p ↦ p.1.2) =
      Measure.pi fun _ : Fin n ↦ uniformBoolMeasure := by
  have hcomp : (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.2) =
      Prod.snd ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map measurable_snd measurable_fst, map_supersample_base,
    supersampleBaseLaw_def, ← Measure.snd, Measure.snd_prod]

/-- Under `supersampleLaw ξ alg`, each coordinate Rademacher sign `rVec i` is distributed as
`uniformBoolMeasure`. -/
theorem map_supersample_rVec_eval {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (i : Fin n) :
    (supersampleLaw ξ alg).map (fun p ↦ p.1.2 i) = uniformBoolMeasure := by
  have hmeas : Measurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.2) :=
    measurable_snd.comp measurable_fst
  change Measure.map
      (Function.eval i ∘ (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.2))
      (supersampleLaw ξ alg) = uniformBoolMeasure
  rw [← Measure.map_map (measurable_pi_apply i) hmeas,
    map_supersample_rVec, (measurePreserving_eval (fun _ : Fin n ↦ uniformBoolMeasure) i).map_eq]

/-- Under `supersampleLaw ξ alg`, the full supersample table `zTable` is distributed as
`Measure.pi fun _ ↦ ξ.prod ξ`. -/
theorem map_supersample_zTable {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] :
    (supersampleLaw ξ alg).map (fun p ↦ p.1.1) =
      Measure.pi fun _ : Fin n ↦ ξ.prod ξ := by
  have hcomp : (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.1) =
      Prod.fst ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_fst, map_supersample_base,
    supersampleBaseLaw_def, ← Measure.fst, Measure.fst_prod]

/-- Under `supersampleLaw ξ alg`, each supersample column `zTable i` is distributed as
`ξ.prod ξ`. -/
theorem map_supersample_zTable_eval {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (i : Fin n) :
    (supersampleLaw ξ alg).map (fun p ↦ p.1.1 i) = ξ.prod ξ := by
  have hmeas : Measurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  change Measure.map
      (Function.eval i ∘ (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.1))
      (supersampleLaw ξ alg) = ξ.prod ξ
  rw [← Measure.map_map (measurable_pi_apply i) hmeas,
    map_supersample_zTable, (measurePreserving_eval (fun _ : Fin n ↦ ξ.prod ξ) i).map_eq]

/-- Under `supersampleLaw ξ alg`, the Rademacher selector vector `rVec` is independent of the
supersample table `zTable`. -/
theorem indepFun_supersample_rVec_zTable {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] :
    (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.2) ⟂ᵢ[supersampleLaw ξ alg]
      (fun p ↦ p.1.1) := by
  refine (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_snd.comp measurable_fst).aemeasurable
    (measurable_fst.comp measurable_fst).aemeasurable).mpr ?_
  change Measure.map (Prod.swap ∘ Prod.fst) (supersampleLaw ξ alg) =
    ((supersampleLaw ξ alg).map (fun p ↦ p.1.2)).prod
      ((supersampleLaw ξ alg).map (fun p ↦ p.1.1))
  rw [← Measure.map_map measurable_swap measurable_fst, map_supersample_base,
    supersampleBaseLaw_def, Measure.prod_swap, map_supersample_rVec, map_supersample_zTable]

/-- Under `supersampleLaw ξ alg`, each coordinate Rademacher sign `rVec i` is independent of the
supersample table `zTable`. -/
theorem indepFun_supersample_rVec_eval_zTable {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (i : Fin n) :
    (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.2 i) ⟂ᵢ[supersampleLaw ξ alg]
      (fun p ↦ p.1.1) :=
  (indepFun_supersample_rVec_zTable ξ alg).comp (measurable_pi_apply i) measurable_id

/-- Under `supersampleLaw ξ alg`, each coordinate Rademacher sign `rVec i` is independent of the
corresponding supersample column `zTable i`. -/
theorem indepFun_supersample_rVec_eval_zTable_eval {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (i : Fin n) :
    (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ p.1.2 i) ⟂ᵢ[supersampleLaw ξ alg]
      (fun p ↦ p.1.1 i) :=
  (indepFun_supersample_rVec_eval_zTable ξ alg i).comp measurable_id (measurable_pi_apply i)

/-- Under `supersampleLaw ξ alg`, `(W, trainSample zTable rVec i)` is independent of
`(testSample zTable rVec i, rVec i)`. -/
theorem indepFun_supersample_W_train_eval_test_eval_rVec_eval {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (i : Fin n) :
    (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ (p.2, trainSample p.1.1 p.1.2 i))
      ⟂ᵢ[supersampleLaw ξ alg]
      (fun p ↦ (testSample p.1.1 p.1.2 i, p.1.2 i)) := by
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
  exact hind_split.comp
    (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

end SupersampleLaw

section SupersampleIdentities

/-- Under `supersampleLaw ξ alg`, each signed loss difference
`rademacherSign (p.1.2 i) * (loss p.2 (p.1.1 i).1 - loss p.2 (p.1.1 i).2)` is integrable
whenever coordinate losses are integrable under `jointSampleLaw ξ alg` and
`decoupledSampleLaw ξ alg`. -/
theorem integrable_supersampleLaw_rademacher_mul_loss_sub {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] {loss : 𝒲 → 𝒵 → ℝ} (i : Fin n)
    (h_int_joint : Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (jointSampleLaw ξ alg))
    (h_int_dec : Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg)) :
    Integrable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
      rademacherSign (p.1.2 i) * (loss p.2 (p.1.1 i).1 - loss p.2 (p.1.1 i).2))
      (supersampleLaw ξ alg) := by
  have h_tr_meas : Measurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
      (trainSample p.1.1 p.1.2, p.2)) :=
    (measurable_trainSample.comp measurable_fst).prodMk measurable_snd
  have h_te_meas : Measurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
      (testSample p.1.1 p.1.2, p.2)) :=
    (measurable_testSample.comp measurable_fst).prodMk measurable_snd
  have h_int_tr : Integrable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
      loss p.2 (trainSample p.1.1 p.1.2 i)) (supersampleLaw ξ alg) := by
    rw [← map_trainSample_W_supersampleLaw ξ alg] at h_int_joint
    exact (integrable_map_measure h_int_joint.aestronglyMeasurable
      h_tr_meas.aemeasurable).mp h_int_joint
  have h_int_te : Integrable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
      loss p.2 (testSample p.1.1 p.1.2 i)) (supersampleLaw ξ alg) := by
    rw [← map_testSample_W_supersampleLaw ξ alg] at h_int_dec
    exact (integrable_map_measure h_int_dec.aestronglyMeasurable
      h_te_meas.aemeasurable).mp h_int_dec
  have h_eq : (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
      rademacherSign (p.1.2 i) * (loss p.2 (p.1.1 i).1 - loss p.2 (p.1.1 i).2)) =
      (fun p ↦ loss p.2 (testSample p.1.1 p.1.2 i) - loss p.2 (trainSample p.1.1 p.1.2 i)) := by
    ext p
    exact rademacherSign_mul_loss_sub loss p.2 (p.1.1 i) (p.1.2 i)
  rw [h_eq]
  exact h_int_te.sub h_int_tr

private lemma integral_supersampleLaw_rademacher_mul_loss_sub {n : ℕ} {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] {loss : 𝒲 → 𝒵 → ℝ} (i : Fin n)
    (h_int_joint : Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (jointSampleLaw ξ alg))
    (h_int_dec : Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg)) :
    ∫ p, rademacherSign (p.1.2 i) * (loss p.2 (p.1.1 i).1 - loss p.2 (p.1.1 i).2)
        ∂supersampleLaw ξ alg =
      ∫ p, loss p.2 (p.1 i) ∂decoupledSampleLaw ξ alg -
        ∫ p, loss p.2 (p.1 i) ∂jointSampleLaw ξ alg := by
  have h_tr_meas : Measurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
      (trainSample p.1.1 p.1.2, p.2)) :=
    (measurable_trainSample.comp measurable_fst).prodMk measurable_snd
  have h_te_meas : Measurable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
      (testSample p.1.1 p.1.2, p.2)) :=
    (measurable_testSample.comp measurable_fst).prodMk measurable_snd
  have h_int_tr : Integrable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
      loss p.2 (trainSample p.1.1 p.1.2 i)) (supersampleLaw ξ alg) := by
    rw [← map_trainSample_W_supersampleLaw ξ alg] at h_int_joint
    exact (integrable_map_measure h_int_joint.aestronglyMeasurable
      h_tr_meas.aemeasurable).mp h_int_joint
  have h_int_te : Integrable (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
      loss p.2 (testSample p.1.1 p.1.2 i)) (supersampleLaw ξ alg) := by
    rw [← map_testSample_W_supersampleLaw ξ alg] at h_int_dec
    exact (integrable_map_measure h_int_dec.aestronglyMeasurable
      h_te_meas.aemeasurable).mp h_int_dec
  have h_eq : (fun p : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦
      rademacherSign (p.1.2 i) * (loss p.2 (p.1.1 i).1 - loss p.2 (p.1.1 i).2)) =
      (fun p ↦ loss p.2 (testSample p.1.1 p.1.2 i) - loss p.2 (trainSample p.1.1 p.1.2 i)) := by
    ext p
    exact rademacherSign_mul_loss_sub loss p.2 (p.1.1 i) (p.1.2 i)
  have h_te_int : ∫ p, loss p.2 (testSample p.1.1 p.1.2 i) ∂supersampleLaw ξ alg =
      ∫ p, loss p.2 (p.1 i) ∂decoupledSampleLaw ξ alg := by
    rw [← map_testSample_W_supersampleLaw ξ alg,
      integral_map h_te_meas.aemeasurable
        (map_testSample_W_supersampleLaw ξ alg ▸ h_int_dec.aestronglyMeasurable)]
  have h_tr_int : ∫ p, loss p.2 (trainSample p.1.1 p.1.2 i) ∂supersampleLaw ξ alg =
      ∫ p, loss p.2 (p.1 i) ∂jointSampleLaw ξ alg := by
    rw [← map_trainSample_W_supersampleLaw ξ alg,
      integral_map h_tr_meas.aemeasurable
        (map_trainSample_W_supersampleLaw ξ alg ▸ h_int_joint.aestronglyMeasurable)]
  rw [h_eq, integral_sub h_int_te h_int_tr, h_te_int, h_tr_int]

/-- **Unconditioned coordinatewise supersample representation of expected generalization error**:
`gen(ξ, P_{W|Z_{[n]}}) = n⁻¹ * ∑ i, E[R_i (ℓ(W, Z_i^-) - ℓ(W, Z_i^+))]`. -/
theorem expectedGenError_eq_avg_supersample {n : ℕ} [NeZero n] {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (loss : 𝒲 → 𝒵 → ℝ)
    (h_meas : AEStronglyMeasurable (Function.uncurry loss)
      ((alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ).prod ξ))
    (h_int_joint : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (jointSampleLaw ξ alg))
    (h_int_dec : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg)) :
    expectedGenError ξ alg loss =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ∫ p, rademacherSign (p.1.2 i) * (loss p.2 (p.1.1 i).1 - loss p.2 (p.1.1 i).2)
          ∂supersampleLaw ξ alg := by
  rw [expectedGenError_eq_avg_ind ξ alg loss h_meas h_int_joint h_int_dec]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (integral_supersampleLaw_rademacher_mul_loss_sub ξ alg i
    (h_int_joint i) (h_int_dec i)).symm

/-- **Unconditioned supersample representation of expected generalization error**:
`gen(ξ, P_{W|Z_{[n]}}) = E[n⁻¹ * ∑ i, R_i (ℓ(W, Z_i^-) - ℓ(W, Z_i^+))]`. -/
theorem expectedGenError_eq_supersample {n : ℕ} [NeZero n] {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (loss : 𝒲 → 𝒵 → ℝ)
    (h_meas : AEStronglyMeasurable (Function.uncurry loss)
      ((alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ).prod ξ))
    (h_int_joint : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (jointSampleLaw ξ alg))
    (h_int_dec : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg)) :
    expectedGenError ξ alg loss =
      ∫ p, (n : ℝ)⁻¹ * ∑ i : Fin n,
        rademacherSign (p.1.2 i) * (loss p.2 (p.1.1 i).1 - loss p.2 (p.1.1 i).2)
          ∂supersampleLaw ξ alg := by
  rw [expectedGenError_eq_avg_supersample ξ alg loss h_meas h_int_joint h_int_dec,
    ← integral_finsetSum Finset.univ
      (fun i _ ↦ integrable_supersampleLaw_rademacher_mul_loss_sub ξ alg i
        (h_int_joint i) (h_int_dec i)),
    ← integral_const_mul]

/-- **Conditioned supersample representation of expected generalization error**:
`gen(ξ, P_{W|Z_{[n]}}) = E[E[n⁻¹ * ∑ i, R_i (ℓ(W, Z_i^-) - ℓ(W, Z_i^+)) | Z_{[n]}^±]]`. -/
theorem expectedGenError_eq_supersample_cond {n : ℕ} [NeZero n] {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (loss : 𝒲 → 𝒵 → ℝ)
    (h_meas : AEStronglyMeasurable (Function.uncurry loss)
      ((alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ).prod ξ))
    (h_int_joint : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (jointSampleLaw ξ alg))
    (h_int_dec : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg)) :
    expectedGenError ξ alg loss =
      ∫ p, ((supersampleLaw ξ alg)[fun q ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        rademacherSign (q.1.2 i) * (loss q.2 (q.1.1 i).1 - loss q.2 (q.1.1 i).2) |
          MeasurableSpace.comap (fun q ↦ q.1.1) inferInstance]) p
        ∂supersampleLaw ξ alg := by
  have hm : MeasurableSpace.comap
      (fun q : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ q.1.1) inferInstance ≤
      (inferInstance : MeasurableSpace (((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲)) :=
    (measurable_fst.comp measurable_fst).comap_le
  rw [integral_condExp (E := ℝ) (μ := supersampleLaw ξ alg) hm]
  exact expectedGenError_eq_supersample ξ alg loss h_meas h_int_joint h_int_dec

/-- **Individually conditioned supersample representation of expected generalization error**:
`gen(ξ, P_{W|Z_{[n]}}) = n⁻¹ * ∑ i, E[E[R_i (ℓ(W, Z_i^-) - ℓ(W, Z_i^+)) | Z_i^±]]`. -/
theorem expectedGenError_eq_avg_supersample_cond {n : ℕ} [NeZero n] {𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] (ξ : Measure 𝒵) [IsProbabilityMeasure ξ]
    (alg : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel alg] (loss : 𝒲 → 𝒵 → ℝ)
    (h_meas : AEStronglyMeasurable (Function.uncurry loss)
      ((alg ∘ₘ Measure.pi fun _ : Fin n ↦ ξ).prod ξ))
    (h_int_joint : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (jointSampleLaw ξ alg))
    (h_int_dec : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 ↦ loss p.2 (p.1 i))
      (decoupledSampleLaw ξ alg)) :
    expectedGenError ξ alg loss =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ∫ p, ((supersampleLaw ξ alg)[fun q ↦
          rademacherSign (q.1.2 i) * (loss q.2 (q.1.1 i).1 - loss q.2 (q.1.1 i).2) |
            MeasurableSpace.comap (fun q ↦ q.1.1 i) inferInstance]) p
          ∂supersampleLaw ξ alg := by
  rw [expectedGenError_eq_avg_supersample ξ alg loss h_meas h_int_joint h_int_dec]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm : MeasurableSpace.comap
      (fun q : ((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲 ↦ q.1.1 i) inferInstance ≤
      (inferInstance : MeasurableSpace (((Fin n → 𝒵 × 𝒵) × (Fin n → Bool)) × 𝒲)) :=
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).comap_le
  exact (integral_condExp (E := ℝ) (μ := supersampleLaw ξ alg) hm).symm

end SupersampleIdentities

end Papers.arxiv_2012_09922
