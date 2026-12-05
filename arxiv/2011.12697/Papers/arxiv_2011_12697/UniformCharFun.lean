module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katerina Papagiannouli, "A Lepskiĭ-type
   stopping rule for the covariance estimation of multi-dimensional Lévy processes",
   arXiv:2011.12697, https://arxiv.org/abs/2011.12697. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12697.Defs
public import Papers.arxiv_2011_12697.Concentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Uniform Empirical Characteristic Bounds, Favorable Events, and Quasi-Monotonicity

Section 2 (`L234-319`) results for Katerina Papagiannouli, *A Lepskiĭ-type stopping rule for the
covariance estimation of multi-dimensional Lévy processes* (`arXiv:2011.12697`): countable
Talagrand bound, anti-diagonal empirical characteristic bound, uniform diagonal/anti-diagonal
deviation bounds and counterexample to unrestricted `β > 0`, and favorable events
(`\label{set}`). Quasi-monotonicity remarks (`\label{quasimonoton}`) live in
`Papers/arxiv-2011.12697/OracleStart.lean`, and Section 2.1 truncated reciprocal bounds live in
`NeumannLemma.lean`, `TruncatedCharFun.lean`, and `TruncatedMoment.lean`.

## Main declarations

* `lemma_countable`, `thm_ecf_bound_antiDiag`.
* `lemma_uniform_literal_counterexample`, `lemma_uniform_diag`, `lemma_uniform_antiDiag`.
* `favorableEventDiag`, `favorableEventAntiDiag`, `measurableSet_favorableEventDiag`,
  `measurableSet_favorableEventAntiDiag`, `lemma_set`, `lemma_set_inter`.

## Source correspondence & errata

* `EstimationAdaptiveLep.tex`: Section 2, Lemmas `\label{countable}`, `\label{uniform}`, and
  `\label{set}` (`\label{quasimonoton}` examples/counterexample live in `OracleStart.lean`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2011_12697

/-! ### 1. Countable Talagrand Inequality and Anti-Diagonal Characteristic Bound -/

private lemma integral_norm_sub_mean_sq_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℂ} (hf_meas : Measurable f) (hf_bdd : ∀ ω, ‖f ω‖ ≤ 1) :
    ∫ ω, ‖f ω - ∫ ω', f ω' ∂μ‖ ^ 2 ∂μ ≤ 1 := by
  let m : ℂ := ∫ ω', f ω' ∂μ
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ hf_bdd)
  have hre_int : Integrable (fun ω ↦ (f ω).re) μ := Complex.reCLM.integrable_comp hf_int
  have him_int : Integrable (fun ω ↦ (f ω).im) μ := Complex.imCLM.integrable_comp hf_int
  have hre_sq : Integrable (fun ω ↦ (f ω).re ^ 2) μ :=
    Integrable.of_bound
      ((Complex.continuous_re.measurable.comp hf_meas).pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _)
          ((Complex.abs_re_le_norm (f ω)).trans (hf_bdd ω)) 2).trans_eq (one_pow 2))
  have him_sq : Integrable (fun ω ↦ (f ω).im ^ 2) μ :=
    Integrable.of_bound
      ((Complex.continuous_im.measurable.comp hf_meas).pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _)
          ((Complex.abs_im_le_norm (f ω)).trans (hf_bdd ω)) 2).trans_eq (one_pow 2))
  have hm_re : ∫ ω, (f ω).re ∂μ = m.re := by
    change ∫ ω, Complex.reCLM (f ω) ∂μ = Complex.reCLM m
    exact Complex.reCLM.integral_comp_comm hf_int
  have hm_im : ∫ ω, (f ω).im ∂μ = m.im := by
    change ∫ ω, Complex.imCLM (f ω) ∂μ = Complex.imCLM m
    exact Complex.imCLM.integral_comp_comm hf_int
  have hre_var : ∫ ω, ((f ω).re - m.re) ^ 2 ∂μ ≤ ∫ ω, (f ω).re ^ 2 ∂μ := by
    have hsub_int : Integrable (fun ω ↦ (f ω).re ^ 2 - (2 * m.re) * (f ω).re) μ :=
      hre_sq.sub (hre_int.const_mul _)
    have hexp : (fun ω ↦ ((f ω).re - m.re) ^ 2) =
        fun ω ↦ (f ω).re ^ 2 - (2 * m.re) * (f ω).re + m.re ^ 2 := by ext ω; ring
    rw [hexp, integral_add hsub_int (integrable_const _), integral_sub hre_sq (hre_int.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, hm_re]
    nlinarith [sq_nonneg m.re]
  have him_var : ∫ ω, ((f ω).im - m.im) ^ 2 ∂μ ≤ ∫ ω, (f ω).im ^ 2 ∂μ := by
    have hsub_int : Integrable (fun ω ↦ (f ω).im ^ 2 - (2 * m.im) * (f ω).im) μ :=
      him_sq.sub (him_int.const_mul _)
    have hexp : (fun ω ↦ ((f ω).im - m.im) ^ 2) =
        fun ω ↦ (f ω).im ^ 2 - (2 * m.im) * (f ω).im + m.im ^ 2 := by ext ω; ring
    rw [hexp, integral_add hsub_int (integrable_const _), integral_sub him_sq (him_int.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, hm_im]
    nlinarith [sq_nonneg m.im]
  have hre_var_int : Integrable (fun ω ↦ ((f ω).re - m.re) ^ 2) μ := by
    have hexp : (fun ω ↦ ((f ω).re - m.re) ^ 2) =
        fun ω ↦ (f ω).re ^ 2 - (2 * m.re) * (f ω).re + m.re ^ 2 := by ext ω; ring
    rw [hexp]
    exact (hre_sq.sub (hre_int.const_mul _)).add (integrable_const _)
  have him_var_int : Integrable (fun ω ↦ ((f ω).im - m.im) ^ 2) μ := by
    have hexp : (fun ω ↦ ((f ω).im - m.im) ^ 2) =
        fun ω ↦ (f ω).im ^ 2 - (2 * m.im) * (f ω).im + m.im ^ 2 := by ext ω; ring
    rw [hexp]
    exact (him_sq.sub (him_int.const_mul _)).add (integrable_const _)
  have h_norm_sq : (fun ω ↦ ‖f ω - m‖ ^ 2) =
      fun ω ↦ ((f ω).re - m.re) ^ 2 + ((f ω).im - m.im) ^ 2 := by
    ext ω; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      sq, sq]
  have h_f_sq : (fun ω ↦ (f ω).re ^ 2 + (f ω).im ^ 2) = fun ω ↦ ‖f ω‖ ^ 2 := by
    ext ω; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have h_norm_sq_int : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
    Integrable.of_bound (hf_meas.norm.pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hf_bdd ω) 2).trans_eq (one_pow 2))
  calc ∫ ω, ‖f ω - m‖ ^ 2 ∂μ
      = (∫ ω, ((f ω).re - m.re) ^ 2 ∂μ) + (∫ ω, ((f ω).im - m.im) ^ 2 ∂μ) := by
        rw [h_norm_sq, integral_add hre_var_int him_var_int]
    _ ≤ (∫ ω, (f ω).re ^ 2 ∂μ) + (∫ ω, (f ω).im ^ 2 ∂μ) := add_le_add hre_var him_var
    _ = ∫ ω, ‖f ω‖ ^ 2 ∂μ := by rw [← integral_add hre_sq him_sq, h_f_sq]
    _ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
        integral_mono h_norm_sq_int (integrable_const _) fun ω ↦
          (pow_le_pow_left₀ (norm_nonneg _) (hf_bdd ω) 2).trans_eq (one_pow 2)
    _ = 1 := by simp

/-- Countable complex Talagrand concentration inequality for the empirical characteristic function
(Lemma `\label{countable}`), with explicit constants `c₁ = 32` and
`c₂(ε) = 8 * (2.5 + 32 / ε)`. -/
theorem lemma_countable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] [Nonempty ι]
    {μ : Measure Ω} {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀]
    {n : ℕ} (hn : 1 ≤ n) {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)}
    (hY_indep : iIndepFun Y μ) (hY_law : ∀ j, HasLaw (Y j) μ₀ μ)
    (u : ι → EuclideanSpace ℝ (Fin 2)) {ε k : ℝ} (hε : 0 < ε) (hk : 0 < k) :
    let Z : Ω → ℝ := fun ω ↦
      ⨆ j : ι, ‖empiricalCharFun2D (fun i ↦ Y i ω) (u j) - charFun μ₀ (u j)‖
    μ.real {ω | (1 + ε) * ∫ ω', Z ω' ∂μ + k ≤ Z ω} ≤
      2 * Real.exp (-(n : ℝ) * min (k ^ 2 / 32) (k / (8 * (2.5 + 32 / ε)))) := by
  intro Z
  let πμ₀ : Measure (Fin n → EuclideanSpace ℝ (Fin 2)) := Measure.pi (fun _ : Fin n ↦ μ₀)
  let Φ : Ω → Fin n → EuclideanSpace ℝ (Fin 2) := fun ω i ↦ Y i ω
  have hΦ_aem : AEMeasurable Φ μ := aemeasurable_pi_iff.mpr fun j ↦ (hY_law j).aemeasurable
  have hmap : μ.map Φ = πμ₀ := by
    rw [hY_indep.map_fun_eq_pi_map (fun j ↦ (hY_law j).aemeasurable),
      show (fun j : Fin n ↦ μ.map (Y j)) = fun _ ↦ μ₀ from funext fun j ↦ (hY_law j).map_eq]
  let g : ι → EuclideanSpace ℝ (Fin 2) → ℂ := fun j x ↦
    Complex.exp ((⟪u j, x⟫ : ℂ) * Complex.I)
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)).mul continuous_const)).measurable
  have hg_bdd : ∀ j x, ‖g j x‖ ≤ 1 := fun j x ↦
    (Complex.norm_exp_ofReal_mul_I _).le
  have hX_indep : iIndepFun (fun i (xvec : Fin n → EuclideanSpace ℝ (Fin 2)) ↦ xvec i) πμ₀ :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hX_mean : ∀ j i,
      ∫ xvec, g j (xvec i) ∂πμ₀ = charFun μ₀ (u j) := fun j i ↦ by
    have hmap_i : πμ₀.map (fun xvec : Fin n → EuclideanSpace ℝ (Fin 2) ↦ xvec i) = μ₀ :=
      (measurePreserving_eval (fun _ : Fin n ↦ μ₀) i).map_eq
    have heq := integral_map (μ := πμ₀)
      (φ := fun xvec : Fin n → EuclideanSpace ℝ (Fin 2) ↦ xvec i) (f := g j)
      (measurable_pi_apply i).aemeasurable
      (by rw [hmap_i]; exact (hg_meas j).aestronglyMeasurable)
    rw [← heq, hmap_i, charFun_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [g]; rw [real_inner_comm]
  have hX_var : ∀ j i,
      ∫ xvec, ‖g j (xvec i) - ∫ xvec', g j (xvec' i) ∂πμ₀‖ ^ 2 ∂πμ₀ ≤ 1 ^ 2 := fun j i ↦
    (integral_norm_sub_mean_sq_le_one
      (show Measurable (fun xvec : Fin n → EuclideanSpace ℝ (Fin 2) ↦ g j (xvec i)) from
        (hg_meas j).comp (measurable_pi_apply i))
      (fun xvec ↦ hg_bdd j (xvec i))).trans_eq (by norm_num)
  let S_n : ι → (Fin n → EuclideanSpace ℝ (Fin 2)) → ℂ := fun j xvec ↦
    (n : ℂ)⁻¹ * ∑ i : Fin n, (g j (xvec i) - charFun μ₀ (u j))
  let Z_π : (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ := fun xvec ↦ ⨆ j : ι, ‖S_n j xvec‖
  have hS_eq : ∀ j xvec, S_n j xvec = empiricalCharFun2D xvec (u j) - charFun μ₀ (u j) := by
    intro j xvec
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [S_n, g]
    rw [empiricalCharFun2D_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
  have hZ_eq : ∀ ω, Z ω = Z_π (Φ ω) := fun ω ↦ by
    dsimp only [Z, Z_π]; simp_rw [hS_eq]; rfl
  have hZ_meas : Measurable Z_π := by
    refine Measurable.iSup fun j ↦ (Continuous.norm ?_).measurable
    have hfn : S_n j = fun xvec ↦ (n : ℂ)⁻¹ *
        ∑ i : Fin n, (Complex.exp ((⟪u j, xvec i⟫ : ℂ) * Complex.I) - charFun μ₀ (u j)) := rfl
    rw [hfn]; fun_prop
  have hE_eq : ∫ ω', Z ω' ∂μ = ∫ xvec', Z_π xvec' ∂πμ₀ := by
    rw [show (fun ω' ↦ Z ω') = fun ω' ↦ Z_π (Φ ω') from funext hZ_eq,
      ← hmap, integral_map hΦ_aem hZ_meas.aestronglyMeasurable]
  let A_π : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    {xvec | (1 + ε) * ∫ xvec', Z_π xvec' ∂πμ₀ + k ≤ Z_π xvec}
  have hA_meas : MeasurableSet A_π := measurableSet_le measurable_const hZ_meas
  have hprob_eq : μ.real {ω | (1 + ε) * ∫ ω', Z ω' ∂μ + k ≤ Z ω} = πμ₀.real A_π := by
    have hpre : {ω | (1 + ε) * ∫ ω', Z ω' ∂μ + k ≤ Z ω} = Φ ⁻¹' A_π := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, A_π]
      rw [hE_eq, hZ_eq]
    rw [hpre, Measure.real, Measure.real, ← hmap, Measure.map_apply_of_aemeasurable hΦ_aem hA_meas]
  rw [hprob_eq]
  have htal := lemma_talagrand_explicit (μ := πμ₀) hn
    (fun i ↦ measurable_pi_apply i) hX_indep hg_meas hX_mean zero_lt_one hg_bdd zero_lt_one
    hX_var hε hk
  simpa only [one_pow, mul_one] using htal

private def flipSecond (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0, -x 1]

private lemma flipSecond_measurable : Measurable flipSecond := by
  have h : flipSecond = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 0, -x 1] := rfl
  rw [h]
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)).measurable

private lemma norm_flipSecond (x : EuclideanSpace ℝ (Fin 2)) : ‖flipSecond x‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_ <;>
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (norm_nonneg _) (by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [flipSecond, sq_abs])

private lemma inner_diagVec_flipSecond (U : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪diagVec U, flipSecond x⟫ = ⟪antiDiagVec U, x⟫ := by
  rw [inner_diagVec, inner_antiDiagVec]
  simp [flipSecond, sub_eq_add_neg]

/-- Anti-diagonal version of `thm_ecf_bound`: uniform expectation bound for the weighted empirical
characteristic supremum on the anti-diagonal `{(U, -U) : U ∈ ℝ}`. -/
theorem thm_ecf_bound_antiDiag {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀]
    {γ : ℝ} (hγ : 0 < γ)
    (hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
      iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
        ∫ ω, (⨆ U : ℝ, ‖normalizedEmpiricalCharFun (fun j ↦ Y j ω) (charFun μ₀)
            (antiDiagVec U)‖ * logWeight δ U) ∂μ ≤ C := by
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 2)) := μ₀.map flipSecond
  have : IsProbabilityMeasure ν₀ := inferInstance
  have hInt_ν : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) ν₀ := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) :=
      continuous_norm.rpow_const fun x ↦ Or.inr (by positivity)
    refine (integrable_map_measure hcont.aestronglyMeasurable
      flipSecond_measurable.aemeasurable).mpr ?_
    exact hInt.congr (ae_of_all _ fun x ↦ by simp [Function.comp_apply, norm_flipSecond])
  obtain ⟨C, hC_pos, hbound⟩ := thm_ecf_bound hγ hInt_ν hδ
  refine ⟨C, hC_pos, fun {Ω} _ μ _ n hn Y hY_indep hY_law ↦ ?_⟩
  let Z : Fin n → Ω → EuclideanSpace ℝ (Fin 2) := fun j ω ↦ flipSecond (Y j ω)
  have hZ_indep : iIndepFun Z μ :=
    hY_indep.comp (fun _ ↦ flipSecond) fun _ ↦ flipSecond_measurable
  have hZ_law : ∀ j, HasLaw (Z j) ν₀ μ := fun j ↦ by
    refine ⟨flipSecond_measurable.comp_aemeasurable (hY_law j).aemeasurable, ?_⟩
    change Measure.map (flipSecond ∘ Y j) μ = μ₀.map flipSecond
    rw [← AEMeasurable.map_map_of_aemeasurable flipSecond_measurable.aemeasurable
      (hY_law j).aemeasurable, (hY_law j).map_eq]
  have hcf : ∀ U : ℝ, charFun ν₀ (diagVec U) = charFun μ₀ (antiDiagVec U) := fun U ↦ by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp ((⟪x, diagVec U⟫ : ℂ) * Complex.I)) := by fun_prop
    rw [charFun_apply, integral_map flipSecond_measurable.aemeasurable hcont.aestronglyMeasurable,
      charFun_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [real_inner_comm, inner_diagVec_flipSecond, real_inner_comm]
  have heq : ∀ ω, (⨆ U : ℝ, ‖normalizedEmpiricalCharFun (fun j ↦ Y j ω) (charFun μ₀)
        (antiDiagVec U)‖ * logWeight δ U) =
      weightedDiagSupNorm δ (normalizedEmpiricalCharFun (fun j ↦ Z j ω) (charFun ν₀)) := by
    intro ω; rw [weightedDiagSupNorm_def]
    congr 1; ext U
    have hemp : empiricalCharFun2D (fun j ↦ Z j ω) (diagVec U) =
        empiricalCharFun2D (fun j ↦ Y j ω) (antiDiagVec U) := by
      rw [empiricalCharFun2D_def, empiricalCharFun2D_def]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Z]; rw [inner_diagVec_flipSecond]
    rw [normalizedEmpiricalCharFun_def, normalizedEmpiricalCharFun_def, hemp, hcf]
  simp_rw [heq]
  exact hbound hn hZ_indep hZ_law

/-! ### 2. Uniform Characteristic Deviation Bounds and Counterexample to Unrestricted `β > 0` -/

private lemma choose_ratio_lower_bound {r m : ℕ} (hm : 4 * m ≤ r) :
    ((r - m : ℝ) / (r + m : ℝ)) ^ m * ((2 * r).choose r : ℝ) ≤
      ((2 * r).choose (r + m) : ℝ) := by
  have hm_le : m ≤ r := by omega
  have hrec : ∀ k ≤ m,
      (∏ j ∈ Finset.range k, ((r + 1 + j : ℕ) : ℝ)) * ((2 * r).choose (r + k) : ℝ) =
        (∏ j ∈ Finset.range k, ((r - j : ℕ) : ℝ)) * ((2 * r).choose r : ℝ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hch := Nat.choose_succ_right_eq (2 * r) (r + k)
      have hsub : 2 * r - (r + k) = r - k := by omega
      rw [hsub] at hch
      have hch_r : ((2 * r).choose (r + k + 1) : ℝ) * ((r + k + 1 : ℕ) : ℝ) =
          ((2 * r).choose (r + k) : ℝ) * ((r - k : ℕ) : ℝ) := by exact_mod_cast hch
      have hr1 : r + (k + 1) = r + k + 1 := by omega
      calc (∏ j ∈ Finset.range (k + 1), ((r + 1 + j : ℕ) : ℝ)) *
              ((2 * r).choose (r + (k + 1)) : ℝ)
          = (∏ j ∈ Finset.range k, ((r + 1 + j : ℕ) : ℝ)) *
              (((2 * r).choose (r + k + 1) : ℝ) * ((r + k + 1 : ℕ) : ℝ)) := by
            rw [Finset.prod_range_succ, hr1, show r + 1 + k = r + k + 1 by omega]; ring
        _ = (∏ j ∈ Finset.range k, ((r + 1 + j : ℕ) : ℝ)) *
              (((2 * r).choose (r + k) : ℝ) * ((r - k : ℕ) : ℝ)) := by rw [hch_r]
        _ = ((∏ j ∈ Finset.range k, ((r + 1 + j : ℕ) : ℝ)) *
              ((2 * r).choose (r + k) : ℝ)) * ((r - k : ℕ) : ℝ) := by ring
        _ = ((∏ j ∈ Finset.range k, ((r - j : ℕ) : ℝ)) * ((2 * r).choose r : ℝ)) *
              ((r - k : ℕ) : ℝ) := by rw [ih (Nat.le_of_succ_le hk)]
        _ = (∏ j ∈ Finset.range (k + 1), ((r - j : ℕ) : ℝ)) *
              ((2 * r).choose r : ℝ) := by
            rw [Finset.prod_range_succ]; ring
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
  · simp
  · have hden_pos : 0 < ∏ j ∈ Finset.range m, ((r + 1 + j : ℕ) : ℝ) :=
      Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (by omega)
    have hprod_le :
        (∏ j ∈ Finset.range m, ((r + 1 + j : ℕ) : ℝ)) * ((r - m : ℝ) / (r + m : ℝ)) ^ m ≤
          ∏ j ∈ Finset.range m, ((r - j : ℕ) : ℝ) := by
      rw [show ((r - m : ℝ) / (r + m : ℝ)) ^ m =
          ∏ _j ∈ Finset.range m, ((r - m : ℝ) / (r + m : ℝ)) by
        rw [Finset.prod_const, Finset.card_range]]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j hj ↦ ?_)
      · have h1 : 0 ≤ (r - m : ℝ) := sub_nonneg.mpr (by exact_mod_cast hm_le)
        have h2 : 0 < (r + m : ℝ) := by exact_mod_cast (by omega : 0 < r + m)
        positivity
      · have hj_lt : j < m := Finset.mem_range.mp hj
        have hrm_pos : (0 : ℝ) < r + m := by exact_mod_cast (by omega : 0 < r + m)
        have h_num : (r - m : ℝ) ≤ ((r - j : ℕ) : ℝ) := by
          have hle : r - m ≤ r - j := by omega
          have hcast : ((r - m : ℕ) : ℝ) = (r : ℝ) - m := Nat.cast_sub hm_le
          rw [← hcast]; exact_mod_cast hle
        have h_den : ((r + 1 + j : ℕ) : ℝ) ≤ (r + m : ℝ) := by
          exact_mod_cast (by omega : r + 1 + j ≤ r + m)
        calc ((r + 1 + j : ℕ) : ℝ) * ((r - m : ℝ) / (r + m : ℝ))
            ≤ (r + m : ℝ) * ((r - m : ℝ) / (r + m : ℝ)) :=
              mul_le_mul_of_nonneg_right h_den
                (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hm_le)) hrm_pos.le)
          _ = (r - m : ℝ) := mul_div_cancel₀ _ hrm_pos.ne'
          _ ≤ ((r - j : ℕ) : ℝ) := h_num
    have hchoose_nn : (0 : ℝ) ≤ ((2 * r).choose r : ℝ) := Nat.cast_nonneg _
    have hstep :
        (∏ j ∈ Finset.range m, ((r + 1 + j : ℕ) : ℝ)) *
            (((r - m : ℝ) / (r + m : ℝ)) ^ m * ((2 * r).choose r : ℝ)) ≤
          (∏ j ∈ Finset.range m, ((r + 1 + j : ℕ) : ℝ)) * ((2 * r).choose (r + m) : ℝ) := by
      rw [← mul_assoc, hrec m le_rfl]
      exact mul_le_mul_of_nonneg_right hprod_le hchoose_nn
    exact le_of_mul_le_mul_left hstep hden_pos

private lemma one_sub_ge_exp_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1mx_pos : 0 < 1 - x := by linarith
  have hinv_le : (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
    have h1 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_le_iff_one_le_mul₀ h1mx_pos]
      nlinarith
    exact h1.trans (by linarith [Real.add_one_le_exp (2 * x)])
  have h_eq : Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [h_eq]
  exact (inv_anti₀ (inv_pos.mpr h1mx_pos) hinv_le).trans_eq (inv_inv _)

private lemma uniform_counterexample_tail {r : ℕ} (hr : 1000 ≤ r) :
    let fairBool : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let μ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ ↦ fairBool)
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.pi, 0]
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
    let Y : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) := fun j ω ↦ if ω j then x₁ else x₀
    (1 / 2 : ℝ) * ((2 * r : ℕ) : ℝ) ^ (-10 : ℝ) ≤
      μ.real {ω | ∃ U : ℝ, 1 * Real.sqrt (Real.log (2 * r : ℕ) / (2 * r : ℕ)) *
          (logWeight 1 U)⁻¹ ≤
        ‖empiricalCharFun2D (fun k : Fin (2 * r) ↦ Y k.val ω) (diagVec U) -
          charFun μ₀ (diagVec U)‖} := by
  intro fairBool μ x₀ x₁ μ₀ Y
  have hr_pos : (0 : ℝ) < r := by positivity
  have h2r_pos : (0 : ℝ) < ((2 * r : ℕ) : ℝ) := by positivity
  have h2r_ge : (2000 : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 2000 ≤ 2 * r)
  have h_e_lt : Real.exp 1 < 2.72 := (Real.exp_one_lt_d9).trans (by norm_num)
  have h_e_gt : (2.7 : ℝ) < Real.exp 1 :=
    (by norm_num : (2.7 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  have hexp3_gt : (Real.exp 1 + 1) ^ 2 < (Real.exp (3 / 2 : ℝ)) ^ 2 := by
    have hpow3 : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
    rw [hpow3]
    have h1 : (Real.exp 1 + 1) ^ 2 < 3.72 ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    have h2 : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
      pow_lt_pow_left₀ h_e_gt (by positivity) (by norm_num)
    linarith [show (3.72 : ℝ) ^ 2 < (2.7 : ℝ) ^ 3 by norm_num]
  have hlog_w1 : Real.log (Real.exp 1 + 1) < 3 / 2 := by
    have hlt : Real.exp 1 + 1 < Real.exp (3 / 2 : ℝ) := by
      nlinarith [Real.exp_pos (3 / 2 : ℝ), Real.exp_pos 1]
    exact (Real.log_lt_log (by positivity) hlt).trans_eq (Real.log_exp _)
  have hw1_inv : (logWeight 1 1)⁻¹ ≤ 2 := by
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 + 1) := by
      simpa using (log_exp_add_abs_pos 1).le
    rw [logWeight_def, abs_one, show -((1 / 2 : ℝ) : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg hlog_nn, inv_inv]
    have hp : (Real.log (Real.exp 1 + 1)) ^ (3 / 2 : ℝ) < (3 / 2 : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_lt_rpow hlog_nn hlog_w1 (by norm_num)
    have hsq : ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hnn : 0 ≤ (3 / 2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hlt2 : (3 / 2 : ℝ) ^ (3 / 2 : ℝ) < 2 := by nlinarith
    linarith
  have hcf1 : charFun μ₀ (diagVec 1) = 0 := by
    have hf_int0 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp ((⟪x, diagVec 1⟫ : ℂ) * Complex.I))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hf_int1 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp ((⟪x, diagVec 1⟫ : ℂ) * Complex.I))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac x₁) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [charFun_apply]
    dsimp only [μ₀]
    rw [integral_add_measure hf_int0 hf_int1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    have h0 : ⟪x₀, diagVec 1⟫ = 0 := by simp [x₀]
    have h1 : ⟪x₁, diagVec 1⟫ = Real.pi := by
      rw [real_inner_comm, inner_diagVec]
      simp [x₁]
    rw [h0, h1]
    simp [Complex.exp_pi_mul_I]
  let m : ℕ := Nat.ceil (2 * Real.sqrt ((r : ℝ) * Real.log ((2 * r : ℕ) : ℝ) / 2))
  have hm_ge : 2 * Real.sqrt ((r : ℝ) * Real.log ((2 * r : ℕ) : ℝ) / 2) ≤ m := Nat.le_ceil _
  have hm_lt : (m : ℝ) < 2 * Real.sqrt ((r : ℝ) * Real.log ((2 * r : ℕ) : ℝ) / 2) + 1 :=
    Nat.ceil_lt_add_one (by
      have : 0 ≤ Real.log ((2 * r : ℕ) : ℝ) := Real.log_nonneg (by linarith)
      positivity)
  let u := Real.sqrt (Real.sqrt (Real.sqrt ((2 * r : ℕ) : ℝ)))
  have hu_ge1 : 1 ≤ u := by
    have : 1 ≤ ((2 * r : ℕ) : ℝ) := by linarith
    exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr this))
  have hu8 : u ^ 8 = ((2 * r : ℕ) : ℝ) := by
    have hsq1 : Real.sqrt ((2 * r : ℕ) : ℝ) ^ 2 = ((2 * r : ℕ) : ℝ) := Real.sq_sqrt h2r_pos.le
    have hsq2 : Real.sqrt (Real.sqrt ((2 * r : ℕ) : ℝ)) ^ 2 = Real.sqrt ((2 * r : ℕ) : ℝ) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have hsq3 : u ^ 2 = Real.sqrt (Real.sqrt ((2 * r : ℕ) : ℝ)) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    calc u ^ 8 = ((u ^ 2) ^ 2) ^ 2 := by ring
      _ = ((2 * r : ℕ) : ℝ) := by rw [hsq3, hsq2, hsq1]
  have hlog_u : Real.log ((2 * r : ℕ) : ℝ) ≤ 8 * u := by
    rw [← hu8, Real.log_pow]
    have hlu : Real.log u ≤ u := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    push_cast; linarith
  have h289u : 289 * u ≤ r := by
    have hpow7 : 2 * (289 : ℝ) ^ 8 ≤ (r : ℝ) ^ 7 := by
      have hnum : 2 * (289 : ℝ) ^ 8 ≤ (1000 : ℝ) ^ 7 := by norm_num
      have h1000 : (1000 : ℝ) ≤ r := by exact_mod_cast hr
      exact hnum.trans (pow_le_pow_left₀ (by norm_num) h1000 7)
    have hpow8 : (289 * u) ^ 8 ≤ (r : ℝ) ^ 8 := by
      calc (289 * u) ^ 8 = (289 : ℝ) ^ 8 * u ^ 8 := by ring
        _ = (289 : ℝ) ^ 8 * (2 * (r : ℝ)) := by rw [hu8]; push_cast; ring
        _ = (2 * (289 : ℝ) ^ 8) * r := by ring
        _ ≤ (r : ℝ) ^ 7 * r := mul_le_mul_of_nonneg_right hpow7 hr_pos.le
        _ = (r : ℝ) ^ 8 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow8
  have h_mul_eq : 2 * Real.sqrt ((r : ℝ) * Real.log ((2 * r : ℕ) : ℝ) / 2) =
      Real.sqrt (2 * (r : ℝ) * Real.log ((2 * r : ℕ) : ℝ)) := by
    calc 2 * Real.sqrt ((r : ℝ) * Real.log ((2 * r : ℕ) : ℝ) / 2)
        = Real.sqrt (2 ^ 2) * Real.sqrt ((r : ℝ) * Real.log ((2 * r : ℕ) : ℝ) / 2) := by
          rw [Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (2 ^ 2 * ((r : ℝ) * Real.log ((2 * r : ℕ) : ℝ) / 2)) :=
          (Real.sqrt_mul (by norm_num) _).symm
      _ = Real.sqrt (2 * (r : ℝ) * Real.log ((2 * r : ℕ) : ℝ)) := by congr 1; ring
  have hm4_le : 4 * m ≤ r := by
    have hru : 17 * Real.sqrt ((r : ℝ) * u) ≤ r := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hr_pos.le ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have hru4 : 4 ≤ Real.sqrt ((r : ℝ) * u) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : (1000 : ℝ) ≤ r := by exact_mod_cast hr
      nlinarith
    have hsqrt_le :
        2 * Real.sqrt ((r : ℝ) * Real.log ((2 * r : ℕ) : ℝ) / 2) ≤
          4 * Real.sqrt ((r : ℝ) * u) := by
      rw [h_mul_eq]
      have h4eq : 4 * Real.sqrt ((r : ℝ) * u) = Real.sqrt (16 * (r : ℝ) * u) := by
        calc 4 * Real.sqrt ((r : ℝ) * u)
            = Real.sqrt (4 ^ 2) * Real.sqrt ((r : ℝ) * u) := by rw [Real.sqrt_sq (by norm_num)]
          _ = Real.sqrt (4 ^ 2 * ((r : ℝ) * u)) := (Real.sqrt_mul (by norm_num) _).symm
          _ = Real.sqrt (16 * (r : ℝ) * u) := by congr 1; ring
      rw [h4eq]
      refine Real.sqrt_le_sqrt ?_
      nlinarith
    have hm4_real : (4 * m : ℝ) ≤ r := by linarith
    exact_mod_cast hm4_real
  have hlog2_gt : 2 < Real.log ((2 * r : ℕ) : ℝ) := by
    have hexp2 : Real.exp 2 < ((2 * r : ℕ) : ℝ) := by
      have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
      nlinarith [show (2.72 : ℝ) ^ 2 < 2000 by norm_num]
    exact (Real.log_lt_log (Real.exp_pos 2) hexp2).trans_eq' (Real.log_exp 2)
  have hm_sq : 4 * (m : ℝ) ^ 2 / r ≤ 9 * Real.log ((2 * r : ℕ) : ℝ) := by
    have hs_ge60 : 60 ≤ Real.sqrt (2 * (r : ℝ) * Real.log ((2 * r : ℕ) : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : (1000 : ℝ) ≤ r := by exact_mod_cast hr
      nlinarith
    have hm_le_mul :
        (m : ℝ) ≤ (61 / 60 : ℝ) * Real.sqrt (2 * (r : ℝ) * Real.log ((2 * r : ℕ) : ℝ)) := by
      linarith
    have hm2 : (m : ℝ) ^ 2 ≤ (61 / 60 : ℝ) ^ 2 * (2 * (r : ℝ) * Real.log ((2 * r : ℕ) : ℝ)) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_mul 2
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
    have h4m2 : 4 * (m : ℝ) ^ 2 ≤ 9 * (r : ℝ) * Real.log ((2 * r : ℕ) : ℝ) := by
      have hcoeff : 4 * ((61 / 60 : ℝ) ^ 2 * 2) ≤ 9 := by norm_num
      have hrl_nn : 0 ≤ (r : ℝ) * Real.log ((2 * r : ℕ) : ℝ) := by positivity
      nlinarith
    rw [div_le_iff₀ hr_pos]
    nlinarith
  let s : Finset ℕ := Finset.range (2 * r)
  let T : Finset (↥s → Bool) := Finset.univ.filter fun v ↦
    (Finset.univ.filter fun i : ↥s ↦ v i = false).card = r + m
  let cyl : Set (ℕ → Bool) := cylinder s (T : Set (↥s → Bool))
  have hsub : cyl ⊆ {ω | ∃ U : ℝ, 1 * Real.sqrt (Real.log (2 * r : ℕ) / (2 * r : ℕ)) *
      (logWeight 1 U)⁻¹ ≤
      ‖empiricalCharFun2D (fun k : Fin (2 * r) ↦ Y k.val ω) (diagVec U) -
        charFun μ₀ (diagVec U)‖} := by
    intro ω hω
    refine ⟨1, ?_⟩
    rw [hcf1, sub_zero, one_mul]
    rw [mem_cylinder] at hω
    have hv_mem : s.restrict ω ∈ T := by simpa using hω
    have hv_card : (Finset.univ.filter fun i : ↥s ↦ ω i.1 = false).card = r + m :=
      (Finset.mem_filter.mp hv_mem).2
    have hm_le : m ≤ r := by omega
    have hsum_exp :
        ∑ k : Fin (2 * r), Complex.exp ((⟪diagVec 1, Y k.val ω⟫ : ℂ) * Complex.I) =
          (2 * (m : ℂ)) := by
      have hterm : ∀ k : Fin (2 * r),
          Complex.exp ((⟪diagVec 1, Y k.val ω⟫ : ℂ) * Complex.I) =
            if ω k.val = false then (1 : ℂ) else (-1 : ℂ) := fun k ↦ by
        dsimp only [Y]
        cases hbk : ω k.val
        · simp [x₀]
        · have h1 : ⟪diagVec 1, x₁⟫ = Real.pi := by rw [inner_diagVec]; simp [x₁]
          simp [h1, Complex.exp_pi_mul_I]
      simp_rw [hterm]
      let eFin : Fin (2 * r) ≃ ↥s :=
        ⟨fun k ↦ ⟨k.1, Finset.mem_range.mpr k.2⟩,
         fun i ↦ ⟨i.1, Finset.mem_range.mp i.2⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hcard_f : (Finset.univ.filter fun k : Fin (2 * r) ↦ ω k.1 = false).card = r + m := by
        rw [← hv_card]
        refine Finset.card_bij (fun k _ ↦ eFin k) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ ?_)
          (fun i hi ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, eFin] at hk ⊢; exact hk
        · exact eFin.injective h
        · exact ⟨eFin.symm i, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, eFin] at hi ⊢; exact hi,
            eFin.apply_symm_apply i⟩
      have hcard_t : (Finset.univ.filter fun k : Fin (2 * r) ↦ ω k.1 ≠ false).card = r - m := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 * r)))) (p := fun k ↦ ω k.1 = false)
        rw [Finset.card_univ, Fintype.card_fin, hcard_f] at htot
        have h_eq : (Finset.univ.filter fun k : Fin (2 * r) ↦ ω k.1 ≠ false) =
            Finset.univ.filter fun k : Fin (2 * r) ↦ ¬(ω k.1 = false) := by
          ext k; simp
        rw [h_eq]; omega
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard_f, hcard_t, nsmul_eq_mul,
        nsmul_eq_mul, mul_one, mul_neg_one]
      have hr_sub_m : ((r - m : ℕ) : ℂ) = (r : ℂ) - (m : ℂ) := by
        exact_mod_cast Nat.cast_sub (R := ℝ) hm_le
      rw [hr_sub_m]
      push_cast
      ring
    have hecf_norm :
        ‖empiricalCharFun2D (fun k : Fin (2 * r) ↦ Y k.val ω) (diagVec 1)‖ = (m : ℝ) / r := by
      rw [empiricalCharFun2D_def, hsum_exp]
      have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
      rw [norm_mul, norm_inv, Complex.norm_natCast,
        show (2 * (m : ℂ)) = ((2 * (m : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      push_cast; field_simp [hr_ne]
    rw [hecf_norm]
    have h_mul : Real.sqrt (Real.log ((2 * r : ℕ) : ℝ) / ((2 * r : ℕ) : ℝ)) * (logWeight 1 1)⁻¹ ≤
        Real.sqrt (Real.log ((2 * r : ℕ) : ℝ) / ((2 * r : ℕ) : ℝ)) * 2 :=
      mul_le_mul_of_nonneg_left hw1_inv (Real.sqrt_nonneg _)
    have hrhs_eq :
        Real.sqrt (Real.log ((2 * r : ℕ) : ℝ) / ((2 * r : ℕ) : ℝ)) * 2 =
          (2 * Real.sqrt ((r : ℝ) * Real.log ((2 * r : ℕ) : ℝ) / 2)) / r := by
      have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
      have hlog_nn : 0 ≤ Real.log (2 * (r : ℝ)) := Real.log_nonneg (by linarith)
      rw [mul_comm _ (2 : ℝ), show (2 * r : ℕ) = 2 * r from rfl, Nat.cast_mul, Nat.cast_ofNat]
      have hsq_eq : Real.sqrt (Real.log (2 * (r : ℝ)) / (2 * (r : ℝ))) =
          Real.sqrt ((r : ℝ) * Real.log (2 * (r : ℝ)) / 2) / (r : ℝ) := by
        calc Real.sqrt (Real.log (2 * (r : ℝ)) / (2 * (r : ℝ)))
            = Real.sqrt ((r : ℝ) * Real.log (2 * (r : ℝ)) / 2 / (r : ℝ) ^ 2) := by
              congr 1; field_simp [hr_ne]
          _ = Real.sqrt ((r : ℝ) * Real.log (2 * (r : ℝ)) / 2) / Real.sqrt ((r : ℝ) ^ 2) :=
              Real.sqrt_div (by positivity) _
          _ = Real.sqrt ((r : ℝ) * Real.log (2 * (r : ℝ)) / 2) / (r : ℝ) := by
              rw [Real.sqrt_sq hr_pos.le]
      rw [hsq_eq]; ring
    exact h_mul.trans (hrhs_eq.le.trans (div_le_div_of_nonneg_right hm_ge hr_pos.le))
  have hprob_fair : IsProbabilityMeasure fairBool := by
    refine ⟨?_⟩
    simp only [fairBool, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1
  have hT_meas : MeasurableSet (T : Set (↥s → Bool)) := T.finite_toSet.measurableSet
  have h_cyl_eq : μ cyl = (T.card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (2 * r) := by
    dsimp only [cyl, μ]
    have hT_eq : (T : Set (↥s → Bool)) = ⋃ v ∈ T, ({v} : Set (↥s → Bool)) := by
      ext x; simp
    rw [Measure.infinitePi_cylinder _ hT_meas, hT_eq]
    have hdisj : (T : Set (↥s → Bool)).PairwiseDisjoint (fun v ↦ ({v} : Set (↥s → Bool))) :=
      fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h
    rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
    have hsing : ∀ v : ↥s → Bool,
        (Measure.pi fun _ : ↥s ↦ fairBool) {v} = (1 / 2 : ℝ≥0∞) ^ (2 * r) := fun v ↦ by
      rw [Measure.pi_singleton]
      have hterm : ∀ i : ↥s, fairBool {v i} = (1 / 2 : ℝ≥0∞) := fun i ↦ by
        dsimp only [fairBool]
        cases v i <;> simp
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      dsimp only [s]; rw [Finset.card_range]
    simp_rw [hsing, Finset.sum_const, nsmul_eq_mul]
  have hT_card : T.card = (2 * r).choose (r + m) := by
    rw [show (2 * r).choose (r + m) = (Finset.powersetCard (r + m) (Finset.univ : Finset ↥s)).card
      by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
         dsimp only [s]; rw [Finset.card_range]]
    refine Finset.card_bij (fun v _ ↦ Finset.univ.filter fun i : ↥s ↦ v i = false)
      (fun v hv ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hv).2⟩)
      (fun v₁ _ v₂ _ h ↦ ?_) (fun A hA ↦ ?_)
    · ext i
      have hmem : (v₁ i = false) ↔ (v₂ i = false) := by
        have := Finset.ext_iff.mp h i
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
      cases h1 : v₁ i <;> cases h2 : v₂ i <;> simp_all
    · refine ⟨fun i ↦ !decide (i ∈ A), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]
        convert (Finset.mem_powersetCard.mp hA).2 using 2
        ext i; simp
      · ext i; simp
  have hmid : (2 : ℝ) ^ (2 * r) / ((2 * r : ℕ) + 1 : ℝ) ≤ ((2 * r).choose r : ℝ) := by
    have hsum : (2 : ℕ) ^ (2 * r) = ∑ k ∈ Finset.range (2 * r + 1), (2 * r).choose k :=
      (Nat.sum_range_choose (2 * r)).symm
    have hle : (2 : ℕ) ^ (2 * r) ≤ (2 * r + 1) * (2 * r).choose r := by
      rw [hsum]
      refine (Finset.sum_le_sum (g := fun _ ↦ (2 * r).choose r) fun k _ ↦ ?_).trans_eq ?_
      · simpa [Nat.mul_div_cancel_left r two_pos] using Nat.choose_le_middle k (2 * r)
      · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [div_le_iff₀ (by positivity), mul_comm ((2 * r).choose r : ℝ)]
    exact_mod_cast hle
  have hratio : Real.exp (-9 * Real.log ((2 * r : ℕ) : ℝ)) ≤ ((r - m : ℝ) / (r + m : ℝ)) ^ m := by
    have hx0 : 0 ≤ 2 * (m : ℝ) / r := by positivity
    have hx1 : 2 * (m : ℝ) / r ≤ 1 / 2 := by
      rw [div_le_iff₀ hr_pos]
      have : (4 * m : ℝ) ≤ r := by exact_mod_cast hm4_le
      linarith
    have hstep1 : Real.exp (-4 * (m : ℝ) / r) ≤ (r - m : ℝ) / (r + m : ℝ) := by
      have hexp := one_sub_ge_exp_neg_two_mul hx0 hx1
      rw [show -2 * (2 * (m : ℝ) / r) = -4 * (m : ℝ) / r by ring] at hexp
      have h1m : 1 - 2 * (m : ℝ) / r ≤ (r - m : ℝ) / (r + m : ℝ) := by
        have hrm_pos : 0 < (r + m : ℝ) := by positivity
        rw [show 1 - 2 * (m : ℝ) / r = (r - 2 * m : ℝ) / r by field_simp [hr_pos.ne']]
        rw [div_le_div_iff₀ hr_pos hrm_pos]
        nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
      exact hexp.trans h1m
    calc Real.exp (-9 * Real.log ((2 * r : ℕ) : ℝ))
        ≤ Real.exp (-(4 * (m : ℝ) ^ 2 / r)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp ((m : ℝ) * (-4 * (m : ℝ) / r)) := by congr 1; ring
      _ = Real.exp (-4 * (m : ℝ) / r) ^ m := by rw [Real.exp_nat_mul]
      _ ≤ ((r - m : ℝ) / (r + m : ℝ)) ^ m :=
          pow_le_pow_left₀ (Real.exp_pos _).le hstep1 m
  have h_cyl_real : (1 / 2 : ℝ) * ((2 * r : ℕ) : ℝ) ^ (-10 : ℝ) ≤ μ.real cyl := by
    rw [Measure.real, h_cyl_eq, hT_card, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_pow, show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num]
    have hexp9 : Real.exp (-9 * Real.log ((2 * r : ℕ) : ℝ)) = ((2 * r : ℕ) : ℝ) ^ (-9 : ℝ) := by
      rw [Real.rpow_def_of_pos h2r_pos]; congr 1; ring
    have h2r_1 : (1 / 2 : ℝ) * ((2 * r : ℕ) : ℝ) ^ (-1 : ℝ) ≤ (((2 * r : ℕ) : ℝ) + 1)⁻¹ := by
      rw [Real.rpow_neg h2r_pos.le, Real.rpow_one, one_div, ← mul_inv]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
    have hpow10 : ((2 * r : ℕ) : ℝ) ^ (-10 : ℝ) =
        ((2 * r : ℕ) : ℝ) ^ (-1 : ℝ) * ((2 * r : ℕ) : ℝ) ^ (-9 : ℝ) := by
      rw [← Real.rpow_add h2r_pos]; norm_num
    calc (1 / 2 : ℝ) * ((2 * r : ℕ) : ℝ) ^ (-10 : ℝ)
        = ((1 / 2 : ℝ) * ((2 * r : ℕ) : ℝ) ^ (-1 : ℝ)) * ((2 * r : ℕ) : ℝ) ^ (-9 : ℝ) := by
          rw [hpow10]; ring
      _ ≤ (((2 * r : ℕ) : ℝ) + 1)⁻¹ * Real.exp (-9 * Real.log ((2 * r : ℕ) : ℝ)) := by
          rw [hexp9]
          exact mul_le_mul_of_nonneg_right h2r_1 (by positivity)
      _ = (((2 : ℝ) ^ (2 * r) / (((2 * r : ℕ) : ℝ) + 1)) *
            Real.exp (-9 * Real.log ((2 * r : ℕ) : ℝ))) * (1 / 2 : ℝ) ^ (2 * r) := by
          have hpow2 : (2 : ℝ) ^ (2 * r) * (1 / 2 : ℝ) ^ (2 * r) = 1 := by
            rw [← mul_pow]; norm_num
          calc (((2 * r : ℕ) : ℝ) + 1)⁻¹ * Real.exp (-9 * Real.log ((2 * r : ℕ) : ℝ))
              = ((((2 * r : ℕ) : ℝ) + 1)⁻¹ * Real.exp (-9 * Real.log ((2 * r : ℕ) : ℝ))) *
                  ((2 : ℝ) ^ (2 * r) * (1 / 2 : ℝ) ^ (2 * r)) := by rw [hpow2, mul_one]
            _ = (((2 : ℝ) ^ (2 * r) / (((2 * r : ℕ) : ℝ) + 1)) *
                  Real.exp (-9 * Real.log ((2 * r : ℕ) : ℝ))) * (1 / 2 : ℝ) ^ (2 * r) := by ring
      _ ≤ (((2 * r).choose r : ℝ) * ((r - m : ℝ) / (r + m : ℝ)) ^ m) * (1 / 2 : ℝ) ^ (2 * r) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hmid hratio (Real.exp_pos _).le (Nat.cast_nonneg _)) (by positivity)
      _ ≤ ((2 * r).choose (r + m) : ℝ) * (1 / 2 : ℝ) ^ (2 * r) := by
          rw [mul_comm ((2 * r).choose r : ℝ)]
          exact mul_le_mul_of_nonneg_right (choose_ratio_lower_bound hm4_le) (by positivity)
  exact h_cyl_real.trans (measureReal_mono hsub)

/-- Counterexample to literal Lemma `\label{uniform}` when `β > 0` is allowed without `β < t`:
for every `c₁ > 0`, taking `t = 1`, `β = 1 + √(11 c₁)`, `δ = 1`, `γ = 1`, and the symmetric
two-point law `μ₀ = (1/2)(δ_{(0,0)} + δ_{(π,0)})`, the deviation probability at `U = 1` decays at
most like `(1/2) (2r)^{-10}` for `n = 2r ≥ 2000`, violating `C n^{-(t-β)²/c₁} = C n^{-11}`. -/
theorem lemma_uniform_literal_counterexample {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ¬ (∀ (μ₀ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ₀]
      {γ : ℝ}, 0 < γ → Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀ →
      ∀ {δ : ℝ}, 0 < δ → ∀ {t β : ℝ}, 0 < t → 0 < β →
        ∃ C > (0 : ℝ), ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
            iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
              μ.real {ω | ∃ U : ℝ, t * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ ≤
                ‖empiricalCharFun2D (fun k ↦ Y k ω) (diagVec U) - charFun μ₀ (diagVec U)‖} ≤
                C * (n : ℝ) ^ (-((t - β) ^ 2 / c₁))) := by
  intro h
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let x₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.pi, 0]
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp only [μ₀, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1
  have hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + (1 : ℝ))) μ₀ :=
    ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  let β : ℝ := 1 + Real.sqrt (11 * c₁)
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  obtain ⟨C, hC_pos, hbd⟩ := h μ₀ (γ := 1) zero_lt_one hInt (δ := 1) zero_lt_one (t := 1) (β := β)
    zero_lt_one hβ_pos
  let fairBool : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hfb_prob : IsProbabilityMeasure fairBool := by
    refine ⟨?_⟩
    simp only [fairBool, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1
  let μ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ ↦ fairBool)
  let g : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then x₁ else x₀
  let Y : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) := fun j ω ↦ g (ω j)
  have hY_indep : iIndepFun Y μ :=
    iIndepFun_infinitePi (X := fun _ ↦ g) fun _ ↦ measurable_of_finite _
  have hY_law : ∀ j, HasLaw (Y j) μ₀ μ := fun j ↦ by
    have hg_meas : Measurable g := measurable_of_finite g
    have hmap_eval : μ.map (fun ω : ℕ → Bool ↦ ω j) = fairBool :=
      Measure.infinitePi_map_eval (fun _ ↦ fairBool) j
    refine ⟨hg_meas.comp_aemeasurable (measurable_pi_apply j).aemeasurable, ?_⟩
    change Measure.map (g ∘ fun ω : ℕ → Bool ↦ ω j) μ = μ₀
    rw [← Measure.map_map hg_meas (measurable_pi_apply j), hmap_eval]
    dsimp only [fairBool]
    rw [Measure.map_add _ _ hg_meas, Measure.map_smul _ hg_meas.aemeasurable,
      Measure.map_smul _ hg_meas.aemeasurable,
      Measure.map_dirac' hg_meas, Measure.map_dirac' hg_meas]
    simp [g, μ₀]
  let r : ℕ := max 1000 (Nat.ceil C + 1)
  have hr_ge : 1000 ≤ r := le_max_left _ _
  have hC_lt_r : C < r :=
    (Nat.le_ceil C).trans_lt (by
      exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self (Nat.ceil C)) (le_max_right 1000 _))
  have h_upper := hbd (n := 2 * r) (by omega)
    (Y := fun k : Fin (2 * r) ↦ Y k.val)
    (hY_indep.precomp Fin.val_injective) (fun k ↦ hY_law k.val)
  have h_lower := uniform_counterexample_tail hr_ge
  have hexp_eq : -((1 - β) ^ 2 / c₁) = (-11 : ℝ) := by
    have hsq : (1 - β) ^ 2 = 11 * c₁ := by
      dsimp only [β]
      rw [show (1 : ℝ) - (1 + Real.sqrt (11 * c₁)) = -Real.sqrt (11 * c₁) by ring, neg_sq,
        Real.sq_sqrt (by positivity)]
    rw [hsq]; field_simp [hc₁.ne']
  have h_contra : C * ((2 * r : ℕ) : ℝ) ^ (-((1 - β) ^ 2 / c₁)) <
      (1 / 2 : ℝ) * ((2 * r : ℕ) : ℝ) ^ (-10 : ℝ) := by
    have h2r_pos : (0 : ℝ) < ((2 * r : ℕ) : ℝ) := by positivity
    rw [hexp_eq]
    have hsplit : ((2 * r : ℕ) : ℝ) ^ (-10 : ℝ) =
        ((2 * r : ℕ) : ℝ) * ((2 * r : ℕ) : ℝ) ^ (-11 : ℝ) := by
      conv_lhs => rw [show (-10 : ℝ) = 1 + (-11 : ℝ) by norm_num, Real.rpow_add h2r_pos,
        Real.rpow_one]
    have hr_real : (2 : ℝ) * C < ((2 * r : ℕ) : ℝ) := by push_cast; linarith
    rw [hsplit, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos h2r_pos _)
  linarith

private lemma sqrt_log_le_mul_sqrt {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.sqrt (Real.log n) ≤ c * Real.sqrt n := by
  refine ⟨max 1 (Nat.ceil ((4 / c ^ 2) ^ 2)), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let u : ℝ := Real.sqrt (Real.sqrt n)
  have hu_ge1 : 1 ≤ u := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by exact_mod_cast hn1))
  have hu4 : u ^ 4 = n := by
    have h1 : u ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = Real.sqrt n ^ 2 := by rw [h1]
      _ = n := Real.sq_sqrt hn_pos.le
  have hlog : Real.log n ≤ 4 * u := by
    rw [← hu4, Real.log_pow]
    have hle := Real.log_le_sub_one_of_pos (by linarith : 0 < u)
    push_cast; linarith
  have hsqrt_ge : 4 / c ^ 2 ≤ Real.sqrt n := by
    refine Real.le_sqrt_of_sq_le ?_
    have hceil : (4 / c ^ 2) ^ 2 ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right 1 _) hn)
    exact hceil
  have hc2n : Real.log n ≤ c ^ 2 * n := by
    have hu_sq : u ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h_u2 : u ≤ u ^ 2 := by nlinarith
    have h4u2 : 4 * u ^ 2 ≤ c ^ 2 * (u ^ 2 * u ^ 2) := by
      have h1 : 4 ≤ c ^ 2 * u ^ 2 := by
        rw [hu_sq]; exact (div_le_iff₀' (sq_pos_of_pos hc)).mp hsqrt_ge
      nlinarith [sq_nonneg u]
    calc Real.log n ≤ 4 * u := hlog
      _ ≤ 4 * u ^ 2 := by linarith
      _ ≤ c ^ 2 * (u ^ 2 * u ^ 2) := h4u2
      _ = c ^ 2 * n := by rw [← hu4]; ring
  exact (Real.sqrt_le_sqrt hc2n).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le])

private lemma norm_normalized_mul_logWeight_le {n : ℕ}
    (xvec : Fin n → EuclideanSpace ℝ (Fin 2)) (μ₀ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μ₀] {δ : ℝ} (hδ : 0 ≤ δ) (U : ℝ) :
    ‖normalizedEmpiricalCharFun xvec (charFun μ₀) (diagVec U)‖ * logWeight δ U ≤ √(n : ℝ) * 2 := by
  rw [normalizedEmpiricalCharFun_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hnorm : ‖empiricalCharFun2D xvec (diagVec U) - charFun μ₀ (diagVec U)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      linarith [norm_empiricalCharFun2D_le_one xvec (diagVec U),
        norm_charFun_le_one (μ := μ₀) (diagVec U)])
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))
    (logWeight_le_one hδ U) (logWeight_pos δ U).le (by positivity)).trans_eq (mul_one _)

private lemma weightedDiagSupNorm_eq_iSup_rat {n : ℕ}
    (xvec : Fin n → EuclideanSpace ℝ (Fin 2)) (μ₀ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μ₀] {δ : ℝ} (hδ : 0 < δ) :
    weightedDiagSupNorm δ (normalizedEmpiricalCharFun xvec (charFun μ₀)) =
      ⨆ q : ℚ,
        ‖normalizedEmpiricalCharFun xvec (charFun μ₀) (diagVec q)‖ * logWeight δ q := by
  rw [weightedDiagSupNorm_def]
  let g : ℝ → ℝ := fun U ↦
    ‖normalizedEmpiricalCharFun xvec (charFun μ₀) (diagVec U)‖ * logWeight δ U
  have hcont_diag : Continuous diagVec := by
    rw [show diagVec = fun U : ℝ ↦ WithLp.toLp 2 (![U, U] : Fin 2 → ℝ) from funext diagVec_def]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> exact continuous_id)
  have hcont_emp : Continuous (normalizedEmpiricalCharFun xvec (charFun μ₀)) := by
    rw [show normalizedEmpiricalCharFun xvec (charFun μ₀) = fun u ↦ (Real.sqrt n : ℂ) *
      ((n : ℂ)⁻¹ * (∑ j : Fin n, Complex.exp ((⟪u, xvec j⟫ : ℂ) * Complex.I)) -
        charFun μ₀ u) by ext u; rw [normalizedEmpiricalCharFun_def, empiricalCharFun2D_def]]
    have hcf : Continuous (charFun μ₀) := continuous_charFun; fun_prop
  have hcont_w : Continuous (logWeight δ) := by
    rw [show logWeight δ = fun U ↦ (Real.log (Real.exp 1 + |U|)) ^ (-(1 / 2 : ℝ) - δ) by
      ext U; exact logWeight_def δ U]
    exact Continuous.rpow_const ((continuous_const.add continuous_abs).log fun U ↦
      (add_pos_of_pos_of_nonneg (Real.exp_pos 1) (abs_nonneg U)).ne')
      fun U ↦ Or.inl (log_exp_add_abs_pos U).ne'
  have hcont_g : Continuous g := (hcont_emp.comp hcont_diag).norm.mul hcont_w
  have hbdd : BddAbove (Set.range g) := ⟨Real.sqrt n * 2, by
    rintro _ ⟨U, rfl⟩; exact norm_normalized_mul_logWeight_le xvec μ₀ hδ.le U⟩
  have hbdd_q : BddAbove (Set.range fun q : ℚ ↦ g q) :=
    hbdd.mono (Set.range_comp_subset_range ((↑) : ℚ → ℝ) g)
  refine le_antisymm (ciSup_le fun U ↦ ?_) (ciSup_le fun q ↦ le_ciSup hbdd (q : ℝ))
  by_contra! hlt
  obtain ⟨r, _, hr_ball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont_g) U hlt
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : U - r < U + r)
  exact (hr_ball (Metric.mem_ball.mpr
    (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩))).not_ge
    (le_ciSup hbdd_q q)

/-- Uniform-in-law sharp deviation bound on the diagonal `𝒜` with constant `C` depending only on
`(M₂, δ, t, β)`. -/
theorem lemma_uniform_diag_of_moment_le {M₂ : ℝ} (hM₂_nn : 0 ≤ M₂)
    {δ t β : ℝ} (hδ : 0 < δ) (hβ_pos : 0 < β) (hβ_lt : β < t) :
    ∃ C > (0 : ℝ), ∀ {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀],
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) μ₀ →
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 ∂μ₀ ≤ M₂) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
        iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
          μ.real {ω | ∃ U : ℝ, t * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ ≤
            ‖empiricalCharFun2D (fun k ↦ Y k ω) (diagVec U) - charFun μ₀ (diagVec U)‖} ≤
            C * (n : ℝ) ^ (-((t - β) ^ 2 / 32)) := by
  obtain ⟨E₀, hE₀_pos, hE₀_bd⟩ := thm_ecf_bound_of_moment_le hM₂_nn hδ
  have htb_pos : 0 < t - β := sub_pos.mpr hβ_lt
  obtain ⟨N₁, hN₁⟩ := sqrt_log_le_mul_sqrt (c := 32 / (276 * (t - β))) (by positivity)
  let N₀ : ℕ := max 2 (max (Nat.ceil (Real.exp ((2 * E₀ / β) ^ 2)) + 1) N₁)
  let e_exp : ℝ := (t - β) ^ 2 / 32
  have he_pos : 0 < e_exp := by positivity
  let C : ℝ := max 2 ((N₀ : ℝ) ^ e_exp)
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro μ₀ _ hsq_int hM₂_le Ω _ μ _ n hn Y hY_indep hY_law
  rcases lt_or_ge n N₀ with hn_lt | hn_ge
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hN₀_le : (n : ℝ) ^ e_exp ≤ C :=
      (Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hn_lt.le) he_pos.le).trans (le_max_right _ _)
    calc μ.real _ ≤ 1 := measureReal_le_one
      _ = (n : ℝ) ^ e_exp * (n : ℝ) ^ (-e_exp) := by
          rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
      _ ≤ C * (n : ℝ) ^ (-e_exp) := mul_le_mul_of_nonneg_right hN₀_le (by positivity)
  · have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn_ge
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    have hlog_ge : (2 * E₀ / β) ^ 2 ≤ Real.log n := by
      have hceil : Real.exp ((2 * E₀ / β) ^ 2) < n := by
        have hlt : Nat.ceil (Real.exp ((2 * E₀ / β) ^ 2)) < n :=
          lt_of_lt_of_le (Nat.lt_succ_self _)
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_ge))
        exact Nat.lt_of_ceil_lt hlt
      exact (Real.log_lt_log (Real.exp_pos _) hceil).le.trans' (by rw [Real.log_exp])
    have hE₀_le_β : 2 * E₀ ≤ β * Real.sqrt (Real.log n) := by
      have hsqrt := Real.le_sqrt_of_sq_le hlog_ge
      rwa [div_le_iff₀ hβ_pos, mul_comm _ β] at hsqrt
    let k_num : ℝ := t * Real.sqrt (Real.log n) - 2 * E₀
    have hk_num_ge : (t - β) * Real.sqrt (Real.log n) ≤ k_num := by
      dsimp only [k_num]; linarith
    have hk_num_pos : 0 < k_num :=
      lt_of_lt_of_le (mul_pos htb_pos (Real.sqrt_pos.mpr hlog_pos)) hk_num_ge
    let k : ℝ := k_num / Real.sqrt n
    have hk_pos : 0 < k := div_pos hk_num_pos (Real.sqrt_pos.mpr hn_pos)
    let πμ₀ : Measure (Fin n → EuclideanSpace ℝ (Fin 2)) := Measure.pi (fun _ : Fin n ↦ μ₀)
    let Φ : Ω → Fin n → EuclideanSpace ℝ (Fin 2) := fun ω j ↦ Y j ω
    have hΦ_aem : AEMeasurable Φ μ := aemeasurable_pi_iff.mpr fun j ↦ (hY_law j).aemeasurable
    have hmap : μ.map Φ = πμ₀ := by
      rw [hY_indep.map_fun_eq_pi_map (fun j ↦ (hY_law j).aemeasurable),
        show (fun j : Fin n ↦ μ.map (Y j)) = fun _ ↦ μ₀ from funext fun j ↦ (hY_law j).map_eq]
    let g : ℚ → EuclideanSpace ℝ (Fin 2) → ℂ := fun q x ↦
      (logWeight δ (q : ℝ) : ℂ) * Complex.exp ((⟪diagVec (q : ℝ), x⟫ : ℂ) * Complex.I)
    have hg_meas : ∀ q, Measurable (g q) := fun q ↦
      measurable_const.mul ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)).mul continuous_const)).measurable)
    have hg_bdd : ∀ q x, ‖g q x‖ ≤ 1 := fun q x ↦ by
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (logWeight_pos δ q).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact logWeight_le_one hδ.le q
    let m : ℚ → ℂ := fun q ↦ (logWeight δ (q : ℝ) : ℂ) * charFun μ₀ (diagVec q)
    have hX_indep : iIndepFun (fun i (xvec : Fin n → EuclideanSpace ℝ (Fin 2)) ↦ xvec i) πμ₀ :=
      iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
    have hX_mean : ∀ q i, ∫ xvec, g q (xvec i) ∂πμ₀ = m q := fun q i ↦ by
      have hmap_i : πμ₀.map (fun xvec : Fin n → EuclideanSpace ℝ (Fin 2) ↦ xvec i) = μ₀ :=
        (measurePreserving_eval (fun _ : Fin n ↦ μ₀) i).map_eq
      have heq := integral_map (μ := πμ₀)
        (φ := fun xvec : Fin n → EuclideanSpace ℝ (Fin 2) ↦ xvec i) (f := g q)
        (measurable_pi_apply i).aemeasurable
        (by rw [hmap_i]; exact (hg_meas q).aestronglyMeasurable)
      rw [← heq, hmap_i]
      dsimp only [g, m]
      rw [integral_const_mul, charFun_apply]
      congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [real_inner_comm]
    have hX_var : ∀ q i,
        ∫ xvec, ‖g q (xvec i) - ∫ xvec', g q (xvec' i) ∂πμ₀‖ ^ 2 ∂πμ₀ ≤ 1 ^ 2 := fun q i ↦
      (integral_norm_sub_mean_sq_le_one
        (show Measurable (fun xvec : Fin n → EuclideanSpace ℝ (Fin 2) ↦ g q (xvec i)) from
          (hg_meas q).comp (measurable_pi_apply i))
        (fun xvec ↦ hg_bdd q (xvec i))).trans_eq (by norm_num)
    let S_n : ℚ → (Fin n → EuclideanSpace ℝ (Fin 2)) → ℂ := fun q xvec ↦
      (n : ℂ)⁻¹ * ∑ i : Fin n, (g q (xvec i) - m q)
    let Z_π : (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ := fun xvec ↦ ⨆ q : ℚ, ‖S_n q xvec‖
    have hS_eq : ∀ q xvec,
        ‖S_n q xvec‖ = ‖empiricalCharFun2D xvec (diagVec q) - charFun μ₀ (diagVec q)‖ *
          logWeight δ q := fun q xvec ↦ by
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hS : S_n q xvec = (logWeight δ (q : ℝ) : ℂ) *
          (empiricalCharFun2D xvec (diagVec q) - charFun μ₀ (diagVec q)) := by
        dsimp only [S_n, g, m]
        have hterm : ∀ i : Fin n,
            (logWeight δ (q : ℝ) : ℂ) *
                Complex.exp ((⟪diagVec (q : ℝ), xvec i⟫ : ℂ) * Complex.I) -
              (logWeight δ (q : ℝ) : ℂ) * charFun μ₀ (diagVec q) =
              (logWeight δ (q : ℝ) : ℂ) *
                (Complex.exp ((⟪diagVec (q : ℝ), xvec i⟫ : ℂ) * Complex.I) -
                  charFun μ₀ (diagVec q)) := fun i ↦ (mul_sub _ _ _).symm
        simp_rw [hterm]
        rw [← Finset.mul_sum, mul_left_comm, empiricalCharFun2D_def, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
      rw [hS, norm_mul, Complex.norm_real, Real.norm_of_nonneg (logWeight_pos δ q).le, mul_comm]
    have hZ_eq : ∀ xvec, Real.sqrt n * Z_π xvec =
        weightedDiagSupNorm δ (normalizedEmpiricalCharFun xvec (charFun μ₀)) := fun xvec ↦ by
      rw [weightedDiagSupNorm_eq_iSup_rat xvec μ₀ hδ]
      dsimp only [Z_π]
      rw [Real.mul_iSup_of_nonneg (Real.sqrt_nonneg _)]
      congr 1; ext q
      rw [hS_eq, normalizedEmpiricalCharFun_def, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    have hZ_meas : Measurable Z_π := by
      refine Measurable.iSup fun q ↦ (Continuous.norm ?_).measurable
      have hfn : S_n q = fun xvec ↦ (n : ℂ)⁻¹ *
          ∑ i : Fin n, ((logWeight δ (q : ℝ) : ℂ) *
            Complex.exp ((⟪diagVec (q : ℝ), xvec i⟫ : ℂ) * Complex.I) - m q) := rfl
      rw [hfn]; fun_prop
    have hE_Z : ∫ xvec', Z_π xvec' ∂πμ₀ ≤ E₀ / Real.sqrt n := by
      have hW_bd := hE₀_bd hsq_int hM₂_le hn hX_indep (fun j ↦
        ⟨(measurable_pi_apply j).aemeasurable,
          (measurePreserving_eval (fun _ : Fin n ↦ μ₀) j).map_eq⟩)
      have hW_eq : (fun xvec' ↦
          weightedDiagSupNorm δ (normalizedEmpiricalCharFun xvec' (charFun μ₀))) =
          fun xvec' ↦ Real.sqrt n * Z_π xvec' := funext fun xvec' ↦ (hZ_eq xvec').symm
      rw [hW_eq, integral_const_mul] at hW_bd
      exact (le_div_iff₀' (Real.sqrt_pos.mpr hn_pos)).mpr hW_bd
    let A_π : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
      {xvec | (1 + 1) * ∫ xvec', Z_π xvec' ∂πμ₀ + k ≤ Z_π xvec}
    have hA_meas : MeasurableSet A_π := measurableSet_le measurable_const hZ_meas
    have hsub : {ω | ∃ U : ℝ, t * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ ≤
        ‖empiricalCharFun2D (fun j ↦ Y j ω) (diagVec U) - charFun μ₀ (diagVec U)‖} ⊆
        Φ ⁻¹' A_π := by
      rintro ω ⟨U, hU⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, A_π]
      have h1 :
          (1 + (1 : ℝ)) * ∫ xvec', Z_π xvec' ∂πμ₀ + k ≤ t * Real.sqrt (Real.log n / n) := by
        have h_rhs : t * Real.sqrt (Real.log n / n) = t * Real.sqrt (Real.log n) / Real.sqrt n :=
          by rw [Real.sqrt_div hlog_pos.le]; ring
        rw [h_rhs]
        dsimp only [k, k_num]
        linarith [mul_le_mul_of_nonneg_left hE_Z (by norm_num : (0 : ℝ) ≤ 2),
          show 2 * (E₀ / Real.sqrt n) + (t * Real.sqrt (Real.log n) - 2 * E₀) / Real.sqrt n =
            t * Real.sqrt (Real.log n) / Real.sqrt n by ring]
      have h2 : t * Real.sqrt (Real.log n / n) ≤ Z_π (Φ ω) := by
        have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
        rw [← mul_le_mul_iff_right₀ hsqrt_pos, hZ_eq (Φ ω)]
        have hU_mul := mul_le_mul_of_nonneg_right hU (logWeight_pos δ U).le
        rw [mul_assoc, inv_mul_cancel₀ (logWeight_pos δ U).ne', mul_one] at hU_mul
        have hU_sqrt := mul_le_mul_of_nonneg_right hU_mul hsqrt_pos.le
        have hlhs_r : Real.sqrt n * (t * Real.sqrt (Real.log n / n)) ≤
            ‖normalizedEmpiricalCharFun (Φ ω) (charFun μ₀) (diagVec U)‖ * logWeight δ U := by
          rw [normalizedEmpiricalCharFun_def, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hsqrt_pos.le]
          calc Real.sqrt n * (t * Real.sqrt (Real.log n / n))
              = t * Real.sqrt (Real.log n / n) * Real.sqrt n := by ring
            _ ≤ ‖empiricalCharFun2D (Φ ω) (diagVec U) - charFun μ₀ (diagVec U)‖ *
                  logWeight δ U * Real.sqrt n := hU_sqrt
            _ = Real.sqrt n * ‖empiricalCharFun2D (Φ ω) (diagVec U) - charFun μ₀ (diagVec U)‖ *
                  logWeight δ U := by ring
        have hbdd : BddAbove (Set.range fun U' : ℝ ↦
            ‖normalizedEmpiricalCharFun (Φ ω) (charFun μ₀) (diagVec U')‖ * logWeight δ U') :=
          ⟨Real.sqrt n * 2,
            by rintro _ ⟨U', rfl⟩; exact norm_normalized_mul_logWeight_le (Φ ω) μ₀ hδ.le U'⟩
        have h_sup := hlhs_r.trans (le_ciSup hbdd U)
        rwa [← weightedDiagSupNorm_def] at h_sup
      exact h1.trans h2
    have hprob_sub : μ.real {ω | ∃ U : ℝ, t * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ ≤
        ‖empiricalCharFun2D (fun j ↦ Y j ω) (diagVec U) - charFun μ₀ (diagVec U)‖} ≤
        πμ₀.real A_π := by
      refine (measureReal_mono hsub).trans_eq ?_
      rw [Measure.real, Measure.real, ← hmap, Measure.map_apply_of_aemeasurable hΦ_aem hA_meas]
    have htal := lemma_talagrand_explicit (μ := πμ₀) hn
      (fun i ↦ measurable_pi_apply i) hX_indep hg_meas hX_mean zero_lt_one hg_bdd zero_lt_one
      hX_var zero_lt_one hk_pos
    have h_tal_clean : πμ₀.real A_π ≤
        2 * Real.exp (-(n : ℝ) * min (k ^ 2 / 32) (k / 276)) := by
      have h276 : (8 : ℝ) * (2.5 + 32 / 1) * 1 = 276 := by norm_num
      simpa only [one_pow, mul_one, h276] using htal
    have hmin1 : e_exp * Real.log n ≤ (n : ℝ) * (k ^ 2 / 32) := by
      have hsq : (t - β) ^ 2 * Real.log n ≤ k_num ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hk_num_ge 2
        rwa [mul_pow, Real.sq_sqrt hlog_pos.le] at h1
      have hnk : (n : ℝ) * (k ^ 2 / 32) = k_num ^ 2 / 32 := by
        dsimp only [k]; rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
      rw [hnk]; dsimp only [e_exp]; linarith
    have hmin2 : e_exp * Real.log n ≤ (n : ℝ) * (k / 276) := by
      have hN₁_n : N₁ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge)
      have hlog_sqrt := hN₁ n hN₁_n
      have hmul :
          (t - β) ^ 2 / 32 * Real.sqrt (Real.log n) ≤ (t - β) / 276 * Real.sqrt n := by
        have h1 :=
          mul_le_mul_of_nonneg_left hlog_sqrt (show (0 : ℝ) ≤ (t - β) ^ 2 / 32 by positivity)
        refine h1.trans_eq ?_
        field_simp [htb_pos.ne']
      have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (Real.log n))
      rw [mul_assoc, Real.mul_self_sqrt hlog_pos.le] at hmul2
      have hnk : (n : ℝ) * (k / 276) = Real.sqrt n * k_num / 276 := by
        dsimp only [k]
        calc (n : ℝ) * (k_num / Real.sqrt n / 276)
            = (Real.sqrt n * Real.sqrt n) * (k_num / Real.sqrt n / 276) := by
              rw [Real.mul_self_sqrt hn_pos.le]
          _ = Real.sqrt n * k_num / 276 := by
              field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
      rw [hnk]; dsimp only [e_exp]
      nlinarith [Real.sqrt_nonneg n]
    have hmin : e_exp * Real.log n ≤ (n : ℝ) * min (k ^ 2 / 32) (k / 276) := by
      rw [mul_min_of_nonneg _ _ hn_pos.le]
      exact le_min hmin1 hmin2
    have hexp_le : 2 * Real.exp (-(n : ℝ) * min (k ^ 2 / 32) (k / 276)) ≤
        2 * (n : ℝ) ^ (-e_exp) := by
      rw [Real.rpow_def_of_pos hn_pos]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      linarith
    exact hprob_sub.trans (h_tal_clean.trans (hexp_le.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity))))

private lemma integrable_sq_of_rpow_two_add {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ₀] {γ : ℝ} (hγ : 0 < γ)
    (hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) μ₀ := by
  refine ((integrable_const (1 : ℝ)).add hInt).mono'
    (continuous_norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; change ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ (2 + γ)
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · linarith [pow_le_one₀ (norm_nonneg x) hx (n := 2),
      show (0 : ℝ) ≤ ‖x‖ ^ (2 + γ) by positivity]
  · linarith [Real.rpow_two ‖x‖ ▸ Real.rpow_le_rpow_of_exponent_le hx.le (by linarith : 2 ≤ 2 + γ)]

/-- Uniform sharp deviation bound on the diagonal `𝒜` for `0 < β < t` and `(2 + γ)`-integrable
`μ₀` (`\label{uniform}`, `L295-302`). -/
theorem lemma_uniform_diag {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀]
    {γ : ℝ} (hγ : 0 < γ)
    (hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀)
    {δ t β : ℝ} (hδ : 0 < δ) (hβ_pos : 0 < β) (hβ_lt : β < t) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
      iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
        μ.real {ω | ∃ U : ℝ, t * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ ≤
          ‖empiricalCharFun2D (fun k ↦ Y k ω) (diagVec U) - charFun μ₀ (diagVec U)‖} ≤
          C * (n : ℝ) ^ (-((t - β) ^ 2 / 32)) := by
  obtain ⟨C, hC_pos, hbd⟩ := lemma_uniform_diag_of_moment_le
    (integral_nonneg fun _ ↦ sq_nonneg _) hδ hβ_pos hβ_lt
  exact ⟨C, hC_pos, fun {Ω} _ μ _ n hn Y hY_indep hY_law ↦
    hbd (integrable_sq_of_rpow_two_add hγ hInt) le_rfl hn hY_indep hY_law⟩

/-- Uniform-in-law sharp deviation bound on the anti-diagonal `𝒜̃` with constant `C` depending only
on `(M₂, δ, t, β)`. -/
theorem lemma_uniform_antiDiag_of_moment_le {M₂ : ℝ} (hM₂_nn : 0 ≤ M₂)
    {δ t β : ℝ} (hδ : 0 < δ) (hβ_pos : 0 < β) (hβ_lt : β < t) :
    ∃ C > (0 : ℝ), ∀ {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀],
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) μ₀ →
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 ∂μ₀ ≤ M₂) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
        iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
          μ.real {ω | ∃ U : ℝ, t * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ ≤
            ‖empiricalCharFun2D (fun k ↦ Y k ω) (antiDiagVec U) -
              charFun μ₀ (antiDiagVec U)‖} ≤
            C * (n : ℝ) ^ (-((t - β) ^ 2 / 32)) := by
  obtain ⟨C, hC_pos, hbound⟩ := lemma_uniform_diag_of_moment_le hM₂_nn hδ hβ_pos hβ_lt
  refine ⟨C, hC_pos, fun {μ₀} _ hsq_int hM₂_le {Ω} _ μ _ n hn Y hY_indep hY_law ↦ ?_⟩
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 2)) := μ₀.map flipSecond
  have : IsProbabilityMeasure ν₀ := inferInstance
  have hsq_ν : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) ν₀ := by
    refine (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
      flipSecond_measurable.aemeasurable).mpr ?_
    exact hsq_int.congr (ae_of_all _ fun x ↦ by simp [Function.comp_apply, norm_flipSecond])
  have hM₂_ν : ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 ∂ν₀ ≤ M₂ := by
    dsimp only [ν₀]
    rw [integral_map (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
      flipSecond_measurable.aemeasurable
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2).aestronglyMeasurable]
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x ↦ ?_))) hM₂_le
    simp [norm_flipSecond]
  let Z : Fin n → Ω → EuclideanSpace ℝ (Fin 2) := fun j ω ↦ flipSecond (Y j ω)
  have hZ_indep : iIndepFun Z μ :=
    hY_indep.comp (fun _ ↦ flipSecond) fun _ ↦ flipSecond_measurable
  have hZ_law : ∀ j, HasLaw (Z j) ν₀ μ := fun j ↦ by
    refine ⟨flipSecond_measurable.comp_aemeasurable (hY_law j).aemeasurable, ?_⟩
    change Measure.map (flipSecond ∘ Y j) μ = μ₀.map flipSecond
    rw [← AEMeasurable.map_map_of_aemeasurable flipSecond_measurable.aemeasurable
      (hY_law j).aemeasurable, (hY_law j).map_eq]
  have hcf : ∀ U : ℝ, charFun ν₀ (diagVec U) = charFun μ₀ (antiDiagVec U) := fun U ↦ by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp ((⟪x, diagVec U⟫ : ℂ) * Complex.I)) := by fun_prop
    rw [charFun_apply, integral_map flipSecond_measurable.aemeasurable hcont.aestronglyMeasurable,
      charFun_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [real_inner_comm, inner_diagVec_flipSecond, real_inner_comm]
  have hemp : ∀ ω U, empiricalCharFun2D (fun k ↦ Z k ω) (diagVec U) =
      empiricalCharFun2D (fun k ↦ Y k ω) (antiDiagVec U) := fun ω U ↦ by
    rw [empiricalCharFun2D_def, empiricalCharFun2D_def]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Z]; rw [inner_diagVec_flipSecond]
  simpa only [hemp, hcf] using hbound hsq_ν hM₂_ν hn hZ_indep hZ_law

/-- Anti-diagonal version of `lemma_uniform_diag`: for `0 < β < t` and `(2 + γ)`-integrable
`μ₀`, the uniform deviation probability on `{(U, -U) : U ∈ ℝ}` is bounded by
`C * n ^ (-((t - β)² / 32))`. -/
theorem lemma_uniform_antiDiag {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀]
    {γ : ℝ} (hγ : 0 < γ)
    (hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀)
    {δ t β : ℝ} (hδ : 0 < δ) (hβ_pos : 0 < β) (hβ_lt : β < t) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
      iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
        μ.real {ω | ∃ U : ℝ, t * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ ≤
          ‖empiricalCharFun2D (fun k ↦ Y k ω) (antiDiagVec U) - charFun μ₀ (antiDiagVec U)‖} ≤
          C * (n : ℝ) ^ (-((t - β) ^ 2 / 32)) := by
  obtain ⟨C, hC_pos, hbd⟩ := lemma_uniform_antiDiag_of_moment_le
    (integral_nonneg fun _ ↦ sq_nonneg _) hδ hβ_pos hβ_lt
  exact ⟨C, hC_pos, fun {Ω} _ μ _ n hn Y hY_indep hY_law ↦
    hbd (integrable_sq_of_rpow_two_add hγ hInt) le_rfl hn hY_indep hY_law⟩

/-! ### 3. Favorable Events (`\label{set}`) -/

private lemma continuous_diagVec_ucf : Continuous diagVec := by
  rw [show diagVec = fun U : ℝ ↦ WithLp.toLp 2 (![U, U] : Fin 2 → ℝ) from funext diagVec_def]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> exact continuous_id)

private lemma continuous_antiDiagVec_ucf : Continuous antiDiagVec := by
  rw [show antiDiagVec = fun U : ℝ ↦ WithLp.toLp 2 (![U, -U] : Fin 2 → ℝ) from
    funext antiDiagVec_def]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_id
      · exact continuous_neg)

private lemma continuous_logWeight_ucf (δ : ℝ) : Continuous (logWeight δ) := by
  rw [show logWeight δ = fun U ↦ (Real.log (Real.exp 1 + |U|)) ^ (-(1 / 2 : ℝ) - δ) from
    funext (logWeight_def δ)]
  exact Continuous.rpow_const ((continuous_const.add continuous_abs).log fun U ↦
    (add_pos_of_pos_of_nonneg (Real.exp_pos 1) (abs_nonneg U)).ne')
    fun U ↦ Or.inl (log_exp_add_abs_pos U).ne'

private lemma continuous_empiricalCharFun2D {n : ℕ}
    (xvec : Fin n → EuclideanSpace ℝ (Fin 2)) : Continuous (empiricalCharFun2D xvec) := by
  rw [show empiricalCharFun2D xvec = fun u ↦
      (n : ℂ)⁻¹ * ∑ j : Fin n, Complex.exp ((⟪u, xvec j⟫ : ℂ) * Complex.I) from
    funext (empiricalCharFun2D_def xvec)]
  fun_prop

private lemma forall_real_le_iff_rat {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) :
    (∀ U : ℝ, g U ≤ c) ↔ ∀ q : ℚ, g q ≤ c := by
  refine ⟨fun h q ↦ h q, fun hq U ↦ ?_⟩
  by_contra! hlt
  obtain ⟨r, _, hr⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hg) U hlt
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : U - r < U + r)
  have hmem : (q : ℝ) ∈ Metric.ball U r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  exact (lt_irrefl c) ((hr hmem).trans_le (hq q))

/-- Favorable event `ℰ` on the diagonal `𝒜` (`\label{set}`): for every `U : ℝ`,
`‖φ̂_n(U, U) - φ(U, U)‖ ≤ (κ / 4) * √(log n / n) * (w(U))⁻¹`. -/
def favorableEventDiag {Ω : Type*} (κ δ : ℝ) {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)) : Set Ω :=
  {ω | ∀ U : ℝ, ‖empiricalCharFun2D (fun k ↦ Y k ω) (diagVec U) - φ (diagVec U)‖ ≤
    (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹}

lemma favorableEventDiag_def {Ω : Type*} (κ δ : ℝ) {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)) :
    favorableEventDiag κ δ φ Y =
      {ω | ∀ U : ℝ, ‖empiricalCharFun2D (fun k ↦ Y k ω) (diagVec U) - φ (diagVec U)‖ ≤
        (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹} := by rfl

@[simp]
theorem mem_favorableEventDiag_iff {Ω : Type*} {κ δ : ℝ} {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)} {ω : Ω} :
    ω ∈ favorableEventDiag κ δ φ Y ↔
      ∀ U : ℝ, ‖empiricalCharFun2D (fun k ↦ Y k ω) (diagVec U) - φ (diagVec U)‖ ≤
        (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ := Iff.rfl

/-- Favorable event `ℰ̃` on the anti-diagonal `𝒜̃` (`\label{set}`): for every `U : ℝ`,
`‖φ̂_n(U, -U) - φ(U, -U)‖ ≤ (κ / 4) * √(log n / n) * (w(U))⁻¹`. -/
def favorableEventAntiDiag {Ω : Type*} (κ δ : ℝ) {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)) : Set Ω :=
  {ω | ∀ U : ℝ, ‖empiricalCharFun2D (fun k ↦ Y k ω) (antiDiagVec U) - φ (antiDiagVec U)‖ ≤
    (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹}

lemma favorableEventAntiDiag_def {Ω : Type*} (κ δ : ℝ) {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)) :
    favorableEventAntiDiag κ δ φ Y =
      {ω | ∀ U : ℝ, ‖empiricalCharFun2D (fun k ↦ Y k ω) (antiDiagVec U) - φ (antiDiagVec U)‖ ≤
        (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹} := by rfl

@[simp]
theorem mem_favorableEventAntiDiag_iff {Ω : Type*} {κ δ : ℝ} {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)} {ω : Ω} :
    ω ∈ favorableEventAntiDiag κ δ φ Y ↔
      ∀ U : ℝ, ‖empiricalCharFun2D (fun k ↦ Y k ω) (antiDiagVec U) - φ (antiDiagVec U)‖ ≤
        (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ := Iff.rfl

/-- Countable rational characterization of `favorableEventDiag` when `φ` is continuous. -/
theorem favorableEventDiag_eq_iInter_rat {Ω : Type*} (κ δ : ℝ) {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : Continuous φ)
    (Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)) :
    favorableEventDiag κ δ φ Y = ⋂ q : ℚ,
      {ω | ‖empiricalCharFun2D (fun k ↦ Y k ω) (diagVec q) - φ (diagVec q)‖ ≤
        (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ q)⁻¹} := by
  ext ω
  simp only [mem_favorableEventDiag_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  let g : ℝ → ℝ := fun U ↦
    ‖empiricalCharFun2D (fun k ↦ Y k ω) (diagVec U) - φ (diagVec U)‖ * logWeight δ U
  have hg : Continuous g :=
    (((continuous_empiricalCharFun2D _).comp continuous_diagVec_ucf).sub
      (hφ.comp continuous_diagVec_ucf)).norm.mul (continuous_logWeight_ucf δ)
  have heq : ∀ U : ℝ, (‖empiricalCharFun2D (fun k ↦ Y k ω) (diagVec U) - φ (diagVec U)‖ ≤
      (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹) ↔
      g U ≤ (κ / 4) * Real.sqrt (Real.log n / n) := fun U ↦ by
    have hw := logWeight_pos δ U
    dsimp only [g]
    calc _ ↔ ‖empiricalCharFun2D (fun k ↦ Y k ω) (diagVec U) - φ (diagVec U)‖ * logWeight δ U ≤
            ((κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹) * logWeight δ U :=
          (mul_le_mul_iff_left₀ hw).symm
      _ ↔ g U ≤ (κ / 4) * Real.sqrt (Real.log n / n) := by
          rw [mul_assoc, inv_mul_cancel₀ hw.ne', mul_one]
  simp_rw [heq]
  exact forall_real_le_iff_rat hg _

/-- Countable rational characterization of `favorableEventAntiDiag` when `φ` is continuous. -/
theorem favorableEventAntiDiag_eq_iInter_rat {Ω : Type*} (κ δ : ℝ) {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : Continuous φ)
    (Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)) :
    favorableEventAntiDiag κ δ φ Y = ⋂ q : ℚ,
      {ω | ‖empiricalCharFun2D (fun k ↦ Y k ω) (antiDiagVec q) - φ (antiDiagVec q)‖ ≤
        (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ q)⁻¹} := by
  ext ω
  simp only [mem_favorableEventAntiDiag_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  let g : ℝ → ℝ := fun U ↦
    ‖empiricalCharFun2D (fun k ↦ Y k ω) (antiDiagVec U) - φ (antiDiagVec U)‖ * logWeight δ U
  have hg : Continuous g :=
    (((continuous_empiricalCharFun2D _).comp continuous_antiDiagVec_ucf).sub
      (hφ.comp continuous_antiDiagVec_ucf)).norm.mul (continuous_logWeight_ucf δ)
  have heq : ∀ U : ℝ, (‖empiricalCharFun2D (fun k ↦ Y k ω) (antiDiagVec U) -
      φ (antiDiagVec U)‖ ≤ (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹) ↔
      g U ≤ (κ / 4) * Real.sqrt (Real.log n / n) := fun U ↦ by
    have hw := logWeight_pos δ U
    dsimp only [g]
    calc _ ↔ ‖empiricalCharFun2D (fun k ↦ Y k ω) (antiDiagVec U) - φ (antiDiagVec U)‖ *
              logWeight δ U ≤
            ((κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹) * logWeight δ U :=
          (mul_le_mul_iff_left₀ hw).symm
      _ ↔ g U ≤ (κ / 4) * Real.sqrt (Real.log n / n) := by
          rw [mul_assoc, inv_mul_cancel₀ hw.ne', mul_one]
  simp_rw [heq]
  exact forall_real_le_iff_rat hg _

/-- Measurability of `favorableEventDiag` when `φ` is continuous and each `Y j` is measurable.
-/
theorem measurableSet_favorableEventDiag {Ω : Type*} [MeasurableSpace Ω] (κ δ : ℝ) {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : Continuous φ)
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)} (hY : ∀ j, Measurable (Y j)) :
    MeasurableSet (favorableEventDiag κ δ φ Y) := by
  rw [favorableEventDiag_eq_iInter_rat κ δ hφ Y]
  refine MeasurableSet.iInter fun q ↦ measurableSet_le ?_ measurable_const
  refine continuous_norm.measurable.comp (Measurable.sub ?_ measurable_const)
  have hdef : (fun ω ↦ empiricalCharFun2D (fun k ↦ Y k ω) (diagVec q)) = fun ω ↦
      (n : ℂ)⁻¹ * ∑ j : Fin n, Complex.exp ((⟪diagVec q, Y j ω⟫ : ℂ) * Complex.I) := by
    ext ω; exact empiricalCharFun2D_def _ _
  rw [hdef]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.inner continuous_id)).mul continuous_const)).measurable).comp (hY j)

/-- Measurability of `favorableEventAntiDiag` when `φ` is continuous and each `Y j` is
measurable. -/
theorem measurableSet_favorableEventAntiDiag {Ω : Type*} [MeasurableSpace Ω] (κ δ : ℝ) {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : Continuous φ)
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)} (hY : ∀ j, Measurable (Y j)) :
    MeasurableSet (favorableEventAntiDiag κ δ φ Y) := by
  rw [favorableEventAntiDiag_eq_iInter_rat κ δ hφ Y]
  refine MeasurableSet.iInter fun q ↦ measurableSet_le ?_ measurable_const
  refine continuous_norm.measurable.comp (Measurable.sub ?_ measurable_const)
  have hdef : (fun ω ↦ empiricalCharFun2D (fun k ↦ Y k ω) (antiDiagVec q)) = fun ω ↦
      (n : ℂ)⁻¹ * ∑ j : Fin n, Complex.exp ((⟪antiDiagVec q, Y j ω⟫ : ℂ) * Complex.I) := by
    ext ω; exact empiricalCharFun2D_def _ _
  rw [hdef]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.inner continuous_id)).mul continuous_const)).measurable).comp (hY j)

/-- Uniform-in-law version of Lemma `\label{set}` (`L304-318`): for `p ≥ 1/2`, `β > 0`, and
`κ ≥ 4(√(32p) + β)`, there exists `C > 0` depending only on `(M₂, δ, p, β, κ)` such that
`ℰᶜ` and `ℰ̃ᶜ` have probability at most `C n^{-p}` uniformly over laws with `E[‖X‖²] ≤ M₂`. -/
theorem lemma_set_of_moment_le {M₂ : ℝ} (hM₂_nn : 0 ≤ M₂) {δ p β κ : ℝ} (hδ : 0 < δ)
    (hp : 1 / 2 ≤ p) (hβ : 0 < β) (hκ : 4 * (Real.sqrt (32 * p) + β) ≤ κ) :
    ∃ C > (0 : ℝ), ∀ {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀],
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) μ₀ →
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 ∂μ₀ ≤ M₂) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
        iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
          μ.real (favorableEventDiag κ δ (charFun μ₀) Y)ᶜ ≤ C * (n : ℝ) ^ (-p) ∧
          μ.real (favorableEventAntiDiag κ δ (charFun μ₀) Y)ᶜ ≤ C * (n : ℝ) ^ (-p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hsqrt_pos : 0 < Real.sqrt (32 * p) := Real.sqrt_pos.mpr (by positivity)
  have hβ_lt : β < κ / 4 := by linarith
  have hexp_le : p ≤ (κ / 4 - β) ^ 2 / 32 := by
    have hsq := pow_le_pow_left₀ hsqrt_pos.le (by linarith : Real.sqrt (32 * p) ≤ κ / 4 - β) 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith
  obtain ⟨Cd, hCd_pos, hbd⟩ := lemma_uniform_diag_of_moment_le hM₂_nn hδ hβ hβ_lt
  obtain ⟨Ca, hCa_pos, hba⟩ := lemma_uniform_antiDiag_of_moment_le hM₂_nn hδ hβ hβ_lt
  refine ⟨max Cd Ca, lt_of_lt_of_le hCd_pos (le_max_left _ _),
    fun {μ₀} _ hsq_int hM₂_le {Ω} _ μ _ n hn Y hY_indep hY_law ↦ ?_⟩
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ (-((κ / 4 - β) ^ 2 / 32)) ≤ (n : ℝ) ^ (-p) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (neg_le_neg hexp_le)
  refine ⟨?_, ?_⟩
  · have hsub : (favorableEventDiag κ δ (charFun μ₀) Y)ᶜ ⊆
        {ω | ∃ U : ℝ, (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ ≤
          ‖empiricalCharFun2D (fun k ↦ Y k ω) (diagVec U) - charFun μ₀ (diagVec U)‖} := by
      rintro ω hω
      rw [Set.mem_compl_iff, mem_favorableEventDiag_iff, not_forall] at hω
      obtain ⟨U, hU⟩ := hω
      exact ⟨U, le_of_not_ge hU⟩
    exact (measureReal_mono hsub).trans ((hbd hsq_int hM₂_le hn hY_indep hY_law).trans
      (mul_le_mul (le_max_left _ _) hpow (by positivity) (by positivity)))
  · have hsub : (favorableEventAntiDiag κ δ (charFun μ₀) Y)ᶜ ⊆
        {ω | ∃ U : ℝ, (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ ≤
          ‖empiricalCharFun2D (fun k ↦ Y k ω) (antiDiagVec U) -
            charFun μ₀ (antiDiagVec U)‖} := by
      rintro ω hω
      rw [Set.mem_compl_iff, mem_favorableEventAntiDiag_iff, not_forall] at hω
      obtain ⟨U, hU⟩ := hω
      exact ⟨U, le_of_not_ge hU⟩
    exact (measureReal_mono hsub).trans ((hba hsq_int hM₂_le hn hY_indep hY_law).trans
      (mul_le_mul (le_max_right _ _) hpow (by positivity) (by positivity)))

/-- Lemma `\label{set}` (`L304-318`): for `p ≥ 1/2`, `β > 0`, and `κ ≥ 4(√(32p) + β)`, both
favorable events `ℰ` (`favorableEventDiag`) and `ℰ̃` (`favorableEventAntiDiag`) fail with
probability at most `C n^{-p}`. -/
theorem lemma_set {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀]
    {γ : ℝ} (hγ : 0 < γ)
    (hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀)
    {δ p β κ : ℝ} (hδ : 0 < δ) (hp : 1 / 2 ≤ p) (hβ : 0 < β)
    (hκ : 4 * (Real.sqrt (32 * p) + β) ≤ κ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
      iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
        μ.real (favorableEventDiag κ δ (charFun μ₀) Y)ᶜ ≤ C * (n : ℝ) ^ (-p) ∧
        μ.real (favorableEventAntiDiag κ δ (charFun μ₀) Y)ᶜ ≤ C * (n : ℝ) ^ (-p) := by
  obtain ⟨C, hC_pos, hbd⟩ := lemma_set_of_moment_le
    (integral_nonneg fun _ ↦ sq_nonneg _) hδ hp hβ hκ
  exact ⟨C, hC_pos, fun {Ω} _ μ _ n hn Y hY_indep hY_law ↦
    hbd (integrable_sq_of_rpow_two_add hγ hInt) le_rfl hn hY_indep hY_law⟩

/-- Uniform-in-law joint complement bound `ℙ[(ℰ ∩ ℰ̃)ᶜ] ≤ C n^{-p}` with constant `C` depending
only on `(M₂, δ, p, β, κ)`. -/
theorem lemma_set_inter_of_moment_le {M₂ : ℝ} (hM₂_nn : 0 ≤ M₂) {δ p β κ : ℝ} (hδ : 0 < δ)
    (hp : 1 / 2 ≤ p) (hβ : 0 < β) (hκ : 4 * (Real.sqrt (32 * p) + β) ≤ κ) :
    ∃ C > (0 : ℝ), ∀ {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀],
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) μ₀ →
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 ∂μ₀ ≤ M₂) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
        iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
          μ.real ((favorableEventDiag κ δ (charFun μ₀) Y ∩
            favorableEventAntiDiag κ δ (charFun μ₀) Y)ᶜ) ≤ C * (n : ℝ) ^ (-p) := by
  obtain ⟨C₀, hC₀_pos, hbd⟩ := lemma_set_of_moment_le hM₂_nn hδ hp hβ hκ
  refine ⟨2 * C₀, by positivity, fun {μ₀} _ hsq_int hM₂_le {Ω} _ μ _ n hn Y hY_indep hY_law ↦ ?_⟩
  obtain ⟨hd, ha⟩ := hbd hsq_int hM₂_le hn hY_indep hY_law
  rw [Set.compl_inter]
  exact (measureReal_union_le _ _).trans (by linarith)

/-- Joint complement bound `ℙ[(ℰ ∩ ℰ̃)ᶜ] ≤ C n^{-p}` from `lemma_set`. -/
theorem lemma_set_inter {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀]
    {γ : ℝ} (hγ : 0 < γ)
    (hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀)
    {δ p β κ : ℝ} (hδ : 0 < δ) (hp : 1 / 2 ≤ p) (hβ : 0 < β)
    (hκ : 4 * (Real.sqrt (32 * p) + β) ≤ κ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
      iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
        μ.real ((favorableEventDiag κ δ (charFun μ₀) Y ∩
          favorableEventAntiDiag κ δ (charFun μ₀) Y)ᶜ) ≤ C * (n : ℝ) ^ (-p) := by
  obtain ⟨C₀, hC₀_pos, hbd⟩ := lemma_set hγ hInt hδ hp hβ hκ
  refine ⟨2 * C₀, by positivity, fun {Ω} _ μ _ n hn Y hY_indep hY_law ↦ ?_⟩
  obtain ⟨hd, ha⟩ := hbd hn hY_indep hY_law
  rw [Set.compl_inter]
  exact (measureReal_union_le _ _).trans (by linarith)

end Papers.arxiv_2011_12697
