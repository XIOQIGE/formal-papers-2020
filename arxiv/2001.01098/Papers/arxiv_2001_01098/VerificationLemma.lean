module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Kamm, Stefano Pagliarani, Andrea
   Pascucci, "On the Stochastic Magnus Expansion and Its Application to SPDEs",
   arXiv:2001.01098v5 (2022-05-19), https://arxiv.org/abs/2001.01098, DOI:
   https://doi.org/10.1007/s10915-021-01633-6. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2001_01098.MagnusRecursion
public import Papers.arxiv_2001_01098.MatrixLogarithmAnalytic
public import Papers.arxiv_2001_01098.PolydiscCauchy
public import Papers.arxiv_2001_01098.RawHittingTime
public import Papers.arxiv_2001_01098.StoppedLogarithmicSDE

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultiIto
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.NNRat.Encodable
import TauCeti.Probability.Process.StochasticInterval

/-!
# Verification Lemma for the Bivariate Stochastic Magnus Expansion

Bivariate verification lemma (`verification_magnusBivTerm`, `\label{lem:verification}`) for
Kamm, Pagliarani, and Pascucci, *On the stochastic Magnus expansion and its application to SPDEs*
(`arXiv:2001.01098v5`), building on `PolydiscCauchy` and `MagnusRecursion`.

All proofs use standard Lean axioms.

## Main declarations

- `Papers.arxiv_2001_01098.verification_magnusBivTerm`

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`):
  Lemma `\label{lem:verification}` (`verification_magnusBivTerm`) for the proof of Theorem
  `\label{th:convergence}` Part (ii).
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-! ### Verification Lemma (`\label{lem:verification}`) -/

section VerificationLemma

private lemma abs_entry_le_opNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (r c : Fin d) :
    |M r c| ≤ ‖M‖ := by
  let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single c (1 : ℝ))
  have he : ‖e‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [EuclideanSpace.norm_sq_eq, one_pow]; simp [e, Pi.single_apply])
  have h1 : |M r c| = ‖(toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M e).ofLp r‖ := by
    rw [ofLp_toEuclideanCLM, Real.norm_eq_abs]; congr 1
    simp [e, mulVec, dotProduct, Pi.single_apply]
  have h3 := (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M).le_opNorm e
  rw [l2_opNorm_toEuclideanCLM, he, mul_one] at h3
  exact (h1.le.trans (PiLp.norm_apply_le _ r)).trans h3

private lemma isFiniteMeasure_nnvolume_restrict_Iic''' (T : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Iic T)) :=
  ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Iic]; exact ENNReal.coe_lt_top⟩

private lemma ae_ne_withTop_of_le_coe' {T : ℝ≥0} {r : WithTop ℝ≥0} (hr : r ≤ T) :
    ∀ᵐ s : ℝ≥0 ∂nnvolume, (s : WithTop ℝ≥0) ≠ r := by
  rcases WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hr) with ⟨u, rfl⟩
  rw [ae_iff, show {s : ℝ≥0 | ¬(s : WithTop ℝ≥0) ≠ (u : WithTop ℝ≥0)} = {u} by
    ext s; simp only [Set.mem_ofPred_eq, ne_eq, not_not, Set.mem_singleton_iff,
      WithTop.coe_eq_coe]]
  rw [nnvolume_def, Measure.comap_apply ((↑) : ℝ≥0 → ℝ) NNReal.coe_injective
    (fun s hs ↦ NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hs) _
    (measurableSet_singleton u)]
  simp

private lemma ae_bound_progToPredMatrix_of_isBounded' [SFinite P] {T : ℝ≥0} {d : ℕ}
    {M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hM : IsBoundedProgMatrixProcess ℱ P T M) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂nnvolume.restrict (Icc 0 T),
      Matrix.matrixFrobNorm (progToPredMatrix ℱ M s ω) ≤ procFrobSupNorm P T M := by
  rw [isBoundedProgMatrixProcess_def] at hM
  have hfin : eLpNormEssSup (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (M p.1 p.2))
      ((nnvolume.restrict (Icc 0 T)).prod P) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hM.2.aestronglyMeasurable]; exact hM.2.eLpNorm_lt_top.ne
  have hprod : ∀ᵐ p : ℝ≥0 × Ω ∂((nnvolume.restrict (Icc 0 T)).prod P),
      Matrix.matrixFrobNorm (progToPredMatrix ℱ M p.1 p.2) ≤ procFrobSupNorm P T M := by
    filter_upwards [progToPredMatrix_ae_eq_prod P T hM.1,
      ae_le_eLpNormEssSup (f := fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (M p.1 p.2))
        (μ := (nnvolume.restrict (Icc 0 T)).prod P)] with ⟨s, ω⟩ heq hle
    dsimp only [Function.uncurry] at heq ⊢
    rw [heq, procFrobSupNorm_def, eLpNorm_exponent_top hM.2.aestronglyMeasurable]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (by
      simpa [ENNReal.ofReal_eq_coe_nnreal (Matrix.matrixFrobNorm_nonneg _),
        Real.eNorm_eq_ofReal (Matrix.matrixFrobNorm_nonneg _)] using hle)
  have hms : MeasurableSet {p : ℝ≥0 × Ω |
      Matrix.matrixFrobNorm (progToPredMatrix ℱ M p.1 p.2) ≤ procFrobSupNorm P T M} :=
    measurableSet_le (Matrix.continuous_matrixFrobNorm.measurable.comp
      ((isStronglyPredictable_progToPredMatrix hM.1).mono ℱ.predictable_le_prod).measurable)
      measurable_const
  exact (Measure.ae_ae_comm hms).mp ((Measure.ae_prod_iff_ae_ae hms).mp hprod)

private lemma isStronglyPredictable_ite_le_const''' (T : ℝ≥0) {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ T then H s ω else 0) := by
  have hIic : MeasurableSet[ℱ.predictable] ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
    rw [show (Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
        ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Ioc 0 T ×ˢ (Set.univ : Set Ω)) by
      ext ⟨s, ω⟩; simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_Ioc]
      exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
        fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩]
    exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
      (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)
  change StronglyMeasurable[ℱ.predictable] _
  rw [show Function.uncurry (fun s ω ↦ if s ≤ T then H s ω else 0) =
      ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry H) by
    ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, hs]]
  exact hH.indicator hIic

private lemma brownianIntegrable_of_abs_le [IsFiniteMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable ℱ H) {K : ℝ} (hb : ∀ s ω, |H s ω| ≤ K) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hpred, fun S ↦ ?_⟩
  have : IsFiniteMeasure ((volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) := by
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def,
      ← (show nnvolume.restrict (Iic S) = nnvolume.restrict (Ioc 0 S) from
        by rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl)]
    exact isFiniteMeasure_nnvolume_restrict_Iic''' S
  exact (memLp_top_of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable K
    (.of_forall fun p ↦
      by simpa only [Real.norm_eq_abs, Function.uncurry] using hb p.1 p.2)).mono_exponent
    le_top

private lemma localItoIntegral_finset_sum_indist {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ι : Type*} (I : Finset ι) (c : ι → ℝ) (H : ι → ℝ≥0 → Ω → ℝ)
    (hH : ∀ i ∈ I, LocallyBrownianIntegrable ℱ P (H i)) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ ∑ i ∈ I, c i * H i s ω) ∧
    hW.localItoIntegral (fun s ω ↦ ∑ i ∈ I, c i * H i s ω) ≡ᵐ[P]
      fun t ω ↦ ∑ i ∈ I, c i * hW.localItoIntegral (H i) t ω := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have heq : (fun s ω ↦ ∑ i ∈ (∅ : Finset ι), c i * H i s ω) = (0 : ℝ≥0 → Ω → ℝ) := by
      ext; simp
    refine ⟨?_, ?_⟩
    · rw [heq]
      change LocallyBrownianIntegrable ℱ P (fun _ ω ↦ (fun _ : Ω ↦ (0 : ℝ)) ω)
      exact (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P)
        (ξ := fun _ ↦ (0 : ℝ))).mpr stronglyMeasurable_const
    · rw [heq]
      filter_upwards [hW.localItoIntegral_zero_indist hc] with ω hω
      intro t; exact (hω t).trans (by simp)
  | @insert a s has ih =>
    have ha : LocallyBrownianIntegrable ℱ P (H a) := hH a (Finset.mem_insert_self a s)
    obtain ⟨hs_loc, hs_ind⟩ := ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
    have heq_f : (fun t ω ↦ ∑ i ∈ insert a s, c i * H i t ω) =
        (fun t ω ↦ c a * H a t ω) + (fun t ω ↦ ∑ i ∈ s, c i * H i t ω) := by
      ext t ω; simp [Finset.sum_insert has]
    refine ⟨heq_f ▸ (ha.const_mul (c a)).add hs_loc, ?_⟩
    rw [heq_f]
    filter_upwards [hW.localItoIntegral_add_indist hc (ha.const_mul (c a)) hs_loc,
      hW.localItoIntegral_const_mul_indist hc (c a) ha, hs_ind] with ω h1 h2 h3
    intro t
    have h1t := h1 t; have h2t := h2 t; have h3t := h3 t
    simp only [Pi.add_apply, Finset.sum_insert has] at h1t h2t h3t ⊢; linarith

private lemma extend_eq_zero_from_nnrat {d : ℕ} {T : ℝ≥0} {u : WithTop ℝ≥0} (hu : u ≤ T)
    {f : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ} (hcont : ContinuousOn f (Icc 0 T))
    (hrat : ∀ q : ℚ≥0, ((q : ℝ≥0) : WithTop ℝ≥0) < u → f q = 0) :
    ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < u → f t = 0 := by
  intro t ht
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht_pos
  · simpa using hrat 0 (by simpa using ht)
  · have htT : t ≤ T := WithTop.coe_le_coe.mp (ht.le.trans hu)
    have hex (k : ℕ) : ∃ q : ℚ≥0,
        max (0 : ℝ) ((t : ℝ) - 1 / ((k : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < (t : ℝ) := by
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
        (max_lt (NNReal.coe_pos.mpr ht_pos) (sub_lt_self (t : ℝ) (by positivity)) :
          max (0 : ℝ) ((t : ℝ) - 1 / ((k : ℝ) + 1)) < (t : ℝ))
      exact ⟨⟨r, Rat.cast_nonneg.mp ((le_max_left (0 : ℝ) _).trans hr1.le)⟩, hr1, hr2⟩
    choose q hq_lo hq_hi using hex
    have hq_coe (k : ℕ) : (((q k : ℝ≥0) : ℝ)) = (q k : ℝ) := by norm_cast
    have hq_lt (k : ℕ) : (q k : ℝ≥0) < t := NNReal.coe_lt_coe.mp ((hq_coe k).symm ▸ hq_hi k)
    have hq_tend : Tendsto (fun k ↦ (q k : ℝ≥0)) atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [NNReal.dist_eq, hq_coe, abs_of_neg (sub_neg.mpr (hq_hi k)), neg_sub]
      have h1 : (t : ℝ) - 1 / ((k : ℝ) + 1) < (q k : ℝ) := (le_max_right _ _).trans_lt (hq_lo k)
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by norm_cast; omega)
      linarith
    have hf_tend : Tendsto (fun k ↦ f (q k)) atTop (𝓝 (f t)) :=
      (hcont t ⟨zero_le, htT⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend
          (.of_forall fun k ↦ ⟨zero_le, (hq_lt k).le.trans htT⟩))
    have hf_zero (k : ℕ) : f (q k) = 0 :=
      hrat (q k) ((WithTop.coe_lt_coe.mpr (hq_lt k)).trans ht)
    exact tendsto_nhds_unique hf_tend (by simpa only [hf_zero] using tendsto_const_nhds)

private lemma eq_zero_of_hom_poly_eval_zero {n : ℕ} {D : ℕ → ℝ}
    (h : ∀ m : ℕ, ∑ k ∈ Finset.range (n + 1), (1 / ((m : ℝ) + 1)) ^ k * D k = 0) :
    ∀ k ≤ n, D k = 0 := by
  let P : Polynomial ℝ := ∑ k ∈ Finset.range (n + 1), Polynomial.C (D k) * Polynomial.X ^ k
  have hroot (m : ℕ) : P.IsRoot (1 / ((m : ℝ) + 1)) := by
    rw [Polynomial.IsRoot.def, ← Polynomial.coe_evalRingHom, map_sum]
    simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_comm] using h m
  have hinj : Function.Injective (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) := fun a b hab ↦ by
    have ha : (a : ℝ) + 1 ≠ 0 := by positivity
    have hb : (b : ℝ) + 1 ≠ 0 := by positivity
    have h1 := congrArg (fun x ↦ x * ((a : ℝ) + 1) * ((b : ℝ) + 1)) hab
    field_simp [ha, hb] at h1
    exact_mod_cast (show (a : ℝ) = (b : ℝ) by linarith)
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
    ((Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨m, rfl⟩; exact hroot m))
  intro k hk
  have hc := congrArg (fun Q : Polynomial ℝ ↦ Q.coeff k) hP0
  rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hc
  simpa [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
    Finset.mem_range.mpr (Nat.lt_succ_of_le hk)] using hc

private lemma integrableOn_magnusMuCoeff_of_bounds {d q : ℕ} {T t : ℝ≥0} (ht : t ≤ T)
    (ε δ : ℝ) {A Ap : Fin q → ℝ≥0 → Matrix (Fin d) (Fin d) ℝ}
    {B Bp Y : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ} {M_A M_B r_max : ℝ}
    (hr_pi : r_max < Real.pi)
    (hY_cont : ContinuousOn Y (Icc 0 T)) (hY_bd : ∀ s ≤ t, ‖Y s‖ ≤ r_max)
    (hAp_meas : ∀ j, Measurable (Ap j)) (hA_ae : ∀ j, ∀ᵐ s ∂nnvolume, A j s = Ap j s)
    (hA_bd : ∀ j, ∀ᵐ s ∂nnvolume.restrict (Icc 0 T), ‖Ap j s‖ ≤ M_A)
    (hBp_meas : Measurable Bp) (hB_ae : ∀ᵐ s ∂nnvolume, B s = Bp s)
    (hB_bd : ∀ᵐ s ∂nnvolume.restrict (Icc 0 T), ‖Bp s‖ ≤ M_B) (r c : Fin d) :
    IntegrableOn (fun s ↦ magnusMuCoeff ℝ ε δ (fun j ↦ A j s) (B s) (Y s) r c)
      (Iic t) nnvolume := by
  let : IsFiniteMeasure (nnvolume.restrict (Iic t)) := isFiniteMeasure_nnvolume_restrict_Iic''' t
  let Yc : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ := fun s ↦ Y (min s t)
  have hYc_cont : Continuous Yc :=
    hY_cont.comp_continuous (continuous_id.min continuous_const) fun s ↦
      ⟨zero_le, (min_le_right s t).trans ht⟩
  have hYc_lt (s : ℝ≥0) : ‖Yc s‖ < Real.pi := (hY_bd (min s t) (min_le_right s t)).trans_lt hr_pi
  have hdInv_cont : Continuous (fun s ↦ dExpInvOp ℝ (Yc s)) :=
    continuousOn_dExpInvOp.comp_continuous hYc_cont hYc_lt
  have happ_meas {f : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ} (hf : Measurable f) :
      Measurable (fun s ↦ (dExpInvOp ℝ (Yc s)) (f s)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp (hdInv_cont.measurable.prodMk hf)
  have hσ_meas (j : Fin q) : Measurable (fun s ↦ magnusSigmaCoeff ℝ ε (Ap j s) (Yc s)) := by
    rw [show (fun s ↦ magnusSigmaCoeff ℝ ε (Ap j s) (Yc s)) =
        fun s ↦ ε • (dExpInvOp ℝ (Yc s)) (Ap j s) from funext fun s ↦ magnusSigmaCoeff_def _ _ _]
    exact (continuous_const_smul ε).measurable.comp (happ_meas (hAp_meas j))
  have hrhs_meas : Measurable (fun s ↦
      δ • Bp s - (2⁻¹ : ℝ) • ∑ j : Fin q,
        ddExpOp ℝ (Yc s) (magnusSigmaCoeff ℝ ε (Ap j s) (Yc s))
          (magnusSigmaCoeff ℝ ε (Ap j s) (Yc s))) :=
    ((continuous_const_smul δ).measurable.comp hBp_meas).sub
      ((continuous_const_smul (2⁻¹ : ℝ)).measurable.comp
        (Finset.measurable_sum Finset.univ fun j _ ↦
          continuous_ddExpOp_uncurry.measurable.comp
            (hYc_cont.measurable.prodMk ((hσ_meas j).prodMk (hσ_meas j)))))
  have hμp_meas : Measurable (fun s ↦ magnusMuCoeff ℝ ε δ (fun j ↦ Ap j s) (Bp s) (Yc s) r c) :=
    (continuous_id.matrix_elem r c).measurable.comp (happ_meas hrhs_meas)
  have hIic_sub : Iic t ⊆ Icc (0 : ℝ≥0) T := fun s hs ↦ ⟨zero_le, hs.trans ht⟩
  have hae_eq : (fun s ↦ magnusMuCoeff ℝ ε δ (fun j ↦ A j s) (B s) (Y s) r c) =ᵐ[
      nnvolume.restrict (Iic t)]
      fun s ↦ magnusMuCoeff ℝ ε δ (fun j ↦ Ap j s) (Bp s) (Yc s) r c := by
    filter_upwards [(ae_all_iff.mpr hA_ae).filter_mono (ae_mono Measure.restrict_le_self),
      hB_ae.filter_mono (ae_mono Measure.restrict_le_self), ae_restrict_mem measurableSet_Iic]
      with s hAs hBs hs
    have hYc_eq : Yc s = Y s := by dsimp only [Yc]; rw [min_eq_left (Set.mem_Iic.mp hs)]
    rw [hYc_eq, hBs, show (fun j ↦ A j s) = (fun j ↦ Ap j s) from funext hAs]
  set C_inv := ∑' k : ℕ, (|(bernoulli k : ℝ)| / k.factorial) * (2 * r_max) ^ k
  set K_bd := C_inv * (‖δ‖ * M_B +
    (3 / 2 : ℝ) * Real.exp (4 * r_max) * (‖ε‖ ^ 2 * C_inv ^ 2) * ∑ _j : Fin q, M_A ^ 2)
  refine Integrable.of_bound (hμp_meas.aestronglyMeasurable.congr hae_eq.symm) K_bd ?_
  filter_upwards [hae_eq,
    (ae_all_iff.mpr hA_bd).filter_mono (ae_mono (Measure.restrict_mono hIic_sub le_rfl)),
    hB_bd.filter_mono (ae_mono (Measure.restrict_mono hIic_sub le_rfl)),
    ae_restrict_mem measurableSet_Iic] with s hs_eq hAs hBs hs
  rw [hs_eq, Real.norm_eq_abs]
  have hYc_bd : ‖Yc s‖ ≤ r_max := by
    dsimp only [Yc]; rw [min_eq_left (Set.mem_Iic.mp hs)]; exact hY_bd s (Set.mem_Iic.mp hs)
  refine ((abs_entry_le_opNorm _ r c).trans
    (norm_magnusMuCoeff_le_of_norm_le ε δ (fun j ↦ Ap j s) (Bp s) hYc_bd hr_pi)).trans ?_
  have hCinv_nn : 0 ≤ C_inv := tsum_nonneg fun _ ↦ by
    have : 0 ≤ r_max := (norm_nonneg _).trans hYc_bd; positivity
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hBs (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hAs j) 2) (by positivity))) hCinv_nn

private def bivSeriesSum {d : ℕ} (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ) (ε δ : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑' n : ℕ, ∑ r ∈ Finset.range (n + 1), (ε ^ r * δ ^ (n - r)) • Y r (n - r)

private lemma bivSeriesSum_bound_and_tail {d : ℕ} {Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ}
    {R₁ : ℝ} (hR₁ : 0 < R₁) (M n : ℕ) (h00 : Y 0 0 = 0)
    (hsum : Summable (fun p : ℕ × ℕ ↦ ‖Y p.1 p.2‖ * R₁ ^ (p.1 + p.2)))
    (hmaj : (∑' p : ℕ × ℕ, ‖Y p.1 p.2‖ * R₁ ^ (p.1 + p.2)) ≤ (M : ℝ) + 1)
    {ε δ : ℝ} (hε : |ε| ≤ min R₁ (R₁ * (Real.pi / 2) / ((M : ℝ) + 2)))
    (hδ : |δ| ≤ min R₁ (R₁ * (Real.pi / 2) / ((M : ℝ) + 2))) :
    ‖bivSeriesSum Y ε δ‖ ≤ Real.pi / 2 ∧
    ‖bivSeriesSum Y ε δ - ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
      (ε ^ k * δ ^ (m - k)) • Y k (m - k)‖ ≤
      (((M : ℝ) + 1) / R₁ ^ (n + 1)) * (|ε| + |δ|) ^ (n + 1) := by
  set ρ_M := min R₁ (R₁ * (Real.pi / 2) / ((M : ℝ) + 2))
  have hρ_le_R₁ : ρ_M ≤ R₁ := min_le_left _ _
  have hsum_ed : Summable (fun p : ℕ × ℕ ↦ ‖(ε ^ p.1 * δ ^ p.2) • Y p.1 p.2‖) :=
    hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, pow_add]
      have h1 : |ε| ^ p.1 * |δ| ^ p.2 ≤ R₁ ^ p.1 * R₁ ^ p.2 :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hε.trans hρ_le_R₁) _)
          (pow_le_pow_left₀ (abs_nonneg _) (hδ.trans hρ_le_R₁) _) (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (by ring)
  have hhom_ed := summable_and_tsum_hom_of_summable_norm (f := fun a b ↦ (ε ^ a * δ ^ b) • Y a b)
    hsum_ed
  have hhom_R₁ := summable_and_tsum_hom_of_summable_norm (f := fun a b ↦ ‖Y a b‖ * R₁ ^ (a + b))
    (hsum.congr fun p ↦ (Real.norm_of_nonneg (by positivity)).symm)
  have hnorm_hom (m : ℕ) :
      ‖∑ k ∈ Finset.range (m + 1), (ε ^ k * δ ^ (m - k)) • Y k (m - k)‖ ≤
        (max |ε| |δ| / R₁) ^ m *
          ∑ k ∈ Finset.range (m + 1), ‖Y k (m - k)‖ * R₁ ^ (k + (m - k)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkm : k + (m - k) = m := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, hkm, div_pow]
    have h1 : |ε| ^ k * |δ| ^ (m - k) ≤ (max |ε| |δ|) ^ m := by
      have hpow : (max |ε| |δ|) ^ m = (max |ε| |δ|) ^ k * (max |ε| |δ|) ^ (m - k) := by
        rw [← pow_add, hkm]
      rw [hpow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) k)
        (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) (m - k))
        (by positivity) (by positivity)
    rw [show (max |ε| |δ|) ^ m / R₁ ^ m * (‖Y k (m - k)‖ * R₁ ^ m) =
        (max |ε| |δ|) ^ m * ‖Y k (m - k)‖ by field_simp [hR₁.ne']]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hq_le1 : max |ε| |δ| / R₁ ≤ 1 := (div_le_one hR₁).mpr ((max_le hε hδ).trans hρ_le_R₁)
  have hq_nn : 0 ≤ max |ε| |δ| / R₁ := by positivity
  constructor
  · have hsum_norm : Summable (fun m : ℕ ↦
        ‖∑ k ∈ Finset.range (m + 1), (ε ^ k * δ ^ (m - k)) • Y k (m - k)‖) :=
      hhom_R₁.1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦
        (hnorm_hom m).trans (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (pow_le_one₀ hq_nn hq_le1))
    refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
    have hterm (m : ℕ) :
        ‖∑ k ∈ Finset.range (m + 1), (ε ^ k * δ ^ (m - k)) • Y k (m - k)‖ ≤
          (ρ_M / R₁) * ∑ k ∈ Finset.range (m + 1), ‖Y k (m - k)‖ * R₁ ^ (k + (m - k)) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [h00]
      · have hq_pow : (max |ε| |δ| / R₁) ^ m ≤ max |ε| |δ| / R₁ := by
          simpa only [pow_one] using pow_le_pow_of_le_one hq_nn hq_le1 (m := 1) hm
        exact (hnorm_hom m).trans (mul_le_mul_of_nonneg_right
          (hq_pow.trans (div_le_div_of_nonneg_right (max_le hε hδ) hR₁.le))
          (Finset.sum_nonneg fun _ _ ↦ by positivity))
    have hle1 := hsum_norm.tsum_le_tsum hterm (hhom_R₁.1.mul_left (ρ_M / R₁))
    rw [tsum_mul_left, ← hhom_R₁.2] at hle1
    have hρ_div : ρ_M / R₁ ≤ (Real.pi / 2) / ((M : ℝ) + 2) :=
      (div_le_iff₀ hR₁).mpr ((min_le_right _ _).trans_eq (by field_simp [hR₁.ne']))
    calc _ ≤ (ρ_M / R₁) * (∑' p : ℕ × ℕ, ‖Y p.1 p.2‖ * R₁ ^ (p.1 + p.2)) := hle1
      _ ≤ ((Real.pi / 2) / ((M : ℝ) + 2)) * ((M : ℝ) + 1) :=
          mul_le_mul hρ_div hmaj (tsum_nonneg fun _ ↦ by positivity) (by positivity)
      _ ≤ Real.pi / 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  · have htail_eq : bivSeriesSum Y ε δ -
        ∑ m ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (m + 1), (ε ^ k * δ ^ (m - k)) • Y k (m - k) =
        ∑' m : ℕ, ∑ k ∈ Finset.range (m + (n + 1) + 1),
          (ε ^ k * δ ^ (m + (n + 1) - k)) • Y k (m + (n + 1) - k) := by
      dsimp only [bivSeriesSum]
      rw [sub_eq_iff_eq_add', ← hhom_ed.1.sum_add_tsum_nat_add (n + 1)]
    rw [htail_eq]
    have hsum_tail_R₁ : Summable (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + (n + 1) + 1),
        ‖Y k (m + (n + 1) - k)‖ * R₁ ^ (k + (m + (n + 1) - k))) :=
      (summable_nat_add_iff (f := fun m ↦ ∑ k ∈ Finset.range (m + 1),
        ‖Y k (m - k)‖ * R₁ ^ (k + (m - k))) (n + 1)).mpr hhom_R₁.1
    have hsum_tail_norm : Summable (fun m : ℕ ↦ ‖∑ k ∈ Finset.range (m + (n + 1) + 1),
        (ε ^ k * δ ^ (m + (n + 1) - k)) • Y k (m + (n + 1) - k)‖) :=
      hsum_tail_R₁.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦
        (hnorm_hom (m + (n + 1))).trans (mul_le_of_le_one_left
          (Finset.sum_nonneg fun _ _ ↦ by positivity) (pow_le_one₀ hq_nn hq_le1))
    refine (norm_tsum_le_tsum_norm hsum_tail_norm).trans ?_
    have hle1 : (∑' m : ℕ, ‖∑ k ∈ Finset.range (m + (n + 1) + 1),
          (ε ^ k * δ ^ (m + (n + 1) - k)) • Y k (m + (n + 1) - k)‖) ≤
        (max |ε| |δ| / R₁) ^ (n + 1) * ∑' m : ℕ, ∑ k ∈ Finset.range (m + (n + 1) + 1),
          ‖Y k (m + (n + 1) - k)‖ * R₁ ^ (k + (m + (n + 1) - k)) := by
      rw [← tsum_mul_left]
      refine hsum_tail_norm.tsum_le_tsum (fun m ↦ (hnorm_hom (m + (n + 1))).trans
        (mul_le_mul_of_nonneg_right (by
          rw [pow_add]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hq_nn hq_le1))
          (Finset.sum_nonneg fun _ _ ↦ by positivity))) (hsum_tail_R₁.mul_left _)
    have hle2 : (∑' m : ℕ, ∑ k ∈ Finset.range (m + (n + 1) + 1),
          ‖Y k (m + (n + 1) - k)‖ * R₁ ^ (k + (m + (n + 1) - k))) ≤
        ∑' p : ℕ × ℕ, ‖Y p.1 p.2‖ * R₁ ^ (p.1 + p.2) := by
      rw [hhom_R₁.2, ← hhom_R₁.1.sum_add_tsum_nat_add (n + 1)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hmax_le : max |ε| |δ| ≤ |ε| + |δ| :=
      max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    refine hle1.trans ((mul_le_mul_of_nonneg_left (hle2.trans hmaj) (by positivity)).trans ?_)
    rw [div_pow]
    calc (max |ε| |δ|) ^ (n + 1) / R₁ ^ (n + 1) * ((M : ℝ) + 1)
        ≤ (|ε| + |δ|) ^ (n + 1) / R₁ ^ (n + 1) * ((M : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hmax_le (n + 1)) (by positivity)) (by positivity)
      _ = ((M : ℝ) + 1) / R₁ ^ (n + 1) * (|ε| + |δ|) ^ (n + 1) := by ring

private lemma bivSeriesSum_continuousOn_time {d : ℕ} {T : ℝ≥0} {R₀ : ℝ}
    {Y : ℕ → ℕ → ℝ≥0 → Matrix (Fin d) (Fin d) ℝ}
    (hcY : ∀ a b, ContinuousOn (Y a b) (Icc 0 T))
    (hsum : Summable (fun p : ℕ × ℕ ↦ sSup ((fun s ↦ ‖Y p.1 p.2 s‖) '' Icc 0 T) * R₀ ^ (p.1 + p.2)))
    {ε δ : ℝ} (hε : |ε| ≤ R₀) (hδ : |δ| ≤ R₀) :
    ContinuousOn (fun t ↦ bivSeriesSum (fun a b ↦ Y a b t) ε δ) (Icc 0 T) := by
  have hle (a b : ℕ) {s : ℝ≥0} (hs : s ≤ T) :
      ‖Y a b s‖ ≤ sSup ((fun u ↦ ‖Y a b u‖) '' Icc 0 T) :=
    le_csSup (isCompact_Icc.image_of_continuousOn (hcY a b).norm).bddAbove ⟨s, ⟨zero_le, hs⟩, rfl⟩
  have hR₀_nn : 0 ≤ R₀ := (abs_nonneg ε).trans hε
  let u : ℕ → ℝ := fun n ↦
    ∑ k ∈ Finset.range (n + 1),
      sSup ((fun s ↦ ‖Y k (n - k) s‖) '' Icc 0 T) * R₀ ^ (k + (n - k))
  have hu_sum : Summable u := (summable_and_tsum_hom_of_summable_norm
    (f := fun a b ↦ sSup ((fun s ↦ ‖Y a b s‖) '' Icc 0 T) * R₀ ^ (a + b))
    (hsum.congr fun p ↦ (Real.norm_of_nonneg (mul_nonneg ((norm_nonneg _).trans
      (hle p.1 p.2 zero_le)) (by positivity))).symm)).1
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_tsum (u := u) (fun n ↦ by
    change Continuous ((Icc 0 T).domRestrict fun t ↦
      ∑ k ∈ Finset.range (n + 1), (ε ^ k * δ ^ (n - k)) • Y k (n - k) t)
    exact continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_finsetSum _ fun k _ ↦
        (continuous_const_smul (ε ^ k * δ ^ (n - k))).comp_continuousOn (hcY k (n - k))))
    hu_sum fun n ⟨t, ht⟩ ↦ ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, pow_add]
  have h1 : |ε| ^ k * |δ| ^ (n - k) ≤ R₀ ^ k * R₀ ^ (n - k) :=
    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hε _)
      (pow_le_pow_left₀ (abs_nonneg _) hδ _) (by positivity) (by positivity)
  exact (mul_le_mul h1 (hle k (n - k) ht.2) (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma bivSeriesSum_continuousOn_params {d : ℕ} {R : ℝ} (hR : 0 < R)
    {Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hsum : Summable (fun p : ℕ × ℕ ↦ ‖Y p.1 p.2‖ * R ^ (p.1 + p.2))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ bivSeriesSum Y p.1 p.2)
      (Icc (-R) R ×ˢ Icc (-R) R) := by
  let u : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), ‖Y k (n - k)‖ * R ^ (k + (n - k))
  have hu_sum : Summable u := (summable_and_tsum_hom_of_summable_norm
    (f := fun a b ↦ ‖Y a b‖ * R ^ (a + b))
    (hsum.congr fun p ↦ (Real.norm_of_nonneg (by positivity)).symm)).1
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_tsum (u := u) (fun n ↦ continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_finsetSum _ fun k _ ↦
      (((continuous_fst.pow k).mul (continuous_snd.pow (n - k))).smul
        continuous_const).continuousOn))
    hu_sum fun n ⟨⟨x, y⟩, hx, hy⟩ ↦ ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, pow_add]
  have h1 : |x| ^ k * |y| ^ (n - k) ≤ R ^ k * R ^ (n - k) :=
    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) _)
      (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hy) _) (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (by ring)

private lemma exists_localizing_maj_stoppingTime {d : ℕ} {T : ℝ≥0} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Y_coeff : ℕ → ℕ → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY_ad : ∀ a b, ∀ t ≤ T, Measurable[ℱ t] (Y_coeff a b t))
    (hY_cont : ∀ a b, ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y_coeff a b t ω) (Icc 0 T))
    (hY_sum : ∀ᵐ ω ∂P, Summable (fun p : ℕ × ℕ ↦
      sSup ((fun s ↦ ‖Y_coeff p.1 p.2 s ω‖) '' Icc 0 T) * R₀ ^ (p.1 + p.2)))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_le : ∀ ω, τ ω ≤ T)
    (hY_zero0 : ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < τ ω → ∀ a b : ℕ, Y_coeff a b 0 ω = 0) :
    ∃ τ_M : ℕ → Ω → WithTop ℝ≥0,
      (∀ M, IsStoppingTime ℱ (τ_M M)) ∧
      (∀ M ω, τ_M M ω ≤ τ ω) ∧
      (∀ M ω, τ_M M ω ≤ T) ∧
      (∀ᵐ ω ∂P,
        (∀ M : ℕ, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ_M M ω →
          (∑' p : ℕ × ℕ, ‖Y_coeff p.1 p.2 s ω‖ * (R₀ / 2) ^ (p.1 + p.2)) ≤ (M : ℝ) + 1) ∧
        (∃ M : ℕ, τ_M M ω = τ ω)) := by
  let R₁ : ℝ := R₀ / 2
  have hR₁ : 0 < R₁ := by positivity
  have hR₁_lt : R₁ < R₀ := by dsimp [R₁]; linarith
  let Y_maj : ℕ → ℝ≥0 → Ω → ℝ := fun M t ω ↦
    if t = 0 then 0
    else ⨆ N : ℕ, min ((M : ℝ) + 2)
      (∑ p ∈ Finset.range N ×ˢ Finset.range N, ‖Y_coeff p.1 p.2 (min t T) ω‖ * R₁ ^ (p.1 + p.2))
  have hY_maj_bd (M : ℕ) (t : ℝ≥0) (ω : Ω) : 0 ≤ Y_maj M t ω ∧ Y_maj M t ω ≤ (M : ℝ) + 2 := by
    dsimp only [Y_maj]; split_ifs
    · exact ⟨le_rfl, by positivity⟩
    · have hbdd : BddAbove (range fun N : ℕ ↦ min ((M : ℝ) + 2)
          (∑ p ∈ Finset.range N ×ˢ Finset.range N,
            ‖Y_coeff p.1 p.2 (min t T) ω‖ * R₁ ^ (p.1 + p.2))) :=
        ⟨(M : ℝ) + 2, by rintro _ ⟨N, rfl⟩; exact min_le_left _ _⟩
      exact ⟨le_ciSup_of_le hbdd 0 (by
        simp only [Finset.range_zero, Finset.product_empty, Finset.sum_empty, le_min_iff]
        exact ⟨by positivity, le_rfl⟩), ciSup_le fun _ ↦ min_le_left _ _⟩
  have hY_maj_zero (M : ℕ) (ω : Ω) : Y_maj M 0 ω = 0 := by simp [Y_maj]
  have hY_maj_meas (M : ℕ) (t : ℝ≥0) : Measurable[ℱ t] (Y_maj M t) := by
    dsimp only [Y_maj]; split_ifs
    · exact measurable_const
    · refine Measurable.iSup fun N ↦ measurable_const.min (Finset.measurable_sum _ fun p _ ↦
        (continuous_norm.measurable.comp ((hY_ad p.1 p.2 (min t T) (min_le_right t T)).mono
          (ℱ.mono (min_le_left t T)) le_rfl)).mul measurable_const)
  let τ_M : ℕ → Ω → WithTop ℝ≥0 := fun M ω ↦
    min (τ ω) (rawHittingTime (Y_maj M) ((M : ℝ) + 1) T ω)
  refine ⟨τ_M, fun M ↦ hτ.min (isStoppingTime_rawHittingTime ℱ (hY_maj_meas M) (hY_maj_bd M)
      (hY_maj_zero M) (by positivity) T), fun M ω ↦ min_le_left _ _,
    fun M ω ↦ (min_le_left _ _).trans (hτ_le ω), ?_⟩
  have hY_cont_all : ∀ᵐ ω ∂P, ∀ a b : ℕ, ContinuousOn (fun t ↦ Y_coeff a b t ω) (Icc 0 T) :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ hY_cont a b
  filter_upwards [hY_cont_all, hY_sum, hY_zero0] with ω hcω hsumω h0ω
  have hle_sSup (a b : ℕ) {s : ℝ≥0} (hs : s ≤ T) :
      ‖Y_coeff a b s ω‖ ≤ sSup ((fun u ↦ ‖Y_coeff a b u ω‖) '' Icc 0 T) :=
    le_csSup (isCompact_Icc.image_of_continuousOn (hcω a b).norm).bddAbove ⟨s, ⟨zero_le, hs⟩, rfl⟩
  have hsum_t (t : ℝ≥0) :
      Summable (fun p : ℕ × ℕ ↦ ‖Y_coeff p.1 p.2 (min t T) ω‖ * R₁ ^ (p.1 + p.2)) :=
    hsumω.of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦
      mul_le_mul (hle_sSup p.1 p.2 (min_le_right t T)) (pow_le_pow_left₀ hR₁.le hR₁_lt.le _)
        (by positivity) ((norm_nonneg _).trans (hle_sSup p.1 p.2 zero_le))
  have hgood (M : ℕ) (hτ0 : (0 : WithTop ℝ≥0) < τ ω) :
      (∀ t : ℝ≥0, Y_maj M t ω =
        min ((M : ℝ) + 2) (∑' p : ℕ × ℕ, ‖Y_coeff p.1 p.2 (min t T) ω‖ * R₁ ^ (p.1 + p.2))) ∧
      Continuous (fun t ↦ Y_maj M t ω) := by
    have heq (t : ℝ≥0) : Y_maj M t ω =
        min ((M : ℝ) + 2) (∑' p : ℕ × ℕ, ‖Y_coeff p.1 p.2 (min t T) ω‖ * R₁ ^ (p.1 + p.2)) := by
      dsimp only [Y_maj]; split_ifs with ht0
      · subst ht0; rw [min_eq_left (zero_le : (0 : ℝ≥0) ≤ T)]
        simp only [h0ω hτ0, norm_zero, zero_mul, tsum_zero]; rw [min_eq_right (by positivity)]
      · let f : ℕ × ℕ → ℝ := fun p ↦ ‖Y_coeff p.1 p.2 (min t T) ω‖ * R₁ ^ (p.1 + p.2)
        have hmono : Monotone (fun N : ℕ ↦ min ((M : ℝ) + 2)
            (∑ p ∈ Finset.range N ×ˢ Finset.range N, f p)) := fun a b hab ↦
          min_le_min_left _ (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.product_subset_product (Finset.range_mono hab) (Finset.range_mono hab))
            fun _ _ _ ↦ by positivity)
        have htend : Tendsto (fun N : ℕ ↦ ∑ p ∈ Finset.range N ×ˢ Finset.range N, f p)
            atTop (𝓝 (∑' p : ℕ × ℕ, f p)) := by
          have hhs := (hsum_t t).hasSum; rw [HasSum] at hhs
          refine hhs.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦
            ⟨s.sup (fun p : ℕ × ℕ ↦ max p.1 p.2 + 1), fun N hN p hp ↦
              Finset.mem_product.mpr ⟨Finset.mem_range.mpr
                (((le_max_left p.1 p.2).trans_lt (Nat.lt_succ_self _)).trans_le
                  ((Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2 + 1) hp).trans hN)),
                Finset.mem_range.mpr
                  (((le_max_right p.1 p.2).trans_lt (Nat.lt_succ_self _)).trans_le
                    ((Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2 + 1) hp).trans hN))⟩⟩)
        exact tendsto_nhds_unique (tendsto_atTop_ciSup hmono
          ⟨(M : ℝ) + 2, by rintro _ ⟨N, rfl⟩; exact min_le_left _ _⟩) (tendsto_const_nhds.min htend)
    refine ⟨heq, ?_⟩
    rw [show (fun t ↦ Y_maj M t ω) = fun t ↦ min ((M : ℝ) + 2)
        (∑' p : ℕ × ℕ, ‖Y_coeff p.1 p.2 (min t T) ω‖ * R₁ ^ (p.1 + p.2)) from funext heq]
    refine continuous_const.min (continuous_tsum (u := fun p : ℕ × ℕ ↦
        sSup ((fun s ↦ ‖Y_coeff p.1 p.2 s ω‖) '' Icc 0 T) * R₀ ^ (p.1 + p.2))
      (fun p ↦ (((hcω p.1 p.2).comp_continuous (continuous_id.min continuous_const)
        fun t ↦ ⟨zero_le, min_le_right t T⟩).norm).mul continuous_const)
      hsumω fun p t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (hle_sSup p.1 p.2 (min_le_right t T))
      (pow_le_pow_left₀ hR₁.le hR₁_lt.le _) (by positivity)
      ((norm_nonneg _).trans (hle_sSup p.1 p.2 zero_le))
  by_cases hτ0 : (0 : WithTop ℝ≥0) < τ ω
  · refine ⟨fun M s hs ↦ ?_, ?_⟩
    · obtain ⟨heq, hcont⟩ := hgood M hτ0
      have hlt := rawHittingTime_lt_bound (hY_maj_bd M) (hY_maj_zero M) (by positivity) hcont
        (lt_of_lt_of_le hs (min_le_right _ _))
      have hsT : s ≤ T := WithTop.coe_le_coe.mp (hs.le.trans ((min_le_left _ _).trans (hτ_le ω)))
      rw [heq s, min_eq_left hsT] at hlt
      rw [min_lt_iff] at hlt
      exact (hlt.resolve_left (by linarith)).le
    · obtain ⟨M, hM⟩ := exists_nat_gt
        (∑' p : ℕ × ℕ, sSup ((fun s ↦ ‖Y_coeff p.1 p.2 s ω‖) '' Icc 0 T) * R₀ ^ (p.1 + p.2))
      obtain ⟨heq, hcont⟩ := hgood M hτ0
      refine ⟨M, ?_⟩
      have hhit : rawHittingTime (Y_maj M) ((M : ℝ) + 1) T ω = T := by
        refine rawHittingTime_eq_horizon_of_lt (hY_maj_bd M) (hY_maj_zero M) (by positivity)
          hcont fun s hs ↦ ?_
        rw [heq s, min_eq_left hs]
        refine (min_le_right _ _).trans_lt ?_
        have hle : (∑' p : ℕ × ℕ, ‖Y_coeff p.1 p.2 s ω‖ * R₁ ^ (p.1 + p.2)) ≤
            ∑' p : ℕ × ℕ,
              sSup ((fun u ↦ ‖Y_coeff p.1 p.2 u ω‖) '' Icc 0 T) * R₀ ^ (p.1 + p.2) := by
          have hs_sum := hsum_t s; rw [min_eq_left hs] at hs_sum
          exact hs_sum.tsum_le_tsum (fun p ↦ mul_le_mul (hle_sSup p.1 p.2 hs)
            (pow_le_pow_left₀ hR₁.le hR₁_lt.le _) (by positivity)
            ((norm_nonneg _).trans (hle_sSup p.1 p.2 zero_le))) hsumω
        linarith
      dsimp only [τ_M]; rw [hhit, min_eq_left (hτ_le ω)]
  · have hτ_eq0 : τ ω = 0 := le_antisymm (le_of_not_gt hτ0) zero_le
    refine ⟨fun M s hs ↦ ?_, ⟨0, by dsimp only [τ_M]; rw [hτ_eq0, min_eq_left zero_le]⟩⟩
    exact absurd (lt_of_lt_of_le hs ((min_le_left _ _).trans_eq hτ_eq0)) (not_lt_of_ge zero_le)

private def bivSIdx (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n).biUnion fun m ↦ (Finset.range (m + 1)).image fun k ↦ (k, m - k)

private lemma mem_bivSIdx {n : ℕ} {p : ℕ × ℕ} :
    p ∈ bivSIdx n ↔ 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ n := by
  simp only [bivSIdx, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨p.1 + p.2, ⟨h1, h2⟩, p.1, by omega, by ext <;> [rfl; omega]⟩⟩
  rintro ⟨m, ⟨h1, h2⟩, k, hk, hpk⟩
  rcases Prod.mk.inj hpk with ⟨hk1, hk2⟩; omega

private lemma sum_bivSIdx {E : Type*} [AddCommMonoid E] (n : ℕ) (g : ℕ → ℕ → E)
    (hg0 : g 0 0 = 0) :
    (∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1), g k (m - k)) =
      ∑ p ∈ bivSIdx n, g p.1 p.2 := by
  rw [Finset.sum_range_succ', Finset.range_one, Finset.sum_singleton, hg0, add_zero]
  have hbi : ∑ x ∈ Finset.range n, ∑ k ∈ Finset.range (x + 1 + 1), g k (x + 1 - k) =
      ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range (m + 1), g k (m - k) :=
    Finset.sum_bij (fun x _ ↦ x + 1)
      (fun x hx ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hx; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
        by rw [Finset.mem_Icc] at hm; omega⟩) (fun _ _ ↦ rfl)
  rw [hbi, bivSIdx, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun m _ ↦
      (Finset.sum_image (f := fun p : ℕ × ℕ ↦ g p.1 p.2) (g := fun k ↦ (k, m - k))
        fun _ _ _ _ h ↦ (Prod.mk.inj h).1).symm
  · intro m₁ _ m₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    rcases Finset.mem_image.mp hp₁ with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨k₂, hk₂, heq⟩
    rw [Finset.mem_range] at hk₁ hk₂; rcases Prod.mk.inj heq with ⟨rfl, h2⟩; omega

private lemma summable_bivCoeff_pt {d : ℕ} {T : ℝ≥0} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Y : ℕ → ℕ → ℝ≥0 → Matrix (Fin d) (Fin d) ℝ} {s : ℝ≥0} (hsT : s ≤ T)
    (hcY : ∀ a b, ContinuousOn (Y a b) (Icc 0 T))
    (hsum : Summable (fun p : ℕ × ℕ ↦
      sSup ((fun u ↦ ‖Y p.1 p.2 u‖) '' Icc 0 T) * R₀ ^ (p.1 + p.2))) :
    Summable (fun p : ℕ × ℕ ↦ ‖Y p.1 p.2 s‖ * (R₀ / 2) ^ (p.1 + p.2)) :=
  hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ by
    have hle := le_csSup (isCompact_Icc.image_of_continuousOn (hcY p.1 p.2).norm).bddAbove
      ⟨s, ⟨zero_le, hsT⟩, rfl⟩
    exact mul_le_mul hle (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
      ((norm_nonneg _).trans hle)

private lemma verification_step_M_ito {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j)) (hB : IsBoundedProgMatrixProcess ℱ P T B)
    {Y_coeff : ℕ → ℕ → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY_cont_all : ∀ᵐ ω ∂P, ∀ a b : ℕ, ContinuousOn (fun t ↦ Y_coeff a b t ω) (Icc 0 T))
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hY_sum : ∀ᵐ ω ∂P, Summable (fun p : ℕ × ℕ ↦
      sSup ((fun s ↦ ‖Y_coeff p.1 p.2 s ω‖) '' Icc 0 T) * R₀ ^ (p.1 + p.2)))
    (hA_bd : ∀ᵐ ω ∂P, ∀ j : Fin q, ∀ᵐ s ∂nnvolume.restrict (Icc 0 T),
      Matrix.matrixFrobNorm (progToPredMatrix ℱ (A j) s ω) ≤ procFrobSupNorm P T (A j))
    (hmag_cont : ∀ᵐ ω ∂P, ∀ a b : ℕ, Continuous fun t ↦ magnusBivTerm hW T A B a b t ω)
    {τ τ_M : Ω → WithTop ℝ≥0} (hτM_stop : IsStoppingTime ℱ τ_M)
    (hτM_le_τ : ∀ ω, τ_M ω ≤ τ ω) (hτM_le_T : ∀ ω, τ_M ω ≤ T) {M n : ℕ}
    (hn_pos : 0 < n)
    (hτM_maj : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ_M ω →
      (∑' p : ℕ × ℕ, ‖Y_coeff p.1 p.2 s ω‖ * (R₀ / 2) ^ (p.1 + p.2)) ≤ (M : ℝ) + 1)
    (hih_all : ∀ᵐ ω ∂P, ∀ j' k' : ℕ, j' + k' < n → ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω →
      Y_coeff j' k' s ω = magnusBivTerm hW T A B j' k' s ω)
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hC_tay : ∀ (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ) (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ)
        (B_pt : Matrix (Fin d) (Fin d) ℝ),
      Y 0 0 = 0 → (Summable fun p : ℕ × ℕ ↦ ‖Y p.1 p.2‖ * (R₀ / 2) ^ (p.1 + p.2)) →
      (∑' p : ℕ × ℕ, ‖Y p.1 p.2‖ * (R₀ / 2) ^ (p.1 + p.2)) ≤ (M : ℝ) + 1 →
      (∀ j : Fin q, ‖A_pt j‖ ≤ ∑ j' : Fin q, procFrobSupNorm P T (A j')) →
      ‖B_pt‖ ≤ procFrobSupNorm P T B →
      ∀ ε δ : ℝ, |ε| ≤ R₀ / 2 → |δ| ≤ R₀ / 2 →
      have Y_sum := ∑' n : ℕ, ∑ r ∈ Finset.range (n + 1), (ε ^ r * δ ^ (n - r)) • Y r (n - r)
      ‖Y_sum‖ ≤ Real.pi / 2 →
      (∀ j : Fin q, ‖magnusSigmaCoeff ℝ ε (A_pt j) Y_sum -
        ∑ m ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (m + 1),
          (ε ^ r * δ ^ (m - r)) • magnusSigmaAlg Y A_pt r (m - r) j‖ ≤
        C * (|ε| + |δ|) ^ (n + 1)) ∧
      ‖magnusMuCoeff ℝ ε δ A_pt B_pt Y_sum -
        ∑ m ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (m + 1),
          (ε ^ r * δ ^ (m - r)) • magnusMuAlg Y A_pt B_pt r (m - r)‖ ≤
        C * (|ε| + |δ|) ^ (n + 1))
    (r c : Fin d) {ε δ : ℝ}
    (hε : |ε| ≤ min (R₀ / 2) ((R₀ / 2) * (Real.pi / 2) / ((M : ℝ) + 2)))
    (hδ : |δ| ≤ min (R₀ / 2) ((R₀ / 2) * (Real.pi / 2) / ((M : ℝ) + 2)))
    {σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hσ_loc : ∀ j r' c', LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ j s ω r' c'))
    (hσ_eq : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → ∀ j,
      σ j s ω = magnusSigmaCoeff ℝ ε (progToPredMatrix ℱ (A j) s ω)
        (bivSeriesSum (fun a b ↦ Y_coeff a b s ω) ε δ)) :
    ∃ H_clamp : Fin q → ℝ≥0 → Ω → ℝ,
      (∀ j s ω, |H_clamp j s ω| ≤ C * (|ε| + |δ|) ^ (n + 1)) ∧
      (∀ j, BrownianIntegrable ℱ P (H_clamp j)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ_M ω →
        matLocalItoIntegral hW σ t ω r c -
          ∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) *
            matLocalItoIntegral hW (magnusSigmaProc hW T A B p.1 p.2) t ω r c =
        indepMultiIto hW H_clamp t ω) := by
  have := hW.isProbabilityMeasure
  let R₁ : ℝ := R₀ / 2
  have hR₁ : 0 < R₁ := by positivity
  let M_A : ℝ := ∑ j : Fin q, procFrobSupNorm P T (A j)
  have hMB_nn : 0 ≤ procFrobSupNorm P T B := procFrobSupNorm_nonneg P T B
  have hAj_le_MA (j : Fin q) : procFrobSupNorm P T (A j) ≤ M_A :=
    Finset.single_le_sum (fun j' _ ↦ procFrobSupNorm_nonneg P T (A j')) (Finset.mem_univ j)
  have hρ_le_R₁ : min R₁ (R₁ * (Real.pi / 2) / ((M : ℝ) + 2)) ≤ R₁ := min_le_left _ _
  let Δσ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun j s ω ↦
    σ j s ω - ∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) • magnusSigmaProc hW T A B p.1 p.2 j s ω
  let K_cl : ℝ := C * (|ε| + |δ|) ^ (n + 1)
  have hK_cl_nn : 0 ≤ K_cl := by positivity
  let H_clamp : Fin q → ℝ≥0 → Ω → ℝ := fun j s ω ↦
    if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ_M ω then max (-K_cl) (min K_cl (Δσ j s ω r c)) else 0
  have hH_abs (j : Fin q) (s : ℝ≥0) (ω : Ω) : |H_clamp j s ω| ≤ K_cl := by
    dsimp only [H_clamp]; split_ifs
    · exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    · simpa using hK_cl_nn
  have hΔσ_loc (j : Fin q) :
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ Δσ j s ω r c) ∧
      (hW.coord_isFilteredPreBrownianReal j).localItoIntegral (fun s ω ↦ Δσ j s ω r c) ≡ᵐ[P]
        fun t ω ↦
          (hW.coord_isFilteredPreBrownianReal j).localItoIntegral (fun s ω ↦ σ j s ω r c) t ω -
          ∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) *
            (hW.coord_isFilteredPreBrownianReal j).localItoIntegral
              (fun s ω ↦ magnusSigmaProc hW T A B p.1 p.2 j s ω r c) t ω := by
    have hsum_loc := localItoIntegral_finset_sum_indist
      (hW.coord_isFilteredPreBrownianReal j) (hc j) (bivSIdx n) (fun p ↦ ε ^ p.1 * δ ^ p.2)
      (fun p s ω ↦ magnusSigmaProc hW T A B p.1 p.2 j s ω r c)
      (fun p _ ↦ locallyBrownianIntegrable_magnusSigmaProc hW hc T hA hB p.1 p.2 j r c)
    have heq_f : (fun s ω ↦ Δσ j s ω r c) = (fun s ω ↦ σ j s ω r c) -
        (fun s ω ↦ ∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) *
          magnusSigmaProc hW T A B p.1 p.2 j s ω r c) := by
      ext s ω; simp [Δσ, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply]
    have heq_add : (fun s ω ↦ Δσ j s ω r c) = (fun s ω ↦ σ j s ω r c) +
        fun s ω ↦ (-1 : ℝ) * ∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) *
          magnusSigmaProc hW T A B p.1 p.2 j s ω r c := by
      ext s ω
      simp only [Δσ, Pi.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    refine ⟨heq_add ▸ (hσ_loc j r c).add (hsum_loc.1.const_mul (-1)), ?_⟩
    rw [heq_f]
    filter_upwards [(hW.coord_isFilteredPreBrownianReal j).localItoIntegral_sub_indist
      (hc j) (hσ_loc j r c) hsum_loc.1, hsum_loc.2] with ω h1 h2
    intro t; have h1t := h1 t; have h2t := h2 t
    simp only [Pi.sub_apply] at h1t h2t ⊢; rw [h1t, h2t]
  have hH_bi (j : Fin q) : BrownianIntegrable ℱ P (H_clamp j) := by
    have hpred_cl : IsStronglyPredictable ℱ (fun s ω ↦ max (-K_cl) (min K_cl (Δσ j s ω r c))) :=
      (((continuous_const (y := -K_cl)).max
        ((continuous_const (y := K_cl)).min continuous_id)).measurable.comp
        (hΔσ_loc j).1.isStronglyPredictable.measurable).stronglyMeasurable
    have hpred : IsStronglyPredictable ℱ (H_clamp j) := by
      rw [show H_clamp j = fun (s : ℝ≥0) (ω : Ω) ↦ if (s : WithTop ℝ≥0) ≤ τ_M ω then
          (if s ≤ T then max (-K_cl) (min K_cl (Δσ j s ω r c)) else 0) else 0 by
        ext s ω; dsimp only [H_clamp]
        by_cases h1 : s ≤ T <;> by_cases h2 : (s : WithTop ℝ≥0) ≤ τ_M ω
        · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨h1, h2⟩).elim,
            ite_eq_left_iff.mpr fun h ↦ (h h2).elim,
            ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
        · rw [ite_eq_right_iff.mpr fun h ↦ (h2 h.2).elim,
            ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
        · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h.1).elim,
            ite_eq_left_iff.mpr fun h ↦ (h h2).elim,
            ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
        · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h.1).elim,
            ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]]
      exact (isStronglyPredictable_ite_le_const''' T hpred_cl).ite_le hτM_stop
    exact brownianIntegrable_of_abs_le hpred (hH_abs j)
  have hcoord (j : Fin q) :
      stoppedProcess ((hW.coord_isFilteredPreBrownianReal j).localItoIntegral
        (fun s ω ↦ Δσ j s ω r c)) τ_M ≡ᵐ[P]
      (hW.coord_isFilteredPreBrownianReal j).itoIntegral (H_clamp j) := by
    have h1 := (hW.coord_isFilteredPreBrownianReal j).stoppedProcess_localItoIntegral_indist
      (hc j) (hΔσ_loc j).1 hτM_stop
    have h2 := (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_congr_indist
      (hc j) (hH_bi j).locallyBrownianIntegrable
      ((hΔσ_loc j).1.isStronglyPredictable.ite_le hτM_stop) (fun S ↦ ?_)
    · have h3 := (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_eq_itoIntegral_indist
        (hc j) (hH_bi j)
      filter_upwards [h1, h2, h3] with ω h1ω h2ω h3ω
      intro t; rw [h1ω t, ← h2ω t, h3ω t]
    · filter_upwards [hY_cont_all, hY_sum, hτM_maj, hih_all, hσ_eq, hA_bd, hmag_cont]
        with ω hcω hsumω hmajω hihω hσω hAω hmcω
      have hA_imp (j' : Fin q) := (ae_restrict_iff' measurableSet_Icc).mp (hAω j')
      filter_upwards [(ae_ne_withTop_of_le_coe' (hτM_le_T ω)).filter_mono
          (ae_mono Measure.restrict_le_self),
        (ae_all_iff.mpr hA_imp).filter_mono (ae_mono Measure.restrict_le_self)] with s hne hAs
      by_cases hsT : s ≤ T
      · by_cases hle : (s : WithTop ℝ≥0) ≤ τ_M ω
        · have hlt : (s : WithTop ℝ≥0) < τ_M ω := lt_of_le_of_ne hle hne
          have hlt_τ : (s : WithTop ℝ≥0) < τ ω := lt_of_lt_of_le hlt (hτM_le_τ ω)
          have h00 : Y_coeff 0 0 s ω = 0 := by
            rw [hihω 0 0 hn_pos s hlt_τ, magnusBivTerm_zero_zero]
          have hsum_s := summable_bivCoeff_pt hR₀ hsT hcω hsumω
          have hmaj_s :
              (∑' p : ℕ × ℕ, ‖Y_coeff p.1 p.2 s ω‖ * (R₀ / 2) ^ (p.1 + p.2)) ≤ (M : ℝ) + 1 :=
            hmajω s hlt
          have hY_bd := (bivSeriesSum_bound_and_tail (Y := fun a b ↦ Y_coeff a b s ω)
            (R₁ := R₀ / 2) (by positivity) M n h00 hsum_s hmaj_s hε hδ).1
          have hA_op (j' : Fin q) : ‖progToPredMatrix ℱ (A j') s ω‖ ≤ M_A :=
            ((Matrix.l2_opNorm_le_matrixFrobNorm _).trans
              (hAs j' ⟨zero_le, hsT⟩)).trans (hAj_le_MA j')
          have hsum_sig : (∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) •
                magnusSigmaProc hW T A B p.1 p.2 j s ω) =
              ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
                (ε ^ k * δ ^ (m - k)) • magnusSigmaAlg (fun j' k' ↦ Y_coeff j' k' s ω)
                  (fun j' ↦ progToPredMatrix ℱ (A j') s ω) k (m - k) j := by
            rw [sum_bivSIdx n (fun a b ↦ (ε ^ a * δ ^ b) •
              magnusSigmaAlg (fun j' k' ↦ Y_coeff j' k' s ω)
                (fun j' ↦ progToPredMatrix ℱ (A j') s ω) a b j) (by simp)]
            refine Finset.sum_congr rfl fun p hp ↦ congrArg _ ?_
            rw [magnusSigmaProc_def, ite_eq_left_iff.mpr fun h ↦ (h hsT).elim]
            refine magnusSigmaAlg_congr _ p.1 p.2 j fun j' k' _ hjk ↦ ?_
            rw [predictableLeftSample_eq_of_continuous (hmcω j' k') s]
            exact (hihω j' k' (lt_of_lt_of_le hjk (mem_bivSIdx.mp hp).2) s hlt_τ).symm
          have hΔ_bd : ‖Δσ j s ω‖ ≤ K_cl := by
            dsimp only [Δσ]; rw [hσω s hlt_τ j, hsum_sig]
            exact (hC_tay (fun j' k' ↦ Y_coeff j' k' s ω)
              (fun j' ↦ progToPredMatrix ℱ (A j') s ω) 0 h00 hsum_s hmaj_s hA_op
              (by simpa using hMB_nn) ε δ (hε.trans hρ_le_R₁) (hδ.trans hρ_le_R₁) hY_bd).1 j
          have habs : |Δσ j s ω r c| ≤ K_cl := (abs_entry_le_opNorm _ r c).trans hΔ_bd
          have hcl : max (-K_cl) (min K_cl (Δσ j s ω r c)) = Δσ j s ω r c := by
            rw [min_eq_right (abs_le.mp habs).2, max_eq_right (abs_le.mp habs).1]
          have hH_eq : H_clamp j s ω = Δσ j s ω r c := by
            dsimp only [H_clamp]; rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hsT, hle⟩).elim, hcl]
          rw [hH_eq, ite_eq_left_iff.mpr fun h ↦ (h hle).elim]
        · have hH_eq : H_clamp j s ω = 0 := by
            dsimp only [H_clamp]; exact ite_eq_right_iff.mpr fun h ↦ (hle h.2).elim
          rw [hH_eq, ite_eq_right_iff.mpr fun h ↦ (hle h).elim]
      · have hnotle : ¬ (s : WithTop ℝ≥0) ≤ τ_M ω := fun h ↦
          hsT (WithTop.coe_le_coe.mp (h.trans (hτM_le_T ω)))
        have hH_eq : H_clamp j s ω = 0 := by
          dsimp only [H_clamp]; exact ite_eq_right_iff.mpr fun h ↦ (hsT h.1).elim
        rw [hH_eq, ite_eq_right_iff.mpr fun h ↦ (hnotle h).elim]
  refine ⟨H_clamp, hH_abs, hH_bi, ?_⟩
  filter_upwards [ae_all_iff.mpr fun j ↦ (hΔσ_loc j).2, ae_all_iff.mpr hcoord]
    with ω hlinω hstω t ht
  rw [matLocalItoIntegral_apply, multiLocalItoIntegral_apply, indepMultiIto_apply]
  have hswap : (∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) *
        matLocalItoIntegral hW (magnusSigmaProc hW T A B p.1 p.2) t ω r c) =
      ∑ j : Fin q, ∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) *
        (hW.coord_isFilteredPreBrownianReal j).localItoIntegral
          (fun s ω ↦ magnusSigmaProc hW T A B p.1 p.2 j s ω r c) t ω := by
    simp_rw [matLocalItoIntegral_apply, multiLocalItoIntegral_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hst_t := hstω j t
  rw [stoppedProcess_eq_stoppedValue_apply, stoppedValue, min_eq_left ht.le] at hst_t
  change (hW.coord_isFilteredPreBrownianReal j).localItoIntegral
    (fun s ω ↦ Δσ j s ω r c) t ω = _ at hst_t
  rw [← hst_t, hlinω j t]

private lemma verification_step_M_L2 {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j)) (hB : IsBoundedProgMatrixProcess ℱ P T B)
    {Y_coeff : ℕ → ℕ → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY_ad : ∀ a b, ∀ t ≤ T, Measurable[ℱ t] (Y_coeff a b t))
    (hY_cont_all : ∀ᵐ ω ∂P, ∀ a b : ℕ, ContinuousOn (fun t ↦ Y_coeff a b t ω) (Icc 0 T))
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hY_sum : ∀ᵐ ω ∂P, Summable (fun p : ℕ × ℕ ↦
      sSup ((fun s ↦ ‖Y_coeff p.1 p.2 s ω‖) '' Icc 0 T) * R₀ ^ (p.1 + p.2)))
    (hA_bd : ∀ᵐ ω ∂P, ∀ j : Fin q, ∀ᵐ s ∂nnvolume.restrict (Icc 0 T),
      Matrix.matrixFrobNorm (progToPredMatrix ℱ (A j) s ω) ≤ procFrobSupNorm P T (A j))
    (hB_bd : ∀ᵐ ω ∂P, ∀ᵐ s ∂nnvolume.restrict (Icc 0 T),
      Matrix.matrixFrobNorm (progToPredMatrix ℱ B s ω) ≤ procFrobSupNorm P T B)
    (hmag_cont : ∀ᵐ ω ∂P, ∀ a b : ℕ, Continuous fun t ↦ magnusBivTerm hW T A B a b t ω)
    (hmu_int : ∀ᵐ ω ∂P, ∀ a b : ℕ, IntegrableOn (fun s ↦ magnusMuProc hW T A B a b s ω)
      (Iic T) nnvolume)
    {τ τ_M : Ω → WithTop ℝ≥0} (hτM_stop : IsStoppingTime ℱ τ_M)
    (hτM_le_τ : ∀ ω, τ_M ω ≤ τ ω) (hτM_le_T : ∀ ω, τ_M ω ≤ T) {M n : ℕ}
    (hn_pos : 0 < n)
    (hτM_maj : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ_M ω →
      (∑' p : ℕ × ℕ, ‖Y_coeff p.1 p.2 s ω‖ * (R₀ / 2) ^ (p.1 + p.2)) ≤ (M : ℝ) + 1)
    (hY_sde : ∀ ε δ : ℝ, |ε| < R₀ → |δ| < R₀ →
      ∃ σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ,
        (∀ j r c, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ j s ω r c)) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → ∀ j,
          σ j s ω = magnusSigmaCoeff ℝ ε (progToPredMatrix ℱ (A j) s ω)
            (bivSeriesSum (fun a b ↦ Y_coeff a b s ω) ε δ)) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
          bivSeriesSum (fun a b ↦ Y_coeff a b t ω) ε δ =
          matTimeIntegral (fun s ↦ magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω)
            (bivSeriesSum (fun a b ↦ Y_coeff a b s ω) ε δ)) t +
          matLocalItoIntegral hW σ t ω))
    (hih_all : ∀ᵐ ω ∂P, ∀ j' k' : ℕ, j' + k' < n → ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω →
      Y_coeff j' k' s ω = magnusBivTerm hW T A B j' k' s ω)
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hC_tay : ∀ (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ) (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ)
        (B_pt : Matrix (Fin d) (Fin d) ℝ),
      Y 0 0 = 0 → (Summable fun p : ℕ × ℕ ↦ ‖Y p.1 p.2‖ * (R₀ / 2) ^ (p.1 + p.2)) →
      (∑' p : ℕ × ℕ, ‖Y p.1 p.2‖ * (R₀ / 2) ^ (p.1 + p.2)) ≤ (M : ℝ) + 1 →
      (∀ j : Fin q, ‖A_pt j‖ ≤ ∑ j' : Fin q, procFrobSupNorm P T (A j')) →
      ‖B_pt‖ ≤ procFrobSupNorm P T B →
      ∀ ε δ : ℝ, |ε| ≤ R₀ / 2 → |δ| ≤ R₀ / 2 →
      have Y_sum := ∑' n : ℕ, ∑ r ∈ Finset.range (n + 1), (ε ^ r * δ ^ (n - r)) • Y r (n - r)
      ‖Y_sum‖ ≤ Real.pi / 2 →
      (∀ j : Fin q, ‖magnusSigmaCoeff ℝ ε (A_pt j) Y_sum -
        ∑ m ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (m + 1),
          (ε ^ r * δ ^ (m - r)) • magnusSigmaAlg Y A_pt r (m - r) j‖ ≤
        C * (|ε| + |δ|) ^ (n + 1)) ∧
      ‖magnusMuCoeff ℝ ε δ A_pt B_pt Y_sum -
        ∑ m ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (m + 1),
          (ε ^ r * δ ^ (m - r)) • magnusMuAlg Y A_pt B_pt r (m - r)‖ ≤
        C * (|ε| + |δ|) ^ (n + 1))
    (t₀ : ℝ≥0) (ht₀ : t₀ ≤ T) (r c : Fin d) (ε δ : ℝ)
    (hε : |ε| ≤ min (R₀ / 2) ((R₀ / 2) * (Real.pi / 2) / ((M : ℝ) + 2)))
    (hδ : |δ| ≤ min (R₀ / 2) ((R₀ / 2) * (Real.pi / 2) / ((M : ℝ) + 2))) :
    let E_t := {ω | (t₀ : WithTop ℝ≥0) < τ_M ω}
    let D := fun k t ω ↦ Y_coeff k (n - k) t ω - magnusBivTerm hW T A B k (n - k) t ω
    let U_ed := fun ω ↦ (∑ k ∈ Finset.range (n + 1), (ε ^ k * δ ^ (n - k)) • D k t₀ ω) r c
    let C_tail := ((M : ℝ) + 1) / (R₀ / 2) ^ (n + 1)
    let C_tot := 2 * (C_tail + (T : ℝ) * C) ^ 2 + 2 * (q : ℝ) * (T : ℝ) * C ^ 2
    IntegrableOn (fun ω ↦ (U_ed ω) ^ 2) E_t P ∧
    (∫ ω in E_t, (U_ed ω) ^ 2 ∂P) ≤ C_tot * (|ε| + |δ|) ^ (2 * (n + 1)) := by
  intro E_t D U_ed C_tail C_tot
  have := hW.isProbabilityMeasure
  let R₁ : ℝ := R₀ / 2
  have hR₁ : 0 < R₁ := by positivity
  have hR₁_lt : R₁ < R₀ := by dsimp [R₁]; linarith
  let ρ_M : ℝ := min R₁ (R₁ * (Real.pi / 2) / ((M : ℝ) + 2))
  have hρ_le_R₁ : ρ_M ≤ R₁ := min_le_left _ _
  have hρ_lt_R₀ : ρ_M < R₀ := hρ_le_R₁.trans_lt hR₁_lt
  let M_A : ℝ := ∑ j : Fin q, procFrobSupNorm P T (A j)
  have hAj_le_MA (j : Fin q) : procFrobSupNorm P T (A j) ≤ M_A :=
    Finset.single_le_sum (fun j' _ ↦ procFrobSupNorm_nonneg P T (A j')) (Finset.mem_univ j)
  have hEt_meas : MeasurableSet E_t := by
    rw [show E_t = {ω | τ_M ω ≤ (t₀ : WithTop ℝ≥0)}ᶜ by
      ext ω; simp only [E_t, Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]]
    exact (ℱ.le t₀ _ (hτM_stop.measurableSet_le t₀)).compl
  obtain ⟨σ, hσ_loc, hσ_eq, hY_eq⟩ := hY_sde ε δ (hε.trans_lt hρ_lt_R₀) (hδ.trans_lt hρ_lt_R₀)
  obtain ⟨H_clamp, hH_abs, hH_bi, hIto_eq⟩ := verification_step_M_ito hW hc hA hB hY_cont_all
    hR₀ hY_sum hA_bd hmag_cont hτM_stop hτM_le_τ hτM_le_T hn_pos hτM_maj hih_all hC_nn hC_tay
    r c hε hδ hσ_loc hσ_eq
  let K_cl : ℝ := C * (|ε| + |δ|) ^ (n + 1)
  have hK_cl_nn : 0 ≤ K_cl := by positivity
  have hpt_bd : ∀ᵐ ω ∂P, ω ∈ E_t →
      |U_ed ω| ≤ (C_tail + (T : ℝ) * C) * (|ε| + |δ|) ^ (n + 1) +
        |indepMultiIto hW H_clamp t₀ ω| := by
    filter_upwards [hY_cont_all, hY_sum, hτM_maj, hih_all, hY_eq, hIto_eq, hA_bd, hB_bd, hmu_int]
      with ω hcω hsumω hmajω hihω hYω hItoω hAω hBω hmuω ht₀_M
    have ht₀_M' : (t₀ : WithTop ℝ≥0) < τ_M ω := ht₀_M
    have ht₀_τ : (t₀ : WithTop ℝ≥0) < τ ω := lt_of_lt_of_le ht₀_M' (hτM_le_τ ω)
    have h00_s (s : ℝ≥0) (hs : s ≤ t₀) : Y_coeff 0 0 s ω = 0 := by
      rw [hihω 0 0 hn_pos s ((WithTop.coe_le_coe.mpr hs).trans_lt ht₀_τ), magnusBivTerm_zero_zero]
    have hsum_s {s : ℝ≥0} (hs : s ≤ T) :=
      summable_bivCoeff_pt (Y := fun a b t ↦ Y_coeff a b t ω) hR₀ hs hcω hsumω
    have hmaj_t₀ :
        (∑' p : ℕ × ℕ, ‖Y_coeff p.1 p.2 t₀ ω‖ * (R₀ / 2) ^ (p.1 + p.2)) ≤ (M : ℝ) + 1 :=
      hmajω t₀ ht₀_M
    have hbd_t₀ := bivSeriesSum_bound_and_tail (Y := fun a b ↦ Y_coeff a b t₀ ω)
      (R₁ := R₀ / 2) (by positivity) M n (h00_s t₀ le_rfl) (hsum_s ht₀) hmaj_t₀ hε hδ
    have hU_split :
        bivSeriesSum (fun a b ↦ Y_coeff a b t₀ ω) ε δ -
          ∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) • magnusBivTerm hW T A B p.1 p.2 t₀ ω =
        (∑ k ∈ Finset.range (n + 1), (ε ^ k * δ ^ (n - k)) • D k t₀ ω) +
        (bivSeriesSum (fun a b ↦ Y_coeff a b t₀ ω) ε δ -
          ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
            (ε ^ k * δ ^ (m - k)) • Y_coeff k (m - k) t₀ ω) := by
      rw [← sum_bivSIdx n (fun a b ↦ (ε ^ a * δ ^ b) • magnusBivTerm hW T A B a b t₀ ω)
        (by simp)]
      have hsub : (∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
            (ε ^ k * δ ^ (m - k)) • Y_coeff k (m - k) t₀ ω) -
          (∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
            (ε ^ k * δ ^ (m - k)) • magnusBivTerm hW T A B k (m - k) t₀ ω) =
          ∑ k ∈ Finset.range (n + 1), (ε ^ k * δ ^ (n - k)) • D k t₀ ω := by
        rw [← Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_eq_zero fun m hm ↦ ?_,
          zero_add, ← Finset.sum_sub_distrib]
        · exact Finset.sum_congr rfl fun k _ ↦ by simp [D, smul_sub]
        · rw [Finset.mem_range] at hm
          exact sub_eq_zero.mpr (Finset.sum_congr rfl fun k hk ↦ by
            rw [Finset.mem_range] at hk; rw [hihω k (m - k) (by omega) t₀ ht₀_τ])
      rw [← hsub]; abel
    have hA_ae_t (j : Fin q) := progToPredMatrix_ae_eq_time
      (by have h := hA j; rw [isBoundedProgMatrixProcess_def] at h; exact h.1) ω
    have hB_ae_t := progToPredMatrix_ae_eq_time
      (by have h := hB; rw [isBoundedProgMatrixProcess_def] at h; exact h.1) ω
    have hLHS : (bivSeriesSum (fun a b ↦ Y_coeff a b t₀ ω) ε δ -
          ∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) • magnusBivTerm hW T A B p.1 p.2 t₀ ω) r c =
        (∫ s in Iic t₀,
          (magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω)
            (bivSeriesSum (fun a b ↦ Y_coeff a b s ω) ε δ) -
            ∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) •
              magnusMuProc hW T A B p.1 p.2 s ω) r c ∂nnvolume) +
        indepMultiIto hW H_clamp t₀ ω := by
      have hS_eq : (∑ p ∈ bivSIdx n,
            (ε ^ p.1 * δ ^ p.2) • magnusBivTerm hW T A B p.1 p.2 t₀ ω) =
          (∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) •
            matTimeIntegral (fun s ↦ magnusMuProc hW T A B p.1 p.2 s ω) t₀) +
          (∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) •
            matLocalItoIntegral hW (magnusSigmaProc hW T A B p.1 p.2) t₀ ω) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p hp ↦ by
          rw [magnusBivTerm_eq hW T A B (by have := mem_bivSIdx.mp hp; omega), smul_add]
      rw [hYω t₀ ht₀_τ, hS_eq]
      have hAp_meas (j : Fin q) : Measurable (fun s ↦ progToPredMatrix ℱ (A j) s ω) :=
        ((isStronglyPredictable_progToPredMatrix
          (by have h := hA j; rw [isBoundedProgMatrixProcess_def] at h; exact h.1)).mono
          ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
      have hBp_meas : Measurable (fun s ↦ progToPredMatrix ℱ B s ω) :=
        ((isStronglyPredictable_progToPredMatrix
          (by have h := hB; rw [isBoundedProgMatrixProcess_def] at h; exact h.1)).mono
          ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
      have hint_mu : IntegrableOn (fun s ↦
          magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω)
            (bivSeriesSum (fun a b ↦ Y_coeff a b s ω) ε δ) r c) (Iic t₀) nnvolume :=
        integrableOn_magnusMuCoeff_of_bounds ht₀ ε δ (by linarith [Real.pi_pos])
          (bivSeriesSum_continuousOn_time hcω hsumω (hε.trans hρ_lt_R₀.le) (hδ.trans hρ_lt_R₀.le))
          (fun s hs ↦ (bivSeriesSum_bound_and_tail (Y := fun a b ↦ Y_coeff a b s ω)
            (R₁ := R₀ / 2) (by positivity) M n (h00_s s hs) (hsum_s (hs.trans ht₀))
            (hmajω s ((WithTop.coe_le_coe.mpr hs).trans_lt ht₀_M')) hε hδ).1)
          hAp_meas (fun j ↦ (hA_ae_t j).symm)
          (fun j ↦ (hAω j).mono fun s hs ↦
            ((Matrix.l2_opNorm_le_matrixFrobNorm _).trans hs).trans (hAj_le_MA j))
          hBp_meas hB_ae_t.symm
          (hBω.mono fun s hs ↦ (Matrix.l2_opNorm_le_matrixFrobNorm _).trans hs) r c
      let eval_rc : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
        { toFun := fun X ↦ X r c, map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl, cont := continuous_id.matrix_elem r c }
      have hint_p (p : ℕ × ℕ) : IntegrableOn (fun s ↦
          (ε ^ p.1 * δ ^ p.2) * magnusMuProc hW T A B p.1 p.2 s ω r c) (Iic t₀) nnvolume :=
        (eval_rc.integrable_comp ((hmuω p.1 p.2).mono_set (Iic_subset_Iic.mpr ht₀))).const_mul _
      have hsub_int : (∫ s in Iic t₀, (magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω)
            (bivSeriesSum (fun a b ↦ Y_coeff a b s ω) ε δ) -
            ∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) • magnusMuProc hW T A B p.1 p.2 s ω) r c
            ∂nnvolume) =
          (∫ s in Iic t₀, magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω)
            (bivSeriesSum (fun a b ↦ Y_coeff a b s ω) ε δ) r c ∂nnvolume) -
          ∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) *
            ∫ s in Iic t₀, magnusMuProc hW T A B p.1 p.2 s ω r c ∂nnvolume := by
        rw [show (fun s ↦ (magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω)
              (bivSeriesSum (fun a b ↦ Y_coeff a b s ω) ε δ) -
              ∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) • magnusMuProc hW T A B p.1 p.2 s ω) r c) =
            fun s ↦ magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω)
              (bivSeriesSum (fun a b ↦ Y_coeff a b s ω) ε δ) r c -
              ∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) * magnusMuProc hW T A B p.1 p.2 s ω r c by
            ext s; simp [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply],
          integral_sub hint_mu (integrable_finsetSum _ fun p _ ↦ hint_p p),
          integral_finsetSum _ fun p _ ↦ hint_p p]
        congr 1; exact Finset.sum_congr rfl fun p _ ↦ integral_const_mul _ _
      have hI_diff := hItoω t₀ ht₀_M'
      rw [hsub_int]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        matTimeIntegral_apply, smul_eq_mul] at hI_diff ⊢
      linarith
    have hdrift_bd : |∫ s in Iic t₀, (magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω)
          (bivSeriesSum (fun a b ↦ Y_coeff a b s ω) ε δ) -
          ∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) • magnusMuProc hW T A B p.1 p.2 s ω) r c
          ∂nnvolume| ≤
        (T : ℝ) * C * (|ε| + |δ|) ^ (n + 1) := by
      have hIic_sub : Iic t₀ ⊆ Icc (0 : ℝ≥0) T := fun s hs ↦ ⟨zero_le, hs.trans ht₀⟩
      have hae_bd : ∀ᵐ s ∂nnvolume.restrict (Iic t₀),
          ‖(magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω)
            (bivSeriesSum (fun a b ↦ Y_coeff a b s ω) ε δ) -
            ∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) • magnusMuProc hW T A B p.1 p.2 s ω) r c‖ ≤
          K_cl := by
        filter_upwards [ae_restrict_mem measurableSet_Iic,
          (ae_all_iff.mpr hA_ae_t).filter_mono (ae_mono Measure.restrict_le_self),
          hB_ae_t.filter_mono (ae_mono Measure.restrict_le_self),
          (ae_all_iff.mpr hAω).filter_mono (ae_mono (Measure.restrict_mono hIic_sub le_rfl)),
          hBω.filter_mono (ae_mono (Measure.restrict_mono hIic_sub le_rfl))]
          with s hs hAs_eq hBs_eq hAs_bd hBs_bd
        rw [Real.norm_eq_abs]; refine (abs_entry_le_opNorm _ r c).trans ?_
        have hsT : s ≤ T := hs.trans ht₀
        have hs_M : (s : WithTop ℝ≥0) < τ_M ω :=
          (WithTop.coe_le_coe.mpr (Set.mem_Iic.mp hs)).trans_lt ht₀_M'
        have hs_τ : (s : WithTop ℝ≥0) < τ ω := lt_of_lt_of_le hs_M (hτM_le_τ ω)
        have hmaj_s : (∑' p : ℕ × ℕ, ‖Y_coeff p.1 p.2 s ω‖ * (R₀ / 2) ^ (p.1 + p.2)) ≤
            (M : ℝ) + 1 := hmajω s hs_M
        have hsum_eq : (∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) • magnusMuProc hW T A B p.1 p.2 s ω) =
            ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
              (ε ^ k * δ ^ (m - k)) • magnusMuAlg (fun j' k' ↦ Y_coeff j' k' s ω)
                (fun j' ↦ A j' s ω) (B s ω) k (m - k) := by
          rw [sum_bivSIdx n (fun a b ↦ (ε ^ a * δ ^ b) •
            magnusMuAlg (fun j' k' ↦ Y_coeff j' k' s ω) (fun j' ↦ A j' s ω) (B s ω) a b)
            (by simp)]
          refine Finset.sum_congr rfl fun p hp ↦ congrArg _ ?_
          rw [magnusMuProc_def, ite_eq_left_iff.mpr fun h ↦ (h hsT).elim]
          exact magnusMuAlg_congr _ _ p.1 p.2 fun j' k' _ hjk ↦
            (hihω j' k' (lt_of_lt_of_le hjk (mem_bivSIdx.mp hp).2) s hs_τ).symm
        rw [hsum_eq]
        exact (hC_tay (fun j' k' ↦ Y_coeff j' k' s ω) (fun j' ↦ A j' s ω) (B s ω) (h00_s s hs)
          (hsum_s hsT) hmaj_s
          (fun j' ↦ by rw [← hAs_eq j']; exact ((Matrix.l2_opNorm_le_matrixFrobNorm _).trans
            (hAs_bd j')).trans (hAj_le_MA j'))
          (by rw [← hBs_eq]; exact (Matrix.l2_opNorm_le_matrixFrobNorm _).trans hBs_bd)
          ε δ (hε.trans hρ_le_R₁) (hδ.trans hρ_le_R₁)
          (bivSeriesSum_bound_and_tail (Y := fun a b ↦ Y_coeff a b s ω) (R₁ := R₀ / 2)
            (by positivity) M n (h00_s s hs) (hsum_s hsT) hmaj_s hε hδ).1).2
      have hnorm_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const_ae
        (by rw [TauCeti.nnvolume_Iic]; exact ENNReal.coe_lt_top) hae_bd
      rw [Real.norm_eq_abs, Measure.real, TauCeti.nnvolume_Iic, ENNReal.coe_toReal] at hnorm_le
      have ht₀_le_T : (t₀ : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht₀
      dsimp only [K_cl] at hnorm_le; nlinarith [hK_cl_nn]
    let I_dr : ℝ := ∫ s in Iic t₀, (magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω)
      (bivSeriesSum (fun a b ↦ Y_coeff a b s ω) ε δ) -
      ∑ p ∈ bivSIdx n, (ε ^ p.1 * δ ^ p.2) • magnusMuProc hW T A B p.1 p.2 s ω) r c ∂nnvolume
    have hU_eq : U_ed ω = I_dr + indepMultiIto hW H_clamp t₀ ω -
        (bivSeriesSum (fun a b ↦ Y_coeff a b t₀ ω) ε δ - ∑ m ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (m + 1), (ε ^ k * δ ^ (m - k)) • Y_coeff k (m - k) t₀ ω) r c := by
      have h1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M r c) hU_split
      simp only [Matrix.add_apply] at h1; rw [hLHS] at h1; dsimp only [U_ed, I_dr]; linarith
    rw [hU_eq]
    have htail_entry := (abs_entry_le_opNorm _ r c).trans hbd_t₀.2
    have htri := abs_sub (I_dr + indepMultiIto hW H_clamp t₀ ω)
      ((bivSeriesSum (fun a b ↦ Y_coeff a b t₀ ω) ε δ - ∑ m ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range (m + 1), (ε ^ k * δ ^ (m - k)) • Y_coeff k (m - k) t₀ ω) r c)
    have htri2 := abs_add_le I_dr (indepMultiIto hW H_clamp t₀ ω)
    have hdrift_bd' : |I_dr| ≤ (T : ℝ) * C * (|ε| + |δ|) ^ (n + 1) := hdrift_bd
    linarith [show (C_tail + (T : ℝ) * C) * (|ε| + |δ|) ^ (n + 1) =
      C_tail * (|ε| + |δ|) ^ (n + 1) + (T : ℝ) * C * (|ε| + |δ|) ^ (n + 1) by ring]
  have hU_meas : Measurable U_ed := by
    have hD_meas (k : ℕ) : Measurable (fun ω ↦ D k t₀ ω r c) :=
      (continuous_id.matrix_elem r c).measurable.comp
        (((hY_ad k (n - k) t₀ ht₀).mono (ℱ.le t₀) le_rfl).sub
          ((adapted_magnusBivTerm hW T
            (fun j ↦ (isBoundedProgMatrixProcess_def ℱ P T (A j) ▸ hA j).1)
            (isBoundedProgMatrixProcess_def ℱ P T B ▸ hB).1 k (n - k) t₀).mono
            (ℱ.le t₀) le_rfl))
    rw [show U_ed = fun ω ↦ ∑ k ∈ Finset.range (n + 1), (ε ^ k * δ ^ (n - k)) * D k t₀ ω r c by
      ext ω; simp [U_ed, Matrix.sum_apply, Matrix.smul_apply]]
    exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hD_meas k)
  have hI_sq_int : Integrable (fun ω ↦ (indepMultiIto hW H_clamp t₀ ω) ^ 2) P :=
    (hW.memLp_indepMultiIto hc hH_bi t₀).integrable_sq
  set A_c : ℝ := (C_tail + (T : ℝ) * C) * (|ε| + |δ|) ^ (n + 1)
  have hsq_bd : ∀ᵐ ω ∂P.restrict E_t,
      (U_ed ω) ^ 2 ≤ 2 * A_c ^ 2 + 2 * (indepMultiIto hW H_clamp t₀ ω) ^ 2 := by
    filter_upwards [ae_restrict_of_ae hpt_bd, ae_restrict_mem hEt_meas] with ω hω hmem
    have h1 := hω hmem; rw [← sq_abs (U_ed ω)]
    nlinarith [sq_nonneg (A_c - |indepMultiIto hW H_clamp t₀ ω|),
      sq_abs (indepMultiIto hW H_clamp t₀ ω), abs_nonneg (U_ed ω),
      show 0 ≤ A_c by positivity, abs_nonneg (indepMultiIto hW H_clamp t₀ ω)]
  have hdom_int :
      IntegrableOn (fun ω ↦ 2 * A_c ^ 2 + 2 * indepMultiIto hW H_clamp t₀ ω ^ 2) E_t P :=
    ((integrable_const (2 * A_c ^ 2)).add (hI_sq_int.const_mul 2)).integrableOn
  have hU_sq_int : IntegrableOn (fun ω ↦ (U_ed ω) ^ 2) E_t P :=
    hdom_int.mono' (hU_meas.pow_const 2).aestronglyMeasurable
      (hsq_bd.mono fun ω hω ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨hU_sq_int, ?_⟩
  have hqv_bd (ω : Ω) : multiItoQuadVar H_clamp t₀ ω ≤ (q : ℝ) * (T : ℝ) * K_cl ^ 2 := by
    rw [multiItoQuadVar_apply]
    refine (Finset.sum_le_sum (g := fun _ : Fin q ↦ (T : ℝ) * K_cl ^ 2) fun j _ ↦ ?_).trans
      (by simp [mul_assoc])
    rw [itoQuadVar_apply, show nnvolume.restrict (Ioc 0 t₀) = nnvolume.restrict (Iic t₀) from
      by rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl]
    let : IsFiniteMeasure (nnvolume.restrict (Iic t₀)) :=
      isFiniteMeasure_nnvolume_restrict_Iic''' t₀
    have hmeas_sq : AEStronglyMeasurable (fun s ↦ (H_clamp j s ω) ^ 2)
        (nnvolume.restrict (Iic t₀)) :=
      (((hH_bi j).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).pow_const 2 |>.aestronglyMeasurable
    have hint_sq : IntegrableOn (fun s ↦ (H_clamp j s ω) ^ 2) (Iic t₀) nnvolume :=
      Integrable.of_bound hmeas_sq (K_cl ^ 2) (.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hH_abs j s ω) 2)
    refine (setIntegral_mono_on hint_sq (integrable_const _) measurableSet_Iic fun s _ ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hH_abs j s ω) 2).trans ?_
    rw [setIntegral_const, Measure.real, TauCeti.nnvolume_Iic, ENNReal.coe_toReal, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht₀) (sq_nonneg _)
  have hI_sq_bd : (∫ ω, indepMultiIto hW H_clamp t₀ ω ^ 2 ∂P) ≤ (q : ℝ) * (T : ℝ) * K_cl ^ 2 := by
    rw [hW.integral_sq_indepMultiIto hc hH_bi t₀]
    exact (integral_mono (hW.integrable_multiItoQuadVar hc hH_bi t₀)
      (integrable_const _) hqv_bd).trans_eq (by simp)
  refine ((integral_mono_ae hU_sq_int hdom_int hsq_bd).trans
    (setIntegral_le_integral ((integrable_const _).add (hI_sq_int.const_mul 2))
      (.of_forall fun _ ↦ by positivity))).trans ?_
  rw [integral_add (integrable_const _) (hI_sq_int.const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  have halg : 2 * A_c ^ 2 + 2 * ((q : ℝ) * (T : ℝ) * K_cl ^ 2) =
      C_tot * (|ε| + |δ|) ^ (2 * (n + 1)) := by
    dsimp only [A_c, K_cl, C_tot]; rw [mul_pow, mul_pow, ← pow_mul, mul_comm (n + 1) 2]; ring
  linarith

private lemma verification_step_M {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j)) (hB : IsBoundedProgMatrixProcess ℱ P T B)
    {Y_coeff : ℕ → ℕ → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY_ad : ∀ a b, ∀ t ≤ T, Measurable[ℱ t] (Y_coeff a b t))
    (hY_cont : ∀ a b, ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y_coeff a b t ω) (Icc 0 T))
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hY_sum : ∀ᵐ ω ∂P, Summable (fun p : ℕ × ℕ ↦
      sSup ((fun s ↦ ‖Y_coeff p.1 p.2 s ω‖) '' Icc 0 T) * R₀ ^ (p.1 + p.2)))
    {τ τ_M : Ω → WithTop ℝ≥0} (hτM_stop : IsStoppingTime ℱ τ_M)
    (hτM_le_τ : ∀ ω, τ_M ω ≤ τ ω) (hτM_le_T : ∀ ω, τ_M ω ≤ T) {M : ℕ}
    (hτM_maj : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ_M ω →
      (∑' p : ℕ × ℕ, ‖Y_coeff p.1 p.2 s ω‖ * (R₀ / 2) ^ (p.1 + p.2)) ≤ (M : ℝ) + 1)
    (hY_sde : ∀ ε δ : ℝ, |ε| < R₀ → |δ| < R₀ →
      ∃ σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ,
        (∀ j r c, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ j s ω r c)) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → ∀ j,
          σ j s ω = magnusSigmaCoeff ℝ ε (progToPredMatrix ℱ (A j) s ω)
            (bivSeriesSum (fun a b ↦ Y_coeff a b s ω) ε δ)) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
          bivSeriesSum (fun a b ↦ Y_coeff a b t ω) ε δ =
          matTimeIntegral (fun s ↦ magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω)
            (bivSeriesSum (fun a b ↦ Y_coeff a b s ω) ε δ)) t +
          matLocalItoIntegral hW σ t ω))
    {n : ℕ} (hn_pos : 0 < n)
    (hih_all : ∀ᵐ ω ∂P, ∀ j' k' : ℕ, j' + k' < n → ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω →
      Y_coeff j' k' s ω = magnusBivTerm hW T A B j' k' s ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ_M ω →
      ∀ k ≤ n, Y_coeff k (n - k) t ω - magnusBivTerm hW T A B k (n - k) t ω = 0 := by
  have := hW.isProbabilityMeasure
  let R₁ : ℝ := R₀ / 2
  have hR₁ : 0 < R₁ := by positivity
  let D : ℕ → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun k t ω ↦
    Y_coeff k (n - k) t ω - magnusBivTerm hW T A B k (n - k) t ω
  let M_A : ℝ := ∑ j : Fin q, procFrobSupNorm P T (A j)
  let M_B : ℝ := procFrobSupNorm P T B
  have hMA_nn : 0 ≤ M_A := Finset.sum_nonneg fun j _ ↦ procFrobSupNorm_nonneg P T (A j)
  have hMB_nn : 0 ≤ M_B := procFrobSupNorm_nonneg P T B
  obtain ⟨C, hC_nn, hC_tay⟩ := exists_magnusAlg_taylor_remainder_bound_of_norm_le
    (d := d) (q := q) (R := R₁) (K_maj := (M : ℝ) + 1) (r_max := Real.pi / 2)
    (M_A := M_A) (M_B := M_B) hR₁ (by positivity) (by positivity) (by linarith [Real.pi_pos])
    hMA_nn hMB_nn n
  let ρ_M : ℝ := min R₁ (R₁ * (Real.pi / 2) / ((M : ℝ) + 2))
  have hρ_pos : 0 < ρ_M := lt_min hR₁ (by positivity)
  let C_tail : ℝ := ((M : ℝ) + 1) / R₁ ^ (n + 1)
  let C_tot : ℝ := 2 * (C_tail + (T : ℝ) * C) ^ 2 + 2 * (q : ℝ) * (T : ℝ) * C ^ 2
  have hY_cont_all : ∀ᵐ ω ∂P, ∀ a b : ℕ, ContinuousOn (fun t ↦ Y_coeff a b t ω) (Icc 0 T) :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ hY_cont a b
  have hA_bd := ae_all_iff.mpr fun j ↦ ae_bound_progToPredMatrix_of_isBounded' (hA j)
  have hB_bd := ae_bound_progToPredMatrix_of_isBounded' hB
  have hmag_cont := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦
    ae_continuous_magnusBivTerm hW hc T hA hB a b
  have hmu_int := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦
    ae_integrableOn_magnusMuProc hW hc T hA hB a b
  have hEt_meas (t₀ : ℝ≥0) : MeasurableSet {ω | (t₀ : WithTop ℝ≥0) < τ_M ω} := by
    rw [show {ω | (t₀ : WithTop ℝ≥0) < τ_M ω} = {ω | τ_M ω ≤ (t₀ : WithTop ℝ≥0)}ᶜ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]]
    exact (ℱ.le t₀ _ (hτM_stop.measurableSet_le t₀)).compl
  have hrat_zero (t₀ : ℚ≥0) (m : ℕ) (r c : Fin d) :
      ∀ᵐ ω ∂P, ((t₀ : ℝ≥0) : WithTop ℝ≥0) < τ_M ω →
        (∑ k ∈ Finset.range (n + 1), (1 / ((m : ℝ) + 1)) ^ k * D k t₀ ω r c) = 0 := by
    by_cases ht₀ : (t₀ : ℝ≥0) ≤ T
    · let x : ℝ := 1 / ((m : ℝ) + 1)
      have hx_le1 : |x| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]; exact div_le_one_of_le₀ (by linarith) (by positivity)
      let E_t := {ω | ((t₀ : ℝ≥0) : WithTop ℝ≥0) < τ_M ω}
      let V : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range (n + 1), x ^ k * D k t₀ ω r c
      have hV_scale (u : ℝ) (ω : Ω) :
          (∑ k ∈ Finset.range (n + 1), ((u * x) ^ k * u ^ (n - k)) • D k t₀ ω) r c =
          u ^ n * V ω := by
        simp only [V, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpow : u ^ n = u ^ k * u ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk_le]
        rw [mul_pow, hpow]; ring
      have hL2_call (ε δ : ℝ) (hε : |ε| ≤ ρ_M) (hδ : |δ| ≤ ρ_M) :=
        verification_step_M_L2 hW hc hA hB hY_ad hY_cont_all hR₀ hY_sum hA_bd hB_bd hmag_cont
          hmu_int hτM_stop hτM_le_τ hτM_le_T hn_pos hτM_maj hY_sde hih_all hC_nn hC_tay
          t₀ ht₀ r c ε δ hε hδ
      have hbase := hL2_call (ρ_M * x) ρ_M
        (by rw [abs_mul, abs_of_pos hρ_pos]; exact mul_le_of_le_one_right hρ_pos.le hx_le1)
        (by rw [abs_of_pos hρ_pos])
      have hV_sq_int : IntegrableOn (fun ω ↦ (V ω) ^ 2) E_t P :=
        (hbase.1.const_mul ((ρ_M ^ (2 * n))⁻¹)).congr (.of_forall fun ω ↦ by
          dsimp only; rw [hV_scale ρ_M ω, mul_pow, ← pow_mul, mul_comm n 2]
          field_simp [hρ_pos.ne'])
      have hint_le0 : (∫ ω in E_t, (V ω) ^ 2 ∂P) ≤ 0 := by
        refine le_of_forall_pos_le_add fun η hη ↦ ?_; rw [zero_add]
        have hCtot_nn : 0 ≤ C_tot := by positivity
        let K_bd : ℝ := C_tot * 2 ^ (2 * (n + 1)) + 1
        have hK_pos : 0 < K_bd := by positivity
        let u : ℝ := min ρ_M (Real.sqrt (η / K_bd))
        have hu_pos : 0 < u := lt_min hρ_pos (Real.sqrt_pos.mpr (by positivity))
        have hu_le : u ≤ ρ_M := min_le_left _ _
        have hL2_u := (hL2_call (u * x) u
          (by rw [abs_mul, abs_of_pos hu_pos]
              exact (mul_le_of_le_one_right hu_pos.le hx_le1).trans hu_le)
          (by rw [abs_of_pos hu_pos]; exact hu_le)).2
        have hLHS_u : (∫ ω in E_t,
            ((∑ k ∈ Finset.range (n + 1), ((u * x) ^ k * u ^ (n - k)) • D k t₀ ω) r c) ^ 2 ∂P) =
            u ^ (2 * n) * ∫ ω in E_t, (V ω) ^ 2 ∂P := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun (hEt_meas t₀) fun ω _ ↦ ?_
          rw [hV_scale u ω, mul_pow, ← pow_mul, mul_comm n 2]
        rw [hLHS_u] at hL2_u
        have hRHS_u : C_tot * (|u * x| + |u|) ^ (2 * (n + 1)) ≤ u ^ (2 * n) * (K_bd * u ^ 2) := by
          have hsum_le : |u * x| + |u| ≤ 2 * u := by
            rw [abs_mul, abs_of_pos hu_pos]; nlinarith [mul_le_of_le_one_right hu_pos.le hx_le1]
          calc C_tot * (|u * x| + |u|) ^ (2 * (n + 1))
              ≤ C_tot * (2 * u) ^ (2 * (n + 1)) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum_le _) hCtot_nn
            _ = u ^ (2 * n) * (C_tot * 2 ^ (2 * (n + 1)) * u ^ 2) := by
                rw [mul_pow, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; ring
            _ ≤ u ^ (2 * n) * (K_bd * u ^ 2) := by gcongr; linarith
        have hdiv := le_of_mul_le_mul_left (hL2_u.trans hRHS_u) (pow_pos hu_pos (2 * n))
        have hu_sq : u ^ 2 ≤ η / K_bd :=
          (pow_le_pow_left₀ hu_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
        exact hdiv.trans ((mul_le_mul_of_nonneg_left hu_sq hK_pos.le).trans_eq
          (mul_div_cancel₀ η hK_pos.ne'))
      have hint_eq0 : (∫ ω in E_t, (V ω) ^ 2 ∂P) = 0 :=
        le_antisymm hint_le0 (setIntegral_nonneg (hEt_meas t₀) fun _ _ ↦ sq_nonneg _)
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun ω ↦ sq_nonneg (V ω))
        hV_sq_int).mp hint_eq0
      rw [EventuallyEq, ae_restrict_iff' (hEt_meas t₀)] at hae0
      exact hae0.mono fun ω hω htM ↦ sq_eq_zero_iff.mp (hω htM)
    · exact .of_forall fun ω htM ↦
        (ht₀ (WithTop.coe_le_coe.mp (htM.le.trans (hτM_le_T ω)))).elim
  have hD_cont := ae_all_iff.mpr fun k ↦
    (hY_cont k (n - k)).and (ae_continuous_magnusBivTerm hW hc T hA hB k (n - k))
  filter_upwards [hD_cont,
    ae_all_iff.mpr fun t₀ : ℚ≥0 ↦ ae_all_iff.mpr fun m : ℕ ↦
      ae_all_iff.mpr fun r : Fin d ↦ ae_all_iff.mpr fun c : Fin d ↦ hrat_zero t₀ m r c]
    with ω hDcω hratω t ht k hk
  refine extend_eq_zero_from_nnrat (hτM_le_T ω) ((hDcω k).1.sub (hDcω k).2.continuousOn)
    (fun q₀ hq₀ ↦ ?_) t ht
  ext r c; rw [Matrix.zero_apply]
  exact eq_zero_of_hom_poly_eval_zero (fun m ↦ hratω q₀ m r c hq₀) k hk

private lemma exists_rat_tendsto_of_abs_lt {R ε : ℝ} (hε : |ε| < R) :
    ∃ q : ℕ → ℚ, (∀ k, |(q k : ℝ)| < R) ∧ Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝 ε) := by
  have hex (k : ℕ) : ∃ q : ℚ, |(q : ℝ) - ε| < 1 / ((k : ℝ) + 1) ∧ |(q : ℝ)| < R := by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hlt : max (-R) (ε - 1 / ((k : ℝ) + 1)) < min R (ε + 1 / ((k : ℝ) + 1)) := by
      have := abs_lt.mp hε; simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hlt
    exact ⟨q, abs_lt.mpr ⟨by linarith [(le_max_right _ _).trans_lt hqa],
        by linarith [hqb.trans_le (min_le_right _ _)]⟩,
      abs_lt.mpr ⟨(le_max_left _ _).trans_lt hqa, hqb.trans_le (min_le_left _ _)⟩⟩
  choose q hq_dist hq_bd using hex
  refine ⟨q, hq_bd, Metric.tendsto_atTop.mpr fun η hη ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  refine ⟨N, fun k hk ↦ ?_⟩; rw [Real.dist_eq]
  exact (hq_dist k).trans_le
    ((one_div_le_one_div_of_le (by positivity) (by norm_cast; omega)).trans hN.le)

private lemma verification_zero_time {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {Y_coeff : ℕ → ℕ → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY_cont : ∀ a b, ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y_coeff a b t ω) (Icc 0 T))
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hY_sum : ∀ᵐ ω ∂P, Summable (fun p : ℕ × ℕ ↦
      sSup ((fun s ↦ ‖Y_coeff p.1 p.2 s ω‖) '' Icc 0 T) * R₀ ^ (p.1 + p.2)))
    {τ : Ω → WithTop ℝ≥0}
    (hY_sde : ∀ ε δ : ℝ, |ε| < R₀ → |δ| < R₀ →
      ∃ σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ,
        (∀ j r c, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ j s ω r c)) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → ∀ j,
          σ j s ω = magnusSigmaCoeff ℝ ε (progToPredMatrix ℱ (A j) s ω)
            (bivSeriesSum (fun a b ↦ Y_coeff a b s ω) ε δ)) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
          bivSeriesSum (fun a b ↦ Y_coeff a b t ω) ε δ =
          matTimeIntegral (fun s ↦ magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω)
            (bivSeriesSum (fun a b ↦ Y_coeff a b s ω) ε δ)) t +
          matLocalItoIntegral hW σ t ω)) :
    ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < τ ω → ∀ a b : ℕ, Y_coeff a b 0 ω = 0 := by
  have := hW.isProbabilityMeasure
  have hY_cont_all : ∀ᵐ ω ∂P, ∀ a b : ℕ, ContinuousOn (fun t ↦ Y_coeff a b t ω) (Icc 0 T) :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ hY_cont a b
  have hrat_z (p : ℚ × ℚ) : ∀ᵐ ω ∂P, |(p.1 : ℝ)| < R₀ → |(p.2 : ℝ)| < R₀ →
      (0 : WithTop ℝ≥0) < τ ω → bivSeriesSum (fun a b ↦ Y_coeff a b 0 ω) p.1 p.2 = 0 := by
    by_cases hp : |(p.1 : ℝ)| < R₀ ∧ |(p.2 : ℝ)| < R₀
    · obtain ⟨σ, hσ_loc, _, hσ_eq⟩ := hY_sde (p.1 : ℝ) (p.2 : ℝ) hp.1 hp.2
      have hI0 (r c : Fin d) := hW.multiLocalItoIntegral_zero_time_ae_eq hc fun j ↦ hσ_loc j r c
      filter_upwards [hσ_eq, ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦ hI0 r c]
        with ω hω hI0ω _ _ hτ0
      have h0 := hω 0 hτ0; rw [matTimeIntegral_zero_time, zero_add] at h0
      rw [h0]; ext r c; rw [matLocalItoIntegral_apply]; exact hI0ω r c
    · exact .of_forall fun _ h1 h2 _ ↦ (hp ⟨h1, h2⟩).elim
  filter_upwards [hY_cont_all, hY_sum, ae_all_iff.mpr hrat_z] with ω hcω hsumω hratω hτ0 a b
  have hsum0 : Summable (fun p : ℕ × ℕ ↦ ‖Y_coeff p.1 p.2 0 ω‖ * (R₀ / 2) ^ (p.1 + p.2)) :=
    summable_bivCoeff_pt (Y := fun a b t ↦ Y_coeff a b t ω) hR₀ zero_le hcω hsumω
  refine bivPowerSeries_coeff_eq_zero_of_eq_zero
    (Y := fun a b ↦ Y_coeff a b 0 ω) (R := R₀ / 2) (by positivity) hsum0 ?_ a b
  intro ε δ hε hδ
  have hcont_ed := bivSeriesSum_continuousOn_params
    (Y := fun a b ↦ Y_coeff a b 0 ω) (by positivity) hsum0
  obtain ⟨q₁, hq₁_bd, hq₁_tend⟩ := exists_rat_tendsto_of_abs_lt hε
  obtain ⟨q₂, hq₂_bd, hq₂_tend⟩ := exists_rat_tendsto_of_abs_lt hδ
  have hY_tend := (hcont_ed (ε, δ) ⟨abs_le.mp hε.le, abs_le.mp hδ.le⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hq₁_tend.prodMk_nhds hq₂_tend)
      (.of_forall fun k ↦ ⟨abs_le.mp (hq₁_bd k).le, abs_le.mp (hq₂_bd k).le⟩))
  have hY_z (k : ℕ) : bivSeriesSum (fun a b ↦ Y_coeff a b 0 ω) (q₁ k) (q₂ k) = 0 :=
    hratω (q₁ k, q₂ k) ((hq₁_bd k).trans (half_lt_self hR₀))
      ((hq₂_bd k).trans (half_lt_self hR₀)) hτ0
  have hY_z_tend : Tendsto ((fun p : ℝ × ℝ ↦ bivSeriesSum (fun a b ↦ Y_coeff a b 0 ω) p.1 p.2)
      ∘ fun k ↦ ((q₁ k : ℝ), (q₂ k : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun k ↦ (hY_z k).symm
  change bivSeriesSum (fun a b ↦ Y_coeff a b 0 ω) ε δ = 0
  exact tendsto_nhds_unique hY_tend hY_z_tend

/-- **Verification Lemma** (`\label{lem:verification}`): if a family of adapted, a.s. continuous
matrix processes `Y_coeff a b` has a.s. convergent bivariate power series `Y_sum ε δ` on
`(-R₀, R₀)²` solving the logarithmic Magnus SDE `\label{eq:SDE_linear_bbb}` up to a stopping time
`τ ≤ T`, then `Y_coeff a b` coincides `P`-a.s. on `[0, τ)` with the recursively constructed
stochastic Magnus term `magnusBivTerm hW T A B a b`. -/
theorem verification_magnusBivTerm {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B)
    (Y_coeff : ℕ → ℕ → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hY_ad : ∀ a b, ∀ t ≤ T, Measurable[ℱ t] (Y_coeff a b t))
    (hY_cont : ∀ a b, ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y_coeff a b t ω) (Icc 0 T))
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hY_sum : ∀ᵐ ω ∂P,
      Summable (fun p : ℕ × ℕ ↦
        sSup ((fun s ↦ ‖Y_coeff p.1 p.2 s ω‖) '' Icc 0 T) * R₀ ^ (p.1 + p.2)))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_le : ∀ ω, τ ω ≤ T)
    (hY_sde : ∀ ε δ : ℝ, |ε| < R₀ → |δ| < R₀ →
      ∃ σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ,
        (∀ j r c, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ j s ω r c)) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → ∀ j,
          σ j s ω = magnusSigmaCoeff ℝ ε (progToPredMatrix ℱ (A j) s ω)
            (∑' n : ℕ, ∑ r ∈ Finset.range (n + 1),
              (ε ^ r * δ ^ (n - r)) • Y_coeff r (n - r) s ω)) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
          (∑' n : ℕ, ∑ r ∈ Finset.range (n + 1),
            (ε ^ r * δ ^ (n - r)) • Y_coeff r (n - r) t ω) =
          matTimeIntegral (fun s ↦ magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω)
            (∑' n : ℕ, ∑ r ∈ Finset.range (n + 1),
              (ε ^ r * δ ^ (n - r)) • Y_coeff r (n - r) s ω)) t +
          matLocalItoIntegral hW σ t ω)) :
    ∀ a b : ℕ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      Y_coeff a b t ω = magnusBivTerm hW T A B a b t ω := by
  have := hW.isProbabilityMeasure
  have hY_zero0 := verification_zero_time hW hc hY_cont hR₀ hY_sum hY_sde
  obtain ⟨τ_M, hτM_stop, hτM_le_τ, hτM_le_T, hτM_ev⟩ :=
    exists_localizing_maj_stoppingTime hR₀ hY_ad hY_cont hY_sum hτ hτ_le hY_zero0
  suffices hdeg : ∀ n : ℕ, ∀ a b : ℕ, a + b = n →
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
        Y_coeff a b t ω = magnusBivTerm hW T A B a b t ω by
    intro a b; exact hdeg (a + b) a b rfl
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · intro a b hab
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
      obtain ⟨σ, hσ_loc, hσ_eq, hY0_sde⟩ := hY_sde 0 0 (by simpa using hR₀) (by simpa using hR₀)
      have hrat0 (q₀ : ℚ≥0) :
          ∀ᵐ ω ∂P, ((q₀ : ℝ≥0) : WithTop ℝ≥0) < τ ω → Y_coeff 0 0 q₀ ω = 0 := by
        have hloc (j : Fin q) (r c : Fin d) :=
          (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_eq_zero_on_event_ae (hc j)
            (hσ_loc j r c) (q₀ : ℝ≥0)
        filter_upwards [hσ_eq, hY0_sde,
          ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦ hloc j r c]
          with ω hσω hYω hlocω hq₀
        have h1 := hYω q₀ hq₀
        have hmu0 (s : ℝ≥0) : magnusMuCoeff ℝ 0 0 (fun j ↦ A j s ω) (B s ω)
            (∑' m : ℕ, ∑ r ∈ Finset.range (m + 1),
              ((0 : ℝ) ^ r * (0 : ℝ) ^ (m - r)) • Y_coeff r (m - r) s ω) = 0 := by
          simp [magnusMuCoeff_def, magnusSigmaCoeff_def]
        rw [show matTimeIntegral (fun s ↦ magnusMuCoeff ℝ 0 0 (fun j ↦ A j s ω) (B s ω)
            (∑' m : ℕ, ∑ r ∈ Finset.range (m + 1),
              ((0 : ℝ) ^ r * (0 : ℝ) ^ (m - r)) • Y_coeff r (m - r) s ω)) q₀ = 0 by
            simp_rw [hmu0]; exact matTimeIntegral_zero (q₀ : ℝ≥0),
          zero_add, bivPowerSeries_eval_zero (Y := fun a b ↦ Y_coeff a b (q₀ : ℝ≥0) ω)] at h1
        rw [h1]; ext r c
        rw [matLocalItoIntegral_apply, multiLocalItoIntegral_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun j _ ↦ hlocω j r c fun s hs ↦ ?_
        have hsτ : (s : WithTop ℝ≥0) < τ ω := (WithTop.coe_le_coe.mpr hs.2).trans_lt hq₀
        rw [hσω s hsτ j, magnusSigmaCoeff_def, zero_smul, Matrix.zero_apply]
      filter_upwards [hY_cont 0 0, ae_all_iff.mpr hrat0] with ω hc0 hratω t ht
      rw [magnusBivTerm_zero_zero]
      exact extend_eq_zero_from_nnrat (hτ_le ω) hc0 hratω t ht
    · have hih_all : ∀ᵐ ω ∂P, ∀ j' k' : ℕ, j' + k' < n → ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω →
          Y_coeff j' k' s ω = magnusBivTerm hW T A B j' k' s ω :=
        ae_all_iff.mpr fun j' ↦ ae_all_iff.mpr fun k' ↦ by
          by_cases hlt : j' + k' < n
          · exact (ih (j' + k') hlt j' k' rfl).mono fun ω hω _ ↦ hω
          · exact .of_forall fun _ h ↦ (hlt h).elim
      have hstep (M : ℕ) := verification_step_M hW hc hA hB hY_ad hY_cont hR₀ hY_sum
        (hτM_stop M) (hτM_le_τ M) (hτM_le_T M) (hτM_ev.mono fun ω hω ↦ hω.1 M)
        hY_sde hn_pos hih_all
      intro a b hab
      filter_upwards [hτM_ev, ae_all_iff.mpr hstep] with ω hτMω hMω t ht
      obtain ⟨M, hMeq⟩ := hτMω.2
      have hD0 := hMω M t (hMeq ▸ ht) a (by omega)
      rw [show n - a = b by omega] at hD0
      exact sub_eq_zero.mp hD0

end VerificationLemma

end Papers.arxiv_2001_01098

end
end
