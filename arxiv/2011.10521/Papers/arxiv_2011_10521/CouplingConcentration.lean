module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weina Wang, Qiaomin Xie, Mor
   Harchol-Balter, "Zero Queueing for Multi-Server Jobs", arXiv:2011.10521 (v2),
   https://arxiv.org/abs/2011.10521. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import Papers.arxiv_2011_10521.CouplingFiltration

import PaperLib.Probability.PointProcess.CenteredPoissonMaximal
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Maximal Bennett Concentration for the Coupled Arrival and Departure Counting Processes

Establishes continuous-time finite-horizon maximal Bennett concentration inequalities on `[0, T]`
for both the coupled class-`i` arrival counting process `coupledArrCount Q i` (centered at
`Q.arrivalRate i * t`) and the coupled auxiliary class-`i` departure counting process
`coupledDepCount Q i` (centered at its random predictable compensator `auxDepCompensator Q i t`).

Rather than assuming external continuous-time Poisson martingale machinery on an enlarged
filtration, both bounds are deduced simultaneously from a unified approximate exponential
supermartingale inequality on dyadic grids `t_k = k * T / 2^m` (`k ≤ 2^m`), conditioned on the
stopped Poisson clock and revealed uniform marks `(u₀, M|_{(0, t_k]}, (ξ_r)_{r < clock(t_k)})`,
and passed to the limit `m → ∞` via
`ProbabilityTheory.measureReal_exists_abs_sub_gt_le_of_dyadic_supermartingale`.

## Main declarations

* `Papers.arxiv_2011_10521.maximal_bennett_of_markCount`: unified two-sided maximal Bennett
  concentration bound for state-dependent coupled mark counts on `[0, T]`.
* `Papers.arxiv_2011_10521.coupledArrCount_maximal_bennett`: maximal Bennett tail bound for
  `sup_{0 ≤ t ≤ T} |coupledArrCount Q i t - λ_i t|`.
* `Papers.arxiv_2011_10521.coupledDepCount_maximal_bennett`: maximal Bennett tail bound for
  `sup_{0 ≤ t ≤ T} |coupledDepCount Q i t - auxDepCompensator Q i t|`.

## Source correspondence

* Section 6.2 (`process-level.tex`) and Appendix A (`proof_process_level.tex`, Step 1 Poisson
  maximal concentration bounds using Draief--Massoulié Proposition 5.2).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2011_10521

private lemma measurable_measure_restrict' {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) : Measurable (fun ν : Measure X ↦ ν.restrict s) :=
  Measure.measurable_measure.mpr fun A hA ↦ by
    simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hs)

private lemma dyadic_partialSups_exp_le {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀]
    (B : (Fin K → ℕ) → Set ℝ) (hB_meas : ∀ y, MeasurableSet (B y))
    (rate : (Fin K → ℕ) → ℝ) (hr0 : ∀ y, 0 ≤ rate y) (hrΛ : ∀ y, rate y ≤ Q.unifRate)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ y, rate y ≤ R)
    (hB_vol : ∀ y, (volume.restrict (Set.Ioc (0 : ℝ) 1)).real (B y) = rate y / Q.unifRate)
    (T : ℝ≥0) (θ : ℝ) :
    ∃ C_bound : ℕ → ℝ, Tendsto C_bound atTop (𝓝 1) ∧
      ∀ m : ℕ, ∀ c : ℝ, 0 < c →
        (coupledMeasure Q ν₀).real {ω | c ≤ partialSups (fun (k : ℕ) ω' ↦
          Real.exp (θ * (markCount Q B ω' (clockCount ω' ((k : ℝ≥0) * T / 2 ^ m)) : ℝ) -
            (Real.exp θ - 1) *
              ∫ s in (0 : ℝ)..(((k : ℝ≥0) * T / 2 ^ m : ℝ≥0) : ℝ),
                rate (auxQueue Q s.toNNReal ω'))) (2 ^ m) ω} ≤ C_bound m / c := by
  classical
  let P := coupledMeasure Q ν₀
  have hprm := isPoissonRandomMeasure_coupledMeasure Q ν₀
  let _ := isLocallyFiniteMeasure_unifRate_nnvolume Q
  let _ := isProbabilityMeasure_unitIoc
  let α : ℝ := Real.exp θ - 1
  let θp : ℝ := max θ 0
  let C_const : ℝ :=
    (Q.unifRate + |α| * R) ^ 2 * Real.exp ((Q.unifRate + |α| * R) * (T : ℝ)) +
      (Q.unifRate + |α| * R) * (|α| * R) * Real.exp (|α| * R * (T : ℝ)) +
      Real.exp (|α| * R * (T : ℝ)) * (Q.unifRate * Real.exp θp) ^ 2 *
        Real.exp (Q.unifRate * (T : ℝ) * Real.exp θp)
  have hC_nn : 0 ≤ C_const := by
    have h1 := Q.unifRate_pos.le
    positivity
  let C_bound : ℕ → ℝ := fun m ↦ Real.exp (C_const * (T : ℝ) ^ 2 / 2 ^ m)
  have hC_lim : Tendsto C_bound atTop (𝓝 1) := by
    have h0 : Tendsto (fun m : ℕ ↦ C_const * (T : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ m)
        atTop (𝓝 (C_const * (T : ℝ) ^ 2 * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have h0' : Tendsto (fun m : ℕ ↦ C_const * (T : ℝ) ^ 2 / 2 ^ m) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_zero] using h0
    simpa [Function.comp_def, C_bound] using (Real.continuous_exp.tendsto 0).comp h0'
  refine ⟨C_bound, hC_lim, fun m c hc ↦ ?_⟩
  let E : Set (CoupledSample K) := {ω | ω.2.1 (Set.Ioc 0 T) < ∞}
  have hE : MeasurableSet E :=
    ((Measure.measurable_coe measurableSet_Ioc).comp measurable_snd.fst) measurableSet_Iio
  have hE_ae : ∀ᵐ ω ∂P, ω ∈ E := hprm.ae_lt_top measurableSet_Ioc measure_Ioc_lt_top
  let Ω₀ := {ω : CoupledSample K // ω ∈ E}
  let P₀ : Measure Ω₀ := P.comap Subtype.val
  have hemb : MeasurableEmbedding (Subtype.val : Ω₀ → CoupledSample K) :=
    MeasurableEmbedding.subtype_coe hE
  have _ : IsProbabilityMeasure P₀ := hemb.isProbabilityMeasure_comap (by simpa using hE_ae)
  let tgrid (k : ℕ) : ℝ≥0 := min ((k : ℝ≥0) * T / 2 ^ m) T
  have htgrid_mono : Monotone tgrid := fun _ _ hij ↦ min_le_min_right T (by gcongr)
  have htgrid_le : ∀ k, tgrid k ≤ T := fun k ↦ min_le_right _ _
  have htgrid_eq : ∀ {k : ℕ}, k ≤ 2 ^ m → tgrid k = (k : ℝ≥0) * T / 2 ^ m := fun {k} hk ↦ by
    refine min_eq_left ?_
    have hk' : (k : ℝ≥0) ≤ ((2 ^ m : ℕ) : ℝ≥0) := Nat.cast_le.mpr hk
    push_cast at hk'
    have h1 : (k : ℝ≥0) * T / 2 ^ m ≤ (2 : ℝ≥0) ^ m * T / 2 ^ m := by gcongr
    simpa using h1
  let histMap (k : ℕ) (ω : CoupledSample K) : CoupledSample K :=
    (ω.1, (ω.2.1).restrict (Set.Ioc 0 (tgrid k)),
      fun r ↦ if r < clockCount ω (tgrid k) then ω.2.2 r else 0)
  have hm_histMap : ∀ k : ℕ, Measurable (histMap k) := fun k ↦ by
    refine measurable_fst.prodMk
      (((measurable_measure_restrict' measurableSet_Ioc).comp measurable_snd.fst).prodMk ?_)
    refine measurable_pi_iff.mpr fun r ↦ ?_
    exact Measurable.ite
      ((measurable_clockCount (tgrid k)) (Set.to_countable {n : ℕ | r < n}).measurableSet)
      ((measurable_pi_apply r).comp measurable_snd.snd) measurable_const
  let histProj₀ (k : ℕ) (ω : Ω₀) : CoupledSample K := histMap k ω.1
  have hm_histProj₀ : ∀ k : ℕ, Measurable (histProj₀ k) :=
    fun k ↦ (hm_histMap k).comp measurable_subtype_coe
  let ℱ : Filtration ℕ inferInstance :=
    { seq := fun k ↦ MeasurableSpace.comap (histProj₀ k) inferInstance
      mono' := fun i j hij ↦ by
        let restrHist (p : CoupledSample K) : CoupledSample K :=
          (p.1, p.2.1.restrict (Set.Ioc 0 (tgrid i)),
            fun r ↦ if r < clockCount p (tgrid i) then p.2.2 r else 0)
        have hm_restr : Measurable restrHist := by
          refine measurable_fst.prodMk
            (((measurable_measure_restrict' measurableSet_Ioc).comp measurable_snd.fst).prodMk ?_)
          refine measurable_pi_iff.mpr fun r ↦ ?_
          exact Measurable.ite
            ((measurable_clockCount (tgrid i)) (Set.to_countable {n : ℕ | r < n}).measurableSet)
            ((measurable_pi_apply r).comp measurable_snd.snd) measurable_const
        have hcomp : histProj₀ i = restrHist ∘ histProj₀ j := by
          funext ω
          have hij_t : tgrid i ≤ tgrid j := htgrid_mono hij
          have hfin_j : ω.1.2.1 (Set.Ioc 0 (tgrid j)) < ∞ :=
            (measure_mono (Set.Ioc_subset_Ioc_right (htgrid_le j))).trans_lt ω.2
          have hclk_ij : clockCount ω.1 (tgrid i) ≤ clockCount ω.1 (tgrid j) := by
            rw [clockCount_apply, clockCount_apply]
            exact Nat.floor_mono (ENNReal.toNNReal_mono hfin_j.ne
              (measure_mono (Set.Ioc_subset_Ioc_right hij_t)))
          have hm_res : ((ω.1.2.1).restrict (Set.Ioc 0 (tgrid j))).restrict (Set.Ioc 0 (tgrid i)) =
              (ω.1.2.1).restrict (Set.Ioc 0 (tgrid i)) := by
            rw [Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioc, max_self,
              min_eq_left hij_t]
          have hclk_res : clockCount (histProj₀ j ω) (tgrid i) = clockCount ω.1 (tgrid i) := by
            simp only [histProj₀, histMap, clockCount_apply,
              Measure.restrict_apply measurableSet_Ioc,
              Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hij_t)]
          dsimp only [Function.comp_apply, restrHist, histProj₀, histMap]
          refine Prod.ext rfl (Prod.ext hm_res.symm ?_)
          funext r
          rw [hclk_res]
          by_cases hr : r < clockCount ω.1 (tgrid i)
          · have hrj : r < clockCount ω.1 (tgrid j) := hr.trans_le hclk_ij
            simp only [hr, hrj, ↓reduceIte]
          · simp only [hr, ↓reduceIte]
        change MeasurableSpace.comap (histProj₀ i) inferInstance ≤
          MeasurableSpace.comap (histProj₀ j) inferInstance
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hm_restr.comap_le
      le' := fun k ↦ (hm_histProj₀ k).comap_le }
  let Zfull (k : ℕ) (ω : CoupledSample K) : ℝ :=
    Real.exp (θ * (markCount Q B ω (clockCount ω (tgrid k)) : ℝ) -
      α * ∫ s in (0 : ℝ)..(tgrid k : ℝ), rate (auxQueue Q s.toNNReal ω))
  let Z (k : ℕ) (ω : Ω₀) : ℝ := Zfull k ω.1
  have hZ_adap : StronglyAdapted ℱ Z := fun k ↦ by
    let g_N (p : CoupledSample K) : ℕ := markCount Q B p (clockCount p (tgrid k))
    have hm_N : Measurable g_N :=
      measurable_eval_natIndex (measurable_markCount Q B hB_meas) (measurable_clockCount (tgrid k))
    let g_Z (p : CoupledSample K) : ℝ :=
      Real.exp (θ * (g_N p : ℝ) - α * stateCompensator Q rate (tgrid k) p)
    have hsm_Z : StronglyMeasurable g_Z :=
      Real.continuous_exp.comp_stronglyMeasurable
        ((stronglyMeasurable_const.mul (Measurable.of_discrete.comp hm_N).stronglyMeasurable).sub
          (stronglyMeasurable_const.mul (stronglyMeasurable_stateCompensator Q rate (tgrid k))))
    have heq : Z k = g_Z ∘ histProj₀ k := by
      funext ω
      have hfin_k : ω.1.2.1 (Set.Ioc 0 (tgrid k)) < ∞ :=
        (measure_mono (Set.Ioc_subset_Ioc_right (htgrid_le k))).trans_lt ω.2
      have hclk_eq : clockCount (histProj₀ k ω) (tgrid k) = clockCount ω.1 (tgrid k) := by
        simp [histProj₀, histMap, Measure.restrict_apply measurableSet_Ioc, clockCount_apply]
      have hN_eq : g_N (histProj₀ k ω) = markCount Q B ω.1 (clockCount ω.1 (tgrid k)) := by
        dsimp only [g_N]
        rw [hclk_eq]
        exact markCount_congr_lt Q B (by simp [histProj₀, histMap]) fun j hj ↦ by
          dsimp only [histProj₀, histMap]
          exact ite_eq_left_iff.mpr fun hnot ↦ absurd hj hnot
      have hΛ_eq := stateCompensator_eq_integral Q rate ω.1 hfin_k
      dsimp only [Function.comp_apply, g_Z, Z, Zfull]
      rw [hN_eq]
      congr 2
      exact congrArg (α * ·) hΛ_eq.symm
    rw [heq]
    exact hsm_Z.comp_measurable (comap_measurable _)
  have hZfull_int : ∀ k : ℕ, Integrable (Zfull k) P := fun k ↦ by
    have hsm : AEStronglyMeasurable (Zfull k) P := by
      have hm_n : Measurable (fun ω : CoupledSample K ↦
          markCount Q B ω (clockCount ω (tgrid k))) :=
        measurable_eval_natIndex (measurable_markCount Q B hB_meas)
          (measurable_clockCount (tgrid k))
      have heq_ae : Zfull k =ᵐ[P] fun ω ↦
          Real.exp (θ * (markCount Q B ω (clockCount ω (tgrid k)) : ℝ) -
            α * stateCompensator Q rate (tgrid k) (histMap k ω)) := by
        filter_upwards [hE_ae] with ω hω
        have hfin_k : ω.2.1 (Set.Ioc 0 (tgrid k)) < ∞ :=
          (measure_mono (Set.Ioc_subset_Ioc_right (htgrid_le k))).trans_lt hω
        dsimp only [Zfull]
        rw [← stateCompensator_eq_integral Q rate ω hfin_k]
      have hsm_rhs : AEStronglyMeasurable (fun ω : CoupledSample K ↦
          Real.exp (θ * (markCount Q B ω (clockCount ω (tgrid k)) : ℝ) -
            α * stateCompensator Q rate (tgrid k) (histMap k ω))) P :=
        (Real.continuous_exp.comp_stronglyMeasurable
          ((stronglyMeasurable_const.mul (Measurable.of_discrete.comp hm_n).stronglyMeasurable).sub
            (stronglyMeasurable_const.mul
              ((stronglyMeasurable_stateCompensator Q rate (tgrid k)).comp_measurable
                (hm_histMap k))))).aestronglyMeasurable
      exact hsm_rhs.congr heq_ae.symm
    have hlaw_T : HasLaw (fun ω : CoupledSample K ↦ clockCount ω T)
        (poissonMeasure (Q.unifRate.toNNReal * T)) P := by
      simpa [clockCount_def, sub_zero] using hprm.hasLaw_nat_count_Ioc_smul_nnvolume 0 T
    have hint_exp : Integrable (fun ω : CoupledSample K ↦
        Real.exp (|α| * R * (T : ℝ)) * Real.exp (θp * (clockCount ω T : ℝ))) P := by
      have hint_p := integrable_exp_mul_id_map_cast_poissonMeasure (Q.unifRate.toNNReal * T) θp
      have hlaw_r : HasLaw (fun ω : CoupledSample K ↦ (clockCount ω T : ℝ))
          (Po(ℝ, Q.unifRate.toNNReal * T)) P :=
        (hasLaw_map (P := poissonMeasure (Q.unifRate.toNNReal * T))
          Measurable.of_discrete.aemeasurable).comp hlaw_T
      exact (hlaw_r.integrable_fun_comp hint_p).const_mul _
    refine hint_exp.mono' hsm ?_
    filter_upwards [hprm.ae_monotone_nat_count] with ω hmono
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hclk : clockCount ω (tgrid k) ≤ clockCount ω T := by
      simpa only [clockCount_apply] using hmono (htgrid_le k)
    have hN_le : markCount Q B ω (clockCount ω (tgrid k)) ≤ clockCount ω T := by
      simpa only [markCount_zero, Nat.sub_zero] using
        (markCount_sub_le Q B ω (Nat.zero_le _)).trans hclk
    have hΛ_nn : 0 ≤ ∫ s in (0 : ℝ)..(tgrid k : ℝ), rate (auxQueue Q s.toNNReal ω) := by
      simpa using compensator_mono Q rate hr0 hR ω (bot_le : 0 ≤ tgrid k)
    have hΛ_le : ∫ s in (0 : ℝ)..(tgrid k : ℝ), rate (auxQueue Q s.toNNReal ω) ≤ R * (T : ℝ) := by
      have hcomp : |(∫ s in (0 : ℝ)..(tgrid k : ℝ), rate (auxQueue Q s.toNNReal ω)) -
          ∫ s in (0 : ℝ)..((0 : ℝ≥0) : ℝ), rate (auxQueue Q s.toNNReal ω)| ≤
          R * |(tgrid k : ℝ) - ((0 : ℝ≥0) : ℝ)| :=
        (lipschitzWith_compensator Q rate hr0 hR0 hR ω).dist_le_mul (tgrid k) 0
      rw [NNReal.coe_zero, intervalIntegral.integral_same, sub_zero, sub_zero,
        abs_of_nonneg hΛ_nn, abs_of_nonneg (NNReal.coe_nonneg _)] at hcomp
      exact hcomp.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (htgrid_le k)) hR0)
    have hbd1 : θ * (markCount Q B ω (clockCount ω (tgrid k)) : ℝ) ≤ θp * (clockCount ω T : ℝ) := by
      have h1 : θ * (markCount Q B ω (clockCount ω (tgrid k)) : ℝ) ≤
          θp * (markCount Q B ω (clockCount ω (tgrid k)) : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN_le) (le_max_right _ _))
    have hbd2 : -(α * ∫ s in (0 : ℝ)..(tgrid k : ℝ), rate (auxQueue Q s.toNNReal ω)) ≤
        |α| * R * (T : ℝ) := by
      have h1 : -(α * ∫ s in (0 : ℝ)..(tgrid k : ℝ), rate (auxQueue Q s.toNNReal ω)) ≤
          |α| * ∫ s in (0 : ℝ)..(tgrid k : ℝ), rate (auxQueue Q s.toNNReal ω) := by
        rw [← neg_mul]
        exact mul_le_mul_of_nonneg_right (neg_le.mp (neg_abs_le α)) hΛ_nn
      exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hΛ_le (abs_nonneg α))
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hP_map : P₀.map (Subtype.val : Ω₀ → CoupledSample K) = P := by
    rw [map_comap_subtype_coe hE, Measure.restrict_eq_self_of_ae_mem hE_ae]
  have hZ_int : ∀ k : ℕ, Integrable (Z k) P₀ := fun k ↦ by
    change Integrable (Zfull k ∘ Subtype.val) P₀
    exact hemb.integrable_map_iff.mp (by rw [hP_map]; exact hZfull_int k)
  let hstep_real : ℝ := (T : ℝ) / 2 ^ m
  have hh0 : 0 ≤ hstep_real := by positivity
  have hhT : hstep_real ≤ (T : ℝ) :=
    div_le_self (NNReal.coe_nonneg T) (one_le_pow₀ (by norm_num))
  let cStep : ℝ := 1 + C_const * hstep_real ^ 2
  have hcStep : 1 ≤ cStep := le_add_of_nonneg_right (mul_nonneg hC_nn (sq_nonneg _))
  have hint_ae : ∀ᵐ ω ∂P, (ω.2.1).IsIntegerValued := hprm.ae_isIntegerValued
  have hstep : ∀ k < 2 ^ m, P₀[Z (k + 1) | ℱ k] ≤ᵐ[P₀] fun ω ↦ cStep * Z k ω := by
    intro k hk_lt
    refine condExp_ae_le_of_setIntegral_le (ℱ.le k) (hZ_int (k + 1)) ((hZ_int k).const_mul cStep)
      (stronglyMeasurable_const.mul (hZ_adap k)) fun A hA ↦ ?_
    obtain ⟨S, hS, rfl⟩ := hA
    let A_full : Set (CoupledSample K) := (histMap k) ⁻¹' S
    have hA_full : MeasurableSet A_full := (hm_histMap k) hS
    have hA_pre : (Subtype.val : Ω₀ → CoupledSample K) ⁻¹' A_full = histProj₀ k ⁻¹' S := rfl
    have hset_int : ∀ f : CoupledSample K → ℝ,
        ∫ ω in histProj₀ k ⁻¹' S, f ω.1 ∂P₀ = ∫ ω in A_full, f ω ∂P := fun f ↦ by
      rw [← hA_pre, ← hemb.setIntegral_map, hP_map]
    rw [hset_int (Zfull (k + 1)), integral_const_mul, hset_int (Zfull k)]
    let E_full : ℕ × (Fin K → ℕ) → Set (CoupledSample K) := fun p ↦
      {ω : CoupledSample K | clockCount ω (tgrid k) = p.1 ∧ (coupledWalk Q ω p.1).2 = p.2}
    have hE_meas : ∀ p : ℕ × (Fin K → ℕ), MeasurableSet (E_full p) := fun p ↦
      ((measurable_clockCount (tgrid k)) (measurableSet_singleton p.1)).inter
        (((measurable_snd.comp (measurable_coupledWalk Q p.1))) (measurableSet_singleton p.2))
    have hA_union : A_full = ⋃ p : ℕ × (Fin K → ℕ), A_full ∩ E_full p := by
      ext ω
      simp [E_full]
    have hA_disj :
        Pairwise (Function.onFun Disjoint fun p : ℕ × (Fin K → ℕ) ↦ A_full ∩ E_full p) := by
      intro p₁ p₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω ⟨_, h1⟩ ⟨_, h2⟩
      apply hne
      ext1
      · exact h1.1.symm.trans h2.1
      · have heq := h1.1.symm.trans h2.1
        rw [← h1.2, ← h2.2, heq]
    have hA_piece_meas : ∀ p : ℕ × (Fin K → ℕ), MeasurableSet (A_full ∩ E_full p) :=
      fun p ↦ hA_full.inter (hE_meas p)
    have hterm_piece : ∀ p : ℕ × (Fin K → ℕ),
        ∫ ω in A_full ∩ E_full p, Zfull (k + 1) ω ∂P ≤
          cStep * ∫ ω in A_full ∩ E_full p, Zfull k ω ∂P := by
      rintro ⟨n, y⟩
      let π_n : CoupledSample K → Measure ℝ≥0 × List (Fin K) × (Fin n → ℝ) :=
        fun ω ↦ ((ω.2.1).restrict (Set.Ioc 0 (tgrid k)), (ω.1, fun r : Fin n ↦ ω.2.2 r))
      have hm_π : Measurable π_n :=
        ((measurable_measure_restrict' measurableSet_Ioc).comp measurable_snd.fst).prodMk
          (measurable_fst.prodMk (measurable_pi_iff.mpr fun r ↦
            (measurable_pi_apply r.1).comp measurable_snd.snd))
      let lift_n (q : Measure ℝ≥0 × List (Fin K) × (Fin n → ℝ)) : CoupledSample K :=
        (q.2.1, q.1, fun r : ℕ ↦ if hr : r < n then q.2.2 ⟨r, hr⟩ else 0)
      have hm_lift : Measurable lift_n := by
        refine measurable_snd.fst.prodMk (measurable_fst.prodMk (measurable_pi_iff.mpr fun r ↦ ?_))
        by_cases hr : r < n
        · simp only [hr, ↓reduceDIte]
          exact (measurable_pi_apply (⟨r, hr⟩ : Fin n)).comp measurable_snd.snd
        · simp only [hr, ↓reduceDIte]
          exact measurable_const
      let B_n : Set (Measure ℝ≥0 × List (Fin K) × (Fin n → ℝ)) :=
        lift_n ⁻¹' S ∩
          ({q | clockCount (lift_n q) (tgrid k) = n} ∩
            {q | (coupledWalk Q (lift_n q) n).2 = y})
      have hB_n : MeasurableSet B_n :=
        (hm_lift hS).inter
          ((((measurable_clockCount (tgrid k)).comp hm_lift) (measurableSet_singleton n)).inter
            (((measurable_snd.comp (measurable_coupledWalk Q n)).comp hm_lift)
              (measurableSet_singleton y)))
      have hpre_AE : A_full ∩ E_full (n, y) = π_n ⁻¹' B_n := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, A_full, E_full, B_n, Set.mem_ofPred_eq]
        have heq_clk_always : clockCount (lift_n (π_n ω)) (tgrid k) = clockCount ω (tgrid k) := by
          simp [lift_n, π_n, clockCount_apply, Measure.restrict_apply measurableSet_Ioc]
        have hξ_eq : ∀ j < n, (lift_n (π_n ω)).2.2 j = ω.2.2 j := fun j hj ↦ by
          dsimp only [lift_n, π_n]
          exact dite_eq_left_iff.mpr fun hnot ↦ absurd hj hnot
        have hwalk_always :
            coupledWalk Q (lift_n (π_n ω)) n = coupledWalk Q ω n :=
          coupledWalk_congr_lt Q (ω₁ := lift_n (π_n ω)) (ω₂ := ω) rfl hξ_eq n le_rfl
        constructor
        · rintro ⟨hS_ω, hclk, hwalk⟩
          have heq_st : lift_n (π_n ω) = histMap k ω := by
            refine Prod.ext rfl (Prod.ext rfl ?_)
            funext r
            dsimp only [lift_n, π_n, histMap]
            rw [hclk]
            split_ifs <;> rfl
          refine ⟨by rwa [heq_st], heq_clk_always.trans hclk, ?_⟩
          rw [hwalk_always]
          exact hwalk
        · rintro ⟨hS_π, heq_clk, hwalk_opt⟩
          have hclk : clockCount ω (tgrid k) = n := heq_clk_always.symm.trans heq_clk
          have heq_st : lift_n (π_n ω) = histMap k ω := by
            refine Prod.ext rfl (Prod.ext rfl ?_)
            funext r
            dsimp only [lift_n, π_n, histMap]
            rw [hclk]
            split_ifs <;> rfl
          refine ⟨by rwa [← heq_st], hclk, ?_⟩
          rw [← hwalk_always]
          exact hwalk_opt
      let φ_n (q : Measure ℝ≥0 × List (Fin K) × (Fin n → ℝ)) : ℝ :=
        Real.exp (θ * (markCount Q B (lift_n q) n : ℝ) -
          α * min (max 0 (stateCompensator Q rate (tgrid k) (lift_n q))) (R * (T : ℝ)))
      have hm_φ : Measurable φ_n := by
        have hm_mc : Measurable (fun q ↦ markCount Q B (lift_n q) n) :=
          (measurable_markCount Q B hB_meas n).comp hm_lift
        have hm_sc : Measurable (fun q ↦
            min (max 0 (stateCompensator Q rate (tgrid k) (lift_n q))) (R * (T : ℝ))) :=
          ((measurable_const.max
            ((stronglyMeasurable_stateCompensator Q rate (tgrid k)).measurable.comp
              hm_lift)).min measurable_const)
        exact ((measurable_const.mul (Measurable.of_discrete.comp hm_mc)).sub
          (measurable_const.mul hm_sc)).exp
      let Δ_k (ω : CoupledSample K) : ℕ :=
        ⌊(ω.2.1 (Set.Ioc (tgrid k) (tgrid (k + 1)))).toNNReal⌋₊
      have hm_Δ : Measurable Δ_k :=
        Measurable.nat_floor
          (((Measure.measurable_coe measurableSet_Ioc).comp measurable_snd.fst).ennreal_toNNReal)
      let r_y : ℝ := rate y
      let p_y : ℝ := r_y / Q.unifRate
      let g_ny (d : ℕ) (x : ℝ) : ℝ :=
        (if d = 0 then Real.exp (-(α * r_y * hstep_real)) else 0) +
        (if d = 1 then Real.exp (|α| * R * hstep_real) *
          Real.exp (θ * (if x ∈ B y then 1 else 0)) else 0) +
        (if 2 ≤ d then Real.exp (|α| * R * hstep_real) * Real.exp (θp * (d : ℝ)) else 0)
      have hm_g : Measurable (Function.uncurry g_ny) := by
        refine measurable_uncurry_of_countable_left fun d ↦ ?_
        have hbx : Measurable (fun x : ℝ ↦ if x ∈ B y then (1 : ℝ) else 0) :=
          Measurable.ite (hB_meas y) measurable_const measurable_const
        have hexp : Measurable (fun x : ℝ ↦ Real.exp (θ * (if x ∈ B y then (1 : ℝ) else 0))) :=
          Real.continuous_exp.measurable.comp (measurable_const.mul hbx)
        dsimp only [g_ny]
        by_cases hd1 : d = 1
        · simp only [hd1, ↓reduceIte]
          exact ((measurable_const.add (measurable_const.mul hexp)).add measurable_const)
        · simp only [hd1, ↓reduceIte]
          exact measurable_const
      have hφ_bd : ∀ q, ‖B_n.indicator φ_n q‖ ≤
          Real.exp (|θ| * (n : ℝ) + |α| * (R * (T : ℝ))) := fun q ↦ by
        by_cases hq : q ∈ B_n
        · rw [Set.indicator_of_mem hq, Real.norm_of_nonneg (Real.exp_pos _).le]
          apply Real.exp_le_exp.mpr
          have hm_le : markCount Q B (lift_n q) n ≤ n := by
            simpa only [markCount_zero, Nat.sub_zero] using
              markCount_sub_le Q B (lift_n q) (Nat.zero_le n)
          have h1 : θ * (markCount Q B (lift_n q) n : ℝ) ≤ |θ| * (n : ℝ) := by
            calc
              θ * (markCount Q B (lift_n q) n : ℝ)
                  ≤ |θ| * (markCount Q B (lift_n q) n : ℝ) :=
                    mul_le_mul_of_nonneg_right (le_abs_self θ) (Nat.cast_nonneg _)
              _ ≤ |θ| * (n : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm_le) (abs_nonneg θ)
          have h2a :
              0 ≤ min (max 0 (stateCompensator Q rate (tgrid k) (lift_n q))) (R * (T : ℝ)) :=
            le_min (le_max_left _ _) (mul_nonneg hR0 (NNReal.coe_nonneg T))
          have h2b :
              min (max 0 (stateCompensator Q rate (tgrid k) (lift_n q))) (R * (T : ℝ)) ≤
                R * (T : ℝ) := min_le_right _ _
          have h2 : -(α * min (max 0 (stateCompensator Q rate (tgrid k) (lift_n q)))
                (R * (T : ℝ))) ≤ |α| * (R * (T : ℝ)) := by
            calc
              -(α * min (max 0 (stateCompensator Q rate (tgrid k) (lift_n q))) (R * (T : ℝ)))
                  ≤ |α| *
                      min (max 0 (stateCompensator Q rate (tgrid k) (lift_n q))) (R * (T : ℝ)) := by
                    rw [← neg_mul]
                    exact mul_le_mul_of_nonneg_right (neg_le.mp (neg_abs_le α)) h2a
              _ ≤ |α| * (R * (T : ℝ)) := mul_le_mul_of_nonneg_left h2b (abs_nonneg α)
          linarith
        · rw [Set.indicator_of_notMem hq, norm_zero]
          exact (Real.exp_pos _).le
      have hint_φ : Integrable (fun ω ↦ (B_n.indicator φ_n) (π_n ω)) P :=
        Integrable.of_bound
          (((hm_φ.indicator hB_n).comp hm_π).aestronglyMeasurable) _ (ae_of_all _ fun ω ↦ hφ_bd _)
      have hlaw_Δ :
          HasLaw Δ_k (poissonMeasure (Q.unifRate.toNNReal * (tgrid (k + 1) - tgrid k))) P :=
        hprm.hasLaw_nat_count_Ioc_smul_nnvolume (tgrid k) (tgrid (k + 1))
      have ht_sub : tgrid (k + 1) - tgrid k = T / 2 ^ m := by
        rw [htgrid_eq (Nat.succ_le_of_lt hk_lt), htgrid_eq hk_lt.le]
        simp only [Nat.cast_succ, add_mul, one_mul, add_div, add_tsub_cancel_left]
      have hr_law_val : (Q.unifRate.toNNReal * (T / 2 ^ m) : ℝ) = Q.unifRate * hstep_real := by
        rw [Real.coe_toNNReal _ Q.unifRate_pos.le]
      let μ_Δ := poissonMeasure (Q.unifRate.toNNReal * (T / 2 ^ m))
      have hlaw_Δ' : HasLaw Δ_k μ_Δ P := by simpa only [ht_sub] using hlaw_Δ
      let Mexp : ℝ := Real.exp (max |θ| (|α| * R * hstep_real))
      have hdom_int : Integrable (fun ω ↦
          3 * Mexp * Mexp * Real.exp (θp * (Δ_k ω : ℝ))) P := by
        have hint_p := integrable_exp_mul_id_map_cast_poissonMeasure
          (Q.unifRate.toNNReal * (T / 2 ^ m)) θp
        have hlaw_r : HasLaw (fun ω : CoupledSample K ↦ (Δ_k ω : ℝ))
            (Po(ℝ, Q.unifRate.toNNReal * (T / 2 ^ m))) P :=
          (hasLaw_map (P := μ_Δ) Measurable.of_discrete.aemeasurable).comp hlaw_Δ'
        exact (hlaw_r.integrable_fun_comp hint_p).const_mul _
      have hint_g : Integrable (fun ω ↦ g_ny (Δ_k ω) (ω.2.2 n)) P := by
        have hm_gω : AEStronglyMeasurable (fun ω ↦ g_ny (Δ_k ω) (ω.2.2 n)) P :=
          (hm_g.comp (hm_Δ.prodMk
            ((measurable_pi_apply n).comp measurable_snd.snd))).aestronglyMeasurable
        refine hdom_int.mono' hm_gω (ae_of_all _ fun ω ↦ ?_)
        have hg_nn : 0 ≤ g_ny (Δ_k ω) (ω.2.2 n) := by
          dsimp only [g_ny]
          positivity
        rw [Real.norm_of_nonneg hg_nn]
        have ht1 : (if Δ_k ω = 0 then Real.exp (-(α * r_y * hstep_real)) else 0) ≤ Mexp := by
          by_cases h0 : Δ_k ω = 0
          · simp only [h0, ↓reduceIte]
            refine Real.exp_le_exp.mpr ((neg_le.mp (neg_abs_le (α * r_y * hstep_real))).trans ?_)
            have h1 : |α * r_y * hstep_real| ≤ |α| * R * hstep_real := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hr0 y), abs_of_nonneg hh0]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hR y) (abs_nonneg α)) hh0
            exact h1.trans (le_max_right _ _)
          · simp only [h0, ↓reduceIte]
            exact (Real.exp_pos _).le
        have ht2 : (if Δ_k ω = 1 then Real.exp (|α| * R * hstep_real) *
              Real.exp (θ * (if ω.2.2 n ∈ B y then 1 else 0)) else 0) ≤
            Mexp * Mexp := by
          by_cases h1 : Δ_k ω = 1
          · simp only [h1, ↓reduceIte]
            refine mul_le_mul (Real.exp_le_exp.mpr (le_max_right _ _))
              (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Real.exp_pos _).le
            by_cases hb : ω.2.2 n ∈ B y
            · simp only [hb, ↓reduceIte, mul_one]
              exact (le_abs_self θ).trans (le_max_left _ _)
            · simp only [hb, ↓reduceIte, mul_zero]
              exact (abs_nonneg θ).trans (le_max_left _ _)
          · simp only [h1, ↓reduceIte]
            exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        have ht3 : (if 2 ≤ Δ_k ω then Real.exp (|α| * R * hstep_real) *
              Real.exp (θp * (Δ_k ω : ℝ)) else 0) ≤
            Mexp * Real.exp (θp * (Δ_k ω : ℝ)) := by
          by_cases h2 : 2 ≤ Δ_k ω
          · simp only [h2, ↓reduceIte]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_max_right _ _))
              (Real.exp_pos _).le
          · simp only [h2, ↓reduceIte]
            positivity
        have hM1 : 1 ≤ Mexp := Real.one_le_exp (le_trans (abs_nonneg θ) (le_max_left _ _))
        have hE1 : 1 ≤ Real.exp (θp * (Δ_k ω : ℝ)) :=
          Real.one_le_exp (mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _))
        have hb1 : Mexp ≤ Mexp * Mexp * Real.exp (θp * (Δ_k ω : ℝ)) := by
          nlinarith [Real.exp_pos (max |θ| (|α| * R * hstep_real))]
        have hb2 : Mexp * Mexp ≤ Mexp * Mexp * Real.exp (θp * (Δ_k ω : ℝ)) :=
          le_mul_of_one_le_right (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hE1
        have hb3 : Mexp * Real.exp (θp * (Δ_k ω : ℝ)) ≤
            Mexp * Mexp * Real.exp (θp * (Δ_k ω : ℝ)) := by
          have hle : Mexp ≤ Mexp * Mexp := le_mul_of_one_le_right (Real.exp_pos _).le hM1
          exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        dsimp only [g_ny]
        linarith
      have hφ_eq_ae : ∀ᵐ ω ∂P,
          (B_n.indicator φ_n) (π_n ω) = (A_full ∩ E_full (n, y)).indicator (Zfull k) ω := by
        filter_upwards [hE_ae] with ω hω
        rw [hpre_AE]
        by_cases hmem : π_n ω ∈ B_n
        · have hmem_pre : ω ∈ π_n ⁻¹' B_n := hmem
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem_pre]
          have hmem' : ω ∈ A_full ∩ E_full (n, y) := by rwa [hpre_AE]
          have hclk : clockCount ω (tgrid k) = n := hmem'.2.1
          have hfin_k : ω.2.1 (Set.Ioc 0 (tgrid k)) < ∞ :=
            (measure_mono (Set.Ioc_subset_Ioc_right (htgrid_le k))).trans_lt hω
          have heq_st : lift_n (π_n ω) = histMap k ω := by
            refine Prod.ext rfl (Prod.ext rfl ?_)
            funext r
            dsimp only [lift_n, π_n, histMap]
            rw [hclk]
            split_ifs <;> rfl
          have hmc_eq : markCount Q B (lift_n (π_n ω)) n = markCount Q B ω n :=
            markCount_congr_lt Q B (by simp [lift_n, π_n]) fun j hj ↦ by
              dsimp only [lift_n, π_n]
              simp [hj]
          have hsc_eq : stateCompensator Q rate (tgrid k) (lift_n (π_n ω)) =
              ∫ s in (0 : ℝ)..(tgrid k : ℝ), rate (auxQueue Q s.toNNReal ω) := by
            rw [heq_st]
            exact stateCompensator_eq_integral Q rate ω hfin_k
          have hΛ_nn : 0 ≤ ∫ s in (0 : ℝ)..(tgrid k : ℝ), rate (auxQueue Q s.toNNReal ω) := by
            simpa using compensator_mono Q rate hr0 hR ω (bot_le : 0 ≤ tgrid k)
          have hΛ_le :
              ∫ s in (0 : ℝ)..(tgrid k : ℝ), rate (auxQueue Q s.toNNReal ω) ≤ R * (T : ℝ) := by
            have hcomp : |(∫ s in (0 : ℝ)..(tgrid k : ℝ), rate (auxQueue Q s.toNNReal ω)) -
                ∫ s in (0 : ℝ)..((0 : ℝ≥0) : ℝ), rate (auxQueue Q s.toNNReal ω)| ≤
                R * |(tgrid k : ℝ) - ((0 : ℝ≥0) : ℝ)| :=
              (lipschitzWith_compensator Q rate hr0 hR0 hR ω).dist_le_mul (tgrid k) 0
            rw [NNReal.coe_zero, intervalIntegral.integral_same, sub_zero, sub_zero,
              abs_of_nonneg hΛ_nn, abs_of_nonneg (NNReal.coe_nonneg _)] at hcomp
            exact hcomp.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (htgrid_le k)) hR0)
          dsimp only [φ_n, Zfull]
          rw [hmc_eq, hclk, hsc_eq, max_eq_right hΛ_nn, min_eq_left hΛ_le]
        · have hmem_pre : ω ∉ π_n ⁻¹' B_n := hmem
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem_pre]
      have hdom_ae : ∀ᵐ ω ∂P,
          (A_full ∩ E_full (n, y)).indicator (Zfull (k + 1)) ω ≤
            (B_n.indicator φ_n) (π_n ω) * g_ny (Δ_k ω) (ω.2.2 n) := by
        filter_upwards [hE_ae, hint_ae, hprm.ae_monotone_nat_count, hφ_eq_ae] with
          ω hω hint hmono hφ_ω
        rw [hφ_ω]
        by_cases hmem : ω ∈ A_full ∩ E_full (n, y)
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
          have hclk_k : clockCount ω (tgrid k) = n := hmem.2.1
          have hwalk_k : (coupledWalk Q ω n).2 = y := hmem.2.2
          have hfin_k1 : ω.2.1 (Set.Ioc 0 (tgrid (k + 1))) < ∞ :=
            (measure_mono (Set.Ioc_subset_Ioc_right (htgrid_le (k + 1)))).trans_lt hω
          have hfin_k : ω.2.1 (Set.Ioc 0 (tgrid k)) < ∞ :=
            (measure_mono (Set.Ioc_subset_Ioc_right (htgrid_le k))).trans_lt hω
          have hfin_inc : ω.2.1 (Set.Ioc (tgrid k) (tgrid (k + 1))) < ∞ :=
            (measure_mono (Set.Ioc_subset_Ioc_left bot_le)).trans_lt hfin_k1
          have hadd_clk : clockCount ω (tgrid (k + 1)) = n + Δ_k ω := by
            have hadd_m := measure_union (μ := ω.2.1)
              (s₁ := Set.Ioc 0 (tgrid k)) (s₂ := Set.Ioc (tgrid k) (tgrid (k + 1)))
              (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            rw [Set.Ioc_union_Ioc_eq_Ioc (by positivity : (0 : ℝ≥0) ≤ tgrid k)
              (htgrid_mono (Nat.le_succ k))] at hadd_m
            obtain ⟨c₁, hc₁⟩ := hint.exists_eq_natCast measurableSet_Ioc hfin_k
            obtain ⟨c₂, hc₂⟩ := hint.exists_eq_natCast measurableSet_Ioc hfin_inc
            have hc₁' : c₁ = n := by
              rw [← hclk_k, clockCount_apply, hc₁, ENNReal.toNNReal_natCast, Nat.floor_natCast]
            have hc₂' : c₂ = Δ_k ω := by
              dsimp only [Δ_k]
              rw [hc₂, ENNReal.toNNReal_natCast, Nat.floor_natCast]
            rw [clockCount_apply, hadd_m, hc₁, hc₂, ← Nat.cast_add, ENNReal.toNNReal_natCast,
              Nat.floor_natCast, hc₁', hc₂']
          have hZ_split : Zfull (k + 1) ω = Zfull k ω *
              Real.exp (θ * ((markCount Q B ω (clockCount ω (tgrid (k + 1))) : ℝ) -
                (markCount Q B ω (clockCount ω (tgrid k)) : ℝ)) -
                α * ∫ s in (tgrid k : ℝ)..(tgrid (k + 1) : ℝ),
                  rate (auxQueue Q s.toNNReal ω)) := by
            have hint_k1 := intervalIntegrable_rate_auxQueue Q rate hr0 hR ω (tgrid (k + 1))
            have hint_k := intervalIntegrable_rate_auxQueue Q rate hr0 hR ω (tgrid k)
            have hint_sub := hint_k1.mono_set (by
              rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr (htgrid_mono (Nat.le_succ k))),
                Set.uIcc_of_le (NNReal.coe_nonneg (tgrid (k + 1)))]
              exact Set.Icc_subset_Icc_left (NNReal.coe_nonneg (tgrid k)))
            have hadd_int := intervalIntegral.integral_add_adjacent_intervals hint_k hint_sub
            dsimp only [Zfull]
            rw [← Real.exp_add]
            congr 1
            rw [← hadd_int]
            ring
          rw [hZ_split]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hint_sub_bd :
              -(α * ∫ s in (tgrid k : ℝ)..(tgrid (k + 1) : ℝ), rate (auxQueue Q s.toNNReal ω)) ≤
                |α| * R * hstep_real := by
            have hnn_int : 0 ≤
                ∫ s in (tgrid k : ℝ)..(tgrid (k + 1) : ℝ), rate (auxQueue Q s.toNNReal ω) :=
              intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr (htgrid_mono (Nat.le_succ k)))
                fun u _ ↦ hr0 _
            have hle_int :
                ∫ s in (tgrid k : ℝ)..(tgrid (k + 1) : ℝ), rate (auxQueue Q s.toNNReal ω) ≤
                  R * hstep_real := by
              have hint_k1 := intervalIntegrable_rate_auxQueue Q rate hr0 hR ω (tgrid (k + 1))
              have hint_sub := hint_k1.mono_set (by
                rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr (htgrid_mono (Nat.le_succ k))),
                  Set.uIcc_of_le (NNReal.coe_nonneg (tgrid (k + 1)))]
                exact Set.Icc_subset_Icc_left (NNReal.coe_nonneg (tgrid k)))
              refine (intervalIntegral.integral_mono_on
                (NNReal.coe_le_coe.mpr (htgrid_mono (Nat.le_succ k))) hint_sub
                (intervalIntegrable_const (c := R)) fun u _ ↦ hR _).trans_eq ?_
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm,
                ← NNReal.coe_sub (htgrid_mono (Nat.le_succ k)), ht_sub]
              simp [hstep_real]
            have h1 :
                -(α * ∫ s in (tgrid k : ℝ)..(tgrid (k + 1) : ℝ), rate (auxQueue Q s.toNNReal ω)) ≤
                  |α| * ∫ s in (tgrid k : ℝ)..(tgrid (k + 1) : ℝ),
                    rate (auxQueue Q s.toNNReal ω) := by
              rw [← neg_mul]
              exact mul_le_mul_of_nonneg_right (neg_le.mp (neg_abs_le α)) hnn_int
            exact h1.trans
              (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle_int (abs_nonneg α))
          by_cases hd0 : Δ_k ω = 0
          · have hclk_eq : clockCount ω (tgrid (k + 1)) = n := by rw [hadd_clk, hd0, add_zero]
            have hmc_sub :
                (markCount Q B ω (clockCount ω (tgrid (k + 1))) : ℝ) -
                  (markCount Q B ω (clockCount ω (tgrid k)) : ℝ) = 0 := by
              rw [hclk_eq, hclk_k, sub_self]
            have hint_eq :
                ∫ s in (tgrid k : ℝ)..(tgrid (k + 1) : ℝ), rate (auxQueue Q s.toNNReal ω) =
                  r_y * hstep_real := by
              have hcongr :
                  ∫ s in (tgrid k : ℝ)..(tgrid (k + 1) : ℝ), rate (auxQueue Q s.toNNReal ω) =
                    ∫ _s in (tgrid k : ℝ)..(tgrid (k + 1) : ℝ), r_y := by
                refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
                rw [Set.uIoc_of_le (NNReal.coe_le_coe.mpr (htgrid_mono (Nat.le_succ k)))] at hs
                have hs_nn : 0 ≤ s := le_trans (NNReal.coe_nonneg (tgrid k)) hs.1.le
                have hs1 : tgrid k ≤ s.toNNReal := by
                  rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs_nn]
                  exact hs.1.le
                have hs2 : s.toNNReal ≤ tgrid (k + 1) :=
                  Real.toNNReal_le_iff_le_coe.mpr hs.2
                have hc1 : n ≤ clockCount ω s.toNNReal := by
                  rw [← hclk_k, clockCount_apply, clockCount_apply]
                  exact hmono hs1
                have hc2 : clockCount ω s.toNNReal ≤ n := by
                  rw [← hclk_eq, clockCount_apply, clockCount_apply]
                  exact hmono hs2
                have hcs : clockCount ω s.toNNReal = n := le_antisymm hc2 hc1
                rw [auxQueue_def, hcs, hwalk_k]
              rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_comm,
                ← NNReal.coe_sub (htgrid_mono (Nat.le_succ k)), ht_sub]
              simp [hstep_real]
            rw [hmc_sub, mul_zero, zero_sub, hint_eq]
            have hterm0 : Real.exp (-(α * (r_y * hstep_real))) =
                if Δ_k ω = 0 then Real.exp (-(α * r_y * hstep_real)) else 0 := by
              simp only [hd0, ↓reduceIte, mul_assoc]
            rw [hterm0]
            dsimp only [g_ny]
            have hnn1 : 0 ≤ if Δ_k ω = 1 then Real.exp (|α| * R * hstep_real) *
                Real.exp (θ * (if ω.2.2 n ∈ B y then 1 else 0)) else 0 := by positivity
            have hnn2 : 0 ≤ if 2 ≤ Δ_k ω then Real.exp (|α| * R * hstep_real) *
                Real.exp (θp * (Δ_k ω : ℝ)) else 0 := by positivity
            linarith
          · by_cases hd1 : Δ_k ω = 1
            · have hclk_eq : clockCount ω (tgrid (k + 1)) = n + 1 := by rw [hadd_clk, hd1]
              have hmc_sub :
                  (markCount Q B ω (clockCount ω (tgrid (k + 1))) : ℝ) -
                    (markCount Q B ω (clockCount ω (tgrid k)) : ℝ) =
                    if ω.2.2 n ∈ B y then 1 else 0 := by
                rw [hclk_eq, hclk_k, markCount_def, Finset.sum_range_succ, ← markCount_def,
                  hwalk_k]
                push_cast
                ring
              have hexp_le :
                  Real.exp (θ * (if ω.2.2 n ∈ B y then 1 else 0) -
                      α * ∫ s in (tgrid k : ℝ)..(tgrid (k + 1) : ℝ),
                        rate (auxQueue Q s.toNNReal ω)) ≤
                    Real.exp (|α| * R * hstep_real) *
                      Real.exp (θ * (if ω.2.2 n ∈ B y then 1 else 0)) := by
                rw [← Real.exp_add]
                exact Real.exp_le_exp.mpr (by linarith [hint_sub_bd])
              rw [hmc_sub]
              refine hexp_le.trans ?_
              have hterm1 : Real.exp (|α| * R * hstep_real) *
                    Real.exp (θ * (if ω.2.2 n ∈ B y then 1 else 0)) =
                  if Δ_k ω = 1 then Real.exp (|α| * R * hstep_real) *
                    Real.exp (θ * (if ω.2.2 n ∈ B y then 1 else 0)) else 0 := by
                simp [hd1]
              rw [hterm1]
              dsimp only [g_ny]
              have hnn0 : 0 ≤ if Δ_k ω = 0 then Real.exp (-(α * r_y * hstep_real)) else 0 := by
                positivity
              have hnn2 : 0 ≤ if 2 ≤ Δ_k ω then Real.exp (|α| * R * hstep_real) *
                  Real.exp (θp * (Δ_k ω : ℝ)) else 0 := by positivity
              linarith
            · have hd2 : 2 ≤ Δ_k ω := by omega
              have hmc_le :
                  markCount Q B ω (clockCount ω (tgrid (k + 1))) -
                    markCount Q B ω (clockCount ω (tgrid k)) ≤ Δ_k ω := by
                have hcle : clockCount ω (tgrid k) ≤ clockCount ω (tgrid (k + 1)) := by
                  rw [hclk_k, hadd_clk]
                  exact Nat.le_add_right _ _
                have hsub := markCount_sub_le Q B ω hcle
                rw [hadd_clk, hclk_k, add_tsub_cancel_left] at hsub
                rwa [hadd_clk, hclk_k]
              have hmc_mono :
                  markCount Q B ω (clockCount ω (tgrid k)) ≤
                    markCount Q B ω (clockCount ω (tgrid (k + 1))) :=
                markCount_mono Q B ω (by rw [hclk_k, hadd_clk]; exact Nat.le_add_right _ _)
              have hmc_real :
                  (markCount Q B ω (clockCount ω (tgrid (k + 1))) : ℝ) -
                    (markCount Q B ω (clockCount ω (tgrid k)) : ℝ) ≤ (Δ_k ω : ℝ) := by
                rw [← Nat.cast_sub hmc_mono]
                exact Nat.cast_le.mpr hmc_le
              have hθ_bd :
                  θ * ((markCount Q B ω (clockCount ω (tgrid (k + 1))) : ℝ) -
                      (markCount Q B ω (clockCount ω (tgrid k)) : ℝ)) ≤
                    θp * (Δ_k ω : ℝ) := by
                have hdiff_nn : 0 ≤ (markCount Q B ω (clockCount ω (tgrid (k + 1))) : ℝ) -
                    (markCount Q B ω (clockCount ω (tgrid k)) : ℝ) := by
                  have : (markCount Q B ω (clockCount ω (tgrid k)) : ℝ) ≤
                      (markCount Q B ω (clockCount ω (tgrid (k + 1))) : ℝ) :=
                    Nat.cast_le.mpr hmc_mono
                  linarith
                calc
                  θ * ((markCount Q B ω (clockCount ω (tgrid (k + 1))) : ℝ) -
                        (markCount Q B ω (clockCount ω (tgrid k)) : ℝ))
                      ≤ θp * ((markCount Q B ω (clockCount ω (tgrid (k + 1))) : ℝ) -
                          (markCount Q B ω (clockCount ω (tgrid k)) : ℝ)) :=
                        mul_le_mul_of_nonneg_right (le_max_left _ _) hdiff_nn
                  _ ≤ θp * (Δ_k ω : ℝ) :=
                        mul_le_mul_of_nonneg_left hmc_real (le_max_right _ _)
              have hexp_le :
                  Real.exp (θ * ((markCount Q B ω (clockCount ω (tgrid (k + 1))) : ℝ) -
                        (markCount Q B ω (clockCount ω (tgrid k)) : ℝ)) -
                      α * ∫ s in (tgrid k : ℝ)..(tgrid (k + 1) : ℝ),
                        rate (auxQueue Q s.toNNReal ω)) ≤
                    Real.exp (|α| * R * hstep_real) * Real.exp (θp * (Δ_k ω : ℝ)) := by
                rw [← Real.exp_add]
                exact Real.exp_le_exp.mpr (by linarith [hint_sub_bd, hθ_bd])
              refine hexp_le.trans ?_
              have hterm2 : Real.exp (|α| * R * hstep_real) * Real.exp (θp * (Δ_k ω : ℝ)) =
                  if 2 ≤ Δ_k ω then Real.exp (|α| * R * hstep_real) *
                    Real.exp (θp * (Δ_k ω : ℝ)) else 0 := by
                simp [hd2]
              rw [hterm2]
              dsimp only [g_ny]
              have hnn0 : 0 ≤ if Δ_k ω = 0 then Real.exp (-(α * r_y * hstep_real)) else 0 := by
                positivity
              have hnn1 : 0 ≤ if Δ_k ω = 1 then Real.exp (|α| * R * hstep_real) *
                  Real.exp (θ * (if ω.2.2 n ∈ B y then 1 else 0)) else 0 := by positivity
              linarith
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_mul]
      have hind_pf : IndepFun π_n (fun ω ↦ (Δ_k ω, ω.2.2 n)) P :=
        indepFun_past_future_step Q ν₀ n
      have hind_prod :
          IndepFun (fun ω ↦ (B_n.indicator φ_n) (π_n ω))
            (fun ω ↦ g_ny (Δ_k ω) (ω.2.2 n)) P :=
        hind_pf.comp (hm_φ.indicator hB_n) hm_g
      have hint_prod : Integrable (fun ω ↦ (B_n.indicator φ_n) (π_n ω) *
          g_ny (Δ_k ω) (ω.2.2 n)) P :=
        hind_prod.integrable_mul hint_φ hint_g
      have hint_lhs : Integrable ((A_full ∩ E_full (n, y)).indicator (Zfull (k + 1))) P :=
        (hZfull_int (k + 1)).indicator (hA_piece_meas (n, y))
      have h_int_mono :
          ∫ ω in A_full ∩ E_full (n, y), Zfull (k + 1) ω ∂P ≤
            ∫ ω, (B_n.indicator φ_n) (π_n ω) * g_ny (Δ_k ω) (ω.2.2 n) ∂P := by
        rw [← integral_indicator (hA_piece_meas (n, y))]
        exact integral_mono_ae hint_lhs hint_prod hdom_ae
      have h_factor :
          ∫ ω, (B_n.indicator φ_n) (π_n ω) * g_ny (Δ_k ω) (ω.2.2 n) ∂P =
            (∫ ω, (B_n.indicator φ_n) (π_n ω) ∂P) * ∫ ω, g_ny (Δ_k ω) (ω.2.2 n) ∂P := by
        have hcomp :
            (fun ω ↦ (B_n.indicator φ_n) (π_n ω) * g_ny (Δ_k ω) (ω.2.2 n)) =
              fun ω ↦ (B_n.indicator φ_n) (π_n ω) *
                (Function.uncurry g_ny) (Δ_k ω, ω.2.2 n) := rfl
        rw [hcomp]
        exact hind_pf.integral_fun_comp_mul_comp hm_π.aemeasurable
          (hm_Δ.prodMk ((measurable_pi_apply n).comp measurable_snd.snd)).aemeasurable
          (hm_φ.indicator hB_n).aestronglyMeasurable hm_g.aestronglyMeasurable
      have h_left_eq :
          ∫ ω, (B_n.indicator φ_n) (π_n ω) ∂P =
            ∫ ω in A_full ∩ E_full (n, y), Zfull k ω ∂P := by
        rw [← integral_indicator (hA_piece_meas (n, y))]
        exact integral_congr_ae hφ_eq_ae
      have hind_Δ_xi : IndepFun Δ_k (fun ω : CoupledSample K ↦ ω.2.2 n) P := by
        have hf1 : Δ_k =
            (fun M : Measure ℝ≥0 ↦ ⌊(M (Set.Ioc (tgrid k) (tgrid (k + 1)))).toNNReal⌋₊) ∘
              (fun ω : CoupledSample K ↦ ω.2.1) := rfl
        have hf2 : (fun ω : CoupledSample K ↦ ω.2.2 n) =
            (fun p : List (Fin K) × (ℕ → ℝ) ↦ p.2 n) ∘ (fun ω ↦ (ω.1, ω.2.2)) := rfl
        rw [hf1, hf2]
        exact (indepFun_clock_init_marks Q ν₀).comp
          ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor)
          ((measurable_pi_apply n).comp measurable_snd)
      have hlaw_xi : HasLaw (fun ω : CoupledSample K ↦ ω.2.2 n)
          (volume.restrict (Set.Ioc (0 : ℝ) 1)) P := by
        refine ⟨((measurable_pi_apply n).comp measurable_snd.snd).aemeasurable, ?_⟩
        have hf : (fun ω : CoupledSample K ↦ ω.2.2 n) =
            (fun η : ℕ → ℝ ↦ η n) ∘ (fun ω : CoupledSample K ↦ ω.2.2) := rfl
        rw [hf, ← Measure.map_map (measurable_pi_apply n) measurable_snd.snd,
          map_marks_coupledMeasure Q ν₀, Measure.infinitePi_map_eval]
      have hg_eval : ∫ ω, g_ny (Δ_k ω) (ω.2.2 n) ∂P ≤ cStep := by
        let f₀ (ω : CoupledSample K) : ℝ :=
          if Δ_k ω = 0 then Real.exp (-(α * r_y * hstep_real)) else 0
        let f₁ (ω : CoupledSample K) : ℝ :=
          if Δ_k ω = 1 then Real.exp (|α| * R * hstep_real) *
            Real.exp (θ * (if ω.2.2 n ∈ B y then 1 else 0)) else 0
        let f₂ (ω : CoupledSample K) : ℝ :=
          if 2 ≤ Δ_k ω then Real.exp (|α| * R * hstep_real) *
            Real.exp (θp * (Δ_k ω : ℝ)) else 0
        have hint_f₀ : Integrable f₀ P := by
          refine Integrable.of_bound ?_ (Real.exp (-(α * r_y * hstep_real)))
            (ae_of_all _ fun ω ↦ ?_)
          · exact (Measurable.ite (hm_Δ (measurableSet_singleton 0))
              measurable_const measurable_const).aestronglyMeasurable
          · dsimp only [f₀]
            split_ifs
            · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            · rw [norm_zero]; exact (Real.exp_pos _).le
        have hint_f₁ : Integrable f₁ P := by
          have hbd1 : ∀ ω, ‖f₁ ω‖ ≤ Real.exp (|α| * R * hstep_real) * Real.exp |θ| := fun ω ↦ by
            dsimp only [f₁]
            by_cases h1 : Δ_k ω = 1
            · simp only [h1, ↓reduceIte]
              rw [Real.norm_of_nonneg (by positivity)]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
              by_cases hb : ω.2.2 n ∈ B y <;> simp [hb, le_abs_self]
            · simp only [h1, ↓reduceIte, norm_zero]
              positivity
          refine Integrable.of_bound ?_ _ (ae_of_all _ hbd1)
          have hbx : Measurable (fun ω : CoupledSample K ↦
              if ω.2.2 n ∈ B y then (1 : ℝ) else 0) :=
            Measurable.ite ((hB_meas y).preimage ((measurable_pi_apply n).comp measurable_snd.snd))
              measurable_const measurable_const
          exact (Measurable.ite (hm_Δ (measurableSet_singleton 1))
            (measurable_const.mul ((measurable_const.mul hbx).exp))
            measurable_const).aestronglyMeasurable
        have hint_f₂ : Integrable f₂ P := by
          refine hdom_int.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
          · exact (Measurable.ite (hm_Δ measurableSet_Ici)
              (measurable_const.mul
                ((measurable_const.mul (Measurable.of_discrete.comp hm_Δ)).exp))
              measurable_const).aestronglyMeasurable
          · rw [Real.norm_of_nonneg (by dsimp only [f₂]; positivity)]
            dsimp only [f₂]
            split_ifs
            · have h1 : Real.exp (|α| * R * hstep_real) ≤ Mexp :=
                Real.exp_le_exp.mpr (le_max_right _ _)
              have hM1 : 1 ≤ Mexp := Real.one_le_exp (le_trans (abs_nonneg θ) (le_max_left _ _))
              have hM2 : Mexp ≤ 3 * Mexp * Mexp := by
                have hMnn : 0 ≤ Mexp := (Real.exp_pos _).le
                nlinarith
              exact mul_le_mul_of_nonneg_right (h1.trans hM2) (Real.exp_pos _).le
            · positivity
        have hg_sum : ∫ ω, g_ny (Δ_k ω) (ω.2.2 n) ∂P =
            (∫ ω, f₀ ω ∂P) + (∫ ω, f₁ ω ∂P) + (∫ ω, f₂ ω ∂P) := by
          have heq : (fun ω ↦ g_ny (Δ_k ω) (ω.2.2 n)) = fun ω ↦ (f₀ ω + f₁ ω) + f₂ ω := rfl
          have hint12 : Integrable (fun ω ↦ f₀ ω + f₁ ω) P := hint_f₀.add hint_f₁
          have h12 : ∫ ω, f₀ ω + f₁ ω ∂P = (∫ ω, f₀ ω ∂P) + ∫ ω, f₁ ω ∂P :=
            integral_add hint_f₀ hint_f₁
          have h123 : ∫ ω, (f₀ ω + f₁ ω) + f₂ ω ∂P =
              (∫ ω, f₀ ω + f₁ ω ∂P) + ∫ ω, f₂ ω ∂P :=
            integral_add hint12 hint_f₂
          rw [heq, h123, h12]
        have hf₀_val : ∫ ω, f₀ ω ∂P =
            Real.exp (-(Q.unifRate * hstep_real)) * Real.exp (-(α * r_y * hstep_real)) := by
          have hs₀ : MeasurableSet {ω : CoupledSample K | Δ_k ω = 0} :=
            hm_Δ (measurableSet_singleton 0)
          have heq : f₀ = Set.indicator {ω | Δ_k ω = 0}
              (fun _ ↦ Real.exp (-(α * r_y * hstep_real))) := by
            ext ω
            simp [f₀, Set.indicator]
          rw [heq, integral_indicator hs₀, setIntegral_const, smul_eq_mul]
          have hprob : P.real {ω | Δ_k ω = 0} = Real.exp (-(Q.unifRate * hstep_real)) := by
            rw [Measure.real_def]
            have hmap : P {ω | Δ_k ω = 0} = μ_Δ {0} := by
              rw [← hlaw_Δ'.map_eq, Measure.map_apply hm_Δ (measurableSet_singleton 0)]
              rfl
            rw [hmap, ← Measure.real_def, poissonMeasure_real_singleton, NNReal.coe_mul,
              NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
              Real.coe_toNNReal _ Q.unifRate_pos.le]
            simp [hstep_real]
          rw [hprob]
        have hf₁_val : ∫ ω, f₁ ω ∂P =
            (Q.unifRate * hstep_real * Real.exp (-(Q.unifRate * hstep_real))) *
              Real.exp (|α| * R * hstep_real) * (1 + α * (r_y / Q.unifRate)) := by
          let u₁ (d : ℕ) : ℝ := if d = 1 then 1 else 0
          let v₁ (x : ℝ) : ℝ :=
            Real.exp (|α| * R * hstep_real) * Real.exp (θ * (if x ∈ B y then 1 else 0))
          have hu₁_m : Measurable u₁ :=
            Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
          have hv₁_m : Measurable v₁ :=
            measurable_const.mul ((measurable_const.mul
              (Measurable.ite (hB_meas y) measurable_const measurable_const)).exp)
          have heq : f₁ = fun ω ↦ u₁ (Δ_k ω) * v₁ (ω.2.2 n) := by
            ext ω
            dsimp only [f₁, u₁, v₁]
            split_ifs <;> simp
          rw [heq, hind_Δ_xi.integral_fun_comp_mul_comp hm_Δ.aemeasurable
            ((measurable_pi_apply n).comp measurable_snd.snd).aemeasurable
            hu₁_m.aestronglyMeasurable hv₁_m.aestronglyMeasurable]
          have hu₁_val : ∫ ω, u₁ (Δ_k ω) ∂P =
              Q.unifRate * hstep_real * Real.exp (-(Q.unifRate * hstep_real)) := by
            have hs₁ : MeasurableSet {ω : CoupledSample K | Δ_k ω = 1} :=
              hm_Δ (measurableSet_singleton 1)
            have heq_u : (fun ω ↦ u₁ (Δ_k ω)) = Set.indicator {ω | Δ_k ω = 1} (fun _ ↦ 1) := by
              ext ω
              simp [u₁, Set.indicator]
            rw [heq_u, integral_indicator hs₁, setIntegral_const, smul_eq_mul, mul_one]
            have hmap : P {ω | Δ_k ω = 1} = μ_Δ {1} := by
              rw [← hlaw_Δ'.map_eq, Measure.map_apply hm_Δ (measurableSet_singleton 1)]
              rfl
            rw [Measure.real_def, hmap, ← Measure.real_def, poissonMeasure_real_singleton,
              NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
              Real.coe_toNNReal _ Q.unifRate_pos.le]
            simp [hstep_real, mul_comm]
          have hv₁_val : ∫ ω, v₁ (ω.2.2 n) ∂P =
              Real.exp (|α| * R * hstep_real) * (1 + α * (r_y / Q.unifRate)) := by
            have hcomp : ∫ ω, v₁ (ω.2.2 n) ∂P =
                ∫ x : ℝ, v₁ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
              simpa only [Function.comp_def] using
                hlaw_xi.integral_comp hv₁_m.aestronglyMeasurable
            rw [hcomp]
            dsimp only [v₁]
            rw [integral_const_mul]
            congr 1
            let μ₀ := volume.restrict (Set.Ioc (0 : ℝ) 1)
            have hexp_eq : (fun x : ℝ ↦ Real.exp (θ * (if x ∈ B y then 1 else 0))) =
                fun x ↦ (B y).indicator (fun _ ↦ Real.exp θ) x +
                  (B y)ᶜ.indicator (fun _ ↦ 1) x := by
              ext x
              by_cases hx : x ∈ B y <;> simp [hx]
            have hi1 : Integrable ((B y).indicator (fun _ : ℝ ↦ Real.exp θ)) μ₀ :=
              (integrable_const _).indicator (hB_meas y)
            have hi2 : Integrable ((B y)ᶜ.indicator (fun _ : ℝ ↦ (1 : ℝ))) μ₀ :=
              (integrable_const _).indicator (hB_meas y).compl
            rw [hexp_eq, integral_add hi1 hi2,
              integral_indicator (hB_meas y), setIntegral_const, smul_eq_mul,
              integral_indicator (hB_meas y).compl, setIntegral_const, smul_eq_mul, mul_one,
              probReal_compl_eq_one_sub (hB_meas y), hB_vol y]
            have hexpθ : Real.exp θ = 1 + α := by dsimp only [α]; ring
            rw [hexpθ]
            change (r_y / Q.unifRate) * (1 + α) + (1 - r_y / Q.unifRate) =
              1 + α * (r_y / Q.unifRate)
            ring
          rw [hu₁_val, hv₁_val]
          ring
        have hf₂_val : ∫ ω, f₂ ω ∂P = Real.exp (|α| * R * hstep_real) *
            Real.exp (-(Q.unifRate * hstep_real)) *
              bennettPhi (Q.unifRate * hstep_real * Real.exp θp) := by
          have heq : f₂ = fun ω ↦ Real.exp (|α| * R * hstep_real) *
              (if 2 ≤ Δ_k ω then Real.exp (θp * (Δ_k ω : ℝ)) else 0) := by
            ext ω
            dsimp only [f₂]
            split_ifs <;> simp
          rw [heq, integral_const_mul]
          have hm_tail : Measurable (fun d : ℕ ↦ if 2 ≤ d then Real.exp (θp * (d : ℝ)) else 0) :=
            Measurable.of_discrete
          have hint_tail : ∫ ω, (if 2 ≤ Δ_k ω then Real.exp (θp * (Δ_k ω : ℝ)) else 0) ∂P =
              ∫ d : ℕ, (if 2 ≤ d then Real.exp (θp * (d : ℝ)) else 0) ∂μ_Δ := by
            simpa only [Function.comp_def] using
              hlaw_Δ'.integral_comp hm_tail.aestronglyMeasurable
          rw [hint_tail, integral_poissonMeasure_exp_tail_ge_two, NNReal.coe_mul,
            NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
            Real.coe_toNNReal _ Q.unifRate_pos.le]
          change Real.exp (|α| * R * hstep_real) *
              (Real.exp (-(Q.unifRate * hstep_real)) *
                bennettPhi (Q.unifRate * hstep_real * Real.exp θp)) = _
          ring
        rw [hg_sum, hf₀_val, hf₁_val, hf₂_val]
        exact one_step_exp_algebra_le Q.unifRate_pos (hr0 y) (hR y) (hrΛ y) hh0 hhT
      have h_right_nn : 0 ≤ ∫ ω in A_full ∩ E_full (n, y), Zfull k ω ∂P :=
        setIntegral_nonneg (hA_piece_meas (n, y)) fun ω _ ↦ (Real.exp_pos _).le
      calc
        ∫ ω in A_full ∩ E_full (n, y), Zfull (k + 1) ω ∂P
            ≤ (∫ ω in A_full ∩ E_full (n, y), Zfull k ω ∂P) *
                ∫ ω, g_ny (Δ_k ω) (ω.2.2 n) ∂P := by
              rw [← h_left_eq, ← h_factor]
              exact h_int_mono
        _ ≤ (∫ ω in A_full ∩ E_full (n, y), Zfull k ω ∂P) * cStep :=
              mul_le_mul_of_nonneg_left hg_eval h_right_nn
        _ = cStep * ∫ ω in A_full ∩ E_full (n, y), Zfull k ω ∂P := mul_comm _ _
    have hhas1 : HasSum (fun p ↦ ∫ ω in A_full ∩ E_full p, Zfull (k + 1) ω ∂P)
        (∫ ω in A_full, Zfull (k + 1) ω ∂P) := by
      have h := hasSum_integral_iUnion hA_piece_meas hA_disj
        (by rw [← hA_union]; exact (hZfull_int (k + 1)).integrableOn)
      rwa [← hA_union] at h
    have hhas2 : HasSum (fun p ↦ cStep * ∫ ω in A_full ∩ E_full p, Zfull k ω ∂P)
        (cStep * ∫ ω in A_full, Zfull k ω ∂P) := by
      have h := hasSum_integral_iUnion hA_piece_meas hA_disj
        (by rw [← hA_union]; exact (hZfull_int k).integrableOn)
      rw [← hA_union] at h
      exact h.mul_left cStep
    rw [← hhas1.tsum_eq, ← hhas2.tsum_eq]
    exact hhas1.summable.tsum_le_tsum hterm_piece hhas2.summable
  have hZ_nonneg : ∀ n ω, 0 ≤ Z n ω := fun _ _ ↦ (Real.exp_pos _).le
  have hville :=
    MeasureTheory.Supermartingale.measureReal_partialSups_ge_le_of_mul_step
      hZ_adap hZ_int hZ_nonneg hcStep (2 ^ m) hstep hc
  have hZ0_int : ∫ ω, Z 0 ω ∂P₀ = 1 := by
    have h0 : (fun ω : Ω₀ ↦ Z 0 ω) = fun _ ↦ (1 : ℝ) := by
      funext ω
      simp [Z, Zfull, tgrid]
    rw [h0, integral_const, probReal_univ, one_smul]
  have hcStep_pow : cStep ^ (2 ^ m) ≤ C_bound m := by
    have hstep1 : cStep ≤ Real.exp (C_const * hstep_real ^ 2) := by
      dsimp only [cStep]
      linarith [Real.add_one_le_exp (C_const * hstep_real ^ 2)]
    have hpow : cStep ^ (2 ^ m) ≤ (Real.exp (C_const * hstep_real ^ 2)) ^ (2 ^ m) :=
      pow_le_pow_left₀ (by positivity) hstep1 (2 ^ m)
    refine hpow.trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [hstep_real]
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    push_cast
    field_simp [h2]
  have hpar_eq :
      P.real {ω | c ≤ partialSups (fun (k : ℕ) ω' ↦
          Real.exp (θ * (markCount Q B ω' (clockCount ω' ((k : ℝ≥0) * T / 2 ^ m)) : ℝ) -
            α * ∫ s in (0 : ℝ)..(((k : ℝ≥0) * T / 2 ^ m : ℝ≥0) : ℝ),
              rate (auxQueue Q s.toNNReal ω'))) (2 ^ m) ω} =
        P₀.real {ω : Ω₀ | c ≤ partialSups Z (2 ^ m) ω} := by
    let S_full : Set (CoupledSample K) := {ω | c ≤ partialSups (fun (k : ℕ) ω' ↦
      Real.exp (θ * (markCount Q B ω' (clockCount ω' ((k : ℝ≥0) * T / 2 ^ m)) : ℝ) -
        α * ∫ s in (0 : ℝ)..(((k : ℝ≥0) * T / 2 ^ m : ℝ≥0) : ℝ),
          rate (auxQueue Q s.toNNReal ω'))) (2 ^ m) ω}
    let g_par (k : ℕ) (ω : CoupledSample K) : ℝ :=
      Real.exp (θ * (markCount Q B ω (clockCount ω (tgrid k)) : ℝ) -
        α * stateCompensator Q rate (tgrid k) (histMap k ω))
    have hm_g_par : ∀ k : ℕ, Measurable (g_par k) := fun k ↦ by
      have hm_n : Measurable (fun ω : CoupledSample K ↦
          markCount Q B ω (clockCount ω (tgrid k))) :=
        measurable_eval_natIndex (measurable_markCount Q B hB_meas)
          (measurable_clockCount (tgrid k))
      exact (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (Measurable.of_discrete.comp hm_n)).sub
          (measurable_const.mul
            ((stronglyMeasurable_stateCompensator Q rate (tgrid k)).measurable.comp
              (hm_histMap k)))))
    have hm_par : ∀ N : ℕ, Measurable (partialSups g_par N) := fun N ↦ by
      induction N with
      | zero => simpa [partialSups_zero] using hm_g_par 0
      | succ n ih =>
        have hsucc : partialSups g_par (n + 1) =
            fun ω ↦ max (partialSups g_par n ω) (g_par (n + 1) ω) := by
          ext ω
          change partialSups g_par (Order.succ n) ω =
            max (partialSups g_par n ω) (g_par (n + 1) ω)
          rw [partialSups_succ]
          rfl
        rw [hsucc]
        exact ih.max (hm_g_par (n + 1))
    let S_meas : Set (CoupledSample K) := {ω | c ≤ partialSups g_par (2 ^ m) ω}
    have hS_meas : MeasurableSet S_meas := measurableSet_le measurable_const (hm_par (2 ^ m))
    have hS_ae : (S_full : Set (CoupledSample K)) =ᵐ[P] S_meas := by
      filter_upwards [hE_ae] with ω hω
      simp only [S_full, S_meas, Set.mem_ofPred_eq, Pi.partialSups_apply, partialSups_apply]
      refine iff_of_eq (congrArg (c ≤ ·) ?_)
      refine Finset.sup'_congr Finset.nonempty_Iic rfl fun k hk ↦ ?_
      have hfin_k : ω.2.1 (Set.Ioc 0 (tgrid k)) < ∞ :=
        (measure_mono (Set.Ioc_subset_Ioc_right (htgrid_le k))).trans_lt hω
      dsimp only [g_par, histMap]
      rw [stateCompensator_eq_integral Q rate ω hfin_k, htgrid_eq (Finset.mem_Iic.mp hk)]
    have hpre_S : Subtype.val ⁻¹' S_meas = {ω : Ω₀ | c ≤ partialSups Z (2 ^ m) ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_meas, Pi.partialSups_apply,
        partialSups_apply]
      refine iff_of_eq (congrArg (c ≤ ·) ?_)
      refine Finset.sup'_congr Finset.nonempty_Iic rfl fun k _ ↦ ?_
      have hfin_k : ω.1.2.1 (Set.Ioc 0 (tgrid k)) < ∞ :=
        (measure_mono (Set.Ioc_subset_Ioc_right (htgrid_le k))).trans_lt ω.2
      dsimp only [Z, Zfull, g_par, histMap]
      rw [stateCompensator_eq_integral Q rate ω.1 hfin_k]
    rw [measureReal_congr hS_ae, Measure.real_def, Measure.real_def, ← hP_map,
      Measure.map_apply hemb.measurable hS_meas, hpre_S]
  rw [hZ0_int, mul_one] at hville
  rw [hpar_eq]
  exact hville.trans (div_le_div_of_nonneg_right hcStep_pow hc.le)

/-- **Unified maximal Bennett concentration bound** for a state-dependent coupled mark count
`markCount Q B ω (clockCount ω t)` with compensator `∫_0^t rate (auxQueue Q s.toNNReal ω)`
bounded by `τ` on `[0, T]`. -/
theorem maximal_bennett_of_markCount {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀]
    (B : (Fin K → ℕ) → Set ℝ) (hB_meas : ∀ y, MeasurableSet (B y))
    (rate : (Fin K → ℕ) → ℝ) (hr0 : ∀ y, 0 ≤ rate y) (hrΛ : ∀ y, rate y ≤ Q.unifRate)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ y, rate y ≤ R)
    (hB_vol : ∀ y, (volume.restrict (Set.Ioc (0 : ℝ) 1)).real (B y) = rate y / Q.unifRate)
    {T : ℝ≥0} {τ : ℝ} (hτ : 0 < τ) (hRτ : R * (T : ℝ) ≤ τ)
    {x : ℝ} (hx : 0 ≤ x) :
    (coupledMeasure Q ν₀).real {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
      x < |(markCount Q B ω (clockCount ω t) : ℝ) -
        ∫ s in (0 : ℝ)..(t : ℝ), rate (auxQueue Q s.toNNReal ω)|} ≤
      2 * Real.exp (-τ * bennettRate (x / τ)) := by
  let P := coupledMeasure Q ν₀
  have hprm := isPoissonRandomMeasure_coupledMeasure Q ν₀
  let _ := isLocallyFiniteMeasure_unifRate_nnvolume Q
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [zero_div, bennettRate_zero, mul_zero, Real.exp_zero, mul_one]
    exact (measureReal_le_one).trans (by norm_num)
  let N : ℝ≥0 → CoupledSample K → ℝ := fun t ω ↦ (markCount Q B ω (clockCount ω t) : ℝ)
  let Λ : ℝ≥0 → CoupledSample K → ℝ :=
    fun t ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), rate (auxQueue Q s.toNNReal ω)
  have hN0 : ∀ᵐ ω ∂P, N 0 ω = 0 := ae_of_all P fun ω ↦ by simp [N]
  have hN_mono : ∀ᵐ ω ∂P, Monotone (N · ω) := by
    filter_upwards [hprm.ae_monotone_nat_count] with ω hmono s t hst
    dsimp only [N]
    exact Nat.cast_le.mpr (markCount_mono Q B ω (by
      simpa only [clockCount_apply] using hmono hst))
  have hΛ_path : ∀ᵐ ω ∂P,
      Monotone (Λ · ω) ∧ LipschitzWith ⟨R, hR0⟩ (Λ · ω) ∧ Λ T ω ≤ τ := by
    refine ae_of_all P fun ω ↦ ⟨compensator_mono Q rate hr0 hR ω,
      lipschitzWith_compensator Q rate hr0 hR0 hR ω, ?_⟩
    have hnn : 0 ≤ Λ T ω := by simpa [Λ] using compensator_mono Q rate hr0 hR ω (bot_le : 0 ≤ T)
    have hcomp : |Λ T ω - Λ 0 ω| ≤ R * |(T : ℝ) - ((0 : ℝ≥0) : ℝ)| :=
      (lipschitzWith_compensator Q rate hr0 hR0 hR ω).dist_le_mul T 0
    have hΛ0 : Λ 0 ω = 0 := by simp [Λ]
    rw [hΛ0, sub_zero, NNReal.coe_zero, sub_zero, abs_of_nonneg hnn,
      abs_of_nonneg (NNReal.coe_nonneg T)] at hcomp
    exact hcomp.trans hRτ
  have h_upper := dyadic_partialSups_exp_le Q ν₀ B hB_meas rate hr0 hrΛ hR0 hR hB_vol T
    (Real.log (1 + x / τ))
  have h_lower : x < τ → ∃ C_neg : ℕ → ℝ, Tendsto C_neg atTop (𝓝 1) ∧
      ∀ m : ℕ, ∀ c : ℝ, 0 < c →
        P.real {ω | c ≤ partialSups (fun (k : ℕ) ω' ↦
          doleansCountingExp (-Real.log (1 - x / τ)) N Λ ((k : ℝ≥0) * T / 2 ^ m) ω')
          (2 ^ m) ω} ≤ C_neg m / c := by
    intro _hxτ
    obtain ⟨C_neg, hlim, hbd⟩ := dyadic_partialSups_exp_le Q ν₀ B hB_meas rate hr0 hrΛ hR0 hR
      hB_vol T (Real.log (1 - x / τ))
    refine ⟨C_neg, hlim, fun m c hc ↦ ?_⟩
    have heq : (fun (k : ℕ) ω' ↦ doleansCountingExp (-Real.log (1 - x / τ)) N Λ
        ((k : ℝ≥0) * T / 2 ^ m) ω') =
        fun (k : ℕ) ω' ↦
          Real.exp (Real.log (1 - x / τ) * (markCount Q B ω'
              (clockCount ω' ((k : ℝ≥0) * T / 2 ^ m)) : ℝ) -
            (Real.exp (Real.log (1 - x / τ)) - 1) *
              ∫ s in (0 : ℝ)..(((k : ℝ≥0) * T / 2 ^ m : ℝ≥0) : ℝ),
                rate (auxQueue Q s.toNNReal ω')) := by
      ext k ω'
      rw [doleansCountingExp_apply, neg_neg]
      dsimp only [N, Λ]
      congr 1
      ring
    rw [heq]
    exact hbd m c hc
  exact measureReal_exists_abs_sub_gt_le_of_dyadic_supermartingale hR0 hτ hx_pos hN0 hN_mono
    hΛ_path h_upper h_lower

/-- **Maximal Bennett inequality for the coupled class-`i` arrival process**:
`P(sup_{0 ≤ t ≤ T} |A_i(t) - λ_i t| > x) ≤ 2 * exp (-(λ_i * T) * bennettRate (x / (λ_i * T)))`. -/
theorem coupledArrCount_maximal_bennett {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀] (i : Fin K)
    {T : ℝ≥0} (hT : 0 < T) {x : ℝ} (hx : 0 ≤ x) :
    (coupledMeasure Q ν₀).real {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
      x < |(coupledArrCount Q i t ω : ℝ) - Q.arrivalRate i * (t : ℝ)|} ≤
      2 * Real.exp (-(Q.arrivalRate i * (T : ℝ)) *
        bennettRate (x / (Q.arrivalRate i * (T : ℝ)))) := by
  let B : (Fin K → ℕ) → Set ℝ := fun _ ↦ Set.Ioc (arrLo Q i) (arrHi Q i)
  let rate : (Fin K → ℕ) → ℝ := fun _ ↦ Q.arrivalRate i
  have hB_meas : ∀ y, MeasurableSet (B y) := fun _ ↦ measurableSet_Ioc
  have hr0 : ∀ y, 0 ≤ rate y := fun _ ↦ Q.arrivalRate_nonneg i
  have hrΛ : ∀ y, rate y ≤ Q.unifRate := fun _ ↦ by
    have h1 : Q.arrivalRate i ≤ Q.lam := by
      rw [← Q.sum_arrivalRate]
      exact Finset.single_le_sum (fun j _ ↦ Q.arrivalRate_nonneg j) (Finset.mem_univ i)
    exact h1.trans Q.lam_lt_unifRate.le
  have hB_vol : ∀ y, (volume.restrict (Set.Ioc (0 : ℝ) 1)).real (B y) =
      rate y / Q.unifRate := fun _ ↦ by
    dsimp only [B, rate]
    rw [Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr (Ioc_arr_subset_Ioc_unit Q i), Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (arrLo_lt_arrHi Q i).le), arrHi_def]
    ring
  have hτ : 0 < Q.arrivalRate i * (T : ℝ) :=
    mul_pos (Q.arrivalRate_pos i) (NNReal.coe_pos.mpr hT)
  have hbd := maximal_bennett_of_markCount Q ν₀ B hB_meas rate hr0 hrΛ (Q.arrivalRate_nonneg i)
    (fun _ ↦ le_rfl) hB_vol hτ le_rfl hx
  have heq : {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
      x < |(coupledArrCount Q i t ω : ℝ) - Q.arrivalRate i * (t : ℝ)|} =
      {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
        x < |(markCount Q B ω (clockCount ω t) : ℝ) -
          ∫ s in (0 : ℝ)..(t : ℝ), rate (auxQueue Q s.toNNReal ω)|} := by
    ext ω
    refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
    have hmc : markCount Q B ω (clockCount ω t) = coupledArrCount Q i t ω := by
      rw [coupledArrCount_def, arrCount_def, markCount_def]
      dsimp only [B]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [arrStep_def]
      by_cases hmem : ω.2.2 j ∈ Set.Ioc (arrLo Q i) (arrHi Q i) <;> simp only [hmem, ↓reduceIte]
    have hint : (∫ s in (0 : ℝ)..(t : ℝ), rate (auxQueue Q s.toNNReal ω)) =
        Q.arrivalRate i * (t : ℝ) := by
      dsimp only [rate]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    rw [hmc, hint]
  rwa [heq]

/-- **Maximal Bennett inequality for the coupled class-`i` auxiliary departure process**:
`P(sup_{0 ≤ t ≤ T} |D_i(t) - Λ_i(t)| > x) ≤`
`2 * exp (-(depCapRate Q i * T) * bennettRate (x / (depCapRate Q i * T)))`. -/
theorem coupledDepCount_maximal_bennett {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀] (i : Fin K)
    {T : ℝ≥0} (hT : 0 < T) {x : ℝ} (hx : 0 ≤ x) :
    (coupledMeasure Q ν₀).real {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
      x < |(coupledDepCount Q i t ω : ℝ) - auxDepCompensator Q i t ω|} ≤
      2 * Real.exp (-(depCapRate Q i * (T : ℝ)) *
        bennettRate (x / (depCapRate Q i * (T : ℝ)))) := by
  let B : (Fin K → ℕ) → Set ℝ := fun y ↦
    Set.Ioc (depLo Q i) (depLo Q i + auxDepRate Q i (y i) / Q.unifRate)
  let rate : (Fin K → ℕ) → ℝ := fun y ↦ auxDepRate Q i (y i)
  have hB_meas : ∀ y, MeasurableSet (B y) := fun _ ↦ measurableSet_Ioc
  have hr0 : ∀ y, 0 ≤ rate y := fun y ↦ auxDepRate_nonneg Q i (y i)
  have hrR : ∀ y, rate y ≤ depCapRate Q i := fun y ↦ auxDepRate_le_depCapRate Q i (y i)
  have hdep_le_unif : depCapRate Q i ≤ Q.unifRate := by
    have hsum : depCapRate Q i ≤ ∑ j : Fin K, depCapRate Q j :=
      Finset.single_le_sum (fun j _ ↦ depCapRate_nonneg Q j) (Finset.mem_univ i)
    rw [Q.unifRate_def, depCapRate_def]
    simp_rw [depCapRate_def] at hsum
    linarith [Q.lam_pos]
  have hrΛ : ∀ y, rate y ≤ Q.unifRate := fun y ↦ (hrR y).trans hdep_le_unif
  have hB_vol : ∀ y, (volume.restrict (Set.Ioc (0 : ℝ) 1)).real (B y) =
      rate y / Q.unifRate := fun y ↦ by
    dsimp only [B, rate]
    have hsub : Set.Ioc (depLo Q i) (depLo Q i + auxDepRate Q i (y i) / Q.unifRate) ⊆
        Set.Ioc 0 1 :=
      (Set.Ioc_subset_Ioc_right (depLo_add_auxDepRate_le_depHi Q i (y i))).trans
        (Ioc_dep_subset_Ioc_unit Q i)
    have hdiff_nn : 0 ≤ auxDepRate Q i (y i) / Q.unifRate :=
      div_nonneg (auxDepRate_nonneg Q i (y i)) Q.unifRate_pos.le
    rw [Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub, Real.volume_Ioc, add_sub_cancel_left,
      ENNReal.toReal_ofReal hdiff_nn]
  have hdep_pos : 0 < depCapRate Q i := depCapRate_pos Q i
  have hτ : 0 < depCapRate Q i * (T : ℝ) := mul_pos hdep_pos (NNReal.coe_pos.mpr hT)
  have hbd := maximal_bennett_of_markCount Q ν₀ B hB_meas rate hr0 hrΛ
    (depCapRate_nonneg Q i) hrR hB_vol hτ le_rfl hx
  have heq : {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
      x < |(coupledDepCount Q i t ω : ℝ) - auxDepCompensator Q i t ω|} =
      {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
        x < |(markCount Q B ω (clockCount ω t) : ℝ) -
          ∫ s in (0 : ℝ)..(t : ℝ), rate (auxQueue Q s.toNNReal ω)|} := by
    ext ω
    refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
    have hmc : markCount Q B ω (clockCount ω t) = coupledDepCount Q i t ω := by
      rw [coupledDepCount_def, auxDepCount_def, markCount_def]
      dsimp only [B]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [auxDepStep_def]
      by_cases hmem :
          ω.2.2 j ∈ Set.Ioc (depLo Q i)
            (depLo Q i + auxDepRate Q i ((coupledWalk Q ω j).2 i) / Q.unifRate)
      · simp only [hmem, ↓reduceIte]
      · simp only [hmem, ↓reduceIte]
    have hint : (∫ s in (0 : ℝ)..(t : ℝ), rate (auxQueue Q s.toNNReal ω)) =
        auxDepCompensator Q i t ω := by
      rw [auxDepCompensator_def]
    rw [hmc, hint]
  rwa [heq]

end Papers.arxiv_2011_10521
