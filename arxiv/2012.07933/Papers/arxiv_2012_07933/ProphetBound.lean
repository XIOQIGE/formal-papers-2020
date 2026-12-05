module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Jiawei Zhang, "Online
   Resource Allocation with Stochastic Resource Consumption", arXiv:2012.07933v2,
   https://arxiv.org/abs/2012.07933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2012_07933.Problem
public import Papers.arxiv_2012_07933.Thresholds

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact

/-!
# Prophet Linear-Programming Upper Bounds and Sub-LP Decomposition

This module formalizes the prophet linear-programming upper bound, the sub-LP decomposition,
and the closed-form threshold characterization of sub-LP optima from Section 3 and Appendices A–B
of Jiang and Zhang (`arXiv:2012.07933v2`).

## Main declarations

* `expectedOfflineVal_le_lpUBVal`: expected offline reward is bounded above by `lpUBVal`.
* `subLPOrder`, `sortedReward`, `subLPCapTarget`, `subLPThreshold`: descending reward order
  and cumulative-capacity thresholds for each sub-LP.
* `subLPOptSol`, `isSubLPFeasible_subLPOptSol`, `subLPObj_subLPOptSol_eq`,
  `subLPVal_eq_closedForm`, `continuousOn_subLPVal`: threshold optimal solution, closed-form
  value, and continuity for each sub-LP.
* `IsCapSplit`, `lpUBVal_eq_sSup_sum_subLPVal`, `exists_isCapSplit_optimal`: exact decomposition
  of `lpUBVal` into a finite-dimensional maximization over capacity splits.

## Source correspondence

* Section 3, Lemma 1: `expectedOfflineVal_le_lpUBVal`.
* Section 3, equation (11) and Appendix B, Lemma 3 (equations (12), (13)): `subLPOrder`,
  `sortedReward`, `subLPThreshold`, `subLPOptSol`, `isSubLPFeasible_subLPOptSol`,
  `subLPObj_subLPOptSol_eq`, `subLPVal_eq_closedForm`.
* Section 3 and Appendix A, Lemma 2 (equation (10)): `IsCapSplit`,
  `lpUBVal_eq_sSup_sum_subLPVal`, `exists_isCapSplit_optimal`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2012_07933

/-! ### Prophet LP upper bound for expected offline reward -/

private def insertReq {m T' : ℕ} (t : Fin (T' + 1)) (req : Request m)
    (I_rest : SamplePath m T') : SamplePath m (T' + 1) :=
  t.insertNth (α := fun _ ↦ Request m) req I_rest

private theorem insertReq_self {m T' : ℕ} (t : Fin (T' + 1)) (req : Request m)
    (I_rest : SamplePath m T') : insertReq t req I_rest t = req :=
  Fin.insertNth_apply_same (α := fun _ ↦ Request m) t req I_rest

private theorem insertReq_succAbove {m T' : ℕ} (t : Fin (T' + 1)) (req : Request m)
    (I_rest : SamplePath m T') (s : Fin T') : insertReq t req I_rest (t.succAbove s) = I_rest s :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ Request m) t req I_rest s

/-- Expected offline optimal reward vanishes when either the resource count or the time horizon is
zero. -/
theorem expectedOfflineVal_eq_zero_of_isEmpty {m n T : ℕ} (M : FiniteRewardModel m n)
    {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j) (h0 : m = 0 ∨ T = 0) :
    expectedOfflineVal M.arrivalMeasure c T = 0 := by
  rw [expectedOfflineVal_def]
  have heq : (fun I : SamplePath m T ↦ offlineOptVal c I) = fun _ ↦ 0 := by
    ext I
    have hI : ∀ t j, (I t).1 j ≤ (0 : ℝ) := fun t j ↦ by
      rcases h0 with rfl | rfl
      · exact j.elim0
      · exact t.elim0
    exact le_antisymm (by simpa using offlineOptVal_le_mul_of_le c (I := I) le_rfl hI)
      (offlineOptVal_nonneg_of_cap_nonneg hc I)
  rw [heq, integral_zero]

private noncomputable def offSlice {m n : ℕ} (M : FiniteRewardModel m n) (c : Fin m → ℝ)
    (T' : ℕ) (t : Fin (T' + 1)) (i : Fin n) (j : Fin m) (u : ℝ) : ℝ :=
  ∫ I_rest, offlineOptSol c (insertReq t (M.r i, fun k ↦ M.b i k * u) I_rest) t j
    ∂(arrivalMeasure M.arrivalMeasure T')

private noncomputable def offAvg {m n : ℕ} (M : FiniteRewardModel m n) (c : Fin m → ℝ)
    (T' : ℕ) (i : Fin n) (j : Fin m) (u : ℝ) : ℝ :=
  (1 / ((T' + 1 : ℕ) : ℝ)) * ∑ t : Fin (T' + 1), offSlice M c T' t i j u

private theorem measurable_offSlice {m n : ℕ} (M : FiniteRewardModel m n) (c : Fin m → ℝ)
    (T' : ℕ) (t : Fin (T' + 1)) (i : Fin n) (j : Fin m) :
    Measurable (offSlice M c T' t i j) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T' + 1) ↦ Request m) t
  have hreq : Measurable (fun u : ℝ ↦ ((M.r i, fun k ↦ M.b i k * u) : Request m)) :=
    measurable_const.prodMk (measurable_pi_iff.mpr fun k ↦ measurable_const.mul measurable_id)
  have hins : Measurable (fun p : ℝ × SamplePath m T' ↦
      insertReq t (M.r i, fun k ↦ M.b i k * p.1) p.2) :=
    e.symm.measurable.comp ((hreq.comp measurable_fst).prodMk measurable_snd)
  exact (((measurable_pi_apply j).comp ((measurable_pi_apply t).comp
    (measurable_offlineOptSol c))).comp hins).stronglyMeasurable.integral_prod_right'.measurable

private theorem measurable_offAvg {m n : ℕ} (M : FiniteRewardModel m n) (c : Fin m → ℝ)
    (T' : ℕ) (i : Fin n) (j : Fin m) : Measurable (offAvg M c T' i j) :=
  measurable_const.mul (Finset.measurable_sum _ fun t _ ↦ measurable_offSlice M c T' t i j)

private theorem integrable_offlineOptSol_insertReq {m T' : ℕ} (c : Fin m → ℝ)
    (ν : Measure (Request m)) [IsProbabilityMeasure ν] (t : Fin (T' + 1))
    (req : Request m) (j : Fin m) :
    Integrable (fun I_rest : SamplePath m T' ↦
      offlineOptSol c (insertReq t req I_rest) t j) (arrivalMeasure ν T') := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T' + 1) ↦ Request m) t
  have hmeas : Measurable (fun I_rest : SamplePath m T' ↦
      offlineOptSol c (insertReq t req I_rest) t j) :=
    ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp
      (measurable_offlineOptSol c))).comp (e.symm.measurable.comp
        (measurable_const.prodMk measurable_id))
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun I_rest ↦ ?_)
  rw [Real.norm_eq_abs, offlineOptSol_def, abs_of_nonneg (binaryAssignMatrix_nonneg _ _ _)]
  exact binaryAssignMatrix_le_one _ _ _

private theorem offSlice_bounds {m n : ℕ} (M : FiniteRewardModel m n) (c : Fin m → ℝ)
    (T' : ℕ) (t : Fin (T' + 1)) (i : Fin n) (j : Fin m) (u : ℝ) :
    0 ≤ offSlice M c T' t i j u ∧ offSlice M c T' t i j u ≤ 1 :=
  ⟨integral_nonneg fun _ ↦ by rw [offlineOptSol_def]; exact binaryAssignMatrix_nonneg _ _ _,
    (integral_mono (integrable_offlineOptSol_insertReq c M.arrivalMeasure t
      (M.r i, fun k ↦ M.b i k * u) j) (integrable_const _) fun _ ↦ by
        rw [offlineOptSol_def]; exact binaryAssignMatrix_le_one _ _ _).trans_eq (by simp)⟩

private theorem offSlice_sum_le_one {m n : ℕ} (M : FiniteRewardModel m n) (c : Fin m → ℝ)
    (T' : ℕ) (t : Fin (T' + 1)) (i : Fin n) (u : ℝ) :
    ∑ j : Fin m, offSlice M c T' t i j u ≤ 1 := by
  let req : Request m := (M.r i, fun k ↦ M.b i k * u)
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun I_rest : SamplePath m T' ↦
        offlineOptSol c (insertReq t req I_rest) t j) (arrivalMeasure M.arrivalMeasure T') :=
    fun j _ ↦ integrable_offlineOptSol_insertReq c M.arrivalMeasure t req j
  simp_rw [offSlice]; rw [← integral_finsetSum _ hint]
  exact (integral_mono (integrable_finsetSum _ hint) (integrable_const _) fun _ ↦ by
    rw [offlineOptSol_def]; exact binaryAssignMatrix_sum_le_one _ _).trans_eq (by simp)

private theorem ae_arrivalMeasure_all_size_nonneg {m n T : ℕ} (M : FiniteRewardModel m n) :
    ∀ᵐ I ∂(arrivalMeasure M.arrivalMeasure T), ∀ s j, 0 ≤ (I s).2 j := by
  rw [arrivalMeasure_def, Filter.eventually_all]
  exact fun s ↦ (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin T ↦ M.arrivalMeasure)).eventually
    M.ae_arrivalMeasure_size_nonneg

private theorem mul_offSlice_le_of_pos {m n : ℕ} (M : FiniteRewardModel m n) {c : Fin m → ℝ}
    (hc : ∀ j, 0 ≤ c j) (T' : ℕ) (t : Fin (T' + 1)) (i : Fin n) (j : Fin m)
    {u : ℝ} (hu : 0 < u) :
    0 ≤ u * offSlice M c T' t i j u ∧ u * offSlice M c T' t i j u ≤ c j / M.b i j := by
  refine ⟨mul_nonneg hu.le (offSlice_bounds M c T' t i j u).1, ?_⟩
  let req : Request m := (M.r i, fun k ↦ M.b i k * u)
  have hae : ∀ᵐ I_rest ∂(arrivalMeasure M.arrivalMeasure T'),
      M.b i j * u * offlineOptSol c (insertReq t req I_rest) t j ≤ c j := by
    filter_upwards [ae_arrivalMeasure_all_size_nonneg (T := T') M] with I_rest hI
    let I := insertReq t req I_rest
    have hfeas := (isOfflineFeasible_iff c I (offlineOptSol c I)).mp
      (isOfflineFeasible_offlineOptSol hc I)
    have hterm_nn : ∀ s : Fin (T' + 1), 0 ≤ (I s).2 j * offlineOptSol c I s j := fun s ↦ by
      refine mul_nonneg ?_ (by rw [offlineOptSol_def]; exact binaryAssignMatrix_nonneg _ _ _)
      by_cases hst : s = t
      · rw [hst]; dsimp only [I]; rw [insertReq_self]; exact mul_nonneg (M.b_pos i j).le hu.le
      · obtain ⟨s', hs'⟩ := Fin.exists_succAbove_eq hst
        rw [← hs']; dsimp only [I]; rw [insertReq_succAbove]; exact hI s' j
    have hsingle := Finset.single_le_sum (fun s _ ↦ hterm_nn s) (Finset.mem_univ t)
    have hle : M.b i j * u * offlineOptSol c I t j ≤ (I t).2 j * offlineOptSol c I t j := by
      dsimp only [I]; rw [insertReq_self]
    exact hle.trans (hsingle.trans (hfeas.2.2 j))
  have hmul_le : M.b i j * (u * offSlice M c T' t i j u) ≤ c j := by
    simp_rw [offSlice, ← integral_const_mul, ← mul_assoc]
    have hint := (integrable_offlineOptSol_insertReq c M.arrivalMeasure t req j).const_mul
      (M.b i j * u)
    exact (integral_mono_ae hint (integrable_const _) hae).trans_eq (by simp)
  exact (le_div_iff₀ (M.b_pos i j)).mpr (by linarith)

private theorem integrable_mul_offSlice {m n : ℕ} (M : FiniteRewardModel m n) {c : Fin m → ℝ}
    (hc : ∀ j, 0 ≤ c j) (T' : ℕ) (t : Fin (T' + 1)) (i : Fin n) (j : Fin m) :
    Integrable (fun u ↦ u * offSlice M c T' t i j u) (M.sizeLaw i) := by
  refine Integrable.of_bound
    (measurable_id.mul (measurable_offSlice M c T' t i j)).aestronglyMeasurable
    (c j / M.b i j) ?_
  filter_upwards [M.ae_size_pos i] with u hu
  obtain ⟨h0, hle⟩ := mul_offSlice_le_of_pos M hc T' t i j hu
  rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hle

private theorem integrable_mul_offAvg {m n : ℕ} (M : FiniteRewardModel m n) {c : Fin m → ℝ}
    (hc : ∀ j, 0 ≤ c j) (T' : ℕ) (i : Fin n) (j : Fin m) :
    Integrable (fun u ↦ u * offAvg M c T' i j u) (M.sizeLaw i) := by
  have heq : (fun u ↦ u * offAvg M c T' i j u) =
      fun u ↦ (1 / ((T' + 1 : ℕ) : ℝ)) * ∑ t : Fin (T' + 1), u * offSlice M c T' t i j u := by
    ext u; simp only [offAvg, Finset.mul_sum]; ring_nf
  rw [heq]
  exact (integrable_finsetSum _ fun t _ ↦ integrable_mul_offSlice M hc T' t i j).const_mul _

private theorem integral_piFinSuccAbove_arrivalMeasure {m n T' : ℕ} (M : FiniteRewardModel m n)
    (t : Fin (T' + 1)) {F : SamplePath m (T' + 1) → ℝ}
    (hF : Integrable F (arrivalMeasure M.arrivalMeasure (T' + 1))) :
    ∫ I, F I ∂(arrivalMeasure M.arrivalMeasure (T' + 1)) =
      ∑ i : Fin n, M.p i * ∫ u, ∫ I_rest,
        F (insertReq t (M.r i, fun k ↦ M.b i k * u) I_rest)
          ∂(arrivalMeasure M.arrivalMeasure T') ∂(M.sizeLaw i) := by
  let ν := M.arrivalMeasure
  let μRest := Measure.pi (fun _ : Fin T' ↦ ν)
  let μAll := Measure.pi (fun _ : Fin (T' + 1) ↦ ν)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T' + 1) ↦ Request m) t
  have hmp : MeasurePreserving e.symm (ν.prod μRest) μAll :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (T' + 1) ↦ ν) t).symm
  have hF' : Integrable F μAll := by dsimp only [μAll]; rwa [← arrivalMeasure_def]
  have hG : Integrable (F ∘ e.symm) (ν.prod μRest) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hF'
  have h1 : ∫ I, F I ∂(arrivalMeasure ν (T' + 1)) =
      ∫ req, (∫ I_rest, F (insertReq t req I_rest) ∂(arrivalMeasure ν T')) ∂ν := by
    rw [arrivalMeasure_def, arrivalMeasure_def]
    exact (hmp.integral_comp' F).symm.trans (integral_prod (F ∘ e.symm) hG)
  have hreq : Integrable (fun req : Request m ↦
      ∫ I_rest, F (insertReq t req I_rest) ∂(arrivalMeasure ν T')) ν := by
    rw [arrivalMeasure_def]; exact hG.integral_prod_left
  rw [h1, M.integral_arrivalMeasure_of_integrable hreq]

private theorem integrable_slice_size {m n T' : ℕ} (M : FiniteRewardModel m n) {c : Fin m → ℝ}
    (hc : ∀ j, 0 ≤ c j) (t : Fin (T' + 1)) (j : Fin m) :
    Integrable (fun I : SamplePath m (T' + 1) ↦ (I t).2 j * offlineOptSol c I t j)
      (arrivalMeasure M.arrivalMeasure (T' + 1)) := by
  have hmeas : Measurable (fun I : SamplePath m (T' + 1) ↦ (I t).2 j * offlineOptSol c I t j) :=
    ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply t))).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp (measurable_offlineOptSol c)))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (c j) ?_
  filter_upwards [ae_arrivalMeasure_all_size_nonneg (T := T' + 1) M] with I hI
  have hfeas := (isOfflineFeasible_iff c I (offlineOptSol c I)).mp
    (isOfflineFeasible_offlineOptSol hc I)
  have h0 : 0 ≤ (I t).2 j * offlineOptSol c I t j :=
    mul_nonneg (hI t j) (by rw [offlineOptSol_def]; exact binaryAssignMatrix_nonneg _ _ _)
  have hterm : ∀ s : Fin (T' + 1), 0 ≤ (I s).2 j * offlineOptSol c I s j := fun s ↦
    mul_nonneg (hI s j) (by rw [offlineOptSol_def]; exact binaryAssignMatrix_nonneg _ _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact (Finset.single_le_sum (fun s _ ↦ hterm s) (Finset.mem_univ t)).trans (hfeas.2.2 j)

private theorem integrable_slice_reward {m n T' : ℕ} (M : FiniteRewardModel m n) (c : Fin m → ℝ)
    (t : Fin (T' + 1)) :
    Integrable (fun I : SamplePath m (T' + 1) ↦ ∑ j : Fin m, (I t).1 j * offlineOptSol c I t j)
      (arrivalMeasure M.arrivalMeasure (T' + 1)) := by
  refine integrable_finsetSum _ fun j _ ↦ ?_
  have hr_int : Integrable (fun I : SamplePath m (T' + 1) ↦ (I t).1 j)
      (arrivalMeasure M.arrivalMeasure (T' + 1)) := by
    rw [arrivalMeasure_def]
    exact MeasureTheory.integrable_comp_eval (μ := fun _ : Fin (T' + 1) ↦ M.arrivalMeasure)
      (i := t) (M.integrable_reward_arrivalMeasure j)
  have hx_meas : Measurable (fun I : SamplePath m (T' + 1) ↦ offlineOptSol c I t j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply t).comp (measurable_offlineOptSol c))
  exact hr_int.mul_bdd hx_meas.aestronglyMeasurable (ae_of_all _ fun I ↦ by
    rw [Real.norm_eq_abs, offlineOptSol_def, abs_of_nonneg (binaryAssignMatrix_nonneg _ _ _)]
    exact binaryAssignMatrix_le_one _ _ _)

/-- The expected offline optimal value `expectedOfflineVal M.arrivalMeasure c T` is bounded above
by the prophet LP upper bound `lpUBVal M c T`. -/
theorem expectedOfflineVal_le_lpUBVal {m n : ℕ} (M : FiniteRewardModel m n) (c : Fin m → ℝ)
    (hc : ∀ j, 0 ≤ c j) (T : ℕ) :
    expectedOfflineVal M.arrivalMeasure c T ≤ lpUBVal M c T := by
  cases T with
  | zero =>
    rw [expectedOfflineVal_eq_zero_of_isEmpty M hc (Or.inr rfl)]
    exact lpUBVal_nonneg M hc 0
  | succ T' =>
    let x := offAvg M c T'
    have hpos : (0 : ℝ) < ((T' + 1 : ℕ) : ℝ) := by positivity
    have hx_feas : IsLPUBFeasible M c (T' + 1) x := by
      refine (isLPUBFeasible_iff M c (T' + 1) x).mpr
        ⟨measurable_offAvg M c T', fun i j _ _ ↦ integrable_mul_offAvg M hc T' i j,
          ?_, ?_, ?_⟩
      · intro i u j
        refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦
          (offSlice_bounds M c T' t i j u).1), ?_⟩
        exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
          (offSlice_bounds M c T' t i j u).2) (by positivity)).trans_eq (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one, one_div]; exact inv_mul_cancel₀ (by positivity))
      · intro i u
        have hsum : ∑ j : Fin m, x i j u = (1 / ((T' + 1 : ℕ) : ℝ)) * ∑ t : Fin (T' + 1),
            ∑ j : Fin m, offSlice M c T' t i j u := by
          simp only [x, offAvg, ← Finset.mul_sum]; rw [Finset.sum_comm]
        rw [hsum]
        exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
          offSlice_sum_le_one M c T' t i u) (by positivity)).trans_eq (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one, one_div]; exact inv_mul_cancel₀ (by positivity))
      · intro j
        have hslice_eq : ∀ t : Fin (T' + 1),
            ∫ I, (I t).2 j * offlineOptSol c I t j
                ∂(arrivalMeasure M.arrivalMeasure (T' + 1)) =
              ∑ i : Fin n, M.p i * M.b i j *
                ∫ u, u * offSlice M c T' t i j u ∂(M.sizeLaw i) := fun t ↦ by
          rw [integral_piFinSuccAbove_arrivalMeasure M t (integrable_slice_size M hc t j)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_assoc (M.p i) (M.b i j)]; congr 1
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          dsimp only
          have heq : (fun I_rest : SamplePath m T' ↦
              (insertReq t (M.r i, fun k ↦ M.b i k * u) I_rest t).2 j *
                offlineOptSol c (insertReq t (M.r i, fun k ↦ M.b i k * u) I_rest) t j) =
              fun I_rest ↦ (M.b i j * u) *
                offlineOptSol c (insertReq t (M.r i, fun k ↦ M.b i k * u) I_rest) t j := by
            ext I_rest; rw [insertReq_self]
          rw [heq, integral_const_mul, ← offSlice]; ring
        have hint_x : ∀ i : Fin n, ∫ u, u * x i j u ∂(M.sizeLaw i) =
            (1 / ((T' + 1 : ℕ) : ℝ)) * ∑ t : Fin (T' + 1),
              ∫ u, u * offSlice M c T' t i j u ∂(M.sizeLaw i) := fun i ↦ by
          rw [show (fun u ↦ u * x i j u) = fun u ↦ (1 / ((T' + 1 : ℕ) : ℝ)) *
              ∑ t : Fin (T' + 1), u * offSlice M c T' t i j u from by
            ext u; simp only [x, offAvg, Finset.mul_sum]; ring_nf,
            integral_const_mul,
            integral_finsetSum _ fun t _ ↦ integrable_mul_offSlice M hc T' t i j]
        have hlhs : ((T' + 1 : ℕ) : ℝ) * ∑ i : Fin n, M.p i * M.b i j *
            ∫ u, u * x i j u ∂(M.sizeLaw i) =
            ∑ t : Fin (T' + 1), ∫ I, (I t).2 j * offlineOptSol c I t j
              ∂(arrivalMeasure M.arrivalMeasure (T' + 1)) := by
          simp_rw [hint_x, hslice_eq]
          rw [Finset.mul_sum, show ∑ i : Fin n, ((T' + 1 : ℕ) : ℝ) * (M.p i * M.b i j *
              ((1 / ((T' + 1 : ℕ) : ℝ)) * ∑ t : Fin (T' + 1),
                ∫ u, u * offSlice M c T' t i j u ∂(M.sizeLaw i))) =
              ∑ i : Fin n, ∑ t : Fin (T' + 1), M.p i * M.b i j *
                ∫ u, u * offSlice M c T' t i j u ∂(M.sizeLaw i) from
            Finset.sum_congr rfl fun i _ ↦ by
              rw [mul_left_comm (M.p i * M.b i j) (1 / ((T' + 1 : ℕ) : ℝ)), ← mul_assoc,
                mul_one_div_cancel hpos.ne', one_mul, Finset.mul_sum], Finset.sum_comm]
        rw [hlhs, ← integral_finsetSum _ fun t _ ↦ integrable_slice_size M hc t j]
        exact (integral_mono (integrable_finsetSum _ fun t _ ↦ integrable_slice_size M hc t j)
          (integrable_const _) fun I ↦ ((isOfflineFeasible_iff c I (offlineOptSol c I)).mp
            (isOfflineFeasible_offlineOptSol hc I)).2.2 j).trans_eq (by simp)
    have hobj : lpUBObj M (T' + 1) x = expectedOfflineVal M.arrivalMeasure c (T' + 1) := by
      have hslice_eq : ∀ t : Fin (T' + 1),
          ∫ I, (∑ j : Fin m, (I t).1 j * offlineOptSol c I t j)
              ∂(arrivalMeasure M.arrivalMeasure (T' + 1)) =
            ∑ i : Fin n, M.p i * ∫ u, (∑ j : Fin m, M.r i j * offSlice M c T' t i j u)
              ∂(M.sizeLaw i) := fun t ↦ by
        rw [integral_piFinSuccAbove_arrivalMeasure M t (integrable_slice_reward M c t)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine congrArg _ (integral_congr_ae (ae_of_all _ fun u ↦ ?_))
        dsimp only
        let req : Request m := (M.r i, fun k ↦ M.b i k * u)
        have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin m)),
            Integrable (fun I_rest : SamplePath m T' ↦
              M.r i j * offlineOptSol c (insertReq t req I_rest) t j)
              (arrivalMeasure M.arrivalMeasure T') :=
          fun j _ ↦ (integrable_offlineOptSol_insertReq c M.arrivalMeasure t req j).const_mul _
        have heq : (fun I_rest : SamplePath m T' ↦ ∑ j : Fin m,
            (insertReq t req I_rest t).1 j * offlineOptSol c (insertReq t req I_rest) t j) =
            fun I_rest ↦ ∑ j : Fin m, M.r i j * offlineOptSol c (insertReq t req I_rest) t j := by
          ext I_rest; exact Finset.sum_congr rfl fun j _ ↦ by rw [insertReq_self]
        dsimp only [req] at heq hint_j
        rw [heq, integral_finsetSum _ hint_j]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, ← offSlice]
      have hint_slice : ∀ i t, Integrable
          (fun u ↦ ∑ j : Fin m, M.r i j * offSlice M c T' t i j u) (M.sizeLaw i) := fun i t ↦
        integrable_finsetSum _ fun j _ ↦ Integrable.of_bound
          (measurable_const.mul (measurable_offSlice M c T' t i j)).aestronglyMeasurable
          (M.r i j) (ae_of_all _ fun u ↦ by
            have hb := offSlice_bounds M c T' t i j u
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (M.r_nonneg i j) hb.1)]
            exact mul_le_of_le_one_right (M.r_nonneg i j) hb.2)
      have hsum_i : ∀ i : Fin n,
          ∫ u, (∑ j : Fin m, M.r i j * x i j u) ∂(M.sizeLaw i) =
            (1 / ((T' + 1 : ℕ) : ℝ)) * ∑ t : Fin (T' + 1),
              ∫ u, (∑ j : Fin m, M.r i j * offSlice M c T' t i j u) ∂(M.sizeLaw i) := fun i ↦ by
        have heq : (fun u ↦ ∑ j : Fin m, M.r i j * x i j u) =
            fun u ↦ (1 / ((T' + 1 : ℕ) : ℝ)) * ∑ t : Fin (T' + 1),
              ∑ j : Fin m, M.r i j * offSlice M c T' t i j u := by
          ext u; simp only [x, offAvg]
          calc
            ∑ j : Fin m, M.r i j *
                ((1 / ((T' + 1 : ℕ) : ℝ)) * ∑ t : Fin (T' + 1), offSlice M c T' t i j u)
              = (1 / ((T' + 1 : ℕ) : ℝ)) * ∑ j : Fin m, ∑ t : Fin (T' + 1),
                  M.r i j * offSlice M c T' t i j u := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← mul_assoc, mul_comm (M.r i j), mul_assoc, Finset.mul_sum]
            _ = _ := by rw [Finset.sum_comm]
        rw [heq, integral_const_mul, integral_finsetSum _ fun t _ ↦ hint_slice i t]
      rw [lpUBObj_def]; simp_rw [hsum_i]
      calc
        ((T' + 1 : ℕ) : ℝ) * ∑ i : Fin n, M.p i *
            ((1 / ((T' + 1 : ℕ) : ℝ)) * ∑ t : Fin (T' + 1),
              ∫ u, (∑ j : Fin m, M.r i j * offSlice M c T' t i j u) ∂(M.sizeLaw i))
          = ∑ t : Fin (T' + 1), ∑ i : Fin n, M.p i *
              ∫ u, (∑ j : Fin m, M.r i j * offSlice M c T' t i j u) ∂(M.sizeLaw i) := by
            rw [Finset.mul_sum, show ∑ i : Fin n, ((T' + 1 : ℕ) : ℝ) * (M.p i *
                ((1 / ((T' + 1 : ℕ) : ℝ)) * ∑ t : Fin (T' + 1),
                  ∫ u, (∑ j : Fin m, M.r i j * offSlice M c T' t i j u) ∂(M.sizeLaw i))) =
                ∑ i : Fin n, ∑ t : Fin (T' + 1), M.p i *
                  ∫ u, (∑ j : Fin m, M.r i j * offSlice M c T' t i j u) ∂(M.sizeLaw i) from
              Finset.sum_congr rfl fun i _ ↦ by
                rw [mul_left_comm (M.p i) (1 / ((T' + 1 : ℕ) : ℝ)), ← mul_assoc,
                  mul_one_div_cancel hpos.ne', one_mul, Finset.mul_sum], Finset.sum_comm]
        _ = ∑ t : Fin (T' + 1), ∫ I, (∑ j : Fin m, (I t).1 j * offlineOptSol c I t j)
              ∂(arrivalMeasure M.arrivalMeasure (T' + 1)) :=
            Finset.sum_congr rfl fun t _ ↦ (hslice_eq t).symm
        _ = expectedOfflineVal M.arrivalMeasure c (T' + 1) := by
            rw [← integral_finsetSum _ fun t _ ↦ integrable_slice_reward M c t,
              expectedOfflineVal_def]
            exact integral_congr_ae (ae_of_all _ fun I ↦ offlineOptSol_reward_eq hc I)
    rw [← hobj]; exact lpUBObj_le_lpUBVal M hx_feas

/-! ### Sorted resource permutation and sub-LP thresholds -/

/-- Permutation of `Fin m` sorting the reward coordinates `M.r i` in nonincreasing order. -/
noncomputable def subLPOrder {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) :
    Equiv.Perm (Fin m) := Tuple.sortDesc (M.r i)

/-- Unfolding lemma for `subLPOrder`. -/
theorem subLPOrder_def {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) :
    subLPOrder M i = Tuple.sortDesc (M.r i) := (rfl)

/-- Under `subLPOrder M i`, the reward coordinates `M.r i` are nonincreasing. -/
theorem antitone_r_comp_subLPOrder {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) :
    Antitone (M.r i ∘ subLPOrder M i) := Tuple.antitone_sortDesc (M.r i)

/-- Pointwise nonincreasing property of `M.r i` along `subLPOrder M i`. -/
theorem r_subLPOrder_antitone {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    {j₁ j₂ : Fin m} (h : j₁ ≤ j₂) :
    M.r i (subLPOrder M i j₂) ≤ M.r i (subLPOrder M i j₁) := antitone_r_comp_subLPOrder M i h

/-- Reward coordinates sorted in nonincreasing order for request type `i`, extended by `0` at
indices `k ≥ m`. -/
noncomputable def sortedReward {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (k : ℕ) : ℝ :=
  if h : k < m then M.r i (subLPOrder M i ⟨k, h⟩) else 0

/-- Unfolding lemma for `sortedReward`. -/
theorem sortedReward_def {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (k : ℕ) :
    sortedReward M i k = if h : k < m then M.r i (subLPOrder M i ⟨k, h⟩) else 0 := (rfl)

/-- Evaluation of `sortedReward` on indices `k < m`. -/
theorem sortedReward_lt {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) {k : ℕ} (hk : k < m) :
    sortedReward M i k = M.r i (subLPOrder M i ⟨k, hk⟩) := by
  simp only [sortedReward_def, hk, ↓reduceDIte]

/-- Evaluation of `sortedReward` on indices `m ≤ k`. -/
theorem sortedReward_ge {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) {k : ℕ} (hk : m ≤ k) :
    sortedReward M i k = 0 := by
  simp only [sortedReward_def, not_lt.mpr hk, ↓reduceDIte]

/-- `sortedReward M i m = 0`. -/
@[simp]
theorem sortedReward_m {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) :
    sortedReward M i m = 0 := sortedReward_ge M i le_rfl

/-- Every `sortedReward` value is nonnegative. -/
theorem sortedReward_nonneg {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (k : ℕ) :
    0 ≤ sortedReward M i k := by
  by_cases hk : k < m
  · rw [sortedReward_lt M i hk]; exact M.r_nonneg i _
  · rw [sortedReward_ge M i (not_lt.mp hk)]

/-- `sortedReward M i` is antitone on `ℕ`. -/
theorem sortedReward_antitone {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) :
    Antitone (sortedReward M i) := fun k₁ k₂ hk ↦ by
  by_cases h2 : k₂ < m
  · rw [sortedReward_lt M i (lt_of_le_of_lt hk h2), sortedReward_lt M i h2]
    exact r_subLPOrder_antitone M i (Fin.mk_le_mk.mpr hk)
  · rw [sortedReward_ge M i (not_lt.mp h2)]; exact sortedReward_nonneg M i k₁

/-- Successive reward differences `sortedReward M i k - sortedReward M i (k + 1)` are
nonnegative. -/
theorem sortedReward_sub_succ_nonneg {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (k : ℕ) :
    0 ≤ sortedReward M i k - sortedReward M i (k + 1) :=
  sub_nonneg.mpr (sortedReward_antitone M i (Nat.le_succ k))

/-- Normalized cumulative size-weighted capacity target for the first `k` sorted resources of
request type `i` over `rem` remaining periods. -/
noncomputable def subLPCapTarget {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) (cTilde : Fin m → ℝ) (k : ℕ) : ℝ :=
  (∑ s : Fin m, if s.1 < k then cTilde (subLPOrder M i s) / M.b i (subLPOrder M i s) else 0) /
    ((rem : ℝ) * M.p i)

/-- Unfolding lemma for `subLPCapTarget`. -/
theorem subLPCapTarget_def {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) (cTilde : Fin m → ℝ) (k : ℕ) :
    subLPCapTarget M i rem cTilde k =
      (∑ s : Fin m,
        if s.1 < k then cTilde (subLPOrder M i s) / M.b i (subLPOrder M i s) else 0) /
        ((rem : ℝ) * M.p i) := (rfl)

/-- At `k = 0`, `subLPCapTarget` equals `0`. -/
@[simp]
theorem subLPCapTarget_zero {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) (cTilde : Fin m → ℝ) : subLPCapTarget M i rem cTilde 0 = 0 := by
  simp [subLPCapTarget_def]

/-- Nonnegativity of `subLPCapTarget` when `cTilde` is nonnegative. -/
theorem subLPCapTarget_nonneg {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) {cTilde : Fin m → ℝ} (hc : ∀ j, 0 ≤ cTilde j) (k : ℕ) :
    0 ≤ subLPCapTarget M i rem cTilde k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ by
    split_ifs
    · exact div_nonneg (hc _) (M.b_pos i _).le
    · exact le_rfl) (mul_nonneg (Nat.cast_nonneg rem) (M.p_nonneg i))

/-- Monotonicity of `subLPCapTarget` in the resource rank `k` when `cTilde` is nonnegative. -/
theorem subLPCapTarget_mono_k {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) {cTilde : Fin m → ℝ} (hc : ∀ j, 0 ≤ cTilde j) :
    Monotone (subLPCapTarget M i rem cTilde) := fun k₁ k₂ hk ↦ by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ ↦ ?_)
    (mul_nonneg (Nat.cast_nonneg rem) (M.p_nonneg i))
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hk) h2
  · exact div_nonneg (hc _) (M.b_pos i _).le
  · exact le_rfl

/-- Increment of `subLPCapTarget` from `k` to `k + 1` for `k < m`. -/
theorem subLPCapTarget_succ_sub {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) (cTilde : Fin m → ℝ) {k : ℕ} (hk : k < m) :
    subLPCapTarget M i rem cTilde (k + 1) - subLPCapTarget M i rem cTilde k =
      (cTilde (subLPOrder M i ⟨k, hk⟩) / M.b i (subLPOrder M i ⟨k, hk⟩)) /
        ((rem : ℝ) * M.p i) := by
  rw [subLPCapTarget_def, subLPCapTarget_def, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1; rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro s _ hs
    have hne : s.1 ≠ k := fun h ↦ hs (Fin.ext h)
    by_cases hlt : s.1 < k
    · simp [hlt, Nat.lt_succ_of_lt hlt]
    · simp [hlt, show ¬ s.1 < k + 1 from fun h1 ↦ hlt (lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) hne)]
  · exact fun hk_mem ↦ (hk_mem (Finset.mem_univ _)).elim

/-- Continuity of `cTilde ↦ subLPCapTarget M i rem cTilde k` on `Fin m → ℝ`. -/
theorem continuous_subLPCapTarget {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) (k : ℕ) :
    Continuous (fun cTilde : Fin m → ℝ ↦ subLPCapTarget M i rem cTilde k) := by
  unfold subLPCapTarget
  refine Continuous.div_const (continuous_finsetSum _ fun s _ ↦ ?_) _
  by_cases hsk : s.1 < k
  · simp only [hsk, ↓reduceIte]; exact (continuous_apply (subLPOrder M i s)).div_const _
  · simp only [hsk, ↓reduceIte]; exact continuous_const

/-- Sub-LP acceptance threshold in `ℝ≥0∞`, returning `0` at `k = 0` and `⊤` when `M.p i = 0`
or `rem = 0` for `1 ≤ k`. -/
noncomputable def subLPThreshold {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) (cTilde : Fin m → ℝ) (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then 0
  else if M.p i = 0 ∨ rem = 0 then ⊤
  else thresholdFun (M.sizeLaw i) (subLPCapTarget M i rem cTilde k)

/-- Unfolding lemma for `subLPThreshold`. -/
theorem subLPThreshold_def {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) (cTilde : Fin m → ℝ) (k : ℕ) :
    subLPThreshold M i rem cTilde k =
      if k = 0 then 0
      else if M.p i = 0 ∨ rem = 0 then ⊤
      else thresholdFun (M.sizeLaw i) (subLPCapTarget M i rem cTilde k) := (rfl)

/-- At `k = 0`, `subLPThreshold` is `0`. -/
@[simp]
theorem subLPThreshold_zero {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) (cTilde : Fin m → ℝ) : subLPThreshold M i rem cTilde 0 = 0 := by
  simp [subLPThreshold_def]

/-- When `M.p i = 0` and `k ≠ 0`, `subLPThreshold` is `⊤`. -/
theorem subLPThreshold_of_p_eq_zero {m n : ℕ} (M : FiniteRewardModel m n) {i : Fin n}
    (hp : M.p i = 0) (rem : ℕ) (cTilde : Fin m → ℝ) {k : ℕ} (hk : k ≠ 0) :
    subLPThreshold M i rem cTilde k = ⊤ := by simp [subLPThreshold_def, hk, hp]

/-- When `rem = 0` and `k ≠ 0`, `subLPThreshold` is `⊤`. -/
theorem subLPThreshold_of_rem_eq_zero {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (cTilde : Fin m → ℝ) {k : ℕ} (hk : k ≠ 0) : subLPThreshold M i 0 cTilde k = ⊤ := by
  simp [subLPThreshold_def, hk]

/-- When `M.p i ≠ 0`, `rem ≠ 0`, and `k ≠ 0`, `subLPThreshold` unfolds to `thresholdFun`. -/
theorem subLPThreshold_eq_thresholdFun {m n : ℕ} (M : FiniteRewardModel m n) {i : Fin n}
    (hp : M.p i ≠ 0) {rem : ℕ} (hrem : rem ≠ 0) (cTilde : Fin m → ℝ) {k : ℕ} (hk : k ≠ 0) :
    subLPThreshold M i rem cTilde k =
      thresholdFun (M.sizeLaw i) (subLPCapTarget M i rem cTilde k) := by
  simp [subLPThreshold_def, hk, hp, hrem]

/-- Monotonicity of `subLPThreshold` in `k` whenever `cTilde` is nonnegative. -/
theorem subLPThreshold_mono_k {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) {cTilde : Fin m → ℝ} (hc : ∀ j, 0 ≤ cTilde j) :
    Monotone (subLPThreshold M i rem cTilde) := fun k₁ k₂ hk ↦ by
  by_cases h1 : k₁ = 0
  · subst h1; simp
  · have h2 : k₂ ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero h1) hk)
    simp only [subLPThreshold_def, h1, h2, ↓reduceIte]; split_ifs
    · exact le_rfl
    · exact thresholdFun_mono (M.sizeLaw i) (subLPCapTarget_mono_k M i rem hc hk)

/-- Monotonicity of `subLPThreshold` in the allocated capacity vector `cTilde`. -/
theorem subLPThreshold_mono_c {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) {c₁ c₂ : Fin m → ℝ} (hcc : ∀ j, c₁ j ≤ c₂ j) (k : ℕ) :
    subLPThreshold M i rem c₁ k ≤ subLPThreshold M i rem c₂ k := by
  rw [subLPThreshold_def, subLPThreshold_def]; split_ifs
  · exact le_rfl
  · exact le_rfl
  · refine thresholdFun_mono (M.sizeLaw i) (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun s _ ↦ ?_) (mul_nonneg (Nat.cast_nonneg rem) (M.p_nonneg i)))
    split_ifs
    · exact div_le_div_of_nonneg_right (hcc _) (M.b_pos i _).le
    · exact le_rfl

/-- Antitonicity of `subLPThreshold` in the remaining horizon `rem` when `cTilde` is nonnegative. -/
theorem subLPThreshold_anti_rem {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    {cTilde : Fin m → ℝ} (hc : ∀ j, 0 ≤ cTilde j) {rem₁ rem₂ : ℕ} (hrem : rem₁ ≤ rem₂)
    (k : ℕ) : subLPThreshold M i rem₂ cTilde k ≤ subLPThreshold M i rem₁ cTilde k := by
  by_cases hk : k = 0
  · subst hk; simp
  · by_cases h1 : M.p i = 0 ∨ rem₁ = 0
    · rcases h1 with hp | rfl
      · simp [subLPThreshold_of_p_eq_zero M hp _ _ hk]
      · simp [subLPThreshold_of_rem_eq_zero M i _ hk]
    · push Not at h1
      have hrem2 : rem₂ ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero h1.2) hrem)
      rw [subLPThreshold_eq_thresholdFun M h1.1 hrem2 cTilde hk,
        subLPThreshold_eq_thresholdFun M h1.1 h1.2 cTilde hk]
      have hp_pos : 0 < M.p i := lt_of_le_of_ne (M.p_nonneg i) (Ne.symm h1.1)
      exact thresholdFun_mono (M.sizeLaw i) (div_le_div_of_nonneg_left
        (Finset.sum_nonneg fun _ _ ↦ by
          split_ifs
          · exact div_nonneg (hc _) (M.b_pos i _).le
          · exact le_rfl)
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h1.2)) hp_pos)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrem) hp_pos.le))

/-- Exact threshold inversion for `subLPThreshold` when `M.p i ≠ 0`, `rem ≠ 0`, `cTilde` is
nonnegative, and the threshold is finite. -/
theorem intSize_subLPThreshold_eq {m n : ℕ} (M : FiniteRewardModel m n) {i : Fin n}
    (hp : M.p i ≠ 0) {rem : ℕ} (hrem : rem ≠ 0) {cTilde : Fin m → ℝ} (hc : ∀ j, 0 ≤ cTilde j)
    {k : ℕ} (htop : subLPThreshold M i rem cTilde k < ⊤) :
    intSize (M.sizeLaw i) (subLPThreshold M i rem cTilde k).toReal =
      subLPCapTarget M i rem cTilde k := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [subLPThreshold_eq_thresholdFun M hp hrem cTilde hk] at htop ⊢
    exact intSize_thresholdFun_eq (M.sizeLaw i) (M.cdf_continuous i)
      (subLPCapTarget_nonneg M i rem hc k) htop

/-! ### Optimal sub-LP solution and closed-form value -/

/-- Threshold acceptance rule for sub-LP `i`: assign the `k`-th sorted resource `j` to a
request of size `u` when `μ_k < u ≤ μ_{k+1}`. -/
noncomputable def subLPOptSol {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) (cTilde : Fin m → ℝ) (j : Fin m) (u : ℝ) : ℝ :=
  let k := ((subLPOrder M i).symm j).1
  if subLPThreshold M i rem cTilde k < ENNReal.ofReal u ∧
      ENNReal.ofReal u ≤ subLPThreshold M i rem cTilde (k + 1) then 1 else 0

/-- Unfolding lemma for `subLPOptSol`. -/
theorem subLPOptSol_def {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) (cTilde : Fin m → ℝ) (j : Fin m) (u : ℝ) :
    subLPOptSol M i rem cTilde j u =
      let k := ((subLPOrder M i).symm j).1
      if subLPThreshold M i rem cTilde k < ENNReal.ofReal u ∧
          ENNReal.ofReal u ≤ subLPThreshold M i rem cTilde (k + 1) then 1 else 0 := (rfl)

/-- Coordinate evaluation of `subLPOptSol` at the `k`-th sorted resource `subLPOrder M i k`. -/
@[simp, grind =]
theorem subLPOptSol_apply_order {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) (cTilde : Fin m → ℝ) (k : Fin m) (u : ℝ) :
    subLPOptSol M i rem cTilde (subLPOrder M i k) u =
      if subLPThreshold M i rem cTilde k.1 < ENNReal.ofReal u ∧
          ENNReal.ofReal u ≤ subLPThreshold M i rem cTilde (k.1 + 1) then 1 else 0 := by
  simp [subLPOptSol_def]

private theorem integrableOn_Ioi_of_forall_intSize_lt (μ : Measure ℝ) [IsFiniteMeasure μ]
    {y : ℝ} (hy : ∀ x : ℝ≥0, intSize μ (x : ℝ) < y) :
    IntegrableOn id (Set.Ioi 0) μ ∧ ∫ u in Set.Ioi 0, u ∂μ ≤ y := by
  have hy0 : 0 ≤ y := by simpa using (hy 0).le
  let f : ℕ → ℝ → ℝ≥0∞ := fun n ↦
    (Set.Ioc (0 : ℝ) (n : ℝ)).indicator (fun u ↦ ENNReal.ofReal u)
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦
    ENNReal.measurable_ofReal.indicator measurableSet_Ioc
  have hf_mono : Monotone f := fun n₁ n₂ hn u ↦ by
    by_cases h1 : u ∈ Set.Ioc (0 : ℝ) (n₁ : ℝ)
    · have h2 : u ∈ Set.Ioc (0 : ℝ) (n₂ : ℝ) := ⟨h1.1, h1.2.trans (Nat.cast_le.mpr hn)⟩
      simp [f, h1, h2]
    · simp only [f, Set.indicator_of_notMem h1]; exact bot_le
  have hsup : ⨆ n : ℕ, f n = (Set.Ioi (0 : ℝ)).indicator (fun u ↦ ENNReal.ofReal u) := by
    ext u; rw [iSup_apply]; by_cases hu : 0 < u
    · obtain ⟨n, hn⟩ := exists_nat_ge u
      refine le_antisymm (iSup_le fun k ↦ by
        by_cases hk : u ∈ Set.Ioc (0 : ℝ) (k : ℝ) <;> simp [f, hk, hu]) ?_
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu)]
      exact (show ENNReal.ofReal u = f n u by simp [f, hu, hn]).trans_le (le_iSup (fun k ↦ f k u) n)
    · simp [f, Set.mem_Ioc, Set.mem_Ioi, hu]
  have hlin_bound : ∀ n : ℕ, ∫⁻ u, f n u ∂μ ≤ ENNReal.ofReal y := fun n ↦ by
    rw [lintegral_indicator measurableSet_Ioc]
    change ∫⁻ u in Set.Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (id u) ∂μ ≤ ENNReal.ofReal y
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_id_Ioc μ n)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ h ↦ h.1.le)]
    exact ENNReal.ofReal_le_ofReal (hy ⟨n, Nat.cast_nonneg n⟩).le
  have hlin_Ioi : ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal u ∂μ ≤ ENNReal.ofReal y := by
    rw [← lintegral_indicator measurableSet_Ioi, ← hsup]
    simp_rw [iSup_apply]; rw [lintegral_iSup hf_meas hf_mono]; exact iSup_le hlin_bound
  have hint_Ioi : IntegrableOn id (Set.Ioi (0 : ℝ)) μ := by
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral]
    rw [show ∫⁻ a in Set.Ioi (0 : ℝ), ‖id a‖ₑ ∂μ = ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal u ∂μ
      from setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        simp [Real.eNorm_eq_ofReal_abs, abs_of_pos hu]]
    exact hlin_Ioi.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_Ioi, (ENNReal.ofReal_le_ofReal_iff hy0).mp ?_⟩
  change ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ), id u ∂μ) ≤ ENNReal.ofReal y
  rw [ofReal_integral_eq_lintegral_ofReal hint_Ioi
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hu ↦ hu.le)]
  exact hlin_Ioi

private theorem integrable_mul_subLPOptSol_order {m n : ℕ} (M : FiniteRewardModel m n)
    {i : Fin n} (hp : M.p i ≠ 0) {rem : ℕ} (hrem : rem ≠ 0) {cTilde : Fin m → ℝ}
    (hc : ∀ j, 0 ≤ cTilde j) (k : Fin m) :
    Integrable (fun u ↦ u * subLPOptSol M i rem cTilde (subLPOrder M i k) u) (M.sizeLaw i) ∧
      (rem : ℝ) * M.p i *
        ∫ u, u * subLPOptSol M i rem cTilde (subLPOrder M i k) u ∂(M.sizeLaw i) ≤
        cTilde (subLPOrder M i k) / M.b i (subLPOrder M i k) := by
  let a := subLPThreshold M i rem cTilde k.1
  let b := subLPThreshold M i rem cTilde (k.1 + 1)
  have hab : a ≤ b := subLPThreshold_mono_k M i rem hc (Nat.le_succ k.1)
  let S : Set ℝ := {u : ℝ | a < ENNReal.ofReal u ∧ ENNReal.ofReal u ≤ b}
  have hfun : (fun u ↦ u * subLPOptSol M i rem cTilde (subLPOrder M i k) u) = S.indicator id := by
    ext u; simp only [subLPOptSol_apply_order, S, Set.indicator, Set.mem_ofPred_eq, id_eq]
    split_ifs <;> simp
  rw [hfun]
  have hden_pos : 0 < (rem : ℝ) * M.p i :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrem))
      (lt_of_le_of_ne (M.p_nonneg i) (Ne.symm hp))
  by_cases hb : b < ⊤
  · have hS : S = Set.Ioc a.toReal b.toReal := setOf_lt_ofReal_le_eq_Ioc hab hb.ne
    have ha : a < ⊤ := lt_of_le_of_lt hab hb
    rw [hS]
    refine ⟨(continuousOn_id.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc, ?_⟩
    rw [integral_indicator measurableSet_Ioc, ← hS]; simp only [id_eq]
    rw [setIntegral_thresholdFun_diff (M.sizeLaw i) hab hb,
      intSize_subLPThreshold_eq M hp hrem hc hb, intSize_subLPThreshold_eq M hp hrem hc ha,
      subLPCapTarget_succ_sub M i rem cTilde k.isLt, Fin.eta, mul_div_cancel₀ _ hden_pos.ne']
  · have hb_top : b = ⊤ := top_le_iff.mp (not_lt.mp hb)
    by_cases ha : a = ⊤
    · have hS : S = ∅ := by ext u; simp [S, ha]
      rw [hS, Set.indicator_empty]
      exact ⟨integrable_zero _ _ _, by simp [div_nonneg (hc _) (M.b_pos i _).le]⟩
    · have ha_lt : a < ⊤ := lt_top_iff_ne_top.mpr ha
      have hS : S = Set.Ioi a.toReal := by
        dsimp only [S]; rw [hb_top]; exact setOf_lt_ofReal_le_top_eq_Ioi ha
      have hforall_lt : ∀ x : ℝ≥0,
          intSize (M.sizeLaw i) (x : ℝ) < subLPCapTarget M i rem cTilde (k.1 + 1) := by
        rw [← thresholdFun_eq_top_iff,
          ← subLPThreshold_eq_thresholdFun M hp hrem cTilde (Nat.succ_ne_zero k.1)]
        exact hb_top
      obtain ⟨hint_Ioi0, hle_Ioi0⟩ :=
        integrableOn_Ioi_of_forall_intSize_lt (M.sizeLaw i) hforall_lt
      have hint_Ioi : IntegrableOn id (Set.Ioi a.toReal) (M.sizeLaw i) :=
        hint_Ioi0.mono_set (Set.Ioi_subset_Ioi ENNReal.toReal_nonneg)
      rw [hS]; refine ⟨hint_Ioi.integrable_indicator measurableSet_Ioi, ?_⟩
      rw [integral_indicator measurableSet_Ioi]
      have hsplit := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (integrableOn_id_Ioc (M.sizeLaw i) a.toReal) hint_Ioi
      rw [Set.Ioc_union_Ioi_eq_Ioi ENNReal.toReal_nonneg] at hsplit; simp only [id_eq] at hsplit
      have ha_eq : ∫ u in Set.Ioc (0 : ℝ) a.toReal, u ∂(M.sizeLaw i) =
          subLPCapTarget M i rem cTilde k.1 := intSize_subLPThreshold_eq M hp hrem hc ha_lt
      have hint_diff : ∫ u in Set.Ioi a.toReal, u ∂(M.sizeLaw i) ≤
          subLPCapTarget M i rem cTilde (k.1 + 1) - subLPCapTarget M i rem cTilde k.1 := by
        linarith [hsplit.symm]
      exact (mul_le_mul_of_nonneg_left hint_diff hden_pos.le).trans_eq (by
        rw [subLPCapTarget_succ_sub M i rem cTilde k.isLt, Fin.eta, mul_div_cancel₀ _ hden_pos.ne'])

/-- When `cTilde` is nonnegative, `subLPOptSol M i rem cTilde` is feasible for the `i`-th
sub-LP. -/
theorem isSubLPFeasible_subLPOptSol {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) {cTilde : Fin m → ℝ} (hc : ∀ j, 0 ≤ cTilde j) :
    IsSubLPFeasible M i cTilde rem (subLPOptSol M i rem cTilde) := by
  refine (isSubLPFeasible_iff M i cTilde rem _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    let k := ((subLPOrder M i).symm j).1
    have hset : MeasurableSet {u : ℝ | subLPThreshold M i rem cTilde k < ENNReal.ofReal u ∧
        ENNReal.ofReal u ≤ subLPThreshold M i rem cTilde (k + 1)} :=
      (measurableSet_lt measurable_const ENNReal.measurable_ofReal).inter
        (measurableSet_le ENNReal.measurable_ofReal measurable_const)
    exact Measurable.ite hset measurable_const measurable_const
  · intro j hp hrem; let k := (subLPOrder M i).symm j
    rw [← (subLPOrder M i).apply_symm_apply j]
    exact (integrable_mul_subLPOptSol_order M hp hrem hc k).1
  · intro u j; rw [subLPOptSol_def]; dsimp only; split_ifs <;> norm_num
  · intro u
    let f : Fin m → ℝ := fun k ↦ subLPOptSol M i rem cTilde (subLPOrder M i k) u
    rw [show ∑ j : Fin m, subLPOptSol M i rem cTilde j u = ∑ k : Fin m, f k from
      (Equiv.sum_comp (subLPOrder M i) (fun j ↦ subLPOptSol M i rem cTilde j u)).symm]
    by_cases hex : ∃ k : Fin m, f k = 1
    · obtain ⟨k₀, hk₀⟩ := hex; rw [Finset.sum_eq_single k₀]
      · exact hk₀.le
      · intro k _ hkk₀
        have hk₀_cond : subLPThreshold M i rem cTilde k₀.1 < ENNReal.ofReal u ∧
            ENNReal.ofReal u ≤ subLPThreshold M i rem cTilde (k₀.1 + 1) := by
          by_contra hnot
          have h0 : f k₀ = 0 := by simp [f, hnot]
          linarith
        have hnot_k : ¬ (subLPThreshold M i rem cTilde k.1 < ENNReal.ofReal u ∧
            ENNReal.ofReal u ≤ subLPThreshold M i rem cTilde (k.1 + 1)) := by
          rintro ⟨hk_lt, hk_le⟩
          rcases lt_or_gt_of_ne hkk₀ with hlt | hgt
          · exact absurd (hk_le.trans (subLPThreshold_mono_k M i rem hc
              (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)))) hk₀_cond.1.not_ge
          · exact absurd (hk₀_cond.2.trans (subLPThreshold_mono_k M i rem hc
              (Nat.succ_le_of_lt (Fin.lt_def.mp hgt)))) hk_lt.not_ge
        simp [f, hnot_k]
      · exact fun hk₀_mem ↦ (hk₀_mem (Finset.mem_univ k₀)).elim
    · have h0 : ∀ k : Fin m, f k = 0 := fun k ↦ by
        by_contra hne
        have hcond : subLPThreshold M i rem cTilde k.1 < ENNReal.ofReal u ∧
            ENNReal.ofReal u ≤ subLPThreshold M i rem cTilde (k.1 + 1) := by
          by_contra hnot; exact hne (by simp [f, hnot])
        exact hex ⟨k, by simp [f, hcond]⟩
      simp [h0]
  · intro j
    by_cases hzero : M.p i = 0 ∨ rem = 0
    · rcases hzero with hp | rfl
      · simp [hp, hc j]
      · simp [hc j]
    · push Not at hzero; let k := (subLPOrder M i).symm j
      rw [← (subLPOrder M i).apply_symm_apply j]
      have hcap := (integrable_mul_subLPOptSol_order M hzero.1 hzero.2 hc k).2
      have hmul : (rem : ℝ) * M.p i * M.b i (subLPOrder M i k) *
          ∫ u, u * subLPOptSol M i rem cTilde (subLPOrder M i k) u ∂(M.sizeLaw i) =
          M.b i (subLPOrder M i k) * ((rem : ℝ) * M.p i *
            ∫ u, u * subLPOptSol M i rem cTilde (subLPOrder M i k) u ∂(M.sizeLaw i)) := by ring
      rw [hmul]; exact (le_div_iff₀' (M.b_pos i _)).mp hcap

private theorem abel_sum_diff {m : ℕ} (r F : ℕ → ℝ) (hm : r m = 0) (h0 : F 0 = 0) :
    ∑ k : Fin m, r k.1 * (F (k.1 + 1) - F k.1) =
      ∑ k : Fin m, (r k.1 - r (k.1 + 1)) * F (k.1 + 1) := by
  have hgen : ∀ n : ℕ, ∑ k : Fin n, r k.1 * (F (k.1 + 1) - F k.1) -
      ∑ k : Fin n, (r k.1 - r (k.1 + 1)) * F (k.1 + 1) = r n * F n - r 0 * F 0 := by
    intro n; induction n with
    | zero => simp
    | succ d hd =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]; linarith
  have hval := hgen m; rw [hm, h0, zero_mul, mul_zero, sub_zero] at hval
  exact sub_eq_zero.mp hval

/-- Closed-form objective formula for `subLPOptSol` when `cTilde` is nonnegative. -/
theorem subLPObj_subLPOptSol_eq {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) {cTilde : Fin m → ℝ} (hc : ∀ j, 0 ≤ cTilde j) :
    subLPObj M i rem (subLPOptSol M i rem cTilde) =
      (rem : ℝ) * M.p i * ∑ j : Fin m,
        (sortedReward M i j.1 - sortedReward M i (j.1 + 1)) *
          cdfExt (M.sizeLaw i) (subLPThreshold M i rem cTilde (j.1 + 1)) := by
  rw [subLPObj_def]; congr 1
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun u ↦ M.r i j * subLPOptSol M i rem cTilde j u) (M.sizeLaw i) := by
    intro j _
    let k := ((subLPOrder M i).symm j).1
    have hset : MeasurableSet {u : ℝ | subLPThreshold M i rem cTilde k < ENNReal.ofReal u ∧
        ENNReal.ofReal u ≤ subLPThreshold M i rem cTilde (k + 1)} :=
      (measurableSet_lt measurable_const ENNReal.measurable_ofReal).inter
        (measurableSet_le ENNReal.measurable_ofReal measurable_const)
    refine Integrable.of_bound (measurable_const.mul
      (Measurable.ite hset measurable_const measurable_const)).aestronglyMeasurable
      (M.r i j) (ae_of_all _ fun u ↦ ?_)
    rw [subLPOptSol_def]; dsimp only
    split_ifs <;> simp [abs_of_nonneg (M.r_nonneg i j), M.r_nonneg i j]
  rw [integral_finsetSum _ hint]
  have hperm : ∑ j : Fin m, ∫ u, M.r i j * subLPOptSol M i rem cTilde j u ∂(M.sizeLaw i) =
      ∑ k : Fin m, sortedReward M i k.1 *
        ∫ u, subLPOptSol M i rem cTilde (subLPOrder M i k) u ∂(M.sizeLaw i) := by
    rw [← (Equiv.sum_comp (subLPOrder M i) fun j ↦
      ∫ u, M.r i j * subLPOptSol M i rem cTilde j u ∂(M.sizeLaw i))]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_const_mul, sortedReward_lt M i k.isLt, Fin.eta]
  have hterm : ∀ k : Fin m,
      ∫ u, subLPOptSol M i rem cTilde (subLPOrder M i k) u ∂(M.sizeLaw i) =
        cdfExt (M.sizeLaw i) (subLPThreshold M i rem cTilde (k.1 + 1)) -
          cdfExt (M.sizeLaw i) (subLPThreshold M i rem cTilde k.1) := fun k ↦ by
    let S : Set ℝ := {u : ℝ | subLPThreshold M i rem cTilde k.1 < ENNReal.ofReal u ∧
      ENNReal.ofReal u ≤ subLPThreshold M i rem cTilde (k.1 + 1)}
    have hS_meas : MeasurableSet S :=
      (measurableSet_lt measurable_const ENNReal.measurable_ofReal).inter
        (measurableSet_le ENNReal.measurable_ofReal measurable_const)
    have heq : (fun u ↦ subLPOptSol M i rem cTilde (subLPOrder M i k) u) = S.indicator 1 := by
      ext u; simp [subLPOptSol_apply_order, S, Set.indicator]
    rw [heq, integral_indicator_one hS_meas]
    exact measureReal_threshold_Ioc (M.sizeLaw i) (subLPThreshold_mono_k M i rem hc (Nat.le_succ _))
  rw [hperm]; simp_rw [hterm]
  exact abel_sum_diff (sortedReward M i)
    (fun k ↦ cdfExt (M.sizeLaw i) (subLPThreshold M i rem cTilde k))
    (sortedReward_m M i)
    (by rw [subLPThreshold_zero, cdfExt_zero (M.sizeLaw i) (M.sizeLaw_pos i)])

private theorem abel_sum_prefix {m : ℕ} (r : ℕ → ℝ) (hm : r m = 0) (x : Fin m → ℝ) :
    ∑ k : Fin m, r k.1 * x k =
      ∑ k : Fin m, (r k.1 - r (k.1 + 1)) * ∑ s ∈ Finset.Iic k, x s := by
  have hswap : ∑ k : Fin m, (r k.1 - r (k.1 + 1)) * ∑ s ∈ Finset.Iic k, x s =
      ∑ s : Fin m, x s * ∑ k ∈ Finset.Ici s, (r k.1 - r (k.1 + 1)) := by
    calc
      ∑ k : Fin m, (r k.1 - r (k.1 + 1)) * ∑ s ∈ Finset.Iic k, x s
        = ∑ k : Fin m, ∑ s : Fin m, (if s ≤ k then (r k.1 - r (k.1 + 1)) * x s else 0) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.mul_sum, ← Finset.sum_filter]
            exact Finset.sum_congr (by ext s; simp) fun _ _ ↦ rfl
      _ = ∑ s : Fin m, ∑ k : Fin m, (if s ≤ k then (r k.1 - r (k.1 + 1)) * x s else 0) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun s _ ↦ by
          rw [Finset.mul_sum, ← Finset.sum_filter]
          exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ mul_comm _ _
  rw [hswap]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hdiff : ∀ d : ℕ, s.1 ≤ d → d ≤ m →
      ∑ k : Fin m, (if s.1 ≤ k.1 ∧ k.1 < d then r k.1 - r (k.1 + 1) else 0) = r s.1 - r d := by
    intro d hsd hdm
    induction d, hsd using Nat.le_induction with
    | base => rw [Finset.sum_eq_zero fun k _ ↦ by simp [ite_eq_right_iff]]; ring
    | succ d' hsd' ih =>
      have hd'_lt : d' < m := lt_of_lt_of_le (Nat.lt_succ_self d') hdm
      have hadd : ∀ k : Fin m,
          (if s.1 ≤ k.1 ∧ k.1 < d' + 1 then r k.1 - r (k.1 + 1) else 0) =
            (if s.1 ≤ k.1 ∧ k.1 < d' then r k.1 - r (k.1 + 1) else 0) +
              (if k.1 = d' then r k.1 - r (k.1 + 1) else 0) := fun k ↦ by
        by_cases hk : k.1 = d'
        · simp [hk, hsd']
        · simp [hk, show k.1 < d' + 1 ↔ k.1 < d' by omega]
      simp_rw [hadd, Finset.sum_add_distrib]
      have hsingle : ∑ k : Fin m, (if k.1 = d' then r k.1 - r (k.1 + 1) else 0) =
          r d' - r (d' + 1) := by
        refine (Finset.sum_eq_single_of_mem ⟨d', hd'_lt⟩ (Finset.mem_univ _) ?_).trans (by simp)
        intro k _ hne; simp [show k.1 ≠ d' from fun h ↦ hne (Fin.ext h)]
      rw [hsingle, ih (le_of_lt hd'_lt)]; ring
  have hIci : ∑ k ∈ Finset.Ici s, (r k.1 - r (k.1 + 1)) =
      ∑ k : Fin m, (if s.1 ≤ k.1 ∧ k.1 < m then r k.1 - r (k.1 + 1) else 0) := by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
    rw [Fin.le_def]; simp [k.isLt]
  rw [hIci, hdiff m (le_of_lt s.isLt) le_rfl, hm, sub_zero, mul_comm]

private theorem neyman_pearson_prefix_bound {m n : ℕ} (M : FiniteRewardModel m n) {i : Fin n}
    (hp : M.p i ≠ 0) {rem : ℕ} (hrem : rem ≠ 0) {cTilde : Fin m → ℝ} (hc : ∀ j, 0 ≤ cTilde j)
    {y : ℝ → ℝ} (hy_meas : Measurable y) (hy_bd : ∀ u, 0 ≤ y u ∧ y u ≤ 1)
    (hy_int : Integrable (fun u ↦ u * y u) (M.sizeLaw i)) (k : Fin m)
    (hcap : (rem : ℝ) * M.p i * ∫ u, u * y u ∂(M.sizeLaw i) ≤
      ∑ s : Fin m, if s.1 < k.1 + 1 then
        cTilde (subLPOrder M i s) / M.b i (subLPOrder M i s) else 0) :
    ∫ u, y u ∂(M.sizeLaw i) ≤
      cdfExt (M.sizeLaw i) (subLPThreshold M i rem cTilde (k.1 + 1)) := by
  let μ := subLPThreshold M i rem cTilde (k.1 + 1)
  have hden_pos : 0 < (rem : ℝ) * M.p i :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrem))
      (lt_of_le_of_ne (M.p_nonneg i) (Ne.symm hp))
  have hy_mem_int : Integrable y (M.sizeLaw i) :=
    Integrable.of_bound hy_meas.aestronglyMeasurable 1 (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hy_bd u).1]; exact (hy_bd u).2)
  by_cases htop : μ = ⊤
  · change ∫ u, y u ∂(M.sizeLaw i) ≤ cdfExt (M.sizeLaw i) μ
    rw [htop, cdfExt_top]
    exact (integral_mono hy_mem_int (integrable_const _) fun u ↦ (hy_bd u).2).trans_eq (by simp)
  · have hμ_lt : μ < ⊤ := lt_top_iff_ne_top.mpr htop
    let μr := μ.toReal
    have hcap' : ∫ u, u * y u ∂(M.sizeLaw i) ≤ intSize (M.sizeLaw i) μr := by
      rw [intSize_subLPThreshold_eq M hp hrem hc hμ_lt, subLPCapTarget_def]
      exact (le_div_iff₀' hden_pos).mpr hcap
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ μr) with hμr0 | hμr_pos
    · have hae_nn : 0 ≤ᵐ[M.sizeLaw i] fun u ↦ u * y u := by
        filter_upwards [M.ae_size_pos i] with u hu; exact mul_nonneg hu.le (hy_bd u).1
      have hle0 : ∫ u, u * y u ∂(M.sizeLaw i) ≤ 0 := by
        refine hcap'.trans_eq ?_; dsimp only [μr]; rw [← hμr0, intSize_of_nonpos _ le_rfl]
      have hae0 : (fun u ↦ u * y u) =ᵐ[M.sizeLaw i] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hae_nn hy_int).mp
          (le_antisymm hle0 (integral_nonneg_of_ae hae_nn))
      have hy0 : y =ᵐ[M.sizeLaw i] 0 := by
        filter_upwards [M.ae_size_pos i, hae0] with u hu hm
        exact (mul_eq_zero.mp hm).resolve_left hu.ne'
      rw [integral_congr_ae hy0]; simpa using cdfExt_nonneg (M.sizeLaw i) μ
    · let ind : ℝ → ℝ := Set.indicator (Set.Iic μr) 1
      have hind_int : Integrable ind (M.sizeLaw i) :=
        (integrable_const (1 : ℝ)).indicator measurableSet_Iic
      have hind_val : ∫ u, ind u ∂(M.sizeLaw i) = cdfExt (M.sizeLaw i) μ := by
        dsimp only [ind]
        rw [integral_indicator_one measurableSet_Iic, ← cdf_eq_real, cdfExt_def,
          ite_eq_right_iff.mpr fun h ↦ absurd h htop]
      have huind_ae : (fun u ↦ u * ind u) =ᵐ[M.sizeLaw i] Set.indicator (Set.Ioc 0 μr) id := by
        filter_upwards [M.ae_size_pos i] with u hu
        by_cases hle : u ≤ μr <;> simp [ind, Set.mem_Iic, Set.mem_Ioc, hu, hle]
      have huind_int : Integrable (fun u ↦ u * ind u) (M.sizeLaw i) :=
        (integrableOn_id_Ioc (M.sizeLaw i) μr).integrable_indicator
          measurableSet_Ioc |>.congr huind_ae.symm
      have huind_val : ∫ u, u * ind u ∂(M.sizeLaw i) = intSize (M.sizeLaw i) μr := by
        rw [integral_congr_ae huind_ae, integral_indicator measurableSet_Ioc]; rfl
      have hpt : ∀ u, μr * (y u - ind u) ≤ u * (y u - ind u) := fun u ↦ by
        by_cases hle : u ≤ μr
        · have h1 : ind u = 1 := Set.indicator_of_mem (Set.mem_Iic.mpr hle) _
          have hy1 : y u - ind u ≤ 0 := by linarith [(hy_bd u).2]
          nlinarith
        · have h0 : ind u = 0 := Set.indicator_of_notMem (mt Set.mem_Iic.mp hle) _
          have hy0 : 0 ≤ y u - ind u := by linarith [(hy_bd u).1]
          nlinarith
      have hintL : Integrable (fun u ↦ μr * (y u - ind u)) (M.sizeLaw i) :=
        ((hy_mem_int.const_mul μr).sub (hind_int.const_mul μr)).congr (ae_of_all _ fun u ↦ by
          simp only [Pi.sub_apply]; ring)
      have hintR : Integrable (fun u ↦ u * (y u - ind u)) (M.sizeLaw i) :=
        (hy_int.sub huind_int).congr (ae_of_all _ fun u ↦ by simp only [Pi.sub_apply]; ring)
      have hmono := integral_mono hintL hintR hpt
      have heqL : ∫ u, μr * (y u - ind u) ∂(M.sizeLaw i) =
          μr * (∫ u, y u ∂(M.sizeLaw i) - ∫ u, ind u ∂(M.sizeLaw i)) := by
        rw [show (fun u ↦ μr * (y u - ind u)) = fun u ↦ μr * y u - μr * ind u from by ext u; ring,
          integral_sub (hy_mem_int.const_mul _) (hind_int.const_mul _),
          integral_const_mul, integral_const_mul, ← mul_sub]
      have heqR : ∫ u, u * (y u - ind u) ∂(M.sizeLaw i) =
          ∫ u, u * y u ∂(M.sizeLaw i) - ∫ u, u * ind u ∂(M.sizeLaw i) := by
        rw [show (fun u ↦ u * (y u - ind u)) = fun u ↦ u * y u - u * ind u from by ext u; ring,
          integral_sub hy_int huind_int]
      rw [heqL, heqR, huind_val] at hmono
      have hsub_le0 : μr * (∫ u, y u ∂(M.sizeLaw i) - ∫ u, ind u ∂(M.sizeLaw i)) ≤ 0 := by linarith
      linarith [nonpos_of_mul_nonpos_right hsub_le0 hμr_pos, hind_val]

/-- Closed-form expression for the optimal value `subLPVal M i cTilde rem` of the `i`-th
sub-LP when `cTilde` is nonnegative. -/
theorem subLPVal_eq_closedForm {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) {cTilde : Fin m → ℝ} (hc : ∀ j, 0 ≤ cTilde j) :
    subLPVal M i cTilde rem =
      (rem : ℝ) * M.p i * ∑ j : Fin m,
        (sortedReward M i j.1 - sortedReward M i (j.1 + 1)) *
          cdfExt (M.sizeLaw i) (subLPThreshold M i rem cTilde (j.1 + 1)) := by
  rw [← subLPObj_subLPOptSol_eq M i rem hc, subLPVal_def]
  have hgr : IsGreatest ((subLPObj M i rem) '' {x | IsSubLPFeasible M i cTilde rem x})
      (subLPObj M i rem (subLPOptSol M i rem cTilde)) := by
    refine ⟨⟨subLPOptSol M i rem cTilde, isSubLPFeasible_subLPOptSol M i rem hc, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [subLPObj_subLPOptSol_eq M i rem hc]
    by_cases hzero : M.p i = 0 ∨ rem = 0
    · rcases hzero with hp | rfl
      · simp [subLPObj_def, hp]
      · simp [subLPObj_def]
    · push Not at hzero
      rw [Set.mem_ofPred_eq, isSubLPFeasible_iff] at hx
      rw [subLPObj_def]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg rem) (M.p_nonneg i))
      let y : Fin m → ℝ → ℝ := fun k u ↦ ∑ s ∈ Finset.Iic k, x (subLPOrder M i s) u
      have hy_meas : ∀ k : Fin m, Measurable (y k) := fun k ↦
        Finset.measurable_sum _ fun s _ ↦ hx.1 (subLPOrder M i s)
      have hy_bd : ∀ k : Fin m, ∀ u, 0 ≤ y k u ∧ y k u ≤ 1 := fun k u ↦
        ⟨Finset.sum_nonneg fun s _ ↦ (hx.2.2.1 u _).1,
          (Finset.sum_le_univ_sum_of_nonneg fun s ↦ (hx.2.2.1 u _).1).trans
            ((Equiv.sum_comp (subLPOrder M i) (fun j ↦ x j u)).trans_le (hx.2.2.2.1 u))⟩
      have hy_int : ∀ k : Fin m, Integrable (fun u ↦ u * y k u) (M.sizeLaw i) := fun k ↦ by
        simp only [y, Finset.mul_sum]
        exact integrable_finsetSum _ fun s _ ↦ hx.2.1 (subLPOrder M i s) hzero.1 hzero.2
      have hcap_y : ∀ k : Fin m,
          (rem : ℝ) * M.p i * ∫ u, u * y k u ∂(M.sizeLaw i) ≤
            ∑ s : Fin m, if s.1 < k.1 + 1 then
              cTilde (subLPOrder M i s) / M.b i (subLPOrder M i s) else 0 := fun k ↦ by
        have heq : (fun u ↦ u * y k u) =
            fun u ↦ ∑ s ∈ Finset.Iic k, u * x (subLPOrder M i s) u := by
          ext u; simp [y, Finset.mul_sum]
        rw [heq, integral_finsetSum _ fun s _ ↦ hx.2.1 (subLPOrder M i s) hzero.1 hzero.2,
          Finset.mul_sum]
        calc
          ∑ s ∈ Finset.Iic k, (rem : ℝ) * M.p i * ∫ u, u * x (subLPOrder M i s) u ∂(M.sizeLaw i)
            ≤ ∑ s ∈ Finset.Iic k, cTilde (subLPOrder M i s) / M.b i (subLPOrder M i s) :=
              Finset.sum_le_sum fun s _ ↦ (le_div_iff₀ (M.b_pos i _)).mpr
                (by linarith [hx.2.2.2.2 (subLPOrder M i s)])
          _ = _ := by
              rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext s; rw [Finset.mem_filter, Finset.mem_Iic, Fin.le_def]; simp
      have heq_obj : (fun u ↦ ∑ j : Fin m, M.r i j * x j u) =
          fun u ↦ ∑ k : Fin m, (sortedReward M i k.1 - sortedReward M i (k.1 + 1)) * y k u := by
        ext u; rw [← (Equiv.sum_comp (subLPOrder M i) fun j ↦ M.r i j * x j u)]
        have heq1 : ∑ k : Fin m, M.r i (subLPOrder M i k) * x (subLPOrder M i k) u =
            ∑ k : Fin m, sortedReward M i k.1 * x (subLPOrder M i k) u :=
          Finset.sum_congr rfl fun k _ ↦ by rw [sortedReward_lt M i k.isLt, Fin.eta]
        rw [heq1]
        exact abel_sum_prefix (sortedReward M i) (sortedReward_m M i)
          (fun s ↦ x (subLPOrder M i s) u)
      have hint_y : ∀ k ∈ (Finset.univ : Finset (Fin m)),
          Integrable (fun u ↦ (sortedReward M i k.1 - sortedReward M i (k.1 + 1)) * y k u)
            (M.sizeLaw i) := fun k _ ↦ by
        refine Integrable.of_bound (measurable_const.mul (hy_meas k)).aestronglyMeasurable
          (sortedReward M i k.1 - sortedReward M i (k.1 + 1)) (ae_of_all _ fun u ↦ ?_)
        have hr0 := sortedReward_sub_succ_nonneg M i k.1
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr0 (hy_bd k u).1)]
        exact mul_le_of_le_one_right hr0 (hy_bd k u).2
      rw [heq_obj, integral_finsetSum _ hint_y]
      refine Finset.sum_le_sum fun k _ ↦ ?_; rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (neyman_pearson_prefix_bound M hzero.1 hzero.2 hc (hy_meas k)
        (hy_bd k) (hy_int k) k (hcap_y k)) (sortedReward_sub_succ_nonneg M i k.1)
  exact hgr.csSup_eq

/-- `subLPOptSol` attains `subLPVal M i cTilde rem` whenever `cTilde` is nonnegative. -/
theorem subLPVal_eq_subLPObj_subLPOptSol {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) {cTilde : Fin m → ℝ} (hc : ∀ j, 0 ≤ cTilde j) :
    subLPVal M i cTilde rem = subLPObj M i rem (subLPOptSol M i rem cTilde) := by
  rw [subLPVal_eq_closedForm M i rem hc, subLPObj_subLPOptSol_eq M i rem hc]

/-- For `rem = 0`, `subLPVal M i cTilde 0 = 0` when `cTilde` is nonnegative. -/
@[simp]
theorem subLPVal_zero_rem {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    {cTilde : Fin m → ℝ} (hc : ∀ j, 0 ≤ cTilde j) : subLPVal M i cTilde 0 = 0 := by
  rw [subLPVal_eq_closedForm M i 0 hc]; simp

/-- When `M.p i = 0`, `subLPVal M i cTilde rem = 0` when `cTilde` is nonnegative. -/
theorem subLPVal_of_p_eq_zero {m n : ℕ} (M : FiniteRewardModel m n) {i : Fin n}
    (hp : M.p i = 0) (rem : ℕ) {cTilde : Fin m → ℝ} (hc : ∀ j, 0 ≤ cTilde j) :
    subLPVal M i cTilde rem = 0 := by
  rw [subLPVal_eq_closedForm M i rem hc, hp]; simp

/-- Continuity of `cTilde ↦ subLPVal M i cTilde rem` on the nonnegative orthant. -/
theorem continuousOn_subLPVal {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (rem : ℕ) :
    ContinuousOn (fun cTilde : Fin m → ℝ ↦ subLPVal M i cTilde rem)
      {cTilde : Fin m → ℝ | ∀ j, 0 ≤ cTilde j} := by
  let S : Set (Fin m → ℝ) := {cTilde | ∀ j, 0 ≤ cTilde j}
  by_cases hzero : M.p i = 0 ∨ rem = 0
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun cTilde hc ↦ ?_
    rcases hzero with hp | rfl
    · exact subLPVal_of_p_eq_zero M hp rem hc
    · exact subLPVal_zero_rem M i hc
  · push Not at hzero
    let F : (Fin m → ℝ) → ℝ := fun cTilde ↦ (rem : ℝ) * M.p i * ∑ j : Fin m,
      (sortedReward M i j.1 - sortedReward M i (j.1 + 1)) *
        cdfExt (M.sizeLaw i) (thresholdFun (M.sizeLaw i)
          (subLPCapTarget M i rem cTilde (j.1 + 1)))
    have hF_cont : ContinuousOn F S := ContinuousOn.mul continuousOn_const
      (continuousOn_finsetSum _ fun j _ ↦ ContinuousOn.mul continuousOn_const
        ((continuousOn_cdfExt_thresholdFun (M.sizeLaw i) (M.cdf_continuous i)).comp
          (continuous_subLPCapTarget M i rem (j.1 + 1)).continuousOn
          fun cTilde hc ↦ subLPCapTarget_nonneg M i rem hc (j.1 + 1)))
    refine hF_cont.congr fun cTilde hc ↦ ?_
    rw [subLPVal_eq_closedForm M i rem hc]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [subLPThreshold_eq_thresholdFun M hzero.1 hzero.2 cTilde (Nat.succ_ne_zero j.1)]

/-! ### Capacity-split decomposition of `lpUBVal` -/

/-- Feasibility of a capacity split `cTilde : Fin n → Fin m → ℝ` across request types relative
to resource capacities `c`. -/
def IsCapSplit {m n : ℕ} (c : Fin m → ℝ) (cTilde : Fin n → Fin m → ℝ) : Prop :=
  (∀ i j, 0 ≤ cTilde i j) ∧ (∀ j, ∑ i, cTilde i j ≤ c j)

/-- Characterization of `IsCapSplit`. -/
theorem isCapSplit_iff {m n : ℕ} (c : Fin m → ℝ) (cTilde : Fin n → Fin m → ℝ) :
    IsCapSplit c cTilde ↔ (∀ i j, 0 ≤ cTilde i j) ∧ (∀ j, ∑ i, cTilde i j ≤ c j) := (Iff.rfl)

/-- The zero split is feasible whenever capacities `c` are nonnegative. -/
theorem isCapSplit_zero {m n : ℕ} {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j) :
    IsCapSplit c (fun (_ : Fin n) (_ : Fin m) ↦ 0) :=
  ⟨fun _ _ ↦ le_rfl, fun j ↦ by simpa using hc j⟩

/-- The set of feasible capacity splits `{cTilde | IsCapSplit c cTilde}` is compact. -/
theorem isCompact_isCapSplit {m n : ℕ} (c : Fin m → ℝ) :
    IsCompact {cTilde : Fin n → Fin m → ℝ | IsCapSplit c cTilde} := by
  let B : Set (Fin n → Fin m → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun j ↦ Set.Icc (0 : ℝ) (c j)
  have hB_compact : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {cTilde : Fin n → Fin m → ℝ | IsCapSplit c cTilde} ⊆ B := by
    intro cTilde hsplit i _ j _
    rw [Set.mem_ofPred_eq, isCapSplit_iff] at hsplit
    exact ⟨hsplit.1 i j, (Finset.single_le_sum (fun i' _ ↦ hsplit.1 i' j)
      (Finset.mem_univ i)).trans (hsplit.2 j)⟩
  have hcoord : ∀ i j, Continuous (fun cTilde : Fin n → Fin m → ℝ ↦ cTilde i j) := fun i j ↦
    (continuous_apply j).comp (continuous_apply (ι := Fin n) i)
  have hclosed : IsClosed {cTilde : Fin n → Fin m → ℝ | IsCapSplit c cTilde} := by
    have heq : {cTilde : Fin n → Fin m → ℝ | IsCapSplit c cTilde} =
        (⋂ i : Fin n, ⋂ j : Fin m, {cTilde | 0 ≤ cTilde i j}) ∩
          (⋂ j : Fin m, {cTilde | ∑ i : Fin n, cTilde i j ≤ c j}) := by
      ext cTilde; simp [IsCapSplit]
    rw [heq]
    exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (hcoord i j)).inter
      (isClosed_iInter fun j ↦ isClosed_le (continuous_finsetSum _ fun i _ ↦ hcoord i j)
        continuous_const)
  exact hB_compact.of_isClosed_subset hclosed hsub

private theorem exists_max_capSplit {m n : ℕ} (M : FiniteRewardModel m n) (c : Fin m → ℝ)
    (hc : ∀ j, 0 ≤ c j) (T : ℕ) :
    ∃ cMax : Fin n → Fin m → ℝ, IsCapSplit c cMax ∧
      ∀ cTilde, IsCapSplit c cTilde →
        ∑ i, subLPVal M i (cTilde i) T ≤ ∑ i, subLPVal M i (cMax i) T := by
  have hsplit_cont : ContinuousOn
      (fun cTilde : Fin n → Fin m → ℝ ↦ ∑ i, subLPVal M i (cTilde i) T)
      {cTilde | IsCapSplit c cTilde} :=
    continuousOn_finsetSum _ fun i _ ↦ (continuousOn_subLPVal M i T).comp
      (continuous_apply i).continuousOn fun _ hsplit j ↦ ((isCapSplit_iff _ _).mp hsplit).1 i j
  obtain ⟨cMax, hcMax_mem, hcMax_isMax⟩ :=
    (isCompact_isCapSplit c).exists_isMaxOn ⟨_, isCapSplit_zero hc⟩ hsplit_cont
  exact ⟨cMax, hcMax_mem, fun cTilde hcTilde ↦ hcMax_isMax hcTilde⟩

/-- Equivalence between `lpUBVal M c T` and the supremum of summed sub-LP values over all
feasible capacity splits. -/
theorem lpUBVal_eq_sSup_sum_subLPVal {m n : ℕ} (M : FiniteRewardModel m n) (c : Fin m → ℝ)
    (hc : ∀ j, 0 ≤ c j) (T : ℕ) :
    lpUBVal M c T =
      sSup ((fun cTilde : Fin n → Fin m → ℝ ↦ ∑ i, subLPVal M i (cTilde i) T) ''
        {cTilde | IsCapSplit c cTilde}) := by
  let S : Set ℝ :=
    (fun cTilde : Fin n → Fin m → ℝ ↦ ∑ i, subLPVal M i (cTilde i) T) ''
      {cTilde | IsCapSplit c cTilde}
  obtain ⟨cMax, _, hcMax⟩ := exists_max_capSplit M c hc T
  have hS_bdd : BddAbove S := ⟨∑ i, subLPVal M i (cMax i) T, by
    rintro _ ⟨cTilde, hcTilde, rfl⟩; exact hcMax cTilde hcTilde⟩
  have hS_ne : S.Nonempty := ⟨_, ⟨fun _ _ ↦ 0, isCapSplit_zero hc, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · rw [lpUBVal_def]; refine csSup_le ⟨_, ⟨_, isLPUBFeasible_zero M hc T, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩; rw [Set.mem_ofPred_eq, isLPUBFeasible_iff] at hx
    let cHat : Fin n → Fin m → ℝ := fun i j ↦
      (T : ℝ) * M.p i * M.b i j * ∫ u, u * x i j u ∂(M.sizeLaw i)
    have hcHat_split : IsCapSplit c cHat := (isCapSplit_iff c cHat).mpr ⟨fun i j ↦ by
      have hint_nn : 0 ≤ ∫ u, u * x i j u ∂(M.sizeLaw i) := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [M.ae_size_pos i] with u hu; exact mul_nonneg hu.le (hx.2.2.1 i u j).1
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg T) (M.p_nonneg i))
        (M.b_pos i j).le) hint_nn, fun j ↦ by
      calc
        ∑ i : Fin n, cHat i j
          = (T : ℝ) * ∑ i : Fin n, M.p i * M.b i j * ∫ u, u * x i j u ∂(M.sizeLaw i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [cHat]; ring
        _ ≤ c j := hx.2.2.2.2 j⟩
    have hx_sub : ∀ i : Fin n, IsSubLPFeasible M i (cHat i) T (x i) := fun i ↦
      (isSubLPFeasible_iff M i (cHat i) T (x i)).mpr
        ⟨hx.1 i, hx.2.1 i, hx.2.2.1 i, hx.2.2.2.1 i, fun _ ↦ le_rfl⟩
    calc
      lpUBObj M T x = ∑ i : Fin n, subLPObj M i T (x i) := by
          rw [lpUBObj_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [subLPObj_def, mul_assoc]
      _ ≤ ∑ i : Fin n, subLPVal M i (cHat i) T :=
          Finset.sum_le_sum fun i _ ↦ subLPObj_le_subLPVal M (hx_sub i)
      _ ≤ sSup S := le_csSup hS_bdd ⟨cHat, hcHat_split, rfl⟩
  · refine csSup_le hS_ne ?_
    rintro _ ⟨cTilde, hcTilde, rfl⟩; have hcTilde' := (isCapSplit_iff c cTilde).mp hcTilde
    let xOpt : Fin n → Fin m → ℝ → ℝ := fun i ↦ subLPOptSol M i T (cTilde i)
    have hx_sub' : ∀ i, (∀ j, Measurable (xOpt i j)) ∧
        (∀ j, M.p i ≠ 0 → T ≠ 0 → Integrable (fun u ↦ u * xOpt i j u) (M.sizeLaw i)) ∧
        (∀ u j, 0 ≤ xOpt i j u ∧ xOpt i j u ≤ 1) ∧ (∀ u, ∑ j, xOpt i j u ≤ 1) ∧
        (∀ j, (T : ℝ) * M.p i * M.b i j * ∫ u, u * xOpt i j u ∂(M.sizeLaw i) ≤ cTilde i j) :=
      fun i ↦ (isSubLPFeasible_iff M i (cTilde i) T (xOpt i)).mp
        (isSubLPFeasible_subLPOptSol M i T (hcTilde'.1 i))
    have hx_feas : IsLPUBFeasible M c T xOpt := (isLPUBFeasible_iff M c T xOpt).mpr
      ⟨fun i ↦ (hx_sub' i).1, fun i ↦ (hx_sub' i).2.1, fun i ↦ (hx_sub' i).2.2.1,
        fun i ↦ (hx_sub' i).2.2.2.1, fun j ↦ by
        calc
          (T : ℝ) * ∑ i : Fin n, M.p i * M.b i j * ∫ u, u * xOpt i j u ∂(M.sizeLaw i)
            = ∑ i : Fin n, (T : ℝ) * M.p i * M.b i j * ∫ u, u * xOpt i j u ∂(M.sizeLaw i) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
          _ ≤ ∑ i : Fin n, cTilde i j := Finset.sum_le_sum fun i _ ↦ (hx_sub' i).2.2.2.2 j
          _ ≤ c j := hcTilde'.2 j⟩
    calc
      ∑ i : Fin n, subLPVal M i (cTilde i) T = ∑ i : Fin n, subLPObj M i T (xOpt i) :=
        Finset.sum_congr rfl fun i _ ↦ subLPVal_eq_subLPObj_subLPOptSol M i T (hcTilde'.1 i)
      _ = lpUBObj M T xOpt := by
        rw [lpUBObj_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [subLPObj_def, mul_assoc]
      _ ≤ lpUBVal M c T := lpUBObj_le_lpUBVal M hx_feas

/-- Existence of an optimal capacity split attaining `lpUBVal M c T`. -/
theorem exists_isCapSplit_optimal {m n : ℕ} (M : FiniteRewardModel m n) (c : Fin m → ℝ)
    (hc : ∀ j, 0 ≤ c j) (T : ℕ) :
    ∃ cStar : Fin n → Fin m → ℝ,
      IsCapSplit c cStar ∧ ∑ i, subLPVal M i (cStar i) T = lpUBVal M c T := by
  obtain ⟨cStar, hcStar_mem, hcStar_max⟩ := exists_max_capSplit M c hc T
  refine ⟨cStar, hcStar_mem, ?_⟩; rw [lpUBVal_eq_sSup_sum_subLPVal M c hc T]
  have hgr : IsGreatest ((fun cTilde : Fin n → Fin m → ℝ ↦ ∑ i, subLPVal M i (cTilde i) T) ''
      {cTilde | IsCapSplit c cTilde}) (∑ i, subLPVal M i (cStar i) T) :=
    ⟨⟨cStar, hcStar_mem, rfl⟩, fun _ ⟨cTilde, hcTilde, hEq⟩ ↦ hEq ▸ hcStar_max cTilde hcTilde⟩
  exact hgr.csSup_eq.symm

end Papers.arxiv_2012_07933

end
