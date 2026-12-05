module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Gallo, G. Iacobelli, G. Ost, D.Y.
   Takahashi, "Self-Switching Markov Chains: Emerging dominance phenomena", arXiv:2010.13279,
   https://arxiv.org/abs/2010.13279, DOI: https://doi.org/10.1016/j.spa.2021.10.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_13279.AlternatingWellsLimit
public import Papers.arxiv_2010_13279.SingleWellDominance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# Alternating-Wells Metastability and Boundary Counterexamples

Formalizes Theorem 7 (`\label{th:meta_aw}`, Section 3.5) of Gallo, Iacobelli, Ost, and Takahashi,
*Self-Switching Markov Chains: emerging dominance phenomena* (`arXiv:2010.13279v2`, SPA 2022),
proving metastability of the alternating-wells SSERW for `θ ∈ (0, 1) \ {1 / 2}` under standard
Lean axioms, plus compiling counterexamples for three local discrepancies in Section 3.5 and the
Appendix:

* `Papers.arxiv_2010_13279.aw_isMetastableState`: metastability for `0 < θ < 1 / 2` (from
  `x₁ = N + 1` via Foster–Lyapunov drift on `{-2(N + 1), N + 1, 2(N + 1)}`, transferred to `0`
  via Gambler's-ruin hitting probabilities and strong Markov decomposition) and `1 / 2 < θ < 1`
  (via box reflection `x ↦ -x`).
* `Papers.arxiv_2010_13279.erratum_aw_monotone_N1`,
  `Papers.arxiv_2010_13279.erratum_aw_claim_bound`,
  `Papers.arxiv_2010_13279.erratum_aw_endpoint_not_metastable`.

## Source correspondence

* Section 3.5 (`\label{th:meta_aw}`) and Appendix (`\label{sec:proofs_unpredict}`,
  `\label{app:lemmas}`) in `SSCM_Revised_version.tex` (`arXiv:2010.13279v2`).
-/

public section

namespace Papers.arxiv_2010_13279

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval

/-! ### Reflection Symmetry on `sserwBox (2 * N)` -/

section ReflectionSymmetry

private def negBox (M : ℕ) (x : sserwBox M) : sserwBox M :=
  ⟨-(x : ℤ), ⟨by have := x.2.2; omega, by have := x.2.1; omega⟩⟩

private lemma negBox_coe (M : ℕ) (x : sserwBox M) : (negBox M x : ℤ) = -(x : ℤ) := rfl

private lemma negBox_origin (M : ℕ) : negBox M (sserwOrigin M) = sserwOrigin M := by
  ext; simp [negBox]

private lemma mem_sserwBoundary_negBox {M : ℕ} {x : sserwBox M} :
    negBox M x ∈ sserwBoundary M ↔ x ∈ sserwBoundary M := by
  simp only [mem_sserwBoundary_iff, negBox_coe]; omega

private lemma negBox_sserwStepRight {M : ℕ} (hM : 1 ≤ M) (x : sserwBox M) :
    negBox M (sserwStepRight hM x) = sserwStepLeft hM (negBox M x) := by
  ext; rw [negBox_coe]; obtain ⟨hx_lo, hx_hi⟩ := x.2
  by_cases hx : (x : ℤ) = (M : ℤ)
  · rw [coe_sserwStepRight_top hM hx, coe_sserwStepLeft_bot hM (by rw [negBox_coe, hx])]; ring
  · rw [coe_sserwStepRight_of_lt hM (lt_of_le_of_ne hx_hi hx),
      coe_sserwStepLeft_of_gt hM (by rw [negBox_coe]; omega), negBox_coe]; ring

private lemma negBox_sserwStepLeft {M : ℕ} (hM : 1 ≤ M) (x : sserwBox M) :
    negBox M (sserwStepLeft hM x) = sserwStepRight hM (negBox M x) := by
  ext; rw [negBox_coe]; obtain ⟨hx_lo, hx_hi⟩ := x.2
  by_cases hx : (x : ℤ) = -(M : ℤ)
  · rw [coe_sserwStepLeft_bot hM hx,
      coe_sserwStepRight_top hM (by rw [negBox_coe, hx]; ring)]; ring
  · rw [coe_sserwStepLeft_of_gt hM (lt_of_le_of_ne hx_lo (Ne.symm hx)),
      coe_sserwStepRight_of_lt hM (by rw [negBox_coe]; omega), negBox_coe]; ring

private lemma alternatingWellsRightProb_neg (N : ℕ) (x : ℤ) (θ : unitInterval) :
    unitInterval.symm (alternatingWellsRightProb N x θ) =
      alternatingWellsRightProb N (-x) (unitInterval.symm θ) := by
  by_cases hx : -(N : ℤ) ≤ x ∧ x ≤ (N : ℤ)
  · rw [alternatingWellsRightProb_of_mem N hx,
      alternatingWellsRightProb_of_mem N ⟨by omega, by omega⟩, unitInterval.symm_symm]
  · rw [alternatingWellsRightProb_of_notMem N hx,
      alternatingWellsRightProb_of_notMem N (by omega)]

private lemma aw_markovChainLaw_map_negBox {N : ℕ} (hN : 1 ≤ N) (θ : unitInterval) :
    (markovChainLaw (Measure.dirac (sserwOrigin (2 * N)))
        (envKernel (alternatingWellsKernel hN) θ)).map (fun ω k ↦ negBox (2 * N) (ω k)) =
      markovChainLaw (Measure.dirac (sserwOrigin (2 * N)))
        (envKernel (alternatingWellsKernel hN) (unitInterval.symm θ)) := by
  have h2N : 1 ≤ 2 * N := by omega
  have hmap : ∀ x, (envKernel (alternatingWellsKernel hN) θ x).map (negBox (2 * N)) =
      envKernel (alternatingWellsKernel hN) (unitInterval.symm θ) (negBox (2 * N) x) := fun x ↦ by
    rw [envKernel_apply, alternatingWellsKernel_apply, envKernel_apply,
      alternatingWellsKernel_apply, map_bernoulliMeasure, negBox_sserwStepRight h2N x,
      negBox_sserwStepLeft h2N x, bernoulliMeasure_swap_eq, alternatingWellsRightProb_neg,
      negBox_coe]
  simpa only [Measure.map_dirac' Measurable.of_discrete, negBox_origin] using
    Measure.markovChainLaw_map_comp (Measure.dirac (sserwOrigin (2 * N)))
      (envKernel (alternatingWellsKernel hN) θ)
      (envKernel (alternatingWellsKernel hN) (unitInterval.symm θ)) Measurable.of_discrete hmap

private lemma hittingAfter_negBox (N : ℕ) (ω : ℕ → sserwBox (2 * N)) :
    hittingAfter (fun k w ↦ w k) (sserwBoundary (2 * N)) 0 (fun k ↦ negBox (2 * N) (ω k)) =
      hittingAfter (fun k w ↦ w k) (sserwBoundary (2 * N)) 0 ω := by
  apply WithTop.eq_of_forall_le_coe_iff; intro m
  rw [hittingAfter_le_iff (i := m), hittingAfter_le_iff (i := m)]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ mem_sserwBoundary_negBox

private lemma aw_isMetastableState_of_symm {θ : unitInterval}
    (h : IsMetastableState (fun N ↦ alternatingWellsKernel (Nat.succ_le_succ (Nat.zero_le N)))
      (fun N ↦ sserwOrigin (2 * (N + 1))) (fun N ↦ sserwBoundary (2 * (N + 1)))
      (unitInterval.symm θ)) :
    IsMetastableState (fun N ↦ alternatingWellsKernel (Nat.succ_le_succ (Nat.zero_le N)))
      (fun N ↦ sserwOrigin (2 * (N + 1))) (fun N ↦ sserwBoundary (2 * (N + 1))) θ := by
  rw [isMetastableState_iff, Kernel.isMetastableSeq_iff] at h ⊢
  intro t ht; refine (h t ht).congr' (.of_forall fun N ↦ ?_)
  dsimp only
  let hM : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
  have hmap_m : Measurable fun (ω : ℕ → sserwBox (2 * (N + 1))) (k : ℕ) ↦
      negBox (2 * (N + 1)) (ω k) := by fun_prop
  have hmean : (envKernel (alternatingWellsKernel hM) (unitInterval.symm θ)).meanSetHittingTime
        (sserwBoundary (2 * (N + 1))) (sserwOrigin (2 * (N + 1))) =
      (envKernel (alternatingWellsKernel hM) θ).meanSetHittingTime
        (sserwBoundary (2 * (N + 1))) (sserwOrigin (2 * (N + 1))) := by
    rw [Kernel.meanSetHittingTime_def, Kernel.meanSetHittingTime_def,
      ← aw_markovChainLaw_map_negBox hM θ, lintegral_map
        (measurable_toENNReal_hittingAfter_zero MeasurableSet.of_discrete) hmap_m]
    exact lintegral_congr fun ω ↦ congrArg ENat.toENNReal (hittingAfter_negBox (N + 1) ω)
  let E : Set (ℕ → sserwBox (2 * (N + 1))) :=
    {ω | ENNReal.ofReal (t * ((envKernel (alternatingWellsKernel hM) θ).meanSetHittingTime
      (sserwBoundary (2 * (N + 1))) (sserwOrigin (2 * (N + 1)))).toReal) <
      ENat.toENNReal (hittingAfter (fun k w ↦ w k) (sserwBoundary (2 * (N + 1))) 0 ω)}
  have hEm : MeasurableSet E :=
    (measurableSet_Ioi : MeasurableSet (Ioi _)).preimage
      (measurable_toENNReal_hittingAfter_zero MeasurableSet.of_discrete)
  have hpre : (fun (ω : ℕ → sserwBox (2 * (N + 1))) (k : ℕ) ↦ negBox (2 * (N + 1)) (ω k)) ⁻¹' E =
      E := by
    ext ω; simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, hittingAfter_negBox]
  have hset_eq : {ω | ENNReal.ofReal (t * ((envKernel (alternatingWellsKernel hM)
      (unitInterval.symm θ)).meanSetHittingTime (sserwBoundary (2 * (N + 1)))
      (sserwOrigin (2 * (N + 1)))).toReal) <
      ENat.toENNReal (hittingAfter (fun k w ↦ w k) (sserwBoundary (2 * (N + 1))) 0 ω)} = E := by
    ext ω; simp only [E, Set.mem_ofPred_eq, hmean]
  change (markovChainLaw (Measure.dirac (sserwOrigin (2 * (N + 1))))
      (envKernel (alternatingWellsKernel hM) (unitInterval.symm θ))).real
      {ω | ENNReal.ofReal (t * ((envKernel (alternatingWellsKernel hM)
        (unitInterval.symm θ)).meanSetHittingTime (sserwBoundary (2 * (N + 1)))
        (sserwOrigin (2 * (N + 1)))).toReal) <
        ENat.toENNReal (hittingAfter (fun k w ↦ w k) (sserwBoundary (2 * (N + 1))) 0 ω)} =
    (markovChainLaw (Measure.dirac (sserwOrigin (2 * (N + 1))))
      (envKernel (alternatingWellsKernel hM) θ)).real E
  rw [hset_eq]
  rw [measureReal_def, measureReal_def, ← aw_markovChainLaw_map_negBox hM θ,
    Measure.map_apply hmap_m hEm, hpre]

end ReflectionSymmetry

/-! ### Step A: Metastability Starting from the Right Well `x₁ = N + 1` (`0 < θ < 1 / 2`) -/

section RightWellMetastability

private def awRightWell (M : ℕ) : sserwBox (2 * M) := ⟨(M : ℤ), ⟨by omega, by omega⟩⟩

private lemma coe_awRightWell (M : ℕ) : ((awRightWell M : sserwBox (2 * M)) : ℤ) = (M : ℤ) := rfl

private lemma awRightWell_notMem_sserwBoundary {M : ℕ} (hM : 1 ≤ M) :
    awRightWell M ∉ sserwBoundary (2 * M) := by
  simp only [mem_sserwBoundary_iff, coe_awRightWell]; omega

private noncomputable def awMetaLyapunov (M : ℕ) (θ : unitInterval) (x : ℤ) : ℝ :=
  if x = -(2 * (M : ℤ)) ∨ x = (M : ℤ) ∨ x = 2 * (M : ℤ) then 0
  else (if x ≤ -(M : ℤ) then 3 * (M : ℝ) + x else if x < (M : ℤ) then (M : ℝ) - x
    else x - (M : ℝ)) / (1 - 2 * (θ : ℝ))

private lemma awMetaLyapunov_nonneg {M : ℕ} {θ : unitInterval} (hθ : (θ : ℝ) < 1 / 2)
    {x : ℤ} (hx_lo : -(2 * (M : ℤ)) ≤ x) : 0 ≤ awMetaLyapunov M θ x := by
  have hd : 0 < 1 - 2 * (θ : ℝ) := by linarith
  dsimp only [awMetaLyapunov]; split_ifs with _ _ h2
  · exact le_rfl
  · exact div_nonneg (by linarith [show -(2 * (M : ℝ)) ≤ x by exact_mod_cast hx_lo]) hd.le
  · exact div_nonneg (by linarith [show (x : ℝ) < M by exact_mod_cast h2]) hd.le
  · exact div_nonneg (by linarith [show (M : ℝ) ≤ x by exact_mod_cast not_lt.mp h2]) hd.le

private lemma awMetaLyapunov_le {M : ℕ} {θ : unitInterval} (hθ : (θ : ℝ) < 1 / 2)
    {x : ℤ} (hx_hi : x ≤ 2 * (M : ℤ)) :
    awMetaLyapunov M θ x ≤ 2 * (M : ℝ) / (1 - 2 * (θ : ℝ)) := by
  have hd : 0 < 1 - 2 * (θ : ℝ) := by linarith
  dsimp only [awMetaLyapunov]; split_ifs with _ h1 _
  · exact div_nonneg (by positivity) hd.le
  · exact div_le_div_of_nonneg_right
      (by linarith [show (x : ℝ) ≤ -(M : ℝ) by exact_mod_cast h1]) hd.le
  · exact div_le_div_of_nonneg_right
      (by linarith [show -(M : ℝ) < x by exact_mod_cast not_le.mp h1]) hd.le
  · exact div_le_div_of_nonneg_right (by linarith [
      (show (x : ℝ) ≤ 2 * (M : ℝ) by exact_mod_cast hx_hi),
      (show (0 : ℝ) ≤ (M : ℝ) by positivity)]) hd.le

private lemma awMetaLyapunov_le_I1 {M : ℕ} {θ : unitInterval} (hθ : (θ : ℝ) < 1 / 2)
    {z : ℤ} (h1 : -(2 * (M : ℤ)) ≤ z) (h2 : z ≤ -(M : ℤ)) :
    awMetaLyapunov M θ z ≤ (3 * (M : ℝ) + z) / (1 - 2 * (θ : ℝ)) := by
  dsimp only [awMetaLyapunov]; split_ifs <;> try omega
  · exact div_nonneg (by linarith [show -(2 * (M : ℝ)) ≤ z by exact_mod_cast h1]) (by linarith)
  · exact le_rfl

private lemma awMetaLyapunov_le_I2 {M : ℕ} {θ : unitInterval} (hθ : (θ : ℝ) < 1 / 2)
    {z : ℤ} (h1 : -(M : ℤ) ≤ z) (h2 : z ≤ (M : ℤ)) :
    awMetaLyapunov M θ z ≤ ((M : ℝ) - z) / (1 - 2 * (θ : ℝ)) := by
  dsimp only [awMetaLyapunov]; split_ifs with _ hz1 <;> try omega
  · exact div_nonneg (by linarith [show (z : ℝ) ≤ M by exact_mod_cast h2]) (by linarith)
  · rw [show (z : ℝ) = -M by exact_mod_cast le_antisymm hz1 h1]; exact le_of_eq (by ring)
  · exact le_rfl

private lemma awMetaLyapunov_le_I3 {M : ℕ} {θ : unitInterval} (hθ : (θ : ℝ) < 1 / 2)
    {z : ℤ} (h1 : (M : ℤ) ≤ z) :
    awMetaLyapunov M θ z ≤ ((z : ℝ) - M) / (1 - 2 * (θ : ℝ)) := by
  dsimp only [awMetaLyapunov]; split_ifs <;> try omega
  · exact div_nonneg (by linarith [show (M : ℝ) ≤ z by exact_mod_cast h1]) (by linarith)
  · exact le_rfl

private lemma awMetaLyapunov_step {M : ℕ} (hM : 1 ≤ M) {θ : unitInterval}
    (hθ : (θ : ℝ) < 1 / 2) {x : sserwBox (2 * M)}
    (hx : x ∉ sserwBoundary (2 * M) ∪ {awRightWell M}) :
    1 + ∫ z, awMetaLyapunov M θ (z : ℤ) ∂(envKernel (alternatingWellsKernel hM) θ x) ≤
      awMetaLyapunov M θ (x : ℤ) := by
  have hd : 0 < 1 - 2 * (θ : ℝ) := by linarith
  simp only [Set.mem_union, Set.mem_singleton_iff, mem_sserwBoundary_iff, Subtype.ext_iff,
    coe_awRightWell, not_or] at hx
  obtain ⟨⟨hx_bot, hx_top⟩, hx_M⟩ := hx
  have hx_lo : -(2 * (M : ℤ)) < (x : ℤ) := lt_of_le_of_ne x.2.1 (Ne.symm hx_bot)
  have hx_hi : (x : ℤ) < 2 * (M : ℤ) := lt_of_le_of_ne x.2.2 hx_top
  have h2M : 1 ≤ 2 * M := by omega
  rw [envKernel_apply, alternatingWellsKernel_apply, integral_bernoulliMeasure]
  simp only [smul_eq_mul, coe_sserwStepRight_of_lt h2M hx_hi, coe_sserwStepLeft_of_gt h2M hx_lo]
  have hnot_bar : ¬ ((x : ℤ) = -(2 * (M : ℤ)) ∨ (x : ℤ) = (M : ℤ) ∨ (x : ℤ) = 2 * (M : ℤ)) :=
    by omega
  have hstep_l : ∀ {a b c : ℝ}, a ≤ (c + 1) / (1 - 2 * (θ : ℝ)) →
      b ≤ (c - 1) / (1 - 2 * (θ : ℝ)) →
      1 + ((θ : ℝ) * a + (1 - (θ : ℝ)) * b) ≤ c / (1 - 2 * (θ : ℝ)) := fun {a b c} ha hb ↦ by
    have h1 : (θ : ℝ) * a + (1 - (θ : ℝ)) * b ≤ (θ : ℝ) * ((c + 1) / (1 - 2 * (θ : ℝ))) +
        (1 - (θ : ℝ)) * ((c - 1) / (1 - 2 * (θ : ℝ))) := by nlinarith [θ.2.1, θ.2.2]
    have h2 : 1 + ((θ : ℝ) * ((c + 1) / (1 - 2 * (θ : ℝ))) +
        (1 - (θ : ℝ)) * ((c - 1) / (1 - 2 * (θ : ℝ)))) = c / (1 - 2 * (θ : ℝ)) := by
      rw [mul_div_assoc', mul_div_assoc', ← add_div, one_add_div hd.ne']; congr 1; ring
    linarith
  rcases lt_trichotomy (x : ℤ) (-(M : ℤ)) with hx_lt | hx_eq | hx_gt
  · rw [alternatingWellsRightProb_of_notMem M (by omega),
      show awMetaLyapunov M θ (x : ℤ) = (3 * (M : ℝ) + (x : ℤ)) / (1 - 2 * (θ : ℝ)) by
        simp [awMetaLyapunov, hnot_bar, hx_lt.le]]
    exact hstep_l
      ((awMetaLyapunov_le_I1 hθ (by omega) (by omega)).trans_eq (by push_cast; ring))
      ((awMetaLyapunov_le_I1 hθ (by omega) (by omega)).trans_eq (by push_cast; ring))
  · rw [hx_eq, alternatingWellsRightProb_of_mem M ⟨by omega, by omega⟩, unitInterval.coe_symm_eq,
      show awMetaLyapunov M θ (-(M : ℤ)) = 2 * (M : ℝ) / (1 - 2 * (θ : ℝ)) by
        dsimp only [awMetaLyapunov]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega)]
        push_cast; congr 1; ring,
      show 1 - (1 - (θ : ℝ)) = (θ : ℝ) by ring]
    have hcalc : 1 + (2 * (M : ℝ) - 1) / (1 - 2 * (θ : ℝ)) ≤ 2 * (M : ℝ) / (1 - 2 * (θ : ℝ)) := by
      rw [one_add_div hd.ne']; exact div_le_div_of_nonneg_right (by linarith [θ.2.1]) hd.le
    have hR : awMetaLyapunov M θ (-(M : ℤ) + 1) ≤ (2 * (M : ℝ) - 1) / (1 - 2 * (θ : ℝ)) :=
      calc awMetaLyapunov M θ (-(M : ℤ) + 1)
          ≤ ((M : ℝ) - ((-(M : ℤ) + 1 : ℤ) : ℝ)) / (1 - 2 * (θ : ℝ)) :=
            awMetaLyapunov_le_I2 hθ (by omega) (by omega)
        _ = (2 * (M : ℝ) - 1) / (1 - 2 * (θ : ℝ)) := by push_cast; ring
    have hL : awMetaLyapunov M θ (-(M : ℤ) - 1) ≤ (2 * (M : ℝ) - 1) / (1 - 2 * (θ : ℝ)) :=
      calc awMetaLyapunov M θ (-(M : ℤ) - 1)
          ≤ (3 * (M : ℝ) + ((-(M : ℤ) - 1 : ℤ) : ℝ)) / (1 - 2 * (θ : ℝ)) :=
            awMetaLyapunov_le_I1 hθ (by omega) (by omega)
        _ = (2 * (M : ℝ) - 1) / (1 - 2 * (θ : ℝ)) := by push_cast; ring
    nlinarith [hR, hL, hcalc, θ.2.1, θ.2.2]
  · rcases lt_or_gt_of_ne hx_M with hx_mid | hx_right
    · rw [alternatingWellsRightProb_of_mem M ⟨hx_gt.le, hx_mid.le⟩, unitInterval.coe_symm_eq,
        show awMetaLyapunov M θ (x : ℤ) = ((M : ℝ) - (x : ℤ)) / (1 - 2 * (θ : ℝ)) by
          simp [awMetaLyapunov, hnot_bar, not_le.mpr hx_gt, hx_mid],
        show 1 - (1 - (θ : ℝ)) = (θ : ℝ) by ring, add_comm ((1 - (θ : ℝ)) * _)]
      exact hstep_l
        ((awMetaLyapunov_le_I2 hθ (by omega) (by omega)).trans_eq (by push_cast; ring))
        ((awMetaLyapunov_le_I2 hθ (by omega) (by omega)).trans_eq (by push_cast; ring))
    · rw [alternatingWellsRightProb_of_notMem M (by omega),
        show awMetaLyapunov M θ (x : ℤ) = ((x : ℤ) - (M : ℝ)) / (1 - 2 * (θ : ℝ)) by
          simp [awMetaLyapunov, hnot_bar, not_le.mpr (by omega : -(M : ℤ) < (x : ℤ)),
            not_lt.mpr hx_right.le]]
      exact hstep_l
        ((awMetaLyapunov_le_I3 hθ (by omega)).trans_eq (by push_cast; ring))
        ((awMetaLyapunov_le_I3 hθ (by omega)).trans_eq (by push_cast; ring))

private lemma aw_meanSetHittingTime_union_rightWell_ne_top {M : ℕ} (hM : 1 ≤ M)
    {θ : unitInterval} (hθ : (θ : ℝ) < 1 / 2) (x : sserwBox (2 * M)) :
    (envKernel (alternatingWellsKernel hM) θ).meanSetHittingTime
      (sserwBoundary (2 * M) ∪ {awRightWell M}) x ≠ ⊤ :=
  meanSetHittingTime_ne_top_of_superharmonic _
    (fun y ↦ awMetaLyapunov_nonneg hθ (by have := y.2.1; push_cast at this; omega))
    (fun _ hy ↦ awMetaLyapunov_step hM hθ hy) x

private lemma aw_toReal_meanSetHittingTime_union_rightWell_le {M : ℕ} (hM : 1 ≤ M)
    {θ : unitInterval} (hθ : (θ : ℝ) < 1 / 2) (x : sserwBox (2 * M)) :
    ((envKernel (alternatingWellsKernel hM) θ).meanSetHittingTime
      (sserwBoundary (2 * M) ∪ {awRightWell M}) x).toReal ≤
      2 * (M : ℝ) / (1 - 2 * (θ : ℝ)) :=
  (toReal_meanSetHittingTime_le_of_superharmonic _
    (fun y ↦ awMetaLyapunov_nonneg hθ (by have := y.2.1; push_cast at this; omega))
    (fun _ hy ↦ awMetaLyapunov_step hM hθ hy) x).trans
    (awMetaLyapunov_le hθ (by have := x.2.2; push_cast at this; omega))

private lemma pow_le_aw_rightWell_mean (N : ℕ) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (hθ : (θ : ℝ) < 1 / 2) :
    ((1 - (θ : ℝ)) / (θ : ℝ)) ^ N ≤ ((envKernel (alternatingWellsKernel
        (Nat.succ_le_succ (Nat.zero_le N))) θ).meanSetHittingTime
      (sserwBoundary (2 * (N + 1))) (awRightWell (N + 1))).toReal := by
  let hM : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
  have hle := ENNReal.toReal_mono (aw_meanSetHittingTime_ne_top hM hθ0 (by linarith) _)
    ((envKernel (alternatingWellsKernel hM) θ).meanSetHittingTime_anti (awRightWell (N + 1))
      (Set.subset_union_left (t := {sserwOrigin (2 * (N + 1))})))
  rw [aw_toReal_meanSetHittingTime_union_origin_of_pos hM hθ0 (by linarith)
    (by rw [coe_awRightWell]; omega)] at hle
  have horig : (⟨((awRightWell (N + 1) : sserwBox (2 * (N + 1))) : ℤ) - ((N + 1 : ℕ) : ℤ),
      ⟨by rw [coe_awRightWell]; omega, by rw [coe_awRightWell]; omega⟩⟩ : sserwBox (N + 1)) =
      sserwOrigin (N + 1) := by ext; simp [coe_awRightWell]
  rw [horig, ← meanSwitchingTime_apply, singleWell_meanSwitchingTime_eq_sum hM hθ0] at hle
  set r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
  have hr_nn : 0 ≤ r := zero_le_one.trans ((one_lt_div hθ0).mpr (by linarith)).le
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [pow_zero, Nat.cast_one, zero_add] at hle ⊢
    linarith [mul_nonneg zero_le_two (Finset.sum_nonneg fun (_ : ℕ) _ ↦
      Finset.sum_nonneg fun (j : ℕ) _ ↦ pow_nonneg hr_nn j :
        0 ≤ ∑ k ∈ Finset.Ico 1 (0 + 1), ∑ j ∈ Finset.Icc 1 k, r ^ j)]
  · have h1 := Finset.single_le_sum (fun j _ ↦ pow_nonneg hr_nn j)
      (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hN0, le_rfl⟩)
    have h2 := Finset.single_le_sum (f := fun k ↦ ∑ j ∈ Finset.Icc 1 k, r ^ j)
      (fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ pow_nonneg hr_nn j)
      (Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr hN0, Nat.lt_succ_self N⟩)
    linarith [Nat.cast_nonneg (α := ℝ) (N + 1), pow_nonneg hr_nn N]

private lemma aw_linear_div_rightWell_mean_tendsto {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (hθ : (θ : ℝ) < 1 / 2) :
    Tendsto (fun N : ℕ ↦ (2 * ((N + 1 : ℕ) : ℝ) / (1 - 2 * (θ : ℝ))) /
        ((envKernel (alternatingWellsKernel (Nat.succ_le_succ (Nat.zero_le N)))
          θ).meanSetHittingTime (sserwBoundary (2 * (N + 1))) (awRightWell (N + 1))).toReal)
      atTop (𝓝 0) := by
  have hd : 0 < 1 - 2 * (θ : ℝ) := by linarith
  set r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
  have hr1 : 1 < r := (one_lt_div hθ0).mpr (by linarith)
  have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) / r ^ N) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hr1
  have h2 := tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hr1) (a := (1 : ℝ))
  refine squeeze_zero
    (fun N ↦ div_nonneg (div_nonneg (by positivity) hd.le) ENNReal.toReal_nonneg) (fun N ↦ ?_)
    (by simpa only [add_zero, mul_zero] using (h1.add h2).const_mul (2 / (1 - 2 * (θ : ℝ))))
  have hdiv : ((N + 1 : ℕ) : ℝ) / ((envKernel (alternatingWellsKernel
        (Nat.succ_le_succ (Nat.zero_le N))) θ).meanSetHittingTime
      (sserwBoundary (2 * (N + 1))) (awRightWell (N + 1))).toReal ≤
      (N : ℝ) / r ^ N + 1 / r ^ N := by
    rw [← add_div]; simpa [Nat.cast_add, Nat.cast_one] using div_le_div_of_nonneg_left
      (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1) (pow_pos (zero_lt_one.trans hr1) N)
      (pow_le_aw_rightWell_mean N hθ0 hθ)
  calc (2 * ((N + 1 : ℕ) : ℝ) / (1 - 2 * (θ : ℝ))) / _
      = (2 / (1 - 2 * (θ : ℝ))) * (((N + 1 : ℕ) : ℝ) / _) := by ring
    _ ≤ (2 / (1 - 2 * (θ : ℝ))) * ((N : ℝ) / r ^ N + 1 / r ^ N) :=
        mul_le_mul_of_nonneg_left hdiv (div_nonneg zero_le_two hd.le)

private lemma aw_isMetastableSeq_rightWell {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (hθ : (θ : ℝ) < 1 / 2) :
    ProbabilityTheory.Kernel.IsMetastableSeq
      (fun N ↦ envKernel (alternatingWellsKernel (Nat.succ_le_succ (Nat.zero_le N))) θ)
      (fun N ↦ awRightWell (N + 1)) (fun N ↦ sserwBoundary (2 * (N + 1))) := by
  refine ProbabilityTheory.Kernel.isMetastableSeq_of_sup_meanSetHittingTime_div_tendsto_zero
    _ _ _ (fun N ↦ awRightWell_notMem_sserwBoundary (Nat.succ_le_succ (Nat.zero_le N)))
    (fun _ ↦ MeasurableSet.of_discrete) (fun _ ↦ MeasurableSet.of_discrete)
    (tendsto_atTop_mono (fun N ↦ pow_le_aw_rightWell_mean N hθ0 hθ)
      (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hθ0).mpr (by linarith))))
    (aw_linear_div_rightWell_mean_tendsto hθ0 hθ) (Eventually.of_forall fun N x _ ↦ ?_)
  let hM : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
  rw [← ENNReal.ofReal_toReal (aw_meanSetHittingTime_union_rightWell_ne_top hM hθ x)]
  exact ENNReal.ofReal_le_ofReal (aw_toReal_meanSetHittingTime_union_rightWell_le hM hθ x)

end RightWellMetastability

/-! ### Step B: Transfer from `x₁ = N + 1` to `x₀ = 0` (`0 < θ < 1 / 2`) -/

section OriginTransfer

private def awRightInterval (M : ℕ) : Set (sserwBox (2 * M)) := {y | (M : ℤ) ≤ (y : ℤ)}
private def awLeftInterval (M : ℕ) : Set (sserwBox (2 * M)) := {y | (y : ℤ) ≤ -(M : ℤ)}

private lemma aw_hitBeforeProb_rightInterval {M : ℕ} (hM : 1 ≤ M) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (hθ : (θ : ℝ) < 1 / 2) :
    (envKernel (alternatingWellsKernel hM) θ).hitBeforeProb
        (awRightInterval M) (awLeftInterval M) (sserwOrigin (2 * M)) =
      (1 + ((θ : ℝ) / (1 - (θ : ℝ))) ^ M)⁻¹ := by
  have hdisj : Disjoint (awRightInterval M) (awLeftInterval M) :=
    Set.disjoint_left.mpr fun y (h1 : (M : ℤ) ≤ _) (h2 : _ ≤ -(M : ℤ)) ↦ by omega
  have hsub : sserwBoundary (2 * M) ∪ {awRightWell M} ⊆
      awRightInterval M ∪ awLeftInterval M := by
    rintro y (hyb | rfl)
    · rcases mem_sserwBoundary_iff.mp hyb with h | h
      · exact Or.inr (show (y : ℤ) ≤ -(M : ℤ) by omega)
      · exact Or.inl (show (M : ℤ) ≤ (y : ℤ) by omega)
    · exact Or.inl (show (M : ℤ) ≤ (awRightWell M : ℤ) by rw [coe_awRightWell])
  have hmean : ∀ y : sserwBox (2 * M),
      (envKernel (alternatingWellsKernel hM) θ).meanSetHittingTime
        (awRightInterval M ∪ awLeftInterval M) y ≠ ⊤ := fun y ↦
    ne_top_of_le_ne_top (aw_meanSetHittingTime_union_rightWell_ne_top hM hθ y)
      ((envKernel (alternatingWellsKernel hM) θ).meanSetHittingTime_anti y hsub)
  set q : ℝ := (θ : ℝ) / (1 - (θ : ℝ))
  have hq0 : 0 < q := div_pos hθ0 (by linarith)
  have hq_lt1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hq2M : 1 - q ^ (2 * M) ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq_lt1 (by omega)).ne'
  let v : sserwBox (2 * M) → ℝ := fun y ↦
    if (M : ℤ) ≤ (y : ℤ) then 1 else if (y : ℤ) ≤ -(M : ℤ) then 0
    else (1 - q ^ ((y : ℤ) + (M : ℤ)).toNat) / (1 - q ^ (2 * M))
  have hv_mid : ∀ z : sserwBox (2 * M), -(M : ℤ) ≤ (z : ℤ) → (z : ℤ) ≤ (M : ℤ) →
      v z = (1 - q ^ ((z : ℤ) + (M : ℤ)).toNat) / (1 - q ^ (2 * M)) := fun z hz1 hz2 ↦ by
    dsimp only [v]; split_ifs
    · rw [show (z : ℤ) = (M : ℤ) by omega, show (M : ℤ) + (M : ℤ) = (2 * M : ℕ) by omega,
        Int.toNat_natCast, div_self hq2M]
    · rw [show (z : ℤ) = -(M : ℤ) by omega, neg_add_cancel, Int.toNat_zero, pow_zero, sub_self,
        zero_div]
    · rfl
  have hv_eq := eq_hitBeforeProb_box _ hdisj hmean (u := v)
    (fun y hy ↦ by simp only [awRightInterval, Set.mem_ofPred_eq] at hy; simp [v, hy])
    (fun y hy ↦ by
      simp only [awLeftInterval, Set.mem_ofPred_eq] at hy; dsimp only [v]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hy h)])
    (fun y hy ↦ by
      simp only [awRightInterval, awLeftInterval, Set.mem_union, Set.mem_ofPred_eq, not_or,
        not_le] at hy
      have h2M : 1 ≤ 2 * M := by omega
      have hy_lo : -(2 * (M : ℤ)) < (y : ℤ) := by omega
      have hy_hi : (y : ℤ) < 2 * (M : ℤ) := by omega
      rw [envKernel_apply, alternatingWellsKernel_apply, integral_bernoulliMeasure,
        alternatingWellsRightProb_of_mem M ⟨hy.2.le, hy.1.le⟩, unitInterval.coe_symm_eq]
      simp only [smul_eq_mul]
      rw [hv_mid y hy.2.le hy.1.le,
        hv_mid _ (by rw [coe_sserwStepRight_of_lt h2M hy_hi]; omega)
          (by rw [coe_sserwStepRight_of_lt h2M hy_hi]; omega),
        hv_mid _ (by rw [coe_sserwStepLeft_of_gt h2M hy_lo]; omega)
          (by rw [coe_sserwStepLeft_of_gt h2M hy_lo]; omega),
        coe_sserwStepRight_of_lt h2M hy_hi, coe_sserwStepLeft_of_gt h2M hy_lo]
      set m : ℕ := ((y : ℤ) + (M : ℤ) - 1).toNat
      rw [show ((y : ℤ) + (M : ℤ)).toNat = m + 1 by omega,
        show ((y : ℤ) + 1 + (M : ℤ)).toNat = m + 2 by omega,
        show ((y : ℤ) - 1 + (M : ℤ)).toNat = m by omega]
      have hq_mul : (1 - (θ : ℝ)) * q = (θ : ℝ) := mul_div_cancel₀ _ (by linarith)
      have hharm : (1 - (θ : ℝ)) * q ^ (m + 2) + (θ : ℝ) * q ^ m = q ^ (m + 1) := by
        have hq2 : (1 - (θ : ℝ)) * q ^ 2 + (θ : ℝ) = q := by
          calc (1 - (θ : ℝ)) * q ^ 2 + (θ : ℝ) = ((1 - (θ : ℝ)) * q) * q + (θ : ℝ) := by ring
            _ = (θ : ℝ) * q + (1 - (θ : ℝ)) * q := by rw [hq_mul]
            _ = q := by ring
        calc (1 - (θ : ℝ)) * q ^ (m + 2) + (θ : ℝ) * q ^ m
            = q ^ m * ((1 - (θ : ℝ)) * q ^ 2 + (θ : ℝ)) := by ring
          _ = q ^ m * q := by rw [hq2]
          _ = q ^ (m + 1) := by rw [pow_succ]
      rw [show 1 - (1 - (θ : ℝ)) = (θ : ℝ) by ring]; field_simp [hq2M]; linear_combination hharm)
    (sserwOrigin (2 * M))
  rw [← hv_eq, hv_mid _ (by simp) (by simp), coe_sserwOrigin, zero_add, Int.toNat_natCast,
    show 1 - q ^ (2 * M) = (1 - q ^ M) * (1 + q ^ M) by rw [two_mul, pow_add]; ring,
    div_mul_eq_div_div, div_self (sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq_lt1 (by omega)).ne'),
    one_div]

private lemma aw_ae_unit_steps {M : ℕ} (hM : 1 ≤ M) (θ : unitInterval) (x₀ : sserwBox (2 * M)) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x₀) (envKernel (alternatingWellsKernel hM) θ),
      ω 0 = x₀ ∧ ∀ n : ℕ, (ω (n + 1) : ℤ) = (ω n : ℤ) + 1 ∨
        (ω (n + 1) : ℤ) = (ω n : ℤ) - 1 := by
  let κ := envKernel (alternatingWellsKernel hM) θ
  refine Filter.Eventually.and (κ.ae_eval_zero_eq_self x₀) (ae_all_iff.mpr fun n ↦ ?_)
  let s : Set (sserwBox (2 * M) × sserwBox (2 * M)) :=
    {p | (p.2 : ℤ) = (p.1 : ℤ) + 1 ∨ (p.2 : ℤ) = (p.1 : ℤ) - 1}
  have hset : {a : ℕ → sserwBox (2 * M) | ¬ ((a (n + 1) : ℤ) = (a n : ℤ) + 1 ∨
      (a (n + 1) : ℤ) = (a n : ℤ) - 1)} = (fun ω ↦ (ω n, ω (n + 1))) ⁻¹' sᶜ := by
    ext ω; simp [s]
  rw [ae_iff, hset,
    ← Measure.map_apply (by fun_prop) MeasurableSet.of_discrete, markovChainLaw_map_pair_succ,
    Measure.compProd_apply MeasurableSet.of_discrete]
  have hzero : ∀ z : sserwBox (2 * M), κ z (Prod.mk z ⁻¹' s)ᶜ = 0 := fun z ↦ by
    have h2M : 1 ≤ 2 * M := by omega
    obtain ⟨hz_lo, hz_hi⟩ := z.2
    rw [envKernel_apply, alternatingWellsKernel_apply]
    refine bernoulliMeasure_apply_of_notMem_of_notMem _ MeasurableSet.of_discrete ?_ ?_
    · simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_not, s]
      by_cases hz : (z : ℤ) = (2 * M : ℤ)
      · right; rw [coe_sserwStepRight_top h2M hz, hz]; push_cast; ring
      · left; exact coe_sserwStepRight_of_lt h2M (lt_of_le_of_ne hz_hi (by push_cast; exact hz))
    · simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_not, s]
      by_cases hz : (z : ℤ) = -(2 * (M : ℤ))
      · left; rw [coe_sserwStepLeft_bot h2M hz, hz]; push_cast; ring
      · right; exact coe_sserwStepLeft_of_gt h2M (lt_of_le_of_ne hz_lo (by push_cast; omega))
  exact (lintegral_congr fun a ↦ hzero a).trans lintegral_zero

private lemma hittingAfter_eq_coe_iff {S : Type*} {A : Set S} {k : ℕ} {ω : ℕ → S} :
    hittingAfter (fun j w ↦ w j) A 0 ω = (k : WithTop ℕ) ↔ ω k ∈ A ∧ ∀ j < k, ω j ∉ A := by
  constructor
  · intro hk
    have hm := hittingAfter_mem_set_of_ne_top (u := fun j (w : ℕ → S) ↦ w j) (s := A)
      (n := 0) (ω := ω) (hk ▸ WithTop.coe_ne_top)
    rw [show (hittingAfter (fun j (w : ℕ → S) ↦ w j) A 0 ω).untopA = k by rw [hk]; rfl] at hm
    refine ⟨hm, fun j hjk hjA ↦ (ENat.natCast_lt_natCast.mpr hjk).not_ge ?_⟩
    exact (le_of_eq hk.symm).trans
      (hittingAfter_le_of_mem (u := fun i (w : ℕ → S) ↦ w i) (Nat.zero_le j) hjA)
  · rintro ⟨hk, hlt⟩
    refine le_antisymm (hittingAfter_le_of_mem (Nat.zero_le k) hk) (not_lt.mp fun hlt_k ↦ ?_)
    induction h : hittingAfter (fun j w ↦ w j) A 0 ω using WithTop.recTopCoe with
    | top => exact absurd (h ▸ hlt_k) not_top_lt
    | coe j =>
      have hm := hittingAfter_mem_set_of_ne_top (u := fun i (w : ℕ → S) ↦ w i) (s := A)
        (n := 0) (ω := ω) (h ▸ WithTop.coe_ne_top)
      rw [show (hittingAfter (fun i (w : ℕ → S) ↦ w i) A 0 ω).untopA = j by rw [h]; rfl] at hm
      exact hlt j (WithTop.coe_lt_coe.mp (h ▸ hlt_k)) hm

private lemma hitBeforeEvent_intervals_subset_hit_rightWell {M : ℕ} (hM : 1 ≤ M)
    {ω : ℕ → sserwBox (2 * M)} (h0 : ω 0 = sserwOrigin (2 * M))
    (hstep : ∀ n : ℕ, (ω (n + 1) : ℤ) = (ω n : ℤ) + 1 ∨ (ω (n + 1) : ℤ) = (ω n : ℤ) - 1)
    (hinter : ω ∈ hitBeforeEvent (awRightInterval M) (awLeftInterval M)) :
    let σ₁ := hittingAfter (fun k w ↦ w k) (sserwBoundary (2 * M) ∪ {awRightWell M}) 0
    stoppedValue (fun k w ↦ w k) σ₁ ω = awRightWell M ∧ σ₁ ω ≠ ⊤ := by
  intro σ₁; have hlt := mem_hitBeforeEvent_iff.mp hinter
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (lt_of_lt_of_le hlt le_top).ne
  obtain ⟨hk_mem, hk_min⟩ := hittingAfter_eq_coe_iff.mp hk.symm
  rcases k with _ | k'
  · exfalso; simp only [awRightInterval, Set.mem_ofPred_eq, h0, coe_sserwOrigin] at hk_mem; omega
  · have hk'_lt : (ω k' : ℤ) < (M : ℤ) := by
      simpa [awRightInterval] using hk_min k' (Nat.lt_succ_self k')
    have hk_ge : (M : ℤ) ≤ (ω (k' + 1) : ℤ) := hk_mem
    have hwk_eq : ω (k' + 1) = awRightWell M := by
      ext; rw [coe_awRightWell]; rcases hstep k' with h1 | h2 <;> omega
    have hj_notC : ∀ j ≤ k' + 1, ω j ∉ awLeftInterval M := fun j hj hjC ↦
      (WithTop.coe_le_coe.mpr hj).not_gt
        (lt_of_lt_of_le (hk.symm ▸ hlt) (hittingAfter_le_of_mem (Nat.zero_le j) hjC))
    have hσ_eq : σ₁ ω = ((k' + 1 : ℕ) : WithTop ℕ) := by
      refine hittingAfter_eq_coe_iff.mpr ⟨Or.inr hwk_eq, fun j hj ↦ ?_⟩
      have h1 : (ω j : ℤ) < (M : ℤ) := by simpa [awRightInterval] using hk_min j hj
      have h2 : -(M : ℤ) < (ω j : ℤ) := by simpa [awLeftInterval] using hj_notC j hj.le
      simp only [Set.mem_union, Set.mem_singleton_iff, mem_sserwBoundary_iff, Subtype.ext_iff,
        coe_awRightWell]; omega
    exact ⟨by dsimp only [stoppedValue]; rw [hσ_eq]; exact hwk_eq, by simp [hσ_eq]⟩

private lemma hittingAfter_decomp_of_ne_top {S : Type*} {T : Set S} {x₁ : S} (hx₁ : x₁ ∉ T)
    {ω : ℕ → S} (hσ_ne : hittingAfter (fun k w ↦ w k) (T ∪ {x₁}) 0 ω ≠ ⊤) :
    (stoppedValue (fun k w ↦ w k) (hittingAfter (fun k w ↦ w k) (T ∪ {x₁}) 0) ω = x₁ →
      hittingAfter (fun k w ↦ w k) T 0 ω = hittingAfter (fun k w ↦ w k) (T ∪ {x₁}) 0 ω +
        hittingAfter (fun k w ↦ w k) T 0 (stoppedValue (fun n ↦ (shift S)^[n])
          (hittingAfter (fun k w ↦ w k) (T ∪ {x₁}) 0) ω)) ∧
    (stoppedValue (fun k w ↦ w k) (hittingAfter (fun k w ↦ w k) (T ∪ {x₁}) 0) ω ≠ x₁ →
      hittingAfter (fun k w ↦ w k) T 0 ω = hittingAfter (fun k w ↦ w k) (T ∪ {x₁}) 0 ω) := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hσ_ne
  obtain ⟨hmem, hmin⟩ := hittingAfter_eq_coe_iff.mp hk.symm
  have hminT : ∀ j < k, ω j ∉ T := fun j hj hjT ↦ hmin j hj (Or.inl hjT)
  rw [show stoppedValue (fun j w ↦ w j) (hittingAfter (fun k w ↦ w k) (T ∪ {x₁}) 0) ω = ω k by
      dsimp only [stoppedValue]; rw [← hk]; rfl,
    show stoppedValue (fun n ↦ (shift S)^[n]) (hittingAfter (fun k w ↦ w k) (T ∪ {x₁}) 0) ω =
      (shift S)^[k] ω by dsimp only [stoppedValue]; rw [← hk]; rfl, ← hk]
  refine ⟨fun hx_eq ↦ ?_, fun hx_ne ↦ hittingAfter_eq_coe_iff.mpr
    ⟨hmem.elim id (fun h ↦ absurd h hx_ne), hminT⟩⟩
  have hle_k : ∀ j ≤ k, ω j ∉ T := fun j hj ↦
    (lt_or_eq_of_le hj).elim (fun hlt ↦ hminT j hlt) (fun h ↦ h ▸ hx_eq ▸ hx₁)
  cases hτ2 : hittingAfter (fun j w ↦ w j) T 0 ((shift S)^[k] ω) with
  | top =>
    rw [add_top]; refine hittingAfter_eq_top_iff.mpr fun j _ hjT ↦ ?_
    by_cases hj : j ≤ k
    · exact hle_k j hj hjT
    · have := hittingAfter_eq_top_iff.mp hτ2 (j - k) (Nat.zero_le _)
      rw [shift_iterate_apply, show j - k + k = j by omega] at this; exact this hjT
  | coe m =>
    obtain ⟨hm_mem, hm_min⟩ := hittingAfter_eq_coe_iff.mp hτ2
    rw [shift_iterate_apply, Nat.add_comm] at hm_mem
    change hittingAfter (fun k w ↦ w k) T 0 ω = ((k + m : ℕ) : WithTop ℕ)
    refine hittingAfter_eq_coe_iff.mpr ⟨hm_mem, fun j (hj : j < k + m) hjT ↦ ?_⟩
    by_cases hjk : j ≤ k
    · exact hle_k j hjk hjT
    · have := hm_min (j - k) (by omega)
      rw [shift_iterate_apply, show j - k + k = j by omega] at this; exact this hjT

private lemma aw_isMetastableState_lt_half {θ : unitInterval} (hθ0 : 0 < (θ : ℝ))
    (hθ : (θ : ℝ) < 1 / 2) :
    IsMetastableState (fun N ↦ alternatingWellsKernel (Nat.succ_le_succ (Nat.zero_le N)))
      (fun N ↦ sserwOrigin (2 * (N + 1))) (fun N ↦ sserwBoundary (2 * (N + 1))) θ := by
  have hd : 0 < 1 - 2 * (θ : ℝ) := by linarith
  let hM := fun N : ℕ ↦ Nat.succ_le_succ (Nat.zero_le N)
  let κ N := envKernel (alternatingWellsKernel (hM N)) θ
  let x₀ N := sserwOrigin (2 * (N + 1))
  let x₁ N := awRightWell (N + 1)
  let T N := sserwBoundary (2 * (N + 1))
  let P₀ N := markovChainLaw (Measure.dirac (x₀ N)) (κ N)
  let P₁ N := markovChainLaw (Measure.dirac (x₁ N)) (κ N)
  let τ N : (ℕ → sserwBox (2 * (N + 1))) → ℕ∞ := hittingAfter (fun k w ↦ w k) (T N) 0
  let σ₁ N : (ℕ → sserwBox (2 * (N + 1))) → ℕ∞ :=
    hittingAfter (fun k w ↦ w k) (T N ∪ {x₁ N}) 0
  let θσ₁ N := stoppedValue (fun n ↦ (shift (sserwBox (2 * (N + 1))))^[n]) (σ₁ N)
  let m₀ N := ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal
  let m₁ N := ((κ N).meanSetHittingTime (T N) (x₁ N)).toReal
  let B N : ℝ := 2 * ((N + 1 : ℕ) : ℝ) / (1 - 2 * (θ : ℝ))
  let A₁ N := (stoppedValue (fun k w ↦ w k) (σ₁ N)) ⁻¹' {x₁ N}
  have hσ_stop : ∀ N, IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ sserwBox (2 * (N + 1))))
      (σ₁ N) := fun _ ↦
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) MeasurableSet.of_discrete
  have hA₁_stop : ∀ N, MeasurableSet[(hσ_stop N).measurableSpace] (A₁ N) := fun N ↦
    MeasurableSet.of_discrete.preimage
      (Filtration.adapted_piLE.measurable_stoppedValue (hσ_stop N))
  have hA₁_m : ∀ N, MeasurableSet (A₁ N) := fun N ↦ (hσ_stop N).measurableSpace_le _ (hA₁_stop N)
  have hσ_ne_top : ∀ N, ∀ᵐ ω ∂P₀ N, σ₁ N ω ≠ ⊤ := fun N ↦ ae_iff.mpr
    ((prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top
      MeasurableSet.of_discrete 0)).mpr ((κ N).hittingAfter_ne_top_of_meanSetHittingTime_ne_top
        (A := T N ∪ {x₁ N}) MeasurableSet.of_discrete
        (aw_meanSetHittingTime_union_rightWell_ne_top (hM N) hθ (x₀ N))))
  have hθσ_m : ∀ N, Measurable (θσ₁ N) := fun N ↦
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
      (hσ_stop N).measurable'
  have hlaw_smul : ∀ N, ((P₀ N).restrict (A₁ N ∩ {ω | σ₁ N ω ≠ ⊤})).map (θσ₁ N) =
      P₀ N (A₁ N ∩ {ω | σ₁ N ω ≠ ⊤}) • P₁ N := fun N ↦
    Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
      (Measure.dirac (x₀ N)) (κ N) (hσ_stop N) (hA₁_stop N) (y := x₁ N) fun _ hω ↦ hω.1
  have hP_A₁_eq : ∀ N, P₀ N (A₁ N ∩ {ω | σ₁ N ω ≠ ⊤}) = P₀ N (A₁ N) := fun N ↦
    measure_congr (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.mpr (hσ_ne_top N)))
  have hsm_prob : ∀ (N : ℕ) (E : Set (ℕ → sserwBox (2 * (N + 1)))), MeasurableSet E →
      P₀ N ((A₁ N ∩ {ω | σ₁ N ω ≠ ⊤}) ∩ θσ₁ N ⁻¹' E) = P₀ N (A₁ N) * P₁ N E := fun N E hEm ↦ by
    have hsm := congrArg (fun μ ↦ μ E) (hlaw_smul N)
    rwa [Measure.map_apply (hθσ_m N) hEm, Measure.restrict_apply (hEm.preimage (hθσ_m N)),
      smul_apply, smul_eq_mul, hP_A₁_eq N, inter_comm] at hsm
  have hτ_dec : ∀ N ω, σ₁ N ω ≠ ⊤ →
      (ω ∈ A₁ N → τ N ω = σ₁ N ω + τ N (θσ₁ N ω)) ∧ (ω ∉ A₁ N → τ N ω = σ₁ N ω) := fun N _ hne ↦
    hittingAfter_decomp_of_ne_top (awRightWell_notMem_sserwBoundary (hM N) : x₁ N ∉ T N) hne
  have hP_A₁_lim : Tendsto (fun N ↦ (P₀ N).real (A₁ N)) atTop (𝓝 1) := by
    have hq_lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg θ.2.1 (sub_nonneg.mpr θ.2.2))
      ((div_lt_one (by linarith : 0 < 1 - (θ : ℝ))).mpr (by linarith))).comp
        (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hq_lim).inv₀ (by norm_num))
      tendsto_const_nhds (fun N ↦ ?_) (fun _ ↦ measureReal_le_one)
    rw [← aw_hitBeforeProb_rightInterval (hM N) hθ0 hθ, Kernel.hitBeforeProb_def,
      measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [aw_ae_unit_steps (hM N) θ (x₀ N)] with ω ⟨h0, hstep⟩ hinter
    exact (hitBeforeEvent_intervals_subset_hit_rightWell (hM N) h0 hstep hinter).1
  have hP_A₁c_lim : Tendsto (fun N ↦ (P₀ N).real (A₁ N)ᶜ) atTop (𝓝 0) :=
    (by simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hP_A₁_lim :
      Tendsto (fun N ↦ 1 - (P₀ N).real (A₁ N)) atTop (𝓝 0)).congr fun N ↦
        (probReal_compl_eq_one_sub (hA₁_m N)).symm
  have hm₁_pos : ∀ N, 0 < m₁ N := fun N ↦ lt_of_lt_of_le
    (pow_pos (div_pos (sub_pos.mpr (by linarith)) hθ0) N) (pow_le_aw_rightWell_mean N hθ0 hθ)
  have hBm₁_lim : Tendsto (fun N ↦ B N / m₁ N) atTop (𝓝 0) :=
    aw_linear_div_rightWell_mean_tendsto hθ0 hθ
  have hm₀_eq : ∀ N, m₀ N =
      ((κ N).meanSetHittingTime (T N ∪ {x₁ N}) (x₀ N)).toReal + (P₀ N).real (A₁ N) * m₁ N := by
    intro N
    have hdecomp : ∀ᵐ ω ∂P₀ N, ENat.toENNReal (τ N ω) = ENat.toENNReal (σ₁ N ω) +
        (A₁ N ∩ {ω | σ₁ N ω ≠ ⊤}).indicator (fun w ↦ ENat.toENNReal (τ N (θσ₁ N w))) ω := by
      filter_upwards [hσ_ne_top N] with ω hω_ne
      by_cases hωA : ω ∈ A₁ N
      · rw [Set.indicator_of_mem (⟨hωA, hω_ne⟩ : ω ∈ A₁ N ∩ {ω | σ₁ N ω ≠ ⊤}),
          (hτ_dec N ω hω_ne).1 hωA, ENat.toENNReal_add]
      · rw [Set.indicator_of_notMem (fun h ↦ hωA h.1 : ω ∉ A₁ N ∩ {ω | σ₁ N ω ≠ ⊤}),
          add_zero, (hτ_dec N ω hω_ne).2 hωA]
    have hS : MeasurableSet (A₁ N ∩ {ω | σ₁ N ω ≠ ⊤}) :=
      (hA₁_m N).inter (measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0)
    have hmean_enn : (κ N).meanSetHittingTime (T N) (x₀ N) =
        (κ N).meanSetHittingTime (T N ∪ {x₁ N}) (x₀ N) +
          P₀ N (A₁ N) * (κ N).meanSetHittingTime (T N) (x₁ N) := by
      rw [Kernel.meanSetHittingTime_def, lintegral_congr_ae hdecomp,
        lintegral_add_left (measurable_toENNReal_hittingAfter_zero MeasurableSet.of_discrete),
        ← Kernel.meanSetHittingTime_def, lintegral_indicator hS, ← lintegral_map
          (measurable_toENNReal_hittingAfter_zero MeasurableSet.of_discrete) (hθσ_m N),
        hlaw_smul N, lintegral_smul_measure, smul_eq_mul, hP_A₁_eq N,
        ← Kernel.meanSetHittingTime_def]
    dsimp only [m₀, m₁]
    rw [hmean_enn, ENNReal.toReal_add (aw_meanSetHittingTime_union_rightWell_ne_top (hM N) hθ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (aw_meanSetHittingTime_ne_top (hM N) hθ0
        (by linarith) _)), ENNReal.toReal_mul, measureReal_def]
  have hm₀_div_lim : Tendsto (fun N ↦ m₀ N / m₁ N) atTop (𝓝 1) := by
    have hfirst_lim : Tendsto (fun N ↦
        ((κ N).meanSetHittingTime (T N ∪ {x₁ N}) (x₀ N)).toReal / m₁ N) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (fun N ↦
        div_le_div_of_nonneg_right (aw_toReal_meanSetHittingTime_union_rightWell_le (hM N) hθ _)
          ENNReal.toReal_nonneg) hBm₁_lim
    exact (by simpa only [zero_add] using hfirst_lim.add hP_A₁_lim :
      Tendsto (fun N ↦ ((κ N).meanSetHittingTime (T N ∪ {x₁ N}) (x₀ N)).toReal / m₁ N +
        (P₀ N).real (A₁ N)) atTop (𝓝 1)).congr fun N ↦ by
      rw [hm₀_eq N, add_div, mul_div_cancel_right₀ _ (hm₁_pos N).ne']
  have hexp_m₁ : IsAsymptoticallyExponential P₀ (fun N ω ↦ ENat.toENNReal (τ N ω)) m₁ atTop := by
    have hmeta₁ := aw_isMetastableSeq_rightWell hθ0 hθ
    rw [Kernel.isMetastableSeq_iff] at hmeta₁; rw [isAsymptoticallyExponential_iff]
    let tailτ N (c : ℝ) : Set (ℕ → sserwBox (2 * (N + 1))) :=
      {ω | ENNReal.ofReal (c * m₁ N) < ENat.toENNReal (τ N ω)}
    let tailσ N (c : ℝ) : Set (ℕ → sserwBox (2 * (N + 1))) :=
      {ω | ENNReal.ofReal (c * m₁ N) < ENat.toENNReal (σ₁ N ω)}
    have htailτ_m : ∀ N c, MeasurableSet (tailτ N c) := fun _ _ ↦
      (measurableSet_Ioi : MeasurableSet (Ioi _)).preimage
        (measurable_toENNReal_hittingAfter_zero MeasurableSet.of_discrete)
    intro t ht; rcases eq_or_lt_of_le ht with rfl | ht_pos
    · refine tendsto_const_nhds.congr' (.of_forall fun N ↦ ?_)
      have hcongr : tailτ N 0 =ᵐ[P₀ N] univ := ((κ N).ae_eval_zero_eq_self (x₀ N)).mono fun ω h0 ↦
        iff_of_true (by
          have hne : τ N ω ≠ 0 := fun h0_eq ↦ notMem_sserwOrigin_sserwBoundary (by omega)
            (h0 ▸ (hittingAfter_eq_coe_iff.mp h0_eq).1)
          change ENNReal.ofReal (0 * m₁ N) < ENat.toENNReal (τ N ω)
          simpa [pos_iff_ne_zero, ENat.toENNReal_eq_zero] using hne) (mem_univ ω)
      change Real.exp (-0) = (P₀ N).real (tailτ N 0)
      rw [neg_zero, Real.exp_zero, measureReal_def, measure_congr hcongr,
        measure_univ, ENNReal.toReal_one]
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hlim_lb : Tendsto (fun N ↦ (P₀ N).real (A₁ N) * (P₁ N).real (tailτ N t))
          atTop (𝓝 (Real.exp (-t))) := by
        simpa only [one_mul] using hP_A₁_lim.mul (hmeta₁ t ht)
      filter_upwards [(tendsto_order.1 hlim_lb).1 a ha] with N hN
      refine hN.trans_le ?_
      have hsub_ae : ((A₁ N ∩ {ω | σ₁ N ω ≠ ⊤}) ∩ θσ₁ N ⁻¹' tailτ N t) ≤ᵐ[P₀ N] tailτ N t := by
        filter_upwards [hσ_ne_top N] with ω hω_ne ⟨⟨hωA, _⟩, hωE⟩
        exact lt_of_lt_of_le hωE (ENat.toENNReal_mono (by
          rw [(hτ_dec N ω hω_ne).1 hωA]; exact le_add_self))
      rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul,
        ← hsm_prob N (tailτ N t) (htailτ_m N t)]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
    · obtain ⟨u, hut, hub⟩ :=
        ((by fun_prop : ContinuousAt (fun u : ℝ ↦ Real.exp (-u)) t).eventually
          (gt_mem_nhds hb)).exists_lt
      let s : ℝ := max u (t / 2)
      let δ : ℝ := t - s
      have hs_pos : 0 < s := lt_of_lt_of_le (half_pos ht_pos) (le_max_right _ _)
      have hδ_pos : 0 < δ := sub_pos.mpr (max_lt hut (half_lt_self ht_pos))
      have hmarkov_lim : Tendsto (fun N ↦ (P₀ N).real (tailσ N δ)) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_)
          (by simpa only [mul_zero] using hBm₁_lim.const_mul δ⁻¹)
        have hmarkov : ENNReal.ofReal (δ * m₁ N) * P₀ N (tailσ N δ) ≤ ENNReal.ofReal (B N) := by
          calc ENNReal.ofReal (δ * m₁ N) * P₀ N (tailσ N δ)
              ≤ ENNReal.ofReal (δ * m₁ N) *
                  P₀ N {ω | ENNReal.ofReal (δ * m₁ N) ≤ ENat.toENNReal (σ₁ N ω)} :=
                mul_le_mul_of_nonneg_left
                  (measure_mono fun _ (h : _ ∈ tailσ N δ) ↦ le_of_lt (show ENNReal.ofReal
                    (δ * m₁ N) < ENat.toENNReal (σ₁ N _) from h))
                  zero_le
            _ ≤ ∫⁻ ω, ENat.toENNReal (σ₁ N ω) ∂P₀ N :=
                mul_meas_ge_le_lintegral₀ (measurable_toENNReal_hittingAfter_zero
                  MeasurableSet.of_discrete).aemeasurable _
            _ ≤ ENNReal.ofReal (B N) := by
                rw [← Kernel.meanSetHittingTime_def, ← ENNReal.ofReal_toReal
                  (aw_meanSetHittingTime_union_rightWell_ne_top (hM N) hθ (x₀ N))]
                exact ENNReal.ofReal_le_ofReal (aw_toReal_meanSetHittingTime_union_rightWell_le
                  (hM N) hθ (x₀ N))
        have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_pos hδ_pos (hm₁_pos N)).le,
          ENNReal.toReal_ofReal (div_nonneg (by positivity) hd.le), ← measureReal_def] at hr
        exact ((le_div_iff₀' (mul_pos hδ_pos (hm₁_pos N))).mpr hr).trans_eq
          (by dsimp only [B]; field_simp [hδ_pos.ne', (hm₁_pos N).ne'])
      have hub_lim : Tendsto (fun N ↦ (P₀ N).real (A₁ N)ᶜ + (P₀ N).real (tailσ N δ) +
          (P₀ N).real (A₁ N) * (P₁ N).real (tailτ N s)) atTop (𝓝 (Real.exp (-s))) := by
        simpa only [zero_add, one_mul] using
          (hP_A₁c_lim.add hmarkov_lim).add (hP_A₁_lim.mul (hmeta₁ s hs_pos.le))
      filter_upwards [(tendsto_order.1 hub_lim).2 b
        ((Real.exp_le_exp.2 (neg_le_neg (le_max_left _ _))).trans_lt hub)] with N hN
      refine lt_of_le_of_lt ?_ hN
      let G_s := (A₁ N ∩ {ω | σ₁ N ω ≠ ⊤}) ∩ θσ₁ N ⁻¹' tailτ N s
      have hsub_ae : tailτ N t ≤ᵐ[P₀ N] (A₁ N)ᶜ ∪ tailσ N δ ∪ G_s := by
        filter_upwards [hσ_ne_top N] with ω hω_ne hω_Et
        by_cases hωA : ω ∈ A₁ N
        · by_cases hωF : ω ∈ tailσ N δ
          · exact Or.inl (Or.inr hωF)
          · refine Or.inr ⟨⟨hωA, hω_ne⟩, ?_⟩
            have hτ_eq : ENat.toENNReal (τ N ω) =
                ENat.toENNReal (σ₁ N ω) + ENat.toENNReal (τ N (θσ₁ N ω)) := by
              rw [(hτ_dec N ω hω_ne).1 hωA, ENat.toENNReal_add]
            have ht_eq : ENNReal.ofReal (t * m₁ N) =
                ENNReal.ofReal (δ * m₁ N) + ENNReal.ofReal (s * m₁ N) := by
              rw [← ENNReal.ofReal_add (mul_pos hδ_pos (hm₁_pos N)).le
                (mul_pos hs_pos (hm₁_pos N)).le]; congr 1; dsimp only [δ]; ring
            change ENNReal.ofReal (s * m₁ N) < ENat.toENNReal (τ N (θσ₁ N ω))
            by_contra! hle
            exact (by rw [hτ_eq, ht_eq]; exact add_le_add (not_lt.mp hωF) hle :
              ENat.toENNReal (τ N ω) ≤ ENNReal.ofReal (t * m₁ N)).not_gt hω_Et
        · exact Or.inl (Or.inl hωA)
      have hreal_le : (P₀ N).real (tailτ N t) ≤ (P₀ N).real ((A₁ N)ᶜ ∪ tailσ N δ ∪ G_s) := by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
      have hG_eq : (P₀ N).real G_s = (P₀ N).real (A₁ N) * (P₁ N).real (tailτ N s) := by
        simp only [G_s, measureReal_def, hsm_prob N (tailτ N s) (htailτ_m N s), ENNReal.toReal_mul]
      linarith [(measureReal_union_le (μ := P₀ N) ((A₁ N)ᶜ ∪ tailσ N δ) G_s).trans
        (add_le_add (measureReal_union_le (μ := P₀ N) (A₁ N)ᶜ (tailσ N δ))
          (le_rfl : (P₀ N).real G_s ≤ (P₀ N).real G_s))]
  rw [isMetastableState_iff, Kernel.isMetastableSeq_def]
  exact hexp_m₁.of_tendsto_div_one (.of_forall hm₁_pos) hm₀_div_lim

/-- **Theorem 7 (`\label{th:meta_aw}`, Section 3.5)**: for every `θ ∈ (0, 1) \ {1 / 2}`, the
alternating-wells SSERW starting at `0` with target `{-2(N + 1), 2(N + 1)}` is metastable
(`IsMetastableState`). -/
theorem aw_isMetastableState {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1)
    (hθ_ne : (θ : ℝ) ≠ 1 / 2) :
    IsMetastableState (fun N ↦ alternatingWellsKernel (Nat.succ_le_succ (Nat.zero_le N)))
      (fun N ↦ sserwOrigin (2 * (N + 1))) (fun N ↦ sserwBoundary (2 * (N + 1))) θ := by
  rcases lt_or_gt_of_ne hθ_ne with hlt | hgt
  · exact aw_isMetastableState_lt_half hθ0 hlt
  · refine aw_isMetastableState_of_symm (aw_isMetastableState_lt_half ?_ ?_)
    · rw [unitInterval.coe_symm_eq]; linarith
    · rw [unitInterval.coe_symm_eq]; linarith

end OriginTransfer

/-! ### Compiling Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- **Erratum 1 (Section 3.5 & Appendix `\label{app:lemmas}`)**: at `N = 1`, `awMean 1` is not
decreasing on `(0, 1 / 2]`: `awMean 1 (1 / 4) = 16 / 5 < 4 = awMean 1 (1 / 2)`. -/
theorem erratum_aw_monotone_N1 :
    awMean 1 ⟨1 / 4, by norm_num⟩ < awMean 1 ⟨1 / 2, by norm_num⟩ := by
  rw [aw_meanSwitchingTime_eq (by omega) (by norm_num) (by norm_num),
    aw_meanSwitchingTime_eq (by omega) (by norm_num) (by norm_num)]; norm_num

/-- **Erratum 2 (Appendix `\label{sec:proofs_unpredict}` Claim)**: at `N = 2`, `θ = 3 / 4`, and
`x = -2`, the expected hitting time of `{-4, 0, 4}` equals `8 > 4 = 2 / |2 * (3 / 4) - 1|`,
disproving the claimed uniform `≤ N / |2θ - 1|` bound across all `x ∈ [-2N, 2N]`. -/
theorem erratum_aw_claim_bound :
    let h2 : (1 : ℕ) ≤ 2 := by omega
    let θ : unitInterval := ⟨3 / 4, by norm_num⟩
    let x : sserwBox (2 * 2) := ⟨-2, by norm_num⟩
    (2 : ℝ) / |2 * (θ : ℝ) - 1| <
      ((envKernel (alternatingWellsKernel h2) θ).meanSetHittingTime
        (sserwBoundary 4 ∪ {sserwOrigin 4}) x).toReal := by
  intro h2 θ x; have hx : (x : ℤ) = -2 := rfl
  have heq : ((envKernel (alternatingWellsKernel h2) θ).meanSetHittingTime
      (sserwBoundary (2 * 2) ∪ {sserwOrigin (2 * 2)}) x).toReal = 8 := by
    rw [aw_toReal_meanSetHittingTime_union_origin_of_neg h2 (by norm_num) (by norm_num)
        (by rw [hx]; omega),
      show (⟨(x : ℤ) + (2 : ℕ), ⟨by rw [hx]; omega, by rw [hx]; omega⟩⟩ : sserwBox 2) =
        sserwOrigin 2 from Subtype.ext (by simp [hx]),
      ← meanSwitchingTime_apply, singleWell_meanSwitchingTime_eq_sum h2
        (by rw [unitInterval.coe_symm_eq]; norm_num), unitInterval.coe_symm_eq]
    norm_num [Finset.sum_Ico_succ_top]
  change (2 : ℝ) / |2 * (θ : ℝ) - 1| < ((envKernel (alternatingWellsKernel h2) θ).meanSetHittingTime
    (sserwBoundary (2 * 2) ∪ {sserwOrigin (2 * 2)}) x).toReal
  rw [heq]; norm_num [θ]

private def awStepZero (M : ℕ) (hM : 1 ≤ M) (x : sserwBox (2 * M)) : sserwBox (2 * M) :=
  let h2M : 1 ≤ 2 * M := by omega
  if -(M : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) ≤ (M : ℤ) then sserwStepRight h2M x else sserwStepLeft h2M x

private lemma aw_ae_trajectory_zero {M : ℕ} (hM : 1 ≤ M) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac (sserwOrigin (2 * M)))
        (envKernel (alternatingWellsKernel hM) (0 : unitInterval)),
      ∀ k : ℕ, ω k = (awStepZero M hM)^[k] (sserwOrigin (2 * M)) := by
  let κ := envKernel (alternatingWellsKernel hM) (0 : unitInterval)
  have hker : ∀ x : sserwBox (2 * M), κ x = Measure.dirac (awStepZero M hM x) := fun x ↦ by
    ext s hs; rw [envKernel_apply, alternatingWellsKernel_apply, Measure.dirac_apply' _ hs]
    dsimp only [awStepZero]
    by_cases hx : -(M : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) ≤ (M : ℤ)
    · rw [alternatingWellsRightProb_of_mem M hx, unitInterval.symm_zero, bernoulliMeasure_one,
        ite_eq_left_iff.mpr (fun h ↦ absurd hx h), Measure.dirac_apply' _ hs]
    · rw [alternatingWellsRightProb_of_notMem M hx, bernoulliMeasure_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hx), Measure.dirac_apply' _ hs]
  have hmarg : ∀ k : ℕ, (markovChainLaw (Measure.dirac (sserwOrigin (2 * M))) κ).map
      (fun ω ↦ ω k) = Measure.dirac ((awStepZero M hM)^[k] (sserwOrigin (2 * M))) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [markovChainLaw_map_eval_succ, ih, Measure.dirac_bind (Kernel.measurable κ),
        hker, Function.iterate_succ_apply']
  refine ae_all_iff.mpr fun k ↦ ae_iff.mpr ?_
  rw [show {ω : ℕ → sserwBox (2 * M) | ¬ (ω k = (awStepZero M hM)^[k] (sserwOrigin (2 * M)))} =
      (fun ω ↦ ω k) ⁻¹' {(awStepZero M hM)^[k] (sserwOrigin (2 * M))}ᶜ from rfl,
    ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton _).compl, hmarg k,
    Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp

private lemma awStepZero_trap {M : ℕ} (hM : 2 ≤ M) :
    ∀ k : ℕ, 0 ≤ ((awStepZero M (by omega : 1 ≤ M))^[k] (sserwOrigin (2 * M)) : ℤ) ∧
      ((awStepZero M (by omega : 1 ≤ M))^[k] (sserwOrigin (2 * M)) : ℤ) ≤ (M : ℤ) + 1 := by
  intro k; induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']; dsimp only [awStepZero]; have h2M : 1 ≤ 2 * M := by omega
    by_cases hk : -(M : ℤ) ≤ ((awStepZero M (by omega : 1 ≤ M))^[k] (sserwOrigin (2 * M)) : ℤ) ∧
        ((awStepZero M (by omega : 1 ≤ M))^[k] (sserwOrigin (2 * M)) : ℤ) ≤ (M : ℤ)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), coe_sserwStepRight_of_lt h2M (by omega)]; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), coe_sserwStepLeft_of_gt h2M (by omega)]; omega

/-- **Formalization note counterexample (Theorem 7 endpoint failure at `θ = 0` and `θ = 1`)**:
at `θ = 0`, for every
`M = N + 1 ≥ 2`, the walk moves deterministically `0 → 1 → … → M` and then oscillates forever
between `M` and `M + 1`, never hitting `{-2M, 2M}` (`τ = ⊤` a.s. and `m = ⊤.toReal = 0`).
Hence neither `θ = 0` nor `θ = 1` (by reflection symmetry) is metastable. -/
theorem erratum_aw_endpoint_not_metastable :
    ¬ IsMetastableState (fun N ↦ alternatingWellsKernel (Nat.succ_le_succ (Nat.zero_le N)))
        (fun N ↦ sserwOrigin (2 * (N + 1))) (fun N ↦ sserwBoundary (2 * (N + 1)))
        (0 : unitInterval) ∧
      ¬ IsMetastableState (fun N ↦ alternatingWellsKernel (Nat.succ_le_succ (Nat.zero_le N)))
        (fun N ↦ sserwOrigin (2 * (N + 1))) (fun N ↦ sserwBoundary (2 * (N + 1)))
        (1 : unitInterval) := by
  have hnot0 : ¬ IsMetastableState
      (fun N ↦ alternatingWellsKernel (Nat.succ_le_succ (Nat.zero_le N)))
      (fun N ↦ sserwOrigin (2 * (N + 1))) (fun N ↦ sserwBoundary (2 * (N + 1)))
      (0 : unitInterval) := by
    intro hmeta; rw [isMetastableState_iff, Kernel.isMetastableSeq_iff] at hmeta
    let κ₀ N := envKernel (alternatingWellsKernel (Nat.succ_le_succ (Nat.zero_le N))) 0
    let P₀ N := markovChainLaw (Measure.dirac (sserwOrigin (2 * (N + 1)))) (κ₀ N)
    let T₀ N := sserwBoundary (2 * (N + 1))
    have hev : ∀ᶠ N : ℕ in atTop, (P₀ N).real {ω | ENNReal.ofReal
        (1 * ((κ₀ N).meanSetHittingTime (T₀ N) (sserwOrigin (2 * (N + 1)))).toReal) <
        ENat.toENNReal (hittingAfter (fun k w ↦ w k) (T₀ N) 0 ω)} = 1 := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hae_top : ∀ᵐ ω ∂P₀ N, hittingAfter (fun k w ↦ w k) (T₀ N) 0 ω = ⊤ := by
        filter_upwards [aw_ae_trajectory_zero (Nat.succ_le_succ (Nat.zero_le N))] with ω hω
        refine hittingAfter_eq_top_iff.mpr fun k _ hk ↦ ?_
        have htrap := awStepZero_trap (by omega : 2 ≤ N + 1) k
        rw [← hω k] at htrap; simp only [T₀, mem_sserwBoundary_iff] at hk; omega
      have hmean_top : (κ₀ N).meanSetHittingTime (T₀ N) (sserwOrigin (2 * (N + 1))) = ⊤ := by
        rw [Kernel.meanSetHittingTime_def, lintegral_congr_ae
          (hae_top.mono fun _ hω ↦ (congrArg ENat.toENNReal hω).trans ENat.toENNReal_top),
          lintegral_const, measure_univ, mul_one]
      have huniv : {ω : ℕ → sserwBox (2 * (N + 1)) | ENNReal.ofReal
          (1 * ((κ₀ N).meanSetHittingTime (T₀ N) (sserwOrigin (2 * (N + 1)))).toReal) <
          ENat.toENNReal (hittingAfter (fun k w ↦ w k) (T₀ N) 0 ω)} =ᵐ[P₀ N] univ :=
        hae_top.mono fun ω hω ↦ iff_of_true (by
          change ENNReal.ofReal (1 * ((κ₀ N).meanSetHittingTime (T₀ N)
            (sserwOrigin (2 * (N + 1)))).toReal) <
            ENat.toENNReal (hittingAfter (fun k w ↦ w k) (T₀ N) 0 ω)
          rw [hmean_top, ENNReal.toReal_top, mul_zero, ENNReal.ofReal_zero,
            (congrArg ENat.toENNReal hω).trans ENat.toENNReal_top]
          exact ENNReal.zero_lt_top) (mem_univ ω)
      rw [measureReal_def, measure_congr huniv, measure_univ, ENNReal.toReal_one]
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0),
      tendsto_nhds_unique tendsto_const_nhds ((hmeta 1 zero_le_one).congr' hev)]
  refine ⟨hnot0, fun h1 ↦ hnot0 ?_⟩
  simpa only [unitInterval.symm_one] using aw_isMetastableState_of_symm (θ := 0) (by
    simpa only [unitInterval.symm_zero] using h1)

end ErrataCounterexamples

end Papers.arxiv_2010_13279

end
