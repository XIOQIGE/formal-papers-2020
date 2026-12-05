module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Bassilakis, Andrew Drucker, Mika Göös,
   Lunjia Hu, Weiyun Ma, and Li-Yang Tan, "The Power of Many Samples in Query Complexity",
   lipics-icalp-2020-9, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.9. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2020_9.Defs
public import Papers.lipics_icalp_2020_9.ErrorReduction
public import Papers.lipics_icalp_2020_9.LikelihoodBooster
public import Papers.lipics_icalp_2020_9.BootstrapMartingale
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Bootstrapping Likelihood Boosters and Theorem 1.2 (`Corr(f) = Θ(R(f))`)

This module proves **Lemma 4.3**, **Theorem 4.1**, and **Theorem 1.2** from
*The Power of Many Samples in Query Complexity* (ICALP 2020), building on the truncated
log-likelihood ratio martingale machinery in `BootstrapMartingale.lean`.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace Papers.lipics_icalp_2020_9

/-- **Lemma 4.3 (Expected per-phase progress)**: Suppose `v` has positive `d1`-mass on every sample
and `idx : Fin k ↪ Fin K` selects `k` unsettled samples all sharing state `v_*`. If `A_star` is a
`(0.1, 25)`-overall likelihood booster for `(d0|_{v_*}, d1|_{v_*})`, then running `stopOnSettled`
on `A_star` embedded at `idx` increases `P(v) = S(v) + OTLLR(v)` by at least `0.001` in conditional
expectation under `condProd d1 v`. -/
theorem lemma_4_3_phase_progress {n k K : ℕ} {A β : Type*} [Fintype A]
    (d0 d1 : PMF (Fin n → A)) (v : Fin K → PartialAssign (Fin n) A)
    (hpos : ∀ q : Fin K, 0 < PartialAssign.mass d1 (v q))
    (idx : Fin k ↪ Fin K) (vStar : PartialAssign (Fin n) A)
    (hunStar : IsUnsettled d0 d1 vStar) (hval : ∀ r : Fin k, v (idx r) = vStar)
    (A_star : AlphabetDecisionTree (Fin k × Fin n) A β)
    (hboost : IsOverallLikelihoodBooster (condDist d0 vStar hunStar.1)
      (condDist d1 vStar hunStar.2.1) 0.1 25 A_star) :
    (0.001 : ℝ) ≤
      condExp d1 v hpos (fun x =>
        progress d0 d1 (finalState
          (stopOnSettled d0 d1 (A_star.mapQueries fun p => (idx p.1, p.2)) v) v x) -
        progress d0 d1 v) := by
  classical
  let tEmbed := A_star.mapQueries fun p : Fin k × Fin n => (idx p.1, p.2)
  let tPhase := stopOnSettled d0 d1 tEmbed v
  have hnqs : NeverQueriesSettled d0 d1 tPhase v := neverQueriesSettled_stopOnSettled d0 d1 tEmbed v
  let dS (x : Fin K × Fin n → A) : ℝ :=
    (settledCount d0 d1 (finalState tPhase v x) : ℝ) - (settledCount d0 d1 v : ℝ)
  let dO (x : Fin K × Fin n → A) : ℝ :=
    otllr d0 d1 (finalState tPhase v x) - otllr d0 d1 v
  have hdS_nn : ∀ x, 0 ≤ dS x := fun x => by
    dsimp [dS]
    have hle : settledCount d0 d1 v ≤ settledCount d0 d1 (finalState tPhase v x) :=
      settledCount_mono_of_nqs d0 d1 tPhase v hnqs x
    have hleR : (settledCount d0 d1 v : ℝ) ≤ (settledCount d0 d1 (finalState tPhase v x) : ℝ) :=
      Nat.cast_le.mpr hle
    linarith
  have hdS_ge_one : ∀ x, settledCount d0 d1 v < settledCount d0 d1 (finalState tPhase v x) →
      1 ≤ dS x := fun x hlt => by
    dsimp [dS]
    have hle : settledCount d0 d1 v + 1 ≤ settledCount d0 d1 (finalState tPhase v x) := hlt
    have hleR : (settledCount d0 d1 v : ℝ) + 1 ≤ (settledCount d0 d1 (finalState tPhase v x) : ℝ) :=
      by exact_mod_cast hle
    linarith
  have hsplitP : condExp d1 v hpos (fun x => progress d0 d1 (finalState tPhase v x) -
    progress d0 d1 v) =
      condExp d1 v hpos dS + condExp d1 v hpos dO := by
    simp only [condExp_eq, progress_eq]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by dsimp [dS, dO]; ring
  rw [hsplitP]
  have hdO_eq : condExp d1 v hpos dO = condExp d1 v hpos (driftSum d0 d1 tPhase v) :=
    condExp_otllr_sub_eq_driftSum d0 d1 tPhase v hpos
  have hdO_nn : 0 ≤ condExp d1 v hpos dO := by
    rw [hdO_eq]
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg ENNReal.toReal_nonneg (driftSum_nonneg_and_varSum_le d0 d1 tPhase v hnqs x).1
  have hdS_exp_nn : 0 ≤ condExp d1 v hpos dS :=
    Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hdS_nn x)
  let pSettle : ℝ :=
    ((condProd d1 v hpos).toOuterMeasure
      {x : Fin K × Fin n →
        A | settledCount d0 d1 v < settledCount d0 d1 (finalState tPhase v x)}).toReal
  -- Case 1: Probability of settling a new sample is at least `0.001`.
  by_cases hcase : (0.001 : ℝ) ≤ pSettle
  · have hES : pSettle ≤ condExp d1 v hpos dS := by
      dsimp [pSettle]
      rw [toOuterMeasure_toReal_eq_sum_mul]
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hlt : settledCount d0 d1 v < settledCount d0 d1 (finalState tPhase v x)
      · simp only [hlt, ↓reduceIte]; exact hdS_ge_one x hlt
      · simp only [hlt, ↓reduceIte]; exact hdS_nn x
    linarith
  -- Case 2: Probability of settling a new sample is `< 0.001`.
  · push Not at hcase
    suffices hgoal : (0.001 : ℝ) ≤ condExp d1 v hpos dO by linarith
    by_contra hlt_drift
    push Not at hlt_drift
    -- Step 2a: Show `Pr[dO ≥ 3] ≥ 0.8`.
    have hprob_dO : (0.8 : ℝ) ≤
        ((condProd d1 v hpos).toOuterMeasure {x : Fin K × Fin n → A | 3 ≤ dO x}).toReal := by
      let proj : (Fin K × Fin n → A) → (Fin k × Fin n → A) := fun x p => x (idx p.1, p.2)
      let d0s := condDist d0 vStar hunStar.1
      let d1s := condDist d1 vStar hunStar.2.1
      have hprob_boost : (0.9 : ℝ) ≤
          ((condProd d1 v hpos).toOuterMeasure
            {x : Fin K × Fin n → A |
              HasLRAtLeast (sampleProd d0s k)
                (sampleProd d1s k) 25 (A_star.leafAssign (proj x))}).toReal := by
        have hpre :
            {x : Fin K × Fin n → A |
              HasLRAtLeast (sampleProd d0s k) (sampleProd d1s k) 25 (A_star.leafAssign (proj x))} =
            proj ⁻¹' {y : Fin k × Fin n → A |
              HasLRAtLeast (sampleProd d0s k) (sampleProd d1s k) 25 (A_star.leafAssign y)} := rfl
        rw [hpre, ← PMF.toOuterMeasure_map_apply,
          map_proj_condProd d1 v hpos idx vStar hunStar.2.1 hval]
        rw [isOverallLikelihoodBooster_iff, isLikelihoodBooster_iff] at hboost
        linarith
      -- On any support point `x` where no sample settles AND `OLR ≥ 25`, we have `dO x ≥ 3`.
      have hpoint : ∀ x : Fin K × Fin n → A,
          x ∈ (condProd d1 v hpos).support →
          ¬ (settledCount d0 d1 v < settledCount d0 d1 (finalState tPhase v x)) →
          HasLRAtLeast (sampleProd d0s k) (sampleProd d1s k) 25 (A_star.leafAssign (proj x)) →
          3 ≤ dO x := by
        intro x hx_supp hno_settle hlr
        have hagree_x : ∀ q : Fin K, (v q).Agrees (fun i => x (q, i)) := by
          intro q
          rw [PMF.mem_support_iff] at hx_supp
          have hpos_x : 0 < (condProd d1 v hpos x).toReal :=
            ENNReal.toReal_pos hx_supp (PMF.apply_ne_top _ _)
          rw [condProd_apply_toReal] at hpos_x
          have hpos_q : 0 < (condDist d1 (v q) (hpos q) (fun i => x (q, i))).toReal := by
            by_contra hle
            have h0 : (condDist d1 (v q) (hpos q) (fun i => x (q, i))).toReal = 0 :=
              le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
            have hprod0 : ∏ j : Fin K, (condDist d1 (v j) (hpos j) (fun i => x (j, i))).toReal =
              0 :=
              Finset.prod_eq_zero (Finset.mem_univ q) h0
            linarith
          have hmem_q : (fun i => x (q, i)) ∈ (condDist d1 (v q) (hpos q)).support :=
            (PMF.mem_support_iff _ _).mpr fun h0 => by simp [h0] at hpos_q
          exact (condDist_support_subset d1 (v q) (hpos q) hmem_q).2
        -- No new sample settled means every originally unsettled sample stays unsettled.
        have hstay_unsettled : ∀ q : Fin K, IsUnsettled d0 d1 (v q) →
            IsUnsettled d0 d1 (finalState tPhase v x q) := by
          intro q hq
          by_contra hset
          have hsub : {j : Fin K | IsSettled d0 d1 (v j)} ⊂
              {j : Fin K | IsSettled d0 d1 (finalState tPhase v x j)} := by
            refine ⟨fun j hj => ?_, fun hsup => ?_⟩
            · simp only [Set.mem_ofPred_eq] at hj ⊢
              rwa [settled_mono_of_nqs d0 d1 tPhase v hnqs x j hj]
            · have hmem : q ∈ {j : Fin K | IsSettled d0 d1 (finalState tPhase v x j)} := hset
              exact (hsup hmem) hq
          have hlt := Set.ncard_lt_ncard hsub (Set.toFinite _)
          exact hno_settle hlt
        have hstart_idx : ∀ r : Fin k, IsUnsettled d0 d1 (v (idx r)) := fun r => by
          rw [hval r]; exact hunStar
        have hfinal_idx : ∀ r : Fin k, IsUnsettled d0 d1 (finalState tPhase v x (idx r)) :=
          fun r => hstay_unsettled (idx r) (hstart_idx r)
        have heq_embed : finalState tPhase v x = finalState tEmbed v x :=
          finalState_stopOnSettled_embed_eq d0 d1 idx A_star v x hstart_idx hfinal_idx
        have hfinal_embed_un : ∀ r : Fin k, IsUnsettled d0 d1 (finalState tEmbed v x (idx r)) :=
          fun r => heq_embed ▸ hfinal_idx r
        -- Compute `mass d_b_s (A_star.sampleAssign (proj x) r)` = `mass d_b (finalState (idx r)) /
        -- mass d_b v_*`.
        have hmass_ratio (b : Bool) (r : Fin k) :
            let d := cond b d1 d0
            let hps : 0 < PartialAssign.mass d vStar := by
              cases b <;> [exact hunStar.1; exact hunStar.2.1]
            PartialAssign.mass (condDist d vStar hps) (fun i => A_star.leafAssign (proj x) (r, i)) =
              PartialAssign.mass d (finalState tEmbed v x (idx r)) /
                PartialAssign.mass d vStar := by
          intro d hps
          have hag := agrees_finalState_embed_iff idx A_star v x
            (fun r' => hagree_x (idx r')) r
          rw [PartialAssign.mass_eq_sum, PartialAssign.mass_eq_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hval r] at hag
          rw [condDist_apply_toReal]
          by_cases hvy : vStar.Agrees y
          · by_cases hly : PartialAssign.Agrees (fun i => A_star.leafAssign (proj x) (r, i)) y
            · have hfy : (finalState tEmbed v x (idx r)).Agrees y := (hag y).mpr ⟨hvy, hly⟩
              simp [hvy, hly, hfy]
            · have hfy : ¬ (finalState tEmbed v x (idx r)).Agrees y := fun h => hly ((hag y).mp h).2
              simp [hly, hfy]
          · have hfy : ¬ (finalState tEmbed v x (idx r)).Agrees y := fun h => hvy ((hag y).mp h).1
            simp [hvy, hfy]
        -- Extract the product inequality from `hlr`.
        rw [hasLRAtLeast_iff] at hlr
        rw [PartialAssign.mass_sampleProd, PartialAssign.mass_sampleProd] at hlr
        have hprod0 : (∏ r : Fin k, PartialAssign.mass d0s (fun i => A_star.leafAssign (proj x) (r,
          i))) =
            ∏ r : Fin k, (PartialAssign.mass d0 (finalState tEmbed v x (idx r)) /
              PartialAssign.mass d0 vStar) :=
          Finset.prod_congr rfl fun r _ => hmass_ratio false r
        have hprod1 : (∏ r : Fin k, PartialAssign.mass d1s (fun i => A_star.leafAssign (proj x) (r,
          i))) =
            ∏ r : Fin k, (PartialAssign.mass d1 (finalState tEmbed v x (idx r)) /
              PartialAssign.mass d1 vStar) :=
          Finset.prod_congr rfl fun r _ => hmass_ratio true r
        rw [hprod0, hprod1] at hlr
        have hpos0_prod : 0 < ∏ r : Fin k, (PartialAssign.mass d0 (finalState tEmbed v x (idx r)) /
            PartialAssign.mass d0 vStar) :=
          Finset.prod_pos fun r _ => div_pos (hfinal_embed_un r).1 hunStar.1
        have hpos1_prod : 0 < ∏ r : Fin k, (PartialAssign.mass d1 (finalState tEmbed v x (idx r)) /
            PartialAssign.mass d1 vStar) :=
          Finset.prod_pos fun r _ => div_pos (hfinal_embed_un r).2.1 hunStar.2.1
        have hlog_ineq : Real.log 25 ≤
            ∑ r : Fin k,
              (Real.log (PartialAssign.mass d1 (finalState tEmbed v x (idx r)) /
                  PartialAssign.mass d0 (finalState tEmbed v x (idx r))) -
                Real.log (PartialAssign.mass d1 vStar / PartialAssign.mass d0 vStar)) := by
          have h1 := Real.log_le_log (by positivity) hlr
          rw [Real.log_mul (by norm_num) hpos0_prod.ne'] at h1
          have hlog_p0 : Real.log (∏ r : Fin k,
            (PartialAssign.mass d0 (finalState tEmbed v x (idx r)) /
              PartialAssign.mass d0 vStar)) =
              ∑ r : Fin k, Real.log (PartialAssign.mass d0 (finalState tEmbed v x (idx r)) /
                PartialAssign.mass d0 vStar) :=
            Real.log_prod fun r _ => (div_pos (hfinal_embed_un r).1 hunStar.1).ne'
          have hlog_p1 : Real.log (∏ r : Fin k,
            (PartialAssign.mass d1 (finalState tEmbed v x (idx r)) /
              PartialAssign.mass d1 vStar)) =
              ∑ r : Fin k, Real.log (PartialAssign.mass d1 (finalState tEmbed v x (idx r)) /
                PartialAssign.mass d1 vStar) :=
            Real.log_prod fun r _ => (div_pos (hfinal_embed_un r).2.1 hunStar.2.1).ne'
          rw [hlog_p0, hlog_p1] at h1
          have hsum_eq :
              (∑ r : Fin k, Real.log (PartialAssign.mass d1 (finalState tEmbed v x (idx r)) /
                  PartialAssign.mass d1 vStar)) -
              (∑ r : Fin k, Real.log (PartialAssign.mass d0 (finalState tEmbed v x (idx r)) /
                  PartialAssign.mass d0 vStar)) =
              ∑ r : Fin k,
                (Real.log (PartialAssign.mass d1 (finalState tEmbed v x (idx r)) /
                    PartialAssign.mass d0 (finalState tEmbed v x (idx r))) -
                  Real.log (PartialAssign.mass d1 vStar / PartialAssign.mass d0 vStar)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            have ha := (hfinal_embed_un r).1.ne'
            have hb := (hfinal_embed_un r).2.1.ne'
            have hc := hunStar.1.ne'
            have hd := hunStar.2.1.ne'
            rw [Real.log_div hb hd, Real.log_div ha hc, Real.log_div hb ha, Real.log_div hd hc]
            ring
          linarith
        -- Relate the sum over `Fin k` to `dO x`.
        have hdO_eq_sum : dO x =
            ∑ r : Fin k,
              (Real.log (PartialAssign.mass d1 (finalState tEmbed v x (idx r)) /
                  PartialAssign.mass d0 (finalState tEmbed v x (idx r))) -
                Real.log (PartialAssign.mass d1 vStar / PartialAssign.mass d0 vStar)) := by
          dsimp [dO]
          rw [heq_embed, otllr_eq, otllr_eq]
          rw [← Finset.sum_sub_distrib]
          let inImg : Finset (Fin K) := Finset.univ.image idx
          rw [← Finset.sum_subset (Finset.subset_univ inImg)]
          · rw [Finset.sum_image (fun r₁ _ r₂ _ h => idx.injective h)]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [tllr_of_unsettled (hfinal_embed_un r), hval r, tllr_of_unsettled hunStar]
          · intro q _ hq
            have hnot : ∀ r : Fin k, idx r ≠ q := fun r h =>
              hq (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, h⟩)
            rw [finalState_embed_outside idx A_star v x q hnot, sub_self]
        -- Finally `3 ≤ log 25` because `e^3 < 2.72^3 < 25`.
        have h3_le_log25 : (3 : ℝ) ≤ Real.log 25 := by
          have hexp3 : Real.exp 3 ≤ 25 := by
            have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
            have he1_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
            have hpow : (Real.exp 1) ^ 3 = Real.exp 3 := by
              rw [← Real.exp_nat_mul]; norm_num
            rw [← hpow]
            have : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
              pow_lt_pow_left₀ he1 he1_nn (by norm_num)
            norm_num at this
            linarith
          have h := Real.log_le_log (Real.exp_pos 3) hexp3
          rwa [Real.log_exp] at h
        linarith
      -- Union bound using `hprob_boost ≥ 0.9` and `pSettle < 0.001`.
      rw [toOuterMeasure_toReal_eq_sum_mul] at hprob_boost ⊢
      dsimp [pSettle] at hcase
      rw [toOuterMeasure_toReal_eq_sum_mul] at hcase
      have hsum_ub :
          (∑ x : Fin K × Fin n → A, (condProd d1 v hpos x).toReal *
            if HasLRAtLeast (sampleProd d0s k) (sampleProd d1s k) 25 (A_star.leafAssign (proj x))
            then 1 else 0) ≤
          (∑ x : Fin K × Fin n → A, (condProd d1 v hpos x).toReal *
            if 3 ≤ dO x then 1 else 0) +
          (∑ x : Fin K × Fin n → A, (condProd d1 v hpos x).toReal *
            if settledCount d0 d1 v < settledCount d0 d1 (finalState tPhase v x) then 1 else 0)
              := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ (condProd d1 v hpos).support
        · rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases h1 : HasLRAtLeast (sampleProd d0s k) (sampleProd d1s k) 25
              (A_star.leafAssign (proj x))
          · by_cases h2 : settledCount d0 d1 v < settledCount d0 d1 (finalState tPhase v x)
            · by_cases h3 : 3 ≤ dO x <;> simp [h1, h2, h3]
            · have h3 := hpoint x hx h2 h1
              simp [h1, h2, h3]
          · by_cases h2 : settledCount d0 d1 v < settledCount d0 d1 (finalState tPhase v x) <;>
              by_cases h3 : 3 ≤ dO x <;> simp [h1, h2, h3]
        · have h0 : (condProd d1 v hpos x).toReal = 0 := by
            simp [(PMF.apply_eq_zero_iff _ _).mpr hx]
          simp [h0]
      linarith
    -- Step 2b: Markov on `driftSum ≥ 0` gives `Pr[driftSum ≥ 1] < 0.001`.
    have hmarkov_drift :
        ((condProd d1 v hpos).toOuterMeasure
          {x : Fin K × Fin n → A | 1 ≤ driftSum d0 d1 tPhase v x}).toReal < 0.001 := by
      rw [toOuterMeasure_toReal_eq_sum_mul]
      have hle : (∑ x : Fin K × Fin n → A, (condProd d1 v hpos x).toReal *
            if 1 ≤ driftSum d0 d1 tPhase v x then 1 else 0) ≤
          condExp d1 v hpos (driftSum d0 d1 tPhase v) := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases h1 : 1 ≤ driftSum d0 d1 tPhase v x
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          exact (driftSum_nonneg_and_varSum_le d0 d1 tPhase v hnqs x).1
      linarith [hdO_eq]
    -- Step 2c: `E[(dO - driftSum)^2] ≥ (0.8 - 0.001) * 2^2 > 3`.
    have hM2_ge : (3 : ℝ) <
        condExp d1 v hpos (fun x => (dO x - driftSum d0 d1 tPhase v x) ^ 2) := by
      rw [toOuterMeasure_toReal_eq_sum_mul] at hprob_dO hmarkov_drift
      have h4_bound :
          4 * ((∑ x : Fin K × Fin n → A, (condProd d1 v hpos x).toReal *
              if 3 ≤ dO x then 1 else 0) -
            (∑ x : Fin K × Fin n → A, (condProd d1 v hpos x).toReal *
              if 1 ≤ driftSum d0 d1 tPhase v x then 1 else 0)) ≤
          condExp d1 v hpos (fun x => (dO x - driftSum d0 d1 tPhase v x) ^ 2) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have hmul : 4 * ((condProd d1 v hpos x).toReal * (if 3 ≤ dO x then 1 else 0) -
            (condProd d1 v hpos x).toReal * (if 1 ≤ driftSum d0 d1 tPhase v x then 1 else 0)) =
            (condProd d1 v hpos x).toReal *
              (4 * ((if 3 ≤ dO x then (1 : ℝ) else 0) -
                (if 1 ≤ driftSum d0 d1 tPhase v x then 1 else 0))) := by ring
        rw [hmul]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases h3 : 3 ≤ dO x
        · by_cases h1 : 1 ≤ driftSum d0 d1 tPhase v x
          · simp only [h3, h1, ↓reduceIte, sub_self, mul_zero]; positivity
          · simp only [h3, h1, ↓reduceIte, sub_zero, mul_one]
            nlinarith
        · by_cases h1 : 1 ≤ driftSum d0 d1 tPhase v x
          · simp only [h3, h1, ↓reduceIte]; nlinarith [sq_nonneg (dO x - driftSum d0 d1 tPhase v x)]
          · simp only [h3, h1, ↓reduceIte, sub_self, mul_zero]; positivity
      linarith
    -- Step 2d: Orthogonality + Lemma 4.2 gives `E[driftSum] ≥ 0.001 * E[varSum] > 0.003`.
    have horth := condExp_martingale_sq_eq_varSum d0 d1 tPhase v hpos
    have hdrift_ge : (1 / 1000 : ℝ) * condExp d1 v hpos (varSum d0 d1 tPhase v) ≤
        condExp d1 v hpos (driftSum d0 d1 tPhase v) := by
      rw [condExp_eq, condExp_eq]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h1 := (driftSum_nonneg_and_varSum_le d0 d1 tPhase v hnqs x).2
      have hnn : 0 ≤ (condProd d1 v hpos x).toReal := ENNReal.toReal_nonneg
      nlinarith
    have hM2_eq : condExp d1 v hpos (fun x => (dO x - driftSum d0 d1 tPhase v x) ^ 2) =
        condExp d1 v hpos (varSum d0 d1 tPhase v) := horth
    linarith

/-! ## Leaf-Attachment Combinator and Theorem 4.1 -/

/-- Attach continuation trees `cont v'` to every leaf of `t` (tracking the state `v'` reached at
that leaf). -/
def attachAtLeaves {n K : ℕ} {A β : Type*} :
    AlphabetDecisionTree (Fin K × Fin n) A β →
      (Fin K → PartialAssign (Fin n) A) →
      ((Fin K → PartialAssign (Fin n) A) → AlphabetDecisionTree (Fin K × Fin n) A Unit) →
      AlphabetDecisionTree (Fin K × Fin n) A Unit
  | .leaf _, v, cont => cont v
  | .node (j, i) ch, v, cont =>
      .node (j, i) fun s => attachAtLeaves (ch s) (updateState v j i s) cont

theorem depth_attachAtLeaves_le {n K : ℕ} {A β : Type*} [Fintype A]
    (t : AlphabetDecisionTree (Fin K × Fin n) A β) (v : Fin K → PartialAssign (Fin n) A)
    (cont : (Fin K → PartialAssign (Fin n) A) → AlphabetDecisionTree (Fin K × Fin n) A Unit)
    {D : ℕ} (hD : ∀ v', (cont v').depth ≤ D) :
    (attachAtLeaves t v cont).depth ≤ t.depth + D := by
  induction t generalizing v with
  | leaf _ => simpa [attachAtLeaves] using hD v
  | node p ch ih =>
    rcases p with ⟨j, i⟩
    simp only [attachAtLeaves, AlphabetDecisionTree.depth_node]
    have hsup :
        Finset.univ.sup (fun s : A => (attachAtLeaves (ch s) (updateState v j i s) cont).depth) ≤
        Finset.univ.sup (fun s : A => (ch s).depth) + D := by
      refine Finset.sup_le fun s _ => (ih s (updateState v j i s)).trans ?_
      exact Nat.add_le_add_right
        (Finset.le_sup (f := fun a => (ch a).depth) (Finset.mem_univ s)) D
    omega

theorem finalState_attachAtLeaves {n K : ℕ} {A β : Type*}
    (t : AlphabetDecisionTree (Fin K × Fin n) A β) (v : Fin K → PartialAssign (Fin n) A)
    (cont : (Fin K → PartialAssign (Fin n) A) → AlphabetDecisionTree (Fin K × Fin n) A Unit)
    (x : Fin K × Fin n → A) :
    finalState (attachAtLeaves t v cont) v x =
      finalState (cont (finalState t v x)) (finalState t v x) x := by
  induction t generalizing v with
  | leaf _ => rfl
  | node p ch ih =>
    rcases p with ⟨j, i⟩
    exact ih (x (j, i)) (updateState v j i (x (j, i)))

/-- Tower inequality for `attachAtLeaves`: if every continuation `cont v'` satisfies
`E_{v'}[F (finalState (cont v') v' x)] ≥ G v'`, then
`E_v[F (finalState (attachAtLeaves t v cont) v x)] ≥ E_v[G (finalState t v x)]`. -/
theorem condExp_attachAtLeaves_ge {n K : ℕ} {A β : Type*} [Fintype A]
    (d1 : PMF (Fin n → A)) (t : AlphabetDecisionTree (Fin K × Fin n) A β)
    (v : Fin K → PartialAssign (Fin n) A)
    (hpos : ∀ q : Fin K, 0 < PartialAssign.mass d1 (v q))
    (cont : (Fin K → PartialAssign (Fin n) A) → AlphabetDecisionTree (Fin K × Fin n) A Unit)
    (F G : (Fin K → PartialAssign (Fin n) A) → ℝ)
    (hcont : ∀ (v' : Fin K → PartialAssign (Fin n) A)
        (hpos' : ∀ q : Fin K, 0 < PartialAssign.mass d1 (v' q)),
        G v' ≤ condExp d1 v' hpos' (fun x => F (finalState (cont v') v' x))) :
    condExp d1 v hpos (fun x => G (finalState t v x)) ≤
      condExp d1 v hpos (fun x => F (finalState (attachAtLeaves t v cont) v x)) := by
  induction t generalizing v with
  | leaf _ =>
    have hL : condExp d1 v hpos (fun _ => G v) = G v := by
      rw [condExp_eq, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    simpa [attachAtLeaves, finalState_leaf, hL] using hcont v hpos
  | node p ch ih =>
    rcases p with ⟨j, i⟩
    cases hji : v j i with
    | some s₀ =>
      have hupd := updateState_eq_self v j i s₀ hji
      have hL := condExp_eq_of_assigned d1 v hpos j i s₀ hji
        (fun x => G (finalState (.node (j, i) ch) v x))
        (fun x => G (finalState (ch s₀) v x))
        (fun x hx => by simp [finalState_node, hx, hupd])
      have hR := condExp_eq_of_assigned d1 v hpos j i s₀ hji
        (fun x => F (finalState (attachAtLeaves (.node (j, i) ch) v cont) v x))
        (fun x => F (finalState (attachAtLeaves (ch s₀) v cont) v x))
        (fun x hx => by simp [attachAtLeaves, finalState_node, hx, hupd])
      rw [hL, hR]
      exact ih s₀ v hpos
    | none =>
      rw [condExp_split_query d1 v hpos j i hji, condExp_split_query d1 v hpos j i hji]
      refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (outcomeProb_nonneg _ _ _ _)
      split_ifs with hs
      · let v' := updateState v j i s
        let hpos' : ∀ q : Fin K, 0 < PartialAssign.mass d1 (v' q) := fun q => by
          by_cases hqj : q = j
          · subst hqj; simpa [v', updateState_eq] using hs
          · simpa [v', updateState_eq, hqj] using hpos q
        have hval : v' j i = some s := by simp [v', updateState_eq]
        have hL := condExp_eq_of_assigned d1 v' hpos' j i s hval
          (fun x => G (finalState (.node (j, i) ch) v x))
          (fun x => G (finalState (ch s) v' x))
          (fun x hx => by simp [finalState_node, hx, v'])
        have hR := condExp_eq_of_assigned d1 v' hpos' j i s hval
          (fun x => F (finalState (attachAtLeaves (.node (j, i) ch) v cont) v x))
          (fun x => F (finalState (attachAtLeaves (ch s) v' cont) v' x))
          (fun x hx => by simp [attachAtLeaves, finalState_node, hx, v'])
        rw [hL, hR]
        exact ih s v' hpos'
      · exact le_rfl

/-- Pigeonhole principle on `PartialAssign (Fin n) A`: if at least `k * (|A| + 1)^n` samples in
`Fin K` are unsettled (`k ≥ 1`), then there exist a common partial assignment `v_*` and an
injection `idx : Fin k ↪ Fin K` of `k` unsettled samples all equal to `v_*`. -/
theorem exists_pigeonhole_unsettled {n k K : ℕ} {A : Type*} [Fintype A]
    (d0 d1 : PMF (Fin n → A)) (v : Fin K → PartialAssign (Fin n) A)
    (hk : 1 ≤ k)
    (hcard : k * (Fintype.card A + 1) ^ n ≤
      Set.ncard {j : Fin K | IsUnsettled d0 d1 (v j)}) :
    ∃ (vStar : PartialAssign (Fin n) A) (idx : Fin k ↪ Fin K),
      IsUnsettled d0 d1 vStar ∧ ∀ r : Fin k, v (idx r) = vStar := by
  classical
  let U : Finset (Fin K) := Finset.univ.filter fun j => IsUnsettled d0 d1 (v j)
  have hU_card : k * (Fintype.card A + 1) ^ n ≤ U.card := by
    have hnc : Set.ncard {j : Fin K | IsUnsettled d0 d1 (v j)} = U.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext j; simp [U]
    omega
  have hcard_pa : Fintype.card (PartialAssign (Fin n) A) = (Fintype.card A + 1) ^ n := by
    simp [Fintype.card_option]
  have hpa_pos : 0 < Fintype.card (PartialAssign (Fin n) A) := by
    rw [hcard_pa]; positivity
  have hex_fiber : ∃ vStar : PartialAssign (Fin n) A,
      k ≤ (U.filter fun j => v j = vStar).card := by
    by_contra hnone
    push Not at hnone
    have hsum : U.card = ∑ vStar : PartialAssign (Fin n) A,
        (U.filter fun j => v j = vStar).card := by
      rw [Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := v) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun _ _ => by simp
    have hlt : ∑ vStar : PartialAssign (Fin n) A, (U.filter fun j => v j = vStar).card <
        ∑ _vStar : PartialAssign (Fin n) A, k :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
        (Fintype.card_pos_iff.mp hpa_pos)) fun vStar _ => hnone vStar
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_pa] at hlt
    rw [← hsum] at hlt
    nlinarith
  obtain ⟨vStar, hfib⟩ := hex_fiber
  let F : Finset (Fin K) := U.filter fun j => v j = vStar
  have hF_card : k ≤ F.card := hfib
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j0, hj0⟩ := hF_ne
  have hunStar : IsUnsettled d0 d1 vStar := by
    have h1 := Finset.mem_filter.mp hj0
    rw [← h1.2]
    exact (Finset.mem_filter.mp h1.1).2
  -- Extract an injection `Fin k ↪ Fin K` into `F`.
  let eF : Fin F.card ≃ F := F.equivFin.symm
  let idx : Fin k ↪ Fin K :=
    ⟨fun r => (eF ⟨r.1, lt_of_lt_of_le r.isLt hF_card⟩).1,
     fun r₁ r₂ h => by
       have hsub : eF ⟨r₁.1, lt_of_lt_of_le r₁.isLt hF_card⟩ =
           eF ⟨r₂.1, lt_of_lt_of_le r₂.isLt hF_card⟩ := Subtype.ext h
       have hfin := eF.injective hsub
       exact Fin.ext (Fin.mk.inj hfin)⟩
  refine ⟨vStar, idx, hunStar, fun r => ?_⟩
  have hmem : idx r ∈ F := (eF ⟨r.1, lt_of_lt_of_le r.isLt hF_card⟩).2
  exact (Finset.mem_filter.mp hmem).2

/-- Helper conditional distribution pair for an unsettled partial assignment `vStar`. -/
private noncomputable def condDistPair {n : ℕ} {A : Type*} [Fintype A] {f : PartialFun n A}
    (P : DistPair f) (vStar : PartialAssign (Fin n) A) (hun : IsUnsettled P.d0 P.d1 vStar) :
    DistPair f where
  d0 := condDist P.d0 vStar hun.1
  d1 := condDist P.d1 vStar hun.2.1
  supp_d0 := fun x hx => P.supp_d0 x (condDist_support_subset P.d0 vStar hun.1 hx).1
  supp_d1 := fun x hx => P.supp_d1 x (condDist_support_subset P.d1 vStar hun.2.1 hx).1

/-- Recursive `r`-phase bootstrapping decision tree for Theorem 4.1. -/
private noncomputable def bootstrapTree {n k K L : ℕ} {A : Type*} [Fintype A]
    {f : PartialFun n A} (hk : 1 ≤ k)
    (hOverall : ∀ Q : DistPair f,
      ∃ t : AlphabetDecisionTree (Fin k × Fin n) A Bool,
        t.depth ≤ L ∧ IsOverallLikelihoodBooster Q.d0 Q.d1 0.1 25 t)
    (P : DistPair f) :
    ℕ → (Fin K → PartialAssign (Fin n) A) → AlphabetDecisionTree (Fin K × Fin n) A Unit
  | 0, _ => .leaf ()
  | r + 1, v => by
      classical
      exact if h : Set.ncard {j : Fin K | IsUnsettled P.d0 P.d1 (v j)} <
          k * (Fintype.card A + 1) ^ n then
        .leaf ()
      else
        let hge : k * (Fintype.card A + 1) ^ n ≤
            Set.ncard {j : Fin K | IsUnsettled P.d0 P.d1 (v j)} := not_lt.mp h
        let hpig := exists_pigeonhole_unsettled P.d0 P.d1 v hk hge
        let vStar := Classical.choose hpig
        let hpig1 := Classical.choose_spec hpig
        let idx := Classical.choose hpig1
        let hpig2 := Classical.choose_spec hpig1
        let A_star := Classical.choose (hOverall (condDistPair P vStar hpig2.1))
        let tPhase := stopOnSettled P.d0 P.d1
          (A_star.mapQueries fun p : Fin k × Fin n => (idx p.1, p.2)) v
        attachAtLeaves tPhase v (fun v' => bootstrapTree hk hOverall P r v')

/-- Constant number of phases per sample `C_boot = 60_000_000` in Theorem 4.1. -/
@[expose] def bootstrapPhaseFactor : ℕ := 60000000

/-- **Theorem 4.1 (Bootstrapping Overall Booster to Uniform Booster)**:
Suppose for a partial function `f : PartialFun n A` there is a depth-`≤ L` `(0.1, 25)`-overall
likelihood booster on `k ≥ 1` samples for every `P : DistPair f`. Then for every `P : DistPair f`
and every `K ≥ 1000 * k * (|A| + 1)^n`, there is a `(0.1, 0.1, 100)`-uniform likelihood booster on
`K` samples of depth `≤ 60_000_000 * K * L`. -/
theorem theorem_4_1_bootstrap_uniform {n k K L : ℕ} {A : Type*} [Fintype A]
    {f : PartialFun n A} (hk : 1 ≤ k) (hK : 1000 * k * (Fintype.card A + 1) ^ n ≤ K)
    (hOverall : ∀ Q : DistPair f,
      ∃ t : AlphabetDecisionTree (Fin k × Fin n) A Bool,
        t.depth ≤ L ∧ IsOverallLikelihoodBooster Q.d0 Q.d1 0.1 25 t)
    (P : DistPair f) :
    ∃ T : AlphabetDecisionTree (Fin K × Fin n) A Unit,
      T.depth ≤ bootstrapPhaseFactor * K * L ∧
        IsUniformLikelihoodBooster P.d0 P.d1 0.1 0.1 100 T := by
  classical
  have hK_pos : 1 ≤ K := by
    have h1 : 1 ≤ (Fintype.card A + 1) ^ n := Nat.one_le_pow n _ (Nat.succ_pos _)
    have h2 : 1000 ≤ 1000 * k * (Fintype.card A + 1) ^ n := by nlinarith
    omega
  let thresh : ℕ := k * (Fintype.card A + 1) ^ n
  let halted (v : Fin K → PartialAssign (Fin n) A) : Prop :=
    Set.ncard {j : Fin K | IsUnsettled P.d0 P.d1 (v j)} < thresh
  -- Depth bound by induction on `r`.
  have hdepth : ∀ r v, (bootstrapTree (K := K) hk hOverall P r v).depth ≤ r * L := by
    intro r
    induction r with
    | zero => intro v; simp [bootstrapTree]
    | succ r ih =>
      intro v
      unfold bootstrapTree
      split_ifs with h
      · simp
      · have hge : thresh ≤ Set.ncard {j : Fin K | IsUnsettled P.d0 P.d1 (v j)} := not_lt.mp h
        let hpig := exists_pigeonhole_unsettled P.d0 P.d1 v hk hge
        let vStar := Classical.choose hpig
        let hpig1 := Classical.choose_spec hpig
        let idx := Classical.choose hpig1
        let hpig2 := Classical.choose_spec hpig1
        have hA := Classical.choose_spec (hOverall (condDistPair P vStar hpig2.1))
        let tPhase := stopOnSettled P.d0 P.d1
          ((Classical.choose (hOverall (condDistPair P vStar hpig2.1))).mapQueries
            fun p : Fin k × Fin n => (idx p.1, p.2)) v
        have hd_phase : tPhase.depth ≤ L := by
          refine (depth_stopOnSettled_le P.d0 P.d1 _ v).trans ?_
          simpa using hA.1
        have hle := depth_attachAtLeaves_le tPhase v
          (fun v' => bootstrapTree (K := K) hk hOverall P r v') ih
        have hmul : (r + 1) * L = L + r * L := by ring
        dsimp only
        exact hle.trans (by omega)
  -- Extended progress lower bound by induction on `r`:
  -- `E_v[progress(final) + 0.001 * r * 1[halted(final)]] ≥ progress v + 0.001 * r`.
  have hprog : ∀ (r : ℕ) (v : Fin K → PartialAssign (Fin n) A)
      (hpos : ∀ q : Fin K, 0 < PartialAssign.mass P.d1 (v q)),
      progress P.d0 P.d1 v + 0.001 * (r : ℝ) ≤
        condExp P.d1 v hpos (fun x =>
          progress P.d0 P.d1 (finalState (bootstrapTree (K := K) hk hOverall P r v) v x) +
            0.001 * (r : ℝ) *
              if halted (finalState (bootstrapTree (K := K) hk hOverall P r v) v x)
              then 1 else 0) := by
    intro r
    induction r with
    | zero =>
      intro v hpos
      simp only [bootstrapTree, finalState_leaf, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      rw [condExp_eq, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    | succ r ih =>
      intro v hpos
      unfold bootstrapTree
      split_ifs with h
      · have hh : halted v := h
        simp only [finalState_leaf, hh, ↓reduceIte, mul_one]
        rw [condExp_eq, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      · have hge : thresh ≤ Set.ncard {j : Fin K | IsUnsettled P.d0 P.d1 (v j)} := not_lt.mp h
        set hpig := exists_pigeonhole_unsettled P.d0 P.d1 v hk hge
        set vStar := Classical.choose hpig
        set hpig1 := Classical.choose_spec hpig
        set idx := Classical.choose hpig1
        set hpig2 := Classical.choose_spec hpig1
        set A_star := Classical.choose (hOverall (condDistPair P vStar hpig2.1))
        have hA := Classical.choose_spec (hOverall (condDistPair P vStar hpig2.1))
        set tPhase := stopOnSettled P.d0 P.d1
          (A_star.mapQueries fun p : Fin k × Fin n => (idx p.1, p.2)) v
        let cont := fun v' => bootstrapTree (K := K) hk hOverall P r v'
        have hstep1 :
            condExp P.d1 v hpos (fun x =>
              progress P.d0 P.d1 (finalState tPhase v x) + 0.001 * (r : ℝ)) ≤
            condExp P.d1 v hpos (fun x =>
              progress P.d0 P.d1 (finalState (attachAtLeaves tPhase v cont) v x) +
                0.001 * (r : ℝ) *
                  if halted (finalState (attachAtLeaves tPhase v cont) v x)
                  then 1 else 0) :=
          condExp_attachAtLeaves_ge P.d1 tPhase v hpos cont
            (fun w => progress P.d0 P.d1 w + 0.001 * (r : ℝ) * if halted w then 1 else 0)
            (fun w => progress P.d0 P.d1 w + 0.001 * (r : ℝ))
            (fun v' hpos' => ih v' hpos')
        have hstep2 :
            condExp P.d1 v hpos (fun x =>
              progress P.d0 P.d1 (finalState (attachAtLeaves tPhase v cont) v x) +
                0.001 * (r : ℝ) *
                  if halted (finalState (attachAtLeaves tPhase v cont) v x)
                  then 1 else 0) ≤
            condExp P.d1 v hpos (fun x =>
              progress P.d0 P.d1 (finalState (attachAtLeaves tPhase v cont) v x) +
                0.001 * ((r + 1 : ℕ) : ℝ) *
                  if halted (finalState (attachAtLeaves tPhase v cont) v x)
                  then 1 else 0) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases hh : halted (finalState (attachAtLeaves tPhase v cont) v x)
          · simp only [hh, ↓reduceIte, mul_one, Nat.cast_add, Nat.cast_one]; linarith
          · simp [hh]
        have hlem43 := lemma_4_3_phase_progress P.d0 P.d1 v hpos idx vStar hpig2.1 hpig2.2
          A_star hA.2
        have hphase :
            progress P.d0 P.d1 v + 0.001 * ((r + 1 : ℕ) : ℝ) ≤
              condExp P.d1 v hpos (fun x =>
                progress P.d0 P.d1 (finalState tPhase v x) + 0.001 * (r : ℝ)) := by
          have hexp_shift :
              condExp P.d1 v hpos (fun x =>
                progress P.d0 P.d1 (finalState tPhase v x) + 0.001 * (r : ℝ)) =
              condExp P.d1 v hpos (fun x =>
                progress P.d0 P.d1 (finalState tPhase v x) - progress P.d0 P.d1 v) +
              (progress P.d0 P.d1 v + 0.001 * (r : ℝ)) := by
            rw [condExp_eq, condExp_eq]
            have h1 : (∑ x : Fin K × Fin n → A, (condProd P.d1 v hpos x).toReal *
                (progress P.d0 P.d1 (finalState tPhase v x) + 0.001 * (r : ℝ))) =
                (∑ x : Fin K × Fin n → A, (condProd P.d1 v hpos x).toReal *
                  (progress P.d0 P.d1 (finalState tPhase v x) - progress P.d0 P.d1 v)) +
                (∑ x : Fin K × Fin n → A, (condProd P.d1 v hpos x).toReal) *
                  (progress P.d0 P.d1 v + 0.001 * (r : ℝ)) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => by ring
            rw [h1, Cslib.Probability.PMF.sum_toReal, one_mul]
          rw [hexp_shift, Nat.cast_add, Nat.cast_one]
          linarith
        exact hphase.trans (hstep1.trans hstep2)
  -- Instantiate `T := bootstrapTree (bootstrapPhaseFactor * K) empty`.
  let R : ℕ := bootstrapPhaseFactor * K
  let T : AlphabetDecisionTree (Fin K × Fin n) A Unit :=
    bootstrapTree (K := K) hk hOverall P R (fun _ : Fin K => PartialAssign.empty)
  refine ⟨T, hdepth R _, ?_⟩
  have hfinal_eq (x : Fin K × Fin n → A) (j : Fin K) :
      finalState T (fun _ => PartialAssign.empty) x j = T.sampleAssign x j := by
    funext i
    have := congrFun (finalState_eq_leafAssignFrom T (fun _ => PartialAssign.empty) x) (j, i)
    exact this
  -- Part A: Halting probability under `sampleProd P.d1 K` is `≥ 0.99`.
  have hhalt_prob : (0.99 : ℝ) ≤
      ((sampleProd P.d1 K).toOuterMeasure
        {x : Fin K × Fin n →
          A | halted (finalState T (fun _ => PartialAssign.empty) x)}).toReal := by
    have hp := hprog R (fun _ => PartialAssign.empty) (fun _ => by simp)
    rw [progress_empty, zero_add] at hp
    have hupper :
        condExp P.d1 (fun _ => PartialAssign.empty) (fun _ => by simp)
          (fun x => progress P.d0 P.d1 (finalState T (fun _ => PartialAssign.empty) x) +
            0.001 * (R : ℝ) *
              if halted (finalState T (fun _ => PartialAssign.empty) x) then 1 else 0) ≤
        501 * (K : ℝ) + 0.001 * (R : ℝ) *
          ((sampleProd P.d1 K).toOuterMeasure
            {x : Fin K × Fin n →
              A | halted (finalState T (fun _ => PartialAssign.empty) x)}).toReal := by
      rw [toOuterMeasure_toReal_eq_sum_mul, condExp_eq, condProd_empty]
      have hsplit :
          (∑ x : Fin K × Fin n → A, (sampleProd P.d1 K x).toReal *
            (progress P.d0 P.d1 (finalState T (fun _ => PartialAssign.empty) x) +
              0.001 * (R : ℝ) * if halted (finalState T (fun _ => PartialAssign.empty) x)
                then 1 else 0)) =
          (∑ x : Fin K × Fin n → A, (sampleProd P.d1 K x).toReal *
            progress P.d0 P.d1 (finalState T (fun _ => PartialAssign.empty) x)) +
          0.001 * (R : ℝ) * ∑ x : Fin K × Fin n → A, (sampleProd P.d1 K x).toReal *
            if halted (finalState T (fun _ => PartialAssign.empty) x) then 1 else 0 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsplit]
      have h1 : ∑ x : Fin K × Fin n → A, (sampleProd P.d1 K x).toReal *
            progress P.d0 P.d1 (finalState T (fun _ => PartialAssign.empty) x) ≤ 501 * (K : ℝ) := by
        calc ∑ x : Fin K × Fin n → A, (sampleProd P.d1 K x).toReal *
              progress P.d0 P.d1 (finalState T (fun _ => PartialAssign.empty) x)
            ≤ ∑ x : Fin K × Fin n → A, (sampleProd P.d1 K x).toReal * (501 * (K : ℝ)) :=
              Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_left (progress_le P.d0 P.d1 _) ENNReal.toReal_nonneg
          _ = 501 * (K : ℝ) := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      linarith
    have hK_R : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hR_eq : (R : ℝ) = 60000000 * (K : ℝ) := by
      dsimp [R, bootstrapPhaseFactor]; push_cast; ring
    rw [hR_eq] at hp hupper
    nlinarith
  -- Part B: Wrong-settlement probability for each sample `j` is `≤ exp (-100)`.
  let wrongSettled (ρ : PartialAssign (Fin n) A) : Prop :=
    PartialAssign.mass P.d1 ρ ≤ Real.exp (-100) * PartialAssign.mass P.d0 ρ
  have hwrong_j (j : Fin K) :
      ((sampleProd P.d1 K).toOuterMeasure
        {x : Fin K × Fin n → A | wrongSettled (T.sampleAssign x j)}).toReal ≤ Real.exp (-100) := by
    rw [toOuterMeasure_toReal_eq_sum_mul, ← sum_replaceSample_eq P.d1 j]
    let pU := Cslib.Probability.PMF.pi fun _ : Fin K => P.d1
    have hinner (u : Fin K → Fin n → A) :
        (∑ x : Fin n → A, (P.d1 x).toReal *
          if wrongSettled (T.sampleAssign (replaceSample j u x) j) then 1 else 0) ≤
        Real.exp (-100) := by
      let T' := shrinkTruncate T.depth j u T
      have hassign (x : Fin n → A) :
          T'.leafAssign x = T.sampleAssign (replaceSample j u x) j := by
        refine leafAssignFrom_shrinkTruncate T.depth j u x T PartialAssign.empty ?_
        exact (Finset.single_le_sum (f := fun q => T.sampleQueryCount q (replaceSample j u x))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (T.sum_sampleQueryCount_le_depth _)
      have hbound := sum_le_of_leaf_bound P.d1 P.d0 (Real.exp (-100)) wrongSettled
        (fun ρ hρ => hρ) T' PartialAssign.empty
      simp_rw [toOuterMeasure_toReal_eq_sum] at hbound
      have hL : (∑ x : Fin n → A, (P.d1 x).toReal *
            if wrongSettled (T.sampleAssign (replaceSample j u x) j) then 1 else 0) =
          ∑ x : Fin n → A, if PartialAssign.empty.Agrees x ∧
            wrongSettled (T'.leafAssignFrom PartialAssign.empty x)
            then (P.d1 x).toReal else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hassign x]
        by_cases h : wrongSettled (T'.leafAssignFrom PartialAssign.empty x) <;>
          simp [AlphabetDecisionTree.leafAssign_eq, h]
      have hR : (∑ x : Fin n → A, if PartialAssign.empty.Agrees x ∧
            wrongSettled (T'.leafAssignFrom PartialAssign.empty x) then (P.d0 x).toReal else 0) ≤
              1 := by
        calc _ ≤ ∑ x : Fin n → A, (P.d0 x).toReal :=
              Finset.sum_le_sum fun x _ => by
                split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
          _ = 1 := Cslib.Probability.PMF.sum_toReal P.d0
      rw [hL]
      exact hbound.trans (by nlinarith [Real.exp_pos (-100)])
    calc (∑ u : Fin K → Fin n → A, (pU u).toReal *
          ∑ x : Fin n → A, (P.d1 x).toReal *
            (if wrongSettled (T.sampleAssign (replaceSample j u x) j) then (1 : ℝ) else 0))
        ≤ ∑ u : Fin K → Fin n → A, (pU u).toReal * Real.exp (-100) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hinner u) ENNReal.toReal_nonneg
      _ = Real.exp (-100) := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  -- Markov over wrong-settled count: `Pr[wrongCount > 0.01 * K] ≤ 100 * exp (-100) < 0.01`.
  have hwrong_prob :
      ((sampleProd P.d1 K).toOuterMeasure
        {x : Fin K × Fin n → A |
          (0.01 : ℝ) * (K : ℝ) <
            ((Finset.univ.filter fun j : Fin K =>
              wrongSettled (T.sampleAssign x j)).card : ℝ)}).toReal ≤
      0.01 := by
    rw [toOuterMeasure_toReal_eq_sum_mul]
    have hK_R : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hmarkov :
        (0.01 : ℝ) * (K : ℝ) *
          (∑ x : Fin K × Fin n → A, (sampleProd P.d1 K x).toReal *
            if (0.01 : ℝ) * (K : ℝ) <
              ((Finset.univ.filter fun j : Fin K => wrongSettled (T.sampleAssign x j)).card : ℝ)
            then 1 else 0) ≤
        ∑ x : Fin K × Fin n → A, (sampleProd P.d1 K x).toReal *
          ((Finset.univ.filter fun j : Fin K => wrongSettled (T.sampleAssign x j)).card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h1 : 0.01 * (K : ℝ) * ((sampleProd P.d1 K x).toReal *
          if 0.01 * (K : ℝ) <
            ((Finset.univ.filter fun j : Fin K => wrongSettled (T.sampleAssign x j)).card : ℝ)
          then 1 else 0) =
          (sampleProd P.d1 K x).toReal * (if 0.01 * (K : ℝ) <
            ((Finset.univ.filter fun j : Fin K => wrongSettled (T.sampleAssign x j)).card : ℝ)
          then 0.01 * (K : ℝ) else 0) := by split_ifs <;> ring
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      split_ifs with hlt
      · exact hlt.le
      · positivity
    have hsum_wrong :
        (∑ x : Fin K × Fin n → A, (sampleProd P.d1 K x).toReal *
          ((Finset.univ.filter fun j : Fin K => wrongSettled (T.sampleAssign x j)).card : ℝ)) ≤
        (K : ℝ) * Real.exp (-100) := by
      have hrew : ∀ x,
          ((Finset.univ.filter fun j : Fin K => wrongSettled (T.sampleAssign x j)).card : ℝ) =
          ∑ j : Fin K, if wrongSettled (T.sampleAssign x j) then (1 : ℝ) else 0 := fun x => by
        rw [Finset.sum_boole]
      simp_rw [hrew, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc (∑ j : Fin K, ∑ x : Fin K × Fin n → A, (sampleProd P.d1 K x).toReal *
              (if wrongSettled (T.sampleAssign x j) then (1 : ℝ) else 0))
          ≤ ∑ _j : Fin K, Real.exp (-100) := Finset.sum_le_sum fun j _ => by
            have := hwrong_j j; rwa [toOuterMeasure_toReal_eq_sum_mul] at this
        _ = (K : ℝ) * Real.exp (-100) := by simp
    have hexp_small : Real.exp (-100) ≤ (0.0001 : ℝ) := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (2 : ℝ) ^ 100 ≤ Real.exp 100 := by
        have h1 : (Real.exp 1) ^ 100 = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
        rw [← h1]
        exact pow_le_pow_left₀ (by norm_num) he1 100
      have h10000 : (10000 : ℝ) ≤ (2 : ℝ) ^ 100 := by norm_num
      have hle : (10000 : ℝ) ≤ Real.exp 100 := h10000.trans hpow
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 100) (by norm_num)]
      linarith
    nlinarith
  -- Part C: Combine Parts A and B by union bound to prove `IsUniformLikelihoodBooster`.
  rw [isUniformLikelihoodBooster_iff, toOuterMeasure_toReal_eq_sum_mul]
  rw [toOuterMeasure_toReal_eq_sum_mul] at hhalt_prob hwrong_prob
  have h100_le_exp100 : (100 : ℝ) ≤ Real.exp 100 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2 : ℝ) ^ 100 ≤ Real.exp 100 := by
      have h1 : (Real.exp 1) ^ 100 = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
      rw [← h1]
      exact pow_le_pow_left₀ (by norm_num) he1 100
    have h100 : (100 : ℝ) ≤ (2 : ℝ) ^ 100 := by norm_num
    exact h100.trans hpow
  have hpoint_good (x : Fin K × Fin n → A)
      (hh : halted (finalState T (fun _ => PartialAssign.empty) x))
      (hw : ¬ ((0.01 : ℝ) * (K : ℝ) <
        ((Finset.univ.filter fun j : Fin K => wrongSettled (T.sampleAssign x j)).card : ℝ))) :
      (1 - 0.1 : ℝ) * (K : ℝ) ≤
        (Set.ncard {j : Fin K | HasLRAtLeast P.d0 P.d1 100 (T.sampleAssign x j)} : ℝ) := by
    let Sgood : Finset (Fin K) :=
      Finset.univ.filter fun j => HasLRAtLeast P.d0 P.d1 100 (T.sampleAssign x j)
    let Sun : Finset (Fin K) :=
      Finset.univ.filter fun j => IsUnsettled P.d0 P.d1 (T.sampleAssign x j)
    let Swrong : Finset (Fin K) :=
      Finset.univ.filter fun j => wrongSettled (T.sampleAssign x j)
    have hnc_good : Set.ncard {j : Fin K | HasLRAtLeast P.d0 P.d1 100 (T.sampleAssign x j)} =
        Sgood.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext j; simp [Sgood]
    have hnc_un : Set.ncard {j : Fin K | IsUnsettled P.d0 P.d1
        (finalState T (fun _ => PartialAssign.empty) x j)} = Sun.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext j; simp [Sun, hfinal_eq]
    have hcover : Finset.univ ⊆ Sgood ∪ (Sun ∪ Swrong) := by
      intro j _
      simp only [Finset.mem_union, Sgood, Sun, Swrong, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hu : IsUnsettled P.d0 P.d1 (T.sampleAssign x j)
      · exact Or.inr (Or.inl hu)
      · by_cases hwj : wrongSettled (T.sampleAssign x j)
        · exact Or.inr (Or.inr hwj)
        · left
          rw [hasLRAtLeast_iff]
          -- Settled and not wrong-settled implies `d1(ρ) > exp 100 * d0(ρ) ≥ 100 * d0(ρ)`.
          have hgt_lo : Real.exp (-100) * PartialAssign.mass P.d0 (T.sampleAssign x j) <
              PartialAssign.mass P.d1 (T.sampleAssign x j) := not_le.mp hwj
          have hpos1 : 0 < PartialAssign.mass P.d1 (T.sampleAssign x j) :=
            lt_of_le_of_lt (mul_nonneg (Real.exp_pos _).le (PartialAssign.mass_nonneg _ _)) hgt_lo
          by_cases hpos0 : 0 < PartialAssign.mass P.d0 (T.sampleAssign x j)
          · have hgt_hi : Real.exp 100 * PartialAssign.mass P.d0 (T.sampleAssign x j) <
                PartialAssign.mass P.d1 (T.sampleAssign x j) := by
              by_contra hle
              exact hu ⟨hpos0, hpos1, hgt_lo.le, not_lt.mp hle⟩
            nlinarith [PartialAssign.mass_nonneg P.d0 (T.sampleAssign x j)]
          · have h0 : PartialAssign.mass P.d0 (T.sampleAssign x j) = 0 :=
              le_antisymm (not_lt.mp hpos0) (PartialAssign.mass_nonneg _ _)
            rw [h0, mul_zero]; exact hpos1.le
    have hcard_le : K ≤ Sgood.card + Sun.card + Swrong.card := by
      calc K = (Finset.univ : Finset (Fin K)).card := by simp
        _ ≤ (Sgood ∪ (Sun ∪ Swrong)).card := Finset.card_le_card hcover
        _ ≤ Sgood.card + (Sun ∪ Swrong).card := Finset.card_union_le _ _
        _ ≤ Sgood.card + (Sun.card + Swrong.card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = Sgood.card + Sun.card + Swrong.card := by omega
    have hcard_leR : (K : ℝ) ≤ (Sgood.card : ℝ) + (Sun.card : ℝ) + (Swrong.card : ℝ) := by
      exact_mod_cast hcard_le
    have hun_le : (Sun.card : ℝ) ≤ 0.001 * (K : ℝ) := by
      have h1 : Sun.card < thresh := by rwa [← hnc_un]
      have h2 : 1000 * thresh ≤ K := by dsimp [thresh]; linarith
      have h3 : (1000 : ℝ) * (Sun.card : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (by omega : 1000 * Sun.card ≤ K)
      linarith
    have hwrong_le : (Swrong.card : ℝ) ≤ 0.01 * (K : ℝ) := not_lt.mp hw
    rw [hnc_good]
    linarith
  have hsum_good :
      (∑ x : Fin K × Fin n → A, (sampleProd P.d1 K x).toReal *
        if halted (finalState T (fun _ => PartialAssign.empty) x) then 1 else 0) -
      (∑ x : Fin K × Fin n → A, (sampleProd P.d1 K x).toReal *
        if (0.01 : ℝ) * (K : ℝ) <
          ((Finset.univ.filter fun j : Fin K => wrongSettled (T.sampleAssign x j)).card : ℝ)
        then 1 else 0) ≤
      ∑ x : Fin K × Fin n → A, (sampleProd P.d1 K x).toReal *
        if (1 - 0.1 : ℝ) * (K : ℝ) ≤
          (Set.ncard {j : Fin K | HasLRAtLeast P.d0 P.d1 100 (T.sampleAssign x j)} : ℝ)
        then 1 else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hh : halted (finalState T (fun _ => PartialAssign.empty) x)
    · by_cases hw : (0.01 : ℝ) * (K : ℝ) <
        ((Finset.univ.filter fun j : Fin K => wrongSettled (T.sampleAssign x j)).card : ℝ)
      · by_cases hg : (1 - 0.1 : ℝ) * (K : ℝ) ≤
          (Set.ncard {j : Fin K | HasLRAtLeast P.d0 P.d1 100 (T.sampleAssign x j)} : ℝ) <;>
          simp [hh, hw, hg]
      · have hg := hpoint_good x hh hw
        simp [hh, hw, hg]
    · by_cases hw : (0.01 : ℝ) * (K : ℝ) <
        ((Finset.univ.filter fun j : Fin K => wrongSettled (T.sampleAssign x j)).card : ℝ) <;>
        by_cases hg : (1 - 0.1 : ℝ) * (K : ℝ) ≤
          (Set.ncard {j : Fin K | HasLRAtLeast P.d0 P.d1 100 (T.sampleAssign x j)} : ℝ) <;>
        simp [hh, hw, hg]
  linarith

/-! ## Headline Equivalence: `Corr(f) = Θ(R(f))` (Theorem 1.2) -/

/-- Explicit multiplicative constant in the hard direction `R_{1/3}(f) ≤ C * Corr_{1/3}(f)` of
Theorem 1.2. -/
@[expose] def corrToRandConst : ℕ := 10 * bootstrapPhaseFactor * 130

/-- **Theorem 1.2 (Hard direction for partial Boolean functions)**:
For every partial Boolean function `f : PartialBoolFun n`,
`R_{1/3}(f) ≤ corrToRandConst * Corr_{1/3}(f)`. -/
theorem partialRandomizedComplexity_le_mul_corrComplexity {n : ℕ} (f : PartialBoolFun n) :
    partialRandomizedComplexity ((1 : ℝ≥0) / 3) f ≤
      corrToRandConst * corrComplexity (1 / 3 : ℝ) f := by
  classical
  let L₀ : ℕ := corrComplexity (1 / 3 : ℝ) f
  let L : ℕ := 130 * L₀
  let k : ℕ := max 1 L
  -- Step 1: Every `P : DistPair f` admits a depth-`≤ L` `(0.1, 25)`-overall booster on `k` samples.
  have hOverall : ∀ P : DistPair f,
      ∃ t : AlphabetDecisionTree (Fin k × Fin n) Bool Bool,
        t.depth ≤ L ∧ IsOverallLikelihoodBooster P.d0 P.d1 0.1 25 t := by
    intro P
    have hcorr_le : corrComplexityAt (1 / 3 : ℝ) P ≤ L₀ :=
      (corrComplexity_le_iff (by norm_num) L₀).mp le_rfl P
    have herr_amp : corrComplexityAt (0.001 : ℝ) P ≤ L := by
      have h13 : (1 / 3 : ℝ) = 1 / 2 - 1 / 6 := by norm_num
      have h13_le : corrComplexityAt (1 / 2 - 1 / 6 : ℝ) P ≤ L₀ := by rwa [← h13]
      obtain ⟨k0, hk0, t0, ht0, herr0⟩ :=
        (corrComplexityAt_le_iff (by norm_num) P L₀).mp h13_le
      obtain ⟨T, hTd, hTerr⟩ := exists_amplified_kCorr (m := 130) t0 (by norm_num) herr0
      have hexp_le : Real.exp (-2 * (130 : ℝ) * (1 / 6 : ℝ) ^ 2) ≤ (0.001 : ℝ) := by
        have h7 : (7 : ℝ) ≤ 2 * (130 : ℝ) * (1 / 6 : ℝ) ^ 2 := by norm_num
        have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow : (2.7 : ℝ) ^ 7 ≤ Real.exp 7 := by
          have h1 : (Real.exp 1) ^ 7 = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
          rw [← h1]
          exact pow_le_pow_left₀ (by norm_num) he1 7
        have h1000 : (1000 : ℝ) ≤ (2.7 : ℝ) ^ 7 := by norm_num
        have hge : (1000 : ℝ) ≤ Real.exp (2 * (130 : ℝ) * (1 / 6 : ℝ) ^ 2) :=
          (h1000.trans hpow).trans (Real.exp_le_exp.mpr h7)
        have hneg : -2 * (130 : ℝ) * (1 / 6 : ℝ) ^ 2 = -(2 * (130 : ℝ) * (1 / 6 : ℝ) ^ 2) := by ring
        rw [hneg, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      refine (corrComplexityAt_le_iff (by norm_num) P L).mpr
        ⟨130 * k0, by omega, T, hTd.trans (Nat.mul_le_mul_left 130 ht0), hTerr.trans hexp_le⟩
    have hk_le : kCorrComplexity (0.001 : ℝ) P k ≤ L :=
      kCorrComplexity_max_one_le (by norm_num) P herr_amp
    obtain ⟨t, htd, hterr⟩ := (kCorrComplexity_le_iff (by norm_num) P (le_max_left 1 L) L).mp hk_le
    have h0 : acceptProb t (sampleProd P.d0 k) ≤ 0.002 := by
      rw [distinguishError_eq] at hterr
      have h1 := acceptProb_le_one t (sampleProd P.d1 k)
      linarith
    have h1 : 1 - 0.002 ≤ acceptProb t (sampleProd P.d1 k) := by
      rw [distinguishError_eq] at hterr
      have h0nn := acceptProb_nonneg t (sampleProd P.d0 k)
      linarith
    have hboost := corollary_3_6_overallLikelihoodBooster_of_distinguisher (M := 25) (by norm_num)
      h0 h1
    refine ⟨t, htd, ?_⟩
    rw [isOverallLikelihoodBooster_iff, isLikelihoodBooster_iff] at hboost ⊢
    linarith
  -- Step 2: Apply Yao's minimax (`partialRandomizedComplexity_le_iff_forall_dist`).
  rw [partialRandomizedComplexity_le_iff_forall_dist]
  intro μ hμ
  let m0 : ℝ := (μ.toOuterMeasure {x : Cslib.BitString n | f x = some false}).toReal
  let m1 : ℝ := (μ.toOuterMeasure {x : Cslib.BitString n | f x = some true}).toReal
  have hm0_nn : 0 ≤ m0 := ENNReal.toReal_nonneg
  have hm1_nn : 0 ≤ m1 := ENNReal.toReal_nonneg
  have hm_sum : m0 + m1 = 1 := by
    dsimp [m0, m1]
    rw [toOuterMeasure_toReal_eq_sum, toOuterMeasure_toReal_eq_sum, ← Finset.sum_add_distrib]
    conv_rhs => rw [← Cslib.Probability.PMF.sum_toReal μ]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ μ.support
    · have hs := hμ x hx
      cases hfx : f x with
      | none => simp [hfx] at hs
      | some b => cases b <;> simp
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]
  -- Trivial cases when `m0 = 0` or `m1 = 0`.
  by_cases hm0 : m0 = 0
  · refine ⟨Cslib.DecisionTree.leaf true, by simp, ?_⟩
    rw [randomizedCost_distributionalError_eq_sum]
    have h0 : (∑ x : Cslib.BitString n, (μ x).toReal *
        if f x = some true then 0 else 1) ≤ m0 := by
      dsimp [m0]; rw [toOuterMeasure_toReal_eq_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ μ.support
      · have hs := hμ x hx
        cases hfx : f x with
        | none => simp [hfx] at hs
        | some b => cases b <;> simp
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]
    have h13 : (0 : ℝ) ≤ ((1 : ℝ≥0) / 3 : ℝ≥0) := by positivity
    simp only [Cslib.DecisionTree.eval]
    exact h0.trans (by linarith)
  by_cases hm1 : m1 = 0
  · refine ⟨Cslib.DecisionTree.leaf false, by simp, ?_⟩
    rw [randomizedCost_distributionalError_eq_sum]
    have h0 : (∑ x : Cslib.BitString n, (μ x).toReal *
        if f x = some false then 0 else 1) ≤ m1 := by
      dsimp [m1]; rw [toOuterMeasure_toReal_eq_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ μ.support
      · have hs := hμ x hx
        cases hfx : f x with
        | none => simp [hfx] at hs
        | some b => cases b <;> simp
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]
    have h13 : (0 : ℝ) ≤ ((1 : ℝ≥0) / 3 : ℝ≥0) := by positivity
    simp only [Cslib.DecisionTree.eval]
    exact h0.trans (by linarith)
  -- Main case: both `m0 > 0` and `m1 > 0`. Condition `μ` on `f⁻¹(0)` and `f⁻¹(1)`.
  have hm0_pos : 0 < m0 := lt_of_le_of_ne hm0_nn (Ne.symm hm0)
  have hm1_pos : 0 < m1 := lt_of_le_of_ne hm1_nn (Ne.symm hm1)
  let mkCond (b : Bool) (mb : ℝ) (hmb : 0 < mb)
      (hdef : mb = (μ.toOuterMeasure {x | f x = some b}).toReal) : PMF (Cslib.BitString n) :=
    PMF.ofFintype
      (fun x => if f x = some b then ENNReal.ofReal ((μ x).toReal / mb) else 0) (by
        have hsum : ∑ x : Cslib.BitString n,
            (if f x = some b then (μ x).toReal / mb else 0) = 1 := by
          have h1 : (∑ x : Cslib.BitString n, if f x = some b then (μ x).toReal / mb else 0) =
              (∑ x : Cslib.BitString n, if f x = some b then (μ x).toReal else 0) / mb := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
          rw [h1, ← toOuterMeasure_toReal_eq_sum, ← hdef, div_self hmb.ne']
        have hof : ∑ x : Cslib.BitString n,
            (if f x = some b then ENNReal.ofReal ((μ x).toReal / mb) else 0) =
            ENNReal.ofReal (∑ x : Cslib.BitString n,
              if f x = some b then (μ x).toReal / mb else 0) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun x _ => by
            split_ifs
            · exact div_nonneg ENNReal.toReal_nonneg hmb.le
            · exact le_rfl]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
        rw [hof, hsum, ENNReal.ofReal_one])
  let d0 := mkCond false m0 hm0_pos rfl
  let d1 := mkCond true m1 hm1_pos rfl
  have hd_supp (b : Bool) (mb : ℝ) (hmb : 0 < mb)
      (hdef : mb = (μ.toOuterMeasure {x | f x = some b}).toReal)
      (x : Cslib.BitString n) (hx : x ∈ (mkCond b mb hmb hdef).support) : f x = some b := by
    rw [PMF.mem_support_iff] at hx
    dsimp [mkCond] at hx
    by_contra hne
    simp [hne] at hx
  let P : DistPair f :=
    { d0 := d0
      d1 := d1
      supp_d0 := hd_supp false m0 hm0_pos rfl
      supp_d1 := hd_supp true m1 hm1_pos rfl }
  -- Step 3: Theorem 4.1 → Lemma 3.7 → Lemma 3.4.
  let K : ℕ := 1000 * k * (Fintype.card Bool + 1) ^ n
  have hK_pos : 1 ≤ K := by
    have h1 : 1 ≤ (Fintype.card Bool + 1) ^ n := Nat.one_le_pow n _ (Nat.succ_pos _)
    have h2 : 1 ≤ k := le_max_left 1 L
    exact Nat.mul_pos (Nat.mul_pos (by decide) h2) h1
  obtain ⟨T_uni, hT_uni_d, hT_uni_b⟩ :=
    theorem_4_1_bootstrap_uniform (K := K) (le_max_left 1 L) le_rfl hOverall P
  obtain ⟨T_single, hT_single_d, hT_single_b⟩ :=
    lemma_3_7_likelihoodBooster_of_uniform hK_pos (C := 10) (by norm_num) (by norm_num) hT_uni_b
  obtain ⟨t', ht'_d, ht'_1, ht'_0⟩ :=
    lemma_3_4_distinguisher_of_likelihoodBooster (by norm_num) hT_single_b
  have hdepth_le : t'.depth ≤ corrToRandConst * L₀ := by
    rw [ht'_d]
    have hK_R : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hcast : (T_single.depth : ℝ) ≤ (corrToRandConst * L₀ : ℕ) := by
      calc (T_single.depth : ℝ)
          ≤ 10 * (T_uni.depth : ℝ) / (K : ℝ) := hT_single_d
        _ ≤ 10 * ((bootstrapPhaseFactor * K * L : ℕ) : ℝ) / (K : ℝ) := by
            apply div_le_div_of_nonneg_right _ hK_R.le
            exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hT_uni_d) (by norm_num)
        _ = (corrToRandConst * L₀ : ℕ) := by
            dsimp [corrToRandConst, L]
            push_cast
            field_simp [hK_R.ne']
    exact_mod_cast hcast
  refine ⟨t'.toDecisionTree, by rw [AlphabetDecisionTree.depth_toDecisionTree]; exact hdepth_le, ?_⟩
  rw [randomizedCost_distributionalError_eq_sum]
  have hdecomp :
      (∑ x : Cslib.BitString n, (μ x).toReal *
        if f x = some (t'.toDecisionTree.eval x) then 0 else 1) =
      m0 * acceptProb t' d0 + m1 * (1 - acceptProb t' d1) := by
    rw [← rejectProb_eq_one_sub, acceptProb_eq_sum]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [AlphabetDecisionTree.eval_toDecisionTree]
    have hd0_val : (d0 x).toReal = if f x = some false then (μ x).toReal / m0 else 0 := by
      dsimp [d0, mkCond]
      split_ifs
      · exact ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hm0_pos.le)
      · simp
    have hd1_val : (d1 x).toReal = if f x = some true then (μ x).toReal / m1 else 0 := by
      dsimp [d1, mkCond]
      split_ifs
      · exact ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hm1_pos.le)
      · simp
    rw [hd0_val, hd1_val]
    by_cases hx : x ∈ μ.support
    · have hs := hμ x hx
      cases hfx : f x with
      | none => simp [hfx] at hs
      | some b =>
        cases b <;> cases ht : t'.eval x <;> simp <;>
          field_simp [hm0_pos.ne', hm1_pos.ne']
    · have h0 : (μ x).toReal = 0 := by simp [(PMF.apply_eq_zero_iff _ _).mpr hx]
      simp [h0]
  rw [hdecomp]
  have h13 : (((1 : ℝ≥0) / 3 : ℝ≥0) : ℝ) = 1 / 3 := by push_cast; norm_num
  rw [h13]
  have herr_le : m0 * acceptProb t' d0 + m1 * (1 - acceptProb t' d1) ≤
      m0 * (1 / 100) + m1 * (0.1 + 0.1 + 1 / 10) := by
    have hA := mul_le_mul_of_nonneg_left ht'_0 hm0_nn
    have hB : m1 * (1 - acceptProb t' d1) ≤ m1 * (0.1 + 0.1 + 1 / 10) :=
      mul_le_mul_of_nonneg_left (by linarith) hm1_nn
    linarith
  nlinarith

/-- **Theorem 1.2 (Full equivalence for partial Boolean functions)**:
For every partial Boolean function `f : PartialBoolFun n`,
`Corr_{1/3}(f) ≤ R_{1/3}(f) ≤ corrToRandConst * Corr_{1/3}(f)`. -/
theorem theorem_1_2_corr_eq_theta_randomized {n : ℕ} (f : PartialBoolFun n) :
    corrComplexity (1 / 3 : ℝ) f ≤ partialRandomizedComplexity ((1 : ℝ≥0) / 3) f ∧
      partialRandomizedComplexity ((1 : ℝ≥0) / 3) f ≤
        corrToRandConst * corrComplexity (1 / 3 : ℝ) f :=
  ⟨by
    have h13 : (((1 : ℝ≥0) / 3 : ℝ≥0) : ℝ) = 1 / 3 := by push_cast; norm_num
    simpa [h13] using corrComplexity_le_partialRandomizedComplexity ((1 : ℝ≥0) / 3) f,
   partialRandomizedComplexity_le_mul_corrComplexity f⟩

/-- **Theorem 1.2 (Total Boolean functions, stated directly in terms of
`Cslib.QueryComplexity.randomizedComplexity`)**:
For every total Boolean function `f : Cslib.BooleanFunction n`,
`Corr_{1/3}(f) ≤ R_{1/3}(f) ≤ corrToRandConst * Corr_{1/3}(f)`. -/
theorem theorem_1_2_total {n : ℕ} (f : Cslib.BooleanFunction n) :
    corrComplexity (1 / 3 : ℝ) (ofTotal f) ≤
        Cslib.QueryComplexity.randomizedComplexity ((1 : ℝ≥0) / 3) f ∧
      Cslib.QueryComplexity.randomizedComplexity ((1 : ℝ≥0) / 3) f ≤
        corrToRandConst * corrComplexity (1 / 3 : ℝ) (ofTotal f) := by
  rw [← partialRandomizedComplexity_ofTotal_eq]
  exact theorem_1_2_corr_eq_theta_randomized (ofTotal f)

end Papers.lipics_icalp_2020_9

