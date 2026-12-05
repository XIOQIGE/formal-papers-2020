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

public import Mathlib.Probability.Process.Stopping

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.NNRat.Encodable

/-!
# Raw-Filtration Hitting Stopping Time

Constructs the hitting time `rawHittingTime` of `[c, ∞)` before horizon `T` for a real-valued
adapted continuous process on an arbitrary raw filtration `ℱ` (without right-continuity or
completeness), together with its stopping-time property, strict positivity, pre-stopping bound,
and threshold event comparison (`arXiv:2001.01098v5`, proof of `\label{th:convergence}` Part (i)).

## Main declarations

- `Papers.arxiv_2001_01098.rawHittingTime`, `rawHittingTime_def`
- `Papers.arxiv_2001_01098.isStoppingTime_rawHittingTime`
- `Papers.arxiv_2001_01098.pos_and_le_rawHittingTime`
- `Papers.arxiv_2001_01098.rawHittingTime_lt_bound`
- `Papers.arxiv_2001_01098.rawHittingTime_le_sSup`
- `Papers.arxiv_2001_01098.rawHittingTime_eq_horizon_of_lt`

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`, lines 1828–1842).
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

private def rawS_rat {Ω : Type*} (Y_raw : ℝ≥0 → Ω → ℝ) (r : ℚ≥0) (ω : Ω) : ℝ :=
  ⨆ q : ℚ≥0, if q ≤ r then Y_raw q ω else 0

private def rawU_uc {Ω : Type*} (Y_raw : ℝ≥0 → Ω → ℝ) (r : ℚ≥0) (ω : Ω) : Prop :=
  ∀ m : ℕ, ∃ k : ℕ, ∀ p q : ℚ≥0, p ≤ r → q ≤ r →
    dist (p : ℝ) (q : ℝ) < 1 / ((k : ℝ) + 1) → |Y_raw p ω - Y_raw q ω| ≤ 1 / ((m : ℝ) + 1)

private def rawP_stop {Ω : Type*} (Y_raw : ℝ≥0 → Ω → ℝ) (c : ℝ) (t : ℝ≥0) (ω : Ω) : Prop :=
  ∀ n : ℕ, ∃ r : ℚ≥0, (r : ℝ≥0) ≤ t ∧ rawU_uc Y_raw r ω ∧
    c * (1 - 1 / ((n : ℝ) + 2)) ≤ rawS_rat Y_raw r ω

/-- Raw-filtration hitting stopping time of `[c, ∞)` before horizon `T`, defined via the
countable rational running supremum `rawS_rat` and rational uniform-continuity modulus `rawU_uc`,
requiring neither right-continuity nor completeness of `ℱ`. -/
def rawHittingTime {Ω : Type*} (Y_raw : ℝ≥0 → Ω → ℝ) (c : ℝ) (T : ℝ≥0) (ω : Ω) :
    WithTop ℝ≥0 := by
  classical
  exact if ∃ t ≤ T, rawP_stop Y_raw c t ω then
    ((sInf {t : ℝ≥0 | rawP_stop Y_raw c t ω} : ℝ≥0) : WithTop ℝ≥0) else (T : WithTop ℝ≥0)

/-- Definitional expansion of `rawHittingTime`. -/
theorem rawHittingTime_def {Ω : Type*} (Y_raw : ℝ≥0 → Ω → ℝ) (c : ℝ) (T : ℝ≥0) (ω : Ω) :
    rawHittingTime Y_raw c T ω =
      let S_rat := fun (r : ℚ≥0) ω' ↦ ⨆ q : ℚ≥0, if q ≤ r then Y_raw q ω' else 0
      let U_uc := fun (r : ℚ≥0) ω' ↦ ∀ m : ℕ, ∃ k : ℕ, ∀ p q : ℚ≥0, p ≤ r → q ≤ r →
        dist (p : ℝ) (q : ℝ) < 1 / ((k : ℝ) + 1) → |Y_raw p ω' - Y_raw q ω'| ≤ 1 / ((m : ℝ) + 1)
      let P_stop := fun (t : ℝ≥0) ω' ↦ ∀ n : ℕ, ∃ r : ℚ≥0, (r : ℝ≥0) ≤ t ∧ U_uc r ω' ∧
        c * (1 - 1 / ((n : ℝ) + 2)) ≤ S_rat r ω'
      @ite (WithTop ℝ≥0) (∃ t ≤ T, P_stop t ω) (Classical.propDecidable _)
        ((sInf {t : ℝ≥0 | P_stop t ω} : ℝ≥0) : WithTop ℝ≥0) (T : WithTop ℝ≥0) := by
  unfold rawHittingTime rawP_stop rawU_uc rawS_rat; rfl

private lemma rawHittingTime_eq {Ω : Type*} (Y_raw : ℝ≥0 → Ω → ℝ) (c : ℝ) (T : ℝ≥0) (ω : Ω) :
    rawHittingTime Y_raw c T ω =
      @ite (WithTop ℝ≥0) (∃ t ≤ T, rawP_stop Y_raw c t ω) (Classical.propDecidable _)
        ((sInf {t : ℝ≥0 | rawP_stop Y_raw c t ω} : ℝ≥0) : WithTop ℝ≥0) (T : WithTop ℝ≥0) := by
  unfold rawHittingTime; rfl

private lemma rawU_uc_mono {Ω : Type*} {Y_raw : ℝ≥0 → Ω → ℝ} {r r' : ℚ≥0} {ω : Ω}
    (hrr' : r ≤ r') (huc : rawU_uc Y_raw r' ω) : rawU_uc Y_raw r ω := fun m ↦
  let ⟨k, hk⟩ := huc m; ⟨k, fun p q hp hq ↦ hk p q (hp.trans hrr') (hq.trans hrr')⟩

private lemma rawS_rat_bddAbove {Ω : Type*} {Y_raw : ℝ≥0 → Ω → ℝ} {M : ℝ}
    (hY_bd : ∀ t ω, 0 ≤ Y_raw t ω ∧ Y_raw t ω ≤ M) (r : ℚ≥0) (ω : Ω) :
    BddAbove (range fun q : ℚ≥0 ↦ if q ≤ r then Y_raw q ω else 0) :=
  ⟨M, by
    rintro _ ⟨q, rfl⟩; dsimp only; split_ifs
    exacts [(hY_bd q ω).2, (hY_bd 0 ω).1.trans (hY_bd 0 ω).2]⟩

private lemma rawS_rat_zero {Ω : Type*} {Y_raw : ℝ≥0 → Ω → ℝ}
    (hY0 : ∀ ω, Y_raw 0 ω = 0) (ω : Ω) : rawS_rat Y_raw 0 ω = 0 := by
  have heq : (fun q : ℚ≥0 ↦ if q ≤ 0 then Y_raw q ω else 0) = 0 := funext fun q ↦ by
    by_cases hq : q ≤ 0
    · obtain rfl : q = 0 := le_antisymm hq zero_le; simp [hY0 ω]
    · exact ite_eq_right hq
  unfold rawS_rat; rw [heq]; exact ciSup_const

private lemma rawHittingTime_le_horizon {Ω : Type*} (Y_raw : ℝ≥0 → Ω → ℝ) (c : ℝ) (T : ℝ≥0)
    (ω : Ω) : rawHittingTime Y_raw c T ω ≤ T := by
  rw [rawHittingTime_eq]; split_ifs with h
  · exact WithTop.coe_le_coe.mpr
      ((csInf_le (OrderBot.bddBelow _) h.choose_spec.2).trans h.choose_spec.1)
  · exact le_rfl

private lemma rawHittingTime_le_iff_of_lt {Ω : Type*} {Y_raw : ℝ≥0 → Ω → ℝ} {M c : ℝ}
    (hY_bd : ∀ t ω, 0 ≤ Y_raw t ω ∧ Y_raw t ω ≤ M) (hY0 : ∀ ω, Y_raw 0 ω = 0)
    (hc : 0 < c) {T t : ℝ≥0} (htT : t < T) (ω : Ω) :
    rawHittingTime Y_raw c T ω ≤ (t : WithTop ℝ≥0) ↔ rawP_stop Y_raw c t ω := by
  classical
  refine ⟨fun hle ↦ ?_, fun hPt ↦ by
    rw [rawHittingTime_eq, ite_eq_left ⟨t, htT.le, hPt⟩, WithTop.coe_le_coe]
    exact csInf_le (OrderBot.bddBelow _) hPt⟩
  have hhit : ∃ s ≤ T, rawP_stop Y_raw c s ω := by
    by_contra hno; rw [rawHittingTime_eq, ite_eq_right hno, WithTop.coe_le_coe] at hle
    exact htT.not_ge hle
  have hsInf : sInf {s : ℝ≥0 | rawP_stop Y_raw c s ω} ≤ t := by
    rwa [rawHittingTime_eq, ite_eq_left hhit, WithTop.coe_le_coe] at hle
  have hne : {s : ℝ≥0 | rawP_stop Y_raw c s ω}.Nonempty := ⟨hhit.choose, hhit.choose_spec.2⟩
  intro n; let n' := 2 * n + 2
  have hgap : (1 : ℝ) / ((n' : ℝ) + 2) = 1 / (2 * ((n : ℝ) + 2)) := by
    dsimp [n']; push_cast; ring
  have h_le (r : ℚ≥0) (hr : (r : ℝ≥0) ≤ t) (huc : rawU_uc Y_raw r ω)
      (hS : c * (1 - 1 / ((n' : ℝ) + 2)) ≤ rawS_rat Y_raw r ω) :
      ∃ r' : ℚ≥0, (r' : ℝ≥0) ≤ t ∧ rawU_uc Y_raw r' ω ∧
        c * (1 - 1 / ((n : ℝ) + 2)) ≤ rawS_rat Y_raw r' ω :=
    ⟨r, hr, huc, le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (one_div_le_one_div_of_le (by positivity) (by norm_cast; omega)) 1) hc.le) hS⟩
  obtain ⟨s₀, hs₀P, -⟩ :=
    exists_lt_of_csInf_lt hne (hsInf.trans_lt (lt_add_of_pos_right t zero_lt_one))
  obtain ⟨r₀, -, huc₀, hS₀⟩ := hs₀P n'
  by_cases hr₀ : (r₀ : ℝ≥0) ≤ t
  · exact h_le r₀ hr₀ huc₀ hS₀
  · have ht_r₀ : t < (r₀ : ℝ≥0) := lt_of_not_ge hr₀
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < c / (2 * ((n : ℝ) + 2)) by positivity)
    obtain ⟨k, hk⟩ := huc₀ m
    let δ : ℝ := min ((r₀ : ℝ) - t) (1 / (2 * ((k : ℝ) + 1)))
    have hδ : 0 < δ := lt_min (sub_pos.mpr (NNReal.coe_lt_coe.mpr ht_r₀)) (by positivity)
    obtain ⟨s₁, hs₁P, hs₁_ub⟩ :=
      exists_lt_of_csInf_lt hne (hsInf.trans_lt (lt_add_of_pos_right t (Real.toNNReal_pos.mpr hδ)))
    obtain ⟨r₁, hr₁s, -, hS₁⟩ := hs₁P n'
    by_cases hr₁ : (r₁ : ℝ≥0) ≤ t
    · exact h_le r₁ hr₁ (rawU_uc_mono (NNRat.cast_le.mp (hr₁.trans ht_r₀.le)) huc₀) hS₁
    · have ht_r₁ : t < (r₁ : ℝ≥0) := lt_of_not_ge hr₁
      have hs₁_r : (s₁ : ℝ) < (t : ℝ) + δ := by
        simpa [NNReal.coe_add, Real.coe_toNNReal _ hδ.le] using NNReal.coe_lt_coe.mpr hs₁_ub
      have hr₁_lt : r₁ < r₀ := NNRat.cast_lt.mp ((NNReal.coe_le_coe.mpr hr₁s).trans_lt
        (hs₁_r.trans_le (by linarith [min_le_left ((r₀ : ℝ) - t) (1 / (2 * ((k : ℝ) + 1)))])))
      have hr₁_cl : (r₁ : ℝ) < (t : ℝ) + 1 / (2 * ((k : ℝ) + 1)) :=
        (NNReal.coe_le_coe.mpr hr₁s).trans_lt
          (hs₁_r.trans_le (by linarith [min_le_right ((r₀ : ℝ) - t) (1 / (2 * ((k : ℝ) + 1)))]))
      rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht_pos
      · have hS₁_bd : rawS_rat Y_raw r₁ ω ≤ c / (2 * ((n : ℝ) + 2)) := ciSup_le fun q ↦ by
          by_cases hq : q ≤ r₁
          · rw [ite_eq_left hq]
            have hqd : dist (q : ℝ) ((0 : ℚ≥0) : ℝ) < 1 / ((k : ℝ) + 1) := by
              rw [NNRat.cast_zero, Real.dist_eq, sub_zero, abs_of_nonneg (NNRat.cast_nonneg q)]
              rw [NNReal.coe_zero, zero_add] at hr₁_cl
              exact ((NNRat.cast_le.mpr hq).trans_lt hr₁_cl).trans
                (one_div_lt_one_div_of_lt (by positivity) (by linarith))
            have hk0 := hk q 0 (hq.trans hr₁_lt.le) zero_le hqd
            rw [NNRat.cast_zero, hY0 ω, sub_zero, abs_of_nonneg (hY_bd q ω).1] at hk0
            exact hk0.trans hm.le
          · rw [ite_eq_right hq]; positivity
        have h2 : c / (2 * ((n : ℝ) + 2)) ≤ c / 4 :=
          div_le_div_of_nonneg_left hc.le (by norm_num) (by linarith)
        have h1 : c - c / (2 * ((n : ℝ) + 2)) ≤ c / (2 * ((n : ℝ) + 2)) := by
          have := hS₁.trans hS₁_bd
          rw [hgap] at this
          linarith [show c * (1 - 1 / (2 * ((n : ℝ) + 2))) = c - c / (2 * ((n : ℝ) + 2)) by ring]
        linarith
      · obtain ⟨r_rat, hlo_r, hr_t⟩ := exists_rat_btwn
          (max_lt (NNReal.coe_pos.mpr ht_pos) (sub_lt_self (t : ℝ) (by positivity)) :
            max (0 : ℝ) ((t : ℝ) - 1 / (2 * ((k : ℝ) + 1))) < (t : ℝ))
        let r : ℚ≥0 := ⟨r_rat, Rat.cast_nonneg.mp ((le_max_left (0 : ℝ) _).trans hlo_r.le)⟩
        have hr_r₁ : r < r₁ := NNRat.cast_lt.mp (hr_t.trans (NNReal.coe_lt_coe.mpr ht_r₁))
        have hr_gt : (t : ℝ) - 1 / (2 * ((k : ℝ) + 1)) < (r : ℝ) :=
          (le_max_right 0 _).trans_lt hlo_r
        refine ⟨r, NNReal.coe_le_coe.mp hr_t.le, rawU_uc_mono (hr_r₁.le.trans hr₁_lt.le) huc₀, ?_⟩
        have hS₁_le : rawS_rat Y_raw r₁ ω ≤ rawS_rat Y_raw r ω + c / (2 * ((n : ℝ) + 2)) :=
          ciSup_le fun q ↦ by
            by_cases hq1 : q ≤ r₁
            · rw [ite_eq_left hq1]; by_cases hqr : q ≤ r
              · exact le_add_of_le_of_nonneg
                  (le_ciSup_of_le (rawS_rat_bddAbove hY_bd r ω) q (by rw [ite_eq_left hqr]))
                  (by positivity)
              · push Not at hqr
                have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
                have hdist : dist (q : ℝ) (r : ℝ) < 1 / ((k : ℝ) + 1) := by
                  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (NNRat.cast_lt.mpr hqr))]
                  have hqr₁ : (q : ℝ) ≤ (r₁ : ℝ) := NNRat.cast_le.mpr hq1
                  have h2 : (1 : ℝ) / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) =
                      1 / ((k : ℝ) + 1) := by field_simp [hk0]; ring
                  linarith
                have hkd := hk q r (hq1.trans hr₁_lt.le) (hr_r₁.le.trans hr₁_lt.le) hdist
                have hYr :=
                  le_ciSup_of_le (rawS_rat_bddAbove hY_bd r ω) r (by rw [ite_eq_left le_rfl])
                change Y_raw r ω ≤ rawS_rat Y_raw r ω at hYr
                linarith [(abs_le.mp hkd).2, hm.le]
            · rw [ite_eq_right hq1]
              have hYr0 : 0 ≤ rawS_rat Y_raw r ω := (hY_bd 0 ω).1.trans
                (le_ciSup_of_le (rawS_rat_bddAbove hY_bd r ω) 0 (by rw [ite_eq_left zero_le]; simp))
              linarith [show 0 ≤ c / (2 * ((n : ℝ) + 2)) by positivity]
        rw [hgap] at hS₁
        linarith [show c * (1 - 1 / ((n : ℝ) + 2)) =
          c * (1 - 1 / (2 * ((n : ℝ) + 2))) - c / (2 * ((n : ℝ) + 2)) by field_simp; ring]

/-- `rawHittingTime Y_raw c T` is an `ℱ`-stopping time on ANY raw filtration `ℱ`. -/
theorem isStoppingTime_rawHittingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {Y_raw : ℝ≥0 → Ω → ℝ} {M c : ℝ}
    (hY_meas : ∀ t, Measurable[ℱ t] (Y_raw t)) (hY_bd : ∀ t ω, 0 ≤ Y_raw t ω ∧ Y_raw t ω ≤ M)
    (hY0 : ∀ ω, Y_raw 0 ω = 0) (hc : 0 < c) (T : ℝ≥0) :
    IsStoppingTime ℱ (rawHittingTime Y_raw c T) := fun t ↦ by
  by_cases htT : T ≤ t
  · have huniv : {ω | rawHittingTime Y_raw c T ω ≤ (t : WithTop ℝ≥0)} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun ω ↦
        (rawHittingTime_le_horizon Y_raw c T ω).trans (WithTop.coe_le_coe.mpr htT)
    exact huniv ▸ MeasurableSet.univ
  · push Not at htT
    have heq : {ω | rawHittingTime Y_raw c T ω ≤ (t : WithTop ℝ≥0)} =
        ⋂ n : ℕ, ⋃ r ∈ {r : ℚ≥0 | (r : ℝ≥0) ≤ t},
          ({ω | rawU_uc Y_raw r ω} ∩
            {ω | c * (1 - 1 / ((n : ℝ) + 2)) ≤ rawS_rat Y_raw r ω}) := by
      ext ω; rw [mem_ofPred_eq, rawHittingTime_le_iff_of_lt hY_bd hY0 hc htT ω]
      simp only [rawP_stop, mem_iInter, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h n ↦ let ⟨r, h1, h2, h3⟩ := h n; ⟨r, h1, h2, h3⟩,
        fun h n ↦ let ⟨r, h1, h2, h3⟩ := h n; ⟨r, h1, h2, h3⟩⟩
    rw [heq]; refine MeasurableSet.iInter fun n ↦ MeasurableSet.biUnion (to_countable _)
      fun r hrt ↦ MeasurableSet.inter ?_ ?_
    · have h_uc : {ω | rawU_uc Y_raw r ω} = ⋂ m : ℕ, ⋃ k : ℕ, ⋂ p : ℚ≥0, ⋂ (_ : p ≤ r),
          ⋂ q : ℚ≥0, ⋂ (_ : q ≤ r), ⋂ (_ : dist (p : ℝ) (q : ℝ) < 1 / ((k : ℝ) + 1)),
            {ω | |Y_raw p ω - Y_raw q ω| ≤ 1 / ((m : ℝ) + 1)} := by
        ext ω; simp only [rawU_uc, mem_ofPred_eq, mem_iInter, mem_iUnion]
        exact ⟨fun h m ↦ let ⟨k, hk⟩ := h m; ⟨k, fun p _ q _ hd ↦ hk p q ‹_› ‹_› hd⟩,
          fun h m ↦ let ⟨k, hk⟩ := h m; ⟨k, fun p q hp hq hd ↦ hk p hp q hq hd⟩⟩
      rw [h_uc]; refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun k ↦
        MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun hp ↦ MeasurableSet.iInter fun q ↦
        MeasurableSet.iInter fun hq ↦ MeasurableSet.iInter fun _ ↦ measurableSet_le
        (continuous_abs.measurable.comp (((hY_meas p).mono (ℱ.mono ((NNRat.cast_le.mpr hp).trans
          hrt)) le_rfl).sub ((hY_meas q).mono (ℱ.mono ((NNRat.cast_le.mpr hq).trans hrt)) le_rfl)))
        measurable_const
    · let b := c * (1 - 1 / ((n : ℝ) + 2))
      have h_S : {ω | b ≤ rawS_rat Y_raw r ω} = ⋂ k : ℕ, ⋃ q : ℚ≥0,
          {ω | b - 1 / ((k : ℝ) + 1) < if q ≤ r then Y_raw q ω else 0} := by
        ext ω; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]; refine ⟨fun hb k ↦
          exists_lt_of_lt_ciSup (lt_of_lt_of_le (sub_lt_self b (by positivity)) hb),
          fun hall ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨q, hq⟩ := hall k
        have hq_le := le_ciSup_of_le (rawS_rat_bddAbove hY_bd r ω) q le_rfl
        change b - 1 / ((k : ℝ) + 1) < _ at hq; change _ ≤ rawS_rat Y_raw r ω at hq_le; linarith
      rw [h_S]; refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun q ↦
        measurableSet_lt measurable_const ?_
      by_cases hqr : q ≤ r
      · simp only [hqr, ↓reduceIte]
        exact (hY_meas q).mono (ℱ.mono ((NNRat.cast_le.mpr hqr).trans hrt)) le_rfl
      · simp only [hqr, ↓reduceIte]; exact measurable_const

/-- `rawHittingTime Y_raw c T` lies strictly above `0` and at most `T`. -/
theorem pos_and_le_rawHittingTime {Ω : Type*} {Y_raw : ℝ≥0 → Ω → ℝ} {M c : ℝ}
    (hY_bd : ∀ t ω, 0 ≤ Y_raw t ω ∧ Y_raw t ω ≤ M) (hY0 : ∀ ω, Y_raw 0 ω = 0)
    (hc : 0 < c) {T : ℝ≥0} (hT : 0 < T) (ω : Ω) :
    0 < rawHittingTime Y_raw c T ω ∧ rawHittingTime Y_raw c T ω ≤ T := by
  refine ⟨?_, rawHittingTime_le_horizon Y_raw c T ω⟩
  by_contra hle; push Not at hle
  obtain ⟨r, hr, -, hS⟩ := ((rawHittingTime_le_iff_of_lt hY_bd hY0 hc hT ω).mp hle) 0
  have hr0 : r = 0 := le_antisymm (by exact_mod_cast hr) zero_le
  rw [hr0, rawS_rat_zero hY0 ω] at hS; norm_num at hS; linarith

private lemma rawU_uc_of_continuous {Ω : Type*} {Y_raw : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcω : Continuous (fun t ↦ Y_raw t ω)) (r : ℚ≥0) : rawU_uc Y_raw r ω := fun m ↦ by
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ≥0)) (b := r)).uniformContinuousOn_of_continuous hcω.continuousOn)
    (1 / ((m : ℝ) + 1)) (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨k, fun p q hp hq hdpq ↦ (hdist (p : ℝ≥0) ⟨zero_le, NNRat.cast_le.mpr hp⟩
    (q : ℝ≥0) ⟨zero_le, NNRat.cast_le.mpr hq⟩ ?_).le⟩
  rw [NNReal.dist_eq]; exact hdpq.trans hk

/-- Strictly before `rawHittingTime Y_raw c T ω`, continuous paths remain strictly below `c`. -/
theorem rawHittingTime_lt_bound {Ω : Type*} {Y_raw : ℝ≥0 → Ω → ℝ} {M c : ℝ}
    (hY_bd : ∀ t ω, 0 ≤ Y_raw t ω ∧ Y_raw t ω ≤ M) (hY0 : ∀ ω, Y_raw 0 ω = 0)
    (hc : 0 < c) {T : ℝ≥0} {ω : Ω} (hcω : Continuous (fun t ↦ Y_raw t ω))
    {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) < rawHittingTime Y_raw c T ω) : Y_raw s ω < c := by
  by_contra hcs; push Not at hcs
  have hsT : s < T := WithTop.coe_lt_coe.mp (hs.trans_le (rawHittingTime_le_horizon Y_raw c T ω))
  have hs_pos : 0 < s := pos_iff_ne_zero.mpr fun h0 ↦ by rw [h0, hY0 ω] at hcs; linarith
  have hP : rawP_stop Y_raw c s ω := fun n ↦ by
    have h1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcω.continuousAt (x := s))
      (Y_raw s ω - c * (1 - 1 / ((n : ℝ) + 2))) (by nlinarith)
    obtain ⟨r_rat, hlo, hrs⟩ := exists_rat_btwn (max_lt (NNReal.coe_pos.mpr hs_pos)
      (sub_lt_self (s : ℝ) hδ) : max (0 : ℝ) ((s : ℝ) - δ) < (s : ℝ))
    let r : ℚ≥0 := ⟨r_rat, Rat.cast_nonneg.mp ((le_max_left (0 : ℝ) _).trans hlo.le)⟩
    have hdr : dist (r : ℝ≥0) s < δ := by
      have hr_coe : ((r : ℝ≥0) : ℝ) = r_rat := rfl
      rw [NNReal.dist_eq, hr_coe, abs_of_neg (sub_neg.mpr hrs), neg_sub]
      linarith [(le_max_right (0 : ℝ) _).trans_lt hlo]
    have hYr := (abs_lt.mp (by simpa only [Real.dist_eq] using hball hdr)).1
    have hS := le_ciSup_of_le (rawS_rat_bddAbove hY_bd r ω) r (by rw [ite_eq_left le_rfl])
    change Y_raw r ω ≤ rawS_rat Y_raw r ω at hS
    exact ⟨r, NNReal.coe_le_coe.mp hrs.le, rawU_uc_of_continuous hcω r, by linarith⟩
  exact (not_le_of_gt hs) ((rawHittingTime_le_iff_of_lt hY_bd hY0 hc hsT ω).mpr hP)

/-- If a continuous path satisfies `rawHittingTime Y_raw c T ω ≤ t` for `t < T`, then its
running supremum on `[0, t]` is at least `c`. -/
theorem rawHittingTime_le_sSup {Ω : Type*} {Y_raw : ℝ≥0 → Ω → ℝ} {M c : ℝ}
    (hY_bd : ∀ t ω, 0 ≤ Y_raw t ω ∧ Y_raw t ω ≤ M) (hY0 : ∀ ω, Y_raw 0 ω = 0)
    (hc : 0 < c) {T t : ℝ≥0} (htT : t < T) {ω : Ω} (hcω : Continuous (fun s ↦ Y_raw s ω))
    (hle : rawHittingTime Y_raw c T ω ≤ (t : WithTop ℝ≥0)) :
    c ≤ sSup ((fun s ↦ Y_raw s ω) '' Set.Icc 0 t) := by
  have hP := (rawHittingTime_le_iff_of_lt hY_bd hY0 hc htT ω).mp hle
  have hbdd := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).image hcω).bddAbove
  have hall (n : ℕ) : c * (1 - 1 / ((n : ℝ) + 2)) ≤ sSup ((fun s ↦ Y_raw s ω) '' Icc 0 t) := by
    obtain ⟨r, hr, -, hS⟩ := hP n; refine hS.trans (ciSup_le fun q ↦ ?_)
    by_cases hqr : q ≤ r
    · rw [ite_eq_left hqr]
      exact le_csSup hbdd ⟨_, ⟨zero_le, (NNRat.cast_le.mpr hqr).trans hr⟩, rfl⟩
    · rw [ite_eq_right hqr]
      exact (hY_bd 0 ω).1.trans (le_csSup hbdd ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)
  have h2 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa [Nat.cast_add, add_assoc, one_add_one_eq_two, one_div] using
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact le_of_tendsto
    (by simpa using (tendsto_const_nhds (x := c)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h2))
    (.of_forall hall)

/-- If a continuous path remains strictly below `c` on all of `[0, T]`, then
`rawHittingTime Y_raw c T ω = T`. -/
theorem rawHittingTime_eq_horizon_of_lt {Ω : Type*} {Y_raw : ℝ≥0 → Ω → ℝ} {M c : ℝ}
    (hY_bd : ∀ t ω, 0 ≤ Y_raw t ω ∧ Y_raw t ω ≤ M) (hY0 : ∀ ω, Y_raw 0 ω = 0)
    (hc : 0 < c) {T : ℝ≥0} {ω : Ω} (hcω : Continuous (fun s ↦ Y_raw s ω))
    (hlt : ∀ s ≤ T, Y_raw s ω < c) : rawHittingTime Y_raw c T ω = T := by
  refine le_antisymm (rawHittingTime_le_horizon Y_raw c T ω) ?_
  by_contra hlt_tau; push Not at hlt_tau
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt_tau)
  have htT : t < T := WithTop.coe_lt_coe.mp (ht ▸ hlt_tau)
  obtain ⟨s, hs, hsmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le) hcω.continuousOn
  have hs_le : sSup ((fun u ↦ Y_raw u ω) '' Set.Icc 0 t) ≤ Y_raw s ω :=
    csSup_le ⟨Y_raw 0 ω, 0, left_mem_Icc.mpr zero_le, rfl⟩ fun _ ⟨u, hu, hu_eq⟩ ↦ hu_eq ▸ hsmax hu
  exact (not_le_of_gt (hlt s (hs.2.trans htT.le)))
    ((rawHittingTime_le_sSup hY_bd hY0 hc htT hcω (ht ▸ le_rfl)).trans hs_le)

end Papers.arxiv_2001_01098

end
end
