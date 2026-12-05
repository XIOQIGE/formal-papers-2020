module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxHullDCPhase
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Master Induction for Chan's (2003) Kinetic Movie-Merge Loop

Proves the complete loop invariant and termination/complexity theorem `mergeMoviesLoopM_spec` for
Chan's kinetic 2D lower-hull movie merge (`mergeMoviesLoopM`), by strong induction on the exact
potential `Φ = mL.length + mR.length + (3 * (hi - lo) - acc.length)`.

## Main results
* `exists_neg_inf_time`
* `mergeMoviesLoopM_spec`
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Finite real-list extrema, gap selection & pre-event consecutiveness -/

private theorem exists_pos_lt_list :
    ∀ (L : List ℝ), (∀ x ∈ L, 0 < x) → ∃ d : ℝ, 0 < d ∧ ∀ x ∈ L, d < x := by
  intro L; induction L with
  | nil => intro _; exact ⟨1, one_pos, fun _ h ↦ by simp at h⟩
  | cons a as ih =>
    intro hpos
    obtain ⟨d, hd, hlt⟩ := ih (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
    have ha : 0 < a := hpos a List.mem_cons_self
    refine ⟨min (a / 2) d, lt_min (by linarith) hd, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact lt_of_le_of_lt (min_le_left ..) (by linarith)
    · exact lt_of_le_of_lt (min_le_right ..) (hlt x hx')

private theorem list_exists_min :
    ∀ (L : List ℝ), L ≠ [] → ∃ m ∈ L, ∀ x ∈ L, m ≤ x := by
  intro L; induction L with
  | nil => intro h; exact (h rfl).elim
  | cons a as ih =>
    intro _
    cases as with
    | nil => exact ⟨a, List.mem_cons_self, fun x hx ↦ by
        simp only [List.mem_singleton] at hx; subst hx; exact le_rfl⟩
    | cons b bs =>
      obtain ⟨m, hm, hle⟩ := ih (List.cons_ne_nil b bs)
      rcases le_total a m with ham | hma
      · refine ⟨a, List.mem_cons_self, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact le_trans ham (hle x hx')
      · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hma
        · exact hle x hx'

private theorem exists_time3_gap (ε₁ ε₂ : ℝ) (R : Array Point2D) (t0 B : ℝ) (hB : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ δ < B ∧
      ∀ i < R.size, ∀ j < R.size, ∀ k < R.size, i < j → j < k →
        time3 ε₁ ε₂ R[i]! R[j]! R[k]! ≠ t0 →
        δ < |time3 ε₁ ε₂ R[i]! R[j]! R[k]! - t0| := by
  let trips : List (ℕ × ℕ × ℕ) :=
    (List.range R.size).flatMap fun i ↦
      (List.range R.size).flatMap fun j ↦
        (List.range R.size).map fun k ↦ (i, j, k)
  let gaps : List ℝ := B :: trips.map fun t ↦
    if |time3 ε₁ ε₂ R[t.1]! R[t.2.1]! R[t.2.2]! - t0| ≠ 0 then
      |time3 ε₁ ε₂ R[t.1]! R[t.2.1]! R[t.2.2]! - t0|
    else 1
  have hpos : ∀ x ∈ gaps, 0 < x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hB
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx'
      split_ifs with h0
      · exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      · exact one_pos
  obtain ⟨δ, hδ, hlt⟩ := exists_pos_lt_list gaps hpos
  refine ⟨δ, hδ, hlt B List.mem_cons_self, fun i hi j hj k hk _ _ hne ↦ ?_⟩
  have hne0 : |time3 ε₁ ε₂ R[i]! R[j]! R[k]! - t0| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hmem_t : (i, j, k) ∈ trips :=
    List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
        List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩⟩
  have hmem_g : (if |time3 ε₁ ε₂ R[i]! R[j]! R[k]! - t0| ≠ 0 then
      |time3 ε₁ ε₂ R[i]! R[j]! R[k]! - t0| else 1) ∈ gaps :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(i, j, k), hmem_t, rfl⟩)
  have h1 := hlt _ hmem_g
  have hif : (if |time3 ε₁ ε₂ R[i]! R[j]! R[k]! - t0| ≠ 0 then
      |time3 ε₁ ε₂ R[i]! R[j]! R[k]! - t0| else 1) = |time3 ε₁ ε₂ R[i]! R[j]! R[k]! - t0| := by
    simp [hne0]
  rwa [hif] at h1

/-- Existence of a sufficiently negative time `T0` strictly below every `time3 i j k` for
`i < j < k < R.size`. -/
theorem exists_neg_inf_time (ε₁ ε₂ : ℝ) (R : Array Point2D) :
    ∃ T0 : ℝ, ∀ i < R.size, ∀ j < R.size, ∀ k < R.size, i < j → j < k →
      T0 < time3 ε₁ ε₂ R[i]! R[j]! R[k]! := by
  let trips : List (ℕ × ℕ × ℕ) :=
    (List.range R.size).flatMap fun i ↦
      (List.range R.size).flatMap fun j ↦
        (List.range R.size).map fun k ↦ (i, j, k)
  let vals : List ℝ := 0 :: trips.map fun t ↦ time3 ε₁ ε₂ R[t.1]! R[t.2.1]! R[t.2.2]!
  obtain ⟨m, _, hm⟩ := list_exists_min vals (List.cons_ne_nil 0 _)
  refine ⟨m - 1, fun i hi j hj k hk _ _ ↦ ?_⟩
  have hmem_t : (i, j, k) ∈ trips :=
    List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
        List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩⟩
  have hle := hm _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(i, j, k), hmem_t, rfl⟩))
  linarith

private theorem isLowerHullList_of_dense_interval {ε₁ ε₂ : ℝ} {R : Array Point2D}
    {S : Finset ℕ} {H : List ℕ} {t tstar : ℝ}
    (hS_lt : ∀ m ∈ S, m < R.size) (htt : t < tstar)
    (ht_non : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → time3 ε₁ ε₂ R[a]! R[b]! R[c]! ≠ t)
    (hH_non : ∀ s, t ≤ s → s < tstar →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → time3 ε₁ ε₂ R[a]! R[b]! R[c]! ≠ s) →
      IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! s) S H) :
    ∀ s, t ≤ s → s < tstar → IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! s) S H := by
  intro s hts hst
  rcases eq_or_lt_of_le hts with rfl | hlt
  · exact hH_non t le_rfl htt ht_non
  · obtain ⟨δ', hδ', hδ_bd, hgap⟩ := exists_time3_gap ε₁ ε₂ R s (min (s - t) (tstar - s))
      (lt_min (by linarith) (by linarith))
    have hδ1 : δ' < s - t := lt_of_lt_of_le hδ_bd (min_le_left ..)
    have hδ2 : δ' < tstar - s := lt_of_lt_of_le hδ_bd (min_le_right ..)
    have hnon_pm : ∀ u, (u = s - δ' ∨ u = s + δ') →
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → time3 ε₁ ε₂ R[a]! R[b]! R[c]! ≠ u := by
      intro u hu a ha b hb c hc hab hbc heq
      by_cases hts0 : time3 ε₁ ε₂ R[a]! R[b]! R[c]! = s
      · rcases hu with rfl | rfl <;> linarith
      · have hg := hgap a (hS_lt a ha) b (hS_lt b hb) c (hS_lt c hc) hab hbc hts0
        rcases hu with rfl | rfl
        · rw [heq, show s - δ' - s = -δ' by ring, abs_neg, abs_of_pos hδ'] at hg; linarith
        · rw [heq, show s + δ' - s = δ' by ring, abs_of_pos hδ'] at hg; linarith
    have hM := hH_non (s - δ') (by linarith) (by linarith) (hnon_pm _ (Or.inl rfl))
    have hP := hH_non (s + δ') (by linarith) (by linarith) (hnon_pm _ (Or.inr rfl))
    have hmid : ∀ p q r : Point2D,
        cross2D (projT ε₁ ε₂ p s) (projT ε₁ ε₂ q s) (projT ε₁ ε₂ r s) =
        (cross2D (projT ε₁ ε₂ p (s - δ')) (projT ε₁ ε₂ q (s - δ')) (projT ε₁ ε₂ r (s - δ')) +
          cross2D (projT ε₁ ε₂ p (s + δ')) (projT ε₁ ε₂ q (s + δ')) (projT ε₁ ε₂ r (s + δ'))) /
          2 := fun p q r ↦ by rw [cross2D_projT, cross2D_projT, cross2D_projT]; ring
    refine ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, fun k hk ↦ ?_, fun k hk m hm h1 h2 ↦ ?_⟩
    · rw [hmid]; linarith [hM.2.2.2.2.1 k hk, hP.2.2.2.2.1 k hk]
    · rw [hmid]; linarith [hM.2.2.2.2.2 k hk m hm h1 h2, hP.2.2.2.2.2 k hk m hm h1 h2]

private theorem activeBridgeAt_open_between {ε₁ ε₂ : ℝ} {R : Array Point2D}
    {L S_R : Finset ℕ} {H_L H_R : List ℕ} {iu iv : ℕ} {tstar δ : ℝ}
    (hL_sub : ∀ x ∈ H_L, x ∈ L) (hR_sub : ∀ x ∈ H_R, x ∈ S_R)
    (hδ : 0 < δ)
    (hBr_d : ActiveBridgeAt ε₁ ε₂ R H_L H_R iu iv (tstar + δ))
    (hweak : ∀ m ∈ L ∪ S_R, 0 ≤ cross2D (projT ε₁ ε₂ R[H_L[iu]'hBr_d.1]! tstar)
      (projT ε₁ ε₂ R[H_R[iv]'hBr_d.2.1]! tstar) (projT ε₁ ε₂ R[m]! tstar)) :
    ∀ s, tstar < s → s < tstar + δ → ActiveBridgeAt ε₁ ε₂ R H_L H_R iu iv s := by
  obtain ⟨hiu, hiv, h1, h2, h3, h4⟩ := hBr_d
  set u := H_L[iu]; set v := H_R[iv]
  intro s hs1 hs2
  set θ := (s - tstar) / δ
  have hθ0 : 0 < θ := div_pos (by linarith) hδ
  have hθ1 : θ < 1 := (div_lt_one hδ).mpr (by linarith)
  have haff : ∀ p q r : Point2D,
      cross2D (projT ε₁ ε₂ p s) (projT ε₁ ε₂ q s) (projT ε₁ ε₂ r s) =
      (1 - θ) * cross2D (projT ε₁ ε₂ p tstar) (projT ε₁ ε₂ q tstar) (projT ε₁ ε₂ r tstar) +
      θ * cross2D (projT ε₁ ε₂ p (tstar + δ)) (projT ε₁ ε₂ q (tstar + δ))
        (projT ε₁ ε₂ r (tstar + δ)) := fun p q r ↦ by
    rw [cross2D_projT, cross2D_projT, cross2D_projT]
    have hs_eq : s = (1 - θ) * tstar + θ * (tstar + δ) := by
      simp only [θ]; field_simp [hδ.ne']; ring
    conv_lhs => rw [hs_eq]
    ring
  refine ⟨hiu, hiv, ?_, ?_, ?_, ?_⟩
  · intro h0
    rw [haff]
    have hw := hweak H_L[iu - 1] (Finset.mem_union_left _ (hL_sub _ (List.getElem_mem (by omega))))
    have hcyc : cross2D (projT ε₁ ε₂ R[H_L[iu - 1]]! tstar) (projT ε₁ ε₂ R[u]! tstar)
        (projT ε₁ ε₂ R[v]! tstar) = cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[v]! tstar)
        (projT ε₁ ε₂ R[H_L[iu - 1]]! tstar) := by simp only [cross2D_eq]; ring
    rw [hcyc]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hw) (mul_pos hθ0 (h1 h0))
  · intro h1lt
    rw [haff]
    have hw := hweak H_L[iu + 1] (Finset.mem_union_left _ (hL_sub _ (List.getElem_mem h1lt)))
    have hanti : cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[H_L[iu + 1]]! tstar)
        (projT ε₁ ε₂ R[v]! tstar) = -cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[v]! tstar)
        (projT ε₁ ε₂ R[H_L[iu + 1]]! tstar) := by simp only [cross2D_eq]; ring
    rw [hanti]
    have ha : (1 - θ) * -cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[v]! tstar)
        (projT ε₁ ε₂ R[H_L[iu + 1]]! tstar) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hb : θ * cross2D (projT ε₁ ε₂ R[u]! (tstar + δ)) (projT ε₁ ε₂ R[H_L[iu + 1]]! (tstar + δ))
        (projT ε₁ ε₂ R[v]! (tstar + δ)) < 0 := mul_neg_of_pos_of_neg hθ0 (h2 h1lt)
    linarith
  · intro h0
    rw [haff]
    have hw := hweak H_R[iv - 1] (Finset.mem_union_right _ (hR_sub _ (List.getElem_mem (by omega))))
    have hanti : cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[H_R[iv - 1]]! tstar)
        (projT ε₁ ε₂ R[v]! tstar) = -cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[v]! tstar)
        (projT ε₁ ε₂ R[H_R[iv - 1]]! tstar) := by simp only [cross2D_eq]; ring
    rw [hanti]
    have ha : (1 - θ) * -cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[v]! tstar)
        (projT ε₁ ε₂ R[H_R[iv - 1]]! tstar) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hb : θ * cross2D (projT ε₁ ε₂ R[u]! (tstar + δ)) (projT ε₁ ε₂ R[H_R[iv - 1]]! (tstar + δ))
        (projT ε₁ ε₂ R[v]! (tstar + δ)) < 0 := mul_neg_of_pos_of_neg hθ0 (h3 h0)
    linarith
  · intro h1lt
    rw [haff]
    have hw := hweak H_R[iv + 1] (Finset.mem_union_right _ (hR_sub _ (List.getElem_mem h1lt)))
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hw) (mul_pos hθ0 (h4 h1lt))

private theorem split_sorted_at_tstar {ε₁ ε₂ : ℝ} {R : Array Point2D} {tstar : ℝ}
    (m : List HullMovieEvent)
    (hpw : m.Pairwise (fun e₁ e₂ ↦
      time3 ε₁ ε₂ R[e₁.a]! R[e₁.b]! R[e₁.c]! ≤ time3 ε₁ ε₂ R[e₂.a]! R[e₂.b]! R[e₂.c]!))
    (hge : ∀ e ∈ m, tstar ≤ time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]!) :
    ∃ batch m' : List HullMovieEvent,
      m = batch ++ m' ∧
      (∀ e ∈ batch, time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! = tstar) ∧
      (∀ e ∈ m', tstar < time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]!) := by
  induction m with
  | nil => exact ⟨[], [], rfl, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | cons e es ih =>
    have hpc := List.pairwise_cons.mp hpw
    have he_ge := hge e List.mem_cons_self
    rcases eq_or_lt_of_le he_ge with he_eq | he_gt
    · obtain ⟨b, r, heq, hb, hr⟩ := ih hpc.2 (fun x hx ↦ hge x (List.mem_cons_of_mem _ hx))
      refine ⟨e :: b, r, by rw [heq]; rfl, fun x hx ↦ ?_, hr⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact he_eq.symm
      · exact hb x hx'
    · refine ⟨[], e :: es, rfl, fun _ h ↦ by simp at h, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact he_gt
      · exact lt_of_lt_of_le he_gt (hpc.1 x hx')

/-- Bridge from `ValidLowerHullFaceOn` + small `δ`-gap to `EventConsec H ev` at `tstar - δ`. -/
private theorem validFace_eventConsec_before_time {ε₁ ε₂ : ℝ} {R : Array Point2D} {S : Finset ℕ}
    {tstar δ : ℝ}
    (hchain : IsMaximalChain R.toList) (hS_lt : ∀ m ∈ S, m < R.size)
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (h3D : ∀ i j l m, i < R.size → j < R.size → l < R.size → m < R.size →
      i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ≠ 0 ∧
      (0 < det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ↔
        lexPos4 (orientMax R[i]! R[j]! R[l]! R[m]!)))
    (hδ : 0 < δ)
    (hgap : ∀ i < R.size, ∀ j < R.size, ∀ k < R.size, i < j → j < k →
      time3 ε₁ ε₂ R[i]! R[j]! R[k]! ≠ tstar →
      δ < |time3 ε₁ ε₂ R[i]! R[j]! R[k]! - tstar|)
    {ev : HullMovieEvent} (hv : ValidLowerHullFaceOn R S ev.a ev.b ev.c)
    (hdel : ev.isDel = lexPos2Bool (cross2DMax R[ev.a]! R[ev.b]! R[ev.c]!))
    (ht : time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! = tstar)
    {H : List ℕ} (hH : IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! (tstar - δ)) S H) :
    EventConsec H ev := by
  have hab : ev.a < ev.b := hv.2.2.2.1; have hbc : ev.b < ev.c := hv.2.2.2.2.1
  have ha_lt := hS_lt ev.a hv.1; have hb_lt := hS_lt ev.b hv.2.1; have hc_lt := hS_lt ev.c hv.2.2.1
  have habove0 := (validLowerHullFaceOn_iff_collinear_above hchain hS_lt h2D h3D
    hv.1 hv.2.1 hv.2.2.1 hab hbc).mp hv
  rw [ht] at habove0
  have hcol : cross2D (projT ε₁ ε₂ R[ev.a]! tstar) (projT ε₁ ε₂ R[ev.b]! tstar)
      (projT ε₁ ε₂ R[ev.c]! tstar) = 0 := by
    rw [← ht]
    exact cross2D_projT_self_at_time3
      (h2D _ _ _ ha_lt hb_lt hc_lt (by omega) (by omega) (by omega)).1
  have hx : ∀ i ∈ S, ∀ j ∈ S, i < j → (projT ε₁ ε₂ R[i]! tstar).1 < (projT ε₁ ε₂ R[j]! tstar).1 :=
    fun i hi j hj hij ↦ by
      change R[i]!.1 < R[j]!.1
      rw [getElem!_pos R i (hS_lt i hi), getElem!_pos R j (hS_lt j hj)]
      exact (hchain i j (by simpa using hS_lt i hi) (by simpa using hS_lt j hj) hij).1
  have hxab := hx _ hv.1 _ hv.2.1 hab
  have hxbc := hx _ hv.2.1 _ hv.2.2.1 hbc
  have hxac := lt_trans hxab hxbc
  -- Helper: positive `cross2D` at `tstar` stays positive at `tstar - δ` via `hgap`!
  have hstay : ∀ x ∈ S, ∀ y ∈ S, ∀ m ∈ S, x < y → m ≠ x → m ≠ y →
      0 < cross2D (projT ε₁ ε₂ R[x]! tstar) (projT ε₁ ε₂ R[y]! tstar) (projT ε₁ ε₂ R[m]! tstar) →
      0 < cross2D (projT ε₁ ε₂ R[x]! (tstar - δ)) (projT ε₁ ε₂ R[y]! (tstar - δ))
        (projT ε₁ ε₂ R[m]! (tstar - δ)) := by
    intro x hxS y hyS m hmS hxy hmx hmy hpos0
    have hD := (h2D x y m (hS_lt x hxS) (hS_lt y hyS) (hS_lt m hmS) hxy.ne hmy.symm hmx).1
    have hne_t : time3 ε₁ ε₂ R[x]! R[y]! R[m]! ≠ tstar := by
      intro heq
      have hc := cross2D_projT_self_at_time3 (ε₁ := ε₁) (ε₂ := ε₂) hD
      rw [heq] at hc; linarith
    have hgap_m : δ < |time3 ε₁ ε₂ R[x]! R[y]! R[m]! - tstar| := by
      rcases lt_or_gt_of_ne hmx with hmx' | hmx'
      · rw [(time3_perm_eq ε₁ ε₂ R[m]! R[x]! R[y]!).2.2.1] at hne_t ⊢
        exact hgap m (hS_lt m hmS) x (hS_lt x hxS) y (hS_lt y hyS) hmx' hxy hne_t
      · rcases lt_or_gt_of_ne hmy with hmy' | hmy'
        · rw [(time3_perm_eq ε₁ ε₂ R[x]! R[m]! R[y]!).1] at hne_t ⊢
          exact hgap x (hS_lt x hxS) m (hS_lt m hmS) y (hS_lt y hyS) hmx' hmy' hne_t
        · exact hgap x (hS_lt x hxS) y (hS_lt y hyS) m (hS_lt m hmS) hxy hmy' hne_t
    have h0 : cross2D (projT ε₁ ε₂ R[x]! tstar) (projT ε₁ ε₂ R[y]! tstar)
        (projT ε₁ ε₂ R[m]! tstar) = (time3 ε₁ ε₂ R[x]! R[y]! R[m]! - tstar) *
          cross2D (dual2DEps ε₁ R[x]!) (dual2DEps ε₁ R[y]!) (dual2DEps ε₁ R[m]!) := by
      rw [cross2D_projT, time3_eq]; field_simp [hD]
    have h1 : cross2D (projT ε₁ ε₂ R[x]! (tstar - δ)) (projT ε₁ ε₂ R[y]! (tstar - δ))
        (projT ε₁ ε₂ R[m]! (tstar - δ)) = (time3 ε₁ ε₂ R[x]! R[y]! R[m]! - (tstar - δ)) *
          cross2D (dual2DEps ε₁ R[x]!) (dual2DEps ε₁ R[y]!) (dual2DEps ε₁ R[m]!) := by
      rw [cross2D_projT, time3_eq]; field_simp [hD]
    rw [h0] at hpos0; rw [h1]
    rcases lt_or_gt_of_ne hD with hDneg | hDpos
    · have ht_lt : time3 ε₁ ε₂ R[x]! R[y]! R[m]! - tstar < 0 := by nlinarith
      rw [abs_of_neg ht_lt] at hgap_m
      exact mul_pos_of_neg_of_neg (by linarith) hDneg
    · have ht_gt : 0 < time3 ε₁ ε₂ R[x]! R[y]! R[m]! - tstar := by nlinarith
      exact mul_pos (by linarith) hDpos
  have hab_ab : ∀ m ∈ S, m ≠ ev.a → m ≠ ev.b → m ≠ ev.c →
      0 < cross2D (projT ε₁ ε₂ R[ev.a]! (tstar - δ)) (projT ε₁ ε₂ R[ev.b]! (tstar - δ))
        (projT ε₁ ε₂ R[m]! (tstar - δ)) := fun m hm hma hmb hmc ↦ by
    apply hstay _ hv.1 _ hv.2.1 m hm hab hma hmb
    have h0 := habove0 m hm hma hmb hmc
    have hid : ((projT ε₁ ε₂ R[ev.c]! tstar).1 - (projT ε₁ ε₂ R[ev.a]! tstar).1) *
        cross2D (projT ε₁ ε₂ R[ev.a]! tstar) (projT ε₁ ε₂ R[ev.b]! tstar)
          (projT ε₁ ε₂ R[m]! tstar) =
        ((projT ε₁ ε₂ R[ev.b]! tstar).1 - (projT ε₁ ε₂ R[ev.a]! tstar).1) *
        cross2D (projT ε₁ ε₂ R[ev.a]! tstar) (projT ε₁ ε₂ R[ev.c]! tstar)
          (projT ε₁ ε₂ R[m]! tstar) +
        ((projT ε₁ ε₂ R[m]! tstar).1 - (projT ε₁ ε₂ R[ev.a]! tstar).1) *
        cross2D (projT ε₁ ε₂ R[ev.a]! tstar) (projT ε₁ ε₂ R[ev.b]! tstar)
          (projT ε₁ ε₂ R[ev.c]! tstar) := by simp only [cross2D_eq]; ring
    rw [hcol, mul_zero, add_zero] at hid
    exact pos_of_mul_pos_right (by rw [hid]; exact mul_pos (by linarith) h0) (by linarith)
  have hab_bc : ∀ m ∈ S, m ≠ ev.a → m ≠ ev.b → m ≠ ev.c →
      0 < cross2D (projT ε₁ ε₂ R[ev.b]! (tstar - δ)) (projT ε₁ ε₂ R[ev.c]! (tstar - δ))
        (projT ε₁ ε₂ R[m]! (tstar - δ)) := fun m hm hma hmb hmc ↦ by
    apply hstay _ hv.2.1 _ hv.2.2.1 m hm hbc hmb hmc
    have h0 := habove0 m hm hma hmb hmc
    have hid : ((projT ε₁ ε₂ R[ev.c]! tstar).1 - (projT ε₁ ε₂ R[ev.a]! tstar).1) *
        cross2D (projT ε₁ ε₂ R[ev.b]! tstar) (projT ε₁ ε₂ R[ev.c]! tstar)
          (projT ε₁ ε₂ R[m]! tstar) =
        ((projT ε₁ ε₂ R[ev.c]! tstar).1 - (projT ε₁ ε₂ R[ev.b]! tstar).1) *
        cross2D (projT ε₁ ε₂ R[ev.a]! tstar) (projT ε₁ ε₂ R[ev.c]! tstar)
          (projT ε₁ ε₂ R[m]! tstar) +
        ((projT ε₁ ε₂ R[ev.c]! tstar).1 - (projT ε₁ ε₂ R[m]! tstar).1) *
        cross2D (projT ε₁ ε₂ R[ev.a]! tstar) (projT ε₁ ε₂ R[ev.b]! tstar)
          (projT ε₁ ε₂ R[ev.c]! tstar) := by simp only [cross2D_eq]; ring
    rw [hcol, mul_zero, add_zero] at hid
    exact pos_of_mul_pos_right (by rw [hid]; exact mul_pos (by linarith) h0) (by linarith)
  have hab_ac : ∀ m ∈ S, m ≠ ev.a → m ≠ ev.b → m ≠ ev.c →
      0 < cross2D (projT ε₁ ε₂ R[ev.a]! (tstar - δ)) (projT ε₁ ε₂ R[ev.c]! (tstar - δ))
        (projT ε₁ ε₂ R[m]! (tstar - δ)) := fun m hm hma hmb hmc ↦
    hstay _ hv.1 _ hv.2.2.1 m hm (by omega) hma hmc (habove0 m hm hma hmb hmc)
  have hres := validFace_consec_before_time hchain hS_lt h2D hv.1 hv.2.1 hv.2.2.1 hab hbc
    (by linarith) hH hab_ab hab_bc hab_ac
  cases hd : ev.isDel
  · simp only [eventConsec_iff, hd, Bool.false_eq_true, ↓reduceIte]
    have hnp : ¬lexPos2 (cross2DMax R[ev.a]! R[ev.b]! R[ev.c]!) := fun h ↦ by
      have := (lexPos2Bool_eq_true _).mpr h; rw [← hdel, hd] at this; exact Bool.false_ne_true this
    exact hres.2 hnp
  · simp only [eventConsec_iff, hd, ↓reduceIte]
    exact hres.1 ((lexPos2Bool_eq_true _).mp (hdel.symm.trans hd))

/-! ### Section 2: Helper lemmas for `mergeMoviesLoopM_spec` -/

private theorem merge_acc_nodup {ε₁ ε₂ : ℝ} {R : Array Point2D} {mid : ℕ}
    {U : Finset ℕ} {tstar t_cur : ℝ}
    {acc emittedL emittedR emittedBr : List HullMovieEvent}
    (ht_lt : t_cur < tstar)
    (hacc_nd : (acc.map (fun e ↦ (e.a, e.b, e.c))).Nodup)
    (hacc_val : ∀ e ∈ acc, ValidLowerHullFaceOn R U e.a e.b e.c ∧
      e.isDel = lexPos2Bool (cross2DMax R[e.a]! R[e.b]! R[e.c]!) ∧
      time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! < t_cur)
    (hndL : (emittedL.map (fun e ↦ (e.a, e.b, e.c))).Nodup)
    (hndR : (emittedR.map (fun e ↦ (e.a, e.b, e.c))).Nodup)
    (hbr_len1 : emittedBr.length ≤ 1)
    (hstep_all_t : ∀ e ∈ emittedL ++ emittedR ++ emittedBr,
      time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! = tstar)
    (hemitL_bd : ∀ e ∈ emittedL, e.c < mid)
    (hemitR_bd : ∀ e ∈ emittedR, mid ≤ e.a ∧ e.a < e.c)
    (hbr_bd : ∀ e ∈ emittedBr, e.a < mid ∧ mid ≤ e.c) :
    ((emittedBr ++ (emittedR.reverse ++ (emittedL.reverse ++ acc))).map
      (fun e ↦ (e.a, e.b, e.c))).Nodup := by
  have hndB : (emittedBr.map (fun e ↦ (e.a, e.b, e.c))).Nodup := by
    cases emittedBr with
    | nil => simp
    | cons e es =>
      have : es = [] :=
        List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hbr_len1; omega)
      subst this; simp
  have hdisj_t : ∀ x ∈ (emittedBr ++ emittedR.reverse ++ emittedL.reverse).map
      (fun e ↦ (e.a, e.b, e.c)), x ∉ acc.map (fun e ↦ (e.a, e.b, e.c)) := by
    intro x hx hxa
    obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e2, he2, heq⟩ := List.mem_map.mp hxa
    simp only [Prod.mk.injEq] at heq
    have ht1 : time3 ε₁ ε₂ R[e1.a]! R[e1.b]! R[e1.c]! = tstar := by
      apply hstep_all_t e1
      simp only [List.mem_append, List.mem_reverse] at he1 ⊢; tauto
    have ht2 := (hacc_val e2 he2).2.2
    rw [← heq.1, ← heq.2.1, ← heq.2.2] at ht1; linarith
  have hdisj_LR : ∀ x ∈ emittedR.reverse.map (fun e ↦ (e.a, e.b, e.c)),
      x ∉ emittedL.reverse.map (fun e ↦ (e.a, e.b, e.c)) := by
    intro x hxR hxL
    obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp hxR
    obtain ⟨e2, he2, heq⟩ := List.mem_map.mp hxL
    simp only [Prod.mk.injEq] at heq
    have h1 := hemitR_bd e1 (List.mem_reverse.mp he1)
    have h2 := hemitL_bd e2 (List.mem_reverse.mp he2)
    omega
  have hdisj_B : ∀ x ∈ emittedBr.map (fun e ↦ (e.a, e.b, e.c)),
      x ∉ (emittedR.reverse ++ emittedL.reverse).map (fun e ↦ (e.a, e.b, e.c)) := by
    intro x hxB hxLR
    obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp hxB
    obtain ⟨e2, he2, heq⟩ := List.mem_map.mp hxLR
    simp only [Prod.mk.injEq] at heq
    have hb1 := hbr_bd e1 he1
    simp only [List.mem_append, List.mem_reverse] at he2
    rcases he2 with hR' | hL'
    · have := hemitR_bd e2 hR'; omega
    · have := hemitL_bd e2 hL'; omega
  have hnd_LR : ((emittedR.reverse ++ emittedL.reverse).map
      (fun e ↦ (e.a, e.b, e.c))).Nodup := by
    rw [List.map_append, List.nodup_append]
    exact ⟨by rw [List.map_reverse, List.nodup_reverse]; exact hndR,
      by rw [List.map_reverse, List.nodup_reverse]; exact hndL,
      fun x hx y hy heq ↦ hdisj_LR x hx (heq ▸ hy)⟩
  have hnd_BLR : ((emittedBr ++ (emittedR.reverse ++ emittedL.reverse)).map
      (fun e ↦ (e.a, e.b, e.c))).Nodup := by
    rw [List.map_append, List.nodup_append]
    exact ⟨hndB, hnd_LR, fun x hx y hy heq ↦ hdisj_B x hx (heq ▸ hy)⟩
  have hreassoc : emittedBr ++ (emittedR.reverse ++ (emittedL.reverse ++ acc)) =
      (emittedBr ++ (emittedR.reverse ++ emittedL.reverse)) ++ acc := by
    simp only [List.append_assoc]
  rw [hreassoc, List.map_append, List.nodup_append]
  refine ⟨hnd_BLR, hacc_nd, fun x hx y hy heq ↦ hdisj_t x ?_ (heq ▸ hy)⟩
  simpa [List.append_assoc] using hx

private theorem bridge_no_step_contra {ε₁ ε₂ : ℝ} {R : Array Point2D} {lo mid hi : ℕ}
    {L S_R : Finset ℕ} {H_L H_R : List ℕ} {iu iv iu' iv' : ℕ} {tstar δ : ℝ}
    (hL_lt : ∀ m ∈ L, m < R.size) (hR_lt : ∀ m ∈ S_R, m < R.size)
    (hL_bd : ∀ m ∈ L, lo ≤ m ∧ m < mid) (hR_bd : ∀ m ∈ S_R, mid ≤ m ∧ m < hi)
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (hL_pw : H_L.Pairwise (· < ·)) (hR_pw : H_R.Pairwise (· < ·))
    (hL_sub : ∀ x ∈ H_L, x ∈ L) (hR_sub : ∀ x ∈ H_R, x ∈ S_R)
    (hiu : iu < H_L.length) (hiv : iv < H_R.length) (hδ : 0 < δ)
    (hBr' : ActiveBridgeAt ε₁ ε₂ R H_L H_R iu' iv' (tstar + δ))
    (hmer_eq : H_L.take (iu' + 1) ++ H_R.drop iv' = H_L.take (iu + 1) ++ H_R.drop iv)
    (hcase :
      (∃ (h0 : 0 < iu), lexPos2Bool (cross2DMax R[H_L[iu - 1]]! R[H_L[iu]]! R[H_R[iv]]!) = true ∧
        tstar = time3 ε₁ ε₂ R[H_L[iu - 1]]! R[H_L[iu]]! R[H_R[iv]]!) ∨
      (∃ (h1 : iu + 1 < H_L.length),
        lexPos2Bool (cross2DMax R[H_L[iu]]! R[H_L[iu + 1]]! R[H_R[iv]]!) = false ∧
        tstar = time3 ε₁ ε₂ R[H_L[iu]]! R[H_L[iu + 1]]! R[H_R[iv]]!) ∨
      (∃ (h0 : 0 < iv), lexPos2Bool (cross2DMax R[H_L[iu]]! R[H_R[iv - 1]]! R[H_R[iv]]!) = false ∧
        tstar = time3 ε₁ ε₂ R[H_L[iu]]! R[H_R[iv - 1]]! R[H_R[iv]]!) ∨
      (∃ (h1 : iv + 1 < H_R.length),
        lexPos2Bool (cross2DMax R[H_L[iu]]! R[H_R[iv]]! R[H_R[iv + 1]]!) = true ∧
        tstar = time3 ε₁ ε₂ R[H_L[iu]]! R[H_R[iv]]! R[H_R[iv + 1]]!)) : False := by
  have hsep : ∀ a ∈ L, ∀ b ∈ S_R, a < b := fun a ha b hb ↦ by
    have := (hL_bd a ha).2; have := (hR_bd b hb).1; omega
  have huL : H_L[iu] ∈ L := hL_sub _ (List.getElem_mem hiu)
  have hvR : H_R[iv] ∈ S_R := hR_sub _ (List.getElem_mem hiv)
  have hfilt_L : ∀ k (hk : k < H_L.length), ∀ iv0,
      (H_L.take (k + 1) ++ H_R.drop iv0).filter (fun x ↦ decide (x < mid)) =
      H_L.take (k + 1) := fun k _ iv0 ↦ by
    rw [List.filter_append, List.filter_eq_self.mpr (fun x hx ↦ decide_eq_true
      (hL_bd x (hL_sub x (List.mem_of_mem_take hx))).2),
      List.filter_eq_nil_iff.mpr (fun x hx ↦ by
        simp only [decide_eq_true_eq]
        have := (hR_bd x (hR_sub x (List.mem_of_mem_drop hx))).1; omega),
      List.append_nil]
  have hiu'_eq : iu' = iu := by
    have h1 := congrArg (fun l ↦ l.filter (fun x ↦ decide (x < mid))) hmer_eq
    rw [hfilt_L iu' hBr'.1 iv', hfilt_L iu hiu iv] at h1
    have h2 := congrArg List.length h1
    rw [List.length_take_of_le (by have := hBr'.1; omega),
      List.length_take_of_le (by omega)] at h2
    omega
  have hiv'_eq : iv' = iv := by
    have h1 := congrArg List.length hmer_eq
    simp only [List.length_append, List.length_take_of_le (show iu' + 1 ≤ H_L.length by
      have := hBr'.1; omega), List.length_take_of_le (show iu + 1 ≤ H_L.length by omega),
      List.length_drop] at h1
    have := hBr'.2.1; omega
  rw [hiu'_eq, hiv'_eq] at hBr'
  rcases hcase with ⟨h0, ha, h⟩ | ⟨h1, ha, h⟩ | ⟨h0, ha, h⟩ | ⟨h1, ha, h⟩
  · have hpos_d := hBr'.2.2.1 h0
    have hDpos : 0 < cross2D (dual2DEps ε₁ R[H_L[iu - 1]]!) (dual2DEps ε₁ R[H_L[iu]]!)
        (dual2DEps ε₁ R[H_R[iv]]!) :=
      (h2D _ _ _ (hL_lt _ (hL_sub _ (List.getElem_mem (by omega)))) (hL_lt _ huL) (hR_lt _ hvR)
        (ne_of_lt (List.pairwise_iff_getElem.mp hL_pw (iu - 1) iu (by omega) hiu (by omega)))
        (hsep _ huL _ hvR).ne
        (hsep _ (hL_sub _ (List.getElem_mem (by omega))) _ hvR).ne').2.mpr
        ((lexPos2Bool_eq_true _).mp ha)
    rw [cross2D_projT] at hpos_d
    have hval : crossUZ ε₂ R[H_L[iu - 1]]! R[H_L[iu]]! R[H_R[iv]]! = tstar *
        cross2D (dual2DEps ε₁ R[H_L[iu - 1]]!) (dual2DEps ε₁ R[H_L[iu]]!)
          (dual2DEps ε₁ R[H_R[iv]]!) := by rw [h, time3_eq, div_mul_cancel₀ _ hDpos.ne']
    rw [hval] at hpos_d; nlinarith
  · have hneg_d := hBr'.2.2.2.1 h1
    have hD := h2D _ _ _ (hL_lt _ huL) (hL_lt _ (hL_sub _ (List.getElem_mem h1))) (hR_lt _ hvR)
      (ne_of_lt (List.pairwise_iff_getElem.mp hL_pw iu (iu + 1) hiu h1 (by omega)))
      (hsep _ (hL_sub _ (List.getElem_mem h1)) _ hvR).ne (hsep _ huL _ hvR).ne'
    have hDneg : cross2D (dual2DEps ε₁ R[H_L[iu]]!) (dual2DEps ε₁ R[H_L[iu + 1]]!)
        (dual2DEps ε₁ R[H_R[iv]]!) < 0 := by
      have hnp : ¬lexPos2 (cross2DMax R[H_L[iu]]! R[H_L[iu + 1]]! R[H_R[iv]]!) := fun hp' ↦ by
        have := (lexPos2Bool_eq_true _).mpr hp'; rw [ha] at this; exact Bool.false_ne_true this
      exact lt_of_le_of_ne (not_lt.mp (mt hD.2.mp hnp)) hD.1
    rw [cross2D_projT] at hneg_d
    have hval : crossUZ ε₂ R[H_L[iu]]! R[H_L[iu + 1]]! R[H_R[iv]]! = tstar *
        cross2D (dual2DEps ε₁ R[H_L[iu]]!) (dual2DEps ε₁ R[H_L[iu + 1]]!)
          (dual2DEps ε₁ R[H_R[iv]]!) := by rw [h, time3_eq, div_mul_cancel₀ _ hDneg.ne]
    rw [hval] at hneg_d; nlinarith
  · have hneg_d := hBr'.2.2.2.2.1 h0
    have hD := h2D _ _ _ (hL_lt _ huL) (hR_lt _ (hR_sub _ (List.getElem_mem (by omega))))
      (hR_lt _ hvR) (hsep _ huL _ (hR_sub _ (List.getElem_mem (by omega)))).ne
      (ne_of_lt (List.pairwise_iff_getElem.mp hR_pw (iv - 1) iv (by omega) hiv (by omega)))
      (hsep _ huL _ hvR).ne'
    have hDneg : cross2D (dual2DEps ε₁ R[H_L[iu]]!) (dual2DEps ε₁ R[H_R[iv - 1]]!)
        (dual2DEps ε₁ R[H_R[iv]]!) < 0 := by
      have hnp : ¬lexPos2 (cross2DMax R[H_L[iu]]! R[H_R[iv - 1]]! R[H_R[iv]]!) := fun hp' ↦ by
        have := (lexPos2Bool_eq_true _).mpr hp'; rw [ha] at this; exact Bool.false_ne_true this
      exact lt_of_le_of_ne (not_lt.mp (mt hD.2.mp hnp)) hD.1
    rw [cross2D_projT] at hneg_d
    have hval : crossUZ ε₂ R[H_L[iu]]! R[H_R[iv - 1]]! R[H_R[iv]]! = tstar *
        cross2D (dual2DEps ε₁ R[H_L[iu]]!) (dual2DEps ε₁ R[H_R[iv - 1]]!)
          (dual2DEps ε₁ R[H_R[iv]]!) := by rw [h, time3_eq, div_mul_cancel₀ _ hDneg.ne]
    rw [hval] at hneg_d; nlinarith
  · have hpos_d := hBr'.2.2.2.2.2 h1
    have hDpos : 0 < cross2D (dual2DEps ε₁ R[H_L[iu]]!) (dual2DEps ε₁ R[H_R[iv]]!)
        (dual2DEps ε₁ R[H_R[iv + 1]]!) :=
      (h2D _ _ _ (hL_lt _ huL) (hR_lt _ hvR) (hR_lt _ (hR_sub _ (List.getElem_mem h1)))
        (hsep _ huL _ hvR).ne
        (ne_of_lt (List.pairwise_iff_getElem.mp hR_pw iv (iv + 1) hiv h1 (by omega)))
        (hsep _ huL _ (hR_sub _ (List.getElem_mem h1))).ne').2.mpr
        ((lexPos2Bool_eq_true _).mp ha)
    rw [cross2D_projT] at hpos_d
    have hval : crossUZ ε₂ R[H_L[iu]]! R[H_R[iv]]! R[H_R[iv + 1]]! = tstar *
        cross2D (dual2DEps ε₁ R[H_L[iu]]!) (dual2DEps ε₁ R[H_R[iv]]!)
          (dual2DEps ε₁ R[H_R[iv + 1]]!) := by rw [h, time3_eq, div_mul_cancel₀ _ hDpos.ne']
    rw [hval] at hpos_d; nlinarith

private theorem nat_merge_step_arith {mL mR bL bR mL' mR' eL eR eB steps acc acc' lim fuel Φ Φ' : ℕ}
    (hL : mL = bL + mL') (hR : mR = bR + mR')
    (hΦ : Φ = mL + mR + (lim - acc)) (hΦ' : Φ' = mL' + mR' + (lim - acc'))
    (hfuel : Φ + 1 ≤ fuel) (hacc : acc ≤ lim) (hacc' : acc' ≤ lim)
    (hlen : acc' = eB + eR + eL + acc) (hsteps : steps = eB) (hprog : 1 ≤ bL + bR + eB) :
    Φ' < Φ ∧ Φ' + 1 ≤ fuel - bL - bR - steps := by
  omega

private theorem nat_merge_fuel_br {mL mR bL bR mL' mR' acc lim fuel Φ : ℕ}
    (hL : mL = bL + mL') (hR : mR = bR + mR')
    (hΦ : Φ = mL + mR + (lim - acc)) (hfuel : Φ + 1 ≤ fuel) :
    1 ≤ fuel - bL - bR := by
  omega

private theorem nat_merge_time_bound {t bL bR steps mL mR mL' mR' eL eR eB acc acc' lim : ℕ}
    (ht : t ≤ mL' + mR' + (lim - acc') + 1)
    (hL : mL = bL + mL') (hR : mR = bR + mR')
    (hacc : acc ≤ lim) (hacc' : acc' ≤ lim)
    (hlen : acc' = eB + eR + eL + acc) (hsteps : steps = eB) :
    bL + bR + steps + t ≤ mL + mR + (lim - acc) + 1 := by
  omega

private theorem merge_collinear_post {ε₁ ε₂ : ℝ} {R : Array Point2D}
    {L S_R : Finset ℕ} {H_L H_R : List ℕ} {iu iv iu1 iv1 : ℕ} {tstar : ℝ}
    {batchL batchR : List HullMovieEvent}
    (hchain : IsMaximalChain R.toList)
    (hL_lt : ∀ m ∈ L, m < R.size) (hR_lt : ∀ m ∈ S_R, m < R.size)
    (hsep : ∀ a ∈ L, ∀ b ∈ S_R, a < b)
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (h3D : ∀ i j l m, i < R.size → j < R.size → l < R.size → m < R.size →
      i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ≠ 0 ∧
      (0 < det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ↔
        lexPos4 (orientMax R[i]! R[j]! R[l]! R[m]!)))
    (hL_pw : H_L.Pairwise (· < ·)) (hR_pw : H_R.Pairwise (· < ·))
    (hL1_pw : (batchL.foldl applyEventToList H_L).Pairwise (· < ·))
    (hR1_pw : (batchR.foldl applyEventToList H_R).Pairwise (· < ·))
    (hL_sub : ∀ x ∈ H_L, x ∈ L) (hR_sub : ∀ x ∈ H_R, x ∈ S_R)
    (hiu : iu < H_L.length) (hiv : iv < H_R.length)
    (hiu1 : iu1 < (batchL.foldl applyEventToList H_L).length)
    (hiv1 : iv1 < (batchR.foldl applyEventToList H_R).length)
    (hu1_eq : (batchL.foldl applyEventToList H_L)[iu1] = H_L[iu])
    (hv1_eq : (batchR.foldl applyEventToList H_R)[iv1] = H_R[iv])
    (hbatchL_info : ∀ ev ∈ batchL, ValidLowerHullFaceOn R L ev.a ev.b ev.c ∧
      time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! = tstar ∧ EventConsec H_L ev)
    (hbatchL_disj : batchL.Pairwise (fun e₁ e₂ ↦ e₁.c ≤ e₂.a ∨ e₂.c ≤ e₁.a))
    (hbatchR_info : ∀ ev ∈ batchR, ValidLowerHullFaceOn R S_R ev.a ev.b ev.c ∧
      time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! = tstar ∧ EventConsec H_R ev)
    (hbatchR_disj : batchR.Pairwise (fun e₁ e₂ ↦ e₁.c ≤ e₂.a ∨ e₂.c ≤ e₁.a))
    (hcol_orig : ∀ m ∈ L ∪ S_R, m ≠ H_L[iu] → m ≠ H_R[iv] →
      cross2D (projT ε₁ ε₂ R[H_L[iu]]! tstar) (projT ε₁ ε₂ R[H_R[iv]]! tstar)
        (projT ε₁ ε₂ R[m]! tstar) = 0 →
      (∃ h : 0 < iu, m = H_L[iu - 1] ∧
        lexPos2Bool (cross2DMax R[m]! R[H_L[iu]]! R[H_R[iv]]!) = true ∧
        time3 ε₁ ε₂ R[m]! R[H_L[iu]]! R[H_R[iv]]! = tstar) ∨
      (∃ h : iu + 1 < H_L.length, m = H_L[iu + 1] ∧
        lexPos2Bool (cross2DMax R[H_L[iu]]! R[m]! R[H_R[iv]]!) = false ∧
        time3 ε₁ ε₂ R[H_L[iu]]! R[m]! R[H_R[iv]]! = tstar) ∨
      (∃ h : 0 < iv, m = H_R[iv - 1] ∧
        lexPos2Bool (cross2DMax R[H_L[iu]]! R[m]! R[H_R[iv]]!) = false ∧
        time3 ε₁ ε₂ R[H_L[iu]]! R[m]! R[H_R[iv]]! = tstar) ∨
      (∃ h : iv + 1 < H_R.length, m = H_R[iv + 1] ∧
        lexPos2Bool (cross2DMax R[H_L[iu]]! R[H_R[iv]]! R[m]!) = true ∧
        time3 ε₁ ε₂ R[H_L[iu]]! R[H_R[iv]]! R[m]! = tstar)) :
    let H_L1 := batchL.foldl applyEventToList H_L
    let H_R1 := batchR.foldl applyEventToList H_R
    ∀ m ∈ L ∪ S_R, m ≠ H_L1[iu1] → m ≠ H_R1[iv1] →
      cross2D (projT ε₁ ε₂ R[H_L1[iu1]]! tstar) (projT ε₁ ε₂ R[H_R1[iv1]]! tstar)
        (projT ε₁ ε₂ R[m]! tstar) = 0 →
      (∃ h : 0 < iu1, m = H_L1[iu1 - 1] ∧
        lexPos2Bool (cross2DMax R[m]! R[H_L1[iu1]]! R[H_R1[iv1]]!) = true ∧
        time3 ε₁ ε₂ R[m]! R[H_L1[iu1]]! R[H_R1[iv1]]! = tstar) ∨
      (∃ h : iu1 + 1 < H_L1.length, m = H_L1[iu1 + 1] ∧
        lexPos2Bool (cross2DMax R[H_L1[iu1]]! R[m]! R[H_R1[iv1]]!) = false ∧
        time3 ε₁ ε₂ R[H_L1[iu1]]! R[m]! R[H_R1[iv1]]! = tstar) ∨
      (∃ h : 0 < iv1, m = H_R1[iv1 - 1] ∧
        lexPos2Bool (cross2DMax R[H_L1[iu1]]! R[m]! R[H_R1[iv1]]!) = false ∧
        time3 ε₁ ε₂ R[H_L1[iu1]]! R[m]! R[H_R1[iv1]]! = tstar) ∨
      (∃ h : iv1 + 1 < H_R1.length, m = H_R1[iv1 + 1] ∧
        lexPos2Bool (cross2DMax R[H_L1[iu1]]! R[H_R1[iv1]]! R[m]!) = true ∧
        time3 ε₁ ε₂ R[H_L1[iu1]]! R[H_R1[iv1]]! R[m]! = tstar) := by
  dsimp only
  rw [hu1_eq, hv1_eq]
  set u := H_L[iu]; set v := H_R[iv]
  have huL : u ∈ L := hL_sub u (List.getElem_mem hiu)
  have hvR : v ∈ S_R := hR_sub v (List.getElem_mem hiv)
  have hv_notL : v ∉ L := fun h ↦ lt_irrefl v (hsep v h v hvR)
  have hu_notR : u ∉ S_R := fun h ↦ lt_irrefl u (hsep u huL u h)
  intro m hm hmu hmv hcol
  rcases hcol_orig m hm hmu hmv hcol with
    ⟨h0, hmeq, hact, htm⟩ | ⟨h1, hmeq, hact, htm⟩ |
    ⟨h0, hmeq, hact, htm⟩ | ⟨h1, hmeq, hact, htm⟩
  · have hmL : m ∈ L := hmeq ▸ hL_sub _ (List.getElem_mem (by omega))
    have hlt : m < u := hmeq ▸ List.pairwise_iff_getElem.mp hL_pw (iu - 1) iu
      (by omega) hiu (by omega)
    have hcol' : cross2D (projT ε₁ ε₂ R[m]! tstar) (projT ε₁ ε₂ R[u]! tstar)
        (projT ε₁ ε₂ R[v]! tstar) = 0 := by
      have : cross2D (projT ε₁ ε₂ R[m]! tstar) (projT ε₁ ε₂ R[u]! tstar)
          (projT ε₁ ε₂ R[v]! tstar) = cross2D (projT ε₁ ε₂ R[u]! tstar)
          (projT ε₁ ε₂ R[v]! tstar) (projT ε₁ ε₂ R[m]! tstar) := by simp only [cross2D_eq]; ring
      rw [this, hcol]
    obtain ⟨j', hj', hjm, hju⟩ := batch_preserves_collinear_adj hchain hL_lt h2D h3D
      hmL huL hlt (hR_lt v hvR) hv_notL hcol' batchL H_L hL_pw hbatchL_info hbatchL_disj
      ⟨iu - 1, by omega, hmeq.symm, by congr 1; omega⟩
    have hj1 : j' + 1 = iu1 :=
      (List.Nodup.getElem_inj_iff (hL1_pw.imp (fun h ↦ ne_of_lt h))).mp (hju.trans hu1_eq.symm)
    left; refine ⟨by omega, ?_, hact, htm⟩
    rw [← hjm]; congr 1; omega
  · have hmL : m ∈ L := hmeq ▸ hL_sub _ (List.getElem_mem h1)
    have hlt : u < m := hmeq ▸ List.pairwise_iff_getElem.mp hL_pw iu (iu + 1) hiu h1 (by omega)
    have hcol' : cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[m]! tstar)
        (projT ε₁ ε₂ R[v]! tstar) = 0 := by
      have : cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[m]! tstar)
          (projT ε₁ ε₂ R[v]! tstar) = -cross2D (projT ε₁ ε₂ R[u]! tstar)
          (projT ε₁ ε₂ R[v]! tstar) (projT ε₁ ε₂ R[m]! tstar) := by simp only [cross2D_eq]; ring
      rw [this, hcol, neg_zero]
    obtain ⟨j', hj', hju, hjm⟩ := batch_preserves_collinear_adj hchain hL_lt h2D h3D
      huL hmL hlt (hR_lt v hvR) hv_notL hcol' batchL H_L hL_pw hbatchL_info hbatchL_disj
      ⟨iu, h1, rfl, hmeq.symm⟩
    have hj0 : j' = iu1 :=
      (List.Nodup.getElem_inj_iff (hL1_pw.imp (fun h ↦ ne_of_lt h))).mp (hju.trans hu1_eq.symm)
    right; left; refine ⟨by rw [← hj0]; exact hj', ?_, hact, htm⟩
    rw [← hjm]; congr 1; omega
  · have hmR : m ∈ S_R := hmeq ▸ hR_sub _ (List.getElem_mem (by omega))
    have hlt : m < v := hmeq ▸ List.pairwise_iff_getElem.mp hR_pw (iv - 1) iv
      (by omega) hiv (by omega)
    have hcol' : cross2D (projT ε₁ ε₂ R[m]! tstar) (projT ε₁ ε₂ R[v]! tstar)
        (projT ε₁ ε₂ R[u]! tstar) = 0 := by
      have : cross2D (projT ε₁ ε₂ R[m]! tstar) (projT ε₁ ε₂ R[v]! tstar)
          (projT ε₁ ε₂ R[u]! tstar) = -cross2D (projT ε₁ ε₂ R[u]! tstar)
          (projT ε₁ ε₂ R[v]! tstar) (projT ε₁ ε₂ R[m]! tstar) := by simp only [cross2D_eq]; ring
      rw [this, hcol, neg_zero]
    obtain ⟨j', hj', hjm, hjv⟩ := batch_preserves_collinear_adj hchain hR_lt h2D h3D
      hmR hvR hlt (hL_lt u huL) hu_notR hcol' batchR H_R hR_pw hbatchR_info hbatchR_disj
      ⟨iv - 1, by omega, hmeq.symm, by congr 1; omega⟩
    have hj1 : j' + 1 = iv1 :=
      (List.Nodup.getElem_inj_iff (hR1_pw.imp (fun h ↦ ne_of_lt h))).mp (hjv.trans hv1_eq.symm)
    right; right; left; refine ⟨by omega, ?_, hact, htm⟩
    rw [← hjm]; congr 1; omega
  · have hmR : m ∈ S_R := hmeq ▸ hR_sub _ (List.getElem_mem h1)
    have hlt : v < m := hmeq ▸ List.pairwise_iff_getElem.mp hR_pw iv (iv + 1) hiv h1 (by omega)
    have hcol' : cross2D (projT ε₁ ε₂ R[v]! tstar) (projT ε₁ ε₂ R[m]! tstar)
        (projT ε₁ ε₂ R[u]! tstar) = 0 := by
      have : cross2D (projT ε₁ ε₂ R[v]! tstar) (projT ε₁ ε₂ R[m]! tstar)
          (projT ε₁ ε₂ R[u]! tstar) = cross2D (projT ε₁ ε₂ R[u]! tstar)
          (projT ε₁ ε₂ R[v]! tstar) (projT ε₁ ε₂ R[m]! tstar) := by simp only [cross2D_eq]; ring
      rw [this, hcol]
    obtain ⟨j', hj', hjv, hjm⟩ := batch_preserves_collinear_adj hchain hR_lt h2D h3D
      hvR hmR hlt (hL_lt u huL) hu_notR hcol' batchR H_R hR_pw hbatchR_info hbatchR_disj
      ⟨iv, h1, rfl, hmeq.symm⟩
    have hj0 : j' = iv1 :=
      (List.Nodup.getElem_inj_iff (hR1_pw.imp (fun h ↦ ne_of_lt h))).mp (hjv.trans hv1_eq.symm)
    right; right; right; refine ⟨by rw [← hj0]; exact hj', ?_, hact, htm⟩
    rw [← hjm]; congr 1; omega

/-! ### Section 3: Master loop specification (`mergeMoviesLoopM_spec`) -/

/-- **Master specification of `mergeMoviesLoopM`**:
By strong induction on `Φ = mL.length + mR.length + (3 * (hi - lo) - acc.length)`, consumes all
remaining events of `mL`, `mR`, and the active bridge in `≤ Φ + 1` ticks, producing an
`IsExactMovie` on `Finset.Ico lo hi` without modifying `(prev, next)` outside `[lo, hi)`. -/
theorem mergeMoviesLoopM_spec {ε₁ ε₂ : ℝ} {R : Array Point2D}
    {lo mid hi : ℕ} {initL initR initU : List ℕ} {mL_full mR_full : List HullMovieEvent}
    (hchain : IsMaximalChain R.toList)
    (hlo : lo < mid) (hmid : mid < hi) (hhi : hi ≤ R.size)
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (h3D : ∀ i j l m, i < R.size → j < R.size → l < R.size → m < R.size →
      i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ≠ 0 ∧
      (0 < det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ↔
        lexPos4 (orientMax R[i]! R[j]! R[l]! R[m]!)))
    (hTime : ∀ a b c d e f, a < R.size → b < R.size → c < R.size → d < R.size → e < R.size →
      f < R.size → a ≠ b → b ≠ c → c ≠ a → d ≠ e → e ≠ f → f ≠ d →
      (time3LtBool R a b c d e f = true ↔
        time3 ε₁ ε₂ R[a]! R[b]! R[c]! < time3 ε₁ ε₂ R[d]! R[e]! R[f]!))
    (hmL_ex : IsExactMovie ε₁ ε₂ R (Finset.Ico lo mid) initL mL_full)
    (hmR_ex : IsExactMovie ε₁ ε₂ R (Finset.Ico mid hi) initR mR_full)
    (hinitU : IsLowerHullList (fun i ↦ (R[i]!.1, -R[i]!.2 + ε₁ * R[i]!.1 ^ 2))
      (Finset.Ico lo hi) initU) :
    ∀ (Φ : ℕ) (fuel : ℕ) (prev next : Array (Option ℕ))
      (H_L H_R : List ℕ) (iu iv : ℕ)
      (preL mL preR mR acc : List HullMovieEvent) (t_cur : ℝ),
      Φ = mL.length + mR.length + (3 * (hi - lo) - acc.length) →
      Φ + 1 ≤ fuel →
      prev.size = R.size → next.size = R.size →
      IsLinkedList prev next lo mid H_L →
      IsLinkedList prev next mid hi H_R →
      (∀ x ∈ H_L, x ∈ Finset.Ico lo mid) →
      (∀ x ∈ H_R, x ∈ Finset.Ico mid hi) →
      (hBr : ActiveBridgeAt ε₁ ε₂ R H_L H_R iu iv t_cur) →
      (∀ a < R.size, ∀ b < R.size, ∀ c < R.size, a < b → b < c →
        time3 ε₁ ε₂ R[a]! R[b]! R[c]! ≠ t_cur) →
      mL_full = preL ++ mL →
      (∀ e ∈ preL, time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! < t_cur) →
      (∀ e ∈ mL, t_cur < time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]!) →
      H_L = preL.foldl applyEventToList initL →
      mR_full = preR ++ mR →
      (∀ e ∈ preR, time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! < t_cur) →
      (∀ e ∈ mR, t_cur < time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]!) →
      H_R = preR.foldl applyEventToList initR →
      acc.reverse.Pairwise (fun e₁ e₂ ↦
        time3 ε₁ ε₂ R[e₁.a]! R[e₁.b]! R[e₁.c]! ≤ time3 ε₁ ε₂ R[e₂.a]! R[e₂.b]! R[e₂.c]!) →
      (acc.map (fun e ↦ (e.a, e.b, e.c))).Nodup →
      (∀ e ∈ acc, ValidLowerHullFaceOn R (Finset.Ico lo hi) e.a e.b e.c ∧
        e.isDel = lexPos2Bool (cross2DMax R[e.a]! R[e.b]! R[e.c]!) ∧
        time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! < t_cur) →
      H_L.take (iu + 1) ++ H_R.drop iv = acc.reverse.foldl applyEventToList initU →
      (∀ s < t_cur,
        (∀ a ∈ Finset.Ico lo hi, ∀ b ∈ Finset.Ico lo hi, ∀ c ∈ Finset.Ico lo hi,
          a < b → b < c → time3 ε₁ ε₂ R[a]! R[b]! R[c]! ≠ s) →
        IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! s) (Finset.Ico lo hi)
          ((acc.reverse.filter (fun e ↦
            @decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ s) (Classical.propDecidable _))).foldl
            applyEventToList initU)) →
      let res := mergeMoviesLoopM R fuel prev next (H_L[iu]'hBr.1) (H_R[iv]'hBr.2.1) mL mR acc
      res.time ≤ Φ + 1 ∧
      res.ret.2.1.size = R.size ∧ res.ret.2.2.size = R.size ∧
      (∀ x < lo, res.ret.2.1[x]! = prev[x]! ∧ res.ret.2.2[x]! = next[x]!) ∧
      (∀ x ≥ hi, res.ret.2.1[x]! = prev[x]! ∧ res.ret.2.2[x]! = next[x]!) ∧
      IsExactMovie ε₁ ε₂ R (Finset.Ico lo hi) initU res.ret.1.reverse := by
  classical
  set L := Finset.Ico lo mid
  set S_R := Finset.Ico mid hi
  set U := Finset.Ico lo hi
  have hU_eq : L ∪ S_R = U := Finset.Ico_union_Ico_eq_Ico hlo.le hmid.le
  have hL_bd : ∀ m ∈ L, lo ≤ m ∧ m < mid := fun m hm ↦ Finset.mem_Ico.mp hm
  have hR_bd : ∀ m ∈ S_R, mid ≤ m ∧ m < hi := fun m hm ↦ Finset.mem_Ico.mp hm
  have hL_lt : ∀ m ∈ L, m < R.size := fun m hm ↦ by have := hL_bd m hm; omega
  have hR_lt : ∀ m ∈ S_R, m < R.size := fun m hm ↦ by have := hR_bd m hm; omega
  have hU_lt : ∀ m ∈ U, m < R.size := fun m hm ↦ by have := Finset.mem_Ico.mp hm; omega
  have hsep : ∀ a ∈ L, ∀ b ∈ S_R, a < b := fun a ha b hb ↦ by
    have := hL_bd a ha; have := hR_bd b hb; omega
  have hU_card : U.card = hi - lo := Nat.card_Ico lo hi
  have hx_U : ∀ s : ℝ, ∀ i ∈ U, ∀ j ∈ U, i < j →
      (projT ε₁ ε₂ R[i]! s).1 < (projT ε₁ ε₂ R[j]! s).1 := fun _ i hiU j hjU hij ↦ by
    change R[i]!.1 < R[j]!.1
    rw [getElem!_pos R i (hU_lt i hiU), getElem!_pos R j (hU_lt j hjU)]
    exact (hchain i j (by simpa using hU_lt i hiU) (by simpa using hU_lt j hjU) hij).1
  intro Φ
  induction Φ using Nat.strong_induction_on with
  | ind Φ ih =>
    intro fuel prev next H_L H_R iu iv preL mL preR mR acc t_cur hΦ hfuel hp hn hLL hLR
      hL_sub hR_sub hBr ht_non hmL_sp hpreL_lt hmL_gt hHL_eq hmR_sp hpreR_lt hmR_gt hHR_eq
      hacc_pw hacc_nd hacc_val hmer_eq hpast
    have hiu : iu < H_L.length := hBr.1
    have hiv : iv < H_R.length := hBr.2.1
    set u := H_L[iu]; set v := H_R[iv]
    have huL : u ∈ L := hL_sub u (List.getElem_mem hiu)
    have hvR : v ∈ S_R := hR_sub v (List.getElem_mem hiv)
    have hacc_len_le : acc.length ≤ 3 * (hi - lo) := by
      have h1 := validLowerHullFaces_card_le hchain hU_lt hacc_nd (fun t ht ↦ by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact (hacc_val e he).1)
      rw [List.length_map, hU_card] at h1; exact h1
    let cL : List ℝ := match mL with
      | [] => []
      | e :: _ => [time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]!]
    let cR : List ℝ := match mR with
      | [] => []
      | e :: _ => [time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]!]
    let c1 : List ℝ :=
      if h : 0 < iu then
        if lexPos2Bool (cross2DMax R[H_L[iu - 1]]! R[u]! R[v]!) = true then
          [time3 ε₁ ε₂ R[H_L[iu - 1]]! R[u]! R[v]!] else []
      else []
    let c2 : List ℝ :=
      if h : iu + 1 < H_L.length then
        if lexPos2Bool (cross2DMax R[u]! R[H_L[iu + 1]]! R[v]!) = false then
          [time3 ε₁ ε₂ R[u]! R[H_L[iu + 1]]! R[v]!] else []
      else []
    let c3 : List ℝ :=
      if h : 0 < iv then
        if lexPos2Bool (cross2DMax R[u]! R[H_R[iv - 1]]! R[v]!) = false then
          [time3 ε₁ ε₂ R[u]! R[H_R[iv - 1]]! R[v]!] else []
      else []
    let c4 : List ℝ :=
      if h : iv + 1 < H_R.length then
        if lexPos2Bool (cross2DMax R[u]! R[v]! R[H_R[iv + 1]]!) = true then
          [time3 ε₁ ε₂ R[u]! R[v]! R[H_R[iv + 1]]!] else []
      else []
    let cands : List ℝ := cL ++ cR ++ c1 ++ c2 ++ c3 ++ c4
    have hfut := activeBridgeAt_future_times_gt hLL.1 hLR.1
      (fun x hx ↦ hL_lt x (hL_sub x hx)) (fun x hx ↦ hR_lt x (hR_sub x hx))
      (fun a ha b hb ↦ hsep a (hL_sub a ha) b (hR_sub b hb)) h2D hBr
    have hfilt_L : ∀ s : ℝ, t_cur ≤ s → (∀ e ∈ mL, s < time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]!) →
        mL_full.filter (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ s)) = preL := by
      intro s hts hgt
      rw [hmL_sp, List.filter_append]
      have h1 : preL.filter (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ s)) = preL :=
        List.filter_eq_self.mpr fun e he ↦ decide_eq_true (by linarith only [hpreL_lt e he, hts])
      have h2 : mL.filter (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ s)) = [] :=
        List.filter_eq_nil_iff.mpr fun e he ↦ by
          simp only [decide_eq_true_eq]; linarith only [hgt e he]
      rw [h1, h2, List.append_nil]
    have hfilt_R : ∀ s : ℝ, t_cur ≤ s → (∀ e ∈ mR, s < time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]!) →
        mR_full.filter (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ s)) = preR := by
      intro s hts hgt
      rw [hmR_sp, List.filter_append]
      have h1 : preR.filter (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ s)) = preR :=
        List.filter_eq_self.mpr fun e he ↦ decide_eq_true (by linarith only [hpreR_lt e he, hts])
      have h2 : mR.filter (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ s)) = [] :=
        List.filter_eq_nil_iff.mpr fun e he ↦ by
          simp only [decide_eq_true_eq]; linarith only [hgt e he]
      rw [h1, h2, List.append_nil]
    by_cases hc_nil : cands = []
    · -- **BASE CASE: `cands = []`** — no active candidates left; `pickEarliestCand = .done`!
      have hcL0 : cL = [] := by
        simp only [cands, List.append_eq_nil_iff] at hc_nil; exact hc_nil.1.1.1.1.1
      have hcR0 : cR = [] := by
        simp only [cands, List.append_eq_nil_iff] at hc_nil; exact hc_nil.1.1.1.1.2
      have hc10 : c1 = [] := by
        simp only [cands, List.append_eq_nil_iff] at hc_nil; exact hc_nil.1.1.1.2
      have hc20 : c2 = [] := by
        simp only [cands, List.append_eq_nil_iff] at hc_nil; exact hc_nil.1.1.2
      have hc30 : c3 = [] := by
        simp only [cands, List.append_eq_nil_iff] at hc_nil; exact hc_nil.1.2
      have hc40 : c4 = [] := by
        simp only [cands, List.append_eq_nil_iff] at hc_nil; exact hc_nil.2
      have hmL0 : mL = [] := by cases mL with | nil => rfl | cons e es => simp [cL] at hcL0
      have hmR0 : mR = [] := by cases mR with | nil => rfl | cons e es => simp [cR] at hcR0
      have hno1 : ∀ (h : 0 < iu),
          lexPos2Bool (cross2DMax R[H_L[iu - 1]]! R[u]! R[v]!) = false := by
        intro h; simp only [c1, h, ↓reduceDIte] at hc10
        cases hb : lexPos2Bool (cross2DMax R[H_L[iu - 1]]! R[u]! R[v]!)
        · rfl
        · simp [hb] at hc10
      have hno2 : ∀ (h : iu + 1 < H_L.length),
          lexPos2Bool (cross2DMax R[u]! R[H_L[iu + 1]]! R[v]!) = true := by
        intro h; simp only [c2, h, ↓reduceDIte] at hc20
        cases hb : lexPos2Bool (cross2DMax R[u]! R[H_L[iu + 1]]! R[v]!)
        · simp [hb] at hc20
        · rfl
      have hno3 : ∀ (h : 0 < iv),
          lexPos2Bool (cross2DMax R[u]! R[H_R[iv - 1]]! R[v]!) = true := by
        intro h; simp only [c3, h, ↓reduceDIte] at hc30
        cases hb : lexPos2Bool (cross2DMax R[u]! R[H_R[iv - 1]]! R[v]!)
        · simp [hb] at hc30
        · rfl
      have hno4 : ∀ (h : iv + 1 < H_R.length),
          lexPos2Bool (cross2DMax R[u]! R[v]! R[H_R[iv + 1]]!) = false := by
        intro h; simp only [c4, h, ↓reduceDIte] at hc40
        cases hb : lexPos2Bool (cross2DMax R[u]! R[v]! R[H_R[iv + 1]]!)
        · rfl
        · simp [hb] at hc40
      have hpick : pickEarliestCand R prev next u v [] [] = .done := by
        refine pickEarliestCand_eq_done ?_ ?_ ?_ ?_
        · intro u' hp; rw [hLL.2.2.2.1 iu hiu] at hp; split_ifs at hp with h0
          rw [← Option.some.inj hp]; exact hno1 h0
        · intro u' hn; rw [hLL.2.2.2.2 iu hiu] at hn; split_ifs at hn with h1
          rw [← Option.some.inj hn]; exact hno2 h1
        · intro v' hp; rw [hLR.2.2.2.1 iv hiv] at hp; split_ifs at hp with h0
          rw [← Option.some.inj hp]; exact hno3 h0
        · intro v' hn; rw [hLR.2.2.2.2 iv hiv] at hn; split_ifs at hn with h1
          rw [← Option.some.inj hn]; exact hno4 h1
      obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      subst hmL0 hmR0
      dsimp only
      simp only [mergeMoviesLoopM_succ, hpick, TimeM.time_bind,
        TimeM.ret_bind, TimeM.time_tick,
        TimeM.time_pure, TimeM.ret_pure, add_zero]
      refine ⟨by omega, hp, hn, fun _ _ ↦ ⟨trivial, trivial⟩, fun _ _ ↦ ⟨trivial, trivial⟩, ?_⟩
      refine ⟨hinitU, hacc_pw, by rw [List.map_reverse, List.nodup_reverse]; exact hacc_nd,
        fun e he ↦ let h := hacc_val e (List.mem_reverse.mp he); ⟨h.1, h.2.1⟩, ?_⟩
      intro s hs_non
      by_cases hlt : s < t_cur
      · exact hpast s hlt hs_non
      · push Not at hlt
        have hBr_s := activeBridgeAt_none_active_implies_valid_all_gt hLL.1 hLR.1
          (fun x hx ↦ hL_lt x (hL_sub x hx)) (fun x hx ↦ hR_lt x (hR_sub x hx))
          (fun a ha b hb ↦ hsep a (hL_sub a ha) b (hR_sub b hb)) h2D hBr hno1 hno2 hno3 hno4 s hlt
        have hHL_s : IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! s) L H_L := by
          have h1 := hmL_ex.2.2.2.2 s (fun a ha b hb c hc hab hbc ↦
            hs_non a (hU_eq ▸ Finset.mem_union_left _ ha) b (hU_eq ▸ Finset.mem_union_left _ hb)
              c (hU_eq ▸ Finset.mem_union_left _ hc) hab hbc)
          rwa [hfilt_L s hlt (fun _ h ↦ by simp at h), ← hHL_eq] at h1
        have hHR_s : IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! s) S_R H_R := by
          have h1 := hmR_ex.2.2.2.2 s (fun a ha b hb c hc hab hbc ↦
            hs_non a (hU_eq ▸ Finset.mem_union_right _ ha) b (hU_eq ▸ Finset.mem_union_right _ hb)
              c (hU_eq ▸ Finset.mem_union_right _ hc) hab hbc)
          rwa [hfilt_R s hlt (fun _ h ↦ by simp at h), ← hHR_eq] at h1
        have hfilt_acc : acc.reverse.filter
            (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ s)) = acc.reverse :=
          List.filter_eq_self.mpr fun e he ↦
            decide_eq_true (by linarith only [(hacc_val e (List.mem_reverse.mp he)).2.2, hlt])
        rw [hfilt_acc, ← hmer_eq, ← hU_eq]
        exact isLowerHullList_bridge_merge hsep (fun i hi j hj hij ↦
            hx_U s i (hU_eq ▸ hi) j (hU_eq ▸ hj) hij) hHL_s hHR_s hiu hiv
          hBr_s.2.2.1 hBr_s.2.2.2.1 hBr_s.2.2.2.2.1 hBr_s.2.2.2.2.2
    · -- **INDUCTIVE STEP: `cands ≠ []`** — pick minimum candidate time `tstar > t_cur`!
      obtain ⟨tstar, htstar_mem, htstar_min⟩ := list_exists_min cands hc_nil
      have ht_lt : t_cur < tstar := by
        simp only [cands, List.mem_append] at htstar_mem
        rcases htstar_mem with ((((h | h) | h) | h) | h) | h
        · cases mL with | nil => simp [cL] at h | cons e _ =>
            simp only [cL, List.mem_singleton] at h; rw [h]; exact hmL_gt e List.mem_cons_self
        · cases mR with | nil => simp [cR] at h | cons e _ =>
            simp only [cR, List.mem_singleton] at h; rw [h]; exact hmR_gt e List.mem_cons_self
        · simp only [c1] at h; split_ifs at h with h0 ha
          · simp only [List.mem_singleton] at h; rw [h]; exact hfut.1 h0 ha
          · exact (List.not_mem_nil h).elim
          · exact (List.not_mem_nil h).elim
        · simp only [c2] at h; split_ifs at h with h1 ha
          · simp only [List.mem_singleton] at h; rw [h]; exact hfut.2.1 h1 ha
          · exact (List.not_mem_nil h).elim
          · exact (List.not_mem_nil h).elim
        · simp only [c3] at h; split_ifs at h with h0 ha
          · simp only [List.mem_singleton] at h; rw [h]; exact hfut.2.2.1 h0 ha
          · exact (List.not_mem_nil h).elim
          · exact (List.not_mem_nil h).elim
        · simp only [c4] at h; split_ifs at h with h1 ha
          · simp only [List.mem_singleton] at h; rw [h]; exact hfut.2.2.2 h1 ha
          · exact (List.not_mem_nil h).elim
          · exact (List.not_mem_nil h).elim
      have htstar_ev : ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, a < b ∧ b < c ∧
          time3 ε₁ ε₂ R[a]! R[b]! R[c]! = tstar := by
        simp only [cands, List.mem_append] at htstar_mem
        rcases htstar_mem with ((((h | h) | h) | h) | h) | h
        · cases mL with
          | nil => simp [cL] at h
          | cons e _ =>
            simp only [cL, List.mem_singleton] at h
            have hv := (hmL_ex.2.2.2.1 e (by rw [hmL_sp]; simp)).1
            exact ⟨e.a, hU_eq ▸ Finset.mem_union_left _ hv.1,
              e.b, hU_eq ▸ Finset.mem_union_left _ hv.2.1,
              e.c, hU_eq ▸ Finset.mem_union_left _ hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, h.symm⟩
        · cases mR with
          | nil => simp [cR] at h
          | cons e _ =>
            simp only [cR, List.mem_singleton] at h
            have hv := (hmR_ex.2.2.2.1 e (by rw [hmR_sp]; simp)).1
            exact ⟨e.a, hU_eq ▸ Finset.mem_union_right _ hv.1,
              e.b, hU_eq ▸ Finset.mem_union_right _ hv.2.1,
              e.c, hU_eq ▸ Finset.mem_union_right _ hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, h.symm⟩
        · simp only [c1] at h; split_ifs at h with h0 ha
          · simp only [List.mem_singleton] at h
            have hu'L := hL_sub _ (List.getElem_mem (show iu - 1 < H_L.length by omega))
            exact ⟨H_L[iu - 1], hU_eq ▸ Finset.mem_union_left _ hu'L,
              u, hU_eq ▸ Finset.mem_union_left _ huL, v, hU_eq ▸ Finset.mem_union_right _ hvR,
              List.pairwise_iff_getElem.mp hLL.1 (iu - 1) iu (by omega) hiu (by omega),
              hsep u huL v hvR, h.symm⟩
          · exact (List.not_mem_nil h).elim
          · exact (List.not_mem_nil h).elim
        · simp only [c2] at h; split_ifs at h with h1 ha
          · simp only [List.mem_singleton] at h
            have hu'L := hL_sub _ (List.getElem_mem h1)
            exact ⟨u, hU_eq ▸ Finset.mem_union_left _ huL,
              H_L[iu + 1], hU_eq ▸ Finset.mem_union_left _ hu'L,
              v, hU_eq ▸ Finset.mem_union_right _ hvR,
              List.pairwise_iff_getElem.mp hLL.1 iu (iu + 1) hiu h1 (by omega),
              hsep _ hu'L v hvR, h.symm⟩
          · exact (List.not_mem_nil h).elim
          · exact (List.not_mem_nil h).elim
        · simp only [c3] at h; split_ifs at h with h0 ha
          · simp only [List.mem_singleton] at h
            have hv'R := hR_sub _ (List.getElem_mem (show iv - 1 < H_R.length by omega))
            exact ⟨u, hU_eq ▸ Finset.mem_union_left _ huL,
              H_R[iv - 1], hU_eq ▸ Finset.mem_union_right _ hv'R,
              v, hU_eq ▸ Finset.mem_union_right _ hvR,
              hsep u huL _ hv'R,
              List.pairwise_iff_getElem.mp hLR.1 (iv - 1) iv (by omega) hiv (by omega), h.symm⟩
          · exact (List.not_mem_nil h).elim
          · exact (List.not_mem_nil h).elim
        · simp only [c4] at h; split_ifs at h with h1 ha
          · simp only [List.mem_singleton] at h
            have hv'R := hR_sub _ (List.getElem_mem h1)
            exact ⟨u, hU_eq ▸ Finset.mem_union_left _ huL,
              v, hU_eq ▸ Finset.mem_union_right _ hvR,
              H_R[iv + 1], hU_eq ▸ Finset.mem_union_right _ hv'R,
              hsep u huL v hvR,
              List.pairwise_iff_getElem.mp hLR.1 iv (iv + 1) hiv h1 (by omega), h.symm⟩
          · exact (List.not_mem_nil h).elim
          · exact (List.not_mem_nil h).elim
      have hmL_pw : mL.Pairwise (fun e₁ e₂ ↦
          time3 ε₁ ε₂ R[e₁.a]! R[e₁.b]! R[e₁.c]! ≤ time3 ε₁ ε₂ R[e₂.a]! R[e₂.b]! R[e₂.c]!) := by
        have hp := hmL_ex.2.1; rw [hmL_sp, List.pairwise_append] at hp; exact hp.2.1
      have hmR_pw : mR.Pairwise (fun e₁ e₂ ↦
          time3 ε₁ ε₂ R[e₁.a]! R[e₁.b]! R[e₁.c]! ≤ time3 ε₁ ε₂ R[e₂.a]! R[e₂.b]! R[e₂.c]!) := by
        have hp := hmR_ex.2.1; rw [hmR_sp, List.pairwise_append] at hp; exact hp.2.1
      have hmL_ge : ∀ e ∈ mL, tstar ≤ time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! := by
        cases mL with
        | nil => intro _ h; simp at h
        | cons e0 es =>
          have h0 : tstar ≤ time3 ε₁ ε₂ R[e0.a]! R[e0.b]! R[e0.c]! :=
            htstar_min _ (by simp [cands, cL])
          intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact h0
          · exact le_trans h0 ((List.pairwise_cons.mp hmL_pw).1 e he')
      have hmR_ge : ∀ e ∈ mR, tstar ≤ time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! := by
        cases mR with
        | nil => intro _ h; simp at h
        | cons e0 es =>
          have h0 : tstar ≤ time3 ε₁ ε₂ R[e0.a]! R[e0.b]! R[e0.c]! :=
            htstar_min _ (by simp [cands, cR])
          intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact h0
          · exact le_trans h0 ((List.pairwise_cons.mp hmR_pw).1 e he')
      have hH_int : ∀ s, t_cur ≤ s → s < tstar →
          IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! s) L H_L ∧
          IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! s) S_R H_R := by
        have hHL_d := isLowerHullList_of_dense_interval hL_lt ht_lt
          (fun a ha b hb c hc hab hbc ↦ ht_non a (hL_lt a ha) b (hL_lt b hb) c (hL_lt c hc) hab hbc)
          (fun s hts hst hnon ↦ by
            have h1 := hmL_ex.2.2.2.2 s hnon
            rwa [hfilt_L s hts (fun e he ↦ lt_of_lt_of_le hst (hmL_ge e he)), ← hHL_eq] at h1)
        have hHR_d := isLowerHullList_of_dense_interval hR_lt ht_lt
          (fun a ha b hb c hc hab hbc ↦ ht_non a (hR_lt a ha) b (hR_lt b hb) c (hR_lt c hc) hab hbc)
          (fun s hts hst hnon ↦ by
            have h1 := hmR_ex.2.2.2.2 s hnon
            rwa [hfilt_R s hts (fun e he ↦ lt_of_lt_of_le hst (hmR_ge e he)), ← hHR_eq] at h1)
        exact fun s hts hst ↦ ⟨hHL_d s hts hst, hHR_d s hts hst⟩
      have hlim := activeBridgeAt_limit_support_and_neighbors hchain hL_lt hR_lt hsep h2D h3D
        ht_lt hH_int hBr
        (fun h ha ↦ htstar_min _ (by simp [cands, c1, u, v, h, ha]))
        (fun h ha ↦ htstar_min _ (by simp [cands, c2, u, v, h, ha]))
        (fun h ha ↦ htstar_min _ (by simp [cands, c3, u, v, h, ha]))
        (fun h ha ↦ htstar_min _ (by simp [cands, c4, u, v, h, ha]))
      dsimp only at hlim
      obtain ⟨hBr_int, hweak, hcol_orig⟩ := hlim
      obtain ⟨δ, hδ, hδ_lt_diff, hgap⟩ := exists_time3_gap ε₁ ε₂ R tstar (tstar - t_cur)
        (by linarith only [ht_lt])
      have ht_after_non : ∀ s, tstar < s → s ≤ tstar + δ →
          ∀ a < R.size, ∀ b < R.size, ∀ c < R.size, a < b → b < c →
            time3 ε₁ ε₂ R[a]! R[b]! R[c]! ≠ s := by
        intro s hs1 hs2 a ha b hb c hc hab hbc heq
        by_cases ht0 : time3 ε₁ ε₂ R[a]! R[b]! R[c]! = tstar
        · linarith only [hs1, heq, ht0]
        · have hg := hgap a ha b hb c hc hab hbc ht0
          rw [heq, abs_of_pos (by linarith only [hs1])] at hg; linarith only [hg, hs2]
      obtain ⟨batchL, mL', hmL_eq, hbatchL_t, hmL'_gt⟩ := split_sorted_at_tstar mL hmL_pw hmL_ge
      obtain ⟨batchR, mR', hmR_eq, hbatchR_t, hmR'_gt⟩ := split_sorted_at_tstar mR hmR_pw hmR_ge
      have hbatchL_info : ∀ ev ∈ batchL, ValidLowerHullFaceOn R L ev.a ev.b ev.c ∧
          time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! = tstar ∧ EventConsec H_L ev := by
        intro ev hev
        have hfull : ev ∈ mL_full := by rw [hmL_sp, hmL_eq]; simp [hev]
        have ⟨hve, hde⟩ := hmL_ex.2.2.2.1 ev hfull
        have hte := hbatchL_t ev hev
        exact ⟨hve, hte, validFace_eventConsec_before_time hchain hL_lt h2D h3D hδ hgap hve hde hte
          (hH_int (tstar - δ) (by linarith only [hδ_lt_diff]) (by linarith only [hδ])).1⟩
      have hbatchR_info : ∀ ev ∈ batchR, ValidLowerHullFaceOn R S_R ev.a ev.b ev.c ∧
          time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! = tstar ∧ EventConsec H_R ev := by
        intro ev hev
        have hfull : ev ∈ mR_full := by rw [hmR_sp, hmR_eq]; simp [hev]
        have ⟨hve, hde⟩ := hmR_ex.2.2.2.1 ev hfull
        have hte := hbatchR_t ev hev
        exact ⟨hve, hte, validFace_eventConsec_before_time hchain hR_lt h2D h3D hδ hgap hve hde hte
          (hH_int (tstar - δ) (by linarith only [hδ_lt_diff]) (by linarith only [hδ])).2⟩
      have hbatchL_nd : (batchL.map (fun e ↦ (e.a, e.b, e.c))).Nodup := by
        have hnd := hmL_ex.2.2.1
        rw [hmL_sp, hmL_eq, List.map_append, List.map_append, List.nodup_append,
          List.nodup_append] at hnd
        exact hnd.2.1.1
      have hbatchR_nd : (batchR.map (fun e ↦ (e.a, e.b, e.c))).Nodup := by
        have hnd := hmR_ex.2.2.1
        rw [hmR_sp, hmR_eq, List.map_append, List.map_append, List.nodup_append,
          List.nodup_append] at hnd
        exact hnd.2.1.1
      have hbatchL_disj : batchL.Pairwise (fun e₁ e₂ ↦ e₁.c ≤ e₂.a ∨ e₂.c ≤ e₁.a) := by
        have hpw_ne : batchL.Pairwise (fun e₁ e₂ ↦ (e₁.a, e₁.b, e₁.c) ≠ (e₂.a, e₂.b, e₂.c)) :=
          List.pairwise_map.mp hbatchL_nd
        exact hpw_ne.imp_of_mem fun {e₁ e₂} h1 h2 hne ↦
          simultaneous_events_disjoint_interval hchain hL_lt h2D h3D
            (hbatchL_info e₁ h1).1 (hbatchL_info e₂ h2).1 hne
            ((hbatchL_info e₁ h1).2.1.trans (hbatchL_info e₂ h2).2.1.symm)
      have hbatchR_disj : batchR.Pairwise (fun e₁ e₂ ↦ e₁.c ≤ e₂.a ∨ e₂.c ≤ e₁.a) := by
        have hpw_ne : batchR.Pairwise (fun e₁ e₂ ↦ (e₁.a, e₁.b, e₁.c) ≠ (e₂.a, e₂.b, e₂.c)) :=
          List.pairwise_map.mp hbatchR_nd
        exact hpw_ne.imp_of_mem fun {e₁ e₂} h1 h2 hne ↦
          simultaneous_events_disjoint_interval hchain hR_lt h2D h3D
            (hbatchR_info e₁ h1).1 (hbatchR_info e₂ h2).1 hne
            ((hbatchR_info e₁ h1).2.1.trans (hbatchR_info e₂ h2).2.1.symm)
      -- **Phase 1 (`mergePhaseL_run`)**:
      have hLenL : batchL.length + mL'.length = mL.length := by rw [hmL_eq, List.length_append]
      have hLenR : batchR.length + mR'.length = mR.length := by rw [hmR_eq, List.length_append]
      have hmR_hd : ∀ e, mR.head? = some e →
          e.a < e.b ∧ e.b < e.c ∧ e.c < R.size ∧ tstar ≤ time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! := by
        intro e he
        have hm : e ∈ mR := List.mem_of_head? he
        have hv := (hmR_ex.2.2.2.1 e (by rw [hmR_sp]; simp [hm])).1
        exact ⟨hv.2.2.2.1, hv.2.2.2.2.1, hR_lt e.c hv.2.2.1, hmR_ge e hm⟩
      obtain ⟨prev1, next1, hp1, hn1, hLL1, hLR1, hL1_sub, hlo1, hhi1,
          ⟨iu1, hiu1, hu1_eq, hmer1⟩, hemitL_val, ht_p1, hr_p1⟩ :=
        mergePhaseL_run (mL' := mL') hchain hhi hL_lt hR_lt hL_bd hR_bd h2D h3D hTime hR_sub
          hiv hmR_hd huL hweak batchL fuel prev next H_L iu acc (by omega) hp hn hLL hLR hL_sub
          hiu rfl hbatchL_info hbatchL_disj
      set H_L1 := batchL.foldl applyEventToList H_L
      set emittedL := batchL.filter (fun e ↦ decide (e.c ≤ u))
      -- **Phase 2 (`mergePhaseR_run`)**:
      have hmL'_hd : ∀ e, mL'.head? = some e →
          e.a < e.b ∧ e.b < e.c ∧ e.c < R.size ∧ tstar < time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! := by
        intro e he
        have hm : e ∈ mL' := List.mem_of_head? he
        have hv := (hmL_ex.2.2.2.1 e (by rw [hmL_sp, hmL_eq]; simp [hm])).1
        exact ⟨hv.2.2.2.1, hv.2.2.2.2.1, hL_lt e.c hv.2.2.1, hmL'_gt e hm⟩
      obtain ⟨prev2, next2, hp2, hn2, hLL2, hLR2, hR2_sub, hlo2, hhi2,
          ⟨iv1, hiv1, hv1_eq, hmer2⟩, hemitR_val, ht_p2, hr_p2⟩ :=
        mergePhaseR_run (mR' := mR') hchain hhi hL_lt hR_lt hL_bd hR_bd h2D h3D hTime hL1_sub
          hiu1 hmL'_hd hvR (by rw [hu1_eq]; exact hweak) batchR (fuel - batchL.length) prev1 next1
          H_R iv (emittedL.reverse ++ acc) (by omega) hp1 hn1 hLL1 hLR1 hR_sub hiv rfl
          hbatchR_info hbatchR_disj
      set H_R1 := batchR.foldl applyEventToList H_R
      set emittedR := batchR.filter (fun e ↦ decide (v ≤ e.a))
      -- Transfer `hcol_orig` from `(H_L, H_R)` to `(H_L1, H_R1)` via `merge_collinear_post`:
      have hcol_post := merge_collinear_post hchain hL_lt hR_lt hsep h2D h3D hLL.1 hLR.1 hLL1.1
        hLR2.1 hL_sub hR_sub hiu hiv hiu1 hiv1 hu1_eq hv1_eq hbatchL_info hbatchL_disj
        hbatchR_info hbatchR_disj hcol_orig
      dsimp only at hcol_post
      -- **Phase 3 (`mergePhaseBr_run`)**:
      have hmR'_hd : ∀ e, mR'.head? = some e →
          e.a < e.b ∧ e.b < e.c ∧ e.c < R.size ∧ tstar < time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! := by
        intro e he
        have hm : e ∈ mR' := List.mem_of_head? he
        have hv := (hmR_ex.2.2.2.1 e (by rw [hmR_sp, hmR_eq]; simp [hm])).1
        exact ⟨hv.2.2.2.1, hv.2.2.2.2.1, hR_lt e.c hv.2.2.1, hmR'_gt e hm⟩
      -- Fuel check when a bridge step fires (`1 ≤ fuel - batchL.length - batchR.length`):
      have hmL_len : mL.length = batchL.length + mL'.length := by rw [hmL_eq, List.length_append]
      have hmR_len : mR.length = batchR.length + mR'.length := by rw [hmR_eq, List.length_append]
      have hfuel_br : (∃ m ∈ L ∪ S_R, m ≠ H_L1[iu1] ∧ m ≠ H_R1[iv1] ∧
          cross2D (projT ε₁ ε₂ R[H_L1[iu1]]! tstar) (projT ε₁ ε₂ R[H_R1[iv1]]! tstar)
            (projT ε₁ ε₂ R[m]! tstar) = 0) → 1 ≤ fuel - batchL.length - batchR.length := fun _ ↦
        nat_merge_fuel_br hmL_len hmR_len hΦ hfuel
      obtain ⟨steps, iu', iv', emittedBr, hsteps_le, hsteps_eq, hbr_len1, hBr', hph3, hbr_val⟩ :=
        mergePhaseBr_run hchain hhi hL_lt hR_lt hL_bd hR_bd h2D h3D hTime hLL2 hLR2 hL1_sub hR2_sub
          hiu1 hiv1 hδ hgap hmL'_hd hmR'_hd (by rw [hu1_eq, hv1_eq]; exact hweak) hcol_post hfuel_br
      obtain ⟨hweak', hmer3, ht_p3, hr_p3⟩ := hph3 hBr'.1 hBr'.2.1
      -- Assemble `acc_new := emittedBr ++ emittedR.reverse ++ emittedL.reverse ++ acc`:
      set acc_new := emittedBr ++ (emittedR.reverse ++ (emittedL.reverse ++ acc))
      have hbr_rev : emittedBr.reverse = emittedBr := by
        cases emittedBr with | nil => rfl | cons e es =>
          have : es = [] := List.eq_nil_of_length_eq_zero
            (by simp only [List.length_cons] at hbr_len1; omega)
          subst this; rfl
      have hacc_new_rev : acc_new.reverse = acc.reverse ++ emittedL ++ emittedR ++ emittedBr := by
        simp only [acc_new, List.reverse_append, List.reverse_reverse, hbr_rev, List.append_assoc]
      have hstep_all_t : ∀ e ∈ emittedL ++ emittedR ++ emittedBr,
          time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! = tstar := by
        intro e he
        simp only [List.mem_append] at he
        rcases he with (hL' | hR') | hB'
        · exact hbatchL_t e (List.mem_of_mem_filter hL')
        · exact hbatchR_t e (List.mem_of_mem_filter hR')
        · exact (hbr_val e hB').2.2.1
      have hacc_new_val : ∀ e ∈ acc_new, ValidLowerHullFaceOn R U e.a e.b e.c ∧
          e.isDel = lexPos2Bool (cross2DMax R[e.a]! R[e.b]! R[e.c]!) ∧
          time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! < tstar + δ := by
        intro e he
        simp only [acc_new, List.mem_append, List.mem_reverse] at he
        rcases he with hB' | hR' | hL' | hA'
        · have hb := hbr_val e hB'
          exact ⟨hU_eq ▸ hb.1, hb.2.1, by linarith only [hb.2.2.1, hδ]⟩
        · have hr := hemitR_val e hR'
          have hf := hmR_ex.2.2.2.1 e (by rw [hmR_sp, hmR_eq]; simp [List.mem_of_mem_filter hR'])
          exact ⟨hU_eq ▸ hr.1, hf.2,
            by linarith only [hbatchR_t e (List.mem_of_mem_filter hR'), hδ]⟩
        · have hl := hemitL_val e hL'
          have hf := hmL_ex.2.2.2.1 e (by rw [hmL_sp, hmL_eq]; simp [List.mem_of_mem_filter hL'])
          exact ⟨hU_eq ▸ hl.1, hf.2,
            by linarith only [hbatchL_t e (List.mem_of_mem_filter hL'), hδ]⟩
        · have ha := hacc_val e hA'
          exact ⟨ha.1, ha.2.1, by linarith only [ha.2.2, ht_lt, hδ]⟩
      have hacc_new_nd : (acc_new.map (fun e ↦ (e.a, e.b, e.c))).Nodup :=
        merge_acc_nodup ht_lt hacc_nd hacc_val
          (hbatchL_nd.sublist (List.Sublist.map _ (List.filter_sublist)))
          (hbatchR_nd.sublist (List.Sublist.map _ (List.filter_sublist)))
          hbr_len1 hstep_all_t
          (fun e he ↦ (hemitL_val e he).2)
          (fun e he ↦ ⟨(hemitR_val e he).2,
            lt_trans (hemitR_val e he).1.2.2.2.1 (hemitR_val e he).1.2.2.2.2.1⟩)
          (fun e he ↦ ⟨(hbr_val e he).2.2.2.1, (hbr_val e he).2.2.2.2⟩)
      have hacc_new_len_le : acc_new.length ≤ 3 * (hi - lo) := by
        have h1 := validLowerHullFaces_card_le hchain hU_lt hacc_new_nd (fun t ht ↦ by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact (hacc_new_val e he).1)
        rw [List.length_map, hU_card] at h1; exact h1
      -- Progress: `batchL.length + batchR.length + emittedBr.length ≥ 1`!
      have hprog : 1 ≤ batchL.length + batchR.length + emittedBr.length := by
        clear hph3 ht_p3 hr_p3
        by_contra h0
        have h0' : batchL.length + batchR.length + emittedBr.length = 0 :=
          Nat.eq_zero_of_not_pos (fun hp' ↦ h0 hp')
        rcases Nat.add_eq_zero_iff.mp h0' with ⟨h01, hB0'⟩
        rcases Nat.add_eq_zero_iff.mp h01 with ⟨hBL0', hBR0'⟩
        have hBL0 : batchL = [] := List.eq_nil_of_length_eq_zero hBL0'
        have hBR0 : batchR = [] := List.eq_nil_of_length_eq_zero hBR0'
        have hB0 : emittedBr = [] := List.eq_nil_of_length_eq_zero hB0'
        have hHL1_eq : H_L1 = H_L := by simp [H_L1, hBL0]
        have hHR1_eq : H_R1 = H_R := by simp [H_R1, hBR0]
        have hiu1_eq : iu1 = iu :=
          (List.Nodup.getElem_inj_iff (hLL.1.imp (fun h ↦ ne_of_lt h))).mp
            (show H_L[iu1]'(by rw [← hHL1_eq]; exact hiu1) = H_L[iu] by
              simpa [hBL0, u] using hu1_eq)
        have hiv1_eq : iv1 = iv :=
          (List.Nodup.getElem_inj_iff (hLR.1.imp (fun h ↦ ne_of_lt h))).mp
            (show H_R[iv1]'(by rw [← hHR1_eq]; exact hiv1) = H_R[iv] by
              simpa [hBR0, v] using hv1_eq)
        have hBr'_orig : ActiveBridgeAt ε₁ ε₂ R H_L H_R iu' iv' (tstar + δ) := by
          simpa [hHL1_eq, hHR1_eq] using hBr'
        have hmer_orig : H_L.take (iu' + 1) ++ H_R.drop iv' =
            H_L.take (iu + 1) ++ H_R.drop iv := by
          simpa [hHL1_eq, hHR1_eq, hiu1_eq, hiv1_eq, hB0] using hmer3
        simp only [cands, List.mem_append] at htstar_mem
        rcases htstar_mem with ((((h | h) | h) | h) | h) | h
        · cases mL with
          | nil => simp [cL] at h
          | cons e es =>
            simp only [cL, List.mem_singleton] at h
            rw [hBL0, List.nil_append] at hmL_eq
            have h1 := hmL'_gt e (by rw [← hmL_eq]; exact List.mem_cons_self)
            linarith only [h, h1]
        · cases mR with
          | nil => simp [cR] at h
          | cons e es =>
            simp only [cR, List.mem_singleton] at h
            rw [hBR0, List.nil_append] at hmR_eq
            have h1 := hmR'_gt e (by rw [← hmR_eq]; exact List.mem_cons_self)
            linarith only [h, h1]
        · simp only [c1] at h; split_ifs at h with h0' ha
          · simp only [List.mem_singleton] at h
            exact bridge_no_step_contra hL_lt hR_lt hL_bd hR_bd h2D hLL.1 hLR.1 hL_sub hR_sub
              hiu hiv hδ hBr'_orig hmer_orig (Or.inl ⟨h0', ha, h⟩)
          · exact (List.not_mem_nil h).elim
          · exact (List.not_mem_nil h).elim
        · simp only [c2] at h; split_ifs at h with h1' ha
          · simp only [List.mem_singleton] at h
            exact bridge_no_step_contra hL_lt hR_lt hL_bd hR_bd h2D hLL.1 hLR.1 hL_sub hR_sub
              hiu hiv hδ hBr'_orig hmer_orig (Or.inr (Or.inl ⟨h1', ha, h⟩))
          · exact (List.not_mem_nil h).elim
          · exact (List.not_mem_nil h).elim
        · simp only [c3] at h; split_ifs at h with h0' ha
          · simp only [List.mem_singleton] at h
            exact bridge_no_step_contra hL_lt hR_lt hL_bd hR_bd h2D hLL.1 hLR.1 hL_sub hR_sub
              hiu hiv hδ hBr'_orig hmer_orig (Or.inr (Or.inr (Or.inl ⟨h0', ha, h⟩)))
          · exact (List.not_mem_nil h).elim
          · exact (List.not_mem_nil h).elim
        · simp only [c4] at h; split_ifs at h with h1' ha
          · simp only [List.mem_singleton] at h
            exact bridge_no_step_contra hL_lt hR_lt hL_bd hR_bd h2D hLL.1 hLR.1 hL_sub hR_sub
              hiu hiv hδ hBr'_orig hmer_orig (Or.inr (Or.inr (Or.inr ⟨h1', ha, h⟩)))
          · exact (List.not_mem_nil h).elim
          · exact (List.not_mem_nil h).elim
      -- Check new potential `Φ' < Φ` and apply strong IH!
      have hacc_new_len : acc_new.length =
          emittedBr.length + emittedR.length + emittedL.length + acc.length := by
        simp only [acc_new, List.length_append, List.length_reverse, Nat.add_assoc]
      set Φ' := mL'.length + mR'.length + (3 * (hi - lo) - acc_new.length)
      obtain ⟨hΦ'_lt, hfuel'⟩ := nat_merge_step_arith hmL_len hmR_len hΦ rfl hfuel hacc_len_le
        hacc_new_len_le hacc_new_len hsteps_eq hprog
      have hmL'_gt' : ∀ e ∈ mL', tstar + δ < time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! := by
        intro e he
        have hv := (hmL_ex.2.2.2.1 e (by rw [hmL_sp, hmL_eq]; simp [he])).1
        have hgt := hmL'_gt e he
        have hg := hgap e.a (hL_lt _ hv.1) e.b (hL_lt _ hv.2.1) e.c (hL_lt _ hv.2.2.1)
          hv.2.2.2.1 hv.2.2.2.2.1 hgt.ne'
        rw [abs_of_pos (sub_pos.mpr hgt)] at hg; linarith only [hg]
      have hmR'_gt' : ∀ e ∈ mR', tstar + δ < time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! := by
        intro e he
        have hv := (hmR_ex.2.2.2.1 e (by rw [hmR_sp, hmR_eq]; simp [he])).1
        have hgt := hmR'_gt e he
        have hg := hgap e.a (hR_lt _ hv.1) e.b (hR_lt _ hv.2.1) e.c (hR_lt _ hv.2.2.1)
          hv.2.2.2.1 hv.2.2.2.2.1 hgt.ne'
        rw [abs_of_pos (sub_pos.mpr hgt)] at hg; linarith only [hg]
      have hacc_new_pw : acc_new.reverse.Pairwise (fun e₁ e₂ ↦
          time3 ε₁ ε₂ R[e₁.a]! R[e₁.b]! R[e₁.c]! ≤ time3 ε₁ ε₂ R[e₂.a]! R[e₂.b]! R[e₂.c]!) := by
        rw [hacc_new_rev, show acc.reverse ++ emittedL ++ emittedR ++ emittedBr =
          acc.reverse ++ (emittedL ++ emittedR ++ emittedBr) by simp [List.append_assoc],
          List.pairwise_append]
        refine ⟨hacc_pw, ?_, fun a ha b hb ↦ by
          have h1 := (hacc_val a (List.mem_reverse.mp ha)).2.2
          have h2 := hstep_all_t b hb; linarith only [h1, h2, ht_lt]⟩
        exact List.pairwise_of_forall_mem_list fun a ha b hb ↦ by
          rw [hstep_all_t a ha, hstep_all_t b hb]
      have hmer_new : H_L1.take (iu' + 1) ++ H_R1.drop iv' =
          acc_new.reverse.foldl applyEventToList initU := by
        rw [hmer3, hmer2, hmer1, hmer_eq, hacc_new_rev, List.foldl_append, List.foldl_append,
          List.foldl_append]
      have hpast_new : ∀ s < tstar + δ,
          (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → time3 ε₁ ε₂ R[a]! R[b]! R[c]! ≠ s) →
          IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! s) U
            ((acc_new.reverse.filter
              (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ s))).foldl
              applyEventToList initU) := by
        clear hph3 ht_p3 hr_p3
        intro s hs_lt hs_non
        rcases lt_trichotomy s tstar with hlt | rfl | hgt
        · -- `s < tstar`: all events emitted at `tstar` are filtered out!
          have hfilt_eq : acc_new.reverse.filter
              (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ s)) =
              acc.reverse.filter (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ s)) := by
            have hnil : (emittedL ++ emittedR ++ emittedBr).filter
                (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ s)) = [] :=
              List.filter_eq_nil_iff.mpr fun e he ↦ by
                simp only [decide_eq_true_eq]; linarith only [hstep_all_t e he, hlt]
            rw [hacc_new_rev, show acc.reverse ++ emittedL ++ emittedR ++ emittedBr =
              acc.reverse ++ (emittedL ++ emittedR ++ emittedBr) by simp [List.append_assoc],
              List.filter_append, hnil, List.append_nil]
          rw [hfilt_eq]
          by_cases hs_cur : s < t_cur
          · exact hpast s hs_cur hs_non
          · push Not at hs_cur
            have hf0 : acc.reverse.filter
                (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ s)) = acc.reverse :=
              List.filter_eq_self.mpr fun e he ↦
                decide_eq_true (by linarith only [(hacc_val e (List.mem_reverse.mp he)).2.2,
                  hs_cur])
            rw [hf0, ← hmer_eq, ← hU_eq]
            have hHs := hH_int s hs_cur hlt
            have hBs := hBr_int s hs_cur hlt
            exact isLowerHullList_bridge_merge hsep (fun i hi j hj hij ↦
                hx_U s i (hU_eq ▸ hi) j (hU_eq ▸ hj) hij) hHs.1 hHs.2 hiu hiv
              hBs.2.2.1 hBs.2.2.2.1 hBs.2.2.2.2.1 hBs.2.2.2.2.2
        · -- `s = tstar` contradicts `hs_non` via `htstar_ev`!
          obtain ⟨a, ha, b, hb, c, hc, hab, hbc, heq⟩ := htstar_ev
          exact (hs_non a ha b hb c hc hab hbc heq).elim
        · -- `tstar < s < tstar + δ`: ALL events of `acc_new` have `time3 ≤ tstar < s`!
          have hfilt_eq : acc_new.reverse.filter
              (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ s)) = acc_new.reverse := by
            refine List.filter_eq_self.mpr fun e he ↦ decide_eq_true ?_
            rw [hacc_new_rev, show acc.reverse ++ emittedL ++ emittedR ++ emittedBr =
              acc.reverse ++ (emittedL ++ emittedR ++ emittedBr) by simp [List.append_assoc],
              List.mem_append] at he
            rcases he with hA | hS
            · linarith only [(hacc_val e (List.mem_reverse.mp hA)).2.2, ht_lt, hgt]
            · linarith only [hstep_all_t e hS, hgt]
          rw [hfilt_eq, ← hmer_new, ← hU_eq]
          have hHL1_s : IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! s) L H_L1 := by
            have h1 := hmL_ex.2.2.2.2 s (fun a ha b hb c hc hab hbc ↦
              hs_non a (hU_eq ▸ Finset.mem_union_left _ ha) b (hU_eq ▸ Finset.mem_union_left _ hb)
                c (hU_eq ▸ Finset.mem_union_left _ hc) hab hbc)
            have hfL : mL_full.filter (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ s)) =
                preL ++ batchL := by
              rw [hmL_sp, hmL_eq, ← List.append_assoc, List.filter_append,
                List.filter_eq_self.mpr (fun e he ↦ decide_eq_true (by
                  rcases List.mem_append.mp he with h1' | h2'
                  · linarith only [hpreL_lt e h1', ht_lt, hgt]
                  · linarith only [hbatchL_t e h2', hgt])),
                List.filter_eq_nil_iff.mpr (fun e he ↦ by
                  simp only [decide_eq_true_eq]; linarith only [hmL'_gt' e he, hs_lt]),
                List.append_nil]
            rwa [hfL, List.foldl_append, ← hHL_eq] at h1
          have hHR1_s : IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! s) S_R H_R1 := by
            have h1 := hmR_ex.2.2.2.2 s (fun a ha b hb c hc hab hbc ↦
              hs_non a (hU_eq ▸ Finset.mem_union_right _ ha) b (hU_eq ▸ Finset.mem_union_right _ hb)
                c (hU_eq ▸ Finset.mem_union_right _ hc) hab hbc)
            have hfR : mR_full.filter (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ s)) =
                preR ++ batchR := by
              rw [hmR_sp, hmR_eq, ← List.append_assoc, List.filter_append,
                List.filter_eq_self.mpr (fun e he ↦ decide_eq_true (by
                  rcases List.mem_append.mp he with h1' | h2'
                  · linarith only [hpreR_lt e h1', ht_lt, hgt]
                  · linarith only [hbatchR_t e h2', hgt])),
                List.filter_eq_nil_iff.mpr (fun e he ↦ by
                  simp only [decide_eq_true_eq]; linarith only [hmR'_gt' e he, hs_lt]),
                List.append_nil]
            rwa [hfR, List.foldl_append, ← hHR_eq] at h1
          have hBs := activeBridgeAt_open_between hL1_sub hR2_sub hδ hBr' hweak' s hgt hs_lt
          exact isLowerHullList_bridge_merge hsep (fun i hi j hj hij ↦
              hx_U s i (hU_eq ▸ hi) j (hU_eq ▸ hj) hij) hHL1_s hHR1_s hBr'.1 hBr'.2.1
            hBs.2.2.1 hBs.2.2.2.1 hBs.2.2.2.2.1 hBs.2.2.2.2.2
      -- Invoke strong IH at `Φ' < Φ` and `tstar + δ`:
      have hrec := ih Φ' hΦ'_lt (fuel - batchL.length - batchR.length - steps) prev2 next2
        H_L1 H_R1 iu' iv' (preL ++ batchL) mL' (preR ++ batchR) mR' acc_new (tstar + δ)
        rfl hfuel' hp2 hn2 hLL2 hLR2 hL1_sub hR2_sub hBr'
        (ht_after_non (tstar + δ) (by linarith only [hδ]) le_rfl)
        (by rw [hmL_sp, hmL_eq, List.append_assoc])
        (fun e he ↦ by rcases List.mem_append.mp he with h1' | h2'
                       · linarith only [hpreL_lt e h1', ht_lt, hδ]
                       · linarith only [hbatchL_t e h2', hδ])
        hmL'_gt' (by rw [List.foldl_append, ← hHL_eq])
        (by rw [hmR_sp, hmR_eq, List.append_assoc])
        (fun e he ↦ by rcases List.mem_append.mp he with h1' | h2'
                       · linarith only [hpreR_lt e h1', ht_lt, hδ]
                       · linarith only [hbatchR_t e h2', hδ])
        hmR'_gt' (by rw [List.foldl_append, ← hHR_eq])
        hacc_new_pw hacc_new_nd hacc_new_val hmer_new hpast_new
      dsimp only at hrec ⊢
      -- Stitch Phase 1 + Phase 2 + Phase 3 + IH time & return values!
      have htime_stitch : (mergeMoviesLoopM R fuel prev next u v mL mR acc).time =
          batchL.length + batchR.length + steps +
            (mergeMoviesLoopM R (fuel - batchL.length - batchR.length - steps) prev2 next2
              (H_L1[iu']'hBr'.1) (H_R1[iv']'hBr'.2.1) mL' mR' acc_new).time := by
        rw [hmL_eq, show v = H_R[iv] from rfl, ht_p1, hmR_eq, ← hu1_eq,
          show H_R[iv] = v from rfl, ht_p2, ← hv1_eq, ht_p3, Nat.add_assoc, Nat.add_assoc]
      have hret_stitch : (mergeMoviesLoopM R fuel prev next u v mL mR acc).ret =
          (mergeMoviesLoopM R (fuel - batchL.length - batchR.length - steps) prev2 next2
            (H_L1[iu']'hBr'.1) (H_R1[iv']'hBr'.2.1) mL' mR' acc_new).ret := by
        rw [hmL_eq, show v = H_R[iv] from rfl, hr_p1, hmR_eq, ← hu1_eq,
          show H_R[iv] = v from rfl, hr_p2, ← hv1_eq, hr_p3]
      rw [htime_stitch, hret_stitch]
      have htb : batchL.length + batchR.length + steps +
          (mergeMoviesLoopM R (fuel - batchL.length - batchR.length - steps) prev2 next2
            (H_L1[iu']'hBr'.1) (H_R1[iv']'hBr'.2.1) mL' mR' acc_new).time ≤ Φ + 1 := by
        rw [hΦ]
        exact nat_merge_time_bound hrec.1 hmL_len hmR_len hacc_len_le hacc_new_len_le hacc_new_len
          hsteps_eq
      refine ⟨htb, hrec.2.1, hrec.2.2.1,
        fun x hx ↦ ⟨(hrec.2.2.2.1 x hx).1.trans ((hlo2 x hx).1.trans (hlo1 x hx).1),
          (hrec.2.2.2.1 x hx).2.trans ((hlo2 x hx).2.trans (hlo1 x hx).2)⟩,
        fun x hx ↦ ⟨(hrec.2.2.2.2.1 x hx).1.trans ((hhi2 x hx).1.trans (hhi1 x hx).1),
          (hrec.2.2.2.2.1 x hx).2.trans ((hhi2 x hx).2.trans (hhi1 x hx).2)⟩,
        hrec.2.2.2.2.2⟩

end

end Papers.arxiv_2007_08123
