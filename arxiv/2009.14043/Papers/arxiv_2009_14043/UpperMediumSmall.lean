module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Joachim Boeckenhauer, Elisabet
   Burjons, Fabian Frei, Juraj Hromkovic, Henri Lotze, Peter Rossmanith, "Online Simple Knapsack
   with Reservation Costs", arXiv:2009.14043, https://arxiv.org/abs/2009.14043. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_14043.UpperMedium
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Small-Item Insertion Lemma for Algorithm 2 (`lem:smallelements`)

This module formalizes Lemma 8 (`lem:smallelements`, `main.tex:1004-1021`) of Boeckenhauer,
Burjons, Frei, Hromkovic, Lotze, and Rossmanith, *Online Simple Knapsack with Reservation Costs*
(`arXiv:2009.14043`).

## Main results

* `lem_smallelements_insert_before_trigger`: non-vacuous structural insertion theorem showing that
  inserting any list `ss` of small items before the trigger index `k` of Algorithm 2 either
  achieves competitive ratio `≤ 2 + α` directly, or increases the gain by at least
  `(1 - α) * ss.sum` while increasing `optGain` by at most `ss.sum`.
* `lem_smallelements`: Lemma 8 (`lem:smallelements`), deducing via the mediant inequality that
  inserting small items before the trigger either achieves ratio `≤ 2 + α` or does not worsen the
  competitive ratio `optGain / gain`.
-/

public section

namespace Papers.arxiv_2009_14043

/-- Helper: `optGain (xs.take k ++ ss ++ xs.drop k) ≤ optGain xs + ss.sum`. -/
private theorem optGain_insert_le {xs ss : List ℝ} (hxs : ValidInstance xs)
    (hss : ValidInstance ss) {k : ℕ} (hk : k ≤ xs.length) :
    optGain (xs.take k ++ ss ++ xs.drop k) ≤ optGain xs + ss.sum := by
  classical
  set ys := xs.take k ++ ss ++ xs.drop k
  obtain ⟨S, hSle, hSeq⟩ := exists_optPacking ys
  rw [← hSeq]
  have htk : (xs.take k).length = k := by simp [List.length_take]; omega
  have hys_len : ys.length = xs.length + ss.length := by
    simp [ys, List.length_append, List.length_take, List.length_drop]; omega
  let Sx : Finset (Fin ys.length) := S.filter fun i => i.val < k ∨ k + ss.length ≤ i.val
  let Ss : Finset (Fin ys.length) := S.filter fun i => k ≤ i.val ∧ i.val < k + ss.length
  have hpart : S = Sx ∪ Ss := by
    ext i; simp only [Sx, Ss, Finset.mem_union, Finset.mem_filter]; constructor
    · intro hi; by_cases h1 : i.val < k
      · exact Or.inl ⟨hi, Or.inl h1⟩
      · by_cases h2 : i.val < k + ss.length
        · exact Or.inr ⟨hi, by omega, h2⟩
        · exact Or.inl ⟨hi, Or.inr (by omega)⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hdisj : Disjoint Sx Ss := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    omega
  rw [hpart, packingSum_union ys hdisj]
  -- Bound packingSum ys Sx ≤ optGain xs via embedding into Fin xs.length
  have hSx_le : packingSum ys Sx ≤ optGain xs := by
    by_cases hxs_emp : xs.length = 0
    · have hSx_emp : Sx = ∅ := by
        ext i; simp only [Sx, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _; have := i.isLt; omega
      rw [hSx_emp, packingSum_empty]; exact optGain_nonneg xs
    · have hxs_pos : 0 < xs.length := Nat.pos_of_ne_zero hxs_emp
      let f : Fin ys.length → Fin xs.length := fun i =>
        if h1 : i.val < k then ⟨i.val, by omega⟩
        else if h2 : k + ss.length ≤ i.val then ⟨i.val - ss.length, by omega⟩
        else ⟨0, hxs_pos⟩
      have hfinj : Set.InjOn f (Sx : Set (Fin ys.length)) := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        apply Fin.ext
        have hval := congrArg Fin.val hab
        dsimp only [f] at hval
        rcases ha' with ha1 | ha2 <;> rcases hb' with hb1 | hb2
        · simp only [ha1, hb1, ↓reduceDIte] at hval; exact hval
        · simp only [ha1, hb2, show ¬ b.val < k by omega, ↓reduceDIte] at hval; omega
        · simp only [ha2, hb1, show ¬ a.val < k by omega, ↓reduceDIte] at hval; omega
        · simp only [ha2, hb2, show ¬ a.val < k by omega, show ¬ b.val < k by omega,
            ↓reduceDIte] at hval; omega
      have hfget : ∀ i ∈ Sx, xs[f i] = ys[i] := by
        intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        have hlen1 : (xs.take k ++ ss).length = k + ss.length := by
          simp [List.length_append, htk]
        rcases hi' with h1 | h2
        · have hfi : (f i).val = i.val := by simp [f, h1]
          have hys_i : ys[i] = xs[i.val]'(by omega) := by
            have hlt : i.val < (xs.take k ++ ss ++ xs.drop k).length := i.isLt
            change (xs.take k ++ ss ++ xs.drop k)[i.val]'hlt = xs[i.val]'(by omega)
            rw [List.getElem_append_left (by omega : i.val < (xs.take k ++ ss).length),
              List.getElem_append_left (by omega : i.val < (xs.take k).length), List.getElem_take]
          simp only [Fin.getElem_fin, hfi, hys_i]
        · have hfi : (f i).val = i.val - ss.length := by
            simp [f, show ¬ i.val < k by omega, h2]
          have hys_i : ys[i] = xs[i.val - ss.length]'(by omega) := by
            have hlt : i.val < (xs.take k ++ ss ++ xs.drop k).length := i.isLt
            change (xs.take k ++ ss ++ xs.drop k)[i.val]'hlt = xs[i.val - ss.length]'(by omega)
            rw [List.getElem_append_right (by omega : (xs.take k ++ ss).length ≤ i.val),
              List.getElem_drop]
            congr 1; omega
          simp only [Fin.getElem_fin, hfi, hys_i]
      have hsum_img : packingSum xs (Sx.image f) = packingSum ys Sx := by
        rw [packingSum_eq_sum, packingSum_eq_sum, Finset.sum_image hfinj]
        exact Finset.sum_congr rfl hfget
      have hvalid_ys : ValidInstance ys := by
        rw [validInstance_iff]; intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · rcases List.mem_append.mp hx1 with hx1a | hx1b
          · exact validInstance_iff.mp hxs x (List.mem_of_mem_take hx1a)
          · exact validInstance_iff.mp hss x hx1b
        · exact validInstance_iff.mp hxs x (List.mem_of_mem_drop hx2)
      have hSx_le1 : packingSum ys Sx ≤ 1 := by
        have h1 := packingSum_nonneg hvalid_ys Ss
        rw [hpart, packingSum_union ys hdisj] at hSle
        linarith
      rw [← hsum_img]
      exact le_optGain (by linarith)
  -- Bound packingSum ys Ss ≤ ss.sum via embedding into Fin ss.length
  have hSs_le : packingSum ys Ss ≤ ss.sum := by
    by_cases hss_emp : ss.length = 0
    · have hSs_emp : Ss = ∅ := by
        ext i; simp only [Ss, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _; omega
      rw [hSs_emp, packingSum_empty]
      have : ss = [] := List.eq_nil_of_length_eq_zero hss_emp
      simp [this]
    · have hss_pos : 0 < ss.length := Nat.pos_of_ne_zero hss_emp
      let g' : Fin ys.length → Fin ss.length := fun i =>
        if h : k ≤ i.val ∧ i.val < k + ss.length then ⟨i.val - k, by omega⟩ else ⟨0, hss_pos⟩
      have hginj : Set.InjOn g' (Ss : Set (Fin ys.length)) := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        apply Fin.ext
        have hval := congrArg Fin.val hab
        simp only [g', ha', hb', and_self, ↓reduceDIte] at hval
        omega
      have hgget : ∀ i ∈ Ss, ss[g' i] = ys[i] := by
        intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        have hgi : (g' i).val = i.val - k := by simp [g', hi']
        have hlen1 : (xs.take k ++ ss).length = k + ss.length := by
          simp [List.length_append, htk]
        have hys_i : ys[i] = ss[i.val - k]'(by omega) := by
          have hlt : i.val < (xs.take k ++ ss ++ xs.drop k).length := i.isLt
          change (xs.take k ++ ss ++ xs.drop k)[i.val]'hlt = ss[i.val - k]'(by omega)
          rw [List.getElem_append_left (by omega : i.val < (xs.take k ++ ss).length),
            List.getElem_append_right (by omega : (xs.take k).length ≤ i.val)]
          congr 1; omega
        simp only [Fin.getElem_fin, hgi, hys_i]
      have hsum_img : packingSum ss (Ss.image g') = packingSum ys Ss := by
        rw [packingSum_eq_sum, packingSum_eq_sum, Finset.sum_image hginj]
        exact Finset.sum_congr rfl hgget
      rw [← hsum_img, ← packingSum_univ]
      exact packingSum_le_of_subset hss (Finset.subset_univ _)
  linarith

/-- Non-vacuous core of Lemma 8 (`lem:smallelements`, `main.tex:1004-1009`): for `0 < α < φ - 1`,
given any valid sequence `xs` triggering Algorithm 2 at `k`, inserting any list `ss` of valid
small items immediately before `xs[k]` yields a sequence `ys = xs.take k ++ ss ++ xs.drop k`
such that EITHER Algorithm 2 achieves competitive ratio `≤ 2 + α` on `ys`, OR Algorithm 2 still
triggers at `k + ss.length` with `(algMedium α).gain α xs + (1 - α) * ss.sum ≤
(algMedium α).gain α ys` and `optGain ys ≤ optGain xs + ss.sum`. -/
theorem lem_smallelements_insert_before_trigger {α : ℝ} (hα0 : 0 < α)
    (hφ : α < Real.goldenRatio - 1)
    {xs ss : List ℝ} (hxs : ValidInstance xs) (hss : ValidInstance ss)
    (hsmall : ∀ s ∈ ss, IsSmallItem α s)
    {k : Fin xs.length} (htrig : IsTriggerAt α (1 / (2 + α)) xs k) :
    let ys := xs.take k.val ++ ss ++ xs.drop k.val
    optGain ys ≤ (2 + α) * (algMedium α).gain α ys ∨
    ((algMedium α).gain α xs + (1 - α) * ss.sum ≤ (algMedium α).gain α ys ∧
      optGain ys ≤ optGain xs + ss.sum) := by
  classical
  intro ys
  have hα1 : α < 1 := by linarith [Real.goldenRatio_lt_two]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 + α := by linarith
  have htk_len : (xs.take k.val).length = k.val := by simp [List.length_take]
  have hys_len : ys.length = xs.length + ss.length := by
    simp [ys, List.length_append, List.length_take, List.length_drop]; omega
  have hlen_prefix : (xs.take k.val ++ ss).length = k.val + ss.length := by
    simp [List.length_append, htk_len]
  have hys_val : ValidInstance ys := by
    rw [validInstance_iff]; intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · rcases List.mem_append.mp hx1 with hx1a | hx1b
      · exact validInstance_iff.mp hxs x (List.mem_of_mem_take hx1a)
      · exact validInstance_iff.mp hss x hx1b
    · exact validInstance_iff.mp hxs x (List.mem_of_mem_drop hx2)
  have hδ : 1 - smallThreshold α = 1 / ((2 + α) * (1 - α)) := by
    rw [smallThreshold_eq_one_sub hα0.le hα1]; ring
  -- Indexing helpers on ys = xs.take k ++ ss ++ xs.drop k
  have hys_get_lt : ∀ {n : ℕ} (hn : n < k.val),
      ys[n]'(by omega) = xs[n]'(lt_trans hn k.isLt) := by
    intro n hn
    have hlt : n < (xs.take k.val ++ ss ++ xs.drop k.val).length :=
      show n < ys.length by omega
    change (xs.take k.val ++ ss ++ xs.drop k.val)[n]'hlt = xs[n]'(lt_trans hn k.isLt)
    rw [List.getElem_append_left (by omega : n < (xs.take k.val ++ ss).length),
      List.getElem_append_left (by omega : n < (xs.take k.val).length), List.getElem_take]
  have hys_get_mid : ∀ {n : ℕ} (hn1 : k.val ≤ n) (hn2 : n < k.val + ss.length),
      ys[n]'(by omega) = ss[n - k.val]'(by omega) := by
    intro n hn1 hn2
    have hlt : n < (xs.take k.val ++ ss ++ xs.drop k.val).length :=
      show n < ys.length by omega
    change (xs.take k.val ++ ss ++ xs.drop k.val)[n]'hlt = ss[n - k.val]'(by omega)
    rw [List.getElem_append_left (by omega : n < (xs.take k.val ++ ss).length),
      List.getElem_append_right (by omega : (xs.take k.val).length ≤ n)]
    congr 1; omega
  have hys_take_le : ∀ j ≤ k.val, ys.take j = xs.take j := by
    intro j hj
    simp only [ys, List.append_assoc,
      List.take_append_of_le_length (by omega : j ≤ (xs.take k.val).length),
      List.take_take, Nat.min_eq_left hj]
  -- Does some index j < k + ss.length trigger in ys?
  by_cases hearly : ∃ j : Fin ys.length, j.val < k.val + ss.length ∧
      1 / (2 + α) ≤ ys[j] + (1 - α) * (ys.take j.val).sum
  · let Strig : Finset (Fin ys.length) := Finset.univ.filter fun j =>
      1 / (2 + α) ≤ ys[j] + (1 - α) * (ys.take j.val).sum
    have hSne : Strig.Nonempty := by
      obtain ⟨j, _, hj⟩ := hearly; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j0 := Strig.min' hSne
    have hj0_mem : j0 ∈ Strig := Finset.min'_mem Strig hSne
    have hj0_trig : IsTriggerAt α (1 / (2 + α)) ys j0 := by
      rw [isTriggerAt_iff]
      refine ⟨fun r hr => ?_, (Finset.mem_filter.mp hj0_mem).2⟩
      by_contra hge
      push Not at hge
      have hle := Finset.min'_le Strig r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hge⟩)
      exact not_lt_of_ge hle hr
    have hj0_lt : j0.val < k.val + ss.length := by
      obtain ⟨j, hjl, hj⟩ := hearly
      have hle := Finset.min'_le Strig j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      exact lt_of_le_of_lt hle hjl
    have hj0_ge_k : k.val ≤ j0.val := by
      by_contra hlt
      push Not at hlt
      have hget : ys[j0] = xs[j0.val]'(by omega) := by
        simpa [Fin.getElem_fin] using hys_get_lt hlt
      have ht := hys_take_le j0.val hlt.le
      have hnot := (isTriggerAt_iff.mp htrig).1 ⟨j0.val, by omega⟩ hlt
      simp only [Fin.getElem_fin] at hnot
      have hge := (isTriggerAt_iff.mp hj0_trig).2
      rw [hget, ht] at hge
      linarith
    have hj0_small : ys[j0] < smallThreshold α := by
      have hget : ys[j0] = ss[j0.val - k.val]'(by omega) := by
        simpa [Fin.getElem_fin] using hys_get_mid hj0_ge_k hj0_lt
      rw [hget]
      exact isSmallItem_iff.mp (hsmall _ (List.getElem_mem _))
    have hRj0 : (ys.take j0.val).sum < 1 / ((2 + α) * (1 - α)) := by
      have h := triggerAlg_reservedSum_lt hα0.le hα1 (div_pos one_pos h2α) hys_val
      rw [triggerAlg_isTriggerAt_reservedSum hj0_trig, div_div] at h
      exact h
    have hsum_j0 : (ys.take (j0.val + 1)).sum = (ys.take j0.val).sum + ys[j0] := by
      rw [List.take_succ_eq_append_getElem j0.isLt, List.sum_append, List.sum_singleton]; rfl
    have hfit : (ys.take (j0.val + 1)).sum ≤ 1 := by linarith
    have hopt_ge : (ys.take (j0.val + 1)).sum ≤ optGain (ys.take (j0.val + 1)) := by
      have h1 := le_optGain (xs := ys.take (j0.val + 1)) (S := Finset.univ)
        (by rw [packingSum_univ]; exact hfit)
      rwa [packingSum_univ] at h1
    have hgain_ge : 1 / (2 + α) ≤ (algMedium α).gain α ys := by
      rw [algMedium_eq, triggerAlg_isTriggerAt_gain hys_val hj0_trig]
      have hge := (isTriggerAt_iff.mp hj0_trig).2
      linarith
    left
    have hopt1 : optGain ys ≤ 1 := optGain_le_one ys
    have h1 : (2 + α) * (1 / (2 + α)) = 1 := by field_simp
    nlinarith
  · push Not at hearly
    let idxK' : Fin ys.length := ⟨k.val + ss.length, by omega⟩
    have hgetK' : ys[idxK'] = xs[k] := by
      have hlt : k.val + ss.length < (xs.take k.val ++ ss ++ xs.drop k.val).length :=
        show k.val + ss.length < ys.length by omega
      change (xs.take k.val ++ ss ++ xs.drop k.val)[k.val + ss.length]'hlt = xs[k]
      rw [List.getElem_append_right (by omega : (xs.take k.val ++ ss).length ≤ k.val + ss.length),
        List.getElem_drop]
      simp [hlen_prefix, Fin.getElem_fin]
    have htakeK' : ys.take idxK'.val = xs.take k.val ++ ss := by
      simp only [ys, idxK', ← hlen_prefix, List.take_left]
    have hss_nn : 0 ≤ ss.sum := by rw [← packingSum_univ]; exact packingSum_nonneg hss _
    have htrig_y : IsTriggerAt α (1 / (2 + α)) ys idxK' := by
      rw [isTriggerAt_iff]
      refine ⟨fun j hj => hearly j hj, ?_⟩
      rw [hgetK', htakeK', List.sum_append]
      have h1 := (isTriggerAt_iff.mp htrig).2
      nlinarith
    set tkx := xs.take (k.val + 1)
    set tky := ys.take (idxK'.val + 1)
    have htky_len : tky.length = k.val + ss.length + 1 := by
      simp [tky, idxK', List.length_take]; omega
    have htkx_len : tkx.length = k.val + 1 := by simp [tkx, List.length_take]
    obtain ⟨Sx, _, hSxeq⟩ := exists_optPacking tkx
    let emb : Fin tkx.length ↪ Fin tky.length :=
      ⟨fun i => if i.val < k.val then ⟨i.val, by omega⟩ else ⟨k.val + ss.length, by omega⟩, by
        intro a b hab
        apply Fin.ext
        have ha : a.val < k.val + 1 := by omega
        have hb : b.val < k.val + 1 := by omega
        have hval := congrArg Fin.val hab
        dsimp only at hval
        by_cases ha1 : a.val < k.val <;> by_cases hb1 : b.val < k.val <;>
          simp [ha1, hb1] at hval <;> omega⟩
    have hemb_val : ∀ i : Fin tkx.length,
        (emb i).val = if i.val < k.val then i.val else k.val + ss.length := by
      intro i
      change (if i.val < k.val then (⟨i.val, by omega⟩ : Fin tky.length)
        else ⟨k.val + ss.length, by omega⟩).val = _
      split_ifs <;> rfl
    have hemb_get : ∀ i : Fin tkx.length, tky[emb i] = tkx[i] := by
      intro i
      have hi : i.val < k.val + 1 := by omega
      by_cases hik : i.val < k.val
      · have hv : (emb i).val = i.val := by simp [hemb_val, hik]
        have h1 : tky[emb i] = ys[i.val]'(by omega) := by
          simp only [tky, Fin.getElem_fin, List.getElem_take, hv]
        have h2 := hys_get_lt hik
        have h3 : tkx[i] = xs[i.val]'(by omega) := by
          simp only [tkx, Fin.getElem_fin, List.getElem_take]
        rw [h1, h2, h3]
      · have hieq : i.val = k.val := by omega
        have hv : (emb i).val = k.val + ss.length := by simp [hemb_val, hik]
        have h1 : tky[emb i] = ys[idxK'] := by
          simp only [tky, idxK', Fin.getElem_fin, List.getElem_take, hv]
        have h3 : tkx[i] = xs[k] := by
          simp only [tkx, Fin.getElem_fin, List.getElem_take, hieq]
        rw [h1, hgetK', h3]
    let B : Finset (Fin tky.length) := Sx.map emb
    let Ssm : Finset (Fin tky.length) :=
      Finset.univ.filter fun j => k.val ≤ j.val ∧ j.val < k.val + ss.length
    have hdisj : Disjoint B Ssm := by
      rw [Finset.disjoint_left]
      intro j hjB hjS
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hjB
      have h1 := (Finset.mem_filter.mp hjS).2
      rw [hemb_val] at h1
      split_ifs at h1 <;> omega
    have hB_sum : packingSum tky B = optGain tkx := by
      rw [packingSum_eq_sum, Finset.sum_map, ← hSxeq, packingSum_eq_sum]
      exact Finset.sum_congr rfl fun i _ => hemb_get i
    have hSsm_small : ∀ j ∈ Ssm, tky[j] < smallThreshold α := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have h1 : tky[j] = ys[j.val]'(by omega) := by
        simp only [tky, Fin.getElem_fin, List.getElem_take]
      rw [h1, hys_get_mid hj'.1 hj'.2]
      exact isSmallItem_iff.mp (hsmall _ (List.getElem_mem _))
    have hSsm_sum : packingSum tky Ssm = ss.sum := by
      let fss : Fin ss.length ↪ Fin tky.length :=
        ⟨fun r => ⟨k.val + r.val, by omega⟩, fun a b h => by
          apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega⟩
      have hfss_val : ∀ r : Fin ss.length, (fss r).val = k.val + r.val := fun _ => rfl
      have hmap : Finset.univ.map fss = Ssm := by
        ext j
        simp only [Ssm, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨r, rfl⟩
          rw [hfss_val]
          exact ⟨Nat.le_add_right _ _, by omega⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨j.val - k.val, by omega⟩, Fin.ext (by rw [hfss_val]; dsimp; omega)⟩
      rw [← hmap, packingSum_eq_sum, Finset.sum_map, ← packingSum_univ, packingSum_eq_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : tky[fss r] = ys[k.val + r.val]'(by omega) := by
        simp only [tky, Fin.getElem_fin, List.getElem_take, hfss_val]
      rw [h1, hys_get_mid (Nat.le_add_right _ _) (by omega)]
      simp [Fin.getElem_fin]
    obtain ⟨P, _, _, hPle, hPcase⟩ :=
      exists_greedy_extend_small hdisj (hB_sum.le.trans (optGain_le_one tkx)) hSsm_small
    rcases hPcase with rfl | hPgt
    · right
      refine ⟨?_, optGain_insert_le hxs hss k.isLt.le⟩
      have hPsum : packingSum tky (B ∪ Ssm) = optGain tkx + ss.sum := by
        rw [packingSum_union tky hdisj, hB_sum, hSsm_sum]
      have hopt_y : optGain tkx + ss.sum ≤ optGain tky := by
        rw [← hPsum]; exact le_optGain hPle
      rw [algMedium_eq, triggerAlg_isTriggerAt_gain hxs htrig,
        triggerAlg_isTriggerAt_gain hys_val htrig_y, htakeK', List.sum_append]
      linarith
    · left
      rw [hδ] at hPgt
      have hRy : (algMedium α).reservedSum ys < 1 / ((2 + α) * (1 - α)) :=
        lem_res_size hα0.le hα1 hys_val
      have hRy_eq : (algMedium α).reservedSum ys = (ys.take idxK'.val).sum := by
        rw [algMedium_eq]; exact triggerAlg_isTriggerAt_reservedSum htrig_y
      have hgain_ge : 1 / (2 + α) ≤ (algMedium α).gain α ys := by
        rw [algMedium_eq, triggerAlg_isTriggerAt_gain hys_val htrig_y]
        exact trigger_gain_of_pack_ge hα0.le hα1 (hRy_eq ▸ hRy) (le_trans hPgt.le (le_optGain hPle))
      have hopt1 : optGain ys ≤ 1 := optGain_le_one ys
      have h1 : (2 + α) * (1 / (2 + α)) = 1 := by field_simp
      nlinarith

/-- Lemma 8 (`lem:smallelements`, `main.tex:1004-1009`): Inserting small items before the trigger
of an instance where Algorithm 2 fails to achieve ratio `2 + α` either achieves ratio `≤ 2 + α` or
improves (does not worsen) the competitive ratio `optGain / gain` (expressed division-free as
`optGain ys * gain xs ≤ optGain xs * gain ys`). -/
theorem lem_smallelements {α : ℝ} (hα0 : 0 < α) (hφ : α < Real.goldenRatio - 1)
    {xs ss : List ℝ} (hxs : ValidInstance xs) (hss : ValidInstance ss)
    (hsmall : ∀ s ∈ ss, IsSmallItem α s)
    {k : Fin xs.length} (htrig : IsTriggerAt α (1 / (2 + α)) xs k)
    (hbad : (2 + α) * (algMedium α).gain α xs < optGain xs) :
    let ys := xs.take k.val ++ ss ++ xs.drop k.val
    optGain ys ≤ (2 + α) * (algMedium α).gain α ys ∨
    optGain ys * (algMedium α).gain α xs ≤ optGain xs * (algMedium α).gain α ys := by
  intro ys
  rcases lem_smallelements_insert_before_trigger hα0 hφ hxs hss hsmall htrig with hgood | ⟨hg, ho⟩
  · exact Or.inl hgood
  · right
    have hss_nn : 0 ≤ ss.sum := by rw [← packingSum_univ]; exact packingSum_nonneg hss _
    have hopt_nn : 0 ≤ optGain xs := optGain_nonneg xs
    have hquad : 0 < 1 - α - α ^ 2 := goldenRatio_quad_pos hα0.le hφ
    have hmed : (algMedium α).gain α xs ≤ (1 - α) * optGain xs := by nlinarith
    have hgain_nn : 0 ≤ (algMedium α).gain α xs := by
      have hα1 : α < 1 := by linarith [Real.goldenRatio_lt_two]
      have h2α : 0 < 2 + α := by linarith
      have hR_lt : (xs.take k.val).sum < 1 / ((2 + α) * (1 - α)) := by
        have h := triggerAlg_reservedSum_lt hα0.le hα1 (div_pos one_pos h2α) hxs
        rw [triggerAlg_isTriggerAt_reservedSum htrig, div_div] at h
        exact h
      have hR_lt1 : (xs.take k.val).sum < 1 := by
        have hden : 1 < (2 + α) * (1 - α) := by nlinarith only [hquad]
        have h1 : 1 / ((2 + α) * (1 - α)) < 1 := (div_lt_one (by linarith)).mpr hden
        linarith
      have hR_nn : 0 ≤ (xs.take k.val).sum := by
        rw [← packingSum_univ]; exact packingSum_nonneg (hxs.take k.val) _
      set tk := xs.take (k.val + 1)
      have htk_len : tk.length = k.val + 1 := by simp [tk, List.length_take]
      let idxK : Fin tk.length := ⟨k.val, by omega⟩
      have htk_sum : tk.sum = (xs.take k.val).sum + xs[k] := by
        rw [show tk = xs.take k.val ++ [xs[k]] from List.take_succ_eq_append_getElem k.isLt,
          List.sum_append, List.sum_singleton]
      have herK : packingSum tk (Finset.univ.erase idxK) = (xs.take k.val).sum := by
        have h1 := add_packingSum_erase tk (Finset.mem_univ idxK)
        have hget : tk[idxK] = xs[k] := by simp [tk, idxK, Fin.getElem_fin, List.getElem_take]
        rw [packingSum_univ, htk_sum, hget] at h1
        linarith
      have hopt_ge_R : (xs.take k.val).sum ≤ optGain tk := by
        rw [← herK]; exact le_optGain (by linarith)
      rw [algMedium_eq, triggerAlg_isTriggerAt_gain hxs htrig]
      nlinarith
    nlinarith

end Papers.arxiv_2009_14043
