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
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for Online Simple Knapsack with Reservation Costs

This module formalizes Section 3 (Theorem 12 `lb:smallalpha` and Theorem 13
`lb:smallalphabetter`) of Boeckenhauer, Burjons, Frei, Hromkovic, Lotze, and Rossmanith,
*Online Simple Knapsack with Reservation Costs* (`arXiv:2009.14043`). Section 4
(`thm:nonrejectinglb`) and the unified Table 1 tightness summary are formalized in
`Nonrejecting.lean`.

## Main results

* `thm_lb_smallalpha`: for all `α > 0`, no deterministic online algorithm achieves competitive
  ratio strictly less than `2` (`lb:smallalpha`, `main.tex:1339-1343`).
* `adversary_four_item_bound`: generic 4-item adversarial lower bound (`fig:adv4items`,
  eq. `equ:min_main`, `main.tex:1417-1424`).
* `thm_lb_smallalphabetter_a`, `thm_lb_smallalphabetter_b`, `thm_lb_smallalphabetter_c`,
  `thm_lb_smallalphabetter`: improved tight lower bounds across `[0.225, √2 - 1]`,
  `[√2 - 1, φ - 1]`, and `[φ - 1, 1)` (`lb:smallalphabetter`, `main.tex:1461-1468`).
* `thm_lb_alpha_one`: at `α = 1`, no deterministic online algorithm achieves any finite
  competitive ratio.
-/

public section

namespace Papers.arxiv_2009_14043

/-! ### Common Packing Helpers for Adversarial Proofs -/

/-- Any algorithm's reserved sum on a valid instance is nonnegative. -/
theorem OnlineAlgorithm.reservedSum_nonneg (A : OnlineAlgorithm) {xs : List ℝ}
    (hxs : ValidInstance xs) : 0 ≤ A.reservedSum xs := by
  rw [OnlineAlgorithm.reservedSum_eq]
  exact packingSum_nonneg hxs _

/-- If every pair of distinct indices in a set `P` sums to strictly more than `1`, then any
feasible packing `P` has cardinality at most `1`. -/
private theorem card_le_one_of_pairwise_gt_one {xs : List ℝ} (hxs : ValidInstance xs)
    {P : Finset (Fin xs.length)} (hPle : packingSum xs P ≤ 1)
    (hpair : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → 1 < xs[i] + xs[j]) :
    P.card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
  have hsub : ({i, j} : Finset (Fin xs.length)) ⊆ P := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr2
    · exact hi
    · rw [Finset.mem_singleton.mp hr2]; exact hj
  have hsum2 : packingSum xs ({i, j} : Finset (Fin xs.length)) = xs[i] + xs[j] := by
    rw [packingSum_insert xs (by simp [hij]), packingSum_singleton]
  have hle := packingSum_le_of_subset hxs hsub
  have hgt1 := hpair i hi j hj hij
  linarith

/-- If every index in `xs` other than `k` cannot fit together with `xs[k]`, and `k` is packed by
`A`, then `A.finalPackedSum xs = xs[k]`. -/
theorem finalPackedSum_eq_of_packed_incompatible (A : OnlineAlgorithm) {xs : List ℝ}
    (hxs : ValidInstance xs) {k : Fin xs.length} (hpack : A.action xs k = .pack)
    (hincompat : ∀ i : Fin xs.length, i ≠ k → 1 < xs[k] + xs[i]) :
    A.finalPackedSum xs = xs[k] := by
  rw [A.finalPackedSum_eq_union hxs]
  set P := A.packedIndices xs ∪ A.finalPick xs
  have hkP : k ∈ P := Finset.mem_union_left _ (OnlineAlgorithm.mem_packedIndices.mpr hpack)
  have hPle : packingSum xs P ≤ 1 := by
    rw [← A.finalPackedSum_eq_union hxs]; exact A.finalPackedSum_le_one hxs
  have hPeq : P = {k} := by
    ext i
    simp only [Finset.mem_singleton]
    refine ⟨fun hiP => ?_, fun hi => hi ▸ hkP⟩
    by_contra hik
    have hsub : ({k, i} : Finset (Fin xs.length)) ⊆ P := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr2
      · exact hkP
      · rw [Finset.mem_singleton.mp hr2]; exact hiP
    have hsum2 : packingSum xs ({k, i} : Finset (Fin xs.length)) = xs[k] + xs[i] := by
      rw [packingSum_insert xs (by simp [Ne.symm hik]), packingSum_singleton]
    have hle := packingSum_le_of_subset hxs hsub
    have hgt := hincompat i hik
    linarith
  rw [hPeq, packingSum_singleton]

/-- Bound `packingSum xs P ≤ M` when `P.card ≤ 1` and every item in `P` is `≤ M` (with `0 ≤ M`). -/
private theorem packingSum_le_of_card_le_one {xs : List ℝ} {P : Finset (Fin xs.length)}
    {M : ℝ} (hM : 0 ≤ M) (hcard : P.card ≤ 1) (hle : ∀ i ∈ P, xs[i] ≤ M) :
    packingSum xs P ≤ M := by
  by_cases hPemp : P = ∅
  · rw [hPemp, packingSum_empty]; exact hM
  · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hPemp
    have hPeq : P = {b} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hb, fun x hx => Finset.card_le_one.mp hcard x hx b hb⟩
    rw [hPeq, packingSum_singleton]
    exact hle b hb

/-- Singleton helper: any element of `Fin [a].length` equals `⟨0, _⟩`. -/
private theorem fin_len1_eq {a : ℝ} (i : Fin [a].length) : i = ⟨0, by simp⟩ := by
  apply Fin.ext
  have hi := i.isLt
  simp only [List.length_cons, List.length_nil] at hi
  change i.val = 0
  omega

/-- Pair helper: any element of `Fin [a, b].length` equals `0` or `1`. -/
private theorem fin_len2_cases {a b : ℝ} (i : Fin [a, b].length) :
    i = ⟨0, by simp⟩ ∨ i = ⟨1, by simp⟩ := by
  have hi := i.isLt
  simp only [List.length_cons, List.length_nil] at hi
  rcases (by omega : i.val = 0 ∨ i.val = 1) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

/-- Triple helper: any element of `Fin [a, b, c].length` equals `0`, `1`, or `2`. -/
private theorem fin_len3_cases {a b c : ℝ} (i : Fin [a, b, c].length) :
    i = ⟨0, by simp⟩ ∨ i = ⟨1, by simp⟩ ∨ i = ⟨2, by simp⟩ := by
  have hi := i.isLt
  simp only [List.length_cons, List.length_nil] at hi
  rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

/-- Quadruple helper: any element of `Fin [a, b, c, d].length` equals `0`, `1`, `2`, or `3`. -/
private theorem fin_len4_cases {a b c d : ℝ} (i : Fin [a, b, c, d].length) :
    i = ⟨0, by simp⟩ ∨ i = ⟨1, by simp⟩ ∨ i = ⟨2, by simp⟩ ∨ i = ⟨3, by simp⟩ := by
  have hi := i.isLt
  simp only [List.length_cons, List.length_nil] at hi
  rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3) with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

/-! ### Theorem 12 (`lb:smallalpha`: Universal Lower Bound `2` for `α > 0`) -/

/-- Helper for Theorem 12 (reject branch at index `k ≥ 1`): if `A` rejects item `k ≥ 1` of
`1/2 + δ^(i+1)`, presenting `1/2 - δ^(k+1)` next forces `ρ * (1/2 + δ) ≥ 1`. -/
private theorem lb_smallalpha_reject_ge_one {α ρ δ : ℝ} (hα : 0 < α) (hρ_pos : 0 < ρ)
    (hδ_pos : 0 < δ) (hδ_lt_half : δ < 1 / 2) (hhalf_δ : ρ * (1 / 2 + δ) < 1)
    {A : OnlineAlgorithm} (hcomp : IsCompetitive α A ρ) {k : ℕ}
    (hrej : A.action (List.ofFn fun i : Fin (k + 1) => (1 : ℝ) / 2 + δ ^ (i.val + 1))
      ⟨k, by simp⟩ = .reject) : False := by
  have hδ_lt_one : δ < 1 := by linarith
  let seq : List ℝ := List.ofFn fun i : Fin (k + 1) => (1 : ℝ) / 2 + δ ^ (i.val + 1)
  have hseq_len : seq.length = k + 1 := List.length_ofFn
  have hseq_get : ∀ i : Fin seq.length, seq[i] = 1 / 2 + δ ^ (i.val + 1) := fun i => by
    simp only [seq, Fin.getElem_fin, List.getElem_ofFn]
  have hpow_le : ∀ r : ℕ, δ ^ (r + 1) ≤ δ := fun r => by
    have h1 : δ ^ (r + 1) = δ * δ ^ r := pow_succ' δ r
    have h2 : δ ^ r ≤ 1 := pow_le_one₀ hδ_pos.le hδ_lt_one.le
    nlinarith only [h1, h2, hδ_pos]
  have hpow_k_pos : 0 < δ ^ (k + 1) := pow_pos hδ_pos _
  have hpow_k_le : δ ^ (k + 1) ≤ δ := hpow_le k
  set xs := seq ++ [1 / 2 - δ ^ (k + 1)]
  have hxs_len : xs.length = k + 2 := by simp [xs, hseq_len]
  have hxs_val : ValidInstance xs := by
    rw [validInstance_iff]; intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · rw [List.mem_iff_getElem] at hx1
      obtain ⟨i, hi, rfl⟩ := hx1
      have hg := hseq_get ⟨i, hi⟩
      simp only [Fin.getElem_fin] at hg
      rw [hg]
      have hp1 : 0 < δ ^ (i + 1) := pow_pos hδ_pos _
      have hp2 := hpow_le i
      exact ⟨by linarith, by linarith⟩
    · rw [List.mem_singleton.mp hx2]; constructor <;> linarith
  have hxs_take : xs.take (k + 1) = seq.take (k + 1) := by
    rw [show xs = seq ++ [1 / 2 - δ ^ (k + 1)] from rfl, List.take_left' hseq_len,
      List.take_of_length_le hseq_len.le]
  have hxs_get_le : ∀ i : Fin xs.length, i.val ≤ k → xs[i] = 1 / 2 + δ ^ (i.val + 1) := by
    intro i hi
    have hlt : i.val < (seq ++ [1 / 2 - δ ^ (k + 1)]).length := i.isLt
    have h1 : xs[i] = seq[i.val]'(by omega) := by
      change (seq ++ [1 / 2 - δ ^ (k + 1)])[i.val]'hlt = _
      rw [List.getElem_append_left (by omega)]
    rw [h1]
    simpa [Fin.getElem_fin] using hseq_get ⟨i.val, by omega⟩
  let idxK : Fin xs.length := ⟨k, by omega⟩
  let idxLast : Fin xs.length := ⟨k + 1, by omega⟩
  have hxs_last : xs[idxLast] = 1 / 2 - δ ^ (k + 1) := by
    have hlt : k + 1 < (seq ++ [1 / 2 - δ ^ (k + 1)]).length := idxLast.isLt
    change (seq ++ [1 / 2 - δ ^ (k + 1)])[k + 1]'hlt = _
    rw [List.getElem_append_right (by omega)]
    simp [hseq_len]
  have hrej_k : A.action xs idxK = .reject := by
    have h1 := A.action_eq_of_take_eq hxs_take (i := k) (Nat.lt_succ_self k)
      (by omega) (by rw [hseq_len]; exact Nat.lt_succ_self k)
    exact h1.trans hrej
  have hopt_ge1 : 1 ≤ optGain xs := by
    have hne : idxK ≠ idxLast := by
      intro h; have := congrArg Fin.val h; simp [idxK, idxLast] at this
    have hsum : packingSum xs ({idxK, idxLast} : Finset (Fin xs.length)) = 1 := by
      rw [packingSum_insert xs (by simp [hne]), packingSum_singleton,
        hxs_get_le idxK le_rfl, hxs_last]
      ring
    have h1 := le_optGain (xs := xs) (S := {idxK, idxLast}) hsum.le
    linarith
  set P := A.packedIndices xs ∪ A.finalPick xs
  have hK_not_P : idxK ∉ P := by
    rw [Finset.mem_union, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := OnlineAlgorithm.mem_packedIndices.mp h
      rw [hrej_k] at this; exact Action.noConfusion this
    · have := OnlineAlgorithm.mem_reservedIndices.mp
        (A.finalPick_subset_reservedIndices hxs_val h)
      rw [hrej_k] at this; exact Action.noConfusion this
  have hPle : packingSum xs P ≤ 1 := by
    rw [← A.finalPackedSum_eq_union hxs_val]; exact A.finalPackedSum_le_one hxs_val
  have hP_card : P.card ≤ 1 := by
    refine card_le_one_of_pairwise_gt_one hxs_val hPle fun i hi j hj hij => ?_
    have hi_neK : i.val ≠ k := fun heq => hK_not_P (by
      have h : i = idxK := Fin.ext heq; exact h ▸ hi)
    have hj_neK : j.val ≠ k := fun heq => hK_not_P (by
      have h : j = idxK := Fin.ext heq; exact h ▸ hj)
    have hpow_strict : ∀ r : ℕ, r < k → δ ^ (k + 1) < δ ^ (r + 1) := fun r hr =>
      pow_lt_pow_right_of_lt_one₀ hδ_pos hδ_lt_one (by omega)
    by_cases hik : i.val < k <;> by_cases hjk : j.val < k
    · rw [hxs_get_le i hik.le, hxs_get_le j hjk.le]
      have h1 : 0 < δ ^ (i.val + 1) := pow_pos hδ_pos _
      have h2 : 0 < δ ^ (j.val + 1) := pow_pos hδ_pos _
      linarith
    · have hjeq : j = idxLast := Fin.ext (by have := j.isLt; dsimp [idxLast]; omega)
      rw [hxs_get_le i hik.le, hjeq, hxs_last]
      have := hpow_strict i.val hik
      linarith
    · have hieq : i = idxLast := Fin.ext (by have := i.isLt; dsimp [idxLast]; omega)
      rw [hieq, hxs_last, hxs_get_le j hjk.le]
      have := hpow_strict j.val hjk
      linarith
    · exfalso; exact hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))
  have hfp_le : A.finalPackedSum xs ≤ 1 / 2 + δ := by
    rw [A.finalPackedSum_eq_union hxs_val]
    refine packingSum_le_of_card_le_one (by linarith) hP_card fun i _ => ?_
    by_cases hik : i.val ≤ k
    · rw [hxs_get_le i hik]; linarith [hpow_le i.val]
    · have hieq : i = idxLast := Fin.ext (by have := i.isLt; dsimp [idxLast]; omega)
      rw [hieq, hxs_last]; linarith
  have hgain_le : A.gain α xs ≤ 1 / 2 + δ := by
    rw [OnlineAlgorithm.gain_eq]
    have hres_nn := A.reservedSum_nonneg hxs_val
    nlinarith only [hfp_le, hres_nn, hα]
  have hcomp_xs := (isCompetitive_iff.mp hcomp).2 xs hxs_val
  nlinarith only [hcomp_xs, hopt_ge1, hgain_le, hhalf_δ, hρ_pos]

/-- Theorem 12 (`lb:smallalpha`, `main.tex:1339-1343`): For every `α > 0`, no deterministic online
algorithm for `ReserveKP` achieves a competitive ratio strictly less than `2`. -/
theorem thm_lb_smallalpha {α : ℝ} (hα : 0 < α) (A : OnlineAlgorithm) {ρ : ℝ}
    (hcomp : IsCompetitive α A ρ) : 2 ≤ ρ := by
  by_contra hlt
  push Not at hlt
  have hρ_pos : 0 < ρ := (isCompetitive_iff.mp hcomp).1
  have hρ_ge1 : 1 ≤ ρ := hcomp.one_le hα.le
  have hinv_gt : (1 : ℝ) / 2 < 1 / ρ := by
    rw [div_lt_div_iff₀ (by norm_num) hρ_pos]; linarith
  set δ := min ((1 : ℝ) / 4) ((1 / ρ - 1 / 2) / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_q : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_lt_half : δ < 1 / 2 := by linarith
  have hδ_lt_one : δ < 1 := by linarith
  have hhalf_δ : ρ * (1 / 2 + δ) < 1 := by
    have hle : δ ≤ (1 / ρ - 1 / 2) / 2 := min_le_right _ _
    have h1 : 1 / 2 + δ < 1 / ρ := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 hρ_pos
    have h3 : ρ * (1 / ρ) = 1 := by field_simp
    linarith
  -- Choose N with α * N / 2 > 1 and N ≥ 1
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 / α)
  let N := N0 + 1
  have hN_pos : 0 < N := Nat.succ_pos N0
  have hN_gt : 2 / α < (N : ℝ) := by
    have : (N0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self N0
    linarith
  let seq : ℕ → List ℝ := fun n => List.ofFn fun i : Fin n => (1 : ℝ) / 2 + δ ^ (i.val + 1)
  have hseq_len : ∀ n, (seq n).length = n := fun n => List.length_ofFn
  have hseq_get : ∀ (n : ℕ) (i : Fin (seq n).length),
      (seq n)[i] = 1 / 2 + δ ^ (i.val + 1) := by
    intro n i; simp [seq, Fin.getElem_fin]
  have hseq_val : ∀ n, ValidInstance (seq n) := by
    intro n
    rw [validInstance_iff]
    intro x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hget := hseq_get n ⟨i, hi⟩
    simp only [Fin.getElem_fin] at hget
    rw [hget]
    have hpow_pos : 0 < δ ^ (i + 1) := pow_pos hδ_pos _
    have hpow_le : δ ^ (i + 1) ≤ δ := by
      have h1 : δ ^ (i + 1) = δ * δ ^ i := by rw [pow_succ']
      have h2 : δ ^ i ≤ 1 := pow_le_one₀ hδ_pos.le hδ_lt_one.le
      nlinarith
    exact ⟨by linarith, by linarith⟩
  have hseq_take : ∀ m n, m ≤ n → (seq n).take m = seq m := by
    intro m n hmn
    apply List.ext_getElem
    · simp [hseq_len, List.length_take, hmn]
    · intro i hi1 hi2
      have h1 : ((seq n).take m)[i]'hi1 = (seq n)[i]'(by simp [hseq_len] at hi2 ⊢; omega) :=
        List.getElem_take
      have h2 := hseq_get n ⟨i, by simp [hseq_len] at hi2 ⊢; omega⟩
      have h3 := hseq_get m ⟨i, hi2⟩
      simp only [Fin.getElem_fin] at h2 h3
      rw [h1, h2, h3]
  -- Case split: does A reserve every item of seq N?
  by_cases hall_res : ∀ i : Fin (seq N).length, A.action (seq N) i = .reserve
  · -- Branch 1: A reserves all N items of seq N -> gain ≤ 1 - α * (N / 2) < 0 < optGain
    have hres_all : A.reservedIndices (seq N) = Finset.univ := by
      ext i; simp [OnlineAlgorithm.mem_reservedIndices, hall_res i]
    have hres_ge : (N : ℝ) * (1 / 2) ≤ A.reservedSum (seq N) := by
      rw [OnlineAlgorithm.reservedSum_eq, hres_all, packingSum_eq_sum]
      have hcard : (Finset.univ : Finset (Fin (seq N).length)).card = N := by
        simp [hseq_len]
      have hconst : (N : ℝ) * (1 / 2) = ∑ _i : Fin (seq N).length, ((1 : ℝ) / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
      rw [hconst]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hseq_get N i]
      have : 0 < δ ^ (i.val + 1) := pow_pos hδ_pos _
      linarith
    have hgain_neg : A.gain α (seq N) < 0 := by
      rw [OnlineAlgorithm.gain_eq]
      have hfp := A.finalPackedSum_le_one (hseq_val N)
      have hαN : 1 < α * ((N : ℝ) * (1 / 2)) := by
        have := mul_lt_mul_of_pos_left hN_gt hα
        have h1 : α * (2 / α) = 2 := by field_simp
        linarith
      nlinarith
    have hopt_pos : 0 < optGain (seq N) := by
      have h0 : 0 < (seq N).length := by rw [hseq_len]; exact hN_pos
      have hle := getElem_le_optGain (hseq_val N) ⟨0, h0⟩
      rw [hseq_get N ⟨0, h0⟩] at hle
      have : 0 < δ ^ (0 + 1) := pow_pos hδ_pos _
      linarith
    have hcomp_N := (isCompetitive_iff.mp hcomp).2 (seq N) (hseq_val N)
    nlinarith
  · -- Branch 2: let k be the earliest index where A does not reserve in seq N
    push Not at hall_res
    classical
    let Snon : Finset (Fin (seq N).length) :=
      Finset.univ.filter fun i => A.action (seq N) i ≠ .reserve
    have hSne : Snon.Nonempty := by
      obtain ⟨i, hi⟩ := hall_res
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let k := Snon.min' hSne
    have hk_ne : A.action (seq N) k ≠ .reserve :=
      (Finset.mem_filter.mp (Finset.min'_mem Snon hSne)).2
    have hN_len : (seq N).length = N := hseq_len N
    have hk_lt_N : k.val < N := by have := k.isLt; omega
    -- Split on A.action (seq N) k = .pack vs .reject
    cases hactk : A.action (seq N) k with
    | reserve => exact absurd hactk hk_ne
    | pack =>
      -- Subbranch 2a: adversary offers xs = seq (k + 1) ++ [1]
      set xs := seq (k.val + 1) ++ [1]
      have hxs_len : xs.length = k.val + 2 := by simp [xs, hseq_len]
      have hxs_val : ValidInstance xs := by
        rw [validInstance_iff]; intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact validInstance_iff.mp (hseq_val _) x hx1
        · rw [List.mem_singleton.mp hx2]; norm_num
      have hxs_take : xs.take (k.val + 1) = (seq N).take (k.val + 1) := by
        rw [show xs = seq (k.val + 1) ++ [1] from rfl, List.take_left' (hseq_len _),
          hseq_take (k.val + 1) N (by omega)]
      have hxs_get_le : ∀ i : Fin xs.length, i.val ≤ k.val →
          xs[i] = 1 / 2 + δ ^ (i.val + 1) := by
        intro i hi
        have hlen1 : (seq (k.val + 1)).length = k.val + 1 := hseq_len _
        have h1 : xs[i] = (seq (k.val + 1))[i.val]'(by omega) := by
          have hlt : i.val < (seq (k.val + 1) ++ [1]).length := i.isLt
          change (seq (k.val + 1) ++ [1])[i.val]'hlt = _
          rw [List.getElem_append_left (by omega)]
        rw [h1]
        simpa [Fin.getElem_fin] using hseq_get (k.val + 1) ⟨i.val, by omega⟩
      let idxK : Fin xs.length := ⟨k.val, by omega⟩
      let idxLast : Fin xs.length := ⟨k.val + 1, by omega⟩
      have hxs_last : xs[idxLast] = 1 := by
        have hlen1 : (seq (k.val + 1)).length = k.val + 1 := hseq_len _
        have hlt : k.val + 1 < (seq (k.val + 1) ++ [1]).length := idxLast.isLt
        change (seq (k.val + 1) ++ [1])[k.val + 1]'hlt = 1
        rw [List.getElem_append_right (by omega)]
        simp [hlen1]
      have hpack_k : A.action xs idxK = .pack := by
        have h1 := A.action_eq_of_take_eq hxs_take (i := k.val) (Nat.lt_succ_self k.val)
          (by omega) k.isLt
        exact h1.trans hactk
      have hfp_eq : A.finalPackedSum xs = 1 / 2 + δ ^ (k.val + 1) := by
        have h1 := finalPackedSum_eq_of_packed_incompatible A hxs_val hpack_k fun i hik => by
          rw [hxs_get_le idxK le_rfl]
          have hpow_k : 0 < δ ^ (k.val + 1) := pow_pos hδ_pos _
          by_cases hil : i.val ≤ k.val
          · rw [hxs_get_le i hil]
            have hpow_i : 0 < δ ^ (i.val + 1) := pow_pos hδ_pos _
            linarith
          · have hieq : i = idxLast := Fin.ext (by have := i.isLt; dsimp [idxLast]; omega)
            rw [hieq, hxs_last]; linarith
        rwa [hxs_get_le idxK le_rfl] at h1
      have hpow_le : δ ^ (k.val + 1) ≤ δ := by
        have h1 : δ ^ (k.val + 1) = δ * δ ^ k.val := pow_succ' δ k.val
        have h2 : δ ^ k.val ≤ 1 := pow_le_one₀ hδ_pos.le hδ_lt_one.le
        nlinarith only [h1, h2, hδ_pos]
      have hgain_le : A.gain α xs ≤ 1 / 2 + δ := by
        rw [OnlineAlgorithm.gain_eq, hfp_eq]
        have hres_nn := A.reservedSum_nonneg hxs_val
        nlinarith only [hpow_le, hres_nn, hα]
      have hopt_ge1 : 1 ≤ optGain xs := by
        have h := getElem_le_optGain hxs_val idxLast
        rwa [hxs_last] at h
      have hcomp_xs := (isCompetitive_iff.mp hcomp).2 xs hxs_val
      nlinarith only [hcomp_xs, hopt_ge1, hgain_le, hhalf_δ, hρ_pos]
    | reject =>
      by_cases hk0 : k.val = 0
      · -- Subbranch 2b: k = 0 -> adversary offers [1/2 + δ]
        set xs := seq 1
        have hxs_len : xs.length = 1 := hseq_len 1
        have hxs_take : xs.take 1 = (seq N).take 1 := by
          rw [List.take_of_length_le hxs_len.le, hseq_take 1 N (by omega)]
        have hrej0 : A.action xs ⟨0, by omega⟩ = .reject := by
          have h1 := A.action_eq_of_take_eq hxs_take (i := 0) (by norm_num) (by omega)
            (by omega)
          have hk_eq : (⟨0, by omega⟩ : Fin (seq N).length) = k := Fin.ext hk0.symm
          rw [h1, hk_eq, hactk]
        have hpack_emp : A.packedIndices xs = ∅ := by
          ext i; simp only [OnlineAlgorithm.mem_packedIndices, Finset.notMem_empty, iff_false]
          have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
          rw [hi0, hrej0]; decide
        have hres_emp : A.reservedIndices xs = ∅ := by
          ext i; simp only [OnlineAlgorithm.mem_reservedIndices, Finset.notMem_empty, iff_false]
          have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
          rw [hi0, hrej0]; decide
        have hfp_emp : A.finalPick xs = ∅ :=
          Finset.subset_empty.mp (hres_emp ▸ A.finalPick_subset_reservedIndices (hseq_val 1))
        have hgain0 : A.gain α xs = 0 := by
          rw [OnlineAlgorithm.gain_eq, OnlineAlgorithm.finalPackedSum_eq,
            OnlineAlgorithm.packedSum_eq, OnlineAlgorithm.reservedSum_eq,
            hpack_emp, hres_emp, hfp_emp, packingSum_empty]
          ring
        have hopt_pos : 0 < optGain xs := by
          have h0 : 0 < (seq 1).length := by rw [hseq_len]; norm_num
          have h := getElem_le_optGain (hseq_val 1) ⟨0, h0⟩
          rw [hseq_get 1 ⟨0, h0⟩] at h
          have : 0 < δ ^ 1 := pow_pos hδ_pos 1
          linarith
        have hcomp_xs := (isCompetitive_iff.mp hcomp).2 xs (hseq_val 1)
        rw [hgain0, mul_zero] at hcomp_xs
        linarith
      · -- Subbranch 2c: k ≥ 1 -> adversary offers seq (k + 1) ++ [1/2 - δ^(k + 1)]
        have htake_k : (seq (k.val + 1)).take (k.val + 1) = (seq N).take (k.val + 1) := by
          rw [List.take_of_length_le (hseq_len _).le, hseq_take (k.val + 1) N (by omega)]
        have hrej_seq : A.action (seq (k.val + 1)) ⟨k.val, by simp [hseq_len]⟩ = .reject := by
          have h1 := A.action_eq_of_take_eq htake_k (i := k.val) (Nat.lt_succ_self k.val)
            (by have hlen := hseq_len (k.val + 1); omega) k.isLt
          exact h1.trans hactk
        exact lb_smallalpha_reject_ge_one hα hρ_pos hδ_pos hδ_lt_half hhalf_δ hcomp hrej_seq

/-! ### Generic 1-Item, 2-Item, and 4-Item Adversaries (`fig:adv4items`, `equ:min_main`) -/

/-- No competitive algorithm can reject the first positive item `s ∈ (0, 1]`. -/
private theorem reject_first_false {α s ρ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {A : OnlineAlgorithm} (hcomp : IsCompetitive α A ρ) (h0 : A.decide [] s = .reject) : False := by
  have hval : ValidInstance [s] := by rw [validInstance_iff]; simp [hs0.le, hs1]
  have hact0 : A.action [s] ⟨0, by simp⟩ = .reject := by
    rw [OnlineAlgorithm.action_eq]; simpa using h0
  have hpack : A.packedIndices [s] = ∅ := by
    ext i; simp only [OnlineAlgorithm.mem_packedIndices, Finset.notMem_empty, iff_false]
    rw [fin_len1_eq i, hact0]; decide
  have hres : A.reservedIndices [s] = ∅ := by
    ext i; simp only [OnlineAlgorithm.mem_reservedIndices, Finset.notMem_empty, iff_false]
    rw [fin_len1_eq i, hact0]; decide
  have hfp : A.finalPick [s] = ∅ :=
    Finset.subset_empty.mp (hres ▸ A.finalPick_subset_reservedIndices hval)
  have hgain : A.gain α [s] = 0 := by
    rw [OnlineAlgorithm.gain_eq, OnlineAlgorithm.finalPackedSum_eq, OnlineAlgorithm.packedSum_eq,
      OnlineAlgorithm.reservedSum_eq, hpack, hres, hfp, packingSum_empty]
    ring
  have hopt : s ≤ optGain [s] := getElem_le_optGain hval ⟨0, by simp⟩
  have hc := (isCompetitive_iff.mp hcomp).2 [s] hval
  rw [hgain, mul_zero] at hc
  linarith

/-- Packing the first item `s ∈ (0, 1)` forces `1 ≤ ρ * s` via `[s, 1]`. -/
private theorem pack_first_bound {α s ρ : ℝ} (hα : 0 ≤ α) (hs0 : 0 < s) (hs1 : s ≤ 1)
    {A : OnlineAlgorithm} (hcomp : IsCompetitive α A ρ) (h0 : A.decide [] s = .pack) :
    1 ≤ ρ * s := by
  have hρ_pos : 0 < ρ := (isCompetitive_iff.mp hcomp).1
  have hval : ValidInstance [s, 1] := by
    rw [validInstance_iff]; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> constructor <;> linarith
  have hact0 : A.action [s, 1] ⟨0, by simp⟩ = .pack := by
    rw [OnlineAlgorithm.action_eq]; simpa using h0
  have hfp : A.finalPackedSum [s, 1] = s := by
    have h := finalPackedSum_eq_of_packed_incompatible A hval hact0 fun i hi => by
      rcases fin_len2_cases i with rfl | rfl
      · exact absurd rfl hi
      · simp; linarith
    simpa using h
  have hopt : 1 ≤ optGain [s, 1] := by
    have h := getElem_le_optGain hval ⟨1, by simp⟩; simpa using h
  have hgain : A.gain α [s, 1] ≤ s := by
    rw [OnlineAlgorithm.gain_eq, hfp]; have := A.reservedSum_nonneg hval; nlinarith
  have hc := (isCompetitive_iff.mp hcomp).2 [s, 1] hval
  nlinarith

/-- Reserving `s` then rejecting `t` forces `t ≤ ρ * ((1 - α) * s)` via `[s, t]`. -/
private theorem reserve_reject_second_bound {α s t ρ : ℝ} (hs0 : 0 < s) (hst : s < t) (ht1 : t ≤ 1)
    {A : OnlineAlgorithm} (hcomp : IsCompetitive α A ρ)
    (h0 : A.decide [] s = .reserve) (h1 : A.decide [s] t = .reject) :
    t ≤ ρ * ((1 - α) * s) := by
  have hρ_pos : 0 < ρ := (isCompetitive_iff.mp hcomp).1
  have hval : ValidInstance [s, t] := by
    rw [validInstance_iff]; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> constructor <;> linarith
  have hact0 : A.action [s, t] ⟨0, by simp⟩ = .reserve := by
    rw [OnlineAlgorithm.action_eq]; simpa using h0
  have hact1 : A.action [s, t] ⟨1, by simp⟩ = .reject := by
    rw [OnlineAlgorithm.action_eq]; simpa using h1
  have hpack : A.packedIndices [s, t] = ∅ := by
    ext i; simp only [OnlineAlgorithm.mem_packedIndices, Finset.notMem_empty, iff_false]
    rcases fin_len2_cases i with rfl | rfl
    · rw [hact0]; decide
    · rw [hact1]; decide
  have hres : A.reservedIndices [s, t] = {⟨0, by simp⟩} := by
    ext i; simp only [OnlineAlgorithm.mem_reservedIndices, Finset.mem_singleton]
    constructor
    · intro hi
      rcases fin_len2_cases i with rfl | rfl
      · rfl
      · rw [hact1] at hi; exact Action.noConfusion hi
    · rintro rfl; exact hact0
  have hres_sum : A.reservedSum [s, t] = s := by
    rw [OnlineAlgorithm.reservedSum_eq, hres, packingSum_singleton]; simp
  have hfp_le : A.finalPackedSum [s, t] ≤ s := by
    rw [OnlineAlgorithm.finalPackedSum_eq, OnlineAlgorithm.packedSum_eq, hpack,
      packingSum_empty, zero_add]
    have hsub := A.finalPick_subset_reservedIndices hval
    rw [hres] at hsub
    have hle := packingSum_le_of_subset hval hsub
    rwa [packingSum_singleton] at hle
  have hopt : t ≤ optGain [s, t] := by
    have h := getElem_le_optGain hval ⟨1, by simp⟩; simpa using h
  have hgain : A.gain α [s, t] ≤ (1 - α) * s := by
    rw [OnlineAlgorithm.gain_eq, hres_sum]; linarith
  have hc := (isCompetitive_iff.mp hcomp).2 [s, t] hval
  nlinarith

/-- Reserving `s` then packing `t` (with `1 < s + t`) forces `1 ≤ ρ * (t - α * s)` via
`[s, t, 1]`. -/
private theorem reserve_pack_second_bound {α s t ρ : ℝ} (hα : 0 ≤ α)
    (hs0 : 0 < s) (hst : s < t) (ht1 : t ≤ 1) (hst1 : 1 < s + t)
    {A : OnlineAlgorithm} (hcomp : IsCompetitive α A ρ)
    (h0 : A.decide [] s = .reserve) (h1 : A.decide [s] t = .pack) :
    1 ≤ ρ * (t - α * s) := by
  have hρ_pos : 0 < ρ := (isCompetitive_iff.mp hcomp).1
  have hval : ValidInstance [s, t, 1] := by
    rw [validInstance_iff]; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> linarith
  have hact0 : A.action [s, t, 1] ⟨0, by simp⟩ = .reserve := by
    rw [OnlineAlgorithm.action_eq]; simpa using h0
  have hact1 : A.action [s, t, 1] ⟨1, by simp⟩ = .pack := by
    rw [OnlineAlgorithm.action_eq]; simpa using h1
  have hfp : A.finalPackedSum [s, t, 1] = t := by
    have h := finalPackedSum_eq_of_packed_incompatible A hval hact1 fun i hi => by
      rcases fin_len3_cases i with rfl | rfl | rfl
      · simp; linarith
      · exact absurd rfl hi
      · simp; linarith
    simpa using h
  have hres_ge : s ≤ A.reservedSum [s, t, 1] := by
    rw [OnlineAlgorithm.reservedSum_eq]
    have hsub : ({⟨0, by simp⟩} : Finset (Fin [s, t, 1].length)) ⊆ A.reservedIndices [s, t, 1] :=
      Finset.singleton_subset_iff.mpr (OnlineAlgorithm.mem_reservedIndices.mpr hact0)
    have hle := packingSum_le_of_subset hval hsub
    rwa [packingSum_singleton] at hle
  have hopt : 1 ≤ optGain [s, t, 1] := by
    have h := getElem_le_optGain hval ⟨2, by simp⟩; simpa using h
  have hgain : A.gain α [s, t, 1] ≤ t - α * s := by
    rw [OnlineAlgorithm.gain_eq, hfp]; nlinarith
  have hc := (isCompetitive_iff.mp hcomp).2 [s, t, 1] hval
  nlinarith

/-- 1-item adversary (`equ:min_3`, `main.tex:1526-1530`): for `0 ≤ α` and `0 < s < 1`, any
`ρ`-competitive algorithm satisfies either `1 ≤ ρ * s` or `s ≤ ρ * ((1 - α) * s)`. -/
theorem adversary_one_item_bound {α s ρ : ℝ} (hα : 0 ≤ α) (hs0 : 0 < s) (hs1 : s < 1)
    {A : OnlineAlgorithm} (hcomp : IsCompetitive α A ρ) :
    1 ≤ ρ * s ∨ s ≤ ρ * ((1 - α) * s) := by
  have hρ_pos : 0 < ρ := (isCompetitive_iff.mp hcomp).1
  cases h0 : A.decide [] s with
  | reject => exact False.elim (reject_first_false hs0 hs1.le hcomp h0)
  | pack => exact Or.inl (pack_first_bound hα hs0 hs1.le hcomp h0)
  | reserve =>
    right
    have hval : ValidInstance [s] := by rw [validInstance_iff]; simp [hs0.le, hs1.le]
    have hact0 : A.action [s] ⟨0, by simp⟩ = .reserve := by
      rw [OnlineAlgorithm.action_eq]; simpa using h0
    have hpack : A.packedIndices [s] = ∅ := by
      ext i; simp only [OnlineAlgorithm.mem_packedIndices, Finset.notMem_empty, iff_false]
      rw [fin_len1_eq i, hact0]; decide
    have hres : A.reservedIndices [s] = Finset.univ := by
      ext i; simp only [OnlineAlgorithm.mem_reservedIndices, Finset.mem_univ, iff_true]
      rw [fin_len1_eq i, hact0]
    have hres_sum : A.reservedSum [s] = s := by
      rw [OnlineAlgorithm.reservedSum_eq, hres, packingSum_univ]; simp
    have hfp_le : A.finalPackedSum [s] ≤ s := by
      rw [OnlineAlgorithm.finalPackedSum_eq, OnlineAlgorithm.packedSum_eq, hpack, packingSum_empty,
        zero_add]
      have h1 := packingSum_le_of_subset hval (Finset.subset_univ (A.finalPick [s]))
      rw [packingSum_univ] at h1; simpa using h1
    have hopt : s ≤ optGain [s] := by
      have h := getElem_le_optGain hval ⟨0, by simp⟩; simpa using h
    have hgain : A.gain α [s] ≤ (1 - α) * s := by
      rw [OnlineAlgorithm.gain_eq, hres_sum]; linarith
    have hc := (isCompetitive_iff.mp hcomp).2 [s] hval
    nlinarith

/-- 2-item adversary (`equ:min_2`, `main.tex:1512-1517`): for `0 ≤ α`, `0 < s < t < 1`, and
`1 < s + t`, any `ρ`-competitive algorithm satisfies one of four bounds. -/
theorem adversary_two_item_bound {α s t ρ : ℝ} (hα : 0 ≤ α)
    (hs0 : 0 < s) (hst : s < t) (ht1 : t < 1) (hst1 : 1 < s + t)
    {A : OnlineAlgorithm} (hcomp : IsCompetitive α A ρ) :
    1 ≤ ρ * s ∨ t ≤ ρ * ((1 - α) * s) ∨ 1 ≤ ρ * (t - α * s) ∨ t ≤ ρ * (t - α * (s + t)) := by
  have hρ_pos : 0 < ρ := (isCompetitive_iff.mp hcomp).1
  cases h0 : A.decide [] s with
  | reject => exact False.elim (reject_first_false hs0 (by linarith) hcomp h0)
  | pack => exact Or.inl (pack_first_bound hα hs0 (by linarith) hcomp h0)
  | reserve =>
    cases h1 : A.decide [s] t with
    | reject => exact Or.inr (Or.inl (reserve_reject_second_bound hs0 hst ht1.le hcomp h0 h1))
    | pack =>
      exact Or.inr (Or.inr (Or.inl (reserve_pack_second_bound hα hs0 hst ht1.le hst1 hcomp h0 h1)))
    | reserve =>
      right; right; right
      have hval : ValidInstance [s, t] := by
        rw [validInstance_iff]; intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> constructor <;> linarith
      have hact0 : A.action [s, t] ⟨0, by simp⟩ = .reserve := by
        rw [OnlineAlgorithm.action_eq]; simpa using h0
      have hact1 : A.action [s, t] ⟨1, by simp⟩ = .reserve := by
        rw [OnlineAlgorithm.action_eq]; simpa using h1
      have hres : A.reservedIndices [s, t] = Finset.univ := by
        ext i; simp only [OnlineAlgorithm.mem_reservedIndices, Finset.mem_univ, iff_true]
        rcases fin_len2_cases i with rfl | rfl
        · exact hact0
        · exact hact1
      have hres_sum : A.reservedSum [s, t] = s + t := by
        rw [OnlineAlgorithm.reservedSum_eq, hres, packingSum_univ]; simp
      have hfp_le : A.finalPackedSum [s, t] ≤ t := by
        rw [A.finalPackedSum_eq_union hval]
        have hcard := card_le_one_of_pairwise_gt_one hval
          (by rw [← A.finalPackedSum_eq_union hval]; exact A.finalPackedSum_le_one hval)
          fun i _ j _ hij => by
            rcases fin_len2_cases i with rfl | rfl <;> rcases fin_len2_cases j with rfl | rfl
            · exact absurd rfl hij
            · simp; linarith
            · simp; linarith
            · exact absurd rfl hij
        refine packingSum_le_of_card_le_one (by linarith) hcard fun i _ => ?_
        rcases fin_len2_cases i with rfl | rfl
        · simp; linarith
        · simp
      have hopt : t ≤ optGain [s, t] := by
        have h := getElem_le_optGain hval ⟨1, by simp⟩; simpa using h
      have hgain : A.gain α [s, t] ≤ t - α * (s + t) := by
        rw [OnlineAlgorithm.gain_eq, hres_sum]; linarith
      have hc := (isCompetitive_iff.mp hcomp).2 [s, t] hval
      nlinarith

/-- Generic 4-item adversary (`fig:adv4items`, eq. `equ:min_main`, `main.tex:1417-1424`): for
`0 ≤ α`, `0 < s < t < u < 1`, and `1 < s + t`, any `ρ`-competitive algorithm satisfies one of the
six leaf bounds. -/
theorem adversary_four_item_bound {α s t u ρ : ℝ} (hα : 0 ≤ α)
    (hs0 : 0 < s) (hst : s < t) (htu : t < u) (hu1 : u < 1) (hst1 : 1 < s + t)
    {A : OnlineAlgorithm} (hcomp : IsCompetitive α A ρ) :
    1 ≤ ρ * s ∨
    t ≤ ρ * ((1 - α) * s) ∨
    1 ≤ ρ * (t - α * s) ∨
    u ≤ ρ * (t - α * (s + t)) ∨
    1 ≤ ρ * (u - α * (s + t)) ∨
    u ≤ ρ * (u - α * (s + t + u)) := by
  have hρ_pos : 0 < ρ := (isCompetitive_iff.mp hcomp).1
  cases h0 : A.decide [] s with
  | reject => exact False.elim (reject_first_false hs0 (by linarith) hcomp h0)
  | pack => exact Or.inl (pack_first_bound hα hs0 (by linarith) hcomp h0)
  | reserve =>
    cases h1 : A.decide [s] t with
    | reject =>
      exact Or.inr (Or.inl (reserve_reject_second_bound hs0 hst (by linarith) hcomp h0 h1))
    | pack =>
      exact Or.inr (Or.inr (Or.inl
        (reserve_pack_second_bound hα hs0 hst (by linarith) hst1 hcomp h0 h1)))
    | reserve =>
      cases h2 : A.decide [s, t] u with
      | reject =>
        right; right; right; left
        have hval : ValidInstance [s, t, u] := by
          rw [validInstance_iff]; intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> constructor <;> linarith
        have hact0 : A.action [s, t, u] ⟨0, by simp⟩ = .reserve := by
          rw [OnlineAlgorithm.action_eq]; simpa using h0
        have hact1 : A.action [s, t, u] ⟨1, by simp⟩ = .reserve := by
          rw [OnlineAlgorithm.action_eq]; simpa using h1
        have hact2 : A.action [s, t, u] ⟨2, by simp⟩ = .reject := by
          rw [OnlineAlgorithm.action_eq]; simpa using h2
        have hpack : A.packedIndices [s, t, u] = ∅ := by
          ext i; simp only [OnlineAlgorithm.mem_packedIndices, Finset.notMem_empty, iff_false]
          rcases fin_len3_cases i with rfl | rfl | rfl
          · rw [hact0]; decide
          · rw [hact1]; decide
          · rw [hact2]; decide
        let idx0 : Fin [s, t, u].length := ⟨0, by simp⟩
        let idx1 : Fin [s, t, u].length := ⟨1, by simp⟩
        have h01 : idx0 ≠ idx1 := by intro h; have := congrArg Fin.val h; simp [idx0, idx1] at this
        have hres : A.reservedIndices [s, t, u] = {idx0, idx1} := by
          ext i; simp only [OnlineAlgorithm.mem_reservedIndices, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hi
            rcases fin_len3_cases i with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · rw [hact2] at hi; exact Action.noConfusion hi
          · rintro (rfl | rfl)
            · exact hact0
            · exact hact1
        have hres_sum : A.reservedSum [s, t, u] = s + t := by
          rw [OnlineAlgorithm.reservedSum_eq, hres, packingSum_insert [s, t, u] (by simp [h01]),
            packingSum_singleton]
          simp [idx0, idx1]
        have hfp_le : A.finalPackedSum [s, t, u] ≤ t := by
          rw [OnlineAlgorithm.finalPackedSum_eq, OnlineAlgorithm.packedSum_eq, hpack,
            packingSum_empty, zero_add]
          have hsub := A.finalPick_subset_reservedIndices hval
          rw [hres] at hsub
          have hcard := card_le_one_of_pairwise_gt_one hval
            (by have h := A.finalPackedSum_le_one hval
                rwa [OnlineAlgorithm.finalPackedSum_eq, OnlineAlgorithm.packedSum_eq, hpack,
                  packingSum_empty, zero_add] at h)
            fun i hi j hj hij => by
              have hi' := hsub hi; have hj' := hsub hj
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
              rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
              · exact absurd rfl hij
              · simp [idx0, idx1]; linarith
              · simp [idx0, idx1]; linarith
              · exact absurd rfl hij
          refine packingSum_le_of_card_le_one (by linarith) hcard fun i hi => ?_
          have hi' := hsub hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
          rcases hi' with rfl | rfl
          · simp [idx0]; linarith
          · simp [idx1]
        have hopt : u ≤ optGain [s, t, u] := by
          have h := getElem_le_optGain hval ⟨2, by simp⟩; simpa using h
        have hgain : A.gain α [s, t, u] ≤ t - α * (s + t) := by
          rw [OnlineAlgorithm.gain_eq, hres_sum]; linarith
        have hc := (isCompetitive_iff.mp hcomp).2 [s, t, u] hval
        nlinarith
      | pack =>
        right; right; right; right; left
        have hval : ValidInstance [s, t, u, 1] := by
          rw [validInstance_iff]; intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> linarith
        have hact0 : A.action [s, t, u, 1] ⟨0, by simp⟩ = .reserve := by
          rw [OnlineAlgorithm.action_eq]; simpa using h0
        have hact1 : A.action [s, t, u, 1] ⟨1, by simp⟩ = .reserve := by
          rw [OnlineAlgorithm.action_eq]; simpa using h1
        have hact2 : A.action [s, t, u, 1] ⟨2, by simp⟩ = .pack := by
          rw [OnlineAlgorithm.action_eq]; simpa using h2
        have hfp : A.finalPackedSum [s, t, u, 1] = u := by
          have h := finalPackedSum_eq_of_packed_incompatible A hval hact2 fun i hi => by
            rcases fin_len4_cases i with rfl | rfl | rfl | rfl
            · simp; linarith
            · simp; linarith
            · exact absurd rfl hi
            · simp; linarith
          simpa using h
        let idx0 : Fin [s, t, u, 1].length := ⟨0, by simp⟩
        let idx1 : Fin [s, t, u, 1].length := ⟨1, by simp⟩
        have h01 : idx0 ≠ idx1 := by intro h; have := congrArg Fin.val h; simp [idx0, idx1] at this
        have hres_ge : s + t ≤ A.reservedSum [s, t, u, 1] := by
          rw [OnlineAlgorithm.reservedSum_eq]
          have hsub : ({idx0, idx1} : Finset (Fin [s, t, u, 1].length)) ⊆
              A.reservedIndices [s, t, u, 1] := by
            intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl
            · exact OnlineAlgorithm.mem_reservedIndices.mpr hact0
            · exact OnlineAlgorithm.mem_reservedIndices.mpr hact1
          have hle := packingSum_le_of_subset hval hsub
          rw [packingSum_insert [s, t, u, 1] (by simp [h01]), packingSum_singleton] at hle
          simpa [idx0, idx1] using hle
        have hopt : 1 ≤ optGain [s, t, u, 1] := by
          have h := getElem_le_optGain hval ⟨3, by simp⟩; simpa using h
        have hgain : A.gain α [s, t, u, 1] ≤ u - α * (s + t) := by
          rw [OnlineAlgorithm.gain_eq, hfp]; nlinarith
        have hc := (isCompetitive_iff.mp hcomp).2 [s, t, u, 1] hval
        nlinarith
      | reserve =>
        right; right; right; right; right
        have hval : ValidInstance [s, t, u] := by
          rw [validInstance_iff]; intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> constructor <;> linarith
        have hact0 : A.action [s, t, u] ⟨0, by simp⟩ = .reserve := by
          rw [OnlineAlgorithm.action_eq]; simpa using h0
        have hact1 : A.action [s, t, u] ⟨1, by simp⟩ = .reserve := by
          rw [OnlineAlgorithm.action_eq]; simpa using h1
        have hact2 : A.action [s, t, u] ⟨2, by simp⟩ = .reserve := by
          rw [OnlineAlgorithm.action_eq]; simpa using h2
        have hres : A.reservedIndices [s, t, u] = Finset.univ := by
          ext i; simp only [OnlineAlgorithm.mem_reservedIndices, Finset.mem_univ, iff_true]
          rcases fin_len3_cases i with rfl | rfl | rfl
          · exact hact0
          · exact hact1
          · exact hact2
        have hres_sum : A.reservedSum [s, t, u] = s + t + u := by
          rw [OnlineAlgorithm.reservedSum_eq, hres, packingSum_univ]; simp; ring
        have hfp_le : A.finalPackedSum [s, t, u] ≤ u := by
          rw [A.finalPackedSum_eq_union hval]
          have hcard := card_le_one_of_pairwise_gt_one hval
            (by rw [← A.finalPackedSum_eq_union hval]; exact A.finalPackedSum_le_one hval)
            fun i _ j _ hij => by
              rcases fin_len3_cases i with rfl | rfl | rfl <;>
                rcases fin_len3_cases j with rfl | rfl | rfl
              · exact absurd rfl hij
              · simp; linarith
              · simp; linarith
              · simp; linarith
              · exact absurd rfl hij
              · simp; linarith
              · simp; linarith
              · simp; linarith
              · exact absurd rfl hij
          refine packingSum_le_of_card_le_one (by linarith) hcard fun i _ => ?_
          rcases fin_len3_cases i with rfl | rfl | rfl
          · simp; linarith
          · simp; linarith
          · simp
        have hopt : u ≤ optGain [s, t, u] := by
          have h := getElem_le_optGain hval ⟨2, by simp⟩; simpa using h
        have hgain : A.gain α [s, t, u] ≤ u - α * (s + t + u) := by
          rw [OnlineAlgorithm.gain_eq, hres_sum]; linarith
        have hc := (isCompetitive_iff.mp hcomp).2 [s, t, u] hval
        nlinarith

/-! ### Theorem 13 (`lb:smallalphabetter`: Tight Lower Bounds for `0.225 ≤ α < 1`) -/

/-- Theorem 13(a) (`lb:smallalphabetter`, `main.tex:1464`): For `0.225 ≤ α ≤ √2 - 1`, every
deterministic online algorithm has competitive ratio at least `(1 + √(5 - 4α)) / (2(1 - α))`. -/
theorem thm_lb_smallalphabetter_a {α : ℝ} (hlo : 0.225 ≤ α) (hhi : α ≤ Real.sqrt 2 - 1)
    (A : OnlineAlgorithm) {ρ : ℝ} (hcomp : IsCompetitive α A ρ) :
    (1 + Real.sqrt (5 - 4 * α)) / (2 * (1 - α)) ≤ ρ := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_lt : Real.sqrt 2 < 1.42 := by nlinarith only [hsq2, hrt2_pos]
  have hα_lt42 : α < 0.42 := by linarith
  have hα1 : α < 1 := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hrad_pos : 0 < 5 - 4 * α := by linarith
  set q := Real.sqrt (5 - 4 * α)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hrad_pos
  have hq_sq : q ^ 2 = 5 - 4 * α := Real.sq_sqrt hrad_pos.le
  have h3q_pos : 0 < 3 + q := by linarith
  set ρ₀ := (1 + q) / (2 * (1 - α))
  have hρ₀_pos : 0 < ρ₀ := div_pos (by linarith) (by linarith)
  have hρ₀_lin : 2 * (1 - α) * ρ₀ = 1 + q := by
    simp only [ρ₀]; field_simp
  have hρ₀_quad : (1 - α) * ρ₀ ^ 2 = ρ₀ + 1 := by
    have h1 : (2 * (1 - α) * ρ₀ - 1) ^ 2 = 5 - 4 * α := by rw [hρ₀_lin]; linarith
    have h2 : 4 * (1 - α) * ((1 - α) * ρ₀ ^ 2 - ρ₀ - 1) =
        (2 * (1 - α) * ρ₀ - 1) ^ 2 - (5 - 4 * α) := by ring
    nlinarith only [h1, h2, h1α]
  -- Bound ρ₀ ≥ 1.95 on [0.225, 0.42]
  have hρ₀_ge : 1.95 ≤ ρ₀ := by
    have h1 : 2.9 - 3.9 * α < q := by
      have hdiff : 0 < (5 - 4 * α) - (2.9 - 3.9 * α) ^ 2 := by
        have hfac : (5 - 4 * α) - (2.9 - 3.9 * α) ^ 2 =
            -3.41 + 18.62 * α - 15.21 * α ^ 2 := by ring
        nlinarith only [hfac, hlo, hα_lt42]
      nlinarith only [hdiff, hq_sq, hq_pos]
    nlinarith only [h1, hρ₀_lin, h1α]
  set s₀ := 2 / (3 + q)
  set t₀ := 1 - s₀
  have hs₀_pos : 0 < s₀ := div_pos (by norm_num) h3q_pos
  have ht₀_eq : t₀ = (1 + q) / (3 + q) := by
    simp only [t₀, s₀]
    have hne : (3 : ℝ) + q ≠ 0 := ne_of_gt h3q_pos
    field_simp
    ring
  have hs₀_lt_t₀ : s₀ < t₀ := by
    have hq_gt1 : 1 < q := by nlinarith only [hq_sq, hq_pos, hα_lt42]
    rw [ht₀_eq]; simp only [s₀]
    rw [div_lt_div_iff₀ h3q_pos h3q_pos]; linarith
  have ht₀_lt1 : t₀ < 1 := by linarith
  -- Leaf 1 exact bound: ρ₀ * s₀ ≤ 1 (equivalent to α ≤ √2 - 1)
  have hleaf1_0 : ρ₀ * s₀ ≤ 1 := by
    have hquad_rt2 : 0 ≤ 1 - 2 * α - α ^ 2 := by nlinarith only [hhi, hsq2, hrt2_pos, hlo]
    have hαq : α * q ≤ 2 - 3 * α := by
      have hsq_diff : (2 - 3 * α) ^ 2 - (α * q) ^ 2 =
          4 * (1 - α) * (1 - 2 * α - α ^ 2) + α ^ 2 * (5 - 4 * α - q ^ 2) := by ring
      have hnn : 0 ≤ (2 - 3 * α) ^ 2 - (α * q) ^ 2 := by
        rw [hsq_diff, hq_sq]; nlinarith only [h1α, hquad_rt2]
      nlinarith only [hnn, hα_lt42, hlo, hq_pos]
    have h1 : 1 + q ≤ (1 - α) * (3 + q) := by linarith
    have h2 : (1 - α) * (3 + q) * (ρ₀ * s₀) = 1 + q := by
      simp only [ρ₀, s₀]
      have hne1 : (3 : ℝ) + q ≠ 0 := ne_of_gt h3q_pos
      have hne2 : (1 : ℝ) - α ≠ 0 := ne_of_gt h1α
      field_simp
    have hpos := mul_pos h1α h3q_pos
    nlinarith only [h1, h2, hpos]
  -- Leaf 2 exact identity: ρ₀ * ((1 - α) * s₀) = t₀
  have hleaf2_0 : ρ₀ * ((1 - α) * s₀) = t₀ := by
    rw [ht₀_eq]; simp only [ρ₀, s₀]
    have hne1 : (3 : ℝ) + q ≠ 0 := ne_of_gt h3q_pos
    have hne2 : (1 : ℝ) - α ≠ 0 := ne_of_gt h1α
    field_simp
  -- Leaf 3 exact identity: ρ₀ * (t₀ - α * s₀) = 1
  have hleaf3_0 : ρ₀ * (t₀ - α * s₀) = 1 := by
    have h1 : (1 + q) * (1 + q - 2 * α) = 2 * (1 - α) * (3 + q) := by nlinarith only [hq_sq]
    have h2 : t₀ - α * s₀ = (1 + q - 2 * α) / (3 + q) := by
      rw [ht₀_eq]; simp only [s₀]
      have hne : (3 : ℝ) + q ≠ 0 := ne_of_gt h3q_pos
      field_simp
    rw [h2]; simp only [ρ₀]
    have hne1 : (3 : ℝ) + q ≠ 0 := ne_of_gt h3q_pos
    have hne2 : (1 : ℝ) - α ≠ 0 := ne_of_gt h1α
    field_simp
    linarith
  -- Define u₀ = (α + √(α^2 + 4 * (t₀ - α))) / 2
  have ht₀_gt_α : α < t₀ := by
    rw [ht₀_eq, lt_div_iff₀ h3q_pos]
    have hq_gt : 1.8 < q := by nlinarith only [hq_sq, hq_pos, hα_lt42]
    nlinarith only [hq_gt, hα_lt42]
  have hu_rad_pos : 0 < α ^ 2 + 4 * (t₀ - α) := by nlinarith only [ht₀_gt_α, hlo]
  set r := Real.sqrt (α ^ 2 + 4 * (t₀ - α))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_rad_pos
  have hr_sq : r ^ 2 = α ^ 2 + 4 * (t₀ - α) := Real.sq_sqrt hu_rad_pos.le
  set u₀ := (α + r) / 2
  have hu₀_quad : u₀ * (u₀ - α) = t₀ - α := by
    have h1 : (2 * u₀ - α) ^ 2 = α ^ 2 + 4 * (t₀ - α) := by
      have : 2 * u₀ - α = r := by simp only [u₀]; ring
      rw [this, hr_sq]
    nlinarith only [h1]
  have ht₀_lt_u₀ : t₀ < u₀ := by
    have h1 : t₀ * (t₀ - α) < u₀ * (u₀ - α) := by rw [hu₀_quad]; nlinarith only [ht₀_gt_α, ht₀_lt1]
    have h2 : (u₀ - t₀) * (u₀ + t₀ - α) = u₀ * (u₀ - α) - t₀ * (t₀ - α) := by ring
    have hpos : 0 < u₀ + t₀ - α := by simp only [u₀]; linarith
    nlinarith only [h1, h2, hpos]
  have hu₀_lt1 : u₀ < 1 := by
    have h1 : u₀ * (u₀ - α) < 1 * (1 - α) := by rw [hu₀_quad]; linarith
    have h2 : (1 - u₀) * (1 + u₀ - α) = 1 * (1 - α) - u₀ * (u₀ - α) := by ring
    have hpos : 0 < 1 + u₀ - α := by simp only [u₀]; linarith
    nlinarith only [h1, h2, hpos]
  -- Key polynomial bound on [0.225, 0.42]: (1 - α) / ρ₀ ≤ s₀, hence u₀ ≤ α + 1 / ρ₀
  have hpoly_pos : 0 < α ^ 4 - 2 * α ^ 3 - 2 * α ^ 2 + 5 * α - 1 := by
    set d := α - 9 / 40
    have hd0 : 0 ≤ d := by simp only [d]; linarith
    have hd1 : d ≤ 1 / 5 := by simp only [d]; linarith
    have hexp : α ^ 4 - 2 * α ^ 3 - 2 * α ^ 2 + 5 * α - 1 =
        (9041 / 2560000 : ℝ) + d * ((61469 / 16000 : ℝ) - (2437 / 800 : ℝ) * d -
          (11 / 10 : ℝ) * d ^ 2 + d ^ 3) := by
      simp only [d]; ring
    rw [hexp]
    have hinner : 0 < (61469 / 16000 : ℝ) - (2437 / 800 : ℝ) * d -
        (11 / 10 : ℝ) * d ^ 2 + d ^ 3 := by
      have hd2 : d ^ 2 ≤ 1 / 25 := by nlinarith only [hd0, hd1]
      have hd3 : 0 ≤ d ^ 3 := pow_nonneg hd0 3
      nlinarith only [hd0, hd1, hd2, hd3]
    nlinarith only [hd0, hinner]
  have hs₀_ge_inv : (1 - α) / ρ₀ ≤ s₀ := by
    have hq_ge : 2 - 6 * α + 3 * α ^ 2 ≤ (2 * α - α ^ 2) * q := by
      by_cases hrhs : 2 - 6 * α + 3 * α ^ 2 ≤ 0
      · have hpos : 0 ≤ (2 * α - α ^ 2) * q :=
          mul_nonneg (by nlinarith only [hlo, hα1]) hq_pos.le
        linarith
      · push Not at hrhs
        have hdiff : ((2 * α - α ^ 2) * q) ^ 2 - (2 - 6 * α + 3 * α ^ 2) ^ 2 =
            4 * (1 - α) * (α ^ 4 - 2 * α ^ 3 - 2 * α ^ 2 + 5 * α - 1) +
              (2 * α - α ^ 2) ^ 2 * (q ^ 2 - (5 - 4 * α)) := by ring
        have hnn : 0 ≤ ((2 * α - α ^ 2) * q) ^ 2 - (2 - 6 * α + 3 * α ^ 2) ^ 2 := by
          rw [hdiff, hq_sq]; nlinarith only [h1α, hpoly_pos]
        have hlhs_nn : 0 ≤ (2 * α - α ^ 2) * q :=
          mul_nonneg (by nlinarith only [hlo, hα1]) hq_pos.le
        nlinarith only [hnn, hrhs, hlhs_nn]
    have h1 : (1 - α) ^ 2 * (3 + q) ≤ 1 + q := by nlinarith only [hq_ge]
    have h2 : (1 - α) / ρ₀ = 2 * (1 - α) ^ 2 / (1 + q) := by
      simp only [ρ₀]
      have hne1 : (1 : ℝ) + q ≠ 0 := by linarith
      have hne2 : (1 : ℝ) - α ≠ 0 := ne_of_gt h1α
      field_simp
    rw [h2]; simp only [s₀]
    rw [div_le_div_iff₀ (by linarith) h3q_pos]
    linarith
  have hu₀_le_inv : u₀ ≤ α + 1 / ρ₀ := by
    have h1 : (α + 1 / ρ₀) * (1 / ρ₀) = 1 - α - (1 - α) / ρ₀ := by
      have hne : ρ₀ ≠ 0 := ne_of_gt hρ₀_pos
      field_simp
      linarith [hρ₀_quad]
    have h2 : t₀ - α ≤ (α + 1 / ρ₀) * (1 / ρ₀) := by rw [h1]; simp only [t₀]; linarith
    have h3 : (α + 1 / ρ₀ - u₀) * (α + 1 / ρ₀ + u₀ - α) =
        (α + 1 / ρ₀) * (1 / ρ₀) - u₀ * (u₀ - α) := by ring
    have hpos : 0 < α + 1 / ρ₀ + u₀ - α := by
      have : 0 < 1 / ρ₀ := div_pos one_pos hρ₀_pos
      linarith
    nlinarith only [h2, h3, hu₀_quad, hpos]
  -- Leaf 4 & Leaf 5 exact bounds at ε = 0
  have hleaf5_0 : ρ₀ * (u₀ - α) ≤ 1 := by
    have h1 : ρ₀ * (u₀ - α) ≤ ρ₀ * (1 / ρ₀) := mul_le_mul_of_nonneg_left (by linarith) hρ₀_pos.le
    have h2 : ρ₀ * (1 / ρ₀) = 1 := by field_simp
    linarith
  have hleaf4_0 : ρ₀ * (t₀ - α) ≤ u₀ := by
    have h1 : ρ₀ * (t₀ - α) = u₀ * (ρ₀ * (u₀ - α)) := by rw [← hu₀_quad]; ring
    have hu_nn : 0 ≤ u₀ := by linarith
    nlinarith only [h1, hleaf5_0, hu_nn]
  -- Leaf 6 exact bound at ε = 0: ρ₀ * (u₀ - α * (1 + u₀)) ≤ u₀
  have hleaf6_0 : ρ₀ * (u₀ - α * (s₀ + t₀ + u₀)) ≤ u₀ := by
    have hsum : s₀ + t₀ = 1 := by simp only [t₀]; ring
    rw [hsum]
    have hinv_le : 1 / ρ₀ ≤ 1 / 1.95 := by
      rw [div_le_div_iff₀ hρ₀_pos (by norm_num)]; linarith
    have hρ2_ge : (1.95 : ℝ) ^ 2 ≤ ρ₀ ^ 2 := by nlinarith only [hρ₀_ge]
    have hu_le_αρ2 : u₀ ≤ α * ρ₀ ^ 2 := by
      have hα_mul : 0.225 * ((1.95 : ℝ) ^ 2 - 1) ≤ α * (ρ₀ ^ 2 - 1) := by
        nlinarith only [hlo, hρ2_ge]
      linarith
    have hcalc : ρ₀ * (u₀ - ρ₀ * (u₀ - α * (1 + u₀))) =
        (α * ρ₀ ^ 2 - u₀) + u₀ * (ρ₀ + 1 - (1 - α) * ρ₀ ^ 2) := by ring
    have hnn : 0 ≤ ρ₀ * (u₀ - ρ₀ * (u₀ - α * (1 + u₀))) := by
      rw [hcalc, hρ₀_quad]; nlinarith only [hu_le_αρ2]
    nlinarith only [hnn, hρ₀_pos]
  -- Now prove ρ₀ ≤ ρ by contradiction, choosing tiny ε > 0 for s = s₀ + ε
  by_contra hlt
  push Not at hlt
  have hρ_pos : 0 < ρ := (isCompetitive_iff.mp hcomp).1
  have hgap1 : 0 < 1 - ρ * s₀ := by nlinarith only [hleaf1_0, hlt, hs₀_pos]
  have hgap2 : 0 < t₀ - ρ * ((1 - α) * s₀) := by
    have hpos : 0 < (1 - α) * s₀ := mul_pos h1α hs₀_pos
    nlinarith only [hleaf2_0, hlt, hpos]
  set ε := min ((t₀ - s₀) / 2)
    (min ((1 - ρ * s₀) / (2 * ρ)) ((t₀ - ρ * ((1 - α) * s₀)) / (2 * ρ * (1 - α))))
  have hε_pos : 0 < ε := lt_min (by linarith)
    (lt_min (div_pos hgap1 (by linarith)) (div_pos hgap2 (by nlinarith only [hρ_pos, h1α])))
  set s := s₀ + ε
  have hs_lt_t : s < t₀ := by
    have : ε ≤ (t₀ - s₀) / 2 := min_le_left _ _
    linarith
  have hst1 : 1 < s + t₀ := by simp only [s, t₀]; linarith
  have h6 := adversary_four_item_bound (by linarith : 0 ≤ α) (by linarith : 0 < s)
    hs_lt_t ht₀_lt_u₀ hu₀_lt1 hst1 hcomp
  rcases h6 with hc1 | hc2 | hc3 | hc4 | hc5 | hc6
  · have hle : ε ≤ (1 - ρ * s₀) / (2 * ρ) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have h1 : ε * (2 * ρ) ≤ 1 - ρ * s₀ := (le_div_iff₀ (by linarith)).mp hle
    have hρs : ρ * s = ρ * s₀ + ρ * ε := by simp only [s]; ring
    nlinarith only [hc1, h1, hρs, hρ_pos, hε_pos]
  · have hle : ε ≤ (t₀ - ρ * ((1 - α) * s₀)) / (2 * ρ * (1 - α)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hpos2 : 0 < 2 * ρ * (1 - α) := by nlinarith only [hρ_pos, h1α]
    have h1 : ε * (2 * ρ * (1 - α)) ≤ t₀ - ρ * ((1 - α) * s₀) := (le_div_iff₀ hpos2).mp hle
    have hρs : ρ * ((1 - α) * s) = ρ * ((1 - α) * s₀) + ρ * (1 - α) * ε := by simp only [s]; ring
    nlinarith only [hc2, h1, hρs, hpos2, hε_pos]
  · have hpos : 0 < t₀ - α * s₀ := by nlinarith only [hleaf3_0, hρ₀_pos]
    have hlt_sub : t₀ - α * s < t₀ - α * s₀ := by simp only [s]; nlinarith only [hlo, hε_pos]
    have h1 : ρ * (t₀ - α * s) < ρ * (t₀ - α * s₀) := mul_lt_mul_of_pos_left hlt_sub hρ_pos
    nlinarith only [hc3, h1, hleaf3_0, hlt, hpos]
  · have hsum : s + t₀ = 1 + ε := by simp only [s, t₀]; ring
    rw [hsum] at hc4
    have hlt_sub : t₀ - α * (1 + ε) < t₀ - α := by nlinarith only [hlo, hε_pos]
    have h1 : ρ * (t₀ - α * (1 + ε)) < ρ * (t₀ - α) := mul_lt_mul_of_pos_left hlt_sub hρ_pos
    nlinarith only [hc4, h1, hleaf4_0, hlt, ht₀_gt_α]
  · have hsum : s + t₀ = 1 + ε := by simp only [s, t₀]; ring
    rw [hsum] at hc5
    have hpos : 0 < u₀ - α := by linarith
    have hlt_sub : u₀ - α * (1 + ε) < u₀ - α := by nlinarith only [hlo, hε_pos]
    have h1 : ρ * (u₀ - α * (1 + ε)) < ρ * (u₀ - α) := mul_lt_mul_of_pos_left hlt_sub hρ_pos
    nlinarith only [hc5, h1, hleaf5_0, hlt, hpos]
  · have hsum : s + t₀ = 1 + ε := by simp only [s, t₀]; ring
    have hsum0 : s₀ + t₀ = 1 := by simp only [t₀]; ring
    rw [hsum0] at hleaf6_0
    rw [hsum] at hc6
    have hlt_sub : u₀ - α * (1 + ε + u₀) < u₀ - α * (1 + u₀) := by nlinarith only [hlo, hε_pos]
    have h1 : ρ * (u₀ - α * (1 + ε + u₀)) < ρ * (u₀ - α * (1 + u₀)) :=
      mul_lt_mul_of_pos_left hlt_sub hρ_pos
    have hu₀_pos : 0 < u₀ := by linarith
    by_cases hneg : u₀ - α * (1 + u₀) ≤ 0
    · nlinarith only [hc6, h1, hneg, hρ_pos, hu₀_pos]
    · push Not at hneg
      nlinarith only [hc6, h1, hleaf6_0, hlt, hneg]

/-- Theorem 13(b) (`lb:smallalphabetter`, `main.tex:1465`): For `√2 - 1 ≤ α ≤ φ - 1`, every
deterministic online algorithm has competitive ratio at least `2 + α`. -/
theorem thm_lb_smallalphabetter_b {α : ℝ} (hlo : Real.sqrt 2 - 1 ≤ α)
    (hhi : α ≤ Real.goldenRatio - 1) (A : OnlineAlgorithm) {ρ : ℝ}
    (hcomp : IsCompetitive α A ρ) : 2 + α ≤ ρ := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hα0 : 0 < α := by nlinarith only [hlo, hsq2, hrt2_pos]
  have hα1 : α < 1 := by linarith [Real.goldenRatio_lt_two]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 + α := by linarith
  have hquad_lo : 0 ≤ α ^ 2 + 2 * α - 1 := by nlinarith only [hlo, hsq2, hrt2_pos]
  have hquad_hi : 0 ≤ 1 - α - α ^ 2 := goldenRatio_quad_nonneg_le hα0.le hhi
  by_contra hlt
  push Not at hlt
  have hρ_pos : 0 < ρ := (isCompetitive_iff.mp hcomp).1
  set s := 1 / (2 + α)
  set t₀ := (1 + α) / (2 + α)
  have hs_pos : 0 < s := div_pos one_pos h2α
  have hst₀ : s + t₀ = 1 := by simp only [s, t₀]; field_simp; ring
  have hs_lt_t₀ : s < t₀ := by
    simp only [s, t₀]; rw [div_lt_div_iff₀ h2α h2α]; linarith
  have ht₀_lt1 : t₀ < 1 := by linarith
  have h1α_le_t₀ : 1 - α ≤ t₀ := by
    simp only [t₀]; rw [le_div_iff₀ h2α]; nlinarith only [hquad_lo]
  have ht₀_sub_αs : t₀ - α * s = 1 / (2 + α) := by simp only [s, t₀]; field_simp; ring
  have hgap3 : 0 < 1 - ρ * (t₀ - α * s) := by
    rw [ht₀_sub_αs]
    have h1 : (2 + α) * (1 / (2 + α)) = 1 := by field_simp
    have h2 : ρ * (1 / (2 + α)) < (2 + α) * (1 / (2 + α)) :=
      mul_lt_mul_of_pos_right hlt hs_pos
    linarith
  have hleaf4_expr : t₀ - α * (s + t₀) = (1 - α - α ^ 2) / (2 + α) := by
    rw [hst₀]; simp only [t₀]; field_simp; ring
  have hgap4 : 0 < t₀ - ρ * (t₀ - α * (s + t₀)) := by
    rw [hleaf4_expr]
    have hnn : 0 ≤ (1 - α - α ^ 2) / (2 + α) := div_nonneg hquad_hi h2α.le
    have hle : ρ * ((1 - α - α ^ 2) / (2 + α)) ≤ (2 + α) * ((1 - α - α ^ 2) / (2 + α)) :=
      mul_le_mul_of_nonneg_right hlt.le hnn
    have hcalc : (2 + α) * ((1 - α - α ^ 2) / (2 + α)) = 1 - α - α ^ 2 := by field_simp
    nlinarith only [hle, hcalc, h1α_le_t₀, hα0]
  set ε := min ((1 - t₀) / 2)
    (min ((1 - ρ * (t₀ - α * s)) / (2 * ρ)) ((t₀ - ρ * (t₀ - α * (s + t₀))) / (2 * ρ + 1)))
  have hε_pos : 0 < ε := lt_min (by linarith)
    (lt_min (div_pos hgap3 (by linarith)) (div_pos hgap4 (by linarith)))
  set t := t₀ + ε
  have ht_lt1 : t < 1 := by
    have : ε ≤ (1 - t₀) / 2 := min_le_left _ _
    linarith
  have hst1 : 1 < s + t := by simp only [t]; linarith
  have h4 := adversary_two_item_bound hα0.le hs_pos (by linarith : s < t) ht_lt1 hst1 hcomp
  rcases h4 with hc1 | hc2 | hc3 | hc4
  · have h1 : (2 + α) * s = 1 := by simp only [s]; field_simp
    nlinarith only [hc1, h1, hlt, hs_pos]
  · have h1 : (2 + α) * ((1 - α) * s) = 1 - α := by simp only [s]; field_simp
    have hpos : 0 < (1 - α) * s := mul_pos h1α hs_pos
    have h2 : ρ * ((1 - α) * s) < 1 - α := by nlinarith only [h1, hlt, hpos]
    linarith
  · have hle : ε ≤ (1 - ρ * (t₀ - α * s)) / (2 * ρ) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have h1 : ε * (2 * ρ) ≤ 1 - ρ * (t₀ - α * s) := (le_div_iff₀ (by linarith)).mp hle
    have h2 : t - α * s = (t₀ - α * s) + ε := by simp only [t]; ring
    nlinarith only [hc3, h1, h2, hρ_pos, hε_pos]
  · have hle : ε ≤ (t₀ - ρ * (t₀ - α * (s + t₀))) / (2 * ρ + 1) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have h1 : ε * (2 * ρ + 1) ≤ t₀ - ρ * (t₀ - α * (s + t₀)) :=
      (le_div_iff₀ (by linarith)).mp hle
    have h2 : t - α * (s + t) = (t₀ - α * (s + t₀)) + (1 - α) * ε := by simp only [t]; ring
    rw [h2] at hc4
    have h1e : (1 - α) * ε < ε := by nlinarith only [hα0, hε_pos]
    have h3 : ρ * ((1 - α) * ε) < ε * (2 * ρ + 1) := by nlinarith only [h1e, hρ_pos, hε_pos]
    nlinarith only [hc4, h1, h3, hε_pos]

/-- Theorem 13(c) (`lb:smallalphabetter`, `main.tex:1466`): For `φ - 1 ≤ α < 1`, every
deterministic online algorithm has competitive ratio at least `1 / (1 - α)`. -/
theorem thm_lb_smallalphabetter_c {α : ℝ} (hlo : Real.goldenRatio - 1 ≤ α) (hhi : α < 1)
    (A : OnlineAlgorithm) {ρ : ℝ} (hcomp : IsCompetitive α A ρ) :
    1 / (1 - α) ≤ ρ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hhi
  have hα0 : 0 < α := lt_of_lt_of_le (lt_trans (by norm_num) half_lt_goldenRatio_sub_one) hlo
  have h2 := adversary_one_item_bound hα0.le h1α (by linarith) hcomp
  rcases h2 with h1 | h2
  · rw [div_le_iff₀ h1α]; linarith
  · rw [div_le_iff₀ h1α]; nlinarith only [h2, h1α]

/-- Combined Theorem 13 (`lb:smallalphabetter`, `main.tex:1461-1468`): improved tight lower bounds
for all three subintervals of `[0.225, 1)`. -/
theorem thm_lb_smallalphabetter (A : OnlineAlgorithm) {α ρ : ℝ}
    (hcomp : IsCompetitive α A ρ) :
    (0.225 ≤ α ∧ α ≤ Real.sqrt 2 - 1 → (1 + Real.sqrt (5 - 4 * α)) / (2 * (1 - α)) ≤ ρ) ∧
    (Real.sqrt 2 - 1 ≤ α ∧ α ≤ Real.goldenRatio - 1 → 2 + α ≤ ρ) ∧
    (Real.goldenRatio - 1 ≤ α ∧ α < 1 → 1 / (1 - α) ≤ ρ) :=
  ⟨fun ⟨h1, h2⟩ => thm_lb_smallalphabetter_a h1 h2 A hcomp,
   fun ⟨h1, h2⟩ => thm_lb_smallalphabetter_b h1 h2 A hcomp,
   fun ⟨h1, h2⟩ => thm_lb_smallalphabetter_c h1 h2 A hcomp⟩

/-- Boundary theorem at `α = 1`: when reservation costs equal item sizes (`α = 1`), no
deterministic online algorithm achieves any finite competitive ratio. -/
theorem thm_lb_alpha_one (A : OnlineAlgorithm) (ρ : ℝ) : ¬ IsCompetitive 1 A ρ := by
  intro hcomp
  have hρ_pos : 0 < ρ := (isCompetitive_iff.mp hcomp).1
  set s := min ((1 : ℝ) / 2) (1 / (2 * ρ))
  have hs0 : 0 < s := lt_min (by norm_num) (div_pos one_pos (by linarith))
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  rcases adversary_one_item_bound zero_le_one hs0 hs1 hcomp with h1 | h2
  · have hle : s ≤ 1 / (2 * ρ) := min_le_right _ _
    have hmul : 2 * ρ * s ≤ 1 := by
      have := (le_div_iff₀ (by linarith : 0 < 2 * ρ)).mp hle
      linarith
    linarith
  · linarith

end Papers.arxiv_2009_14043
