module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bishop, Michal Ferov, "Density of
   Metric Small Cancellation in Finitely Presented Groups", arXiv:2002.07356 (updated 2020-09-08),
   https://arxiv.org/abs/2002.07356, DOI: https://doi.org/10.46298/jgcc.2020.12.2.6200 (J. Groups
   Complex. Cryptol. 12(2), 2020, gcc:6200). Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2002_07356.Presentations

import PaperLib.GroupTheory.Equations.PowerEquation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Metric Small Cancellation Lower Bound (arXiv:2002.07356)

This module formalizes Subsection 3.1 (Lemma 3.1, Corollary 3.2, Lemma 3.3, Corollary 3.4) and
Theorem 1.1 of Alex Bishop and Michal Ferov, *Density of Metric Small Cancellation in Finitely
Presented Groups* (`arXiv:2002.07356`, DOI `10.46298/jgcc.2020.12.2.6200`).

## Main declarations

* **Lemma 3.1 & Corollary 3.2**: `nc1UpperBound`, `nc1Count_le`, `nc1Count_cast_le`,
  `erratum_nc1_printed_neg_witness`, `erratum_nc1_off_by_one_witness`, `nc1UpperBound_rough_le`,
  `nc1Count_rough_le`, `one_add_nc1Ball_sum_rough_le`, `one_add_nc1Ball_sum_zero_rough_le`,
  `nc1BallCount_rough_le`.
* **Lemma 3.3 & Corollary 3.4**: `nc2PairUpperBound`, `nc2Count_le`,
  `nc2PairUpperBound_self_rough_le`, `nc2SelfCount_rough_le`, `nc2PairUpperBound_rough_le`,
  `nc2Count_rough_le`.
* **Theorem 1.1**: `lowerProbBound`, `lowerProbBound_le_one`, `lowerProbBound_antitone_m`,
  `lowerProbBound_le_smallCancProb`, `one_sub_lowerProbBound_zero_le`,
  `one_sub_lowerProbBound_le`, `one_sub_smallCancProb_zero_le`, `one_sub_smallCancProb_le`,
  `tendsto_lowerProbBound`, `tendsto_smallCancProb_of_lower`.

## Formalization notes

* **Off-by-one factor in Lemma 3.1**: the printed Case 2 factor $(\ell - 2\lceil\lambda\ell\rceil
  - 2)$ undercounts the $\ell - 2\lceil\lambda\ell\rceil - 1$ valid choices for $|a|$
  (`erratum_nc1_printed_neg_witness` at `(Fin 2, 1/6, 3)` giving $-36 < 0$;
  `erratum_nc1_off_by_one_witness` at `(Fin 3, 1/6, 4)` giving $600 < 630$). `nc1UpperBound`
  uses `(l - 2 * c - 1 : ℕ)` and preserves Corollary 3.2 and Theorem 1.1 verbatim. See `README.md`.
-/

@[expose] public section

open FreeGroup

namespace Papers.arxiv_2002_07356

section Helpers

private lemma one_le_ceil_of_pos {lam : ℝ} (hlam0 : 0 < lam) {l : ℕ} (hl : 1 ≤ l) :
    1 ≤ Nat.ceil (lam * (l : ℝ)) :=
  Nat.ceil_pos.mpr (mul_pos hlam0 (Nat.cast_pos.mpr hl))

private lemma two_mul_ceil_le_of_le_one_sixth {lam : ℝ} (hlam1 : lam ≤ 1 / 6)
    {l : ℕ} (hl : 2 ≤ l) : 2 * Nat.ceil (lam * (l : ℝ)) ≤ l := by
  set c := Nat.ceil (lam * (l : ℝ))
  rcases le_or_gt c 1 with hc | hc
  · omega
  · have hlt : ((c - 1 : ℕ) : ℝ) < lam * (l : ℝ) :=
      Nat.lt_ceil.mp (Nat.sub_lt (by omega) zero_lt_one)
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hlt
    have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    exact (by exact_mod_cast (by nlinarith : 2 * (c : ℝ) < (l : ℝ)) : 2 * c < l).le

private lemma ceil_le_of_le_one {lam : ℝ} (hlam1 : lam ≤ 1) (n : ℕ) :
    Nat.ceil (lam * (n : ℝ)) ≤ n :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg n) hlam1)

private lemma list_getElem_replicate_flatten {γ : Type*} (m : ℕ) (u : List γ) {i : ℕ}
    (hi : i < (List.replicate m u).flatten.length) :
    (List.replicate m u).flatten[i] =
      u[i % u.length]'(Nat.mod_lt i (Nat.pos_of_ne_zero fun h0 ↦ by
        simp [List.length_flatten, h0] at hi)) := by
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    have hcons : (List.replicate (m + 1) u).flatten = u ++ (List.replicate m u).flatten := by
      rw [List.replicate_succ, List.flatten_cons]
    by_cases hiu : i < u.length
    · simp only [hcons, List.getElem_append_left hiu, Nat.mod_eq_of_lt hiu]
    · have hi' : u.length ≤ i := Nat.le_of_not_lt hiu
      have hlen_sub : i - u.length < (List.replicate m u).flatten.length := by
        simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
          Nat.add_mul, Nat.one_mul] at hi ⊢; omega
      have hmod : (i - u.length) % u.length = i % u.length := by
        conv_rhs => rw [← Nat.sub_add_cancel hi', Nat.add_mod_right]
      simp only [hcons, List.getElem_append_right hi', ih hlen_sub, hmod]

private lemma card_wordSphereFinset_filter_prefix_le (α : Type*) [DecidableEq α] [Fintype α]
    {m l : ℕ} (hm : 1 ≤ m) (hml : m ≤ l) (P : List (α × Bool)) (hP : P.length = m) :
    ((wordSphereFinset α l).filter fun w ↦ P <+: w.toWord).card ≤
      (2 * Fintype.card α - 1) ^ (l - m) := by
  by_cases hred : FreeGroup.IsReduced P
  · set q := mk P
    have hq_word : q.toWord = P := by rw [toWord_mk, hred.reduce_eq]
    have hq_len : q.toWord.length = m := by rw [hq_word, hP]
    have hq_ne : q ≠ 1 := fun h1 ↦ by simp [h1] at hq_len; omega
    have heq : ((wordSphereFinset α l).filter fun w ↦ P <+: w.toWord) =
        (wordSphereFinset α (q.toWord.length + (l - m))).filter fun w ↦ q.toWord <+: w.toWord := by
      rw [show q.toWord.length + (l - m) = l by omega, hq_word]
    rw [heq, card_wordSphereFinset_filter_prefix α hq_ne (l - m)]
  · have hempty : ((wordSphereFinset α l).filter fun w ↦ P <+: w.toWord) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact fun w _ hpref ↦ hred (isReduced_toWord.infix hpref.isInfix)
    simp [hempty]

private lemma card_wordSphereFinset_filter_prefix_of_le (α : Type*) [DecidableEq α] [Fintype α]
    {x : FreeGroup α} (hx : x ≠ 1) {l : ℕ} (hl : x.toWord.length ≤ l) :
    ((wordSphereFinset α l).filter fun w ↦ x.toWord <+: w.toWord).card =
      (2 * Fintype.card α - 1) ^ (l - x.toWord.length) := by
  conv_lhs => rw [← show x.toWord.length + (l - x.toWord.length) = l by omega]
  exact card_wordSphereFinset_filter_prefix α hx (l - x.toWord.length)

private lemma geom_sum_le_two_mul_pow_nat {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), b ^ j ≤ 2 * b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hmul : 2 * b ^ n ≤ b ^ n * b := (Nat.mul_le_mul_right (b ^ n) hb).trans_eq (mul_comm _ _)
    omega

private lemma geom_sum_Icc_le_two_mul_pow_real {r : ℕ} (hr : 2 ≤ r) (a n : ℕ) :
    ∑ j ∈ Finset.Icc a n, (2 * (r : ℝ) - 1) ^ j ≤ 2 * (2 * (r : ℝ) - 1) ^ n := by
  have hcast : ((∑ j ∈ Finset.Icc a n, (2 * r - 1) ^ j : ℕ) : ℝ) ≤
      ((2 * (2 * r - 1) ^ n : ℕ) : ℝ) := by
    exact_mod_cast (Finset.sum_le_sum_of_subset fun j hj ↦
      Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega)).trans
      (geom_sum_le_two_mul_pow_nat (by omega) n)
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * r)] at hcast; exact hcast

private lemma rpow_intCast_le_rpow {b : ℝ} (hb : 1 ≤ b) {z : ℤ} {x : ℝ} (hz : (z : ℝ) ≤ x) :
    b ^ z ≤ b ^ x := by
  rw [← Real.rpow_intCast b z]; exact Real.rpow_le_rpow_of_exponent_le hb hz

private lemma frCount_cast_eq_rpow_sub {r c : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c) :
    (frCount r c : ℝ) = 2 * (r : ℝ) * (2 * (r : ℝ) - 1) ^ ((c : ℤ) - 1) := by
  have hc0 : c ≠ 0 := by omega
  rw [show frCount r c = 2 * r * (2 * r - 1) ^ (c - 1) by simp [frCount_def, hc0]]
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
  rw [← zpow_natCast, show ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 by omega]

private lemma sum_Icc_symm_le (l₁ l₂ : ℕ) {f : ℕ → ℕ → ℕ}
    (hf : ∀ j₁ j₂, f j₁ j₂ = f j₂ j₁) :
    ∑ j₁ ∈ Finset.Icc l₁ l₂, ∑ j₂ ∈ Finset.Icc l₁ l₂, f j₁ j₂ ≤
      2 * ∑ j₁ ∈ Finset.Icc l₁ l₂, ∑ j₂ ∈ Finset.Icc j₁ l₂, f j₁ j₂ := by
  have hsplit : ∀ j₁ ∈ Finset.Icc l₁ l₂,
      ∑ j₂ ∈ Finset.Icc l₁ l₂, f j₁ j₂ ≤
        (∑ j₂ ∈ Finset.Icc j₁ l₂, f j₁ j₂) + ∑ j₂ ∈ Finset.Icc l₁ j₁, f j₁ j₂ := by
    intro j₁ hj₁
    have hsub : Finset.Icc l₁ l₂ ⊆ Finset.Icc j₁ l₂ ∪ Finset.Icc l₁ j₁ := fun j₂ hj₂ ↦ by
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
      rw [Finset.mem_Icc] at hj₁ hj₂
      rcases le_total j₁ j₂ with h | h
      · exact Or.inl ⟨h, hj₂.2⟩
      · exact Or.inr ⟨hj₂.1, h⟩
    have hunion := Finset.sum_union_inter (f := f j₁)
      (s₁ := Finset.Icc j₁ l₂) (s₂ := Finset.Icc l₁ j₁)
    exact (Finset.sum_le_sum_of_subset hsub).trans (by omega)
  have hswap : (∑ j₁ ∈ Finset.Icc l₁ l₂, ∑ j₂ ∈ Finset.Icc l₁ j₁, f j₁ j₂) =
      ∑ j₂ ∈ Finset.Icc l₁ l₂, ∑ j₁ ∈ Finset.Icc j₂ l₂, f j₂ j₁ := by
    have hid1 : ∀ j₁ ∈ Finset.Icc l₁ l₂, (∑ j₂ ∈ Finset.Icc l₁ j₁, f j₁ j₂) =
        ∑ j₂ ∈ Finset.Icc l₁ l₂, if j₂ ≤ j₁ then f j₁ j₂ else 0 := fun j₁ hj₁ ↦ by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j₂; simp only [Finset.mem_filter, Finset.mem_Icc]
      have := (Finset.mem_Icc.mp hj₁).2; omega
    have hid2 : ∀ j₂ ∈ Finset.Icc l₁ l₂, (∑ j₁ ∈ Finset.Icc j₂ l₂, f j₂ j₁) =
        ∑ j₁ ∈ Finset.Icc l₁ l₂, if j₂ ≤ j₁ then f j₂ j₁ else 0 := fun j₂ hj₂ ↦ by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j₁; simp only [Finset.mem_filter, Finset.mem_Icc]
      have := (Finset.mem_Icc.mp hj₂).1; omega
    rw [Finset.sum_congr rfl hid1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
    rw [hid2 j₂ hj₂]; exact Finset.sum_congr rfl fun j₁ _ ↦ by split_ifs <;> simp [hf]
  exact ((Finset.sum_le_sum hsplit).trans_eq Finset.sum_add_distrib).trans_eq
    (by rw [hswap, two_mul])

end Helpers

section NC1UpperBound

/-- Repaired upper bound (`lem:accurate-approximation-of-NC1`) on the number of cyclically
reduced words of length `l` over an alphabet of size `r` satisfying `HasSelfOverlap` with
parameter `lam`. Fixes the Case 2 multiplier from `(l - 2 * c - 2)` to `(l - 2 * c - 1 : ℕ)`. -/
noncomputable def nc1UpperBound (r : ℕ) (lam : ℝ) (l : ℕ) : ℝ :=
  let c : ℕ := Nat.ceil (lam * (l : ℝ))
  2 * (l : ℝ) * ((l - 2 * c - 1 : ℕ) : ℝ) * (frCount r c : ℝ) *
      (2 * (r : ℝ) - 1) ^ ((l : ℤ) - 2 * (c : ℤ)) +
    ∑ k ∈ Finset.Icc 1 c,
      (l : ℝ) * (crCount r k : ℝ) * (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - (k : ℤ))

/-- Definitional unfolding of `Papers.arxiv_2002_07356.nc1UpperBound`. -/
lemma nc1UpperBound_def (r : ℕ) (lam : ℝ) (l : ℕ) :
    nc1UpperBound r lam l =
      let c : ℕ := Nat.ceil (lam * (l : ℝ))
      2 * (l : ℝ) * ((l - 2 * c - 1 : ℕ) : ℝ) * (frCount r c : ℝ) *
          (2 * (r : ℝ) - 1) ^ ((l : ℤ) - 2 * (c : ℤ)) +
        ∑ k ∈ Finset.Icc 1 c,
          (l : ℝ) * (crCount r k : ℝ) * (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - (k : ℤ)) :=
  rfl

/-- At length `0`, `nc1UpperBound r lam 0 = 0`. -/
@[simp, grind =]
lemma nc1UpperBound_zero (r : ℕ) (lam : ℝ) : nc1UpperBound r lam 0 = 0 := by
  simp [nc1UpperBound_def]

/-- At length `1`, for `0 < lam ≤ 1` and `1 ≤ r`,
`nc1UpperBound r lam 1 = 2 * r / (2 * r - 1)`. -/
lemma nc1UpperBound_one {r : ℕ} (hr : 1 ≤ r) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    nc1UpperBound r lam 1 = 2 * (r : ℝ) / (2 * (r : ℝ) - 1) := by
  have hc : Nat.ceil (lam * ((1 : ℕ) : ℝ)) = 1 :=
    le_antisymm (ceil_le_of_le_one hlam1 1) (one_le_ceil_of_pos hlam0 le_rfl)
  rw [nc1UpperBound_def]; dsimp only
  rw [hc, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton, crCount_one hr]
  norm_num [zpow_neg_one, div_eq_mul_inv]

/-- For `1 ≤ r`, `nc1UpperBound r lam l` is nonnegative for every `lam : ℝ` and `l : ℕ`. -/
theorem nc1UpperBound_nonneg {r : ℕ} (hr : 1 ≤ r) (lam : ℝ) (l : ℕ) :
    0 ≤ nc1UpperBound r lam l := by
  have hb : (0 : ℝ) ≤ 2 * (r : ℝ) - 1 := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  rw [nc1UpperBound_def]
  exact add_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity)

private lemma not_take_eq_invRev_rotate_of_forbidden {α : Type*} {L : List (α × Bool)}
    (hcr : IsCyclicallyReduced L) {l c δ' : ℕ} (hl : L.length = l)
    (hc : 1 ≤ c) (h2c : 2 * c ≤ l) (hδ' : δ' < l)
    (hrot : (L.rotate δ').take c = invRev (L.take c)) :
    c + 1 ≤ δ' ∧ δ' ≤ l - c - 1 := by
  have hl_pos : 0 < l := by omega
  have hget_inv : ∀ i (hi : i < c),
      L[(i + δ') % l]'(by rw [hl]; exact Nat.mod_lt _ hl_pos) =
        ((L[c - 1 - i]'(by omega)).1, !(L[c - 1 - i]'(by omega)).2) := by
    intro i hi
    have h1 : ((L.rotate δ').take c)[i]'(by simp [hl]; omega) =
        (invRev (L.take c))[i]'(by simp [invRev_length, hl]; omega) := by congr 1
    rw [List.getElem_take, List.getElem_rotate] at h1
    simp only [invRev, List.getElem_map, List.getElem_reverse, List.length_map, List.length_take,
      hl, Nat.min_eq_left (by omega : c ≤ l), List.getElem_take] at h1
    simpa only [hl] using h1
  have hsub_inv : ∀ {S : List (α × Bool)} (hS_ne : S ≠ []) (hS_red : FreeGroup.IsReduced S),
      (∀ j (hj : j < S.length),
        S[j] = ((S[S.length - 1 - j]'(by omega)).1, !(S[S.length - 1 - j]'(by omega)).2)) →
      False := by
    intro S hS_ne hS_red hS_eq
    refine hS_red.invRev_ne_self hS_ne (List.ext_getElem (by rw [invRev_length]) fun j _ hj2 ↦ ?_)
    simp only [invRev, List.getElem_map, List.getElem_reverse, List.length_map]
    exact (hS_eq j hj2).symm
  by_cases hlt_c : δ' < c
  · let S := (L.drop δ').take (c - δ')
    have hS_len : S.length = c - δ' := by
      simp only [S, List.length_take, List.length_drop, hl]; omega
    refine False.elim (hsub_inv (List.ne_nil_of_length_pos (by rw [hS_len]; omega))
      (hcr.isReduced.infix ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix))
      fun j hj ↦ ?_)
    rw [hS_len] at hj
    simp only [S, List.getElem_take, List.getElem_drop, hS_len]
    have hid := hget_inv j (by omega)
    simp only [Nat.mod_eq_of_lt (by omega : j + δ' < l)] at hid
    have hid' : L[δ' + j]'(by rw [hl]; omega) =
        ((L[c - 1 - j]'(by omega)).1, !(L[c - 1 - j]'(by omega)).2) := by
      simpa only [Nat.add_comm j δ'] using hid
    simpa only [show δ' + (c - δ' - 1 - j) = c - 1 - j by omega] using hid'
  · by_cases heq_c : δ' = c
    · have hid := hget_inv 0 hc
      simp only [heq_c, zero_add, Nat.mod_eq_of_lt (by omega : c < l), Nat.sub_zero] at hid
      have hadj : (L[c - 1]'(by omega)).1 = (L[c]'(by omega)).1 →
          (L[c - 1]'(by omega)).2 = (L[c]'(by omega)).2 := by
        simpa only [show c - 1 + 1 = c by omega] using
          (List.isChain_iff_getElem.mp hcr.isReduced) (c - 1) (by omega)
      rw [hid] at hadj
      cases hb : (L[c - 1]'(by omega)).2 <;> simp [hb] at hadj
    · by_cases hgt_lc : l - c < δ'
      · obtain ⟨k, hk_eq⟩ : ∃ k, δ' + k = l := ⟨l - δ', by omega⟩
        let S := L.take (c - k)
        have hS_len : S.length = c - k := List.length_take_of_le (by omega)
        refine False.elim (hsub_inv (List.ne_nil_of_length_pos (by rw [hS_len]; omega))
          (hcr.isReduced.infix (List.take_prefix _ _).isInfix) fun m hm ↦ ?_)
        rw [hS_len] at hm
        simp only [S, List.getElem_take, hS_len]
        have hid := hget_inv (k + m) (by omega)
        have hmod : (k + m + δ') % l = m := by
          rw [show k + m + δ' = l + m by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod, show c - 1 - (k + m) = c - k - 1 - m by omega] at hid
        exact hid
      · by_cases heq_lc : δ' = l - c
        · have hid := hget_inv (c - 1) (by omega)
          have hmod : (c - 1 + δ') % l = l - 1 := by
            rw [heq_lc, show c - 1 + (l - c) = l - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          simp only [hmod, show c - 1 - (c - 1) = 0 by omega] at hid
          have hne_L : L ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hlast : L.getLast? = some (L[l - 1]'(by rw [hl]; omega)) := by
            rw [List.getLast?_eq_some_getLast hne_L, List.getLast_eq_getElem]; simp only [hl]
          have hhead : L.head? = some (L[0]'(by rw [hl]; omega)) := by
            rw [List.head?_eq_some_head hne_L, ← List.getElem_zero]
          have hbad := hcr.2 _ hlast _ hhead
          rw [hid] at hbad
          cases hb : (L[0]'(by rw [hl]; omega)).2 <;> simp [hb] at hbad
        · omega

private lemma nc1_case1_membership {α : Type*} [DecidableEq α] {w : FreeGroup α}
    (hw_cr : IsCyclicallyReduced w.toWord) {l c d k : ℕ} (hl : w.toWord.length = l)
    (hc : 1 ≤ c) (h2c : 2 * c ≤ l) (hd : d < l) (hk1 : 1 ≤ k) (hkc : k ≤ c)
    (hlcp : c ≤ lcp (cyclicRotate w d) (cyclicRotate (cyclicRotate w d) k)) :
    let u := cyclicRotate w d
    let p := mk (u.toWord.take k)
    IsCyclicallyReduced p.toWord ∧ p.toWord.length = k ∧
      ((List.replicate (c + k) p.toWord).flatten.take (c + k)) <+: u.toWord := by
  intro u p
  have hu_cr : IsCyclicallyReduced u.toWord := hw_cr.isCyclicallyReduced_cyclicRotate d
  have hu_len : u.toWord.length = l := by rw [hw_cr.length_toWord_cyclicRotate d, hl]
  have htake_c : u.toWord.take c = (u.toWord.rotate k).take c := by
    have ht := (le_lcp_iff.mp hlcp).2.2; rwa [hu_cr.toWord_cyclicRotate] at ht
  have hget_c : ∀ i (hi : i < c), u.toWord[i]'(by omega) = u.toWord[i + k]'(by omega) := by
    intro i hi
    have h1 : (u.toWord.take c)[i]'(by simp [hu_len]; omega) =
        ((u.toWord.rotate k).take c)[i]'(by simp [hu_len]; omega) := by congr 1
    simp only [List.getElem_take, List.getElem_rotate, hu_len] at h1
    simpa only [Nat.mod_eq_of_lt (by omega : i + k < l)] using h1
  have hp_red : FreeGroup.IsReduced (u.toWord.take k) :=
    hu_cr.isReduced.infix (List.take_prefix _ _).isInfix
  have hp_word : p.toWord = u.toWord.take k := by rw [toWord_mk, hp_red.reduce_eq]
  have hp_len : p.toWord.length = k := by rw [hp_word, List.length_take_of_le (by omega)]
  have htake_k_len : (u.toWord.take k).length = k := List.length_take_of_le (by omega)
  have hp_cr : IsCyclicallyReduced p.toWord := by
    rw [hp_word]
    refine isCyclicallyReduced_iff.mpr ⟨hp_red, fun a ha b hb hab ↦ ?_⟩
    have hlen_pos : 0 < (u.toWord.take k).length := by omega
    have htake_ne : u.toWord.take k ≠ [] := List.ne_nil_of_length_pos hlen_pos
    have hlast : (u.toWord.take k).getLast? = some (u.toWord[k - 1]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast htake_ne, List.getLast_eq_getElem, List.getElem_take]
      simp only [htake_k_len]
    have hhead : (u.toWord.take k).head? = some (u.toWord[0]'(by omega)) := by
      rw [List.head?_eq_some_head htake_ne, ← List.getElem_zero (h := hlen_pos), List.getElem_take]
    rw [hlast, Option.mem_some_iff] at ha; rw [hhead, Option.mem_some_iff] at hb; subst ha hb
    have h0k := hget_c 0 hc; simp only [zero_add] at h0k
    have hadj : (u.toWord[k - 1]'(by omega)).1 = (u.toWord[0]'(by omega)).1 →
        (u.toWord[k - 1]'(by omega)).2 = (u.toWord[0]'(by omega)).2 := by
      simpa only [show k - 1 + 1 = k by omega, ← h0k] using
        (List.isChain_iff_getElem.mp hu_cr.isReduced) (k - 1) (by omega)
    exact hadj hab
  have hper : (u.toWord.take (c + k)).HasWordPeriod k := by
    rw [List.hasWordPeriod_iff]
    intro i hi
    rw [List.length_take_of_le (by omega)] at hi
    rw [List.getElem_take, List.getElem_take]
    exact (hget_c i (by omega)).symm
  have hrep_len : c + k ≤ (List.replicate (c + k) p.toWord).flatten.length := by
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, hp_len]
    exact Nat.le_mul_of_pos_right _ hk1
  have hrep_eq : ((List.replicate (c + k) p.toWord).flatten.take (c + k)) =
      u.toWord.take (c + k) := by
    refine List.ext_getElem (by
      rw [List.length_take_of_le hrep_len, List.length_take_of_le (by omega)]) fun j _ hj2 ↦ ?_
    rw [List.length_take_of_le (by omega)] at hj2
    rw [List.getElem_take, list_getElem_replicate_flatten (c + k) p.toWord
      (lt_of_lt_of_le hj2 hrep_len)]
    have hmod_eq := hper.getElem_eq_getElem_mod hk1 j
      (by rw [List.length_take_of_le (by omega)]; exact hj2)
    rw [List.getElem_take, List.getElem_take] at hmod_eq
    rw [List.getElem_take, hmod_eq]
    simp only [hp_word, htake_k_len, List.getElem_take]
  exact ⟨hp_cr, hp_len, hrep_eq ▸ List.take_prefix (c + k) u.toWord⟩

/-- Exact `ℕ` upper bound (`lem:accurate-approximation-of-NC1`, with the Case 2 multiplier
repaired to `l - 2 * c - 1`) on `nc1Count α lam l` for `2 ≤ l`, `1 ≤ Fintype.card α`, and
`0 < lam ≤ 1 / 6`. -/
theorem nc1Count_le (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 1 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 6)
    {l : ℕ} (hl : 2 ≤ l) :
    let c := Nat.ceil (lam * (l : ℝ))
    nc1Count α lam l ≤
      2 * l * (l - 2 * c - 1) * frCount (Fintype.card α) c *
          (2 * Fintype.card α - 1) ^ (l - 2 * c) +
        ∑ k ∈ Finset.Icc 1 c,
          l * crCount (Fintype.card α) k * (2 * Fintype.card α - 1) ^ (l - c - k) := by
  classical
  set r := Fintype.card α
  set c := Nat.ceil (lam * (l : ℝ))
  have hc1 : 1 ≤ c := one_le_ceil_of_pos hlam0 (by omega)
  have h2c : 2 * c ≤ l := two_mul_ceil_le_of_le_one_sixth hlam1 hl
  let repPrefix : FreeGroup α → ℕ → List (α × Bool) := fun p m ↦
    (List.replicate m p.toWord).flatten.take m
  let S₁ := (Finset.Icc 1 c).sigma fun k ↦
    (Finset.univ : Finset (Fin l)) ×ˢ
      ((cycWordSphereFinset α k).sigma fun p ↦
        (wordSphereFinset α l).filter fun u ↦ repPrefix p (c + k) <+: u.toWord)
  let S₂ := (Finset.univ : Finset (Fin l)) ×ˢ
    ((Finset.univ : Finset Bool).sigma fun dir ↦
      (Finset.Icc 1 (l - 2 * c - 1)).sigma fun a_len ↦
        (wordSphereFinset α c).sigma fun x ↦
          ((wordSphereFinset α (c + a_len)).filter fun z₁ ↦ x.toWord <+: z₁.toWord).sigma fun z₁ ↦
            (wordSphereFinset α l).filter fun u ↦
              z₁.toWord ++ (if dir then x else x⁻¹).toWord <+: u.toWord)
  let f₁ : (Σ _ : ℕ, Fin l × Σ _ : FreeGroup α, FreeGroup α) → FreeGroup α :=
    fun s ↦ cyclicRotate s.2.2.2 (l - s.2.1.1)
  let f₂ : (Fin l × Σ _ : Bool, Σ _ : ℕ, Σ _ : FreeGroup α, Σ _ : FreeGroup α, FreeGroup α) →
      FreeGroup α :=
    fun s ↦ cyclicRotate s.2.2.2.2.2 (l - s.1.1)
  have hsub : nc1Finset α lam l ⊆ S₁.image f₁ ∪ S₂.image f₂ := by
    intro w hw
    rw [mem_nc1Finset_iff, mem_cycWordSphereFinset_iff] at hw
    obtain ⟨⟨hw_len, hw_cr⟩, hself⟩ := hw
    have hw1 : w ≠ 1 := fun h1 ↦ by simp [h1] at hw_len; omega
    have hcase2 : ∀ {d : ℕ} {dir : Bool} {a_len : ℕ},
        d < l → 1 ≤ a_len → a_len ≤ l - 2 * c - 1 →
        let u := cyclicRotate w d
        (u.toWord.take (c + a_len) ++
          (if dir then mk (u.toWord.take c) else (mk (u.toWord.take c))⁻¹).toWord) <+: u.toWord →
        w ∈ S₂.image f₂ := by
      intro d dir a_len hd ha1 ha_le u hpref
      have hu_cr := hw_cr.isCyclicallyReduced_cyclicRotate d
      have hu_len : u.toWord.length = l := by rw [hw_cr.length_toWord_cyclicRotate d, hw_len]
      set x := mk (u.toWord.take c); set z₁ := mk (u.toWord.take (c + a_len))
      have hx_word : x.toWord = u.toWord.take c := by
        rw [toWord_mk, (hu_cr.isReduced.infix (List.take_prefix _ _).isInfix).reduce_eq]
      have hz₁_word : z₁.toWord = u.toWord.take (c + a_len) := by
        rw [toWord_mk, (hu_cr.isReduced.infix (List.take_prefix _ _).isInfix).reduce_eq]
      have hxz : x.toWord <+: z₁.toWord := by
        rw [hx_word, hz₁_word, List.prefix_iff_eq_take, List.length_take_of_le (by omega),
          List.take_take, Nat.min_eq_left (by omega)]
      refine Finset.mem_image.mpr ⟨(⟨d, hd⟩, ⟨dir, ⟨a_len, ⟨x, ⟨z₁, u⟩⟩⟩⟩),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ha_le⟩, Finset.mem_sigma.mpr
            ⟨(mem_wordSphereFinset_iff α).mpr (by rw [hx_word, List.length_take_of_le (by omega)]),
             Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨(mem_wordSphereFinset_iff α).mpr
               (by rw [hz₁_word, List.length_take_of_le (by omega)]), hxz⟩,
              Finset.mem_filter.mpr ⟨(mem_wordSphereFinset_iff α).mpr hu_len,
                by simpa only [hz₁_word] using hpref⟩⟩⟩⟩⟩⟩, ?_⟩
      dsimp only [f₂, u]
      rw [hw_cr.cyclicRotate_cyclicRotate, show d + (l - d) = l by omega, ← hw_len,
        cyclicRotate_length]
    rcases (hasSelfOverlap_iff_lcp hlam0 hw_cr hw1).mp hself with
      ⟨d₁, d₂, hd₁, hd₂, hlcp⟩ | ⟨d₁, hd₁, d₂, hd₂, hlcp⟩
    · rw [hw_len] at hd₂
      have hlcp_c : c ≤ lcp (cyclicRotate w d₁) (cyclicRotate w d₂) :=
        Nat.ceil_le.mpr (by rwa [← hw_len])
      set δ₂ := d₂ - d₁
      obtain ⟨d, δ, hd, hδ_pos, h2δ, hlcp_δ⟩ :
          ∃ d δ : ℕ, d < l ∧ 1 ≤ δ ∧ 2 * δ ≤ l ∧
            c ≤ lcp (cyclicRotate w d) (cyclicRotate (cyclicRotate w d) δ) := by
        by_cases hle : 2 * δ₂ ≤ l
        · exact ⟨d₁, δ₂, hd₁.trans hd₂, by omega, hle,
            by rwa [hw_cr.cyclicRotate_cyclicRotate, show d₁ + δ₂ = d₂ by omega]⟩
        · refine ⟨d₂, l - δ₂, hd₂, by omega, by omega, ?_⟩
          rw [hw_cr.cyclicRotate_cyclicRotate, show d₂ + (l - δ₂) = l + d₁ by omega, ← hw_len,
            ← cyclicRotate_mod w (w.toWord.length + d₁), Nat.add_mod_left, cyclicRotate_mod,
            lcp_comm]
          exact hlcp_c
      by_cases hδ_le : δ ≤ c
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
        have hinfo := nc1_case1_membership hw_cr hw_len hc1 h2c hd hδ_pos hδ_le hlcp_δ
        set u := cyclicRotate w d; set p := mk (u.toWord.take δ)
        have hu_len : u.toWord.length = l := by rw [hw_cr.length_toWord_cyclicRotate d, hw_len]
        refine ⟨⟨δ, (⟨d, hd⟩, ⟨p, u⟩)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hδ_pos, hδ_le⟩,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_sigma.mpr
            ⟨(mem_cycWordSphereFinset_iff α).mpr ⟨hinfo.2.1, hinfo.1⟩,
             Finset.mem_filter.mpr ⟨(mem_wordSphereFinset_iff α).mpr hu_len, hinfo.2.2⟩⟩⟩⟩, ?_⟩
        dsimp only [f₁, u]
        rw [hw_cr.cyclicRotate_cyclicRotate, show d + (l - d) = l by omega, ← hw_len,
          cyclicRotate_length]
      · refine Finset.mem_union_right _ ?_
        set a_len := δ - c; set u := cyclicRotate w d
        have hu_cr := hw_cr.isCyclicallyReduced_cyclicRotate d
        have hu_len : u.toWord.length = l := by rw [hw_cr.length_toWord_cyclicRotate d, hw_len]
        have htake_c : u.toWord.take c = (u.toWord.rotate δ).take c := by
          have ht := (le_lcp_iff.mp hlcp_δ).2.2; rwa [hu_cr.toWord_cyclicRotate] at ht
        have hrot_take : (u.toWord.rotate δ).take c = (u.toWord.drop δ).take c := by
          rw [List.rotate_eq_drop_append_take (by omega : δ ≤ u.toWord.length),
            List.take_append_of_le_length (by rw [List.length_drop, hu_len]; omega)]
        have hpref : (u.toWord.take (c + a_len) ++
            (mk (u.toWord.take c)).toWord) <+: u.toWord := by
          rw [toWord_mk, (hu_cr.isReduced.infix (List.take_prefix _ _).isInfix).reduce_eq,
            show c + a_len = δ by omega, htake_c, hrot_take, ← List.take_add]
          exact List.take_prefix (δ + c) u.toWord
        exact hcase2 (d := d) (dir := true) hd (by omega) (by omega) hpref
    · refine Finset.mem_union_right _ ?_
      rw [hw_len] at hd₁ hd₂
      have hlcp_c : c ≤ lcp (cyclicRotate w d₁) (cyclicRotate w d₂)⁻¹ :=
        Nat.ceil_le.mpr (by rwa [← hw_len])
      set u := cyclicRotate w d₁
      have hu_cr := hw_cr.isCyclicallyReduced_cyclicRotate d₁
      have hu_len : u.toWord.length = l := by rw [hw_cr.length_toWord_cyclicRotate d₁, hw_len]
      set δ := (d₂ + l - d₁) % l
      have hrot_d₂ : cyclicRotate w d₂ = cyclicRotate u δ := by
        dsimp only [u]
        rw [hw_cr.cyclicRotate_cyclicRotate, ← cyclicRotate_mod w (d₁ + δ), hw_len,
          Nat.add_mod_mod, show d₁ + (d₂ + l - d₁) = l + d₂ by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt hd₂]
      set δ' := (δ + l - c) % l
      have hδ'_lt : δ' < l := Nat.mod_lt _ (by omega)
      have hrot_δ' : u.toWord.rotate δ' =
          (u.toWord.rotate δ).drop (l - c) ++ (u.toWord.rotate δ).take (l - c) := by
        have hmod_eq : δ' = (δ + (l - c)) % u.toWord.length := by
          rw [hu_len]; dsimp only [δ']; congr 1; omega
        rw [hmod_eq, List.rotate_mod, ← List.rotate_rotate,
          List.rotate_eq_drop_append_take (by rw [List.length_rotate, hu_len]; omega)]
      have htake_δ' : (u.toWord.rotate δ').take c = (u.toWord.rotate δ).drop (l - c) := by
        rw [hrot_δ', List.take_left' (by rw [List.length_drop, List.length_rotate, hu_len]; omega)]
      have hinv_take : invRev (u.toWord.take c) = (u.toWord.rotate δ').take c := by
        have ht := (le_lcp_iff.mp hlcp_c).2.2
        rw [hrot_d₂, toWord_inv, hu_cr.toWord_cyclicRotate] at ht
        have hdrop : (invRev (u.toWord.rotate δ)).take c =
            invRev ((u.toWord.rotate δ).drop (l - c)) := by
          simp only [invRev, List.take_reverse, List.map_drop, List.length_map, List.length_rotate,
            hu_len]
        rw [ht, hdrop, ← htake_δ', invRev_invRev]
      have hbounds :=
        not_take_eq_invRev_rotate_of_forbidden hu_cr hu_len hc1 h2c hδ'_lt hinv_take.symm
      set a_len := δ' - c
      have hrot_drop : (u.toWord.rotate δ').take c = (u.toWord.drop δ').take c := by
        rw [List.rotate_eq_drop_append_take (by rw [hu_len]; omega),
          List.take_append_of_le_length (by rw [List.length_drop, hu_len]; omega)]
      have hpref : (u.toWord.take (c + a_len) ++
          (mk (u.toWord.take c))⁻¹.toWord) <+: u.toWord := by
        rw [toWord_inv, toWord_mk,
          (hu_cr.isReduced.infix (List.take_prefix _ _).isInfix).reduce_eq,
          hinv_take, hrot_drop, show c + a_len = δ' by omega, ← List.take_add]
        exact List.take_prefix (δ' + c) u.toWord
      exact hcase2 (d := d₁) (dir := false) hd₁ (by omega) (by omega) hpref
  have hS₁_le : S₁.card ≤ ∑ k ∈ Finset.Icc 1 c, l * crCount r k * (2 * r - 1) ^ (l - c - k) := by
    rw [Finset.card_sigma]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_sigma]
    refine (Nat.mul_le_mul_left l (Finset.sum_le_sum fun p hp ↦ ?_)).trans_eq (by
      rw [Finset.sum_const, smul_eq_mul, card_cycWordSphereFinset_eq_crCount α hr k, mul_assoc])
    have hp_len : p.toWord.length = k := ((mem_cycWordSphereFinset_iff α).mp hp).1
    have hrep_len : (repPrefix p (c + k)).length = c + k := by
      rw [List.length_take_of_le]
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, hp_len]
      exact Nat.le_mul_of_pos_right _ hk.1
    simpa only [show l - (c + k) = l - c - k by omega] using
      card_wordSphereFinset_filter_prefix_le α (m := c + k) (l := l) (by omega) (by omega)
        (repPrefix p (c + k)) hrep_len
  have hS₂_le : S₂.card ≤ 2 * l * (l - 2 * c - 1) * frCount r c * (2 * r - 1) ^ (l - 2 * c) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_sigma]
    refine (Nat.mul_le_mul_left l (Finset.sum_le_card_nsmul Finset.univ _
      ((l - 2 * c - 1) * frCount r c * (2 * r - 1) ^ (l - 2 * c)) fun dir _ ↦ ?_)).trans_eq
      (by rw [Finset.card_univ, Fintype.card_bool, smul_eq_mul]; ring)
    rw [Finset.card_sigma]
    refine (Finset.sum_le_card_nsmul (Finset.Icc 1 (l - 2 * c - 1)) _
      (frCount r c * (2 * r - 1) ^ (l - 2 * c)) fun a_len ha ↦ ?_).trans_eq
      (by rw [Nat.card_Icc, smul_eq_mul, show l - 2 * c - 1 + 1 - 1 = l - 2 * c - 1 by omega,
        mul_assoc])
    rw [Finset.mem_Icc] at ha; rw [Finset.card_sigma]
    refine (Finset.sum_le_card_nsmul (wordSphereFinset α c) _
      ((2 * r - 1) ^ (l - 2 * c)) fun x hx ↦ ?_).trans_eq
      (by rw [smul_eq_mul, card_wordSphereFinset_eq_frCount])
    rw [mem_wordSphereFinset_iff] at hx
    have hx1 : x ≠ 1 := fun h1 ↦ by simp [h1] at hx; omega
    rw [Finset.card_sigma]
    refine (Finset.sum_le_card_nsmul _ _ ((2 * r - 1) ^ (l - (2 * c + a_len)))
      fun z₁ hz₁ ↦ ?_).trans_eq (by
        rw [smul_eq_mul, card_wordSphereFinset_filter_prefix_of_le α hx1 (by omega), hx,
          show c + a_len - c = a_len by omega, ← pow_add,
          show a_len + (l - (2 * c + a_len)) = l - 2 * c by omega])
    have hz₁_len : z₁.toWord.length = c + a_len :=
      (mem_wordSphereFinset_iff α).mp (Finset.filter_subset _ _ hz₁)
    have hy_len : (if dir then x else x⁻¹).toWord.length = c := by cases dir <;> simp [hx]
    exact card_wordSphereFinset_filter_prefix_le α (by omega) (by omega) _
      (by rw [List.length_append, hz₁_len, hy_len]; omega)
  rw [nc1Count_def]
  calc
    (nc1Finset α lam l).card ≤ (S₁.image f₁ ∪ S₂.image f₂).card := Finset.card_le_card hsub
    _ ≤ (S₁.image f₁).card + (S₂.image f₂).card := Finset.card_union_le _ _
    _ ≤ S₁.card + S₂.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ _ := by rw [add_comm]; exact Nat.add_le_add hS₂_le hS₁_le

/-- Real-valued single-relator failure bound (`lem:accurate-approximation-of-NC1`) valid for all
lengths `l : ℕ`, `2 ≤ Fintype.card α`, and `0 < lam ≤ 1 / 6`. -/
theorem nc1Count_cast_le (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 6) (l : ℕ) :
    (nc1Count α lam l : ℝ) ≤ nc1UpperBound (Fintype.card α) lam l := by
  rcases Nat.lt_or_ge l 2 with hl2 | hl2
  · rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
    · simp
    · rw [nc1Count_one, Nat.cast_zero]; exact nc1UpperBound_nonneg (by omega) lam 1
  · have hcast : (nc1Count α lam l : ℝ) ≤
        ((2 * l * (l - 2 * Nat.ceil (lam * (l : ℝ)) - 1) *
            frCount (Fintype.card α) (Nat.ceil (lam * (l : ℝ))) *
            (2 * Fintype.card α - 1) ^ (l - 2 * Nat.ceil (lam * (l : ℝ))) +
          ∑ k ∈ Finset.Icc 1 (Nat.ceil (lam * (l : ℝ))),
            l * crCount (Fintype.card α) k *
              (2 * Fintype.card α - 1) ^ (l - Nat.ceil (lam * (l : ℝ)) - k) : ℕ) : ℝ) := by
      exact_mod_cast nc1Count_le α (by omega) hlam0 hlam1 hl2
    set c := Nat.ceil (lam * (l : ℝ))
    have h2c : 2 * c ≤ l := two_mul_ceil_le_of_le_one_sixth hlam1 hl2
    refine hcast.trans_eq ?_
    rw [nc1UpperBound_def]; dsimp only
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * Fintype.card α)]
    congr 1
    · rw [← zpow_natCast, show ((l - 2 * c : ℕ) : ℤ) = (l : ℤ) - 2 * (c : ℤ) by omega]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [← zpow_natCast, show ((l - c - k : ℕ) : ℤ) = (l : ℤ) - (c : ℤ) - (k : ℤ) by omega]

end NC1UpperBound

section Erratum1Witnesses

/-- Erratum 1 negative witness: at `Fin 2`, `lam = 1 / 6`, `l = 3`, the printed Case 2 multiplier
`3 - 2 * 1 - 2 = -1` makes the printed bound evaluate to `-36 < 0 ≤ nc1Count (Fin 2) (1 / 6) 3`. -/
theorem erratum_nc1_printed_neg_witness :
    let c := Nat.ceil ((1 / 6 : ℝ) * 3)
    let printed : ℝ :=
      2 * (3 : ℝ) * ((3 : ℝ) - 2 * (c : ℝ) - 2) *
          (frCount (Fintype.card (Fin 2)) c : ℝ) *
          (2 * (Fintype.card (Fin 2) : ℝ) - 1) ^ ((3 : ℤ) - 2 * (c : ℤ)) +
        ∑ k ∈ Finset.Icc 1 c,
          (3 : ℝ) * (crCount (Fintype.card (Fin 2)) k : ℝ) *
            (2 * (Fintype.card (Fin 2) : ℝ) - 1) ^ ((3 : ℤ) - (c : ℤ) - (k : ℤ))
    printed = -36 ∧ printed < (nc1Count (Fin 2) (1 / 6) 3 : ℝ) := by
  have hc : Nat.ceil ((1 / 6 : ℝ) * 3) = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by norm_num)) (Nat.ceil_pos.mpr (by norm_num))
  have hfr : frCount (Fintype.card (Fin 2)) 1 = 4 := by
    rw [Fintype.card_fin, frCount_succ]; norm_num
  have hcr : crCount (Fintype.card (Fin 2)) 1 = 4 := by
    rw [Fintype.card_fin, crCount_one (by decide)]
  dsimp only
  rw [hc, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton, hfr, hcr, Fintype.card_fin]
  have hprint : 2 * (3 : ℝ) * ((3 : ℝ) - 2 * ((1 : ℕ) : ℝ) - 2) * ((4 : ℕ) : ℝ) *
        (2 * ((2 : ℕ) : ℝ) - 1) ^ ((3 : ℤ) - 2 * ((1 : ℕ) : ℤ)) +
      (3 : ℝ) * ((4 : ℕ) : ℝ) *
        (2 * ((2 : ℕ) : ℝ) - 1) ^ ((3 : ℤ) - ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = -36 := by
    norm_num
  have hnn : (0 : ℝ) ≤ (nc1Count (Fin 2) (1 / 6) 3 : ℝ) := Nat.cast_nonneg _
  exact ⟨hprint, by linarith⟩

/-- Erratum 1 off-by-one witness in the regime `2 * c + 2 ≤ l`: at `Fin 3`, `lam = 1 / 6`, `l = 4`,
every cyclically reduced word of length `4` over `Fin 3` repeats a generator by pigeonhole and
hence satisfies `HasSelfOverlap (1 / 6)`, giving `nc1Count (Fin 3) (1 / 6) 4 = 630 > 600` (while
the printed RHS evaluates to `600`). -/
theorem erratum_nc1_off_by_one_witness :
    let c := Nat.ceil ((1 / 6 : ℝ) * 4)
    let printed : ℝ :=
      2 * (4 : ℝ) * ((4 : ℝ) - 2 * (c : ℝ) - 2) *
          (frCount (Fintype.card (Fin 3)) c : ℝ) *
          (2 * (Fintype.card (Fin 3) : ℝ) - 1) ^ ((4 : ℤ) - 2 * (c : ℤ)) +
        ∑ k ∈ Finset.Icc 1 c,
          (4 : ℝ) * (crCount (Fintype.card (Fin 3)) k : ℝ) *
            (2 * (Fintype.card (Fin 3) : ℝ) - 1) ^ ((4 : ℤ) - (c : ℤ) - (k : ℤ))
    2 * c + 2 ≤ 4 ∧ nc1Count (Fin 3) (1 / 6) 4 = 630 ∧ printed = 600 ∧
      printed < (nc1Count (Fin 3) (1 / 6) 4 : ℝ) := by
  have hc : Nat.ceil ((1 / 6 : ℝ) * 4) = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by norm_num)) (Nat.ceil_pos.mpr (by norm_num))
  have hfr : frCount (Fintype.card (Fin 3)) 1 = 6 := by
    rw [Fintype.card_fin, frCount_succ]; norm_num
  have hcr1 : crCount (Fintype.card (Fin 3)) 1 = 6 := by
    rw [Fintype.card_fin, crCount_one (by decide)]
  have hfinset : nc1Finset (Fin 3) (1 / 6) 4 = cycWordSphereFinset (Fin 3) 4 := by
    ext w
    rw [mem_nc1Finset_iff, mem_cycWordSphereFinset_iff]
    refine ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, ?_⟩⟩
    obtain ⟨hlen, hw_cr⟩ := hw
    have hw1 : w ≠ 1 := fun h1 ↦ by simp [h1] at hlen
    obtain ⟨i, j, hij, hgen⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (f := fun i : Fin 4 ↦ (w.toWord[i.1]'(by omega)).1) (by simp)
    have hrot_first : ∀ d (hd : d < 4),
        (cyclicRotate w d).toWord[0]'(by rw [hw_cr.length_toWord_cyclicRotate, hlen]; omega) =
          w.toWord[d]'(by omega) := fun d hd ↦ by
      simp only [hw_cr.toWord_cyclicRotate, List.getElem_rotate, zero_add, hlen,
        Nat.mod_eq_of_lt hd]
    have htake1_eq : ∀ {L₁ L₂ : List (Fin 3 × Bool)} (h1 : L₁.length = 4) (h2 : L₂.length = 4),
        L₁[0]'(by omega) = L₂[0]'(by omega) → L₁.take 1 = L₂.take 1 := by
      intro L₁ L₂ h1 h2 h0
      refine List.ext_getElem (by simp [List.length_take, h1, h2]) fun m hm _ ↦ ?_
      simp only [List.length_take, h1, Nat.min_eq_left (by decide : 1 ≤ 4)] at hm
      simp only [List.getElem_take, show m = 0 by omega, h0]
    have hpair : ∀ {a b : ℕ} (hab : a < b) (hba : b < 4),
        (w.toWord[a]'(by omega)).1 = (w.toWord[b]'(by omega)).1 → HasSelfOverlap (1 / 6) w := by
      intro a b hab hba hgen'
      rw [hasSelfOverlap_iff_lcp (by norm_num) hw_cr hw1]
      by_cases hbool : (w.toWord[a]'(by omega)).2 = (w.toWord[b]'(by omega)).2
      · refine Or.inl ⟨a, b, hab, by omega, ?_⟩
        have hlcp1 : 1 ≤ lcp (cyclicRotate w a) (cyclicRotate w b) :=
          le_lcp_iff.mpr ⟨by rw [hw_cr.length_toWord_cyclicRotate, hlen]; omega,
            by rw [hw_cr.length_toWord_cyclicRotate, hlen]; omega,
            htake1_eq (by rw [hw_cr.length_toWord_cyclicRotate, hlen])
              (by rw [hw_cr.length_toWord_cyclicRotate, hlen])
              (by rw [hrot_first a (by omega), hrot_first b hba, Prod.ext hgen' hbool])⟩
        have hlcpR : (1 : ℝ) ≤ (lcp (cyclicRotate w a) (cyclicRotate w b) : ℝ) := by
          exact_mod_cast hlcp1
        rw [hlen]; linarith
      · refine Or.inr ⟨a, by omega, (b + 1) % 4,
          by rw [hlen]; exact Nat.mod_lt (b + 1) (by decide), ?_⟩
        set d₂ := (b + 1) % 4
        have hinv_first : ((cyclicRotate w d₂)⁻¹).toWord[0]'(by
            rw [toWord_inv, invRev_length, hw_cr.length_toWord_cyclicRotate, hlen]; omega) =
            w.toWord[a]'(by omega) := by
          have hinv0 : ∀ (L : List (Fin 3 × Bool)) (hL : L = invRev (cyclicRotate w d₂).toWord)
              hp, L[0]'hp = (invRev (cyclicRotate w d₂).toWord)[0]'(hL ▸ hp) := by
            rintro L rfl hp; rfl
          rw [hinv0 _ (toWord_inv _)]
          simp only [invRev, List.getElem_map, List.getElem_reverse, List.length_map,
            hw_cr.toWord_cyclicRotate, List.getElem_rotate, List.length_rotate, hlen]
          have hidx : ((4 - 1 - 0) + d₂) % 4 = b := by dsimp only [d₂]; omega
          simp only [hidx]
          refine Prod.ext hgen'.symm ?_
          cases ha2 : (w.toWord[a]'(by omega)).2 <;>
            cases hb2 : (w.toWord[b]'(by omega)).2 <;> simp_all
        have hlcp1 : 1 ≤ lcp (cyclicRotate w a) (cyclicRotate w d₂)⁻¹ :=
          le_lcp_iff.mpr ⟨by rw [hw_cr.length_toWord_cyclicRotate, hlen]; omega,
            by rw [toWord_inv, invRev_length, hw_cr.length_toWord_cyclicRotate, hlen]; omega,
            htake1_eq (by rw [hw_cr.length_toWord_cyclicRotate, hlen])
              (by rw [toWord_inv, invRev_length, hw_cr.length_toWord_cyclicRotate, hlen])
              (by rw [hrot_first a (by omega), hinv_first])⟩
        have hlcpR : (1 : ℝ) ≤ (lcp (cyclicRotate w a) (cyclicRotate w d₂)⁻¹ : ℝ) := by
          exact_mod_cast hlcp1
        rw [hlen]; linarith
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hpair hlt j.2 hgen
    · exact hpair hgt i.2 hgen.symm
  have hnc1 : nc1Count (Fin 3) (1 / 6) 4 = 630 := by
    rw [nc1Count_def, hfinset, card_cycWordSphereFinset_eq_crCount (Fin 3) (by decide) 4,
      Fintype.card_fin, crCount_of_pos 3 (by decide)]
    simp only [show Even 4 by decide, ↓reduceIte]; norm_num
  dsimp only
  rw [hc, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton, hfr, hcr1, hnc1,
    Fintype.card_fin]
  have hprint : 2 * (4 : ℝ) * ((4 : ℝ) - 2 * ((1 : ℕ) : ℝ) - 2) * ((6 : ℕ) : ℝ) *
        (2 * ((3 : ℕ) : ℝ) - 1) ^ ((4 : ℤ) - 2 * ((1 : ℕ) : ℤ)) +
      (4 : ℝ) * ((6 : ℕ) : ℝ) *
        (2 * ((3 : ℕ) : ℝ) - 1) ^ ((4 : ℤ) - ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = 600 := by
    norm_num
  refine ⟨by omega, rfl, hprint, ?_⟩
  rw [hprint]; norm_num

end Erratum1Witnesses

section NC1RoughBounds

/-- Rough exponential bound (`cor:rough-bound-on-NC1`) on `nc1UpperBound r lam l` valid for all
`2 ≤ r`, `0 < lam ≤ 1 / 6`, and `l : ℕ`. -/
theorem nc1UpperBound_rough_le {r : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) (l : ℕ) :
    nc1UpperBound r lam l ≤
      4 * (r : ℝ) * (l : ℝ) ^ 2 * (2 * (r : ℝ) - 1) ^ ((l : ℝ) - lam * (l : ℝ) - 1) := by
  set b : ℝ := 2 * (r : ℝ) - 1
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  rcases Nat.lt_or_ge l 2 with hl2 | hl2
  · rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
    · simp
    · rw [nc1UpperBound_one (by omega) hlam0 (hlam1.trans (by norm_num))]
      have hdiv : 2 * (r : ℝ) / b ≤ 4 * (r : ℝ) * b ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (by linarith) hb0.le
      have hexp : b ^ (-1 : ℝ) ≤ b ^ (((1 : ℕ) : ℝ) - lam * ((1 : ℕ) : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_le hb1 (by push_cast; linarith)
      exact hdiv.trans (by simpa only [Nat.cast_one, one_pow, mul_one] using
        mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 4 * (r : ℝ)))
  · set c := Nat.ceil (lam * (l : ℝ))
    have hc1 : 1 ≤ c := one_le_ceil_of_pos hlam0 (by omega)
    have h2c : 2 * c ≤ l := two_mul_ceil_le_of_le_one_sixth hlam1 hl2
    have hlam_c : lam * (l : ℝ) ≤ (c : ℝ) := Nat.le_ceil _
    have hfr_cast := frCount_cast_eq_rpow_sub (by omega : 1 ≤ r) hc1
    have ht1 : 2 * (l : ℝ) * ((l - 2 * c - 1 : ℕ) : ℝ) * (frCount r c : ℝ) *
          b ^ ((l : ℤ) - 2 * (c : ℤ)) ≤
        4 * (r : ℝ) * ((l : ℝ) - 2 * (c : ℝ)) * (l : ℝ) * b ^ ((l : ℤ) - (c : ℤ) - 1) := by
      have hpow : b ^ ((c : ℤ) - 1) * b ^ ((l : ℤ) - 2 * (c : ℤ)) =
          b ^ ((l : ℤ) - (c : ℤ) - 1) := by rw [← zpow_add₀ hb0.ne']; congr 1; ring
      have hgap : ((l - 2 * c - 1 : ℕ) : ℝ) ≤ (l : ℝ) - 2 * (c : ℝ) := by
        have hcast : ((l - 2 * c - 1 : ℕ) : ℝ) ≤ ((l - 2 * c : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le _ _
        rwa [Nat.cast_sub h2c, Nat.cast_mul, Nat.cast_ofNat] at hcast
      rw [hfr_cast]
      calc
        2 * (l : ℝ) * ((l - 2 * c - 1 : ℕ) : ℝ) * (2 * (r : ℝ) * b ^ ((c : ℤ) - 1)) *
            b ^ ((l : ℤ) - 2 * (c : ℤ))
            = 4 * (r : ℝ) * ((l - 2 * c - 1 : ℕ) : ℝ) * (l : ℝ) *
                b ^ ((l : ℤ) - (c : ℤ) - 1) := by rw [← hpow]; ring
        _ ≤ 4 * (r : ℝ) * ((l : ℝ) - 2 * (c : ℝ)) * (l : ℝ) *
              b ^ ((l : ℤ) - (c : ℤ) - 1) := by gcongr
    have ht2 : ∑ k ∈ Finset.Icc 1 c,
          (l : ℝ) * (crCount r k : ℝ) * b ^ ((l : ℤ) - (c : ℤ) - (k : ℤ)) ≤
        2 * b * (c : ℝ) * (l : ℝ) * b ^ ((l : ℤ) - (c : ℤ) - 1) := by
      have hterm : ∀ k ∈ Finset.Icc 1 c,
          (l : ℝ) * (crCount r k : ℝ) * b ^ ((l : ℤ) - (c : ℤ) - (k : ℤ)) ≤
            2 * b * (l : ℝ) * b ^ ((l : ℤ) - (c : ℤ) - 1) := by
        intro k _
        have hcr : (crCount r k : ℝ) ≤ 2 * b ^ (k : ℤ) := by
          have hcast : (crCount r k : ℝ) ≤ ((2 * (2 * r - 1) ^ k : ℕ) : ℝ) := by
            exact_mod_cast crCount_le_two_mul_pow (by omega : 1 ≤ r) k
          push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * r)] at hcast
          rwa [zpow_natCast]
        have h1 : b ^ (k : ℤ) * b ^ ((l : ℤ) - (c : ℤ) - (k : ℤ)) =
            b ^ ((l : ℤ) - (c : ℤ)) := by rw [← zpow_add₀ hb0.ne']; congr 1; ring
        have h2 : b ^ ((l : ℤ) - (c : ℤ)) = b * b ^ ((l : ℤ) - (c : ℤ) - 1) := by
          rw [mul_comm b _, ← zpow_add_one₀ hb0.ne']; congr 1; ring
        calc
          (l : ℝ) * (crCount r k : ℝ) * b ^ ((l : ℤ) - (c : ℤ) - (k : ℤ))
              ≤ (l : ℝ) * (2 * b ^ (k : ℤ)) * b ^ ((l : ℤ) - (c : ℤ) - (k : ℤ)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hcr (Nat.cast_nonneg l)) (by positivity)
          _ = 2 * b * (l : ℝ) * b ^ ((l : ℤ) - (c : ℤ) - 1) := by
              rw [show (l : ℝ) * (2 * b ^ (k : ℤ)) * b ^ ((l : ℤ) - (c : ℤ) - (k : ℤ)) =
                2 * (l : ℝ) * (b ^ (k : ℤ) * b ^ ((l : ℤ) - (c : ℤ) - (k : ℤ))) by ring, h1, h2]
              ring
      exact (Finset.sum_le_sum hterm).trans_eq (by
        rw [Finset.sum_const, Nat.card_Icc, show c + 1 - 1 = c by omega, nsmul_eq_mul]; ring)
    have hcoeff :
        4 * (r : ℝ) * ((l : ℝ) - 2 * (c : ℝ)) + 2 * b * (c : ℝ) ≤ 4 * (r : ℝ) * (l : ℝ) := by
      dsimp only [b]; nlinarith [hr2, (Nat.cast_nonneg c : (0 : ℝ) ≤ (c : ℝ))]
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
    have hpow_rpow : b ^ ((l : ℤ) - (c : ℤ) - 1) ≤ b ^ ((l : ℝ) - lam * (l : ℝ) - 1) :=
      rpow_intCast_le_rpow hb1 (by push_cast; linarith)
    have hsum : 2 * (l : ℝ) * ((l - 2 * c - 1 : ℕ) : ℝ) * (frCount r c : ℝ) *
          b ^ ((l : ℤ) - 2 * (c : ℤ)) +
        ∑ k ∈ Finset.Icc 1 c, (l : ℝ) * (crCount r k : ℝ) * b ^ ((l : ℤ) - (c : ℤ) - (k : ℤ)) ≤
        (4 * (r : ℝ) * ((l : ℝ) - 2 * (c : ℝ)) + 2 * b * (c : ℝ)) * (l : ℝ) *
          b ^ ((l : ℤ) - (c : ℤ) - 1) :=
      (add_le_add ht1 ht2).trans_eq (by ring)
    have h1 : (4 * (r : ℝ) * ((l : ℝ) - 2 * (c : ℝ)) + 2 * b * (c : ℝ)) * (l : ℝ) ≤
        4 * (r : ℝ) * (l : ℝ) ^ 2 := by nlinarith
    rw [nc1UpperBound_def]; dsimp only
    exact hsum.trans (mul_le_mul h1 hpow_rpow (by positivity) (by positivity))

/-- Rough exponential bound (`cor:rough-bound-on-NC1`) on `(nc1Count α lam l : ℝ)` valid for
all `l : ℕ`, `2 ≤ Fintype.card α`, and `0 < lam ≤ 1 / 6`. -/
theorem nc1Count_rough_le (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 6) (l : ℕ) :
    (nc1Count α lam l : ℝ) ≤
      4 * (Fintype.card α : ℝ) * (l : ℝ) ^ 2 *
        (2 * (Fintype.card α : ℝ) - 1) ^ ((l : ℝ) - lam * (l : ℝ) - 1) :=
  (nc1Count_cast_le α hr hlam0 hlam1 l).trans (nc1UpperBound_rough_le hr hlam0 hlam1 l)

private lemma nc1UpperBound_le_at_top {r : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) {l l₂ : ℕ} (hl : l ≤ l₂) :
    nc1UpperBound r lam l ≤
      4 * (r : ℝ) * (l₂ : ℝ) ^ 2 * (2 * (r : ℝ) - 1) ^ ((l₂ : ℝ) - lam * (l₂ : ℝ) - 1) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hb1 : 1 ≤ 2 * (r : ℝ) - 1 := by linarith
  have hl_r : (l : ℝ) ≤ (l₂ : ℝ) := by exact_mod_cast hl
  have hrpow := Real.rpow_le_rpow_of_exponent_le hb1 (by nlinarith :
    (l : ℝ) - lam * (l : ℝ) - 1 ≤ (l₂ : ℝ) - lam * (l₂ : ℝ) - 1)
  exact (nc1UpperBound_rough_le hr hlam0 hlam1 l).trans (by gcongr)

/-- Sharp `l₁ = 0` ball sum bound (`l^3` instead of `l^2 * (l + 1)`) folding the `+ 1` empty-relator
correction at `l = 0` into the `l = 1` term. -/
theorem one_add_nc1Ball_sum_zero_rough_le {r : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) {l : ℕ} (hl : 1 ≤ l) :
    1 + ∑ k ∈ Finset.Icc 0 l, nc1UpperBound r lam k ≤
      4 * (r : ℝ) * (l : ℝ) ^ 3 * (2 * (r : ℝ) - 1) ^ ((l : ℝ) - lam * (l : ℝ) - 1) := by
  set b : ℝ := 2 * (r : ℝ) - 1
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  set M : ℝ := 4 * (r : ℝ) * (l : ℝ) ^ 2 * b ^ ((l : ℝ) - lam * (l : ℝ) - 1)
  have hsplit : ∑ k ∈ Finset.Icc 0 l, nc1UpperBound r lam k =
      nc1UpperBound r lam 1 + ∑ k ∈ Finset.Icc 2 l, nc1UpperBound r lam k := by
    have h0 : Finset.Icc 0 l = insert 0 (Finset.Icc 1 l) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1 : Finset.Icc 1 l = insert 1 (Finset.Icc 2 l) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h0, Finset.sum_insert (by simp), nc1UpperBound_zero, zero_add,
      h1, Finset.sum_insert (by simp)]
  have hterm1 : 1 + nc1UpperBound r lam 1 ≤ M := by
    rw [nc1UpperBound_one (by omega) hlam0 (hlam1.trans (by norm_num))]
    have h12r : 1 + 2 * (r : ℝ) / b ≤ 4 * (r : ℝ) * b ^ (-1 : ℝ) := by
      rw [one_add_div hb0.ne', Real.rpow_neg_one, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (by dsimp only [b]; linarith) hb0.le
    have h1_le_l : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hrpow : b ^ (-1 : ℝ) ≤ b ^ ((l : ℝ) - lam * (l : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le hb1 (by nlinarith)
    have hsq : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
    calc
      1 + 2 * (r : ℝ) / b ≤ 4 * (r : ℝ) * b ^ (-1 : ℝ) := h12r
      _ = 4 * (r : ℝ) * 1 * b ^ (-1 : ℝ) := by ring
      _ ≤ 4 * (r : ℝ) * (l : ℝ) ^ 2 * b ^ ((l : ℝ) - lam * (l : ℝ) - 1) := by gcongr
  have htail : ∑ k ∈ Finset.Icc 2 l, nc1UpperBound r lam k ≤ ((l - 1 : ℕ) : ℝ) * M :=
    (Finset.sum_le_sum fun k hk ↦
      nc1UpperBound_le_at_top hr hlam0 hlam1 (Finset.mem_Icc.mp hk).2).trans_eq
      (by rw [Finset.sum_const, Nat.card_Icc, show l + 1 - 2 = l - 1 by omega, nsmul_eq_mul])
  calc
    1 + ∑ k ∈ Finset.Icc 0 l, nc1UpperBound r lam k
        = (1 + nc1UpperBound r lam 1) + ∑ k ∈ Finset.Icc 2 l, nc1UpperBound r lam k := by
          rw [hsplit, add_assoc]
    _ ≤ M + ((l - 1 : ℕ) : ℝ) * M := add_le_add hterm1 htail
    _ = 4 * (r : ℝ) * (l : ℝ) ^ 3 * b ^ ((l : ℝ) - lam * (l : ℝ) - 1) := by
          rw [show M + ((l - 1 : ℕ) : ℝ) * M = (l : ℝ) * M by
            rw [Nat.cast_sub hl, Nat.cast_one]; ring]
          dsimp only [M]; ring

/-- Rough ball-sum bound for `nc1UpperBound`, folding `+ 1` at `l₁ = 0` into the `l = 1` term
whenever `1 ≤ l₂`. -/
theorem one_add_nc1Ball_sum_rough_le {r : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) (hl₂ : 1 ≤ l₂) :
    (if l₁ = 0 then (1 : ℝ) else 0) + ∑ l ∈ Finset.Icc l₁ l₂, nc1UpperBound r lam l ≤
      4 * (r : ℝ) * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) *
        (2 * (r : ℝ) - 1) ^ ((l₂ : ℝ) - lam * (l₂ : ℝ) - 1) := by
  by_cases hl0 : l₁ = 0
  · subst hl0
    simp only [↓reduceIte, Nat.cast_zero, sub_zero]
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hb0 : 0 ≤ (2 * (r : ℝ) - 1) ^ ((l₂ : ℝ) - lam * (l₂ : ℝ) - 1) :=
      Real.rpow_nonneg (by linarith) _
    have hl_le : (l₂ : ℝ) ^ 3 ≤ (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) + 1) := by nlinarith
    exact (one_add_nc1Ball_sum_zero_rough_le hr hlam0 hlam1 hl₂).trans
      (by nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * (r : ℝ)) hb0])
  · simp only [hl0, ↓reduceIte, zero_add]
    exact (Finset.sum_le_sum fun l hmem ↦
      nc1UpperBound_le_at_top hr hlam0 hlam1 (Finset.mem_Icc.mp hmem).2).trans_eq (by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_add,
          Nat.cast_one]
        ring)

/-- Rough exponential ball bound (`cor:rough-bound-on-NC1`) on `(nc1BallCount α lam l₁ l₂ : ℝ)`
for `2 ≤ Fintype.card α`, `0 < lam ≤ 1 / 6`, and `l₁ ≤ l₂`. -/
theorem nc1BallCount_rough_le (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 6)
    {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) :
    (nc1BallCount α lam l₁ l₂ : ℝ) ≤
      4 * (Fintype.card α : ℝ) * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) *
        (2 * (Fintype.card α : ℝ) - 1) ^ ((l₂ : ℝ) - lam * (l₂ : ℝ) - 1) := by
  rw [nc1BallCount_def, Nat.cast_sum]
  rcases Nat.eq_zero_or_pos l₂ with rfl | hl₂
  · rw [show l₁ = 0 by omega]; simp
  · refine (Finset.sum_le_sum fun l _ ↦ nc1Count_cast_le α hr hlam0 hlam1 l).trans ?_
    have h := one_add_nc1Ball_sum_rough_le hr hlam0 hlam1 hl hl₂
    by_cases hl0 : l₁ = 0
    · simp only [hl0, ↓reduceIte, Nat.cast_zero, sub_zero] at h ⊢; linarith
    · simpa only [hl0, ↓reduceIte, zero_add] using h

end NC1RoughBounds

section NC2UpperBound

/-- Upper bound (`lem:accurate-approximation-of-NC2`) on the number of ordered pairs of
cyclically reduced words of lengths in `[l₁, l₂]` satisfying `HasPairOverlap`. -/
noncomputable def nc2PairUpperBound (r : ℕ) (lam : ℝ) (l₁ l₂ : ℕ) : ℕ :=
  ∑ j₁ ∈ Finset.Icc l₁ l₂, ∑ j₂ ∈ Finset.Icc l₁ l₂,
    2 * j₁ * j₂ * frCount r (Nat.ceil (lam * ((min j₁ j₂ : ℕ) : ℝ))) *
      (2 * r - 1) ^ (j₁ + j₂ - 2 * Nat.ceil (lam * ((min j₁ j₂ : ℕ) : ℝ)))

/-- Definitional unfolding of `Papers.arxiv_2002_07356.nc2PairUpperBound`. -/
lemma nc2PairUpperBound_def (r : ℕ) (lam : ℝ) (l₁ l₂ : ℕ) :
    nc2PairUpperBound r lam l₁ l₂ =
      ∑ j₁ ∈ Finset.Icc l₁ l₂, ∑ j₂ ∈ Finset.Icc l₁ l₂,
        2 * j₁ * j₂ * frCount r (Nat.ceil (lam * ((min j₁ j₂ : ℕ) : ℝ))) *
          (2 * r - 1) ^ (j₁ + j₂ - 2 * Nat.ceil (lam * ((min j₁ j₂ : ℕ) : ℝ))) :=
  rfl

/-- At `l₁ = l₂ = 0`, `nc2PairUpperBound r lam 0 0 = 0`. -/
@[simp, grind =]
lemma nc2PairUpperBound_zero (r : ℕ) (lam : ℝ) : nc2PairUpperBound r lam 0 0 = 0 := by
  simp [nc2PairUpperBound_def]

/-- Since `0` contributes `0` to every term, `nc2PairUpperBound r lam 0 l =
nc2PairUpperBound r lam 1 l` for `1 ≤ l`. -/
lemma nc2PairUpperBound_zero_left (r : ℕ) (lam : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    nc2PairUpperBound r lam 0 l = nc2PairUpperBound r lam 1 l := by
  have hIcc : Finset.Icc 0 l = insert 0 (Finset.Icc 1 l) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [nc2PairUpperBound_def, nc2PairUpperBound_def, hIcc, Finset.sum_insert (by simp)]
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_insert (by simp)]; simp

/-- Accurate pair-relator failure bound (`lem:accurate-approximation-of-NC2`) for
`0 < lam ≤ 1` and all `l₁ l₂ : ℕ`. -/
theorem nc2Count_le (α : Type*) [DecidableEq α] [Fintype α]
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (l₁ l₂ : ℕ) :
    nc2Count α lam l₁ l₂ ≤ nc2PairUpperBound (Fintype.card α) lam l₁ l₂ := by
  classical
  set r := Fintype.card α
  have hbi : nc2PairFinset α lam l₁ l₂ ⊆
      (Finset.Icc l₁ l₂).biUnion fun j₁ ↦
        (Finset.Icc l₁ l₂).biUnion fun j₂ ↦
          (cycWordSphereFinset α j₁ ×ˢ cycWordSphereFinset α j₂).filter
            fun p ↦ HasPairOverlap lam p.1 p.2 := by
    intro p hp
    rw [mem_nc2PairFinset_iff, mem_cycWordBallFinset_iff, mem_cycWordBallFinset_iff] at hp
    exact Finset.mem_biUnion.mpr ⟨p.1.toWord.length, Finset.mem_Icc.mpr ⟨hp.1.1, hp.1.2.1⟩,
      Finset.mem_biUnion.mpr ⟨p.2.toWord.length, Finset.mem_Icc.mpr ⟨hp.2.1.1, hp.2.1.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(mem_cycWordSphereFinset_iff α).mpr ⟨rfl, hp.1.2.2⟩,
           (mem_cycWordSphereFinset_iff α).mpr ⟨rfl, hp.2.1.2.2⟩⟩, hp.2.2⟩⟩⟩
  rw [nc2Count_def, nc2PairUpperBound_def]
  refine ((Finset.card_le_card hbi).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j₁ _ ↦ Finset.card_biUnion_le))).trans
    (Finset.sum_le_sum fun j₁ _ ↦ Finset.sum_le_sum fun j₂ _ ↦ ?_)
  by_cases hj0 : j₁ = 0 ∨ j₂ = 0
  · have hempty : ((cycWordSphereFinset α j₁ ×ˢ cycWordSphereFinset α j₂).filter
        fun p ↦ HasPairOverlap lam p.1 p.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp hover
      rw [Finset.mem_product, mem_cycWordSphereFinset_iff, mem_cycWordSphereFinset_iff] at hp
      rw [hasPairOverlap_def] at hover
      obtain ⟨d₁, d₂, hd₁, hd₂, _⟩ := hover
      rcases hj0 with rfl | rfl <;> omega
    simp [hempty]
  · have hj₁ : 1 ≤ j₁ := by omega
    have hj₂ : 1 ≤ j₂ := by omega
    set c := Nat.ceil (lam * ((min j₁ j₂ : ℕ) : ℝ))
    have hc1 : 1 ≤ c := one_le_ceil_of_pos hlam0 (le_min hj₁ hj₂)
    have hc_min : c ≤ min j₁ j₂ := ceil_le_of_le_one hlam1 (min j₁ j₂)
    have hc_j₁ : c ≤ j₁ := hc_min.trans (min_le_left _ _)
    have hc_j₂ : c ≤ j₂ := hc_min.trans (min_le_right _ _)
    let P := (Finset.univ : Finset (Fin j₁)) ×ˢ
      ((Finset.univ : Finset (Fin j₂)) ×ˢ
        ((Finset.univ : Finset Bool) ×ˢ
          ((wordSphereFinset α c).sigma fun x ↦
            ((wordSphereFinset α j₁).filter fun u₁ ↦ x.toWord <+: u₁.toWord) ×ˢ
            ((wordSphereFinset α j₂).filter fun u₂ ↦ x.toWord <+: u₂.toWord))))
    let g : (Fin j₁ × Fin j₂ × Bool ×
        Σ _ : FreeGroup α, FreeGroup α × FreeGroup α) → FreeGroup α × FreeGroup α :=
      fun s ↦ (cyclicRotate s.2.2.2.2.1 (j₁ - s.1.1),
        cyclicRotate (if s.2.2.1 then s.2.2.2.2.2 else s.2.2.2.2.2⁻¹) (j₂ - s.2.1.1))
    have hsub_P : ((cycWordSphereFinset α j₁ ×ˢ cycWordSphereFinset α j₂).filter
        fun p ↦ HasPairOverlap lam p.1 p.2) ⊆ P.image g := by
      rintro ⟨w₁, w₂⟩ hp
      rw [Finset.mem_filter, Finset.mem_product, mem_cycWordSphereFinset_iff,
        mem_cycWordSphereFinset_iff] at hp
      obtain ⟨⟨⟨hw₁_len, hw₁_cr⟩, ⟨hw₂_len, hw₂_cr⟩⟩, hover⟩ := hp
      rw [hasPairOverlap_iff_lcp hw₂_cr] at hover
      obtain ⟨d₁, hd₁, d₂, hd₂, hbr⟩ := hover
      have hbranch : ∀ (dir : Bool)
          (hlcp_r : lam * min (w₁.toWord.length : ℝ) (w₂.toWord.length : ℝ) ≤
            (lcp (cyclicRotate w₁ d₁)
              (if dir then cyclicRotate w₂ d₂ else (cyclicRotate w₂ d₂)⁻¹) : ℝ)),
          (w₁, w₂) ∈ P.image g := by
        intro dir hlcp_r
        have hlcp : c ≤ lcp (cyclicRotate w₁ d₁)
            (if dir then cyclicRotate w₂ d₂ else (cyclicRotate w₂ d₂)⁻¹) :=
          Nat.ceil_le.mpr (by simpa only [hw₁_len, hw₂_len, Nat.cast_min] using hlcp_r)
        set u₁ := cyclicRotate w₁ d₁
        set u₂ := if dir then cyclicRotate w₂ d₂ else (cyclicRotate w₂ d₂)⁻¹
        set x := mk (u₁.toWord.take c)
        have hu₁_cr : IsCyclicallyReduced u₁.toWord := hw₁_cr.isCyclicallyReduced_cyclicRotate d₁
        have hu₁_len : u₁.toWord.length = j₁ := by
          rw [hw₁_cr.length_toWord_cyclicRotate d₁, hw₁_len]
        have hu₂_len : u₂.toWord.length = j₂ := by
          cases dir <;> simp [u₂, hw₂_cr.length_toWord_cyclicRotate d₂, hw₂_len]
        have hx_word : x.toWord = u₁.toWord.take c := by
          rw [toWord_mk, (hu₁_cr.isReduced.infix (List.take_prefix _ _).isInfix).reduce_eq]
        have hu₂_pref : x.toWord <+: u₂.toWord := by
          rw [hx_word, (le_lcp_iff.mp hlcp).2.2]; exact List.take_prefix c u₂.toWord
        refine Finset.mem_image.mpr
          ⟨(⟨d₁, by omega⟩, ⟨d₂, by omega⟩, dir, ⟨x, u₁, u₂⟩),
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
              ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _,
                Finset.mem_sigma.mpr ⟨(mem_wordSphereFinset_iff α).mpr
                  (by rw [hx_word, List.length_take_of_le (by omega)]), Finset.mem_product.mpr
                  ⟨Finset.mem_filter.mpr ⟨(mem_wordSphereFinset_iff α).mpr hu₁_len,
                     hx_word ▸ List.take_prefix c u₁.toWord⟩,
                   Finset.mem_filter.mpr ⟨(mem_wordSphereFinset_iff α).mpr hu₂_len, hu₂_pref⟩⟩⟩⟩⟩⟩,
            ?_⟩
        dsimp only [g, u₁]
        have h2eq : (if dir then u₂ else u₂⁻¹) = cyclicRotate w₂ d₂ := by
          cases dir <;> simp [u₂]
        rw [h2eq]
        ext1
        · rw [hw₁_cr.cyclicRotate_cyclicRotate, show d₁ + (j₁ - d₁) = j₁ by omega, ← hw₁_len,
            cyclicRotate_length]
        · rw [hw₂_cr.cyclicRotate_cyclicRotate, show d₂ + (j₂ - d₂) = j₂ by omega, ← hw₂_len,
            cyclicRotate_length]
      rcases hbr with hleft | hright
      · exact hbranch true hleft
      · exact hbranch false hright
    have hP_card : P.card = 2 * j₁ * j₂ * frCount r c * (2 * r - 1) ^ (j₁ + j₂ - 2 * c) := by
      rw [Finset.card_product, Finset.card_product, Finset.card_product,
        Finset.card_univ, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, Finset.card_sigma]
      have hterm : ∀ x ∈ wordSphereFinset α c,
          (((wordSphereFinset α j₁).filter fun u₁ ↦ x.toWord <+: u₁.toWord) ×ˢ
            ((wordSphereFinset α j₂).filter fun u₂ ↦ x.toWord <+: u₂.toWord)).card =
            (2 * r - 1) ^ (j₁ + j₂ - 2 * c) := fun x hx ↦ by
        rw [mem_wordSphereFinset_iff] at hx
        have hx1 : x ≠ 1 := fun h1 ↦ by simp [h1] at hx; omega
        rw [Finset.card_product, card_wordSphereFinset_filter_prefix_of_le α hx1 (by omega),
          card_wordSphereFinset_filter_prefix_of_le α hx1 (by omega), hx, ← pow_add,
          show j₁ - c + (j₂ - c) = j₁ + j₂ - 2 * c by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
        card_wordSphereFinset_eq_frCount]; ring
    exact (Finset.card_le_card hsub_P).trans (Finset.card_image_le.trans hP_card.le)

/-- Rough exponential bound (`cor:rough-upper-bound-on-NC2` at `l₁ = l₂ = l`) on
`nc2PairUpperBound r lam l l` for `2 ≤ r` and `0 < lam ≤ 1`. -/
theorem nc2PairUpperBound_self_rough_le {r : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (l : ℕ) :
    (nc2PairUpperBound r lam l l : ℝ) ≤
      4 * (r : ℝ) * (l : ℝ) ^ 2 * (2 * (r : ℝ) - 1) ^ (2 * (l : ℝ) - lam * (l : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · set b : ℝ := 2 * (r : ℝ) - 1
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hb1 : 1 ≤ b := by linarith
    have hb0 : 0 < b := by linarith
    set c := Nat.ceil (lam * (l : ℝ))
    have hc1 : 1 ≤ c := one_le_ceil_of_pos hlam0 hl
    have hc_le : c ≤ l := ceil_le_of_le_one hlam1 l
    have hfr_cast := frCount_cast_eq_rpow_sub (by omega : 1 ≤ r) hc1
    rw [nc2PairUpperBound_def, Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton]
    simp only [min_self]
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
    have hpow1 : b ^ ((c : ℤ) - 1) * b ^ (l + l - 2 * c : ℕ) =
        b ^ (2 * (l : ℤ) - (c : ℤ) - 1) := by
      rw [← zpow_natCast, show ((l + l - 2 * c : ℕ) : ℤ) = 2 * (l : ℤ) - 2 * (c : ℤ) by omega,
        ← zpow_add₀ hb0.ne']
      congr 1; ring
    have hexp_r : ((2 * (l : ℤ) - (c : ℤ) - 1 : ℤ) : ℝ) ≤ 2 * (l : ℝ) - lam * (l : ℝ) - 1 := by
      have hlam_c : lam * (l : ℝ) ≤ (c : ℝ) := Nat.le_ceil _
      push_cast; linarith
    calc
      2 * (l : ℝ) * (l : ℝ) * (frCount r c : ℝ) * b ^ (l + l - 2 * c : ℕ)
          = 4 * (r : ℝ) * (l : ℝ) ^ 2 * b ^ (2 * (l : ℤ) - (c : ℤ) - 1) := by
            rw [← hpow1, hfr_cast]; ring
      _ ≤ 4 * (r : ℝ) * (l : ℝ) ^ 2 * b ^ (2 * (l : ℝ) - lam * (l : ℝ) - 1) := by
          gcongr; exact rpow_intCast_le_rpow hb1 hexp_r

/-- Rough exponential bound (`cor:rough-upper-bound-on-NC2` at `l₁ = l₂ = l`) on
`(nc2SelfCount α lam l : ℝ)` for `2 ≤ Fintype.card α` and `0 < lam ≤ 1`. -/
theorem nc2SelfCount_rough_le (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (l : ℕ) :
    (nc2SelfCount α lam l : ℝ) ≤
      4 * (Fintype.card α : ℝ) * (l : ℝ) ^ 2 *
        (2 * (Fintype.card α : ℝ) - 1) ^ (2 * (l : ℝ) - lam * (l : ℝ) - 1) := by
  rw [nc2SelfCount_def]
  exact (by exact_mod_cast nc2Count_le α hlam0 hlam1 l l :
    (nc2Count α lam l l : ℝ) ≤ (nc2PairUpperBound (Fintype.card α) lam l l : ℝ)).trans
    (nc2PairUpperBound_self_rough_le hr hlam0 hlam1 l)

/-- Rough exponential bound (`cor:rough-upper-bound-on-NC2`) on `nc2PairUpperBound r lam l₁ l₂`
for `2 ≤ r`, `0 < lam ≤ 1`, and `l₁ ≤ l₂`. -/
theorem nc2PairUpperBound_rough_le {r : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) :
    (nc2PairUpperBound r lam l₁ l₂ : ℝ) ≤
      16 * (r : ℝ) * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) *
        (2 * (r : ℝ) - 1) ^ (2 * (l₂ : ℝ) - lam * (l₂ : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos l₂ with rfl | hl₂
  · rw [show l₁ = 0 by omega]; simp
  · set b : ℝ := 2 * (r : ℝ) - 1
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hb1 : 1 ≤ b := by linarith
    have hb0 : 0 < b := by linarith
    let term : ℕ → ℕ → ℕ := fun j₁ j₂ ↦
      2 * j₁ * j₂ * frCount r (Nat.ceil (lam * ((min j₁ j₂ : ℕ) : ℝ))) *
        (2 * r - 1) ^ (j₁ + j₂ - 2 * Nat.ceil (lam * ((min j₁ j₂ : ℕ) : ℝ)))
    have hsymm_nat : nc2PairUpperBound r lam l₁ l₂ ≤
        2 * ∑ j₁ ∈ Finset.Icc l₁ l₂, ∑ j₂ ∈ Finset.Icc j₁ l₂, term j₁ j₂ := by
      rw [nc2PairUpperBound_def]
      exact sum_Icc_symm_le l₁ l₂ (fun j₁ j₂ ↦ by
        rw [min_comm j₁ j₂, add_comm j₁ j₂, mul_right_comm 2 j₁ j₂])
    have hsymm_real : (nc2PairUpperBound r lam l₁ l₂ : ℝ) ≤
        2 * ∑ j₁ ∈ Finset.Icc l₁ l₂, ∑ j₂ ∈ Finset.Icc j₁ l₂, (term j₁ j₂ : ℝ) := by
      exact_mod_cast hsymm_nat
    have houter : ∀ j₁ ∈ Finset.Icc l₁ l₂,
        ∑ j₂ ∈ Finset.Icc j₁ l₂, (term j₁ j₂ : ℝ) ≤
          8 * (r : ℝ) * (l₂ : ℝ) ^ 2 * b ^ (2 * (l₂ : ℝ) - lam * (l₂ : ℝ) - 1) := by
      intro j₁ hj₁; rw [Finset.mem_Icc] at hj₁
      by_cases hj₁0 : j₁ = 0
      · subst hj₁0; rw [Finset.sum_eq_zero fun j₂ _ ↦ by simp [term]]; positivity
      · have hj₁_pos : 1 ≤ j₁ := Nat.pos_of_ne_zero hj₁0
        set c₁ := Nat.ceil (lam * (j₁ : ℝ))
        have hc₁_le : c₁ ≤ j₁ := ceil_le_of_le_one hlam1 j₁
        have hfr_cast := frCount_cast_eq_rpow_sub (by omega : 1 ≤ r)
          (one_le_ceil_of_pos hlam0 hj₁_pos)
        have hinner : ∀ j₂ ∈ Finset.Icc j₁ l₂, (term j₁ j₂ : ℝ) ≤
              4 * (r : ℝ) * (l₂ : ℝ) ^ 2 * b ^ ((l₂ : ℝ) - lam * (l₂ : ℝ) - 1) * b ^ j₂ := by
          intro j₂ hj₂; rw [Finset.mem_Icc] at hj₂
          have hpow : b ^ ((c₁ : ℤ) - 1) * b ^ (j₁ + j₂ - 2 * c₁ : ℕ) =
              b ^ ((j₁ : ℤ) - (c₁ : ℤ) - 1) * b ^ j₂ := by
            rw [← zpow_natCast b (j₁ + j₂ - 2 * c₁),
              show ((j₁ + j₂ - 2 * c₁ : ℕ) : ℤ) = (j₁ : ℤ) - 2 * (c₁ : ℤ) + (j₂ : ℤ) by omega,
              ← zpow_add₀ hb0.ne', ← zpow_natCast b j₂, ← zpow_add₀ hb0.ne']; congr 1; ring
          have hlam_c : lam * (j₁ : ℝ) ≤ (c₁ : ℝ) := Nat.le_ceil _
          have hj₁_r : (j₁ : ℝ) ≤ (l₂ : ℝ) := by exact_mod_cast hj₁.2
          have hj₂_r : (j₂ : ℝ) ≤ (l₂ : ℝ) := by exact_mod_cast hj₂.2
          have hj_sq : (j₁ : ℝ) * (j₂ : ℝ) ≤ (l₂ : ℝ) ^ 2 := by nlinarith
          have hb_le := rpow_intCast_le_rpow hb1
            (show (((j₁ : ℤ) - (c₁ : ℤ) - 1 : ℤ) : ℝ) ≤ (l₂ : ℝ) - lam * (l₂ : ℝ) - 1 by
              push_cast; nlinarith)
          dsimp only [term]; rw [min_eq_left hj₂.1]
          push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
          calc
            2 * (j₁ : ℝ) * (j₂ : ℝ) * (frCount r c₁ : ℝ) * b ^ (j₁ + j₂ - 2 * c₁ : ℕ)
                = (4 * (r : ℝ) * ((j₁ : ℝ) * (j₂ : ℝ))) *
                    (b ^ ((j₁ : ℤ) - (c₁ : ℤ) - 1) * b ^ j₂) := by rw [hfr_cast, ← hpow]; ring
            _ ≤ (4 * (r : ℝ) * (l₂ : ℝ) ^ 2) * (b ^ ((l₂ : ℝ) - lam * (l₂ : ℝ) - 1) * b ^ j₂) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hj_sq (by positivity))
                  (mul_le_mul_of_nonneg_right hb_le (by positivity)) (by positivity) (by positivity)
            _ = 4 * (r : ℝ) * (l₂ : ℝ) ^ 2 * b ^ ((l₂ : ℝ) - lam * (l₂ : ℝ) - 1) * b ^ j₂ := by
                ring
        have hgeom := geom_sum_Icc_le_two_mul_pow_real hr j₁ l₂
        have hpow_comb : b ^ ((l₂ : ℝ) - lam * (l₂ : ℝ) - 1) * b ^ l₂ =
            b ^ (2 * (l₂ : ℝ) - lam * (l₂ : ℝ) - 1) := by
          rw [← Real.rpow_natCast b l₂, ← Real.rpow_add hb0]; congr 1; ring
        refine ((Finset.sum_le_sum hinner).trans_eq (Finset.mul_sum _ _ _).symm).trans ?_
        exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by rw [← hpow_comb]; ring)
    refine hsymm_real.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum houter)
      (by norm_num)).trans_eq ?_)
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_add,
      Nat.cast_one]; ring

/-- Rough exponential bound (`cor:rough-upper-bound-on-NC2`) on `(nc2Count α lam l₁ l₂ : ℝ)` for
`2 ≤ Fintype.card α`, `0 < lam ≤ 1`, and `l₁ ≤ l₂`. -/
theorem nc2Count_rough_le (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) :
    (nc2Count α lam l₁ l₂ : ℝ) ≤
      16 * (Fintype.card α : ℝ) * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) *
        (2 * (Fintype.card α : ℝ) - 1) ^ (2 * (l₂ : ℝ) - lam * (l₂ : ℝ) - 1) :=
  (by exact_mod_cast nc2Count_le α hlam0 hlam1 l₁ l₂ :
    (nc2Count α lam l₁ l₂ : ℝ) ≤ (nc2PairUpperBound (Fintype.card α) lam l₁ l₂ : ℝ)).trans
    (nc2PairUpperBound_rough_le hr hlam0 hlam1 hl)

end NC2UpperBound

section LowerProbabilityBound

/-- Analytic union-bound lower estimate (`thm:lower`) on the small-cancellation probability of
a random `m`-relator presentation with lengths in `[l₁, l₂]` over an alphabet of size `r`,
incorporating the `+ 1` empty-relator term when `l₁ = 0`. -/
noncomputable def lowerProbBound (r : ℕ) (lam : ℝ) (l₁ l₂ m : ℕ) : ℝ :=
  1 - (m : ℝ) *
        (((if l₁ = 0 then (1 : ℝ) else 0) + ∑ l ∈ Finset.Icc l₁ l₂, nc1UpperBound r lam l) /
          (crRange r l₁ l₂ : ℝ)) -
    ((m.choose 2 : ℕ) : ℝ) *
      ((nc2PairUpperBound r lam l₁ l₂ : ℝ) / (crRange r l₁ l₂ : ℝ) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2002_07356.lowerProbBound`. -/
lemma lowerProbBound_def (r : ℕ) (lam : ℝ) (l₁ l₂ m : ℕ) :
    lowerProbBound r lam l₁ l₂ m =
      1 - (m : ℝ) *
            (((if l₁ = 0 then (1 : ℝ) else 0) + ∑ l ∈ Finset.Icc l₁ l₂, nc1UpperBound r lam l) /
              (crRange r l₁ l₂ : ℝ)) -
        ((m.choose 2 : ℕ) : ℝ) *
          ((nc2PairUpperBound r lam l₁ l₂ : ℝ) / (crRange r l₁ l₂ : ℝ) ^ 2) :=
  rfl

/-- With zero relators (`m = 0`), `lowerProbBound r lam l₁ l₂ 0 = 1`. -/
@[simp, grind =]
lemma lowerProbBound_zero (r : ℕ) (lam : ℝ) (l₁ l₂ : ℕ) :
    lowerProbBound r lam l₁ l₂ 0 = 1 := by
  simp [lowerProbBound_def]

/-- For `1 ≤ r`, `lowerProbBound r lam l₁ l₂ m ≤ 1`. -/
theorem lowerProbBound_le_one {r : ℕ} (hr : 1 ≤ r) (lam : ℝ) (l₁ l₂ m : ℕ) :
    lowerProbBound r lam l₁ l₂ m ≤ 1 := by
  rw [lowerProbBound_def]
  have h1 : 0 ≤ (if l₁ = 0 then (1 : ℝ) else 0) + ∑ l ∈ Finset.Icc l₁ l₂, nc1UpperBound r lam l :=
    add_nonneg (by split_ifs <;> norm_num)
      (Finset.sum_nonneg fun l _ ↦ nc1UpperBound_nonneg hr lam l)
  have ht1 : 0 ≤ (m : ℝ) * (((if l₁ = 0 then (1 : ℝ) else 0) +
      ∑ l ∈ Finset.Icc l₁ l₂, nc1UpperBound r lam l) / (crRange r l₁ l₂ : ℝ)) := by positivity
  have ht2 : 0 ≤ ((m.choose 2 : ℕ) : ℝ) *
      ((nc2PairUpperBound r lam l₁ l₂ : ℝ) / (crRange r l₁ l₂ : ℝ) ^ 2) := by positivity
  linarith

/-- For `1 ≤ r`, `lowerProbBound r lam l₁ l₂ m` is antitone in the relator count `m`. -/
theorem lowerProbBound_antitone_m {r : ℕ} (hr : 1 ≤ r) (lam : ℝ) (l₁ l₂ : ℕ)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    lowerProbBound r lam l₁ l₂ m₂ ≤ lowerProbBound r lam l₁ l₂ m₁ := by
  rw [lowerProbBound_def, lowerProbBound_def]
  have h1 : 0 ≤ ((if l₁ = 0 then (1 : ℝ) else 0) +
        ∑ l ∈ Finset.Icc l₁ l₂, nc1UpperBound r lam l) / (crRange r l₁ l₂ : ℝ) :=
    div_nonneg (add_nonneg (by split_ifs <;> norm_num)
      (Finset.sum_nonneg fun l _ ↦ nc1UpperBound_nonneg hr lam l)) (Nat.cast_nonneg _)
  have h2 : 0 ≤ (nc2PairUpperBound r lam l₁ l₂ : ℝ) / (crRange r l₁ l₂ : ℝ) ^ 2 := by positivity
  have hm_r : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm
  have hc_r : ((m₁.choose 2 : ℕ) : ℝ) ≤ ((m₂.choose 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 hm
  gcongr

/-- For `2 ≤ Fintype.card α`, `0 < lam ≤ 1 / 6`, `l₁ ≤ l₂`, and all `m : ℕ`,
`lowerProbBound` bounds `smallCancProb` from below. -/
theorem lowerProbBound_le_smallCancProb (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 6)
    {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) (m : ℕ) :
    lowerProbBound (Fintype.card α) lam l₁ l₂ m ≤ smallCancProb α lam l₁ l₂ m := by
  have hoverall := overall_lower_bound α (by omega) hlam0 (hlam1.trans (by norm_num)) hl m
  have hnc1 : (((if l₁ = 0 then 1 else 0) + nc1BallCount α lam l₁ l₂ : ℕ) : ℝ) ≤
      (if l₁ = 0 then (1 : ℝ) else 0) +
        ∑ l ∈ Finset.Icc l₁ l₂, nc1UpperBound (Fintype.card α) lam l := by
    rw [nc1BallCount_def, Nat.cast_add, Nat.cast_sum]
    exact add_le_add (by split_ifs <;> simp)
      (Finset.sum_le_sum fun l _ ↦ nc1Count_cast_le α hr hlam0 hlam1 l)
  have hnc2 : (nc2Count α lam l₁ l₂ : ℝ) ≤
      (nc2PairUpperBound (Fintype.card α) lam l₁ l₂ : ℝ) := by
    exact_mod_cast nc2Count_le α hlam0 (hlam1.trans (by norm_num)) l₁ l₂
  have hdiv1 := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hnc1 (Nat.cast_nonneg (crRange (Fintype.card α) l₁ l₂)))
    (Nat.cast_nonneg m)
  have hdiv2 := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hnc2 (sq_nonneg (crRange (Fintype.card α) l₁ l₂ : ℝ)))
    (Nat.cast_nonneg (m.choose 2))
  rw [lowerProbBound_def]; linarith

private lemma four_mul_add_sixteen_choose_two_le (m : ℕ) :
    4 * m + 16 * m.choose 2 ≤ 8 * m ^ 2 := by
  have hchoose : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  rw [show 16 * m.choose 2 = 8 * (m * (m - 1)) by omega]
  cases m with
  | zero => simp
  | succ m => rw [show m + 1 - 1 = m by omega]; nlinarith

private lemma one_sub_lowerProbBound_core {r : ℕ} (hr : 2 ≤ r) {lam : ℝ}
    {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) (m : ℕ) {C : ℝ} (hC0 : 0 ≤ C)
    (hN1 : (if l₁ = 0 then (1 : ℝ) else 0) + ∑ l ∈ Finset.Icc l₁ l₂, nc1UpperBound r lam l ≤
      4 * C * (2 * (r : ℝ) - 1) ^ ((l₂ : ℝ) - lam * (l₂ : ℝ) - 1))
    (hN2 : (nc2PairUpperBound r lam l₁ l₂ : ℝ) ≤
      16 * C * (2 * (r : ℝ) - 1) ^ (2 * (l₂ : ℝ) - lam * (l₂ : ℝ) - 1)) :
    1 - lowerProbBound r lam l₁ l₂ m ≤
      8 * (m : ℝ) ^ 2 * C * (2 * (r : ℝ) - 1) ^ (-(lam * (l₂ : ℝ)) - 1) := by
  set b : ℝ := 2 * (r : ℝ) - 1
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hb0 : 0 < b := by linarith
  have hCR_pos : (0 : ℝ) < (crRange r l₁ l₂ : ℝ) := Nat.cast_pos.mpr (crRange_pos r hl)
  have hpow_le : b ^ (l₂ : ℝ) ≤ (crRange r l₁ l₂ : ℝ) := by
    have hnat : (((2 * r - 1) ^ l₂ : ℕ) : ℝ) ≤ (crRange r l₁ l₂ : ℝ) := by
      exact_mod_cast pow_le_crRange r hl
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * r)] at hnat
    rwa [← Real.rpow_natCast b l₂] at hnat
  have hpow_pos : 0 < b ^ (l₂ : ℝ) := Real.rpow_pos_of_pos hb0 _
  have hN1_div :
      ((if l₁ = 0 then (1 : ℝ) else 0) + ∑ l ∈ Finset.Icc l₁ l₂, nc1UpperBound r lam l) /
        (crRange r l₁ l₂ : ℝ) ≤ 4 * C * b ^ (-(lam * (l₂ : ℝ)) - 1) := by
    have hexp : b ^ ((l₂ : ℝ) - lam * (l₂ : ℝ) - 1) / b ^ (l₂ : ℝ) =
        b ^ (-(lam * (l₂ : ℝ)) - 1) := by rw [← Real.rpow_sub hb0]; congr 1; ring
    exact (div_le_div_of_nonneg_right hN1 hCR_pos.le).trans
      ((div_le_div_of_nonneg_left (by positivity) hpow_pos hpow_le).trans_eq
        (by rw [mul_div_assoc, hexp]))
  have hN2_div : (nc2PairUpperBound r lam l₁ l₂ : ℝ) / (crRange r l₁ l₂ : ℝ) ^ 2 ≤
      16 * C * b ^ (-(lam * (l₂ : ℝ)) - 1) := by
    have hexp : b ^ (2 * (l₂ : ℝ) - lam * (l₂ : ℝ) - 1) / (b ^ (l₂ : ℝ)) ^ 2 =
        b ^ (-(lam * (l₂ : ℝ)) - 1) := by
      rw [← Real.rpow_natCast (b ^ (l₂ : ℝ)) 2, ← Real.rpow_mul hb0.le, ← Real.rpow_sub hb0]
      congr 1; push_cast; ring
    exact (div_le_div_of_nonneg_right hN2 (sq_nonneg _)).trans
      ((div_le_div_of_nonneg_left (by positivity) (pow_pos hpow_pos 2)
        (pow_le_pow_left₀ hpow_pos.le hpow_le 2)).trans_eq (by rw [mul_div_assoc, hexp]))
  have hm_cast : 4 * (m : ℝ) + 16 * ((m.choose 2 : ℕ) : ℝ) ≤ 8 * (m : ℝ) ^ 2 := by
    exact_mod_cast four_mul_add_sixteen_choose_two_le m
  rw [lowerProbBound_def, sub_sub, sub_sub_cancel]
  have hmul_sum : (m : ℝ) * (((if l₁ = 0 then (1 : ℝ) else 0) +
          ∑ l ∈ Finset.Icc l₁ l₂, nc1UpperBound r lam l) / (crRange r l₁ l₂ : ℝ)) +
        ((m.choose 2 : ℕ) : ℝ) *
          ((nc2PairUpperBound r lam l₁ l₂ : ℝ) / (crRange r l₁ l₂ : ℝ) ^ 2) ≤
      (4 * (m : ℝ) + 16 * ((m.choose 2 : ℕ) : ℝ)) * (C * b ^ (-(lam * (l₂ : ℝ)) - 1)) := by
    nlinarith [mul_le_mul_of_nonneg_left hN1_div (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left hN2_div (Nat.cast_nonneg (m.choose 2))]
  exact hmul_sum.trans ((mul_le_mul_of_nonneg_right hm_cast (by positivity)).trans_eq (by ring))

/-- Quantitative lower bound error for `l₁ = 0` and `1 ≤ l`:
`1 - lowerProbBound r lam 0 l m ≤ 8 * m^2 * r * l^3 * (2 * r - 1)^(-(lam * l) - 1)`. -/
theorem one_sub_lowerProbBound_zero_le {r : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    1 - lowerProbBound r lam 0 l m ≤
      8 * (m : ℝ) ^ 2 * (r : ℝ) * (l : ℝ) ^ 3 *
        (2 * (r : ℝ) - 1) ^ (-(lam * (l : ℝ)) - 1) := by
  have h1 := one_add_nc1Ball_sum_zero_rough_le hr hlam0 hlam1 hl
  have h2 : (nc2PairUpperBound r lam 0 l : ℝ) ≤
      16 * ((r : ℝ) * (l : ℝ) ^ 3) * (2 * (r : ℝ) - 1) ^ (2 * (l : ℝ) - lam * (l : ℝ) - 1) := by
    rw [nc2PairUpperBound_zero_left r lam hl]
    refine (nc2PairUpperBound_rough_le hr hlam0 (hlam1.trans (by norm_num)) hl).trans_eq ?_
    simp only [Nat.cast_one, sub_add_cancel]; ring
  simpa only [mul_assoc] using one_sub_lowerProbBound_core hr (Nat.zero_le l) m
    (C := (r : ℝ) * (l : ℝ) ^ 3) (by positivity)
    (by simpa only [↓reduceIte, mul_assoc] using h1) h2

/-- Quantitative lower bound error (`thm:lower`) for `2 ≤ r`, `0 < lam ≤ 1 / 6`, `l₁ ≤ l₂`,
`1 ≤ l₂`, and all `m : ℕ`. -/
theorem one_sub_lowerProbBound_le {r : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) (hl₂ : 1 ≤ l₂) (m : ℕ) :
    1 - lowerProbBound r lam l₁ l₂ m ≤
      8 * (m : ℝ) ^ 2 * (r : ℝ) * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) *
        (2 * (r : ℝ) - 1) ^ (-(lam * (l₂ : ℝ)) - 1) := by
  have h1 := one_add_nc1Ball_sum_rough_le hr hlam0 hlam1 hl hl₂
  have h2 := nc2PairUpperBound_rough_le hr hlam0 (hlam1.trans (by norm_num)) hl
  have hC0 : 0 ≤ (r : ℝ) * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) := by
    have hle : (l₁ : ℝ) ≤ (l₂ : ℝ) := by exact_mod_cast hl
    have hdiff : (0 : ℝ) ≤ (l₂ : ℝ) - (l₁ : ℝ) + 1 := by linarith
    positivity
  simpa only [mul_assoc] using one_sub_lowerProbBound_core hr hl m
    (C := (r : ℝ) * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1)) hC0
    (by simpa only [mul_assoc] using h1) (by simpa only [mul_assoc] using h2)

/-- Quantitative error bound on `1 - smallCancProb α lam 0 l m` for `2 ≤ Fintype.card α`,
`0 < lam ≤ 1 / 6`, `1 ≤ l`, and all `m : ℕ`. -/
theorem one_sub_smallCancProb_zero_le (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 6)
    {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    1 - smallCancProb α lam 0 l m ≤
      8 * (m : ℝ) ^ 2 * (Fintype.card α : ℝ) * (l : ℝ) ^ 3 *
        (2 * (Fintype.card α : ℝ) - 1) ^ (-(lam * (l : ℝ)) - 1) := by
  linarith [lowerProbBound_le_smallCancProb α hr hlam0 hlam1 (Nat.zero_le l) m,
    one_sub_lowerProbBound_zero_le hr hlam0 hlam1 hl m]

/-- Quantitative error bound (`thm:lower`) on `1 - smallCancProb α lam l₁ l₂ m` for
`2 ≤ Fintype.card α`, `0 < lam ≤ 1 / 6`, `l₁ ≤ l₂`, `1 ≤ l₂`, and all `m : ℕ`. -/
theorem one_sub_smallCancProb_le (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 6)
    {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) (hl₂ : 1 ≤ l₂) (m : ℕ) :
    1 - smallCancProb α lam l₁ l₂ m ≤
      8 * (m : ℝ) ^ 2 * (Fintype.card α : ℝ) * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) *
        (2 * (Fintype.card α : ℝ) - 1) ^ (-(lam * (l₂ : ℝ)) - 1) := by
  linarith [lowerProbBound_le_smallCancProb α hr hlam0 hlam1 hl m,
    one_sub_lowerProbBound_le hr hlam0 hlam1 hl hl₂ m]

/-- Asymptotic convergence of `lowerProbBound r lam l₁ l₂ m` to `1` as `l₂ → ∞` for fixed
`2 ≤ r`, `0 < lam ≤ 1 / 6`, `l₁ : ℕ`, and `m : ℕ`. -/
theorem tendsto_lowerProbBound {r : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) (l₁ m : ℕ) :
    Filter.Tendsto (fun l₂ ↦ lowerProbBound r lam l₁ l₂ m) Filter.atTop (nhds 1) := by
  set b : ℝ := 2 * (r : ℝ) - 1
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hb1 : 1 < b := by linarith
  have hb0 : 0 < b := by linarith
  have hlog : 0 < lam * Real.log b := mul_pos hlam0 (Real.log_pos hb1)
  have hlim_exp : Filter.Tendsto
      (fun l₂ : ℕ ↦ (16 * (m : ℝ) ^ 2 * (r : ℝ) * b⁻¹) *
        ((l₂ : ℝ) ^ (3 : ℝ) * Real.exp (-(lam * Real.log b) * (l₂ : ℝ))))
      Filter.atTop (nhds 0) := by
    have hcore := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (lam * Real.log b) hlog).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_zero] using
      hcore.const_mul (16 * (m : ℝ) ^ 2 * (r : ℝ) * b⁻¹)
  have hlim_err : Filter.Tendsto (fun l₂ : ℕ ↦ 1 - lowerProbBound r lam l₁ l₂ m)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
      (Filter.Eventually.of_forall fun l₂ ↦ by
        linarith [lowerProbBound_le_one (by omega : 1 ≤ r) lam l₁ l₂ m]) ?_
    filter_upwards [Filter.eventually_ge_atTop (max 1 l₁)] with l₂ hl₂
    have hl₁ : l₁ ≤ l₂ := (le_max_right 1 l₁).trans hl₂
    have hl1 : 1 ≤ l₂ := (le_max_left 1 l₁).trans hl₂
    have herr := one_sub_lowerProbBound_le hr hlam0 hlam1 hl₁ hl1 m
    have hdiff : (l₂ : ℝ) - (l₁ : ℝ) + 1 ≤ 2 * (l₂ : ℝ) := by
      have hl1_r : (1 : ℝ) ≤ (l₂ : ℝ) := by exact_mod_cast hl1
      have hl₁_r : (0 : ℝ) ≤ (l₁ : ℝ) := Nat.cast_nonneg l₁
      linarith
    have hpow_eq : b ^ (-(lam * (l₂ : ℝ)) - 1) =
        b⁻¹ * Real.exp (-(lam * Real.log b) * (l₂ : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hb0, Real.rpow_neg_one, Real.rpow_def_of_pos hb0, mul_comm]
      congr 2; ring
    have hcube : (l₂ : ℝ) ^ (3 : ℝ) = (l₂ : ℝ) ^ 3 := Real.rpow_natCast (l₂ : ℝ) 3
    exact herr.trans ((by gcongr : 8 * (m : ℝ) ^ 2 * (r : ℝ) * (l₂ : ℝ) ^ 2 *
        ((l₂ : ℝ) - (l₁ : ℝ) + 1) * b ^ (-(lam * (l₂ : ℝ)) - 1) ≤
      8 * (m : ℝ) ^ 2 * (r : ℝ) * (l₂ : ℝ) ^ 2 * (2 * (l₂ : ℝ)) *
        b ^ (-(lam * (l₂ : ℝ)) - 1)).trans_eq (by rw [hpow_eq, hcube]; ring))
  rw [show (fun l₂ ↦ lowerProbBound r lam l₁ l₂ m) =
      fun l₂ ↦ 1 - (1 - lowerProbBound r lam l₁ l₂ m) from funext fun l₂ ↦ by ring]
  simpa only [sub_zero] using tendsto_const_nhds.sub hlim_err

/-- Density-1 small-cancellation limit (`thm:lower`): for any finite alphabet `α` with
`2 ≤ Fintype.card α`, `0 < lam ≤ 1 / 6`, fixed lower length `l₁`, and fixed relator count `m`,
`smallCancProb α lam l₁ l₂ m → 1` as `l₂ → ∞`. -/
theorem tendsto_smallCancProb_of_lower (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 6) (l₁ m : ℕ) :
    Filter.Tendsto (fun l₂ ↦ smallCancProb α lam l₁ l₂ m) Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_lowerProbBound hr hlam0 hlam1 l₁ m)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop l₁] with l₂ hl₂
    exact lowerProbBound_le_smallCancProb α hr hlam0 hlam1 hl₂ m
  · exact Filter.Eventually.of_forall fun l₂ ↦ smallCancProb_le_one α lam l₁ l₂ m

end LowerProbabilityBound

end Papers.arxiv_2002_07356
