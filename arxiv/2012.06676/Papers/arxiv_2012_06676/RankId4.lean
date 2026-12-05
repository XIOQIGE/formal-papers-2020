module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Garvan, "A new approach to the Dyson
   rank conjectures", arXiv:2012.06676, https://arxiv.org/abs/2012.06676, DOI:
   https://doi.org/10.1007/s11139-021-00530-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06676.Defs
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Papers.arxiv_2012_06676.BradleyThrush
import Papers.arxiv_2012_06676.JbaPowerSeries
import Papers.arxiv_2012_06676.RankGenFuncBasic
import Papers.arxiv_2012_06676.RankLambert
import Papers.arxiv_2012_06676.RankIds24

/-!
# Hecke–Rogers Rank Identity `(eq:rankid4)`

This module establishes the fourth Hecke–Rogers identity for the two-variable Dyson rank generating
function $R(z; q)$ (Theorem `thm:rankids`, Eq. `(eq:rankid4)`) and its $z = 1$ specialization from
Frank Garvan's paper *"A new approach to the Dyson rank conjectures"* (`arXiv:2012.06676`). All
proofs use only standard Lean axioms.

## Main results

* `rankid4_analytic`: analytic form of Eq. `(eq:rankid4)` for $0 < \|q\| < 1$, $z \neq 0$, and
  $1 - z^2 q^{2n} \neq 0$ for all $n \in \mathbb{Z}$.
* `rankid4_ps`: formal power series form of Eq. `(eq:rankid4)` in `ℂ⟦X⟧` for all $z \neq 0$.
* `eq_rankid4_one`: the $z = 1$ specialization of Eq. `(eq:rankid4)` in `ℂ⟦X⟧`.
-/

namespace Papers.arxiv_2012_06676

open scoped BigOperators PowerSeries.WithPiTopology
open PowerSeries

public section

/-! ### Section 1: Arithmetic, involution, and `phi4` helpers -/

private lemma leg3_add_mul_three (n k : ℤ) : leg3 (n + 3 * k) = leg3 n := by
  simp only [leg3_def, Int.add_mul_emod_self_left]

private lemma leg3_neg (n : ℤ) : leg3 (-n) = -leg3 n := by
  rw [leg3_def, leg3_def]
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h0 | h1 | h2
  · have hn : (-n) % 3 = 0 := by omega
    simp [h0, hn]
  · have hn : (-n) % 3 = 2 := by omega
    simp [h1, hn]
  · have hn : (-n) % 3 = 1 := by omega
    simp [h2, hn]

private lemma leg3_mul_three (k : ℤ) : leg3 (3 * k) = 0 := by
  simp [leg3_def]

private lemma leg3_mul_three_add_one (k : ℤ) : leg3 (3 * k + 1) = 1 := by
  have h : (3 * k + 1) % 3 = 1 := by omega
  simp [leg3_def, h]

private lemma leg3_mul_three_add_two (k : ℤ) : leg3 (3 * k + 2) = -1 := by
  have h : (3 * k + 2) % 3 = 2 := by omega
  simp [leg3_def, h]

private lemma norm_leg3_le (n : ℤ) : ‖leg3 n‖ ≤ 1 := by
  rw [leg3_def]
  split_ifs <;> norm_num

private lemma neg_one_zpow_add_two_mul (a b : ℤ) : (-1 : ℂ) ^ (a + 2 * b) = (-1 : ℂ) ^ a := by
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
  norm_num

private lemma three_dvd_sq_sub_one {s : ℤ} (hs : s % 3 ≠ 0) : 3 ∣ s ^ 2 - 1 := by
  set k : ℤ := s / 3
  have hsd : s = 3 * k + s % 3 := by omega
  rcases (by omega : s % 3 = 1 ∨ s % 3 = 2) with h1 | h2
  · exact ⟨k * (3 * k + 2), by rw [hsd, h1]; ring⟩
  · exact ⟨(k + 1) * (3 * k + 1), by rw [hsd, h2]; ring⟩

private lemma sum_range_eq_zero_of_involution {N : ℕ} {f : ℕ → ℂ}
    (hf : ∀ n < N, f (N - 1 - n) = -f n) :
    ∑ n ∈ Finset.range N, f n = 0 := by
  have hrev : ∑ n ∈ Finset.range N, f (N - 1 - n) = ∑ n ∈ Finset.range N, f n := by
    refine Finset.sum_bij (fun n _ => N - 1 - n) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_range] at hn ⊢; omega
    · intro a ha b hb h; rw [Finset.mem_range] at ha hb; omega
    · intro b hb; rw [Finset.mem_range] at hb
      exact ⟨N - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hneg : ∑ n ∈ Finset.range N, f (N - 1 - n) = -(∑ n ∈ Finset.range N, f n) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n hn => hf n (Finset.mem_range.mp hn)
  have h2 : (2 : ℂ) * ∑ n ∈ Finset.range N, f n = 0 := by
    calc (2 : ℂ) * ∑ n ∈ Finset.range N, f n
        = (∑ n ∈ Finset.range N, f n) + (∑ n ∈ Finset.range N, f (N - 1 - n)) := by
            rw [hrev]; ring
      _ = (∑ n ∈ Finset.range N, f n) + -(∑ n ∈ Finset.range N, f n) := by rw [hneg]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private noncomputable def phi4 (q : ℂ) (s : ℤ) : ℂ :=
  (-1 : ℂ) ^ (s - 1) * leg3 s * q ^ ((s ^ 2 - 1) / 3)

private lemma phi4_neg (q : ℂ) (s : ℤ) : phi4 q (-s) = -phi4 q s := by
  simp only [phi4, leg3_neg]
  have hsign : (-1 : ℂ) ^ (-s - 1) = (-1 : ℂ) ^ (s - 1) := by
    rw [show -s - 1 = (s - 1) + 2 * (-s) by ring, neg_one_zpow_add_two_mul]
  have hsq : (-s) ^ 2 - 1 = s ^ 2 - 1 := by ring
  rw [hsign, hsq]
  ring

private lemma summable_phi4_shift {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (c : ℤ) :
    Summable fun n : ℕ => phi4 q ((n : ℤ) + c) := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  let N : ℕ := 2 * c.natAbs + 6
  rw [← summable_nat_add_iff N]
  have hgeom : Summable fun k : ℕ => ‖q‖ ^ (k + N) :=
    (summable_nat_add_iff N).mpr (summable_geometric_of_lt_one hqpos.le hq1)
  refine Summable.of_norm_bounded hgeom fun k => ?_
  set n : ℕ := k + N
  have hexp : (n : ℤ) ≤ (((n : ℤ) + c) ^ 2 - 1) / 3 := by
    have hc : -(c.natAbs : ℤ) ≤ c := by rcases Int.natAbs_eq c with h | h <;> omega
    have hnN : (2 * c.natAbs + 6 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.le_add_left N k
    have hge : 6 ≤ (n : ℤ) + c := by omega
    have h1 : (n : ℤ) ≤ 2 * ((n : ℤ) + c) - 6 := by omega
    have hmul : 3 * (n : ℤ) ≤ ((n : ℤ) + c) ^ 2 - 1 := by nlinarith
    exact Int.le_ediv_of_mul_le (by decide) (by linarith)
  rw [phi4, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow]
  calc ‖leg3 ((n : ℤ) + c)‖ * ‖q‖ ^ ((((n : ℤ) + c) ^ 2 - 1) / 3)
      ≤ 1 * ‖q‖ ^ (n : ℤ) := by
        refine mul_le_mul (norm_leg3_le _) ?_ (zpow_nonneg hqpos.le _) zero_le_one
        exact zpow_le_zpow_right_of_le_one₀ hqpos hq1.le hexp
    _ = ‖q‖ ^ n := by rw [one_mul, zpow_natCast]

private lemma tsum_phi4_sub {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (K : ℕ) :
    (∑' n : ℕ, phi4 q ((n : ℤ) - (K : ℤ))) = ∑' r : ℕ, phi4 q ((r : ℤ) + (K : ℤ) + 1) := by
  have hs : Summable fun n : ℕ => phi4 q ((n : ℤ) - (K : ℤ)) := by
    simpa [sub_eq_add_neg] using summable_phi4_shift hq0 hq1 (-(K : ℤ))
  rw [← hs.sum_add_tsum_nat_add (2 * K + 1)]
  have hzero : ∑ n ∈ Finset.range (2 * K + 1), phi4 q ((n : ℤ) - (K : ℤ)) = 0 := by
    refine sum_range_eq_zero_of_involution fun n hn => ?_
    have hcast : ((2 * K + 1 - 1 - n : ℕ) : ℤ) - (K : ℤ) = -((n : ℤ) - (K : ℤ)) := by
      omega
    rw [hcast, phi4_neg]
  rw [hzero, zero_add]
  refine tsum_congr fun r => ?_
  congr 1
  push_cast
  ring

private noncomputable def h4Base (q : ℂ) (s j : ℕ) : ℂ :=
  if 3 * j + 2 ≤ 2 * s then
    phi4 q (s : ℤ) * q ^ (-((j * (j + 1) / 2 : ℕ) : ℤ))
  else 0

private lemma tsum_h4Base_shift {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (j M : ℕ)
    (hM : ∀ s : ℕ, 3 * j + 2 ≤ 2 * s ↔ M ≤ s) :
    (∑' s : ℕ, h4Base q s j) =
      (∑' r : ℕ, phi4 q ((r : ℤ) + (M : ℤ))) * q ^ (-((j * (j + 1) / 2 : ℕ) : ℤ)) := by
  have hs : Summable fun s : ℕ => h4Base q s j := by
    rw [← summable_nat_add_iff M]
    refine ((summable_phi4_shift hq0 hq1 (M : ℤ)).mul_right
      (q ^ (-((j * (j + 1) / 2 : ℕ) : ℤ)))).congr fun r => ?_
    have hle : 3 * j + 2 ≤ 2 * (r + M) := (hM _).mpr (Nat.le_add_left M r)
    simp only [h4Base, ite_eq_left_iff.mpr fun h => absurd hle h, Nat.cast_add]
  rw [← hs.sum_add_tsum_nat_add M]
  have hpre : ∑ s ∈ Finset.range M, h4Base q s j = 0 :=
    Finset.sum_eq_zero fun s hs' => by
      have hnot : ¬ 3 * j + 2 ≤ 2 * s := by
        rw [hM]; rw [Finset.mem_range] at hs'; omega
      simp [h4Base, hnot]
  rw [hpre, zero_add, ← tsum_mul_right]
  refine tsum_congr fun r => ?_
  have hle : 3 * j + 2 ≤ 2 * (r + M) := (hM _).mpr (Nat.le_add_left M r)
  simp only [h4Base, ite_eq_left_iff.mpr fun h => absurd hle h, Nat.cast_add]

private lemma tsum_h4Base_even {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (k : ℕ) :
    (∑' s : ℕ, h4Base q s (2 * k)) =
      (∑' r : ℕ, phi4 q ((r : ℤ) + 3 * (k : ℤ) + 1)) *
        q ^ (-(((2 * k) * (2 * k + 1) / 2 : ℕ) : ℤ)) := by
  rw [tsum_h4Base_shift hq0 hq1 (2 * k) (3 * k + 1) (fun s => by omega)]
  congr 1

private lemma tsum_h4Base_odd {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (k : ℕ) :
    (∑' s : ℕ, h4Base q s (2 * k + 1)) =
      (∑' r : ℕ, phi4 q ((r : ℤ) + 3 * (k : ℤ) + 3)) *
        q ^ (-(((2 * k + 1) * (2 * k + 2) / 2 : ℕ) : ℤ)) := by
  rw [tsum_h4Base_shift hq0 hq1 (2 * k + 1) (3 * k + 3) (fun s => by omega)]
  congr 1

private lemma summable_norm_h4Base_mul_pow {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {R : ℝ} (hR1 : 1 ≤ R) :
    Summable fun p : ℕ × ℕ => ‖h4Base q p.1 p.2‖ * R ^ (p.2 + 1) := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  refine (summable_prod_of_nonneg fun _ => by positivity).mpr ⟨fun s => ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := Finset.range (s + 1)) fun j hj => ?_
    have hnot : ¬ 3 * j + 2 ≤ 2 * s := by simp only [Finset.mem_range] at hj; omega
    simp [h4Base, hnot]
  · rw [← summable_nat_add_iff 9]
    have hmaj : Summable fun k : ℕ =>
        R * (‖q‖ ^ ((k + 9) ^ 2 / 9) * (2 * R) ^ (k + 9)) := by
      have h1 :
          Summable fun s : ℕ => ‖q‖ ^ (if s < 9 then s ^ 2 else s ^ 2 / 9) * (2 * R) ^ s :=
        summable_quad_exp_mul_pow (norm_nonneg q) hq1 (by positivity)
          (by decide : 0 < 18) fun s => by
          split_ifs with hs
          · nlinarith
          · have hmod : s ^ 2 % 9 < 9 := Nat.mod_lt _ (by decide)
            have hdiv : 9 * (s ^ 2 / 9) + s ^ 2 % 9 = s ^ 2 := Nat.div_add_mod (s ^ 2) 9
            nlinarith
      have h2 : Summable fun k : ℕ => ‖q‖ ^ ((k + 9) ^ 2 / 9) * (2 * R) ^ (k + 9) :=
        ((summable_nat_add_iff 9).mpr h1).congr fun k => by
          have hnot : ¬ k + 9 < 9 := by omega
          simp [hnot]
      exact h2.mul_left R
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) (fun k => ?_) hmaj
    set s : ℕ := k + 9
    rw [tsum_eq_sum (s := Finset.range (s + 1)) fun j hj => by
      have hnot : ¬ 3 * j + 2 ≤ 2 * s := by simp only [Finset.mem_range] at hj; omega
      simp [h4Base, hnot]]
    have hterm : ∀ j ∈ Finset.range (s + 1),
        ‖h4Base q s j‖ * R ^ (j + 1) ≤ ‖q‖ ^ (s ^ 2 / 9) * (R * R ^ s) := by
      intro j _
      simp only [h4Base]
      split_ifs with hle
      · by_cases hl : leg3 (s : ℤ) = 0
        · simp only [phi4, hl, mul_zero, zero_mul, norm_zero]
          positivity
        · have hndvd : (s : ℤ) % 3 ≠ 0 := fun h0 => hl (by simp [leg3_def, h0])
          obtain ⟨u, hu⟩ := three_dvd_sq_sub_one hndvd
          obtain ⟨v, hv⟩ := (Nat.even_mul_succ_self j).two_dvd
          have hexp_ge :
              ((s ^ 2 / 9 : ℕ) : ℤ) ≤
                ((s : ℤ) ^ 2 - 1) / 3 - ((j * (j + 1) / 2 : ℕ) : ℤ) := by
            have hv' : j * (j + 1) / 2 = v := by omega
            have hvZ : (j : ℤ) * ((j : ℤ) + 1) = 2 * (v : ℤ) := by exact_mod_cast hv
            have hdiv9 : 9 * ((s ^ 2 / 9 : ℕ) : ℤ) ≤ (s : ℤ) ^ 2 := by
              exact_mod_cast Nat.mul_div_le (s ^ 2) 9
            have hleZ : 3 * (j : ℤ) + 2 ≤ 2 * (s : ℤ) := by exact_mod_cast hle
            have hs9 : (9 : ℤ) ≤ (s : ℤ) := by omega
            rw [hu, hv', Int.mul_ediv_cancel_left _ (by norm_num)]
            nlinarith
          have hexp_nn : 0 ≤ ((s : ℤ) ^ 2 - 1) / 3 - ((j * (j + 1) / 2 : ℕ) : ℤ) :=
            le_trans (Int.natCast_nonneg _) hexp_ge
          have hrew : phi4 q (s : ℤ) * q ^ (-((j * (j + 1) / 2 : ℕ) : ℤ)) =
              (-1 : ℂ) ^ ((s : ℤ) - 1) * leg3 (s : ℤ) *
                q ^ (((s : ℤ) ^ 2 - 1) / 3 - ((j * (j + 1) / 2 : ℕ) : ℤ)) := by
            rw [phi4, mul_assoc, ← zpow_add₀ hq0, ← sub_eq_add_neg]
          rw [hrew, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
            norm_zpow]
          have hqpow :
              ‖q‖ ^ (((s : ℤ) ^ 2 - 1) / 3 - ((j * (j + 1) / 2 : ℕ) : ℤ)) ≤ ‖q‖ ^ (s ^ 2 / 9) := by
            rw [← Int.toNat_of_nonneg hexp_nn, zpow_natCast]
            exact pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)
          have hRpow : R ^ (j + 1) ≤ R * R ^ s := by
            rw [pow_succ', mul_comm]
            have hjs : j ≤ s := by omega
            calc R ^ j * R = R * R ^ j := by ring
              _ ≤ R * R ^ s := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 hjs) hR0
          calc ‖leg3 (s : ℤ)‖ *
                  ‖q‖ ^ (((s : ℤ) ^ 2 - 1) / 3 - ((j * (j + 1) / 2 : ℕ) : ℤ)) * R ^ (j + 1)
              ≤ 1 * ‖q‖ ^ (s ^ 2 / 9) * (R * R ^ s) := by
                refine mul_le_mul (mul_le_mul (norm_leg3_le _) hqpow
                  (zpow_nonneg (norm_nonneg q) _) zero_le_one) hRpow (by positivity) (by positivity)
            _ = ‖q‖ ^ (s ^ 2 / 9) * (R * R ^ s) := by rw [one_mul]
      · rw [norm_zero, zero_mul]; positivity
    calc ∑ j ∈ Finset.range (s + 1), ‖h4Base q s j‖ * R ^ (j + 1)
        ≤ ∑ _j ∈ Finset.range (s + 1), ‖q‖ ^ (s ^ 2 / 9) * (R * R ^ s) := Finset.sum_le_sum hterm
      _ = ((s + 1 : ℕ) : ℝ) * (‖q‖ ^ (s ^ 2 / 9) * (R * R ^ s)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ s * (‖q‖ ^ (s ^ 2 / 9) * (R * R ^ s)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Nat.lt_two_pow_self (n := s))
      _ = R * (‖q‖ ^ (s ^ 2 / 9) * (2 * R) ^ s) := by rw [mul_pow]; ring

private lemma summable_sum_of_inl_inr {α β : Type*} {f : α ⊕ β → ℂ}
    (h1 : Summable (f ∘ Sum.inl)) (h2 : Summable (f ∘ Sum.inr)) : Summable f := by
  let f1 : α ⊕ β → ℂ := Sum.elim (fun a => f (Sum.inl a)) (fun _ => 0)
  let f2 : α ⊕ β → ℂ := Sum.elim (fun _ => 0) (fun b => f (Sum.inr b))
  have hf1 : Summable f1 := (Function.Injective.summable_iff Sum.inl_injective fun x hx => by
    rcases x with a | b
    · exact absurd ⟨a, rfl⟩ hx
    · rfl).mp h1
  have hf2 : Summable f2 := (Function.Injective.summable_iff Sum.inr_injective fun x hx => by
    rcases x with a | b
    · rfl
    · exact absurd ⟨b, rfl⟩ hx).mp h2
  exact (hf1.add hf2).congr fun x => by rcases x with a | b <;> simp [f1, f2]

private def equivNonposPos : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim (fun k => -(k : ℤ)) (fun k => (k : ℤ) + 1)
  invFun := fun m => if m ≤ 0 then Sum.inl (-m).toNat else Sum.inr (m - 1).toNat
  left_inv := fun x => by
    rcases x with k | k
    · simp
    · have hnot : ¬ (k : ℤ) + 1 ≤ 0 := by omega
      simp [hnot]
  right_inv := fun m => by dsimp only; split_ifs with hm <;> simp <;> omega

private def equivNonnegNeg : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim (fun k => (k : ℤ)) (fun k => -((k : ℤ) + 1))
  invFun := fun m => if 0 ≤ m then Sum.inl m.toNat else Sum.inr (-m - 1).toNat
  left_inv := fun x => by
    rcases x with k | k
    · simp
    · simp; omega
  right_inv := fun m => by dsimp only; split_ifs with hm <;> simp <;> omega

private lemma tsum_int_split_nonpos_pos {f : ℤ → ℂ} (hf : Summable f) :
    (∑' m : ℤ, f m) = (∑' k : ℕ, f (-(k : ℤ))) + ∑' k : ℕ, f ((k : ℤ) + 1) := by
  have h := equivNonposPos.summable_iff.mpr hf
  rw [← equivNonposPos.tsum_eq f]
  exact Summable.tsum_sum (h.comp_injective Sum.inl_injective) (h.comp_injective Sum.inr_injective)

private lemma tsum_int_split_nonneg_neg {f : ℤ → ℂ} (hf : Summable f) :
    (∑' m : ℤ, f m) = (∑' k : ℕ, f (k : ℤ)) + ∑' k : ℕ, f (-((k : ℤ) + 1)) := by
  have h := equivNonnegNeg.summable_iff.mpr hf
  rw [← equivNonnegNeg.tsum_eq f]
  exact Summable.tsum_sum (h.comp_injective Sum.inl_injective) (h.comp_injective Sum.inr_injective)

private lemma tsum_nat_split_even_odd {f : ℕ → ℂ} (hf : Summable f) :
    (∑' j : ℕ, f j) = (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) := by
  let e : ℕ ⊕ ℕ ≃ ℕ :=
    { toFun := Sum.elim (fun k => 2 * k) (fun k => 2 * k + 1)
      invFun := fun j => if j % 2 = 0 then Sum.inl (j / 2) else Sum.inr (j / 2)
      left_inv := fun x => by rcases x with k | k <;> simp; omega
      right_inv := fun j => by dsimp only; split_ifs with hj <;> simp <;> omega }
  have h := e.summable_iff.mpr hf
  rw [← e.tsum_eq f]
  exact Summable.tsum_sum (h.comp_injective Sum.inl_injective) (h.comp_injective Sum.inr_injective)

private lemma jTheta_cube_term_eq_phi4 {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (m : ℤ) (n : ℕ) {δ : ℤ} (hδ : δ = 0 ∨ δ = 1) :
    (TauCeti.qPochhammerInf q q)⁻¹ *
        ((-1 : ℂ) ^ (m + (n : ℤ)) * (q ^ 2) ^ (((n : ℤ) - m) * ((n : ℤ) - m + 1) / 2) *
          jTheta (q ^ (-2 * (n : ℤ) + δ)) (q ^ 3)) =
      phi4 q ((n : ℤ) - 3 * m + δ) * q ^ (-(m * (2 * m + 1 - 2 * δ))) := by
  have hqInf : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1
  have hq2p : (q ^ 2) ^ (((n : ℤ) - m) * ((n : ℤ) - m + 1) / 2) =
      q ^ (((n : ℤ) - m) * ((n : ℤ) - m + 1)) := by
    obtain ⟨u, hu⟩ := (Int.even_mul_succ_self ((n : ℤ) - m)).two_dvd
    rw [← zpow_natCast q 2, ← zpow_mul, hu, Int.mul_ediv_cancel_left _ (by norm_num)]
    push_cast; rfl
  rw [hq2p, jTheta_q_pow_cube hq0 hq1 (-2 * (n : ℤ) + δ), phi4]
  have hleg : leg3 (-2 * (n : ℤ) + δ) = leg3 ((n : ℤ) - 3 * m + δ) := by
    rw [show -2 * (n : ℤ) + δ = ((n : ℤ) - 3 * m + δ) + 3 * (m - (n : ℤ)) by ring,
      leg3_add_mul_three]
  rw [hleg]
  by_cases hl : leg3 ((n : ℤ) - 3 * m + δ) = 0
  · simp only [hl, mul_zero, zero_mul]
  · set s : ℤ := (n : ℤ) - 3 * m + δ
    have hs_ndvd : s % 3 ≠ 0 := fun h0 => hl (by simp [leg3_def, h0])
    obtain ⟨u, hu⟩ := three_dvd_sq_sub_one hs_ndvd
    have h6 : 6 ∣ (-2 * (n : ℤ) + δ - 1) * (-2 * (n : ℤ) + δ - 2) := by
      set k : ℤ := (n : ℤ) / 3
      have hnd : (n : ℤ) = 3 * k + (n : ℤ) % 3 := by omega
      rcases hδ with rfl | rfl
      · rcases (by omega : (n : ℤ) % 3 = 1 ∨ (n : ℤ) % 3 = 2) with h1 | h2
        · exact ⟨(2 * k + 1) * (3 * k + 2), by rw [hnd, h1]; ring⟩
        · exact ⟨(6 * k + 5) * (k + 1), by rw [hnd, h2]; ring⟩
      · rcases (by omega : (n : ℤ) % 3 = 0 ∨ (n : ℤ) % 3 = 1) with h0 | h1
        · exact ⟨k * (6 * k + 1), by rw [hnd, h0]; ring⟩
        · exact ⟨(3 * k + 1) * (2 * k + 1), by rw [hnd, h1]; ring⟩
    obtain ⟨t, ht⟩ := h6
    have hexp :
        ((n : ℤ) - m) * ((n : ℤ) - m + 1) +
            -((-2 * (n : ℤ) + δ - 1) * (-2 * (n : ℤ) + δ - 2)) / 6 =
          (s ^ 2 - 1) / 3 + -(m * (2 * m + 1 - 2 * δ)) := by
      have hnum : -((-2 * (n : ℤ) + δ - 1) * (-2 * (n : ℤ) + δ - 2)) = 6 * (-t) := by nlinarith
      rw [hnum, hu, Int.mul_ediv_cancel_left _ (by norm_num),
        Int.mul_ediv_cancel_left _ (by norm_num)]
      rcases hδ with rfl | rfl <;> nlinarith
    have hsign :
        (-1 : ℂ) ^ (m + (n : ℤ)) * (-1 : ℂ) ^ (-2 * (n : ℤ) + δ + 1) = (-1 : ℂ) ^ (s - 1) := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
        show m + (n : ℤ) + (-2 * (n : ℤ) + δ + 1) = (s - 1) + 2 * (2 * m - (n : ℤ) + 1) by omega,
        neg_one_zpow_add_two_mul]
    calc (TauCeti.qPochhammerInf q q)⁻¹ *
            ((-1 : ℂ) ^ (m + (n : ℤ)) * q ^ (((n : ℤ) - m) * ((n : ℤ) - m + 1)) *
              ((-1 : ℂ) ^ (-2 * (n : ℤ) + δ + 1) * leg3 s *
                q ^ (-((-2 * (n : ℤ) + δ - 1) * (-2 * (n : ℤ) + δ - 2)) / 6) *
                TauCeti.qPochhammerInf q q))
        = ((-1 : ℂ) ^ (m + (n : ℤ)) * (-1 : ℂ) ^ (-2 * (n : ℤ) + δ + 1)) * leg3 s *
            (q ^ (((n : ℤ) - m) * ((n : ℤ) - m + 1)) *
              q ^ (-((-2 * (n : ℤ) + δ - 1) * (-2 * (n : ℤ) + δ - 2)) / 6)) *
            ((TauCeti.qPochhammerInf q q)⁻¹ * TauCeti.qPochhammerInf q q) := by ring
      _ = (-1 : ℂ) ^ (s - 1) * leg3 s * q ^ ((s ^ 2 - 1) / 3) *
            q ^ (-(m * (2 * m + 1 - 2 * δ))) := by
          rw [hsign, ← zpow_add₀ hq0, hexp, zpow_add₀ hq0, inv_mul_cancel₀ hqInf, mul_one]; ring

/-! ### Section 2: Analytic proof of Eq. `(eq:rankid4)` -/

/-- Analytic Hecke–Rogers identity Eq. `(eq:rankid4)` (`arXiv:2012.06676`, Theorem `thm:rankids`).
-/
theorem rankid4_analytic {z q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0)
    (hz : ∀ n : ℤ, 1 - z ^ 2 * q ^ (2 * n) ≠ 0) :
    (1 + z) * TauCeti.qPochhammerInf (z ^ 2 * q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (z⁻¹ ^ 2 * q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * rankGen z q =
      (∑' n : ℕ, ∑ j ∈ Finset.range (2 * n + 1),
        (-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ))) *
          q ^ (3 * n ^ 2 + 2 * n - j * (j + 1) / 2)) -
      (∑' n : ℕ, if n = 0 then 0 else ∑ j ∈ Finset.range (2 * n - 1),
        (-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ))) *
          q ^ (3 * n ^ 2 - 2 * n - j * (j + 1) / 2)) := by
  have hq2_0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hq3_0 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have hq2_1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by decide)
  have hq3_1 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by decide)
  have hz2_0 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
  have hz_factor : ∀ n : ℤ, 1 - z ^ 2 * q ^ (2 * n) = (1 - z * q ^ n) * (1 + z * q ^ n) := by
    intro n
    have hpow : q ^ (2 * n) = (q ^ n) ^ 2 := by
      rw [← zpow_natCast (q ^ n) 2, ← zpow_mul]; congr 1; ring
    rw [hpow]; ring
  have hz_ne1 : ∀ n : ℤ, z * q ^ n ≠ 1 := fun n h =>
    hz n (by rw [hz_factor n, h, sub_self, zero_mul])
  have hlam := rankGen_eq_lambert hq1 hz0 hz_ne1
  have hj_prod : jTheta (z ^ 2) (q ^ 2) =
      (1 - z) * ((1 + z) * TauCeti.qPochhammerInf (z ^ 2 * q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (z⁻¹ ^ 2 * q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
    rw [jTheta_eq_prod hq2_1, TauCeti.qPochhammerInf_eq_mul_shift hq2_1 (z ^ 2), inv_pow,
      mul_comm (q ^ 2) (z ^ 2)⁻¹]
    ring
  have hpk : ‖q ^ 3 * (q ^ 2) ^ (-(1 ^ 2 : ℤ))‖ < 1 := by
    have hrew : q ^ 3 * (q ^ 2) ^ (-(1 ^ 2 : ℤ)) = q := by
      rw [show -(1 ^ 2 : ℤ) = -1 by norm_num, zpow_neg_one]
      field_simp [hq0]
    rw [hrew]; exact hq1
  have hy_cond : ∀ n : ℤ, 1 - z ^ 2 * (q ^ 2) ^ ((1 : ℤ) * n) ≠ 0 := fun n => by
    have hpow : (q ^ 2) ^ ((1 : ℤ) * n) = q ^ (2 * n) := by
      rw [one_mul, ← zpow_natCast q 2, ← zpow_mul]; rfl
    rw [hpow]; exact hz n
  have hbt1 := bradleyThrush_thm7_5 (k := 1) hq3_0 hq2_0 (inv_ne_zero hq0) hz2_0
    hq3_1 hq2_1 one_pos hpk hy_cond
  have hbt2 := bradleyThrush_thm7_5 (k := 1) hq3_0 hq2_0 one_ne_zero hz2_0
    hq3_1 hq2_1 one_pos hpk hy_cond
  have hsum1 := summable_bradleyThrush_lhs (k := 1) hq2_0 hq3_1 hq2_1 one_pos hy_cond (x := q⁻¹)
  have hsum2 := (summable_bradleyThrush_lhs (k := 1) hq2_0 hq3_1 hq2_1 one_pos hy_cond
    (x := 1)).mul_left z
  simp only [Nat.cast_one] at hbt1 hbt2 hsum1 hsum2
  have hlhs_split :
      (1 + z) * TauCeti.qPochhammerInf (z ^ 2 * q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (z⁻¹ ^ 2 * q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * rankGen z q =
        (TauCeti.qPochhammerInf q q)⁻¹ *
          ((jTheta (z ^ 2) (q ^ 2) *
              ∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n + 1) / 2) * (q⁻¹) ^ n /
                (1 - z ^ 2 * (q ^ 2) ^ ((1 : ℤ) * n))) +
            z * (jTheta (z ^ 2) (q ^ 2) *
              ∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n + 1) / 2) * (1 : ℂ) ^ n /
                (1 - z ^ 2 * (q ^ 2) ^ ((1 : ℤ) * n)))) := by
    have hts :
        (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) / (1 - z * q ^ n)) =
          (∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n + 1) / 2) * (q⁻¹) ^ n /
              (1 - z ^ 2 * (q ^ 2) ^ ((1 : ℤ) * n))) +
            z * (∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n + 1) / 2) * (1 : ℂ) ^ n /
              (1 - z ^ 2 * (q ^ 2) ^ ((1 : ℤ) * n))) := by
      rw [← tsum_mul_left, ← hsum1.tsum_add hsum2]
      refine tsum_congr fun n => ?_
      have hden : (q ^ 2) ^ ((1 : ℤ) * n) = q ^ (2 * n) := by
        rw [one_mul, ← zpow_natCast q 2, ← zpow_mul]; rfl
      have h2a : 2 ∣ n * (3 * n + 1) := by
        rcases Int.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (6 * t + 1), by ring⟩
        · exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
      have h2b : 2 ∣ n * (n + 1) := (Int.even_mul_succ_self n).two_dvd
      obtain ⟨ta, hta⟩ := h2a; obtain ⟨tb, htb⟩ := h2b
      have hnum1 : (q ^ 3) ^ (n * (n + 1) / 2) * (q⁻¹) ^ n = q ^ (n * (3 * n + 1) / 2) := by
        rw [← zpow_natCast q 3, ← zpow_mul, inv_zpow, ← zpow_neg, ← zpow_add₀ hq0]
        congr 1
        rw [hta, htb, Int.mul_ediv_cancel_left _ (by norm_num),
          Int.mul_ediv_cancel_left _ (by norm_num)]
        push_cast; linarith
      have hnum2 : (q ^ 3) ^ (n * (n + 1) / 2) * (1 : ℂ) ^ n =
          q ^ (n * (3 * n + 1) / 2) * q ^ n := by
        rw [one_zpow, mul_one, ← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hq0]
        congr 1
        rw [hta, htb, Int.mul_ediv_cancel_left _ (by norm_num),
          Int.mul_ediv_cancel_left _ (by norm_num)]
        push_cast; linarith
      have h1zq : 1 - z * q ^ n ≠ 0 := sub_ne_zero.mpr (hz_ne1 n).symm
      rw [hden, mul_assoc ((-1 : ℂ) ^ n), hnum1, mul_assoc ((-1 : ℂ) ^ n), hnum2, hz_factor n]
      have h1pzq : 1 + z * q ^ n ≠ 0 := fun h => hz n (by rw [hz_factor n, h, mul_zero])
      field_simp [h1zq, h1pzq]
    rw [hlam, hts, div_eq_mul_inv]
    set P := (1 + z) * TauCeti.qPochhammerInf (z ^ 2 * q ^ 2) (q ^ 2) *
      TauCeti.qPochhammerInf (z⁻¹ ^ 2 * q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)
    have hP : P * (1 - z) = jTheta (z ^ 2) (q ^ 2) := by rw [hj_prod]; ring
    linear_combination (TauCeti.qPochhammerInf q q)⁻¹ *
      ((∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n + 1) / 2) * (q⁻¹) ^ n /
          (1 - z ^ 2 * (q ^ 2) ^ ((1 : ℤ) * n))) +
        z * (∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n + 1) / 2) * (1 : ℂ) ^ n /
          (1 - z ^ 2 * (q ^ 2) ^ ((1 : ℤ) * n)))) * hP
  rw [hlhs_split, hbt1, hbt2, mul_add, ← tsum_mul_left, ← mul_assoc, ← tsum_mul_left]
  -- Step 2: Simplify both sums using `jTheta_cube_term_eq_phi4`
  have hpartA :
      (∑' m : ℤ,
        (TauCeti.qPochhammerInf q q)⁻¹ *
          ((∑' n : ℕ, (-1 : ℂ) ^ (m + (n : ℤ)) *
              (q ^ 2) ^ (((n : ℤ) - m) * ((n : ℤ) - m + 1) / 2) *
              jTheta ((q ^ 2) ^ (-((1 : ℤ) * (n : ℤ))) * (q⁻¹)⁻¹) (q ^ 3)) * (z ^ 2) ^ m)) =
      ∑' m : ℤ,
        ((∑' n : ℕ, phi4 q ((n : ℤ) - 3 * m + 1)) * q ^ (-(m * (2 * m - 1)))) *
          z ^ (2 * m) := by
    refine tsum_congr fun m => ?_
    have hzpow : (z ^ 2) ^ m = z ^ (2 * m) := by rw [← zpow_natCast z 2, ← zpow_mul]; rfl
    rw [hzpow, ← mul_assoc]
    congr 1
    rw [← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    have harg : (q ^ 2) ^ (-((1 : ℤ) * (n : ℤ))) * (q⁻¹)⁻¹ = q ^ (-2 * (n : ℤ) + 1) := by
      rw [inv_inv, one_mul, ← zpow_natCast q 2, ← zpow_mul, ← zpow_add_one₀ hq0]
      congr 1; ring
    rw [harg, jTheta_cube_term_eq_phi4 hq0 hq1 m n (Or.inr rfl)]
    congr 2; ring
  have hpartB :
      (∑' m : ℤ,
        (TauCeti.qPochhammerInf q q)⁻¹ * z *
          ((∑' n : ℕ, (-1 : ℂ) ^ (m + (n : ℤ)) *
              (q ^ 2) ^ (((n : ℤ) - m) * ((n : ℤ) - m + 1) / 2) *
              jTheta ((q ^ 2) ^ (-((1 : ℤ) * (n : ℤ))) * (1 : ℂ)⁻¹) (q ^ 3)) * (z ^ 2) ^ m)) =
      ∑' m : ℤ,
        ((∑' n : ℕ, phi4 q ((n : ℤ) - 3 * m)) * q ^ (-(m * (2 * m + 1)))) *
          z ^ (2 * m + 1) := by
    refine tsum_congr fun m => ?_
    have hzpow : z * (z ^ 2) ^ m = z ^ (2 * m + 1) := by
      rw [← zpow_natCast z 2, ← zpow_mul, zpow_add_one₀ hz0]; ring
    have hrearr : ∀ A B : ℂ, (TauCeti.qPochhammerInf q q)⁻¹ * z * (A * B) =
        ((TauCeti.qPochhammerInf q q)⁻¹ * A) * (z * B) := fun _ _ => by ring
    rw [hrearr, hzpow]
    congr 1
    rw [← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    have harg : (q ^ 2) ^ (-((1 : ℤ) * (n : ℤ))) * (1 : ℂ)⁻¹ = q ^ (-2 * (n : ℤ) + 0) := by
      rw [inv_one, mul_one, one_mul, add_zero, ← zpow_natCast q 2, ← zpow_mul]; congr 1; ring
    rw [harg, jTheta_cube_term_eq_phi4 hq0 hq1 m n (Or.inl rfl)]
    simp only [add_zero, mul_zero, sub_zero]
  rw [hpartA, hpartB]
  -- Step 3: Express all four halves via `h4Base` and recombine into `∑' j, ∑' s, h4Term`
  set R : ℝ := max (max ‖z‖ ‖z‖⁻¹) 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hz_pos_le : ∀ j : ℕ, ‖z ^ ((j : ℤ) + 1)‖ ≤ R ^ (j + 1) := fun j => by
    rw [norm_zpow, show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    exact pow_le_pow_left₀ (norm_nonneg z)
      ((le_max_left ‖z‖ ‖z‖⁻¹).trans (le_max_left _ 1)) _
  have hz_neg_le : ∀ j : ℕ, ‖z ^ (-(j : ℤ))‖ ≤ R ^ (j + 1) := fun j => by
    rw [norm_zpow, zpow_neg, zpow_natCast, ← inv_pow]
    calc (‖z‖⁻¹) ^ j ≤ R ^ j := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg z))
          ((le_max_right ‖z‖ ‖z‖⁻¹).trans (le_max_left _ 1)) _
      _ ≤ R ^ (j + 1) := pow_le_pow_right₀ hR1 (Nat.le_succ j)
  have hbase_sum := summable_norm_h4Base_mul_pow hq0 hq1 hR1
  have hsum_pos : Summable fun p : ℕ × ℕ => ‖h4Base q p.1 p.2 * z ^ ((p.2 : ℤ) + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hz_pos_le p.2) (norm_nonneg _)) hbase_sum
  have hsum_neg : Summable fun p : ℕ × ℕ => ‖h4Base q p.1 p.2 * z ^ (-(p.2 : ℤ))‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hz_neg_le p.2) (norm_nonneg _)) hbase_sum
  have hsum_j_pos : Summable fun j : ℕ => (∑' s : ℕ, h4Base q s j) * z ^ ((j : ℤ) + 1) :=
    hsum_pos.of_norm.prod_symm.prod.congr fun j => by
      simpa only [Prod.swap_prod_mk] using (tsum_mul_right (f := fun s => h4Base q s j)
        (a := z ^ ((j : ℤ) + 1)))
  have hsum_j_neg : Summable fun j : ℕ => (∑' s : ℕ, h4Base q s j) * z ^ (-(j : ℤ)) :=
    hsum_neg.of_norm.prod_symm.prod.congr fun j => by
      simpa only [Prod.swap_prod_mk] using (tsum_mul_right (f := fun s => h4Base q s j)
        (a := z ^ (-(j : ℤ))))
  have hdiv_even : ∀ k : ℕ, (2 * k) * (2 * k + 1) / 2 = k * (2 * k + 1) := fun k => by
    rw [show (2 * k) * (2 * k + 1) = 2 * (k * (2 * k + 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  have hdiv_odd : ∀ k : ℕ, (2 * k + 1) * (2 * k + 2) / 2 = (2 * k + 1) * (k + 1) := fun k => by
    rw [show (2 * k + 1) * (2 * k + 2) = 2 * ((2 * k + 1) * (k + 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  have hA_neg : ∀ k : ℕ,
      ((∑' n : ℕ, phi4 q ((n : ℤ) - 3 * (-(k : ℤ)) + 1)) *
          q ^ (-((-(k : ℤ)) * (2 * (-(k : ℤ)) - 1)))) * z ^ (2 * (-(k : ℤ))) =
        (∑' s : ℕ, h4Base q s (2 * k)) * z ^ (-((2 * k : ℕ) : ℤ)) := fun k => by
    rw [tsum_h4Base_even hq0 hq1 k, hdiv_even]
    have h1 : ∀ n : ℕ, (n : ℤ) - 3 * (-(k : ℤ)) + 1 = (n : ℤ) + 3 * (k : ℤ) + 1 := fun n => by ring
    have h2 : -((-(k : ℤ)) * (2 * (-(k : ℤ)) - 1)) = -((k * (2 * k + 1) : ℕ) : ℤ) := by
      push_cast; ring
    have h3 : 2 * (-(k : ℤ)) = -((2 * k : ℕ) : ℤ) := by push_cast; ring
    simp_rw [h1]; rw [h2, h3]
  have hA_pos : ∀ k : ℕ,
      ((∑' n : ℕ, phi4 q ((n : ℤ) - 3 * ((k : ℤ) + 1) + 1)) *
          q ^ (-(((k : ℤ) + 1) * (2 * ((k : ℤ) + 1) - 1)))) * z ^ (2 * ((k : ℤ) + 1)) =
        (∑' s : ℕ, h4Base q s (2 * k + 1)) * z ^ (((2 * k + 1 : ℕ) : ℤ) + 1) := fun k => by
    rw [tsum_h4Base_odd hq0 hq1 k, hdiv_odd]
    have h1 : (∑' n : ℕ, phi4 q ((n : ℤ) - 3 * ((k : ℤ) + 1) + 1)) =
        ∑' r : ℕ, phi4 q ((r : ℤ) + 3 * (k : ℤ) + 3) := by
      have hrew : ∀ n : ℕ, (n : ℤ) - 3 * ((k : ℤ) + 1) + 1 = (n : ℤ) - ((3 * k + 2 : ℕ) : ℤ) :=
        fun n => by push_cast; ring
      simp_rw [hrew]
      rw [tsum_phi4_sub hq0 hq1 (3 * k + 2)]
      exact tsum_congr fun r => congrArg (phi4 q) (by push_cast; ring)
    have h2 : -(((k : ℤ) + 1) * (2 * ((k : ℤ) + 1) - 1)) = -(((2 * k + 1) * (k + 1) : ℕ) : ℤ) := by
      push_cast; ring
    have h3 : 2 * ((k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [h1, h2, h3]
  have hB_nonneg : ∀ k : ℕ,
      ((∑' n : ℕ, phi4 q ((n : ℤ) - 3 * (k : ℤ))) *
          q ^ (-((k : ℤ) * (2 * (k : ℤ) + 1)))) * z ^ (2 * (k : ℤ) + 1) =
        (∑' s : ℕ, h4Base q s (2 * k)) * z ^ (((2 * k : ℕ) : ℤ) + 1) := fun k => by
    rw [tsum_h4Base_even hq0 hq1 k, hdiv_even]
    have h1 : (∑' n : ℕ, phi4 q ((n : ℤ) - 3 * (k : ℤ))) =
        ∑' r : ℕ, phi4 q ((r : ℤ) + 3 * (k : ℤ) + 1) := by
      have hrew : ∀ n : ℕ, (n : ℤ) - 3 * (k : ℤ) = (n : ℤ) - ((3 * k : ℕ) : ℤ) :=
        fun n => by push_cast; ring
      simp_rw [hrew]
      rw [tsum_phi4_sub hq0 hq1 (3 * k)]
      exact tsum_congr fun r => congrArg (phi4 q) (by push_cast; ring)
    have h2 : -((k : ℤ) * (2 * (k : ℤ) + 1)) = -((k * (2 * k + 1) : ℕ) : ℤ) := by
      push_cast; ring
    have h3 : 2 * (k : ℤ) + 1 = ((2 * k : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [h1, h2, h3]
  have hB_neg : ∀ k : ℕ,
      ((∑' n : ℕ, phi4 q ((n : ℤ) - 3 * (-((k : ℤ) + 1)))) *
          q ^ (-((-((k : ℤ) + 1)) * (2 * (-((k : ℤ) + 1)) + 1)))) *
          z ^ (2 * (-((k : ℤ) + 1)) + 1) =
        (∑' s : ℕ, h4Base q s (2 * k + 1)) * z ^ (-((2 * k + 1 : ℕ) : ℤ)) := fun k => by
    rw [tsum_h4Base_odd hq0 hq1 k, hdiv_odd]
    have h1 : ∀ n : ℕ, (n : ℤ) - 3 * (-((k : ℤ) + 1)) = (n : ℤ) + 3 * (k : ℤ) + 3 :=
      fun n => by ring
    have h2 : -((-((k : ℤ) + 1)) * (2 * (-((k : ℤ) + 1)) + 1)) =
        -(((2 * k + 1) * (k + 1) : ℕ) : ℤ) := by push_cast; ring
    have h3 : 2 * (-((k : ℤ) + 1)) + 1 = -((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
    simp_rw [h1]; rw [h2, h3]
  have hsumA_int : Summable fun m : ℤ =>
      ((∑' n : ℕ, phi4 q ((n : ℤ) - 3 * m + 1)) * q ^ (-(m * (2 * m - 1)))) * z ^ (2 * m) := by
    rw [← equivNonposPos.summable_iff]
    refine summable_sum_of_inl_inr ?_ ?_
    · exact (hsum_j_neg.comp_injective fun a b (h : 2 * a = 2 * b) => by omega).congr fun k =>
        (hA_neg k).symm
    · exact (hsum_j_pos.comp_injective fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega).congr
        fun k => (hA_pos k).symm
  have hsumB_int : Summable fun m : ℤ =>
      ((∑' n : ℕ, phi4 q ((n : ℤ) - 3 * m)) * q ^ (-(m * (2 * m + 1)))) * z ^ (2 * m + 1) := by
    rw [← equivNonnegNeg.summable_iff]
    refine summable_sum_of_inl_inr ?_ ?_
    · exact (hsum_j_pos.comp_injective fun a b (h : 2 * a = 2 * b) => by omega).congr fun k =>
        (hB_nonneg k).symm
    · exact (hsum_j_neg.comp_injective fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega).congr
        fun k => (hB_neg k).symm
  rw [tsum_int_split_nonpos_pos hsumA_int, tsum_int_split_nonneg_neg hsumB_int]
  simp_rw [hA_neg, hA_pos, hB_nonneg, hB_neg]
  have hrecomb :
      ((∑' k : ℕ, (∑' s : ℕ, h4Base q s (2 * k)) * z ^ (-((2 * k : ℕ) : ℤ))) +
          ∑' k : ℕ, (∑' s : ℕ, h4Base q s (2 * k + 1)) * z ^ (((2 * k + 1 : ℕ) : ℤ) + 1)) +
        ((∑' k : ℕ, (∑' s : ℕ, h4Base q s (2 * k)) * z ^ (((2 * k : ℕ) : ℤ) + 1)) +
          ∑' k : ℕ, (∑' s : ℕ, h4Base q s (2 * k + 1)) * z ^ (-((2 * k + 1 : ℕ) : ℤ))) =
        ∑' j : ℕ, ∑' s : ℕ, h4Base q s j * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ))) := by
    have hsplit_pos := tsum_nat_split_even_odd hsum_j_pos
    have hsplit_neg := tsum_nat_split_even_odd hsum_j_neg
    calc _ = ((∑' k : ℕ, (∑' s : ℕ, h4Base q s (2 * k)) * z ^ (((2 * k : ℕ) : ℤ) + 1)) +
              ∑' k : ℕ, (∑' s : ℕ, h4Base q s (2 * k + 1)) * z ^ (((2 * k + 1 : ℕ) : ℤ) + 1)) +
            ((∑' k : ℕ, (∑' s : ℕ, h4Base q s (2 * k)) * z ^ (-((2 * k : ℕ) : ℤ))) +
              ∑' k : ℕ, (∑' s : ℕ, h4Base q s (2 * k + 1)) * z ^ (-((2 * k + 1 : ℕ) : ℤ))) := by
          ring
      _ = (∑' j : ℕ, (∑' s : ℕ, h4Base q s j) * z ^ ((j : ℤ) + 1)) +
            ∑' j : ℕ, (∑' s : ℕ, h4Base q s j) * z ^ (-(j : ℤ)) := by
          rw [← hsplit_pos, ← hsplit_neg]
      _ = ∑' j : ℕ, ((∑' s : ℕ, h4Base q s j) * z ^ ((j : ℤ) + 1) +
            (∑' s : ℕ, h4Base q s j) * z ^ (-(j : ℤ))) := (hsum_j_pos.tsum_add hsum_j_neg).symm
      _ = ∑' j : ℕ, ∑' s : ℕ, h4Base q s j * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ))) := by
          refine tsum_congr fun j => ?_
          rw [← mul_add, ← tsum_mul_right]
  rw [hrecomb]
  -- Step 4: Swap `∑' j, ∑' s` -> `∑' s, ∑' j` and split `s` mod 3
  have hdbl : Summable fun p : ℕ × ℕ =>
      h4Base q p.1 p.2 * (z ^ ((p.2 : ℤ) + 1) + z ^ (-(p.2 : ℤ))) := by
    refine (hsum_pos.of_norm.add hsum_neg.of_norm).congr fun p => ?_
    ring
  rw [Summable.tsum_comm (f := fun s j => h4Base q s j * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ)))) hdbl]
  have houter : Summable fun s : ℕ =>
      ∑' j : ℕ, h4Base q s j * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ))) := hdbl.prod
  rw [tsum_nat_split_three houter]
  have hmod0 : ∀ n : ℕ,
      (∑' j : ℕ, h4Base q (3 * n) j * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ)))) = 0 := fun n => by
    have hz0' : ∀ j : ℕ,
        h4Base q (3 * n) j * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ))) = 0 := fun j => by
      simp only [h4Base]
      split_ifs
      · have hleg : leg3 ((3 * n : ℕ) : ℤ) = 0 := by
          push_cast; exact leg3_mul_three (n : ℤ)
        simp only [phi4, hleg, mul_zero, zero_mul]
      · rw [zero_mul]
    rw [tsum_congr hz0', tsum_zero]
  have hmod1 : ∀ n : ℕ,
      (∑' j : ℕ, h4Base q (3 * n + 1) j * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ)))) =
        ∑ j ∈ Finset.range (2 * n + 1),
          (-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ))) *
            q ^ (3 * n ^ 2 + 2 * n - j * (j + 1) / 2) := fun n => by
    rw [tsum_eq_sum (s := Finset.range (2 * n + 1)) fun j hj => by
      have hnot : ¬ 3 * j + 2 ≤ 2 * (3 * n + 1) := by rw [Finset.mem_range] at hj; omega
      simp [h4Base, hnot]]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : 3 * j + 2 ≤ 2 * (3 * n + 1) := by rw [Finset.mem_range] at hj; omega
    simp only [h4Base, hj_le, ↓reduceIte, phi4]
    have hleg : leg3 ((3 * n + 1 : ℕ) : ℤ) = 1 := by
      push_cast; exact leg3_mul_three_add_one (n : ℤ)
    have hsign : (-1 : ℂ) ^ (((3 * n + 1 : ℕ) : ℤ) - 1) = (-1 : ℂ) ^ n := by
      rw [show ((3 * n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) + 2 * (n : ℤ) by push_cast; ring,
        neg_one_zpow_add_two_mul, zpow_natCast]
    have hsub_le : j * (j + 1) / 2 ≤ 3 * n ^ 2 + 2 * n := by
      have hjn : j ≤ 2 * n := by rw [Finset.mem_range] at hj; omega
      have hmul : j * (j + 1) ≤ 2 * (2 * n ^ 2 + n) := by
        calc j * (j + 1) ≤ (2 * n) * (2 * n + 1) := Nat.mul_le_mul hjn (by omega)
          _ = 2 * (2 * n ^ 2 + n) := by ring
      have : j * (j + 1) / 2 ≤ 2 * n ^ 2 + n := by omega
      nlinarith
    have hexp :
        (((3 * n + 1 : ℕ) : ℤ) ^ 2 - 1) / 3 + -((j * (j + 1) / 2 : ℕ) : ℤ) =
          ((3 * n ^ 2 + 2 * n - j * (j + 1) / 2 : ℕ) : ℤ) := by
      have hnum : ((3 * n + 1 : ℕ) : ℤ) ^ 2 - 1 = 3 * ((3 * (n : ℤ) ^ 2 + 2 * (n : ℤ))) := by
        push_cast; ring
      rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num), Nat.cast_sub hsub_le]
      push_cast; ring
    rw [hleg, mul_one, hsign, mul_assoc ((-1 : ℂ) ^ n), ← zpow_add₀ hq0, hexp, zpow_natCast]
    ring
  have hmod2 : ∀ n : ℕ,
      (∑' j : ℕ, h4Base q (3 * n + 2) j * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ)))) =
        -(∑ j ∈ Finset.range (2 * (n + 1) - 1),
          (-1 : ℂ) ^ (n + 1) * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ))) *
            q ^ (3 * (n + 1) ^ 2 - 2 * (n + 1) - j * (j + 1) / 2)) := fun n => by
    rw [tsum_eq_sum (s := Finset.range (2 * (n + 1) - 1)) fun j hj => by
      have hnot : ¬ 3 * j + 2 ≤ 2 * (3 * n + 2) := by rw [Finset.mem_range] at hj; omega
      simp [h4Base, hnot]]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : 3 * j + 2 ≤ 2 * (3 * n + 2) := by rw [Finset.mem_range] at hj; omega
    simp only [h4Base, hj_le, ↓reduceIte, phi4]
    have hleg : leg3 ((3 * n + 2 : ℕ) : ℤ) = -1 := by
      push_cast; exact leg3_mul_three_add_two (n : ℤ)
    have hsign : (-1 : ℂ) ^ (((3 * n + 2 : ℕ) : ℤ) - 1) = (-1 : ℂ) ^ (n + 1) := by
      rw [show ((3 * n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) + 2 * (n : ℤ) by push_cast; ring,
        neg_one_zpow_add_two_mul, zpow_natCast]
    have hsq : 3 * (n + 1) ^ 2 = 3 * n ^ 2 + 6 * n + 3 := by ring
    have h32 : 3 * (n + 1) ^ 2 - 2 * (n + 1) = 3 * n ^ 2 + 4 * n + 1 := by omega
    have hsub_le : j * (j + 1) / 2 ≤ 3 * (n + 1) ^ 2 - 2 * (n + 1) := by
      have hjn : j ≤ 2 * n := by rw [Finset.mem_range] at hj; omega
      have hmul : j * (j + 1) ≤ 2 * (2 * n ^ 2 + n) := by
        calc j * (j + 1) ≤ (2 * n) * (2 * n + 1) := Nat.mul_le_mul hjn (by omega)
          _ = 2 * (2 * n ^ 2 + n) := by ring
      have : j * (j + 1) / 2 ≤ 2 * n ^ 2 + n := by omega
      have : 2 * n ^ 2 + n ≤ 3 * n ^ 2 + 4 * n + 1 := by nlinarith
      omega
    have hexp :
        (((3 * n + 2 : ℕ) : ℤ) ^ 2 - 1) / 3 + -((j * (j + 1) / 2 : ℕ) : ℤ) =
          ((3 * (n + 1) ^ 2 - 2 * (n + 1) - j * (j + 1) / 2 : ℕ) : ℤ) := by
      have hnum : ((3 * n + 2 : ℕ) : ℤ) ^ 2 - 1 =
          3 * (3 * (n : ℤ) ^ 2 + 4 * (n : ℤ) + 1) := by push_cast; ring
      rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num), Nat.cast_sub hsub_le, h32]
      push_cast; ring
    rw [hleg, hsign, mul_assoc ((-1 : ℂ) ^ (n + 1) * (-1)), ← zpow_add₀ hq0, hexp, zpow_natCast]
    ring
  have hs1 : Summable fun n : ℕ =>
      ∑ j ∈ Finset.range (2 * n + 1),
        (-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ))) *
          q ^ (3 * n ^ 2 + 2 * n - j * (j + 1) / 2) :=
    (houter.comp_injective fun a b (h : 3 * a + 1 = 3 * b + 1) => by omega).congr hmod1
  have hs2_succ : Summable fun n : ℕ =>
      ∑ j ∈ Finset.range (2 * (n + 1) - 1),
        (-1 : ℂ) ^ (n + 1) * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ))) *
          q ^ (3 * (n + 1) ^ 2 - 2 * (n + 1) - j * (j + 1) / 2) := by
    have h1 := (houter.comp_injective fun a b (h : 3 * a + 2 = 3 * b + 2) => by omega).neg
    refine h1.congr fun n => ?_
    dsimp only [Function.comp_apply, Pi.neg_apply]
    rw [hmod2 n, neg_neg]
  have hs2 : Summable fun n : ℕ =>
      if n = 0 then (0 : ℂ) else ∑ j ∈ Finset.range (2 * n - 1),
        (-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ))) *
          q ^ (3 * n ^ 2 - 2 * n - j * (j + 1) / 2) := by
    rw [← summable_nat_add_iff 1]
    exact hs2_succ.congr fun n => by simp
  simp_rw [hmod0, hmod1, hmod2, zero_add, ← sub_eq_add_neg]
  rw [hs1.tsum_sub hs2_succ, hs2.tsum_eq_zero_add]
  simp

/-! ### Section 3: Formal power series transfer and $z = 1$ specialization -/

private noncomputable def rankid4PosPS (z : ℂ) (n : ℕ) : ℂ⟦X⟧ :=
  ∑ j ∈ Finset.range (2 * n + 1),
    C ((-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ)))) *
      X ^ (3 * n ^ 2 + 2 * n - j * (j + 1) / 2)

private noncomputable def rankid4NegPS (z : ℂ) (n : ℕ) : ℂ⟦X⟧ :=
  if n = 0 then 0 else
    ∑ j ∈ Finset.range (2 * n - 1),
      C ((-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ)))) *
        X ^ (3 * n ^ 2 - 2 * n - j * (j + 1) / 2)

private lemma rankid4_pos_exp_ge (n : ℕ) {j : ℕ} (hj : j ∈ Finset.range (2 * n + 1)) :
    n ≤ 3 * n ^ 2 + 2 * n - j * (j + 1) / 2 := by
  have hjn : j ≤ 2 * n := by rw [Finset.mem_range] at hj; omega
  have hmul : j * (j + 1) ≤ 2 * (2 * n ^ 2 + n) := by
    calc j * (j + 1) ≤ (2 * n) * (2 * n + 1) := Nat.mul_le_mul hjn (by omega)
      _ = 2 * (2 * n ^ 2 + n) := by ring
  have hdiv : j * (j + 1) / 2 ≤ 2 * n ^ 2 + n := by omega
  have h3 : n + (2 * n ^ 2 + n) ≤ 3 * n ^ 2 + 2 * n := by nlinarith
  omega

private lemma rankid4_neg_exp_ge {n : ℕ} (hn : n ≠ 0) {j : ℕ}
    (hj : j ∈ Finset.range (2 * n - 1)) :
    n ≤ 3 * n ^ 2 - 2 * n - j * (j + 1) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one] at hj ⊢
  have hjm : j ≤ 2 * m := by rw [Finset.mem_range] at hj; omega
  have hmul : j * (j + 1) ≤ 2 * (2 * m ^ 2 + m) := by
    calc j * (j + 1) ≤ (2 * m) * (2 * m + 1) := Nat.mul_le_mul hjm (by omega)
      _ = 2 * (2 * m ^ 2 + m) := by ring
  have hdiv : j * (j + 1) / 2 ≤ 2 * m ^ 2 + m := by omega
  have hsq : 3 * (m + 1) ^ 2 = 3 * m ^ 2 + 6 * m + 3 := by ring
  have h32 : 3 * (m + 1) ^ 2 - 2 * (m + 1) = 3 * m ^ 2 + 4 * m + 1 := by omega
  have h3 : (m + 1) + (2 * m ^ 2 + m) ≤ 3 * m ^ 2 + 4 * m + 1 := by nlinarith
  omega

private lemma coeff_rankid4PosPS_eq_zero {z : ℂ} {n d : ℕ} (hd : d < n) :
    coeff d (rankid4PosPS z n) = 0 := by
  rw [rankid4PosPS, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hge := rankid4_pos_exp_ge n hj
  rw [coeff_C_mul, coeff_X_pow]
  have hne : d ≠ 3 * n ^ 2 + 2 * n - j * (j + 1) / 2 := by omega
  simp [hne]

private lemma coeff_rankid4NegPS_eq_zero {z : ℂ} {n d : ℕ} (hd : d < n) :
    coeff d (rankid4NegPS z n) = 0 := by
  simp only [rankid4NegPS]
  split_ifs with hn
  · simp
  · rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hge := rankid4_neg_exp_ge hn hj
    rw [coeff_C_mul, coeff_X_pow]
    have hne : d ≠ 3 * n ^ 2 - 2 * n - j * (j + 1) / 2 := by omega
    simp [hne]

private lemma summable_linear_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ => (2 * n + 1 : ℝ) * (2 * r ^ n) := by
  obtain ⟨ρ, hrρ, hρ1⟩ : ∃ ρ : ℝ, r < ρ ∧ ρ < 1 := ⟨(r + 1) / 2, by linarith, by linarith⟩
  have hρ0 : 0 < ρ := lt_of_le_of_lt hr0 hrρ
  have hratio : r / ρ < 1 := (div_lt_one hρ0).mpr hrρ
  have htend : Filter.Tendsto (fun n : ℕ => (2 * n + 1 : ℝ) * (r / ρ) ^ n)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (r / ρ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_self_mul_const_pow_of_lt_one (div_nonneg hr0 hρ0.le) hratio
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr0 hρ0.le) hratio
    simpa [add_mul, mul_assoc] using (h1.const_mul 2).add h2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  rw [← summable_nat_add_iff N]
  refine ((summable_geometric_of_lt_one hρ0.le hρ1).comp_injective
    (add_left_injective N)).mul_left 2 |>.of_nonneg_of_le
    (fun _ => by positivity) fun k => ?_
  dsimp only [Function.comp_apply]
  have hbd := hN (k + N) (Nat.le_add_left N k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbd
  have hrew : (2 * (k + N : ℕ) + 1 : ℝ) * (2 * r ^ (k + N)) =
      2 * (((2 * (k + N : ℕ) + 1 : ℝ) * (r / ρ) ^ (k + N)) * ρ ^ (k + N)) := by
    rw [div_pow]; field_simp [pow_ne_zero (k + N) hρ0.ne']
  rw [hrew]
  exact mul_le_mul_of_nonneg_left
    (le_trans (mul_le_mul_of_nonneg_right hbd.le (pow_nonneg hρ0.le _)) (by rw [one_mul]))
    zero_le_two

private lemma rankid4FinsetPS_eval {z q : ℂ} (hz : ‖z‖ = 1) (hq : ‖q‖ < 1)
    {n m : ℕ} {e : ℕ → ℕ} (hm : m ≤ 2 * n + 1) (he : ∀ j ∈ Finset.range m, n ≤ e j) :
    let F : ℂ⟦X⟧ := ∑ j ∈ Finset.range m,
      C ((-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ)))) * X ^ (e j)
    (Summable fun d : ℕ => ‖coeff d F * q ^ d‖) ∧
    (∑' d : ℕ, coeff d F * q ^ d) =
      ∑ j ∈ Finset.range m,
        (-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ))) * q ^ (e j) ∧
    (∑' d : ℕ, ‖coeff d F * q ^ d‖) ≤ (2 * n + 1 : ℝ) * (2 * ‖q‖ ^ n) := by
  intro F
  have hfin : ∀ j ∈ Finset.range m,
      let c := (-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ)))
      (Summable fun d : ℕ => ‖coeff d (C c * (X : ℂ⟦X⟧) ^ (e j)) * q ^ d‖) ∧
      (∑' d : ℕ, coeff d (C c * (X : ℂ⟦X⟧) ^ (e j)) * q ^ d) = c * q ^ (e j) ∧
      (∑' d : ℕ, ‖coeff d (C c * (X : ℂ⟦X⟧) ^ (e j)) * q ^ d‖) ≤ 2 * ‖q‖ ^ n := by
    intro j hj
    dsimp only
    set c := (-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ)))
    have h1 := coeff_C_mul_X_pow_tsum_eval c q (e j)
    have hc : ‖c‖ ≤ 2 := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      calc ‖z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ))‖
          ≤ ‖z ^ ((j : ℤ) + 1)‖ + ‖z ^ (-(j : ℤ))‖ := norm_add_le _ _
        _ = 2 := by simp [norm_zpow, hz]; norm_num
    refine ⟨h1.1, h1.2.1, ?_⟩
    rw [h1.2.2]
    exact mul_le_mul hc (pow_le_pow_of_le_one (norm_nonneg q) hq.le (he j hj))
      (pow_nonneg (norm_nonneg q) (e j)) zero_le_two
  have hsum_maj : Summable fun d : ℕ =>
      ∑ j ∈ Finset.range m,
        ‖coeff d (C ((-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ)))) *
          (X : ℂ⟦X⟧) ^ (e j)) * q ^ d‖ :=
    summable_sum fun j hj => (hfin j hj).1
  have hsn : Summable fun d : ℕ => ‖coeff d F * q ^ d‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) hsum_maj
    rw [show F = ∑ j ∈ Finset.range m,
      C ((-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ)))) * X ^ (e j) from rfl,
      map_sum, Finset.sum_mul]
    exact norm_sum_le _ _
  refine ⟨hsn, ?_, ?_⟩
  · have hrew : (fun d : ℕ => coeff d F * q ^ d) =
        fun d : ℕ => ∑ j ∈ Finset.range m,
          coeff d (C ((-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ)))) *
            (X : ℂ⟦X⟧) ^ (e j)) * q ^ d := by
      ext d; simp only [F, map_sum, Finset.sum_mul]
    rw [hrew, Summable.tsum_finsetSum fun j hj => (hfin j hj).1.of_norm]
    exact Finset.sum_congr rfl fun j hj => (hfin j hj).2.1
  · calc (∑' d : ℕ, ‖coeff d F * q ^ d‖)
        ≤ ∑' d : ℕ, ∑ j ∈ Finset.range m,
            ‖coeff d (C ((-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ)))) *
              (X : ℂ⟦X⟧) ^ (e j)) * q ^ d‖ :=
          Summable.tsum_le_tsum (fun d => by
            simp only [F, map_sum, Finset.sum_mul]; exact norm_sum_le _ _) hsn hsum_maj
      _ = ∑ j ∈ Finset.range m,
            ∑' d : ℕ, ‖coeff d (C ((-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ)))) *
              (X : ℂ⟦X⟧) ^ (e j)) * q ^ d‖ :=
          Summable.tsum_finsetSum fun j hj => (hfin j hj).1
      _ ≤ ∑ _j ∈ Finset.range m, 2 * ‖q‖ ^ n :=
          Finset.sum_le_sum fun j hj => (hfin j hj).2.2
      _ = (m : ℝ) * (2 * ‖q‖ ^ n) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * n + 1 : ℝ) * (2 * ‖q‖ ^ n) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hm

private lemma rankid4PosPS_eval {z q : ℂ} (hz : ‖z‖ = 1) (hq : ‖q‖ < 1) (n : ℕ) :
    (Summable fun d : ℕ => ‖coeff d (rankid4PosPS z n) * q ^ d‖) ∧
    (∑' d : ℕ, coeff d (rankid4PosPS z n) * q ^ d) =
      ∑ j ∈ Finset.range (2 * n + 1),
        (-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ))) *
          q ^ (3 * n ^ 2 + 2 * n - j * (j + 1) / 2) ∧
    (∑' d : ℕ, ‖coeff d (rankid4PosPS z n) * q ^ d‖) ≤ (2 * n + 1 : ℝ) * (2 * ‖q‖ ^ n) :=
  rankid4FinsetPS_eval hz hq le_rfl fun _ hj => rankid4_pos_exp_ge n hj

private lemma rankid4NegPS_eval {z q : ℂ} (hz : ‖z‖ = 1) (hq : ‖q‖ < 1) (n : ℕ) :
    (Summable fun d : ℕ => ‖coeff d (rankid4NegPS z n) * q ^ d‖) ∧
    (∑' d : ℕ, coeff d (rankid4NegPS z n) * q ^ d) =
      (if n = 0 then (0 : ℂ) else ∑ j ∈ Finset.range (2 * n - 1),
        (-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ))) *
          q ^ (3 * n ^ 2 - 2 * n - j * (j + 1) / 2)) ∧
    (∑' d : ℕ, ‖coeff d (rankid4NegPS z n) * q ^ d‖) ≤ (2 * n + 1 : ℝ) * (2 * ‖q‖ ^ n) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨by simp [rankid4NegPS], by simp [rankid4NegPS], ?_⟩
    simp only [rankid4NegPS, ↓reduceIte, map_zero, zero_mul, norm_zero, tsum_zero]
    positivity
  · simp only [rankid4NegPS, ite_eq_right_iff.mpr fun h => absurd h hn]
    exact rankid4FinsetPS_eval hz hq (by omega) fun _ hj => rankid4_neg_exp_ge hn hj

/-- Formal power series Hecke–Rogers identity Eq. `(eq:rankid4)` (`arXiv:2012.06676`,
Theorem `thm:rankids`). -/
theorem rankid4_ps {z : ℂ} (hz : z ≠ 0) :
    C (1 + z) * qPochInfPS (C (z ^ 2) * X ^ 2) (X ^ 2) *
        qPochInfPS (C (z⁻¹ ^ 2) * X ^ 2) (X ^ 2) * JbPS 2 * rankGenSeries z =
      (∑' n : ℕ, ∑ j ∈ Finset.range (2 * n + 1),
        C ((-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ)))) *
          X ^ (3 * n ^ 2 + 2 * n - j * (j + 1) / 2)) -
      (∑' n : ℕ, if n = 0 then 0 else ∑ j ∈ Finset.range (2 * n - 1),
        C ((-1 : ℂ) ^ n * (z ^ ((j : ℤ) + 1) + z ^ (-(j : ℤ)))) *
          X ^ (3 * n ^ 2 - 2 * n - j * (j + 1) / 2)) := by
  have hunit : ∀ w : ℂ, ‖w‖ = 1 → w ≠ 1 → w ≠ -1 →
      C (1 + w) * qPochInfPS (C (w ^ 2) * X ^ 2) (X ^ 2) *
          qPochInfPS (C (w⁻¹ ^ 2) * X ^ 2) (X ^ 2) * JbPS 2 * rankGenSeries w =
        (∑' n : ℕ, rankid4PosPS w n) - ∑' n : ℕ, rankid4NegPS w n := by
    intro w hw hw1 hwm1
    have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; norm_num at hw
    have hrhs_eval : ∀ q : ℂ, ‖q‖ < 1 →
        (Summable fun d : ℕ =>
          ‖coeff d ((∑' n : ℕ, rankid4PosPS w n) - ∑' n : ℕ, rankid4NegPS w n) * q ^ d‖) ∧
        (∑' d : ℕ,
          coeff d ((∑' n : ℕ, rankid4PosPS w n) - ∑' n : ℕ, rankid4NegPS w n) * q ^ d) =
          (∑' n : ℕ, ∑ j ∈ Finset.range (2 * n + 1),
            (-1 : ℂ) ^ n * (w ^ ((j : ℤ) + 1) + w ^ (-(j : ℤ))) *
              q ^ (3 * n ^ 2 + 2 * n - j * (j + 1) / 2)) -
          (∑' n : ℕ, if n = 0 then 0 else ∑ j ∈ Finset.range (2 * n - 1),
            (-1 : ℂ) ^ n * (w ^ ((j : ℤ) + 1) + w ^ (-(j : ℤ))) *
              q ^ (3 * n ^ 2 - 2 * n - j * (j + 1) / 2)) := by
      intro q hq
      have hmaj := summable_linear_mul_pow (norm_nonneg q) hq
      have houterP : Summable fun n : ℕ => ∑' d : ℕ, ‖coeff d (rankid4PosPS w n) * q ^ d‖ :=
        Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
          (fun n => (rankid4PosPS_eval hw hq n).2.2) hmaj
      have houterN : Summable fun n : ℕ => ∑' d : ℕ, ‖coeff d (rankid4NegPS w n) * q ^ d‖ :=
        Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
          (fun n => (rankid4NegPS_eval hw hq n).2.2) hmaj
      have hevP := eval_tsum_ps (F := rankid4PosPS w)
        (fun _ _ hd => coeff_rankid4PosPS_eq_zero hd)
        (fun n => (rankid4PosPS_eval hw hq n).1) houterP
      have hevN := eval_tsum_ps (F := rankid4NegPS w)
        (fun _ _ hd => coeff_rankid4NegPS_eq_zero hd)
        (fun n => (rankid4NegPS_eval hw hq n).1) houterN
      have hsn : Summable fun d : ℕ =>
          ‖coeff d ((∑' n : ℕ, rankid4PosPS w n) - ∑' n : ℕ, rankid4NegPS w n) * q ^ d‖ := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_)
          (hevP.2.1.add hevN.2.1)
        rw [map_sub, sub_mul]
        exact norm_sub_le _ _
      refine ⟨hsn, ?_⟩
      have hrew : (fun d : ℕ =>
          coeff d ((∑' n : ℕ, rankid4PosPS w n) - ∑' n : ℕ, rankid4NegPS w n) * q ^ d) =
          fun d : ℕ => coeff d (∑' n : ℕ, rankid4PosPS w n) * q ^ d -
            coeff d (∑' n : ℕ, rankid4NegPS w n) * q ^ d := by
        ext d; rw [map_sub, sub_mul]
      rw [hrew, hevP.2.1.of_norm.tsum_sub hevN.2.1.of_norm, hevP.2.2, hevN.2.2]
      congr 1
      · exact tsum_congr fun n => (rankid4PosPS_eval hw hq n).2.1
      · exact tsum_congr fun n => (rankid4NegPS_eval hw hq n).2.1
    have hlhs_eval : ∀ q : ℂ, ‖q‖ < 1 →
        (Summable fun d : ℕ =>
          ‖coeff d (C (1 + w) * qPochInfPS (C (w ^ 2) * X ^ 2) (X ^ 2) *
            qPochInfPS (C (w⁻¹ ^ 2) * X ^ 2) (X ^ 2) * JbPS 2 * rankGenSeries w) * q ^ d‖) ∧
        (∑' d : ℕ,
          coeff d (C (1 + w) * qPochInfPS (C (w ^ 2) * X ^ 2) (X ^ 2) *
            qPochInfPS (C (w⁻¹ ^ 2) * X ^ 2) (X ^ 2) * JbPS 2 * rankGenSeries w) * q ^ d) =
          (1 + w) * TauCeti.qPochhammerInf (w ^ 2 * q ^ 2) (q ^ 2) *
            TauCeti.qPochhammerInf (w⁻¹ ^ 2 * q ^ 2) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * rankGen w q := by
      intro q hq
      have h0 : (Summable fun d : ℕ => ‖coeff d (C (1 + w) : ℂ⟦X⟧) * q ^ d‖) ∧
          (∑' d : ℕ, coeff d (C (1 + w) : ℂ⟦X⟧) * q ^ d) = 1 + w := by
        have h := coeff_C_mul_X_pow_tsum_eval (1 + w) q 0
        exact ⟨by simpa only [pow_zero, mul_one] using h.1,
          by simpa only [pow_zero, mul_one] using h.2.1⟩
      have h1 := summable_norm_coeff_qPochInfPS (c := w ^ 2) (a := 2) (b := 2) (by decide) hq
      have h2 := summable_norm_coeff_qPochInfPS (c := w⁻¹ ^ 2) (a := 2) (b := 2) (by decide) hq
      have h3 := summable_norm_coeff_JbPS (b := 2) (by decide) hq
      have h4 := summable_norm_coeff_rankGenSeries_of_norm_eq_one hw hq
      have h01 := summable_norm_coeff_mul h0.1 h1
      have h012 := summable_norm_coeff_mul h01 h2
      have h0123 := summable_norm_coeff_mul h012 h3
      refine ⟨summable_norm_coeff_mul h0123 h4, ?_⟩
      rw [tsum_coeff_mul h0123 h4, tsum_coeff_mul h012 h3, tsum_coeff_mul h01 h2,
        tsum_coeff_mul h0.1 h1, h0.2,
        tsum_coeff_qPochInfPS_eq_qPochhammerInf (c := w ^ 2) (a := 2) (b := 2) (by decide) hq,
        tsum_coeff_qPochInfPS_eq_qPochhammerInf (c := w⁻¹ ^ 2) (a := 2) (b := 2) (by decide) hq,
        show (∑' d : ℕ, coeff d (JbPS 2) * q ^ d) = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) by
          simpa [Jb_def] using tsum_coeff_JbPS_eq_Jb (b := 2) (by decide) hq,
        tsum_coeff_rankGenSeries_eq_rankGen hw0
          (by rw [norm_mul, hw, one_mul]; exact hq)
          (by rw [norm_mul, norm_inv, hw, inv_one, one_mul]; exact hq) hq]
    refine powerSeries_eq_of_tsum_eq_on_ball zero_lt_one (fun q hq => (hlhs_eval q hq).1.of_norm)
      (fun q hq => (hrhs_eval q hq).1.of_norm) fun q hq => ?_
    rw [(hlhs_eval q hq).2, (hrhs_eval q hq).2]
    by_cases hq0 : q = 0
    · subst hq0
      have hlhs0 : rankGen w 0 = 1 := by
        rw [rankGen_def, tsum_eq_single (0 : ℕ)]
        · simp
        · intro n hn; rw [zero_pow (pow_ne_zero 2 hn), zero_div]
      rw [hlhs0, zero_pow (by decide), mul_zero, mul_zero, TauCeti.qPochhammerInf_zero_left,
        mul_one, mul_one, mul_one, mul_one]
      have hpos0 :
          (∑' n : ℕ, ∑ j ∈ Finset.range (2 * n + 1),
            (-1 : ℂ) ^ n * (w ^ ((j : ℤ) + 1) + w ^ (-(j : ℤ))) *
              (0 : ℂ) ^ (3 * n ^ 2 + 2 * n - j * (j + 1) / 2)) = 1 + w := by
        rw [tsum_eq_single (0 : ℕ)]
        · simp [add_comm]
        · intro n hn
          refine Finset.sum_eq_zero fun j hj => ?_
          have hpos : 0 < 3 * n ^ 2 + 2 * n - j * (j + 1) / 2 :=
            lt_of_lt_of_le (Nat.pos_of_ne_zero hn) (rankid4_pos_exp_ge n hj)
          rw [zero_pow hpos.ne', mul_zero]
      have hneg0 :
          (∑' n : ℕ, if n = 0 then (0 : ℂ) else ∑ j ∈ Finset.range (2 * n - 1),
            (-1 : ℂ) ^ n * (w ^ ((j : ℤ) + 1) + w ^ (-(j : ℤ))) *
              (0 : ℂ) ^ (3 * n ^ 2 - 2 * n - j * (j + 1) / 2)) = 0 := by
        have hz_all : ∀ n : ℕ, (if n = 0 then (0 : ℂ) else ∑ j ∈ Finset.range (2 * n - 1),
            (-1 : ℂ) ^ n * (w ^ ((j : ℤ) + 1) + w ^ (-(j : ℤ))) *
              (0 : ℂ) ^ (3 * n ^ 2 - 2 * n - j * (j + 1) / 2)) = 0 := fun n => by
          split_ifs with hn
          · rfl
          · refine Finset.sum_eq_zero fun j hj => ?_
            have hpos : 0 < 3 * n ^ 2 - 2 * n - j * (j + 1) / 2 :=
              lt_of_lt_of_le (Nat.pos_of_ne_zero hn) (rankid4_neg_exp_ge hn hj)
            rw [zero_pow hpos.ne', mul_zero]
        rw [tsum_congr hz_all, tsum_zero]
      rw [hpos0, hneg0, sub_zero]
    · refine rankid4_analytic hq0 hq hw0 fun n => ?_
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · intro h
        have hnorm : ‖w ^ 2 * q ^ (2 * n)‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
        rw [norm_mul, norm_pow, hw, one_pow, one_mul, norm_zpow] at hnorm
        have hlt : 1 < ‖q‖ ^ (2 * n) := by
          rw [show 2 * n = -((2 * (-n).toNat : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
          have hpos : 0 < ‖q‖ ^ (2 * (-n).toNat) := pow_pos (norm_pos_iff.mpr hq0) _
          have hlt1 : ‖q‖ ^ (2 * (-n).toNat) < 1 :=
            pow_lt_one₀ (norm_nonneg q) hq (by omega)
          exact one_lt_inv₀ hpos |>.mpr hlt1
        linarith
      · rw [mul_zero, zpow_zero, mul_one, show 1 - w ^ 2 = (1 - w) * (1 + w) by ring]
        exact mul_ne_zero (sub_ne_zero.mpr hw1.symm) fun h => hwm1 (by linear_combination h)
      · intro h
        have hnorm : ‖w ^ 2 * q ^ (2 * n)‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
        rw [norm_mul, norm_pow, hw, one_pow, one_mul, norm_zpow] at hnorm
        have hlt : ‖q‖ ^ (2 * n) < 1 := by
          rw [show 2 * n = ((2 * n.toNat : ℕ) : ℤ) by omega, zpow_natCast]
          exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
        linarith
  -- Extend from the unit circle to all `z ≠ 0` coefficient-by-coefficient
  ext d
  refine laurent_eq_of_unitCircle ?_ ?_
    (fun w hw hw1 hwm1 => congrArg (coeff d) (hunit w hw hw1 hwm1)) z hz
  · have h0 : ∀ k, IsLaurentPoly fun w : ℂ => coeff k (C (1 + w) : ℂ⟦X⟧) := fun k => by
      simp_rw [coeff_C]
      split_ifs
      · exact isLaurentPoly_add (isLaurentPoly_const 1) (by simpa using isLaurentPoly_zpow 1)
      · exact isLaurentPoly_const 0
    have h1 := isLaurentPoly_coeff_qPochInfPS (f := fun w : ℂ => w ^ 2)
      (by simpa using isLaurentPoly_zpow 2) (a := 2) (b := 2) (by decide)
    have h2 := isLaurentPoly_coeff_qPochInfPS (f := fun w : ℂ => w⁻¹ ^ 2)
      (by simpa [zpow_neg, inv_pow] using isLaurentPoly_zpow (-2)) (a := 2) (b := 2) (by decide)
    have h3 : ∀ k, IsLaurentPoly fun _ : ℂ => coeff k (JbPS 2) := fun k => isLaurentPoly_const _
    have h4 : ∀ k, IsLaurentPoly fun w : ℂ => coeff k (rankGenSeries w) := fun k => by
      simp_rw [coeff_rankGenSeries]
      exact isLaurentPoly_finset_sum _ fun m _ =>
        isLaurentPoly_mul (isLaurentPoly_const _) (isLaurentPoly_zpow m)
    exact isLaurentPoly_coeff_mul
      (isLaurentPoly_coeff_mul (isLaurentPoly_coeff_mul (isLaurentPoly_coeff_mul h0 h1) h2) h3)
      h4 d
  · have hrew : ∀ (F : ℂ → ℕ → ℂ⟦X⟧), (∀ w n k, k < n → coeff k (F w n) = 0) →
        ∀ w, coeff d (∑' n : ℕ, F w n) = ∑ n ∈ Finset.range (d + 1), coeff d (F w n) :=
      fun F hF w => by
        have hhas : HasSum (F w)
            (PowerSeries.mk fun k => ∑ n ∈ Finset.range (k + 1), coeff k (F w n)) := by
          rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
          intro k; rw [coeff_mk]
          exact hasSum_sum_of_ne_finset_zero fun n hn =>
            hF w n k (by simp only [Finset.mem_range] at hn; omega)
        rw [hhas.tsum_eq, coeff_mk]
    have hLP_sum : ∀ (m n : ℕ) (e : ℕ → ℕ), IsLaurentPoly fun w : ℂ =>
        coeff d (∑ j ∈ Finset.range m,
          C ((-1 : ℂ) ^ n * (w ^ ((j : ℤ) + 1) + w ^ (-(j : ℤ)))) * X ^ (e j)) := fun m n e => by
      simp_rw [map_sum, coeff_C_mul]
      refine isLaurentPoly_finset_sum _ fun j _ => isLaurentPoly_mul
        (isLaurentPoly_mul (isLaurentPoly_const _)
          (isLaurentPoly_add (isLaurentPoly_zpow ((j : ℤ) + 1)) (isLaurentPoly_zpow (-(j : ℤ)))))
        (isLaurentPoly_const _)
    change IsLaurentPoly fun w : ℂ =>
      coeff d ((∑' n : ℕ, rankid4PosPS w n) - ∑' n : ℕ, rankid4NegPS w n)
    simp_rw [map_sub, hrew rankid4PosPS (fun _ _ _ hd => coeff_rankid4PosPS_eq_zero hd),
      hrew rankid4NegPS (fun _ _ _ hd => coeff_rankid4NegPS_eq_zero hd)]
    refine isLaurentPoly_sub
      (isLaurentPoly_finset_sum _ fun n _ => hLP_sum (2 * n + 1) n _)
      (isLaurentPoly_finset_sum _ fun n _ => ?_)
    by_cases hn : n = 0
    · subst hn; simpa [rankid4NegPS] using isLaurentPoly_const 0
    · simp_rw [rankid4NegPS, ite_eq_right_iff.mpr fun h => absurd h hn]
      exact hLP_sum (2 * n - 1) n _

/-- The $z = 1$ specialization of Eq. `(eq:rankid4)` (`arXiv:2012.06676`) in `ℂ⟦X⟧`. -/
theorem eq_rankid4_one :
    C 2 * JbPS 2 ^ 3 * invOfUnit (JbPS 1) 1 =
      (∑' n : ℕ, ∑ j ∈ Finset.range (2 * n + 1),
        C ((-1 : ℂ) ^ n * 2) * X ^ (3 * n ^ 2 + 2 * n - j * (j + 1) / 2)) -
      (∑' n : ℕ, if n = 0 then 0 else ∑ j ∈ Finset.range (2 * n - 1),
        C ((-1 : ℂ) ^ n * 2) * X ^ (3 * n ^ 2 - 2 * n - j * (j + 1) / 2)) := by
  have h1 := rankid4_ps one_ne_zero
  have hJ1 : JbPS 1 = PowerSeries.pentagonalSeries ℂ := by
    rw [JbPS_eq_expand (by decide : (1 : ℕ) ≠ 0), PowerSeries.expand_one, AlgHom.id_apply]
  have hJ2 : qPochInfPS ((X : ℂ⟦X⟧) ^ 2) (X ^ 2) = JbPS 2 :=
    (JbPS_eq_qPochInfPS (by decide : (2 : ℕ) ≠ 0)).symm
  have hinv1 : invOfUnit (JbPS 1) 1 * JbPS 1 = 1 :=
    PowerSeries.invOfUnit_mul (JbPS 1) 1 (by simp [constantCoeff_JbPS])
  have hu : IsUnit (JbPS 1) :=
    isUnit_iff_exists_inv.mpr
      ⟨invOfUnit (JbPS 1) 1,
        PowerSeries.mul_invOfUnit (JbPS 1) 1 (by simp [constantCoeff_JbPS])⟩
  have hrg1 : rankGenSeries 1 = invOfUnit (JbPS 1) 1 := by
    apply hu.mul_right_cancel
    rw [hinv1, hJ1, rankGenSeries_one_mul_pentagonal]
  have hone : (1 : ℂ) + 1 = 2 := by norm_num
  simp only [one_pow, inv_one, map_one, one_mul, one_zpow, hone, hJ2, hrg1] at h1
  rw [← h1]
  ring

end

end Papers.arxiv_2012_06676
