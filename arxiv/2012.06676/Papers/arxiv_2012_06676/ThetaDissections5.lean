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
public import PaperLib.NumberTheory.QSeries.ThetaDissection
import Papers.arxiv_2012_06676.JbaPowerSeries
import PaperLib.Analysis.QCalculus.QuintupleProduct

/-!
# Mod-5 Theta Dissections and Atkin Sifting Identities

This module establishes the mod-$5$ theta dissections of
$(\zeta_5 q)_\infty (\zeta_5^{-1} q)_\infty (q)_\infty$, $(q)_\infty$, and $\theta_4(q)$,
together with the Atkin $U_{5,r}$ sifting identities for $(q)_\infty^2$ and
$\theta_4(q)(q)_\infty$ used in the proof of Dyson's mod-$5$ rank conjectures.
All proofs use only standard Lean axioms.

## Main results

* `eq_5diss1_of_isPrimitiveRoot`, `eq_5diss1`, `eq_5diss2`, `eq_5diss3`:
  $5$-dissections of $(\zeta_5 X; X)_\infty (\zeta_5^{-1} X; X)_\infty J_1$, $J_1$, and
  $\theta_4(X)$.
* `eq_sift1`, `eq_sift2`, `eq_sift3`: $U_{5,2}(J_1^2)$, $U_{5,3}(\theta_4(X) J_1)$, and
  $U_{5,4}(\theta_4(X) J_1)$.
-/

namespace Papers.arxiv_2012_06676

open scoped BigOperators PowerSeries.WithPiTopology
open PowerSeries

public section

/-! ### Section 1: Mod-5 Splitting Helper and 5-Dissections of Theta Series -/

private def intModFiveEquiv : Fin 5 × ℤ ≃ ℤ where
  toFun p := 5 * p.2 + (p.1.val : ℤ)
  invFun n := (⟨(n % 5).toNat, by omega⟩, n / 5)
  left_inv p := by
    rcases p with ⟨⟨r, hr⟩, k⟩
    ext <;> dsimp <;> omega
  right_inv n := by
    dsimp
    have h1 : 0 ≤ n % 5 := Int.emod_nonneg n (by decide)
    rw [Int.toNat_of_nonneg h1]
    omega

private lemma tsum_int_split_five {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T2Space E] {f : ℤ → E} (hf : Summable f) :
    (∑' n : ℤ, f n) =
      (∑' k : ℤ, f (5 * k)) + (∑' k : ℤ, f (5 * k + 1)) + (∑' k : ℤ, f (5 * k + 2)) +
        (∑' k : ℤ, f (5 * k + 3)) + (∑' k : ℤ, f (5 * k + 4)) := by
  have hcomp : Summable fun p : Fin 5 × ℤ => f (intModFiveEquiv p) :=
    intModFiveEquiv.summable_iff.mpr hf
  have hslice : ∀ r : Fin 5, Summable fun k : ℤ => f (intModFiveEquiv (r, k)) := fun r =>
    hcomp.comp_injective (i := fun k : ℤ => (r, k)) fun _ _ h => (Prod.mk.inj h).2
  rw [← intModFiveEquiv.tsum_eq f, hcomp.tsum_prod' hslice, tsum_fintype, Fin.sum_univ_five]
  simp [intModFiveEquiv, add_assoc]

private lemma tsum_negOnePow_zpow_add_cancel {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (k * (k + 1) / 2)) = 0 := by
  have hsum : Summable fun k : ℤ => (-1 : ℂ) ^ k * q ^ (k * (k + 1) / 2) := by
    by_cases hq0 : q = 0
    · subst hq0
      apply summable_of_ne_finset_zero (s := Finset.Icc (-1) 0)
      intro k hk
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      have hpos : 0 < k * (k + 1) / 2 := by
        rcases hk with h | h
        · have : 2 ≤ k * (k + 1) := by nlinarith
          omega
        · have : 2 ≤ k * (k + 1) := by nlinarith
          omega
      rw [zero_zpow _ hpos.ne', mul_zero]
    · have h2 : Summable fun k : ℤ => (-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2) * q ^ k := by
        have := QCalculus.summable_norm_jacobi_triple_product hq hq0
        exact this.of_norm
      refine h2.congr fun k => ?_
      rw [mul_assoc, ← zpow_add₀ hq0]
      congr 2
      have h2k : 2 ∣ k * (k - 1) := by
        rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (2 * t - 1), by subst ht; ring⟩
        · exact ⟨(2 * t + 1) * t, by subst ht; ring⟩
      obtain ⟨m, hm⟩ := h2k
      have h3 : k * (k + 1) = 2 * (m + k) := by linarith
      rw [hm, h3, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
  set S := ∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (k * (k + 1) / 2)
  have heq : S = -S := by
    let e : ℤ ≃ ℤ := Equiv.subLeft (-1 : ℤ)
    calc S = ∑' k : ℤ, (-1 : ℂ) ^ (e k) * q ^ ((e k) * (e k + 1) / 2) :=
          (e.tsum_eq fun k : ℤ => (-1 : ℂ) ^ k * q ^ (k * (k + 1) / 2)).symm
      _ = ∑' k : ℤ, -((-1 : ℂ) ^ k * q ^ (k * (k + 1) / 2)) := by
          congr 1; ext k
          simp only [e, Equiv.subLeft_apply]
          have h1 : (-1 - k) * (-1 - k + 1) = k * (k + 1) := by ring
          rw [h1]
          have h2 : (-1 : ℂ) ^ (-1 - k) = -((-1 : ℂ) ^ k) := by
            rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one, zpow_neg, inv_neg, inv_one,
              neg_one_mul]
            have hinv : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
              rw [← inv_zpow, inv_neg, inv_one]
            rw [hinv]
          rw [h2, neg_mul]
      _ = -S := tsum_neg
  have h2S : (2 : ℂ) * S = 0 := by linear_combination heq
  exact (mul_eq_zero.mp h2S).resolve_left (by norm_num)

private lemma tsum_jTheta_5diss1 {ω q : ℂ} (hω : IsPrimitiveRoot ω 5) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    TauCeti.qPochhammerInf (ω * q) q * TauCeti.qPochhammerInf (ω⁻¹ * q) q * Jb 1 q =
      Jba 25 10 q + (ω ^ 2 + ω⁻¹ ^ 2) * q * Jba 25 5 q := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by decide)
  have hω1 : ω ≠ 1 := hω.ne_one (by decide)
  have hω5 : ω ^ 5 = 1 := hω.pow_eq_one
  have h1ω : 1 - ω ≠ 0 := sub_ne_zero.mpr hω1.symm
  have hωz5 : ∀ k : ℤ, ω ^ (5 * k) = 1 := fun k => by rw [zpow_mul, zpow_ofNat, hω5, one_zpow]
  have hq25 : ‖q ^ 25‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hq25_0 : q ^ 25 ≠ 0 := pow_ne_zero 25 hq0
  have hneg1 : ∀ k : ℤ, (-1 : ℂ) ^ (5 * k) = (-1 : ℂ) ^ k := by
    intro k
    rw [zpow_mul, zpow_ofNat]
    norm_num
  have hlhs : (1 - ω) * (TauCeti.qPochhammerInf (ω * q) q * TauCeti.qPochhammerInf (ω⁻¹ * q) q *
      Jb 1 q) = jTheta ω q := by
    rw [jTheta_eq_prod hq, Jb_def, pow_one, TauCeti.qPochhammerInf_eq_mul_shift hq ω]
    have : q * ω⁻¹ = ω⁻¹ * q := mul_comm q ω⁻¹
    rw [this]; ring
  have hsum_j : Summable fun n : ℤ => (-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) * ω ^ n :=
    (QCalculus.summable_norm_jacobi_triple_product hq hω0).of_norm
  have hj := jTheta_eq_tsum hq hω0
  rw [tsum_int_split_five hsum_j] at hj
  have hJba_tsum : ∀ a : ℤ, Jba 25 a q =
      ∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (25 * (k * (k - 1) / 2) + a * k) := by
    intro a
    rw [Jba_def, jTheta_eq_tsum hq25 (zpow_ne_zero _ hq0)]
    congr 1; ext k
    rw [mul_assoc, ← zpow_natCast q 25, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hq0]
    norm_cast
  have hdiv5 : ∀ (k r : ℤ), (5 * k + r) * (5 * k + r - 1) / 2 =
      25 * (k * (k - 1) / 2) + (5 * r + 10) * k + r * (r - 1) / 2 := by
    intro k r
    have h2k : 2 ∣ k * (k - 1) := by
      rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (2 * t - 1), by subst ht; ring⟩
      · exact ⟨(2 * t + 1) * t, by subst ht; ring⟩
    have h2r : 2 ∣ r * (r - 1) := by
      rcases Int.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (2 * t - 1), by subst ht; ring⟩
      · exact ⟨(2 * t + 1) * t, by subst ht; ring⟩
    obtain ⟨m, hm⟩ := h2k
    obtain ⟨s, hs⟩ := h2r
    have hid : (5 * k + r) * (5 * k + r - 1) =
        2 * (25 * m + (5 * r + 10) * k + s) := by nlinarith
    rw [hm, hs, hid, Int.mul_ediv_cancel_left _ (by decide),
      Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
  have hr0 : (∑' k : ℤ, (-1 : ℂ) ^ (5 * k) * q ^ ((5 * k) * (5 * k - 1) / 2) * ω ^ (5 * k)) =
      Jba 25 10 q := by
    rw [hJba_tsum 10]
    congr 1; ext k
    have hd := hdiv5 k 0
    norm_num at hd
    rw [hd, hneg1, hωz5, mul_one]
  have hr1 : (∑' k : ℤ, (-1 : ℂ) ^ (5 * k + 1) * q ^ ((5 * k + 1) * (5 * k + 1 - 1) / 2) *
      ω ^ (5 * k + 1)) = -ω * Jba 25 15 q := by
    rw [hJba_tsum 15, ← tsum_mul_left]
    congr 1; ext k
    have hd := hdiv5 k 1
    norm_num at hd
    rw [add_sub_cancel_right, hd, zpow_add₀ (by norm_num), zpow_add₀ hω0, hneg1, hωz5, zpow_one,
      zpow_one]
    ring
  have hr2 : (∑' k : ℤ, (-1 : ℂ) ^ (5 * k + 2) * q ^ ((5 * k + 2) * (5 * k + 2 - 1) / 2) *
      ω ^ (5 * k + 2)) = ω ^ 2 * q * Jba 25 20 q := by
    rw [hJba_tsum 20, ← tsum_mul_left]
    congr 1; ext k
    have hd := hdiv5 k 2
    norm_num at hd
    rw [hd, zpow_add₀ (by norm_num), zpow_add₀ hω0, hneg1, hωz5, zpow_add₀ hq0, zpow_one]
    norm_num; ring
  have hr3 : (∑' k : ℤ, (-1 : ℂ) ^ (5 * k + 3) * q ^ ((5 * k + 3) * (5 * k + 3 - 1) / 2) *
      ω ^ (5 * k + 3)) = 0 := by
    have hrew : (fun k : ℤ => (-1 : ℂ) ^ (5 * k + 3) *
        q ^ ((5 * k + 3) * (5 * k + 3 - 1) / 2) * ω ^ (5 * k + 3)) =
        fun k : ℤ => -(ω ^ 3 * q ^ 3) * ((-1 : ℂ) ^ k * (q ^ 25) ^ (k * (k + 1) / 2)) := by
      ext k
      have h2k : 2 ∣ k * (k + 1) := by
        rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (2 * t + 1), by subst ht; ring⟩
        · exact ⟨(2 * t + 1) * (t + 1), by subst ht; ring⟩
      obtain ⟨m, hm⟩ := h2k
      have h3 : (5 * k + 3) * (5 * k + 3 - 1) = 2 * (25 * m + 3) := by linarith
      rw [hm, h3, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide),
        zpow_add₀ (by norm_num), zpow_add₀ hω0, hneg1, hωz5, zpow_add₀ hq0,
        ← zpow_natCast q 25, ← zpow_mul]
      norm_num; ring
    rw [hrew, tsum_mul_left, tsum_negOnePow_zpow_add_cancel hq25, mul_zero]
  have hr4 : (∑' k : ℤ, (-1 : ℂ) ^ (5 * k + 4) * q ^ ((5 * k + 4) * (5 * k + 4 - 1) / 2) *
      ω ^ (5 * k + 4)) = -(ω ^ 4 * q) * Jba 25 5 q := by
    rw [hJba_tsum 5, ← tsum_mul_left]
    let e : ℤ ≃ ℤ := Equiv.subRight (1 : ℤ)
    rw [← e.tsum_eq]
    congr 1; ext k
    have h2k : 2 ∣ k * (k - 1) := by
      rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (2 * t - 1), by subst ht; ring⟩
      · exact ⟨(2 * t + 1) * t, by subst ht; ring⟩
    obtain ⟨m, hm⟩ := h2k
    have h4 : (5 * (k - 1) + 4) * (5 * (k - 1) + 4 - 1) = 2 * (25 * m + 5 * k + 1) := by linarith
    simp only [e, Equiv.subRight_apply]
    rw [hm, h4, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    have hexp : 5 * (k - 1) + 4 = 5 * k - 1 := by ring
    rw [hexp, sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_add₀ hω0, hneg1, hωz5, zpow_neg_one,
      zpow_neg_one, zpow_add₀ hq0, zpow_one]
    have hinv : ω⁻¹ = ω ^ 4 := by
      apply mul_left_cancel₀ hω0
      rw [mul_inv_cancel₀ hω0, show ω * ω ^ 4 = ω ^ 5 by ring, hω5]
    rw [hinv]
    norm_num; ring
  rw [hr0, hr1, hr2, hr3, hr4] at hj
  have hsym15 : Jba 25 15 q = Jba 25 10 q := by
    rw [Jba_def, Jba_def, ← jTheta_mul_inv hq25 hq25_0 (zpow_ne_zero _ hq0)]
    congr 1; rw [← zpow_natCast q 25, ← div_eq_mul_inv, ← zpow_sub₀ hq0]; norm_num
  have hsym20 : Jba 25 20 q = Jba 25 5 q := by
    rw [Jba_def, Jba_def, ← jTheta_mul_inv hq25 hq25_0 (zpow_ne_zero _ hq0)]
    congr 1; rw [← zpow_natCast q 25, ← div_eq_mul_inv, ← zpow_sub₀ hq0]; norm_num
  rw [hsym15, hsym20] at hj
  have hfac : ω ^ 2 - ω ^ 4 = (1 - ω) * (ω ^ 2 + ω⁻¹ ^ 2) := by
    have hinv2 : ω⁻¹ ^ 2 = ω ^ 3 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hω0)
      rw [← mul_pow, mul_inv_cancel₀ hω0, one_pow, show ω ^ 2 * ω ^ 3 = ω ^ 5 by ring, hω5]
    rw [hinv2]; ring
  apply mul_left_cancel₀ h1ω
  rw [hlhs, hj]
  linear_combination hfac * (q * Jba 25 5 q)

/-- General primitive 5th root version of the first mod-5 theta dissection:
for any primitive 5th root of unity $\omega$,
$(\omega X; X)_\infty (\omega^{-1} X; X)_\infty J_1 =
J_{25,10} + (\omega^2 + \omega^{-2}) X J_{25,5}$. -/
theorem eq_5diss1_of_isPrimitiveRoot {ω : ℂ} (hω : IsPrimitiveRoot ω 5) :
    qPochInfPS (C ω * X) X * qPochInfPS (C ω⁻¹ * X) X * JbPS 1 =
      JbaPS 25 10 + C (ω ^ 2 + ω⁻¹ ^ 2) * X * JbaPS 25 5 := by
  have hL_norm : ∀ q : ℂ, ‖q‖ < 1 →
      Summable fun n : ℕ =>
        ‖coeff n (qPochInfPS (C ω * X) X * qPochInfPS (C ω⁻¹ * X) X * JbPS 1) * q ^ n‖ := by
    intro q hq
    have h1 : Summable fun n : ℕ => ‖coeff n (qPochInfPS (C ω * X) X) * q ^ n‖ := by
      simpa using summable_norm_coeff_qPochInfPS (c := ω) (a := 1) (b := 1) one_pos hq
    have h2 : Summable fun n : ℕ => ‖coeff n (qPochInfPS (C ω⁻¹ * X) X) * q ^ n‖ := by
      simpa using summable_norm_coeff_qPochInfPS (c := ω⁻¹) (a := 1) (b := 1) one_pos hq
    exact summable_norm_coeff_mul (summable_norm_coeff_mul h1 h2)
      (summable_norm_coeff_JbPS one_pos hq)
  have hR_norm : ∀ q : ℂ, ‖q‖ < 1 →
      Summable fun n : ℕ =>
        ‖coeff n (JbaPS 25 10 + C (ω ^ 2 + ω⁻¹ ^ 2) * X * JbaPS 25 5) * q ^ n‖ := by
    intro q hq
    have h1 := summable_norm_coeff_JbaPS (b := 25) (a := 10) (by decide) (by decide) hq
    have h2 := summable_norm_coeff_JbaPS (b := 25) (a := 5) (by decide) (by decide) hq
    have h3 : Summable fun n : ℕ => ‖coeff n (C (ω ^ 2 + ω⁻¹ ^ 2) * X) * q ^ n‖ := by
      apply summable_of_ne_finset_zero (s := {1})
      intro n hn
      simp only [Finset.mem_singleton] at hn
      simp only [coeff_C_mul, coeff_X, hn, ↓reduceIte, mul_zero, zero_mul, norm_zero]
    have h23 := summable_norm_coeff_mul h3 h2
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (h1.add h23)
    rw [map_add, add_mul]
    exact norm_add_le _ _
  refine powerSeries_eq_of_tsum_eq_on_ball zero_lt_one
    (fun q hq => (hL_norm q hq).of_norm) (fun q hq => (hR_norm q hq).of_norm) fun q hq => ?_
  have h1 : Summable fun n : ℕ => ‖coeff n (qPochInfPS (C ω * X) X) * q ^ n‖ := by
    simpa using summable_norm_coeff_qPochInfPS (c := ω) (a := 1) (b := 1) one_pos hq
  have h2 : Summable fun n : ℕ => ‖coeff n (qPochInfPS (C ω⁻¹ * X) X) * q ^ n‖ := by
    simpa using summable_norm_coeff_qPochInfPS (c := ω⁻¹) (a := 1) (b := 1) one_pos hq
  have h3 := summable_norm_coeff_JbPS one_pos hq
  rw [tsum_coeff_mul (summable_norm_coeff_mul h1 h2) h3, tsum_coeff_mul h1 h2]
  have he1 : (∑' n : ℕ, coeff n (qPochInfPS (C ω * X) X) * q ^ n) =
      TauCeti.qPochhammerInf (ω * q) q := by
    simpa using tsum_coeff_qPochInfPS_eq_qPochhammerInf (c := ω) (a := 1) (b := 1) one_pos hq
  have he2 : (∑' n : ℕ, coeff n (qPochInfPS (C ω⁻¹ * X) X) * q ^ n) =
      TauCeti.qPochhammerInf (ω⁻¹ * q) q := by
    simpa using tsum_coeff_qPochInfPS_eq_qPochhammerInf (c := ω⁻¹) (a := 1) (b := 1) one_pos hq
  rw [he1, he2, tsum_coeff_JbPS_eq_Jb one_pos hq]
  have hR1 := summable_norm_coeff_JbaPS (b := 25) (a := 10) (by decide) (by decide) hq
  have hR2 := summable_norm_coeff_JbaPS (b := 25) (a := 5) (by decide) (by decide) hq
  have hR3 : Summable fun n : ℕ => ‖coeff n (C (ω ^ 2 + ω⁻¹ ^ 2) * X) * q ^ n‖ := by
    apply summable_of_ne_finset_zero (s := {1})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    simp only [coeff_C_mul, coeff_X, hn, ↓reduceIte, mul_zero, zero_mul, norm_zero]
  have hRsum : (∑' n : ℕ, coeff n (JbaPS 25 10 + C (ω ^ 2 + ω⁻¹ ^ 2) * X * JbaPS 25 5) * q ^ n) =
      (∑' n : ℕ, coeff n (JbaPS 25 10) * q ^ n) +
        (∑' n : ℕ, coeff n (C (ω ^ 2 + ω⁻¹ ^ 2) * X * JbaPS 25 5) * q ^ n) := by
    have hadd : ∀ n : ℕ,
        coeff n (JbaPS 25 10 + C (ω ^ 2 + ω⁻¹ ^ 2) * X * JbaPS 25 5) * q ^ n =
          coeff n (JbaPS 25 10) * q ^ n +
            coeff n (C (ω ^ 2 + ω⁻¹ ^ 2) * X * JbaPS 25 5) * q ^ n :=
      fun n => by rw [map_add, add_mul]
    simp_rw [hadd]
    exact hR1.of_norm.tsum_add (summable_norm_coeff_mul hR3 hR2).of_norm
  rw [hRsum, tsum_coeff_mul hR3 hR2,
    tsum_coeff_JbaPS_eq_Jba (b := 25) (a := 10) (by decide) (by decide) hq,
    tsum_coeff_JbaPS_eq_Jba (b := 25) (a := 5) (by decide) (by decide) hq]
  have hCX : (∑' n : ℕ, coeff n (C (ω ^ 2 + ω⁻¹ ^ 2) * X) * q ^ n) = (ω ^ 2 + ω⁻¹ ^ 2) * q := by
    rw [tsum_eq_single 1]
    · simp
    · intro n hn; simp only [coeff_C_mul, coeff_X, hn, ↓reduceIte, mul_zero, zero_mul]
  rw [hCX]
  by_cases hq0 : q = 0
  · subst hq0
    simp [Jb_def, Jba_def, jTheta_def, TauCeti.qTheta_zero_left]
  · exact tsum_jTheta_5diss1 hω hq hq0

/-- First mod-5 theta dissection for $\zeta_5 = \exp(2\pi i / 5)$. -/
theorem eq_5diss1 :
    qPochInfPS (C zeta5 * X) X * qPochInfPS (C zeta5⁻¹ * X) X * JbPS 1 =
      JbaPS 25 10 + C (zeta5 ^ 2 + zeta5⁻¹ ^ 2) * X * JbaPS 25 5 :=
  eq_5diss1_of_isPrimitiveRoot isPrimitiveRoot_zeta5

private lemma Jb_one_eq_tsum_pentagonal {q : ℂ} (hq : ‖q‖ < 1) :
    Jb 1 q = ∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) := by
  have h1 := tsum_coeff_JbPS_eq_Jb one_pos hq
  rw [← h1, JbPS_eq_expand one_ne_zero, PowerSeries.expand_one, AlgHom.id_apply]
  have hpent : ∀ k : ℤ, ((pentagonal k : ℕ) : ℤ) = k * (3 * k - 1) / 2 := by
    intro k
    rw [pentagonal_def]
    have hnn : 0 ≤ k * (3 * k - 1) / 2 := by
      have : 0 ≤ k * (3 * k - 1) := by
        cases k with
        | ofNat n =>
          change 0 ≤ (n : ℤ) * (3 * (n : ℤ) - 1)
          cases n with
          | zero => simp
          | succ m => push_cast; nlinarith
        | negSucc n =>
          have hns : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
          rw [hns]; push_cast; nlinarith
      exact Int.ediv_nonneg this (by decide)
    exact Int.toNat_of_nonneg hnn
  have heq : (∑' n : ℕ, coeff n (pentagonalSeries ℂ) * q ^ n) =
      ∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (pentagonal k) := by
    rw [← tsum_subtype_eq_of_support_subset (s := Set.range pentagonal)]
    · have hcomp := (Equiv.ofInjective pentagonal pentagonal_injective).tsum_eq
        (fun x : Set.range pentagonal => coeff (x : ℕ) (pentagonalSeries ℂ) * q ^ (x : ℕ))
      rw [← hcomp]
      congr 1; ext k
      simp only [Equiv.ofInjective_apply, coeff_pentagonalSeries_pentagonal]
      congr 1
      exact Int.cast_negOnePow ℂ k
    · intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      by_contra hnot
      exact hn (by rw [coeff_pentagonalSeries_eq_zero ℂ hnot, zero_mul])
  rw [heq]
  congr 1; ext k
  rw [← zpow_natCast, hpent]

private lemma Jb_one_five_dissect_analytic {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Jb 1 q * Jba 25 5 q * Jba 25 10 q =
      Jb 25 q * (Jba 25 10 q ^ 2 - q * Jba 25 5 q * Jba 25 10 q - q ^ 2 * Jba 25 5 q ^ 2) := by
  have hq25 : ‖q ^ 25‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hq5_0 : q ^ 5 ≠ 0 := pow_ne_zero 5 hq0
  have hq10_0 : q ^ 10 ≠ 0 := pow_ne_zero 10 hq0
  have hq25_0 : q ^ 25 ≠ 0 := pow_ne_zero 25 hq0
  have hsum : Summable fun n : ℤ => (-1 : ℂ) ^ n * q ^ (n * (3 * n - 1) / 2) := by
    have := QCalculus.summable_norm_quintuple_product_left (x := 1) hq one_ne_zero
    simpa using this.of_norm
  have hpent := Jb_one_eq_tsum_pentagonal hq
  rw [tsum_int_split_five hsum] at hpent
  have hqp5 := QCalculus.tsum_quintuple_product (x := q ^ 5) (q := q ^ 25) hq25 hq5_0
  have hqp10 := QCalculus.tsum_quintuple_product (x := q ^ 10) (q := q ^ 25) hq25 hq10_0
  have hqp5_split : QCalculus.quintupleProduct (q ^ 5) (q ^ 25) =
      (∑' k : ℤ, (-1 : ℂ) ^ k * (q ^ 25) ^ (k * (3 * k - 1) / 2) * (q ^ 5) ^ (3 * k)) +
      (∑' k : ℤ, (-1 : ℂ) ^ k * (q ^ 25) ^ (k * (3 * k - 1) / 2) * (q ^ 5) ^ (1 - 3 * k)) := by
    rw [← hqp5]
    have hL := (QCalculus.summable_norm_quintuple_product_left hq25 hq5_0).of_norm
    have hR := (QCalculus.summable_norm_quintuple_product_inv_branch hq25 hq5_0).of_norm
    rw [← hL.tsum_add hR]
    congr 1; ext k; ring
  have hqp10_split : QCalculus.quintupleProduct (q ^ 10) (q ^ 25) =
      (∑' k : ℤ, (-1 : ℂ) ^ k * (q ^ 25) ^ (k * (3 * k - 1) / 2) * (q ^ 10) ^ (3 * k)) +
      (∑' k : ℤ, (-1 : ℂ) ^ k * (q ^ 25) ^ (k * (3 * k - 1) / 2) * (q ^ 10) ^ (1 - 3 * k)) := by
    rw [← hqp10]
    have hL := (QCalculus.summable_norm_quintuple_product_left hq25 hq10_0).of_norm
    have hR := (QCalculus.summable_norm_quintuple_product_inv_branch hq25 hq10_0).of_norm
    rw [← hL.tsum_add hR]
    congr 1; ext k; ring
  have h2k3 : ∀ k : ℤ, 2 ∣ k * (3 * k - 1) := by
    intro k
    rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (6 * t - 1), by subst ht; ring⟩
    · exact ⟨(2 * t + 1) * (3 * t + 1), by subst ht; ring⟩
  have hneg1 : ∀ k : ℤ, (-1 : ℂ) ^ (-5 * k) = (-1 : ℂ) ^ k := by
    intro k
    rw [zpow_mul]
    norm_num
  have h0 : (∑' k : ℤ, (-1 : ℂ) ^ (5 * k) * q ^ ((5 * k) * (3 * (5 * k) - 1) / 2)) =
      ∑' k : ℤ, (-1 : ℂ) ^ k * (q ^ 25) ^ (k * (3 * k - 1) / 2) * (q ^ 5) ^ (3 * k) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    congr 1; ext k
    obtain ⟨m, hm⟩ := h2k3 k
    have hid : 5 * (-k) * (3 * (5 * (-k)) - 1) = 2 * (25 * m + 15 * k) := by linarith
    simp only [Equiv.neg_apply]
    rw [hm, hid, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide),
      show (5 : ℤ) * -k = -5 * k by ring, hneg1, mul_assoc, ← zpow_natCast q 25,
      ← zpow_natCast q 5, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hq0]
    congr 2; ring
  have h2 : (∑' k : ℤ, (-1 : ℂ) ^ (5 * k + 2) * q ^ ((5 * k + 2) * (3 * (5 * k + 2) - 1) / 2)) =
      ∑' k : ℤ, (-1 : ℂ) ^ k * (q ^ 25) ^ (k * (3 * k - 1) / 2) * (q ^ 5) ^ (1 - 3 * k) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    congr 1; ext k
    obtain ⟨m, hm⟩ := h2k3 k
    have hid : (5 * (-k) + 2) * (3 * (5 * (-k) + 2) - 1) = 2 * (25 * m + 5 * (1 - 3 * k)) := by
      linarith
    simp only [Equiv.neg_apply]
    rw [hm, hid, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide),
      zpow_add₀ (by norm_num), show (5 : ℤ) * -k = -5 * k by ring, hneg1,
      ← zpow_natCast q 25, ← zpow_natCast q 5, ← zpow_mul, ← zpow_mul]
    simp only [mul_assoc, ← zpow_add₀ hq0]
    norm_num
  have h1 : (∑' k : ℤ, (-1 : ℂ) ^ (5 * k + 1) * q ^ ((5 * k + 1) * (3 * (5 * k + 1) - 1) / 2)) =
      -(q * Jb 25 q) := by
    have hJb25 : Jb 25 q = ∑' k : ℤ, (-1 : ℂ) ^ k * (q ^ 25) ^ (k * (3 * k - 1) / 2) := by
      simpa [Jb_def, pow_one] using Jb_one_eq_tsum_pentagonal hq25
    rw [hJb25, ← tsum_mul_left, ← tsum_neg, ← (Equiv.neg ℤ).tsum_eq]
    congr 1; ext k
    obtain ⟨m, hm⟩ := h2k3 k
    have hid : (5 * (-k) + 1) * (3 * (5 * (-k) + 1) - 1) = 2 * (25 * m + 1) := by linarith
    simp only [Equiv.neg_apply]
    rw [hm, hid, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide),
      zpow_add₀ (by norm_num), show (5 : ℤ) * -k = -5 * k by ring, hneg1, zpow_add₀ hq0,
      ← zpow_natCast q 25, ← zpow_mul, zpow_one]
    norm_num; ring
  have h4 : (∑' k : ℤ, (-1 : ℂ) ^ (5 * k + 4) * q ^ ((5 * k + 4) * (3 * (5 * k + 4) - 1) / 2)) =
      -(q ^ 2 * ∑' k : ℤ, (-1 : ℂ) ^ k * (q ^ 25) ^ (k * (3 * k - 1) / 2) *
        (q ^ 10) ^ (3 * k)) := by
    rw [← tsum_mul_left, ← tsum_neg]
    let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.subRight 1)
    rw [← e.tsum_eq]
    congr 1; ext k
    obtain ⟨m, hm⟩ := h2k3 k
    have hid : (5 * (-k - 1) + 4) * (3 * (5 * (-k - 1) + 4) - 1) =
        2 * (25 * m + 10 * (3 * k) + 2) := by linarith
    simp only [e, Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
    rw [hm, hid, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    have hexp : 5 * (-k - 1) + 4 = -5 * k - 1 := by ring
    rw [hexp, sub_eq_add_neg, zpow_add₀ (by norm_num), hneg1, zpow_neg_one, zpow_add₀ hq0,
      zpow_add₀ hq0, ← zpow_natCast q 25, ← zpow_natCast q 10, ← zpow_mul, ← zpow_mul]
    norm_num; ring
  have h3 : (∑' k : ℤ, (-1 : ℂ) ^ (5 * k + 3) * q ^ ((5 * k + 3) * (3 * (5 * k + 3) - 1) / 2)) =
      -(q ^ 2 * ∑' k : ℤ, (-1 : ℂ) ^ k * (q ^ 25) ^ (k * (3 * k - 1) / 2) *
        (q ^ 10) ^ (1 - 3 * k)) := by
    rw [← tsum_mul_left, ← tsum_neg, ← (Equiv.neg ℤ).tsum_eq]
    congr 1; ext k
    obtain ⟨m, hm⟩ := h2k3 k
    have hid : (5 * (-k) + 3) * (3 * (5 * (-k) + 3) - 1) =
        2 * (25 * m + 10 * (1 - 3 * k) + 2) := by linarith
    simp only [Equiv.neg_apply]
    rw [hm, hid, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide),
      zpow_add₀ (by norm_num), show (5 : ℤ) * -k = -5 * k by ring, hneg1, zpow_add₀ hq0,
      zpow_add₀ hq0, ← zpow_natCast q 25, ← zpow_natCast q 10, ← zpow_mul, ← zpow_mul]
    norm_num; ring
  have hJb1 : Jb 1 q = QCalculus.quintupleProduct (q ^ 5) (q ^ 25) - q * Jb 25 q -
      q ^ 2 * QCalculus.quintupleProduct (q ^ 10) (q ^ 25) := by
    rw [hpent, h0, h1, h2, h3, h4, hqp5_split, hqp10_split]
    ring
  have hfac5 : Jb 25 q * Jba 25 10 q =
      QCalculus.quintupleProduct (q ^ 5) (q ^ 25) * Jba 25 5 q := by
    have hqpf := QCalculus.qPochhammerInf_sq_mul_eq_quintupleProduct_mul (x := q ^ 5)
      (q := q ^ 25) hq25 hq5_0
    have h10 : (q ^ 5) ^ 2 = q ^ 10 := by ring
    rw [h10] at hqpf
    rw [Jb_def, Jba_def, Jba_def, jTheta_eq_prod hq25, jTheta_eq_prod hq25]
    simp only [zpow_ofNat, div_eq_mul_inv] at hqpf ⊢
    linear_combination TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) * hqpf
  have hfac10 : Jb 25 q * Jba 25 5 q =
      QCalculus.quintupleProduct (q ^ 10) (q ^ 25) * Jba 25 10 q := by
    have hsym : Jba 25 20 q = Jba 25 5 q := by
      rw [Jba_def, Jba_def, ← jTheta_mul_inv hq25 hq25_0 (zpow_ne_zero _ hq0)]
      congr 1; rw [← zpow_natCast q 25, ← div_eq_mul_inv, ← zpow_sub₀ hq0]; norm_num
    rw [← hsym]
    have hqpf := QCalculus.qPochhammerInf_sq_mul_eq_quintupleProduct_mul (x := q ^ 10)
      (q := q ^ 25) hq25 hq10_0
    have h20 : (q ^ 10) ^ 2 = q ^ 20 := by ring
    rw [h20] at hqpf
    rw [Jb_def, Jba_def, Jba_def, jTheta_eq_prod hq25, jTheta_eq_prod hq25]
    simp only [zpow_ofNat, div_eq_mul_inv] at hqpf ⊢
    linear_combination TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) * hqpf
  rw [hJb1]
  linear_combination -(Jba 25 10 q) * hfac5 + q ^ 2 * Jba 25 5 q * hfac10

/-- Second mod-5 theta dissection:
$E(X) = J_1 = J_{25} (J_{25,10} / J_{25,5} - X - X^2 J_{25,5} / J_{25,10})$. -/
theorem eq_5diss2 :
    JbPS 1 = JbPS 25 * (JbaPS 25 10 * invOfUnit (JbaPS 25 5) 1 - X -
      X ^ 2 * JbaPS 25 5 * invOfUnit (JbaPS 25 10) 1) := by
  have hc5 : constantCoeff (JbaPS 25 5) = 1 := constantCoeff_JbaPS (by decide) (by decide)
  have hc10 : constantCoeff (JbaPS 25 10) = 1 := constantCoeff_JbaPS (by decide) (by decide)
  have hcleared : JbPS 1 * JbaPS 25 5 * JbaPS 25 10 =
      JbPS 25 * (JbaPS 25 10 ^ 2 - X * JbaPS 25 5 * JbaPS 25 10 - X ^ 2 * JbaPS 25 5 ^ 2) := by
    have hX : ∀ (k : ℕ) (q : ℂ), Summable fun n : ℕ => ‖coeff n ((X : ℂ⟦X⟧) ^ k) * q ^ n‖ := by
      intro k q
      apply summable_of_ne_finset_zero (s := {k})
      intro n hn
      simp only [Finset.mem_singleton] at hn
      simp [coeff_X_pow, hn]
    have hX_val : ∀ (k : ℕ) (q : ℂ),
        (∑' n : ℕ, coeff n ((X : ℂ⟦X⟧) ^ k) * q ^ n) = q ^ k := by
      intro k q
      rw [tsum_eq_single k]
      · simp
      · intro n hn; simp [coeff_X_pow, hn]
    have hL_norm : ∀ q : ℂ, ‖q‖ < 1 →
        Summable fun n : ℕ => ‖coeff n (JbPS 1 * JbaPS 25 5 * JbaPS 25 10) * q ^ n‖ :=
      fun q hq => summable_norm_coeff_mul
        (summable_norm_coeff_mul (summable_norm_coeff_JbPS one_pos hq)
          (summable_norm_coeff_JbaPS (b := 25) (a := 5) (by decide) (by decide) hq))
        (summable_norm_coeff_JbaPS (b := 25) (a := 10) (by decide) (by decide) hq)
    have hR_inner_norm : ∀ q : ℂ, ‖q‖ < 1 →
        Summable fun n : ℕ => ‖coeff n (JbaPS 25 10 ^ 2 - X * JbaPS 25 5 * JbaPS 25 10 -
          X ^ 2 * JbaPS 25 5 ^ 2) * q ^ n‖ := by
      intro q hq
      have h5 := summable_norm_coeff_JbaPS (b := 25) (a := 5) (by decide) (by decide) hq
      have h10 := summable_norm_coeff_JbaPS (b := 25) (a := 10) (by decide) (by decide) hq
      have ht1 : Summable fun n : ℕ => ‖coeff n (JbaPS 25 10 ^ 2) * q ^ n‖ := by
        rw [sq]; exact summable_norm_coeff_mul h10 h10
      have ht2 : Summable fun n : ℕ => ‖coeff n (X * JbaPS 25 5 * JbaPS 25 10) * q ^ n‖ := by
        have hX1 : Summable fun n : ℕ => ‖coeff n (X : ℂ⟦X⟧) * q ^ n‖ := by
          simpa using hX 1 q
        exact summable_norm_coeff_mul (summable_norm_coeff_mul hX1 h5) h10
      have ht3 : Summable fun n : ℕ => ‖coeff n (X ^ 2 * JbaPS 25 5 ^ 2) * q ^ n‖ := by
        rw [sq (JbaPS 25 5)]
        exact summable_norm_coeff_mul (hX 2 q) (summable_norm_coeff_mul h5 h5)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        ((ht1.add ht2).add ht3)
      simp only [map_sub, sub_mul]
      calc ‖coeff n (JbaPS 25 10 ^ 2) * q ^ n - coeff n (X * JbaPS 25 5 * JbaPS 25 10) * q ^ n -
            coeff n (X ^ 2 * JbaPS 25 5 ^ 2) * q ^ n‖
          ≤ ‖coeff n (JbaPS 25 10 ^ 2) * q ^ n -
              coeff n (X * JbaPS 25 5 * JbaPS 25 10) * q ^ n‖ +
              ‖coeff n (X ^ 2 * JbaPS 25 5 ^ 2) * q ^ n‖ := norm_sub_le _ _
        _ ≤ ‖coeff n (JbaPS 25 10 ^ 2) * q ^ n‖ +
              ‖coeff n (X * JbaPS 25 5 * JbaPS 25 10) * q ^ n‖ +
              ‖coeff n (X ^ 2 * JbaPS 25 5 ^ 2) * q ^ n‖ := by
            gcongr; exact norm_sub_le _ _
    have hR_norm : ∀ q : ℂ, ‖q‖ < 1 →
        Summable fun n : ℕ => ‖coeff n (JbPS 25 * (JbaPS 25 10 ^ 2 -
          X * JbaPS 25 5 * JbaPS 25 10 - X ^ 2 * JbaPS 25 5 ^ 2)) * q ^ n‖ :=
      fun q hq => summable_norm_coeff_mul (summable_norm_coeff_JbPS (by decide) hq)
        (hR_inner_norm q hq)
    refine powerSeries_eq_of_tsum_eq_on_ball zero_lt_one
      (fun q hq => (hL_norm q hq).of_norm) (fun q hq => (hR_norm q hq).of_norm) fun q hq => ?_
    have h1 := summable_norm_coeff_JbPS one_pos hq
    have h25 := summable_norm_coeff_JbPS (b := 25) (by decide) hq
    have h5 := summable_norm_coeff_JbaPS (b := 25) (a := 5) (by decide) (by decide) hq
    have h10 := summable_norm_coeff_JbaPS (b := 25) (a := 10) (by decide) (by decide) hq
    have hX1 : Summable fun n : ℕ => ‖coeff n (X : ℂ⟦X⟧) * q ^ n‖ := by simpa using hX 1 q
    rw [tsum_coeff_mul (summable_norm_coeff_mul h1 h5) h10, tsum_coeff_mul h1 h5,
      tsum_coeff_JbPS_eq_Jb one_pos hq,
      tsum_coeff_JbaPS_eq_Jba (b := 25) (a := 5) (by decide) (by decide) hq,
      tsum_coeff_JbaPS_eq_Jba (b := 25) (a := 10) (by decide) (by decide) hq]
    rw [tsum_coeff_mul h25 (hR_inner_norm q hq), tsum_coeff_JbPS_eq_Jb (by decide) hq]
    have ht1 : Summable fun n : ℕ => ‖coeff n (JbaPS 25 10 ^ 2) * q ^ n‖ := by
      rw [sq]; exact summable_norm_coeff_mul h10 h10
    have ht2 := summable_norm_coeff_mul (summable_norm_coeff_mul hX1 h5) h10
    have ht3 : Summable fun n : ℕ => ‖coeff n (X ^ 2 * JbaPS 25 5 ^ 2) * q ^ n‖ := by
      rw [sq (JbaPS 25 5)]
      exact summable_norm_coeff_mul (hX 2 q) (summable_norm_coeff_mul h5 h5)
    have ht12 : Summable fun n : ℕ =>
        coeff n (JbaPS 25 10 ^ 2 - X * JbaPS 25 5 * JbaPS 25 10) * q ^ n := by
      simpa [map_sub, sub_mul] using ht1.of_norm.sub ht2.of_norm
    have hRsplit : (∑' n : ℕ, coeff n (JbaPS 25 10 ^ 2 - X * JbaPS 25 5 * JbaPS 25 10 -
        X ^ 2 * JbaPS 25 5 ^ 2) * q ^ n) =
        (∑' n : ℕ, coeff n (JbaPS 25 10 ^ 2) * q ^ n) -
        (∑' n : ℕ, coeff n (X * JbaPS 25 5 * JbaPS 25 10) * q ^ n) -
        (∑' n : ℕ, coeff n (X ^ 2 * JbaPS 25 5 ^ 2) * q ^ n) := by
      have s1 : (∑' n : ℕ, coeff n (JbaPS 25 10 ^ 2 - X * JbaPS 25 5 * JbaPS 25 10 -
          X ^ 2 * JbaPS 25 5 ^ 2) * q ^ n) =
          (∑' n : ℕ, coeff n (JbaPS 25 10 ^ 2 - X * JbaPS 25 5 * JbaPS 25 10) * q ^ n) -
          (∑' n : ℕ, coeff n (X ^ 2 * JbaPS 25 5 ^ 2) * q ^ n) := by
        simpa [map_sub, sub_mul] using ht12.tsum_sub ht3.of_norm
      have s2 : (∑' n : ℕ, coeff n (JbaPS 25 10 ^ 2 - X * JbaPS 25 5 * JbaPS 25 10) * q ^ n) =
          (∑' n : ℕ, coeff n (JbaPS 25 10 ^ 2) * q ^ n) -
          (∑' n : ℕ, coeff n (X * JbaPS 25 5 * JbaPS 25 10) * q ^ n) := by
        simpa [map_sub, sub_mul] using ht1.of_norm.tsum_sub ht2.of_norm
      rw [s1, s2]
    rw [hRsplit]
    have hv1 : (∑' n : ℕ, coeff n (JbaPS 25 10 ^ 2) * q ^ n) = Jba 25 10 q ^ 2 := by
      rw [sq, tsum_coeff_mul h10 h10,
        tsum_coeff_JbaPS_eq_Jba (b := 25) (a := 10) (by decide) (by decide) hq, sq]
      norm_cast
    have hv2 : (∑' n : ℕ, coeff n (X * JbaPS 25 5 * JbaPS 25 10) * q ^ n) =
        q * Jba 25 5 q * Jba 25 10 q := by
      rw [tsum_coeff_mul (summable_norm_coeff_mul hX1 h5) h10, tsum_coeff_mul hX1 h5,
        tsum_coeff_JbaPS_eq_Jba (b := 25) (a := 5) (by decide) (by decide) hq,
        tsum_coeff_JbaPS_eq_Jba (b := 25) (a := 10) (by decide) (by decide) hq]
      have hX1v : (∑' n : ℕ, coeff n (X : ℂ⟦X⟧) * q ^ n) = q := by simpa using hX_val 1 q
      rw [hX1v]
      norm_cast
    have hv3 : (∑' n : ℕ, coeff n (X ^ 2 * JbaPS 25 5 ^ 2) * q ^ n) =
        q ^ 2 * Jba 25 5 q ^ 2 := by
      rw [sq (JbaPS 25 5), tsum_coeff_mul (hX 2 q) (summable_norm_coeff_mul h5 h5),
        tsum_coeff_mul h5 h5, hX_val 2 q,
        tsum_coeff_JbaPS_eq_Jba (b := 25) (a := 5) (by decide) (by decide) hq, sq (Jba 25 5 q)]
      norm_cast
    rw [hv1, hv2, hv3]
    by_cases hq0 : q = 0
    · subst hq0
      simp [Jb_def, Jba_def, jTheta_def, TauCeti.qTheta_zero_left]
    · exact Jb_one_five_dissect_analytic hq hq0
  have hinv5 : JbaPS 25 5 * invOfUnit (JbaPS 25 5) 1 = 1 := by
    rw [PowerSeries.mul_invOfUnit _ 1 hc5]
  have hinv10 : JbaPS 25 10 * invOfUnit (JbaPS 25 10) 1 = 1 := by
    rw [PowerSeries.mul_invOfUnit _ 1 hc10]
  calc JbPS 1 = (JbPS 1 * JbaPS 25 5 * JbaPS 25 10) *
          (invOfUnit (JbaPS 25 5) 1 * invOfUnit (JbaPS 25 10) 1) := by
        linear_combination -(JbPS 1 * invOfUnit (JbaPS 25 10) 1 * JbaPS 25 10) * hinv5 -
          JbPS 1 * hinv10
    _ = JbPS 25 * (JbaPS 25 10 ^ 2 - X * JbaPS 25 5 * JbaPS 25 10 - X ^ 2 * JbaPS 25 5 ^ 2) *
          (invOfUnit (JbaPS 25 5) 1 * invOfUnit (JbaPS 25 10) 1) := by rw [hcleared]
    _ = JbPS 25 * (JbaPS 25 10 * invOfUnit (JbaPS 25 5) 1 - X -
          X ^ 2 * JbaPS 25 5 * invOfUnit (JbaPS 25 10) 1) := by
        linear_combination
          (JbPS 25 * JbaPS 25 10 * invOfUnit (JbaPS 25 5) 1) * hinv10 -
          (JbPS 25 * X * JbaPS 25 5 * invOfUnit (JbaPS 25 5) 1) * hinv10 -
          (JbPS 25 * X) * hinv5 -
          (JbPS 25 * X ^ 2 * JbaPS 25 5 * invOfUnit (JbaPS 25 10) 1) * hinv5

private lemma summable_C_mul_X_pow_of_bound (c : ℤ → ℂ) (e : ℤ → ℕ)
    (hbound : ∀ d : ℕ, ∃ M : ℤ, ∀ k : ℤ, M < |k| → d < e k) :
    Summable fun k : ℤ => C (c k) * (X : ℂ⟦X⟧) ^ (e k) := by
  refine ⟨PowerSeries.mk fun d => ∑' k : ℤ, coeff d (C (c k) * (X : ℂ⟦X⟧) ^ (e k)), ?_⟩
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  rw [coeff_mk]
  obtain ⟨M, hM⟩ := hbound d
  refine (summable_of_ne_finset_zero (s := Finset.Icc (-M) M) fun k hk => ?_).hasSum
  simp only [Finset.mem_Icc, not_and_or, not_le] at hk
  have hgt : d < e k := hM k (by
    rcases hk with h | h <;> rw [lt_abs]
    · right; omega
    · left; omega)
  simp only [coeff_C_mul, coeff_X_pow, hgt.ne, ↓reduceIte, mul_zero]

/-- Third mod-5 theta dissection:
$\theta_4(X) = J_{50,25} - 2 X J_{50,15} + 2 X^4 J_{50,5}$. -/
theorem eq_5diss3 :
    theta4PS = JbaPS 50 25 - C 2 * X * JbaPS 50 15 + C 2 * X ^ 4 * JbaPS 50 5 := by
  have hhas : HasSum (fun n : ℤ => n.negOnePow • (X : ℂ⟦X⟧) ^ n.natAbs ^ 2) theta4PS := by
    rw [theta4PS_def]
    exact PowerSeries.hasSum_rescale_neg_one_ramanujanPhi
  have hterm_eq : ∀ n : ℤ,
      n.negOnePow • (X : ℂ⟦X⟧) ^ n.natAbs ^ 2 = C ((-1 : ℂ) ^ n) * (X : ℂ⟦X⟧) ^ (n.natAbs ^ 2) := by
    intro n
    rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : ℂ →+* ℂ⟦X⟧), Int.cast_negOnePow]
  have htsum : theta4PS = ∑' n : ℤ, C ((-1 : ℂ) ^ n) * (X : ℂ⟦X⟧) ^ (n.natAbs ^ 2) := by
    rw [← hhas.tsum_eq]
    exact congrArg tsum (funext hterm_eq)
  have hsum : Summable fun n : ℤ => C ((-1 : ℂ) ^ n) * (X : ℂ⟦X⟧) ^ (n.natAbs ^ 2) :=
    hhas.summable.congr hterm_eq
  rw [htsum, tsum_int_split_five hsum]
  have hneg1 : ∀ k : ℤ, (-1 : ℂ) ^ (5 * k) = (-1 : ℂ) ^ k := fun k => by
    rw [zpow_mul, zpow_ofNat]; norm_num
  have hnatSq : ∀ m : ℤ, m.natAbs ^ 2 = (m ^ 2).toNat := fun m => by
    rw [← Int.natAbs_sq, ← Nat.cast_pow, Int.toNat_natCast]
  have hdiv2 : ∀ k : ℤ, 50 * (k * (k - 1) / 2) = 25 * k ^ 2 - 25 * k := by
    intro k
    have h2 : 2 ∣ k * (k - 1) := by
      rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (2 * t - 1), by subst ht; ring⟩
      · exact ⟨(2 * t + 1) * t, by subst ht; ring⟩
    obtain ⟨m, hm⟩ := h2
    rw [hm, Int.mul_ediv_cancel_left _ (by decide)]
    linarith
  have hr0 : (∑' k : ℤ, C ((-1 : ℂ) ^ (5 * k)) * (X : ℂ⟦X⟧) ^ ((5 * k).natAbs ^ 2)) =
      JbaPS 50 25 := by
    rw [JbaPS_eq_tsum (b := 50) (a := 25) (by decide) (by decide)]
    refine congrArg tsum (funext fun k => ?_)
    rw [hneg1, hnatSq]
    congr 3
    change (5 * k) ^ 2 = 50 * (k * (k - 1) / 2) + 25 * k
    rw [hdiv2]; ring
  have hsum35 : Summable fun k : ℤ =>
      C ((-1 : ℂ) ^ k) *
        (X : ℂ⟦X⟧) ^ (((50 : ℕ) : ℤ) * (k * (k - 1) / 2) + ((35 : ℕ) : ℤ) * k).toNat := by
    refine summable_C_mul_X_pow_of_bound _ _ fun d => ⟨(d : ℤ) + 1, fun k hk => ?_⟩
    have hid : ((50 : ℕ) : ℤ) * (k * (k - 1) / 2) + ((35 : ℕ) : ℤ) * k = (5 * k + 1) ^ 2 - 1 := by
      change 50 * (k * (k - 1) / 2) + 35 * k = (5 * k + 1) ^ 2 - 1
      rw [hdiv2]; ring
    rw [hid]
    have hsq : (d : ℤ) + 1 < (5 * k + 1) ^ 2 := by
      rw [lt_abs] at hk
      rcases hk with h | h <;> nlinarith
    omega
  have hr1 : (∑' k : ℤ, C ((-1 : ℂ) ^ (5 * k + 1)) * (X : ℂ⟦X⟧) ^ ((5 * k + 1).natAbs ^ 2)) =
      -(X * JbaPS 50 35) := by
    rw [JbaPS_eq_tsum (b := 50) (a := 35) (by decide) (by decide),
      ← hsum35.tsum_mul_left X, ← tsum_neg]
    refine congrArg tsum (funext fun k => ?_)
    rw [zpow_add₀ (by norm_num), hneg1, zpow_one, mul_neg_one, map_neg, neg_mul, hnatSq]
    congr 1
    have hnn : 0 ≤ (50 : ℤ) * (k * (k - 1) / 2) + 35 * k :=
      jba_exp_nonneg (b := 50) (a := 35) (by decide) k
    have hexp : ((5 * k + 1) ^ 2).toNat =
        1 + (((50 : ℕ) : ℤ) * (k * (k - 1) / 2) + ((35 : ℕ) : ℤ) * k).toNat := by
      have : (5 * k + 1) ^ 2 = 1 + ((50 : ℤ) * (k * (k - 1) / 2) + 35 * k) := by
        rw [hdiv2]; ring
      rw [this, Int.toNat_add zero_le_one hnn]; rfl
    rw [hexp, pow_add, pow_one]; ring
  have hr4 : (∑' k : ℤ, C ((-1 : ℂ) ^ (5 * k + 4)) * (X : ℂ⟦X⟧) ^ ((5 * k + 4).natAbs ^ 2)) =
      -(X * JbaPS 50 35) := by
    rw [← hr1]
    let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.subRight 1)
    rw [← e.tsum_eq]
    refine congrArg tsum (funext fun k => ?_)
    simp only [e, Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
    have h1 : 5 * (-k - 1) + 4 = -(5 * k + 1) := by ring
    rw [h1, Int.natAbs_neg, zpow_neg, ← inv_zpow, inv_neg, inv_one]
  have hsum45 : Summable fun k : ℤ =>
      C ((-1 : ℂ) ^ k) *
        (X : ℂ⟦X⟧) ^ (((50 : ℕ) : ℤ) * (k * (k - 1) / 2) + ((45 : ℕ) : ℤ) * k).toNat := by
    refine summable_C_mul_X_pow_of_bound _ _ fun d => ⟨(d : ℤ) + 2, fun k hk => ?_⟩
    have hid : ((50 : ℕ) : ℤ) * (k * (k - 1) / 2) + ((45 : ℕ) : ℤ) * k = (5 * k + 2) ^ 2 - 4 := by
      change 50 * (k * (k - 1) / 2) + 45 * k = (5 * k + 2) ^ 2 - 4
      rw [hdiv2]; ring
    rw [hid]
    have hsq : (d : ℤ) + 4 < (5 * k + 2) ^ 2 := by
      rw [lt_abs] at hk
      rcases hk with h | h <;> nlinarith
    omega
  have hr2 : (∑' k : ℤ, C ((-1 : ℂ) ^ (5 * k + 2)) * (X : ℂ⟦X⟧) ^ ((5 * k + 2).natAbs ^ 2)) =
      X ^ 4 * JbaPS 50 45 := by
    rw [JbaPS_eq_tsum (b := 50) (a := 45) (by decide) (by decide), ← hsum45.tsum_mul_left (X ^ 4)]
    refine congrArg tsum (funext fun k => ?_)
    rw [zpow_add₀ (by norm_num), hneg1, hnatSq]
    have hnn : 0 ≤ (50 : ℤ) * (k * (k - 1) / 2) + 45 * k :=
      jba_exp_nonneg (b := 50) (a := 45) (by decide) k
    have hexp : ((5 * k + 2) ^ 2).toNat =
        4 + (((50 : ℕ) : ℤ) * (k * (k - 1) / 2) + ((45 : ℕ) : ℤ) * k).toNat := by
      have : (5 * k + 2) ^ 2 = 4 + ((50 : ℤ) * (k * (k - 1) / 2) + 45 * k) := by
        rw [hdiv2]; ring
      rw [this, Int.toNat_add (by decide) hnn]; rfl
    rw [hexp, pow_add]; norm_num; ring
  have hr3 : (∑' k : ℤ, C ((-1 : ℂ) ^ (5 * k + 3)) * (X : ℂ⟦X⟧) ^ ((5 * k + 3).natAbs ^ 2)) =
      X ^ 4 * JbaPS 50 45 := by
    rw [← hr2]
    let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.subRight 1)
    rw [← e.tsum_eq]
    refine congrArg tsum (funext fun k => ?_)
    simp only [e, Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
    have h1 : 5 * (-k - 1) + 3 = -(5 * k + 2) := by ring
    rw [h1, Int.natAbs_neg, zpow_neg, ← inv_zpow, inv_neg, inv_one]
  rw [hr0, hr1, hr2, hr3, hr4]
  have hs15 : JbaPS 50 35 = JbaPS 50 15 := by
    simpa using JbaPS_symm (b := 50) (a := 15) (by decide)
  have hs5 : JbaPS 50 45 = JbaPS 50 5 := by
    simpa using JbaPS_symm (b := 50) (a := 5) (by decide)
  rw [hs15, hs5, show (C (2 : ℂ) : ℂ⟦X⟧) = 2 by rw [map_ofNat]]
  ring

/-! ### Section 2: Atkin $U_{5,r}$ Sifting Identities -/

private lemma JbPS_one_five_expand :
    JbPS 1 =
      PowerSeries.expand 5 (NeZero.ne 5) (JbPS 5 * JbaPS 5 2 * invOfUnit (JbaPS 5 1) 1) -
      X * PowerSeries.expand 5 (NeZero.ne 5) (JbPS 5) -
      X ^ 2 * PowerSeries.expand 5 (NeZero.ne 5)
        (JbPS 5 * JbaPS 5 1 * invOfUnit (JbaPS 5 2) 1) := by
  have hc1 : constantCoeff (JbaPS 5 1) = 1 := constantCoeff_JbaPS (by decide) (by decide)
  have hc2 : constantCoeff (JbaPS 5 2) = 1 := constantCoeff_JbaPS (by decide) (by decide)
  rw [eq_5diss2]
  simp only [map_mul, expand_JbPS (NeZero.ne 5) (NeZero.ne 5),
    expand_JbaPS (NeZero.ne 5) (NeZero.ne 5),
    PowerSeries.expand_invOfUnit (NeZero.ne 5) hc1,
    PowerSeries.expand_invOfUnit (NeZero.ne 5) hc2]
  ring

private lemma theta4PS_five_expand :
    theta4PS =
      PowerSeries.expand 5 (NeZero.ne 5) (JbaPS 10 5) -
      C 2 * X * PowerSeries.expand 5 (NeZero.ne 5) (JbaPS 10 3) +
      C 2 * X ^ 4 * PowerSeries.expand 5 (NeZero.ne 5) (JbaPS 10 1) := by
  rw [eq_5diss3]
  simp only [expand_JbaPS (NeZero.ne 5) (NeZero.ne 10)]

/-- First Atkin $U_{5,r}$ sifting identity: $U_{5,2}((X; X)_\infty^2) = -J_5^2$. -/
theorem eq_sift1 : PowerSeries.dissect 5 2 (JbPS 1 ^ 2) = -(JbPS 5 ^ 2) := by
  set A := JbPS 5 * JbaPS 5 2 * invOfUnit (JbaPS 5 1) 1
  set B := JbPS 5
  set C0 := JbPS 5 * JbaPS 5 1 * invOfUnit (JbaPS 5 2) 1
  have h5 : (5 : ℕ) ≠ 0 := NeZero.ne 5
  have hsq : JbPS 1 ^ 2 =
      PowerSeries.expand 5 h5 (A ^ 2) -
      C 2 * (X * PowerSeries.expand 5 h5 (A * B)) +
      X ^ 2 * PowerSeries.expand 5 h5 (B ^ 2 - C 2 * A * C0) +
      C 2 * (X ^ 3 * PowerSeries.expand 5 h5 (B * C0)) +
      X ^ 4 * PowerSeries.expand 5 h5 (C0 ^ 2) := by
    rw [JbPS_one_five_expand]
    dsimp only [A, B, C0]
    simp only [map_pow, map_sub, map_mul, show (C (2 : ℂ) : ℂ⟦X⟧) = 2 by rw [map_ofNat],
      map_ofNat]
    ring
  rw [hsq, dissect_add, dissect_add, dissect_add, dissect_sub, dissect_C_mul, dissect_C_mul,
    dissect_expand_of_pos_of_lt h5 (by decide) (by decide),
    show X * PowerSeries.expand 5 h5 (A * B) = X ^ 1 * PowerSeries.expand 5 h5 (A * B) by ring,
    dissect_X_pow_mul_expand h5 (by decide) (by decide),
    dissect_X_pow_mul_expand h5 (by decide) (by decide),
    dissect_X_pow_mul_expand h5 (by decide) (by decide),
    dissect_X_pow_mul_expand h5 (by decide) (by decide)]
  simp only [OfNat.ofNat_ne_one, ↓reduceIte, mul_zero, sub_zero, zero_add, add_zero,
    show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide]
  have hAC : A * C0 = JbPS 5 ^ 2 := by
    have h1 : JbaPS 5 1 * invOfUnit (JbaPS 5 1) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (constantCoeff_JbaPS (by decide) (by decide))
    have h2 : JbaPS 5 2 * invOfUnit (JbaPS 5 2) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (constantCoeff_JbaPS (by decide) (by decide))
    simp only [A, C0]
    linear_combination (JbPS 5 ^ 2 * JbaPS 5 2 * invOfUnit (JbaPS 5 2) 1) * h1 +
      JbPS 5 ^ 2 * h2
  rw [show B ^ 2 - C 2 * A * C0 = JbPS 5 ^ 2 - 2 * (A * C0) by
    rw [show (C (2 : ℂ) : ℂ⟦X⟧) = 2 by rw [map_ofNat]]; ring, hAC]
  ring

private lemma theta4PS_mul_JbPS_one_five_expand :
    let A := JbPS 5 * JbaPS 5 2 * invOfUnit (JbaPS 5 1) 1
    let B := JbPS 5
    let C0 := JbPS 5 * JbaPS 5 1 * invOfUnit (JbaPS 5 2) 1
    let D := JbaPS 10 5
    let E := JbaPS 10 3
    let F := JbaPS 10 1
    theta4PS * JbPS 1 =
      PowerSeries.expand 5 (NeZero.ne 5) (D * A - C 2 * X * F * B) +
      X ^ 1 * PowerSeries.expand 5 (NeZero.ne 5) (-D * B - C 2 * E * A - C 2 * X * F * C0) +
      X ^ 2 * PowerSeries.expand 5 (NeZero.ne 5) (-D * C0 + C 2 * E * B) +
      X ^ 3 * PowerSeries.expand 5 (NeZero.ne 5) (C 2 * E * C0) +
      X ^ 4 * PowerSeries.expand 5 (NeZero.ne 5) (C 2 * F * A) := by
  intro A B C0 D E F
  rw [theta4PS_five_expand, JbPS_one_five_expand]
  dsimp only [A, B, C0, D, E, F]
  simp only [map_add, map_sub, map_neg, map_mul, PowerSeries.expand_X,
    show (C (2 : ℂ) : ℂ⟦X⟧) = 2 by rw [map_ofNat], map_ofNat]
  ring

/-- Second Atkin $U_{5,r}$ sifting identity:
$U_{5,3}(\theta_4(X) E(X)) = 2 J_5 J_{5,1} J_{10,3} / J_{5,2}$. -/
theorem eq_sift2 :
    PowerSeries.dissect 5 3 (theta4PS * JbPS 1) =
      C 2 * JbPS 5 * JbaPS 5 1 * JbaPS 10 3 * invOfUnit (JbaPS 5 2) 1 := by
  have h5 : (5 : ℕ) ≠ 0 := NeZero.ne 5
  rw [theta4PS_mul_JbPS_one_five_expand, dissect_add, dissect_add, dissect_add, dissect_add,
    dissect_expand_of_pos_of_lt h5 (by decide) (by decide),
    dissect_X_pow_mul_expand h5 (by decide) (by decide),
    dissect_X_pow_mul_expand h5 (by decide) (by decide),
    dissect_X_pow_mul_expand h5 (by decide) (by decide),
    dissect_X_pow_mul_expand h5 (by decide) (by decide)]
  simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
    show (3 : ℕ) ≠ 4 by decide, ↓reduceIte, zero_add, add_zero]
  ring

/-- Third Atkin $U_{5,r}$ sifting identity:
$U_{5,4}(\theta_4(X) E(X)) = 2 J_5 J_{5,2} J_{10,1} / J_{5,1}$. -/
theorem eq_sift3 :
    PowerSeries.dissect 5 4 (theta4PS * JbPS 1) =
      C 2 * JbPS 5 * JbaPS 5 2 * JbaPS 10 1 * invOfUnit (JbaPS 5 1) 1 := by
  have h5 : (5 : ℕ) ≠ 0 := NeZero.ne 5
  rw [theta4PS_mul_JbPS_one_five_expand, dissect_add, dissect_add, dissect_add, dissect_add,
    dissect_expand_of_pos_of_lt h5 (by decide) (by decide),
    dissect_X_pow_mul_expand h5 (by decide) (by decide),
    dissect_X_pow_mul_expand h5 (by decide) (by decide),
    dissect_X_pow_mul_expand h5 (by decide) (by decide),
    dissect_X_pow_mul_expand h5 (by decide) (by decide)]
  simp only [show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
    show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, zero_add, add_zero]
  ring

end

end Papers.arxiv_2012_06676
