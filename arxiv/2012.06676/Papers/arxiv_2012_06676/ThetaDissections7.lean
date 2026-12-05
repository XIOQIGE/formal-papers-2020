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
import Papers.arxiv_2012_06676.AppellLerchBasic
import PaperLib.Analysis.QCalculus.QuintupleProduct
import Mathlib.Data.ZMod.Basic

/-!
# Mod-7 Theta Dissections, Sifting, and Weierstrass Identities

This module establishes the mod-$7$ theta dissection of
$(\omega q)_\infty (\omega^{-1} q)_\infty (q)_\infty$ for primitive $7$-th roots of unity $\omega$,
the Atkin sifting identity $U_{7,4}((q; q)_\infty^2) = J_7^2$, and the mod-$7$ Jacobi theta
identity validating the linear system for Dyson's mod-$7$ rank generating functions in Section 5
of Frank Garvan's paper *"A new approach to the Dyson rank conjectures"* (`arXiv:2012.06676`).
All proofs use only standard Lean axioms.

## Main results

* `eq_zth7dis_prim`, `eq_zth7dis`, `eq_zth7dis_sq`: $7$-dissection of
  $(\omega X; X)_\infty (\omega^{-1} X; X)_\infty J_1$ for primitive $7$-th roots of unity
  $\omega$, specialized to $\zeta_7$ and $\zeta_7^2$.
* `dissect_seven_four_JbPS_sq`: Atkin sifting identity
  $U_{7,4}((X; X)_\infty^2) = J_7^2$ in $\mathbb{C}\llbracket X \rrbracket$.
* `mod7_theta_eq73_identity`: denominator-free mod-$7$ theta identity
  $(J_{14,4} J_{7,2} J_{7,3} - J_{14,6} J_{7,1} J_{7,3} + X J_{14,2} J_{7,1} J_{7,2}) J_7^3
  = 2 X J_{14}^3 J_{7,1} J_{7,2} J_{7,3}$.
-/

namespace Papers.arxiv_2012_06676

open scoped BigOperators PowerSeries.WithPiTopology
open PowerSeries

public section

/-! ### Private Helpers for Analytic-to-Formal Transfer -/

private lemma summable_norm_coeff_add {F G : ℂ⟦X⟧} {q : ℂ}
    (hF : Summable fun n : ℕ => ‖coeff n F * q ^ n‖)
    (hG : Summable fun n : ℕ => ‖coeff n G * q ^ n‖) :
    Summable fun n : ℕ => ‖coeff n (F + G) * q ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hF.add hG)
  rw [map_add, add_mul]
  exact norm_add_le _ _

private lemma summable_norm_coeff_sub {F G : ℂ⟦X⟧} {q : ℂ}
    (hF : Summable fun n : ℕ => ‖coeff n F * q ^ n‖)
    (hG : Summable fun n : ℕ => ‖coeff n G * q ^ n‖) :
    Summable fun n : ℕ => ‖coeff n (F - G) * q ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hF.add hG)
  rw [map_sub, sub_mul]
  exact norm_sub_le _ _

private lemma tsum_coeff_add {F G : ℂ⟦X⟧} {q : ℂ}
    (hF : Summable fun n : ℕ => ‖coeff n F * q ^ n‖)
    (hG : Summable fun n : ℕ => ‖coeff n G * q ^ n‖) :
    (∑' n : ℕ, coeff n (F + G) * q ^ n) =
      (∑' n : ℕ, coeff n F * q ^ n) + ∑' n : ℕ, coeff n G * q ^ n := by
  simpa [map_add, add_mul] using hF.of_norm.tsum_add hG.of_norm

private lemma tsum_coeff_sub {F G : ℂ⟦X⟧} {q : ℂ}
    (hF : Summable fun n : ℕ => ‖coeff n F * q ^ n‖)
    (hG : Summable fun n : ℕ => ‖coeff n G * q ^ n‖) :
    (∑' n : ℕ, coeff n (F - G) * q ^ n) =
      (∑' n : ℕ, coeff n F * q ^ n) - ∑' n : ℕ, coeff n G * q ^ n := by
  simpa [map_sub, sub_mul] using hF.of_norm.tsum_sub hG.of_norm

private lemma summable_norm_coeff_C_mul_X_pow (c : ℂ) (k : ℕ) (q : ℂ) :
    Summable fun n : ℕ => ‖coeff n (C c * (X : ℂ⟦X⟧) ^ k) * q ^ n‖ := by
  apply summable_of_ne_finset_zero (s := {k})
  intro n hn
  simp only [Finset.mem_singleton] at hn
  simp only [coeff_C_mul, coeff_X_pow, hn, ↓reduceIte, mul_zero, zero_mul, norm_zero]

private lemma tsum_coeff_C_mul_X_pow (c : ℂ) (k : ℕ) (q : ℂ) :
    (∑' n : ℕ, coeff n (C c * (X : ℂ⟦X⟧) ^ k) * q ^ n) = c * q ^ k := by
  rw [tsum_eq_single k]
  · simp
  · intro n hn
    simp only [coeff_C_mul, coeff_X_pow, hn, ↓reduceIte, mul_zero, zero_mul]

private lemma summable_norm_coeff_X (q : ℂ) :
    Summable fun n : ℕ => ‖coeff n (X : ℂ⟦X⟧) * q ^ n‖ := by
  simpa using summable_norm_coeff_C_mul_X_pow 1 1 q

private lemma tsum_coeff_X (q : ℂ) :
    (∑' n : ℕ, coeff n (X : ℂ⟦X⟧) * q ^ n) = q := by
  simpa using tsum_coeff_C_mul_X_pow 1 1 q

private lemma summable_norm_coeff_pow {F : ℂ⟦X⟧} {q : ℂ}
    (hF : Summable fun n : ℕ => ‖coeff n F * q ^ n‖) :
    ∀ k : ℕ, Summable fun n : ℕ => ‖coeff n (F ^ k) * q ^ n‖
  | 0 => by simpa using summable_norm_coeff_C_mul_X_pow 1 0 q
  | k + 1 => by
      rw [pow_succ]
      exact summable_norm_coeff_mul (summable_norm_coeff_pow hF k) hF

private lemma tsum_coeff_pow {F : ℂ⟦X⟧} {q : ℂ}
    (hF : Summable fun n : ℕ => ‖coeff n F * q ^ n‖) :
    ∀ k : ℕ, (∑' n : ℕ, coeff n (F ^ k) * q ^ n) = (∑' n : ℕ, coeff n F * q ^ n) ^ k
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, pow_succ, tsum_coeff_mul (summable_norm_coeff_pow hF k) hF,
        tsum_coeff_pow hF k]

/-! ### Section 1: Mod-7 Theta Dissection (`eq:zth7dis`) -/

private def intModSevenEquiv : Fin 7 × ℤ ≃ ℤ where
  toFun p := 7 * p.2 + (p.1.val : ℤ)
  invFun n := (⟨(n % 7).toNat, by omega⟩, n / 7)
  left_inv p := by
    rcases p with ⟨⟨r, hr⟩, k⟩
    ext <;> dsimp <;> omega
  right_inv n := by
    dsimp
    have h1 : 0 ≤ n % 7 := Int.emod_nonneg n (by decide)
    rw [Int.toNat_of_nonneg h1]
    omega

private lemma tsum_int_split_seven {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T2Space E] {f : ℤ → E} (hf : Summable f) :
    (∑' n : ℤ, f n) =
      (∑' k : ℤ, f (7 * k)) + (∑' k : ℤ, f (7 * k + 1)) + (∑' k : ℤ, f (7 * k + 2)) +
        (∑' k : ℤ, f (7 * k + 3)) + (∑' k : ℤ, f (7 * k + 4)) + (∑' k : ℤ, f (7 * k + 5)) +
        (∑' k : ℤ, f (7 * k + 6)) := by
  have hcomp : Summable fun p : Fin 7 × ℤ => f (intModSevenEquiv p) :=
    intModSevenEquiv.summable_iff.mpr hf
  have hslice : ∀ r : Fin 7, Summable fun k : ℤ => f (intModSevenEquiv (r, k)) := fun r =>
    hcomp.comp_injective (i := fun k : ℤ => (r, k)) fun _ _ h => (Prod.mk.inj h).2
  rw [← intModSevenEquiv.tsum_eq f, hcomp.tsum_prod' hslice, tsum_fintype, Fin.sum_univ_seven]
  simp [intModSevenEquiv, add_assoc]

private lemma tsum_negOnePow_zpow_add_cancel {q : ℂ} :
    (∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (k * (k + 1) / 2)) = 0 := by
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

private lemma tsum_jTheta_7dis {ω q : ℂ} (hω : IsPrimitiveRoot ω 7) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    TauCeti.qPochhammerInf (ω * q) q * TauCeti.qPochhammerInf (ω⁻¹ * q) q * Jb 1 q =
      Jba 49 21 q + (ω ^ 2 + ω ^ 3 + ω ^ 4 + ω ^ 5) * q * Jba 49 14 q -
        (ω ^ 3 + ω ^ 4) * q ^ 3 * Jba 49 7 q := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by decide)
  have hω1 : ω ≠ 1 := hω.ne_one (by decide)
  have hω7 : ω ^ 7 = 1 := hω.pow_eq_one
  have h1ω : 1 - ω ≠ 0 := sub_ne_zero.mpr hω1.symm
  have hωz7 : ∀ k : ℤ, ω ^ (7 * k) = 1 := fun k => by rw [zpow_mul, zpow_ofNat, hω7, one_zpow]
  have hq49 : ‖q ^ 49‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hq49_0 : q ^ 49 ≠ 0 := pow_ne_zero 49 hq0
  have hneg1 : ∀ k : ℤ, (-1 : ℂ) ^ (7 * k) = (-1 : ℂ) ^ k := fun k => by
    rw [zpow_mul, zpow_ofNat]; norm_num
  have h2k : ∀ k : ℤ, 2 ∣ k * (k - 1) := by
    intro k
    rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (2 * t - 1), by subst ht; ring⟩
    · exact ⟨(2 * t + 1) * t, by subst ht; ring⟩
  have hlhs : (1 - ω) * (TauCeti.qPochhammerInf (ω * q) q * TauCeti.qPochhammerInf (ω⁻¹ * q) q *
      Jb 1 q) = jTheta ω q := by
    rw [jTheta_eq_prod hq, Jb_def, pow_one, TauCeti.qPochhammerInf_eq_mul_shift hq ω]
    have : q * ω⁻¹ = ω⁻¹ * q := mul_comm q ω⁻¹
    rw [this]; ring
  have hsum_j : Summable fun n : ℤ => (-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) * ω ^ n :=
    (QCalculus.summable_norm_jacobi_triple_product hq hω0).of_norm
  have hj := jTheta_eq_tsum hq hω0
  rw [tsum_int_split_seven hsum_j] at hj
  have hJba_tsum : ∀ a : ℤ, Jba 49 a q =
      ∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (49 * (k * (k - 1) / 2) + a * k) := by
    intro a
    rw [Jba_def, jTheta_eq_tsum hq49 (zpow_ne_zero _ hq0)]
    congr 1; ext k
    rw [mul_assoc, ← zpow_natCast q 49, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hq0]
    norm_cast
  have hdiv7 : ∀ (k r : ℤ), (7 * k + r) * (7 * k + r - 1) / 2 =
      49 * (k * (k - 1) / 2) + (7 * r + 21) * k + r * (r - 1) / 2 := by
    intro k r
    obtain ⟨m, hm⟩ := h2k k
    obtain ⟨s, hs⟩ := h2k r
    have hid : (7 * k + r) * (7 * k + r - 1) =
        2 * (49 * m + (7 * r + 21) * k + s) := by nlinarith
    rw [hm, hs, hid, Int.mul_ediv_cancel_left _ (by decide),
      Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
  have hsym : ∀ a : ℤ, Jba 49 (49 - a) q = Jba 49 a q := by
    intro a
    rw [Jba_def, Jba_def, ← jTheta_mul_inv hq49 hq49_0 (zpow_ne_zero _ hq0)]
    congr 1; rw [← zpow_natCast q 49, ← div_eq_mul_inv, ← zpow_sub₀ hq0]
    congr 1; ring
  have hr0 : (∑' k : ℤ, (-1 : ℂ) ^ (7 * k) * q ^ ((7 * k) * (7 * k - 1) / 2) * ω ^ (7 * k)) =
      Jba 49 21 q := by
    rw [hJba_tsum 21]
    congr 1; ext k
    have hd := hdiv7 k 0
    norm_num at hd
    rw [hd, hneg1, hωz7, mul_one]
  have hr1 : (∑' k : ℤ, (-1 : ℂ) ^ (7 * k + 1) * q ^ ((7 * k + 1) * (7 * k + 1 - 1) / 2) *
      ω ^ (7 * k + 1)) = -ω * Jba 49 28 q := by
    rw [hJba_tsum 28, ← tsum_mul_left]
    congr 1; ext k
    have hd := hdiv7 k 1
    norm_num at hd
    rw [add_sub_cancel_right, hd, zpow_add₀ (by norm_num), zpow_add₀ hω0, hneg1, hωz7, zpow_one,
      zpow_one]
    ring
  have hr2 : (∑' k : ℤ, (-1 : ℂ) ^ (7 * k + 2) * q ^ ((7 * k + 2) * (7 * k + 2 - 1) / 2) *
      ω ^ (7 * k + 2)) = ω ^ 2 * q * Jba 49 35 q := by
    rw [hJba_tsum 35, ← tsum_mul_left]
    congr 1; ext k
    have hd := hdiv7 k 2
    norm_num at hd
    rw [hd, zpow_add₀ (by norm_num), zpow_add₀ hω0, hneg1, hωz7, zpow_add₀ hq0, zpow_one]
    norm_num; ring
  have hr3 : (∑' k : ℤ, (-1 : ℂ) ^ (7 * k + 3) * q ^ ((7 * k + 3) * (7 * k + 3 - 1) / 2) *
      ω ^ (7 * k + 3)) = -(ω ^ 3 * q ^ 3) * Jba 49 42 q := by
    rw [hJba_tsum 42, ← tsum_mul_left]
    congr 1; ext k
    have hd := hdiv7 k 3
    norm_num at hd
    rw [hd, zpow_add₀ (by norm_num), zpow_add₀ hω0, hneg1, hωz7, zpow_add₀ hq0]
    norm_num; ring
  have hr4 : (∑' k : ℤ, (-1 : ℂ) ^ (7 * k + 4) * q ^ ((7 * k + 4) * (7 * k + 4 - 1) / 2) *
      ω ^ (7 * k + 4)) = 0 := by
    have hrew : (fun k : ℤ => (-1 : ℂ) ^ (7 * k + 4) *
        q ^ ((7 * k + 4) * (7 * k + 4 - 1) / 2) * ω ^ (7 * k + 4)) =
        fun k : ℤ => (ω ^ 4 * q ^ 6) * ((-1 : ℂ) ^ k * (q ^ 49) ^ (k * (k + 1) / 2)) := by
      ext k
      have h2kp : 2 ∣ k * (k + 1) := by
        rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (2 * t + 1), by subst ht; ring⟩
        · exact ⟨(2 * t + 1) * (t + 1), by subst ht; ring⟩
      obtain ⟨m, hm⟩ := h2kp
      have h4 : (7 * k + 4) * (7 * k + 4 - 1) = 2 * (49 * m + 6) := by linarith
      rw [hm, h4, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide),
        zpow_add₀ (by norm_num), zpow_add₀ hω0, hneg1, hωz7, zpow_add₀ hq0,
        ← zpow_natCast q 49, ← zpow_mul]
      norm_num; ring
    rw [hrew, tsum_mul_left, tsum_negOnePow_zpow_add_cancel, mul_zero]
  have hr5 : (∑' k : ℤ, (-1 : ℂ) ^ (7 * k + 5) * q ^ ((7 * k + 5) * (7 * k + 5 - 1) / 2) *
      ω ^ (7 * k + 5)) = ω ^ 5 * q ^ 3 * Jba 49 7 q := by
    rw [hJba_tsum 7, ← tsum_mul_left]
    let e : ℤ ≃ ℤ := Equiv.subRight (1 : ℤ)
    rw [← e.tsum_eq]
    congr 1; ext k
    obtain ⟨m, hm⟩ := h2k k
    have h5 : (7 * (k - 1) + 5) * (7 * (k - 1) + 5 - 1) = 2 * (49 * m + 7 * k + 3) := by linarith
    simp only [e, Equiv.subRight_apply]
    rw [hm, h5, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    have hexp : 7 * (k - 1) + 5 = 7 * k + (-2) := by ring
    have hinv2 : ω ^ (-2 : ℤ) = ω ^ 5 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hω0)
      rw [← zpow_natCast ω 2, ← zpow_add₀ hω0]
      norm_num
      rw [show ω ^ 2 * ω ^ 5 = ω ^ 7 by ring, hω7]
    rw [hexp, zpow_add₀ (by norm_num), zpow_add₀ hω0, hneg1, hωz7, hinv2, zpow_add₀ hq0]
    norm_num; ring
  have hr6 : (∑' k : ℤ, (-1 : ℂ) ^ (7 * k + 6) * q ^ ((7 * k + 6) * (7 * k + 6 - 1) / 2) *
      ω ^ (7 * k + 6)) = -(ω ^ 6 * q) * Jba 49 14 q := by
    rw [hJba_tsum 14, ← tsum_mul_left]
    let e : ℤ ≃ ℤ := Equiv.subRight (1 : ℤ)
    rw [← e.tsum_eq]
    congr 1; ext k
    obtain ⟨m, hm⟩ := h2k k
    have h6 : (7 * (k - 1) + 6) * (7 * (k - 1) + 6 - 1) = 2 * (49 * m + 14 * k + 1) := by linarith
    simp only [e, Equiv.subRight_apply]
    rw [hm, h6, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    have hexp : 7 * (k - 1) + 6 = 7 * k + (-1) := by ring
    have hinv1 : ω ^ (-1 : ℤ) = ω ^ 6 := by
      apply mul_left_cancel₀ hω0
      rw [zpow_neg_one, mul_inv_cancel₀ hω0, show ω * ω ^ 6 = ω ^ 7 by ring, hω7]
    rw [hexp, zpow_add₀ (by norm_num), zpow_add₀ hω0, hneg1, hωz7, hinv1, zpow_add₀ hq0, zpow_one]
    norm_num; ring
  rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6] at hj
  have h28 : Jba 49 28 q = Jba 49 21 q := by simpa using hsym 21
  have h35 : Jba 49 35 q = Jba 49 14 q := by simpa using hsym 14
  have h42 : Jba 49 42 q = Jba 49 7 q := by simpa using hsym 7
  rw [h28, h35, h42] at hj
  apply mul_left_cancel₀ h1ω
  rw [hlhs, hj]
  ring

/-- Mod-7 theta dissection `(eq:zth7dis)` for any primitive 7th root of unity `ω` in `ℂ⟦X⟧`:
$$(\omega X; X)_\infty (\omega^{-1} X; X)_\infty (X; X)_\infty
  = J_{49, 21} + (\omega^2 + \omega^3 + \omega^4 + \omega^5) X J_{49, 14}
    - (\omega^3 + \omega^4) X^3 J_{49, 7}.$$ -/
theorem eq_zth7dis_prim {ω : ℂ} (hω : IsPrimitiveRoot ω 7) :
    qPochInfPS (C ω * X) X * qPochInfPS (C ω⁻¹ * X) X * JbPS 1 =
      JbaPS 49 21 + C (ω ^ 2 + ω ^ 3 + ω ^ 4 + ω ^ 5) * X * JbaPS 49 14 -
        C (ω ^ 3 + ω ^ 4) * X ^ 3 * JbaPS 49 7 := by
  set c₁ : ℂ := ω ^ 2 + ω ^ 3 + ω ^ 4 + ω ^ 5
  set c₃ : ℂ := ω ^ 3 + ω ^ 4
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
        ‖coeff n (JbaPS 49 21 + C c₁ * X * JbaPS 49 14 - C c₃ * X ^ 3 * JbaPS 49 7) * q ^ n‖ := by
    intro q hq
    have h21 := summable_norm_coeff_JbaPS (b := 49) (a := 21) (by decide) (by decide) hq
    have h14 := summable_norm_coeff_JbaPS (b := 49) (a := 14) (by decide) (by decide) hq
    have h7 := summable_norm_coeff_JbaPS (b := 49) (a := 7) (by decide) (by decide) hq
    have hc1 : Summable fun n : ℕ => ‖coeff n (C c₁ * (X : ℂ⟦X⟧)) * q ^ n‖ := by
      simpa using summable_norm_coeff_C_mul_X_pow c₁ 1 q
    have hc3 := summable_norm_coeff_C_mul_X_pow c₃ 3 q
    exact summable_norm_coeff_sub (summable_norm_coeff_add h21 (summable_norm_coeff_mul hc1 h14))
      (summable_norm_coeff_mul hc3 h7)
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
  have h21 := summable_norm_coeff_JbaPS (b := 49) (a := 21) (by decide) (by decide) hq
  have h14 := summable_norm_coeff_JbaPS (b := 49) (a := 14) (by decide) (by decide) hq
  have h7 := summable_norm_coeff_JbaPS (b := 49) (a := 7) (by decide) (by decide) hq
  have hc1 : Summable fun n : ℕ => ‖coeff n (C c₁ * (X : ℂ⟦X⟧)) * q ^ n‖ := by
    simpa using summable_norm_coeff_C_mul_X_pow c₁ 1 q
  have hc3 := summable_norm_coeff_C_mul_X_pow c₃ 3 q
  rw [tsum_coeff_sub (summable_norm_coeff_add h21 (summable_norm_coeff_mul hc1 h14))
      (summable_norm_coeff_mul hc3 h7),
    tsum_coeff_add h21 (summable_norm_coeff_mul hc1 h14),
    tsum_coeff_mul hc1 h14, tsum_coeff_mul hc3 h7,
    tsum_coeff_JbaPS_eq_Jba (b := 49) (a := 21) (by decide) (by decide) hq,
    tsum_coeff_JbaPS_eq_Jba (b := 49) (a := 14) (by decide) (by decide) hq,
    tsum_coeff_JbaPS_eq_Jba (b := 49) (a := 7) (by decide) (by decide) hq]
  have hval1 : (∑' n : ℕ, coeff n (C c₁ * (X : ℂ⟦X⟧)) * q ^ n) = c₁ * q := by
    simpa using tsum_coeff_C_mul_X_pow c₁ 1 q
  rw [hval1, tsum_coeff_C_mul_X_pow c₃ 3 q]
  by_cases hq0 : q = 0
  · subst hq0
    simp [Jb_def, Jba_def, jTheta_def, TauCeti.qTheta_zero_left]
  · exact tsum_jTheta_7dis hω hq hq0

/-- Mod-7 theta dissection `(eq:zth7dis)` specialized to $\zeta_7 = \exp(2\pi i / 7)$. -/
theorem eq_zth7dis :
    qPochInfPS (C zeta7 * X) X * qPochInfPS (C zeta7⁻¹ * X) X * JbPS 1 =
      JbaPS 49 21 + C (zeta7 ^ 2 + zeta7 ^ 3 + zeta7 ^ 4 + zeta7 ^ 5) * X * JbaPS 49 14 -
        C (zeta7 ^ 3 + zeta7 ^ 4) * X ^ 3 * JbaPS 49 7 :=
  eq_zth7dis_prim isPrimitiveRoot_zeta7

/-- Mod-7 theta dissection `(eq:zth7dis)` specialized to $\zeta_7^2 = \exp(4\pi i / 7)$. -/
theorem eq_zth7dis_sq :
    qPochInfPS (C (zeta7 ^ 2) * X) X * qPochInfPS (C (zeta7 ^ 2)⁻¹ * X) X * JbPS 1 =
      JbaPS 49 21 + C (zeta7 + zeta7 ^ 3 + zeta7 ^ 4 + zeta7 ^ 6) * X * JbaPS 49 14 -
        C (zeta7 + zeta7 ^ 6) * X ^ 3 * JbaPS 49 7 := by
  have h := eq_zth7dis_prim (isPrimitiveRoot_zeta7.pow_of_coprime 2 (by decide))
  have h7 : zeta7 ^ 7 = 1 := zeta7_pow_seven
  have hc1 : (zeta7 ^ 2) ^ 2 + (zeta7 ^ 2) ^ 3 + (zeta7 ^ 2) ^ 4 + (zeta7 ^ 2) ^ 5 =
      zeta7 + zeta7 ^ 3 + zeta7 ^ 4 + zeta7 ^ 6 := by
    calc (zeta7 ^ 2) ^ 2 + (zeta7 ^ 2) ^ 3 + (zeta7 ^ 2) ^ 4 + (zeta7 ^ 2) ^ 5
        = zeta7 ^ 4 + zeta7 ^ 6 + zeta7 ^ 7 * zeta7 + zeta7 ^ 7 * zeta7 ^ 3 := by ring
      _ = zeta7 + zeta7 ^ 3 + zeta7 ^ 4 + zeta7 ^ 6 := by rw [h7]; ring
  have hc3 : (zeta7 ^ 2) ^ 3 + (zeta7 ^ 2) ^ 4 = zeta7 + zeta7 ^ 6 := by
    calc (zeta7 ^ 2) ^ 3 + (zeta7 ^ 2) ^ 4
        = zeta7 ^ 6 + zeta7 ^ 7 * zeta7 := by ring
      _ = zeta7 + zeta7 ^ 6 := by rw [h7]; ring
  rw [hc1, hc3] at h
  exact h

/-! ### Section 2: Atkin Sifting Identity `U_{7,4}(J_1^2) = J_7^2` -/

private lemma int_pentagonal_eq (k : ℤ) : ((pentagonal k : ℕ) : ℤ) = k * (3 * k - 1) / 2 := by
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

private lemma pentagonal_mul_24 (k : ℤ) :
    24 * ((pentagonal k : ℕ) : ℤ) + 1 = (6 * k - 1) ^ 2 := by
  rw [int_pentagonal_eq]
  have h2 : 2 ∣ k * (3 * k - 1) := by
    rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (6 * t - 1), by subst ht; ring⟩
    · exact ⟨(2 * t + 1) * (3 * t + 1), by subst ht; ring⟩
  obtain ⟨m, hm⟩ := h2
  rw [hm, Int.mul_ediv_cancel_left _ (by decide)]
  linarith

private lemma pentagonal_seven_mul_sub_one (a : ℤ) :
    pentagonal (7 * a - 1) = 49 * pentagonal a + 2 := by
  have h1 := pentagonal_mul_24 (7 * a - 1)
  have h2 := pentagonal_mul_24 a
  have h3 : (6 * (7 * a - 1) - 1) ^ 2 = 49 * (6 * a - 1) ^ 2 := by ring
  omega

private lemma dvd_seven_of_sq_add_sq {x y : ℤ} (h : (7 : ℤ) ∣ x ^ 2 + y ^ 2) :
    (7 : ℤ) ∣ x ∧ (7 : ℤ) ∣ y := by
  have hz : ((x : ZMod 7) ^ 2 + (y : ZMod 7) ^ 2) = 0 := by
    have hcast : ((x ^ 2 + y ^ 2 : ℤ) : ZMod 7) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr h
    simpa using hcast
  have hdec : ∀ a b : ZMod 7, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  obtain ⟨hx, hy⟩ := hdec (x : ZMod 7) (y : ZMod 7) hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 7).mp hx,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y 7).mp hy⟩

private lemma coeff_pentagonalSeries_49_mul_add_two (u : ℕ) :
    coeff (49 * u + 2) (pentagonalSeries ℂ) = -coeff u (pentagonalSeries ℂ) := by
  by_cases hu : u ∈ Set.range pentagonal
  · obtain ⟨a, rfl⟩ := hu
    rw [← pentagonal_seven_mul_sub_one a, coeff_pentagonalSeries_pentagonal,
      coeff_pentagonalSeries_pentagonal]
    have hpar : (7 * a - 1).negOnePow = -(a.negOnePow) := by
      have h1 : 7 * a - 1 = a + (6 * a - 1) := by ring
      rw [h1, Int.negOnePow_add]
      have hodd : (6 * a - 1).negOnePow = -1 := by
        rw [show 6 * a - 1 = 2 * (3 * a - 1) + 1 by ring, Int.negOnePow_add,
          Int.negOnePow_two_mul, one_mul, Int.negOnePow_one]
      rw [hodd, mul_neg_one]
    rw [hpar]
    simp
  · rw [coeff_pentagonalSeries_eq_zero ℂ hu, neg_zero]
    apply coeff_pentagonalSeries_eq_zero ℂ
    rintro ⟨m, hm⟩
    have hsq : (7 : ℤ) ∣ (6 * m - 1) ^ 2 + 0 ^ 2 := by
      have h24 := pentagonal_mul_24 m
      rw [hm] at h24
      refine ⟨7 * (24 * (u : ℤ) + 1), ?_⟩
      push_cast at h24
      linarith
    have hdvd : (7 : ℤ) ∣ 6 * m - 1 := (dvd_seven_of_sq_add_sq hsq).1
    have hm1 : (7 : ℤ) ∣ m + 1 := by
      obtain ⟨c, hc⟩ := hdvd
      exact ⟨m - c, by linarith⟩
    obtain ⟨a, ha⟩ := hm1
    have hmeq : m = 7 * a - 1 := by linarith
    rw [hmeq, pentagonal_seven_mul_sub_one] at hm
    exact hu ⟨a, by omega⟩

/-- Atkin sifting identity `U_{7, 4}((X; X)_\infty^2) = J_7^2` in `ℂ⟦X⟧`. -/
theorem dissect_seven_four_JbPS_sq :
    PowerSeries.dissect 7 4 (JbPS 1 ^ 2) = JbPS 7 ^ 2 := by
  have h1 : JbPS 1 = pentagonalSeries ℂ := by
    rw [JbPS_eq_expand one_ne_zero, PowerSeries.expand_one, AlgHom.id_apply]
  have h7 : JbPS 7 ^ 2 = PowerSeries.expand 7 (NeZero.ne 7) (pentagonalSeries ℂ ^ 2) := by
    rw [JbPS_eq_expand (NeZero.ne 7), map_pow]
  rw [h1, h7]
  ext n
  rw [coeff_dissect, sq, coeff_expand, coeff_mul]
  by_cases hdiv : 7 ∣ n
  · simp only [hdiv, ↓reduceIte, coeff_mul]
    obtain ⟨d, rfl⟩ := hdiv
    have hndiv : 7 * d / 7 = d := Nat.mul_div_cancel_left d (by decide)
    rw [hndiv]
    have h7n : 7 * (7 * d) + 4 = 49 * d + 4 := by ring
    rw [h7n]
    let f : ℕ × ℕ → ℕ × ℕ := fun p => (49 * p.1 + 2, 49 * p.2 + 2)
    have hmem : ∀ p ∈ Finset.antidiagonal d, f p ∈ Finset.antidiagonal (49 * d + 4) := by
      intro p hp
      rw [Finset.mem_antidiagonal] at hp ⊢
      dsimp only [f]; omega
    have hinj : Set.InjOn f (Finset.antidiagonal d) := by
      intro p _ q _ hpq
      dsimp only [f] at hpq
      have hfst := (Prod.mk.inj hpq).1
      have hsnd := (Prod.mk.inj hpq).2
      ext <;> omega
    have hzero : ∀ q ∈ Finset.antidiagonal (49 * d + 4),
        q ∉ f '' (Finset.antidiagonal d : Set (ℕ × ℕ)) →
        coeff q.1 (pentagonalSeries ℂ) * coeff q.2 (pentagonalSeries ℂ) = 0 := by
      intro q hq hnot
      rw [Finset.mem_antidiagonal] at hq
      by_cases hq1 : q.1 ∈ Set.range pentagonal
      · by_cases hq2 : q.2 ∈ Set.range pentagonal
        · exfalso
          obtain ⟨m, hm⟩ := hq1
          obtain ⟨k, hk⟩ := hq2
          have hsq : (7 : ℤ) ∣ (6 * m - 1) ^ 2 + (6 * k - 1) ^ 2 := by
            have h24m := pentagonal_mul_24 m
            have h24k := pentagonal_mul_24 k
            rw [hm] at h24m
            rw [hk] at h24k
            refine ⟨7 * (24 * (d : ℤ) + 2), ?_⟩
            have hqZ : (q.1 : ℤ) + (q.2 : ℤ) = 49 * (d : ℤ) + 4 := by exact_mod_cast hq
            linarith
          obtain ⟨hdm, hdk⟩ := dvd_seven_of_sq_add_sq hsq
          obtain ⟨a, ha⟩ : (7 : ℤ) ∣ m + 1 := by
            obtain ⟨c, hc⟩ := hdm; exact ⟨m - c, by linarith⟩
          obtain ⟨b, hb⟩ : (7 : ℤ) ∣ k + 1 := by
            obtain ⟨c, hc⟩ := hdk; exact ⟨k - c, by linarith⟩
          have hmeq : m = 7 * a - 1 := by linarith
          have hkeq : k = 7 * b - 1 := by linarith
          rw [hmeq, pentagonal_seven_mul_sub_one] at hm
          rw [hkeq, pentagonal_seven_mul_sub_one] at hk
          refine hnot ⟨(pentagonal a, pentagonal b), ?_, ?_⟩
          · rw [Finset.mem_coe, Finset.mem_antidiagonal]; omega
          · ext <;> dsimp only [f] <;> omega
        · rw [coeff_pentagonalSeries_eq_zero ℂ hq2, mul_zero]
      · rw [coeff_pentagonalSeries_eq_zero ℂ hq1, zero_mul]
    have hsub : (Finset.antidiagonal d).image f ⊆ Finset.antidiagonal (49 * d + 4) :=
      Finset.image_subset_iff.mpr hmem
    calc ∑ x ∈ Finset.antidiagonal (49 * d + 4),
            coeff x.1 (pentagonalSeries ℂ) * coeff x.2 (pentagonalSeries ℂ)
        = ∑ x ∈ (Finset.antidiagonal d).image f,
            coeff x.1 (pentagonalSeries ℂ) * coeff x.2 (pentagonalSeries ℂ) := by
          symm
          refine Finset.sum_subset hsub fun q hq hnot => hzero q hq ?_
          rintro ⟨p, hp, rfl⟩
          exact hnot (Finset.mem_image_of_mem f hp)
      _ = ∑ p ∈ Finset.antidiagonal d,
            coeff (f p).1 (pentagonalSeries ℂ) * coeff (f p).2 (pentagonalSeries ℂ) :=
          Finset.sum_image hinj
      _ = ∑ p ∈ Finset.antidiagonal d,
            coeff p.1 (pentagonalSeries ℂ) * coeff p.2 (pentagonalSeries ℂ) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only [f]
          rw [coeff_pentagonalSeries_49_mul_add_two, coeff_pentagonalSeries_49_mul_add_two,
            neg_mul_neg]
  · simp only [hdiv, ↓reduceIte]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [Finset.mem_antidiagonal] at hq
    by_cases hq1 : q.1 ∈ Set.range pentagonal
    · by_cases hq2 : q.2 ∈ Set.range pentagonal
      · exfalso
        obtain ⟨m, hm⟩ := hq1
        obtain ⟨k, hk⟩ := hq2
        have hsq : (7 : ℤ) ∣ (6 * m - 1) ^ 2 + (6 * k - 1) ^ 2 := by
          have h24m := pentagonal_mul_24 m
          have h24k := pentagonal_mul_24 k
          rw [hm] at h24m
          rw [hk] at h24k
          refine ⟨24 * (n : ℤ) + 14, ?_⟩
          have hqZ : (q.1 : ℤ) + (q.2 : ℤ) = 7 * (n : ℤ) + 4 := by exact_mod_cast hq
          linarith
        obtain ⟨hdm, hdk⟩ := dvd_seven_of_sq_add_sq hsq
        obtain ⟨a, ha⟩ : (7 : ℤ) ∣ m + 1 := by
          obtain ⟨c, hc⟩ := hdm; exact ⟨m - c, by linarith⟩
        obtain ⟨b, hb⟩ : (7 : ℤ) ∣ k + 1 := by
          obtain ⟨c, hc⟩ := hdk; exact ⟨k - c, by linarith⟩
        have hmeq : m = 7 * a - 1 := by linarith
        have hkeq : k = 7 * b - 1 := by linarith
        rw [hmeq, pentagonal_seven_mul_sub_one] at hm
        rw [hkeq, pentagonal_seven_mul_sub_one] at hk
        exact hdiv ⟨pentagonal a + pentagonal b, by omega⟩
      · rw [coeff_pentagonalSeries_eq_zero ℂ hq2, mul_zero]
    · rw [coeff_pentagonalSeries_eq_zero ℂ hq1, zero_mul]

/-! ### Section 3: Mod-7 Weierstrass Theta Identity (`eq:EQN73`) -/

private lemma qPochhammerInf_mul_neg {z Q : ℂ} (hQ : ‖Q‖ < 1) :
    TauCeti.qPochhammerInf z Q * TauCeti.qPochhammerInf (-z) Q =
      TauCeti.qPochhammerInf (z ^ 2) (Q ^ 2) := by
  have hQ2 : ‖Q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ (by decide)
  have hfin : ∀ N : ℕ, TauCeti.qPochhammer z Q N * TauCeti.qPochhammer (-z) Q N =
      TauCeti.qPochhammer (z ^ 2) (Q ^ 2) N := by
    intro N
    induction N with
    | zero => simp [TauCeti.qPochhammer_def]
    | succ N ih =>
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]
      have hfac : (1 - z * Q ^ N) * (1 - (-z) * Q ^ N) = 1 - z ^ 2 * (Q ^ 2) ^ N := by
        rw [← pow_mul, mul_comm 2 N, pow_mul]; ring
      linear_combination (1 - z ^ 2 * (Q ^ 2) ^ N) * ih +
        (TauCeti.qPochhammer z Q N * TauCeti.qPochhammer (-z) Q N) * hfac
  have ht1 := (TauCeti.tendsto_qPochhammer hQ z).mul (TauCeti.tendsto_qPochhammer hQ (-z))
  have ht2 := TauCeti.tendsto_qPochhammer hQ2 (z ^ 2)
  have ht1' : Filter.Tendsto (fun N : ℕ => TauCeti.qPochhammer (z ^ 2) (Q ^ 2) N)
      Filter.atTop (nhds (TauCeti.qPochhammerInf z Q * TauCeti.qPochhammerInf (-z) Q)) := by
    simpa [hfin] using ht1
  exact tendsto_nhds_unique ht1' ht2

private lemma jTheta_mul_neg {z Q : ℂ} (hQ : ‖Q‖ < 1) :
    jTheta z Q * jTheta (-z) Q * TauCeti.qPochhammerInf (Q ^ 2) (Q ^ 2) =
      jTheta (z ^ 2) (Q ^ 2) * TauCeti.qPochhammerInf Q Q ^ 2 := by
  have hQ2 : ‖Q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ (by decide)
  rw [jTheta_eq_prod hQ, jTheta_eq_prod hQ, jTheta_eq_prod hQ2]
  have h1 := qPochhammerInf_mul_neg (z := z) hQ
  have h2 := qPochhammerInf_mul_neg (z := Q * z⁻¹) hQ
  have hneg : Q * (-z)⁻¹ = -(Q * z⁻¹) := by rw [inv_neg, mul_neg]
  have hsq : (Q * z⁻¹) ^ 2 = Q ^ 2 * (z ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
  rw [hneg]
  rw [hsq] at h2
  calc (TauCeti.qPochhammerInf z Q * TauCeti.qPochhammerInf (Q * z⁻¹) Q *
          TauCeti.qPochhammerInf Q Q) *
        (TauCeti.qPochhammerInf (-z) Q * TauCeti.qPochhammerInf (-(Q * z⁻¹)) Q *
          TauCeti.qPochhammerInf Q Q) *
        TauCeti.qPochhammerInf (Q ^ 2) (Q ^ 2)
      = (TauCeti.qPochhammerInf z Q * TauCeti.qPochhammerInf (-z) Q) *
          (TauCeti.qPochhammerInf (Q * z⁻¹) Q * TauCeti.qPochhammerInf (-(Q * z⁻¹)) Q) *
          TauCeti.qPochhammerInf (Q ^ 2) (Q ^ 2) * TauCeti.qPochhammerInf Q Q ^ 2 := by ring
    _ = TauCeti.qPochhammerInf (z ^ 2) (Q ^ 2) *
          TauCeti.qPochhammerInf (Q ^ 2 * (z ^ 2)⁻¹) (Q ^ 2) *
          TauCeti.qPochhammerInf (Q ^ 2) (Q ^ 2) * TauCeti.qPochhammerInf Q Q ^ 2 := by
        rw [h1, h2]

private lemma jTheta_neg_one_mul {Q : ℂ} (hQ : ‖Q‖ < 1) :
    jTheta (-1) Q * TauCeti.qPochhammerInf Q Q =
      2 * TauCeti.qPochhammerInf (Q ^ 2) (Q ^ 2) ^ 2 := by
  rw [jTheta_eq_prod hQ, TauCeti.qPochhammerInf_eq_mul_shift hQ (-1)]
  have h1 : (-1 : ℂ) * Q = -Q := by ring
  have h2 : Q * (-1 : ℂ)⁻¹ = -Q := by simp
  have h3 : (1 : ℂ) - (-1) = 2 := by norm_num
  rw [h1, h2, h3]
  have hsq := qPochhammerInf_mul_neg (z := Q) hQ
  calc 2 * TauCeti.qPochhammerInf (-Q) Q * TauCeti.qPochhammerInf (-Q) Q *
          TauCeti.qPochhammerInf Q Q * TauCeti.qPochhammerInf Q Q
      = 2 * (TauCeti.qPochhammerInf Q Q * TauCeti.qPochhammerInf (-Q) Q) ^ 2 := by ring
    _ = 2 * TauCeti.qPochhammerInf (Q ^ 2) (Q ^ 2) ^ 2 := by rw [hsq]

private lemma jTheta_neg_pow_three_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    jTheta (-(q ^ 3)) (q ^ 7) ≠ 0 := by
  have hQ : ‖q ^ 7‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  refine jTheta_ne_zero hQ fun k hk => ?_
  have hnorm : ‖q‖ ^ 3 = ‖q‖ ^ (7 * k) := by
    have := congr_arg norm hk
    rw [norm_neg, norm_pow, norm_zpow, norm_pow, ← zpow_natCast ‖q‖ 7, ← zpow_mul] at this
    simpa [zpow_natCast] using this
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  by_cases hk0 : k ≤ 0
  · have hge : (1 : ℝ) ≤ ‖q‖ ^ (7 * k) := by
      have hle : 0 ≤ -(7 * k) := by omega
      have hpow : ‖q‖ ^ (-(7 * k)) ≤ 1 := by
        rw [← Int.toNat_of_nonneg hle, zpow_natCast]
        exact pow_le_one₀ hqpos.le hq.le
      have hpos : 0 < ‖q‖ ^ (-(7 * k)) := zpow_pos hqpos _
      rw [show 7 * k = -(-(7 * k)) by ring, zpow_neg]
      exact (one_le_inv₀ hpos).mpr hpow
    have hlt : ‖q‖ ^ 3 < 1 := pow_lt_one₀ hqpos.le hq (by decide)
    linarith
  · have hk1 : 1 ≤ k := by omega
    have h7k : 3 < (7 * k).toNat := by omega
    have hlt : ‖q‖ ^ (7 * k) < ‖q‖ ^ 3 := by
      rw [← Int.toNat_of_nonneg (by omega : 0 ≤ 7 * k), zpow_natCast]
      exact pow_lt_pow_right_of_lt_one₀ hqpos hq h7k
    linarith

private lemma mod7_theta_eq73_analytic {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (Jba 14 4 q * Jba 7 2 q * Jba 7 3 q - Jba 14 6 q * Jba 7 1 q * Jba 7 3 q +
        q * Jba 14 2 q * Jba 7 1 q * Jba 7 2 q) * Jb 7 q ^ 3 =
      2 * q * Jb 14 q ^ 3 * Jba 7 1 q * Jba 7 2 q * Jba 7 3 q := by
  set Q : ℂ := q ^ 7
  have hQ : ‖Q‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hQ0 : Q ≠ 0 := pow_ne_zero 7 hq0
  have hQ2 : Q ^ 2 = q ^ 14 := by simp only [Q]; ring
  set u₁ : ℂ := jTheta q Q
  set u₂ : ℂ := jTheta (q ^ 2) Q
  set u₃ : ℂ := jTheta (q ^ 3) Q
  set v₀ : ℂ := jTheta (-1) Q
  set v₁ : ℂ := jTheta (-q) Q
  set v₂ : ℂ := jTheta (-(q ^ 2)) Q
  set v₃ : ℂ := jTheta (-(q ^ 3)) Q
  -- Reflection identities in base `Q = q^7`
  have hu4 : jTheta (q ^ 4) Q = u₃ := by
    dsimp only [u₃]
    rw [← jTheta_mul_inv hQ hQ0 (pow_ne_zero 3 hq0)]
    congr 1; simp only [Q]; field_simp [hq0]
  have hv4 : jTheta (-(q ^ 4)) Q = v₃ := by
    dsimp only [v₃]
    rw [← jTheta_mul_inv hQ hQ0 (neg_ne_zero.mpr (pow_ne_zero 3 hq0))]
    congr 1; simp only [Q]; field_simp [hq0]
  have hv5 : jTheta (-(q ^ 5)) Q = v₂ := by
    dsimp only [v₂]
    rw [← jTheta_mul_inv hQ hQ0 (neg_ne_zero.mpr (pow_ne_zero 2 hq0))]
    congr 1; simp only [Q]; field_simp [hq0]
  have hv6 : jTheta (-(q ^ 6)) Q = v₁ := by
    dsimp only [v₁]
    rw [← jTheta_mul_inv hQ hQ0 (neg_ne_zero.mpr hq0)]
    congr 1; simp only [Q]; field_simp [hq0]
  have hu_inv1 : jTheta q⁻¹ Q = -q⁻¹ * u₁ := jTheta_inv hq0
  have hu_inv2 : jTheta (q ^ 2)⁻¹ Q = -(q ^ 2)⁻¹ * u₂ := jTheta_inv (pow_ne_zero 2 hq0)
  have hv_inv1 : jTheta (-q)⁻¹ Q = q⁻¹ * v₁ := by
    rw [jTheta_inv (neg_ne_zero.mpr hq0), inv_neg, neg_neg]
  -- First Weierstrass three-term identity: `(a, b, c, d) = (-(q^3)⁻¹, q^4, q^2, q^3)`
  have hW1 : u₂ * u₃ * v₃ * v₀ - u₁ * u₃ * v₁ * v₂ - u₁ * u₂ * v₁ * v₃ = 0 := by
    have hW := weierstrass_three_term (a := -(q ^ 3)⁻¹) (b := q ^ 4) (c := q ^ 2) (d := q ^ 3)
      hQ (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 3 hq0))) (pow_ne_zero 4 hq0)
      (pow_ne_zero 2 hq0) (pow_ne_zero 3 hq0)
    have hbc : q ^ 4 * (q ^ 2)⁻¹ = q ^ 2 := by field_simp [hq0]
    have habc : -(q ^ 3)⁻¹ * q ^ 4 * q ^ 2 = -(q ^ 3) := by field_simp [hq0]
    have had : -(q ^ 3)⁻¹ * q ^ 3 = -1 := by field_simp [hq0]
    have hdc : q ^ 3 * (q ^ 2)⁻¹ = q := by field_simp [hq0]
    have hacd : -(q ^ 3)⁻¹ * q ^ 2 * q ^ 3 = -(q ^ 2) := by field_simp [hq0]
    have habd : -(q ^ 3)⁻¹ * q ^ 4 * q ^ 3 = -(q ^ 4) := by field_simp [hq0]
    have hab : -(q ^ 3)⁻¹ * q ^ 4 = -q := by field_simp [hq0]
    have hac : -(q ^ 3)⁻¹ * q ^ 2 = (-q)⁻¹ := by field_simp [hq0]
    have hdb : q ^ 3 * (q ^ 4)⁻¹ = q⁻¹ := by field_simp [hq0]
    rw [hbc, habc, had, hdc, hacd, habd, hab, hac, hdb, hu4, hv4, hv_inv1, hu_inv1] at hW
    have hcancel : q ^ 2 * u₂ * v₃ * (q⁻¹ * v₁) * (-q⁻¹ * u₁) = -(u₁ * u₂ * v₁ * v₃) := by
      field_simp [hq0]
    linear_combination hW - hcancel
  -- Second Weierstrass three-term identity: `(a, b, c, d) = (-q, q^2, q^3, q)`
  have hW2 : -q * u₁ ^ 2 * v₁ * v₂ + u₂ ^ 2 * v₂ * v₃ - u₁ * u₃ * v₃ ^ 2 = 0 := by
    have hW := weierstrass_three_term (a := -q) (b := q ^ 2) (c := q ^ 3) (d := q)
      hQ (neg_ne_zero.mpr hq0) (pow_ne_zero 2 hq0) (pow_ne_zero 3 hq0) hq0
    have hbc : q ^ 2 * (q ^ 3)⁻¹ = q⁻¹ := by field_simp [hq0]
    have habc : -q * q ^ 2 * q ^ 3 = -(q ^ 6) := by ring
    have had : -q * q = -(q ^ 2) := by ring
    have hdc : q * (q ^ 3)⁻¹ = (q ^ 2)⁻¹ := by field_simp [hq0]
    have hacd : -q * q ^ 3 * q = -(q ^ 5) := by ring
    have habd : -q * q ^ 2 * q = -(q ^ 4) := by ring
    have hab : -q * q ^ 2 = -(q ^ 3) := by ring
    have hac : -q * q ^ 3 = -(q ^ 4) := by ring
    have hdb : q * (q ^ 2)⁻¹ = q⁻¹ := by field_simp [hq0]
    rw [hbc, habc, had, hdc, hacd, habd, hab, hac, hdb, hu_inv1, hu_inv2, hv6, hv5, hv4] at hW
    have hW' := congr_arg (q ^ 2 * ·) hW
    simp only [mul_zero] at hW'
    have hsimp : q ^ 2 * (u₁ * (-q⁻¹ * u₁) * v₁ * v₂ - u₂ * (-(q ^ 2)⁻¹ * u₂) * v₂ * v₃ +
        q⁻¹ * u₃ * v₃ * v₃ * (-q⁻¹ * u₁)) =
        -q * u₁ ^ 2 * v₁ * v₂ + u₂ ^ 2 * v₂ * v₃ - u₁ * u₃ * v₃ ^ 2 := by
      field_simp [hq0]; ring
    rw [hsimp] at hW'
    exact hW'
  -- Combine `hW1` and `hW2` and cancel `v₃ ≠ 0`
  have hmain : v₂ * u₂ ^ 2 * u₃ - v₃ * u₃ ^ 2 * u₁ + q * v₁ * u₁ ^ 2 * u₂ =
      q * v₀ * u₁ * u₂ * u₃ := by
    have hprod : v₃ * (v₂ * u₂ ^ 2 * u₃ - v₃ * u₃ ^ 2 * u₁ + q * v₁ * u₁ ^ 2 * u₂ -
        q * v₀ * u₁ * u₂ * u₃) = 0 := by
      linear_combination -(q * u₁) * hW1 + u₃ * hW2
    have hv3 : v₃ ≠ 0 := jTheta_neg_pow_three_ne_zero hq hq0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hv3)
  -- Base-doubling identities relating `Jba 14 (2k)` and `Jb 14` to `u_k, v_k, v₀, Jb 7`
  have hd1 : u₁ * v₁ * Jb 14 q = Jba 14 2 q * Jb 7 q ^ 2 := by
    have h := jTheta_mul_neg (z := q) hQ
    rw [hQ2] at h
    simpa [u₁, v₁, Jba_def, Jb_def, Q] using h
  have hd2 : u₂ * v₂ * Jb 14 q = Jba 14 4 q * Jb 7 q ^ 2 := by
    have h := jTheta_mul_neg (z := q ^ 2) hQ
    rw [hQ2, show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
    simpa [u₂, v₂, Jba_def, Jb_def, Q] using h
  have hd3 : u₃ * v₃ * Jb 14 q = Jba 14 6 q * Jb 7 q ^ 2 := by
    have h := jTheta_mul_neg (z := q ^ 3) hQ
    rw [hQ2, show (q ^ 3) ^ 2 = q ^ 6 by ring] at h
    simpa [u₃, v₃, Jba_def, Jb_def, Q] using h
  have hd0 : v₀ * Jb 7 q = 2 * Jb 14 q ^ 2 := by
    have h := jTheta_neg_one_mul hQ
    rw [hQ2] at h
    simpa [v₀, Jb_def, Q] using h
  have hJ71 : Jba 7 1 q = u₁ := by simp [Jba_def, u₁, Q]
  have hJ72 : Jba 7 2 q = u₂ := by simp [Jba_def, u₂, Q]
  have hJ73 : Jba 7 3 q = u₃ := by simp [Jba_def, u₃, Q]
  rw [hJ71, hJ72, hJ73]
  linear_combination (Jb 14 q * Jb 7 q) * hmain - (u₂ * u₃ * Jb 7 q) * hd2 +
    (u₁ * u₃ * Jb 7 q) * hd3 - (q * u₁ * u₂ * Jb 7 q) * hd1 +
    (q * u₁ * u₂ * u₃ * Jb 14 q) * hd0

/-- Mod-7 theta identity validating `(R₁, R₃, R₄)` in `eq:EQN73` in denominator-free form in
`ℂ⟦X⟧`:
$$(J_{14,4} J_{7,2} J_{7,3} - J_{14,6} J_{7,1} J_{7,3} + X J_{14,2} J_{7,1} J_{7,2}) J_7^3
  = 2 X J_{14}^3 J_{7,1} J_{7,2} J_{7,3}.$$ -/
theorem mod7_theta_eq73_identity :
    (JbaPS 14 4 * JbaPS 7 2 * JbaPS 7 3 - JbaPS 14 6 * JbaPS 7 1 * JbaPS 7 3 +
        X * JbaPS 14 2 * JbaPS 7 1 * JbaPS 7 2) * JbPS 7 ^ 3 =
      2 * X * JbPS 14 ^ 3 * JbaPS 7 1 * JbaPS 7 2 * JbaPS 7 3 := by
  have hL_norm : ∀ q : ℂ, ‖q‖ < 1 →
      Summable fun n : ℕ =>
        ‖coeff n ((JbaPS 14 4 * JbaPS 7 2 * JbaPS 7 3 - JbaPS 14 6 * JbaPS 7 1 * JbaPS 7 3 +
          X * JbaPS 14 2 * JbaPS 7 1 * JbaPS 7 2) * JbPS 7 ^ 3) * q ^ n‖ := by
    intro q hq
    have h14_4 := summable_norm_coeff_JbaPS (b := 14) (a := 4) (by decide) (by decide) hq
    have h14_6 := summable_norm_coeff_JbaPS (b := 14) (a := 6) (by decide) (by decide) hq
    have h14_2 := summable_norm_coeff_JbaPS (b := 14) (a := 2) (by decide) (by decide) hq
    have h7_1 := summable_norm_coeff_JbaPS (b := 7) (a := 1) (by decide) (by decide) hq
    have h7_2 := summable_norm_coeff_JbaPS (b := 7) (a := 2) (by decide) (by decide) hq
    have h7_3 := summable_norm_coeff_JbaPS (b := 7) (a := 3) (by decide) (by decide) hq
    have h7 := summable_norm_coeff_JbPS (b := 7) (by decide) hq
    have ht1 := summable_norm_coeff_mul (summable_norm_coeff_mul h14_4 h7_2) h7_3
    have ht2 := summable_norm_coeff_mul (summable_norm_coeff_mul h14_6 h7_1) h7_3
    have ht3 := summable_norm_coeff_mul
      (summable_norm_coeff_mul (summable_norm_coeff_mul (summable_norm_coeff_X q) h14_2) h7_1) h7_2
    exact summable_norm_coeff_mul (summable_norm_coeff_add (summable_norm_coeff_sub ht1 ht2) ht3)
      (summable_norm_coeff_pow h7 3)
  have hR_norm : ∀ q : ℂ, ‖q‖ < 1 →
      Summable fun n : ℕ =>
        ‖coeff n (2 * X * JbPS 14 ^ 3 * JbaPS 7 1 * JbaPS 7 2 * JbaPS 7 3) * q ^ n‖ := by
    intro q hq
    have h2X : Summable fun n : ℕ => ‖coeff n (2 * (X : ℂ⟦X⟧)) * q ^ n‖ := by
      simpa [show (2 : ℂ⟦X⟧) = C 2 by rw [map_ofNat]] using
        summable_norm_coeff_C_mul_X_pow 2 1 q
    have h14 := summable_norm_coeff_JbPS (b := 14) (by decide) hq
    have h7_1 := summable_norm_coeff_JbaPS (b := 7) (a := 1) (by decide) (by decide) hq
    have h7_2 := summable_norm_coeff_JbaPS (b := 7) (a := 2) (by decide) (by decide) hq
    have h7_3 := summable_norm_coeff_JbaPS (b := 7) (a := 3) (by decide) (by decide) hq
    exact summable_norm_coeff_mul
      (summable_norm_coeff_mul
        (summable_norm_coeff_mul
          (summable_norm_coeff_mul h2X (summable_norm_coeff_pow h14 3)) h7_1) h7_2) h7_3
  refine powerSeries_eq_of_tsum_eq_on_ball zero_lt_one
    (fun q hq => (hL_norm q hq).of_norm) (fun q hq => (hR_norm q hq).of_norm) fun q hq => ?_
  have h14_4 := summable_norm_coeff_JbaPS (b := 14) (a := 4) (by decide) (by decide) hq
  have h14_6 := summable_norm_coeff_JbaPS (b := 14) (a := 6) (by decide) (by decide) hq
  have h14_2 := summable_norm_coeff_JbaPS (b := 14) (a := 2) (by decide) (by decide) hq
  have h7_1 := summable_norm_coeff_JbaPS (b := 7) (a := 1) (by decide) (by decide) hq
  have h7_2 := summable_norm_coeff_JbaPS (b := 7) (a := 2) (by decide) (by decide) hq
  have h7_3 := summable_norm_coeff_JbaPS (b := 7) (a := 3) (by decide) (by decide) hq
  have h7 := summable_norm_coeff_JbPS (b := 7) (by decide) hq
  have h14 := summable_norm_coeff_JbPS (b := 14) (by decide) hq
  have hX := summable_norm_coeff_X q
  have h2X : Summable fun n : ℕ => ‖coeff n (2 * (X : ℂ⟦X⟧)) * q ^ n‖ := by
    simpa [show (2 : ℂ⟦X⟧) = C 2 by rw [map_ofNat]] using summable_norm_coeff_C_mul_X_pow 2 1 q
  have ht1 := summable_norm_coeff_mul (summable_norm_coeff_mul h14_4 h7_2) h7_3
  have ht2 := summable_norm_coeff_mul (summable_norm_coeff_mul h14_6 h7_1) h7_3
  have ht3 := summable_norm_coeff_mul
    (summable_norm_coeff_mul (summable_norm_coeff_mul hX h14_2) h7_1) h7_2
  rw [tsum_coeff_mul (summable_norm_coeff_add (summable_norm_coeff_sub ht1 ht2) ht3)
      (summable_norm_coeff_pow h7 3),
    tsum_coeff_add (summable_norm_coeff_sub ht1 ht2) ht3,
    tsum_coeff_sub ht1 ht2,
    tsum_coeff_mul (summable_norm_coeff_mul h14_4 h7_2) h7_3, tsum_coeff_mul h14_4 h7_2,
    tsum_coeff_mul (summable_norm_coeff_mul h14_6 h7_1) h7_3, tsum_coeff_mul h14_6 h7_1,
    tsum_coeff_mul (summable_norm_coeff_mul (summable_norm_coeff_mul hX h14_2) h7_1) h7_2,
    tsum_coeff_mul (summable_norm_coeff_mul hX h14_2) h7_1, tsum_coeff_mul hX h14_2,
    tsum_coeff_pow h7 3,
    tsum_coeff_mul
      (summable_norm_coeff_mul
        (summable_norm_coeff_mul
          (summable_norm_coeff_mul h2X (summable_norm_coeff_pow h14 3)) h7_1) h7_2) h7_3,
    tsum_coeff_mul
      (summable_norm_coeff_mul
        (summable_norm_coeff_mul h2X (summable_norm_coeff_pow h14 3)) h7_1) h7_2,
    tsum_coeff_mul (summable_norm_coeff_mul h2X (summable_norm_coeff_pow h14 3)) h7_1,
    tsum_coeff_mul h2X (summable_norm_coeff_pow h14 3),
    tsum_coeff_pow h14 3,
    tsum_coeff_X q,
    tsum_coeff_JbPS_eq_Jb (b := 7) (by decide) hq,
    tsum_coeff_JbPS_eq_Jb (b := 14) (by decide) hq,
    tsum_coeff_JbaPS_eq_Jba (b := 14) (a := 4) (by decide) (by decide) hq,
    tsum_coeff_JbaPS_eq_Jba (b := 14) (a := 6) (by decide) (by decide) hq,
    tsum_coeff_JbaPS_eq_Jba (b := 14) (a := 2) (by decide) (by decide) hq,
    tsum_coeff_JbaPS_eq_Jba (b := 7) (a := 1) (by decide) (by decide) hq,
    tsum_coeff_JbaPS_eq_Jba (b := 7) (a := 2) (by decide) (by decide) hq,
    tsum_coeff_JbaPS_eq_Jba (b := 7) (a := 3) (by decide) (by decide) hq]
  have h2Xv : (∑' n : ℕ, coeff n (2 * (X : ℂ⟦X⟧)) * q ^ n) = 2 * q := by
    simpa [show (2 : ℂ⟦X⟧) = C 2 by rw [map_ofNat]] using tsum_coeff_C_mul_X_pow 2 1 q
  rw [h2Xv]
  by_cases hq0 : q = 0
  · subst hq0
    simp [Jb_def, Jba_def, jTheta_def, TauCeti.qTheta_zero_left]
  · exact mod7_theta_eq73_analytic hq hq0

end

end Papers.arxiv_2012_06676
