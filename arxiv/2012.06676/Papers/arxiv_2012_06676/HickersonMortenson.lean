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

import Papers.arxiv_2012_06676.AppellLerchBasic

/-!
# Hickerson–Mortenson Hecke-Type Double-Sum Identity

This module proves the Hickerson–Mortenson Hecke-type double-sum identity expressing
$f_{n, n+1, n}(x, y, q)$ in terms of Appell–Lerch sums $g_{n, n+1, n}(x, y, q, y^n/x^n, x^n/y^n)$
for all positive integers $n \ge 1$, together with a counterexample refuting the literal typo
$z_1 = y^n / x^2$ in `arXiv:2012.06676` (`thm:HiMoThm1p6`, `main.tex:463`).
All proofs use standard Lean axioms only.

## Main results

* `hickersonMortenson_thm1_6`: for all $n \ge 1$ and generic $x, y \in \mathbb{C}^*$,
  $f_{n,n+1,n}(x,y,q) = g_{n,n+1,n}(x,y,q, y^n/x^n, x^n/y^n)$.
* `hickersonMortenson_thm1_6_literal_counterexample`: explicit counterexample at $n = 1$
  refuting the literal statement with $z_1 = y^n / x^2$.
-/

namespace Papers.arxiv_2012_06676

open Complex Filter Topology

public section

/-! ### Elementary integer, triangular-number, and summability helpers -/

private abbrev tri (n : ℤ) : ℤ := n * (n - 1) / 2

private lemma two_mul_tri (n : ℤ) : 2 * tri n = n * (n - 1) := by
  dsimp only [tri]
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have : (k + k) * (k + k - 1) = 2 * (k * (2 * k - 1)) := by ring
    omega
  · have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by ring
    omega

private lemma two_mul_tri_succ (n : ℤ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  have h := two_mul_tri (n + 1); dsimp only [tri] at h
  rwa [show (n + 1) * (n + 1 - 1) = n * (n + 1) by ring] at h

private lemma tri_add (x y : ℤ) : tri (x + y) = tri x + x * y + tri y := by
  have := two_mul_tri (x + y); have := two_mul_tri x; have := two_mul_tri y; linarith

private lemma tri_one_sub (x : ℤ) : tri (1 - x) = tri x := by
  have := two_mul_tri (1 - x); have := two_mul_tri x; linarith

private lemma tri_natCast (n : ℕ) : tri (n : ℤ) = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  cases n with
  | zero => simp [tri]
  | succ m =>
    have h1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    simp only [tri, h1, Nat.add_sub_cancel]; norm_cast

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private def natSumNatEquivInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun s := match s with
    | Sum.inl n => (n : ℤ)
    | Sum.inr n => -((n : ℤ) + 1)
  invFun k := if 0 ≤ k then Sum.inl k.toNat else Sum.inr ((-k - 1).toNat)
  left_inv s := by
    cases s with
    | inl n => simp
    | inr n =>
      have h : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) := by omega
      simp only [h, ↓reduceIte]; congr 1; omega
  right_inv k := by by_cases hk : 0 ≤ k <;> simp only [hk, ↓reduceIte] <;> omega

private lemma tsum_int_eq_tsum_nat_add_tsum_neg_succ {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {f : ℤ → E} (hf : Summable f) :
    (∑' k : ℤ, f k) = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (-((n : ℤ) + 1)) := by
  rw [← natSumNatEquivInt.tsum_eq]
  have hsum := hf.comp_injective natSumNatEquivInt.injective
  exact (hsum.comp_injective Sum.inl_injective).tsum_sum (hsum.comp_injective Sum.inr_injective)

private lemma summable_norm_tri_nat {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) :
    Summable fun n : ℕ => a ^ (n * (n - 1) / 2) * b ^ n := by
  have htend : Tendsto (fun k : ℕ => a ^ k * b) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).mul_const b
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)).imp
    fun K hK => hK K le_rfl
  have hKb : a ^ K * b ≤ 1 / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg ha0 K) hb0)] at hK
    exact hK.le
  have hgeom : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [← summable_nat_add_iff (2 * K + 1)]
  refine (hgeom.comp_injective (add_left_injective (2 * K + 1))).of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hb0 _)) fun n => ?_
  dsimp only [Function.comp_apply]
  set m : ℕ := n + (2 * K + 1)
  have hle : K * m ≤ m * (m - 1) / 2 := by
    have : 2 * (K * m) ≤ m * (m - 1) := by
      calc 2 * (K * m) = m * (2 * K) := by ring
        _ ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
    omega
  calc a ^ (m * (m - 1) / 2) * b ^ m
      ≤ a ^ (K * m) * b ^ m :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha0 ha1.le hle) (pow_nonneg hb0 m)
    _ = (a ^ K * b) ^ m := by rw [pow_mul, mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (mul_nonneg (pow_nonneg ha0 K) hb0) hKb m

private lemma summable_norm_tri_int {q : ℂ} (z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun r : ℤ => ‖q‖ ^ (tri r) * ‖z‖ ^ r := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨(summable_norm_tri_nat (norm_nonneg q) hq (norm_nonneg z)).congr fun n => by
      rw [tri_natCast, zpow_natCast, zpow_natCast],
    (summable_norm_tri_nat (norm_nonneg q) hq (inv_nonneg.mpr (norm_nonneg z))).of_nonneg_of_le
      (fun n => mul_nonneg (zpow_nonneg (norm_nonneg q) _) (zpow_nonneg (norm_nonneg z) _))
      fun n => ?_⟩
  have heq : tri (-(n : ℤ)) = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
    have := two_mul_tri (-(n : ℤ))
    have : (-(n : ℤ)) * (-(n : ℤ) - 1) = ((n * (n + 1) : ℕ) : ℤ) := by push_cast; ring
    have : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> omega
    omega
  rw [heq, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (norm_nonneg q) hq.le
      (Nat.div_le_div_right (Nat.mul_le_mul_left n (by omega))))
    (pow_nonneg (inv_nonneg.mpr (norm_nonneg z)) n)

private lemma summable_norm_tri_only {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun r : ℤ => ‖q‖ ^ (tri r) := by
  simpa using summable_norm_tri_int (1 : ℂ) hq

/-! ### Step 1: Telescoping Laurent expansion of `jTheta z P / (1 - P ^ M * z⁻¹)` -/

private noncomputable def thetaQuotCoeff (P : ℂ) (M c : ℤ) : ℂ :=
  ∑' b : ℕ, (-1 : ℂ) ^ (c + (b : ℤ)) * P ^ (tri (c + (b : ℤ)) + M * (b : ℤ))

private lemma summable_thetaQuotTerm {P : ℂ} (hP0 : P ≠ 0) (hP1 : ‖P‖ < 1) (M c : ℤ) :
    Summable fun b : ℤ => (-1 : ℂ) ^ (c + b) * P ^ (tri (c + b) + M * b) := by
  refine ((summable_norm_tri_int (P ^ (c + M)) hP1).mul_left (‖P‖ ^ (tri c))).of_norm_bounded
    fun b => ?_
  have hexp : tri (c + b) + M * b = tri c + (tri b + (c + M) * b) := by rw [tri_add]; ring
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow, hexp,
    zpow_add₀ (norm_ne_zero_iff.mpr hP0), zpow_add₀ (norm_ne_zero_iff.mpr hP0),
    norm_zpow, ← zpow_mul]

private lemma tsum_thetaQuotTerm_eq_zero {P : ℂ} (hP0 : P ≠ 0) (hP1 : ‖P‖ < 1) (M c : ℤ) :
    (∑' b : ℤ, (-1 : ℂ) ^ (c + b) * P ^ (tri (c + b) + M * b)) = 0 := by
  have hrew : (fun b : ℤ => (-1 : ℂ) ^ (c + b) * P ^ (tri (c + b) + M * b)) =
      fun b : ℤ => ((-1 : ℂ) ^ c * P ^ (tri c)) *
        ((-1 : ℂ) ^ b * P ^ (tri b) * (P ^ (c + M)) ^ b) := by
    ext b
    have hexp : tri (c + b) + M * b = tri c + (tri b + (c + M) * b) := by rw [tri_add]; ring
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hexp, zpow_add₀ hP0, zpow_add₀ hP0, ← zpow_mul]
    ring
  rw [hrew, tsum_mul_left, ← jTheta_eq_tsum hP1 (zpow_ne_zero _ hP0),
    jTheta_zpow_eq_zero hP1 hP0 (c + M), mul_zero]

private lemma norm_thetaQuotCoeff_le {P : ℂ} (hP0 : P ≠ 0) (hP1 : ‖P‖ < 1) (M c : ℤ) :
    ‖thetaQuotCoeff P M c‖ ≤ (∑' b : ℤ, ‖P‖ ^ (tri b)) * ‖P‖ ^ (tri c) := by
  have hPpos : 0 < ‖P‖ := norm_pos_iff.mpr hP0
  have hsumZ := summable_norm_tri_only hP1
  have hZ := tsum_int_eq_tsum_nat_add_tsum_neg_succ hsumZ
  have htermZ := summable_thetaQuotTerm hP0 hP1 M c
  have hstep : ∀ (g : ℕ → ℤ), Function.Injective g → (∀ n, 0 ≤ (c + M) * g n) →
      (∑' n : ℕ, ‖P‖ ^ (tri (g n))) ≤ ∑' b : ℤ, ‖P‖ ^ (tri b) →
      ‖∑' n : ℕ, (-1 : ℂ) ^ (c + g n) * P ^ (tri (c + g n) + M * g n)‖ ≤
        (∑' b : ℤ, ‖P‖ ^ (tri b)) * ‖P‖ ^ (tri c) := by
    intro g hginj hgn hle
    have hbound : ∀ n : ℕ,
        ‖(-1 : ℂ) ^ (c + g n) * P ^ (tri (c + g n) + M * g n)‖ ≤
          ‖P‖ ^ (tri (g n)) * ‖P‖ ^ (tri c) := fun n => by
      rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow,
        ← zpow_add₀ hPpos.ne']
      exact zpow_le_zpow_right_of_le_one₀ hPpos hP1.le (by rw [tri_add]; linarith [hgn n])
    calc ‖∑' n : ℕ, (-1 : ℂ) ^ (c + g n) * P ^ (tri (c + g n) + M * g n)‖
        ≤ ∑' n : ℕ, ‖(-1 : ℂ) ^ (c + g n) * P ^ (tri (c + g n) + M * g n)‖ :=
          norm_tsum_le_tsum_norm (htermZ.comp_injective hginj).norm
      _ ≤ ∑' n : ℕ, ‖P‖ ^ (tri (g n)) * ‖P‖ ^ (tri c) :=
          Summable.tsum_le_tsum hbound (htermZ.comp_injective hginj).norm
            ((hsumZ.comp_injective hginj).mul_right _)
      _ = (∑' n : ℕ, ‖P‖ ^ (tri (g n))) * ‖P‖ ^ (tri c) := tsum_mul_right
      _ ≤ (∑' b : ℤ, ‖P‖ ^ (tri b)) * ‖P‖ ^ (tri c) :=
          mul_le_mul_of_nonneg_right hle (zpow_nonneg hPpos.le _)
  by_cases hcM : 0 ≤ c + M
  · have hnn : 0 ≤ ∑' n : ℕ, ‖P‖ ^ (tri (-((n : ℤ) + 1))) :=
      tsum_nonneg fun n => zpow_nonneg hPpos.le _
    exact hstep (fun n => (n : ℤ)) Int.ofNat_injective
      (fun n => mul_nonneg hcM (Int.natCast_nonneg n)) (by linarith)
  · have hsplit := tsum_int_eq_tsum_nat_add_tsum_neg_succ htermZ
    rw [tsum_thetaQuotTerm_eq_zero hP0 hP1 M c] at hsplit
    rw [show thetaQuotCoeff P M c = -(∑' n : ℕ, (-1 : ℂ) ^ (c + -((n : ℤ) + 1)) *
          P ^ (tri (c + -((n : ℤ) + 1)) + M * -((n : ℤ) + 1))) from
        eq_neg_of_add_eq_zero_left hsplit.symm, norm_neg]
    have hnn : 0 ≤ ∑' n : ℕ, ‖P‖ ^ (tri (n : ℤ)) := tsum_nonneg fun n => zpow_nonneg hPpos.le _
    exact hstep (fun n => -((n : ℤ) + 1)) (fun a b h => by dsimp only at h; omega)
      (fun n => mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)) (by linarith)

private lemma thetaQuotCoeff_sub_mul_succ {P : ℂ} (hP0 : P ≠ 0) (hP1 : ‖P‖ < 1) (M c : ℤ) :
    thetaQuotCoeff P M c - P ^ M * thetaQuotCoeff P M (c + 1) = (-1 : ℂ) ^ c * P ^ (tri c) := by
  have hsum : Summable fun b : ℕ =>
      (-1 : ℂ) ^ (c + (b : ℤ)) * P ^ (tri (c + (b : ℤ)) + M * (b : ℤ)) :=
    (summable_thetaQuotTerm hP0 hP1 M c).comp_injective Int.ofNat_injective
  have htail : (∑' b : ℕ,
        (-1 : ℂ) ^ (c + ((b + 1 : ℕ) : ℤ)) *
          P ^ (tri (c + ((b + 1 : ℕ) : ℤ)) + M * ((b + 1 : ℕ) : ℤ))) =
      P ^ M * thetaQuotCoeff P M (c + 1) := by
    rw [thetaQuotCoeff, ← tsum_mul_left]
    refine tsum_congr fun b => ?_
    have hc : c + ((b + 1 : ℕ) : ℤ) = (c + 1) + (b : ℤ) := by push_cast; ring
    have he : tri ((c + 1) + (b : ℤ)) + M * ((b + 1 : ℕ) : ℤ) =
        M + (tri ((c + 1) + (b : ℤ)) + M * (b : ℤ)) := by push_cast; ring
    rw [hc, he, zpow_add₀ hP0]; ring
  rw [thetaQuotCoeff, hsum.tsum_eq_zero_add, htail]
  simp

private lemma summable_thetaQuotCoeff_mul_zpow {P z : ℂ} (hP0 : P ≠ 0) (hP1 : ‖P‖ < 1) (M : ℤ) :
    Summable fun c : ℤ => thetaQuotCoeff P M c * z ^ c := by
  refine ((summable_norm_tri_int z hP1).mul_left (∑' b : ℤ, ‖P‖ ^ (tri b))).of_norm_bounded
    fun c => ?_
  rw [norm_mul, norm_zpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_thetaQuotCoeff_le hP0 hP1 M c)
    (zpow_nonneg (norm_nonneg z) c)

private lemma jTheta_div_one_sub_zpow_mul_inv {P z : ℂ} (hP0 : P ≠ 0) (hP1 : ‖P‖ < 1)
    (hz0 : z ≠ 0) (M : ℤ) (hden : 1 - P ^ M * z⁻¹ ≠ 0) :
    jTheta z P / (1 - P ^ M * z⁻¹) = ∑' c : ℤ, thetaQuotCoeff P M c * z ^ c := by
  have hsum1 := summable_thetaQuotCoeff_mul_zpow (z := z) hP0 hP1 M
  have hsum2 : Summable fun c : ℤ => P ^ M * thetaQuotCoeff P M (c + 1) * z ^ c := by
    refine (((hsum1.comp_injective (add_left_injective (1 : ℤ))).mul_left (P ^ M)).mul_right
      z⁻¹).congr fun c => ?_
    dsimp only [Function.comp_apply]
    rw [zpow_add_one₀ hz0]; field_simp [hz0]
  have hshift_eq : P ^ M * z⁻¹ * (∑' c : ℤ, thetaQuotCoeff P M c * z ^ c) =
      ∑' c : ℤ, P ^ M * thetaQuotCoeff P M (c + 1) * z ^ c := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun c => ?_
    change P ^ M * z⁻¹ * (thetaQuotCoeff P M (c + 1) * z ^ (c + 1)) = _
    rw [zpow_add_one₀ hz0]; field_simp [hz0]
  have hmul : (1 - P ^ M * z⁻¹) * (∑' c : ℤ, thetaQuotCoeff P M c * z ^ c) = jTheta z P := by
    rw [sub_mul, one_mul, hshift_eq, ← hsum1.tsum_sub hsum2]
    have hrew : (fun c : ℤ =>
          thetaQuotCoeff P M c * z ^ c - P ^ M * thetaQuotCoeff P M (c + 1) * z ^ c) =
        fun c : ℤ => (-1 : ℂ) ^ c * P ^ (tri c) * z ^ c := by
      ext c; rw [← sub_mul, thetaQuotCoeff_sub_mul_succ hP0 hP1 M c]
    rw [hrew, jTheta_eq_tsum hP1 hz0]
  exact (div_eq_iff hden).mpr (by rw [mul_comm, hmul])

/-! ### Step 2 & Step 3: Bilateral Laurent expansions of the two halves of `heckeG` -/

private def heckeExp (n : ℕ) (u v k : ℤ) : ℤ :=
  (n : ℤ) * (2 * (n : ℤ) + 1) * tri k + (n : ℤ) * tri (u - (n : ℤ) * k) +
    ((n : ℤ) + 1) * (u - (n : ℤ) * k) * (v + (n : ℤ) * k) + (n : ℤ) * tri (v + (n : ℤ) * k)

private lemma heckeExp_expand (n : ℕ) (u v k : ℤ) :
    heckeExp n u v k =
      heckeExp n u v 0 + (n : ℤ) * tri k + (n : ℤ) * (u - v - (n : ℤ)) * k := by
  unfold heckeExp
  have h0 : tri 0 = 0 := rfl
  have hk := two_mul_tri k; have hu := two_mul_tri u; have hv := two_mul_tri v
  have hunk := two_mul_tri (u - (n : ℤ) * k); have hvnk := two_mul_tri (v + (n : ℤ) * k)
  have h2 : 2 * ((n : ℤ) * (2 * (n : ℤ) + 1) * tri k + (n : ℤ) * tri (u - (n : ℤ) * k) +
        ((n : ℤ) + 1) * (u - (n : ℤ) * k) * (v + (n : ℤ) * k) + (n : ℤ) * tri (v + (n : ℤ) * k)) =
      2 * (((n : ℤ) * (2 * (n : ℤ) + 1) * tri 0 + (n : ℤ) * tri (u - (n : ℤ) * 0) +
        ((n : ℤ) + 1) * (u - (n : ℤ) * 0) * (v + (n : ℤ) * 0) + (n : ℤ) * tri (v + (n : ℤ) * 0)) +
        (n : ℤ) * tri k + (n : ℤ) * (u - v - (n : ℤ)) * k) := by
    simp only [h0, mul_zero, sub_zero, add_zero]
    linear_combination (n : ℤ) * (2 * (n : ℤ)) * hk + (n : ℤ) * hunk + (n : ℤ) * hvnk -
      (n : ℤ) * hu - (n : ℤ) * hv
  omega

private lemma heckeExp_theta_eq (n : ℕ) (t p c b : ℤ) :
    (n : ℤ) * tri t + (n : ℤ) * (2 * (n : ℤ) + 1) * tri p + ((n : ℤ) + 1) * t * c +
        (n : ℤ) * (tri (c + b) + ((2 * (n : ℤ) + 1) * (p - 1) + (n : ℤ) + 1 - t) * b) =
      heckeExp n (c + (n : ℤ) * p) (t - (n : ℤ) * p) (p + b) := by
  unfold heckeExp
  rw [show c + (n : ℤ) * p - (n : ℤ) * (p + b) = c - (n : ℤ) * b by ring,
    show t - (n : ℤ) * p + (n : ℤ) * (p + b) = t + (n : ℤ) * b by ring]
  have ht := two_mul_tri t; have hp := two_mul_tri p; have hcb := two_mul_tri (c + b)
  have hpb := two_mul_tri (p + b); have hcn := two_mul_tri (c - (n : ℤ) * b)
  have htn := two_mul_tri (t + (n : ℤ) * b)
  have h2 : 2 * ((n : ℤ) * tri t + (n : ℤ) * (2 * (n : ℤ) + 1) * tri p +
        ((n : ℤ) + 1) * t * c +
        (n : ℤ) * (tri (c + b) + ((2 * (n : ℤ) + 1) * (p - 1) + (n : ℤ) + 1 - t) * b)) =
      2 * ((n : ℤ) * (2 * (n : ℤ) + 1) * tri (p + b) + (n : ℤ) * tri (c - (n : ℤ) * b) +
        ((n : ℤ) + 1) * (c - (n : ℤ) * b) * (t + (n : ℤ) * b) +
        (n : ℤ) * tri (t + (n : ℤ) * b)) := by
    linear_combination (n : ℤ) * ht + (n : ℤ) * (2 * (n : ℤ) + 1) * hp + (n : ℤ) * hcb -
      (n : ℤ) * (2 * (n : ℤ) + 1) * hpb - (n : ℤ) * hcn - (n : ℤ) * htn
  omega

private lemma heckeExp_symm (n : ℕ) (u v k : ℤ) :
    heckeExp n (v + (n : ℤ)) (u - (n : ℤ)) (1 - k) = heckeExp n u v k := by
  unfold heckeExp
  rw [tri_one_sub, show v + (n : ℤ) - (n : ℤ) * (1 - k) = v + (n : ℤ) * k by ring,
    show u - (n : ℤ) + (n : ℤ) * (1 - k) = u - (n : ℤ) * k by ring]; ring

private noncomputable def heckeG1 (n : ℕ) (x y q z₀ : ℂ) : ℂ :=
  ∑ t ∈ Finset.range n,
    (-y) ^ t * q ^ (n * (t * (t - 1) / 2)) * jTheta (q ^ ((n + 1) * t) * x) (q ^ n) *
      appellM
        (q ^ ((n : ℤ) * ((n : ℤ) + 1) - (t : ℤ) * (2 * (n : ℤ) + 1)) * (y ^ n / x ^ (n + 1)))
        (q ^ (n * (2 * n + 1))) z₀

private lemma heckeG_eq_heckeG1_add (n : ℕ) (x y q z₁ z₀ : ℂ) :
    heckeG n (n + 1) n x y q z₁ z₀ = heckeG1 n x y q z₀ + heckeG1 n y x q z₁ := by
  have hexp : ∀ t : ℕ,
      (n : ℤ) * (((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) + 1) / 2) -
        (n : ℤ) * ((n : ℤ) * ((n : ℤ) + 1) / 2) -
        (t : ℤ) * (((n + 1 : ℕ) : ℤ) ^ 2 - (n : ℤ) * (n : ℤ)) =
      (n : ℤ) * ((n : ℤ) + 1) - (t : ℤ) * (2 * (n : ℤ) + 1) := by
    intro t
    have h1 := two_mul_tri_succ ((n + 1 : ℕ) : ℤ)
    have h2 := two_mul_tri_succ (n : ℤ)
    have h3 : ((n + 1 : ℕ) : ℤ) ^ 2 - (n : ℤ) * (n : ℤ) = 2 * (n : ℤ) + 1 := by push_cast; ring
    have h4 : (((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) + 1) / 2) -
        ((n : ℤ) * ((n : ℤ) + 1) / 2) = (n : ℤ) + 1 := by
      push_cast at h1 ⊢; linarith
    rw [h3]
    linear_combination (n : ℤ) * h4
  have hQ : (q ^ ((n : ℤ) * (((n + 1 : ℕ) : ℤ) ^ 2 - (n : ℤ) * (n : ℤ)))) =
      q ^ (n * (2 * n + 1)) := by
    have h3 : (n : ℤ) * (((n + 1 : ℕ) : ℤ) ^ 2 - (n : ℤ) * (n : ℤ)) =
        ((n * (2 * n + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [h3, zpow_natCast]
  have hsign : ∀ a b : ℂ, -((-b) ^ n / (-a) ^ (n + 1)) = b ^ n / a ^ (n + 1) := by
    intro a b
    rw [neg_pow b n, neg_pow a (n + 1), pow_succ]
    have hne : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [hne]
  rw [heckeG_def, heckeG1, heckeG1]
  congr 1 <;> refine Finset.sum_congr rfl fun t _ => ?_
  · rw [hexp t, hQ, neg_mul, ← mul_neg, hsign x y]
  · rw [hexp t, hQ, neg_mul, ← mul_neg, hsign y x]

private noncomputable def heckeB (n : ℕ) (q : ℂ) (u v : ℤ) : ℂ :=
  ∑' k : ℤ, if 0 ≤ v + (n : ℤ) * k then (-1 : ℂ) ^ (u + v + k) * q ^ (heckeExp n u v k) else 0

private noncomputable def heckeA (n : ℕ) (q : ℂ) (u v : ℤ) : ℂ :=
  ∑' k : ℤ, if 0 ≤ u - (n : ℤ) * k then (-1 : ℂ) ^ (u + v + k) * q ^ (heckeExp n u v k) else 0

private def finIntIntEquiv {n : ℕ} (hn : 0 < n) : (Fin n × ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun x := (x.2.2 + (n : ℤ) * x.2.1, (x.1.1 : ℤ) - (n : ℤ) * x.2.1)
  invFun w :=
    have hnZ : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    have hmod_lt : (w.2 % (n : ℤ)).toNat < n := by
      have := Int.emod_lt_of_pos w.2 hnZ
      have := Int.emod_nonneg w.2 (ne_of_gt hnZ)
      omega
    (⟨(w.2 % (n : ℤ)).toNat, hmod_lt⟩, -(w.2 / (n : ℤ)), w.1 + (n : ℤ) * (w.2 / (n : ℤ)))
  left_inv x := by
    rcases x with ⟨⟨t, ht⟩, p, c⟩
    have hnZ : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    have hrew : (t : ℤ) - (n : ℤ) * p = (t : ℤ) + (n : ℤ) * (-p) := by ring
    have hmod : ((t : ℤ) - (n : ℤ) * p) % (n : ℤ) = (t : ℤ) := by
      rw [hrew, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    have hdiv : ((t : ℤ) - (n : ℤ) * p) / (n : ℤ) = -p := by
      rw [hrew, Int.add_mul_ediv_left _ _ (ne_of_gt hnZ),
        Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    ext
    · dsimp only; rw [hmod]; omega
    · dsimp only; rw [hdiv, neg_neg]
    · dsimp only; rw [hdiv]; ring
  right_inv w := by
    rcases w with ⟨u, v⟩
    have hnZ : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    have htoNat : ((v % (n : ℤ)).toNat : ℤ) = v % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg v (ne_of_gt hnZ))
    ext
    · dsimp only; ring
    · dsimp only; rw [htoNat]
      have hdm := Int.mul_ediv_add_emod v (n : ℤ)
      linarith

private lemma jTheta_mul_heckeG1_eq {n : ℕ} (hn : 0 < n) {x y q : ℂ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k)
    (hxy : ∀ k : ℤ, x ^ n / y ^ n ≠ (q ^ (n * (2 * n + 1))) ^ k) :
    (Summable fun w : ℤ × ℤ => heckeB n q w.1 w.2 * x ^ w.1 * y ^ w.2) ∧
      jTheta (x ^ n / y ^ n) (q ^ (n * (2 * n + 1))) * heckeG1 n x y q (x ^ n / y ^ n) =
        ∑' w : ℤ × ℤ, heckeB n q w.1 w.2 * x ^ w.1 * y ^ w.2 := by
  set Q : ℂ := q ^ (n * (2 * n + 1)) with hQ_def
  set P : ℂ := q ^ n with hP_def
  have hP0 : P ≠ 0 := pow_ne_zero _ hq0
  have hQ1 : ‖Q‖ < 1 := by
    rw [hQ_def, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by positivity)
  have hP1 : ‖P‖ < 1 := by rw [hP_def, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 hn.ne'
  have hjQ : jTheta (x ^ n / y ^ n) Q ≠ 0 := jTheta_ne_zero hQ1 hxy
  let M : ℕ → ℤ → ℤ := fun t p => (2 * (n : ℤ) + 1) * (p - 1) + (n : ℤ) + 1 - (t : ℤ)
  let T : Fin n × ℤ × ℤ → ℂ := fun s =>
    (-y) ^ s.1.1 * q ^ (n * (s.1.1 * (s.1.1 - 1) / 2)) *
      ((-1 : ℂ) ^ s.2.1 * Q ^ (tri s.2.1) * (x ^ n / y ^ n) ^ s.2.1) *
      (thetaQuotCoeff P (M s.1.1 s.2.1) s.2.2 * (q ^ ((n + 1) * s.1.1) * x) ^ s.2.2)
  have hT_sum_pair : ∀ t : Fin n, Summable fun pc : ℤ × ℤ => T (t, pc) := by
    intro t
    set C : ℝ := ‖(-y) ^ t.1 * q ^ (n * (t.1 * (t.1 - 1) / 2))‖ * (∑' b : ℤ, ‖P‖ ^ (tri b))
    have hprod : Summable fun pc : ℤ × ℤ =>
        C * ((‖Q‖ ^ (tri pc.1) * ‖x ^ n / y ^ n‖ ^ pc.1) *
          (‖P‖ ^ (tri pc.2) * ‖q ^ ((n + 1) * t.1) * x‖ ^ pc.2)) :=
      ((summable_norm_tri_int (x ^ n / y ^ n) hQ1).mul_of_nonneg
        (summable_norm_tri_int (q ^ ((n + 1) * t.1) * x) hP1)
        (fun _ => mul_nonneg (zpow_nonneg (norm_nonneg Q) _) (zpow_nonneg (norm_nonneg _) _))
        (fun _ => mul_nonneg (zpow_nonneg (norm_nonneg P) _)
          (zpow_nonneg (norm_nonneg _) _))).mul_left C
    refine hprod.of_norm_bounded fun ⟨p, c⟩ => ?_
    have h1 : ‖(-1 : ℂ) ^ p * Q ^ (tri p) * (x ^ n / y ^ n) ^ p‖ =
        ‖Q‖ ^ (tri p) * ‖x ^ n / y ^ n‖ ^ p := by
      rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
        norm_zpow, norm_zpow]
    have h2 : ‖thetaQuotCoeff P (M t.1 p) c * (q ^ ((n + 1) * t.1) * x) ^ c‖ ≤
        (∑' b : ℤ, ‖P‖ ^ (tri b)) * (‖P‖ ^ (tri c) * ‖q ^ ((n + 1) * t.1) * x‖ ^ c) := by
      rw [norm_mul, norm_zpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (norm_thetaQuotCoeff_le hP0 hP1 (M t.1 p) c)
        (zpow_nonneg (norm_nonneg _) c)
    calc ‖T (t, p, c)‖
        = ‖(-y) ^ t.1 * q ^ (n * (t.1 * (t.1 - 1) / 2))‖ *
            ‖(-1 : ℂ) ^ p * Q ^ (tri p) * (x ^ n / y ^ n) ^ p‖ *
            ‖thetaQuotCoeff P (M t.1 p) c * (q ^ ((n + 1) * t.1) * x) ^ c‖ := by
          simp only [T, norm_mul]
      _ ≤ ‖(-y) ^ t.1 * q ^ (n * (t.1 * (t.1 - 1) / 2))‖ *
            (‖Q‖ ^ (tri p) * ‖x ^ n / y ^ n‖ ^ p) *
            ((∑' b : ℤ, ‖P‖ ^ (tri b)) * (‖P‖ ^ (tri c) * ‖q ^ ((n + 1) * t.1) * x‖ ^ c)) := by
          rw [h1]
          exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (norm_nonneg _)
            (mul_nonneg (zpow_nonneg (norm_nonneg Q) _) (zpow_nonneg (norm_nonneg _) _)))
      _ = C * ((‖Q‖ ^ (tri p) * ‖x ^ n / y ^ n‖ ^ p) *
            (‖P‖ ^ (tri c) * ‖q ^ ((n + 1) * t.1) * x‖ ^ c)) := by simp only [C]; ring
  have hT_sum : Summable T :=
    ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun t => (hT_sum_pair t).norm, Summable.of_finite⟩).of_norm
  have hT_match : ∀ s : Fin n × ℤ × ℤ,
      T s = heckeB n q (finIntIntEquiv hn s).1 (finIntIntEquiv hn s).2 *
        x ^ (finIntIntEquiv hn s).1 * y ^ (finIntIntEquiv hn s).2 := by
    rintro ⟨⟨t, ht⟩, p, c⟩
    dsimp only [T, finIntIntEquiv, Equiv.coe_fn_mk]
    set u : ℤ := c + (n : ℤ) * p
    set v : ℤ := (t : ℤ) - (n : ℤ) * p
    have hxy_pow : (-y) ^ t * (x ^ n / y ^ n) ^ p * (q ^ ((n + 1) * t) * x) ^ c =
        (-1 : ℂ) ^ (t : ℤ) * q ^ (((n : ℤ) + 1) * (t : ℤ) * c) * x ^ u * y ^ v := by
      have h1 : (-y) ^ t = (-1 : ℂ) ^ (t : ℤ) * y ^ (t : ℤ) := by
        rw [neg_pow, zpow_natCast, zpow_natCast]
      have h2 : (x ^ n / y ^ n) ^ p = x ^ ((n : ℤ) * p) * y ^ (-((n : ℤ) * p)) := by
        rw [div_zpow, ← zpow_natCast x, ← zpow_natCast y, ← zpow_mul, ← zpow_mul,
          div_eq_mul_inv, ← zpow_neg]
      have h3 : (q ^ ((n + 1) * t) * x) ^ c = q ^ (((n : ℤ) + 1) * (t : ℤ) * c) * x ^ c := by
        rw [mul_zpow, ← zpow_natCast q, ← zpow_mul]; push_cast; ring
      rw [h1, h2, h3, show u = c + (n : ℤ) * p from rfl, show v = (t : ℤ) - (n : ℤ) * p from rfl,
        zpow_add₀ hx0, sub_eq_add_neg, zpow_add₀ hy0]; ring
    have hpre : (-y) ^ t * q ^ (n * (t * (t - 1) / 2)) *
          ((-1 : ℂ) ^ p * Q ^ (tri p) * (x ^ n / y ^ n) ^ p) *
          (thetaQuotCoeff P (M t p) c * (q ^ ((n + 1) * t) * x) ^ c) =
        ((-1 : ℂ) ^ ((t : ℤ) + p) *
          q ^ ((n : ℤ) * tri (t : ℤ) + (n : ℤ) * (2 * (n : ℤ) + 1) * tri p +
            ((n : ℤ) + 1) * (t : ℤ) * c) *
          thetaQuotCoeff P (M t p) c) * x ^ u * y ^ v := by
      have hqt : q ^ (n * (t * (t - 1) / 2)) = q ^ ((n : ℤ) * tri (t : ℤ)) := by
        rw [tri_natCast, ← Nat.cast_mul, zpow_natCast]
      have hQp : Q ^ (tri p) = q ^ ((n : ℤ) * (2 * (n : ℤ) + 1) * tri p) := by
        rw [hQ_def, ← zpow_natCast q, ← zpow_mul]; push_cast; rfl
      calc (-y) ^ t * q ^ (n * (t * (t - 1) / 2)) *
              ((-1 : ℂ) ^ p * Q ^ (tri p) * (x ^ n / y ^ n) ^ p) *
              (thetaQuotCoeff P (M t p) c * (q ^ ((n + 1) * t) * x) ^ c)
          = ((-y) ^ t * (x ^ n / y ^ n) ^ p * (q ^ ((n + 1) * t) * x) ^ c) *
              ((-1 : ℂ) ^ p * q ^ (n * (t * (t - 1) / 2)) * Q ^ (tri p) *
                thetaQuotCoeff P (M t p) c) := by ring
        _ = ((-1 : ℂ) ^ (t : ℤ) * q ^ (((n : ℤ) + 1) * (t : ℤ) * c) * x ^ u * y ^ v) *
              ((-1 : ℂ) ^ p * q ^ ((n : ℤ) * tri (t : ℤ)) *
                q ^ ((n : ℤ) * (2 * (n : ℤ) + 1) * tri p) * thetaQuotCoeff P (M t p) c) := by
            rw [hxy_pow, hqt, hQp]
        _ = _ := by rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_add₀ hq0, zpow_add₀ hq0]; ring
    rw [hpre]; congr 2
    rw [thetaQuotCoeff, ← tsum_mul_left]
    have hterm_eq : ∀ b : ℕ,
        ((-1 : ℂ) ^ ((t : ℤ) + p) *
          q ^ ((n : ℤ) * tri (t : ℤ) + (n : ℤ) * (2 * (n : ℤ) + 1) * tri p +
            ((n : ℤ) + 1) * (t : ℤ) * c)) *
        ((-1 : ℂ) ^ (c + (b : ℤ)) * P ^ (tri (c + (b : ℤ)) + M t p * (b : ℤ))) =
        (-1 : ℂ) ^ (u + v + (p + (b : ℤ))) * q ^ (heckeExp n u v (p + (b : ℤ))) := by
      intro b
      have hsign : (-1 : ℂ) ^ ((t : ℤ) + p) * (-1 : ℂ) ^ (c + (b : ℤ)) =
          (-1 : ℂ) ^ (u + v + (p + (b : ℤ))) := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; congr 1; simp only [u, v]; ring
      have hPb : P ^ (tri (c + (b : ℤ)) + M t p * (b : ℤ)) =
          q ^ ((n : ℤ) * (tri (c + (b : ℤ)) + M t p * (b : ℤ))) := by
        rw [hP_def, ← zpow_natCast q, ← zpow_mul]
      calc ((-1 : ℂ) ^ ((t : ℤ) + p) *
              q ^ ((n : ℤ) * tri (t : ℤ) + (n : ℤ) * (2 * (n : ℤ) + 1) * tri p +
                ((n : ℤ) + 1) * (t : ℤ) * c)) *
            ((-1 : ℂ) ^ (c + (b : ℤ)) * P ^ (tri (c + (b : ℤ)) + M t p * (b : ℤ)))
          = ((-1 : ℂ) ^ ((t : ℤ) + p) * (-1 : ℂ) ^ (c + (b : ℤ))) *
              (q ^ ((n : ℤ) * tri (t : ℤ) + (n : ℤ) * (2 * (n : ℤ) + 1) * tri p +
                ((n : ℤ) + 1) * (t : ℤ) * c) *
                q ^ ((n : ℤ) * (tri (c + (b : ℤ)) + M t p * (b : ℤ)))) := by rw [hPb]; ring
        _ = _ := by rw [hsign, ← zpow_add₀ hq0, heckeExp_theta_eq n (t : ℤ) p c (b : ℤ)]
    rw [tsum_congr hterm_eq, heckeB]
    have hshift : (∑' k : ℤ,
          if 0 ≤ v + (n : ℤ) * k then (-1 : ℂ) ^ (u + v + k) * q ^ (heckeExp n u v k) else 0) =
        ∑' k : ℤ, if 0 ≤ k then
          (-1 : ℂ) ^ (u + v + (p + k)) * q ^ (heckeExp n u v (p + k)) else 0 := by
      rw [← (Equiv.addLeft p).tsum_eq]
      refine tsum_congr fun k => ?_
      change (if 0 ≤ v + (n : ℤ) * (p + k) then
        (-1 : ℂ) ^ (u + v + (p + k)) * q ^ (heckeExp n u v (p + k)) else 0) = _
      have hiff : 0 ≤ v + (n : ℤ) * (p + k) ↔ 0 ≤ k := by
        have hrew : v + (n : ℤ) * (p + k) = (t : ℤ) + (n : ℤ) * k := by simp only [v]; ring
        rw [hrew]
        constructor
        · intro h; by_contra hk; have : (n : ℤ) * k ≤ -(n : ℤ) := by nlinarith
          omega
        · intro hk; have : 0 ≤ (n : ℤ) * k := mul_nonneg (by omega) hk; omega
      simp only [hiff]
    rw [hshift]
    have hnat_sum : Summable fun b : ℕ =>
        (-1 : ℂ) ^ (u + v + (p + (b : ℤ))) * q ^ (heckeExp n u v (p + (b : ℤ))) :=
      (((summable_thetaQuotTerm hP0 hP1 (M t p) c).comp_injective Int.ofNat_injective).mul_left
        ((-1 : ℂ) ^ ((t : ℤ) + p) * q ^ ((n : ℤ) * tri (t : ℤ) +
          (n : ℤ) * (2 * (n : ℤ) + 1) * tri p + ((n : ℤ) + 1) * (t : ℤ) * c))).congr hterm_eq
    have hhs : HasSum (fun k : ℤ =>
        if 0 ≤ k then (-1 : ℂ) ^ (u + v + (p + k)) * q ^ (heckeExp n u v (p + k)) else 0)
        ((∑' b : ℕ, (-1 : ℂ) ^ (u + v + (p + (b : ℤ))) * q ^ (heckeExp n u v (p + (b : ℤ)))) + 0) :=
      HasSum.of_nat_of_neg_add_one
        (hnat_sum.hasSum.congr_fun fun b => by simp)
        (hasSum_zero.congr_fun fun b => by
          have hneg : ¬ (0 : ℤ) ≤ -((b : ℤ) + 1) := by omega
          simp only [hneg, ↓reduceIte])
    simpa [add_zero] using hhs.tsum_eq.symm
  have hB_sum : Summable fun w : ℤ × ℤ => heckeB n q w.1 w.2 * x ^ w.1 * y ^ w.2 :=
    (hT_sum.comp_injective (finIntIntEquiv hn).symm.injective).congr fun w => by
      dsimp only [Function.comp_apply]; rw [hT_match, Equiv.apply_symm_apply]
  refine ⟨hB_sum, ?_⟩
  rw [heckeG1, Finset.mul_sum]
  have hcancel : ∀ a b : ℂ,
      jTheta (x ^ n / y ^ n) Q * (a * ((jTheta (x ^ n / y ^ n) Q)⁻¹ * b)) = a * b := fun a b => by
    calc jTheta (x ^ n / y ^ n) Q * (a * ((jTheta (x ^ n / y ^ n) Q)⁻¹ * b))
        = (jTheta (x ^ n / y ^ n) Q * (jTheta (x ^ n / y ^ n) Q)⁻¹) * (a * b) := by ring
      _ = a * b := by rw [mul_inv_cancel₀ hjQ, one_mul]
  have hsum_t : (∑ t ∈ Finset.range n,
        jTheta (x ^ n / y ^ n) Q *
          ((-y) ^ t * q ^ (n * (t * (t - 1) / 2)) * jTheta (q ^ ((n + 1) * t) * x) P *
            appellM
              (q ^ ((n : ℤ) * ((n : ℤ) + 1) - (t : ℤ) * (2 * (n : ℤ) + 1)) *
                (y ^ n / x ^ (n + 1))) Q (x ^ n / y ^ n))) =
      ∑ t : Fin n, ∑' p : ℤ, ∑' c : ℤ, T (t, p, c) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [appellM_def, hcancel, ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    set zt : ℂ := q ^ ((n + 1) * t.1) * x
    have hzt0 : zt ≠ 0 := mul_ne_zero (pow_ne_zero _ hq0) hx0
    have hden_eq : Q ^ (p - 1) *
          (q ^ ((n : ℤ) * ((n : ℤ) + 1) - (t.1 : ℤ) * (2 * (n : ℤ) + 1)) *
            (y ^ n / x ^ (n + 1))) * (x ^ n / y ^ n) = P ^ (M t.1 p) * zt⁻¹ := by
      have hxy_cancel : (y ^ n / x ^ (n + 1)) * (x ^ n / y ^ n) = x⁻¹ := by
        rw [pow_succ]; field_simp [hx0, hy0]
      have hq_exp : Q ^ (p - 1) *
            q ^ ((n : ℤ) * ((n : ℤ) + 1) - (t.1 : ℤ) * (2 * (n : ℤ) + 1)) =
          P ^ (M t.1 p) * (q ^ ((n + 1) * t.1))⁻¹ := by
        rw [hQ_def, hP_def, ← zpow_natCast q, ← zpow_mul, ← zpow_natCast q, ← zpow_mul,
          ← zpow_natCast q ((n + 1) * t.1), ← zpow_neg, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
        congr 1; simp only [M]; push_cast; ring
      calc Q ^ (p - 1) *
              (q ^ ((n : ℤ) * ((n : ℤ) + 1) - (t.1 : ℤ) * (2 * (n : ℤ) + 1)) *
                (y ^ n / x ^ (n + 1))) * (x ^ n / y ^ n)
          = (Q ^ (p - 1) * q ^ ((n : ℤ) * ((n : ℤ) + 1) - (t.1 : ℤ) * (2 * (n : ℤ) + 1))) *
              ((y ^ n / x ^ (n + 1)) * (x ^ n / y ^ n)) := by ring
        _ = (P ^ (M t.1 p) * (q ^ ((n + 1) * t.1))⁻¹) * x⁻¹ := by rw [hq_exp, hxy_cancel]
        _ = P ^ (M t.1 p) * zt⁻¹ := by rw [mul_inv, mul_assoc]
    have hden0 : 1 - P ^ (M t.1 p) * zt⁻¹ ≠ 0 := by
      intro h0
      have hzt_eq : zt = P ^ (M t.1 p) := by
        calc zt = (P ^ (M t.1 p) * zt⁻¹) * zt := by rw [(sub_eq_zero.mp h0).symm, one_mul]
          _ = P ^ (M t.1 p) := by field_simp [hzt0]
      have hx_eq : x = q ^ ((n : ℤ) * M t.1 p - (((n + 1) * t.1 : ℕ) : ℤ)) := by
        have h2 : q ^ ((n + 1) * t.1) * x = q ^ ((n : ℤ) * M t.1 p) := by
          rw [hP_def, ← zpow_natCast q n, ← zpow_mul] at hzt_eq
          exact hzt_eq
        have hqn : q ^ ((n + 1) * t.1) ≠ 0 := pow_ne_zero _ hq0
        rw [sub_eq_add_neg, zpow_add₀ hq0, zpow_neg, zpow_natCast, ← h2]
        field_simp [hqn]
      exact hx _ hx_eq
    rw [hden_eq]
    calc (-y) ^ t.1 * q ^ (n * (t.1 * (t.1 - 1) / 2)) * jTheta zt P *
            ((-1 : ℂ) ^ p * Q ^ (tri p) * (x ^ n / y ^ n) ^ p / (1 - P ^ (M t.1 p) * zt⁻¹))
        = (-y) ^ t.1 * q ^ (n * (t.1 * (t.1 - 1) / 2)) *
            ((-1 : ℂ) ^ p * Q ^ (tri p) * (x ^ n / y ^ n) ^ p) *
            (jTheta zt P / (1 - P ^ (M t.1 p) * zt⁻¹)) := by ring
      _ = (-y) ^ t.1 * q ^ (n * (t.1 * (t.1 - 1) / 2)) *
            ((-1 : ℂ) ^ p * Q ^ (tri p) * (x ^ n / y ^ n) ^ p) *
            ∑' c : ℤ, thetaQuotCoeff P (M t.1 p) c * zt ^ c := by
          rw [jTheta_div_one_sub_zpow_mul_inv hP0 hP1 hzt0 (M t.1 p) hden0]
      _ = ∑' c : ℤ, T (t, p, c) := by rw [← tsum_mul_left]
  rw [hsum_t]
  have h1 : (∑ t : Fin n, ∑' p : ℤ, ∑' c : ℤ, T (t, p, c)) = ∑' s : Fin n × ℤ × ℤ, T s := by
    simp_rw [fun t => (hT_sum_pair t).tsum_prod.symm]
    have hprod := hT_sum.tsum_prod
    rw [tsum_fintype (f := fun t : Fin n => ∑' pc : ℤ × ℤ, T (t, pc))] at hprod
    exact hprod.symm
  rw [h1, ← (finIntIntEquiv hn).tsum_eq]
  exact tsum_congr hT_match

private lemma neg_heckeB_shift_eq_heckeA (n : ℕ) (q : ℂ) (u v : ℤ) :
    -heckeB n q (v + (n : ℤ)) (u - (n : ℤ)) = heckeA n q u v := by
  rw [heckeB, heckeA, ← tsum_neg, ← (Equiv.subLeft (1 : ℤ)).tsum_eq]
  refine tsum_congr fun k => ?_
  change -(if 0 ≤ (u - (n : ℤ)) + (n : ℤ) * (1 - k) then
    (-1 : ℂ) ^ (v + (n : ℤ) + (u - (n : ℤ)) + (1 - k)) *
      q ^ (heckeExp n (v + (n : ℤ)) (u - (n : ℤ)) (1 - k)) else 0) = _
  have hcond : (u - (n : ℤ)) + (n : ℤ) * (1 - k) = u - (n : ℤ) * k := by ring
  rw [hcond]
  split_ifs
  · rw [heckeExp_symm]
    have hsign : -((-1 : ℂ) ^ (v + (n : ℤ) + (u - (n : ℤ)) + (1 - k))) =
        (-1 : ℂ) ^ (u + v + k) := by
      have h1 : v + (n : ℤ) + (u - (n : ℤ)) + (1 - k) = (u + v + (-k)) + 1 := by ring
      rw [h1, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0),
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_neg,
        ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      ring
    rw [← neg_mul, hsign]
  · simp

private lemma jTheta_mul_heckeG2_eq {n : ℕ} (hn : 0 < n) {x y q : ℂ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hy : ∀ k : ℤ, y ≠ q ^ k)
    (hxy : ∀ k : ℤ, x ^ n / y ^ n ≠ (q ^ (n * (2 * n + 1))) ^ k) :
    (Summable fun w : ℤ × ℤ => heckeA n q w.1 w.2 * x ^ w.1 * y ^ w.2) ∧
      jTheta (x ^ n / y ^ n) (q ^ (n * (2 * n + 1))) * heckeG1 n y x q (y ^ n / x ^ n) =
        ∑' w : ℤ × ℤ, heckeA n q w.1 w.2 * x ^ w.1 * y ^ w.2 := by
  set Q : ℂ := q ^ (n * (2 * n + 1)) with hQ_def
  have hyx : ∀ k : ℤ, y ^ n / x ^ n ≠ Q ^ k := fun k hk =>
    hxy (-k) (by rw [zpow_neg, ← hk, inv_div])
  obtain ⟨hsumB, hG1⟩ := jTheta_mul_heckeG1_eq hn hq0 hq1 hy0 hx0 hy hyx
  have hinv : jTheta (x ^ n / y ^ n) Q = -(x ^ n / y ^ n) * jTheta (y ^ n / x ^ n) Q := by
    have h1 := jTheta_inv (q := Q) (div_ne_zero (pow_ne_zero n hy0) (pow_ne_zero n hx0))
    rwa [inv_div] at h1
  let σ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun w => (w.2 + (n : ℤ), w.1 - (n : ℤ))
      invFun := fun w => (w.2 + (n : ℤ), w.1 - (n : ℤ))
      left_inv := fun ⟨u, v⟩ => by ext <;> dsimp only <;> ring
      right_inv := fun ⟨u, v⟩ => by ext <;> dsimp only <;> ring }
  have hterm : ∀ w : ℤ × ℤ,
      -(x ^ n / y ^ n) * (heckeB n q (σ w).1 (σ w).2 * y ^ (σ w).1 * x ^ (σ w).2) =
        heckeA n q w.1 w.2 * x ^ w.1 * y ^ w.2 := by
    rintro ⟨u, v⟩
    dsimp only [σ, Equiv.coe_fn_mk]
    have hxn : x ^ n * x ^ (u - (n : ℤ)) = x ^ u := by
      rw [← zpow_natCast x n, ← zpow_add₀ hx0]; congr 1; ring
    have hyn : (y ^ n)⁻¹ * y ^ (v + (n : ℤ)) = y ^ v := by
      rw [← zpow_natCast y n, ← zpow_neg, ← zpow_add₀ hy0]; congr 1; ring
    calc -(x ^ n / y ^ n) * (heckeB n q (v + (n : ℤ)) (u - (n : ℤ)) *
            y ^ (v + (n : ℤ)) * x ^ (u - (n : ℤ)))
        = (-heckeB n q (v + (n : ℤ)) (u - (n : ℤ))) *
            (x ^ n * x ^ (u - (n : ℤ))) * ((y ^ n)⁻¹ * y ^ (v + (n : ℤ))) := by
          rw [div_eq_mul_inv]; ring
      _ = heckeA n q u v * x ^ u * y ^ v := by rw [neg_heckeB_shift_eq_heckeA, hxn, hyn]
  refine ⟨((hsumB.comp_injective σ.injective).mul_left (-(x ^ n / y ^ n))).congr hterm, ?_⟩
  calc jTheta (x ^ n / y ^ n) Q * heckeG1 n y x q (y ^ n / x ^ n)
      = -(x ^ n / y ^ n) * (jTheta (y ^ n / x ^ n) Q * heckeG1 n y x q (y ^ n / x ^ n)) := by
        rw [hinv, mul_assoc]
    _ = -(x ^ n / y ^ n) * ∑' w : ℤ × ℤ, heckeB n q w.1 w.2 * y ^ w.1 * x ^ w.2 := by rw [hG1]
    _ = -(x ^ n / y ^ n) * ∑' w : ℤ × ℤ,
          heckeB n q (σ w).1 (σ w).2 * y ^ (σ w).1 * x ^ (σ w).2 := by
        rw [← σ.tsum_eq (fun w : ℤ × ℤ => heckeB n q w.1 w.2 * y ^ w.1 * x ^ w.2)]
    _ = ∑' w : ℤ × ℤ, -(x ^ n / y ^ n) *
          (heckeB n q (σ w).1 (σ w).2 * y ^ (σ w).1 * x ^ (σ w).2) := by rw [← tsum_mul_left]
    _ = ∑' w : ℤ × ℤ, heckeA n q w.1 w.2 * x ^ w.1 * y ^ w.2 := tsum_congr hterm

/-! ### Step 4: Combining both halves and proving Hickerson–Mortenson's identity -/

private lemma heckeA_add_heckeB {n : ℕ} (hn : 0 < n) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (u v : ℤ) :
    heckeB n q u v + heckeA n q u v =
      ∑' k : ℤ,
        if sgInt (u - (n : ℤ) * k) = sgInt (v + (n : ℤ) * k) then
          (sgInt (u - (n : ℤ) * k) : ℂ) * ((-1 : ℂ) ^ (u + v + k) * q ^ (heckeExp n u v k))
        else 0 := by
  set P : ℂ := q ^ n with hP_def
  have hP0 : P ≠ 0 := pow_ne_zero n hq0
  have hP1 : ‖P‖ < 1 := by rw [hP_def, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 hn.ne'
  let f : ℤ → ℂ := fun k => (-1 : ℂ) ^ (u + v + k) * q ^ (heckeExp n u v k)
  have hf_rew : f = fun k : ℤ => ((-1 : ℂ) ^ (u + v) * q ^ (heckeExp n u v 0)) *
      ((-1 : ℂ) ^ k * P ^ (tri k) * (P ^ (u - v - (n : ℤ))) ^ k) := by
    ext k
    have hPtri : P ^ (tri k) = q ^ ((n : ℤ) * tri k) := by
      rw [hP_def, ← zpow_natCast q n, ← zpow_mul]
    have hPk : (P ^ (u - v - (n : ℤ))) ^ k = q ^ ((n : ℤ) * (u - v - (n : ℤ)) * k) := by
      rw [hP_def, ← zpow_natCast q n, ← zpow_mul, ← zpow_mul, mul_assoc]
    have hq_eq : q ^ (heckeExp n u v k) =
        q ^ (heckeExp n u v 0) * P ^ (tri k) * (P ^ (u - v - (n : ℤ))) ^ k := by
      rw [heckeExp_expand, zpow_add₀ hq0, zpow_add₀ hq0, hPtri, hPk]
    simp only [f]
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hq_eq]
    ring
  have hf_sum : Summable f := by
    rw [hf_rew]
    have h1 : Summable fun k : ℤ => (-1 : ℂ) ^ k * P ^ (tri k) * (P ^ (u - v - (n : ℤ))) ^ k :=
      (summable_norm_tri_int (P ^ (u - v - (n : ℤ))) hP1).of_norm_bounded fun k => by
        rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
          norm_zpow, norm_zpow]
    exact h1.mul_left _
  have hf_zero : (∑' k : ℤ, f k) = 0 := by
    rw [hf_rew, tsum_mul_left, ← jTheta_eq_tsum hP1 (zpow_ne_zero _ hP0),
      jTheta_zpow_eq_zero hP1 hP0 (u - v - (n : ℤ)), mul_zero]
  have hsumB : Summable fun k : ℤ => if 0 ≤ v + (n : ℤ) * k then f k else 0 :=
    hf_sum.norm.of_norm_bounded fun k => by split_ifs <;> simp
  have hsumA : Summable fun k : ℤ => if 0 ≤ u - (n : ℤ) * k then f k else 0 :=
    hf_sum.norm.of_norm_bounded fun k => by split_ifs <;> simp
  have hcomb : heckeB n q u v + heckeA n q u v =
      (∑' k : ℤ, if 0 ≤ v + (n : ℤ) * k then f k else 0) +
        (∑' k : ℤ, if 0 ≤ u - (n : ℤ) * k then f k else 0) - ∑' k : ℤ, f k := by
    rw [hf_zero, sub_zero, heckeB, heckeA]
  rw [hcomb, ← hsumB.tsum_add hsumA, ← (hsumB.add hsumA).tsum_sub hf_sum]
  refine tsum_congr fun k => ?_
  by_cases h1 : 0 ≤ u - (n : ℤ) * k <;> by_cases h2 : 0 ≤ v + (n : ℤ) * k
  · simp only [h1, h2, ↓reduceIte, sgInt_of_nonneg h1, sgInt_of_nonneg h2, Int.cast_one, one_mul, f]
    ring
  · have h2' : v + (n : ℤ) * k < 0 := not_le.mp h2
    simp only [h1, h2, ↓reduceIte, sgInt_of_nonneg h1, sgInt_of_neg h2', show (1 : ℤ) ≠ -1 by omega]
    ring
  · have h1' : u - (n : ℤ) * k < 0 := not_le.mp h1
    simp only [h1, h2, ↓reduceIte, sgInt_of_neg h1', sgInt_of_nonneg h2, show (-1 : ℤ) ≠ 1 by omega]
    ring
  · have h1' : u - (n : ℤ) * k < 0 := not_le.mp h1
    have h2' : v + (n : ℤ) * k < 0 := not_le.mp h2
    simp only [h1, h2, ↓reduceIte, sgInt_of_neg h1', sgInt_of_neg h2', Int.cast_neg,
      Int.cast_one, f]
    ring

private lemma summable_heckeF_term {n : ℕ} (hn : 0 < n) {x y q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    Summable fun p : ℤ × ℤ =>
      if sgInt p.1 = sgInt p.2 then
        (sgInt p.1 : ℂ) * (-1 : ℂ) ^ (p.1 + p.2) * x ^ p.1 * y ^ p.2 *
          q ^ ((n : ℤ) * (p.1 * (p.1 - 1) / 2) + ((n + 1 : ℕ) : ℤ) * p.1 * p.2 +
            (n : ℤ) * (p.2 * (p.2 - 1) / 2))
      else 0 := by
  set P : ℂ := q ^ n with hP_def
  have hP1 : ‖P‖ < 1 := by rw [hP_def, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 hn.ne'
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hdom : Summable fun p : ℤ × ℤ =>
      (‖P‖ ^ (tri p.1) * ‖x‖ ^ p.1) * (‖P‖ ^ (tri p.2) * ‖y‖ ^ p.2) :=
    (summable_norm_tri_int x hP1).mul_of_nonneg (summable_norm_tri_int y hP1)
      (fun _ => mul_nonneg (zpow_nonneg (norm_nonneg P) _) (zpow_nonneg (norm_nonneg x) _))
      (fun _ => mul_nonneg (zpow_nonneg (norm_nonneg P) _) (zpow_nonneg (norm_nonneg y) _))
  refine hdom.of_norm_bounded fun ⟨r, s⟩ => ?_
  split_ifs with hsg
  · have hrs : 0 ≤ r * s := by
      by_cases hr : 0 ≤ r
      · exact mul_nonneg hr (by
          by_contra h; rw [sgInt_of_nonneg hr, sgInt_of_neg (not_le.mp h)] at hsg; omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by
          by_contra h
          rw [sgInt_of_neg (not_le.mp hr), sgInt_of_nonneg (le_of_lt (not_le.mp h))] at hsg
          omega)
    have hsg_norm : ‖(sgInt r : ℂ)‖ = 1 := by rw [sgInt_def]; split_ifs <;> simp
    have hle_exp : (n : ℤ) * tri r + (n : ℤ) * tri s ≤
        (n : ℤ) * tri r + ((n + 1 : ℕ) : ℤ) * r * s + (n : ℤ) * tri s := by
      have : 0 ≤ ((n + 1 : ℕ) : ℤ) * r * s := by
        rw [mul_assoc]; exact mul_nonneg (by positivity) hrs
      linarith
    have hPnorm : ‖P‖ ^ (tri r) * ‖P‖ ^ (tri s) = ‖q‖ ^ ((n : ℤ) * tri r + (n : ℤ) * tri s) := by
      rw [hP_def, norm_pow, ← zpow_natCast ‖q‖ n, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hqpos.ne']
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hsg_norm, one_mul, norm_zpow, norm_neg, norm_one,
      one_zpow, one_mul, norm_zpow, norm_zpow, norm_zpow]
    calc ‖x‖ ^ r * ‖y‖ ^ s *
            ‖q‖ ^ ((n : ℤ) * tri r + ((n + 1 : ℕ) : ℤ) * r * s + (n : ℤ) * tri s)
        ≤ ‖x‖ ^ r * ‖y‖ ^ s * ‖q‖ ^ ((n : ℤ) * tri r + (n : ℤ) * tri s) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ hqpos hq1.le hle_exp)
            (mul_nonneg (zpow_nonneg (norm_nonneg x) r) (zpow_nonneg (norm_nonneg y) s))
      _ = (‖P‖ ^ (tri r) * ‖x‖ ^ r) * (‖P‖ ^ (tri s) * ‖y‖ ^ s) := by rw [← hPnorm]; ring
  · rw [norm_zero]
    exact mul_nonneg
      (mul_nonneg (zpow_nonneg (norm_nonneg P) _) (zpow_nonneg (norm_nonneg x) _))
      (mul_nonneg (zpow_nonneg (norm_nonneg P) _) (zpow_nonneg (norm_nonneg y) _))

/-- Hickerson–Mortenson Hecke-type double-sum identity for all positive integers `n ≥ 1` and
generic nonzero complex numbers `x, y` with `‖q‖ < 1`:
$$f_{n, n+1, n}(x, y, q) = g_{n, n+1, n}(x, y, q, y^n / x^n, x^n / y^n).$$ -/
theorem hickersonMortenson_thm1_6 {n : ℕ} (hn : 0 < n) {x y q : ℂ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) (hy : ∀ k : ℤ, y ≠ q ^ k)
    (hxy : ∀ k : ℤ, x ^ n / y ^ n ≠ (q ^ (n * (2 * n + 1))) ^ k) :
    heckeF n (n + 1) n x y q =
      heckeG n (n + 1) n x y q (y ^ n / x ^ n) (x ^ n / y ^ n) := by
  set Q : ℂ := q ^ (n * (2 * n + 1)) with hQ_def
  have hQ1 : ‖Q‖ < 1 := by
    rw [hQ_def, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by positivity)
  have hjQ : jTheta (x ^ n / y ^ n) Q ≠ 0 := jTheta_ne_zero hQ1 hxy
  obtain ⟨hsumB, hG1⟩ := jTheta_mul_heckeG1_eq hn hq0 hq1 hx0 hy0 hx hxy
  obtain ⟨hsumA, hG2⟩ := jTheta_mul_heckeG2_eq hn hq0 hq1 hx0 hy0 hy hxy
  have hRHS : jTheta (x ^ n / y ^ n) Q * heckeG n (n + 1) n x y q (y ^ n / x ^ n) (x ^ n / y ^ n) =
      ∑' w : ℤ × ℤ, (heckeB n q w.1 w.2 + heckeA n q w.1 w.2) * x ^ w.1 * y ^ w.2 := by
    rw [heckeG_eq_heckeG1_add, mul_add, hG1, hG2, ← hsumB.tsum_add hsumA]
    exact tsum_congr fun _ => by ring
  have hLHS : jTheta (x ^ n / y ^ n) Q * heckeF n (n + 1) n x y q =
      ∑' w : ℤ × ℤ, (heckeB n q w.1 w.2 + heckeA n q w.1 w.2) * x ^ w.1 * y ^ w.2 := by
    have hxy0 : x ^ n / y ^ n ≠ 0 := div_ne_zero (pow_ne_zero n hx0) (pow_ne_zero n hy0)
    have hsumJ : Summable fun k : ℤ => ‖(-1 : ℂ) ^ k * Q ^ (tri k) * (x ^ n / y ^ n) ^ k‖ :=
      (summable_norm_tri_int (x ^ n / y ^ n) hQ1).congr fun k => by
        rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
          norm_zpow, norm_zpow]
    have hsumF := (summable_heckeF_term (x := x) (y := y) hn hq0 hq1).norm
    rw [jTheta_eq_tsum hQ1 hxy0, heckeF_def, tsum_mul_tsum_of_summable_norm hsumJ hsumF]
    let e : (ℤ × ℤ) × ℤ ≃ ℤ × (ℤ × ℤ) :=
      { toFun := fun z => (z.2, (z.1.1 - (n : ℤ) * z.2, z.1.2 + (n : ℤ) * z.2))
        invFun := fun z => ((z.2.1 + (n : ℤ) * z.1, z.2.2 - (n : ℤ) * z.1), z.1)
        left_inv := fun ⟨⟨u, v⟩, k⟩ => by ext <;> dsimp only <;> ring
        right_inv := fun ⟨k, ⟨r, s⟩⟩ => by ext <;> dsimp only <;> ring }
    let G : ℤ × (ℤ × ℤ) → ℂ := fun z =>
      ((-1 : ℂ) ^ z.1 * Q ^ (tri z.1) * (x ^ n / y ^ n) ^ z.1) *
        if sgInt z.2.1 = sgInt z.2.2 then
          (sgInt z.2.1 : ℂ) * (-1 : ℂ) ^ (z.2.1 + z.2.2) * x ^ z.2.1 * y ^ z.2.2 *
            q ^ ((n : ℤ) * tri z.2.1 + ((n + 1 : ℕ) : ℤ) * z.2.1 * z.2.2 + (n : ℤ) * tri z.2.2)
        else 0
    have hprod_sum : Summable G :=
      (hsumJ.mul_of_nonneg hsumF (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded
        fun _ => by rw [norm_mul]
    have he_sum : Summable (fun z => G (e z)) := hprod_sum.comp_injective e.injective
    change (∑' z : ℤ × (ℤ × ℤ), G z) = _
    rw [← e.tsum_eq G, he_sum.tsum_prod]
    refine tsum_congr fun ⟨u, v⟩ => ?_
    rw [heckeA_add_heckeB hn hq0 hq1 u v, ← tsum_mul_right, ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    dsimp only [G, e, Equiv.coe_fn_mk]
    split_ifs
    · have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ ((u - (n : ℤ) * k) + (v + (n : ℤ) * k)) =
          (-1 : ℂ) ^ (u + v + k) := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; congr 1; ring
      have hxy_m : (x ^ n / y ^ n) ^ k * x ^ (u - (n : ℤ) * k) * y ^ (v + (n : ℤ) * k) =
          x ^ u * y ^ v := by
        rw [div_zpow, ← zpow_natCast x n, ← zpow_natCast y n, ← zpow_mul, ← zpow_mul,
          div_eq_mul_inv, ← zpow_neg]
        calc x ^ ((n : ℤ) * k) * y ^ (-((n : ℤ) * k)) * x ^ (u - (n : ℤ) * k) *
              y ^ (v + (n : ℤ) * k)
            = (x ^ ((n : ℤ) * k) * x ^ (u - (n : ℤ) * k)) *
              (y ^ (-((n : ℤ) * k)) * y ^ (v + (n : ℤ) * k)) := by ring
          _ = x ^ u * y ^ v := by rw [← zpow_add₀ hx0, ← zpow_add₀ hy0]; congr 2 <;> ring
      have hq_m : Q ^ (tri k) *
            q ^ ((n : ℤ) * tri (u - (n : ℤ) * k) +
              ((n + 1 : ℕ) : ℤ) * (u - (n : ℤ) * k) * (v + (n : ℤ) * k) +
              (n : ℤ) * tri (v + (n : ℤ) * k)) =
          q ^ (heckeExp n u v k) := by
        rw [hQ_def, ← zpow_natCast q, ← zpow_mul, ← zpow_add₀ hq0]
        congr 1; unfold heckeExp; push_cast; ring
      calc (-1 : ℂ) ^ k * Q ^ (tri k) * (x ^ n / y ^ n) ^ k *
              ((sgInt (u - (n : ℤ) * k) : ℂ) *
                (-1 : ℂ) ^ ((u - (n : ℤ) * k) + (v + (n : ℤ) * k)) *
                x ^ (u - (n : ℤ) * k) * y ^ (v + (n : ℤ) * k) *
                q ^ ((n : ℤ) * tri (u - (n : ℤ) * k) +
                  ((n + 1 : ℕ) : ℤ) * (u - (n : ℤ) * k) * (v + (n : ℤ) * k) +
                  (n : ℤ) * tri (v + (n : ℤ) * k)))
          = (sgInt (u - (n : ℤ) * k) : ℂ) *
              ((-1 : ℂ) ^ k * (-1 : ℂ) ^ ((u - (n : ℤ) * k) + (v + (n : ℤ) * k))) *
              (Q ^ (tri k) *
                q ^ ((n : ℤ) * tri (u - (n : ℤ) * k) +
                  ((n + 1 : ℕ) : ℤ) * (u - (n : ℤ) * k) * (v + (n : ℤ) * k) +
                  (n : ℤ) * tri (v + (n : ℤ) * k))) *
              ((x ^ n / y ^ n) ^ k * x ^ (u - (n : ℤ) * k) * y ^ (v + (n : ℤ) * k)) := by ring
        _ = (sgInt (u - (n : ℤ) * k) : ℂ) * ((-1 : ℂ) ^ (u + v + k) * q ^ (heckeExp n u v k)) *
              x ^ u * y ^ v := by rw [hsign, hq_m, hxy_m]; ring
    · simp
  exact mul_left_cancel₀ hjQ (hLHS.trans hRHS.symm)

/-! ### Counterexample refuting the literal typo `z₁ = y^n / x^2` -/

private lemma dvd_mul_two_pow_iff {p : ℕ} (hp : p = 3 ∨ p = 5) (a k : ℕ) :
    p ∣ a * 2 ^ k ↔ p ∣ a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    have h2 : ∀ m : ℕ, p ∣ m * 2 ↔ p ∣ m := fun m => by rcases hp with rfl | rfl <;> omega
    exact (h2 _).trans ih

private lemma nat_div_ne_inv_two_pow_zpow {p a b m : ℕ} (hp : p = 3 ∨ p = 5) (hb : b ≠ 0)
    (hdvd : (p ∣ a ∧ ¬ p ∣ b) ∨ (¬ p ∣ a ∧ p ∣ b)) (k : ℤ) :
    ((a : ℂ) / (b : ℂ)) ≠ (1 / ((2 ^ m : ℕ) : ℂ)) ^ k := by
  intro heq
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have h2m : ((2 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero m (by decide))
  have hcontra : ∀ d : ℕ, (a * 2 ^ d = b ∨ a = b * 2 ^ d) → False := by
    rintro d (h | h)
    · have hiff : p ∣ b ↔ p ∣ a := by rw [← h, dvd_mul_two_pow_iff hp]
      rcases hdvd with ⟨ha, hnb⟩ | ⟨hna, hb'⟩
      · exact hnb (hiff.mpr ha)
      · exact hna (hiff.mp hb')
    · have hiff : p ∣ a ↔ p ∣ b := by rw [h, dvd_mul_two_pow_iff hp]
      rcases hdvd with ⟨ha, hnb⟩ | ⟨hna, hb'⟩
      · exact hnb (hiff.mp ha)
      · exact hna (hiff.mpr hb')
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    rw [zpow_natCast, one_div, inv_pow, div_eq_iff hbC] at heq
    have hC : (a : ℂ) * ((2 ^ (m * k) : ℕ) : ℂ) = (b : ℂ) := by
      have hpow : (((2 ^ m : ℕ) : ℂ) ^ k) = ((2 ^ (m * k) : ℕ) : ℂ) := by rw [pow_mul]; norm_cast
      rw [← hpow, heq]
      field_simp [pow_ne_zero k h2m]
    exact hcontra (m * k) (Or.inl (by exact_mod_cast hC))
  · have hkn : 0 ≤ -k := by omega
    lift -k to ℕ using hkn with d hd
    have hk_eq : k = -(d : ℤ) := by omega
    rw [hk_eq, zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv, div_eq_iff hbC] at heq
    have hC : (a : ℂ) = (b : ℂ) * ((2 ^ (m * d) : ℕ) : ℂ) := by
      have hpow : (((2 ^ m : ℕ) : ℂ) ^ d) = ((2 ^ (m * d) : ℕ) : ℂ) := by rw [pow_mul]; norm_cast
      rw [hpow, mul_comm] at heq; exact heq
    exact hcontra (m * d) (Or.inr (by exact_mod_cast hC))

/-- Counterexample at `n = 1` refuting the literal statement of the Hickerson–Mortenson
double-sum identity with `z₁ = y ^ n / x ^ 2` instead of `z₁ = y ^ n / x ^ n`. -/
theorem hickersonMortenson_thm1_6_literal_counterexample :
    ∃ x y q : ℂ, q ≠ 0 ∧ ‖q‖ < 1 ∧ x ≠ 0 ∧ y ≠ 0 ∧
      (∀ k : ℤ, x ≠ q ^ k) ∧ (∀ k : ℤ, y ≠ q ^ k) ∧
      (∀ k : ℤ, x * y ≠ q ^ k) ∧
      (∀ k : ℤ, x / y ≠ (q ^ 3) ^ k) ∧ (∀ k : ℤ, y / x ^ 2 ≠ (q ^ 3) ^ k) ∧
      heckeF 1 2 1 x y q ≠ heckeG 1 2 1 x y q (y ^ 1 / x ^ 2) (x ^ 1 / y ^ 1) := by
  set x : ℂ := 1 / 3; set y : ℂ := 1 / 5; set q : ℂ := 1 / 4; set Q : ℂ := q ^ 3
  have hq0 : q ≠ 0 := by norm_num [q]
  have hq1 : ‖q‖ < 1 := by norm_num [q]
  have hx0 : x ≠ 0 := by norm_num [x]
  have hy0 : y ≠ 0 := by norm_num [y]
  have hQ0 : Q ≠ 0 := by norm_num [Q, q]
  have hQ1 : ‖Q‖ < 1 := by norm_num [Q, q]
  have hne : ∀ (p a b m : ℕ) (z r : ℂ), (p = 3 ∨ p = 5) → b ≠ 0 →
      ((p ∣ a ∧ ¬ p ∣ b) ∨ (¬ p ∣ a ∧ p ∣ b)) → z = (a : ℂ) / (b : ℂ) →
      r = 1 / ((2 ^ m : ℕ) : ℂ) → ∀ k : ℤ, z ≠ r ^ k := fun p a b m z r hp hb hd hz hr k => by
    rw [hz, hr]; exact nat_div_ne_inv_two_pow_zpow hp hb hd k
  have hq_eq : q = 1 / ((2 ^ 2 : ℕ) : ℂ) := by norm_num [q]
  have hQ_eq : Q = 1 / ((2 ^ 6 : ℕ) : ℂ) := by norm_num [Q, q]
  have hx_np : ∀ k : ℤ, x ≠ q ^ k := hne 3 1 3 2 x q (Or.inl rfl) (by decide)
    (Or.inr ⟨by decide, by decide⟩) (by norm_num [x]) hq_eq
  have hy_np : ∀ k : ℤ, y ≠ q ^ k := hne 5 1 5 2 y q (Or.inr rfl) (by decide)
    (Or.inr ⟨by decide, by decide⟩) (by norm_num [y]) hq_eq
  have hxy_mul_np : ∀ k : ℤ, x * y ≠ q ^ k := hne 3 1 15 2 (x * y) q (Or.inl rfl) (by decide)
    (Or.inr ⟨by decide, by decide⟩) (by norm_num [x, y]) hq_eq
  have hxy_div_np : ∀ k : ℤ, x / y ≠ Q ^ k := hne 3 5 3 6 (x / y) Q (Or.inl rfl) (by decide)
    (Or.inr ⟨by decide, by decide⟩) (by norm_num [x, y]) hQ_eq
  have hyx2_np : ∀ k : ℤ, y / x ^ 2 ≠ Q ^ k := hne 3 9 5 6 (y / x ^ 2) Q (Or.inl rfl) (by decide)
    (Or.inl ⟨by decide, by decide⟩) (by norm_num [x, y]) hQ_eq
  refine ⟨x, y, q, hq0, hq1, hx0, hy0, hx_np, hy_np, hxy_mul_np, hxy_div_np, hyx2_np, ?_⟩
  have htrue := hickersonMortenson_thm1_6 (n := 1) (by omega) hq0 hq1 hx0 hy0 hx_np hy_np
    (by simpa [Q] using hxy_div_np)
  change heckeF 1 2 1 x y q = heckeG 1 2 1 x y q (y ^ 1 / x ^ 1) (x ^ 1 / y ^ 1) at htrue
  rw [htrue]
  intro heq
  have hdiff_zero :
      heckeG 1 2 1 x y q (y ^ 1 / x ^ 2) (x ^ 1 / y ^ 1) -
        heckeG 1 2 1 x y q (y ^ 1 / x ^ 1) (x ^ 1 / y ^ 1) = 0 :=
    sub_eq_zero.mpr heq.symm
  set X : ℂ := q ^ 2 * (x / y ^ 2); set z₀ : ℂ := y / x; set z₁ : ℂ := y / x ^ 2
  have hdiff_eq :
      heckeG 1 2 1 x y q (y ^ 1 / x ^ 2) (x ^ 1 / y ^ 1) -
        heckeG 1 2 1 x y q (y ^ 1 / x ^ 1) (x ^ 1 / y ^ 1) =
      jTheta y q * (appellM X Q z₁ - appellM X Q z₀) := by
    rw [heckeG_eq_heckeG1_add 1 x y q (y ^ 1 / x ^ 2) (x ^ 1 / y ^ 1),
      heckeG_eq_heckeG1_add 1 x y q (y ^ 1 / x ^ 1) (x ^ 1 / y ^ 1)]
    have h1 : heckeG1 1 y x q (y ^ 1 / x ^ 2) - heckeG1 1 y x q (y ^ 1 / x ^ 1) =
        jTheta y q * (appellM X Q z₁ - appellM X Q z₀) := by
      simp only [heckeG1, Finset.sum_range_one, pow_zero, mul_zero, one_mul, pow_one,
        Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero, X, z₀, z₁, Q]
      norm_num; ring
    linear_combination h1
  have hX0 : X ≠ 0 := by norm_num [X, q, x, y]
  have hz₀0 : z₀ ≠ 0 := by norm_num [z₀, x, y]
  have hz₁0 : z₁ ≠ 0 := by norm_num [z₁, x, y]
  have hjy : jTheta y q ≠ 0 := jTheta_ne_zero hq1 hy_np
  have hjz₀ : jTheta z₀ Q ≠ 0 := jTheta_ne_zero hQ1 <| hne 3 3 5 6 z₀ Q (Or.inl rfl) (by decide)
    (Or.inl ⟨by decide, by decide⟩) (by norm_num [z₀, x, y]) hQ_eq
  have hjz₁ : jTheta z₁ Q ≠ 0 := jTheta_ne_zero hQ1 hyx2_np
  have hjXz₀ : jTheta (X * z₀) Q ≠ 0 := jTheta_ne_zero hQ1 <| hne 5 5 16 6 (X * z₀) Q
    (Or.inr rfl) (by decide) (Or.inl ⟨by decide, by decide⟩) (by norm_num [X, z₀, q, x, y]) hQ_eq
  have hjXz₁ : jTheta (X * z₁) Q ≠ 0 := jTheta_ne_zero hQ1 <| hne 3 15 16 6 (X * z₁) Q
    (Or.inl rfl) (by decide) (Or.inl ⟨by decide, by decide⟩) (by norm_num [X, z₁, q, x, y]) hQ_eq
  have hjratio : jTheta (z₁ / z₀) Q ≠ 0 := jTheta_ne_zero hQ1 <| hne 3 3 1 6 (z₁ / z₀) Q
    (Or.inl rfl) (by decide) (Or.inl ⟨by decide, by decide⟩) (by norm_num [z₁, z₀, x, y]) hQ_eq
  have hjprod : jTheta (X * z₀ * z₁) Q ≠ 0 := jTheta_ne_zero hQ1 <| hne 3 9 16 6 (X * z₀ * z₁) Q
    (Or.inl rfl) (by decide) (Or.inl ⟨by decide, by decide⟩)
    (by norm_num [X, z₀, z₁, q, x, y]) hQ_eq
  rw [hdiff_eq, appellM_sub hQ1 hQ0 hX0 hz₀0 hz₁0 hjz₀ hjz₁ hjXz₀ hjXz₁] at hdiff_zero
  exact mul_ne_zero hjy
    (div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hz₀0
        (pow_ne_zero 3 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ1 hQ1))) hjratio) hjprod)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hjz₀ hjz₁) hjXz₀) hjXz₁)) hdiff_zero

end

end Papers.arxiv_2012_06676
