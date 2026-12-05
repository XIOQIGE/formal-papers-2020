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

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bradley–Thrush Theorem 7.5

This module proves Bradley–Thrush's bilateral Lambert-to-theta expansion identity cited in Frank
Garvan's paper *"A new approach to the Dyson rank conjectures"* (`arXiv:2012.06676`, Theorem
`thm:jbt`, Eq. `(eq:genjbtid)`), together with absolute summability of both sides. All proofs use
standard Lean axioms only.

## Main results

* `summable_bradleyThrush_lhs`: summability of the bilateral Lambert series on the left-hand side.
* `summable_bradleyThrush_rhs_inner`: summability of the inner theta sum for each Laurent index.
* `summable_bradleyThrush_rhs`: summability of the outer Laurent series on the right-hand side.
* `bradleyThrush_thm7_5`: Bradley–Thrush Theorem 7.5 (Eq. `(eq:genjbtid)`).
-/

namespace Papers.arxiv_2012_06676

open Complex Filter MeasureTheory Metric Set Topology

public section

/-! ### Elementary summability and algebraic helpers -/

private lemma neg_one_zpow_sub (a b : ℤ) : (-1 : ℂ) ^ (a - b) = (-1 : ℂ) ^ (a + b) := by
  have h : (-1 : ℂ) ^ (a + b) = (-1 : ℂ) ^ (a - b) * ((-1 : ℂ) ^ (2 : ℤ)) ^ b := by
    rw [← zpow_mul, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; congr 1; ring
  have hsq : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
  rw [h, hsq, one_zpow, mul_one]

private lemma neg_one_zpow_neg (a : ℤ) : (-1 : ℂ) ^ (-a) = (-1 : ℂ) ^ a := by
  simpa using neg_one_zpow_sub 0 a

private lemma zpow_kmul_nonneg {q : ℂ} {k : ℕ} {r : ℤ} (hq1 : ‖q‖ < 1) (hr : 0 ≤ r) :
    ‖q‖ ^ ((k : ℤ) * r) ≤ 1 := by
  have hexp : (k : ℤ) * r = ((k * r.toNat : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Int.toNat_of_nonneg hr]
  rw [hexp, zpow_natCast]
  exact pow_le_one₀ (norm_nonneg q) hq1.le

private lemma zpow_kmul_neg {q : ℂ} {k : ℕ} {r : ℤ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hk : 0 < k)
    (hr : r < 0) : (‖q‖ ^ ((k : ℤ) * r))⁻¹ ≤ ‖q‖ := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hexp : (k : ℤ) * r = -((k * (-r).toNat : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega : 0 ≤ -r)]; ring
  rw [hexp, zpow_neg, zpow_natCast, inv_inv]
  have hpos : 1 ≤ k * (-r).toNat := Nat.mul_pos hk (by omega)
  exact (pow_le_pow_of_le_one hqpos.le hq1.le hpos).trans (pow_one _).le

private lemma tsum_int_ite_nonneg {E : Type*} [AddCommMonoid E] [TopologicalSpace E] (f : ℤ → E) :
    (∑' t : ℤ, if 0 ≤ t then f t else 0) = ∑' n : ℕ, f (n : ℤ) := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun n : Function.support (fun n : ℕ => f n) => (n.1 : ℤ))
    (fun a b h => Subtype.ext (Int.ofNat.inj h)) ?_ ?_
  · intro t ht
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at ht
    exact ⟨⟨t.toNat, by simpa [Int.toNat_of_nonneg ht.1] using ht.2⟩, Int.toNat_of_nonneg ht.1⟩
  · intro n; simp

private lemma tsum_int_ite_neg {E : Type*} [AddCommMonoid E] [TopologicalSpace E] (f : ℤ → E) :
    (∑' t : ℤ, if t < 0 then f t else 0) = ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
  refine tsum_eq_tsum_of_ne_zero_bij
    (fun n : Function.support (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) => -((n.1 + 1 : ℕ) : ℤ))
    (fun _ _ h => Subtype.ext (Nat.succ.inj (Int.ofNat.inj (neg_inj.mp h)))) ?_ ?_
  · intro t ht
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at ht
    have htlt : t < 0 := ht.1
    have heq : -(((-t - 1).toNat + 1 : ℕ) : ℤ) = t := by omega
    exact ⟨⟨(-t - 1).toNat, by rw [Function.mem_support, heq]; exact ht.2⟩, heq⟩
  · intro n
    have hlt : -((n.1 + 1 : ℕ) : ℤ) < 0 := by omega
    exact ite_eq_left_iff.mpr fun h => absurd hlt h

private lemma summable_norm_tri_nat {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) :
    Summable fun n : ℕ => a ^ (n * (n - 1) / 2) * b ^ n := by
  have htend : Tendsto (fun k : ℕ => a ^ k * b) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).mul_const b
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)).imp
    fun K hK => hK K le_rfl
  have hKb : a ^ K * b ≤ 1 / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg ha0 K) hb0)] at hK
    exact hK.le
  rw [← summable_nat_add_iff (2 * K + 1)]
  refine ((summable_geometric_of_lt_one (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
    (add_left_injective (2 * K + 1))).of_nonneg_of_le
    (fun _ => mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hb0 _)) fun n => ?_
  dsimp only [Function.comp_apply]
  set m : ℕ := n + (2 * K + 1)
  have hle : K * m ≤ m * (m - 1) / 2 := by
    have h1 : 2 * (K * m) ≤ m * (m - 1) := by
      calc 2 * (K * m) = m * (2 * K) := by ring
        _ ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
    omega
  calc a ^ (m * (m - 1) / 2) * b ^ m
      ≤ a ^ (K * m) * b ^ m :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha0 ha1.le hle) (pow_nonneg hb0 m)
    _ = (a ^ K * b) ^ m := by rw [pow_mul, mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (mul_nonneg (pow_nonneg ha0 K) hb0) hKb m

private lemma summable_norm_tri_int_real {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) :
    Summable fun r : ℤ => a ^ (r * (r - 1) / 2) * b ^ r := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine (summable_norm_tri_nat ha0 ha1 hb0).congr fun n => ?_
    have heq : ((n : ℤ) * ((n : ℤ) - 1) / 2) = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
      cases n with
      | zero => simp
      | succ m =>
        rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, Nat.add_sub_cancel]; norm_cast
    rw [heq, zpow_natCast, zpow_natCast]
  · refine (summable_norm_tri_nat ha0 ha1 (inv_nonneg.mpr hb0)).of_nonneg_of_le
      (fun n => mul_nonneg (zpow_nonneg ha0 _) (zpow_nonneg hb0 _)) fun n => ?_
    have heq : (-(n : ℤ)) * (-(n : ℤ) - 1) / 2 = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
      rw [show (-(n : ℤ)) * (-(n : ℤ) - 1) = ((n * (n + 1) : ℕ) : ℤ) by push_cast; ring]; norm_cast
    rw [heq, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one ha0 ha1.le (Nat.div_le_div_right (Nat.mul_le_mul_left n (by omega))))
      (pow_nonneg (inv_nonneg.mpr hb0) n)

private lemma summable_norm_tri_plus_int_real {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) :
    Summable fun r : ℤ => a ^ (r * (r + 1) / 2) * b ^ r := by
  have h := (Equiv.neg ℤ).summable_iff.mpr (summable_norm_tri_int_real ha0 ha1 (inv_nonneg.mpr hb0))
  refine h.congr fun r => ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  rw [show (-r) * (-r - 1) = r * (r + 1) by ring, inv_zpow, zpow_neg, inv_inv]

private lemma exists_bound_one_sub_mul_zpow_on_annulus {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ R : ℕ, ∀ r : ℤ, r ∉ Finset.Icc (-(R : ℤ)) (R : ℤ) → ∀ w : ℂ, δ₁ ≤ ‖w‖ → ‖w‖ ≤ δ₂ →
      (1 / 2 : ℝ) ≤ ‖1 - w * q ^ r‖ := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have htend_pos : Tendsto (fun n : ℕ => ‖q‖ ^ n * max δ₂ 0) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hqpos.le hq).mul_const (max δ₂ 0)
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp htend_pos (1 / 2) (by norm_num)
  have htend_neg : Tendsto (fun n : ℕ => ‖q‖ ^ n * (2 * δ₁⁻¹)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hqpos.le hq).mul_const (2 * δ₁⁻¹)
  obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp htend_neg 1 zero_lt_one
  refine ⟨max R₁ R₂, fun r hr w hw_lo hw_hi => ?_⟩
  simp only [Finset.mem_Icc, not_and_or, not_le] at hr
  rcases hr with hr_lt | hr_gt
  · let n : ℕ := (-r).toNat
    have hn : -(n : ℤ) = r := by omega
    have hlt := hR₂ n (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have hqn : 0 < ‖q‖ ^ n := pow_pos hqpos n
    have h3 : 2 * ‖q‖ ^ n ≤ δ₁ := by
      have := mul_le_mul_of_nonneg_right hlt.le hδ₁.le
      rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hδ₁.ne', mul_one, one_mul] at this
      linarith
    have h2 : 2 ≤ ‖w * q ^ r‖ := by
      rw [← hn, norm_mul, norm_zpow, zpow_neg, zpow_natCast]
      calc (2 : ℝ) = (2 * ‖q‖ ^ n) * (‖q‖ ^ n)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hqn.ne', mul_one]
        _ ≤ ‖w‖ * (‖q‖ ^ n)⁻¹ := mul_le_mul_of_nonneg_right (h3.trans hw_lo) (inv_nonneg.mpr hqn.le)
    have htri : ‖w * q ^ r‖ - ‖(1 : ℂ)‖ ≤ ‖1 - w * q ^ r‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le (w * q ^ r) (1 : ℂ)
    rw [norm_one] at htri; linarith
  · let n : ℕ := r.toNat
    have hn : (n : ℤ) = r := by omega
    have hlt := hR₁ n (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have hhalf : ‖w * q ^ r‖ ≤ 1 / 2 := by
      rw [← hn, norm_mul, norm_zpow, zpow_natCast, mul_comm]
      exact (mul_le_mul_of_nonneg_left (hw_hi.trans (le_max_left _ _)) (by positivity)).trans hlt.le
    have htri : ‖(1 : ℂ)‖ - ‖w * q ^ r‖ ≤ ‖1 - w * q ^ r‖ := norm_sub_norm_le (1 : ℂ) _
    rw [norm_one] at htri; linarith

/-- Summability of the bilateral Lambert series on the left-hand side of Bradley–Thrush
Theorem 7.5. -/
theorem summable_bradleyThrush_lhs {p q x y : ℂ} {k : ℕ}
    (hq0 : q ≠ 0) (hp1 : ‖p‖ < 1) (hq1 : ‖q‖ < 1) (hk : 0 < k)
    (hy : ∀ n : ℤ, 1 - y * q ^ ((k : ℤ) * n) ≠ 0) :
    Summable fun n : ℤ =>
      (-1 : ℂ) ^ n * p ^ (n * (n + 1) / 2) * x ^ n / (1 - y * q ^ ((k : ℤ) * n)) := by
  have hqk0 : q ^ k ≠ 0 := pow_ne_zero k hq0
  have hqk1 : ‖q ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 hk.ne'
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ n : ℤ, c ≤ ‖1 - y * q ^ ((k : ℤ) * n)‖ := by
    by_cases hy0 : y = 0
    · exact ⟨1, zero_lt_one, fun n => by simp [hy0]⟩
    · obtain ⟨R, hR⟩ := exists_bound_one_sub_mul_zpow_on_annulus hqk1 hqk0
        (norm_pos_iff.mpr hy0) (δ₂ := ‖y‖)
      let S : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
      have hS : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      let m : ℝ := S.inf' hS (fun n => ‖1 - y * q ^ ((k : ℤ) * n)‖)
      have hm : 0 < m := (Finset.lt_inf'_iff hS).mpr fun n _ => norm_pos_iff.mpr (hy n)
      refine ⟨min (1 / 2) m, lt_min (by norm_num) hm, fun n => ?_⟩
      by_cases hn : n ∈ S
      · exact le_trans (min_le_right _ _) (Finset.inf'_le _ hn)
      · have hpow : q ^ ((k : ℤ) * n) = (q ^ k) ^ n := by rw [← zpow_natCast, ← zpow_mul]
        rw [hpow]
        exact le_trans (min_le_left _ _) (hR n hn y le_rfl le_rfl)
  have hsum := (summable_norm_tri_plus_int_real (norm_nonneg p) hp1 (norm_nonneg x)).mul_left c⁻¹
  refine Summable.of_norm_bounded (g := fun n : ℤ => c⁻¹ * (‖p‖ ^ (n * (n + 1) / 2) * ‖x‖ ^ n))
    hsum fun n => ?_
  rw [norm_div, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    norm_zpow, norm_zpow, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hc0 (hc n))
    (mul_nonneg (zpow_nonneg (norm_nonneg p) _) (zpow_nonneg (norm_nonneg x) _))

/-! ### Holomorphic extension of the left-hand side on `ℂ \ {0}` -/

private noncomputable def btJThetaQuot (q w : ℂ) : ℂ :=
  TauCeti.qPochhammerInf q q *
    ((∏' n : ℕ, (1 - q ^ (n + 1) * w)) * ∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹))

private lemma one_sub_mul_btJThetaQuot {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) :
    (1 - w) * btJThetaQuot q w = jTheta w q := by
  rw [btJThetaQuot, jTheta_def, TauCeti.qTheta_eq_mul_tprod_mul_tprod hq w]; ring

private lemma differentiableOn_btJThetaQuot {q : ℂ} (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (btJThetaQuot q) {0}ᶜ :=
  (differentiableOn_const _).mul
    ((TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_compl_singleton
      (differentiableOn_const q) (fun _ _ => hq) differentiableOn_id).mul
      (TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_compl_singleton
        (differentiableOn_const q) (fun _ _ => hq) (differentiableOn_id.inv fun _ hx => hx)))

private noncomputable def btTerm (p q x : ℂ) (k : ℕ) (y : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ (n + (k : ℤ) * n) * p ^ (n * (n + 1) / 2) *
    q ^ (((k : ℤ) * n) * ((k : ℤ) * n - 1) / 2) * x ^ n * y ^ ((k : ℤ) * n) *
    btJThetaQuot q (y * q ^ ((k : ℤ) * n))

private lemma btTerm_eq_mul_div {p q x y : ℂ} {k : ℕ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hy0 : y ≠ 0)
    (n : ℤ) (hden : 1 - y * q ^ ((k : ℤ) * n) ≠ 0) :
    btTerm p q x k y n =
      jTheta y q * ((-1 : ℂ) ^ n * p ^ (n * (n + 1) / 2) * x ^ n /
        (1 - y * q ^ ((k : ℤ) * n))) := by
  rw [mul_div_assoc', eq_div_iff hden, btTerm]
  have hmul :
      (-1 : ℂ) ^ (n + (k : ℤ) * n) * p ^ (n * (n + 1) / 2) *
          q ^ (((k : ℤ) * n) * ((k : ℤ) * n - 1) / 2) * x ^ n * y ^ ((k : ℤ) * n) *
          btJThetaQuot q (y * q ^ ((k : ℤ) * n)) * (1 - y * q ^ ((k : ℤ) * n)) =
        (-1 : ℂ) ^ (n + (k : ℤ) * n) * p ^ (n * (n + 1) / 2) *
          q ^ (((k : ℤ) * n) * ((k : ℤ) * n - 1) / 2) * x ^ n * y ^ ((k : ℤ) * n) *
          jTheta (q ^ ((k : ℤ) * n) * y) q := by
    rw [← mul_comm y, ← one_sub_mul_btJThetaQuot hq (y * q ^ ((k : ℤ) * n))]; ring
  rw [hmul, jTheta_zpow_mul hq hq0 hy0 ((k : ℤ) * n)]
  have hsign : (-1 : ℂ) ^ (n + (k : ℤ) * n) * (-1 : ℂ) ^ ((k : ℤ) * n) = (-1 : ℂ) ^ n := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      show n + (k : ℤ) * n + (k : ℤ) * n = n + 2 * ((k : ℤ) * n) by ring,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num
  have hqpow :
      q ^ (((k : ℤ) * n) * ((k : ℤ) * n - 1) / 2) *
          q ^ (-(((k : ℤ) * n) * ((k : ℤ) * n - 1) / 2)) = 1 := by
    rw [← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
  have hypow : y ^ ((k : ℤ) * n) * y ^ (-((k : ℤ) * n)) = 1 := by
    rw [← zpow_add₀ hy0, add_neg_cancel, zpow_zero]
  have hne : (-1 : ℂ) ^ n ≠ 0 := zpow_ne_zero n (by norm_num)
  calc _ = ((-1 : ℂ) ^ (n + (k : ℤ) * n) * (-1 : ℂ) ^ ((k : ℤ) * n)) *
        (q ^ (((k : ℤ) * n) * ((k : ℤ) * n - 1) / 2) *
          q ^ (-(((k : ℤ) * n) * ((k : ℤ) * n - 1) / 2))) *
        (y ^ ((k : ℤ) * n) * y ^ (-((k : ℤ) * n))) *
        (jTheta y q * ((-1 : ℂ) ^ n * p ^ (n * (n + 1) / 2) * x ^ n) / (-1 : ℂ) ^ n) := by
          field_simp [hne]
    _ = _ := by rw [hsign, hqpow, hypow, mul_one, mul_one]; field_simp [hne]

private noncomputable def btSum (p q x : ℂ) (k : ℕ) (y : ℂ) : ℂ :=
  ∑' n : ℤ, btTerm p q x k y n

private lemma btSum_eq_lhs {p q x y : ℂ} {k : ℕ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hy0 : y ≠ 0)
    (hy : ∀ n : ℤ, 1 - y * q ^ ((k : ℤ) * n) ≠ 0) :
    btSum p q x k y =
      jTheta y q * (∑' n : ℤ, (-1 : ℂ) ^ n * p ^ (n * (n + 1) / 2) * x ^ n /
        (1 - y * q ^ ((k : ℤ) * n))) := by
  rw [btSum, ← tsum_mul_left]
  exact tsum_congr fun n => btTerm_eq_mul_div hq hq0 hy0 n (hy n)

private lemma differentiableOn_btTerm {p q x : ℂ} {k : ℕ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℤ) :
    DifferentiableOn ℂ (fun y => btTerm p q x k y n) {0}ᶜ :=
  ((differentiableOn_const _).mul (differentiableOn_id.zpow (Or.inl fun _ hy => hy))).mul
    ((differentiableOn_btJThetaQuot hq).comp (differentiableOn_id.mul_const _)
      (fun _ (hy : _ ≠ 0) => mul_ne_zero hy (zpow_ne_zero _ hq0)))

private lemma differentiableOn_btSum {p q x : ℂ} {k : ℕ} (hp1 : ‖p‖ < 1) (hq1 : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hk : 0 < k) :
    DifferentiableOn ℂ (btSum p q x k) {0}ᶜ := by
  intro y₀ hy₀
  have hypos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  set δ : ℝ := ‖y₀‖ / 2 with hδ_def
  have hδ : 0 < δ := half_pos hypos
  have hK_sub : Metric.closedBall y₀ δ ⊆ {0}ᶜ := by
    intro w hw hw0; subst hw0
    rw [Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg] at hw; linarith [hδ_def]
  have hK_norm : ∀ w ∈ Metric.closedBall y₀ δ, δ ≤ ‖w‖ ∧ ‖w‖ ≤ 3 * δ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have h1 := norm_sub_norm_le y₀ w; rw [norm_sub_rev] at h1
    have h2 := norm_sub_norm_le w y₀
    constructor <;> linarith [hδ_def]
  have hj_diff : DifferentiableOn ℂ (fun w => jTheta w q) {0}ᶜ :=
    ((differentiableOn_const _).mul (TauCeti.differentiableOn_qTheta hq1)).congr
      fun w _ => jTheta_def w q
  obtain ⟨Cj, hCj⟩ := (isCompact_closedBall y₀ δ).exists_bound_of_continuousOn
    (hj_diff.continuousOn.mono hK_sub)
  let C : ℝ := max Cj 0
  have hqk0 : q ^ k ≠ 0 := pow_ne_zero k hq0
  have hqk1 : ‖q ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 hk.ne'
  obtain ⟨R, hR⟩ := exists_bound_one_sub_mul_zpow_on_annulus hqk1 hqk0 hδ (δ₂ := 3 * δ)
  let S : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hM : ∀ n : ℤ, ∃ M : ℝ, ∀ w ∈ Metric.closedBall y₀ δ, ‖btTerm p q x k w n‖ ≤ M := fun n =>
    (isCompact_closedBall y₀ δ).exists_bound_of_continuousOn
      ((differentiableOn_btTerm hq1 hq0 n).continuousOn.mono hK_sub)
  let u : ℤ → ℝ := fun n =>
    if n ∈ S then Classical.choose (hM n) else 2 * C * (‖p‖ ^ (n * (n + 1) / 2) * ‖x‖ ^ n)
  have hu_sum : Summable u := by
    refine ((summable_norm_tri_plus_int_real (norm_nonneg p) hp1 (norm_nonneg x)).mul_left
      (2 * C)).congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine S.finite_toSet.subset fun n hn => ?_
    by_contra hnot
    rw [Finset.mem_coe] at hnot
    exact hn (by simp [u, hnot])
  have hdiff_ball : DifferentiableOn ℂ (btSum p q x k) (Metric.ball y₀ δ) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu_sum
      (fun n => (differentiableOn_btTerm hq1 hq0 n).mono
        (Metric.ball_subset_closedBall.trans hK_sub))
      Metric.isOpen_ball fun n w hw => ?_
    have hwK : w ∈ Metric.closedBall y₀ δ := Metric.ball_subset_closedBall hw
    by_cases hn : n ∈ S
    · simp only [u, hn, ↓reduceIte]; exact Classical.choose_spec (hM n) w hwK
    · simp only [u, hn, ↓reduceIte]
      have hpow : q ^ ((k : ℤ) * n) = (q ^ k) ^ n := by rw [← zpow_natCast, ← zpow_mul]
      have hden_ge : (1 / 2 : ℝ) ≤ ‖1 - w * q ^ ((k : ℤ) * n)‖ := by
        rw [hpow]; exact hR n hn w (hK_norm w hwK).1 (hK_norm w hwK).2
      have hden_ne : 1 - w * q ^ ((k : ℤ) * n) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hden_ge)
      rw [btTerm_eq_mul_div hq1 hq0 (hK_sub hwK) n hden_ne, norm_mul, norm_div, norm_mul,
        norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow, norm_zpow,
        div_eq_mul_inv]
      have hle_j : ‖jTheta w q‖ ≤ C := le_trans (hCj w hwK) (le_max_left _ _)
      have hinv : ‖1 - w * q ^ ((k : ℤ) * n)‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (norm_pos_iff.mpr hden_ne) zero_lt_two]; simpa using hden_ge
      calc ‖jTheta w q‖ * (‖p‖ ^ (n * (n + 1) / 2) * ‖x‖ ^ n * ‖1 - w * q ^ ((k : ℤ) * n)‖⁻¹)
          ≤ C * (‖p‖ ^ (n * (n + 1) / 2) * ‖x‖ ^ n * 2) := by gcongr
        _ = 2 * C * (‖p‖ ^ (n * (n + 1) / 2) * ‖x‖ ^ n) := by ring
  exact (hdiff_ball.differentiableAt (Metric.ball_mem_nhds y₀ hδ)).differentiableWithinAt

/-! ### Laurent coefficients and absolute summability of the double sum -/

private noncomputable def btCoeff (p q x : ℂ) (k : ℕ) (m : ℤ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ (m + (n : ℤ)) * q ^ (((n : ℤ) - m) * ((n : ℤ) - m + 1) / 2) *
    jTheta (q ^ (-((k : ℤ) * (n : ℤ))) * x⁻¹) p

private noncomputable def btD (p q x : ℂ) (k : ℕ) (m r t : ℤ) : ℂ :=
  (-1 : ℂ) ^ (m - t) * q ^ ((m - t) * (m - t - 1) / 2) *
    (-1 : ℂ) ^ r * p ^ (r * (r + 1) / 2) * x ^ r * q ^ ((k : ℤ) * r * t)

private noncomputable def btB (p q x : ℂ) (k : ℕ) (m r t : ℤ) : ℂ :=
  if 0 ≤ r ∧ 0 ≤ t then btD p q x k m r t
  else if r < 0 ∧ t < 0 then -btD p q x k m r t
  else 0

private lemma btD_exp_ident (k : ℕ) (m r t : ℤ) :
    (k : ℤ) ^ 2 * (r * (r + 1) / 2) + (m - t) * (m - t - 1) / 2 + (k : ℤ) * r * t =
      (t + (k : ℤ) * r - m) * (t + (k : ℤ) * r - m + 1) / 2 +
        ((k : ℤ) * ((k : ℤ) - 1) / 2 + (k : ℤ) * m) * r := by
  have h2a (a : ℤ) : 2 * (a * (a + 1) / 2) = a * (a + 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_succ_self a).two_dvd
  have h2b (a : ℤ) : 2 * (a * (a - 1) / 2) = a * (a - 1) := by
    rw [show a * (a - 1) = (a - 1) * ((a - 1) + 1) by ring]; exact h2a (a - 1)
  have hmul : 2 * ((k : ℤ) ^ 2 * (r * (r + 1) / 2) + (m - t) * (m - t - 1) / 2 +
        (k : ℤ) * r * t) =
      2 * ((t + (k : ℤ) * r - m) * (t + (k : ℤ) * r - m + 1) / 2 +
        ((k : ℤ) * ((k : ℤ) - 1) / 2 + (k : ℤ) * m) * r) := by
    have h1 := h2a r; have h2 := h2b (m - t)
    have h3 := h2a (t + (k : ℤ) * r - m); have h4 := h2b (k : ℤ)
    calc _ = (k : ℤ) ^ 2 * (2 * (r * (r + 1) / 2)) + 2 * ((m - t) * (m - t - 1) / 2) +
            2 * ((k : ℤ) * r * t) := by ring
      _ = (k : ℤ) ^ 2 * (r * (r + 1)) + (m - t) * (m - t - 1) + 2 * ((k : ℤ) * r * t) := by
            rw [h1, h2]
      _ = (t + (k : ℤ) * r - m) * (t + (k : ℤ) * r - m + 1) +
            ((k : ℤ) * ((k : ℤ) - 1) + 2 * ((k : ℤ) * m)) * r := by ring
      _ = 2 * ((t + (k : ℤ) * r - m) * (t + (k : ℤ) * r - m + 1) / 2) +
            (2 * ((k : ℤ) * ((k : ℤ) - 1) / 2) + 2 * ((k : ℤ) * m)) * r := by rw [h3, h4]
      _ = _ := by ring
  omega

private lemma summable_norm_btD {p q x : ℂ} {k : ℕ}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hq1 : ‖q‖ < 1) (hpk : ‖p * q ^ (-(k ^ 2 : ℤ))‖ < 1) (m : ℤ) :
    Summable fun s : ℤ × ℤ => ‖btD p q x k m s.1 s.2‖ := by
  have hppos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set ρ : ℝ := ‖p‖ * (‖q‖ ^ ((k : ℤ) ^ 2))⁻¹ with hρ_def
  have hρ0 : 0 < ρ := mul_pos hppos (inv_pos.mpr (zpow_pos hqpos _))
  have hρ1 : ρ < 1 := by simpa [hρ_def, norm_mul, norm_zpow, zpow_neg] using hpk
  have hp_eq : ‖p‖ = ρ * ‖q‖ ^ ((k : ℤ) ^ 2) := by
    rw [hρ_def, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hqpos.ne'), mul_one]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun s => (s.1, s.2 - (k : ℤ) * s.1 + m)
      invFun := fun s => (s.1, s.2 + (k : ℤ) * s.1 - m)
      left_inv := fun ⟨_, _⟩ => Prod.ext rfl (by ring)
      right_inv := fun ⟨_, _⟩ => Prod.ext rfl (by ring) }
  rw [← e.summable_iff]
  have hfac : ∀ s : ℤ × ℤ, ‖btD p q x k m (e s).1 (e s).2‖ =
      (ρ ^ (s.1 * (s.1 + 1) / 2) *
        (‖x‖ * ‖q‖ ^ ((k : ℤ) * ((k : ℤ) - 1) / 2 + (k : ℤ) * m)) ^ s.1) *
      (‖q‖ ^ (s.2 * (s.2 + 1) / 2) * (1 : ℝ) ^ s.2) := by
    rintro ⟨r, u⟩
    simp only [e, Equiv.coe_fn_mk, btD, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
      one_mul, mul_one]
    have ht : (u - (k : ℤ) * r + m) + (k : ℤ) * r - m = u := by ring
    have hexp := btD_exp_ident k m r (u - (k : ℤ) * r + m)
    rw [ht] at hexp
    rw [hp_eq, mul_zpow, ← zpow_mul]
    calc _ = ρ ^ (r * (r + 1) / 2) * ‖x‖ ^ r *
            (‖q‖ ^ ((k : ℤ) ^ 2 * (r * (r + 1) / 2)) *
              ‖q‖ ^ ((m - (u - (k : ℤ) * r + m)) * (m - (u - (k : ℤ) * r + m) - 1) / 2) *
              ‖q‖ ^ ((k : ℤ) * r * (u - (k : ℤ) * r + m))) := by ring
      _ = ρ ^ (r * (r + 1) / 2) * ‖x‖ ^ r *
            ‖q‖ ^ (u * (u + 1) / 2 + ((k : ℤ) * ((k : ℤ) - 1) / 2 + (k : ℤ) * m) * r) := by
            rw [← zpow_add₀ hqpos.ne', ← zpow_add₀ hqpos.ne', hexp]
      _ = _ := by rw [zpow_add₀ hqpos.ne', zpow_mul, mul_zpow ‖x‖]; ring
  change Summable fun s : ℤ × ℤ => ‖btD p q x k m (e s).1 (e s).2‖
  simp_rw [hfac]
  exact (summable_norm_tri_plus_int_real hρ0.le hρ1 (by positivity)).mul_of_nonneg
    (summable_norm_tri_plus_int_real hqpos.le hq1 zero_le_one)
    (fun _ => by positivity) (fun _ => by positivity)

private lemma tsum_btD_over_r {p q x : ℂ} {k : ℕ} (hp1 : ‖p‖ < 1) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (m t : ℤ) :
    (∑' r : ℤ, btD p q x k m r t) =
      (-1 : ℂ) ^ (m + t) * q ^ ((t - m) * (t - m + 1) / 2) *
        jTheta (q ^ (-((k : ℤ) * t)) * x⁻¹) p := by
  have hexp : (m - t) * (m - t - 1) / 2 = (t - m) * (t - m + 1) / 2 := by congr 1; ring
  have hfact : ∀ r : ℤ, btD p q x k m r t =
      ((-1 : ℂ) ^ (m + t) * q ^ ((t - m) * (t - m + 1) / 2)) *
        ((-1 : ℂ) ^ r * p ^ (r * (r + 1) / 2) * (q ^ ((k : ℤ) * t) * x) ^ r) := by
    intro r
    rw [btD, neg_one_zpow_sub, hexp, mul_zpow, ← zpow_mul, mul_right_comm ((k : ℤ)) r t]; ring
  simp_rw [hfact, tsum_mul_left]
  congr 1
  rw [jTheta_eq_tsum hp1 (mul_ne_zero (zpow_ne_zero _ hq0) (inv_ne_zero hx0)),
    ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun r => ?_
  simp only [Equiv.neg_apply]
  have h1 : (-r) * (-r + 1) = r * (r - 1) := by ring
  have h2 : (q ^ ((k : ℤ) * t) * x) ^ (-r) = (q ^ (-((k : ℤ) * t)) * x⁻¹) ^ r := by
    rw [zpow_neg, ← inv_zpow, mul_inv, zpow_neg]
  rw [neg_one_zpow_neg, h1, h2]

/-- Summability of the inner sum defining each Laurent coefficient on the right-hand side of
Bradley–Thrush Theorem 7.5. -/
theorem summable_bradleyThrush_rhs_inner {p q x : ℂ} {k : ℕ}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hp1 : ‖p‖ < 1) (hq1 : ‖q‖ < 1) (hpk : ‖p * q ^ (-(k ^ 2 : ℤ))‖ < 1) (m : ℤ) :
    Summable fun n : ℕ =>
      (-1 : ℂ) ^ (m + (n : ℤ)) * q ^ (((n : ℤ) - m) * ((n : ℤ) - m + 1) / 2) *
        jTheta (q ^ (-((k : ℤ) * (n : ℤ))) * x⁻¹) p := by
  have hD : Summable fun s : ℤ × ℤ => btD p q x k m s.1 s.2 :=
    (summable_norm_btD hp0 hq0 hx0 hq1 hpk m).of_norm
  have hswap : Summable fun s : ℤ × ℤ => btD p q x k m s.2 s.1 :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mpr hD
  exact (hswap.prod.comp_injective Int.ofNat_injective).congr fun n =>
    tsum_btD_over_r hp1 hq0 hx0 m (n : ℤ)

private lemma tsum_btD_nonneg_eq_btCoeff {p q x : ℂ} {k : ℕ}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hp1 : ‖p‖ < 1) (hq1 : ‖q‖ < 1) (hpk : ‖p * q ^ (-(k ^ 2 : ℤ))‖ < 1) (m : ℤ) :
    (∑' s : ℤ × ℤ, if 0 ≤ s.2 then btD p q x k m s.1 s.2 else 0) = btCoeff p q x k m := by
  have hS : Summable fun s : ℤ × ℤ => if 0 ≤ s.2 then btD p q x k m s.1 s.2 else 0 :=
    (summable_norm_btD hp0 hq0 hx0 hq1 hpk m).of_norm_bounded fun _ => by split_ifs <;> simp
  have hswap : Summable fun s : ℤ × ℤ => if 0 ≤ s.1 then btD p q x k m s.2 s.1 else 0 :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mpr hS
  calc (∑' s : ℤ × ℤ, if 0 ≤ s.2 then btD p q x k m s.1 s.2 else 0)
      = ∑' s : ℤ × ℤ, if 0 ≤ s.1 then btD p q x k m s.2 s.1 else 0 :=
        ((Equiv.prodComm ℤ ℤ).tsum_eq _).symm
    _ = ∑' t : ℤ, ∑' r : ℤ, if 0 ≤ t then btD p q x k m r t else 0 := hswap.tsum_prod
    _ = ∑' t : ℤ, if 0 ≤ t then ∑' r : ℤ, btD p q x k m r t else 0 :=
        tsum_congr fun t => by split_ifs <;> simp
    _ = ∑' n : ℕ, ∑' r : ℤ, btD p q x k m r (n : ℤ) := tsum_int_ite_nonneg _
    _ = btCoeff p q x k m := tsum_congr fun n => tsum_btD_over_r hp1 hq0 hx0 m (n : ℤ)

private lemma tsum_btD_neg_eq_zero {p q x : ℂ} {k : ℕ}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hq1 : ‖q‖ < 1) (hpk : ‖p * q ^ (-(k ^ 2 : ℤ))‖ < 1) (m : ℤ) :
    (∑' s : ℤ × ℤ, if s.1 < 0 then btD p q x k m s.1 s.2 else 0) = 0 := by
  have hS : Summable fun s : ℤ × ℤ => if s.1 < 0 then btD p q x k m s.1 s.2 else 0 :=
    (summable_norm_btD hp0 hq0 hx0 hq1 hpk m).of_norm_bounded fun _ => by split_ifs <;> simp
  rw [hS.tsum_prod]
  have hzero : ∀ r : ℤ, (∑' t : ℤ, if r < 0 then btD p q x k m r t else 0) = 0 := by
    intro r
    by_cases hr : r < 0
    · simp only [hr, ↓reduceIte]
      have hfact : ∀ t : ℤ, btD p q x k m r t =
          ((-1 : ℂ) ^ r * p ^ (r * (r + 1) / 2) * x ^ r * q ^ ((k : ℤ) * r * m)) *
            ((-1 : ℂ) ^ (m - t) * q ^ ((m - t) * (m - t - 1) / 2) *
              (q ^ (-((k : ℤ) * r))) ^ (m - t)) := by
        intro t
        rw [btD, ← zpow_mul]
        have hqadd : q ^ ((k : ℤ) * r * m) * q ^ (-((k : ℤ) * r) * (m - t)) =
            q ^ ((k : ℤ) * r * t) := by rw [← zpow_add₀ hq0]; congr 1; ring
        calc _ = (-1 : ℂ) ^ r * p ^ (r * (r + 1) / 2) * x ^ r *
                (q ^ ((k : ℤ) * r * m) * q ^ (-((k : ℤ) * r) * (m - t))) *
                ((-1 : ℂ) ^ (m - t) * q ^ ((m - t) * (m - t - 1) / 2)) := by rw [hqadd]; ring
          _ = _ := by ring
      simp_rw [hfact, tsum_mul_left]
      have hshift :
          (∑' t : ℤ, (-1 : ℂ) ^ (m - t) * q ^ ((m - t) * (m - t - 1) / 2) *
              (q ^ (-((k : ℤ) * r))) ^ (m - t)) =
            ∑' v : ℤ, (-1 : ℂ) ^ v * q ^ (v * (v - 1) / 2) * (q ^ (-((k : ℤ) * r))) ^ v :=
        (Equiv.subLeft m).tsum_eq fun v : ℤ =>
          (-1 : ℂ) ^ v * q ^ (v * (v - 1) / 2) * (q ^ (-((k : ℤ) * r))) ^ v
      rw [hshift, ← jTheta_eq_tsum hq1 (zpow_ne_zero _ hq0), jTheta_zpow_eq_zero hq1 hq0, mul_zero]
    · simp [hr]
  simp_rw [hzero, tsum_zero]

private lemma tsum_btB_eq_btCoeff {p q x : ℂ} {k : ℕ}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hp1 : ‖p‖ < 1) (hq1 : ‖q‖ < 1) (hpk : ‖p * q ^ (-(k ^ 2 : ℤ))‖ < 1) (m : ℤ) :
    (∑' s : ℤ × ℤ, btB p q x k m s.1 s.2) = btCoeff p q x k m := by
  have hDnorm := summable_norm_btD hp0 hq0 hx0 hq1 hpk m
  have hS1 : Summable fun s : ℤ × ℤ => if 0 ≤ s.2 then btD p q x k m s.1 s.2 else 0 :=
    Summable.of_norm_bounded hDnorm fun s => by split_ifs <;> simp
  have hS2 : Summable fun s : ℤ × ℤ => if s.1 < 0 then btD p q x k m s.1 s.2 else 0 :=
    Summable.of_norm_bounded hDnorm fun s => by split_ifs <;> simp
  have hpt : ∀ s : ℤ × ℤ, btB p q x k m s.1 s.2 =
      (if 0 ≤ s.2 then btD p q x k m s.1 s.2 else 0) -
        (if s.1 < 0 then btD p q x k m s.1 s.2 else 0) := by
    rintro ⟨r, t⟩; simp only [btB]
    by_cases hr : 0 ≤ r <;> by_cases ht : 0 ≤ t
    · simp [hr, ht, not_lt.mpr hr]
    · simp [hr, ht, not_lt.mpr hr, lt_of_not_ge ht]
    · simp [hr, ht, lt_of_not_ge hr]
    · simp [hr, ht, lt_of_not_ge hr, lt_of_not_ge ht]
  simp_rw [hpt]
  rw [hS1.tsum_sub hS2, tsum_btD_nonneg_eq_btCoeff hp0 hq0 hx0 hp1 hq1 hpk m,
    tsum_btD_neg_eq_zero hp0 hq0 hx0 hq1 hpk m, sub_zero]

/-! ### Annulus expansion via Fubini -/

private noncomputable def btGeom (q y : ℂ) (k : ℕ) (r t : ℤ) : ℂ :=
  if 0 ≤ r ∧ 0 ≤ t then (y * q ^ ((k : ℤ) * r)) ^ t
  else if r < 0 ∧ t < 0 then -((y * q ^ ((k : ℤ) * r)) ^ t)
  else 0

private lemma tsum_btGeom_eq {q y : ℂ} {k : ℕ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hk : 0 < k)
    (hy_lo : ‖q‖ < ‖y‖) (hy_hi : ‖y‖ < 1) (r : ℤ) :
    (∑' t : ℤ, btGeom q y k r t) = (1 - y * q ^ ((k : ℤ) * r))⁻¹ := by
  have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_trans (norm_pos_iff.mpr hq0) hy_lo)
  by_cases hr : 0 ≤ r
  · have hw1 : ‖y * q ^ ((k : ℤ) * r)‖ < 1 := by
      rw [norm_mul, norm_zpow]
      exact (mul_le_mul_of_nonneg_left (zpow_kmul_nonneg hq1 hr) (norm_nonneg y)).trans_lt
        (by simpa using hy_hi)
    have hrew : (fun t : ℤ => btGeom q y k r t) =
        fun t : ℤ => if 0 ≤ t then (y * q ^ ((k : ℤ) * r)) ^ t else 0 := by
      ext t; simp [btGeom, hr, not_lt.mpr hr]
    rw [hrew, tsum_int_ite_nonneg]
    simp_rw [zpow_natCast]
    exact tsum_geometric_of_norm_lt_one hw1
  · have hr' : r < 0 := lt_of_not_ge hr
    set w : ℂ := y * q ^ ((k : ℤ) * r)
    have hw0 : w ≠ 0 := mul_ne_zero hy0 (zpow_ne_zero _ hq0)
    have hwinv1 : ‖w⁻¹‖ < 1 := by
      rw [norm_inv, norm_mul, norm_zpow, mul_inv, mul_comm, ← div_eq_mul_inv,
        div_lt_one (norm_pos_iff.mpr hy0)]
      exact (zpow_kmul_neg hq0 hq1 hk hr').trans_lt hy_lo
    have hrew : (fun t : ℤ => btGeom q y k r t) = fun t : ℤ => if t < 0 then -(w ^ t) else 0 := by
      ext t; simp [btGeom, hr, hr', w]
    rw [hrew, tsum_int_ite_neg]
    have hsum : (∑' n : ℕ, -(w ^ (-((n + 1 : ℕ) : ℤ)))) = -(w⁻¹ * (1 - w⁻¹)⁻¹) := by
      simp_rw [zpow_neg, zpow_natCast, ← inv_pow, tsum_neg, pow_succ', tsum_mul_left,
        tsum_geometric_of_norm_lt_one hwinv1]
    rw [hsum]
    have h1 : 1 - w ≠ 0 := fun h => by
      have hw1 : w = 1 := (sub_eq_zero.mp h).symm
      rw [hw1, inv_one, norm_one] at hwinv1; exact lt_irrefl _ hwinv1
    have h2 : 1 - w⁻¹ ≠ 0 := fun h => by
      have hw1 : w⁻¹ = 1 := (sub_eq_zero.mp h).symm
      rw [hw1, norm_one] at hwinv1; exact lt_irrefl _ hwinv1
    have hmul_eq : -(w⁻¹ * (1 - w⁻¹)⁻¹) * (1 - w) = 1 := by
      have h3 : (1 - w) = -w * (1 - w⁻¹) := by field_simp [hw0]; ring
      rw [h3]
      calc -(w⁻¹ * (1 - w⁻¹)⁻¹) * (-w * (1 - w⁻¹))
          = (w⁻¹ * w) * ((1 - w⁻¹)⁻¹ * (1 - w⁻¹)) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hw0, inv_mul_cancel₀ h2, mul_one]
    exact eq_inv_of_mul_eq_one_left hmul_eq

private lemma summable_norm_btGeom_bound {q y : ℂ} {k : ℕ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hk : 0 < k) (hy_lo : ‖q‖ < ‖y‖) (hy_hi : ‖y‖ < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℤ,
      Summable (fun t : ℤ => ‖btGeom q y k r t‖) ∧ (∑' t : ℤ, ‖btGeom q y k r t‖) ≤ M := by
  have hypos : 0 < ‖y‖ := lt_trans (norm_pos_iff.mpr hq0) hy_lo
  refine ⟨max (1 - ‖y‖)⁻¹ (1 - ‖q‖ / ‖y‖)⁻¹,
    le_trans (inv_nonneg.mpr (by linarith)) (le_max_left _ _), fun r => ?_⟩
  by_cases hr : 0 ≤ r
  · have hle : ‖y * q ^ ((k : ℤ) * r)‖ ≤ ‖y‖ := by
      rw [norm_mul, norm_zpow]
      simpa using mul_le_mul_of_nonneg_left (zpow_kmul_nonneg hq1 hr) hypos.le
    have hsum_nat : Summable fun n : ℕ => ‖y * q ^ ((k : ℤ) * r)‖ ^ n :=
      summable_geometric_of_lt_one (norm_nonneg _) (lt_of_le_of_lt hle hy_hi)
    have hrew : (fun t : ℤ => ‖btGeom q y k r t‖) =
        fun t : ℤ => if 0 ≤ t then ‖y * q ^ ((k : ℤ) * r)‖ ^ t else 0 := by
      ext t; simp only [btGeom, hr, true_and, not_lt.mpr hr, false_and, ↓reduceIte]
      split_ifs <;> simp
    have hsum : Summable fun t : ℤ => ‖btGeom q y k r t‖ := by
      rw [hrew, summable_int_iff_summable_nat_and_neg]
      refine ⟨hsum_nat.congr fun n => by simp, summable_of_ne_finset_zero (s := {0}) fun n hn => ?_⟩
      simp only [Finset.mem_singleton] at hn
      simp [hn]
    refine ⟨hsum, ?_⟩
    rw [hrew, tsum_int_ite_nonneg]
    simp_rw [zpow_natCast]
    rw [tsum_geometric_of_lt_one (norm_nonneg _) (lt_of_le_of_lt hle hy_hi)]
    exact le_trans (inv_anti₀ (by linarith) (by linarith)) (le_max_left _ _)
  · have hr' : r < 0 := lt_of_not_ge hr
    set w : ℂ := y * q ^ ((k : ℤ) * r)
    have hle : ‖w⁻¹‖ ≤ ‖q‖ / ‖y‖ := by
      rw [norm_inv, norm_mul, norm_zpow, mul_inv, mul_comm, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (zpow_kmul_neg hq0 hq1 hk hr') hypos.le
    have hqy1 : ‖q‖ / ‖y‖ < 1 := (div_lt_one hypos).mpr hy_lo
    have hsum_nat : Summable fun n : ℕ => ‖w⁻¹‖ ^ (n + 1) :=
      ((summable_geometric_of_lt_one (norm_nonneg _) (lt_of_le_of_lt hle hqy1)).mul_left _).congr
        fun n => (pow_succ' _ n).symm
    have hrew : (fun t : ℤ => ‖btGeom q y k r t‖) = fun t : ℤ => if t < 0 then ‖w ^ t‖ else 0 := by
      ext t; simp only [btGeom, hr, false_and, ↓reduceIte, hr', true_and, w]
      split_ifs <;> simp
    have hsum : Summable fun t : ℤ => ‖btGeom q y k r t‖ := by
      rw [hrew, summable_int_iff_summable_nat_and_neg]
      refine ⟨summable_of_ne_finset_zero (s := ∅) fun n _ => by simp, ?_⟩
      rw [← summable_nat_add_iff 1]
      refine hsum_nat.congr fun n => ?_
      have hlt : -((n + 1 : ℕ) : ℤ) < 0 := by omega
      rw [ite_eq_left_iff.mpr fun h => absurd hlt h, norm_zpow, zpow_neg, zpow_natCast, norm_inv,
        inv_pow]
    refine ⟨hsum, ?_⟩
    rw [hrew, tsum_int_ite_neg]
    have hval : (∑' n : ℕ, ‖w ^ (-((n + 1 : ℕ) : ℤ))‖) = ‖w⁻¹‖ * (1 - ‖w⁻¹‖)⁻¹ := by
      simp_rw [zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow, ← norm_inv, pow_succ',
        tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) (lt_of_le_of_lt hle hqy1)]
    rw [hval]
    have h1 : ‖w⁻¹‖ * (1 - ‖w⁻¹‖)⁻¹ ≤ 1 * (1 - ‖q‖ / ‖y‖)⁻¹ :=
      mul_le_mul (le_trans hle hqy1.le) (inv_anti₀ (by linarith) (by linarith))
        (inv_nonneg.mpr (by linarith)) zero_le_one
    simpa using le_trans h1 (le_max_right _ _)

private lemma btSum_eq_tsum_on_annulus {p q x y : ℂ} {k : ℕ}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hp1 : ‖p‖ < 1) (hq1 : ‖q‖ < 1) (hk : 0 < k) (hpk : ‖p * q ^ (-(k ^ 2 : ℤ))‖ < 1)
    (hy_lo : ‖q‖ < ‖y‖) (hy_hi : ‖y‖ < 1) :
    (Summable fun m : ℤ => ‖btCoeff p q x k m‖ * ‖y‖ ^ m) ∧
      btSum p q x k y = ∑' m : ℤ, btCoeff p q x k m * y ^ m := by
  have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_trans (norm_pos_iff.mpr hq0) hy_lo)
  have hden : ∀ n : ℤ, 1 - y * q ^ ((k : ℤ) * n) ≠ 0 := by
    intro n h
    have hnorm : ‖y‖ * ‖q‖ ^ ((k : ℤ) * n) = 1 := by
      rw [← norm_zpow, ← norm_mul, (sub_eq_zero.mp h).symm, norm_one]
    by_cases hn : 0 ≤ n
    · have := (mul_le_mul_of_nonneg_left (zpow_kmul_nonneg (k := k) hq1 hn)
        (norm_nonneg y)).trans_lt (by simpa using hy_hi)
      linarith
    · have hlt : (‖q‖ ^ ((k : ℤ) * n))⁻¹ < ‖y‖ :=
        (zpow_kmul_neg hq0 hq1 hk (lt_of_not_ge hn)).trans_lt hy_lo
      have hpos : 0 < ‖q‖ ^ ((k : ℤ) * n) := zpow_pos (norm_pos_iff.mpr hq0) _
      have := mul_lt_mul_of_pos_right hlt hpos
      rw [inv_mul_cancel₀ hpos.ne'] at this
      linarith
  obtain ⟨M, _, hM⟩ := summable_norm_btGeom_bound hq0 hq1 hk hy_lo hy_hi
  let A : (ℤ × ℤ) × ℤ → ℂ := fun z =>
    ((-1 : ℂ) ^ z.2 * q ^ (z.2 * (z.2 - 1) / 2) * y ^ z.2) *
      ((-1 : ℂ) ^ z.1.1 * p ^ (z.1.1 * (z.1.1 + 1) / 2) * x ^ z.1.1 *
        btGeom q y k z.1.1 z.1.2)
  have hsum_u : Summable fun u : ℤ => ‖(-1 : ℂ) ^ u * q ^ (u * (u - 1) / 2) * y ^ u‖ :=
    (summable_norm_tri_int_real (norm_nonneg q) hq1 (norm_nonneg y)).congr fun u => by
      simp [norm_zpow]
  have hsum_rt : Summable fun s : ℤ × ℤ =>
      ‖(-1 : ℂ) ^ s.1 * p ^ (s.1 * (s.1 + 1) / 2) * x ^ s.1 * btGeom q y k s.1 s.2‖ := by
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun r => ((hM r).1.mul_left (‖p‖ ^ (r * (r + 1) / 2) * ‖x‖ ^ r)).congr fun t => by
      simp [norm_zpow], ?_⟩
    refine ((summable_norm_tri_plus_int_real (norm_nonneg p) hp1 (norm_nonneg x)).mul_right
      M).of_nonneg_of_le (fun r => tsum_nonneg fun _ => norm_nonneg _) fun r => ?_
    have hrew : (∑' t : ℤ, ‖(-1 : ℂ) ^ r * p ^ (r * (r + 1) / 2) * x ^ r * btGeom q y k r t‖) =
        (‖p‖ ^ (r * (r + 1) / 2) * ‖x‖ ^ r) * ∑' t : ℤ, ‖btGeom q y k r t‖ := by
      rw [← tsum_mul_left]; exact tsum_congr fun t => by simp [norm_zpow]
    rw [hrew]; exact mul_le_mul_of_nonneg_left (hM r).2 (by positivity)
  have hAnorm : Summable fun z : (ℤ × ℤ) × ℤ => ‖A z‖ :=
    (hsum_rt.mul_of_nonneg hsum_u (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
      fun z => by simp only [A, norm_mul, mul_comm]
  have hA_eq_lhs : (∑' z : (ℤ × ℤ) × ℤ, A z) = btSum p q x k y := by
    rw [btSum_eq_lhs hq1 hq0 hy0 hden, jTheta_eq_tsum hq1 hy0]
    have hprod_eq : (∑' z : (ℤ × ℤ) × ℤ, A z) =
        (∑' u : ℤ, (-1 : ℂ) ^ u * q ^ (u * (u - 1) / 2) * y ^ u) *
          (∑' s : ℤ × ℤ,
            (-1 : ℂ) ^ s.1 * p ^ (s.1 * (s.1 + 1) / 2) * x ^ s.1 * btGeom q y k s.1 s.2) := by
      rw [mul_comm]
      exact (tsum_congr fun z => mul_comm _ _).trans
        (tsum_mul_tsum_of_summable_norm hsum_rt hsum_u).symm
    rw [hprod_eq, hsum_rt.of_norm.tsum_prod]
    congr 1; refine tsum_congr fun r => ?_
    dsimp only
    rw [tsum_mul_left, tsum_btGeom_eq hq0 hq1 hk hy_lo hy_hi r, div_eq_mul_inv]
  let e : ℤ × (ℤ × ℤ) ≃ (ℤ × ℤ) × ℤ :=
    { toFun := fun w => ((w.2.1, w.2.2), w.1 - w.2.2)
      invFun := fun z => (z.2 + z.1.2, (z.1.1, z.1.2))
      left_inv := fun ⟨m, r, t⟩ => by simp
      right_inv := fun ⟨⟨r, t⟩, u⟩ => by simp }
  have hAe : ∀ w : ℤ × (ℤ × ℤ), A (e w) = btB p q x k w.1 w.2.1 w.2.2 * y ^ w.1 := by
    rintro ⟨m, r, t⟩
    simp only [e, Equiv.coe_fn_mk, A, btGeom, btB, btD]
    have hy_add : y ^ (m - t) * y ^ t = y ^ m := by rw [← zpow_add₀ hy0, sub_add_cancel]
    have hq_mul : (q ^ ((k : ℤ) * r)) ^ t = q ^ ((k : ℤ) * r * t) := by rw [← zpow_mul]
    split_ifs <;> simp only [mul_zpow, hq_mul, mul_zero, zero_mul, mul_neg, neg_mul]
    · calc _ = (-1 : ℂ) ^ (m - t) * q ^ ((m - t) * (m - t - 1) / 2) * (-1 : ℂ) ^ r *
              p ^ (r * (r + 1) / 2) * x ^ r * q ^ ((k : ℤ) * r * t) * (y ^ (m - t) * y ^ t) := by
            ring
        _ = _ := by rw [hy_add]
    · calc _ = -((-1 : ℂ) ^ (m - t) * q ^ ((m - t) * (m - t - 1) / 2) * (-1 : ℂ) ^ r *
              p ^ (r * (r + 1) / 2) * x ^ r * q ^ ((k : ℤ) * r * t) * (y ^ (m - t) * y ^ t)) := by
            ring
        _ = _ := by rw [hy_add]
  have hBnorm : Summable fun w : ℤ × (ℤ × ℤ) => ‖btB p q x k w.1 w.2.1 w.2.2 * y ^ w.1‖ :=
    (e.summable_iff.mpr hAnorm).congr fun w => by simp only [Function.comp_apply, hAe]
  refine ⟨?_, ?_⟩
  · refine hBnorm.prod.of_nonneg_of_le (fun _ => by positivity) fun m => ?_
    calc ‖btCoeff p q x k m‖ * ‖y‖ ^ m
        = ‖(∑' s : ℤ × ℤ, btB p q x k m s.1 s.2) * y ^ m‖ := by
          rw [tsum_btB_eq_btCoeff hp0 hq0 hx0 hp1 hq1 hpk m, norm_mul, norm_zpow]
      _ = ‖∑' s : ℤ × ℤ, btB p q x k m s.1 s.2 * y ^ m‖ := by rw [tsum_mul_right]
      _ ≤ ∑' s : ℤ × ℤ, ‖btB p q x k m s.1 s.2 * y ^ m‖ :=
          norm_tsum_le_tsum_norm (hBnorm.prod_factor m)
  · rw [← hA_eq_lhs, ← e.tsum_eq A]
    simp_rw [hAe]
    rw [hBnorm.of_norm.tsum_prod]
    refine tsum_congr fun m => ?_
    dsimp only
    rw [tsum_mul_right, tsum_btB_eq_btCoeff hp0 hq0 hx0 hp1 hq1 hpk m]

/-! ### Cauchy contour integral estimates and analytic continuation to `ℂ \ {0}` -/

private lemma circleIntegral_btSum_eq {p q x : ℂ} {k : ℕ}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hp1 : ‖p‖ < 1) (hq1 : ‖q‖ < 1) (hk : 0 < k) (hpk : ‖p * q ^ (-(k ^ 2 : ℤ))‖ < 1)
    (m : ℤ) {R : ℝ} (hR : 0 < R) :
    (∮ w in C(0, R), btSum p q x k w * w ^ (-m - 1)) =
      (2 * Real.pi * Complex.I) * btCoeff p q x k m := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  set r₀ : ℝ := (‖q‖ + 1) / 2 with hr₀_def
  have hr₀_lo : ‖q‖ < r₀ := by linarith
  have hr₀_hi : r₀ < 1 := by linarith
  have hr₀_pos : 0 < r₀ := lt_trans hqpos hr₀_lo
  have h_r0 : (∮ w in C(0, r₀), btSum p q x k w * w ^ (-m - 1)) =
      (2 * Real.pi * Complex.I) * btCoeff p q x k m := by
    have hcoeff_sum : Summable fun j : ℤ => ‖btCoeff p q x k j‖ * r₀ ^ j := by
      have h := (btSum_eq_tsum_on_annulus (y := (r₀ : ℂ)) hp0 hq0 hx0 hp1 hq1 hk hpk
        (by simpa [Complex.norm_real, abs_of_pos hr₀_pos] using hr₀_lo)
        (by simpa [Complex.norm_real, abs_of_pos hr₀_pos] using hr₀_hi)).1
      simpa [Complex.norm_real, abs_of_pos hr₀_pos] using h
    let F : ℤ → ℝ → ℂ := fun j θ =>
      deriv (circleMap 0 r₀) θ • (btCoeff p q x k j * (circleMap 0 r₀ θ) ^ (j - m - 1))
    have hF_norm : ∀ j : ℤ, ∀ θ : ℝ, ‖F j θ‖ = ‖btCoeff p q x k j‖ * r₀ ^ (j - m) := by
      intro j θ
      simp only [F, smul_eq_mul, deriv_circleMap, norm_mul, norm_zpow, norm_circleMap_zero,
        abs_of_pos hr₀_pos, Complex.norm_I, mul_one]
      have h1 : r₀ * r₀ ^ (j - m - 1) = r₀ ^ (j - m) := by
        rw [mul_comm, ← zpow_add_one₀ hr₀_pos.ne', sub_add_cancel]
      calc _ = ‖btCoeff p q x k j‖ * (r₀ * r₀ ^ (j - m - 1)) := by ring
        _ = _ := by rw [h1]
    have hF_int : ∀ j : ℤ, Integrable (F j) (volume.restrict (Ioc 0 (2 * Real.pi))) := fun j =>
      ((((continuous_circleMap 0 r₀).mul (continuous_const (y := Complex.I))).mul
        ((continuous_const (y := btCoeff p q x k j)).mul
          ((continuous_circleMap 0 r₀).zpow₀ (j - m - 1)
            fun _ => Or.inl (circleMap_ne_center hr₀_pos.ne')))).congr fun θ => by
            simp [F, smul_eq_mul, deriv_circleMap]).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hF_sum : Summable fun j : ℤ => ∫ θ in Ioc 0 (2 * Real.pi), ‖F j θ‖ := by
      refine ((hcoeff_sum.mul_right (r₀ ^ (-m))).mul_left (2 * Real.pi)).congr fun j => ?_
      simp_rw [hF_norm j, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le
        Real.two_pi_pos.le, sub_zero, zpow_sub₀ hr₀_pos.ne', zpow_neg]
      ring
    have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
    have hpoint : ∀ θ : ℝ,
        deriv (circleMap 0 r₀) θ •
          (btSum p q x k (circleMap 0 r₀ θ) * (circleMap 0 r₀ θ) ^ (-m - 1)) =
        ∑' j : ℤ, F j θ := by
      intro θ
      set w : ℂ := circleMap 0 r₀ θ
      have hw_norm : ‖w‖ = r₀ := by simp [w, abs_of_pos hr₀_pos]
      have hw0 : w ≠ 0 := circleMap_ne_center hr₀_pos.ne'
      rw [(btSum_eq_tsum_on_annulus (y := w) hp0 hq0 hx0 hp1 hq1 hk hpk
        (hw_norm ▸ hr₀_lo) (hw_norm ▸ hr₀_hi)).2, ← tsum_mul_right, smul_eq_mul, ← tsum_mul_left]
      refine tsum_congr fun j => ?_
      simp only [F, smul_eq_mul]
      rw [mul_assoc (btCoeff p q x k j), ← zpow_add₀ hw0, show j + (-m - 1) = j - m - 1 by ring]
    calc (∮ w in C(0, r₀), btSum p q x k w * w ^ (-m - 1))
        = ∫ θ in Ioc 0 (2 * Real.pi), ∑' j : ℤ, F j θ := by
          change ∫ θ in (0 : ℝ)..(2 * Real.pi), _ = _
          rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
          exact setIntegral_congr_fun measurableSet_Ioc fun θ _ => hpoint θ
      _ = ∑' j : ℤ, ∫ θ in Ioc 0 (2 * Real.pi), F j θ := hswap.symm
      _ = ∑' j : ℤ, ∮ w in C(0, r₀), btCoeff p q x k j * w ^ (j - m - 1) :=
          tsum_congr fun j => (intervalIntegral.integral_of_le Real.two_pi_pos.le).symm
      _ = ∮ w in C(0, r₀), btCoeff p q x k m * w ^ (m - m - 1) := by
          refine tsum_eq_single m fun j hj => ?_
          have hzero := circleIntegral.integral_sub_zpow_of_ne (by omega : j - m - 1 ≠ -1) 0 0 r₀
          simp only [sub_zero] at hzero
          rw [circleIntegral.integral_const_mul, hzero, mul_zero]
      _ = (2 * Real.pi * Complex.I) * btCoeff p q x k m := by
          have hinv := circleIntegral.integral_sub_inv_of_mem_ball (c := (0 : ℂ)) (w := 0)
            (R := r₀) (Metric.mem_ball_self hr₀_pos)
          simp only [sub_zero, sub_self, zero_sub, zpow_neg_one] at hinv ⊢
          rw [circleIntegral.integral_const_mul, hinv, mul_comm]
  have hdiff : DifferentiableOn ℂ (fun w => btSum p q x k w * w ^ (-m - 1)) {0}ᶜ :=
    (differentiableOn_btSum hp1 hq1 hq0 hk).mul (differentiableOn_id.zpow (Or.inl fun _ hw => hw))
  have hdeform : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ →
      (∮ w in C(0, r₂), btSum p q x k w * w ^ (-m - 1)) =
        ∮ w in C(0, r₁), btSum p q x k w * w ^ (-m - 1) := by
    intro r₁ r₂ hr₁ hle
    have hsub : closedBall (0 : ℂ) r₂ \ ball 0 r₁ ⊆ {0}ᶜ := fun w hw hw0 => by
      subst hw0; exact hw.2 (Metric.mem_ball_self hr₁)
    have hsub' : ball (0 : ℂ) r₂ \ closedBall 0 r₁ ⊆ {0}ᶜ :=
      (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall).trans hsub
    exact Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr₁ hle
      Set.countable_empty (hdiff.continuousOn.mono hsub)
      (fun w hw => hdiff.differentiableAt (isOpen_compl_singleton.mem_nhds (hsub' hw.1)))
  rcases le_total r₀ R with hle | hle
  · rw [hdeform hr₀_pos hle, h_r0]
  · rw [← hdeform hR hle, h_r0]

private lemma exists_norm_btCoeff_le {p q x : ℂ} {k : ℕ}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hp1 : ‖p‖ < 1) (hq1 : ‖q‖ < 1) (hk : 0 < k) (hpk : ‖p * q ^ (-(k ^ 2 : ℤ))‖ < 1)
    {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℤ, ‖btCoeff p q x k m‖ ≤ M * R ^ (-m) := by
  have hsub : sphere (0 : ℂ) R ⊆ {0}ᶜ := fun w hw hw0 => by
    subst hw0; simp only [mem_sphere_zero_iff_norm, norm_zero] at hw; linarith
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn
    ((differentiableOn_btSum hp1 hq1 hq0 hk).continuousOn.mono hsub)
  refine ⟨max M₀ 0, le_max_right _ _, fun m => ?_⟩
  have hle := circleIntegral.norm_integral_le_of_norm_le_const hR.le
    (f := fun w => btSum p q x k w * w ^ (-m - 1)) (c := (0 : ℂ)) (C := max M₀ 0 * R ^ (-m - 1))
    fun w hw => by
      have hw_norm : ‖w‖ = R := by simpa using hw
      rw [norm_mul, norm_zpow, hw_norm]
      exact mul_le_mul_of_nonneg_right (le_trans (hM₀ w hw) (le_max_left _ _))
        (zpow_nonneg hR.le _)
  rw [circleIntegral_btSum_eq hp0 hq0 hx0 hp1 hq1 hk hpk m hR, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
    mul_one] at hle
  have hRpow : R * R ^ (-m - 1) = R ^ (-m) := by
    rw [mul_comm, ← zpow_add_one₀ hR.ne', sub_add_cancel]
  rw [show 2 * Real.pi * R * (max M₀ 0 * R ^ (-m - 1)) =
    2 * Real.pi * (max M₀ 0 * R ^ (-m)) by rw [← hRpow]; ring] at hle
  exact le_of_mul_le_mul_left hle (by positivity)

private lemma summable_norm_btCoeff_mul_zpow {p q x y : ℂ} {k : ℕ}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hp1 : ‖p‖ < 1) (hq1 : ‖q‖ < 1) (hk : 0 < k) (hpk : ‖p * q ^ (-(k ^ 2 : ℤ))‖ < 1) :
    Summable fun m : ℤ => ‖btCoeff p q x k m * y ^ m‖ := by
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  obtain ⟨M₁, _, hM₁⟩ := exists_norm_btCoeff_le hp0 hq0 hx0 hp1 hq1 hk hpk
    (R := 2 * ‖y‖) (by positivity)
  obtain ⟨M₂, _, hM₂⟩ := exists_norm_btCoeff_le hp0 hq0 hx0 hp1 hq1 hk hpk
    (R := ‖y‖ / 2) (by positivity)
  have hgeom : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine (hgeom.mul_left M₁).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [norm_mul, norm_zpow, zpow_natCast]
    calc ‖btCoeff p q x k (n : ℤ)‖ * ‖y‖ ^ n
        ≤ M₁ * (2 * ‖y‖) ^ (-(n : ℤ)) * ‖y‖ ^ n :=
          mul_le_mul_of_nonneg_right (hM₁ n) (by positivity)
      _ = M₁ * (1 / 2 : ℝ) ^ n := by
          rw [zpow_neg, zpow_natCast, mul_pow, one_div, inv_pow]
          field_simp [pow_ne_zero n hypos.ne']
  · refine (hgeom.mul_left M₂).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [norm_mul, norm_zpow, zpow_neg, zpow_natCast]
    calc ‖btCoeff p q x k (-(n : ℤ))‖ * (‖y‖ ^ n)⁻¹
        ≤ M₂ * (‖y‖ / 2) ^ (-(-(n : ℤ))) * (‖y‖ ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_right (hM₂ (-(n : ℤ))) (by positivity)
      _ = M₂ * (1 / 2 : ℝ) ^ n := by
          rw [neg_neg, zpow_natCast, div_pow, one_div, inv_pow]
          field_simp [pow_ne_zero n hypos.ne']

/-- Summability of the outer Laurent series on the right-hand side of Bradley–Thrush
Theorem 7.5. -/
theorem summable_bradleyThrush_rhs {p q x y : ℂ} {k : ℕ}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hp1 : ‖p‖ < 1) (hq1 : ‖q‖ < 1) (hk : 0 < k) (hpk : ‖p * q ^ (-(k ^ 2 : ℤ))‖ < 1) :
    Summable fun m : ℤ =>
      (∑' n : ℕ, (-1 : ℂ) ^ (m + (n : ℤ)) *
        q ^ (((n : ℤ) - m) * ((n : ℤ) - m + 1) / 2) *
        jTheta (q ^ (-((k : ℤ) * (n : ℤ))) * x⁻¹) p) * y ^ m :=
  (summable_norm_btCoeff_mul_zpow hp0 hq0 hx0 hy0 hp1 hq1 hk hpk).of_norm

private lemma differentiableOn_btRhs {p q x : ℂ} {k : ℕ}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hp1 : ‖p‖ < 1) (hq1 : ‖q‖ < 1) (hk : 0 < k) (hpk : ‖p * q ^ (-(k ^ 2 : ℤ))‖ < 1) :
    DifferentiableOn ℂ (fun y => ∑' m : ℤ, btCoeff p q x k m * y ^ m) {0}ᶜ := by
  intro y₀ hy₀
  have hypos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  set δ : ℝ := ‖y₀‖ / 2 with hδ_def
  have hδ : 0 < δ := half_pos hypos
  have hK_sub : Metric.closedBall y₀ δ ⊆ {0}ᶜ := fun w hw hw0 => by
    subst hw0; rw [Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg] at hw; linarith [hδ_def]
  have hK_norm : ∀ w ∈ Metric.closedBall y₀ δ, δ ≤ ‖w‖ ∧ ‖w‖ ≤ 3 * δ := by
    intro w hw; rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have h1 := norm_sub_norm_le y₀ w; rw [norm_sub_rev] at h1
    have h2 := norm_sub_norm_le w y₀
    constructor <;> linarith [hδ_def]
  have hsum_hi := summable_norm_btCoeff_mul_zpow (y := ((3 * δ : ℝ) : ℂ)) hp0 hq0 hx0
    (Complex.ofReal_ne_zero.mpr (by positivity)) hp1 hq1 hk hpk
  have hsum_lo := summable_norm_btCoeff_mul_zpow (y := (δ : ℂ)) hp0 hq0 hx0
    (Complex.ofReal_ne_zero.mpr hδ.ne') hp1 hq1 hk hpk
  have hdiff_ball :
      DifferentiableOn ℂ (fun y => ∑' m : ℤ, btCoeff p q x k m * y ^ m) (Metric.ball y₀ δ) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (hsum_hi.add hsum_lo)
      (fun m => ((differentiableOn_const _).mul
        (differentiableOn_id.zpow (Or.inl fun _ hw => hw))).mono
        (Metric.ball_subset_closedBall.trans hK_sub))
      Metric.isOpen_ball fun m w hw => ?_
    have ⟨hw_lo, hw_hi⟩ := hK_norm w (Metric.ball_subset_closedBall hw)
    simp only [norm_mul, norm_zpow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 3 * δ), Real.norm_of_nonneg hδ.le]
    by_cases hm : 0 ≤ m
    · have h1 : ‖w‖ ^ m ≤ (3 * δ) ^ m := by
        rw [show m = (m.toNat : ℤ) by omega, zpow_natCast, zpow_natCast]
        exact pow_le_pow_left₀ (norm_nonneg w) hw_hi _
      exact le_trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
        (le_add_of_nonneg_right (by positivity))
    · have h1 : ‖w‖ ^ m ≤ δ ^ m := by
        rw [show m = -((-m).toNat : ℤ) by omega, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hδ _) (pow_le_pow_left₀ hδ.le hw_lo _)
      exact le_trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
        (le_add_of_nonneg_left (by positivity))
  exact (hdiff_ball.differentiableAt (Metric.ball_mem_nhds y₀ hδ)).differentiableWithinAt

/-! ### Main Theorem: Bradley–Thrush Theorem 7.5 -/

/-- Bradley–Thrush Theorem 7.5 (`arXiv:2012.06676`, Theorem `thm:jbt`, Eq. `(eq:genjbtid)`):
$$j(y; q) \sum_{n=-\infty}^\infty \frac{(-1)^n p^{n(n+1)/2} x^n}{1 - y q^{kn}} =
  \sum_{m=-\infty}^\infty \sum_{n=0}^\infty (-1)^{m+n} q^{(n-m)(n-m+1)/2}
  j(q^{-kn} x^{-1}; p) y^m.$$ -/
theorem bradleyThrush_thm7_5 {p q x y : ℂ} {k : ℕ}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hp1 : ‖p‖ < 1) (hq1 : ‖q‖ < 1) (hk : 0 < k) (hpk : ‖p * q ^ (-(k ^ 2 : ℤ))‖ < 1)
    (hy : ∀ n : ℤ, 1 - y * q ^ ((k : ℤ) * n) ≠ 0) :
    jTheta y q * (∑' n : ℤ, (-1 : ℂ) ^ n * p ^ (n * (n + 1) / 2) * x ^ n /
        (1 - y * q ^ ((k : ℤ) * n))) =
      ∑' m : ℤ, (∑' n : ℕ, (-1 : ℂ) ^ (m + (n : ℤ)) *
        q ^ (((n : ℤ) - m) * ((n : ℤ) - m + 1) / 2) *
        jTheta (q ^ (-((k : ℤ) * (n : ℤ))) * x⁻¹) p) * y ^ m := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hF_ana : AnalyticOnNhd ℂ (btSum p q x k) {0}ᶜ :=
    (differentiableOn_btSum hp1 hq1 hq0 hk).analyticOnNhd isOpen_compl_singleton
  have hG_ana : AnalyticOnNhd ℂ (fun w => ∑' m : ℤ, btCoeff p q x k m * w ^ m) {0}ᶜ :=
    (differentiableOn_btRhs hp0 hq0 hx0 hp1 hq1 hk hpk).analyticOnNhd isOpen_compl_singleton
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  have hpre : IsPreconnected ({0}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank hrank (0 : ℂ)).isPreconnected
  set r₀ : ℝ := (‖q‖ + 1) / 2 with hr₀_def
  have hr₀_lo : ‖q‖ < r₀ := by linarith
  have hr₀_hi : r₀ < 1 := by linarith
  have hr₀_pos : 0 < r₀ := lt_trans hqpos hr₀_lo
  have h0_mem : (r₀ : ℂ) ∈ ({0}ᶜ : Set ℂ) := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
  have hopen_ann : IsOpen {w : ℂ | ‖q‖ < ‖w‖ ∧ ‖w‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hmem_ann : (r₀ : ℂ) ∈ {w : ℂ | ‖q‖ < ‖w‖ ∧ ‖w‖ < 1} := by
    change ‖q‖ < ‖(r₀ : ℂ)‖ ∧ ‖(r₀ : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
    exact ⟨hr₀_lo, hr₀_hi⟩
  have hev : btSum p q x k =ᶠ[𝓝 (r₀ : ℂ)] fun w => ∑' m : ℤ, btCoeff p q x k m * w ^ m :=
    Filter.eventually_of_mem (hopen_ann.mem_nhds hmem_ann) fun w hw =>
      (btSum_eq_tsum_on_annulus hp0 hq0 hx0 hp1 hq1 hk hpk hw.1 hw.2).2
  have heq := hF_ana.eqOn_of_preconnected_of_eventuallyEq hG_ana hpre h0_mem hev hy0
  rw [← btSum_eq_lhs hq1 hq0 hy0 hy, heq]
  rfl

end

end Papers.arxiv_2012_06676
