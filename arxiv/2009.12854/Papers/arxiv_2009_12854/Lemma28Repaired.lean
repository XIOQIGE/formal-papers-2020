module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Uniqueness of a meromorphic
   function and its linear difference polynomial sharing two sets with finite weight",
   arXiv:2009.12854, https://arxiv.org/abs/2009.12854. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.Counting
public import Papers.arxiv_2009_12854.Defs
public import Papers.arxiv_2009_12854.Lemma28Local

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.Milloux
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order

/-!
# Repaired Lemma 2.8

Formalizes the repaired counting-function inequality for Lemma 2.8 restoring the
`2m` denominator-root pole terms `N_2(r, \delta_i; f)` and `N_2(r, \delta_i; L)` under
`IsPolyParamsCorrected` and standard Lean axioms.

## Main declarations

* `Papers.arxiv_2009_12854.lemma_2_8_repaired`: repaired Lemma 2.8 restoring the `2m`
  denominator-root terms `countingFnTwo f (\delta i) r` and `countingFnTwo L (\delta i) r`.

## Source correspondence

* `main.tex` (`arXiv:2009.12854v1`):
  - Lines 204--213: repaired `Lemma 2.8`.
-/

public section

open Asymptotics Filter Function MeromorphicOn Metric Polynomial Real Set Topology
open ValueDistribution

namespace Papers.arxiv_2009_12854

section RepairedLemma28

theorem ratW_comp_pole_at_f_pole {f F : ℂ → ℂ} {a b c d : ℂ} {n m : ℕ}
    (hf : IsTranscendental f) (hF_tr : IsTranscendental F) (hm : 1 ≤ m) (hn : 2 * m < n)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (hF : F = fun z ↦ ratW a b c d n m (f z))
    {z : ℂ} (hp : 0 < poleMultiplicity f z) :
    poleMultiplicity F z = (n - 2 * m) * poleMultiplicity f z := by
  let p := poleMultiplicity f z
  have hfinv_ord : meromorphicOrderAt f⁻¹ z = (p : ℤ) := by
    dsimp only [p]
    rw [poleMultiplicity_def, divisor_apply hf.meromorphic.meromorphicOn (mem_univ z)] at hp ⊢
    rw [meromorphicOrderAt_inv]
    lift meromorphicOrderAt f z to ℤ using (hf.meromorphicOrderAt_ne_top z) with k hk
    simp only [WithTop.untop₀_coe] at hp ⊢
    change ((-k : ℤ) : WithTop ℤ) = (((-k).toNat : ℕ) : ℤ)
    rw [show ((-k).toNat : ℤ) = -k by omega]
  have hfinv_tend := tendsto_zero_of_meromorphicOrderAt_pos (by rw [hfinv_ord]; exact_mod_cast hp)
  let g : ℂ → ℂ := fun w ↦ -(a⁻¹ * (b + c * (f w)⁻¹ ^ m + d * (f w)⁻¹ ^ (2 * m)))
  have hg_mero : MeromorphicAt g z :=
    ((((Meromorphic.const b z).add ((Meromorphic.const c z).mul
      ((hf.meromorphic.inv z).pow m))).add
      ((Meromorphic.const d z).mul ((hf.meromorphic.inv z).pow (2 * m)))).const_smul a⁻¹).neg
  have hg_ord0 : meromorphicOrderAt g z = 0 := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero
    hg_mero).mp ⟨-(a⁻¹ * b), neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero ha) hb), by
      have h0 : -(a⁻¹ * (b + c * (0 : ℂ) ^ m + d * (0 : ℂ) ^ (2 * m))) = -(a⁻¹ * b) := by
        simp [zero_pow (by omega : m ≠ 0), zero_pow (by omega : 2 * m ≠ 0)]
      exact h0 ▸ (((tendsto_const_nhds.add (tendsto_const_nhds.mul (hfinv_tend.pow m))).add
        (tendsto_const_nhds.mul (hfinv_tend.pow (2 * m)))).const_mul a⁻¹).neg⟩
  obtain ⟨hP_ne, hQ_ne, _, _, _⟩ :=
    ratW_polys_coprime (a := a) (b := b) (c := c) (d := d) hm hn ha hb hd
  have hinv_eq : F⁻¹ =ᶠ[codiscrete ℂ] f⁻¹ ^ (n - 2 * m) * g := by
    filter_upwards [codiscrete_ne_const hf.meromorphic hf.not_eventuallyEq_codiscrete_const 0,
      codiscrete_polynomial_comp_ne_zero hP_ne hf.meromorphic hf.not_eventuallyEq_codiscrete_const,
      codiscrete_polynomial_comp_ne_zero hQ_ne hf.meromorphic hf.not_eventuallyEq_codiscrete_const]
      with w hw _ _
    have hpow1 : f w ^ (2 * m) = f w ^ m * f w ^ m := by rw [two_mul, pow_add]
    have hpow2 : f w ^ n = f w ^ (n - 2 * m) * (f w ^ m * f w ^ m) := by
      rw [← hpow1, ← pow_add, Nat.sub_add_cancel hn.le]
    simp only [Pi.inv_apply, Pi.mul_apply, Pi.pow_apply, hF, ratW_def, inv_div, g, inv_pow]
    rw [hpow2, hpow1]; field_simp [hw, ha]
  have hFinv_ord : meromorphicOrderAt F⁻¹ z = (((n - 2 * m) * p : ℕ) : ℤ) := by
    rw [meromorphicOrderAt_congr (hinv_eq.filter_mono (nhdsNE_le_codiscrete z)),
      meromorphicOrderAt_mul ((hf.meromorphic.inv z).pow (n - 2 * m)) hg_mero, hg_ord0, add_zero,
      meromorphicOrderAt_pow (hf.meromorphic.inv z), hfinv_ord]; norm_cast
  rw [poleMultiplicity_def, divisor_apply hF_tr.meromorphic.meromorphicOn (mem_univ z),
    show meromorphicOrderAt F z = -((((n - 2 * m) * p : ℕ) : ℤ)) from by
      rw [← inv_inv F, meromorphicOrderAt_inv, hFinv_ord]]
  simp only [WithTop.untop₀_neg, WithTop.untop₀_coe, neg_neg, Int.toNat_natCast]
  rfl

private lemma ratW_comp_local_of_no_f_pole {f F : ℂ → ℂ} {a b c d : ℂ} {n m : ℕ}
    {δ : Fin (2 * m) → ℂ}
    (hf : IsTranscendental f) (hF_tr : IsTranscendental F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hδ_inj : Function.Injective δ) (hδ_ne0 : ∀ i, δ i ≠ 0)
    (hQ_fac : C b * X ^ (2 * m) + C c * X ^ m + C d = C b * ∏ i : Fin (2 * m), (X - C (δ i)))
    (hF : F = fun z ↦ ratW a b c d n m (f z)) {z₀ : ℂ} (hfp0 : poleMultiplicity f z₀ = 0) :
    (0 < zeroMultiplicity F z₀ → 0 < zeroMultiplicity f z₀) ∧
      (0 < poleMultiplicity F z₀ →
        ∃ i : Fin (2 * m), poleMultiplicity F z₀ = valueMultiplicity f (δ i) z₀) := by
  obtain ⟨u, hu_an, hu_eq⟩ :=
    (hf.meromorphic z₀).meromorphicOrderAt_nonneg_iff.mp (ord_nonneg_of_pole_zero hf hfp0)
  have hQ_eval : ∀ w : ℂ, b * w ^ (2 * m) + c * w ^ m + d = b * ∏ i : Fin (2 * m), (w - δ i) :=
    fun w ↦ by simpa [Polynomial.eval_prod] using congrArg (Polynomial.eval w) hQ_fac
  have hF_eq_u :
      F =ᶠ[𝓝[≠] z₀] (-(a • (u ^ n))) / (b • ∏ i : Fin (2 * m), (fun w ↦ u w - δ i)) :=
    hu_eq.mono fun w hw ↦ by
      simp only [hF, ratW_def, hw, hQ_eval, Pi.div_apply, Pi.neg_apply, Pi.smul_apply,
        Pi.pow_apply, smul_eq_mul, Finset.prod_apply]
  have hF_ord_eq : meromorphicOrderAt F z₀ =
      (n : WithTop ℤ) * meromorphicOrderAt u z₀ -
        ∑ i : Fin (2 * m), meromorphicOrderAt (fun w ↦ u w - δ i) z₀ := by
    rw [meromorphicOrderAt_congr hF_eq_u,
      meromorphicOrderAt_div (((hu_an.meromorphicAt.pow n).const_smul a).neg)
        ((MeromorphicAt.prod fun i _ ↦
          (hu_an.fun_sub (analyticAt_const (v := δ i))).meromorphicAt).const_smul b),
      ← meromorphicOrderAt_neg, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt ha,
      meromorphicOrderAt_pow hu_an.meromorphicAt,
      meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hb,
      meromorphicOrderAt_prod fun i _ ↦
        (hu_an.fun_sub (analyticAt_const (v := δ i))).meromorphicAt]
  have hord_f_eq : ∀ w₀ : ℂ, meromorphicOrderAt (fun w ↦ f w - w₀) z₀ =
      meromorphicOrderAt (fun w ↦ u w - w₀) z₀ := fun w₀ ↦
    meromorphicOrderAt_congr (hu_eq.mono fun w hw ↦ by simp [hw])
  have hu_nt : ∀ w₀ : ℂ, meromorphicOrderAt (fun w ↦ u w - w₀) z₀ ≠ ⊤ := fun w₀ ↦
    hord_f_eq w₀ ▸ ord_sub_const_ne_top hf.meromorphic hf.not_eventuallyEq_codiscrete_const w₀ z₀
  have hu_val_iff : ∀ w₀ : ℂ, 0 < valueMultiplicity f (w₀ : WithTop ℂ) z₀ ↔ u z₀ = w₀ := by
    intro w₀
    have hu_sub_an : AnalyticAt ℂ (fun w ↦ u w - w₀) z₀ :=
      hu_an.fun_sub (analyticAt_const (v := w₀))
    rw [valueMultiplicity_coe_eq_zeroMultiplicity, zeroMultiplicity_def,
      divisor_apply (hf.meromorphic.fun_sub (Meromorphic.const w₀)).meromorphicOn (mem_univ z₀),
      hord_f_eq w₀]
    have hnn_w := hu_sub_an.meromorphicOrderAt_nonneg
    lift meromorphicOrderAt (fun w ↦ u w - w₀) z₀ to ℤ using (hu_nt w₀) with k hk
    have hk_nn : 0 ≤ k := WithTop.coe_le_coe.mp (by simpa [← hk] using hnn_w)
    simp only [WithTop.untop₀_coe]
    exact ⟨fun hk_pos ↦ sub_eq_zero.mp (tendsto_nhds_unique
        (hu_sub_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_zero_of_meromorphicOrderAt_pos (by
          rw [← hk]; exact WithTop.coe_lt_coe.mpr (by omega)))),
      fun hu_eq0 ↦ by
        have hpos := (tendsto_zero_iff_meromorphicOrderAt_pos hu_sub_an.meromorphicAt).mp (by
          simpa [hu_eq0] using hu_sub_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        rw [← hk] at hpos; have : 0 < k := WithTop.coe_lt_coe.mp hpos; omega⟩
  have hu_ord_zero : ∀ w₀ : ℂ, u z₀ ≠ w₀ → meromorphicOrderAt (fun w ↦ u w - w₀) z₀ = 0 :=
    fun w₀ hne ↦ (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero
      (hu_an.fun_sub (analyticAt_const (v := w₀))).meromorphicAt).mp
        ⟨u z₀ - w₀, sub_ne_zero.mpr hne,
          (hu_an.fun_sub (analyticAt_const (v := w₀))).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds⟩
  refine ⟨fun hFz ↦ ?_, fun hFp ↦ ?_⟩
  · have hf0_iff : 0 < zeroMultiplicity f z₀ ↔ u z₀ = 0 := by
      have h0 := hu_val_iff 0
      rw [valueMultiplicity_coe_eq_zeroMultiplicity] at h0
      simpa using h0
    rw [hf0_iff]; by_contra hu0
    have hF_le0 : meromorphicOrderAt F z₀ ≤ 0 := by
      have hu0_ord : meromorphicOrderAt u z₀ = 0 := by simpa using hu_ord_zero 0 hu0
      rw [hF_ord_eq, hu0_ord, mul_zero]
      have hden_nn : 0 ≤ ∑ i : Fin (2 * m), meromorphicOrderAt (fun w ↦ u w - δ i) z₀ :=
        Finset.sum_nonneg fun i _ ↦
          (hu_an.fun_sub (analyticAt_const (v := δ i))).meromorphicOrderAt_nonneg
      lift ∑ i : Fin (2 * m), meromorphicOrderAt (fun w ↦ u w - δ i) z₀ to ℤ using
        (WithTop.sum_ne_top.mpr fun i _ ↦ hu_nt (δ i)) with k hk
      have hk_nn : 0 ≤ k := WithTop.coe_le_coe.mp (by simpa [← hk] using hden_nn)
      rw [zero_sub]
      exact WithTop.coe_le_coe.mpr (by omega : -k ≤ 0)
    rw [zeroMultiplicity_def, divisor_apply hF_tr.meromorphic.meromorphicOn (mem_univ z₀)] at hFz
    lift meromorphicOrderAt F z₀ to ℤ using (hF_tr.meromorphicOrderAt_ne_top z₀) with k hk
    have hk_le : k ≤ 0 := WithTop.coe_le_coe.mp (by simpa [← hk] using hF_le0)
    simp only [WithTop.untop₀_coe] at hFz; omega
  · by_cases hex : ∃ i : Fin (2 * m), u z₀ = δ i
    · obtain ⟨i, hi⟩ := hex
      have hden_eq : ∑ j : Fin (2 * m), meromorphicOrderAt (fun w ↦ u w - δ j) z₀ =
          (valueMultiplicity f (δ i : WithTop ℂ) z₀ : ℤ) := by
        rw [Finset.sum_eq_single i]
        · exact (hord_f_eq (δ i)).symm.trans (ord_eq_of_valueMultiplicity_coe_pos hf.meromorphic
            hf.not_eventuallyEq_codiscrete_const (δ i) z₀ ((hu_val_iff (δ i)).mpr hi) rfl)
        · intro j _ hji; exact hu_ord_zero (δ j) (by rw [hi]; exact hδ_inj.ne hji.symm)
        · intro h; exact absurd (Finset.mem_univ i) h
      have hF_ord_neg : meromorphicOrderAt F z₀ =
        (-(valueMultiplicity f (δ i : WithTop ℂ) z₀ : ℤ)) := by
        have hu0_ord : meromorphicOrderAt u z₀ = 0 := by
          simpa using hu_ord_zero 0 (by rw [hi]; exact hδ_ne0 i)
        rw [hF_ord_eq, hu0_ord, mul_zero, hden_eq, zero_sub]
      exact ⟨i, by rw [poleMultiplicity_def,
        divisor_apply hF_tr.meromorphic.meromorphicOn (mem_univ z₀),
        hF_ord_neg, WithTop.untop₀_neg, WithTop.untop₀_coe, neg_neg, Int.toNat_natCast]⟩
    · push Not at hex; exfalso
      have hden0 : ∑ j : Fin (2 * m), meromorphicOrderAt (fun w ↦ u w - δ j) z₀ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ hu_ord_zero (δ j) (hex j)
      have hF_nn : 0 ≤ meromorphicOrderAt F z₀ := by
        rw [hF_ord_eq, hden0, sub_zero]
        lift meromorphicOrderAt u z₀ to ℤ using (by simpa using hu_nt 0) with k hk
        have hk_nn : 0 ≤ k := WithTop.coe_le_coe.mp (by
          simpa [← hk] using hu_an.meromorphicOrderAt_nonneg)
        rw [← WithTop.coe_natCast, ← WithTop.coe_mul, ← WithTop.coe_zero]
        exact WithTop.coe_le_coe.mpr (mul_nonneg (Nat.cast_nonneg n) hk_nn)
      rw [poleMultiplicity_def, divisor_apply hF_tr.meromorphic.meromorphicOn (mem_univ z₀)] at hFp
      have := WithTop.untop₀_nonneg.mpr hF_nn; omega

private lemma nonTargetDerivCountingFn_le_ramification {F : ℂ → ℂ} (hF : Meromorphic F)
    (S : Finset ℂ) {r : ℝ} (hr : 1 ≤ r) :
    nonTargetDerivCountingFn F S r ≤ logCounting (deriv F) 0 r -
        ∑ b ∈ S, (logCounting F (b : WithTop ℂ) r - truncatedLogCounting F (b : WithTop ℂ) r) := by
  classical
  have hdiv : nonTargetDerivDivisor F S +
      ∑ b ∈ S, ((targetDivisor F (b : WithTop ℂ)) - (targetDivisor F (b : WithTop ℂ)).truncate₁) ≤
        (divisor (deriv F) univ)⁺ := fun z₀ ↦ by
    simp only [Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_sum,
      Function.locallyFinsuppWithin.coe_sub, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
      nonTargetDerivDivisor_apply]
    split_ifs with hcond
    · have hsum0 : ∑ b ∈ S, (targetDivisor F (b : WithTop ℂ) z₀ -
            (targetDivisor F (b : WithTop ℂ)).truncate₁ z₀) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by
          have htb : targetDivisor F (b : WithTop ℂ) z₀ = 0 := by
            rw [targetDivisor_coe, Function.locallyFinsuppWithin.posPart_apply, posPart_def]
            have := hcond.2.2 b hb; omega
          rw [htb, Function.locallyFinsuppWithin.truncate₁,
            Function.locallyFinsuppWithin.truncate_apply, htb]; simp
      rw [hsum0, add_zero, Function.locallyFinsuppWithin.posPart_apply, posPart_def]
      have := hcond.1; omega
    · rw [zero_add]
      simpa only [Function.locallyFinsuppWithin.coe_sum, Function.locallyFinsuppWithin.coe_sub,
        Finset.sum_apply, Pi.sub_apply, targetDivisor_coe] using
        sum_divisor_sub_truncate_le_divisor_deriv hF S z₀
  have hlog := Function.locallyFinsuppWithin.logCounting_le hdiv hr
  rw [map_add, map_sum, Pi.add_apply, Finset.sum_apply, ← nonTargetDerivCountingFn_def,
    ← logCounting_zero] at hlog
  have hsum_eq : (∑ b ∈ S, (targetDivisor F (b : WithTop ℂ) -
        (targetDivisor F (b : WithTop ℂ)).truncate₁).logCounting r) =
      ∑ b ∈ S, (logCounting F (b : WithTop ℂ) r - truncatedLogCounting F (b : WithTop ℂ) r) :=
    Finset.sum_congr rfl fun b _ ↦ by
      rw [map_sub, Pi.sub_apply, targetDivisor_coe, ← logCounting_coe, ← truncatedLogCounting_coe]
  rw [hsum_eq] at hlog; linarith

theorem countingFn_coe_le_characteristic_top_add {F : ℂ → ℂ} (hF : Meromorphic F) (a₀ : ℂ) :
    ∃ K : ℝ, ∀ r : ℝ, countingFn F (a₀ : WithTop ℂ) r ≤ characteristic F ⊤ r + K := by
  set h : ℂ → ℂ := fun z ↦ F z - a₀
  have hh : Meromorphic h := hF.fun_sub (Meromorphic.const a₀)
  have hchar : characteristic F (a₀ : WithTop ℂ) = characteristic h⁻¹ ⊤ := by
    simp only [characteristic]; congr 1
    · ext r; simp [h, proximity_coe, proximity_top]
    · rw [logCounting_coe_eq_logCounting_sub_const_zero, ← logCounting_inv]; rfl
  refine ⟨Real.posLog ‖a₀‖ + Real.log 2 +
    max |Real.log ‖h 0‖| |Real.log ‖meromorphicTrailingCoeffAt h 0‖|, fun r ↦ ?_⟩
  have hNT : countingFn F (a₀ : WithTop ℂ) r ≤ characteristic F (a₀ : WithTop ℂ) r := by
    rw [countingFn_def]; exact le_add_of_nonneg_left (proximity_nonneg _)
  have hsh := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := a₀) (r := r) hF)).1
  have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le hh (R := r))).1
  have hchar_r : characteristic F (a₀ : WithTop ℂ) r = characteristic h⁻¹ ⊤ r :=
    congrFun hchar r
  dsimp [h] at hinv ⊢
  linarith

private lemma isSmallError_of_isBigO_one {f : ℂ → ℂ} (hf : IsTranscendental f) {g : ℝ → ℝ}
    (hO : g =O[atTop] (1 : ℝ → ℝ)) : IsSmallError f g := by
  obtain ⟨C, hC⟩ := hO.bound
  refine IsSmallError.of_isBigO_log hf (IsBigO.of_bound (max C 0) ?_)
  filter_upwards [hC, eventually_ge_atTop (Real.exp 1)] with r hr hre
  rw [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hr
  have hlog1 : 1 ≤ Real.log r := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hre
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log r)]
  nlinarith [le_max_left C 0, le_max_right C 0]

private lemma pole_fnH_divisor_le {a b c d : ℂ} {n m : ℕ} {f L F G : ℂ → ℂ}
    {β : Fin m → ℂ} {δ : Fin (2 * m) → ℂ}
    (hm1 : 1 ≤ m) (h2mn : 2 * m < n) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hd0 : d ≠ 0)
    (hδ_inj : Function.Injective δ) (hδ_ne0 : ∀ i, δ i ≠ 0)
    (hQ_fac : C b * X ^ (2 * m) + C c * X ^ m + C d = C b * ∏ i : Fin (2 * m), (X - C (δ i)))
    (hf : IsTranscendental f) (hL : IsTranscendental L)
    (hF_tr : IsTranscendental F) (hG_tr : IsTranscendental G)
    (hF : F = fun z ↦ ratW a b c d n m (f z)) (hG : G = fun z ↦ ratW a b c d n m (L z))
    (hFG1_0 : SharesValue F G 1 0) (hfL0 : SharesValue f L ⊤ 0) :
    let S_F : Finset ℂ := {0, 1} ∪ Finset.image β Finset.univ
    (divisor (fnH F G) univ)⁻ ≤
      reducedFilterDivisor (2 ≤ ·) (targetDivisor F 0) +
      reducedFilterDivisor (2 ≤ ·) (targetDivisor G 0) +
      (∑ i : Fin (2 * m), reducedFilterDivisor (2 ≤ ·) (targetDivisor f (δ i : WithTop ℂ))) +
      (∑ i : Fin (2 * m), reducedFilterDivisor (2 ≤ ·) (targetDivisor L (δ i : WithTop ℂ))) +
      (∑ j : Fin m, reducedFilterDivisor (2 ≤ ·) (targetDivisor F (β j : WithTop ℂ))) +
      (∑ j : Fin m, reducedFilterDivisor (2 ≤ ·) (targetDivisor G (β j : WithTop ℂ))) +
      diffMultDivisor F G 1 + diffMultDivisor f L ⊤ +
      nonTargetDerivDivisor F S_F + nonTargetDerivDivisor G S_F := by
  classical
  intro S_F z₀
  rw [show (divisor (fnH F G) univ)⁻ z₀ = (poleMultiplicity (fnH F G) z₀ : ℤ) by
    rw [poleMultiplicity_def, Function.locallyFinsuppWithin.negPart_apply, negPart_def]; omega]
  simp only [Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_sum,
    Finset.sum_apply, Pi.add_apply]
  have h0F := reducedFilterDivisor_nonneg (2 ≤ ·) (targetDivisor F 0) z₀
  have h0G := reducedFilterDivisor_nonneg (2 ≤ ·) (targetDivisor G 0) z₀
  have hδF : 0 ≤ ∑ i : Fin (2 * m), reducedFilterDivisor (2 ≤ ·) (targetDivisor f (δ i)) z₀ :=
    Finset.sum_nonneg fun _ _ ↦ reducedFilterDivisor_nonneg _ _ z₀
  have hδG : 0 ≤ ∑ i : Fin (2 * m), reducedFilterDivisor (2 ≤ ·) (targetDivisor L (δ i)) z₀ :=
    Finset.sum_nonneg fun _ _ ↦ reducedFilterDivisor_nonneg _ _ z₀
  have hβF : 0 ≤ ∑ j : Fin m, reducedFilterDivisor (2 ≤ ·) (targetDivisor F (β j)) z₀ :=
    Finset.sum_nonneg fun _ _ ↦ reducedFilterDivisor_nonneg _ _ z₀
  have hβG : 0 ≤ ∑ j : Fin m, reducedFilterDivisor (2 ≤ ·) (targetDivisor G (β j)) z₀ :=
    Finset.sum_nonneg fun _ _ ↦ reducedFilterDivisor_nonneg _ _ z₀
  have hd_nn : ∀ (g₁ g₂ : ℂ → ℂ) (a : WithTop ℂ), 0 ≤ diffMultDivisor g₁ g₂ a z₀ :=
    fun _ _ _ ↦ by simp only [diffMultDivisor_apply]; split_ifs <;> omega
  have hnt_nn : ∀ g : ℂ → ℂ, 0 ≤ nonTargetDerivDivisor g S_F z₀ :=
    fun _ ↦ by simp only [nonTargetDerivDivisor_apply]; split_ifs <;> omega
  have hsh_top := (sharesValue_zero_iff f L ⊤).mp hfL0 z₀
  have hsh_one := (sharesValue_zero_iff F G 1).mp hFG1_0 z₀
  have hshared : ∀ (kF kG : ℤ), (kF : ℂ) ≠ 0 → (kG : ℂ) ≠ 0 →
      meromorphicOrderAt (fun w ↦ F w - 1) z₀ = (kF : WithTop ℤ) →
      meromorphicOrderAt (fun w ↦ G w - 1) z₀ = (kG : WithTop ℤ) →
      poleMultiplicity (fnH F G) z₀ = if kF = kG then 0 else 1 := fun kF kG hkF hkG hoF hoG ↦ by
    obtain ⟨AF, hAF, hAF_eq⟩ := hTermL_principal_of_orders hF_tr.meromorphic hkF hoF
    obtain ⟨AG, hAG, hAG_eq⟩ := hTermL_principal_of_orders hG_tr.meromorphic hkG hoG
    rw [poleMultiplicity_of_principal_part (c := (kG : ℂ) - (kF : ℂ))
      (meromorphic_fnH hF_tr.meromorphic hG_tr.meromorphic) (hAF.sub hAG)
      (hAF_eq.mp (hAG_eq.mono fun z hzG hzF ↦ by
        simp only [fnH_eq_sub_hTermL, hzF, hzG, Pi.sub_apply]; ring))]
    have hiff : ((kG : ℂ) - (kF : ℂ) = 0) ↔ kF = kG := by
      rw [sub_eq_zero]
      exact ⟨fun h ↦ (Int.cast_injective h).symm, fun h ↦ by rw [h]⟩
    simp [hiff]
  by_cases hfp : 0 < poleMultiplicity f z₀
  · have hfp' : 0 < valueMultiplicity f ⊤ z₀ := by rwa [valueMultiplicity_top_eq_poleMultiplicity]
    have hLp : 0 < poleMultiplicity L z₀ := by
      have := hsh_top.mp hfp'; rwa [valueMultiplicity_top_eq_poleMultiplicity] at this
    have hFp := ratW_comp_pole_at_f_pole hf hF_tr hm1 h2mn ha0 hb0 hd0 hF hfp
    have hGp := ratW_comp_pole_at_f_pole hL hG_tr hm1 h2mn ha0 hb0 hd0 hG hLp
    have hFp_pos : 0 < valueMultiplicity F ⊤ z₀ := by
      rw [valueMultiplicity_top_eq_poleMultiplicity, hFp]
      exact Nat.mul_pos (by omega) hfp
    have hGp_pos : 0 < valueMultiplicity G ⊤ z₀ := by
      rw [valueMultiplicity_top_eq_poleMultiplicity, hGp]
      exact Nat.mul_pos (by omega) hLp
    rw [hshared (-(valueMultiplicity F ⊤ z₀ : ℤ)) (-(valueMultiplicity G ⊤ z₀ : ℤ))
      (Int.cast_ne_zero.mpr (by omega)) (Int.cast_ne_zero.mpr (by omega))
      (meromorphicOrderAt_sub_one_at_pole hF_tr.meromorphic
        hF_tr.not_eventuallyEq_codiscrete_const hFp_pos)
      (meromorphicOrderAt_sub_one_at_pole hG_tr.meromorphic
        hG_tr.not_eventuallyEq_codiscrete_const hGp_pos)]
    split_ifs with hceq
    · simp only [Nat.cast_zero]; linarith [hd_nn F G 1, hd_nn f L ⊤, hnt_nn F, hnt_nn G]
    · have hdm1 : diffMultDivisor f L ⊤ z₀ = 1 := by
        rw [diffMultDivisor_apply]
        split_ifs with h
        · rfl
        · refine absurd ⟨hfp', fun heq ↦ hceq ?_⟩ h
          simp only [valueMultiplicity_top_eq_poleMultiplicity] at heq ⊢
          rw [hFp, hGp, heq]
      simp only [Nat.cast_one]; linarith [hd_nn F G 1, hnt_nn F, hnt_nn G]
  · have hfp0 : poleMultiplicity f z₀ = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hfp)
    have hLp0 : poleMultiplicity L z₀ = 0 := by_contra fun hne ↦ hfp <| by
      have := hsh_top.mpr (by rwa [valueMultiplicity_top_eq_poleMultiplicity, Nat.pos_iff_ne_zero])
      rwa [valueMultiplicity_top_eq_poleMultiplicity] at this
    by_cases hF1 : 0 < valueMultiplicity F 1 z₀
    · have hG1 : 0 < valueMultiplicity G 1 z₀ := hsh_one.mp hF1
      rw [hshared (valueMultiplicity F 1 z₀ : ℤ) (valueMultiplicity G 1 z₀ : ℤ)
        (Int.cast_ne_zero.mpr (by omega)) (Int.cast_ne_zero.mpr (by omega))
        (ord_eq_of_valueMultiplicity_coe_pos hF_tr.meromorphic
          hF_tr.not_eventuallyEq_codiscrete_const 1 z₀ hF1 (by simp))
        (ord_eq_of_valueMultiplicity_coe_pos hG_tr.meromorphic
          hG_tr.not_eventuallyEq_codiscrete_const 1 z₀ hG1 (by simp))]
      split_ifs with hceq
      · simp only [Nat.cast_zero]; linarith [hd_nn F G 1, hd_nn f L ⊤, hnt_nn F, hnt_nn G]
      · have hdm1 : diffMultDivisor F G 1 z₀ = 1 := by
          rw [diffMultDivisor_apply]
          split_ifs with h
          · rfl
          · exact absurd ⟨hF1, fun heq ↦ hceq (by rw [heq])⟩ h
        simp only [Nat.cast_one]; linarith [hd_nn f L ⊤, hnt_nn F, hnt_nn G]
    · have hF10 : valueMultiplicity F 1 z₀ = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hF1)
      have hG10 : valueMultiplicity G 1 z₀ = 0 :=
        by_contra fun hne ↦ hF1 (hsh_one.mpr (Nat.pos_of_ne_zero hne))
      have hle_sum : (poleMultiplicity (fnH F G) z₀ : ℤ) ≤
          (poleMultiplicity (hTermL F) z₀ : ℤ) + (poleMultiplicity (hTermL G) z₀ : ℤ) := by
        exact_mod_cast (by
          have hneg : poleMultiplicity (-hTermL G) z₀ = poleMultiplicity (hTermL G) z₀ := by
            rw [poleMultiplicity_def, poleMultiplicity_def,
              divisor_apply (meromorphic_hTermL hG_tr.meromorphic).neg.meromorphicOn (mem_univ z₀),
              divisor_apply (meromorphic_hTermL hG_tr.meromorphic).meromorphicOn (mem_univ z₀),
              ← meromorphicOrderAt_neg]
          rw [fnH_eq_sub_hTermL, show (fun z ↦ hTermL F z - hTermL G z) = hTermL F + (-hTermL G)
            from funext fun z ↦ sub_eq_add_neg _ _]
          exact (poleMultiplicity_add_le (meromorphic_hTermL hF_tr.meromorphic)
            (meromorphic_hTermL hG_tr.meromorphic).neg z₀).trans (by rw [hneg]))
      have hbd_side : ∀ {g H : ℂ → ℂ}, IsTranscendental g → IsTranscendental H →
          (H = fun z ↦ ratW a b c d n m (g z)) →
          poleMultiplicity g z₀ = 0 → valueMultiplicity H 1 z₀ = 0 →
          (poleMultiplicity (hTermL H) z₀ : ℤ) ≤
            reducedFilterDivisor (2 ≤ ·) (targetDivisor H 0) z₀ +
            (∑ i : Fin (2 * m), reducedFilterDivisor (2 ≤ ·) (targetDivisor g (δ i)) z₀) +
            (∑ j : Fin m, reducedFilterDivisor (2 ≤ ·) (targetDivisor H (β j)) z₀) +
            nonTargetDerivDivisor H S_F z₀ := fun {g H} hg hH_tr hH_eq hgp0 hH10 ↦ by
        have h0H := reducedFilterDivisor_nonneg (2 ≤ ·) (targetDivisor H 0) z₀
        have hδg : 0 ≤ ∑ i : Fin (2 * m), reducedFilterDivisor (2 ≤ ·) (targetDivisor g (δ i)) z₀ :=
          Finset.sum_nonneg fun _ _ ↦ reducedFilterDivisor_nonneg _ _ z₀
        have hβH : 0 ≤ ∑ j : Fin m, reducedFilterDivisor (2 ≤ ·) (targetDivisor H (β j)) z₀ :=
          Finset.sum_nonneg fun _ _ ↦ reducedFilterDivisor_nonneg _ _ z₀
        have hntH := hnt_nn H
        by_cases hHp : 0 < poleMultiplicity H z₀
        · rw [poleMultiplicity_hTermL_at_pole hH_tr hHp]; split_ifs with hHp1
          · simp only [Nat.cast_zero]; linarith
          · obtain ⟨i, hi⟩ := (ratW_comp_local_of_no_f_pole hg hH_tr ha0 hb0
              hδ_inj hδ_ne0 hQ_fac hH_eq hgp0).2 hHp
            have hge2 : 2 ≤ valueMultiplicity g (δ i) z₀ := by omega
            have hsum_ge : 1 ≤ ∑ l : Fin (2 * m),
                reducedFilterDivisor (2 ≤ ·) (targetDivisor g (δ l)) z₀ :=
              (reducedFilterDivisor_ge_two_eq_one hge2).symm.trans_le
                (Finset.single_le_sum (fun l _ ↦ reducedFilterDivisor_nonneg _ _ z₀)
                  (Finset.mem_univ i))
            simp only [Nat.cast_one]; linarith
        · have hHtop0 : valueMultiplicity H ⊤ z₀ = 0 := by
            rw [valueMultiplicity_top_eq_poleMultiplicity]
            exact Nat.eq_zero_of_le_zero (not_lt.mp hHp)
          linarith [poleMultiplicity_hTermL_le_of_non_pole_non_one hH_tr β z₀ hHtop0 hH10]
      linarith [hbd_side hf hF_tr hF hfp0 hF10, hbd_side hL hG_tr hG hLp0 hG10,
        hd_nn F G 1, hd_nn f L ⊤]

private lemma proximity_hTermL_small {F : ℂ → ℂ} (hF : IsTranscendental F) :
    ∃ R : ℝ → ℝ, IsSmallError F R ∧ ∀ r : ℝ, proximity (hTermL F) ⊤ r ≤ R r := by
  have hdd_sm : IsSmallError F (fun r ↦ proximity (fun z ↦ deriv (deriv F) z / deriv F z) ⊤ r) := by
    obtain ⟨E₁, _, _, hE₁_lt, C, _, hEC⟩ :=
      exists_measurableSet_volume_lt_top_proximity_logDeriv_le hF.meromorphic.deriv
    obtain ⟨_, ⟨E₂, hE₂, hS⟩, hder⟩ :=
      PaperLib.ValueDistribution.characteristic_deriv_le_two_mul_add hF
    have hlogT : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa [rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    have hlim : Tendsto (fun r : ℝ ↦ C * (Real.log 3 + Real.log (characteristic F ⊤ r) +
        Real.log r + 1) / characteristic F ⊤ r) atTop (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := Real.log 3 + 1).div_atTop
        hF.tendsto_characteristic_top_atTop).add
        (hlogT.comp hF.tendsto_characteristic_top_atTop)).add hF.2.2
      have h1' := h1.const_mul C
      simp only [add_zero, mul_zero] at h1'
      refine h1'.congr fun r ↦ ?_
      simp only [Function.comp_apply, div_eq_mul_inv]
      ring
    refine ⟨E₁ ∪ E₂, hasZeroUpperDensity_union (hasZeroUpperDensity_of_measure_ne_top hE₁_lt.ne)
      hE₂, fun ε hε ↦ ?_⟩
    obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hlim ε hε
    filter_upwards [eventually_ge_atTop (max 1 R₀), hF.2.1, hder, hS 1 zero_lt_one,
      hF.tendsto_characteristic_top_atTop.eventually_ge_atTop 1] with r hr hT_pos _ hSr hT1 hrE
    have hr1 : 1 ≤ r := (le_max_left 1 R₀).trans hr
    have hT_le : characteristic (deriv F) ⊤ r ≤ 3 * characteristic F ⊤ r := by
      have := (abs_le.mp (hSr fun h ↦ hrE (Or.inr h))).2; linarith
    have hpl_le : posLog (characteristic (deriv F) ⊤ r) ≤
      Real.log 3 + Real.log (characteristic F ⊤ r) := by
      have hnn_dF : 0 ≤ characteristic (deriv F) ⊤ r :=
        characteristic_nonneg (f := deriv F) (a := ⊤) hr1
      have h1 := (posLog_le_posLog (by linarith [hnn_dF]) hT_le).trans posLog_mul
      rw [posLog_eq_log (by norm_num : (1 : ℝ) ≤ |3|),
        posLog_eq_log (x := characteristic F ⊤ r) (by rw [abs_of_nonneg hT_pos.le]; exact hT1)]
        at h1
      exact h1
    have hp := (hEC hr1 fun h ↦ hrE (Or.inl h)).1
    rw [show logDeriv (deriv F) = fun z ↦ deriv (deriv F) z / deriv F z from
      funext fun z ↦ logDeriv_apply (deriv F) z] at hp
    have hdist := hR₀ r ((le_max_right 1 R₀).trans hr)
    rw [Real.dist_eq, sub_zero] at hdist; rw [abs_of_nonneg (proximity_nonneg r)]
    exact (hp.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))).trans
      ((div_lt_iff₀ hT_pos).mp ((le_abs_self _).trans_lt hdist)).le
  have hsub_tr : IsTranscendental (fun z ↦ F z - 1) := by
    let K : ℝ := posLog ‖(1 : ℂ)‖ + Real.log 2
    have hbd := fun r ↦
      abs_characteristic_sub_characteristic_shift_le (a₀ := (1 : ℂ)) (r := r) hF.meromorphic
    refine ⟨hF.meromorphic.fun_sub (Meromorphic.const 1),
      (hF.tendsto_characteristic_top_atTop.eventually_gt_atTop K).mono fun r hr ↦ by
        linarith [(abs_le.mp (hbd r)).2],
      squeeze_zero_norm' (a := fun r ↦ 2 * (Real.log r / characteristic F ⊤ r)) ?_
        (by simpa using hF.2.2.const_mul 2)⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hF.tendsto_characteristic_top_atTop.eventually_ge_atTop (2 * K + 1)] with r hr1 hrT
    have hK0 : 0 ≤ K := add_nonneg posLog_nonneg (Real.log_nonneg one_le_two)
    have hlow : characteristic F ⊤ r / 2 ≤ characteristic (fun z ↦ F z - 1) ⊤ r := by
      linarith [(abs_le.mp (hbd r)).2]
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg hr1) (by linarith))]
    exact (div_le_div_of_nonneg_left (Real.log_nonneg hr1) (by linarith) hlow).trans_eq
      (by field_simp [(by linarith : characteristic F ⊤ r ≠ 0)])
  have hsm1 : IsSmallError F (fun r ↦ proximity (fun z ↦ deriv F z / (F z - 1)) ⊤ r) := by
    have h1 := PaperLib.ValueDistribution.proximity_deriv_div_isSmallError hsub_tr
    simp only [deriv_sub_const] at h1
    rw [isSmallError_def] at h1 ⊢; obtain ⟨E, hE, hbd⟩ := h1; refine ⟨E, hE, fun ε hε ↦ ?_⟩
    filter_upwards [hbd (ε / 2) (by positivity),
      hF.tendsto_characteristic_top_atTop.eventually_ge_atTop (posLog ‖(1 : ℂ)‖ + Real.log 2)]
      with r hr hT hrE
    have hsh :=
      (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := (1 : ℂ)) (r := r)
        hF.meromorphic)).1
    exact (hr hrE).trans (by nlinarith)
  refine ⟨fun r ↦ proximity (fun z ↦ deriv (deriv F) z / deriv F z) ⊤ r +
      proximity (fun z ↦ deriv F z / (F z - 1)) ⊤ r + (posLog 2 + Real.log 2),
    (hdd_sm.add hsm1).add (IsSmallError.of_const hF _), fun r ↦ ?_⟩
  have hadd : proximity ((fun z ↦ deriv (deriv F) z / deriv F z) +
      fun z ↦ -(2 * deriv F z / (F z - 1))) ⊤ r ≤
      proximity (fun z ↦ deriv (deriv F) z / deriv F z) ⊤ r +
      proximity (fun z ↦ -(2 * deriv F z / (F z - 1))) ⊤ r + Real.log 2 :=
    proximity_add_top_le (hF.meromorphic.deriv.deriv.div hF.meromorphic.deriv)
      ((((Meromorphic.const 2).mul hF.meromorphic.deriv).div
        (hF.meromorphic.fun_sub (Meromorphic.const 1))).neg) r
  have hEq : (fun z ↦ deriv (deriv F) z / deriv F z) +
      (fun z ↦ -(2 * deriv F z / (F z - 1))) = hTermL F :=
    funext fun z ↦ by rw [hTermL_def, Pi.add_apply]; ring
  rw [hEq] at hadd
  have hneg : proximity (fun z ↦ -(2 * deriv F z / (F z - 1))) ⊤ r =
      proximity ((fun _ : ℂ ↦ (2 : ℂ)) * fun z ↦ deriv F z / (F z - 1)) ⊤ r := by
    simp only [proximity_top, Pi.mul_apply, norm_neg, mul_div_assoc']
  have hmul : proximity ((fun _ : ℂ ↦ (2 : ℂ)) * fun z ↦ deriv F z / (F z - 1)) ⊤ r ≤
      proximity (fun _ : ℂ ↦ (2 : ℂ)) ⊤ r +
      proximity (fun z ↦ deriv F z / (F z - 1)) ⊤ r :=
    proximity_mul_top_le (Meromorphic.const (2 : ℂ))
      (hF.meromorphic.deriv.div (hF.meromorphic.fun_sub (Meromorphic.const 1))) r
  have h2 : proximity (fun _ : ℂ ↦ (2 : ℂ)) ⊤ r = posLog 2 := by simp [proximity_const]
  rw [hneg] at hadd; linarith

private lemma lemma_2_1_tr {F G : ℂ → ℂ} (hF : IsTranscendental F) (hG : IsTranscendental G)
    (h1 : SharesValue F G 1 1) (hH : ¬ fnH F G =ᶠ[codiscrete ℂ] 0) :
    ∃ R₁ R₂ : ℝ → ℝ, IsSmallError F R₁ ∧ IsSmallError G R₂ ∧
      ∀ᶠ r in atTop, countingFnPred F 1 (· = 1) r ≤ countingFn (fnH F G) ⊤ r + R₁ r + R₂ r := by
  have hvm_iff : ∀ z : ℂ, valueMultiplicity F 1 z = 1 ↔ valueMultiplicity G 1 z = 1 := fun z ↦ by
    have hsh := (sharesValue_iff F G 1 1).mp h1 z
    change truncatedMult ((1 : ℕ) : WithTop ℕ) (valueMultiplicity F 1 z) =
      truncatedMult ((1 : ℕ) : WithTop ℕ) (valueMultiplicity G 1 z) at hsh
    rw [truncatedMult_coe, truncatedMult_coe] at hsh; omega
  have hH_mero := meromorphic_fnH hF.meromorphic hG.meromorphic
  have hsimp : ∀ {H : ℂ → ℂ} {z₀ : ℂ}, Meromorphic H → meromorphicOrderAt (fun w ↦ H w - 1) z₀ = 1 →
      ∃ A : ℂ → ℂ, AnalyticAt ℂ A z₀ ∧ A z₀ = 0 ∧
        hTermL H =ᶠ[𝓝[≠] z₀] fun z ↦ (-2 : ℂ) * (z - z₀)⁻¹ + A z := fun {H z₀} hm hord ↦ by
    obtain ⟨u, hu_an, hu0, hu_eq⟩ :=
      (meromorphicOrderAt_eq_int_iff ((hm.fun_sub (Meromorphic.const 1)) z₀)).mp hord
    let φ : ℂ → ℂ := fun w ↦ 1 + (w - z₀) * u w
    let ψ : ℂ → ℂ := fun w ↦ u w + (w - z₀) * deriv u w
    let A : ℂ → ℂ :=
      fun w ↦ (2 * deriv u w + (w - z₀) * deriv (deriv u) w) / ψ w - 2 * deriv u w / u w
    refine ⟨A, (((analyticAt_const.mul hu_an.deriv).add
      ((analyticAt_id.sub analyticAt_const).mul hu_an.deriv.deriv)).div
      (by dsimp only [ψ]; fun_prop) (by simpa [ψ] using hu0)).sub
      ((analyticAt_const.mul hu_an.deriv).div hu_an hu0), by simp [A, ψ, sub_self], ?_⟩
    have hH_nh : H =ᶠ[𝓝[≠] z₀] φ := hu_eq.mono fun w hw ↦ by
      have hw' : H w - 1 = (w - z₀) * u w := by simpa using hw
      dsimp only [φ]; linear_combination hw'
    have hφ_d : deriv φ =ᶠ[𝓝 z₀] ψ := hu_an.eventually_analyticAt.mono fun w hwu ↦ by
      simpa [φ, ψ] using ((((hasDerivAt_id w).sub_const z₀).mul
        hwu.differentiableAt.hasDerivAt).const_add 1).deriv
    have hψ_d : ∀ᶠ w in 𝓝 z₀, deriv ψ w = 2 * deriv u w + (w - z₀) * deriv (deriv u) w :=
      hu_an.eventually_analyticAt.mono fun w hwu ↦ by
        have hadd := (hwu.differentiableAt.hasDerivAt.add
          (((hasDerivAt_id w).sub_const z₀).mul hwu.deriv.differentiableAt.hasDerivAt)).deriv
        change deriv ψ w = _ at hadd; rw [hadd]; simp only [id_eq]; ring
    have hdH := (EventuallyEq.nhdsNE_deriv hH_nh).trans (hφ_d.filter_mono nhdsWithin_le_nhds)
    have hddH := (EventuallyEq.nhdsNE_deriv hdH).trans (hψ_d.filter_mono nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, hH_nh, hdH, hddH,
      (hu_an.continuousAt.eventually_ne hu0).filter_mono nhdsWithin_le_nhds] with
        w hne hwH hwd hwdd hwu0
    rw [hTermL_def, hwdd, hwd, hwH]; dsimp only [A, φ]; rw [add_sub_cancel_left]
    have h2 : 2 * ψ w / ((w - z₀) * u w) = 2 * (w - z₀)⁻¹ + 2 * deriv u w / u w := by
      dsimp only [ψ]
      have hsub : w - z₀ ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hsub, hwu0]
    rw [h2]; ring
  have hdiv_le : filterDivisor (· = 1) (targetDivisor F 1) ≤ (divisor (fnH F G) univ)⁺ := by
    classical
    intro z; simp only [filterDivisor_apply, Function.locallyFinsuppWithin.posPart_apply]
    split_ifs with hcond
    · have h1F : valueMultiplicity F 1 z = 1 := valueMultiplicity_def F 1 z ▸ hcond.2
      obtain ⟨AF, hAF_an, hAF0, hF_exp⟩ := hsimp hF.meromorphic (by
        simpa using ord_eq_of_valueMultiplicity_coe_pos hF.meromorphic
          hF.not_eventuallyEq_codiscrete_const 1 z Nat.one_pos h1F)
      obtain ⟨AG, hAG_an, hAG0, hG_exp⟩ := hsimp hG.meromorphic (by
        simpa using ord_eq_of_valueMultiplicity_coe_pos hG.meromorphic
          hG.not_eventuallyEq_codiscrete_const 1 z Nat.one_pos ((hvm_iff z).mp h1F))
      have hsub_an := hAF_an.fun_sub hAG_an
      have hord_pos : 0 < meromorphicOrderAt (fnH F G) z := by
        have hsub_eq : fnH F G =ᶠ[𝓝[≠] z] fun w ↦ AF w - AG w :=
          hF_exp.mp (hG_exp.mono fun w hwG hwF ↦ by
            simp only [fnH_eq_sub_hTermL, hwF, hwG]; ring)
        rw [meromorphicOrderAt_congr hsub_eq, hsub_an.meromorphicOrderAt_eq]
        have hne0 := mt hsub_an.analyticOrderAt_eq_zero.mp (not_not.mpr (by rw [hAF0, hAG0,
          sub_zero]))
        cases ho : analyticOrderAt (fun w ↦ AF w - AG w) z with
        | top => simp
        | coe k => simp [Nat.pos_of_ne_zero (by simpa [ho] using hne0)]
      lift meromorphicOrderAt (fnH F G) z to ℤ using (fun htop ↦
        hH (hH_mero.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)) with k hk
      have hk0 : (0 : ℤ) < k := WithTop.coe_lt_coe.mp (by simpa [← hk] using hord_pos)
      rw [show targetDivisor F 1 z = 1 by rw [← int_cast_valueMultiplicity F 1 z, h1F]; rfl,
        posPart_def, divisor_apply hH_mero.meromorphicOn (mem_univ z), ← hk,
          WithTop.untop₀_coe]; omega
    · exact posPart_nonneg (divisor (fnH F G) univ) z
  obtain ⟨RF, hRF_sm, hRF_le⟩ := proximity_hTermL_small hF
  obtain ⟨RG, hRG_sm, hRG_le⟩ := proximity_hTermL_small hG
  set C_H := max |Real.log ‖fnH F G 0‖| |Real.log ‖meromorphicTrailingCoeffAt (fnH F G) 0‖|
  refine ⟨fun r ↦ RF r + Real.log 2 + C_H, RG,
    (hRF_sm.add (IsSmallError.of_const hF _)).add (IsSmallError.of_const hF _), hRG_sm,
    (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ ?_⟩
  have hN_le : countingFnPred F 1 (· = 1) r ≤ logCounting (fnH F G) 0 r := by
    rw [countingFnPred_def,
      logCounting_zero]; exact Function.locallyFinsuppWithin.logCounting_le hdiv_le hr
  have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le hH_mero (R := r))).1
  have hch_inv : characteristic (fnH F G)⁻¹ ⊤ r =
      proximity (fnH F G)⁻¹ ⊤ r + logCounting (fnH F G) 0 r := by
        simp [characteristic, logCounting_inv]
  have hch : characteristic (fnH F G) ⊤ r = proximity (fnH F G) ⊤ r + countingFn (fnH F G) ⊤ r := by
    rw [countingFn_def]; rfl
  have hadd : proximity (hTermL F + (-hTermL G)) ⊤ r ≤
      proximity (hTermL F) ⊤ r + proximity (-hTermL G) ⊤ r + Real.log 2 :=
    proximity_add_top_le (meromorphic_hTermL hF.meromorphic)
      (meromorphic_hTermL hG.meromorphic).neg r
  have hEq : hTermL F + (-hTermL G) = fnH F G :=
    funext fun z ↦ by simp only [fnH_eq_sub_hTermL, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
  rw [hEq] at hadd
  have hneg : proximity (-hTermL G) ⊤ r = proximity (hTermL G) ⊤ r := by simp [proximity_top]
  have hpm_nn : 0 ≤ proximity (fnH F G)⁻¹ ⊤ r := proximity_nonneg r
  linarith [hRF_le r, hRG_le r]

private lemma lemma_2_2_tr {F G : ℂ → ℂ} {t : ℕ} (ht : 1 ≤ t)
    (h1 : SharesValue F G 1 (t : WithTop ℕ)) {r : ℝ} (hr : 1 ≤ r) :
    reducedCountingFn F 1 r + reducedCountingFn G 1 r - countingFnPred F 1 (· = 1) r +
        ((t : ℝ) - 1 / 2) * diffMultCountingFn F G 1 r ≤
      (1 / 2) * (countingFn F 1 r + countingFn G 1 r) := by
  classical
  have hsh : ∀ z : ℂ, min (valueMultiplicity F 1 z) (t + 1) =
    min (valueMultiplicity G 1 z) (t + 1) :=
    fun z ↦ by simpa [truncatedMult_coe] using (sharesValue_iff F G 1 (t : WithTop ℕ)).mp h1 z
  let D₁ : Function.locallyFinsupp ℂ ℤ := (targetDivisor F 1).truncate₁ +
    (targetDivisor G 1).truncate₁ - filterDivisor (· = 1) (targetDivisor F 1)
  have hD_le : (2 : ℤ) • D₁ + (2 * (t : ℤ) - 1) • diffMultDivisor F G 1 ≤
      targetDivisor F 1 + targetDivisor G 1 := fun z ↦ by
    simp only [D₁, Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_sub,
      Function.locallyFinsuppWithin.coe_zsmul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul, Int.cast_id]
    have hsh_z := hsh z
    generalize hp_eq : valueMultiplicity F 1 z = p at hsh_z
    generalize hq_eq : valueMultiplicity G 1 z = q at hsh_z
    have hFp : targetDivisor F 1 z = (p : ℤ) := by rw [← hp_eq, ← int_cast_valueMultiplicity]
    have hGq : targetDivisor G 1 z = (q : ℤ) := by rw [← hq_eq, ← int_cast_valueMultiplicity]
    have htr : ∀ (g : ℂ → ℂ) (k : ℕ), targetDivisor g 1 z = k →
        (targetDivisor g 1).truncate₁ z = if k = 0 then 0 else 1 := fun g k hk ↦ by
      rw [Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_apply,
        hk]; cases k <;> simp
    have hf1 : filterDivisor (· = 1) (targetDivisor F 1) z = if p = 1 then 1 else 0 := by
      by_cases hp1 : p = 1 <;> simp [filterDivisor_apply, hFp, hp1]
    rw [htr F p hFp, htr G q hGq, hf1, hFp, hGq, diffMultDivisor_apply, hp_eq, hq_eq]
    have : p = q ∨ (t + 1 ≤ p ∧ t + 1 ≤ q) := by omega
    split_ifs <;> omega
  have hlog := Function.locallyFinsuppWithin.logCounting_le hD_le hr
  simp only [D₁, map_add, map_sub, map_zsmul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hlog
  simp only [zsmul_eq_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_one, ← reducedCountingFn_eq_truncate, ← countingFnPred_def,
    ← diffMultCountingFn_def, ← countingFn_eq_targetDivisor] at hlog
  linarith

/-- **Repaired Lemma 2.8** (`\label{2.8}`, `main.tex:204--206`): under `IsPolyParamsCorrected`,
restores the `2m` denominator-root terms `N_2(r, \delta_i; f)` and `N_2(r, \delta_i; L)` for the
`2m` simple roots `\delta_1, \dots, \delta_{2m}` of `b z^{2m} + c z^m + d = 0`. -/
theorem lemma_2_8_repaired
    {a b c d : ℂ} {n m t k : ℕ}
    {f L F G : ℂ → ℂ} {ω β : Fin m → ℂ} {δ : Fin (2 * m) → ℂ}
    (hp : IsPolyParamsCorrected a b c d n m) (ht : 2 ≤ t)
    (hω_inj : Function.Injective ω)
    (hω_root : ∀ z : ℂ, IsOmegaRoot c d n m z ↔ ∃ j : Fin m, ω j = z)
    (hβ_eq : ∀ j : Fin m, β j = a / gammaValCorrected b c n m (ω j))
    (hδ_inj : Function.Injective δ)
    (hδ_root : ∀ z : ℂ, b * z ^ (2 * m) + c * z ^ m + d = 0 ↔ ∃ i : Fin (2 * m), δ i = z)
    (hf : IsTranscendental f) (hL : IsTranscendental L)
    (hF : F = fun z ↦ ratW a b c d n m (f z)) (hG : G = fun z ↦ ratW a b c d n m (L z))
    (hH : ¬ (fnH F G =ᶠ[codiscrete ℂ] 0))
    (hFG1 : SharesValue F G 1 (t : WithTop ℕ)) (hfLk : SharesValue f L ⊤ (k : WithTop ℕ)) :
    ∃ (S₁ S₂ : ℝ → ℝ), IsSmallError f S₁ ∧ IsSmallError L S₂ ∧
      ∀ᶠ r : ℝ in atTop,
        (n : ℝ) * ((m : ℝ) + 1 / 2) * (characteristic f ⊤ r + characteristic L ⊤ r) ≤
          2 * (reducedCountingFn f 0 r + reducedCountingFn L 0 r) +
            reducedCountingFn f ⊤ r + reducedCountingFn L ⊤ r +
            (∑ i : Fin (2 * m), countingFnTwo f (δ i : WithTop ℂ) r) +
            (∑ i : Fin (2 * m), countingFnTwo L (δ i : WithTop ℂ) r) +
            (∑ j : Fin m, countingFnTwo F (β j : WithTop ℂ) r) +
            (∑ j : Fin m, countingFnTwo G (β j : WithTop ℂ) r) +
            diffMultCountingFn f L ⊤ r -
            ((t : ℝ) - 3 / 2) * diffMultCountingFn F G 1 r + S₁ r + S₂ r := by
  classical
  rcases (isPolyParamsCorrected_def a b c d n m).mp hp with ⟨hm1, h2mn, _, ha0, hb0, _, hd0, _, _,
    _⟩
  obtain ⟨hβ_inj, hβ_ne⟩ := beta_inj_and_ne hp hω_inj hω_root hβ_eq
  obtain ⟨hδ_ne0, hQ_fac⟩ := denom_poly_fac_of_roots hm1 hb0 hd0 hδ_inj hδ_root
  obtain ⟨hF_tr, hF_val, hF_sm⟩ := ratW_comp_valiron hf hm1 h2mn ha0 hb0 hd0 hF
  obtain ⟨hG_tr, hG_val, hG_sm⟩ := ratW_comp_valiron hL hm1 h2mn ha0 hb0 hd0 hG
  set S_F : Finset ℂ := {0, 1} ∪ Finset.image β Finset.univ
  have hS_disj : Disjoint ({0, 1} : Finset ℂ) (Finset.image β Finset.univ) := by
    rw [Finset.disjoint_left]; intro x hx hβx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hβx
    obtain ⟨j, rfl⟩ := hβx; rcases hx with h0 | h1 <;> [exact (hβ_ne j).1 h0; exact (hβ_ne j).2 h1]
  have hS_card : (S_F.card : ℝ) = (m : ℝ) + 2 := by
    have hcard : S_F.card = m + 2 := by
      rw [Finset.card_union_of_disjoint hS_disj, Finset.card_pair zero_ne_one,
        Finset.card_image_of_injective _ hβ_inj, Finset.card_univ, Fintype.card_fin]
      omega
    exact_mod_cast hcard
  have hsum_S_F : ∀ (H : ℂ → ℂ) (r : ℝ), ∑ b ∈ S_F, truncatedLogCounting H (b : WithTop ℂ) r =
      reducedCountingFn H 0 r + reducedCountingFn H 1 r +
        ∑ j : Fin m, reducedCountingFn H (β j : WithTop ℂ) r := fun H r ↦ by
    rw [Finset.sum_union hS_disj, Finset.sum_pair zero_ne_one,
      Finset.sum_image (fun i _ j _ h ↦ hβ_inj h)]; simp [reducedCountingFn_def]
  obtain ⟨R_smtF, hR_smtF, hsmtF⟩ := secondMainTheorem_ramification_isSmallError hF_tr S_F
  obtain ⟨R_smtG, hR_smtG, hsmtG⟩ := secondMainTheorem_ramification_isSmallError hG_tr S_F
  obtain ⟨R_21F, R_21G, hR_21F, hR_21G, h21⟩ := lemma_2_1_tr hF_tr hG_tr
    (hFG1.mono (by exact_mod_cast (by omega : 1 ≤ t))) hH
  obtain ⟨K_1F, hK_1F⟩ := countingFn_coe_le_characteristic_top_add hF_tr.meromorphic 1
  obtain ⟨K_1G, hK_1G⟩ := countingFn_coe_le_characteristic_top_add hG_tr.meromorphic 1
  have hdiv_H := pole_fnH_divisor_le (β := β) hm1 h2mn ha0 hb0 hd0 hδ_inj hδ_ne0 hQ_fac
    hf hL hF_tr hG_tr hF hG (hFG1.mono (by simp)) (hfLk.mono (by simp))
  have hzero_tr : ∀ {g H : ℂ → ℂ}, IsTranscendental g → IsTranscendental H →
      (H = fun z ↦ ratW a b c d n m (g z)) →
      (targetDivisor H 0).truncate₁ ≤ (targetDivisor g 0).truncate₁ :=
    fun {g H} hg hH_tr hH_eq z₀ ↦ by
      simp only [Function.locallyFinsuppWithin.truncate₁,
        Function.locallyFinsuppWithin.truncate_apply]
      have hH_nn : 0 ≤ targetDivisor H 0 z₀ := targetDivisor_nonneg H 0 z₀
      have hg_nn : 0 ≤ targetDivisor g 0 z₀ := targetDivisor_nonneg g 0 z₀
      by_cases hHz : 0 < targetDivisor H 0 z₀
      · have hHz' : 0 < zeroMultiplicity H z₀ := by
          have h1 := (valueMultiplicity_pos_iff H 0 z₀).mpr hHz
          rw [← WithTop.coe_zero, valueMultiplicity_coe_eq_zeroMultiplicity] at h1
          simpa using h1
        have hgp0 : poleMultiplicity g z₀ = 0 := by_contra fun hne ↦ by
          have hHp := ratW_comp_pole_at_f_pole hg hH_tr hm1 h2mn ha0 hb0 hd0 hH_eq
            (Nat.pos_of_ne_zero hne)
          have h0 := valueMultiplicity_eq_zero_of_ne_of_pos hH_tr.meromorphic
            (WithTop.top_ne_coe (a := (0 : ℂ)))
            (by rw [valueMultiplicity_top_eq_poleMultiplicity, hHp]
                exact Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hne))
          rw [valueMultiplicity_coe_eq_zeroMultiplicity] at h0
          simp only [sub_zero] at h0; change zeroMultiplicity H z₀ = 0 at h0; omega
        have : 0 < targetDivisor g 0 z₀ := by
          rw [← valueMultiplicity_pos_iff, ← WithTop.coe_zero,
            valueMultiplicity_coe_eq_zeroMultiplicity]
          simpa using
            (ratW_comp_local_of_no_f_pole hg hH_tr ha0 hb0 hδ_inj hδ_ne0 hQ_fac hH_eq hgp0).1 hHz'
        omega
      · omega
  have hpole_tr : ∀ {g H : ℂ → ℂ}, IsTranscendental g → IsTranscendental H →
      (H = fun z ↦ ratW a b c d n m (g z)) → (targetDivisor H ⊤).truncate₁ ≤
        (targetDivisor g ⊤).truncate₁ +
          ∑ i : Fin (2 * m), (targetDivisor g (δ i : WithTop ℂ)).truncate₁ :=
    fun {g H} hg hH_tr hH_eq z₀ ↦ by
      simp only [Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_sum,
        Pi.add_apply, Finset.sum_apply, Function.locallyFinsuppWithin.truncate₁,
        Function.locallyFinsuppWithin.truncate_apply]
      have hH_nn : 0 ≤ targetDivisor H ⊤ z₀ := targetDivisor_nonneg H ⊤ z₀
      have hg_nn : 0 ≤ targetDivisor g ⊤ z₀ := targetDivisor_nonneg g ⊤ z₀
      have hnn_sum : 0 ≤ ∑ i : Fin (2 * m), min (targetDivisor g (δ i : WithTop ℂ) z₀) 1 :=
        Finset.sum_nonneg fun i _ ↦ le_min (targetDivisor_nonneg g (δ i : WithTop ℂ) z₀) zero_le_one
      by_cases hHp : 0 < targetDivisor H ⊤ z₀
      · have hHp' : 0 < poleMultiplicity H z₀ := by
          rw [← valueMultiplicity_top_eq_poleMultiplicity, valueMultiplicity_pos_iff]; exact hHp
        by_cases hgp : 0 < poleMultiplicity g z₀
        · have : 0 < targetDivisor g ⊤ z₀ := by
            rw [← valueMultiplicity_pos_iff, valueMultiplicity_top_eq_poleMultiplicity]; exact hgp
          omega
        · obtain ⟨i, hi⟩ := (ratW_comp_local_of_no_f_pole hg hH_tr ha0 hb0
            hδ_inj hδ_ne0 hQ_fac hH_eq (Nat.eq_zero_of_le_zero (not_lt.mp hgp))).2 hHp'
          have : 0 < targetDivisor g (δ i : WithTop ℂ) z₀ := by
            rw [← valueMultiplicity_pos_iff]; omega
          have : 1 ≤ ∑ l : Fin (2 * m), min (targetDivisor g (δ l : WithTop ℂ) z₀) 1 :=
            (by omega : (1 : ℤ) ≤ min (targetDivisor g (δ i : WithTop ℂ) z₀) 1).trans
              (Finset.single_le_sum (fun l _ ↦ le_min
                (targetDivisor_nonneg g (δ l : WithTop ℂ) z₀) zero_le_one) (Finset.mem_univ i))
          omega
      · omega
  set E_valF : ℝ → ℝ :=
    fun r ↦ ((m : ℝ) + 1 / 2) * ((n : ℝ) * characteristic f ⊤ r - characteristic F ⊤ r)
  set E_valG : ℝ → ℝ :=
    fun r ↦ ((m : ℝ) + 1 / 2) * ((n : ℝ) * characteristic L ⊤ r - characteristic G ⊤ r)
  set S₁ : ℝ → ℝ := fun r ↦ R_smtF r + R_21F r + (1 / 2) * K_1F + E_valF r
  set S₂ : ℝ → ℝ := fun r ↦ R_smtG r + R_21G r + (1 / 2) * K_1G + E_valG r
  refine ⟨S₁, S₂,
    (((hF_sm hR_smtF).add (hF_sm hR_21F)).add (IsSmallError.of_const hf _)).add
      ((isSmallError_of_isBigO_one hf (by simpa only [neg_sub] using hF_val.neg_left)).const_mul _),
    (((hG_sm hR_smtG).add (hG_sm hR_21G)).add (IsSmallError.of_const hL _)).add
      ((isSmallError_of_isBigO_one hL (by simpa only [neg_sub] using hG_val.neg_left)).const_mul _),
    ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hsmtF, hsmtG, h21] with r hr1 hsmtF_r hsmtG_r h21_r
  have hntdF := nonTargetDerivCountingFn_le_ramification hF_tr.meromorphic S_F hr1
  have hntdG := nonTargetDerivCountingFn_le_ramification hG_tr.meromorphic S_F hr1
  rw [hS_card, hsum_S_F F r, ← reducedCountingFn_def F ⊤] at hsmtF_r
  rw [hS_card, hsum_S_F G r, ← reducedCountingFn_def G ⊤] at hsmtG_r
  have h22 := lemma_2_2_tr (by omega : 1 ≤ t) hFG1 hr1
  have hK1F_r : countingFn F 1 r ≤ characteristic F ⊤ r + K_1F := by
    simpa [WithTop.coe_one] using hK_1F r
  have hK1G_r : countingFn G 1 r ≤ characteristic G ⊤ r + K_1G := by
    simpa [WithTop.coe_one] using hK_1G r
  have hH_le := Function.locallyFinsuppWithin.logCounting_le hdiv_H hr1
  rw [show (divisor (fnH F G) univ)⁻.logCounting r = countingFn (fnH F G) ⊤ r by
    rw [countingFn_def, logCounting_top]] at hH_le
  simp only [map_add, map_sum, Pi.add_apply, Finset.sum_apply,
    ← reducedCountingFnPred_def, ← diffMultCountingFn_def, ← nonTargetDerivCountingFn_def] at hH_le
  have hF0_le : reducedCountingFn F 0 r ≤ reducedCountingFn f 0 r := by
    rw [reducedCountingFn_eq_truncate, reducedCountingFn_eq_truncate]
    exact Function.locallyFinsuppWithin.logCounting_le (hzero_tr hf hF_tr hF) hr1
  have hG0_le : reducedCountingFn G 0 r ≤ reducedCountingFn L 0 r := by
    rw [reducedCountingFn_eq_truncate, reducedCountingFn_eq_truncate]
    exact Function.locallyFinsuppWithin.logCounting_le (hzero_tr hL hG_tr hG) hr1
  have hF0_2 := reducedCountingFnPred_le_reducedCountingFn F 0 (2 ≤ ·) hr1
  have hG0_2 := reducedCountingFnPred_le_reducedCountingFn G 0 (2 ≤ ·) hr1
  have hFtop_le := Function.locallyFinsuppWithin.logCounting_le (hpole_tr hf hF_tr hF) hr1
  have hGtop_le := Function.locallyFinsuppWithin.logCounting_le (hpole_tr hL hG_tr hG) hr1
  simp only [map_add, map_sum, Pi.add_apply, Finset.sum_apply,
    ← reducedCountingFn_eq_truncate] at hFtop_le hGtop_le
  have hsum_two : ∀ {ι : Type} (H : ℂ → ℂ) (v : ι → ℂ) [Fintype ι],
      (∑ i : ι, reducedCountingFn H (v i : WithTop ℂ) r) +
        (∑ i : ι, reducedCountingFnPred H (v i : WithTop ℂ) (2 ≤ ·) r) =
      ∑ i : ι, countingFnTwo H (v i : WithTop ℂ) r := fun H v _ ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (countingFnTwo_def _ _ _).symm
  have hsum_δf := hsum_two f δ; have hsum_δL := hsum_two L δ
  have hsum_βF := hsum_two F β; have hsum_βG := hsum_two G β
  have hlin : (n : ℝ) * ((m : ℝ) + 1 / 2) * (characteristic f ⊤ r + characteristic L ⊤ r) =
      ((m : ℝ) + 2 - 1) * characteristic F ⊤ r + ((m : ℝ) + 2 - 1) * characteristic G ⊤ r -
        (1 / 2) * (characteristic F ⊤ r + characteristic G ⊤ r) + E_valF r + E_valG r := by
    dsimp only [E_valF, E_valG]; ring
  have htdiff : ((t : ℝ) - 1 / 2) * diffMultCountingFn F G 1 r - diffMultCountingFn F G 1 r =
      ((t : ℝ) - 3 / 2) * diffMultCountingFn F G 1 r := by ring
  dsimp only [S₁, S₂]; linarith

end RepairedLemma28

end Papers.arxiv_2009_12854
