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

import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.Milloux
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order
import Papers.arxiv_2009_12854.Lemma28Repaired
import Papers.arxiv_2009_12854.LemmasAux
import Papers.arxiv_2009_12854.PolyClaims

/-!
# Case 1 (`H ≡ 0`) of Repaired Theorem 1.1

Formalizes Case 1 of repaired Theorem 1.1 (`main.tex`,
`arXiv:2009.12854v1`): under `IsPolyParamsCorrected`, proves
`fnH (W ∘ f) (W ∘ L) =ᶠ[codiscrete ℂ] 0` for meromorphic transcendental functions when `2m + 6 ≤ n`
and for entire transcendental functions when `2m + 5 ≤ n`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2009_12854.theorem_1_1_case1_fnH_eq_zero`: Case 1 of repaired Theorem 1.1 for
  meromorphic transcendental functions when `2m + 6 ≤ n`.
* `Papers.arxiv_2009_12854.theorem_1_1_case1_fnH_eq_zero_entire`: sharper entire-function
  Case 1 of repaired Theorem 1.1 when `2m + 5 ≤ n`.

## Source correspondence

* `main.tex` (`arXiv:2009.12854v1`):
  - Lines 294--316: repaired Case 1 (`H ≡ 0`) of `Theorem 1.1`.
-/

public section

open Asymptotics Filter Function MeromorphicOn Metric Polynomial Real Set Topology
open ValueDistribution

namespace Papers.arxiv_2009_12854

/-! ### Local Order Helpers, Upper Bound on `N_2(β_j; F)`, and `V ≡ 0 ⇒ H ≡ 0` -/

section Theorem11Case1

private lemma ord_sub_const_ne_top_c1 {f : ℂ → ℂ} (hf : Meromorphic f)
    (hnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (a z : ℂ) :
    meromorphicOrderAt (fun w ↦ f w - a) z ≠ ⊤ := fun ht ↦ hnc ⟨a,
  (((hf.fun_sub (Meromorphic.const a)).exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp
    ⟨z, ht⟩).mono fun _ hw ↦ sub_eq_zero.mp hw⟩

private lemma ord_nonneg_of_pole_zero_c1 {f : ℂ → ℂ} (hf : IsTranscendental f) {z : ℂ}
    (hp : poleMultiplicity f z = 0) : 0 ≤ meromorphicOrderAt f z := by
  rw [poleMultiplicity_def, divisor_apply hf.meromorphic.meromorphicOn (mem_univ z)] at hp
  lift meromorphicOrderAt f z to ℤ using (hf.meromorphicOrderAt_ne_top z) with k hk
  simp only [WithTop.untop₀_coe] at hp; exact_mod_cast (by omega : 0 ≤ k)

private lemma countingFnTwo_ratW_beta_le {a b c d : ℂ} {n m : ℕ} {f F : ℂ → ℂ} {ω₀ : ℂ}
    (hp : IsPolyParamsCorrected a b c d n m) (hω : IsOmegaRoot c d n m ω₀)
    (hf : IsTranscendental f) (hF : F = fun z ↦ ratW a b c d n m (f z)) :
    let β₀ : ℂ := a / gammaValCorrected b c n m ω₀
    ∃ C : ℝ, ∀ᶠ r : ℝ in atTop,
      countingFnTwo F (β₀ : WithTop ℂ) r ≤ ((n : ℝ) - 1) * characteristic f ⊤ r + C := by
  intro β₀
  rcases (isPolyParamsCorrected_def a b c d n m).mp hp with ⟨hm1, h2mn, _, ha0, hb0, _, hd0, _, _,
    _⟩
  obtain ⟨hF_tr, _, _⟩ := ratW_comp_valiron hf hm1 h2mn ha0 hb0 hd0 hF
  set γ : ℂ := gammaValCorrected b c n m ω₀
  set Q_β : ℂ[X] := C γ * X ^ n + C b * X ^ (2 * m) + C c * X ^ m + C d
  obtain ⟨hγ_ne, _, ⟨R, hR_eq⟩, _, hrat_eq⟩ := ratW_sub_betaCorrected_eq hp hω
  have hR_eq' : Q_β = (X - C ω₀) ^ 3 * R := hR_eq
  have hQβ_lead : (C γ * X ^ n : ℂ[X]).natDegree = n := natDegree_C_mul_X_pow n γ hγ_ne
  have hQβ_deg : Q_β.natDegree = n := by
    rw [show Q_β = C γ * X ^ n + (C b * X ^ (2 * m) + C c * X ^ m + C d) by simp [Q_β, add_assoc],
      natDegree_add_eq_left_of_natDegree_lt (by
        rw [hQβ_lead]
        exact (natDegree_add_le _ _).trans_lt (max_lt
          ((natDegree_add_le _ _).trans_lt (max_lt
            ((natDegree_C_mul_X_pow_le _ _).trans_lt (by omega))
            ((natDegree_C_mul_X_pow_le _ _).trans_lt (by omega))))
          (by simpa using (by omega : 0 < n)))), hQβ_lead]
  have hR_ne : R ≠ 0 := fun h0 ↦ by
    have : Q_β = 0 := by rw [hR_eq', h0, mul_zero]
    rw [this, natDegree_zero] at hQβ_deg; omega
  have hR_deg : R.natDegree = n - 3 := by
    have h1 := congrArg Polynomial.natDegree hR_eq'
    rw [hQβ_deg, Polynomial.natDegree_mul (pow_ne_zero 3 (Polynomial.X_sub_C_ne_zero ω₀)) hR_ne,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h1; omega
  have hdiv : maskDivisor (fun k ↦ (min k 2 : ℤ)) (targetDivisor F (β₀ : WithTop ℂ)) ≤
      (2 : ℕ) • (targetDivisor f (ω₀ : WithTop ℂ)).truncate₁ +
        targetDivisor (fun z ↦ R.eval (f z)) 0 := fun z₀ ↦ by
    simp only [maskDivisor_apply, Function.locallyFinsuppWithin.coe_add,
      Function.locallyFinsuppWithin.coe_nsmul, Pi.add_apply, nsmul_eq_mul,
      Function.locallyFinsuppWithin.truncate₁]
    have hω_nn : 0 ≤ targetDivisor f (ω₀ : WithTop ℂ) z₀ :=
      targetDivisor_nonneg f (ω₀ : WithTop ℂ) z₀
    have hR_nn : 0 ≤ targetDivisor (fun z ↦ R.eval (f z)) 0 z₀ :=
      targetDivisor_nonneg (fun z ↦ R.eval (f z)) 0 z₀
    have htr_nn : 0 ≤ min (targetDivisor f (ω₀ : WithTop ℂ) z₀) 1 := le_min hω_nn zero_le_one
    split_ifs with hpos
    · have hFβ_pos : 0 < valueMultiplicity F (β₀ : WithTop ℂ) z₀ :=
        (valueMultiplicity_pos_iff F (β₀ : WithTop ℂ) z₀).mpr hpos
      have hfp0 : poleMultiplicity f z₀ = 0 := by_contra fun hne ↦ by
        have hFp := ratW_comp_pole_at_f_pole hf hF_tr hm1 h2mn ha0 hb0 hd0 hF
          (Nat.pos_of_ne_zero hne)
        have := valueMultiplicity_eq_zero_of_ne_of_pos hF_tr.meromorphic
          (WithTop.top_ne_coe (a := β₀))
          (by rw [valueMultiplicity_top_eq_poleMultiplicity, hFp]
              exact Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hne))
        omega
      obtain ⟨u, hu_an, hu_eq⟩ :=
        (hf.meromorphic z₀).meromorphicOrderAt_nonneg_iff.mp (ord_nonneg_of_pole_zero_c1 hf hfp0)
      set D_poly : ℂ[X] := C b * X ^ (2 * m) + C c * X ^ m + C d
      have hD_eval : ∀ w, D_poly.eval (u w) = b * u w ^ (2 * m) + c * u w ^ m + d :=
        fun w ↦ by simp [D_poly]
      have hD_an : AnalyticAt ℂ (fun w ↦ D_poly.eval (u w)) z₀ := by
        have h1 : AnalyticAt ℂ (fun w ↦ b * u w ^ (2 * m) + c * u w ^ m + d) z₀ :=
          ((analyticAt_const.mul (hu_an.pow (2 * m))).add
            (analyticAt_const.mul (hu_an.pow m))).add analyticAt_const
        simpa only [← hD_eval] using h1
      have hD_ne0 : D_poly.eval (u z₀) ≠ 0 := fun hD0 ↦ by
        have hu0 : u z₀ ≠ 0 := fun h0 ↦ hd0 (by
          simpa [D_poly, h0, zero_pow (by omega : 2 * m ≠ 0), zero_pow (by omega : m ≠
            0)] using hD0)
        have hFinv_pos :=
          (tendsto_zero_iff_meromorphicOrderAt_pos (hF_tr.meromorphic.inv z₀)).mp <| by
          have hq : Tendsto (fun w ↦ (b * u w ^ (2 * m) + c * u w ^ m + d) / -(a * u w ^ n))
              (𝓝[≠] z₀) (𝓝 (D_poly.eval (u z₀) / -(a * u z₀ ^ n))) :=
            ((hD_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr hD_eval).div
              ((tendsto_const_nhds.mul
                ((hu_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).pow n)).neg)
              (neg_ne_zero.mpr (mul_ne_zero ha0 (pow_ne_zero n hu0)))
          rw [hD0, zero_div] at hq
          exact hq.congr' (hu_eq.mono fun w hw ↦ by simp [hF, ratW_def, hw, inv_div])
        rw [meromorphicOrderAt_inv] at hFinv_pos
        lift meromorphicOrderAt F z₀ to ℤ using (hF_tr.meromorphicOrderAt_ne_top z₀) with k hk
        have : 0 < -k := WithTop.coe_lt_coe.mp
          (show (0 : WithTop ℤ) < ((-k : ℤ) : WithTop ℤ) from hFinv_pos)
        have := valueMultiplicity_eq_zero_of_ne_of_pos hF_tr.meromorphic
          (WithTop.top_ne_coe (a := β₀))
          (by rw [valueMultiplicity_top_eq_poleMultiplicity, poleMultiplicity_def,
                divisor_apply hF_tr.meromorphic.meromorphicOn (mem_univ z₀), ← hk,
                WithTop.untop₀_coe]; omega)
        omega
      by_cases huω : u z₀ = ω₀
      · have hu_sub_eq : (fun w ↦ f w - ω₀) =ᶠ[𝓝[≠] z₀] fun w ↦ u w - ω₀ :=
          hu_eq.mono fun w hw ↦ by simp [hw]
        have hu_sub_an : AnalyticAt ℂ (fun w ↦ u w - ω₀) z₀ := hu_an.sub analyticAt_const
        have hω_pos : 0 < targetDivisor f (ω₀ : WithTop ℂ) z₀ := by
          rw [targetDivisor_coe, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
            divisor_apply (hf.meromorphic.fun_sub (Meromorphic.const ω₀)).meromorphicOn
              (mem_univ z₀),
            meromorphicOrderAt_congr hu_sub_eq]
          have hpos_u : 0 < meromorphicOrderAt (fun w ↦ u w - ω₀) z₀ :=
            (tendsto_zero_iff_meromorphicOrderAt_pos hu_sub_an.meromorphicAt).mp (by
              simpa [huω] using hu_sub_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          have hnt := ord_sub_const_ne_top_c1 hf.meromorphic
            hf.not_eventuallyEq_codiscrete_const ω₀ z₀
          rw [meromorphicOrderAt_congr hu_sub_eq] at hnt
          lift meromorphicOrderAt (fun w ↦ u w - ω₀) z₀ to ℤ using hnt with k hk
          have : 0 < k := WithTop.coe_lt_coe.mp hpos_u; simp only [WithTop.untop₀_coe]; omega
        have hmin2 : ((min (targetDivisor F (β₀ : WithTop ℂ) z₀).toNat 2 : ℕ) : ℤ) ≤ 2 := by
          exact_mod_cast Nat.min_le_right _ 2
        have htr1 : min (targetDivisor f (ω₀ : WithTop ℂ) z₀) 1 = 1 := min_eq_right (by omega)
        change _ ≤ (2 : ℤ) * min (targetDivisor f (ω₀ : WithTop ℂ) z₀) 1 + _
        rw [htr1]; omega
      · let pref : ℂ → ℂ := fun w ↦ -(a * (u w - ω₀) ^ 3) / (γ * D_poly.eval (u w))
        have hpref_an : AnalyticAt ℂ pref z₀ :=
          ((analyticAt_const.mul ((hu_an.sub analyticAt_const).pow 3)).neg).div
            (analyticAt_const.mul hD_an) (mul_ne_zero hγ_ne hD_ne0)
        have hFβ_nh : (fun w ↦ F w - β₀) =ᶠ[𝓝[≠] z₀] fun w ↦ pref w * R.eval (f w) := by
          filter_upwards [hu_eq,
            (hD_an.continuousAt.eventually_ne hD_ne0).filter_mono nhdsWithin_le_nhds] with w hw hDw
          have hDw' : b * u w ^ (2 * m) + c * u w ^ m + d ≠ 0 := by simpa [D_poly] using hDw
          simp only [hF]
          rw [hw]
          have h1 := hrat_eq (u w) hDw'
          have hQ_ev : Q_β.eval (u w) = (u w - ω₀) ^ 3 * R.eval (u w) := by
            simpa using congrArg (Polynomial.eval (u w)) hR_eq'
          have hD_ev : D_poly.eval (u w) = b * u w ^ (2 * m) + c * u w ^ m + d := by
            simp [D_poly]
          dsimp only [β₀, γ, Q_β, pref] at h1 hQ_ev ⊢
          rw [hD_ev, h1, hQ_ev]; field_simp [hγ_ne, hDw']
        have hRf_m : Meromorphic (fun w ↦ R.eval (f w)) :=
          meromorphic_polynomial_comp R hf.meromorphic
        have htd_eq : targetDivisor F (β₀ : WithTop ℂ) z₀ =
            targetDivisor (fun w ↦ R.eval (f w)) 0 z₀ := by
          rw [targetDivisor_coe, targetDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
            Function.locallyFinsuppWithin.posPart_apply,
            divisor_apply (hF_tr.meromorphic.fun_sub (Meromorphic.const β₀)).meromorphicOn
              (mem_univ z₀),
            divisor_apply hRf_m.meromorphicOn (mem_univ z₀), meromorphicOrderAt_congr hFβ_nh,
            show (fun w ↦ pref w * R.eval (f w)) = pref * (fun w ↦ R.eval (f w)) from rfl,
            meromorphicOrderAt_mul hpref_an.meromorphicAt (hRf_m z₀),
            (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hpref_an.meromorphicAt).mp
              ⟨pref z₀, div_ne_zero
                (neg_ne_zero.mpr (mul_ne_zero ha0 (pow_ne_zero 3 (sub_ne_zero.mpr huω))))
                (mul_ne_zero hγ_ne hD_ne0),
                hpref_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩,
            zero_add]
        have hmin_le : ((min (targetDivisor F (β₀ : WithTop ℂ) z₀).toNat 2 : ℕ) : ℤ) ≤
            targetDivisor F (β₀ : WithTop ℂ) z₀ :=
          le_trans (b := ((targetDivisor F (β₀ : WithTop ℂ) z₀).toNat : ℤ))
            (by exact_mod_cast Nat.min_le_left _ 2) (by rw [Int.toNat_of_nonneg hpos.le])
        change _ ≤ (2 : ℤ) * min (targetDivisor f (ω₀ : WithTop ℂ) z₀) 1 + _
        omega
    · change (0 : ℤ) ≤ (2 : ℤ) * min (targetDivisor f (ω₀ : WithTop ℂ) z₀) 1 + _
      omega
  obtain ⟨K_ω, hK_ω⟩ := countingFn_coe_le_characteristic_top_add hf.meromorphic ω₀
  obtain ⟨K_R, hK_R⟩ := countingFn_coe_le_characteristic_top_add
    (meromorphic_polynomial_comp R hf.meromorphic) 0
  obtain ⟨C_R, _, hC_R⟩ := exists_abs_characteristic_polynomial_comp_sub_le hR_ne hf.meromorphic
  refine ⟨2 * K_ω + K_R + C_R, (eventually_ge_atTop (1 : ℝ)).mono fun r hr1 ↦ ?_⟩
  have hlog := Function.locallyFinsuppWithin.logCounting_le hdiv hr1
  rw [← countingFnTwo_eq_min_two, map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul,
    ← reducedCountingFn_eq_truncate, ← countingFn_eq_targetDivisor, Nat.cast_ofNat] at hlog
  have hω_le : reducedCountingFn f (ω₀ : WithTop ℂ) r ≤ characteristic f ⊤ r + K_ω :=
    reducedCountingFn_def f _ ▸ (truncatedLogCounting_le hr1).trans
      (by simpa [countingFn_def] using hK_ω r)
  have hR0_le : countingFn (fun z ↦ R.eval (f z)) 0 r ≤
      characteristic (fun z ↦ R.eval (f z)) ⊤ r + K_R := by simpa [WithTop.coe_zero] using hK_R r
  have hR_val := (abs_le.mp (hC_R r)).2
  rw [hR_deg, Nat.cast_sub (by omega : 3 ≤ n)] at hR_val; norm_num at hR_val; linarith

private lemma fnH_eq_zero_of_fnV_eq_zero {F G : ℂ → ℂ} (hF : IsTranscendental F)
    (hG : IsTranscendental G) (hV : fnV F G =ᶠ[codiscrete ℂ] 0) :
    fnH F G =ᶠ[codiscrete ℂ] 0 := by
  let u : ℂ → ℂ := fun z ↦ 1 - (F z)⁻¹
  let v : ℂ → ℂ := fun z ↦ 1 - (G z)⁻¹
  let r : ℂ → ℂ := u / v
  have hr_mero : Meromorphic r :=
    ((Meromorphic.const 1).fun_sub hF.meromorphic.inv).fun_div
      ((Meromorphic.const 1).fun_sub hG.meromorphic.inv)
  have hcod : ∀ {H : ℂ → ℂ}, IsTranscendental H →
      ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ H z ∧ H z ≠ 0 ∧ H z ≠ 1 := fun {H} hH ↦ by
    have hAn : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ H z :=
      (hH.meromorphic.meromorphicOn (s := univ)).analyticAt_mem_codiscreteWithin
    exact (hAn.and ((codiscrete_ne_const hH.meromorphic hH.not_eventuallyEq_codiscrete_const 0).and
      (codiscrete_ne_const hH.meromorphic hH.not_eventuallyEq_codiscrete_const 1))).mono
      fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩
  have hcodF := hcod hF; have hcodG := hcod hG
  have huv_ne : ∀ {H : ℂ → ℂ} {z : ℂ}, H z ≠ 0 → H z ≠ 1 → 1 - (H z)⁻¹ ≠ 0 :=
    fun {H z} h0 h1 h ↦ h1 (sub_eq_zero.mp <| by
      rw [show H z - 1 = H z * (1 - (H z)⁻¹) by field_simp [h0], h, mul_zero])
  have hu_ne : ∀ᶠ z in codiscrete ℂ, u z ≠ 0 := hcodF.mono fun _ ⟨_, h0, h1⟩ ↦ huv_ne h0 h1
  have hv_ne : ∀ᶠ z in codiscrete ℂ, v z ≠ 0 := hcodG.mono fun _ ⟨_, h0, h1⟩ ↦ huv_ne h0 h1
  have hV_div : fnV F G =ᶠ[codiscrete ℂ] logDeriv r := by
    filter_upwards [hcodF, hcodG, hu_ne, hv_ne] with z ⟨hFa, hF0, hF1⟩ ⟨hGa, hG0, hG1⟩ hu hv
    have hd : ∀ {H : ℂ → ℂ}, AnalyticAt ℂ H z → H z ≠ 0 →
        HasDerivAt (fun w ↦ 1 - (H w)⁻¹) (deriv H z / H z ^ 2) z := fun hHa hH0 ↦ by
      simpa [neg_div, sub_neg_eq_add] using
        (hasDerivAt_const z (1 : ℂ)).fun_sub (hHa.differentiableAt.hasDerivAt.inv hH0)
    have hdF := hd hFa hF0; have hdG := hd hGa hG0
    rw [fnV_def, ← show logDeriv u z = deriv F z / (F z * (F z - 1)) by
        rw [logDeriv_apply, hdF.deriv]; dsimp [u]; field_simp [hF0, sub_ne_zero.mpr hF1],
      ← show logDeriv v z = deriv G z / (G z * (G z - 1)) by
        rw [logDeriv_apply, hdG.deriv]; dsimp [v]; field_simp [hG0, sub_ne_zero.mpr hG1],
      ← logDeriv_div z hu hv hdF.differentiableAt hdG.differentiableAt]
  have hr_ne : ¬ (r =ᶠ[codiscrete ℂ] 0) := fun hr0 ↦
    ((hr0.and (hu_ne.and hv_ne)).mono fun _ ⟨hz, hu, hv⟩ ↦ div_ne_zero hu hv hz).filter_mono
      (nhdsNE_le_codiscrete 0) |>.exists.elim fun _ h ↦ h
  have hdr0 : deriv r =ᶠ[codiscrete ℂ] 0 := by
    filter_upwards [hV_div.symm.trans hV, hu_ne, hv_ne] with z hld hu hv
    have hld' : deriv r z / r z = 0 := by rwa [← logDeriv_apply]
    exact (div_eq_zero_iff.mp hld').resolve_right (div_ne_zero hu hv)
  let q : ℂ → ℂ := toMeromorphicNFOn r univ
  have hrq : r =ᶠ[codiscrete ℂ] q := toMeromorphicNFOn_eqOn_codiscrete hr_mero.meromorphicOn
  have hq_nf : MeromorphicNFOn q univ := meromorphicNFOn_toMeromorphicNFOn r univ
  have hq_mero : Meromorphic q := meromorphicOn_univ.mp hq_nf.meromorphicOn
  have hdq0 : deriv q =ᶠ[codiscrete ℂ] 0 := (hrq.symm.codiscrete_deriv).trans hdr0
  have hq_an : ∀ z : ℂ, AnalyticAt ℂ q z := fun z ↦
    (hq_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp <| by
    have hdd : (divisor (deriv q) univ)⁻ z = 0 := by
      rw [Function.locallyFinsuppWithin.negPart_apply,
        divisor_apply hq_mero.deriv.meromorphicOn (mem_univ z),
        meromorphicOrderAt_eq_top_iff.mpr (hdq0.filter_mono (nhdsNE_le_codiscrete z))]; simp
    have heq := congrArg (fun D : Function.locallyFinsupp ℂ ℤ ↦ D z)
      (divisor_deriv_negPart_eq hq_mero)
    simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, hdd] at heq
    have hnn : 0 ≤ (divisor q univ)⁻ z := (negPart_nonneg (divisor q univ)) z
    have htr : 0 ≤ (divisor q univ)⁻.truncate₁ z := by
      rw [Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_apply]
      exact le_min hnn zero_le_one
    have hq0 : (divisor q univ)⁻ z = 0 := by omega
    rw [Function.locallyFinsuppWithin.negPart_apply, negPart_eq_zero,
      divisor_apply hq_mero.meromorphicOn (mem_univ z)] at hq0
    lift meromorphicOrderAt q z to ℤ using (fun htop ↦ hr_ne <| hrq.trans <|
      (hq_mero.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩) with k hk
    exact WithTop.coe_le_coe.mpr (by simpa using hq0)
  have hq_const : ∀ z : ℂ, q z = q 0 := fun z ↦
    is_const_of_deriv_eq_zero (fun w ↦ (hq_an w).differentiableAt) (fun w ↦
      tendsto_nhds_unique ((hq_an w).deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hdq0.filter_mono (nhdsNE_le_codiscrete w)).symm)) z 0
  set C : ℂ := q 0
  have hC0 : C ≠ 0 := fun h0 ↦ hr_ne (hrq.mono fun z hz ↦ by rw [hz, hq_const z, h0]; rfl)
  have hrel : (fun z ↦ (F z - 1)⁻¹) =ᶠ[codiscrete ℂ] fun z ↦ C⁻¹ * (G z - 1)⁻¹ + (C⁻¹ - 1) := by
    filter_upwards [hrq, hcodF, hcodG, hv_ne] with z hrz ⟨_, hF0, hF1⟩ ⟨_, hG0, hG1⟩ hv
    have huv : u z = C * v z := (div_eq_iff hv).mp (hrz.trans (hq_const z))
    have hinv : ∀ {w : ℂ}, w ≠ 0 → w ≠ 1 → (w - 1)⁻¹ = (1 - w⁻¹)⁻¹ - 1 := fun {w} h0 h1 ↦ by
      rw [show 1 - w⁻¹ = (w - 1) / w by field_simp [h0]]
      field_simp [h0, sub_ne_zero.mpr h1]; ring
    rw [hinv hF0 hF1, hinv hG0 hG1, show 1 - (F z)⁻¹ = u z from rfl, huv, mul_inv]; ring
  have hd_rel : (fun z ↦ deriv F z / (F z - 1) ^ 2) =ᶠ[codiscrete ℂ]
      fun z ↦ C⁻¹ * (deriv G z / (G z - 1) ^ 2) := by
    filter_upwards [hrel.codiscrete_deriv, hcodF, hcodG] with z hdz ⟨hFa, _, hF1⟩ ⟨hGa, _, hG1⟩
    have hdF_inv : deriv (fun w ↦ (F w - 1)⁻¹) z = -(deriv F z / (F z - 1) ^ 2) := by
      have h1 : HasDerivAt (fun w ↦ (F w - 1)⁻¹) (-(deriv F z / (F z - 1) ^ 2)) z := by
        simpa [neg_div] using
          ((hFa.differentiableAt.hasDerivAt.sub_const (1 : ℂ)).fun_inv (sub_ne_zero.mpr hF1))
      exact h1.deriv
    have hdG_inv : deriv (fun w ↦ C⁻¹ * (G w - 1)⁻¹ + (C⁻¹ - 1)) z =
        -(C⁻¹ * (deriv G z / (G z - 1) ^ 2)) := by
      have h1 := ((((hGa.differentiableAt.hasDerivAt.sub_const (1 : ℂ)).fun_inv
        (sub_ne_zero.mpr hG1)).const_mul C⁻¹).add_const (C⁻¹ - 1))
      rw [h1.deriv]; ring
    rw [hdF_inv, hdG_inv] at hdz
    exact neg_inj.mp hdz
  have hdF_ne : ∀ᶠ z in codiscrete ℂ, deriv F z ≠ 0 :=
    (hF.meromorphic.deriv.meromorphicOn (s := univ)).codiscreteWithin_setOfPred_ne_zero
      fun z _ ↦ by simpa [iteratedDeriv_one] using hF.meromorphicOrderAt_iteratedDeriv_ne_top 1 z
  have hdG_ne : ∀ᶠ z in codiscrete ℂ, deriv G z ≠ 0 := by
    filter_upwards [hd_rel, hdF_ne, hcodF] with z hrel_z hdFz ⟨_, _, hF1⟩ hG0
    rw [hG0, zero_div, mul_zero] at hrel_z
    exact div_ne_zero hdFz (pow_ne_zero 2 (sub_ne_zero.mpr hF1)) hrel_z
  have hlog_eq : ∀ {H : ℂ → ℂ} {c z : ℂ}, AnalyticAt ℂ H z → H z ≠ 1 → deriv H z ≠ 0 → c ≠ 0 →
      deriv (fun w ↦ c * (deriv H w / (H w - 1) ^ 2)) z / (c * (deriv H z / (H z - 1) ^ 2)) =
        deriv (deriv H) z / deriv H z - 2 * deriv H z / (H z - 1) := fun {H c z} hHa hH1 hdH hc ↦ by
    have hH1' : H z - 1 ≠ 0 := sub_ne_zero.mpr hH1
    have hd1 : HasDerivAt (fun w ↦ (H w - 1) ^ 2) (2 * (H z - 1) * deriv H z) z := by
      have h0 := (hHa.differentiableAt.hasDerivAt.sub_const (1 : ℂ)).pow 2
      convert h0 using 1; ring
    have hd2 : HasDerivAt (fun w ↦ c * (deriv H w / (H w - 1) ^ 2))
        (c * ((deriv (deriv H) z * (H z - 1) ^ 2 -
          deriv H z * (2 * (H z - 1) * deriv H z)) / ((H z - 1) ^ 2) ^ 2)) z :=
      (hHa.deriv.differentiableAt.hasDerivAt.fun_div hd1 (pow_ne_zero 2 hH1')).const_mul c
    rw [hd2.deriv]; field_simp [hc, hdH, hH1']
  filter_upwards [hd_rel, hd_rel.codiscrete_deriv, hdF_ne, hdG_ne, hcodF, hcodG] with
    z hd_z hdd_z hdFz hdGz ⟨hFa, _, hF1⟩ ⟨hGa, _, hG1⟩
  have hF1_eq := hlog_eq hFa hF1 hdFz one_ne_zero; simp only [one_mul] at hF1_eq
  rw [fnH_def, Pi.zero_apply, ← hF1_eq, ← hlog_eq hGa hG1 hdGz (inv_ne_zero hC0),
    hd_z, hdd_z, sub_self]

private lemma reducedCountingFn_zero_le_characteristic_add {f : ℂ → ℂ} (hf : Meromorphic f) :
    ∃ K : ℝ, ∀ r : ℝ, 1 ≤ r → reducedCountingFn f 0 r ≤ characteristic f ⊤ r + K := by
  obtain ⟨K, hK⟩ := countingFn_coe_le_characteristic_top_add hf 0
  exact ⟨K, fun r hr1 ↦ reducedCountingFn_def f 0 ▸
    (truncatedLogCounting_le hr1).trans (by simpa [countingFn_def, WithTop.coe_zero] using hK r)⟩

private lemma case1_base_ineq {a b c d : ℂ} {n m : ℕ} {f L : ℂ → ℂ}
    (hp : IsPolyParamsCorrected a b c d n m) (hf : IsTranscendental f) (hL : IsTranscendental L)
    (hFG1 : SharesValue (fun z ↦ ratW a b c d n m (f z)) (fun z ↦ ratW a b c d n m (L z)) 1 3)
    (hfL0 : SharesValue f L ⊤ 0)
    (hH : ¬ (fnH (fun z ↦ ratW a b c d n m (f z))
      (fun z ↦ ratW a b c d n m (L z)) =ᶠ[codiscrete ℂ] 0)) :
    ∃ (S₁ S₂ : ℝ → ℝ) (C₀ : ℝ), IsSmallError f S₁ ∧ IsSmallError L S₂ ∧
      ∀ᶠ r : ℝ in atTop,
        (((n : ℝ) - 2 * (m : ℝ)) / 2 - 2) * (characteristic f ⊤ r + characteristic L ⊤ r) ≤
          reducedCountingFn f ⊤ r + reducedCountingFn L ⊤ r + diffMultCountingFn f L ⊤ r -
            (3 / 2 : ℝ) * diffMultCountingFn (fun z ↦ ratW a b c d n m (f z))
              (fun z ↦ ratW a b c d n m (L z)) 1 r + C₀ + S₁ r + S₂ r := by
  classical
  obtain ⟨ω, β, hω_inj, hω_root, hβ_eq⟩ := exists_omega_and_beta hp
  obtain ⟨δ, hδ_inj, hδ_root⟩ := exists_denom_roots hp
  obtain ⟨S₁, S₂, hS₁, hS₂, h28⟩ := lemma_2_8_repaired (t := 3) (k := 0) hp (by omega)
    hω_inj hω_root hβ_eq hδ_inj hδ_root hf hL rfl rfl hH hFG1 hfL0
  have hsumβ : ∀ {g H : ℂ → ℂ}, IsTranscendental g → (H = fun z ↦ ratW a b c d n m (g z)) →
      ∃ C : ℝ, ∀ᶠ r in atTop, ∑ j : Fin m, countingFnTwo H (β j : WithTop ℂ) r ≤
        (m : ℝ) * ((n : ℝ) - 1) * characteristic g ⊤ r + C := fun {g H} hg hH_eq ↦ by
    choose Cj hCj using fun j : Fin m ↦
      hβ_eq j ▸ countingFnTwo_ratW_beta_le hp ((hω_root (ω j)).mpr ⟨j, rfl⟩) hg hH_eq
    have hall : ∀ᶠ r in atTop, ∀ j : Fin m,
        countingFnTwo H (β j : WithTop ℂ) r ≤ ((n : ℝ) - 1) * characteristic g ⊤ r + Cj j :=
      Filter.eventually_all.mpr hCj
    refine ⟨∑ j : Fin m, Cj j, hall.mono fun r hr ↦ ?_⟩
    exact (Finset.sum_le_sum fun j _ ↦ hr j).trans_eq <| by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring
  have hsumδ : ∀ {g : ℂ → ℂ}, Meromorphic g → ∃ K : ℝ, ∀ r : ℝ, 1 ≤ r →
      ∑ i : Fin (2 * m), countingFnTwo g (δ i : WithTop ℂ) r ≤
        (2 * (m : ℝ)) * characteristic g ⊤ r + K := fun {g} hg ↦ by
    choose Ki hKi using fun i : Fin (2 * m) ↦ countingFn_coe_le_characteristic_top_add hg (δ i)
    refine ⟨∑ i : Fin (2 * m), Ki i, fun r hr1 ↦
      (Finset.sum_le_sum fun i _ ↦
        (countingFnTwo_le_countingFn g (δ i) hr1).trans (hKi i r)).trans_eq ?_⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  obtain ⟨C_βF, hC_βF⟩ := hsumβ hf rfl; obtain ⟨C_βG, hC_βG⟩ := hsumβ hL rfl
  obtain ⟨K_δf, hK_δf⟩ := hsumδ hf.meromorphic; obtain ⟨K_δL, hK_δL⟩ := hsumδ hL.meromorphic
  obtain ⟨K_f0, hK_f0⟩ := reducedCountingFn_zero_le_characteristic_add hf.meromorphic
  obtain ⟨K_L0, hK_L0⟩ := reducedCountingFn_zero_le_characteristic_add hL.meromorphic
  refine ⟨S₁, S₂, 2 * (K_f0 + K_L0) + K_δf + K_δL + C_βF + C_βG, hS₁, hS₂, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), h28, hC_βF, hC_βG] with r hr1 h28_r hβF_r hβG_r
  have h3cast : ((3 : ℕ) : ℝ) - 3 / 2 = 3 / 2 := by norm_num
  rw [h3cast] at h28_r
  nlinarith [hK_f0 r hr1, hK_L0 r hr1, hK_δf r hr1, hK_δL r hr1]

private lemma contra_of_pos_coeff_le_const {f L : ℂ → ℂ} {c C : ℝ} {S₁ S₂ : ℝ → ℝ}
    (hf : IsTranscendental f) (hc : 0 < c) (hS₁ : IsSmallError f S₁) (hS₂ : IsSmallError L S₂)
    (hineq : ∀ᶠ r : ℝ in atTop,
      c * (characteristic f ⊤ r + characteristic L ⊤ r) ≤ C + S₁ r + S₂ r) : False := by
  obtain ⟨E₁, hE₁, hbd₁⟩ := hS₁; obtain ⟨E₂, hE₂, hbd₂⟩ := hS₂
  have hE : HasZeroUpperDensity (E₁ ∪ E₂) := hasZeroUpperDensity_union hE₁ hE₂
  have hsmall : ∀ᶠ r : ℝ in atTop,
      r ∉ (E₁ ∪ E₂) → (c / 2) * (characteristic f ⊤ r + characteristic L ⊤ r) ≤ C := by
    filter_upwards [hineq, hbd₁ (c / 2) (half_pos hc), hbd₂ (c / 2) (half_pos hc)] with
      r hr hs1 hs2 hrE
    linarith [(le_abs_self (S₁ r)).trans (hs1 fun h ↦ hrE (Or.inl h)),
      (le_abs_self (S₂ r)).trans (hs2 fun h ↦ hrE (Or.inr h))]
  have hgt : ∀ᶠ r : ℝ in atTop, C < (c / 2) * (characteristic f ⊤ r + characteristic L ⊤ r) :=
    (eventually_ge_atTop (1 : ℝ)).mp <|
      (hf.tendsto_characteristic_top_atTop.eventually_gt_atTop (2 * C / c)).mono fun r hTf hr1 ↦ by
        have hmul : c / 2 * (2 * C / c) = C := by field_simp [hc.ne']
        nlinarith [characteristic_nonneg (f := L) (a := ⊤) hr1,
          mul_lt_mul_of_pos_left hTf (half_pos hc)]
  obtain ⟨r, hrE, hle, hlt⟩ := (hE.frequently_notMem.and_eventually (hsmall.and hgt)).exists
  linarith [hle hrE]

/-- **Theorem 1.1, Case 1 (meromorphic)** (`main.tex:294--316`, repaired): for transcendental
meromorphic functions `f, L` with `IsPolyParamsCorrected a b c d n m`, `2m + 6 ≤ n`,
`F = W(f)` and `G = W(L)` sharing `(1, 3)`, and `f, L` sharing `(∞, 0)`, we have
`fnH F G =ᶠ[codiscrete ℂ] 0`. -/
theorem theorem_1_1_case1_fnH_eq_zero
    {a b c d : ℂ} {n m : ℕ} {f L : ℂ → ℂ}
    (hp : IsPolyParamsCorrected a b c d n m) (hn : 2 * m + 6 ≤ n)
    (hf : IsTranscendental f) (hL : IsTranscendental L)
    (hFG1 : SharesValue (fun z ↦ ratW a b c d n m (f z)) (fun z ↦ ratW a b c d n m (L z)) 1 3)
    (hfL0 : SharesValue f L ⊤ 0) :
    fnH (fun z ↦ ratW a b c d n m (f z)) (fun z ↦ ratW a b c d n m (L z)) =ᶠ[codiscrete ℂ] 0 := by
  classical
  by_contra hH
  set F : ℂ → ℂ := fun z ↦ ratW a b c d n m (f z)
  set G : ℂ → ℂ := fun z ↦ ratW a b c d n m (L z)
  rcases (isPolyParamsCorrected_def a b c d n m).mp hp with ⟨hm1, h2mn, _, ha0, hb0, _, hd0, _, _,
    _⟩
  obtain ⟨hF_tr, _, _⟩ := ratW_comp_valiron hf hm1 h2mn ha0 hb0 hd0 rfl
  obtain ⟨hG_tr, _, _⟩ := ratW_comp_valiron hL hm1 h2mn ha0 hb0 hd0 rfl
  have hV : ¬ (fnV F G =ᶠ[codiscrete ℂ] 0) :=
    fun hV0 ↦ hH (fnH_eq_zero_of_fnV_eq_zero hF_tr hG_tr hV0)
  obtain ⟨S₁, S₂, C₀, hS₁, hS₂, hbase⟩ := case1_base_ineq hp hf hL hFG1 hfL0 hH
  obtain ⟨_, _, R₁, R₂, hR₁, hR₂, h210⟩ := lemma_2_10_repaired (k := 0) hf hL hm1 h2mn ha0 hb0 hd0
    rfl rfl (hFG1.mono (by decide)) hfL0 hV
  obtain ⟨K_f0, hK_f0⟩ := reducedCountingFn_zero_le_characteristic_add hf.meromorphic
  obtain ⟨K_L0, hK_L0⟩ := reducedCountingFn_zero_le_characteristic_add hL.meromorphic
  set D : ℕ := n - 2 * m
  have hD_real : (D : ℝ) = (n : ℝ) - 2 * (m : ℝ) := by
    dsimp [D]; rw [Nat.cast_sub (by omega : 2 * m ≤ n)]; push_cast; rfl
  have hD6 : (6 : ℝ) ≤ D := by exact_mod_cast (by dsimp [D]; omega : 6 ≤ D)
  have hD1_pos : (0 : ℝ) < (D : ℝ) - 1 := by linarith
  have htop_eq_pred : reducedCountingFn f ⊤ = reducedCountingFnPred f ⊤ (1 ≤ ·) := by
    rw [reducedCountingFn_eq_truncate, reducedCountingFnPred_def]; congr 1; ext z
    simp only [Function.locallyFinsuppWithin.truncate₁,
      Function.locallyFinsuppWithin.truncate_apply, reducedFilterDivisor_apply]
    have hnn : 0 ≤ targetDivisor f ⊤ z := targetDivisor_nonneg f ⊤ z
    split_ifs <;> omega
  have htop_fL : reducedCountingFn f ⊤ = reducedCountingFn L ⊤ := by
    rw [reducedCountingFn_eq_truncate, reducedCountingFn_eq_truncate]; congr 1; ext z
    simp only [Function.locallyFinsuppWithin.truncate₁,
      Function.locallyFinsuppWithin.truncate_apply]
    have hsh := (sharesValue_zero_iff f L ⊤).mp hfL0 z
    rw [valueMultiplicity_pos_iff, valueMultiplicity_pos_iff] at hsh
    have hnnf : 0 ≤ targetDivisor f ⊤ z := targetDivisor_nonneg f ⊤ z
    have hnnL : 0 ≤ targetDivisor L ⊤ z := targetDivisor_nonneg L ⊤ z
    by_cases hf0 : 0 < targetDivisor f ⊤ z
    · have hL0 : 0 < targetDivisor L ⊤ z := hsh.mp hf0
      rw [min_eq_right (by omega : (1 : ℤ) ≤ targetDivisor f ⊤ z),
        min_eq_right (by omega : (1 : ℤ) ≤ targetDivisor L ⊤ z)]
    · have hL0 : ¬ 0 < targetDivisor L ⊤ z := fun h ↦ hf0 (hsh.mpr h)
      have hf_eq : targetDivisor f ⊤ z = 0 := by omega
      have hL_eq : targetDivisor L ⊤ z = 0 := by omega
      rw [hf_eq, hL_eq]
  refine contra_of_pos_coeff_le_const (c := 2 / 5) (C := C₀ + (3 / ((D : ℝ) - 1)) * (K_f0 + K_L0))
    hf (by norm_num) (hS₁.add (hR₁.const_mul (3 / ((D : ℝ) - 1))))
    (hS₂.add (hR₂.const_mul (3 / ((D : ℝ) - 1)))) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hbase, h210] with r hr1 hbase_r h210_r
  have hpoles_le : reducedCountingFn f ⊤ r + reducedCountingFn L ⊤ r + diffMultCountingFn f L ⊤ r ≤
      3 * reducedCountingFnPred f ⊤ (1 ≤ ·) r := by
    have hdm := diffMultCountingFn_le_reducedCountingFn f L ⊤ hr1
    rw [← htop_fL, htop_eq_pred]
    rw [htop_eq_pred] at hdm
    linarith
  have h3_poles : 3 * reducedCountingFnPred f ⊤ (1 ≤ ·) r ≤
      (3 / ((D : ℝ) - 1)) * (reducedCountingFn f 0 r + reducedCountingFn L 0 r +
        diffMultCountingFn F G 1 r + R₁ r + R₂ r) := by
    have hmul := mul_le_mul_of_nonneg_left (by simpa [D] using h210_r)
      (by positivity : (0 : ℝ) ≤ 3 / ((D : ℝ) - 1))
    have hcancel : (3 / ((D : ℝ) - 1)) * (((D : ℝ) - 1) * reducedCountingFnPred f ⊤ (1 ≤ ·) r) =
        3 * reducedCountingFnPred f ⊤ (1 ≤ ·) r := by field_simp [hD1_pos.ne']
    linarith
  have h3D : 3 / ((D : ℝ) - 1) ≤ 3 / 5 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hdiff_nonpos : (3 / ((D : ℝ) - 1) - 3 / 2) * diffMultCountingFn F G 1 r ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (diffMultCountingFn_nonneg F G 1 hr1)
  have hT_nn : 0 ≤ characteristic f ⊤ r + characteristic L ⊤ r :=
    add_nonneg (characteristic_nonneg hr1) (characteristic_nonneg hr1)
  have hcoeff_mul : (2 / 5 : ℝ) * (characteristic f ⊤ r + characteristic L ⊤ r) ≤
      ((D : ℝ) / 2 - 2 - 3 / ((D : ℝ) - 1)) * (characteristic f ⊤ r + characteristic L ⊤ r) :=
    mul_le_mul_of_nonneg_right (by linarith) hT_nn
  have hN0_scale : (3 / ((D : ℝ) - 1)) * (reducedCountingFn f 0 r + reducedCountingFn L 0 r) ≤
      (3 / ((D : ℝ) - 1)) * ((characteristic f ⊤ r + characteristic L ⊤ r) + (K_f0 + K_L0)) :=
    mul_le_mul_of_nonneg_left (by linarith [hK_f0 r hr1, hK_L0 r hr1]) (by positivity)
  rw [← hD_real] at hbase_r; nlinarith

/-- **Theorem 1.1, Case 1 (entire functions)** (sharper bound): for transcendental entire
functions `f, L` (`∀ z, poleMultiplicity f z = 0` and `∀ z, poleMultiplicity L z = 0`) with
`IsPolyParamsCorrected a b c d n m`, `2m + 5 ≤ n`, and `F = W(f), G = W(L)` sharing `(1, 3)`,
we have `fnH F G =ᶠ[codiscrete ℂ] 0`. -/
theorem theorem_1_1_case1_fnH_eq_zero_entire
    {a b c d : ℂ} {n m : ℕ} {f L : ℂ → ℂ}
    (hp : IsPolyParamsCorrected a b c d n m) (hn : 2 * m + 5 ≤ n)
    (hf : IsTranscendental f) (hL : IsTranscendental L)
    (hf_ent : ∀ z : ℂ, poleMultiplicity f z = 0) (hL_ent : ∀ z : ℂ, poleMultiplicity L z = 0)
    (hFG1 : SharesValue (fun z ↦ ratW a b c d n m (f z)) (fun z ↦ ratW a b c d n m (L z)) 1 3) :
    fnH (fun z ↦ ratW a b c d n m (f z)) (fun z ↦ ratW a b c d n m (L z)) =ᶠ[codiscrete ℂ] 0 := by
  classical
  by_contra hH
  have hfL0 : SharesValue f L ⊤ 0 := (sharesValue_zero_iff f L ⊤).mpr fun z ↦ by
    simp [valueMultiplicity_top_eq_poleMultiplicity, hf_ent z, hL_ent z]
  obtain ⟨S₁, S₂, C₀, hS₁, hS₂, hbase⟩ := case1_base_ineq hp hf hL hFG1 hfL0 hH
  have htop_zero : ∀ {g : ℂ → ℂ}, (∀ z, poleMultiplicity g z = 0) →
      ∀ r : ℝ, reducedCountingFn g ⊤ r = 0 := fun {g} hg r ↦ by
    rw [reducedCountingFn_eq_truncate, show (targetDivisor g ⊤).truncate₁ = 0 by
      ext z
      rw [Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_apply,
        show targetDivisor g ⊤ z = 0 by
          rw [← int_cast_valueMultiplicity, valueMultiplicity_top_eq_poleMultiplicity, hg z]; rfl]
      simp,
      map_zero, Pi.zero_apply]
  have hdm_zero : ∀ r : ℝ, diffMultCountingFn f L ⊤ r = 0 := fun r ↦ by
    rw [diffMultCountingFn_def, show diffMultDivisor f L ⊤ = 0 by
      ext z; simp [diffMultDivisor_apply, valueMultiplicity_top_eq_poleMultiplicity, hf_ent z],
      map_zero, Pi.zero_apply]
  refine contra_of_pos_coeff_le_const (c := 1 / 2) (C := C₀) hf (by norm_num) hS₁ hS₂ ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hbase] with r hr1 hbase_r
  have hdiff_nn : 0 ≤ (3 / 2 : ℝ) * diffMultCountingFn (fun z ↦ ratW a b c d n m (f z))
      (fun z ↦ ratW a b c d n m (L z)) 1 r :=
    mul_nonneg (by norm_num) (diffMultCountingFn_nonneg _ _ 1 hr1)
  have hn' : 2 * (m : ℝ) + 5 ≤ (n : ℝ) := by exact_mod_cast hn
  have hcoeff_mul : (1 / 2 : ℝ) * (characteristic f ⊤ r + characteristic L ⊤ r) ≤
      (((n : ℝ) - 2 * (m : ℝ)) / 2 - 2) * (characteristic f ⊤ r + characteristic L ⊤ r) :=
    mul_le_mul_of_nonneg_right (by linarith)
      (add_nonneg (characteristic_nonneg hr1) (characteristic_nonneg hr1))
  rw [htop_zero hf_ent r, htop_zero hL_ent r, hdm_zero r] at hbase_r; linarith

end Theorem11Case1

end Papers.arxiv_2009_12854
