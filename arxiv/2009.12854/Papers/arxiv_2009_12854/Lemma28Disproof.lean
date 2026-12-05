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
public import Papers.arxiv_2009_12854.Lemma28Witness

import PaperLib.Analysis.MeromorphicDifference.Valiron
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Refutation of Lemma 2.8

Formal refutation under standard Lean axioms of the main estimate from
`main.tex` (`arXiv:2009.12854v1`), under all standing and local
hypotheses including both `IsPolyParams` and `IsPolyParamsCorrected`, simple roots of `polyP`,
and the corrected values `\beta_j = a / \gamma_j^*`.

## Main declarations

* `Papers.arxiv_2009_12854.lem28_sharesSet_top`,
  `Papers.arxiv_2009_12854.lem28_shares_one_inf`, `Papers.arxiv_2009_12854.lem28_H_ne_zero`:
  exact CM set-sharing, `1`-sharing, and non-vanishing of `H`.
* `Papers.arxiv_2009_12854.lemma_2_8_disproof`: exhibits a concrete parameter tuple,
  transcendental entire function `lem28Fn`, and linear difference polynomial `lem28Shift`
  satisfying every corrected and literal hypothesis of `\label{2.8}` while violating its
  conclusion for all `t \ge 2` and `k : ℕ`.
* `lemma_2_8_literal_false`: universal negation of Lemma 2.8 under `IsPolyParamsCorrected` and
  corrected `\beta_j`.

## Source correspondence

* `main.tex` (`arXiv:2009.12854v1`):
  - Lines 204--213: `Lemma 2.8`.
-/

public section

open Filter Function MeromorphicOn Metric Polynomial Real Set Topology ValueDistribution

namespace Papers.arxiv_2009_12854

/-- `lem28Fn` and `lem28Shift` share the zero set `S = {z | P(z) = 0}` counting multiplicities
(weight `⊤`). -/
theorem lem28_sharesSet_top :
    SharesSet lem28Fn lem28Shift
      {w | ∃ z : ℂ, w = (z : WithTop ℂ) ∧
        (polyP (lem28ParamA : ℂ) (10 / 3) 5 2 5 1).eval z = 0} ⊤ := by
  set P : ℂ[X] := polyP (lem28ParamA : ℂ) (10 / 3) 5 2 5 1
  have hval_mult : ∀ (g : ℂ → ℂ) (hg : Differentiable ℂ g) (hgtr : IsTranscendental g) (z₀ a₀ : ℂ),
      P.eval a₀ = 0 → valueMultiplicity g (a₀ : WithTop ℂ) z₀ =
        if g z₀ = a₀ then zeroMultiplicity (fun z ↦ P.eval (g z)) z₀ else 0 := by
    intro g hg hgtr z₀ a₀ ha₀
    have hgm := meromorphic_of_differentiable hg
    split_ifs with heq
    · obtain ⟨Q₀, hQ₀⟩ := Polynomial.dvd_iff_isRoot.mpr ha₀
      have hQ₀_ne : Q₀.eval a₀ ≠ 0 := by
        have hd := congrArg (fun p : ℂ[X] ↦ p.derivative.eval a₀) hQ₀
        simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
          at hd
        rw [← hd]; exact (lem28_polyP_simple_zero ha₀).1
      have hfac : (fun z ↦ P.eval (g z)) = fun z ↦ Q₀.eval (g z) * (g z - a₀) := funext fun z ↦ by
        have he := congrArg (Polynomial.eval (g z)) hQ₀
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          at he
        rw [he, mul_comm]
      have hg_ntop : meromorphicOrderAt (fun z ↦ g z - a₀) z₀ ≠ ⊤ := by
        simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using
          meromorphicOrderAt_polynomial_comp_ne_top (Polynomial.X_sub_C_ne_zero a₀) hgm
            hgtr.not_eventuallyEq_codiscrete_const z₀
      rw [valueMultiplicity_coe_eq_zeroMultiplicity, hfac, zeroMultiplicity_mul_nonzero_left
        (meromorphic_polynomial_comp Q₀ hgm) (hgm.fun_sub (Meromorphic.const a₀))
        ((hg.analyticAt z₀).aeval_polynomial Q₀) (heq ▸ hQ₀_ne)
        ((hg.analyticAt z₀).sub analyticAt_const) hg_ntop]
    · rw [valueMultiplicity_coe_eq_zeroMultiplicity]
      exact zeroMultiplicity_eq_zero_of_analyticAt_ne (hgm.fun_sub (Meromorphic.const a₀))
        ((hg.analyticAt z₀).sub analyticAt_const) (sub_ne_zero.mpr heq)
  rw [sharesSet_def]; ext ⟨z, i⟩; simp only [mem_weightedSetPoints, truncatedMult_top]
  have hzmul : zeroMultiplicity (fun w ↦ P.eval (lem28Shift w)) z =
      zeroMultiplicity (fun w ↦ P.eval (lem28Fn w)) z := lem28_polyP_zeroMultiplicity_eq z
  have hiff : P.eval (lem28Shift z) = 0 ↔ P.eval (lem28Fn z) = 0 := by
    have hc : (lem28ScaleK : ℂ) / ((lem28Alpha : ℂ) * Complex.exp (Complex.exp z)) ^ 6 ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr lem28ScaleK_ne_zero) (pow_ne_zero 6
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr lem28Alpha_ne_zero) (Complex.exp_ne_zero _)))
    dsimp only [P]
    rw [lem28_polyP_eval_shift_eq, mul_eq_zero]
    exact or_iff_right hc
  constructor
  · rintro ⟨a, ⟨a₀, rfl, ha₀⟩, hi⟩
    rw [hval_mult lem28Fn differentiable_lem28Fn isTranscendental_lem28Fn z a₀ ha₀] at hi
    split_ifs at hi with hfz
    · have hPL : P.eval (lem28Shift z) = 0 := hiff.mpr (hfz ▸ ha₀)
      refine ⟨(lem28Shift z : WithTop ℂ), ⟨lem28Shift z, rfl, hPL⟩, ?_⟩
      rw [hval_mult lem28Shift differentiable_lem28Shift isTranscendental_lem28Shift z _ hPL]
      simp only [↓reduceIte]; rw [hzmul]; exact hi
    · simp at hi
  · rintro ⟨a, ⟨a₀, rfl, ha₀⟩, hi⟩
    rw [hval_mult lem28Shift differentiable_lem28Shift isTranscendental_lem28Shift z a₀ ha₀] at hi
    split_ifs at hi with hLz
    · have hPf : P.eval (lem28Fn z) = 0 := hiff.mp (hLz ▸ ha₀)
      refine ⟨(lem28Fn z : WithTop ℂ), ⟨lem28Fn z, rfl, hPf⟩, ?_⟩
      rw [hval_mult lem28Fn differentiable_lem28Fn isTranscendental_lem28Fn z _ hPf]
      simp only [↓reduceIte]; rw [← hzmul]; exact hi
    · simp at hi

/-- The auxiliary rational compositions `F = W(lem28Fn)` and `G = W(lem28Shift)` share `1`
counting multiplicities (weight `⊤`). -/
theorem lem28_shares_one_inf :
    let F : ℂ → ℂ := fun z ↦ ratW (lem28ParamA : ℂ) (10 / 3) 5 2 5 1 (lem28Fn z)
    let G : ℂ → ℂ := fun z ↦ ratW (lem28ParamA : ℂ) (10 / 3) 5 2 5 1 (lem28Shift z)
    SharesValue F G 1 ⊤ := by
  intro F G
  rw [sharesValue_iff]
  intro z
  simp only [truncatedMult_top]
  rw [valueMultiplicity_ratW_one_eq_zeroMultiplicity_polyP differentiable_lem28Fn
      isTranscendental_lem28Fn z,
    valueMultiplicity_ratW_one_eq_zeroMultiplicity_polyP differentiable_lem28Shift
      isTranscendental_lem28Shift z,
    lem28_polyP_zeroMultiplicity_eq]

/-- The auxiliary logarithmic-derivative difference `H(F, G)` does not vanish identically. -/
theorem lem28_H_ne_zero :
    let F : ℂ → ℂ := fun z ↦ ratW (lem28ParamA : ℂ) (10 / 3) 5 2 5 1 (lem28Fn z)
    let G : ℂ → ℂ := fun z ↦ ratW (lem28ParamA : ℂ) (10 / 3) 5 2 5 1 (lem28Shift z)
    ¬ fnH F G =ᶠ[codiscrete ℂ] 0 := by
  intro F G hH0
  set a : ℂ := (lem28ParamA : ℂ)
  have ha0 : a ≠ 0 := Complex.ofReal_ne_zero.mpr lem28ParamA_ne_zero
  obtain ⟨z₀, hf_z₀, hL_z₀, hdf_z₀, hdL_z₀⟩ := lem28_exists_zero_point
  have hsub_pole : ∀ {u v : ℂ → ℂ}, meromorphicOrderAt u z₀ = (-1 : ℤ) → AnalyticAt ℂ v z₀ →
      meromorphicOrderAt (fun z ↦ u z - v z) z₀ = (-1 : ℤ) := fun {u v} hu hv ↦ by
    rw [show (fun z ↦ u z - v z) = u + -v from funext fun z ↦ sub_eq_add_neg _ _,
      meromorphicOrderAt_add_eq_left_of_lt hv.neg.meromorphicAt
        (by rw [hu]; exact ((WithTop.coe_lt_coe.mpr (by norm_num : (-1 : ℤ) < 0)).trans_le
          hv.neg.meromorphicOrderAt_nonneg)), hu]
  have hf_ord : meromorphicOrderAt lem28Fn z₀ = (1 : ℤ) := by
    have hf_an := differentiable_lem28Fn.analyticAt z₀
    have hf_ntop : meromorphicOrderAt lem28Fn z₀ ≠ ⊤ := by
      simpa using meromorphicOrderAt_polynomial_comp_ne_top (Polynomial.X_ne_zero (R := ℂ))
        (meromorphic_of_differentiable differentiable_lem28Fn)
        isTranscendental_lem28Fn.not_eventuallyEq_codiscrete_const z₀
    have hf_pos : 0 < meromorphicOrderAt lem28Fn z₀ := by
      refine lt_of_le_of_ne hf_an.meromorphicOrderAt_nonneg fun h0 ↦ ?_
      have h := hf_an.meromorphicOrderAt_eq; rw [← h0] at h
      exact (hf_an.analyticOrderAt_eq_zero.mp (ENat.map_natCast_eq_zero.mp h.symm)) hf_z₀
    cases ho : meromorphicOrderAt lem28Fn z₀ with
    | top => exact absurd ho hf_ntop
    | coe k =>
      have hk1 : 1 ≤ k := by have := WithTop.coe_lt_coe.mp (ho ▸ hf_pos); omega
      have hk2 : k < 2 := by
        by_contra! hge
        have hd_pos : 0 < meromorphicOrderAt (deriv lem28Fn) z₀ := by
          rw [meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr (by omega)) ho]
          exact WithTop.coe_lt_coe.mpr (by omega)
        have h0 : meromorphicOrderAt (deriv lem28Fn) z₀ = 0 := by
          rw [hf_an.deriv.meromorphicOrderAt_eq, hf_an.deriv.analyticOrderAt_eq_zero.mpr hdf_z₀]
          simp
        rw [h0] at hd_pos; exact lt_irrefl _ hd_pos
      obtain rfl : k = 1 := by omega
      rfl
  set denF : ℂ → ℂ := fun z ↦ (10 / 3 : ℂ) * lem28Fn z ^ 2 + 5 * lem28Fn z + 2
  have hdenF_an : AnalyticAt ℂ denF z₀ := by
    have hfan := differentiable_lem28Fn.analyticAt z₀; dsimp [denF]; fun_prop
  have hdenF_z₀ : denF z₀ = 2 := by dsimp [denF]; rw [hf_z₀]; norm_num
  set uF : ℂ → ℂ := fun z ↦ -a / denF z
  have huF_an : AnalyticAt ℂ uF z₀ := analyticAt_const.div hdenF_an (by rw [hdenF_z₀]; norm_num)
  have hFeq : F = uF * (lem28Fn ^ 5) := funext fun z ↦ by
    simp only [F, ratW_def, Pi.mul_apply, Pi.pow_apply, uF, denF, pow_one, mul_one, a]; ring
  have hF_an : AnalyticAt ℂ F z₀ := by
    rw [hFeq]; exact huF_an.mul ((differentiable_lem28Fn.analyticAt z₀).pow 5)
  have hF_ord : meromorphicOrderAt F z₀ = (5 : ℤ) := by
    rw [hFeq, meromorphicOrderAt_mul_of_ne_zero huF_an
        (by dsimp [uF]; rw [hdenF_z₀]; exact div_ne_zero (neg_ne_zero.mpr ha0) (by norm_num)),
      meromorphicOrderAt_pow (differentiable_lem28Fn.analyticAt z₀).meromorphicAt, hf_ord]
    rfl
  have hdF_ord : meromorphicOrderAt (deriv F) z₀ = (4 : ℤ) := by
    simpa using meromorphicOrderAt_deriv_eq_sub_one (by norm_num : ((5 : ℤ) : ℂ) ≠ 0) hF_ord
  have hddF_ord : meromorphicOrderAt (deriv (deriv F)) z₀ = (3 : ℤ) := by
    simpa using meromorphicOrderAt_deriv_eq_sub_one (by norm_num : ((4 : ℤ) : ℂ) ≠ 0) hdF_ord
  have hF_term : meromorphicOrderAt (fun z ↦ deriv (deriv F) z / deriv F z -
      2 * deriv F z / (F z - 1)) z₀ = (-1 : ℤ) :=
    hsub_pole (by
      rw [show (fun z ↦ deriv (deriv F) z / deriv F z) = deriv (deriv F) / deriv F from rfl,
        meromorphicOrderAt_div hF_an.deriv.deriv.meromorphicAt hF_an.deriv.meromorphicAt,
        hddF_ord, hdF_ord]; rfl)
      ((analyticAt_const.mul hF_an.deriv).div (hF_an.sub analyticAt_const)
        (by simp [F, ratW_def, hf_z₀]))
  set Wfn : ℂ → ℂ := fun w ↦ ratW a (10 / 3) 5 2 5 1 w
  set wL : ℂ := -(3 / 2 : ℂ)
  have hG_an : AnalyticAt ℂ G z₀ := by
    have hLan := differentiable_lem28Shift.analyticAt z₀
    rw [show G = fun z ↦ -(a * lem28Shift z ^ 5) /
        ((10 / 3 : ℂ) * lem28Shift z ^ (2 * 1) + 5 * lem28Shift z ^ 1 + 2) from
      funext fun z ↦ by simp [G, ratW_def, a]]
    exact ((analyticAt_const.mul (hLan.pow 5)).neg).div
      (((analyticAt_const.mul (hLan.pow _)).add (analyticAt_const.mul (hLan.pow _))).add
        analyticAt_const) (by rw [hL_z₀]; norm_num)
  have hdG_ne : deriv G z₀ ≠ 0 := by
    have hW_der : HasDerivAt Wfn (-(a * (10 * wL ^ 4 * (wL + 1) ^ 2)) / (2 : ℂ) ^ 2) wL := by
      have hnum : HasDerivAt (fun w : ℂ ↦ -(a * w ^ 5)) (-(a * (5 * wL ^ 4))) wL := by
        simpa [neg_mul, show ((5 : ℕ) : ℂ) = 5 by norm_num] using
          (hasDerivAt_pow 5 wL).const_mul (-a)
      have hden : HasDerivAt (fun w : ℂ ↦ (10 / 3 : ℂ) * w ^ (2 * 1) + 5 * w ^ 1 + 2)
          ((10 / 3 : ℂ) * (2 * wL) + 5) wL := by
        have h1 : HasDerivAt (fun w : ℂ ↦ (10 / 3 : ℂ) * w ^ 2) ((10 / 3 : ℂ) * (2 * wL)) wL := by
          simpa using (hasDerivAt_pow 2 wL).const_mul (10 / 3 : ℂ)
        have h2 : HasDerivAt (fun w : ℂ ↦ (5 : ℂ) * w) 5 wL := by
          simpa using (hasDerivAt_id wL).const_mul (5 : ℂ)
        simpa [pow_one] using (h1.add h2).add_const (2 : ℂ)
      have hdiv := hnum.div hden (by dsimp [wL]; norm_num)
      rw [← show Wfn = (fun w ↦ -(a * w ^ 5)) /
          (fun w ↦ (10 / 3 : ℂ) * w ^ (2 * 1) + 5 * w ^ 1 + 2) from
        funext fun w ↦ by simp [Wfn, ratW_def]] at hdiv
      convert hdiv using 1; dsimp [wL]; ring
    have hW_der' : HasDerivAt Wfn (-(a * (10 * wL ^ 4 * (wL + 1) ^ 2)) / (2 : ℂ) ^ 2)
        (lem28Shift z₀) := by rw [hL_z₀]; exact hW_der
    have hG_der := hW_der'.comp z₀ (differentiable_lem28Shift z₀).hasDerivAt
    rw [show Wfn ∘ lem28Shift = G from rfl] at hG_der
    rw [hG_der.deriv]
    refine mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha0 ?_)) (by norm_num)) hdL_z₀
    dsimp [wL]; norm_num
  have hG_sub_ne : G z₀ - 1 ≠ 0 := by
    dsimp [G]; rw [hL_z₀, ratW_def]
    have hden : (10 / 3 : ℂ) * (-(3 / 2 : ℂ)) ^ (2 * 1) + 5 * (-(3 / 2 : ℂ)) ^ 1 + 2 = 2 := by
      norm_num
    rw [hden]; intro h0
    have h1 : -(a * (-(3 / 2 : ℂ)) ^ 5) / 2 = 1 := sub_eq_zero.mp h0
    have ha_eq : a = ((64 / 243 : ℝ) : ℂ) := by
      push_cast
      have h2 : a * (243 / 64 : ℂ) = 1 := by
        rw [show (-(3 / 2 : ℂ)) ^ 5 = -(243 / 32 : ℂ) by norm_num] at h1; linear_combination h1
      linear_combination (64 / 243 : ℂ) * h2
    linarith [Complex.ofReal_injective ha_eq, lem28ParamA_lt_neg_one]
  have hG_term_an : AnalyticAt ℂ (fun z ↦ deriv (deriv G) z / deriv G z -
      2 * deriv G z / (G z - 1)) z₀ :=
    (hG_an.deriv.deriv.div hG_an.deriv hdG_ne).sub
      ((analyticAt_const.mul hG_an.deriv).div (hG_an.sub analyticAt_const) hG_sub_ne)
  have hH_ord : meromorphicOrderAt (fnH F G) z₀ = (-1 : ℤ) := by
    rw [show fnH F G = fun z ↦ (deriv (deriv F) z / deriv F z - 2 * deriv F z / (F z - 1)) -
        (deriv (deriv G) z / deriv G z - 2 * deriv G z / (G z - 1)) from funext (fnH_def F G)]
    exact hsub_pole hF_term hG_term_an
  have hnhds : fnH F G =ᶠ[𝓝[≠] z₀] 0 := mem_codiscrete_iff_forall_mem_nhdsNE.mp hH0 z₀
  rw [meromorphicOrderAt_congr hnhds, show (0 : ℂ → ℂ) = fun _ ↦ 0 from rfl,
    meromorphicOrderAt_const] at hH_ord
  simp only [↓reduceIte] at hH_ord
  exact WithTop.top_ne_coe hH_ord

/-! ### Growth Bounds and Refutation of Lemma 2.8 -/

private lemma reducedCountingFn_top_eq_zero_of_differentiable {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (r : ℝ) : reducedCountingFn g ⊤ r = 0 := by
  rw [reducedCountingFn_eq_truncate]
  have hzero : (targetDivisor g ⊤).truncate₁ = 0 := by
    ext z
    simp only [Function.locallyFinsuppWithin.truncate₁,
      Function.locallyFinsuppWithin.truncate_apply,
      Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
    have hz : targetDivisor g ⊤ z = 0 := by
      rw [← int_cast_valueMultiplicity, valueMultiplicity_top_eq_poleMultiplicity,
        poleMultiplicity_eq_zero_of_analyticAt (hg.analyticAt z)]; rfl
    rw [hz]; simp
  rw [hzero, map_zero, Pi.zero_apply]

private lemma diffMultCountingFn_top_eq_zero_of_differentiable {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (r : ℝ) : diffMultCountingFn f g ⊤ r = 0 := by
  rw [diffMultCountingFn_def]
  have hzero : diffMultDivisor f g ⊤ = 0 := by
    ext z; simp [diffMultDivisor_apply, valueMultiplicity_top_eq_poleMultiplicity,
      poleMultiplicity_eq_zero_of_analyticAt (hf.analyticAt z)]
  rw [hzero, map_zero, Pi.zero_apply]

private lemma countingFn_zero_le_characteristic_top_add {g : ℂ → ℂ} (hg : Meromorphic g) :
    ∃ K : ℝ, ∀ r : ℝ, 1 ≤ r → countingFn g 0 r ≤ characteristic g ⊤ r + K := by
  refine ⟨max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|, fun r _ ↦ ?_⟩
  have hN0 : countingFn g 0 r ≤ characteristic g⁻¹ ⊤ r := by
    rw [countingFn_def, ← logCounting_inv]
    exact le_add_of_nonneg_left (proximity_nonneg _)
  linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hg (R := r))).1]

private lemma characteristic_ratW_bound {g : ℂ → ℂ} (hg_diff : Differentiable ℂ g)
    (hg_tr : IsTranscendental g) (β₀ : ℂ) :
    ∃ C : ℝ, ∀ᶠ r : ℝ in atTop,
      countingFnTwo (fun z ↦ ratW (lem28ParamA : ℂ) (10 / 3) 5 2 5 1 (g z)) (β₀ : WithTop ℂ) r ≤
        5 * characteristic g ⊤ r + C := by
  set a : ℂ := (lem28ParamA : ℂ); have ha0 : a ≠ 0 := Complex.ofReal_ne_zero.mpr lem28ParamA_ne_zero
  set F : ℂ → ℂ := fun z ↦ ratW a (10 / 3) 5 2 5 1 (g z)
  set P : ℂ[X] := -(Polynomial.C a * Polynomial.X ^ 5)
  set Q : ℂ[X] := Polynomial.C (10 / 3 : ℂ) * Polynomial.X ^ (2 * 1) +
    Polynomial.C 5 * Polynomial.X ^ 1 + Polynomial.C 2
  have hP0 : P ≠ 0 := fun h0 ↦ by have := congrArg (Polynomial.eval 1) h0; simp [P, ha0] at this
  have hQ0 : Q ≠ 0 := fun h0 ↦ by have := congrArg (Polynomial.eval 0) h0; simp [Q] at this
  have hcop : IsCoprime P Q := by
    have hcopX : IsCoprime Polynomial.X Q := by
      refine ⟨-Polynomial.C (1 / 2 : ℂ) * (Polynomial.C (10 / 3 : ℂ) * Polynomial.X +
        Polynomial.C 5), Polynomial.C (1 / 2 : ℂ), ?_⟩
      dsimp [Q]; simp only [pow_one]
      ring_nf; simp [← Polynomial.C_mul]
    obtain ⟨u, v, huv⟩ := hcopX.pow_left (m := 5)
    refine ⟨-(Polynomial.C a⁻¹ * u), v, ?_⟩
    have haa : Polynomial.C a⁻¹ * Polynomial.C a = (1 : ℂ[X]) := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ ha0, map_one]
    calc -(Polynomial.C a⁻¹ * u) * P + v * Q
        = (Polynomial.C a⁻¹ * Polynomial.C a) * (u * Polynomial.X ^ 5) + v * Q := by dsimp [P]; ring
      _ = 1 := by rw [haa, one_mul, huv]
  have hgm := meromorphic_of_differentiable hg_diff
  have hFeq : (fun z ↦ P.eval (g z) / Q.eval (g z)) = F :=
    funext fun z ↦ by simp [F, P, Q, ratW_def]
  have hFm : Meromorphic F := by rw [← hFeq]; exact meromorphic_polynomial_div_comp P Q hgm
  have hO_val := isBigO_characteristic_polynomial_div_comp_sub_of_coprime hP0 hQ0 hcop hgm
    hg_tr.not_eventuallyEq_codiscrete_const
  have hdeg : max (P.natDegree : ℝ) (Q.natDegree : ℝ) = 5 := by
    have hPd : P.natDegree = 5 := by
      dsimp [P]; rw [Polynomial.natDegree_neg, Polynomial.natDegree_C_mul ha0,
        Polynomial.natDegree_X_pow]
    have hQd : Q.natDegree = 2 := by dsimp [Q]; compute_degree!
    rw [hPd, hQd]; norm_num
  rw [hFeq, hdeg] at hO_val; obtain ⟨C₁, hC₁⟩ := hO_val.bound
  set h : ℂ → ℂ := fun z ↦ F z - β₀
  have hh : Meromorphic h := hFm.fun_sub (Meromorphic.const β₀)
  have hchar : characteristic F (β₀ : WithTop ℂ) = characteristic h⁻¹ ⊤ := by
    simp only [characteristic]; congr 1
    · ext r; simp [h, proximity_coe, proximity_top]
    · rw [logCounting_coe_eq_logCounting_sub_const_zero, ← logCounting_inv]; rfl
  set C₂ := Real.posLog ‖β₀‖ + Real.log 2 +
    max |Real.log ‖h 0‖| |Real.log ‖meromorphicTrailingCoeffAt h 0‖|
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hC₁] with r hr1 hrC₁
  have hN2 := countingFnTwo_le_countingFn F (β₀ : WithTop ℂ) hr1
  have hNT : countingFn F (β₀ : WithTop ℂ) r ≤ characteristic F (β₀ : WithTop ℂ) r := by
    rw [countingFn_def]; exact le_add_of_nonneg_left (proximity_nonneg _)
  have hsh := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := β₀) (r := r) hFm)).1
  have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le hh (R := r))).1
  have hF_le : characteristic F ⊤ r ≤ 5 * characteristic g ⊤ r + C₁ := by
    rw [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hrC₁; linarith [(abs_le.mp hrC₁).2]
  have hFβ : characteristic F (β₀ : WithTop ℂ) r ≤ characteristic F ⊤ r + C₂ := by
    rw [hchar]; dsimp [C₂, h] at hinv ⊢; linarith
  linarith

/-- Refutation of Lemma 2.8: exhibits a concrete parameter tuple satisfying both
`IsPolyParamsCorrected` and `IsPolyParams` with all roots of `polyP` simple, the corrected values
`\beta_j = a / \gamma_j^*`, transcendental entire `f = lem28Fn`, and `L(z, f) = f(z + \pi i)`
such that `H(F, G) \not\equiv 0`, `F, G` share `(1, t)` for all `t \ge 2`, and `f, L` share
`(\infty, k)` for all `k`, yet the claimed inequality fails for every `t \ge 2`. -/
theorem lemma_2_8_disproof :
    ∃ (a b c d : ℂ) (n m : ℕ) (bL : Fin 1 → ℂ → ℂ) (cL : Fin 1 → ℂ)
      (f : ℂ → ℂ) (ω β : Fin m → ℂ),
      IsPolyParamsCorrected a b c d n m ∧ IsPolyParams a b c d n m ∧ 2 * m + 3 ≤ n ∧
        Function.Injective ω ∧
        (∀ z : ℂ, IsOmegaRoot c d n m z ↔ ∃ j, ω j = z) ∧
        (∀ j, β j = a / gammaValCorrected b c n m (ω j) ∧ β j ≠ 0) ∧
        (∀ z : ℂ, (polyP a b c d n m).eval z = 0 → (polyP a b c d n m).rootMultiplicity z = 1) ∧
        Meromorphic f ∧ IsTranscendental f ∧ IsLinearDiffCoeffs f bL ∧
        SatisfiesSumOne bL ∧
        let L := evalLinearDiffPoly bL cL f
        let F := fun z ↦ ratW a b c d n m (f z)
        let G := fun z ↦ ratW a b c d n m (L z)
        IsTranscendental L ∧ ¬ fnH F G =ᶠ[codiscrete ℂ] 0 ∧
        (∀ t : ℕ, 2 ≤ t → SharesValue F G 1 (t : WithTop ℕ)) ∧
        (∀ k : ℕ, SharesValue f L ⊤ (k : WithTop ℕ)) ∧
        ∀ t : ℕ, 2 ≤ t → ¬ ∃ (S₁ S₂ : ℝ → ℝ),
          IsSmallError f S₁ ∧ IsSmallError L S₂ ∧
          ∃ E : Set ℝ, HasZeroUpperDensity E ∧
            ∀ᶠ r : ℝ in atTop, r ∉ E →
              (n : ℝ) * ((m : ℝ) + 1 / 2) * (characteristic f ⊤ r + characteristic L ⊤ r) ≤
                2 * (reducedCountingFn f 0 r + reducedCountingFn L 0 r) +
                  reducedCountingFn f ⊤ r + reducedCountingFn L ⊤ r +
                  (∑ j : Fin m, countingFnTwo F (β j : WithTop ℂ) r) +
                  (∑ j : Fin m, countingFnTwo G (β j : WithTop ℂ) r) +
                  diffMultCountingFn f L ⊤ r -
                  ((t : ℝ) - 3 / 2) * diffMultCountingFn F G 1 r + S₁ r + S₂ r := by
  let a : ℂ := (lem28ParamA : ℂ); let b : ℂ := 10 / 3; let c : ℂ := 5; let d : ℂ := 2
  let bL : Fin 1 → ℂ → ℂ := ![fun _ ↦ 1]; let cL : Fin 1 → ℂ := ![↑Real.pi * Complex.I]
  let ω : Fin 1 → ℂ := ![-1]; let β : Fin 1 → ℂ := ![a / gammaValCorrected b c 5 1 (-1)]
  have hβ0_ne : β 0 ≠ 0 := by
    dsimp [β, a, b, c]; rw [gammaValCorrected_def]
    have hg : -((2 * (10 / 3 : ℂ) * (1 : ℕ) * (-1 : ℂ) ^ (2 * 1) +
        5 * (1 : ℕ) * (-1 : ℂ) ^ 1) / ((5 : ℕ) * (-1 : ℂ) ^ 5)) = (1 / 3 : ℂ) := by norm_num
    rw [hg]; exact div_ne_zero (Complex.ofReal_ne_zero.mpr lem28ParamA_ne_zero) (by norm_num)
  have hbL : IsLinearDiffCoeffs lem28Fn bL := by
    rw [isLinearDiffCoeffs_def]
    refine ⟨fun j ↦ by fin_cases j; exact isSmallFunction_const isTranscendental_lem28Fn 1,
      fun h0 ↦ by
        obtain ⟨_, hz⟩ := Filter.Eventually.exists (mem_codiscrete_iff_forall_mem_nhdsNE.mp h0 0)
        simp [bL] at hz⟩
  have hsum : SatisfiesSumOne bL := by
    rw [satisfiesSumOne_def]; exact Eventually.of_forall fun _ ↦ by simp [bL]
  have hL_eq : evalLinearDiffPoly bL cL lem28Fn = lem28Shift :=
    funext fun z ↦ by simp [evalLinearDiffPoly_zero_order, bL, cL, lem28Shift_eq]
  refine ⟨a, b, c, d, 5, 1, bL, cL, lem28Fn, ω, β,
    isPolyParamsCorrected_lem28, isPolyParams_lem28, by decide,
    fun i j _ ↦ Subsingleton.elim i j, fun z ↦ ?_, fun j ↦ ?_,
    fun z hz ↦ (lem28_polyP_simple_zero hz).2,
    meromorphic_of_differentiable differentiable_lem28Fn, isTranscendental_lem28Fn, hbL, hsum,
    by rw [hL_eq]; exact isTranscendental_lem28Shift, by rw [hL_eq]; exact lem28_H_ne_zero,
    fun t _ ↦ by rw [hL_eq]; exact lem28_shares_one_inf.mono le_top, fun k ↦ ?_, ?_⟩
  · constructor
    · exact fun hz ↦ ⟨0, (lem28_omegaRoot_eq_neg_one hz).symm⟩
    · rintro ⟨j, rfl⟩; fin_cases j; rw [isOmegaRoot_def]; dsimp [ω, c, d]; norm_num
  · obtain rfl : j = 0 := Subsingleton.elim j 0; exact ⟨rfl, hβ0_ne⟩
  · rw [hL_eq, sharesValue_iff]; intro z
    simp [valueMultiplicity_top_eq_poleMultiplicity,
      poleMultiplicity_eq_zero_of_analyticAt (differentiable_lem28Fn.analyticAt z),
      poleMultiplicity_eq_zero_of_analyticAt (differentiable_lem28Shift.analyticAt z)]
  · intro t ht ⟨S₁, S₂, hS₁, hS₂, E, hE, hineq⟩
    rw [hL_eq] at hS₂ hineq
    set F : ℂ → ℂ := fun z ↦ ratW a b c d 5 1 (lem28Fn z)
    set G : ℂ → ℂ := fun z ↦ ratW a b c d 5 1 (lem28Shift z)
    obtain ⟨K_f, hK_f⟩ := countingFn_zero_le_characteristic_top_add
      (meromorphic_of_differentiable differentiable_lem28Fn)
    obtain ⟨K_L, hK_L⟩ := countingFn_zero_le_characteristic_top_add
      (meromorphic_of_differentiable differentiable_lem28Shift)
    obtain ⟨C_F, hC_F⟩ := characteristic_ratW_bound differentiable_lem28Fn
      isTranscendental_lem28Fn (β 0)
    obtain ⟨C_G, hC_G⟩ := characteristic_ratW_bound differentiable_lem28Shift
      isTranscendental_lem28Shift (β 0)
    obtain ⟨E₁, hE₁, hS₁_bd⟩ := hS₁; obtain ⟨E₂, hE₂, hS₂_bd⟩ := hS₂
    have hE_all := hasZeroUpperDensity_union hE (hasZeroUpperDensity_union hE₁ hE₂)
    set C_tot : ℝ := 2 * (K_f + K_L) + C_F + C_G
    have hsmall : ∀ᶠ r : ℝ in atTop, r ∉ E ∪ (E₁ ∪ E₂) →
        (1 / 4 : ℝ) * (characteristic lem28Fn ⊤ r + characteristic lem28Shift ⊤ r) ≤ C_tot := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), hineq, hC_F, hC_G,
        hS₁_bd (1 / 4) (by norm_num), hS₂_bd (1 / 4) (by norm_num)] with
        r hr1 hmain hCF_r hCG_r hs1_r hs2_r hrE
      have h0 := hmain (fun h ↦ hrE (Or.inl h))
      have hrf0 : reducedCountingFn lem28Fn 0 r ≤ characteristic lem28Fn ⊤ r + K_f := by
        rw [reducedCountingFn_def]
        exact (truncatedLogCounting_le hr1).trans (by rw [← countingFn_def]; exact hK_f r hr1)
      have hrL0 : reducedCountingFn lem28Shift 0 r ≤ characteristic lem28Shift ⊤ r + K_L := by
        rw [reducedCountingFn_def]
        exact (truncatedLogCounting_le hr1).trans (by rw [← countingFn_def]; exact hK_L r hr1)
      have hdiff_fg : 0 ≤ ((t : ℝ) - 3 / 2) * diffMultCountingFn F G 1 r :=
        mul_nonneg (by
            have h2t : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
            linarith)
          (diffMultCountingFn_nonneg F G 1 hr1)
      have hs1_le := (le_abs_self (S₁ r)).trans (hs1_r fun h ↦ hrE (Or.inr (Or.inl h)))
      have hs2_le := (le_abs_self (S₂ r)).trans (hs2_r fun h ↦ hrE (Or.inr (Or.inr h)))
      simp only [Nat.cast_ofNat, Nat.cast_one, Fin.sum_univ_one] at h0
      rw [reducedCountingFn_top_eq_zero_of_differentiable differentiable_lem28Fn r,
        reducedCountingFn_top_eq_zero_of_differentiable differentiable_lem28Shift r,
        diffMultCountingFn_top_eq_zero_of_differentiable differentiable_lem28Fn r] at h0
      change _ ≤ _ at hCF_r hCG_r; linarith
    have hgt : ∀ᶠ r : ℝ in atTop, C_tot < (1 / 4 : ℝ) * (characteristic lem28Fn ⊤ r +
        characteristic lem28Shift ⊤ r) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ),
        isTranscendental_lem28Fn.tendsto_characteristic_top_atTop.eventually_gt_atTop (4 * C_tot)]
        with r hr1 hTf
      linarith [characteristic_nonneg (f := lem28Shift) (a := ⊤) hr1]
    obtain ⟨r, hrE, hle, hlt⟩ := (hE_all.frequently_notMem.and_eventually (hsmall.and hgt)).exists
    linarith [hle hrE]

/-- Universal negation of Lemma 2.8 under `IsPolyParamsCorrected` and
corrected values `\beta_j = a / \gamma_j^*`. -/
theorem lemma_2_8_literal_false :
    ¬ (∀ (a b c d : ℂ) (n m kL : ℕ) (bL : Fin (kL + 1) → ℂ → ℂ) (cL : Fin (kL + 1) → ℂ)
      (f : ℂ → ℂ) (ω β : Fin m → ℂ) (t k : ℕ),
      IsPolyParamsCorrected a b c d n m → 2 * m + 3 ≤ n →
      Function.Injective ω →
      (∀ z : ℂ, IsOmegaRoot c d n m z ↔ ∃ j, ω j = z) →
      (∀ j, β j = a / gammaValCorrected b c n m (ω j) ∧ β j ≠ 0) →
      Meromorphic f → IsTranscendental f → IsLinearDiffCoeffs f bL →
      IsTranscendental (evalLinearDiffPoly bL cL f) →
      ¬ fnH (fun z ↦ ratW a b c d n m (f z))
        (fun z ↦ ratW a b c d n m (evalLinearDiffPoly bL cL f z)) =ᶠ[codiscrete ℂ] 0 →
      2 ≤ t →
      SharesValue (fun z ↦ ratW a b c d n m (f z))
        (fun z ↦ ratW a b c d n m (evalLinearDiffPoly bL cL f z)) 1 (t : WithTop ℕ) →
      SharesValue f (evalLinearDiffPoly bL cL f) ⊤ (k : WithTop ℕ) →
      ∃ (S₁ S₂ : ℝ → ℝ),
        IsSmallError f S₁ ∧ IsSmallError (evalLinearDiffPoly bL cL f) S₂ ∧
        ∃ E : Set ℝ, HasZeroUpperDensity E ∧
          ∀ᶠ r : ℝ in atTop, r ∉ E →
            (n : ℝ) * ((m : ℝ) + 1 / 2) *
              (characteristic f ⊤ r + characteristic (evalLinearDiffPoly bL cL f) ⊤ r) ≤
              2 * (reducedCountingFn f 0 r +
                reducedCountingFn (evalLinearDiffPoly bL cL f) 0 r) +
                reducedCountingFn f ⊤ r +
                reducedCountingFn (evalLinearDiffPoly bL cL f) ⊤ r +
                (∑ j : Fin m,
                  countingFnTwo (fun z ↦ ratW a b c d n m (f z)) (β j : WithTop ℂ) r) +
                (∑ j : Fin m, countingFnTwo
                  (fun z ↦ ratW a b c d n m (evalLinearDiffPoly bL cL f z))
                  (β j : WithTop ℂ) r) +
                diffMultCountingFn f (evalLinearDiffPoly bL cL f) ⊤ r -
                ((t : ℝ) - 3 / 2) * diffMultCountingFn (fun z ↦ ratW a b c d n m (f z))
                  (fun z ↦ ratW a b c d n m (evalLinearDiffPoly bL cL f z)) 1 r +
                S₁ r + S₂ r) := by
  intro h
  obtain ⟨a, b, c, d, n, m, bL, cL, f, ω, β, hpc, _, hmn, hinj, hω, hβ, _, hfm, hftr, hbL, _,
    hLtr, hH, hFG1, hfLk, hfail⟩ := lemma_2_8_disproof
  exact hfail 2 le_rfl
    (h a b c d n m 0 bL cL f ω β 2 0 hpc hmn hinj hω hβ hfm hftr hbL hLtr hH le_rfl
      (hFG1 2 le_rfl) (hfLk 0))

end Papers.arxiv_2009_12854
