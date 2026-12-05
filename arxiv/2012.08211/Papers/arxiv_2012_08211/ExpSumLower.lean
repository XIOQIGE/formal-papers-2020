module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Wright, "The H and J functionals in
   the theory of complete exponential sums", arXiv:2012.08211v1, https://arxiv.org/abs/2012.08211v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08211.MainTheorems

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.NumberTheory.Padics.RingHoms
import PaperLib.NumberTheory.LocalField.TateIntegral
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Section 6 Lower Bounds and Theorem 1.1

Formalizes Section 6 and Theorem 1.1 of `arXiv:2012.08211v1`:
- `univarSublevelSup` (`S_P`), `univarAlpha` (`α_P`), and their lower/upper bounds via Fubini on
  `ℤ_p × ℤ_p` and `∫_{ℤ_p} |w|^{-1/2} dw = 1 + p^{-1/2} < 4`.
- `exists_padic_lower_bound`: the nonarchimedean analogue of eq. (13) with nonzero
  witness `w ∈ ℤ_p \ {0}`.
- `completeExpSum_bound` (eq. (1)) and `completeExpSum_lower_bound` (repaired eq. (2) with
  `a ≠ 0` and without the spurious `p^{-m}` factor; see `README.md#formalization-notes`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_08211

open MeasureTheory Polynomial Set
open scoped NNReal ENNReal ValuativeRel

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma p_pos : (0 : ℝ) < p := zero_lt_one.trans one_lt_p

private lemma rpow_neg_half_eq_re (w : ℚ_[p]) :
    ‖w‖ ^ (-(1 / 2 : ℝ)) =
      RCLike.re (((TauCeti.normalizedAbsoluteValue ℚ_[p] w : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1)) := by
  have hnorm : (TauCeti.normalizedAbsoluteValue ℚ_[p] w : ℝ) = ‖w‖ := by
    change (((TauCeti.normalizedAbsoluteValue ℚ_[p] w : ℚ≥0) : ℝ≥0) : ℝ) = ‖w‖
    rw [Padic.normalizedAbsoluteValue_eq_nnnorm p, coe_nnNorm]
  rw [hnorm, show ((1 / 2 : ℂ) - 1) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (norm_nonneg w), RCLike.re_to_complex, Complex.ofReal_re]

private lemma restrict_int_sdiff_zero [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] :
    (TauCeti.localAddHaar ℚ_[p]).restrict ((𝒪[ℚ_[p]] : Set ℚ_[p]) \ {0}) =
      (TauCeti.localAddHaar ℚ_[p]).restrict (padicIntSet p) :=
  padicIntSet_eq_integerRing (p := p) ▸ Measure.restrict_congr_set (sdiff_ae_eq_self.mpr
    (measure_mono_null inter_subset_right
      (TauCeti.addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField
        (TauCeti.localAddHaar ℚ_[p]) 0)))

private lemma integral_norm_rpow_neg_half_lt_four [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] :
    ∫ w in padicIntSet p, ‖w‖ ^ (-(1 / 2 : ℝ)) ∂(TauCeti.localAddHaar ℚ_[p]) < 4 := by
  let t : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ))
  have hs : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have ht_lt : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_p (by norm_num)
  have ht_sq : t ^ 2 = (p : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (p_pos (p := p)).le]
    norm_num; rw [Real.rpow_neg_one]
  rw [← restrict_int_sdiff_zero,
    integral_congr_ae (Filter.Eventually.of_forall rpow_neg_half_eq_re),
    integral_re (TauCeti.integrableOn_cpow_sub_one_normalizedAbsoluteValue
      (K := ℚ_[p]) (s := (1 / 2 : ℂ)) hs),
    TauCeti.setIntegral_cpow_sub_one_normalizedAbsoluteValue (K := ℚ_[p]) (s := (1 / 2 : ℂ)) hs,
    Padic.natCard_residueField, TauCeti.localEulerFactor_padic,
    show (p : ℂ) ^ (-(1 / 2 : ℂ)) = (t : ℂ) by
      rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg p)],
    RCLike.re_to_complex, show (1 - (p : ℂ)⁻¹) * (1 - (t : ℂ))⁻¹ =
      (((1 - (p : ℝ)⁻¹) * (1 - t)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re,
    show (1 - (p : ℝ)⁻¹) * (1 - t)⁻¹ = 1 + t by
      rw [← ht_sq]; field_simp [sub_ne_zero.mpr ht_lt.ne']; ring]
  linarith

private lemma univarJ_smul_le {w : ℚ_[p]} (hw : ‖w‖ ≤ 1) (P : ℚ_[p][X]) (z : ℚ_[p]) :
    univarJ (w • P) z ≤ univarJ P z := by
  rw [univarJ_le_iff (univarJ_nonneg P z)]
  intro k hk
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [LinearMap.map_smul, eval_smul, smul_eq_mul, norm_mul,
    Real.mul_rpow (norm_nonneg w) (norm_nonneg _)]
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_le_one (norm_nonneg w) hw (inv_nonneg.mpr (Nat.cast_nonneg k)))).trans
    (hasseDeriv_rpow_le_univarJ P z hk2)

private lemma univarJInf_smul_le {w : ℚ_[p]} (hw : ‖w‖ ≤ 1) (P : ℚ_[p][X]) :
    univarJInf (w • P) ≤ univarJInf P := by
  obtain ⟨z, hz, hz_eq⟩ := exists_mem_padicIntSet_univarJ_eq_univarJInf P
  exact (univarJInf_le hz).trans ((univarJ_smul_le hw P z).trans_eq hz_eq)

private lemma univarJ_smul_eq_of_norm_eq {u v : ℚ_[p]} (h : ‖u‖ = ‖v‖) (P : ℚ_[p][X])
    (z : ℚ_[p]) : univarJ (u • P) z = univarJ (v • P) z := by
  have hle : ∀ a b : ℚ_[p], ‖a‖ = ‖b‖ → univarJ (a • P) z ≤ univarJ (b • P) z := fun a b hab ↦ by
    rw [univarJ_le_iff (univarJ_nonneg (b • P) z)]
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hnorm : ‖((a • P).hasseDeriv k).eval z‖ = ‖((b • P).hasseDeriv k).eval z‖ := by
      rw [LinearMap.map_smul, LinearMap.map_smul, eval_smul, eval_smul, smul_eq_mul, smul_eq_mul,
        norm_mul, norm_mul, hab]
    rw [hnorm]; exact hasseDeriv_rpow_le_univarJ (b • P) z hk2
  exact le_antisymm (hle u v h) (hle v u h.symm)

private lemma univarJInf_smul_eq_of_norm_eq {u v : ℚ_[p]} (h : ‖u‖ = ‖v‖) (P : ℚ_[p][X]) :
    univarJInf (u • P) = univarJInf (v • P) := by
  simp only [univarJInf_def, univarJ_smul_eq_of_norm_eq h]

private lemma inv_max_one_univarJInf_smul_le {w : ℚ_[p]} (hw0 : w ≠ 0) (hw1 : ‖w‖ ≤ 1)
    (P : ℚ_[p][X]) :
    (max 1 (univarJInf (w • P)))⁻¹ ≤
      ‖w‖ ^ (-(1 / 2 : ℝ)) * (max 1 (univarJInf P))⁻¹ := by
  have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have ha_pos : 0 < ‖w‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hwp _
  have hprod_le : ‖w‖ ^ (1 / 2 : ℝ) * max 1 (univarJInf P) ≤ max 1 (univarJInf (w • P)) := by
    rw [mul_max_of_nonneg _ _ ha_pos.le]
    refine max_le ?_ ((univarJInf_smul_ge hw1 P).trans (le_max_right _ _))
    rw [mul_one]
    exact (Real.rpow_le_one hwp.le hw1 (by norm_num)).trans (le_max_left _ _)
  have hM_pos : 0 < max 1 (univarJInf P) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hinv := inv_anti₀ (mul_pos ha_pos hM_pos) hprod_le
  rwa [mul_inv, ← Real.rpow_neg hwp.le] at hinv

private lemma norm_map_intPoly_eval_le_one (g : ℤ[X]) {z : ℚ_[p]} (hz : z ∈ padicIntSet p) :
    ‖(g.map (Int.castRingHom ℚ_[p])).eval z‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  refine norm_sum_padic_le _ _ zero_le_one fun i _ ↦ ?_
  rw [coeff_map, eq_intCast, norm_mul, norm_pow]
  have h1 : ‖(g.coeff i : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one (p := p) (g.coeff i)
  have h2 : ‖z‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_padicIntSet_iff.mp hz)
  exact (mul_le_mul h1 h2 (pow_nonneg (norm_nonneg z) i) zero_le_one).trans_eq (one_mul 1)

private lemma sublevel_measure_eq_oscInt_integral [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (P : ℚ_[p][X]) (a b : ℚ_[p]) :
    (((TauCeti.localAddHaar ℚ_[p]).real
        {z ∈ padicIntSet p | ‖P.eval z - a - b * z‖ ≤ 1} : ℝ) : ℂ) =
      ∫ w in padicIntSet p, padicAddChar p (-(a * w)) *
        univarOscIntFull (w • (P - C b * X)) ∂(TauCeti.localAddHaar ℚ_[p]) := by
  let D : Set ℚ_[p] := {z ∈ padicIntSet p | ‖P.eval z - a - b * z‖ ≤ 1}
  have h1 : (((TauCeti.localAddHaar ℚ_[p]).real D : ℝ) : ℂ) =
      ∫ z in padicIntSet p, (if ‖P.eval z - a - b * z‖ ≤ 1 then (1 : ℂ) else 0)
        ∂(TauCeti.localAddHaar ℚ_[p]) := by
    have hind : (fun z : ℚ_[p] ↦ if ‖P.eval z - a - b * z‖ ≤ 1 then (1 : ℂ) else 0) =
        Set.indicator {z : ℚ_[p] | ‖P.eval z - a - b * z‖ ≤ 1} (fun _ ↦ (1 : ℂ)) := by
      ext z; by_cases h : ‖P.eval z - a - b * z‖ ≤ 1 <;> simp [h]
    have hS_meas : MeasurableSet {z : ℚ_[p] | ‖P.eval z - a - b * z‖ ≤ 1} :=
      (isClosed_le (continuous_norm.comp
        ((P.continuous.sub continuous_const).sub (continuous_const.mul continuous_id)))
        continuous_const).measurableSet
    rw [hind, setIntegral_indicator hS_meas]
    change _ = ∫ _ in D, (1 : ℂ) ∂(TauCeti.localAddHaar ℚ_[p])
    rw [setIntegral_const, Complex.real_smul, mul_one]
  rw [h1]
  have hinner : ∀ z : ℚ_[p],
      (if ‖P.eval z - a - b * z‖ ≤ 1 then (1 : ℂ) else 0) =
        ∫ w in padicIntSet p, padicAddChar p (w * (P.eval z - a - b * z))
          ∂(TauCeti.localAddHaar ℚ_[p]) := fun z ↦ by
    rw [← integral_padicAddChar_mul_padicIntSet (p := p) (P.eval z - a - b * z)]
    refine setIntegral_congr_fun measurableSet_padicIntSet fun w _ ↦ ?_
    rw [mul_comm]
  simp_rw [hinner]
  let μ : Measure ℚ_[p] := (TauCeti.localAddHaar ℚ_[p]).restrict (padicIntSet p)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, localAddHaar_padicIntSet]⟩
  have hcont : Continuous (fun q : ℚ_[p] × ℚ_[p] ↦
      padicAddChar p (q.2 * (P.eval q.1 - a - b * q.1))) :=
    continuous_padicAddChar.comp (continuous_snd.mul
      (((P.continuous.comp continuous_fst).sub continuous_const).sub
        (continuous_const.mul continuous_fst)))
  have hint_prod : Integrable
      (Function.uncurry fun z w : ℚ_[p] ↦ padicAddChar p (w * (P.eval z - a - b * z)))
      (μ.prod μ) :=
    Integrable.of_bound hcont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ by simp [Function.uncurry])
  change ∫ z, ∫ w, padicAddChar p (w * (P.eval z - a - b * z)) ∂μ ∂μ = _
  rw [MeasureTheory.integral_integral_swap hint_prod]
  refine setIntegral_congr_fun measurableSet_padicIntSet fun w _ ↦ ?_
  rw [univarOscIntFull_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_padicIntSet fun z _ ↦ ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [eval_smul, eval_sub, eval_mul, eval_C, eval_X, smul_eq_mul]
  ring

private lemma sublevel_measure_lower_bound_of_approx_deriv
    [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {P : ℚ_[p][X]} {z₀ b : ℚ_[p]} (hz₀ : z₀ ∈ padicIntSet p)
    (hJ : univarJ P z₀ = univarJInf P) (hb : ‖b - P.derivative.eval z₀‖ ≤ 1) :
    let a : ℚ_[p] := P.eval z₀ - b * z₀
    let D : Set ℚ_[p] := {z ∈ padicIntSet p | ‖P.eval z - a - b * z‖ ≤ 1}
    (p : ℝ)⁻¹ * (max 1 (univarJInf P))⁻¹ < (TauCeti.localAddHaar ℚ_[p]).real D ∧
      ((∃ k : ℤ, univarJInf P = (p : ℝ) ^ k) →
        (max 1 (univarJInf P))⁻¹ ≤ (TauCeti.localAddHaar ℚ_[p]).real D) := by
  intro a D
  let M : ℝ := max 1 (univarJInf P)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  have hinv_pos : 0 < M⁻¹ := inv_pos.mpr hM_pos
  have hinv_le1 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM_ge1
  have hsub : padicBall p z₀ M⁻¹ ∩ padicIntSet p ⊆ D := by
    intro z ⟨hz_ball, hz_int⟩
    refine ⟨hz_int, ?_⟩
    let h : ℚ_[p] := z - z₀
    have hh_ball : ‖h‖ ≤ M⁻¹ := mem_padicBall_iff.mp hz_ball
    have hh_le1 : ‖h‖ ≤ 1 := hh_ball.trans hinv_le1
    have htaylor : P.eval z - P.eval z₀ =
        ∑ k ∈ Finset.Icc 1 P.natDegree, (P.hasseDeriv k).eval z₀ * h ^ k := by
      have hdeg : (taylor z₀ P).natDegree < P.natDegree + 1 := by
        rw [natDegree_taylor]; exact Nat.lt_succ_of_le le_rfl
      have ht : P.eval z = (taylor z₀ P).eval h := by
        dsimp [h]; rw [taylor_eval, sub_add_cancel]
      rw [ht, eval_eq_sum_range' hdeg, Finset.sum_range_succ']
      simp only [taylor_coeff, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one,
        add_sub_cancel_right]
      refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun _ _ _ _ heq ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
          by have := Finset.mem_Icc.mp hk; omega⟩) fun _ _ ↦ rfl
      rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hdecomp : P.eval z - a - b * z =
        (P.derivative.eval z₀ - b) * h +
          ∑ k ∈ Finset.Icc 2 P.natDegree, (P.hasseDeriv k).eval z₀ * h ^ k := by
      have heq1 : P.eval z - a - b * z = (P.eval z - P.eval z₀) - b * h := by
        dsimp [a, h]; ring
      rw [heq1, htaylor]
      rcases eq_or_ne P.natDegree 0 with h0 | h0
      · have hd0 : P.derivative = 0 := eq_C_of_natDegree_eq_zero h0 ▸ derivative_C
        simp [h0, hd0]
      · have hsplit : Finset.Icc 1 P.natDegree = insert 1 (Finset.Icc 2 P.natDegree) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), hasseDeriv_one, pow_one]
        ring
    rw [hdecomp]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_sub_rev]
      exact (mul_le_mul hb hh_le1 (norm_nonneg h) zero_le_one).trans_eq (one_mul 1)
    · refine norm_sum_padic_le _ _ zero_le_one fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hhasse : ‖(P.hasseDeriv k).eval z₀‖ ≤ M ^ k := by
        have h1 : ‖(P.hasseDeriv k).eval z₀‖ ^ ((k : ℝ)⁻¹) ≤ M :=
          (hasseDeriv_rpow_le_univarJ P z₀ hk2).trans ((hJ ▸ le_max_right 1 (univarJInf P)))
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1 (Nat.cast_nonneg k)
        rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hk_ne, Real.rpow_one,
          Real.rpow_natCast] at h2
      rw [norm_mul, norm_pow]
      exact (mul_le_mul hhasse (pow_le_pow_left₀ (norm_nonneg h) hh_ball k)
        (pow_nonneg (norm_nonneg h) k) (pow_nonneg hM_pos.le k)).trans_eq
        (by rw [← mul_pow, mul_inv_cancel₀ hM_pos.ne', one_pow])
  have hD_fin : TauCeti.localAddHaar ℚ_[p] D ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [localAddHaar_padicIntSet]) (measure_mono fun _ h ↦ h.1)
  have hmono := measureReal_mono hsub hD_fin
  refine ⟨?_, ?_⟩
  · have hgt := localAddHaar_real_padicBall_inter_padicIntSet_gt hz₀ hinv_pos
    rw [min_eq_right hinv_le1] at hgt
    exact hgt.trans_le hmono
  · rintro ⟨k, hk⟩
    have hM_zpow : M⁻¹ = (p : ℝ) ^ (-(max 0 k)) := by
      dsimp [M]; rw [hk]
      by_cases hk0 : 0 ≤ k
      · rw [max_eq_right hk0, max_eq_right (one_le_zpow₀ (one_lt_p (p := p)).le hk0), zpow_neg]
      · push Not at hk0
        rw [max_eq_left hk0.le, max_eq_left (zpow_le_one_of_nonpos₀ (one_lt_p (p := p)).le hk0.le),
          inv_one, neg_zero, zpow_zero]
    have hball_eq := localAddHaar_real_padicBall_inter_padicIntSet_zpow hz₀ (max 0 k)
    rw [← hM_zpow, min_eq_right hinv_le1] at hball_eq
    exact hball_eq.symm.trans_le hmono

private def alphaAt [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (P : ℚ_[p][X]) (b : ℚ_[p]) : ℝ :=
  sSup {r : ℝ | ∃ w : ℚ_[p], w ∈ padicIntSet p ∧ w ≠ 0 ∧
    r = max 1 (univarJInf (w • P)) * ‖univarOscIntFull (w • (P - C b * X))‖}

private lemma alphaAt_bddAbove [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (P : ℚ_[p][X]) (b : ℚ_[p]) :
    BddAbove {r : ℝ | ∃ w : ℚ_[p], w ∈ padicIntSet p ∧ w ≠ 0 ∧
      r = max 1 (univarJInf (w • P)) * ‖univarOscIntFull (w • (P - C b * X))‖} := by
  refine ⟨max 1 (univarJInf P), ?_⟩
  rintro r ⟨w, hw, _, rfl⟩
  have h1 : max 1 (univarJInf (w • P)) ≤ max 1 (univarJInf P) :=
    max_le (le_max_left _ _) ((univarJInf_smul_le (mem_padicIntSet_iff.mp hw) P).trans
      (le_max_right _ _))
  exact (mul_le_of_le_one_right (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le
    (norm_univarOscIntFull_le_one _)).trans h1

private lemma alphaAt_nonempty [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (P : ℚ_[p][X]) (b : ℚ_[p]) :
    {r : ℝ | ∃ w : ℚ_[p], w ∈ padicIntSet p ∧ w ≠ 0 ∧
      r = max 1 (univarJInf (w • P)) * ‖univarOscIntFull (w • (P - C b * X))‖}.Nonempty :=
  ⟨max 1 (univarJInf ((1 : ℚ_[p]) • P)) * ‖univarOscIntFull ((1 : ℚ_[p]) • (P - C b * X))‖,
    1, by simp, one_ne_zero, rfl⟩

private lemma alphaAt_nonneg [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (P : ℚ_[p][X]) (b : ℚ_[p]) : 0 ≤ alphaAt P b :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦
    hr ▸ mul_nonneg (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le (norm_nonneg _)

private lemma alphaAt_lower_bound_of_approx_deriv [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {P : ℚ_[p][X]} {z₀ b : ℚ_[p]} (hz₀ : z₀ ∈ padicIntSet p)
    (hJ : univarJ P z₀ = univarJInf P) (hb : ‖b - P.derivative.eval z₀‖ ≤ 1) :
    (1 / 4 : ℝ) * (p : ℝ)⁻¹ < alphaAt P b ∧
      ((∃ k : ℤ, univarJInf P = (p : ℝ) ^ k) → (1 / 4 : ℝ) < alphaAt P b) := by
  let a : ℚ_[p] := P.eval z₀ - b * z₀
  let D : Set ℚ_[p] := {z ∈ padicIntSet p | ‖P.eval z - a - b * z‖ ≤ 1}
  obtain ⟨hD_gt, hD_int⟩ := sublevel_measure_lower_bound_of_approx_deriv hz₀ hJ hb
  have hM_pos : 0 < max 1 (univarJInf P) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hinv_pos : 0 < (max 1 (univarJInf P))⁻¹ := inv_pos.mpr hM_pos
  have hD_le : (TauCeti.localAddHaar ℚ_[p]).real D ≤
      alphaAt P b * (max 1 (univarJInf P))⁻¹ *
        ∫ w in padicIntSet p, ‖w‖ ^ (-(1 / 2 : ℝ)) ∂(TauCeti.localAddHaar ℚ_[p]) := by
    have hnorm_eq : (TauCeti.localAddHaar ℚ_[p]).real D =
        ‖(((TauCeti.localAddHaar ℚ_[p]).real D : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
    rw [hnorm_eq, sublevel_measure_eq_oscInt_integral P a b]
    have hae : ∀ᵐ w ∂((TauCeti.localAddHaar ℚ_[p]).restrict (padicIntSet p)),
        ‖padicAddChar p (-(a * w)) * univarOscIntFull (w • (P - C b * X))‖ ≤
          alphaAt P b * (max 1 (univarJInf P))⁻¹ * ‖w‖ ^ (-(1 / 2 : ℝ)) := by
      have h0_null :
          (TauCeti.localAddHaar ℚ_[p]).restrict (padicIntSet p) ({0} : Set ℚ_[p]) = 0 := by
        rw [Measure.restrict_apply (MeasurableSet.singleton 0)]
        exact measure_mono_null inter_subset_left
          (TauCeti.addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField
            (TauCeti.localAddHaar ℚ_[p]) 0)
      have hne0 : ∀ᵐ w ∂((TauCeti.localAddHaar ℚ_[p]).restrict (padicIntSet p)), w ≠ 0 := by
        rw [ae_iff]; simp [h0_null]
      filter_upwards [ae_restrict_mem measurableSet_padicIntSet, hne0] with w hw hw0
      rw [norm_mul, norm_padicAddChar, one_mul]
      have hle_alpha : max 1 (univarJInf (w • P)) * ‖univarOscIntFull (w • (P - C b * X))‖ ≤
          alphaAt P b :=
        le_csSup (alphaAt_bddAbove P b) ⟨w, hw, hw0, rfl⟩
      have hMw_pos : 0 < max 1 (univarJInf (w • P)) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hI_le : ‖univarOscIntFull (w • (P - C b * X))‖ ≤
          alphaAt P b * (max 1 (univarJInf (w • P)))⁻¹ := by
        rwa [← div_eq_mul_inv, le_div_iff₀' hMw_pos]
      refine hI_le.trans ?_
      calc alphaAt P b * (max 1 (univarJInf (w • P)))⁻¹
          ≤ alphaAt P b * (‖w‖ ^ (-(1 / 2 : ℝ)) * (max 1 (univarJInf P))⁻¹) :=
            mul_le_mul_of_nonneg_left
              (inv_max_one_univarJInf_smul_le hw0 (mem_padicIntSet_iff.mp hw) P)
              (alphaAt_nonneg P b)
        _ = alphaAt P b * (max 1 (univarJInf P))⁻¹ * ‖w‖ ^ (-(1 / 2 : ℝ)) := by ring
    have hint_lhs : IntegrableOn (fun w : ℚ_[p] ↦
          ‖padicAddChar p (-(a * w)) * univarOscIntFull (w • (P - C b * X))‖)
        (padicIntSet p) (TauCeti.localAddHaar ℚ_[p]) := by
      have hfin : IsFiniteMeasure ((TauCeti.localAddHaar ℚ_[p]).restrict (padicIntSet p)) :=
        ⟨by simp [localAddHaar_padicIntSet]⟩
      have hcont_I : Continuous (fun w : ℚ_[p] ↦ univarOscIntFull (w • (P - C b * X))) := by
        have hcomp : (fun w : ℚ_[p] ↦ univarOscIntFull (w • (P - C b * X))) =
            fun w ↦ ∫ z in padicIntSet p,
              padicAddChar p (w * (P - C b * X).eval z) ∂(TauCeti.localAddHaar ℚ_[p]) := by
          ext w; simp [univarOscIntFull_def]
        rw [hcomp]
        refine continuous_of_dominated
          (bound := fun _ ↦ (1 : ℝ))
          (fun w ↦ (continuous_padicAddChar.comp
            (continuous_const.mul (P - C b * X).continuous)).aestronglyMeasurable)
          (fun w ↦ Filter.Eventually.of_forall fun z ↦ by simp)
          (integrable_const 1)
          (Filter.Eventually.of_forall fun z ↦
            continuous_padicAddChar.comp (continuous_id.mul continuous_const))
      exact ((continuous_padicAddChar.comp (continuous_const.mul continuous_id).neg).mul
        hcont_I).norm.continuousOn.integrableOn_compact isCompact_padicIntSet
    have hint_rhs : IntegrableOn (fun w : ℚ_[p] ↦
          alphaAt P b * (max 1 (univarJInf P))⁻¹ * ‖w‖ ^ (-(1 / 2 : ℝ)))
        (padicIntSet p) (TauCeti.localAddHaar ℚ_[p]) :=
      (integrableOn_norm_rpow_neg_half (p := p)).const_mul _
    calc ‖∫ w in padicIntSet p, padicAddChar p (-(a * w)) *
            univarOscIntFull (w • (P - C b * X)) ∂(TauCeti.localAddHaar ℚ_[p])‖
        ≤ ∫ w in padicIntSet p,
            ‖padicAddChar p (-(a * w)) * univarOscIntFull (w • (P - C b * X))‖
            ∂(TauCeti.localAddHaar ℚ_[p]) := norm_integral_le_integral_norm _
      _ ≤ ∫ w in padicIntSet p,
            alphaAt P b * (max 1 (univarJInf P))⁻¹ * ‖w‖ ^ (-(1 / 2 : ℝ))
            ∂(TauCeti.localAddHaar ℚ_[p]) := integral_mono_ae hint_lhs hint_rhs hae
      _ = alphaAt P b * (max 1 (univarJInf P))⁻¹ *
            ∫ w in padicIntSet p, ‖w‖ ^ (-(1 / 2 : ℝ)) ∂(TauCeti.localAddHaar ℚ_[p]) :=
          integral_const_mul _ _
  have hI_lt4 : ∫ w in padicIntSet p, ‖w‖ ^ (-(1 / 2 : ℝ)) ∂(TauCeti.localAddHaar ℚ_[p]) < 4 :=
    integral_norm_rpow_neg_half_lt_four
  have halpha_pos : 0 < alphaAt P b := by
    by_contra! hle
    have h0 : alphaAt P b = 0 := le_antisymm hle (alphaAt_nonneg P b)
    rw [h0, zero_mul, zero_mul] at hD_le
    linarith [mul_pos (inv_pos.mpr (p_pos (p := p))) hinv_pos]
  have hD_lt : (TauCeti.localAddHaar ℚ_[p]).real D <
      4 * alphaAt P b * (max 1 (univarJInf P))⁻¹ := by
    refine hD_le.trans_lt ?_
    calc alphaAt P b * (max 1 (univarJInf P))⁻¹ *
            ∫ w in padicIntSet p, ‖w‖ ^ (-(1 / 2 : ℝ)) ∂(TauCeti.localAddHaar ℚ_[p])
        < alphaAt P b * (max 1 (univarJInf P))⁻¹ * 4 :=
          mul_lt_mul_of_pos_left hI_lt4 (mul_pos halpha_pos hinv_pos)
      _ = 4 * alphaAt P b * (max 1 (univarJInf P))⁻¹ := by ring
  refine ⟨?_, fun hk ↦ ?_⟩
  · have hstrict : (p : ℝ)⁻¹ * (max 1 (univarJInf P))⁻¹ <
        4 * alphaAt P b * (max 1 (univarJInf P))⁻¹ := hD_gt.trans hD_lt
    have h1 := lt_of_mul_lt_mul_right hstrict hinv_pos.le
    linarith
  · have hstrict : (max 1 (univarJInf P))⁻¹ <
        4 * alphaAt P b * (max 1 (univarJInf P))⁻¹ := (hD_int hk).trans_lt hD_lt
    have h1 : (1 : ℝ) * (max 1 (univarJInf P))⁻¹ <
        4 * alphaAt P b * (max 1 (univarJInf P))⁻¹ := by simpa using hstrict
    have h2 := lt_of_mul_lt_mul_right h1 hinv_pos.le
    linarith

private lemma exists_witness_of_approx_deriv [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {P : ℚ_[p][X]} {z₀ b : ℚ_[p]} (hz₀ : z₀ ∈ padicIntSet p)
    (hJ : univarJ P z₀ = univarJInf P) (hb : ‖b - P.derivative.eval z₀‖ ≤ 1) :
    (∃ w ∈ padicIntSet p, w ≠ 0 ∧
      (1 / 4 : ℝ) * (p : ℝ)⁻¹ * (max 1 (univarJInf (w • P)))⁻¹ <
        ‖univarOscIntFull (w • (P - C b * X))‖) ∧
    ((∃ k : ℤ, univarJInf P = (p : ℝ) ^ k) →
      ∃ w ∈ padicIntSet p, w ≠ 0 ∧
        (1 / 4 : ℝ) * (max 1 (univarJInf (w • P)))⁻¹ <
          ‖univarOscIntFull (w • (P - C b * X))‖) := by
  obtain ⟨h1, h2⟩ := alphaAt_lower_bound_of_approx_deriv hz₀ hJ hb
  refine ⟨?_, fun hk ↦ ?_⟩
  · obtain ⟨r, ⟨w, hw, hw0, rfl⟩, hr⟩ := exists_lt_of_lt_csSup (alphaAt_nonempty P b) h1
    refine ⟨w, hw, hw0, ?_⟩
    have hMw_pos : 0 < max 1 (univarJInf (w • P)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [mul_comm (max 1 (univarJInf (w • P)))] at hr
    rwa [← div_eq_mul_inv, div_lt_iff₀ hMw_pos]
  · obtain ⟨r, ⟨w, hw, hw0, rfl⟩, hr⟩ := exists_lt_of_lt_csSup (alphaAt_nonempty P b) (h2 hk)
    refine ⟨w, hw, hw0, ?_⟩
    have hMw_pos : 0 < max 1 (univarJInf (w • P)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [mul_comm (max 1 (univarJInf (w • P)))] at hr
    rwa [← div_eq_mul_inv, div_lt_iff₀ hMw_pos]

end Helpers

section SectionSix

variable {p : ℕ} [Fact p.Prime]

/-- Section 6 sublevel-set supremum `S_P = sup_{a, b ∈ ℚ_p} |{z ∈ ℤ_p : |P(z) - a - bz| ≤ 1}|`. -/
def univarSublevelSup [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (P : ℚ_[p][X]) : ℝ :=
  sSup {r : ℝ | ∃ a b : ℚ_[p], r = (TauCeti.localAddHaar ℚ_[p]).real
    {z ∈ padicIntSet p | ‖P.eval z - a - b * z‖ ≤ 1}}

/-- Defining formula for `univarSublevelSup`. -/
theorem univarSublevelSup_def [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (P : ℚ_[p][X]) :
    univarSublevelSup P = sSup {r : ℝ | ∃ a b : ℚ_[p], r = (TauCeti.localAddHaar ℚ_[p]).real
      {z ∈ padicIntSet p | ‖P.eval z - a - b * z‖ ≤ 1}} := by rfl

/-- Section 6 sharpness functional `α_P = sup_{w ∈ ℤ_p \ {0}, b ∈ ℚ_p} max(1, J_{wP}) |I_{w P_b}|`.
Restricting to `w ≠ 0` matches the non-degenerate lower bound (`a ≠ 0`) while keeping the
supremum unconditionally bounded above by `max(1, J_P)`. -/
def univarAlpha [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (P : ℚ_[p][X]) : ℝ :=
  sSup {r : ℝ | ∃ w b : ℚ_[p], w ∈ padicIntSet p ∧ w ≠ 0 ∧
    r = max 1 (univarJInf (w • P)) * ‖univarOscIntFull (w • (P - C b * X))‖}

/-- Defining formula for `univarAlpha`. -/
theorem univarAlpha_def [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (P : ℚ_[p][X]) :
    univarAlpha P = sSup {r : ℝ | ∃ w b : ℚ_[p], w ∈ padicIntSet p ∧ w ≠ 0 ∧
      r = max 1 (univarJInf (w • P)) * ‖univarOscIntFull (w • (P - C b * X))‖} := by rfl

/-- Section 6 (`main.tex` L660–661): lower bound on `S_P = univarSublevelSup P`. -/
theorem univarSublevelSup_lower_bound [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (P : ℚ_[p][X]) :
    (p : ℝ)⁻¹ * (max 1 (univarJInf P))⁻¹ < univarSublevelSup P ∧
      ((∃ k : ℤ, univarJInf P = (p : ℝ) ^ k) →
        (max 1 (univarJInf P))⁻¹ ≤ univarSublevelSup P) := by
  obtain ⟨z₀, hz₀, hJ⟩ := exists_mem_padicIntSet_univarJ_eq_univarJInf P
  let b : ℚ_[p] := P.derivative.eval z₀
  have hb : ‖b - P.derivative.eval z₀‖ ≤ 1 := by simp [b]
  obtain ⟨h1, h2⟩ := sublevel_measure_lower_bound_of_approx_deriv hz₀ hJ hb
  have hbdd : BddAbove {r : ℝ | ∃ a b : ℚ_[p], r = (TauCeti.localAddHaar ℚ_[p]).real
      {z ∈ padicIntSet p | ‖P.eval z - a - b * z‖ ≤ 1}} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨a', b', rfl⟩
    have hfin : TauCeti.localAddHaar ℚ_[p] (padicIntSet p) ≠ ⊤ := by
      simp [localAddHaar_padicIntSet]
    have hsub : {z ∈ padicIntSet p | ‖P.eval z - a' - b' * z‖ ≤ 1} ⊆ padicIntSet p :=
      fun _ h ↦ h.1
    exact (measureReal_mono hsub hfin).trans_eq localAddHaar_real_padicIntSet
  have hmem : (TauCeti.localAddHaar ℚ_[p]).real
      {z ∈ padicIntSet p | ‖P.eval z - (P.eval z₀ - b * z₀) - b * z‖ ≤ 1} ≤
      univarSublevelSup P := le_csSup hbdd ⟨P.eval z₀ - b * z₀, b, rfl⟩
  exact ⟨h1.trans_le hmem, fun hk ↦ (h2 hk).trans hmem⟩

/-- Section 6 (`main.tex` L683–684): lower bound on `α_P = univarAlpha P`. -/
theorem univarAlpha_lower_bound [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (P : ℚ_[p][X]) :
    (1 / 4 : ℝ) * (p : ℝ)⁻¹ < univarAlpha P ∧
      ((∃ k : ℤ, univarJInf P = (p : ℝ) ^ k) → (1 / 4 : ℝ) < univarAlpha P) := by
  obtain ⟨z₀, hz₀, hJ⟩ := exists_mem_padicIntSet_univarJ_eq_univarJInf P
  let b : ℚ_[p] := P.derivative.eval z₀
  have hb : ‖b - P.derivative.eval z₀‖ ≤ 1 := by simp [b]
  obtain ⟨h1, h2⟩ := alphaAt_lower_bound_of_approx_deriv hz₀ hJ hb
  have hbdd : BddAbove {r : ℝ | ∃ w b : ℚ_[p], w ∈ padicIntSet p ∧ w ≠ 0 ∧
      r = max 1 (univarJInf (w • P)) * ‖univarOscIntFull (w • (P - C b * X))‖} := by
    refine ⟨max 1 (univarJInf P), ?_⟩
    rintro _ ⟨w, _, hw, _, rfl⟩
    exact (mul_le_of_le_one_right (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le
      (norm_univarOscIntFull_le_one _)).trans
      (max_le (le_max_left _ _) ((univarJInf_smul_le (mem_padicIntSet_iff.mp hw) P).trans
        (le_max_right _ _)))
  have hle : alphaAt P b ≤ univarAlpha P :=
    csSup_le_csSup hbdd (alphaAt_nonempty P b) fun _ ⟨w, hw, hw0, hr⟩ ↦ ⟨w, b, hw, hw0, hr⟩
  exact ⟨h1.trans_le hle, fun hk ↦ (h2 hk).trans_le hle⟩

/-- Section 6 (`main.tex` L643): uniform upper bound `α_P ≤ C_d` for `P.natDegree ≤ d < p`. -/
theorem univarAlpha_le_const (d : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
      (P : ℚ_[p][X]), P.natDegree ≤ d → d < p → univarAlpha P ≤ C₀ := by
  obtain ⟨C₀, _, hbd⟩ := univarOscIntFull_bound_min_one d
  refine ⟨max 1 C₀, zero_lt_one.trans_le (le_max_left _ _), fun p _ _ _ P hdeg hdp ↦ ?_⟩
  have hne : {r : ℝ | ∃ w b : ℚ_[p], w ∈ padicIntSet p ∧ w ≠ 0 ∧
      r = max 1 (univarJInf (w • P)) * ‖univarOscIntFull (w • (P - C b * X))‖}.Nonempty :=
    ⟨_, 1, 0, by simp, one_ne_zero, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨w, b, _, _, rfl⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · have hJ0 : univarJInf (w • P) = 0 := by
      refine le_antisymm ?_ (univarJInf_nonneg _)
      refine (univarJInf_le (z := 0) (by simp)).trans ?_
      rw [univarJ_le_iff le_rfl]
      intro k hk
      have hdeg0 : (w • P).natDegree = 0 :=
        Nat.le_zero.mp ((natDegree_smul_le w P).trans hdeg)
      have := (Finset.mem_Icc.mp hk).1
      have := (Finset.mem_Icc.mp hk).2
      omega
    rw [hJ0, max_eq_left zero_le_one, one_mul]
    exact (norm_univarOscIntFull_le_one _).trans (le_max_left _ _)
  · let Q : ℚ_[p][X] := w • (P - C b * X)
    have hQ_deg : Q.natDegree ≤ d := by
      refine (natDegree_smul_le w _).trans ((natDegree_sub_le P (C b * X)).trans ?_)
      have hlin : (C b * X).natDegree ≤ 1 :=
        (natDegree_mul_le (p := C b) (q := X)).trans (by simp)
      exact max_le hdeg (hlin.trans hd1)
    have hJQ : univarJInf Q = univarJInf (w • P) := by
      dsimp [Q]
      rw [smul_sub, show w • (C b * X) = C (w * b) * X by
        rw [smul_eq_C_mul, ← mul_assoc, ← C_mul], univarJInf_sub_linear]
    have hMw_pos : 0 < max 1 (univarJInf (w • P)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hI := hbd p Q hQ_deg hdp
    rw [hJQ] at hI
    calc max 1 (univarJInf (w • P)) * ‖univarOscIntFull Q‖
        ≤ max 1 (univarJInf (w • P)) * (C₀ * (max 1 (univarJInf (w • P)))⁻¹) :=
          mul_le_mul_of_nonneg_left hI hMw_pos.le
      _ = C₀ := by field_simp [hMw_pos.ne']
      _ ≤ max 1 C₀ := le_max_right _ _

/-- Section 6 (`main.tex` L686–690): nonarchimedean version of eq. (13) producing
nonzero `w ∈ ℤ_p \ {0}` and `b ∈ ℚ_p`. -/
theorem exists_padic_lower_bound [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (P : ℚ_[p][X]) :
    (∃ w ∈ padicIntSet p, ∃ b : ℚ_[p], w ≠ 0 ∧
      (1 / 4 : ℝ) * (p : ℝ)⁻¹ * (max 1 (univarJInf (w • P)))⁻¹ <
        ‖univarOscIntFull (w • (P - C b * X))‖) ∧
    ((∃ k : ℤ, univarJInf P = (p : ℝ) ^ k) →
      ∃ w ∈ padicIntSet p, ∃ b : ℚ_[p], w ≠ 0 ∧
        (1 / 4 : ℝ) * (max 1 (univarJInf (w • P)))⁻¹ <
          ‖univarOscIntFull (w • (P - C b * X))‖) := by
  obtain ⟨z₀, hz₀, hJ⟩ := exists_mem_padicIntSet_univarJ_eq_univarJInf P
  let b : ℚ_[p] := P.derivative.eval z₀
  have hb : ‖b - P.derivative.eval z₀‖ ≤ 1 := by
    dsimp [b]; rw [sub_self, norm_zero]; exact zero_le_one
  obtain ⟨h1, h2⟩ := exists_witness_of_approx_deriv hz₀ hJ hb
  exact ⟨let ⟨w, hw, hw0, hlt⟩ := h1; ⟨w, hw, b, hw0, hlt⟩,
    fun hk ↦ let ⟨w, hw, hw0, hlt⟩ := h2 hk; ⟨w, hw, b, hw0, hlt⟩⟩

end SectionSix

section ExpSumMain

/-- Theorem 1.1 (eq. (1) of `arXiv:2012.08211v1`):
for every `d : ℕ` there is `C_d > 0` such that `‖S_m(f)‖ ≤ C_d * (max 1 J_{p^{-m} f})⁻¹` for all
primes `p > d`, `m : ℕ`, and `f : ℤ[X]` with `f.natDegree ≤ d`. -/
theorem completeExpSum_bound (d : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (f : ℤ[X]),
      f.natDegree ≤ d → d < p →
        ‖completeExpSum p m f‖ ≤
          C₀ * (max 1 (univarJInf (((p : ℚ_[p]) ^ (-(m : ℤ))) •
            f.map (Int.castRingHom ℚ_[p]))))⁻¹ := by
  obtain ⟨C₀, hC_pos, hbd⟩ := univarOscIntFull_bound_min_one d
  refine ⟨C₀, hC_pos, fun p _ m f hdeg hdp ↦ ?_⟩
  let _ : MeasurableSpace ℚ_[p] := borel ℚ_[p]
  have _ : BorelSpace ℚ_[p] := ⟨rfl⟩
  rw [completeExpSum_eq_univarOscIntFull]
  refine hbd p _ ?_ hdp
  exact (natDegree_smul_le _ _).trans (natDegree_map_le.trans hdeg)

/-- Theorem 1.1 (repaired eq. (2), `main.tex` L97–103 &
L692–697): for every `d ≥ 1` there is `C_d > 0` such that for all `p > d`, `m : ℕ`, and `f : ℤ[X]`
with `f.natDegree ≤ d`, there exist integers `a c : ℤ` (`a ≠ 0`) with
`(1 / 4) * p⁻¹ * (max 1 J_{a p^{-m} f})⁻¹ < ‖S_m(a f_c)‖ ≤ C_d * (max 1 J_{a p^{-m} f})⁻¹`,
improving to `(1 / 4) * (max 1 J_{a p^{-m} f})⁻¹ ≤ ‖S_m(a f_c)‖` when `J_{p^{-m} f} = p^k`
for some `k : ℤ`. -/
theorem completeExpSum_lower_bound (d : ℕ) (hd : 1 ≤ d) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (f : ℤ[X]),
      f.natDegree ≤ d → d < p →
        (∃ a c : ℤ, a ≠ 0 ∧
          let Pa : ℚ_[p][X] := ((p : ℚ_[p]) ^ (-(m : ℤ))) • (a • f).map (Int.castRingHom ℚ_[p])
          (1 / 4 : ℝ) * (p : ℝ)⁻¹ * (max 1 (univarJInf Pa))⁻¹ <
              ‖completeExpSum p m (a • (f - C c * X))‖ ∧
            ‖completeExpSum p m (a • (f - C c * X))‖ ≤ C₀ * (max 1 (univarJInf Pa))⁻¹) ∧
        ((∃ k : ℤ, univarJInf (((p : ℚ_[p]) ^ (-(m : ℤ))) • f.map (Int.castRingHom ℚ_[p])) =
            (p : ℝ) ^ k) →
          ∃ a c : ℤ, a ≠ 0 ∧
            let Pa : ℚ_[p][X] := ((p : ℚ_[p]) ^ (-(m : ℤ))) • (a • f).map (Int.castRingHom ℚ_[p])
            (1 / 4 : ℝ) * (max 1 (univarJInf Pa))⁻¹ ≤
                ‖completeExpSum p m (a • (f - C c * X))‖ ∧
              ‖completeExpSum p m (a • (f - C c * X))‖ ≤ C₀ * (max 1 (univarJInf Pa))⁻¹) := by
  obtain ⟨C₀, hC_pos, hbd⟩ := completeExpSum_bound d
  refine ⟨C₀, hC_pos, fun p _ m f hdeg hdp ↦ ?_⟩
  let _ : MeasurableSpace ℚ_[p] := borel ℚ_[p]
  have _ : BorelSpace ℚ_[p] := ⟨rfl⟩
  let P : ℚ_[p][X] := ((p : ℚ_[p]) ^ (-(m : ℤ))) • f.map (Int.castRingHom ℚ_[p])
  obtain ⟨z₀, hz₀, hJ⟩ := exists_mem_padicIntSet_univarJ_eq_univarJInf P
  have hfz0_le : ‖(f.derivative.map (Int.castRingHom ℚ_[p])).eval z₀‖ ≤ 1 :=
    norm_map_intPoly_eval_le_one f.derivative hz₀
  let fzZ : ℤ_[p] := Padic.lift ((f.derivative.map (Int.castRingHom ℚ_[p])).eval z₀) hfz0_le
  let c : ℤ := (fzZ.appr m : ℤ)
  let b : ℚ_[p] := (p : ℚ_[p]) ^ (-(m : ℤ)) * (c : ℚ_[p])
  have hb : ‖b - P.derivative.eval z₀‖ ≤ 1 := by
    have hPderiv : P.derivative.eval z₀ =
        (p : ℚ_[p]) ^ (-(m : ℤ)) * (f.derivative.map (Int.castRingHom ℚ_[p])).eval z₀ := by
      simp [P, derivative_map]
    rw [hPderiv, show b - (p : ℚ_[p]) ^ (-(m : ℤ)) *
        (f.derivative.map (Int.castRingHom ℚ_[p])).eval z₀ =
      (p : ℚ_[p]) ^ (-(m : ℤ)) *
        ((c : ℚ_[p]) - (f.derivative.map (Int.castRingHom ℚ_[p])).eval z₀) by dsimp [b]; ring,
      norm_mul, norm_zpow, Padic.norm_p, inv_zpow, zpow_neg, inv_inv]
    have hdiff : ‖(c : ℚ_[p]) - (f.derivative.map (Int.castRingHom ℚ_[p])).eval z₀‖ ≤
        (p : ℝ) ^ (-(m : ℤ)) := by
      have happr := PadicInt.norm_sub_appr_le fzZ m
      rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_lift, PadicInt.coe_natCast,
        norm_sub_rev] at happr
      simpa [c, Int.cast_natCast] using happr
    exact (mul_le_mul_of_nonneg_left hdiff (zpow_pos (p_pos (p := p)) _).le).trans_eq
      (by rw [← zpow_add₀ (p_pos (p := p)).ne', add_neg_cancel, zpow_zero])
  have hlift : ∀ w : ℚ_[p], w ∈ padicIntSet p → w ≠ 0 →
      ∃ a : ℤ, a ≠ 0 ∧
        univarJInf (((p : ℚ_[p]) ^ (-(m : ℤ))) • (a • f).map (Int.castRingHom ℚ_[p])) =
          univarJInf (w • P) ∧
        completeExpSum p m (a • (f - C c * X)) = univarOscIntFull (w • (P - C b * X)) := by
    intro w hw hw0
    have hw_le1 : ‖w‖ ≤ 1 := mem_padicIntSet_iff.mp hw
    have hval_nn : 0 ≤ w.valuation := by
      rw [Padic.norm_eq_zpow_neg_valuation hw0, ← zpow_zero (p : ℝ)] at hw_le1
      have := (zpow_le_zpow_iff_right₀ (one_lt_p (p := p))).mp hw_le1; omega
    let v : ℕ := w.valuation.toNat
    have hw_norm : ‖w‖ = (p : ℝ) ^ (-(v : ℤ)) := by
      rw [Padic.norm_eq_zpow_neg_valuation hw0]; congr 1; dsimp [v]; omega
    let N : ℕ := max m (v + 1)
    let wZ : ℤ_[p] := Padic.lift w hw_le1
    let a : ℤ := (wZ.appr N : ℤ)
    have haw_diff : ‖(a : ℚ_[p]) - w‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
      have happr := PadicInt.norm_sub_appr_le wZ N
      rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_lift, PadicInt.coe_natCast,
        norm_sub_rev] at happr
      simpa [a, Int.cast_natCast] using happr
    have ha_norm : ‖(a : ℚ_[p])‖ = ‖w‖ := by
      have hlt : ‖(a : ℚ_[p]) - w‖ < ‖w‖ :=
        haw_diff.trans_lt
          (hw_norm.symm ▸ zpow_lt_zpow_right₀ (one_lt_p (p := p)) (by dsimp [N]; omega))
      rw [show (a : ℚ_[p]) = w + ((a : ℚ_[p]) - w) by ring,
        Padic.add_eq_max_of_ne hlt.ne', max_eq_left hlt.le]
    have ha_ne0 : a ≠ 0 := by
      intro h0
      have hwn0 : ‖w‖ = 0 := by rw [← ha_norm, h0, Int.cast_zero, norm_zero]
      exact hw0 (norm_eq_zero.mp hwn0)
    have hPa_eq : ((p : ℚ_[p]) ^ (-(m : ℤ))) • (a • f).map (Int.castRingHom ℚ_[p]) =
        (a : ℚ_[p]) • P := by
      dsimp [P]
      rw [zsmul_eq_mul, Polynomial.map_mul, Polynomial.map_intCast, ← C_eq_intCast,
        ← smul_eq_C_mul, smul_comm]
    have hPfc_eq : ((p : ℚ_[p]) ^ (-(m : ℤ))) •
        (a • (f - C c * X)).map (Int.castRingHom ℚ_[p]) =
        (a : ℚ_[p]) • (P - C b * X) := by
      dsimp [P, b]
      rw [zsmul_eq_mul, Polynomial.map_mul, Polynomial.map_intCast, ← C_eq_intCast,
        ← smul_eq_C_mul, smul_comm, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X, eq_intCast, smul_sub,
        show ((p : ℚ_[p]) ^ (-(m : ℤ))) • (C (c : ℚ_[p]) * X) =
          C ((p : ℚ_[p]) ^ (-(m : ℤ)) * (c : ℚ_[p])) * X by
            rw [smul_eq_C_mul, ← mul_assoc, ← C_mul]]
    refine ⟨a, ha_ne0, hPa_eq ▸ univarJInf_smul_eq_of_norm_eq ha_norm P, ?_⟩
    rw [completeExpSum_eq_univarOscIntFull, hPfc_eq, univarOscIntFull_def, univarOscIntFull_def]
    refine setIntegral_congr_fun measurableSet_padicIntSet fun z hz ↦ ?_
    refine padicAddChar_eq_of_norm_sub_le_one ?_
    have hsub_eval : ((a : ℚ_[p]) • (P - C b * X)).eval z - (w • (P - C b * X)).eval z =
        ((a : ℚ_[p]) - w) * (p : ℚ_[p]) ^ (-(m : ℤ)) *
          ((f - C c * X).map (Int.castRingHom ℚ_[p])).eval z := by
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
      simp only [eval_smul, eval_sub, eval_mul, eval_C, eval_X, smul_eq_mul, eq_intCast, P, b]
      ring
    rw [hsub_eval, norm_mul, norm_mul, norm_zpow, Padic.norm_p, inv_zpow, zpow_neg, inv_inv]
    have h1 : ‖(a : ℚ_[p]) - w‖ ≤ (p : ℝ) ^ (-(m : ℤ)) :=
      haw_diff.trans (zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by dsimp [N]; omega))
    have h2 : ‖((f - C c * X).map (Int.castRingHom ℚ_[p])).eval z‖ ≤ 1 :=
      norm_map_intPoly_eval_le_one (f - C c * X) hz
    have h12 : ‖(a : ℚ_[p]) - w‖ * (p : ℝ) ^ (m : ℤ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1 (zpow_pos (p_pos (p := p)) _).le).trans_eq
        (by rw [← zpow_add₀ (p_pos (p := p)).ne', neg_add_cancel, zpow_zero])
    exact (mul_le_mul h12 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hupper : ∀ a : ℤ,
      ‖completeExpSum p m (a • (f - C c * X))‖ ≤
        C₀ * (max 1 (univarJInf (((p : ℚ_[p]) ^ (-(m : ℤ))) •
          (a • f).map (Int.castRingHom ℚ_[p]))))⁻¹ := fun a ↦ by
    have hdeg_afc : (a • (f - C c * X)).natDegree ≤ d := by
      refine (natDegree_smul_le a _).trans ((natDegree_sub_le f (C c * X)).trans ?_)
      exact max_le hdeg (((natDegree_mul_le (p := C c) (q := X)).trans (by simp)).trans hd)
    have hJeq : univarJInf (((p : ℚ_[p]) ^ (-(m : ℤ))) •
          (a • (f - C c * X)).map (Int.castRingHom ℚ_[p])) =
        univarJInf (((p : ℚ_[p]) ^ (-(m : ℤ))) • (a • f).map (Int.castRingHom ℚ_[p])) := by
      have hpoly : ((p : ℚ_[p]) ^ (-(m : ℤ))) •
            (a • (f - C c * X)).map (Int.castRingHom ℚ_[p]) =
          ((p : ℚ_[p]) ^ (-(m : ℤ))) • (a • f).map (Int.castRingHom ℚ_[p]) -
            C ((p : ℚ_[p]) ^ (-(m : ℤ)) * (a : ℚ_[p]) * (c : ℚ_[p])) * X := by
        rw [zsmul_eq_mul, zsmul_eq_mul, Polynomial.map_mul, Polynomial.map_mul,
          Polynomial.map_intCast, ← C_eq_intCast, Polynomial.map_sub, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_X, eq_intCast, smul_eq_C_mul, smul_eq_C_mul]
        simp only [C_mul]
        ring
      rw [hpoly, univarJInf_sub_linear]
    have h := hbd p m (a • (f - C c * X)) hdeg_afc hdp
    rwa [hJeq] at h
  obtain ⟨hw1, hw2⟩ := exists_witness_of_approx_deriv hz₀ hJ hb
  refine ⟨?_, fun hk ↦ ?_⟩
  · obtain ⟨w, hw, hw0, hlt⟩ := hw1
    obtain ⟨a, ha0, hJeq, hSeq⟩ := hlift w hw hw0
    exact ⟨a, c, ha0, by rwa [hJeq, hSeq], hupper a⟩
  · obtain ⟨w, hw, hw0, hlt⟩ := hw2 hk
    obtain ⟨a, ha0, hJeq, hSeq⟩ := hlift w hw hw0
    exact ⟨a, c, ha0, (by rwa [hJeq, hSeq] : _ < _).le, hupper a⟩

end ExpSumMain

end Papers.arxiv_2012_08211

end
