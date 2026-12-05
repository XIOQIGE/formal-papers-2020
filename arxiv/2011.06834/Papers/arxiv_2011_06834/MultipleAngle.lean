module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Miyakawa, Shingo Takeuchi,
   "Applications of a duality between generalized trigonometric and hyperbolic functions",
   arXiv:2011.06834 (arXiv:2011.06834v1), https://arxiv.org/abs/2011.06834v1, DOI:
   https://doi.org/10.1016/j.jmaa.2021.125241. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GeneralizedTrig.MultipleAngle
public import Papers.arxiv_2011_06834.Duality

/-!
# Multiple-Angle Formulas via Trigonometric–Hyperbolic Duality

Formalization of Sections 1 and 2B of Hiroki Miyakawa and Shingo Takeuchi,
*"Applications of a duality between generalized trigonometric and hyperbolic functions"*,
`arXiv:2011.06834` (`arXiv:2011.06834v1`), *J. Math. Anal. Appl.* (2021), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `thm_maf1`, `sinhPQ_two_mul_div_add_two_rpow_mul`, `remark_maf1_two`: first multiple-angle
  theorem and its `q = 2` circular/tangent specialization.
* `eq_pe`, `period_half_eq_of_two_lt`, `period_half_eq`, `thm_maf2`,
  `sinPQ_two_mul_div_add_two_rpow_mul`, `cosPQ_two_mul_div_add_two_rpow_mul`, `remark_maf2_two`:
  pre-hyperbolic integral identity, half-period relations, second multiple-angle theorem, and its
  `q = 2` hyperbolic specialization.
* `dualParam_conjExponent_two`, `dualParam_two_mul_div_add_two_two`,
  `dualParam_two_mul_div_add_two`, `two_rpow_mul_lt_piPQ_div_two_iff`,
  `table3_dualParam_conversions`, `table3_function_conversions`: Table 3 duality parameter and
  function conversion identities.

## Source correspondence

* `main.tex` (`arXiv:2011.06834v1`): ,
  , , , ,
  , ,  (lines 280–399, 463–520).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_06834

open GeneralizedTrig Real Filter Set
open scoped Topology

/-! ### Duality parameter and domain helpers -/

/-- Duality parameter evaluation `dualParam (conjExponent q) 2 = 2 * q / (q + 2)` for `q ≠ 1`. -/
theorem dualParam_conjExponent_two {q : ℝ} (hq : q ≠ 1) :
    dualParam (conjExponent q) 2 = 2 * q / (q + 2) := by
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  have hden : q / (q - 1) * 2 + q / (q - 1) - 2 = (q + 2) / (q - 1) := by field_simp [hq1]; ring
  rw [dualParam_def, conjExponent, hden, div_mul_eq_mul_div,
    div_div_div_cancel_right₀ hq1, mul_comm q 2]

/-- Duality parameter evaluation `dualParam (2 * q / (q + 2)) 2 = conjExponent q` for `1 < q`. -/
theorem dualParam_two_mul_div_add_two_two {q : ℝ} (hq : 1 < q) :
    dualParam (2 * q / (q + 2)) 2 = conjExponent q := by
  have hq' := (Real.HolderConjugate.conjExponent hq).symm.lt
  rw [← dualParam_conjExponent_two hq.ne']
  exact dualParam_dualParam zero_lt_two (by linarith)

/-- Duality parameter evaluation `dualParam (2 * q / (q + 2)) q = 2` for `0 < q`. -/
theorem dualParam_two_mul_div_add_two {q : ℝ} (hq : 0 < q) :
    dualParam (2 * q / (q + 2)) q = 2 := by
  rw [← dualParam_two q]
  exact dualParam_dualParam hq ((div_lt_iff₀ (by linarith)).mpr (by linarith))

/-- Rescaled half-period comparison `(2 ^ (2 / q) * x : EReal) < piPQ (2 * q / (q + 2)) q / 2 ↔
(x : EReal) < piPQ (q / 2) q / 2` for `1 < q`. -/
theorem two_rpow_mul_lt_piPQ_div_two_iff {q x : ℝ} (hq : 1 < q) :
    (((2 : ℝ) ^ (2 / q) * x : ℝ) : EReal) < piPQ (2 * q / (q + 2)) q / 2 ↔
      (x : EReal) < piPQ (q / 2) q / 2 := by
  have hq2 : 0 < q + 2 := by linarith
  by_cases hle : q ≤ 2
  · rw [piPQ_div_two_of_le_one q ((div_le_one hq2).mpr (by linarith)),
      piPQ_div_two_of_le_one q (by linarith)]; simp only [EReal.coe_lt_top]
  · have hlt : 2 < q := lt_of_not_ge hle
    rw [piPQ_div_two_of_one_lt q ((one_lt_div hq2).mpr (by linarith)),
      piPQ_div_two_of_one_lt q (by linarith), EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff,
      piPQFinite_half_eq_of_two_lt hlt, div_right_comm]
    exact (lt_div_iff₀' (rpow_pos_of_pos two_pos _)).symm

private lemma conjExponent_two_eq : conjExponent 2 = 2 := by norm_num [conjExponent]

private lemma div_add_one_lt_conjExponent {q : ℝ} (hq : 1 < q) : q / (q + 1) < conjExponent q :=
  (div_lt_one (by linarith)).mpr (by linarith) |>.trans
    (Real.HolderConjugate.conjExponent hq).symm.lt

private lemma div_add_one_lt_two_mul_div_add_two {q : ℝ} (hq : 1 < q) :
    q / (q + 1) < 2 * q / (q + 2) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma two_rpow_mul_rpow {q : ℝ} (hq : q ≠ 0) : ((2 : ℝ) ^ (2 / q)) ^ q = 4 := by
  rw [← rpow_mul zero_le_two, div_mul_cancel₀ _ hq, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]

private lemma four_rpow_one_div (q : ℝ) : (4 : ℝ) ^ (1 / q) = (2 : ℝ) ^ (2 / q) := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← rpow_mul zero_le_two]; congr 1; ring

private lemma sinhPQ_half_rpow_lt_one {q x : ℝ} (hq : 1 < q) (hx0 : 0 ≤ x)
    (hx : x < piPQFinite (conjExponent q) q / 4) : sinhPQ (q / 2) q x ^ q < 1 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqs := (Real.HolderConjugate.conjExponent hq).symm.lt
  have hps := div_add_one_lt_conjExponent hq
  have hph : q / (q + 1) < q / 2 :=
    (dualParam_gt_div_add_one_iff hq0).mp (by rw [dualParam_half]; exact hps)
  have hx_s : (x : EReal) < piPQ (conjExponent q) q / 2 := by
    have := piPQFinite_pos hqs hq0; exact coe_lt_piPQ_div_two_iff.mpr fun _ ↦ by linarith
  have hhts := lem_sinhtosin hq hph hx0 (by rwa [dualParam_half])
  rw [dualParam_half] at hhts
  have hc := cosPQ_pos_of_abs_lt (zero_lt_one.trans hqs) hq0 (by rwa [abs_of_nonneg hx0])
  have hs0 := (sinPQ_mem_Ico_of_mem_halfPeriod (zero_lt_one.trans hqs) hq0 hx0 hx_s).1
  have hlt := sinPQ_conjExponent_rpow_lt_half hq hx0 hx
  rw [hhts.1, div_rpow hs0 (rpow_nonneg hc.le _), ← rpow_mul hc.le,
    div_mul_cancel₀ _ hq0.ne', div_lt_one (rpow_pos_of_pos hc _)]
  linarith [hlt.1, hlt.2]

private lemma maf_duality_algebra {q a b s c : ℝ} (hq : 1 < q) (hs0 : 0 ≤ s) (hc0 : 0 < c)
    (ha : a = s / c ^ (q / 2 / q)) (hb : b = 1 / c ^ (q / 2 / conjExponent q)) :
    a * b ^ (conjExponent q - 1) = s / c ∧
      b ^ conjExponent q = 1 / c ^ (q / 2) ∧ a ^ q = s ^ q / c ^ (q / 2) := by
  have hq' := Real.HolderConjugate.conjExponent hq
  have hq0 : 0 < q := zero_lt_one.trans hq; have hqs : 0 < conjExponent q := hq'.symm.pos
  have hexp : (q / 2 / conjExponent q) * (conjExponent q - 1) = 1 / 2 := by
    calc _ = (q / 2) * (1 - (conjExponent q)⁻¹) := by field_simp [hqs.ne']
      _ = (q / 2) * q⁻¹ := by rw [hq'.symm.one_sub_inv]
      _ = 1 / 2 := by field_simp [hq0.ne']
  have hb1 : b ^ (conjExponent q - 1) = 1 / c ^ (1 / 2 : ℝ) := by
    rw [hb, one_div, inv_rpow (rpow_nonneg hc0.le _), ← rpow_mul hc0.le, hexp, ← one_div]
  have hcmul : c ^ (q / 2 / q) * c ^ (1 / 2 : ℝ) = c := by
    rw [← rpow_add hc0, show q / 2 / q + 1 / 2 = 1 by field_simp [hq0.ne']; ring, rpow_one]
  refine ⟨by rw [ha, hb1, div_mul_div_comm, mul_one, hcmul], ?_, ?_⟩
  · rw [hb, one_div, inv_rpow (rpow_nonneg hc0.le _), ← rpow_mul hc0.le,
      show (q / 2 / conjExponent q) * conjExponent q = q / 2 by field_simp [hqs.ne'], one_div]
  · rw [ha, div_rpow hs0 (rpow_nonneg hc0.le _), ← rpow_mul hc0.le,
      show (q / 2 / q) * q = q / 2 by field_simp [hq0.ne']]

private lemma cos_from_pyth_rpow {q y z : ℝ} (hq0 : 0 < q) (hy : 0 < y) (hz : 0 < z)
    (heq : y ^ (2 * q / (q + 2)) = z ^ (2 : ℝ)) : y = z ^ (2 / q + 1) := by
  have hp0 : 0 < 2 * q / (q + 2) := by positivity
  have hpow := congrArg (· ^ (1 / (2 * q / (q + 2)))) heq
  rw [← rpow_mul hy.le, mul_one_div_cancel hp0.ne', rpow_one, ← rpow_mul hz.le] at hpow
  rwa [show 2 * (1 / (2 * q / (q + 2))) = 2 / q + 1 by
    field_simp [hq0.ne', (by linarith : q + 2 ≠ 0)]; ring] at hpow

/-! ### First multiple-angle theorem and `q = 2` remark -/

/-- First multiple-angle theorem, deducing the hyperbolic pair from Takeuchi's trigonometric pair
via trigonometric–hyperbolic duality. -/
theorem thm_maf1 {q x : ℝ} (hq : 1 < q)
    (hx : x ∈ Ico 0 (piPQFinite (conjExponent q) q / 4)) :
    piPQFinite 2 q / (2 : ℝ) ^ (2 / q + 1) = piPQFinite (conjExponent q) q / 4 ∧
      sinPQ 2 q ((2 : ℝ) ^ (2 / q) * x) =
        (2 : ℝ) ^ (2 / q) * sinPQ (conjExponent q) q x *
          cosPQ (conjExponent q) q x ^ (conjExponent q - 1) ∧
      cosPQ 2 q ((2 : ℝ) ^ (2 / q) * x) =
        cosPQ (conjExponent q) q x ^ conjExponent q - sinPQ (conjExponent q) q x ^ q ∧
      sinhPQ (2 * q / (q + 2)) q ((2 : ℝ) ^ (2 / q) * x) =
        (2 : ℝ) ^ (2 / q) * sinhPQ (q / 2) q x / (1 - sinhPQ (q / 2) q x ^ q) ^ (2 / q) ∧
      coshPQ (2 * q / (q + 2)) q ((2 : ℝ) ^ (2 / q) * x) =
        ((1 + sinhPQ (q / 2) q x ^ q) / (1 - sinhPQ (q / 2) q x ^ q)) ^ (2 / q + 1) := by
  have hq0 := zero_lt_one.trans hq; have hqs := (Real.HolderConjugate.conjExponent hq).symm.lt
  have hsin2 := sinPQ_two_rpow_mul hq hx; have hcos2 := cosPQ_two_rpow_mul hq hx
  have hps := div_add_one_lt_conjExponent hq; have hpm := div_add_one_lt_two_mul_div_add_two hq
  have hz := two_rpow_mul_mem_Ico hq hx
  have hzd : (((2 : ℝ) ^ (2 / q) * x : ℝ) : EReal) <
      piPQ (dualParam (2 * q / (q + 2)) q) q / 2 := by
    rw [dualParam_two_mul_div_add_two hq0]; exact coe_lt_piPQ_div_two_iff.mpr fun _ ↦ hz.2
  have hhts := lem_sinhtosin hq hpm hz.1 hzd; rw [dualParam_two_mul_div_add_two hq0] at hhts
  have hx_s : (x : EReal) < piPQ (conjExponent q) q / 2 := by
    have := piPQFinite_pos hqs hq0; exact coe_lt_piPQ_div_two_iff.mpr fun _ ↦ by linarith [hx.2]
  have hsth := lem_sintosinh hq hps hx.1 hx_s; rw [dualParam_conjExponent hq.ne'] at hsth
  have hph : q / (q + 1) < q / 2 :=
    (dualParam_gt_div_add_one_iff hq0).mp (by rw [dualParam_half]; exact hps)
  have hC := coshPQ_pos_of_abs_lt hq0 hph (by rwa [abs_of_nonneg hx.1, dualParam_half])
  have hS0 := sinhPQ_nonneg_of_mem_halfPeriod hq0 hph hx.1 (by rwa [dualParam_half])
  have h1S_sub : 0 < 1 - sinhPQ (q / 2) q x ^ q :=
    sub_pos.mpr (sinhPQ_half_rpow_lt_one hq hx.1 hx.2)
  have h1S_add : 0 < 1 + sinhPQ (q / 2) q x ^ q :=
    add_pos_of_pos_of_nonneg zero_lt_one (rpow_nonneg hS0 q)
  obtain ⟨hnum, hcs, hsq⟩ := maf_duality_algebra hq hS0 hC
    (by simpa [div_div] using hsth.1) hsth.2
  have hden : cosPQ 2 q ((2 : ℝ) ^ (2 / q) * x) ^ (2 / q) =
      (1 - sinhPQ (q / 2) q x ^ q) ^ (2 / q) / coshPQ (q / 2) q x := by
    rw [hcos2, hcs, hsq, ← sub_div, div_rpow h1S_sub.le (rpow_pos_of_pos hC _).le,
      ← rpow_mul hC.le, show (q / 2) * (2 / q) = 1 by field_simp [hq0.ne'], rpow_one]
  have hsinh_m : sinhPQ (2 * q / (q + 2)) q ((2 : ℝ) ^ (2 / q) * x) =
      (2 : ℝ) ^ (2 / q) * sinhPQ (q / 2) q x / (1 - sinhPQ (q / 2) q x ^ q) ^ (2 / q) := by
    rw [hhts.1, hsin2, mul_assoc, hnum, hden, mul_div_assoc', div_div_div_cancel_right₀ hC.ne']
  have hcosh_m : coshPQ (2 * q / (q + 2)) q ((2 : ℝ) ^ (2 / q) * x) =
      ((1 + sinhPQ (q / 2) q x ^ q) / (1 - sinhPQ (q / 2) q x ^ q)) ^ (2 / q + 1) := by
    have hpyth := eq_p_sub_q hq hpm hz.1 hzd
    have hcp := coshPQ_pos_of_abs_lt hq0 hpm (by rwa [abs_of_nonneg hz.1])
    have hsinh_q : sinhPQ (2 * q / (q + 2)) q ((2 : ℝ) ^ (2 / q) * x) ^ q =
        4 * sinhPQ (q / 2) q x ^ q / (1 - sinhPQ (q / 2) q x ^ q) ^ 2 := by
      rw [hsinh_m, div_rpow (mul_nonneg (rpow_nonneg zero_le_two _) hS0) (rpow_nonneg h1S_sub.le _),
        mul_rpow (rpow_nonneg zero_le_two _) hS0, two_rpow_mul_rpow hq0.ne',
        ← rpow_mul h1S_sub.le, show (2 / q) * q = 2 by field_simp [hq0.ne'], rpow_two]
    refine cos_from_pyth_rpow hq0 hcp (div_pos h1S_add h1S_sub) ?_
    have h1 : 1 + 4 * sinhPQ (q / 2) q x ^ q / (1 - sinhPQ (q / 2) q x ^ q) ^ 2 =
        ((1 + sinhPQ (q / 2) q x ^ q) / (1 - sinhPQ (q / 2) q x ^ q)) ^ 2 := by
      field_simp [h1S_sub.ne']; ring
    rw [rpow_two]; linarith
  exact ⟨piPQFinite_two_div_eq hq, hsin2, hcos2, hsinh_m, hcosh_m⟩

/-- Hyperbolic sine component of `thm_maf1`. -/
theorem sinhPQ_two_mul_div_add_two_rpow_mul {q x : ℝ} (hq : 1 < q)
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite (conjExponent q) q / 4)) :
    sinhPQ (2 * q / (q + 2)) q ((2 : ℝ) ^ (2 / q) * x) =
      (2 : ℝ) ^ (2 / q) * sinhPQ (q / 2) q x / (1 - sinhPQ (q / 2) q x ^ q) ^ (2 / q) :=
  (thm_maf1 hq hx).2.2.2.1

/-- Specialization of `thm_maf1` at `q = 2` to double-angle formulas of `sin`, `cos`, `tan`, and
`sec^2 = 1 / cos^2`. -/
theorem remark_maf1_two {x : ℝ} (hx : x ∈ Ico 0 (π / 4)) :
    sin (2 * x) = 2 * sin x * cos x ∧ cos (2 * x) = cos x ^ 2 - sin x ^ 2 ∧
      tan (2 * x) = 2 * tan x / (1 - tan x ^ 2) ∧
      1 / cos (2 * x) ^ 2 = ((1 + tan x ^ 2) / (1 - tan x ^ 2)) ^ 2 := by
  have hx' : x ∈ Ico 0 (piPQFinite (conjExponent 2) 2 / 4) := by
    rwa [conjExponent_two_eq, piPQFinite_two_two]
  obtain ⟨_, hsin, hcos, hsinh, hcosh⟩ := thm_maf1 one_lt_two hx'
  have hx_a : |x| < π / 2 := abs_lt.mpr ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩
  have h2x_a : |2 * x| < π / 2 :=
    abs_lt.mpr ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩
  have h1 : (2 : ℝ) / 2 = 1 := by norm_num
  have h2 : (2 : ℝ) * 2 / (2 + 2) = 1 := by norm_num
  have h3 : (2 : ℝ) - 1 = 1 := by norm_num
  have h4 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [conjExponent_two_eq, h1, rpow_one, sinPQ_two_two, sinPQ_two_two, cosPQ_two_two, h3,
    rpow_one] at hsin
  rw [conjExponent_two_eq, h1, rpow_one, cosPQ_two_two, cosPQ_two_two, sinPQ_two_two, rpow_two,
    rpow_two] at hcos
  rw [h2, h1, rpow_one, rpow_one, rpow_two, sinhPQ_one_two h2x_a, sinhPQ_one_two hx_a] at hsinh
  rw [h2, h1, rpow_one, h4, rpow_two, rpow_two, coshPQ_one_two h2x_a, sinhPQ_one_two hx_a] at hcosh
  exact ⟨hsin, hcos, hsinh, hcosh⟩

/-! ### Pre-hyperbolic integral identity, period relations, and second multiple-angle theorem -/

/-- Pre-hyperbolic integral identity relating `arsinhPQ (conjExponent q) q` and `arsinhPQ 2 q` for
`1 < q` and `0 ≤ y`. -/
theorem eq_pe {q y : ℝ} (hq : 1 < q) (hy : 0 ≤ y) :
    arsinhPQ (conjExponent q) q y =
      (2 : ℝ) ^ (-(2 / q)) * arsinhPQ 2 q (y * (4 * (1 + y ^ q)) ^ (1 / q)) := by
  have hq' := Real.HolderConjugate.conjExponent hq
  have hq0 : 0 < q := zero_lt_one.trans hq
  rcases eq_or_lt_of_le hy with rfl | hy0
  · simp
  let v : ℝ → ℝ := fun t ↦ t * (4 * (1 + t ^ q)) ^ (1 / q)
  have hv0 : v 0 = 0 := by simp [v]
  have hv_cont : ContinuousOn v (Icc 0 y) := by
    refine continuousOn_id.mul ?_
    refine (continuousOn_const.mul (continuousOn_const.add
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0.le))).rpow_const fun t ht ↦ ?_
    exact Or.inl (by
      dsimp only [Pi.mul_apply, Pi.add_apply, id_eq]
      exact (mul_pos (zero_lt_four : (0 : ℝ) < 4)
        (add_pos_of_pos_of_nonneg zero_lt_one (rpow_nonneg ht.1 q))).ne')
  have hv_diff : ∀ t ∈ Ioo 0 y,
      HasDerivAt (fun s ↦ (2 : ℝ) ^ (-(2 / q)) * arsinhPQ 2 q (v s) -
        arsinhPQ (conjExponent q) q s) 0 t := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 + t ^ q := by positivity
    have h4t : 0 < 4 * (1 + t ^ q) := by positivity
    have h1_2t : 0 < 1 + 2 * t ^ q := by positivity
    have hv_pos : 0 < v t := mul_pos ht0 (rpow_pos_of_pos h4t _)
    have hbase : HasDerivAt (fun s ↦ 4 * (1 + s ^ q)) (4 * (q * t ^ (q - 1))) t :=
      ((hasDerivAt_rpow_const (p := q) (Or.inl ht0.ne')).const_add 1).const_mul 4
    have hpow_d : HasDerivAt (fun s ↦ (4 * (1 + s ^ q)) ^ (1 / q))
        ((1 / q) * (4 * (1 + t ^ q)) ^ (1 / q - 1) * (4 * (q * t ^ (q - 1)))) t :=
      (hbase.rpow_const (Or.inl h4t.ne')).congr_deriv (by ring)
    have hv_d : HasDerivAt v
        ((2 : ℝ) ^ (2 / q) * (1 + t ^ q) ^ (-(1 / conjExponent q)) * (1 + 2 * t ^ q)) t := by
      refine ((hasDerivAt_id t).mul hpow_d).congr_deriv ?_
      have htq : t * t ^ (q - 1) = t ^ q := by
        conv_lhs => lhs; rw [← rpow_one t]
        rw [← rpow_add ht0, add_sub_cancel]
      have h4pow : (4 * (1 + t ^ q)) ^ (1 / q) =
          (4 * (1 + t ^ q)) ^ (1 / q - 1) * (4 * (1 + t ^ q)) := by
        rw [← rpow_add_one h4t.ne']; ring_nf
      have hsplit : 4 * (4 * (1 + t ^ q)) ^ (1 / q - 1) =
          (2 : ℝ) ^ (2 / q) * (1 + t ^ q) ^ (-(1 / conjExponent q)) := by
        rw [mul_rpow zero_le_four h1t.le]
        have h4_eq : (4 : ℝ) * (4 : ℝ) ^ (1 / q - 1) = (2 : ℝ) ^ (2 / q) := by
          conv_lhs => lhs; rw [← rpow_one (4 : ℝ)]
          rw [← rpow_add (by norm_num : (0 : ℝ) < 4), add_sub_cancel, four_rpow_one_div q]
        have hexp : 1 / q - 1 = -(1 / conjExponent q) := by
          have := hq'.one_div_add_one_div
          linarith [show (1 : ℝ) / 1 = 1 by norm_num]
        rw [← mul_assoc, h4_eq, hexp]
      calc 1 * (4 * (1 + t ^ q)) ^ (1 / q) +
            t * ((1 / q) * (4 * (1 + t ^ q)) ^ (1 / q - 1) * (4 * (q * t ^ (q - 1))))
        _ = (4 * (1 + t ^ q)) ^ (1 / q - 1) * (4 * (1 + t ^ q)) +
            ((1 / q) * q) * 4 * (4 * (1 + t ^ q)) ^ (1 / q - 1) * (t * t ^ (q - 1)) := by
          rw [h4pow]; ring
        _ = (4 * (4 * (1 + t ^ q)) ^ (1 / q - 1)) * (1 + 2 * t ^ q) := by
          rw [one_div_mul_cancel hq0.ne', htq]; ring
        _ = (2 : ℝ) ^ (2 / q) * (1 + t ^ q) ^ (-(1 / conjExponent q)) * (1 + 2 * t ^ q) := by
          rw [hsplit]
    have h1vq : 1 + |v t| ^ q = (1 + 2 * t ^ q) ^ (2 : ℝ) := by
      rw [abs_of_pos hv_pos]
      have hvq : v t ^ q = 4 * t ^ q * (1 + t ^ q) := by
        dsimp [v]
        rw [mul_rpow ht0.le (rpow_nonneg h4t.le _), ← rpow_mul h4t.le,
          one_div_mul_cancel hq0.ne', rpow_one]
        ring
      rw [hvq, rpow_two]; ring
    have harc2 := (hasDerivAt_arsinhPQ 2 hq0 (v t)).comp t hv_d
    have harc_star := hasDerivAt_arsinhPQ (conjExponent q) hq0 t
    rw [abs_of_pos ht0] at harc_star
    refine ((harc2.const_mul ((2 : ℝ) ^ (-(2 / q)))).sub harc_star).congr_deriv ?_
    have h2_cancel : (2 : ℝ) ^ (-(2 / q)) * (2 : ℝ) ^ (2 / q) = 1 := by
      rw [← rpow_add two_pos, neg_add_cancel, rpow_zero]
    rw [h1vq, ← rpow_mul h1_2t.le, show (2 : ℝ) * -(1 / 2) = -1 by norm_num, rpow_neg_one]
    calc (2 : ℝ) ^ (-(2 / q)) *
            ((1 + 2 * t ^ q)⁻¹ *
              ((2 : ℝ) ^ (2 / q) * (1 + t ^ q) ^ (-(1 / conjExponent q)) * (1 + 2 * t ^ q))) -
          (1 + t ^ q) ^ (-(1 / conjExponent q))
      _ = ((2 : ℝ) ^ (-(2 / q)) * (2 : ℝ) ^ (2 / q)) *
            ((1 + 2 * t ^ q)⁻¹ * (1 + 2 * t ^ q)) *
            (1 + t ^ q) ^ (-(1 / conjExponent q)) -
          (1 + t ^ q) ^ (-(1 / conjExponent q)) := by ring
      _ = 0 := by rw [h2_cancel, inv_mul_cancel₀ h1_2t.ne', one_mul, one_mul, sub_self]
  obtain ⟨_, _, hξ⟩ := exists_hasDerivAt_eq_slope
    (fun s ↦ (2 : ℝ) ^ (-(2 / q)) * arsinhPQ 2 q (v s) - arsinhPQ (conjExponent q) q s)
    (fun _ ↦ 0) hy0
    ((((continuous_arsinhPQ 2 hq0).comp_continuousOn hv_cont).const_mul _).sub
      (continuous_arsinhPQ (conjExponent q) hq0).continuousOn)
    hv_diff
  have h0 : (2 : ℝ) ^ (-(2 / q)) * arsinhPQ 2 q (v 0) - arsinhPQ (conjExponent q) q 0 = 0 := by
    simp [hv0]
  have hdiff0 : (2 : ℝ) ^ (-(2 / q)) * arsinhPQ 2 q (v y) - arsinhPQ (conjExponent q) q y = 0 := by
    linarith [(div_eq_zero_iff.mp hξ.symm).resolve_right (sub_ne_zero.mpr hy0.ne')]
  linarith

/-- Finite half-period relation for `2 < q` obtained by passing `y → ∞` in `eq_pe`. -/
theorem period_half_eq_of_two_lt {q : ℝ} (hq : 2 < q) :
    piPQFinite (q / 2) q / 2 = piPQFinite (2 * q / (q + 2)) q / (2 : ℝ) ^ (1 + 2 / q) := by
  have hq1 := one_lt_two.trans hq; have hq0 := zero_lt_one.trans hq1
  have hqs_lt : conjExponent q < q := by rw [conjExponent, div_lt_iff₀ (sub_pos.mpr hq1)]; nlinarith
  have h2_gt : q / (q + 1) < 2 := lt_trans ((div_lt_one (by linarith)).mpr (by linarith)) one_lt_two
  have hLHS : Tendsto (arsinhPQ (conjExponent q) q) atTop (𝓝 (piPQFinite (q / 2) q / 2)) := by
    have h := tendsto_arsinhPQ_atTop_of_lt hq0 (div_add_one_lt_conjExponent hq1) hqs_lt
    rwa [dualParam_conjExponent hq1.ne'] at h
  have harg : Tendsto (fun y : ℝ ↦ y * (4 * (1 + y ^ q)) ^ (1 / q)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with y hy
    exact le_mul_of_one_le_right hy
      (one_le_rpow (by linarith [rpow_nonneg hy q]) (one_div_pos.mpr hq0).le)
  have hRHS : Tendsto (fun y : ℝ ↦ (2 : ℝ) ^ (-(2 / q)) *
      arsinhPQ 2 q (y * (4 * (1 + y ^ q)) ^ (1 / q)))
      atTop (𝓝 ((2 : ℝ) ^ (-(2 / q)) * (piPQFinite (2 * q / (q + 2)) q / 2))) := by
    have h := (tendsto_arsinhPQ_atTop_of_lt hq0 h2_gt hq).comp harg
    rw [dualParam_two] at h; exact h.const_mul _
  have hLHS' := hLHS.congr' (by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with y hy; exact eq_pe hq1 hy)
  rw [tendsto_nhds_unique hLHS' hRHS, rpow_neg zero_le_two, inv_mul_eq_div, div_div,
    ← rpow_one_add' zero_le_two (by positivity)]

/-- Unified extended-real period relation for all `1 < q`. -/
theorem period_half_eq {q : ℝ} (hq : 1 < q) :
    piPQ (2 * q / (q + 2)) q / (((2 : ℝ) ^ (2 / q + 1) : ℝ) : EReal) = piPQ (q / 2) q / 2 :=
  piPQ_half_div_two_eq hq

/-- Second multiple-angle theorem, proving the hyperbolic pair from `eq_pe` and deducing the
trigonometric pair via duality. -/
theorem thm_maf2 {q x : ℝ} (hq : 1 < q) (hx0 : 0 ≤ x)
    (hx : (x : EReal) < piPQ (q / 2) q / 2) :
    (((2 : ℝ) ^ (2 / q) * x : ℝ) : EReal) < piPQ (2 * q / (q + 2)) q / 2 ∧
      sinhPQ 2 q ((2 : ℝ) ^ (2 / q) * x) =
        (2 : ℝ) ^ (2 / q) * sinhPQ (conjExponent q) q x *
          coshPQ (conjExponent q) q x ^ (conjExponent q - 1) ∧
      coshPQ 2 q ((2 : ℝ) ^ (2 / q) * x) =
        coshPQ (conjExponent q) q x ^ conjExponent q + sinhPQ (conjExponent q) q x ^ q ∧
      sinPQ (2 * q / (q + 2)) q ((2 : ℝ) ^ (2 / q) * x) =
        (2 : ℝ) ^ (2 / q) * sinPQ (q / 2) q x / (1 + sinPQ (q / 2) q x ^ q) ^ (2 / q) ∧
      cosPQ (2 * q / (q + 2)) q ((2 : ℝ) ^ (2 / q) * x) =
        ((1 - sinPQ (q / 2) q x ^ q) / (1 + sinPQ (q / 2) q x ^ q)) ^ (2 / q + 1) := by
  have hq' := Real.HolderConjugate.conjExponent hq; have hq0 := zero_lt_one.trans hq
  have hps := div_add_one_lt_conjExponent hq; have hpm := div_add_one_lt_two_mul_div_add_two hq
  have hph : q / (q + 1) < q / 2 :=
    (dualParam_gt_div_add_one_iff hq0).mp (by rw [dualParam_half]; exact hps)
  have h2_gt : q / (q + 1) < 2 := lt_trans ((div_lt_one (by linarith)).mpr (by linarith)) one_lt_two
  have hx_d : (x : EReal) < piPQ (dualParam (conjExponent q) q) q / 2 := by
    rwa [dualParam_conjExponent hq.ne']
  have hz0 : 0 ≤ (2 : ℝ) ^ (2 / q) * x := mul_nonneg (rpow_nonneg zero_le_two _) hx0
  have hzh := (two_rpow_mul_lt_piPQ_div_two_iff hq).mpr hx
  have hS0 := sinhPQ_nonneg_of_mem_halfPeriod hq0 hps hx0 hx_d
  have hC := coshPQ_pos_of_abs_lt hq0 hps (by rwa [abs_of_nonneg hx0])
  have hpyth_star := eq_p_sub_q hq hps hx0 hx_d
  have hsinh2 : sinhPQ 2 q ((2 : ℝ) ^ (2 / q) * x) =
      (2 : ℝ) ^ (2 / q) * sinhPQ (conjExponent q) q x *
        coshPQ (conjExponent q) q x ^ (conjExponent q - 1) := by
    have harc := eq_pe hq hS0
    rw [arsinhPQ_sinhPQ_of_abs_lt hq0 hps (by rwa [abs_of_nonneg hx0])] at harc
    have harc2 : arsinhPQ 2 q (sinhPQ (conjExponent q) q x *
        (4 * (1 + sinhPQ (conjExponent q) q x ^ q)) ^ (1 / q)) = (2 : ℝ) ^ (2 / q) * x := by
      have hmul := congrArg ((2 : ℝ) ^ (2 / q) * ·) harc
      rw [← mul_assoc, ← rpow_add two_pos, add_neg_cancel, rpow_zero, one_mul] at hmul
      exact hmul.symm
    have hs2 := congrArg (sinhPQ 2 q) harc2; rw [sinhPQ_arsinhPQ hq0 h2_gt] at hs2
    rw [← hs2, show 1 + sinhPQ (conjExponent q) q x ^ q = coshPQ (conjExponent q) q x ^
        conjExponent q by linarith, mul_rpow zero_le_four (rpow_nonneg hC.le _),
      four_rpow_one_div q, ← rpow_mul hC.le, ← mul_div_assoc, mul_one,
      hq'.symm.div_conj_eq_sub_one]; ring
  have hcosh2 : coshPQ 2 q ((2 : ℝ) ^ (2 / q) * x) =
      coshPQ (conjExponent q) q x ^ conjExponent q + sinhPQ (conjExponent q) q x ^ q := by
    have hz_dual : (((2 : ℝ) ^ (2 / q) * x : ℝ) : EReal) < piPQ (dualParam 2 q) q / 2 := by
      rwa [dualParam_two]
    have hcosh2_pos : 0 < coshPQ 2 q ((2 : ℝ) ^ (2 / q) * x) :=
      coshPQ_pos_of_abs_lt hq0 h2_gt (by rwa [abs_of_nonneg hz0])
    have hpyth2 := eq_p_sub_q hq h2_gt hz0 hz_dual
    have hsinhq : sinhPQ 2 q ((2 : ℝ) ^ (2 / q) * x) ^ q =
        4 * sinhPQ (conjExponent q) q x ^ q * coshPQ (conjExponent q) q x ^ conjExponent q := by
      rw [hsinh2, mul_rpow (mul_nonneg (rpow_nonneg zero_le_two _) hS0) (rpow_nonneg hC.le _),
        mul_rpow (rpow_nonneg zero_le_two _) hS0, two_rpow_mul_rpow hq0.ne',
        ← rpow_mul hC.le, hq'.symm.sub_one_mul_conj]
    have hsq : coshPQ 2 q ((2 : ℝ) ^ (2 / q) * x) ^ (2 : ℝ) =
        (coshPQ (conjExponent q) q x ^ conjExponent q + sinhPQ (conjExponent q) q x ^ q) ^
          (2 : ℝ) := by
      rw [rpow_two] at hpyth2
      calc coshPQ 2 q ((2 : ℝ) ^ (2 / q) * x) ^ (2 : ℝ)
          = coshPQ 2 q ((2 : ℝ) ^ (2 / q) * x) ^ 2 := rpow_two _
        _ = 1 + 4 * sinhPQ (conjExponent q) q x ^ q *
              coshPQ (conjExponent q) q x ^ conjExponent q := by linarith
        _ = (coshPQ (conjExponent q) q x ^ conjExponent q - sinhPQ (conjExponent q) q x ^ q) ^ 2 +
              4 * sinhPQ (conjExponent q) q x ^ q *
                coshPQ (conjExponent q) q x ^ conjExponent q := by
            rw [hpyth_star, one_pow]
        _ = (coshPQ (conjExponent q) q x ^ conjExponent q +
              sinhPQ (conjExponent q) q x ^ q) ^ 2 := by ring
        _ = (coshPQ (conjExponent q) q x ^ conjExponent q + sinhPQ (conjExponent q) q x ^ q) ^
              (2 : ℝ) := (rpow_two _).symm
    exact (rpow_left_inj hcosh2_pos.le
      (add_nonneg (rpow_nonneg hC.le _) (rpow_nonneg hS0 _)) two_ne_zero).mp hsq
  have hsth := lem_sintosinh hq hpm hz0 hzh; rw [dualParam_two_mul_div_add_two hq0] at hsth
  have hhts := lem_sinhtosin hq hps hx0 hx_d; rw [dualParam_conjExponent hq.ne'] at hhts
  have hc := cosPQ_pos_of_abs_lt (half_pos hq0) hq0 (by rwa [abs_of_nonneg hx0])
  have hs0 := (sinPQ_mem_Ico_of_mem_halfPeriod (half_pos hq0) hq0 hx0 hx).1
  obtain ⟨hnum, hcs, hsq⟩ := maf_duality_algebra hq hs0 hc (by simpa [div_div] using hhts.1) hhts.2
  have hce : cosPQ (q / 2) q x ^ (q / 2) = 1 - sinPQ (q / 2) q x ^ q := by
    linarith [eq_p_add_q hq hph hx0 hx]
  have h1s_sub : 0 < 1 - sinPQ (q / 2) q x ^ q := by rw [← hce]; exact rpow_pos_of_pos hc _
  have h1s_add : 0 < 1 + sinPQ (q / 2) q x ^ q :=
    add_pos_of_pos_of_nonneg zero_lt_one (rpow_nonneg hs0 q)
  have hden : coshPQ 2 q ((2 : ℝ) ^ (2 / q) * x) ^ (2 / q) =
      (1 + sinPQ (q / 2) q x ^ q) ^ (2 / q) / cosPQ (q / 2) q x := by
    rw [hcosh2, hcs, hsq, ← add_div, hce, div_rpow h1s_add.le h1s_sub.le, ← hce,
      ← rpow_mul hc.le, show (q / 2) * (2 / q) = 1 by field_simp [hq0.ne'], rpow_one]
  have hsin_m : sinPQ (2 * q / (q + 2)) q ((2 : ℝ) ^ (2 / q) * x) =
      (2 : ℝ) ^ (2 / q) * sinPQ (q / 2) q x / (1 + sinPQ (q / 2) q x ^ q) ^ (2 / q) := by
    rw [hsth.1, hsinh2, mul_assoc, hnum, hden, mul_div_assoc', div_div_div_cancel_right₀ hc.ne']
  have hcos_m : cosPQ (2 * q / (q + 2)) q ((2 : ℝ) ^ (2 / q) * x) =
      ((1 - sinPQ (q / 2) q x ^ q) / (1 + sinPQ (q / 2) q x ^ q)) ^ (2 / q + 1) := by
    have hpyth := eq_p_add_q hq hpm hz0 hzh
    have hcp := cosPQ_pos_of_abs_lt (by positivity : 0 < 2 * q / (q + 2)) hq0
      (by rwa [abs_of_nonneg hz0])
    have hsin_q : sinPQ (2 * q / (q + 2)) q ((2 : ℝ) ^ (2 / q) * x) ^ q =
        4 * sinPQ (q / 2) q x ^ q / (1 + sinPQ (q / 2) q x ^ q) ^ 2 := by
      rw [hsin_m, div_rpow (mul_nonneg (rpow_nonneg zero_le_two _) hs0) (rpow_nonneg h1s_add.le _),
        mul_rpow (rpow_nonneg zero_le_two _) hs0, two_rpow_mul_rpow hq0.ne',
        ← rpow_mul h1s_add.le, show (2 / q) * q = 2 by field_simp [hq0.ne'], rpow_two]
    refine cos_from_pyth_rpow hq0 hcp (div_pos h1s_sub h1s_add) ?_
    have h1 : 1 - 4 * sinPQ (q / 2) q x ^ q / (1 + sinPQ (q / 2) q x ^ q) ^ 2 =
        ((1 - sinPQ (q / 2) q x ^ q) / (1 + sinPQ (q / 2) q x ^ q)) ^ 2 := by
      field_simp [h1s_add.ne']; ring
    rw [rpow_two]; linarith
  exact ⟨hzh, hsinh2, hcosh2, hsin_m, hcos_m⟩

/-- Sine component of `thm_maf2`: `sinPQ (2 * q / (q + 2)) q (2 ^ (2 / q) * x)`. -/
theorem sinPQ_two_mul_div_add_two_rpow_mul {q x : ℝ} (hq : 1 < q) (hx0 : 0 ≤ x)
    (hx : (x : EReal) < piPQ (q / 2) q / 2) :
    sinPQ (2 * q / (q + 2)) q ((2 : ℝ) ^ (2 / q) * x) =
      (2 : ℝ) ^ (2 / q) * sinPQ (q / 2) q x / (1 + sinPQ (q / 2) q x ^ q) ^ (2 / q) :=
  (thm_maf2 hq hx0 hx).2.2.2.1

/-- Cosine component of `thm_maf2`: `cosPQ (2 * q / (q + 2)) q (2 ^ (2 / q) * x)`. -/
theorem cosPQ_two_mul_div_add_two_rpow_mul {q x : ℝ} (hq : 1 < q) (hx0 : 0 ≤ x)
    (hx : (x : EReal) < piPQ (q / 2) q / 2) :
    cosPQ (2 * q / (q + 2)) q ((2 : ℝ) ^ (2 / q) * x) =
      ((1 - sinPQ (q / 2) q x ^ q) / (1 + sinPQ (q / 2) q x ^ q)) ^ (2 / q + 1) :=
  (thm_maf2 hq hx0 hx).2.2.2.2

/-- Specialization of `thm_maf2` at `q = 2` to double-angle formulas of `sinh`, `cosh`, `tanh`,
and `sech^2 = 1 / cosh^2`. -/
theorem remark_maf2_two {x : ℝ} (hx : 0 ≤ x) :
    sinh (2 * x) = 2 * sinh x * cosh x ∧ cosh (2 * x) = cosh x ^ 2 + sinh x ^ 2 ∧
      tanh (2 * x) = 2 * tanh x / (1 + tanh x ^ 2) ∧
      1 / cosh (2 * x) ^ 2 = ((1 - tanh x ^ 2) / (1 + tanh x ^ 2)) ^ 2 := by
  have h1 : (2 : ℝ) / 2 = 1 := by norm_num
  have h2 : (2 : ℝ) * 2 / (2 + 2) = 1 := by norm_num
  have h3 : (2 : ℝ) - 1 = 1 := by norm_num
  have h4 : (1 : ℝ) + 1 = 2 := by norm_num
  have hx' : (x : EReal) < piPQ (2 / 2) 2 / 2 := by
    rw [h1, piPQ_div_two_of_le_one 2 le_rfl]; exact EReal.coe_lt_top x
  obtain ⟨_, hsinh, hcosh, hsin, hcos⟩ := thm_maf2 one_lt_two hx hx'
  rw [conjExponent_two_eq, h1, rpow_one, sinhPQ_two_two, sinhPQ_two_two, coshPQ_two_two, h3,
    rpow_one] at hsinh
  rw [conjExponent_two_eq, h1, rpow_one, coshPQ_two_two, coshPQ_two_two, sinhPQ_two_two, rpow_two,
    rpow_two] at hcosh
  rw [h2, h1, rpow_one, rpow_one, rpow_two, sinPQ_one_two, sinPQ_one_two] at hsin
  rw [h2, h1, rpow_one, h4, rpow_two, rpow_two, cosPQ_one_two, sinPQ_one_two] at hcos
  exact ⟨hsinh, hcosh, hsin, hcos⟩

/-! ### Table 3 (`GTFGHFdobleanglehyo`): duality parameter and function conversions -/

/-- Table 3: all six dual-parameter conversions under `dualParam` and admissibility bounds. -/
theorem table3_dualParam_conversions {q : ℝ} (hq : 1 < q) :
    (dualParam (conjExponent q) 2 = 2 * q / (q + 2) ∧
      dualParam (2 * q / (q + 2)) 2 = conjExponent q ∧
      2 / (2 + 1) < conjExponent q ∧ 2 / (2 + 1) < 2 * q / (q + 2)) ∧
    (dualParam 2 q = 2 * q / (q + 2) ∧ dualParam (2 * q / (q + 2)) q = 2 ∧
      q / (q + 1) < 2 ∧ q / (q + 1) < 2 * q / (q + 2)) ∧
    (dualParam (conjExponent q) q = q / 2 ∧ dualParam (q / 2) q = conjExponent q ∧
      q / (q + 1) < conjExponent q ∧ q / (q + 1) < q / 2) ∧
    (dualParam (q / 2) q = conjExponent q ∧ dualParam (conjExponent q) q = q / 2) ∧
    (dualParam (2 * q / (q + 2)) q = 2 ∧ dualParam 2 q = 2 * q / (q + 2)) ∧
    (dualParam (2 * q / (q + 2)) 2 = conjExponent q ∧
      dualParam (conjExponent q) 2 = 2 * q / (q + 2)) := by
  have h1 := dualParam_conjExponent_two hq.ne'; have h2 := dualParam_two_mul_div_add_two_two hq
  have h3 := dualParam_two q; have h4 := dualParam_two_mul_div_add_two (zero_lt_one.trans hq)
  have h5 := dualParam_conjExponent hq.ne'; have h6 := dualParam_half q
  have hc1 : (2 : ℝ) / (2 + 1) < conjExponent q :=
    lt_trans (by norm_num) (Real.HolderConjugate.conjExponent hq).symm.lt
  have hc2 : (2 : ℝ) / (2 + 1) < 2 * q / (q + 2) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hc3 : q / (q + 1) < 2 := lt_trans ((div_lt_one (by linarith)).mpr (by linarith)) one_lt_two
  have hc6 : q / (q + 1) < q / 2 :=
    (dualParam_gt_div_add_one_iff (zero_lt_one.trans hq)).mp
      (by rw [h6]; exact div_add_one_lt_conjExponent hq)
  exact ⟨⟨h1, h2, hc1, hc2⟩, ⟨h3, h4, hc3, div_add_one_lt_two_mul_div_add_two hq⟩,
    ⟨h5, h6, div_add_one_lt_conjExponent hq, hc6⟩, ⟨h6, h5⟩, ⟨h4, h3⟩, ⟨h2, h1⟩⟩

/-- Table 3: explicit function conversions via `lem_sintosinh` and `lem_sinhtosin`. -/
theorem table3_function_conversions {q x : ℝ} (hq : 1 < q) (hx0 : 0 ≤ x) :
    ((x : EReal) < piPQ (conjExponent q) 2 / 2 →
      sinPQ (conjExponent q) 2 x =
        sinhPQ (2 * q / (q + 2)) 2 x / coshPQ (2 * q / (q + 2)) 2 x ^ (q / (q + 2)) ∧
      cosPQ (conjExponent q) 2 x =
        1 / coshPQ (2 * q / (q + 2)) 2 x ^ (2 * (q - 1) / (q + 2))) ∧
    ((x : EReal) < piPQ 2 q / 2 →
      sinPQ 2 q x = sinhPQ (2 * q / (q + 2)) q x / coshPQ (2 * q / (q + 2)) q x ^ (2 / (q + 2)) ∧
      cosPQ 2 q x = 1 / coshPQ (2 * q / (q + 2)) q x ^ (q / (q + 2))) ∧
    ((x : EReal) < piPQ (conjExponent q) q / 2 →
      sinPQ (conjExponent q) q x = sinhPQ (q / 2) q x / coshPQ (q / 2) q x ^ (1 / 2 : ℝ) ∧
      cosPQ (conjExponent q) q x = 1 / coshPQ (q / 2) q x ^ ((q - 1) / 2)) ∧
    ((x : EReal) < piPQ (conjExponent q) q / 2 →
      sinhPQ (q / 2) q x = sinPQ (conjExponent q) q x / cosPQ (conjExponent q) q x ^ (1 / (q - 1)) ∧
      coshPQ (q / 2) q x = 1 / cosPQ (conjExponent q) q x ^ (2 / (q - 1))) ∧
    ((x : EReal) < piPQ 2 q / 2 →
      sinhPQ (2 * q / (q + 2)) q x = sinPQ 2 q x / cosPQ 2 q x ^ (2 / q) ∧
      coshPQ (2 * q / (q + 2)) q x = 1 / cosPQ 2 q x ^ ((q + 2) / q)) ∧
    ((x : EReal) < piPQ (conjExponent q) 2 / 2 →
      sinhPQ (2 * q / (q + 2)) 2 x =
        sinPQ (conjExponent q) 2 x / cosPQ (conjExponent q) 2 x ^ (q / (2 * (q - 1))) ∧
      coshPQ (2 * q / (q + 2)) 2 x =
        1 / cosPQ (conjExponent q) 2 x ^ ((q + 2) / (2 * (q - 1)))) := by
  have hq0 := zero_lt_one.trans hq
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'; have hq2 : q + 2 ≠ 0 := by linarith
  obtain ⟨⟨h1, h2, hc1, hc2⟩, ⟨h3, h4, hc3, hc4⟩, ⟨h5, h6, hc5, hc6⟩, _⟩ :=
    table3_dualParam_conversions hq
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have h := lem_sintosinh one_lt_two hc1 hx0 hx
    rwa [h1, show (2 * q / (q + 2)) / 2 = q / (q + 2) by ring,
      show (2 * q / (q + 2)) / conjExponent q = 2 * (q - 1) / (q + 2) by
        rw [conjExponent]; field_simp [hq1, hq2]] at h
  · have h := lem_sintosinh hq hc3 hx0 hx
    rwa [h3, show (2 * q / (q + 2)) / q = 2 / (q + 2) by field_simp [hq0.ne', hq2],
      show (2 * q / (q + 2)) / 2 = q / (q + 2) by ring] at h
  · have h := lem_sintosinh hq hc5 hx0 hx
    rwa [h5, show (q / 2) / q = 1 / 2 by field_simp [hq0.ne'],
      show (q / 2) / conjExponent q = (q - 1) / 2 by
        rw [conjExponent]; field_simp [hq0.ne', hq1]] at h
  · have h := lem_sinhtosin hq hc6 hx0 (by rwa [h6])
    rwa [h6,
      show conjExponent q / q = 1 / (q - 1) by rw [conjExponent]; field_simp [hq0.ne', hq1],
      show conjExponent q / (q / 2) = 2 / (q - 1) by
        rw [conjExponent]; field_simp [hq0.ne', hq1]] at h
  · have h := lem_sinhtosin hq hc4 hx0 (by rwa [h4])
    rwa [h4, show (2 : ℝ) / (2 * q / (q + 2)) = (q + 2) / q by field_simp [hq0.ne', hq2]] at h
  · have h := lem_sinhtosin one_lt_two hc2 hx0 (by rwa [h2])
    rwa [h2, show conjExponent q / 2 = q / (2 * (q - 1)) by rw [conjExponent]; field_simp [hq1],
      show conjExponent q / (2 * q / (q + 2)) = (q + 2) / (2 * (q - 1)) by
        rw [conjExponent]; field_simp [hq0.ne', hq1, hq2]] at h

end Papers.arxiv_2011_06834

end
