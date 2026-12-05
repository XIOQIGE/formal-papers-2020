module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu-Quang Nguyen, Ruey-Lin Sheu, Yong Xia,
   "Solving a new type of quadratic optimization problem having a joint numerical range
   constraint", arXiv:2012.10327, https://arxiv.org/abs/2012.10327. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10327.BisectionConvergence

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Segment

/-!
# Section 3.3 Ray Intersection Tests and Unconstrained `(QP1EQC)` Reduction

Section 3.3 of Huu-Quang Nguyen, Ruey-Lin Sheu, and Yong Xia, *Solving a new type of quadratic
optimization problem having a joint numerical range constraint* (`arXiv:2012.10327`), in Lean with
standard axioms:
- Ray intersection tests (`\eqref{Step2.5-i}`): `ray_segment_inter_empty_iff`,
  `checkZ_segment_inter_empty_iff`, `hatZ_segment_inter_empty_iff`.
- Theorem 4 (`\label{thm5n}`, unconstrained `(QP1EQC)` reduction):
  `theorem4_unconstrained_approx_solution`.

## Formalization Notes

- In Section 3.3 (`\eqref{Step2.5-i}`, `main.tex:996-1003`), the line criterion
  `inf { z_1 z_1' + z_2 z_2' : z_2 z_1' - z_1 z_2' = 0, z' ∈ Ω₀ } > vbar` fails on the
  negative ray `t < 0` unless restricted to the nonnegative ray `0 ≤ w_1 z_1 + w_2 z_2` (which
  matches automatically when `z^* ∈ Ω₀ ∩ conv{O, checkZ, hatZ}` and `0 ∉ Ω₀`, as proven in
  `checkZ_segment_inter_empty_iff` and `hatZ_segment_inter_empty_iff`, whereas the general line
  criterion `ray_segment_inter_empty_iff` includes `0 ≤ w.1 * z.1 + w.2 * z.2`).
- Theorem 4 (`\label{thm5n}`, `main.tex:1032-1038`) omits the boundedness/interior hypothesis of
  Theorem 3 and the condition `0 < vOpt` (needed so `(0, 0) ∉ Ω₀` and
  `checkZ ≠ 0`); `theorem4_unconstrained_approx_solution` adds the needed hypotheses and
  `bisection_nonclosed_counterexample` refutes the unqualified claim.
- In `main.tex:1007, 1013, 1033`, the line minimizing `checkZ_2 z_1 - checkZ_1 z_2` matches
  `checkZ_1 z_1 + checkZ_2 z_2 = vbar` only on `[checkZ, hatZ]`, which follows once
  `[O, checkZ] ∩ Ω₀ = ∅` and `[O, hatZ] ∩ Ω₀ = ∅`. See `README.md#formalization-notes`.
-/

@[expose] public section

open Set Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2012_10327

section Section33

private lemma mem_segment_zero_iff_dot {w z : ℝ × ℝ} (hw : w ≠ 0) :
    z ∈ segment ℝ (0 : ℝ × ℝ) w ↔
      w.2 * z.1 - w.1 * z.2 = 0 ∧
        0 ≤ w.1 * z.1 + w.2 * z.2 ∧
        w.1 * z.1 + w.2 * z.2 ≤ w.1 ^ 2 + w.2 ^ 2 := by
  have hw_sq : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    by_contra! hle
    have h1 : w.1 ^ 2 = 0 := by nlinarith [sq_nonneg w.2]
    have h2 : w.2 ^ 2 = 0 := by nlinarith [sq_nonneg w.1]
    exact hw (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))
  constructor
  · intro hz
    obtain ⟨t, ht0, ht1, rfl⟩ := (mem_segment_zero_iff w z).mp hz
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hid : w.1 * (t * w.1) + w.2 * (t * w.2) = t * (w.1 ^ 2 + w.2 ^ 2) := by ring
    exact ⟨by ring, hid ▸ mul_nonneg ht0 hw_sq.le, hid ▸ mul_le_of_le_one_left hw_sq.le ht1⟩
  · rintro ⟨hdet, h0, h1⟩
    rw [mem_segment_zero_iff]
    let t := (w.1 * z.1 + w.2 * z.2) / (w.1 ^ 2 + w.2 ^ 2)
    refine ⟨t, div_nonneg h0 hw_sq.le, (div_le_one hw_sq).mpr h1, ?_⟩
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, t]
    · rw [div_mul_eq_mul_div, eq_div_iff hw_sq.ne']; linear_combination w.2 * hdet
    · rw [div_mul_eq_mul_div, eq_div_iff hw_sq.ne']; linear_combination -w.1 * hdet

/-- **Ray intersection criterion (`\eqref{Step2.5-i}`)**: for closed `Ω₀` and `w ≠ 0`,
`[O, w] ∩ Ω₀ = ∅` if and only if the `EReal` infimum of `w₁ z₁ + w₂ z₂` over the ray
`Ω₀ ∩ {z | w₂ z₁ - w₁ z₂ = 0 ∧ 0 ≤ w₁ z₁ + w₂ z₂}` strictly exceeds `w₁² + w₂²`. -/
theorem ray_segment_inter_empty_iff {Ω₀ : Set (ℝ × ℝ)} (hClosed : IsClosed Ω₀)
    {w : ℝ × ℝ} (hw : w ≠ 0) :
    segment ℝ (0 : ℝ × ℝ) w ∩ Ω₀ = ∅ ↔
      (w.1 ^ 2 + w.2 ^ 2 : EReal) <
        ⨅ z ∈ Ω₀ ∩ {z : ℝ × ℝ | w.2 * z.1 - w.1 * z.2 = 0 ∧ 0 ≤ w.1 * z.1 + w.2 * z.2},
          ((w.1 * z.1 + w.2 * z.2 : ℝ) : EReal) := by
  let R := Ω₀ ∩ {z : ℝ × ℝ | w.2 * z.1 - w.1 * z.2 = 0 ∧ 0 ≤ w.1 * z.1 + w.2 * z.2}
  have hw_sq : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    by_contra! hle
    have h1 : w.1 ^ 2 = 0 := by nlinarith [sq_nonneg w.2]
    have h2 : w.2 ^ 2 = 0 := by nlinarith [sq_nonneg w.1]
    exact hw (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))
  constructor
  · intro hDisj
    by_cases hR : R.Nonempty
    · have hf₁ : Continuous (fun z : ℝ × ℝ ↦ w.2 * z.1 - w.1 * z.2) := by fun_prop
      have hf₂ : Continuous (fun z : ℝ × ℝ ↦ w.1 * z.1 + w.2 * z.2) := by fun_prop
      have hR_closed : IsClosed R :=
        hClosed.inter ((isClosed_eq hf₁ continuous_const).inter (isClosed_le continuous_const hf₂))
      obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := exists_normSq_minimizer_of_isClosed hR_closed hR 0
      have hz₀_gt : w.1 ^ 2 + w.2 ^ 2 < w.1 * z₀.1 + w.2 * z₀.2 := by
        by_contra! hle
        have hmem : z₀ ∈ segment ℝ (0 : ℝ × ℝ) w ∩ Ω₀ :=
          ⟨(mem_segment_zero_iff_dot hw).mpr ⟨hz₀_mem.2.1, hz₀_mem.2.2, hle⟩, hz₀_mem.1⟩
        rw [hDisj] at hmem; exact hmem
      have hMin_dot : ∀ z ∈ R, w.1 * z₀.1 + w.2 * z₀.2 ≤ w.1 * z.1 + w.2 * z.2 := fun z hz ↦ by
        have hSq : ∀ y : ℝ × ℝ, w.2 * y.1 - w.1 * y.2 = 0 →
            y.1 ^ 2 + y.2 ^ 2 = (w.1 * y.1 + w.2 * y.2) ^ 2 / (w.1 ^ 2 + w.2 ^ 2) :=
          fun y hdet ↦ by
            rw [eq_div_iff hw_sq.ne']
            have h0 : (w.2 * y.1 - w.1 * y.2) ^ 2 = 0 := by rw [hdet]; ring
            linear_combination h0
        have hsq_le := hz₀_min z hz
        simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at hsq_le
        rw [hSq z₀ hz₀_mem.2.1, hSq z hz.2.1, div_le_div_iff_of_pos_right hw_sq] at hsq_le
        nlinarith [hz₀_mem.2.2, hz.2.2]
      exact (EReal.coe_lt_coe_iff.mpr hz₀_gt).trans_le
        (le_iInf fun z ↦ le_iInf fun hz ↦ EReal.coe_le_coe_iff.mpr (hMin_dot z hz))
    · rw [Set.not_nonempty_iff_eq_empty] at hR
      change (w.1 ^ 2 + w.2 ^ 2 : EReal) < ⨅ z ∈ R, ((w.1 * z.1 + w.2 * z.2 : ℝ) : EReal)
      rw [hR]; simp only [mem_empty_iff_false, iInf_false, iInf_top]; exact EReal.coe_lt_top _
  · intro hlt
    rw [← Set.not_nonempty_iff_eq_empty]
    rintro ⟨z, hz_seg, hz_Ω₀⟩
    obtain ⟨hdet, h0, h1⟩ := (mem_segment_zero_iff_dot hw).mp hz_seg
    exact absurd (hlt.trans_le ((iInf₂_le z ⟨hz_Ω₀, hdet, h0⟩).trans
      (EReal.coe_le_coe_iff.mpr h1))) (lt_irrefl _)

private lemma supporting_hyperplane_of_isMinOn {Ω₀ : Set (ℝ × ℝ)}
    (hConv : Convex ℝ Ω₀) {zStar : ℝ × ℝ} (hzStar : zStar ∈ Ω₀)
    (hMin : ∀ z ∈ Ω₀, zStar.1 ^ 2 + zStar.2 ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2) :
    ∀ z ∈ Ω₀, zStar.1 ^ 2 + zStar.2 ^ 2 ≤ zStar.1 * z.1 + zStar.2 * z.2 := by
  intro z hz
  by_contra! hlt
  let A := zStar.1 * z.1 + zStar.2 * z.2 - (zStar.1 ^ 2 + zStar.2 ^ 2)
  let B := (z.1 - zStar.1) ^ 2 + (z.2 - zStar.2) ^ 2
  have hA_neg : A < 0 := sub_neg.mpr hlt
  have hB_nn : 0 ≤ B := by positivity
  let t := min 1 ((-A) / (B + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  have hp : (1 - t) • zStar + t • z ∈ Ω₀ :=
    hConv hzStar hz (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le (sub_add_cancel 1 t)
  have hquad :
      ((1 - t) • zStar + t • z).1 ^ 2 + ((1 - t) • zStar + t • z).2 ^ 2 -
        (zStar.1 ^ 2 + zStar.2 ^ 2) = t * (2 * A + t * B) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, A, B]; ring
  have hlin_nn : 0 ≤ 2 * A + t * B := nonneg_of_mul_nonneg_right (by linarith [hMin _ hp]) ht_pos
  have htB_lt : t * B < -A := by
    have h1 : t * B ≤ ((-A) / (B + 1)) * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB_nn
    have h2 : ((-A) / (B + 1)) * B = (-A) * (B / (B + 1)) := by ring
    have h3 : (-A) * (B / (B + 1)) < (-A) * 1 :=
      mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr (by linarith)) (by linarith)
    linarith
  linarith

private lemma ray_line_inter_eq_of_cone {Ω₀ : Set (ℝ × ℝ)}
    (hConv : Convex ℝ Ω₀) {vbar ε l u : ℝ} {zStar w : ℝ × ℝ}
    (hvbar : 0 < vbar) (hε : 0 < ε)
    (hMin : zStar ∈ Ω₀ ∧ (∀ z ∈ Ω₀, zStar.1 ^ 2 + zStar.2 ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2) ∧
      zStar ∈ convexHull ℝ {(0 : ℝ × ℝ), checkZ vbar u, hatZ vbar (bisectionSteps vbar ε) l})
    (hdiff : u - l = 2 * Real.pi / 2 ^ bisectionSteps vbar ε)
    (h0_not : (0 : ℝ × ℝ) ∉ Ω₀)
    (hw_cone : w = checkZ vbar u ∨ w = hatZ vbar (bisectionSteps vbar ε) l) :
    Ω₀ ∩ {z : ℝ × ℝ | w.2 * z.1 - w.1 * z.2 = 0} =
      Ω₀ ∩ {z : ℝ × ℝ | w.2 * z.1 - w.1 * z.2 = 0 ∧ 0 ≤ w.1 * z.1 + w.2 * z.2} := by
  let k := bisectionSteps vbar ε
  let cz := checkZ vbar u
  let hz := hatZ vbar k l
  obtain ⟨hk3, _, hcos_pos, _⟩ := bisectionSteps_spec hvbar.le hε
  have hdet : cz.1 * hz.2 - cz.2 * hz.1 ≠ 0 := (checkZ_hatZ_det_neg hvbar hk3 hdiff).ne
  obtain ⟨α, β, hzStar_eq, _⟩ := eq_lin_comb_of_det_ne_zero hdet zStar
  obtain ⟨hα_nn, hβ_nn, _⟩ := (mem_convexHull_triangle_iff hdet).mp (hzStar_eq ▸ hMin.2.2)
  have hzStar_ne : zStar ≠ 0 := fun h ↦ h0_not (h ▸ hMin.1)
  have hzStar_pos : 0 < zStar.1 ^ 2 + zStar.2 ^ 2 := by
    by_contra! hle
    exact hzStar_ne (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg zStar.2]))
      (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg zStar.1])))
  have hαβ_pos : 0 < α + β := by
    by_contra! hle
    have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    exact hzStar_ne (by rw [hzStar_eq, hα0, hβ0, zero_smul, zero_smul, add_zero])
  have hcz_sq : cz.1 ^ 2 + cz.2 ^ 2 = vbar := checkZ_normSq hvbar.le u
  have hdot_cz_hz : cz.1 * hz.1 + cz.2 * hz.2 = vbar := checkZ_dot_hatZ hvbar.le hcos_pos.ne' hdiff
  have hhz_sq : hz.1 ^ 2 + hz.2 ^ 2 = vbar / Real.cos (2 * Real.pi / 2 ^ k) ^ 2 :=
    hatZ_normSq hvbar.le k l
  have hdot_w : 0 < zStar.1 * w.1 + zStar.2 * w.2 := by
    rcases hw_cone with rfl | rfl
    · have hid : zStar.1 * cz.1 + zStar.2 * cz.2 =
          α * (cz.1 ^ 2 + cz.2 ^ 2) + β * (cz.1 * hz.1 + cz.2 * hz.2) := by
        rw [hzStar_eq]; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]; ring
      rw [hid, hcz_sq, hdot_cz_hz]; nlinarith
    · have hid : zStar.1 * hz.1 + zStar.2 * hz.2 =
          α * (cz.1 * hz.1 + cz.2 * hz.2) + β * (hz.1 ^ 2 + hz.2 ^ 2) := by
        rw [hzStar_eq]; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]; ring
      rw [hid, hdot_cz_hz, hhz_sq]
      have hhz_pos : 0 < vbar / Real.cos (2 * Real.pi / 2 ^ k) ^ 2 :=
        div_pos hvbar (sq_pos_of_pos hcos_pos)
      have h1 : 0 ≤ α * vbar := mul_nonneg hα_nn hvbar.le
      rcases eq_or_lt_of_le hβ_nn with rfl | hβ_pos
      · have hα_pos : 0 < α := by linarith
        linarith [mul_pos hα_pos hvbar]
      · linarith [mul_pos hβ_pos hhz_pos]
  have hw_sq : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    rcases hw_cone with rfl | rfl
    · rw [hcz_sq]; exact hvbar
    · rw [hhz_sq]; exact div_pos hvbar (sq_pos_of_pos hcos_pos)
  ext z; simp only [mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hz_Ω₀, hz_det⟩ ↦ ⟨hz_Ω₀, hz_det, ?_⟩, fun ⟨hz_Ω₀, hz_det, _⟩ ↦ ⟨hz_Ω₀, hz_det⟩⟩
  have hsupp := supporting_hyperplane_of_isMinOn hConv hMin.1 hMin.2.1 z hz_Ω₀
  let t := (w.1 * z.1 + w.2 * z.2) / (w.1 ^ 2 + w.2 ^ 2)
  have hz_eq : z = t • w := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, t]
    · rw [div_mul_eq_mul_div, eq_div_iff hw_sq.ne']; linear_combination w.2 * hz_det
    · rw [div_mul_eq_mul_div, eq_div_iff hw_sq.ne']; linear_combination -w.1 * hz_det
  have hprod : zStar.1 * z.1 + zStar.2 * z.2 = t * (zStar.1 * w.1 + zStar.2 * w.2) := by
    rw [hz_eq]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have ht_pos : 0 < t := by
    have hmul_pos : 0 < t * (zStar.1 * w.1 + zStar.2 * w.2) := by linarith
    exact pos_of_mul_pos_left hmul_pos hdot_w.le
  have hdot_eq : w.1 * z.1 + w.2 * z.2 = t * (w.1 ^ 2 + w.2 ^ 2) :=
    (div_mul_cancel₀ _ hw_sq.ne').symm
  exact hdot_eq ▸ mul_nonneg ht_pos.le hw_sq.le

private lemma segment_inter_empty_iff_of_zero_mem {Ω₀ : Set (ℝ × ℝ)}
    (h0 : (0 : ℝ × ℝ) ∈ Ω₀) {w : ℝ × ℝ} (hw_pos : 0 < w.1 ^ 2 + w.2 ^ 2) :
    segment ℝ (0 : ℝ × ℝ) w ∩ Ω₀ = ∅ ↔
      ((w.1 ^ 2 + w.2 ^ 2 : ℝ) : EReal) <
        ⨅ z ∈ Ω₀ ∩ {z : ℝ × ℝ | w.2 * z.1 - w.1 * z.2 = 0},
          ((w.1 * z.1 + w.2 * z.2 : ℝ) : EReal) := by
  have hL : ¬ (segment ℝ (0 : ℝ × ℝ) w ∩ Ω₀ = ∅) := fun hEmpty ↦ by
    have hmem : (0 : ℝ × ℝ) ∈ segment ℝ (0 : ℝ × ℝ) w ∩ Ω₀ := ⟨left_mem_segment _ _ _, h0⟩
    rw [hEmpty] at hmem; exact hmem
  have hR : ¬ (((w.1 ^ 2 + w.2 ^ 2 : ℝ) : EReal) <
      ⨅ z ∈ Ω₀ ∩ {z : ℝ × ℝ | w.2 * z.1 - w.1 * z.2 = 0},
        ((w.1 * z.1 + w.2 * z.2 : ℝ) : EReal)) := fun hlt ↦ by
    have hle : (⨅ z ∈ Ω₀ ∩ {z : ℝ × ℝ | w.2 * z.1 - w.1 * z.2 = 0},
        ((w.1 * z.1 + w.2 * z.2 : ℝ) : EReal)) ≤
        ((w.1 * (0 : ℝ × ℝ).1 + w.2 * (0 : ℝ × ℝ).2 : ℝ) : EReal) :=
      iInf₂_le (0 : ℝ × ℝ) ⟨h0, by simp⟩
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, EReal.coe_zero] at hle
    have hlt' : w.1 ^ 2 + w.2 ^ 2 < 0 := EReal.coe_lt_coe_iff.mp (hlt.trans_le hle)
    linarith
  exact iff_of_false hL hR

/-- **Line-based ray test for `checkZ` (`\eqref{Step2.5-i}`)**: when `Ω₀` is closed and convex,
`zStar ∈ Ω₀ ∩ conv{O, checkZ, hatZ}` minimizes `z₁² + z₂²` on `Ω₀`, and `vbar > 0`,
`[O, checkZ] ∩ Ω₀ = ∅` if and only if
`(vbar : EReal) < ⨅ z ∈ Ω₀ ∩ {z | checkZ.2 * z.1 - checkZ.1 * z.2 = 0},`
`((checkZ.1 * z.1 + checkZ.2 * z.2 : ℝ) : EReal)`. -/
theorem checkZ_segment_inter_empty_iff {Ω₀ : Set (ℝ × ℝ)}
    (hClosed : IsClosed Ω₀) (hConv : Convex ℝ Ω₀)
    {vbar ε l u : ℝ} (hvbar : 0 < vbar) (hε : 0 < ε) {zStar : ℝ × ℝ}
    (hMin : zStar ∈ Ω₀ ∧ (∀ z ∈ Ω₀, zStar.1 ^ 2 + zStar.2 ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2) ∧
      zStar ∈ convexHull ℝ {(0 : ℝ × ℝ), checkZ vbar u, hatZ vbar (bisectionSteps vbar ε) l})
    (hdiff : u - l = 2 * Real.pi / 2 ^ bisectionSteps vbar ε) :
    segment ℝ (0 : ℝ × ℝ) (checkZ vbar u) ∩ Ω₀ = ∅ ↔
      (vbar : EReal) <
        ⨅ z ∈ Ω₀ ∩ {z : ℝ × ℝ |
          (checkZ vbar u).2 * z.1 - (checkZ vbar u).1 * z.2 = 0},
          (((checkZ vbar u).1 * z.1 + (checkZ vbar u).2 * z.2 : ℝ) : EReal) := by
  let cz := checkZ vbar u
  have hcz_sq : cz.1 ^ 2 + cz.2 ^ 2 = vbar := checkZ_normSq hvbar.le u
  have hcz_ne : cz ≠ 0 := fun h ↦ by rw [h] at hcz_sq; norm_num at hcz_sq; linarith
  suffices h : segment ℝ (0 : ℝ × ℝ) cz ∩ Ω₀ = ∅ ↔
      ((cz.1 ^ 2 + cz.2 ^ 2 : ℝ) : EReal) <
        ⨅ z ∈ Ω₀ ∩ {z : ℝ × ℝ | cz.2 * z.1 - cz.1 * z.2 = 0},
          ((cz.1 * z.1 + cz.2 * z.2 : ℝ) : EReal) by
    simpa [cz, hcz_sq] using h
  by_cases h0 : (0 : ℝ × ℝ) ∈ Ω₀
  · exact segment_inter_empty_iff_of_zero_mem h0 (by rw [hcz_sq]; exact hvbar)
  · rw [ray_line_inter_eq_of_cone hConv hvbar hε hMin hdiff h0 (Or.inl rfl)]
    exact ray_segment_inter_empty_iff hClosed hcz_ne

/-- **Line-based ray test for `hatZ` (`\eqref{Step2.5-i}`)**: under the same assumptions as
`checkZ_segment_inter_empty_iff`, `[O, hatZ] ∩ Ω₀ = ∅` if and only if
`((hatZ.1 ^ 2 + hatZ.2 ^ 2 : ℝ) : EReal) < ⨅ z ∈ Ω₀ ∩ {z | hatZ.2 * z.1 - hatZ.1 * z.2 = 0},`
`((hatZ.1 * z.1 + hatZ.2 * z.2 : ℝ) : EReal)`. -/
theorem hatZ_segment_inter_empty_iff {Ω₀ : Set (ℝ × ℝ)}
    (hClosed : IsClosed Ω₀) (hConv : Convex ℝ Ω₀)
    {vbar ε l u : ℝ} (hvbar : 0 < vbar) (hε : 0 < ε) {zStar : ℝ × ℝ}
    (hMin : zStar ∈ Ω₀ ∧ (∀ z ∈ Ω₀, zStar.1 ^ 2 + zStar.2 ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2) ∧
      zStar ∈ convexHull ℝ {(0 : ℝ × ℝ), checkZ vbar u, hatZ vbar (bisectionSteps vbar ε) l})
    (hdiff : u - l = 2 * Real.pi / 2 ^ bisectionSteps vbar ε) :
    let hz := hatZ vbar (bisectionSteps vbar ε) l
    segment ℝ (0 : ℝ × ℝ) hz ∩ Ω₀ = ∅ ↔
      ((hz.1 ^ 2 + hz.2 ^ 2 : ℝ) : EReal) <
        ⨅ z ∈ Ω₀ ∩ {z : ℝ × ℝ | hz.2 * z.1 - hz.1 * z.2 = 0},
          ((hz.1 * z.1 + hz.2 * z.2 : ℝ) : EReal) := by
  intro hz
  obtain ⟨_, _, hcos_pos, _⟩ := bisectionSteps_spec hvbar.le hε
  have hhz_pos : 0 < hz.1 ^ 2 + hz.2 ^ 2 := by
    rw [hatZ_normSq hvbar.le]; exact div_pos hvbar (sq_pos_of_pos hcos_pos)
  have hhz_ne : hz ≠ 0 := fun h ↦ by rw [h] at hhz_pos; norm_num at hhz_pos
  by_cases h0 : (0 : ℝ × ℝ) ∈ Ω₀
  · exact segment_inter_empty_iff_of_zero_mem h0 hhz_pos
  · rw [ray_line_inter_eq_of_cone hConv hvbar hε hMin hdiff h0 (Or.inr rfl)]
    exact ray_segment_inter_empty_iff hClosed hhz_ne

private lemma nonneg_coord_of_disjoint_segment {Ω₀ : Set (ℝ × ℝ)} (hConv : Convex ℝ Ω₀)
    {p q : ℝ × ℝ} {a b x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) (hxy : x + y = 1)
    (hab_mem : a • p + b • q ∈ Ω₀) (hw : x • p + y • q ∈ Ω₀)
    (hDisj : segment ℝ (0 : ℝ × ℝ) p ∩ Ω₀ = ∅) : 0 ≤ y := by
  by_contra! hy_neg
  have hby_pos : 0 < b - y := by linarith
  let u' : ℝ := b / (b - y)
  have hu'_pos : 0 < u' := div_pos hb hby_pos
  have hu'_lt1 : u' < 1 := (div_lt_one hby_pos).mpr (by linarith)
  have hp : (1 - u') • (a • p + b • q) + u' • (x • p + y • q) ∈ Ω₀ :=
    hConv hab_mem hw (sub_pos.mpr hu'_lt1).le hu'_pos.le (sub_add_cancel 1 u')
  have hy0 : (1 - u') * b + u' * y = 0 := by
    dsimp only [u']; field_simp [hby_pos.ne']; ring
  let s : ℝ := (1 - u') * a + u' * x
  have hp_eq : (1 - u') • (a • p + b • q) + u' • (x • p + y • q) = s • p := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, s]
    · linear_combination q.1 * hy0
    · linear_combination q.2 * hy0
  have hs_pos : 0 < s := by dsimp only [s]; nlinarith [sub_pos.mpr hu'_lt1]
  have hs_lt1 : s < 1 := by
    have hs_eq : s = (b - y * (a + b)) / (b - y) := by
      dsimp only [s, u']; field_simp [hby_pos.ne']; linear_combination b * hxy
    rw [hs_eq, div_lt_one hby_pos]; nlinarith
  have hmem : s • p ∈ segment ℝ (0 : ℝ × ℝ) p ∩ Ω₀ :=
    ⟨(mem_segment_zero_iff p _).mpr ⟨s, hs_pos.le, hs_lt1.le, rfl⟩, hp_eq ▸ hp⟩
  rw [hDisj] at hmem
  exact hmem

private lemma line_inter_eq_segment_of_disjoint {Ω₀ : Set (ℝ × ℝ)} {k : ℕ}
    (hConv : Convex ℝ Ω₀) {vOpt vbar l u : ℝ} {zStar : ℝ × ℝ}
    (hvOpt_pos : 0 < vOpt) (hle1 : vOpt ≤ vbar) (hk3 : 3 ≤ k)
    (hcos_pos : 0 < Real.cos (2 * Real.pi / 2 ^ k))
    (hdiff : u - l = 2 * Real.pi / 2 ^ k)
    (hzStar : zStar ∈ Ω₀) (hzStar_val : zStar.1 ^ 2 + zStar.2 ^ 2 = vOpt)
    (hzStar_hull : zStar ∈ convexHull ℝ {(0 : ℝ × ℝ), checkZ vbar u, hatZ vbar k l})
    (hDisj1 : segment ℝ (0 : ℝ × ℝ) (checkZ vbar u) ∩ Ω₀ = ∅)
    (hDisj2 : segment ℝ (0 : ℝ × ℝ) (hatZ vbar k l) ∩ Ω₀ = ∅) :
    let cz := checkZ vbar u
    let hz := hatZ vbar k l
    ∀ z ∈ {z : ℝ × ℝ | cz.1 * z.1 + cz.2 * z.2 = vbar} ∩ Ω₀,
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (1 - t) • cz + t • hz := by
  intro cz hz
  have hvbar_pos : 0 < vbar := hvOpt_pos.trans_le hle1
  have hdet : cz.1 * hz.2 - cz.2 * hz.1 ≠ 0 := (checkZ_hatZ_det_neg hvbar_pos hk3 hdiff).ne
  have hcz_sq : cz.1 ^ 2 + cz.2 ^ 2 = vbar := checkZ_normSq hvbar_pos.le u
  have hdot_hz : cz.1 * hz.1 + cz.2 * hz.2 = vbar := checkZ_dot_hatZ hvbar_pos.le hcos_pos.ne' hdiff
  obtain ⟨α, β, hzStar_eq, _⟩ := eq_lin_comb_of_det_ne_zero hdet zStar
  obtain ⟨hα_nn, hβ_nn, hαβ_le⟩ := (mem_convexHull_triangle_iff hdet).mp (hzStar_eq ▸ hzStar_hull)
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nn fun hα0 ↦ by
    have hmem : zStar ∈ segment ℝ (0 : ℝ × ℝ) hz ∩ Ω₀ :=
      ⟨(mem_segment_zero_iff hz _).mpr ⟨β, hβ_nn, by linarith, by rw [hzStar_eq, ← hα0]; simp⟩,
        hzStar⟩
    rw [hDisj2] at hmem; exact hmem
  have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nn fun hβ0 ↦ by
    have hmem : zStar ∈ segment ℝ (0 : ℝ × ℝ) cz ∩ Ω₀ :=
      ⟨(mem_segment_zero_iff cz _).mpr ⟨α, hα_nn, by linarith, by rw [hzStar_eq, ← hβ0]; simp⟩,
        hzStar⟩
    rw [hDisj1] at hmem; exact hmem
  have hαβ_lt : α + β < 1 := lt_of_le_of_ne hαβ_le fun h1 ↦ by
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ :=
      hzStar_eq ▸ (mem_segment_pair_iff hdet).mpr ⟨hα_nn, hβ_nn, h1⟩
    have hzStar_val' : (a * cz.1 + b * hz.1) ^ 2 + (a * cz.2 + b * hz.2) ^ 2 = vOpt := by
      simpa [← hcomb, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        using hzStar_val
    have ha_eq : a = 1 - b := by linarith
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have hcz_eq : zStar = cz := by rw [← hcomb, ha_eq]; simp
      have hmem : cz ∈ segment ℝ (0 : ℝ × ℝ) cz ∩ Ω₀ :=
        ⟨right_mem_segment _ _ _, hcz_eq ▸ hzStar⟩
      rw [hDisj1] at hmem; exact hmem
    · have hne : cz ≠ hz := fun h ↦ by apply hdet; rw [h]; ring
      have hdiff_pos : 0 < (hz.1 - cz.1) ^ 2 + (hz.2 - cz.2) ^ 2 := by
        by_contra! hle; apply hne
        have hx : (hz.1 - cz.1) ^ 2 = 0 := by nlinarith [sq_nonneg (hz.2 - cz.2)]
        have hy : (hz.2 - cz.2) ^ 2 = 0 := by nlinarith [sq_nonneg (hz.1 - cz.1)]
        ext <;> [exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hx)).symm;
          exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hy)).symm]
      have hexp : (a * cz.1 + b * hz.1) ^ 2 + (a * cz.2 + b * hz.2) ^ 2 =
          vbar + b ^ 2 * ((hz.1 - cz.1) ^ 2 + (hz.2 - cz.2) ^ 2) := by
        rw [ha_eq]
        have h1' : ((1 - b) * cz.1 + b * hz.1) ^ 2 + ((1 - b) * cz.2 + b * hz.2) ^ 2 =
            (1 - b) ^ 2 * (cz.1 ^ 2 + cz.2 ^ 2) +
              2 * b * (1 - b) * (cz.1 * hz.1 + cz.2 * hz.2) +
              b ^ 2 * (hz.1 ^ 2 + hz.2 ^ 2) := by ring
        have h2' : (hz.1 - cz.1) ^ 2 + (hz.2 - cz.2) ^ 2 =
            (hz.1 ^ 2 + hz.2 ^ 2) - 2 * (cz.1 * hz.1 + cz.2 * hz.2) +
              (cz.1 ^ 2 + cz.2 ^ 2) := by ring
        rw [h1', h2', hcz_sq, hdot_hz]; ring
      nlinarith [sq_pos_of_pos hb_pos]
  rintro z ⟨hz_line, hz_Ω₀⟩
  obtain ⟨x, y, rfl, _⟩ := eq_lin_comb_of_det_ne_zero hdet z
  have hxy1 : x + y = 1 := by
    have hdot_z : cz.1 * (x * cz.1 + y * hz.1) + cz.2 * (x * cz.2 + y * hz.2) = vbar := hz_line
    rw [show cz.1 * (x * cz.1 + y * hz.1) + cz.2 * (x * cz.2 + y * hz.2) =
        x * (cz.1 ^ 2 + cz.2 ^ 2) + y * (cz.1 * hz.1 + cz.2 * hz.2) by ring, hcz_sq, hdot_hz]
      at hdot_z
    nlinarith
  have hzStar' : α • cz + β • hz ∈ Ω₀ := hzStar_eq ▸ hzStar
  have hy_nn : 0 ≤ y :=
    nonneg_coord_of_disjoint_segment hConv hα_pos hβ_pos hαβ_lt hxy1 hzStar' hz_Ω₀ hDisj1
  have hx_nn : 0 ≤ x :=
    nonneg_coord_of_disjoint_segment hConv hβ_pos hα_pos (by linarith) (by linarith)
      (by rwa [add_comm]) (by rwa [add_comm]) hDisj2
  exact ⟨y, hy_nn, by linarith, by rw [show x = 1 - y by linarith]⟩

/-- **Theorem 4 (`\label{thm5n}`, unconstrained `(QP1EQC)` reduction)**:
when `a = b = c = 0` (`m = 0`), `Ω₀ = jointRange P p p₀ Q q q₀` is convex and closed with
positive optimal value `0 < vOpt`, `vOpt ≤ vbar ≤ vOpt + ε / 2` for `ε > 0`, and `Ω₀` is either
unbounded or contains a ball `Metric.ball y' r` with `ε < r ^ 2`, all three branches of Step 2.5
yield an optimal solution `xbar : n → ℝ` of the corresponding `(QP1EQC)` problem satisfying
`vOpt ≤ f(xbar)² + g(xbar)² ≤ vOpt + ε`. -/
theorem theorem4_unconstrained_approx_solution {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ}
    {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ}
    {vOpt vbar ε : ℝ}
    (hC : Convex ℝ (jointRange P p p₀ Q q q₀))
    (hClosed : IsClosed (jointRange P p p₀ Q q q₀))
    (hvOpt : po4OptEReal P p p₀ Q q q₀ 1 0 1 0 0 (0 : Fin 0 → ℝ) 0 0 = (vOpt : EReal))
    (hvOpt_pos : 0 < vOpt) (hε : 0 < ε) (hle1 : vOpt ≤ vbar) (hle2 : vbar ≤ vOpt + ε / 2)
    (hReg : ¬ Bornology.IsBounded (jointRange P p p₀ Q q q₀) ∨
      ∃ (y' : ℝ × ℝ) (r : ℝ),
        0 < r ∧ Metric.ball y' r ⊆ jointRange P p p₀ Q q q₀ ∧ ε < r ^ 2) :
    let f := Matrix.inhomogQuad P p p₀
    let g := Matrix.inhomogQuad Q q q₀
    let Ω₀ := po4FeasibleSet P p p₀ Q q q₀ (0 : Fin 0 → ℝ) 0 0
    let k := bisectionSteps vbar ε
    let st := runBisection vOpt Ω₀ k
    let cz := checkZ vbar st.upper
    let hz := hatZ vbar k st.lower
    ((segment ℝ (0 : ℝ × ℝ) cz ∩ Ω₀).Nonempty →
        ∃ xbar : n → ℝ,
          cz.2 * f xbar - cz.1 * g xbar = 0 ∧
          IsMinOn (fun x ↦ cz.1 * f x + cz.2 * g x)
            {x : n → ℝ | cz.2 * f x - cz.1 * g x = 0} xbar ∧
          vOpt ≤ f xbar ^ 2 + g xbar ^ 2 ∧ f xbar ^ 2 + g xbar ^ 2 ≤ vOpt + ε) ∧
      ((segment ℝ (0 : ℝ × ℝ) hz ∩ Ω₀).Nonempty →
        ∃ xbar : n → ℝ,
          hz.2 * f xbar - hz.1 * g xbar = 0 ∧
          IsMinOn (fun x ↦ hz.1 * f x + hz.2 * g x)
            {x : n → ℝ | hz.2 * f x - hz.1 * g x = 0} xbar ∧
          vOpt ≤ f xbar ^ 2 + g xbar ^ 2 ∧ f xbar ^ 2 + g xbar ^ 2 ≤ vOpt + ε) ∧
      (segment ℝ (0 : ℝ × ℝ) cz ∩ Ω₀ = ∅ ∧ segment ℝ (0 : ℝ × ℝ) hz ∩ Ω₀ = ∅ →
        ∃ xbar : n → ℝ,
          cz.1 * f xbar + cz.2 * g xbar = vbar ∧
          IsMinOn (fun x ↦ cz.2 * f x - cz.1 * g x)
            {x : n → ℝ | cz.1 * f x + cz.2 * g x = vbar} xbar ∧
          vOpt ≤ f xbar ^ 2 + g xbar ^ 2 ∧ f xbar ^ 2 + g xbar ^ 2 ≤ vOpt + ε) ∧
      ∃ xbar : n → ℝ, vOpt ≤ f xbar ^ 2 + g xbar ^ 2 ∧ f xbar ^ 2 + g xbar ^ 2 ≤ vOpt + ε := by
  intro f g Ω₀ k st cz hz
  have hΩ₀_eq : Ω₀ = jointRange P p p₀ Q q q₀ := by
    dsimp only [Ω₀]; rw [po4FeasibleSet_def]; ext z; simp
  have hC' : Convex ℝ Ω₀ := by simpa [hΩ₀_eq] using hC
  have hClosed' : IsClosed Ω₀ := by simpa [hΩ₀_eq] using hClosed
  have hNonempty : Ω₀.Nonempty := hΩ₀_eq ▸ ⟨(f 0, g 0), mem_jointRange_iff.mpr ⟨0, rfl, rfl⟩⟩
  have hReg' : ¬ Bornology.IsBounded Ω₀ ∨
      ∃ (y' : ℝ × ℝ) (r : ℝ), 0 < r ∧ Metric.ball y' r ⊆ Ω₀ ∧ ε < r ^ 2 := by
    simpa [hΩ₀_eq] using hReg
  have hvbar_pos : 0 < vbar := hvOpt_pos.trans_le hle1
  obtain ⟨hk3, _, hcos_pos, _⟩ := bisectionSteps_spec hvbar_pos.le hε
  obtain ⟨_, _, _, hdiff, _, _, hsub, _, zStar, hzStar_dom, hzStar_val, hzStar_hull⟩ :=
    runBisection_invariant hC' hClosed' hNonempty hvOpt hle1 k (by omega)
  obtain ⟨hcz_sq, _, _, _, _, _⟩ :=
    norm_sq_le_on_segment_checkZ_hatZ hvOpt_pos.le hε hle1 hle2 hdiff
  obtain ⟨hT3_1, hT3_2, hT3_3, _⟩ :=
    theorem3_bisection_approx_solution hC hClosed' hNonempty hvOpt hε hle1 hle2 hReg'
  have hvOpt_eq_inf : (⨅ z ∈ Ω₀, ((z.1 ^ 2 + z.2 ^ 2 : ℝ) : EReal)) = (vOpt : EReal) := by
    have h := hvOpt
    rw [po4OptEReal_def] at h
    convert h using 4
    simp [bivarQuad_apply]
  have hΩ₀_lb : ∀ z ∈ Ω₀, vOpt ≤ z.1 ^ 2 + z.2 ^ 2 := fun z hz ↦
    EReal.coe_le_coe_iff.mp (hvOpt_eq_inf ▸ iInf₂_le z hz)
  have h0_not : (0 : ℝ × ℝ) ∉ Ω₀ := fun h0 ↦ by
    have h1 := hΩ₀_lb 0 h0; norm_num at h1; linarith
  have hRayBranch : ∀ w : ℝ × ℝ, (w = cz ∨ w = hz) →
      (∃ zbar ∈ {z : ℝ × ℝ | w.2 * z.1 - w.1 * z.2 = 0} ∩ Ω₀,
        (∀ z ∈ {z : ℝ × ℝ | w.2 * z.1 - w.1 * z.2 = 0} ∩ Ω₀,
          zbar.1 ^ 2 + zbar.2 ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2) ∧
        vOpt ≤ zbar.1 ^ 2 + zbar.2 ^ 2 ∧ zbar.1 ^ 2 + zbar.2 ^ 2 ≤ vOpt + ε) →
      ∃ xbar : n → ℝ, w.2 * f xbar - w.1 * g xbar = 0 ∧
        IsMinOn (fun x ↦ w.1 * f x + w.2 * g x) {x : n → ℝ | w.2 * f x - w.1 * g x = 0} xbar ∧
        vOpt ≤ f xbar ^ 2 + g xbar ^ 2 ∧ f xbar ^ 2 + g xbar ^ 2 ≤ vOpt + ε := by
    rintro w hw ⟨zbar, ⟨hzbar_line, hzbar_Ω₀⟩, hzbar_min, hlo, hhi⟩
    obtain ⟨xbar, hx1, hx2⟩ := mem_jointRange_iff.mp (mem_po4FeasibleSet_iff.mp hzbar_Ω₀).1
    have hSet := ray_line_inter_eq_of_cone hC' hvbar_pos hε
      ⟨hsub hzStar_dom, fun z hz ↦ hzStar_val ▸ hΩ₀_lb z hz, hzStar_hull hk3⟩ hdiff h0_not hw
    have hw_sq : 0 < w.1 ^ 2 + w.2 ^ 2 := by
      rcases hw with rfl | rfl
      · rw [hcz_sq]; exact hvbar_pos
      · rw [hatZ_normSq hvbar_pos.le]; exact div_pos hvbar_pos (sq_pos_of_pos hcos_pos)
    have hRay_nn : ∀ z ∈ Ω₀ ∩ {y : ℝ × ℝ | w.2 * y.1 - w.1 * y.2 = 0},
        0 ≤ w.1 * z.1 + w.2 * z.2 := fun z hz ↦ by rw [hSet] at hz; exact hz.2.2
    have hzbar_ray : 0 ≤ w.1 * zbar.1 + w.2 * zbar.2 := hRay_nn zbar ⟨hzbar_Ω₀, hzbar_line⟩
    refine ⟨xbar, by dsimp only [f, g]; rw [hx1, hx2]; exact hzbar_line, fun x hx ↦ ?_,
      by dsimp only [f, g]; rw [hx1, hx2]; exact hlo,
      by dsimp only [f, g]; rw [hx1, hx2]; exact hhi⟩
    let z : ℝ × ℝ := (f x, g x)
    have hz_Ω₀ : z ∈ Ω₀ := hΩ₀_eq ▸ mem_jointRange_iff.mpr ⟨x, rfl, rfl⟩
    have hz_ray : 0 ≤ w.1 * z.1 + w.2 * z.2 := hRay_nn z ⟨hz_Ω₀, hx⟩
    have hsq_le := hzbar_min z ⟨hx, hz_Ω₀⟩
    have hSq : ∀ y : ℝ × ℝ, w.2 * y.1 - w.1 * y.2 = 0 →
        y.1 ^ 2 + y.2 ^ 2 = (w.1 * y.1 + w.2 * y.2) ^ 2 / (w.1 ^ 2 + w.2 ^ 2) :=
      fun y hdet ↦ by
        rw [eq_div_iff hw_sq.ne']
        have h0 : (w.2 * y.1 - w.1 * y.2) ^ 2 = 0 := by rw [hdet]; ring
        linear_combination h0
    rw [hSq zbar hzbar_line, hSq z hx, div_le_div_iff_of_pos_right hw_sq] at hsq_le
    dsimp only [f, g]; rw [hx1, hx2]
    change w.1 * zbar.1 + w.2 * zbar.2 ≤ w.1 * z.1 + w.2 * z.2
    nlinarith
  have hB1 : (segment ℝ (0 : ℝ × ℝ) cz ∩ Ω₀).Nonempty →
      ∃ xbar : n → ℝ, cz.2 * f xbar - cz.1 * g xbar = 0 ∧
        IsMinOn (fun x ↦ cz.1 * f x + cz.2 * g x)
          {x : n → ℝ | cz.2 * f x - cz.1 * g x = 0} xbar ∧
        vOpt ≤ f xbar ^ 2 + g xbar ^ 2 ∧ f xbar ^ 2 + g xbar ^ 2 ≤ vOpt + ε :=
    fun hne ↦ hRayBranch cz (Or.inl rfl) (hT3_1 hne)
  have hB2 : (segment ℝ (0 : ℝ × ℝ) hz ∩ Ω₀).Nonempty →
      ∃ xbar : n → ℝ, hz.2 * f xbar - hz.1 * g xbar = 0 ∧
        IsMinOn (fun x ↦ hz.1 * f x + hz.2 * g x)
          {x : n → ℝ | hz.2 * f x - hz.1 * g x = 0} xbar ∧
        vOpt ≤ f xbar ^ 2 + g xbar ^ 2 ∧ f xbar ^ 2 + g xbar ^ 2 ≤ vOpt + ε :=
    fun hne ↦ hRayBranch hz (Or.inr rfl) (hT3_2 hne)
  have hB3 : segment ℝ (0 : ℝ × ℝ) cz ∩ Ω₀ = ∅ ∧ segment ℝ (0 : ℝ × ℝ) hz ∩ Ω₀ = ∅ →
      ∃ xbar : n → ℝ, cz.1 * f xbar + cz.2 * g xbar = vbar ∧
        IsMinOn (fun x ↦ cz.2 * f x - cz.1 * g x)
          {x : n → ℝ | cz.1 * f x + cz.2 * g x = vbar} xbar ∧
        vOpt ≤ f xbar ^ 2 + g xbar ^ 2 ∧ f xbar ^ 2 + g xbar ^ 2 ≤ vOpt + ε := by
    rintro ⟨hDisj1, hDisj2⟩
    obtain ⟨zbar, ⟨hzbar_line, hzbar_Ω₀⟩, hzbar_min, hlo, hhi⟩ := hT3_3 ⟨hDisj1, hDisj2⟩
    obtain ⟨xbar, hx1, hx2⟩ := mem_jointRange_iff.mp (mem_po4FeasibleSet_iff.mp hzbar_Ω₀).1
    have hdet_neg := checkZ_hatZ_det_neg hvbar_pos hk3 hdiff
    have hdet : cz.1 * hz.2 - cz.2 * hz.1 ≠ 0 := hdet_neg.ne
    have hLineSub := line_inter_eq_segment_of_disjoint hC' hvOpt_pos hle1 hk3
      hcos_pos hdiff (hsub hzStar_dom) hzStar_val (hzStar_hull hk3) hDisj1 hDisj2
    obtain ⟨t₀, ht₀0, _, hzbar_eq⟩ := hLineSub zbar ⟨hzbar_line, hzbar_Ω₀⟩
    have hCross_pos : 0 < cz.2 * hz.1 - cz.1 * hz.2 := by linarith
    have hDiff_pos : 0 < (hz.1 - cz.1) ^ 2 + (hz.2 - cz.2) ^ 2 := by
      have hne : hz.1 - cz.1 ≠ 0 ∨ hz.2 - cz.2 ≠ 0 := by
        by_contra! h0
        apply hdet
        rw [← sub_eq_zero.mp h0.1, ← sub_eq_zero.mp h0.2]; ring
      rcases hne with h1 | h2
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg (hz.2 - cz.2)]
      · linarith [sq_pos_of_ne_zero h2, sq_nonneg (hz.1 - cz.1)]
    refine ⟨xbar, by dsimp only [f, g]; rw [hx1, hx2]; exact hzbar_line, fun x hx ↦ ?_,
      by dsimp only [f, g]; rw [hx1, hx2]; exact hlo,
      by dsimp only [f, g]; rw [hx1, hx2]; exact hhi⟩
    let z : ℝ × ℝ := (f x, g x)
    have hz_Ω₀ : z ∈ Ω₀ := hΩ₀_eq ▸ mem_jointRange_iff.mpr ⟨x, rfl, rfl⟩
    obtain ⟨t, ht0, _, hz_eq⟩ := hLineSub z ⟨hx, hz_Ω₀⟩
    have hdist_le := hzbar_min z ⟨hx, hz_Ω₀⟩
    have hDist_eq : ∀ (w : ℝ × ℝ) (s : ℝ), w = (1 - s) • cz + s • hz →
        (w.1 - cz.1) ^ 2 + (w.2 - cz.2) ^ 2 = s ^ 2 * ((hz.1 - cz.1) ^ 2 + (hz.2 - cz.2) ^ 2) :=
      fun w s hw ↦ by
        rw [hw]; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    rw [hDist_eq zbar t₀ hzbar_eq, hDist_eq z t hz_eq,
      mul_le_mul_iff_left₀ hDiff_pos] at hdist_le
    have ht₀_le_t : t₀ ≤ t := (sq_le_sq₀ ht₀0 ht0).mp hdist_le
    have hObj_eq : ∀ (w : ℝ × ℝ) (s : ℝ), w = (1 - s) • cz + s • hz →
        cz.2 * w.1 - cz.1 * w.2 = s * (cz.2 * hz.1 - cz.1 * hz.2) :=
      fun w s hw ↦ by
        rw [hw]; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    dsimp only [f, g]; rw [hx1, hx2]
    change cz.2 * zbar.1 - cz.1 * zbar.2 ≤ cz.2 * z.1 - cz.1 * z.2
    rw [hObj_eq zbar t₀ hzbar_eq, hObj_eq z t hz_eq, mul_le_mul_iff_left₀ hCross_pos]
    exact ht₀_le_t
  refine ⟨hB1, hB2, hB3, ?_⟩
  by_cases h1 : (segment ℝ (0 : ℝ × ℝ) cz ∩ Ω₀).Nonempty
  · obtain ⟨xbar, _, _, hlo, hhi⟩ := hB1 h1; exact ⟨xbar, hlo, hhi⟩
  · by_cases h2 : (segment ℝ (0 : ℝ × ℝ) hz ∩ Ω₀).Nonempty
    · obtain ⟨xbar, _, _, hlo, hhi⟩ := hB2 h2; exact ⟨xbar, hlo, hhi⟩
    · rw [Set.not_nonempty_iff_eq_empty] at h1 h2
      obtain ⟨xbar, _, _, hlo, hhi⟩ := hB3 ⟨h1, h2⟩; exact ⟨xbar, hlo, hhi⟩

end Section33

end Papers.arxiv_2012_10327
