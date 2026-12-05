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

public import PaperLib.Analysis.SpecialFunctions.GeneralizedTrig.CubicDoubleAngle
public import PaperLib.Analysis.SpecialFunctions.GeneralizedTrig.Dixon
public import Papers.arxiv_2011_06834.MultipleAngle

/-!
# Cubic Double-Angle Formulas and Conjugated `(3/2, 2)` Duplication Law

Formalization of Section 3B of Miyakawa–Takeuchi (`arXiv:2011.06834v1`, JMAA 2021), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `sinPQ_six_fifths_three_two_mul`, `cosPQ_six_fifths_three_piPQFinite_quarter`: `(6/5, 3)`
  double-angle formula and quarter-period evaluation.
* `sinPQ_three_halves_three_add`, `cosPQ_three_halves_three_rpow_half_add`,
  `sinPQ_three_halves_three_two_mul`, `cosPQ_three_halves_three_rpow_half_two_mul`,
  `sinPQ_two_three_add_sym`, `sinPQ_two_three_add`, `sinPQ_two_three_two_mul`: Dixon `(3/2, 3)` and
  Cox–Shurman `(2, 3)` addition and double-angle formulas.
* `threeHalvesTwoPhi`, `threeHalvesTwoPsi`, `threeHalvesTwoPhiInv`,
  `sinPQ_three_halves_two_two_mul`, `sinPQ_three_halves_two_piPQFinite_quarter`,
  `sinPQ_three_halves_two_piPQFinite_quarter_approx`: conjugated `(3/2, 2)` double-angle formula
  and quarter-period radical/approximation.

## Source correspondence

* `main.tex` (`arXiv:2011.06834v1`): ,
  , , , ,
  , , , ,
  , ,  (lines 703–902).

## Formalization Notes

* Lemma 3.10 (, `main.tex:772`): denominator prints $\cos_{3/2,3}^{3/2} u$ for
  $\cos_{3/2,3}^{1/2} u$ (`dixon_double_angle_printed_cos_counterexample`).
* Lemma 3.11 (, `main.tex:786`): at $x = 0$, printed numerator and
  denominator both vanish (`cox_shurman_printed_add_zero_counterexample`); repaired under `0 < x`.
-/

public section
noncomputable section
namespace Papers.arxiv_2011_06834
open GeneralizedTrig Real Filter Set
open scoped Topology

private lemma rpow_three_eq_pow_three (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by
  rw [← rpow_natCast]; norm_num
private lemma rpow_inv_three_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← rpow_natCast, ← rpow_mul hx, show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, rpow_one]
private lemma coe_lt_piPQ_of_lt {p q x : ℝ} (hx : x < piPQFinite p q / 2) :
    (x : EReal) < piPQ p q / 2 := coe_lt_piPQ_div_two_iff.mpr fun _ ↦ hx
private lemma abs_lt_piPQ_of_Ico {p q x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite p q / 2)) :
    ((|x| : ℝ) : EReal) < piPQ p q / 2 :=
  coe_lt_piPQ_div_two_iff.mpr fun _ ↦ by rw [abs_of_nonneg hx.1]; exact hx.2
private lemma tendsto_sinPQ_two_mul_quarter (p q : ℝ) (hp : 1 < p) (hq : 0 < q) :
    Tendsto (fun x ↦ sinPQ p q (2 * x)) (𝓝[<] (piPQFinite p q / 4)) (𝓝 1) := by
  refine ((tendsto_sinPQ_one_of_one_lt hp hq).mono_left
    (nhdsWithin_le_nhds (s := Iio (piPQFinite p q / 2)))).comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · simpa only [show 2 * (piPQFinite p q / 4) = piPQFinite p q / 2 by ring] using
      ((continuous_const_mul 2).tendsto (piPQFinite p q / 4)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx; exact mem_Iio.mpr (by linarith [mem_Iio.mp hx])
private lemma sinPQ_two_three_cube_add_cosPQ_sq {z : ℝ} (hz : z ∈ Ico (0 : ℝ) (piPQFinite 2 3)) :
    sinPQ 2 3 z ^ 3 + cosPQ 2 3 z ^ 2 = 1 := by
  have hs0 : 0 ≤ sinPQ 2 3 z := (eq_or_lt_of_le hz.1).elim
    (fun h ↦ by rw [← h, sinPQ_zero zero_lt_two (by norm_num)])
    (fun h ↦ (sinPQ_pos_of_mem_Ioo one_lt_two (by norm_num) ⟨h, hz.2⟩).le)
  have h := abs_sinPQ_rpow_add_abs_cosPQ_rpow (p := 2) (q := 3) one_lt_two (by norm_num) z
  rwa [abs_of_nonneg hs0, rpow_three_eq_pow_three, rpow_two, sq_abs] at h
private lemma piPQFinite_six_fifths_three_eq :
    piPQFinite (6 / 5) 3 = (2 : ℝ) ^ (2 / 3 : ℝ) * piPQFinite (3 / 2) 3 := by
  have h := piPQFinite_half_eq_of_two_lt (q := 3) (by norm_num)
  rw [show (2 : ℝ) * 3 / (3 + 2) = 6 / 5 by norm_num,
    eq_div_iff (rpow_pos_of_pos two_pos _).ne'] at h
  linarith
/-- Period-scaling identity `piPQFinite (6 / 5) 3 / 2 ^ (5 / 3) = piPQFinite (3 / 2) 3 / 2`. -/
theorem piPQFinite_six_fifths_three_div_eq :
    piPQFinite (6 / 5) 3 / (2 : ℝ) ^ (5 / 3 : ℝ) = piPQFinite (3 / 2) 3 / 2 := by
  rw [piPQFinite_six_fifths_three_eq, show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num,
    rpow_add two_pos, rpow_one, mul_div_mul_left _ _ (rpow_pos_of_pos two_pos _).ne']

/-- Specialization of the second multiple-angle sine formula at `q = 3`. -/
theorem sinPQ_six_fifths_three_two_rpow_mul {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) :
    sinPQ (6 / 5) 3 ((2 : ℝ) ^ (2 / 3 : ℝ) * x) =
      (2 : ℝ) ^ (2 / 3 : ℝ) * sinPQ (3 / 2) 3 x / (1 + sinPQ (3 / 2) 3 x ^ 3) ^ (2 / 3 : ℝ) := by
  have h := sinPQ_two_mul_div_add_two_rpow_mul (q := 3) (by norm_num) hx.1 (coe_lt_piPQ_of_lt hx.2)
  rwa [show (2 : ℝ) * 3 / (3 + 2) = 6 / 5 by norm_num, rpow_three_eq_pow_three] at h

private lemma sinPQ_three_halves_three_cube_trans {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) :
    sinPQ (3 / 2) 3 x ^ 3 =
      (1 - cosPQ (6 / 5) 3 ((2 : ℝ) ^ (2 / 3 : ℝ) * x) ^ (3 / 5 : ℝ)) /
        (1 + cosPQ (6 / 5) 3 ((2 : ℝ) ^ (2 / 3 : ℝ) * x) ^ (3 / 5 : ℝ)) := by
  have hx_half := coe_lt_piPQ_of_lt hx.2
  have hcos := cosPQ_two_mul_div_add_two_rpow_mul (q := 3) (by norm_num) hx.1 hx_half
  rw [show (2 : ℝ) * 3 / (3 + 2) = 6 / 5 by norm_num, show (2 : ℝ) / 3 + 1 = 5 / 3 by norm_num,
    rpow_three_eq_pow_three] at hcos
  have hS := sinPQ_mem_Ico_of_mem_halfPeriod (p := 3 / 2) (q := 3) (by norm_num) (by norm_num)
    hx.1 hx_half
  have h1S_sub : 0 < 1 - sinPQ (3 / 2) 3 x ^ 3 :=
    sub_pos.mpr (by simpa using pow_lt_pow_left₀ hS.2 hS.1 (by positivity : 3 ≠ 0))
  have h1S_add : 0 < 1 + sinPQ (3 / 2) 3 x ^ 3 := by linarith [pow_nonneg hS.1 3]
  rw [hcos, ← rpow_mul (div_pos h1S_sub h1S_add).le, show (5 / 3 : ℝ) * (3 / 5) = 1 by norm_num,
    rpow_one]
  field_simp [h1S_add.ne', (add_pos zero_lt_one (div_pos h1S_sub h1S_add)).ne']; ring

/-- Transformation identity relating `sinPQ (3 / 2) 3 x ^ (3 / 2)` to
`cosPQ (6 / 5) 3 (2 ^ (2 / 3) * x) ^ (3 / 5)` on `[0, piPQFinite (3 / 2) 3 / 2)`. -/
theorem sinPQ_three_halves_three_rpow_trans {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) :
    sinPQ (3 / 2) 3 x ^ (3 / 2 : ℝ) =
      √((1 - cosPQ (6 / 5) 3 ((2 : ℝ) ^ (2 / 3 : ℝ) * x) ^ (3 / 5 : ℝ)) /
        (1 + cosPQ (6 / 5) 3 ((2 : ℝ) ^ (2 / 3 : ℝ) * x) ^ (3 / 5 : ℝ))) := by
  have hS0 := (sinPQ_mem_Ico_of_mem_halfPeriod (p := 3 / 2) (q := 3) (by norm_num) (by norm_num)
    hx.1 (coe_lt_piPQ_of_lt hx.2)).1
  rw [← sinPQ_three_halves_three_cube_trans hx, ← rpow_natCast (sinPQ (3 / 2) 3 x) 3,
    show ((3 : ℕ) : ℝ) = (3 / 2 : ℝ) * 2 by norm_num, rpow_mul hS0, rpow_two,
    sqrt_sq (rpow_nonneg hS0 _)]
/-- Rescaled multiple-angle relation for `sinPQ (6 / 5) 3 (2 * x)` on
`[0, piPQFinite (6 / 5) 3 / 4)`. -/
theorem sinPQ_six_fifths_three_conc {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite (6 / 5) 3 / 4)) :
    let y : ℝ := x / (2 : ℝ) ^ (2 / 3 : ℝ)
    sinPQ (6 / 5) 3 (2 * x) =
      (2 : ℝ) ^ (2 / 3 : ℝ) * sinPQ (3 / 2) 3 (2 * y) /
        (1 + sinPQ (3 / 2) 3 (2 * y) ^ 3) ^ (2 / 3 : ℝ) := by
  intro y; have h23_pos : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := rpow_pos_of_pos two_pos _
  have h := sinPQ_six_fifths_three_two_rpow_mul (x := 2 * y)
    ⟨mul_nonneg zero_le_two (div_nonneg hx.1 h23_pos.le), by
      dsimp only [y]; rw [mul_div_assoc', div_lt_iff₀' h23_pos]
      linarith [hx.2, piPQFinite_six_fifths_three_eq]⟩
  rwa [show (2 : ℝ) ^ (2 / 3 : ℝ) * (2 * y) = 2 * x by dsimp only [y]; field_simp [h23_pos.ne']]
    at h
private lemma six_fifths_three_cos_powers {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite (6 / 5) 3 / 2)) :
    let c := cosPQ (6 / 5) 3 x; let u := c ^ (3 / 5 : ℝ)
    0 < c ∧ 0 < u ∧ u ≤ 1 ∧ c ^ (1 / 5 : ℝ) = u ^ (1 / 3 : ℝ) ∧
      c ^ (6 / 5 : ℝ) = u ^ 2 ∧ c ^ (12 / 5 : ℝ) = u ^ 4 ∧
      0 < 1 + 24 * u + 18 * u ^ 2 - 27 * u ^ 4 := by
  intro c u
  have hc_pos : 0 < c := cosPQ_pos_of_abs_lt (by norm_num) (by norm_num) (abs_lt_piPQ_of_Ico hx)
  have hu_pos : 0 < u := rpow_pos_of_pos hc_pos _
  have hu_le : u ≤ 1 := rpow_le_one hc_pos.le
    (abs_le.mp (abs_cosPQ_le_one (by norm_num) (by norm_num) x)).2 (by norm_num)
  refine ⟨hc_pos, hu_pos, hu_le,
    by dsimp only [u]; rw [← rpow_mul hc_pos.le]; norm_num,
    by dsimp only [u]; rw [← rpow_natCast _ 2, ← rpow_mul hc_pos.le]; norm_num,
    by dsimp only [u]; rw [← rpow_natCast _ 4, ← rpow_mul hc_pos.le]; norm_num, ?_⟩
  linarith [mul_nonneg (by positivity : 0 ≤ 9 * u) (sub_nonneg.mpr hu_le),
    mul_nonneg (by positivity : 0 ≤ 27 * u ^ 2) (by nlinarith : 0 ≤ 1 - u ^ 2)]
/-- Evaluation of `sinPQ (3 / 2) 3 (2 * y)` in terms of `cosPQ (6 / 5) 3 x` via Dixon's formula. -/
theorem sinPQ_three_halves_three_two_mul_of_cosPQ_six_fifths_three {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite (6 / 5) 3 / 4)) :
    let y : ℝ := x / (2 : ℝ) ^ (2 / 3 : ℝ); let c : ℝ := cosPQ (6 / 5) 3 x
    sinPQ (3 / 2) 3 (2 * y) =
      (1 + 3 * c ^ (3 / 5 : ℝ)) * (1 - c ^ (3 / 5 : ℝ)) ^ (1 / 3 : ℝ) /
        ((2 : ℝ) ^ (4 / 3 : ℝ) * c ^ (1 / 5 : ℝ)) := by
  intro y c; have hpi65 : 0 < piPQFinite (6 / 5) 3 := piPQFinite_pos (by norm_num) (by norm_num)
  have hpi33 : 0 < piPQFinite (3 / 2) 3 := piPQFinite_pos (by norm_num) (by norm_num)
  have h23_pos : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := rpow_pos_of_pos two_pos _
  have hy0 : 0 ≤ y := div_nonneg hx.1 h23_pos.le
  have hy4 : y < piPQFinite (3 / 2) 3 / 4 := by
    dsimp only [y]; rw [div_lt_iff₀' h23_pos]; linarith [hx.2, piPQFinite_six_fifths_three_eq]
  obtain ⟨_, hu_pos, hu_le, hu_rpow, _, _, _⟩ :=
    six_fifths_three_cos_powers ⟨hx.1, by linarith [hx.2]⟩
  set u : ℝ := c ^ (3 / 5 : ℝ); have h1u_pos : 0 < 1 + u := by linarith
  have hS0 := (sinPQ_mem_Ico_of_mem_halfPeriod (p := 3 / 2) (q := 3) (by norm_num) (by norm_num)
    hy0 (coe_lt_piPQ_of_lt (by linarith))).1
  have hS3 : sinPQ (3 / 2) 3 y ^ 3 = (1 - u) / (1 + u) := by
    have h := sinPQ_three_halves_three_cube_trans ⟨hy0, by linarith⟩
    rwa [show (2 : ℝ) ^ (2 / 3 : ℝ) * y = x by dsimp only [y]; field_simp [h23_pos.ne']] at h
  have hS_eq : sinPQ (3 / 2) 3 y = (1 - u) ^ (1 / 3 : ℝ) / (1 + u) ^ (1 / 3 : ℝ) := by
    rw [← div_rpow (by linarith) h1u_pos.le, ← hS3, ← rpow_natCast (sinPQ (3 / 2) 3 y) 3,
      ← rpow_mul hS0, show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, rpow_one]
  rw [GeneralizedTrig.sinPQ_three_halves_three_two_mul_coxForm hy0 hy4,
    show 1 - sinPQ (3 / 2) 3 y ^ 3 = 2 * u / (1 + u) by rw [hS3]; field_simp [h1u_pos.ne']; ring,
    show 1 + sinPQ (3 / 2) 3 y ^ 3 = 2 / (1 + u) by rw [hS3]; field_simp [h1u_pos.ne']; ring,
    show 2 - sinPQ (3 / 2) 3 y ^ 3 = (1 + 3 * u) / (1 + u) by
      rw [hS3]; field_simp [h1u_pos.ne']; ring,
    hS_eq, div_rpow (by positivity) h1u_pos.le, mul_rpow zero_le_two hu_pos.le, hu_rpow,
    show (2 : ℝ) ^ (4 / 3 : ℝ) = (2 : ℝ) ^ (1 / 3 : ℝ) * 2 by
      rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, rpow_add two_pos, rpow_one]]
  field_simp [h1u_pos.ne', (rpow_pos_of_pos h1u_pos _).ne', (rpow_pos_of_pos hu_pos _).ne',
    (rpow_pos_of_pos two_pos _).ne']
/-- Double-angle formula for `sinPQ (6 / 5) 3 (2 * x)` on `[0, piPQFinite (6 / 5) 3 / 4)`. -/
theorem sinPQ_six_fifths_three_two_mul {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite (6 / 5) 3 / 4)) :
    sinPQ (6 / 5) 3 (2 * x) =
      4 * cosPQ (6 / 5) 3 x ^ (1 / 5 : ℝ) * (1 + 3 * cosPQ (6 / 5) 3 x ^ (3 / 5 : ℝ)) *
          (1 - cosPQ (6 / 5) 3 x ^ (3 / 5 : ℝ)) ^ (1 / 3 : ℝ) /
        (1 + 24 * cosPQ (6 / 5) 3 x ^ (3 / 5 : ℝ) + 18 * cosPQ (6 / 5) 3 x ^ (6 / 5 : ℝ) -
          27 * cosPQ (6 / 5) 3 x ^ (12 / 5 : ℝ)) ^ (2 / 3 : ℝ) := by
  have hpi : 0 < piPQFinite (6 / 5) 3 := piPQFinite_pos (by norm_num) (by norm_num)
  have hconc := sinPQ_six_fifths_three_conc hx
  have hS2y := sinPQ_three_halves_three_two_mul_of_cosPQ_six_fifths_three hx
  dsimp only at hconc hS2y
  obtain ⟨_, hu_pos, hu_le, hu_rpow, hu_pow2, hu_pow4, hden_pos⟩ :=
    six_fifths_three_cos_powers ⟨hx.1, by linarith [hx.2]⟩
  set u : ℝ := cosPQ (6 / 5) 3 x ^ (3 / 5 : ℝ); rw [hu_rpow] at hS2y
  have h1S2y : 1 + sinPQ (3 / 2) 3 (2 * (x / (2 : ℝ) ^ (2 / 3 : ℝ))) ^ 3 =
      (1 + 24 * u + 18 * u ^ 2 - 27 * u ^ 4) / (16 * u) := by
    rw [hS2y, div_pow, mul_pow, mul_pow, rpow_inv_three_cube (by linarith),
      rpow_inv_three_cube hu_pos.le, show ((2 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 = 16 by
        rw [← rpow_natCast _ 3, ← rpow_mul zero_le_two]; norm_num]
    field_simp [hu_pos.ne']; ring
  have h16u : (16 * u) ^ (2 / 3 : ℝ) =
      4 * (2 : ℝ) ^ (2 / 3 : ℝ) * (u ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [mul_rpow (by norm_num) hu_pos.le,
      show (16 : ℝ) ^ (2 / 3 : ℝ) = 4 * (2 : ℝ) ^ (2 / 3 : ℝ) by
        rw [show (16 : ℝ) = 8 * 2 by norm_num, mul_rpow (by norm_num) zero_le_two,
          show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← rpow_mul zero_le_two]; norm_num,
      ← rpow_natCast _ 2, ← rpow_mul hu_pos.le]; norm_num
  rw [hconc, h1S2y, hS2y, div_rpow hden_pos.le (by positivity), h16u,
    show (2 : ℝ) ^ (4 / 3 : ℝ) = ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 2 by
      rw [← rpow_natCast _ 2, ← rpow_mul zero_le_two]; norm_num,
    hu_pow2, hu_pow4, hu_rpow]
  field_simp [(rpow_pos_of_pos two_pos (2 / 3 : ℝ)).ne', (rpow_pos_of_pos hu_pos (1 / 3 : ℝ)).ne',
    (rpow_pos_of_pos hden_pos (2 / 3 : ℝ)).ne']
/-- Left-hand limit `sinPQ (6 / 5) 3 (2 * x) → 1` as `x → (piPQFinite (6 / 5) 3 / 4)⁻`. -/
theorem tendsto_sinPQ_six_fifths_three_two_mul :
    Tendsto (fun x ↦ sinPQ (6 / 5) 3 (2 * x)) (𝓝[<] (piPQFinite (6 / 5) 3 / 4)) (𝓝 1) :=
  tendsto_sinPQ_two_mul_quarter (6 / 5) 3 (by norm_num) (by norm_num)
/-- Quarter-period evaluation `cosPQ (6 / 5) 3 (piPQFinite (6 / 5) 3 / 4) = 1 / 3 ^ (5 / 3)`
deduced from the left-hand limit `x → (piPQFinite (6 / 5) 3 / 4)⁻`. -/
theorem cosPQ_six_fifths_three_piPQFinite_quarter :
    cosPQ (6 / 5) 3 (piPQFinite (6 / 5) 3 / 4) = 1 / (3 : ℝ) ^ (5 / 3 : ℝ) := by
  have hpi : 0 < piPQFinite (6 / 5) 3 := piPQFinite_pos (by norm_num) (by norm_num)
  set q4 : ℝ := piPQFinite (6 / 5) 3 / 4; have hq4_pos : 0 < q4 := by dsimp only [q4]; positivity
  obtain ⟨hc_pos, hu_pos, hu_le, hu_rpow, hu_pow2, hu_pow4, hP_pos⟩ :=
    six_fifths_three_cos_powers (x := q4) ⟨hq4_pos.le, by dsimp only [q4]; linarith⟩
  set c : ℝ := cosPQ (6 / 5) 3 q4; set u : ℝ := c ^ (3 / 5 : ℝ)
  set P : ℝ := 1 + 24 * u + 18 * u ^ 2 - 27 * u ^ 4
  have hden_pos : 0 < 1 + 24 * u + 18 * c ^ (6 / 5 : ℝ) - 27 * c ^ (12 / 5 : ℝ) := by
    rwa [hu_pow2, hu_pow4]
  let rhs (x : ℝ) : ℝ := 4 * cosPQ (6 / 5) 3 x ^ (1 / 5 : ℝ) *
    (1 + 3 * cosPQ (6 / 5) 3 x ^ (3 / 5 : ℝ)) *
    (1 - cosPQ (6 / 5) 3 x ^ (3 / 5 : ℝ)) ^ (1 / 3 : ℝ) /
    (1 + 24 * cosPQ (6 / 5) 3 x ^ (3 / 5 : ℝ) + 18 * cosPQ (6 / 5) 3 x ^ (6 / 5 : ℝ) -
      27 * cosPQ (6 / 5) 3 x ^ (12 / 5 : ℝ)) ^ (2 / 3 : ℝ)
  have hcos_cont := continuous_cosPQ (p := 6 / 5) (q := 3) (by norm_num) (by norm_num)
  have hrhs_c : ContinuousAt rhs q4 := by dsimp only [rhs]; fun_prop (disch := positivity)
  have heq_ev : ∀ᶠ x in 𝓝[<] q4, sinPQ (6 / 5) 3 (2 * x) = rhs x := by
    filter_upwards [Ioo_mem_nhdsLT hq4_pos] with x hx
    exact sinPQ_six_fifths_three_two_mul ⟨hx.1.le, hx.2⟩
  have hrhs_eq1 : rhs q4 = 1 := tendsto_nhds_unique
    ((hrhs_c.tendsto.mono_left nhdsWithin_le_nhds).congr' (EventuallyEq.symm heq_ev))
    tendsto_sinPQ_six_fifths_three_two_mul
  rw [show rhs q4 = 4 * u ^ (1 / 3 : ℝ) * (1 + 3 * u) * (1 - u) ^ (1 / 3 : ℝ) / P ^ (2 / 3 : ℝ) by
    dsimp only [rhs, P, u, c]; rw [← hu_rpow, hu_pow2, hu_pow4]] at hrhs_eq1
  have hcube := congrArg (· ^ 3) ((div_eq_one_iff_eq (rpow_pos_of_pos hP_pos _).ne').mp hrhs_eq1)
  rw [mul_pow, mul_pow, mul_pow, rpow_inv_three_cube hu_pos.le,
    rpow_inv_three_cube (sub_nonneg.mpr hu_le), show (P ^ (2 / 3 : ℝ)) ^ 3 = P ^ 2 by
      rw [← rpow_natCast, ← rpow_mul hP_pos.le,
        show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]] at hcube
  dsimp only [P] at hcube
  have hu_val : u = 1 / 3 := by
    have hsq0 : ((1 - 3 * u) ^ 3 * (1 + u)) ^ 2 = 0 := by linarith
    linarith [eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp (eq_zero_of_pow_eq_zero hsq0)).resolve_right (by linarith))]
  rw [show c = u ^ (5 / 3 : ℝ) by
    dsimp only [u]; rw [← rpow_mul hc_pos.le, show (3 / 5 : ℝ) * (5 / 3) = 1 by norm_num, rpow_one],
    hu_val, one_div, inv_rpow zero_le_three, one_div]

/-! ### Dixon's `(3 / 2, 3)` formulas and denominator misprint counterexample -/

/-- Dixon's addition formula for `sinPQ (3 / 2) 3 (u + v)` when `u ≠ v`. -/
theorem sinPQ_three_halves_three_add {u v : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2))
    (hv : v ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2))
    (huv : u + v < piPQFinite (3 / 2) 3 / 2) (hne : u ≠ v) :
    sinPQ (3 / 2) 3 (u + v) =
      (sinPQ (3 / 2) 3 u ^ 2 * cosPQ (3 / 2) 3 v ^ (1 / 2 : ℝ) -
        cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) * sinPQ (3 / 2) 3 v ^ 2) /
      (sinPQ (3 / 2) 3 u * cosPQ (3 / 2) 3 v - cosPQ (3 / 2) 3 u * sinPQ (3 / 2) 3 v) :=
  GeneralizedTrig.sinPQ_three_halves_three_add hu hv huv hne

/-- Dixon's addition formula for `cosPQ (3 / 2) 3 (u + v) ^ (1 / 2 : ℝ)` when `u ≠ v`. -/
theorem cosPQ_three_halves_three_rpow_half_add {u v : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2))
    (hv : v ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2))
    (huv : u + v < piPQFinite (3 / 2) 3 / 2) (hne : u ≠ v) :
    cosPQ (3 / 2) 3 (u + v) ^ (1 / 2 : ℝ) =
      (sinPQ (3 / 2) 3 u * cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) -
        cosPQ (3 / 2) 3 v ^ (1 / 2 : ℝ) * sinPQ (3 / 2) 3 v) /
      (sinPQ (3 / 2) 3 u * cosPQ (3 / 2) 3 v - cosPQ (3 / 2) 3 u * sinPQ (3 / 2) 3 v) :=
  GeneralizedTrig.cosPQ_three_halves_three_rpow_half_add hu hv huv hne

/-- Dixon's double-angle formula for `sinPQ (3 / 2) 3 (2 * u)`. -/
theorem sinPQ_three_halves_three_two_mul {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 4)) :
    sinPQ (3 / 2) 3 (2 * u) =
      sinPQ (3 / 2) 3 u * (1 + cosPQ (3 / 2) 3 u ^ (3 / 2 : ℝ)) /
        (cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) * (1 + sinPQ (3 / 2) 3 u ^ 3)) :=
  GeneralizedTrig.sinPQ_three_halves_three_two_mul hu.1 hu.2

/-- Repaired Dixon double-angle formula for `cosPQ (3 / 2) 3 (2 * u) ^ (1 / 2 : ℝ)` with
`cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ)` in the denominator. -/
theorem cosPQ_three_halves_three_rpow_half_two_mul {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 4)) :
    cosPQ (3 / 2) 3 (2 * u) ^ (1 / 2 : ℝ) =
      (cosPQ (3 / 2) 3 u ^ (3 / 2 : ℝ) - sinPQ (3 / 2) 3 u ^ 3) /
        (cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) * (1 + sinPQ (3 / 2) 3 u ^ 3)) :=
  GeneralizedTrig.cosPQ_three_halves_three_rpow_half_two_mul hu.1 hu.2

/-- On `Ioo 0 (piPQFinite (3 / 2) 3 / 4)`, the printed denominator factor
`cosPQ (3 / 2) 3 u ^ (3 / 2 : ℝ)` strictly overestimates `cosPQ (3 / 2) 3 (2 * u) ^ (1 / 2 : ℝ)`. -/
theorem dixon_double_angle_printed_cos_ne {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (piPQFinite (3 / 2) 3 / 4)) :
    cosPQ (3 / 2) 3 (2 * u) ^ (1 / 2 : ℝ) ≠
      (cosPQ (3 / 2) 3 u ^ (3 / 2 : ℝ) - sinPQ (3 / 2) 3 u ^ 3) /
        (cosPQ (3 / 2) 3 u ^ (3 / 2 : ℝ) * (1 + sinPQ (3 / 2) 3 u ^ 3)) := by
  have hpi : 0 < piPQFinite (3 / 2) 3 := piPQFinite_pos (by norm_num) (by norm_num)
  have hu_half : u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2) := ⟨hu.1.le, by linarith [hu.2]⟩
  set S : ℝ := sinPQ (3 / 2) 3 u; set C : ℝ := cosPQ (3 / 2) 3 u
  have hS_pos : 0 < S := sinPQ_pos_of_mem_halfPeriod (p := 3 / 2) (q := 3)
    (by norm_num) (by norm_num) hu.1 (coe_lt_piPQ_of_lt hu_half.2)
  have hC_pos : 0 < C :=
    cosPQ_pos_of_abs_lt (by norm_num) (by norm_num) (abs_lt_piPQ_of_Ico hu_half)
  have hcub := GeneralizedTrig.sinPQ_three_halves_three_rpow_add_cosPQ_rpow hu_half
  have hhalf := sinPQ_conjExponent_rpow_lt_half (q := 3) (by norm_num) hu.1.le
    (by rw [show conjExponent (3 : ℝ) = 3 / 2 by rw [conjExponent]; norm_num]; exact hu.2)
  rw [show conjExponent (3 : ℝ) = 3 / 2 by rw [conjExponent]; norm_num,
    rpow_three_eq_pow_three] at hhalf
  have hC_lt1 : C < 1 := by
    by_contra! hle
    linarith [one_le_rpow hle (by norm_num : (0 : ℝ) ≤ 3 / 2), hcub, pow_pos hS_pos 3]
  have hC_rpow_lt : C ^ (3 / 2 : ℝ) < C ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, rpow_add hC_pos, rpow_one]
    exact mul_lt_of_lt_one_right (rpow_pos_of_pos hC_pos _) hC_lt1
  have h1S_pos : 0 < 1 + S ^ 3 := by positivity
  have hlt := div_lt_div_of_pos_left (by linarith [hhalf.1, hhalf.2] : 0 < C ^ (3 / 2 : ℝ) - S ^ 3)
    (mul_pos (rpow_pos_of_pos hC_pos _) h1S_pos) (mul_lt_mul_of_pos_right hC_rpow_lt h1S_pos)
  rw [← cosPQ_three_halves_three_rpow_half_two_mul ⟨hu.1.le, hu.2⟩] at hlt; exact hlt.ne

/-- Concrete witness at `u = piPQFinite (3 / 2) 3 / 8` disproving the printed exponent `3 / 2` in
the denominator of the Dixon cosine double-angle formula. -/
theorem dixon_double_angle_printed_cos_counterexample :
    let u : ℝ := piPQFinite (3 / 2) 3 / 8
    cosPQ (3 / 2) 3 (2 * u) ^ (1 / 2 : ℝ) ≠
      (cosPQ (3 / 2) 3 u ^ (3 / 2 : ℝ) - sinPQ (3 / 2) 3 u ^ 3) /
        (cosPQ (3 / 2) 3 u ^ (3 / 2 : ℝ) * (1 + sinPQ (3 / 2) 3 u ^ 3)) := by
  have := piPQFinite_pos (p := 3 / 2) (q := 3) (by norm_num) (by norm_num)
  exact dixon_double_angle_printed_cos_ne ⟨by linarith, by linarith⟩

/-! ### Cox–Shurman `(2, 3)` formulas, symmetry remark, and `x = 0` boundary counterexample -/

/-- Symmetric Cox–Shurman addition formula for `sinPQ 2 3 (x + y)` on `[0, piPQFinite 2 3)`. -/
theorem sinPQ_two_three_add_sym {x y : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 3)) (hy : y ∈ Ico (0 : ℝ) (piPQFinite 2 3))
    (hxy : x + y < piPQFinite 2 3) (hne : x ≠ y) :
    sinPQ 2 3 (x + y) =
      2 * (sinPQ 2 3 x - sinPQ 2 3 y) *
          (sinPQ 2 3 x ^ 2 * (1 + cosPQ 2 3 y) - sinPQ 2 3 y ^ 2 * (1 + cosPQ 2 3 x)) /
        (sinPQ 2 3 x * (1 + cosPQ 2 3 y) - sinPQ 2 3 y * (1 + cosPQ 2 3 x)) ^ 2 :=
  GeneralizedTrig.sinPQ_two_three_add_sym hx hy hxy hne

/-- Repaired nonsymmetric Cox–Shurman addition formula (`0 < x`) for `sinPQ 2 3 (x + y)`. -/
theorem sinPQ_two_three_add {x y : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 3)) (hy : y ∈ Ico (0 : ℝ) (piPQFinite 2 3))
    (hx0 : 0 < x) (hxy : x + y < piPQFinite 2 3) (hne : x ≠ y) :
    sinPQ 2 3 (x + y) =
      2 * (sinPQ 2 3 x - sinPQ 2 3 y) *
          ((1 - cosPQ 2 3 x) * (1 + cosPQ 2 3 y) - sinPQ 2 3 x * sinPQ 2 3 y ^ 2) /
        ((1 - cosPQ 2 3 x) * (1 + cosPQ 2 3 y) ^ 2 -
          2 * sinPQ 2 3 x ^ 2 * sinPQ 2 3 y * (1 + cosPQ 2 3 y) +
          sinPQ 2 3 x * sinPQ 2 3 y ^ 2 * (1 + cosPQ 2 3 x)) :=
  GeneralizedTrig.sinPQ_two_three_add hx hy hx0 hxy hne

private lemma cox_shurman_ratio_eq_sym {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) (piPQFinite 2 3)) :
    let s := sinPQ 2 3; let c := cosPQ 2 3
    2 * (s a - s b) * ((1 - c a) * (1 + c b) - s a * s b ^ 2) /
        ((1 - c a) * (1 + c b) ^ 2 - 2 * s a ^ 2 * s b * (1 + c b) +
          s a * s b ^ 2 * (1 + c a)) =
      2 * (s a - s b) * (s a ^ 2 * (1 + c b) - s b ^ 2 * (1 + c a)) /
        (s a * (1 + c b) - s b * (1 + c a)) ^ 2 := by
  intro s c
  set num := 2 * (s a - s b) * ((1 - c a) * (1 + c b) - s a * s b ^ 2)
  set den := (1 - c a) * (1 + c b) ^ 2 - 2 * s a ^ 2 * s b * (1 + c b) + s a * s b ^ 2 * (1 + c a)
  have hsa : 0 < s a := sinPQ_pos_of_mem_Ioo one_lt_two (by norm_num) ha
  have hpyth : s a ^ 3 + c a ^ 2 = 1 := sinPQ_two_three_cube_add_cosPQ_sq ⟨ha.1.le, ha.2⟩
  have h1ca : 0 < 1 + c a := by nlinarith [pow_pos hsa 3]
  have hnum_sym : num * (1 + c a) =
      s a * (2 * (s a - s b) * (s a ^ 2 * (1 + c b) - s b ^ 2 * (1 + c a))) := by
    dsimp only [num]; linear_combination 2 * (s a - s b) * (1 + c b) * (-hpyth)
  have hden_sym : den * (1 + c a) = s a * (s a * (1 + c b) - s b * (1 + c a)) ^ 2 := by
    dsimp only [den]; linear_combination (1 + c b) ^ 2 * (-hpyth)
  rcases eq_or_ne den 0 with h0 | hne_d
  · have hsq0 : (s a * (1 + c b) - s b * (1 + c a)) ^ 2 = 0 :=
      (mul_eq_zero.mp (by rw [← hden_sym, h0, zero_mul])).resolve_left hsa.ne'
    rw [h0, hsq0, div_zero, div_zero]
  · have hne_s : (s a * (1 + c b) - s b * (1 + c a)) ^ 2 ≠ 0 := fun h0 ↦
      hne_d (mul_right_cancel₀ h1ca.ne' (by rw [hden_sym, h0, mul_zero, zero_mul]))
    rw [div_eq_div_iff hne_d hne_s]
    refine mul_right_cancel₀ h1ca.ne' (mul_right_cancel₀ hsa.ne' ?_)
    linear_combination (s a * (1 + c b) - s b * (1 + c a)) ^ 2 * s a * hnum_sym -
      2 * (s a - s b) * (s a ^ 2 * (1 + c b) - s b ^ 2 * (1 + c a)) * s a * hden_sym

/-- Symmetry of the Cox–Shurman addition right-hand side on `Ioo 0 (piPQFinite 2 3)`. -/
theorem cox_shurman_add_mul_symmetry {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (piPQFinite 2 3)) (hy : y ∈ Ioo (0 : ℝ) (piPQFinite 2 3)) :
    let s := sinPQ 2 3; let c := cosPQ 2 3
    let rhs (a b : ℝ) :=
      2 * (s a - s b) * ((1 - c a) * (1 + c b) - s a * s b ^ 2) /
        ((1 - c a) * (1 + c b) ^ 2 - 2 * s a ^ 2 * s b * (1 + c b) + s a * s b ^ 2 * (1 + c a))
    rhs x y = rhs y x ∧
      rhs x y = 2 * (s x - s y) * (s x ^ 2 * (1 + c y) - s y ^ 2 * (1 + c x)) /
        (s x * (1 + c y) - s y * (1 + c x)) ^ 2 := by
  intro s c rhs
  have h1 := cox_shurman_ratio_eq_sym (b := y) hx; have h2 := cox_shurman_ratio_eq_sym (b := x) hy
  have hswap : 2 * (s y - s x) * (s y ^ 2 * (1 + c x) - s x ^ 2 * (1 + c y)) /
        (s y * (1 + c x) - s x * (1 + c y)) ^ 2 =
      2 * (s x - s y) * (s x ^ 2 * (1 + c y) - s y ^ 2 * (1 + c x)) /
        (s x * (1 + c y) - s y * (1 + c x)) ^ 2 := by congr 1 <;> ring
  exact ⟨by dsimp only [rhs]; rw [h1, h2, hswap], h1⟩

/-- Cox–Shurman double-angle formula for `sinPQ 2 3 (2 * x)` on `[0, piPQFinite 2 3 / 2)`. -/
theorem sinPQ_two_three_two_mul {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 3 / 2)) :
    sinPQ 2 3 (2 * x) =
      4 * sinPQ 2 3 x * cosPQ 2 3 x * (3 + cosPQ 2 3 x) ^ 3 /
        ((1 + cosPQ 2 3 x) * (8 + sinPQ 2 3 x ^ 3) ^ 2) :=
  GeneralizedTrig.sinPQ_two_three_two_mul hx

/-- At `x = 0` and any `y ∈ Ioo 0 (piPQFinite 2 3)`, both printed numerator and denominator of the
nonsymmetric `(2, 3)` addition formula vanish (`0 / 0 = 0 ≠ sinPQ 2 3 (0 + y)`). -/
theorem cox_shurman_printed_add_zero_indeterminate {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) (piPQFinite 2 3)) :
    let sx := sinPQ 2 3 0; let cx := cosPQ 2 3 0; let sy := sinPQ 2 3 y; let cy := cosPQ 2 3 y
    (2 * (sx - sy) * ((1 - cx) * (1 + cy) - sx * sy ^ 2) = 0 ∧
      (1 - cx) * (1 + cy) ^ 2 - 2 * sx ^ 2 * sy * (1 + cy) + sx * sy ^ 2 * (1 + cx) = 0) ∧
      2 * (sx - sy) * ((1 - cx) * (1 + cy) - sx * sy ^ 2) /
          ((1 - cx) * (1 + cy) ^ 2 - 2 * sx ^ 2 * sy * (1 + cy) + sx * sy ^ 2 * (1 + cx)) ≠
        sinPQ 2 3 (0 + y) := by
  intro sx cx sy cy
  have hs0 := sinPQ_zero zero_lt_two (by norm_num : (0 : ℝ) < 3)
  have hc0 := cosPQ_zero zero_lt_two (by norm_num : (0 : ℝ) < 3)
  have hnum : 2 * (sx - sy) * ((1 - cx) * (1 + cy) - sx * sy ^ 2) = 0 := by simp [sx, cx, hs0, hc0]
  have hden : (1 - cx) * (1 + cy) ^ 2 - 2 * sx ^ 2 * sy * (1 + cy) + sx * sy ^ 2 * (1 + cx) = 0 :=
    by simp [sx, cx, hs0, hc0]
  exact ⟨⟨hnum, hden⟩, by rw [hnum, hden, div_zero, zero_add]; exact
    (sinPQ_pos_of_mem_Ioo one_lt_two (by norm_num) hy).ne⟩

/-- Concrete witness at `x = 0`, `y = piPQFinite 2 3 / 2` for the `0 / 0` boundary breakdown. -/
theorem cox_shurman_printed_add_zero_counterexample :
    let y : ℝ := piPQFinite 2 3 / 2
    let sx := sinPQ 2 3 0; let cx := cosPQ 2 3 0; let sy := sinPQ 2 3 y; let cy := cosPQ 2 3 y
    (2 * (sx - sy) * ((1 - cx) * (1 + cy) - sx * sy ^ 2) = 0 ∧
      (1 - cx) * (1 + cy) ^ 2 - 2 * sx ^ 2 * sy * (1 + cy) + sx * sy ^ 2 * (1 + cx) = 0) ∧
      2 * (sx - sy) * ((1 - cx) * (1 + cy) - sx * sy ^ 2) /
          ((1 - cx) * (1 + cy) ^ 2 - 2 * sx ^ 2 * sy * (1 + cy) + sx * sy ^ 2 * (1 + cx)) ≠
        sinPQ 2 3 (0 + y) := by
  have := piPQFinite_pos (p := 2) (q := 3) one_lt_two (by norm_num)
  exact cox_shurman_printed_add_zero_indeterminate ⟨by linarith, by linarith⟩

/-! ### Conjugated `(3 / 2, 2)` double-angle formula and quarter-period evaluation -/

/-- Outer conjugation map $\Phi$ for the `(3 / 2, 2)` double-angle formula. -/
def threeHalvesTwoPhi (x : ℝ) : ℝ :=
  √(1 - ((2 - 2 * x ^ 2 + 2 * √(1 - x ^ 3)) / (2 + x ^ 2 + 2 * √(1 - x ^ 3))) ^ 3)

/-- Definitional unfolding of `threeHalvesTwoPhi`. -/
theorem threeHalvesTwoPhi_def (x : ℝ) : threeHalvesTwoPhi x =
    √(1 - ((2 - 2 * x ^ 2 + 2 * √(1 - x ^ 3)) / (2 + x ^ 2 + 2 * √(1 - x ^ 3))) ^ 3) := by rfl

/-- Inner duplication map $\Psi$ for the `(3 / 2, 2)` double-angle formula. -/
def threeHalvesTwoPsi (x : ℝ) : ℝ :=
  4 * x * √(1 - x ^ 3) * (3 + √(1 - x ^ 3)) ^ 3 / ((1 + √(1 - x ^ 3)) * (8 + x ^ 3) ^ 2)

/-- Definitional unfolding of `threeHalvesTwoPsi`. -/
theorem threeHalvesTwoPsi_def (x : ℝ) : threeHalvesTwoPsi x =
    4 * x * √(1 - x ^ 3) * (3 + √(1 - x ^ 3)) ^ 3 / ((1 + √(1 - x ^ 3)) * (8 + x ^ 3) ^ 2) := by rfl

/-- Inverse outer conjugation map $\Phi^{-1}$ for the `(3 / 2, 2)` double-angle formula. -/
def threeHalvesTwoPhiInv (x : ℝ) : ℝ :=
  (6 * x - 2 * (1 - (1 - x ^ 2) ^ (1 / 3 : ℝ)) ^ 2) / (2 + (1 - x ^ 2) ^ (1 / 3 : ℝ)) ^ 2

/-- Definitional unfolding of `threeHalvesTwoPhiInv`. -/
theorem threeHalvesTwoPhiInv_def (x : ℝ) : threeHalvesTwoPhiInv x =
    (6 * x - 2 * (1 - (1 - x ^ 2) ^ (1 / 3 : ℝ)) ^ 2) / (2 + (1 - x ^ 2) ^ (1 / 3 : ℝ)) ^ 2 := by
  rfl

/-- Value of `threeHalvesTwoPhi` at `0`. -/
@[simp] theorem threeHalvesTwoPhi_zero : threeHalvesTwoPhi 0 = 0 := by
  rw [threeHalvesTwoPhi_def]; norm_num

/-- Value of `threeHalvesTwoPhi` at `1`. -/
@[simp] theorem threeHalvesTwoPhi_one : threeHalvesTwoPhi 1 = 1 := by
  rw [threeHalvesTwoPhi_def]; norm_num

/-- Value of `threeHalvesTwoPsi` at `0`. -/
@[simp] theorem threeHalvesTwoPsi_zero : threeHalvesTwoPsi 0 = 0 := by
  rw [threeHalvesTwoPsi_def]; norm_num

/-- Value of `threeHalvesTwoPsi` at `1`. -/
@[simp] theorem threeHalvesTwoPsi_one : threeHalvesTwoPsi 1 = 0 := by
  rw [threeHalvesTwoPsi_def]; norm_num

/-- Value of `threeHalvesTwoPhiInv` at `0`. -/
@[simp] theorem threeHalvesTwoPhiInv_zero : threeHalvesTwoPhiInv 0 = 0 := by
  rw [threeHalvesTwoPhiInv_def]; norm_num

/-- Value of `threeHalvesTwoPhiInv` at `1`. -/
@[simp] theorem threeHalvesTwoPhiInv_one : threeHalvesTwoPhiInv 1 = 1 := by
  rw [threeHalvesTwoPhiInv_def, one_pow, sub_self, zero_rpow (by norm_num)]; norm_num

/-- Left-inverse identity `threeHalvesTwoPhiInv (threeHalvesTwoPhi x) = x` on `[0, 1]`. -/
theorem threeHalvesTwoPhiInv_threeHalvesTwoPhi {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    threeHalvesTwoPhiInv (threeHalvesTwoPhi x) = x := by
  have hx0 : 0 ≤ x := hx.1; set r : ℝ := √(1 - x ^ 3)
  have hx3 : x ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ hx0 hx.2 3
  have hr0 : 0 ≤ r := sqrt_nonneg _; have hr2 : r ^ 2 = 1 - x ^ 3 := sq_sqrt (by linarith)
  set D : ℝ := 2 + x ^ 2 + 2 * r; set N : ℝ := 2 - 2 * x ^ 2 + 2 * r; set u : ℝ := N / D
  have hD_pos : 0 < D := by dsimp only [D]; linarith [sq_nonneg x, hr0]
  have hD_ne : D ≠ 0 := hD_pos.ne'; have hx2_le : x ^ 2 ≤ 1 := by nlinarith [hx0, hx.2]
  have hu0 : 0 ≤ u := div_nonneg (by dsimp only [N]; linarith) hD_pos.le
  have h2u_eq : 2 + u = 6 * (1 + r) / D := by dsimp only [u, N]; field_simp [hD_ne]; dsimp [D]; ring
  have h1u_eq : 1 - u = 3 * x ^ 2 / D := by dsimp only [u, N]; field_simp [hD_ne]; dsimp [D]; ring
  have hsq_eq : (((2 + u) ^ 2 * x + 2 * (1 - u) ^ 2) / 6) ^ 2 = 1 - u ^ 3 := by
    rw [div_pow, show (6 : ℝ) ^ 2 = 36 by norm_num, div_eq_iff (by norm_num : (36 : ℝ) ≠ 0),
      h2u_eq, h1u_eq, show 1 - u ^ 3 = (D ^ 3 - N ^ 3) / D ^ 3 by dsimp only [u]; field_simp]
    field_simp [hD_ne]; dsimp only [D, N]; linear_combination 1296 * x ^ 2 * (1 + r) ^ 2 * hr2
  have hphi_eq : threeHalvesTwoPhi x = ((2 + u) ^ 2 * x + 2 * (1 - u) ^ 2) / 6 := by
    rw [threeHalvesTwoPhi_def]; change √(1 - u ^ 3) = _; rw [← hsq_eq, sqrt_sq (by positivity)]
  have hcbrt : (1 - threeHalvesTwoPhi x ^ 2) ^ (1 / 3 : ℝ) = u := by
    rw [hphi_eq, hsq_eq, show 1 - (1 - u ^ 3) = u ^ 3 by ring, ← rpow_natCast u 3, ← rpow_mul hu0,
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, rpow_one]
  rw [threeHalvesTwoPhiInv_def, hcbrt, hphi_eq]; field_simp [(by linarith : 0 < 2 + u).ne']; ring

private lemma piPQFinite_three_halves_two_eq :
    piPQFinite (3 / 2) 2 = 3 / 2 * piPQFinite 2 3 := by
  have h := mul_piPQFinite_eq_dual (p := 3 / 2) (q := 2) (by norm_num) (by norm_num)
  rw [show conjExponent (3 / 2 : ℝ) = 3 by rw [conjExponent]; norm_num,
    show conjExponent (2 : ℝ) = 2 by rw [conjExponent]; norm_num] at h; linarith

private lemma cosPQ_two_three_eq_sqrt {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (piPQFinite 2 3 / 2)) :
    cosPQ 2 3 z = √(1 - sinPQ 2 3 z ^ 3) := by
  have hpi : 0 < piPQFinite 2 3 := piPQFinite_pos one_lt_two (by norm_num)
  have hc0 : 0 ≤ cosPQ 2 3 z := (eq_or_lt_of_le hz.2).elim
    (fun h ↦ by rw [h, cosPQ_piPQFinite_div_two one_lt_two (by norm_num)])
    (fun h ↦ (cosPQ_pos_of_abs_lt zero_lt_two (by norm_num) (abs_lt_piPQ_of_Ico ⟨hz.1, h⟩)).le)
  rw [show 1 - sinPQ 2 3 z ^ 3 = cosPQ 2 3 z ^ 2 by
    linarith [sinPQ_two_three_cube_add_cosPQ_sq ⟨hz.1, by linarith [hz.2]⟩], sqrt_sq hc0]

private lemma sinPQ_three_halves_two_eq_cosPQ_two_three {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (piPQFinite (3 / 2) 2 / 2)) :
    sinPQ (3 / 2) 2 t = cosPQ 2 3 (piPQFinite 2 3 / 2 - 2 * t / 3) := by
  have hpi23 : 0 < piPQFinite 2 3 := piPQFinite_pos one_lt_two (by norm_num)
  have hT : 0 < piPQFinite (3 / 2) 2 / 2 := half_pos (piPQFinite_pos (by norm_num) two_pos)
  have h := sinPQ_piPQFinite_div_two_mul_eq_cosPQ_rpow (p := 3 / 2) (q := 2)
    (z := t / (piPQFinite (3 / 2) 2 / 2)) (by norm_num) (by norm_num)
    ⟨div_nonneg ht.1 hT.le, (div_le_iff₀ hT).mpr (by linarith [ht.2])⟩
  rwa [show conjExponent (2 : ℝ) = 2 by rw [conjExponent]; norm_num,
    show conjExponent (3 / 2 : ℝ) = 3 by rw [conjExponent]; norm_num,
    show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, mul_div_cancel₀ _ hT.ne',
    show piPQFinite 2 3 / 2 * (1 - t / (piPQFinite (3 / 2) 2 / 2)) =
      piPQFinite 2 3 / 2 - 2 * t / 3 by
        rw [piPQFinite_three_halves_two_eq]; field_simp [hpi23.ne']] at h

/-- Outer conjugation relation `sinPQ (3 / 2) 2 (2 * x) = threeHalvesTwoPhi (sinPQ 2 3 (4 * x / 3))`
on `[0, piPQFinite (3 / 2) 2 / 4)`. -/
theorem sinPQ_three_halves_two_eq_phi {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 2 / 4)) :
    sinPQ (3 / 2) 2 (2 * x) = threeHalvesTwoPhi (sinPQ 2 3 (4 * x / 3)) := by
  have hpi23 : 0 < piPQFinite 2 3 := piPQFinite_pos one_lt_two (by norm_num)
  have hsin_ref := sinPQ_three_halves_two_eq_cosPQ_two_three (t := 2 * x)
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [show 2 * (2 * x) / 3 = 4 * x / 3 by ring] at hsin_ref
  have hx_bound : 4 * x / 3 < piPQFinite 2 3 / 2 :=
    by linarith [hx.2, piPQFinite_three_halves_two_eq]
  set w : ℝ := piPQFinite 2 3 / 2 - 4 * x / 3
  have hcos_eq := cosPQ_two_three_eq_sqrt (z := w)
    ⟨by dsimp only [w]; linarith, by dsimp only [w]; linarith [hx.1]⟩
  have hsin_w : sinPQ 2 3 w = sinPQ 2 3 (piPQFinite 2 3 / 2 + 4 * x / 3) := by
    have h := sinPQ_piPQFinite_sub (p := 2) (q := 3) one_lt_two (by norm_num)
      (piPQFinite 2 3 / 2 + 4 * x / 3)
    rwa [show piPQFinite 2 3 - (piPQFinite 2 3 / 2 + 4 * x / 3) = w by dsimp only [w]; ring] at h
  have hadd := sinPQ_two_three_add (x := piPQFinite 2 3 / 2) (y := 4 * x / 3)
    ⟨by positivity, by linarith⟩ ⟨by linarith [hx.1], by linarith⟩ (half_pos hpi23)
    (by linarith) (by linarith)
  rw [sinPQ_piPQFinite_div_two one_lt_two (by norm_num),
    cosPQ_piPQFinite_div_two one_lt_two (by norm_num),
    cosPQ_two_three_eq_sqrt ⟨by linarith [hx.1], hx_bound.le⟩] at hadd
  set g : ℝ := sinPQ 2 3 (4 * x / 3); set sg : ℝ := √(1 - g ^ 3)
  have hg_mem := sinPQ_mem_Ico_of_mem_halfPeriod (p := 2) (q := 3) (x := 4 * x / 3)
    zero_lt_two (by norm_num) (by linarith [hx.1]) (coe_lt_piPQ_of_lt hx_bound)
  have h1g3_pos : 0 < 1 - g ^ 3 :=
    sub_pos.mpr (by simpa using pow_lt_pow_left₀ hg_mem.2 hg_mem.1 (by positivity : 3 ≠ 0))
  have hsg_pos : 0 < sg := sqrt_pos.mpr h1g3_pos
  have hsimp : 2 * (1 - g) * ((1 - 0) * (1 + sg) - 1 * g ^ 2) /
        ((1 - 0) * (1 + sg) ^ 2 - 2 * 1 ^ 2 * g * (1 + sg) + 1 * g ^ 2 * (1 + 0)) =
      (2 - 2 * g ^ 2 + 2 * sg) / (2 + g ^ 2 + 2 * sg) := by
    rw [show (1 - 0) * (1 + sg) ^ 2 - 2 * 1 ^ 2 * g * (1 + sg) + 1 * g ^ 2 * (1 + 0) =
        (1 + sg - g) ^ 2 by ring, show (1 - 0) * (1 + sg) - 1 * g ^ 2 = 1 + sg - g ^ 2 by ring,
      div_eq_div_iff (pow_ne_zero 2 (by linarith [hg_mem.2, hsg_pos]))
        (by linarith [sq_nonneg g, hsg_pos])]
    linear_combination (-2 * sg + 2 * g ^ 2 - 2) * sq_sqrt h1g3_pos.le
  rw [hsin_ref, hcos_eq, hsin_w, hadd, hsimp, threeHalvesTwoPhi_def]

/-- Inverse conjugation relation
`sinPQ 2 3 (4 * x / 3) = threeHalvesTwoPhiInv (sinPQ (3 / 2) 2 (2 * x))`. -/
theorem sinPQ_two_three_eq_phiInv {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 2 / 4)) :
    sinPQ 2 3 (4 * x / 3) = threeHalvesTwoPhiInv (sinPQ (3 / 2) 2 (2 * x)) := by
  have hg_mem := sinPQ_mem_Ico_of_mem_halfPeriod (p := 2) (q := 3) (x := 4 * x / 3)
    zero_lt_two (by norm_num) (by linarith [hx.1])
    (coe_lt_piPQ_of_lt (by linarith [hx.2, piPQFinite_three_halves_two_eq]))
  rw [sinPQ_three_halves_two_eq_phi hx,
    threeHalvesTwoPhiInv_threeHalvesTwoPhi ⟨hg_mem.1, hg_mem.2.le⟩]

/-- Inner double-angle reduction
`sinPQ 2 3 (4 * x / 3) = threeHalvesTwoPsi (sinPQ 2 3 (2 * x / 3))`. -/
theorem sinPQ_two_three_four_thirds_eq_psi {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 2 / 4)) :
    sinPQ 2 3 (4 * x / 3) = threeHalvesTwoPsi (sinPQ 2 3 (2 * x / 3)) := by
  have hx_mem : 2 * x / 3 ∈ Ico (0 : ℝ) (piPQFinite 2 3 / 2) :=
    ⟨by linarith [hx.1], by linarith [hx.1, hx.2, piPQFinite_three_halves_two_eq]⟩
  have h2 := sinPQ_two_three_two_mul hx_mem
  rw [show 2 * (2 * x / 3) = 4 * x / 3 by ring,
    cosPQ_two_three_eq_sqrt ⟨hx_mem.1, hx_mem.2.le⟩] at h2
  rw [h2, threeHalvesTwoPsi_def]

/-- Conjugated double-angle formula for `sinPQ (3 / 2) 2 (2 * x)`. -/
theorem sinPQ_three_halves_two_two_mul {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 2 / 4)) :
    sinPQ (3 / 2) 2 (2 * x) =
      (threeHalvesTwoPhi ∘ threeHalvesTwoPsi ∘ threeHalvesTwoPhiInv) (sinPQ (3 / 2) 2 x) := by
  have hpi32 : 0 < piPQFinite (3 / 2) 2 := piPQFinite_pos (by norm_num) two_pos
  have h3 := sinPQ_two_three_eq_phiInv (x := x / 2) ⟨by linarith [hx.1], by linarith [hx.2, hpi32]⟩
  rw [show 4 * (x / 2) / 3 = 2 * x / 3 by ring, show 2 * (x / 2) = x by ring] at h3
  dsimp only [Function.comp_apply]
  rw [sinPQ_three_halves_two_eq_phi hx, sinPQ_two_three_four_thirds_eq_psi hx, h3]

/-- Left-hand limit `sinPQ (3 / 2) 2 (2 * x) → 1` as `x → (piPQFinite (3 / 2) 2 / 4)⁻`. -/
theorem tendsto_sinPQ_three_halves_two_two_mul :
    Tendsto (fun x ↦ sinPQ (3 / 2) 2 (2 * x)) (𝓝[<] (piPQFinite (3 / 2) 2 / 4)) (𝓝 1) :=
  tendsto_sinPQ_two_mul_quarter (3 / 2) 2 (by norm_num) two_pos

private lemma eq_one_of_threeHalvesTwoPhi_eq_one {h : ℝ} (hh : 0 ≤ h)
    (h1 : threeHalvesTwoPhi h = 1) : h = 1 := by
  set u : ℝ := (2 - 2 * h ^ 2 + 2 * √(1 - h ^ 3)) / (2 + h ^ 2 + 2 * √(1 - h ^ 3))
  have hphi : √(1 - u ^ 3) = 1 := by rw [← threeHalvesTwoPhi_def]; exact h1
  have h1u_nonneg : 0 ≤ 1 - u ^ 3 := by
    by_contra! hneg; rw [sqrt_eq_zero_of_nonpos hneg.le] at hphi; norm_num at hphi
  have hu0 : u = 0 :=
    eq_zero_of_pow_eq_zero (by linarith [sq_sqrt h1u_nonneg, congrArg (· ^ 2) hphi] : u ^ 3 = 0)
  have hsqrt_eq : √(1 - h ^ 3) = h ^ 2 - 1 := by
    linarith [(div_eq_zero_iff.mp hu0).resolve_right
      (by linarith [sq_nonneg h, sqrt_nonneg (1 - h ^ 3)])]
  have hh_ge1 : 1 ≤ h := by nlinarith [sqrt_nonneg (1 - h ^ 3), hsqrt_eq, hh]
  by_contra hne; have hh3 := one_lt_pow₀ (lt_of_le_of_ne hh_ge1 (Ne.symm hne)) (by decide : 3 ≠ 0)
  rw [sqrt_eq_zero_of_nonpos (by linarith)] at hsqrt_eq; nlinarith

private lemma quarter_three_halves_two_phi_pair :
    let c := sinPQ (3 / 2) 2 (piPQFinite (3 / 2) 2 / 4); let g := threeHalvesTwoPhiInv c
    0 < c ∧ c < 1 ∧ 0 < g ∧ g = sinPQ 2 3 (piPQFinite 2 3 / 4) := by
  intro c g; have hpi32 : 0 < piPQFinite (3 / 2) 2 := piPQFinite_pos (by norm_num) two_pos
  have hpi23 : 0 < piPQFinite 2 3 := piPQFinite_pos one_lt_two (by norm_num)
  have hg_eq : g = sinPQ 2 3 (piPQFinite 2 3 / 4) := by
    have h := sinPQ_two_three_eq_phiInv (x := piPQFinite (3 / 2) 2 / 8) ⟨by positivity, by linarith⟩
    rw [show 2 * (piPQFinite (3 / 2) 2 / 8) = piPQFinite (3 / 2) 2 / 4 by ring,
      show 4 * (piPQFinite (3 / 2) 2 / 8) / 3 = piPQFinite 2 3 / 4 by
        rw [piPQFinite_three_halves_two_eq]; ring] at h; exact h.symm
  exact ⟨sinPQ_pos_of_mem_Ioo (by norm_num) two_pos ⟨by positivity, by linarith⟩,
    (sinPQ_mem_Ico_of_mem_halfPeriod (p := 3 / 2) (q := 2) (by norm_num) two_pos
      (by positivity) (coe_lt_piPQ_of_lt (by linarith))).2,
    hg_eq ▸ sinPQ_pos_of_mem_Ioo one_lt_two (by norm_num) ⟨by positivity, by linarith⟩, hg_eq⟩

/-- Fixed-point equation `(threeHalvesTwoPhi ∘ threeHalvesTwoPsi ∘ threeHalvesTwoPhiInv) c = 1`
at `c = sinPQ (3 / 2) 2 (piPQFinite (3 / 2) 2 / 4)`. -/
theorem sinPQ_three_halves_two_piPQFinite_quarter_fixedPoint :
    (threeHalvesTwoPhi ∘ threeHalvesTwoPsi ∘ threeHalvesTwoPhiInv)
      (sinPQ (3 / 2) 2 (piPQFinite (3 / 2) 2 / 4)) = 1 := by
  have hpi32 : 0 < piPQFinite (3 / 2) 2 := piPQFinite_pos (by norm_num) two_pos
  set q4 : ℝ := piPQFinite (3 / 2) 2 / 4; set c : ℝ := sinPQ (3 / 2) 2 q4
  obtain ⟨hc_pos, hc_lt1, _, _⟩ := quarter_three_halves_two_phi_pair
  have h1c2_pos : 0 < 1 - c ^ 2 := by nlinarith [hc_pos, hc_lt1]
  have hphiInv_c : ContinuousAt threeHalvesTwoPhiInv c := by
    rw [funext threeHalvesTwoPhiInv_def]; fun_prop (disch := positivity)
  have hpsi_c : ContinuousAt threeHalvesTwoPsi (threeHalvesTwoPhiInv c) := by
    rw [funext threeHalvesTwoPsi_def]; fun_prop (disch := positivity)
  have hphi_cont : Continuous threeHalvesTwoPhi := by
    rw [funext threeHalvesTwoPhi_def]
    fun_prop (disch := intro y; linarith [sq_nonneg y, sqrt_nonneg (1 - y ^ 3)])
  have hrhs_lim := (ContinuousAt.comp (f := sinPQ (3 / 2) 2)
    (ContinuousAt.comp hphi_cont.continuousAt
      (ContinuousAt.comp (f := threeHalvesTwoPhiInv) hpsi_c hphiInv_c))
    (continuous_sinPQ (by norm_num) two_pos).continuousAt).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio q4))
  have heq_ev : ∀ᶠ x in 𝓝[<] q4, sinPQ (3 / 2) 2 (2 * x) =
      (threeHalvesTwoPhi ∘ threeHalvesTwoPsi ∘ threeHalvesTwoPhiInv) (sinPQ (3 / 2) 2 x) := by
    filter_upwards [Ioo_mem_nhdsLT (by dsimp only [q4]; positivity)] with x hx
    exact sinPQ_three_halves_two_two_mul ⟨hx.1.le, hx.2⟩
  exact tendsto_nhds_unique (hrhs_lim.congr' (EventuallyEq.symm heq_ev))
    tendsto_sinPQ_three_halves_two_two_mul

/-- Quartic equation `c ^ 2 * (18 + 24 * c + c ^ 2) = 27` satisfied by
`c = sinPQ (3 / 2) 2 (piPQFinite (3 / 2) 2 / 4)`. -/
theorem sinPQ_three_halves_two_piPQFinite_quarter_quartic :
    let c : ℝ := sinPQ (3 / 2) 2 (piPQFinite (3 / 2) 2 / 4)
    c ^ 2 * (18 + 24 * c + c ^ 2) = 27 := by
  intro c; have hpi32 : 0 < piPQFinite (3 / 2) 2 := piPQFinite_pos (by norm_num) two_pos
  have hpi23 : 0 < piPQFinite 2 3 := piPQFinite_pos one_lt_two (by norm_num)
  obtain ⟨hc_pos, hc_lt1, hg_pos, hg_eq⟩ := quarter_three_halves_two_phi_pair
  set g : ℝ := threeHalvesTwoPhiInv c
  have hpsi_eq1 : threeHalvesTwoPsi g = 1 := eq_one_of_threeHalvesTwoPhi_eq_one
    (by rw [threeHalvesTwoPsi_def]; exact div_nonneg (by positivity) (by positivity))
    sinPQ_three_halves_two_piPQFinite_quarter_fixedPoint
  have hc_ref : c = cosPQ 2 3 (piPQFinite 2 3 / 4) := by
    have h := sinPQ_three_halves_two_eq_cosPQ_two_three (t := piPQFinite (3 / 2) 2 / 4)
      ⟨by positivity, by linarith⟩
    rwa [show piPQFinite 2 3 / 2 - 2 * (piPQFinite (3 / 2) 2 / 4) / 3 = piPQFinite 2 3 / 4 by
      rw [piPQFinite_three_halves_two_eq]; ring] at h
  have hpyth : g ^ 3 + c ^ 2 = 1 := by
    rw [hg_eq, hc_ref]; exact sinPQ_two_three_cube_add_cosPQ_sq ⟨by positivity, by linarith⟩
  have hpsi_lin : 4 * g * c * (3 + c) = (1 + c) * (3 - c) ^ 2 := by
    rw [threeHalvesTwoPsi_def, show √(1 - g ^ 3) = c by
        rw [show 1 - g ^ 3 = c ^ 2 by linarith, sqrt_sq hc_pos.le],
      show 8 + g ^ 3 = (3 - c) * (3 + c) by linarith,
      div_eq_one_iff_eq (mul_ne_zero (by linarith)
        (pow_ne_zero 2 (mul_ne_zero (by linarith) (by linarith))))] at hpsi_eq1
    exact mul_right_cancel₀ (pow_ne_zero 2 (by linarith : 3 + c ≠ 0))
      (by linear_combination hpsi_eq1)
  have hc_quart_sq : (1 + c) * (c ^ 4 + 24 * c ^ 3 + 18 * c ^ 2 - 27) ^ 2 = 0 := by
    have hcube := congrArg (· ^ 3) hpsi_lin
    rw [show (4 * g * c * (3 + c)) ^ 3 = 64 * g ^ 3 * c ^ 3 * (3 + c) ^ 3 by ring,
      show g ^ 3 = (1 - c) * (1 + c) by linarith] at hcube; linear_combination -hcube
  linarith [eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hc_quart_sq).resolve_left (by linarith))]

private lemma quarter_three_halves_two_radical_spec :
    let v : ℝ := √(135 + 78 * √3 - 6 * √(6 * (168 + 97 * √3)))
    0 < v ∧ v < 1 ∧ v ^ 2 * (18 + 24 * v + v ^ 2) = 27 := by
  set a : ℝ := 135 + 78 * √3; set b : ℝ := 6 * √(6 * (168 + 97 * √3)); set w : ℝ := a - b
  have hb2 : b ^ 2 = 216 * (168 + 97 * √3) := by
    dsimp only [b]; rw [mul_pow, sq_sqrt (by positivity)]; ring
  have hab_diff : a ^ 2 - b ^ 2 = 189 + 108 * √3 := by
    dsimp only [a]; rw [hb2]; linear_combination 6084 * sq_sqrt zero_le_three
  have hw_pos : 0 < w := sub_pos.mpr
    (by nlinarith only [show 0 < a by positivity, show 0 < b by positivity, hab_diff,
      sqrt_nonneg 3])
  have ha1_diff : (a - 1) ^ 2 - b ^ 2 = -(80 + 48 * √3) := by
    dsimp only [a]; rw [hb2]; linear_combination 6084 * sq_sqrt zero_le_three
  have hw_lt1 : w < 1 := by
    have : a - 1 < b := by
      nlinarith only [show 0 < a - 1 by dsimp only [a]; linarith [sqrt_nonneg 3],
        show 0 < b by positivity, ha1_diff, sqrt_nonneg 3]
    dsimp only [w]; linarith
  set v : ℝ := √w
  have hv_pos : 0 < v := sqrt_pos.mpr hw_pos; have hv2 : v ^ 2 = w := sq_sqrt hw_pos.le
  have hw_lin : w ^ 2 - 270 * w + 189 = (156 * w - 108) * √3 := by
    have h0 : w ^ 2 - 2 * a * w + (a ^ 2 - b ^ 2) = 0 := by dsimp only [w]; ring
    rw [hab_diff] at h0; dsimp only [a] at h0; linarith
  have hfact : (w ^ 2 + 18 * w - 27 + 24 * w * v) * (w ^ 2 + 18 * w - 27 - 24 * w * v) = 0 := by
    have hsq := congrArg (· ^ 2) hw_lin; rw [mul_pow, sq_sqrt zero_le_three] at hsq
    linear_combination hsq - 576 * w ^ 2 * hv2
  have hquart : w ^ 2 + 18 * w - 27 + 24 * w * v = 0 := (mul_eq_zero.mp hfact).resolve_right
    (by linarith [show w ^ 2 < 1 by nlinarith only [hw_pos, hw_lt1],
      show 0 < 24 * w * v by positivity])
  exact ⟨hv_pos, by nlinarith only [hv_pos, hv2, hw_lt1], by rw [hv2]; linarith⟩
/-- Exact algebraic quarter-period evaluation for `(3 / 2, 2)`. -/
theorem sinPQ_three_halves_two_piPQFinite_quarter :
    sinPQ (3 / 2) 2 (piPQFinite (3 / 2) 2 / 4) =
      √(135 + 78 * √3 - 6 * √(6 * (168 + 97 * √3))) := by
  obtain ⟨hc_pos, _, _, _⟩ := quarter_three_halves_two_phi_pair
  have hc_poly := sinPQ_three_halves_two_piPQFinite_quarter_quartic
  obtain ⟨hv_pos, _, hv_poly⟩ := quarter_three_halves_two_radical_spec
  have hmono : ∀ {x y : ℝ}, 0 < x → x < y →
      x ^ 2 * (18 + 24 * x + x ^ 2) < y ^ 2 * (18 + 24 * y + y ^ 2) := fun {x y} hx0 hxy ↦ by
    have h1 : x ^ 2 < y ^ 2 := by nlinarith only [hx0, hxy]
    nlinarith only [hx0, hxy, h1, sq_nonneg x, sq_nonneg y]
  rcases lt_trichotomy (sinPQ (3 / 2) 2 (piPQFinite (3 / 2) 2 / 4))
    (√(135 + 78 * √3 - 6 * √(6 * (168 + 97 * √3)))) with hlt | heq | hgt
  · linarith [hmono hc_pos hlt]
  · exact heq
  · linarith [hmono hv_pos hgt]

/-- Strict numerical bound `|sinPQ (3 / 2) 2 (piPQFinite (3 / 2) 2 / 4) - 0.834896| < 1e-6`. -/
theorem sinPQ_three_halves_two_piPQFinite_quarter_approx :
    |sinPQ (3 / 2) 2 (piPQFinite (3 / 2) 2 / 4) - 0.834896| < 1e-6 := by
  rw [sinPQ_three_halves_two_piPQFinite_quarter]
  have h3 : (1.7320508075 : ℝ) < √3 ∧ √3 < 1.7320508076 :=
    ⟨lt_sqrt_of_sq_lt (by norm_num), sqrt_lt' (by norm_num) |>.mpr (by norm_num)⟩
  have hr : (44.900485186 : ℝ) < √(6 * (168 + 97 * √3)) ∧ √(6 * (168 + 97 * √3)) < 44.900485187 :=
    ⟨lt_sqrt_of_sq_lt (by linarith [h3.1]), sqrt_lt' (by norm_num) |>.mpr (by linarith [h3.2])⟩
  have hv_lo := lt_sqrt_of_sq_lt (by linarith [h3.1, hr.2] :
    (0.834895 : ℝ) ^ 2 < 135 + 78 * √3 - 6 * √(6 * (168 + 97 * √3)))
  have hv_hi := sqrt_lt' (by norm_num) |>.mpr (by linarith [h3.2, hr.1] :
    135 + 78 * √3 - 6 * √(6 * (168 + 97 * √3)) < (0.834897 : ℝ) ^ 2)
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
end Papers.arxiv_2011_06834
end
