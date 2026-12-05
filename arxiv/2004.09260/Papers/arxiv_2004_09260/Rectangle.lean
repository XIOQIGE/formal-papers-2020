module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Gournay, "Balancing non-rectangular
   tables", arXiv:2004.09260 (v3), https://arxiv.org/abs/2004.09260. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_09260.EqualHovering
public import Papers.arxiv_2004_09260.FourierModes

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rectangular Tables on Flat Terrains (`arXiv:2004.09260v3`)

This module formalizes Section 5.1 (Theorem 5.1, `wobbly28.tex`, lines 715–726) of Antoine Gournay,
*Balancing non-rectangular tables* (`arXiv:2004.09260v3`), following the rod-height argument of
Baritompa, Löwen, Polster, and Ross:

1. **Rod-height function `rodHeight`**: for a rigid rod of length `2 r` whose midpoint lies on the
   vertical axis and whose shadow points along `e^{iφ}`, the vertical endpoint slope `α ∈ [-L, L]`
   is the unique fixed point of the contraction
   `α ↦ (g(r √(1 - α²) e^{iφ}) - g(-r √(1 - α²) e^{iφ})) / (2 r)` (valid for `L < 1 / √2`),
   defining a continuous `2π`-periodic midpoint height `H(φ)`.
2. **Continuous degree-1 angle lifts `φ_A(θ)`, `φ_B(θ)`**: for a rectangular table under
   Equation (4.3), `‖Φ_{u_E}(q)‖ < r`, so the shadow directions `φ_A(θ)` and `φ_B(θ)` admit
   continuous lifts on `ℝ` satisfying `φ_E(θ + 2π) = φ_E(θ) + 2π`, hence are surjective.
3. **Theorem 5.1 (`RigidTable.IsRectangle.canBeStabilized`)**: since `c_AC(θ) = H(φ_A(θ))`,
   `c_BD(θ) = H(φ_B(θ))`, and `w_AC = c_AC - c_BD`, choosing `θ₁, θ₂` with
   `φ_A(θ₁) = φ* = φ_B(θ₂)` at a global maximum `φ*` of `H` yields
   `w_AC(θ₁) ≥ 0 ≥ w_AC(θ₂)`, so `w_AC` vanishes by the intermediate value theorem.

## Main declarations

* `Papers.arxiv_2004_09260.RigidTable.IsRectangle.canBeStabilized` (Theorem 5.1)
-/

public section

namespace Papers.arxiv_2004_09260

private theorem K_ge_sqrt_two (T : RigidTable) : Real.sqrt 2 ≤ T.K := by
  rw [RigidTable.K_eq]
  have hφ := T.diagAngle_mem_Ioc
  have hsin_pos : 0 < Real.sin (T.diagAngle / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2, Real.pi_pos])
  have hsin_le : Real.sin (T.diagAngle / 2) ≤ Real.sin (Real.pi / 4) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hφ.1, Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [hφ.2])
  rw [Real.sin_pi_div_four] at hsin_le
  rw [le_div_iff₀ hsin_pos]
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num)]; norm_num
  calc
    Real.sqrt 2 * Real.sin (T.diagAngle / 2) ≤ Real.sqrt 2 * (Real.sqrt 2 / 2) :=
      mul_le_mul_of_nonneg_left hsin_le hsq2.le
    _ = 1 := hmul

private theorem lipschitz_lt_half_of_smallL (T : RigidTable) {L : ℝ} (hL : T.SmallL L) :
    L ≤ 1 / (2 * Real.sqrt 2) ∧ L ^ 2 ≤ 1 / 8 ∧ 1 / 2 ≤ Real.sqrt (1 - L ^ 2) := by
  have hK := K_ge_sqrt_two T
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hL_le : L ≤ 1 / (2 * Real.sqrt 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : L * Real.sqrt 2 ≤ L * T.K := mul_le_mul_of_nonneg_left hK hL.1
    linarith [hL.2.1]
  have hL2 : L ^ 2 ≤ 1 / 8 := by
    have h1 := pow_le_pow_left₀ hL.1 hL_le 2
    have h2 : (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / 8 := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hrt : 1 / 2 ≤ Real.sqrt (1 - L ^ 2) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  exact ⟨hL_le, hL2, hrt⟩

/-! ### 1. Rod-Slope Contraction and Rod-Height Function -/

private noncomputable def rodMap (r : ℝ) (g : ℂ → ℝ) (φ α : ℝ) : ℝ :=
  (g (((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ) -
    g (-(((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ))) / (2 * r)

private theorem abs_rodMap_le {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (φ : ℝ) {α : ℝ} (_hα : |α| ≤ 1) :
    |rodMap r g φ α| ≤ (L : ℝ) := by
  rw [rodMap, abs_div, abs_of_pos (by positivity : 0 < 2 * r), div_le_iff₀ (by positivity)]
  have hlip : |g (((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ) -
      g (-(((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ))| ≤
      (L : ℝ) * ‖((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ -
        -(((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ)‖ := by
    have h := hg.dist_le_mul (((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ)
      (-(((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ))
    rwa [Real.dist_eq, Complex.dist_eq] at h
  have hnorm : ‖((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ -
      -(((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ)‖ = 2 * r * Real.sqrt (1 - α ^ 2) := by
    have heq : ((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ -
        -(((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ) =
        ((2 * r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [heq, norm_smul, norm_rot, mul_one, Real.norm_of_nonneg (by positivity)]
  have hrt_le : Real.sqrt (1 - α ^ 2) ≤ 1 := by
    calc
      Real.sqrt (1 - α ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg α])
      _ = 1 := Real.sqrt_one
  have hL0 : (0 : ℝ) ≤ L := NNReal.coe_nonneg L
  calc
    |g (((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ) -
        g (-(((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ))|
      ≤ (L : ℝ) * (2 * r * Real.sqrt (1 - α ^ 2)) := by rwa [hnorm] at hlip
    _ ≤ (L : ℝ) * (2 * r * 1) := by gcongr
    _ = (L : ℝ) * (2 * r) := by ring

private theorem abs_sqrt_sub_sqrt_le {L α β : ℝ} (hL1 : L ^ 2 ≤ 1 / 8)
    (hα : |α| ≤ L) (hβ : |β| ≤ L) :
    |Real.sqrt (1 - α ^ 2) - Real.sqrt (1 - β ^ 2)| ≤ 2 * L * |α - β| := by
  have hL0 : 0 ≤ L := (abs_nonneg α).trans hα
  have hα2 : α ^ 2 ≤ L ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg α) hα 2
  have hβ2 : β ^ 2 ≤ L ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg β) hβ 2
  have hrtα : 1 / 2 ≤ Real.sqrt (1 - α ^ 2) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrtβ : 1 / 2 ≤ Real.sqrt (1 - β ^ 2) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsum_ge : 1 ≤ Real.sqrt (1 - α ^ 2) + Real.sqrt (1 - β ^ 2) := by linarith
  have hprod : (Real.sqrt (1 - α ^ 2) - Real.sqrt (1 - β ^ 2)) *
      (Real.sqrt (1 - α ^ 2) + Real.sqrt (1 - β ^ 2)) = (β - α) * (β + α) := by
    have h1 : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt (1 - β ^ 2) ^ 2 = 1 - β ^ 2 := Real.sq_sqrt (by linarith)
    linear_combination h1 - h2
  have habs_prod : |Real.sqrt (1 - α ^ 2) - Real.sqrt (1 - β ^ 2)| *
      (Real.sqrt (1 - α ^ 2) + Real.sqrt (1 - β ^ 2)) = |α - β| * |α + β| := by
    have := congrArg abs hprod
    rw [abs_mul, abs_mul,
      abs_of_pos (by linarith : 0 < Real.sqrt (1 - α ^ 2) + Real.sqrt (1 - β ^ 2)),
      abs_sub_comm β α, add_comm β α] at this
    exact this
  have hsum_ab : |α + β| ≤ 2 * L := by
    calc
      |α + β| ≤ |α| + |β| := abs_add_le α β
      _ ≤ L + L := add_le_add hα hβ
      _ = 2 * L := by ring
  calc
    |Real.sqrt (1 - α ^ 2) - Real.sqrt (1 - β ^ 2)|
      ≤ |Real.sqrt (1 - α ^ 2) - Real.sqrt (1 - β ^ 2)| *
          (Real.sqrt (1 - α ^ 2) + Real.sqrt (1 - β ^ 2)) :=
        le_mul_of_one_le_right (abs_nonneg _) hsum_ge
    _ = |α - β| * |α + β| := habs_prod
    _ ≤ |α - β| * (2 * L) := mul_le_mul_of_nonneg_left hsum_ab (abs_nonneg _)
    _ = 2 * L * |α - β| := by ring

private theorem abs_rodMap_sub_le {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL2 : (L : ℝ) ^ 2 ≤ 1 / 8) (φ : ℝ) {α β : ℝ}
    (hα : |α| ≤ (L : ℝ)) (hβ : |β| ≤ (L : ℝ)) :
    |rodMap r g φ α - rodMap r g φ β| ≤ (1 / 4 : ℝ) * |α - β| := by
  have hlip : ∀ x y : ℂ, |g x - g y| ≤ (L : ℝ) * ‖x - y‖ := fun x y ↦ by
    simpa [Real.dist_eq, Complex.dist_eq] using hg.dist_le_mul x y
  have hdiff_pt : ∀ s : ℝ,
      ‖(((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ) * (s : ℂ) -
        (((r * Real.sqrt (1 - β ^ 2)) : ℝ) • rot φ) * (s : ℂ)‖ =
      |s| * r * |Real.sqrt (1 - α ^ 2) - Real.sqrt (1 - β ^ 2)| := by
    intro s
    have heq : (((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ) * (s : ℂ) -
        (((r * Real.sqrt (1 - β ^ 2)) : ℝ) • rot φ) * (s : ℂ) =
        ((s * r * (Real.sqrt (1 - α ^ 2) - Real.sqrt (1 - β ^ 2))) : ℝ) • rot φ := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [heq, norm_smul, norm_rot, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr]
  have hp : |g (((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ) -
      g (((r * Real.sqrt (1 - β ^ 2)) : ℝ) • rot φ)| ≤
      (L : ℝ) * (r * |Real.sqrt (1 - α ^ 2) - Real.sqrt (1 - β ^ 2)|) := by
    have h := hlip (((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ)
      (((r * Real.sqrt (1 - β ^ 2)) : ℝ) • rot φ)
    have hn := hdiff_pt 1
    simp only [Complex.ofReal_one, mul_one, abs_one, one_mul] at hn
    rwa [hn] at h
  have hm : |g (-(((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ)) -
      g (-(((r * Real.sqrt (1 - β ^ 2)) : ℝ) • rot φ))| ≤
      (L : ℝ) * (r * |Real.sqrt (1 - α ^ 2) - Real.sqrt (1 - β ^ 2)|) := by
    have h := hlip (-(((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ))
      (-(((r * Real.sqrt (1 - β ^ 2)) : ℝ) • rot φ))
    have hn : ‖-(((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ) -
        -(((r * Real.sqrt (1 - β ^ 2)) : ℝ) • rot φ)‖ =
        r * |Real.sqrt (1 - α ^ 2) - Real.sqrt (1 - β ^ 2)| := by
      have h1 := hdiff_pt (-1)
      simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, abs_neg, abs_one,
        one_mul] at h1
      exact h1
    rwa [hn] at h
  have htri : |(g (((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ) -
        g (-(((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ))) -
      (g (((r * Real.sqrt (1 - β ^ 2)) : ℝ) • rot φ) -
        g (-(((r * Real.sqrt (1 - β ^ 2)) : ℝ) • rot φ)))| ≤
      2 * ((L : ℝ) * (r * |Real.sqrt (1 - α ^ 2) - Real.sqrt (1 - β ^ 2)|)) := by
    have heq : (g (((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ) -
          g (-(((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ))) -
        (g (((r * Real.sqrt (1 - β ^ 2)) : ℝ) • rot φ) -
          g (-(((r * Real.sqrt (1 - β ^ 2)) : ℝ) • rot φ))) =
        (g (((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ) -
          g (((r * Real.sqrt (1 - β ^ 2)) : ℝ) • rot φ)) -
        (g (-(((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ)) -
          g (-(((r * Real.sqrt (1 - β ^ 2)) : ℝ) • rot φ))) := by ring
    rw [heq]
    linarith [abs_sub (g (((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ) -
          g (((r * Real.sqrt (1 - β ^ 2)) : ℝ) • rot φ))
        (g (-(((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ)) -
          g (-(((r * Real.sqrt (1 - β ^ 2)) : ℝ) • rot φ))), hp, hm]
  rw [rodMap, rodMap, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * r)]
  have hsqrt := abs_sqrt_sub_sqrt_le hL2 hα hβ
  have hL0 : (0 : ℝ) ≤ L := NNReal.coe_nonneg L
  calc
    |(g (((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ) -
          g (-(((r * Real.sqrt (1 - α ^ 2)) : ℝ) • rot φ))) -
        (g (((r * Real.sqrt (1 - β ^ 2)) : ℝ) • rot φ) -
          g (-(((r * Real.sqrt (1 - β ^ 2)) : ℝ) • rot φ)))| / (2 * r)
      ≤ (2 * ((L : ℝ) * (r * |Real.sqrt (1 - α ^ 2) - Real.sqrt (1 - β ^ 2)|))) / (2 * r) :=
          div_le_div_of_nonneg_right htri (by positivity)
    _ = (L : ℝ) * |Real.sqrt (1 - α ^ 2) - Real.sqrt (1 - β ^ 2)| := by
          field_simp [hr.ne']
    _ ≤ (L : ℝ) * (2 * (L : ℝ) * |α - β|) := mul_le_mul_of_nonneg_left hsqrt hL0
    _ = 2 * (L : ℝ) ^ 2 * |α - β| := by ring
    _ ≤ (1 / 4 : ℝ) * |α - β| := by nlinarith [abs_nonneg (α - β)]

private noncomputable def rodMapBall {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL2 : (L : ℝ) ^ 2 ≤ 1 / 8) (φ : ℝ) :
    Metric.closedBall (0 : ℝ) (L : ℝ) → Metric.closedBall (0 : ℝ) (L : ℝ) :=
  fun α ↦ ⟨rodMap r g φ α.1, by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have hα : |α.1| ≤ (L : ℝ) := by
      have h := Metric.mem_closedBall.mp α.2
      rwa [dist_zero_right, Real.norm_eq_abs] at h
    have hL1 : (L : ℝ) ≤ 1 := by nlinarith [NNReal.coe_nonneg L]
    exact abs_rodMap_le hr hg φ (hα.trans hL1)⟩

private theorem rodMapBall_contracting {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL2 : (L : ℝ) ^ 2 ≤ 1 / 8) (φ : ℝ) :
    ContractingWith (1 / 4 : NNReal) (rodMapBall hr hg hL2 φ) := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun α β ↦ ?_⟩
  have hα : |α.1| ≤ (L : ℝ) := by
    have h := Metric.mem_closedBall.mp α.2
    rwa [dist_zero_right, Real.norm_eq_abs] at h
  have hβ : |β.1| ≤ (L : ℝ) := by
    have h := Metric.mem_closedBall.mp β.2
    rwa [dist_zero_right, Real.norm_eq_abs] at h
  simpa [Subtype.dist_eq, Real.dist_eq, rodMapBall] using abs_rodMap_sub_le hr hg hL2 φ hα hβ

private noncomputable def rodSlope {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL2 : (L : ℝ) ^ 2 ≤ 1 / 8) (φ : ℝ) : ℝ :=
  have : Nonempty (Metric.closedBall (0 : ℝ) (L : ℝ)) :=
    ⟨⟨0, Metric.mem_closedBall_self (NNReal.coe_nonneg L)⟩⟩
  have : CompleteSpace (Metric.closedBall (0 : ℝ) (L : ℝ)) :=
    Metric.isClosed_closedBall.completeSpace_coe
  ((rodMapBall_contracting hr hg hL2 φ).fixedPoint (rodMapBall hr hg hL2 φ)).1

private theorem abs_rodSlope_le {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL2 : (L : ℝ) ^ 2 ≤ 1 / 8) (φ : ℝ) :
    |rodSlope hr hg hL2 φ| ≤ (L : ℝ) := by
  have : Nonempty (Metric.closedBall (0 : ℝ) (L : ℝ)) :=
    ⟨⟨0, Metric.mem_closedBall_self (NNReal.coe_nonneg L)⟩⟩
  have : CompleteSpace (Metric.closedBall (0 : ℝ) (L : ℝ)) :=
    Metric.isClosed_closedBall.completeSpace_coe
  have hmem := ((rodMapBall_contracting hr hg hL2 φ).fixedPoint (rodMapBall hr hg hL2 φ)).2
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  exact hmem

private theorem rodMap_rodSlope {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL2 : (L : ℝ) ^ 2 ≤ 1 / 8) (φ : ℝ) :
    rodMap r g φ (rodSlope hr hg hL2 φ) = rodSlope hr hg hL2 φ := by
  have : Nonempty (Metric.closedBall (0 : ℝ) (L : ℝ)) :=
    ⟨⟨0, Metric.mem_closedBall_self (NNReal.coe_nonneg L)⟩⟩
  have : CompleteSpace (Metric.closedBall (0 : ℝ) (L : ℝ)) :=
    Metric.isClosed_closedBall.completeSpace_coe
  exact congrArg Subtype.val (rodMapBall_contracting hr hg hL2 φ).fixedPoint_isFixedPt

private theorem eq_rodSlope_of_rodMap_eq {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL2 : (L : ℝ) ^ 2 ≤ 1 / 8) (φ : ℝ) {α : ℝ}
    (hα : |α| ≤ (L : ℝ)) (hfix : rodMap r g φ α = α) :
    α = rodSlope hr hg hL2 φ := by
  have h1 := abs_rodMap_sub_le hr hg hL2 φ hα (abs_rodSlope_le hr hg hL2 φ)
  rw [hfix, rodMap_rodSlope] at h1
  have h0 : |α - rodSlope hr hg hL2 φ| = 0 := by linarith [abs_nonneg (α - rodSlope hr hg hL2 φ)]
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)

private theorem rodSlope_periodic {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL2 : (L : ℝ) ^ 2 ≤ 1 / 8) :
    Function.Periodic (rodSlope hr hg hL2) (2 * Real.pi) := by
  intro φ
  refine eq_rodSlope_of_rodMap_eq hr hg hL2 φ (abs_rodSlope_le hr hg hL2 (φ + 2 * Real.pi)) ?_
  have h := rodMap_rodSlope hr hg hL2 (φ + 2 * Real.pi)
  simpa [rodMap, rot_add_two_pi] using h

private theorem continuous_rot_aux : Continuous rot :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

private theorem continuous_rodSlope {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL2 : (L : ℝ) ^ 2 ≤ 1 / 8) :
    Continuous (rodSlope hr hg hL2) := by
  rw [continuous_iff_continuousAt]
  intro φ₀
  set α₀ := rodSlope hr hg hL2 φ₀
  have hcont_map : Continuous (fun φ : ℝ ↦ rodMap r g φ α₀) := by
    have hpt : Continuous (fun φ : ℝ ↦ ((r * Real.sqrt (1 - α₀ ^ 2)) : ℝ) • rot φ) :=
      Continuous.smul (continuous_const (y := r * Real.sqrt (1 - α₀ ^ 2))) continuous_rot_aux
    exact ((hg.continuous.comp hpt).sub (hg.continuous.comp hpt.neg)).div_const (2 * r)
  have hbound : ∀ φ : ℝ,
      |rodSlope hr hg hL2 φ - α₀| ≤ (4 / 3 : ℝ) * |rodMap r g φ α₀ - rodMap r g φ₀ α₀| := by
    intro φ
    have hlip := abs_rodMap_sub_le hr hg hL2 φ (abs_rodSlope_le hr hg hL2 φ)
      (abs_rodSlope_le hr hg hL2 φ₀)
    have htri : |rodSlope hr hg hL2 φ - α₀| ≤
        (1 / 4 : ℝ) * |rodSlope hr hg hL2 φ - α₀| + |rodMap r g φ α₀ - rodMap r g φ₀ α₀| := by
      calc
        |rodSlope hr hg hL2 φ - α₀|
          = |rodMap r g φ (rodSlope hr hg hL2 φ) - rodMap r g φ₀ α₀| := by
              rw [rodMap_rodSlope, rodMap_rodSlope]
        _ = |(rodMap r g φ (rodSlope hr hg hL2 φ) - rodMap r g φ α₀) +
              (rodMap r g φ α₀ - rodMap r g φ₀ α₀)| := by ring_nf
        _ ≤ |rodMap r g φ (rodSlope hr hg hL2 φ) - rodMap r g φ α₀| +
              |rodMap r g φ α₀ - rodMap r g φ₀ α₀| := abs_add_le _ _
        _ ≤ (1 / 4 : ℝ) * |rodSlope hr hg hL2 φ - α₀| +
              |rodMap r g φ α₀ - rodMap r g φ₀ α₀| := by linarith
    linarith
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := (Metric.continuousAt_iff.mp hcont_map.continuousAt) (3 / 4 * ε)
    (by positivity)
  refine ⟨δ, hδ, fun φ hφ ↦ ?_⟩
  have hlt : |rodMap r g φ α₀ - rodMap r g φ₀ α₀| < 3 / 4 * ε := by
    simpa [Real.dist_eq] using hball hφ
  rw [Real.dist_eq]
  linarith [hbound φ]

private noncomputable def rodHeight {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL2 : (L : ℝ) ^ 2 ≤ 1 / 8) (φ : ℝ) : ℝ :=
  (g (((r * Real.sqrt (1 - rodSlope hr hg hL2 φ ^ 2)) : ℝ) • rot φ) +
    g (-(((r * Real.sqrt (1 - rodSlope hr hg hL2 φ ^ 2)) : ℝ) • rot φ))) / 2

private theorem continuous_rodHeight {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL2 : (L : ℝ) ^ 2 ≤ 1 / 8) :
    Continuous (rodHeight hr hg hL2) := by
  have hα := continuous_rodSlope hr hg hL2
  have hpt : Continuous (fun φ : ℝ ↦
      ((r * Real.sqrt (1 - rodSlope hr hg hL2 φ ^ 2)) : ℝ) • rot φ) :=
    (continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.sub (hα.pow 2)))).smul continuous_rot_aux
  exact ((hg.continuous.comp hpt).add (hg.continuous.comp hpt.neg)).div_const 2

private theorem rodHeight_periodic {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL2 : (L : ℝ) ^ 2 ≤ 1 / 8) :
    Function.Periodic (rodHeight hr hg hL2) (2 * Real.pi) := by
  intro φ
  simp only [rodHeight, rodSlope_periodic hr hg hL2 φ, rot_add_two_pi]

/-! ### 2. Linking Equal Hovering Heights and Degree-1 Shadow Angle Lifts -/

private theorem norm_footHoriz_sq_add_inner_sq (u q : ℂ) (hq : ‖q‖ ≤ 1) :
    ‖footHoriz u q‖ ^ 2 + inner ℝ u q ^ 2 = ‖u‖ ^ 2 := by
  have h1mq : 0 ≤ 1 - ‖q‖ ^ 2 := by nlinarith [norm_nonneg q]
  have hf_id : fHalf (‖q‖ ^ 2) ^ 2 * ‖q‖ ^ 2 - 2 * fHalf (‖q‖ ^ 2) + 1 = 0 := by
    rw [fHalf_eq]
    have hden : 1 + Real.sqrt (1 - ‖q‖ ^ 2) ≠ 0 := by linarith [Real.sqrt_nonneg (1 - ‖q‖ ^ 2)]
    have hsq : Real.sqrt (1 - ‖q‖ ^ 2) ^ 2 = 1 - ‖q‖ ^ 2 := Real.sq_sqrt h1mq
    field_simp [hden]
    linear_combination hsq
  have hexp : ‖footHoriz u q‖ ^ 2 =
      ‖u‖ ^ 2 - 2 * fHalf (‖q‖ ^ 2) * inner ℝ u q ^ 2 +
        fHalf (‖q‖ ^ 2) ^ 2 * inner ℝ u q ^ 2 * ‖q‖ ^ 2 := by
    rw [footHoriz_eq, tiltShift_eq, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hexp]
  linear_combination inner ℝ u q ^ 2 * hf_id

private theorem footHoriz_div_re_pos {u q : ℂ} (hu : u ≠ 0) (hq : ‖q‖ ≤ 1 / 2) :
    0 < (footHoriz u q / u).re := by
  have hshift : ‖tiltShift u q‖ < ‖u‖ := by
    have hle := (norm_tiltShift_le (r := ‖u‖) (t := 1 / 2) rfl (by norm_num) hq)
    have hle' : ‖tiltShift u q‖ ≤ 2 * (2 - Real.sqrt 3) * ‖u‖ * (1 / 2) ^ 2 :=
      hle.1.trans hle.2
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hsq3 : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  have hdist : ‖footHoriz u q / u - 1‖ < 1 := by
    have heq : footHoriz u q / u - 1 = (-tiltShift u q) / u := by
      rw [footHoriz_eq]; field_simp [hu]; ring
    rw [heq, norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr hu)]
    exact hshift
  have hre : |(footHoriz u q / u - 1).re| ≤ ‖footHoriz u q / u - 1‖ :=
    Complex.abs_re_le_norm _
  have h1 : (footHoriz u q / u - 1).re = (footHoriz u q / u).re - 1 := by simp
  rw [h1] at hre
  linarith [(abs_lt.mp (hre.trans_lt hdist)).1]

private noncomputable def shadowAngle (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (E : TableLeg) (θ : ℝ) : ℝ :=
  θ + Complex.arg (T.foot E) +
    Complex.arg (footHoriz (rot θ * T.foot E) (T.tiltAC g hg hL θ) / (rot θ * T.foot E))

private theorem continuous_shadowAngle (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (E : TableLeg) :
    Continuous (shadowAngle T hg hL E) := by
  have hq := T.continuous_tiltAC hg hL
  have hu : Continuous (fun θ : ℝ ↦ rot θ * T.foot E) := continuous_rot_aux.mul continuous_const
  have hf : Continuous (fun θ : ℝ ↦ fHalf (‖T.tiltAC g hg hL θ‖ ^ 2)) := by
    refine continuous_const.div ?_
      (fun θ ↦ by linarith [Real.sqrt_nonneg (1 - ‖T.tiltAC g hg hL θ‖ ^ 2)])
    exact continuous_const.add (Real.continuous_sqrt.comp (continuous_const.sub (hq.norm.pow 2)))
  have hx : Continuous (fun θ : ℝ ↦ footHoriz (rot θ * T.foot E) (T.tiltAC g hg hL θ)) :=
    hu.sub ((hf.mul (hu.inner hq)).smul hq)
  have hfoot_ne : T.foot E ≠ 0 := by
    intro h0; have := T.norm_foot E; rw [h0, norm_zero] at this; linarith [T.radius_pos]
  have hu_ne : ∀ θ : ℝ, rot θ * T.foot E ≠ 0 := fun θ ↦
    mul_ne_zero (by rw [← norm_pos_iff, norm_rot]; norm_num) hfoot_ne
  have hw : Continuous (fun θ : ℝ ↦
      footHoriz (rot θ * T.foot E) (T.tiltAC g hg hL θ) / (rot θ * T.foot E)) :=
    hx.div hu hu_ne
  have harg : Continuous (fun θ : ℝ ↦
      Complex.arg (footHoriz (rot θ * T.foot E) (T.tiltAC g hg hL θ) / (rot θ * T.foot E))) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hre : 0 < (footHoriz (rot θ * T.foot E) (T.tiltAC g hg hL θ) /
        (rot θ * T.foot E)).re :=
      footHoriz_div_re_pos (hu_ne θ) ((T.norm_tiltAC_le hg hL θ).trans hL.2.1)
    exact (Complex.continuousAt_arg (Or.inl hre)).comp
      (f := fun t : ℝ ↦ footHoriz (rot t * T.foot E) (T.tiltAC g hg hL t) / (rot t * T.foot E))
      (hw.continuousAt (x := θ))
  exact (continuous_id.add continuous_const).add harg

private theorem shadowAngle_add_two_pi (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (E : TableLeg) (θ : ℝ) :
    shadowAngle T hg hL E (θ + 2 * Real.pi) = shadowAngle T hg hL E θ + 2 * Real.pi := by
  simp only [shadowAngle, rot_add_two_pi, T.tiltAC_periodic hg hL θ]
  ring

private theorem shadowAngle_surjective (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (E : TableLeg) :
    Function.Surjective (shadowAngle T hg hL E) := by
  intro y
  have hstep : ∀ k : ℤ,
      shadowAngle T hg hL E ((k : ℝ) * (2 * Real.pi)) =
        shadowAngle T hg hL E 0 + (k : ℝ) * (2 * Real.pi) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
        push_cast at ih ⊢
        rw [show ((n : ℝ) + 1) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) + 2 * Real.pi by ring,
          shadowAngle_add_two_pi, ih]
        ring
    | pred n ih =>
        push_cast
        have h := shadowAngle_add_two_pi T hg hL E (((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
        have harg : ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
            (-(n : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [harg] at h
        push_cast at h ih ⊢
        linarith
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(y - shadowAngle T hg hL E 0) / (2 * Real.pi)⌋
  have hk1 : shadowAngle T hg hL E ((k : ℝ) * (2 * Real.pi)) ≤ y := by
    rw [hstep k]
    have := (le_div_iff₀ h2pi).mp (Int.floor_le ((y - shadowAngle T hg hL E 0) / (2 * Real.pi)))
    linarith
  have hk2 : y ≤ shadowAngle T hg hL E (((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) := by
    rw [hstep (k + 1)]
    have := (div_lt_iff₀ h2pi).mp
      (Int.lt_floor_add_one ((y - shadowAngle T hg hL E 0) / (2 * Real.pi)))
    push_cast; linarith
  have hab : (k : ℝ) * (2 * Real.pi) ≤ ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; linarith
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc hab
    (continuous_shadowAngle T hg hL E).continuousOn ⟨hk1, hk2⟩
  exact ⟨θ, hθ⟩

private theorem footHoriz_eq_norm_smul_rot_shadowAngle (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (E : TableLeg) (θ : ℝ) :
    footHoriz (rot θ * T.foot E) (T.tiltAC g hg hL θ) =
      ‖footHoriz (rot θ * T.foot E) (T.tiltAC g hg hL θ)‖ •
        rot (shadowAngle T hg hL E θ) := by
  set u := rot θ * T.foot E
  set x := footHoriz u (T.tiltAC g hg hL θ)
  have hfoot_ne : T.foot E ≠ 0 := by
    intro h0; have := T.norm_foot E; rw [h0, norm_zero] at this; linarith [T.radius_pos]
  have hu_ne : u ≠ 0 :=
    mul_ne_zero (by rw [← norm_pos_iff, norm_rot]; norm_num) hfoot_ne
  have hfoot_polar : T.foot E = (T.radius : ℂ) * rot (Complex.arg (T.foot E)) := by
    have h := Complex.norm_mul_exp_arg_mul_I (T.foot E)
    rw [T.norm_foot E] at h
    exact h.symm
  have hw_polar : x / u = (‖x / u‖ : ℂ) * rot (Complex.arg (x / u)) :=
    (Complex.norm_mul_exp_arg_mul_I (x / u)).symm
  have hnorm_u : ‖u‖ = T.radius := by rw [norm_rot_mul, T.norm_foot]
  have hnorm_div : ‖x / u‖ = ‖x‖ / T.radius := by rw [norm_div, hnorm_u]
  rw [shadowAngle, rot_add, rot_add, Complex.real_smul]
  have hr_ne : (T.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr T.radius_pos.ne'
  have hu_eq : u = rot θ * ((T.radius : ℂ) * rot (Complex.arg (T.foot E))) := by
    change rot θ * T.foot E = _; rw [← hfoot_polar]
  have hw_eq : x / u = (((‖x‖ / T.radius : ℝ) : ℂ) * rot (Complex.arg (x / u))) := by
    rw [← hnorm_div]; exact hw_polar
  calc
    x = u * (x / u) := (mul_div_cancel₀ x hu_ne).symm
    _ = (rot θ * ((T.radius : ℂ) * rot (Complex.arg (T.foot E)))) *
          (((‖x‖ / T.radius : ℝ) : ℂ) * rot (Complex.arg (x / u))) :=
        congrArg₂ (· * ·) hu_eq hw_eq
    _ = (‖x‖ : ℂ) * (rot θ * rot (Complex.arg (T.foot E)) * rot (Complex.arg (x / u))) := by
        rw [Complex.ofReal_div]
        field_simp [hr_ne]

private theorem height_eq_rodHeight_of_antipodal (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (hL2 : (L : ℝ) ^ 2 ≤ 1 / 8)
    {E₁ E₂ : TableLeg} (hanti : T.foot E₂ = -T.foot E₁) (θ : ℝ) {c : ℝ}
    (h1 : footHeight (rot θ * T.foot E₁) (T.tiltAC g hg hL θ) c =
      g (footHoriz (rot θ * T.foot E₁) (T.tiltAC g hg hL θ)))
    (h2 : footHeight (rot θ * T.foot E₂) (T.tiltAC g hg hL θ) c =
      g (footHoriz (rot θ * T.foot E₂) (T.tiltAC g hg hL θ))) :
    c = rodHeight T.radius_pos hg hL2 (shadowAngle T hg hL E₁ θ) := by
  set q := T.tiltAC g hg hL θ
  set u := rot θ * T.foot E₁
  set x := footHoriz u q
  have hq1 : ‖q‖ ≤ 1 := ((T.norm_tiltAC_le hg hL θ).trans hL.2.1).trans (by norm_num)
  have hu2 : rot θ * T.foot E₂ = -u := by rw [hanti, mul_neg]
  have hx2 : footHoriz (rot θ * T.foot E₂) q = -x := by
    rw [hu2, footHoriz_eq, tiltShift_eq, inner_neg_left, mul_neg, neg_smul, sub_neg_eq_add]
    simp only [x, footHoriz_eq, tiltShift_eq]
    abel
  have hfoot1 : c + inner ℝ u q = g x := by simpa [footHeight_eq] using h1
  have hfoot2 : c - inner ℝ u q = g (-x) := by
    rw [hx2, hu2, footHeight_eq, inner_neg_left] at h2
    linarith
  set α : ℝ := inner ℝ u q / T.radius
  have hα_sq : ‖x‖ ^ 2 = (T.radius * Real.sqrt (1 - α ^ 2)) ^ 2 := by
    have hpyth := norm_footHoriz_sq_add_inner_sq u q hq1
    have hnu : ‖u‖ = T.radius := by rw [norm_rot_mul, T.norm_foot]
    rw [hnu] at hpyth
    have hα_le1 : α ^ 2 ≤ 1 := by
      have hr : T.radius ≠ 0 := T.radius_pos.ne'
      have hsq : α ^ 2 = inner ℝ u q ^ 2 / T.radius ^ 2 := div_pow _ _ _
      rw [hsq, div_le_one (sq_pos_of_pos T.radius_pos)]
      nlinarith [sq_nonneg ‖x‖]
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hr : T.radius ≠ 0 := T.radius_pos.ne'
    have hmul : T.radius ^ 2 * α ^ 2 = inner ℝ u q ^ 2 := by
      simp only [α]; field_simp [hr]
    linarith
  have hnorm_x : ‖x‖ = T.radius * Real.sqrt (1 - α ^ 2) := by
    have h1 := congrArg Real.sqrt hα_sq
    have hr_pos := T.radius_pos
    rwa [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (by positivity)] at h1
  have hx_eq : x = ((T.radius * Real.sqrt (1 - α ^ 2)) : ℝ) •
      rot (shadowAngle T hg hL E₁ θ) := by
    rw [← hnorm_x]
    exact footHoriz_eq_norm_smul_rot_shadowAngle T hg hL E₁ θ
  have hfix : rodMap T.radius g (shadowAngle T hg hL E₁ θ) α = α := by
    rw [rodMap, ← hx_eq]
    have hr : T.radius ≠ 0 := T.radius_pos.ne'
    simp only [α]
    field_simp [hr]
    linarith
  have hα_le_L : |α| ≤ (L : ℝ) := by
    rw [← hfix]
    have hα1 : |α| ≤ 1 := by
      have hpyth := norm_footHoriz_sq_add_inner_sq u q hq1
      have hnu : ‖u‖ = T.radius := by rw [norm_rot_mul, T.norm_foot]
      rw [hnu] at hpyth
      rw [show |α| = |inner ℝ u q| / T.radius by
        simp only [α, abs_div, abs_of_pos T.radius_pos], div_le_one T.radius_pos]
      nlinarith [sq_abs (inner ℝ u q), sq_nonneg ‖footHoriz u q‖, T.radius_pos]
    exact abs_rodMap_le T.radius_pos hg _ hα1
  have hα_eq : α = rodSlope T.radius_pos hg hL2 (shadowAngle T hg hL E₁ θ) :=
    eq_rodSlope_of_rodMap_eq T.radius_pos hg hL2 _ hα_le_L hfix
  rw [rodHeight, ← hα_eq, ← hx_eq]
  linarith

/-! ### 3. Theorem 5.1 (Stabilization of Rectangular Tables) -/

/-- **Theorem 5.1** (`wobbly28.tex`, lines 719–724; Baritompa, Löwen, Polster & Ross):
every rectangular cyclic table satisfying Equation (4.3) (`T.SmallL L`) can be stabilized by
rotation on any `L`-Lipschitz terrain `g`. -/
theorem RigidTable.IsRectangle.canBeStabilized {T : RigidTable} (hR : T.IsRectangle)
    {g : ℂ → ℝ} {L : NNReal} (hg : LipschitzWith L g) (hL : T.SmallL L) :
    T.CanBeStabilized g := by
  have hL2 : (L : ℝ) ^ 2 ≤ 1 / 8 := (lipschitz_lt_half_of_smallL T hL).2.1
  have hH_cont := continuous_rodHeight T.radius_pos hg hL2
  have hH_per := rodHeight_periodic T.radius_pos hg hL2
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨φ_star, _, hmax_Icc⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr h2pi.le) hH_cont.continuousOn
  have hmax : ∀ φ : ℝ, rodHeight T.radius_pos hg hL2 φ ≤ rodHeight T.radius_pos hg hL2 φ_star := by
    intro φ
    let k : ℤ := ⌊φ / (2 * Real.pi)⌋
    let φ' : ℝ := φ - (k : ℝ) * (2 * Real.pi)
    have hmem : φ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (φ / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (φ / (2 * Real.pi)))
      exact ⟨by linarith, by linarith⟩
    have hval : rodHeight T.radius_pos hg hL2 φ' = rodHeight T.radius_pos hg hL2 φ := by
      have h := hH_per.int_mul (-k) φ
      simpa [φ', sub_eq_add_neg, add_comm] using h
    rw [← hval]
    exact hmax_Icc hmem
  have hcAC : ∀ θ : ℝ,
      T.heightAC g hg hL θ = rodHeight T.radius_pos hg hL2 (shadowAngle T hg hL .A θ) := by
    intro θ
    have hAC := T.isEqualHoveringAC_tiltAC hg hL θ
    exact height_eq_rodHeight_of_antipodal T hg hL hL2 hR.1 θ hAC.2.1 hAC.2.2.1
  have hcBD : ∀ θ : ℝ,
      T.heightBD g hg hL θ = rodHeight T.radius_pos hg hL2 (shadowAngle T hg hL .B θ) := by
    intro θ
    have hBD := (T.equalHoveringBD_of_AC hg hL θ).1
    exact height_eq_rodHeight_of_antipodal T hg hL hL2 hR.2 θ hBD.2.1 hBD.2.2.1
  have hw_eq : ∀ θ : ℝ,
      T.wobbleAC g hg hL θ =
        rodHeight T.radius_pos hg hL2 (shadowAngle T hg hL .A θ) -
          rodHeight T.radius_pos hg hL2 (shadowAngle T hg hL .B θ) := by
    intro θ
    have hdef : T.heightBD g hg hL θ = T.heightAC g hg hL θ - T.wobbleAC g hg hL θ := rfl
    linarith [hcAC θ, hcBD θ]
  obtain ⟨θ₁, hθ₁⟩ := shadowAngle_surjective T hg hL .A φ_star
  obtain ⟨θ₂, hθ₂⟩ := shadowAngle_surjective T hg hL .B φ_star
  have hw₁ : 0 ≤ T.wobbleAC g hg hL θ₁ := by
    rw [hw_eq θ₁, hθ₁]
    linarith [hmax (shadowAngle T hg hL .B θ₁)]
  have hw₂ : T.wobbleAC g hg hL θ₂ ≤ 0 := by
    rw [hw_eq θ₂, hθ₂]
    linarith [hmax (shadowAngle T hg hL .A θ₂)]
  have hzero : ∃ θ : ℝ, T.wobbleAC g hg hL θ = 0 := by
    rcases le_total θ₁ θ₂ with h12 | h21
    · obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' h12
        (T.continuous_wobbleAC hg hL).continuousOn ⟨hw₂, hw₁⟩
      exact ⟨θ, hθ⟩
    · obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc h21
        (T.continuous_wobbleAC hg hL).continuousOn ⟨hw₂, hw₁⟩
      exact ⟨θ, hθ⟩
  obtain ⟨θ, hθ⟩ := hzero
  obtain ⟨q, c, hground⟩ := (T.four_feet_iff_wobbleAC_eq_zero hg hL θ).1.mpr hθ
  exact ⟨θ, q, c, hground⟩

end Papers.arxiv_2004_09260
