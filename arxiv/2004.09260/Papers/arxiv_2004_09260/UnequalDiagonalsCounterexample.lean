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

public import Papers.arxiv_2004_09260.TrapezoidCounterexample
public import Papers.arxiv_2004_09260.UnequalDiagonalsTable
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Always-Wobbling Unequal-Diagonals Counterexample and Theorem C (`arXiv:2004.09260v3`)

This module completes Section 5.5, Proposition 5.8 (`wobbly28.tex`, lines 965–975) and proves the
headline Theorem C (`wobbly28.tex`, lines 192–200) of Antoine Gournay, *Balancing non-rectangular
tables* (`arXiv:2004.09260v3`):

1. **Explicit third-order lower bound (`W_3 ≥ 0.502`)** and **idealised tilt bound (`P₃ ≤ 26.4`)**
   for `cexUnequalTable` on `cexUnequalTerrain ε`, evaluated via exact `ℚ(√3, i)` arithmetic and
   polynomial reduction modulo `Q`.
2. **Remainder bound `R(1e-3) ≤ 0.201 · (1e-3)³`**.
3. **Proposition 5.8 (`proposition_5_8`)**: for every `0 < ε ≤ 1e-3`, `cexUnequalTerrain ε` is
   `L`-Lipschitz with `L ≤ 85ε + 331ε³ ≤ 0.0851`, satisfies `SmallL L`, has `w_AC(θ) ≥ 0.3 ε³ > 0`
   for every `θ`, and cannot be stabilized.
4. **Theorem C (`theorem_C`)**: combines Theorem 5.7 (and Remark 5.9(g)) with Proposition 5.8.

## Main declarations

* `Papers.arxiv_2004_09260.cexUnequalTerrain`
* `Papers.arxiv_2004_09260.proposition_5_8`
* `Papers.arxiv_2004_09260.theorem_C`
-/

public section

namespace Papers.arxiv_2004_09260

private theorem sqrt3_bounds_cex :
    (1732050 : ℝ) / 1000000 < Real.sqrt 3 ∧ Real.sqrt 3 < (1732051 : ℝ) / 1000000 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

/-! ### 1. Counterexample Terrain, `W_3 ≥ 0.502`, `P₃ ≤ 26.4`, and `R(1e-3) ≤ 0.201 (1e-3)³` -/

private noncomputable def uneqB : ℂ := -80 * rot (Real.pi / 6)

private theorem uneqB_eq_qNum3 : uneqB = qNum3 0 (-40) (-40) 0 := by
  rw [uneqB, rot_pi_div_six_eq_qNum3]
  apply Complex.ext <;> simp [qNum3_eq] <;> ring

private noncomputable def uneqA10 : ℂ := qNum3 (-12990 / 1000) 0 5 0
private noncomputable def uneqA15 : ℂ := qNum3 (765 / 1000) 0 (379 / 1000) 0
private noncomputable def uneqA20 : ℂ := qNum3 (4046 / 1000) 0 (-7952 / 1000) 0

private noncomputable def uneqG3 (z : ℂ) : ℝ :=
  (uneqA10 * z ^ 10 + uneqA15 * z ^ 15 + uneqA20 * z ^ 20).re

/-- The explicit polynomial-on-disc radial counterexample terrain `g_ε` of Proposition 5.8
(`wobbly28.tex`, lines 968–970). -/
@[expose]
noncomputable def cexUnequalTerrain (ε : ℝ) : ℂ → ℝ :=
  radialExtend fun z ↦
    ε * ((z ^ 5).re - 40 * (‖z‖ ^ 2 - 1) * (rot (Real.pi / 6) * z ^ 10).re) +
      ε ^ 3 * ((((-(12990 / 1000 : ℝ) : ℂ) + (5 : ℂ) * Complex.I) * z ^ 10 +
        (((765 / 1000 : ℝ) : ℂ) + ((379 / 1000 : ℝ) : ℂ) * Complex.I) * z ^ 15 +
        (((4046 / 1000 : ℝ) : ℂ) - ((7952 / 1000 : ℝ) : ℂ) * Complex.I) * z ^ 20).re)

private theorem uneq_W3_ge (θ : ℝ) :
    (502 : ℝ) / 1000 ≤
      cexUnequalTable.thirdOrderWobble (cexBaseTerrain 5 uneqB) θ +
        cexUnequalTable.idealWobble uneqG3 θ := by
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_bounds_cex
  obtain ⟨hM2_lo, _⟩ := cexUnequalTable_M2_bounds
  have hM2_pos : 0 < uneqM2 := by linarith only [hM2_lo]
  obtain ⟨_, hm3, _, _, _, hm8, hm10, hm12, hm15, hm20⟩ := cexUnequalTable_modeMultiplier_vals
  obtain ⟨hxp, hxm⟩ := cexUnequalTable_xiPlus_xiMinus
  have hge := cexUnequalTable.thirdOrderWobble_plus_cancel_ge cexUnequalTable_radius
    (k := 5) (by norm_num) cexUnequalTable_five_mem_degenerateModes
    uneqB uneqA10 uneqA15 uneqA20 θ
  change _ ≤ cexUnequalTable.thirdOrderWobble (cexBaseTerrain 5 uneqB) θ +
      cexUnequalTable.idealWobble uneqG3 θ at hge
  have hS_eq : cexUnequalTable.cexS 5 = qNum3 0 (-9 / 128) (9 / 128) 0 * (uneqM2 : ℂ) := by
    rw [RigidTable.cexS_eq, show (2 * ((5 : ℕ) : ℤ) + 2) = (12 : ℤ) by norm_num,
      show (2 * ((5 : ℕ) : ℤ) - 2) = (8 : ℤ) by norm_num,
      show (2 * ((5 : ℕ) : ℤ)) = (10 : ℤ) by norm_num, hm12, hm10, hm8, hxp, hxm]
    have hq2 : qNum3 2 0 0 0 = (2 : ℂ) := by apply Complex.ext <;> simp [qNum3_eq]
    rw [← hq2, qNum3_star, neg_zero, sq, sq]
    calc
      qNum3 0 (-1 / 32) (-5 / 8) 0 * ↑uneqM2 *
          (qNum3 0 0 0 (-(-1 / 2)) * qNum3 0 0 0 (-(-1 / 2))) +
          qNum3 2 0 0 0 * (qNum3 0 0 (9 / 16) 0 * ↑uneqM2) * qNum3 0 0 0 (-(-1 / 2)) *
            qNum3 0 0 0 (1 / 4) +
          qNum3 0 (1 / 2) (-1 / 8) 0 * ↑uneqM2 * (qNum3 0 0 0 (1 / 4) * qNum3 0 0 0 (1 / 4))
        = (qNum3 0 (-1 / 32) (-5 / 8) 0 *
            (qNum3 0 0 0 (-(-1 / 2)) * qNum3 0 0 0 (-(-1 / 2))) +
            qNum3 2 0 0 0 * qNum3 0 0 (9 / 16) 0 * qNum3 0 0 0 (-(-1 / 2)) * qNum3 0 0 0 (1 / 4) +
            qNum3 0 (1 / 2) (-1 / 8) 0 * (qNum3 0 0 0 (1 / 4) * qNum3 0 0 0 (1 / 4))) *
            (uneqM2 : ℂ) := by ring
      _ = qNum3 0 (-9 / 128) (9 / 128) 0 * (uneqM2 : ℂ) := by
            simp only [qNum3_mul, qNum3_add]; norm_num
  have hkap_eq : cexUnequalTable.cexKappa 5 uneqB = (45 / 32) * uneqM2 := by
    rw [RigidTable.cexKappa_eq, uneqB_eq_qNum3, hS_eq, ← mul_assoc, qNum3_mul]
    norm_num; simp [qNum3_eq]; ring
  have hAk_eq : cexUnequalTable.cexAk 5 = qNum3 (-45 / 128) 0 0 (75 / 128) * (uneqM2 : ℂ) := by
    rw [RigidTable.cexAk_eq, show ((5 : ℕ) : ℤ) - 2 = (3 : ℤ) by norm_num, hm3, hxp, hxm]
    have hq54 : qNum3 (5 / 4) 0 0 0 = ((5 : ℕ) : ℂ) / 4 := by
      apply Complex.ext <;> simp [qNum3_eq]
    have hq2 : qNum3 2 0 0 0 = (2 : ℂ) := by apply Complex.ext <;> simp [qNum3_eq]
    rw [← hq54, ← hq2, star_mul', qNum3_star, qNum3_star, neg_zero, Complex.star_def,
      Complex.conj_ofReal, sq]
    calc
      qNum3 (5 / 4) 0 0 0 *
          (qNum3 2 0 0 0 * (qNum3 (-1 / 2) 0 0 (1 / 2) * ↑uneqM2) * qNum3 0 0 0 (-1 / 2) *
            qNum3 0 0 0 (1 / 4) +
          qNum3 (-1 / 2) 0 0 (-(1 / 2)) * ↑uneqM2 *
            (qNum3 0 0 0 (-(1 / 4)) * qNum3 0 0 0 (-(1 / 4))))
        = (qNum3 (5 / 4) 0 0 0 *
            (qNum3 2 0 0 0 * qNum3 (-1 / 2) 0 0 (1 / 2) * qNum3 0 0 0 (-1 / 2) *
              qNum3 0 0 0 (1 / 4) +
            qNum3 (-1 / 2) 0 0 (-(1 / 2)) *
              (qNum3 0 0 0 (-(1 / 4)) * qNum3 0 0 0 (-(1 / 4))))) * (uneqM2 : ℂ) := by ring
      _ = qNum3 (-45 / 128) 0 0 (75 / 128) * (uneqM2 : ℂ) := by
            simp only [qNum3_mul, qNum3_add]; norm_num
  have hW10_eq : cexUnequalTable.cexW2k 5 uneqB -
      cexUnequalTable.modeMultiplier (2 * ((5 : ℕ) : ℤ)) * uneqA10 =
      qNum3 0 0 (11691 / 1600) (-135 / 32) * (uneqM2 : ℂ) := by
    rw [RigidTable.cexW2k_eq, show (2 * ((5 : ℕ) : ℤ) - 2) = (8 : ℤ) by norm_num,
      show (2 * ((5 : ℕ) : ℤ) + 2) = (12 : ℤ) by norm_num,
      show (2 * ((5 : ℕ) : ℤ)) = (10 : ℤ) by norm_num, hm8, hm10, hm12, hxp, hxm, uneqB_eq_qNum3,
      uneqA10]
    have hnp : ‖qNum3 0 0 0 (-1 / 2)‖ ^ 2 = 3 / 4 := by
      rw [complex_norm_sq_eq]; simp only [qNum3_eq, zero_add]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linear_combination (1 / 4) * hsq3
    have hnm : ‖qNum3 0 0 0 (1 / 4)‖ ^ 2 = 3 / 16 := by
      rw [complex_norm_sq_eq]; simp only [qNum3_eq, zero_add]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linear_combination (1 / 16) * hsq3
    rw [hnp, hnm]
    have hq_norm : (((3 / 4 + 3 / 16 : ℝ) : ℂ)) = qNum3 (15 / 16) 0 0 0 := by
      apply Complex.ext <;> simp [qNum3_eq]; norm_num
    have hq_b4 : qNum3 0 (-40) (-40) 0 / 4 = qNum3 0 (-10) (-10) 0 := by
      apply Complex.ext <;> simp [qNum3_eq] <;> ring
    rw [hq_norm, hq_b4, qNum3_star, qNum3_star, neg_zero]
    calc
      qNum3 0 (-10) (-10) 0 *
          (qNum3 (15 / 16) 0 0 0 * (qNum3 0 0 (9 / 16) 0 * ↑uneqM2) +
            qNum3 0 0 0 (-1 / 2) * qNum3 0 0 0 (1 / 4) * (qNum3 0 (1 / 2) (-1 / 8) 0 * ↑uneqM2) +
            qNum3 0 0 0 (-(-1 / 2)) * qNum3 0 0 0 (-(1 / 4)) *
              (qNum3 0 (-1 / 32) (-5 / 8) 0 * ↑uneqM2)) -
          qNum3 0 0 (9 / 16) 0 * ↑uneqM2 * qNum3 (-12990 / 1000) 0 5 0
        = (qNum3 0 (-10) (-10) 0 *
            (qNum3 (15 / 16) 0 0 0 * qNum3 0 0 (9 / 16) 0 +
              qNum3 0 0 0 (-1 / 2) * qNum3 0 0 0 (1 / 4) * qNum3 0 (1 / 2) (-1 / 8) 0 +
              qNum3 0 0 0 (-(-1 / 2)) * qNum3 0 0 0 (-(1 / 4)) *
                qNum3 0 (-1 / 32) (-5 / 8) 0) -
            qNum3 0 0 (9 / 16) 0 * qNum3 (-12990 / 1000) 0 5 0) * (uneqM2 : ℂ) := by ring
      _ = qNum3 0 0 (11691 / 1600) (-135 / 32) * (uneqM2 : ℂ) := by
            simp only [qNum3_mul, qNum3_add, qNum3_sub]; norm_num
  have hW15_eq : cexUnequalTable.cexW3k 5 -
      cexUnequalTable.modeMultiplier (3 * ((5 : ℕ) : ℤ)) * uneqA15 =
      qNum3 (10623 / 25600) (-30699 / 128000) (-3411 / 128000) (393 / 25600) * (uneqM2 : ℂ) := by
    rw [RigidTable.cexW3k_eq, show ((5 : ℕ) : ℤ) - 2 = (3 : ℤ) by norm_num,
      show (3 * ((5 : ℕ) : ℤ)) = (15 : ℤ) by norm_num, hm3, hm15, hxp, uneqA15]
    have hq54 : qNum3 (5 / 4) 0 0 0 = ((5 : ℕ) : ℂ) / 4 := by
      apply Complex.ext <;> simp [qNum3_eq]
    rw [← hq54, sq]
    calc
      qNum3 (5 / 4) 0 0 0 * (qNum3 (-1 / 2) 0 0 (1 / 2) * ↑uneqM2) *
          (qNum3 0 0 0 (-1 / 2) * qNum3 0 0 0 (-1 / 2)) -
          qNum3 (9 / 128) 0 0 (-81 / 128) * ↑uneqM2 * qNum3 (765 / 1000) 0 (379 / 1000) 0
        = (qNum3 (5 / 4) 0 0 0 * qNum3 (-1 / 2) 0 0 (1 / 2) *
            (qNum3 0 0 0 (-1 / 2) * qNum3 0 0 0 (-1 / 2)) -
            qNum3 (9 / 128) 0 0 (-81 / 128) * qNum3 (765 / 1000) 0 (379 / 1000) 0) *
            (uneqM2 : ℂ) := by ring
      _ = qNum3 (10623 / 25600) (-30699 / 128000) (-3411 / 128000) (393 / 25600) *
            (uneqM2 : ℂ) := by simp only [qNum3_mul, qNum3_sub]; norm_num
  have hW20_eq : cexUnequalTable.cexW4k 5 uneqB -
      cexUnequalTable.modeMultiplier (4 * ((5 : ℕ) : ℤ)) * uneqA20 =
      qNum3 (-14193 / 12800) (163863 / 256000) (-18207 / 6400) (105111 / 64000) *
        (uneqM2 : ℂ) := by
    rw [RigidTable.cexW4k_eq, show (2 * ((5 : ℕ) : ℤ) - 2) = (8 : ℤ) by norm_num,
      show (2 * ((5 : ℕ) : ℤ) + 2) = (12 : ℤ) by norm_num,
      show (2 * ((5 : ℕ) : ℤ)) = (10 : ℤ) by norm_num,
      show (4 * ((5 : ℕ) : ℤ)) = (20 : ℤ) by norm_num, hm8, hm10, hm12, hm20, hxp, hxm,
      uneqB_eq_qNum3, uneqA20]
    have hq_b8 : qNum3 0 (-40) (-40) 0 / 8 = qNum3 0 (-5) (-5) 0 := by
      apply Complex.ext <;> simp [qNum3_eq] <;> ring
    have hq2 : qNum3 2 0 0 0 = (2 : ℂ) := by apply Complex.ext <;> simp [qNum3_eq]
    rw [hq_b8, ← hq2, qNum3_star, neg_zero, sq, sq]
    calc
      qNum3 0 (-5) (-5) 0 *
          (qNum3 0 0 0 (-1 / 2) * qNum3 0 0 0 (-1 / 2) * (qNum3 0 (1 / 2) (-1 / 8) 0 * ↑uneqM2) +
            qNum3 2 0 0 0 * qNum3 0 0 0 (-1 / 2) * qNum3 0 0 0 (-(1 / 4)) *
              (qNum3 0 0 (9 / 16) 0 * ↑uneqM2) +
            qNum3 0 0 0 (-(1 / 4)) * qNum3 0 0 0 (-(1 / 4)) *
              (qNum3 0 (-1 / 32) (-5 / 8) 0 * ↑uneqM2)) -
          qNum3 0 (-81 / 512) (45 / 64) 0 * ↑uneqM2 * qNum3 (4046 / 1000) 0 (-7952 / 1000) 0
        = (qNum3 0 (-5) (-5) 0 *
            (qNum3 0 0 0 (-1 / 2) * qNum3 0 0 0 (-1 / 2) * qNum3 0 (1 / 2) (-1 / 8) 0 +
              qNum3 2 0 0 0 * qNum3 0 0 0 (-1 / 2) * qNum3 0 0 0 (-(1 / 4)) *
                qNum3 0 0 (9 / 16) 0 +
              qNum3 0 0 0 (-(1 / 4)) * qNum3 0 0 0 (-(1 / 4)) * qNum3 0 (-1 / 32) (-5 / 8) 0) -
            qNum3 0 (-81 / 512) (45 / 64) 0 * qNum3 (4046 / 1000) 0 (-7952 / 1000) 0) *
            (uneqM2 : ℂ) := by ring
      _ = qNum3 (-14193 / 12800) (163863 / 256000) (-18207 / 6400) (105111 / 64000) *
            (uneqM2 : ℂ) := by simp only [qNum3_mul, qNum3_add, qNum3_sub]; norm_num
  have hAk_le : ‖cexUnequalTable.cexAk 5‖ ≤ (10741 / 10000) * uneqM2 := by
    rw [hAk_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM2_pos.le]
    refine mul_le_mul_of_nonneg_right ?_ hM2_pos.le
    have hsq : ‖qNum3 (-45 / 128) 0 0 (75 / 128)‖ ^ 2 ≤ (10741 / 10000) ^ 2 := by
      rw [complex_norm_sq_eq]; simp only [qNum3_eq, zero_mul, add_zero, zero_add]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith only [hsq3]
    nlinarith only [hsq, norm_nonneg (qNum3 (-45 / 128) 0 0 (75 / 128))]
  have hE10_le : ‖cexUnequalTable.cexW2k 5 uneqB -
      cexUnequalTable.modeMultiplier (2 * ((5 : ℕ) : ℤ)) * uneqA10‖ ≤ (3 / 10000) * uneqM2 := by
    rw [hW10_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM2_pos.le]
    refine mul_le_mul_of_nonneg_right ?_ hM2_pos.le
    have hsq : ‖qNum3 0 0 (11691 / 1600) (-135 / 32)‖ ^ 2 ≤ (3 / 10000) ^ 2 := by
      rw [complex_norm_sq_eq]; simp only [qNum3_eq, zero_mul, add_zero, zero_pow two_ne_zero]
      have h1 : |11691 / 1600 + (-135 / 32) * Real.sqrt 3| ≤ 3 / 10000 := by
        rw [abs_le]; constructor <;> linarith only [hs3_lo, hs3_hi]
      nlinarith [sq_abs (11691 / 1600 + (-135 / 32) * Real.sqrt 3)]
    nlinarith only [hsq, norm_nonneg (qNum3 0 0 (11691 / 1600) (-135 / 32))]
  have hE15_le : ‖cexUnequalTable.cexW3k 5 -
      cexUnequalTable.modeMultiplier (3 * ((5 : ℕ) : ℤ)) * uneqA15‖ ≤ (6 / 10000) * uneqM2 := by
    rw [hW15_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM2_pos.le]
    refine mul_le_mul_of_nonneg_right ?_ hM2_pos.le
    have hsq : ‖qNum3 (10623 / 25600) (-30699 / 128000) (-3411 / 128000) (393 / 25600)‖ ^ 2 ≤
        (6 / 10000) ^ 2 := by
      rw [complex_norm_sq_eq]; simp only [qNum3_eq]
      have hr : |10623 / 25600 + (-30699 / 128000) * Real.sqrt 3| ≤ 5 / 10000 := by
        rw [abs_le]; constructor <;> linarith only [hs3_lo, hs3_hi]
      have hi : |-3411 / 128000 + (393 / 25600) * Real.sqrt 3| ≤ 1 / 10000 := by
        rw [abs_le]; constructor <;> linarith only [hs3_lo, hs3_hi]
      nlinarith [sq_abs (10623 / 25600 + (-30699 / 128000) * Real.sqrt 3),
        sq_abs (-3411 / 128000 + (393 / 25600) * Real.sqrt 3)]
    nlinarith only [hsq,
      norm_nonneg (qNum3 (10623 / 25600) (-30699 / 128000) (-3411 / 128000) (393 / 25600))]
  have hE20_le : ‖cexUnequalTable.cexW4k 5 uneqB -
      cexUnequalTable.modeMultiplier (4 * ((5 : ℕ) : ℤ)) * uneqA20‖ ≤ (5 / 10000) * uneqM2 := by
    rw [hW20_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM2_pos.le]
    refine mul_le_mul_of_nonneg_right ?_ hM2_pos.le
    have hsq : ‖qNum3 (-14193 / 12800) (163863 / 256000) (-18207 / 6400) (105111 / 64000)‖ ^ 2 ≤
        (5 / 10000) ^ 2 := by
      rw [complex_norm_sq_eq]; simp only [qNum3_eq]
      have hr : |-14193 / 12800 + (163863 / 256000) * Real.sqrt 3| ≤ 3 / 10000 := by
        rw [abs_le]; constructor <;> linarith only [hs3_lo, hs3_hi]
      have hi : |-18207 / 6400 + (105111 / 64000) * Real.sqrt 3| ≤ 3 / 10000 := by
        rw [abs_le]; constructor <;> linarith only [hs3_lo, hs3_hi]
      nlinarith [sq_abs (-14193 / 12800 + (163863 / 256000) * Real.sqrt 3),
        sq_abs (-18207 / 6400 + (105111 / 64000) * Real.sqrt 3)]
    nlinarith only [hsq,
      norm_nonneg (qNum3 (-14193 / 12800) (163863 / 256000) (-18207 / 6400) (105111 / 64000))]
  have h1 : (502 : ℝ) / 1000 ≤ cexUnequalTable.cexKappa 5 uneqB -
      ‖cexUnequalTable.cexAk 5‖ -
      ‖cexUnequalTable.cexW2k 5 uneqB -
        cexUnequalTable.modeMultiplier (2 * ((5 : ℕ) : ℤ)) * uneqA10‖ -
      ‖cexUnequalTable.cexW3k 5 -
        cexUnequalTable.modeMultiplier (3 * ((5 : ℕ) : ℤ)) * uneqA15‖ -
      ‖cexUnequalTable.cexW4k 5 uneqB -
        cexUnequalTable.modeMultiplier (4 * ((5 : ℕ) : ℤ)) * uneqA20‖ := by
    rw [hkap_eq]
    linarith only [hAk_le, hE10_le, hE15_le, hE20_le, hM2_lo]
  exact h1.trans hge

private theorem uneq_tiltCoeff_of_deg3 {j : ℕ} {c₀ c₁ c₂ c₃ : ℂ}
    (h : ∀ E : TableLeg, cexUnequalTable.unitFoot E ^ j =
      c₀ + c₁ * cexUnequalTable.unitFoot E + c₂ * cexUnequalTable.unitFoot E ^ 2 +
      c₃ * cexUnequalTable.unitFoot E ^ 3) :
    cexUnequalTable.tiltCoeffPlus j =
      c₂ * cexUnequalTable.tiltCoeffPlus 2 + c₃ * cexUnequalTable.tiltCoeffPlus 3 ∧
    cexUnequalTable.tiltCoeffMinus j =
      star c₁ + star c₂ * cexUnequalTable.tiltCoeffMinus 2 +
      star c₃ * cexUnequalTable.tiltCoeffMinus 3 := by
  set D₁ := cexUnequalTable.unitFoot .A - cexUnequalTable.unitFoot .C
  set D₂ := cexUnequalTable.unitFoot .B - cexUnequalTable.unitFoot .D
  set Δ : ℝ := (star D₁ * D₂).im
  have hΔ : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr cexUnequalTable.unitFoot_diag_cross_ne_zero
  have h2IΔ : (2 : ℂ) * Complex.I * (Δ : ℂ) = D₂ * star D₁ - D₁ * star D₂ := by
    apply Complex.ext <;> simp [Δ] <;> ring
  have hE1 : cexUnequalTable.unitFoot .A ^ j - cexUnequalTable.unitFoot .C ^ j =
      c₁ * D₁ + c₂ * (cexUnequalTable.unitFoot .A ^ 2 - cexUnequalTable.unitFoot .C ^ 2) +
      c₃ * (cexUnequalTable.unitFoot .A ^ 3 - cexUnequalTable.unitFoot .C ^ 3) := by
    rw [h .A, h .C]; simp only [D₁]; ring
  have hE2 : cexUnequalTable.unitFoot .B ^ j - cexUnequalTable.unitFoot .D ^ j =
      c₁ * D₂ + c₂ * (cexUnequalTable.unitFoot .B ^ 2 - cexUnequalTable.unitFoot .D ^ 2) +
      c₃ * (cexUnequalTable.unitFoot .B ^ 3 - cexUnequalTable.unitFoot .D ^ 3) := by
    rw [h .B, h .D]; simp only [D₂]; ring
  constructor
  · simp only [RigidTable.tiltCoeffPlus_eq]
    change (D₂ * (cexUnequalTable.unitFoot .A ^ j - cexUnequalTable.unitFoot .C ^ j) -
        D₁ * (cexUnequalTable.unitFoot .B ^ j - cexUnequalTable.unitFoot .D ^ j)) /
        (2 * Complex.I * (Δ : ℂ)) =
      c₂ * ((D₂ * (cexUnequalTable.unitFoot .A ^ 2 - cexUnequalTable.unitFoot .C ^ 2) -
        D₁ * (cexUnequalTable.unitFoot .B ^ 2 - cexUnequalTable.unitFoot .D ^ 2)) /
        (2 * Complex.I * (Δ : ℂ))) +
      c₃ * ((D₂ * (cexUnequalTable.unitFoot .A ^ 3 - cexUnequalTable.unitFoot .C ^ 3) -
        D₁ * (cexUnequalTable.unitFoot .B ^ 3 - cexUnequalTable.unitFoot .D ^ 3)) /
        (2 * Complex.I * (Δ : ℂ)))
    rw [hE1, hE2]
    field_simp [hΔ]; ring
  · simp only [RigidTable.tiltCoeffMinus_eq]
    change (D₂ * star (cexUnequalTable.unitFoot .A ^ j - cexUnequalTable.unitFoot .C ^ j) -
        D₁ * star (cexUnequalTable.unitFoot .B ^ j - cexUnequalTable.unitFoot .D ^ j)) /
        (2 * Complex.I * (Δ : ℂ)) =
      star c₁ +
      star c₂ * ((D₂ * star (cexUnequalTable.unitFoot .A ^ 2 - cexUnequalTable.unitFoot .C ^ 2) -
        D₁ * star (cexUnequalTable.unitFoot .B ^ 2 - cexUnequalTable.unitFoot .D ^ 2)) /
        (2 * Complex.I * (Δ : ℂ))) +
      star c₃ * ((D₂ * star (cexUnequalTable.unitFoot .A ^ 3 - cexUnequalTable.unitFoot .C ^ 3) -
        D₁ * star (cexUnequalTable.unitFoot .B ^ 3 - cexUnequalTable.unitFoot .D ^ 3)) /
        (2 * Complex.I * (Δ : ℂ)))
    rw [hE1, hE2]
    simp only [star_add, star_mul']
    field_simp [hΔ]
    linear_combination -star c₁ * h2IΔ

private theorem norm_le_of_re_im_bounds {z : ℂ} {rl ru il iu B : ℝ}
    (hr : rl ≤ z.re ∧ z.re ≤ ru) (hi : il ≤ z.im ∧ z.im ≤ iu) (hB : 0 ≤ B)
    (hsq : max (rl ^ 2) (ru ^ 2) + max (il ^ 2) (iu ^ 2) ≤ B ^ 2) :
    ‖z‖ ≤ B := by
  have hz2 : z.re ^ 2 ≤ max (rl ^ 2) (ru ^ 2) := by
    by_cases h : 0 ≤ z.re
    · exact le_trans (by nlinarith only [hr.2, h]) (le_max_right _ _)
    · exact le_trans (by nlinarith only [hr.1, h]) (le_max_left _ _)
  have hi2 : z.im ^ 2 ≤ max (il ^ 2) (iu ^ 2) := by
    by_cases h : 0 ≤ z.im
    · exact le_trans (by nlinarith only [hi.2, h]) (le_max_right _ _)
    · exact le_trans (by nlinarith only [hi.1, h]) (le_max_left _ _)
  have hn2 : ‖z‖ ^ 2 ≤ B ^ 2 := by
    rw [complex_norm_sq_eq]; linarith only [hz2, hi2, hsq]
  nlinarith only [hn2, norm_nonneg z, hB]

private theorem uneq_tilt_bounds (θ : ℝ) :
    ‖cexUnequalTable.idealTilt (cexBaseTerrain 5 uneqB) θ‖ ≤ (12991 : ℝ) / 10000 ∧
    ‖cexUnequalTable.idealTilt uneqG3 θ‖ ≤ (264 : ℝ) / 10 := by
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_bounds_cex
  constructor
  · rw [cexUnequalTable.idealTilt_cexBaseTerrain cexUnequalTable_radius
      cexUnequalTable_five_mem_degenerateModes, norm_mul, norm_rot, one_mul]
    obtain ⟨hxp, hxm⟩ := cexUnequalTable_xiPlus_xiMinus
    have hnp : ‖cexUnequalTable.xiPlus 5‖ = Real.sqrt 3 / 2 := by
      rw [hxp]
      have hsq : ‖qNum3 0 0 0 (-1 / 2)‖ ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
        rw [complex_norm_sq_eq]; simp only [qNum3_eq]; ring
      nlinarith only [hsq, norm_nonneg (qNum3 0 0 0 (-1 / 2)), Real.sqrt_nonneg 3]
    have hnm : ‖cexUnequalTable.xiMinus 5‖ = Real.sqrt 3 / 4 := by
      rw [hxm]
      have hsq : ‖qNum3 0 0 0 (1 / 4)‖ ^ 2 = (Real.sqrt 3 / 4) ^ 2 := by
        rw [complex_norm_sq_eq]; simp only [qNum3_eq]; ring
      nlinarith only [hsq, norm_nonneg (qNum3 0 0 0 (1 / 4)), Real.sqrt_nonneg 3]
    calc
      ‖cexUnequalTable.xiPlus 5 * rot ((5 : ℝ) * θ) +
          cexUnequalTable.xiMinus 5 * rot (-((5 : ℝ) * θ))‖
        ≤ ‖cexUnequalTable.xiPlus 5 * rot ((5 : ℝ) * θ)‖ +
            ‖cexUnequalTable.xiMinus 5 * rot (-((5 : ℝ) * θ))‖ := norm_add_le _ _
      _ = ‖cexUnequalTable.xiPlus 5‖ + ‖cexUnequalTable.xiMinus 5‖ := by
            simp only [norm_mul, norm_rot, mul_one]
      _ ≤ 12991 / 10000 := by rw [hnp, hnm]; linarith only [hs3_hi]
  · obtain ⟨hxp2, hxm2, hxp3, hxm3⟩ := cexUnequalTable_tiltCoeff_low_boxes
    obtain ⟨hp10, hm10⟩ := uneq_tiltCoeff_of_deg3 (j := 10)
      (fun E ↦ (cexUnequalTable_pow_rems E).2.2.2.1)
    obtain ⟨hp15, hm15⟩ := uneq_tiltCoeff_of_deg3 (j := 15)
      (fun E ↦ (cexUnequalTable_pow_rems E).2.2.2.2.2.1)
    obtain ⟨hp20, hm20⟩ := uneq_tiltCoeff_of_deg3 (j := 20)
      (fun E ↦ (cexUnequalTable_pow_rems E).2.2.2.2.2.2)
    have hnp10 : ‖cexUnequalTable.tiltCoeffPlus 10‖ ≤ 964 / 1000 := by
      rw [hp10]
      refine norm_le_of_re_im_bounds (rl := -13 / 1000) (ru := -1 / 1000)
        (il := 950 / 1000) (iu := 963 / 1000) ?_ ?_ (by norm_num) (by norm_num)
      · simp only [Complex.add_re, Complex.mul_re, qNum3_eq]
        constructor <;> nlinarith only [hs3_lo, hs3_hi, hxp2.1.1, hxp2.1.2, hxp2.2.1, hxp2.2.2,
          hxp3.1.1, hxp3.1.2, hxp3.2.1, hxp3.2.2]
      · simp only [Complex.add_im, Complex.mul_im, qNum3_eq]
        constructor <;> nlinarith only [hs3_lo, hs3_hi, hxp2.1.1, hxp2.1.2, hxp2.2.1, hxp2.2.2,
          hxp3.1.1, hxp3.1.2, hxp3.2.1, hxp3.2.2]
    have hnm10 : ‖cexUnequalTable.tiltCoeffMinus 10‖ ≤ 202 / 1000 := by
      rw [hm10, qNum3_star, qNum3_star, qNum3_star]
      refine norm_le_of_re_im_bounds (rl := -162 / 1000) (ru := -149 / 1000)
        (il := -119 / 1000) (iu := -107 / 1000) ?_ ?_ (by norm_num) (by norm_num)
      · simp only [Complex.add_re, Complex.mul_re, qNum3_eq]
        constructor <;> nlinarith only [hs3_lo, hs3_hi, hxm2.1.1, hxm2.1.2, hxm2.2.1, hxm2.2.2,
          hxm3.1.1, hxm3.1.2, hxm3.2.1, hxm3.2.2]
      · simp only [Complex.add_im, Complex.mul_im, qNum3_eq]
        constructor <;> nlinarith only [hs3_lo, hs3_hi, hxm2.1.1, hxm2.1.2, hxm2.2.1, hxm2.2.2,
          hxm3.1.1, hxm3.1.2, hxm3.2.1, hxm3.2.2]
    have hnp15 : ‖cexUnequalTable.tiltCoeffPlus 15‖ ≤ 176 / 1000 := by
      rw [hp15]
      refine norm_le_of_re_im_bounds (rl := 129 / 1000) (ru := 138 / 1000)
        (il := -109 / 1000) (iu := -100 / 1000) ?_ ?_ (by norm_num) (by norm_num)
      · simp only [Complex.add_re, Complex.mul_re, qNum3_eq]
        constructor <;> nlinarith only [hs3_lo, hs3_hi, hxp2.1.1, hxp2.1.2, hxp2.2.1, hxp2.2.2,
          hxp3.1.1, hxp3.1.2, hxp3.2.1, hxp3.2.2]
      · simp only [Complex.add_im, Complex.mul_im, qNum3_eq]
        constructor <;> nlinarith only [hs3_lo, hs3_hi, hxp2.1.1, hxp2.1.2, hxp2.2.1, hxp2.2.2,
          hxp3.1.1, hxp3.1.2, hxp3.2.1, hxp3.2.2]
    have hnm15 : ‖cexUnequalTable.tiltCoeffMinus 15‖ ≤ 323 / 1000 := by
      rw [hm15, qNum3_star, qNum3_star, qNum3_star]
      refine norm_le_of_re_im_bounds (rl := 312 / 1000) (ru := 321 / 1000)
        (il := -34 / 1000) (iu := -25 / 1000) ?_ ?_ (by norm_num) (by norm_num)
      · simp only [Complex.add_re, Complex.mul_re, qNum3_eq]
        constructor <;> nlinarith only [hs3_lo, hs3_hi, hxm2.1.1, hxm2.1.2, hxm2.2.1, hxm2.2.2,
          hxm3.1.1, hxm3.1.2, hxm3.2.1, hxm3.2.2]
      · simp only [Complex.add_im, Complex.mul_im, qNum3_eq]
        constructor <;> nlinarith only [hs3_lo, hs3_hi, hxm2.1.1, hxm2.1.2, hxm2.2.1, hxm2.2.2,
          hxm3.1.1, hxm3.1.2, hxm3.2.1, hxm3.2.2]
    have hnp20 : ‖cexUnequalTable.tiltCoeffPlus 20‖ ≤ 573 / 1000 := by
      rw [hp20]
      refine norm_le_of_re_im_bounds (rl := -152 / 1000) (ru := -142 / 1000)
        (il := -552 / 1000) (iu := -543 / 1000) ?_ ?_ (by norm_num) (by norm_num)
      · simp only [Complex.add_re, Complex.mul_re, qNum3_eq]
        constructor <;> nlinarith only [hs3_lo, hs3_hi, hxp2.1.1, hxp2.1.2, hxp2.2.1, hxp2.2.2,
          hxp3.1.1, hxp3.1.2, hxp3.2.1, hxp3.2.2]
      · simp only [Complex.add_im, Complex.mul_im, qNum3_eq]
        constructor <;> nlinarith only [hs3_lo, hs3_hi, hxp2.1.1, hxp2.1.2, hxp2.2.1, hxp2.2.2,
          hxp3.1.1, hxp3.1.2, hxp3.2.1, hxp3.2.2]
    have hnm20 : ‖cexUnequalTable.tiltCoeffMinus 20‖ ≤ 497 / 1000 := by
      rw [hm20, qNum3_star, qNum3_star, qNum3_star]
      refine norm_le_of_re_im_bounds (rl := -171 / 1000) (ru := -161 / 1000)
        (il := -466 / 1000) (iu := -457 / 1000) ?_ ?_ (by norm_num) (by norm_num)
      · simp only [Complex.add_re, Complex.mul_re, qNum3_eq]
        constructor <;> nlinarith only [hs3_lo, hs3_hi, hxm2.1.1, hxm2.1.2, hxm2.2.1, hxm2.2.2,
          hxm3.1.1, hxm3.1.2, hxm3.2.1, hxm3.2.2]
      · simp only [Complex.add_im, Complex.mul_im, qNum3_eq]
        constructor <;> nlinarith only [hs3_lo, hs3_hi, hxm2.1.1, hxm2.1.2, hxm2.2.1, hxm2.2.2,
          hxm3.1.1, hxm3.1.2, hxm3.2.1, hxm3.2.2]
    have ha10 : ‖uneqA10‖ ≤ 1392 / 100 := by
      have hsq : ‖uneqA10‖ ^ 2 ≤ (1392 / 100) ^ 2 := by
        rw [complex_norm_sq_eq]; simp only [uneqA10, qNum3_eq]; norm_num
      nlinarith only [hsq, norm_nonneg uneqA10]
    have ha15 : ‖uneqA15‖ ≤ 854 / 1000 := by
      have hsq : ‖uneqA15‖ ^ 2 ≤ (854 / 1000) ^ 2 := by
        rw [complex_norm_sq_eq]; simp only [uneqA15, qNum3_eq]; norm_num
      nlinarith only [hsq, norm_nonneg uneqA15]
    have ha20 : ‖uneqA20‖ ≤ 8923 / 1000 := by
      have hsq : ‖uneqA20‖ ^ 2 ≤ (8923 / 1000) ^ 2 := by
        rw [complex_norm_sq_eq]; simp only [uneqA20, qNum3_eq]; norm_num
      nlinarith only [hsq, norm_nonneg uneqA20]
    have hsplit : uneqG3 = fun z ↦
        (uneqA10 * z ^ 10).re + (uneqA15 * z ^ 15).re + (uneqA20 * z ^ 20).re := by
      funext z; simp [uneqG3]
    rw [hsplit, cexUnequalTable.idealTilt_add, cexUnequalTable.idealTilt_add]
    have hb10 := (cexUnequalTable.norm_idealTilt_re_mul_pow_le cexUnequalTable_radius
      uneqA10 10 θ).trans (mul_le_mul ha10 (add_le_add hnp10 hnm10)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num))
    have hb15 := (cexUnequalTable.norm_idealTilt_re_mul_pow_le cexUnequalTable_radius
      uneqA15 15 θ).trans (mul_le_mul ha15 (add_le_add hnp15 hnm15)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num))
    have hb20 := (cexUnequalTable.norm_idealTilt_re_mul_pow_le cexUnequalTable_radius
      uneqA20 20 θ).trans (mul_le_mul ha20 (add_le_add hnp20 hnm20)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num))
    have htri := (norm_add_le
        (cexUnequalTable.idealTilt (fun z ↦ (uneqA10 * z ^ 10).re) θ +
          cexUnequalTable.idealTilt (fun z ↦ (uneqA15 * z ^ 15).re) θ)
        (cexUnequalTable.idealTilt (fun z ↦ (uneqA20 * z ^ 20).re) θ)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    linarith only [htri, hb10, hb15, hb20]

private theorem uneq_rem_at_max :
    cexUnequalTable.thirdOrderRem 85 1700 (3305 / 10) (12991 / 10000) (264 / 10) (1 / 1000) ≤
      (201 / 1000 : ℝ) * (1 / 1000) ^ 3 := by
  obtain ⟨_, _, hdMin_ge, hK_le⟩ := cexUnequalTable_geom_bounds
  have hdMin_pos : 0 < cexUnequalTable.dMin := cexUnequalTable.dMin_pos
  have hK_pos : 0 < cexUnequalTable.K := cexUnequalTable.K_pos
  rw [RigidTable.thirdOrderRem_eq]
  set ε : ℝ := 1 / 1000
  set L : ℝ := ε * 85 + ε ^ 3 * (3305 / 10)
  set t₀ : ℝ := L * cexUnequalTable.K
  set t₁ : ℝ := min t₀ (ε * (12991 / 10000) + ε ^ 3 * (264 / 10) +
    (2 * cexUnequalTable.K * L / cexUnequalTable.dMin) * fHalf (t₀ ^ 2) * t₀ ^ 2)
  set Φ₁ : ℝ := fHalf (t₁ ^ 2) * t₁ ^ 2
  set δ : ℝ :=
    ε ^ 3 * (264 / 10) + (2 * cexUnequalTable.K * L / cexUnequalTable.dMin) * Φ₁
  have hL_val : L = 170000661 / 2000000000 := by simp only [L, ε]; norm_num
  have ht₀_nn : 0 ≤ t₀ := mul_nonneg (by rw [hL_val]; norm_num) hK_pos.le
  have ht₀_le : t₀ ≤ 13150 / 100000 := by
    have h1 : L * cexUnequalTable.K ≤ L * (1547 / 1000) := by
      rw [hL_val]; nlinarith only [hK_le]
    change L * cexUnequalTable.K ≤ 13150 / 100000
    rw [hL_val] at h1 ⊢
    linarith only [h1]
  have hf0_le : fHalf (t₀ ^ 2) ≤ 50219 / 100000 := by
    rw [fHalf_eq, div_le_iff₀ (by linarith [Real.sqrt_nonneg (1 - t₀ ^ 2)])]
    have hrt : (99131 : ℝ) / 100000 ≤ Real.sqrt (1 - t₀ ^ 2) := by
      have hsq : ((99131 : ℝ) / 100000) ^ 2 ≤ 1 - t₀ ^ 2 := by nlinarith
      calc
        (99131 : ℝ) / 100000 = Real.sqrt (((99131 : ℝ) / 100000) ^ 2) :=
          (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (1 - t₀ ^ 2) := Real.sqrt_le_sqrt hsq
    linarith
  have hfac_le : 2 * cexUnequalTable.K * L / cexUnequalTable.dMin ≤ 14970 / 100000 := by
    rw [div_le_iff₀ hdMin_pos, hL_val]
    nlinarith
  have hfac_nn : 0 ≤ 2 * cexUnequalTable.K * L / cexUnequalTable.dMin := by
    rw [hL_val]; positivity
  have ht₁_nn : 0 ≤ t₁ := by
    refine le_min ht₀_nn ?_
    have hf0_nn : 0 ≤ fHalf (t₀ ^ 2) := by
      rw [fHalf_eq]; exact div_nonneg zero_le_one (by linarith [Real.sqrt_nonneg (1 - t₀ ^ 2)])
    have : 0 ≤
        (2 * cexUnequalTable.K * L / cexUnequalTable.dMin) * fHalf (t₀ ^ 2) * t₀ ^ 2 :=
      mul_nonneg (mul_nonneg hfac_nn hf0_nn) (sq_nonneg t₀)
    simp only [ε]; linarith
  have ht₁_le : t₁ ≤ 2607 / 1000000 := by
    refine (min_le_right _ _).trans ?_
    have hprod :
        (2 * cexUnequalTable.K * L / cexUnequalTable.dMin) * fHalf (t₀ ^ 2) * t₀ ^ 2 ≤
        (14970 / 100000) * (50219 / 100000) * (13150 / 100000) ^ 2 := by
      have h1 : fHalf (t₀ ^ 2) * t₀ ^ 2 ≤ (50219 / 100000) * (13150 / 100000) ^ 2 := by
        have hsq : t₀ ^ 2 ≤ (13150 / 100000) ^ 2 := by nlinarith
        exact mul_le_mul hf0_le hsq (sq_nonneg t₀) (by norm_num)
      have hf1_nn : 0 ≤ fHalf (t₀ ^ 2) * t₀ ^ 2 := by
        have hf0_nn : 0 ≤ fHalf (t₀ ^ 2) := by
          rw [fHalf_eq]; exact div_nonneg zero_le_one (by linarith [Real.sqrt_nonneg (1 - t₀ ^ 2)])
        exact mul_nonneg hf0_nn (sq_nonneg t₀)
      have hm := mul_le_mul hfac_le h1 hf1_nn (by norm_num)
      linarith only [hm]
    simp only [ε]; linarith
  have hf1_nn : 0 ≤ fHalf (t₁ ^ 2) := by
    rw [fHalf_eq]; exact div_nonneg zero_le_one (by linarith [Real.sqrt_nonneg (1 - t₁ ^ 2)])
  have hf1_le : fHalf (t₁ ^ 2) ≤ 5000009 / 10000000 := by
    rw [fHalf_eq, div_le_iff₀ (by linarith [Real.sqrt_nonneg (1 - t₁ ^ 2)])]
    have hrt : (9999966 : ℝ) / 10000000 ≤ Real.sqrt (1 - t₁ ^ 2) := by
      have hsq : ((9999966 : ℝ) / 10000000) ^ 2 ≤ 1 - t₁ ^ 2 := by nlinarith
      calc
        (9999966 : ℝ) / 10000000 = Real.sqrt (((9999966 : ℝ) / 10000000) ^ 2) :=
          (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (1 - t₁ ^ 2) := Real.sqrt_le_sqrt hsq
    linarith
  have hΦ₁_nn : 0 ≤ Φ₁ := mul_nonneg hf1_nn (sq_nonneg t₁)
  have hΦ₁_le : Φ₁ ≤ 340 / 100000000 := by
    have hsq : t₁ ^ 2 ≤ (2607 / 1000000) ^ 2 := by nlinarith
    have := mul_le_mul hf1_le hsq (sq_nonneg t₁) (by norm_num)
    linarith
  have hδ_nn : 0 ≤ δ := by
    have : 0 ≤ (2 * cexUnequalTable.K * L / cexUnequalTable.dMin) * Φ₁ :=
      mul_nonneg hfac_nn hΦ₁_nn
    simp only [δ, ε]; linarith
  have hδ_le : δ ≤ 536 / 1000000000 := by
    have := mul_le_mul hfac_le hΦ₁_le hΦ₁_nn (by norm_num)
    simp only [δ, ε]; linarith
  have ht1_sub :
      (fHalf (t₁ ^ 2) - 1 / 2) * t₁ ^ 2 ≤ (9 / 10000000) * (2607 / 1000000) ^ 2 := by
    have h1 : fHalf (t₁ ^ 2) - 1 / 2 ≤ 9 / 10000000 := by linarith
    have hsq : t₁ ^ 2 ≤ (2607 / 1000000) ^ 2 := by nlinarith
    exact mul_le_mul h1 hsq (sq_nonneg t₁) (by norm_num)
  have hmid : (t₁ + ε * (12991 / 10000)) * δ ≤
      (2607 / 1000000 + ε * (12991 / 10000)) * (536 / 1000000000) :=
    mul_le_mul (by linarith) hδ_le hδ_nn (by simp only [ε]; norm_num)
  have hΦ_sq : Φ₁ ^ 2 ≤ (340 / 100000000) ^ 2 := by nlinarith
  change ε * 1700 * Φ₁ ^ 2 +
      2 * ε * 85 * ((fHalf (t₁ ^ 2) - 1 / 2) * t₁ ^ 2 +
        (1 / 2) * (t₁ + ε * (12991 / 10000)) * δ) +
      2 * ε ^ 3 * (3305 / 10) * Φ₁ ≤ (201 / 1000 : ℝ) * (1 / 1000) ^ 3
  simp only [ε] at hmid ⊢
  nlinarith

/-! ### 2. Proposition 5.8 and Headline Theorem C -/

/-- **Proposition 5.8** (`wobbly28.tex`, lines 965–975): on `cexUnequalTerrain ε` for any
`0 < ε ≤ 1e-3`, the Lipschitz constant satisfies `L ≤ 85ε + 331ε³ ≤ 0.0851`, `SmallL L` holds,
`w_AC(θ) ≥ 0.3 ε³ > 0` for every `θ`, and `cexUnequalTable` cannot be stabilized. -/
theorem proposition_5_8 {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 1000) :
    ∃ (L : NNReal) (hg : LipschitzWith L (cexUnequalTerrain ε))
      (hL : cexUnequalTable.SmallL L),
      (L : ℝ) ≤ 85 * ε + 331 * ε ^ 3 ∧
      (L : ℝ) ≤ 851 / 10000 ∧
      (∀ θ : ℝ,
        (3 / 10) * ε ^ 3 ≤ cexUnequalTable.wobbleAC (cexUnequalTerrain ε) hg hL θ) ∧
      ¬ cexUnequalTable.CanBeStabilized (cexUnequalTerrain ε) := by
  let L_real : ℝ := ε * 85 + ε ^ 3 * (3305 / 10)
  have hL_nn : 0 ≤ L_real := by positivity
  let L : NNReal := ⟨L_real, hL_nn⟩
  have hL_coe : (L : ℝ) = ε * 85 + ε ^ 3 * (3305 / 10) := rfl
  have hL_le1 : (L : ℝ) ≤ 85 * ε + 331 * ε ^ 3 := by
    rw [hL_coe]; nlinarith [pow_nonneg hε_pos.le 3]
  have hL_le2 : (L : ℝ) ≤ 851 / 10000 := by
    have hε3 : ε ^ 3 ≤ (1 / 1000) ^ 3 := pow_le_pow_left₀ hε_pos.le hε_le 3
    rw [hL_coe]; linarith
  have hb_norm : ‖uneqB‖ = 80 := by
    rw [uneqB, norm_mul, norm_rot, mul_one]; simp
  have hg₁_cd : ContDiff ℝ (⊤ : ℕ∞) (cexBaseTerrain 5 uneqB) :=
    contDiff_cexBaseTerrain 5 uneqB
  have hgrad₁ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖gradC (cexBaseTerrain 5 uneqB) z‖ ≤ 85 := by
    intro z hz
    have h := norm_gradC_cexBaseTerrain_le (k := 5) (by norm_num) uneqB hz
    rw [hb_norm] at h; norm_num at h; exact h
  have hD2₁ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖fderiv ℝ (fderiv ℝ (cexBaseTerrain 5 uneqB)) z‖ ≤ 1700 := by
    intro z hz
    have h := norm_fderiv_fderiv_cexBaseTerrain_le (k := 5) (by norm_num) uneqB hz
    rw [hb_norm] at h; norm_num at h; exact h
  have hg₃_eq : uneqG3 = fun z ↦
      (uneqA10 * z ^ 10).re + (uneqA15 * z ^ 15).re + (uneqA20 * z ^ 20).re := by
    funext z; simp [uneqG3]
  have hg₃_cd : ContDiff ℝ (⊤ : ℕ∞) uneqG3 := by
    rw [hg₃_eq]
    exact ((contDiff_re_mul_pow uneqA10 10).add (contDiff_re_mul_pow uneqA15 15)).add
      (contDiff_re_mul_pow uneqA20 20)
  have hgrad₃ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖gradC uneqG3 z‖ ≤ 3305 / 10 := by
    intro z hz
    have hfd_eq : fderiv ℝ uneqG3 z =
        fderiv ℝ (fun x : ℂ ↦ (uneqA10 * x ^ 10).re) z +
        fderiv ℝ (fun x : ℂ ↦ (uneqA15 * x ^ 15).re) z +
        fderiv ℝ (fun x : ℂ ↦ (uneqA20 * x ^ 20).re) z := by
      have hd10 := ((contDiff_re_mul_pow uneqA10 10).differentiable (by simp) z).hasFDerivAt
      have hd15 := ((contDiff_re_mul_pow uneqA15 15).differentiable (by simp) z).hasFDerivAt
      have hd20 := ((contDiff_re_mul_pow uneqA20 20).differentiable (by simp) z).hasFDerivAt
      rw [hg₃_eq]
      exact ((hd10.add hd15).add hd20).fderiv
    rw [norm_gradC_eq, hfd_eq]
    have h10 := norm_gradC_re_mul_pow_le uneqA10 10 hz
    have h15 := norm_gradC_re_mul_pow_le uneqA15 15 hz
    have h20 := norm_gradC_re_mul_pow_le uneqA20 20 hz
    rw [norm_gradC_eq] at h10 h15 h20
    have ha10 : ‖uneqA10‖ ≤ 1392 / 100 := by
      have hsq : ‖uneqA10‖ ^ 2 ≤ (1392 / 100) ^ 2 := by
        rw [complex_norm_sq_eq]; simp only [uneqA10, qNum3_eq]; norm_num
      nlinarith only [hsq, norm_nonneg uneqA10]
    have ha15 : ‖uneqA15‖ ≤ 854 / 1000 := by
      have hsq : ‖uneqA15‖ ^ 2 ≤ (854 / 1000) ^ 2 := by
        rw [complex_norm_sq_eq]; simp only [uneqA15, qNum3_eq]; norm_num
      nlinarith only [hsq, norm_nonneg uneqA15]
    have ha20 : ‖uneqA20‖ ≤ 8923 / 1000 := by
      have hsq : ‖uneqA20‖ ^ 2 ≤ (8923 / 1000) ^ 2 := by
        rw [complex_norm_sq_eq]; simp only [uneqA20, qNum3_eq]; norm_num
      nlinarith only [hsq, norm_nonneg uneqA20]
    have h10' : ‖fderiv ℝ (fun x : ℂ ↦ (uneqA10 * x ^ 10).re) z‖ ≤ 10 * (1392 / 100) :=
      h10.trans (by norm_num; linarith only [ha10])
    have h15' : ‖fderiv ℝ (fun x : ℂ ↦ (uneqA15 * x ^ 15).re) z‖ ≤ 15 * (854 / 1000) :=
      h15.trans (by norm_num; linarith only [ha15])
    have h20' : ‖fderiv ℝ (fun x : ℂ ↦ (uneqA20 * x ^ 20).re) z‖ ≤ 20 * (8923 / 1000) :=
      h20.trans (by norm_num; linarith only [ha20])
    calc
      ‖fderiv ℝ (fun x : ℂ ↦ (uneqA10 * x ^ 10).re) z +
          fderiv ℝ (fun x : ℂ ↦ (uneqA15 * x ^ 15).re) z +
          fderiv ℝ (fun x : ℂ ↦ (uneqA20 * x ^ 20).re) z‖
        ≤ ‖fderiv ℝ (fun x : ℂ ↦ (uneqA10 * x ^ 10).re) z +
            fderiv ℝ (fun x : ℂ ↦ (uneqA15 * x ^ 15).re) z‖ +
            ‖fderiv ℝ (fun x : ℂ ↦ (uneqA20 * x ^ 20).re) z‖ := norm_add_le _ _
      _ ≤ (‖fderiv ℝ (fun x : ℂ ↦ (uneqA10 * x ^ 10).re) z‖ +
            ‖fderiv ℝ (fun x : ℂ ↦ (uneqA15 * x ^ 15).re) z‖) +
            ‖fderiv ℝ (fun x : ℂ ↦ (uneqA20 * x ^ 20).re) z‖ :=
            add_le_add_left (norm_add_le _ _) _
      _ ≤ 3305 / 10 := by linarith only [h10', h15', h20']
  have hlip₃ : ∀ x ∈ Metric.closedBall (0 : ℂ) 1, ∀ y ∈ Metric.closedBall (0 : ℂ) 1,
      |uneqG3 x - uneqG3 y| ≤ (3305 / 10) * ‖x - y‖ := by
    have hlip := lipschitzOn_closedBall_of_gradC_le (L := ⟨3305 / 10, by norm_num⟩)
      (fun z _ ↦ hg₃_cd.differentiable (by simp) z) hgrad₃
    intro x hx y hy
    have h := hlip.dist_le_mul x hx y hy
    rw [Real.dist_eq, Complex.dist_eq] at h
    exact h
  have heq_disc : ∀ z : ℂ,
      (ε * ((z ^ 5).re - 40 * (‖z‖ ^ 2 - 1) * (rot (Real.pi / 6) * z ^ 10).re) +
        ε ^ 3 * ((((-(12990 / 1000 : ℝ) : ℂ) + (5 : ℂ) * Complex.I) * z ^ 10 +
          (((765 / 1000 : ℝ) : ℂ) + ((379 / 1000 : ℝ) : ℂ) * Complex.I) * z ^ 15 +
          (((4046 / 1000 : ℝ) : ℂ) - ((7952 / 1000 : ℝ) : ℂ) * Complex.I) * z ^ 20).re)) =
      ε * cexBaseTerrain 5 uneqB z + ε ^ 3 * uneqG3 z := by
    intro z
    have h1 : cexBaseTerrain 5 uneqB z =
        (z ^ 5).re - 40 * (‖z‖ ^ 2 - 1) * (rot (Real.pi / 6) * z ^ 10).re := by
      simp only [cexBaseTerrain_eq, radialPerturb_eq, uneqB]
      have hre : (-80 * rot (Real.pi / 6) * z ^ (2 * 5)).re =
          -80 * (rot (Real.pi / 6) * z ^ 10).re := by
        rw [show 2 * 5 = 10 from rfl, mul_assoc, show (-80 : ℂ) = ((-80 : ℝ) : ℂ) by norm_num,
          Complex.re_ofReal_mul]
      rw [hre]; ring
    have ha10' : ((-(12990 / 1000 : ℝ) : ℂ) + (5 : ℂ) * Complex.I) = uneqA10 := by
      apply Complex.ext <;> simp [uneqA10, qNum3_eq]; norm_num
    have ha15' : (((765 / 1000 : ℝ) : ℂ) + ((379 / 1000 : ℝ) : ℂ) * Complex.I) = uneqA15 := by
      apply Complex.ext <;> simp [uneqA15, qNum3_eq]
    have ha20' : (((4046 / 1000 : ℝ) : ℂ) - ((7952 / 1000 : ℝ) : ℂ) * Complex.I) = uneqA20 := by
      apply Complex.ext <;> simp [uneqA20, qNum3_eq]; norm_num
    rw [h1, ha10', ha15', ha20', uneqG3]
  have hg : LipschitzWith L (cexUnequalTerrain ε) := by
    have hbase : LipschitzOnWith L
        (fun z ↦ ε * cexBaseTerrain 5 uneqB z + ε ^ 3 * uneqG3 z) (Metric.closedBall 0 1) := by
      refine lipschitzOn_closedBall_of_gradC_le
        (fun z _ ↦ ((hg₁_cd.differentiable (by simp) z).const_mul ε).add
          ((hg₃_cd.differentiable (by simp) z).const_mul (ε ^ 3))) fun z hz ↦ ?_
      have hd1 := ((hg₁_cd.differentiable (by simp) z).hasFDerivAt).const_mul ε
      have hd3 := ((hg₃_cd.differentiable (by simp) z).hasFDerivAt).const_mul (ε ^ 3)
      have hsum :
          HasFDerivAt (fun x ↦ ε * cexBaseTerrain 5 uneqB x + ε ^ 3 * uneqG3 x)
            (ε • fderiv ℝ (cexBaseTerrain 5 uneqB) z + ε ^ 3 • fderiv ℝ uneqG3 z) z :=
        hd1.add hd3
      rw [norm_gradC_eq, hsum.fderiv]
      calc
        ‖ε • fderiv ℝ (cexBaseTerrain 5 uneqB) z + ε ^ 3 • fderiv ℝ uneqG3 z‖
          ≤ ‖ε • fderiv ℝ (cexBaseTerrain 5 uneqB) z‖ +
              ‖ε ^ 3 • fderiv ℝ uneqG3 z‖ := norm_add_le _ _
        _ = ε * ‖gradC (cexBaseTerrain 5 uneqB) z‖ + ε ^ 3 * ‖gradC uneqG3 z‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hε_pos.le,
                Real.norm_of_nonneg (pow_nonneg hε_pos.le 3), norm_gradC_eq, norm_gradC_eq]
        _ ≤ ε * 85 + ε ^ 3 * (3305 / 10) := by
              have h1 := hgrad₁ z hz
              have h3 := hgrad₃ z hz
              nlinarith [pow_nonneg hε_pos.le 3]
    have hfn : cexUnequalTerrain ε =
        radialExtend (fun z ↦ ε * cexBaseTerrain 5 uneqB z + ε ^ 3 * uneqG3 z) := by
      funext z; simp only [cexUnequalTerrain, radialExtend_eq, heq_disc]
    rw [hfn]
    exact lipschitzWith_radialExtend hbase
  have hL : cexUnequalTable.SmallL L := by
    obtain ⟨_, _, hdMin_ge, hK_le⟩ := cexUnequalTable_geom_bounds
    obtain ⟨hs3_lo, _⟩ := sqrt3_bounds_cex
    have hLK_le : (L : ℝ) * cexUnequalTable.K ≤ 132 / 1000 := by
      nlinarith [hL_le2, hK_le, NNReal.coe_nonneg L, cexUnequalTable.K_pos]
    refine ⟨NNReal.coe_nonneg L, by linarith only [hLK_le], ?_⟩
    rw [cexUnequalTable_radius]
    have hLK_nn : 0 ≤ (L : ℝ) * cexUnequalTable.K :=
      mul_nonneg (NNReal.coe_nonneg L) cexUnequalTable.K_pos.le
    have hsq : ((L : ℝ) * cexUnequalTable.K) ^ 2 ≤ (132 / 1000) ^ 2 := by
      nlinarith only [hLK_le, hLK_nn]
    have hden_ge : (3 : ℝ) ≤ Real.sqrt 3 * cexUnequalTable.dMin := by
      nlinarith only [hs3_lo, hdMin_ge]
    calc
      4 / Real.sqrt 3 * (1 / cexUnequalTable.dMin) * ((L : ℝ) * cexUnequalTable.K) ^ 2
        = 4 * ((L : ℝ) * cexUnequalTable.K) ^ 2 / (Real.sqrt 3 * cexUnequalTable.dMin) := by ring
      _ ≤ 4 * (132 / 1000) ^ 2 / 3 :=
            div_le_div₀ (by positivity) (by linarith only [hsq]) (by norm_num) hden_ge
      _ < 1 := by norm_num
  have hg_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      cexUnequalTerrain ε z = ε * cexBaseTerrain 5 uneqB z + ε ^ 3 * uneqG3 z := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    rw [cexUnequalTerrain, radialExtend_eq_self _ hz', heq_disc]
  have hwob : ∀ θ : ℝ,
      (3 / 10) * ε ^ 3 ≤ cexUnequalTable.wobbleAC (cexUnequalTerrain ε) hg hL θ := by
    intro θ
    have happrox := cexUnequalTable.abs_wobbleAC_sub_thirdOrder_le cexUnequalTable_radius
      hg hL hε_pos (by norm_num : (0 : ℝ) ≤ 85) (by norm_num : (0 : ℝ) ≤ 1700)
      (by norm_num : (0 : ℝ) ≤ 3305 / 10) (by norm_num : (0 : ℝ) ≤ 12991 / 10000)
      (by norm_num : (0 : ℝ) ≤ 264 / 10)
      hL_coe hg_eq (fun z _ ↦ (hg₁_cd.of_le (by simp)).contDiffAt) hgrad₁ hD2₁ hlip₃
      (fun φ ↦ (uneq_tilt_bounds φ).1) (fun φ ↦ (uneq_tilt_bounds φ).2) θ
    have hF0 : cexUnequalTable.idealWobble (cexBaseTerrain 5 uneqB) θ = 0 :=
      cexUnequalTable.idealWobble_cexBaseTerrain cexUnequalTable_radius
        cexUnequalTable_five_mem_degenerateModes uneqB θ
    rw [hF0, mul_zero, sub_zero] at happrox
    have hmono := (cexUnequalTable.thirdOrderRem_div_pow_five_monotone_and_tendsto
      (by norm_num : (0 : ℝ) ≤ 85) (by norm_num : (0 : ℝ) ≤ 1700)
      (by norm_num : (0 : ℝ) ≤ 3305 / 10) (by norm_num : (0 : ℝ) ≤ 12991 / 10000)
      (by norm_num : (0 : ℝ) ≤ 264 / 10)).1
    have hmax_le : ((1 / 1000 : ℝ) * 85 + (1 / 1000) ^ 3 * (3305 / 10)) *
        cexUnequalTable.K ≤ 1 / 2 := by
      obtain ⟨_, _, _, hK_le⟩ := cexUnequalTable_geom_bounds
      nlinarith only [hK_le]
    have hε_le' : (ε * 85 + ε ^ 3 * (3305 / 10)) * cexUnequalTable.K ≤ 1 / 2 := by
      simpa only [hL_coe] using hL.2.1
    have hrat := hmono ⟨hε_pos, hε_le'⟩ ⟨by norm_num, hmax_le⟩ hε_le
    have hR_le : cexUnequalTable.thirdOrderRem 85 1700 (3305 / 10) (12991 / 10000) (264 / 10) ε ≤
        (201 / 1000 : ℝ) * ε ^ 3 := by
      have hRmax := uneq_rem_at_max
      have h1 : cexUnequalTable.thirdOrderRem 85 1700 (3305 / 10) (12991 / 10000) (264 / 10) ε /
          ε ^ 5 ≤ (201 / 1000 : ℝ) * (1 / 1000) ^ 3 / (1 / 1000) ^ 5 :=
        hrat.trans (div_le_div_of_nonneg_right hRmax (by positivity))
      have h2 : cexUnequalTable.thirdOrderRem 85 1700 (3305 / 10) (12991 / 10000) (264 / 10) ε ≤
          ((201 / 1000 : ℝ) * (1 / 1000) ^ 3 / (1 / 1000) ^ 5) * ε ^ 5 :=
        (div_le_iff₀ (pow_pos hε_pos 5)).mp h1
      have hε2 : ε ^ 2 ≤ (1 / 1000) ^ 2 := pow_le_pow_left₀ hε_pos.le hε_le 2
      have hε3_nn : 0 ≤ ε ^ 3 := pow_nonneg hε_pos.le 3
      have h3 : ((201 / 1000 : ℝ) * (1 / 1000) ^ 3 / (1 / 1000) ^ 5) * ε ^ 5 =
          (201 / 1000 : ℝ) * ((ε ^ 2 / (1 / 1000) ^ 2) * ε ^ 3) := by ring
      rw [h3] at h2
      have h4 : ε ^ 2 / (1 / 1000) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hε2
      nlinarith only [h2, h4, hε3_nn]
    have hW3 := uneq_W3_ge θ
    have habs := (abs_le.mp happrox).1
    have hε3_pos : 0 < ε ^ 3 := pow_pos hε_pos 3
    nlinarith only [habs, hR_le, hW3, hε3_pos]
  have hno_stab : ¬ cexUnequalTable.CanBeStabilized (cexUnequalTerrain ε) := by
    rintro ⟨θ, q, c, hq, hground⟩
    have h0 := (cexUnequalTable.four_feet_iff_wobbleAC_eq_zero hg hL θ).1.mp ⟨q, c, hq, hground⟩
    have hpos : (3 / 10) * ε ^ 3 ≤ 0 := by rw [← h0]; exact hwob θ
    have hε3_pos : 0 < ε ^ 3 := pow_pos hε_pos 3
    linarith
  exact ⟨L, hg, hL, hL_le1, hL_le2, hwob, hno_stab⟩

/-- **Theorem C** (`wobbly28.tex`, lines 192–200):
- **(a)** The unit-radius isosceles trapezoid `cexTrapezoidTable` (equal diagonals) wobbles by at
  least `0.5 ε³ > 0` at every angle on the explicit terrain `cexTrapezoidTerrain ε` (`L ≤ 10ε +
  169ε³`) for all `0 < ε ≤ 4e-3`, and cannot even be balanced locally in any 3D rigid position
  `(R, c)`.
- **(b)** The unit-radius unequal-diagonals table `cexUnequalTable` (feet at the zeros of
  `G_{π/6}`) wobbles by at least `0.3 ε³ > 0` at every angle on the explicit terrain
  `cexUnequalTerrain ε` (`L ≤ 85ε + 331ε³`) for all `0 < ε ≤ 1e-3`. -/
theorem theorem_C :
    (cexTrapezoidTable.radius = 1 ∧
      cexTrapezoidTable.IsIsoscelesTrapezoid ∧
      cexTrapezoidTable.diag1 = cexTrapezoidTable.diag2 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 4 / 1000 →
        (∃ (L : NNReal) (hg : LipschitzWith L (cexTrapezoidTerrain ε))
          (hL : cexTrapezoidTable.SmallL L),
          (L : ℝ) ≤ 10 * ε + 169 * ε ^ 3 ∧
          (∀ θ : ℝ,
            (1 / 2) * ε ^ 3 ≤ cexTrapezoidTable.wobbleAC (cexTrapezoidTerrain ε) hg hL θ) ∧
          ¬ cexTrapezoidTable.CanBeStabilized (cexTrapezoidTerrain ε)) ∧
        (∀ (R : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ),
          ¬ cexTrapezoidTable.IsLocallyBalancedAt (cexTrapezoidTerrain ε) R c)) ∧
    (cexUnequalTable.radius = 1 ∧
      cexUnequalTable.diag1 ≠ cexUnequalTable.diag2 ∧
      (∀ E : TableLeg, ∃ θ : ℝ,
        cexUnequalTable.foot E = rot θ ∧ familyG (Real.pi / 6) θ = 0) ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 1000 →
        ∃ (L : NNReal) (hg : LipschitzWith L (cexUnequalTerrain ε))
          (hL : cexUnequalTable.SmallL L),
          (L : ℝ) ≤ 85 * ε + 331 * ε ^ 3 ∧
          (∀ θ : ℝ,
            (3 / 10) * ε ^ 3 ≤ cexUnequalTable.wobbleAC (cexUnequalTerrain ε) hg hL θ) ∧
          ¬ cexUnequalTable.CanBeStabilized (cexUnequalTerrain ε)) := by
  refine ⟨⟨cexTrapezoidTable_radius, cexTrapezoidTable_isIsoscelesTrapezoid,
    cexTrapezoidTable_diag_eq, fun hε_pos hε_le ↦ ?_⟩,
    ⟨cexUnequalTable_radius, cexUnequalTable_diag_ne, cexUnequalTable_feet_zeros,
      fun hε_pos hε_le ↦ ?_⟩⟩
  · obtain ⟨L, hg, hL, hL1, _, hwob, hno⟩ := theorem_5_7 hε_pos hε_le
    exact ⟨⟨L, hg, hL, hL1, hwob, hno⟩,
      fun R c ↦ cexTrapezoidTable_not_locally_balanced hε_pos hε_le R c⟩
  · obtain ⟨L, hg, hL, hL1, _, hwob, hno⟩ := proposition_5_8 hε_pos hε_le
    exact ⟨L, hg, hL, hL1, hwob, hno⟩

end Papers.arxiv_2004_09260
