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

public import Papers.arxiv_2004_09260.ClosedFormThirdOrder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Always-Wobbling Isosceles Trapezoid Counterexample (`arXiv:2004.09260v3`)

This module formalizes Section 5.5, Theorem 5.7 and Remark 5.9(g) (`wobbly28.tex`, lines 940–961
and 990) of Antoine Gournay, *Balancing non-rectangular tables* (`arXiv:2004.09260v3`):

1. **The isosceles trapezoid `cexTrapezoidTable`**: unit circumradius `r = 1`, `cos α = 3/5`,
   `cos β = (√23 - 3) / 10`, with equal diagonals and degenerate mode `4 ∈ 𝒦`.
2. **Exact algebraic evaluation in `ℚ(√23)`**: Chebyshev evaluation of `m(k)`
   (`k = 2, 3, 5, 6, 8, 10, 12, 16`), `ξ_+`, `ξ_-`, `S`, `κ(6i)`, `A_4`, `W_8`, `W_12`, `W_16`,
   `dMin`, `K`, and `P_3`, giving `W_3(θ) ≥ 1.43` and `R(4e-3) ≤ 0.93 · (4e-3)³`.
3. **Theorem 5.7 (`theorem_5_7`)**: for every `0 < ε ≤ 4e-3`, the radial terrain
   `cexTrapezoidTerrain ε` is `L`-Lipschitz with `L ≤ 10ε + 169ε³ ≤ 0.0401`, satisfies
   `SmallL L`, has `w_AC(θ) ≥ 0.5 ε³ > 0` for every `θ`, and cannot be stabilized.
4. **Remark 5.9(g) (`cexTrapezoidTable_not_locally_balanced`)**: for every `0 < ε ≤ 4e-3`,
   `cexTrapezoidTable` cannot be balanced locally in any 3D rigid position `R ∈ SO(3)` (upright,
   upside down, or vertical) with its circumcentre on the vertical axis.

## Main declarations

* `Papers.arxiv_2004_09260.cexTrapezoidTable`
* `Papers.arxiv_2004_09260.cexTrapezoidTerrain`
* `Papers.arxiv_2004_09260.theorem_5_7` (Theorem 5.7)
* `Papers.arxiv_2004_09260.RigidTable.IsLocallyBalancedAt`
* `Papers.arxiv_2004_09260.cexTrapezoidTable_not_locally_balanced` (Remark 5.9(g))
-/

public section

open scoped Matrix

namespace Papers.arxiv_2004_09260

/-! ### 1. Exact Angles and Algebraic Parameters in `ℚ(√23)` -/

private theorem sqrt23_bounds :
    (479583 : ℝ) / 100000 < Real.sqrt 23 ∧ Real.sqrt 23 < (479584 : ℝ) / 100000 := by
  have hsq : Real.sqrt 23 ^ 2 = 23 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 23 := Real.sqrt_nonneg 23
  constructor <;> nlinarith

private noncomputable def trapAlpha : ℝ := Real.arccos (3 / 5)

private noncomputable def trapBeta : ℝ := Real.arccos ((Real.sqrt 23 - 3) / 10)

private theorem trapCosBeta_bounds :
    (179583 : ℝ) / 1000000 < (Real.sqrt 23 - 3) / 10 ∧
      (Real.sqrt 23 - 3) / 10 < (179584 : ℝ) / 1000000 := by
  obtain ⟨h1, h2⟩ := sqrt23_bounds
  constructor <;> linarith

private theorem trapAlpha_pos : 0 < trapAlpha := by
  rw [trapAlpha]; exact Real.arccos_pos.mpr (by norm_num)

private theorem trapAlpha_lt_beta : trapAlpha < trapBeta := by
  rw [trapAlpha, trapBeta]
  obtain ⟨h1, h2⟩ := trapCosBeta_bounds
  exact Real.arccos_lt_arccos (by linarith) (by linarith) (by norm_num)

private theorem trapBeta_lt_pi : trapBeta < Real.pi := by
  rw [trapBeta]
  obtain ⟨h1, _⟩ := trapCosBeta_bounds
  exact Real.arccos_lt_pi.mpr (by linarith)

private theorem cos_trapAlpha : Real.cos trapAlpha = 3 / 5 :=
  Real.cos_arccos (by norm_num) (by norm_num)

private theorem sin_trapAlpha : Real.sin trapAlpha = 4 / 5 := by
  rw [trapAlpha, Real.sin_arccos]
  have h : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

private theorem cos_trapBeta : Real.cos trapBeta = (Real.sqrt 23 - 3) / 10 := by
  obtain ⟨h1, h2⟩ := trapCosBeta_bounds
  exact Real.cos_arccos (by linarith) (by linarith)

private theorem sin_trapBeta_sq :
    Real.sin trapBeta ^ 2 = (68 + 6 * Real.sqrt 23) / 100 := by
  have hsq23 : Real.sqrt 23 ^ 2 = 23 := Real.sq_sqrt (by norm_num)
  have hcs := Real.sin_sq_add_cos_sq trapBeta
  rw [cos_trapBeta] at hcs
  linear_combination hcs - (1 / 100 : ℝ) * hsq23

private theorem sin_trapBeta_bounds :
    (98374 : ℝ) / 100000 < Real.sin trapBeta ∧ Real.sin trapBeta < (98375 : ℝ) / 100000 := by
  have hnn : 0 ≤ Real.sin trapBeta :=
    Real.sin_nonneg_of_nonneg_of_le_pi (trapAlpha_pos.trans trapAlpha_lt_beta).le trapBeta_lt_pi.le
  have hsq := sin_trapBeta_sq
  obtain ⟨h1, h2⟩ := sqrt23_bounds
  constructor <;> nlinarith

/-- The explicit always-wobbling isosceles trapezoid of Theorem 5.7 (`wobbly28.tex`, line 941):
unit circumradius `r = 1`, `cos α = 3/5`, `cos β = (√23 - 3) / 10`. -/
noncomputable def cexTrapezoidTable : RigidTable :=
  isoTrapezoidTable 1 trapAlpha trapBeta one_pos trapAlpha_pos trapAlpha_lt_beta trapBeta_lt_pi

theorem cexTrapezoidTable_radius : cexTrapezoidTable.radius = 1 := by
  simp [cexTrapezoidTable, isoTrapezoidTable_radius]

theorem cexTrapezoidTable_isIsoscelesTrapezoid : cexTrapezoidTable.IsIsoscelesTrapezoid := by
  refine ⟨1, norm_one, Or.inl ⟨?_, ?_⟩⟩
  · simp [cexTrapezoidTable, RigidTable.unitFoot_eq, isoTrapezoidTable_radius,
      isoTrapezoidTable_foot_A, isoTrapezoidTable_foot_B, rot_neg]
  · simp [cexTrapezoidTable, RigidTable.unitFoot_eq, isoTrapezoidTable_radius,
      isoTrapezoidTable_foot_C, isoTrapezoidTable_foot_D, rot_neg]

theorem cexTrapezoidTable_diag_eq : cexTrapezoidTable.diag1 = cexTrapezoidTable.diag2 :=
  cexTrapezoidTable_isIsoscelesTrapezoid.diag_eq

theorem cexTrapezoidTable_four_mem_degenerateModes :
    (4 : ℤ) ∈ cexTrapezoidTable.degenerateModes := by
  rw [cexTrapezoidTable, isoTrapezoidTable_four_mem_degenerateModes_iff, cos_trapAlpha,
    cos_trapBeta]
  have hsq23 : Real.sqrt 23 ^ 2 = 23 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 100 : ℝ) * hsq23

/-- The explicit counterexample terrain `g_ε` of Theorem 5.7 (`wobbly28.tex`, line 943), defined
on the closed unit disc and extended radially via `radialExtend`. -/
@[expose]
noncomputable def cexTrapezoidTerrain (ε : ℝ) : ℂ → ℝ :=
  radialExtend fun z ↦
    ε * ((z ^ 4).re - 3 * (‖z‖ ^ 2 - 1) * (z ^ 8).im) -
      ε ^ 3 * (((4970 : ℝ) / 1000) * (z ^ 8).im +
        ((5138 : ℝ) / 1000) * (z ^ 12).re + ((4173 : ℝ) / 1000) * (z ^ 16).im)

private noncomputable def trapG3 (z : ℂ) : ℝ :=
  ((((4970 / 1000 : ℝ) : ℂ) * Complex.I) * z ^ 8 +
    (((-(5138 / 1000) : ℝ) : ℂ)) * z ^ 12 +
    ((((4173 / 1000 : ℝ) : ℂ) * Complex.I)) * z ^ 16).re

private theorem cexTrapezoidTerrain_eq_on_disc (ε : ℝ) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    cexTrapezoidTerrain ε z = ε * cexBaseTerrain 4 (6 * Complex.I) z + ε ^ 3 * trapG3 z := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [cexTrapezoidTerrain, radialExtend_eq_self _ hz, cexBaseTerrain_eq, radialPerturb_eq, trapG3]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-! ### 2. Chebyshev Evaluation of Multipliers, `W_3`, `dMin`, `K`, and `P_3` -/

private def chebT : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

private def chebU : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * chebU (n + 1) x - chebU n x

private theorem cos_nat_mul_eq_chebT (n : ℕ) (θ : ℝ) :
    Real.cos ((n : ℝ) * θ) = chebT n (Real.cos θ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [chebT]
    | 1 => simp [chebT]
    | m + 2 =>
      rw [chebT, ← ih (m + 1) (by omega), ← ih m (by omega)]
      have h1 : (((m + 2 : ℕ) : ℝ) * θ) = ((m + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have h2 : (((m : ℕ) : ℝ) * θ) = ((m + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [h1, Real.cos_add]
      have hsub := Real.cos_sub (((m + 1 : ℕ) : ℝ) * θ) θ
      rw [← h2] at hsub
      linarith

private theorem sin_succ_mul_eq_chebU (n : ℕ) (θ : ℝ) :
    Real.sin (((n + 1 : ℕ) : ℝ) * θ) = chebU n (Real.cos θ) * Real.sin θ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [chebU]
    | 1 =>
      rw [chebU]
      have h : ((2 : ℕ) : ℝ) * θ = 2 * θ := by norm_num
      rw [h, Real.sin_two_mul]; ring
    | m + 2 =>
      rw [chebU, sub_mul, mul_assoc, ← ih (m + 1) (by omega), ← ih m (by omega)]
      have h1 : (((m + 3 : ℕ) : ℝ) * θ) = ((m + 2 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have h2 : (((m + 1 : ℕ) : ℝ) * θ) = ((m + 2 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [h1, Real.sin_add]
      have hsub := Real.sin_sub (((m + 2 : ℕ) : ℝ) * θ) θ
      rw [← h2] at hsub
      linarith

private noncomputable def trapC : ℝ :=
  2 * Real.sin trapAlpha * Real.sin trapBeta / (Real.sin trapAlpha + Real.sin trapBeta)

private theorem trapC_bounds : (8824 : ℝ) / 10000 < trapC ∧ trapC < (8825 : ℝ) / 10000 := by
  rw [trapC, sin_trapAlpha]
  obtain ⟨h1, h2⟩ := sin_trapBeta_bounds
  have hden : 0 < (4 / 5 : ℝ) + Real.sin trapBeta := by linarith
  constructor
  · rw [lt_div_iff₀ hden]; nlinarith
  · rw [div_lt_iff₀ hden]; nlinarith

private theorem trap_modeMultiplier_eq (k : ℕ) (hk : 1 ≤ k) :
    cexTrapezoidTable.modeMultiplier k =
      Complex.I * ((trapC * (chebU (k - 1) (Real.cos trapBeta) -
        chebU (k - 1) (Real.cos trapAlpha)) : ℝ) : ℂ) := by
  rw [cexTrapezoidTable, isoTrapezoidTable_modeMultiplier]
  have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  have hsb : Real.sin (((k : ℤ) : ℝ) * trapBeta) =
      chebU (k - 1) (Real.cos trapBeta) * Real.sin trapBeta := by
    have := sin_succ_mul_eq_chebU (k - 1) trapBeta
    rwa [hk1] at this
  have hsa : Real.sin (((k : ℤ) : ℝ) * trapAlpha) =
      chebU (k - 1) (Real.cos trapAlpha) * Real.sin trapAlpha := by
    have := sin_succ_mul_eq_chebU (k - 1) trapAlpha
    rwa [hk1] at this
  rw [hsb, hsa]
  have hreal : (2 : ℝ) * ((Real.sin trapAlpha * (chebU (k - 1) (Real.cos trapBeta) *
      Real.sin trapBeta) - Real.sin trapBeta * (chebU (k - 1) (Real.cos trapAlpha) *
      Real.sin trapAlpha)) / (Real.sin trapAlpha + Real.sin trapBeta)) =
      trapC * (chebU (k - 1) (Real.cos trapBeta) - chebU (k - 1) (Real.cos trapAlpha)) := by
    rw [trapC]; ring
  rw [show (2 : ℂ) * Complex.I *
      ((Real.sin trapAlpha * (chebU (k - 1) (Real.cos trapBeta) * Real.sin trapBeta) -
        Real.sin trapBeta * (chebU (k - 1) (Real.cos trapAlpha) * Real.sin trapAlpha)) /
        (Real.sin trapAlpha + Real.sin trapBeta) : ℝ) =
      Complex.I * (((2 : ℝ) * ((Real.sin trapAlpha * (chebU (k - 1) (Real.cos trapBeta) *
        Real.sin trapBeta) - Real.sin trapBeta * (chebU (k - 1) (Real.cos trapAlpha) *
        Real.sin trapAlpha)) / (Real.sin trapAlpha + Real.sin trapBeta)) : ℝ) : ℂ) by
    push_cast; ring, hreal]

/-- Exact `ℚ(√23)` reductions for `chebU` at `cos α = 3/5` and `cos β = (√23 - 3)/10`. -/
private theorem chebU_alpha_vals :
    chebU 1 (3 / 5) = 6 / 5 ∧
    chebU 2 (3 / 5) = 11 / 25 ∧
    chebU 4 (3 / 5) = -779 / 625 ∧
    chebU 5 (3 / 5) = -2574 / 3125 ∧
    chebU 7 (3 / 5) = 88536 / 78125 ∧
    chebU 9 (3 / 5) = 369246 / 1953125 ∧
    chebU 11 (3 / 5) = -60504444 / 48828125 ∧
    chebU 15 (3 / 5) = 29187308976 / 30517578125 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [chebU]

private theorem chebT_alpha_vals :
    chebT 8 (3 / 5) = 164833 / 390625 ∧
    chebT 12 (3 / 5) = 32125393 / 244140625 ∧
    chebT 16 (3 / 5) = -98248054847 / 152587890625 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [chebT]

private theorem chebU_beta_vals :
    let s := Real.sqrt 23
    let x := (s - 3) / 10
    chebU 1 x = -3 / 5 + (1 / 5) * s ∧
    chebU 2 x = 7 / 25 + (-6 / 25) * s ∧
    chebU 4 x = 77 / 625 + (66 / 625) * s ∧
    chebU 5 x = 3387 / 3125 + (-121 / 3125) * s ∧
    chebU 7 x = 8232 / 78125 + (-18144 / 78125) * s ∧
    chebU 9 x = 238821 / 1953125 + (14113 / 78125) * s ∧
    chebU 11 x = -58133628 / 48828125 + (3556224 / 48828125) * s ∧
    chebU 15 x = 20148791376 / 30517578125 + (-232714944 / 1220703125) * s := by
  dsimp only
  set s := Real.sqrt 23
  set x := (s - 3) / 10
  have hs2 : s ^ 2 = 23 := Real.sq_sqrt (by norm_num)
  have h1 : chebU 1 x = -3 / 5 + (1 / 5) * s := by simp only [chebU, x]; ring
  have h2 : chebU 2 x = 7 / 25 + (-6 / 25) * s := by
    simp only [chebU, x]; linear_combination (1 / 25 : ℝ) * hs2
  have h3 : chebU 3 x = -84 / 125 := by
    rw [chebU, h2, h1]; simp only [x]; linear_combination -(6 / 125 : ℝ) * hs2
  have h4 : chebU 4 x = 77 / 625 + (66 / 625) * s := by
    rw [chebU, h3, h2]; simp only [x]; ring
  have h5 : chebU 5 x = 3387 / 3125 + (-121 / 3125) * s := by
    rw [chebU, h4, h3]; simp only [x]; linear_combination (66 / 3125 : ℝ) * hs2
  have h6 : chebU 6 x = -14869 / 15625 + (84 / 625) * s := by
    rw [chebU, h5, h4]; simp only [x]; linear_combination -(121 / 15625 : ℝ) * hs2
  have h7 : chebU 7 x = 8232 / 78125 + (-18144 / 78125) * s := by
    rw [chebU, h6, h5]; simp only [x]; linear_combination (84 / 3125 : ℝ) * hs2
  have h8 : chebU 8 x = -70283 / 390625 + (10164 / 390625) * s := by
    rw [chebU, h7, h6]; simp only [x]; linear_combination -(18144 / 390625 : ℝ) * hs2
  have h9 : chebU 9 x = 238821 / 1953125 + (14113 / 78125) * s := by
    rw [chebU, h8, h7]; simp only [x]; linear_combination (10164 / 1953125 : ℝ) * hs2
  have h10 : chebU 10 x = 9155587 / 9765625 + (-1073754 / 9765625) * s := by
    rw [chebU, h9, h8]; simp only [x]; linear_combination (14113 / 390625 : ℝ) * hs2
  have h11 : chebU 11 x = -58133628 / 48828125 + (3556224 / 48828125) * s := by
    rw [chebU, h10, h9]; simp only [x]; linear_combination -(1073754 / 48828125 : ℝ) * hs2
  have h12 : chebU 12 x = 27304361 / 244140625 + (-1678338 / 9765625) * s := by
    rw [chebU, h11, h10]; simp only [x]; linear_combination (3556224 / 244140625 : ℝ) * hs2
  have h13 : chebU 13 x = 406383267 / 1220703125 + (64274111 / 1220703125) * s := by
    rw [chebU, h12, h11]; simp only [x]; linear_combination -(1678338 / 48828125 : ℝ) * hs2
  have h14 : chebU 14 x = -423454273 / 6103515625 + (1262522184 / 6103515625) * s := by
    rw [chebU, h13, h12]; simp only [x]; linear_combination (64274111 / 6103515625 : ℝ) * hs2
  have h15 : chebU 15 x = 20148791376 / 30517578125 + (-232714944 / 1220703125) * s := by
    rw [chebU, h14, h13]; simp only [x]; linear_combination (1262522184 / 30517578125 : ℝ) * hs2
  exact ⟨h1, h2, h4, h5, h7, h9, h11, h15⟩

private theorem chebT_beta_vals :
    let s := Real.sqrt 23
    let x := (s - 3) / 10
    chebT 8 x = 150721 / 390625 + (-21168 / 390625) * s ∧
    chebT 12 x = -100792657 / 244140625 + (-302292 / 9765625) * s ∧
    chebT 16 x = -86542376639 / 152587890625 + (-12761848512 / 152587890625) * s := by
  dsimp only
  set s := Real.sqrt 23
  set x := (s - 3) / 10
  have hs2 : s ^ 2 = 23 := Real.sq_sqrt (by norm_num)
  have h0 : chebT 0 x = 1 := rfl
  have h1 : chebT 1 x = -3 / 10 + (1 / 10) * s := by simp only [chebT, x]; ring
  have h2 : chebT 2 x = -9 / 25 + (-3 / 25) * s := by
    rw [chebT, h1, h0]; simp only [x]; linear_combination (1 / 50 : ℝ) * hs2
  have h3 : chebT 3 x = -9 / 250 + (-1 / 10) * s := by
    rw [chebT, h2, h1]; simp only [x]; linear_combination -(3 / 125 : ℝ) * hs2
  have h4 : chebT 4 x = -49 / 625 + (108 / 625) * s := by
    rw [chebT, h3, h2]; simp only [x]; linear_combination -(1 / 50 : ℝ) * hs2
  have h5 : chebT 5 x = 5487 / 6250 + (-121 / 6250) * s := by
    rw [chebT, h4, h3]; simp only [x]; linear_combination (108 / 3125 : ℝ) * hs2
  have h6 : chebT 6 x = -8397 / 15625 + (9 / 625) * s := by
    rw [chebT, h5, h4]; simp only [x]; linear_combination -(121 / 31250 : ℝ) * hs2
  have h7 : chebT 7 x = -76443 / 156250 + (-15119 / 156250) * s := by
    rw [chebT, h6, h5]; simp only [x]; linear_combination (9 / 3125 : ℝ) * hs2
  have h8 : chebT 8 x = 150721 / 390625 + (-21168 / 390625) * s := by
    rw [chebT, h7, h6]; simp only [x]; linear_combination -(15119 / 781250 : ℝ) * hs2
  have h9 : chebT 9 x = 33021 / 3906250 + (32257 / 156250) * s := by
    rw [chebT, h8, h7]; simp only [x]; linear_combination -(21168 / 1953125 : ℝ) * hs2
  have h10 : chebT 10 x = 5456331 / 9765625 + (-663927 / 9765625) * s := by
    rw [chebT, h9, h8]; simp only [x]; linear_combination (32257 / 781250 : ℝ) * hs2
  have h11 : chebT 11 x = -64104153 / 97656250 + (-5264401 / 97656250) * s := by
    rw [chebT, h10, h9]; simp only [x]; linear_combination -(663927 / 48828125 : ℝ) * hs2
  have h12 : chebT 12 x = -100792657 / 244140625 + (-302292 / 9765625) * s := by
    rw [chebT, h11, h10]; simp only [x]; linear_combination -(5264401 / 488281250 : ℝ) * hs2
  have h13 : chebT 13 x = 1859723967 / 2441406250 + (-24631489 / 2441406250) * s := by
    rw [chebT, h12, h11]; simp only [x]; linear_combination -(302292 / 48828125 : ℝ) * hs2
  have h14 : chebT 14 x = -553031649 / 6103515625 + (1155741717 / 6103515625) * s := by
    rw [chebT, h13, h12]; simp only [x]; linear_combination -(24631489 / 12207031250 : ℝ) * hs2
  have h15 : chebT 15 x = 9989209701 / 61035156250 + (-59397811 / 488281250) * s := by
    rw [chebT, h14, h13]; simp only [x]; linear_combination (1155741717 / 30517578125 : ℝ) * hs2
  have h16 : chebT 16 x = -86542376639 / 152587890625 + (-12761848512 / 152587890625) * s := by
    rw [chebT, h15, h14]; simp only [x]; linear_combination -(59397811 / 2441406250 : ℝ) * hs2
  exact ⟨h8, h12, h16⟩

/-- Exact `ℚ(√23)` values of `ξ_+` and `ξ_-` for `cexTrapezoidTable` (`k = 4`). -/
private theorem trap_xiPlus_xiMinus :
    cexTrapezoidTable.xiPlus 4 = ((-3 / 5 - (1 / 5) * Real.sqrt 23 : ℝ) : ℂ) ∧
    cexTrapezoidTable.xiMinus 4 = ((-159 / 125 - (1 / 5) * Real.sqrt 23 : ℝ) : ℂ) := by
  set s := Real.sqrt 23
  have hs2 : s ^ 2 = 23 := Real.sq_sqrt (by norm_num)
  obtain ⟨hU1a, hU2a, hU4a, _⟩ := chebU_alpha_vals
  obtain ⟨hU1b, hU2b, hU4b, _⟩ := chebU_beta_vals
  have hm2 : cexTrapezoidTable.modeMultiplier 2 =
      Complex.I * ((trapC * (-9 / 5 + (1 / 5) * s) : ℝ) : ℂ) := by
    have h := trap_modeMultiplier_eq 2 (by norm_num)
    rw [cos_trapAlpha, cos_trapBeta] at h
    rw [show (2 - 1 : ℕ) = 1 from rfl, hU1a, hU1b] at h
    convert h using 3; ring
  have hm3 : cexTrapezoidTable.modeMultiplier 3 =
      Complex.I * ((trapC * (-4 / 25 + (-6 / 25) * s) : ℝ) : ℂ) := by
    have h := trap_modeMultiplier_eq 3 (by norm_num)
    rw [cos_trapAlpha, cos_trapBeta] at h
    rw [show (3 - 1 : ℕ) = 2 from rfl, hU2a, hU2b] at h
    convert h using 3; ring
  have hm5 : cexTrapezoidTable.modeMultiplier 5 =
      Complex.I * ((trapC * (856 / 625 + (66 / 625) * s) : ℝ) : ℂ) := by
    have h := trap_modeMultiplier_eq 5 (by norm_num)
    rw [cos_trapAlpha, cos_trapBeta] at h
    rw [show (5 - 1 : ℕ) = 4 from rfl, hU4a, hU4b] at h
    convert h using 3; ring
  have hC_ne : (trapC : ℂ) ≠ 0 := by
    obtain ⟨h1, _⟩ := trapC_bounds
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hd2_ne : ((-9 / 5 + (1 / 5) * s : ℝ) : ℂ) ≠ 0 := by
    obtain ⟨_, h2⟩ := sqrt23_bounds
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hsm2 : star (cexTrapezoidTable.modeMultiplier 2) =
      -Complex.I * ((trapC * (-9 / 5 + (1 / 5) * s) : ℝ) : ℂ) := by
    rw [hm2, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  have hsm2_ne : star (cexTrapezoidTable.modeMultiplier 2) ≠ 0 :=
    star_ne_zero.mpr cexTrapezoidTable.modeMultiplier_two_ne_zero
  constructor
  · rw [RigidTable.xiPlus_eq, show ((4 : ℕ) : ℤ) - 1 = (3 : ℤ) by norm_num, div_eq_iff hsm2_ne,
      hm3, hsm2]
    push_cast
    have hr : -4 / 25 + (-6 / 25) * s = -(-3 / 5 - (1 / 5) * s) * (-9 / 5 + (1 / 5) * s) := by
      linear_combination -(1 / 25 : ℝ) * hs2
    have hc : ((-4 / 25 + (-6 / 25) * s : ℝ) : ℂ) =
        -(((-3 / 5 - (1 / 5) * s : ℝ) : ℂ)) * ((-9 / 5 + (1 / 5) * s : ℝ) : ℂ) := by
      exact_mod_cast hr
    push_cast at hc
    linear_combination Complex.I * (trapC : ℂ) * hc
  · rw [RigidTable.xiMinus_eq, show ((4 : ℕ) : ℤ) + 1 = (5 : ℤ) by norm_num, div_eq_iff hsm2_ne,
      hm5, hsm2, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    have hr : 856 / 625 + (66 / 625) * s =
        (-159 / 125 - (1 / 5) * s) * (-9 / 5 + (1 / 5) * s) := by
      linear_combination (1 / 25 : ℝ) * hs2
    have hc : ((856 / 625 + (66 / 625) * s : ℝ) : ℂ) =
        ((-159 / 125 - (1 / 5) * s : ℝ) : ℂ) * ((-9 / 5 + (1 / 5) * s : ℝ) : ℂ) := by
      exact_mod_cast hr
    push_cast at hc
    linear_combination -Complex.I * (trapC : ℂ) * hc

/-- Lower bound `W_3(θ) ≥ 1.43` for all `θ` (`wobbly28.tex`, line 954). -/
private theorem trap_W3_ge (θ : ℝ) :
    (143 : ℝ) / 100 ≤ cexTrapezoidTable.thirdOrderWobble (cexBaseTerrain 4 (6 * Complex.I)) θ +
      cexTrapezoidTable.idealWobble trapG3 θ := by
  set s := Real.sqrt 23
  have hs2 : s ^ 2 = 23 := Real.sq_sqrt (by norm_num)
  obtain ⟨hs_lo, hs_hi⟩ := sqrt23_bounds
  obtain ⟨hC_lo, _⟩ := trapC_bounds
  have hC_pos : 0 < trapC := by linarith
  obtain ⟨hU1a, _, _, hU5a, hU7a, hU9a, hU11a, hU15a⟩ := chebU_alpha_vals
  obtain ⟨hU1b, _, _, hU5b, hU7b, hU9b, hU11b, hU15b⟩ := chebU_beta_vals
  obtain ⟨hxp, hxm⟩ := trap_xiPlus_xiMinus
  -- Express `m(2), m(6), m(8), m(10), m(12), m(16)` as `I * trapC * dU_k`
  have hm_eq : ∀ (k : ℕ) (d : ℝ), 1 ≤ k →
      chebU (k - 1) ((s - 3) / 10) - chebU (k - 1) (3 / 5) = d →
      cexTrapezoidTable.modeMultiplier k = Complex.I * ((trapC * d : ℝ) : ℂ) := by
    intro k d hk hd
    rw [trap_modeMultiplier_eq k hk, cos_trapAlpha, cos_trapBeta, hd]
  have hm2 : cexTrapezoidTable.modeMultiplier 2 =
      Complex.I * ((trapC * (-9 / 5 + (1 / 5) * s) : ℝ) : ℂ) :=
    hm_eq 2 _ (by norm_num) (by rw [show 2 - 1 = 1 from rfl, hU1a, hU1b]; ring)
  have hm6 : cexTrapezoidTable.modeMultiplier 6 =
      Complex.I * ((trapC * (5961 / 3125 + (-121 / 3125) * s) : ℝ) : ℂ) :=
    hm_eq 6 _ (by norm_num) (by rw [show 6 - 1 = 5 from rfl, hU5a, hU5b]; ring)
  have hm8 : cexTrapezoidTable.modeMultiplier 8 =
      Complex.I * ((trapC * (-80304 / 78125 + (-18144 / 78125) * s) : ℝ) : ℂ) :=
    hm_eq 8 _ (by norm_num) (by rw [show 8 - 1 = 7 from rfl, hU7a, hU7b]; ring)
  have hm10 : cexTrapezoidTable.modeMultiplier 10 =
      Complex.I * ((trapC * (-5217 / 78125 + (14113 / 78125) * s) : ℝ) : ℂ) :=
    hm_eq 10 _ (by norm_num) (by rw [show 10 - 1 = 9 from rfl, hU9a, hU9b]; ring)
  have hm12 : cexTrapezoidTable.modeMultiplier 12 =
      Complex.I * ((trapC * (2370816 / 48828125 + (3556224 / 48828125) * s) : ℝ) : ℂ) :=
    hm_eq 12 _ (by norm_num) (by rw [show 12 - 1 = 11 from rfl, hU11a, hU11b]; ring)
  have hm16 : cexTrapezoidTable.modeMultiplier 16 =
      Complex.I * ((trapC * (-361540704 / 1220703125 +
        (-232714944 / 1220703125) * s) : ℝ) : ℂ) :=
    hm_eq 16 _ (by norm_num) (by rw [show 16 - 1 = 15 from rfl, hU15a, hU15b]; ring)
  set a8 : ℂ := ((4970 / 1000 : ℝ) : ℂ) * Complex.I
  set a12 : ℂ := ((-(5138 / 1000) : ℝ) : ℂ)
  set a16 : ℂ := ((4173 / 1000 : ℝ) : ℂ) * Complex.I
  have hge := cexTrapezoidTable.thirdOrderWobble_plus_cancel_ge cexTrapezoidTable_radius
    (k := 4) (by norm_num) cexTrapezoidTable_four_mem_degenerateModes
    (6 * Complex.I) a8 a12 a16 θ
  change _ ≤ cexTrapezoidTable.thirdOrderWobble (cexBaseTerrain 4 (6 * Complex.I)) θ +
      cexTrapezoidTable.idealWobble trapG3 θ at hge
  -- Evaluate `cexKappa`, `‖cexAk‖`, and the three rounding errors in `ℚ(√23)`
  set p : ℝ := -3 / 5 - (1 / 5) * s
  set q : ℝ := -159 / 125 - (1 / 5) * s
  set d2 : ℝ := -9 / 5 + (1 / 5) * s
  set d6 : ℝ := 5961 / 3125 + (-121 / 3125) * s
  set d8 : ℝ := -80304 / 78125 + (-18144 / 78125) * s
  set d10 : ℝ := -5217 / 78125 + (14113 / 78125) * s
  set d12 : ℝ := 2370816 / 48828125 + (3556224 / 48828125) * s
  set d16 : ℝ := -361540704 / 1220703125 + (-232714944 / 1220703125) * s
  have hS_eq : cexTrapezoidTable.cexS 4 =
      Complex.I * ((trapC * (d10 * p ^ 2 + 2 * d8 * p * q + d6 * q ^ 2) : ℝ) : ℂ) := by
    rw [RigidTable.cexS_eq, show (2 * ((4 : ℕ) : ℤ) + 2) = (10 : ℤ) by norm_num,
      show (2 * ((4 : ℕ) : ℤ) - 2) = (6 : ℤ) by norm_num,
      show (2 * ((4 : ℕ) : ℤ)) = (8 : ℤ) by norm_num,
      hm10, hm8, hm6, hxp, hxm]
    rw [Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  have hkap_eq : cexTrapezoidTable.cexKappa 4 (6 * Complex.I) =
      -(3 / 4 : ℝ) * trapC * (d10 * p ^ 2 + 2 * d8 * p * q + d6 * q ^ 2) := by
    rw [RigidTable.cexKappa_eq, hS_eq]
    have hmul : (6 * Complex.I) * (Complex.I *
        ((trapC * (d10 * p ^ 2 + 2 * d8 * p * q + d6 * q ^ 2) : ℝ) : ℂ)) =
        ((-(6 : ℝ) * trapC * (d10 * p ^ 2 + 2 * d8 * p * q + d6 * q ^ 2) : ℝ) : ℂ) := by
      calc
        (6 * Complex.I) * (Complex.I *
            ((trapC * (d10 * p ^ 2 + 2 * d8 * p * q + d6 * q ^ 2) : ℝ) : ℂ))
          = 6 * Complex.I ^ 2 *
              ((trapC * (d10 * p ^ 2 + 2 * d8 * p * q + d6 * q ^ 2) : ℝ) : ℂ) :=
              by ring
        _ = _ := by rw [Complex.I_sq]; push_cast; ring
    rw [hmul, Complex.ofReal_re]; ring
  have hAk_eq : cexTrapezoidTable.cexAk 4 =
      Complex.I * ((trapC * (d2 * (2 * p * q - q ^ 2)) : ℝ) : ℂ) := by
    rw [RigidTable.cexAk_eq, show ((4 : ℕ) : ℤ) - 2 = (2 : ℤ) by norm_num, hm2, hxp, hxm]
    rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast; ring
  have hW8_eq : cexTrapezoidTable.cexW2k 4 (6 * Complex.I) -
      cexTrapezoidTable.modeMultiplier (2 * ((4 : ℕ) : ℤ)) * a8 =
      ((trapC * (-(3 / 2 : ℝ) * ((p ^ 2 + q ^ 2) * d8 + p * q * (d6 + d10)) +
        (4970 / 1000 : ℝ) * d8) : ℝ) : ℂ) := by
    rw [RigidTable.cexW2k_eq, show (2 * ((4 : ℕ) : ℤ) - 2) = (6 : ℤ) by norm_num,
      show (2 * ((4 : ℕ) : ℤ) + 2) = (10 : ℤ) by norm_num,
      show (2 * ((4 : ℕ) : ℤ)) = (8 : ℤ) by norm_num, hm8, hm6, hm10, hxp, hxm]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.star_def, Complex.conj_ofReal,
      a8]
    calc
      (6 * Complex.I / 4) * (↑(p ^ 2 + q ^ 2) * (Complex.I * ↑(trapC * d8)) +
          ↑p * ↑q * (Complex.I * ↑(trapC * d6)) +
          ↑p * ↑q * (Complex.I * ↑(trapC * d10))) -
          Complex.I * ↑(trapC * d8) * (↑(4970 / 1000 : ℝ) * Complex.I)
        = Complex.I ^ 2 * ((6 / 4 : ℂ) * (↑(p ^ 2 + q ^ 2) * ↑(trapC * d8) +
            ↑p * ↑q * ↑(trapC * d6) + ↑p * ↑q * ↑(trapC * d10)) -
            ↑(trapC * d8) * ↑(4970 / 1000 : ℝ)) := by ring
      _ = _ := by rw [Complex.I_sq]; push_cast; ring
  have hW12_eq : cexTrapezoidTable.cexW3k 4 -
      cexTrapezoidTable.modeMultiplier (3 * ((4 : ℕ) : ℤ)) * a12 =
      Complex.I * ((trapC * (d2 * p ^ 2 + (5138 / 1000 : ℝ) * d12) : ℝ) : ℂ) := by
    rw [RigidTable.cexW3k_eq, show ((4 : ℕ) : ℤ) - 2 = (2 : ℤ) by norm_num,
      show (3 * ((4 : ℕ) : ℤ)) = (12 : ℤ) by norm_num, hm2, hm12, hxp]
    simp only [a12]; push_cast; ring
  have hW16_eq : cexTrapezoidTable.cexW4k 4 (6 * Complex.I) -
      cexTrapezoidTable.modeMultiplier (4 * ((4 : ℕ) : ℤ)) * a16 =
      ((trapC * (-(3 / 4 : ℝ) * (p ^ 2 * d6 + 2 * p * q * d8 + q ^ 2 * d10) +
        (4173 / 1000 : ℝ) * d16) : ℝ) : ℂ) := by
    rw [RigidTable.cexW4k_eq, show (2 * ((4 : ℕ) : ℤ) - 2) = (6 : ℤ) by norm_num,
      show (2 * ((4 : ℕ) : ℤ) + 2) = (10 : ℤ) by norm_num,
      show (2 * ((4 : ℕ) : ℤ)) = (8 : ℤ) by norm_num,
      show (4 * ((4 : ℕ) : ℤ)) = (16 : ℤ) by norm_num, hm8, hm6, hm10, hm16, hxp, hxm]
    simp only [Complex.star_def, Complex.conj_ofReal, a16]
    calc
      (6 * Complex.I / 8) * (↑p ^ 2 * (Complex.I * ↑(trapC * d6)) +
          2 * ↑p * ↑q * (Complex.I * ↑(trapC * d8)) +
          ↑q ^ 2 * (Complex.I * ↑(trapC * d10))) -
          Complex.I * ↑(trapC * d16) * (↑(4173 / 1000 : ℝ) * Complex.I)
        = Complex.I ^ 2 * ((6 / 8 : ℂ) * (↑p ^ 2 * ↑(trapC * d6) +
            2 * ↑p * ↑q * ↑(trapC * d8) + ↑q ^ 2 * ↑(trapC * d10)) -
            ↑(trapC * d16) * ↑(4173 / 1000 : ℝ)) := by ring
      _ = _ := by rw [Complex.I_sq]; push_cast; ring
  -- Linearize every polynomial in `s = √23` using `hs2 : s² = 23`
  have hS_lin : d10 * p ^ 2 + 2 * d8 * p * q + d6 * q ^ 2 =
      -105480816 / 48828125 + (-22657824 / 48828125) * s := by
    simp only [p, q, d6, d8, d10]
    linear_combination (-7756392 / 48828125 + (-1008 / 78125) * s) * hs2
  have hA_lin : d2 * (2 * p * q - q ^ 2) = -30246 / 78125 + (-20806 / 78125) * s := by
    simp only [p, q, d2]
    linear_combination (-3 / 125 + (1 / 125) * s) * hs2
  have hE8_lin : -(3 / 2 : ℝ) * ((p ^ 2 + q ^ 2) * d8 + p * q * (d6 + d10)) +
      (4970 / 1000 : ℝ) * d8 =
      362580036 / 1220703125 + (-75398904 / 1220703125) * s := by
    simp only [p, q, d6, d8, d10]
    linear_combination (379008 / 1953125 + (1512 / 78125) * s) * hs2
  have hE12_lin : d2 * p ^ 2 + (5138 / 1000 : ℝ) * d12 =
      -5801562174 / 6103515625 + (1209766114 / 6103515625) * s := by
    simp only [p, d2, d12]
    linear_combination (-3 / 125 + (1 / 125) * s) * hs2
  have hE16_lin : -(3 / 4 : ℝ) * (p ^ 2 * d6 + 2 * p * q * d8 + q ^ 2 * d10) +
      (4173 / 1000 : ℝ) * d16 =
      187655425776 / 152587890625 + (-39133919664 / 152587890625) * s := by
    simp only [p, q, d6, d8, d10, d16]
    linear_combination (3657906 / 48828125 + (756 / 78125) * s) * hs2
  -- Bound the 5 terms using `nlinarith only [...]`
  obtain ⟨_, hC_hi⟩ := trapC_bounds
  have hs_lo' : (479583 : ℝ) / 100000 < s := hs_lo
  have hs_hi' : s < (479584 : ℝ) / 100000 := hs_hi
  have hkap_ge : (29024 / 10000 : ℝ) ≤ cexTrapezoidTable.cexKappa 4 (6 * Complex.I) := by
    rw [hkap_eq, hS_lin]
    nlinarith only [hs_lo', hC_lo]
  have hAk_le : ‖cexTrapezoidTable.cexAk 4‖ ≤ 1469 / 1000 := by
    rw [hAk_eq, hA_lin, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by nlinarith only [hs_lo', hC_pos])]
    nlinarith only [hs_lo', hs_hi', hC_lo, hC_hi]
  have hE8_le : ‖cexTrapezoidTable.cexW2k 4 (6 * Complex.I) -
      cexTrapezoidTable.modeMultiplier (2 * ((4 : ℕ) : ℤ)) * a8‖ ≤ 1 / 1000 := by
    rw [hW8_eq, hE8_lin, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith only [hs_lo', hs_hi', hC_lo, hC_hi]
  have hE12_le : ‖cexTrapezoidTable.cexW3k 4 -
      cexTrapezoidTable.modeMultiplier (3 * ((4 : ℕ) : ℤ)) * a12‖ ≤ 1 / 1000 := by
    rw [hW12_eq, hE12_lin, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_le]
    constructor <;> nlinarith only [hs_lo', hs_hi', hC_lo, hC_hi]
  have hE16_le : ‖cexTrapezoidTable.cexW4k 4 (6 * Complex.I) -
      cexTrapezoidTable.modeMultiplier (4 * ((4 : ℕ) : ℤ)) * a16‖ ≤ 1 / 1000 := by
    rw [hW16_eq, hE16_lin, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith only [hs_lo', hs_hi', hC_lo, hC_hi]
  have h1 : (143 / 100 : ℝ) ≤ cexTrapezoidTable.cexKappa 4 (6 * Complex.I) -
      ‖cexTrapezoidTable.cexAk 4‖ -
      ‖cexTrapezoidTable.cexW2k 4 (6 * Complex.I) -
        cexTrapezoidTable.modeMultiplier (2 * ((4 : ℕ) : ℤ)) * a8‖ -
      ‖cexTrapezoidTable.cexW3k 4 -
        cexTrapezoidTable.modeMultiplier (3 * ((4 : ℕ) : ℤ)) * a12‖ -
      ‖cexTrapezoidTable.cexW4k 4 (6 * Complex.I) -
        cexTrapezoidTable.modeMultiplier (4 * ((4 : ℕ) : ℤ)) * a16‖ := by
    linarith only [hkap_ge, hAk_le, hE8_le, hE12_le, hE16_le]
  exact h1.trans hge

/-- Bounds on `dMin`, `K`, `‖idealTilt g₁‖`, and `‖idealTilt g₃‖` for
`cexTrapezoidTable` (`wobbly28.tex`, line 958). -/
private theorem trap_geom_bounds :
    (18326 : ℝ) / 10000 ≤ cexTrapezoidTable.dMin ∧
    cexTrapezoidTable.K ≤ (43591 : ℝ) / 10000 := by
  let ca : ℝ := 3 / 5
  let sa : ℝ := 4 / 5
  let cb : ℝ := (Real.sqrt 23 - 3) / 10
  let sb : ℝ := Real.sin trapBeta
  obtain ⟨hcb_lo, hcb_hi⟩ := trapCosBeta_bounds
  obtain ⟨hsb_lo, hsb_hi⟩ := sin_trapBeta_bounds
  have hD1_eq : cexTrapezoidTable.foot .A - cexTrapezoidTable.foot .C =
      ⟨ca - cb, sa + sb⟩ := by
    apply Complex.ext
    · simp only [cexTrapezoidTable, isoTrapezoidTable_foot_A, isoTrapezoidTable_foot_C, one_smul,
        Complex.sub_re, rot_re, Real.cos_neg, cos_trapAlpha, cos_trapBeta, ca, cb]
    · simp only [cexTrapezoidTable, isoTrapezoidTable_foot_A, isoTrapezoidTable_foot_C, one_smul,
        Complex.sub_im, rot_im, Real.sin_neg, sin_trapAlpha, sa, sb]
      ring
  have hD2_eq : cexTrapezoidTable.foot .B - cexTrapezoidTable.foot .D =
      ⟨ca - cb, -(sa + sb)⟩ := by
    apply Complex.ext
    · simp only [cexTrapezoidTable, isoTrapezoidTable_foot_B, isoTrapezoidTable_foot_D, one_smul,
        Complex.sub_re, rot_re, Real.cos_neg, cos_trapAlpha, cos_trapBeta, ca, cb]
    · simp only [cexTrapezoidTable, isoTrapezoidTable_foot_B, isoTrapezoidTable_foot_D, one_smul,
        Complex.sub_im, rot_im, Real.sin_neg, sin_trapAlpha, sa, sb]
      ring
  have hd1_sq : cexTrapezoidTable.diag1 ^ 2 = (ca - cb) ^ 2 + (sa + sb) ^ 2 := by
    rw [RigidTable.diag1_eq, hD1_eq, complex_norm_sq_eq]
  have hd1_ge : (18326 : ℝ) / 10000 ≤ cexTrapezoidTable.diag1 := by
    have hnn := cexTrapezoidTable.diag1_pos.le
    dsimp only [ca, sa, cb, sb] at hd1_sq
    nlinarith only [hd1_sq, hnn, hcb_lo, hcb_hi, hsb_lo, hsb_hi]
  have hdMin_ge : (18326 : ℝ) / 10000 ≤ cexTrapezoidTable.dMin := by
    rw [RigidTable.dMin_eq, ← cexTrapezoidTable_diag_eq, min_self]
    exact hd1_ge
  have hK_le : cexTrapezoidTable.K ≤ (43591 : ℝ) / 10000 := by
    have hinner : inner ℝ cexTrapezoidTable.diagDir1 cexTrapezoidTable.diagDir2 =
        ((ca - cb) ^ 2 - (sa + sb) ^ 2) / cexTrapezoidTable.diag1 ^ 2 := by
      rw [RigidTable.diagDir1_eq, RigidTable.diagDir2_eq, ← cexTrapezoidTable_diag_eq,
        real_inner_smul_left, real_inner_smul_right, hD1_eq, hD2_eq, complex_inner_eq]
      field_simp [cexTrapezoidTable.diag1_pos.ne']
      ring
    have habs : |inner ℝ cexTrapezoidTable.diagDir1 cexTrapezoidTable.diagDir2| =
        ((sa + sb) ^ 2 - (ca - cb) ^ 2) / cexTrapezoidTable.diag1 ^ 2 := by
      rw [hinner, abs_of_nonpos]
      · ring
      · exact div_nonpos_of_nonpos_of_nonneg (by
          dsimp only [ca, sa, cb, sb]; nlinarith only [hcb_lo, hcb_hi, hsb_lo, hsb_hi])
          (sq_nonneg _)
    have h1sub : 1 - |inner ℝ cexTrapezoidTable.diagDir1 cexTrapezoidTable.diagDir2| =
        2 * (ca - cb) ^ 2 / cexTrapezoidTable.diag1 ^ 2 := by
      rw [habs]
      field_simp [cexTrapezoidTable.diag1_pos.ne']
      linarith only [hd1_sq]
    have hKsq : cexTrapezoidTable.K ^ 2 = cexTrapezoidTable.diag1 ^ 2 / (ca - cb) ^ 2 := by
      rw [RigidTable.K_sq_eq, h1sub]
      have hcb_ne : ca - cb ≠ 0 := by dsimp only [ca, cb]; linarith only [hcb_hi]
      field_simp [cexTrapezoidTable.diag1_pos.ne', hcb_ne]
    have hKsq_le : cexTrapezoidTable.K ^ 2 ≤ ((43591 : ℝ) / 10000) ^ 2 := by
      have hca_pos : 0 < ca - cb := by dsimp only [ca, cb]; linarith only [hcb_hi]
      rw [hKsq, div_le_iff₀ (sq_pos_of_pos hca_pos), hd1_sq]
      dsimp only [ca, sa, cb, sb]
      nlinarith only [hcb_lo, hcb_hi, hsb_lo, hsb_hi]
    nlinarith only [hKsq_le, cexTrapezoidTable.K_pos.le]
  exact ⟨hdMin_ge, hK_le⟩

private theorem trap_tilt_bounds (θ : ℝ) :
    ‖cexTrapezoidTable.idealTilt (cexBaseTerrain 4 (6 * Complex.I)) θ‖ ≤
      (37904 : ℝ) / 10000 ∧
    ‖cexTrapezoidTable.idealTilt trapG3 θ‖ ≤ (1519 : ℝ) / 100 := by
  let s := Real.sqrt 23
  let ca : ℝ := 3 / 5
  let sa : ℝ := 4 / 5
  let cb : ℝ := (s - 3) / 10
  let sb : ℝ := Real.sin trapBeta
  obtain ⟨hs_lo, hs_hi⟩ := sqrt23_bounds
  obtain ⟨hcb_lo, hcb_hi⟩ := trapCosBeta_bounds
  obtain ⟨hsb_lo, hsb_hi⟩ := sin_trapBeta_bounds
  have hca_pos : 0 < ca - cb := by dsimp only [ca, cb, s]; linarith only [hcb_hi]
  have hsa_pos : 0 < sa + sb := by dsimp only [sa, sb]; linarith only [hsb_lo]
  constructor
  · rw [cexTrapezoidTable.idealTilt_cexBaseTerrain cexTrapezoidTable_radius
      cexTrapezoidTable_four_mem_degenerateModes, norm_mul, norm_rot, one_mul]
    obtain ⟨hxp, hxm⟩ := trap_xiPlus_xiMinus
    calc
      ‖cexTrapezoidTable.xiPlus 4 * rot ((4 : ℝ) * θ) +
          cexTrapezoidTable.xiMinus 4 * rot (-((4 : ℝ) * θ))‖
        ≤ ‖cexTrapezoidTable.xiPlus 4 * rot ((4 : ℝ) * θ)‖ +
            ‖cexTrapezoidTable.xiMinus 4 * rot (-((4 : ℝ) * θ))‖ := norm_add_le _ _
      _ = ‖cexTrapezoidTable.xiPlus 4‖ + ‖cexTrapezoidTable.xiMinus 4‖ := by
            simp only [norm_mul, norm_rot, mul_one]
      _ ≤ (37904 : ℝ) / 10000 := by
            rw [hxp, hxm, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_neg (by linarith only [hs_lo]), abs_of_neg (by linarith only [hs_lo])]
            linarith only [hs_hi]
  · -- Express `tiltCoeffPlus j` and `tiltCoeffMinus j` in real coordinates for `j = 8, 12, 16`
    have hcoeff_real : ∀ (j : ℕ), 1 ≤ j →
        let X := chebT j ca - chebT j cb
        let Y := chebU (j - 1) ca * sa + chebU (j - 1) cb * sb
        cexTrapezoidTable.tiltCoeffPlus j =
          ((X / (2 * (ca - cb)) - Y / (2 * (sa + sb)) : ℝ) : ℂ) ∧
        cexTrapezoidTable.tiltCoeffMinus j =
          ((X / (2 * (ca - cb)) + Y / (2 * (sa + sb)) : ℝ) : ℂ) := by
      intro j hj
      dsimp only
      set X : ℝ := chebT j ca - chebT j cb
      set Y : ℝ := chebU (j - 1) ca * sa + chebU (j - 1) cb * sb
      have hD1 : cexTrapezoidTable.unitFoot .A - cexTrapezoidTable.unitFoot .C =
          ⟨ca - cb, sa + sb⟩ := by
        apply Complex.ext
        · simp only [cexTrapezoidTable, RigidTable.unitFoot_eq, isoTrapezoidTable_radius,
            isoTrapezoidTable_foot_A, isoTrapezoidTable_foot_C, inv_one, one_smul,
            Complex.sub_re, rot_re, Real.cos_neg, cos_trapAlpha, cos_trapBeta, ca, cb, s]
        · simp only [cexTrapezoidTable, RigidTable.unitFoot_eq, isoTrapezoidTable_radius,
            isoTrapezoidTable_foot_A, isoTrapezoidTable_foot_C, inv_one, one_smul,
            Complex.sub_im, rot_im, Real.sin_neg, sin_trapAlpha, sa, sb]
          ring
      have hD2 : cexTrapezoidTable.unitFoot .B - cexTrapezoidTable.unitFoot .D =
          ⟨ca - cb, -(sa + sb)⟩ := by
        apply Complex.ext
        · simp only [cexTrapezoidTable, RigidTable.unitFoot_eq, isoTrapezoidTable_radius,
            isoTrapezoidTable_foot_B, isoTrapezoidTable_foot_D, inv_one, one_smul,
            Complex.sub_re, rot_re, Real.cos_neg, cos_trapAlpha, cos_trapBeta, ca, cb, s]
        · simp only [cexTrapezoidTable, RigidTable.unitFoot_eq, isoTrapezoidTable_radius,
            isoTrapezoidTable_foot_B, isoTrapezoidTable_foot_D, inv_one, one_smul,
            Complex.sub_im, rot_im, Real.sin_neg, sin_trapAlpha, sa, sb]
          ring
      have hpow_rot : ∀ (t : ℝ), rot t ^ j = ⟨chebT j (Real.cos t),
          chebU (j - 1) (Real.cos t) * Real.sin t⟩ := by
        intro t
        have he : rot t ^ j = rot ((j : ℝ) * t) := by
          rw [rot_eq, rot_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
        rw [he]
        have hj1 : (j - 1) + 1 = j := Nat.sub_add_cancel hj
        apply Complex.ext
        · rw [rot_re, cos_nat_mul_eq_chebT]
        · have hs := sin_succ_mul_eq_chebU (j - 1) t
          rw [hj1] at hs
          rw [rot_im, hs]
      have hE1 : cexTrapezoidTable.unitFoot .A ^ j - cexTrapezoidTable.unitFoot .C ^ j =
          ⟨X, Y⟩ := by
        have hA : cexTrapezoidTable.unitFoot .A = rot trapAlpha := by
          simp [cexTrapezoidTable, RigidTable.unitFoot_eq, isoTrapezoidTable_radius,
            isoTrapezoidTable_foot_A]
        have hC : cexTrapezoidTable.unitFoot .C = rot (-trapBeta) := by
          simp [cexTrapezoidTable, RigidTable.unitFoot_eq, isoTrapezoidTable_radius,
            isoTrapezoidTable_foot_C]
        rw [hA, hC, hpow_rot, hpow_rot, Real.cos_neg, Real.sin_neg, cos_trapAlpha, sin_trapAlpha,
          cos_trapBeta]
        apply Complex.ext
        · simp only [Complex.sub_re, X, ca, cb, s]
        · simp only [Complex.sub_im, Y, ca, sa, cb, sb, s]; ring
      have hE2 : cexTrapezoidTable.unitFoot .B ^ j - cexTrapezoidTable.unitFoot .D ^ j =
          ⟨X, -Y⟩ := by
        have hB : cexTrapezoidTable.unitFoot .B = rot (-trapAlpha) := by
          simp [cexTrapezoidTable, RigidTable.unitFoot_eq, isoTrapezoidTable_radius,
            isoTrapezoidTable_foot_B]
        have hD : cexTrapezoidTable.unitFoot .D = rot trapBeta := by
          simp [cexTrapezoidTable, RigidTable.unitFoot_eq, isoTrapezoidTable_radius,
            isoTrapezoidTable_foot_D]
        rw [hB, hD, hpow_rot, hpow_rot, Real.cos_neg, Real.sin_neg, cos_trapAlpha, sin_trapAlpha,
          cos_trapBeta]
        apply Complex.ext
        · simp only [Complex.sub_re, X, ca, cb, s]
        · simp only [Complex.sub_im, Y, ca, sa, cb, sb, s]; ring
      have hΔ : (star (cexTrapezoidTable.unitFoot .A - cexTrapezoidTable.unitFoot .C) *
          (cexTrapezoidTable.unitFoot .B - cexTrapezoidTable.unitFoot .D)).im =
          -2 * (ca - cb) * (sa + sb) := by
        rw [hD1, hD2]; simp; ring
      have hca_ne : (ca - cb : ℝ) ≠ 0 := hca_pos.ne'
      have hsa_ne : (sa + sb : ℝ) ≠ 0 := hsa_pos.ne'
      have hden_ne : (2 : ℂ) * Complex.I * ((-2 * (ca - cb) * (sa + sb) : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hca_ne) hsa_ne))
      constructor
      · rw [RigidTable.tiltCoeffPlus_eq, hΔ, hD1, hD2, hE1, hE2, div_eq_iff hden_ne]
        apply Complex.ext
        · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
            sub_zero]
          ring
        · simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
            zero_mul, mul_zero, sub_zero, add_zero]
          field_simp [hca_ne, hsa_ne]; ring
      · rw [RigidTable.tiltCoeffMinus_eq, hΔ, hD1, hD2, hE1, hE2, div_eq_iff hden_ne]
        apply Complex.ext
        · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.star_def,
            Complex.conj_re, Complex.conj_im, zero_mul, mul_zero]
          ring
        · simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
            Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, mul_zero, sub_zero,
            add_zero]
          field_simp [hca_ne, hsa_ne]; ring
    have hsum_bound : ∀ (j : ℕ), 1 ≤ j →
        0 ≤ (chebT j ca - chebT j cb) * (sa + sb) -
          (chebU (j - 1) ca * sa + chebU (j - 1) cb * sb) * (ca - cb) →
        0 ≤ (chebT j ca - chebT j cb) * (sa + sb) +
          (chebU (j - 1) ca * sa + chebU (j - 1) cb * sb) * (ca - cb) →
        ‖cexTrapezoidTable.tiltCoeffPlus j‖ + ‖cexTrapezoidTable.tiltCoeffMinus j‖ =
          (chebT j ca - chebT j cb) / (ca - cb) := by
      intro j hj hp hm
      obtain ⟨h1, h2⟩ := hcoeff_real j hj
      set X : ℝ := chebT j ca - chebT j cb
      set Y : ℝ := chebU (j - 1) ca * sa + chebU (j - 1) cb * sb
      have hden_pos : 0 < 2 * (ca - cb) * (sa + sb) := by positivity
      have hp' : 0 ≤ X / (2 * (ca - cb)) - Y / (2 * (sa + sb)) := by
        rw [show X / (2 * (ca - cb)) - Y / (2 * (sa + sb)) =
          (X * (sa + sb) - Y * (ca - cb)) / (2 * (ca - cb) * (sa + sb)) by
          field_simp [hca_pos.ne', hsa_pos.ne']]
        exact div_nonneg hp hden_pos.le
      have hm' : 0 ≤ X / (2 * (ca - cb)) + Y / (2 * (sa + sb)) := by
        rw [show X / (2 * (ca - cb)) + Y / (2 * (sa + sb)) =
          (X * (sa + sb) + Y * (ca - cb)) / (2 * (ca - cb) * (sa + sb)) by
          field_simp [hca_pos.ne', hsa_pos.ne']]
        exact div_nonneg hm hden_pos.le
      rw [h1, h2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hp', abs_of_nonneg hm']
      field_simp [hca_pos.ne']; ring
    obtain ⟨hT8a, hT12a, hT16a⟩ := chebT_alpha_vals
    obtain ⟨hT8b, hT12b, hT16b⟩ := chebT_beta_vals
    obtain ⟨_, _, _, _, hU7a, _, hU11a, hU15a⟩ := chebU_alpha_vals
    obtain ⟨_, _, _, _, hU7b, _, hU11b, hU15b⟩ := chebU_beta_vals
    have hdiff : (4204 / 10000 : ℝ) ≤ ca - cb ∧ ca - cb ≤ (4205 / 10000 : ℝ) := by
      dsimp only [ca, cb, s]; constructor <;> linarith only [hcb_lo, hcb_hi]
    have hsum : (17837 / 10000 : ℝ) ≤ sa + sb := by
      dsimp only [sa, sb]; linarith only [hsb_lo]
    have h8 : ‖cexTrapezoidTable.tiltCoeffPlus 8‖ + ‖cexTrapezoidTable.tiltCoeffMinus 8‖ ≤
        7041 / 10000 := by
      have hX : (296 / 1000 : ℝ) ≤ chebT 8 ca - chebT 8 cb := by
        dsimp only [ca, cb, s]; rw [hT8a, hT8b]; linarith only [hs_lo]
      have hY : -(86 / 1000 : ℝ) ≤ chebU 7 ca * sa + chebU 7 cb * sb ∧
          chebU 7 ca * sa + chebU 7 cb * sb ≤ -(85 / 1000 : ℝ) := by
        dsimp only [ca, sa, cb, sb, s]; rw [hU7a, hU7b]
        constructor <;> nlinarith only [hs_lo, hs_hi, hsb_lo, hsb_hi]
      have hXS : (5 / 10 : ℝ) ≤ (chebT 8 ca - chebT 8 cb) * (sa + sb) :=
        (by norm_num : (5 / 10 : ℝ) ≤ (296 / 1000) * (17837 / 10000)).trans
          (mul_le_mul hX hsum (by norm_num) (by linarith only [hX]))
      have hYC1 : -(4 / 100 : ℝ) ≤ (chebU 7 ca * sa + chebU 7 cb * sb) * (ca - cb) := by
        nlinarith only [hY.1, hY.2, hdiff.1, hdiff.2]
      have hYC2 : (chebU 7 ca * sa + chebU 7 cb * sb) * (ca - cb) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (hY.2.trans (by norm_num)) (le_trans (by norm_num) hdiff.1)
      rw [hsum_bound 8 (by norm_num)
        (by rw [show 8 - 1 = 7 from rfl]
            exact sub_nonneg.mpr ((hYC2.trans (by norm_num)).trans hXS))
        (by rw [show 8 - 1 = 7 from rfl]
            exact le_trans (by norm_num) (add_le_add hXS hYC1))]
      dsimp only [ca, cb, s]; rw [div_le_iff₀ (by linarith only [hcb_hi]), hT8a, hT8b]
      linarith only [hs_lo, hs_hi]
    have h12 : ‖cexTrapezoidTable.tiltCoeffPlus 12‖ +
        ‖cexTrapezoidTable.tiltCoeffMinus 12‖ ≤ 16481 / 10000 := by
      have hX : (6928 / 10000 : ℝ) ≤ chebT 12 ca - chebT 12 cb := by
        dsimp only [ca, cb, s]; rw [hT12a, hT12b]; linarith only [hs_lo]
      have hY : -(182 / 100 : ℝ) ≤ chebU 11 ca * sa + chebU 11 cb * sb ∧
          chebU 11 ca * sa + chebU 11 cb * sb ≤ -(181 / 100 : ℝ) := by
        dsimp only [ca, sa, cb, sb, s]; rw [hU11a, hU11b]
        constructor <;> nlinarith only [hs_lo, hs_hi, hsb_lo, hsb_hi]
      have hXS : (12 / 10 : ℝ) ≤ (chebT 12 ca - chebT 12 cb) * (sa + sb) :=
        (by norm_num : (12 / 10 : ℝ) ≤ (6928 / 10000) * (17837 / 10000)).trans
          (mul_le_mul hX hsum (by norm_num) (by linarith only [hX]))
      have hYC1 : -(8 / 10 : ℝ) ≤ (chebU 11 ca * sa + chebU 11 cb * sb) * (ca - cb) := by
        nlinarith only [hY.1, hY.2, hdiff.1, hdiff.2]
      have hYC2 : (chebU 11 ca * sa + chebU 11 cb * sb) * (ca - cb) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (hY.2.trans (by norm_num)) (le_trans (by norm_num) hdiff.1)
      rw [hsum_bound 12 (by norm_num)
        (by rw [show 12 - 1 = 11 from rfl]
            exact sub_nonneg.mpr ((hYC2.trans (by norm_num)).trans hXS))
        (by rw [show 12 - 1 = 11 from rfl]
            exact le_trans (by norm_num) (add_le_add hXS hYC1))]
      dsimp only [ca, cb, s]; rw [div_le_iff₀ (by linarith only [hcb_hi]), hT12a, hT12b]
      linarith only [hs_lo, hs_hi]
    have h16 : ‖cexTrapezoidTable.tiltCoeffPlus 16‖ +
        ‖cexTrapezoidTable.tiltCoeffMinus 16‖ ≤ 7716 / 10000 := by
      have hX : (3243 / 10000 : ℝ) ≤ chebT 16 ca - chebT 16 cb := by
        dsimp only [ca, cb, s]; rw [hT16a, hT16b]; linarith only [hs_lo]
      have hY : (515 / 1000 : ℝ) ≤ chebU 15 ca * sa + chebU 15 cb * sb ∧
          chebU 15 ca * sa + chebU 15 cb * sb ≤ (516 / 1000 : ℝ) := by
        dsimp only [ca, sa, cb, sb, s]; rw [hU15a, hU15b]
        constructor <;> nlinarith only [hs_lo, hs_hi, hsb_lo, hsb_hi]
      have hXS : (5 / 10 : ℝ) ≤ (chebT 16 ca - chebT 16 cb) * (sa + sb) :=
        (by norm_num : (5 / 10 : ℝ) ≤ (3243 / 10000) * (17837 / 10000)).trans
          (mul_le_mul hX hsum (by norm_num) (by linarith only [hX]))
      have hYC1 : 0 ≤ (chebU 15 ca * sa + chebU 15 cb * sb) * (ca - cb) :=
        mul_nonneg (le_trans (by norm_num) hY.1) (le_trans (by norm_num) hdiff.1)
      have hYC2 : (chebU 15 ca * sa + chebU 15 cb * sb) * (ca - cb) ≤ (3 / 10 : ℝ) := by
        nlinarith only [hY.1, hY.2, hdiff.1, hdiff.2]
      rw [hsum_bound 16 (by norm_num)
        (by rw [show 16 - 1 = 15 from rfl]
            exact sub_nonneg.mpr ((hYC2.trans (by norm_num)).trans hXS))
        (by rw [show 16 - 1 = 15 from rfl]
            exact le_trans (by norm_num) (add_le_add hXS hYC1))]
      dsimp only [ca, cb, s]; rw [div_le_iff₀ (by linarith only [hcb_hi]), hT16a, hT16b]
      linarith only [hs_lo, hs_hi]
    set a8 : ℂ := ((4970 / 1000 : ℝ) : ℂ) * Complex.I
    set a12 : ℂ := ((-(5138 / 1000) : ℝ) : ℂ)
    set a16 : ℂ := ((4173 / 1000 : ℝ) : ℂ) * Complex.I
    have hsplit : trapG3 = fun z ↦ (a8 * z ^ 8).re + (a12 * z ^ 12).re + (a16 * z ^ 16).re := by
      funext z; simp [trapG3, a8, a12, a16]
    rw [hsplit, cexTrapezoidTable.idealTilt_add, cexTrapezoidTable.idealTilt_add]
    have ha8 : ‖a8‖ = 4970 / 1000 := by simp [a8]
    have ha12 : ‖a12‖ = 5138 / 1000 := by simp [a12]
    have ha16 : ‖a16‖ = 4173 / 1000 := by simp [a16]
    have hb8 := cexTrapezoidTable.norm_idealTilt_re_mul_pow_le cexTrapezoidTable_radius a8 8 θ
    have hb12 := cexTrapezoidTable.norm_idealTilt_re_mul_pow_le cexTrapezoidTable_radius a12 12 θ
    have hb16 := cexTrapezoidTable.norm_idealTilt_re_mul_pow_le cexTrapezoidTable_radius a16 16 θ
    rw [ha8] at hb8; rw [ha12] at hb12; rw [ha16] at hb16
    have hb8' : ‖cexTrapezoidTable.idealTilt (fun z ↦ (a8 * z ^ 8).re) θ‖ ≤
        (4970 / 1000) * (7041 / 10000) :=
      hb8.trans (mul_le_mul_of_nonneg_left h8 (by norm_num))
    have hb12' : ‖cexTrapezoidTable.idealTilt (fun z ↦ (a12 * z ^ 12).re) θ‖ ≤
        (5138 / 1000) * (16481 / 10000) :=
      hb12.trans (mul_le_mul_of_nonneg_left h12 (by norm_num))
    have hb16' : ‖cexTrapezoidTable.idealTilt (fun z ↦ (a16 * z ^ 16).re) θ‖ ≤
        (4173 / 1000) * (7716 / 10000) :=
      hb16.trans (mul_le_mul_of_nonneg_left h16 (by norm_num))
    have htri := (norm_add_le
        (cexTrapezoidTable.idealTilt (fun z ↦ (a8 * z ^ 8).re) θ +
          cexTrapezoidTable.idealTilt (fun z ↦ (a12 * z ^ 12).re) θ)
        (cexTrapezoidTable.idealTilt (fun z ↦ (a16 * z ^ 16).re) θ)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    linarith only [htri, hb8', hb12', hb16']

/-- Remainder bound `R(4e-3) ≤ 0.93 · (4e-3)³` (`wobbly28.tex`, line 960). -/
private theorem trap_rem_at_max :
    cexTrapezoidTable.thirdOrderRem 10 114 (841 / 5) (37904 / 10000) (1519 / 100) (4 / 1000) ≤
      (93 / 100 : ℝ) * (4 / 1000) ^ 3 := by
  obtain ⟨hdMin_ge, hK_le⟩ := trap_geom_bounds
  have hdMin_pos : 0 < cexTrapezoidTable.dMin := cexTrapezoidTable.dMin_pos
  have hK_pos : 0 < cexTrapezoidTable.K := cexTrapezoidTable.K_pos
  rw [RigidTable.thirdOrderRem_eq]
  set ε : ℝ := 4 / 1000
  set L : ℝ := ε * 10 + ε ^ 3 * (841 / 5)
  set t₀ : ℝ := L * cexTrapezoidTable.K
  set t₁ : ℝ := min t₀ (ε * (37904 / 10000) + ε ^ 3 * (1519 / 100) +
    (2 * cexTrapezoidTable.K * L / cexTrapezoidTable.dMin) * fHalf (t₀ ^ 2) * t₀ ^ 2)
  set Φ₁ : ℝ := fHalf (t₁ ^ 2) * t₁ ^ 2
  set δ : ℝ :=
    ε ^ 3 * (1519 / 100) + (2 * cexTrapezoidTable.K * L / cexTrapezoidTable.dMin) * Φ₁
  have hL_val : L = 400107648 / 10000000000 := by simp only [L, ε]; norm_num
  have ht₀_nn : 0 ≤ t₀ := mul_nonneg (by rw [hL_val]; norm_num) hK_pos.le
  have ht₀_le : t₀ ≤ 17442 / 100000 := by
    have h1 : L * cexTrapezoidTable.K ≤ L * (43591 / 10000) := by
      rw [hL_val]; nlinarith only [hK_le]
    change L * cexTrapezoidTable.K ≤ 17442 / 100000
    rw [hL_val] at h1 ⊢
    linarith only [h1]
  have hf0_le : fHalf (t₀ ^ 2) ≤ 50387 / 100000 := by
    rw [fHalf_eq, div_le_iff₀ (by linarith [Real.sqrt_nonneg (1 - t₀ ^ 2)])]
    have hrt : (98467 : ℝ) / 100000 ≤ Real.sqrt (1 - t₀ ^ 2) := by
      have hsq : ((98467 : ℝ) / 100000) ^ 2 ≤ 1 - t₀ ^ 2 := by nlinarith
      calc
        (98467 : ℝ) / 100000 = Real.sqrt (((98467 : ℝ) / 100000) ^ 2) :=
          (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (1 - t₀ ^ 2) := Real.sqrt_le_sqrt hsq
    linarith
  have hfac_le : 2 * cexTrapezoidTable.K * L / cexTrapezoidTable.dMin ≤ 19035 / 100000 := by
    rw [div_le_iff₀ hdMin_pos, hL_val]
    nlinarith
  have hfac_nn : 0 ≤ 2 * cexTrapezoidTable.K * L / cexTrapezoidTable.dMin := by
    rw [hL_val]; positivity
  have ht₁_nn : 0 ≤ t₁ := by
    refine le_min ht₀_nn ?_
    have hf0_nn : 0 ≤ fHalf (t₀ ^ 2) := by
      rw [fHalf_eq]; exact div_nonneg zero_le_one (by linarith [Real.sqrt_nonneg (1 - t₀ ^ 2)])
    have : 0 ≤
        (2 * cexTrapezoidTable.K * L / cexTrapezoidTable.dMin) * fHalf (t₀ ^ 2) * t₀ ^ 2 :=
      mul_nonneg (mul_nonneg hfac_nn hf0_nn) (sq_nonneg t₀)
    simp only [ε]; linarith
  have ht₁_le : t₁ ≤ 18081 / 1000000 := by
    refine (min_le_right _ _).trans ?_
    have hprod :
        (2 * cexTrapezoidTable.K * L / cexTrapezoidTable.dMin) * fHalf (t₀ ^ 2) * t₀ ^ 2 ≤
        (19035 / 100000) * (50387 / 100000) * (17442 / 100000) ^ 2 := by
      have h1 : fHalf (t₀ ^ 2) * t₀ ^ 2 ≤ (50387 / 100000) * (17442 / 100000) ^ 2 := by
        have hf0_nn : 0 ≤ fHalf (t₀ ^ 2) := by
          rw [fHalf_eq]; exact div_nonneg zero_le_one (by linarith [Real.sqrt_nonneg (1 - t₀ ^ 2)])
        have hsq : t₀ ^ 2 ≤ (17442 / 100000) ^ 2 := by nlinarith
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
  have hf1_le : fHalf (t₁ ^ 2) ≤ 500042 / 1000000 := by
    rw [fHalf_eq, div_le_iff₀ (by linarith [Real.sqrt_nonneg (1 - t₁ ^ 2)])]
    have hrt : (999836 : ℝ) / 1000000 ≤ Real.sqrt (1 - t₁ ^ 2) := by
      have hsq : ((999836 : ℝ) / 1000000) ^ 2 ≤ 1 - t₁ ^ 2 := by nlinarith
      calc
        (999836 : ℝ) / 1000000 = Real.sqrt (((999836 : ℝ) / 1000000) ^ 2) :=
          (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (1 - t₁ ^ 2) := Real.sqrt_le_sqrt hsq
    linarith
  have hΦ₁_nn : 0 ≤ Φ₁ := mul_nonneg hf1_nn (sq_nonneg t₁)
  have hΦ₁_le : Φ₁ ≤ 16348 / 100000000 := by
    have hsq : t₁ ^ 2 ≤ (18081 / 1000000) ^ 2 := by nlinarith
    have := mul_le_mul hf1_le hsq (sq_nonneg t₁) (by norm_num)
    linarith
  have hδ_nn : 0 ≤ δ := by
    have : 0 ≤ (2 * cexTrapezoidTable.K * L / cexTrapezoidTable.dMin) * Φ₁ :=
      mul_nonneg hfac_nn hΦ₁_nn
    simp only [δ, ε]; linarith
  have hδ_le : δ ≤ 32092 / 1000000000 := by
    have := mul_le_mul hfac_le hΦ₁_le hΦ₁_nn (by norm_num)
    simp only [δ, ε]; linarith
  have ht1_sub :
      (fHalf (t₁ ^ 2) - 1 / 2) * t₁ ^ 2 ≤ (42 / 1000000) * (18081 / 1000000) ^ 2 := by
    have h1 : fHalf (t₁ ^ 2) - 1 / 2 ≤ 42 / 1000000 := by linarith
    have hsq : t₁ ^ 2 ≤ (18081 / 1000000) ^ 2 := by nlinarith
    have hf_ge : 0 ≤ fHalf (t₁ ^ 2) - 1 / 2 := by
      rw [sub_nonneg, fHalf_eq, div_le_div_iff₀ two_pos
        (by linarith [Real.sqrt_nonneg (1 - t₁ ^ 2)])]
      have : Real.sqrt (1 - t₁ ^ 2) ≤ 1 := by
        calc Real.sqrt (1 - t₁ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
        _ = 1 := Real.sqrt_one
      linarith
    exact mul_le_mul h1 hsq (sq_nonneg t₁) (by norm_num)
  have hmid : (t₁ + ε * (37904 / 10000)) * δ ≤
      (18081 / 1000000 + ε * (37904 / 10000)) * (32092 / 1000000000) := by
    exact mul_le_mul (by linarith) hδ_le hδ_nn (by simp only [ε]; norm_num)
  have hΦ_sq : Φ₁ ^ 2 ≤ (16348 / 100000000) ^ 2 := by nlinarith
  change ε * 114 * Φ₁ ^ 2 +
      2 * ε * 10 * ((fHalf (t₁ ^ 2) - 1 / 2) * t₁ ^ 2 +
        (1 / 2) * (t₁ + ε * (37904 / 10000)) * δ) +
      2 * ε ^ 3 * (841 / 5) * Φ₁ ≤ (93 / 100 : ℝ) * (4 / 1000) ^ 3
  simp only [ε] at hmid ⊢
  nlinarith

/-! ### 3. Theorem 5.7 and Remark 5.9(g) -/

/-- **Theorem 5.7** (`wobbly28.tex`, lines 940–950): on `cexTrapezoidTerrain ε` for any
`0 < ε ≤ 4e-3`, the Lipschitz constant satisfies `L ≤ 10ε + 169ε³ ≤ 0.0401`, `SmallL L` holds,
`w_AC(θ) ≥ 0.5 ε³ > 0` for every `θ`, and `cexTrapezoidTable` cannot be stabilized. -/
theorem theorem_5_7 {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 4 / 1000) :
    ∃ (L : NNReal) (hg : LipschitzWith L (cexTrapezoidTerrain ε))
      (hL : cexTrapezoidTable.SmallL L),
      (L : ℝ) ≤ 10 * ε + 169 * ε ^ 3 ∧
      (L : ℝ) ≤ 401 / 10000 ∧
      (∀ θ : ℝ,
        (1 / 2) * ε ^ 3 ≤ cexTrapezoidTable.wobbleAC (cexTrapezoidTerrain ε) hg hL θ) ∧
      ¬ cexTrapezoidTable.CanBeStabilized (cexTrapezoidTerrain ε) := by
  let L_real : ℝ := ε * 10 + ε ^ 3 * (841 / 5)
  have hL_nn : 0 ≤ L_real := by positivity
  let L : NNReal := ⟨L_real, hL_nn⟩
  have hL_coe : (L : ℝ) = ε * 10 + ε ^ 3 * (841 / 5) := rfl
  have hL_le1 : (L : ℝ) ≤ 10 * ε + 169 * ε ^ 3 := by
    rw [hL_coe]; nlinarith [pow_nonneg hε_pos.le 3]
  have hL_le2 : (L : ℝ) ≤ 401 / 10000 := by
    have hε3 : ε ^ 3 ≤ (4 / 1000) ^ 3 := pow_le_pow_left₀ hε_pos.le hε_le 3
    rw [hL_coe]; linarith
  -- Smoothness and gradient/Hessian bounds on `closedBall 0 1`
  have hg₁_cd : ContDiff ℝ (⊤ : ℕ∞) (cexBaseTerrain 4 (6 * Complex.I)) :=
    contDiff_cexBaseTerrain 4 (6 * Complex.I)
  have hgrad₁ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖gradC (cexBaseTerrain 4 (6 * Complex.I)) z‖ ≤ 10 := by
    intro z hz
    have h := norm_gradC_cexBaseTerrain_le (k := 4) (by norm_num) (6 * Complex.I) hz
    have h6 : ‖(6 : ℂ) * Complex.I‖ = 6 := by simp
    rw [h6] at h; norm_num at h; exact h
  have hD2₁ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖fderiv ℝ (fderiv ℝ (cexBaseTerrain 4 (6 * Complex.I))) z‖ ≤ 114 := by
    intro z hz
    have h := norm_fderiv_fderiv_cexBaseTerrain_le (k := 4) (by norm_num) (6 * Complex.I) hz
    have h6 : ‖(6 : ℂ) * Complex.I‖ = 6 := by simp
    rw [h6] at h; norm_num at h; exact h
  set a8 : ℂ := ((4970 / 1000 : ℝ) : ℂ) * Complex.I
  set a12 : ℂ := ((-(5138 / 1000) : ℝ) : ℂ)
  set a16 : ℂ := ((4173 / 1000 : ℝ) : ℂ) * Complex.I
  have hg₃_eq : trapG3 = fun z ↦ (a8 * z ^ 8).re + (a12 * z ^ 12).re + (a16 * z ^ 16).re := by
    funext z; simp [trapG3, a8, a12, a16]
  have hg₃_cd : ContDiff ℝ (⊤ : ℕ∞) trapG3 := by
    rw [hg₃_eq]
    exact ((contDiff_re_mul_pow a8 8).add (contDiff_re_mul_pow a12 12)).add
      (contDiff_re_mul_pow a16 16)
  have hgrad₃ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖gradC trapG3 z‖ ≤ 841 / 5 := by
    intro z hz
    have hfd_eq : fderiv ℝ trapG3 z =
        fderiv ℝ (fun x : ℂ ↦ (a8 * x ^ 8).re) z +
        fderiv ℝ (fun x : ℂ ↦ (a12 * x ^ 12).re) z +
        fderiv ℝ (fun x : ℂ ↦ (a16 * x ^ 16).re) z := by
      have hd8 := ((contDiff_re_mul_pow a8 8).differentiable (by simp) z).hasFDerivAt
      have hd12 := ((contDiff_re_mul_pow a12 12).differentiable (by simp) z).hasFDerivAt
      have hd16 := ((contDiff_re_mul_pow a16 16).differentiable (by simp) z).hasFDerivAt
      rw [hg₃_eq]
      exact ((hd8.add hd12).add hd16).fderiv
    rw [norm_gradC_eq, hfd_eq]
    have h8 := norm_gradC_re_mul_pow_le a8 8 hz
    have h12 := norm_gradC_re_mul_pow_le a12 12 hz
    have h16 := norm_gradC_re_mul_pow_le a16 16 hz
    rw [norm_gradC_eq] at h8 h12 h16
    have ha8 : ‖a8‖ = 4970 / 1000 := by simp [a8]
    have ha12 : ‖a12‖ = 5138 / 1000 := by simp [a12]
    have ha16 : ‖a16‖ = 4173 / 1000 := by simp [a16]
    rw [ha8] at h8; rw [ha12] at h12; rw [ha16] at h16
    have h8' : ‖fderiv ℝ (fun x : ℂ ↦ (a8 * x ^ 8).re) z‖ ≤ 994 / 25 :=
      h8.trans (by norm_num)
    have h12' : ‖fderiv ℝ (fun x : ℂ ↦ (a12 * x ^ 12).re) z‖ ≤ 7707 / 125 :=
      h12.trans (by norm_num)
    have h16' : ‖fderiv ℝ (fun x : ℂ ↦ (a16 * x ^ 16).re) z‖ ≤ 8346 / 125 :=
      h16.trans (by norm_num)
    calc
      ‖fderiv ℝ (fun x : ℂ ↦ (a8 * x ^ 8).re) z +
          fderiv ℝ (fun x : ℂ ↦ (a12 * x ^ 12).re) z +
          fderiv ℝ (fun x : ℂ ↦ (a16 * x ^ 16).re) z‖
        ≤ ‖fderiv ℝ (fun x : ℂ ↦ (a8 * x ^ 8).re) z +
            fderiv ℝ (fun x : ℂ ↦ (a12 * x ^ 12).re) z‖ +
            ‖fderiv ℝ (fun x : ℂ ↦ (a16 * x ^ 16).re) z‖ := norm_add_le _ _
      _ ≤ (‖fderiv ℝ (fun x : ℂ ↦ (a8 * x ^ 8).re) z‖ +
            ‖fderiv ℝ (fun x : ℂ ↦ (a12 * x ^ 12).re) z‖) +
            ‖fderiv ℝ (fun x : ℂ ↦ (a16 * x ^ 16).re) z‖ :=
            add_le_add_left (norm_add_le _ _) _
      _ ≤ 841 / 5 := by linarith only [h8', h12', h16']
  have hlip₃ : ∀ x ∈ Metric.closedBall (0 : ℂ) 1, ∀ y ∈ Metric.closedBall (0 : ℂ) 1,
      |trapG3 x - trapG3 y| ≤ (841 / 5) * ‖x - y‖ := by
    have hlip := lipschitzOn_closedBall_of_gradC_le (L := ⟨841 / 5, by norm_num⟩)
      (fun z _ ↦ hg₃_cd.differentiable (by simp) z) hgrad₃
    intro x hx y hy
    have h := hlip.dist_le_mul x hx y hy
    rw [Real.dist_eq, Complex.dist_eq] at h
    exact h
  -- Global Lipschitz property via `lipschitzWith_radialExtend`
  have hg : LipschitzWith L (cexTrapezoidTerrain ε) := by
    have hbase : LipschitzOnWith L (fun z ↦ ε * cexBaseTerrain 4 (6 * Complex.I) z +
        ε ^ 3 * trapG3 z) (Metric.closedBall 0 1) := by
      refine lipschitzOn_closedBall_of_gradC_le
        (fun z _ ↦ ((hg₁_cd.differentiable (by simp) z).const_mul ε).add
          ((hg₃_cd.differentiable (by simp) z).const_mul (ε ^ 3))) fun z hz ↦ ?_
      have hd1 := ((hg₁_cd.differentiable (by simp) z).hasFDerivAt).const_mul ε
      have hd3 := ((hg₃_cd.differentiable (by simp) z).hasFDerivAt).const_mul (ε ^ 3)
      have hsum :
          HasFDerivAt (fun x ↦ ε * cexBaseTerrain 4 (6 * Complex.I) x + ε ^ 3 * trapG3 x)
            (ε • fderiv ℝ (cexBaseTerrain 4 (6 * Complex.I)) z +
              ε ^ 3 • fderiv ℝ trapG3 z) z :=
        hd1.add hd3
      rw [norm_gradC_eq, hsum.fderiv]
      calc
        ‖ε • fderiv ℝ (cexBaseTerrain 4 (6 * Complex.I)) z +
            ε ^ 3 • fderiv ℝ trapG3 z‖
          ≤ ‖ε • fderiv ℝ (cexBaseTerrain 4 (6 * Complex.I)) z‖ +
              ‖ε ^ 3 • fderiv ℝ trapG3 z‖ := norm_add_le _ _
        _ = ε * ‖gradC (cexBaseTerrain 4 (6 * Complex.I)) z‖ +
              ε ^ 3 * ‖gradC trapG3 z‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hε_pos.le,
                Real.norm_of_nonneg (pow_nonneg hε_pos.le 3), norm_gradC_eq, norm_gradC_eq]
        _ ≤ ε * 10 + ε ^ 3 * (841 / 5) := by
              have h1 := hgrad₁ z hz
              have h3 := hgrad₃ z hz
              nlinarith [pow_nonneg hε_pos.le 3]
    have heq_disc : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        (ε * ((z ^ 4).re - 3 * (‖z‖ ^ 2 - 1) * (z ^ 8).im) -
          ε ^ 3 * (((4970 : ℝ) / 1000) * (z ^ 8).im +
            ((5138 : ℝ) / 1000) * (z ^ 12).re + ((4173 : ℝ) / 1000) * (z ^ 16).im)) =
        ε * cexBaseTerrain 4 (6 * Complex.I) z + ε ^ 3 * trapG3 z := by
      intro z hz
      have h := cexTrapezoidTerrain_eq_on_disc ε hz
      have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      rwa [cexTrapezoidTerrain, radialExtend_eq_self _ hz'] at h
    refine lipschitzWith_radialExtend (LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_)
    rw [heq_disc x hx, heq_disc y hy]
    exact hbase.dist_le_mul x hx y hy
  -- Small-slope condition `SmallL L`
  have hL : cexTrapezoidTable.SmallL L := by
    obtain ⟨hdMin_ge, hK_le⟩ := trap_geom_bounds
    have hK_pos : 0 < cexTrapezoidTable.K := cexTrapezoidTable.K_pos
    have hdMin_pos : 0 < cexTrapezoidTable.dMin := cexTrapezoidTable.dMin_pos
    have hLK : (L : ℝ) * cexTrapezoidTable.K ≤ 175 / 1000 := by
      have : (L : ℝ) * cexTrapezoidTable.K ≤ (401 / 10000) * (43591 / 10000) :=
        mul_le_mul hL_le2 hK_le hK_pos.le (by norm_num)
      linarith
    refine ⟨by rw [hL_coe]; positivity, by linarith, ?_⟩
    rw [cexTrapezoidTable_radius]
    have hrt3 : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 3]
    have hnum : 4 * ((L : ℝ) * cexTrapezoidTable.K) ^ 2 ≤ 4 * (175 / 1000) ^ 2 := by
      have hnn : 0 ≤ (L : ℝ) * cexTrapezoidTable.K :=
        mul_nonneg (NNReal.coe_nonneg L) hK_pos.le
      nlinarith
    have hden : (1732 / 1000) * (18326 / 10000) < Real.sqrt 3 * cexTrapezoidTable.dMin := by
      nlinarith [Real.sqrt_nonneg 3]
    have hdiv : 4 / Real.sqrt 3 * (1 / cexTrapezoidTable.dMin) *
        ((L : ℝ) * cexTrapezoidTable.K) ^ 2 =
        4 * ((L : ℝ) * cexTrapezoidTable.K) ^ 2 / (Real.sqrt 3 * cexTrapezoidTable.dMin) := by
      ring
    rw [hdiv, div_lt_one (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hdMin_pos)]
    linarith
  -- Uniform lower bound `w_AC(θ) ≥ 0.5 ε³` from Propositions 5.2 and 5.6
  have hw_ge : ∀ θ : ℝ,
      (1 / 2) * ε ^ 3 ≤ cexTrapezoidTable.wobbleAC (cexTrapezoidTerrain ε) hg hL θ := by
    intro θ
    have h52 := cexTrapezoidTable.abs_wobbleAC_sub_thirdOrder_le cexTrapezoidTable_radius hg hL
      hε_pos (by norm_num : (0 : ℝ) ≤ 10) (by norm_num : (0 : ℝ) ≤ 114)
      (by norm_num : (0 : ℝ) ≤ 841 / 5) (by norm_num : (0 : ℝ) ≤ 37904 / 10000)
      (by norm_num : (0 : ℝ) ≤ 1519 / 100) hL_coe
      (fun z hz ↦ cexTrapezoidTerrain_eq_on_disc ε hz)
      (fun z _ ↦ hg₁_cd.contDiffAt.of_le (by simp))
      hgrad₁ hD2₁ hlip₃
      (fun φ ↦ (trap_tilt_bounds φ).1) (fun φ ↦ (trap_tilt_bounds φ).2) θ
    have hF0 : cexTrapezoidTable.idealWobble (cexBaseTerrain 4 (6 * Complex.I)) θ = 0 :=
      cexTrapezoidTable.idealWobble_cexBaseTerrain cexTrapezoidTable_radius
        cexTrapezoidTable_four_mem_degenerateModes (6 * Complex.I) θ
    rw [hF0, mul_zero, sub_zero] at h52
    have hmono := (cexTrapezoidTable.thirdOrderRem_div_pow_five_monotone_and_tendsto
      (by norm_num : (0 : ℝ) ≤ 10) (by norm_num : (0 : ℝ) ≤ 114)
      (by norm_num : (0 : ℝ) ≤ 841 / 5) (by norm_num : (0 : ℝ) ≤ 37904 / 10000)
      (by norm_num : (0 : ℝ) ≤ 1519 / 100)).1
    have hmax_small : ((4 / 1000 : ℝ) * 10 + (4 / 1000 : ℝ) ^ 3 * (841 / 5)) *
        cexTrapezoidTable.K ≤ 1 / 2 := by
      obtain ⟨_, hK_le⟩ := trap_geom_bounds
      have hK_pos : 0 < cexTrapezoidTable.K := cexTrapezoidTable.K_pos
      nlinarith
    have hdiv_le : cexTrapezoidTable.thirdOrderRem 10 114 (841 / 5) (37904 / 10000)
          (1519 / 100) ε / ε ^ 5 ≤
        cexTrapezoidTable.thirdOrderRem 10 114 (841 / 5) (37904 / 10000)
          (1519 / 100) (4 / 1000) / (4 / 1000) ^ 5 :=
      hmono ⟨hε_pos, le_trans (by
        have hε3 : ε ^ 3 ≤ (4 / 1000) ^ 3 := pow_le_pow_left₀ hε_pos.le hε_le 3
        have hK_pos : 0 < cexTrapezoidTable.K := cexTrapezoidTable.K_pos
        nlinarith) hmax_small⟩
        ⟨by norm_num, hmax_small⟩ hε_le
    have hrem_le : cexTrapezoidTable.thirdOrderRem 10 114 (841 / 5) (37904 / 10000)
        (1519 / 100) ε ≤ (93 / 100) * ε ^ 3 := by
      have h1 : cexTrapezoidTable.thirdOrderRem 10 114 (841 / 5) (37904 / 10000)
          (1519 / 100) ε / ε ^ 5 ≤ (93 / 100) / (4 / 1000) ^ 2 := by
        refine hdiv_le.trans ?_
        have h2 := trap_rem_at_max
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
        linarith
      have h3 : cexTrapezoidTable.thirdOrderRem 10 114 (841 / 5) (37904 / 10000)
          (1519 / 100) ε ≤ ((93 / 100) / (4 / 1000) ^ 2) * ε ^ 5 :=
        (div_le_iff₀ (pow_pos hε_pos 5)).mp h1
      have hε2 : ε ^ 2 ≤ (4 / 1000) ^ 2 := pow_le_pow_left₀ hε_pos.le hε_le 2
      have h53 : ((93 / 100) / (4 / 1000) ^ 2) * ε ^ 5 ≤ (93 / 100) * ε ^ 3 := by
        have hdiv_le1 : ε ^ 2 / (4 / 1000) ^ 2 ≤ 1 := (div_le_one (by norm_num)).mpr hε2
        calc
          ((93 / 100) / (4 / 1000) ^ 2) * ε ^ 5
            = (93 / 100) * ε ^ 3 * (ε ^ 2 / (4 / 1000) ^ 2) := by ring
          _ ≤ (93 / 100) * ε ^ 3 * 1 := mul_le_mul_of_nonneg_left hdiv_le1 (by positivity)
          _ = (93 / 100) * ε ^ 3 := mul_one _
      exact h3.trans h53
    have hW3 := trap_W3_ge θ
    have habs_l := (abs_le.mp h52).1
    nlinarith [pow_pos hε_pos 3]
  refine ⟨L, hg, hL, hL_le1, hL_le2, hw_ge, ?_⟩
  rintro ⟨θ, q, c, hon⟩
  have hw0 : cexTrapezoidTable.wobbleAC (cexTrapezoidTerrain ε) hg hL θ = 0 :=
    (cexTrapezoidTable.four_feet_iff_wobbleAC_eq_zero hg hL θ).1.mp ⟨q, c, hon⟩
  have hpos : 0 < (1 / 2 : ℝ) * ε ^ 3 := by positivity
  linarith [hw_ge θ]

/-- A rigid table `T` is **balanced locally** on a terrain `g` at a 3D rigid placement `(R, c)`
(`R ∈ SO(3)`, `c ∈ ℝ`, with the circumcentre placed at `(0, 0, c)` on the vertical axis,
Remark 5.9(g), `wobbly28.tex`, line 990) if all four rotated feet lie on the graph of `g`. -/
@[expose]
def RigidTable.IsLocallyBalancedAt (T : RigidTable) (g : ℂ → ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) : Prop :=
  R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
    ∀ E : TableLeg,
      let p := R.mulVec ![(T.foot E).re, (T.foot E).im, 0]
      p 2 + c = g ⟨p 0, p 1⟩

/-- **Remark 5.9(g)** (`wobbly28.tex`, line 990): for `0 < ε ≤ 4e-3`, `cexTrapezoidTable` cannot
be balanced locally on `cexTrapezoidTerrain ε` in any 3D rigid position `(R, c)` (upright,
upside down, or vertical). -/
theorem cexTrapezoidTable_not_locally_balanced {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 4 / 1000)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    ¬ cexTrapezoidTable.IsLocallyBalancedAt (cexTrapezoidTerrain ε) R c := by
  obtain ⟨L, hg, _hL, _, hL_le, _, hno_stab⟩ := theorem_5_7 hε_pos hε_le
  rintro ⟨hR, hground⟩
  -- Upright case `R 2 2 > 0`: `R = tiltRotation q * R_θ`, contradicting `¬ CanBeStabilized`
  have hupright : ∀ (R₀ : Matrix (Fin 3) (Fin 3) ℝ),
      R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ → 0 < R₀ 2 2 →
      (∀ E : TableLeg,
        let p := R₀.mulVec ![(cexTrapezoidTable.foot E).re, (cexTrapezoidTable.foot E).im, 0]
        p 2 + c = cexTrapezoidTerrain ε ⟨p 0, p 1⟩) → False := by
    intro R₀ hR₀ h22 hg₀
    obtain ⟨⟨⟨q, hq⟩, φ⟩, hdecomp, _⟩ := existsUnique_SO3_decomp hR₀ h22
    set zφ : ℂ := (AddCircle.toCircle φ : ℂ)
    have hzφ_norm : ‖zφ‖ = 1 := by simp [zφ]
    set θ : ℝ := Complex.arg zφ
    have hrot_eq : rot θ = zφ := by
      have h := Complex.norm_mul_exp_arg_mul_I zφ
      rwa [hzφ_norm, Complex.ofReal_one, one_mul] at h
    apply hno_stab
    refine ⟨θ, q, c, hq, fun E ↦ ?_⟩
    have hE := hg₀ E
    dsimp only at hE
    set u : ℂ := rot θ * cexTrapezoidTable.foot E
    have hp_eq : R₀.mulVec ![(cexTrapezoidTable.foot E).re, (cexTrapezoidTable.foot E).im, 0] =
        ![(footHoriz u q).re, (footHoriz u q).im, inner ℝ u q] := by
      rw [hdecomp, ← Matrix.mulVec_mulVec]
      have hstep1 : (Matrix.of ![
          ![zφ.re, -zφ.im, 0], ![zφ.im, zφ.re, 0], ![0, 0, 1]]).mulVec
          ![(cexTrapezoidTable.foot E).re, (cexTrapezoidTable.foot E).im, 0] =
          ![u.re, u.im, 0] := by
        ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, u, hrot_eq] <;> ring
      rw [hstep1]
      ext i
      fin_cases i <;>
        simp [tiltRotation_eq, footHoriz_eq, tiltShift_eq, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] <;>
        ring
    have h0 : (R₀.mulVec ![(cexTrapezoidTable.foot E).re, (cexTrapezoidTable.foot E).im, 0]) 0 =
        (footHoriz u q).re := by rw [hp_eq]; rfl
    have h1 : (R₀.mulVec ![(cexTrapezoidTable.foot E).re, (cexTrapezoidTable.foot E).im, 0]) 1 =
        (footHoriz u q).im := by rw [hp_eq]; rfl
    have h2 : (R₀.mulVec ![(cexTrapezoidTable.foot E).re, (cexTrapezoidTable.foot E).im, 0]) 2 =
        inner ℝ u q := by rw [hp_eq]; rfl
    have hpair : (⟨(R₀.mulVec ![(cexTrapezoidTable.foot E).re,
        (cexTrapezoidTable.foot E).im, 0]) 0,
        (R₀.mulVec ![(cexTrapezoidTable.foot E).re,
          (cexTrapezoidTable.foot E).im, 0]) 1⟩ : ℂ) = footHoriz u q := by
      apply Complex.ext <;> simp [h0, h1]
    rw [hpair, h2] at hE
    simpa [footHeight_eq, u, add_comm] using hE
  -- Split into upright (`R 2 2 > 0`), upside down (`R 2 2 < 0`), and vertical (`R 2 2 = 0`)
  rcases lt_trichotomy (0 : ℝ) (R 2 2) with hpos | hzero | hneg
  · exact hupright R hR hpos hground
  · -- Vertical position (`R 2 2 = 0`)
    have hR_orth : R * Rᵀ = 1 ∧ Rᵀ * R = 1 := by
      have hm := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
      exact ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hm,
        (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hm⟩
    let w : ℂ := ⟨R 2 0, R 2 1⟩
    have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h := congrFun (congrFun hR_orth.1 2) 2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.one_apply_eq, ← hzero] at h
      simp only [w]; linarith
    have hlip_feet : ∀ E₁ E₂ : TableLeg,
        |inner ℝ w (cexTrapezoidTable.foot E₁ - cexTrapezoidTable.foot E₂)| ≤
          (L : ℝ) * ‖cexTrapezoidTable.foot E₁ - cexTrapezoidTable.foot E₂‖ := by
      intro E₁ E₂
      set v₁ : Fin 3 → ℝ :=
        ![(cexTrapezoidTable.foot E₁).re, (cexTrapezoidTable.foot E₁).im, 0]
      set v₂ : Fin 3 → ℝ :=
        ![(cexTrapezoidTable.foot E₂).re, (cexTrapezoidTable.foot E₂).im, 0]
      set p₁ := R.mulVec v₁
      set p₂ := R.mulVec v₂
      have hp_height : ∀ (E : TableLeg),
          (R.mulVec ![(cexTrapezoidTable.foot E).re, (cexTrapezoidTable.foot E).im, 0]) 2 =
            inner ℝ w (cexTrapezoidTable.foot E) := fun E ↦ by
        rw [complex_inner_eq]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, w]
      have hheight_diff : inner ℝ w (cexTrapezoidTable.foot E₁ - cexTrapezoidTable.foot E₂) =
          cexTrapezoidTerrain ε ⟨p₁ 0, p₁ 1⟩ -
          cexTrapezoidTerrain ε ⟨p₂ 0, p₂ 1⟩ := by
        rw [inner_sub_right, ← hp_height E₁, ← hp_height E₂]
        have h1 := hground E₁; have h2 := hground E₂
        dsimp only at h1 h2
        linarith
      have hdist_le : ‖(⟨p₁ 0, p₁ 1⟩ : ℂ) - ⟨p₂ 0, p₂ 1⟩‖ ≤
          ‖cexTrapezoidTable.foot E₁ - cexTrapezoidTable.foot E₂‖ := by
        have hpres : (p₁ 0 - p₂ 0) ^ 2 + (p₁ 1 - p₂ 1) ^ 2 + (p₁ 2 - p₂ 2) ^ 2 =
            (v₁ 0 - v₂ 0) ^ 2 + (v₁ 1 - v₂ 1) ^ 2 + (v₁ 2 - v₂ 2) ^ 2 := by
          set d : Fin 3 → ℝ := v₁ - v₂
          have hRd : R.mulVec d = p₁ - p₂ := by simp [d, p₁, p₂, Matrix.mulVec_sub]
          have hdot : dotProduct (R.mulVec d) (R.mulVec d) = dotProduct d d := by
            calc
              dotProduct (R.mulVec d) (R.mulVec d)
                = dotProduct ((R.mulVec d) ᵥ* R) d := Matrix.dotProduct_mulVec _ _ _
              _ = dotProduct (Rᵀ.mulVec (R.mulVec d)) d := by rw [Matrix.mulVec_transpose]
              _ = dotProduct ((Rᵀ * R).mulVec d) d := by rw [Matrix.mulVec_mulVec]
              _ = dotProduct d d := by rw [hR_orth.2, Matrix.one_mulVec]
          rw [hRd] at hdot
          simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, d] at hdot
          linarith
        have hsq1 : ‖(⟨p₁ 0, p₁ 1⟩ : ℂ) - ⟨p₂ 0, p₂ 1⟩‖ ^ 2 =
            (p₁ 0 - p₂ 0) ^ 2 + (p₁ 1 - p₂ 1) ^ 2 := by
          rw [complex_norm_sq_eq]; simp
        have hsq2 : ‖cexTrapezoidTable.foot E₁ - cexTrapezoidTable.foot E₂‖ ^ 2 =
            (v₁ 0 - v₂ 0) ^ 2 + (v₁ 1 - v₂ 1) ^ 2 := by
          rw [complex_norm_sq_eq]; simp [v₁, v₂]
        have hv2 : v₁ 2 - v₂ 2 = 0 := by simp [v₁, v₂]
        nlinarith [sq_nonneg (p₁ 2 - p₂ 2),
          norm_nonneg ((⟨p₁ 0, p₁ 1⟩ : ℂ) - ⟨p₂ 0, p₂ 1⟩),
          norm_nonneg (cexTrapezoidTable.foot E₁ - cexTrapezoidTable.foot E₂)]
      rw [hheight_diff]
      have hlip := hg.dist_le_mul ⟨p₁ 0, p₁ 1⟩ ⟨p₂ 0, p₂ 1⟩
      rw [Real.dist_eq, Complex.dist_eq] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left hdist_le (NNReal.coe_nonneg L))
    -- Apply to `(A, B)`: `|w.im| ≤ L`
    have hAB : cexTrapezoidTable.foot .A - cexTrapezoidTable.foot .B = ⟨0, 8 / 5⟩ := by
      apply Complex.ext
      · simp only [cexTrapezoidTable, isoTrapezoidTable_foot_A, isoTrapezoidTable_foot_B,
          one_smul, Complex.sub_re, rot_re, Real.cos_neg, sub_self]
      · simp only [cexTrapezoidTable, isoTrapezoidTable_foot_A, isoTrapezoidTable_foot_B,
          one_smul, Complex.sub_im, rot_im, Real.sin_neg, sin_trapAlpha]
        norm_num
    have hw_im : |w.im| ≤ (L : ℝ) := by
      have h := hlip_feet .A .B
      rw [hAB, complex_inner_eq] at h
      have hn : ‖(⟨0, 8 / 5⟩ : ℂ)‖ = 8 / 5 := by
        have hsq : ‖(⟨0, 8 / 5⟩ : ℂ)‖ ^ 2 = (8 / 5) ^ 2 := by
          rw [complex_norm_sq_eq]; norm_num
        nlinarith [norm_nonneg (⟨0, 8 / 5⟩ : ℂ)]
      rw [hn] at h
      simp only [mul_zero, zero_add, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 5)] at h
      linarith
    -- Apply to `(A, D)`: `|w.re| ≤ 1.53 * L`
    have hAD : cexTrapezoidTable.foot .A - cexTrapezoidTable.foot .D =
        ⟨3 / 5 - (Real.sqrt 23 - 3) / 10, 4 / 5 - Real.sin trapBeta⟩ := by
      apply Complex.ext <;>
        simp [cexTrapezoidTable, isoTrapezoidTable_foot_A, isoTrapezoidTable_foot_D, rot_eq,
          cos_trapAlpha, sin_trapAlpha, cos_trapBeta]
    have hw_re : |w.re| ≤ (153 / 100) * (L : ℝ) := by
      have h := hlip_feet .A .D
      rw [hAD, complex_inner_eq] at h
      obtain ⟨hcb_lo, hcb_hi⟩ := trapCosBeta_bounds
      obtain ⟨hsb_lo, hsb_hi⟩ := sin_trapBeta_bounds
      have hn_le :
          ‖(⟨3 / 5 - (Real.sqrt 23 - 3) / 10, 4 / 5 - Real.sin trapBeta⟩ : ℂ)‖ ≤
          4589 / 10000 := by
        have hsq :
            ‖(⟨3 / 5 - (Real.sqrt 23 - 3) / 10, 4 / 5 - Real.sin trapBeta⟩ : ℂ)‖ ^ 2 ≤
            (4589 / 10000) ^ 2 := by
          rw [complex_norm_sq_eq]; simp only; nlinarith
        nlinarith [norm_nonneg (⟨3 / 5 - (Real.sqrt 23 - 3) / 10,
          4 / 5 - Real.sin trapBeta⟩ : ℂ)]
      have h1 : |w.re * (3 / 5 - (Real.sqrt 23 - 3) / 10) +
          w.im * (4 / 5 - Real.sin trapBeta)| ≤ (L : ℝ) * (4589 / 10000) :=
        h.trans (mul_le_mul_of_nonneg_left hn_le (NNReal.coe_nonneg L))
      have h2 : |w.re| * (3 / 5 - (Real.sqrt 23 - 3) / 10) ≤
          (L : ℝ) * (4589 / 10000) + |w.im| * (Real.sin trapBeta - 4 / 5) := by
        have htri := abs_sub_abs_le_abs_add (w.re * (3 / 5 - (Real.sqrt 23 - 3) / 10))
          (w.im * (4 / 5 - Real.sin trapBeta))
        rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 3 / 5 - (Real.sqrt 23 - 3) / 10),
          abs_of_neg (by linarith : 4 / 5 - Real.sin trapBeta < 0)] at htri
        linarith
      have h3 : |w.im| * (Real.sin trapBeta - 4 / 5) ≤ (L : ℝ) * (1838 / 10000) := by
        nlinarith [abs_nonneg w.im, NNReal.coe_nonneg L]
      nlinarith [abs_nonneg w.re, NNReal.coe_nonneg L]
    -- Contradict `w.re² + w.im² = 1` using `L ≤ 0.0401`
    have hre_sq : w.re ^ 2 ≤ ((153 / 100) * (401 / 10000)) ^ 2 := by
      rw [← sq_abs]
      have : |w.re| ≤ (153 / 100) * (401 / 10000) := hw_re.trans (by linarith)
      nlinarith [abs_nonneg w.re]
    have him_sq : w.im ^ 2 ≤ (401 / 10000) ^ 2 := by
      rw [← sq_abs]
      have : |w.im| ≤ 401 / 10000 := hw_im.trans hL_le
      nlinarith [abs_nonneg w.im]
    linarith
  · -- Upside-down position (`R 2 2 < 0`): conjugate by `J = diag(1, -1, -1) ∈ SO(3)`
    let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 : ℝ), -1, -1]
    have hJ_mem : J ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_orthogonalGroup_iff]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [J, Matrix.mul_apply, Matrix.diagonal]
      · simp [J, Matrix.det_diagonal, Fin.prod_univ_three]
    have hRJ : R * J ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      Submonoid.mul_mem _ hR hJ_mem
    have hRJ22 : 0 < (R * J) 2 2 := by
      have heq : (R * J) 2 2 = -R 2 2 := by
        simp [J, Matrix.mul_apply, Matrix.diagonal]
      linarith
    refine hupright (R * J) hRJ hRJ22 fun E ↦ ?_
    have hswap : ∀ E : TableLeg,
        ∃ E' : TableLeg, J.mulVec ![(cexTrapezoidTable.foot E).re,
          (cexTrapezoidTable.foot E).im, 0] =
          ![(cexTrapezoidTable.foot E').re, (cexTrapezoidTable.foot E').im, 0] := by
      intro E
      cases E
      · refine ⟨.B, ?_⟩
        ext i; fin_cases i <;>
          simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cexTrapezoidTable,
            isoTrapezoidTable_foot_A, isoTrapezoidTable_foot_B, rot_re, rot_im]
      · refine ⟨.A, ?_⟩
        ext i; fin_cases i <;>
          simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cexTrapezoidTable,
            isoTrapezoidTable_foot_A, isoTrapezoidTable_foot_B, rot_re, rot_im]
      · refine ⟨.D, ?_⟩
        ext i; fin_cases i <;>
          simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cexTrapezoidTable,
            isoTrapezoidTable_foot_C, isoTrapezoidTable_foot_D, rot_re, rot_im]
      · refine ⟨.C, ?_⟩
        ext i; fin_cases i <;>
          simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cexTrapezoidTable,
            isoTrapezoidTable_foot_C, isoTrapezoidTable_foot_D, rot_re, rot_im]
    obtain ⟨E', hE'⟩ := hswap E
    dsimp only
    rw [← Matrix.mulVec_mulVec, hE']
    exact hground E'

end Papers.arxiv_2004_09260
