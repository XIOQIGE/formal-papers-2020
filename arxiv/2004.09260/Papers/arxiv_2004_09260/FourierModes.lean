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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2004_09260.RigidCoordinates

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Degenerate Fourier Modes and Table Classification (`arXiv:2004.09260v3`)

This module formalizes Section 5.3 (Lemma 5.3(a)–(e) and polynomial-remainder tools for (f),
`wobbly28.tex`, lines 805–855) of Antoine
Gournay, *Balancing non-rectangular tables* (`arXiv:2004.09260v3`):

1. **Fourier mode multipliers**: `RigidTable.modeMultiplier T k = -∑_E c_E e_E^k` and the set of
   degenerate modes `RigidTable.degenerateModes T = {k ∈ ℤ | m(k) = 0}`.
2. **Lemma 5.3(a)–(d)**: symmetry `0, ±1 ∈ 𝒦`, `𝒦 = -𝒦`; odd modes for rectangles (`IsRectangle`)
   and `m(4) ≠ 0` unless `IsSquare`; explicit trigonometric and Chebyshev (`Polynomial.Chebyshev.U`)
   characterization for isosceles trapezoids (`isoTrapezoidTable`), including
   `4 ∈ 𝒦 ↔ cos² α + cos α cos β + cos² β = 1/2`; and `𝒦_n ⊆ 𝒦` for rational tables (`IsRational`).
3. **Lemma 5.3(e)**: non-vanishing `m(2) ≠ 0`, linear-dependence and polynomial-remainder
   characterization of `k ∈ 𝒦`, exact formulas `α₁ = m(k+1) / m(2)`, `α₂ = m(k-1) / conj(m(2))`,
   and the orthogonality relation `Re(m(2) m(k-1) conj(m(k+1))) = 0`.
4. **Polynomial remainders and duality**: `footPoly`, `mem_degenerateModes_iff_modByMonic`,
   and `star_symS_eq` (the classification of `3, 4, 5 ∈ 𝒦` is in `DegenerateModeClassification`).

## Main declarations

* `Papers.arxiv_2004_09260.RigidTable.modeMultiplier`,
  `Papers.arxiv_2004_09260.RigidTable.degenerateModes`
* `Papers.arxiv_2004_09260.RigidTable.IsRectangle`, `Papers.arxiv_2004_09260.RigidTable.IsSquare`,
  `Papers.arxiv_2004_09260.RigidTable.IsIsoscelesTrapezoid`,
  `Papers.arxiv_2004_09260.RigidTable.IsRational`
* `Papers.arxiv_2004_09260.isoTrapezoidTable`, `Papers.arxiv_2004_09260.hexagonalRigidTable`
* `Papers.arxiv_2004_09260.RigidTable.modeMultiplier_two_ne_zero`,
  `Papers.arxiv_2004_09260.RigidTable.mem_degenerateModes_iff_linear_comb`,
  `Papers.arxiv_2004_09260.RigidTable.mem_degenerateModes_iff_modByMonic` (Lemma 5.3(e))
-/

public section

namespace Papers.arxiv_2004_09260

/-! ### 1. Fourier Mode Multipliers and Lemma 5.3(a) -/

/-- Fourier mode multiplier `m(k) = -∑_E c_E e_E^k` (`§1.1`, Remark 4.12, `§5.3`). -/
@[expose]
noncomputable def RigidTable.modeMultiplier (T : RigidTable) (k : ℤ) : ℂ :=
  -∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ k

/-- The set `𝒦 = {k ∈ ℤ | m(k) = 0}` of degenerate Fourier modes of `T` (`§5.3`, line 809). -/
@[expose]
def RigidTable.degenerateModes (T : RigidTable) : Set ℤ :=
  {k : ℤ | T.modeMultiplier k = 0}

theorem RigidTable.unitFoot_ne_zero (T : RigidTable) (E : TableLeg) : T.unitFoot E ≠ 0 := by
  intro h; have h1 := T.norm_unitFoot E; simp [h] at h1

theorem RigidTable.inv_unitFoot_eq_star (T : RigidTable) (E : TableLeg) :
    (T.unitFoot E)⁻¹ = star (T.unitFoot E) := by
  have h1 : T.unitFoot E * star (T.unitFoot E) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, T.norm_unitFoot, one_pow,
      Complex.ofReal_one]
  exact inv_eq_of_mul_eq_one_right h1

/-- Conjugate symmetry `m(-k) = conj(m(k))` (`§5.3`). -/
theorem RigidTable.modeMultiplier_neg (T : RigidTable) (k : ℤ) :
    T.modeMultiplier (-k) = star (T.modeMultiplier k) := by
  rw [RigidTable.modeMultiplier, RigidTable.modeMultiplier, star_neg, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, zpow_neg, ← inv_zpow,
    T.inv_unitFoot_eq_star, map_zpow₀, Complex.star_def, mul_comm]

/-- Lemma 5.3(a): `0, 1, -1 ∈ 𝒦`, and `𝒦 = -𝒦`. -/
theorem RigidTable.zero_mem_degenerateModes (T : RigidTable) : (0 : ℤ) ∈ T.degenerateModes := by
  simp only [RigidTable.degenerateModes, Set.mem_ofPred_eq, RigidTable.modeMultiplier, zpow_zero,
    mul_one, ← Complex.ofReal_sum, T.sum_cWeight, Complex.ofReal_zero, neg_zero]

theorem RigidTable.one_mem_degenerateModes (T : RigidTable) : (1 : ℤ) ∈ T.degenerateModes := by
  simp only [RigidTable.degenerateModes, Set.mem_ofPred_eq, RigidTable.modeMultiplier, zpow_one,
    T.sum_cWeight_mul_unitFoot, neg_zero]

theorem RigidTable.neg_mem_degenerateModes_iff (T : RigidTable) (k : ℤ) :
    -k ∈ T.degenerateModes ↔ k ∈ T.degenerateModes := by
  simp only [RigidTable.degenerateModes, Set.mem_ofPred_eq, T.modeMultiplier_neg, star_eq_zero]

theorem RigidTable.neg_one_mem_degenerateModes (T : RigidTable) : (-1 : ℤ) ∈ T.degenerateModes :=
  (T.neg_mem_degenerateModes_iff 1).mpr T.one_mem_degenerateModes

theorem RigidTable.sum_cWeight_mul_unitFoot_zpow (T : RigidTable) (k : ℤ) :
    ∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ k = -T.modeMultiplier k := by
  simp [RigidTable.modeMultiplier]

/-! ### 2. Rectangles, Isosceles Trapezoids, Rational Tables, and Lemma 5.3(b)–(d) -/

/-- A cyclic table `T` is a rectangle if both diagonals are diameters
(`a_C = -a_A`, `a_D = -a_B`). -/
@[expose]
def RigidTable.IsRectangle (T : RigidTable) : Prop :=
  T.foot .C = -T.foot .A ∧ T.foot .D = -T.foot .B

/-- A cyclic table `T` is a square if it is a rectangle with perpendicular diagonals. -/
@[expose]
def RigidTable.IsSquare (T : RigidTable) : Prop :=
  T.IsRectangle ∧ inner ℝ (T.foot .A) (T.foot .B) = 0

theorem RigidTable.IsRectangle.unitFoot_C_D {T : RigidTable} (hR : T.IsRectangle) :
    T.unitFoot .C = -T.unitFoot .A ∧ T.unitFoot .D = -T.unitFoot .B := by
  simp [RigidTable.unitFoot_eq, hR.1, hR.2]

theorem RigidTable.IsRectangle.tau_mu_eq_half {T : RigidTable} (hR : T.IsRectangle) :
    T.τ = 1 / 2 ∧ T.μ = 1 / 2 := by
  have h1 : (2 * T.τ - 1) • T.foot .A = (2 * T.μ - 1) • T.foot .B := by
    have h := T.diag_inter
    rw [hR.1, hR.2] at h
    calc
      (2 * T.τ - 1) • T.foot .A = T.τ • T.foot .A + (1 - T.τ) • (-T.foot .A) := by module
      _ = T.μ • T.foot .B + (1 - T.μ) • (-T.foot .B) := h
      _ = (2 * T.μ - 1) • T.foot .B := by module
  have hcross : (star (T.foot .A) * T.foot .B).im ≠ 0 := by
    have h := T.diag_cross_ne_zero
    rw [hR.1, hR.2, sub_neg_eq_add, sub_neg_eq_add] at h
    have heq : star (T.foot .A + T.foot .A) * (T.foot .B + T.foot .B) =
        (4 : ℂ) * (star (T.foot .A) * T.foot .B) := by
      simp only [star_add]; ring
    rw [heq] at h
    intro h0; apply h
    rw [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, h0]; ring
  have htau : 2 * T.τ - 1 = 0 := by
    have hmul : (star (T.foot .B) * ((2 * T.τ - 1) • T.foot .A)).im = 0 := by
      rw [h1, Complex.real_smul, show star (T.foot .B) * ((2 * T.μ - 1 : ℝ) * T.foot .B) =
        ((2 * T.μ - 1 : ℝ) : ℂ) * (star (T.foot .B) * T.foot .B) by ring,
        Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj]
      simp
    have hmul' : (2 * T.τ - 1) * (star (T.foot .B) * T.foot .A).im = 0 := by
      simpa [Complex.real_smul, mul_left_comm] using hmul
    have hcross' : (star (T.foot .B) * T.foot .A).im ≠ 0 := by
      have : (star (T.foot .B) * T.foot .A).im = -(star (T.foot .A) * T.foot .B).im := by
        simp; ring
      rw [this]; exact neg_ne_zero.mpr hcross
    exact (mul_eq_zero.mp hmul').resolve_right hcross'
  have hmu : 2 * T.μ - 1 = 0 := by
    rw [htau, zero_smul] at h1
    have hB : T.foot .B ≠ 0 := by
      intro h0; have := T.norm_foot .B; rw [h0, norm_zero] at this; linarith [T.radius_pos]
    exact (smul_eq_zero.mp h1.symm).resolve_right hB
  exact ⟨by linarith, by linarith⟩

/-- Lemma 5.3(b): for a rectangle, every odd integer is a degenerate mode, and
`m(k) = (1/2)(1 + (-1)^k)(e_B^k - e_A^k)`. Moreover `m(4) ≠ 0` unless the rectangle is a square. -/
theorem RigidTable.IsRectangle.modeMultiplier_eq {T : RigidTable} (hR : T.IsRectangle) (k : ℤ) :
    T.modeMultiplier k = ((1 + (-1 : ℂ) ^ k) / 2) * (T.unitFoot .B ^ k - T.unitFoot .A ^ k) := by
  obtain ⟨hτ, hμ⟩ := hR.tau_mu_eq_half
  obtain ⟨hC, hD⟩ := hR.unitFoot_C_D
  have hneg : ∀ (z : ℂ), (-z) ^ k = (-1 : ℂ) ^ k * z ^ k := fun z ↦ by
    rw [show -z = (-1 : ℂ) * z by ring, mul_zpow]
  have huniv : (Finset.univ : Finset TableLeg) = {.A, .B, .C, .D} := rfl
  rw [RigidTable.modeMultiplier, huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, RigidTable.cWeight_A, RigidTable.cWeight_B,
    RigidTable.cWeight_C, RigidTable.cWeight_D, hτ, hμ, hC, hD]
  rw [hneg (T.unitFoot .A), hneg (T.unitFoot .B)]
  push_cast
  ring

theorem RigidTable.IsRectangle.odd_mem_degenerateModes {T : RigidTable} (hR : T.IsRectangle)
    {k : ℤ} (hk : Odd k) : k ∈ T.degenerateModes := by
  rw [RigidTable.degenerateModes, Set.mem_ofPred_eq, hR.modeMultiplier_eq]
  rcases hk with ⟨m, rfl⟩
  have hm : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul, zpow_two]
    norm_num
  rw [hm]
  ring

theorem RigidTable.IsRectangle.modeMultiplier_four_eq_zero_iff {T : RigidTable}
    (hR : T.IsRectangle) :
    T.modeMultiplier 4 = 0 ↔ T.IsSquare := by
  rw [hR.modeMultiplier_eq]
  have h1 : (1 + (-1 : ℂ) ^ (4 : ℤ)) / 2 = 1 := by norm_num
  rw [h1, one_mul, sub_eq_zero]
  have he4 : T.unitFoot .B ^ (4 : ℤ) = T.unitFoot .A ^ (4 : ℤ) ↔
      (T.unitFoot .B / T.unitFoot .A) ^ 4 = 1 := by
    have hA : T.unitFoot .A ≠ 0 := T.unitFoot_ne_zero .A
    norm_cast
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 4 hA)]
  rw [he4]
  set w : ℂ := T.unitFoot .B / T.unitFoot .A
  have hw_norm : ‖w‖ = 1 := by simp [w]
  have hw_ne_one : w ≠ 1 := by
    intro h1
    have hBA : T.unitFoot .B = T.unitFoot .A := (div_eq_one_iff_eq (T.unitFoot_ne_zero .A)).mp h1
    have hf : T.foot .B = T.foot .A := by
      rw [T.foot_eq_radius_smul_unitFoot .B, T.foot_eq_radius_smul_unitFoot .A, hBA]
    exact T.foot_injective.ne (by decide) hf
  have hw_ne_neg_one : w ≠ -1 := by
    intro hm1
    have hBC : T.unitFoot .B = T.unitFoot .C := by
      rw [hR.unitFoot_C_D.1]
      have := (div_eq_iff (T.unitFoot_ne_zero .A)).mp hm1
      linear_combination this
    have hf : T.foot .B = T.foot .C := by
      rw [T.foot_eq_radius_smul_unitFoot .B, T.foot_eq_radius_smul_unitFoot .C, hBC]
    exact T.foot_injective.ne (by decide) hf
  have hw_re : w.re = inner ℝ (T.unitFoot .A) (T.unitFoot .B) := by
    have hdiv : w = star (T.unitFoot .A) * T.unitFoot .B := by
      rw [show w = T.unitFoot .B * (T.unitFoot .A)⁻¹ from div_eq_mul_inv _ _,
        T.inv_unitFoot_eq_star, mul_comm]
    rw [hdiv, ← complex_inner_eq_re_star_mul]
  have hinner_scale : inner ℝ (T.foot .A) (T.foot .B) =
      T.radius ^ 2 * inner ℝ (T.unitFoot .A) (T.unitFoot .B) := by
    rw [T.foot_eq_radius_smul_unitFoot .A, T.foot_eq_radius_smul_unitFoot .B,
      real_inner_smul_left, real_inner_smul_right]
    ring
  constructor
  · intro hw4
    have hfac : (w - 1) * (w + 1) * (w ^ 2 + 1) = 0 := by linear_combination hw4
    have hw2 : w ^ 2 + 1 = 0 := by
      have h12 : (w - 1) * (w + 1) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hw_ne_one)
          (by intro h; apply hw_ne_neg_one; linear_combination h)
      exact (mul_eq_zero.mp hfac).resolve_left h12
    have hre0 : w.re = 0 := by
      have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
        rw [← complex_norm_sq_eq, hw_norm, one_pow]
      have hre2 : (w ^ 2 + 1).re = 0 := by rw [hw2]; simp
      simp only [Complex.add_re, sq, Complex.mul_re, Complex.one_re] at hre2
      nlinarith
    refine ⟨hR, ?_⟩
    rw [hinner_scale, ← hw_re, hre0, mul_zero]
  · rintro ⟨_, hperp⟩
    rw [hinner_scale] at hperp
    have hre0 : w.re = 0 := by
      rw [hw_re]
      exact (mul_eq_zero.mp hperp).resolve_left (pow_ne_zero 2 T.radius_pos.ne')
    have him2 : w.im ^ 2 = 1 := by
      have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
        rw [← complex_norm_sq_eq, hw_norm, one_pow]
      nlinarith
    have hw2 : w ^ 2 = -1 := by
      apply Complex.ext
      · simp [sq, hre0]; linarith
      · simp [sq, hre0]
    calc
      w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hw2]
      _ = 1 := by norm_num

/-- A cyclic table `T` is an isosceles trapezoid (including rectangles) if its four unit feet
are invariant under a reflection `z ↦ ω * star z` (`‖ω‖ = 1`) pairing adjacent sides. -/
@[expose]
def RigidTable.IsIsoscelesTrapezoid (T : RigidTable) : Prop :=
  ∃ ω : ℂ, ‖ω‖ = 1 ∧
    ((T.unitFoot .B = ω * star (T.unitFoot .A) ∧ T.unitFoot .D = ω * star (T.unitFoot .C)) ∨
     (T.unitFoot .D = ω * star (T.unitFoot .A) ∧ T.unitFoot .C = ω * star (T.unitFoot .B)))

theorem RigidTable.IsRectangle.isIsoscelesTrapezoid {T : RigidTable} (hR : T.IsRectangle) :
    T.IsIsoscelesTrapezoid := by
  refine ⟨T.unitFoot .A * T.unitFoot .B, by simp, Or.inl ⟨?_, ?_⟩⟩
  · have hA : T.unitFoot .A * star (T.unitFoot .A) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, T.norm_unitFoot, one_pow,
        Complex.ofReal_one]
    calc
      T.unitFoot .B = (T.unitFoot .A * star (T.unitFoot .A)) * T.unitFoot .B := by rw [hA, one_mul]
      _ = T.unitFoot .A * T.unitFoot .B * star (T.unitFoot .A) := by ring
  · rw [hR.unitFoot_C_D.1, hR.unitFoot_C_D.2, star_neg]
    have hA : T.unitFoot .A * star (T.unitFoot .A) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, T.norm_unitFoot, one_pow,
        Complex.ofReal_one]
    calc
      -T.unitFoot .B = -((T.unitFoot .A * star (T.unitFoot .A)) * T.unitFoot .B) := by
          rw [hA, one_mul]
      _ = T.unitFoot .A * T.unitFoot .B * -star (T.unitFoot .A) := by ring

/-- Every isosceles trapezoid (or rectangle) has equal diagonals. -/
theorem RigidTable.IsIsoscelesTrapezoid.diag_eq {T : RigidTable} (hT : T.IsIsoscelesTrapezoid) :
    T.diag1 = T.diag2 := by
  have hd1 : T.diag1 = T.radius * ‖T.unitFoot .A - T.unitFoot .C‖ := by
    rw [RigidTable.diag1_eq, T.foot_eq_radius_smul_unitFoot .A, T.foot_eq_radius_smul_unitFoot .C,
      ← smul_sub, norm_smul, Real.norm_of_nonneg T.radius_pos.le]
  have hd2 : T.diag2 = T.radius * ‖T.unitFoot .B - T.unitFoot .D‖ := by
    rw [RigidTable.diag2_eq, T.foot_eq_radius_smul_unitFoot .B, T.foot_eq_radius_smul_unitFoot .D,
      ← smul_sub, norm_smul, Real.norm_of_nonneg T.radius_pos.le]
  rw [hd1, hd2]
  congr 1
  rcases hT with ⟨ω, hω, ⟨hB, hD⟩ | ⟨hD, hC⟩⟩
  · rw [hB, hD, ← mul_sub, norm_mul, hω, one_mul, ← star_sub, Complex.star_def, Complex.norm_conj]
  · rw [hD, hC]
    have hstar : ω * star (T.unitFoot .A) - T.unitFoot .B =
        ω * star (T.unitFoot .A - ω * star (T.unitFoot .B)) := by
      have hω2 : ω * star ω = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow,
          Complex.ofReal_one]
      simp only [star_sub, star_mul', star_star]
      linear_combination T.unitFoot .B * hω2
    rw [norm_sub_rev (T.unitFoot .B), hstar, norm_mul, hω, one_mul, Complex.star_def,
      Complex.norm_conj]

/-- Concrete symmetric isosceles trapezoid with radius `r > 0` and feet at angles
`θ_A = α`, `θ_B = -α`, `θ_C = -β`, `θ_D = β` (`0 < α < β < π`, Lemma 5.3(c)). -/
@[expose]
noncomputable def isoTrapezoidTable (r α β : ℝ) (hr : 0 < r) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < Real.pi) : RigidTable where
  radius := r
  radius_pos := hr
  foot
    | .A => r • rot α
    | .B => r • rot (-α)
    | .C => r • rot (-β)
    | .D => r • rot β
  norm_foot E := by
    cases E <;> simp [abs_of_pos hr]
  foot_injective := by
    have hcos_lt : Real.cos β < Real.cos α :=
      Real.strictAntiOn_cos ⟨hα.le, hαβ.le.trans hβ.le⟩ ⟨hα.le.trans hαβ.le, hβ.le⟩ hαβ
    have hsin_α : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (hαβ.trans hβ)
    have hsin_β : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi (hα.trans hαβ) hβ
    intro E₁ E₂ h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    cases E₁ <;> cases E₂ <;>
      simp only [rot_eq, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg] at hre him <;>
      first | rfl | nlinarith
  τ := Real.sin β / (Real.sin α + Real.sin β)
  hτ := by
    have hsin_α : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (hαβ.trans hβ)
    have hsin_β : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi (hα.trans hαβ) hβ
    exact ⟨div_pos hsin_β (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  μ := Real.sin β / (Real.sin α + Real.sin β)
  hμ := by
    have hsin_α : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (hαβ.trans hβ)
    have hsin_β : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi (hα.trans hαβ) hβ
    exact ⟨div_pos hsin_β (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  diag_inter := by
    have hsin_α : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (hαβ.trans hβ)
    have hsin_β : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi (hα.trans hαβ) hβ
    have hden : Real.sin α + Real.sin β ≠ 0 := by linarith
    apply Complex.ext
    · simp only [rot_eq, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · simp only [rot_eq, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      field_simp [hden]
      ring

/-- Lemma 5.3(c) (formula for `m(k)`): for `isoTrapezoidTable`,
`m(k) = 2i (sin α sin(k β) - sin β sin(k α)) / (sin α + sin β)`. -/
theorem isoTrapezoidTable_modeMultiplier (r α β : ℝ) (hr : 0 < r) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < Real.pi) (k : ℤ) :
    (isoTrapezoidTable r α β hr hα hαβ hβ).modeMultiplier k =
      2 * Complex.I *
        ((Real.sin α * Real.sin (k * β) - Real.sin β * Real.sin (k * α)) /
          (Real.sin α + Real.sin β) : ℝ) := by
  have hsin_α : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (hαβ.trans hβ)
  have hsin_β : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi (hα.trans hαβ) hβ
  have hden : Real.sin α + Real.sin β ≠ 0 := by linarith
  have hunit : ∀ E : TableLeg, (isoTrapezoidTable r α β hr hα hαβ hβ).unitFoot E =
      match E with | .A => rot α | .B => rot (-α) | .C => rot (-β) | .D => rot β := by
    intro E
    rw [RigidTable.unitFoot_eq]
    cases E <;>
      · dsimp only [isoTrapezoidTable]
        rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hpow : ∀ x : ℝ, rot x ^ k = rot (k * x) := by
    intro x
    rw [rot_eq, rot_eq, ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  have hdiff : ∀ x : ℝ, rot x - rot (-x) = 2 * Complex.I * (Real.sin x : ℂ) := by
    intro x
    apply Complex.ext
    · simp only [rot_eq, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, sub_self,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    · simp only [rot_eq, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
        Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
  have huniv : (Finset.univ : Finset TableLeg) = {.A, .B, .C, .D} := rfl
  rw [RigidTable.modeMultiplier, huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, RigidTable.cWeight_A, RigidTable.cWeight_B,
    RigidTable.cWeight_C, RigidTable.cWeight_D, hunit, hpow]
  dsimp only [isoTrapezoidTable]
  have hneg_α : (k : ℝ) * -α = -(k * α) := by ring
  have hneg_β : (k : ℝ) * -β = -(k * β) := by ring
  rw [hneg_α, hneg_β]
  have h1m : 1 - Real.sin β / (Real.sin α + Real.sin β) =
      Real.sin α / (Real.sin α + Real.sin β) := by
    field_simp [hden]; ring
  rw [h1m]
  have hreorg :
      -((↑(Real.sin β / (Real.sin α + Real.sin β)) : ℂ) * rot (k * α) +
        ((-(↑(Real.sin β / (Real.sin α + Real.sin β)) : ℂ)) * rot (-(k * α)) +
        ((↑(Real.sin α / (Real.sin α + Real.sin β)) : ℂ) * rot (-(k * β)) +
        (-(↑(Real.sin α / (Real.sin α + Real.sin β)) : ℂ)) * rot (k * β)))) =
      (↑(Real.sin α / (Real.sin α + Real.sin β)) : ℂ) * (rot (k * β) - rot (-(k * β))) -
      (↑(Real.sin β / (Real.sin α + Real.sin β)) : ℂ) * (rot (k * α) - rot (-(k * α))) := by
    ring
  rw [Complex.ofReal_neg, Complex.ofReal_neg, hreorg, hdiff (k * β), hdiff (k * α)]
  push_cast
  field_simp [show (Real.sin α + Real.sin β : ℂ) ≠ 0 by exact_mod_cast hden]

/-- Lemma 5.3(c) (Chebyshev form): for `k ≥ 1`, `k ∈ 𝒦` iff `U_{k-1}(cos α) = U_{k-1}(cos β)`. -/
theorem isoTrapezoidTable_mem_degenerateModes_iff_chebyshev (r α β : ℝ) (hr : 0 < r)
    (hα : 0 < α) (hαβ : α < β) (hβ : β < Real.pi) (k : ℕ) :
    (k : ℤ) ∈ (isoTrapezoidTable r α β hr hα hαβ hβ).degenerateModes ↔
      (Polynomial.Chebyshev.U ℝ (k - 1 : ℤ)).eval (Real.cos α) =
        (Polynomial.Chebyshev.U ℝ (k - 1 : ℤ)).eval (Real.cos β) := by
  have hsin_α : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (hαβ.trans hβ)
  have hsin_β : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi (hα.trans hαβ) hβ
  have hden : Real.sin α + Real.sin β ≠ 0 := by linarith
  rw [RigidTable.degenerateModes, Set.mem_ofPred_eq,
    isoTrapezoidTable_modeMultiplier r α β hr hα hαβ hβ k]
  have hU : ∀ x : ℝ, (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos x) *
      Real.sin x = Real.sin ((k : ℝ) * x) := by
    intro x
    have h := Polynomial.Chebyshev.U_real_cos x ((k : ℤ) - 1)
    have hk1 : (((k : ℤ) - 1 : ℤ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
    rwa [hk1] at h
  constructor
  · intro hm
    have hnum : (Real.sin α * Real.sin ((k : ℝ) * β) - Real.sin β * Real.sin ((k : ℝ) * α)) /
        (Real.sin α + Real.sin β) = 0 := by
      have h0 : ((Real.sin α * Real.sin ((k : ℝ) * β) - Real.sin β * Real.sin ((k : ℝ) * α)) /
          (Real.sin α + Real.sin β) : ℂ) = 0 := by
        have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
        have hm' := (mul_eq_zero.mp hm).resolve_left h2I
        simpa using hm'
      exact_mod_cast h0
    have hsin_eq : Real.sin α * Real.sin ((k : ℝ) * β) = Real.sin β * Real.sin ((k : ℝ) * α) := by
      linarith [(div_eq_zero_iff.mp hnum).resolve_right hden]
    rw [← hU β, ← hU α] at hsin_eq
    have hprod : Real.sin α * Real.sin β ≠ 0 := mul_ne_zero hsin_α.ne' hsin_β.ne'
    have heq : (Real.sin α * Real.sin β) *
        (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos β) =
      (Real.sin α * Real.sin β) *
        (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos α) := by linarith
    exact (mul_left_cancel₀ hprod heq).symm
  · intro hUeq
    have hnum : Real.sin α * Real.sin ((k : ℝ) * β) - Real.sin β * Real.sin ((k : ℝ) * α) = 0 := by
      rw [← hU β, ← hU α, hUeq]; ring
    simp [hnum]

/-- Lemma 5.3(c) (`k = 4` algebraic equation):
`4 ∈ 𝒦 ↔ cos² α + cos α cos β + cos² β = 1/2`. -/
theorem isoTrapezoidTable_four_mem_degenerateModes_iff (r α β : ℝ) (hr : 0 < r)
    (hα : 0 < α) (hαβ : α < β) (hβ : β < Real.pi) :
    (4 : ℤ) ∈ (isoTrapezoidTable r α β hr hα hαβ hβ).degenerateModes ↔
      Real.cos α ^ 2 + Real.cos α * Real.cos β + Real.cos β ^ 2 = 1 / 2 := by
  have hcos_lt : Real.cos β < Real.cos α :=
    Real.strictAntiOn_cos ⟨hα.le, hαβ.le.trans hβ.le⟩ ⟨hα.le.trans hαβ.le, hβ.le⟩ hαβ
  have hU3 : ∀ x : ℝ, (Polynomial.Chebyshev.U ℝ 3).eval x = 8 * x ^ 3 - 4 * x := by
    intro x
    have h3 : Polynomial.Chebyshev.U ℝ 3 =
        2 * Polynomial.X * Polynomial.Chebyshev.U ℝ 2 - Polynomial.Chebyshev.U ℝ 1 := by
      simpa using Polynomial.Chebyshev.U_add_two ℝ 1
    rw [h3, Polynomial.Chebyshev.U_two, Polynomial.Chebyshev.U_one]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_one]
    ring
  have hiff := isoTrapezoidTable_mem_degenerateModes_iff_chebyshev r α β hr hα hαβ hβ 4
  norm_num at hiff
  rw [hiff, hU3, hU3]
  have hne : Real.cos α - Real.cos β ≠ 0 := sub_ne_zero.mpr hcos_lt.ne'
  constructor
  · intro heq
    have hfac : 8 * (Real.cos α - Real.cos β) *
        (Real.cos α ^ 2 + Real.cos α * Real.cos β + Real.cos β ^ 2 - 1 / 2) = 0 := by
      linarith
    have h0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) hne)
    linarith
  · intro heq
    linear_combination 8 * (Real.cos α - Real.cos β) * heq

/-- A cyclic table `T` is rational of denominator `n ≥ 4` if its unit feet lie at vertices of a
regular `n`-gon (`e_E^n = 1` for all `E`, up to a common rotation of the reference frame). -/
@[expose]
def RigidTable.IsRational (T : RigidTable) (n : ℕ) : Prop :=
  4 ≤ n ∧ ∃ idx : TableLeg → ZMod n,
    ∀ E : TableLeg, T.unitFoot E = rot (2 * Real.pi * ((idx E).val : ℝ) / (n : ℝ))

/-- Lemma 5.3(d): if `T` is rational of denominator `n ≥ 4`, then every `k ≡ 0, ±1 (mod n)` is a
degenerate mode. -/
theorem RigidTable.IsRational.mem_degenerateModes {T : RigidTable} {n : ℕ} (hRat : T.IsRational n)
    {k : ℤ} (hk : (n : ℤ) ∣ k ∨ (n : ℤ) ∣ (k - 1) ∨ (n : ℤ) ∣ (k + 1)) :
    k ∈ T.degenerateModes := by
  rcases hRat with ⟨hn4, idx, hidx⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpow_n : ∀ E : TableLeg, T.unitFoot E ^ (n : ℤ) = 1 := by
    intro E
    rw [hidx E, rot_eq, ← Complex.exp_int_mul]
    have hexp : ((n : ℤ) : ℂ) * ((2 * Real.pi * ((idx E).val : ℝ) / (n : ℝ) : ℝ) * Complex.I) =
        ((idx E).val : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn_pos.ne']
    rw [hexp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hshift : ∀ (q : ℤ) (s : ℤ), T.modeMultiplier ((n : ℤ) * q + s) = T.modeMultiplier s := by
    intro q s
    simp only [RigidTable.modeMultiplier]
    congr 1
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    rw [zpow_add₀ (T.unitFoot_ne_zero E), zpow_mul, hpow_n E, one_zpow, one_mul]
  rcases hk with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
  · have hk_eq : k = (n : ℤ) * q + 0 := by linarith
    rw [hk_eq, RigidTable.degenerateModes, Set.mem_ofPred_eq, hshift]
    exact T.zero_mem_degenerateModes
  · have hk_eq : k = (n : ℤ) * q + 1 := by linarith
    rw [hk_eq, RigidTable.degenerateModes, Set.mem_ofPred_eq, hshift]
    exact T.one_mem_degenerateModes
  · have hk_eq : k = (n : ℤ) * q + (-1) := by linarith
    rw [hk_eq, RigidTable.degenerateModes, Set.mem_ofPred_eq, hshift]
    exact T.neg_one_mem_degenerateModes

/-- The hexagonal table (`r = 1`, feet at `0, π/3, 2π/3, π`, `τ = 1/3`, `μ = 2/3`). -/
@[expose]
noncomputable def hexagonalRigidTable : RigidTable where
  radius := 1
  radius_pos := zero_lt_one
  foot
    | .A => rot 0
    | .B => rot (Real.pi / 3)
    | .C => rot (2 * Real.pi / 3)
    | .D => rot Real.pi
  norm_foot E := by cases E <;> simp
  foot_injective := by
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h23 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    intro E₁ E₂ h
    have hre := congrArg Complex.re h
    cases E₁ <;> cases E₂ <;>
      simp only [rot_eq, Complex.exp_ofReal_mul_I_re, Real.cos_zero, Real.cos_pi_div_three,
        h23, Real.cos_pi_sub, Real.cos_pi] at hre <;>
      first | rfl | linarith
  τ := 1 / 3
  hτ := ⟨by norm_num, by norm_num⟩
  μ := 2 / 3
  hμ := ⟨by norm_num, by norm_num⟩
  diag_inter := by
    have h23 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    apply Complex.ext
    · simp only [rot_eq, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_zero,
        Real.cos_pi_div_three, h23, Real.cos_pi_sub, Real.cos_pi]
      ring
    · simp only [rot_eq, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, Real.sin_zero,
        Real.sin_pi_div_three, h23, Real.sin_pi_sub, Real.sin_pi]
      ring

/-! ### 3. Lemma 5.3(e): Non-vanishing of `m(2)` and Linear-Span Characterization -/

/-- Lemma 5.3(e) (first part): `m(2) ≠ 0` for every cyclic table. -/
theorem RigidTable.modeMultiplier_two_ne_zero (T : RigidTable) : T.modeMultiplier 2 ≠ 0 := by
  intro hm2
  have hsum : ∀ j ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
      ∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ j = 0 := by
    intro j hj
    rw [T.sum_cWeight_mul_unitFoot_zpow]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · have : T.modeMultiplier (-2) = 0 := by rw [T.modeMultiplier_neg, hm2, star_zero]
      simp [this]
    · have := T.neg_one_mem_degenerateModes
      simp [RigidTable.degenerateModes] at this; simp [this]
    · have := T.zero_mem_degenerateModes
      simp [RigidTable.degenerateModes] at this; simp [this]
    · have := T.one_mem_degenerateModes
      simp [RigidTable.degenerateModes] at this; simp [this]
    · simp [hm2]
  have hs0 : ∑ E : TableLeg, (T.cWeight E : ℂ) * (1 : ℂ) = 0 := by
    simpa using hsum 0 (by decide)
  have hs1 : ∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E = 0 := by
    simpa using hsum 1 (by decide)
  have hsm1 : ∑ E : TableLeg, (T.cWeight E : ℂ) * star (T.unitFoot E) = 0 := by
    have h := hsum (-1) (by decide)
    simpa [zpow_neg_one, T.inv_unitFoot_eq_star] using h
  have hs2 : ∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ 2 = 0 := by
    simpa using hsum 2 (by decide)
  have hsm2 : ∑ E : TableLeg, (T.cWeight E : ℂ) * star (T.unitFoot E) ^ 2 = 0 := by
    have h := hsum (-2) (by decide)
    have h2 : ∀ E : TableLeg, T.unitFoot E ^ (-2 : ℤ) = star (T.unitFoot E) ^ 2 := fun E ↦ by
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, ← inv_pow,
        T.inv_unitFoot_eq_star]
    simpa only [h2] using h
  -- Test against `p(z) = ‖z - e_B‖² * ‖z - e_D‖²`
  let eB := T.unitFoot .B
  let eD := T.unitFoot .D
  have hp_expand : ∀ E : TableLeg,
      ((‖T.unitFoot E - eB‖ ^ 2 * ‖T.unitFoot E - eD‖ ^ 2 : ℝ) : ℂ) =
        (4 + (eB * star eD + star eB * eD)) * (1 : ℂ) +
        (-2 * (star eB + star eD)) * T.unitFoot E +
        (-2 * (eB + eD)) * star (T.unitFoot E) +
        (star eB * star eD) * T.unitFoot E ^ 2 +
        (eB * eD) * star (T.unitFoot E) ^ 2 := by
    intro E
    have h1 : ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 →
        ((‖u - v‖ ^ 2 : ℝ) : ℂ) = 2 - u * star v - star u * v := by
      intro u v hu hv
      have hn : ((‖u - v‖ ^ 2 : ℝ) : ℂ) = (u - v) * star (u - v) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hu1 : u * star u = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow,
          Complex.ofReal_one]
      have hv1 : v * star v = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv, one_pow,
          Complex.ofReal_one]
      rw [hn, star_sub]
      linear_combination hu1 + hv1
    have hE1 : T.unitFoot E * star (T.unitFoot E) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, T.norm_unitFoot, one_pow,
        Complex.ofReal_one]
    rw [Complex.ofReal_mul, h1 _ _ (T.norm_unitFoot E) (T.norm_unitFoot .B),
      h1 _ _ (T.norm_unitFoot E) (T.norm_unitFoot .D)]
    linear_combination (eB * star eD + star eB * eD) * hE1
  have hsum_p_zero :
      ∑ E : TableLeg, (T.cWeight E : ℂ) *
        ((‖T.unitFoot E - eB‖ ^ 2 * ‖T.unitFoot E - eD‖ ^ 2 : ℝ) : ℂ) = 0 := by
    simp_rw [hp_expand, mul_add, Finset.sum_add_distrib]
    have hfac : ∀ (a : ℂ) (f : TableLeg → ℂ),
        ∑ E : TableLeg, (T.cWeight E : ℂ) * (a * f E) =
          a * ∑ E : TableLeg, (T.cWeight E : ℂ) * f E := by
      intro a f
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun E _ ↦ by ring
    simp_rw [hfac]
    rw [hs0, hs1, hsm1, hs2, hsm2]
    ring
  have hsum_p_real :
      ∑ E : TableLeg, T.cWeight E * (‖T.unitFoot E - eB‖ ^ 2 * ‖T.unitFoot E - eD‖ ^ 2) = 0 := by
    have h := congrArg Complex.re hsum_p_zero
    simpa [← Complex.ofReal_mul, ← Complex.ofReal_sum] using h
  have huniv : (Finset.univ : Finset TableLeg) = {.A, .B, .C, .D} := rfl
  rw [huniv] at hsum_p_real
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, RigidTable.cWeight_A, RigidTable.cWeight_C, eB, eD,
    sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    mul_zero, add_zero]
    at hsum_p_real
  have hinj_unit : Function.Injective T.unitFoot := by
    intro E₁ E₂ h
    apply T.foot_injective
    rw [T.foot_eq_radius_smul_unitFoot E₁, T.foot_eq_radius_smul_unitFoot E₂, h]
  have hAB : 0 < ‖T.unitFoot .A - T.unitFoot .B‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj_unit.ne (by decide))))
  have hAD : 0 < ‖T.unitFoot .A - T.unitFoot .D‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj_unit.ne (by decide))))
  have hCB : 0 < ‖T.unitFoot .C - T.unitFoot .B‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj_unit.ne (by decide))))
  have hCD : 0 < ‖T.unitFoot .C - T.unitFoot .D‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj_unit.ne (by decide))))
  have hpos : 0 <
      T.τ * (‖T.unitFoot .A - T.unitFoot .B‖ ^ 2 * ‖T.unitFoot .A - T.unitFoot .D‖ ^ 2) +
      (1 - T.τ) * (‖T.unitFoot .C - T.unitFoot .B‖ ^ 2 * ‖T.unitFoot .C - T.unitFoot .D‖ ^ 2) := by
    have hτ1 : 0 < T.τ := T.hτ.1
    have hτ2 : 0 < 1 - T.τ := sub_pos.mpr T.hτ.2
    positivity
  linarith

/-- Explicit coefficients `α₀, α₁, α₂` when `k ∈ 𝒦` (Lemma 5.3(e)). -/
theorem RigidTable.mem_degenerateModes_iff_linear_comb (T : RigidTable) (k : ℤ) :
    k ∈ T.degenerateModes ↔
      ∃ α₀ α₁ α₂ : ℂ, ∀ E : TableLeg,
        T.unitFoot E ^ k = α₀ + α₁ * T.unitFoot E + α₂ * star (T.unitFoot E) := by
  have hm2 : T.modeMultiplier 2 ≠ 0 := T.modeMultiplier_two_ne_zero
  have hinj_unit : Function.Injective T.unitFoot := by
    intro E₁ E₂ h
    apply T.foot_injective
    rw [T.foot_eq_radius_smul_unitFoot E₁, T.foot_eq_radius_smul_unitFoot E₂, h]
  constructor
  · intro hk
    -- Use explicit Lagrange interpolation on the 3 distinct points `e_A, e_B, e_C` for
    -- `z ↦ z * (z^k) = α₁ z² + α₀ z + α₂`, then match the 4th foot via `∑ c_E = 0`!
    let eA := T.unitFoot .A
    let eB := T.unitFoot .B
    let eC := T.unitFoot .C
    let eD := T.unitFoot .D
    have hAB : eA - eB ≠ 0 := sub_ne_zero.mpr (hinj_unit.ne (by decide))
    have hAC : eA - eC ≠ 0 := sub_ne_zero.mpr (hinj_unit.ne (by decide))
    have hBC : eB - eC ≠ 0 := sub_ne_zero.mpr (hinj_unit.ne (by decide))
    let f : TableLeg → ℂ := fun E ↦ T.unitFoot E ^ (k + 1)
    -- Unique quadratic `α₁ z² + α₀ z + α₂` interpolating `f` at `eA, eB, eC`
    let L1 : ℂ → ℂ := fun z ↦ f .A * ((z - eB) * (z - eC)) / ((eA - eB) * (eA - eC))
    let L2 : ℂ → ℂ := fun z ↦ f .B * ((z - eA) * (z - eC)) / ((eB - eA) * (eB - eC))
    let L3 : ℂ → ℂ := fun z ↦ f .C * ((z - eA) * (z - eB)) / ((eC - eA) * (eC - eB))
    let α₁ : ℂ := f .A / ((eA - eB) * (eA - eC)) + f .B / ((eB - eA) * (eB - eC)) +
        f .C / ((eC - eA) * (eC - eB))
    let α₀ : ℂ := -(f .A * (eB + eC) / ((eA - eB) * (eA - eC)) +
        f .B * (eA + eC) / ((eB - eA) * (eB - eC)) +
        f .C * (eA + eB) / ((eC - eA) * (eC - eB)))
    let α₂ : ℂ := f .A * (eB * eC) / ((eA - eB) * (eA - eC)) +
        f .B * (eA * eC) / ((eB - eA) * (eB - eC)) +
        f .C * (eA * eB) / ((eC - eA) * (eC - eB))
    have hquad : ∀ z : ℂ, α₁ * z ^ 2 + α₀ * z + α₂ = L1 z + L2 z + L3 z := by
      intro z; simp only [α₁, α₀, α₂, L1, L2, L3]; ring
    have hval : ∀ E : TableLeg, E ≠ .D →
        T.unitFoot E ^ k = α₀ + α₁ * T.unitFoot E + α₂ * star (T.unitFoot E) := by
      intro E hE
      have hEz : T.unitFoot E ≠ 0 := T.unitFoot_ne_zero E
      have hE1 : T.unitFoot E * star (T.unitFoot E) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, T.norm_unitFoot, one_pow,
          Complex.ofReal_one]
      have hmul : T.unitFoot E * (α₀ + α₁ * T.unitFoot E + α₂ * star (T.unitFoot E)) =
          α₁ * T.unitFoot E ^ 2 + α₀ * T.unitFoot E + α₂ := by
        linear_combination α₂ * hE1
      have hinterp : α₁ * T.unitFoot E ^ 2 + α₀ * T.unitFoot E + α₂ = f E := by
        rw [hquad]
        cases E
        · simp only [L1, L2, L3, eA, eB, eC, sub_self, mul_zero, zero_mul, zero_div, add_zero]
          have hd : (T.unitFoot .A - T.unitFoot .B) * (T.unitFoot .A - T.unitFoot .C) ≠ 0 :=
            mul_ne_zero hAB hAC
          exact mul_div_cancel_right₀ _ hd
        · simp only [L1, L2, L3, eA, eB, eC, sub_self, mul_zero, zero_mul, zero_div, zero_add,
            add_zero]
          have hd : (T.unitFoot .B - T.unitFoot .A) * (T.unitFoot .B - T.unitFoot .C) ≠ 0 :=
            mul_ne_zero (sub_ne_zero.mpr (hinj_unit.ne (by decide))) hBC
          exact mul_div_cancel_right₀ _ hd
        · simp only [L1, L2, L3, eA, eB, eC, sub_self, mul_zero, zero_div, zero_add]
          have hd : (T.unitFoot .C - T.unitFoot .A) * (T.unitFoot .C - T.unitFoot .B) ≠ 0 :=
            mul_ne_zero (sub_ne_zero.mpr (hinj_unit.ne (by decide)))
              (sub_ne_zero.mpr (hinj_unit.ne (by decide)))
          exact mul_div_cancel_right₀ _ hd
        · exact absurd rfl hE
      have hfE : f E = T.unitFoot E * T.unitFoot E ^ k := by
        simp only [f, zpow_add_one₀ hEz, mul_comm]
      exact mul_left_cancel₀ hEz (by rw [← hfE, ← hinterp, hmul])
    -- Now deduce `E = .D` from `∑ c_E (e_E^k - (α₀ + α₁ e_E + α₂ conj e_E)) = 0`!
    have hD : T.unitFoot .D ^ k = α₀ + α₁ * T.unitFoot .D + α₂ * star (T.unitFoot .D) := by
      have hsum_lhs : ∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ k = 0 := by
        rw [T.sum_cWeight_mul_unitFoot_zpow]
        simp [RigidTable.degenerateModes] at hk
        simp [hk]
      have hsum_rhs : ∑ E : TableLeg, (T.cWeight E : ℂ) *
          (α₀ + α₁ * T.unitFoot E + α₂ * star (T.unitFoot E)) = 0 := by
        have hs0 : ∑ E : TableLeg, (T.cWeight E : ℂ) = 0 := by
          rw [← Complex.ofReal_sum, T.sum_cWeight, Complex.ofReal_zero]
        have hs1 := T.sum_cWeight_mul_unitFoot
        have hsm1 : ∑ E : TableLeg, (T.cWeight E : ℂ) * star (T.unitFoot E) = 0 := by
          have := congrArg star hs1
          simp only [star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, star_zero] at this
          simpa [mul_comm] using this
        have hexp : ∀ E : TableLeg, (T.cWeight E : ℂ) *
            (α₀ + α₁ * T.unitFoot E + α₂ * star (T.unitFoot E)) =
            α₀ * (T.cWeight E : ℂ) + α₁ * ((T.cWeight E : ℂ) * T.unitFoot E) +
            α₂ * ((T.cWeight E : ℂ) * star (T.unitFoot E)) := fun E ↦ by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hs0, hs1, hsm1]
        ring
      have hdiff : ∑ E : TableLeg, (T.cWeight E : ℂ) *
          (T.unitFoot E ^ k - (α₀ + α₁ * T.unitFoot E + α₂ * star (T.unitFoot E))) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hsum_lhs, hsum_rhs, sub_self]
      have huniv : (Finset.univ : Finset TableLeg) = {.A, .B, .C, .D} := rfl
      rw [huniv] at hdiff
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
        not_false_eq_true, Finset.sum_singleton, hval .A (by decide), hval .B (by decide),
        hval .C (by decide), sub_self, mul_zero, zero_add] at hdiff
      have hcD : (T.cWeight .D : ℂ) ≠ 0 := by
        simp only [RigidTable.cWeight_D, ne_eq, Complex.ofReal_eq_zero]
        linarith [T.hμ.2]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcD)
    refine ⟨α₀, α₁, α₂, fun E ↦ ?_⟩
    cases E
    · exact hval .A (by decide)
    · exact hval .B (by decide)
    · exact hval .C (by decide)
    · exact hD
  · rintro ⟨α₀, α₁, α₂, h⟩
    rw [RigidTable.degenerateModes, Set.mem_ofPred_eq, RigidTable.modeMultiplier]
    have hs0 : ∑ E : TableLeg, (T.cWeight E : ℂ) = 0 := by
      rw [← Complex.ofReal_sum, T.sum_cWeight, Complex.ofReal_zero]
    have hs1 := T.sum_cWeight_mul_unitFoot
    have hsm1 : ∑ E : TableLeg, (T.cWeight E : ℂ) * star (T.unitFoot E) = 0 := by
      have := congrArg star hs1
      simp only [star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, star_zero] at this
      simpa [mul_comm] using this
    have hsum : ∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ k = 0 := by
      simp_rw [h]
      have hexp : ∀ E : TableLeg, (T.cWeight E : ℂ) *
          (α₀ + α₁ * T.unitFoot E + α₂ * star (T.unitFoot E)) =
          α₀ * (T.cWeight E : ℂ) + α₁ * ((T.cWeight E : ℂ) * T.unitFoot E) +
          α₂ * ((T.cWeight E : ℂ) * star (T.unitFoot E)) := fun E ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hs0, hs1, hsm1]
      ring
    rw [hsum, neg_zero]

/-- Lemma 5.3(e) (explicit coefficients and orthogonality): when `k ∈ 𝒦` and
`e_E^k = α₀ + α₁ e_E + α₂ conj(e_E)`, we have `α₁ = m(k+1)/m(2)`, `α₂ = m(k-1)/conj(m(2))`,
and `Re(m(2) * m(k-1) * conj(m(k+1))) = 0`. -/
theorem RigidTable.degenerateMode_coeffs_eq (T : RigidTable) {k : ℤ} {α₀ α₁ α₂ : ℂ}
    (hk : k ∈ T.degenerateModes)
    (h : ∀ E : TableLeg, T.unitFoot E ^ k = α₀ + α₁ * T.unitFoot E + α₂ * star (T.unitFoot E)) :
    α₁ = T.modeMultiplier (k + 1) / T.modeMultiplier 2 ∧
      α₂ = T.modeMultiplier (k - 1) / star (T.modeMultiplier 2) ∧
      (T.modeMultiplier 2 * T.modeMultiplier (k - 1) * star (T.modeMultiplier (k + 1))).re = 0 := by
  have hm2 : T.modeMultiplier 2 ≠ 0 := T.modeMultiplier_two_ne_zero
  have hm2s : star (T.modeMultiplier 2) ≠ 0 := star_ne_zero.mpr hm2
  have hm0 : T.modeMultiplier 0 = 0 := T.zero_mem_degenerateModes
  have hm1 : T.modeMultiplier 1 = 0 := T.one_mem_degenerateModes
  have hmm1 : T.modeMultiplier (-1) = 0 := T.neg_one_mem_degenerateModes
  have hmk : T.modeMultiplier k = 0 := hk
  -- Multiply by `c_E * e_E` and sum
  have hmul1 : T.modeMultiplier (k + 1) = α₁ * T.modeMultiplier 2 := by
    have hsum : ∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ (k + 1) =
        α₀ * (∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ (1 : ℤ)) +
        α₁ * (∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ (2 : ℤ)) +
        α₂ * (∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ (0 : ℤ)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun E _ ↦ ?_
      have hE1 : T.unitFoot E * star (T.unitFoot E) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, T.norm_unitFoot, one_pow,
          Complex.ofReal_one]
      rw [zpow_add_one₀ (T.unitFoot_ne_zero E), h E, zpow_one, zpow_two, zpow_zero]
      linear_combination (T.cWeight E : ℂ) * α₂ * hE1
    simp_rw [T.sum_cWeight_mul_unitFoot_zpow] at hsum
    rw [hm1, hm0] at hsum
    linear_combination -hsum
  -- Multiply by `c_E * conj(e_E)` and sum
  have hmul2 : T.modeMultiplier (k - 1) = α₂ * star (T.modeMultiplier 2) := by
    have hsum : ∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ (k - 1) =
        α₀ * (∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ (-1 : ℤ)) +
        α₁ * (∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ (0 : ℤ)) +
        α₂ * (∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ (-2 : ℤ)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun E _ ↦ ?_
      have hEz : T.unitFoot E ≠ 0 := T.unitFoot_ne_zero E
      have hE1 : T.unitFoot E * star (T.unitFoot E) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, T.norm_unitFoot, one_pow,
          Complex.ofReal_one]
      have hsub1 : T.unitFoot E ^ (k - 1) = T.unitFoot E ^ k * star (T.unitFoot E) := by
        rw [sub_eq_add_neg, zpow_add₀ hEz, zpow_neg_one, T.inv_unitFoot_eq_star]
      have hm2e : T.unitFoot E ^ (-2 : ℤ) = star (T.unitFoot E) * star (T.unitFoot E) := by
        rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, ← inv_pow,
          T.inv_unitFoot_eq_star, sq]
      rw [hsub1, h E, zpow_neg_one, T.inv_unitFoot_eq_star, zpow_zero, hm2e]
      linear_combination (T.cWeight E : ℂ) * α₁ * hE1
    simp_rw [T.sum_cWeight_mul_unitFoot_zpow] at hsum
    rw [hmm1, hm0, T.modeMultiplier_neg 2] at hsum
    linear_combination -hsum
  have hα₁ : α₁ = T.modeMultiplier (k + 1) / T.modeMultiplier 2 :=
    (eq_div_iff hm2).mpr hmul1.symm
  have hα₂ : α₂ = T.modeMultiplier (k - 1) / star (T.modeMultiplier 2) :=
    (eq_div_iff hm2s).mpr hmul2.symm
  -- Multiply `e_E^k = α₀ + α₁ e_E + α₂ conj(e_E)` by `c_E * e_E^(-k)` and sum
  have hmul3 : α₁ * star (T.modeMultiplier (k - 1)) + α₂ * star (T.modeMultiplier (k + 1)) = 0 := by
    have hsum : ∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ (0 : ℤ) =
        α₀ * (∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ (-k)) +
        α₁ * (∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ (1 - k)) +
        α₂ * (∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ (-1 - k)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun E _ ↦ ?_
      have hEz : T.unitFoot E ≠ 0 := T.unitFoot_ne_zero E
      have h0 : T.unitFoot E ^ (0 : ℤ) = T.unitFoot E ^ k * T.unitFoot E ^ (-k) := by
        rw [← zpow_add₀ hEz, add_neg_cancel]
      have h1 : T.unitFoot E ^ (1 - k) = T.unitFoot E * T.unitFoot E ^ (-k) := by
        rw [sub_eq_add_neg, zpow_add₀ hEz, zpow_one]
      have h2 : T.unitFoot E ^ (-1 - k) = star (T.unitFoot E) * T.unitFoot E ^ (-k) := by
        rw [sub_eq_add_neg, zpow_add₀ hEz, zpow_neg_one, T.inv_unitFoot_eq_star]
      rw [h0, h E, h1, h2]
      ring
    simp_rw [T.sum_cWeight_mul_unitFoot_zpow] at hsum
    rw [hm0, T.modeMultiplier_neg k, hmk, star_zero,
      show (1 - k : ℤ) = -(k - 1) by ring, T.modeMultiplier_neg (k - 1),
      show (-1 - k : ℤ) = -(k + 1) by ring, T.modeMultiplier_neg (k + 1)] at hsum
    linear_combination hsum
  have horth : (T.modeMultiplier 2 * T.modeMultiplier (k - 1) *
      star (T.modeMultiplier (k + 1))).re = 0 := by
    rw [hα₁, hα₂] at hmul3
    have hmul_sq : T.modeMultiplier (k + 1) * star (T.modeMultiplier 2) *
          star (T.modeMultiplier (k - 1)) +
        T.modeMultiplier (k - 1) * T.modeMultiplier 2 *
          star (T.modeMultiplier (k + 1)) = 0 := by
      have h := congrArg (fun z : ℂ ↦ (T.modeMultiplier 2 * star (T.modeMultiplier 2)) * z) hmul3
      simp only [mul_zero] at h
      have hlhs : T.modeMultiplier 2 * star (T.modeMultiplier 2) *
          (T.modeMultiplier (k + 1) / T.modeMultiplier 2 * star (T.modeMultiplier (k - 1)) +
           T.modeMultiplier (k - 1) / star (T.modeMultiplier 2) *
             star (T.modeMultiplier (k + 1))) =
          T.modeMultiplier (k + 1) * star (T.modeMultiplier 2) *
            star (T.modeMultiplier (k - 1)) +
          T.modeMultiplier (k - 1) * T.modeMultiplier 2 *
            star (T.modeMultiplier (k + 1)) := by
        field_simp [hm2, hm2s]
      rw [← hlhs]; exact h
    set z := T.modeMultiplier 2 * T.modeMultiplier (k - 1) * star (T.modeMultiplier (k + 1))
    have hconj : star z + z = 0 := by
      have hsz : star z = T.modeMultiplier (k + 1) * star (T.modeMultiplier 2) *
          star (T.modeMultiplier (k - 1)) := by
        simp only [z, star_mul', star_star]; ring
      rw [hsz]; linear_combination hmul_sq
    have hre := congrArg Complex.re hconj
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
    linarith
  exact ⟨hα₁, hα₂, horth⟩

/-- Characteristic polynomial `Q(z) = ∏_E (z - e_E)` of the four unit feet of `T`. -/
@[expose]
noncomputable def RigidTable.footPoly (T : RigidTable) : Polynomial ℂ :=
  ∏ E : TableLeg, (Polynomial.X - Polynomial.C (T.unitFoot E))

theorem RigidTable.footPoly_monic (T : RigidTable) : T.footPoly.Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

theorem RigidTable.footPoly_natDegree (T : RigidTable) : T.footPoly.natDegree = 4 := by
  rw [RigidTable.footPoly, Polynomial.natDegree_prod_of_monic _ _
    fun _ _ ↦ Polynomial.monic_X_sub_C _]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ]
  rfl

/-- Elementary symmetric functions `s₁, s₂, s₃, s₄` of the four unit feet `e_A, e_B, e_C, e_D`. -/
@[expose]
noncomputable def RigidTable.symS1 (T : RigidTable) : ℂ :=
  T.unitFoot .A + T.unitFoot .B + T.unitFoot .C + T.unitFoot .D

@[expose]
noncomputable def RigidTable.symS2 (T : RigidTable) : ℂ :=
  T.unitFoot .A * T.unitFoot .B + T.unitFoot .A * T.unitFoot .C + T.unitFoot .A * T.unitFoot .D +
    T.unitFoot .B * T.unitFoot .C + T.unitFoot .B * T.unitFoot .D + T.unitFoot .C * T.unitFoot .D

@[expose]
noncomputable def RigidTable.symS3 (T : RigidTable) : ℂ :=
  T.unitFoot .A * T.unitFoot .B * T.unitFoot .C +
    T.unitFoot .A * T.unitFoot .B * T.unitFoot .D +
    T.unitFoot .A * T.unitFoot .C * T.unitFoot .D +
    T.unitFoot .B * T.unitFoot .C * T.unitFoot .D

@[expose]
noncomputable def RigidTable.symS4 (T : RigidTable) : ℂ :=
  T.unitFoot .A * T.unitFoot .B * T.unitFoot .C * T.unitFoot .D

theorem RigidTable.footPoly_eq (T : RigidTable) :
    T.footPoly = Polynomial.X ^ 4 - Polynomial.C T.symS1 * Polynomial.X ^ 3 +
      Polynomial.C T.symS2 * Polynomial.X ^ 2 - Polynomial.C T.symS3 * Polynomial.X +
      Polynomial.C T.symS4 := by
  have huniv : (Finset.univ : Finset TableLeg) = {.A, .B, .C, .D} := rfl
  rw [RigidTable.footPoly, huniv]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.prod_singleton, RigidTable.symS1, RigidTable.symS2,
    RigidTable.symS3, RigidTable.symS4, map_add, map_mul]
  ring

theorem RigidTable.footPoly_eval_unitFoot (T : RigidTable) (E : TableLeg) :
    T.footPoly.eval (T.unitFoot E) = 0 := by
  rw [RigidTable.footPoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ E) (by simp)

private theorem degree_C_mul_le (c : ℂ) (p : Polynomial ℂ) :
    (Polynomial.C c * p).degree ≤ p.degree := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [Polynomial.degree_C_mul hc]

private theorem modByMonic_eq_of_eq_mul_add {p q s r : Polynomial ℂ} (hq : q.Monic)
    (h : p = q * s + r) (hr : r.degree < q.degree) : p %ₘ q = r := by
  rw [h, Polynomial.add_modByMonic,
    (Polynomial.modByMonic_eq_zero_iff_dvd hq).mpr (dvd_mul_right q s), zero_add,
    (Polynomial.modByMonic_eq_self_iff hq).mpr hr]

/-- Lemma 5.3(e) (polynomial remainder form): for `k : ℕ`, `k ∈ 𝒦` iff the remainder of
`z^{k+1}` modulo `Q(z) = ∏_E (z - e_E)` has degree at most `2`. -/
theorem RigidTable.mem_degenerateModes_iff_modByMonic (T : RigidTable) (k : ℕ) :
    (k : ℤ) ∈ T.degenerateModes ↔ (Polynomial.X ^ (k + 1) %ₘ T.footPoly).natDegree ≤ 2 := by
  rw [T.mem_degenerateModes_iff_linear_comb]
  have hinj_unit : Function.Injective T.unitFoot := by
    intro E₁ E₂ h
    apply T.foot_injective
    rw [T.foot_eq_radius_smul_unitFoot E₁, T.foot_eq_radius_smul_unitFoot E₂, h]
  have hQ_dvd : ∀ p : Polynomial ℂ, (∀ E : TableLeg, p.eval (T.unitFoot E) = 0) →
      T.footPoly ∣ p := by
    intro p hp
    have h1 : ∀ E ∈ (Finset.univ : Finset TableLeg),
        (Polynomial.X - Polynomial.C (T.unitFoot E)) ∣ p := fun E _ ↦
      Polynomial.dvd_iff_isRoot.mpr (hp E)
    have hcop : Pairwise fun E₁ E₂ : TableLeg ↦
        IsCoprime (Polynomial.X - Polynomial.C (T.unitFoot E₁))
          (Polynomial.X - Polynomial.C (T.unitFoot E₂)) := by
      intro E₁ E₂ hne
      let d : ℂ := T.unitFoot E₁ - T.unitFoot E₂
      have hd : d ≠ 0 := sub_ne_zero.mpr (hinj_unit.ne hne)
      refine ⟨Polynomial.C (-d⁻¹), Polynomial.C d⁻¹, ?_⟩
      have : Polynomial.C (-d⁻¹) * (Polynomial.X - Polynomial.C (T.unitFoot E₁)) +
          Polynomial.C d⁻¹ * (Polynomial.X - Polynomial.C (T.unitFoot E₂)) =
          Polynomial.C (d⁻¹ * d) := by
        simp only [d, map_neg, map_mul, map_sub]; ring
      rw [this, inv_mul_cancel₀ hd, map_one]
    exact Finset.prod_dvd_of_coprime (fun E₁ _ E₂ _ hne ↦ hcop hne) h1
  constructor
  · rintro ⟨α₀, α₁, α₂, h⟩
    let r : Polynomial ℂ :=
      Polynomial.C α₁ * Polynomial.X ^ 2 + Polynomial.C α₀ * Polynomial.X + Polynomial.C α₂
    have hr_deg : r.degree < T.footPoly.degree := by
      have hr2 : r.degree ≤ 2 := by
        refine (Polynomial.degree_add_le _ _).trans
          (max_le ?_ (Polynomial.degree_C_le.trans (by decide)))
        refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
        · exact (degree_C_mul_le _ _).trans (by simp)
        · exact (degree_C_mul_le _ _).trans (by simp)
      have hQ4 : T.footPoly.degree = 4 := by
        rw [Polynomial.degree_eq_natDegree T.footPoly_monic.ne_zero, T.footPoly_natDegree]
        rfl
      rw [hQ4]
      exact lt_of_le_of_lt hr2 (by decide)
    have hdvd : T.footPoly ∣ Polynomial.X ^ (k + 1) - r := by
      apply hQ_dvd
      intro E
      have hE1 : T.unitFoot E * star (T.unitFoot E) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, T.norm_unitFoot, one_pow,
          Complex.ofReal_one]
      have hEk : T.unitFoot E ^ (k + 1) = T.unitFoot E * (T.unitFoot E ^ (k : ℤ)) := by
        rw [zpow_natCast, pow_succ']
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, r]
      rw [hEk, h E]
      linear_combination α₂ * hE1
    have hmod : Polynomial.X ^ (k + 1) %ₘ T.footPoly = r := by
      rcases hdvd with ⟨q, hq⟩
      exact modByMonic_eq_of_eq_mul_add T.footPoly_monic (s := q) (by linear_combination hq) hr_deg
    rw [hmod]
    have hnat : r.natDegree ≤ 2 := by
      have hr2 : r.degree ≤ 2 := by
        refine (Polynomial.degree_add_le _ _).trans
          (max_le ?_ (Polynomial.degree_C_le.trans (by decide)))
        refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
        · exact (degree_C_mul_le _ _).trans (by simp)
        · exact (degree_C_mul_le _ _).trans (by simp)
      exact Polynomial.natDegree_le_of_degree_le hr2
    exact hnat
  · intro hdeg
    set r := Polynomial.X ^ (k + 1) %ₘ T.footPoly
    refine ⟨r.coeff 1, r.coeff 2, r.coeff 0, fun E ↦ ?_⟩
    have hE1 : T.unitFoot E * star (T.unitFoot E) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, T.norm_unitFoot, one_pow,
        Complex.ofReal_one]
    have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ (k + 1)) T.footPoly
    have hev := congrArg (Polynomial.eval (T.unitFoot E)) hdiv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, T.footPoly_eval_unitFoot E, zero_mul,
      add_zero, Polynomial.eval_pow, Polynomial.eval_X] at hev
    have hr_eq : r.eval (T.unitFoot E) =
        r.coeff 0 + r.coeff 1 * T.unitFoot E + r.coeff 2 * T.unitFoot E ^ 2 := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp [pow_one]
    have hmul : T.unitFoot E * (T.unitFoot E ^ (k : ℤ)) =
        T.unitFoot E *
          (r.coeff 1 + r.coeff 2 * T.unitFoot E + r.coeff 0 * star (T.unitFoot E)) := by
      rw [zpow_natCast, ← pow_succ', ← hev, hr_eq]
      linear_combination -r.coeff 0 * hE1
    exact mul_left_cancel₀ (T.unitFoot_ne_zero E) hmul

/-! ### 4. Lemma 5.3(f): Classification of `3 ∈ 𝒦`, `4 ∈ 𝒦`, and `5 ∈ 𝒦` -/

/-- Exact remainder of `X^4`, `X^5`, and `X^6` modulo `Q(z) = ∏_E (z - e_E)`. -/
theorem RigidTable.modByMonic_X_pow_four_coeff3 (T : RigidTable) :
    (Polynomial.X ^ 4 %ₘ T.footPoly).natDegree ≤ 2 ↔ T.symS1 = 0 := by
  let r : Polynomial ℂ :=
    Polynomial.C T.symS1 * Polynomial.X ^ 3 - Polynomial.C T.symS2 * Polynomial.X ^ 2 +
      Polynomial.C T.symS3 * Polynomial.X - Polynomial.C T.symS4
  have hr : Polynomial.X ^ 4 %ₘ T.footPoly = r := by
    have hsplit : Polynomial.X ^ 4 = T.footPoly * 1 + r := by
      rw [T.footPoly_eq, mul_one]; simp only [r]; ring
    have hr_deg : r.degree < T.footPoly.degree := by
      have hQ4 : T.footPoly.degree = 4 := by
        rw [Polynomial.degree_eq_natDegree T.footPoly_monic.ne_zero, T.footPoly_natDegree]; rfl
      rw [hQ4]
      have h3 : r.degree ≤ 3 := by
        refine (Polynomial.degree_sub_le _ _).trans
          (max_le ?_ (Polynomial.degree_C_le.trans (by decide)))
        refine (Polynomial.degree_add_le _ _).trans
          (max_le ?_ ((degree_C_mul_le _ _).trans (by simp)))
        refine (Polynomial.degree_sub_le _ _).trans
          (max_le ?_ ((degree_C_mul_le _ _).trans (by rw [Polynomial.degree_X_pow]; decide)))
        exact (degree_C_mul_le _ _).trans (by simp)
      exact lt_of_le_of_lt h3 (by decide)
    exact modByMonic_eq_of_eq_mul_add T.footPoly_monic hsplit hr_deg
  rw [hr]
  have hc3 : r.coeff 3 = T.symS1 := by
    simp only [r, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  constructor
  · intro hdeg
    rw [← hc3]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · intro hs1
    have hr' : r = -Polynomial.C T.symS2 * Polynomial.X ^ 2 +
        Polynomial.C T.symS3 * Polynomial.X - Polynomial.C T.symS4 := by
      simp only [r, hs1, map_zero, zero_mul, zero_sub]; ring
    rw [hr']
    refine Polynomial.natDegree_le_of_degree_le ?_
    refine (Polynomial.degree_sub_le _ _).trans
      (max_le ?_ (Polynomial.degree_C_le.trans (by decide)))
    refine (Polynomial.degree_add_le _ _).trans
      (max_le ?_ ((degree_C_mul_le _ _).trans (by simp)))
    have : (-Polynomial.C T.symS2 * Polynomial.X ^ 2).degree ≤ 2 := by
      rw [neg_mul, Polynomial.degree_neg]
      exact (degree_C_mul_le _ _).trans (by simp)
    exact this

theorem RigidTable.modByMonic_X_pow_five_coeff3 (T : RigidTable) :
    (Polynomial.X ^ 5 %ₘ T.footPoly).natDegree ≤ 2 ↔ T.symS2 = T.symS1 ^ 2 := by
  let r : Polynomial ℂ :=
    Polynomial.C (T.symS1 ^ 2 - T.symS2) * Polynomial.X ^ 3 +
      Polynomial.C (T.symS3 - T.symS1 * T.symS2) * Polynomial.X ^ 2 +
      Polynomial.C (T.symS1 * T.symS3 - T.symS4) * Polynomial.X -
      Polynomial.C (T.symS1 * T.symS4)
  have hr : Polynomial.X ^ 5 %ₘ T.footPoly = r := by
    have hsplit : Polynomial.X ^ 5 = T.footPoly * (Polynomial.X + Polynomial.C T.symS1) + r := by
      rw [T.footPoly_eq]; simp only [r, map_sub, map_mul, map_pow]; ring
    have hr_deg : r.degree < T.footPoly.degree := by
      have hQ4 : T.footPoly.degree = 4 := by
        rw [Polynomial.degree_eq_natDegree T.footPoly_monic.ne_zero, T.footPoly_natDegree]; rfl
      rw [hQ4]
      have h3 : r.degree ≤ 3 := by
        refine (Polynomial.degree_sub_le _ _).trans
          (max_le ?_ (Polynomial.degree_C_le.trans (by decide)))
        refine (Polynomial.degree_add_le _ _).trans
          (max_le ?_ ((degree_C_mul_le _ _).trans (by simp)))
        refine (Polynomial.degree_add_le _ _).trans
          (max_le ?_ ((degree_C_mul_le _ _).trans (by rw [Polynomial.degree_X_pow]; decide)))
        exact (degree_C_mul_le _ _).trans (by simp)
      exact lt_of_le_of_lt h3 (by decide)
    exact modByMonic_eq_of_eq_mul_add T.footPoly_monic hsplit hr_deg
  rw [hr]
  have hc3 : r.coeff 3 = T.symS1 ^ 2 - T.symS2 := by
    simp only [r, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  constructor
  · intro hdeg
    have h0 : T.symS1 ^ 2 - T.symS2 = 0 := by
      rw [← hc3]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact (sub_eq_zero.mp h0).symm
  · intro hs2
    have hr' : r = Polynomial.C (T.symS3 - T.symS1 * T.symS2) * Polynomial.X ^ 2 +
        Polynomial.C (T.symS1 * T.symS3 - T.symS4) * Polynomial.X -
        Polynomial.C (T.symS1 * T.symS4) := by
      simp only [r, hs2, sub_self, map_zero, zero_mul, zero_add]
    rw [hr']
    refine Polynomial.natDegree_le_of_degree_le ?_
    refine (Polynomial.degree_sub_le _ _).trans
      (max_le ?_ (Polynomial.degree_C_le.trans (by decide)))
    refine (Polynomial.degree_add_le _ _).trans
      (max_le ?_ ((degree_C_mul_le _ _).trans (by simp)))
    exact (degree_C_mul_le _ _).trans (by simp)

theorem RigidTable.modByMonic_X_pow_six_coeff3 (T : RigidTable) :
    (Polynomial.X ^ 6 %ₘ T.footPoly).natDegree ≤ 2 ↔
      T.symS3 = 2 * T.symS1 * T.symS2 - T.symS1 ^ 3 := by
  let c3 := T.symS1 ^ 3 - 2 * T.symS1 * T.symS2 + T.symS3
  let c2 := -T.symS1 ^ 2 * T.symS2 + T.symS2 ^ 2 + T.symS1 * T.symS3 - T.symS4
  let c1 := T.symS1 ^ 2 * T.symS3 - T.symS2 * T.symS3 - T.symS1 * T.symS4
  let c0 := -(T.symS1 ^ 2 - T.symS2) * T.symS4
  let r : Polynomial ℂ :=
    Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
      Polynomial.C c1 * Polynomial.X + Polynomial.C c0
  have hr : Polynomial.X ^ 6 %ₘ T.footPoly = r := by
    have hsplit : Polynomial.X ^ 6 =
        T.footPoly * (Polynomial.X ^ 2 + Polynomial.C T.symS1 * Polynomial.X +
          Polynomial.C (T.symS1 ^ 2 - T.symS2)) + r := by
      rw [T.footPoly_eq]
      simp only [r, c3, c2, c1, c0, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
      ring
    have hr_deg : r.degree < T.footPoly.degree := by
      have hQ4 : T.footPoly.degree = 4 := by
        rw [Polynomial.degree_eq_natDegree T.footPoly_monic.ne_zero, T.footPoly_natDegree]; rfl
      rw [hQ4]
      have h3 : r.degree ≤ 3 := by
        refine (Polynomial.degree_add_le _ _).trans
          (max_le ?_ (Polynomial.degree_C_le.trans (by decide)))
        refine (Polynomial.degree_add_le _ _).trans
          (max_le ?_ ((degree_C_mul_le _ _).trans (by simp)))
        refine (Polynomial.degree_add_le _ _).trans
          (max_le ?_ ((degree_C_mul_le _ _).trans (by rw [Polynomial.degree_X_pow]; decide)))
        exact (degree_C_mul_le _ _).trans (by simp)
      exact lt_of_le_of_lt h3 (by decide)
    exact modByMonic_eq_of_eq_mul_add T.footPoly_monic hsplit hr_deg
  rw [hr]
  have hc3 : r.coeff 3 = c3 := by
    simp only [r, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  constructor
  · intro hdeg
    have h0 : c3 = 0 := by
      rw [← hc3]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [c3] at h0
    linear_combination h0
  · intro hs3
    have hc3_0 : c3 = 0 := by simp only [c3]; linear_combination hs3
    have hr' : r = Polynomial.C c2 * Polynomial.X ^ 2 +
        Polynomial.C c1 * Polynomial.X + Polynomial.C c0 := by
      simp only [r, hc3_0, map_zero, zero_mul, zero_add]
    rw [hr']
    refine Polynomial.natDegree_le_of_degree_le ?_
    refine (Polynomial.degree_add_le _ _).trans
      (max_le ?_ (Polynomial.degree_C_le.trans (by decide)))
    refine (Polynomial.degree_add_le _ _).trans
      (max_le ?_ ((degree_C_mul_le _ _).trans (by simp)))
    exact (degree_C_mul_le _ _).trans (by simp)

/-- Conjugate duality of elementary symmetric functions on the unit circle:
`conj(s_j) = s_{4-j} / s_4`. -/
theorem RigidTable.star_symS_eq (T : RigidTable) :
    ‖T.symS4‖ = 1 ∧
      star T.symS1 = T.symS3 / T.symS4 ∧
      star T.symS2 = T.symS2 / T.symS4 ∧
      star T.symS3 = T.symS1 / T.symS4 := by
  have hs4_norm : ‖T.symS4‖ = 1 := by simp [RigidTable.symS4]
  have hs4_ne : T.symS4 ≠ 0 := by intro h; rw [h, norm_zero] at hs4_norm; norm_num at hs4_norm
  have hinv := fun E ↦ T.inv_unitFoot_eq_star E
  have h1 : star T.symS1 * T.symS4 = T.symS3 := by
    simp only [RigidTable.symS1, RigidTable.symS3, RigidTable.symS4, star_add]
    have hmul : ∀ E : TableLeg, star (T.unitFoot E) * T.unitFoot E = 1 := fun E ↦ by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        T.norm_unitFoot, one_pow, Complex.ofReal_one]
    have hA := hmul .A; have hB := hmul .B; have hC := hmul .C; have hD := hmul .D
    linear_combination (T.unitFoot .B * T.unitFoot .C * T.unitFoot .D) * hA +
      (T.unitFoot .A * T.unitFoot .C * T.unitFoot .D) * hB +
      (T.unitFoot .A * T.unitFoot .B * T.unitFoot .D) * hC +
      (T.unitFoot .A * T.unitFoot .B * T.unitFoot .C) * hD
  have h2 : star T.symS2 * T.symS4 = T.symS2 := by
    simp only [RigidTable.symS2, RigidTable.symS4, star_add, star_mul']
    have hmul : ∀ E : TableLeg, star (T.unitFoot E) * T.unitFoot E = 1 := fun E ↦ by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        T.norm_unitFoot, one_pow, Complex.ofReal_one]
    have hA := hmul .A; have hB := hmul .B; have hC := hmul .C; have hD := hmul .D
    linear_combination
      (T.unitFoot .C * T.unitFoot .D * star (T.unitFoot .B) * T.unitFoot .B) * hA +
      (T.unitFoot .C * T.unitFoot .D) * hB +
      (T.unitFoot .B * T.unitFoot .D * star (T.unitFoot .C) * T.unitFoot .C) * hA +
      (T.unitFoot .B * T.unitFoot .D) * hC +
      (T.unitFoot .B * T.unitFoot .C * star (T.unitFoot .D) * T.unitFoot .D) * hA +
      (T.unitFoot .B * T.unitFoot .C) * hD +
      (T.unitFoot .A * T.unitFoot .D * star (T.unitFoot .C) * T.unitFoot .C) * hB +
      (T.unitFoot .A * T.unitFoot .D) * hC +
      (T.unitFoot .A * T.unitFoot .C * star (T.unitFoot .D) * T.unitFoot .D) * hB +
      (T.unitFoot .A * T.unitFoot .C) * hD +
      (T.unitFoot .A * T.unitFoot .B * star (T.unitFoot .D) * T.unitFoot .D) * hC +
      (T.unitFoot .A * T.unitFoot .B) * hD
  have h3 : star T.symS3 * T.symS4 = T.symS1 := by
    have h := congrArg star h1
    simp only [star_mul', star_star] at h
    have hs4_inv : star T.symS4 * T.symS4 = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        hs4_norm, one_pow, Complex.ofReal_one]
    calc
      star T.symS3 * T.symS4 = (T.symS1 * star T.symS4) * T.symS4 := by rw [← h]
      _ = T.symS1 * (star T.symS4 * T.symS4) := by ring
      _ = T.symS1 := by rw [hs4_inv, mul_one]
  exact ⟨hs4_norm, (eq_div_iff hs4_ne).mpr h1, (eq_div_iff hs4_ne).mpr h2,
    (eq_div_iff hs4_ne).mpr h3⟩

theorem RigidTable.modeMultiplier_eq (T : RigidTable) (k : ℤ) :
    T.modeMultiplier k = -∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ k := rfl

theorem RigidTable.symS1_eq (T : RigidTable) :
    T.symS1 = T.unitFoot .A + T.unitFoot .B + T.unitFoot .C + T.unitFoot .D := rfl

theorem RigidTable.symS2_eq (T : RigidTable) :
    T.symS2 = T.unitFoot .A * T.unitFoot .B + T.unitFoot .A * T.unitFoot .C +
      T.unitFoot .A * T.unitFoot .D + T.unitFoot .B * T.unitFoot .C +
      T.unitFoot .B * T.unitFoot .D + T.unitFoot .C * T.unitFoot .D := rfl

theorem RigidTable.symS3_eq (T : RigidTable) :
    T.symS3 = T.unitFoot .A * T.unitFoot .B * T.unitFoot .C +
      T.unitFoot .A * T.unitFoot .B * T.unitFoot .D +
      T.unitFoot .A * T.unitFoot .C * T.unitFoot .D +
      T.unitFoot .B * T.unitFoot .C * T.unitFoot .D := rfl

theorem RigidTable.symS4_eq (T : RigidTable) :
    T.symS4 = T.unitFoot .A * T.unitFoot .B * T.unitFoot .C * T.unitFoot .D := rfl

theorem isoTrapezoidTable_radius (r α β : ℝ) (hr : 0 < r) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < Real.pi) :
    (isoTrapezoidTable r α β hr hα hαβ hβ).radius = r := rfl

theorem isoTrapezoidTable_foot_A (r α β : ℝ) (hr : 0 < r) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < Real.pi) :
    (isoTrapezoidTable r α β hr hα hαβ hβ).foot .A = r • rot α := rfl

theorem isoTrapezoidTable_foot_B (r α β : ℝ) (hr : 0 < r) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < Real.pi) :
    (isoTrapezoidTable r α β hr hα hαβ hβ).foot .B = r • rot (-α) := rfl

theorem isoTrapezoidTable_foot_C (r α β : ℝ) (hr : 0 < r) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < Real.pi) :
    (isoTrapezoidTable r α β hr hα hαβ hβ).foot .C = r • rot (-β) := rfl

theorem isoTrapezoidTable_foot_D (r α β : ℝ) (hr : 0 < r) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < Real.pi) :
    (isoTrapezoidTable r α β hr hα hαβ hβ).foot .D = r • rot β := rfl

theorem isoTrapezoidTable_τ (r α β : ℝ) (hr : 0 < r) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < Real.pi) :
    (isoTrapezoidTable r α β hr hα hαβ hβ).τ = Real.sin β / (Real.sin α + Real.sin β) := rfl

theorem isoTrapezoidTable_μ (r α β : ℝ) (hr : 0 < r) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < Real.pi) :
    (isoTrapezoidTable r α β hr hα hαβ hβ).μ = Real.sin β / (Real.sin α + Real.sin β) := rfl

theorem hexagonalRigidTable_radius : hexagonalRigidTable.radius = 1 := rfl
theorem hexagonalRigidTable_foot_A : hexagonalRigidTable.foot .A = rot 0 := rfl
theorem hexagonalRigidTable_foot_B : hexagonalRigidTable.foot .B = rot (Real.pi / 3) := rfl
theorem hexagonalRigidTable_foot_C : hexagonalRigidTable.foot .C = rot (2 * Real.pi / 3) := rfl
theorem hexagonalRigidTable_foot_D : hexagonalRigidTable.foot .D = rot Real.pi := rfl
theorem hexagonalRigidTable_τ : hexagonalRigidTable.τ = 1 / 3 := rfl
theorem hexagonalRigidTable_μ : hexagonalRigidTable.μ = 2 / 3 := rfl

end Papers.arxiv_2004_09260
