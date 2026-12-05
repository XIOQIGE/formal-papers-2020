module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim M. Ali, Amr Guaily, "Dual perspective
   method for solving the point in a polygon problem", arXiv:2012.05001,
   https://arxiv.org/abs/2012.05001. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.NumberTheory.Niven

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circular-Sectors Grid Intersections (Section 3) and Timing Formula (Section 4)

This module formalizes:
1. Niven's theorem for the tangent function (`main.tex:199`, citing Calcut [8]), derived directly
   from Mathlib's `niven` (`Mathlib.NumberTheory.Niven`).
2. The exact grid-line / radial-segment intersection analysis for the circular-sectors test polygon
   (Section 3, Equations (3)–(6), `eqn:grideqn`, `eqn:segeqn`, `eqn:alphaqn`, `eqn:gamma`,
   `main.tex:183-204`): among the 72 five-degree rays $\theta = \beta \pi / 36$, a ray meets the
   discretized $201 \times 201$ background grid $x, y \in \{-5 + 0.05(\alpha - 1)\}$ inside the
   annulus $1 \le x^2 + y^2 \le 16$ if and only if $9 \mid \beta$, i.e. $\theta = \gamma \pi / 4$
   ($\gamma = 0, \dots, 7$).
3. The averaged single-query runtime formula (Section 4, Equation (7), `eqn:time`, `main.tex:211`).

## Main results

* `Papers.arxiv_2012_05001.niven_tan`: for $q \in \mathbb{Q}$ with $\cos(q\pi) \ne 0$, if
  $\tan(q\pi) \in \mathbb{Q}$ then $\tan(q\pi) \in \{-1, 0, 1\}$.
* `Papers.arxiv_2012_05001.tan_rat_pi_iff`: for $q \in \mathbb{Q}$ with $\cos(q\pi) \ne 0$,
  $\tan(q\pi) \in \mathbb{Q} \iff 4q \in \mathbb{Z}$.
* `Papers.arxiv_2012_05001.sector_ray_meets_annulus_grid_iff`: exact characterization of the
  on-polygon radial grid intersections of Equations (3)–(6) (`main.tex:183-204`).
* `Papers.arxiv_2012_05001.singleQueryTime_eq_sum`: Equation (7) (`main.tex:211`).
-/

public section

namespace Papers.arxiv_2012_05001

/-! ### Niven's theorem for the tangent function (`main.tex:199`, citing Calcut [8]) -/

/-- No rational number has square equal to `3`. -/
private theorem rat_sq_ne_three (r : ℚ) : r ^ 2 ≠ 3 := by
  intro h
  have hnum : (r.num : ℚ) = r * (r.den : ℚ) := r.mul_den_eq_num.symm
  have hsq_q : (r.num : ℚ) ^ 2 = 3 * (r.den : ℚ) ^ 2 := by
    rw [hnum, mul_pow, h]
  have hsq_z : r.num ^ 2 = 3 * (r.den : ℤ) ^ 2 := by exact_mod_cast hsq_q
  have hsq_n : r.num.natAbs ^ 2 = 3 * r.den ^ 2 := by
    have : ((r.num.natAbs ^ 2 : ℕ) : ℤ) = ((3 * r.den ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs]
      exact hsq_z
    exact_mod_cast this
  have h3_num : 3 ∣ r.num.natAbs := by
    have hprime : Nat.Prime 3 := by decide
    have hdvd : 3 ∣ r.num.natAbs ^ 2 := ⟨r.den ^ 2, hsq_n⟩
    exact hprime.dvd_of_dvd_pow hdvd
  obtain ⟨k, hk⟩ := h3_num
  have h3_den_sq : 3 ∣ r.den ^ 2 := by
    refine ⟨k ^ 2, ?_⟩
    have : 9 * k ^ 2 = 3 * r.den ^ 2 := by
      calc 9 * k ^ 2 = (3 * k) ^ 2 := by ring
        _ = r.num.natAbs ^ 2 := by rw [← hk]
        _ = 3 * r.den ^ 2 := hsq_n
    omega
  have h3_den : 3 ∣ r.den := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3_den_sq
  have hgcd : 3 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd ⟨k, hk⟩ h3_den
  rw [r.reduced] at hgcd
  omega

/-- Double-angle cosine identity in terms of tangent:
$\cos(2\theta) = (1 - \tan^2\theta) / (1 + \tan^2\theta)$ whenever $\cos\theta \ne 0$. -/
theorem cos_two_mul_eq_of_tan {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    Real.cos (2 * θ) = (1 - (Real.tan θ) ^ 2) / (1 + (Real.tan θ) ^ 2) := by
  rw [Real.cos_two_mul, Real.tan_eq_sin_div_cos, div_pow]
  have hsq : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hcos2 : Real.cos θ ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  have hdenom : 1 + Real.sin θ ^ 2 / Real.cos θ ^ 2 ≠ 0 := by positivity
  rw [eq_div_iff hdenom]
  field_simp [hcos2]
  linear_combination 2 * Real.cos θ ^ 2 * hsq

/-- **Niven's theorem for tangent** (`main.tex:199`): for any rational multiple $q\pi$ with
$\cos(q\pi) \ne 0$, if $\tan(q\pi) \in \mathbb{Q}$ then $\tan(q\pi) \in \{-1, 0, 1\}$. -/
theorem niven_tan {q : ℚ} (hcos : Real.cos (q * Real.pi) ≠ 0)
    (htan : ∃ r : ℚ, Real.tan (q * Real.pi) = r) :
    Real.tan (q * Real.pi) ∈ ({-1, 0, 1} : Set ℝ) := by
  obtain ⟨r, hr⟩ := htan
  have hcos2 : Real.cos (((2 * q : ℚ) : ℝ) * Real.pi) =
      (((1 - r ^ 2) / (1 + r ^ 2) : ℚ) : ℝ) := by
    have h2 : (((2 * q : ℚ) : ℝ) * Real.pi) = 2 * ((q : ℝ) * Real.pi) := by push_cast; ring
    rw [h2, cos_two_mul_eq_of_tan hcos, hr]
    push_cast
    rfl
  have hniv := niven (θ := ((2 * q : ℚ) : ℝ) * Real.pi) ⟨2 * q, rfl⟩
    ⟨(1 - r ^ 2) / (1 + r ^ 2), hcos2⟩
  rw [hcos2] at hniv
  have hpos : (0 : ℚ) < 1 + r ^ 2 := by positivity
  have hne : (1 + r ^ 2 : ℚ) ≠ 0 := hpos.ne'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hniv ⊢
  rw [hr]
  rcases hniv with h | h | h | h | h
  · exfalso
    have hq : (1 - r ^ 2) / (1 + r ^ 2) = -1 := by exact_mod_cast h
    have hmul := (div_eq_iff hne).mp hq
    linarith
  · exfalso
    have hq : (1 - r ^ 2) / (1 + r ^ 2) = -1 / 2 := by
      have hr' : (((1 - r ^ 2) / (1 + r ^ 2) : ℚ) : ℝ) = ((-1 / 2 : ℚ) : ℝ) := by
        simpa using h
      exact_mod_cast hr'
    have hmul := (div_eq_iff hne).mp hq
    exact rat_sq_ne_three r (by linarith)
  · have hq : (1 - r ^ 2) / (1 + r ^ 2) = 0 := by exact_mod_cast h
    have hmul : 1 - r ^ 2 = 0 := by simpa [hne] using hq
    have hfac : (r - 1) * (r + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hr1 | hrn1
    · right; right; exact_mod_cast sub_eq_zero.mp hr1
    · left; exact_mod_cast eq_neg_of_add_eq_zero_left hrn1
  · exfalso
    have hq : (1 - r ^ 2) / (1 + r ^ 2) = 1 / 2 := by
      have hr' : (((1 - r ^ 2) / (1 + r ^ 2) : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by
        simpa using h
      exact_mod_cast hr'
    have hmul := (div_eq_iff hne).mp hq
    have hsq3 : (3 * r) ^ 2 = 3 := by nlinarith
    exact rat_sq_ne_three (3 * r) hsq3
  · have hq : (1 - r ^ 2) / (1 + r ^ 2) = 1 := by exact_mod_cast h
    have hmul := (div_eq_iff hne).mp hq
    have hr0 : r = 0 := by
      have : r ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp this
    right; left; exact_mod_cast hr0

/-- If $q \in \mathbb{Q}$ has $\cos(q\pi) \ne 0$ and $\tan(q\pi) \in \mathbb{Q}$, then $4q \in
\mathbb{Z}$. -/
theorem niven_tan_four_mul_int {q : ℚ} (hcos : Real.cos (q * Real.pi) ≠ 0)
    (htan : ∃ r : ℚ, Real.tan (q * Real.pi) = r) :
    ∃ m : ℤ, (4 : ℚ) * q = m := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmem := niven_tan hcos htan
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with hneg | hzero | hone
  · have hsin_eq : Real.sin (q * Real.pi) = -Real.cos (q * Real.pi) := by
      rw [Real.tan_eq_sin_div_cos, div_eq_iff hcos] at hneg
      linarith
    have hsin0 : Real.sin (q * Real.pi + Real.pi / 4) = 0 := by
      rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four, hsin_eq]
      ring
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    refine ⟨4 * k - 1, ?_⟩
    have hr : ((4 : ℚ) * q : ℝ) = ((4 * k - 1 : ℤ) : ℝ) := by
      have hfactor : ((4 * (q : ℝ) - (4 * (k : ℝ) - 1)) * Real.pi) = 0 := by linarith
      have hsub0 : 4 * (q : ℝ) - (4 * (k : ℝ) - 1) = 0 :=
        (mul_eq_zero.mp hfactor).resolve_right hpi
      push_cast
      linarith
    exact_mod_cast hr
  · have hsin0 : Real.sin (q * Real.pi) = 0 := by
      rw [Real.tan_eq_sin_div_cos, div_eq_zero_iff] at hzero
      exact hzero.resolve_right hcos
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    refine ⟨4 * k, ?_⟩
    have hr : ((4 : ℚ) * q : ℝ) = ((4 * k : ℤ) : ℝ) := by
      have hfactor : ((q : ℝ) - k) * Real.pi = 0 := by linarith
      have hsub0 : (q : ℝ) - k = 0 := (mul_eq_zero.mp hfactor).resolve_right hpi
      push_cast
      linarith
    exact_mod_cast hr
  · have hsin_eq : Real.sin (q * Real.pi) = Real.cos (q * Real.pi) := by
      rw [Real.tan_eq_sin_div_cos, div_eq_iff hcos] at hone
      linarith
    have hsin0 : Real.sin (q * Real.pi - Real.pi / 4) = 0 := by
      rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four, hsin_eq]
      ring
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    refine ⟨4 * k + 1, ?_⟩
    have hr : ((4 : ℚ) * q : ℝ) = ((4 * k + 1 : ℤ) : ℝ) := by
      have hfactor : ((4 * (q : ℝ) - (4 * (k : ℝ) + 1)) * Real.pi) = 0 := by linarith
      have hsub0 : 4 * (q : ℝ) - (4 * (k : ℝ) + 1) = 0 :=
        (mul_eq_zero.mp hfactor).resolve_right hpi
      push_cast
      linarith
    exact_mod_cast hr

/-- Complete rationality criterion for $\tan(q\pi)$ ($q \in \mathbb{Q}$, $\cos(q\pi) \ne 0$):
$\tan(q\pi) \in \mathbb{Q} \iff 4q \in \mathbb{Z}$. -/
theorem tan_rat_pi_iff {q : ℚ} (hcos : Real.cos (q * Real.pi) ≠ 0) :
    (∃ r : ℚ, Real.tan (q * Real.pi) = r) ↔ ∃ m : ℤ, (4 : ℚ) * q = m := by
  refine ⟨niven_tan_four_mul_int hcos, ?_⟩
  rintro ⟨m, hm⟩
  have hq : (q : ℝ) * Real.pi = ((m : ℝ) / 4) * Real.pi := by
    have hqr : (q : ℝ) = (m : ℝ) / 4 := by
      have : (4 : ℝ) * (q : ℝ) = (m : ℝ) := by exact_mod_cast hm
      linarith
    rw [hqr]
  have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  set k : ℤ := m / 4
  have hdiv : m = 4 * k + m % 4 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · refine ⟨0, ?_⟩
    rw [hq, hdiv, h0]
    push_cast
    have : ((4 * (k : ℝ) + 0) / 4) * Real.pi = (k : ℝ) * Real.pi := by ring
    rw [this, Real.tan_int_mul_pi]
  · refine ⟨1, ?_⟩
    rw [hq, hdiv, h1]
    push_cast
    have : ((4 * (k : ℝ) + 1) / 4) * Real.pi = Real.pi / 4 + (k : ℝ) * Real.pi := by ring
    rw [this, Real.tan_add_int_mul_pi, Real.tan_pi_div_four]
  · exfalso
    apply hcos
    rw [hq, hdiv, h2]
    push_cast
    have : ((4 * (k : ℝ) + 2) / 4) * Real.pi = Real.pi / 2 + (k : ℝ) * Real.pi := by ring
    rw [this, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
  · refine ⟨-1, ?_⟩
    rw [hq, hdiv, h3]
    push_cast
    have : ((4 * (k : ℝ) + 3) / 4) * Real.pi = -(Real.pi / 4) + ((k + 1 : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [this, Real.tan_add_int_mul_pi, Real.tan_neg, Real.tan_pi_div_four]

/-- Precision note for `main.tex:199` ("except for $r = 4$"): for $r = 1$ (integer multiples of
$\pi$), $\tan(k\pi / 1) = 0$ is also rational. -/
theorem tan_pi_div_one_rational (k : ℤ) :
    ∃ r : ℚ, Real.tan ((k : ℝ) * Real.pi / 1) = r :=
  ⟨0, by simp [Real.tan_int_mul_pi]⟩

/-! ### Section 3 Equations (3)–(6): Circular-sectors polygon grid intersections -/

/-- Background grid coordinate $x = -5.0 + 0.05(\alpha - 1)$ for $\alpha \in \{1, \dots, 201\}$
(Equation (3), `eqn:grideqn`, `main.tex:184`). -/
noncomputable def gridCoord (α : ℕ) : ℝ :=
  -5 + (1 / 20 : ℝ) * ((α : ℝ) - 1)

/-- Rational value of `gridCoord α`. -/
def gridCoordQ (α : ℕ) : ℚ :=
  -5 + (1 / 20 : ℚ) * ((α : ℚ) - 1)

theorem gridCoord_eq_ratCast (α : ℕ) : gridCoord α = (gridCoordQ α : ℝ) := by
  simp only [gridCoord, gridCoordQ]
  push_cast
  rfl

/-- Five-degree sector angle $\theta = \beta \pi / 36$ for $\beta \in \{0, \dots, 71\}$
(`main.tex:189`). -/
noncomputable def sectorAngle (β : ℕ) : ℝ :=
  (β : ℝ) * Real.pi / 36

/-- Equation (5) (`eqn:alphaqn`, `main.tex:196`): substituting Equation (3) into Equation (4)
$y = x \tan(\beta\pi/36)$ yields $\alpha = 101 + 20y / \tan(\beta\pi/36)$ whenever
$\tan(\beta\pi/36) \ne 0$. -/
theorem alpha_eq_of_grid_and_seg {α β : ℕ} {y : ℝ}
    (htan : Real.tan (sectorAngle β) ≠ 0)
    (hy : y = gridCoord α * Real.tan (sectorAngle β)) :
    (α : ℝ) = 101 + 20 * y / Real.tan (sectorAngle β) := by
  rw [hy, gridCoord]
  field_simp [htan]
  ring

/-- Any nonzero rational point $(x, y) \in \mathbb{Q}^2 \setminus \{(0, 0)\}$ lying on a
five-degree line $x \sin(\beta\pi/36) = y \cos(\beta\pi/36)$ forces $9 \mid \beta$. -/
theorem nine_dvd_of_rational_on_sector_line {β : ℕ} {x y : ℚ} (hxy : x ≠ 0 ∨ y ≠ 0)
    (hcol : (x : ℝ) * Real.sin (sectorAngle β) = (y : ℝ) * Real.cos (sectorAngle β)) :
    9 ∣ β := by
  by_cases hcos : Real.cos (sectorAngle β) = 0
  · rw [← Real.sin_pi_div_two_sub] at hcos
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hcos
    rw [sectorAngle] at hk
    have hfactor : (((β : ℝ) - (18 - 36 * (k : ℝ))) * Real.pi) = 0 := by linarith
    have hlin : (β : ℝ) = 18 - 36 * (k : ℝ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right Real.pi_ne_zero)
    have hz : (β : ℤ) = 18 - 36 * k := by exact_mod_cast hlin
    have hdvd_z : (9 : ℤ) ∣ (β : ℤ) := ⟨2 - 4 * k, by omega⟩
    exact Int.ofNat_dvd.mp hdvd_z
  · have hx : x ≠ 0 := by
      intro hx0
      rw [hx0, Rat.cast_zero, zero_mul] at hcol
      have hy0 : (y : ℝ) = 0 := (mul_eq_zero.mp hcol.symm).resolve_right hcos
      have hyq : y = 0 := by exact_mod_cast hy0
      exact hxy.elim (· hx0) (· hyq)
    have hxr : (x : ℝ) ≠ 0 := by exact_mod_cast hx
    have htan : Real.tan (((β / 36 : ℚ) : ℝ) * Real.pi) = ((y / x : ℚ) : ℝ) := by
      have hang : (((β / 36 : ℚ) : ℝ) * Real.pi) = sectorAngle β := by
        rw [sectorAngle]; push_cast; ring
      rw [hang, Real.tan_eq_sin_div_cos, Rat.cast_div, div_eq_div_iff hcos hxr]
      linarith
    have hcos' : Real.cos (((β / 36 : ℚ) : ℝ) * Real.pi) ≠ 0 := by
      have hang : (((β / 36 : ℚ) : ℝ) * Real.pi) = sectorAngle β := by
        rw [sectorAngle]; push_cast; ring
      rwa [hang]
    obtain ⟨m, hm⟩ := niven_tan_four_mul_int hcos' ⟨y / x, htan⟩
    have hz : (β : ℤ) = 9 * m := by
      have hq : (β : ℚ) = 9 * (m : ℚ) := by linarith
      exact_mod_cast hq
    exact Int.ofNat_dvd.mp ⟨m, hz⟩

/-- **Exact circular-sectors grid-intersection characterization** (Section 3, Equations (3)–(6),
`main.tex:183-204`): among the 72 five-degree rays $\theta = \beta \pi / 36$ ($\beta \in
\mathrm{Fin}\,72$), a ray intersects the $201 \times 201$ grid
$x = -5 + 0.05(\alpha - 1),\; y = -5 + 0.05(\delta - 1)$ in the annulus $1 \le x^2 + y^2 \le 16$
if and only if $\beta = 9\gamma$ for some $\gamma \in \mathrm{Fin}\,8$ (i.e. $\theta =
\gamma\pi/4$). -/
theorem sector_ray_meets_annulus_grid_iff (β : Fin 72) :
    (∃ α δ : ℕ, 1 ≤ α ∧ α ≤ 201 ∧ 1 ≤ δ ∧ δ ≤ 201 ∧
      1 ≤ gridCoord α ^ 2 + gridCoord δ ^ 2 ∧
      gridCoord α ^ 2 + gridCoord δ ^ 2 ≤ 16 ∧
      gridCoord α * Real.sin (sectorAngle β) = gridCoord δ * Real.cos (sectorAngle β)) ↔
    ∃ γ : Fin 8, (β : ℕ) = 9 * (γ : ℕ) := by
  constructor
  · rintro ⟨α, δ, _, _, _, _, hrad_lo, _, hcol⟩
    have hne : gridCoordQ α ≠ 0 ∨ gridCoordQ δ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hx0 : gridCoord α = 0 := by rw [gridCoord_eq_ratCast, hboth.1]; simp
      have hy0 : gridCoord δ = 0 := by rw [gridCoord_eq_ratCast, hboth.2]; simp
      rw [hx0, hy0] at hrad_lo
      norm_num at hrad_lo
    rw [gridCoord_eq_ratCast, gridCoord_eq_ratCast] at hcol
    obtain ⟨k, hk⟩ := nine_dvd_of_rational_on_sector_line hne hcol
    have hk_lt : k < 8 := by omega
    exact ⟨⟨k, hk_lt⟩, hk⟩
  · rintro ⟨γ, hβ⟩
    have hangle : sectorAngle β = ((γ : ℕ) : ℝ) * Real.pi / 4 := by
      rw [sectorAngle, hβ]
      push_cast
      ring
    fin_cases γ
    · refine ⟨141, 101, by omega, by omega, by omega, by omega,
        by norm_num [gridCoord], by norm_num [gridCoord], ?_⟩
      rw [hangle]; norm_num [gridCoord]
    · refine ⟨141, 141, by omega, by omega, by omega, by omega,
        by norm_num [gridCoord], by norm_num [gridCoord], ?_⟩
      rw [hangle]
      have h1 : ((((⟨1, by omega⟩ : Fin 8) : ℕ) : ℝ) * Real.pi / 4) = Real.pi / 4 := by
        simp
      rw [h1, Real.sin_pi_div_four, Real.cos_pi_div_four]
    · refine ⟨101, 141, by omega, by omega, by omega, by omega,
        by norm_num [gridCoord], by norm_num [gridCoord], ?_⟩
      rw [hangle]
      have h2 : ((((⟨2, by omega⟩ : Fin 8) : ℕ) : ℝ) * Real.pi / 4) = Real.pi / 2 := by
        simp; ring
      rw [h2, Real.sin_pi_div_two, Real.cos_pi_div_two]
      norm_num [gridCoord]
    · refine ⟨61, 141, by omega, by omega, by omega, by omega,
        by norm_num [gridCoord], by norm_num [gridCoord], ?_⟩
      rw [hangle]
      have h3 : ((((⟨3, by omega⟩ : Fin 8) : ℕ) : ℝ) * Real.pi / 4) =
          Real.pi - Real.pi / 4 := by simp; ring
      rw [h3, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
      norm_num [gridCoord]
    · refine ⟨61, 101, by omega, by omega, by omega, by omega,
        by norm_num [gridCoord], by norm_num [gridCoord], ?_⟩
      rw [hangle]
      have h4 : ((((⟨4, by omega⟩ : Fin 8) : ℕ) : ℝ) * Real.pi / 4) = Real.pi := by simp
      rw [h4, Real.sin_pi, Real.cos_pi]
      norm_num [gridCoord]
    · refine ⟨61, 61, by omega, by omega, by omega, by omega,
        by norm_num [gridCoord], by norm_num [gridCoord], ?_⟩
      rw [hangle]
      have h5 : ((((⟨5, by omega⟩ : Fin 8) : ℕ) : ℝ) * Real.pi / 4) =
          Real.pi / 4 + Real.pi := by simp; ring
      rw [h5, Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_four, Real.cos_pi_div_four]
    · refine ⟨101, 61, by omega, by omega, by omega, by omega,
        by norm_num [gridCoord], by norm_num [gridCoord], ?_⟩
      rw [hangle]
      have h6 : ((((⟨6, by omega⟩ : Fin 8) : ℕ) : ℝ) * Real.pi / 4) =
          Real.pi / 2 + Real.pi := by simp; ring
      rw [h6, Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
      norm_num [gridCoord]
    · refine ⟨141, 61, by omega, by omega, by omega, by omega,
        by norm_num [gridCoord], by norm_num [gridCoord], ?_⟩
      rw [hangle]
      have h7 : ((((⟨7, by omega⟩ : Fin 8) : ℕ) : ℝ) * Real.pi / 4) =
          2 * Real.pi - Real.pi / 4 := by simp; ring
      rw [h7, Real.sin_two_pi_sub, Real.cos_two_pi_sub, Real.sin_pi_div_four,
        Real.cos_pi_div_four]
      norm_num [gridCoord]

/-- For non-vertical multiples $\gamma \in \mathrm{Fin}\,8 \setminus \{2, 6\}$, the singularity-free
ray equation $x \sin(\gamma\pi/4) = y \cos(\gamma\pi/4)$ is equivalent to Equation (6)
$y = x \tan(\gamma\pi/4)$ (`eqn:gamma`, `main.tex:201`). -/
theorem sector_line_eq_tan_iff {γ : Fin 8} (hγ2 : γ ≠ 2) (hγ6 : γ ≠ 6) (x y : ℝ) :
    x * Real.sin (((γ : ℕ) : ℝ) * Real.pi / 4) = y * Real.cos (((γ : ℕ) : ℝ) * Real.pi / 4) ↔
      y = x * Real.tan (((γ : ℕ) : ℝ) * Real.pi / 4) := by
  have hcos : Real.cos (((γ : ℕ) : ℝ) * Real.pi / 4) ≠ 0 := by
    fin_cases γ
    · norm_num
    · have h1 : ((((⟨1, by omega⟩ : Fin 8) : ℕ) : ℝ) * Real.pi / 4) = Real.pi / 4 := by simp
      rw [h1, Real.cos_pi_div_four]; positivity
    · exact absurd rfl hγ2
    · have h3 : ((((⟨3, by omega⟩ : Fin 8) : ℕ) : ℝ) * Real.pi / 4) =
          Real.pi - Real.pi / 4 := by simp; ring
      rw [h3, Real.cos_pi_sub, Real.cos_pi_div_four]
      have : 0 < Real.sqrt 2 / 2 := by positivity
      linarith
    · have h4 : ((((⟨4, by omega⟩ : Fin 8) : ℕ) : ℝ) * Real.pi / 4) = Real.pi := by simp
      rw [h4, Real.cos_pi]; norm_num
    · have h5 : ((((⟨5, by omega⟩ : Fin 8) : ℕ) : ℝ) * Real.pi / 4) =
          Real.pi / 4 + Real.pi := by simp; ring
      rw [h5, Real.cos_add_pi, Real.cos_pi_div_four]
      have : 0 < Real.sqrt 2 / 2 := by positivity
      linarith
    · exact absurd rfl hγ6
    · have h7 : ((((⟨7, by omega⟩ : Fin 8) : ℕ) : ℝ) * Real.pi / 4) =
          2 * Real.pi - Real.pi / 4 := by simp; ring
      rw [h7, Real.cos_two_pi_sub, Real.cos_pi_div_four]; positivity
  rw [Real.tan_eq_sin_div_cos, mul_div_assoc', eq_div_iff hcos, eq_comm]

/-! ### Section 4 Equation (7): Timing average identity (`eqn:time`, `main.tex:211`) -/

/-- Averaged total time $T_o = \frac{1}{10} \sum_{j=1}^{10} T_j$ across ten repeated experiments
(`main.tex:209`). -/
noncomputable def avgTotalTime (T_runs : Fin 10 → ℝ) : ℝ :=
  (∑ j : Fin 10, T_runs j) / 10

/-- Duration $T = T_o / (z Q^2)$ of solving a single point-in-polygon query
(Equation (7), `eqn:time`, `main.tex:211`). -/
noncomputable def singleQueryTime (T_runs : Fin 10 → ℝ) (z Q : ℕ) : ℝ :=
  avgTotalTime T_runs / ((z : ℝ) * (Q : ℝ) ^ 2)

/-- Equation (7) (`eqn:time`, `main.tex:211`):
$T = \frac{T_o}{z Q^2} = \left(\sum_{j=1}^{10} T_j\right) / (10 z Q^2)$. -/
theorem singleQueryTime_eq_sum (T_runs : Fin 10 → ℝ) (z Q : ℕ) :
    singleQueryTime T_runs z Q = (∑ j : Fin 10, T_runs j) / (10 * (z : ℝ) * (Q : ℝ) ^ 2) := by
  rw [singleQueryTime, avgTotalTime, div_div, mul_assoc]

end Papers.arxiv_2012_05001
