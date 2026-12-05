module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaijong Hwang, Christoph A. Marx, Joseph Seaward, Svetlana Jitomirskaya, and Maxim Olshanii,
"Growth of the Wang-Casati-Prosen counter in an integrable billiard", arXiv:2011.09467 (v4),
https://arxiv.org/abs/2011.09467, DOI: https://doi.org/10.21468/SciPostPhys.14.2.017. Original
paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2011_09467.Defs
public import PaperLib.Dynamics.Billiard.PlanarReflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Right-Triangular Billiard Reflections and Unfolded `45° : 45° : 90°` Grid Tiling

This module formalizes the geometric billiard reflections and the `45° : 45° : 90°` square-grid
reflection tiling from Sections 2 and 4 (Figures 1 and 2) of Hwang, Marx, Seaward, Jitomirskaya,
and Olshanii (`arXiv:2011.09467v4`).

## Main declarations

- `BilliardEvent`, `unitDir`, `wallTangent`, `reflectAngle`, `planarNormRefl_wallTangent_unitDir`,
  `billiardAngle`, `signedInitAngle`, `signedInitAngle_mem`, `wcpCounter`,
  `billiardAngle_eq_wcpCounter_mul_add`: collision event alphabet `{L, R, C}`, 2D specular
  reflection via `Dynamics.planarNormRefl`, velocity orientation law
  `θ_i = K_i αtilde + s_i`, and the Wang–Casati–Prosen integer counter `K_i` (Eq. (1)).
- `billiardAngleOfSlope`, `billiardSlopeOfAngle`, `billiardAngleOfSlope_mem_and_slope`: conversion
  between billiard velocity angles `θ₀ ∈ [π / 4, π / 2)` and rotational shift `σ = tan(θ₀ - π / 4)`.
- `diagPosWall`, `diagNegWall`, `fundTriangle`, `reflectVertGrid`, `reflectHorizGrid`,
  `reflectDiagPosGrid`, `reflectDiagNegGrid`: the `45° : 45° : 90°` square-grid reflection tiling
  of `ℝ × ℝ` and exact mirror-reflection invariance of all `L`/`R`/`C` wall labels.
- `rayPos`, `IsNonSingularRay`, `countable_singularRaySet`, `volume_singularRaySet_eq_zero`:
  straight-line unfolded trajectory `p(u) = (u, 1 - σ + x₀ + σ u)` and Lebesgue-nullity of the
  countable set of rays hitting grid vertices or square centers.
- `geomStripCrossings`, `geomStripEvents`, `geomPrefixEvents`, `geomBilliardEvents`,
  `geomStripEvents_of_lt`, `geomStripEvents_of_gt`: exact derivation of the 4-collision
  `[R/L, C, L/R, C]` and 3-collision `[L/R, R/L, C]` fragments directly from the geometric
  ray-tiling intersections inside each vertical strip `(j, j + 1]`.

## Source correspondence

- `Hwang_counter_to_arXiv_V12.tex` (`arXiv:2011.09467v4`):
  - Section 2 (Figure 1, lines 173–263, Eq. (1)): `BilliardEvent`, `unitDir`, `wallTangent`,
    `reflectAngle`, `planarNormRefl_wallTangent_unitDir`, `billiardAngle`, `signedInitAngle`,
    `signedInitAngle_mem`, `wcpCounter`, `billiardAngle_eq_wcpCounter_mul_add`.
  - Section 4 (Figure 2, lines 382–623, Eqs. (12)–(13)): `billiardAngleOfSlope`,
    `billiardSlopeOfAngle`, `billiardAngleOfSlope_mem_and_slope`, `diagPosWall`, `diagNegWall`,
    `fundTriangle`, `reflectVertGrid`, `reflectHorizGrid`, `reflectDiagPosGrid`,
    `reflectDiagNegGrid`, `rayPos`, `IsNonSingularRay`, `countable_singularRaySet`,
    `volume_singularRaySet_eq_zero`, `geomStripCrossings`, `geomStripEvents`,
    `geomPrefixEvents`, `geomBilliardEvents`, `geomStripEvents_of_lt`, `geomStripEvents_of_gt`.
-/

@[expose] public section

namespace Papers.arxiv_2011_09467

open MeasureTheory Dynamics

/-! ### Collision Events, 2D Specular Reflections, and `wcpCounter` -/

/-- Sides of a right-triangular billiard: vertical cathetus (`L`), horizontal cathetus (`R`),
and hypotenuse (`C`). -/
inductive BilliardEvent
  | L
  | R
  | C
  deriving DecidableEq, Repr, Inhabited

/-- Unit direction vector `(cos θ, sin θ)` at velocity angle `θ` in `ℝ × ℝ`. -/
noncomputable def unitDir (θ : ℝ) : ℝ × ℝ :=
  (Real.cos θ, Real.sin θ)

/-- Tangent direction vector of wall `e` in a right triangle whose hypotenuse makes angle
`αtilde / 2` with the horizontal cathetus `R`. -/
noncomputable def wallTangent (αtilde : ℝ) (e : BilliardEvent) : ℝ × ℝ :=
  match e with
  | .L => (0, 1)
  | .R => (1, 0)
  | .C => (Real.cos (αtilde / 2), Real.sin (αtilde / 2))

/-- Every wall tangent vector `wallTangent αtilde e` is nonzero. -/
theorem wallTangent_ne_zero (αtilde : ℝ) (e : BilliardEvent) : wallTangent αtilde e ≠ 0 := by
  cases e with
  | L => simp [wallTangent]
  | R => simp [wallTangent]
  | C =>
    intro h
    have h1 : Real.cos (αtilde / 2) = 0 := congrArg Prod.fst h
    have h2 : Real.sin (αtilde / 2) = 0 := congrArg Prod.snd h
    have hsq := Real.cos_sq_add_sin_sq (αtilde / 2)
    rw [h1, h2] at hsq
    norm_num at hsq

/-- Specular reflection of the velocity angle `θ` across wall `e` in a right triangle with acute
angle `αtilde / 2`. -/
noncomputable def reflectAngle (αtilde : ℝ) (e : BilliardEvent) (θ : ℝ) : ℝ :=
  match e with
  | .L => Real.pi - θ
  | .R => -θ
  | .C => αtilde - θ

/-- Exact 2D specular reflection law: `Dynamics.planarNormRefl (wallTangent αtilde e) (unitDir θ)`
equals `unitDir (reflectAngle αtilde e θ)`. -/
theorem planarNormRefl_wallTangent_unitDir (αtilde θ : ℝ) (e : BilliardEvent) :
    planarNormRefl (wallTangent αtilde e) (unitDir θ) = unitDir (reflectAngle αtilde e θ) := by
  cases e with
  | L =>
    ext
    · simp [wallTangent, unitDir, reflectAngle, planarNormRefl_fst, planarReflVec_fst,
        planarDot_apply, planarNormSq_apply]
    · simp only [wallTangent, unitDir, reflectAngle, planarNormRefl_snd, planarReflVec_snd,
        planarDot_apply, planarNormSq_apply, Real.sin_pi_sub]
      ring
  | R =>
    ext <;> simp [wallTangent, unitDir, reflectAngle]
  | C =>
    have hsq := Real.cos_sq_add_sin_sq (αtilde / 2)
    have hnorm : planarNormSq (wallTangent αtilde .C) = 1 := by
      simp [wallTangent, planarNormSq_apply]
    have hα : αtilde = 2 * (αtilde / 2) := by ring
    ext
    · rw [planarNormRefl_fst, hnorm, inv_one, one_mul, planarReflVec_fst]
      simp only [wallTangent, unitDir, reflectAngle, planarDot_apply, planarNormSq_apply,
        hsq, one_mul]
      conv_rhs => rw [hα, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul]
      ring
    · rw [planarNormRefl_snd, hnorm, inv_one, one_mul, planarReflVec_snd]
      simp only [wallTangent, unitDir, reflectAngle, planarDot_apply, planarNormSq_apply,
        hsq, one_mul]
      conv_rhs => rw [hα, Real.sin_sub, Real.cos_two_mul, Real.sin_two_mul]
      calc 2 * (Real.cos θ * Real.cos (αtilde / 2) +
            Real.sin θ * Real.sin (αtilde / 2)) * Real.sin (αtilde / 2) - Real.sin θ
          = 2 * Real.sin (αtilde / 2) * Real.cos (αtilde / 2) * Real.cos θ -
              (1 - 2 * Real.sin (αtilde / 2) ^ 2) * Real.sin θ := by ring
        _ = 2 * Real.sin (αtilde / 2) * Real.cos (αtilde / 2) * Real.cos θ -
              (2 * Real.cos (αtilde / 2) ^ 2 - 1) * Real.sin θ := by
              rw [show 1 - 2 * Real.sin (αtilde / 2) ^ 2 =
                2 * Real.cos (αtilde / 2) ^ 2 - 1 by linarith [hsq]]

/-- Velocity angle `θ_i` after `i` collisions along an event sequence
`events : ℕ → BilliardEvent`. -/
noncomputable def billiardAngle (αtilde θ₀ : ℝ) (events : ℕ → BilliardEvent) : ℕ → ℝ
  | 0 => θ₀
  | i + 1 => reflectAngle αtilde (events i) (billiardAngle αtilde θ₀ events i)

/-- Signed initial-angle offset `s_i` satisfying `θ_i = K_i * αtilde + s_i`. -/
noncomputable def signedInitAngle (θ₀ : ℝ) (events : ℕ → BilliardEvent) : ℕ → ℝ
  | 0 => θ₀
  | i + 1 =>
    match events i with
    | .L => Real.pi - signedInitAngle θ₀ events i
    | .R => -signedInitAngle θ₀ events i
    | .C => -signedInitAngle θ₀ events i

/-- After any number of reflections, `signedInitAngle θ₀ events i` agrees modulo `2π` with one of
`{θ₀, -θ₀, π - θ₀, -(π - θ₀)}`. -/
theorem signedInitAngle_mem (θ₀ : ℝ) (events : ℕ → BilliardEvent) (i : ℕ) :
    ∃ k : ℤ,
      signedInitAngle θ₀ events i = θ₀ + (k : ℝ) * (2 * Real.pi) ∨
      signedInitAngle θ₀ events i = -θ₀ + (k : ℝ) * (2 * Real.pi) ∨
      signedInitAngle θ₀ events i = (Real.pi - θ₀) + (k : ℝ) * (2 * Real.pi) ∨
      signedInitAngle θ₀ events i = -(Real.pi - θ₀) + (k : ℝ) * (2 * Real.pi) := by
  induction i with
  | zero => exact ⟨0, Or.inl (by simp [signedInitAngle])⟩
  | succ i ih =>
    rcases ih with ⟨k, h | h | h | h⟩ <;> simp only [signedInitAngle, h] <;> cases events i
    · refine ⟨-k, Or.inr (Or.inr (Or.inl ?_))⟩; push_cast; ring
    · refine ⟨-k, Or.inr (Or.inl ?_)⟩; push_cast; ring
    · refine ⟨-k, Or.inr (Or.inl ?_)⟩; push_cast; ring
    · refine ⟨1 - k, Or.inr (Or.inr (Or.inr ?_))⟩; push_cast; ring
    · refine ⟨-k, Or.inl ?_⟩; push_cast; ring
    · refine ⟨-k, Or.inl ?_⟩; push_cast; ring
    · refine ⟨-k, Or.inl ?_⟩; push_cast; ring
    · refine ⟨-k, Or.inr (Or.inr (Or.inr ?_))⟩; push_cast; ring
    · refine ⟨-k, Or.inr (Or.inr (Or.inr ?_))⟩; push_cast; ring
    · refine ⟨1 - k, Or.inr (Or.inl ?_)⟩; push_cast; ring
    · refine ⟨-k, Or.inr (Or.inr (Or.inl ?_))⟩; push_cast; ring
    · refine ⟨-k, Or.inr (Or.inr (Or.inl ?_))⟩; push_cast; ring

/-- Physical Wang–Casati–Prosen counter `K_i` (Eq. (1)): `K_0 = 0`, `K_{i+1} = -K_i + 1` on `C`
collisions, and `K_{i+1} = -K_i` on `L` or `R` collisions. -/
def wcpCounter (events : ℕ → BilliardEvent) : ℕ → ℤ
  | 0 => 0
  | i + 1 =>
    match events i with
    | .C => -wcpCounter events i + 1
    | _ => -wcpCounter events i

/-- Definitional base value `wcpCounter events 0 = 0`. -/
@[simp, grind =]
theorem wcpCounter_zero (events : ℕ → BilliardEvent) : wcpCounter events 0 = 0 := rfl

/-- One-step update of `wcpCounter` on a `C` collision. -/
@[simp, grind =]
theorem wcpCounter_succ_of_C {events : ℕ → BilliardEvent} {i : ℕ} (h : events i = .C) :
    wcpCounter events (i + 1) = -wcpCounter events i + 1 := by
  simp [wcpCounter, h]

/-- One-step update of `wcpCounter` on an `L` collision. -/
@[simp, grind =]
theorem wcpCounter_succ_of_L {events : ℕ → BilliardEvent} {i : ℕ} (h : events i = .L) :
    wcpCounter events (i + 1) = -wcpCounter events i := by
  simp [wcpCounter, h]

/-- One-step update of `wcpCounter` on an `R` collision. -/
@[simp, grind =]
theorem wcpCounter_succ_of_R {events : ℕ → BilliardEvent} {i : ℕ} (h : events i = .R) :
    wcpCounter events (i + 1) = -wcpCounter events i := by
  simp [wcpCounter, h]

/-- Exact velocity orientation decomposition `θ_i = K_i * αtilde + s_i` along any billiard
collision sequence. -/
theorem billiardAngle_eq_wcpCounter_mul_add (αtilde θ₀ : ℝ) (events : ℕ → BilliardEvent) (i : ℕ) :
    billiardAngle αtilde θ₀ events i =
      (wcpCounter events i : ℝ) * αtilde + signedInitAngle θ₀ events i := by
  induction i with
  | zero => simp [billiardAngle, signedInitAngle]
  | succ i ih =>
    simp only [billiardAngle, reflectAngle, wcpCounter, signedInitAngle, ih]
    cases events i <;> push_cast <;> ring

/-- Initial billiard velocity angle `θ₀ = π / 4 + arctan σ ∈ [π / 4, π / 2)` corresponding to
rotational shift `σ ∈ [0, 1)` in a `45° : 45° : 90°` right-triangular billiard. -/
noncomputable def billiardAngleOfSlope (σ : ℝ) : ℝ :=
  Real.pi / 4 + Real.arctan σ

/-- Rotational shift `σ = tan (θ₀ - π / 4)` associated with initial billiard velocity angle
`θ₀ ∈ [π / 4, π / 2)`. -/
noncomputable def billiardSlopeOfAngle (θ₀ : ℝ) : ℝ :=
  Real.tan (θ₀ - Real.pi / 4)

/-- For `σ ∈ [0, 1)`, `billiardAngleOfSlope σ` lies in `[π / 4, π / 2)` and recovers `σ` via
`billiardSlopeOfAngle (billiardAngleOfSlope σ) = σ`. -/
theorem billiardAngleOfSlope_mem_and_slope {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) :
    billiardAngleOfSlope σ ∈ Set.Ico (Real.pi / 4) (Real.pi / 2) ∧
      billiardSlopeOfAngle (billiardAngleOfSlope σ) = σ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [billiardAngleOfSlope]
    linarith [Real.arctan_nonneg.mpr hσ.1]
  · rw [billiardAngleOfSlope]
    have hlt : Real.arctan σ < Real.pi / 4 := by
      rw [← Real.arctan_one]
      exact Real.arctan_strictMono hσ.2
    linarith
  · rw [billiardSlopeOfAngle, billiardAngleOfSlope, add_sub_cancel_left, Real.tan_arctan]

/-! ### `45° : 45° : 90°` Square-Grid Reflection Tiling of `ℝ × ℝ` -/

/-- Fundamental `45° : 45° : 90°` right triangle in `[0, 1] × [0, 1]` with vertical hypotenuse `C`
on `u = 0` (`length = 1`) and legs `L` (`u = v`), `R` (`u + v = 1`). -/
def fundTriangle : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- Wall label on the `+45°` diagonal `u - v = j - k` inside unit cell `(j, k)`. -/
def diagPosWall (j k : ℤ) : BilliardEvent :=
  if Even (j + k) then .L else .R

/-- Wall label on the `-45°` diagonal `u + v = j + k + 1` inside unit cell `(j, k)`. -/
def diagNegWall (j k : ℤ) : BilliardEvent :=
  if Even (j + k) then .R else .L

/-- In any unit cell `(j, k)`, the `+45°` and `-45°` diagonal wall labels are distinct (`L ≠ R`). -/
theorem diagPosWall_ne_diagNegWall (j k : ℤ) : diagPosWall j k ≠ diagNegWall j k := by
  unfold diagPosWall diagNegWall
  split_ifs <;> decide

/-- Shifting vertically to cell `(j, k + 1)` flips the `-45°` diagonal label. -/
theorem diagNegWall_succ_snd (j k : ℤ) : diagNegWall j (k + 1) = diagPosWall j k := by
  unfold diagNegWall diagPosWall
  have hiff : Even (j + (k + 1)) ↔ ¬ Even (j + k) := by
    rw [show j + (k + 1) = (j + k) + 1 by ring, Int.even_add_one]
  by_cases he : Even (j + k)
  · have hne : ¬ Even (j + (k + 1)) := fun h ↦ hiff.mp h he
    simp [he, hne]
  · have he1 : Even (j + (k + 1)) := hiff.mpr he
    simp [he, he1]

/-- Mirror reflection across vertical `C`-line `u = m`. -/
def reflectVertGrid (m : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * (m : ℝ) - p.1, p.2)

/-- Mirror reflection across horizontal `C`-line `v = n`. -/
def reflectHorizGrid (n : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, 2 * (n : ℝ) - p.2)

/-- Mirror reflection across the `+45°` diagonal `u - v = j - k` of cell `(j, k)`. -/
def reflectDiagPosGrid (j k : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 + (j : ℝ) - (k : ℝ), p.1 - (j : ℝ) + (k : ℝ))

/-- Mirror reflection across the `-45°` diagonal `u + v = j + k + 1` of cell `(j, k)`. -/
def reflectDiagNegGrid (j k : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((j : ℝ) + (k : ℝ) + 1 - p.2, (j : ℝ) + (k : ℝ) + 1 - p.1)

/-- Vertical mirror reflection swaps the `+45°` diagonal of cell `(j, k)` with the `-45°`
diagonal of cell `(2 * m - 1 - j, k)` while preserving wall labels. -/
theorem reflectVertGrid_preserves_walls (m j k : ℤ) (p : ℝ × ℝ) :
    (p.1 - p.2 = (j : ℝ) - k ↔
      (reflectVertGrid m p).1 + (reflectVertGrid m p).2 =
        ((2 * m - 1 - j : ℤ) : ℝ) + (k : ℝ) + 1) ∧
    diagPosWall j k = diagNegWall (2 * m - 1 - j) k := by
  constructor
  · simp only [reflectVertGrid]
    push_cast
    constructor <;> intro h <;> linarith
  · unfold diagPosWall diagNegWall
    have hiff : Even (j + k) ↔ ¬ Even (2 * m - 1 - j + k) := by
      have hsum : (2 * m - 1 - j + k) + (j + k) = 2 * (m + k) - 1 := by ring
      rw [Int.even_iff, Int.even_iff]
      omega
    by_cases he : Even (j + k)
    · have hne : ¬ Even (2 * m - 1 - j + k) := hiff.mp he
      simp [he, hne]
    · have he' : Even (2 * m - 1 - j + k) := not_not.mp (not_iff_not.mpr hiff |>.mp he)
      simp [he, he']

/-- Horizontal mirror reflection swaps the `+45°` diagonal of cell `(j, k)` with the `-45°`
diagonal of cell `(j, 2 * n - 1 - k)` while preserving wall labels. -/
theorem reflectHorizGrid_preserves_walls (n j k : ℤ) (p : ℝ × ℝ) :
    (p.1 - p.2 = (j : ℝ) - k ↔
      (reflectHorizGrid n p).1 + (reflectHorizGrid n p).2 =
        (j : ℝ) + ((2 * n - 1 - k : ℤ) : ℝ) + 1) ∧
    diagPosWall j k = diagNegWall j (2 * n - 1 - k) := by
  constructor
  · simp only [reflectHorizGrid]
    push_cast
    constructor <;> intro h <;> linarith
  · unfold diagPosWall diagNegWall
    have hiff : Even (j + k) ↔ ¬ Even (j + (2 * n - 1 - k)) := by
      rw [Int.even_iff, Int.even_iff]
      omega
    by_cases he : Even (j + k)
    · have hne : ¬ Even (j + (2 * n - 1 - k)) := hiff.mp he
      simp [he, hne]
    · have he' : Even (j + (2 * n - 1 - k)) := not_not.mp (not_iff_not.mpr hiff |>.mp he)
      simp [he, he']

/-- Diagonal reflections preserve the square cell `(j, k)` and swap vertical/horizontal `C`-lines
while fixing their own diagonal and preserving the opposite diagonal. -/
theorem reflectDiagGrid_preserves_walls (j k : ℤ) (p : ℝ × ℝ) :
    (p.1 = (j : ℝ) ↔ (reflectDiagPosGrid j k p).2 = (k : ℝ)) ∧
    (p.1 + p.2 = (j : ℝ) + k + 1 ↔
      (reflectDiagPosGrid j k p).1 + (reflectDiagPosGrid j k p).2 = (j : ℝ) + k + 1) ∧
    (p.1 = (j : ℝ) ↔ (reflectDiagNegGrid j k p).2 = (k : ℝ) + 1) ∧
    (p.1 - p.2 = (j : ℝ) - k ↔
      (reflectDiagNegGrid j k p).1 - (reflectDiagNegGrid j k p).2 = (j : ℝ) - k) := by
  simp only [reflectDiagPosGrid, reflectDiagNegGrid]
  refine ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

/-! ### Straight-Line Ray, Non-Singularity, and Geometric Slab Crossings -/

/-- Straight-line unfolded billiard trajectory `p(u) = (u, 1 - σ + x₀ + σ u)` in `ℝ × ℝ`
parameterized by horizontal coordinate `u : ℝ`, with slope `σ = tan(θ₀ - π / 4)`. -/
noncomputable def rayPos (σ x₀ u : ℝ) : ℝ × ℝ :=
  (u, 1 - σ + x₀ + σ * u)

/-- Non-singularity predicate ensuring `rayPos σ x₀` avoids all integer grid vertices `(j, k)`
and all square centers `(j + 1/2, k + 1/2)` in the `45° : 45° : 90°` tiling. -/
def IsNonSingularRay (σ x₀ : ℝ) : Prop :=
  ∀ j : ℤ,
    (∀ k : ℤ, (rayPos σ x₀ (j : ℝ)).2 ≠ (k : ℝ)) ∧
    (∀ k : ℤ, (rayPos σ x₀ ((j : ℝ) + 1 / 2)).2 ≠ (k : ℝ) + 1 / 2)

/-- The set of singular initial heights `x₀` hitting a grid vertex or square center is
countable for every slope `σ : ℝ`. -/
theorem countable_singularRaySet (σ : ℝ) : Set.Countable {x₀ : ℝ | ¬ IsNonSingularRay σ x₀} := by
  let S₁ : Set ℝ := Set.range fun p : ℤ × ℤ ↦ (p.2 : ℝ) - (1 - σ + σ * (p.1 : ℝ))
  let S₂ : Set ℝ := Set.range fun p : ℤ × ℤ ↦
    (p.2 : ℝ) + 1 / 2 - (1 - σ + σ * ((p.1 : ℝ) + 1 / 2))
  have hsub : {x₀ : ℝ | ¬ IsNonSingularRay σ x₀} ⊆ S₁ ∪ S₂ := by
    intro x₀ hx₀
    simp only [Set.mem_ofPred_eq, IsNonSingularRay, not_forall, not_and, not_not] at hx₀
    rcases hx₀ with ⟨j, hj⟩
    by_cases h1 : ∃ k : ℤ, (rayPos σ x₀ (j : ℝ)).2 = (k : ℝ)
    · rcases h1 with ⟨k, hk⟩
      left
      refine ⟨(j, k), ?_⟩
      simp only [rayPos] at hk
      linarith
    · have h1' : ∀ k : ℤ, (rayPos σ x₀ (j : ℝ)).2 ≠ (k : ℝ) := fun k hk ↦ h1 ⟨k, hk⟩
      obtain ⟨k, hk⟩ := hj h1'
      right
      refine ⟨(j, k), ?_⟩
      simp only [rayPos] at hk
      linarith
  exact ((Set.countable_range _).union (Set.countable_range _)).mono hsub

/-- The set of singular initial heights `x₀` has Lebesgue measure `0` for every slope `σ : ℝ`. -/
theorem volume_singularRaySet_eq_zero (σ : ℝ) :
    volume {x₀ : ℝ | ¬ IsNonSingularRay σ x₀} = 0 :=
  (countable_singularRaySet σ).measure_zero volume

/-- Retain crossing pair `(t, e)` iff `t` lies in the open unit interval `(0, 1)`. -/
noncomputable def crossingIfInIoo (t : ℝ) (e : BilliardEvent) : List (ℝ × BilliardEvent) :=
  if 0 < t ∧ t < 1 then [(t, e)] else []

/-- Geometric wall crossings `(t, e)` of `rayPos σ x₀ (j + t)` (`t ∈ (0, 1]`) across the
horizontal `C`-line `v = k + 1`, the diagonals of cells `(j, k)` and `(j, k + 1)` (`k = ⌊y_j⌋`),
and the exit vertical `C`-line `u = j + 1`. -/
noncomputable def geomStripCrossings (σ x₀ : ℝ) (j : ℕ) : List (ℝ × BilliardEvent) :=
  let y := (rayPos σ x₀ (j : ℝ)).2
  let k : ℤ := ⌊y⌋
  let cHoriz := if σ = 0 then [] else crossingIfInIoo (((k : ℝ) + 1 - y) / σ) .C
  let cDiagPos0 :=
    if 1 - σ = 0 then [] else crossingIfInIoo ((y - (k : ℝ)) / (1 - σ)) (diagPosWall j k)
  let cDiagNeg0 :=
    if 1 + σ = 0 then [] else crossingIfInIoo (((k : ℝ) + 1 - y) / (1 + σ)) (diagNegWall j k)
  let cDiagPos1 :=
    if 1 - σ = 0 then []
    else crossingIfInIoo ((y - ((k : ℝ) + 1)) / (1 - σ)) (diagPosWall j (k + 1))
  let cDiagNeg1 :=
    if 1 + σ = 0 then []
    else crossingIfInIoo (((k : ℝ) + 2 - y) / (1 + σ)) (diagNegWall j (k + 1))
  cHoriz ++ cDiagPos0 ++ cDiagNeg0 ++ cDiagPos1 ++ cDiagNeg1 ++ [(1, .C)]

/-- Chronologically ordered geometric billiard collision fragment across the vertical strip
`u ∈ (j, j + 1]`. -/
noncomputable def geomStripEvents (σ x₀ : ℝ) (j : ℕ) : List BilliardEvent :=
  ((geomStripCrossings σ x₀ j).insertionSort (fun a b ↦ a.1 ≤ b.1)).map Prod.snd

/-- Definitional formula for `geomStripEvents σ x₀ j`. -/
theorem geomStripEvents_def (σ x₀ : ℝ) (j : ℕ) :
    geomStripEvents σ x₀ j =
      ((geomStripCrossings σ x₀ j).insertionSort (fun a b ↦ a.1 ≤ b.1)).map Prod.snd := rfl

/-- Prefix list of geometric collision events across the first `j` vertical strips `u ∈ (0, j]`. -/
noncomputable def geomPrefixEvents (σ x₀ : ℝ) : ℕ → List BilliardEvent
  | 0 => []
  | j + 1 => geomPrefixEvents σ x₀ j ++ geomStripEvents σ x₀ j

/-- Base case `geomPrefixEvents σ x₀ 0 = []`. -/
@[simp, grind =]
theorem geomPrefixEvents_zero (σ x₀ : ℝ) : geomPrefixEvents σ x₀ 0 = [] := rfl

/-- One-step append formula `geomPrefixEvents σ x₀ (j + 1) = geomPrefixEvents σ x₀ j ++
geomStripEvents σ x₀ j`. -/
@[simp, grind =]
theorem geomPrefixEvents_succ (σ x₀ : ℝ) (j : ℕ) :
    geomPrefixEvents σ x₀ (j + 1) = geomPrefixEvents σ x₀ j ++ geomStripEvents σ x₀ j := rfl

/-- Full geometric collision sequence along `rayPos σ x₀` in the `45° : 45° : 90°` tiling. -/
noncomputable def geomBilliardEvents (σ x₀ : ℝ) (i : ℕ) : BilliardEvent :=
  ((geomPrefixEvents σ x₀ (i + 1))[i]?).getD .C

/-- Definitional formula for `geomBilliardEvents σ x₀ i`. -/
theorem geomBilliardEvents_def (σ x₀ : ℝ) (i : ℕ) :
    geomBilliardEvents σ x₀ i = ((geomPrefixEvents σ x₀ (i + 1))[i]?).getD .C := rfl

private lemma geomStripCrossings_sound_item {σ x₀ : ℝ} {j : ℕ} {t : ℝ} {e : BilliardEvent}
    (ht : (t, e) ∈ geomStripCrossings σ x₀ j) :
    0 < t ∧ t ≤ 1 ∧
      let p := rayPos σ x₀ ((j : ℝ) + t)
      let k : ℤ := ⌊(rayPos σ x₀ (j : ℝ)).2⌋
      (e = .C ∧ (p.1 = (j : ℝ) + 1 ∨ p.2 = (k : ℝ) + 1)) ∨
      (e = diagPosWall j k ∧ p.2 - (k : ℝ) = t) ∨
      (e = diagNegWall j k ∧ p.2 - (k : ℝ) = 1 - t) ∨
      (e = diagPosWall j (k + 1) ∧ p.2 - ((k : ℝ) + 1) = t) ∨
      (e = diagNegWall j (k + 1) ∧ p.2 - ((k : ℝ) + 1) = 1 - t) := by
  dsimp only [geomStripCrossings] at ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  set y := (rayPos σ x₀ (j : ℝ)).2
  set k : ℤ := ⌊y⌋
  have hp_snd : (rayPos σ x₀ ((j : ℝ) + t)).2 = y + σ * t := by
    simp only [rayPos, y]
    ring
  rcases ht with ((((h | h) | h) | h) | h) | h
  · by_cases hσ : σ = 0
    · simp [hσ] at h
    · simp only [hσ, ↓reduceIte, crossingIfInIoo] at h
      split_ifs at h with ht01
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨ht01.1, ht01.2.le, Or.inl ⟨rfl, Or.inr ?_⟩⟩
        rw [hp_snd, mul_div_cancel₀ _ hσ]
        ring
      · simp at h
  · by_cases hσ : 1 - σ = 0
    · simp [hσ] at h
    · simp only [hσ, ↓reduceIte, crossingIfInIoo] at h
      split_ifs at h with ht01
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨ht01.1, ht01.2.le, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
        rw [hp_snd]
        field_simp [hσ]
        ring
      · simp at h
  · by_cases hσ : 1 + σ = 0
    · simp [hσ] at h
    · simp only [hσ, ↓reduceIte, crossingIfInIoo] at h
      split_ifs at h with ht01
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨ht01.1, ht01.2.le, Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))⟩
        rw [hp_snd]
        field_simp [hσ]
        ring
      · simp at h
  · by_cases hσ : 1 - σ = 0
    · simp [hσ] at h
    · simp only [hσ, ↓reduceIte, crossingIfInIoo] at h
      split_ifs at h with ht01
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨ht01.1, ht01.2.le, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))⟩
        rw [hp_snd]
        field_simp [hσ]
        ring
      · simp at h
  · by_cases hσ : 1 + σ = 0
    · simp [hσ] at h
    · simp only [hσ, ↓reduceIte, crossingIfInIoo] at h
      split_ifs at h with ht01
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨ht01.1, ht01.2.le, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩)))⟩
        rw [hp_snd]
        field_simp [hσ]
        ring
      · simp at h
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact ⟨zero_lt_one, le_rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩

/-- Every geometric crossing `(t, e) ∈ geomStripCrossings σ x₀ j` lies in `(0, 1]` and puts
`rayPos σ x₀ (j + t)` directly on the corresponding tiling wall of label `e`. -/
theorem geomStripCrossings_sound {σ x₀ : ℝ} {j : ℕ} {t : ℝ} {e : BilliardEvent}
    (ht : (t, e) ∈ geomStripCrossings σ x₀ j) :
    0 < t ∧ t ≤ 1 ∧
      let p := rayPos σ x₀ ((j : ℝ) + t)
      let k : ℤ := ⌊(rayPos σ x₀ (j : ℝ)).2⌋
      (e = .C ∧ (p.1 = (j : ℝ) + 1 ∨ p.2 = (k : ℝ) + 1)) ∨
      (e = diagPosWall j k ∧ p.2 - (k : ℝ) = t) ∨
      (e = diagNegWall j k ∧ p.2 - (k : ℝ) = 1 - t) ∨
      (e = diagPosWall j (k + 1) ∧ p.2 - ((k : ℝ) + 1) = t) ∨
      (e = diagNegWall j (k + 1) ∧ p.2 - ((k : ℝ) + 1) = 1 - t) :=
  geomStripCrossings_sound_item ht

private lemma rayPos_snd_eq_floor_add {σ x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico (0 : ℝ) 1) (j : ℕ) :
    (rayPos σ x₀ (j : ℝ)).2 =
      ((⌊x₀ + (j : ℝ) * σ⌋ : ℤ) : ℝ) + (1 - σ + rotTraj σ x₀ j) := by
  have hfr : x₀ + (j : ℝ) * σ = ((⌊x₀ + (j : ℝ) * σ⌋ : ℤ) : ℝ) + rotTraj σ x₀ j := by
    rw [rotTraj_eq_fract_add hx₀ j, Int.fract]
    ring
  simp only [rayPos]
  linarith

private lemma rotTraj_ne_zero_and_ne_sigma_of_nonSingular {σ x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ico (0 : ℝ) 1) (hns : IsNonSingularRay σ x₀) (j : ℕ) :
    rotTraj σ x₀ j ≠ 0 ∧ rotTraj σ x₀ j ≠ σ ∧ rotTraj σ x₀ j ≠ (1 + σ) / 2 := by
  have hy := rayPos_snd_eq_floor_add (σ := σ) hx₀ j
  have hj_cast : ((j : ℤ) : ℝ) = (j : ℝ) := rfl
  set N : ℤ := ⌊x₀ + (j : ℝ) * σ⌋
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hns1 := (hns ((j : ℤ) + 1)).1 (N + 1)
    apply hns1
    have h1 : (rayPos σ x₀ (((j : ℤ) + 1 : ℤ) : ℝ)).2 = (rayPos σ x₀ (j : ℝ)).2 + σ := by
      simp only [rayPos]
      push_cast
      ring
    rw [h1, hy, h0]
    push_cast
    ring
  · intro hσeq
    have hns0 := (hns (j : ℤ)).1 (N + 1)
    apply hns0
    rw [hj_cast, hy, hσeq]
    push_cast
    ring
  · intro hmid
    have hns2 := (hns (j : ℤ)).2 (N + 1)
    apply hns2
    have h2 : (rayPos σ x₀ ((j : ℝ) + 1 / 2)).2 = (rayPos σ x₀ (j : ℝ)).2 + σ / 2 := by
      simp only [rayPos]
      ring
    rw [hj_cast, h2, hy, hmid]
    push_cast
    ring

/-- **Geometric 4-collision fragment theorem**: for `σ ∈ (0, 1)`, `x₀ ∈ [0, 1)` non-singular,
and `rotTraj σ x₀ j < σ`, the ray crosses a horizontal `C`-line in `(j, j + 1]`, producing a
4-collision fragment `[.R, .C, .L, .C]` or `[.L, .C, .R, .C]`. -/
theorem geomStripEvents_of_lt {σ x₀ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Set.Ico (0 : ℝ) 1) (hns : IsNonSingularRay σ x₀) {j : ℕ}
    (hlt : rotTraj σ x₀ j < σ) :
    geomStripEvents σ x₀ j = [.R, .C, .L, .C] ∨
      geomStripEvents σ x₀ j = [.L, .C, .R, .C] := by
  obtain ⟨hx_ne0, _, _⟩ := rotTraj_ne_zero_and_ne_sigma_of_nonSingular hx₀ hns j
  have hx_nonneg : 0 ≤ rotTraj σ x₀ j := rotTraj_nonneg hx₀.1 j
  have hx_pos : 0 < rotTraj σ x₀ j := lt_of_le_of_ne hx_nonneg hx_ne0.symm
  set N : ℤ := ⌊x₀ + (j : ℝ) * σ⌋
  have hy_eq : (rayPos σ x₀ (j : ℝ)).2 = (N : ℝ) + (1 - σ + rotTraj σ x₀ j) :=
    rayPos_snd_eq_floor_add hx₀ j
  have hk_eq : ⌊(rayPos σ x₀ (j : ℝ)).2⌋ = N := by
    rw [hy_eq, Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr ⟨by linarith [hσ.2], by linarith⟩,
      add_zero]
  have hσ_ne : σ ≠ 0 := hσ.1.ne'
  have h1sub_ne : 1 - σ ≠ 0 := by linarith [hσ.2]
  have h1add_ne : 1 + σ ≠ 0 := by linarith [hσ.1]
  let t₁ : ℝ := (σ - rotTraj σ x₀ j) / (1 + σ)
  let t₂ : ℝ := (σ - rotTraj σ x₀ j) / σ
  let t₃ : ℝ := 1 - rotTraj σ x₀ j / (1 + σ)
  have ht1_pos : 0 < t₁ := div_pos (by linarith) (by linarith [hσ.1])
  have ht1_lt_t2 : t₁ < t₂ := by
    rw [div_lt_div_iff_of_pos_left (by linarith) (by linarith [hσ.1]) hσ.1]
    linarith
  have ht2_lt_t3 : t₂ < t₃ := by
    have hdiff : t₃ - t₂ = rotTraj σ x₀ j / (σ * (1 + σ)) := by
      dsimp only [t₂, t₃]
      field_simp [hσ.1.ne', h1add_ne]
      ring
    have hpos : 0 < rotTraj σ x₀ j / (σ * (1 + σ)) :=
      div_pos hx_pos (mul_pos hσ.1 (by linarith [hσ.1]))
    linarith
  have ht3_lt1 : t₃ < 1 := by
    have hpos : 0 < rotTraj σ x₀ j / (1 + σ) := div_pos hx_pos (by linarith [hσ.1])
    dsimp only [t₃]
    linarith
  have ht1_lt1 : t₁ < 1 := ht1_lt_t2.trans (ht2_lt_t3.trans ht3_lt1)
  have ht2_lt1 : t₂ < 1 := ht2_lt_t3.trans ht3_lt1
  have ht3_pos : 0 < t₃ := ht1_pos.trans (ht1_lt_t2.trans ht2_lt_t3)
  have hHoriz : ((N : ℝ) + 1 - (rayPos σ x₀ (j : ℝ)).2) / σ = t₂ := by
    rw [hy_eq]; ring
  have hDiagPos0_not : ¬ (0 < ((rayPos σ x₀ (j : ℝ)).2 - (N : ℝ)) / (1 - σ) ∧
      ((rayPos σ x₀ (j : ℝ)).2 - (N : ℝ)) / (1 - σ) < 1) := by
    intro h
    have hgt : 1 < ((rayPos σ x₀ (j : ℝ)).2 - (N : ℝ)) / (1 - σ) := by
      rw [hy_eq, lt_div_iff₀ (by linarith [hσ.2])]
      linarith
    linarith [h.2]
  have hDiagNeg0 : ((N : ℝ) + 1 - (rayPos σ x₀ (j : ℝ)).2) / (1 + σ) = t₁ := by
    rw [hy_eq]; ring
  have hDiagPos1_not : ¬ (0 < ((rayPos σ x₀ (j : ℝ)).2 - ((N : ℝ) + 1)) / (1 - σ) ∧
      ((rayPos σ x₀ (j : ℝ)).2 - ((N : ℝ) + 1)) / (1 - σ) < 1) := by
    intro h
    have hneg : ((rayPos σ x₀ (j : ℝ)).2 - ((N : ℝ) + 1)) / (1 - σ) < 0 := by
      rw [hy_eq]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith [hσ.2])
    linarith [h.1]
  have hDiagNeg1 : ((N : ℝ) + 2 - (rayPos σ x₀ (j : ℝ)).2) / (1 + σ) = t₃ := by
    rw [hy_eq]
    dsimp only [t₃]
    field_simp [h1add_ne]
    ring
  have hcross : geomStripCrossings σ x₀ j =
      [(t₂, .C), (t₁, diagNegWall j N), (t₃, diagNegWall j (N + 1)), (1, .C)] := by
    dsimp only [geomStripCrossings]
    rw [hk_eq]
    simp only [hσ_ne, h1sub_ne, h1add_ne, ↓reduceIte, crossingIfInIoo, hHoriz, hDiagNeg0, hDiagNeg1,
      ht1_pos.trans ht1_lt_t2, ht2_lt1, hDiagPos0_not, ht1_pos, ht1_lt1, hDiagPos1_not, ht3_pos,
      ht3_lt1, and_self]
    rfl
  have hsort :
      (geomStripCrossings σ x₀ j).insertionSort (fun a b ↦ a.1 ≤ b.1) =
        [(t₁, diagNegWall j N), (t₂, .C), (t₃, diagNegWall j (N + 1)), (1, .C)] := by
    rw [hcross]
    simp [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_cons,
      List.orderedInsert_nil, ht3_lt1.le, (ht1_lt_t2.trans ht2_lt_t3).le,
      not_le.mpr ht1_lt_t2, ht2_lt_t3.le]
  have hevents : geomStripEvents σ x₀ j = [diagNegWall j N, .C, diagNegWall j (N + 1), .C] := by
    rw [geomStripEvents, hsort]
    simp
  rw [hevents, diagNegWall_succ_snd]
  unfold diagNegWall diagPosWall
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Geometric 3-collision fragment theorem**: for `σ ∈ (0, 1)`, `x₀ ∈ [0, 1)` non-singular,
and `σ ≤ rotTraj σ x₀ j`, the ray crosses no horizontal `C`-line in `(j, j + 1]`, producing a
3-collision fragment `[.L, .R, .C]` or `[.R, .L, .C]`. -/
theorem geomStripEvents_of_gt {σ x₀ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Set.Ico (0 : ℝ) 1) (hns : IsNonSingularRay σ x₀) {j : ℕ}
    (hle : σ ≤ rotTraj σ x₀ j) :
    geomStripEvents σ x₀ j = [.L, .R, .C] ∨
      geomStripEvents σ x₀ j = [.R, .L, .C] := by
  obtain ⟨_, hx_ne_sig, _⟩ := rotTraj_ne_zero_and_ne_sigma_of_nonSingular hx₀ hns j
  have hx_gt : σ < rotTraj σ x₀ j := lt_of_le_of_ne hle hx_ne_sig.symm
  have hx_lt1 : rotTraj σ x₀ j < 1 := rotTraj_lt_one hx₀.2 j
  set N : ℤ := ⌊x₀ + (j : ℝ) * σ⌋
  have hy_eq : (rayPos σ x₀ (j : ℝ)).2 = ((N + 1 : ℤ) : ℝ) + (rotTraj σ x₀ j - σ) := by
    rw [rayPos_snd_eq_floor_add hx₀ j]
    push_cast
    ring
  have hk_eq : ⌊(rayPos σ x₀ (j : ℝ)).2⌋ = N + 1 := by
    rw [hy_eq, Int.floor_intCast_add,
      Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith [hσ.1, hx_lt1]⟩, add_zero]
  have hσ_ne : σ ≠ 0 := hσ.1.ne'
  have h1sub_ne : 1 - σ ≠ 0 := by linarith [hσ.2]
  have h1add_ne : 1 + σ ≠ 0 := by linarith [hσ.1]
  let s₁ : ℝ := (rotTraj σ x₀ j - σ) / (1 - σ)
  let s₂ : ℝ := (1 + σ - rotTraj σ x₀ j) / (1 + σ)
  have hs1_pos : 0 < s₁ := div_pos (by linarith) (by linarith [hσ.2])
  have hs1_lt1 : s₁ < 1 := (div_lt_one (by linarith [hσ.2])).mpr (by linarith)
  have hs2_pos : 0 < s₂ := div_pos (by linarith [hx_lt1, hσ.1]) (by linarith [hσ.1])
  have hs2_lt1 : s₂ < 1 := (div_lt_one (by linarith [hσ.1])).mpr (by linarith [hσ.1, hx_gt])
  have hHoriz_not : ¬ (0 < (((N + 1 : ℤ) : ℝ) + 1 - (rayPos σ x₀ (j : ℝ)).2) / σ ∧
      (((N + 1 : ℤ) : ℝ) + 1 - (rayPos σ x₀ (j : ℝ)).2) / σ < 1) := by
    intro h
    have hgt : 1 < (((N + 1 : ℤ) : ℝ) + 1 - (rayPos σ x₀ (j : ℝ)).2) / σ := by
      rw [hy_eq, lt_div_iff₀ hσ.1]
      linarith
    linarith [h.2]
  have hDiagPos0 : ((rayPos σ x₀ (j : ℝ)).2 - ((N + 1 : ℤ) : ℝ)) / (1 - σ) = s₁ := by
    rw [hy_eq]; ring
  have hDiagNeg0 : (((N + 1 : ℤ) : ℝ) + 1 - (rayPos σ x₀ (j : ℝ)).2) / (1 + σ) = s₂ := by
    rw [hy_eq]; ring
  have hDiagPos1_not : ¬ (0 < ((rayPos σ x₀ (j : ℝ)).2 - (((N + 1 : ℤ) : ℝ) + 1)) / (1 - σ) ∧
      ((rayPos σ x₀ (j : ℝ)).2 - (((N + 1 : ℤ) : ℝ) + 1)) / (1 - σ) < 1) := by
    intro h
    have hneg : ((rayPos σ x₀ (j : ℝ)).2 - (((N + 1 : ℤ) : ℝ) + 1)) / (1 - σ) < 0 := by
      rw [hy_eq]
      exact div_neg_of_neg_of_pos (by linarith [hx_lt1, hσ.1]) (by linarith [hσ.2])
    linarith [h.1]
  have hDiagNeg1_not : ¬ (0 < (((N + 1 : ℤ) : ℝ) + 2 - (rayPos σ x₀ (j : ℝ)).2) / (1 + σ) ∧
      (((N + 1 : ℤ) : ℝ) + 2 - (rayPos σ x₀ (j : ℝ)).2) / (1 + σ) < 1) := by
    intro h
    have hgt : 1 < (((N + 1 : ℤ) : ℝ) + 2 - (rayPos σ x₀ (j : ℝ)).2) / (1 + σ) := by
      rw [hy_eq, lt_div_iff₀ (by linarith [hσ.1])]
      linarith
    linarith [h.2]
  have hcross : geomStripCrossings σ x₀ j =
      [(s₁, diagPosWall j (N + 1)), (s₂, diagNegWall j (N + 1)), (1, .C)] := by
    dsimp only [geomStripCrossings]
    rw [hk_eq]
    simp only [hσ_ne, h1sub_ne, h1add_ne, ↓reduceIte, crossingIfInIoo, Int.cast_add, Int.cast_one]
    have hHoriz_not' : ¬ (0 < ((N : ℝ) + 1 + 1 - (rayPos σ x₀ (j : ℝ)).2) / σ ∧
        ((N : ℝ) + 1 + 1 - (rayPos σ x₀ (j : ℝ)).2) / σ < 1) := by
      simpa [Int.cast_add, Int.cast_one] using hHoriz_not
    have hDiagPos0' : ((rayPos σ x₀ (j : ℝ)).2 - ((N : ℝ) + 1)) / (1 - σ) = s₁ := by
      simpa [Int.cast_add, Int.cast_one] using hDiagPos0
    have hDiagNeg0' : ((N : ℝ) + 1 + 1 - (rayPos σ x₀ (j : ℝ)).2) / (1 + σ) = s₂ := by
      simpa [Int.cast_add, Int.cast_one] using hDiagNeg0
    have hDiagPos1_not' : ¬ (0 < ((rayPos σ x₀ (j : ℝ)).2 - ((N : ℝ) + 1 + 1)) / (1 - σ) ∧
        ((rayPos σ x₀ (j : ℝ)).2 - ((N : ℝ) + 1 + 1)) / (1 - σ) < 1) := by
      simpa [Int.cast_add, Int.cast_one] using hDiagPos1_not
    have hDiagNeg1_not' : ¬ (0 < ((N : ℝ) + 1 + 2 - (rayPos σ x₀ (j : ℝ)).2) / (1 + σ) ∧
        ((N : ℝ) + 1 + 2 - (rayPos σ x₀ (j : ℝ)).2) / (1 + σ) < 1) := by
      simpa [Int.cast_add, Int.cast_one, add_assoc] using hDiagNeg1_not
    simp only [hHoriz_not', ↓reduceIte, hDiagPos0', hs1_pos, hs1_lt1, and_self, hDiagNeg0',
      hs2_pos, hs2_lt1, hDiagPos1_not', hDiagNeg1_not']
    rfl
  by_cases hs12 : s₁ ≤ s₂
  · have hsort :
        (geomStripCrossings σ x₀ j).insertionSort (fun a b ↦ a.1 ≤ b.1) =
          [(s₁, diagPosWall j (N + 1)), (s₂, diagNegWall j (N + 1)), (1, .C)] := by
      rw [hcross]
      simp [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_cons,
        List.orderedInsert_nil, hs2_lt1.le, hs12]
    have hevents : geomStripEvents σ x₀ j = [diagPosWall j (N + 1), diagNegWall j (N + 1), .C] := by
      rw [geomStripEvents, hsort]
      simp
    rw [hevents]
    unfold diagPosWall diagNegWall
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have hsort :
        (geomStripCrossings σ x₀ j).insertionSort (fun a b ↦ a.1 ≤ b.1) =
          [(s₂, diagNegWall j (N + 1)), (s₁, diagPosWall j (N + 1)), (1, .C)] := by
      rw [hcross]
      simp [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_cons,
        List.orderedInsert_nil, hs2_lt1.le, hs12, hs1_lt1.le]
    have hevents : geomStripEvents σ x₀ j = [diagNegWall j (N + 1), diagPosWall j (N + 1), .C] := by
      rw [geomStripEvents, hsort]
      simp
    rw [hevents]
    unfold diagPosWall diagNegWall
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

end Papers.arxiv_2011_09467
