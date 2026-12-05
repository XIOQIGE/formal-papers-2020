module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salihah Alwadani, Heinz H. Bauschke, Julian
   P. Revalski, Xianfu Wang, "The difference vectors for convex sets and a resolution of the
   geometry conjecture", arXiv:2012.04784, https://arxiv.org/abs/2012.04784. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04784.ThreeSets
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Exponential Epigraph and Two Horizontal Lines

Formalization of Section 5.3 of Alwadani, Bauschke, Revalski, and Wang, *The difference vectors
for convex sets and a resolution of the geometry conjecture* (`arXiv:2012.04784`), under standard
Lean axioms.

## Main declarations

Unless prefixed, all declarations live in `namespace Papers.arxiv_2012_04784`:
- `pt2`: point constructor in `EuclideanSpace ℝ (Fin 2)` with coordinate, algebraic,
  inner-product, norm, and convergence lemmas.
- `expEpigraph`, `expGraph`, `verticalRay`, `verticalLine`, `horizLine`: the epigraph and graph
  of `Real.exp`, the nonnegative vertical ray, the vertical axis, and horizontal lines in
  `EuclideanSpace ℝ (Fin 2)`.
- `expEpigraph_eq_expGraph_add_verticalRay`: repaired Minkowski-sum identity
  $\mathrm{epi}(\exp) = \mathrm{gra}(\exp) + (\{0\} \times \mathbb{R}_+)$.
- `expEpigraph_ne_expGraph_add_verticalLine`: disproof of the printed identity
  $\mathrm{epi}(\exp) = \mathrm{gra}(\exp) + (\{0\} \times \mathbb{R})$.
- `expoCyclesFamily`, `isConvexSetFamily_expoCyclesFamily`, `expoCyclesY`, `expoCyclesE`,
  `expoCyclesV`, `diffDualY_expoCyclesFamily`, `diffVectE_expoCyclesFamily`,
  `diffVectV_expoCyclesFamily`, `fixedSetF_expoCyclesFamily_two`,
  `fixedSetF_expoCyclesFamily_zero`, `fixedSetF_expoCyclesFamily_one`,
  `mem_bZ_expoCyclesFamily_iff`, `mem_bZ_expoCyclesFamily_zero`,
  `mem_bZ_expoCyclesFamily_neg_two`, `bZ_expoCyclesFamily_nonempty`: ordering with cycles,
  difference vectors, fixed-point sets, full cycle characterization, and explicit cycles from
  Figure 1 (`1.png`).
- `printed_verifyby3e_third_ne_diffVectE`: disproof of the printed third coordinate formula in
   evaluated on `expoCyclesFamily`.
- `expoNoCyclesFamily`, `isConvexSetFamily_expoNoCyclesFamily`, `expoNoCyclesY`,
  `expoNoCyclesE`, `expoNoCyclesV`, `diffDualY_expoNoCyclesFamily`,
  `diffVectE_expoNoCyclesFamily`, `diffVectV_expoNoCyclesFamily`,
  `fixedSetF_expoNoCyclesFamily_two`, `bZ_expoNoCyclesFamily_eq_empty`,
  `fixedSetF_expoNoCyclesFamily_eq_empty`: ordering without cycles, difference vectors, and empty
  cycle and fixed-point sets.

## Source correspondence

- `finalandarxiv.tex`: Section 5.3 (, lines
  1787–1819; Figure 1 `1.png`), Section 5.3.1 (, lines 1821–1893), and
  Section 5.3.2 (, , lines 1895–1973).
- `finalandarxiv.tex`: line 1669.

## Formalization Notes

- `finalandarxiv.tex` line 1798 prints
  $\mathrm{epi}(\exp) = \mathrm{gra}(\exp) + (\{0\} \times \mathbb{R})$ instead of
  $\mathrm{gra}(\exp) + (\{0\} \times \mathbb{R}_+)$. This module proves both the disproof
  `expEpigraph_ne_expGraph_add_verticalLine` and the repaired identity
  `expEpigraph_eq_expGraph_add_verticalRay`.
- `finalandarxiv.tex` line 1669 prints
  the third component of $\mathbf{e}$ as $\frac{1}{6}(y_1 - y_3 - 3y_3)$ instead of
  $\frac{1}{6}(y_1 - y_2 - 3y_3)$. This module proves the disproof
  `printed_verifyby3e_third_ne_diffVectE` using `expoCyclesFamily`.
-/

public section

namespace Papers.arxiv_2012_04784

open Filter Set Topology
open scoped Pointwise InnerProductSpace

section EuclideanPlaneHelpers

/-- Construct a point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `pt2`. -/
theorem pt2_def : pt2 = fun x y : ℝ ↦ WithLp.toLp 2 ![x, y] := by rfl

/-- First coordinate of `pt2 x y`. -/
@[simp, grind =]
theorem pt2_zero (x y : ℝ) : pt2 x y 0 = x := by rfl

/-- Second coordinate of `pt2 x y`. -/
@[simp, grind =]
theorem pt2_one (x y : ℝ) : pt2 x y 1 = y := by rfl

/-- Eta expansion for points in `EuclideanSpace ℝ (Fin 2)`. -/
theorem pt2_eta (p : EuclideanSpace ℝ (Fin 2)) : pt2 (p 0) (p 1) = p := by
  ext i; fin_cases i <;> rfl

/-- Equality criterion for `pt2`. -/
@[simp, grind =]
theorem pt2_eq_iff {x₁ y₁ x₂ y₂ : ℝ} : pt2 x₁ y₁ = pt2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h,
      by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Addition of points in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem pt2_add (x₁ y₁ x₂ y₂ : ℝ) : pt2 x₁ y₁ + pt2 x₂ y₂ = pt2 (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> rfl

/-- Subtraction of points in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem pt2_sub (x₁ y₁ x₂ y₂ : ℝ) : pt2 x₁ y₁ - pt2 x₂ y₂ = pt2 (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> rfl

/-- Negation of a point in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem pt2_neg (x y : ℝ) : -pt2 x y = pt2 (-x) (-y) := by
  ext i; fin_cases i <;> rfl

/-- Real scalar multiplication of a point in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem pt2_smul (a x y : ℝ) : a • pt2 x y = pt2 (a * x) (a * y) := by
  ext i; fin_cases i <;> rfl

/-- Natural-number scalar multiplication of a point in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem pt2_nsmul (n : ℕ) (x y : ℝ) : n • pt2 x y = pt2 (n * x) (n * y) := by
  rw [← Nat.cast_smul_eq_nsmul ℝ n (pt2 x y), pt2_smul]

/-- Integer scalar multiplication of a point in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem pt2_zsmul (n : ℤ) (x y : ℝ) : n • pt2 x y = pt2 (n * x) (n * y) := by
  rw [← Int.cast_smul_eq_zsmul ℝ n (pt2 x y), pt2_smul]

/-- The origin as `pt2 0 0`. -/
theorem pt2_zero_zero : pt2 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

/-- Inner product of `pt2 x y` with an arbitrary point `p` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_pt2_left (x y : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪pt2 x y, p⟫_ℝ = x * p 0 + y * p 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Inner product of two points `pt2 x₁ y₁` and `pt2 x₂ y₂`. -/
theorem inner_pt2 (x₁ y₁ x₂ y₂ : ℝ) : ⟪pt2 x₁ y₁, pt2 x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [inner_pt2_left, pt2_zero, pt2_one]

/-- Squared Euclidean norm of `pt2 x y`. -/
theorem norm_sq_pt2 (x y : ℝ) : ‖pt2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Coordinatewise convergence for `pt2` sequences. -/
theorem tendsto_pt2 {α : Type*} {l : Filter α} {f g : α → ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun n ↦ pt2 (f n) (g n)) l (𝓝 (pt2 a b)) := by
  have hcoord : Tendsto (fun n (i : Fin 2) ↦ pt2 (f n) (g n) i) l (𝓝 (fun i : Fin 2 ↦ pt2 a b i)) :=
    by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · exact hf
      · exact hg
  have hcomp := ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).tendsto
    (fun i : Fin 2 ↦ pt2 a b i)).comp hcoord
  refine hcomp.congr' (Eventually.of_forall fun n ↦ ?_)
  ext i; fin_cases i <;> rfl

end EuclideanPlaneHelpers

section ExponentialSets

/-- The epigraph of `Real.exp` in `EuclideanSpace ℝ (Fin 2)`. -/
def expEpigraph : Set (EuclideanSpace ℝ (Fin 2)) := {p | Real.exp (p 0) ≤ p 1}

/-- Definitional unfolding of `expEpigraph`. -/
theorem expEpigraph_def : expEpigraph = {p : EuclideanSpace ℝ (Fin 2) | Real.exp (p 0) ≤ p 1} := by
  rfl

/-- Membership characterization for `expEpigraph`. -/
@[simp, grind =]
theorem mem_expEpigraph_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ expEpigraph ↔ Real.exp (p 0) ≤ p 1 := by rfl

/-- `expEpigraph` is nonempty. -/
theorem nonempty_expEpigraph : expEpigraph.Nonempty := ⟨pt2 0 1, by simp [Real.exp_zero]⟩

/-- `expEpigraph` is closed. -/
theorem isClosed_expEpigraph : IsClosed expEpigraph :=
  isClosed_le
    (Real.continuous_exp.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)

/-- `expEpigraph` is convex. -/
theorem convex_expEpigraph : Convex ℝ expEpigraph := by
  intro p hp q hq a b ha hb hab
  rw [mem_expEpigraph_iff] at hp hq ⊢
  change Real.exp (a * p 0 + b * q 0) ≤ a * p 1 + b * q 1
  have hexp := convexOn_exp.2 (Set.mem_univ (p 0)) (Set.mem_univ (q 0)) ha hb hab
  simp only [smul_eq_mul] at hexp
  exact hexp.trans (add_le_add (mul_le_mul_of_nonneg_left hp ha)
    (mul_le_mul_of_nonneg_left hq hb))

/-- The graph of `Real.exp` in `EuclideanSpace ℝ (Fin 2)`. -/
def expGraph : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = Real.exp (p 0)}

/-- Definitional unfolding of `expGraph`. -/
theorem expGraph_def : expGraph = {p : EuclideanSpace ℝ (Fin 2) | p 1 = Real.exp (p 0)} := by rfl

/-- Membership characterization for `expGraph`. -/
@[simp, grind =]
theorem mem_expGraph_iff {p : EuclideanSpace ℝ (Fin 2)} : p ∈ expGraph ↔ p 1 = Real.exp (p 0) := by
  rfl

/-- The upward vertical ray `{0} × [0, ∞)` in `EuclideanSpace ℝ (Fin 2)`. -/
def verticalRay : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 = 0 ∧ 0 ≤ p 1}

/-- Definitional unfolding of `verticalRay`. -/
theorem verticalRay_def : verticalRay = {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0 ∧ 0 ≤ p 1} := by
  rfl

/-- Membership characterization for `verticalRay`. -/
@[simp, grind =]
theorem mem_verticalRay_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ verticalRay ↔ p 0 = 0 ∧ 0 ≤ p 1 := by rfl

/-- The vertical axis `{0} × ℝ` in `EuclideanSpace ℝ (Fin 2)`. -/
def verticalLine : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 = 0}

/-- Definitional unfolding of `verticalLine`. -/
theorem verticalLine_def : verticalLine = {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0} := by rfl

/-- Membership characterization for `verticalLine`. -/
@[simp, grind =]
theorem mem_verticalLine_iff {p : EuclideanSpace ℝ (Fin 2)} : p ∈ verticalLine ↔ p 0 = 0 := by rfl

/-- Minkowski-sum decomposition of `expEpigraph` as `expGraph + verticalRay`. -/
theorem expEpigraph_eq_expGraph_add_verticalRay : expEpigraph = expGraph + verticalRay := by
  ext p
  rw [mem_expEpigraph_iff, Set.mem_add]
  constructor
  · intro hp
    refine ⟨pt2 (p 0) (Real.exp (p 0)), by simp, pt2 0 (p 1 - Real.exp (p 0)),
      by simp [sub_nonneg.mpr hp], ?_⟩
    rw [pt2_add, add_zero, add_sub_cancel, pt2_eta]
  · rintro ⟨g, hg, r, hr, rfl⟩
    rw [mem_expGraph_iff] at hg
    rw [mem_verticalRay_iff] at hr
    change Real.exp (g 0 + r 0) ≤ g 1 + r 1
    rw [hr.1, add_zero, hg]
    linarith [hr.2]

/-- Disproof of the equality `expEpigraph = expGraph + verticalLine`: the origin `(0, 0)` belongs
to `expGraph + verticalLine` via `(0, 1) + (0, -1)` but not to `expEpigraph`. -/
theorem expEpigraph_ne_expGraph_add_verticalLine : expEpigraph ≠ expGraph + verticalLine := by
  intro heq
  have hmem : pt2 0 0 ∈ expGraph + verticalLine :=
    ⟨pt2 0 1, by simp [Real.exp_zero], pt2 0 (-1), by simp, by simp⟩
  rw [← heq, mem_expEpigraph_iff, pt2_zero, pt2_one, Real.exp_zero] at hmem
  linarith

/-- The horizontal line `ℝ × {c}` in `EuclideanSpace ℝ (Fin 2)`. -/
def horizLine (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = c}

/-- Definitional unfolding of `horizLine`. -/
theorem horizLine_def : horizLine = fun c : ℝ ↦ {p : EuclideanSpace ℝ (Fin 2) | p 1 = c} := by rfl

/-- Membership characterization for `horizLine`. -/
@[simp, grind =]
theorem mem_horizLine_iff {c : ℝ} {p : EuclideanSpace ℝ (Fin 2)} : p ∈ horizLine c ↔ p 1 = c := by
  rfl

/-- Every horizontal line `horizLine c` is nonempty. -/
theorem nonempty_horizLine (c : ℝ) : (horizLine c).Nonempty := ⟨pt2 0 c, by simp⟩

/-- Every horizontal line `horizLine c` is closed. -/
theorem isClosed_horizLine (c : ℝ) : IsClosed (horizLine c) :=
  isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const

/-- Every horizontal line `horizLine c` is convex. -/
theorem convex_horizLine (c : ℝ) : Convex ℝ (horizLine c) := by
  intro p hp q hq a b _ _ hab
  rw [mem_horizLine_iff] at hp hq ⊢
  change a * p 1 + b * q 1 = c
  rw [hp, hq, ← add_mul, hab, one_mul]

end ExponentialSets

section OrderingWithCycles

/-- Three-set family `(ℝ × {0}, ℝ × {1}, epi(exp))` admitting projection cycles. -/
def expoCyclesFamily : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) :=
  ![horizLine 0, horizLine 1, expEpigraph]

/-- Definitional unfolding of `expoCyclesFamily`. -/
theorem expoCyclesFamily_def : expoCyclesFamily = ![horizLine 0, horizLine 1, expEpigraph] := by
  rfl

/-- Set `0` of `expoCyclesFamily` is `horizLine 0`. -/
@[simp, grind =] theorem expoCyclesFamily_zero : expoCyclesFamily 0 = horizLine 0 := by rfl

/-- Set `1` of `expoCyclesFamily` is `horizLine 1`. -/
@[simp, grind =] theorem expoCyclesFamily_one : expoCyclesFamily 1 = horizLine 1 := by rfl

/-- Set `2` of `expoCyclesFamily` is `expEpigraph`. -/
@[simp, grind =] theorem expoCyclesFamily_two : expoCyclesFamily 2 = expEpigraph := by rfl

/-- `expoCyclesFamily` is a family of nonempty, closed, convex sets. -/
theorem isConvexSetFamily_expoCyclesFamily : IsConvexSetFamily expoCyclesFamily := by
  rw [isConvexSetFamily_iff]
  intro i; fin_cases i
  · exact ⟨nonempty_horizLine 0, isClosed_horizLine 0, convex_horizLine 0⟩
  · exact ⟨nonempty_horizLine 1, isClosed_horizLine 1, convex_horizLine 1⟩
  · exact ⟨nonempty_expEpigraph, isClosed_expEpigraph, convex_expEpigraph⟩

/-- Dual vector `((0, 1), (0, -1), (0, 0))` for `expoCyclesFamily`. -/
def expoCyclesY : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 ![pt2 0 1, pt2 0 (-1), pt2 0 0]

/-- Definitional unfolding of `expoCyclesY`. -/
theorem expoCyclesY_def : expoCyclesY = WithLp.toLp 2 ![pt2 0 1, pt2 0 (-1), pt2 0 0] := by rfl

/-- Coordinate `0` of `expoCyclesY`. -/
@[simp, grind =] theorem expoCyclesY_zero : expoCyclesY 0 = pt2 0 1 := by rfl

/-- Coordinate `1` of `expoCyclesY`. -/
@[simp, grind =] theorem expoCyclesY_one : expoCyclesY 1 = pt2 0 (-1) := by rfl

/-- Coordinate `2` of `expoCyclesY`. -/
@[simp, grind =] theorem expoCyclesY_two : expoCyclesY 2 = pt2 0 0 := by rfl

/-- Auxiliary vector `((0, -2/3), (0, 1/3), (0, 1/3))` for `expoCyclesFamily`. -/
noncomputable def expoCyclesE : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 ![pt2 0 (-(2 / 3 : ℝ)), pt2 0 (1 / 3 : ℝ), pt2 0 (1 / 3 : ℝ)]

/-- Definitional unfolding of `expoCyclesE`. -/
theorem expoCyclesE_def :
    expoCyclesE = WithLp.toLp 2 ![pt2 0 (-(2 / 3 : ℝ)), pt2 0 (1 / 3 : ℝ), pt2 0 (1 / 3 : ℝ)] := by
  rfl

/-- Coordinate `0` of `expoCyclesE`. -/
@[simp, grind =] theorem expoCyclesE_zero : expoCyclesE 0 = pt2 0 (-(2 / 3 : ℝ)) := by rfl

/-- Coordinate `1` of `expoCyclesE`. -/
@[simp, grind =] theorem expoCyclesE_one : expoCyclesE 1 = pt2 0 (1 / 3 : ℝ) := by rfl

/-- Coordinate `2` of `expoCyclesE`. -/
@[simp, grind =] theorem expoCyclesE_two : expoCyclesE 2 = pt2 0 (1 / 3 : ℝ) := by rfl

/-- Difference vector `((0, 1), (0, 0), (0, -1))` for `expoCyclesFamily`. -/
def expoCyclesV : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 ![pt2 0 1, pt2 0 0, pt2 0 (-1)]

/-- Definitional unfolding of `expoCyclesV`. -/
theorem expoCyclesV_def : expoCyclesV = WithLp.toLp 2 ![pt2 0 1, pt2 0 0, pt2 0 (-1)] := by rfl

/-- Coordinate `0` of `expoCyclesV`. -/
@[simp, grind =] theorem expoCyclesV_zero : expoCyclesV 0 = pt2 0 1 := by rfl

/-- Coordinate `1` of `expoCyclesV`. -/
@[simp, grind =] theorem expoCyclesV_one : expoCyclesV 1 = pt2 0 0 := by rfl

/-- Coordinate `2` of `expoCyclesV`. -/
@[simp, grind =] theorem expoCyclesV_two : expoCyclesV 2 = pt2 0 (-1) := by rfl

/-- Exact inner-product certificate equality for `expoCyclesFamily` and `expoCyclesY`. -/
theorem inner_expoCyclesY_eq {c₀ c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hc₀ : c₀ ∈ expoCyclesFamily 0) (hc₁ : c₁ ∈ expoCyclesFamily 1) :
    ⟪expoCyclesY 0, c₀⟫_ℝ + ⟪expoCyclesY 1, c₁⟫_ℝ + ⟪expoCyclesY 2, c₂⟫_ℝ =
      -(1 / 2 : ℝ) * (‖expoCyclesY 0‖ ^ 2 + ‖expoCyclesY 1‖ ^ 2 + ‖expoCyclesY 2‖ ^ 2) := by
  rw [expoCyclesFamily_zero, mem_horizLine_iff] at hc₀
  rw [expoCyclesFamily_one, mem_horizLine_iff] at hc₁
  rw [expoCyclesY_zero, expoCyclesY_one, expoCyclesY_two, inner_pt2_left, inner_pt2_left,
    inner_pt2_left, norm_sq_pt2, norm_sq_pt2, norm_sq_pt2, hc₀, hc₁]
  norm_num

/-- Dual vector calculation `diffDualY isConvexSetFamily_expoCyclesFamily = expoCyclesY`. -/
theorem diffDualY_expoCyclesFamily :
    diffDualY isConvexSetFamily_expoCyclesFamily = expoCyclesY := by
  symm
  rw [eq_diffDualY_three_iff isConvexSetFamily_expoCyclesFamily]
  refine ⟨?_, ?_, ?_⟩
  · rw [expoCyclesY_zero, expoCyclesY_one, expoCyclesY_two, pt2_add, pt2_add]
    norm_num [pt2_zero_zero]
  · refine ⟨fun _ ↦ pt2 0 0, fun _ ↦ pt2 0 1, fun _ ↦ pt2 0 1,
      fun _ ↦ pt2 0 (-(2 / 3 : ℝ)), fun _ ↦ ⟨by simp, by simp, by simp [Real.exp_zero]⟩,
      ?_, ?_, ?_⟩
    · have heq : (1 / 6 : ℝ) • (-3 • expoCyclesY 0 + expoCyclesY 1 - expoCyclesY 2) =
          pt2 0 0 + pt2 0 (-(2 / 3 : ℝ)) := by simp; norm_num
      rw [heq]; exact tendsto_const_nhds
    · have heq : (1 / 6 : ℝ) • (-expoCyclesY 0 - 3 • expoCyclesY 1 + expoCyclesY 2) =
          pt2 0 1 + pt2 0 (-(2 / 3 : ℝ)) := by simp; norm_num
      rw [heq]; exact tendsto_const_nhds
    · have heq : (1 / 6 : ℝ) • (expoCyclesY 0 - expoCyclesY 1 - 3 • expoCyclesY 2) =
          pt2 0 1 + pt2 0 (-(2 / 3 : ℝ)) := by simp; norm_num
      rw [heq]; exact tendsto_const_nhds
  · intro c₀ hc₀ c₁ hc₁ c₂ _
    exact (inner_expoCyclesY_eq (c₂ := c₂) hc₀ hc₁).le

/-- Auxiliary vector calculation `diffVectE isConvexSetFamily_expoCyclesFamily = expoCyclesE`. -/
theorem diffVectE_expoCyclesFamily :
    diffVectE isConvexSetFamily_expoCyclesFamily = expoCyclesE := by
  rw [diffVectE_three_eq_of_eq isConvexSetFamily_expoCyclesFamily diffDualY_expoCyclesFamily.symm]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · change (1 / 6 : ℝ) • (-3 • expoCyclesY 0 + expoCyclesY 1 - expoCyclesY 2) = expoCyclesE 0
    simp; norm_num
  · change (1 / 6 : ℝ) • (-expoCyclesY 0 - 3 • expoCyclesY 1 + expoCyclesY 2) = expoCyclesE 1
    simp; norm_num
  · change (1 / 6 : ℝ) • (expoCyclesY 0 - expoCyclesY 1 - 3 • expoCyclesY 2) = expoCyclesE 2
    simp; norm_num

/-- Difference vector calculation `diffVectV isConvexSetFamily_expoCyclesFamily = expoCyclesV`. -/
theorem diffVectV_expoCyclesFamily :
    diffVectV isConvexSetFamily_expoCyclesFamily = expoCyclesV := by
  rw [diffVectV_three_eq_of_eq isConvexSetFamily_expoCyclesFamily diffDualY_expoCyclesFamily.symm]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · change -expoCyclesY 1 = expoCyclesV 0; simp
  · change -expoCyclesY 2 = expoCyclesV 1; simp
  · change -expoCyclesY 0 = expoCyclesV 2; simp

/-- Disproof of the formula `(1 / 6) • (y 0 - y 2 - 3 • y 2)` for the third component of
`diffVectE` when `m = 3`: on `expoCyclesFamily`, it evaluates to `(0, 1/6)` rather than
`diffVectE isConvexSetFamily_expoCyclesFamily 2 = (0, 1/3)`. -/
theorem printed_verifyby3e_third_ne_diffVectE :
    (1 / 6 : ℝ) •
        (diffDualY isConvexSetFamily_expoCyclesFamily 0 -
          diffDualY isConvexSetFamily_expoCyclesFamily 2 -
          3 • diffDualY isConvexSetFamily_expoCyclesFamily 2) ≠
      diffVectE isConvexSetFamily_expoCyclesFamily 2 := by
  rw [diffDualY_expoCyclesFamily, diffVectE_expoCyclesFamily,
    expoCyclesY_zero, expoCyclesY_two, expoCyclesE_two]
  intro h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, pt2_one] at h1
  norm_num at h1

/-- Fixed-point set `F₂` (third set in 1-based indexing) for `expoCyclesFamily` is
`(-∞, 0] × {1}`. -/
theorem fixedSetF_expoCyclesFamily_two :
    fixedSetF expoCyclesFamily 2 = {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ 0 ∧ p 1 = 1} := by
  ext p
  rw [mem_fixedSetF_iff_forall_mem_vadd isConvexSetFamily_expoCyclesFamily, Set.mem_ofPred_eq,
    diffVectV_expoCyclesFamily]
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    rw [diffShift_zero, zero_vadd, show (2 : Fin 3) - Fin.ofNat 3 0 = 2 by decide,
      expoCyclesFamily_two, mem_expEpigraph_iff] at h0
    rw [diffShift_succ, diffShift_zero, zero_add,
      show (2 : Fin 3) - Fin.ofNat 3 1 = 1 by decide,
      expoCyclesV_one, expoCyclesFamily_one,
      Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, pt2_neg, mem_horizLine_iff] at h1
    change -0 + p 1 = 1 at h1
    have hp1 : p 1 = 1 := by linarith
    rw [hp1] at h0
    exact ⟨Real.exp_le_one_iff.mp h0, hp1⟩
  · rintro ⟨hp0, hp1⟩ k hk
    interval_cases k
    · rw [diffShift_zero, zero_vadd, show (2 : Fin 3) - Fin.ofNat 3 0 = 2 by decide,
        expoCyclesFamily_two, mem_expEpigraph_iff, hp1]
      exact Real.exp_le_one_iff.mpr hp0
    · rw [diffShift_succ, diffShift_zero, zero_add,
        show (2 : Fin 3) - Fin.ofNat 3 1 = 1 by decide,
        expoCyclesV_one, expoCyclesFamily_one,
        Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, pt2_neg, mem_horizLine_iff]
      change -0 + p 1 = 1; linarith
    · rw [diffShift_succ, diffShift_succ, diffShift_zero, zero_add,
        show (2 : Fin 3) - Fin.ofNat 3 1 = 1 by decide,
        show (2 : Fin 3) - Fin.ofNat 3 2 = 0 by decide,
        expoCyclesV_one, expoCyclesV_zero, expoCyclesFamily_zero, pt2_add,
        Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, pt2_neg, mem_horizLine_iff]
      change -(0 + 1) + p 1 = 0; linarith

/-- Complete characterization of cycles in `bZ expoCyclesFamily`: they are precisely the triples
`((t, 0), (t, 1), (t, 1))` with `t ≤ 0`. -/
theorem mem_bZ_expoCyclesFamily_iff {z : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2))} :
    z ∈ bZ expoCyclesFamily ↔ ∃ t ≤ 0, z = WithLp.toLp 2 ![pt2 t 0, pt2 t 1, pt2 t 1] := by
  rw [mem_bZ_iff_sub_mem_bD_and_mem_bC isConvexSetFamily_expoCyclesFamily,
    diffVectE_expoCyclesFamily, mem_bD_iff, mem_bC_iff]
  constructor
  · rintro ⟨hdiag, hmem⟩
    have hc0 : z 0 1 = 0 := hmem 0
    have hc1 : z 1 1 = 1 := hmem 1
    have hc2 : Real.exp (z 2 0) ≤ z 2 1 := hmem 2
    have h01 := hdiag 0 1
    have h02 := hdiag 0 2
    simp only [PiLp.sub_apply, expoCyclesE_zero, expoCyclesE_one, expoCyclesE_two] at h01 h02
    have h01_0 : z 0 0 - 0 = z 1 0 - 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h01
    have h02_0 : z 0 0 - 0 = z 2 0 - 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h02
    have h02_1 : z 0 1 - (-(2 / 3 : ℝ)) = z 2 1 - (1 / 3 : ℝ) :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h02
    have hz10 : z 1 0 = z 0 0 := by linarith
    have hz20 : z 2 0 = z 0 0 := by linarith
    have hz21 : z 2 1 = 1 := by linarith
    have ht : z 0 0 ≤ 0 := by rw [hz20, hz21] at hc2; exact Real.exp_le_one_iff.mp hc2
    refine ⟨z 0 0, ht, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [hc0, hc1, hz10, hz20, hz21]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;>
        change pt2 _ _ - expoCyclesE _ = pt2 _ _ - expoCyclesE _ <;>
        simp <;> norm_num
    · fin_cases i
      · simp
      · simp
      · simp [Real.exp_le_one_iff.mpr ht]

/-- Fixed-point set `F₀` (first set in 1-based indexing) for `expoCyclesFamily` is
`(-∞, 0] × {0}`. -/
theorem fixedSetF_expoCyclesFamily_zero :
    fixedSetF expoCyclesFamily 0 = {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ 0 ∧ p 1 = 0} := by
  ext p
  rw [mem_fixedSetF_iff_exists_mem_bZ isConvexSetFamily_expoCyclesFamily, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases mem_bZ_expoCyclesFamily_iff.mp hz with ⟨t, ht, rfl⟩
    exact ⟨ht, rfl⟩
  · rintro ⟨hp0, hp1⟩
    refine ⟨WithLp.toLp 2 ![pt2 (p 0) 0, pt2 (p 0) 1, pt2 (p 0) 1],
      mem_bZ_expoCyclesFamily_iff.mpr ⟨p 0, hp0, rfl⟩, ?_⟩
    change pt2 (p 0) 0 = p; rw [← hp1, pt2_eta]

/-- Fixed-point set `F₁` (second set in 1-based indexing) for `expoCyclesFamily` is
`(-∞, 0] × {1}`. -/
theorem fixedSetF_expoCyclesFamily_one :
    fixedSetF expoCyclesFamily 1 = {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ 0 ∧ p 1 = 1} := by
  ext p
  rw [mem_fixedSetF_iff_exists_mem_bZ isConvexSetFamily_expoCyclesFamily, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases mem_bZ_expoCyclesFamily_iff.mp hz with ⟨t, ht, rfl⟩
    exact ⟨ht, rfl⟩
  · rintro ⟨hp0, hp1⟩
    refine ⟨WithLp.toLp 2 ![pt2 (p 0) 0, pt2 (p 0) 1, pt2 (p 0) 1],
      mem_bZ_expoCyclesFamily_iff.mpr ⟨p 0, hp0, rfl⟩, ?_⟩
    change pt2 (p 0) 1 = p; rw [← hp1, pt2_eta]

/-- Explicit cycle `((0, 0), (0, 1), (0, 1)) ∈ bZ expoCyclesFamily`. -/
theorem mem_bZ_expoCyclesFamily_zero :
    WithLp.toLp 2 ![pt2 0 0, pt2 0 1, pt2 0 1] ∈ bZ expoCyclesFamily :=
  mem_bZ_expoCyclesFamily_iff.mpr ⟨0, le_rfl, rfl⟩

/-- Explicit cycle `((-2, 0), (-2, 1), (-2, 1)) ∈ bZ expoCyclesFamily`. -/
theorem mem_bZ_expoCyclesFamily_neg_two :
    WithLp.toLp 2 ![pt2 (-2) 0, pt2 (-2) 1, pt2 (-2) 1] ∈ bZ expoCyclesFamily :=
  mem_bZ_expoCyclesFamily_iff.mpr ⟨-2, by norm_num, rfl⟩

/-- The cycle set `bZ expoCyclesFamily` is nonempty. -/
theorem bZ_expoCyclesFamily_nonempty : (bZ expoCyclesFamily).Nonempty :=
  ⟨WithLp.toLp 2 ![pt2 0 0, pt2 0 1, pt2 0 1], mem_bZ_expoCyclesFamily_zero⟩

end OrderingWithCycles

section OrderingWithoutCycles

/-- Three-set family `(ℝ × {1}, ℝ × {0}, epi(exp))` admitting no projection cycles. -/
def expoNoCyclesFamily : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) :=
  ![horizLine 1, horizLine 0, expEpigraph]

/-- Definitional unfolding of `expoNoCyclesFamily`. -/
theorem expoNoCyclesFamily_def :
    expoNoCyclesFamily = ![horizLine 1, horizLine 0, expEpigraph] := by rfl

/-- Set `0` of `expoNoCyclesFamily` is `horizLine 1`. -/
@[simp, grind =] theorem expoNoCyclesFamily_zero : expoNoCyclesFamily 0 = horizLine 1 := by rfl

/-- Set `1` of `expoNoCyclesFamily` is `horizLine 0`. -/
@[simp, grind =] theorem expoNoCyclesFamily_one : expoNoCyclesFamily 1 = horizLine 0 := by rfl

/-- Set `2` of `expoNoCyclesFamily` is `expEpigraph`. -/
@[simp, grind =] theorem expoNoCyclesFamily_two : expoNoCyclesFamily 2 = expEpigraph := by rfl

/-- `expoNoCyclesFamily` is a family of nonempty, closed, convex sets. -/
theorem isConvexSetFamily_expoNoCyclesFamily : IsConvexSetFamily expoNoCyclesFamily := by
  rw [isConvexSetFamily_iff]
  intro i; fin_cases i
  · exact ⟨nonempty_horizLine 1, isClosed_horizLine 1, convex_horizLine 1⟩
  · exact ⟨nonempty_horizLine 0, isClosed_horizLine 0, convex_horizLine 0⟩
  · exact ⟨nonempty_expEpigraph, isClosed_expEpigraph, convex_expEpigraph⟩

/-- Dual vector `((0, -1), (0, 1), (0, 0))` for `expoNoCyclesFamily`. -/
def expoNoCyclesY : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 ![pt2 0 (-1), pt2 0 1, pt2 0 0]

/-- Definitional unfolding of `expoNoCyclesY`. -/
theorem expoNoCyclesY_def :
    expoNoCyclesY = WithLp.toLp 2 ![pt2 0 (-1), pt2 0 1, pt2 0 0] := by rfl

/-- Coordinate `0` of `expoNoCyclesY`. -/
@[simp, grind =] theorem expoNoCyclesY_zero : expoNoCyclesY 0 = pt2 0 (-1) := by rfl

/-- Coordinate `1` of `expoNoCyclesY`. -/
@[simp, grind =] theorem expoNoCyclesY_one : expoNoCyclesY 1 = pt2 0 1 := by rfl

/-- Coordinate `2` of `expoNoCyclesY`. -/
@[simp, grind =] theorem expoNoCyclesY_two : expoNoCyclesY 2 = pt2 0 0 := by rfl

/-- Auxiliary vector `((0, 2/3), (0, -1/3), (0, -1/3))` for `expoNoCyclesFamily`. -/
noncomputable def expoNoCyclesE : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 ![pt2 0 (2 / 3 : ℝ), pt2 0 (-(1 / 3 : ℝ)), pt2 0 (-(1 / 3 : ℝ))]

/-- Definitional unfolding of `expoNoCyclesE`. -/
theorem expoNoCyclesE_def :
    expoNoCyclesE =
      WithLp.toLp 2 ![pt2 0 (2 / 3 : ℝ), pt2 0 (-(1 / 3 : ℝ)), pt2 0 (-(1 / 3 : ℝ))] := by rfl

/-- Coordinate `0` of `expoNoCyclesE`. -/
@[simp, grind =] theorem expoNoCyclesE_zero : expoNoCyclesE 0 = pt2 0 (2 / 3 : ℝ) := by rfl

/-- Coordinate `1` of `expoNoCyclesE`. -/
@[simp, grind =] theorem expoNoCyclesE_one : expoNoCyclesE 1 = pt2 0 (-(1 / 3 : ℝ)) := by rfl

/-- Coordinate `2` of `expoNoCyclesE`. -/
@[simp, grind =] theorem expoNoCyclesE_two : expoNoCyclesE 2 = pt2 0 (-(1 / 3 : ℝ)) := by rfl

/-- Difference vector `((0, -1), (0, 0), (0, 1))` for `expoNoCyclesFamily`. -/
def expoNoCyclesV : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 ![pt2 0 (-1), pt2 0 0, pt2 0 1]

/-- Definitional unfolding of `expoNoCyclesV`. -/
theorem expoNoCyclesV_def :
    expoNoCyclesV = WithLp.toLp 2 ![pt2 0 (-1), pt2 0 0, pt2 0 1] := by rfl

/-- Coordinate `0` of `expoNoCyclesV`. -/
@[simp, grind =] theorem expoNoCyclesV_zero : expoNoCyclesV 0 = pt2 0 (-1) := by rfl

/-- Coordinate `1` of `expoNoCyclesV`. -/
@[simp, grind =] theorem expoNoCyclesV_one : expoNoCyclesV 1 = pt2 0 0 := by rfl

/-- Coordinate `2` of `expoNoCyclesV`. -/
@[simp, grind =] theorem expoNoCyclesV_two : expoNoCyclesV 2 = pt2 0 1 := by rfl

/-- Exact inner-product certificate equality for `expoNoCyclesFamily` and `expoNoCyclesY`. -/
theorem inner_expoNoCyclesY_eq {c₀ c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hc₀ : c₀ ∈ expoNoCyclesFamily 0) (hc₁ : c₁ ∈ expoNoCyclesFamily 1) :
    ⟪expoNoCyclesY 0, c₀⟫_ℝ + ⟪expoNoCyclesY 1, c₁⟫_ℝ + ⟪expoNoCyclesY 2, c₂⟫_ℝ =
      -(1 / 2 : ℝ) *
        (‖expoNoCyclesY 0‖ ^ 2 + ‖expoNoCyclesY 1‖ ^ 2 + ‖expoNoCyclesY 2‖ ^ 2) := by
  rw [expoNoCyclesFamily_zero, mem_horizLine_iff] at hc₀
  rw [expoNoCyclesFamily_one, mem_horizLine_iff] at hc₁
  rw [expoNoCyclesY_zero, expoNoCyclesY_one, expoNoCyclesY_two, inner_pt2_left, inner_pt2_left,
    inner_pt2_left, norm_sq_pt2, norm_sq_pt2, norm_sq_pt2, hc₀, hc₁]
  norm_num

/-- Dual vector calculation `diffDualY isConvexSetFamily_expoNoCyclesFamily = expoNoCyclesY`. -/
theorem diffDualY_expoNoCyclesFamily :
    diffDualY isConvexSetFamily_expoNoCyclesFamily = expoNoCyclesY := by
  symm
  rw [eq_diffDualY_three_iff isConvexSetFamily_expoNoCyclesFamily]
  refine ⟨?_, ?_, ?_⟩
  · rw [expoNoCyclesY_zero, expoNoCyclesY_one, expoNoCyclesY_two, pt2_add, pt2_add]
    norm_num [pt2_zero_zero]
  · refine ⟨fun n ↦ pt2 (-(n : ℝ)) 1, fun n ↦ pt2 (-(n : ℝ)) 0,
      fun n ↦ pt2 (-(n : ℝ)) (Real.exp (-(n : ℝ))),
      fun n ↦ pt2 (n : ℝ) (-(1 / 3 : ℝ)), fun _ ↦ ⟨by simp, by simp, by simp⟩,
      ?_, ?_, ?_⟩
    · have htarget :
          (1 / 6 : ℝ) • (-3 • expoNoCyclesY 0 + expoNoCyclesY 1 - expoNoCyclesY 2) =
            pt2 0 (2 / 3 : ℝ) := by simp; norm_num
      rw [htarget]
      have hfun : (fun n : ℕ ↦ pt2 (-(n : ℝ)) 1 + pt2 (n : ℝ) (-(1 / 3 : ℝ))) =
          fun _ ↦ pt2 0 (2 / 3 : ℝ) := by
        funext n; rw [pt2_add, neg_add_cancel]; norm_num
      rw [hfun]; exact tendsto_const_nhds
    · have htarget :
          (1 / 6 : ℝ) • (-expoNoCyclesY 0 - 3 • expoNoCyclesY 1 + expoNoCyclesY 2) =
            pt2 0 (-(1 / 3 : ℝ)) := by simp; norm_num
      rw [htarget]
      have hfun : (fun n : ℕ ↦ pt2 (-(n : ℝ)) 0 + pt2 (n : ℝ) (-(1 / 3 : ℝ))) =
          fun _ ↦ pt2 0 (-(1 / 3 : ℝ)) := by
        funext n; rw [pt2_add, neg_add_cancel, zero_add]
      rw [hfun]; exact tendsto_const_nhds
    · have htarget :
          (1 / 6 : ℝ) • (expoNoCyclesY 0 - expoNoCyclesY 1 - 3 • expoNoCyclesY 2) =
            pt2 0 (-(1 / 3 : ℝ)) := by simp; norm_num
      rw [htarget]
      have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ)) + (-(1 / 3 : ℝ))) atTop
          (𝓝 (-(1 / 3 : ℝ))) := by
        simpa using hexp.add (tendsto_const_nhds (x := -(1 / 3 : ℝ)))
      refine (tendsto_pt2 (tendsto_const_nhds (x := (0 : ℝ))) h2).congr fun n ↦ ?_
      rw [pt2_add, neg_add_cancel]
  · intro c₀ hc₀ c₁ hc₁ c₂ _
    exact (inner_expoNoCyclesY_eq (c₂ := c₂) hc₀ hc₁).le

/-- Auxiliary vector calculation
`diffVectE isConvexSetFamily_expoNoCyclesFamily = expoNoCyclesE`. -/
theorem diffVectE_expoNoCyclesFamily :
    diffVectE isConvexSetFamily_expoNoCyclesFamily = expoNoCyclesE := by
  rw [diffVectE_three_eq_of_eq isConvexSetFamily_expoNoCyclesFamily
    diffDualY_expoNoCyclesFamily.symm]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · change (1 / 6 : ℝ) • (-3 • expoNoCyclesY 0 + expoNoCyclesY 1 - expoNoCyclesY 2) =
      expoNoCyclesE 0
    simp; norm_num
  · change (1 / 6 : ℝ) • (-expoNoCyclesY 0 - 3 • expoNoCyclesY 1 + expoNoCyclesY 2) =
      expoNoCyclesE 1
    simp; norm_num
  · change (1 / 6 : ℝ) • (expoNoCyclesY 0 - expoNoCyclesY 1 - 3 • expoNoCyclesY 2) =
      expoNoCyclesE 2
    simp; norm_num

/-- Difference vector calculation
`diffVectV isConvexSetFamily_expoNoCyclesFamily = expoNoCyclesV`. -/
theorem diffVectV_expoNoCyclesFamily :
    diffVectV isConvexSetFamily_expoNoCyclesFamily = expoNoCyclesV := by
  rw [diffVectV_three_eq_of_eq isConvexSetFamily_expoNoCyclesFamily
    diffDualY_expoNoCyclesFamily.symm]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · change -expoNoCyclesY 1 = expoNoCyclesV 0; simp
  · change -expoNoCyclesY 2 = expoNoCyclesV 1; simp
  · change -expoNoCyclesY 0 = expoNoCyclesV 2; simp

/-- Fixed-point set `F₂` (third set in 1-based indexing) for `expoNoCyclesFamily` is empty. -/
theorem fixedSetF_expoNoCyclesFamily_two : fixedSetF expoNoCyclesFamily 2 = ∅ := by
  ext p
  rw [mem_fixedSetF_iff_forall_mem_vadd isConvexSetFamily_expoNoCyclesFamily,
    diffVectV_expoNoCyclesFamily]
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  rw [diffShift_zero, zero_vadd, show (2 : Fin 3) - Fin.ofNat 3 0 = 2 by decide,
    expoNoCyclesFamily_two, mem_expEpigraph_iff] at h0
  rw [diffShift_succ, diffShift_zero, zero_add,
    show (2 : Fin 3) - Fin.ofNat 3 1 = 1 by decide,
    expoNoCyclesV_one, expoNoCyclesFamily_one,
    Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, pt2_neg, mem_horizLine_iff] at h1
  change -0 + p 1 = 0 at h1
  have hp1 : p 1 = 0 := by linarith
  linarith [Real.exp_pos (p 0)]

/-- The cycle set `bZ expoNoCyclesFamily` is empty. -/
theorem bZ_expoNoCyclesFamily_eq_empty : bZ expoNoCyclesFamily = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hz
  have hmem : z 2 ∈ fixedSetF expoNoCyclesFamily 2 :=
    (mem_fixedSetF_iff_exists_mem_bZ isConvexSetFamily_expoNoCyclesFamily).mpr ⟨z, hz, rfl⟩
  rw [fixedSetF_expoNoCyclesFamily_two] at hmem
  exact hmem

/-- Every cyclic fixed-point set `fixedSetF expoNoCyclesFamily i` is empty. -/
theorem fixedSetF_expoNoCyclesFamily_eq_empty (i : Fin 3) :
    fixedSetF expoNoCyclesFamily i = ∅ := by
  ext p
  rw [mem_fixedSetF_iff_exists_mem_bZ isConvexSetFamily_expoNoCyclesFamily,
    bZ_expoNoCyclesFamily_eq_empty]
  simp

end OrderingWithoutCycles

end Papers.arxiv_2012_04784
