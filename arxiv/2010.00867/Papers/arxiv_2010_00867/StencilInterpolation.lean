module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Francesc Aràndiga, Dionisio F. Yáñez, "General adaptive rational interpolation with maximum
   order close to discontinuities", arXiv:2010.00867 (v1), https://arxiv.org/abs/2010.00867, DOI:
   https://doi.org/10.1016/j.amc.2021.126795. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor

/-!
# Uniform Grid Stencils, Lagrange Interpolation, and Taylor Midpoint Accuracy

Foundational uniform-grid, Lagrange stencil interpolation, Aitken–Neville midpoint recurrence,
Taylor–Lagrange midpoint accuracy, linear WENO combination, and isolated jump-discontinuity
infrastructure for point-value adaptive rational and WENO interpolation (F. Aràndiga and
D. F. Yáñez, *General adaptive rational interpolation with maximum order close to discontinuities*,
`arXiv:2010.00867v1`).

## Main declarations

* `Papers.arxiv_2010_00867.gridNode`, `Papers.arxiv_2010_00867.gridMidpoint`,
  `Papers.arxiv_2010_00867.dyadicStep`, `Papers.arxiv_2010_00867.dyadicNode`: uniform
  one-dimensional grid nodes `x₀ + m * h`, cell midpoints `x₀ + (j - 1 / 2) * h`, and dyadic grid
  refinement identities `Papers.arxiv_2010_00867.dyadicNode_two_mul_even` and
  `Papers.arxiv_2010_00867.dyadicNode_two_mul_odd`.
* `Papers.arxiv_2010_00867.stencilIndex`, `Papers.arxiv_2010_00867.stencilPoly`,
  `Papers.arxiv_2010_00867.stencilMidpointLebesgue`: `(a + 1)`-point integer stencil index sets
  `{j + b - a, …, j + b}`, Lagrange stencil interpolating polynomials `p_b^a`, polynomial
  reproduction `Papers.arxiv_2010_00867.stencilPoly_eq_of_degree_lt`, midpoint scale-invariance
  `Papers.arxiv_2010_00867.lagrange_basis_stencil_eval_midpoint`, and Lebesgue midpoint stability
  bounds `Papers.arxiv_2010_00867.abs_stencilPoly_eval_midpoint_le` and
  `Papers.arxiv_2010_00867.abs_stencilPoly_sub_eval_midpoint_le`.
* `Papers.arxiv_2010_00867.centeredLinearWeight`,
  `Papers.arxiv_2010_00867.stencilPoly_centered_eval_midpoint`,
  `Papers.arxiv_2010_00867.centeredLinearWeight_symm`,
  `Papers.arxiv_2010_00867.sum_centeredLinearWeight`: centered `(2r)`-point Lagrange midpoint
  weights `\beta_\xi^{2r-1}`, midpoint expansion, reflection symmetry, and partition of unity.
* `Papers.arxiv_2010_00867.stencilPoly_eval_midpoint_aitken`: Aitken–Neville two-endpoint midpoint
  recurrence expressing `p_b^a(x_{j - 1/2})` as an affine combination of
  `p_{b-1}^{a-1}(x_{j - 1/2})` and `p_b^{a-1}(x_{j - 1/2})`.
* `Papers.arxiv_2010_00867.exists_stencilPoly_midpoint_error_bound`,
  `Papers.arxiv_2010_00867.exists_centered_stencilPoly_midpoint_error_bound`,
  `Papers.arxiv_2010_00867.centered_stencilPoly_midpoint_isBigO`: uniform `O(h^{a+1})` and
  centered `O(h^{2r})` Taylor–Lagrange midpoint accuracy bounds on compact intervals.
* `Papers.arxiv_2010_00867.wenoPoly`, `Papers.arxiv_2010_00867.wenoApprox`,
  `Papers.arxiv_2010_00867.wenoPoly_eval_midpoint`,
  `Papers.arxiv_2010_00867.HasIsolatedStencilJump`: weighted combinations of `(r + 1)`-point
  candidate sub-stencil polynomials and piecewise-`C^n` functions with a single interior jump
  discontinuity.

## Source correspondence

* Section 2, lines 181–190 (uniform discretization and dyadic refinement):
  `Papers.arxiv_2010_00867.gridNode`, `Papers.arxiv_2010_00867.gridMidpoint`,
  `Papers.arxiv_2010_00867.dyadicStep`, `Papers.arxiv_2010_00867.dyadicNode`,
  `Papers.arxiv_2010_00867.dyadicStep_two_mul`,
  `Papers.arxiv_2010_00867.dyadicNode_two_mul_even`,
  `Papers.arxiv_2010_00867.dyadicNode_two_mul_odd`.
* Section 2, Eq. (2), lines 188–196 (centered `(2r)`-point stencil `S_{r-1}^{2r-1}`, midpoint
  weights `\beta_\xi^{2r-1}`, and symmetry `\beta_{-\xi}^{2r-1} = \beta_{\xi-1}^{2r-1}`):
  `Papers.arxiv_2010_00867.centeredLinearWeight`,
  `Papers.arxiv_2010_00867.stencilPoly_centered_eval_midpoint`,
  `Papers.arxiv_2010_00867.centeredLinearWeight_symm`,
  `Papers.arxiv_2010_00867.sum_centeredLinearWeight`.
* Section 2, Eq. (3), lines 198–202 (smooth `O(h^{2r})` midpoint accuracy):
  `Papers.arxiv_2010_00867.exists_stencilPoly_midpoint_error_bound`,
  `Papers.arxiv_2010_00867.exists_centered_stencilPoly_midpoint_error_bound`,
  `Papers.arxiv_2010_00867.centered_stencilPoly_midpoint_isBigO`.
* Section 2, lines 203–211, and Section 3.1, lines 386–450 (general stencils `S_b^a`, Lagrange
  interpolants `p_b^a`, and WENO combinations `q(x)`):
  `Papers.arxiv_2010_00867.stencilIndex`, `Papers.arxiv_2010_00867.stencilPoly`,
  `Papers.arxiv_2010_00867.wenoPoly`, `Papers.arxiv_2010_00867.wenoApprox`,
  `Papers.arxiv_2010_00867.wenoPoly_eval_midpoint`.
* Section 4, Eq. (22), lines 713–739 (Aitken–Neville midpoint recurrence in the proof of
  Theorem 4.1): `Papers.arxiv_2010_00867.stencilPoly_eval_midpoint_aitken`.
* Section 4, Theorem 4.6, lines 949–1005, and Section 5, lines 1187–1210 (piecewise-smooth
  functions with an isolated jump discontinuity):
  `Papers.arxiv_2010_00867.HasIsolatedStencilJump`,
  `Papers.arxiv_2010_00867.HasIsolatedStencilJump.exists_smooth_branches_of_subinterval`,
  `Papers.arxiv_2010_00867.HasIsolatedStencilJump.continuousWithinAt_of_mem_Ioo`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full details on source conventions and printed-text
discrepancies:

* In Section 2, line 194 (unnumbered display following Eq. (2)), the product denominator of
  `\beta_\xi^{2r-1}` prints `i - j` in place of the stencil shift `\xi - j`; formalized with the
  Lagrange denominator `\xi - j` in `Papers.arxiv_2010_00867.centeredLinearWeight` and verified in
  `Papers.arxiv_2010_00867.stencilPoly_centered_eval_midpoint`.
* In Section 4, Eq. (22) (lines 716–717 in the proof of Theorem 4.1), the intermediate
  Aitken–Neville numerators print `x_{j-r}` and `(j+\xi+1)h` before simplifying to the accurate
  coefficients on line 719, proved in general in
  `Papers.arxiv_2010_00867.stencilPoly_eval_midpoint_aitken`.
-/

public section

open scoped Nat Topology

namespace Papers.arxiv_2010_00867

/-! ### 1. Uniform Grids and Dyadic Refinement -/

section UniformGrid

/-- The `m`-th node `x₀ + m * h` of a uniform one-dimensional grid with origin `x₀` and mesh
step `h`. -/
@[expose]
def gridNode (x₀ h : ℝ) (m : ℤ) : ℝ :=
  x₀ + (m : ℝ) * h

theorem gridNode_def (x₀ h : ℝ) :
    gridNode x₀ h = fun (m : ℤ) ↦ x₀ + (m : ℝ) * h := rfl

@[simp, grind =]
theorem gridNode_apply (x₀ h : ℝ) (m : ℤ) :
    gridNode x₀ h m = x₀ + (m : ℝ) * h := rfl

/-- On a uniform grid with positive step `0 < h`, `gridNode x₀ h` is strictly increasing. -/
theorem gridNode_strictMono {x₀ h : ℝ} (hh : 0 < h) :
    StrictMono (gridNode x₀ h) := by
  intro m n hmn
  simp only [gridNode_apply]
  have hlt : (m : ℝ) < (n : ℝ) := Int.cast_lt.mpr hmn
  linarith [mul_lt_mul_of_pos_right hlt hh]

/-- On a uniform grid with nonnegative step `0 ≤ h`, `gridNode x₀ h` is monotone. -/
theorem gridNode_mono {x₀ h : ℝ} (hh : 0 ≤ h) :
    Monotone (gridNode x₀ h) := by
  intro m n hmn
  simp only [gridNode_apply]
  have hle : (m : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr hmn
  linarith [mul_le_mul_of_nonneg_right hle hh]

/-- On a uniform grid with nonzero step `h ≠ 0`, `gridNode x₀ h` is injective. -/
theorem gridNode_injective {x₀ h : ℝ} (hh : h ≠ 0) :
    Function.Injective (gridNode x₀ h) := by
  intro m n hmn
  simp only [gridNode_apply, add_right_inj, mul_eq_mul_right_iff, hh, or_false,
    Int.cast_inj] at hmn
  exact hmn

/-- On a uniform grid with nonzero step `h ≠ 0`, `gridNode x₀ h` is injective on any index set. -/
theorem gridNode_injOn {x₀ h : ℝ} (hh : h ≠ 0) (s : Set ℤ) :
    Set.InjOn (gridNode x₀ h) s :=
  (gridNode_injective hh).injOn

/-- Difference between two uniform grid nodes in terms of their integer index displacement. -/
theorem gridNode_sub_gridNode (x₀ h : ℝ) (m n : ℤ) :
    gridNode x₀ h m - gridNode x₀ h n = ((m : ℝ) - (n : ℝ)) * h := by
  simp only [gridNode_apply]
  ring

/-- The cell midpoint `x_{j - 1/2} = x₀ + (j - 1 / 2) * h` between `gridNode x₀ h (j - 1)` and
`gridNode x₀ h j`. -/
@[expose]
noncomputable def gridMidpoint (x₀ h : ℝ) (j : ℤ) : ℝ :=
  x₀ + ((j : ℝ) - 1 / 2) * h

theorem gridMidpoint_def (x₀ h : ℝ) :
    gridMidpoint x₀ h = fun (j : ℤ) ↦ x₀ + ((j : ℝ) - 1 / 2) * h := rfl

@[simp, grind =]
theorem gridMidpoint_apply (x₀ h : ℝ) (j : ℤ) :
    gridMidpoint x₀ h j = x₀ + ((j : ℝ) - 1 / 2) * h := rfl

/-- For nonzero mesh step `h ≠ 0`, the midpoint `gridMidpoint x₀ h j` never coincides with any
grid node `gridNode x₀ h m`. -/
theorem gridMidpoint_ne_gridNode {x₀ h : ℝ} (hh : h ≠ 0) (j m : ℤ) :
    gridMidpoint x₀ h j ≠ gridNode x₀ h m := by
  intro heq
  simp only [gridMidpoint_apply, gridNode_apply, add_right_inj, mul_eq_mul_right_iff, hh,
    or_false] at heq
  have hint : ((2 * j - 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
    push_cast
    linarith
  have hparity := Int.cast_inj.mp hint
  omega

/-- For positive step `0 < h`, `gridNode x₀ h (j - 1)` lies strictly to the left of
`gridMidpoint x₀ h j`. -/
theorem gridNode_sub_one_lt_gridMidpoint {x₀ h : ℝ} (hh : 0 < h) (j : ℤ) :
    gridNode x₀ h (j - 1) < gridMidpoint x₀ h j := by
  simp only [gridNode_apply, gridMidpoint_apply, Int.cast_sub, Int.cast_one]
  linarith

/-- For positive step `0 < h`, `gridMidpoint x₀ h j` lies strictly to the left of
`gridNode x₀ h j`. -/
theorem gridMidpoint_lt_gridNode {x₀ h : ℝ} (hh : 0 < h) (j : ℤ) :
    gridMidpoint x₀ h j < gridNode x₀ h j := by
  simp only [gridNode_apply, gridMidpoint_apply]
  linarith

/-- Uniform mesh step `1 / N` for an `N`-subinterval discretization of `[0, 1]`. -/
@[expose]
noncomputable def dyadicStep (N : ℕ) : ℝ :=
  1 / (N : ℝ)

theorem dyadicStep_def (N : ℕ) :
    dyadicStep N = 1 / (N : ℝ) := rfl

@[simp, grind =]
theorem dyadicStep_apply (N : ℕ) :
    dyadicStep N = (N : ℝ)⁻¹ :=
  one_div (N : ℝ)

/-- The `j`-th node `j / N` of the uniform `N`-subinterval discretization of `[0, 1]`. -/
@[expose]
noncomputable def dyadicNode (N : ℕ) (j : ℤ) : ℝ :=
  gridNode 0 (dyadicStep N) j

theorem dyadicNode_def (N : ℕ) (j : ℤ) :
    dyadicNode N j = gridNode 0 (dyadicStep N) j := rfl

/-- Doubling the resolution parameter `N ↦ 2 * N` halves the mesh step `dyadicStep`. -/
theorem dyadicStep_two_mul (N : ℕ) :
    dyadicStep (2 * N) = dyadicStep N / 2 := by
  rw [dyadicStep_def, dyadicStep_def, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Even-indexed nodes on the doubled grid `2 * N` coincide with nodes on the coarse grid `N`. -/
theorem dyadicNode_two_mul_even {N : ℕ} (hN : N ≠ 0) (j : ℤ) :
    dyadicNode (2 * N) (2 * j) = dyadicNode N j := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [dyadicNode_def, dyadicNode_def, gridNode_apply, gridNode_apply, dyadicStep_def,
    dyadicStep_def]
  push_cast
  field_simp [hN']

/-- Odd-indexed nodes `2 * j - 1` on the doubled grid `2 * N` coincide with coarse-grid cell
midpoints `gridMidpoint 0 (dyadicStep N) j`. -/
theorem dyadicNode_two_mul_odd {N : ℕ} (hN : N ≠ 0) (j : ℤ) :
    dyadicNode (2 * N) (2 * j - 1) = gridMidpoint 0 (dyadicStep N) j := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [dyadicNode_def, gridNode_apply, gridMidpoint_apply, dyadicStep_def, dyadicStep_def]
  push_cast
  field_simp [hN']

end UniformGrid

/-! ### 2. Stencils and Lagrange Stencil Polynomials -/

section StencilPoly

/-- Integer index set `{j + b - a, …, j + b}` of the `(a + 1)`-point stencil `S_b^a` around cell
interface `j - 1/2`. -/
@[expose]
def stencilIndex (j : ℤ) (a b : ℕ) : Finset ℤ :=
  Finset.Icc (j + (b : ℤ) - (a : ℤ)) (j + (b : ℤ))

theorem stencilIndex_def (j : ℤ) (a b : ℕ) :
    stencilIndex j a b = Finset.Icc (j + (b : ℤ) - (a : ℤ)) (j + (b : ℤ)) := rfl

@[simp, grind =]
theorem mem_stencilIndex {j : ℤ} {a b : ℕ} {m : ℤ} :
    m ∈ stencilIndex j a b ↔ j + (b : ℤ) - (a : ℤ) ≤ m ∧ m ≤ j + (b : ℤ) :=
  Finset.mem_Icc

@[simp]
theorem card_stencilIndex (j : ℤ) (a b : ℕ) :
    (stencilIndex j a b).card = a + 1 := by
  rw [stencilIndex_def]
  have hcard := Int.card_Icc_of_le (a := j + (b : ℤ) - (a : ℤ)) (b := j + (b : ℤ)) (by omega)
  omega

/-- Inclusion between stencils anchored at the same cell index `j`. -/
theorem stencilIndex_subset_stencilIndex {j : ℤ} {a₁ b₁ a₂ b₂ : ℕ}
    (hb : b₁ ≤ b₂) (hab : a₁ + b₂ ≤ a₂ + b₁) :
    stencilIndex j a₁ b₁ ⊆ stencilIndex j a₂ b₂ := by
  intro m hm
  rw [mem_stencilIndex] at hm ⊢
  omega

/-- The Lagrange interpolating polynomial `p_b^a` of `f` on the uniform stencil
`stencilIndex j a b` with grid origin `x₀` and step `h`. -/
@[expose]
noncomputable def stencilPoly (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (a b : ℕ) : Polynomial ℝ :=
  Lagrange.interpolate (stencilIndex j a b) (gridNode x₀ h) (fun m ↦ f (gridNode x₀ h m))

theorem stencilPoly_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (a b : ℕ) :
    stencilPoly f x₀ h j a b =
      Lagrange.interpolate (stencilIndex j a b) (gridNode x₀ h) (fun m ↦ f (gridNode x₀ h m)) := rfl

/-- For nonzero step `h ≠ 0`, `stencilPoly f x₀ h j a b` interpolates `f` at every node of
`stencilIndex j a b`. -/
theorem stencilPoly_eval_gridNode {f : ℝ → ℝ} {x₀ h : ℝ} {j m : ℤ} {a b : ℕ}
    (hh : h ≠ 0) (hm : m ∈ stencilIndex j a b) :
    (stencilPoly f x₀ h j a b).eval (gridNode x₀ h m) = f (gridNode x₀ h m) :=
  Lagrange.eval_interpolate_at_node _ (gridNode_injOn hh _) hm

/-- The degree of `stencilPoly f x₀ h j a b` is strictly less than `a + 1`. -/
theorem degree_stencilPoly_lt (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (a b : ℕ) :
    (stencilPoly f x₀ h j a b).degree < ((a + 1 : ℕ) : WithBot ℕ) := by
  by_cases hh : h = 0
  · subst hh
    rcases eq_or_ne a 0 with rfl | ha
    · have hs : stencilIndex j 0 b = {j + (b : ℤ)} := by
        rw [stencilIndex_def, Nat.cast_zero, sub_zero, Finset.Icc_self]
      rw [stencilPoly_def, hs, Lagrange.interpolate_singleton]
      exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (Nat.zero_lt_succ 0))
    · have hzero : stencilPoly f x₀ 0 j a b = 0 := by
        rw [stencilPoly_def, Lagrange.interpolate_apply]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hex : ∃ n ∈ (stencilIndex j a b).erase m, True := by
          by_cases hm' : m = j + (b : ℤ)
          · refine ⟨j + (b : ℤ) - (a : ℤ), Finset.mem_erase.mpr ⟨?_, ?_⟩, trivial⟩
            · omega
            · rw [mem_stencilIndex]; omega
          · refine ⟨j + (b : ℤ), Finset.mem_erase.mpr ⟨Ne.symm hm', ?_⟩, trivial⟩
            rw [mem_stencilIndex]; omega
        rcases hex with ⟨n, hn, -⟩
        have hbas : Lagrange.basis (stencilIndex j a b) (gridNode x₀ 0) m = 0 := by
          rw [Lagrange.basis]
          refine Finset.prod_eq_zero hn ?_
          simp [gridNode_apply]
        rw [hbas, mul_zero]
      rw [hzero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
  · rw [stencilPoly_def, ← card_stencilIndex j a b]
    exact Lagrange.degree_interpolate_lt (fun m ↦ f (gridNode x₀ h m))
      (gridNode_injOn (x₀ := x₀) hh _)

/-- Polynomial reproduction: for `h ≠ 0`, any polynomial `P` of degree strictly less than `a + 1`
is reproduced identically by `stencilPoly`. -/
theorem stencilPoly_eq_of_degree_lt {P : Polynomial ℝ} {x₀ h : ℝ} {j : ℤ} {a b : ℕ}
    (hh : h ≠ 0) (hP : P.degree < ((a + 1 : ℕ) : WithBot ℕ)) :
    stencilPoly (fun x ↦ P.eval x) x₀ h j a b = P := by
  symm
  rw [stencilPoly_def]
  refine Lagrange.eq_interpolate (gridNode_injOn hh _) ?_
  simpa [card_stencilIndex] using hP

/-- Constant reproduction: for `h ≠ 0`, `stencilPoly` of a constant function `c` evaluates to `c`
everywhere. -/
theorem stencilPoly_const {x₀ h : ℝ} (hh : h ≠ 0) (c : ℝ) (j : ℤ) (a b : ℕ) (x : ℝ) :
    (stencilPoly (fun _ ↦ c) x₀ h j a b).eval x = c := by
  have hdeg : (Polynomial.C c).degree < ((a + 1 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_C_le.trans_lt (by norm_cast; omega)
  have hpoly : stencilPoly (fun y ↦ (Polynomial.C c).eval y) x₀ h j a b = Polynomial.C c :=
    stencilPoly_eq_of_degree_lt hh hdeg
  simpa using congrArg (Polynomial.eval x) hpoly

/-- Congruence of `stencilPoly` for functions agreeing on the closed stencil interval when `0 ≤ h`.
-/
theorem stencilPoly_congr {f g : ℝ → ℝ} {x₀ h : ℝ} {j : ℤ} {a b : ℕ} (hh : 0 ≤ h)
    (hfg : Set.EqOn f g
      (Set.Icc (gridNode x₀ h (j + (b : ℤ) - (a : ℤ))) (gridNode x₀ h (j + (b : ℤ))))) :
    stencilPoly f x₀ h j a b = stencilPoly g x₀ h j a b := by
  rw [stencilPoly_def, stencilPoly_def]
  refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun m hm ↦ ?_
  rw [mem_stencilIndex] at hm
  exact hfg ⟨gridNode_mono hh hm.1, gridNode_mono hh hm.2⟩

/-- Linearity of `stencilPoly` under pointwise subtraction of functions. -/
theorem stencilPoly_sub (f g : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (a b : ℕ) :
    stencilPoly (fun x ↦ f x - g x) x₀ h j a b =
      stencilPoly f x₀ h j a b - stencilPoly g x₀ h j a b := by
  rw [stencilPoly_def, stencilPoly_def, stencilPoly_def]
  exact (Lagrange.interpolate (stencilIndex j a b) (gridNode x₀ h)).map_sub
    (fun m ↦ f (gridNode x₀ h m)) (fun m ↦ g (gridNode x₀ h m))

/-- Translation and scale invariance of the Lagrange basis polynomial of `stencilIndex j a b`
evaluated at the cell midpoint `gridMidpoint x₀ h j`. -/
theorem lagrange_basis_stencil_eval_midpoint {x₀ h : ℝ} {j : ℤ} {a b : ℕ} {ξ : ℤ}
    (hh : h ≠ 0) (hξ : ξ ∈ Finset.Icc ((b : ℤ) - (a : ℤ)) (b : ℤ)) :
    (Lagrange.basis (stencilIndex j a b) (gridNode x₀ h) (j + ξ)).eval (gridMidpoint x₀ h j) =
      (Lagrange.basis (Finset.Icc ((b : ℤ) - (a : ℤ)) (b : ℤ)) (fun u : ℤ ↦ (u : ℝ)) ξ).eval
        (-1 / 2 : ℝ) := by
  have hjξ : j + ξ ∈ stencilIndex j a b := by
    rw [Finset.mem_Icc] at hξ
    rw [mem_stencilIndex]
    omega
  have hmid_ne : (-1 / 2 : ℝ) ≠ (ξ : ℝ) := by
    intro heq
    have hint : ((2 * ξ : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
    have hpar := Int.cast_inj.mp hint
    omega
  rw [Lagrange.eval_basis_not_at_node hjξ (gridMidpoint_ne_gridNode hh j (j + ξ)),
    Lagrange.eval_basis_not_at_node hξ hmid_ne,
    Lagrange.eval_nodal, Lagrange.eval_nodal, Lagrange.nodalWeight, Lagrange.nodalWeight]
  have hnodal :
      (∏ m ∈ stencilIndex j a b, (gridMidpoint x₀ h j - gridNode x₀ h m)) =
        h ^ (a + 1) * ∏ u ∈ Finset.Icc ((b : ℤ) - (a : ℤ)) (b : ℤ), (-1 / 2 - (u : ℝ)) := by
    have hpow : h ^ (a + 1) = ∏ _u ∈ Finset.Icc ((b : ℤ) - (a : ℤ)) (b : ℤ), h := by
      have hc := card_stencilIndex 0 a b
      have hcard : (Finset.Icc ((b : ℤ) - (a : ℤ)) (b : ℤ)).card = a + 1 := by
        simpa [stencilIndex_def] using hc
      rw [Finset.prod_const, hcard]
    rw [hpow, ← Finset.prod_mul_distrib]
    symm
    refine Finset.prod_bij' (fun u _ ↦ j + u) (fun m _ ↦ m - j) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_Icc] at hu
      rw [mem_stencilIndex]
      omega
    · intro m hm
      rw [mem_stencilIndex] at hm
      rw [Finset.mem_Icc]
      omega
    · intro _ _; omega
    · intro _ _; omega
    · intro u _
      simp only [gridMidpoint_apply, gridNode_apply, Int.cast_add]
      ring
  have hweight :
      (∏ m ∈ (stencilIndex j a b).erase (j + ξ),
          (gridNode x₀ h (j + ξ) - gridNode x₀ h m)⁻¹) =
        (h ^ a)⁻¹ *
          ∏ u ∈ (Finset.Icc ((b : ℤ) - (a : ℤ)) (b : ℤ)).erase ξ, ((ξ : ℝ) - (u : ℝ))⁻¹ := by
    have hpow_e : (h ^ a)⁻¹ =
        ∏ _u ∈ (Finset.Icc ((b : ℤ) - (a : ℤ)) (b : ℤ)).erase ξ, h⁻¹ := by
      have hc := card_stencilIndex 0 a b
      have hcard_Icc : (Finset.Icc ((b : ℤ) - (a : ℤ)) (b : ℤ)).card = a + 1 := by
        simpa [stencilIndex_def] using hc
      rw [Finset.prod_const, Finset.card_erase_of_mem hξ, hcard_Icc, Nat.add_sub_cancel, inv_pow]
    rw [hpow_e, ← Finset.prod_mul_distrib]
    symm
    refine Finset.prod_bij' (fun u _ ↦ j + u) (fun m _ ↦ m - j) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_erase, Finset.mem_Icc] at hu
      rw [Finset.mem_erase, mem_stencilIndex]
      omega
    · intro m hm
      rw [Finset.mem_erase, mem_stencilIndex] at hm
      rw [Finset.mem_erase, Finset.mem_Icc]
      omega
    · intro _ _; omega
    · intro _ _; omega
    · intro u _
      simp only [gridNode_apply, Int.cast_add, ← mul_inv]
      congr 1
      ring
  have hdiff : gridMidpoint x₀ h j - gridNode x₀ h (j + ξ) = h * (-1 / 2 - (ξ : ℝ)) := by
    simp only [gridMidpoint_apply, gridNode_apply, Int.cast_add]
    ring
  rw [hnodal, hweight, hdiff, mul_inv, pow_succ]
  have hha : h ^ a ≠ 0 := pow_ne_zero a hh
  field_simp [hh, hha, sub_ne_zero.mpr hmid_ne]

private lemma lagrange_basis_unit_eval_neg_half_ne_zero {a b : ℕ} {ξ : ℤ} :
    (Lagrange.basis (Finset.Icc ((b : ℤ) - (a : ℤ)) (b : ℤ)) (fun u : ℤ ↦ (u : ℝ)) ξ).eval
      (-1 / 2 : ℝ) ≠ 0 := by
  rw [Lagrange.basis, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro u hu
  rw [Finset.mem_erase] at hu
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X]
  have hne : (ξ : ℝ) ≠ (u : ℝ) := Int.cast_injective.ne hu.1.symm
  refine mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hne)) ?_
  intro hhalf
  have hint : ((2 * u : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hpar := Int.cast_inj.mp hint
  omega

/-- Every Lagrange basis polynomial of `stencilIndex j a b` is nonzero at the cell midpoint
`gridMidpoint x₀ h j` whenever `h ≠ 0`. -/
theorem lagrange_basis_stencil_eval_midpoint_ne_zero {x₀ h : ℝ} {j : ℤ} {a b : ℕ} {ξ : ℤ}
    (hh : h ≠ 0) (hξ : ξ ∈ Finset.Icc ((b : ℤ) - (a : ℤ)) (b : ℤ)) :
    (Lagrange.basis (stencilIndex j a b) (gridNode x₀ h) (j + ξ)).eval
      (gridMidpoint x₀ h j) ≠ 0 := by
  rw [lagrange_basis_stencil_eval_midpoint hh hξ]
  exact lagrange_basis_unit_eval_neg_half_ne_zero

/-- Grid-independent Lebesgue constant at the midpoint `x_{j - 1/2}` for the `(a + 1)`-point
stencil `S_b^a`. -/
@[expose]
noncomputable def stencilMidpointLebesgue (a b : ℕ) : ℝ :=
  ∑ ξ ∈ Finset.Icc ((b : ℤ) - (a : ℤ)) (b : ℤ),
    |(Lagrange.basis (Finset.Icc ((b : ℤ) - (a : ℤ)) (b : ℤ)) (fun u : ℤ ↦ (u : ℝ)) ξ).eval
      (-1 / 2 : ℝ)|

theorem stencilMidpointLebesgue_def (a b : ℕ) :
    stencilMidpointLebesgue a b =
      ∑ ξ ∈ Finset.Icc ((b : ℤ) - (a : ℤ)) (b : ℤ),
        |(Lagrange.basis (Finset.Icc ((b : ℤ) - (a : ℤ)) (b : ℤ)) (fun u : ℤ ↦ (u : ℝ)) ξ).eval
          (-1 / 2 : ℝ)| := rfl

/-- The midpoint Lebesgue constant `stencilMidpointLebesgue a b` is nonnegative. -/
theorem stencilMidpointLebesgue_nonneg (a b : ℕ) :
    0 ≤ stencilMidpointLebesgue a b :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma stencilPoly_eval_midpoint_eq_sum {f : ℝ → ℝ} {x₀ h : ℝ} {j : ℤ} {a b : ℕ}
    (hh : h ≠ 0) :
    (stencilPoly f x₀ h j a b).eval (gridMidpoint x₀ h j) =
      ∑ ξ ∈ Finset.Icc ((b : ℤ) - (a : ℤ)) (b : ℤ),
        f (gridNode x₀ h (j + ξ)) *
          (Lagrange.basis (Finset.Icc ((b : ℤ) - (a : ℤ)) (b : ℤ))
            (fun u : ℤ ↦ (u : ℝ)) ξ).eval (-1 / 2 : ℝ) := by
  rw [stencilPoly_def, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  symm
  refine Finset.sum_bij' (fun ξ _ ↦ j + ξ) (fun m _ ↦ m - j) ?_ ?_ ?_ ?_ ?_
  · intro ξ hξ
    rw [Finset.mem_Icc] at hξ
    rw [mem_stencilIndex]
    omega
  · intro m hm
    rw [mem_stencilIndex] at hm
    rw [Finset.mem_Icc]
    omega
  · intro _ _; omega
  · intro _ _; omega
  · intro ξ hξ
    simp only [Polynomial.eval_mul, Polynomial.eval_C,
      lagrange_basis_stencil_eval_midpoint hh hξ]

/-- Midpoint Lebesgue stability bound for `stencilPoly`: if `|f|` is bounded by `M` on the stencil
nodes, then the midpoint value of `stencilPoly f` is bounded by `stencilMidpointLebesgue a b * M`.
-/
theorem abs_stencilPoly_eval_midpoint_le {f : ℝ → ℝ} {x₀ h M : ℝ} {j : ℤ} {a b : ℕ}
    (hh : h ≠ 0)
    (hf : ∀ m ∈ stencilIndex j a b, |f (gridNode x₀ h m)| ≤ M) :
    |(stencilPoly f x₀ h j a b).eval (gridMidpoint x₀ h j)| ≤
      stencilMidpointLebesgue a b * M := by
  rw [stencilPoly_eval_midpoint_eq_sum hh, stencilMidpointLebesgue_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun ξ hξ ↦ ?_
  rw [abs_mul, mul_comm]
  have hm : j + ξ ∈ stencilIndex j a b := by
    rw [Finset.mem_Icc] at hξ
    rw [mem_stencilIndex]
    omega
  exact mul_le_mul_of_nonneg_left (hf (j + ξ) hm) (abs_nonneg _)

/-- Perturbation bound at the cell midpoint comparing `stencilPoly f` and `stencilPoly g` in terms
of a uniform nodal discrepancy `E`. -/
theorem abs_stencilPoly_sub_eval_midpoint_le {f g : ℝ → ℝ} {x₀ h E : ℝ} {j : ℤ} {a b : ℕ}
    (hh : h ≠ 0)
    (hfg : ∀ m ∈ stencilIndex j a b, |f (gridNode x₀ h m) - g (gridNode x₀ h m)| ≤ E) :
    |(stencilPoly f x₀ h j a b).eval (gridMidpoint x₀ h j) -
        (stencilPoly g x₀ h j a b).eval (gridMidpoint x₀ h j)| ≤
      stencilMidpointLebesgue a b * E := by
  rw [← Polynomial.eval_sub, ← stencilPoly_sub]
  exact abs_stencilPoly_eval_midpoint_le hh hfg

end StencilPoly

/-! ### 3. Centered `(2r)`-Point Linear Interpolation -/

section CenteredLinear

/-- Centered `(2r)`-point Lagrange midpoint weight `\beta_\xi^{2r-1}` for `\xi \in \{-r, …, r-1\}`
evaluating the centered stencil polynomial `p_{r-1}^{2r-1}` at `x_{j - 1/2}`. -/
@[expose]
noncomputable def centeredLinearWeight (r : ℕ) (ξ : ℤ) : ℝ :=
  ((-1 : ℝ) ^ (2 * r - 1) / (2 : ℝ) ^ (2 * r - 1)) *
    ∏ m ∈ (Finset.Icc (-(r : ℤ)) ((r : ℤ) - 1)).erase ξ,
      (2 * (m : ℝ) + 1) / ((ξ : ℝ) - (m : ℝ))

theorem centeredLinearWeight_def (r : ℕ) (ξ : ℤ) :
    centeredLinearWeight r ξ =
      ((-1 : ℝ) ^ (2 * r - 1) / (2 : ℝ) ^ (2 * r - 1)) *
        ∏ m ∈ (Finset.Icc (-(r : ℤ)) ((r : ℤ) - 1)).erase ξ,
          (2 * (m : ℝ) + 1) / ((ξ : ℝ) - (m : ℝ)) := rfl

private lemma centeredLinearWeight_eq_lagrange_basis {r : ℕ} {ξ : ℤ} (hr : 1 ≤ r)
    (hξ : ξ ∈ Finset.Icc (-(r : ℤ)) ((r : ℤ) - 1)) :
    centeredLinearWeight r ξ =
      (Lagrange.basis (Finset.Icc (-(r : ℤ)) ((r : ℤ) - 1)) (fun u : ℤ ↦ (u : ℝ)) ξ).eval
        (-1 / 2 : ℝ) := by
  have hcard_Icc : (Finset.Icc (-(r : ℤ)) ((r : ℤ) - 1)).card = 2 * r := by
    have hc := Int.card_Icc_of_le (a := -(r : ℤ)) (b := (r : ℤ) - 1) (by omega)
    omega
  have hcard_erase : ((Finset.Icc (-(r : ℤ)) ((r : ℤ) - 1)).erase ξ).card = 2 * r - 1 := by
    rw [Finset.card_erase_of_mem hξ, hcard_Icc]
  rw [Lagrange.basis, Polynomial.eval_prod]
  have hprod :
      (∏ m ∈ (Finset.Icc (-(r : ℤ)) ((r : ℤ) - 1)).erase ξ,
        (Lagrange.basisDivisor (ξ : ℝ) (m : ℝ)).eval (-1 / 2 : ℝ)) =
      ∏ m ∈ (Finset.Icc (-(r : ℤ)) ((r : ℤ) - 1)).erase ξ,
        ((-1 / 2 : ℝ) * ((2 * (m : ℝ) + 1) / ((ξ : ℝ) - (m : ℝ)))) := by
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    ring
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, hcard_erase, centeredLinearWeight_def,
    div_pow]

/-- Expansion of the centered `(2r)`-point stencil polynomial `p_{r-1}^{2r-1}` at the cell midpoint
`gridMidpoint x₀ h j` in terms of `centeredLinearWeight`. -/
theorem stencilPoly_centered_eval_midpoint {f : ℝ → ℝ} {x₀ h : ℝ} {j : ℤ} {r : ℕ}
    (hr : 1 ≤ r) (hh : h ≠ 0) :
    (stencilPoly f x₀ h j (2 * r - 1) (r - 1)).eval (gridMidpoint x₀ h j) =
      ∑ ξ ∈ Finset.Icc (-(r : ℤ)) ((r : ℤ) - 1),
        centeredLinearWeight r ξ * f (gridNode x₀ h (j + ξ)) := by
  rw [stencilPoly_eval_midpoint_eq_sum hh]
  have hIcc :
      Finset.Icc (((r - 1 : ℕ) : ℤ) - ((2 * r - 1 : ℕ) : ℤ)) ((r - 1 : ℕ) : ℤ) =
        Finset.Icc (-(r : ℤ)) ((r : ℤ) - 1) := by
    congr 1 <;> omega
  rw [hIcc]
  refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
  rw [← centeredLinearWeight_eq_lagrange_basis hr hξ, mul_comm]

/-- Reflection symmetry `\beta_{-\xi}^{2r-1} = \beta_{\xi-1}^{2r-1}` of the centered `(2r)`-point
Lagrange midpoint weights for `1 ≤ ξ ≤ r`. -/
theorem centeredLinearWeight_symm {r : ℕ} {ξ : ℤ} (hr : 1 ≤ r) (hξ₁ : 1 ≤ ξ)
    (hξ₂ : ξ ≤ (r : ℤ)) :
    centeredLinearWeight r (-ξ) = centeredLinearWeight r (ξ - 1) := by
  have hmem₁ : -ξ ∈ Finset.Icc (-(r : ℤ)) ((r : ℤ) - 1) := by
    rw [Finset.mem_Icc]
    omega
  have hmem₂ : ξ - 1 ∈ Finset.Icc (-(r : ℤ)) ((r : ℤ) - 1) := by
    rw [Finset.mem_Icc]
    omega
  rw [centeredLinearWeight_eq_lagrange_basis hr hmem₁,
    centeredLinearWeight_eq_lagrange_basis hr hmem₂,
    Lagrange.basis, Lagrange.basis, Polynomial.eval_prod, Polynomial.eval_prod]
  refine Finset.prod_bij' (fun m _ ↦ -1 - m) (fun m _ ↦ -1 - m) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_erase, Finset.mem_Icc] at hm ⊢
    omega
  · intro m hm
    rw [Finset.mem_erase, Finset.mem_Icc] at hm ⊢
    omega
  · intro _ _; omega
  · intro _ _; omega
  · intro m hm
    rw [Finset.mem_erase] at hm
    have hne₁ : ((-ξ : ℤ) : ℝ) - (m : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Int.cast_injective.ne hm.1.symm)
    have hne₂ : ((ξ - 1 : ℤ) : ℝ) - ((-1 - m : ℤ) : ℝ) ≠ 0 := by
      push_cast
      intro hzero
      apply hne₁
      push_cast
      linarith
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    push_cast at hne₁ hne₂ ⊢
    field_simp [hne₁, hne₂]
    ring

/-- Partition of unity for the centered `(2r)`-point Lagrange midpoint weights. -/
theorem sum_centeredLinearWeight {r : ℕ} (hr : 1 ≤ r) :
    ∑ ξ ∈ Finset.Icc (-(r : ℤ)) ((r : ℤ) - 1), centeredLinearWeight r ξ = 1 := by
  have heval := stencilPoly_centered_eval_midpoint
    (f := fun _ ↦ (1 : ℝ)) (x₀ := 0) (j := 0) hr one_ne_zero
  rw [stencilPoly_const one_ne_zero 1 0 (2 * r - 1) (r - 1) (gridMidpoint 0 1 0)] at heval
  simpa using heval.symm

end CenteredLinear

/-! ### 4. Aitken–Neville Stencil Midpoint Recurrence -/

section AitkenNeville

/-- Aitken–Neville midpoint recurrence: for `1 ≤ a`, `1 ≤ b`, and `h ≠ 0`, the `(a + 1)`-point
stencil interpolant `p_b^a` at `gridMidpoint x₀ h j` is an explicit affine combination of the
`a`-point sub-stencil interpolants `p_{b-1}^{a-1}` and `p_b^{a-1}`. -/
theorem stencilPoly_eval_midpoint_aitken {f : ℝ → ℝ} {x₀ h : ℝ} {j : ℤ} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hh : h ≠ 0) :
    (stencilPoly f x₀ h j a b).eval (gridMidpoint x₀ h j) =
      ((2 * (b : ℝ) + 1) / (2 * (a : ℝ))) *
        (stencilPoly f x₀ h j (a - 1) (b - 1)).eval (gridMidpoint x₀ h j) +
      ((2 * (a : ℝ) - 2 * (b : ℝ) - 1) / (2 * (a : ℝ))) *
        (stencilPoly f x₀ h j (a - 1) b).eval (gridMidpoint x₀ h j) := by
  set iL : ℤ := j + (b : ℤ) - (a : ℤ)
  set iR : ℤ := j + (b : ℤ)
  have hiL : iL ∈ stencilIndex j a b := by
    rw [mem_stencilIndex]
    omega
  have hiR : iR ∈ stencilIndex j a b := by
    rw [mem_stencilIndex]
    omega
  have hne : iL ≠ iR := by omega
  have heraseR : (stencilIndex j a b).erase iR = stencilIndex j (a - 1) (b - 1) := by
    ext m
    simp only [Finset.mem_erase, mem_stencilIndex, iR]
    omega
  have heraseL : (stencilIndex j a b).erase iL = stencilIndex j (a - 1) b := by
    ext m
    simp only [Finset.mem_erase, mem_stencilIndex, iL]
    omega
  have haitken := Lagrange.interpolate_eq_add_interpolate_erase
    (v := gridNode x₀ h) (r := fun m ↦ f (gridNode x₀ h m))
    (gridNode_injOn (x₀ := x₀) hh _) hiL hiR hne
  rw [heraseR, heraseL] at haitken
  have heval := congrArg (Polynomial.eval (gridMidpoint x₀ h j)) haitken
  simp only [← stencilPoly_def, Polynomial.eval_add, Polynomial.eval_mul] at heval
  rw [heval]
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv₁ :
      (Lagrange.basisDivisor (gridNode x₀ h iL) (gridNode x₀ h iR)).eval
        (gridMidpoint x₀ h j) = (2 * (b : ℝ) + 1) / (2 * (a : ℝ)) := by
    have hden : gridNode x₀ h iL - gridNode x₀ h iR = -(a : ℝ) * h := by
      simp only [gridNode_apply, iL, iR]
      push_cast
      ring
    have hden_ne : gridNode x₀ h iL - gridNode x₀ h iR ≠ 0 := by
      rw [hden]
      exact mul_ne_zero (neg_ne_zero.mpr ha') hh
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    rw [hden]
    simp only [gridMidpoint_apply, gridNode_apply, iR]
    push_cast
    field_simp [ha', hh]
    ring
  have hdiv₂ :
      (Lagrange.basisDivisor (gridNode x₀ h iR) (gridNode x₀ h iL)).eval
        (gridMidpoint x₀ h j) = (2 * (a : ℝ) - 2 * (b : ℝ) - 1) / (2 * (a : ℝ)) := by
    have hden : gridNode x₀ h iR - gridNode x₀ h iL = (a : ℝ) * h := by
      simp only [gridNode_apply, iL, iR]
      push_cast
      ring
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    rw [hden]
    simp only [gridMidpoint_apply, gridNode_apply, iL]
    push_cast
    field_simp [ha', hh]
    ring
  rw [hdiv₁, hdiv₂]
  ring

end AitkenNeville

/-! ### 5. Taylor–Lagrange Midpoint Error Bound -/

section TaylorError

private noncomputable def localTaylorPoly (f : ℝ → ℝ) (A B xL : ℝ) (a : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (a + 1),
    Polynomial.C (((k ! : ℝ)⁻¹) * iteratedDerivWithin k f (Set.Icc A B) xL) *
      (Polynomial.X - Polynomial.C xL) ^ k

private lemma eval_localTaylorPoly (f : ℝ → ℝ) (A B xL : ℝ) (a : ℕ) (x : ℝ) :
    (localTaylorPoly f A B xL a).eval x = taylorWithinEval f a (Set.Icc A B) xL x := by
  rw [localTaylorPoly, taylor_within_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, smul_eq_mul]
  ring

private lemma degree_localTaylorPoly_lt (f : ℝ → ℝ) (A B xL : ℝ) (a : ℕ) :
    (localTaylorPoly f A B xL a).degree < ((a + 1 : ℕ) : WithBot ℕ) := by
  rw [localTaylorPoly]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (a + 1))).mpr ?_
  intro k hk
  rw [Finset.mem_range] at hk
  refine (Polynomial.degree_mul_le _ _).trans_lt ?_
  refine (add_le_add Polynomial.degree_C_le (Polynomial.degree_pow_le _ _)).trans_lt ?_
  rw [Polynomial.degree_X_sub_C, zero_add, nsmul_eq_mul, mul_one]
  exact WithBot.coe_lt_coe.mpr hk

private lemma abs_sub_taylorWithinEval_Icc_le {f : ℝ → ℝ} {A B xL x M : ℝ} {a : ℕ}
    (hAB : A < B) (hf : ContDiffOn ℝ (a + 1) f (Set.Icc A B))
    (hxL : xL ∈ Set.Icc A B) (hx : x ∈ Set.Icc xL B)
    (hM : ∀ y ∈ Set.Icc A B, |iteratedDerivWithin (a + 1) f (Set.Icc A B) y| ≤ M) :
    |f x - taylorWithinEval f a (Set.Icc A B) xL x| ≤ M * (x - xL) ^ (a + 1) / (a ! : ℝ) := by
  have hf_diff : DifferentiableOn ℝ (iteratedDerivWithin a f (Set.Icc A B)) (Set.Icc A B) :=
    hf.differentiableOn_iteratedDerivWithin (mod_cast a.lt_succ_self) (uniqueDiffOn_Icc hAB)
  have hsub : Set.Icc xL x ⊆ Set.Icc A B :=
    fun y hy ↦ ⟨hxL.1.trans hy.1, hy.2.trans hx.2⟩
  have hderiv : ∀ t ∈ Set.Icc xL x,
      HasDerivWithinAt (fun y ↦ taylorWithinEval f a (Set.Icc A B) y x)
        (((a ! : ℝ)⁻¹ * (x - t) ^ a) • iteratedDerivWithin (a + 1) f (Set.Icc A B) t)
        (Set.Icc xL x) t := fun t ht ↦
    (hasDerivWithinAt_taylorWithinEval_at_Icc x hAB (hsub ht) hf.of_succ hf_diff).mono hsub
  have hbound : ∀ y ∈ Set.Ico xL x,
      ‖(((a ! : ℝ)⁻¹ * (x - y) ^ a) • iteratedDerivWithin (a + 1) f (Set.Icc A B) y)‖ ≤
        (a ! : ℝ)⁻¹ * (x - xL) ^ a * M := by
    rintro y ⟨hyL, hyx⟩
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast, abs_pow,
      abs_of_nonneg (by linarith), mul_assoc, mul_assoc]
    have hpow : (x - y) ^ a ≤ (x - xL) ^ a := by gcongr
    have hMy : |iteratedDerivWithin (a + 1) f (Set.Icc A B) y| ≤ M :=
      hM y (hsub ⟨hyL, hyx.le⟩)
    exact mul_le_mul_of_nonneg_left (mul_le_mul hpow hMy (abs_nonneg _)
      (pow_nonneg (by linarith) _)) (inv_nonneg.mpr (Nat.cast_nonneg a !))
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound x
    (Set.right_mem_Icc.mpr hx.1)
  simp only [taylorWithinEval_self, Real.norm_eq_abs] at hmvt
  refine hmvt.trans_eq ?_
  ring

/-- Uniform Taylor–Lagrange midpoint error bound: if `f` is `C^{a+1}` on `[A, B]` with `1 ≤ a` and
`b < a`, then there exists `K ≥ 0` such that on every uniform stencil contained in `[A, B]` with
step `0 < h`, the midpoint interpolation error is at most `K * h ^ (a + 1)`. -/
theorem exists_stencilPoly_midpoint_error_bound {f : ℝ → ℝ} {A B : ℝ} {a b : ℕ}
    (hAB : A < B) (ha : 1 ≤ a) (hba : b < a)
    (hf : ContDiffOn ℝ (a + 1) f (Set.Icc A B)) :
    ∃ K ≥ 0, ∀ (x₀ h : ℝ) (j : ℤ), 0 < h →
      Set.Icc (gridNode x₀ h (j + (b : ℤ) - (a : ℤ))) (gridNode x₀ h (j + (b : ℤ))) ⊆
        Set.Icc A B →
      |f (gridMidpoint x₀ h j) -
          (stencilPoly f x₀ h j a b).eval (gridMidpoint x₀ h j)| ≤ K * h ^ (a + 1) := by
  have ha_pos : 0 < (a : ℝ) := by exact_mod_cast ha
  have hg_cont : ContinuousOn (fun y ↦ |iteratedDerivWithin (a + 1) f (Set.Icc A B) y|)
      (Set.Icc A B) :=
    (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hAB)).abs
  obtain ⟨y₀, _, hy₀⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hAB.le) hg_cont
  set M : ℝ := |iteratedDerivWithin (a + 1) f (Set.Icc A B) y₀|
  have hM0 : 0 ≤ M := abs_nonneg _
  set C₀ : ℝ := M * (a : ℝ) ^ (a + 1) / (a ! : ℝ)
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨(1 + stencilMidpointLebesgue a b) * C₀,
    mul_nonneg (by linarith [stencilMidpointLebesgue_nonneg a b]) hC₀, ?_⟩
  intro x₀ h j hh hsub
  set xL : ℝ := gridNode x₀ h (j + (b : ℤ) - (a : ℤ))
  set xR : ℝ := gridNode x₀ h (j + (b : ℤ))
  set xm : ℝ := gridMidpoint x₀ h j
  have hxLR : xL < xR := by
    have hlt : j + (b : ℤ) - (a : ℤ) < j + (b : ℤ) := by omega
    exact gridNode_strictMono hh hlt
  have hxL_AB : xL ∈ Set.Icc A B := hsub (Set.left_mem_Icc.mpr hxLR.le)
  have hxm_st : xm ∈ Set.Icc xL xR := by
    have hba' : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hba
    have hb0 : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
    refine ⟨?_, ?_⟩
    · simp only [xL, xm, gridNode_apply, gridMidpoint_apply]
      push_cast
      nlinarith
    · simp only [xR, xm, gridNode_apply, gridMidpoint_apply]
      push_cast
      nlinarith
  have hspan : xR - xL = (a : ℝ) * h := by
    simp only [xL, xR, gridNode_sub_gridNode]
    push_cast
    ring
  have hpoint_err : ∀ x ∈ Set.Icc xL xR,
      |f x - (localTaylorPoly f A B xL a).eval x| ≤ C₀ * h ^ (a + 1) := by
    intro x hx
    rw [eval_localTaylorPoly]
    have hrem := abs_sub_taylorWithinEval_Icc_le hAB hf hxL_AB
      ⟨hx.1, (hsub (Set.right_mem_Icc.mpr hxLR.le)).2 |> hx.2.trans⟩
      (fun y hy ↦ isMaxOn_iff.mp hy₀ y hy)
    refine hrem.trans ?_
    have hdx : x - xL ≤ (a : ℝ) * h := by linarith [hx.2, hspan]
    have hpow : (x - xL) ^ (a + 1) ≤ ((a : ℝ) * h) ^ (a + 1) :=
      pow_le_pow_left₀ (by linarith [hx.1]) hdx (a + 1)
    calc
      M * (x - xL) ^ (a + 1) / (a ! : ℝ)
        ≤ M * ((a : ℝ) * h) ^ (a + 1) / (a ! : ℝ) := by gcongr
      _ = C₀ * h ^ (a + 1) := by simp only [C₀, mul_pow]; ring
  have hrepro :
      stencilPoly (fun x ↦ (localTaylorPoly f A B xL a).eval x) x₀ h j a b =
        localTaylorPoly f A B xL a :=
    stencilPoly_eq_of_degree_lt hh.ne' (degree_localTaylorPoly_lt f A B xL a)
  have hmid_err : |f xm - (localTaylorPoly f A B xL a).eval xm| ≤ C₀ * h ^ (a + 1) :=
    hpoint_err xm hxm_st
  have hinterp_err :
      |(localTaylorPoly f A B xL a).eval xm - (stencilPoly f x₀ h j a b).eval xm| ≤
        stencilMidpointLebesgue a b * (C₀ * h ^ (a + 1)) := by
    rw [← hrepro]
    refine abs_stencilPoly_sub_eval_midpoint_le hh.ne' fun m hm ↦ ?_
    rw [mem_stencilIndex] at hm
    rw [abs_sub_comm]
    exact hpoint_err (gridNode x₀ h m) ⟨gridNode_mono hh.le hm.1, gridNode_mono hh.le hm.2⟩
  have htri :
      |f xm - (stencilPoly f x₀ h j a b).eval xm| ≤
        |f xm - (localTaylorPoly f A B xL a).eval xm| +
          |(localTaylorPoly f A B xL a).eval xm - (stencilPoly f x₀ h j a b).eval xm| := by
    simpa using abs_sub_le (f xm) ((localTaylorPoly f A B xL a).eval xm)
      ((stencilPoly f x₀ h j a b).eval xm)
  have hpos : 0 < (a : ℝ) * h := mul_pos ha_pos hh
  linarith [hpos]

/-- Centered `(2r)`-point midpoint error bound: if `f` is `C^{2r}` on `[A, B]` with `1 ≤ r`, then
there exists `K ≥ 0` such that on every centered `(2r)`-point stencil `[x_{j-r}, x_{j+r-1}]`
contained in `[A, B]` with step `0 < h`, the midpoint error is at most `K * h ^ (2 * r)`. -/
theorem exists_centered_stencilPoly_midpoint_error_bound {f : ℝ → ℝ} {A B : ℝ} {r : ℕ}
    (hAB : A < B) (hr : 1 ≤ r) (hf : ContDiffOn ℝ (2 * r) f (Set.Icc A B)) :
    ∃ K ≥ 0, ∀ (x₀ h : ℝ) (j : ℤ), 0 < h →
      Set.Icc (gridNode x₀ h (j - (r : ℤ))) (gridNode x₀ h (j + (r : ℤ) - 1)) ⊆
        Set.Icc A B →
      |f (gridMidpoint x₀ h j) -
          (stencilPoly f x₀ h j (2 * r - 1) (r - 1)).eval (gridMidpoint x₀ h j)| ≤
        K * h ^ (2 * r) := by
  have ha : 1 ≤ 2 * r - 1 := by omega
  have hba : r - 1 < 2 * r - 1 := by omega
  have hf' : ContDiffOn ℝ ((2 * r - 1 : ℕ) + 1) f (Set.Icc A B) := by
    have heq : (((2 * r - 1 : ℕ) : WithTop ℕ∞) + 1) = (2 * (r : WithTop ℕ∞)) := by
      have hnat : (2 * r - 1) + 1 = 2 * r := by omega
      exact_mod_cast hnat
    rwa [heq]
  obtain ⟨K, hK0, hK⟩ := exists_stencilPoly_midpoint_error_bound hAB ha hba hf'
  refine ⟨K, hK0, fun x₀ h j hh hsub ↦ ?_⟩
  have hL : j + ((r - 1 : ℕ) : ℤ) - ((2 * r - 1 : ℕ) : ℤ) = j - (r : ℤ) := by omega
  have hR : j + ((r - 1 : ℕ) : ℤ) = j + (r : ℤ) - 1 := by omega
  have hexp : 2 * r - 1 + 1 = 2 * r := by omega
  rw [← hexp]
  exact hK x₀ h j hh (by rwa [hL, hR])

/-- Asymptotic `O(h^{2r})` midpoint accuracy of the centered `(2r)`-point stencil polynomial over
`𝓝[>] (0 : ℝ)` along any grid family eventually contained in `[A, B]`. -/
theorem centered_stencilPoly_midpoint_isBigO {f : ℝ → ℝ} {A B : ℝ} {r : ℕ}
    {x₀ : ℝ → ℝ} {j : ℝ → ℤ} (hAB : A < B) (hr : 1 ≤ r)
    (hf : ContDiffOn ℝ (2 * r) f (Set.Icc A B))
    (hsub : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Set.Icc (gridNode (x₀ h) h (j h - (r : ℤ))) (gridNode (x₀ h) h (j h + (r : ℤ) - 1)) ⊆
        Set.Icc A B) :
    (fun h ↦ f (gridMidpoint (x₀ h) h (j h)) -
        (stencilPoly f (x₀ h) h (j h) (2 * r - 1) (r - 1)).eval
          (gridMidpoint (x₀ h) h (j h))) =O[𝓝[>] (0 : ℝ)]
      fun h ↦ h ^ (2 * r) := by
  obtain ⟨K, _, hK⟩ := exists_centered_stencilPoly_midpoint_error_bound hAB hr hf
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [self_mem_nhdsWithin, hsub] with h hh hsub_h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hh (2 * r))]
  exact hK (x₀ h) h (j h) hh hsub_h

end TaylorError

/-! ### 6. WENO Combination and Piecewise-Smooth Isolated Jump Predicate -/

section WenoAndJump

/-- Weighted combination polynomial `q(x) = ∑_{k=0}^{r-1} ω_k p_k^r(x)` of the `r` candidate
`(r + 1)`-point sub-stencil polynomials around cell interface `j - 1/2`. -/
@[expose]
noncomputable def wenoPoly (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r : ℕ) (ω : ℕ → ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range r, Polynomial.C (ω k) * stencilPoly f x₀ h j r k

theorem wenoPoly_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r : ℕ) (ω : ℕ → ℝ) :
    wenoPoly f x₀ h j r ω =
      ∑ k ∈ Finset.range r, Polynomial.C (ω k) * stencilPoly f x₀ h j r k := rfl

/-- Weighted midpoint approximation `\hat{f}_{j - 1/2} = ∑_{k=0}^{r-1} ω_k p_k^r(x_{j - 1/2})`. -/
@[expose]
noncomputable def wenoApprox (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range r, ω k * (stencilPoly f x₀ h j r k).eval (gridMidpoint x₀ h j)

theorem wenoApprox_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r : ℕ) (ω : ℕ → ℝ) :
    wenoApprox f x₀ h j r ω =
      ∑ k ∈ Finset.range r, ω k * (stencilPoly f x₀ h j r k).eval (gridMidpoint x₀ h j) := rfl

/-- Evaluating `wenoPoly` at `gridMidpoint x₀ h j` agrees with `wenoApprox`. -/
theorem wenoPoly_eval_midpoint (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r : ℕ) (ω : ℕ → ℝ) :
    (wenoPoly f x₀ h j r ω).eval (gridMidpoint x₀ h j) = wenoApprox f x₀ h j r ω := by
  simp [wenoPoly_def, wenoApprox_def, Polynomial.eval_finsetSum]

/-- Predicate asserting that `f : ℝ → ℝ` is piecewise `C^n` on `[A, B]` with a single jump
discontinuity at `x_d ∈ (A, B)`, agreeing with smooth branches `f_L, f_R ∈ C^n([A, B])` on
`[A, x_d)` and `(x_d, B]` respectively and taking one of the two branch values at `x_d`. -/
@[expose]
def HasIsolatedStencilJump (f : ℝ → ℝ) (A B x_d : ℝ) (n : ℕ) : Prop :=
  A < B ∧ x_d ∈ Set.Ioo A B ∧
    ∃ f_L f_R : ℝ → ℝ,
      ContDiffOn ℝ n f_L (Set.Icc A B) ∧
      ContDiffOn ℝ n f_R (Set.Icc A B) ∧
      f_L x_d ≠ f_R x_d ∧
      Set.EqOn f f_L (Set.Ico A x_d) ∧
      Set.EqOn f f_R (Set.Ioc x_d B) ∧
      (f x_d = f_L x_d ∨ f x_d = f_R x_d)

theorem hasIsolatedStencilJump_def (f : ℝ → ℝ) (A B x_d : ℝ) (n : ℕ) :
    HasIsolatedStencilJump f A B x_d n =
      (A < B ∧ x_d ∈ Set.Ioo A B ∧
        ∃ f_L f_R : ℝ → ℝ,
          ContDiffOn ℝ n f_L (Set.Icc A B) ∧
          ContDiffOn ℝ n f_R (Set.Icc A B) ∧
          f_L x_d ≠ f_R x_d ∧
          Set.EqOn f f_L (Set.Ico A x_d) ∧
          Set.EqOn f f_R (Set.Ioc x_d B) ∧
          (f x_d = f_L x_d ∨ f x_d = f_R x_d)) := rfl

@[simp, grind =]
theorem hasIsolatedStencilJump_iff {f : ℝ → ℝ} {A B x_d : ℝ} {n : ℕ} :
    HasIsolatedStencilJump f A B x_d n ↔
      A < B ∧ x_d ∈ Set.Ioo A B ∧
        ∃ f_L f_R : ℝ → ℝ,
          ContDiffOn ℝ n f_L (Set.Icc A B) ∧
          ContDiffOn ℝ n f_R (Set.Icc A B) ∧
          f_L x_d ≠ f_R x_d ∧
          Set.EqOn f f_L (Set.Ico A x_d) ∧
          Set.EqOn f f_R (Set.Ioc x_d B) ∧
          (f x_d = f_L x_d ∨ f x_d = f_R x_d) := Iff.rfl

/-- Monotonicity of `HasIsolatedStencilJump` in the smoothness order `m ≤ n`. -/
theorem HasIsolatedStencilJump.of_le {f : ℝ → ℝ} {A B x_d : ℝ} {m n : ℕ}
    (hmn : m ≤ n) (hf : HasIsolatedStencilJump f A B x_d n) :
    HasIsolatedStencilJump f A B x_d m := by
  rcases hf with ⟨hAB, hxd, f_L, f_R, hfL, hfR, hne, heqL, heqR, hval⟩
  exact ⟨hAB, hxd, f_L, f_R, hfL.of_le (Nat.cast_le.mpr hmn),
    hfR.of_le (Nat.cast_le.mpr hmn), hne, heqL, heqR, hval⟩

/-- If `f` has an isolated jump at `x_d ∈ [a, b]` inside `(A, B)` and is one-sided continuous from
the exterior at both endpoints `a` and `b`, then `f` agrees with its smooth branches `f_L` and
`f_R` on the closed exterior subintervals `[A, a]` and `[b, B]`. -/
theorem HasIsolatedStencilJump.exists_smooth_branches_of_subinterval
    {f : ℝ → ℝ} {A B x_d a b : ℝ} {n : ℕ}
    (hf : HasIsolatedStencilJump f A B x_d n)
    (hAa : A < a) (hab : a < b) (hbB : b < B) (hxd : x_d ∈ Set.Icc a b)
    (hca : ContinuousWithinAt f (Set.Iic a) a)
    (hcb : ContinuousWithinAt f (Set.Ici b) b) :
    ∃ f_L f_R : ℝ → ℝ,
      ContDiffOn ℝ n f_L (Set.Icc A B) ∧
      ContDiffOn ℝ n f_R (Set.Icc A B) ∧
      f_L x_d ≠ f_R x_d ∧
      Set.EqOn f f_L (Set.Icc A a) ∧
      Set.EqOn f f_R (Set.Icc b B) := by
  rcases hf with ⟨_, _, f_L, f_R, hfL, hfR, hne, heqL, heqR, _⟩
  refine ⟨f_L, f_R, hfL, hfR, hne, ?_, ?_⟩
  · have ha_AB : a ∈ Set.Icc A B := ⟨hAa.le, (hab.trans hbB).le⟩
    have hIcc_nhdsL : Set.Icc A B ∈ 𝓝[<] a :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT hAa)
        fun y hy ↦ ⟨hy.1.le, hy.2.le.trans ha_AB.2⟩
    have hfL_lt : Filter.Tendsto f_L (𝓝[<] a) (𝓝 (f_L a)) :=
      ((hfL.continuousOn.continuousWithinAt ha_AB).mono_of_mem_nhdsWithin hIcc_nhdsL).tendsto
    have hf_lt : Filter.Tendsto f (𝓝[<] a) (𝓝 (f a)) :=
      (hca.mono Set.Iio_subset_Iic_self).tendsto
    have hevL : f =ᶠ[𝓝[<] a] f_L :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hAa)
        fun y hy ↦ heqL ⟨hy.1.le, hy.2.trans_le hxd.1⟩
    have hfa : f a = f_L a := tendsto_nhds_unique hf_lt (hfL_lt.congr' hevL.symm)
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hxa
    · exact hfa
    · exact heqL ⟨hx.1, hxa.trans_le hxd.1⟩
  · have hb_AB : b ∈ Set.Icc A B := ⟨(hAa.trans hab).le, hbB.le⟩
    have hIcc_nhdsR : Set.Icc A B ∈ 𝓝[>] b :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hbB)
        fun y hy ↦ ⟨hb_AB.1.trans hy.1.le, hy.2.le⟩
    have hfR_gt : Filter.Tendsto f_R (𝓝[>] b) (𝓝 (f_R b)) :=
      ((hfR.continuousOn.continuousWithinAt hb_AB).mono_of_mem_nhdsWithin hIcc_nhdsR).tendsto
    have hf_gt : Filter.Tendsto f (𝓝[>] b) (𝓝 (f b)) :=
      (hcb.mono Set.Ioi_subset_Ici_self).tendsto
    have hevR : f =ᶠ[𝓝[>] b] f_R :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hbB)
        fun y hy ↦ heqR ⟨hxd.2.trans_lt hy.1, hy.2.le⟩
    have hfb : f b = f_R b := tendsto_nhds_unique hf_gt (hfR_gt.congr' hevR.symm)
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hbx
    · exact hfb
    · exact heqR ⟨hxd.2.trans_lt hbx, hx.2⟩

/-- When the jump point `x_d` lies strictly inside an interior subinterval `(a, b) ⊂ (A, B)`, `f`
automatically satisfies exterior one-sided continuity at `a` and `b`. -/
theorem HasIsolatedStencilJump.continuousWithinAt_of_mem_Ioo
    {f : ℝ → ℝ} {A B x_d a b : ℝ} {n : ℕ}
    (hf : HasIsolatedStencilJump f A B x_d n)
    (hAa : A < a) (hbB : b < B) (hxd : x_d ∈ Set.Ioo a b) :
    x_d ∈ Set.Icc a b ∧
      ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b := by
  rcases hf with ⟨_, _, f_L, f_R, hfL, hfR, _, heqL, heqR, _⟩
  refine ⟨⟨hxd.1.le, hxd.2.le⟩, ?_, ?_⟩
  · have ha_AB : a ∈ Set.Icc A B := ⟨hAa.le, (hxd.1.trans (hxd.2.trans hbB)).le⟩
    have hIcc_le : Set.Icc A B ∈ 𝓝[≤] a :=
      Filter.mem_of_superset (Ioc_mem_nhdsLE hAa)
        fun y hy ↦ ⟨hy.1.le, hy.2.trans ha_AB.2⟩
    have hfL_le : ContinuousWithinAt f_L (Set.Iic a) a :=
      (hfL.continuousOn.continuousWithinAt ha_AB).mono_of_mem_nhdsWithin hIcc_le
    have hevL : f =ᶠ[𝓝[≤] a] f_L :=
      Filter.eventuallyEq_of_mem (Ioc_mem_nhdsLE hAa)
        fun y hy ↦ heqL ⟨hy.1.le, hy.2.trans_lt hxd.1⟩
    exact hfL_le.congr_of_eventuallyEq hevL (heqL ⟨hAa.le, hxd.1⟩)
  · have hb_AB : b ∈ Set.Icc A B := ⟨(hAa.trans (hxd.1.trans hxd.2)).le, hbB.le⟩
    have hIcc_ge : Set.Icc A B ∈ 𝓝[≥] b :=
      Filter.mem_of_superset (Ico_mem_nhdsGE hbB)
        fun y hy ↦ ⟨hb_AB.1.trans hy.1, hy.2.le⟩
    have hfR_ge : ContinuousWithinAt f_R (Set.Ici b) b :=
      (hfR.continuousOn.continuousWithinAt hb_AB).mono_of_mem_nhdsWithin hIcc_ge
    have hevR : f =ᶠ[𝓝[≥] b] f_R :=
      Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE hbB)
        fun y hy ↦ heqR ⟨hxd.2.trans_le hy.1, hy.2.le⟩
    exact hfR_ge.congr_of_eventuallyEq hevR (heqR ⟨hxd.2, hbB.le⟩)

end WenoAndJump

end Papers.arxiv_2010_00867
