module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanling Deng, Victor M. Calo, "A boundary
   penalization technique to remove outliers from isogeometric analysis on tensor-product
   meshes", arXiv:2010.08159 (v1), https://arxiv.org/abs/2010.08159v1, DOI:
   https://doi.org/10.1016/j.cma.2021.113907. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_08159.BoundaryPenalization
public import Papers.arxiv_2010_08159.DispersionAsymptotics
public import Papers.arxiv_2010_08159.DispersionDefs
public import Papers.arxiv_2010_08159.ToeplitzEigenpairs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $C^1$ Quadratic Neumann B-Splines, Infinite-Penalty Reduction, and Analytical Eigenpairs

Elementwise formulas for `igaBasis1D N 2`, boundary derivatives, the infinite-penalty constraint
($U_0 - U_1 = 0$, $U_{N+1} - U_N = 0$), the $N = 2$ modified mass counterexample, exact Galerkin
integration of `igaNeumannStiffness1D N 2` and `igaNeumannMass1D N 2`, congruent reduction, positive
definiteness, analytical eigenpairs, row-wise dispersion consistency, and the $N = 3$ index shift.

## Main declarations

* `igaBasis1D_quad_left_elem`, `igaBasis1D_quad_interior_elem`, `igaBasis1D_quad_right_elem`.
* `iteratedDerivWithin_one_basisExpansion_quad_zero`,
  `iteratedDerivWithin_one_basisExpansion_quad_one`, `iteratedDerivWithin_one_igaBasis1D_quad_zero`,
  `iteratedDerivWithin_one_igaBasis1D_quad_one`, `dcIgaNeumannM1D_ne_igaNeumannMass1D_two`,
  `boundaryDerivForm_one_basisExpansion_quad_eq_zero_iff`.
* `igaNeumannStiffness1D_quad_eq`, `igaNeumannMass1D_quad_eq`.
* `quadReductionMatrix_injective`, `mem_range_quadReductionMatrix_iff`,
  `congruenceMatrix_quadNeumannKFormula`, `congruenceMatrix_quadNeumannMFormula`,
  `congruenceMatrix_igaNeumannStiffness1D_quad`, `congruenceMatrix_igaNeumannMass1D_quad`,
  `quadReduced_eq_neumannBoundaryMatrix`, `stencilCosSum_quadMassStencil`,
  `stencilCosSum_quadStiffnessStencil`, `posDef_quadReducedM`, `isUnit_quadReducedM`,
  `case2Eigenvalue_quad_eq`, `quadReducedEigenvalue_eq_internalDispersion`,
  `quadReducedEigenvalue_zero`, `quadReduced_analytical_eigenpairs`,
  `quadReduced_igaNeumann_eigenpairs`, `quadReduced_all_rows_consistent`,
  `not_quadReduced_eigenpair_shifted_index`.

## Source correspondence

* `or4IGArev.tex` (`arXiv:2010.08159v1`): Section 4 and Subsection 5.2.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2010_08159/README.md` for  at
$N = 2, p = 2, \hat{\eta}_{b, 1} = 1$ and the 0-based vs. 1-based mode index shift in
 and .
-/

public section
namespace Papers.arxiv_2010_08159
open scoped Matrix

/-! ### 1. Quadratic Uniform Knot Sequence and Elementwise Polynomials -/

private lemma quadKnot_val {N m : ℕ} (hN : 2 ≤ N) :
    uniformOpenKnot N 2 m = ((min (m - 2) N : ℕ) : ℝ) / N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [uniformOpenKnot_apply, BSpline.clampedUniformKnot_def]
  simp only [show N + 2 - 1 = N + 1 by omega, show N + 1 - 2 + 1 = N by omega,
    sub_zero, mul_one, zero_add]
  split_ifs <;> [simp [show m - 2 = 0 by omega];
    rw [min_eq_right (by omega : N ≤ m - 2), div_self hN0]; rw [min_eq_left (by omega : m - 2 ≤ N)]]

private lemma qstep {N : ℕ} (hN : 2 ≤ N) (u v a b : ℕ) (hu : min (u - 2) N = a)
    (hv : min (v - 2) N = b) (hab : a < b) (x y : ℝ) :
    (if uniformOpenKnot N 2 v = uniformOpenKnot N 2 u then 0 else
      ((x - uniformOpenKnot N 2 u) / (uniformOpenKnot N 2 v - uniformOpenKnot N 2 u)) * y) =
      (((N : ℝ) * x - a) / ((b : ℝ) - a)) * y ∧
    (if uniformOpenKnot N 2 v = uniformOpenKnot N 2 u then 0 else
      ((uniformOpenKnot N 2 v - x) / (uniformOpenKnot N 2 v - uniformOpenKnot N 2 u)) * y) =
      (((b : ℝ) - (N : ℝ) * x) / ((b : ℝ) - a)) * y := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.ne')
  have hne : uniformOpenKnot N 2 v ≠ uniformOpenKnot N 2 u := by
    rw [quadKnot_val hN, quadKnot_val hN, hu, hv]
    exact sub_ne_zero.mp (by rw [← sub_div]; exact div_ne_zero hd hN0)
  rw [ite_eq_right hne, ite_eq_right hne, quadKnot_val hN, quadKnot_val hN, hu, hv]
  exact ⟨by field_simp [hN0], by field_simp [hN0]⟩

private noncomputable def qc (N e k : ℕ) : Fin 3 → ℝ
  | 0 => if k = e then (if e = 0 then 1 else 1 / 2)
      else if k = e + 1 then (if e = 0 then 0 else 1 / 2) else 0
  | 1 => if k = e then (if e = 0 then -2 else -1)
      else if k = e + 1 then (if e = 0 then 2 else 1) else 0
  | 2 => if k = e then (if e = 0 then 1 else 1 / 2)
      else if k = e + 1 then (if e = 0 ∨ e + 1 = N then -3 / 2 else -1)
      else if k = e + 2 then (if e + 1 = N then 1 else 1 / 2) else 0

private noncomputable def qpoly (c : Fin 3 → ℝ) (t : ℝ) : ℝ := c 0 + c 1 * t + c 2 * t ^ 2

private lemma igaBasis1D_quad_on_Ico {N e : ℕ} (hN : 2 ≤ N) (he : e < N) (j : Fin (N + 2))
    {x : ℝ} (hx : x ∈ Set.Ico ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N)) :
    igaBasis1D N 2 j x = qpoly (qc N e j.1) ((N : ℝ) * x - e) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmono : Monotone (uniformOpenKnot N 2) :=
    uniformOpenKnot_def N 2 ▸ BSpline.monotone_clampedUniformKnot (N + 1) 2 zero_le_one
  have hx1 : x < uniformOpenKnot N 2 (N + 2) := by
    rw [quadKnot_val hN, min_eq_right (by omega : N ≤ N + 2 - 2), div_self hN0.ne']
    exact hx.2.trans_le ((div_le_one hN0).mpr (by exact_mod_cast (by omega : e + 1 ≤ N)))
  have b0 (p m : ℕ) (hm : m + p + 1 ≤ e + 2 ∨ e + 3 ≤ m) :
      BSpline.basis (uniformOpenKnot N 2) p m x = 0 := by
    rcases hm with h | h
    · exact BSpline.basis_eq_zero_of_le hmono (le_trans (quadKnot_val hN ▸
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : min (m + p + 1 - 2) N ≤ e))
          hN0.le) hx.1)
    · exact BSpline.basis_eq_zero_of_lt hmono (hx.2.trans_le (quadKnot_val hN ▸
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : e + 1 ≤ min (m - 2) N)) hN0.le))
  set t := (N : ℝ) * x - e
  have hb0 : BSpline.basis (uniformOpenKnot N 2) 0 (e + 2) x = 1 := by
    rw [BSpline.basis_zero_apply, quadKnot_val hN, quadKnot_val hN,
      show min (e + 2 - 2) N = e by omega, show min (e + 2 + 1 - 2) N = e + 1 by omega]
    exact ite_eq_left hx
  have hs0 := qstep hN (e + 2) (e + 3) e (e + 1) (by omega) (by omega) (by omega) x 1
  have hb1a : BSpline.basis (uniformOpenKnot N 2) 1 (e + 1) x = 1 - t := by
    rw [BSpline.basis_succ_apply, b0 0 (e + 1) (Or.inl le_rfl), hb0, hs0.2]
    dsimp [t]; rw [mul_zero, ite_self, zero_add]; push_cast; ring
  have hb1b : BSpline.basis (uniformOpenKnot N 2) 1 (e + 2) x = t := by
    rw [BSpline.basis_succ_apply, hb0, b0 0 (e + 3) (Or.inr le_rfl), hs0.1]
    dsimp [t]; rw [mul_zero, ite_self, add_zero]; push_cast; ring
  have hL : (if uniformOpenKnot N 2 (e + 3) = uniformOpenKnot N 2 (e + 1) then 0 else
      ((x - uniformOpenKnot N 2 (e + 1)) /
        (uniformOpenKnot N 2 (e + 3) - uniformOpenKnot N 2 (e + 1))) * (1 - t)) =
      (if e = 0 then t else (t + 1) / 2) * (1 - t) ∧
      (if uniformOpenKnot N 2 (e + 3) = uniformOpenKnot N 2 (e + 1) then 0 else
        ((uniformOpenKnot N 2 (e + 3) - x) /
          (uniformOpenKnot N 2 (e + 3) - uniformOpenKnot N 2 (e + 1))) * (1 - t)) =
      (if e = 0 then 1 - t else (1 - t) / 2) * (1 - t) := by
    by_cases he0 : e = 0
    · simpa [he0, t] using qstep hN (e + 1) (e + 3) 0 1 (by omega) (by omega) (by omega) x (1 - t)
    · have hq := qstep hN (e + 1) (e + 3) (e - 1) (e + 1) (by omega) (by omega) (by omega) x (1 - t)
      simp only [ite_eq_right he0, Nat.cast_sub (by omega : 1 ≤ e), Nat.cast_add,
        Nat.cast_one] at hq ⊢
      exact ⟨hq.1.trans (by dsimp [t]; ring), hq.2.trans (by dsimp [t]; ring)⟩
  have hR : (if uniformOpenKnot N 2 (e + 4) = uniformOpenKnot N 2 (e + 2) then 0 else
      ((x - uniformOpenKnot N 2 (e + 2)) /
        (uniformOpenKnot N 2 (e + 4) - uniformOpenKnot N 2 (e + 2))) * t) =
      (if e + 1 = N then t else t / 2) * t ∧
      (if uniformOpenKnot N 2 (e + 4) = uniformOpenKnot N 2 (e + 2) then 0 else
        ((uniformOpenKnot N 2 (e + 4) - x) /
          (uniformOpenKnot N 2 (e + 4) - uniformOpenKnot N 2 (e + 2))) * t) =
      (if e + 1 = N then 1 - t else (2 - t) / 2) * t := by
    by_cases heN : e + 1 = N
    · have hq := qstep hN (e + 2) (e + 4) e (e + 1) (by omega) (by omega) (by omega) x t
      simp only [ite_eq_left heN, Nat.cast_add, Nat.cast_one] at hq ⊢
      exact ⟨hq.1.trans (by dsimp [t]; ring), hq.2.trans (by dsimp [t]; ring)⟩
    · have hq := qstep hN (e + 2) (e + 4) e (e + 2) (by omega) (by omega) (by omega) x t
      simp only [ite_eq_right heN, Nat.cast_add, Nat.cast_ofNat] at hq ⊢
      exact ⟨hq.1.trans (by dsimp [t]; ring), hq.2.trans (by dsimp [t]; ring)⟩
  rw [igaBasis1D_apply, show N + 2 - 1 = N + 1 by omega,
    BSpline.clampedBasis_eq_basis_of_lt _ 2 (N + 1) j.1 hx1]
  rcases (show j.1 = e ∨ j.1 = e + 1 ∨ j.1 = e + 2 ∨ (j.1 ≠ e ∧ j.1 ≠ e + 1 ∧ j.1 ≠ e + 2) by
      omega) with h0 | h1 | h2 | ⟨h0, h1, h2⟩
  · rw [h0, BSpline.basis_succ_apply, b0 1 e (Or.inl le_rfl), hb1a, hL.2]
    by_cases he0 : e = 0 <;> simp [qc, qpoly, he0] <;> ring
  · rw [h1, BSpline.basis_succ_apply, hb1a, hb1b, hL.1, hR.2]
    by_cases he0 : e = 0 <;> by_cases heN : e + 1 = N
    · omega
    · simp [qc, qpoly, he0, show (1 : ℕ) ≠ N by omega]; ring
    · simp [qc, qpoly, he0, heN, show N ≠ e by omega]; ring
    · simp [qc, qpoly, he0, heN]; ring
  · rw [h2, BSpline.basis_succ_apply, b0 1 (e + 3) (Or.inr le_rfl), hb1b, hR.1]
    by_cases heN : e + 1 = N
    · simp [qc, qpoly, heN, show e + 2 ≠ N by omega]; ring
    · simp [qc, qpoly, heN]; ring
  · rw [b0 2 j.1 (by omega)]; simp [qc, qpoly, h0, h1, h2]

/-- Exact elementwise quadratic formulas for `igaBasis1D N 2` on `[0, 1 / N)`. -/
theorem igaBasis1D_quad_left_elem {N : ℕ} (hN : 2 ≤ N) (j : Fin (N + 2))
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) (1 / (N : ℝ))) :
    igaBasis1D N 2 j x =
      let t := (N : ℝ) * x
      if j.1 = 0 then (1 - t) ^ 2 else if j.1 = 1 then 2 * t - (3 / 2) * t ^ 2
      else if j.1 = 2 then (1 / 2) * t ^ 2 else 0 := by
  rw [igaBasis1D_quad_on_Ico hN (by omega : 0 < N) j (by simpa using hx)]
  dsimp [qpoly, qc]; simp only [Nat.cast_zero, sub_zero]; split_ifs <;> first | omega | ring

/-- Exact elementwise quadratic formulas for `igaBasis1D N 2` on `[e / N, (e + 1) / N)`. -/
theorem igaBasis1D_quad_interior_elem {N e : ℕ} (hN : 2 ≤ N) (he1 : 1 ≤ e) (he2 : e + 2 ≤ N)
    (j : Fin (N + 2)) {x : ℝ}
    (hx : x ∈ Set.Ico ((e : ℝ) / (N : ℝ)) (((e + 1 : ℕ) : ℝ) / (N : ℝ))) :
    igaBasis1D N 2 j x =
      let t := (N : ℝ) * x - (e : ℝ)
      if j.1 = e then (1 / 2) * (1 - t) ^ 2 else if j.1 = e + 1 then (1 / 2) + t - t ^ 2
      else if j.1 = e + 2 then (1 / 2) * t ^ 2 else 0 := by
  rw [igaBasis1D_quad_on_Ico hN (by omega : e < N) j hx]; dsimp [qpoly, qc]
  split_ifs <;> first | omega | ring

/-- Exact elementwise quadratic formulas for `igaBasis1D N 2` on `[(N - 1) / N, 1]`. -/
theorem igaBasis1D_quad_right_elem {N : ℕ} (hN : 2 ≤ N) (j : Fin (N + 2))
    {x : ℝ} (hx : x ∈ Set.Icc (((N - 1 : ℕ) : ℝ) / (N : ℝ)) 1) :
    igaBasis1D N 2 j x =
      let t := (N : ℝ) * x - ((N - 1 : ℕ) : ℝ)
      if j.1 = N - 1 then (1 / 2) * (1 - t) ^ 2
      else if j.1 = N then (1 / 2) + t - (3 / 2) * t ^ 2 else if j.1 = N + 1 then t ^ 2 else 0 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · have hkn : uniformOpenKnot N 2 (N + 2) = 1 := by
      rw [quadKnot_val hN, min_eq_right (by omega : N ≤ N + 2 - 2), div_self hN0.ne']
    have hlt : uniformOpenKnot N 2 2 < uniformOpenKnot N 2 (N + 2) := by
      rw [hkn, quadKnot_val hN]; simp
    rw [igaBasis1D_apply, show N + 2 - 1 = N + 1 by omega, ← hkn,
      BSpline.clampedBasis_right hlt j.1, hkn,
      show (N : ℝ) * 1 - ((N - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub (by omega : 1 ≤ N)]; simp]
    split_ifs <;> first | omega | norm_num
  · rw [igaBasis1D_quad_on_Ico hN (by omega : N - 1 < N) j ⟨hx.1,
      by simpa [show N - 1 + 1 = N by omega, div_self hN0.ne'] using hx_lt⟩]
    dsimp [qpoly, qc]; split_ifs <;> first | omega | ring

/-! ### 2. Boundary First Derivatives, Infinite-Penalty Constraint, and Mass Discrepancy -/

private lemma qpoly_hasDerivAt (u : Fin 3 → ℝ) (c d x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ qpoly u (c * y - d)) (c * (u 1 + 2 * u 2 * (c * x - d))) x := by
  have hc : HasDerivAt (fun z : ℝ ↦ c * z - d) c x := by
    simpa using ((hasDerivAt_id' x).const_mul c).sub_const d
  change HasDerivAt (fun z : ℝ ↦ u 0 + u 1 * (c * z - d) + u 2 * (c * z - d) ^ 2) _ x
  convert (((hasDerivAt_const x (u 0)).add (hc.const_mul (u 1))).add
    ((hc.pow 2).const_mul (u 2))) using 1; ring

private lemma iterDeriv1_qpoly {N : ℕ} (U : Fin (N + 2) → ℝ) {s : Set ℝ} {x : ℝ}
    (hs : s ∈ nhdsWithin x (Set.Icc (0 : ℝ) 1)) (hx : x ∈ Set.Icc (0 : ℝ) 1) (u : Fin 3 → ℝ)
    (c d : ℝ) (hEq : ∀ y ∈ s, basisExpansion (igaBasis1D N 2) U y = qpoly u (c * y - d)) :
    iteratedDerivWithin 1 (basisExpansion (igaBasis1D N 2) U) (Set.Icc 0 1) x =
      c * (u 1 + 2 * u 2 * (c * x - d)) := by
  have hEv : basisExpansion (igaBasis1D N 2) U =ᶠ[nhdsWithin x (Set.Icc 0 1)]
      fun y ↦ qpoly u (c * y - d) := Filter.eventually_of_mem hs hEq
  have hcont : ContDiff ℝ 1 (fun y : ℝ ↦ qpoly u (c * y - d)) := by
    change ContDiff ℝ 1 (fun y : ℝ ↦ u 0 + u 1 * (c * y - d) + u 2 * (c * y - d) ^ 2); fun_prop
  rw [hEv.iteratedDerivWithin_eq (hEv.eq_of_nhdsWithin hx),
    iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one hcont.contDiffAt hx,
    iteratedDeriv_one, (qpoly_hasDerivAt u c d x).deriv]

private lemma basisExp3 {N : ℕ} (U : Fin (N + 2) → ℝ) (a b c : Fin (N + 2))
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) {x : ℝ}
    (hz : ∀ j : Fin (N + 2), j.1 ≠ a.1 → j.1 ≠ b.1 → j.1 ≠ c.1 → igaBasis1D N 2 j x = 0) :
    basisExpansion (igaBasis1D N 2) U x =
      U a * igaBasis1D N 2 a x + U b * igaBasis1D N 2 b x + U c * igaBasis1D N 2 c x := by
  rw [basisExpansion_apply, ← Finset.sum_subset (Finset.subset_univ {a, b, c}) fun j _ hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hj
    rw [hz j hj.1 hj.2.1 hj.2.2, mul_zero], Finset.sum_insert (by simp [Fin.ext_iff, hab, hac]),
    Finset.sum_insert (by simp [Fin.ext_iff, hbc]), Finset.sum_singleton, add_assoc]

/-- First derivative at $x = 0$ of any $C^1$ quadratic spline expansion ($N \ge 2$). -/
theorem iteratedDerivWithin_one_basisExpansion_quad_zero {N : ℕ} (hN : 2 ≤ N)
    (U : Fin (N + 2) → ℝ) :
    iteratedDerivWithin 1 (basisExpansion (igaBasis1D N 2) U) (Set.Icc 0 1) 0 =
      -2 * (N : ℝ) * (U ⟨0, by omega⟩ - U ⟨1, by omega⟩) := by
  have hmem : Set.Ico (0 : ℝ) (1 / (N : ℝ)) ∈ nhdsWithin (0 : ℝ) (Set.Icc 0 1) :=
    (nhdsWithin_Icc_eq_nhdsGE (zero_lt_one : (0 : ℝ) < 1)).symm ▸ Ico_mem_nhdsGE (by positivity)
  rw [iterDeriv1_qpoly U hmem ⟨le_rfl, zero_le_one⟩ ![U ⟨0, by omega⟩, -2 * U ⟨0, by omega⟩ +
      2 * U ⟨1, by omega⟩, U ⟨0, by omega⟩ - (3 / 2) * U ⟨1, by omega⟩ + (1 / 2) * U ⟨2, by omega⟩]
      (N : ℝ) 0 fun x hx ↦ by
    rw [basisExp3 U ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp) (by simp)
        fun j h0 h1 h2 ↦ by rw [igaBasis1D_quad_left_elem hN j hx]; simp [h0, h1, h2],
      igaBasis1D_quad_left_elem hN _ hx, igaBasis1D_quad_left_elem hN _ hx,
      igaBasis1D_quad_left_elem hN _ hx]; dsimp [qpoly]; ring]; dsimp; ring

/-- First derivative at $x = 1$ of any $C^1$ quadratic spline expansion ($N \ge 2$). -/
theorem iteratedDerivWithin_one_basisExpansion_quad_one {N : ℕ} (hN : 2 ≤ N)
    (U : Fin (N + 2) → ℝ) :
    iteratedDerivWithin 1 (basisExpansion (igaBasis1D N 2) U) (Set.Icc 0 1) 1 =
      2 * (N : ℝ) * (U ⟨N + 1, by omega⟩ - U ⟨N, by omega⟩) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmem : Set.Icc (((N - 1 : ℕ) : ℝ) / (N : ℝ)) 1 ∈ nhdsWithin (1 : ℝ) (Set.Icc 0 1) :=
    (nhdsWithin_Icc_eq_nhdsLE (zero_lt_one : (0 : ℝ) < 1)).symm ▸ Filter.mem_of_superset
      (Ioc_mem_nhdsLE ((div_lt_one hN0).mpr (by exact_mod_cast (by omega : N - 1 < N))))
      Set.Ioc_subset_Icc_self
  rw [iterDeriv1_qpoly U hmem ⟨zero_le_one, le_rfl⟩
      ![(1 / 2) * U ⟨N - 1, by omega⟩ + (1 / 2) * U ⟨N, by omega⟩, -U ⟨N - 1, by omega⟩ +
        U ⟨N, by omega⟩, (1 / 2) * U ⟨N - 1, by omega⟩ - (3 / 2) * U ⟨N, by omega⟩ +
        U ⟨N + 1, by omega⟩] (N : ℝ) ((N - 1 : ℕ) : ℝ) fun x hx ↦ by
    rw [basisExp3 U ⟨N - 1, by omega⟩ ⟨N, by omega⟩ ⟨N + 1, by omega⟩ (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega) fun j h0 h1 h2 ↦ by
          rw [igaBasis1D_quad_right_elem hN j hx]; simp [h0, h1, h2],
      igaBasis1D_quad_right_elem hN _ hx, igaBasis1D_quad_right_elem hN _ hx,
      igaBasis1D_quad_right_elem hN _ hx]
    simp only [qpoly, ite_true, show N ≠ N - 1 by omega, show N + 1 ≠ N - 1 by omega,
      show N + 1 ≠ N by omega, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; dsimp; ring

/-- Exact first derivatives at $x = 0$ of the $C^1$ quadratic B-spline basis ($N \ge 2$). -/
theorem iteratedDerivWithin_one_igaBasis1D_quad_zero {N : ℕ} (hN : 2 ≤ N) (j : Fin (N + 2)) :
    iteratedDerivWithin 1 (igaBasis1D N 2 j) (Set.Icc 0 1) 0 =
      if j.1 = 0 then -2 * (N : ℝ) else if j.1 = 1 then 2 * (N : ℝ) else 0 := by
  rw [show igaBasis1D N 2 j = basisExpansion (igaBasis1D N 2) (Pi.single j 1) from
      funext fun x ↦ by simp [basisExpansion_apply, Pi.single_apply],
    iteratedDerivWithin_one_basisExpansion_quad_zero hN]
  simp only [Pi.single_apply, Fin.ext_iff]; split_ifs <;> first | omega | ring

/-- Exact first derivatives at $x = 1$ of the $C^1$ quadratic B-spline basis ($N \ge 2$). -/
theorem iteratedDerivWithin_one_igaBasis1D_quad_one {N : ℕ} (hN : 2 ≤ N) (j : Fin (N + 2)) :
    iteratedDerivWithin 1 (igaBasis1D N 2 j) (Set.Icc 0 1) 1 =
      if j.1 = N + 1 then 2 * (N : ℝ) else if j.1 = N then -2 * (N : ℝ) else 0 := by
  rw [show igaBasis1D N 2 j = basisExpansion (igaBasis1D N 2) (Pi.single j 1) from
      funext fun x ↦ by simp [basisExpansion_apply, Pi.single_apply],
    iteratedDerivWithin_one_basisExpansion_quad_one hN]
  simp only [Pi.single_apply, Fin.ext_iff]; split_ifs <;> first | omega | ring

/-- Infinite-penalty equivalence: $s^{(1)}(u_h, u_h) = 0$ iff $U_0 - U_1 = 0$ and
$U_{N+1} - U_N = 0$ ($N \ge 2$). -/
theorem boundaryDerivForm_one_basisExpansion_quad_eq_zero_iff {N : ℕ} (hN : 2 ≤ N)
    (U : Fin (N + 2) → ℝ) :
    boundaryDerivForm 1 (basisExpansion (igaBasis1D N 2) U)
        (basisExpansion (igaBasis1D N 2) U) = 0 ↔
      U ⟨0, by omega⟩ - U ⟨1, by omega⟩ = 0 ∧ U ⟨N + 1, by omega⟩ - U ⟨N, by omega⟩ = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [boundaryDerivForm_def, iteratedDerivWithin_one_basisExpansion_quad_zero hN U,
    iteratedDerivWithin_one_basisExpansion_quad_one hN U, ← sq, ← sq,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨(mul_eq_zero.mp h0).resolve_left (by positivity : -2 * (N : ℝ) ≠ 0),
    (mul_eq_zero.mp h1).resolve_left (by positivity : 2 * (N : ℝ) ≠ 0)⟩,
    fun ⟨h0, h1⟩ ↦ by rw [h0, h1]; simp⟩

/-- Modified Neumann mass counterexample at $N = 2, p = 2, \hat{\eta}_{b, 1} = 1$: entry `(0, 0)`
of `dcIgaNeumannM1D 2 2 (fun _ ↦ 1)` exceeds `igaNeumannMass1D 2 2` by `2`. -/
theorem dcIgaNeumannM1D_ne_igaNeumannMass1D_two :
    dcIgaNeumannM1D 2 2 (fun _ ↦ 1) ≠ igaNeumannMass1D 2 2 := by
  intro hEq; have h00 := congr_fun (congr_fun hEq ⟨0, by omega⟩) ⟨0, by omega⟩
  rw [dcIgaNeumannM1D_def, igaNeumannMass1D_def, galerkinMatrix_apply, galerkinMatrix_apply,
    neumannPenalizedB_def, show neumannPenaltyOrder 2 = 1 by rw [neumannPenaltyOrder_def],
    show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton] at h00
  have hd0 := iteratedDerivWithin_one_igaBasis1D_quad_zero (N := 2) le_rfl ⟨0, by omega⟩
  have hd1 := iteratedDerivWithin_one_igaBasis1D_quad_one (N := 2) le_rfl ⟨0, by omega⟩
  simp only [Nat.cast_ofNat, ite_true, show (0 : ℕ) ≠ 2 + 1 by omega, show (0 : ℕ) ≠ 2 by omega,
    ite_false] at hd0 hd1
  rw [boundaryDerivForm_def, hd0, hd1] at h00; norm_num at h00

/-! ### 3. Exact Galerkin Integration of Quadratic Neumann Stiffness and Mass Matrices -/

private noncomputable def qcInt (e : ℤ) (k : ℕ) : Fin 3 → ℝ
  | 0 => (if (k : ℤ) = e then 1 / 2 else 0) + (if (k : ℤ) = e + 1 then 1 / 2 else 0)
  | 1 => -(if (k : ℤ) = e then 1 else 0) + (if (k : ℤ) = e + 1 then 1 else 0)
  | 2 => (if (k : ℤ) = e then 1 / 2 else 0) - (if (k : ℤ) = e + 1 then 1 else 0) +
      (if (k : ℤ) = e + 2 then 1 / 2 else 0)

private def revQC (u : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => u 0 + u 1 + u 2 | 1 => -(u 1 + 2 * u 2) | 2 => u 2

private noncomputable def qstiffPair (u v : Fin 3 → ℝ) : ℝ :=
  u 1 * v 1 + (u 1 * v 2 + u 2 * v 1) + (4 / 3) * (u 2 * v 2)

private noncomputable def qmassPair (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + (u 0 * v 1 + u 1 * v 0) / 2 + (u 0 * v 2 + u 1 * v 1 + u 2 * v 0) / 3 +
    (u 1 * v 2 + u 2 * v 1) / 4 + u 2 * v 2 / 5

private noncomputable def qcW : Fin 3 → Fin 3 → ℝ
  | 0 => ![1 / 2, -1, 1 / 2] | 1 => ![1 / 2, 1, -1] | 2 => ![0, 0, 1 / 2]

private lemma basis_and_deriv_on_Ioo {N e : ℕ} (hN : 2 ≤ N) (he : e < N) (k : Fin (N + 2))
    {x : ℝ} (hx : x ∈ Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N)) :
    igaBasis1D N 2 k x = qpoly (qc N e k.1) ((N : ℝ) * x - e) ∧
      derivWithin (igaBasis1D N 2 k) (Set.Icc 0 1) x =
        (N : ℝ) * (qc N e k.1 1 + 2 * qc N e k.1 2 * ((N : ℝ) * x - e)) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hEq : ∀ y ∈ Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N),
      igaBasis1D N 2 k y = qpoly (qc N e k.1) ((N : ℝ) * y - e) :=
    fun y hy ↦ igaBasis1D_quad_on_Ico hN he k ⟨hy.1.le, hy.2⟩
  have hEv : igaBasis1D N 2 k =ᶠ[nhds x] fun y ↦ qpoly (qc N e k.1) ((N : ℝ) * y - e) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hEq
  refine ⟨hEq x hx, ?_⟩
  rw [(hEv.filter_mono nhdsWithin_le_nhds).derivWithin_eq (hEq x hx)]
  exact (qpoly_hasDerivAt _ _ _ x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x
    ⟨(div_nonneg (Nat.cast_nonneg e) hN0.le).trans hx.1.le,
      hx.2.le.trans ((div_le_one hN0).mpr (by exact_mod_cast (by omega : e + 1 ≤ N)))⟩)

private lemma integral_qpoly_mul_on_elem {N e : ℕ} (hN : 2 ≤ N) (u v : Fin 3 → ℝ) :
    ∫ x in ((e : ℝ) / N)..(((e + 1 : ℕ) : ℝ) / N),
        qpoly u ((N : ℝ) * x - e) * qpoly v ((N : ℝ) * x - e) =
      (1 / (N : ℝ)) * qmassPair u v := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c0 := u 0 * v 0; let c1 := u 0 * v 1 + u 1 * v 0
  let c2 := u 0 * v 2 + u 1 * v 1 + u 2 * v 0; let c3 := u 1 * v 2 + u 2 * v 1; let c4 := u 2 * v 2
  let F : ℝ → ℝ := fun x ↦ (1 / (N : ℝ)) * (c0 * ((N : ℝ) * x - e) +
    c1 / 2 * ((N : ℝ) * x - e) ^ 2 + c2 / 3 * ((N : ℝ) * x - e) ^ 3 +
    c3 / 4 * ((N : ℝ) * x - e) ^ 4 + c4 / 5 * ((N : ℝ) * x - e) ^ 5)
  have hF (x : ℝ) : HasDerivAt F (qpoly u ((N : ℝ) * x - e) * qpoly v ((N : ℝ) * x - e)) x := by
    have ht : HasDerivAt (fun y : ℝ ↦ (N : ℝ) * y - e) N x := by
      simpa using ((hasDerivAt_id' x).const_mul (N : ℝ)).sub_const (e : ℝ)
    convert ((((ht.const_mul c0).add ((ht.pow 2).const_mul (c1 / 2))).add
      ((ht.pow 3).const_mul (c2 / 3))).add ((ht.pow 4).const_mul (c3 / 4))).add
      ((ht.pow 5).const_mul (c4 / 5)) |>.const_mul (1 / (N : ℝ)) using 1
    dsimp [qpoly, c0, c1, c2, c3, c4]; field_simp [hN0]; ring
  have hc : Continuous (fun x ↦ qpoly u ((N : ℝ) * x - e) * qpoly v ((N : ℝ) * x - e)) := by
    change Continuous fun x ↦ (_ + _ * _ + _ * _ ^ 2) * (_ + _ * _ + _ * _ ^ 2); fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x) (hc.intervalIntegrable _ _)]
  dsimp [F, qmassPair, c0, c1, c2, c3, c4]
  rw [show (N : ℝ) * (((e + 1 : ℕ) : ℝ) / N) - e = 1 by push_cast; field_simp [hN0]; ring,
    show (N : ℝ) * ((e : ℝ) / N) - e = 0 by field_simp [hN0]; ring]; ring

private lemma quad_elem_pair_integrals {N e : ℕ} (hN : 2 ≤ N) (he : e < N) (k l : Fin (N + 2)) :
    (IntervalIntegrable (fun x ↦ derivWithin (igaBasis1D N 2 k) (Set.Icc 0 1) x *
        derivWithin (igaBasis1D N 2 l) (Set.Icc 0 1) x) MeasureTheory.volume
        ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N) ∧
      ∫ x in ((e : ℝ) / N)..(((e + 1 : ℕ) : ℝ) / N),
          derivWithin (igaBasis1D N 2 k) (Set.Icc 0 1) x *
            derivWithin (igaBasis1D N 2 l) (Set.Icc 0 1) x =
        (N : ℝ) * qstiffPair (qc N e k.1) (qc N e l.1)) ∧
    (IntervalIntegrable (fun x ↦ igaBasis1D N 2 k x * igaBasis1D N 2 l x) MeasureTheory.volume
        ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N) ∧
      ∫ x in ((e : ℝ) / N)..(((e + 1 : ℕ) : ℝ) / N), igaBasis1D N 2 k x * igaBasis1D N 2 l x =
        (1 / (N : ℝ)) * qmassPair (qc N e k.1) (qc N e l.1)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hle : (e : ℝ) / N ≤ ((e + 1 : ℕ) : ℝ) / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega : e ≤ e + 1)) (Nat.cast_nonneg N)
  let qd (m : Fin (N + 2)) : Fin 3 → ℝ := ![(N : ℝ) * qc N e m.1 1, (N : ℝ) * (2 * qc N e m.1 2), 0]
  have hEqD : Set.EqOn (fun x ↦ qpoly (qd k) ((N : ℝ) * x - e) * qpoly (qd l) ((N : ℝ) * x - e))
      (fun x ↦ derivWithin (igaBasis1D N 2 k) (Set.Icc 0 1) x *
        derivWithin (igaBasis1D N 2 l) (Set.Icc 0 1) x)
      (Set.uIoo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N)) := fun x hx ↦ by
    dsimp only; rw [Set.uIoo_of_le hle] at hx; dsimp [qd, qpoly]
    rw [(basis_and_deriv_on_Ioo hN he k hx).2, (basis_and_deriv_on_Ioo hN he l hx).2]; ring
  have hEqM : Set.EqOn
      (fun x ↦ qpoly (qc N e k.1) ((N : ℝ) * x - e) * qpoly (qc N e l.1) ((N : ℝ) * x - e))
      (fun x ↦ igaBasis1D N 2 k x * igaBasis1D N 2 l x)
      (Set.uIoo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N)) := fun x hx ↦ by
    dsimp only; rw [Set.uIoo_of_le hle] at hx
    rw [(basis_and_deriv_on_Ioo hN he k hx).1, (basis_and_deriv_on_Ioo hN he l hx).1]
  have hc (u v : Fin 3 → ℝ) : Continuous
      (fun x ↦ qpoly u ((N : ℝ) * x - e) * qpoly v ((N : ℝ) * x - e)) := by
    change Continuous fun x ↦ (_ + _ * _ + _ * _ ^ 2) * (_ + _ * _ + _ * _ ^ 2); fun_prop
  refine ⟨⟨((hc _ _).intervalIntegrable _ _).congr_uIoo hEqD, ?_⟩,
    ⟨((hc _ _).intervalIntegrable _ _).congr_uIoo hEqM, ?_⟩⟩
  · rw [← intervalIntegral.integral_congr_uIoo hEqD, integral_qpoly_mul_on_elem hN]
    dsimp [qstiffPair, qmassPair, qd]; field_simp [hN0]; ring
  · rw [← intervalIntegral.integral_congr_uIoo hEqM, integral_qpoly_mul_on_elem hN]

private lemma qc_props {N e : ℕ} (hN : 2 ≤ N) (k : Fin (N + 2)) (z : ℤ) :
    (1 ≤ e → e + 1 < N → qc N e k.1 = qcInt (e : ℤ) k.1) ∧
    qc N (N - 1) k.1 = revQC (qc N 0 (N + 1 - k.1)) ∧
    qcInt ((N - 1 : ℕ) - z) k.1 = revQC (qcInt z (N + 1 - k.1)) := by
  refine ⟨fun he1 he2 ↦ ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp only [qc, qcInt, show e ≠ 0 by omega, show e + 1 ≠ N by omega,
      ite_false, false_or] <;>
    · by_cases h0 : k.1 = e <;> by_cases h1 : k.1 = e + 1 <;> by_cases h2 : k.1 = e + 2 <;>
        simp [h0, h1, h2, show (k.1 : ℤ) = e ↔ k.1 = e by omega,
          show (k.1 : ℤ) = e + 1 ↔ k.1 = e + 1 by omega,
          show (k.1 : ℤ) = e + 2 ↔ k.1 = e + 2 by omega]
  · ext i; fin_cases i <;> by_cases c0 : k.1 = N - 1 <;> by_cases c1 : k.1 = N <;>
      by_cases c2 : k.1 = N + 1 <;>
      simp [qc, revQC, c0, c1, c2, show N - 1 ≠ 0 by omega, show N - 1 + 1 = N by omega,
        show N - 1 + 2 = N + 1 by omega, show (0 : ℕ) + 1 ≠ N by omega, show N ≠ N - 1 by omega,
        show N + 1 ≠ N - 1 by omega, show N + 1 - (N - 1) = 2 by omega, show N + 1 - N = 1 by omega,
        show N + 1 - k.1 = 0 ↔ k.1 = N + 1 by omega, show N + 1 - k.1 = 1 ↔ k.1 = N by omega,
        show N + 1 - k.1 = 2 ↔ k.1 = N - 1 by omega] <;> norm_num
  · have hk : k.1 ≤ N + 1 := by omega
    ext i; fin_cases i <;> simp only [qcInt, revQC,
      show ((N + 1 - k.1 : ℕ) : ℤ) = z ↔ (k.1 : ℤ) = (N - 1 : ℕ) - z + 2 by omega,
      show ((N + 1 - k.1 : ℕ) : ℤ) = z + 1 ↔ (k.1 : ℤ) = (N - 1 : ℕ) - z + 1 by omega,
      show ((N + 1 - k.1 : ℕ) : ℤ) = z + 2 ↔ (k.1 : ℤ) = (N - 1 : ℕ) - z by omega] <;>
    · by_cases ha : (k.1 : ℤ) = (N - 1 : ℕ) - z <;>
        by_cases hb : (k.1 : ℤ) = (N - 1 : ℕ) - z + 1 <;>
        by_cases hc : (k.1 : ℤ) = (N - 1 : ℕ) - z + 2 <;>
        simp only [ha, hb, hc, ite_true, ite_false] <;> first | omega | norm_num

private lemma qcInt_eq_sum (e : ℤ) (m : ℕ) :
    qcInt e m = ∑ a : Fin 3, (if (m : ℤ) = e + a.1 then (1 : ℝ) else 0) • qcW a := by
  ext i; fin_cases i <;> by_cases c0 : (m : ℤ) = e <;> by_cases c1 : (m : ℤ) = e + 1 <;>
    by_cases c2 : (m : ℤ) = e + 2 <;> simp [qcInt, qcW, Fin.sum_univ_three, c0, c1, c2]

private lemma igaNeumann_quad_eq_aux {N : ℕ} (hN : 2 ≤ N)
    (P : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (corr : ℕ → ℕ → ℝ) (sten : ℕ → ℝ) (scale : ℝ)
    (bilin : (ℝ → ℝ) → (ℝ → ℝ) → ℝ)
    (hbilin : ∀ k l : Fin (N + 2), bilin (igaBasis1D N 2 k) (igaBasis1D N 2 l) =
      ∑ e ∈ Finset.range N, scale * P (qc N e k.1) (qc N e l.1))
    (haddL : ∀ a b c, P (a + b) c = P a c + P b c) (hsmL : ∀ r a b, P (r • a) b = r * P a b)
    (hsym : ∀ u v, P u v = P v u) (hrev : ∀ u v, P (revQC u) (revQC v) = P u v)
    (hbase : ∀ a b : ℕ, a < 3 → b < 3 →
      P (qc N 0 a) (qc N 0 b) - P (qcInt 0 a) (qcInt 0 b) -
        P (qcInt (-1) a) (qcInt (-1) b) - P (qcInt (-2) a) (qcInt (-2) b) = corr a b)
    (hc0 : ∀ a b : ℕ, 3 ≤ a ∨ 3 ≤ b → corr a b = 0)
    (hsten : ∀ d : Fin 3, scale * ∑ a : Fin 3, ∑ b : Fin 3,
      (if (d.1 : ℤ) = (b.1 : ℤ) - (a.1 : ℤ) then P (qcW a) (qcW b) else 0) = sten d.1) :
    galerkinMatrix bilin (igaBasis1D N 2) = bandedToeplitz (N + 2) 2 sten + scale •
      Matrix.of fun i k : Fin (N + 2) ↦ corr i.1 k.1 + corr (N + 1 - i.1) (N + 1 - k.1) := by
  have haddR (a b c : Fin 3 → ℝ) : P a (b + c) = P a b + P a c := by
    rw [hsym, haddL, hsym b a, hsym c a]
  have hsmR (r : ℝ) (a b : Fin 3 → ℝ) : P a (r • b) = r * P a b := by
    rw [hsym, hsmL, hsym b a]
  have hP0 : (∀ y, P 0 y = 0) ∧ (∀ x, P x 0 = 0) :=
    ⟨fun y ↦ by simpa using hsmL 0 0 y, fun x ↦ by simpa using hsmR 0 x 0⟩
  have hcorr (p q : Fin (N + 2)) :
      P (qc N 0 p.1) (qc N 0 q.1) - P (qcInt 0 p.1) (qcInt 0 q.1) -
        P (qcInt (-1) p.1) (qcInt (-1) q.1) - P (qcInt (-2) p.1) (qcInt (-2) q.1) =
      corr p.1 q.1 := by
    have hq0 (m : ℕ) (hm : 3 ≤ m) :
        qc N 0 m = 0 ∧ qcInt 0 m = 0 ∧ qcInt (-1) m = 0 ∧ qcInt (-2) m = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
        simp [qc, qcInt, show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega,
          show (m : ℤ) ≠ -2 by omega, show (m : ℤ) ≠ -1 by omega, show (m : ℤ) ≠ 1 by omega,
          show (m : ℤ) ≠ 2 by omega]
    rcases lt_or_ge p.1 3 with hp | hp <;> rcases lt_or_ge q.1 3 with hq | hq
    · exact hbase p.1 q.1 hp hq
    · simp [hq0 _ hq, hP0.2, hc0 _ _ (Or.inr hq)]
    · simp [hq0 _ hp, hP0.1, hc0 _ _ (Or.inl hp)]
    · simp [hq0 _ hp, hP0.1, hc0 _ _ (Or.inl hp)]
  ext k l; rw [galerkinMatrix_apply, hbilin k l, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, bandedToeplitz_apply]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  let g : ℕ → ℝ := fun e ↦ P (qc (m + 2) e k.1) (qc (m + 2) e l.1)
  let h : ℤ → ℝ := fun e ↦ P (qcInt e k.1) (qcInt e l.1)
  have hL : ∑ e ∈ Finset.range (m + 2), g e =
      g 0 + (∑ e ∈ Finset.range m, h ((e : ℤ) + 1)) + g (m + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid : ∑ e ∈ Finset.range m, g (e + 1) = ∑ e ∈ Finset.range m, h ((e : ℤ) + 1) :=
      Finset.sum_congr rfl fun e he ↦ by
        rw [Finset.mem_range] at he; dsimp [g, h]
        rw [(qc_props hN k 0).1 (by omega) (by omega), (qc_props hN l 0).1 (by omega) (by omega),
          Nat.cast_add, Nat.cast_one]
    rw [hmid]; ring
  have hIco : ∑ e ∈ Finset.range (m + 2 + 4), h ((e : ℤ) - 2) = h (-2) + h (-1) + h 0 +
      (∑ e ∈ Finset.range m, h ((e : ℤ) + 1)) + h (m + 1) + h (m + 2) + h (m + 3) := by
    rw [show m + 2 + 4 = m + 3 + 1 + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ',
      Finset.sum_range_succ', Finset.sum_range_succ']
    have hm : ∑ e ∈ Finset.range m, h (((e + 1 + 1 + 1 : ℕ) : ℤ) - 2) =
        ∑ e ∈ Finset.range m, h ((e : ℤ) + 1) :=
      Finset.sum_congr rfl fun e _ ↦ congrArg h (by omega)
    rw [hm, show ((0 : ℕ) : ℤ) - 2 = -2 by omega, show ((0 + 1 : ℕ) : ℤ) - 2 = -1 by omega,
      show ((0 + 1 + 1 : ℕ) : ℤ) - 2 = 0 by omega, show ((m + 3 : ℕ) : ℤ) - 2 = m + 1 by omega,
      show ((m + 3 + 1 : ℕ) : ℤ) - 2 = m + 2 by omega,
      show ((m + 3 + 1 + 1 : ℕ) : ℤ) - 2 = (m : ℤ) + 3 by omega]; ring
  have hRN : g (m + 1) = P (qc (m + 2) 0 (m + 3 - k.1)) (qc (m + 2) 0 (m + 3 - l.1)) := by
    have hk := (qc_props hN (e := 0) k 0).2.1; have hl := (qc_props hN (e := 0) l 0).2.1
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 + 1 = m + 3 by omega] at hk hl
    dsimp [g]; rw [hk, hl, hrev]
  have hR (z : ℤ) : h ((m : ℤ) + 1 - z) = P (qcInt z (m + 3 - k.1)) (qcInt z (m + 3 - l.1)) := by
    have hk := (qc_props hN (e := 0) k z).2.2; have hl := (qc_props hN (e := 0) l z).2.2
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 + 1 = m + 3 by omega,
      Nat.cast_add, Nat.cast_one] at hk hl
    dsimp [h]; rw [hk, hl, hrev]
  have h0 := hR 0; have h1 := hR (-1); have h2 := hR (-2); rw [sub_zero] at h0
  rw [show ((m : ℤ) + 1) - (-1) = (m : ℤ) + 2 by omega] at h1
  rw [show ((m : ℤ) + 1) - (-2) = (m : ℤ) + 3 by omega] at h2
  have hsplit : ∑ e ∈ Finset.range (m + 2), P (qc (m + 2) e k.1) (qc (m + 2) e l.1) =
      corr k.1 l.1 + corr (m + 2 + 1 - k.1) (m + 2 + 1 - l.1) +
        ∑ e ∈ Finset.range (m + 2 + 4), P (qcInt ((e : ℤ) - 2) k.1) (qcInt ((e : ℤ) - 2) l.1) := by
    rw [← hcorr k l, ← hcorr ⟨m + 3 - k.1, by omega⟩ ⟨m + 3 - l.1, by omega⟩]
    change ∑ e ∈ Finset.range (m + 2), g e = _; linarith [hL, hIco, hRN, h0, h1, h2]
  have hP_bilin (f1 f2 : Fin 3 → ℝ) :
      P (∑ a, f1 a • qcW a) (∑ b, f2 b • qcW b) = ∑ a, ∑ b, (f1 a * f2 b) * P (qcW a) (qcW b) := by
    simp only [Fin.sum_univ_three, haddL, haddR, hsmL, hsmR]; ring
  have hexp (e : ℤ) : P (qcInt e k.1) (qcInt e l.1) = ∑ a : Fin 3, ∑ b : Fin 3,
      if (k.1 : ℤ) = e + a.1 ∧ (l.1 : ℤ) = e + b.1 then P (qcW a) (qcW b) else 0 := by
    rw [qcInt_eq_sum e k.1, qcInt_eq_sum e l.1, hP_bilin]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hka : (k.1 : ℤ) = e + a.1 <;> by_cases hlb : (l.1 : ℤ) = e + b.1 <;> simp [hka, hlb]
  have hpair : ∑ e ∈ Finset.range (m + 2 + 4),
        P (qcInt ((e : ℤ) - 2) k.1) (qcInt ((e : ℤ) - 2) l.1) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        if ((l.1 : ℤ) - k.1) = (b.1 : ℤ) - a.1 then P (qcW a) (qcW b) else 0 := by
    simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hd : ((l.1 : ℤ) - k.1) = (b.1 : ℤ) - a.1
    · rw [ite_eq_left hd, Finset.sum_eq_single (k.1 + 2 - a.1)
        (fun e _ he ↦ ite_eq_right fun h ↦ he (by omega))
        (fun hm ↦ (hm (Finset.mem_range.mpr (by omega))).elim), ite_eq_left ⟨by omega, by omega⟩]
    · rw [ite_eq_right hd, Finset.sum_eq_zero]; intro e _; exact ite_eq_right fun h ↦ hd (by omega)
  have hsten_all (d : ℤ) : scale * ∑ a : Fin 3, ∑ b : Fin 3,
      (if d = (b.1 : ℤ) - a.1 then P (qcW a) (qcW b) else 0) =
      if d.natAbs ≤ 2 then sten d.natAbs else 0 := by
    by_cases hd : d.natAbs ≤ 2
    · rw [ite_eq_left hd]; set d' : Fin 3 := ⟨d.natAbs, by omega⟩
      rcases le_or_gt 0 d with h0 | h0
      · simpa [show (d'.1 : ℤ) = d by dsimp [d']; omega] using hsten d'
      · have hs : ∑ a : Fin 3, ∑ b : Fin 3,
            (if d = (b.1 : ℤ) - a.1 then P (qcW a) (qcW b) else 0) =
            ∑ b : Fin 3, ∑ a : Fin 3,
              (if (d'.1 : ℤ) = (a.1 : ℤ) - b.1 then P (qcW b) (qcW a) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
            simp only [hsym (qcW a) (qcW b), show (d = (b.1 : ℤ) - a.1 ↔
              (d'.1 : ℤ) = (a.1 : ℤ) - b.1) by dsimp [d']; omega]
        rw [hs]; exact hsten d'
    · rw [ite_eq_right hd, Finset.sum_eq_zero (fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
        ite_eq_right fun h ↦ by omega), mul_zero]
  rw [← Finset.mul_sum, hsplit, hpair, mul_add, hsten_all ((l.1 : ℤ) - k.1)]; ring

private lemma sum_elem_integrals {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℝ} {val : ℕ → ℝ}
    (hg : ∀ e < N, IntervalIntegrable g MeasureTheory.volume ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N) ∧
      ∫ x in ((e : ℝ) / N)..(((e + 1 : ℕ) : ℝ) / N), g x = val e) :
    ∫ x in (0 : ℝ)..1, g x = ∑ e ∈ Finset.range N, val e := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun e : ℕ ↦ (e : ℝ) / N)
    (n := N) fun e he ↦ (hg e he).1
  simp only [Nat.cast_zero, zero_div, div_self hN0] at hsum
  exact hsum.symm.trans (Finset.sum_congr rfl fun e he ↦ (hg e (Finset.mem_range.mp he)).2)

/-- Exact Galerkin integration of `igaNeumannStiffness1D N 2` for all $N \ge 2$. -/
theorem igaNeumannStiffness1D_quad_eq {N : ℕ} (hN : 2 ≤ N) :
    igaNeumannStiffness1D N 2 = quadNeumannKFormula N := by
  rw [igaNeumannStiffness1D_def, quadNeumannKFormula_def]
  refine igaNeumann_quad_eq_aux hN qstiffPair quadLeftStiffnessCorr
    (quadStiffnessStencil (1 / (N : ℝ))) (N : ℝ) energyBilin1D (fun k l ↦ by
      rw [energyBilin1D_def]
      exact sum_elem_integrals hN fun e he ↦ (quad_elem_pair_integrals hN he k l).1)
    (fun _ _ _ ↦ by dsimp [qstiffPair]; ring) (fun _ _ _ ↦ by dsimp [qstiffPair]; ring)
    (fun _ _ ↦ by dsimp [qstiffPair]; ring) (fun _ _ ↦ by dsimp [qstiffPair, revQC]; ring)
    (fun a b ha hb ↦ by rw [quadLeftStiffnessCorr_eq]; interval_cases a <;> interval_cases b <;>
      norm_num [qstiffPair, qc, qcInt, show (0 : ℕ) + 1 ≠ N by omega])
    (fun _ _ h ↦ by rw [quadLeftStiffnessCorr_eq]; split_ifs <;> first | rfl | omega)
    (fun d ↦ by fin_cases d <;> norm_num [Fin.sum_univ_three, qcW, qstiffPair,
      quadStiffnessStencil_zero, quadStiffnessStencil_one, quadStiffnessStencil_two])

/-- Exact Galerkin integration of `igaNeumannMass1D N 2` for all $N \ge 2$. -/
theorem igaNeumannMass1D_quad_eq {N : ℕ} (hN : 2 ≤ N) :
    igaNeumannMass1D N 2 = quadNeumannMFormula N := by
  rw [igaNeumannMass1D_def, quadNeumannMFormula_def]
  refine igaNeumann_quad_eq_aux hN qmassPair quadLeftMassCorr (quadMassStencil (1 / (N : ℝ)))
    (1 / (N : ℝ)) l2Bilin1D (fun k l ↦ by
      rw [l2Bilin1D_def]
      exact sum_elem_integrals hN fun e he ↦ (quad_elem_pair_integrals hN he k l).2)
    (fun _ _ _ ↦ by dsimp [qmassPair]; ring) (fun _ _ _ ↦ by dsimp [qmassPair]; ring)
    (fun _ _ ↦ by dsimp [qmassPair]; ring) (fun _ _ ↦ by dsimp [qmassPair, revQC]; ring)
    (fun a b ha hb ↦ by rw [quadLeftMassCorr_eq]; interval_cases a <;> interval_cases b <;>
      norm_num [qmassPair, qc, qcInt, show (0 : ℕ) + 1 ≠ N by omega])
    (fun _ _ h ↦ by rw [quadLeftMassCorr_eq]; split_ifs <;> first | rfl | omega)
    (fun d ↦ by fin_cases d <;> norm_num [Fin.sum_univ_three, qcW, qmassPair,
      quadMassStencil_zero, quadMassStencil_one, quadMassStencil_two])

/-! ### 4. Congruence Reduction, Positive Definiteness, Analytical Eigenpairs, and Index Shift -/

private lemma quadReductionMatrix_mulVec_apply {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ)
    (i : Fin (N + 2)) :
    ((quadReductionMatrix N).mulVec x) i = if i.1 = 0 then x ⟨0, hN⟩
      else if hiN : i.1 = N + 1 then x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
      else x ⟨i.1 - 1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]; split_ifs with hi0 hiN
  · exact (Finset.sum_eq_single_of_mem ⟨0, hN⟩ (Finset.mem_univ _) fun l _ hl ↦ by
      simp [quadReductionMatrix_apply, hi0, Fin.val_ne_of_ne hl]).trans (by simp [hi0])
  · exact (Finset.sum_eq_single_of_mem ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ (Finset.mem_univ _)
      fun l _ hl ↦ by simp [quadReductionMatrix_apply, hiN, l.isLt.ne',
        show l.1 + 1 ≠ N from fun h ↦ hl (Fin.ext (by dsimp; omega))]).trans
      (by simp [hiN, show N - 1 + 1 = N by omega])
  · exact (Finset.sum_eq_single_of_mem ⟨i.1 - 1, by omega⟩ (Finset.mem_univ _) fun l _ hl ↦ by
      have hne : i.1 ≠ l.1 + 1 := fun h ↦ hl (Fin.ext (by dsimp; omega))
      simp [quadReductionMatrix_apply, hi0, hiN, hne]).trans
      (by simp [hi0, hiN, show i.1 - 1 + 1 = i.1 by omega])

/-- Injectivity of the quadratic boundary prolongation matrix `quadReductionMatrix N`. -/
theorem quadReductionMatrix_injective (N : ℕ) :
    Function.Injective (quadReductionMatrix N).mulVec := by
  intro x y hxy; ext k
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Fin.elim0 k
  · have hk := congr_fun hxy ⟨k.1 + 1, by omega⟩
    rw [quadReductionMatrix_mulVec_apply hN, quadReductionMatrix_mulVec_apply hN] at hk
    simpa [show k.1 + 1 ≠ 0 by omega, k.isLt.ne] using hk

/-- Range characterization of `quadReductionMatrix N`: $v$ lies in the range iff $v_0 - v_1 = 0$
and $v_{N+1} - v_N = 0$ ($N \ge 1$). -/
theorem mem_range_quadReductionMatrix_iff {N : ℕ} (hN : 1 ≤ N) (v : Fin (N + 2) → ℝ) :
    v ∈ LinearMap.range (quadReductionMatrix N).mulVecLin ↔
      v ⟨0, by omega⟩ - v ⟨1, by omega⟩ = 0 ∧ v ⟨N + 1, by omega⟩ - v ⟨N, by omega⟩ = 0 := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨hv0, hv1⟩ ↦ ⟨fun k ↦ v ⟨k.1 + 1, by omega⟩, funext fun i ↦ ?_⟩⟩
  · subst hx; simp only [Matrix.mulVecLin_apply, quadReductionMatrix_mulVec_apply hN]
    simp [show (1 : ℕ) ≠ 0 by omega, show N ≠ 0 by omega]
  · rw [Matrix.mulVecLin_apply, quadReductionMatrix_mulVec_apply hN]; split_ifs with hi0 hiN
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; linarith
    · rw [show i = ⟨N + 1, by omega⟩ from Fin.ext hiN,
        show (⟨N - 1 + 1, by omega⟩ : Fin (N + 2)) = ⟨N, by omega⟩ from Fin.ext (by dsimp; omega)]
      linarith
    · rw [show (⟨i.1 - 1 + 1, by omega⟩ : Fin (N + 2)) = i from Fin.ext (by dsimp; omega)]

private lemma quadReductionMatrix_transpose_mulVec {N : ℕ} (w : Fin (N + 2) → ℝ) (k : Fin N) :
    ((quadReductionMatrix N)ᵀ *ᵥ w) k = w ⟨k.1 + 1, by omega⟩ +
      (if k.1 = 0 then w ⟨0, by omega⟩ else 0) +
      (if k.1 + 1 = N then w ⟨N + 1, by omega⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hsub : ∑ a : Fin (N + 2), (quadReductionMatrix N)ᵀ k a * w a =
      ∑ a ∈ ({⟨0, by omega⟩, ⟨k.1 + 1, by omega⟩, ⟨N + 1, by omega⟩} : Finset (Fin (N + 2))),
        quadReductionMatrix N a k * w a := (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at ha
    simp [quadReductionMatrix_apply, ha.1, ha.2.1, ha.2.2]).symm
  rw [hsub, Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_insert (by simp [Fin.ext_iff]; omega), Finset.sum_singleton]
  simp [quadReductionMatrix_apply, k.isLt.ne, k.isLt.ne']; split_ifs <;> ring

private lemma quad_congr_entry {N : ℕ} (A : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) (i j : Fin N) :
    FiniteElement.congruenceMatrix (quadReductionMatrix N) A i j =
      A ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ +
      (if i.1 = 0 then A ⟨0, by omega⟩ ⟨j.1 + 1, by omega⟩ else 0) +
      (if i.1 + 1 = N then A ⟨N + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ else 0) +
      (if j.1 = 0 then A ⟨i.1 + 1, by omega⟩ ⟨0, by omega⟩ else 0) +
      (if j.1 + 1 = N then A ⟨i.1 + 1, by omega⟩ ⟨N + 1, by omega⟩ else 0) +
      (if i.1 = 0 ∧ j.1 = 0 then A ⟨0, by omega⟩ ⟨0, by omega⟩ else 0) +
      (if i.1 = 0 ∧ j.1 + 1 = N then A ⟨0, by omega⟩ ⟨N + 1, by omega⟩ else 0) +
      (if i.1 + 1 = N ∧ j.1 = 0 then A ⟨N + 1, by omega⟩ ⟨0, by omega⟩ else 0) +
      (if i.1 + 1 = N ∧ j.1 + 1 = N then A ⟨N + 1, by omega⟩ ⟨N + 1, by omega⟩ else 0) := by
  have h1 : FiniteElement.congruenceMatrix (quadReductionMatrix N) A i j =
      ((quadReductionMatrix N)ᵀ *ᵥ fun r ↦ (A * quadReductionMatrix N) r j) i := by
    rw [FiniteElement.congruenceMatrix_def, Matrix.mul_assoc, Matrix.mul_apply]; rfl
  have h2 (r : Fin (N + 2)) : (A * quadReductionMatrix N) r j =
      ((quadReductionMatrix N)ᵀ *ᵥ fun s ↦ A r s) j := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [Matrix.transpose_apply, mul_comm]
  rw [h1]; simp_rw [h2, quadReductionMatrix_transpose_mulVec]
  by_cases hi0 : i.1 = 0 <;> by_cases hiN : i.1 + 1 = N <;> by_cases hj0 : j.1 = 0 <;>
    by_cases hjN : j.1 + 1 = N <;> by_cases hN1 : (1 : ℕ) = N <;>
    simp [hi0, hiN, hj0, hjN, hN1] <;> ring

private lemma congruenceMatrix_quadFormula_eq {N : ℕ} (hN : 2 ≤ N)
    (ξ : ℕ → ℝ) (c : ℝ) (corr : ℕ → ℕ → ℝ)
    (hc3 : ∀ a b, 3 ≤ a ∨ 3 ≤ b → corr a b = 0) (hc22 : corr 2 2 = 0)
    (hc02 : c * (corr 0 2 + corr 1 2) = 0) (hc20 : c * (corr 2 0 + corr 2 1) = 0)
    (h00 : 2 * ξ 0 + 2 * ξ 1 + c * (corr 0 0 + corr 0 1 + corr 1 0 + corr 1 1) = ξ 0 + ξ 1) :
    FiniteElement.congruenceMatrix (quadReductionMatrix N)
      (bandedToeplitz (N + 2) 2 ξ +
        c • Matrix.of fun a b : Fin (N + 2) ↦ corr a.1 b.1 + corr (N + 1 - a.1) (N + 1 - b.1)) =
      bandedToeplitz N 2 ξ + neumannBoundaryAdditive N 2 ξ := by
  let B := bandedToeplitz (N + 2) 2 ξ
  let L : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ := c • Matrix.of fun a b ↦ corr a.1 b.1
  let R : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
    c • Matrix.of fun a b ↦ corr (N + 1 - a.1) (N + 1 - b.1)
  rw [show bandedToeplitz (N + 2) 2 ξ + c • Matrix.of (fun a b : Fin (N + 2) ↦ corr a.1 b.1 +
      corr (N + 1 - a.1) (N + 1 - b.1)) = B + (L + R) by ext; simp [B, L, R, mul_add],
    FiniteElement.congruenceMatrix_add, FiniteElement.congruenceMatrix_add]
  have hL (i j : Fin N) : FiniteElement.congruenceMatrix (quadReductionMatrix N) L i j =
      if i.1 = 0 ∧ j.1 = 0 then c * (corr 0 0 + corr 0 1 + corr 1 0 + corr 1 1) else 0 := by
    rw [quad_congr_entry]; simp only [L, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      hc3 _ _ (Or.inl (by omega : 3 ≤ N + 1)), hc3 _ _ (Or.inr (by omega : 3 ≤ N + 1)),
      mul_zero, ite_self, add_zero]
    rcases lt_or_ge i.1 2 with hi | hi <;> rcases lt_or_ge j.1 2 with hj | hj
    · interval_cases i.1 <;> interval_cases j.1
      · simp; ring
      · simp only [zero_add, Nat.reduceAdd, ↓reduceIte, one_ne_zero, add_zero, and_false]
        rw [← mul_add, add_comm (corr 1 2), hc02]
      · simp only [Nat.reduceAdd, zero_add, one_ne_zero, ↓reduceIte, add_zero, and_true]
        rw [← mul_add, add_comm (corr 2 1), hc20]
      · simp [hc22]
    · simp [show j.1 ≠ 0 by omega, hc3 _ _ (Or.inr (by omega : 3 ≤ j.1 + 1))]
    · simp [show i.1 ≠ 0 by omega, hc3 _ _ (Or.inl (by omega : 3 ≤ i.1 + 1))]
    · simp [show i.1 ≠ 0 by omega, show j.1 ≠ 0 by omega, hc3 _ _ (Or.inl (by omega : 3 ≤ i.1 + 1))]
  have hR (a b : Fin N) : FiniteElement.congruenceMatrix (quadReductionMatrix N) R a b =
      FiniteElement.congruenceMatrix (quadReductionMatrix N) L (Fin.rev a) (Fin.rev b) := by
    rw [quad_congr_entry, quad_congr_entry]; simp only [R, L, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Fin.val_rev, show N + 1 - (a.1 + 1) = N - (a.1 + 1) + 1 by omega,
      show N + 1 - (b.1 + 1) = N - (b.1 + 1) + 1 by omega, show N + 1 - 0 = N + 1 by omega,
      show N + 1 - (N + 1) = 0 by omega, show (N - (a.1 + 1) = 0 ↔ a.1 + 1 = N) by omega,
      show (N - (b.1 + 1) = 0 ↔ b.1 + 1 = N) by omega,
      show (N - (a.1 + 1) + 1 = N ↔ a.1 = 0) by omega,
      show (N - (b.1 + 1) + 1 = N ↔ b.1 = 0) by omega]; ring
  have hB_row0 (k : Fin N) : B ⟨0, by omega⟩ ⟨k.1 + 1, by omega⟩ =
      if k.1 = 0 then ξ 1 else if k.1 = 1 then ξ 2 else 0 := by
    simp only [B, bandedToeplitz_apply]
    rcases (show k.1 = 0 ∨ k.1 = 1 ∨ 2 ≤ k.1 by omega) with hk | hk | hk
    · simp [hk]
    · simp [hk]
    · simp only [show k.1 ≠ 0 by omega, show k.1 ≠ 1 by omega, ite_false]
      rw [ite_eq_right]; intro h; dsimp at h; omega
  have hB_sym (u v : Fin (N + 2)) : B u v = B v u := by
    simp only [B, bandedToeplitz_apply, show ((u : ℤ) - v).natAbs = ((v : ℤ) - u).natAbs by omega]
  have hLTerm (a b : Fin N) :
      (if a.1 = 0 then B ⟨0, by omega⟩ ⟨b.1 + 1, by omega⟩ else 0) +
      (if b.1 = 0 then B ⟨a.1 + 1, by omega⟩ ⟨0, by omega⟩ else 0) +
      (if a.1 = 0 ∧ b.1 = 0 then B ⟨0, by omega⟩ ⟨0, by omega⟩ else 0) +
      FiniteElement.congruenceMatrix (quadReductionMatrix N) L a b =
      if a.1 + b.1 + 1 ≤ 2 then ξ (a.1 + b.1 + 1) else 0 := by
    rw [hB_row0 b, hB_sym _ ⟨0, by omega⟩, hB_row0 a, hL,
      show B ⟨0, by omega⟩ ⟨0, by omega⟩ = ξ 0 by simp [B, bandedToeplitz_apply]]
    rcases lt_or_ge a.1 2 with ha | ha <;> rcases lt_or_ge b.1 2 with hb | hb
    · interval_cases a.1 <;> interval_cases b.1 <;> simp; linarith
    · simp [show b.1 ≠ 0 by omega, show b.1 ≠ 1 by omega, show ¬ (a.1 + b.1 + 1 ≤ 2) by omega]
    · simp [show a.1 ≠ 0 by omega, show a.1 ≠ 1 by omega, show ¬ (a.1 + b.1 + 1 ≤ 2) by omega]
    · simp [show a.1 ≠ 0 by omega, show b.1 ≠ 0 by omega, show ¬ (a.1 + b.1 + 1 ≤ 2) by omega]
  ext i j
  have hRTerm := hLTerm (Fin.rev i) (Fin.rev j); rw [← hR i j] at hRTerm
  have hB1 : B ⟨0, by omega⟩ ⟨N - (j.1 + 1) + 1, by omega⟩ =
      B ⟨N + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ := by
    simp only [B, bandedToeplitz_apply,
      show (((N - (j.1 + 1) + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)).natAbs =
        (((j.1 + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)).natAbs by omega]
  have hB2 : B ⟨N - (i.1 + 1) + 1, by omega⟩ ⟨0, by omega⟩ =
      B ⟨i.1 + 1, by omega⟩ ⟨N + 1, by omega⟩ := by
    simp only [B, bandedToeplitz_apply,
      show (((0 : ℕ) : ℤ) - ((N - (i.1 + 1) + 1 : ℕ) : ℤ)).natAbs =
        (((N + 1 : ℕ) : ℤ) - ((i.1 + 1 : ℕ) : ℤ)).natAbs by omega]
  simp only [Fin.val_rev, show N - (i.1 + 1) = 0 ↔ i.1 + 1 = N by omega,
    show N - (j.1 + 1) = 0 ↔ j.1 + 1 = N by omega,
    show N - (i.1 + 1) + (N - (j.1 + 1)) + 1 = (N - 1 - i.1) + (N - 1 - j.1) + 1 by omega,
    show B ⟨0, by omega⟩ ⟨0, by omega⟩ = B ⟨N + 1, by omega⟩ ⟨N + 1, by omega⟩ by
      simp [B, bandedToeplitz_apply]] at hRTerm
  rw [hB1, hB2] at hRTerm
  have hB0N : B ⟨0, by omega⟩ ⟨N + 1, by omega⟩ = 0 := by
    simp only [B, bandedToeplitz_apply]; rw [ite_eq_right]; intro h; omega
  have hL_eq := hLTerm i j
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, neumannBoundaryAdditive_apply,
    quad_congr_entry B i j, hB0N, hB_sym ⟨N + 1, _⟩ ⟨0, _⟩, hB0N]
  simp only [ite_self, add_zero, show B ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ =
    bandedToeplitz N 2 ξ i j by simp [B, bandedToeplitz_apply]]
  linarith [hL_eq, hRTerm]

/-- Exact congruence reduction of `quadNeumannKFormula N` to `quadReducedK N` ($N \ge 2$). -/
theorem congruenceMatrix_quadNeumannKFormula {N : ℕ} (hN : 2 ≤ N) :
    FiniteElement.congruenceMatrix (quadReductionMatrix N) (quadNeumannKFormula N) =
      quadReducedK N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [quadNeumannKFormula_def, quadReducedK_def]
  refine congruenceMatrix_quadFormula_eq hN _ _ quadLeftStiffnessCorr
    (fun _ _ h ↦ by rw [quadLeftStiffnessCorr_eq]; split_ifs <;> first | rfl | omega)
    (by simp [quadLeftStiffnessCorr_eq]) (by simp [quadLeftStiffnessCorr_eq]; norm_num)
    (by simp [quadLeftStiffnessCorr_eq]; norm_num) ?_
  simp only [quadStiffnessStencil_zero, quadStiffnessStencil_one, quadLeftStiffnessCorr_eq]
  norm_num; field_simp [hN0]; ring

/-- Exact congruence reduction of `quadNeumannMFormula N` to `quadReducedM N` ($N \ge 2$). -/
theorem congruenceMatrix_quadNeumannMFormula {N : ℕ} (hN : 2 ≤ N) :
    FiniteElement.congruenceMatrix (quadReductionMatrix N) (quadNeumannMFormula N) =
      quadReducedM N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [quadNeumannMFormula_def, quadReducedM_def]
  refine congruenceMatrix_quadFormula_eq hN _ _ quadLeftMassCorr
    (fun _ _ h ↦ by rw [quadLeftMassCorr_eq]; split_ifs <;> first | rfl | omega)
    (by simp [quadLeftMassCorr_eq]) (by simp [quadLeftMassCorr_eq]; norm_num)
    (by simp [quadLeftMassCorr_eq]; norm_num) ?_
  simp only [quadMassStencil_zero, quadMassStencil_one, quadLeftMassCorr_eq]
  norm_num; field_simp [hN0]; ring

/-- Exact congruence reduction of `igaNeumannStiffness1D N 2` to `quadReducedK N` ($N \ge 2$). -/
theorem congruenceMatrix_igaNeumannStiffness1D_quad {N : ℕ} (hN : 2 ≤ N) :
    FiniteElement.congruenceMatrix (quadReductionMatrix N) (igaNeumannStiffness1D N 2) =
      quadReducedK N := by
  rw [igaNeumannStiffness1D_quad_eq hN, congruenceMatrix_quadNeumannKFormula hN]

/-- Exact congruence reduction of `igaNeumannMass1D N 2` to `quadReducedM N` ($N \ge 2$). -/
theorem congruenceMatrix_igaNeumannMass1D_quad {N : ℕ} (hN : 2 ≤ N) :
    FiniteElement.congruenceMatrix (quadReductionMatrix N) (igaNeumannMass1D N 2) =
      quadReducedM N := by rw [igaNeumannMass1D_quad_eq hN, congruenceMatrix_quadNeumannMFormula hN]

/-- For $N \ge 3$, `quadReducedK N` and `quadReducedM N` match literal `neumannBoundaryMatrix`. -/
theorem quadReduced_eq_neumannBoundaryMatrix {N : ℕ} (hN : 3 ≤ N) :
    quadReducedK N = bandedToeplitz N 2 (quadStiffnessStencil (1 / (N : ℝ))) +
        neumannBoundaryMatrix N 2 (quadStiffnessStencil (1 / (N : ℝ))) ∧
      quadReducedM N = bandedToeplitz N 2 (quadMassStencil (1 / (N : ℝ))) +
        neumannBoundaryMatrix N 2 (quadMassStencil (1 / (N : ℝ))) := by
  rw [quadReducedK_def, quadReducedM_def, neumannBoundaryMatrix_eq_additive (by omega : 2 < N),
    neumannBoundaryMatrix_eq_additive (by omega : 2 < N)]; exact ⟨rfl, rfl⟩

/-- Trigonometric polynomial evaluation of `stencilCosSum 2 (quadMassStencil (1 / N)) θ`. -/
theorem stencilCosSum_quadMassStencil (N : ℕ) (θ : ℝ) :
    stencilCosSum 2 (quadMassStencil (1 / (N : ℝ))) θ =
      (1 / (60 * (N : ℝ))) * (33 + 26 * Real.cos θ + Real.cos (2 * θ)) := by
  rw [stencilCosSum_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton, quadMassStencil_zero, quadMassStencil_one, quadMassStencil_two]
  push_cast
  by_cases hN0 : (N : ℝ) = 0
  · simp [hN0]
  · field_simp [hN0]; ring

/-- Trigonometric polynomial evaluation of `stencilCosSum 2 (quadStiffnessStencil (1 / N)) θ`. -/
theorem stencilCosSum_quadStiffnessStencil (N : ℕ) (θ : ℝ) :
    stencilCosSum 2 (quadStiffnessStencil (1 / (N : ℝ))) θ =
      ((N : ℝ) / 3) * (3 - 2 * Real.cos θ - Real.cos (2 * θ)) := by
  rw [stencilCosSum_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton, quadStiffnessStencil_zero, quadStiffnessStencil_one,
    quadStiffnessStencil_two]
  push_cast
  by_cases hN0 : (N : ℝ) = 0
  · simp [hN0]
  · field_simp [hN0]; ring

/-- Positive definiteness of `quadReducedM N` for all $N \ge 2$. -/
theorem posDef_quadReducedM {N : ℕ} (hN : 2 ≤ N) : (quadReducedM N).PosDef := by
  rw [quadReducedM_def, posDef_bandedToeplitz_add_neumann_iff (by omega : 2 ≤ N)]
  intro j; rw [stencilCosSum_quadMassStencil]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hd := quadMassDenom_ge ((j.1 : ℝ) * Real.pi / N); positivity

/-- Invertibility of `quadReducedM N` for all $N \ge 2$. -/
theorem isUnit_quadReducedM {N : ℕ} (hN : 2 ≤ N) : IsUnit (quadReducedM N) :=
  (posDef_quadReducedM hN).isUnit

/-- Identification of the stencil eigenvalue ratio with `quadReducedEigenvalue N j` ($N \ge 2$). -/
theorem case2Eigenvalue_quad_eq {N : ℕ} (hN : 2 ≤ N) (j : Fin N) :
    case2Eigenvalue N 2 (quadStiffnessStencil (1 / (N : ℝ)))
      (quadMassStencil (1 / (N : ℝ))) j = quadReducedEigenvalue N j := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set θ := (j.1 : ℝ) * Real.pi / N
  have hd0 : 33 + 26 * Real.cos θ + Real.cos (2 * θ) ≠ 0 := by linarith [quadMassDenom_ge θ]
  rw [case2Eigenvalue_def, quadReducedEigenvalue_def,
    stencilCosSum_quadStiffnessStencil, stencilCosSum_quadMassStencil,
    show (j.1 : ℝ) * Real.pi * (1 / (N : ℝ)) = θ by dsimp [θ]; ring]
  have hnum : ((N : ℝ) / 3) * (3 - 2 * Real.cos θ - Real.cos (2 * θ)) = (1 / (60 * (N : ℝ))) *
      (-20 * (N : ℝ) ^ 2 * (33 + 26 * Real.cos θ + Real.cos (2 * θ)) +
        240 * (N : ℝ) ^ 2 * (3 + 2 * Real.cos θ)) := by
    rw [Real.cos_two_mul]; field_simp [hN0]; ring
  rw [hnum, mul_div_mul_left _ _ (by positivity : (1 / (60 * (N : ℝ))) ≠ 0), add_div,
    mul_div_cancel_right₀ _ hd0]

/-- Equivalence between `quadReducedEigenvalue N j` and $N^2 \Lambda^h(j \pi / N)$. -/
theorem quadReducedEigenvalue_eq_internalDispersion (N : ℕ) (j : Fin N) :
    quadReducedEigenvalue N j =
      (N : ℝ) ^ 2 * quadInternalDispersion ((j.1 : ℝ) * Real.pi / (N : ℝ)) := by
  rw [quadReducedEigenvalue_def, quadInternalDispersion_def,
    show (j.1 : ℝ) * Real.pi * (1 / (N : ℝ)) = (j.1 : ℝ) * Real.pi / N by ring]; ring

/-- Exact zero eigenvalue $\lambda^h_1 = 0$ for the constant Neumann mode $j = 0$. -/
theorem quadReducedEigenvalue_zero {N : ℕ} (hN : 1 ≤ N) :
    quadReducedEigenvalue N ⟨0, by omega⟩ = 0 := by
  rw [quadReducedEigenvalue_eq_internalDispersion]; simp

/-- Exact analytical cosine eigenpairs of `(quadReducedM N, quadReducedK N)` ($N \ge 2$). -/
theorem quadReduced_analytical_eigenpairs {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc : c ≠ 0) (j : Fin N) :
    FiniteElement.IsGeneralizedEigenpair (quadReducedM N) (quadReducedK N)
      (quadReducedEigenvalue N j) (case2Eigenvector N c j) := by
  rw [quadReducedK_def, quadReducedM_def, ← case2Eigenvalue_quad_eq hN j]
  exact case2_analytical_eigenpairs_additive (by omega : 2 ≤ N)
    ((quadReducedM_def N) ▸ isUnit_quadReducedM hN) hc j

/-- End-to-end analytical eigenpairs for congruently reduced Galerkin matrices ($N \ge 2$). -/
theorem quadReduced_igaNeumann_eigenpairs {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc : c ≠ 0) (j : Fin N) :
    FiniteElement.IsGeneralizedEigenpair
      (FiniteElement.congruenceMatrix (quadReductionMatrix N) (igaNeumannMass1D N 2))
      (FiniteElement.congruenceMatrix (quadReductionMatrix N) (igaNeumannStiffness1D N 2))
      (quadReducedEigenvalue N j) (case2Eigenvector N c j) := by
  rw [congruenceMatrix_igaNeumannStiffness1D_quad hN, congruenceMatrix_igaNeumannMass1D_quad hN]
  exact quadReduced_analytical_eigenpairs hN hc j

/-- Uniform row-wise dispersion consistency across every row $i$ of `quadReducedK N` and
`quadReducedM N` ($N \ge 2$). -/
theorem quadReduced_all_rows_consistent {N : ℕ} (hN : 2 ≤ N) (c : ℝ) (j i : Fin N) :
    (quadReducedK N *ᵥ case2Eigenvector N c j) i =
      ((N : ℝ) ^ 2 * quadInternalDispersion ((j.1 : ℝ) * Real.pi / (N : ℝ))) *
        (quadReducedM N *ᵥ case2Eigenvector N c j) i := by
  by_cases hc : c = 0
  · subst hc; simp [case2Eigenvector_def]
  · have heig := (FiniteElement.isGeneralizedEigenpair_iff _ _ _ _).mp
      (quadReduced_analytical_eigenpairs hN hc j)
    simpa [quadReducedEigenvalue_eq_internalDispersion, Pi.smul_apply, smul_eq_mul] using
      congr_fun heig.2 i

/-- Witness of the 0-based vs. 1-based mode index shift at $N = 3, c = 1$: mode `1` solves
eigenvalue `1` and does NOT solve eigenvalue `0`. -/
theorem not_quadReduced_eigenpair_shifted_index :
    quadReducedEigenvalue 3 ⟨0, by omega⟩ = 0 ∧
      FiniteElement.IsGeneralizedEigenpair (quadReducedM 3) (quadReducedK 3)
        (quadReducedEigenvalue 3 ⟨1, by omega⟩) (case2Eigenvector 3 1 ⟨1, by omega⟩) ∧
      ¬ FiniteElement.IsGeneralizedEigenpair (quadReducedM 3) (quadReducedK 3)
        (quadReducedEigenvalue 3 ⟨0, by omega⟩) (case2Eigenvector 3 1 ⟨1, by omega⟩) := by
  have h1 := quadReduced_analytical_eigenpairs (N := 3) (by omega) one_ne_zero ⟨1, by omega⟩
  refine ⟨quadReducedEigenvalue_zero (by omega), h1, fun hbad ↦ ?_⟩
  obtain ⟨hne, he0⟩ := (FiniteElement.isGeneralizedEigenpair_iff _ _ _ _).mp hbad
  obtain ⟨_, he1⟩ := (FiniteElement.isGeneralizedEigenpair_iff _ _ _ _).mp h1
  have hsum := he0.symm.trans he1
  rw [quadReducedEigenvalue_zero (by omega), zero_smul] at hsum
  have hlam : quadReducedEigenvalue 3 ⟨1, by omega⟩ ≠ 0 := by
    rw [quadReducedEigenvalue_def]; simp only [Nat.cast_one, Nat.cast_ofNat, one_mul]
    rw [show Real.pi * (1 / (3 : ℝ)) = Real.pi / 3 by ring,
      show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  exact hne (Matrix.mulVec_injective_of_isUnit (isUnit_quadReducedM (N := 3) (by omega))
    (by simpa using (smul_eq_zero.mp hsum.symm).resolve_left hlam))

end Papers.arxiv_2010_08159
