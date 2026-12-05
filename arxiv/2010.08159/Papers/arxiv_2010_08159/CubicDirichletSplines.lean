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
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $C^2$ Cubic Dirichlet B-Splines, Infinite-Penalty Reduction, and Analytical Eigenpairs

Piecewise cubic formulas and symmetry, boundary second derivatives and infinite-penalty constraint
($N \ge 3$) with $N = 3$ modified mass counterexample, exact Galerkin integration ($N \ge 4$),
congruence reduction, positive definiteness, and eigenpairs (`arXiv:2010.08159v1`).

## Main declarations

* `igaDirichletBasis1D_cubic_rev`, `igaDirichletBasis1D_cubic_left_elem`,
  `igaDirichletBasis1D_cubic_interior_elem`.
* `iteratedDerivWithin_two_basisExpansion_cubic_zero`, `..._one`,
  `iteratedDerivWithin_two_igaDirichletBasis1D_zero`, `..._one`,
  `boundaryDerivForm_two_basisExpansion_cubic_eq_zero_iff`,
  `dcIgaDirichletM1D_ne_igaDirichletMass1D_three`.
* `igaDirichletStiffness1D_cubic_eq`, `igaDirichletMass1D_cubic_eq`.
* `cubicReductionMatrix_injective`, `mem_range_cubicReductionMatrix_iff`,
  `congruenceMatrix_cubicDirichletKFormula`, `congruenceMatrix_cubicDirichletMFormula`,
  `congruenceMatrix_igaDirichletStiffness1D_cubic`, `congruenceMatrix_igaDirichletMass1D_cubic`,
  `cubicReduced_eq_dirichletBoundaryMatrix`, `stencilCosSum_cubicMassStencil`,
  `stencilCosSum_cubicStiffnessStencil`, `posDef_cubicReducedM`, `isUnit_cubicReducedM`,
  `posDef_cubicReducedK`, `case1Eigenvalue_cubic_eq`,
  `cubicReducedEigenvalue_eq_internalDispersion`, `cubicReduced_analytical_eigenpairs`,
  `cubicReduced_igaDirichlet_eigenpairs`, `cubicReduced_all_rows_consistent`.

## Source correspondence & formalization notes

* `or4IGArev.tex` (`arXiv:2010.08159v1`): Sec. 3 and Subsec. 5.1.
* See `## Formalization Notes` in `Papers/arxiv_2010_08159/README.md` for  at
  $N = 3, p = 3, \eta_{b,1} = 1$.
-/

public section
namespace Papers.arxiv_2010_08159
open scoped Matrix

/-! ### 1. Cubic Uniform Knot Sequence, Symmetry, and Piecewise Polynomials -/

private lemma cknot {N m : ℕ} (hN : 1 ≤ N) :
    uniformOpenKnot N 3 m = ((min (m - 3) N : ℕ) : ℝ) / N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [uniformOpenKnot_apply, BSpline.clampedUniformKnot_def]
  simp only [show N + 3 - 1 = N + 2 by omega, show N + 2 - 3 + 1 = N by omega, sub_zero, mul_one,
    zero_add]
  split_ifs <;> [simp [show m - 3 = 0 by omega];
    rw [min_eq_right (by omega : N ≤ m - 3), div_self hN0]; rw [min_eq_left (by omega : m - 3 ≤ N)]]

private lemma knot_rev {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N + 6) :
    uniformOpenKnot N 3 (N + 6 - m) = 1 - uniformOpenKnot N 3 m := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cknot hN, cknot hN, show min (N + 6 - m - 3) N = N - min (m - 3) N by omega,
    Nat.cast_sub (Nat.min_le_right _ _)]; field_simp [hN0]

private lemma basis_cubic_rev {N : ℕ} (hN : 1 ≤ N) :
    ∀ q ≤ 3, ∀ I, I + q + 1 ≤ N + 6 → ∀ {e : ℕ} {x : ℝ},
      x ∈ Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N) →
      BSpline.basis (uniformOpenKnot N 3) q I (1 - x) =
        BSpline.basis (uniformOpenKnot N 3) q (N + 5 - q - I) x := by
  intro q hq; induction q with
  | zero =>
    intro I _ e x hx; simp only [Nat.sub_zero, BSpline.basis_zero_apply]
    have hne (m : ℕ) : x ≠ uniformOpenKnot N 3 m := fun hm ↦ by
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N; rw [hm, cknot hN] at hx
      rcases le_or_gt (min (m - 3) N) e with h | h
      · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hN0).not_gt hx.1
      · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : e + 1 ≤ min (m - 3) N))
          hN0).not_gt hx.2
    rw [show uniformOpenKnot N 3 I = 1 - uniformOpenKnot N 3 (N + 6 - I) by
        linarith [knot_rev hN (by omega : I ≤ N + 6)],
      show uniformOpenKnot N 3 (I + 1) = 1 - uniformOpenKnot N 3 (N + 5 - I) by
        rw [← show N + 6 - (I + 1) = N + 5 - I by omega, knot_rev hN (by omega)]; ring,
      show N + 5 - I + 1 = N + 6 - I by omega]
    by_cases h1 : uniformOpenKnot N 3 (N + 5 - I) ≤ x ∧ x < uniformOpenKnot N 3 (N + 6 - I)
    · rw [ite_eq_left ⟨by linarith [h1.2], sub_lt_sub_left (lt_of_le_of_ne h1.1 (hne _).symm) 1⟩,
        ite_eq_left h1]
    · rw [ite_eq_right fun ⟨ha, _⟩ ↦ h1 ⟨by linarith, lt_of_le_of_ne (by linarith) (hne _)⟩,
        ite_eq_right h1]
  | succ q ih =>
    intro I hI e x hx; set J := N + 5 - (q + 1) - I
    have hkr {m} (hm : m ≤ N + 6) :
        uniformOpenKnot N 3 m = 1 - uniformOpenKnot N 3 (N + 6 - m) := by linarith [knot_rev hN hm]
    rw [BSpline.basis_succ_apply, BSpline.basis_succ_apply, ih (by omega) I (by omega) hx,
      ih (by omega) (I + 1) (by omega) hx, show N + 5 - q - (I + 1) = J by omega,
      show N + 5 - q - I = J + 1 by omega, add_comm]
    congr 1 <;> [rw [hkr (by omega : I + 1 ≤ _), hkr (by omega : I + q + 2 ≤ _),
        show N + 6 - (I + 1) = J + q + 1 by omega, show N + 6 - (I + q + 2) = J by omega];
      rw [hkr (by omega : I ≤ _), hkr (by omega : I + q + 1 ≤ _),
        show N + 6 - I = J + q + 2 by omega, show N + 6 - (I + q + 1) = J + 1 by omega]] <;>
      (split_ifs with h1 h2 <;> first | rfl | exact absurd (by linarith) h1 |
        exact absurd (by linarith) h2 | (congr 1; field_simp; ring))

/-- Reflection symmetry $\theta_3^{N+1-j}(1 - x) = \theta_3^{j+1}(x)$ on open knot intervals
$(e / N, (e + 1) / N)$ for homogeneous-Dirichlet $C^2$ cubic B-splines ($1 \le N$, $e < N$). -/
theorem igaDirichletBasis1D_cubic_rev {N e : ℕ} (hN : 1 ≤ N) (he : e < N)
    (j : Fin (N + 3 - 2)) {x : ℝ}
    (hx : x ∈ Set.Ioo ((e : ℝ) / (N : ℝ)) (((e + 1 : ℕ) : ℝ) / (N : ℝ))) :
    igaDirichletBasis1D N 3 (Fin.rev j) (1 - x) = igaDirichletBasis1D N 3 j x := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hk_top : uniformOpenKnot N 3 (N + 3) = 1 := by
    rw [cknot hN, Nat.add_sub_cancel, min_self]; exact div_self hN0.ne'
  rw [igaDirichletBasis1D_apply, igaDirichletBasis1D_apply, show N + 3 - 1 = N + 2 by omega,
    BSpline.clampedBasis_eq_basis_of_lt _ 3 (N + 2) _ (by
      rw [hk_top]; linarith [show 0 < x from lt_of_le_of_lt (by positivity) hx.1]),
    BSpline.clampedBasis_eq_basis_of_lt _ 3 (N + 2) _ (by
      rw [hk_top]; exact hx.2.trans_le ((div_le_one hN0).mpr (by exact_mod_cast he))),
    basis_cubic_rev hN 3 le_rfl ((Fin.rev j).1 + 1) (by omega) hx]
  congr 2; simp [Fin.val_rev]; omega

private abbrev CPoly := Fin 4 → ℝ
private noncomputable def mkC (a b c d : ℝ) : CPoly
  | 0 => a | 1 => b | 2 => c | 3 => d
@[simp] private lemma mkC_0 (a b c d : ℝ) : mkC a b c d 0 = a := rfl
@[simp] private lemma mkC_1 (a b c d : ℝ) : mkC a b c d 1 = b := rfl
@[simp] private lemma mkC_2 (a b c d : ℝ) : mkC a b c d 2 = c := rfl
@[simp] private lemma mkC_3 (a b c d : ℝ) : mkC a b c d 3 = d := rfl
private noncomputable def cval (c : CPoly) (t : ℝ) : ℝ :=
  c 0 + c 1 * t + c 2 * t ^ 2 + c 3 * t ^ 3
private noncomputable def cdrv (c : CPoly) : CPoly := mkC (c 1) (2 * c 2) (3 * c 3) 0
private noncomputable def intCoeff : ℤ → CPoly
  | 0 => mkC (1 / 6) (-1 / 2) (1 / 2) (-1 / 6) | 1 => mkC (2 / 3) 0 (-1) (1 / 2)
  | 2 => mkC (1 / 6) (1 / 2) (1 / 2) (-1 / 2) | 3 => mkC 0 0 0 (1 / 6) | _ => mkC 0 0 0 0
private noncomputable def elemCoeff : ℕ → ℕ → CPoly
  | 0, 0 => mkC 0 3 (-9 / 2) (7 / 4) | 0, 1 => mkC 0 0 (3 / 2) (-11 / 12)
  | 0, 2 => mkC 0 0 0 (1 / 6) | 0, _ => mkC 0 0 0 0
  | 1, 0 => mkC (1 / 4) (-3 / 4) (3 / 4) (-1 / 4) | 1, 1 => mkC (7 / 12) (1 / 4) (-5 / 4) (7 / 12)
  | 1, 2 => mkC (1 / 6) (1 / 2) (1 / 2) (-1 / 2) | 1, 3 => mkC 0 0 0 (1 / 6) | 1, _ => mkC 0 0 0 0
  | e, j => intCoeff ((j : ℤ) + 1 - e)
private lemma intCoeff_zero {r : ℤ} (hr : r < 0 ∨ 3 < r) : intCoeff r = mkC 0 0 0 0 := by
  rcases r with (n | n)
  · rcases n with _ | _ | _ | _ | _
    · exfalso; change (0 : ℤ) < 0 ∨ 3 < (0 : ℤ) at hr; omega
    · exfalso; change (1 : ℤ) < 0 ∨ 3 < (1 : ℤ) at hr; omega
    · exfalso; change (2 : ℤ) < 0 ∨ 3 < (2 : ℤ) at hr; omega
    · exfalso; change (3 : ℤ) < 0 ∨ 3 < (3 : ℤ) at hr; omega
    · rfl
  · rfl
private lemma elemCoeff_zero {e p : ℕ} (hp : 4 ≤ p) (he : e = 0 ∨ e = 1) :
    elemCoeff e p = mkC 0 0 0 0 := by
  rcases he with rfl | rfl <;> (rcases p with _ | _ | _ | _ | _ <;> first | rfl | omega)

private lemma cstep {N : ℕ} (hN : 1 ≤ N) (u v a b : ℕ) (hu : min (u - 3) N = a)
    (hv : min (v - 3) N = b) (hab : a < b) (x y : ℝ) :
    (if uniformOpenKnot N 3 v = uniformOpenKnot N 3 u then 0 else
      ((x - uniformOpenKnot N 3 u) / (uniformOpenKnot N 3 v - uniformOpenKnot N 3 u)) * y) =
      (((N : ℝ) * x - a) / ((b : ℝ) - a)) * y ∧
    (if uniformOpenKnot N 3 v = uniformOpenKnot N 3 u then 0 else
      ((uniformOpenKnot N 3 v - x) / (uniformOpenKnot N 3 v - uniformOpenKnot N 3 u)) * y) =
      (((b : ℝ) - (N : ℝ) * x) / ((b : ℝ) - a)) * y := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne : uniformOpenKnot N 3 v ≠ uniformOpenKnot N 3 u := by
    rw [cknot hN, cknot hN, hu, hv, ← sub_ne_zero, ← sub_div]
    exact div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hab.ne')) hN0
  rw [ite_eq_right hne, ite_eq_right hne, cknot hN, cknot hN, hu, hv]
  exact ⟨by field_simp [hN0], by field_simp [hN0]⟩

private lemma basis1D_cubic_left_Ico {N e : ℕ} (hN : 3 ≤ N) (he : e + 2 < N)
    (j : Fin (N + 3 - 2)) {x : ℝ} (hx : x ∈ Set.Ico ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N)) :
    igaDirichletBasis1D N 3 j x = cval (elemCoeff e j.1) ((N : ℝ) * x - e) := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmono : Monotone (uniformOpenKnot N 3) :=
    uniformOpenKnot_def N 3 ▸ BSpline.monotone_clampedUniformKnot (N + 2) 3 zero_le_one
  have hx_top : x < uniformOpenKnot N 3 (N + 3) := by
    rw [cknot hN1, Nat.add_sub_cancel, min_self, div_self hN0.ne']
    exact hx.2.trans_le ((div_le_one hN0).mpr (by exact_mod_cast (by omega : e + 1 ≤ N)))
  have b0 (p m : ℕ) (hm : m + p + 1 ≤ e + 3 ∨ e + 4 ≤ m) :
      BSpline.basis (uniformOpenKnot N 3) p m x = 0 := by
    rcases hm with h | h
    · exact BSpline.basis_eq_zero_of_le hmono (le_trans (cknot hN1 ▸ div_le_div_of_nonneg_right
        (by exact_mod_cast (by omega : min (m + p + 1 - 3) N ≤ e)) hN0.le) hx.1)
    · exact BSpline.basis_eq_zero_of_lt hmono (hx.2.trans_le (cknot hN1 ▸ div_le_div_of_nonneg_right
        (by exact_mod_cast (by omega : e + 1 ≤ min (m - 3) N)) hN0.le))
  set t := (N : ℝ) * x - e
  have cs (u v a b : ℕ) (hu : min (u - 3) N = a) (hv : min (v - 3) N = b) (hab : a < b) :=
    cstep hN1 u v a b hu hv hab x
  have hb0 : BSpline.basis (uniformOpenKnot N 3) 0 (e + 3) x = 1 := by
    rw [BSpline.basis_zero_apply, cknot hN1, cknot hN1, show min (e + 3 - 3) N = e by omega,
      show min (e + 3 + 1 - 3) N = e + 1 by omega]; exact ite_eq_left hx
  have hb1L : BSpline.basis (uniformOpenKnot N 3) 1 (e + 2) x = 1 - t := by
    rw [BSpline.basis_succ_apply, b0 0 (e + 2) (Or.inl le_rfl), hb0,
      (cs (e + 3) (e + 4) e (e + 1) (by omega) (by omega) (by omega) _).2]
    push_cast; simp [t]; ring
  have hb1R : BSpline.basis (uniformOpenKnot N 3) 1 (e + 3) x = t := by
    rw [BSpline.basis_succ_apply, hb0, b0 0 (e + 4) (Or.inr le_rfl),
      (cs (e + 3) (e + 4) e (e + 1) (by omega) (by omega) (by omega) _).1]; push_cast; simp [t]
  have hb2_1 : BSpline.basis (uniformOpenKnot N 3) 2 (e + 1) x =
      if e = 0 then (1 - t) ^ 2 else (1 / 2) * (1 - t) ^ 2 := by
    rw [BSpline.basis_succ_apply, b0 1 (e + 1) (Or.inl le_rfl), hb1L]
    by_cases he0 : e = 0
    · subst he0; rw [(cs 2 4 0 1 (by omega) (by omega) (by omega) _).2]; simp [t]; ring
    · rw [(cs (e + 2) (e + 4) (e - 1) (e + 1) (by omega) (by omega) (by omega) _).2,
        Nat.cast_sub (by omega : 1 ≤ e)]; push_cast; simp [he0, t]; ring
  have hb2_2 : BSpline.basis (uniformOpenKnot N 3) 2 (e + 2) x =
      if e = 0 then 2 * t - (3 / 2) * t ^ 2 else (1 / 2) + t - t ^ 2 := by
    rw [BSpline.basis_succ_apply, hb1L, hb1R,
      (cs (e + 3) (e + 5) e (e + 2) (by omega) (by omega) (by omega) _).2]
    by_cases he0 : e = 0
    · subst he0; rw [(cs 2 4 0 1 (by omega) (by omega) (by omega) _).1]; push_cast; simp [t]; ring
    · rw [(cs (e + 2) (e + 4) (e - 1) (e + 1) (by omega) (by omega) (by omega) _).1,
        Nat.cast_sub (by omega : 1 ≤ e)]; push_cast; simp [he0, t]; ring
  have hb2_3 : BSpline.basis (uniformOpenKnot N 3) 2 (e + 3) x = (1 / 2) * t ^ 2 := by
    rw [BSpline.basis_succ_apply, hb1R, b0 1 (e + 4) (Or.inr le_rfl),
      (cs (e + 3) (e + 5) e (e + 2) (by omega) (by omega) (by omega) _).1]; push_cast; simp [t]
    ring
  rw [igaDirichletBasis1D_apply, show N + 3 - 1 = N + 2 by omega,
    BSpline.clampedBasis_eq_basis_of_lt _ 3 (N + 2) _ hx_top]
  by_cases hact : e ≤ j.1 + 1 ∧ j.1 ≤ e + 2
  · rcases (by omega : j.1 + 1 = e ∨ j.1 = e ∨ j.1 = e + 1 ∨ j.1 = e + 2) with hI | hI | hI | hI
    · rw [hI, show j.1 = e - 1 by omega, BSpline.basis_succ_apply, b0 2 e (Or.inl le_rfl), hb2_1]
      rcases eq_or_ne e 1 with rfl | he1
      · rw [(cs 2 5 0 2 (by omega) (by omega) (by omega) _).2]; simp [elemCoeff, cval, t]; ring
      · have hc0 : elemCoeff e (e - 1) = intCoeff 0 := by
          rcases e with _ | _ | e'
          · omega
          · contradiction
          · change intCoeff (((e' + 1 : ℕ) : ℤ) + 1 - (e' + 2 : ℕ)) = intCoeff 0; congr 1; omega
        rw [(cs (e + 1) (e + 4) (e - 2) (e + 1) (by omega) (by omega) (by omega) _).2,
          Nat.cast_sub (by omega : 2 ≤ e), hc0]
        simp [intCoeff, cval, show e ≠ 0 by omega, t]; ring
    · rw [hI, BSpline.basis_succ_apply, hb2_1, hb2_2]
      rcases eq_or_ne e 0 with rfl | he0
      · rw [(cs 1 4 0 1 (by omega) (by omega) (by omega) _).1,
          (cs 2 5 0 2 (by omega) (by omega) (by omega) _).2]; simp [elemCoeff, cval, t]; ring
      · rcases eq_or_ne e 1 with rfl | he1
        · rw [(cs 2 5 0 2 (by omega) (by omega) (by omega) _).1,
            (cs 3 6 0 3 (by omega) (by omega) (by omega) _).2]; simp [elemCoeff, cval, t]; ring
        · have hc1 : elemCoeff e e = intCoeff 1 := by
            rcases e with _ | _ | e'
            · contradiction
            · contradiction
            · change intCoeff (((e' + 2 : ℕ) : ℤ) + 1 - (e' + 2 : ℕ)) = intCoeff 1; congr 1; omega
          rw [(cs (e + 1) (e + 4) (e - 2) (e + 1) (by omega) (by omega) (by omega) _).1,
            (cs (e + 2) (e + 5) (e - 1) (e + 2) (by omega) (by omega) (by omega) _).2,
            Nat.cast_sub (by omega : 2 ≤ e), Nat.cast_sub (by omega : 1 ≤ e), hc1]
          simp [intCoeff, cval, he0, t]; ring
    · rw [hI, BSpline.basis_succ_apply, hb2_2, hb2_3]
      rcases eq_or_ne e 0 with rfl | he0
      · rw [(cs 2 5 0 2 (by omega) (by omega) (by omega) _).1,
          (cs 3 6 0 3 (by omega) (by omega) (by omega) _).2]; simp [elemCoeff, cval, t]; ring
      · have hc2 : elemCoeff e (e + 1) = intCoeff 2 := by
          rcases e with _ | _ | e'
          · contradiction
          · norm_num [elemCoeff, intCoeff]
          · change intCoeff (((e' + 3 : ℕ) : ℤ) + 1 - (e' + 2 : ℕ)) = intCoeff 2; congr 1; omega
        rw [(cs (e + 2) (e + 5) (e - 1) (e + 2) (by omega) (by omega) (by omega) _).1,
          (cs (e + 3) (e + 6) e (e + 3) (by omega) (by omega) (by omega) _).2,
          Nat.cast_sub (by omega : 1 ≤ e), hc2]
        simp [intCoeff, cval, he0, t]; ring
    · have hc3 : elemCoeff e (e + 2) = intCoeff 3 := by
        rcases e with _ | _ | e'
        · norm_num [elemCoeff, intCoeff]
        · norm_num [elemCoeff, intCoeff]
        · change intCoeff (((e' + 4 : ℕ) : ℤ) + 1 - (e' + 2 : ℕ)) = intCoeff 3; congr 1; omega
      rw [hI, BSpline.basis_succ_apply, hb2_3, b0 2 (e + 4) (Or.inr le_rfl),
        (cs (e + 3) (e + 6) e (e + 3) (by omega) (by omega) (by omega) _).1, hc3]
      simp [intCoeff, cval, t]; ring
  · rw [b0 3 (j.1 + 1) (by omega)]
    have hc0 : elemCoeff e j.1 = mkC 0 0 0 0 := by
      rcases e with _ | _ | e'
      · by_cases hj3 : j.1 = 3
        · rw [hj3]; rfl
        · exact elemCoeff_zero (by omega) (Or.inl rfl)
      · exact elemCoeff_zero (by omega) (Or.inr rfl)
      · exact intCoeff_zero (by omega)
    simp [hc0, cval]

/-- Exact elementwise cubic polynomial formulas for `igaDirichletBasis1D N 3` on `[0, 1 / N)`
($N \ge 3$). -/
theorem igaDirichletBasis1D_cubic_left_elem {N : ℕ} (hN : 3 ≤ N) (j : Fin (N + 3 - 2))
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) (1 / (N : ℝ))) :
    igaDirichletBasis1D N 3 j x =
      let t := (N : ℝ) * x
      if j.1 = 0 then 3 * t - (9 / 2) * t ^ 2 + (7 / 4) * t ^ 3
      else if j.1 = 1 then (3 / 2) * t ^ 2 - (11 / 12) * t ^ 3
      else if j.1 = 2 then (1 / 6) * t ^ 3 else 0 := by
  rw [basis1D_cubic_left_Ico hN (by omega : 0 + 2 < N) j (by simpa using hx)]
  rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ 4 ≤ j.1) with h | h | h | h | h
  · simp [h, elemCoeff, cval]; ring
  · simp [h, elemCoeff, cval]; ring
  · simp [h, elemCoeff, cval]
  · simp [h, elemCoeff, cval]
  · rw [elemCoeff_zero h (Or.inl rfl)]
    simp [cval, show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega, show j.1 ≠ 2 by omega]

/-- Exact elementwise cubic polynomial formulas for `igaDirichletBasis1D N 3` on interior intervals
`[e / N, (e + 1) / N)` ($2 \le e$, $e + 2 < N$). -/
theorem igaDirichletBasis1D_cubic_interior_elem {N e : ℕ} (he2 : 2 ≤ e) (heN : e + 2 < N)
    (j : Fin (N + 3 - 2)) {x : ℝ}
    (hx : x ∈ Set.Ico ((e : ℝ) / (N : ℝ)) (((e + 1 : ℕ) : ℝ) / (N : ℝ))) :
    igaDirichletBasis1D N 3 j x =
      let t := (N : ℝ) * x - (e : ℝ)
      if j.1 + 1 = e then (1 / 6) * (1 - t) ^ 3
      else if j.1 = e then (2 / 3) - t ^ 2 + (1 / 2) * t ^ 3
      else if j.1 = e + 1 then (1 / 6) + (1 / 2) * t + (1 / 2) * t ^ 2 - (1 / 2) * t ^ 3
      else if j.1 = e + 2 then (1 / 6) * t ^ 3 else 0 := by
  rw [basis1D_cubic_left_Ico (by omega) heN j hx]
  have hec : elemCoeff e j.1 = intCoeff ((j.1 : ℤ) + 1 - e) := by
    rcases e with _ | _ | _ <;> first | omega | rfl
  rw [hec]; dsimp [cval]
  rcases (by omega : j.1 + 1 = e ∨ j.1 = e ∨ j.1 = e + 1 ∨ j.1 = e + 2 ∨
      ((j.1 : ℤ) + 1 - e < 0 ∨ 3 < (j.1 : ℤ) + 1 - e)) with h | h | h | h | h
  · rw [ite_eq_left h, show (j.1 : ℤ) + 1 - e = 0 by omega]; norm_num [intCoeff]; ring
  · rw [ite_eq_right (by omega), ite_eq_left h, show (j.1 : ℤ) + 1 - e = 1 by omega]
    norm_num [intCoeff]; ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h,
      show (j.1 : ℤ) + 1 - e = 2 by omega]; norm_num [intCoeff]; ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h,
      show (j.1 : ℤ) + 1 - e = 3 by omega]; norm_num [intCoeff]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), intCoeff_zero h]; simp

/-! ### 2. Boundary Second Derivatives, Infinite-Penalty Constraint, and Mass Discrepancy -/

private lemma hasDerivAt_cval (c : CPoly) (a b x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ cval c (a * y - b)) (a * cval (cdrv c) (a * x - b)) x := by
  have hc : HasDerivAt (fun y : ℝ ↦ a * y - b) a x := by
    simpa using ((hasDerivAt_id' x).const_mul a).sub_const b
  change HasDerivAt (fun y ↦ c 0 + c 1 * (a * y - b) + c 2 * (a * y - b) ^ 2 +
    c 3 * (a * y - b) ^ 3) _ x
  convert (((hasDerivAt_const x (c 0)).add (hc.const_mul (c 1))).add
    ((hc.pow 2).const_mul (c 2))).add ((hc.pow 3).const_mul (c 3)) using 1
  simp [cval, cdrv]; ring

private lemma iterDeriv2_cval {N : ℕ} (U : Fin (N + 3 - 2) → ℝ) {s : Set ℝ} {x : ℝ}
    (hs : s ∈ nhdsWithin x (Set.Icc (0 : ℝ) 1)) (hx : x ∈ Set.Icc (0 : ℝ) 1) (c : CPoly)
    (a b : ℝ) (hEq : ∀ y ∈ s, basisExpansion (igaDirichletBasis1D N 3) U y = cval c (a * y - b)) :
    iteratedDerivWithin 2 (basisExpansion (igaDirichletBasis1D N 3) U) (Set.Icc 0 1) x =
      a ^ 2 * (2 * c 2 + 6 * c 3 * (a * x - b)) := by
  have hEv : basisExpansion (igaDirichletBasis1D N 3) U =ᶠ[nhdsWithin x (Set.Icc 0 1)]
      fun y ↦ cval c (a * y - b) := Filter.eventually_of_mem hs hEq
  have hcont : ContDiff ℝ 2 (fun y : ℝ ↦ cval c (a * y - b)) := by
    change ContDiff ℝ 2 fun y ↦ c 0 + c 1 * (a * y - b) + c 2 * (a * y - b) ^ 2 +
      c 3 * (a * y - b) ^ 3; fun_prop
  have hd2 : HasDerivAt (deriv (fun y ↦ cval c (a * y - b)))
      (a ^ 2 * (2 * c 2 + 6 * c 3 * (a * x - b))) x := by
    rw [funext fun y ↦ (hasDerivAt_cval c a b y).deriv]
    convert (hasDerivAt_cval (cdrv c) a b x).const_mul a using 1; simp [cval, cdrv]; ring
  rw [hEv.iteratedDerivWithin_eq (hEv.eq_of_nhdsWithin hx),
    iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one hcont.contDiffAt hx,
    iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv]

private lemma basisExpansion_cubic_left_Ico {N : ℕ} (hN : 3 ≤ N) (U : Fin (N + 3 - 2) → ℝ)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) (1 / N)) :
    basisExpansion (igaDirichletBasis1D N 3) U x =
      cval ![0, 3 * U ⟨0, by omega⟩, (-9 / 2) * U ⟨0, by omega⟩ + (3 / 2) * U ⟨1, by omega⟩,
        (7 / 4) * U ⟨0, by omega⟩ - (11 / 12) * U ⟨1, by omega⟩ + (1 / 6) * U ⟨2, by omega⟩]
        ((N : ℝ) * x) := by
  rw [basisExpansion_apply, ← Finset.sum_subset (Finset.subset_univ
      ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (N + 3 - 2)))) fun j _ hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hj
    rw [igaDirichletBasis1D_cubic_left_elem hN j hx]; simp [hj.1, hj.2.1, hj.2.2],
    Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_singleton]
  simp only [igaDirichletBasis1D_cubic_left_elem hN _ hx, ite_true, show (1 : ℕ) ≠ 0 by omega,
    show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false]; simp [cval]; ring

private lemma basisExpansion_single {n : ℕ} (Φ : Fin n → ℝ → ℝ) (j : Fin n) :
    basisExpansion Φ (Pi.single j 1) = Φ j := by ext x; simp [basisExpansion_apply, Pi.single_apply]

/-- Second derivative at $x = 0$ of any $C^2$ cubic Dirichlet spline expansion ($N \ge 3$). -/
theorem iteratedDerivWithin_two_basisExpansion_cubic_zero {N : ℕ} (hN : 3 ≤ N)
    (U : Fin (N + 3 - 2) → ℝ) :
    iteratedDerivWithin 2 (basisExpansion (igaDirichletBasis1D N 3) U) (Set.Icc 0 1) 0 =
      -3 * (N : ℝ) ^ 2 * (3 * U ⟨0, by omega⟩ - U ⟨1, by omega⟩) := by
  have hmem : Set.Ico (0 : ℝ) (1 / (N : ℝ)) ∈ nhdsWithin (0 : ℝ) (Set.Icc 0 1) :=
    (nhdsWithin_Icc_eq_nhdsGE (zero_lt_one : (0 : ℝ) < 1)).symm ▸ Ico_mem_nhdsGE (by positivity)
  rw [iterDeriv2_cval U hmem ⟨le_rfl, zero_le_one⟩ _ (N : ℝ) 0
    fun y hy ↦ by rw [sub_zero]; exact basisExpansion_cubic_left_Ico hN U hy]; simp; ring

/-- Second derivative at $x = 1$ of any $C^2$ cubic Dirichlet spline expansion ($N \ge 3$). -/
theorem iteratedDerivWithin_two_basisExpansion_cubic_one {N : ℕ} (hN : 3 ≤ N)
    (U : Fin (N + 3 - 2) → ℝ) :
    iteratedDerivWithin 2 (basisExpansion (igaDirichletBasis1D N 3) U) (Set.Icc 0 1) 1 =
      -3 * (N : ℝ) ^ 2 * (3 * U ⟨N, by omega⟩ - U ⟨N - 1, by omega⟩) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmem : Set.Ioc (((N - 1 : ℕ) : ℝ) / N) 1 ∈ nhdsWithin (1 : ℝ) (Set.Icc 0 1) :=
    (nhdsWithin_Icc_eq_nhdsLE (zero_lt_one : (0 : ℝ) < 1)).symm ▸
      Ioc_mem_nhdsLE ((div_lt_one hN0).mpr (by exact_mod_cast (by omega : N - 1 < N)))
  let V : Fin (N + 3 - 2) → ℝ := fun j ↦ U (Fin.rev j)
  have hV0 : V ⟨0, by omega⟩ = U ⟨N, by omega⟩ := congr_arg U (Fin.ext (by simp))
  have hV1 : V ⟨1, by omega⟩ = U ⟨N - 1, by omega⟩ := congr_arg U (Fin.ext (by simp))
  rw [iterDeriv2_cval U hmem ⟨zero_le_one, le_rfl⟩ ![0, 3 * U ⟨N, by omega⟩,
      (-9 / 2) * U ⟨N, by omega⟩ + (3 / 2) * U ⟨N - 1, by omega⟩,
      (7 / 4) * U ⟨N, by omega⟩ - (11 / 12) * U ⟨N - 1, by omega⟩ + (1 / 6) * V ⟨2, by omega⟩]
      (-(N : ℝ)) (-(N : ℝ)) fun y hy ↦ by
    have hNm : ((N - 1 : ℕ) : ℝ) / N = 1 - 1 / N := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, sub_div, div_self hN0.ne']
    have hEq : basisExpansion (igaDirichletBasis1D N 3) U y =
        basisExpansion (igaDirichletBasis1D N 3) V (1 - y) := by
      rw [basisExpansion_apply, basisExpansion_apply]
      refine (Equiv.sum_comp ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ _).symm.trans
        (Finset.sum_congr rfl fun j _ ↦ ?_); dsimp [V]; congr 1
      rcases eq_or_lt_of_le hy.2 with rfl | hy1
      · rw [sub_self, (igaDirichletBasis1D_endpoints (by omega) (by omega) (Fin.rev j)).2,
          (igaDirichletBasis1D_endpoints (by omega) (by omega) j).1]
      · have h1y : 1 - y < 1 / (N : ℝ) := by linarith [hy.1, hNm]
        have hr := igaDirichletBasis1D_cubic_rev (by omega) (by omega) j (show 1 - y ∈ Set.Ioo
            (((0 : ℕ) : ℝ) / N) (((0 + 1 : ℕ) : ℝ) / N) by
          simpa using ⟨hy1, by simpa [one_div] using h1y⟩)
        rwa [sub_sub_cancel] at hr
    rw [hEq, basisExpansion_cubic_left_Ico hN V ⟨sub_nonneg.mpr hy.2, by linarith [hy.1, hNm]⟩,
      hV0, hV1]; congr 1; ring]; simp; ring

/-- Exact second derivatives at $x = 0$ of the homogeneous-Dirichlet $C^2$ cubic B-splines
($N \ge 3$). -/
theorem iteratedDerivWithin_two_igaDirichletBasis1D_zero {N : ℕ} (hN : 3 ≤ N)
    (j : Fin (N + 3 - 2)) :
    iteratedDerivWithin 2 (igaDirichletBasis1D N 3 j) (Set.Icc 0 1) 0 =
      if j.1 = 0 then -9 * (N : ℝ) ^ 2 else if j.1 = 1 then 3 * (N : ℝ) ^ 2 else 0 := by
  rw [← basisExpansion_single (igaDirichletBasis1D N 3) j,
    iteratedDerivWithin_two_basisExpansion_cubic_zero hN]
  simp only [Pi.single_apply, Fin.ext_iff]; split_ifs <;> first | omega | ring

/-- Exact second derivatives at $x = 1$ of the homogeneous-Dirichlet $C^2$ cubic B-splines
($N \ge 3$). -/
theorem iteratedDerivWithin_two_igaDirichletBasis1D_one {N : ℕ} (hN : 3 ≤ N)
    (j : Fin (N + 3 - 2)) :
    iteratedDerivWithin 2 (igaDirichletBasis1D N 3 j) (Set.Icc 0 1) 1 =
      if j.1 = N then -9 * (N : ℝ) ^ 2 else if j.1 + 1 = N then 3 * (N : ℝ) ^ 2 else 0 := by
  rw [← basisExpansion_single (igaDirichletBasis1D N 3) j,
    iteratedDerivWithin_two_basisExpansion_cubic_one hN]
  simp only [Pi.single_apply, Fin.ext_iff]; split_ifs <;> first | omega | ring

/-- Infinite-penalty constraint equivalence: $s^{(2)}(u_h, u_h) = 0$ iff $3 U_0 - U_1 = 0$ and
$3 U_N - U_{N-1} = 0$ ($N \ge 3$). -/
theorem boundaryDerivForm_two_basisExpansion_cubic_eq_zero_iff {N : ℕ} (hN : 3 ≤ N)
    (U : Fin (N + 3 - 2) → ℝ) :
    boundaryDerivForm 2 (basisExpansion (igaDirichletBasis1D N 3) U)
        (basisExpansion (igaDirichletBasis1D N 3) U) = 0 ↔
      3 * U ⟨0, by omega⟩ - U ⟨1, by omega⟩ = 0 ∧
        3 * U ⟨N, by omega⟩ - U ⟨N - 1, by omega⟩ = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [boundaryDerivForm_def, iteratedDerivWithin_two_basisExpansion_cubic_zero hN U,
    iteratedDerivWithin_two_basisExpansion_cubic_one hN U, ← sq, ← sq,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨(mul_eq_zero.mp h0).resolve_left (by positivity : -3 * (N : ℝ) ^ 2 ≠ 0),
    (mul_eq_zero.mp h1).resolve_left (by positivity : -3 * (N : ℝ) ^ 2 ≠ 0)⟩,
    fun ⟨h0, h1⟩ ↦ by rw [h0, h1]; simp⟩

/-- Modified Dirichlet mass counterexample at $N = 3, p = 3, \eta_{b, 1} = 1$: entry `(0, 0)` of
`dcIgaDirichletM1D 3 3 (fun _ ↦ 1)` strictly exceeds `igaDirichletMass1D 3 3`. -/
theorem dcIgaDirichletM1D_ne_igaDirichletMass1D_three :
    dcIgaDirichletM1D 3 3 (fun _ ↦ 1) ≠ igaDirichletMass1D 3 3 := by
  intro hEq; have h00 := congr_fun (congr_fun hEq ⟨0, by omega⟩) ⟨0, by omega⟩
  rw [dcIgaDirichletM1D_def, igaDirichletMass1D_def, galerkinMatrix_apply, galerkinMatrix_apply,
    dirichletPenalizedB_def, show dirichletPenaltyOrder 3 = 1 by rw [dirichletPenaltyOrder_def],
    show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, boundaryDerivForm_def,
    iteratedDerivWithin_two_igaDirichletBasis1D_zero (N := 3) le_rfl ⟨0, by omega⟩,
    iteratedDerivWithin_two_igaDirichletBasis1D_one (N := 3) le_rfl ⟨0, by omega⟩] at h00
  norm_num at h00

/-! ### 3. Exact Galerkin Integration of Cubic Dirichlet Stiffness and Mass Matrices -/

private noncomputable def revC (c : CPoly) : CPoly :=
  mkC (c 0 + c 1 + c 2 + c 3) (-(c 1 + 2 * c 2 + 3 * c 3)) (c 2 + 3 * c 3) (-c 3)
private noncomputable def cmassPair (c d : CPoly) : ℝ :=
  c 0 * d 0 + (c 0 * d 1 + c 1 * d 0) / 2 + (c 0 * d 2 + c 1 * d 1 + c 2 * d 0) / 3 +
    (c 0 * d 3 + c 1 * d 2 + c 2 * d 1 + c 3 * d 0) / 4 +
    (c 1 * d 3 + c 2 * d 2 + c 3 * d 1) / 5 + (c 2 * d 3 + c 3 * d 2) / 6 +
    c 3 * d 3 / 7
private noncomputable def cstiffPair (c d : CPoly) : ℝ := cmassPair (cdrv c) (cdrv d)

private lemma basis_and_deriv_Ioo {N e : ℕ} (hN : 4 ≤ N) (he : e < N) (j : Fin (N + 3 - 2))
    {x : ℝ} (hx : x ∈ Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N)) :
    let c := if e + 2 < N then elemCoeff e j.1 else revC (elemCoeff (N - 1 - e) (N - j.1))
    igaDirichletBasis1D N 3 j x = cval c ((N : ℝ) * x - e) ∧
      derivWithin (igaDirichletBasis1D N 3 j) (Set.Icc 0 1) x =
        (N : ℝ) * cval (cdrv c) ((N : ℝ) * x - e) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let c := if e + 2 < N then elemCoeff e j.1 else revC (elemCoeff (N - 1 - e) (N - j.1))
  have hEq : ∀ y ∈ Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N),
      igaDirichletBasis1D N 3 j y = cval c ((N : ℝ) * y - e) := fun y hy ↦ by
    by_cases hlt : e + 2 < N
    · simpa [c, hlt] using basis1D_cubic_left_Ico (by omega) hlt j ⟨hy.1.le, hy.2⟩
    · have h1y : 1 - y ∈ Set.Ioo (((N - 1 - e : ℕ) : ℝ) / N)
          ((((N - 1 - e + 1 : ℕ) : ℝ) / N)) := by
        rw [Nat.cast_sub (by omega : e ≤ N - 1), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
          show N - 1 - e + 1 = N - e by omega, Nat.cast_sub (by omega : e ≤ N)]
        exact ⟨by rw [sub_div, sub_div, div_self hN0.ne']; linarith [hy.2,
            show ((e + 1 : ℕ) : ℝ) / N = (e : ℝ) / N + 1 / N by push_cast; ring],
          by rw [sub_div, div_self hN0.ne']; linarith [hy.1]⟩
      have hrev := igaDirichletBasis1D_cubic_rev (by omega) (by omega : N - 1 - e < N)
        (Fin.rev j) h1y
      rw [Fin.rev_rev, sub_sub_cancel] at hrev
      rw [hrev, basis1D_cubic_left_Ico (by omega) (by omega : (N - 1 - e) + 2 < N)
        (Fin.rev j) ⟨h1y.1.le, h1y.2⟩]
      have hcrev (u : CPoly) (t : ℝ) : cval (revC u) t = cval u (1 - t) := by
        simp [cval, revC]; ring
      simp only [c, hlt, ite_false, hcrev, show (Fin.rev j).1 = N - j.1 by simp [Fin.val_rev]]
      congr 1; rw [Nat.cast_sub (by omega : e ≤ N - 1), Nat.cast_sub (by omega : 1 ≤ N),
        Nat.cast_one]; ring
  have hsub : Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun y hy ↦ ⟨(div_nonneg (Nat.cast_nonneg e) hN0.le).trans hy.1.le,
      hy.2.le.trans ((div_le_one hN0).mpr (by exact_mod_cast (by omega : e + 1 ≤ N)))⟩
  have hEv : igaDirichletBasis1D N 3 j =ᶠ[nhds x] fun y ↦ cval c ((N : ℝ) * y - e) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hEq
  refine ⟨hEq x hx, ?_⟩; rw [hEv.derivWithin_eq_of_nhds]
  exact (hasDerivAt_cval c N e x).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc_zero_one x (hsub hx))

private lemma elem_pair_eq_aux {N e : ℕ} (hN : 1 ≤ N) (f : ℝ → ℝ) (s : ℝ) (a b : CPoly)
    (hEq : Set.EqOn (fun x ↦ s * (cval a ((N : ℝ) * x - e) * cval b ((N : ℝ) * x - e))) f
      (Set.Ioo ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N))) :
    IntervalIntegrable f MeasureTheory.volume ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N) ∧
      ∫ x in ((e : ℝ) / N)..(((e + 1 : ℕ) : ℝ) / N), f x = (s / N) * cmassPair a b := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hle : (e : ℝ) / N ≤ ((e + 1 : ℕ) : ℝ) / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ e) (Nat.cast_nonneg N)
  have hc0 : Continuous (fun x : ℝ ↦ cval a ((N : ℝ) * x - e) * cval b ((N : ℝ) * x - e)) := by
    dsimp [cval]; fun_prop
  have hF (x : ℝ) : HasDerivAt (fun x ↦ (1 / (N : ℝ)) *
      (a 0 * b 0 * ((N : ℝ) * x - e) +
        (a 0 * b 1 + a 1 * b 0) / 2 * ((N : ℝ) * x - e) ^ 2 +
        (a 0 * b 2 + a 1 * b 1 + a 2 * b 0) / 3 * ((N : ℝ) * x - e) ^ 3 +
        (a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0) / 4 * ((N : ℝ) * x - e) ^ 4 +
        (a 1 * b 3 + a 2 * b 2 + a 3 * b 1) / 5 * ((N : ℝ) * x - e) ^ 5 +
        (a 2 * b 3 + a 3 * b 2) / 6 * ((N : ℝ) * x - e) ^ 6 +
        a 3 * b 3 / 7 * ((N : ℝ) * x - e) ^ 7))
      (cval a ((N : ℝ) * x - e) * cval b ((N : ℝ) * x - e)) x := by
    have ht : HasDerivAt (fun y : ℝ ↦ (N : ℝ) * y - e) N x := by
      simpa using ((hasDerivAt_id' x).const_mul (N : ℝ)).sub_const (e : ℝ)
    convert ((((((ht.const_mul _).add ((ht.pow 2).const_mul _)).add
      ((ht.pow 3).const_mul _)).add ((ht.pow 4).const_mul _)).add
      ((ht.pow 5).const_mul _)).add ((ht.pow 6).const_mul _)).add
      ((ht.pow 7).const_mul _) |>.const_mul (1 / (N : ℝ)) using 1
    dsimp [cval]; field_simp [hN0]; ring
  have hint : ∫ x in ((e : ℝ) / N)..(((e + 1 : ℕ) : ℝ) / N),
      cval a ((N : ℝ) * x - e) * cval b ((N : ℝ) * x - e) = (1 / (N : ℝ)) * cmassPair a b := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hF x) (hc0.intervalIntegrable _ _)]
    dsimp [cmassPair]; rw [show (N : ℝ) * (((e + 1 : ℕ) : ℝ) / N) - e = 1 by
      push_cast; field_simp [hN0]; ring,
      show (N : ℝ) * ((e : ℝ) / N) - e = 0 by field_simp [hN0]; ring]; ring
  rw [← Set.uIoo_of_le hle] at hEq
  refine ⟨((continuous_const.mul hc0).intervalIntegrable _ _).congr_uIoo hEq, ?_⟩
  rw [← intervalIntegral.integral_congr_uIoo hEq, intervalIntegral.integral_const_mul, hint]; ring

private lemma cubic_elem_pair_integrals {N e : ℕ} (hN : 4 ≤ N) (he : e < N)
    (i k : Fin (N + 1)) :
    let ci := if e + 2 < N then elemCoeff e i.1 else revC (elemCoeff (N - 1 - e) (N - i.1))
    let ck := if e + 2 < N then elemCoeff e k.1 else revC (elemCoeff (N - 1 - e) (N - k.1))
    (IntervalIntegrable (fun x ↦ derivWithin (igaDirichletBasis1D N 3
          (Fin.cast (by omega : N + 1 = N + 3 - 2) i)) (Set.Icc 0 1) x *
        derivWithin (igaDirichletBasis1D N 3 (Fin.cast (by omega : N + 1 = N + 3 - 2) k))
          (Set.Icc 0 1) x) MeasureTheory.volume ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N) ∧
      ∫ x in ((e : ℝ) / N)..(((e + 1 : ℕ) : ℝ) / N),
          derivWithin (igaDirichletBasis1D N 3 (Fin.cast (by omega : N + 1 = N + 3 - 2) i))
              (Set.Icc 0 1) x *
            derivWithin (igaDirichletBasis1D N 3 (Fin.cast (by omega : N + 1 = N + 3 - 2) k))
              (Set.Icc 0 1) x = (N : ℝ) * cstiffPair ci ck) ∧
    (IntervalIntegrable (fun x ↦ igaDirichletBasis1D N 3
          (Fin.cast (by omega : N + 1 = N + 3 - 2) i) x *
        igaDirichletBasis1D N 3 (Fin.cast (by omega : N + 1 = N + 3 - 2) k) x)
        MeasureTheory.volume ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N) ∧
      ∫ x in ((e : ℝ) / N)..(((e + 1 : ℕ) : ℝ) / N),
          igaDirichletBasis1D N 3 (Fin.cast (by omega : N + 1 = N + 3 - 2) i) x *
            igaDirichletBasis1D N 3 (Fin.cast (by omega : N + 1 = N + 3 - 2) k) x =
        (1 / (N : ℝ)) * cmassPair ci ck) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let i' : Fin (N + 3 - 2) := ⟨i.1, by omega⟩; let k' : Fin (N + 3 - 2) := ⟨k.1, by omega⟩
  let ci := if e + 2 < N then elemCoeff e i.1 else revC (elemCoeff (N - 1 - e) (N - i.1))
  let ck := if e + 2 < N then elemCoeff e k.1 else revC (elemCoeff (N - 1 - e) (N - k.1))
  have hi' : Fin.cast (by omega : N + 1 = N + 3 - 2) i = i' := Fin.ext rfl
  have hk' : Fin.cast (by omega : N + 1 = N + 3 - 2) k = k' := Fin.ext rfl
  have hD := elem_pair_eq_aux (N := N) (e := e) (by omega : 1 ≤ N)
    (fun x ↦ derivWithin (igaDirichletBasis1D N 3 (Fin.cast (by omega : N + 1 = N + 3 - 2) i))
        (Set.Icc 0 1) x *
      derivWithin (igaDirichletBasis1D N 3 (Fin.cast (by omega : N + 1 = N + 3 - 2) k))
        (Set.Icc 0 1) x) ((N : ℝ) * N) (cdrv ci) (cdrv ck)
    fun x hx ↦ by dsimp only; rw [hi', hk', (basis_and_deriv_Ioo hN he i' hx).2,
      (basis_and_deriv_Ioo hN he k' hx).2]; dsimp [i', k', ci, ck]; ring
  have hM := elem_pair_eq_aux (N := N) (e := e) (by omega : 1 ≤ N)
    (fun x ↦ igaDirichletBasis1D N 3 (Fin.cast (by omega : N + 1 = N + 3 - 2) i) x *
      igaDirichletBasis1D N 3 (Fin.cast (by omega : N + 1 = N + 3 - 2) k) x) 1 ci ck
    fun x hx ↦ by dsimp only; rw [hi', hk', (basis_and_deriv_Ioo hN he i' hx).1,
      (basis_and_deriv_Ioo hN he k' hx).1]; dsimp [i', k', ci, ck]; exact one_mul _
  rw [show ((N : ℝ) * N) / N = N by field_simp [hN0]] at hD
  exact ⟨hD, hM⟩

private lemma rev_intCoeff (r : ℤ) : revC (intCoeff r) = intCoeff (3 - r) := by
  rcases r with (n | n)
  · rcases n with _ | _ | _ | _ | n
    · ext i; fin_cases i <;> norm_num [intCoeff, revC, mkC]
    · ext i; fin_cases i <;> norm_num [intCoeff, revC, mkC]
    · ext i; fin_cases i <;> norm_num [intCoeff, revC, mkC]
    · ext i; fin_cases i <;> norm_num [intCoeff, revC, mkC]
    · rw [intCoeff_zero (Or.inr (by change 3 < ((n + 4 : ℕ) : ℤ); omega)),
        intCoeff_zero (Or.inl (by change 3 - ((n + 4 : ℕ) : ℤ) < 0; omega))]
      ext i; fin_cases i <;> norm_num [revC, mkC]
  · rw [intCoeff_zero (Or.inl (Int.negSucc_lt_zero n)),
      intCoeff_zero (Or.inr (by omega))]
    ext i; fin_cases i <;> norm_num [revC, mkC]

private lemma cubic_elem_assembly {N : ℕ} (hN : 4 ≤ N)
    (F : CPoly → CPoly → ℝ) (corr : ℕ → ℕ → ℝ) (sten : ℕ → ℝ) (scale : ℝ)
    (hF0 : (∀ c, F (mkC 0 0 0 0) c = 0) ∧ (∀ c, F c (mkC 0 0 0 0) = 0))
    (hsym : ∀ a b, F (revC a) (revC b) = F a b)
    (hbase : ∀ p q : ℕ, p < 4 → q < 4 →
      (F (elemCoeff 0 p) (elemCoeff 0 q) + F (elemCoeff 1 p) (elemCoeff 1 q)) -
        (F (intCoeff ((p : ℤ) + 3)) (intCoeff ((q : ℤ) + 3)) +
          F (intCoeff ((p : ℤ) + 2)) (intCoeff ((q : ℤ) + 2)) +
          F (intCoeff ((p : ℤ) + 1)) (intCoeff ((q : ℤ) + 1)) +
          F (intCoeff (p : ℤ)) (intCoeff (q : ℤ))) = corr p q)
    (hc0 : ∀ p q : ℕ, 4 ≤ p ∨ 4 ≤ q → corr p q = 0)
    (hsten : ∀ d : ℤ, scale * (∑ a : Fin 4, ∑ b : Fin 4,
      if d = (b.1 : ℤ) - (a.1 : ℤ) then F (intCoeff a.1) (intCoeff b.1) else 0) =
        if d.natAbs ≤ 3 then sten d.natAbs else 0)
    (i k : Fin (N + 1)) :
    (∑ e ∈ Finset.range N, scale *
      F (if e + 2 < N then elemCoeff e i.1 else revC (elemCoeff (N - 1 - e) (N - i.1)))
        (if e + 2 < N then elemCoeff e k.1 else revC (elemCoeff (N - 1 - e) (N - k.1)))) =
      (if ((k : ℤ) - (i : ℤ)).natAbs ≤ 3 then sten ((k : ℤ) - (i : ℤ)).natAbs else 0) +
        scale * (corr i.1 k.1 + corr (N - i.1) (N - k.1)) := by
  have hcorr (p q : ℕ) : (F (elemCoeff 0 p) (elemCoeff 0 q) + F (elemCoeff 1 p) (elemCoeff 1 q)) -
      (F (intCoeff ((p : ℤ) + 3)) (intCoeff ((q : ℤ) + 3)) +
        F (intCoeff ((p : ℤ) + 2)) (intCoeff ((q : ℤ) + 2)) +
        F (intCoeff ((p : ℤ) + 1)) (intCoeff ((q : ℤ) + 1)) +
        F (intCoeff (p : ℤ)) (intCoeff (q : ℤ))) = corr p q := by
    rcases lt_or_ge p 4 with hp | hp <;> rcases lt_or_ge q 4 with hq | hq
    · exact hbase p q hp hq
    · simp [elemCoeff_zero hq (Or.inl rfl), elemCoeff_zero hq (Or.inr rfl),
        intCoeff_zero (Or.inr (by omega : 3 < (q : ℤ) + 3)),
        intCoeff_zero (Or.inr (by omega : 3 < (q : ℤ) + 2)),
        intCoeff_zero (Or.inr (by omega : 3 < (q : ℤ) + 1)),
        intCoeff_zero (Or.inr (by omega : 3 < (q : ℤ))), hF0.2, hc0 _ _ (Or.inr hq)]
    all_goals simp [elemCoeff_zero hp (Or.inl rfl), elemCoeff_zero hp (Or.inr rfl),
      intCoeff_zero (Or.inr (by omega : 3 < (p : ℤ) + 3)),
      intCoeff_zero (Or.inr (by omega : 3 < (p : ℤ) + 2)),
      intCoeff_zero (Or.inr (by omega : 3 < (p : ℤ) + 1)),
      intCoeff_zero (Or.inr (by omega : 3 < (p : ℤ))), hF0.1, hc0 _ _ (Or.inl hp)]
  let g : ℕ → ℝ := fun e ↦
    F (if e + 2 < N then elemCoeff e i.1 else revC (elemCoeff (N - 1 - e) (N - i.1)))
      (if e + 2 < N then elemCoeff e k.1 else revC (elemCoeff (N - 1 - e) (N - k.1)))
  let H : ℤ → ℝ := fun e ↦ F (intCoeff ((i.1 : ℤ) + 1 - e)) (intCoeff ((k.1 : ℤ) + 1 - e))
  have hmid : ∑ e ∈ Finset.Ico 2 (N - 2), g e = ∑ e ∈ Finset.Ico 2 (N - 2), H (e : ℤ) :=
    Finset.sum_congr rfl fun e he ↦ by
      rw [Finset.mem_Ico] at he
      have hc : elemCoeff e i.1 = intCoeff ((i.1 : ℤ) + 1 - e) ∧
          elemCoeff e k.1 = intCoeff ((k.1 : ℤ) + 1 - e) := by
        rcases e with _ | _ | _ <;> first | omega | exact ⟨rfl, rfl⟩
      simp [g, H, show e + 2 < N by omega, hc.1, hc.2]
  have hsp : ∑ e ∈ Finset.range N, g e = (g 0 + g 1) + (g (N - 1) + g (N - 2)) +
      ∑ e ∈ Finset.Ico 2 (N - 2), H (e : ℤ) := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive g (by omega : 0 ≤ 2) (by omega : 2 ≤ N),
      ← Finset.sum_Ico_consecutive g (by omega : 2 ≤ N - 2) (by omega : N - 2 ≤ N),
      show Finset.Ico 0 2 = {0, 1} by decide, Finset.sum_pair (by decide),
      show Finset.Ico (N - 2) N = {N - 2, N - 1} by ext e; simp; omega,
      Finset.sum_pair (by omega), hmid]; ring
  have hRange : ∑ c ∈ Finset.range (N + 4), H ((c : ℤ) - 2) =
      (H (-2) + H (-1) + H 0 + H 1) +
        (H ((N - 2 : ℕ) : ℤ) + H ((N - 1 : ℕ) : ℤ) + H (N : ℤ) + H ((N + 1 : ℕ) : ℤ)) +
        ∑ e ∈ Finset.Ico 2 (N - 2), H (e : ℤ) := by
    let H' : ℕ → ℝ := fun c ↦ H ((c : ℤ) - 2)
    have hl : ∑ c ∈ Finset.Ico 0 4, H' c = H (-2) + H (-1) + H 0 + H 1 := by
      rw [← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]; norm_num [H']
    have hm : ∑ c ∈ Finset.Ico 4 N, H' c = ∑ e ∈ Finset.Ico 2 (N - 2), H (e : ℤ) := by
      have ha := Finset.sum_Ico_add' H' 2 (N - 2) 2
      rw [show 2 + 2 = 4 by rfl, show N - 2 + 2 = N by omega] at ha
      rw [← ha]; exact Finset.sum_congr rfl fun e _ ↦ by dsimp [H']; congr 1; omega
    have hr : ∑ c ∈ Finset.Ico N (N + 4), H' c =
        H ((N - 2 : ℕ) : ℤ) + H ((N - 1 : ℕ) : ℤ) + H (N : ℤ) + H ((N + 1 : ℕ) : ℤ) := by
      have ha := Finset.sum_Ico_add' H' 0 4 N; rw [zero_add, add_comm 4 N] at ha
      rw [← ha, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [H', Nat.cast_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      congr 1 <;> [congr 1 <;> [congr 1; skip]; skip] <;> congr 2 <;> omega
    rw [Finset.range_eq_Ico]; change ∑ c ∈ Finset.Ico 0 (N + 4), H' c = _
    linarith [Finset.sum_Ico_consecutive H' (by omega : 0 ≤ 4) (by omega : 4 ≤ N + 4),
      Finset.sum_Ico_consecutive H' (by omega : 4 ≤ N) (by omega : N ≤ N + 4), hl, hm, hr]
  have hR_int (z : ℤ) : H ((N - 1 : ℕ) - z) =
      F (intCoeff (((N - i.1 : ℕ) : ℤ) + 1 - z)) (intCoeff (((N - k.1 : ℕ) : ℤ) + 1 - z)) := by
    dsimp [H]; rw [← hsym (intCoeff _) (intCoeff _), rev_intCoeff, rev_intCoeff,
      show 3 - ((i.1 : ℤ) + 1 - (((N - 1 : ℕ) : ℤ) - z)) = ((N - i.1 : ℕ) : ℤ) + 1 - z by omega,
      show 3 - ((k.1 : ℤ) + 1 - (((N - 1 : ℕ) : ℤ) - z)) = ((N - k.1 : ℕ) : ℤ) + 1 - z by omega]
  have hsum_range : ∑ c ∈ Finset.range (N + 4), H ((c : ℤ) - 2) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        if ((k : ℤ) - (i : ℤ)) = (b.1 : ℤ) - (a.1 : ℤ) then
          F (intCoeff a.1) (intCoeff b.1) else 0 := by
    have hexp (e : ℤ) : H e = ∑ a : Fin 4, ∑ b : Fin 4,
        if (i.1 : ℤ) + 1 - e = a.1 ∧ (k.1 : ℤ) + 1 - e = b.1 then
          F (intCoeff a.1) (intCoeff b.1) else 0 := by
      by_cases hi : 0 ≤ (i.1 : ℤ) + 1 - e ∧ (i.1 : ℤ) + 1 - e ≤ 3
      · by_cases hk : 0 ≤ (k.1 : ℤ) + 1 - e ∧ (k.1 : ℤ) + 1 - e ≤ 3
        · let a₀ : Fin 4 := ⟨((i.1 : ℤ) + 1 - e).toNat, by omega⟩
          let b₀ : Fin 4 := ⟨((k.1 : ℤ) + 1 - e).toNat, by omega⟩
          rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦
              ite_eq_right fun h ↦ ha (Fin.ext (by dsimp [a₀]; omega))) (by simp),
            Finset.sum_eq_single b₀ (fun b _ hb ↦ ite_eq_right fun h ↦
              hb (Fin.ext (by dsimp [b₀]; omega))) (by simp),
            ite_eq_left ⟨by dsimp [a₀]; omega, by dsimp [b₀]; omega⟩]
          dsimp [H]; rw [show (a₀.1 : ℤ) = (i.1 : ℤ) + 1 - e by dsimp [a₀]; omega,
            show (b₀.1 : ℤ) = (k.1 : ℤ) + 1 - e by dsimp [b₀]; omega]
        · have hk0 : intCoeff ((k.1 : ℤ) + 1 - e) = mkC 0 0 0 0 := intCoeff_zero (by omega)
          rw [show H e = 0 from by dsimp [H]; rw [hk0, hF0.2]]
          exact (Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
            ite_eq_right fun ⟨_, hb⟩ ↦ hk ⟨hb ▸ Nat.cast_nonneg b.1,
              hb ▸ by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩).symm
      · have hi0 : intCoeff ((i.1 : ℤ) + 1 - e) = mkC 0 0 0 0 := intCoeff_zero (by omega)
        rw [show H e = 0 from by dsimp [H]; rw [hi0, hF0.1]]
        exact (Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
          ite_eq_right fun ⟨ha, _⟩ ↦ hi ⟨ha ▸ Nat.cast_nonneg a.1,
            ha ▸ by exact_mod_cast Nat.le_of_lt_succ a.isLt⟩).symm
    simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hd : ((k : ℤ) - (i : ℤ)) = (b.1 : ℤ) - (a.1 : ℤ)
    · rw [ite_eq_left hd, Finset.sum_eq_single (i.1 + 3 - a.1)
        (fun c _ hc ↦ ite_eq_right fun h ↦ hc (by omega))
        (fun hm ↦ (hm (Finset.mem_range.mpr (by omega))).elim), ite_eq_left ⟨by omega, by omega⟩]
    · rw [ite_eq_right hd]; exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun h ↦ hd (by omega)
  have hmain : ∑ e ∈ Finset.range N, g e = corr i.1 k.1 + corr (N - i.1) (N - k.1) +
      ∑ c ∈ Finset.range (N + 4), H ((c : ℤ) - 2) := by
    have hL := hcorr i.1 k.1; have hR := hcorr (N - i.1) (N - k.1)
    have h0L : g 0 = F (elemCoeff 0 i.1) (elemCoeff 0 k.1) := by simp [g, show 0 + 2 < N by omega]
    have h1L : g 1 = F (elemCoeff 1 i.1) (elemCoeff 1 k.1) := by simp [g, show 1 + 2 < N by omega]
    have h0R : g (N - 1) = F (elemCoeff 0 (N - i.1)) (elemCoeff 0 (N - k.1)) := by
      simp [g, show ¬ (N - 1 + 2 < N) by omega, hsym]
    have h1R : g (N - 2) = F (elemCoeff 1 (N - i.1)) (elemCoeff 1 (N - k.1)) := by
      simp [g, show ¬ (N - 2 + 2 < N) by omega, show N - 1 - (N - 2) = 1 by omega, hsym]
    have h1 := hR_int 1; have h0 := hR_int 0; have hm1 := hR_int (-1); have hm2 := hR_int (-2)
    rw [show ((N - 1 : ℕ) : ℤ) - 1 = ((N - 2 : ℕ) : ℤ) by omega] at h1
    rw [show ((N - 1 : ℕ) : ℤ) - (-1) = (N : ℤ) by omega] at hm1
    rw [show ((N - 1 : ℕ) : ℤ) - (-2) = ((N + 1 : ℕ) : ℤ) by omega] at hm2
    simp only [H, sub_zero, sub_neg_eq_add, add_sub_cancel_right, add_assoc, one_add_one_eq_two,
      show (1 : ℤ) + 2 = 3 by norm_num] at h1 h0 hm1 hm2 hRange
    linarith [hsp, hRange, hL, hR, h0L, h1L, h0R, h1R, h1, h0, hm1, hm2]
  rw [← Finset.mul_sum, hmain, hsum_range, mul_add, hsten ((k : ℤ) - (i : ℤ))]; ring

private lemma sum_interval_elem {N : ℕ} (hN : 1 ≤ N) (f : ℝ → ℝ) (g : ℕ → ℝ)
    (hf : ∀ e < N, IntervalIntegrable f MeasureTheory.volume ((e : ℝ) / N) (((e + 1 : ℕ) : ℝ) / N) ∧
      ∫ x in ((e : ℝ) / N)..(((e + 1 : ℕ) : ℝ) / N), f x = g e) :
    ∫ x in (0 : ℝ)..1, f x = ∑ e ∈ Finset.range N, g e := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := f)
    (a := fun e : ℕ ↦ (e : ℝ) / N) fun e he ↦ (hf e he).1
  simp only [Nat.cast_zero, zero_div, div_self hN0] at hsum
  exact hsum.symm.trans (Finset.sum_congr rfl fun e he ↦ (hf e (Finset.mem_range.mp he)).2)

private lemma stencil_sum_eq (F : CPoly → CPoly → ℝ) (sten : ℕ → ℝ) (scale : ℝ) (d : ℤ)
    (h0 : scale * (F (intCoeff 0) (intCoeff 0) + F (intCoeff 1) (intCoeff 1) +
        F (intCoeff 2) (intCoeff 2) + F (intCoeff 3) (intCoeff 3)) = sten 0)
    (h1p : scale * (F (intCoeff 0) (intCoeff 1) + F (intCoeff 1) (intCoeff 2) +
        F (intCoeff 2) (intCoeff 3)) = sten 1)
    (h1m : scale * (F (intCoeff 1) (intCoeff 0) + F (intCoeff 2) (intCoeff 1) +
        F (intCoeff 3) (intCoeff 2)) = sten 1)
    (h2p : scale * (F (intCoeff 0) (intCoeff 2) + F (intCoeff 1) (intCoeff 3)) = sten 2)
    (h2m : scale * (F (intCoeff 2) (intCoeff 0) + F (intCoeff 3) (intCoeff 1)) = sten 2)
    (h3p : scale * F (intCoeff 0) (intCoeff 3) = sten 3)
    (h3m : scale * F (intCoeff 3) (intCoeff 0) = sten 3) :
    scale * (∑ a : Fin 4, ∑ b : Fin 4,
      if d = (b.1 : ℤ) - (a.1 : ℤ) then F (intCoeff a.1) (intCoeff b.1) else 0) =
        if d.natAbs ≤ 3 then sten d.natAbs else 0 := by
  simp only [Fin.sum_univ_four]
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 ∨ d = 3 ∨ d = -3 ∨ 3 < d.natAbs)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hd
  · simpa [show ¬ (0 : ℤ) = 1 by decide, show ¬ (0 : ℤ) = 2 by decide] using h0
  · simpa using h1p
  · simpa using h1m
  · simpa using h2p
  · simpa using h2m
  · simpa using h3p
  · simpa using h3m
  · rw [ite_eq_right (Nat.not_le.mpr hd)]
    simp [show d ≠ 0 by omega, show d ≠ 1 by omega, show d ≠ -1 by omega, show d ≠ 2 by omega,
      show d ≠ -2 by omega, show d ≠ 3 by omega, show d ≠ -3 by omega]

/-- Exact Galerkin integration of the $C^2$ cubic Dirichlet stiffness matrix
`igaDirichletStiffness1D N 3` to `cubicDirichletKFormula N` for all $N \ge 4$. -/
theorem igaDirichletStiffness1D_cubic_eq {N : ℕ} (hN : 4 ≤ N) :
    (igaDirichletStiffness1D N 3).submatrix (Fin.cast (by omega : N + 1 = N + 3 - 2))
        (Fin.cast (by omega : N + 1 = N + 3 - 2)) = cubicDirichletKFormula N := by
  rw [igaDirichletStiffness1D_def, cubicDirichletKFormula_def]; ext i k
  simp only [Matrix.submatrix_apply, galerkinMatrix_apply, energyBilin1D_def, Matrix.add_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, bandedToeplitz_apply]
  rw [sum_interval_elem (by omega) _ _ fun e he ↦ (cubic_elem_pair_integrals hN he i k).1]
  have hF0 : (∀ c, cstiffPair (mkC 0 0 0 0) c = 0) ∧ (∀ c, cstiffPair c (mkC 0 0 0 0) = 0) :=
    ⟨fun _ ↦ by dsimp [cstiffPair, cdrv, cmassPair, mkC]; ring,
      fun _ ↦ by dsimp [cstiffPair, cdrv, cmassPair, mkC]; ring⟩
  refine cubic_elem_assembly hN cstiffPair cubicLeftStiffnessCorr
    (cubicStiffnessStencil (1 / (N : ℝ))) (N : ℝ) hF0
    (fun _ _ ↦ by dsimp [cstiffPair, cdrv, cmassPair, revC, mkC]; ring)
    (fun p q hp hq ↦ by rw [cubicLeftStiffnessCorr_eq]; rcases p with _ | _ | _ | _ | _ <;>
      rcases q with _ | _ | _ | _ | _ <;> first | omega |
        (dsimp [cstiffPair, cdrv, cmassPair, elemCoeff, intCoeff, mkC]; norm_num))
    (fun _ _ _ ↦ by rw [cubicLeftStiffnessCorr_eq]; split_ifs <;> first | rfl | omega)
    (fun d ↦ stencil_sum_eq cstiffPair (cubicStiffnessStencil (1 / (N : ℝ))) (N : ℝ) d
      (by dsimp [cstiffPair, cdrv, cmassPair, intCoeff, mkC]; norm_num [cubicStiffnessStencil_zero])
      (by dsimp [cstiffPair, cdrv, cmassPair, intCoeff, mkC]; norm_num [cubicStiffnessStencil_one])
      (by dsimp [cstiffPair, cdrv, cmassPair, intCoeff, mkC]; norm_num [cubicStiffnessStencil_one])
      (by dsimp [cstiffPair, cdrv, cmassPair, intCoeff, mkC]; norm_num [cubicStiffnessStencil_two])
      (by dsimp [cstiffPair, cdrv, cmassPair, intCoeff, mkC]; norm_num [cubicStiffnessStencil_two])
      (by dsimp [cstiffPair, cdrv, cmassPair, intCoeff,
        mkC]; norm_num [cubicStiffnessStencil_three])
      (by dsimp [cstiffPair, cdrv, cmassPair, intCoeff,
        mkC]; norm_num [cubicStiffnessStencil_three]))
    i k

private lemma cubic_mass_hbase (p q : ℕ) (hp : p < 4) (hq : q < 4) :
    (cmassPair (elemCoeff 0 p) (elemCoeff 0 q) + cmassPair (elemCoeff 1 p) (elemCoeff 1 q)) -
      (cmassPair (intCoeff ((p : ℤ) + 3)) (intCoeff ((q : ℤ) + 3)) +
        cmassPair (intCoeff ((p : ℤ) + 2)) (intCoeff ((q : ℤ) + 2)) +
        cmassPair (intCoeff ((p : ℤ) + 1)) (intCoeff ((q : ℤ) + 1)) +
        cmassPair (intCoeff (p : ℤ)) (intCoeff (q : ℤ))) = cubicLeftMassCorr p q := by
  rw [cubicLeftMassCorr_eq]
  interval_cases p <;> interval_cases q <;> simp [cmassPair, elemCoeff, intCoeff]
  all_goals norm_num

/-- Exact Galerkin integration of the $C^2$ cubic Dirichlet mass matrix
`igaDirichletMass1D N 3` to `cubicDirichletMFormula N` for all $N \ge 4$. -/
theorem igaDirichletMass1D_cubic_eq {N : ℕ} (hN : 4 ≤ N) :
    (igaDirichletMass1D N 3).submatrix (Fin.cast (by omega : N + 1 = N + 3 - 2))
        (Fin.cast (by omega : N + 1 = N + 3 - 2)) = cubicDirichletMFormula N := by
  rw [igaDirichletMass1D_def, cubicDirichletMFormula_def]; ext i k
  simp only [Matrix.submatrix_apply, galerkinMatrix_apply, l2Bilin1D_def, Matrix.add_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, bandedToeplitz_apply]
  rw [sum_interval_elem (by omega) _ _ fun e he ↦ (cubic_elem_pair_integrals hN he i k).2]
  have hF0 : (∀ c, cmassPair (mkC 0 0 0 0) c = 0) ∧ (∀ c, cmassPair c (mkC 0 0 0 0) = 0) :=
    ⟨fun _ ↦ by dsimp [cmassPair, mkC]; ring, fun _ ↦ by dsimp [cmassPair, mkC]; ring⟩
  refine cubic_elem_assembly hN cmassPair cubicLeftMassCorr
    (cubicMassStencil (1 / (N : ℝ))) (1 / (N : ℝ)) hF0
    (fun _ _ ↦ by dsimp [cmassPair, revC, mkC]; ring)
    cubic_mass_hbase
    (fun _ _ _ ↦ by rw [cubicLeftMassCorr_eq]; split_ifs <;> first | rfl | omega)
    (fun d ↦ stencil_sum_eq cmassPair (cubicMassStencil (1 / (N : ℝ))) (1 / (N : ℝ)) d
      (by dsimp [cmassPair, intCoeff, mkC]; norm_num [cubicMassStencil_zero])
      (by dsimp [cmassPair, intCoeff, mkC]; norm_num [cubicMassStencil_one])
      (by dsimp [cmassPair, intCoeff, mkC]; norm_num [cubicMassStencil_one])
      (by dsimp [cmassPair, intCoeff, mkC]; norm_num [cubicMassStencil_two])
      (by dsimp [cmassPair, intCoeff, mkC]; norm_num [cubicMassStencil_two])
      (by dsimp [cmassPair, intCoeff, mkC]; norm_num [cubicMassStencil_three])
      (by dsimp [cmassPair, intCoeff, mkC]; norm_num [cubicMassStencil_three]))
    i k

/-! ### 4. Congruent Reduction, Positive Definiteness, and Analytical Eigenpairs -/

private lemma cubicReductionMatrix_mulVec_apply {N : ℕ} (hN : 2 ≤ N) (u : Fin (N - 1) → ℝ)
    (i : Fin (N + 1)) :
    (cubicReductionMatrix N *ᵥ u) i =
      if hi0 : i.1 = 0 then (1 / 3 : ℝ) * u ⟨0, by omega⟩
      else if hiN : i.1 = N then (1 / 3 : ℝ) * u ⟨N - 2, by omega⟩
      else u ⟨i.1 - 1, by have := i.isLt; omega⟩ := by
  rw [Matrix.mulVec, dotProduct]; split_ifs with hi0 hiN
  · exact (Finset.sum_eq_single ⟨0, by omega⟩ (fun k _ hk ↦ by
      have hk0 : k.1 ≠ 0 := Fin.val_ne_of_ne hk; simp [hi0, hk0, show (0 : ℕ) ≠ N by omega])
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp [hi0, show (0 : ℕ) ≠ N by omega])
  · exact (Finset.sum_eq_single ⟨N - 2, by omega⟩ (fun k _ hk ↦ by
      have hkN : k.1 + 2 ≠ N := fun h ↦ hk (Fin.ext (by dsimp; omega))
      simp [hiN, hkN, show N ≠ k.1 + 1 by omega, show N ≠ 0 by omega])
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans
      (by simp [hiN, show N - 2 + 2 = N by omega, show N ≠ N - 2 + 1 by omega,
        show N ≠ 0 by omega])
  · exact (Finset.sum_eq_single ⟨i.1 - 1, by omega⟩ (fun k _ hk ↦ by
      have hk' : i.1 ≠ k.1 + 1 := fun h ↦ hk (Fin.ext (by dsimp; omega))
      simp [hi0, hiN, hk'])
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans
      (by simp [hi0, hiN, show i.1 - 1 + 1 = i.1 by omega])

/-- Injectivity of the cubic infinite-penalty prolongation map `cubicReductionMatrix N`. -/
theorem cubicReductionMatrix_injective (N : ℕ) :
    Function.Injective (cubicReductionMatrix N).mulVec := by
  intro x y hxy; ext k
  rcases Nat.lt_or_ge N 2 with hN | hN
  · exact Fin.elim0 ⟨k.1, by omega⟩
  · have hrow := congr_fun hxy ⟨k.1 + 1, by omega⟩
    rw [cubicReductionMatrix_mulVec_apply hN, cubicReductionMatrix_mulVec_apply hN] at hrow
    simpa [show k.1 + 1 ≠ N by omega] using hrow

/-- Range characterization of `cubicReductionMatrix N`: a vector $v \in \mathbb{R}^{N+1}$ lies
in the range if and only if $3 v_0 - v_1 = 0$ and $3 v_N - v_{N-1} = 0$ ($N \ge 2$). -/
theorem mem_range_cubicReductionMatrix_iff {N : ℕ} (hN : 2 ≤ N) (v : Fin (N + 1) → ℝ) :
    v ∈ LinearMap.range (cubicReductionMatrix N).mulVecLin ↔
      3 * v ⟨0, by omega⟩ - v ⟨1, by omega⟩ = 0 ∧
        3 * v ⟨N, by omega⟩ - v ⟨N - 1, by omega⟩ = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    simp only [Matrix.mulVecLin_apply, cubicReductionMatrix_mulVec_apply hN,
      show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ N by omega, show N ≠ 0 by omega,
      show N - 1 ≠ 0 by omega, show N - 1 ≠ N by omega, dite_true, dite_false]
    rw [show u ⟨N - 1 - 1, by omega⟩ = u ⟨N - 2, by omega⟩ from
      congr_arg u (Fin.ext (by dsimp; omega))]; constructor <;> ring
  · rintro ⟨h0, hN1⟩; refine ⟨fun k ↦ v ⟨k.1 + 1, by omega⟩, funext fun i ↦ ?_⟩
    rw [Matrix.mulVecLin_apply, cubicReductionMatrix_mulVec_apply hN]; split_ifs with hi0 hiN
    · rw [show v i = v ⟨0, by omega⟩ from congr_arg v (Fin.ext hi0)]; linarith
    · rw [show v i = v ⟨N, by omega⟩ from congr_arg v (Fin.ext hiN),
        show (⟨N - 2 + 1, by omega⟩ : Fin (N + 1)) = ⟨N - 1, by omega⟩ from
          Fin.ext (by dsimp; omega)]; linarith
    · exact congr_arg v (Fin.ext (by dsimp; omega))

private lemma cubicReductionMatrix_transpose_mulVec {N : ℕ} (hN : 2 ≤ N) (w : Fin (N + 1) → ℝ)
    (a : Fin (N - 1)) :
    ((cubicReductionMatrix N)ᵀ *ᵥ w) a =
      w ⟨a.1 + 1, by omega⟩ + (if a.1 = 0 then (1 / 3 : ℝ) * w 0 else 0) +
        (if a.1 + 2 = N then (1 / 3 : ℝ) * w ⟨N, by omega⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hsub : ∑ r : Fin (N + 1), (cubicReductionMatrix N)ᵀ a r * w r =
      ∑ r ∈ ({0, ⟨a.1 + 1, by omega⟩, ⟨N, by omega⟩} : Finset (Fin (N + 1))),
        cubicReductionMatrix N r a * w r := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, not_or] at hr
    simp [hr.1, hr.2.1, hr.2.2]
  rw [hsub, Finset.sum_insert (by simp [Fin.ext_iff]; omega),
    Finset.sum_insert (by simp [Fin.ext_iff]; omega), Finset.sum_singleton]
  simp [show (0 : ℕ) ≠ N by omega, show N ≠ 0 by omega, show N ≠ a.1 + 1 by omega,
    show a.1 + 1 ≠ N by omega]; split_ifs <;> ring

private lemma cubic_congr_entry {N : ℕ} (hN : 2 ≤ N)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b : Fin (N - 1)) :
    FiniteElement.congruenceMatrix (cubicReductionMatrix N) M a b =
      M ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ +
      (if a.1 = 0 then (1 / 3 : ℝ) * M 0 ⟨b.1 + 1, by omega⟩ else 0) +
      (if b.1 = 0 then (1 / 3 : ℝ) * M ⟨a.1 + 1, by omega⟩ 0 else 0) +
      (if a.1 = 0 ∧ b.1 = 0 then (1 / 9 : ℝ) * M 0 0 else 0) +
      (if a.1 + 2 = N then (1 / 3 : ℝ) * M ⟨N, by omega⟩ ⟨b.1 + 1, by omega⟩ else 0) +
      (if b.1 + 2 = N then (1 / 3 : ℝ) * M ⟨a.1 + 1, by omega⟩ ⟨N, by omega⟩ else 0) +
      (if a.1 + 2 = N ∧ b.1 + 2 = N then (1 / 9 : ℝ) * M ⟨N, by omega⟩ ⟨N, by omega⟩ else 0) +
      (if a.1 = 0 ∧ b.1 + 2 = N then (1 / 9 : ℝ) * M 0 ⟨N, by omega⟩ else 0) +
      (if a.1 + 2 = N ∧ b.1 = 0 then (1 / 9 : ℝ) * M ⟨N, by omega⟩ 0 else 0) := by
  have h1 : FiniteElement.congruenceMatrix (cubicReductionMatrix N) M a b =
      ((cubicReductionMatrix N)ᵀ *ᵥ fun r ↦ (M * cubicReductionMatrix N) r b) a := by
    rw [FiniteElement.congruenceMatrix_def, Matrix.mul_assoc, Matrix.mul_apply]; rfl
  have h2 (r : Fin (N + 1)) : (M * cubicReductionMatrix N) r b =
      ((cubicReductionMatrix N)ᵀ *ᵥ fun s ↦ M r s) b := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [Matrix.transpose_apply, mul_comm]
  rw [h1]; simp_rw [h2, cubicReductionMatrix_transpose_mulVec hN]
  by_cases hN2 : N = 2
  · subst hN2; fin_cases a; fin_cases b; simp; ring
  · by_cases ha0 : a.1 = 0 <;> by_cases haN : a.1 + 2 = N <;> by_cases hb0 : b.1 = 0 <;>
      by_cases hbN : b.1 + 2 = N <;>
      simp only [ha0, haN, hb0, hbN, Ne.symm hN2, and_true, and_false, ite_true, ite_false] <;>
      first | omega | ring

private lemma congruenceMatrix_cubicFormula_aux {N : ℕ} (hN : 4 ≤ N) (ξ : ℕ → ℝ) (c : ℝ)
    (corr : ℕ → ℕ → ℝ) (hcorr0 : ∀ r s, 4 ≤ r ∨ 4 ≤ s → corr r s = 0)
    (hex : ∀ a b : Fin 3,
      (c * corr (a.1 + 1) (b.1 + 1) +
        (if a.1 = 0 then (1 / 3 : ℝ) * (c * corr 0 (b.1 + 1)) else 0) +
        (if b.1 = 0 then (1 / 3 : ℝ) * (c * corr (a.1 + 1) 0) else 0) +
        (if a.1 = 0 ∧ b.1 = 0 then (1 / 9 : ℝ) * (c * corr 0 0) else 0)) +
      ((if a.1 = 0 then (1 / 3 : ℝ) * ξ (b.1 + 1) else 0) +
        (if b.1 = 0 then (1 / 3 : ℝ) * ξ (a.1 + 1) else 0) +
        (if a.1 = 0 ∧ b.1 = 0 then (1 / 9 : ℝ) * ξ 0 else 0)) =
      -(if a.1 + b.1 + 2 ≤ 3 then ξ (a.1 + b.1 + 2) else 0)) :
    FiniteElement.congruenceMatrix (cubicReductionMatrix N)
        (bandedToeplitz (N + 1) 3 ξ +
          c • Matrix.of fun i k : Fin (N + 1) ↦ corr i.1 k.1 + corr (N - i.1) (N - k.1)) =
      bandedToeplitz (N - 1) 3 ξ - dirichletBoundaryAdditive (N - 1) 3 ξ := by
  let P := cubicReductionMatrix N; let G := bandedToeplitz (N + 1) 3 ξ
  let L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun i k ↦ c * corr i.1 k.1
  let R : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun i k ↦ c * corr (N - i.1) (N - k.1)
  have hdec : bandedToeplitz (N + 1) 3 ξ +
      c • Matrix.of (fun i k : Fin (N + 1) ↦ corr i.1 k.1 + corr (N - i.1) (N - k.1)) =
      G + L + R := by ext i k; simp [G, L, R, mul_add]; ring
  have hG_entry (r s : Fin (N + 1)) :
      G r s = if ((s : ℤ) - (r : ℤ)).natAbs ≤ 3 then ξ ((s : ℤ) - (r : ℤ)).natAbs else 0 := by
    simp [G]
  have hG0 (k : Fin (N - 1)) :
      G 0 ⟨k.1 + 1, Nat.succ_lt_succ (k.isLt.trans_le (Nat.sub_le N 1))⟩ =
        if k.1 < 3 then ξ (k.1 + 1) else 0 := by
    rw [hG_entry, show ((↑(⟨k.1 + 1, Nat.succ_lt_succ (k.isLt.trans_le (Nat.sub_le N 1))⟩ :
        Fin (N + 1)) : ℤ) - (↑(0 : Fin (N + 1)) : ℤ)).natAbs = k.1 + 1 by
      simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Int.natAbs_natCast]]
    split_ifs <;> first | rfl | omega
  have hG_sym (r s : Fin (N + 1)) : G r s = G s r := by
    simp [hG_entry, show ((s : ℤ) - r).natAbs = ((r : ℤ) - s).natAbs by omega]
  have hGL (a b : Fin (N - 1)) :
      (FiniteElement.congruenceMatrix P L) a b +
        ((if a.1 = 0 then (1 / 3 : ℝ) * G 0 ⟨b.1 + 1, by omega⟩ else 0) +
          (if b.1 = 0 then (1 / 3 : ℝ) * G ⟨a.1 + 1, by omega⟩ 0 else 0) +
          (if a.1 = 0 ∧ b.1 = 0 then (1 / 9 : ℝ) * G 0 0 else 0)) =
      -(if a.1 + b.1 + 2 ≤ 3 then ξ (a.1 + b.1 + 2) else 0) := by
    rw [cubic_congr_entry (by omega : 2 ≤ N) L a b, hG_sym ⟨a.1 + 1, by omega⟩ 0,
      hG0 a, hG0 b, show G 0 0 = ξ 0 by simp [hG_entry]]
    simp only [L, Matrix.of_apply, hcorr0 _ N (Or.inr hN), hcorr0 N _ (Or.inl hN),
      mul_zero, ite_self, add_zero]
    by_cases ha3 : a.1 < 3 <;> by_cases hb3 : b.1 < 3
    · rw [ite_eq_left ha3, ite_eq_left hb3]; exact hex ⟨a.1, ha3⟩ ⟨b.1, hb3⟩
    · simp [hb3, hcorr0 _ (b.1 + 1) (Or.inr (by omega)), show b.1 ≠ 0 by omega,
        show ¬ (a.1 + b.1 + 2 ≤ 3) by omega]
    all_goals simp [ha3, hcorr0 (a.1 + 1) _ (Or.inl (by omega)), show a.1 ≠ 0 by omega,
      show ¬ (a.1 + b.1 + 2 ≤ 3) by omega]
  have hGR (a b : Fin (N - 1)) :
      (FiniteElement.congruenceMatrix P R) a b +
        ((if a.1 + 2 = N then (1 / 3 : ℝ) * G ⟨N, by omega⟩ ⟨b.1 + 1, by omega⟩ else 0) +
          (if b.1 + 2 = N then (1 / 3 : ℝ) * G ⟨a.1 + 1, by omega⟩ ⟨N, by omega⟩ else 0) +
          (if a.1 + 2 = N ∧ b.1 + 2 = N then (1 / 9 : ℝ) * G ⟨N, by omega⟩ ⟨N, by omega⟩ else 0)) =
      -(if (N - 1 - a.1) + (N - 1 - b.1) ≤ 3 then ξ ((N - 1 - a.1) + (N - 1 - b.1)) else 0) := by
    have har : (Fin.rev a).1 = N - 2 - a.1 := by simp [Fin.val_rev]; omega
    have hbr : (Fin.rev b).1 = N - 2 - b.1 := by simp [Fin.val_rev]; omega
    have hr1 : (Fin.rev a).1 = 0 ↔ a.1 + 2 = N := by omega
    have hr2 : (Fin.rev b).1 = 0 ↔ b.1 + 2 = N := by omega
    have hG_rev (r s : Fin (N + 1)) : G (Fin.rev r) (Fin.rev s) = G r s := by
      simp [hG_entry, Fin.val_rev, show ((N - s.1 : ℕ) : ℤ) - (N - r.1 : ℕ) = (r : ℤ) - s by omega,
        show ((r : ℤ) - s).natAbs = ((s : ℤ) - r).natAbs by omega]
    have hR_eq : FiniteElement.congruenceMatrix P R a b =
        FiniteElement.congruenceMatrix P L (Fin.rev a) (Fin.rev b) := by
      rw [cubic_congr_entry (by omega) R a b,
        cubic_congr_entry (by omega) L (Fin.rev a) (Fin.rev b)]
      simp only [R, L, Matrix.of_apply, Fin.val_zero,
        show N - (a.1 + 1) = (Fin.rev a).1 + 1 by omega,
        show N - (b.1 + 1) = (Fin.rev b).1 + 1 by omega, Nat.sub_zero, Nat.sub_self, hr1, hr2,
        show a.1 = 0 ↔ (Fin.rev a).1 + 2 = N by omega,
        show b.1 = 0 ↔ (Fin.rev b).1 + 2 = N by omega]; ring
    have hRev0 : (⟨N, by omega⟩ : Fin (N + 1)) = Fin.rev 0 := Fin.ext (by simp)
    have hRevStep (k : Fin (N - 1)) :
        (⟨k.1 + 1, by omega⟩ : Fin (N + 1)) = Fin.rev ⟨(Fin.rev k).1 + 1, by omega⟩ :=
      Fin.ext (by simp [Fin.val_rev]; omega)
    rw [hR_eq, show (N - 1 - a.1) + (N - 1 - b.1) = (Fin.rev a).1 + (Fin.rev b).1 + 2 by omega,
      hRev0, hRevStep a, hRevStep b, hG_rev, hG_rev, hG_rev]
    simp only [← hr1, ← hr2]; exact hGL (Fin.rev a) (Fin.rev b)
  ext a b
  rw [FiniteElement.congruenceMatrix_def, hdec, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.add_apply,
    ← FiniteElement.congruenceMatrix_def P G, ← FiniteElement.congruenceMatrix_def P L,
    ← FiniteElement.congruenceMatrix_def P R, cubic_congr_entry (by omega : 2 ≤ N) G a b,
    Matrix.sub_apply, bandedToeplitz_apply, dirichletBoundaryAdditive_apply,
    show G 0 ⟨N, by omega⟩ = 0 by simp [hG_entry, show ¬ N ≤ 3 by omega],
    show G ⟨N, by omega⟩ 0 = 0 by simp [hG_entry, show ¬ N ≤ 3 by omega],
    show G ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ =
      if ((b : ℤ) - (a : ℤ)).natAbs ≤ 3 then ξ ((b : ℤ) - (a : ℤ)).natAbs else 0 by
      simp [hG_entry]]
  simp only [mul_zero, ite_self]; linarith [hGL a b, hGR a b]

/-- Congruent boundary elimination for `cubicDirichletKFormula N` ($N \ge 4$). -/
theorem congruenceMatrix_cubicDirichletKFormula {N : ℕ} (hN : 4 ≤ N) :
    FiniteElement.congruenceMatrix (cubicReductionMatrix N) (cubicDirichletKFormula N) =
      cubicReducedK N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cubicDirichletKFormula_def, cubicReducedK_def]
  refine congruenceMatrix_cubicFormula_aux hN _ (N : ℝ) cubicLeftStiffnessCorr
    (fun r s _ ↦ by rw [cubicLeftStiffnessCorr_eq]; split_ifs <;> first | rfl | omega)
    fun a b ↦ ?_
  fin_cases a <;> fin_cases b <;> simp [cubicLeftStiffnessCorr_eq] <;> field_simp [hN0] <;> ring

/-- Congruent boundary elimination for `cubicDirichletMFormula N` ($N \ge 4$). -/
theorem congruenceMatrix_cubicDirichletMFormula {N : ℕ} (hN : 4 ≤ N) :
    FiniteElement.congruenceMatrix (cubicReductionMatrix N) (cubicDirichletMFormula N) =
      cubicReducedM N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cubicDirichletMFormula_def, cubicReducedM_def]
  refine congruenceMatrix_cubicFormula_aux hN _ (1 / (N : ℝ)) cubicLeftMassCorr
    (fun r s _ ↦ by rw [cubicLeftMassCorr_eq]; split_ifs <;> first | rfl | omega)
    fun a b ↦ ?_
  fin_cases a <;> fin_cases b <;> simp [cubicLeftMassCorr_eq] <;> field_simp [hN0] <;> ring

/-- Congruent boundary elimination of the actual Galerkin stiffness matrix
`igaDirichletStiffness1D N 3` to `cubicReducedK N` ($N \ge 4$). -/
theorem congruenceMatrix_igaDirichletStiffness1D_cubic {N : ℕ} (hN : 4 ≤ N) :
    FiniteElement.congruenceMatrix (cubicReductionMatrix N)
        ((igaDirichletStiffness1D N 3).submatrix (Fin.cast (by omega : N + 1 = N + 3 - 2))
          (Fin.cast (by omega : N + 1 = N + 3 - 2))) = cubicReducedK N := by
  rw [igaDirichletStiffness1D_cubic_eq hN, congruenceMatrix_cubicDirichletKFormula hN]

/-- Congruent boundary elimination of the actual Galerkin mass matrix
`igaDirichletMass1D N 3` to `cubicReducedM N` ($N \ge 4$). -/
theorem congruenceMatrix_igaDirichletMass1D_cubic {N : ℕ} (hN : 4 ≤ N) :
    FiniteElement.congruenceMatrix (cubicReductionMatrix N)
        ((igaDirichletMass1D N 3).submatrix (Fin.cast (by omega : N + 1 = N + 3 - 2))
          (Fin.cast (by omega : N + 1 = N + 3 - 2))) = cubicReducedM N := by
  rw [igaDirichletMass1D_cubic_eq hN, congruenceMatrix_cubicDirichletMFormula hN]

/-- Coincidence of `cubicReducedK N` and `cubicReducedM N` with the literal Dirichlet boundary
matrices for $N \ge 4$ ($3 \le N - 1$). -/
theorem cubicReduced_eq_dirichletBoundaryMatrix {N : ℕ} (hN : 4 ≤ N) :
    cubicReducedK N = bandedToeplitz (N - 1) 3 (cubicStiffnessStencil (1 / (N : ℝ))) -
        dirichletBoundaryMatrix (N - 1) 3 (cubicStiffnessStencil (1 / (N : ℝ))) ∧
      cubicReducedM N = bandedToeplitz (N - 1) 3 (cubicMassStencil (1 / (N : ℝ))) -
        dirichletBoundaryMatrix (N - 1) 3 (cubicMassStencil (1 / (N : ℝ))) := by
  rw [cubicReducedK_def, cubicReducedM_def,
    dirichletBoundaryMatrix_eq_additive (by omega : 3 ≤ N - 1),
    dirichletBoundaryMatrix_eq_additive (by omega : 3 ≤ N - 1)]; exact ⟨rfl, rfl⟩

/-- Explicit cosine stencil symbol of `cubicMassStencil (1 / N)`. -/
theorem stencilCosSum_cubicMassStencil (N : ℕ) (θ : ℝ) :
    stencilCosSum 3 (cubicMassStencil (1 / (N : ℝ))) θ =
      (1 / (2520 * (N : ℝ))) *
        (1208 + 1191 * Real.cos θ + 120 * Real.cos (2 * θ) + Real.cos (3 * θ)) := by
  rw [stencilCosSum_def, show Finset.Icc 1 3 = {1, 2, 3} by decide]
  norm_num [Finset.sum_insert]; ring

/-- Explicit cosine stencil symbol of `cubicStiffnessStencil (1 / N)`. -/
theorem stencilCosSum_cubicStiffnessStencil (N : ℕ) (θ : ℝ) :
    stencilCosSum 3 (cubicStiffnessStencil (1 / (N : ℝ))) θ =
      (N : ℝ) * (2 / 3 - 1 / 4 * Real.cos θ - 2 / 5 * Real.cos (2 * θ) -
        1 / 60 * Real.cos (3 * θ)) := by
  rw [stencilCosSum_def, show Finset.Icc 1 3 = {1, 2, 3} by decide]
  norm_num [Finset.sum_insert, one_div_one_div]; ring

/-- Positive definiteness of the reduced cubic mass matrix `cubicReducedM N` for $N \ge 2$. -/
theorem posDef_cubicReducedM {N : ℕ} (hN : 2 ≤ N) : (cubicReducedM N).PosDef := by
  rw [cubicReducedM_def, posDef_bandedToeplitz_sub_dirichlet_iff (by omega : 3 ≤ (N - 1) + 2)]
  intro j; rw [stencilCosSum_cubicMassStencil]
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hden := cubicMassDenom_ge (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (((N - 1 : ℕ) : ℝ) + 1))
  positivity

/-- Invertibility of the reduced cubic mass matrix `cubicReducedM N` for $N \ge 2$. -/
theorem isUnit_cubicReducedM {N : ℕ} (hN : 2 ≤ N) : IsUnit (cubicReducedM N) :=
  (posDef_cubicReducedM hN).isUnit

/-- Positive definiteness of the reduced cubic stiffness matrix `cubicReducedK N` for $N \ge 2$. -/
theorem posDef_cubicReducedK {N : ℕ} (hN : 2 ≤ N) : (cubicReducedK N).PosDef := by
  rw [cubicReducedK_def, posDef_bandedToeplitz_sub_dirichlet_iff (by omega : 3 ≤ (N - 1) + 2)]
  intro j; rw [stencilCosSum_cubicStiffnessStencil]
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNm : ((N - 1 : ℕ) : ℝ) + 1 = N := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
  let θ := ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (((N - 1 : ℕ) : ℝ) + 1)
  have hθ0 : 0 < θ := by dsimp [θ]; rw [hNm]; positivity
  have hθpi : θ < Real.pi := by
    dsimp [θ]; rw [hNm, div_lt_iff₀ hN0, mul_comm Real.pi N]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : j.1 + 1 < N)) Real.pi_pos
  have hcos1 : Real.cos θ < 1 := Real.cos_zero ▸
    Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ0.le, hθpi.le⟩ hθ0
  rw [show 2 / 3 - 1 / 4 * Real.cos θ - 2 / 5 * Real.cos (2 * θ) - 1 / 60 * Real.cos (3 * θ) =
      (1 / 15) * (1 - Real.cos θ) * ((1 + Real.cos θ) * (12 + Real.cos θ) + 4) by
    rw [Real.cos_two_mul, Real.cos_three_mul]; ring]
  have hsub : 0 < 1 - Real.cos θ := sub_pos.mpr hcos1
  have h1 : 0 ≤ 1 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
  have h12 : 0 ≤ 12 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
  positivity

/-- Identification of the Case-1 stencil eigenvalue ratio with `cubicReducedEigenvalue N j`
($N \ge 2$). -/
theorem case1Eigenvalue_cubic_eq {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    case1Eigenvalue (N - 1) 3 (cubicStiffnessStencil (1 / (N : ℝ)))
      (cubicMassStencil (1 / (N : ℝ))) j = cubicReducedEigenvalue N j := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNm : ((N - 1 : ℕ) : ℝ) + 1 = N := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
  rw [case1Eigenvalue_def, cubicReducedEigenvalue_def, stencilCosSum_cubicStiffnessStencil,
    stencilCosSum_cubicMassStencil, hNm]
  set θ := ((j.1 + 1 : ℕ) : ℝ) * Real.pi / N
  have hD : 1208 + 1191 * Real.cos θ + 120 * Real.cos (2 * θ) + Real.cos (3 * θ) ≠ 0 := by
    linarith [cubicMassDenom_ge θ]
  rw [show ((j.1 + 1 : ℕ) : ℝ) * Real.pi * (1 / (N : ℝ)) = θ by dsimp [θ]; ring]
  have hnum : (N : ℝ) * (2 / 3 - 1 / 4 * Real.cos θ - 2 / 5 * Real.cos (2 * θ) -
      1 / 60 * Real.cos (3 * θ)) = (1 / (2520 * (N : ℝ))) * (-42 * (N : ℝ) ^ 2 *
        (1208 + 1191 * Real.cos θ + 120 * Real.cos (2 * θ) + Real.cos (3 * θ)) +
        1008 * (N : ℝ) ^ 2 * (52 + 49 * Real.cos θ + 4 * Real.cos (2 * θ))) := by
    rw [Real.cos_two_mul, Real.cos_three_mul]; field_simp [hN0]; ring
  rw [hnum, mul_div_mul_left _ _ (by positivity : (1 / (2520 * (N : ℝ))) ≠ 0),
    add_div, mul_div_cancel_right₀ _ hD]

/-- Factorization `cubicReducedEigenvalue N j = N^2 * cubicInternalDispersion ((j + 1) * π / N)`. -/
theorem cubicReducedEigenvalue_eq_internalDispersion (N : ℕ) (j : Fin (N - 1)) :
    cubicReducedEigenvalue N j =
      (N : ℝ) ^ 2 * cubicInternalDispersion (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) := by
  rw [cubicReducedEigenvalue_def, cubicInternalDispersion_def,
    show ((j.1 + 1 : ℕ) : ℝ) * Real.pi * (1 / (N : ℝ)) =
      ((j.1 + 1 : ℕ) : ℝ) * Real.pi / N by ring]; ring

/-- Analytical generalized eigenpairs of `(cubicReducedM N, cubicReducedK N)` for $N \ge 2$ and
$c \ne 0$. -/
theorem cubicReduced_analytical_eigenpairs {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc : c ≠ 0)
    (j : Fin (N - 1)) :
    FiniteElement.IsGeneralizedEigenpair (cubicReducedM N) (cubicReducedK N)
      (cubicReducedEigenvalue N j) (case1Eigenvector (N - 1) c j) := by
  rw [cubicReducedK_def, cubicReducedM_def, ← case1Eigenvalue_cubic_eq hN j]
  exact case1_analytical_eigenpairs_additive (by omega : 3 ≤ (N - 1) + 2)
    (cubicReducedM_def N ▸ isUnit_cubicReducedM hN) hc j

/-- End-to-end Galerkin corollary: for $N \ge 4$ and $c \ne 0$, the congruent elimination of
`(igaDirichletMass1D N 3, igaDirichletStiffness1D N 3)` has exact generalized eigenpairs
`(cubicReducedEigenvalue N j, case1Eigenvector (N - 1) c j)`. -/
theorem cubicReduced_igaDirichlet_eigenpairs {N : ℕ} (hN : 4 ≤ N) {c : ℝ} (hc : c ≠ 0)
    (j : Fin (N - 1)) :
    FiniteElement.IsGeneralizedEigenpair
      (FiniteElement.congruenceMatrix (cubicReductionMatrix N)
        ((igaDirichletMass1D N 3).submatrix (Fin.cast (by omega : N + 1 = N + 3 - 2))
          (Fin.cast (by omega : N + 1 = N + 3 - 2))))
      (FiniteElement.congruenceMatrix (cubicReductionMatrix N)
        ((igaDirichletStiffness1D N 3).submatrix (Fin.cast (by omega : N + 1 = N + 3 - 2))
          (Fin.cast (by omega : N + 1 = N + 3 - 2))))
      (cubicReducedEigenvalue N j) (case1Eigenvector (N - 1) c j) := by
  rw [congruenceMatrix_igaDirichletMass1D_cubic hN,
    congruenceMatrix_igaDirichletStiffness1D_cubic hN]
  exact cubicReduced_analytical_eigenpairs (by omega) hc j

/-- Uniform row-wise dispersion consistency: every row $i$ (both boundary and interior rows) of the
reduced cubic Dirichlet system satisfies the same interior dispersion relation ($N \ge 2$). -/
theorem cubicReduced_all_rows_consistent {N : ℕ} (hN : 2 ≤ N) (c : ℝ) (j i : Fin (N - 1)) :
    (cubicReducedK N *ᵥ case1Eigenvector (N - 1) c j) i =
      ((N : ℝ) ^ 2 * cubicInternalDispersion (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ))) *
        (cubicReducedM N *ᵥ case1Eigenvector (N - 1) c j) i := by
  by_cases hc : c = 0
  · subst hc; simp [case1Eigenvector_def]
  · have heig := (FiniteElement.isGeneralizedEigenpair_iff _ _ _ _).mp
      (cubicReduced_analytical_eigenpairs hN hc j)
    simpa [cubicReducedEigenvalue_eq_internalDispersion, Pi.smul_apply, smul_eq_mul] using
      congr_fun heig.2 i

end Papers.arxiv_2010_08159
