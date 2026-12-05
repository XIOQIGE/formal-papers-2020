module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey P. Shary, "A variability measure for
   estimates of parameters in interval data fitting", arXiv:2003.05126v1,
   https://arxiv.org/abs/2003.05126. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2003_05126.Defs
public import Papers.arxiv_2003_05126.TolerableSet
public import Papers.arxiv_2003_05126.PerturbationBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytical Examples and Tests for Interval Data Fitting and IVE

Formalization of the four analytical examples and test systems from Section 4 of
Sergey P. Shary, *"A variability measure for estimates of parameters in interval data fitting"*
(`arXiv:2003.05126v1`):

1. **Unstable $2 \times 2$ interval linear system** (Eqs. (22)–(23)): exact characterization of
   $\varXi_{\mathrm{tol}}(\mathbf{A}, \mathbf{b})$ as the line segment joining $(0, -1)$ and
   $(1, 0)$ of Euclidean diameter $\sqrt{2}$ for every $\eta \ge 0$, proof that $\mathrm{Tol}$
   attains its unconstrained global maximum $0$ at $(1/2, -1/2)$ so `ive` / `iveExt` and `rve` /
   `rveExt` vanish, and proof that arbitrarily small endpoint perturbations render
   $\varXi_{\mathrm{tol}}$ empty.
2. **Overdetermined $3 \times 2$ interval linear system** (Eqs. (25)–(26)): containment of a
   rank-1 singular point matrix and a full-column-rank point matrix, absence of point columns,
   unboundedness of $\varXi_{\mathrm{uni}}$, nonemptiness and boundedness of
   $\varXi_{\mathrm{tol}}$ via Irene Sharaya's criterion, and exact Euclidean norm
   $\|\hat{\mathbf{b}}\|_2 = \sqrt{124100}$.
3. **Underdetermined $2 \times 3$ interval linear system** (Eq. (28)): transposed coefficient
   matrix containing a rank-1 point matrix, transpose invariance of $\min_{A \in \mathbf{A}}
   \mathrm{cond}_2(A) \ge 1$, absence of point columns, unboundedness of
   $\varXi_{\mathrm{uni}}$, nonemptiness and boundedness of $\varXi_{\mathrm{tol}}$, and exact
   Euclidean norm $\|\hat{\mathbf{b}}\|_2 = \sqrt{84100}$.
4. **Neumaier-type $n \times n$ interval linear system** (Eq. (29)): existence of a singular point
   matrix in $\mathbf{A}(\theta)$ for $n \ge 2$ and $0 \le \theta \le 2$, and injectivity
   (nonsingularity) of every point matrix in $\mathbf{A}(\theta)$ in the strictly diagonally
   dominant regime $\theta > 2(n - 1)$.

## Main declarations

- Example 1: `unstableSysA`, `unstableSysB`, `unstableSys_mem_tolerableSolutionSet_iff`,
  `unstableSys_diam_tolerableSolutionSet`, `unstableSys_tol_midpoint_eq_zero`,
  `unstableSys_isMaxTolPoint`, `unstableSys_maxTol_eq_zero`, `unstableSys_hasFullRankMember`,
  `unstableSys_ive_eq_zero`, `unstableSys_rve_eq_zero`, `unstableSys_iveExt_eq_zero`,
  `unstableSys_rveExt_eq_zero`, `unstableSys_perturbation_lower_empty`,
  `unstableSys_perturbation_upper_empty`.
- Example 2: `sample1A`, `sample1B`, `sample1Rank1Mat`, `sample1Rank1Mat_mem`,
  `sample1WellCondMat`, `sample1WellCondMat_mem_and_injective`, `sample1_hasFullRankMember`,
  `sample1_no_point_columns`, `sample1_tolerableSolutionSet_nonempty`,
  `sample1_tolerableSolutionSet_isBounded`, `sample1_unitedSolutionSet_unbounded`,
  `sample1_representativeRhs_norm`.
- Example 3: `sample2A`, `sample2B`, `sample2Rank1Mat_mem`, `sample2_minSpectralCond2_eq`,
  `sample2_minSpectralCond2Ext_eq`, `sample2_hasFullRankMember`,
  `sample2_one_le_minSpectralCond2`, `sample2_no_point_columns`,
  `sample2_tolerableSolutionSet_nonempty`, `sample2_tolerableSolutionSet_isBounded`,
  `sample2_unitedSolutionSet_unbounded`, `sample2_representativeRhs_norm`.
- Example 4: `neumaierMatrix`, `neumaierMatrix_contains_singular`,
  `neumaierMatrix_strict_diag_dom_injective`.
-/

public section

namespace Papers.arxiv_2003_05126

noncomputable section

/-! ### Example 1: Unstable $2 \times 2$ interval linear system -/

section Example1

/-- Coefficient interval matrix of the unstable $2 \times 2$ interval linear system:
$\begin{pmatrix} [-1, 1] & [-1, 1] \\ 1 & -1 \end{pmatrix}$. -/
@[expose] def unstableSysA : Matrix (Fin 2) (Fin 2) (NonemptyInterval ℝ) :=
  Matrix.of
    ![![⟨(-1, 1), by norm_num⟩, ⟨(-1, 1), by norm_num⟩],
      ![NonemptyInterval.pure 1, NonemptyInterval.pure (-1)]]

/-- Right-hand side interval vector $([-1, 1], [1, 1 + \eta])^\top$ parameterized by
$\eta \ge 0$. -/
@[expose] def unstableSysB (η : ℝ) (hη : 0 ≤ η) : Fin 2 → NonemptyInterval ℝ :=
  ![⟨(-1, 1), by norm_num⟩, ⟨(1, 1 + η), by linarith⟩]

private lemma unstableSys_row1_mulVec (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : MatrixMem unstableSysA A) (x : Fin 2 → ℝ) :
    A.mulVec x 1 = x 0 - x 1 := by
  have h10 : A 1 0 = 1 := by
    have hm := hA 1 0
    simp only [unstableSysA, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      NonemptyInterval.mem_pure] at hm
    exact hm
  have h11 : A 1 1 = -1 := by
    have hm := hA 1 1
    simp only [unstableSysA, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      NonemptyInterval.mem_pure] at hm
    exact hm
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h11]
  ring

private lemma unstableSys_abs_sum_le_one_of_mem {x : Fin 2 → ℝ}
    (hx : ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      MatrixMem unstableSysA A → A.mulVec x 0 ∈ (⟨(-1, 1), by norm_num⟩ : NonemptyInterval ℝ)) :
    |x 0| + |x 1| ≤ 1 := by
  let s0 : ℝ := if 0 ≤ x 0 then 1 else -1
  let s1 : ℝ := if 0 ≤ x 1 then 1 else -1
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![s0, s1], ![1, -1]]
  have hA₀ : MatrixMem unstableSysA A₀ := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [unstableSysA, A₀, s0, s1, NonemptyInterval.mem_def] <;>
      split_ifs <;> norm_num
  have hm := (hx A₀ hA₀).2
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hm
  have hs0 : A₀ 0 0 * x 0 = |x 0| := by
    simp only [A₀, s0, Matrix.of_apply, Matrix.cons_val_zero]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h), neg_one_mul]
  have hs1 : A₀ 0 1 * x 1 = |x 1| := by
    simp only [A₀, s1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h), neg_one_mul]
  rw [hs0, hs1] at hm
  exact hm

/-- For every $\eta \ge 0$, the tolerable solution set of the unstable $2 \times 2$ interval
system coincides with the closed line segment $\{(t, t - 1) \mid 0 \le t \le 1\}$. -/
theorem unstableSys_mem_tolerableSolutionSet_iff (η : ℝ) (hη : 0 ≤ η) (x : Fin 2 → ℝ) :
    x ∈ tolerableSolutionSet unstableSysA (unstableSysB η hη) ↔
      0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = x 0 - 1 := by
  rw [mem_tolerableSolutionSet_iff]
  constructor
  · intro hx
    have hmid := hx (midMatrix unstableSysA) (midMatrix_mem unstableSysA)
    have hrow1 := hmid 1
    rw [unstableSys_row1_mulVec _ (midMatrix_mem unstableSysA), NonemptyInterval.mem_def] at hrow1
    simp only [unstableSysB, Matrix.cons_val_one, Matrix.cons_val_zero] at hrow1
    have habs : |x 0| + |x 1| ≤ 1 := by
      refine unstableSys_abs_sum_le_one_of_mem fun A hA ↦ ?_
      have h0 := hx A hA 0
      simpa only [unstableSysB, Matrix.cons_val_zero] using h0
    have hdiff : x 0 - x 1 = 1 := by
      have hle1 : x 0 - x 1 ≤ |x 0| + |x 1| := by
        linarith [le_abs_self (x 0), neg_le_abs (x 1)]
      linarith [hrow1.1]
    have hx1 : x 1 = x 0 - 1 := by linarith
    rw [hx1] at habs
    have hx0_nonneg : 0 ≤ x 0 := by
      by_contra hlt
      push Not at hlt
      rw [abs_of_neg hlt, abs_of_neg (by linarith)] at habs
      linarith
    have hx0_le_one : x 0 ≤ 1 := by
      by_contra hgt
      push Not at hgt
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at habs
      linarith
    exact ⟨hx0_nonneg, hx0_le_one, hx1⟩
  · rintro ⟨hx0, hx1, hrel⟩ A hA i
    fin_cases i
    · dsimp [unstableSysB]
      rw [NonemptyInterval.mem_def]
      dsimp
      have ha00 := hA 0 0
      have ha01 := hA 0 1
      simp only [unstableSysA, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, NonemptyInterval.mem_mk] at ha00 ha01
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrel]
      have hx1_nonpos : x 0 - 1 ≤ 0 := by linarith
      have hp0_lo : -x 0 ≤ A 0 0 * x 0 := by nlinarith [ha00.1]
      have hp0_hi : A 0 0 * x 0 ≤ x 0 := by nlinarith [ha00.2]
      have hp1_lo : x 0 - 1 ≤ A 0 1 * (x 0 - 1) := by nlinarith [ha01.2]
      have hp1_hi : A 0 1 * (x 0 - 1) ≤ -(x 0 - 1) := by nlinarith [ha01.1]
      exact ⟨by linarith, by linarith⟩
    · dsimp [unstableSysB]
      rw [NonemptyInterval.mem_def]
      dsimp
      change 1 ≤ A.mulVec x 1 ∧ A.mulVec x 1 ≤ 1 + η
      rw [unstableSys_row1_mulVec A hA x, hrel]
      exact ⟨by linarith, by linarith⟩

private lemma unstableSys_dist_le_sqrt_two {η : ℝ} (hη : 0 ≤ η)
    {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ''
      tolerableSolutionSet unstableSysA (unstableSysB η hη))
    (hq : q ∈ (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ''
      tolerableSolutionSet unstableSysA (unstableSysB η hη)) :
    dist p q ≤ Real.sqrt 2 := by
  rcases hp with ⟨x, hx, rfl⟩
  rcases hq with ⟨y, hy, rfl⟩
  obtain ⟨hx0, hx1, hxeq⟩ := (unstableSys_mem_tolerableSolutionSet_iff η hη x).mp hx
  obtain ⟨hy0, hy1, hyeq⟩ := (unstableSys_mem_tolerableSolutionSet_iff η hη y).mp hy
  rw [dist_eq_norm]
  have hsq : ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ^ 2 ≤ Real.sqrt 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hxeq, hyeq]
    have hdiff : x 0 - 1 - (y 0 - 1) = x 0 - y 0 := by ring
    rw [hdiff]
    nlinarith
  nlinarith [norm_nonneg (WithLp.toLp 2 x - WithLp.toLp 2 y), Real.sqrt_nonneg 2]

/-- The Euclidean diameter of the tolerable solution set of the unstable $2 \times 2$ interval
system is $\sqrt{2}$ for every $\eta \ge 0$. -/
theorem unstableSys_diam_tolerableSolutionSet (η : ℝ) (hη : 0 ≤ η) :
    Metric.diam ((WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ''
      tolerableSolutionSet unstableSysA (unstableSysB η hη)) = Real.sqrt 2 := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) :=
    (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ''
      tolerableSolutionSet unstableSysA (unstableSysB η hη)
  refine le_antisymm ?_ ?_
  · exact Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2)
      fun p hp q hq ↦ unstableSys_dist_le_sqrt_two hη hp hq
  · let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hp₀ : p₀ ∈ S := ⟨![0, -1],
      (unstableSys_mem_tolerableSolutionSet_iff η hη ![0, -1]).mpr (by norm_num), rfl⟩
    have hp₁ : p₁ ∈ S := ⟨![1, 0],
      (unstableSys_mem_tolerableSolutionSet_iff η hη ![1, 0]).mpr (by norm_num), rfl⟩
    have hbdd : Bornology.IsBounded S :=
      isBounded_iff_forall_norm_le.mpr
        ⟨‖p₀‖ + Real.sqrt 2, fun p hp ↦ by
          have hd := unstableSys_dist_le_sqrt_two hη hp hp₀
          rw [dist_eq_norm] at hd
          linarith [norm_sub_norm_le p p₀]⟩
    have hdist : dist p₀ p₁ = Real.sqrt 2 := by
      rw [dist_eq_norm]
      have hsq : ‖p₀ - p₁‖ ^ 2 = Real.sqrt 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
        simp only [p₀, p₁, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        norm_num
      nlinarith [norm_nonneg (p₀ - p₁), Real.sqrt_nonneg 2]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem hbdd hp₀ hp₁

private lemma unstableSys_tol_eq_min (η : ℝ) (hη : 0 ≤ η) (x : Fin 2 → ℝ) :
    tol unstableSysA (unstableSysB η hη) x =
      min (1 - (|x 0| + |x 1|)) (η / 2 - |1 + η / 2 - (x 0 - x 1)|) := by
  rw [tol_apply_eq]
  have hf0 : intervalRad (unstableSysB η hη 0) -
      (|intervalMid (unstableSysB η hη 0) -
          ∑ j : Fin 2, intervalMid (unstableSysA 0 j) * x j| +
        ∑ j : Fin 2, intervalRad (unstableSysA 0 j) * |x j|) = 1 - (|x 0| + |x 1|) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [unstableSysA, unstableSysB, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, intervalMid_def, intervalRad_def]
    norm_num
  have hf1 : intervalRad (unstableSysB η hη 1) -
      (|intervalMid (unstableSysB η hη 1) -
          ∑ j : Fin 2, intervalMid (unstableSysA 1 j) * x j| +
        ∑ j : Fin 2, intervalRad (unstableSysA 1 j) * |x j|) =
      η / 2 - |1 + η / 2 - (x 0 - x 1)| := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [unstableSysA, unstableSysB, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [intervalMid_pure, intervalMid_pure, intervalRad_pure, intervalRad_pure,
      intervalMid_def, intervalRad_def]
    dsimp
    ring_nf
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · rw [← hf0]
      exact ciInf_le (Set.finite_range _).bddBelow 0
    · rw [← hf1]
      exact ciInf_le (Set.finite_range _).bddBelow 1
  · refine le_ciInf fun i ↦ ?_
    fin_cases i
    · dsimp
      rw [hf0]
      exact min_le_left _ _
    · dsimp
      rw [hf1]
      exact min_le_right _ _

/-- At the segment midpoint $(1/2, -1/2)^\top$, the recognizing functional vanishes:
$\mathrm{Tol}((1/2, -1/2)^\top, \mathbf{A}, \mathbf{b}) = 0$. -/
theorem unstableSys_tol_midpoint_eq_zero (η : ℝ) (hη : 0 ≤ η) :
    tol unstableSysA (unstableSysB η hη) ![1 / 2, -1 / 2] = 0 := by
  rw [unstableSys_tol_eq_min η hη]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have ha0 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  have ha1 : |(-1 / 2 : ℝ)| = 1 / 2 := by rw [abs_of_neg (by norm_num)]; norm_num
  have ha2 : |1 + η / 2 - (1 / 2 - -1 / 2)| = η / 2 := by
    have heq : 1 + η / 2 - (1 / 2 - -1 / 2) = η / 2 := by ring
    rw [heq, abs_of_nonneg (by linarith)]
  rw [ha0, ha1, ha2]
  norm_num

/-- The point $(1/2, -1/2)^\top$ attains the unconstrained global maximum of
$\mathrm{Tol}(\cdot, \mathbf{A}, \mathbf{b})$ over $\mathbb{R}^2$. -/
theorem unstableSys_isMaxTolPoint (η : ℝ) (hη : 0 ≤ η) :
    IsMaxTolPoint unstableSysA (unstableSysB η hη) ![1 / 2, -1 / 2] := by
  intro x
  rw [unstableSys_tol_midpoint_eq_zero η hη, unstableSys_tol_eq_min η hη]
  have h1 : |x 0 - x 1| ≤ |x 0| + |x 1| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (x 0) (-x 1)
  have h2 : |1 + η / 2| ≤ |x 0 - x 1| + |1 + η / 2 - (x 0 - x 1)| := by
    have hid : 1 + η / 2 = (x 0 - x 1) + (1 + η / 2 - (x 0 - x 1)) := by ring
    calc
      |1 + η / 2| = |(x 0 - x 1) + (1 + η / 2 - (x 0 - x 1))| := by
        conv_lhs => rw [hid]
      _ ≤ |x 0 - x 1| + |1 + η / 2 - (x 0 - x 1)| := abs_add_le _ _
  rw [abs_of_pos (by linarith)] at h2
  linarith [min_le_left (1 - (|x 0| + |x 1|)) (η / 2 - |1 + η / 2 - (x 0 - x 1)|),
    min_le_right (1 - (|x 0| + |x 1|)) (η / 2 - |1 + η / 2 - (x 0 - x 1)|)]

/-- The unconstrained global maximum of $\mathrm{Tol}(\cdot, \mathbf{A}, \mathbf{b})$ for the
unstable $2 \times 2$ interval system is $0$. -/
theorem unstableSys_maxTol_eq_zero (η : ℝ) (hη : 0 ≤ η) :
    maxTol unstableSysA (unstableSysB η hη) = 0 := by
  rw [maxTol_eq_of_isMaxTolPoint (unstableSys_isMaxTolPoint η hη),
    unstableSys_tol_midpoint_eq_zero η hη]

/-- `unstableSysA` contains a nonsingular point matrix, e.g. $\begin{pmatrix} 1 & 0 \\ 1 & -1
\end{pmatrix}$, so `minSpectralCond2Ext unstableSysA` is finite (`HasFullRankMember`). -/
theorem unstableSys_hasFullRankMember : HasFullRankMember unstableSysA := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, -1]]
  refine ⟨A₀, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [unstableSysA, A₀, NonemptyInterval.mem_def]
  · have hinj : Function.Injective (Matrix.toEuclideanLin A₀) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hr0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ WithLp.ofLp w 0) hv
      have hr1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ WithLp.ofLp w 1) hv
      rw [Matrix.toLpLin_apply] at hr0 hr1
      simp only [A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_zero, Pi.zero_apply] at hr0 hr1
      have hv0 : WithLp.ofLp v 0 = 0 := by linarith
      have hv1 : WithLp.ofLp v 1 = 0 := by linarith
      ext i
      fin_cases i
      · exact hv0
      · exact hv1
    rw [sigmaMin_def]
    have hlt : 0 < min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) := by simp
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    rw [LinearMap.injective_iff_forall_lt_finrank_singularValues_pos] at hinj
    exact hinj _ (by simp [finrank_euclideanSpace])

/-- The interval variability measure $\mathrm{IVE}$ vanishes on the unstable $2 \times 2$
interval system, accurately detecting its instability despite diameter $\sqrt{2}$. -/
theorem unstableSys_ive_eq_zero (η : ℝ) (hη : 0 ≤ η) :
    ive unstableSysA (unstableSysB η hη) ![1 / 2, -1 / 2] = 0 :=
  ive_eq_zero_of_tol_eq_zero (unstableSys_tol_midpoint_eq_zero η hη)

/-- The relative variability measure $\mathrm{RVE}$ vanishes on the unstable $2 \times 2$
interval system. -/
theorem unstableSys_rve_eq_zero (η : ℝ) (hη : 0 ≤ η) :
    rve unstableSysA (unstableSysB η hη) ![1 / 2, -1 / 2] = 0 :=
  rve_eq_zero_of_tol_eq_zero (unstableSys_tol_midpoint_eq_zero η hη)

/-- Extended-real `iveExt` vanishes (`(0 : ℝ)`) on the unstable $2 \times 2$ interval system. -/
theorem unstableSys_iveExt_eq_zero (η : ℝ) (hη : 0 ≤ η) :
    iveExt unstableSysA (unstableSysB η hη) ![1 / 2, -1 / 2] = (0 : ℝ) :=
  iveExt_eq_zero_of_tol_eq_zero unstableSys_hasFullRankMember
    (unstableSys_tol_midpoint_eq_zero η hη)

/-- Extended-real `rveExt` vanishes (`(0 : ℝ)`) on the unstable $2 \times 2$ interval system. -/
theorem unstableSys_rveExt_eq_zero (η : ℝ) (hη : 0 ≤ η) :
    rveExt unstableSysA (unstableSysB η hη) ![1 / 2, -1 / 2] = (0 : ℝ) :=
  rveExt_eq_zero_of_tol_eq_zero unstableSys_hasFullRankMember
    (unstableSys_tol_midpoint_eq_zero η hη)

/-- Any arbitrarily small upward shift $[1 + \varepsilon, 1 + \eta + \varepsilon]$
($\varepsilon > 0$) of the second right-hand side component makes the tolerable solution set
empty. -/
theorem unstableSys_perturbation_lower_empty (η ε : ℝ) (hη : 0 ≤ η) (hε : 0 < ε) :
    tolerableSolutionSet unstableSysA
      ![⟨(-1, 1), by norm_num⟩, ⟨(1 + ε, 1 + η + ε), by linarith⟩] = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [mem_tolerableSolutionSet_iff]
  intro hx
  have hmid := hx (midMatrix unstableSysA) (midMatrix_mem unstableSysA) 1
  rw [unstableSys_row1_mulVec _ (midMatrix_mem unstableSysA), NonemptyInterval.mem_def] at hmid
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hmid
  have habs : |x 0| + |x 1| ≤ 1 := by
    refine unstableSys_abs_sum_le_one_of_mem fun A hA ↦ ?_
    have h0 := hx A hA 0
    simpa only [Matrix.cons_val_zero] using h0
  have hle : x 0 - x 1 ≤ |x 0| + |x 1| := by
    linarith [le_abs_self (x 0), neg_le_abs (x 1)]
  linarith [hmid.1]

/-- Any arbitrarily small downward shift $[-1, 1 - \varepsilon]$ ($0 < \varepsilon \le 2$) of the
first right-hand side component makes the tolerable solution set empty. -/
theorem unstableSys_perturbation_upper_empty (η ε : ℝ) (hη : 0 ≤ η) (hε : 0 < ε)
    (hε2 : ε ≤ 2) :
    tolerableSolutionSet unstableSysA
      ![⟨(-1, 1 - ε), by linarith⟩, ⟨(1, 1 + η), by linarith⟩] = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [mem_tolerableSolutionSet_iff]
  intro hx
  have hmid := hx (midMatrix unstableSysA) (midMatrix_mem unstableSysA) 1
  rw [unstableSys_row1_mulVec _ (midMatrix_mem unstableSysA), NonemptyInterval.mem_def] at hmid
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hmid
  have habs : |x 0| + |x 1| ≤ 1 - ε := by
    let s0 : ℝ := if 0 ≤ x 0 then 1 else -1
    let s1 : ℝ := if 0 ≤ x 1 then 1 else -1
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![s0, s1], ![1, -1]]
    have hA₀ : MatrixMem unstableSysA A₀ := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [unstableSysA, A₀, s0, s1, NonemptyInterval.mem_def] <;>
        split_ifs <;> norm_num
    have h0 := hx A₀ hA₀ 0
    simp only [Matrix.cons_val_zero, NonemptyInterval.mem_mk] at h0
    have hm := h0.2
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hm
    have hs0 : A₀ 0 0 * x 0 = |x 0| := by
      simp only [A₀, s0, Matrix.of_apply, Matrix.cons_val_zero]
      split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (lt_of_not_ge h), neg_one_mul]
    have hs1 : A₀ 0 1 * x 1 = |x 1| := by
      simp only [A₀, s1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (lt_of_not_ge h), neg_one_mul]
    rw [hs0, hs1] at hm
    exact hm
  have hle : x 0 - x 1 ≤ |x 0| + |x 1| := by
    linarith [le_abs_self (x 0), neg_le_abs (x 1)]
  linarith [hmid.1]

end Example1

/-! ### Example 2: Overdetermined $3 \times 2$ interval linear system -/

section Example2

/-- Coefficient interval matrix of the overdetermined $3 \times 2$ interval linear system
(Section 4, Eq. (25)). -/
@[expose] def sample1A : Matrix (Fin 3) (Fin 2) (NonemptyInterval ℝ) :=
  Matrix.of
    ![![⟨(98, 100), by norm_num⟩, ⟨(99, 101), by norm_num⟩],
      ![⟨(97, 99), by norm_num⟩, ⟨(98, 100), by norm_num⟩],
      ![⟨(96, 98), by norm_num⟩, ⟨(97, 99), by norm_num⟩]]

/-- Right-hand side interval vector $([190, 210], [200, 220], [190, 210])^\top$ of the
overdetermined $3 \times 2$ system. -/
@[expose] def sample1B : Fin 3 → NonemptyInterval ℝ :=
  ![⟨(190, 210), by norm_num⟩, ⟨(200, 220), by norm_num⟩, ⟨(190, 210), by norm_num⟩]

/-- Rank-1 point matrix contained in `sample1A` (Section 4, Eq. (26)). -/
@[expose] def sample1Rank1Mat : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![98, 99], ![98, 99], ![98, 99]]

/-- `sample1Rank1Mat` belongs to `sample1A` and fails to have full column rank. -/
theorem sample1Rank1Mat_mem :
    MatrixMem sample1A sample1Rank1Mat ∧
      ¬ Function.Injective (Matrix.toEuclideanLin sample1Rank1Mat) := by
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      (simp [sample1A, sample1Rank1Mat, NonemptyInterval.mem_def]; norm_num)
  · intro hinj
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![99, -98]
    have hv : (Matrix.toEuclideanLin sample1Rank1Mat) v = 0 := by
      ext i
      rw [Matrix.toLpLin_apply]
      fin_cases i <;>
        (simp [v, sample1Rank1Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num)
    have hv0 : v = 0 := hinj (hv.trans (map_zero _).symm)
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ WithLp.ofLp w 0) hv0
    simp [v] at h0

/-- Well-conditioned full-column-rank point matrix contained in `sample1A`. -/
@[expose] def sample1WellCondMat : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![100, 99], ![97, 100], ![96, 99]]

/-- `sample1WellCondMat` belongs to `sample1A` and has full column rank (injective linear map). -/
theorem sample1WellCondMat_mem_and_injective :
    MatrixMem sample1A sample1WellCondMat ∧
      Function.Injective (Matrix.toEuclideanLin sample1WellCondMat) := by
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      (simp [sample1A, sample1WellCondMat, NonemptyInterval.mem_def]; norm_num)
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have hr0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ WithLp.ofLp w 0) hv
    have hr1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ WithLp.ofLp w 1) hv
    rw [Matrix.toLpLin_apply] at hr0 hr1
    simp only [sample1WellCondMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_zero,
      Pi.zero_apply] at hr0 hr1
    have hv0 : WithLp.ofLp v 0 = 0 := by linarith
    have hv1 : WithLp.ofLp v 1 = 0 := by linarith
    ext i
    fin_cases i
    · exact hv0
    · exact hv1

/-- `sample1A` contains a full-column-rank point matrix (`HasFullRankMember`), so
`minSpectralCond2Ext sample1A` is finite. -/
theorem sample1_hasFullRankMember : HasFullRankMember sample1A := by
  obtain ⟨hmem, hinj⟩ := sample1WellCondMat_mem_and_injective
  refine ⟨sample1WellCondMat, hmem, ?_⟩
  rw [sigmaMin_def]
  have hlt : 0 < min (Fintype.card (Fin 3)) (Fintype.card (Fin 2)) := by simp
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  rw [LinearMap.injective_iff_forall_lt_finrank_singularValues_pos] at hinj
  exact hinj _ (by simp [finrank_euclideanSpace])

/-- Every column of `sample1A` contains at least one non-degenerate interval entry with positive
radius (hence `sample1A` contains no point column). -/
theorem sample1_no_point_columns :
    ∀ j : Fin 2, ∃ i : Fin 3, 0 < intervalRad (sample1A i j) := by
  intro j
  fin_cases j <;>
    (refine ⟨0, ?_⟩; simp [sample1A, intervalRad_def]; norm_num)

/-- The tolerable solution set of `(sample1A, sample1B)` is nonempty, witnessed by
$(0, 41/20)^\top$. -/
theorem sample1_tolerableSolutionSet_nonempty :
    (tolerableSolutionSet sample1A sample1B).Nonempty := by
  refine ⟨![0, 41 / 20], ?_⟩
  rw [mem_tolerableSolutionSet_iff_abs_sub_mid_add_rad]
  intro i
  fin_cases i <;>
    (simp only [sample1A, sample1B, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, intervalMid_def, intervalRad_def]; norm_num)

/-- By Irene Sharaya's boundedness criterion, the tolerable solution set of
`(sample1A, sample1B)` is bounded despite `sample1A` containing singular rank-1 matrices. -/
theorem sample1_tolerableSolutionSet_isBounded :
    Bornology.IsBounded (tolerableSolutionSet sample1A sample1B) := by
  by_contra hunbdd
  have hdep := (sharaya_boundedness_criterion sample1_tolerableSolutionSet_nonempty).mp hunbdd
  rw [hasLinearlyDependentPointColumns_def] at hdep
  rcases hdep with ⟨v, hv0, hv_col, _⟩
  have hv_zero : v = 0 := by
    ext j
    refine hv_col j fun hcol ↦ ?_
    rw [isPointColumn_def] at hcol
    obtain ⟨i, hi⟩ := sample1_no_point_columns j
    linarith [hcol i]
  exact hv0 hv_zero

/-- The united solution set of `(sample1A, sample1B)` is unbounded (in contrast to
$\varXi_{\mathrm{tol}}$), since `(sample1Rank1Mat, ![200, 200, 200])` generates an infinite ray
of solutions $t \mapsto (99t, 200/99 - 98t)^\top$. -/
theorem sample1_unitedSolutionSet_unbounded :
    ¬ Bornology.IsBounded (unitedSolutionSet sample1A sample1B) := by
  intro hbdd
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let t : ℝ := max 0 R + 1
  let x : Fin 2 → ℝ := ![99 * t, 200 / 99 - 98 * t]
  have hx_mem : x ∈ unitedSolutionSet sample1A sample1B := by
    refine ⟨sample1Rank1Mat, sample1Rank1Mat_mem.1, ![200, 200, 200], ?_, ?_⟩
    · intro i
      fin_cases i <;> (simp [sample1B, NonemptyInterval.mem_def]; norm_num)
    · ext i
      fin_cases i <;>
        (simp only [x, sample1Rank1Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; ring)
  have hle : |x 0| ≤ R := le_trans (norm_le_pi_norm x 0) (hR x hx_mem)
  have ht_pos : 0 < t := by
    have h0 : 0 ≤ max 0 R := le_max_left 0 R
    linarith
  have hx0_val : |x 0| = 99 * t := by
    simp only [x, Matrix.cons_val_zero]
    exact abs_of_pos (mul_pos (by norm_num) ht_pos)
  have hR_le : R ≤ max 0 R := le_max_right 0 R
  rw [hx0_val] at hle
  linarith

/-- The representative right-hand side vector $\hat{\mathbf{b}}$ of `sample1B` has Euclidean
2-norm $\sqrt{200^2 + 210^2 + 200^2} = \sqrt{124100}$. -/
theorem sample1_representativeRhs_norm :
    euclideanNorm (representativeRhs sample1B) = Real.sqrt 124100 := by
  have hsq : euclideanNorm (representativeRhs sample1B) ^ 2 = Real.sqrt 124100 ^ 2 := by
    rw [euclideanNorm_sq, Fin.sum_univ_three, Real.sq_sqrt (by norm_num)]
    simp only [representativeRhs_eq_half_abs_snd_add_abs_fst, sample1B, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  nlinarith [euclideanNorm_nonneg (representativeRhs sample1B), Real.sqrt_nonneg 124100]

end Example2

/-! ### Example 3: Underdetermined $2 \times 3$ interval linear system -/

section Example3

/-- Coefficient interval matrix of the underdetermined $2 \times 3$ interval linear system
(Section 4, Eq. (28)), equal to the transpose of `sample1A`. -/
@[expose] def sample2A : Matrix (Fin 2) (Fin 3) (NonemptyInterval ℝ) :=
  sample1A.transpose

/-- Right-hand side interval vector $([190, 210], [200, 220])^\top$ of the underdetermined
$2 \times 3$ system. -/
@[expose] def sample2B : Fin 2 → NonemptyInterval ℝ :=
  ![⟨(190, 210), by norm_num⟩, ⟨(200, 220), by norm_num⟩]

/-- The transpose of `sample1Rank1Mat` belongs to `sample2A`. -/
theorem sample2Rank1Mat_mem :
    MatrixMem sample2A sample1Rank1Mat.transpose := by
  intro i j
  exact sample1Rank1Mat_mem.1 j i

/-- By transpose invariance of singular values and spectral condition numbers,
$\min_{A \in \mathbf{A}_{\mathrm{sample2}}} \mathrm{cond}_2(A) =
\min_{A \in \mathbf{A}_{\mathrm{sample1}}} \mathrm{cond}_2(A)$. -/
theorem sample2_minSpectralCond2_eq :
    minSpectralCond2 sample2A = minSpectralCond2 sample1A :=
  minSpectralCond2_transpose sample1A

/-- Extended-real transpose invariance for Example 3:
`minSpectralCond2Ext sample2A = minSpectralCond2Ext sample1A`. -/
theorem sample2_minSpectralCond2Ext_eq :
    minSpectralCond2Ext sample2A = minSpectralCond2Ext sample1A :=
  minSpectralCond2Ext_transpose sample1A

/-- `sample2A` contains a full-row-rank point matrix ($\sigma_{\min}(A) > 0$) by transpose
invariance from `sample1A`. -/
theorem sample2_hasFullRankMember : HasFullRankMember sample2A :=
  (hasFullRankMember_transpose_iff sample1A).mpr sample1_hasFullRankMember

/-- In Example 3, $\min_{A \in \mathbf{A}_{\mathrm{sample2}}} \mathrm{cond}_2(A) \ge 1$. -/
theorem sample2_one_le_minSpectralCond2 : 1 ≤ minSpectralCond2 sample2A :=
  one_le_minSpectralCond2 sample2_hasFullRankMember

/-- Every column of `sample2A` contains at least one non-degenerate interval entry with positive
radius. -/
theorem sample2_no_point_columns :
    ∀ j : Fin 3, ∃ i : Fin 2, 0 < intervalRad (sample2A i j) := by
  intro j
  fin_cases j <;>
    (refine ⟨0, ?_⟩; simp [sample2A, sample1A, intervalRad_def]; norm_num)

/-- The tolerable solution set of `(sample2A, sample2B)` is nonempty, witnessed by
$(41/20, 0, 0)^\top$. -/
theorem sample2_tolerableSolutionSet_nonempty :
    (tolerableSolutionSet sample2A sample2B).Nonempty := by
  refine ⟨![41 / 20, 0, 0], ?_⟩
  rw [mem_tolerableSolutionSet_iff_abs_sub_mid_add_rad]
  intro i
  fin_cases i <;>
    (simp only [sample2A, sample2B, sample1A, Fin.sum_univ_three, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, intervalMid_def,
      intervalRad_def]; norm_num)

/-- By Irene Sharaya's boundedness criterion, the tolerable solution set of
`(sample2A, sample2B)` is bounded even in the underdetermined regime $m < n$. -/
theorem sample2_tolerableSolutionSet_isBounded :
    Bornology.IsBounded (tolerableSolutionSet sample2A sample2B) := by
  by_contra hunbdd
  have hdep := (sharaya_boundedness_criterion sample2_tolerableSolutionSet_nonempty).mp hunbdd
  rw [hasLinearlyDependentPointColumns_def] at hdep
  rcases hdep with ⟨v, hv0, hv_col, _⟩
  have hv_zero : v = 0 := by
    ext j
    refine hv_col j fun hcol ↦ ?_
    rw [isPointColumn_def] at hcol
    obtain ⟨i, hi⟩ := sample2_no_point_columns j
    linarith [hcol i]
  exact hv0 hv_zero

/-- The united solution set of `(sample2A, sample2B)` is unbounded (in contrast to
$\varXi_{\mathrm{tol}}$), since `(sample1Rank1Mat.transpose, ![200, 9900 / 49])` witnesses the
unbounded solution ray $t \mapsto (t, -t, 100 / 49)^\top$. -/
theorem sample2_unitedSolutionSet_unbounded :
    ¬ Bornology.IsBounded (unitedSolutionSet sample2A sample2B) := by
  intro hbdd
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let t : ℝ := max 0 R + 1
  let x : Fin 3 → ℝ := ![t, -t, 100 / 49]
  have hx_mem : x ∈ unitedSolutionSet sample2A sample2B := by
    refine ⟨sample1Rank1Mat.transpose, sample2Rank1Mat_mem, ![200, 9900 / 49], ?_, ?_⟩
    · intro i
      fin_cases i <;> (simp [sample2B, NonemptyInterval.mem_def]; norm_num)
    · ext i
      fin_cases i <;>
        · simp only [x, sample1Rank1Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          norm_num
  have hle : |x 0| ≤ R := le_trans (norm_le_pi_norm x 0) (hR x hx_mem)
  have ht_pos : 0 < t := by
    have h0 : 0 ≤ max 0 R := le_max_left 0 R
    linarith
  have hx0_val : |x 0| = t := by
    simp only [x, Matrix.cons_val_zero]
    exact abs_of_pos ht_pos
  have hR_le : R ≤ max 0 R := le_max_right 0 R
  rw [hx0_val] at hle
  linarith

/-- The representative right-hand side vector $\hat{\mathbf{b}}$ of `sample2B` has Euclidean
2-norm $\sqrt{200^2 + 210^2} = \sqrt{84100}$. -/
theorem sample2_representativeRhs_norm :
    euclideanNorm (representativeRhs sample2B) = Real.sqrt 84100 := by
  have hsq : euclideanNorm (representativeRhs sample2B) ^ 2 = Real.sqrt 84100 ^ 2 := by
    rw [euclideanNorm_sq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
    simp only [representativeRhs_eq_half_abs_snd_add_abs_fst, sample2B, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  nlinarith [euclideanNorm_nonneg (representativeRhs sample2B), Real.sqrt_nonneg 84100]

end Example3

/-! ### Example 4: Neumaier-type $n \times n$ interval linear system -/

section Example4

/-- Neumaier-type $n \times n$ interval matrix (Section 4, Eq. (29)) with point diagonal entries
$\theta$ and off-diagonal interval entries $[0, 2]$. -/
@[expose] def neumaierMatrix (n : ℕ) (θ : ℝ) : Matrix (Fin n) (Fin n) (NonemptyInterval ℝ) :=
  Matrix.of fun i j ↦ if i = j then NonemptyInterval.pure θ else ⟨(0, 2), by norm_num⟩

/-- For $n \ge 2$ and $0 \le \theta \le 2$ (covering the singular test cases such as
$n = 5, \theta = 2.0$), `neumaierMatrix n θ` contains a singular real matrix. -/
theorem neumaierMatrix_contains_singular (n : ℕ) (hn : 2 ≤ n) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      MatrixMem (neumaierMatrix n θ) A ∧ ∃ v : Fin n → ℝ, v ≠ 0 ∧ A.mulVec v = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    simp [i₀, i₁] at hv
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦
      if i = j then θ else if (i = i₀ ∧ j = i₁) ∨ (i = i₁ ∧ j = i₀) then θ else 0
  let v : Fin n → ℝ := fun j ↦ if j = i₀ then 1 else if j = i₁ then -1 else 0
  refine ⟨A, ?_, v, ?_, ?_⟩
  · intro i j
    simp only [neumaierMatrix, A, Matrix.of_apply]
    split_ifs with hij hpair
    · rw [NonemptyInterval.mem_pure]
    · exact ⟨hθ0, hθ2⟩
    · exact ⟨le_rfl, by norm_num⟩
  · intro hv0
    have h0 := congrFun hv0 i₀
    simp [v] at h0
  · ext i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsplit : ∑ j : Fin n, A i j * v j =
        A i i₀ * v i₀ + (A i i₁ * v i₁ +
          ∑ j ∈ (Finset.univ.erase i₀).erase i₁, A i j * v j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      congr 1
      have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
        Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩
      rw [← Finset.add_sum_erase _ _ hi₁_mem]
    have hrest : ∑ j ∈ (Finset.univ.erase i₀).erase i₁, A i j * v j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_erase] at hj
      rcases hj with ⟨hj1, hj0⟩
      rw [Finset.mem_erase] at hj0
      simp [v, hj0.1, hj1]
    have hvi₀ : v i₀ = 1 := by simp [v]
    have hvi₁ : v i₁ = -1 := by simp [v, hi₀₁.symm]
    rw [hsplit, hrest, hvi₀, hvi₁, add_zero, mul_one, mul_neg_one]
    by_cases hi0 : i = i₀
    · subst hi0
      simp [A, hi₀₁]
    · by_cases hi1 : i = i₁
      · subst hi1
        simp [A, hi₀₁, hi₀₁.symm]
      · simp [A, hi0, hi1]

/-- In the strictly diagonally dominant regime $\theta > 2(n - 1)$, every point matrix
$A \in \mathbf{A}(\theta)$ is nonsingular (has injective multiplication map `A.mulVec`). -/
theorem neumaierMatrix_strict_diag_dom_injective (n : ℕ) (θ : ℝ)
    (hθ : 2 * (n - 1 : ℝ) < θ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : MatrixMem (neumaierMatrix n θ) A) :
    Function.Injective A.mulVec := by
  suffices hker : ∀ v : Fin n → ℝ, A.mulVec v = 0 → v = 0 by
    intro v₁ v₂ h12
    have hsub : A.mulVec (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, h12, sub_self]
    exact sub_eq_zero.mp (hker (v₁ - v₂) hsub)
  intro v hv
  by_contra hv0
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn_eq
    exact hv0 (Subsingleton.elim v 0)
  have hθ_pos : 0 < θ := by
    have hn1 : (0 : ℝ) ≤ (n - 1 : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
      linarith
    linarith
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun i ↦ |v i|) huniv_ne
  have hvi₀_pos : 0 < |v i₀| := by
    have hex : ∃ j : Fin n, v j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (funext hall)
    rcases hex with ⟨j, hj⟩
    exact lt_of_lt_of_le (abs_pos.mpr hj) (hi₀_max j (Finset.mem_univ j))
  have hrow := congrFun hv i₀
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hrow
  have hdiag : A i₀ i₀ = θ := by
    have hm := hA i₀ i₀
    simp only [neumaierMatrix, Matrix.of_apply, ↓reduceIte, NonemptyInterval.mem_pure] at hm
    exact hm
  rw [hdiag] at hrow
  have heq_neg : θ * v i₀ = - ∑ j ∈ Finset.univ.erase i₀, A i₀ j * v j := by linarith
  have habs_eq : θ * |v i₀| = |∑ j ∈ Finset.univ.erase i₀, A i₀ j * v j| := by
    calc
      θ * |v i₀| = |θ * v i₀| := by rw [abs_mul, abs_of_pos hθ_pos]
      _ = |- ∑ j ∈ Finset.univ.erase i₀, A i₀ j * v j| := by rw [heq_neg]
      _ = |∑ j ∈ Finset.univ.erase i₀, A i₀ j * v j| := abs_neg _
  have habs_le : |∑ j ∈ Finset.univ.erase i₀, A i₀ j * v j| ≤ 2 * (n - 1 : ℝ) * |v i₀| := by
    calc
      |∑ j ∈ Finset.univ.erase i₀, A i₀ j * v j|
        ≤ ∑ j ∈ Finset.univ.erase i₀, |A i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| * |v j| := by
          refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase i₀, 2 * |v i₀| := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hji₀ : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          have hm := hA i₀ j
          simp only [neumaierMatrix, Matrix.of_apply, hji₀.symm, ↓reduceIte,
            NonemptyInterval.mem_mk] at hm
          have ha_abs : |A i₀ j| ≤ 2 := abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
          exact mul_le_mul ha_abs (hi₀_max j (Finset.mem_univ j)) (abs_nonneg _) (by norm_num)
      _ = ((Finset.univ.erase i₀).card : ℝ) * (2 * |v i₀|) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * (n - 1 : ℝ) * |v i₀| := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
            Nat.cast_sub hn_pos, Nat.cast_one]
          ring
  nlinarith

end Example4

end

end Papers.arxiv_2003_05126
