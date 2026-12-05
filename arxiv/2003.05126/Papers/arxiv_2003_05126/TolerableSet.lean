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
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice

/-!
# Structural, Topological, Variational, and Boundedness Properties of the Tolerable Solution Set

Formalizes the structural, topological, variational, and boundedness theory of the tolerable
solution set $\varXi_{\mathrm{tol}}(\mathbf{A}, \mathbf{b})$ and recognizing functional
$\mathrm{Tol}(x, \mathbf{A}, \mathbf{b})$ from Section 2.1 (and Sections 3, 5) of Sergey P. Shary,
"A variability measure for estimates of parameters in interval data fitting" (`arXiv:2003.05126v1`).

## Main declarations

- `Papers.arxiv_2003_05126.tolerableSolutionSet_eq_iInter`: intersection representation of
  $\varXi_{\mathrm{tol}}(\mathbf{A}, \mathbf{b})$ over point matrices $A \in \mathbf{A}$.
- `Papers.arxiv_2003_05126.mem_tolerableSolutionSet_iff_abs_sub_mid_add_rad`: Rohn–Shary explicit
  center–radius inequality characterization of membership in
  $\varXi_{\mathrm{tol}}(\mathbf{A}, \mathbf{b})$.
- `Papers.arxiv_2003_05126.tolerableSolutionSet_convex`,
  `Papers.arxiv_2003_05126.tolerableSolutionSet_isClosed`: convexity and closedness of the
  tolerable solution set.
- `Papers.arxiv_2003_05126.tol_nonneg_iff_mem_tolerableSolutionSet`,
  `Papers.arxiv_2003_05126.tol_pos_implies_mem_interior`,
  `Papers.arxiv_2003_05126.tol_continuous`, `Papers.arxiv_2003_05126.tol_concave`,
  `Papers.arxiv_2003_05126.tol_bddAbove`,
  `Papers.arxiv_2003_05126.maxTol_nonneg_of_nonempty`,
  `Papers.arxiv_2003_05126.tolerableSolutionSet_eq_empty_of_maxTol_neg`: analytical and
  variational properties of the recognizing functional $\mathrm{Tol}$.
- `Papers.arxiv_2003_05126.IsPointColumn`,
  `Papers.arxiv_2003_05126.HasLinearlyDependentPointColumns`,
  `Papers.arxiv_2003_05126.sharaya_boundedness_criterion`,
  `Papers.arxiv_2003_05126.exists_isMaxTolPoint_of_not_hasLinearlyDependentPointColumns`: Irene
  Sharaya's boundedness criterion and existence of a global maximizer of $\mathrm{Tol}$.

## Source correspondence

From `SShary-VariabilityMeasure.tex` (`arXiv:2003.05126v1`):
- Section 2.1, Eq. (5) and Irene Sharaya's boundedness criterion:
  `mem_tolerableSolutionSet_iff_abs_sub_mid_add_rad`, `tol_nonneg_iff_mem_tolerableSolutionSet`,
  `tol_pos_implies_mem_interior`, `tol_continuous`, `tolerableSolutionSet_convex`,
  `tolerableSolutionSet_isClosed`, `maxTol_nonneg_of_nonempty`,
  `tolerableSolutionSet_eq_empty_of_maxTol_neg`, `IsPointColumn`,
  `HasLinearlyDependentPointColumns`, `sharaya_boundedness_criterion`,
  `exists_isMaxTolPoint_of_not_hasLinearlyDependentPointColumns`.
- Section 3.3, Eq. (19): `tolerableSolutionSet_eq_iInter`.
- Section 5 (concavity of $\mathrm{Tol}$): `tol_concave`.
-/

public section

namespace Papers.arxiv_2003_05126

noncomputable section

/-! ### Intersection representation and center–radius characterization -/

section Characterization

variable {m n : Type*} [Fintype n]

/-- Intersection representation of the tolerable solution set over all point matrices
$A \in \mathbf{A}$ (Section 3.3, Eq. (19)):
$\varXi_{\mathrm{tol}}(\mathbf{A}, \mathbf{b}) = \bigcap_{A \in \mathbf{A}}
\varXi_{\mathrm{tol}}(A, \mathbf{b})$. -/
theorem tolerableSolutionSet_eq_iInter
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) :
    tolerableSolutionSet A_I b_I =
      ⋂ (A : {A : Matrix m n ℝ // MatrixMem A_I A}),
        tolerableSolutionSet (singletonMatrix A.1) b_I := by
  ext x
  simp only [mem_tolerableSolutionSet_iff, Set.mem_iInter, matrixMem_singletonMatrix,
    forall_eq, Subtype.forall]

/-- Rohn–Shary explicit center–radius inequality characterization of the tolerable solution set:
$x \in \varXi_{\mathrm{tol}}(\mathbf{A}, \mathbf{b})$ if and only if for every row $i$,
$\left|\mathrm{mid}\,\mathbf{b}_i - \sum_j (\mathrm{mid}\,\mathbf{a}_{ij}) x_j\right| +
\sum_j (\mathrm{rad}\,\mathbf{a}_{ij}) |x_j| \le \mathrm{rad}\,\mathbf{b}_i$. -/
theorem mem_tolerableSolutionSet_iff_abs_sub_mid_add_rad
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) (x : n → ℝ) :
    x ∈ tolerableSolutionSet A_I b_I ↔
      ∀ i : m,
        |intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j| +
          ∑ j : n, intervalRad (A_I i j) * |x j| ≤ intervalRad (b_I i) := by
  rw [mem_tolerableSolutionSet_iff]
  simp only [vecMem_def]
  refine ⟨fun h i ↦ ?_, fun h A hA i ↦ ?_⟩
  · rw [← intervalRowDot_mid A_I i x, ← intervalRowDot_rad A_I i x]
    set J := intervalRowDot A_I i x
    obtain ⟨A_snd, hA_snd, hmul_snd⟩ := exists_matrixMem_mulVec_eq_snd A_I i x
    obtain ⟨A_fst, hA_fst, hmul_fst⟩ := exists_matrixMem_mulVec_eq_fst A_I i x
    have hmem_snd : J.snd ∈ b_I i := hmul_snd ▸ h A_snd hA_snd i
    have hmem_fst : J.fst ∈ b_I i := hmul_fst ▸ h A_fst hA_fst i
    rw [NonemptyInterval.mem_def, ← intervalMid_sub_intervalRad (b_I i),
      ← intervalMid_add_intervalRad (b_I i), ← intervalMid_add_intervalRad J] at hmem_snd
    rw [NonemptyInterval.mem_def, ← intervalMid_sub_intervalRad (b_I i),
      ← intervalMid_add_intervalRad (b_I i), ← intervalMid_sub_intervalRad J] at hmem_fst
    rcases le_total 0 (intervalMid (b_I i) - intervalMid J) with hnonneg | hnonpos
    · rw [abs_of_nonneg hnonneg]
      linarith [hmem_fst.1]
    · rw [abs_of_nonpos hnonpos]
      linarith [hmem_snd.2]
  · have hi := h i
    rw [← intervalRowDot_mid A_I i x, ← intervalRowDot_rad A_I i x] at hi
    set J := intervalRowDot A_I i x
    have hmemJ : A.mulVec x i ∈ J := mem_intervalRowDot_of_matrixMem hA i x
    have hJ : |A.mulVec x i - intervalMid J| ≤ intervalRad J :=
      (mem_iff_abs_sub_intervalMid_le_intervalRad J _).mp hmemJ
    rw [mem_iff_abs_sub_intervalMid_le_intervalRad]
    have htri : |A.mulVec x i - intervalMid (b_I i)| ≤
        |A.mulVec x i - intervalMid J| + |intervalMid (b_I i) - intervalMid J| := by
      have heq : A.mulVec x i - intervalMid (b_I i) =
          (A.mulVec x i - intervalMid J) - (intervalMid (b_I i) - intervalMid J) := by ring
      rw [heq]
      exact abs_sub _ _
    linarith

private lemma rowSlack_convex_ineq (A_I : Matrix m n (NonemptyInterval ℝ))
    (b_I : m → NonemptyInterval ℝ) (i : m) {x y : n → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (|intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * (a * x j + b * y j)| +
        ∑ j : n, intervalRad (A_I i j) * |a * x j + b * y j|) ≤
      a * (|intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j| +
        ∑ j : n, intervalRad (A_I i j) * |x j|) +
      b * (|intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * y j| +
        ∑ j : n, intervalRad (A_I i j) * |y j|) := by
  have hmid_eq : intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * (a * x j + b * y j) =
      a * (intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j) +
        b * (intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * y j) := by
    have hsum : ∑ j : n, intervalMid (A_I i j) * (a * x j + b * y j) =
        a * ∑ j : n, intervalMid (A_I i j) * x j +
          b * ∑ j : n, intervalMid (A_I i j) * y j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    calc
      intervalMid (b_I i) -
          (a * ∑ j : n, intervalMid (A_I i j) * x j +
            b * ∑ j : n, intervalMid (A_I i j) * y j)
        = (a + b) * intervalMid (b_I i) -
            (a * ∑ j : n, intervalMid (A_I i j) * x j +
              b * ∑ j : n, intervalMid (A_I i j) * y j) := by
          rw [hab, one_mul]
      _ = a * (intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j) +
            b * (intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * y j) := by ring
  have hmid_le : |intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * (a * x j + b * y j)| ≤
      a * |intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j| +
        b * |intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * y j| := by
    rw [hmid_eq]
    calc
      |a * (intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j) +
          b * (intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * y j)|
        ≤ |a * (intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j)| +
            |b * (intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * y j)| :=
          abs_add_le _ _
      _ = a * |intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j| +
            b * |intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * y j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hrad_le : ∑ j : n, intervalRad (A_I i j) * |a * x j + b * y j| ≤
      a * ∑ j : n, intervalRad (A_I i j) * |x j| +
        b * ∑ j : n, intervalRad (A_I i j) * |y j| := by
    have hrhs : a * ∑ j : n, intervalRad (A_I i j) * |x j| +
        b * ∑ j : n, intervalRad (A_I i j) * |y j| =
        ∑ j : n, intervalRad (A_I i j) * (a * |x j| + b * |y j|) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrhs]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (intervalRad_nonneg (A_I i j))
    calc
      |a * x j + b * y j| ≤ |a * x j| + |b * y j| := abs_add_le _ _
      _ = a * |x j| + b * |y j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  linarith

/-- The tolerable solution set $\varXi_{\mathrm{tol}}(\mathbf{A}, \mathbf{b})$ is convex. -/
theorem tolerableSolutionSet_convex
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) :
    Convex ℝ (tolerableSolutionSet A_I b_I) := by
  intro x hx y hy a b ha hb hab
  rw [mem_tolerableSolutionSet_iff_abs_sub_mid_add_rad] at hx hy ⊢
  intro i
  have hconv := rowSlack_convex_ineq A_I b_I i (x := x) (y := y) ha hb hab
  have hxi := hx i
  have hyi := hy i
  have hcomb : a * intervalRad (b_I i) + b * intervalRad (b_I i) = intervalRad (b_I i) := by
    calc
      a * intervalRad (b_I i) + b * intervalRad (b_I i) = (a + b) * intervalRad (b_I i) := by ring
      _ = intervalRad (b_I i) := by rw [hab, one_mul]
  have hmul_le :
      a * (|intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j| +
        ∑ j : n, intervalRad (A_I i j) * |x j|) +
      b * (|intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * y j| +
        ∑ j : n, intervalRad (A_I i j) * |y j|) ≤
        a * intervalRad (b_I i) + b * intervalRad (b_I i) :=
    add_le_add (mul_le_mul_of_nonneg_left hxi ha) (mul_le_mul_of_nonneg_left hyi hb)
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hconv.trans (hmul_le.trans_eq hcomb)

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x : α ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x : α ↦ ∑ i ∈ insert a s, f i x) =
        fun x : α ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_rowSlack (A_I : Matrix m n (NonemptyInterval ℝ))
    (b_I : m → NonemptyInterval ℝ) (i : m) :
    Continuous fun x : n → ℝ ↦
      |intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j| +
        ∑ j : n, intervalRad (A_I i j) * |x j| := by
  refine Continuous.add ?_ ?_
  · refine Continuous.abs (continuous_const.sub (continuous_finset_sum_real _ _ fun j _ ↦ ?_))
    exact continuous_const.mul (continuous_apply j)
  · refine continuous_finset_sum_real _ _ fun j _ ↦ ?_
    exact continuous_const.mul (continuous_apply j).abs

/-- The tolerable solution set $\varXi_{\mathrm{tol}}(\mathbf{A}, \mathbf{b})$ is closed in
$\mathbb{R}^n$. -/
theorem tolerableSolutionSet_isClosed
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) :
    IsClosed (tolerableSolutionSet A_I b_I) := by
  have heq : tolerableSolutionSet A_I b_I =
      ⋂ i : m, {x : n → ℝ |
        |intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j| +
          ∑ j : n, intervalRad (A_I i j) * |x j| ≤ intervalRad (b_I i)} := by
    ext x
    simp only [mem_tolerableSolutionSet_iff_abs_sub_mid_add_rad, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le (continuous_rowSlack A_I b_I i) continuous_const

end Characterization

/-! ### Analytical and variational properties of `Tol` -/

section RecognizingFunctionalProperties

variable {m n : Type*} [Finite m] [Fintype n]

private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x : α ↦ s.inf' hs (fun i ↦ f i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.inf'_singleton] using hf a (Finset.mem_singleton_self a)
  | @cons a s ha hs ih =>
    have heq : (fun x : α ↦
        (Finset.cons a s ha).inf' ⟨a, Finset.mem_cons_self a s⟩ (fun i ↦ f i x)) =
        fun x : α ↦ min (f a x) (s.inf' hs (fun i ↦ f i x)) := by
      ext x
      exact Finset.inf'_cons hs _
    rw [heq]
    exact (hf a (Finset.mem_cons_self a s)).min
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x : α ↦ s.sup' hs (fun i ↦ f i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.sup'_singleton] using hf a (Finset.mem_singleton_self a)
  | @cons a s ha hs ih =>
    have heq : (fun x : α ↦
        (Finset.cons a s ha).sup' ⟨a, Finset.mem_cons_self a s⟩ (fun i ↦ f i x)) =
        fun x : α ↦ max (f a x) (s.sup' hs (fun i ↦ f i x)) := by
      ext x
      exact Finset.sup'_cons hs _
    rw [heq]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Nonnegativity of `tol A_I b_I x` characterizes membership in the tolerable solution set:
$0 \le \mathrm{Tol}(x, \mathbf{A}, \mathbf{b}) \iff x \in \varXi_{\mathrm{tol}}(\mathbf{A},
\mathbf{b})$. -/
theorem tol_nonneg_iff_mem_tolerableSolutionSet [Nonempty m]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) (x : n → ℝ) :
    0 ≤ tol A_I b_I x ↔ x ∈ tolerableSolutionSet A_I b_I := by
  rw [tol_apply_eq, mem_tolerableSolutionSet_iff_abs_sub_mid_add_rad,
    le_ciInf_iff (Finite.bddBelow_range _)]
  refine forall_congr' fun i ↦ ?_
  rw [sub_nonneg]

/-- The recognizing functional `tol A_I b_I` is continuous on $\mathbb{R}^n$. -/
theorem tol_continuous (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) :
    Continuous (tol A_I b_I) := by
  let _ : Fintype m := Fintype.ofFinite m
  rcases isEmpty_or_nonempty m with hempty | hne
  · have hconst : tol A_I b_I = fun _ ↦ 0 := by
      ext x
      rw [tol_apply_eq]
      exact Real.iInf_of_isEmpty _
    rw [hconst]
    exact continuous_const
  · have heq : tol A_I b_I = fun x : n → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun i : m ↦
          intervalRad (b_I i) - (|intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j| +
            ∑ j : n, intervalRad (A_I i j) * |x j|) := by
      ext x
      rw [tol_apply_eq]
      refine le_antisymm ?_ ?_
      · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
        exact ciInf_le (Finite.bddBelow_range _) i
      · refine le_ciInf fun i ↦ ?_
        exact Finset.inf'_le _ (Finset.mem_univ i)
    rw [heq]
    refine continuous_finset_inf' Finset.univ Finset.univ_nonempty _ fun i _ ↦ ?_
    exact continuous_const.sub (continuous_rowSlack A_I b_I i)

/-- Strict positivity of `tol A_I b_I x` guarantees that `x` lies in the topological interior of
the tolerable solution set. -/
theorem tol_pos_implies_mem_interior [Nonempty m]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {b_I : m → NonemptyInterval ℝ} {x : n → ℝ}
    (hx : 0 < tol A_I b_I x) :
    x ∈ interior (tolerableSolutionSet A_I b_I) := by
  refine mem_interior.mpr ⟨{y : n → ℝ | 0 < tol A_I b_I y}, ?_, ?_, hx⟩
  · intro y hy
    exact (tol_nonneg_iff_mem_tolerableSolutionSet A_I b_I y).mp (le_of_lt hy)
  · exact isOpen_lt continuous_const (tol_continuous A_I b_I)

/-- The recognizing functional `tol A_I b_I` is concave on $\mathbb{R}^n$ (Section 5). -/
theorem tol_concave [Nonempty m]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) :
    ConcaveOn ℝ Set.univ (tol A_I b_I) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [tol_apply_eq A_I b_I (a • x + b • y)]
  refine le_ciInf fun i ↦ ?_
  have hx_le : tol A_I b_I x ≤ intervalRad (b_I i) -
      (|intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j| +
        ∑ j : n, intervalRad (A_I i j) * |x j|) := by
    rw [tol_apply_eq]
    exact ciInf_le (Finite.bddBelow_range _) i
  have hy_le : tol A_I b_I y ≤ intervalRad (b_I i) -
      (|intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * y j| +
        ∑ j : n, intervalRad (A_I i j) * |y j|) := by
    rw [tol_apply_eq]
    exact ciInf_le (Finite.bddBelow_range _) i
  have hconv := rowSlack_convex_ineq A_I b_I i (x := x) (y := y) ha hb hab
  have hcomb : a * intervalRad (b_I i) + b * intervalRad (b_I i) = intervalRad (b_I i) := by
    calc
      a * intervalRad (b_I i) + b * intervalRad (b_I i) = (a + b) * intervalRad (b_I i) := by ring
      _ = intervalRad (b_I i) := by rw [hab, one_mul]
  have hmul_x := mul_le_mul_of_nonneg_left hx_le ha
  have hmul_y := mul_le_mul_of_nonneg_left hy_le hb
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- Whenever `m` is nonempty, `tol A_I b_I` is bounded above on $\mathbb{R}^n$. -/
theorem tol_bddAbove [Nonempty m]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) :
    BddAbove (Set.range (tol A_I b_I)) := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  refine ⟨intervalRad (b_I i₀), ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [tol_apply_eq]
  have hle : (⨅ i : m, (intervalRad (b_I i) -
      (|intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j| +
        ∑ j : n, intervalRad (A_I i j) * |x j|))) ≤
      intervalRad (b_I i₀) - (|intervalMid (b_I i₀) - ∑ j : n, intervalMid (A_I i₀ j) * x j| +
        ∑ j : n, intervalRad (A_I i₀ j) * |x j|) :=
    ciInf_le (Finite.bddBelow_range _) i₀
  have hnonneg : 0 ≤ |intervalMid (b_I i₀) - ∑ j : n, intervalMid (A_I i₀ j) * x j| +
      ∑ j : n, intervalRad (A_I i₀ j) * |x j| := by
    refine add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ ↦ ?_)
    exact mul_nonneg (intervalRad_nonneg (A_I i₀ j)) (abs_nonneg _)
  linarith

/-- If the tolerable solution set is nonempty, then `0 ≤ maxTol A_I b_I`. -/
theorem maxTol_nonneg_of_nonempty [Nonempty m]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {b_I : m → NonemptyInterval ℝ}
    (hne : (tolerableSolutionSet A_I b_I).Nonempty) :
    0 ≤ maxTol A_I b_I := by
  obtain ⟨x, hx⟩ := hne
  have hx0 : 0 ≤ tol A_I b_I x :=
    (tol_nonneg_iff_mem_tolerableSolutionSet A_I b_I x).mpr hx
  exact hx0.trans (le_csSup (tol_bddAbove A_I b_I) ⟨x, rfl⟩)

/-- If `maxTol A_I b_I < 0`, then the tolerable solution set is empty. -/
theorem tolerableSolutionSet_eq_empty_of_maxTol_neg [Nonempty m]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {b_I : m → NonemptyInterval ℝ}
    (hneg : maxTol A_I b_I < 0) :
    tolerableSolutionSet A_I b_I = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have h0 : 0 ≤ maxTol A_I b_I :=
    maxTol_nonneg_of_nonempty ⟨x, hx⟩
  linarith

end RecognizingFunctionalProperties

/-! ### Irene Sharaya's boundedness criterion and existence of `IsMaxTolPoint` -/

section BoundednessAndAttainment

/-- Column `j` of an interval matrix `A_I` is a point (noninterval) column if all its entries have
zero radius. -/
def IsPointColumn {m n : Type*} (A_I : Matrix m n (NonemptyInterval ℝ)) (j : n) : Prop :=
  ∀ i : m, intervalRad (A_I i j) = 0

/-- Definitional characterization of `IsPointColumn`. -/
theorem isPointColumn_def {m n : Type*} (A_I : Matrix m n (NonemptyInterval ℝ)) (j : n) :
    IsPointColumn A_I j ↔ ∀ i : m, intervalRad (A_I i j) = 0 :=
  Iff.rfl

/-- An interval matrix `A_I` has linearly dependent point columns if there exists a nonzero vector
`v` supported on the point columns of `A_I` such that `(midMatrix A_I) v = 0`. -/
def HasLinearlyDependentPointColumns {m n : Type*} [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) : Prop :=
  ∃ v : n → ℝ, v ≠ 0 ∧ (∀ j : n, ¬ IsPointColumn A_I j → v j = 0) ∧
    ∀ i : m, ∑ j : n, intervalMid (A_I i j) * v j = 0

/-- Definitional characterization of `HasLinearlyDependentPointColumns`. -/
theorem hasLinearlyDependentPointColumns_def {m n : Type*} [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) :
    HasLinearlyDependentPointColumns A_I ↔
      ∃ v : n → ℝ, v ≠ 0 ∧ (∀ j : n, ¬ IsPointColumn A_I j → v j = 0) ∧
        ∀ i : m, ∑ j : n, intervalMid (A_I i j) * v j = 0 :=
  Iff.rfl

private def homResidual {m n : Type*} [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (v : n → ℝ) (i : m) : ℝ :=
  |∑ j : n, intervalMid (A_I i j) * v j| + ∑ j : n, intervalRad (A_I i j) * |v j|

private lemma homResidual_nonneg {m n : Type*} [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (v : n → ℝ) (i : m) :
    0 ≤ homResidual A_I v i := by
  refine add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (intervalRad_nonneg (A_I i j)) (abs_nonneg _)

private lemma homResidual_smul {m n : Type*} [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (c : ℝ) (v : n → ℝ) (i : m) :
    homResidual A_I (c • v) i = |c| * homResidual A_I v i := by
  simp only [homResidual, Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ j : n, intervalMid (A_I i j) * (c * v j) =
      c * ∑ j : n, intervalMid (A_I i j) * v j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j : n, intervalRad (A_I i j) * |c * v j| =
      |c| * ∑ j : n, intervalRad (A_I i j) * |v j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [abs_mul]
    ring
  rw [h1, h2, abs_mul, mul_add]

private lemma continuous_homResidual {m n : Type*} [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (i : m) :
    Continuous fun v : n → ℝ ↦ homResidual A_I v i := by
  refine Continuous.add ?_ ?_
  · refine Continuous.abs (continuous_finset_sum_real _ _ fun j _ ↦ ?_)
    exact continuous_const.mul (continuous_apply j)
  · refine continuous_finset_sum_real _ _ fun j _ ↦ ?_
    exact continuous_const.mul (continuous_apply j).abs

private lemma hasLinearlyDependentPointColumns_iff_exists_homResidual_eq_zero
    {m n : Type*} [Fintype n] (A_I : Matrix m n (NonemptyInterval ℝ)) :
    HasLinearlyDependentPointColumns A_I ↔
      ∃ v : n → ℝ, v ≠ 0 ∧ ∀ i : m, homResidual A_I v i = 0 := by
  constructor
  · rintro ⟨v, hv0, hv_col, hv_mid⟩
    refine ⟨v, hv0, fun i ↦ ?_⟩
    simp only [homResidual, hv_mid i, abs_zero, zero_add]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hcol : IsPointColumn A_I j
    · rw [hcol i, zero_mul]
    · rw [hv_col j hcol, abs_zero, mul_zero]
  · rintro ⟨v, hv0, hv_res⟩
    refine ⟨v, hv0, ?_, ?_⟩
    · intro j hj
      rw [isPointColumn_def, not_forall] at hj
      obtain ⟨i, hi⟩ := hj
      have hres := hv_res i
      simp only [homResidual] at hres
      have hsum_zero : ∑ k : n, intervalRad (A_I i k) * |v k| = 0 := by
        have h1 : 0 ≤ |∑ k : n, intervalMid (A_I i k) * v k| := abs_nonneg _
        have h2 : 0 ≤ ∑ k : n, intervalRad (A_I i k) * |v k| :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (intervalRad_nonneg (A_I i k)) (abs_nonneg _)
        linarith
      have hterm : intervalRad (A_I i j) * |v j| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (intervalRad_nonneg (A_I i k)) (abs_nonneg _)).mp hsum_zero j
          (Finset.mem_univ j)
      rcases mul_eq_zero.mp hterm with hrad | hvj
      · exact False.elim (hi hrad)
      · exact abs_eq_zero.mp hvj
    · intro i
      have hres := hv_res i
      simp only [homResidual] at hres
      have h1 : 0 ≤ |∑ j : n, intervalMid (A_I i j) * v j| := abs_nonneg _
      have h2 : 0 ≤ ∑ j : n, intervalRad (A_I i j) * |v j| :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (intervalRad_nonneg (A_I i j)) (abs_nonneg _)
      exact abs_eq_zero.mp (by linarith)

/-- Irene Sharaya's boundedness criterion: assuming the tolerable solution set
$\varXi_{\mathrm{tol}}(\mathbf{A}, \mathbf{b})$ is nonempty, it is unbounded if and only if
$\mathbf{A}$ has linearly dependent point (noninterval) columns. -/
theorem sharaya_boundedness_criterion {m n : Type*} [Finite m] [Fintype n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {b_I : m → NonemptyInterval ℝ}
    (hne : (tolerableSolutionSet A_I b_I).Nonempty) :
    ¬ Bornology.IsBounded (tolerableSolutionSet A_I b_I) ↔
      HasLinearlyDependentPointColumns A_I := by
  let _ : Fintype m := Fintype.ofFinite m
  constructor
  · intro hunbdd
    rw [hasLinearlyDependentPointColumns_iff_exists_homResidual_eq_zero]
    have hex : ∀ k : ℕ, ∃ x ∈ tolerableSolutionSet A_I b_I, (k : ℝ) + 1 < ‖x‖ := by
      intro k
      by_contra hnot
      push Not at hnot
      exact hunbdd
        ((isBounded_iff_forall_norm_le (s := tolerableSolutionSet A_I b_I)).mpr
          ⟨(k : ℝ) + 1, hnot⟩)
    choose x hx_mem hx_norm using hex
    have hx_pos : ∀ k : ℕ, 0 < ‖x k‖ := fun k ↦ by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      exact hk.trans (hx_norm k)
    let u : ℕ → (n → ℝ) := fun k ↦ ‖x k‖⁻¹ • x k
    have hu_sphere : ∀ k : ℕ, u k ∈ Metric.sphere (0 : n → ℝ) 1 := by
      intro k
      rw [mem_sphere_zero_iff_norm]
      simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hx_pos k))]
      exact inv_mul_cancel₀ (ne_of_gt (hx_pos k))
    obtain ⟨v, hv_sphere, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_sphere (0 : n → ℝ) 1).tendsto_subseq hu_sphere
    rw [mem_sphere_zero_iff_norm] at hv_sphere
    refine ⟨v, fun hv0 ↦ by simp [hv0] at hv_sphere, fun i ↦ ?_⟩
    have hlim_res : Filter.Tendsto (fun k ↦ homResidual A_I (u (φ k)) i)
        Filter.atTop (nhds (homResidual A_I v i)) :=
      ((continuous_homResidual A_I i).continuousAt.tendsto).comp hφ_lim
    have hnorm_atTop : Filter.Tendsto (fun k ↦ ‖x (φ k)‖) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun k ↦ le_of_lt (hx_norm (φ k))) ?_
      have hnat : Filter.Tendsto (fun k : ℕ ↦ (φ k : ℝ)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.comp tendsto_natCast_atTop_atTop hφ_mono.tendsto_atTop
      exact hnat.atTop_add tendsto_const_nhds
    have hlim_rhs :
        Filter.Tendsto (fun k ↦ (intervalRad (b_I i) + |intervalMid (b_I i)|) * ‖x (φ k)‖⁻¹)
          Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hnorm_atTop)
    have hle_bound : ∀ k : ℕ,
        homResidual A_I (u (φ k)) i ≤
          (intervalRad (b_I i) + |intervalMid (b_I i)|) * ‖x (φ k)‖⁻¹ := by
      intro k
      have hk_mem := (mem_tolerableSolutionSet_iff_abs_sub_mid_add_rad A_I b_I (x (φ k))).mp
        (hx_mem (φ k)) i
      have htri : |∑ j : n, intervalMid (A_I i j) * x (φ k) j| - |intervalMid (b_I i)| ≤
          |intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x (φ k) j| := by
        have h1 : |∑ j : n, intervalMid (A_I i j) * x (φ k) j| ≤
            |intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x (φ k) j| +
              |intervalMid (b_I i)| := by
          have heq : ∑ j : n, intervalMid (A_I i j) * x (φ k) j =
              intervalMid (b_I i) -
                (intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x (φ k) j) := by ring
          calc
            |∑ j : n, intervalMid (A_I i j) * x (φ k) j|
              = |intervalMid (b_I i) -
                  (intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x (φ k) j)| := by
                conv_lhs => rw [heq]
            _ ≤ |intervalMid (b_I i)| +
                  |intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x (φ k) j| :=
                abs_sub _ _
            _ = |intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x (φ k) j| +
                  |intervalMid (b_I i)| :=
                add_comm _ _
        linarith
      have hres_x : homResidual A_I (x (φ k)) i ≤ intervalRad (b_I i) + |intervalMid (b_I i)| := by
        simp only [homResidual]
        linarith
      have hinv_nonneg : 0 ≤ ‖x (φ k)‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
      calc
        homResidual A_I (u (φ k)) i
          = |‖x (φ k)‖⁻¹| * homResidual A_I (x (φ k)) i := homResidual_smul A_I _ _ i
        _ = ‖x (φ k)‖⁻¹ * homResidual A_I (x (φ k)) i := by rw [abs_of_nonneg hinv_nonneg]
        _ ≤ ‖x (φ k)‖⁻¹ * (intervalRad (b_I i) + |intervalMid (b_I i)|) :=
            mul_le_mul_of_nonneg_left hres_x hinv_nonneg
        _ = (intervalRad (b_I i) + |intervalMid (b_I i)|) * ‖x (φ k)‖⁻¹ := mul_comm _ _
    have hle_zero : homResidual A_I v i ≤ 0 :=
      le_of_tendsto_of_tendsto hlim_res hlim_rhs (Filter.Eventually.of_forall hle_bound)
    exact le_antisymm hle_zero (homResidual_nonneg A_I v i)
  · rintro ⟨v, hv0, hv_col, hv_mid⟩ hbdd
    obtain ⟨x₀, hx₀⟩ := hne
    rw [mem_tolerableSolutionSet_iff_abs_sub_mid_add_rad] at hx₀
    have hray : ∀ t : ℝ, x₀ + t • v ∈ tolerableSolutionSet A_I b_I := by
      intro t
      rw [mem_tolerableSolutionSet_iff_abs_sub_mid_add_rad]
      intro i
      have hmid_eq : ∑ j : n, intervalMid (A_I i j) * (x₀ j + t * v j) =
          ∑ j : n, intervalMid (A_I i j) * x₀ j := by
        have hsplit : ∑ j : n, intervalMid (A_I i j) * (x₀ j + t * v j) =
            (∑ j : n, intervalMid (A_I i j) * x₀ j) +
              t * ∑ j : n, intervalMid (A_I i j) * v j := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsplit, hv_mid i, mul_zero, add_zero]
      have hrad_eq : ∑ j : n, intervalRad (A_I i j) * |x₀ j + t * v j| =
          ∑ j : n, intervalRad (A_I i j) * |x₀ j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hcol : IsPointColumn A_I j
        · simp [hcol i]
        · simp [hv_col j hcol]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmid_eq, hrad_eq]
      exact hx₀ i
    obtain ⟨C, hC⟩ :=
      (isBounded_iff_forall_norm_le (s := tolerableSolutionSet A_I b_I)).mp hbdd
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let t : ℝ := (|C| + ‖x₀‖ + 1) / ‖v‖
    have ht_nonneg : 0 ≤ t := by positivity
    have hnorm_ray : ‖x₀ + t • v‖ ≤ C := hC (x₀ + t • v) (hray t)
    have hrev : ‖t • v‖ - ‖x₀‖ ≤ ‖x₀ + t • v‖ := by
      have htri : ‖t • v‖ ≤ ‖x₀ + t • v‖ + ‖x₀‖ := by
        calc
          ‖t • v‖ = ‖(x₀ + t • v) - x₀‖ := by rw [add_sub_cancel_left]
          _ ≤ ‖x₀ + t • v‖ + ‖x₀‖ := norm_sub_le _ _
      linarith
    have htv_norm : ‖t • v‖ = |C| + ‖x₀‖ + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg]
      dsimp [t]
      exact div_mul_cancel₀ _ (ne_of_gt hv_norm)
    linarith [le_abs_self C]

/-- When $\mathbf{A}$ has no linearly dependent point columns and $m$ is nonempty, the recognizing
functional $\mathrm{Tol}(\cdot, \mathbf{A}, \mathbf{b})$ is coercive and attains its unconstrained
global maximum over $\mathbb{R}^n$. -/
theorem exists_isMaxTolPoint_of_not_hasLinearlyDependentPointColumns
    {m n : Type*} [Finite m] [Nonempty m] [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ)
    (h : ¬ HasLinearlyDependentPointColumns A_I) :
    ∃ x_hat : n → ℝ, IsMaxTolPoint A_I b_I x_hat := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  rcases isEmpty_or_nonempty n with hempty | hne_n
  · refine ⟨0, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0]
  · let Φ : (n → ℝ) → ℝ := fun u ↦
      Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ homResidual A_I u i
    have hΦ_cont : Continuous Φ :=
      continuous_finset_sup' Finset.univ Finset.univ_nonempty _ fun i _ ↦
        continuous_homResidual A_I i
    obtain ⟨j₀⟩ := hne_n
    have hsphere_ne : (Metric.sphere (0 : n → ℝ) 1).Nonempty := by
      refine ⟨Pi.single j₀ 1, ?_⟩
      rw [mem_sphere_zero_iff_norm, Pi.norm_single]
      simp
    obtain ⟨u₀, hu₀_sphere, hu₀_min⟩ :=
      (isCompact_sphere (0 : n → ℝ) 1).exists_isMinOn hsphere_ne hΦ_cont.continuousOn
    rw [mem_sphere_zero_iff_norm] at hu₀_sphere
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_sphere
    have hex_i₀ : ∃ i₀ : m, homResidual A_I u₀ i₀ ≠ 0 := by
      by_contra hzero
      push Not at hzero
      exact h ((hasLinearlyDependentPointColumns_iff_exists_homResidual_eq_zero A_I).mpr
        ⟨u₀, hu₀_ne, hzero⟩)
    obtain ⟨i₀, hi₀⟩ := hex_i₀
    set c : ℝ := Φ u₀
    have hc_pos : 0 < c := by
      have hpos_i₀ : 0 < homResidual A_I u₀ i₀ :=
        lt_of_le_of_ne (homResidual_nonneg A_I u₀ i₀) (Ne.symm hi₀)
      exact hpos_i₀.trans_le
        (Finset.le_sup' (fun i : m ↦ homResidual A_I u₀ i) (Finset.mem_univ i₀))
    have hcoercive : ∀ x : n → ℝ, ∃ i : m, c * ‖x‖ ≤ homResidual A_I x i := by
      intro x
      by_cases hx0 : x = 0
      · obtain ⟨i⟩ := ‹Nonempty m›
        refine ⟨i, ?_⟩
        simp only [hx0, norm_zero, mul_zero]
        exact homResidual_nonneg A_I 0 i
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let u : n → ℝ := ‖x‖⁻¹ • x
        have hu_mem : u ∈ Metric.sphere (0 : n → ℝ) 1 := by
          rw [mem_sphere_zero_iff_norm]
          simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos)]
          exact inv_mul_cancel₀ (ne_of_gt hx_pos)
        have hc_le_Φ : c ≤ Φ u := hu₀_min hu_mem
        obtain ⟨i, _, hi_eq⟩ :=
          Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i : m ↦ homResidual A_I u i
        refine ⟨i, ?_⟩
        have hc_le_i : c ≤ homResidual A_I u i := by
          dsimp [Φ] at hc_le_Φ
          linarith
        have hmul_x : x = ‖x‖ • u := by
          dsimp [u]
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hx_pos), one_smul]
        calc
          c * ‖x‖ = ‖x‖ * c := mul_comm _ _
          _ ≤ ‖x‖ * homResidual A_I u i := mul_le_mul_of_nonneg_left hc_le_i (norm_nonneg x)
          _ = |‖x‖| * homResidual A_I u i := by rw [abs_of_nonneg (norm_nonneg x)]
          _ = homResidual A_I (‖x‖ • u) i := (homResidual_smul A_I ‖x‖ u i).symm
          _ = homResidual A_I x i := by rw [← hmul_x]
    let M : ℝ :=
      Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ intervalRad (b_I i) + |intervalMid (b_I i)|
    let R : ℝ := max 0 ((M - tol A_I b_I 0) / c)
    have hR_nonneg : 0 ≤ R := le_max_left 0 _
    have houtside : ∀ x : n → ℝ, R < ‖x‖ → tol A_I b_I x ≤ tol A_I b_I 0 := by
      intro x hxR
      obtain ⟨i, hi_coerc⟩ := hcoercive x
      have hdiv_lt : (M - tol A_I b_I 0) / c < ‖x‖ := (le_max_right 0 _).trans_lt hxR
      have hM_lt : M - tol A_I b_I 0 < c * ‖x‖ := by
        linarith [(div_lt_iff₀ hc_pos).mp hdiv_lt, mul_comm c ‖x‖]
      have hMi : intervalRad (b_I i) + |intervalMid (b_I i)| ≤ M :=
        Finset.le_sup' (fun k : m ↦ intervalRad (b_I k) + |intervalMid (b_I k)|) (Finset.mem_univ i)
      have htol_le :
          tol A_I b_I x ≤ intervalRad (b_I i) + |intervalMid (b_I i)| - homResidual A_I x i := by
        rw [tol_apply_eq]
        have hinf : (⨅ k : m, (intervalRad (b_I k) -
            (|intervalMid (b_I k) - ∑ j : n, intervalMid (A_I k j) * x j| +
              ∑ j : n, intervalRad (A_I k j) * |x j|))) ≤
            intervalRad (b_I i) - (|intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j| +
              ∑ j : n, intervalRad (A_I i j) * |x j|) :=
          ciInf_le (Finite.bddBelow_range _) i
        have htri : |∑ j : n, intervalMid (A_I i j) * x j| ≤
            |intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j| +
              |intervalMid (b_I i)| := by
          have heq : ∑ j : n, intervalMid (A_I i j) * x j =
              intervalMid (b_I i) -
                (intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j) := by ring
          calc
            |∑ j : n, intervalMid (A_I i j) * x j|
              = |intervalMid (b_I i) -
                  (intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j)| := by
                conv_lhs => rw [heq]
            _ ≤ |intervalMid (b_I i)| +
                  |intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j| := abs_sub _ _
            _ = |intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j| +
                  |intervalMid (b_I i)| := add_comm _ _
        simp only [homResidual]
        linarith
      linarith
    have hball_ne : (Metric.closedBall (0 : n → ℝ) R).Nonempty :=
      ⟨0, Metric.mem_closedBall_self hR_nonneg⟩
    obtain ⟨x_hat, hx_hat_mem, hx_hat_max⟩ :=
      (isCompact_closedBall (0 : n → ℝ) R).exists_isMaxOn hball_ne
        (tol_continuous A_I b_I).continuousOn
    refine ⟨x_hat, fun x ↦ ?_⟩
    by_cases hx_ball : x ∈ Metric.closedBall (0 : n → ℝ) R
    · exact hx_hat_max hx_ball
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx_ball
      exact (houtside x hx_ball).trans (hx_hat_max (Metric.mem_closedBall_self hR_nonneg))

end BoundednessAndAttainment

end

end Papers.arxiv_2003_05126
