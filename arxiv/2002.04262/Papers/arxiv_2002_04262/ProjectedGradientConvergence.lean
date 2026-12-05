module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Sato, Akiko Takeda,
   "Controllability maximization of large-scale systems using projected gradient method",
   arXiv:2002.04262v1, https://arxiv.org/abs/2002.04262. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See the accompanying README.md.
-/

public import «Papers».arxiv_2002_04262.ControllabilityObjective
public import «Papers».arxiv_2002_04262.SparseBoxProjection
public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import PaperLib.Optimization.VariationalAnalysis.PolyhedralQuadraticKL

import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Tactic.Positivity

/-!
# Problem Formulations, Algorithm 1, and Global R-Linear KL Convergence

This module formalizes Problems 1 and 2, optimal-solution existence, positive box-scaling
invariance, Remark 1 (non-convexity under $\ell^1$ relaxation), Remark 2 (monotonicity of the
optimal controllability index with sparsity $s$), full-support all-ones optimality for Metzler
systems in Problem 2, Algorithm 1 (projected gradient iteration), and the main global and locally
R-linear Kurdyka–Łojasiewicz convergence theorem from Sections II–IV of Kazuhiro Sato and Akiko
Takeda, *"Controllability maximization of large-scale systems using projected gradient method"*
(`arXiv:2002.04262v1`).

## Main declarations (`namespace Papers.arxiv_2002_04262`)

- **Problems 1 & 2, scaling, Remarks 1–2 & Metzler full-support optimality**: `IsProblem1Optimal`,
  `IsProblem2Optimal`, `exists_isProblem1Optimal`, `exists_isProblem2Optimal`,
  `isProblem1Optimal_smul_scaledSymBox_iff`, `l1Ball`,
  `not_convexOn_controllabilityObj_l1Ball_inter_symUnitBox`,
  `not_convexOn_controllabilityObj_l1Ball_inter_nonnegUnitBox`,
  `problem1Optimal_antitone_in_sparsity`, `problem2Optimal_antitone_in_sparsity`,
  `allOnesMatrix_isProblem2Optimal_of_card_le`, `eq_allOnesMatrix_of_isProblem2Optimal_of_card_le`.
- **Indicator objectives & Łojasiewicz exponent `1 / 2`**: `problem1ERealObj`, `problem2ERealObj`,
  `isMinOn_problem1ERealObj_iff`, `isMinOn_problem2ERealObj_iff`,
  `hasSubdiffLojasiewiczAt_problem1ERealObj`, `isSubdiffKLFun_problem1ERealObj`,
  `hasSubdiffLojasiewiczAt_problem2ERealObj`, `isSubdiffKLFun_problem2ERealObj`.
- **Abstract projected-gradient KL convergence**: `projGrad_kl_rLinear_convergence`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2002.04262v1`), `\label{Sec2}` (`\label{remark1}`,
  `\label{remark2}`, lines 675–728) and `\label{Sec4}` (lines 1151–1156): `IsProblem1Optimal`,
  `IsProblem2Optimal`, `exists_isProblem1Optimal`, `exists_isProblem2Optimal`,
  `isProblem1Optimal_smul_scaledSymBox_iff`, `l1Ball`,
  `not_convexOn_controllabilityObj_l1Ball_inter_symUnitBox`,
  `not_convexOn_controllabilityObj_l1Ball_inter_nonnegUnitBox`,
  `problem1Optimal_antitone_in_sparsity`, `problem2Optimal_antitone_in_sparsity`,
  `allOnesMatrix_isProblem2Optimal_of_card_le`, `eq_allOnesMatrix_of_isProblem2Optimal_of_card_le`.
- `\label{Sec3}` (`\label{problem1}`, `\label{problem2}`, and Theorem 2, lines 731–853):
  `problem1ERealObj`, `problem2ERealObj`, `hasSubdiffLojasiewiczAt_problem1ERealObj`,
  `hasSubdiffLojasiewiczAt_problem2ERealObj`, `projGrad_kl_rLinear_convergence`.
-/

@[expose] public section
namespace Papers.arxiv_2002_04262
open MeasureTheory Matrix Filter Set
open scoped Topology NNReal Matrix.Norms.Frobenius Papers.arxiv_2002_04262.EntrywiseOrder

/-! ### 1. Problems 1 and 2, Scaling, Remarks 1–2, and Metzler Full-Support Optimality -/

section L1Ball

/-- Entrywise `ℓ¹` norm ball `{B : Matrix n m ℝ | ∑ i, ∑ j, |B i j| ≤ s}` (`\label{remark1}`). -/
def l1Ball (n m : Type*) [Fintype n] [Fintype m] (s : ℝ) : Set (Matrix n m ℝ) :=
  {B | ∑ i : n, ∑ j : m, |B i j| ≤ s}

theorem l1Ball_def (n m : Type*) [Fintype n] [Fintype m] (s : ℝ) :
    l1Ball n m s = {B | ∑ i : n, ∑ j : m, |B i j| ≤ s} := rfl

@[simp, grind =] theorem mem_l1Ball_iff {n m : Type*} [Fintype n] [Fintype m] {s : ℝ}
    {B : Matrix n m ℝ} :
    B ∈ l1Ball n m s ↔ ∑ i : n, ∑ j : m, |B i j| ≤ s := Iff.rfl

/-- Convexity of the entrywise `ℓ¹` norm ball `l1Ball n m s` (`\label{remark1}`, line 715). -/
theorem convex_l1Ball (n m : Type*) [Fintype n] [Fintype m] (s : ℝ) : Convex ℝ (l1Ball n m s) := by
  intro X hX Y hY a b ha hb hab
  rw [mem_l1Ball_iff] at hX hY ⊢
  calc ∑ i : n, ∑ j : m, |(a • X + b • Y) i j|
      ≤ ∑ i : n, ∑ j : m, (a * |X i j| + b * |Y i j|) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, abs_mul,
            abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * X i j) (b * Y i j)
    _ = a * (∑ i : n, ∑ j : m, |X i j|) + b * (∑ i : n, ∑ j : m, |Y i j|) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ a * s + b * s := by nlinarith
    _ = s := by linear_combination s * hab

end L1Ball

section ProblemFormulations
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Global optimality predicate for Problem 1 (`\label{Sec2}`, lines 680–686):
`BStar ∈ Z_s ∩ W` minimizes `h(B) = -tr(C_T(B))` over `Z_s ∩ W`. -/
def IsProblem1Optimal (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) (BStar : Matrix n m ℝ) : Prop :=
  BStar ∈ sparseBall n m s ∩ symUnitBox n m ∧
    ∀ B ∈ sparseBall n m s ∩ symUnitBox n m, controllabilityObj A T BStar ≤ controllabilityObj A T B

theorem isProblem1Optimal_def (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) (BStar : Matrix n m ℝ) :
    IsProblem1Optimal A T s BStar ↔ BStar ∈ sparseBall n m s ∩ symUnitBox n m ∧
      ∀ B ∈ sparseBall n m s ∩ symUnitBox n m,
        controllabilityObj A T BStar ≤ controllabilityObj A T B := Iff.rfl

/-- Global optimality predicate for Problem 2 (`\label{Sec2}`, lines 701–707):
`BStar ∈ Z_s ∩ W_{[0,1]}` minimizes `h(B) = -tr(C_T(B))` over `Z_s ∩ W_{[0,1]}`. -/
def IsProblem2Optimal (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) (BStar : Matrix n m ℝ) : Prop :=
  BStar ∈ sparseBall n m s ∩ nonnegUnitBox n m ∧
    ∀ B ∈ sparseBall n m s ∩ nonnegUnitBox n m,
      controllabilityObj A T BStar ≤ controllabilityObj A T B

theorem isProblem2Optimal_def (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) (BStar : Matrix n m ℝ) :
    IsProblem2Optimal A T s BStar ↔ BStar ∈ sparseBall n m s ∩ nonnegUnitBox n m ∧
      ∀ B ∈ sparseBall n m s ∩ nonnegUnitBox n m,
        controllabilityObj A T BStar ≤ controllabilityObj A T B := Iff.rfl

/-- Existence of a global optimal solution to Problem 1 (line 675). -/
theorem exists_isProblem1Optimal (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) :
    ∃ BStar : Matrix n m ℝ, IsProblem1Optimal A T s BStar := by
  obtain ⟨BStar, hmem, hmin⟩ := (isCompact_sparseBall_inter_symUnitBox s).exists_isMinOn
    ⟨0, zero_mem_sparseBall_inter_symUnitBox n m s⟩
    (contDiff_controllabilityObj A T (k := 0)).continuous.continuousOn
  exact ⟨BStar, hmem, fun B hB ↦ hmin hB⟩

/-- Existence of a global optimal solution to Problem 2 (lines 701–707). -/
theorem exists_isProblem2Optimal (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) :
    ∃ BStar : Matrix n m ℝ, IsProblem2Optimal A T s BStar := by
  obtain ⟨BStar, hmem, hmin⟩ := (isCompact_sparseBall_inter_nonnegUnitBox s).exists_isMinOn
    ⟨0, zero_mem_sparseBall_inter_nonnegUnitBox n m s⟩
    (contDiff_controllabilityObj A T (k := 0)).continuous.continuousOn
  exact ⟨BStar, hmem, fun B hB ↦ hmin hB⟩

/-- Positive box-scaling equivalence for Problem 1 (`\label{Sec2}`, lines 689–691): for `β > 0`,
`BStar` is optimal on `Z_s ∩ W` iff `β • BStar` is optimal on `Z_s ∩ W_β`. -/
theorem isProblem1Optimal_smul_scaledSymBox_iff (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) {β : ℝ}
    (hβ : 0 < β) (BStar : Matrix n m ℝ) :
    IsProblem1Optimal A T s BStar ↔
      (β • BStar ∈ sparseBall n m s ∩ scaledSymBox n m β ∧
        ∀ B ∈ sparseBall n m s ∩ scaledSymBox n m β,
          controllabilityObj A T (β • BStar) ≤ controllabilityObj A T B) := by
  have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ
  have hfeas : ∀ X : Matrix n m ℝ,
      β • X ∈ sparseBall n m s ∩ scaledSymBox n m β ↔ X ∈ sparseBall n m s ∩ symUnitBox n m := by
    intro X
    refine ⟨fun ⟨hsp, hbox⟩ ↦ ⟨?_, (smul_mem_scaledSymBox_iff hβ).mp hbox⟩,
      fun ⟨hsp, hbox⟩ ↦ ⟨smul_mem_sparseBall β hsp, (smul_mem_scaledSymBox_iff hβ).mpr hbox⟩⟩
    simpa [inv_smul_smul₀ hβ.ne'] using smul_mem_sparseBall β⁻¹ hsp
  refine ⟨fun ⟨hStar_feas, hStar_min⟩ ↦ ⟨(hfeas BStar).mpr hStar_feas, fun B hB ↦ ?_⟩,
    fun ⟨hStar_feas, hStar_min⟩ ↦ ⟨(hfeas BStar).mp hStar_feas, fun B hB ↦ ?_⟩⟩
  · have hB_inv : β⁻¹ • B ∈ sparseBall n m s ∩ symUnitBox n m :=
      (hfeas (β⁻¹ • B)).mp (by simpa [smul_inv_smul₀ hβ.ne'] using hB)
    have hobj := mul_le_mul_of_nonneg_left (hStar_min (β⁻¹ • B) hB_inv) hβ2.le
    rw [← controllabilityObj_smul, ← controllabilityObj_smul, smul_inv_smul₀ hβ.ne'] at hobj
    exact hobj
  · have hobj := hStar_min (β • B) ((hfeas B).mpr hB)
    rw [controllabilityObj_smul, controllabilityObj_smul] at hobj
    exact le_of_mul_le_mul_left hobj hβ2

omit [Fintype n] [DecidableEq n] [Fintype m] in
/-- Convexity of `symUnitBox n m` (`\label{remark1}`). -/
theorem convex_symUnitBox (n m : Type*) : Convex ℝ (symUnitBox n m) := by
  intro X hX Y hY a b ha hb hab i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith [(hX i j).1, (hY i j).1], by nlinarith [(hX i j).2, (hY i j).2]⟩

omit [Fintype n] [DecidableEq n] [Fintype m] in
/-- Convexity of `nonnegUnitBox n m` (`\label{remark1}`). -/
theorem convex_nonnegUnitBox (n m : Type*) : Convex ℝ (nonnegUnitBox n m) := by
  intro X hX Y hY a b ha hb hab i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith [(hX i j).1, (hY i j).1], by nlinarith [(hX i j).2, (hY i j).2]⟩

/-- Remark 1 (`\label{remark1}`, lines 714–720): replacing `‖B‖₀ ≤ s` by the convex `ℓ¹`
constraint `‖B‖₁ ≤ s` still yields a non-convex optimization problem on `l1Ball n m s ∩ W`. -/
theorem not_convexOn_controllabilityObj_l1Ball_inter_symUnitBox [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    ¬ ConvexOn ℝ (l1Ball n m s ∩ symUnitBox n m) (controllabilityObj A T) := by
  classical
  intro hconv
  let i₀ : n := Classical.arbitrary n; let j₀ : m := Classical.arbitrary m
  let r : ℝ := min 1 (s / 2)
  have hr_pos : 0 < r := lt_min zero_lt_one (half_pos hs)
  let B₁ : Matrix n m ℝ := 0
  let B₂ : Matrix n m ℝ := Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then r else 0
  have hB₁_mem : B₁ ∈ l1Ball n m s ∩ symUnitBox n m :=
    ⟨by simp [B₁, hs.le], zero_mem_symUnitBox n m⟩
  have hB₂_mem : B₂ ∈ l1Ball n m s ∩ symUnitBox n m := by
    refine ⟨?_, fun i j ↦ ?_⟩
    · rw [mem_l1Ball_iff]
      have hsum : (∑ i : n, ∑ j : m, |B₂ i j|) = r := by
        simp only [B₂, Matrix.of_apply]
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · simp [abs_of_pos hr_pos]
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · intro i _ hi
          exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hsum]; exact (min_le_right _ _).trans (by linarith)
    · simp only [B₂, Matrix.of_apply]
      split_ifs
      · exact ⟨by linarith, min_le_left _ _⟩
      · norm_num
  have hne : B₁ ≠ B₂ := fun h0 ↦ hr_pos.ne (by
    have h1 := congrFun (congrFun h0 i₀) j₀; simpa [B₁, B₂] using h1)
  have hsc := (strictConcaveOn_controllabilityObj A hT).2 (Set.mem_univ B₁) (Set.mem_univ B₂) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hcv := hconv.2 hB₁_mem hB₂_mem
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hsc hcv
  linarith

/-- Remark 1 (`\label{remark1}`, lines 714–720): replacing `‖B‖₀ ≤ s` by `‖B‖₁ ≤ s` also leaves
Problem 2 non-convex on `l1Ball n m s ∩ W_{[0,1]}`. -/
theorem not_convexOn_controllabilityObj_l1Ball_inter_nonnegUnitBox [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    ¬ ConvexOn ℝ (l1Ball n m s ∩ nonnegUnitBox n m) (controllabilityObj A T) := by
  classical
  intro hconv
  let i₀ : n := Classical.arbitrary n; let j₀ : m := Classical.arbitrary m
  let r : ℝ := min 1 (s / 2)
  have hr_pos : 0 < r := lt_min zero_lt_one (half_pos hs)
  let B₁ : Matrix n m ℝ := 0
  let B₂ : Matrix n m ℝ := Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then r else 0
  have hB₁_mem : B₁ ∈ l1Ball n m s ∩ nonnegUnitBox n m :=
    ⟨by simp [B₁, hs.le], zero_mem_nonnegUnitBox n m⟩
  have hB₂_mem : B₂ ∈ l1Ball n m s ∩ nonnegUnitBox n m := by
    refine ⟨?_, fun i j ↦ ?_⟩
    · rw [mem_l1Ball_iff]
      have hsum : (∑ i : n, ∑ j : m, |B₂ i j|) = r := by
        simp only [B₂, Matrix.of_apply]
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · simp [abs_of_pos hr_pos]
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · intro i _ hi
          exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hsum]; exact (min_le_right _ _).trans (by linarith)
    · simp only [B₂, Matrix.of_apply]
      split_ifs
      · exact ⟨hr_pos.le, min_le_left _ _⟩
      · norm_num
  have hne : B₁ ≠ B₂ := fun h0 ↦ hr_pos.ne (by
    have h1 := congrFun (congrFun h0 i₀) j₀; simpa [B₁, B₂] using h1)
  have hsc := (strictConcaveOn_controllabilityObj A hT).2 (Set.mem_univ B₁) (Set.mem_univ B₂) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hcv := hconv.2 hB₁_mem hB₂_mem
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hsc hcv
  linarith

/-- Remark 2 (`\label{remark2}`, lines 724–727) for Problem 1: the optimal objective value
decreases (equivalently `-h(B^*)` increases) monotonically as `s` increases. -/
theorem problem1Optimal_antitone_in_sparsity {A : Matrix n n ℝ} {T : ℝ} {s₁ s₂ : ℕ}
    {B₁ B₂ : Matrix n m ℝ} (hs : s₁ ≤ s₂) (h₁ : IsProblem1Optimal A T s₁ B₁)
    (h₂ : IsProblem1Optimal A T s₂ B₂) :
    controllabilityObj A T B₂ ≤ controllabilityObj A T B₁ :=
  h₂.2 B₁ ⟨sparseBall_mono hs h₁.1.1, h₁.1.2⟩

/-- Remark 2 (`\label{remark2}`, lines 724–727) for Problem 2: the optimal objective value
decreases (equivalently `-h(B^*)` increases) monotonically as `s` increases. -/
theorem problem2Optimal_antitone_in_sparsity {A : Matrix n n ℝ} {T : ℝ} {s₁ s₂ : ℕ}
    {B₁ B₂ : Matrix n m ℝ} (hs : s₁ ≤ s₂) (h₁ : IsProblem2Optimal A T s₁ B₁)
    (h₂ : IsProblem2Optimal A T s₂ B₂) :
    controllabilityObj A T B₂ ≤ controllabilityObj A T B₁ :=
  h₂.2 B₁ ⟨sparseBall_mono hs h₁.1.1, h₁.1.2⟩

/-- Full-support all-ones optimality for Problem 2 (`\label{Sec4}`, line 1154): when `A` is
Metzler, `0 ≤ T`, and `s ≥ card n * card m`, the all-ones matrix `allOnesMatrix n m` is a global
optimal solution to Problem 2. -/
theorem allOnesMatrix_isProblem2Optimal_of_card_le {A : Matrix n n ℝ} {T : ℝ} {s : ℕ}
    (hA : A.IsMetzler) (hT : 0 ≤ T) (hs : Fintype.card n * Fintype.card m ≤ s) :
    IsProblem2Optimal A T s (allOnesMatrix n m) := by
  refine ⟨⟨?_, allOnesMatrix_mem_nonnegUnitBox n m⟩, fun B ⟨_, hB_box⟩ ↦ ?_⟩
  · rw [mem_sparseBall_iff, nnz_def]
    exact ((Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod])).trans hs
  · exact controllabilityObj_le_of_entrywise_le hA hT
      (fun i j ↦ (hB_box i j).1) (fun i j ↦ sub_nonneg.mpr (hB_box i j).2)

/-- Strict uniqueness of `allOnesMatrix n m` as the global minimizer of Problem 2 when `A` is
Metzler, `0 < T`, and `s ≥ card n * card m` (`\label{Sec4}`, line 1154). -/
theorem eq_allOnesMatrix_of_isProblem2Optimal_of_card_le {A : Matrix n n ℝ} {T : ℝ} {s : ℕ}
    {BStar : Matrix n m ℝ} (hA : A.IsMetzler) (hT : 0 < T)
    (hs : Fintype.card n * Fintype.card m ≤ s) (hopt : IsProblem2Optimal A T s BStar) :
    BStar = allOnesMatrix n m := by
  by_contra hne
  have hlt : controllabilityObj A T (allOnesMatrix n m) < controllabilityObj A T BStar :=
    controllabilityObj_lt_of_entrywise_le_of_ne hA hT
      (fun i j ↦ (hopt.1.2 i j).1) (fun i j ↦ sub_nonneg.mpr (hopt.1.2 i j).2) hne
  have hle := hopt.2 (allOnesMatrix n m) (allOnesMatrix_isProblem2Optimal_of_card_le hA hT.le hs).1
  linarith

end ProblemFormulations

/-! ### 2. Extended-Real Indicator Objectives and Łojasiewicz Exponent `1 / 2` -/

section IndicatorAndLojasiewicz
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Extended-real objective `I_{Z_s ∩ W}(B) + h(B)` for Problem 1 (`\label{problem1}`, line 736).
-/
noncomputable def problem1ERealObj (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) (B : Matrix n m ℝ) : EReal :=
  VariationalAnalysis.charIndicator (sparseBall n m s ∩ symUnitBox n m) B +
    (controllabilityObj A T B : EReal)

theorem problem1ERealObj_def (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) (B : Matrix n m ℝ) :
    problem1ERealObj A T s B =
      VariationalAnalysis.charIndicator (sparseBall n m s ∩ symUnitBox n m) B +
        (controllabilityObj A T B : EReal) := rfl

/-- Extended-real objective `I_{Z_s ∩ W_{[0,1]}}(B) + h(B)` for Problem 2 (`\label{problem2}`,
line 737). -/
noncomputable def problem2ERealObj (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) (B : Matrix n m ℝ) : EReal :=
  VariationalAnalysis.charIndicator (sparseBall n m s ∩ nonnegUnitBox n m) B +
    (controllabilityObj A T B : EReal)

theorem problem2ERealObj_def (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) (B : Matrix n m ℝ) :
    problem2ERealObj A T s B =
      VariationalAnalysis.charIndicator (sparseBall n m s ∩ nonnegUnitBox n m) B +
        (controllabilityObj A T B : EReal) := rfl

/-- Equivalence between unconstrained global minimization of `problem1ERealObj A T s` and
Problem 1 optimality (`\label{Sec3}`, line 739). -/
theorem isMinOn_problem1ERealObj_iff (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) (BStar : Matrix n m ℝ) :
    IsMinOn (problem1ERealObj A T s) Set.univ BStar ↔ IsProblem1Optimal A T s BStar := by
  rw [isMinOn_univ_iff]
  refine ⟨fun hmin ↦ ?_, fun ⟨hfeas, hopt⟩ B ↦ ?_⟩
  · have hfeas : BStar ∈ sparseBall n m s ∩ symUnitBox n m := by
      by_contra hnot
      have h0 := hmin 0
      rw [problem1ERealObj_def, problem1ERealObj_def,
        VariationalAnalysis.charIndicator_of_notMem hnot, EReal.top_add_coe,
        VariationalAnalysis.charIndicator_of_mem (zero_mem_sparseBall_inter_symUnitBox n m s),
        zero_add, top_le_iff] at h0
      exact EReal.coe_ne_top _ h0
    refine ⟨hfeas, fun B hB ↦ ?_⟩
    have hB' := hmin B
    rwa [problem1ERealObj_def, problem1ERealObj_def,
      VariationalAnalysis.charIndicator_of_mem hfeas,
      VariationalAnalysis.charIndicator_of_mem hB, zero_add, zero_add, EReal.coe_le_coe_iff] at hB'
  · rw [problem1ERealObj_def, problem1ERealObj_def,
      VariationalAnalysis.charIndicator_of_mem hfeas, zero_add]
    by_cases hB : B ∈ sparseBall n m s ∩ symUnitBox n m
    · rw [VariationalAnalysis.charIndicator_of_mem hB, zero_add, EReal.coe_le_coe_iff]
      exact hopt B hB
    · rw [VariationalAnalysis.charIndicator_of_notMem hB, EReal.top_add_coe]; exact le_top

/-- Equivalence between unconstrained global minimization of `problem2ERealObj A T s` and
Problem 2 optimality (`\label{Sec3}`, line 739). -/
theorem isMinOn_problem2ERealObj_iff (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) (BStar : Matrix n m ℝ) :
    IsMinOn (problem2ERealObj A T s) Set.univ BStar ↔ IsProblem2Optimal A T s BStar := by
  rw [isMinOn_univ_iff]
  refine ⟨fun hmin ↦ ?_, fun ⟨hfeas, hopt⟩ B ↦ ?_⟩
  · have hfeas : BStar ∈ sparseBall n m s ∩ nonnegUnitBox n m := by
      by_contra hnot
      have h0 := hmin 0
      rw [problem2ERealObj_def, problem2ERealObj_def,
        VariationalAnalysis.charIndicator_of_notMem hnot, EReal.top_add_coe,
        VariationalAnalysis.charIndicator_of_mem (zero_mem_sparseBall_inter_nonnegUnitBox n m s),
        zero_add, top_le_iff] at h0
      exact EReal.coe_ne_top _ h0
    refine ⟨hfeas, fun B hB ↦ ?_⟩
    have hB' := hmin B
    rwa [problem2ERealObj_def, problem2ERealObj_def,
      VariationalAnalysis.charIndicator_of_mem hfeas,
      VariationalAnalysis.charIndicator_of_mem hB, zero_add, zero_add, EReal.coe_le_coe_iff] at hB'
  · rw [problem2ERealObj_def, problem2ERealObj_def,
      VariationalAnalysis.charIndicator_of_mem hfeas, zero_add]
    by_cases hB : B ∈ sparseBall n m s ∩ nonnegUnitBox n m
    · rw [VariationalAnalysis.charIndicator_of_mem hB, zero_add, EReal.coe_le_coe_iff]
      exact hopt B hB
    · rw [VariationalAnalysis.charIndicator_of_notMem hB, EReal.top_add_coe]; exact le_top

end IndicatorAndLojasiewicz

section MatrixEuclidHelpers

private noncomputable def matrixEuclidEquiv (n m : Type*) [Fintype n] [Fintype m] :
    Matrix n m ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (n × m) where
  toFun B := WithLp.toLp 2 fun p : n × m ↦ B p.1 p.2
  invFun v := Matrix.of fun i j ↦ v (i, j)
  left_inv B := by ext i j; rfl
  right_inv v := by ext p; rfl
  map_add' A B := by ext p; rfl
  map_smul' c B := by ext p; rfl
  norm_map' B := by
    rw [EuclideanSpace.norm_eq, frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two]
    rw [Fintype.sum_prod_type]
    rfl

private lemma matrixEuclidEquiv_inner {n m : Type*} [Fintype n] [Fintype m]
    (A B : Matrix n m ℝ) :
    inner ℝ (matrixEuclidEquiv n m A) (matrixEuclidEquiv n m B) = inner ℝ A B := by
  rw [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [matrixEuclidEquiv, mul_comm]

private lemma hasSubdiffLojasiewiczAt_comp_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {ψ : F → EReal} {x : E} {θ : ℝ}
    (h : VariationalAnalysis.HasSubdiffLojasiewiczAt ψ (e x) θ) :
    VariationalAnalysis.HasSubdiffLojasiewiczAt (fun y : E ↦ ψ (e y)) x θ := by
  rcases VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm.mp h with
    ⟨hθ, hbot, htop, V, hV, η, hη, c, hc, hkl⟩
  rw [VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
  refine ⟨hθ, hbot, htop, e ⁻¹' V, e.continuous.continuousAt.preimage_mem_nhds hV,
    η, hη, c, hc, fun y hyV hybot hytop hyval ξ hξ ↦ ?_⟩
  let eInvCLM : F →L[ℝ] E := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let ξ' : F →L[ℝ] ℝ := ξ.comp eInvCLM
  have hnorm_le : ‖ξ'‖ ≤ ‖ξ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) fun w ↦ ?_
    have hξ'_apply : ξ' w = ξ (e.symm w) := rfl
    calc ‖ξ' w‖ = ‖ξ (e.symm w)‖ := by rw [hξ'_apply]
      _ ≤ ‖ξ‖ * ‖e.symm w‖ := ξ.le_opNorm _
      _ = ‖ξ‖ * ‖w‖ := by rw [e.symm.norm_map]
  have hξ'_mem : ξ' ∈ VariationalAnalysis.limitingSubdiff ψ (e y) := by
    rcases VariationalAnalysis.mem_limitingSubdiff_iff.mp hξ with
      ⟨hbot_y, htop_y, u, ηseq, hfrechet, hu_lim, hval_lim, hη_lim⟩
    refine VariationalAnalysis.mem_limitingSubdiff_iff.mpr
      ⟨hbot_y, htop_y, fun k ↦ e (u k), fun k ↦ (ηseq k).comp eInvCLM,
        fun k ↦ ?_, (e.continuous.tendsto y).comp hu_lim, hval_lim, ?_⟩
    · rcases VariationalAnalysis.mem_frechetSubdiff_iff.mp (hfrechet k) with ⟨hb_k, ht_k, hsub_k⟩
      refine VariationalAnalysis.mem_frechetSubdiff_iff.mpr
        ⟨hb_k, ht_k, fun ε hε ↦ ?_⟩
      have htend : Tendsto e.symm (𝓝 (e (u k))) (𝓝 (u k)) := by
        simpa only [e.symm_apply_apply] using e.symm.continuous.tendsto (e (u k))
      filter_upwards [htend (hsub_k ε hε)] with w hw
      have hw' := hw
      rw [Set.mem_preimage, Set.mem_ofPred_eq] at hw'
      have hdiff : e.symm w - u k = e.symm (w - e (u k)) := by
        rw [map_sub, e.symm_apply_apply]
      have hnorm_eq : ‖e.symm w - u k‖ = ‖w - e (u k)‖ := by
        rw [hdiff, e.symm.norm_map]
      rw [e.apply_symm_apply, hnorm_eq] at hw'
      simpa only [ContinuousLinearMap.comp_apply, eInvCLM, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, hdiff] using hw'
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (tendsto_iff_norm_sub_tendsto_zero.mp hη_lim)
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
      have hdiff_apply : ((ηseq k).comp eInvCLM - ξ') w = (ηseq k - ξ) (e.symm w) := rfl
      calc ‖((ηseq k).comp eInvCLM - ξ') w‖ = ‖(ηseq k - ξ) (e.symm w)‖ := by rw [hdiff_apply]
        _ ≤ ‖ηseq k - ξ‖ * ‖e.symm w‖ := (ηseq k - ξ).le_opNorm _
        _ = ‖ηseq k - ξ‖ * ‖w‖ := by rw [e.symm.norm_map]
  exact (hkl (e y) hyV hybot hytop hyval ξ' hξ'_mem).trans hnorm_le

end MatrixEuclidHelpers

section IndicatorAndLojasiewicz
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private noncomputable def euclidTwoGramianCLM (A : Matrix n n ℝ) (T : ℝ) :
    EuclideanSpace ℝ (n × m) →L[ℝ] EuclideanSpace ℝ (n × m) :=
  let e := matrixEuclidEquiv n m
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ e ((2 : ℝ) • (gramianKernel A T * e.symm v))
      map_add' := fun v₁ v₂ ↦ by rw [map_add, Matrix.mul_add, smul_add, map_add]
      map_smul' := fun c v ↦ by
        simp [map_smul, Matrix.mul_smul, smul_comm (2 : ℝ) c] }

private lemma euclidTwoGramianCLM_selfAdjoint (A : Matrix n n ℝ) (T : ℝ)
    (u v : EuclideanSpace ℝ (n × m)) :
    inner ℝ (euclidTwoGramianCLM (m := m) A T u) v =
      inner ℝ u (euclidTwoGramianCLM (m := m) A T v) := by
  let e := matrixEuclidEquiv n m
  have hu : u = e (e.symm u) := (e.apply_symm_apply u).symm
  have hv : v = e (e.symm v) := (e.apply_symm_apply v).symm
  have happly : ∀ w : EuclideanSpace ℝ (n × m),
      euclidTwoGramianCLM (m := m) A T w = e ((2 : ℝ) • (gramianKernel A T * e.symm w)) :=
    fun _ ↦ rfl
  calc inner ℝ (euclidTwoGramianCLM (m := m) A T u) v
      = inner ℝ (e ((2 : ℝ) • (gramianKernel A T * e.symm u))) (e (e.symm v)) := by
          rw [happly u]; conv_lhs => rw [hv]
    _ = inner ℝ ((2 : ℝ) • (gramianKernel A T * e.symm u)) (e.symm v) :=
          matrixEuclidEquiv_inner _ _
    _ = inner ℝ (e.symm u) ((2 : ℝ) • (gramianKernel A T * e.symm v)) := by
          rw [frobenius_inner_smul_left, gramianKernel_mul_selfAdjoint, ← inner_smul_right]
          simp [two_smul, inner_add_right]
    _ = inner ℝ (e (e.symm u)) (e ((2 : ℝ) • (gramianKernel A T * e.symm v))) :=
          (matrixEuclidEquiv_inner _ _).symm
    _ = inner ℝ u (euclidTwoGramianCLM (m := m) A T v) := by
          rw [happly v]; conv_rhs => rw [hu]

private lemma selfAdjointQuad_euclidTwoGramianCLM_eq (A : Matrix n n ℝ) (T : ℝ)
    (v : EuclideanSpace ℝ (n × m)) :
    VariationalAnalysis.selfAdjointQuad (euclidTwoGramianCLM (m := m) A T) 0 0 v =
      controllabilityObj A T ((matrixEuclidEquiv n m).symm v) := by
  let e := matrixEuclidEquiv n m
  rw [VariationalAnalysis.selfAdjointQuad_def, controllabilityObj_eq_frobenius_inner]
  have hv : v = e (e.symm v) := (e.apply_symm_apply v).symm
  have happly : euclidTwoGramianCLM (m := m) A T v =
      e ((2 : ℝ) • (gramianKernel A T * e.symm v)) := rfl
  have hinn : inner ℝ v (euclidTwoGramianCLM (m := m) A T v) =
      inner ℝ (e.symm v) ((2 : ℝ) • (gramianKernel A T * e.symm v)) := by
    calc inner ℝ v (euclidTwoGramianCLM (m := m) A T v)
        = inner ℝ (e (e.symm v)) (e ((2 : ℝ) • (gramianKernel A T * e.symm v))) := by
            rw [← hv, happly]
      _ = inner ℝ (e.symm v) ((2 : ℝ) • (gramianKernel A T * e.symm v)) :=
            matrixEuclidEquiv_inner _ _
  rw [hinn, inner_zero_left, add_zero, add_zero, two_smul, inner_add_right]; ring

omit [DecidableEq n] in
private lemma isConvexPolyhedron_image_matrixEuclidEquiv {S : Set (Matrix n m ℝ)}
    (hS : TauCeti.IsConvexPolyhedron S) :
    TauCeti.IsConvexPolyhedron ((matrixEuclidEquiv n m) '' S) := by
  let e := matrixEuclidEquiv n m
  let eInvAff : EuclideanSpace ℝ (n × m) →ᴬ[ℝ] Matrix n m ℝ :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.toContinuousAffineMap
  have himg : (e '' S) = eInvAff ⁻¹' S := by
    ext v
    refine ⟨?_, fun hv ↦ ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
    rintro ⟨B, hB, rfl⟩
    change e.symm (e B) ∈ S
    rwa [e.symm_apply_apply]
  rw [himg]
  exact hS.preimage eInvAff

/-- `problem1ERealObj A T s` is lower semicontinuous and never takes `⊥`. -/
theorem lowerSemicontinuous_and_ne_bot_problem1ERealObj (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) :
    LowerSemicontinuous (problem1ERealObj (m := m) A T s) ∧
      ∀ B : Matrix n m ℝ, problem1ERealObj A T s B ≠ ⊥ := by
  refine ⟨?_, fun B ↦ VariationalAnalysis.charIndicator_add_coe_ne_bot _ _ B⟩
  have hcomp := isCompact_sparseBall_inter_symUnitBox (n := n) (m := m) s
  let e := matrixEuclidEquiv n m
  have hlsc_euclid : LowerSemicontinuous
      (fun v : EuclideanSpace ℝ (n × m) ↦ problem1ERealObj A T s (e.symm v)) := by
    have heq : (fun v : EuclideanSpace ℝ (n × m) ↦ problem1ERealObj A T s (e.symm v)) =
        fun v ↦ VariationalAnalysis.charIndicator (e '' (sparseBall n m s ∩ symUnitBox n m)) v +
          (VariationalAnalysis.selfAdjointQuad
            (euclidTwoGramianCLM (m := m) A T) 0 0 v : EReal) := by
      ext v
      have hmem_iff : e.symm v ∈ sparseBall n m s ∩ symUnitBox n m ↔
          v ∈ e '' (sparseBall n m s ∩ symUnitBox n m) :=
        ⟨fun hv ↦ ⟨e.symm v, hv, e.apply_symm_apply v⟩, by
          rintro ⟨B, hB, rfl⟩; rwa [e.symm_apply_apply]⟩
      rw [problem1ERealObj_def, selfAdjointQuad_euclidTwoGramianCLM_eq]
      by_cases hv : v ∈ e '' (sparseBall n m s ∩ symUnitBox n m)
      · rw [VariationalAnalysis.charIndicator_of_mem (hmem_iff.mpr hv),
          VariationalAnalysis.charIndicator_of_mem hv]
      · rw [VariationalAnalysis.charIndicator_of_notMem (mt hmem_iff.mp hv),
          VariationalAnalysis.charIndicator_of_notMem hv]
    rw [heq]
    exact VariationalAnalysis.lowerSemicontinuous_charIndicator_add_selfAdjointQuad
      (hcomp.image e.continuous).isClosed (euclidTwoGramianCLM (m := m) A T) 0 0
  have he_cont : Continuous (e : Matrix n m ℝ → EuclideanSpace ℝ (n × m)) :=
    (WithLp.linearEquiv 2 ℝ (n × m → ℝ)).symm.toContinuousLinearMap.continuous.comp
      (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))
  simpa only [Function.comp_def, e.symm_apply_apply] using hlsc_euclid.comp he_cont

/-- `problem2ERealObj A T s` is lower semicontinuous and never takes `⊥`. -/
theorem lowerSemicontinuous_and_ne_bot_problem2ERealObj (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) :
    LowerSemicontinuous (problem2ERealObj (m := m) A T s) ∧
      ∀ B : Matrix n m ℝ, problem2ERealObj A T s B ≠ ⊥ := by
  refine ⟨?_, fun B ↦ VariationalAnalysis.charIndicator_add_coe_ne_bot _ _ B⟩
  have hcomp := isCompact_sparseBall_inter_nonnegUnitBox (n := n) (m := m) s
  let e := matrixEuclidEquiv n m
  have hlsc_euclid : LowerSemicontinuous
      (fun v : EuclideanSpace ℝ (n × m) ↦ problem2ERealObj A T s (e.symm v)) := by
    have heq : (fun v : EuclideanSpace ℝ (n × m) ↦ problem2ERealObj A T s (e.symm v)) =
        fun v ↦ VariationalAnalysis.charIndicator
            (e '' (sparseBall n m s ∩ nonnegUnitBox n m)) v +
          (VariationalAnalysis.selfAdjointQuad
            (euclidTwoGramianCLM (m := m) A T) 0 0 v : EReal) := by
      ext v
      have hmem_iff : e.symm v ∈ sparseBall n m s ∩ nonnegUnitBox n m ↔
          v ∈ e '' (sparseBall n m s ∩ nonnegUnitBox n m) :=
        ⟨fun hv ↦ ⟨e.symm v, hv, e.apply_symm_apply v⟩, by
          rintro ⟨B, hB, rfl⟩; rwa [e.symm_apply_apply]⟩
      rw [problem2ERealObj_def, selfAdjointQuad_euclidTwoGramianCLM_eq]
      by_cases hv : v ∈ e '' (sparseBall n m s ∩ nonnegUnitBox n m)
      · rw [VariationalAnalysis.charIndicator_of_mem (hmem_iff.mpr hv),
          VariationalAnalysis.charIndicator_of_mem hv]
      · rw [VariationalAnalysis.charIndicator_of_notMem (mt hmem_iff.mp hv),
          VariationalAnalysis.charIndicator_of_notMem hv]
    rw [heq]
    exact VariationalAnalysis.lowerSemicontinuous_charIndicator_add_selfAdjointQuad
      (hcomp.image e.continuous).isClosed (euclidTwoGramianCLM (m := m) A T) 0 0
  have he_cont : Continuous (e : Matrix n m ℝ → EuclideanSpace ℝ (n × m)) :=
    (WithLp.linearEquiv 2 ℝ (n × m → ℝ)).symm.toContinuousLinearMap.continuous.comp
      (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))
  simpa only [Function.comp_def, e.symm_apply_apply] using hlsc_euclid.comp he_cont

/-- Subdifferential Łojasiewicz property with exponent `1 / 2` at every feasible point of Problem 1
(`I_{Z_s ∩ W} + h`, lines 840–852). -/
theorem hasSubdiffLojasiewiczAt_problem1ERealObj (A : Matrix n n ℝ) (T : ℝ) (s : ℕ)
    {BStar : Matrix n m ℝ} (hBStar : BStar ∈ sparseBall n m s ∩ symUnitBox n m) :
    VariationalAnalysis.HasSubdiffLojasiewiczAt (problem1ERealObj A T s) BStar (1 / 2) := by
  let e := matrixEuclidEquiv n m
  have heq : (fun v : EuclideanSpace ℝ (n × m) ↦ problem1ERealObj A T s (e.symm v)) =
      fun v ↦ VariationalAnalysis.charIndicator
        (⋃ S ∈ supportPatternsUpTo n m s,
          (e '' (zeroCoordSubspace n m (S : Set (n × m))ᶜ ∩ symUnitBox n m))) v +
        (VariationalAnalysis.selfAdjointQuad (euclidTwoGramianCLM (m := m) A T) 0 0 v : EReal) := by
    ext v
    have hmem_iff : e.symm v ∈ sparseBall n m s ∩ symUnitBox n m ↔
        v ∈ ⋃ S ∈ supportPatternsUpTo n m s,
          (e '' (zeroCoordSubspace n m (S : Set (n × m))ᶜ ∩ symUnitBox n m)) := by
      rw [sparseBall_inter_symUnitBox_eq_biUnion, Set.mem_iUnion₂, Set.mem_iUnion₂]
      refine ⟨fun ⟨S, hS, hvS⟩ ↦ ⟨S, hS, e.symm v, hvS, e.apply_symm_apply v⟩, ?_⟩
      rintro ⟨S, hS, B, hBS, rfl⟩
      refine ⟨S, hS, ?_⟩
      rwa [e.symm_apply_apply]
    rw [problem1ERealObj_def, selfAdjointQuad_euclidTwoGramianCLM_eq]
    by_cases hv : v ∈ ⋃ S ∈ supportPatternsUpTo n m s,
        (e '' (zeroCoordSubspace n m (S : Set (n × m))ᶜ ∩ symUnitBox n m))
    · rw [VariationalAnalysis.charIndicator_of_mem (hmem_iff.mpr hv),
        VariationalAnalysis.charIndicator_of_mem hv]
    · rw [VariationalAnalysis.charIndicator_of_notMem (mt hmem_iff.mp hv),
        VariationalAnalysis.charIndicator_of_notMem hv]
  have hloj_euclid : VariationalAnalysis.HasSubdiffLojasiewiczAt
      (fun v : EuclideanSpace ℝ (n × m) ↦ problem1ERealObj A T s (e.symm v)) (e BStar) (1 / 2) := by
    rw [heq]
    refine
    VariationalAnalysis.hasSubdiffLojasiewiczAt_charIndicator_biUnion_polyhedron_add_selfAdjointQuad
      (fun S _ ↦ isConvexPolyhedron_image_matrixEuclidEquiv
        (isConvexPolyhedron_zeroCoordSubspace_inter_symUnitBox _))
      (euclidTwoGramianCLM_selfAdjoint A T) ?_
    rw [sparseBall_inter_symUnitBox_eq_biUnion, Set.mem_iUnion₂] at hBStar
    obtain ⟨S, hS, hBStarS⟩ := hBStar
    exact Set.mem_iUnion₂.mpr ⟨S, hS, BStar, hBStarS, rfl⟩
  simpa only [e.symm_apply_apply] using
    hasSubdiffLojasiewiczAt_comp_linearIsometryEquiv e hloj_euclid

/-- Global subdifferential KL property of `problem1ERealObj A T s` (`\label{Sec3}`, line 832). -/
theorem isSubdiffKLFun_problem1ERealObj (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) :
    VariationalAnalysis.IsSubdiffKLFun (problem1ERealObj (m := m) A T s) :=
  fun _ ⟨_, hξ⟩ ↦ (hasSubdiffLojasiewiczAt_problem1ERealObj A T s
    (by_contra fun hnot ↦ VariationalAnalysis.ne_top_of_mem_limitingSubdiff hξ
      (by simp [problem1ERealObj_def, VariationalAnalysis.charIndicator_of_notMem hnot]))
    ).hasLocalSubdiffKLAt

/-- Subdifferential Łojasiewicz property with exponent `1 / 2` at every feasible point of Problem 2
(`I_{Z_s ∩ W_{[0,1]}} + h`, lines 840–852). -/
theorem hasSubdiffLojasiewiczAt_problem2ERealObj (A : Matrix n n ℝ) (T : ℝ) (s : ℕ)
    {BStar : Matrix n m ℝ} (hBStar : BStar ∈ sparseBall n m s ∩ nonnegUnitBox n m) :
    VariationalAnalysis.HasSubdiffLojasiewiczAt (problem2ERealObj A T s) BStar (1 / 2) := by
  let e := matrixEuclidEquiv n m
  have heq : (fun v : EuclideanSpace ℝ (n × m) ↦ problem2ERealObj A T s (e.symm v)) =
      fun v ↦ VariationalAnalysis.charIndicator
        (⋃ S ∈ supportPatternsUpTo n m s,
          (e '' (zeroCoordSubspace n m (S : Set (n × m))ᶜ ∩ nonnegUnitBox n m))) v +
        (VariationalAnalysis.selfAdjointQuad (euclidTwoGramianCLM (m := m) A T) 0 0 v : EReal) := by
    ext v
    have hmem_iff : e.symm v ∈ sparseBall n m s ∩ nonnegUnitBox n m ↔
        v ∈ ⋃ S ∈ supportPatternsUpTo n m s,
          (e '' (zeroCoordSubspace n m (S : Set (n × m))ᶜ ∩ nonnegUnitBox n m)) := by
      rw [sparseBall_inter_nonnegUnitBox_eq_biUnion, Set.mem_iUnion₂, Set.mem_iUnion₂]
      refine ⟨fun ⟨S, hS, hvS⟩ ↦ ⟨S, hS, e.symm v, hvS, e.apply_symm_apply v⟩, ?_⟩
      rintro ⟨S, hS, B, hBS, rfl⟩
      refine ⟨S, hS, ?_⟩
      rwa [e.symm_apply_apply]
    rw [problem2ERealObj_def, selfAdjointQuad_euclidTwoGramianCLM_eq]
    by_cases hv : v ∈ ⋃ S ∈ supportPatternsUpTo n m s,
        (e '' (zeroCoordSubspace n m (S : Set (n × m))ᶜ ∩ nonnegUnitBox n m))
    · rw [VariationalAnalysis.charIndicator_of_mem (hmem_iff.mpr hv),
        VariationalAnalysis.charIndicator_of_mem hv]
    · rw [VariationalAnalysis.charIndicator_of_notMem (mt hmem_iff.mp hv),
        VariationalAnalysis.charIndicator_of_notMem hv]
  have hloj_euclid : VariationalAnalysis.HasSubdiffLojasiewiczAt
      (fun v : EuclideanSpace ℝ (n × m) ↦ problem2ERealObj A T s (e.symm v)) (e BStar) (1 / 2) := by
    rw [heq]
    refine
    VariationalAnalysis.hasSubdiffLojasiewiczAt_charIndicator_biUnion_polyhedron_add_selfAdjointQuad
      (fun S _ ↦ isConvexPolyhedron_image_matrixEuclidEquiv
        (isConvexPolyhedron_zeroCoordSubspace_inter_nonnegUnitBox _))
      (euclidTwoGramianCLM_selfAdjoint A T) ?_
    rw [sparseBall_inter_nonnegUnitBox_eq_biUnion, Set.mem_iUnion₂] at hBStar
    obtain ⟨S, hS, hBStarS⟩ := hBStar
    exact Set.mem_iUnion₂.mpr ⟨S, hS, BStar, hBStarS, rfl⟩
  simpa only [e.symm_apply_apply] using
    hasSubdiffLojasiewiczAt_comp_linearIsometryEquiv e hloj_euclid

/-- Global subdifferential KL property of `problem2ERealObj A T s` (`\label{Sec3}`, line 832). -/
theorem isSubdiffKLFun_problem2ERealObj (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) :
    VariationalAnalysis.IsSubdiffKLFun (problem2ERealObj (m := m) A T s) :=
  fun _ ⟨_, hξ⟩ ↦ (hasSubdiffLojasiewiczAt_problem2ERealObj A T s
    (by_contra fun hnot ↦ VariationalAnalysis.ne_top_of_mem_limitingSubdiff hξ
      (by simp [problem2ERealObj_def, VariationalAnalysis.charIndicator_of_notMem hnot]))
    ).hasLocalSubdiffKLAt

end IndicatorAndLojasiewicz

/-! ### 3. General Finite-Dimensional Projected-Gradient KL R-Linear Convergence -/

section AbstractProjectedGradientKL
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma apply_sub_apply_le_inner_add_half_mul_norm_sq
    {f : E → ℝ} {f' : E → E} {L : ℝ}
    (hf_grad : ∀ x, HasGradientAt f (f' x) x)
    (hf_lip : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (u v : E) :
    f v ≤ f u + inner ℝ (f' u) (v - u) + (L / 2) * ‖v - u‖ ^ 2 := by
  let d : E := v - u
  let ψ : ℝ → ℝ := fun s ↦ f (u + s • d) - f u - s * inner ℝ (f' u) d - (L / 2) * s ^ 2 * ‖d‖ ^ 2
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ
      (inner ℝ (f' (u + s • d) - f' u) d - L * s * ‖d‖ ^ 2) s := fun s ↦ by
    have hline : HasDerivAt (fun τ : ℝ ↦ u + τ • d) d s := by
      simpa using ((hasDerivAt_id s).smul_const d).const_add u
    have hcomp := (hf_grad (u + s • d)).hasFDerivAt.comp_hasDerivAt s hline
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ * inner ℝ (f' u) d) (1 * inner ℝ (f' u) d) s :=
      (hasDerivAt_id s).mul_const _
    have hquad : HasDerivAt (fun τ : ℝ ↦ (L / 2) * τ ^ 2 * ‖d‖ ^ 2)
        ((L / 2) * (2 * s ^ 1) * ‖d‖ ^ 2) s :=
      ((hasDerivAt_pow 2 s).const_mul (L / 2)).mul_const _
    refine (((hcomp.sub_const (f u)).sub hlin).sub hquad).congr_deriv ?_
    simp only [InnerProductSpace.toDual_apply_apply, one_mul, pow_one, inner_sub_left]
    ring
  have hanti : AntitoneOn ψ (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hψ_deriv s).deriv]
        have hs_nn : 0 ≤ s := (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ hs).1.le
        have hcs : inner ℝ (f' (u + s • d) - f' u) d ≤ (L * s) * ‖d‖ ^ 2 := by
          calc inner ℝ (f' (u + s • d) - f' u) d
              ≤ ‖f' (u + s • d) - f' u‖ * ‖d‖ := real_inner_le_norm _ _
            _ ≤ (L * ‖(u + s • d) - u‖) * ‖d‖ :=
                mul_le_mul_of_nonneg_right (hf_lip _ _) (norm_nonneg d)
            _ = (L * s) * ‖d‖ ^ 2 := by
                rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_nn]; ring
        linarith)
  have h10 := hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = f v - f u - inner ℝ (f' u) (v - u) - (L / 2) * ‖v - u‖ ^ 2 := by
    simp [ψ, d, add_sub_cancel]
  linarith

private lemma projGrad_step_sufficient_decrease_and_relative_error
    {C : Set E} {f : E → ℝ} {f' : E → E} {L t : ℝ} (hL_nn : 0 ≤ L) (ht : L < t)
    (hf_grad : ∀ x, HasGradientAt f (f' x) x)
    (hf_lip : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    {xk xk1 : E} (hxk : xk ∈ C) (hxk1 : xk1 ∈ C)
    (hmin : ∀ y ∈ C, ‖xk1 - (xk - (1 / t) • f' xk)‖ ^ 2 ≤ ‖y - (xk - (1 / t) • f' xk)‖ ^ 2) :
    (f xk1 + ((t - L) / 2) * ‖xk1 - xk‖ ^ 2 ≤ f xk) ∧
      (InnerProductSpace.toDual ℝ E (f' xk1 - f' xk - t • (xk1 - xk)) ∈
        VariationalAnalysis.limitingSubdiff
          (fun y ↦ VariationalAnalysis.charIndicator C y + (f y : EReal)) xk1 ∧
        ‖InnerProductSpace.toDual ℝ E (f' xk1 - f' xk - t • (xk1 - xk))‖ ≤
          (L + t) * ‖xk1 - xk‖) := by
  have ht_pos : 0 < t := lt_of_le_of_lt hL_nn ht
  have hproj_sq := hmin xk hxk
  rw [sub_sub_cancel] at hproj_sq
  have hexpand : ‖xk1 - (xk - (1 / t) • f' xk)‖ ^ 2 =
      ‖xk1 - xk‖ ^ 2 + (2 / t) * inner ℝ (f' xk) (xk1 - xk) + ‖(1 / t) • f' xk‖ ^ 2 := by
    rw [show xk1 - (xk - (1 / t) • f' xk) = (xk1 - xk) + (1 / t) • f' xk by abel,
      norm_add_sq_real, inner_smul_right, real_inner_comm (xk1 - xk) (f' xk)]; ring
  rw [hexpand] at hproj_sq
  have hinner_le : inner ℝ (f' xk) (xk1 - xk) + (t / 2) * ‖xk1 - xk‖ ^ 2 ≤ 0 := by
    have h1 : ‖xk1 - xk‖ ^ 2 + (2 / t) * inner ℝ (f' xk) (xk1 - xk) ≤ 0 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ t / 2)
    have hmul : (t / 2) * (‖xk1 - xk‖ ^ 2 + (2 / t) * inner ℝ (f' xk) (xk1 - xk)) =
        inner ℝ (f' xk) (xk1 - xk) + (t / 2) * ‖xk1 - xk‖ ^ 2 := by
      field_simp [ht_pos.ne']; ring
    linarith
  have hdesc := apply_sub_apply_le_inner_add_half_mul_norm_sq hf_grad hf_lip xk xk1
  refine ⟨by linarith, ?_, ?_⟩
  · let z₀ : E := xk - (1 / t) • f' xk
    let q : E → ℝ := fun y ↦ (t / 2) * ‖y - z₀‖ ^ 2
    have hq_eq_inner : q = fun y : E ↦ (t / 2) * inner ℝ (y - z₀) (y - z₀) :=
      funext fun y ↦ by dsimp only [q]; rw [real_inner_self_eq_norm_sq]
    have hq_contDiff : ContDiff ℝ 1 q := by
      rw [hq_eq_inner]
      exact (contDiff_const (𝕜 := ℝ)).mul
        ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).contDiff.comp
          ((contDiff_id.sub contDiff_const).prodMk (contDiff_id.sub contDiff_const)))
    have hq_fderiv : ∀ y : E, HasFDerivAt q (InnerProductSpace.toDual ℝ E (t • (y - z₀))) y := by
      intro y
      have hsub : HasFDerivAt (fun w : E ↦ w - z₀) (ContinuousLinearMap.id ℝ E) y :=
        (hasFDerivAt_id y).sub_const z₀
      have hinn : HasFDerivAt (fun w : E ↦ inner ℝ (w - z₀) (w - z₀))
          ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).deriv (y - z₀, y - z₀) ∘L
            ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))) y := by
        simpa [Function.comp_def] using
          ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).hasFDerivAt (y - z₀, y - z₀)).comp y
            (hsub.prodMk hsub)
      rw [hq_eq_inner]
      refine (hinn.const_mul (t / 2)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
      rw [real_inner_comm (y - z₀) v]; ring
    have h0_sub : (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
        (fun y ↦ VariationalAnalysis.charIndicator C y + (q y : EReal)) xk1 := by
      refine VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
        (VariationalAnalysis.charIndicator_add_coe_ne_bot _ _ _)
        (by simp [VariationalAnalysis.charIndicator_of_mem hxk1])
        (Eventually.of_forall fun y ↦ ?_)
      simp only [VariationalAnalysis.charIndicator_of_mem hxk1, zero_add]
      by_cases hyC : y ∈ C
      · simp only [VariationalAnalysis.charIndicator_of_mem hyC, zero_add, EReal.coe_le_coe_iff, q]
        exact mul_le_mul_of_nonneg_left (hmin y hyC) (by positivity)
      · rw [VariationalAnalysis.charIndicator_of_notMem hyC, EReal.top_add_coe]; exact le_top
    have hq_eq : fderiv ℝ q xk1 = InnerProductSpace.toDual ℝ E (t • (xk1 - z₀)) :=
      (hq_fderiv xk1).fderiv
    rw [(VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hq_contDiff.contDiffAt),
      hq_eq] at h0_sub
    have hf_contDiff : ContDiff ℝ 1 f := by
      rw [contDiff_one_iff_fderiv]
      refine ⟨fun y ↦ (hf_grad y).differentiableAt, ?_⟩
      have heq : fderiv ℝ f = fun y ↦ InnerProductSpace.toDual ℝ E (f' y) :=
        funext fun y ↦ (hf_grad y).hasFDerivAt.fderiv
      rw [heq]
      refine (InnerProductSpace.toDual ℝ E).continuous.comp
        (LipschitzWith.of_dist_le_mul (K := ⟨L, hL_nn⟩) fun x y ↦ ?_).continuous
      rw [dist_eq_norm, dist_eq_norm]; exact hf_lip x y
    rw [VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hf_contDiff.contDiffAt,
      (hf_grad xk1).hasFDerivAt.fderiv]
    convert h0_sub using 1
    ext v
    have htz : t • (xk1 - z₀) = t • (xk1 - xk) + f' xk := by
      have hsub_eq : xk1 - z₀ = (xk1 - xk) + (1 / t) • f' xk := by dsimp only [z₀]; abel
      rw [hsub_eq, smul_add, smul_smul, mul_one_div_cancel ht_pos.ne', one_smul]
    simp only [sub_apply, zero_apply, InnerProductSpace.toDual_apply_apply, htz,
      inner_sub_left, inner_add_left]
    ring
  · rw [(InnerProductSpace.toDual ℝ E).norm_map]
    calc ‖f' xk1 - f' xk - t • (xk1 - xk)‖
        ≤ ‖f' xk1 - f' xk‖ + ‖t • (xk1 - xk)‖ := norm_sub_le _ _
      _ ≤ L * ‖xk1 - xk‖ + t * ‖xk1 - xk‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          exact add_le_add_left (hf_lip xk1 xk) _
      _ = (L + t) * ‖xk1 - xk‖ := by ring

omit [FiniteDimensional ℝ E] in
private lemma rLinear_of_lojasiewicz_half_and_summable
    {φ : E → EReal} {x : ℕ → E} {w : ℕ → E →L[ℝ] ℝ} {xStar : E} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hloj : VariationalAnalysis.HasSubdiffLojasiewiczAt φ xStar (1 / 2))
    (hx : Tendsto x atTop (𝓝 xStar))
    (hφ_lim : Tendsto (fun k ↦ (φ (x k)).toReal) atTop (𝓝 (φ xStar).toReal))
    (hbot : ∀ k ≥ 1, φ (x k) ≠ ⊥) (htop : ∀ k ≥ 1, φ (x k) ≠ ⊤)
    (hdec : ∀ k ≥ 1, a * ‖x (k + 1) - x k‖ ^ 2 ≤ (φ (x k)).toReal - (φ (x (k + 1))).toReal)
    (hw : ∀ k ≥ 1, w k ∈ VariationalAnalysis.limitingSubdiff φ (x k))
    (hw_norm : ∀ k ≥ 1, ‖w k‖ ≤ b * ‖x k - x (k - 1)‖)
    (hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖)) :
    Optimization.ConvergesRLinearlyTo x xStar := by
  let e : ℕ → ℝ := fun k ↦ (φ (x k)).toReal - (φ xStar).toReal
  have he_anti : ∀ k ≥ 1, e (k + 1) ≤ e k := fun k hk ↦ by
    dsimp only [e]; linarith [hdec k hk, mul_nonneg ha.le (sq_nonneg ‖x (k + 1) - x k‖)]
  have he_lim : Tendsto e atTop (𝓝 0) := by
    simpa [e, sub_self] using hφ_lim.sub (tendsto_const_nhds (x := (φ xStar).toReal))
  have he_nn : ∀ k ≥ 1, 0 ≤ e k := fun k hk ↦ by
    refine le_of_tendsto (b := e k) he_lim ?_
    filter_upwards [eventually_ge_atTop k] with j hj
    have he_mono : ∀ d : ℕ, e (k + d) ≤ e k := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc]
        exact (he_anti (k + d) (hk.trans (Nat.le_add_right k d))).trans ih
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact he_mono d
  by_cases hzero : ∃ k₀ ≥ 1, e k₀ = 0
  · obtain ⟨k₀, hk₀1, he0⟩ := hzero
    have he_shift0 : ∀ d : ℕ, e (k₀ + d) = 0 := fun d ↦ by
      induction d with
      | zero => simpa using he0
      | succ d ih =>
        rw [← Nat.add_assoc]
        exact le_antisymm ((he_anti (k₀ + d) (hk₀1.trans (Nat.le_add_right k₀ d))).trans ih.le)
          (he_nn (k₀ + d + 1) (hk₀1.trans (Nat.le_add_right k₀ (d + 1))))
    have he_eq0 : ∀ k ≥ k₀, e k = 0 := fun k hk ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; exact he_shift0 d
    have hx_const : ∀ k ≥ k₀, x k = xStar := by
      have hstep0 : ∀ k ≥ k₀, x (k + 1) = x k := fun k hk ↦ by
        have h1 := hdec k (hk₀1.trans hk)
        have h2 : e k - e (k + 1) = 0 := by
          rw [he_eq0 k hk, he_eq0 (k + 1) (hk.trans (Nat.le_succ k)), sub_self]
        dsimp only [e] at h2
        have hsq0 : ‖x (k + 1) - x k‖ ^ 2 ≤ 0 :=
          nonpos_of_mul_nonpos_right (by linarith) ha
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))
      have hfix : ∀ d : ℕ, x (k₀ + d) = x k₀ := fun d ↦ by
        induction d with
        | zero => rfl
        | succ d ih => rw [← Nat.add_assoc, hstep0 (k₀ + d) (Nat.le_add_right k₀ d), ih]
      have hx_eq : xStar = x k₀ :=
        tendsto_nhds_unique
          ((hx.comp (tendsto_add_atTop_nat k₀)).congr fun d ↦ by
            change x (d + k₀) = x k₀; rw [Nat.add_comm, hfix d])
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ x k₀) atTop (𝓝 (x k₀)))
      intro k hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; exact (hfix d).trans hx_eq.symm
    rw [Optimization.convergesRLinearlyTo_iff]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, zero_lt_one, k₀, fun k hk ↦ ?_⟩
    rw [hx_const k hk, dist_self]; positivity
  · push Not at hzero
    have he_pos : ∀ k ≥ 1, 0 < e k := fun k hk ↦ lt_of_le_of_ne (he_nn k hk) (Ne.symm (hzero k hk))
    rcases VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm.mp hloj with
      ⟨_, _, _, U, hU, η, hη, c, hc, hkl⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hx hU)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp he_lim η hη
    let N : ℕ := max 1 (max N₁ N₂)
    have hN1 : 1 ≤ N := le_max_left _ _
    have hN_U : ∀ k ≥ N, x k ∈ U := fun k hk ↦
      hN₁ k ((le_max_left _ _).trans ((le_max_right 1 _).trans hk))
    have hN_η : ∀ k ≥ N, e k < η := fun k hk ↦ by
      have h := hN₂ k ((le_max_right _ _).trans ((le_max_right 1 _).trans hk))
      rwa [Real.dist_eq, sub_zero, abs_of_pos (he_pos k (hN1.trans hk))] at h
    let γ : ℝ := (2 * b) / (a * c)
    have hγ_pos : 0 < γ := by positivity
    have hstep_bound : ∀ j ≥ N, 2 * ‖x (j + 1) - x j‖ ≤
        ‖x j - x (j - 1)‖ + γ * (Real.sqrt (e j) - Real.sqrt (e (j + 1))) := by
      intro j hj
      have hj1 : 1 ≤ j := hN1.trans hj
      have hkl_j := hkl (x j) (hN_U j hj) (hbot j hj1) (htop j hj1)
        ⟨by dsimp only [e] at he_pos; linarith [he_pos j hj1],
          by dsimp only [e] at hN_η; linarith [hN_η j hj]⟩ (w j) (hw j hj1)
      rw [← Real.sqrt_eq_rpow] at hkl_j
      have hsqrt_le : Real.sqrt (e j) ≤ (b / c) * ‖x j - x (j - 1)‖ := by
        have h1 : c * Real.sqrt (e j) ≤ b * ‖x j - x (j - 1)‖ := hkl_j.trans (hw_norm j hj1)
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
      have hsq_diff : e j - e (j + 1) =
          (Real.sqrt (e j) - Real.sqrt (e (j + 1))) *
            (Real.sqrt (e j) + Real.sqrt (e (j + 1))) := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (he_nn j hj1),
          Real.sq_sqrt (he_nn (j + 1) (hj1.trans (Nat.le_succ j)))]
      have hsqrt_mono : Real.sqrt (e (j + 1)) ≤ Real.sqrt (e j) :=
        Real.sqrt_le_sqrt (he_anti j hj1)
      have hdec_j : a * ‖x (j + 1) - x j‖ ^ 2 ≤
          (Real.sqrt (e j) - Real.sqrt (e (j + 1))) * (2 * Real.sqrt (e j)) := by
        have hd : a * ‖x (j + 1) - x j‖ ^ 2 ≤ e j - e (j + 1) := by
          dsimp only [e]; linarith [hdec j hj1]
        rw [hsq_diff] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hsqrt_mono))
      have hprod : ‖x (j + 1) - x j‖ ^ 2 ≤
          ‖x j - x (j - 1)‖ * (γ * (Real.sqrt (e j) - Real.sqrt (e (j + 1)))) := by
        have h1 : a * ‖x (j + 1) - x j‖ ^ 2 ≤
            (Real.sqrt (e j) - Real.sqrt (e (j + 1))) * (2 * ((b / c) * ‖x j - x (j - 1)‖)) :=
          hdec_j.trans (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hsqrt_mono))
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha.le)
        have h3 : a⁻¹ * (a * ‖x (j + 1) - x j‖ ^ 2) = ‖x (j + 1) - x j‖ ^ 2 :=
          inv_mul_cancel_left₀ ha.ne' _
        have h4 : a⁻¹ * ((Real.sqrt (e j) - Real.sqrt (e (j + 1))) *
            (2 * ((b / c) * ‖x j - x (j - 1)‖))) =
            ‖x j - x (j - 1)‖ * (γ * (Real.sqrt (e j) - Real.sqrt (e (j + 1)))) := by
          dsimp only [γ]; field_simp [ha.ne', hc.ne']
        linarith
      have hsq_amgm := sq_nonneg (‖x j - x (j - 1)‖ - γ * (Real.sqrt (e j) - Real.sqrt (e (j + 1))))
      have h4sq : (2 * ‖x (j + 1) - x j‖) ^ 2 ≤
          (‖x j - x (j - 1)‖ + γ * (Real.sqrt (e j) - Real.sqrt (e (j + 1)))) ^ 2 := by
        linarith
      exact (abs_le_of_sq_le_sq' h4sq (add_nonneg (norm_nonneg _)
        (mul_nonneg hγ_pos.le (sub_nonneg.mpr hsqrt_mono)))).2
    let Δ : ℕ → ℝ := fun k ↦ ∑' j : ℕ, ‖x (k + j + 1) - x (k + j)‖
    have hΔ_summable : ∀ k : ℕ, Summable (fun j : ℕ ↦ ‖x (k + j + 1) - x (k + j)‖) := fun k ↦ by
      simpa only [Nat.add_right_comm k _ 1, Nat.add_comm k] using (summable_nat_add_iff k).mpr hsum
    have hΔ_succ : ∀ k : ℕ, Δ k = ‖x (k + 1) - x k‖ + Δ (k + 1) := fun k ↦ by
      dsimp only [Δ]
      rw [(hΔ_summable k).tsum_eq_zero_add]
      simp only [Nat.add_zero]
      congr 1
      exact tsum_congr fun j ↦ by ring_nf
    have hΔ_le : ∀ k ≥ N, Δ k ≤ ‖x k - x (k - 1)‖ + γ * Real.sqrt (e k) := by
      intro k hk
      have htel : ∀ M : ℕ, ∑ j ∈ Finset.range M, 2 * ‖x (k + j + 1) - x (k + j)‖ ≤
          (∑ j ∈ Finset.range M, ‖x (k + j) - x (k + j - 1)‖) +
            γ * (Real.sqrt (e k) - Real.sqrt (e (k + M))) := fun M ↦ by
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hst := hstep_bound (k + M) (hk.trans (Nat.le_add_right k M))
          have harg : k + (M + 1) = k + M + 1 := by omega
          rw [harg]
          linarith
      have hshift : ∀ M : ℕ, (∑ j ∈ Finset.range M, ‖x (k + j) - x (k + j - 1)‖) =
          ‖x k - x (k - 1)‖ + (∑ j ∈ Finset.range M, ‖x (k + j + 1) - x (k + j)‖) -
            ‖x (k + M) - x (k + M - 1)‖ := fun M ↦ by
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
          have heq_sub : k + (M + 1) - 1 = k + M := by omega
          have heq_add : k + (M + 1) = k + M + 1 := by omega
          rw [heq_sub, heq_add]; ring
      refine (hΔ_summable k).tsum_le_of_sum_le fun s ↦ ?_
      obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range s
      refine (Finset.sum_le_sum_of_subset_of_nonneg hM fun _ _ _ ↦ norm_nonneg _).trans ?_
      have htelM := htel M
      rw [← Finset.mul_sum, hshift M] at htelM
      have hsqrt_nn : 0 ≤ Real.sqrt (e (k + M)) := Real.sqrt_nonneg _
      have hnorm_nn : 0 ≤ ‖x (k + M) - x (k + M - 1)‖ := norm_nonneg _
      linarith [mul_nonneg hγ_pos.le hsqrt_nn]
    let C : ℝ := 1 + γ * (b / c)
    have hC_pos : 0 < C := by positivity
    have hΔ_rec : ∀ k ≥ N, Δ k ≤ C * (Δ (k - 1) - Δ k) := by
      intro k hk
      have hk1 : 1 ≤ k := hN1.trans hk
      have hkl_k := hkl (x k) (hN_U k hk) (hbot k hk1) (htop k hk1)
        ⟨by dsimp only [e] at he_pos; linarith [he_pos k hk1],
          by dsimp only [e] at hN_η; linarith [hN_η k hk]⟩ (w k) (hw k hk1)
      rw [← Real.sqrt_eq_rpow] at hkl_k
      have hsqrt_le : Real.sqrt (e k) ≤ (b / c) * ‖x k - x (k - 1)‖ := by
        have h1 : c * Real.sqrt (e k) ≤ b * ‖x k - x (k - 1)‖ := hkl_k.trans (hw_norm k hk1)
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
      have hstep_eq : ‖x k - x (k - 1)‖ = Δ (k - 1) - Δ k := by
        have h1 := hΔ_succ (k - 1)
        rw [Nat.sub_add_cancel hk1] at h1; linarith
      have h1 := (hΔ_le k hk).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt_le hγ_pos.le))
      rw [← mul_assoc, ← one_add_mul, hstep_eq] at h1
      exact h1
    let μ : ℝ := C / (1 + C)
    have hμ_pos : 0 < μ := div_pos hC_pos (by linarith)
    have hμ_lt : μ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hΔ_contr : ∀ m : ℕ, Δ (N + m) ≤ μ ^ m * Δ N := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 := hΔ_rec (N + m + 1) (by omega)
        rw [Nat.add_sub_cancel] at h1
        have h2 : (1 + C) * Δ (N + m + 1) ≤ C * Δ (N + m) := by linarith
        have h3 : Δ (N + m + 1) ≤ μ * Δ (N + m) := by
          dsimp only [μ]; rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
        rw [pow_succ', mul_assoc]
        exact h3.trans (mul_le_mul_of_nonneg_left ih hμ_pos.le)
    have hnorm_le_Δ : ∀ k : ℕ, ‖x k - xStar‖ ≤ Δ k := by
      intro k
      have hlim_k : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range M, (x (k + j + 1) - x (k + j)))
          atTop (𝓝 (xStar - x k)) := by
        have htel : ∀ M : ℕ, (∑ j ∈ Finset.range M, (x (k + j + 1) - x (k + j))) =
            x (k + M) - x k := fun M ↦ by
          induction M with
          | zero => simp
          | succ M ih => rw [Finset.sum_range_succ, ih]; abel
        simp_rw [htel]
        exact ((hx.comp (tendsto_add_atTop_nat k)).congr fun M ↦ by simp [Nat.add_comm]).sub
          tendsto_const_nhds
      have hnorm_lim := hlim_k.norm
      rw [norm_sub_rev] at hnorm_lim
      refine le_of_tendsto hnorm_lim (Eventually.of_forall fun M ↦ ?_)
      exact (norm_sum_le _ _).trans
        ((hΔ_summable k).sum_le_tsum (Finset.range M) (fun _ _ ↦ norm_nonneg _))
    have hΔN_nn : 0 ≤ Δ N := tsum_nonneg fun _ ↦ norm_nonneg _
    have hμ_inv_pos : 0 < μ⁻¹ := inv_pos.mpr hμ_pos
    rw [Optimization.convergesRLinearlyTo_iff]
    refine ⟨μ, ⟨hμ_pos, hμ_lt⟩, (Δ N + 1) * μ⁻¹ ^ N, by positivity, N, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [dist_eq_norm]
    calc ‖x (N + m) - xStar‖ ≤ Δ (N + m) := hnorm_le_Δ (N + m)
      _ ≤ μ ^ m * Δ N := hΔ_contr m
      _ ≤ μ ^ m * (Δ N + 1) := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hμ_pos.le _)
      _ = (Δ N + 1) * μ⁻¹ ^ N * μ ^ (N + m) := by
          rw [pow_add, inv_pow]; field_simp [hμ_pos.ne']

/-- **General finite-dimensional projected-gradient KL global and locally R-linear convergence
theorem** (Attouch–Bolte–Svaiter 2013; Bolte–Sabach–Teboulle 2014; Li–Pong 2018):
for a nonempty compact constraint set `C`, a smooth objective `f` with `L`-Lipschitz gradient,
step parameter `t > L`, and any projected-gradient sequence
`x (k + 1) ∈ P_C(x k - (1 / t) ∇f(x k))`, if `I_C + f` is a KL function with Łojasiewicz
exponent `1 / 2` on `C`, then `x` has finite length and converges R-linearly to a stationary
point `xStar ∈ C`. -/
theorem projGrad_kl_rLinear_convergence
    {C : Set E} {f : E → ℝ} {f' : E → E} {L t : ℝ} (_hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    (hL_nn : 0 ≤ L) (ht : L < t)
    (hf_grad : ∀ x, HasGradientAt f (f' x) x)
    (hf_lip : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hkl : VariationalAnalysis.IsSubdiffKLFun
      (fun y ↦ VariationalAnalysis.charIndicator C y + (f y : EReal)))
    (hloj : ∀ z ∈ C, VariationalAnalysis.HasSubdiffLojasiewiczAt
      (fun y ↦ VariationalAnalysis.charIndicator C y + (f y : EReal)) z (1 / 2))
    {x : ℕ → E}
    (hx_step : ∀ k : ℕ, x (k + 1) ∈ C ∧
      ∀ y ∈ C, ‖x (k + 1) - (x k - (1 / t) • f' (x k))‖ ^ 2 ≤
        ‖y - (x k - (1 / t) • f' (x k))‖ ^ 2) :
    ∃ xStar ∈ C,
      (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
        (fun y ↦ VariationalAnalysis.charIndicator C y + (f y : EReal)) xStar ∧
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      Optimization.ConvergesRLinearlyTo x xStar := by
  let φ : E → EReal := fun y ↦ VariationalAnalysis.charIndicator C y + (f y : EReal)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun z ↦ (hf_grad z).continuousAt
  have ha_pos : 0 < (t - L) / 2 := half_pos (sub_pos.mpr ht)
  have hb_pos : 0 < L + t := by linarith
  have hstep1 : ∀ k : ℕ,
      (f (x (k + 2)) + ((t - L) / 2) * ‖x (k + 2) - x (k + 1)‖ ^ 2 ≤ f (x (k + 1))) ∧
        (InnerProductSpace.toDual ℝ E
            (f' (x (k + 2)) - f' (x (k + 1)) - t • (x (k + 2) - x (k + 1))) ∈
          VariationalAnalysis.limitingSubdiff φ (x (k + 2)) ∧
          ‖InnerProductSpace.toDual ℝ E
            (f' (x (k + 2)) - f' (x (k + 1)) - t • (x (k + 2) - x (k + 1)))‖ ≤
            (L + t) * ‖x (k + 2) - x (k + 1)‖) := fun k ↦
    projGrad_step_sufficient_decrease_and_relative_error hL_nn ht hf_grad hf_lip
      (hx_step k).1 (hx_step (k + 1)).1 (hx_step (k + 1)).2
  let y : ℕ → E := fun k ↦ x (k + 1)
  have hyC : ∀ k, y k ∈ C := fun k ↦ (hx_step k).1
  have hy_bdd : Bornology.IsBounded (Set.range y) :=
    hC_comp.isBounded.subset (Set.range_subset_iff.mpr hyC)
  have hy_top : ∀ k, φ (y k) ≠ ⊤ := fun k ↦ by
    simp [φ, VariationalAnalysis.charIndicator_of_mem (hyC k)]
  have hy_H1 : ∃ a > (0 : ℝ), ∀ k,
      φ (y (k + 1)) + ((a * ‖y (k + 1) - y k‖ ^ 2 : ℝ) : EReal) ≤ φ (y k) := by
    refine ⟨(t - L) / 2, ha_pos, fun k ↦ ?_⟩
    change VariationalAnalysis.charIndicator C (x (k + 2)) + (f (x (k + 2)) : EReal) +
      (((t - L) / 2 * ‖x (k + 2) - x (k + 1)‖ ^ 2 : ℝ) : EReal) ≤
      VariationalAnalysis.charIndicator C (x (k + 1)) + (f (x (k + 1)) : EReal)
    rw [VariationalAnalysis.charIndicator_of_mem (hx_step (k + 1)).1,
      VariationalAnalysis.charIndicator_of_mem (hx_step k).1, zero_add, zero_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact (hstep1 k).1
  have hy_H2 : ∃ b > (0 : ℝ), ∀ k,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (y (k + 1)), ‖w‖ ≤ b * ‖y (k + 1) - y k‖ :=
    ⟨L + t, hb_pos, fun k ↦ ⟨_, (hstep1 k).2.1, (hstep1 k).2.2⟩⟩
  have hy_H3 : ∀ (z : E) (σ : ℕ → ℕ), StrictMono σ → Tendsto (y ∘ σ) atTop (𝓝 z) →
      φ z ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (y (σ j))).toReal) atTop (𝓝 (φ z).toReal) := by
    intro z σ _ hlim
    have hzC : z ∈ C :=
      hC_comp.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun j ↦ hyC (σ j))
    have hφz : φ z = (f z : EReal) := by simp [φ, VariationalAnalysis.charIndicator_of_mem hzC]
    refine ⟨by rw [hφz]; exact EReal.coe_ne_top _, ?_⟩
    have hφy : ∀ j, (φ (y (σ j))).toReal = f (y (σ j)) := fun j ↦ by
      simp [φ, VariationalAnalysis.charIndicator_of_mem (hyC (σ j))]
    simp_rw [hφy, hφz, EReal.toReal_coe]
    exact (hf_cont.tendsto z).comp hlim
  obtain ⟨_, _, hy_sum, xStar, hy_lim, hxStar_crit⟩ :=
    PaperLib.Optimization.summable_norm_sub_and_tendsto_of_kl_descent
      (fun z ↦ VariationalAnalysis.charIndicator_add_coe_ne_bot C _ z)
      hkl hy_bdd hy_top hy_H1 hy_H2 hy_H3
  have hxStarC : xStar ∈ C := hC_comp.isClosed.mem_of_tendsto hy_lim (Eventually.of_forall hyC)
  have hx_lim : Tendsto x atTop (𝓝 xStar) := (tendsto_add_atTop_iff_nat 1).mp hy_lim
  have hx_sum : Summable (fun k ↦ ‖x (k + 1) - x k‖) := (summable_nat_add_iff 1).mp hy_sum
  have hy_φ_lim : Tendsto (fun k ↦ (φ (y k)).toReal) atTop (𝓝 (φ xStar).toReal) := by
    have h1 : ∀ k, (φ (y k)).toReal = f (y k) := fun k ↦ by
      simp [φ, VariationalAnalysis.charIndicator_of_mem (hyC k)]
    have h2 : (φ xStar).toReal = f xStar := by
      simp [φ, VariationalAnalysis.charIndicator_of_mem hxStarC]
    simp_rw [h1, h2]; exact (hf_cont.tendsto xStar).comp hy_lim
  let w : ℕ → E →L[ℝ] ℝ := fun k ↦
    if hk : 1 ≤ k then
      InnerProductSpace.toDual ℝ E
        (f' (y ((k - 1) + 1)) - f' (y (k - 1)) - t • (y ((k - 1) + 1) - y (k - 1)))
    else 0
  have hw_mem : ∀ k ≥ 1, w k ∈ VariationalAnalysis.limitingSubdiff φ (y k) := fun k hk ↦ by
    dsimp only [w, y]; rw [dite_eq_left hk]
    have hmem := (hstep1 (k - 1)).2.1
    rw [show (k - 1) + 2 = k + 1 by omega] at hmem
    rw [show (k - 1) + 1 + 1 = k + 1 by omega]
    exact hmem
  have hw_bound : ∀ k ≥ 1, ‖w k‖ ≤ (L + t) * ‖y k - y (k - 1)‖ := fun k hk ↦ by
    dsimp only [w, y]; rw [dite_eq_left hk]
    have hbd := (hstep1 (k - 1)).2.2
    rw [show (k - 1) + 2 = k + 1 by omega] at hbd
    rw [show (k - 1) + 1 + 1 = k + 1 by omega]
    exact hbd
  have hy_rlin := rLinear_of_lojasiewicz_half_and_summable (w := w) ha_pos hb_pos
    (hloj xStar hxStarC) hy_lim hy_φ_lim
    (fun k _ ↦ VariationalAnalysis.charIndicator_add_coe_ne_bot C _ (y k))
    (fun k _ ↦ hy_top k)
    (fun k _ ↦ by
      have h1 : (φ (y k)).toReal = f (y k) := by
        simp [φ, VariationalAnalysis.charIndicator_of_mem (hyC k)]
      have h2 : (φ (y (k + 1))).toReal = f (y (k + 1)) := by
        simp [φ, VariationalAnalysis.charIndicator_of_mem (hyC (k + 1))]
      rw [h1, h2]; linarith [(hstep1 k).1])
    hw_mem hw_bound hy_sum
  have hx_rlin : Optimization.ConvergesRLinearlyTo x xStar := by
    rcases Optimization.convergesRLinearlyTo_iff.mp hy_rlin with ⟨μ, hμ, C₀, hC₀, N, hN⟩
    rw [Optimization.convergesRLinearlyTo_iff]
    refine ⟨μ, hμ, C₀ * μ⁻¹, mul_pos hC₀ (inv_pos.mpr hμ.1), N + 1, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hstep := hN (N + m) (by omega)
    rw [show N + 1 + m = (N + m) + 1 by omega]
    calc dist (y (N + m)) xStar ≤ C₀ * μ ^ (N + m) := hstep
      _ = C₀ * μ⁻¹ * μ ^ (N + m + 1) := by rw [pow_succ]; field_simp [hμ.1.ne']
  exact ⟨xStar, hxStarC, hxStar_crit, hx_sum, hx_lim, hx_rlin⟩

end AbstractProjectedGradientKL
end Papers.arxiv_2002_04262
