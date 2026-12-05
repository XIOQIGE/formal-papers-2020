module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiang Zhou, Dewei Li, Yugeng Xi, Yunwen
   Xu, "Data-driven approximation for feasible regions in nonlinear model predictive control",
   arXiv:2012.03428, https://arxiv.org/abs/2012.03428. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03428.DiscrepancySampling

/-!
# Uniform Grid Coverings, Binary Feasibility Classification, and Boundary Box Coverings

This module builds on `Papers.arxiv_2012_03428.DiscrepancySampling` to formalize uniform
grid subcube coverings of hypercubes, binary feasibility classification, sample index partitions,
and Jordan-content-zero boundary box coverings for Yuanqiang Zhou, Dewei Li, Yugeng Xi, and
Yunwen Xu, *"Data-driven approximation for feasible regions in nonlinear model predictive
control"*, `arXiv:2012.03428` (2020-12-06).

## Main declarations

* `Papers.arxiv_2012_03428.gridSubboxLower`,
  `Papers.arxiv_2012_03428.gridSubboxUpper`,
  `Papers.arxiv_2012_03428.gridHalfOpenSubbox`,
  `Papers.arxiv_2012_03428.gridSubboxLower_lt_gridSubboxUpper`,
  `Papers.arxiv_2012_03428.gridHalfOpenSubbox_subset_closedBox`,
  `Papers.arxiv_2012_03428.volume_real_gridHalfOpenSubbox_pos`,
  `Papers.arxiv_2012_03428.dist_le_of_mem_closure_gridHalfOpenSubbox`,
  `Papers.arxiv_2012_03428.closedBox_subset_iUnion_closure_gridHalfOpenSubbox`: uniform
  $M$-grid subbox covering and diameter bound for hypercubes.
* `Papers.arxiv_2012_03428.feasibilityOracle`,
  `Papers.arxiv_2012_03428.posSampleFinset`,
  `Papers.arxiv_2012_03428.negSampleFinset`,
  `Papers.arxiv_2012_03428.card_posSampleFinset_eq_sampleCount`,
  `Papers.arxiv_2012_03428.disjoint_posSampleFinset_negSampleFinset`,
  `Papers.arxiv_2012_03428.posSampleFinset_union_negSampleFinset`: binary feasibility label
  $\mathcal{O}(x) \in \{+1, -1\}$ and positive/negative sample index partition.
* `Papers.arxiv_2012_03428.HasBoxJordanContentZero`: box-covering Jordan-content-zero
  condition for boundaries $\partial F \subseteq X$, with asymptotic sample-fraction decay
  `eventually_sampleCount_div_lt_of_hasBoxJordanContentZero`.

## Source correspondence

* Section 3.1, Eq. (11) (`\label{Bi:classifier}`, lines 308–318): `feasibilityOracle`,
  `posSampleFinset`, `negSampleFinset`, `card_posSampleFinset_eq_sampleCount`,
  `disjoint_posSampleFinset_negSampleFinset`, and `posSampleFinset_union_negSampleFinset`.
* Section 3.3, Theorem 1 (`\label{theprem:main}`, lines 459–466): uniform hypercube subbox
  covering infrastructure (`gridSubboxLower`, `gridSubboxUpper`, `gridHalfOpenSubbox`,
  `dist_le_of_mem_closure_gridHalfOpenSubbox`,
  `closedBox_subset_iUnion_closure_gridHalfOpenSubbox`) and Jordan-content-zero sample fraction
  bounds (`HasBoxJordanContentZero`, `eventually_sampleCount_div_lt_of_hasBoxJordanContentZero`).

## Formalization notes

* In Section 3.1 (`root.tex`, lines 315–318 vs. Eq. (13b)–(13c) on lines 355–356), $\Pi^+$ and
  $\Pi^-$ are written on lines 316–317 as subsets of points $\{x_k \in \Pi : \mathcal{O}(x_k) =
  \pm 1\}$, whereas Eq. (13b)–(13c) quantifies sample indices $\forall k \in \Pi^+$ and
  $\forall k \in \Pi^-$ with per-index slack variables $s_k$. Modeling `posSampleFinset` and
  `negSampleFinset` as subsets of `Finset.Icc 1 N` preserves multiplicity
  (`card_posSampleFinset_eq_sampleCount`) and matches Eq. (13b)–(13c) directly.
-/

@[expose] public section

namespace Papers.arxiv_2012_03428

open MeasureTheory Set
open scoped BigOperators

/-! ### 1. Uniform Grid Subcube Covering for Hypercubes -/

/-- Lower corner coordinate $a_i + \mathrm{idx}_i (b_i - a_i) / M$ of the uniform $M$-grid subbox
indexed by `idx : Fin n → Fin M`. -/
noncomputable def gridSubboxLower {n : ℕ} (a b : Fin n → ℝ) (M : ℕ) (idx : Fin n → Fin M)
    (i : Fin n) : ℝ :=
  a i + ((idx i : ℕ) : ℝ) * (b i - a i) / (M : ℝ)

/-- Definitional equality for `gridSubboxLower`. -/
theorem gridSubboxLower_def {n : ℕ} (a b : Fin n → ℝ) (M : ℕ) (idx : Fin n → Fin M) :
    gridSubboxLower a b M idx = fun i ↦ a i + ((idx i : ℕ) : ℝ) * (b i - a i) / (M : ℝ) := rfl

@[simp, grind =] theorem gridSubboxLower_apply {n : ℕ} (a b : Fin n → ℝ) (M : ℕ)
    (idx : Fin n → Fin M) (i : Fin n) :
    gridSubboxLower a b M idx i = a i + ((idx i : ℕ) : ℝ) * (b i - a i) / (M : ℝ) := rfl

/-- Upper corner coordinate $a_i + (\mathrm{idx}_i + 1) (b_i - a_i) / M$ of the uniform $M$-grid
subbox indexed by `idx : Fin n → Fin M`. -/
noncomputable def gridSubboxUpper {n : ℕ} (a b : Fin n → ℝ) (M : ℕ) (idx : Fin n → Fin M)
    (i : Fin n) : ℝ :=
  a i + (((idx i : ℕ) : ℝ) + 1) * (b i - a i) / (M : ℝ)

/-- Definitional equality for `gridSubboxUpper`. -/
theorem gridSubboxUpper_def {n : ℕ} (a b : Fin n → ℝ) (M : ℕ) (idx : Fin n → Fin M) :
    gridSubboxUpper a b M idx =
      fun i ↦ a i + (((idx i : ℕ) : ℝ) + 1) * (b i - a i) / (M : ℝ) := rfl

@[simp, grind =] theorem gridSubboxUpper_apply {n : ℕ} (a b : Fin n → ℝ) (M : ℕ)
    (idx : Fin n → Fin M) (i : Fin n) :
    gridSubboxUpper a b M idx i = a i + (((idx i : ℕ) : ℝ) + 1) * (b i - a i) / (M : ℝ) := rfl

/-- The half-open uniform $M$-grid subbox `eucHalfOpenBox (gridSubboxLower a b M idx)
(gridSubboxUpper a b M idx)` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def gridHalfOpenSubbox {n : ℕ} (a b : Fin n → ℝ) (M : ℕ)
    (idx : Fin n → Fin M) : Set (EuclideanSpace ℝ (Fin n)) :=
  eucHalfOpenBox (gridSubboxLower a b M idx) (gridSubboxUpper a b M idx)

/-- Definitional equality for `gridHalfOpenSubbox`. -/
theorem gridHalfOpenSubbox_def {n : ℕ} (a b : Fin n → ℝ) (M : ℕ) (idx : Fin n → Fin M) :
    gridHalfOpenSubbox a b M idx =
      eucHalfOpenBox (gridSubboxLower a b M idx) (gridSubboxUpper a b M idx) := rfl

@[simp, grind =] theorem mem_gridHalfOpenSubbox {n : ℕ} {a b : Fin n → ℝ} {M : ℕ}
    {idx : Fin n → Fin M} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ gridHalfOpenSubbox a b M idx ↔
      ∀ i, x i ∈ Set.Ico (gridSubboxLower a b M idx i) (gridSubboxUpper a b M idx i) := Iff.rfl

/-- Strict coordinate inequality `gridSubboxLower a b M idx i < gridSubboxUpper a b M idx i` when
$a_i < b_i$ for all $i$. -/
theorem gridSubboxLower_lt_gridSubboxUpper {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {M : ℕ} (idx : Fin n → Fin M) (i : Fin n) :
    gridSubboxLower a b M idx i < gridSubboxUpper a b M idx i := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt (idx i).isLt
  have hba : 0 < b i - a i := sub_pos.mpr (hab i)
  rw [gridSubboxLower_apply, gridSubboxUpper_apply]
  have hdiff : a i + (((idx i : ℕ) : ℝ) + 1) * (b i - a i) / (M : ℝ) -
      (a i + ((idx i : ℕ) : ℝ) * (b i - a i) / (M : ℝ)) = (b i - a i) / (M : ℝ) := by ring
  linarith [div_pos hba hMpos]

/-- Every half-open grid subbox `gridHalfOpenSubbox a b M idx` is contained in the closed box
$\prod_i [a_i, b_i]$ when $a_i \le b_i$ for all $i$. -/
theorem gridHalfOpenSubbox_subset_closedBox {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    {M : ℕ} (idx : Fin n → Fin M) :
    gridHalfOpenSubbox a b M idx ⊆
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (a i) (b i)} := by
  intro x hx i
  have hxi := mem_gridHalfOpenSubbox.mp hx i
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt (idx i).isLt
  have hba : 0 ≤ b i - a i := sub_nonneg.mpr (hab i)
  have hidx_le : ((idx i : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (idx i).isLt
  have hlo : a i ≤ gridSubboxLower a b M idx i := by
    rw [gridSubboxLower_apply]
    linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg (idx i : ℕ)) hba) hMpos.le]
  have hhi : gridSubboxUpper a b M idx i ≤ b i := by
    rw [gridSubboxUpper_apply]
    have hmul : (((idx i : ℕ) : ℝ) + 1) * (b i - a i) ≤ (M : ℝ) * (b i - a i) :=
      mul_le_mul_of_nonneg_right hidx_le hba
    have hdiv : (((idx i : ℕ) : ℝ) + 1) * (b i - a i) / (M : ℝ) ≤ b i - a i :=
      (div_le_iff₀ hMpos).mpr (by linarith)
    linarith
  exact ⟨hlo.trans hxi.1, hxi.2.le.trans hhi⟩

/-- When $a_i < b_i$ for all $i$, the closure of `gridHalfOpenSubbox a b M idx` is the closed
grid subbox $\prod_i [\mathrm{gridSubboxLower}_i, \mathrm{gridSubboxUpper}_i]$. -/
theorem closure_gridHalfOpenSubbox {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {M : ℕ} (idx : Fin n → Fin M) :
    closure (gridHalfOpenSubbox a b M idx) =
      {x : EuclideanSpace ℝ (Fin n) |
        ∀ i, x i ∈ Set.Icc (gridSubboxLower a b M idx i) (gridSubboxUpper a b M idx i)} :=
  closure_eucHalfOpenBox_of_lt (gridSubboxLower_lt_gridSubboxUpper hab idx)

/-- Every grid subbox `gridHalfOpenSubbox a b M idx` has strictly positive Lebesgue volume when
$a_i < b_i$ for all $i$. -/
theorem volume_real_gridHalfOpenSubbox_pos {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {M : ℕ} (idx : Fin n → Fin M) :
    0 < MeasureTheory.volume.real (gridHalfOpenSubbox a b M idx) :=
  volume_real_eucHalfOpenBox_pos (gridSubboxLower_lt_gridSubboxUpper hab idx)

/-- Any two points in the closure of `gridHalfOpenSubbox a b M idx` have Euclidean distance at
most $\mathrm{dist}(a, b) / M$. -/
theorem dist_le_of_mem_closure_gridHalfOpenSubbox {n : ℕ} {a b : Fin n → ℝ} {M : ℕ}
    {idx : Fin n → Fin M} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure (gridHalfOpenSubbox a b M idx))
    (hy : y ∈ closure (gridHalfOpenSubbox a b M idx)) :
    dist x y ≤ dist (WithLp.toLp 2 a) (WithLp.toLp 2 b) / (M : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim x y, dist_self]
    exact div_nonneg dist_nonneg (Nat.cast_nonneg M)
  · by_cases hab : ∀ i, a i < b i
    · have hMpos : (0 : ℝ) < (M : ℝ) := by
        exact_mod_cast (Nat.zero_le _).trans_lt (idx ⟨0, hn⟩).isLt
      rw [closure_gridHalfOpenSubbox hab idx] at hx hy
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, ← Real.sqrt_sq hMpos.le,
        ← Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hxi := hx i
      have hyi := hy i
      have hwidth : gridSubboxUpper a b M idx i - gridSubboxLower a b M idx i =
          (b i - a i) / (M : ℝ) := by
        rw [gridSubboxUpper_apply, gridSubboxLower_apply]; ring
      have habs : |x i - y i| ≤ (b i - a i) / (M : ℝ) :=
        abs_le.mpr ⟨by linarith [hxi.1, hyi.2, hwidth], by linarith [hxi.2, hyi.1, hwidth]⟩
      calc dist (x i) (y i) ^ 2 = |x i - y i| ^ 2 := by rw [Real.dist_eq]
        _ ≤ ((b i - a i) / (M : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = dist (a i) (b i) ^ 2 / (M : ℝ) ^ 2 := by
            rw [Real.dist_eq, div_pow, sq_abs]; ring
    · push Not at hab
      obtain ⟨i₀, hi₀⟩ := hab
      have hMpos : (0 : ℝ) < (M : ℝ) := by
        exact_mod_cast (Nat.zero_le _).trans_lt (idx i₀).isLt
      have hempty : gridHalfOpenSubbox a b M idx = ∅ := by
        ext z
        simp only [mem_gridHalfOpenSubbox, Set.mem_Ico, Set.mem_empty_iff_false, iff_false]
        intro hz
        have hhi := (hz i₀).2
        have hlo := (hz i₀).1
        have hdiff : gridSubboxUpper a b M idx i₀ - gridSubboxLower a b M idx i₀ =
            (b i₀ - a i₀) / (M : ℝ) := by
          rw [gridSubboxUpper_apply, gridSubboxLower_apply]; ring
        have hnp : (b i₀ - a i₀) / (M : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi₀) hMpos.le
        linarith
      rw [hempty, closure_empty] at hx
      exact False.elim hx

/-- When $a_i < b_i$ for all $i$ and $M \ge 1$, the closed box $\prod_i [a_i, b_i]$ is covered by
the closures of the $M^n$ grid subboxes `gridHalfOpenSubbox a b M idx`. -/
theorem closedBox_subset_iUnion_closure_gridHalfOpenSubbox {n : ℕ} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) {M : ℕ} (hM : 1 ≤ M) :
    {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (a i) (b i)} ⊆
      ⋃ idx : Fin n → Fin M, closure (gridHalfOpenSubbox a b M idx) := by
  intro x hx
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let t : Fin n → ℝ := fun i ↦ (x i - a i) / (b i - a i) * (M : ℝ)
  let idx : Fin n → Fin M := fun i ↦ ⟨min ⌊t i⌋₊ (M - 1), by omega⟩
  refine Set.mem_iUnion.mpr ⟨idx, ?_⟩
  rw [closure_gridHalfOpenSubbox hab idx]
  intro i
  have hxi := hx i
  have hba : 0 < b i - a i := sub_pos.mpr (hab i)
  have ht_nn : 0 ≤ t i := mul_nonneg (div_nonneg (sub_nonneg.mpr hxi.1) hba.le) hMpos.le
  have ht_eq : t i * (b i - a i) / (M : ℝ) = x i - a i := by
    dsimp only [t]
    field_simp [hba.ne', hMpos.ne']
  have hlo : gridSubboxLower a b M idx i ≤ x i := by
    rw [gridSubboxLower_apply]
    have hk_le : ((idx i : ℕ) : ℝ) ≤ t i := by
      have hmin : (idx i : ℕ) ≤ ⌊t i⌋₊ := min_le_left _ _
      exact (show ((idx i : ℕ) : ℝ) ≤ (⌊t i⌋₊ : ℝ) by exact_mod_cast hmin).trans
        (Nat.floor_le ht_nn)
    have hdiv : ((idx i : ℕ) : ℝ) * (b i - a i) / (M : ℝ) ≤ t i * (b i - a i) / (M : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk_le hba.le) hMpos.le
    linarith [ht_eq]
  have hhi : x i ≤ gridSubboxUpper a b M idx i := by
    rw [gridSubboxUpper_apply]
    by_cases hlt : ⌊t i⌋₊ < M - 1
    · have hidx_val : (idx i : ℕ) = ⌊t i⌋₊ := min_eq_left hlt.le
      have ht_lt : t i ≤ ((idx i : ℕ) : ℝ) + 1 := by
        rw [hidx_val]; exact (Nat.lt_floor_add_one (t i)).le
      have hdiv : t i * (b i - a i) / (M : ℝ) ≤
          (((idx i : ℕ) : ℝ) + 1) * (b i - a i) / (M : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht_lt hba.le) hMpos.le
      linarith [ht_eq]
    · have hidx_val : (idx i : ℕ) = M - 1 := min_eq_right (by omega)
      have hidx_succ : ((idx i : ℕ) : ℝ) + 1 = (M : ℝ) := by
        rw [hidx_val]; exact_mod_cast Nat.sub_add_cancel hM
      rw [hidx_succ, mul_div_cancel_left₀ _ hMpos.ne']
      linarith [hxi.2]
  exact ⟨hlo, hhi⟩

/-! ### 2. Binary Feasibility Classifier and Sample Partition -/

/-- Binary feasibility classifier $\mathcal{O}_F(x) \in \{+1, -1\} \subset \mathbb{R}$, returning
$1$ if $x \in F$ and $-1$ if $x \notin F$. -/
noncomputable def feasibilityOracle {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical exact if x ∈ F then 1 else -1

/-- Definitional equality for `feasibilityOracle`. -/
theorem feasibilityOracle_def {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    feasibilityOracle F x = @ite ℝ (x ∈ F) (Classical.propDecidable _) 1 (-1) := rfl

@[simp, grind =] theorem feasibilityOracle_of_mem {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ F) :
    feasibilityOracle F x = 1 := by
  simp [feasibilityOracle_def, hx]

@[simp, grind =] theorem feasibilityOracle_of_notMem {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ F) :
    feasibilityOracle F x = -1 := by
  simp [feasibilityOracle_def, hx]

@[simp, grind =] theorem abs_feasibilityOracle {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    |feasibilityOracle F x| = 1 := by
  by_cases hx : x ∈ F <;> simp [hx]

@[simp, grind =] theorem feasibilityOracle_sq {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    feasibilityOracle F x ^ 2 = 1 := by
  by_cases hx : x ∈ F <;> simp [hx]

@[simp, grind =] theorem feasibilityOracle_eq_one_iff {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    feasibilityOracle F x = 1 ↔ x ∈ F := by
  by_cases hx : x ∈ F
  · simp [hx]
  · rw [feasibilityOracle_of_notMem hx]
    exact ⟨by norm_num, fun h ↦ (hx h).elim⟩

@[simp, grind =] theorem feasibilityOracle_eq_neg_one_iff {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    feasibilityOracle F x = -1 ↔ x ∉ F := by
  by_cases hx : x ∈ F
  · rw [feasibilityOracle_of_mem hx]
    exact ⟨by norm_num, fun h ↦ (h hx).elim⟩
  · simp [hx]

/-- Finite set $\Pi^+$ of sample indices $k \in \{1, \dots, N\}$ whose sample point $x_k$ is
feasible ($x_k \in F$, equivalently $\mathcal{O}_F(x_k) = +1$). -/
noncomputable def posSampleFinset {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun k ↦ pts k ∈ F) (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N)

/-- Definitional equality for `posSampleFinset`. -/
theorem posSampleFinset_def {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    posSampleFinset F pts N = @Finset.filter ℕ (fun k ↦ pts k ∈ F)
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N) := rfl

@[simp, grind =] theorem mem_posSampleFinset {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N k : ℕ} :
    k ∈ posSampleFinset F pts N ↔ (1 ≤ k ∧ k ≤ N) ∧ pts k ∈ F := by
  rw [posSampleFinset_def, @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _),
    Finset.mem_Icc]

/-- Finite set $\Pi^-$ of sample indices $k \in \{1, \dots, N\}$ whose sample point $x_k$ is
infeasible ($x_k \notin F$, equivalently $\mathcal{O}_F(x_k) = -1$). -/
noncomputable def negSampleFinset {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun k ↦ pts k ∉ F) (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N)

/-- Definitional equality for `negSampleFinset`. -/
theorem negSampleFinset_def {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    negSampleFinset F pts N = @Finset.filter ℕ (fun k ↦ pts k ∉ F)
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N) := rfl

@[simp, grind =] theorem mem_negSampleFinset {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N k : ℕ} :
    k ∈ negSampleFinset F pts N ↔ (1 ≤ k ∧ k ≤ N) ∧ pts k ∉ F := by
  rw [negSampleFinset_def, @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _),
    Finset.mem_Icc]

/-- The cardinality of `posSampleFinset F pts N` equals `sampleCount pts N F`. -/
@[simp, grind =] theorem card_posSampleFinset_eq_sampleCount {n : ℕ}
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    (posSampleFinset F pts N).card = sampleCount pts N F := rfl

/-- The cardinality of `negSampleFinset F pts N` equals `sampleCount pts N Fᶜ`. -/
@[simp, grind =] theorem card_negSampleFinset_eq_sampleCount_compl {n : ℕ}
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    (negSampleFinset F pts N).card = sampleCount pts N Fᶜ := by
  classical
  rw [sampleCount_eq_card_filter]
  congr 1
  ext k
  simp [mem_negSampleFinset]

/-- The positive and negative sample index sets `posSampleFinset` and `negSampleFinset` are
disjoint. -/
theorem disjoint_posSampleFinset_negSampleFinset {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    Disjoint (posSampleFinset F pts N) (negSampleFinset F pts N) := by
  rw [Finset.disjoint_left]
  intro k hk_pos hk_neg
  exact (mem_negSampleFinset.mp hk_neg).2 (mem_posSampleFinset.mp hk_pos).2

/-- The positive and negative sample index sets partition `Finset.Icc 1 N`. -/
@[simp, grind =] theorem posSampleFinset_union_negSampleFinset {n : ℕ}
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    posSampleFinset F pts N ∪ negSampleFinset F pts N = Finset.Icc 1 N := by
  ext k
  simp only [Finset.mem_union, mem_posSampleFinset, mem_negSampleFinset, Finset.mem_Icc]
  by_cases hk : pts k ∈ F <;> tauto

/-! ### 3. Jordan-Content-Zero Boundaries and Asymptotic Box-Collar Sample Fractions -/

/-- A subset `B ⊆ X` has *box Jordan content zero* inside `X` if for every `ε > 0`, `B` can be
covered by a finite family of half-open axis-aligned boxes `eucHalfOpenBox (u j) (v j) ⊆ X` of
total Lebesgue volume `< ε`. -/
def HasBoxJordanContentZero {n : ℕ} (X B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ (m : ℕ) (u v : Fin m → Fin n → ℝ),
      (∀ j i, u j i ≤ v j i) ∧
      (∀ j, eucHalfOpenBox (u j) (v j) ⊆ X) ∧
      B ⊆ (⋃ j : Fin m, eucHalfOpenBox (u j) (v j)) ∧
      (∑ j : Fin m, MeasureTheory.volume.real (eucHalfOpenBox (u j) (v j))) < ε

/-- Definitional equality for `HasBoxJordanContentZero`. -/
theorem hasBoxJordanContentZero_def {n : ℕ} (X B : Set (EuclideanSpace ℝ (Fin n))) :
    HasBoxJordanContentZero X B =
      (∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ (m : ℕ) (u v : Fin m → Fin n → ℝ),
          (∀ j i, u j i ≤ v j i) ∧
          (∀ j, eucHalfOpenBox (u j) (v j) ⊆ X) ∧
          B ⊆ (⋃ j : Fin m, eucHalfOpenBox (u j) (v j)) ∧
          (∑ j : Fin m, MeasureTheory.volume.real (eucHalfOpenBox (u j) (v j))) < ε) := rfl

@[simp, grind =] theorem hasBoxJordanContentZero_iff {n : ℕ}
    {X B : Set (EuclideanSpace ℝ (Fin n))} :
    HasBoxJordanContentZero X B ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ (m : ℕ) (u v : Fin m → Fin n → ℝ),
          (∀ j i, u j i ≤ v j i) ∧
          (∀ j, eucHalfOpenBox (u j) (v j) ⊆ X) ∧
          B ⊆ (⋃ j : Fin m, eucHalfOpenBox (u j) (v j)) ∧
          (∑ j : Fin m, MeasureTheory.volume.real (eucHalfOpenBox (u j) (v j))) < ε := Iff.rfl

/-- If `B ⊆ X` has `HasBoxJordanContentZero X B`, then along any low-discrepancy sequence on a
domain `X` of positive finite volume, the empirical sample fraction in `B` eventually becomes
strictly less than any `η > 0`. -/
theorem eventually_sampleCount_div_lt_of_hasBoxJordanContentZero {n : ℕ}
    {X B : Set (EuclideanSpace ℝ (Fin n))} {pts : ℕ → EuclideanSpace ℝ (Fin n)}
    (hpts : IsLowDiscrepancySeq X pts) (hXpos : 0 < MeasureTheory.volume.real X)
    (hB : HasBoxJordanContentZero X B) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (sampleCount pts N B : ℝ) / (N : ℝ) < η := by
  obtain ⟨m, u, v, huv, hsub, hcov, hvol⟩ :=
    hB (mul_pos (div_pos hη two_pos) hXpos)
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨1, fun N hN ↦ ?_⟩
    have hB_empty : B = ∅ := by
      ext x; simp only [mem_empty_iff_false, iff_false]
      intro hx; simpa using hcov hx
    have hcnt0 : sampleCount pts N B = 0 := by
      classical rw [hB_empty, sampleCount_eq_card_filter]; simp
    simpa [hcnt0] using hη
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hpts.2 (η / (2 * (m : ℝ)))
      (div_pos hη (mul_pos two_pos hm_pos))
    refine ⟨max N₁ 1, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := (le_max_right N₁ 1).trans hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hdisc : boxDiscrepancy X pts N < η / (2 * (m : ℝ)) := by
      have hd := hN₁ N ((le_max_left N₁ 1).trans hN)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (boxDiscrepancy_nonneg X pts N)] at hd
    have hcov' : B ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin m)), eucHalfOpenBox (u j) (v j) := by
      intro x hx; rcases Set.mem_iUnion.mp (hcov hx) with ⟨j, hj⟩
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hj⟩
    have hcnt_le : (sampleCount pts N B : ℝ) ≤
        ∑ j : Fin m, (sampleCount pts N (eucHalfOpenBox (u j) (v j)) : ℝ) := by
      exact_mod_cast (sampleCount_mono pts N hcov').trans
        (sampleCount_iUnion_le Finset.univ pts N fun j ↦ eucHalfOpenBox (u j) (v j))
    have hdiv_sum : (sampleCount pts N B : ℝ) / (N : ℝ) ≤
        ∑ j : Fin m, ((sampleCount pts N (eucHalfOpenBox (u j) (v j)) : ℝ) / (N : ℝ)) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hcnt_le hN_pos.le
    have hbox_sum : ∑ j : Fin m, ((sampleCount pts N (eucHalfOpenBox (u j) (v j)) : ℝ) / (N : ℝ)) ≤
        (∑ j : Fin m, MeasureTheory.volume.real (eucHalfOpenBox (u j) (v j))) /
          MeasureTheory.volume.real X + (m : ℝ) * boxDiscrepancy X pts N := by
      calc ∑ j : Fin m, ((sampleCount pts N (eucHalfOpenBox (u j) (v j)) : ℝ) / (N : ℝ))
          ≤ ∑ j : Fin m, (MeasureTheory.volume.real (eucHalfOpenBox (u j) (v j)) /
              MeasureTheory.volume.real X + boxDiscrepancy X pts N) :=
            Finset.sum_le_sum fun j _ ↦
              div_sampleCount_le_of_boxDiscrepancy pts hN1 hXpos (huv j) (hsub j)
        _ = (∑ j : Fin m, MeasureTheory.volume.real (eucHalfOpenBox (u j) (v j))) /
              MeasureTheory.volume.real X + (m : ℝ) * boxDiscrepancy X pts N := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
    have h1 : (∑ j : Fin m, MeasureTheory.volume.real (eucHalfOpenBox (u j) (v j))) /
        MeasureTheory.volume.real X < η / 2 := (div_lt_iff₀ hXpos).mpr hvol
    have h2 : (m : ℝ) * boxDiscrepancy X pts N < η / 2 := by
      calc (m : ℝ) * boxDiscrepancy X pts N
          < (m : ℝ) * (η / (2 * (m : ℝ))) := mul_lt_mul_of_pos_left hdisc hm_pos
        _ = η / 2 := by field_simp [hm_pos.ne']
    linarith [hdiv_sum.trans hbox_sum]

end Papers.arxiv_2012_03428
