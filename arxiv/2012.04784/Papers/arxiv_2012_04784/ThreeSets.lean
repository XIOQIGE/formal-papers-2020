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

public import Papers.arxiv_2012_04784.GeometryConjecture

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The Case $m = 3$ and Three Lines

Formalization of Sections 5.1 and 5.2 of Alwadani, Bauschke, Revalski, and Wang, *The difference
vectors for convex sets and a resolution of the geometry conjecture* (`arXiv:2012.04784`), under
standard Lean axioms.

## Main declarations

Unless prefixed, all declarations live in `namespace Papers.arxiv_2012_04784`:
- `bT_three_apply`, `bT_three_apply_zero`, `bT_three_apply_one`, `bT_three_apply_two`,
  `neg_half_id_sub_bT_three_apply`: explicit $3 \times 3$ matrix formulas for $\mathbf{T}$ and
  $-\frac{1}{2}\mathrm{Id} - \mathbf{T}$.
- `mem_closure_bC_add_bD_three_iff_seq`, `eq_diffDualY_three_iff`, `diffVectE_three_eq`,
  `diffVectE_three_eq_of_eq`, `diffVectV_three_eq`, `diffVectV_three_eq_of_eq`,
  `eq_diffVectE_and_diffVectV_of_verify_three`, `diffDualY_three_eq_neg_bR_diffVectV`:
  certificate theorem for $\mathbf{y}$ when $m = 3$ and explicit coordinate formulas for
  $\mathbf{e}$, $\mathbf{v}$, and $\mathbf{y}$.
- `nonempty_vadd_span_singleton`, `isClosed_vadd_span_singleton`, `convex_vadd_span_singleton`,
  `nearestPointProj_vadd_span_singleton`, `isConvexSetFamily_threeLines`: convex-family
  properties and nearest-point projector onto an affine line $c + \mathbb{R}u$.
- `threeLines_span_eq_of_parallel`, `threeLines_parallel_bZ`, `threeLines_parallel_diffVectV`,
  `threeLines_parallel_bZ_of_eq`, `threeLines_parallel_diffVectV_of_eq`, `threeLines_sameDir_bZ`,
  `threeLines_sameDir_diffVectV`: parallel three-lines case.
- `threeLinesNotParaDenom`, `threeLinesNotParaDenom_pos`, `threeLinesNotParaCoeff`,
  `threeLinesNotParaCycle`, `threeLines_notpara_bZ`, `threeLines_notpara_bZ_eq_singleton`,
  `threeLines_notpara_diffVectV`: non-parallel three-lines case.

## Source correspondence

- `finalandarxiv.tex`: Section 5.1 (,
  , , , –
  , , , ,
  lines 1597–1688) and Section 5.2 (, , lines 1690–1785).

## Formalization Notes

- `finalandarxiv.tex` line 1669 prints
  the third component of $\mathbf{e}$ as $\frac{1}{6}(y_1 - y_3 - 3y_3)$, a typographical error
  for $\frac{1}{6}(y_1 - y_2 - 3y_3)$ (cf.  on line 1629 and
   on line 1656). This module formalizes the repaired formula
  `(1 / 6 : ℝ) • (y 0 - y 1 - 3 • y 2)`.
- `finalandarxiv.tex` line 1721 assumes $u_1 = u_2 = u_3$ "without
  loss of generality" under $\langle u_3, u_2\rangle\langle u_2, u_1\rangle\langle u_1, u_3\rangle
  = 1$; as proved in `threeLines_parallel_bZ` and `threeLines_parallel_diffVectV`, the exact
  formulas for $\mathbf{Z}$ and $\mathbf{v}$ already hold directly from the inner-product
  hypothesis (with `u 0` spanning every line), without restricting signs.
-/

public section

namespace Papers.arxiv_2012_04784

open Filter Set Topology
open scoped Pointwise InnerProductSpace MonotoneOperator

section CaseMThree

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma bT_three_coord (x : PiLp 2 (fun _ : Fin 3 ↦ X)) (i : Fin 3) :
    bT 3 X x i =
      (1 / 6 : ℝ) • (x (i - Fin.ofNat 3 1) - x (i - Fin.ofNat 3 2)) := by
  rw [bT_def, MonotoneOperator.skewDispOp_apply, PiLp.smul_apply]
  change ((2 * (3 : ℝ))⁻¹) •
      (∑ k ∈ Finset.Ico (1 : ℕ) 3, ((3 : ℝ) - 2 * (k : ℝ)) • (bR 3 X ^ k) x).ofLp i =
    (1 / 6 : ℝ) • (x (i - Fin.ofNat 3 1) - x (i - Fin.ofNat 3 2))
  rw [WithLp.ofLp_sum, Finset.sum_apply, show Finset.Ico (1 : ℕ) 3 = {1, 2} by decide,
    Finset.sum_pair (by decide)]
  simp only [PiLp.smul_apply]
  rw [pow_bR_apply, pow_bR_apply]
  norm_num
  module

/-- Coordinate `0` evaluation of `bT 3 X`. -/
theorem bT_three_apply_zero (x : PiLp 2 (fun _ : Fin 3 ↦ X)) :
    bT 3 X x 0 = (1 / 6 : ℝ) • (-x 1 + x 2) := by
  rw [bT_three_coord]
  have h1 : (0 : Fin 3) - Fin.ofNat 3 1 = 2 := by decide
  have h2 : (0 : Fin 3) - Fin.ofNat 3 2 = 1 := by decide
  rw [h1, h2]
  module

/-- Coordinate `1` evaluation of `bT 3 X`. -/
theorem bT_three_apply_one (x : PiLp 2 (fun _ : Fin 3 ↦ X)) :
    bT 3 X x 1 = (1 / 6 : ℝ) • (x 0 - x 2) := by
  rw [bT_three_coord]
  have h1 : (1 : Fin 3) - Fin.ofNat 3 1 = 0 := by decide
  have h2 : (1 : Fin 3) - Fin.ofNat 3 2 = 2 := by decide
  rw [h1, h2]

/-- Coordinate `2` evaluation of `bT 3 X`. -/
theorem bT_three_apply_two (x : PiLp 2 (fun _ : Fin 3 ↦ X)) :
    bT 3 X x 2 = (1 / 6 : ℝ) • (-x 0 + x 1) := by
  rw [bT_three_coord]
  have h1 : (2 : Fin 3) - Fin.ofNat 3 1 = 1 := by decide
  have h2 : (2 : Fin 3) - Fin.ofNat 3 2 = 0 := by decide
  rw [h1, h2]
  module

/-- Explicit vector formula for `bT 3 X x` when `m = 3`. -/
theorem bT_three_apply (x : PiLp 2 (fun _ : Fin 3 ↦ X)) :
    bT 3 X x =
      WithLp.toLp 2
        ![(1 / 6 : ℝ) • (-x 1 + x 2),
          (1 / 6 : ℝ) • (x 0 - x 2),
          (1 / 6 : ℝ) • (-x 0 + x 1)] := by
  ext i
  fin_cases i
  · exact bT_three_apply_zero x
  · exact bT_three_apply_one x
  · exact bT_three_apply_two x

/-- Explicit vector formula for `-(1 / 2) • y - bT 3 X y` when `m = 3`. -/
theorem neg_half_id_sub_bT_three_apply (y : PiLp 2 (fun _ : Fin 3 ↦ X)) :
    -((1 / 2 : ℝ) • y) - bT 3 X y =
      WithLp.toLp 2
        ![(1 / 6 : ℝ) • (-3 • y 0 + y 1 - y 2),
          (1 / 6 : ℝ) • (-y 0 - 3 • y 1 + y 2),
          (1 / 6 : ℝ) • (y 0 - y 1 - 3 • y 2)] := by
  ext i
  fin_cases i
  · change -((1 / 2 : ℝ) • y 0) - bT 3 X y 0 = (1 / 6 : ℝ) • (-3 • y 0 + y 1 - y 2)
    rw [bT_three_apply_zero]
    module
  · change -((1 / 2 : ℝ) • y 1) - bT 3 X y 1 = (1 / 6 : ℝ) • (-y 0 - 3 • y 1 + y 2)
    rw [bT_three_apply_one]
    module
  · change -((1 / 2 : ℝ) • y 2) - bT 3 X y 2 = (1 / 6 : ℝ) • (y 0 - y 1 - 3 • y 2)
    rw [bT_three_apply_two]
    module

/-- Sequential limit characterization of `closure (bC C + bD 3 X)` when `m = 3`. -/
theorem mem_closure_bC_add_bD_three_iff_seq {C : Fin 3 → Set X}
    {w : PiLp 2 (fun _ : Fin 3 ↦ X)} :
    w ∈ closure (bC C + (bD 3 X : Set (PiLp 2 (fun _ : Fin 3 ↦ X)))) ↔
      ∃ (c₀ c₁ c₂ x : ℕ → X),
        (∀ n, c₀ n ∈ C 0 ∧ c₁ n ∈ C 1 ∧ c₂ n ∈ C 2) ∧
          Tendsto (fun n ↦ c₀ n + x n) atTop (𝓝 (w 0)) ∧
          Tendsto (fun n ↦ c₁ n + x n) atTop (𝓝 (w 1)) ∧
          Tendsto (fun n ↦ c₂ n + x n) atTop (𝓝 (w 2)) := by
  classical
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨s, hs_mem, hs_lim⟩
    choose c hc d hd hcd using fun n ↦ Set.mem_add.mp (hs_mem n)
    refine ⟨fun n ↦ c n 0, fun n ↦ c n 1, fun n ↦ c n 2, fun n ↦ d n 0, ?_, ?_, ?_, ?_⟩
    · intro n
      exact ⟨(mem_bC_iff.mp (hc n)) 0, (mem_bC_iff.mp (hc n)) 1, (mem_bC_iff.mp (hc n)) 2⟩
    · have ht := ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ X) 0).tendsto w).comp hs_lim
      refine ht.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      change s n 0 = c n 0 + d n 0
      rw [← hcd n, PiLp.add_apply]
    · have ht := ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ X) 1).tendsto w).comp hs_lim
      refine ht.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      change s n 1 = c n 1 + d n 0
      rw [← hcd n, PiLp.add_apply, (mem_bD_iff 3 X).mp (hd n) 1 0]
    · have ht := ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ X) 2).tendsto w).comp hs_lim
      refine ht.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      change s n 2 = c n 2 + d n 0
      rw [← hcd n, PiLp.add_apply, (mem_bD_iff 3 X).mp (hd n) 2 0]
  · rintro ⟨c₀, c₁, c₂, x, hmem, h0, h1, h2⟩
    let s : ℕ → PiLp 2 (fun _ : Fin 3 ↦ X) := fun n ↦
      WithLp.toLp 2 ![c₀ n, c₁ n, c₂ n] + WithLp.toLp 2 (fun _ : Fin 3 ↦ x n)
    refine ⟨s, fun n ↦ Set.add_mem_add ?_ ?_, ?_⟩
    · rw [mem_bC_iff]
      intro i
      fin_cases i
      · exact (hmem n).1
      · exact (hmem n).2.1
      · exact (hmem n).2.2
    · rw [SetLike.mem_coe, mem_bD_iff 3 X]
      intro _ _
      rfl
    · have hcoord : Tendsto (fun n (i : Fin 3) ↦ s n i) atTop (𝓝 (fun i : Fin 3 ↦ w i)) := by
        rw [tendsto_pi_nhds]
        intro i
        fin_cases i
        · simpa [s] using h0
        · simpa [s] using h1
        · simpa [s] using h2
      have hcont : Continuous (@WithLp.toLp 2 (Fin 3 → X)) :=
        PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ X)
      have hcomp := (hcont.tendsto (fun i : Fin 3 ↦ w i)).comp hcoord
      refine hcomp.congr' (Eventually.of_forall fun n ↦ ?_)
      ext i
      rfl

/-- Certificate characterization for `y = diffDualY hC` when `m = 3`. -/
theorem eq_diffDualY_three_iff [CompleteSpace X] {C : Fin 3 → Set X}
    (hC : IsConvexSetFamily C) {y : PiLp 2 (fun _ : Fin 3 ↦ X)} :
    y = diffDualY hC ↔
      y 0 + y 1 + y 2 = 0 ∧
        (∃ (c₀ c₁ c₂ x : ℕ → X),
          (∀ n, c₀ n ∈ C 0 ∧ c₁ n ∈ C 1 ∧ c₂ n ∈ C 2) ∧
            Tendsto (fun n ↦ c₀ n + x n) atTop
              (𝓝 ((1 / 6 : ℝ) • (-3 • y 0 + y 1 - y 2))) ∧
            Tendsto (fun n ↦ c₁ n + x n) atTop
              (𝓝 ((1 / 6 : ℝ) • (-y 0 - 3 • y 1 + y 2))) ∧
            Tendsto (fun n ↦ c₂ n + x n) atTop
              (𝓝 ((1 / 6 : ℝ) • (y 0 - y 1 - 3 • y 2)))) ∧
        (∀ c₀ ∈ C 0, ∀ c₁ ∈ C 1, ∀ c₂ ∈ C 2,
          ⟪y 0, c₀⟫_ℝ + ⟪y 1, c₁⟫_ℝ + ⟪y 2, c₂⟫_ℝ ≤
            -(1 / 2 : ℝ) * (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 + ‖y 2‖ ^ 2)) := by
  rw [eq_diffDualY_iff_verify hC, mem_bD_orthogonal_iff, Fin.sum_univ_three,
    neg_half_id_sub_bT_three_apply, mem_closure_bC_add_bD_three_iff_seq]
  change y 0 + y 1 + y 2 = 0 ∧
      (∃ (c₀ c₁ c₂ x : ℕ → X),
        (∀ n, c₀ n ∈ C 0 ∧ c₁ n ∈ C 1 ∧ c₂ n ∈ C 2) ∧
          Tendsto (fun n ↦ c₀ n + x n) atTop
            (𝓝 ((1 / 6 : ℝ) • (-3 • y 0 + y 1 - y 2))) ∧
          Tendsto (fun n ↦ c₁ n + x n) atTop
            (𝓝 ((1 / 6 : ℝ) • (-y 0 - 3 • y 1 + y 2))) ∧
          Tendsto (fun n ↦ c₂ n + x n) atTop
            (𝓝 ((1 / 6 : ℝ) • (y 0 - y 1 - 3 • y 2)))) ∧
      (∀ c ∈ bC C, ⟪c, y⟫_ℝ ≤ -(1 / 2 : ℝ) * ‖y‖ ^ 2) ↔ _
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hle c₀ hc₀ c₁ hc₁ c₂ hc₂
    let c : PiLp 2 (fun _ : Fin 3 ↦ X) := WithLp.toLp 2 ![c₀, c₁, c₂]
    have hc : c ∈ bC C := by
      rw [mem_bC_iff]
      intro i
      fin_cases i
      · exact hc₀
      · exact hc₁
      · exact hc₂
    have hcy := hle c hc
    rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at hcy
    change ⟪c₀, y 0⟫_ℝ + ⟪c₁, y 1⟫_ℝ + ⟪c₂, y 2⟫_ℝ ≤
        -(1 / 2 : ℝ) * (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 + ‖y 2‖ ^ 2) at hcy
    simpa [real_inner_comm] using hcy
  · intro hle c hc
    rw [mem_bC_iff] at hc
    rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simpa [real_inner_comm] using hle (c 0) (hc 0) (c 1) (hc 1) (c 2) (hc 2)

/-- Explicit coordinate formula for `diffVectE hC` when `m = 3` (repaired third coordinate). -/
theorem diffVectE_three_eq [CompleteSpace X] {C : Fin 3 → Set X}
    (hC : IsConvexSetFamily C) :
    diffVectE hC =
      WithLp.toLp 2
        ![(1 / 6 : ℝ) • (-3 • diffDualY hC 0 + diffDualY hC 1 - diffDualY hC 2),
          (1 / 6 : ℝ) • (-diffDualY hC 0 - 3 • diffDualY hC 1 + diffDualY hC 2),
          (1 / 6 : ℝ) • (diffDualY hC 0 - diffDualY hC 1 - 3 • diffDualY hC 2)] := by
  rw [diffVectE_def, neg_half_id_sub_bT_three_apply]

/-- Explicit coordinate formula for `diffVectE hC` in terms of `y = diffDualY hC` when
`m = 3`. -/
theorem diffVectE_three_eq_of_eq [CompleteSpace X] {C : Fin 3 → Set X}
    (hC : IsConvexSetFamily C) {y : PiLp 2 (fun _ : Fin 3 ↦ X)} (hy : y = diffDualY hC) :
    diffVectE hC =
      WithLp.toLp 2
        ![(1 / 6 : ℝ) • (-3 • y 0 + y 1 - y 2),
          (1 / 6 : ℝ) • (-y 0 - 3 • y 1 + y 2),
          (1 / 6 : ℝ) • (y 0 - y 1 - 3 • y 2)] := by
  subst hy
  exact diffVectE_three_eq hC

/-- Explicit coordinate formula for `diffVectV hC` in terms of `diffDualY hC` when `m = 3`. -/
theorem diffVectV_three_eq [CompleteSpace X] {C : Fin 3 → Set X}
    (hC : IsConvexSetFamily C) :
    diffVectV hC = -WithLp.toLp 2 ![diffDualY hC 1, diffDualY hC 2, diffDualY hC 0] := by
  ext i
  fin_cases i
  · simp [diffVectV_apply_eq_neg_diffDualY]
  · simp [diffVectV_apply_eq_neg_diffDualY]
  · simp [diffVectV_apply_eq_neg_diffDualY]

/-- Explicit coordinate formula for `diffVectV hC` in terms of `y = diffDualY hC` when
`m = 3`. -/
theorem diffVectV_three_eq_of_eq [CompleteSpace X] {C : Fin 3 → Set X}
    (hC : IsConvexSetFamily C) {y : PiLp 2 (fun _ : Fin 3 ↦ X)} (hy : y = diffDualY hC) :
    diffVectV hC = -WithLp.toLp 2 ![y 1, y 2, y 0] := by
  subst hy
  exact diffVectV_three_eq hC

/-- Explicit formulas for `diffVectE hC` and `diffVectV hC` when `y` satisfies the three-set
certificate conditions for `m = 3`. -/
theorem eq_diffVectE_and_diffVectV_of_verify_three [CompleteSpace X] {C : Fin 3 → Set X}
    (hC : IsConvexSetFamily C) {y : PiLp 2 (fun _ : Fin 3 ↦ X)}
    (hsum : y 0 + y 1 + y 2 = 0)
    (hseq : ∃ (c₀ c₁ c₂ x : ℕ → X),
      (∀ n, c₀ n ∈ C 0 ∧ c₁ n ∈ C 1 ∧ c₂ n ∈ C 2) ∧
        Tendsto (fun n ↦ c₀ n + x n) atTop
          (𝓝 ((1 / 6 : ℝ) • (-3 • y 0 + y 1 - y 2))) ∧
        Tendsto (fun n ↦ c₁ n + x n) atTop
          (𝓝 ((1 / 6 : ℝ) • (-y 0 - 3 • y 1 + y 2))) ∧
        Tendsto (fun n ↦ c₂ n + x n) atTop
          (𝓝 ((1 / 6 : ℝ) • (y 0 - y 1 - 3 • y 2))))
    (hle : ∀ c₀ ∈ C 0, ∀ c₁ ∈ C 1, ∀ c₂ ∈ C 2,
      ⟪y 0, c₀⟫_ℝ + ⟪y 1, c₁⟫_ℝ + ⟪y 2, c₂⟫_ℝ ≤
        -(1 / 2 : ℝ) * (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 + ‖y 2‖ ^ 2)) :
    y = diffDualY hC ∧
      diffVectE hC =
        WithLp.toLp 2
          ![(1 / 6 : ℝ) • (-3 • y 0 + y 1 - y 2),
            (1 / 6 : ℝ) • (-y 0 - 3 • y 1 + y 2),
            (1 / 6 : ℝ) • (y 0 - y 1 - 3 • y 2)] ∧
      diffVectV hC = -WithLp.toLp 2 ![y 1, y 2, y 0] := by
  have hy := (eq_diffDualY_three_iff hC).mpr ⟨hsum, hseq, hle⟩
  exact ⟨hy, diffVectE_three_eq_of_eq hC hy, diffVectV_three_eq_of_eq hC hy⟩

/-- Recovering `diffDualY hC` from `diffVectV hC` via `-bR 3 X (diffVectV hC)` when `m = 3`. -/
theorem diffDualY_three_eq_neg_bR_diffVectV [CompleteSpace X] {C : Fin 3 → Set X}
    (hC : IsConvexSetFamily C) :
    diffDualY hC = -WithLp.toLp 2 ![diffVectV hC 2, diffVectV hC 0, diffVectV hC 1] := by
  rw [diffDualY_eq_neg_bR_diffVectV hC]
  ext i
  fin_cases i
  · simp [bR_apply]
  · simp [bR_apply]
  · simp [bR_apply]

/-- For any cycle `z ∈ bZ C`, the difference vector satisfies
`diffVectV hC = (bR m X).adjoint z - z`. -/
theorem diffVectV_eq_bR_adjoint_sub_of_mem_bZ {m : ℕ} [NeZero m] [CompleteSpace X]
    {C : Fin m → Set X} (hC : IsConvexSetFamily C) {z : PiLp 2 (fun _ : Fin m ↦ X)}
    (hz : z ∈ bZ C) :
    diffVectV hC = (bR m X).adjoint z - z := by
  have he : diffVectE hC = z - bP_D m X z := (diffVectE_eq_sub_bP_D_of_mem_bZ hC hz).1
  have hPz_mem : bP_D m X z ∈ bD m X := by
    rw [← fixSubmodule_bR_eq_bD m X, bP_D_def]
    exact MonotoneOperator.avgProj_apply_mem_fixSubmodule
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)) (pow_bR_eq_one m X) z
  have hRadj : (bR m X).adjoint (bP_D m X z) = bP_D m X z := by
    ext i
    rw [bR_adjoint_apply]
    exact (mem_bD_iff m X).mp hPz_mem (i + 1) i
  rw [diffVectV_def, he, map_sub, hRadj]
  abel

end CaseMThree

section ThreeLines

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Every affine line `c +ᵥ (Submodule.span ℝ {u} : Set X)` is nonempty. -/
theorem nonempty_vadd_span_singleton (c u : X) :
    (c +ᵥ (Submodule.span ℝ {u} : Set X)).Nonempty :=
  ⟨c, (0 : X), (Submodule.span ℝ {u}).zero_mem, add_zero c⟩

/-- Every affine line `c +ᵥ (Submodule.span ℝ {u} : Set X)` is closed. -/
theorem isClosed_vadd_span_singleton (c u : X) :
    IsClosed (c +ᵥ (Submodule.span ℝ {u} : Set X)) := by
  have hsub : IsClosed (Submodule.span ℝ {u} : Set X) :=
    Submodule.isClosed_of_finiteDimensional (Submodule.span ℝ {u})
  exact hsub.vadd c

/-- Every affine line `c +ᵥ (Submodule.span ℝ {u} : Set X)` is convex. -/
theorem convex_vadd_span_singleton (c u : X) :
    Convex ℝ (c +ᵥ (Submodule.span ℝ {u} : Set X)) :=
  (Submodule.span ℝ {u}).convex.vadd c

/-- Nearest-point projection onto an affine line `c +ᵥ (Submodule.span ℝ {u} : Set X)` with
`⟪c, u⟫_ℝ = 0` and `‖u‖ = 1`. -/
theorem nearestPointProj_vadd_span_singleton [CompleteSpace X] {c u : X}
    (hc : ⟪c, u⟫_ℝ = 0) (hu : ‖u‖ = 1) (x : X) :
    Metric.nearestPointProj (c +ᵥ (Submodule.span ℝ {u} : Set X)) x = c + ⟪u, x⟫_ℝ • u := by
  let L : Set X := c +ᵥ (Submodule.span ℝ {u} : Set X)
  have hne : L.Nonempty := nonempty_vadd_span_singleton c u
  have hcl : IsClosed L := isClosed_vadd_span_singleton c u
  have hcv : Convex ℝ L := convex_vadd_span_singleton c u
  have hunp : x ∈ Metric.unpSet L := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hne hcl hcv]
    trivial
  have hp_mem : c + ⟪u, x⟫_ℝ • u ∈ Metric.metricProjSet L x := by
    rw [Metric.mem_metricProjSet_iff_inner_le_zero hcv]
    refine ⟨?_, fun q hq ↦ ?_⟩
    · refine ⟨⟪u, x⟫_ℝ • u, Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
      rfl
    · rcases hq with ⟨v, hv, rfl⟩
      rcases Submodule.mem_span_singleton.mp hv with ⟨t, rfl⟩
      have hdiff : (c +ᵥ (t • u)) - (c + ⟪u, x⟫_ℝ • u) = (t - ⟪u, x⟫_ℝ) • u := by
        rw [vadd_eq_add]
        module
      rw [hdiff, inner_smul_right, inner_sub_left, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm x u, hc]
      ring_nf
      exact le_rfl
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp hp_mem).symm

/-- Three affine lines form a `IsConvexSetFamily`. -/
theorem isConvexSetFamily_threeLines (c u : Fin 3 → X) :
    IsConvexSetFamily (fun i : Fin 3 ↦ c i +ᵥ (Submodule.span ℝ {u i} : Set X)) := by
  rw [isConvexSetFamily_iff]
  intro i
  exact ⟨nonempty_vadd_span_singleton (c i) (u i),
    isClosed_vadd_span_singleton (c i) (u i),
    convex_vadd_span_singleton (c i) (u i)⟩

private lemma eq_smul_of_norm_eq_one_of_abs_inner_eq_one {u v : X} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : |⟪u, v⟫_ℝ| = 1) :
    v = ⟪u, v⟫_ℝ • u := by
  have hsq : ⟪u, v⟫_ℝ ^ 2 = 1 := by
    rw [← sq_abs, huv, one_pow]
  have hnorm_sq : ‖v - ⟪u, v⟫_ℝ • u‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hu, hv, real_inner_comm u v]
    nlinarith [hsq]
  have hzero : v - ⟪u, v⟫_ℝ • u = 0 := by
    rw [← norm_eq_zero]
    nlinarith [norm_nonneg (v - ⟪u, v⟫_ℝ • u)]
  exact sub_eq_zero.mp hzero

private lemma span_singleton_eq_of_norm_eq_one_of_abs_inner_eq_one {u v : X}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : |⟪u, v⟫_ℝ| = 1) :
    Submodule.span ℝ {v} = Submodule.span ℝ {u} := by
  have hvu : v = ⟪u, v⟫_ℝ • u := eq_smul_of_norm_eq_one_of_abs_inner_eq_one hu hv huv
  have huv_eq : u = ⟪u, v⟫_ℝ • v := by
    have hsq : ⟪u, v⟫_ℝ ^ 2 = 1 := by rw [← sq_abs, huv, one_pow]
    nth_rw 2 [hvu]
    rw [smul_smul, ← sq, hsq, one_smul]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem, hvu]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, huv_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- For three unit vectors, `|⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ| ≤ 1` and hence
`⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ ≤ 1`. -/
theorem threeLines_inner_prod_le_one {u : Fin 3 → X} (hu : ∀ i, ‖u i‖ = 1) :
    ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ ≤ 1 := by
  have h21 : |⟪u 2, u 1⟫_ℝ| ≤ 1 := by
    simpa [hu 2, hu 1] using abs_real_inner_le_norm (u 2) (u 1)
  have h10 : |⟪u 1, u 0⟫_ℝ| ≤ 1 := by
    simpa [hu 1, hu 0] using abs_real_inner_le_norm (u 1) (u 0)
  have h02 : |⟪u 0, u 2⟫_ℝ| ≤ 1 := by
    simpa [hu 0, hu 2] using abs_real_inner_le_norm (u 0) (u 2)
  have habs : |⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ| ≤ 1 := by
    rw [abs_mul, abs_mul]
    have h210 : |⟪u 2, u 1⟫_ℝ| * |⟪u 1, u 0⟫_ℝ| ≤ 1 := by
      nlinarith [h21, h10, abs_nonneg ⟪u 2, u 1⟫_ℝ, abs_nonneg ⟪u 1, u 0⟫_ℝ]
    nlinarith [h210, h02, abs_nonneg ⟪u 2, u 1⟫_ℝ, abs_nonneg ⟪u 1, u 0⟫_ℝ,
      abs_nonneg ⟪u 0, u 2⟫_ℝ]
  exact (abs_le.mp habs).2

/-- Equivalence between `< 1` and `≠ 1` for the triple inner product of three unit vectors. -/
theorem threeLines_inner_prod_lt_one_iff_ne_one {u : Fin 3 → X} (hu : ∀ i, ‖u i‖ = 1) :
    ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ < 1 ↔
      ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ ≠ 1 :=
  ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne (threeLines_inner_prod_le_one hu) hne⟩

/-- In the parallel case `⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ = 1` with unit directions,
all three directions generate the same line `Submodule.span ℝ {u 0}` and satisfy
`|⟪u 0, u i⟫_ℝ| = 1`. -/
theorem threeLines_span_eq_of_parallel {u : Fin 3 → X} (hu : ∀ i, ‖u i‖ = 1)
    (hpara : ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ = 1) (i : Fin 3) :
    Submodule.span ℝ {u i} = Submodule.span ℝ {u 0} := by
  have h21 : |⟪u 2, u 1⟫_ℝ| ≤ 1 := by
    simpa [hu 2, hu 1] using abs_real_inner_le_norm (u 2) (u 1)
  have h10 : |⟪u 1, u 0⟫_ℝ| ≤ 1 := by
    simpa [hu 1, hu 0] using abs_real_inner_le_norm (u 1) (u 0)
  have h02 : |⟪u 0, u 2⟫_ℝ| ≤ 1 := by
    simpa [hu 0, hu 2] using abs_real_inner_le_norm (u 0) (u 2)
  have habs1 : |⟪u 2, u 1⟫_ℝ| * |⟪u 1, u 0⟫_ℝ| * |⟪u 0, u 2⟫_ℝ| = 1 := by
    rw [← abs_mul, ← abs_mul, hpara, abs_one]
  have h21_02 : |⟪u 2, u 1⟫_ℝ| * |⟪u 0, u 2⟫_ℝ| ≤ 1 := by
    nlinarith [h21, h02, abs_nonneg ⟪u 2, u 1⟫_ℝ, abs_nonneg ⟪u 0, u 2⟫_ℝ]
  have h21_10 : |⟪u 2, u 1⟫_ℝ| * |⟪u 1, u 0⟫_ℝ| ≤ 1 := by
    nlinarith [h21, h10, abs_nonneg ⟪u 2, u 1⟫_ℝ, abs_nonneg ⟪u 1, u 0⟫_ℝ]
  have habs_10 : |⟪u 1, u 0⟫_ℝ| * (|⟪u 2, u 1⟫_ℝ| * |⟪u 0, u 2⟫_ℝ|) = 1 := by linarith
  have habs_02 : |⟪u 0, u 2⟫_ℝ| * (|⟪u 2, u 1⟫_ℝ| * |⟪u 1, u 0⟫_ℝ|) = 1 := by linarith
  have h10_eq : |⟪u 1, u 0⟫_ℝ| = 1 := by
    nlinarith [abs_nonneg ⟪u 1, u 0⟫_ℝ, h10, h21_02, habs_10]
  have h02_eq : |⟪u 0, u 2⟫_ℝ| = 1 := by
    nlinarith [abs_nonneg ⟪u 0, u 2⟫_ℝ, h02, h21_10, habs_02]
  fin_cases i
  · rfl
  · rw [real_inner_comm] at h10_eq
    exact span_singleton_eq_of_norm_eq_one_of_abs_inner_eq_one (hu 0) (hu 1) h10_eq
  · exact span_singleton_eq_of_norm_eq_one_of_abs_inner_eq_one (hu 0) (hu 2) h02_eq

private lemma parallel_inner_base_eq_zero {c u : Fin 3 → X}
    (hc : ∀ i, ⟪c i, u i⟫_ℝ = 0) (hu : ∀ i, ‖u i‖ = 1)
    (hpara : ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ = 1) (i : Fin 3) :
    ⟪c i, u 0⟫_ℝ = 0 := by
  have hspan := threeLines_span_eq_of_parallel hu hpara i
  have hmem : u 0 ∈ Submodule.span ℝ {u i} := by
    rw [hspan]
    exact Submodule.subset_span rfl
  rcases Submodule.mem_span_singleton.mp hmem with ⟨t, ht⟩
  rw [← ht, inner_smul_right, hc i, mul_zero]

private lemma parallel_abs_inner_zero_eq_one {u : Fin 3 → X} (hu : ∀ i, ‖u i‖ = 1)
    (hpara : ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ = 1) (i : Fin 3) :
    |⟪u 0, u i⟫_ℝ| = 1 := by
  have hspan := threeLines_span_eq_of_parallel hu hpara i
  have hmem : u i ∈ Submodule.span ℝ {u 0} := by
    rw [← hspan]
    exact Submodule.subset_span rfl
  rcases Submodule.mem_span_singleton.mp hmem with ⟨t, ht⟩
  have hnorm : |t| = 1 := by
    have h1 : ‖t • u 0‖ = 1 := by rw [ht]; exact hu i
    rw [norm_smul, hu 0, mul_one, Real.norm_eq_abs] at h1
    exact h1
  rw [← ht, inner_smul_right, real_inner_self_eq_norm_sq, hu 0, one_pow, mul_one, hnorm]

private lemma parallel_proj_eq {c u : Fin 3 → X} (hc : ∀ i, ⟪c i, u i⟫_ℝ = 0)
    (hu : ∀ i, ‖u i‖ = 1) (hpara : ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ = 1)
    [CompleteSpace X] (i : Fin 3) (x : X) :
    Metric.nearestPointProj (c i +ᵥ (Submodule.span ℝ {u i} : Set X)) x =
      c i + ⟪u 0, x⟫_ℝ • u 0 := by
  rw [nearestPointProj_vadd_span_singleton (hc i) (hu i)]
  have habs : |⟪u 0, u i⟫_ℝ| = 1 := parallel_abs_inner_zero_eq_one hu hpara i
  have hui : u i = ⟪u 0, u i⟫_ℝ • u 0 :=
    eq_smul_of_norm_eq_one_of_abs_inner_eq_one (hu 0) (hu i) habs
  have hsq : ⟪u 0, u i⟫_ℝ ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
  conv_lhs => rw [hui]
  rw [real_inner_smul_left, smul_smul]
  have heq : ⟪u 0, u i⟫_ℝ * ⟪u 0, x⟫_ℝ * ⟪u 0, u i⟫_ℝ = ⟪u 0, x⟫_ℝ := by
    calc
      ⟪u 0, u i⟫_ℝ * ⟪u 0, x⟫_ℝ * ⟪u 0, u i⟫_ℝ = ⟪u 0, u i⟫_ℝ ^ 2 * ⟪u 0, x⟫_ℝ := by ring
      _ = ⟪u 0, x⟫_ℝ := by rw [hsq, one_mul]
  rw [heq]

/-- Cycle set `bZ` for three parallel lines. -/
theorem threeLines_parallel_bZ [CompleteSpace X] {c u : Fin 3 → X}
    (hc : ∀ i, ⟪c i, u i⟫_ℝ = 0) (hu : ∀ i, ‖u i‖ = 1)
    (hpara : ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ = 1) :
    bZ (fun i : Fin 3 ↦ c i +ᵥ (Submodule.span ℝ {u i} : Set X)) =
      WithLp.toLp 2 ![c 0, c 1, c 2] +ᵥ
        (Submodule.span ℝ {WithLp.toLp 2 ![u 0, u 0, u 0]} :
          Set (PiLp 2 (fun _ : Fin 3 ↦ X))) := by
  let C : Fin 3 → Set X := fun i ↦ c i +ᵥ (Submodule.span ℝ {u i} : Set X)
  have hC : IsConvexSetFamily C := isConvexSetFamily_threeLines c u
  ext z
  rw [mem_bZ_iff_coord hC, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe,
    Submodule.mem_span_singleton]
  constructor
  · intro hz
    refine ⟨⟪u 0, z 0⟫_ℝ, ?_⟩
    have h02 : ⟪u 0, z 2⟫_ℝ = ⟪u 0, z 0⟫_ℝ := by
      have hz0 := hz 0
      rw [parallel_proj_eq hc hu hpara 0] at hz0
      have h0 := congrArg (fun w ↦ ⟪u 0, w⟫_ℝ) hz0
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu 0, one_pow,
        mul_one, real_inner_comm (c 0) (u 0), hc 0, zero_add] at h0
      exact h0.symm
    have h10 : ⟪u 0, z 1⟫_ℝ = ⟪u 0, z 0⟫_ℝ := by
      have hz1 := hz 1
      rw [parallel_proj_eq hc hu hpara 1] at hz1
      have h1 := congrArg (fun w ↦ ⟪u 0, w⟫_ℝ) hz1
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu 0, one_pow,
        mul_one, real_inner_comm (c 1) (u 0),
        parallel_inner_base_eq_zero hc hu hpara 1, zero_add] at h1
      exact h1
    ext i
    fin_cases i
    · have hz0 := hz 0
      rw [parallel_proj_eq hc hu hpara 0] at hz0
      change ⟪u 0, z 0⟫_ℝ • u 0 = -c 0 + z 0
      conv_rhs => rw [hz0, show (0 : Fin 3) - 1 = 2 by decide, h02]
      module
    · have hz1 := hz 1
      rw [parallel_proj_eq hc hu hpara 1] at hz1
      change ⟪u 0, z 0⟫_ℝ • u 0 = -c 1 + z 1
      conv_rhs => rw [hz1, show (1 : Fin 3) - 1 = 0 by decide]
      module
    · have hz2 := hz 2
      rw [parallel_proj_eq hc hu hpara 2] at hz2
      change ⟪u 0, z 0⟫_ℝ • u 0 = -c 2 + z 2
      conv_rhs => rw [hz2, show (2 : Fin 3) - 1 = 1 by decide, h10]
      module
  · rintro ⟨t, ht⟩ i
    have hzi : ∀ j : Fin 3, z j = c j + t • u 0 := fun j ↦ by
      fin_cases j
      · have hj := congrArg (fun w : PiLp 2 (fun _ : Fin 3 ↦ X) ↦ w 0) ht
        change t • u 0 = -c 0 + z 0 at hj
        change z 0 = c 0 + t • u 0
        rw [← neg_add_eq_iff_eq_add.mp hj.symm]
      · have hj := congrArg (fun w : PiLp 2 (fun _ : Fin 3 ↦ X) ↦ w 1) ht
        change t • u 0 = -c 1 + z 1 at hj
        change z 1 = c 1 + t • u 0
        rw [← neg_add_eq_iff_eq_add.mp hj.symm]
      · have hj := congrArg (fun w : PiLp 2 (fun _ : Fin 3 ↦ X) ↦ w 2) ht
        change t • u 0 = -c 2 + z 2 at hj
        change z 2 = c 2 + t • u 0
        rw [← neg_add_eq_iff_eq_add.mp hj.symm]
    rw [parallel_proj_eq hc hu hpara i, hzi i, hzi (i - 1), inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu 0, one_pow, mul_one,
      real_inner_comm (c (i - 1)) (u 0), parallel_inner_base_eq_zero hc hu hpara (i - 1),
      zero_add]

/-- Difference vector `diffVectV` for three parallel lines. -/
theorem threeLines_parallel_diffVectV [CompleteSpace X] {c u : Fin 3 → X}
    (hc : ∀ i, ⟪c i, u i⟫_ℝ = 0) (hu : ∀ i, ‖u i‖ = 1)
    (hpara : ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ = 1)
    (hC : IsConvexSetFamily (fun i : Fin 3 ↦ c i +ᵥ (Submodule.span ℝ {u i} : Set X))) :
    diffVectV hC = WithLp.toLp 2 ![c 1 - c 0, c 2 - c 1, c 0 - c 2] := by
  let bz : PiLp 2 (fun _ : Fin 3 ↦ X) := WithLp.toLp 2 ![c 0, c 1, c 2]
  have hbz : bz ∈ bZ (fun i : Fin 3 ↦ c i +ᵥ (Submodule.span ℝ {u i} : Set X)) := by
    rw [threeLines_parallel_bZ hc hu hpara]
    refine ⟨0, (Submodule.span ℝ {WithLp.toLp 2 ![u 0, u 0, u 0]}).zero_mem, ?_⟩
    dsimp only
    rw [vadd_eq_add, add_zero]
  rw [diffVectV_eq_bR_adjoint_sub_of_mem_bZ hC hbz]
  ext i
  fin_cases i
  · simp [bz, bR_adjoint_apply]
  · simp [bz, bR_adjoint_apply]
  · simp [bz, bR_adjoint_apply]

/-- Specialization of `threeLines_parallel_bZ` when `u 0 = u₀ ∧ u 1 = u₀ ∧ u 2 = u₀`. -/
theorem threeLines_parallel_bZ_of_eq [CompleteSpace X] {c u : Fin 3 → X} {u₀ : X}
    (hc : ∀ i, ⟪c i, u i⟫_ℝ = 0) (hu₀ : ‖u₀‖ = 1)
    (hu_eq : u 0 = u₀ ∧ u 1 = u₀ ∧ u 2 = u₀) :
    bZ (fun i : Fin 3 ↦ c i +ᵥ (Submodule.span ℝ {u i} : Set X)) =
      WithLp.toLp 2 ![c 0, c 1, c 2] +ᵥ
        (Submodule.span ℝ {WithLp.toLp 2 ![u₀, u₀, u₀]} :
          Set (PiLp 2 (fun _ : Fin 3 ↦ X))) := by
  have hu : ∀ i : Fin 3, ‖u i‖ = 1 := fun i ↦ by
    fin_cases i
    · simpa [hu_eq.1] using hu₀
    · simpa [hu_eq.2.1] using hu₀
    · simpa [hu_eq.2.2] using hu₀
  have hpara : ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ = 1 := by
    rw [hu_eq.1, hu_eq.2.1, hu_eq.2.2, real_inner_self_eq_norm_sq, hu₀]
    norm_num
  rw [threeLines_parallel_bZ hc hu hpara, hu_eq.1]

/-- Specialization of `threeLines_parallel_diffVectV` when `u 0 = u₀ ∧ u 1 = u₀ ∧ u 2 = u₀`. -/
theorem threeLines_parallel_diffVectV_of_eq [CompleteSpace X] {c u : Fin 3 → X} {u₀ : X}
    (hc : ∀ i, ⟪c i, u i⟫_ℝ = 0) (hu₀ : ‖u₀‖ = 1)
    (hu_eq : u 0 = u₀ ∧ u 1 = u₀ ∧ u 2 = u₀)
    (hC : IsConvexSetFamily (fun i : Fin 3 ↦ c i +ᵥ (Submodule.span ℝ {u i} : Set X))) :
    diffVectV hC = WithLp.toLp 2 ![c 1 - c 0, c 2 - c 1, c 0 - c 2] := by
  have hu : ∀ i : Fin 3, ‖u i‖ = 1 := fun i ↦ by
    fin_cases i
    · simpa [hu_eq.1] using hu₀
    · simpa [hu_eq.2.1] using hu₀
    · simpa [hu_eq.2.2] using hu₀
  have hpara : ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ = 1 := by
    rw [hu_eq.1, hu_eq.2.1, hu_eq.2.2, real_inner_self_eq_norm_sq, hu₀]
    norm_num
  exact threeLines_parallel_diffVectV hc hu hpara hC

/-- Specialization of `threeLines_parallel_bZ` when all three lines share the same unit
direction `u₀`. -/
theorem threeLines_sameDir_bZ [CompleteSpace X] {c : Fin 3 → X} {u₀ : X}
    (hc : ∀ i, ⟪c i, u₀⟫_ℝ = 0) (hu₀ : ‖u₀‖ = 1) :
    bZ (fun i : Fin 3 ↦ c i +ᵥ (Submodule.span ℝ {u₀} : Set X)) =
      WithLp.toLp 2 ![c 0, c 1, c 2] +ᵥ
        (Submodule.span ℝ {WithLp.toLp 2 ![u₀, u₀, u₀]} :
          Set (PiLp 2 (fun _ : Fin 3 ↦ X))) := by
  have hu : ∀ _ : Fin 3, ‖u₀‖ = 1 := fun _ ↦ hu₀
  have hpara : ⟪u₀, u₀⟫_ℝ * ⟪u₀, u₀⟫_ℝ * ⟪u₀, u₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu₀]
    norm_num
  exact threeLines_parallel_bZ hc hu hpara

/-- Specialization of `threeLines_parallel_diffVectV` when all three lines share the same unit
direction `u₀`. -/
theorem threeLines_sameDir_diffVectV [CompleteSpace X] {c : Fin 3 → X} {u₀ : X}
    (hc : ∀ i, ⟪c i, u₀⟫_ℝ = 0) (hu₀ : ‖u₀‖ = 1)
    (hC : IsConvexSetFamily (fun i : Fin 3 ↦ c i +ᵥ (Submodule.span ℝ {u₀} : Set X))) :
    diffVectV hC = WithLp.toLp 2 ![c 1 - c 0, c 2 - c 1, c 0 - c 2] := by
  have hu : ∀ _ : Fin 3, ‖u₀‖ = 1 := fun _ ↦ hu₀
  have hpara : ⟪u₀, u₀⟫_ℝ * ⟪u₀, u₀⟫_ℝ * ⟪u₀, u₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu₀]
    norm_num
  exact threeLines_parallel_diffVectV hc hu hpara hC

/-- Denominator `1 - ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ` for three non-parallel
lines. -/
def threeLinesNotParaDenom (u : Fin 3 → X) : ℝ :=
  1 - ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ

/-- Definitional unfolding of `threeLinesNotParaDenom`. -/
theorem threeLinesNotParaDenom_def (u : Fin 3 → X) :
    threeLinesNotParaDenom u = 1 - ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ := by rfl

/-- Positivity of `threeLinesNotParaDenom u` when not all three lines are parallel. -/
theorem threeLinesNotParaDenom_pos {u : Fin 3 → X}
    (hnot : ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ < 1) :
    0 < threeLinesNotParaDenom u := by
  rw [threeLinesNotParaDenom_def]
  exact sub_pos.mpr hnot

/-- Explicit scalar coordinate `ρ i` along `u i` of the unique cycle for three non-parallel
lines. -/
noncomputable def threeLinesNotParaCoeff (c u : Fin 3 → X) (i : Fin 3) : ℝ :=
  (⟪u i, c (i - 1)⟫_ℝ + ⟪u i, u (i - 1)⟫_ℝ * ⟪u (i - 1), c (i + 1)⟫_ℝ +
      ⟪u i, u (i - 1)⟫_ℝ * ⟪u (i - 1), u (i + 1)⟫_ℝ * ⟪u (i + 1), c i⟫_ℝ) /
    threeLinesNotParaDenom u

/-- Definitional unfolding of `threeLinesNotParaCoeff`. -/
theorem threeLinesNotParaCoeff_def (c u : Fin 3 → X) (i : Fin 3) :
    threeLinesNotParaCoeff c u i =
      (⟪u i, c (i - 1)⟫_ℝ + ⟪u i, u (i - 1)⟫_ℝ * ⟪u (i - 1), c (i + 1)⟫_ℝ +
          ⟪u i, u (i - 1)⟫_ℝ * ⟪u (i - 1), u (i + 1)⟫_ℝ * ⟪u (i + 1), c i⟫_ℝ) /
        threeLinesNotParaDenom u := by rfl

/-- Expanded formula for `threeLinesNotParaCoeff c u 0`. -/
theorem threeLinesNotParaCoeff_zero (c u : Fin 3 → X) :
    threeLinesNotParaCoeff c u 0 =
      (⟪u 0, c 2⟫_ℝ + ⟪u 0, u 2⟫_ℝ * ⟪u 2, c 1⟫_ℝ +
          ⟪u 0, u 2⟫_ℝ * ⟪u 2, u 1⟫_ℝ * ⟪u 1, c 0⟫_ℝ) /
        threeLinesNotParaDenom u := by
  rw [threeLinesNotParaCoeff_def]
  have hm : (0 : Fin 3) - 1 = 2 := by decide
  have hp : (0 : Fin 3) + 1 = 1 := by decide
  rw [hm, hp]

/-- Expanded formula for `threeLinesNotParaCoeff c u 1`. -/
theorem threeLinesNotParaCoeff_one (c u : Fin 3 → X) :
    threeLinesNotParaCoeff c u 1 =
      (⟪u 1, c 0⟫_ℝ + ⟪u 1, u 0⟫_ℝ * ⟪u 0, c 2⟫_ℝ +
          ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ * ⟪u 2, c 1⟫_ℝ) /
        threeLinesNotParaDenom u := by
  rw [threeLinesNotParaCoeff_def]
  have hm : (1 : Fin 3) - 1 = 0 := by decide
  have hp : (1 : Fin 3) + 1 = 2 := by decide
  rw [hm, hp]

/-- Expanded formula for `threeLinesNotParaCoeff c u 2`. -/
theorem threeLinesNotParaCoeff_two (c u : Fin 3 → X) :
    threeLinesNotParaCoeff c u 2 =
      (⟪u 2, c 1⟫_ℝ + ⟪u 2, u 1⟫_ℝ * ⟪u 1, c 0⟫_ℝ +
          ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, c 2⟫_ℝ) /
        threeLinesNotParaDenom u := by
  rw [threeLinesNotParaCoeff_def]
  have hm : (2 : Fin 3) - 1 = 1 := by decide
  have hp : (2 : Fin 3) + 1 = 0 := by decide
  rw [hm, hp]

/-- Unique cycle vector for three non-parallel lines. -/
noncomputable def threeLinesNotParaCycle (c u : Fin 3 → X) : PiLp 2 (fun _ : Fin 3 ↦ X) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ c i + threeLinesNotParaCoeff c u i • u i)

/-- Definitional unfolding of `threeLinesNotParaCycle`. -/
theorem threeLinesNotParaCycle_def (c u : Fin 3 → X) :
    threeLinesNotParaCycle c u =
      WithLp.toLp 2 (fun i : Fin 3 ↦ c i + threeLinesNotParaCoeff c u i • u i) := by rfl

/-- Coordinatewise evaluation of `threeLinesNotParaCycle`. -/
@[simp, grind =]
theorem threeLinesNotParaCycle_apply (c u : Fin 3 → X) (i : Fin 3) :
    threeLinesNotParaCycle c u i = c i + threeLinesNotParaCoeff c u i • u i := by rfl

/-- Explicit 3-tuple form of `threeLinesNotParaCycle`. -/
theorem threeLinesNotParaCycle_eq_vec (c u : Fin 3 → X) :
    threeLinesNotParaCycle c u =
      WithLp.toLp 2
        ![c 0 + threeLinesNotParaCoeff c u 0 • u 0,
          c 1 + threeLinesNotParaCoeff c u 1 • u 1,
          c 2 + threeLinesNotParaCoeff c u 2 • u 2] := by
  ext i
  fin_cases i <;> rfl

private lemma threeLinesNotParaCoeff_recurrence {u : Fin 3 → X} (c : Fin 3 → X)
    (hnot : ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ < 1) (i : Fin 3) :
    threeLinesNotParaCoeff c u i =
      ⟪u i, c (i - 1)⟫_ℝ + ⟪u i, u (i - 1)⟫_ℝ * threeLinesNotParaCoeff c u (i - 1) := by
  have hden : threeLinesNotParaDenom u ≠ 0 := (threeLinesNotParaDenom_pos hnot).ne'
  fin_cases i
  · change threeLinesNotParaCoeff c u 0 =
      ⟪u 0, c 2⟫_ℝ + ⟪u 0, u 2⟫_ℝ * threeLinesNotParaCoeff c u 2
    rw [threeLinesNotParaCoeff_zero, threeLinesNotParaCoeff_two]
    field_simp [hden]
    rw [threeLinesNotParaDenom_def]
    ring
  · change threeLinesNotParaCoeff c u 1 =
      ⟪u 1, c 0⟫_ℝ + ⟪u 1, u 0⟫_ℝ * threeLinesNotParaCoeff c u 0
    rw [threeLinesNotParaCoeff_one, threeLinesNotParaCoeff_zero]
    field_simp [hden]
    rw [threeLinesNotParaDenom_def]
    ring
  · change threeLinesNotParaCoeff c u 2 =
      ⟪u 2, c 1⟫_ℝ + ⟪u 2, u 1⟫_ℝ * threeLinesNotParaCoeff c u 1
    rw [threeLinesNotParaCoeff_two, threeLinesNotParaCoeff_one]
    field_simp [hden]
    rw [threeLinesNotParaDenom_def]
    ring

/-- Cycle set `bZ` for three non-parallel lines is a singleton `{threeLinesNotParaCycle c u}`. -/
theorem threeLines_notpara_bZ_eq_singleton [CompleteSpace X] {c u : Fin 3 → X}
    (hc : ∀ i, ⟪c i, u i⟫_ℝ = 0) (hu : ∀ i, ‖u i‖ = 1)
    (hnot : ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ < 1) :
    bZ (fun i : Fin 3 ↦ c i +ᵥ (Submodule.span ℝ {u i} : Set X)) =
      {threeLinesNotParaCycle c u} := by
  let C : Fin 3 → Set X := fun i ↦ c i +ᵥ (Submodule.span ℝ {u i} : Set X)
  have hC : IsConvexSetFamily C := isConvexSetFamily_threeLines c u
  have hden : threeLinesNotParaDenom u ≠ 0 := (threeLinesNotParaDenom_pos hnot).ne'
  ext z
  rw [mem_bZ_iff_coord hC, Set.mem_singleton_iff]
  constructor
  · intro hz
    have hcoord : ∀ i : Fin 3, z i = c i + ⟪u i, z (i - 1)⟫_ℝ • u i := fun i ↦ by
      rw [hz i, nearestPointProj_vadd_span_singleton (hc i) (hu i)]
    let r : Fin 3 → ℝ := fun i ↦ ⟪u i, z (i - 1)⟫_ℝ
    have hr_rec : ∀ i : Fin 3, r i = ⟪u i, c (i - 1)⟫_ℝ + ⟪u i, u (i - 1)⟫_ℝ * r (i - 1) :=
      fun i ↦ by
        dsimp only [r]
        rw [hcoord (i - 1), inner_add_right, real_inner_smul_right]
        ring
    have h01 : r 0 = ⟪u 0, c 2⟫_ℝ + ⟪u 0, u 2⟫_ℝ * r 2 := by
      simpa [show (0 : Fin 3) - 1 = 2 by decide] using hr_rec 0
    have h12 : r 1 = ⟪u 1, c 0⟫_ℝ + ⟪u 1, u 0⟫_ℝ * r 0 := by
      simpa [show (1 : Fin 3) - 1 = 0 by decide] using hr_rec 1
    have h20 : r 2 = ⟪u 2, c 1⟫_ℝ + ⟪u 2, u 1⟫_ℝ * r 1 := by
      simpa [show (2 : Fin 3) - 1 = 1 by decide] using hr_rec 2
    have hr0 : r 0 = threeLinesNotParaCoeff c u 0 := by
      rw [threeLinesNotParaCoeff_zero]
      refine (eq_div_iff hden).mpr ?_
      rw [threeLinesNotParaDenom_def]
      calc
        r 0 * (1 - ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ)
            = r 0 - ⟪u 0, u 2⟫_ℝ * (⟪u 2, u 1⟫_ℝ * (⟪u 1, u 0⟫_ℝ * r 0)) := by ring
        _ = ⟪u 0, c 2⟫_ℝ + ⟪u 0, u 2⟫_ℝ * ⟪u 2, c 1⟫_ℝ +
              ⟪u 0, u 2⟫_ℝ * ⟪u 2, u 1⟫_ℝ * ⟪u 1, c 0⟫_ℝ := by
            nth_rw 1 [h01]
            rw [h20, h12]
            ring
    have hr1 : r 1 = threeLinesNotParaCoeff c u 1 := by
      have hrec := threeLinesNotParaCoeff_recurrence c hnot 1
      rw [show (1 : Fin 3) - 1 = 0 by decide] at hrec
      rw [h12, hr0, ← hrec]
    have hr2 : r 2 = threeLinesNotParaCoeff c u 2 := by
      have hrec := threeLinesNotParaCoeff_recurrence c hnot 2
      rw [show (2 : Fin 3) - 1 = 1 by decide] at hrec
      rw [h20, hr1, ← hrec]
    ext i
    rw [threeLinesNotParaCycle_apply, hcoord i]
    fin_cases i
    · change c 0 + r 0 • u 0 = c 0 + threeLinesNotParaCoeff c u 0 • u 0
      rw [hr0]
    · change c 1 + r 1 • u 1 = c 1 + threeLinesNotParaCoeff c u 1 • u 1
      rw [hr1]
    · change c 2 + r 2 • u 2 = c 2 + threeLinesNotParaCoeff c u 2 • u 2
      rw [hr2]
  · intro hz i
    subst hz
    rw [nearestPointProj_vadd_span_singleton (hc i) (hu i), threeLinesNotParaCycle_apply,
      threeLinesNotParaCycle_apply, inner_add_right, real_inner_smul_right,
      mul_comm (threeLinesNotParaCoeff c u (i - 1)) ⟪u i, u (i - 1)⟫_ℝ,
      ← threeLinesNotParaCoeff_recurrence c hnot i]

/-- Cycle set `bZ` for three non-parallel lines in explicit 3-tuple form. -/
theorem threeLines_notpara_bZ [CompleteSpace X] {c u : Fin 3 → X}
    (hc : ∀ i, ⟪c i, u i⟫_ℝ = 0) (hu : ∀ i, ‖u i‖ = 1)
    (hnot : ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ < 1) :
    bZ (fun i : Fin 3 ↦ c i +ᵥ (Submodule.span ℝ {u i} : Set X)) =
      {WithLp.toLp 2
        ![c 0 + threeLinesNotParaCoeff c u 0 • u 0,
          c 1 + threeLinesNotParaCoeff c u 1 • u 1,
          c 2 + threeLinesNotParaCoeff c u 2 • u 2]} := by
  rw [threeLines_notpara_bZ_eq_singleton hc hu hnot, threeLinesNotParaCycle_eq_vec]

/-- Difference vector `diffVectV` for three non-parallel lines. -/
theorem threeLines_notpara_diffVectV [CompleteSpace X] {c u : Fin 3 → X}
    (hc : ∀ i, ⟪c i, u i⟫_ℝ = 0) (hu : ∀ i, ‖u i‖ = 1)
    (hnot : ⟪u 2, u 1⟫_ℝ * ⟪u 1, u 0⟫_ℝ * ⟪u 0, u 2⟫_ℝ < 1)
    (hC : IsConvexSetFamily (fun i : Fin 3 ↦ c i +ᵥ (Submodule.span ℝ {u i} : Set X))) :
    diffVectV hC =
      WithLp.toLp 2
        ![threeLinesNotParaCycle c u 1 - threeLinesNotParaCycle c u 0,
          threeLinesNotParaCycle c u 2 - threeLinesNotParaCycle c u 1,
          threeLinesNotParaCycle c u 0 - threeLinesNotParaCycle c u 2] := by
  have hz : threeLinesNotParaCycle c u ∈
      bZ (fun i : Fin 3 ↦ c i +ᵥ (Submodule.span ℝ {u i} : Set X)) := by
    rw [threeLines_notpara_bZ_eq_singleton hc hu hnot]
    exact Set.mem_singleton _
  rw [diffVectV_eq_bR_adjoint_sub_of_mem_bZ hC hz]
  ext i
  fin_cases i
  · simp [bR_adjoint_apply]
  · simp [bR_adjoint_apply]
  · simp [bR_adjoint_apply]

end ThreeLines

end Papers.arxiv_2012_04784
