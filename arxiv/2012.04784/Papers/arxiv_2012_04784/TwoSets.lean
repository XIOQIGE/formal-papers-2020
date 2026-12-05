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
# The Two-Set Case and Two Lines

Formalization of Section 4 of Alwadani, Bauschke, Revalski, and Wang, *The difference vectors for
convex sets and a resolution of the geometry conjecture* (`arXiv:2012.04784`), under standard Lean
axioms.

## Main declarations

Unless prefixed, all declarations live in `namespace Papers.arxiv_2012_04784`:
- `bR_two_adjoint`, `bT_two_eq_zero`: specializations $\mathbf{R}^* = \mathbf{R}$ and
  $\mathbf{T} = 0$ for $m = 2$.
- `neg_closure_bD_sub_bC_eq`, `zero_mem_enlargedDualOp_two_iff`,
  `diffDualY_two_eq_proj_two_smul`, `diffDualY_two_eq_two_smul_proj`, `diffVectE_two_eq`,
  `diffVectE_two_eq_proj_neg`, `diffVectE_two_eq_proj_add`, `diffVectV_two_eq_neg_bR_diffDualY`:
  product-space projection formulas (`e:200805e`, `e:200805a`, `e:200805c`).
- `nearestPointProj_closure_sub_zero_neg`, `diffDualY_two_coord`, `diffVectE_two_coord`,
  `diffVectV_two_eq_diffDualY`, `diffVectV_two_coord`, `diffVectV_two_apply_zero`,
  `diffVectV_two_apply_one`, `diffVectV_two_apply_one_eq_neg`, `diffVectV_two_apply`,
  `twoSets_diffVectV_prop`, `cyclicProj_two_zero`, `cyclicProj_two_one`, `fixedSetF_two_zero`,
  `fixedSetF_two_one`, `fixedSetF_two_zero_proj`, `fixedSetF_two_one_proj`: ambient-space
  projection formulas (`e:200805b`, `e:200805b+`, `e:200805f`), the proposition for $\mathbf{v}$,
  and the two-set fixed-point characterizations.
- `isConvexSetFamily_twoLines`, `nearestPointProj_affineLine`, `mem_bZ_twoLines_iff`,
  `twoLines_cycle_param_eq`, `twoLines_parallel_bZ`, `twoLines_parallel_diffVect`,
  `twoLinesRho₀`, `twoLinesRho₀_def`, `twoLinesRho₁`, `twoLinesRho₁_def`,
  `twoLines_nonparallel_bZ`, `twoLines_nonparallel_diffVect`: explicit descriptions of
  $\mathbf{Z}$, $\mathbf{v}$, $\mathbf{y}$, and $\mathbf{e}$ for two parallel or non-parallel
  lines.

## Source correspondence

- `finalandarxiv.tex`: Section 4 (, lines
  1377–1592), including Subsections 4.1 (`e:200805e`–`e:200805f`, Proposition at lines 1496–1498)
  and 4.2 (, lines 1500–1592).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2012_04784

open Filter Set Topology
open scoped Pointwise InnerProductSpace MonotoneOperator

section OperatorSimplifications

variable (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- For `m = 2`, the circular right shift `bR 2 X` is self-adjoint:
`(bR 2 X).adjoint = bR 2 X`. -/
theorem bR_two_adjoint [CompleteSpace X] : (bR 2 X).adjoint = bR 2 X := by
  ext x i
  rw [bR_adjoint_apply, bR_apply]
  fin_cases i <;> rfl

/-- For `m = 2`, the skew-symmetric displacement operator vanishes: `bT 2 X = 0`. -/
theorem bT_two_eq_zero : bT 2 X = 0 := by
  ext x
  rw [bT_def, MonotoneOperator.skewDispOp_apply, zero_apply]
  have hIco : Finset.Ico 1 2 = {1} := rfl
  rw [hIco, Finset.sum_singleton]
  norm_num

end OperatorSimplifications

section ProductSpaceFormulas

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma closure_neg_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Set H) :
    closure (-S) = -closure S := by
  have hneg : ∀ T : Set H, -T = (-1 : ℝ) • T := fun T ↦ by
    ext x
    simp
  rw [hneg S, hneg (closure S), closure_smul₀]

/-- Identity `-(closure ((bD 2 X : Set _) - bC C)) = closure (bC C + (bD 2 X : Set _))`. -/
theorem neg_closure_bD_sub_bC_eq (C : Fin 2 → Set X) :
    -(closure ((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C)) =
      closure (bC C + (bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X)))) := by
  have hset :
      -((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C) =
        bC C + (bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) := by
    ext z
    simp only [Set.mem_neg, Set.mem_sub, Set.mem_add, SetLike.mem_coe]
    constructor
    · rintro ⟨d, hd, c, hc, hdc⟩
      refine ⟨c, hc, -d, (bD 2 X).neg_mem hd, ?_⟩
      have hdz : c - d = z := by
        calc
          c - d = -(d - c) := by abel
          _ = -(-z) := by rw [hdc]
          _ = z := neg_neg z
      simpa [sub_eq_add_neg] using hdz
    · rintro ⟨c, hc, d, hd, hcd⟩
      refine ⟨-d, (bD 2 X).neg_mem hd, c, hc, ?_⟩
      rw [← hcd]
      abel
  rw [← closure_neg_eq, hset]

private lemma nearestPointProj_smul_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {r : ℝ} (hr : r ≠ 0) :
    Metric.nearestPointProj (r • S) 0 = r • Metric.nearestPointProj S 0 := by
  have hrS_ne : (r • S).Nonempty := hS_ne.smul_set
  have hrS_closed : IsClosed (r • S) := by
    rw [← Set.image_smul]
    exact (Homeomorph.smulOfNeZero r hr).isClosed_image.mpr hS_closed
  have hrS_conv : Convex ℝ (r • S) := hS_conv.smul r
  have hunp : (0 : H) ∈ Metric.unpSet (r • S) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hrS_ne hrS_closed hrS_conv]
    trivial
  have hunpS : (0 : H) ∈ Metric.unpSet S := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv]
    trivial
  have hmem : r • Metric.nearestPointProj S 0 ∈ Metric.metricProjSet (r • S) 0 := by
    rw [Metric.mem_metricProjSet_iff_inner_le_zero hrS_conv]
    refine ⟨Set.smul_mem_smul_set (Metric.nearestPointProj_mem_of_mem_unpSet hunpS), ?_⟩
    rintro q ⟨y, hy, rfl⟩
    have hle := (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
      hS_ne hS_closed hS_conv 0).2 y hy
    have heq :
        ⟪(0 : H) - r • Metric.nearestPointProj S 0,
            r • y - r • Metric.nearestPointProj S 0⟫_ℝ =
          (r * r) *
            ⟪(0 : H) - Metric.nearestPointProj S 0, y - Metric.nearestPointProj S 0⟫_ℝ := by
      rw [zero_sub, zero_sub, ← smul_sub, inner_neg_left, inner_smul_left, inner_smul_right,
        inner_neg_left, RCLike.conj_to_real]
      ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg r) hle
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp hmem).symm

private lemma nearestPointProj_neg_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) :
    Metric.nearestPointProj (-S) 0 = -Metric.nearestPointProj S 0 := by
  have hneg : -S = (-1 : ℝ) • S := by
    ext x
    simp
  rw [hneg, nearestPointProj_smul_zero hS_ne hS_closed hS_conv (by norm_num), neg_one_smul]

private lemma bD_sub_bC_props {C : Fin 2 → Set X} (hC : IsConvexSetFamily C) :
    (closure ((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C)).Nonempty ∧
      IsClosed (closure ((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C)) ∧
      Convex ℝ (closure ((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C)) := by
  refine ⟨?_, isClosed_closure, ?_⟩
  · exact (Set.Nonempty.sub ⟨0, (bD 2 X).zero_mem⟩ hC.bC_props.1).closure
  · exact ((bD 2 X).convex.sub hC.bC_props.2.2).closure

private lemma bC_add_bD_props {C : Fin 2 → Set X} (hC : IsConvexSetFamily C) :
    (closure (bC C + (bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))))).Nonempty ∧
      IsClosed (closure (bC C + (bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))))) ∧
      Convex ℝ (closure (bC C + (bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))))) := by
  refine ⟨?_, isClosed_closure, ?_⟩
  · exact (hC.bC_props.1.add ⟨0, (bD 2 X).zero_mem⟩).closure
  · exact (hC.bC_props.2.2.add (bD 2 X).convex).closure

section CompleteProductSpace

variable [CompleteSpace X] {C : Fin 2 → Set X} (hC : IsConvexSetFamily C)

/-- For `m = 2`, `diffVectE hC = -(1 / 2) • diffDualY hC`. -/
theorem diffVectE_two_eq :
    diffVectE hC = -(1 / 2 : ℝ) • diffDualY hC := by
  rw [diffVectE_def, bT_two_eq_zero, zero_apply, sub_zero, neg_smul]

/-- For `m = 2`, `diffVectE hC` is the nearest-point projection of `0` onto
`closure (bC C + bD 2 X)` (`e:200805a`). -/
theorem diffVectE_two_eq_proj_add :
    diffVectE hC =
      Metric.nearestPointProj
        (closure (bC C + (bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))))) 0 := by
  obtain ⟨hne, hcl, hcv⟩ := bC_add_bD_props hC
  have hunp : (0 : PiLp 2 (fun _ : Fin 2 ↦ X)) ∈
      Metric.unpSet (closure (bC C + (bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))))) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hne hcl hcv]
    trivial
  have hnc := VariationalAnalysis.mem_convexNormalCone_iff.mp
    (diffDualY_mem_convexNormalCone_closure hC)
  have hmem : diffVectE hC ∈
      Metric.metricProjSet
        (closure (bC C + (bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))))) 0 := by
    rw [Metric.mem_metricProjSet_iff_inner_le_zero hcv]
    refine ⟨hnc.1, fun q hq ↦ ?_⟩
    have hdiff : (0 : PiLp 2 (fun _ : Fin 2 ↦ X)) - diffVectE hC =
        (1 / 2 : ℝ) • diffDualY hC := by
      rw [zero_sub, diffVectE_two_eq hC, neg_smul, neg_neg]
    rw [hdiff, inner_smul_left, RCLike.conj_to_real]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hnc.2 q hq)
  exact Metric.eq_nearestPointProj_of_mem_unpSet hunp hmem

/-- For `m = 2`, `diffVectE hC` equals `Metric.nearestPointProj (-closure (bD 2 X - bC C)) 0`
(`e:200805a`). -/
theorem diffVectE_two_eq_proj_neg :
    diffVectE hC =
      Metric.nearestPointProj
        (-closure ((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C)) 0 := by
  rw [diffVectE_two_eq_proj_add, neg_closure_bD_sub_bC_eq]

/-- For `m = 2`, `diffDualY hC = 2 • Metric.nearestPointProj (closure (bD 2 X - bC C)) 0`. -/
theorem diffDualY_two_eq_two_smul_proj :
    diffDualY hC =
      (2 : ℝ) •
        Metric.nearestPointProj
          (closure ((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C)) 0 := by
  obtain ⟨hne, hcl, hcv⟩ := bD_sub_bC_props hC
  have he := diffVectE_two_eq_proj_neg hC
  rw [diffVectE_two_eq hC, nearestPointProj_neg_zero hne hcl hcv, neg_smul] at he
  have hhalf : (1 / 2 : ℝ) • diffDualY hC =
      Metric.nearestPointProj (closure ((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C)) 0 :=
    neg_injective he
  calc
    diffDualY hC = (2 : ℝ) • ((1 / 2 : ℝ) • diffDualY hC) := by
      rw [smul_smul]; norm_num
    _ = (2 : ℝ) •
        Metric.nearestPointProj
          (closure ((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C)) 0 := by
      rw [hhalf]

/-- For `m = 2`, `diffDualY hC = Metric.nearestPointProj (2 • closure (bD 2 X - bC C)) 0`
(`e:200805e`). -/
theorem diffDualY_two_eq_proj_two_smul :
    diffDualY hC =
      Metric.nearestPointProj
        ((2 : ℝ) • closure ((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C)) 0 := by
  obtain ⟨hne, hcl, hcv⟩ := bD_sub_bC_props hC
  rw [diffDualY_two_eq_two_smul_proj hC, nearestPointProj_smul_zero hne hcl hcv (by norm_num)]

include hC in
/-- Equivalence `0 ∈ enlargedDualOp C y ↔ y = P_{2 • closure (bD - bC)}(0)` for `m = 2`
(`e:200805e`). -/
theorem zero_mem_enlargedDualOp_two_iff (y : PiLp 2 (fun _ : Fin 2 ↦ X)) :
    (0 : PiLp 2 (fun _ : Fin 2 ↦ X)) ∈ enlargedDualOp C y ↔
      y = Metric.nearestPointProj
        ((2 : ℝ) • closure ((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C)) 0 := by
  rw [← diffDualY_two_eq_proj_two_smul hC]
  exact ⟨diffDualY_unique hC, fun hy ↦ hy ▸ diffDualY_spec hC⟩

/-- For `m = 2`, `diffVectV hC = -bR 2 X (diffDualY hC)` (`e:200805c`). -/
theorem diffVectV_two_eq_neg_bR_diffDualY :
    diffVectV hC = -bR 2 X (diffDualY hC) := by
  rw [diffVectV_eq_neg_bR_adjoint_diffDualY, bR_two_adjoint]

end CompleteProductSpace

end ProductSpaceFormulas

section AmbientSpaceFormulas

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma closure_sub_props {A B : Set X} (hA_ne : A.Nonempty) (hA_cv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_cv : Convex ℝ B) :
    (closure (A - B)).Nonempty ∧ IsClosed (closure (A - B)) ∧ Convex ℝ (closure (A - B)) :=
  ⟨(hA_ne.sub hB_ne).closure, isClosed_closure, (hA_cv.sub hB_cv).closure⟩

/-- Symmetry of the nearest-point projection of `0` onto `closure (C 0 - C 1)`:
`P_{closure (C 0 - C 1)}(0) = -P_{closure (C 1 - C 0)}(0)`. -/
theorem nearestPointProj_closure_sub_zero_neg {C : Fin 2 → Set X} (hC : IsConvexSetFamily C) :
    Metric.nearestPointProj (closure (C 0 - C 1)) 0 =
      -Metric.nearestPointProj (closure (C 1 - C 0)) 0 := by
  obtain ⟨hne, hcl, hcv⟩ := closure_sub_props (hC.nonempty 1) (hC.convex 1)
    (hC.nonempty 0) (hC.convex 0)
  have hneg : closure (C 0 - C 1) = -closure (C 1 - C 0) := by
    have hset : C 0 - C 1 = -(C 1 - C 0) := by
      ext x
      simp only [Set.mem_sub, Set.mem_neg]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨b, hb, a, ha, by abel⟩
      · rintro ⟨b, hb, a, ha, h⟩
        exact ⟨a, ha, b, hb, by rw [← neg_sub, h, neg_neg]⟩
    rw [← closure_neg_eq, hset]
  rw [hneg, nearestPointProj_neg_zero hne hcl hcv]

/-- Ambient-space formula for `diffDualY hC` (`e:200805b`):
`diffDualY hC = (P_{closure (C 1 - C 0)}(0), P_{closure (C 0 - C 1)}(0))`. -/
theorem diffDualY_two_coord {C : Fin 2 → Set X} (hC : IsConvexSetFamily C) :
    diffDualY hC =
      WithLp.toLp 2
        ![Metric.nearestPointProj (closure (C 1 - C 0)) 0,
          Metric.nearestPointProj (closure (C 0 - C 1)) 0] := by
  set y : X := Metric.nearestPointProj (closure (C 1 - C 0)) 0
  set p : PiLp 2 (fun _ : Fin 2 ↦ X) := WithLp.toLp 2 ![y, -y]
  have hp_eq :
      WithLp.toLp 2
          ![Metric.nearestPointProj (closure (C 1 - C 0)) 0,
            Metric.nearestPointProj (closure (C 0 - C 1)) 0] = p := by
    rw [nearestPointProj_closure_sub_zero_neg hC]
  rw [hp_eq, diffDualY_two_eq_proj_two_smul hC]
  have hp_mem :
      p ∈ (2 : ℝ) • closure ((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C) := by
    rw [← closure_smul₀]
    let f : X → PiLp 2 (fun _ : Fin 2 ↦ X) := fun u ↦ WithLp.toLp 2 ![u, -u]
    have hf_cont : Continuous f := by
      have hvec : Continuous (fun u : X ↦ ![u, -u]) := by
        rw [continuous_pi_iff]
        intro i
        fin_cases i
        · exact continuous_id
        · exact continuous_neg
      exact Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ X)) hvec
    have hsub : f '' (C 1 - C 0) ⊆
        (2 : ℝ) • ((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C) := by
      rintro _ ⟨u, hu, rfl⟩
      rcases Set.mem_sub.mp hu with ⟨c₁, hc₁, c₀, hc₀, rfl⟩
      let d : PiLp 2 (fun _ : Fin 2 ↦ X) :=
        WithLp.toLp 2 ![(1 / 2 : ℝ) • (c₀ + c₁), (1 / 2 : ℝ) • (c₀ + c₁)]
      let c : PiLp 2 (fun _ : Fin 2 ↦ X) := WithLp.toLp 2 ![c₀, c₁]
      refine ⟨d - c, Set.sub_mem_sub ?_ ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_bD_iff]
        intro i j
        fin_cases i <;> fin_cases j <;> rfl
      · rw [mem_bC_iff]
        intro i
        fin_cases i
        · exact hc₀
        · exact hc₁
      · ext i
        fin_cases i
        · simp only [f, d, c, PiLp.smul_apply, PiLp.sub_apply]
          change (2 : ℝ) • ((1 / 2 : ℝ) • (c₀ + c₁) - c₀) = c₁ - c₀
          module
        · simp only [f, d, c, PiLp.smul_apply, PiLp.sub_apply]
          change (2 : ℝ) • ((1 / 2 : ℝ) • (c₀ + c₁) - c₁) = -(c₁ - c₀)
          module
    have hy_mem : y ∈ closure (C 1 - C 0) := by
      obtain ⟨hne10, hcl10, hcv10⟩ := closure_sub_props (hC.nonempty 1) (hC.convex 1)
        (hC.nonempty 0) (hC.convex 0)
      have hunp10 : (0 : X) ∈ Metric.unpSet (closure (C 1 - C 0)) := by
        rw [Metric.unpSet_eq_univ_of_isClosed_convex hne10 hcl10 hcv10]
        trivial
      exact Metric.nearestPointProj_mem_of_mem_unpSet hunp10
    exact closure_mono hsub (image_closure_subset_closure_image hf_cont ⟨y, hy_mem, rfl⟩)
  obtain ⟨hne_b, hcl_b, hcv_b⟩ := bD_sub_bC_props hC
  have h2ne : ((2 : ℝ) • closure ((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C)).Nonempty :=
    hne_b.smul_set
  have h2cl :
      IsClosed ((2 : ℝ) • closure ((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C)) := by
    rw [← Set.image_smul]
    exact (Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)).isClosed_image.mpr hcl_b
  have h2cv : Convex ℝ ((2 : ℝ) • closure ((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C)) :=
    hcv_b.smul (2 : ℝ)
  have hunp2 : (0 : PiLp 2 (fun _ : Fin 2 ↦ X)) ∈
      Metric.unpSet ((2 : ℝ) • closure ((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C)) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex h2ne h2cl h2cv]
    trivial
  have hmetric : p ∈
      Metric.metricProjSet
        ((2 : ℝ) • closure ((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C)) 0 := by
    rw [Metric.mem_metricProjSet_iff_inner_le_zero h2cv]
    refine ⟨hp_mem, ?_⟩
    rw [← closure_smul₀]
    have hclosed : IsClosed
        {q : PiLp 2 (fun _ : Fin 2 ↦ X) | ⟪(0 : PiLp 2 (fun _ : Fin 2 ↦ X)) - p, q - p⟫_ℝ ≤ 0} :=
      isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const
    refine closure_minimal ?_ hclosed
    rintro _ ⟨w, hw, rfl⟩
    rcases Set.mem_sub.mp hw with ⟨d, hd, c, hc, rfl⟩
    change ⟪(0 : PiLp 2 (fun _ : Fin 2 ↦ X)) - p, (2 : ℝ) • (d - c) - p⟫_ℝ ≤ 0
    have hd1 : d 1 = d 0 := (mem_bD_iff 2 X).mp hd 1 0
    have hc0 : c 0 ∈ C 0 := (mem_bC_iff.mp hc) 0
    have hc1 : c 1 ∈ C 1 := (mem_bC_iff.mp hc) 1
    have hp0 : p 0 = y := rfl
    have hp1 : p 1 = -y := rfl
    have hinner_eq :
        ⟪(0 : PiLp 2 (fun _ : Fin 2 ↦ X)) - p, (2 : ℝ) • (d - c) - p⟫_ℝ =
          2 * ⟪(0 : X) - y, (c 1 - c 0) - y⟫_ℝ := by
      have hA :
          ⟪(0 : X) - p 0, (2 : ℝ) • (d 0 - c 0) - p 0⟫_ℝ =
            -2 * ⟪y, d 0 - c 0⟫_ℝ + ⟪y, y⟫_ℝ := by
        rw [hp0, zero_sub, inner_neg_left, inner_sub_right, real_inner_smul_right]
        ring
      have hB :
          ⟪(0 : X) - p 1, (2 : ℝ) • (d 1 - c 1) - p 1⟫_ℝ =
            2 * ⟪y, d 0 - c 1⟫_ℝ + ⟪y, y⟫_ℝ := by
        rw [hp1, hd1, zero_sub, neg_neg, sub_neg_eq_add, inner_add_right,
          real_inner_smul_right]
      have hC' :
          2 * ⟪(0 : X) - y, (c 1 - c 0) - y⟫_ℝ =
            -2 * ⟪y, c 1 - c 0⟫_ℝ + 2 * ⟪y, y⟫_ℝ := by
        rw [zero_sub, inner_neg_left, inner_sub_right]
        ring
      rw [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply,
        PiLp.sub_apply, PiLp.sub_apply, PiLp.zero_apply, PiLp.zero_apply,
        PiLp.smul_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.sub_apply,
        hA, hB, hC', inner_sub_right, inner_sub_right, inner_sub_right]
      ring
    rw [hinner_eq]
    obtain ⟨hne10, hcl10, hcv10⟩ := closure_sub_props (hC.nonempty 1) (hC.convex 1)
      (hC.nonempty 0) (hC.convex 0)
    have hy_nc := (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
      hne10 hcl10 hcv10 0).2 (c 1 - c 0) (subset_closure (Set.sub_mem_sub hc1 hc0))
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hy_nc
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp2 hmetric).symm

/-- Ambient-space formula for `diffVectE hC` (`e:200805b+`):
`diffVectE hC = (1 / 2) • (P_{closure (C 0 - C 1)}(0), P_{closure (C 1 - C 0)}(0))`. -/
theorem diffVectE_two_coord {C : Fin 2 → Set X} (hC : IsConvexSetFamily C) :
    diffVectE hC =
      (1 / 2 : ℝ) • WithLp.toLp 2
        ![Metric.nearestPointProj (closure (C 0 - C 1)) 0,
          Metric.nearestPointProj (closure (C 1 - C 0)) 0] := by
  rw [diffVectE_two_eq hC, diffDualY_two_coord hC, nearestPointProj_closure_sub_zero_neg hC]
  ext i
  fin_cases i <;> simp [neg_smul]

/-- For `m = 2`, `diffVectV hC = diffDualY hC` (`e:200805f`). -/
theorem diffVectV_two_eq_diffDualY {C : Fin 2 → Set X} (hC : IsConvexSetFamily C) :
    diffVectV hC = diffDualY hC := by
  rw [diffVectV_two_eq_neg_bR_diffDualY hC, diffDualY_two_coord hC,
    nearestPointProj_closure_sub_zero_neg hC]
  ext i
  fin_cases i <;> simp

/-- Ambient-space formula for `diffVectV hC` (`e:200805f`):
`diffVectV hC = (P_{closure (C 1 - C 0)}(0), P_{closure (C 0 - C 1)}(0))`. -/
theorem diffVectV_two_coord {C : Fin 2 → Set X} (hC : IsConvexSetFamily C) :
    diffVectV hC =
      WithLp.toLp 2
        ![Metric.nearestPointProj (closure (C 1 - C 0)) 0,
          Metric.nearestPointProj (closure (C 0 - C 1)) 0] := by
  rw [diffVectV_two_eq_diffDualY hC, diffDualY_two_coord hC]

/-- First coordinate of `diffVectV hC` for `m = 2`: `v 0 = P_{closure (C 1 - C 0)}(0)`. -/
theorem diffVectV_two_apply_zero {C : Fin 2 → Set X} (hC : IsConvexSetFamily C) :
    diffVectV hC 0 = Metric.nearestPointProj (closure (C 1 - C 0)) 0 := by
  rw [diffVectV_two_coord hC]
  rfl

/-- Second coordinate of `diffVectV hC` for `m = 2`: `v 1 = P_{closure (C 0 - C 1)}(0)`. -/
theorem diffVectV_two_apply_one {C : Fin 2 → Set X} (hC : IsConvexSetFamily C) :
    diffVectV hC 1 = Metric.nearestPointProj (closure (C 0 - C 1)) 0 := by
  rw [diffVectV_two_coord hC]
  rfl

/-- Relation between the two difference vectors: `v 1 = -v 0`. -/
theorem diffVectV_two_apply_one_eq_neg {C : Fin 2 → Set X} (hC : IsConvexSetFamily C) :
    diffVectV hC 1 = -diffVectV hC 0 := by
  rw [diffVectV_two_apply_one hC, diffVectV_two_apply_zero hC,
    nearestPointProj_closure_sub_zero_neg hC]

/-- Combined coordinate evaluations for `diffVectV hC` when `m = 2`. -/
theorem diffVectV_two_apply {C : Fin 2 → Set X} (hC : IsConvexSetFamily C) :
    diffVectV hC 0 = Metric.nearestPointProj (closure (C 1 - C 0)) 0 ∧
      diffVectV hC 1 = Metric.nearestPointProj (closure (C 0 - C 1)) 0 ∧
      diffVectV hC 1 = -diffVectV hC 0 :=
  ⟨diffVectV_two_apply_zero hC, diffVectV_two_apply_one hC, diffVectV_two_apply_one_eq_neg hC⟩

/-- Proposition (Section 4.1): for `m = 2`,
`v = (P_{closure (C 1 - C 0)}(0), P_{closure (C 0 - C 1)}(0)) = P_{2 • closure (bD - bC)}(0) =
2 • P_{closure (bD - bC)}(0)`. -/
theorem twoSets_diffVectV_prop {C : Fin 2 → Set X} (hC : IsConvexSetFamily C) :
    diffVectV hC =
        WithLp.toLp 2
          ![Metric.nearestPointProj (closure (C 1 - C 0)) 0,
            Metric.nearestPointProj (closure (C 0 - C 1)) 0] ∧
      diffVectV hC =
        Metric.nearestPointProj
          ((2 : ℝ) • closure ((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C)) 0 ∧
      diffVectV hC =
        (2 : ℝ) •
          Metric.nearestPointProj
            (closure ((bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))) - bC C)) 0 :=
  ⟨diffVectV_two_coord hC,
    (diffVectV_two_eq_diffDualY hC).trans (diffDualY_two_eq_proj_two_smul hC),
    (diffVectV_two_eq_diffDualY hC).trans (diffDualY_two_eq_two_smul_proj hC)⟩

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- Cyclic projection at index `0` for `m = 2`: `cyclicProj C 0 x = P_{C 0}(P_{C 1}(x))`. -/
theorem cyclicProj_two_zero (C : Fin 2 → Set X) (x : X) :
    cyclicProj C 0 x = Metric.nearestPointProj (C 0) (Metric.nearestPointProj (C 1) x) := by
  rw [cyclicProj_apply, cyclicStep_succ, cyclicStep_succ, cyclicStep_zero]
  rfl

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- Cyclic projection at index `1` for `m = 2`: `cyclicProj C 1 x = P_{C 1}(P_{C 0}(x))`. -/
theorem cyclicProj_two_one (C : Fin 2 → Set X) (x : X) :
    cyclicProj C 1 x = Metric.nearestPointProj (C 1) (Metric.nearestPointProj (C 0) x) := by
  rw [cyclicProj_apply, cyclicStep_succ, cyclicStep_succ, cyclicStep_zero]
  rfl

/-- Fixed-point set specialization at index `0` for `m = 2`:
`fixedSetF C 0 = C 0 ∩ (diffVectV hC 1 +ᵥ C 1)`. -/
theorem fixedSetF_two_zero {C : Fin 2 → Set X} (hC : IsConvexSetFamily C) :
    fixedSetF C 0 = C 0 ∩ (diffVectV hC 1 +ᵥ C 1) := by
  rw [geometry_conjecture hC 0]
  have hsub0 : (0 : Fin 2) - Fin.ofNat 2 0 = 0 := by decide
  have hsub1 : (0 : Fin 2) - Fin.ofNat 2 1 = 1 := by decide
  have hsh0 : diffShift (diffVectV hC) 0 0 = 0 := diffShift_zero _ _
  have hsh1 : diffShift (diffVectV hC) 0 1 = diffVectV hC 1 := by
    rw [diffShift_succ, diffShift_zero, zero_add, hsub1]
  ext x
  simp only [Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0 (by decide)
      rwa [hsub0, hsh0, zero_vadd] at h0
    · have h1 := h 1 (by decide)
      rwa [hsub1, hsh1] at h1
  · rintro ⟨hx0, hx1⟩ k hk
    interval_cases k
    · rwa [hsub0, hsh0, zero_vadd]
    · rwa [hsub1, hsh1]

/-- Fixed-point set specialization at index `1` for `m = 2`:
`fixedSetF C 1 = C 1 ∩ (diffVectV hC 0 +ᵥ C 0)`. -/
theorem fixedSetF_two_one {C : Fin 2 → Set X} (hC : IsConvexSetFamily C) :
    fixedSetF C 1 = C 1 ∩ (diffVectV hC 0 +ᵥ C 0) := by
  rw [geometry_conjecture hC 1]
  have hsub0 : (1 : Fin 2) - Fin.ofNat 2 0 = 1 := by decide
  have hsub1 : (1 : Fin 2) - Fin.ofNat 2 1 = 0 := by decide
  have hsh0 : diffShift (diffVectV hC) 1 0 = 0 := diffShift_zero _ _
  have hsh1 : diffShift (diffVectV hC) 1 1 = diffVectV hC 0 := by
    rw [diffShift_succ, diffShift_zero, zero_add, hsub1]
  ext x
  simp only [Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0 (by decide)
      rwa [hsub0, hsh0, zero_vadd] at h0
    · have h1 := h 1 (by decide)
      rwa [hsub1, hsh1] at h1
  · rintro ⟨hx1, hx0⟩ k hk
    interval_cases k
    · rwa [hsub0, hsh0, zero_vadd]
    · rwa [hsub1, hsh1]

/-- Explicit projection form of `fixedSetF C 0` for `m = 2`. -/
theorem fixedSetF_two_zero_proj {C : Fin 2 → Set X} (hC : IsConvexSetFamily C) :
    fixedSetF C 0 = C 0 ∩ (Metric.nearestPointProj (closure (C 0 - C 1)) 0 +ᵥ C 1) := by
  rw [fixedSetF_two_zero hC, diffVectV_two_apply_one hC]

/-- Explicit projection form of `fixedSetF C 1` for `m = 2`. -/
theorem fixedSetF_two_one_proj {C : Fin 2 → Set X} (hC : IsConvexSetFamily C) :
    fixedSetF C 1 = C 1 ∩ (Metric.nearestPointProj (closure (C 1 - C 0)) 0 +ᵥ C 0) := by
  rw [fixedSetF_two_one hC, diffVectV_two_apply_zero hC]

end AmbientSpaceFormulas

section TwoLines

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma affineLine_props (c u : X) :
    (c +ᵥ (Submodule.span ℝ {u} : Set X)).Nonempty ∧
      IsClosed (c +ᵥ (Submodule.span ℝ {u} : Set X)) ∧
      Convex ℝ (c +ᵥ (Submodule.span ℝ {u} : Set X)) := by
  have hspan_closed : IsClosed (Submodule.span ℝ ({u} : Set X) : Set X) := by
    have : FiniteDimensional ℝ (Submodule.span ℝ ({u} : Set X)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_singleton u)
    exact Submodule.isClosed_of_finiteDimensional _
  refine ⟨⟨c, 0, (Submodule.span ℝ {u}).zero_mem, by simp⟩, ?_, ?_⟩
  · have heq :
        c +ᵥ (Submodule.span ℝ {u} : Set X) =
          (fun x : X ↦ x - c) ⁻¹' (Submodule.span ℝ {u} : Set X) := by
      ext x
      simp [Set.mem_vadd_set_iff_neg_vadd_mem, sub_eq_neg_add]
    rw [heq]
    exact hspan_closed.preimage (continuous_id.sub continuous_const)
  · exact (Submodule.span ℝ ({u} : Set X)).convex.vadd c

/-- Any pair of affine lines `![c₀ +ᵥ span {u₀}, c₁ +ᵥ span {u₁}]` forms a convex set family. -/
theorem isConvexSetFamily_twoLines (c₀ u₀ c₁ u₁ : X) :
    IsConvexSetFamily
      ![c₀ +ᵥ (Submodule.span ℝ {u₀} : Set X), c₁ +ᵥ (Submodule.span ℝ {u₁} : Set X)] := by
  rw [isConvexSetFamily_iff]
  intro i
  fin_cases i
  · exact affineLine_props c₀ u₀
  · exact affineLine_props c₁ u₁

private lemma isConvexSetFamily_twoLines_of_eq {C : Fin 2 → Set X} {c₀ u₀ c₁ u₁ : X}
    (hC₀ : C 0 = c₀ +ᵥ (Submodule.span ℝ {u₀} : Set X))
    (hC₁ : C 1 = c₁ +ᵥ (Submodule.span ℝ {u₁} : Set X)) :
    IsConvexSetFamily C := by
  have heq : C = ![c₀ +ᵥ (Submodule.span ℝ {u₀} : Set X),
      c₁ +ᵥ (Submodule.span ℝ {u₁} : Set X)] := by
    ext i x
    fin_cases i <;> simp [hC₀, hC₁]
  rw [heq]
  exact isConvexSetFamily_twoLines c₀ u₀ c₁ u₁

/-- First cycle scalar parameter `ρ₀` for two non-parallel lines (`finalandarxiv.tex` L1583). -/
noncomputable def twoLinesRho₀ (c₀ u₀ c₁ u₁ : X) : ℝ :=
  (⟪u₀, c₁⟫_ℝ + ⟪u₀, u₁⟫_ℝ * ⟪u₁, c₀⟫_ℝ) / (1 - ⟪u₀, u₁⟫_ℝ ^ 2)

/-- Definitional unfolding of `twoLinesRho₀`. -/
theorem twoLinesRho₀_def (c₀ u₀ c₁ u₁ : X) :
    twoLinesRho₀ c₀ u₀ c₁ u₁ =
      (⟪u₀, c₁⟫_ℝ + ⟪u₀, u₁⟫_ℝ * ⟪u₁, c₀⟫_ℝ) / (1 - ⟪u₀, u₁⟫_ℝ ^ 2) := by
  rfl

/-- Second cycle scalar parameter `ρ₁` for two non-parallel lines (`finalandarxiv.tex` L1579). -/
noncomputable def twoLinesRho₁ (c₀ u₀ c₁ u₁ : X) : ℝ :=
  (⟪u₁, c₀⟫_ℝ + ⟪u₀, u₁⟫_ℝ * ⟪u₀, c₁⟫_ℝ) / (1 - ⟪u₀, u₁⟫_ℝ ^ 2)

/-- Definitional unfolding of `twoLinesRho₁`. -/
theorem twoLinesRho₁_def (c₀ u₀ c₁ u₁ : X) :
    twoLinesRho₁ c₀ u₀ c₁ u₁ =
      (⟪u₁, c₀⟫_ℝ + ⟪u₀, u₁⟫_ℝ * ⟪u₀, c₁⟫_ℝ) / (1 - ⟪u₀, u₁⟫_ℝ ^ 2) := by
  rfl

section CompleteTwoLines

variable [CompleteSpace X]

/-- Nearest-point projection onto an affine line `c +ᵥ span {u}` with `⟪c, u⟫_ℝ = 0` and
`‖u‖ = 1`: `P_{c + ℝ u}(x) = c + ⟪u, x⟫_ℝ • u`. -/
theorem nearestPointProj_affineLine {c u : X} (hcu : ⟪c, u⟫_ℝ = 0) (hu : ‖u‖ = 1) (x : X) :
    Metric.nearestPointProj (c +ᵥ (Submodule.span ℝ {u} : Set X)) x = c + ⟪u, x⟫_ℝ • u := by
  obtain ⟨hne, hcl, hcv⟩ := affineLine_props c u
  have hunp : x ∈ Metric.unpSet (c +ᵥ (Submodule.span ℝ {u} : Set X)) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hne hcl hcv]
    trivial
  have hmem : c + ⟪u, x⟫_ℝ • u ∈
      Metric.metricProjSet (c +ᵥ (Submodule.span ℝ {u} : Set X)) x := by
    rw [Metric.mem_metricProjSet_iff_inner_le_zero hcv]
    refine ⟨⟨⟪u, x⟫_ℝ • u,
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u)), rfl⟩, ?_⟩
    rintro q ⟨v, hv, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨t, rfl⟩
    have hq_sub : (c +ᵥ t • u) - (c + ⟪u, x⟫_ℝ • u) = (t - ⟪u, x⟫_ℝ) • u := by
      rw [vadd_eq_add, sub_smul]
      abel
    rw [hq_sub, inner_smul_right, inner_sub_left, inner_add_left, real_inner_smul_left,
      hcu, zero_add, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm x u,
      sub_self, mul_zero]
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp hmem).symm

/-- Any cycle `z ∈ bZ C` for two lines lies on `C 0 × C 1` and satisfies the projection
coupling equations. -/
theorem mem_bZ_twoLines_iff {C : Fin 2 → Set X} {c₀ u₀ c₁ u₁ : X}
    (hC₀ : C 0 = c₀ +ᵥ (Submodule.span ℝ {u₀} : Set X))
    (hC₁ : C 1 = c₁ +ᵥ (Submodule.span ℝ {u₁} : Set X))
    (hc₀ : ⟪c₀, u₀⟫_ℝ = 0) (hc₁ : ⟪c₁, u₁⟫_ℝ = 0) (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (ρ₀ ρ₁ : ℝ) :
    WithLp.toLp 2 ![c₀ + ρ₀ • u₀, c₁ + ρ₁ • u₁] ∈ bZ C ↔
      ρ₀ = ⟪u₀, c₁⟫_ℝ + ρ₁ * ⟪u₀, u₁⟫_ℝ ∧ ρ₁ = ⟪u₁, c₀⟫_ℝ + ρ₀ * ⟪u₀, u₁⟫_ℝ := by
  have hC : IsConvexSetFamily C := isConvexSetFamily_twoLines_of_eq hC₀ hC₁
  have hu₀_ne : u₀ ≠ 0 := by intro h; rw [h, norm_zero] at hu₀; norm_num at hu₀
  have hu₁_ne : u₁ ≠ 0 := by intro h; rw [h, norm_zero] at hu₁; norm_num at hu₁
  rw [mem_bZ_iff_coord hC]
  have hfor :
      (∀ i : Fin 2,
          WithLp.toLp 2 ![c₀ + ρ₀ • u₀, c₁ + ρ₁ • u₁] i =
            Metric.nearestPointProj (C i)
              (WithLp.toLp 2 ![c₀ + ρ₀ • u₀, c₁ + ρ₁ • u₁] (i - 1))) ↔
        (c₀ + ρ₀ • u₀ = Metric.nearestPointProj (C 0) (c₁ + ρ₁ • u₁) ∧
          c₁ + ρ₁ • u₁ = Metric.nearestPointProj (C 1) (c₀ + ρ₀ • u₀)) := by
    constructor
    · intro h
      exact ⟨h 0, h 1⟩
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · exact h0
      · exact h1
  rw [hfor, hC₀, hC₁, nearestPointProj_affineLine hc₀ hu₀, nearestPointProj_affineLine hc₁ hu₁]
  simp only [add_right_inj, smul_left_inj hu₀_ne, smul_left_inj hu₁_ne, inner_add_right,
    real_inner_smul_right, real_inner_comm u₁ u₀]

/-- Scalar cycle parameter identity (`e:200808a`):
`ρ₁ * (1 - ⟪u₀, u₁⟫_ℝ ^ 2) = ⟪c₀, u₁⟫_ℝ + ⟪u₀, u₁⟫_ℝ * ⟪u₀, c₁⟫_ℝ`. -/
theorem twoLines_cycle_param_eq {C : Fin 2 → Set X} {c₀ u₀ c₁ u₁ : X}
    (hC₀ : C 0 = c₀ +ᵥ (Submodule.span ℝ {u₀} : Set X))
    (hC₁ : C 1 = c₁ +ᵥ (Submodule.span ℝ {u₁} : Set X))
    (hc₀ : ⟪c₀, u₀⟫_ℝ = 0) (hc₁ : ⟪c₁, u₁⟫_ℝ = 0) (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    {ρ₀ ρ₁ : ℝ} (hz : WithLp.toLp 2 ![c₀ + ρ₀ • u₀, c₁ + ρ₁ • u₁] ∈ bZ C) :
    ρ₁ * (1 - ⟪u₀, u₁⟫_ℝ ^ 2) = ⟪c₀, u₁⟫_ℝ + ⟪u₀, u₁⟫_ℝ * ⟪u₀, c₁⟫_ℝ := by
  obtain ⟨h0, h1⟩ := (mem_bZ_twoLines_iff hC₀ hC₁ hc₀ hc₁ hu₀ hu₁ ρ₀ ρ₁).mp hz
  rw [h0, real_inner_comm c₀ u₁] at h1
  linarith

private lemma mem_bZ_twoLines_exists_coords {C : Fin 2 → Set X} {c₀ u₀ c₁ u₁ : X}
    (hC : IsConvexSetFamily C)
    (hC₀ : C 0 = c₀ +ᵥ (Submodule.span ℝ {u₀} : Set X))
    (hC₁ : C 1 = c₁ +ᵥ (Submodule.span ℝ {u₁} : Set X))
    {z : PiLp 2 (fun _ : Fin 2 ↦ X)} (hz : z ∈ bZ C) :
    ∃ ρ₀ ρ₁ : ℝ, z = WithLp.toLp 2 ![c₀ + ρ₀ • u₀, c₁ + ρ₁ • u₁] := by
  have hz_bC := ((mem_bZ_iff_sub_mem_bD_and_mem_bC hC).mp hz).2
  have hz0 : z 0 ∈ c₀ +ᵥ (Submodule.span ℝ {u₀} : Set X) := by
    rw [← hC₀]; exact (mem_bC_iff.mp hz_bC) 0
  have hz1 : z 1 ∈ c₁ +ᵥ (Submodule.span ℝ {u₁} : Set X) := by
    rw [← hC₁]; exact (mem_bC_iff.mp hz_bC) 1
  rcases hz0 with ⟨v₀, hv₀, hv₀_eq⟩
  rcases hz1 with ⟨v₁, hv₁, hv₁_eq⟩
  rcases Submodule.mem_span_singleton.mp hv₀ with ⟨ρ₀, rfl⟩
  rcases Submodule.mem_span_singleton.mp hv₁ with ⟨ρ₁, rfl⟩
  refine ⟨ρ₀, ρ₁, ?_⟩
  ext i
  fin_cases i
  · exact hv₀_eq.symm
  · exact hv₁_eq.symm

omit [CompleteSpace X] in
private lemma eq_or_eq_neg_of_inner_sq_eq_one {u₀ u₁ : X}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hpar : ⟪u₀, u₁⟫_ℝ ^ 2 = 1) :
    u₁ = u₀ ∨ u₁ = -u₀ := by
  have hcomm : ⟪u₁, u₀⟫_ℝ = ⟪u₀, u₁⟫_ℝ := real_inner_comm u₀ u₁
  rcases sq_eq_one_iff.mp hpar with h1 | hm1
  · left
    have hnorm : ‖u₁ - u₀‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu₁, hu₀, hcomm, h1]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  · right
    have hnorm : ‖u₁ + u₀‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hu₁, hu₀, hcomm, hm1]
      ring
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

private lemma twoSets_diffVect_of_mem_bZ {C : Fin 2 → Set X}
    (hC : IsConvexSetFamily C) {z : PiLp 2 (fun _ : Fin 2 ↦ X)} (hz : z ∈ bZ C) :
    diffVectV hC = WithLp.toLp 2 ![z 1 - z 0, z 0 - z 1] ∧
      diffDualY hC = diffVectV hC ∧
      diffVectE hC = (1 / 2 : ℝ) • WithLp.toLp 2 ![z 0 - z 1, z 1 - z 0] := by
  have he_sub := (diffVectE_eq_sub_bP_D_of_mem_bZ hC hz).1
  have he_coord :
      diffVectE hC = (1 / 2 : ℝ) • WithLp.toLp 2 ![z 0 - z 1, z 1 - z 0] := by
    rw [he_sub]
    ext i
    rw [PiLp.sub_apply, bP_D_apply, Fin.sum_univ_two, PiLp.smul_apply]
    fin_cases i
    · change z 0 - (2 : ℝ)⁻¹ • (z 0 + z 1) = (1 / 2 : ℝ) • (z 0 - z 1)
      rw [smul_add, smul_sub]
      module
    · change z 1 - (2 : ℝ)⁻¹ • (z 0 + z 1) = (1 / 2 : ℝ) • (z 1 - z 0)
      rw [smul_add, smul_sub]
      module
  have hy_coord : diffDualY hC = WithLp.toLp 2 ![z 1 - z 0, z 0 - z 1] := by
    rw [diffDualY_eq_bR_diffVectE_sub hC, he_coord]
    ext i
    rw [PiLp.sub_apply, bR_apply]
    fin_cases i
    · change (1 / 2 : ℝ) • (z 1 - z 0) - (1 / 2 : ℝ) • (z 0 - z 1) = z 1 - z 0
      module
    · change (1 / 2 : ℝ) • (z 0 - z 1) - (1 / 2 : ℝ) • (z 1 - z 0) = z 0 - z 1
      module
  have hv_eq : diffVectV hC = diffDualY hC := diffVectV_two_eq_diffDualY hC
  exact ⟨hv_eq.trans hy_coord, hv_eq.symm, he_coord⟩

/-- **Parallel lines**: when `⟪u₀, u₁⟫_ℝ ^ 2 = 1`, the set of cycles is
`bZ C = (c₀, c₁) +ᵥ span {(u₀, u₀)}`. -/
theorem twoLines_parallel_bZ {C : Fin 2 → Set X} {c₀ u₀ c₁ u₁ : X}
    (hC₀ : C 0 = c₀ +ᵥ (Submodule.span ℝ {u₀} : Set X))
    (hC₁ : C 1 = c₁ +ᵥ (Submodule.span ℝ {u₁} : Set X))
    (hc₀ : ⟪c₀, u₀⟫_ℝ = 0) (hc₁ : ⟪c₁, u₁⟫_ℝ = 0)
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hpar : ⟪u₀, u₁⟫_ℝ ^ 2 = 1) :
    bZ C =
      WithLp.toLp 2 ![c₀, c₁] +ᵥ
        (Submodule.span ℝ {WithLp.toLp 2 ![u₀, u₀]} :
          Set (PiLp 2 (fun _ : Fin 2 ↦ X))) := by
  have hC : IsConvexSetFamily C := isConvexSetFamily_twoLines_of_eq hC₀ hC₁
  have hdir := eq_or_eq_neg_of_inner_sq_eq_one hu₀ hu₁ hpar
  have huc₁ : ⟪u₀, c₁⟫_ℝ = 0 := by
    rcases hdir with hu₁_eq | hu₁_eq
    · rw [real_inner_comm, ← hu₁_eq]; exact hc₁
    · have hc₁' : ⟪c₁, -u₀⟫_ℝ = 0 := hu₁_eq ▸ hc₁
      rw [inner_neg_right, neg_eq_zero] at hc₁'
      rw [real_inner_comm]
      exact hc₁'
  have huc₀ : ⟪u₁, c₀⟫_ℝ = 0 := by
    rcases hdir with hu₁_eq | hu₁_eq
    · rw [hu₁_eq, real_inner_comm]; exact hc₀
    · rw [hu₁_eq, inner_neg_left, real_inner_comm, hc₀, neg_zero]
  ext z
  rw [Set.mem_vadd_set_iff_neg_vadd_mem]
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton, vadd_eq_add, neg_add_eq_sub]
  constructor
  · intro hz
    obtain ⟨ρ₀, ρ₁, rfl⟩ := mem_bZ_twoLines_exists_coords hC hC₀ hC₁ hz
    obtain ⟨h0, _⟩ := (mem_bZ_twoLines_iff hC₀ hC₁ hc₀ hc₁ hu₀ hu₁ ρ₀ ρ₁).mp hz
    rw [huc₁, zero_add] at h0
    refine ⟨ρ₀, ?_⟩
    ext i
    rw [PiLp.sub_apply, PiLp.smul_apply]
    fin_cases i
    · change ρ₀ • u₀ = c₀ + ρ₀ • u₀ - c₀
      abel
    · rcases hdir with hu₁_eq | hu₁_eq
      · have hρ : ρ₀ = ρ₁ := by
          rw [hu₁_eq, real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one] at h0
          exact h0
        change ρ₀ • u₀ = c₁ + ρ₁ • u₁ - c₁
        rw [hu₁_eq, hρ]
        abel
      · have hρ : ρ₀ = -ρ₁ := by
          rw [hu₁_eq, inner_neg_right, real_inner_self_eq_norm_sq, hu₀, one_pow,
            mul_neg_one] at h0
          exact h0
        change ρ₀ • u₀ = c₁ + ρ₁ • u₁ - c₁
        rw [hu₁_eq, hρ, smul_neg, neg_smul]
        abel
  · rintro ⟨t, ht⟩
    have hz_eq : z = WithLp.toLp 2 ![c₀, c₁] + t • WithLp.toLp 2 ![u₀, u₀] := by
      have hsub := ht.symm
      rw [sub_eq_iff_eq_add] at hsub
      rw [hsub, add_comm]
    rw [hz_eq]
    rcases hdir with hu₁_eq | hu₁_eq
    · have heq :
          WithLp.toLp 2 ![c₀, c₁] + t • WithLp.toLp 2 ![u₀, u₀] =
            WithLp.toLp 2 ![c₀ + t • u₀, c₁ + t • u₁] := by
        ext i
        fin_cases i
        · rfl
        · change c₁ + t • u₀ = c₁ + t • u₁
          rw [hu₁_eq]
      rw [heq, mem_bZ_twoLines_iff hC₀ hC₁ hc₀ hc₁ hu₀ hu₁ t t, huc₁, huc₀, hu₁_eq,
        real_inner_self_eq_norm_sq, hu₀]
      norm_num
    · have heq :
          WithLp.toLp 2 ![c₀, c₁] + t • WithLp.toLp 2 ![u₀, u₀] =
            WithLp.toLp 2 ![c₀ + t • u₀, c₁ + (-t) • u₁] := by
        ext i
        fin_cases i
        · rfl
        · change c₁ + t • u₀ = c₁ + (-t) • u₁
          rw [hu₁_eq, neg_smul, smul_neg, neg_neg]
      rw [heq, mem_bZ_twoLines_iff hC₀ hC₁ hc₀ hc₁ hu₀ hu₁ t (-t), huc₁, huc₀, hu₁_eq,
        inner_neg_right, real_inner_self_eq_norm_sq, hu₀]
      norm_num

/-- **Parallel lines**: explicit difference vector `v`, dual solution `y`, and auxiliary vector
`e` when `⟪u₀, u₁⟫_ℝ ^ 2 = 1`. -/
theorem twoLines_parallel_diffVect {C : Fin 2 → Set X} (hC : IsConvexSetFamily C)
    {c₀ u₀ c₁ u₁ : X}
    (hC₀ : C 0 = c₀ +ᵥ (Submodule.span ℝ {u₀} : Set X))
    (hC₁ : C 1 = c₁ +ᵥ (Submodule.span ℝ {u₁} : Set X))
    (hc₀ : ⟪c₀, u₀⟫_ℝ = 0) (hc₁ : ⟪c₁, u₁⟫_ℝ = 0)
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hpar : ⟪u₀, u₁⟫_ℝ ^ 2 = 1) :
    diffVectV hC = WithLp.toLp 2 ![c₁ - c₀, c₀ - c₁] ∧
      diffDualY hC = diffVectV hC ∧
      diffVectE hC = (1 / 2 : ℝ) • WithLp.toLp 2 ![c₀ - c₁, c₁ - c₀] := by
  have hz_mem : WithLp.toLp 2 ![c₀, c₁] ∈ bZ C := by
    rw [twoLines_parallel_bZ hC₀ hC₁ hc₀ hc₁ hu₀ hu₁ hpar]
    exact Set.mem_vadd_set.mpr ⟨0, (Submodule.span ℝ _).zero_mem, by simp⟩
  simpa using twoSets_diffVect_of_mem_bZ hC hz_mem

/-- **Non-parallel lines**: when `⟪u₀, u₁⟫_ℝ ^ 2 < 1`, there is a unique cycle
`bZ C = {WithLp.toLp 2 ![c₀ + ρ₀ • u₀, c₁ + ρ₁ • u₁]}`. -/
theorem twoLines_nonparallel_bZ {C : Fin 2 → Set X} {c₀ u₀ c₁ u₁ : X}
    (hC₀ : C 0 = c₀ +ᵥ (Submodule.span ℝ {u₀} : Set X))
    (hC₁ : C 1 = c₁ +ᵥ (Submodule.span ℝ {u₁} : Set X))
    (hc₀ : ⟪c₀, u₀⟫_ℝ = 0) (hc₁ : ⟪c₁, u₁⟫_ℝ = 0)
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hnp : ⟪u₀, u₁⟫_ℝ ^ 2 < 1) :
    bZ C =
      {WithLp.toLp 2
        ![c₀ + twoLinesRho₀ c₀ u₀ c₁ u₁ • u₀, c₁ + twoLinesRho₁ c₀ u₀ c₁ u₁ • u₁]} := by
  have hC : IsConvexSetFamily C := isConvexSetFamily_twoLines_of_eq hC₀ hC₁
  have hden : 1 - ⟪u₀, u₁⟫_ℝ ^ 2 ≠ 0 := sub_ne_zero.mpr hnp.ne'
  set ρ₀ : ℝ := twoLinesRho₀ c₀ u₀ c₁ u₁
  set ρ₁ : ℝ := twoLinesRho₁ c₀ u₀ c₁ u₁
  have hz_mem : WithLp.toLp 2 ![c₀ + ρ₀ • u₀, c₁ + ρ₁ • u₁] ∈ bZ C := by
    rw [mem_bZ_twoLines_iff hC₀ hC₁ hc₀ hc₁ hu₀ hu₁ ρ₀ ρ₁]
    constructor
    · dsimp only [ρ₀, ρ₁]
      rw [twoLinesRho₀_def, twoLinesRho₁_def]
      field_simp [hden]
      ring
    · dsimp only [ρ₀, ρ₁]
      rw [twoLinesRho₀_def, twoLinesRho₁_def]
      field_simp [hden]
      ring
  ext z
  rw [Set.mem_singleton_iff]
  constructor
  · intro hz
    obtain ⟨r₀, r₁, rfl⟩ := mem_bZ_twoLines_exists_coords hC hC₀ hC₁ hz
    have h₁ := twoLines_cycle_param_eq hC₀ hC₁ hc₀ hc₁ hu₀ hu₁ hz
    have hr₁ : r₁ = ρ₁ := by
      dsimp only [ρ₁]
      rw [twoLinesRho₁_def, eq_div_iff hden, real_inner_comm c₀ u₁]
      exact h₁
    obtain ⟨h0, _⟩ := (mem_bZ_twoLines_iff hC₀ hC₁ hc₀ hc₁ hu₀ hu₁ r₀ r₁).mp hz
    have hr₀ : r₀ = ρ₀ := by
      rw [hr₁] at h0
      dsimp only [ρ₀, ρ₁] at h0 ⊢
      rw [h0, twoLinesRho₀_def, twoLinesRho₁_def]
      field_simp [hden]
      ring
    rw [hr₀, hr₁]
  · rintro rfl
    exact hz_mem

/-- **Non-parallel lines**: explicit difference vector `v`, dual solution `y`, and auxiliary
vector `e` when `⟪u₀, u₁⟫_ℝ ^ 2 < 1`. -/
theorem twoLines_nonparallel_diffVect {C : Fin 2 → Set X} (hC : IsConvexSetFamily C)
    {c₀ u₀ c₁ u₁ : X}
    (hC₀ : C 0 = c₀ +ᵥ (Submodule.span ℝ {u₀} : Set X))
    (hC₁ : C 1 = c₁ +ᵥ (Submodule.span ℝ {u₁} : Set X))
    (hc₀ : ⟪c₀, u₀⟫_ℝ = 0) (hc₁ : ⟪c₁, u₁⟫_ℝ = 0)
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hnp : ⟪u₀, u₁⟫_ℝ ^ 2 < 1) :
    diffVectV hC =
        WithLp.toLp 2
          ![(c₁ + twoLinesRho₁ c₀ u₀ c₁ u₁ • u₁) - (c₀ + twoLinesRho₀ c₀ u₀ c₁ u₁ • u₀),
            (c₀ + twoLinesRho₀ c₀ u₀ c₁ u₁ • u₀) - (c₁ + twoLinesRho₁ c₀ u₀ c₁ u₁ • u₁)] ∧
      diffDualY hC = diffVectV hC ∧
      diffVectE hC = -(1 / 2 : ℝ) • diffVectV hC := by
  have hz_mem :
      WithLp.toLp 2
        ![c₀ + twoLinesRho₀ c₀ u₀ c₁ u₁ • u₀,
          c₁ + twoLinesRho₁ c₀ u₀ c₁ u₁ • u₁] ∈ bZ C := by
    rw [twoLines_nonparallel_bZ hC₀ hC₁ hc₀ hc₁ hu₀ hu₁ hnp]
    exact Set.mem_singleton _
  obtain ⟨hv, hy, he⟩ := twoSets_diffVect_of_mem_bZ hC hz_mem
  refine ⟨hv, hy, ?_⟩
  rw [he, hv, neg_smul]
  ext i
  fin_cases i <;> simp [sub_eq_add_neg, add_comm]

end CompleteTwoLines

end TwoLines

end Papers.arxiv_2012_04784
