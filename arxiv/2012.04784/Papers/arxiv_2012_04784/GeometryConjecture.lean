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

public import Papers.arxiv_2012_04784.ShiftOperators
public import PaperLib.Optimization.MonotoneOperator.SeegerProjection

import PaperLib.Optimization.MonotoneOperator.ResolventCalculus

/-!
# Proof of the Geometry Conjecture

Formalization of Section 3 of Alwadani, Bauschke, Revalski, and Wang, *The difference vectors for
convex sets and a resolution of the geometry conjecture* (`arXiv:2012.04784`), under standard
Lean axioms.

## Main declarations

Unless prefixed, all declarations live in `namespace Papers.arxiv_2012_04784`:
- `enlargedDualOp`, `zero_mem_enlargedDualOp_iff`, `isMaximalMonotone_enlargedDualOp`,
  `isSetStronglyMonotone_enlargedDualOp`, `existsUnique_enlargedDual`, `diffDualY`,
  `diffDualY_spec`, `diffDualY_unique`, `diffDualY_eq_resolvent`: the enlarged dual operator
  $\frac{1}{2}\mathrm{Id} + \mathbf{T} + \partial\sigma_{\mathbf{C}+\mathbf{D}}$ and its unique
  zero $\mathbf{y}$.
- `diffVectE`, `zero_mem_enlargedDualOp_iff_mem_convexNormalCone`,
  `diffDualY_mem_convexNormalCone_closure`, `diffDualY_mem_bD_orthogonal`,
  `diffDualY_mem_polarCone_recessionCone`, `diffVectE_mem_bD_orthogonal`,
  `diffDualY_eq_one_sub_neg_diffVectE`, `diffDualY_eq_bR_diffVectE_sub`,
  `zero_mem_enlargedDualOp_iff_verify`, `eq_diffDualY_iff_verify`,
  `diffVectE_mem_bD_orthogonal_inter_closure`, `inner_diffDualY_diffVectE`,
  `supportFun_bC_diffDualY_le`: properties of $\mathbf{y}$ and $\mathbf{e}$, recession-cone
  polarity, and the certificate proposition.
- `opInv_one_sub_bR_neg_eq`, `bZ_eq_opInv_inter`, `mem_bZ_iff_sub_mem_bD_and_mem_bC`,
  `bZ_eq_vadd_bD_inter`, `one_sub_bP_D_image_bZ_subset`, `bP_D_image_bZ_eq`,
  `nonempty_bZ_iff_diffVectE_mem_add`, `mem_bZ_of_diffVectE_eq_add`,
  `diffVectE_eq_sub_bP_D_of_mem_bZ`: cycle representation theorem and its four corollaries.
- `diffVectV`, `diffVectV_mem_bD_orthogonal`, `sum_diffVectV_eq_zero`, `diffVectV_apply`,
  `diffVectV_apply_eq_neg_diffDualY`, `diffVectV_eq_neg_bR_adjoint_diffDualY`,
  `diffDualY_eq_neg_bR_diffVectV`, `diffShift`, `diffShift_diffVectV_eq_sub`,
  `geometry_conjecture`, `geometry_conjecture_resolution`, `exists_difference_vectors`:
  explicit difference vector $\mathbf{v} = \mathbf{R}^*\mathbf{e} - \mathbf{e}$ and resolution
  of the geometry conjecture.

## Source correspondence

- `finalandarxiv.tex`: Section 3 (, lines
  1028–1375) and the statement of the geometry conjecture in Section 1.2 ( and
  , lines 646–660).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2012_04784

open Filter Set Topology
open scoped Pointwise InnerProductSpace MonotoneOperator

section EnlargedDualProblem

variable {m : ℕ} [NeZero m] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The enlarged dual operator
`(1 / 2) • Id + bT + ∂σ_{bC + bD}` on `PiLp 2 (fun _ : Fin m ↦ X)`. -/
noncomputable def enlargedDualOp (C : Fin m → Set X) :
    PiLp 2 (fun _ : Fin m ↦ X) → Set (PiLp 2 (fun _ : Fin m ↦ X)) :=
  MonotoneOperator.opAdd
    (TauCeti.subdifferential (innerₗ (PiLp 2 (fun _ : Fin m ↦ X)))
      (VariationalAnalysis.supportFun (innerₗ (PiLp 2 (fun _ : Fin m ↦ X)))
        (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))))))
    (MonotoneOperator.ofFun
      ⇑((1 / 2 : ℝ) •
          (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
        bT m X))

/-- Definitional unfolding of `enlargedDualOp`. -/
theorem enlargedDualOp_def (C : Fin m → Set X) :
    enlargedDualOp C =
      MonotoneOperator.opAdd
        (TauCeti.subdifferential (innerₗ (PiLp 2 (fun _ : Fin m ↦ X)))
          (VariationalAnalysis.supportFun (innerₗ (PiLp 2 (fun _ : Fin m ↦ X)))
            (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))))))
        (MonotoneOperator.ofFun
          ⇑((1 / 2 : ℝ) •
              (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
            bT m X)) := by
  rfl

/-- Evaluation of `enlargedDualOp`. -/
@[simp, grind =]
theorem enlargedDualOp_apply (C : Fin m → Set X) (y : PiLp 2 (fun _ : Fin m ↦ X)) :
    enlargedDualOp C y =
      MonotoneOperator.opAdd
        (TauCeti.subdifferential (innerₗ (PiLp 2 (fun _ : Fin m ↦ X)))
          (VariationalAnalysis.supportFun (innerₗ (PiLp 2 (fun _ : Fin m ↦ X)))
            (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))))))
        (MonotoneOperator.ofFun
          ⇑((1 / 2 : ℝ) •
              (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
            bT m X)) y := by
  rfl

/-- Membership characterization for `enlargedDualOp`. -/
theorem mem_enlargedDualOp_iff {C : Fin m → Set X}
    {y w : PiLp 2 (fun _ : Fin m ↦ X)} :
    w ∈ enlargedDualOp C y ↔
      w - ((1 / 2 : ℝ) • y + bT m X y) ∈
        TauCeti.subdifferential (innerₗ (PiLp 2 (fun _ : Fin m ↦ X)))
          (VariationalAnalysis.supportFun (innerₗ (PiLp 2 (fun _ : Fin m ↦ X)))
            (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))))) y := by
  rw [enlargedDualOp_apply, MonotoneOperator.mem_opAdd_iff]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [MonotoneOperator.mem_ofFun_iff] at hv
    subst hv
    have heq :
        u + ((1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ]
            PiLp 2 (fun _ : Fin m ↦ X)) + bT m X) y -
          ((1 / 2 : ℝ) • y + bT m X y) = u := by
      simp
    rwa [heq]
  · intro hw
    refine ⟨w - ((1 / 2 : ℝ) • y + bT m X y), hw,
      ((1 / 2 : ℝ) •
          (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
        bT m X) y, rfl, ?_⟩
    simp

/-- Characterization of zeros of the enlarged dual operator. -/
theorem zero_mem_enlargedDualOp_iff {C : Fin m → Set X}
    {y : PiLp 2 (fun _ : Fin m ↦ X)} :
    (0 : PiLp 2 (fun _ : Fin m ↦ X)) ∈ enlargedDualOp C y ↔
      -((1 / 2 : ℝ) • y) - bT m X y ∈
        TauCeti.subdifferential (innerₗ (PiLp 2 (fun _ : Fin m ↦ X)))
          (VariationalAnalysis.supportFun (innerₗ (PiLp 2 (fun _ : Fin m ↦ X)))
            (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))))) y := by
  rw [mem_enlargedDualOp_iff]
  have hsub :
      (0 : PiLp 2 (fun _ : Fin m ↦ X)) - ((1 / 2 : ℝ) • y + bT m X y) =
        -((1 / 2 : ℝ) • y) - bT m X y := by
    abel
  rw [hsub]

omit [NeZero m] in
private lemma isMaximalMonotone_subdifferential_supportFun_bC_add_bD [CompleteSpace X]
    {C : Fin m → Set X} (hC : IsConvexSetFamily C) :
    MonotoneOperator.IsMaximalMonotone
      (TauCeti.subdifferential (innerₗ (PiLp 2 (fun _ : Fin m ↦ X)))
        (VariationalAnalysis.supportFun (innerₗ (PiLp 2 (fun _ : Fin m ↦ X)))
          (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))))) := by
  let S : Set (PiLp 2 (fun _ : Fin m ↦ X)) :=
    bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))
  have hS_ne : S.Nonempty := hC.bC_props.1.add ⟨0, (bD m X).zero_mem⟩
  have hprop :
      VariationalAnalysis.IsProperPotential
        (VariationalAnalysis.supportFun (innerₗ (PiLp 2 (fun _ : Fin m ↦ X))) S) :=
    ⟨VariationalAnalysis.supportFun_ne_bot hS_ne, 0, by
      rw [VariationalAnalysis.supportFun_zero_right (innerₗ _) hS_ne]
      exact EReal.coe_ne_top 0⟩
  have hconv :
      Convex ℝ
        {q : PiLp 2 (fun _ : Fin m ↦ X) × ℝ |
          VariationalAnalysis.supportFun (innerₗ (PiLp 2 (fun _ : Fin m ↦ X))) S q.1 ≤ q.2} :=
    VariationalAnalysis.convex_epigraph_supportFun (innerₗ _) S
  have hlsc :
      LowerSemicontinuous
        (VariationalAnalysis.supportFun (innerₗ (PiLp 2 (fun _ : Fin m ↦ X))) S) :=
    VariationalAnalysis.supportFun_lowerSemicontinuous S
  exact MonotoneOperator.isMaximalMonotone_subdifferential hprop hconv hlsc

/-- The enlarged dual operator is maximally monotone. -/
theorem isMaximalMonotone_enlargedDualOp [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    MonotoneOperator.IsMaximalMonotone (enlargedDualOp C) := by
  rw [enlargedDualOp_def]
  refine (isMaximalMonotone_subdifferential_supportFun_bC_add_bD hC).add_continuousLinearMap
    fun x ↦ ?_
  simp only [add_apply, smul_apply,
    one_apply_eq_self, inner_add_right, real_inner_smul_right,
    inner_bT_self, add_zero]
  exact mul_nonneg (by norm_num) real_inner_self_nonneg

/-- The enlarged dual operator is `(1 / 2)`-strongly monotone. -/
theorem isSetStronglyMonotone_enlargedDualOp (C : Fin m → Set X) :
    MonotoneOperator.IsSetStronglyMonotone (1 / 2 : ℝ) (enlargedDualOp C) := by
  rw [enlargedDualOp_def, MonotoneOperator.isSetStronglyMonotone_iff]
  intro x y u v hu hv
  rw [MonotoneOperator.mem_opAdd_iff] at hu hv
  rcases hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  rcases hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  rw [MonotoneOperator.mem_ofFun_iff] at hu₂ hv₂
  subst hu₂
  subst hv₂
  have hmono : 0 ≤ ⟪x - y, u₁ - v₁⟫_ℝ :=
    MonotoneOperator.isSetMonotone_subdifferential _ hu₁ hv₁
  have hdiff :
      (u₁ + ((1 / 2 : ℝ) •
          (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
        bT m X) x) -
      (v₁ + ((1 / 2 : ℝ) •
          (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
        bT m X) y) =
      (u₁ - v₁) + ((1 / 2 : ℝ) • (x - y) + bT m X (x - y)) := by
    simp only [add_apply, smul_apply,
      one_apply_eq_self, map_sub, smul_sub]
    abel
  rw [hdiff, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inner_bT_self, add_zero]
  linarith

/-- The enlarged dual inclusion `0 ∈ enlargedDualOp C y` admits a unique solution. -/
theorem existsUnique_enlargedDual [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    ∃! y : PiLp 2 (fun _ : Fin m ↦ X),
      (0 : PiLp 2 (fun _ : Fin m ↦ X)) ∈ enlargedDualOp C y :=
  VariationalAnalysis.existsUnique_mem_of_isMaximalMonotone_isSetStronglyMonotone
    (isMaximalMonotone_enlargedDualOp hC) (by norm_num : (0 : ℝ) < 1 / 2)
    (isSetStronglyMonotone_enlargedDualOp C) 0

/-- The unique zero `y` of the enlarged dual problem `0 ∈ enlargedDualOp C y`. -/
noncomputable def diffDualY [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) : PiLp 2 (fun _ : Fin m ↦ X) :=
  Classical.choose (existsUnique_enlargedDual hC).exists

/-- Definitional unfolding of `diffDualY`. -/
theorem diffDualY_def [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    diffDualY hC = Classical.choose (existsUnique_enlargedDual hC).exists := by
  rfl

/-- `diffDualY hC` solves the enlarged dual inclusion `0 ∈ enlargedDualOp C (diffDualY hC)`. -/
theorem diffDualY_spec [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    (0 : PiLp 2 (fun _ : Fin m ↦ X)) ∈ enlargedDualOp C (diffDualY hC) :=
  Classical.choose_spec (existsUnique_enlargedDual hC).exists

/-- Uniqueness of `diffDualY hC` among zeros of `enlargedDualOp C`. -/
theorem diffDualY_unique [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) {y : PiLp 2 (fun _ : Fin m ↦ X)}
    (hy : (0 : PiLp 2 (fun _ : Fin m ↦ X)) ∈ enlargedDualOp C y) :
    y = diffDualY hC :=
  (existsUnique_enlargedDual hC).unique hy (diffDualY_spec hC)

/-- `diffDualY hC` equals the resolvent of `2 • bT + 2 • ∂σ_{bC + bD}` at `0`. -/
theorem diffDualY_eq_resolvent [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    diffDualY hC =
      MonotoneOperator.resolvent
        (MonotoneOperator.opAdd
          (MonotoneOperator.ofFun ⇑((2 : ℝ) • bT m X))
          (MonotoneOperator.opSmul (2 : ℝ)
            (TauCeti.subdifferential (innerₗ (PiLp 2 (fun _ : Fin m ↦ X)))
              (VariationalAnalysis.supportFun (innerₗ (PiLp 2 (fun _ : Fin m ↦ X)))
                (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))))))) 1 0 := by
  have hmax :
      MonotoneOperator.IsMaximalMonotone
        (MonotoneOperator.opAdd
          (MonotoneOperator.ofFun ⇑((2 : ℝ) • bT m X))
          (MonotoneOperator.opSmul (2 : ℝ)
            (TauCeti.subdifferential (innerₗ (PiLp 2 (fun _ : Fin m ↦ X)))
              (VariationalAnalysis.supportFun (innerₗ (PiLp 2 (fun _ : Fin m ↦ X)))
                (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))))))) := by
    rw [MonotoneOperator.opAdd_comm]
    refine ((isMaximalMonotone_subdifferential_supportFun_bC_add_bD hC).opSmul
      (by norm_num : (0 : ℝ) < 2)).add_continuousLinearMap fun x ↦ ?_
    rw [smul_apply, real_inner_smul_right, inner_bT_self, mul_zero]
  rw [hmax.eq_resolvent_iff (by norm_num : (0 : ℝ) < 1)]
  have hw := zero_mem_enlargedDualOp_iff.mp (diffDualY_spec hC)
  set w : PiLp 2 (fun _ : Fin m ↦ X) :=
    -((1 / 2 : ℝ) • diffDualY hC) - bT m X (diffDualY hC)
  refine ⟨((2 : ℝ) • bT m X) (diffDualY hC) + (2 : ℝ) • w, ?_, ?_⟩
  · rw [MonotoneOperator.mem_opAdd_iff]
    refine ⟨((2 : ℝ) • bT m X) (diffDualY hC), rfl, (2 : ℝ) • w,
      MonotoneOperator.mem_opSmul_iff.mpr ⟨w, hw, rfl⟩, rfl⟩
  · simp only [one_smul, smul_apply, w]
    module

end EnlargedDualProblem

section DualVectorAndCertificate

variable {m : ℕ} [NeZero m] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The dual auxiliary vector `e := -(1 / 2) • y - bT y`. -/
noncomputable def diffVectE [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) : PiLp 2 (fun _ : Fin m ↦ X) :=
  -((1 / 2 : ℝ) • diffDualY hC) - bT m X (diffDualY hC)

/-- Definitional unfolding of `diffVectE`. -/
theorem diffVectE_def [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    diffVectE hC = -((1 / 2 : ℝ) • diffDualY hC) - bT m X (diffDualY hC) := by
  rfl

/-- Equivalence between `0 ∈ enlargedDualOp C y` and normal-cone membership
`y ∈ N_{closure (bC + bD)}(-(1 / 2) • y - bT y)`. -/
theorem zero_mem_enlargedDualOp_iff_mem_convexNormalCone [CompleteSpace X]
    {C : Fin m → Set X} (hC : IsConvexSetFamily C)
    {y : PiLp 2 (fun _ : Fin m ↦ X)} :
    (0 : PiLp 2 (fun _ : Fin m ↦ X)) ∈ enlargedDualOp C y ↔
      y ∈ VariationalAnalysis.convexNormalCone
        (closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))))
        (-((1 / 2 : ℝ) • y) - bT m X y) := by
  have hconv : Convex ℝ (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))) :=
    (convex_bC fun i ↦ hC.convex i).add (bD m X).convex
  rw [zero_mem_enlargedDualOp_iff,
    MonotoneOperator.mem_subdifferential_supportFun_iff_mem_convexNormalCone_closure hconv]

/-- `diffDualY hC` belongs to the normal cone of `closure (bC C + bD m X)` at `diffVectE hC`. -/
theorem diffDualY_mem_convexNormalCone_closure [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    diffDualY hC ∈ VariationalAnalysis.convexNormalCone
      (closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))))
      (diffVectE hC) := by
  rw [diffVectE_def, ← zero_mem_enlargedDualOp_iff_mem_convexNormalCone hC]
  exact diffDualY_spec hC

/-- `diffDualY hC` belongs to `(bD m X)ᗮ`. -/
theorem diffDualY_mem_bD_orthogonal [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    diffDualY hC ∈ (bD m X)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro d hd
  by_contra hne
  rw [real_inner_comm] at hne
  obtain ⟨c₀, hc₀⟩ := hC.bC_props.1
  let r : ℝ := (1 - ⟪diffDualY hC, c₀ - diffVectE hC⟫_ℝ) / ⟪diffDualY hC, d⟫_ℝ
  have hmem : c₀ + r • d ∈ bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))) :=
    Set.add_mem_add hc₀ ((bD m X).smul_mem r hd)
  have hle := (VariationalAnalysis.mem_convexNormalCone_iff.mp
    (diffDualY_mem_convexNormalCone_closure hC)).2 (c₀ + r • d) (subset_closure hmem)
  have hrew : (c₀ + r • d) - diffVectE hC = (c₀ - diffVectE hC) + r • d := by abel
  rw [hrew, inner_add_right, real_inner_smul_right] at hle
  have hr : r * ⟪diffDualY hC, d⟫_ℝ = 1 - ⟪diffDualY hC, c₀ - diffVectE hC⟫_ℝ :=
    div_mul_cancel₀ _ hne
  linarith

/-- `diffDualY hC` belongs to the polar cone of the recession cone of `bC C`. -/
theorem diffDualY_mem_polarCone_recessionCone [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    diffDualY hC ∈ Metric.polarCone (Set.recessionCone ℝ (bC C) : Set _) := by
  rw [Metric.mem_polarCone_iff]
  intro v hv
  by_contra! hpos
  obtain ⟨c₀, hc₀⟩ := hC.bC_props.1
  let t : ℝ := (|⟪diffDualY hC, c₀ - diffVectE hC⟫_ℝ| + 1) / ⟪diffDualY hC, v⟫_ℝ
  have ht : 0 ≤ t := by positivity
  have hc_mem : c₀ + t • v ∈ bC C := (Set.mem_recessionCone).mp hv c₀ hc₀ t ht
  have hmem : c₀ + t • v ∈ bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))) := by
    simpa using Set.add_mem_add hc_mem (bD m X).zero_mem
  have hle := (VariationalAnalysis.mem_convexNormalCone_iff.mp
    (diffDualY_mem_convexNormalCone_closure hC)).2 (c₀ + t • v) (subset_closure hmem)
  have hrew : (c₀ + t • v) - diffVectE hC = (c₀ - diffVectE hC) + t • v := by abel
  rw [hrew, inner_add_right, real_inner_smul_right] at hle
  have ht_mul : t * ⟪diffDualY hC, v⟫_ℝ = |⟪diffDualY hC, c₀ - diffVectE hC⟫_ℝ| + 1 :=
    div_mul_cancel₀ _ hpos.ne'
  linarith [neg_abs_le ⟪diffDualY hC, c₀ - diffVectE hC⟫_ℝ]

/-- Joint membership `diffDualY hC ∈ (rec bC)⊖ ∩ bD⊥`. -/
theorem diffDualY_mem_polarCone_recessionCone_inter_bD_orthogonal [CompleteSpace X]
    {C : Fin m → Set X} (hC : IsConvexSetFamily C) :
    diffDualY hC ∈
      Metric.polarCone (Set.recessionCone ℝ (bC C) : Set _) ∩
        ((bD m X)ᗮ : Set (PiLp 2 (fun _ : Fin m ↦ X))) :=
  ⟨diffDualY_mem_polarCone_recessionCone hC, diffDualY_mem_bD_orthogonal hC⟩

/-- `diffVectE hC` belongs to `(bD m X)ᗮ`. -/
theorem diffVectE_mem_bD_orthogonal [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    diffVectE hC ∈ (bD m X)ᗮ := by
  rw [diffVectE_def]
  exact (bD m X)ᗮ.sub_mem
    ((bD m X)ᗮ.neg_mem ((bD m X)ᗮ.smul_mem (1 / 2 : ℝ) (diffDualY_mem_bD_orthogonal hC)))
    (SetLike.mem_coe.mp (bT_mem_bD_orthogonal (diffDualY hC)))

/-- Identity `diffDualY hC = (1 - bR m X) (-diffVectE hC)`. -/
theorem diffDualY_eq_one_sub_neg_diffVectE [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    diffDualY hC =
      ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X)
        (-diffVectE hC) := by
  have he :
      -diffVectE hC =
        ((1 / 2 : ℝ) •
            (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
          bT m X) (diffDualY hC) := by
    rw [diffVectE_def]
    simp only [add_apply, smul_apply,
      one_apply_eq_self]
    abel
  rw [he]
  exact (one_sub_half_id_add_bT_of_mem_bD_orthogonal m X (diffDualY_mem_bD_orthogonal hC)).symm

/-- Identity `diffDualY hC = bR m X (diffVectE hC) - diffVectE hC`. -/
theorem diffDualY_eq_bR_diffVectE_sub [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    diffDualY hC = bR m X (diffVectE hC) - diffVectE hC := by
  rw [diffDualY_eq_one_sub_neg_diffVectE hC]
  simp only [sub_apply, one_apply_eq_self, map_neg]
  abel

/-- Certificate characterization for zeros of `enlargedDualOp C`. -/
theorem zero_mem_enlargedDualOp_iff_verify [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) {y : PiLp 2 (fun _ : Fin m ↦ X)} :
    (0 : PiLp 2 (fun _ : Fin m ↦ X)) ∈ enlargedDualOp C y ↔
      y ∈ (bD m X)ᗮ ∧
        -((1 / 2 : ℝ) • y) - bT m X y ∈
          closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))) ∧
        ∀ c ∈ bC C, ⟪c, y⟫_ℝ ≤ -(1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  rw [zero_mem_enlargedDualOp_iff_mem_convexNormalCone hC,
    VariationalAnalysis.mem_convexNormalCone_iff]
  constructor
  · rintro ⟨hcl, hle⟩
    have hy_orth : y ∈ (bD m X)ᗮ := by
      have hy_eq : y = diffDualY hC :=
        diffDualY_unique hC ((zero_mem_enlargedDualOp_iff_mem_convexNormalCone hC).mpr ⟨hcl, hle⟩)
      rw [hy_eq]
      exact diffDualY_mem_bD_orthogonal hC
    refine ⟨hy_orth, hcl, fun c hc ↦ ?_⟩
    have hc_mem : c ∈ bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))) := by
      simpa using Set.add_mem_add hc (bD m X).zero_mem
    have hlec := hle c (subset_closure hc_mem)
    have hrew : c - (-((1 / 2 : ℝ) • y) - bT m X y) = c + ((1 / 2 : ℝ) • y + bT m X y) := by
      abel
    rw [hrew, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, inner_bT_self, add_zero, real_inner_comm] at hlec
    linarith
  · rintro ⟨hy_orth, hcl, hle⟩
    refine ⟨hcl, ?_⟩
    have hclosed :
        IsClosed
          {w : PiLp 2 (fun _ : Fin m ↦ X) |
            ⟪y, w - (-((1 / 2 : ℝ) • y) - bT m X y)⟫_ℝ ≤ 0} :=
      isClosed_le
        (continuous_const.inner (continuous_id.sub continuous_const))
        continuous_const
    refine closure_minimal ?_ hclosed
    intro w hw
    rw [Set.mem_add] at hw
    rcases hw with ⟨c, hc, d, hd, rfl⟩
    change ⟪y, (c + d) - (-((1 / 2 : ℝ) • y) - bT m X y)⟫_ℝ ≤ 0
    have hrew :
        (c + d) - (-((1 / 2 : ℝ) • y) - bT m X y) =
          c + d + (1 / 2 : ℝ) • y + bT m X y := by
      abel
    rw [hrew, inner_add_right, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, inner_bT_self, add_zero]
    have hyd : ⟪y, d⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal (bD m X) y).mp hy_orth d hd
    have hyc : ⟪y, c⟫_ℝ ≤ -(1 / 2 : ℝ) * ‖y‖ ^ 2 := by
      rw [real_inner_comm]
      exact hle c hc
    linarith

/-- Certificate characterization for `y = diffDualY hC`. -/
theorem eq_diffDualY_iff_verify [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) {y : PiLp 2 (fun _ : Fin m ↦ X)} :
    y = diffDualY hC ↔
      y ∈ (bD m X)ᗮ ∧
        -((1 / 2 : ℝ) • y) - bT m X y ∈
          closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))) ∧
        ∀ c ∈ bC C, ⟪c, y⟫_ℝ ≤ -(1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  rw [← zero_mem_enlargedDualOp_iff_verify hC]
  exact ⟨fun h ↦ h ▸ diffDualY_spec hC, diffDualY_unique hC⟩

/-- `diffVectE hC` lies in `(bD m X)ᗮ ∩ closure (bC C + bD m X)`. -/
theorem diffVectE_mem_bD_orthogonal_inter_closure [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    diffVectE hC ∈
      ((bD m X)ᗮ : Set (PiLp 2 (fun _ : Fin m ↦ X))) ∩
        closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))) :=
  ⟨diffVectE_mem_bD_orthogonal hC,
    (VariationalAnalysis.mem_convexNormalCone_iff.mp
      (diffDualY_mem_convexNormalCone_closure hC)).1⟩

/-- Inner product identity `⟪diffDualY hC, diffVectE hC⟫_ℝ = -(1 / 2) * ‖diffDualY hC‖ ^ 2`. -/
theorem inner_diffDualY_diffVectE [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    ⟪diffDualY hC, diffVectE hC⟫_ℝ = -(1 / 2 : ℝ) * ‖diffDualY hC‖ ^ 2 := by
  rw [diffVectE_def, sub_eq_add_neg, inner_add_right, inner_neg_right, inner_neg_right,
    real_inner_smul_right, inner_bT_self, real_inner_self_eq_norm_sq]
  ring

/-- Support-function bound `σ_{bC}(y) ≤ ⟪y, e⟫`. -/
theorem supportFun_bC_diffDualY_le [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    VariationalAnalysis.supportFun (innerₗ (PiLp 2 (fun _ : Fin m ↦ X))) (bC C) (diffDualY hC) ≤
      ((⟪diffDualY hC, diffVectE hC⟫_ℝ : ℝ) : EReal) := by
  refine (VariationalAnalysis.supportFun_le_iff (innerₗ _)).2 fun c hc ↦ ?_
  rw [EReal.coe_le_coe_iff, innerₗ_apply_apply, inner_diffDualY_diffVectE hC]
  exact ((zero_mem_enlargedDualOp_iff_verify hC).mp (diffDualY_spec hC)).2.2 c hc

end DualVectorAndCertificate

section CycleRepresentation

variable {m : ℕ} [NeZero m] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma neg_half_sub_bT_bR_sub (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    -((1 / 2 : ℝ) • (bR m X z - z)) - bT m X (bR m X z - z) = z - bP_D m X z := by
  have h1 :
      ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X +
        (2 : ℝ) • bP_D m X) (z - bP_D m X z) = -(bR m X z - z) := by
    have hRb : bR m X (bP_D m X z) = bP_D m X z :=
      congrArg (fun T ↦ T z) (bR_mul_bP_D m X)
    have hPb : bP_D m X (bP_D m X z) = bP_D m X z :=
      congrArg (fun T ↦ T z) (bP_D_mul_bP_D m X)
    simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self, map_sub, hRb, hPb]
    abel
  have h2 := half_id_add_bT_comp_inv_apply m X (z - bP_D m X z)
  rw [h1] at h2
  simp only [add_apply, smul_apply, one_apply_eq_self, map_neg] at h2
  rw [neg_add, ← sub_eq_add_neg] at h2
  exact h2

private lemma bP_D_apply_eq_zero_of_mem_bD_orthogonal {y : PiLp 2 (fun _ : Fin m ↦ X)}
    (hy : y ∈ (bD m X)ᗮ) :
    bP_D m X y = 0 := by
  ext i
  rw [bP_D_apply, (mem_bD_orthogonal_iff m X).mp hy, smul_zero, PiLp.zero_apply]

private lemma bP_D_apply_eq_self_of_mem_bD {d : PiLp 2 (fun _ : Fin m ↦ X)}
    (hd : d ∈ bD m X) :
    bP_D m X d = d := by
  ext i
  rw [bP_D_apply]
  have hsum : (∑ j : Fin m, d j) = (m : ℝ) • d i := by
    rw [Finset.sum_congr rfl fun j _ ↦ (mem_bD_iff m X).mp hd j i, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul ℝ m (d i)).symm
  rw [hsum, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne m))]

private lemma bR_sub_eq_diffDualY_of_mem_bZ [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) {z : PiLp 2 (fun _ : Fin m ↦ X)} (hz : z ∈ bZ C) :
    bR m X z - z = diffDualY hC := by
  have hz_add := (mem_bZ_iff_zero_mem_opAdd hC).mp hz
  rw [MonotoneOperator.mem_opAdd_iff] at hz_add
  rcases hz_add with ⟨u, hu, v, hv, huv⟩
  rw [MonotoneOperator.mem_ofFun_iff] at hv
  have hu_eq : u = bR m X z - z := by
    rw [hv] at huv
    change u + (z - bR m X z) = 0 at huv
    rw [eq_neg_of_add_eq_zero_left huv, neg_sub]
  rw [hu_eq] at hu
  obtain ⟨hz_bC, hle_c⟩ := VariationalAnalysis.mem_convexNormalCone_iff.mp hu
  rw [eq_diffDualY_iff_verify hC]
  have hy_orth : bR m X z - z ∈ (bD m X)ᗮ := by
    have hmem :
        ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
          bR m X).toLinearMap (-z) ∈ ((bD m X)ᗮ : Set (PiLp 2 (fun _ : Fin m ↦ X))) := by
      rw [← range_one_sub_bR_eq_bD_orthogonal m X]
      exact ⟨-z, rfl⟩
    have heq :
        ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
          bR m X).toLinearMap (-z) = bR m X z - z := by
      simp only [ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self, map_neg]
      abel
    rwa [← heq]
  have hPz_mem : bP_D m X z ∈ bD m X := by
    rw [← fixSubmodule_bR_eq_bD m X, bP_D_def]
    exact MonotoneOperator.avgProj_apply_mem_fixSubmodule
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)) (pow_bR_eq_one m X) z
  refine ⟨hy_orth, ?_, fun c hc ↦ ?_⟩
  · rw [neg_half_sub_bT_bR_sub]
    have hsub_add : z - bP_D m X z = z + (-bP_D m X z) := sub_eq_add_neg _ _
    rw [hsub_add]
    exact subset_closure (Set.add_mem_add hz_bC ((bD m X).neg_mem hPz_mem))
  · have hcz := hle_c c hc
    rw [inner_sub_right] at hcz
    have horth_Pz : ⟪bR m X z - z, bP_D m X z⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal (bD m X) _).mp hy_orth (bP_D m X z) hPz_mem
    have hinner_z : ⟪bR m X z - z, z⟫_ℝ = -(1 / 2 : ℝ) * ‖bR m X z - z‖ ^ 2 := by
      have hz_split : ⟪bR m X z - z, z⟫_ℝ =
          ⟪bR m X z - z, (z - bP_D m X z) + bP_D m X z⟫_ℝ := by
        rw [sub_add_cancel]
      have hneg_sub :
          -((1 / 2 : ℝ) • (bR m X z - z)) - bT m X (bR m X z - z) =
            -((1 / 2 : ℝ) • (bR m X z - z)) + (-bT m X (bR m X z - z)) :=
        sub_eq_add_neg _ _
      rw [hz_split, inner_add_right, horth_Pz, add_zero, ← neg_half_sub_bT_bR_sub,
        hneg_sub, inner_add_right, inner_neg_right, inner_neg_right,
        real_inner_smul_right, inner_bT_self, real_inner_self_eq_norm_sq]
      ring
    rw [real_inner_comm]
    linarith

/-- Characterization of `-(1 - bR)⁻¹(diffDualY hC)` as the affine subspace `diffVectE hC +ᵥ bD`. -/
theorem opInv_one_sub_bR_neg_eq [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    {z : PiLp 2 (fun _ : Fin m ↦ X) |
      -z ∈ MonotoneOperator.opInv
        (MonotoneOperator.ofFun
          ⇑((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X))
        (diffDualY hC)} =
      diffVectE hC +ᵥ (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))) := by
  ext z
  simp only [Set.mem_ofPred_eq, MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_ofFun_iff,
    Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, SetLike.mem_coe]
  constructor
  · intro hz
    have hneg_eq :
        ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X) (-z) =
          ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X)
            (-diffVectE hC) :=
      hz.symm.trans (diffDualY_eq_one_sub_neg_diffVectE hC)
    rw [map_neg, map_neg] at hneg_eq
    have heq := neg_injective hneg_eq
    have hdiff :
        ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X)
          (z - diffVectE hC) = 0 := by
      rw [map_sub, heq, sub_self]
    rw [← fixSubmodule_bR_eq_bD m X, MonotoneOperator.mem_fixSubmodule_iff]
    simp only [sub_apply, one_apply_eq_self] at hdiff
    exact (sub_eq_zero.mp hdiff).symm
  · intro hd
    have hfix : bR m X (z - diffVectE hC) = z - diffVectE hC := by
      rwa [← MonotoneOperator.mem_fixSubmodule_iff, fixSubmodule_bR_eq_bD m X]
    have hzero :
        ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X)
          (z - diffVectE hC) = 0 := by
      simp only [sub_apply, one_apply_eq_self, hfix, sub_self]
    rw [map_sub, sub_eq_zero] at hzero
    rw [diffDualY_eq_one_sub_neg_diffVectE hC, map_neg, map_neg, hzero]

/-- Cycle representation `bZ C = N_{bC}⁻¹(y) ∩ (e + bD)`. -/
theorem bZ_eq_opInv_inter [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    bZ C =
      MonotoneOperator.opInv (VariationalAnalysis.convexNormalCone (bC C)) (diffDualY hC) ∩
        (diffVectE hC +ᵥ (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))) := by
  refine Set.ext fun z ↦ ?_
  rw [Set.mem_inter_iff, ← opInv_one_sub_bR_neg_eq hC, MonotoneOperator.mem_opInv_iff]
  change z ∈ bZ C ↔
    diffDualY hC ∈ VariationalAnalysis.convexNormalCone (bC C) z ∧
      diffDualY hC =
        ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X) (-z)
  constructor
  · intro hz
    have hy := bR_sub_eq_diffDualY_of_mem_bZ hC hz
    have hz_add := (mem_bZ_iff_zero_mem_opAdd hC).mp hz
    rw [MonotoneOperator.mem_opAdd_iff] at hz_add
    rcases hz_add with ⟨u, hu, v, hv, huv⟩
    rw [MonotoneOperator.mem_ofFun_iff] at hv
    have hu_eq : u = diffDualY hC := by
      rw [hv] at huv
      change u + (z - bR m X z) = 0 at huv
      rw [← hy, eq_neg_of_add_eq_zero_left huv, neg_sub]
    rw [hu_eq] at hu
    refine ⟨hu, ?_⟩
    simp only [sub_apply, one_apply_eq_self, map_neg]
    rw [← hy]
    abel
  · rintro ⟨hnc, heq⟩
    simp only [sub_apply, one_apply_eq_self, map_neg] at heq
    have hy : diffDualY hC = bR m X z - z := by
      rw [heq]
      abel
    rw [mem_bZ_iff_zero_mem_opAdd hC, MonotoneOperator.mem_opAdd_iff]
    refine ⟨diffDualY hC, hnc,
      ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X) z,
      rfl, ?_⟩
    rw [hy]
    simp only [sub_apply, one_apply_eq_self]
    abel

/-- Elementwise cycle characterization `z ∈ bZ C ↔ z - diffVectE hC ∈ bD m X ∧ z ∈ bC C`. -/
theorem mem_bZ_iff_sub_mem_bD_and_mem_bC [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) {z : PiLp 2 (fun _ : Fin m ↦ X)} :
    z ∈ bZ C ↔ z - diffVectE hC ∈ bD m X ∧ z ∈ bC C := by
  rw [bZ_eq_opInv_inter hC, Set.mem_inter_iff, MonotoneOperator.mem_opInv_iff,
    VariationalAnalysis.mem_convexNormalCone_iff, Set.mem_vadd_set_iff_neg_vadd_mem,
    vadd_eq_add, neg_add_eq_sub, SetLike.mem_coe]
  constructor
  · rintro ⟨⟨hz_bC, _⟩, hd⟩
    exact ⟨hd, hz_bC⟩
  · rintro ⟨hd, hz_bC⟩
    refine ⟨⟨hz_bC, fun c hc ↦ ?_⟩, hd⟩
    have hyd : ⟪diffDualY hC, z - diffVectE hC⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal (bD m X) _).mp (diffDualY_mem_bD_orthogonal hC) _ hd
    have hyc : ⟪diffDualY hC, c - diffVectE hC⟫_ℝ ≤ 0 := by
      have hle := ((zero_mem_enlargedDualOp_iff_verify hC).mp (diffDualY_spec hC)).2.2 c hc
      rw [inner_sub_right, inner_diffDualY_diffVectE hC, real_inner_comm]
      linarith
    have hsplit : c - z = (c - diffVectE hC) - (z - diffVectE hC) := by abel
    rw [hsplit, inner_sub_right, hyd, sub_zero]
    exact hyc

/-- Cycle representation `bZ C = e + (bD ∩ (bC - e))`. -/
theorem bZ_eq_vadd_bD_inter [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    bZ C =
      diffVectE hC +ᵥ
        ((bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))) ∩ (-diffVectE hC +ᵥ bC C)) := by
  ext z
  rw [mem_bZ_iff_sub_mem_bD_and_mem_bC hC, Set.mem_vadd_set_iff_neg_vadd_mem,
    Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, vadd_eq_add,
    neg_add_eq_sub, neg_neg, add_sub_cancel, SetLike.mem_coe]

/-- Orthogonal projection of `bZ C` onto `(bD m X)ᗮ` is contained in `{diffVectE hC}`. -/
theorem one_sub_bP_D_image_bZ_subset [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    (fun z : PiLp 2 (fun _ : Fin m ↦ X) ↦ z - bP_D m X z) '' bZ C ⊆ {diffVectE hC} := by
  rintro _ ⟨z, hz, rfl⟩
  rw [Set.mem_singleton_iff]
  dsimp only
  have hd : z - diffVectE hC ∈ bD m X := (mem_bZ_iff_sub_mem_bD_and_mem_bC hC).mp hz |>.1
  have hz_eq : z = diffVectE hC + (z - diffVectE hC) := (add_sub_cancel _ _).symm
  have hPz : bP_D m X z = z - diffVectE hC := by
    conv_lhs => rw [hz_eq]
    rw [map_add, bP_D_apply_eq_zero_of_mem_bD_orthogonal (diffVectE_mem_bD_orthogonal hC),
      bP_D_apply_eq_self_of_mem_bD hd, zero_add]
  rw [hPz]
  abel

/-- Projection of `bZ C` onto `bD m X` equals `bD ∩ (bC - e)`. -/
theorem bP_D_image_bZ_eq [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    bP_D m X '' bZ C =
      (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))) ∩ (-diffVectE hC +ᵥ bC C) := by
  ext d
  simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe,
    Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hd, hz_bC⟩ := (mem_bZ_iff_sub_mem_bD_and_mem_bC hC).mp hz
    have hz_eq : z = diffVectE hC + (z - diffVectE hC) := (add_sub_cancel _ _).symm
    have hPz : bP_D m X z = z - diffVectE hC := by
      conv_lhs => rw [hz_eq]
      rw [map_add, bP_D_apply_eq_zero_of_mem_bD_orthogonal (diffVectE_mem_bD_orthogonal hC),
        bP_D_apply_eq_self_of_mem_bD hd, zero_add]
    rw [hPz]
    exact ⟨hd, by simpa using hz_bC⟩
  · rintro ⟨hd, he_bC⟩
    refine ⟨diffVectE hC + d, ?_, ?_⟩
    · rw [mem_bZ_iff_sub_mem_bD_and_mem_bC hC]
      exact ⟨by simpa using hd, he_bC⟩
    · rw [map_add, bP_D_apply_eq_zero_of_mem_bD_orthogonal (diffVectE_mem_bD_orthogonal hC),
        bP_D_apply_eq_self_of_mem_bD hd, zero_add]

/-- Nearest-point projection of `bZ C` onto `(bD m X)ᗮ` is contained in `{diffVectE hC}`. -/
theorem nearestPointProj_bD_orthogonal_image_bZ_subset [CompleteSpace X]
    {C : Fin m → Set X} (hC : IsConvexSetFamily C) :
    Metric.nearestPointProj ((bD m X)ᗮ : Set (PiLp 2 (fun _ : Fin m ↦ X))) '' bZ C ⊆
      {diffVectE hC} := by
  simpa only [nearestPointProj_bD_orthogonal_eq] using one_sub_bP_D_image_bZ_subset hC

/-- Nearest-point projection of `bZ C` onto `bD m X` equals `bD ∩ (bC - e)`. -/
theorem nearestPointProj_bD_image_bZ_eq [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    Metric.nearestPointProj (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))) '' bZ C =
      (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))) ∩ (-diffVectE hC +ᵥ bC C) := by
  simpa only [nearestPointProj_bD_eq_bP_D] using bP_D_image_bZ_eq hC

/-- Existence of cycles is equivalent to `diffVectE hC ∈ bC C + bD m X`. -/
theorem nonempty_bZ_iff_diffVectE_mem_add [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    (bZ C).Nonempty ↔ diffVectE hC ∈ bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))) := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hd, hz_bC⟩ := (mem_bZ_iff_sub_mem_bD_and_mem_bC hC).mp hz
    refine ⟨z, hz_bC, diffVectE hC - z, ?_, add_sub_cancel z (diffVectE hC)⟩
    have hneg : diffVectE hC - z = -(z - diffVectE hC) := by abel
    rw [hneg]
    exact (bD m X).neg_mem hd
  · intro hmem
    rw [Set.mem_add] at hmem
    rcases hmem with ⟨c, hc, d, hd, hcd⟩
    refine ⟨c, (mem_bZ_iff_sub_mem_bD_and_mem_bC hC).mpr ⟨?_, hc⟩⟩
    have hsub : c - diffVectE hC = -d := by
      rw [← hcd]
      abel
    rw [hsub]
    exact (bD m X).neg_mem hd

/-- If `diffVectE hC = c + d` with `c ∈ bC C` and `d ∈ bD m X`, then `c ∈ bZ C`. -/
theorem mem_bZ_of_diffVectE_eq_add [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) {c d : PiLp 2 (fun _ : Fin m ↦ X)}
    (hc : c ∈ bC C) (hd : d ∈ bD m X) (hcd : diffVectE hC = c + d) :
    c ∈ bZ C := by
  rw [mem_bZ_iff_sub_mem_bD_and_mem_bC hC]
  refine ⟨?_, hc⟩
  have hsub : c - diffVectE hC = -d := by
    rw [hcd]
    abel
  rw [hsub]
  exact (bD m X).neg_mem hd

/-- If `z ∈ bZ C`, then `diffVectE hC = z - bP_D m X z ∈ (bC C + bD m X) ∩ (bD m X)ᗮ`. -/
theorem diffVectE_eq_sub_bP_D_of_mem_bZ [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) {z : PiLp 2 (fun _ : Fin m ↦ X)} (hz : z ∈ bZ C) :
    diffVectE hC = z - bP_D m X z ∧
      diffVectE hC ∈
        (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))) ∩
          ((bD m X)ᗮ : Set (PiLp 2 (fun _ : Fin m ↦ X))) := by
  have he_eq : diffVectE hC = z - bP_D m X z := by
    have hmem := one_sub_bP_D_image_bZ_subset hC ⟨z, hz, rfl⟩
    exact (Set.mem_singleton_iff.mp hmem).symm
  exact ⟨he_eq, (nonempty_bZ_iff_diffVectE_mem_add hC).mp ⟨z, hz⟩,
    diffVectE_mem_bD_orthogonal hC⟩

end CycleRepresentation

section DiffShift

variable {m : ℕ} [NeZero m] {X : Type*} [AddCommMonoid X]

/-- Partial sum `∑ r ∈ Finset.range k, v (i - Fin.ofNat m (r + 1))` of difference vectors
preceding index `i : Fin m`. -/
def diffShift (v : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin m) (k : ℕ) : X :=
  ∑ r ∈ Finset.range k, v (i - Fin.ofNat m (r + 1))

/-- Definitional unfolding of `diffShift`. -/
theorem diffShift_def (v : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin m) :
    diffShift v i = fun k ↦ ∑ r ∈ Finset.range k, v (i - Fin.ofNat m (r + 1)) := by
  rfl

/-- Base equation `diffShift v i 0 = 0`. -/
@[simp, grind =]
theorem diffShift_zero (v : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin m) :
    diffShift v i 0 = 0 := by
  simp [diffShift]

/-- Step equation `diffShift v i (k + 1) = diffShift v i k + v (i - Fin.ofNat m (k + 1))`. -/
@[simp, grind =]
theorem diffShift_succ (v : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin m) (k : ℕ) :
    diffShift v i (k + 1) = diffShift v i k + v (i - Fin.ofNat m (k + 1)) := by
  simp [diffShift, Finset.sum_range_succ]

end DiffShift

section DifferenceVectorAndMainTheorem

variable {m : ℕ} [NeZero m] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The tuple of difference vectors `v := bR* e - e` in `PiLp 2 (fun _ : Fin m ↦ X)`. -/
noncomputable def diffVectV [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) : PiLp 2 (fun _ : Fin m ↦ X) :=
  (bR m X).adjoint (diffVectE hC) - diffVectE hC

/-- Definitional unfolding of `diffVectV`. -/
theorem diffVectV_def [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    diffVectV hC = (bR m X).adjoint (diffVectE hC) - diffVectE hC := by
  rfl

/-- `diffVectV hC` belongs to `(bD m X)ᗮ`. -/
theorem diffVectV_mem_bD_orthogonal [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    diffVectV hC ∈ (bD m X)ᗮ := by
  have hmem :
      ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
        (bR m X).adjoint).toLinearMap (diffVectE hC) ∈
        ((bD m X)ᗮ : Set (PiLp 2 (fun _ : Fin m ↦ X))) := by
    rw [← range_one_sub_bR_adjoint_eq_bD_orthogonal m X]
    exact ⟨diffVectE hC, rfl⟩
  have hneg :
      -(((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
        (bR m X).adjoint).toLinearMap (diffVectE hC)) ∈ (bD m X)ᗮ :=
    (bD m X)ᗮ.neg_mem (SetLike.mem_coe.mp hmem)
  have heq :
      -(((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
        (bR m X).adjoint).toLinearMap (diffVectE hC)) = diffVectV hC := by
    rw [diffVectV_def]
    simp only [ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self]
    abel
  rwa [← heq]

/-- The difference vectors sum to zero: `∑ i : Fin m, diffVectV hC i = 0`. -/
theorem sum_diffVectV_eq_zero [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    ∑ i : Fin m, diffVectV hC i = 0 :=
  (mem_bD_orthogonal_iff m X).mp (diffVectV_mem_bD_orthogonal hC)

/-- Coordinatewise formula `diffVectV hC i = diffVectE hC (i + 1) - diffVectE hC i`. -/
theorem diffVectV_apply [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) (i : Fin m) :
    diffVectV hC i = diffVectE hC (i + 1) - diffVectE hC i := by
  rw [diffVectV_def, PiLp.sub_apply, bR_adjoint_apply]

/-- Coordinatewise formula `diffVectV hC i = -diffDualY hC (i + 1)`. -/
theorem diffVectV_apply_eq_neg_diffDualY [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) (i : Fin m) :
    diffVectV hC i = -diffDualY hC (i + 1) := by
  rw [diffVectV_apply, diffDualY_eq_bR_diffVectE_sub hC, PiLp.sub_apply, bR_apply]
  have hidx : (i + 1) - 1 = i := by abel
  rw [hidx, neg_sub]

/-- Relation `diffVectV hC = -(bR m X).adjoint (diffDualY hC)`. -/
theorem diffVectV_eq_neg_bR_adjoint_diffDualY [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    diffVectV hC = -(bR m X).adjoint (diffDualY hC) := by
  ext i
  rw [diffVectV_apply_eq_neg_diffDualY, PiLp.neg_apply, bR_adjoint_apply]

/-- Relation `diffDualY hC = -bR m X (diffVectV hC)`. -/
theorem diffDualY_eq_neg_bR_diffVectV [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    diffDualY hC = -bR m X (diffVectV hC) := by
  ext i
  rw [PiLp.neg_apply, bR_apply, diffVectV_apply_eq_neg_diffDualY]
  have hidx : (i - 1) + 1 = i := by abel
  rw [hidx, neg_neg]

/-- Telescoping identity `diffShift (diffVectV hC) i k = diffVectE hC i - diffVectE hC (i - k)`. -/
theorem diffShift_diffVectV_eq_sub [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) (i : Fin m) (k : ℕ) :
    diffShift (diffVectV hC) i k = diffVectE hC i - diffVectE hC (i - Fin.ofNat m k) := by
  induction k with
  | zero =>
      rw [diffShift_zero]
      have hz : Fin.ofNat m 0 = 0 := rfl
      rw [hz, sub_zero, sub_self]
  | succ k ih =>
      rw [diffShift_succ, ih, diffVectV_apply]
      have hsucc : Fin.ofNat m (k + 1) = Fin.ofNat m k + 1 := by
        ext
        simp [Fin.val_add, Nat.add_mod]
      have hidx : (i - Fin.ofNat m (k + 1)) + 1 = i - Fin.ofNat m k := by
        rw [hsucc]
        abel
      rw [hidx]
      abel

/-- **Resolution of the Geometry Conjecture**: for every `i : Fin m`, the fixed-point set
`fixedSetF C i` equals the intersection of the translated sets
`diffShift (diffVectV hC) i k +ᵥ C (i - Fin.ofNat m k)` for `0 ≤ k < m`. -/
theorem geometry_conjecture [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) (i : Fin m) :
    fixedSetF C i =
      ⋂ k ∈ Finset.range m, diffShift (diffVectV hC) i k +ᵥ C (i - Fin.ofNat m k) := by
  ext x
  rw [mem_fixedSetF_iff_exists_mem_bZ hC, Set.mem_iInter]
  constructor
  · rintro ⟨z, hz, rfl⟩ k
    rw [Set.mem_iInter]
    intro _
    obtain ⟨hd, hz_bC⟩ := (mem_bZ_iff_sub_mem_bD_and_mem_bC hC).mp hz
    have hdiag := (mem_bD_iff m X).mp hd i (i - Fin.ofNat m k)
    simp only [PiLp.sub_apply] at hdiag
    refine ⟨z (i - Fin.ofNat m k), (mem_bC_iff.mp hz_bC) (i - Fin.ofNat m k), ?_⟩
    rw [diffShift_diffVectV_eq_sub hC]
    calc
      (diffVectE hC i - diffVectE hC (i - Fin.ofNat m k)) + z (i - Fin.ofNat m k) =
          diffVectE hC i + (z (i - Fin.ofNat m k) - diffVectE hC (i - Fin.ofNat m k)) := by
        abel
      _ = diffVectE hC i + (z i - diffVectE hC i) := by rw [← hdiag]
      _ = z i := by abel
  · intro hx
    let z : PiLp 2 (fun _ : Fin m ↦ X) :=
      WithLp.toLp 2 (fun j : Fin m ↦ (x - diffVectE hC i) + diffVectE hC j)
    refine ⟨z, (mem_bZ_iff_sub_mem_bD_and_mem_bC hC).mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_bD_iff m X]
      intro j l
      simp only [z, PiLp.sub_apply]
      abel
    · rw [mem_bC_iff]
      intro j
      have hkj := hx (i - j).val
      rw [Set.mem_iInter] at hkj
      obtain ⟨c, hc, hcx⟩ := hkj (Finset.mem_range.mpr (i - j).isLt)
      have hof : Fin.ofNat m (i - j).val = i - j := by
        ext
        exact Nat.mod_eq_of_lt (i - j).isLt
      have hidx : i - Fin.ofNat m (i - j).val = j := by
        rw [hof]
        abel
      rw [diffShift_diffVectV_eq_sub hC, hidx] at hcx
      dsimp only at hcx
      rw [vadd_eq_add] at hcx
      rw [hidx] at hc
      have hzj : z j = c := by
        change (x - diffVectE hC i) + diffVectE hC j = c
        rw [← hcx]
        abel
      rwa [hzj]
    · change (x - diffVectE hC i) + diffVectE hC i = x
      abel

/-- Pointwise membership characterization of `fixedSetF C i` via translated sets. -/
theorem mem_fixedSetF_iff_forall_mem_vadd [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) {i : Fin m} {x : X} :
    x ∈ fixedSetF C i ↔
      ∀ k < m, x ∈ diffShift (diffVectV hC) i k +ᵥ C (i - Fin.ofNat m k) := by
  rw [geometry_conjecture hC i, Set.mem_iInter]
  refine forall_congr' fun k ↦ ?_
  rw [Set.mem_iInter, Finset.mem_range]

/-- Joint resolution of the Geometry Conjecture: `diffVectV hC` sums to zero and represents
every cyclic fixed-point set `fixedSetF C i` as an intersection of translated sets. -/
theorem geometry_conjecture_resolution [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    (∑ i : Fin m, diffVectV hC i = 0) ∧
      ∀ i : Fin m,
        fixedSetF C i =
          ⋂ k ∈ Finset.range m, diffShift (diffVectV hC) i k +ᵥ C (i - Fin.ofNat m k) :=
  ⟨sum_diffVectV_eq_zero hC, geometry_conjecture hC⟩

/-- Existential statement of the Geometry Conjecture. -/
theorem exists_difference_vectors [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    ∃ v : PiLp 2 (fun _ : Fin m ↦ X),
      (∑ i : Fin m, v i = 0) ∧
        ∀ i : Fin m,
          fixedSetF C i =
            ⋂ k ∈ Finset.range m, diffShift v i k +ᵥ C (i - Fin.ofNat m k) :=
  ⟨diffVectV hC, geometry_conjecture_resolution hC⟩

end DifferenceVectorAndMainTheorem

end Papers.arxiv_2012_04784
