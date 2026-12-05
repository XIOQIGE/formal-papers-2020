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
public import PaperLib.Optimization.MonotoneOperator.ForwardBackwardExt

/-!
# Finding the Difference Vectors by Forward–Backward Splitting

Formalization of Section 7 of Alwadani, Bauschke, Revalski, and Wang,
*The difference vectors for convex sets and a resolution of the geometry conjecture*
(`arXiv:2012.04784`), under standard Lean axioms.

## Main declarations

Unless prefixed, all declarations live in `namespace Papers.arxiv_2012_04784`:
- `fbNormalConeA`, `fbInvSkewB`: the normal cone operator $N_{\overline{\mathbf{C}+\mathbf{D}}}$
  and the explicit inverse $(\frac{1}{2}\mathrm{Id} + \mathbf{T})^{-1} =
  \mathrm{Id} - \mathbf{R} + 2 P_{\mathbf{D}}$.
- `isStronglyMonotoneOperator_half_id_add_bT`, `isCocoercive_fbInvSkewB`,
  `isMaximalMonotone_fbNormalConeA`, `enlargedDualOp_eq_opInv_add`,
  `zeroSet_fbDual_eq_singleton_diffVectE`: Attouch–Théra primal/dual formulation (`p:gencycle`,
  `e:200806a`, `e:200723a`, `e:200806b`) showing that $\frac{1}{2}\mathrm{Id}+\mathbf{T}$ is
  $\frac{1}{2}$-strongly monotone, its inverse is $\frac{1}{2}$-cocoercive, and the dual zero
  set is the singleton $\{\mathbf{e}\} = \mathbf{D}^\perp \cap
  \mathrm{Fix}(P_{\overline{\mathbf{C}+\mathbf{D}}}\mathbf{R})$.
- `fbSeq`, `fbSeq_succ_fb1`, `fbSeq_succ_fb2`, `tendsto_fbInvSkewB_fbSeq`,
  `tendsto_fbSeq_diffVectE`, `tendsto_fbSeq_diffDualY`, `tendsto_fbSeq_diffVectV`,
  `fb_convergence`: unrelaxed forward–backward algorithm (`t:fb`, `e:fb1`, `e:fb2`) and strong
  convergence $\mathbf{x}_n \to \mathbf{e}$ (`e:fbe`), $\mathbf{R}\mathbf{x}_n - \mathbf{x}_n -
  2P_{\mathbf{D}}\mathbf{x}_n \to \mathbf{y}$ (`e:fby`), and $\mathbf{R}^*\mathbf{x}_n -
  \mathbf{x}_n \to \mathbf{v}$ (`e:fbv`).
- `fbForwardCLM`, `fbForwardCLM_crazy_eq`, `norm_fbForwardCLM_crazy_le`,
  `lipschitzWith_fbForwardCLM_crazy`, `fbForwardCLM_two_half_eq_zero`,
  `lipschitzWith_fbForwardCLM_two_half`, `fbSeq_two_half_succ`, `fbForwardCLM_three_three_fifths`,
  `lipschitzWith_fbForwardCLM_three_three_fifths`: step-size remark (`e:crazy`, `e:crazy2`,
  `e:crazy3`) for $\gamma = m/(m+2)$ and the special cases $m=2$, $m=3$.

## Source correspondence

- `finalandarxiv.tex`: Section 7 (, lines
  2086–2292).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2012_04784

open Filter Set Topology
open scoped Pointwise InnerProductSpace MonotoneOperator NNReal

section NormalConeOp

variable {m : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Normal cone operator `A := N_{closure (bC C + bD m X)}` on `PiLp 2 (fun _ : Fin m ↦ X)`. -/
noncomputable def fbNormalConeA (C : Fin m → Set X) :
    PiLp 2 (fun _ : Fin m ↦ X) → Set (PiLp 2 (fun _ : Fin m ↦ X)) :=
  VariationalAnalysis.convexNormalCone
    (closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))))

/-- Definitional unfolding of `fbNormalConeA`. -/
theorem fbNormalConeA_def (C : Fin m → Set X) :
    fbNormalConeA C =
      VariationalAnalysis.convexNormalCone
        (closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))))) := by
  rfl

/-- Pointwise evaluation of `fbNormalConeA`. -/
@[simp, grind =]
theorem fbNormalConeA_apply (C : Fin m → Set X) (x : PiLp 2 (fun _ : Fin m ↦ X)) :
    fbNormalConeA C x =
      VariationalAnalysis.convexNormalCone
        (closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))))) x := by
  rfl

private lemma closure_bC_add_bD_props {C : Fin m → Set X} (hC : IsConvexSetFamily C) :
    (closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))))).Nonempty ∧
      IsClosed (closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))))) ∧
      Convex ℝ (closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))))) := by
  obtain ⟨c₀, hc₀⟩ := hC.bC_props.1
  have hne : (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))).Nonempty :=
    ⟨c₀ + 0, Set.add_mem_add hc₀ (bD m X).zero_mem⟩
  have hconv : Convex ℝ (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))) :=
    (convex_bC fun i ↦ hC.convex i).add (bD m X).convex
  exact ⟨hne.mono subset_closure, isClosed_closure, hconv.closure⟩

end NormalConeOp

section SkewInvOp

variable (m : ℕ) [NeZero m] (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Continuous linear operator `(1/2 • Id + bT)⁻¹ = Id - bR + 2 • bP_D` on
`PiLp 2 (fun _ : Fin m ↦ X)`. -/
noncomputable def fbInvSkewB :
    PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X) :=
  (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
    bR m X + (2 : ℝ) • bP_D m X

/-- Definitional unfolding of `fbInvSkewB`. -/
theorem fbInvSkewB_def :
    fbInvSkewB m X =
      (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
        bR m X + (2 : ℝ) • bP_D m X := by
  rfl

/-- Pointwise evaluation of `fbInvSkewB`. -/
@[simp, grind =]
theorem fbInvSkewB_apply (x : PiLp 2 (fun _ : Fin m ↦ X)) :
    fbInvSkewB m X x = x - bR m X x + (2 : ℝ) • bP_D m X x := by
  rfl

/-- `(1 / 2 : ℝ) • 1 + bT m X` is `(1 / 2)`-strongly monotone. -/
theorem isStronglyMonotoneOperator_half_id_add_bT :
    IsStronglyMonotoneOperator (1 / 2 : ℝ)
      ⇑((1 / 2 : ℝ) •
          (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) + bT m X) := by
  intro x y
  have hdiff :
      ((1 / 2 : ℝ) •
          (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) + bT m X) x -
        ((1 / 2 : ℝ) •
          (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) + bT m X) y =
        (1 / 2 : ℝ) • (x - y) + bT m X (x - y) := by
    simp only [add_apply, smul_apply, one_apply_eq_self, map_sub, smul_sub]
    abel
  have h0 : ⟪bT m X (x - y), x - y⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_bT_self _
  rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h0, add_zero]

/-- `fbInvSkewB m X` is `(1 / 2)`-cocoercive. -/
theorem isCocoercive_fbInvSkewB :
    IsCocoercive (1 / 2 : ℝ) ⇑(fbInvSkewB m X) := by
  intro x y
  let u : PiLp 2 (fun _ : Fin m ↦ X) := fbInvSkewB m X (x - y)
  have hu : fbInvSkewB m X x - fbInvSkewB m X y = u := (map_sub (fbInvSkewB m X) x y).symm
  have hxy :
      x - y =
        ((1 / 2 : ℝ) •
            (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) + bT m X) u := by
    simpa [u, fbInvSkewB_def] using (half_id_add_bT_comp_inv_apply m X (x - y)).symm
  rw [hu, hxy]
  simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inner_bT_self, add_zero, le_refl]

/-- Operator inverse identity `opInv (ofFun ((1/2) • 1 + bT)) = ofFun (fbInvSkewB m X)`. -/
theorem opInv_half_id_add_bT_eq_fbInvSkewB :
    MonotoneOperator.opInv
        (MonotoneOperator.ofFun
          ⇑((1 / 2 : ℝ) •
              (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
            bT m X)) =
      MonotoneOperator.ofFun ⇑(fbInvSkewB m X) := by
  rw [fbInvSkewB_def]
  exact opInv_half_id_add_bT m X

end SkewInvOp

section PropositionGenCycle

variable {m : ℕ} [NeZero m] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

omit [NeZero m] in
/-- Maximal monotonicity of `fbNormalConeA C` when `IsConvexSetFamily C`. -/
theorem isMaximalMonotone_fbNormalConeA [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    MonotoneOperator.IsMaximalMonotone (fbNormalConeA C) := by
  obtain ⟨hS_ne, hS_cl, hS_cv⟩ := closure_bC_add_bD_props hC
  rw [fbNormalConeA_def]
  exact MonotoneOperator.isMaximalMonotone_convexNormalCone hS_ne hS_cl hS_cv

/-- Attouch–Théra primal representation (`e:200806a`):
`enlargedDualOp C = opInv (fbNormalConeA C) + ((1 / 2) • 1 + bT)`. -/
theorem enlargedDualOp_eq_opInv_add [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    enlargedDualOp C =
      MonotoneOperator.opAdd
        (MonotoneOperator.opInv (fbNormalConeA C))
        (MonotoneOperator.ofFun
          ⇑((1 / 2 : ℝ) •
              (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
            bT m X)) := by
  have hS_conv : Convex ℝ (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))) :=
    (convex_bC fun i ↦ hC.convex i).add (bD m X).convex
  rw [enlargedDualOp_def, fbNormalConeA_def,
    MonotoneOperator.subdifferential_supportFun_eq_opInv_convexNormalCone_closure hS_conv]

/-- Evaluation `fbInvSkewB m X (diffVectE hC) = -diffDualY hC`. -/
theorem fbInvSkewB_diffVectE [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    fbInvSkewB m X (diffVectE hC) = -diffDualY hC := by
  have he :
      -diffVectE hC =
        ((1 / 2 : ℝ) •
            (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) + bT m X)
          (diffDualY hC) := by
    rw [diffVectE_def]
    simp only [add_apply, smul_apply, one_apply_eq_self]
    abel
  have hinv := inv_comp_half_id_add_bT_apply m X (diffDualY hC)
  rw [← fbInvSkewB_def, ← he, map_neg] at hinv
  exact neg_eq_iff_eq_neg.mp hinv

/-- Representation `N_{closure (bC + bD)}⁻¹(y) ∩ {-((1/2)•1 + bT) y} = {e}` (`e:200723b`). -/
theorem opInv_fbNormalConeA_inter_neg_half_id_add_bT [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    MonotoneOperator.opInv (fbNormalConeA C) (diffDualY hC) ∩
        {-(((1 / 2 : ℝ) •
            (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
          bT m X) (diffDualY hC))} =
      {diffVectE hC} := by
  have he_eq :
      -(((1 / 2 : ℝ) •
          (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
        bT m X) (diffDualY hC)) = diffVectE hC := by
    rw [diffVectE_def]
    simp only [add_apply, smul_apply, one_apply_eq_self]
    abel
  rw [he_eq]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, MonotoneOperator.mem_opInv_iff,
    fbNormalConeA_apply]
  exact ⟨fun ⟨_, hx⟩ ↦ hx,
    fun hx ↦ by subst hx; exact ⟨diffDualY_mem_convexNormalCone_closure hC, rfl⟩⟩

private lemma bP_D_eq_zero_of_mem_bD_orthogonal {x : PiLp 2 (fun _ : Fin m ↦ X)}
    (hx : x ∈ (bD m X)ᗮ) :
    bP_D m X x = 0 := by
  ext i
  rw [bP_D_apply, (mem_bD_orthogonal_iff m X).mp hx, smul_zero, PiLp.zero_apply]

/-- Proposition `p:gencycle` (`e:200723a`, `e:200806b`): the Attouch–Théra dual problem
`0 ∈ N_{closure (bC + bD)}(x) + (1/2 • Id + bT)⁻¹(x)` has unique solution `diffVectE hC`, and
`{diffVectE hC} = bD⊥ ∩ Fix(P_{closure (bC + bD)} ∘ bR)`. -/
theorem zeroSet_fbDual_eq_singleton_diffVectE [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (fbNormalConeA C) (MonotoneOperator.ofFun ⇑(fbInvSkewB m X))) =
      {diffVectE hC} ∧
      ({diffVectE hC} : Set (PiLp 2 (fun _ : Fin m ↦ X))) =
        ((bD m X)ᗮ : Set (PiLp 2 (fun _ : Fin m ↦ X))) ∩
          Function.fixedPoints
            (fun x ↦ Metric.nearestPointProj
              (closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))))) (bR m X x)) := by
  have hzer :
      MonotoneOperator.zeroSet
          (MonotoneOperator.opAdd (fbNormalConeA C) (MonotoneOperator.ofFun ⇑(fbInvSkewB m X))) =
        {diffVectE hC} := by
    ext x
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, v, hv, huv⟩
      rw [MonotoneOperator.mem_ofFun_iff] at hv
      have hu_eq : u = -fbInvSkewB m X x := by
        rw [hv] at huv
        exact eq_neg_of_add_eq_zero_left huv
      rw [hu_eq, fbNormalConeA_apply] at hu
      set y : PiLp 2 (fun _ : Fin m ↦ X) := -fbInvSkewB m X x
      have hx_eq :
          x =
            ((1 / 2 : ℝ) •
                (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
              bT m X) (-y) := by
        have hy : -y = fbInvSkewB m X x := neg_neg _
        rw [hy, fbInvSkewB_def]
        exact (half_id_add_bT_comp_inv_apply m X x).symm
      have hx_e : x = -((1 / 2 : ℝ) • y) - bT m X y := by
        rw [hx_eq]
        simp only [map_neg, add_apply, smul_apply, one_apply_eq_self]
        abel
      rw [hx_e] at hu
      have hy_dual : (0 : PiLp 2 (fun _ : Fin m ↦ X)) ∈ enlargedDualOp C y :=
        (zero_mem_enlargedDualOp_iff_mem_convexNormalCone hC).mpr hu
      have hy_eq : y = diffDualY hC := diffDualY_unique hC hy_dual
      rw [hx_e, hy_eq, diffVectE_def]
    · rintro rfl
      refine ⟨diffDualY hC, ?_, fbInvSkewB m X (diffVectE hC), rfl, ?_⟩
      · rw [fbNormalConeA_apply]
        exact diffDualY_mem_convexNormalCone_closure hC
      · rw [fbInvSkewB_diffVectE hC, add_neg_cancel]
  refine ⟨hzer, ?_⟩
  obtain ⟨hS_ne, hS_cl, hS_cv⟩ := closure_bC_add_bD_props hC
  ext x
  simp only [Set.mem_singleton_iff, Set.mem_inter_iff, SetLike.mem_coe,
    Function.mem_fixedPoints_iff]
  constructor
  · rintro rfl
    refine ⟨diffVectE_mem_bD_orthogonal hC, ?_⟩
    have hnorm :
        bR m X (diffVectE hC) - diffVectE hC ∈
          VariationalAnalysis.convexNormalCone
            (closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))))
            (diffVectE hC) := by
      rw [← diffDualY_eq_bR_diffVectE_sub hC]
      exact diffDualY_mem_convexNormalCone_closure hC
    have he_mem :
        diffVectE hC ∈ closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))) :=
      (diffVectE_mem_bD_orthogonal_inter_closure hC).2
    have hproj := (VariationalAnalysis.mem_convexNormalCone_iff_proj_eq
      hS_ne hS_cl hS_cv he_mem).mp hnorm
    rwa [add_sub_cancel] at hproj
  · rintro ⟨hx_orth, hfix⟩
    have hsub := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
      hS_ne hS_cl hS_cv (bR m X x)
    rw [hfix] at hsub
    have hx_zer :
        x ∈ MonotoneOperator.zeroSet
          (MonotoneOperator.opAdd (fbNormalConeA C)
            (MonotoneOperator.ofFun ⇑(fbInvSkewB m X))) := by
      rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
      refine ⟨bR m X x - x, hsub, fbInvSkewB m X x, rfl, ?_⟩
      rw [fbInvSkewB_apply, bP_D_eq_zero_of_mem_bD_orthogonal hx_orth, smul_zero, add_zero]
      abel
    rw [hzer, Set.mem_singleton_iff] at hx_zer
    exact hx_zer

end PropositionGenCycle

section ForwardBackwardTheorem

variable {m : ℕ} [NeZero m] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The unrelaxed (`λ_n ≡ 1`) forward–backward splitting sequence (`t:fb`) for the dual problem
`0 ∈ N_{closure (bC + bD)}(x) + fbInvSkewB x`. -/
noncomputable def fbSeq (C : Fin m → Set X) (γ : ℝ)
    (x₀ : PiLp 2 (fun _ : Fin m ↦ X)) : ℕ → PiLp 2 (fun _ : Fin m ↦ X) :=
  MonotoneOperator.forwardBackwardSeq (fbNormalConeA C) ⇑(fbInvSkewB m X) γ (fun _ ↦ 1) x₀

/-- Definitional unfolding of `fbSeq`. -/
theorem fbSeq_def (C : Fin m → Set X) (γ : ℝ) (x₀ : PiLp 2 (fun _ : Fin m ↦ X)) :
    fbSeq C γ x₀ =
      MonotoneOperator.forwardBackwardSeq (fbNormalConeA C) ⇑(fbInvSkewB m X) γ (fun _ ↦ 1) x₀ := by
  rfl

/-- Initial term of `fbSeq`: `fbSeq C γ x₀ 0 = x₀`. -/
@[simp, grind =]
theorem fbSeq_zero (C : Fin m → Set X) (γ : ℝ) (x₀ : PiLp 2 (fun _ : Fin m ↦ X)) :
    fbSeq C γ x₀ 0 = x₀ := by
  exact MonotoneOperator.forwardBackwardSeq_zero _ _ _ _ _

/-- Forward–backward iteration formula (`e:fb1`) for `0 < γ`:
`x_{n+1} = P_{closure (bC + bD)}(x_n - γ • fbInvSkewB x_n)`. -/
theorem fbSeq_succ_fb1 [CompleteSpace X] {C : Fin m → Set X} (hC : IsConvexSetFamily C)
    {γ : ℝ} (hγ : 0 < γ) (x₀ : PiLp 2 (fun _ : Fin m ↦ X)) (n : ℕ) :
    fbSeq C γ x₀ (n + 1) =
      Metric.nearestPointProj
        (closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))))
        (fbSeq C γ x₀ n - γ • fbInvSkewB m X (fbSeq C γ x₀ n)) := by
  obtain ⟨hS_ne, hS_cl, hS_cv⟩ := closure_bC_add_bD_props hC
  rw [fbSeq_def, MonotoneOperator.forwardBackwardSeq_const_one_succ, fbNormalConeA_def]
  exact MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj
    hS_ne hS_cl hS_cv hγ _

/-- Expanded forward–backward iteration formula (`e:fb2`) for `0 < γ`:
`x_{n+1} = P_{closure (bC + bD)}((1 - γ) • x_n + γ • bR x_n - (2 * γ) • bP_D x_n)`. -/
theorem fbSeq_succ_fb2 [CompleteSpace X] {C : Fin m → Set X} (hC : IsConvexSetFamily C)
    {γ : ℝ} (hγ : 0 < γ) (x₀ : PiLp 2 (fun _ : Fin m ↦ X)) (n : ℕ) :
    fbSeq C γ x₀ (n + 1) =
      Metric.nearestPointProj
        (closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))))
        ((1 - γ) • fbSeq C γ x₀ n + γ • bR m X (fbSeq C γ x₀ n) -
          (2 * γ) • bP_D m X (fbSeq C γ x₀ n)) := by
  rw [fbSeq_succ_fb1 hC hγ x₀ n]
  congr 1
  rw [fbInvSkewB_apply, smul_add, smul_sub, smul_smul, sub_smul, one_smul]
  have hmul : γ * 2 = 2 * γ := mul_comm γ 2
  rw [hmul]
  abel

/-- Strong convergence of `fbInvSkewB m X (fbSeq C γ x₀ n)` to `-diffDualY hC` (`e:fb3`). -/
theorem tendsto_fbInvSkewB_fbSeq [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (x₀ : PiLp 2 (fun _ : Fin m ↦ X)) :
    Tendsto (fun n ↦ fbInvSkewB m X (fbSeq C γ x₀ n)) atTop (𝓝 (-diffDualY hC)) := by
  have he_zer :
      diffVectE hC ∈
        MonotoneOperator.zeroSet
          (MonotoneOperator.opAdd (fbNormalConeA C)
            (MonotoneOperator.ofFun ⇑(fbInvSkewB m X))) := by
    rw [(zeroSet_fbDual_eq_singleton_diffVectE hC).1, Set.mem_singleton_iff]
  have hγ' : γ ∈ Set.Ioo (0 : ℝ) (2 * (1 / 2 : ℝ)) := by
    simpa [mul_one_div] using hγ
  have ht :=
    MonotoneOperator.tendsto_cocoercive_forwardBackwardSeq_const_one
      (isMaximalMonotone_fbNormalConeA hC) (by norm_num : (0 : ℝ) < 1 / 2)
      (isCocoercive_fbInvSkewB m X) hγ' x₀ he_zer
  simpa [fbSeq_def, fbInvSkewB_diffVectE hC] using ht

/-- Strong convergence `fbSeq C γ x₀ n → diffVectE hC` (`e:fbe`). -/
theorem tendsto_fbSeq_diffVectE [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (x₀ : PiLp 2 (fun _ : Fin m ↦ X)) :
    Tendsto (fbSeq C γ x₀) atTop (𝓝 (diffVectE hC)) := by
  let L : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X) :=
    (1 / 2 : ℝ) •
      (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) + bT m X
  have ht := (L.continuous.continuousAt.tendsto).comp (tendsto_fbInvSkewB_fbSeq hC hγ x₀)
  have hseq :
      (fun n ↦ L (fbInvSkewB m X (fbSeq C γ x₀ n))) = fbSeq C γ x₀ := by
    funext n
    simpa [L, fbInvSkewB_def] using half_id_add_bT_comp_inv_apply m X (fbSeq C γ x₀ n)
  have hlim : L (-diffDualY hC) = diffVectE hC := by
    rw [← fbInvSkewB_diffVectE hC]
    simpa [L, fbInvSkewB_def] using half_id_add_bT_comp_inv_apply m X (diffVectE hC)
  change Tendsto (fun n ↦ L (fbInvSkewB m X (fbSeq C γ x₀ n))) atTop (𝓝 (L (-diffDualY hC))) at ht
  rw [hseq, hlim] at ht
  exact ht

/-- Strong convergence `bR x_n - x_n - 2 P_D x_n → diffDualY hC` (`e:fby`). -/
theorem tendsto_fbSeq_diffDualY [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (x₀ : PiLp 2 (fun _ : Fin m ↦ X)) :
    Tendsto
      (fun n ↦ bR m X (fbSeq C γ x₀ n) - fbSeq C γ x₀ n - (2 : ℝ) • bP_D m X (fbSeq C γ x₀ n))
      atTop (𝓝 (diffDualY hC)) := by
  have ht := (tendsto_fbInvSkewB_fbSeq hC hγ x₀).neg
  have hseq :
      (fun n ↦ -(fbInvSkewB m X (fbSeq C γ x₀ n))) =
        fun n ↦ bR m X (fbSeq C γ x₀ n) - fbSeq C γ x₀ n - (2 : ℝ) • bP_D m X (fbSeq C γ x₀ n) := by
    funext n
    rw [fbInvSkewB_apply]
    abel
  rw [hseq, neg_neg] at ht
  exact ht

/-- Strong convergence `bR* x_n - x_n → diffVectV hC` (`e:fbv`). -/
theorem tendsto_fbSeq_diffVectV [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (x₀ : PiLp 2 (fun _ : Fin m ↦ X)) :
    Tendsto (fun n ↦ (bR m X).adjoint (fbSeq C γ x₀ n) - fbSeq C γ x₀ n)
      atTop (𝓝 (diffVectV hC)) := by
  let L : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X) :=
    (bR m X).adjoint -
      (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X))
  have ht := (L.continuous.continuousAt.tendsto).comp (tendsto_fbSeq_diffVectE hC hγ x₀)
  have hseq :
      (fun n ↦ L (fbSeq C γ x₀ n)) =
        fun n ↦ (bR m X).adjoint (fbSeq C γ x₀ n) - fbSeq C γ x₀ n := by
    funext n
    simp [L]
  have hlim : L (diffVectE hC) = diffVectV hC := by
    simp [L, diffVectV_def]
  simpa [Function.comp_def, hseq, hlim] using ht

/-- Theorem `t:fb` (joint strong convergence): for `γ ∈ (0, 1)` and any `x₀`, the unrelaxed
forward–backward sequence `x_n = fbSeq C γ x₀ n` satisfies `x_n → diffVectE hC` (`e:fbe`),
`bR x_n - x_n - 2 • bP_D x_n → diffDualY hC` (`e:fby`), and
`(bR m X).adjoint x_n - x_n → diffVectV hC` (`e:fbv`). -/
theorem fb_convergence [CompleteSpace X] {C : Fin m → Set X} (hC : IsConvexSetFamily C)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (x₀ : PiLp 2 (fun _ : Fin m ↦ X)) :
    Tendsto (fbSeq C γ x₀) atTop (𝓝 (diffVectE hC)) ∧
      Tendsto
        (fun n ↦ bR m X (fbSeq C γ x₀ n) - fbSeq C γ x₀ n - (2 : ℝ) • bP_D m X (fbSeq C γ x₀ n))
        atTop (𝓝 (diffDualY hC)) ∧
      Tendsto (fun n ↦ (bR m X).adjoint (fbSeq C γ x₀ n) - fbSeq C γ x₀ n)
        atTop (𝓝 (diffVectV hC)) :=
  ⟨tendsto_fbSeq_diffVectE hC hγ x₀,
    tendsto_fbSeq_diffDualY hC hγ x₀,
    tendsto_fbSeq_diffVectV hC hγ x₀⟩

end ForwardBackwardTheorem

section StepSizeRemark

variable (m : ℕ) [NeZero m] (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The forward linear operator `(1 - γ) • 1 + γ • bR - (2 * γ) • bP_D` appearing inside
`e:fb2`. -/
noncomputable def fbForwardCLM (γ : ℝ) :
    PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X) :=
  (1 - γ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
    γ • bR m X - (2 * γ) • bP_D m X

/-- Definitional unfolding of `fbForwardCLM`. -/
theorem fbForwardCLM_def (γ : ℝ) :
    fbForwardCLM m X γ =
      (1 - γ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
        γ • bR m X - (2 * γ) • bP_D m X := by
  rfl

/-- Pointwise evaluation of `fbForwardCLM`. -/
@[simp, grind =]
theorem fbForwardCLM_apply (γ : ℝ) (x : PiLp 2 (fun _ : Fin m ↦ X)) :
    fbForwardCLM m X γ x =
      (1 - γ) • x + γ • bR m X x - (2 * γ) • bP_D m X x := by
  rfl

/-- Rewriting the step `e:fb2` using `fbForwardCLM`. -/
theorem fbSeq_succ_eq_nearestPointProj_fbForwardCLM [CompleteSpace X]
    {C : Fin m → Set X} (hC : IsConvexSetFamily C) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : PiLp 2 (fun _ : Fin m ↦ X)) (n : ℕ) :
    fbSeq C γ x₀ (n + 1) =
      Metric.nearestPointProj
        (closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X)))))
        (fbForwardCLM m X γ (fbSeq C γ x₀ n)) := by
  simpa [fbForwardCLM_apply] using fbSeq_succ_fb2 hC hγ x₀ n

/-- Algebraic identity (`e:crazy`) for `γ = m / (m + 2)` and `2 ≤ m`:
`fbForwardCLM m X (m / (m + 2)) =
  ((m - 2) / (m + 2)) • bR m X - (2 / (m + 2)) • ∑ k ∈ Finset.Ico 2 m, bR m X ^ k`. -/
theorem fbForwardCLM_crazy_eq (hm : 2 ≤ m) :
    fbForwardCLM m X ((m : ℝ) / ((m : ℝ) + 2)) =
      (((m : ℝ) - 2) / ((m : ℝ) + 2)) • bR m X -
        (2 / ((m : ℝ) + 2)) • ∑ k ∈ Finset.Ico 2 m, bR m X ^ k := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have h1 : 1 - (m : ℝ) / ((m : ℝ) + 2) = 2 / ((m : ℝ) + 2) := by
    field_simp
    ring
  have hsum :
      ∑ k ∈ Finset.range m, bR m X ^ k =
        (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
          bR m X + ∑ k ∈ Finset.Ico 2 m, bR m X ^ k := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m), pow_zero, pow_one, add_assoc]
  have hP :
      (2 * ((m : ℝ) / ((m : ℝ) + 2))) • bP_D m X =
        (2 / ((m : ℝ) + 2)) •
            (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
          (2 / ((m : ℝ) + 2)) • bR m X +
          (2 / ((m : ℝ) + 2)) • ∑ k ∈ Finset.Ico 2 m, bR m X ^ k := by
    rw [bP_D_def, MonotoneOperator.avgProj_def, smul_smul]
    have hc : 2 * ((m : ℝ) / ((m : ℝ) + 2)) * (m : ℝ)⁻¹ = 2 / ((m : ℝ) + 2) := by
      field_simp
    rw [hc, hsum, smul_add, smul_add]
  rw [fbForwardCLM_def, h1, hP]
  have hcoeff :
      (((m : ℝ) - 2) / ((m : ℝ) + 2)) • bR m X =
        ((m : ℝ) / ((m : ℝ) + 2)) • bR m X - (2 / ((m : ℝ) + 2)) • bR m X := by
    ext x
    simp only [sub_apply, smul_apply]
    rw [show ((m : ℝ) - 2) / ((m : ℝ) + 2) = (m : ℝ) / ((m : ℝ) + 2) - 2 / ((m : ℝ) + 2) by ring,
      sub_smul]
  rw [hcoeff]
  abel

private lemma norm_pow_bR_apply (k : ℕ) (x : PiLp 2 (fun _ : Fin m ↦ X)) :
    ‖(bR m X ^ k) x‖ = ‖x‖ := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      have hstep : ‖bR m X ((bR m X ^ k) x)‖ = ‖(bR m X ^ k) x‖ := by
        simpa [dist_zero_right] using (isometry_bR m X).dist_eq ((bR m X ^ k) x) 0
      rw [hstep, ih]

/-- Operator norm bound (`e:crazy`):
`‖fbForwardCLM m X (m / (m + 2))‖ ≤ 3 * (m - 2) / (m + 2)` when `2 ≤ m`. -/
theorem norm_fbForwardCLM_crazy_le (hm : 2 ≤ m) :
    ‖fbForwardCLM m X ((m : ℝ) / ((m : ℝ) + 2))‖ ≤ 3 * ((m : ℝ) - 2) / ((m : ℝ) + 2) := by
  rw [fbForwardCLM_crazy_eq m X hm]
  have hm2_nonneg : 0 ≤ (m : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hm)
  have hden_pos : 0 < (m : ℝ) + 2 := by positivity
  have hc1_nonneg : 0 ≤ ((m : ℝ) - 2) / ((m : ℝ) + 2) := div_nonneg hm2_nonneg hden_pos.le
  have hc2_nonneg : 0 ≤ 2 / ((m : ℝ) + 2) := by positivity
  have hbound_nonneg : 0 ≤ 3 * ((m : ℝ) - 2) / ((m : ℝ) + 2) :=
    div_nonneg (mul_nonneg (by norm_num) hm2_nonneg) hden_pos.le
  refine ContinuousLinearMap.opNorm_le_bound _ hbound_nonneg fun x ↦ ?_
  have hR_norm : ‖bR m X x‖ = ‖x‖ := by
    simpa [pow_one] using norm_pow_bR_apply m X 1 x
  have hsum_norm : ‖(∑ k ∈ Finset.Ico 2 m, bR m X ^ k) x‖ ≤ ((m : ℝ) - 2) * ‖x‖ := by
    have heval :
        (∑ k ∈ Finset.Ico 2 m, bR m X ^ k) x = ∑ k ∈ Finset.Ico 2 m, (bR m X ^ k) x := by
      simp
    rw [heval]
    calc
      ‖∑ k ∈ Finset.Ico 2 m, (bR m X ^ k) x‖
          ≤ ∑ k ∈ Finset.Ico 2 m, ‖(bR m X ^ k) x‖ := norm_sum_le _ _
      _ = ∑ _k ∈ Finset.Ico 2 m, ‖x‖ :=
          Finset.sum_congr rfl fun k _ ↦ norm_pow_bR_apply m X k x
      _ = ((Finset.Ico 2 m).card : ℝ) * ‖x‖ := by simp [nsmul_eq_mul]
      _ = ((m - 2 : ℕ) : ℝ) * ‖x‖ := by rw [Nat.card_Ico]
      _ = ((m : ℝ) - 2) * ‖x‖ := by rw [Nat.cast_sub hm]; norm_num
  calc
    ‖((((m : ℝ) - 2) / ((m : ℝ) + 2)) • bR m X -
          (2 / ((m : ℝ) + 2)) • ∑ k ∈ Finset.Ico 2 m, bR m X ^ k) x‖
        = ‖(((m : ℝ) - 2) / ((m : ℝ) + 2)) • bR m X x -
            (2 / ((m : ℝ) + 2)) • (∑ k ∈ Finset.Ico 2 m, bR m X ^ k) x‖ := by
          simp only [sub_apply, smul_apply]
    _ ≤ ‖(((m : ℝ) - 2) / ((m : ℝ) + 2)) • bR m X x‖ +
          ‖(2 / ((m : ℝ) + 2)) • (∑ k ∈ Finset.Ico 2 m, bR m X ^ k) x‖ := norm_sub_le _ _
    _ = (((m : ℝ) - 2) / ((m : ℝ) + 2)) * ‖x‖ +
          (2 / ((m : ℝ) + 2)) * ‖(∑ k ∈ Finset.Ico 2 m, bR m X ^ k) x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hc1_nonneg,
            Real.norm_of_nonneg hc2_nonneg, hR_norm]
    _ ≤ (((m : ℝ) - 2) / ((m : ℝ) + 2)) * ‖x‖ +
          (2 / ((m : ℝ) + 2)) * (((m : ℝ) - 2) * ‖x‖) := by
          gcongr
    _ = (3 * ((m : ℝ) - 2) / ((m : ℝ) + 2)) * ‖x‖ := by ring

/-- Lipschitz continuity (`e:crazy`): for `2 ≤ m`, `fbForwardCLM m X (m / (m + 2))` is
`3 * (m - 2) / (m + 2)`-Lipschitz. -/
theorem lipschitzWith_fbForwardCLM_crazy (hm : 2 ≤ m) :
    LipschitzWith
      ⟨3 * ((m : ℝ) - 2) / ((m : ℝ) + 2),
        div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast hm)))
          (by positivity)⟩
      (fbForwardCLM m X ((m : ℝ) / ((m : ℝ) + 2))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  refine (ContinuousLinearMap.le_opNorm _ (x - y)).trans ?_
  exact mul_le_mul_of_nonneg_right (norm_fbForwardCLM_crazy_le m X hm) (norm_nonneg (x - y))

/-- Special case `m = 2`, `γ = 1 / 2` (`e:crazy2`): `fbForwardCLM 2 X (1 / 2) = 0`. -/
theorem fbForwardCLM_two_half_eq_zero :
    fbForwardCLM 2 X (1 / 2) = 0 := by
  have hc := fbForwardCLM_crazy_eq 2 X (by decide)
  have hIco : Finset.Ico 2 2 = ∅ := by decide
  simp only [Nat.cast_ofNat, hIco, Finset.sum_empty, smul_zero, sub_zero] at hc
  norm_num at hc
  exact hc

/-- Special case `m = 2`, `γ = 1 / 2` (`e:crazy2`): `fbForwardCLM 2 X (1 / 2)` is `0`-Lipschitz. -/
theorem lipschitzWith_fbForwardCLM_two_half :
    LipschitzWith (0 : ℝ≥0) (fbForwardCLM 2 X (1 / 2)) := by
  rw [fbForwardCLM_two_half_eq_zero]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp

/-- Special case `m = 2`, `γ = 1 / 2` (`e:crazy2`): every successor iterate satisfies
`fbSeq C (1 / 2) x₀ (n + 1) = P_{closure (bC + bD)}(0) = diffVectE hC`. -/
theorem fbSeq_two_half_succ [CompleteSpace X] {C : Fin 2 → Set X}
    (hC : IsConvexSetFamily C) (x₀ : PiLp 2 (fun _ : Fin 2 ↦ X)) (n : ℕ) :
    fbSeq C (1 / 2) x₀ (n + 1) =
        Metric.nearestPointProj
          (closure (bC C + (bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))))) 0 ∧
      Metric.nearestPointProj
          (closure (bC C + (bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))))) 0 =
        diffVectE hC := by
  have hstep :
      ∀ k : ℕ,
        fbSeq C (1 / 2) x₀ (k + 1) =
          Metric.nearestPointProj
            (closure (bC C + (bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))))) 0 := by
    intro k
    rw [fbSeq_succ_eq_nearestPointProj_fbForwardCLM 2 X hC (by norm_num : (0 : ℝ) < 1 / 2) x₀ k,
      fbForwardCLM_two_half_eq_zero, zero_apply]
  refine ⟨hstep n, ?_⟩
  have ht := (tendsto_fbSeq_diffVectE hC (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) x₀).comp
    (tendsto_add_atTop_nat 1)
  have hconst :
      ((fbSeq C (1 / 2) x₀) ∘ (· + 1)) =
        fun _ : ℕ ↦
          Metric.nearestPointProj
            (closure (bC C + (bD 2 X : Set (PiLp 2 (fun _ : Fin 2 ↦ X))))) 0 := by
    funext k
    exact hstep k
  rw [hconst] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- Special case `m = 3`, `γ = 3 / 5` (`e:crazy3`):
`fbForwardCLM 3 X (3 / 5) = (1 / 5) • bR 3 X - (2 / 5) • (bR 3 X ^ 2)`. -/
theorem fbForwardCLM_three_three_fifths :
    fbForwardCLM 3 X (3 / 5) =
      (1 / 5 : ℝ) • bR 3 X - (2 / 5 : ℝ) • (bR 3 X ^ 2) := by
  have hc := fbForwardCLM_crazy_eq 3 X (by decide)
  have hIco : Finset.Ico 2 3 = {2} := by decide
  simp only [Nat.cast_ofNat, hIco, Finset.sum_singleton] at hc
  norm_num at hc
  exact hc

/-- Special case `m = 3`, `γ = 3 / 5` (`e:crazy3`):
`fbForwardCLM 3 X (3 / 5)` is `(3 / 5)`-Lipschitz. -/
theorem lipschitzWith_fbForwardCLM_three_three_fifths :
    LipschitzWith (3 / 5 : ℝ≥0) (fbForwardCLM 3 X (3 / 5)) := by
  have hL := lipschitzWith_fbForwardCLM_crazy 3 X (by decide)
  simp only [Nat.cast_ofNat] at hL
  have hgamma : (3 : ℝ) / ((3 : ℝ) + 2) = 3 / 5 := by norm_num
  have hK :
      (⟨3 * ((3 : ℝ) - 2) / ((3 : ℝ) + 2),
          div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (by norm_num)))
            (by positivity)⟩ : ℝ≥0) =
        (3 / 5 : ℝ≥0) := by
    ext
    norm_num
  rw [hgamma, hK] at hL
  exact hL

end StepSizeRemark

end Papers.arxiv_2012_04784
