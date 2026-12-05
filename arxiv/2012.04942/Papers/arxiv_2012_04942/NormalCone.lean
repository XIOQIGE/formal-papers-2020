module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Correa, A. Hantoute, M. A. López,
   "Alternative representations of the normal cone to the domain of supremum functions and
   subdifferential calculus", arXiv:2012.04942v1, https://arxiv.org/abs/2012.04942v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04942.ApproxSubdiff
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Data.EReal.Operations

/-!
# Normal Cone to the Effective Domain of Supremum Functions (`arXiv:2012.04942v1`)

Representations of the normal cone $\mathrm{N}_{\mathrm{dom}\,f}(x)$ to the effective domain of a
pointwise supremum function $f = \sup_{t \in T} f_t$ in terms of the recession cone of the closed
convex hull of $\varepsilon$-subdifferentials of scaled, unweighted, variable-tolerance, and
positive-part data functions under standard Lean axioms.

## Source correspondence

* Section 3, Theorem 6 (eqs. (25)–(26), `main.tex` L833–955):
  `theorem_p1_subset`, `theorem_p1_eq`, and `theorem_p1`.
* Section 3, Corollary 7 (eq. (29), `main.tex` L961–1005):
  `cp1Weight`, `cp1Weight_mem_Ioo_of_notMem` (repairing the L973 index-set typo
  $T_\varepsilon(x) \mapsto T \setminus T_\varepsilon(x)$), `cp1Weight_pos`, `cp1Weight_le_one`,
  `cp1Weight_bddBelow`, `corollary_cp1_subset`, and `corollary_cp1`.
* Section 3, Corollary 8 (eqs. (30)–(31), `main.tex` L1011–1031):
  `corollary_ccor_subset` and `corollary_ccor`.
* Section 3, Corollary 9 (`main.tex` L1036–1061):
  `corollary_lsc_index_bddBelow` and `corollary_lsc_index`.
* Section 3, Corollary 10 (`main.tex` L1068–1093):
  `corollary_lemconsum`.
* Section 3, Corollary 11 (eqs. (32)–(33), `main.tex` L1100–1229):
  `corollary_normalnew_posPart`, `corollary_normalnew_scaled`, and `corollary_normalnew`.
* Section 3, Remark 1 (`main.tex` L1231–1244):
  `remark_kh_zero_scale`, `remark_kh_pos_scale`, and `corollary_normalnew_scaled_simplified`.
-/

public section
noncomputable section

namespace Papers.arxiv_2012_04942
open Filter Set Topology VariationalAnalysis
open scoped Pointwise

/-! ### Internal Polar, Recession, and Set-Splitting Helpers -/

section InternalHelpers
private lemma nonpos_of_forall_pos_mul_le_const {a : ℝ} (C : ℝ)
    (h : ∀ α : ℝ, 0 < α → α * a ≤ C) : a ≤ 0 := by
  by_contra ha; push Not at ha
  set α : ℝ := (max C 0 + 1) / a
  have hle := h α (div_pos (by positivity) ha)
  rw [div_mul_cancel₀ _ ha.ne'] at hle; linarith [le_max_left C 0]

private lemma mem_effDom_of_mem_effDom_supFun {T X : Type*} {F : T → X → EReal} {x : X}
    (hx : x ∈ effDom (supFun F)) (t : T) : x ∈ effDom (F t) :=
  mem_effDom_iff.mpr (lt_of_le_of_lt (le_supFun F t x) (mem_effDom_iff.mp hx))

private lemma exists_lower_bound_toReal_of_iInf_gt_bot {T : Type*} [Nonempty T] {g : T → EReal}
    (hbot : ∀ t : T, g t ≠ ⊥) (htop : ∀ t : T, g t ≠ ⊤) (hbdd : ⊥ < ⨅ t : T, g t) :
    ∃ m : ℝ, ∀ t : T, m ≤ (g t).toReal := by
  let ⟨t₀⟩ := ‹Nonempty T›; set infVal : EReal := ⨅ t : T, g t
  have hinf_ne_bot : infVal ≠ ⊥ := ne_of_gt hbdd
  have hinf_ne_top : infVal ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (iInf_le g t₀) (lt_top_iff_ne_top.mpr (htop t₀)))
  refine ⟨infVal.toReal, fun t ↦ EReal.coe_le_coe_iff.mp ?_⟩
  rw [EReal.coe_toReal hinf_ne_top hinf_ne_bot, EReal.coe_toReal (htop t) (hbot t)]
  exact iInf_le g t

private lemma pointedConeHull_closure_negPolarPrimal_eq {X : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] (D : Set X) :
    ((PointedCone.hull ℝ (negPolarPrimal D)).closure : Set (WeakDual ℝ X)) =
      negPolarPrimal D := by
  rw [PointedCone.coe_closure]
  refine Subset.antisymm ?_ (PointedCone.subset_hull.trans subset_closure)
  rw [pointedConeHull_eq_Ici_smul (convex_negPolarPrimal D) (zero_mem_negPolarPrimal D)]
  refine closure_minimal ?_ (isClosed_negPolarPrimal D)
  rintro _ ⟨c, hc, yStar, hyStar, rfl⟩
  exact mem_negPolarPrimal_iff.mpr fun z hz ↦
    mul_nonpos_of_nonneg_of_nonpos hc (mem_negPolarPrimal_iff.mp hyStar z hz)

private lemma pointedConeHull_closure_recessionCone_dual_eq {X : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] {B : Set (WeakDual ℝ X)} (hB_ne : B.Nonempty)
    (hB_conv : Convex ℝ B) (hB_cl : IsClosed B) :
    ((PointedCone.hull ℝ (Set.recessionCone ℝ B : Set (WeakDual ℝ X))).closure :
        Set (WeakDual ℝ X)) =
      (Set.recessionCone ℝ B : Set (WeakDual ℝ X)) := by
  rw [recessionCone_dual_eq_negPolarPrimal_dom_supportFun hB_ne hB_conv hB_cl]
  exact pointedConeHull_closure_negPolarPrimal_eq _

private lemma recessionCone_mono_of_nonempty_convex_isClosed {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {A B : Set E} (hAB : A ⊆ B) (hA_ne : A.Nonempty) (hB_conv : Convex ℝ B)
    (hB_cl : IsClosed B) :
    (Set.recessionCone ℝ A : Set E) ⊆ (Set.recessionCone ℝ B : Set E) := by
  intro d hd; obtain ⟨x₀, hx₀⟩ := hA_ne
  exact (mem_recessionCone_iff_exists ⟨x₀, hAB hx₀⟩ hB_conv hB_cl).mpr
    ⟨x₀, hAB hx₀, fun t ht ↦ hAB (Set.mem_recessionCone.mp hd x₀ hx₀ t ht)⟩

private lemma iUnion_ite_eq_biUnion_union {T E : Type*} (S : Set T) (A B : T → Set E) :
    (⋃ t : T, (by classical exact if t ∈ S then A t else B t)) =
      (⋃ t ∈ S, A t) ∪ (⋃ t ∈ Set.univ \ S, B t) := by
  classical
  ext w; simp only [mem_iUnion, mem_union, Set.mem_sdiff, mem_univ, true_and]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, ?_⟩
  · by_cases hS : t ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hS h] at ht; exact Or.inl ⟨t, hS, ht⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS] at ht; exact Or.inr ⟨t, hS, ht⟩
  · rintro (⟨t, hS, ht⟩ | ⟨t, hS, ht⟩)
    · exact ⟨t, by rwa [ite_eq_left_iff.mpr fun h ↦ absurd hS h]⟩
    · exact ⟨t, by rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hS]⟩

private lemma closedHalfspace_eval_convex_isClosed {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] (v : X) (b : ℝ) :
    Convex ℝ {wStar : WeakDual ℝ X | wStar v ≤ b} ∧
      IsClosed {wStar : WeakDual ℝ X | wStar v ≤ b} := by
  have heq : {wStar : WeakDual ℝ X | wStar v ≤ b} = (weakDualPairing X v) ⁻¹' Set.Iic b := by
    ext wStar; simp [weakDualPairing_apply]
  exact ⟨heq ▸ (convex_Iic b).linear_preimage (weakDualPairing X v),
    isClosed_Iic.preimage (WeakDual.eval_continuous v)⟩

private lemma toReal_le_toReal_posPartFun_supFun {T X : Type*} [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t)) {y : X}
    (hy : y ∈ effDom (supFun F)) (t : T) :
    (F t y).toReal ≤ (posPartFun (supFun F) y).toReal ∧ 0 ≤ (posPartFun (supFun F) y).toReal := by
  have hy_t : y ∈ effDom (F t) := mem_effDom_of_mem_effDom_supFun hy t
  have hy_pos : y ∈ effDom (posPartFun (supFun F)) := by rwa [effDom_posPartFun]
  have hle_ereal : F t y ≤ posPartFun (supFun F) y :=
    (le_supFun F t y).trans (le_posPartFun (supFun F) y)
  have hpos_eq : posPartFun (supFun F) y = ((posPartFun (supFun F) y).toReal : EReal) :=
    (EReal.coe_toReal (mem_effDom_iff_ne_top.mp hy_pos) (posPartFun_ne_bot _ y)).symm
  rw [(hF t).apply_eq_coe_toReal hy_t, hpos_eq, EReal.coe_le_coe_iff] at hle_ereal
  have hnn_ereal : (0 : EReal) ≤ posPartFun (supFun F) y := posPartFun_nonneg (supFun F) y
  rw [hpos_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hnn_ereal
  exact ⟨hle_ereal, hnn_ereal⟩

private lemma normalCone_subset_recessionCone_of_effDom_eq {T X : Type*} [Nonempty T]
    [TopologicalSpace T] [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {F H : T → X → EReal} (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t))
    (hH : ∀ t : T, IsGammaZero (H t)) (hdom : ∀ t : T, effDom (H t) = effDom (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) {ε : ℝ} (hε : 0 < ε) :
    normalCone (effDom (supFun F)) x ⊆
      (Set.recessionCone ℝ (closedConvexHull ℝ (⋃ t : T, epsSubdiff (H t) ε x)) :
        Set (WeakDual ℝ X)) := by
  let ⟨t₀⟩ := ‹Nonempty T›
  set E : Set (WeakDual ℝ X) := ⋃ t : T, epsSubdiff (H t) ε x
  set C : Set (WeakDual ℝ X) := closedConvexHull ℝ E
  have hx_t₀ : x ∈ effDom (H t₀) := (hdom t₀).symm ▸ mem_effDom_of_mem_effDom_supFun hx t₀
  have hC_ne : C.Nonempty :=
    (((hH t₀).epsSubdiff_nonempty hx_t₀ hε).mono
      (subset_iUnion (fun t ↦ epsSubdiff (H t) ε x) t₀)).mono subset_closedConvexHull
  have hC_conv : Convex ℝ C := convex_closedConvexHull
  have hC_cl : IsClosed C := isClosed_closedConvexHull
  have hdom_sub : {z : X | supportFun (weakDualPairing X).flip C z < ⊤} ⊆
      Set.Ici (0 : ℝ) • (effDom (supFun F) - {x}) := by
    intro z hz; simp only [mem_ofPred_eq] at hz
    rw [supportFun_closedConvexHull_eq (weakDualPairing X).flip continuous_weakDualPairing_right,
      supportFun_iUnion] at hz
    rw [nonnegSmul_effDom_supFun_sub_eq_iInter_of_isGammaZero hSH hF hx, mem_iInter]; intro t
    have hx_Ht : x ∈ effDom (H t) := (hdom t).symm ▸ mem_effDom_of_mem_effDom_supFun hx t
    have hzt : z ∈ effDom (supportFun (weakDualPairing X).flip (epsSubdiff (H t) ε x)) :=
      mem_effDom_iff.mpr (lt_of_le_of_lt
        (le_iSup (fun s : T ↦ supportFun (weakDualPairing X).flip (epsSubdiff (H s) ε x) z) t) hz)
    rwa [effDom_supportFun_epsSubdiff (hH t) hx_Ht hε, hdom t] at hzt
  have hpolar : negPolarDual (Set.recessionCone ℝ C : Set (WeakDual ℝ X)) ⊆
      negPolarDual (normalCone (effDom (supFun F)) x) := by
    rw [negPolarDual_recessionCone_dual_eq_closure_dom_supportFun hC_ne hC_conv hC_cl,
      negPolarDual_normalCone_eq_closure_Ici_smul
        (IsGammaZero.supFun hF ⟨x, hx⟩).convex_effDom hx]
    exact closure_mono hdom_sub
  have hbip := negPolarPrimal_antitone hpolar
  rw [bipolar_dual, bipolar_dual,
    pointedConeHull_closure_recessionCone_dual_eq hC_ne hC_conv hC_cl] at hbip
  refine Subset.trans ?_ hbip
  rw [PointedCone.coe_closure]; exact PointedCone.subset_hull.trans subset_closure
end InternalHelpers

/-! ### 1. Weighted Representation of the Normal Cone -/

section WeightedNormalCone
/-- Inclusion of the recession cone of the closed convex hull of scaled approximate
subdifferentials $\partial_\varepsilon(\varepsilon_t f_t)(x)$ into
$\mathrm{N}_{\mathrm{dom}\,f}(x)$ when $0 < \varepsilon_t \le 1$ and
$\inf_{t \in T} (\varepsilon_t f_t)(x) > -\infty$. -/
theorem theorem_p1_subset {T X : Type*} [Nonempty T] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t)) {x : X} (hx : x ∈ effDom (supFun F))
    {ε_ : T → ℝ} (hε_pos : ∀ t : T, 0 < ε_ t) (hε_le : ∀ t : T, ε_ t ≤ 1)
    (hcb2 : ⊥ < ⨅ t : T, erealScale (ε_ t) (F t) x) {ε : ℝ} (hε : 0 < ε) :
    (Set.recessionCone ℝ
        (closedConvexHull ℝ (⋃ t : T, epsSubdiff (erealScale (ε_ t) (F t)) ε x)) :
      Set (WeakDual ℝ X)) ⊆ normalCone (effDom (supFun F)) x := by
  let ⟨t₀⟩ := ‹Nonempty T›
  set E : Set (WeakDual ℝ X) := ⋃ t : T, epsSubdiff (erealScale (ε_ t) (F t)) ε x
  have hx_sc : ∀ t : T, x ∈ effDom (erealScale (ε_ t) (F t)) := fun t ↦
    (effDom_erealScale (hε_pos t).le (F t)).symm ▸ mem_effDom_of_mem_effDom_supFun hx t
  obtain ⟨m, hm⟩ := exists_lower_bound_toReal_of_iInf_gt_bot
    (fun t ↦ erealScale_ne_bot (hε_pos t).le (hF t).ne_bot x)
    (fun t ↦ mem_effDom_iff_ne_top.mp (hx_sc t)) hcb2
  obtain ⟨xStar₀, hxStar₀_t₀⟩ :=
    ((hF t₀).erealScale_pos (hε_pos t₀)).epsSubdiff_nonempty (hx_sc t₀) hε
  have hxStar₀ : xStar₀ ∈ closedConvexHull ℝ E := subset_closedConvexHull
    (subset_iUnion (fun t ↦ epsSubdiff (erealScale (ε_ t) (F t)) ε x) t₀ hxStar₀_t₀)
  intro xStar hxStar; rw [mem_normalCone_iff]; refine ⟨hx, fun y hy ↦ ?_⟩
  obtain ⟨_, hpos_nn⟩ := toReal_le_toReal_posPartFun_supFun hF hy t₀
  set b : ℝ := (posPartFun (supFun F) y).toReal - m + ε
  have hE_sub : E ⊆ {wStar : WeakDual ℝ X | wStar (y - x) ≤ b} := by
    rintro wStar hwE; rcases mem_iUnion.mp hwE with ⟨t, hw_t⟩
    have hy_t := mem_effDom_of_mem_effDom_supFun hy t
    have hy_sc : y ∈ effDom (erealScale (ε_ t) (F t)) :=
      (effDom_erealScale (hε_pos t).le (F t)).symm ▸ hy_t
    have hsub := toReal_add_sub_le_toReal_of_mem_epsSubdiff hw_t hy_sc
    rw [erealScale_apply_of_mem_effDom (hε_pos t).le (hF t).ne_bot hy_t, EReal.toReal_coe] at hsub
    have hFt_le := (toReal_le_toReal_posPartFun_supFun hF hy t).1
    have hsc_le : ε_ t * (F t y).toReal ≤ (posPartFun (supFun F) y).toReal :=
      (mul_le_mul_of_nonneg_left hFt_le (hε_pos t).le).trans
        ((mul_le_mul_of_nonneg_right (hε_le t) hpos_nn).trans_eq (one_mul _))
    change wStar (y - x) ≤ (posPartFun (supFun F) y).toReal - m + ε; linarith [hm t]
  obtain ⟨hH_conv, hH_cl⟩ := closedHalfspace_eval_convex_isClosed (y - x) b
  have hC_sub := closedConvexHull_min hE_sub hH_conv hH_cl
  refine nonpos_of_forall_pos_mul_le_const (b - xStar₀ (y - x)) fun α hα ↦ ?_
  have hmem := hC_sub (Set.mem_recessionCone.mp hxStar xStar₀ hxStar₀ α hα.le)
  change xStar₀ (y - x) + α * xStar (y - x) ≤ b at hmem; linarith
/-- Representation of $\mathrm{N}_{\mathrm{dom}\,f}(x)$ as the recession cone of the closed convex
hull of $\bigcup_{t \in T} \partial_\varepsilon(\varepsilon_t f_t)(x)$ for a compact
upper-semicontinuous $\Gamma_0(X)$ family when $0 < \varepsilon_t \le 1$ and
$\inf_{t \in T} (\varepsilon_t f_t)(x) > -\infty$. -/
theorem theorem_p1_eq {T X : Type*} [Nonempty T] [TopologicalSpace T] [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] {F : T → X → EReal} (hSH : IsCompactUscFamily F)
    (hF : ∀ t : T, IsGammaZero (F t)) {x : X} (hx : x ∈ effDom (supFun F)) {ε_ : T → ℝ}
    (hε_pos : ∀ t : T, 0 < ε_ t) (hε_le : ∀ t : T, ε_ t ≤ 1)
    (hcb2 : ⊥ < ⨅ t : T, erealScale (ε_ t) (F t) x) {ε : ℝ} (hε : 0 < ε) :
    normalCone (effDom (supFun F)) x =
      (Set.recessionCone ℝ
          (closedConvexHull ℝ (⋃ t : T, epsSubdiff (erealScale (ε_ t) (F t)) ε x)) :
        Set (WeakDual ℝ X)) :=
  Subset.antisymm
    (normalCone_subset_recessionCone_of_effDom_eq hSH hF
      (fun t ↦ (hF t).erealScale_pos (hε_pos t))
      (fun t ↦ effDom_erealScale (hε_pos t).le (F t)) hx hε)
    (theorem_p1_subset hF hx hε_pos hε_le hcb2 hε)
/-- Combined recession-cone inclusion and compact upper-semicontinuous equality for the normal
cone to the effective domain of a supremum function under bounded scaled evaluations at $x$. -/
theorem theorem_p1 {T X : Type*} [Nonempty T] [TopologicalSpace T] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t)) {x : X} (hx : x ∈ effDom (supFun F))
    {ε_ : T → ℝ} (hε_pos : ∀ t : T, 0 < ε_ t) (hε_le : ∀ t : T, ε_ t ≤ 1)
    (hcb2 : ⊥ < ⨅ t : T, erealScale (ε_ t) (F t) x) {ε : ℝ} (hε : 0 < ε) :
    ((Set.recessionCone ℝ
          (closedConvexHull ℝ (⋃ t : T, epsSubdiff (erealScale (ε_ t) (F t)) ε x)) :
        Set (WeakDual ℝ X)) ⊆ normalCone (effDom (supFun F)) x) ∧
      (IsCompactUscFamily F →
        normalCone (effDom (supFun F)) x =
          (Set.recessionCone ℝ
              (closedConvexHull ℝ (⋃ t : T, epsSubdiff (erealScale (ε_ t) (F t)) ε x)) :
            Set (WeakDual ℝ X))) :=
  ⟨theorem_p1_subset hF hx hε_pos hε_le hcb2 hε,
    fun hSH ↦ theorem_p1_eq hSH hF hx hε_pos hε_le hcb2 hε⟩
end WeightedNormalCone

/-! ### 2. Explicit Active/Inactive Weighting Formula -/

section ExplicitWeights
/-- Explicit index-dependent scaling weight equal to $1$ on the $\varepsilon$-active set
$T_\varepsilon(x)$ and $-\varepsilon / (2 f_t(x) - 2 f(x) + \varepsilon)$ outside
$T_\varepsilon(x)$. -/
def cp1Weight {T X : Type*} (F : T → X → EReal) (ε : ℝ) (x : X) (t : T) : ℝ := by
  classical
  exact if t ∈ epsActiveSet F ε x then 1
    else -ε / (2 * (F t x).toReal - 2 * (supFun F x).toReal + ε)
/-- Unapplied unfolding equation for `cp1Weight`. -/
theorem cp1Weight_def {T X : Type*} (F : T → X → EReal) (ε : ℝ) (x : X) :
    cp1Weight F ε x = fun t ↦ by
      classical
      exact if t ∈ epsActiveSet F ε x then 1
        else -ε / (2 * (F t x).toReal - 2 * (supFun F x).toReal + ε) := by rfl
/-- Pointwise evaluation formula for `cp1Weight`. -/
@[simp, grind =] theorem cp1Weight_apply {T X : Type*} (F : T → X → EReal) (ε : ℝ) (x : X)
    (t : T) : cp1Weight F ε x t = (by
      classical
      exact if t ∈ epsActiveSet F ε x then 1
        else -ε / (2 * (F t x).toReal - 2 * (supFun F x).toReal + ε)) := by rfl
/-- On the $\varepsilon$-active set $T_\varepsilon(x)$, the weight `cp1Weight` equals $1$. -/
theorem cp1Weight_of_mem {T X : Type*} {F : T → X → EReal} {ε : ℝ} {x : X} {t : T}
    (ht : t ∈ epsActiveSet F ε x) : cp1Weight F ε x t = 1 := by
  classical rw [cp1Weight_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
/-- Outside the $\varepsilon$-active set $T_\varepsilon(x)$, `cp1Weight` is given by
$-\varepsilon / (2 f_t(x) - 2 f(x) + \varepsilon)$. -/
theorem cp1Weight_of_notMem {T X : Type*} {F : T → X → EReal} {ε : ℝ} {x : X} {t : T}
    (ht : t ∉ epsActiveSet F ε x) :
    cp1Weight F ε x t = -ε / (2 * (F t x).toReal - 2 * (supFun F x).toReal + ε) := by
  classical rw [cp1Weight_apply, ite_eq_right_iff.mpr fun h ↦ absurd h ht]

/-- Strict bounds $0 < \varepsilon_t < 1$ for `cp1Weight` on the inactive index set
$T \setminus T_\varepsilon(x)$ when $x \in \mathrm{dom}\,f$ and $\varepsilon > 0$. -/
theorem cp1Weight_mem_Ioo_of_notMem {T X : Type*} [Nonempty T] [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t)) {x : X}
    (hx : x ∈ effDom (supFun F)) {ε : ℝ} (hε : 0 < ε) {t : T} (ht : t ∉ epsActiveSet F ε x) :
    0 < cp1Weight F ε x t ∧ cp1Weight F ε x t < 1 := by
  have hlt : (F t x).toReal < (supFun F x).toReal - ε := by
    by_contra hge; push Not at hge
    exact ht ((mem_epsActiveSet_iff_toReal hx (fun s ↦ (hF s).ne_bot x)).mpr hge)
  set u : ℝ := (supFun F x).toReal - (F t x).toReal
  have hu : ε < u := by dsimp [u]; linarith
  have hden : 0 < 2 * u - ε := by linarith
  have hw_eq : cp1Weight F ε x t = ε / (2 * u - ε) := by
    rw [cp1Weight_of_notMem ht]
    have hneg : 2 * (F t x).toReal - 2 * (supFun F x).toReal + ε = -(2 * u - ε) := by
      dsimp [u]; ring
    rw [hneg, neg_div_neg_eq]
  rw [hw_eq]; exact ⟨div_pos hε hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Strict positivity $0 < \varepsilon_t$ of `cp1Weight` across all indices $t \in T$. -/
theorem cp1Weight_pos {T X : Type*} [Nonempty T] [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t)) {x : X}
    (hx : x ∈ effDom (supFun F)) {ε : ℝ} (hε : 0 < ε) (t : T) :
    0 < cp1Weight F ε x t := by
  by_cases ht : t ∈ epsActiveSet F ε x
  · rw [cp1Weight_of_mem ht]; exact zero_lt_one
  · exact (cp1Weight_mem_Ioo_of_notMem hF hx hε ht).1

/-- Upper bound $\varepsilon_t \le 1$ for `cp1Weight` across all indices $t \in T$. -/
theorem cp1Weight_le_one {T X : Type*} [Nonempty T] [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t)) {x : X}
    (hx : x ∈ effDom (supFun F)) {ε : ℝ} (hε : 0 < ε) (t : T) :
    cp1Weight F ε x t ≤ 1 := by
  by_cases ht : t ∈ epsActiveSet F ε x
  · rw [cp1Weight_of_mem ht]
  · exact (cp1Weight_mem_Ioo_of_notMem hF hx hε ht).2.le

/-- Uniform lower bound $\inf_{t \in T} (\varepsilon_t f_t)(x) > -\infty$ for `cp1Weight` at any
$x \in \mathrm{dom}\,f$ and $\varepsilon > 0$. -/
theorem cp1Weight_bddBelow {T X : Type*} [Nonempty T] [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t)) {x : X}
    (hx : x ∈ effDom (supFun F)) {ε : ℝ} (hε : 0 < ε) :
    ⊥ < ⨅ t : T, erealScale (cp1Weight F ε x t) (F t) x := by
  set b : ℝ := (supFun F x).toReal
  refine lt_of_lt_of_le (EReal.bot_lt_coe (-|b| - ε)) (le_iInf fun t ↦ ?_)
  have hx_t : x ∈ effDom (F t) := mem_effDom_of_mem_effDom_supFun hx t
  have hw_pos := cp1Weight_pos hF hx hε t
  rw [erealScale_apply_of_mem_effDom hw_pos.le (hF t).ne_bot hx_t, EReal.coe_le_coe_iff]
  by_cases ht : t ∈ epsActiveSet F ε x
  · rw [cp1Weight_of_mem ht, one_mul]
    have hge := (mem_epsActiveSet_iff_toReal hx (fun s ↦ (hF s).ne_bot x)).mp ht
    linarith [neg_abs_le b]
  · obtain ⟨_, hw_lt⟩ := cp1Weight_mem_Ioo_of_notMem hF hx hε ht
    have hlt : (F t x).toReal < b - ε := by
      by_contra hge; push Not at hge
      exact ht ((mem_epsActiveSet_iff_toReal hx (fun s ↦ (hF s).ne_bot x)).mpr hge)
    set u : ℝ := b - (F t x).toReal
    have hu : ε < u := by dsimp [u]; linarith
    have hden : 0 < 2 * u - ε := by linarith
    have hw_eq : cp1Weight F ε x t = ε / (2 * u - ε) := by
      rw [cp1Weight_of_notMem ht]
      have hneg : 2 * (F t x).toReal - 2 * b + ε = -(2 * u - ε) := by dsimp [u]; ring
      rw [hneg, neg_div_neg_eq]
    have hwu : cp1Weight F ε x t * u ≤ ε := by
      rw [hw_eq, div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith
    have hwb : -|b| ≤ cp1Weight F ε x t * b := neg_le_of_abs_le (by
      rw [abs_mul, abs_of_pos hw_pos]; exact mul_le_of_le_one_left (abs_nonneg b) hw_lt.le)
    have hdecomp : cp1Weight F ε x t * (F t x).toReal =
        cp1Weight F ε x t * b - cp1Weight F ε x t * u := by dsimp [u]; ring
    linarith

private lemma iUnion_epsSubdiff_cp1Weight_eq {T X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] (F : T → X → EReal) (ε : ℝ) (x : X) :
    (⋃ t : T, epsSubdiff (erealScale (cp1Weight F ε x t) (F t)) ε x) =
      (⋃ t ∈ epsActiveSet F ε x, epsSubdiff (F t) ε x) ∪
        (⋃ t ∈ Set.univ \ epsActiveSet F ε x,
          epsSubdiff (erealScale (cp1Weight F ε x t) (F t)) ε x) := by
  rw [← iUnion_ite_eq_biUnion_union (epsActiveSet F ε x)]; refine iUnion_congr fun t ↦ ?_
  classical
  by_cases ht : t ∈ epsActiveSet F ε x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, cp1Weight_of_mem ht, erealScale_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]

/-- Unconditional inclusion into $\mathrm{N}_{\mathrm{dom}\,f}(x)$ for the active/inactive
weighting `cp1Weight` without compact upper-semicontinuity of the index family. -/
theorem corollary_cp1_subset {T X : Type*} [Nonempty T] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t)) {x : X} (hx : x ∈ effDom (supFun F))
    {ε : ℝ} (hε : 0 < ε) :
    (Set.recessionCone ℝ
        (closedConvexHull ℝ
          ((⋃ t ∈ epsActiveSet F ε x, epsSubdiff (F t) ε x) ∪
            (⋃ t ∈ Set.univ \ epsActiveSet F ε x,
              epsSubdiff (erealScale (cp1Weight F ε x t) (F t)) ε x))) :
      Set (WeakDual ℝ X)) ⊆ normalCone (effDom (supFun F)) x := by
  rw [← iUnion_epsSubdiff_cp1Weight_eq]
  exact theorem_p1_subset hF hx (cp1Weight_pos hF hx hε) (cp1Weight_le_one hF hx hε)
    (cp1Weight_bddBelow hF hx hε) hε

/-- Normal-cone representation splitting $T$ into the $\varepsilon$-active set $T_\varepsilon(x)$
with unweighted $\partial_\varepsilon f_t(x)$ and its complement with `cp1Weight`-scaled
approximate subdifferentials. -/
theorem corollary_cp1 {T X : Type*} [Nonempty T] [TopologicalSpace T] [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] {F : T → X → EReal} (hSH : IsCompactUscFamily F)
    (hF : ∀ t : T, IsGammaZero (F t)) {x : X} (hx : x ∈ effDom (supFun F)) {ε : ℝ} (hε : 0 < ε) :
    normalCone (effDom (supFun F)) x =
      (Set.recessionCone ℝ
          (closedConvexHull ℝ
            ((⋃ t ∈ epsActiveSet F ε x, epsSubdiff (F t) ε x) ∪
              (⋃ t ∈ Set.univ \ epsActiveSet F ε x,
                epsSubdiff (erealScale (cp1Weight F ε x t) (F t)) ε x))) :
        Set (WeakDual ℝ X)) := by
  rw [← iUnion_epsSubdiff_cp1Weight_eq]
  exact theorem_p1_eq hSH hF hx (cp1Weight_pos hF hx hε) (cp1Weight_le_one hF hx hε)
    (cp1Weight_bddBelow hF hx hε) hε
end ExplicitWeights

/-! ### 3. Unweighted Lower-Bounded and Indexwise LSC Representations -/

section UnweightedNormalCone
/-- Inclusion of the recession cone of the closed convex hull of unweighted
$\partial_\varepsilon f_t(x)$ into $\mathrm{N}_{\mathrm{dom}\,f}(x)$ when
$\inf_{t \in T} f_t(x) > -\infty$. -/
theorem corollary_ccor_subset {T X : Type*} [Nonempty T] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t)) {x : X} (hx : x ∈ effDom (supFun F))
    (hcb : ⊥ < ⨅ t : T, F t x) {ε : ℝ} (hε : 0 < ε) :
    (Set.recessionCone ℝ (closedConvexHull ℝ (⋃ t : T, epsSubdiff (F t) ε x)) :
      Set (WeakDual ℝ X)) ⊆ normalCone (effDom (supFun F)) x := by
  simpa only [erealScale_one] using theorem_p1_subset hF hx (ε_ := fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) (by simpa only [erealScale_one] using hcb) hε

/-- Unweighted representation of $\mathrm{N}_{\mathrm{dom}\,f}(x)$ as the recession cone of the
closed convex hull of $\bigcup_{t \in T} \partial_\varepsilon f_t(x)$ for a compact
upper-semicontinuous $\Gamma_0(X)$ family with $\inf_{t \in T} f_t(x) > -\infty$. -/
theorem corollary_ccor {T X : Type*} [Nonempty T] [TopologicalSpace T] [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] {F : T → X → EReal} (hSH : IsCompactUscFamily F)
    (hF : ∀ t : T, IsGammaZero (F t)) {x : X} (hx : x ∈ effDom (supFun F))
    (hcb : ⊥ < ⨅ t : T, F t x) {ε : ℝ} (hε : 0 < ε) :
    normalCone (effDom (supFun F)) x =
      (Set.recessionCone ℝ (closedConvexHull ℝ (⋃ t : T, epsSubdiff (F t) ε x)) :
        Set (WeakDual ℝ X)) := by
  simpa only [erealScale_one] using theorem_p1_eq hSH hF hx (ε_ := fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) (by simpa only [erealScale_one] using hcb) hε

/-- Lower boundedness $\inf_{t \in T} f_t(x) > -\infty$ when $T$ is compact and the index
evaluation $t \mapsto f_t(x)$ is lower semicontinuous at $x \in \mathrm{dom}\,f$. -/
theorem corollary_lsc_index_bddBelow {T X : Type*} [Nonempty T] [TopologicalSpace T]
    [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X] {F : T → X → EReal}
    (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t)) {x : X}
    (hx : x ∈ effDom (supFun F)) (hlsc : LowerSemicontinuous (fun t : T ↦ F t x)) :
    ⊥ < ⨅ t : T, F t x := by
  classical
  have := hSH.compactSpace; let ⟨t₀⟩ := ‹Nonempty T›
  let m : T → ℝ := fun t ↦ (F t x).toReal - 1
  have hm_lt : ∀ t : T, (m t : EReal) < F t x := fun t ↦ by
    rw [(hF t).apply_eq_coe_toReal (mem_effDom_of_mem_effDom_supFun hx t), EReal.coe_lt_coe_iff]
    dsimp [m]; linarith
  rcases isCompact_univ.elim_finite_subcover (fun t ↦ {s : T | (m t : EReal) < F s x})
      (fun t ↦ hlsc.isOpen_preimage (m t : EReal))
      (fun t _ ↦ mem_iUnion.mpr ⟨t, hm_lt t⟩) with ⟨S, hS⟩
  refine lt_of_lt_of_le (EReal.bot_lt_coe (S.fold min (m t₀) m)) (le_iInf fun s ↦ ?_)
  rcases mem_iUnion₂.mp (hS (mem_univ s)) with ⟨i, hiS, hmi_lt⟩
  have hfold_le : S.fold min (m t₀) m ≤ m i :=
    (Finset.fold_min_le (m i)).mpr (Or.inr ⟨i, hiS, le_rfl⟩)
  exact (EReal.coe_le_coe_iff.mpr hfold_le).trans hmi_lt.le
/-- Unweighted representation of $\mathrm{N}_{\mathrm{dom}\,f}(x)$ when the family satisfies
`IsCompactUscFamily` and $t \mapsto f_t(x)$ is lower semicontinuous. -/
theorem corollary_lsc_index {T X : Type*} [Nonempty T] [TopologicalSpace T] [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] {F : T → X → EReal} (hSH : IsCompactUscFamily F)
    (hF : ∀ t : T, IsGammaZero (F t)) {x : X} (hx : x ∈ effDom (supFun F))
    (hlsc : LowerSemicontinuous (fun t : T ↦ F t x)) {ε : ℝ} (hε : 0 < ε) :
    normalCone (effDom (supFun F)) x =
      (Set.recessionCone ℝ (closedConvexHull ℝ (⋃ t : T, epsSubdiff (F t) ε x)) :
        Set (WeakDual ℝ X)) :=
  corollary_ccor hSH hF hx (corollary_lsc_index_bddBelow hSH hF hx hlsc) hε
end UnweightedNormalCone

/-! ### 4. Variable Tolerance Parameters -/

section VariableTolerance
/-- Normal-cone representation with index-dependent tolerances $\delta_t$ satisfying
$0 < \inf_{t \in T} \delta_t \le \sup_{t \in T} \delta_t < +\infty$. -/
theorem corollary_lemconsum {T X : Type*} [Nonempty T] [TopologicalSpace T] [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] {F : T → X → EReal} (hSH : IsCompactUscFamily F)
    (hF : ∀ t : T, IsGammaZero (F t)) {x : X} (hx : x ∈ effDom (supFun F)) {ε_ : T → ℝ}
    (hε_pos : ∀ t : T, 0 < ε_ t) (hε_le : ∀ t : T, ε_ t ≤ 1)
    (hcb2 : ⊥ < ⨅ t : T, erealScale (ε_ t) (F t) x) {δ : T → ℝ}
    (hδ_inf : (0 : EReal) < ⨅ t : T, (δ t : EReal))
    (hδ_sup : (⨆ t : T, (δ t : EReal)) < ⊤) :
    normalCone (effDom (supFun F)) x =
      (Set.recessionCone ℝ
          (closedConvexHull ℝ (⋃ t : T, epsSubdiff (erealScale (ε_ t) (F t)) (δ t) x)) :
        Set (WeakDual ℝ X)) := by
  let ⟨t₀⟩ := ‹Nonempty T›
  set infE : EReal := ⨅ t : T, (δ t : EReal); set supE : EReal := ⨆ t : T, (δ t : EReal)
  have hinf_ne_bot : infE ≠ ⊥ := ne_of_gt (lt_trans EReal.bot_lt_zero hδ_inf)
  have hinf_ne_top : infE ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (iInf_le (fun t : T ↦ (δ t : EReal)) t₀) (EReal.coe_lt_top (δ t₀)))
  have hsup_ne_bot : supE ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe (δ t₀)) (le_iSup (fun t : T ↦ (δ t : EReal)) t₀))
  set δBar : ℝ := infE.toReal; set δHat : ℝ := supE.toReal
  have hδBar_coe : (δBar : EReal) = infE := EReal.coe_toReal hinf_ne_top hinf_ne_bot
  have hδHat_coe : (δHat : EReal) = supE := EReal.coe_toReal (ne_of_lt hδ_sup) hsup_ne_bot
  have hδBar_pos : 0 < δBar := EReal.coe_pos.mp (hδBar_coe.symm ▸ hδ_inf)
  have hδ_ge : ∀ t : T, δBar ≤ δ t := fun t ↦
    EReal.coe_le_coe_iff.mp (hδBar_coe ▸ iInf_le (fun s : T ↦ (δ s : EReal)) t)
  have hδ_le : ∀ t : T, δ t ≤ δHat := fun t ↦
    EReal.coe_le_coe_iff.mp (hδHat_coe ▸ le_iSup (fun s : T ↦ (δ s : EReal)) t)
  have hδHat_pos : 0 < δHat := lt_of_lt_of_le hδBar_pos ((hδ_ge t₀).trans (hδ_le t₀))
  set CBar := closedConvexHull ℝ (⋃ t : T, epsSubdiff (erealScale (ε_ t) (F t)) δBar x)
  set CMid := closedConvexHull ℝ (⋃ t : T, epsSubdiff (erealScale (ε_ t) (F t)) (δ t) x)
  set CHat := closedConvexHull ℝ (⋃ t : T, epsSubdiff (erealScale (ε_ t) (F t)) δHat x)
  have hsub₁ : CBar ⊆ CMid :=
    (closedConvexHull ℝ).monotone (iUnion_mono fun t ↦ epsSubdiff_mono (hδ_ge t))
  have hsub₂ : CMid ⊆ CHat :=
    (closedConvexHull ℝ).monotone (iUnion_mono fun t ↦ epsSubdiff_mono (hδ_le t))
  have hx_t₀ : x ∈ effDom (erealScale (ε_ t₀) (F t₀)) :=
    (effDom_erealScale (hε_pos t₀).le (F t₀)).symm ▸ mem_effDom_of_mem_effDom_supFun hx t₀
  have hCBar_ne : CBar.Nonempty :=
    (((hF t₀).erealScale_pos (hε_pos t₀)).epsSubdiff_nonempty hx_t₀ hδBar_pos |>.mono
      (subset_iUnion (fun t ↦ epsSubdiff (erealScale (ε_ t) (F t)) δBar x) t₀)).mono
        subset_closedConvexHull
  have hrec₁ := recessionCone_mono_of_nonempty_convex_isClosed hsub₁ hCBar_ne
    convex_closedConvexHull isClosed_closedConvexHull
  have hrec₂ := recessionCone_mono_of_nonempty_convex_isClosed hsub₂ (hCBar_ne.mono hsub₁)
    convex_closedConvexHull isClosed_closedConvexHull
  exact Subset.antisymm
    (theorem_p1_eq hSH hF hx hε_pos hε_le hcb2 hδBar_pos ▸ hrec₁)
    (theorem_p1_eq hSH hF hx hε_pos hε_le hcb2 hδHat_pos ▸ hrec₂)
end VariableTolerance

/-! ### 5. Positive-Part and Scaled Representations -/

section PositivePartNormalCone
private lemma normalCone_eq_recessionCone_posPart_split {T X : Type*} [Nonempty T]
    [TopologicalSpace T] [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {F : T → X → EReal} (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) {ε : ℝ} (hε : 0 < ε) (S : Set T)
    (hS_bdd : ∃ m : ℝ, ∀ t ∈ S, (m : EReal) ≤ F t x) :
    normalCone (effDom (supFun F)) x =
      (Set.recessionCone ℝ
          (closedConvexHull ℝ
            ((⋃ t ∈ S, epsSubdiff (F t) ε x) ∪
              (⋃ t ∈ Set.univ \ S, epsSubdiff (posPartFun (F t)) ε x))) :
        Set (WeakDual ℝ X)) := by
  classical
  let G : T → X → EReal := fun t ↦ if t ∈ S then F t else posPartFun (F t)
  have hG_gamma : ∀ t : T, IsGammaZero (G t) := fun t ↦ by
    dsimp [G]; split_ifs; · exact hF t
    · exact (hF t).posPartFun
  have hG_dom : ∀ t : T, effDom (G t) = effDom (F t) := fun t ↦ by
    dsimp [G]; split_ifs; · rfl
    · exact effDom_posPartFun (F t)
  have hsup_dom : effDom (supFun G) = effDom (supFun F) := by
    ext y; rw [mem_effDom_iff, mem_effDom_iff, supFun_apply, supFun_apply]
    refine ⟨fun hy ↦ lt_of_le_of_lt (iSup_mono fun t ↦ ?_) hy, fun hy ↦ ?_⟩
    · dsimp [G]; split_ifs; · exact le_rfl
      · exact le_posPartFun (F t) y
    · have hy_pos : posPartFun (supFun F) y < ⊤ := by
        rw [← mem_effDom_iff, effDom_posPartFun, mem_effDom_iff, supFun_apply]; exact hy
      refine lt_of_le_of_lt (iSup_le fun t ↦ ?_) hy_pos
      dsimp [G]; split_ifs
      · exact (le_supFun F t y).trans (le_posPartFun (supFun F) y)
      · rw [posPartFun_apply, posPartFun_apply]; exact max_le_max (le_supFun F t y) le_rfl
  obtain ⟨m, hm⟩ := hS_bdd
  have hG_bdd : ⊥ < ⨅ t : T, erealScale (1 : ℝ) (G t) x := by
    refine lt_of_lt_of_le (EReal.bot_lt_coe (min m 0)) (le_iInf fun t ↦ ?_)
    rw [erealScale_one]; dsimp [G]; split_ifs with ht
    · exact (EReal.coe_le_coe_iff.mpr (min_le_left m 0)).trans (hm t ht)
    · exact (EReal.coe_le_coe_iff.mpr (min_le_right m 0)).trans (posPartFun_nonneg (F t) x)
  have hunion : (⋃ t : T, epsSubdiff (G t) ε x) =
      (⋃ t ∈ S, epsSubdiff (F t) ε x) ∪
        (⋃ t ∈ Set.univ \ S, epsSubdiff (posPartFun (F t)) ε x) := by
    rw [← iUnion_ite_eq_biUnion_union S]; refine iUnion_congr fun t ↦ ?_
    dsimp [G]; split_ifs <;> rfl
  rw [← hunion]
  refine Subset.antisymm
    (normalCone_subset_recessionCone_of_effDom_eq hSH hF hG_gamma hG_dom hx hε) ?_
  have hsub := theorem_p1_subset hG_gamma (hsup_dom.symm ▸ hx) (ε_ := fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hG_bdd hε
  simpa only [erealScale_one, hsup_dom] using hsub

/-- Representation of $\mathrm{N}_{\mathrm{dom}\,f}(x)$ replacing inactive functions by their
positive parts $f_t^+$ on $T \setminus T_\varepsilon(x)$. -/
theorem corollary_normalnew_posPart {T X : Type*} [Nonempty T] [TopologicalSpace T]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] {F : T → X → EReal}
    (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t)) {x : X}
    (hx : x ∈ effDom (supFun F)) {ε : ℝ} (hε : 0 < ε) :
    normalCone (effDom (supFun F)) x =
      (Set.recessionCone ℝ
          (closedConvexHull ℝ
            ((⋃ t ∈ epsActiveSet F ε x, epsSubdiff (F t) ε x) ∪
              (⋃ t ∈ Set.univ \ epsActiveSet F ε x, epsSubdiff (posPartFun (F t)) ε x))) :
        Set (WeakDual ℝ X)) := by
  refine normalCone_eq_recessionCone_posPart_split hSH hF hx hε (epsActiveSet F ε x)
    ⟨(supFun F x).toReal - ε, fun t ht ↦ ?_⟩
  have hsup_eq : supFun F x = ((supFun F x).toReal : EReal) :=
    (EReal.coe_toReal (mem_effDom_iff_ne_top.mp hx)
      (supFun_ne_bot (fun s ↦ (hF s).ne_bot x))).symm
  have hmem := mem_epsActiveSet_iff.mp ht
  rwa [hsup_eq, ← EReal.coe_sub] at hmem

/-- Representation of $\mathrm{N}_{\mathrm{dom}\,f}(x)$ splitting on $T_\varepsilon^+(x)$ and
expanding $\partial_\varepsilon f_t^+(x)$ over $\lambda \in [0, 1]$ on
$T \setminus T_\varepsilon^+(x)$. -/
theorem corollary_normalnew_scaled {T X : Type*} [Nonempty T] [TopologicalSpace T]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] {F : T → X → EReal}
    (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t)) {x : X}
    (hx : x ∈ effDom (supFun F)) {ε : ℝ} (hε : 0 < ε) :
    normalCone (effDom (supFun F)) x =
      (Set.recessionCone ℝ
          (closedConvexHull ℝ
            ((⋃ t ∈ posEpsActiveSet F ε x, epsSubdiff (F t) ε x) ∪
              (⋃ t ∈ Set.univ \ posEpsActiveSet F ε x,
                ⋃ lam ∈ Set.Icc (0 : ℝ) 1,
                  epsSubdiff (erealScale lam (F t)) (ε + lam * (F t x).toReal) x))) :
        Set (WeakDual ℝ X)) := by
  have hsplit : normalCone (effDom (supFun F)) x =
      (Set.recessionCone ℝ
          (closedConvexHull ℝ
            ((⋃ t ∈ posEpsActiveSet F ε x, epsSubdiff (F t) ε x) ∪
              (⋃ t ∈ Set.univ \ posEpsActiveSet F ε x, epsSubdiff (posPartFun (F t)) ε x))) :
        Set (WeakDual ℝ X)) := by
    refine normalCone_eq_recessionCone_posPart_split hSH hF hx hε (posEpsActiveSet F ε x)
      ⟨min ((supFun F x).toReal - ε) 0, fun t ht ↦ ?_⟩
    rcases mem_posEpsActiveSet_iff.mp ht with ht_act | ht_nn
    · have hsup_eq : supFun F x = ((supFun F x).toReal : EReal) :=
        (EReal.coe_toReal (mem_effDom_iff_ne_top.mp hx)
          (supFun_ne_bot (fun s ↦ (hF s).ne_bot x))).symm
      have hmem := mem_epsActiveSet_iff.mp ht_act
      rw [hsup_eq, ← EReal.coe_sub] at hmem
      exact (EReal.coe_le_coe_iff.mpr (min_le_left _ 0)).trans hmem
    · exact (EReal.coe_le_coe_iff.mpr (min_le_right _ 0)).trans ht_nn
  have hbiUnion_eq :
      (⋃ t ∈ Set.univ \ posEpsActiveSet F ε x, epsSubdiff (posPartFun (F t)) ε x) =
        ⋃ t ∈ Set.univ \ posEpsActiveSet F ε x, ⋃ lam ∈ Set.Icc (0 : ℝ) 1,
          epsSubdiff (erealScale lam (F t)) (ε + lam * (F t x).toReal) x := by
    refine iUnion₂_congr fun t ht ↦ ?_
    have hFt_nonpos : F t x ≤ 0 :=
      le_of_not_ge fun hge ↦ ht.2 (mem_posEpsActiveSet_iff.mpr (Or.inr hge))
    exact epsSubdiff_posPartFun_eq_biUnion_of_nonpos (hF t)
      (mem_effDom_of_mem_effDom_supFun hx t) hFt_nonpos ε
  rw [hsplit, hbiUnion_eq]

/-- Combined positive-part and $[0, 1]$-scaled representations of
$\mathrm{N}_{\mathrm{dom}\,f}(x)$ under `IsCompactUscFamily`. -/
theorem corollary_normalnew {T X : Type*} [Nonempty T] [TopologicalSpace T] [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] {F : T → X → EReal} (hSH : IsCompactUscFamily F)
    (hF : ∀ t : T, IsGammaZero (F t)) {x : X} (hx : x ∈ effDom (supFun F)) {ε : ℝ} (hε : 0 < ε) :
    normalCone (effDom (supFun F)) x =
        (Set.recessionCone ℝ
            (closedConvexHull ℝ
              ((⋃ t ∈ epsActiveSet F ε x, epsSubdiff (F t) ε x) ∪
                (⋃ t ∈ Set.univ \ epsActiveSet F ε x, epsSubdiff (posPartFun (F t)) ε x))) :
          Set (WeakDual ℝ X)) ∧
      normalCone (effDom (supFun F)) x =
        (Set.recessionCone ℝ
            (closedConvexHull ℝ
              ((⋃ t ∈ posEpsActiveSet F ε x, epsSubdiff (F t) ε x) ∪
                (⋃ t ∈ Set.univ \ posEpsActiveSet F ε x,
                  ⋃ lam ∈ Set.Icc (0 : ℝ) 1,
                    epsSubdiff (erealScale lam (F t)) (ε + lam * (F t x).toReal) x))) :
          Set (WeakDual ℝ X)) :=
  ⟨corollary_normalnew_posPart hSH hF hx hε, corollary_normalnew_scaled hSH hF hx hε⟩

/-- Zero-weight identity equating $\partial_\varepsilon(0 f_t)(x)$ with the approximate normal set
$\mathrm{N}_{\mathrm{dom}\,f_t}^\varepsilon(x)$. -/
theorem remark_kh_zero_scale {T X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (F : T → X → EReal) (ε : ℝ) (x : X) (t : T) :
    epsSubdiff (erealScale 0 (F t)) ε x = epsNormalSet (effDom (F t)) ε x :=
  epsSubdiff_erealScale_zero (F t) ε x

/-- Positive-weight homogeneity $\partial_{\varepsilon + \lambda f_t(x)}(\lambda f_t)(x) =
\lambda\,\partial_{\lambda^{-1}\varepsilon + f_t(x)} f_t(x)$ for $0 < \lambda \le 1$. -/
theorem remark_kh_pos_scale {T X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (F : T → X → EReal) (ε : ℝ) (x : X) (t : T) {lam : ℝ} (hlam : lam ∈ Set.Ioc (0 : ℝ) 1) :
    epsSubdiff (erealScale lam (F t)) (ε + lam * (F t x).toReal) x =
      lam • epsSubdiff (F t) (lam⁻¹ * ε + (F t x).toReal) x :=
  epsSubdiff_erealScale_add_mul_pos hlam.1 (F t) ε (F t x).toReal x

/-- Simplified scaled representation of $\mathrm{N}_{\mathrm{dom}\,f}(x)$ separating $\lambda = 0$
into $\mathrm{N}_{\mathrm{dom}\,f_t}^\varepsilon(x)$ and $\lambda \in (0, 1]$ into
$\lambda\,\partial_{\lambda^{-1}\varepsilon + f_t(x)} f_t(x)$. -/
theorem corollary_normalnew_scaled_simplified {T X : Type*} [Nonempty T] [TopologicalSpace T]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] {F : T → X → EReal}
    (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t)) {x : X}
    (hx : x ∈ effDom (supFun F)) {ε : ℝ} (hε : 0 < ε) :
    normalCone (effDom (supFun F)) x =
      (Set.recessionCone ℝ
          (closedConvexHull ℝ
            ((⋃ t ∈ posEpsActiveSet F ε x, epsSubdiff (F t) ε x) ∪
              (⋃ t ∈ Set.univ \ posEpsActiveSet F ε x,
                epsNormalSet (effDom (F t)) ε x ∪
                  ⋃ lam ∈ Set.Ioc (0 : ℝ) 1,
                    lam • epsSubdiff (F t) (lam⁻¹ * ε + (F t x).toReal) x))) :
        Set (WeakDual ℝ X)) := by
  have hIcc : Set.Icc (0 : ℝ) 1 = insert (0 : ℝ) (Set.Ioc (0 : ℝ) 1) := by
    ext lam; simp only [mem_Icc, mem_insert_iff, mem_Ioc]
    exact ⟨fun ⟨h0, h1⟩ ↦ h0.eq_or_lt.imp Eq.symm fun hpos ↦ ⟨hpos, h1⟩,
      fun h ↦ h.elim (fun h0 ↦ ⟨h0.ge, h0 ▸ zero_le_one⟩) fun ⟨hpos, h1⟩ ↦ ⟨hpos.le, h1⟩⟩
  have hbiUnion_eq :
      (⋃ t ∈ Set.univ \ posEpsActiveSet F ε x, ⋃ lam ∈ Set.Icc (0 : ℝ) 1,
          epsSubdiff (erealScale lam (F t)) (ε + lam * (F t x).toReal) x) =
        ⋃ t ∈ Set.univ \ posEpsActiveSet F ε x,
          epsNormalSet (effDom (F t)) ε x ∪
            ⋃ lam ∈ Set.Ioc (0 : ℝ) 1,
              lam • epsSubdiff (F t) (lam⁻¹ * ε + (F t x).toReal) x := by
    refine iUnion₂_congr fun t _ ↦ ?_
    rw [hIcc, biUnion_insert, zero_mul, add_zero, remark_kh_zero_scale]
    exact congrArg (epsNormalSet (effDom (F t)) ε x ∪ ·)
      (iUnion₂_congr fun lam hlam ↦ remark_kh_pos_scale F ε x t hlam)
  rw [corollary_normalnew_scaled hSH hF hx hε, hbiUnion_eq]
end PositivePartNormalCone

end Papers.arxiv_2012_04942
end
end
