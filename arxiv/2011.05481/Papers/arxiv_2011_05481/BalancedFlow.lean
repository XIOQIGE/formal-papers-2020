module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, "Balanced flows for
   transshipment problems", arXiv:2011.05481v1, https://arxiv.org/abs/2011.05481v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LexminAttainment
public import Papers.arxiv_2011_05481.CutReduction
public import Papers.arxiv_2011_05481.LexminFlow

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Constructive Iterative Algorithm and Uniqueness of the Balanced Flow

This module formalizes the iterative critical-cut contraction algorithm constructing the unique
balanced (lexmin) flow for any weakly solvable directed transshipment problem `P` in Sections 2
and 4 of Vladimir Gurvich, *Balanced flows for transshipment problems* (`arXiv:2011.05481v1`).

## Main declarations

* `Papers.arxiv_2011_05481.IsBalancedFlow`, `isBalancedFlow_iff_isLexminMin`: weak/sequential
  balanced-flow predicate (`IsWeaklyFeasible d x ∧ ∀ y, IsWeaklyFeasible d y → ¬ flowLexminLt lam
  y x`) and its equivalence with `PaperLib.Optimization.IsLexminMin` under positive capacities.
* `Papers.arxiv_2011_05481.balancedFlow`: iterative critical-cut balanced flow construction
  terminating in at most `|E|` steps (`0` when `P` admits no weakly feasible flow).
* `Papers.arxiv_2011_05481.balancedFlow_isWeaklyFeasible`,
  `Papers.arxiv_2011_05481.balancedFlow_maxFlowRatio_eq_maxCutRatio`,
  `Papers.arxiv_2011_05481.balancedFlow_maxFlowRatio_eq_minmaxRatio`,
  `Papers.arxiv_2011_05481.balancedFlow_isMinmaxFlow`,
  `Papers.arxiv_2011_05481.balancedFlow_isFeasible_of_exists_isFeasible`: weak feasibility,
  minmax optimality, and capacity feasibility whenever a feasible flow exists.
* `Papers.arxiv_2011_05481.balancedFlow_isLexminMin`,
  `Papers.arxiv_2011_05481.balancedFlow_lexminLt`,
  `Papers.arxiv_2011_05481.balancedFlow_isBalancedFlow`,
  `Papers.arxiv_2011_05481.balancedFlow_eq_of_isLexminMin`,
  `Papers.arxiv_2011_05481.cutRestrictFlow_balancedFlow_eq_balancedFlow_reducedProblem`,
  `Papers.arxiv_2011_05481.corollary_4_3_existsUnique_isBalancedFlow`,
  `Papers.arxiv_2011_05481.corollary_4_3_unique_balanced_flow`,
  `Papers.arxiv_2011_05481.corollary_4_3_unique_balanced_flow_of_no_fatal_cut`: constructive
  proof that `balancedFlow P` is the unique balanced (lexmin-minimal weakly feasible) flow for `P`
  and restricts on every critical cut to the balanced flow of `reducedProblem`.

## Source correspondence

* Section 2 (Feasible, weakly feasible, and balanced flows, lines 408–420 of `main.tex`) of
  `arXiv:2011.05481v1`: `IsBalancedFlow`, `balancedFlow_isFeasible_of_exists_isFeasible`.
* Section 4 (Constructing a (unique) balanced flow) of `arXiv:2011.05481v1`: iterative
  construction `balancedFlow`, iteration invariance
  `cutRestrictFlow_balancedFlow_eq_balancedFlow_reducedProblem`, and Corollary 4
  (`corollary_4_3_existsUnique_isBalancedFlow`, `corollary_4_3_unique_balanced_flow`,
  `corollary_4_3_unique_balanced_flow_of_no_fatal_cut`).

## Implementation notes

* Section 4 (lines 760–764 and 828 of `main.tex` in `arXiv:2011.05481v1`) uses `z = r^0 - 1/M`
  (`M = D / min_e λ_e`) to isolate critical cuts via a two-pole min-cut. That step size can select
  a non-critical cut when distinct cut ratios differ by less than `1/M` (formalized with an
  explicit integer-network counterexample and repaired bound in `Sharpness.lean` and `README.md`
  (`## Formalization Notes`)); here `balancedFlow` selects critical cuts directly via
  `exists_isCriticalCut_of_hasNonLoopArc`.
-/

public section

namespace Papers.arxiv_2011_05481

open Finset

/-! ### Iterative critical-cut construction -/

section BalancedFlowConstruction

private def SubArrowHom {V : Type*} (Q : V → V → Type*) (active : Finset (Arrow Q))
    (u v : V) : Type _ :=
  {_e : Q u v // (⟨u, v, _e⟩ : Arrow Q) ∈ active}

private noncomputable instance instFintypeSubArrowHom {V : Type*} {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] (active : Finset (Arrow Q)) (u v : V) :
    Fintype (SubArrowHom Q active u v) := by
  classical
  exact Subtype.fintype (fun (e : Q u v) ↦ (⟨u, v, e⟩ : Arrow Q) ∈ active)

private def subCap {V : Type*} {Q : V → V → Type*} (active : Finset (Arrow Q))
    (lam : TauCeti.Assignment Q ℝ) : TauCeti.Assignment (SubArrowHom Q active) ℝ :=
  fun _ _ e ↦ lam e.1

private def subRestrict {V : Type*} {Q : V → V → Type*} (active : Finset (Arrow Q))
    (x : TauCeti.Assignment Q ℝ) : TauCeti.Assignment (SubArrowHom Q active) ℝ :=
  fun _ _ e ↦ x e.1

private def cutDeletedSubArrowEquiv {V : Type*} {Q : V → V → Type*}
    [Fintype V] [DecidableEq V] (active : Finset (Arrow Q)) (C : ProperCut V) (u v : V) :
    CutDeletedHom (SubArrowHom Q active) C u v ≃
      SubArrowHom Q (active.filter fun a ↦ ¬ (a.1 ∈ C.left ∧ a.2.1 ∈ C.right)) u v where
  toFun e := ⟨e.1.1, Finset.mem_filter.2 ⟨e.1.2, e.2⟩⟩
  invFun e := ⟨⟨e.1, (Finset.mem_filter.1 e.2).1⟩, (Finset.mem_filter.1 e.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem lexminLt_of_maxFlowRatio_lt {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] [Nonempty (Arrow Q)]
    {lam x y : TauCeti.Assignment Q ℝ} (hlt : maxFlowRatio lam x < maxFlowRatio lam y) :
    Optimization.LexminLt (flowToVec lam) (flowToVec x) (flowToVec y) := by
  let z := maxFlowRatio lam y
  refine ⟨z, ?_, fun z' hz' ↦ ?_⟩
  · have hx0 : Optimization.levelSetSize (flowToVec lam) (flowToVec x) z = 0 := by
      refine Optimization.levelSetSize_eq_zero_of_lt fun a ↦ ?_
      rcases a with ⟨u, v, e⟩
      rw [Optimization.ratioVec_apply, flowToVec_apply, flowToVec_apply]
      exact (ratio_le_maxFlowRatio lam x e).trans_lt hlt
    obtain ⟨u, v, e, he⟩ := exists_eq_maxFlowRatio lam y
    have hy_pos : 0 < Optimization.levelSetSize (flowToVec lam) (flowToVec y) z :=
      (Optimization.levelSetSize_pos_iff _ _ _).2
        ⟨⟨u, v, e⟩, by rw [Optimization.ratioVec_apply, flowToVec_apply, flowToVec_apply, he]⟩
    omega
  · have hx0 : Optimization.levelSetSize (flowToVec lam) (flowToVec x) z' = 0 := by
      refine Optimization.levelSetSize_eq_zero_of_lt fun a ↦ ?_
      rcases a with ⟨u, v, e⟩
      rw [Optimization.ratioVec_apply, flowToVec_apply, flowToVec_apply]
      exact (ratio_le_maxFlowRatio lam x e).trans_lt (hlt.trans hz')
    have hy0 : Optimization.levelSetSize (flowToVec lam) (flowToVec y) z' = 0 := by
      refine Optimization.levelSetSize_eq_zero_of_lt fun a ↦ ?_
      rcases a with ⟨u, v, e⟩
      rw [Optimization.ratioVec_apply, flowToVec_apply, flowToVec_apply]
      exact (ratio_le_maxFlowRatio lam y e).trans_lt hz'
    rw [hx0, hy0]

private noncomputable def balancedFlowAux {V : Type*} {Q : V → V → Type*}
    [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    (lam : TauCeti.Assignment Q ℝ) (hlam : ∀ {u v} (e : Q u v), 0 < lam e) :
    ℕ → Finset (Arrow Q) → (V → ℝ) → TauCeti.Assignment Q ℝ
  | 0, _, _ => 0
  | n + 1, active, d =>
    @dite (TauCeti.Assignment Q ℝ)
      (HasNonLoopArc (SubArrowHom Q active) ∧ ∑ v, d v = 0 ∧
        ∀ C : ProperCut V, ¬ IsFatalCut d (subCap active lam) C)
      (Classical.propDecidable _)
      (fun h ↦
        let lam_s := subCap active lam
        let C : ProperCut V := Classical.choose
          (exists_isCriticalCut_of_hasNonLoopArc d
            (fun {u v} (e : SubArrowHom Q active u v) ↦ hlam e.1) h.1)
        let r0 : ℝ := maxCutRatio d lam_s
        let active' : Finset (Arrow Q) :=
          active.filter fun a ↦ ¬ (a.1 ∈ C.left ∧ a.2.1 ∈ C.right)
        let d' : V → ℝ := reducedDemand d lam_s r0 C
        let x' := balancedFlowAux lam hlam n active' d'
        fun u v e ↦ by
          classical
          exact if (⟨u, v, e⟩ : Arrow Q) ∈ active ∧ u ∈ C.left ∧ v ∈ C.right
            then r0 * lam e else x' e)
      (fun _ ↦ 0)

private theorem balancedFlowAux_spec {V : Type*} {Q : V → V → Type*}
    [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    (lam : TauCeti.Assignment Q ℝ) (hlam : ∀ {u v} (e : Q u v), 0 < lam e) :
    ∀ n (active : Finset (Arrow Q)) (d : V → ℝ),
      active.card ≤ n → ∑ v, d v = 0 →
      (∀ C : ProperCut V, ¬ IsFatalCut d (subCap active lam) C) →
      let x := balancedFlowAux lam hlam n active d
      let xs := subRestrict active x
      (∀ {u v} (e : Q u v), (⟨u, v, e⟩ : Arrow Q) ∉ active → x e = 0) ∧
        IsWeaklyFeasible d xs ∧
        maxFlowRatio (subCap active lam) xs = maxCutRatio d (subCap active lam) ∧
        PaperLib.Optimization.IsLexminMin (flowToVec (subCap active lam))
          (weaklyFeasibleSet (SubArrowHom Q active) d) (flowToVec xs) := by
  intro n
  induction n with
  | zero =>
    intro active d hcard hd hno
    have hempty : active = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    have hlam_s : ∀ {u v} (e : SubArrowHom Q active u v), 0 < subCap active lam e :=
      fun e ↦ hlam e.1
    have harc : ¬ HasNonLoopArc (SubArrowHom Q active) := by
      intro hh
      obtain ⟨u, v, _, ⟨e⟩⟩ := (hasNonLoopArc_iff _).1 hh
      let e0 : Q u v := e.1
      have he : (⟨u, v, e0⟩ : Arrow Q) ∈ active := e.2
      rw [hempty] at he
      exact Finset.notMem_empty _ he
    have hd0 : ∀ v, d v = 0 :=
      demand_eq_zero_of_no_fatal_cut_of_not_hasNonLoopArc harc hd hlam_s hno
    have hxs0 : subRestrict active (balancedFlowAux lam hlam 0 active d) = 0 := by
      funext u v e
      rfl
    have h0_wf : IsWeaklyFeasible d (0 : TauCeti.Assignment (SubArrowHom Q active) ℝ) := by
      refine (isWeaklyFeasible_iff d 0).2 ⟨fun _ _ _ ↦ le_rfl, fun v ↦ ?_⟩
      simp [TauCeti.excessAt_zero, hd0 v]
    have hxs_wf :
        IsWeaklyFeasible d (subRestrict active (balancedFlowAux lam hlam 0 active d)) := by
      simpa [hxs0] using h0_wf
    refine ⟨fun {u v} e _ ↦ rfl, hxs_wf, ?_, ?_⟩
    · rw [hxs0, maxFlowRatio_zero, maxCutRatio_eq_zero_of_not_hasNonLoopArc d hlam_s harc]
    · refine (PaperLib.Optimization.isLexminMin_iff _ _ _).2
        ⟨(flowToVec_mem_weaklyFeasibleSet_iff _ d _).2 hxs_wf, fun y_vec _ hy_ne ↦ ?_⟩
      exfalso
      apply hy_ne
      funext ⟨u, v, e⟩
      let e0 : Q u v := e.1
      have he : (⟨u, v, e0⟩ : Arrow Q) ∈ active := e.2
      rw [hempty] at he
      exact (Finset.notMem_empty _ he).elim
  | succ n ih =>
    intro active d hcard hd hno
    dsimp only
    by_cases harc : HasNonLoopArc (SubArrowHom Q active)
    · have hcond : HasNonLoopArc (SubArrowHom Q active) ∧ ∑ v, d v = 0 ∧
          ∀ C : ProperCut V, ¬ IsFatalCut d (subCap active lam) C := ⟨harc, hd, hno⟩
      let lam_s := subCap active lam
      have hlam_s : ∀ {u v} (e : SubArrowHom Q active u v), 0 < lam_s e := fun e ↦ hlam e.1
      let hex := exists_isCriticalCut_of_hasNonLoopArc d hlam_s harc
      let C : ProperCut V := Classical.choose hex
      have hC_spec : IsCriticalCut d lam_s C ∧ cutRatio d lam_s C = maxCutRatio d lam_s :=
        Classical.choose_spec hex
      have hC : IsCriticalCut d lam_s C := hC_spec.1
      let r0 : ℝ := maxCutRatio d lam_s
      let active' : Finset (Arrow Q) :=
        active.filter fun a ↦ ¬ (a.1 ∈ C.left ∧ a.2.1 ∈ C.right)
      let d' : V → ℝ := reducedDemand d lam_s r0 C
      let τ := cutDeletedSubArrowEquiv active C
      have hcap_eq : pullbackFlow τ (subCap active' lam) = reducedCap lam_s C := by
        funext u v e
        rw [pullbackFlow_apply, reducedCap_apply]
        rfl
      have hd' : ∑ v, d' v = 0 := sum_reducedDemand_eq_zero hd lam_s r0 C
      have hno'_del : ∀ C' : ProperCut V, ¬ IsFatalCut d' (reducedCap lam_s C) C' :=
        reduced_no_fatal_cut hd hlam_s hno hC
      have hno' : ∀ C' : ProperCut V, ¬ IsFatalCut d' (subCap active' lam) C' := fun C' ↦ by
        rw [← isFatalCut_pullbackFlow τ d' (subCap active' lam) C', hcap_eq]
        exact hno'_del C'
      have hcard' : active'.card < active.card := by
        obtain ⟨u, hu, v, hv, ⟨e⟩⟩ := (cutCapacity_pos_iff hlam_s C).1 hC.cutCapacity_pos
        refine Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩)
        let e0 : Q u v := e.1
        have hmem : (⟨u, v, e0⟩ : Arrow Q) ∈ active := e.2
        rw [← heq] at hmem
        exact (Finset.mem_filter.1 hmem).2 ⟨hu, hv⟩
      have hcard'_le : active'.card ≤ n := Nat.lt_succ_iff.1 (lt_of_lt_of_le hcard' hcard)
      have hrec := ih active' d' hcard'_le hd' hno'
      rcases hrec with ⟨hx'_out, hx'_wf, hx'_ratio, hx'_lex⟩
      have hx_unfold : balancedFlowAux lam hlam (n + 1) active d =
          fun u v e ↦ by
            classical
            exact if (⟨u, v, e⟩ : Arrow Q) ∈ active ∧ u ∈ C.left ∧ v ∈ C.right
              then r0 * lam e else balancedFlowAux lam hlam n active' d' e :=
        dite_eq_left hcond
      have hx_out : ∀ {u v} (e : Q u v), (⟨u, v, e⟩ : Arrow Q) ∉ active →
          balancedFlowAux lam hlam (n + 1) active d e = 0 := by
        intro u v e hnot
        rw [hx_unfold]
        dsimp only
        split_ifs with h
        · exact (hnot h.1).elim
        · exact hx'_out e fun hmem ↦ hnot (Finset.filter_subset _ _ hmem)
      let xs := subRestrict active (balancedFlowAux lam hlam (n + 1) active d)
      let x'_s := subRestrict active' (balancedFlowAux lam hlam n active' d')
      let x_del := pullbackFlow τ x'_s
      have hxs_ext : xs = extendCutFlow lam_s r0 C x_del := by
        funext u v e
        change balancedFlowAux lam hlam (n + 1) active d e.1 = _
        rw [hx_unfold]
        dsimp only
        by_cases hcut : u ∈ C.left ∧ v ∈ C.right
        · rw [extendCutFlow_apply_mem lam_s r0 C x_del e hcut.1 hcut.2]
          split_ifs with h
          · rfl
          · exact (h ⟨e.2, hcut.1, hcut.2⟩).elim
        · rw [extendCutFlow_apply_not_mem lam_s r0 C x_del e hcut]
          split_ifs with h
          · exact (hcut ⟨h.2.1, h.2.2⟩).elim
          · exact (pullbackFlow_apply τ x'_s ⟨e, hcut⟩).symm
      have hdel_wf : IsWeaklyFeasible d' x_del :=
        (isWeaklyFeasible_pullbackFlow τ d' x'_s).2 hx'_wf
      have hr0_nn : 0 ≤ r0 := maxCutRatio_nonneg_of_no_fatal_cut hd hlam_s hno
      have hxs_wf : IsWeaklyFeasible d xs := by
        rw [hxs_ext]
        exact extendCutFlow_isWeaklyFeasible hr0_nn (fun e ↦ (hlam_s e).le) hdel_wf
      have hr1_le : maxCutRatio d' (subCap active' lam) ≤ r0 := by
        rw [← maxCutRatio_pullbackFlow τ d' (subCap active' lam), hcap_eq]
        exact (proposition_4_4_critical_ratio_monotone hd hlam_s hno hC).1
      have hxs_le : maxFlowRatio lam_s xs ≤ r0 := by
        refine (maxFlowRatio_le_iff_of_nonneg hlam_s hr0_nn).2 fun {u v} e ↦ ?_
        rw [hxs_ext]
        by_cases hcut : u ∈ C.left ∧ v ∈ C.right
        · rw [extendCutFlow_apply_mem lam_s r0 C x_del e hcut.1 hcut.2]
        · rw [extendCutFlow_apply_not_mem lam_s r0 C x_del e hcut]
          have hle1 : x'_s (τ u v ⟨e, hcut⟩) ≤
              maxFlowRatio (subCap active' lam) x'_s * lam e.1 :=
            apply_le_maxFlowRatio_mul (lam := subCap active' lam) (x := x'_s)
              (fun e' ↦ hlam e'.1) (τ u v ⟨e, hcut⟩)
          have hle2 : maxFlowRatio (subCap active' lam) x'_s * lam e.1 ≤ r0 * lam e.1 := by
            dsimp only [x'_s]
            rw [hx'_ratio]
            exact mul_le_mul_of_nonneg_right hr1_le (hlam e.1).le
          exact (pullbackFlow_apply τ x'_s ⟨e, hcut⟩).trans_le (hle1.trans hle2)
      have hxs_ratio : maxFlowRatio lam_s xs = r0 :=
        le_antisymm hxs_le (maxCutRatio_le_maxFlowRatio_of_isWeaklyFeasible hlam_s hxs_wf)
      refine ⟨hx_out, hxs_wf, hxs_ratio,
        (PaperLib.Optimization.isLexminMin_iff _ _ _).2
          ⟨(flowToVec_mem_weaklyFeasibleSet_iff _ d _).2 hxs_wf,
            fun y_vec hy_mem hy_ne ↦ ?_⟩⟩
      rw [mem_weaklyFeasibleSet] at hy_mem
      let y := vecToFlow y_vec
      by_cases hyC : ∀ {u v} (e : SubArrowHom Q active u v),
          u ∈ C.left → v ∈ C.right → y e = r0 * lam_s e
      · let y_del := cutRestrictFlow C y
        have hy_del_wf : IsWeaklyFeasible d' y_del :=
          cutRestrictFlow_isWeaklyFeasible hy_mem hyC
        let y'_s := pullbackFlow (fun u v ↦ (τ u v).symm) y_del
        have hy'_wf : IsWeaklyFeasible d' y'_s :=
          (isWeaklyFeasible_pullbackFlow (fun u v ↦ (τ u v).symm) d' y_del).2 hy_del_wf
        have hy'_ne : flowToVec y'_s ≠ flowToVec x'_s := by
          intro heq
          apply hy_ne
          funext ⟨u, v, e⟩
          have hy_e : y_vec ⟨u, v, e⟩ = y e := (vecToFlow_apply y_vec e).symm
          rw [hy_e, flowToVec_apply]
          change y e = xs e
          by_cases hcut : u ∈ C.left ∧ v ∈ C.right
          · rw [hyC e hcut.1 hcut.2, hxs_ext,
              extendCutFlow_apply_mem lam_s r0 C x_del e hcut.1 hcut.2]
          · let edel : CutDeletedHom (SubArrowHom Q active) C u v := ⟨e, hcut⟩
            have hpt := congrFun heq ⟨u, v, τ u v edel⟩
            rw [flowToVec_apply, flowToVec_apply] at hpt
            dsimp only [y'_s, y_del] at hpt
            rw [pullbackFlow_apply, (τ u v).symm_apply_apply edel, cutRestrictFlow_apply] at hpt
            rw [hxs_ext, extendCutFlow_apply_not_mem lam_s r0 C x_del e hcut]
            exact hpt.trans (pullbackFlow_apply τ x'_s edel).symm
        have hlt' : Optimization.LexminLt (flowToVec (subCap active' lam))
            (flowToVec x'_s) (flowToVec y'_s) :=
          ((PaperLib.Optimization.isLexminMin_iff _ _ _).1 hx'_lex).2 (flowToVec y'_s)
            ((flowToVec_mem_weaklyFeasibleSet_iff _ d' _).2 hy'_wf) hy'_ne
        let P : Arrow (SubArrowHom Q active) → Prop :=
          fun a ↦ ¬ (a.1 ∈ C.left ∧ a.2.1 ∈ C.right)
        let eSub : {a : Arrow (SubArrowHom Q active) // P a} ≃
            Arrow (SubArrowHom Q active') :=
          { toFun := fun ⟨⟨u, v, e⟩, hp⟩ ↦ ⟨u, v, τ u v ⟨e, hp⟩⟩
            invFun := fun ⟨u, v, e⟩ ↦ ⟨⟨u, v, ((τ u v).symm e).1⟩, ((τ u v).symm e).2⟩
            left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _, _⟩ ↦ rfl }
        rw [Optimization.lexminLt_subtype_iff_of_eq P fun a ha ↦ ?_]
        · have hcomp_lam : (fun i : {a // P a} ↦ flowToVec lam_s i.1) =
              flowToVec (subCap active' lam) ∘ eSub := by
            funext ⟨⟨u, v, e⟩, hp⟩
            rw [flowToVec_apply, Function.comp_apply, flowToVec_apply]
            rfl
          have hcomp_x : (fun i : {a // P a} ↦ flowToVec xs i.1) =
              flowToVec x'_s ∘ eSub := by
            funext ⟨⟨u, v, e⟩, hp⟩
            have heSub : eSub ⟨⟨u, v, e⟩, hp⟩ = ⟨u, v, τ u v ⟨e, hp⟩⟩ := rfl
            rw [flowToVec_apply, Function.comp_apply, heSub, flowToVec_apply]
            change xs e = x'_s (τ u v ⟨e, hp⟩)
            rw [hxs_ext, extendCutFlow_apply_not_mem lam_s r0 C x_del e hp]
            exact pullbackFlow_apply τ x'_s ⟨e, hp⟩
          have hcomp_y : (fun i : {a // P a} ↦ y_vec i.1) =
              flowToVec y'_s ∘ eSub := by
            funext ⟨⟨u, v, e⟩, hp⟩
            let edel : CutDeletedHom (SubArrowHom Q active) C u v := ⟨e, hp⟩
            have heSub : eSub ⟨⟨u, v, e⟩, hp⟩ = ⟨u, v, τ u v edel⟩ := rfl
            rw [Function.comp_apply, heSub, flowToVec_apply]
            dsimp only [y'_s, y_del]
            rw [pullbackFlow_apply, (τ u v).symm_apply_apply edel, cutRestrictFlow_apply]
            exact (vecToFlow_apply y_vec e).symm
          rw [hcomp_lam, hcomp_x, hcomp_y]
          exact (Optimization.lexminLt_comp_equiv eSub (flowToVec (subCap active' lam))
            (flowToVec x'_s) (flowToVec y'_s)).2 hlt'
        · rcases a with ⟨u, v, e⟩
          dsimp only [P] at ha
          push Not at ha
          rw [flowToVec_apply]
          change xs e = y_vec ⟨u, v, e⟩
          rw [← vecToFlow_apply y_vec e, hxs_ext,
            extendCutFlow_apply_mem lam_s r0 C x_del e ha.1 ha.2]
          exact (hyC e ha.1 ha.2).symm
      · have hne_arrow : Nonempty (Arrow (SubArrowHom Q active)) := by
          obtain ⟨u, v, _, ⟨e⟩⟩ := (hasNonLoopArc_iff _).1 harc
          exact ⟨⟨u, v, e⟩⟩
        have hlt_ratio : maxFlowRatio lam_s xs < maxFlowRatio lam_s y := by
          rw [hxs_ratio]
          by_contra hle
          rw [not_lt] at hle
          have hy_min : isMinmaxFlow d lam_s y := by
            rw [isMinmaxFlow_iff_isFeasible_maxCutRatio hd hlam_s,
              isFeasible_scaled_iff hlam_s hr0_nn]
            exact ⟨hy_mem, hle⟩
          have hy_eq_r0 : maxFlowRatio lam_s y = r0 := minmaxRatio_eq_maxCutRatio hd hlam_s hy_min
          apply hyC
          intro u v e hu hv
          rw [← hy_eq_r0]
          exact proposition_4_3_uniform_load_critical_cut hlam_s hy_min hC hu hv e
        have hlt_v : Optimization.LexminLt (flowToVec lam_s) (flowToVec xs)
            (flowToVec (vecToFlow y_vec)) := lexminLt_of_maxFlowRatio_lt hlt_ratio
        rwa [flowToVec_vecToFlow] at hlt_v
    · have hcond : ¬ (HasNonLoopArc (SubArrowHom Q active) ∧ ∑ v, d v = 0 ∧
          ∀ C : ProperCut V, ¬ IsFatalCut d (subCap active lam) C) := fun h ↦ harc h.1
      have hx_eq0 : balancedFlowAux lam hlam (n + 1) active d = 0 := dite_eq_right hcond
      have hlam_s : ∀ {u v} (e : SubArrowHom Q active u v), 0 < subCap active lam e :=
        fun e ↦ hlam e.1
      have hd0 : ∀ v, d v = 0 :=
        demand_eq_zero_of_no_fatal_cut_of_not_hasNonLoopArc harc hd hlam_s hno
      have hxs0 : subRestrict active (balancedFlowAux lam hlam (n + 1) active d) = 0 := by
        funext u v e
        simp [subRestrict, hx_eq0]
      have h0_wf : IsWeaklyFeasible d (0 : TauCeti.Assignment (SubArrowHom Q active) ℝ) := by
        refine (isWeaklyFeasible_iff d 0).2 ⟨fun _ _ _ ↦ le_rfl, fun v ↦ ?_⟩
        simp [TauCeti.excessAt_zero, hd0 v]
      have hxs_wf : IsWeaklyFeasible d
          (subRestrict active (balancedFlowAux lam hlam (n + 1) active d)) := by
        simpa [hxs0] using h0_wf
      refine ⟨fun {u v} e _ ↦ by simp [hx_eq0], hxs_wf, ?_, ?_⟩
      · rw [hxs0, maxFlowRatio_zero, maxCutRatio_eq_zero_of_not_hasNonLoopArc d hlam_s harc]
      · refine (PaperLib.Optimization.isLexminMin_iff _ _ _).2
          ⟨(flowToVec_mem_weaklyFeasibleSet_iff _ d _).2 hxs_wf,
            fun y_vec hy_mem hy_ne ↦ ?_⟩
        rw [mem_weaklyFeasibleSet] at hy_mem
        have hne_arrow : Nonempty (Arrow (SubArrowHom Q active)) := by
          by_contra hempty
          apply hy_ne
          funext a
          exact (hempty ⟨a⟩).elim
        have hpos_y : 0 < maxFlowRatio (subCap active lam) (vecToFlow y_vec) := by
          have hex : ∃ a : Arrow (SubArrowHom Q active), y_vec a ≠ flowToVec
              (subRestrict active (balancedFlowAux lam hlam (n + 1) active d)) a := by
            by_contra hnot
            push Not at hnot
            exact hy_ne (funext hnot)
          obtain ⟨⟨u, v, e⟩, ha⟩ := hex
          rw [flowToVec_apply, hxs0] at ha
          have hy_nn : 0 ≤ y_vec ⟨u, v, e⟩ := (vecToFlow_nonneg_iff y_vec).1 hy_mem.nonneg ⟨u, v, e⟩
          have hy_pos : 0 < y_vec ⟨u, v, e⟩ := lt_of_le_of_ne hy_nn (Ne.symm ha)
          have hdiv_pos : 0 < vecToFlow y_vec e / subCap active lam e := by
            rw [vecToFlow_apply]
            exact div_pos hy_pos (hlam_s e)
          exact hdiv_pos.trans_le (ratio_le_maxFlowRatio (subCap active lam) (vecToFlow y_vec) e)
        have hlt_r : maxFlowRatio (subCap active lam) (subRestrict active
            (balancedFlowAux lam hlam (n + 1) active d)) <
            maxFlowRatio (subCap active lam) (vecToFlow y_vec) := by
          simpa [hxs0, maxFlowRatio_zero] using hpos_y
        have hlt_v := lexminLt_of_maxFlowRatio_lt hlt_r
        rwa [flowToVec_vecToFlow] at hlt_v

section PublicBalancedFlow

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]

private def univSubArrowEquiv (u v : V) :
    SubArrowHom Q Finset.univ u v ≃ Q u v where
  toFun e := e.1
  invFun e := ⟨e, Finset.mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq V] in
private theorem subCap_univ_eq_pullbackFlow (lam : TauCeti.Assignment Q ℝ) :
    subCap Finset.univ lam = pullbackFlow (univSubArrowEquiv (Q := Q)) lam := by
  funext u v e
  exact (pullbackFlow_apply (univSubArrowEquiv (Q := Q)) lam e).symm

omit [DecidableEq V] in
private theorem subRestrict_univ_eq_pullbackFlow (x : TauCeti.Assignment Q ℝ) :
    subRestrict Finset.univ x = pullbackFlow (univSubArrowEquiv (Q := Q)) x := by
  funext u v e
  exact (pullbackFlow_apply (univSubArrowEquiv (Q := Q)) x e).symm

/-- The constructive balanced flow for a transshipment problem `P`, produced by iteratively
saturating and deleting critical cuts until no non-loop arcs remain (and defaulting to `0` if `P`
is not weakly solvable). -/
noncomputable def balancedFlow (P : TransshipmentProblem V Q) : TauCeti.Assignment Q ℝ :=
  @dite (TauCeti.Assignment Q ℝ)
    (∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible P.demand x)
    (Classical.propDecidable _)
    (fun _ ↦ balancedFlowAux P.cap P.cap_pos
      (Finset.univ : Finset (Arrow Q)).card Finset.univ P.demand)
    (fun _ ↦ 0)

private theorem balancedFlow_def (P : TransshipmentProblem V Q) :
    balancedFlow P =
      @dite (TauCeti.Assignment Q ℝ)
        (∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible P.demand x)
        (Classical.propDecidable _)
        (fun _ ↦ balancedFlowAux P.cap P.cap_pos
          (Finset.univ : Finset (Arrow Q)).card Finset.univ P.demand)
        (fun _ ↦ 0) :=
  (rfl)

/-- If `P` admits no weakly feasible flow, `balancedFlow P` defaults to `0`. -/
theorem balancedFlow_of_not_isWeaklyFeasible (P : TransshipmentProblem V Q)
    (hnot : ¬ ∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible P.demand x) :
    balancedFlow P = 0 := by
  rw [balancedFlow_def, dite_eq_right hnot]

private theorem balancedFlow_helper (P : TransshipmentProblem V Q)
    (hweak : ∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible P.demand x) :
    let x := balancedFlowAux P.cap P.cap_pos
      (Finset.univ : Finset (Arrow Q)).card Finset.univ P.demand
    balancedFlow P = x ∧
      IsWeaklyFeasible P.demand (subRestrict Finset.univ x) ∧
      maxFlowRatio (subCap Finset.univ P.cap) (subRestrict Finset.univ x) =
        maxCutRatio P.demand (subCap Finset.univ P.cap) ∧
      PaperLib.Optimization.IsLexminMin (flowToVec (subCap Finset.univ P.cap))
        (weaklyFeasibleSet (SubArrowHom Q Finset.univ) P.demand)
        (flowToVec (subRestrict Finset.univ x)) := by
  have hno : ∀ C : ProperCut V, ¬ IsFatalCut P.demand P.cap C :=
    (P.isWeaklyFeasible_iff_no_fatal_cut).1 hweak
  have hno' : ∀ C : ProperCut V, ¬ IsFatalCut P.demand (subCap Finset.univ P.cap) C := by
    intro C hC
    rw [subCap_univ_eq_pullbackFlow] at hC
    exact hno C ((isFatalCut_pullbackFlow (univSubArrowEquiv (Q := Q)) P.demand P.cap C).1 hC)
  have hspec := balancedFlowAux_spec P.cap P.cap_pos
    (Finset.univ : Finset (Arrow Q)).card Finset.univ P.demand le_rfl P.sum_demand_eq_zero hno'
  exact ⟨by rw [balancedFlow_def, dite_eq_left hweak], hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩

/-- `balancedFlow P` is weakly feasible whenever `P` is weakly solvable. -/
theorem balancedFlow_isWeaklyFeasible (P : TransshipmentProblem V Q)
    (hweak : ∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible P.demand x) :
    IsWeaklyFeasible P.demand (balancedFlow P) := by
  obtain ⟨heq, hwf, _, _⟩ := balancedFlow_helper P hweak
  rw [heq]
  rw [subRestrict_univ_eq_pullbackFlow] at hwf
  exact (isWeaklyFeasible_pullbackFlow (univSubArrowEquiv (Q := Q)) P.demand _).1 hwf

/-- The maximum edge ratio of `balancedFlow P` equals `maxCutRatio P.demand P.cap`. -/
theorem balancedFlow_maxFlowRatio_eq_maxCutRatio (P : TransshipmentProblem V Q)
    (hweak : ∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible P.demand x) :
    maxFlowRatio P.cap (balancedFlow P) = maxCutRatio P.demand P.cap := by
  obtain ⟨heq, _, hratio, _⟩ := balancedFlow_helper P hweak
  let τ := univSubArrowEquiv (Q := Q)
  rw [heq, ← maxFlowRatio_pullbackFlow τ P.cap _, ← maxCutRatio_pullbackFlow τ P.demand P.cap]
  rwa [subCap_univ_eq_pullbackFlow, subRestrict_univ_eq_pullbackFlow] at hratio

/-- `balancedFlow P` is a minmax flow for `P`. -/
theorem balancedFlow_isMinmaxFlow (P : TransshipmentProblem V Q)
    (hweak : ∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible P.demand x) :
    isMinmaxFlow P.demand P.cap (balancedFlow P) := by
  refine (isMinmaxFlow_iff P.demand P.cap (balancedFlow P)).2
    ⟨balancedFlow_isWeaklyFeasible P hweak, fun y hy ↦ ?_⟩
  rw [balancedFlow_maxFlowRatio_eq_maxCutRatio P hweak]
  exact maxCutRatio_le_maxFlowRatio_of_isWeaklyFeasible P.cap_pos hy

/-- Whenever `P` admits any capacity-feasible flow, `balancedFlow P` is itself feasible. -/
theorem balancedFlow_isFeasible_of_exists_isFeasible (P : TransshipmentProblem V Q)
    (hfeas : ∃ y : TauCeti.Assignment Q ℝ, IsFeasible P.demand P.cap y) :
    IsFeasible P.demand P.cap (balancedFlow P) := by
  obtain ⟨y, hy⟩ := hfeas
  exact (balancedFlow_isMinmaxFlow P ⟨y, hy.isWeaklyFeasible⟩).isFeasible_of_exists_isFeasible
    P.cap_pos ⟨y, hy⟩

/-- The constructed `balancedFlow P` is lexmin minimal over `weaklyFeasibleSet Q P.demand`. -/
theorem balancedFlow_isLexminMin (P : TransshipmentProblem V Q)
    (hweak : ∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible P.demand x) :
    PaperLib.Optimization.IsLexminMin (flowToVec P.cap)
      (weaklyFeasibleSet Q P.demand) (flowToVec (balancedFlow P)) := by
  obtain ⟨heq, _, _, hlex⟩ := balancedFlow_helper P hweak
  refine (PaperLib.Optimization.isLexminMin_iff _ _ _).2
    ⟨(flowToVec_mem_weaklyFeasibleSet_iff Q P.demand _).2 (balancedFlow_isWeaklyFeasible P hweak),
      fun y_vec hy_mem hy_ne ↦ ?_⟩
  rw [mem_weaklyFeasibleSet] at hy_mem
  let τ := univSubArrowEquiv (Q := Q)
  let ys := pullbackFlow τ (vecToFlow y_vec)
  have hys_wf : IsWeaklyFeasible P.demand ys :=
    (isWeaklyFeasible_pullbackFlow τ P.demand (vecToFlow y_vec)).2 hy_mem
  have hys_ne : flowToVec ys ≠ flowToVec (subRestrict Finset.univ (balancedFlow P)) := by
    intro hcongr
    apply hy_ne
    funext ⟨u, v, e⟩
    let es : SubArrowHom Q Finset.univ u v := ⟨e, Finset.mem_univ _⟩
    have hpt := congrFun hcongr ⟨u, v, es⟩
    rw [flowToVec_apply, flowToVec_apply] at hpt
    dsimp only [ys, subRestrict] at hpt
    rw [pullbackFlow_apply] at hpt
    have hes : τ u v es = e := rfl
    rw [hes, vecToFlow_apply] at hpt
    rw [flowToVec_apply]
    exact hpt
  rw [heq] at hys_ne
  have hlt := ((PaperLib.Optimization.isLexminMin_iff _ _ _).1 hlex).2 (flowToVec ys)
    ((flowToVec_mem_weaklyFeasibleSet_iff _ P.demand _).2 hys_wf) hys_ne
  have hcomp_lam : flowToVec (subCap Finset.univ P.cap) = flowToVec P.cap ∘ arrowEquiv τ := by
    rw [subCap_univ_eq_pullbackFlow, flowToVec_pullbackFlow]
  have hcomp_x : flowToVec (subRestrict Finset.univ (balancedFlowAux P.cap P.cap_pos
      (Finset.univ : Finset (Arrow Q)).card Finset.univ P.demand)) =
      flowToVec (balancedFlow P) ∘ arrowEquiv τ := by
    rw [← heq, subRestrict_univ_eq_pullbackFlow, flowToVec_pullbackFlow]
  have hcomp_y : flowToVec ys = y_vec ∘ arrowEquiv τ := by
    rw [show ys = pullbackFlow τ (vecToFlow y_vec) from rfl, flowToVec_pullbackFlow,
      flowToVec_vecToFlow]
  rw [hcomp_lam, hcomp_x, hcomp_y] at hlt
  exact (Optimization.lexminLt_comp_equiv (arrowEquiv τ) (flowToVec P.cap)
    (flowToVec (balancedFlow P)) y_vec).1 hlt

/-- `balancedFlow P` strictly lexmin-precedes every other weakly feasible flow for `P`. -/
theorem balancedFlow_lexminLt (P : TransshipmentProblem V Q)
    (hweak : ∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible P.demand x)
    {y : TauCeti.Assignment Q ℝ} (hy : IsWeaklyFeasible P.demand y) (hne : y ≠ balancedFlow P) :
    flowLexminLt P.cap (balancedFlow P) y :=
  ((isLexminMin_weaklyFeasibleSet_iff P.cap (balancedFlow P)).1
    (balancedFlow_isLexminMin P hweak)).2 y hy hne

/-- Any lexmin-minimal weakly feasible flow for `P` coincides with `balancedFlow P`. -/
theorem balancedFlow_eq_of_isLexminMin (P : TransshipmentProblem V Q) {x : TauCeti.Assignment Q ℝ}
    (hx : PaperLib.Optimization.IsLexminMin (flowToVec P.cap)
      (weaklyFeasibleSet Q P.demand) (flowToVec x)) :
    balancedFlow P = x := by
  have hweak : ∃ y : TauCeti.Assignment Q ℝ, IsWeaklyFeasible P.demand y :=
    ⟨x, (flowToVec_mem_weaklyFeasibleSet_iff Q P.demand x).1 hx.mem⟩
  exact flowToVec_injective
    (PaperLib.Optimization.IsLexminMin.unique (balancedFlow_isLexminMin P hweak) hx)

/-- The maximum edge ratio of `balancedFlow P` equals `minmaxRatio P.demand P.cap`. -/
theorem balancedFlow_maxFlowRatio_eq_minmaxRatio (P : TransshipmentProblem V Q)
    (hweak : ∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible P.demand x) :
    maxFlowRatio P.cap (balancedFlow P) = minmaxRatio P.demand P.cap := by
  have hno := P.isWeaklyFeasible_iff_no_fatal_cut.1 hweak
  rw [balancedFlow_maxFlowRatio_eq_maxCutRatio P hweak,
    minmaxRatio_eq_maxCutRatio_of_no_fatal_cut P.sum_demand_eq_zero P.cap_pos hno]

omit [DecidableEq V] in
/-- A flow `x` is *balanced* for `(d, lam)` if it is weakly feasible and no weakly feasible flow
strictly precedes `x` in the weighted lexmin order `flowLexminLt lam`. -/
def IsBalancedFlow (d : V → ℝ) (lam x : TauCeti.Assignment Q ℝ) : Prop :=
  IsWeaklyFeasible d x ∧
    ∀ y : TauCeti.Assignment Q ℝ, IsWeaklyFeasible d y → ¬ flowLexminLt lam y x

omit [DecidableEq V] in
theorem isBalancedFlow_def (d : V → ℝ) (lam x : TauCeti.Assignment Q ℝ) :
    IsBalancedFlow d lam x =
      (IsWeaklyFeasible d x ∧
        ∀ y : TauCeti.Assignment Q ℝ, IsWeaklyFeasible d y → ¬ flowLexminLt lam y x) :=
  (rfl)

omit [DecidableEq V] in
@[simp, grind =]
theorem isBalancedFlow_iff (d : V → ℝ) (lam x : TauCeti.Assignment Q ℝ) :
    IsBalancedFlow d lam x ↔
      IsWeaklyFeasible d x ∧
        ∀ y : TauCeti.Assignment Q ℝ, IsWeaklyFeasible d y → ¬ flowLexminLt lam y x :=
  Iff.rfl

omit [DecidableEq V] in
/-- Under strictly positive capacities, `IsBalancedFlow d lam x` is equivalent to
`PaperLib.Optimization.IsLexminMin (flowToVec lam) (weaklyFeasibleSet Q d) (flowToVec x)`. -/
theorem isBalancedFlow_iff_isLexminMin {d : V → ℝ} {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e) (x : TauCeti.Assignment Q ℝ) :
    IsBalancedFlow d lam x ↔
      PaperLib.Optimization.IsLexminMin (flowToVec lam) (weaklyFeasibleSet Q d) (flowToVec x) := by
  have hlam' : ∀ a : Arrow Q, 0 < flowToVec lam a := fun ⟨_, _, e⟩ ↦ by
    simpa only [flowToVec_apply] using hlam e
  rw [isLexminMin_iff_forall_not_lexminLt hlam' (convex_weaklyFeasibleSet Q d),
    isBalancedFlow_iff, flowToVec_mem_weaklyFeasibleSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h y hy ↦ ?_⟩
  · simpa [flowLexminLt_iff, flowToVec_vecToFlow] using
      h (vecToFlow v) ((mem_weaklyFeasibleSet Q d).1 hv)
  · rw [flowLexminLt_iff]
    exact h (flowToVec y) ((flowToVec_mem_weaklyFeasibleSet_iff Q d y).2 hy)

/-- `balancedFlow P` is a balanced flow whenever `P` admits a weakly feasible flow. -/
theorem balancedFlow_isBalancedFlow (P : TransshipmentProblem V Q)
    (hweak : ∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible P.demand x) :
    IsBalancedFlow P.demand P.cap (balancedFlow P) := by
  refine (isBalancedFlow_iff P.demand P.cap (balancedFlow P)).2
    ⟨balancedFlow_isWeaklyFeasible P hweak, fun y hy ↦ ?_⟩
  by_cases hne : y = balancedFlow P
  · subst hne
    exact flowLexminLt_irrefl P.cap (balancedFlow P)
  · exact flowLexminLt_asymm (balancedFlow_lexminLt P hweak hy hne)

omit [DecidableEq V] in
/-- Every transshipment problem `P` admitting a weakly feasible flow has a unique balanced flow
(`∃! x, IsBalancedFlow P.demand P.cap x`), proved constructively via the iterative critical-cut
algorithm without convexity midpoint arguments. -/
theorem corollary_4_3_existsUnique_isBalancedFlow (P : TransshipmentProblem V Q)
    (hweak : ∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible P.demand x) :
    ∃! x : TauCeti.Assignment Q ℝ, IsBalancedFlow P.demand P.cap x := by
  classical
  refine ⟨balancedFlow P, balancedFlow_isBalancedFlow P hweak, fun x hx ↦ ?_⟩
  by_contra hne
  exact (isBalancedFlow_iff P.demand P.cap x).1 hx |>.2 (balancedFlow P)
    (balancedFlow_isWeaklyFeasible P hweak)
    (balancedFlow_lexminLt P hweak ((isBalancedFlow_iff P.demand P.cap x).1 hx).1 hne)

omit [DecidableEq V] in
/-- Every transshipment problem `P` admitting a weakly feasible flow has a unique lexmin-minimal
weakly feasible flow, realized constructively by `balancedFlow P`. -/
theorem corollary_4_3_unique_balanced_flow (P : TransshipmentProblem V Q)
    (hweak : ∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible P.demand x) :
    ∃! x : TauCeti.Assignment Q ℝ,
      PaperLib.Optimization.IsLexminMin (flowToVec P.cap)
        (weaklyFeasibleSet Q P.demand) (flowToVec x) := by
  classical
  exact ⟨balancedFlow P, balancedFlow_isLexminMin P hweak,
    fun _ hx ↦ (balancedFlow_eq_of_isLexminMin P hx).symm⟩

/-- Every transshipment problem `P` without fatal cuts (`∀ C, ¬ IsFatalCut P.demand P.cap C`) has
a unique lexmin-minimal weakly feasible flow. -/
theorem corollary_4_3_unique_balanced_flow_of_no_fatal_cut (P : TransshipmentProblem V Q)
    (hno : ∀ C : ProperCut V, ¬ IsFatalCut P.demand P.cap C) :
    ∃! x : TauCeti.Assignment Q ℝ,
      PaperLib.Optimization.IsLexminMin (flowToVec P.cap)
        (weaklyFeasibleSet Q P.demand) (flowToVec x) :=
  corollary_4_3_unique_balanced_flow P (P.isWeaklyFeasible_iff_no_fatal_cut.2 hno)

/-- For any transshipment problem `P` without fatal cuts and any critical cut `C`, restricting
`balancedFlow P` to the residual network yields the balanced flow of
`reducedProblem P (minmaxRatio P.demand P.cap) C`. -/
theorem cutRestrictFlow_balancedFlow_eq_balancedFlow_reducedProblem
    (P : TransshipmentProblem V Q)
    (hno : ∀ C' : ProperCut V, ¬ IsFatalCut P.demand P.cap C')
    {C : ProperCut V} (hC : IsCriticalCut P.demand P.cap C) :
    cutRestrictFlow C (balancedFlow P) =
      balancedFlow (reducedProblem P (minmaxRatio P.demand P.cap) C) := by
  have hweak : ∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible P.demand x :=
    P.isWeaklyFeasible_iff_no_fatal_cut.2 hno
  let r0 := minmaxRatio P.demand P.cap
  let P1 := reducedProblem P r0 C
  have hr0_eq : r0 = maxCutRatio P.demand P.cap :=
    minmaxRatio_eq_maxCutRatio_of_no_fatal_cut P.sum_demand_eq_zero P.cap_pos hno
  have hr0_nn : 0 ≤ r0 :=
    hr0_eq ▸ maxCutRatio_nonneg_of_no_fatal_cut P.sum_demand_eq_zero P.cap_pos hno
  have hx_min : isMinmaxFlow P.demand P.cap (balancedFlow P) := balancedFlow_isMinmaxFlow P hweak
  have hx_load : ∀ {u v} (e : Q u v), u ∈ C.left → v ∈ C.right →
      balancedFlow P e = r0 * P.cap e :=
    fun e hu hv ↦ proposition_4_3_uniform_load_minmaxRatio P.cap_pos hx_min hC hu hv e
  have hx1_wf : IsWeaklyFeasible P1.demand (cutRestrictFlow C (balancedFlow P)) := by
    dsimp only [P1]
    rw [reducedProblem_demand]
    exact cutRestrictFlow_isWeaklyFeasible (balancedFlow_isWeaklyFeasible P hweak) hx_load
  symm
  refine balancedFlow_eq_of_isLexminMin P1 ?_
  refine (PaperLib.Optimization.isLexminMin_iff _ _ _).2
    ⟨(flowToVec_mem_weaklyFeasibleSet_iff _ P1.demand _).2 hx1_wf, fun y1_vec hy1_mem hy1_ne ↦ ?_⟩
  rw [mem_weaklyFeasibleSet] at hy1_mem
  let y1 := vecToFlow y1_vec
  have hy1_wf : IsWeaklyFeasible (reducedDemand P.demand P.cap r0 C) y1 := by
    simpa only [P1, reducedProblem_demand] using hy1_mem
  let y := extendCutFlow P.cap r0 C y1
  have hy_wf : IsWeaklyFeasible P.demand y :=
    extendCutFlow_isWeaklyFeasible hr0_nn (fun e ↦ (P.cap_pos e).le) hy1_wf
  have hy_ne : y ≠ balancedFlow P := by
    intro heq
    apply hy1_ne
    funext ⟨u, v, e⟩
    have h1 : y1_vec ⟨u, v, e⟩ = y1 e := (vecToFlow_apply y1_vec e).symm
    have h2 : y e.1 = y1 e := extendCutFlow_apply_not_mem P.cap r0 C y1 e.1 e.2
    rw [h1, ← h2, heq, flowToVec_apply, cutRestrictFlow_apply]
  have hlt : Optimization.LexminLt (flowToVec P.cap) (flowToVec (balancedFlow P)) (flowToVec y) :=
    (flowLexminLt_iff _ _ _).1 (balancedFlow_lexminLt P hweak hy_wf hy_ne)
  let Pred : Arrow Q → Prop := fun a ↦ ¬ (a.1 ∈ C.left ∧ a.2.1 ∈ C.right)
  let eqv : {a : Arrow Q // Pred a} ≃ Arrow (CutDeletedHom Q C) :=
    { toFun := fun ⟨⟨u, v, e⟩, hp⟩ ↦ ⟨u, v, ⟨e, hp⟩⟩
      invFun := fun ⟨u, v, e⟩ ↦ ⟨⟨u, v, e.1⟩, e.2⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, ⟨_, _⟩⟩ ↦ rfl }
  have hlt_sub : Optimization.LexminLt (fun i : {a // Pred a} ↦ flowToVec P.cap i.1)
      (fun i : {a // Pred a} ↦ flowToVec (balancedFlow P) i.1)
      (fun i : {a // Pred a} ↦ flowToVec y i.1) := by
    refine (Optimization.lexminLt_subtype_iff_of_eq Pred fun a ha ↦ ?_).1 hlt
    rcases a with ⟨u, v, e⟩
    dsimp only [Pred] at ha
    push Not at ha
    rw [flowToVec_apply, flowToVec_apply, hx_load e ha.1 ha.2]
    exact (extendCutFlow_apply_mem P.cap r0 C y1 e ha.1 ha.2).symm
  have hcomp_lam : (fun i : {a // Pred a} ↦ flowToVec P.cap i.1) = flowToVec P1.cap ∘ eqv := by
    funext ⟨⟨u, v, e⟩, hp⟩
    let edel : CutDeletedHom Q C u v := ⟨e, hp⟩
    have heqv : eqv ⟨⟨u, v, e⟩, hp⟩ = ⟨u, v, edel⟩ := rfl
    rw [flowToVec_apply, Function.comp_apply, heqv, flowToVec_apply]
    dsimp only [P1]
    rw [reducedProblem_cap, reducedCap_apply]
  have hcomp_x : (fun i : {a // Pred a} ↦ flowToVec (balancedFlow P) i.1) =
      flowToVec (cutRestrictFlow C (balancedFlow P)) ∘ eqv := by
    funext ⟨⟨u, v, e⟩, hp⟩
    let edel : CutDeletedHom Q C u v := ⟨e, hp⟩
    have heqv : eqv ⟨⟨u, v, e⟩, hp⟩ = ⟨u, v, edel⟩ := rfl
    rw [flowToVec_apply, Function.comp_apply, heqv, flowToVec_apply, cutRestrictFlow_apply]
  have hcomp_y : (fun i : {a // Pred a} ↦ flowToVec y i.1) = y1_vec ∘ eqv := by
    funext ⟨⟨u, v, e⟩, hp⟩
    let edel : CutDeletedHom Q C u v := ⟨e, hp⟩
    have heqv : eqv ⟨⟨u, v, e⟩, hp⟩ = ⟨u, v, edel⟩ := rfl
    rw [flowToVec_apply, Function.comp_apply, heqv]
    exact (extendCutFlow_apply_not_mem P.cap r0 C y1 e hp).trans (vecToFlow_apply y1_vec edel)
  rw [hcomp_lam, hcomp_x, hcomp_y] at hlt_sub
  exact (Optimization.lexminLt_comp_equiv eqv (flowToVec P1.cap)
    (flowToVec (cutRestrictFlow C (balancedFlow P))) y1_vec).1 hlt_sub

end PublicBalancedFlow

end BalancedFlowConstruction

end Papers.arxiv_2011_05481
