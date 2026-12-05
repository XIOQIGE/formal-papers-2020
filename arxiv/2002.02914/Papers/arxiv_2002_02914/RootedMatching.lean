module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Campbell, Jack Romo, Detlef Plump,
   "Improving the GP 2 Compiler", arXiv:2002.02914, https://arxiv.org/abs/2002.02914. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_02914.Defs
public import Papers.arxiv_2002_02914.LabelMatching
public import Papers.arxiv_2002_02914.SearchPlan

import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Theorem 1.1: Constant-Time Rooted Matching and Separate Edge-List Refinements

Combines rooted search plans (`SearchPlan.lean`), simple-LHS label/variable matching
(`LabelMatching.lean`), and constant-time degree/condition verification (`Defs.lean`) to prove
Theorem 1.1 (`thm:rooted-matching-complexity`, Bak & Plump 2012, `main.tex:276-280`) and the
§2.3 separate outgoing/incoming edge-list refinements (`sec:edgelists`, `main.tex:406-410`)
from *Improving the GP 2 Compiler* (Campbell, Romo, Plump, `arXiv:2002.02914`).

## Main definitions

- `perCandidateCheckBound`: host-independent constant step bound per candidate pre-match.
- `checkCandidatePreMatch`, `scanCandidates`, `matchFastRulePlan`: executable sound-and-
  complete rooted GP 2 matching algorithm parameterized by a fixed rule search plan.

## Main results

- `rooted_matching_constant_time`: Theorem 1.1 (`thm:rooted-matching-complexity`,
  `main.tex:278-280`) — rooted matching for fast rules runs in constant time `C(R, r, d)`,
  independent of host graph size and host label/string lengths.
- `rooted_matching_constant_time_outDegree` & `rooted_matching_constant_time_inDegree`:
  §2.3 (`sec:edgelists`, `main.tex:406-410`) — constant-time matching requiring only bounded
  out-degree (for forward-rooted fast rules) or only bounded in-degree (for backward-rooted
  fast rules).
-/

public section

namespace Papers.arxiv_2002_02914

open Cslib.Circuits.Frontier

/-- Per-candidate checking constant depending solely on the rule `R` and its simple LHS
specification (completely independent of the host graph `G` and host label lengths). -/
@[expose] def perCandidateCheckBound {Vₗ Eₗ Vᵣ Eᵣ : Type*}
    (R : GP2Rule Vₗ Eₗ Vᵣ Eᵣ) (spec : SimpleLHSSpec R.lhs)
    (vList : List Vₗ) (eList : List Eₗ) : ℕ :=
  let patSteps := (vList.map fun v ↦ (spec.nodePat v).stepBound).sum +
    (eList.map fun e ↦ (spec.edgePat e).stepBound).sum
  let totalVars := (vList.flatMap fun v ↦ (R.lhs.nodeExpr v).vars).length +
    (eList.flatMap fun e ↦ (R.lhs.edgeExpr e).vars).length
  vList.length + patSteps + totalVars * (totalVars + 4) + R.cond.evalStepBound + 1

/-- Check one complete candidate pre-match against the dangling condition (via stored node
degrees), simple LHS label patterns, repeated-variable consistency, and the fast application
condition, returning an optional full `GP2Match` and exact elementary step count. -/
def checkCandidatePreMatch {Vₗ Eₗ Vᵣ Eᵣ V E : Type*}
    [Fintype Eₗ] [Fintype V] [Fintype E]
    [DecidableEq Vₗ] [DecidableEq V]
    (R : GP2Rule Vₗ Eₗ Vᵣ Eᵣ) (spec : SimpleLHSSpec R.lhs)
    (G : GP2HostGraph V E) (rep : HostGraphRep G) (rootRefl : Bool)
    (vList : List Vₗ) (eList : List Eₗ)
    (hvCov : ∀ v : Vₗ, v ∈ vList) (heCov : ∀ e : Eₗ, e ∈ eList)
    (m : RootedPreMatch R.lhs G) (hrefl : rootRefl = true → m.ReflectsRoots) :
    Option (GP2Match R G rootRefl) × ℕ :=
  let dangOk : Bool := vList.all fun v ↦
    if R.interfaceNodes v then true
    else decide ((rep.outList (m.onV v)).length = R.lhs.outDegree v ∧
                 (rep.inList (m.onV v)).length = R.lhs.inDegree v)
  let dangSteps := vList.length
  if hdang : dangOk = true then
    let items : List (SimpleLabelPat × GP2Label) :=
      (vList.map fun v ↦ (spec.nodePat v, G.nodeLabel (m.onV v))) ++
      (eList.map fun e ↦ (spec.edgePat e, G.edgeLabel (m.onE e)))
    let colRes := collectLabelBindings items
    match hcol : colRes.1 with
    | none => (none, dangSteps + colRes.2 + 1)
    | some bs =>
        let mergeRes := mergeBindings [] bs
        match hmer : mergeRes.1 with
        | none => (none, dangSteps + colRes.2 + mergeRes.2 + 1)
        | some env =>
            let α := envToValuation env
            let condSteps := evalFastCondSteps α R.cond
            if hcond : evalCond G m.onV α R.cond = true then
              have hmspec := collectLabelBindings_spec items hcol
              have hms := mergeBindings_some_nodup_and_mem [] bs env List.nodup_nil hmer
              have hα_wt : α.WellTyped := envToValuation_wellTyped fun b hb ↦ by
                rcases hms.2.2.2 b hb with hnil | hbs
                · simp at hnil
                · exact hmspec.2.2 b hbs
              have hdang_prop : m.SatisfiesDangling R := by
                rw [satisfiesDangling_iff_degree_eq]
                intro v hv
                have hall := List.all_eq_true.mp hdang v (hvCov v)
                simp only [hv, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  rep.outList_length, rep.inList_length] at hall
                exact hall
              have hitems_eval : ∀ x ∈ items, evalExpr α x.1.toExpr = some x.2 :=
                (collectLabelBindings_iff hα_wt items).mpr ⟨bs, hcol, fun b hb ↦
                  envToValuation_eq_of_mem hms.1 (hms.2.2.1 b hb)⟩
              have hnode_ok : ∀ v : Vₗ,
                  evalExpr α (R.lhs.nodeExpr v) = some (G.nodeLabel (m.onV v)) := fun v ↦ by
                rw [spec.nodeExpr_eq v]
                exact hitems_eval _ (List.mem_append_left _ (List.mem_map.mpr ⟨v, hvCov v, rfl⟩))
              have hedge_ok : ∀ e : Eₗ,
                  evalExpr α (R.lhs.edgeExpr e) = some (G.edgeLabel (m.onE e)) := fun e ↦ by
                rw [spec.edgeExpr_eq e]
                exact hitems_eval _ (List.mem_append_right _ (List.mem_map.mpr ⟨e, heCov e, rfl⟩))
              (some ⟨m, hrefl, hdang_prop, α, hα_wt, hnode_ok, hedge_ok, hcond⟩,
                dangSteps + colRes.2 + mergeRes.2 + condSteps + 1)
            else
              (none, dangSteps + colRes.2 + mergeRes.2 + condSteps + 1)
  else
    (none, dangSteps + 1)

private lemma checkCandidatePreMatch_steps_le {Vₗ Eₗ Vᵣ Eᵣ V E : Type*}
    [Fintype Eₗ] [Fintype V] [Fintype E]
    [DecidableEq Vₗ] [DecidableEq V]
    (R : GP2Rule Vₗ Eₗ Vᵣ Eᵣ) (spec : SimpleLHSSpec R.lhs)
    (hfast : R.IsFast)
    (G : GP2HostGraph V E) (rep : HostGraphRep G) (rootRefl : Bool)
    (vList : List Vₗ) (eList : List Eₗ)
    (hvNd : vList.Nodup) (heNd : eList.Nodup)
    (hvCov : ∀ v : Vₗ, v ∈ vList) (heCov : ∀ e : Eₗ, e ∈ eList)
    (m : RootedPreMatch R.lhs G) (hrefl : rootRefl = true → m.ReflectsRoots) :
    (checkCandidatePreMatch R spec G rep rootRefl vList eList hvCov heCov m hrefl).2 ≤
      perCandidateCheckBound R spec vList eList := by
  have hfast' := (R.isFast_iff).mp hfast
  unfold checkCandidatePreMatch perCandidateCheckBound
  dsimp only
  split_ifs with hdang
  · set items : List (SimpleLabelPat × GP2Label) :=
      (vList.map fun v ↦ (spec.nodePat v, G.nodeLabel (m.onV v))) ++
      (eList.map fun e ↦ (spec.edgePat e, G.edgeLabel (m.onE e)))
    have hcol_le : (collectLabelBindings items).2 ≤
        (vList.map fun v ↦ (spec.nodePat v).stepBound).sum +
        (eList.map fun e ↦ (spec.edgePat e).stepBound).sum := by
      have h := collectLabelBindings_steps_le items
      simpa [items, List.map_append, List.sum_append, List.map_map, Function.comp_def] using h
    have hcol_le' :
        (collectLabelBindings
          ((vList.map fun v ↦ (spec.nodePat v, G.nodeLabel (m.onV v))) ++
           (eList.map fun e ↦ (spec.edgePat e, G.edgeLabel (m.onE e))))).2 ≤
        (vList.map fun v ↦ (spec.nodePat v).stepBound).sum +
        (eList.map fun e ↦ (spec.edgePat e).stepBound).sum := hcol_le
    split
    · omega
    · rename_i bs hcol
      have hspec := collectLabelBindings_spec items hcol
      have hvars_eq : (items.flatMap fun x ↦ x.1.toExpr.vars) =
          (vList.flatMap fun v ↦ (R.lhs.nodeExpr v).vars) ++
          (eList.flatMap fun e ↦ (R.lhs.edgeExpr e).vars) := by
        simp only [items, List.flatMap_append, List.flatMap_map]
        congr 1
        · apply List.flatMap_congr; intro v _; rw [spec.nodeExpr_eq]
        · apply List.flatMap_congr; intro e _; rw [spec.edgeExpr_eq]
      have hsub : (bs.map Prod.fst).Sublist
          ((vList.flatMap fun v ↦ (R.lhs.nodeExpr v).vars) ++
            (eList.flatMap fun e ↦ (R.lhs.edgeExpr e).vars)) := hvars_eq ▸ hspec.1
      set M := (vList.flatMap fun v ↦ (R.lhs.nodeExpr v).vars).length +
        (eList.flatMap fun e ↦ (R.lhs.edgeExpr e).vars).length
      have hbs_len : bs.length ≤ M := by
        have := hsub.length_le
        simpa [List.length_map, List.length_append, M] using this
      have hwt_bs : ∀ p ∈ bs, p.1.kind.isNonInt = false → labelCost p.2 ≤ 2 :=
        fun p hp hni ↦ (hspec.2.2 p hp).labelCost_le_two hni
      have hnd_all := nodup_nonInt_of_noRepeated hfast'.2.1 hvNd heNd
      have hnd_bs : (([] ++ bs.map Prod.fst).filter fun x : GP2Var ↦ x.kind.isNonInt).Nodup := by
        simp only [List.nil_append]
        exact hnd_all.sublist (hsub.filter _)
      have hmer_le : (mergeBindings [] bs).2 ≤ M * (M + 4) := by
        have h := mergeBindings_steps_bound M [] bs
          (by simp only [List.length_nil, zero_add]; exact hbs_len)
          (by simp) hwt_bs hnd_bs
        exact h.trans (Nat.mul_le_mul_right _ hbs_len)
      split
      · omega
      · rename_i env hmer
        have hms := mergeBindings_some_nodup_and_mem [] bs env List.nodup_nil hmer
        have hα_wt : (envToValuation env).WellTyped := envToValuation_wellTyped fun b hb ↦ by
          rcases hms.2.2.2 b hb with hnil | hbs
          · simp at hnil
          · exact hspec.2.2 b hbs
        have hcond_le : evalFastCondSteps (envToValuation env) R.cond ≤ R.cond.evalStepBound :=
          evalFastCondSteps_le_bound hα_wt hfast'.2.2.2
        split_ifs <;> omega
  · omega

private lemma checkCandidatePreMatch_complete {Vₗ Eₗ Vᵣ Eᵣ V E : Type*}
    [Fintype Eₗ] [Fintype V] [Fintype E]
    [DecidableEq Vₗ] [DecidableEq V]
    (R : GP2Rule Vₗ Eₗ Vᵣ Eᵣ) (spec : SimpleLHSSpec R.lhs)
    (hcvars : R.CondVarsInLHS)
    (G : GP2HostGraph V E) (rep : HostGraphRep G) (rootRefl : Bool)
    (vList : List Vₗ) (eList : List Eₗ)
    (hvCov : ∀ v : Vₗ, v ∈ vList) (heCov : ∀ e : Eₗ, e ∈ eList)
    (M : GP2Match R G rootRefl) :
    (checkCandidatePreMatch R spec G rep rootRefl vList eList hvCov heCov
      M.pre M.rootRefl_ok).1.isSome = true := by
  have hcvars' := (R.condVarsInLHS_iff).mp hcvars
  unfold checkCandidatePreMatch
  dsimp only
  have hdang : (vList.all fun v ↦
      if R.interfaceNodes v then true
      else decide ((rep.outList (M.pre.onV v)).length = R.lhs.outDegree v ∧
                   (rep.inList (M.pre.onV v)).length = R.lhs.inDegree v)) = true := by
    rw [List.all_eq_true]
    intro v _
    cases hv : R.interfaceNodes v
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
        rep.outList_length, rep.inList_length]
      exact (satisfiesDangling_iff_degree_eq R M.pre).mp M.dangling v hv
    · simp
  simp only [hdang, ↓reduceDIte]
  set items : List (SimpleLabelPat × GP2Label) :=
    (vList.map fun v ↦ (spec.nodePat v, G.nodeLabel (M.pre.onV v))) ++
    (eList.map fun e ↦ (spec.edgePat e, G.edgeLabel (M.pre.onE e)))
  have hitems_eval : ∀ x ∈ items, evalExpr M.val x.1.toExpr = some x.2 := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_map.mp h with ⟨v, _, rfl⟩
      rw [← spec.nodeExpr_eq v]; exact M.nodeLabel_ok v
    · rcases List.mem_map.mp h with ⟨e, _, rfl⟩
      rw [← spec.edgeExpr_eq e]; exact M.edgeLabel_ok e
  rcases (collectLabelBindings_iff M.val_wellTyped items).mp hitems_eval with ⟨bs, hcol, hag⟩
  rcases (mergeBindings_iff [] bs List.nodup_nil M.val (by simp)).mp hag with
    ⟨env, hmer, hnd, hag_env, _, hbs_env⟩
  split
  · rename_i hnone
    have hnone' : (collectLabelBindings items).1 = none := hnone
    rw [hcol] at hnone'
    exact absurd hnone' (by simp)
  · rename_i bs' hcol'
    have hcol'' : (collectLabelBindings items).1 = some bs' := hcol'
    have hbs_eq : bs = bs' := Option.some.inj (hcol.symm.trans hcol'')
    subst hbs_eq
    split
    · rename_i hnone
      rw [hmer] at hnone
      exact absurd hnone (by simp)
    · rename_i env' hmer'
      have henv_eq : env = env' := Option.some.inj (hmer.symm.trans hmer')
      subst henv_eq
      have hspec := collectLabelBindings_spec items hcol
      have hcond_eq : evalCond G M.pre.onV (envToValuation env) R.cond =
          evalCond G M.pre.onV M.val R.cond := by
        apply evalCond_congr
        intro x hx
        have hx_in_items : x ∈ items.flatMap fun y ↦ y.1.toExpr.vars := by
          rcases hcvars' x hx with ⟨v, hxv⟩ | ⟨e, hxe⟩
          · refine List.mem_flatMap.mpr ⟨(spec.nodePat v, G.nodeLabel (M.pre.onV v)),
              List.mem_append_left _ (List.mem_map.mpr ⟨v, hvCov v, rfl⟩), ?_⟩
            rw [← spec.nodeExpr_eq v]; exact hxv
          · refine List.mem_flatMap.mpr ⟨(spec.edgePat e, G.edgeLabel (M.pre.onE e)),
              List.mem_append_right _ (List.mem_map.mpr ⟨e, heCov e, rfl⟩), ?_⟩
            rw [← spec.edgeExpr_eq e]; exact hxe
        have hx_bs : x ∈ bs.map Prod.fst := hspec.2.1 x hx_in_items
        rcases List.mem_map.mp hx_bs with ⟨⟨x', val⟩, hmem_bs, rfl⟩
        have hmem_env : (x', val) ∈ env := hbs_env _ hmem_bs
        rw [envToValuation_eq_of_mem hnd hmem_env, hag_env _ hmem_env]
      have hcond : evalCond G M.pre.onV (envToValuation env) R.cond = true :=
        hcond_eq.trans M.cond_ok
      simp [hcond]

/-- Scan a list of candidate partial matches and return the first valid `GP2Match` along with
total checking steps. -/
def scanCandidates {α β : Type*} (chk : α → Option β × ℕ) : List α → Option β × ℕ
  | [] => (none, 0)
  | x :: rest =>
      let r₁ := chk x
      match r₁.1 with
      | some m => (some m, r₁.2)
      | none =>
          let r₂ := scanCandidates chk rest
          (r₂.1, r₁.2 + r₂.2)

private lemma scanCandidates_steps_le {α β : Type*} (chk : α → Option β × ℕ)
    (xs : List α) (K : ℕ) (hK : ∀ x ∈ xs, (chk x).2 ≤ K) :
    (scanCandidates chk xs).2 ≤ xs.length * K := by
  induction xs with
  | nil => simp [scanCandidates]
  | cons x rest ih =>
      simp only [scanCandidates, List.length_cons]
      have hx := hK x List.mem_cons_self
      have hrest := ih (fun y hy ↦ hK y (List.mem_cons_of_mem x hy))
      cases (chk x).1 with
      | some _ => simp only []; nlinarith
      | none => simp only []; nlinarith

private lemma scanCandidates_isSome_of_mem {α β : Type*} (chk : α → Option β × ℕ)
    {xs : List α} {x : α} (hx : x ∈ xs) (hok : (chk x).1.isSome = true) :
    (scanCandidates chk xs).1.isSome = true := by
  induction xs with
  | nil => simp at hx
  | cons y rest ih =>
      simp only [scanCandidates]
      cases h₁ : (chk y).1 with
      | some m => simp
      | none =>
          rcases List.mem_cons.mp hx with rfl | hrest
          · simp [h₁] at hok
          · exact ih hrest

/-- Executable rooted GP 2 rule matcher executing a fixed search plan `(plan, vs, es)` on a host
graph representation `rep` in either root-preserving (`rootRefl = false`) or root-reflecting
(`rootRefl = true`) mode, returning an optional valid `GP2Match` and the exact total number of
elementary graph-scan and label/condition comparison steps performed. -/
def matchFastRulePlan {Vₗ Eₗ Vᵣ Eᵣ V E : Type*}
    [Fintype Eₗ] [Fintype V] [Fintype E]
    [DecidableEq Vₗ] [DecidableEq Eₗ] [DecidableEq V] [DecidableEq E]
    (R : GP2Rule Vₗ Eₗ Vᵣ Eᵣ) (spec : SimpleLHSSpec R.lhs)
    {plan : List (SearchStep Vₗ Eₗ)} {vs : List Vₗ} {es : List Eₗ}
    (hval : PlanValid R.lhs [] [] plan vs es)
    (hcovV : ∀ v : Vₗ, v ∈ vs) (hcovE : ∀ e : Eₗ, e ∈ es)
    (G : GP2HostGraph V E) (rep : HostGraphRep G) (rootRefl : Bool) :
    Option (GP2Match R G rootRefl) × ℕ :=
  let runRes := searchPlanRun R.lhs G rep rootRefl plan .empty
  let hsound : ∀ pm ∈ runRes.1, PMInvariant R.lhs G rootRefl vs es pm :=
    fun pm hpm ↦ searchPlanRun_sound rep rootRefl hval (pmInvariant_empty R.lhs G rootRefl) pm hpm
  let tagged := runRes.1.pmap Subtype.mk hsound
  let chk : { pm : PartialMatch Vₗ Eₗ V E // PMInvariant R.lhs G rootRefl vs es pm } →
      Option (GP2Match R G rootRefl) × ℕ := fun ⟨pm, hinv⟩ ↦
    let sub := pm.toRootedPreMatch hinv hcovV hcovE
    checkCandidatePreMatch R spec G rep rootRefl vs es hcovV hcovE sub.1 sub.2.1
  let scanRes := scanCandidates chk tagged
  (scanRes.1, runRes.2 + scanRes.2)

private lemma matchFastRulePlan_spec {Vₗ Eₗ Vᵣ Eᵣ V E : Type*}
    [Fintype Eₗ] [Fintype V] [Fintype E]
    [DecidableEq Vₗ] [DecidableEq Eₗ] [DecidableEq V] [DecidableEq E]
    (R : GP2Rule Vₗ Eₗ Vᵣ Eᵣ) (spec : SimpleLHSSpec R.lhs)
    (hfast : R.IsFast) (hcvars : R.CondVarsInLHS)
    {plan : List (SearchStep Vₗ Eₗ)} {vs : List Vₗ} {es : List Eₗ}
    (hval : PlanValid R.lhs [] [] plan vs es)
    (hcovV : ∀ v : Vₗ, v ∈ vs) (hcovE : ∀ e : Eₗ, e ∈ es)
    (G : GP2HostGraph V E) (rep : HostGraphRep G) (rootRefl : Bool)
    (S N : ℕ)
    (hrunS : (searchPlanRun R.lhs G rep rootRefl plan .empty).2 ≤ S)
    (hrunN : (searchPlanRun R.lhs G rep rootRefl plan .empty).1.length ≤ N) :
    let run := matchFastRulePlan R spec hval hcovV hcovE G rep rootRefl
    (run.1.isSome = true ↔ Nonempty (GP2Match R G rootRefl)) ∧
    run.2 ≤ S + N * perCandidateCheckBound R spec vs es := by
  unfold matchFastRulePlan
  dsimp only
  set runRes := searchPlanRun R.lhs G rep rootRefl plan .empty
  set hsound : ∀ pm ∈ runRes.1, PMInvariant R.lhs G rootRefl vs es pm :=
    fun pm hpm ↦ searchPlanRun_sound rep rootRefl hval (pmInvariant_empty R.lhs G rootRefl) pm hpm
  set tagged := runRes.1.pmap Subtype.mk hsound
  set chk : { pm : PartialMatch Vₗ Eₗ V E // PMInvariant R.lhs G rootRefl vs es pm } →
      Option (GP2Match R G rootRefl) × ℕ := fun ⟨pm, hinv⟩ ↦
    let sub := pm.toRootedPreMatch hinv hcovV hcovE
    checkCandidatePreMatch R spec G rep rootRefl vs es hcovV hcovE sub.1 sub.2.1
  refine ⟨?_, ?_⟩
  · constructor
    · intro hsome
      rcases Option.isSome_iff_exists.mp hsome with ⟨m, _⟩
      exact ⟨m⟩
    · rintro ⟨M⟩
      have hag0 := pmAgreesWith_empty M.pre
      rcases searchPlanRun_complete rep rootRefl M.pre M.rootRefl_ok hval
        (pmInvariant_empty R.lhs G rootRefl) hag0 with
        ⟨pm', hpm'_mem, hpm'_inv, hpm'_ag⟩
      have htag_mem : (⟨pm', hpm'_inv⟩ :
          { pm // PMInvariant R.lhs G rootRefl vs es pm }) ∈ tagged :=
        List.mem_pmap.mpr ⟨pm', hpm'_mem, rfl⟩
      apply scanCandidates_isSome_of_mem chk htag_mem
      have hsub_eq : (pm'.toRootedPreMatch hpm'_inv hcovV hcovE).1 = M.pre := by
        ext v
        · exact (hpm'_ag.onV_eq ((pm'.toRootedPreMatch hpm'_inv hcovV hcovE).2.2.1 v)).symm
        · exact (hpm'_ag.onE_eq ((pm'.toRootedPreMatch hpm'_inv hcovV hcovE).2.2.2 v)).symm
      dsimp only [chk]
      have hok := checkCandidatePreMatch_complete R spec hcvars G rep rootRefl vs es hcovV hcovE M
      simpa only [hsub_eq] using hok
  · have htag_len : tagged.length ≤ N := by
      simpa [tagged, List.length_pmap] using hrunN
    have hscan_le : (scanCandidates chk tagged).2 ≤
        tagged.length * perCandidateCheckBound R spec vs es := by
      apply scanCandidates_steps_le
      intro ⟨pm, hinv⟩ _
      exact checkCandidatePreMatch_steps_le R spec hfast G rep rootRefl vs es
        hinv.vs_nodup hinv.es_nodup hcovV hcovE _ _
    calc runRes.2 + (scanCandidates chk tagged).2
        ≤ S + tagged.length * perCandidateCheckBound R spec vs es := Nat.add_le_add hrunS hscan_le
      _ ≤ S + N * perCandidateCheckBound R spec vs es :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ htag_len) S

/-- **Theorem 1.1 (`thm:rooted-matching-complexity`, Bak & Plump 2012, `main.tex:278-280`)**:
For every fast conditional GP 2 rule `R` (with simple LHS patterns and condition variables bound
in `L`), root-count bound `r`, and maximal node-degree bound `d`, there exist a fixed search plan
and a constant `C : ℕ` depending solely on `R`, `r`, and `d` (independent of host graph size
`|V_G|`, `|E_G|` and host label/string lengths) such that executing `matchFastRulePlan` on any
host graph `G` with `G.HasBoundedRoots r` and `G.HasBoundedDegree d` is sound and complete and
terminates within at most `C` elementary steps. -/
theorem rooted_matching_constant_time {Vₗ Eₗ Vᵣ Eᵣ : Type*}
    [Finite Vₗ] [Fintype Eₗ] [DecidableEq Vₗ] [DecidableEq Eₗ]
    (R : GP2Rule Vₗ Eₗ Vᵣ Eᵣ) (spec : SimpleLHSSpec R.lhs)
    (hfast : R.IsFast) (hcvars : R.CondVarsInLHS) (r d : ℕ) :
    ∃ (plan : List (SearchStep Vₗ Eₗ)) (vs : List Vₗ) (es : List Eₗ)
      (hval : PlanValid R.lhs [] [] plan vs es)
      (hcovV : ∀ v : Vₗ, v ∈ vs) (hcovE : ∀ e : Eₗ, e ∈ es) (C : ℕ),
      ∀ {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (G : GP2HostGraph V E) (rep : HostGraphRep G) (rootRefl : Bool),
        G.HasBoundedRoots r → G.HasBoundedDegree d →
        let run := matchFastRulePlan R spec hval hcovV hcovE G rep rootRefl
        (run.1.isSome = true ↔ Nonempty (GP2Match R G rootRefl)) ∧ run.2 ≤ C := by
  rcases exists_completePlan_of_reachable R.lhs ((R.isFast_iff).mp hfast).1 with ⟨plan, hcomp⟩
  rcases (completePlan_iff R.lhs plan).mp hcomp with ⟨vs, es, hval, hcovV, hcovE⟩
  refine ⟨plan, vs, es, hval, hcovV, hcovE,
    planStepBound plan r d + planBranchBound plan r d * perCandidateCheckBound R spec vs es, ?_⟩
  intro V E _ _ _ _ G rep rootRefl hr hd
  have hbounds := searchPlanRun_bounds R.lhs G rep rootRefl r d hr hd plan .empty
  exact matchFastRulePlan_spec R spec hfast hcvars hval hcovV hcovE G rep rootRefl
    (planStepBound plan r d) (planBranchBound plan r d) hbounds.1 hbounds.2

/-- **§2.3 Separate Edge Lists Refinement — Bounded Out-Degree (`sec:edgelists`,
`main.tex:406-410`)**: When every LHS node is forward-reachable from a root, maintaining separate
outgoing edge lists yields a fixed forward-only search plan and constant `C(R, r, dOut)`
requiring ONLY bounded out-degree `G.HasBoundedOutDegree dOut` (with no bound on in-degree). -/
theorem rooted_matching_constant_time_outDegree {Vₗ Eₗ Vᵣ Eᵣ : Type*}
    [Finite Vₗ] [Fintype Eₗ] [DecidableEq Vₗ] [DecidableEq Eₗ]
    (R : GP2Rule Vₗ Eₗ Vᵣ Eᵣ) (spec : SimpleLHSSpec R.lhs)
    (hfast : R.IsFast) (hfwd : R.lhs.AllNodesForwardReachableFromRoot)
    (hcvars : R.CondVarsInLHS) (r dOut : ℕ) :
    ∃ (plan : List (SearchStep Vₗ Eₗ)) (vs : List Vₗ) (es : List Eₗ)
      (hval : PlanValid R.lhs [] [] plan vs es)
      (hcovV : ∀ v : Vₗ, v ∈ vs) (hcovE : ∀ e : Eₗ, e ∈ es) (C : ℕ),
      (∀ s ∈ plan, s.isForwardOnly = true) ∧
      ∀ {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (G : GP2HostGraph V E) (rep : HostGraphRep G) (rootRefl : Bool),
        G.HasBoundedRoots r → G.HasBoundedOutDegree dOut →
        let run := matchFastRulePlan R spec hval hcovV hcovE G rep rootRefl
        (run.1.isSome = true ↔ Nonempty (GP2Match R G rootRefl)) ∧ run.2 ≤ C := by
  rcases exists_forwardCompletePlan R.lhs hfwd with ⟨plan, hcomp, hplanFwd⟩
  rcases (completePlan_iff R.lhs plan).mp hcomp with ⟨vs, es, hval, hcovV, hcovE⟩
  refine ⟨plan, vs, es, hval, hcovV, hcovE,
    planStepBound plan r dOut + planBranchBound plan r dOut * perCandidateCheckBound R spec vs es,
    hplanFwd, ?_⟩
  intro V E _ _ _ _ G rep rootRefl hr hdOut
  have hbounds :=
    searchPlanRun_bounds_outDegree R.lhs G rep rootRefl r dOut hr hdOut plan hplanFwd .empty
  exact matchFastRulePlan_spec R spec hfast hcvars hval hcovV hcovE G rep rootRefl
    (planStepBound plan r dOut) (planBranchBound plan r dOut) hbounds.1 hbounds.2

/-- **§2.3 Separate Edge Lists Refinement — Bounded In-Degree (`sec:edgelists`,
`main.tex:406-410`)**: When every LHS node is backward-reachable from a root, maintaining separate
incoming edge lists yields a fixed backward-only search plan and constant `C(R, r, dIn)`
requiring ONLY bounded in-degree `G.HasBoundedInDegree dIn` (with no bound on out-degree). -/
theorem rooted_matching_constant_time_inDegree {Vₗ Eₗ Vᵣ Eᵣ : Type*}
    [Finite Vₗ] [Fintype Eₗ] [DecidableEq Vₗ] [DecidableEq Eₗ]
    (R : GP2Rule Vₗ Eₗ Vᵣ Eᵣ) (spec : SimpleLHSSpec R.lhs)
    (hfast : R.IsFast) (hbwd : R.lhs.AllNodesBackwardReachableFromRoot)
    (hcvars : R.CondVarsInLHS) (r dIn : ℕ) :
    ∃ (plan : List (SearchStep Vₗ Eₗ)) (vs : List Vₗ) (es : List Eₗ)
      (hval : PlanValid R.lhs [] [] plan vs es)
      (hcovV : ∀ v : Vₗ, v ∈ vs) (hcovE : ∀ e : Eₗ, e ∈ es) (C : ℕ),
      (∀ s ∈ plan, s.isBackwardOnly = true) ∧
      ∀ {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (G : GP2HostGraph V E) (rep : HostGraphRep G) (rootRefl : Bool),
        G.HasBoundedRoots r → G.HasBoundedInDegree dIn →
        let run := matchFastRulePlan R spec hval hcovV hcovE G rep rootRefl
        (run.1.isSome = true ↔ Nonempty (GP2Match R G rootRefl)) ∧ run.2 ≤ C := by
  rcases exists_backwardCompletePlan R.lhs hbwd with ⟨plan, hcomp, hplanBwd⟩
  rcases (completePlan_iff R.lhs plan).mp hcomp with ⟨vs, es, hval, hcovV, hcovE⟩
  refine ⟨plan, vs, es, hval, hcovV, hcovE,
    planStepBound plan r dIn + planBranchBound plan r dIn * perCandidateCheckBound R spec vs es,
    hplanBwd, ?_⟩
  intro V E _ _ _ _ G rep rootRefl hr hdIn
  have hbounds :=
    searchPlanRun_bounds_inDegree R.lhs G rep rootRefl r dIn hr hdIn plan hplanBwd .empty
  exact matchFastRulePlan_spec R spec hfast hcvars hval hcovV hcovE G rep rootRefl
    (planStepBound plan r dIn) (planBranchBound plan r dIn) hbounds.1 hbounds.2

end Papers.arxiv_2002_02914
